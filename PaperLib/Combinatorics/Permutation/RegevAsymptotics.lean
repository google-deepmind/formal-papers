module

public import PaperLib.Combinatorics.Young.StripAsymptotics
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Regev's Asymptotic Formula for Increasing-Pattern Avoidance

This module proves Regev's asymptotic formula for the number of permutations in `Perm (Fin n)`
avoiding the increasing pattern `12...k` (`k ≥ 2`):
`(avoidsFinset n (PatternPerm.increasingPerm k hk)).card` is asymptotic to
`r * (k - 1)^(2 * n) / n^((k^2 - 2*k)/2)` for a strictly positive constant `r > 0`
depending only on `k`.

Starting from the exact Robinson--Schensted and conjugate beta-number identity in
`PaperLib.Combinatorics.Young.StripAsymptotics`, the proof proceeds by:
1. **Exact base case `k = 2`**: showing
   `(avoidsFinset n (PatternPerm.increasingPerm 2 _)).card = 1` for every `n : ℕ`,
   giving the concrete constant `r = 1`.
2. **Factorization for `k ≥ 3` (`d = k - 1 ≥ 2`)**: writing `M n = n + d.choose 2` and splitting
   the beta-number sum over `Finset.piAntidiag Finset.univ (M n)` into a bulk locus
   (`∀ i, M n / (2 * d) ≤ β i`) and a tail locus (`∃ i, β i < M n / (2 * d)`).
3. **Exponential tail bound**: using `Real.multinomial_uniform_le` and polynomial cardinality
   bounds to show the normalized tail sum tends to `0`.
4. **Dominated convergence on scaled lattice boxes**: representing the normalized bulk sum as a
   Lebesgue integral over `Fin (d - 1) → ℝ` on disjoint `M^(-1/2)` half-open boxes, dominating the
   integrand uniformly via `Real.multinomial_uniform_le_of_lower` by an integrable
   product-Gaussian bound, and passing to the limit via
   `Real.tendsto_multinomial_uniform_latticeRound`.
5. **Positivity and polynomial prefactor**: verifying strict positivity of the limiting integral
   on a separated box and matching the factorial prefactor asymptotic
   `(n! / (M n)!)^2 * (M n)^(C - (d-1)/2)` with `n^(-(k^2 - 2*k)/2)`, plus the exact
   integer-exponent corollary for even `k > 2`.

## Main declarations

- `Equiv.Perm.card_avoidsFinset_increasingPerm_two`: exact count `1` for `k = 2`.
- `Equiv.Perm.regev_increasingPerm_asymptotic_two`: concrete asymptotic witness `r = 1`
  for `k = 2`.
- `Equiv.Perm.regev_increasingPerm_asymptotic`: Regev's asymptotic for all `k ≥ 2`.
- `Equiv.Perm.regev_increasingPerm_asymptotic_even`: integer-power version for even `k > 2`.

## References

* Miklós Bóna, *Long increasing subsequences and non-algebraicity*, arXiv:2310.13649 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Nat

open Asymptotics Filter MeasureTheory Real Topology

namespace Equiv.Perm

/-! ### Exact base case `k = 2` -/

/-- For every `n : ℕ`, there is a unique `12`-avoiding permutation in `Perm (Fin n)`. -/
theorem card_avoidsFinset_increasingPerm_two (n : ℕ) :
    (avoidsFinset n (PatternPerm.increasingPerm 2 (by omega))).card = 1 := by
  have h := card_avoidsFinset_increasingPerm_eq_sum_betaNumber (k := 2) (n := n) (by omega)
  have hpi :
      Finset.piAntidiag (Finset.univ : Finset (Fin (2 - 1))) (n + (2 - 1).choose 2) =
        {fun _ : Fin (2 - 1) ↦ n} := by
    ext β
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
      Finset.mem_singleton]
    constructor
    · intro hsum
      funext i
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi]
      simpa using hsum
    · rintro rfl
      simp
  rw [hpi, Finset.sum_singleton] at h
  have hprod_lt :
      ∏ i : Fin (2 - 1), ∏ j : Fin (2 - 1) with i < j, ((n : ℝ) - (n : ℝ)) ^ 2 = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    exact absurd (Fin.ext (by omega) : i = j) (ne_of_lt hij)
  have hfac : ((n.factorial : ℝ) / ∏ _i : Fin (2 - 1), (n.factorial : ℝ)) ^ 2 = 1 := by
    have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [hne]
  rw [hprod_lt, hfac] at h
  norm_num at h
  exact_mod_cast h

/-- Concrete asymptotic witness for `k = 2`: `r = 1` works with exact equality for all `n`. -/
theorem regev_increasingPerm_asymptotic_two :
    (fun n : ℕ ↦ ((avoidsFinset n (PatternPerm.increasingPerm 2 (by omega))).card : ℝ))
      ~[Filter.atTop]
    (fun n : ℕ ↦ (1 : ℝ) * ((2 - 1 : ℝ) ^ (2 * n)) /
      (n : ℝ) ^ ((((2 : ℝ) ^ 2 - 2 * 2) / 2 : ℝ))) := by
  refine Filter.EventuallyEq.isEquivalent (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [card_avoidsFinset_increasingPerm_two n]
  have hexp : (((2 : ℝ) ^ 2 - 2 * 2) / 2 : ℝ) = 0 := by norm_num
  rw [hexp, Real.rpow_zero]
  norm_num

/-! ### Combinatorial factorization and prefactor asymptotics for `k ≥ 3` -/

private theorem sum_fin_sub_one_sub (d : ℕ) :
    ∑ j : Fin d, (d - 1 - (j : ℕ)) = d.choose 2 := by
  have hrev : ∑ j : Fin d, (d - 1 - (j : ℕ)) = ∑ j : Fin d, (j : ℕ) :=
    calc ∑ j : Fin d, (d - 1 - (j : ℕ))
        = ∑ j : Fin d, (Fin.revPerm j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have := j.isLt
          simp [Fin.val_rev]
          omega
      _ = ∑ j : Fin d, (j : ℕ) := Equiv.sum_comp Fin.revPerm (fun j : Fin d ↦ (j : ℕ))
  rw [hrev, Fin.sum_univ_eq_sum_range (fun j ↦ j) d, Finset.sum_range_id, Nat.choose_two_right]

private theorem prod_fin_lt_const (d : ℕ) (c : ℝ) :
    ∏ i : Fin d, ∏ j : Fin d with i < j, c = c ^ d.choose 2 := by
  simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  congr 1
  have hcard : ∀ i : Fin d,
      (Finset.univ.filter fun j : Fin d ↦ i < j).card = d - 1 - (i : ℕ) := fun i ↦ by
    rw [← Finset.card_fin (d - 1 - (i : ℕ))]
    refine Finset.card_bij
      (fun j hj ↦ (⟨(j : ℕ) - (i : ℕ) - 1, by
        have h : (i : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
        have hj_lt := j.isLt
        omega⟩ : Fin (d - 1 - (i : ℕ))))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ by
        have ha' : (i : ℕ) < (a : ℕ) := (Finset.mem_filter.mp ha).2
        have hb' : (i : ℕ) < (b : ℕ) := (Finset.mem_filter.mp hb).2
        ext
        have hval := congrArg Fin.val hab
        simp at hval
        omega)
      (fun t _ ↦ ⟨⟨(i : ℕ) + 1 + t.val, by
          have ht_lt := t.isLt
          have hi_lt := i.isLt
          omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩,
        by ext; simp; omega⟩)
  simp_rw [hcard, sum_fin_sub_one_sub]

private theorem sum_fin_sub_one {M : Type*} [AddCommMonoid M] {d : ℕ} (hd : 1 ≤ d)
    (f : Fin d → M) :
    (∑ j : Fin (d - 1), f ⟨j.val, by omega⟩) + f ⟨d - 1, by omega⟩ = ∑ i : Fin d, f i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Fin.sum_univ_castSucc]
  rfl

private noncomputable def multRatio (d M : ℕ) (β : Fin d → ℕ) : ℝ :=
  (d : ℝ) ^ (-(M : ℝ)) * (M.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)

private noncomputable def vanderScaled (d M : ℕ) (β : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, ∏ j : Fin d with i < j, (((β i : ℝ) - (β j : ℝ)) / Real.sqrt M) ^ 2

private noncomputable def betaWeight (d M : ℕ) (β : Fin d → ℕ) : ℝ :=
  (multRatio d M β * (M : ℝ) ^ ((d - 1 : ℝ) / 2)) ^ 2 * vanderScaled d M β

private theorem betaWeight_nonneg (d M : ℕ) (β : Fin d → ℕ) : 0 ≤ betaWeight d M β := by
  unfold betaWeight vanderScaled
  exact mul_nonneg (sq_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)

private theorem card_avoidsFinset_increasingPerm_factor {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    ((avoidsFinset n (PatternPerm.increasingPerm k (by omega))).card : ℝ) =
      ((1 / ((k - 1).factorial : ℝ)) * ((k - 1 : ℕ) : ℝ) ^ (2 * (k - 1).choose 2)) *
        ((k - 1 : ℝ) ^ (2 * n)) *
        (((n.factorial : ℝ) / (((n + (k - 1).choose 2).factorial : ℝ))) ^ 2 *
          ((n + (k - 1).choose 2 : ℕ) : ℝ) ^
            (((k - 1).choose 2 : ℝ) - ((k - 1 : ℕ) - 1 : ℝ) / 2)) *
        (((n + (k - 1).choose 2 : ℕ) : ℝ) ^ (-(((k - 1 : ℕ) - 1 : ℝ) / 2)) *
          ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k - 1)))
              (n + (k - 1).choose 2),
            betaWeight (k - 1) (n + (k - 1).choose 2) β) := by
  set d := k - 1
  set C := d.choose 2
  set M := n + C
  have hd : 2 ≤ d := by omega
  have hC : 1 ≤ C := by
    have h2 : (2 : ℕ).choose 2 = 1 := by decide
    exact h2 ▸ Nat.choose_le_choose 2 hd
  have hM : 1 ≤ M := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hM_fac_ne : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hd_cast : (d : ℝ) = (k - 1 : ℝ) := by
    dsimp [d]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [card_avoidsFinset_increasingPerm_eq_sum_betaNumber (by omega)]
  change (1 / (d.factorial : ℝ)) *
      ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) M,
        ((n.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)) ^ 2 *
          ∏ i : Fin d, ∏ j : Fin d with i < j, ((β i : ℝ) - (β j : ℝ)) ^ 2 = _
  have hterm : ∀ β : Fin d → ℕ,
      ((n.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)) ^ 2 *
          ∏ i : Fin d, ∏ j : Fin d with i < j, ((β i : ℝ) - (β j : ℝ)) ^ 2 =
        ((d : ℝ) ^ (2 * C) * (k - 1 : ℝ) ^ (2 * n) *
          (((n.factorial : ℝ) / (M.factorial : ℝ)) ^ 2 *
            (M : ℝ) ^ ((C : ℝ) - (d - 1 : ℝ) / 2)) *
          (M : ℝ) ^ (-((d - 1 : ℝ) / 2))) * betaWeight d M β := by
    intro β
    have hfac : (n.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ) =
        ((n.factorial : ℝ) / (M.factorial : ℝ)) * (d : ℝ) ^ M * multRatio d M β := by
      unfold multRatio
      have hd_rpow : (d : ℝ) ^ (-(M : ℝ)) * (d : ℝ) ^ M = 1 := by
        rw [← Real.rpow_natCast (d : ℝ) M, ← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero]
      calc (n.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)
          = ((n.factorial : ℝ) / (M.factorial : ℝ)) *
              ((M.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)) * 1 := by
              field_simp [hM_fac_ne]
        _ = ((n.factorial : ℝ) / (M.factorial : ℝ)) *
              ((M.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)) *
              ((d : ℝ) ^ (-(M : ℝ)) * (d : ℝ) ^ M) := by rw [hd_rpow]
        _ = ((n.factorial : ℝ) / (M.factorial : ℝ)) * (d : ℝ) ^ M *
              ((d : ℝ) ^ (-(M : ℝ)) * (M.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)) := by
              ring
    have hvan :
        ∏ i : Fin d, ∏ j : Fin d with i < j, ((β i : ℝ) - (β j : ℝ)) ^ 2 =
          (M : ℝ) ^ C * vanderScaled d M β := by
      unfold vanderScaled
      have hsq : ∀ i j : Fin d, ((β i : ℝ) - (β j : ℝ)) ^ 2 =
          (M : ℝ) * (((β i : ℝ) - (β j : ℝ)) / Real.sqrt M) ^ 2 := fun i j ↦ by
        rw [div_pow, Real.sq_sqrt hM_pos.le]
        field_simp [hM_pos.ne']
      simp_rw [hsq, Finset.prod_mul_distrib, prod_fin_lt_const]
      rfl
    have hd_pow : ((d : ℝ) ^ M) ^ 2 = (d : ℝ) ^ (2 * C) * (k - 1 : ℝ) ^ (2 * n) := by
      rw [← hd_cast, show M = C + n by omega, pow_add, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm C 2, mul_comm n 2]
    have hM_pow : (M : ℝ) ^ C =
        ((M : ℝ) ^ ((d - 1 : ℝ) / 2)) ^ 2 *
          (M : ℝ) ^ ((C : ℝ) - (d - 1 : ℝ) / 2) *
          (M : ℝ) ^ (-((d - 1 : ℝ) / 2)) := by
      have h1 : ((M : ℝ) ^ ((d - 1 : ℝ) / 2)) ^ 2 = (M : ℝ) ^ ((d - 1 : ℝ)) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hM_pos.le]
        congr 1; ring
      rw [h1, ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos, ← Real.rpow_natCast (M : ℝ) C]
      congr 1; ring
    rw [hfac, hvan, mul_pow, mul_pow, hd_pow, hM_pow]
    unfold betaWeight
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

private theorem factorial_ratio_mul_pow_tendsto (C : ℕ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (2 * C) * ((n.factorial : ℝ) / ((n + C).factorial : ℝ)) ^ 2)
      atTop (𝓝 1) := by
  have hsingle : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ C * ((n.factorial : ℝ) / ((n + C).factorial : ℝ))) atTop (𝓝 1) := by
    have hfac_eq : ∀ n : ℕ, (n + C).factorial =
        n.factorial * ∏ j ∈ Finset.range C, (n + j + 1) := by
      intro n
      induction C with
      | zero => simp
      | succ c ih =>
        rw [Finset.prod_range_succ, ← Nat.add_assoc, Nat.factorial_succ, ih]
        ring
    have h_ev : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ C * ((n.factorial : ℝ) / ((n + C).factorial : ℝ)) =
          ∏ j ∈ Finset.range C, ((n : ℝ) / ((n : ℝ) + j + 1)) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [hfac_eq n, Nat.cast_mul, Nat.cast_prod]
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hprod_ne : (∏ j ∈ Finset.range C, ((n + j + 1 : ℕ) : ℝ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
        exact Nat.cast_ne_zero.mpr (by omega)
      have hcast : ∏ j ∈ Finset.range C, ((n + j + 1 : ℕ) : ℝ) =
          ∏ j ∈ Finset.range C, ((n : ℝ) + j + 1) := by
        refine Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
      rw [hcast] at hprod_ne ⊢
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      field_simp [hnf, hprod_ne]
    have hlim : Tendsto (fun n : ℕ ↦
        ∏ j ∈ Finset.range C, ((n : ℝ) / ((n : ℝ) + j + 1))) atTop (𝓝 1) := by
      have hfactor : ∀ j : ℕ,
          Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + j + 1)) atTop (𝓝 1) := fun j ↦ by
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((j : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
          have := (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (j : ℝ) + 1)).div_atTop tendsto_natCast_atTop_atTop)
          simpa using this
        have hrec := hinv.inv₀ one_ne_zero
        rw [inv_one] at hrec
        refine hrec.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        field_simp [hn_pos.ne']
        ring
      simpa using tendsto_finsetProd (Finset.range C) fun j _ ↦ hfactor j
    exact hlim.congr' (h_ev.mono fun _ h ↦ h.symm)
  have hsq := hsingle.pow 2
  rw [one_pow] at hsq
  refine hsq.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [mul_pow, ← pow_mul, mul_comm C 2]

private theorem prefactor_isEquivalent {k : ℕ} (hk : 3 ≤ k) :
    (fun n : ℕ ↦
      ((n.factorial : ℝ) / (((n + (k - 1).choose 2).factorial : ℝ))) ^ 2 *
        ((n + (k - 1).choose 2 : ℕ) : ℝ) ^
          (((k - 1).choose 2 : ℝ) - ((k - 1 : ℕ) - 1 : ℝ) / 2))
      ~[Filter.atTop]
    (fun n : ℕ ↦ (n : ℝ) ^ (-(((k : ℝ) ^ 2 - 2 * k) / 2))) := by
  set d := k - 1
  set C := d.choose 2
  set α : ℝ := (C : ℝ) - (d - 1 : ℝ) / 2
  have hd : 2 ≤ d := by omega
  have hC_eq : (C : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    dsimp [C]
    rw [Nat.choose_two_right]
    have hle : 1 ≤ d := by omega
    have hd_sub : (d * (d - 1) : ℕ) = 2 * ((d * (d - 1)) / 2) := by
      have heven : 2 ∣ d * (d - 1) := Nat.even_mul_pred_self d |>.two_dvd
      exact (Nat.mul_div_cancel' heven).symm
    have hcast : ((d * (d - 1) : ℕ) : ℝ) = 2 * (((d * (d - 1)) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hd_sub
    rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_one] at hcast
    linarith
  have hd_cast : (d : ℝ) = (k : ℝ) - 1 := by
    dsimp [d]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hexp_eq : -(2 * (C : ℝ)) + α = -(((k : ℝ) ^ 2 - 2 * k) / 2) := by
    dsimp [α]
    rw [hC_eq, hd_cast]
    ring
  have hratio_add : Tendsto (fun n : ℕ ↦ (((n + C : ℕ) : ℝ) / (n : ℝ)) ^ α) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n + C : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (C : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := (C : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      push_cast
      field_simp [hn_pos.ne']
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ α) 1 :=
      Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)
    simpa [Function.comp_def] using hcont.tendsto.comp hbase
  have hprod := (factorial_ratio_mul_pow_tendsto C).mul hratio_add
  rw [one_mul] at hprod
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hC_nonneg : (0 : ℝ) ≤ (n + C : ℕ) := by positivity
  rw [Pi.div_apply, Real.div_rpow hC_nonneg hn_pos.le, ← Real.rpow_natCast (n : ℝ) (2 * C),
    Nat.cast_mul, Nat.cast_ofNat]
  have hcombine : (n : ℝ) ^ ((2 : ℝ) * C) * ((n : ℝ) ^ α)⁻¹ *
      (n : ℝ) ^ (-(((k : ℝ) ^ 2 - 2 * k) / 2)) = 1 := by
    rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    have hex : (2 : ℝ) * C + -α + -(((k : ℝ) ^ 2 - 2 * k) / 2) = 0 := by
      rw [← hexp_eq]
      ring
    rw [hex, Real.rpow_zero]
  have heq : (n : ℝ) ^ ((2 : ℝ) * C) * ((n : ℝ) ^ α)⁻¹ =
      ((n : ℝ) ^ (-(((k : ℝ) ^ 2 - 2 * k) / 2)))⁻¹ :=
    eq_inv_of_mul_eq_one_left hcombine
  calc (n : ℝ) ^ ((2 : ℝ) * C) * ((n.factorial : ℝ) / ((n + C).factorial : ℝ)) ^ 2 *
        (((n + C : ℕ) : ℝ) ^ α / (n : ℝ) ^ α)
      = ((n.factorial : ℝ) / ((n + C).factorial : ℝ)) ^ 2 * ((n + C : ℕ) : ℝ) ^ α *
          ((n : ℝ) ^ ((2 : ℝ) * C) * ((n : ℝ) ^ α)⁻¹) := by ring
    _ = ((n.factorial : ℝ) / ((n + C).factorial : ℝ)) ^ 2 * ((n + C : ℕ) : ℝ) ^ α /
          (n : ℝ) ^ (-(((k : ℝ) ^ 2 - 2 * k) / 2)) := by
        rw [div_eq_mul_inv (a := _ * ((n + C : ℕ) : ℝ) ^ α), ← heq]

/-! ### Tail bound on non-bulk beta-numbers -/

private theorem card_piAntidiag_le (d M : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin d)) M).card ≤ (M + 1) ^ d := by
  let box : Finset (Fin d → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (M + 1)
  have hsub : Finset.piAntidiag (Finset.univ : Finset (Fin d)) M ⊆ box := by
    intro β hβ
    rw [Finset.mem_piAntidiag] at hβ
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hi : β i ≤ ∑ j : Fin d, β j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [hβ.1] at hi
    exact Nat.lt_succ_of_le hi
  calc (Finset.piAntidiag (Finset.univ : Finset (Fin d)) M).card
      ≤ box.card := Finset.card_le_card hsub
    _ = (M + 1) ^ d := by simp [box]

private theorem tail_sum_tendsto_zero {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ ↦
      ((n + d.choose 2 : ℕ) : ℝ) ^ (-((d - 1 : ℝ) / 2)) *
        ∑ β ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + d.choose 2)).filter
            (fun β ↦ ¬ ∀ i : Fin d, ((n + d.choose 2 : ℕ) : ℝ) / (2 * d) ≤ β i),
          betaWeight d (n + d.choose 2) β)
      atTop (𝓝 0) := by
  set C := d.choose 2
  have hC : 1 ≤ C := by
    have h2 : (2 : ℕ).choose 2 = 1 := by decide
    exact h2 ▸ Nat.choose_le_choose 2 hd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let tailTerm : ℕ → ℝ := fun n ↦
    let M : ℕ := n + C
    ((16 : ℝ) * (2 : ℝ) ^ d) * (M : ℝ) ^ (C + 2 * d + 1) *
      Real.exp (-(1 / (4 * (d : ℝ) ^ 2)) * (M : ℝ))
  have h_le : ∀ n : ℕ,
      0 ≤ ((n + C : ℕ) : ℝ) ^ (-((d - 1 : ℝ) / 2)) *
        ∑ β ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + C)).filter
            (fun β ↦ ¬ ∀ i : Fin d, ((n + C : ℕ) : ℝ) / (2 * d) ≤ β i),
          betaWeight d (n + C) β ∧
      ((n + C : ℕ) : ℝ) ^ (-((d - 1 : ℝ) / 2)) *
        ∑ β ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + C)).filter
            (fun β ↦ ¬ ∀ i : Fin d, ((n + C : ℕ) : ℝ) / (2 * d) ≤ β i),
          betaWeight d (n + C) β ≤ tailTerm n := by
    intro n
    set M := n + C
    have hM : 1 ≤ M := by omega
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hM_pos : (0 : ℝ) < M := by linarith
    set tail := (Finset.piAntidiag (Finset.univ : Finset (Fin d)) M).filter
      (fun β ↦ ¬ ∀ i : Fin d, (M : ℝ) / (2 * d) ≤ β i)
    refine ⟨mul_nonneg (Real.rpow_nonneg hM_pos.le _)
        (Finset.sum_nonneg fun β _ ↦ betaWeight_nonneg d M β), ?_⟩
    have hterm_ub : ∀ β ∈ tail,
        (M : ℝ) ^ (-((d - 1 : ℝ) / 2)) * betaWeight d M β ≤
          16 * (M : ℝ) ^ (C + d + 1) * Real.exp (-(1 / (4 * (d : ℝ) ^ 2)) * M) := by
      intro β hβ
      rw [Finset.mem_filter, Finset.mem_piAntidiag] at hβ
      rcases hβ with ⟨⟨hsum, _⟩, hnot⟩
      push Not at hnot
      rcases hnot with ⟨i₀, hi₀⟩
      have hexp_sum : (M : ℝ) / (8 * (d : ℝ) ^ 2) ≤
          ∑ i : Fin d, ((β i : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M) := by
        have hsingle : ((β i₀ : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M) ≤
            ∑ i : Fin d, ((β i : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M) :=
          Finset.single_le_sum (f := fun i : Fin d ↦ ((β i : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M))
            (fun _ _ ↦ by positivity) (Finset.mem_univ i₀)
        have hhalf : (M : ℝ) / d = 2 * ((M : ℝ) / (2 * d)) := by ring
        have hdiff : (M : ℝ) / (2 * d) ≤ (M : ℝ) / d - (β i₀ : ℝ) := by linarith [hhalf]
        have hsq : ((M : ℝ) / (2 * d)) ^ 2 ≤ ((β i₀ : ℝ) - (M : ℝ) / d) ^ 2 := by
          have : ((β i₀ : ℝ) - (M : ℝ) / d) ^ 2 = ((M : ℝ) / d - (β i₀ : ℝ)) ^ 2 := by ring
          rw [this]
          exact pow_le_pow_left₀ (by positivity) hdiff 2
        have hdiv : ((M : ℝ) / (2 * d)) ^ 2 / (2 * M) ≤
            ((β i₀ : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M) :=
          div_le_div_of_nonneg_right hsq (by positivity)
        have heq : ((M : ℝ) / (2 * d)) ^ 2 / (2 * M) = (M : ℝ) / (8 * (d : ℝ) ^ 2) := by
          field_simp [hd_pos.ne', hM_pos.ne']
          ring
        linarith [heq]
      have hmult : 0 ≤ multRatio d M β ∧
          multRatio d M β ≤ 4 * Real.sqrt M * Real.exp (-((M : ℝ) / (8 * (d : ℝ) ^ 2))) := by
        refine ⟨?_, ?_⟩
        · unfold multRatio; positivity
        · calc multRatio d M β
              ≤ 4 * Real.sqrt M *
                  Real.exp (- ∑ i : Fin d, ((β i : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M)) :=
                Real.multinomial_uniform_le hd hM hsum
            _ ≤ 4 * Real.sqrt M * Real.exp (-((M : ℝ) / (8 * (d : ℝ) ^ 2))) := by
                gcongr
      have hmult_sq : (multRatio d M β) ^ 2 ≤
          16 * (M : ℝ) * Real.exp (-(1 / (4 * (d : ℝ) ^ 2)) * M) := by
        calc (multRatio d M β) ^ 2
            ≤ (4 * Real.sqrt M * Real.exp (-((M : ℝ) / (8 * (d : ℝ) ^ 2)))) ^ 2 :=
              pow_le_pow_left₀ hmult.1 hmult.2 2
          _ = 16 * (M : ℝ) * Real.exp (-(1 / (4 * (d : ℝ) ^ 2)) * M) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hM_pos.le, ← exp_natCast_mul]
              congr 1
              · ring
              · congr 1; push_cast; ring
      have hvan_ub : vanderScaled d M β ≤ (M : ℝ) ^ C := by
        unfold vanderScaled
        have hle_each : ∀ i j : Fin d,
            (((β i : ℝ) - (β j : ℝ)) / Real.sqrt M) ^ 2 ≤ (M : ℝ) := fun i j ↦ by
          have hi : (β i : ℝ) ≤ M := by
            exact_mod_cast (Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i)).trans_eq hsum
          have hj : (β j : ℝ) ≤ M := by
            exact_mod_cast (Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ j)).trans_eq hsum
          have habs : |(β i : ℝ) - (β j : ℝ)| ≤ M := by
            rw [abs_le]; constructor <;> linarith
          have hsq : ((β i : ℝ) - (β j : ℝ)) ^ 2 ≤ (M : ℝ) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [div_pow, Real.sq_sqrt hM_pos.le, div_le_iff₀ hM_pos]
          linarith
        calc ∏ i : Fin d, ∏ j : Fin d with i < j,
                (((β i : ℝ) - (β j : ℝ)) / Real.sqrt M) ^ 2
            ≤ ∏ i : Fin d, ∏ j : Fin d with i < j, (M : ℝ) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
                Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hle_each i j
          _ = (M : ℝ) ^ C := prod_fin_lt_const d (M : ℝ)
      have hM_rpow : (M : ℝ) ^ (-((d - 1 : ℝ) / 2)) *
          ((M : ℝ) ^ ((d - 1 : ℝ) / 2)) ^ 2 = (M : ℝ) ^ ((d - 1 : ℝ) / 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hM_pos.le, ← Real.rpow_add hM_pos]
        congr 1; ring
      have hM_pow_ub : (M : ℝ) ^ ((d - 1 : ℝ) / 2) * (M : ℝ) * (M : ℝ) ^ C ≤
          (M : ℝ) ^ (C + d + 1) := by
        have hM_lhs : (M : ℝ) ^ ((d - 1 : ℝ) / 2) * (M : ℝ) * (M : ℝ) ^ C =
            (M : ℝ) ^ (((d - 1 : ℝ) / 2) + 1 + (C : ℝ)) := by
          rw [← Real.rpow_natCast (M : ℝ) C,
            show (M : ℝ) ^ ((d - 1 : ℝ) / 2) * (M : ℝ) =
              (M : ℝ) ^ ((d - 1 : ℝ) / 2) * (M : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
        rw [hM_lhs, ← Real.rpow_natCast (M : ℝ) (C + d + 1)]
        refine Real.rpow_le_rpow_of_exponent_le hM1 ?_
        push_cast
        linarith
      have hvan_nn : 0 ≤ vanderScaled d M β := by unfold vanderScaled; positivity
      calc (M : ℝ) ^ (-((d - 1 : ℝ) / 2)) * betaWeight d M β
          = ((M : ℝ) ^ (-((d - 1 : ℝ) / 2)) * ((M : ℝ) ^ ((d - 1 : ℝ) / 2)) ^ 2) *
              (multRatio d M β) ^ 2 * vanderScaled d M β := by
            unfold betaWeight; ring
        _ = (M : ℝ) ^ ((d - 1 : ℝ) / 2) * (multRatio d M β) ^ 2 * vanderScaled d M β := by
            rw [hM_rpow]
        _ ≤ (M : ℝ) ^ ((d - 1 : ℝ) / 2) *
              (16 * (M : ℝ) * Real.exp (-(1 / (4 * (d : ℝ) ^ 2)) * M)) * (M : ℝ) ^ C := by
            gcongr
        _ = 16 * ((M : ℝ) ^ ((d - 1 : ℝ) / 2) * (M : ℝ) * (M : ℝ) ^ C) *
              Real.exp (-(1 / (4 * (d : ℝ) ^ 2)) * M) := by ring
        _ ≤ 16 * (M : ℝ) ^ (C + d + 1) * Real.exp (-(1 / (4 * (d : ℝ) ^ 2)) * M) := by
            gcongr
    have hcard : (tail.card : ℝ) ≤ (2 : ℝ) ^ d * (M : ℝ) ^ d := by
      have hc1 : tail.card ≤ (M + 1) ^ d :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_piAntidiag_le d M)
      have hc2 : (M + 1 : ℕ) ≤ 2 * M := by omega
      have hc3 : tail.card ≤ (2 * M) ^ d := hc1.trans (Nat.pow_le_pow_left hc2 d)
      have hcR : (tail.card : ℝ) ≤ ((2 * M : ℕ) : ℝ) ^ d := by exact_mod_cast hc3
      simpa [Nat.cast_mul, mul_pow] using hcR
    calc (M : ℝ) ^ (-((d - 1 : ℝ) / 2)) * ∑ β ∈ tail, betaWeight d M β
        = ∑ β ∈ tail, (M : ℝ) ^ (-((d - 1 : ℝ) / 2)) * betaWeight d M β := Finset.mul_sum _ _ _
      _ ≤ ∑ _β ∈ tail, (16 * (M : ℝ) ^ (C + d + 1) * Real.exp (-(1 / (4 * (d : ℝ) ^ 2)) * M)) :=
          Finset.sum_le_sum fun β hβ ↦ hterm_ub β hβ
      _ = (tail.card : ℝ) *
            (16 * (M : ℝ) ^ (C + d + 1) * Real.exp (-(1 / (4 * (d : ℝ) ^ 2)) * M)) := by
          simp
      _ ≤ ((2 : ℝ) ^ d * (M : ℝ) ^ d) *
            (16 * (M : ℝ) ^ (C + d + 1) * Real.exp (-(1 / (4 * (d : ℝ) ^ 2)) * M)) := by
          gcongr
      _ = tailTerm n := by
          dsimp [tailTerm]
          rw [show C + 2 * d + 1 = d + (C + d + 1) by omega, pow_add]
          ring
  have htail_lim : Tendsto tailTerm atTop (𝓝 0) := by
    let c : ℝ := 1 / (4 * (d : ℝ) ^ 2)
    have hc_pos : 0 < c := by positivity
    have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (C + 2 * d + 1)
    have hM_top : Tendsto (fun n : ℕ ↦ c * ((n + C : ℕ) : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc_pos
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat C))
    have hcomp := hbase.comp hM_top
    have hscaled : Tendsto (fun n : ℕ ↦
        ((16 : ℝ) * (2 : ℝ) ^ d / c ^ (C + 2 * d + 1)) *
          ((c * ((n + C : ℕ) : ℝ)) ^ (C + 2 * d + 1) *
            Real.exp (-(c * ((n + C : ℕ) : ℝ))))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (16 : ℝ) * (2 : ℝ) ^ d / c ^ (C + 2 * d + 1))).mul
        hcomp
    refine hscaled.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp [tailTerm]
    rw [mul_pow]
    have hc_ne : c ^ (C + 2 * d + 1) ≠ 0 := by positivity
    field_simp [hc_ne]
    congr 1; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_lim
    (Filter.Eventually.of_forall fun n ↦ (h_le n).1)
    (Filter.Eventually.of_forall fun n ↦ (h_le n).2)

/-! ### Scaled lattice boxes and dominated convergence for the bulk sum -/

private noncomputable def betaBox (d M : ℕ) (β : Fin d → ℕ) : Set (Fin (d - 1) → ℝ) :=
  Set.pi (_root_.Set.univ : Set (Fin (d - 1))) fun j : Fin (d - 1) ↦
    Set.Ico (((β ⟨j.val, by omega⟩ : ℝ) - (M : ℝ) / d) / Real.sqrt M)
      (((β ⟨j.val, by omega⟩ : ℝ) + 1 - (M : ℝ) / d) / Real.sqrt M)

private theorem measurableSet_betaBox (d M : ℕ) (β : Fin d → ℕ) :
    MeasurableSet (betaBox d M β) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private theorem volume_betaBox {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) (β : Fin d → ℕ) :
    volume (betaBox d M β) < ⊤ ∧
      (volume (betaBox d M β)).toReal = (M : ℝ) ^ (-((d - 1 : ℝ) / 2)) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have ha_le : (fun j : Fin (d - 1) ↦
      ((β ⟨j.val, by omega⟩ : ℝ) - (M : ℝ) / d) / Real.sqrt M) ≤
      (fun j : Fin (d - 1) ↦
        ((β ⟨j.val, by omega⟩ : ℝ) + 1 - (M : ℝ) / d) / Real.sqrt M) := fun j ↦ by
    apply div_le_div_of_nonneg_right _ hsqrt_pos.le
    linarith
  have hvol : volume (betaBox d M β) =
      ∏ _j : Fin (d - 1), ENNReal.ofReal (1 / Real.sqrt M) := by
    unfold betaBox
    rw [Real.volume_pi_Ico]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    field_simp [hsqrt_pos.ne']
    ring
  have hlt : volume (betaBox d M β) < ⊤ := by
    rw [hvol]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have htoReal : (volume (betaBox d M β)).toReal = (M : ℝ) ^ (-((d - 1 : ℝ) / 2)) := by
    unfold betaBox
    rw [Real.volume_pi_Ico_toReal ha_le]
    have hdiff : ∀ j : Fin (d - 1),
        ((β ⟨j.val, by omega⟩ : ℝ) + 1 - (M : ℝ) / d) / Real.sqrt M -
          ((β ⟨j.val, by omega⟩ : ℝ) - (M : ℝ) / d) / Real.sqrt M = 1 / Real.sqrt M := fun j ↦ by
      field_simp [hsqrt_pos.ne']
      ring
    simp_rw [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hM_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hM_pos.le]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  exact ⟨hlt, htoReal⟩

private theorem eq_latticeRoundBeta_of_mem_betaBox {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M)
    {β : Fin d → ℕ} (hβ : ∑ i : Fin d, β i = M) {y : Fin (d - 1) → ℝ}
    (hy : y ∈ betaBox d M β) :
    β = Real.latticeRoundBeta d M y := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hcoord : ∀ j : Fin (d - 1),
      Nat.floor ((M : ℝ) / d + Real.sqrt M * y j) = β ⟨j.val, by omega⟩ := fun j ↦ by
    have hj := hy j (Set.mem_univ j)
    dsimp only [Set.mem_Ico] at hj
    have hlo : (β ⟨j.val, by omega⟩ : ℝ) ≤ (M : ℝ) / d + Real.sqrt M * y j := by
      have h1 := (div_le_iff₀ hsqrt_pos).mp hj.1
      linarith
    have hhi : (M : ℝ) / d + Real.sqrt M * y j < (β ⟨j.val, by omega⟩ : ℝ) + 1 := by
      have h2 := (lt_div_iff₀ hsqrt_pos).mp hj.2
      linarith
    exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo)).mpr ⟨hlo, hhi⟩
  funext i
  by_cases hi : (i : ℕ) < d - 1
  · simp only [Real.latticeRoundBeta_def, hi, ↓reduceDIte, hcoord ⟨i.val, hi⟩]
  · have hi_eq : (i : ℕ) = d - 1 := by omega
    simp only [Real.latticeRoundBeta_def, hi, ↓reduceDIte]
    have hsum_split := sum_fin_sub_one (by omega : 1 ≤ d) β
    rw [hβ] at hsum_split
    have hbi : β i = β ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :=
      congrArg β (Fin.ext hi_eq)
    rw [hbi]
    simp_rw [hcoord]
    omega

private noncomputable def bulkIntegrand (d M : ℕ) (y : Fin (d - 1) → ℝ) : ℝ :=
  ∑ β ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) M).filter
      (fun β ↦ ∀ i : Fin d, (M : ℝ) / (2 * d) ≤ β i),
    (betaBox d M β).indicator (fun _ ↦ betaWeight d M β) y

private theorem measurable_bulkIntegrand (d M : ℕ) : Measurable (bulkIntegrand d M) := by
  unfold bulkIntegrand
  refine Finset.measurable_sum _ fun β _ ↦ ?_
  exact measurable_const.indicator (measurableSet_betaBox d M β)

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | @insert i s hi ih =>
    have hi_int : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hs_int : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨hsum_int, hsum_eq⟩ := ih hs_int
    refine ⟨?_, ?_⟩
    · exact (hi_int.add hsum_int).congr
        (Filter.Eventually.of_forall fun a ↦ by simp [Finset.sum_insert hi])
    · simp only [Finset.sum_insert hi]
      rw [MeasureTheory.integral_add hi_int hsum_int, hsum_eq]

private theorem integral_bulkIntegrand {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) :
    ∫ y : Fin (d - 1) → ℝ, bulkIntegrand d M y =
      (M : ℝ) ^ (-((d - 1 : ℝ) / 2)) *
        ∑ β ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) M).filter
            (fun β ↦ ∀ i : Fin d, (M : ℝ) / (2 * d) ≤ β i),
          betaWeight d M β := by
  unfold bulkIntegrand
  set bulk := (Finset.piAntidiag (Finset.univ : Finset (Fin d)) M).filter
    (fun β ↦ ∀ i : Fin d, (M : ℝ) / (2 * d) ≤ β i)
  have hint : ∀ β ∈ bulk,
      Integrable ((betaBox d M β).indicator (fun _ ↦ betaWeight d M β))
        (volume : Measure (Fin (d - 1) → ℝ)) := fun β _ ↦ by
    rw [integrable_indicator_iff (measurableSet_betaBox d M β)]
    exact integrableOn_const (volume_betaBox hd hM β).1.ne
  rw [(integral_finset_sum_real bulk hint).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [integral_indicator (measurableSet_betaBox d M β), setIntegral_const, smul_eq_mul,
    Measure.real_def, (volume_betaBox hd hM β).2]

private theorem bulkIntegrand_eq_of_mem {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M)
    {β₀ : Fin d → ℕ}
    (hβ₀ : β₀ ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) M).filter
      (fun β ↦ ∀ i : Fin d, (M : ℝ) / (2 * d) ≤ β i))
    {y : Fin (d - 1) → ℝ} (hy : y ∈ betaBox d M β₀) :
    bulkIntegrand d M y = betaWeight d M β₀ := by
  unfold bulkIntegrand
  rw [Finset.sum_eq_single β₀]
  · rw [Set.indicator_of_mem hy]
  · intro β hβ hne
    by_cases hyβ : y ∈ betaBox d M β
    · have hsum0 : ∑ i, β₀ i = M := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hβ₀).1).1
      have hsum1 : ∑ i, β i = M := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hβ).1).1
      have heq0 := eq_latticeRoundBeta_of_mem_betaBox hd hM hsum0 hy
      have heq1 := eq_latticeRoundBeta_of_mem_betaBox hd hM hsum1 hyβ
      exact absurd (heq1.trans heq0.symm) hne
    · rw [Set.indicator_of_notMem hyβ]
  · intro hnot
    exact absurd hβ₀ hnot

private theorem bulkIntegrand_eq_zero_of_notMem {d M : ℕ}
    {y : Fin (d - 1) → ℝ}
    (hnot : ∀ β ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) M).filter
      (fun β ↦ ∀ i : Fin d, (M : ℝ) / (2 * d) ≤ β i), y ∉ betaBox d M β) :
    bulkIntegrand d M y = 0 := by
  unfold bulkIntegrand
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  rw [Set.indicator_of_notMem (hnot β hβ)]

private theorem bulkIntegrand_nonneg (d M : ℕ) (y : Fin (d - 1) → ℝ) :
    0 ≤ bulkIntegrand d M y := by
  unfold bulkIntegrand
  exact Finset.sum_nonneg fun β _ ↦ Set.indicator_nonneg (fun _ _ ↦ betaWeight_nonneg d M β) _

private theorem pow_mul_exp_neg_half_le (C : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ C * Real.exp (-x / 2) ≤ (2 * C : ℝ) ^ C := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simpa using Real.exp_le_one_iff.mpr (by linarith : -x / 2 ≤ 0)
  · have h2C : (0 : ℝ) < 2 * C := by positivity
    have hlin : x / (2 * C) ≤ Real.exp (x / (2 * C)) := by
      linarith [Real.add_one_le_exp (x / (2 * C))]
    have hpow := pow_le_pow_left₀ (div_nonneg hx h2C.le) hlin C
    rw [div_pow, ← exp_natCast_mul] at hpow
    have hexp_eq : (C : ℝ) * (x / (2 * C)) = x / 2 := by
      have hC_ne : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
      field_simp [hC_ne]
    rw [show (C : ℕ) * (x / (2 * C)) = (C : ℝ) * (x / (2 * C)) by rfl, hexp_eq] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-x / 2)).le
    have hcancel : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
      rw [← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero]
    rw [hcancel, div_mul_eq_mul_div, div_le_one (pow_pos h2C C)] at hmul
    exact hmul

private noncomputable def domConstant (d : ℕ) : ℝ :=
  16 * (d : ℝ) ^ d * 4 ^ (d.choose 2) * (2 * (d.choose 2 : ℝ)) ^ (d.choose 2) *
    Real.exp (((d - 1 : ℕ) : ℝ) / 2)

private noncomputable def domBound (d : ℕ) (y : Fin (d - 1) → ℝ) : ℝ :=
  domConstant d * ∏ j : Fin (d - 1), Real.exp (-(y j) ^ 2 / 4)

private theorem domBound_nonneg (d : ℕ) (y : Fin (d - 1) → ℝ) : 0 ≤ domBound d y := by
  unfold domBound domConstant
  positivity

private theorem integrable_domBound (d : ℕ) :
    Integrable (domBound d) (volume : Measure (Fin (d - 1) → ℝ)) := by
  unfold domBound
  have h1d : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4)) volume := by
    have heq : (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4)) =
        (fun t : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
      funext fun t ↦ by ring_nf
    rw [heq]
    exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have hpi : Integrable (fun y : Fin (d - 1) → ℝ ↦ ∏ j : Fin (d - 1), Real.exp (-(y j) ^ 2 / 4))
      (Measure.pi fun _ ↦ volume) :=
    MeasureTheory.Integrable.fintype_prod fun _ ↦ h1d
  rw [← MeasureTheory.volume_pi] at hpi
  exact hpi.const_mul (domConstant d)

private theorem bulkIntegrand_le_domBound {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M)
    (y : Fin (d - 1) → ℝ) :
    ‖bulkIntegrand d M y‖ ≤ domBound d y := by
  rw [Real.norm_of_nonneg (bulkIntegrand_nonneg d M y)]
  set bulk := (Finset.piAntidiag (Finset.univ : Finset (Fin d)) M).filter
    (fun β ↦ ∀ i : Fin d, (M : ℝ) / (2 * d) ≤ β i)
  by_cases hex : ∃ β ∈ bulk, y ∈ betaBox d M β
  · rcases hex with ⟨β, hβ, hy⟩
    rw [bulkIntegrand_eq_of_mem hd hM hβ hy]
    have hmem := Finset.mem_filter.mp hβ
    have hsum : ∑ i : Fin d, β i = M := (Finset.mem_piAntidiag.mp hmem.1).1
    have hlow : ∀ i : Fin d, (M : ℝ) / (2 * d) ≤ β i := hmem.2
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
    have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hsqrt1 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
    let z : Fin d → ℝ := fun i ↦ ((β i : ℝ) - (M : ℝ) / d) / Real.sqrt M
    let x : ℝ := ∑ i : Fin d, z i ^ 2
    have hx : 0 ≤ x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmult : 0 ≤ multRatio d M β * (M : ℝ) ^ ((d - 1 : ℝ) / 2) ∧
        multRatio d M β * (M : ℝ) ^ ((d - 1 : ℝ) / 2) ≤
          4 * (d : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-x / 2) := by
      have hm_pos : 0 ≤ multRatio d M β * (M : ℝ) ^ ((d - 1 : ℝ) / 2) := by
        unfold multRatio
        positivity
      refine ⟨hm_pos, ?_⟩
      have hst := Real.multinomial_uniform_le_of_lower hd hM hsum hlow
      change multRatio d M β ≤ _ at hst
      have hmul := mul_le_mul_of_nonneg_right hst
        (Real.rpow_nonneg hM_pos.le ((d - 1 : ℝ) / 2))
      have hM_cancel : (M : ℝ) ^ (-((d - 1 : ℝ)) / 2) * (M : ℝ) ^ ((d - 1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hM_pos, show -(d - 1 : ℝ) / 2 + (d - 1 : ℝ) / 2 = 0 by ring,
          Real.rpow_zero]
      have hsum_z : ∑ i : Fin d, ((β i : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M) = x / 2 := by
        dsimp [x, z]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_pow, Real.sq_sqrt hM_pos.le]
        field_simp [hM_pos.ne']
      rw [hsum_z] at hmul
      calc multRatio d M β * (M : ℝ) ^ ((d - 1 : ℝ) / 2)
          ≤ 4 * (d : ℝ) ^ ((d : ℝ) / 2) * (M : ℝ) ^ (-(d - 1 : ℝ) / 2) *
              Real.exp (-(x / 2)) * (M : ℝ) ^ ((d - 1 : ℝ) / 2) := hmul
        _ = 4 * (d : ℝ) ^ ((d : ℝ) / 2) *
              ((M : ℝ) ^ (-(d - 1 : ℝ) / 2) * (M : ℝ) ^ ((d - 1 : ℝ) / 2)) *
              Real.exp (-x / 2) := by ring_nf
        _ = 4 * (d : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-x / 2) := by rw [hM_cancel, mul_one]
    have hmult_sq : (multRatio d M β * (M : ℝ) ^ ((d - 1 : ℝ) / 2)) ^ 2 ≤
        16 * (d : ℝ) ^ d * Real.exp (-x / 2) * Real.exp (-x / 2) := by
      have hd_rpow : ((d : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (d : ℝ) ^ d := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
          show ((d : ℝ) / 2) * 2 = (d : ℝ) by ring, Real.rpow_natCast]
      calc (multRatio d M β * (M : ℝ) ^ ((d - 1 : ℝ) / 2)) ^ 2
          ≤ (4 * (d : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-x / 2)) ^ 2 :=
            pow_le_pow_left₀ hmult.1 hmult.2 2
        _ = 16 * (d : ℝ) ^ d * Real.exp (-x / 2) * Real.exp (-x / 2) := by
            rw [mul_pow, mul_pow, hd_rpow]; ring
    have hvan : vanderScaled d M β ≤ 4 ^ (d.choose 2) * x ^ (d.choose 2) := by
      unfold vanderScaled
      have hpair : ∀ i j : Fin d,
          (((β i : ℝ) - (β j : ℝ)) / Real.sqrt M) ^ 2 ≤ 4 * x := fun i j ↦ by
        have hrew : ((β i : ℝ) - (β j : ℝ)) / Real.sqrt M = z i - z j := by
          dsimp [z]; ring
        have hzi : z i ^ 2 ≤ x :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have hzj : z j ^ 2 ≤ x :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        rw [hrew]
        nlinarith [sq_nonneg (z i + z j)]
      calc ∏ i : Fin d, ∏ j : Fin d with i < j,
              (((β i : ℝ) - (β j : ℝ)) / Real.sqrt M) ^ 2
          ≤ ∏ i : Fin d, ∏ j : Fin d with i < j, (4 * x) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hpair i j
        _ = (4 * x) ^ d.choose 2 := prod_fin_lt_const d (4 * x)
        _ = 4 ^ d.choose 2 * x ^ d.choose 2 := mul_pow 4 x (d.choose 2)
    have hpoly : x ^ d.choose 2 * Real.exp (-x / 2) ≤ (2 * (d.choose 2 : ℝ)) ^ d.choose 2 :=
      pow_mul_exp_neg_half_le (d.choose 2) hx
    have htail_gauss :
        Real.exp (-x / 2) ≤
          Real.exp (((d - 1 : ℕ) : ℝ) / 2) * ∏ j : Fin (d - 1), Real.exp (-(y j) ^ 2 / 4) := by
      have hy_bd : ∀ j : Fin (d - 1),
          -(z ⟨j.val, by omega⟩ ^ 2) / 2 ≤ (1 / 2 : ℝ) - (y j) ^ 2 / 4 := fun j ↦ by
        have hj := hy j (Set.mem_univ j)
        dsimp only [Set.mem_Ico] at hj
        have hlo : z ⟨j.val, by omega⟩ ≤ y j := hj.1
        have hhi : y j < z ⟨j.val, by omega⟩ + 1 := by
          have hsub : ((β ⟨j.val, by omega⟩ : ℝ) + 1 - (M : ℝ) / d) / Real.sqrt M =
              z ⟨j.val, by omega⟩ + 1 / Real.sqrt M := by
            dsimp [z]; ring
          have hinv : 1 / Real.sqrt M ≤ 1 := div_le_one_of_le₀ hsqrt1 (by positivity)
          linarith [hj.2, hsub]
        have hdiff_sq : (y j - z ⟨j.val, by omega⟩) ^ 2 ≤ 1 := by
          have habs : |y j - z ⟨j.val, by omega⟩| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [← sq_abs]
          simpa using pow_le_pow_left₀ (abs_nonneg _) habs 2
        nlinarith [sq_nonneg (y j - 2 * z ⟨j.val, by omega⟩)]
      have hsum_sub : ∑ j : Fin (d - 1), z ⟨j.val, by omega⟩ ^ 2 ≤ x := by
        have hs := sum_fin_sub_one (by omega : 1 ≤ d) (fun i ↦ z i ^ 2)
        have hnn : 0 ≤ z ⟨d - 1, by omega⟩ ^ 2 := sq_nonneg _
        dsimp [x]
        linarith
      have hsum_le : -x / 2 ≤ ∑ j : Fin (d - 1), ((1 / 2 : ℝ) - (y j) ^ 2 / 4) := by
        calc -x / 2
            ≤ -(∑ j : Fin (d - 1), z ⟨j.val, by omega⟩ ^ 2) / 2 := by linarith
          _ = ∑ j : Fin (d - 1), (-(z ⟨j.val, by omega⟩ ^ 2) / 2) := by
              rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
              simp only [neg_div]
          _ ≤ ∑ j : Fin (d - 1), ((1 / 2 : ℝ) - (y j) ^ 2 / 4) :=
              Finset.sum_le_sum fun j _ ↦ hy_bd j
      have hexp_sum :
          Real.exp (∑ j : Fin (d - 1), ((1 / 2 : ℝ) - (y j) ^ 2 / 4)) =
            Real.exp (((d - 1 : ℕ) : ℝ) / 2) *
              ∏ j : Fin (d - 1), Real.exp (-(y j) ^ 2 / 4) := by
        rw [Real.exp_sum]
        have hsplit : ∀ j : Fin (d - 1),
            Real.exp ((1 / 2 : ℝ) - (y j) ^ 2 / 4) =
              Real.exp (1 / 2 : ℝ) * Real.exp (-(y j) ^ 2 / 4) := fun j ↦ by
          rw [← Real.exp_add]; ring_nf
        simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← exp_natCast_mul]
        congr 2
        ring
      exact (Real.exp_le_exp.mpr hsum_le).trans_eq hexp_sum
    calc betaWeight d M β
        = (multRatio d M β * (M : ℝ) ^ ((d - 1 : ℝ) / 2)) ^ 2 * vanderScaled d M β := rfl
      _ ≤ (16 * (d : ℝ) ^ d * Real.exp (-x / 2) * Real.exp (-x / 2)) *
            (4 ^ d.choose 2 * x ^ d.choose 2) := by
          exact mul_le_mul hmult_sq hvan (by unfold vanderScaled; positivity) (by positivity)
      _ = 16 * (d : ℝ) ^ d * 4 ^ d.choose 2 *
            (x ^ d.choose 2 * Real.exp (-x / 2)) * Real.exp (-x / 2) := by ring
      _ ≤ 16 * (d : ℝ) ^ d * 4 ^ d.choose 2 *
            (2 * (d.choose 2 : ℝ)) ^ d.choose 2 *
            (Real.exp (((d - 1 : ℕ) : ℝ) / 2) *
              ∏ j : Fin (d - 1), Real.exp (-(y j) ^ 2 / 4)) := by
          gcongr
      _ = domBound d y := by
          unfold domBound domConstant
          ring
  · push Not at hex
    rw [bulkIntegrand_eq_zero_of_notMem hex]
    exact domBound_nonneg d y

private noncomputable def limitIntegrand (d : ℕ) (y : Fin (d - 1) → ℝ) : ℝ :=
  ((2 * Real.pi) ^ (-(d - 1 : ℝ) / 2) * (d : ℝ) ^ ((d : ℝ) / 2) *
      Real.exp (-((d : ℝ) / 2) * ∑ i : Fin d, Real.zeroSumExt y i ^ 2)) ^ 2 *
    ∏ i : Fin d, ∏ j : Fin d with i < j,
      (Real.zeroSumExt y i - Real.zeroSumExt y j) ^ 2

private theorem eventually_latticeRoundBeta_mem_bulk {d : ℕ} (hd : 2 ≤ d) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) (y : Fin (d - 1) → ℝ) :
    ∀ᶠ n in atTop,
      Real.latticeRoundBeta d (M n) y ∈
        (Finset.piAntidiag (Finset.univ : Finset (Fin d)) (M n)).filter
          (fun β ↦ ∀ i : Fin d, (M n : ℝ) / (2 * d) ≤ β i) ∧
      y ∈ betaBox d (M n) (Real.latticeRoundBeta d (M n) y) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hM_real : Tendsto (fun n ↦ (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have hdiv_sqrt : Tendsto (fun n ↦ Real.sqrt (M n : ℝ) / (M n : ℝ)) atTop (𝓝 0) := by
    have h_ev : ∀ᶠ n in atTop, Real.sqrt (M n : ℝ) / (M n : ℝ) = (Real.sqrt (M n : ℝ))⁻¹ := by
      filter_upwards [hM.eventually (eventually_ge_atTop 1)] with n hn
      have hM_pos : (0 : ℝ) < M n := by exact_mod_cast hn
      have hsq : (M n : ℝ) = Real.sqrt (M n : ℝ) * Real.sqrt (M n : ℝ) :=
        (Real.mul_self_sqrt hM_pos.le).symm
      conv_lhs => arg 2; rw [hsq]
      rw [div_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr hM_pos)]
    exact (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hM_real)).congr'
      (h_ev.mono fun _ h ↦ h.symm)
  have hcoord : ∀ j : Fin (d - 1), ∀ᶠ n in atTop,
      (M n : ℝ) / (2 * d) + 1 ≤ (M n : ℝ) / d + Real.sqrt (M n) * y j := fun j ↦ by
    have hlin : Tendsto (fun n ↦
        (M n : ℝ) * (1 / (2 * d) + (Real.sqrt (M n : ℝ) / (M n : ℝ)) * y j))
        atTop atTop := by
      refine Tendsto.atTop_mul_pos (by positivity : (0 : ℝ) < 1 / (2 * d)) hM_real ?_
      simpa using tendsto_const_nhds.add (hdiv_sqrt.mul tendsto_const_nhds)
    filter_upwards [hlin.eventually (eventually_ge_atTop 1),
      hM.eventually (eventually_ge_atTop 1)] with n hn hMn
    have hM_pos : (0 : ℝ) < M n := by exact_mod_cast hMn
    have heq : (M n : ℝ) / d + Real.sqrt (M n) * y j - (M n : ℝ) / (2 * d) =
        (M n : ℝ) * (1 / (2 * d) + (Real.sqrt (M n : ℝ) / (M n : ℝ)) * y j) := by
      field_simp [hd_pos.ne', hM_pos.ne']
      ring
    linarith [heq]
  have hlast_top : Tendsto (fun n ↦
      (M n : ℝ) / (2 * d) - Real.sqrt (M n : ℝ) * ∑ j : Fin (d - 1), y j) atTop atTop := by
    have hlin : Tendsto (fun n ↦ (M n : ℝ) * (1 / (2 * d) -
        (Real.sqrt (M n : ℝ) / (M n : ℝ)) * ∑ j : Fin (d - 1), y j)) atTop atTop := by
      refine Tendsto.atTop_mul_pos (by positivity : (0 : ℝ) < 1 / (2 * d)) hM_real ?_
      simpa using tendsto_const_nhds.sub (hdiv_sqrt.mul tendsto_const_nhds)
    have h_ev : ∀ᶠ n in atTop,
        (M n : ℝ) / (2 * d) - Real.sqrt (M n : ℝ) * ∑ j : Fin (d - 1), y j =
          (M n : ℝ) * (1 / (2 * d) -
            (Real.sqrt (M n : ℝ) / (M n : ℝ)) * ∑ j : Fin (d - 1), y j) := by
      filter_upwards [hM.eventually (eventually_ge_atTop 1)] with n hMn
      have hM_pos : (0 : ℝ) < M n := by exact_mod_cast hMn
      field_simp [hd_pos.ne', hM_pos.ne']
    exact hlin.congr' (h_ev.mono fun _ h ↦ h.symm)
  filter_upwards [hM.eventually (eventually_ge_atTop 1),
    eventually_all.mpr hcoord,
    hlast_top.eventually (eventually_ge_atTop 0)] with n hMn hjn hlast
  have hM_pos : (0 : ℝ) < M n := by exact_mod_cast hMn
  have hsqrt_pos : 0 < Real.sqrt (M n) := Real.sqrt_pos.mpr hM_pos
  have hfloor_nonneg : ∀ j : Fin (d - 1), 0 ≤ (M n : ℝ) / d + Real.sqrt (M n) * y j :=
    fun j ↦ by linarith [hjn j, show (0 : ℝ) ≤ (M n : ℝ) / (2 * d) by positivity]
  have hfloor_sum :
      ∑ j : Fin (d - 1), Nat.floor ((M n : ℝ) / d + Real.sqrt (M n) * y j) ≤ M n := by
    have hf1 : (∑ j : Fin (d - 1), (Nat.floor ((M n : ℝ) / d + Real.sqrt (M n) * y j) : ℝ)) ≤
        ∑ j : Fin (d - 1), ((M n : ℝ) / d + Real.sqrt (M n) * y j) :=
      Finset.sum_le_sum fun j _ ↦ Nat.floor_le (hfloor_nonneg j)
    have hsum_id : ∑ j : Fin (d - 1), ((M n : ℝ) / d + Real.sqrt (M n) * y j) =
        (M n : ℝ) - (M n : ℝ) / d + Real.sqrt (M n) * ∑ j : Fin (d - 1), y j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sub hd1, Nat.cast_one, sub_mul, one_mul,
        mul_div_cancel₀ _ hd_pos.ne']
    have hsub : (M n : ℝ) - (M n : ℝ) / d + Real.sqrt (M n) * ∑ j : Fin (d - 1), y j ≤
        (M n : ℝ) - (M n : ℝ) / (2 * d) := by
      have : (M n : ℝ) / d - (M n : ℝ) / (2 * d) = (M n : ℝ) / (2 * d) := by
        field_simp [hd_pos.ne']; ring
      linarith
    have hleM : (M n : ℝ) - (M n : ℝ) / (2 * d) ≤ M n := by
      linarith [show (0 : ℝ) ≤ (M n : ℝ) / (2 * d) by positivity]
    exact_mod_cast hf1.trans (hsum_id ▸ hsub.trans hleM)
  have hsum : ∑ i : Fin d, Real.latticeRoundBeta d (M n) y i = M n := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hd1
    subst hm
    rw [Fin.sum_univ_castSucc]
    simp only [Nat.add_sub_cancel, Real.latticeRoundBeta_def, Fin.val_castSucc, Fin.is_lt,
      ↓reduceDIte, Fin.val_last, lt_self_iff_false]
    have hcongr : ∑ x : Fin m, ⌊(M n : ℝ) / ↑(m + 1) + Real.sqrt ↑(M n) * y ⟨x.val, x.isLt⟩⌋₊ =
        ∑ j : Fin m, ⌊(M n : ℝ) / ↑(m + 1) + Real.sqrt ↑(M n) * y j⌋₊ :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hcongr]
    exact Nat.add_sub_of_le hfloor_sum
  have hlow : ∀ i : Fin d, (M n : ℝ) / (2 * d) ≤ Real.latticeRoundBeta d (M n) y i := by
    intro i
    by_cases hi : (i : ℕ) < d - 1
    · simp only [Real.latticeRoundBeta_def, hi, ↓reduceDIte]
      have hlt := Nat.lt_floor_add_one ((M n : ℝ) / d + Real.sqrt (M n) * y ⟨i.val, hi⟩)
      linarith [hjn ⟨i.val, hi⟩]
    · simp only [Real.latticeRoundBeta_def, hi, ↓reduceDIte]
      rw [Nat.cast_sub hfloor_sum, Nat.cast_sum]
      have hf1 : (∑ j : Fin (d - 1), (Nat.floor ((M n : ℝ) / d + Real.sqrt (M n) * y j) : ℝ)) ≤
          ∑ j : Fin (d - 1), ((M n : ℝ) / d + Real.sqrt (M n) * y j) :=
        Finset.sum_le_sum fun j _ ↦ Nat.floor_le (hfloor_nonneg j)
      have hsum_id : ∑ j : Fin (d - 1), ((M n : ℝ) / d + Real.sqrt (M n) * y j) =
          (M n : ℝ) - (M n : ℝ) / d + Real.sqrt (M n) * ∑ j : Fin (d - 1), y j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sub hd1, Nat.cast_one, sub_mul, one_mul,
          mul_div_cancel₀ _ hd_pos.ne']
      have : (M n : ℝ) / d - (M n : ℝ) / (2 * d) = (M n : ℝ) / (2 * d) := by
        field_simp [hd_pos.ne']; ring
      linarith
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨hsum, fun _ _ ↦ Finset.mem_univ _⟩,
    hlow⟩, ?_⟩
  intro j _
  have hj_lt : (j : ℕ) < d - 1 := j.isLt
  have hdef : Real.latticeRoundBeta d (M n) y ⟨j.val, by omega⟩ =
      Nat.floor ((M n : ℝ) / d + Real.sqrt (M n) * y j) := by
    simp only [Real.latticeRoundBeta_def, hj_lt, ↓reduceDIte]
  dsimp only [Set.mem_Ico]
  rw [hdef]
  have h1 := Nat.floor_le (hfloor_nonneg j)
  have h2 := Nat.lt_floor_add_one ((M n : ℝ) / d + Real.sqrt (M n) * y j)
  constructor
  · rw [div_le_iff₀ hsqrt_pos]; linarith
  · rw [lt_div_iff₀ hsqrt_pos]; linarith

private theorem tendsto_latticeRoundBeta_scaled_coord {d : ℕ} (hd : 2 ≤ d) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) (y : Fin (d - 1) → ℝ) (i : Fin d) :
    Tendsto
      (fun n ↦ ((Real.latticeRoundBeta d (M n) y i : ℝ) - (M n : ℝ) / d) / Real.sqrt (M n))
      atTop (𝓝 (Real.zeroSumExt y i)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have h_ev := eventually_latticeRoundBeta_mem_bulk hd hM y
  have hsqrt_top : Tendsto (fun n ↦ Real.sqrt (M n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hM)
  have hdiff_bd : ∀ᶠ n in atTop,
      |(Real.latticeRoundBeta d (M n) y i : ℝ) -
          ((M n : ℝ) / d + Real.sqrt (M n) * Real.zeroSumExt y i)| ≤ (d : ℝ) := by
    filter_upwards [h_ev, hM.eventually (eventually_ge_atTop 1)] with n hn hMn
    have hM_pos : (0 : ℝ) < M n := by exact_mod_cast hMn
    have hsqrt_pos : 0 < Real.sqrt (M n) := Real.sqrt_pos.mpr hM_pos
    have hbox : ∀ j : Fin (d - 1),
        |(Nat.floor ((M n : ℝ) / d + Real.sqrt (M n) * y j) : ℝ) -
            ((M n : ℝ) / d + Real.sqrt (M n) * y j)| ≤ 1 := fun j ↦ by
      have hj := hn.2 j (Set.mem_univ j)
      dsimp only [Set.mem_Ico] at hj
      have hdef : Real.latticeRoundBeta d (M n) y ⟨j.val, by omega⟩ =
          Nat.floor ((M n : ℝ) / d + Real.sqrt (M n) * y j) := by
        have hj_lt : (j : ℕ) < d - 1 := j.isLt
        simp only [Real.latticeRoundBeta_def, hj_lt, ↓reduceDIte]
      rw [← hdef]
      have h1 : (Real.latticeRoundBeta d (M n) y ⟨j.val, by omega⟩ : ℝ) ≤
          (M n : ℝ) / d + Real.sqrt (M n) * y j := by
        linarith [(div_le_iff₀ hsqrt_pos).mp hj.1]
      have h2 : (M n : ℝ) / d + Real.sqrt (M n) * y j <
          (Real.latticeRoundBeta d (M n) y ⟨j.val, by omega⟩ : ℝ) + 1 := by
        linarith [(lt_div_iff₀ hsqrt_pos).mp hj.2]
      rw [abs_le]
      constructor <;> linarith
    by_cases hi : (i : ℕ) < d - 1
    · simp only [Real.latticeRoundBeta_def, Real.zeroSumExt_def, hi, ↓reduceDIte]
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      exact (hbox ⟨i.val, hi⟩).trans h1
    · simp only [Real.latticeRoundBeta_def, Real.zeroSumExt_def, hi, ↓reduceDIte]
      have hsum_M : ∑ j : Fin (d - 1), Nat.floor ((M n : ℝ) / d + Real.sqrt (M n) * y j) ≤
          M n := by
        have hsum_all := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hn.1).1).1
        rw [← sum_fin_sub_one hd1 (Real.latticeRoundBeta d (M n) y)] at hsum_all
        have hcongr : ∑ j : Fin (d - 1), Real.latticeRoundBeta d (M n) y ⟨j.val, by omega⟩ =
            ∑ j : Fin (d - 1), Nat.floor ((M n : ℝ) / d + Real.sqrt (M n) * y j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj_lt : (j : ℕ) < d - 1 := j.isLt
          simp only [Real.latticeRoundBeta_def, hj_lt, ↓reduceDIte]
        rw [hcongr] at hsum_all
        omega
      rw [Nat.cast_sub hsum_M, Nat.cast_sum]
      have hsum_id : ∑ j : Fin (d - 1), ((M n : ℝ) / d + Real.sqrt (M n) * y j) =
          (M n : ℝ) - (M n : ℝ) / d + Real.sqrt (M n) * ∑ j : Fin (d - 1), y j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sub hd1, Nat.cast_one, sub_mul, one_mul,
          mul_div_cancel₀ _ hd_pos.ne']
      have heq : ((M n : ℝ) - ∑ j : Fin (d - 1),
            (Nat.floor ((M n : ℝ) / d + Real.sqrt (M n) * y j) : ℝ)) -
            ((M n : ℝ) / d + Real.sqrt (M n) * (-∑ j : Fin (d - 1), y j)) =
          -(∑ j : Fin (d - 1), ((Nat.floor ((M n : ℝ) / d + Real.sqrt (M n) * y j) : ℝ) -
            ((M n : ℝ) / d + Real.sqrt (M n) * y j))) := by
        rw [Finset.sum_sub_distrib, hsum_id]
        ring
      rw [heq, abs_neg]
      calc |∑ j : Fin (d - 1), ((Nat.floor ((M n : ℝ) / d + Real.sqrt (M n) * y j) : ℝ) -
              ((M n : ℝ) / d + Real.sqrt (M n) * y j))|
          ≤ ∑ j : Fin (d - 1), |(Nat.floor ((M n : ℝ) / d + Real.sqrt (M n) * y j) : ℝ) -
              ((M n : ℝ) / d + Real.sqrt (M n) * y j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (d - 1), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hbox j
        _ = (d - 1 : ℕ) := by simp
        _ ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
  have h_ev_err : ∀ᶠ n in atTop,
      |((Real.latticeRoundBeta d (M n) y i : ℝ) - (M n : ℝ) / d) / Real.sqrt (M n) -
          Real.zeroSumExt y i| ≤ (d : ℝ) / Real.sqrt (M n) := by
    filter_upwards [hdiff_bd, hM.eventually (eventually_ge_atTop 1)] with n hn hMn
    have hsq_pos : 0 < Real.sqrt (M n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hMn)
    have hrew : ((Real.latticeRoundBeta d (M n) y i : ℝ) - (M n : ℝ) / d) / Real.sqrt (M n) -
          Real.zeroSumExt y i =
        ((Real.latticeRoundBeta d (M n) y i : ℝ) -
            ((M n : ℝ) / d + Real.sqrt (M n) * Real.zeroSumExt y i)) /
          Real.sqrt (M n) := by
      field_simp [hsq_pos.ne']
      ring
    rw [hrew, abs_div, abs_of_pos hsq_pos]
    exact div_le_div_of_nonneg_right hn hsq_pos.le
  have hzero : Tendsto
      (fun n ↦ ((Real.latticeRoundBeta d (M n) y i : ℝ) - (M n : ℝ) / d) / Real.sqrt (M n) -
        Real.zeroSumExt y i)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (d : ℝ))).div_atTop hsqrt_top)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev_err
  simpa using hzero.add (tendsto_const_nhds (x := Real.zeroSumExt y i))

private theorem tendsto_bulkIntegrand_pointwise {d : ℕ} (hd : 2 ≤ d) (C : ℕ)
    (y : Fin (d - 1) → ℝ) :
    Tendsto (fun n : ℕ ↦ bulkIntegrand d (n + C) y) atTop (𝓝 (limitIntegrand d y)) := by
  let M : ℕ → ℕ := fun n ↦ n + C
  have hM : Tendsto M atTop atTop := tendsto_add_atTop_nat C
  have hmult := (Real.tendsto_multinomial_uniform_latticeRound hd hM y).pow 2
  have hvan : Tendsto (fun n ↦ vanderScaled d (M n) (Real.latticeRoundBeta d (M n) y)) atTop
      (𝓝 (∏ i : Fin d, ∏ j : Fin d with i < j,
        (Real.zeroSumExt y i - Real.zeroSumExt y j) ^ 2)) := by
    unfold vanderScaled
    refine tendsto_finsetProd Finset.univ fun i _ ↦ tendsto_finsetProd _ fun j _ ↦ ?_
    have hdiff : Tendsto (fun n ↦
        (((Real.latticeRoundBeta d (M n) y i : ℝ) -
          (Real.latticeRoundBeta d (M n) y j : ℝ)) / Real.sqrt (M n)))
        atTop (𝓝 (Real.zeroSumExt y i - Real.zeroSumExt y j)) := by
      have hi := tendsto_latticeRoundBeta_scaled_coord hd hM y i
      have hj := tendsto_latticeRoundBeta_scaled_coord hd hM y j
      exact (hi.sub hj).congr' (Filter.Eventually.of_forall fun n ↦ by ring)
    exact hdiff.pow 2
  have hbeta : Tendsto (fun n ↦ betaWeight d (M n) (Real.latticeRoundBeta d (M n) y)) atTop
      (𝓝 (limitIntegrand d y)) := by
    unfold betaWeight limitIntegrand
    change Tendsto (fun n ↦ (multRatio d (M n) (Real.latticeRoundBeta d (M n) y) *
        (M n : ℝ) ^ ((d - 1 : ℝ) / 2)) ^ 2 *
        vanderScaled d (M n) (Real.latticeRoundBeta d (M n) y)) atTop _
    exact hmult.mul hvan
  refine hbeta.congr' ?_
  filter_upwards [eventually_latticeRoundBeta_mem_bulk hd hM y,
    hM.eventually (eventually_ge_atTop 1)] with n hn hMn
  exact (bulkIntegrand_eq_of_mem hd hMn hn.1 hn.2).symm

private theorem tendsto_integral_bulkIntegrand {d : ℕ} (hd : 2 ≤ d) (C : ℕ) :
    Tendsto (fun n : ℕ ↦ ∫ y : Fin (d - 1) → ℝ, bulkIntegrand d (n + C) y)
      atTop (𝓝 (∫ y : Fin (d - 1) → ℝ, limitIntegrand d y)) := by
  by_cases hC0 : C = 0
  · subst hC0
    have hlim : Tendsto (fun n : ℕ ↦ ∫ y : Fin (d - 1) → ℝ, bulkIntegrand d (n + 1) y)
        atTop (𝓝 (∫ y : Fin (d - 1) → ℝ, limitIntegrand d y)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (domBound d)
        (fun n ↦ (measurable_bulkIntegrand d (n + 1)).aestronglyMeasurable)
        (integrable_domBound d)
        (fun n ↦ Filter.Eventually.of_forall fun y ↦
          bulkIntegrand_le_domBound hd (by omega : 1 ≤ n + 1) y)
        (Filter.Eventually.of_forall fun y ↦ tendsto_bulkIntegrand_pointwise hd 1 y)
    exact (tendsto_add_atTop_iff_nat 1).mp hlim
  · have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (domBound d)
      (fun n ↦ (measurable_bulkIntegrand d (n + C)).aestronglyMeasurable)
      (integrable_domBound d)
      (fun n ↦ Filter.Eventually.of_forall fun y ↦
        bulkIntegrand_le_domBound hd (by omega : 1 ≤ n + C) y)
      (Filter.Eventually.of_forall fun y ↦ tendsto_bulkIntegrand_pointwise hd C y)

private theorem limitIntegrand_nonneg (d : ℕ) (y : Fin (d - 1) → ℝ) :
    0 ≤ limitIntegrand d y := by
  unfold limitIntegrand
  exact mul_nonneg (sq_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)

private theorem integrable_limitIntegrand {d : ℕ} (hd : 2 ≤ d) :
    Integrable (limitIntegrand d) (volume : Measure (Fin (d - 1) → ℝ)) := by
  have hmeas : AEStronglyMeasurable (limitIntegrand d) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (measurable_bulkIntegrand d (n + 1)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ tendsto_bulkIntegrand_pointwise hd 1 y)
  have hbd : ∀ᵐ y ∂(volume : Measure (Fin (d - 1) → ℝ)),
      ‖limitIntegrand d y‖ ≤ domBound d y := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_of_nonneg (limitIntegrand_nonneg d y)]
    exact le_of_tendsto (tendsto_bulkIntegrand_pointwise hd 1 y)
      (Filter.Eventually.of_forall fun n ↦ by
        have h := bulkIntegrand_le_domBound hd (by omega : 1 ≤ n + 1) y
        rwa [Real.norm_of_nonneg (bulkIntegrand_nonneg d (n + 1) y)] at h)
  exact (integrable_domBound d).mono' hmeas hbd

private theorem limitIntegrand_integral_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < ∫ y : Fin (d - 1) → ℝ, limitIntegrand d y := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (limitIntegrand_nonneg d)
    (integrable_limitIntegrand hd)]
  let box : Set (Fin (d - 1) → ℝ) :=
    Set.pi (_root_.Set.univ : Set (Fin (d - 1)))
      fun j : Fin (d - 1) ↦ Set.Ico ((j : ℝ) + 1) ((j : ℝ) + 5 / 4)
  have hsub : box ⊆ Function.support (limitIntegrand d) := by
    intro y hy
    rw [Function.mem_support]
    have hy_mem : ∀ j : Fin (d - 1), (j : ℝ) + 1 ≤ y j ∧ y j < (j : ℝ) + 5 / 4 :=
      fun j ↦ hy j (Set.mem_univ j)
    have hsep : ∀ i j : Fin d, i < j → Real.zeroSumExt y i ≠ Real.zeroSumExt y j := by
      intro i j hij
      by_cases hj : (j : ℕ) < d - 1
      · have hi : (i : ℕ) < d - 1 := by omega
        simp only [Real.zeroSumExt_def, hi, hj, ↓reduceDIte]
        have hi_lt : (i : ℕ) + 1 ≤ (j : ℕ) := hij
        have h1 := (hy_mem ⟨i.val, hi⟩).2
        have h2 := (hy_mem ⟨j.val, hj⟩).1
        have hcast : ((⟨i.val, hi⟩ : Fin (d - 1)) : ℝ) + 5 / 4 ≤
            ((⟨j.val, hj⟩ : Fin (d - 1)) : ℝ) + 1 := by
          have : ((i.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast hi_lt
          simpa using by linarith
        exact ne_of_lt (lt_of_lt_of_le h1 (hcast.trans h2))
      · have hi : (i : ℕ) < d - 1 := by omega
        simp only [Real.zeroSumExt_def, hi, hj, ↓reduceDIte]
        have h0_lt : 0 < d - 1 := by omega
        have hy0 : (1 : ℝ) ≤ y ⟨0, h0_lt⟩ := by
          have := (hy_mem ⟨0, h0_lt⟩).1
          simpa using this
        have hy_sum : (1 : ℝ) ≤ ∑ m : Fin (d - 1), y m := by
          calc (1 : ℝ) ≤ y ⟨0, h0_lt⟩ := hy0
            _ ≤ ∑ m : Fin (d - 1), y m :=
              Finset.single_le_sum (fun m _ ↦ by linarith [(hy_mem m).1])
                (Finset.mem_univ (⟨0, h0_lt⟩ : Fin (d - 1)))
        have hyi : (1 : ℝ) ≤ y ⟨i.val, hi⟩ := by linarith [(hy_mem ⟨i.val, hi⟩).1]
        linarith
    have hexp_pos : 0 < ((2 * Real.pi) ^ (-(d - 1 : ℝ) / 2) * (d : ℝ) ^ ((d : ℝ) / 2) *
        Real.exp (-((d : ℝ) / 2) * ∑ i : Fin d, Real.zeroSumExt y i ^ 2)) ^ 2 := by
      positivity
    have hvan_pos : 0 < ∏ i : Fin d, ∏ j : Fin d with i < j,
        (Real.zeroSumExt y i - Real.zeroSumExt y j) ^ 2 := by
      refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hsep i j hij))
    exact ne_of_gt (mul_pos hexp_pos hvan_pos)
  have hvol : 0 < volume box := by
    have hbox_eq : volume box = (ENNReal.ofReal (1 / 4)) ^ (d - 1) := by
      dsimp [box]
      rw [Real.volume_pi_Ico]
      have hdiff : ∀ j : Fin (d - 1), ((j : ℝ) + 5 / 4) - ((j : ℝ) + 1) = 1 / 4 :=
        fun j ↦ by ring
      simp_rw [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hbox_eq, pos_iff_ne_zero]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  exact lt_of_lt_of_le hvol (measure_mono hsub)

/-! ### Regev's asymptotic theorem -/

/-- **Regev's asymptotic formula for `12...k`-avoiding permutations**: for every `k ≥ 2`, there
exists `r > 0` such that `|(avoidsFinset n (PatternPerm.increasingPerm k hk)).card|` is
asymptotic to `r * (k - 1)^(2*n) / n^((k^2 - 2*k)/2)` as `n → ∞`. -/
theorem regev_increasingPerm_asymptotic (k : ℕ) (hk : 2 ≤ k) :
    ∃ r : ℝ, 0 < r ∧
      (fun n : ℕ ↦ ((avoidsFinset n (PatternPerm.increasingPerm k (by omega))).card : ℝ))
        ~[Filter.atTop]
      (fun n : ℕ ↦ r * ((k - 1 : ℝ) ^ (2 * n)) /
        (n : ℝ) ^ ((((k : ℝ) ^ 2 - 2 * k) / 2 : ℝ))) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact ⟨1, one_pos, regev_increasingPerm_asymptotic_two⟩
  · set d := k - 1
    set C := d.choose 2
    have hd : 2 ≤ d := by omega
    have hC : 1 ≤ C := by
      have h2 : (2 : ℕ).choose 2 = 1 := by decide
      exact h2 ▸ Nat.choose_le_choose 2 hd
    let c₀ : ℝ := (1 / (d.factorial : ℝ)) * (d : ℝ) ^ (2 * C)
    let I : ℝ := ∫ y : Fin (d - 1) → ℝ, limitIntegrand d y
    have hc₀_pos : 0 < c₀ := by positivity
    have hI_pos : 0 < I := limitIntegrand_integral_pos hd
    refine ⟨c₀ * I, mul_pos hc₀_pos hI_pos, ?_⟩
    have hnorm_sum : Tendsto (fun n : ℕ ↦
        ((n + C : ℕ) : ℝ) ^ (-((d - 1 : ℝ) / 2)) *
          ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + C),
            betaWeight d (n + C) β) atTop (𝓝 I) := by
      have hsplit : ∀ n : ℕ,
          ((n + C : ℕ) : ℝ) ^ (-((d - 1 : ℝ) / 2)) *
              ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + C),
                betaWeight d (n + C) β =
            (∫ y : Fin (d - 1) → ℝ, bulkIntegrand d (n + C) y) +
              ((n + C : ℕ) : ℝ) ^ (-((d - 1 : ℝ) / 2)) *
                ∑ β ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + C)).filter
                    (fun β ↦ ¬ ∀ i : Fin d, ((n + C : ℕ) : ℝ) / (2 * d) ≤ β i),
                  betaWeight d (n + C) β := fun n ↦ by
        rw [integral_bulkIntegrand hd (by omega : 1 ≤ n + C), ← mul_add,
          Finset.sum_filter_add_sum_filter_not]
      simp_rw [hsplit]
      simpa using (tendsto_integral_bulkIntegrand hd C).add (tail_sum_tendsto_zero hd)
    have hpref : Tendsto (fun n : ℕ ↦
        (((n.factorial : ℝ) / (((n + C).factorial : ℝ))) ^ 2 *
          ((n + C : ℕ) : ℝ) ^ ((C : ℝ) - (d - 1 : ℝ) / 2)) /
        (n : ℝ) ^ (-(((k : ℝ) ^ 2 - 2 * k) / 2))) atTop (𝓝 1) := by
      have heq := prefactor_isEquivalent hk3
      rw [Asymptotics.isEquivalent_iff_tendsto_one] at heq
      · exact heq
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
    have hdiv_norm : Tendsto (fun n : ℕ ↦
        (((n + C : ℕ) : ℝ) ^ (-((d - 1 : ℝ) / 2)) *
          ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + C),
            betaWeight d (n + C) β) / I) atTop (𝓝 1) := by
      simpa [div_self hI_pos.ne'] using hnorm_sum.div_const I
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hprod := hpref.mul hdiv_norm
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hk1_ne : (k - 1 : ℝ) ≠ 0 := by
      have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      linarith
    have hpow_ne : (k - 1 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ hk1_ne
    have hrpow_pos :
        (n : ℝ) ^ ((((k : ℝ) ^ 2 - 2 * k) / 2 : ℝ)) =
          ((n : ℝ) ^ (-(((k : ℝ) ^ 2 - 2 * k) / 2)))⁻¹ := by
      rw [Real.rpow_neg hn_pos.le, inv_inv]
    rw [Pi.div_apply, card_avoidsFinset_increasingPerm_factor hk3 n]
    change _ =
      (c₀ * ((k - 1 : ℝ) ^ (2 * n)) *
        (((n.factorial : ℝ) / (((n + C).factorial : ℝ))) ^ 2 *
          ((n + C : ℕ) : ℝ) ^ ((C : ℝ) - (d - 1 : ℝ) / 2)) *
        (((n + C : ℕ) : ℝ) ^ (-((d - 1 : ℝ) / 2)) *
          ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + C),
            betaWeight d (n + C) β)) /
      ((c₀ * I) * (k - 1 : ℝ) ^ (2 * n) / (n : ℝ) ^ ((((k : ℝ) ^ 2 - 2 * k) / 2 : ℝ)))
    rw [div_div_eq_mul_div, hrpow_pos]
    field_simp [hc₀_pos.ne', hI_pos.ne', hpow_ne,
      (Real.rpow_pos_of_pos hn_pos (-(((k : ℝ) ^ 2 - 2 * k) / 2))).ne']

/-- Integer-exponent version of Regev's asymptotic formula when `k > 2` is even, so that
`(k^2 - 2*k) / 2` is an exact natural number. -/
theorem regev_increasingPerm_asymptotic_even {k : ℕ} (hk : 2 < k) (heven : Even k) :
    ∃ r : ℝ, 0 < r ∧
      (fun n : ℕ ↦ ((avoidsFinset n (PatternPerm.increasingPerm k (by omega))).card : ℝ))
        ~[Filter.atTop]
      (fun n : ℕ ↦ r * ((k - 1 : ℝ) ^ (2 * n)) / (n : ℝ) ^ ((k ^ 2 - 2 * k) / 2)) := by
  obtain ⟨r, hr_pos, hr_asymp⟩ := regev_increasingPerm_asymptotic k (by omega)
  refine ⟨r, hr_pos, hr_asymp.trans_eventuallyEq ?_⟩
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hdvd : 2 ∣ k ^ 2 - 2 * k := by
    rcases heven with ⟨m, rfl⟩
    have hm : 1 ≤ m := by omega
    refine ⟨2 * m * m - 2 * m, ?_⟩
    zify [show 2 * (m + m) ≤ (m + m) ^ 2 by nlinarith,
      show 2 * m ≤ 2 * m * m by nlinarith]
    ring
  have hle : 2 * k ≤ k ^ 2 := by
    nlinarith [show 2 ≤ k by omega]
  have hcast : (((k ^ 2 - 2 * k) / 2 : ℕ) : ℝ) = (((k : ℝ) ^ 2 - 2 * k) / 2 : ℝ) := by
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_sub hle, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_ofNat]
  dsimp only
  rw [← hcast, Real.rpow_natCast]

end Equiv.Perm
