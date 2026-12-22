module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gauss's Summation Theorem at `z = 1`

This module proves Gauss's summation theorem for the ordinary hypergeometric series
`₂F₁(a, b; c; 1)` under the sharp convergence condition `0 < c - a - b` and non-pole condition
`c + n ≠ 0` (`∀ n : ℕ`):

- asymptotic coefficient decay `d_n(a, b, c) ~ (Γ(c) / (Γ(a) * Γ(b))) * n ^ (a + b - c - 1)` via
  `TauCeti`'s Euler–Gamma ratio asymptotic, yielding absolute summability;
- telescoping contiguous shift `F(a, b, c) = (c - a)(c - b) / (c(c - a - b)) * F(a, b, c + 1)`;
- passage to the limit as `c + k → ∞` via dominated convergence on `ℕ`, establishing
  `∑' n, ordinaryHypergeometricCoefficient a b c n = Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b))`.

## Main declarations

* `Real.summable_ordinaryHypergeometricCoefficient`: absolute summability at `z = 1` when
  `c + n ≠ 0` (`∀ n : ℕ`) and `0 < c - a - b`.
* `Real.hasSum_ordinaryHypergeometricCoefficient`: Gauss's summation theorem at `z = 1` in `HasSum`
  form.
* `Real.tsum_ordinaryHypergeometricCoefficient`: Gauss's summation formula in `tsum` form.
* `Real.hasSum_ordinaryHypergeometricCoefficient_of_pos`: positive-parameter specialization
  (`0 < a < c`, `0 < c - a - b`).

## References

* Sameer M. Ikhdair, *Approximated l-states of the Manning-Rosen potential by Nikiforov-Uvarov
  method*, arXiv:1110.3153 (2011) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Asymptotics Nat Topology

section Helpers

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

end Helpers

namespace Real

private lemma isEquivalent_ordinaryHypergeometricCoefficient {a b c : ℝ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hc : ∀ k : ℕ, c + k ≠ 0) :
    (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n) ~[atTop]
      fun n : ℕ ↦ (Real.Gamma c / (Real.Gamma a * Real.Gamma b)) *
        (n : ℝ) ^ (a + b - c - 1) := by
  have hc' : ∀ k : ℕ, c ≠ -k := fun k hk ↦ hc k (by linear_combination hk)
  have hGa := Real.Gamma_ne_zero ha
  have hGb := Real.Gamma_ne_zero hb
  have hGc := Real.Gamma_ne_zero hc'
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
      Real.Gamma c / (Real.Gamma a * Real.Gamma b))).mul
    (((Real.isEquivalent_Gamma_natCast_add_one_add (a - 1)).mul
      (Real.isEquivalent_Gamma_natCast_add_one_add (b - 1))).div
      ((Real.isEquivalent_Gamma_natCast_add_one_add 0).mul
        (Real.isEquivalent_Gamma_natCast_add_one_add (c - 1))))
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hGcn_ne : Real.Gamma (c + n) ≠ 0 :=
      Real.Gamma_ne_zero fun k hk ↦ hc (n + k) (by push_cast; linear_combination hk)
    have hfac : Real.Gamma ((n : ℝ) + 1 + 0) = (n ! : ℝ) := by
      rw [add_zero, Real.Gamma_nat_eq_factorial]
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [hfac, show (n : ℝ) + 1 + (a - 1) = a + n by ring,
      show (n : ℝ) + 1 + (b - 1) = b + n by ring, show (n : ℝ) + 1 + (c - 1) = c + n by ring,
      ordinaryHypergeometricCoefficient, ← Real.Gamma_add_nat_div_Gamma_eq a ha,
      ← Real.Gamma_add_nat_div_Gamma_eq b hb, ← Real.Gamma_add_nat_div_Gamma_eq c hc']
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hGa, hGb, hGc, hGcn_ne, hn_ne]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [Pi.mul_apply, Pi.div_apply, Real.rpow_zero, one_mul]
    congr 1
    rw [show (n : ℝ) ^ (a - 1) * (n ! : ℝ) * ((n : ℝ) ^ (b - 1) * (n ! : ℝ)) /
      ((n ! : ℝ) * ((n : ℝ) ^ (c - 1) * (n ! : ℝ))) =
      (n : ℝ) ^ (a - 1) * (n : ℝ) ^ (b - 1) / (n : ℝ) ^ (c - 1) by field_simp [hfac],
      ← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
    congr 1; ring

private lemma eventually_zero_of_neg_nat {a b c : ℝ}
    (hab : (∃ k : ℕ, a = -k) ∨ ∃ k : ℕ, b = -k) :
    ∃ K : ℕ, ∀ n, K < n → ordinaryHypergeometricCoefficient a b c n = 0 := by
  rcases hab with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> refine ⟨k, fun n hkn ↦ ?_⟩ <;>
    (have h0 := ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) hkn
     simp [ordinaryHypergeometricCoefficient, h0])

/-- At `z = 1`, `ordinaryHypergeometricCoefficient a b c` is absolutely summable when
`c + n ≠ 0` (`∀ n : ℕ`) and `0 < c - a - b`. -/
theorem summable_ordinaryHypergeometricCoefficient {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) :
    Summable (fun n : ℕ ↦ |ordinaryHypergeometricCoefficient a b c n|) := by
  by_cases hab : (∃ k : ℕ, a = -k) ∨ ∃ k : ℕ, b = -k
  · obtain ⟨K, hK⟩ := eventually_zero_of_neg_nat (c := c) hab
    refine summable_of_ne_finset_zero (s := range (K + 1)) fun n hn ↦ ?_
    rw [hK n (by rw [mem_range, not_lt] at hn; omega), abs_zero]
  push Not at hab
  have hsum := (Real.summable_nat_rpow.mpr (by linarith : a + b - c - 1 < -1)).mul_left
    |Real.Gamma c / (Real.Gamma a * Real.Gamma b)|
  refine summable_of_isBigO_nat hsum ((isEquivalent_ordinaryHypergeometricCoefficient hab.1 hab.2
    hc).isBigO.norm_left.trans (Asymptotics.isBigO_of_le atTop fun n ↦ ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))]

private lemma tendsto_natCast_mul_ordinaryHypergeometricCoefficient_zero {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1))
      atTop (𝓝 0) := by
  by_cases hab : (∃ k : ℕ, a = -k) ∨ ∃ k : ℕ, b = -k
  · obtain ⟨K, hK⟩ := eventually_zero_of_neg_nat (c := c) hab
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun n hn ↦ ?_
    rw [hK (n + 1) (by omega), mul_zero]
  push Not at hab
  suffices h : Tendsto (fun m : ℕ ↦ (m : ℝ) * ordinaryHypergeometricCoefficient a b c m)
      atTop (𝓝 0) from (h.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp
  have heq := (Asymptotics.IsEquivalent.refl (u := fun m : ℕ ↦ (m : ℝ))).mul
    (isEquivalent_ordinaryHypergeometricCoefficient hab.1 hab.2 hc)
  have hlim : Tendsto (fun m : ℕ ↦ (Real.Gamma c / (Real.Gamma a * Real.Gamma b)) *
      (m : ℝ) ^ (a + b - c)) atTop (𝓝 0) := by
    have hr := ((tendsto_rpow_neg_atTop hcab).comp tendsto_natCast_atTop_atTop).const_mul
      (Real.Gamma c / (Real.Gamma a * Real.Gamma b))
    rw [mul_zero] at hr; exact hr.congr fun m ↦ by simp [show -(c - a - b) = a + b - c by ring]
  refine heq.symm.tendsto_nhds (hlim.congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  simp only [Pi.mul_apply]
  calc Real.Gamma c / (Real.Gamma a * Real.Gamma b) * (m : ℝ) ^ (a + b - c)
      = Real.Gamma c / (Real.Gamma a * Real.Gamma b) *
          ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (a + b - c - 1)) := by
        rw [← Real.rpow_add hm_pos, show (1 : ℝ) + (a + b - c - 1) = a + b - c by ring]
    _ = (m : ℝ) * (Real.Gamma c / (Real.Gamma a * Real.Gamma b) * (m : ℝ) ^ (a + b - c - 1)) := by
        rw [Real.rpow_one]; ring

private lemma tsum_ordinaryHypergeometricCoefficient_step {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) :
    (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n) =
      (c - a) * (c - b) / (c * (c - a - b)) *
        ∑' n : ℕ, ordinaryHypergeometricCoefficient a b (c + 1) n := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
  have hs0 := (summable_ordinaryHypergeometricCoefficient hc hcab).of_abs
  have hs1 :=
    (summable_ordinaryHypergeometricCoefficient (a := a) (b := b) hc1 (by linarith)).of_abs
  let w : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | m + 1 => c * (((m : ℝ) + 1) * ordinaryHypergeometricCoefficient a b c (m + 1))
  have htele : ∀ n : ℕ, w n - w (n + 1) =
      c * (c - a - b) * ordinaryHypergeometricCoefficient a b c n -
        (c - a) * (c - b) * ordinaryHypergeometricCoefficient a b (c + 1) n := fun n ↦ by
    cases n with
    | zero =>
      dsimp only [w]
      simp only [ordinaryHypergeometricCoefficient, Nat.cast_zero, zero_add, one_mul,
        ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X, Nat.factorial_zero, Nat.cast_one,
        inv_one, Nat.factorial_one]; field_simp [hc0]; ring
    | succ m =>
      have hpoch_c1 : (ascPochhammer ℝ (m + 1)).eval (c + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero fun j _ ↦ hc1 j
      have hm_fac : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
      have hm2_ne : ((m : ℝ) + 1 + 1) ≠ 0 := by positivity
      have hcm1_ne : c + ((m + 1 : ℕ) : ℝ) ≠ 0 := hc (m + 1)
      have hcs : (ascPochhammer ℝ (m + 1)).eval c =
          c * (ascPochhammer ℝ (m + 1)).eval (c + 1) / (c + ((m + 1 : ℕ) : ℝ)) :=
        (eq_div_iff hcm1_ne).mpr (ascPochhammer_eval_succ (m + 1) c).symm
      change w (m + 1) - w (m + 2) = _
      dsimp only [w, ordinaryHypergeometricCoefficient]
      rw [ascPochhammer_succ_eval (m + 1) a, ascPochhammer_succ_eval (m + 1) b,
        eval_ascPochhammer_succ_left (m + 1) c, Nat.factorial_succ (m + 1), hcs]
      push_cast at hcm1_ne ⊢; field_simp [hc0, hpoch_c1, hm_fac, hm2_ne, hcm1_ne]; ring
  have hw_lim : Tendsto w atTop (𝓝 0) := by
    have h := (tendsto_natCast_mul_ordinaryHypergeometricCoefficient_zero hc hcab).const_mul c
    rw [mul_zero] at h; exact (tendsto_add_atTop_iff_nat 1).mp h
  have hdiff_sum := (hs0.hasSum.mul_left (c * (c - a - b))).sub
    (hs1.hasSum.mul_left ((c - a) * (c - b)))
  have hsum_zero : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (w n - w (n + 1))) atTop (𝓝 0) := by
    have hsub : (fun N : ℕ ↦ ∑ n ∈ range N, (w n - w (n + 1))) = fun N ↦ -w N :=
      funext fun N ↦ by rw [sum_range_sub', show w 0 = 0 from rfl, zero_sub]
    rw [hsub]; simpa using hw_lim.neg
  have hdiff := tendsto_nhds_unique (hdiff_sum.congr_fun htele).tendsto_sum_nat hsum_zero
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hc0 hcab.ne')]; linear_combination hdiff

/-- **Gauss's summation theorem at `z = 1`**: when `c + n ≠ 0` (`∀ n : ℕ`) and `0 < c - a - b`,
`HasSum (ordinaryHypergeometricCoefficient a b c) (Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b)))`. -/
theorem hasSum_ordinaryHypergeometricCoefficient {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n)
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) := by
  have hs := (summable_ordinaryHypergeometricCoefficient hc hcab).of_abs
  suffices htsum : (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n) =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) from
    htsum ▸ hs.hasSum
  set F : ℝ → ℝ := fun γ ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b γ n
  have hiter : ∀ k : ℕ, F c =
      ((ascPochhammer ℝ k).eval (c - a) * (ascPochhammer ℝ k).eval (c - b)) /
        ((ascPochhammer ℝ k).eval c * (ascPochhammer ℝ k).eval (c - a - b)) * F (c + k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hck : ∀ n : ℕ, (c + k) + n ≠ 0 := fun n ↦ by
        simpa [add_assoc, ← Nat.cast_add] using hc (k + n)
      have hstep := tsum_ordinaryHypergeometricCoefficient_step (a := a) (b := b) hck
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
      change F (c + k) = _ * F (c + k + 1) at hstep
      rw [show c + (k : ℝ) - a - b = c - a - b + k by ring,
        show c + (k : ℝ) - a = c - a + k by ring,
        show c + (k : ℝ) - b = c - b + k by ring] at hstep
      rw [ih, hstep, Nat.cast_succ, ← add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have hc_ne : c + (k : ℝ) ≠ 0 := hc k
      have hcab_ne : c - a - b + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpc : (ascPochhammer ℝ k).eval c ≠ 0 := ascPochhammer_eval_ne_zero fun j _ ↦ hc j
      have hpcab : (ascPochhammer ℝ k).eval (c - a - b) ≠ 0 :=
        (ascPochhammer_pos k (c - a - b) hcab).ne'
      field_simp [hc_ne, hcab_ne, hpc, hpcab]
  have hF_lim : Tendsto (fun k : ℕ ↦ F (c + k)) atTop (𝓝 1) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (-c)
    have hcK : 0 < c + K := by linarith
    have hmaj := summable_ordinaryHypergeometricCoefficient (a := a) (b := b) (c := c + K)
      (fun n ↦ by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) K])
    suffices hshift : Tendsto (fun m : ℕ ↦ F (c + ↑(m + K))) atTop (𝓝 1) from
      (tendsto_add_atTop_iff_nat K).mp hshift
    have hpoch_mono : ∀ (n : ℕ) {u v : ℝ}, 0 < u → u ≤ v →
        (ascPochhammer ℝ n).eval u ≤ (ascPochhammer ℝ n).eval v := fun n {u v} hu huv ↦ by
      induction n with
      | zero => simp
      | succ j ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
        exact mul_le_mul ih (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
          ((ascPochhammer_pos j u hu).le.trans ih)
    have hdom : Tendsto
        (fun m : ℕ ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b (c + ↑(m + K)) n)
        atTop (𝓝 (∑' n : ℕ, if n = 0 then (1 : ℝ) else 0)) := by
      refine tendsto_tsum_of_dominated_convergence hmaj (fun n ↦ ?_)
        (Eventually.of_forall fun m n ↦ ?_)
      · cases n with
        | zero => simp [ordinaryHypergeometricCoefficient]
        | succ n =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hdiv : Tendsto (fun m : ℕ ↦ (ascPochhammer ℝ (n + 1)).eval (c + ↑(m + K)))
              atTop atTop := by
            refine tendsto_atTop_mono (fun m ↦ ?_)
              (tendsto_atTop_add_const_left atTop c
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)))
            rw [eval_ascPochhammer_succ_left]
            have h1 : 1 ≤ (ascPochhammer ℝ n).eval (1 : ℝ) := by
              rw [ascPochhammer_eval_one]; exact_mod_cast Nat.factorial_pos n
            have h2 := hpoch_mono n zero_lt_one
              (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m] : 1 ≤ c + ↑(m + K) + 1)
            have hpos : 0 < c + ↑(m + K) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
            dsimp only [Function.comp_apply]
            nlinarith
          simpa only [ordinaryHypergeometricCoefficient, Function.comp_apply, mul_zero] using
            (tendsto_inv_atTop_zero.comp hdiv).const_mul
              (((n + 1)! : ℝ)⁻¹ * (ascPochhammer ℝ (n + 1)).eval a *
                (ascPochhammer ℝ (n + 1)).eval b)
      · have huv : c + (K : ℝ) ≤ c + ↑(m + K) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hle := hpoch_mono n hcK huv
        have hpos := ascPochhammer_pos n (c + K) hcK
        rw [Real.norm_eq_abs]
        simp only [ordinaryHypergeometricCoefficient, abs_mul, abs_inv, abs_of_pos hpos,
          abs_of_pos (lt_of_lt_of_le hpos hle)]
        gcongr
    simpa only [F, tsum_ite_eq] using hdom
  have hratio_lim : Tendsto (fun k : ℕ ↦
      ((ascPochhammer ℝ k).eval (c - a) * (ascPochhammer ℝ k).eval (c - b)) /
        ((ascPochhammer ℝ k).eval c * (ascPochhammer ℝ k).eval (c - a - b)))
      atTop (𝓝 (Real.Gamma c * Real.Gamma (c - a - b) /
        (Real.Gamma (c - a) * Real.Gamma (c - b)))) := by
    by_cases hca : ∃ j : ℕ, c - a = -j
    · obtain ⟨j, hj⟩ := hca; rw [hj, Real.Gamma_neg_nat_eq_zero, zero_mul, div_zero]
      exact tendsto_atTop_of_eventually_const (i₀ := j + 1) fun k hk ↦ by
        rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), zero_mul, zero_div]
    by_cases hcb : ∃ j : ℕ, c - b = -j
    · obtain ⟨j, hj⟩ := hcb; rw [hj, Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
      exact tendsto_atTop_of_eventually_const (i₀ := j + 1) fun k hk ↦ by
        rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), mul_zero, zero_div]
    push Not at hca hcb
    have heq := (isEquivalent_ordinaryHypergeometricCoefficient (a := c - a) (b := c - b)
      (c := c) hca hcb hc).div
      (isEquivalent_ordinaryHypergeometricCoefficient (a := c - a - b) (b := 1) (c := 1)
        (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
        (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]) (fun j ↦ by positivity))
    have hconst_lim : Tendsto (fun k : ℕ ↦
        ordinaryHypergeometricCoefficient (c - a) (c - b) c k /
          ordinaryHypergeometricCoefficient (c - a - b) 1 1 k) atTop
        (𝓝 (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b)))) := by
      refine heq.symm.tendsto_nhds ((tendsto_const_nhds (x :=
        Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b)))).congr' ?_)
      filter_upwards [eventually_ne_atTop 0] with k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hGcab := (Real.Gamma_pos_of_pos hcab).ne'
      have hexp1 : c - a + (c - b) - c - 1 = c - a - b - 1 := by ring
      have hexp2 : c - a - b + 1 - 1 - 1 = c - a - b - 1 := by ring
      simp only [Pi.div_apply, Real.Gamma_one, mul_one, hexp1, hexp2]
      have hrp : (k : ℝ) ^ (c - a - b - 1) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      field_simp [hGcab, hrp]
    refine hconst_lim.congr fun k ↦ ?_
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    field_simp [hk_ne]
  have hprod := hratio_lim.mul hF_lim
  rw [mul_one] at hprod
  exact tendsto_nhds_unique tendsto_const_nhds (hprod.congr fun k ↦ (hiter k).symm)

/-- **Gauss's summation formula (`tsum` form)** at `z = 1`. -/
theorem tsum_ordinaryHypergeometricCoefficient {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) :
    (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n) =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) :=
  (hasSum_ordinaryHypergeometricCoefficient hc hcab).tsum_eq

/-- **Gauss's summation theorem at `z = 1`** in the positive parameter regime `0 < a < c` and
`0 < c - a - b`. -/
theorem hasSum_ordinaryHypergeometricCoefficient_of_pos {a b c : ℝ}
    (ha : 0 < a) (hac : a < c) (hcab : 0 < c - a - b) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n)
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) := by
  have hc_pos : 0 < c := ha.trans hac
  exact hasSum_ordinaryHypergeometricCoefficient (fun n ↦ by positivity) hcab

end Real

end
