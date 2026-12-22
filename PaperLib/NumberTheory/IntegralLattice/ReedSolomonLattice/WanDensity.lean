module

public import PaperLib.NumberTheory.IntegralLattice.ReedSolomonLattice.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Wan's Binary Coset Density Estimates for Reed–Solomon Lattices

This module derives the conditional endpoint refinements of Daqing Wan's (2026) density lower
bounds on the Reed–Solomon binary coset `PaperLib.ReedSolomonLattice.rsBinaryCoset q k h` at
$k = \lfloor \alpha q^{1/4} / 2 \rfloor$, and proves unconditional base cases ($k \in \{1, 2\}$
and exact counting at $k = 1$) and hypothesis-sharpness counterexamples ($q < 2k$) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.ReedSolomonLattice.wan_reedSolomon_binaryCoset_two_mul_eventually_ge`,
  `PaperLib.ReedSolomonLattice.wan_reedSolomon_binaryCoset_two_mul_rpow_eventually_ge`:
  conditional endpoint refinements at $k = \lfloor \alpha q^{1/4} / 2 \rfloor$ ($0 < \alpha < 1$)
  deriving $\lvert S_2(\vec{y}, 2k) \rvert \ge q^{k/2}$ and
  $\lvert S_2(\vec{y}, 2k) \rvert \ge 2^{c q^{1/4} \log q}$ for all sufficiently large primes $q$
  from Wan's explicit finite-$q$ lower bound.
- `PaperLib.ReedSolomonLattice.wan_bound_unconditional_of_le_two`,
  `PaperLib.ReedSolomonLattice.wan_bound_unconditional_k_one_exact`,
  `PaperLib.ReedSolomonLattice.wan_sharpness_two_mul_gt`,
  `PaperLib.ReedSolomonLattice.wan_sharpness_three_two`: unconditional base-case witnesses
  ($k \in \{1, 2\}$ and exact $k = 1$ count) and $2k \le q$ sharpness counterexamples proved under
  standard Lean axioms.

## References

- D. Wan, *NP-hardness of SVP in Euclidean Space*, preprint (2026).
- J. Li and D. Wan, *On the subset sum problem over finite fields*, Finite Fields Appl. **14**
  (2008), 911–929. DOI: `10.1016/j.ffa.2008.05.003`.
- I. S. Reed and G. Solomon, *Polynomial Codes Over Certain Finite Fields*, J. Soc. Indust. Appl.
  Math. **8** (1960), 300–304. DOI: `10.1137/0108018`.
- M. Craig, *Extreme forms and cyclotomy*, Mathematika **25** (1978), 44–56.
  DOI: `10.1112/s0025579300009256`.
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999. DOI: `10.1007/978-1-4757-6568-7`.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977. DOI: `10.1016/s0924-6509(08)x7030-8`.
* Huck Bennett, Minki Hhan, Zihan Li, Noah Stephens-Davidowitz, *Lattices with Large Kissing
  Number from Local Density*, arXiv:2610.14380 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ReedSolomonLattice

/-! ### Endpoint Refinement Corollaries -/

section EndpointCorollaries

private lemma factorial_le_pow (n : ℕ) : Nat.factorial n ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (n + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n)

private lemma natCast_tendsto_atTop : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ)) Filter.atTop
    Filter.atTop :=
  tendsto_natCast_atTop_atTop

/-- Endpoint refinement of Wan's density bound: assuming the explicit finite-$q$ lower bound
`q ^ ((k + 2) / 2) * choose (2 * k) 2 * (q ^ ((k - 2) / 2) - (2 * k) ^ (2 * k)) <`
`(rsBinaryCoset q k (2 * k)).ncard * (2 * k)!` holds for all odd primes `q` and `1 ≤ k` with
`2 * k ≤ q`, for any `0 < α < 1` and `k = ⌊α * q ^ (1 / 4) / 2⌋₊`, for all sufficiently large
primes `q` one has `q ^ (k / 2) ≤ (rsBinaryCoset q k (2 * k)).ncard`. -/
theorem wan_reedSolomon_binaryCoset_two_mul_eventually_ge
    (hWan : ∀ {q k : ℕ}, q.Prime → Odd q → 1 ≤ k → 2 * k ≤ q →
      ((q : ℝ) ^ (((k : ℝ) + 2) / 2)) * (Nat.choose (2 * k) 2 : ℝ) *
          ((q : ℝ) ^ (((k : ℝ) - 2) / 2) - (2 * (k : ℝ)) ^ (2 * k)) <
        ((rsBinaryCoset q k (2 * k)).ncard : ℝ) * (Nat.factorial (2 * k) : ℝ))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∀ᶠ (q : ℕ) in Filter.atTop, q.Prime →
      let k : ℕ := ⌊α * (q : ℝ) ^ (1 / 4 : ℝ) / 2⌋₊
      (q : ℝ) ^ ((k : ℝ) / 2) ≤ ((rsBinaryCoset q k (2 * k)).ncard : ℝ) := by
  have hqrpow : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp natCast_tendsto_atTop
  have hk_tendsto :
      Filter.Tendsto (fun q : ℕ ↦ α * (q : ℝ) ^ (1 / 4 : ℝ) / 2) Filter.atTop Filter.atTop :=
    ((hqrpow.const_mul_atTop hα₀).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hk_ge3 : ∀ᶠ (q : ℕ) in Filter.atTop, 3 ≤ ⌊α * (q : ℝ) ^ (1 / 4 : ℝ) / 2⌋₊ := by
    filter_upwards [hk_tendsto.eventually_ge_atTop 3] with q hq
    exact Nat.le_floor (by norm_num at hq ⊢; exact hq)
  have hq_ge3 : ∀ᶠ (q : ℕ) in Filter.atTop, 3 ≤ q := Filter.eventually_ge_atTop 3
  let b : ℝ := -Real.log α
  have hb : 0 < b := neg_pos.mpr (Real.log_neg hα₀ hα₁)
  have hdecay :
      Filter.Tendsto
        (fun q : ℕ ↦ Real.exp (2 * b) *
          (((q : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) * Real.exp (-(α * b) * (q : ℝ) ^ (1 / 4 : ℝ))))
        Filter.atTop (nhds 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (α * b)
      (mul_pos hα₀ hb)).comp hqrpow
    simpa [mul_zero] using h0.const_mul (Real.exp (2 * b))
  have hsmall : ∀ᶠ (q : ℕ) in Filter.atTop,
      Real.exp (2 * b) *
        (((q : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) * Real.exp (-(α * b) * (q : ℝ) ^ (1 / 4 : ℝ))) ≤
          1 / 2 := by
    filter_upwards [(tendsto_order.1 hdecay).2 (1 / 2) (by norm_num)] with q hq
    exact hq.le
  filter_upwards [hk_ge3, hq_ge3, hsmall] with q hk3 hq3 hq_small hqp
  intro k
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hq_odd : Odd q := by
    rcases hqp.eq_two_or_odd with rfl | hodd
    · omega
    · exact Nat.odd_iff.mpr hodd
  have hk_le_real : 2 * (k : ℝ) ≤ α * (q : ℝ) ^ (1 / 4 : ℝ) := by
    have hfl : (k : ℝ) ≤ α * (q : ℝ) ^ (1 / 4 : ℝ) / 2 :=
      Nat.floor_le (by positivity)
    linarith
  have hk_lt_real : α * (q : ℝ) ^ (1 / 4 : ℝ) - 2 < 2 * (k : ℝ) := by
    have hfl : α * (q : ℝ) ^ (1 / 4 : ℝ) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hkq : 2 * k ≤ q := by
    have hrpow_le : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hle : 2 * (k : ℝ) ≤ (q : ℝ) := by
      calc 2 * (k : ℝ)
        _ ≤ α * (q : ℝ) ^ (1 / 4 : ℝ) := hk_le_real
        _ ≤ 1 * (q : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hα₁.le (by positivity)
        _ ≤ (q : ℝ) := by simpa using hrpow_le
    exact_mod_cast hle
  have hpow_bound :
      (2 * (k : ℝ)) ^ (2 * k) ≤ α ^ (2 * k) * (q : ℝ) ^ ((k : ℝ) / 2) := by
    calc (2 * (k : ℝ)) ^ (2 * k)
      _ ≤ (α * (q : ℝ) ^ (1 / 4 : ℝ)) ^ (2 * k) :=
        pow_le_pow_left₀ (by positivity) hk_le_real _
      _ = α ^ (2 * k) * ((q : ℝ) ^ (1 / 4 : ℝ)) ^ (2 * k) := mul_pow _ _ _
      _ = α ^ (2 * k) * (q : ℝ) ^ ((k : ℝ) / 2) := by
        congr 1
        rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 4 : ℝ)) (2 * k),
          ← Real.rpow_mul hq_pos.le]
        congr 1
        push_cast
        ring
  have hq_alpha_le : (q : ℝ) * α ^ (2 * k) ≤ 1 / 2 := by
    have hq_eq : (q : ℝ) = ((q : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul hq_pos.le]
      norm_num
    have hα_exp : α ^ (2 * k) ≤ Real.exp (2 * b) * Real.exp (-(α * b) * (q : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast α (2 * k), Real.rpow_def_of_pos hα₀]
      have harg : Real.log α * (2 * k : ℕ) ≤
          2 * b + -(α * b) * (q : ℝ) ^ (1 / 4 : ℝ) := by
        have hlog_eq : Real.log α = -b := by simp [b]
        rw [hlog_eq]
        push_cast
        nlinarith [hk_lt_real]
      calc Real.exp (Real.log α * (2 * k : ℕ))
        _ ≤ Real.exp (2 * b + -(α * b) * (q : ℝ) ^ (1 / 4 : ℝ)) := Real.exp_le_exp.mpr harg
        _ = Real.exp (2 * b) * Real.exp (-(α * b) * (q : ℝ) ^ (1 / 4 : ℝ)) := Real.exp_add _ _
    calc (q : ℝ) * α ^ (2 * k)
      _ ≤ ((q : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) *
          (Real.exp (2 * b) * Real.exp (-(α * b) * (q : ℝ) ^ (1 / 4 : ℝ))) := by
        rw [← hq_eq]
        exact mul_le_mul_of_nonneg_left hα_exp hq_pos.le
      _ = Real.exp (2 * b) *
          (((q : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) * Real.exp (-(α * b) * (q : ℝ) ^ (1 / 4 : ℝ))) := by
        ring
      _ ≤ 1 / 2 := hq_small
  have hsplit_q : (q : ℝ) ^ ((k : ℝ) / 2) = (q : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := by
    calc (q : ℝ) ^ ((k : ℝ) / 2)
      _ = (q : ℝ) ^ ((1 : ℝ) + ((k : ℝ) - 2) / 2) := by congr 1; ring
      _ = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := Real.rpow_add hq_pos _ _
      _ = (q : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := by rw [Real.rpow_one]
  have hdiff_ge :
      (1 / 2 : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) ≤
        (q : ℝ) ^ (((k : ℝ) - 2) / 2) - (2 * (k : ℝ)) ^ (2 * k) := by
    have h2k_le : (2 * (k : ℝ)) ^ (2 * k) ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := by
      calc (2 * (k : ℝ)) ^ (2 * k)
        _ ≤ α ^ (2 * k) * (q : ℝ) ^ ((k : ℝ) / 2) := hpow_bound
        _ = ((q : ℝ) * α ^ (2 * k)) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := by
          rw [hsplit_q]; ring
        _ ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) :=
          mul_le_mul_of_nonneg_right hq_alpha_le (by positivity)
    linarith
  have hbinom_ge : (2 : ℝ) ≤ (Nat.choose (2 * k) 2 : ℝ) := by
    have h6 : 6 ≤ 2 * k := by omega
    have hc : 15 ≤ Nat.choose (2 * k) 2 := by
      calc 15 = Nat.choose 6 2 := by decide
        _ ≤ Nat.choose (2 * k) 2 := Nat.choose_le_choose 2 h6
    exact_mod_cast (by omega : 2 ≤ Nat.choose (2 * k) 2)
  have hwan := hWan hqp hq_odd (by omega) hkq
  have hlhs_ge : (q : ℝ) ^ (k : ℝ) ≤
      ((q : ℝ) ^ (((k : ℝ) + 2) / 2)) * (Nat.choose (2 * k) 2 : ℝ) *
        ((q : ℝ) ^ (((k : ℝ) - 2) / 2) - (2 * (k : ℝ)) ^ (2 * k)) := by
    have hprod_q : (q : ℝ) ^ (k : ℝ) =
        (q : ℝ) ^ (((k : ℝ) + 2) / 2) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := by
      rw [← Real.rpow_add hq_pos]
      congr 1; ring
    calc (q : ℝ) ^ (k : ℝ)
      _ = (q : ℝ) ^ (((k : ℝ) + 2) / 2) * 2 * ((1 / 2 : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2)) := by
        rw [hprod_q]; ring
      _ ≤ (q : ℝ) ^ (((k : ℝ) + 2) / 2) * (Nat.choose (2 * k) 2 : ℝ) *
          ((1 / 2 : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2)) := by
        gcongr
      _ ≤ (q : ℝ) ^ (((k : ℝ) + 2) / 2) * (Nat.choose (2 * k) 2 : ℝ) *
          ((q : ℝ) ^ (((k : ℝ) - 2) / 2) - (2 * (k : ℝ)) ^ (2 * k)) := by
        gcongr
  have hfact_le : (Nat.factorial (2 * k) : ℝ) ≤ (q : ℝ) ^ ((k : ℝ) / 2) := by
    have hf : (Nat.factorial (2 * k) : ℝ) ≤ (2 * (k : ℝ)) ^ (2 * k) := by
      exact_mod_cast factorial_le_pow (2 * k)
    have hα_le1 : α ^ (2 * k) ≤ 1 := pow_le_one₀ hα₀.le hα₁.le
    calc (Nat.factorial (2 * k) : ℝ)
      _ ≤ (2 * (k : ℝ)) ^ (2 * k) := hf
      _ ≤ α ^ (2 * k) * (q : ℝ) ^ ((k : ℝ) / 2) := hpow_bound
      _ ≤ 1 * (q : ℝ) ^ ((k : ℝ) / 2) := mul_le_mul_of_nonneg_right hα_le1 (by positivity)
      _ = (q : ℝ) ^ ((k : ℝ) / 2) := one_mul _
  have hrhs_le : ((rsBinaryCoset q k (2 * k)).ncard : ℝ) * (Nat.factorial (2 * k) : ℝ) ≤
      ((rsBinaryCoset q k (2 * k)).ncard : ℝ) * (q : ℝ) ^ ((k : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left hfact_le (Nat.cast_nonneg _)
  have hlt : (q : ℝ) ^ ((k : ℝ) / 2) * (q : ℝ) ^ ((k : ℝ) / 2) <
      ((rsBinaryCoset q k (2 * k)).ncard : ℝ) * (q : ℝ) ^ ((k : ℝ) / 2) := by
    have hhalf : (q : ℝ) ^ (k : ℝ) = (q : ℝ) ^ ((k : ℝ) / 2) * (q : ℝ) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_add hq_pos]
      congr 1; ring
    rw [← hhalf]
    exact (hlhs_ge.trans_lt hwan).trans_le hrhs_le
  exact (lt_of_mul_lt_mul_right hlt (by positivity)).le

/-- Subexponential $2^{\Omega(q^{1/4} \log q)}$ lower bound on
`(rsBinaryCoset q k (2 * k)).ncard` at $k = \lfloor \alpha q^{1/4} / 2 \rfloor$, assuming Wan's
explicit finite-$q$ lower bound. -/
theorem wan_reedSolomon_binaryCoset_two_mul_rpow_eventually_ge
    (hWan : ∀ {q k : ℕ}, q.Prime → Odd q → 1 ≤ k → 2 * k ≤ q →
      ((q : ℝ) ^ (((k : ℝ) + 2) / 2)) * (Nat.choose (2 * k) 2 : ℝ) *
          ((q : ℝ) ^ (((k : ℝ) - 2) / 2) - (2 * (k : ℝ)) ^ (2 * k)) <
        ((rsBinaryCoset q k (2 * k)).ncard : ℝ) * (Nat.factorial (2 * k) : ℝ))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ c > (0 : ℝ), ∀ᶠ (q : ℕ) in Filter.atTop, q.Prime →
      let k : ℕ := ⌊α * (q : ℝ) ^ (1 / 4 : ℝ) / 2⌋₊
      (2 : ℝ) ^ (c * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ)) ≤
        ((rsBinaryCoset q k (2 * k)).ncard : ℝ) := by
  refine ⟨α / 8, by positivity, ?_⟩
  have hqrpow : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp natCast_tendsto_atTop
  have hlarge : ∀ᶠ (q : ℕ) in Filter.atTop, 4 / α ≤ (q : ℝ) ^ (1 / 4 : ℝ) :=
    hqrpow.eventually_ge_atTop (4 / α)
  have hq1 : ∀ᶠ (q : ℕ) in Filter.atTop, 1 ≤ q := Filter.eventually_ge_atTop 1
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at h
  filter_upwards [wan_reedSolomon_binaryCoset_two_mul_eventually_ge hWan hα₀ hα₁, hlarge, hq1]
    with q hwan hq_big hq_ge1 hqp
  intro k
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1R
  have hk_ge : (α / 8) * (q : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) / 2 := by
    have hfl : α * (q : ℝ) ^ (1 / 4 : ℝ) / 2 - 1 < (k : ℝ) := by
      linarith [Nat.lt_floor_add_one (α * (q : ℝ) ^ (1 / 4 : ℝ) / 2)]
    have h1 : 1 ≤ (α / 4) * (q : ℝ) ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq_big (by positivity : 0 ≤ α / 4)
      have hmul : α / 4 * (4 / α) = 1 := by field_simp
      linarith
    linarith
  have hexp_le :
      Real.log 2 * ((α / 8) * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ)) ≤
        Real.log (q : ℝ) * ((k : ℝ) / 2) := by
    have h1 : Real.log 2 * ((α / 8) * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ)) ≤
        1 * ((α / 8) * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hlog2 (by positivity)
    have h2 : 1 * ((α / 8) * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ)) ≤
        ((k : ℝ) / 2) * Real.log (q : ℝ) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right hk_ge hlogq
    linarith
  have hrpow_le : (2 : ℝ) ^ ((α / 8) * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ)) ≤
      (q : ℝ) ^ ((k : ℝ) / 2) := by
    conv_lhs => rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    conv_rhs => rw [Real.rpow_def_of_pos hq_pos]
    exact Real.exp_le_exp.mpr hexp_le
  exact hrpow_le.trans (hwan hqp)

end EndpointCorollaries

/-! ### Unconditional Base Cases and Sharpness Counterexamples -/

section BaseAndSharpness

/-- Unconditional base case under standard Lean axioms: for every prime `q` and every
`k ∈ {1, 2}` with `2 * k ≤ q`, Wan's explicit inequality holds unconditionally. -/
theorem wan_bound_unconditional_of_le_two {q k : ℕ}
    (hq : q.Prime) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) (hkq : 2 * k ≤ q) :
    ((q : ℝ) ^ (((k : ℝ) + 2) / 2)) * (Nat.choose (2 * k) 2 : ℝ) *
        ((q : ℝ) ^ (((k : ℝ) - 2) / 2) - (2 * (k : ℝ)) ^ (2 * k)) <
      ((rsBinaryCoset q k (2 * k)).ncard : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
  have hrhs_pos : 0 < ((rsBinaryCoset q k (2 * k)).ncard : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
    have hnc : (1 : ℝ) ≤ ((rsBinaryCoset q k (2 * k)).ncard : ℝ) := by
      exact_mod_cast one_le_ncard_rsBinaryCoset hkq
    positivity
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have := hq.one_lt
    exact_mod_cast this.le
  have hlhs_neg :
      ((q : ℝ) ^ (((k : ℝ) + 2) / 2)) * (Nat.choose (2 * k) 2 : ℝ) *
        ((q : ℝ) ^ (((k : ℝ) - 2) / 2) - (2 * (k : ℝ)) ^ (2 * k)) < 0 := by
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · have hpow_le : (q : ℝ) ^ (((1 : ℝ) - 2) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
      have hdiff :
          (q : ℝ) ^ ((((1 : ℕ) : ℝ) - 2) / 2) - (2 * ((1 : ℕ) : ℝ)) ^ (2 * 1) < 0 := by
        norm_num at hpow_le ⊢
        linarith
      have hfront : 0 < ((q : ℝ) ^ ((((1 : ℕ) : ℝ) + 2) / 2)) * (Nat.choose (2 * 1) 2 : ℝ) := by
        have hc : Nat.choose 2 2 = 1 := by decide
        rw [show 2 * 1 = 2 by rfl, hc]
        positivity
      exact mul_neg_of_pos_of_neg hfront hdiff
    · have hdiff :
          (q : ℝ) ^ ((((2 : ℕ) : ℝ) - 2) / 2) - (2 * ((2 : ℕ) : ℝ)) ^ (2 * 2) < 0 := by
        norm_num
      have hfront : 0 < ((q : ℝ) ^ ((((2 : ℕ) : ℝ) + 2) / 2)) * (Nat.choose (2 * 2) 2 : ℝ) := by
        have hc : Nat.choose 4 2 = 6 := by decide
        rw [show 2 * 2 = 4 by rfl, hc]
        positivity
      exact mul_neg_of_pos_of_neg hfront hdiff
  exact hlhs_neg.trans hrhs_pos

/-- Unconditional exact evaluation at `k = 1` under standard Lean axioms:
`(rsBinaryCoset q 1 2).ncard = Nat.choose q 2` and
`(rsBinaryCoset q 1 2).ncard * Nat.factorial 2 = q * (q - 1)`. -/
theorem wan_bound_unconditional_k_one_exact (q : ℕ) :
    (rsBinaryCoset q 1 2).ncard = Nat.choose q 2 ∧
      (rsBinaryCoset q 1 2).ncard * Nat.factorial 2 = q * (q - 1) := by
  rw [ncard_rsBinaryCoset_one q 2]
  refine ⟨rfl, ?_⟩
  rw [Nat.choose_two_right, Nat.factorial_two]
  exact Nat.div_mul_cancel (Nat.even_mul_pred_self q).two_dvd

/-- Sharpness of `2 * k ≤ q`: whenever `q < 2 * k`, no binary vector of length `q` can have
coordinate sum `2 * k`, so `PaperLib.ReedSolomonLattice.rsBinaryCoset q k (2 * k) = ∅` and its
cardinality is `0`. -/
theorem wan_sharpness_two_mul_gt {q k : ℕ} (hqk : q < 2 * k) :
    rsBinaryCoset q k (2 * k) = ∅ ∧ (rsBinaryCoset q k (2 * k)).ncard = 0 := by
  have hempty : rsBinaryCoset q k (2 * k) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, mem_rsBinaryCoset_iff, not_and]
    intro _ hx01 hxsum
    have hle : ∑ i : Fin q, x i ≤ (q : ℝ) := by
      calc ∑ i : Fin q, x i
        _ ≤ ∑ _i : Fin q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rcases hx01 i with hi | hi <;> simp [hi]
        _ = (q : ℝ) := by simp
    have hlt : (q : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_lt.mpr hqk
    linarith
  exact ⟨hempty, by rw [hempty, Set.ncard_empty]⟩

/-- Concrete sharpness witness at the odd prime `q = 3` and `k = 2` (so `2 * k = 4 > q`):
`rsBinaryCoset 3 2 4 = ∅` and `((rsBinaryCoset 3 2 4).ncard : ℝ) < (3 : ℝ) ^ ((2 : ℝ) / 2)`. -/
theorem wan_sharpness_three_two :
    rsBinaryCoset 3 2 4 = ∅ ∧
      ((rsBinaryCoset 3 2 4).ncard : ℝ) < (3 : ℝ) ^ ((2 : ℝ) / 2) := by
  obtain ⟨hempty, hcard⟩ := wan_sharpness_two_mul_gt (q := 3) (k := 2) (by omega)
  refine ⟨hempty, ?_⟩
  rw [show (2 * 2 : ℕ) = 4 by rfl] at hcard
  rw [hcard]
  norm_num

end BaseAndSharpness

end PaperLib.ReedSolomonLattice
