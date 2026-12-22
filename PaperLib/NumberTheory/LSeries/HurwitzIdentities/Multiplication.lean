module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hurwitz Zeta Multiplication Laws and Rational Shift Specializations

This module proves the Gauss multiplication and distribution formulas for `HurwitzZeta.hurwitzZeta`
on $\mathbb{C} \setminus \{1\}$, together with closed-form specializations at the rational shifts
$1/2$, $1/3$, $1/4$, and $1/6$ for both `hurwitzZeta` and `hurwitzZetaEven`, and sharpness of the
duplication formula at the pole $s = 1$.

## Main declarations

- `HurwitzZeta.hurwitzZeta_sum_div_nat`, `HurwitzZeta.hurwitzZeta_sum_Icc_div_nat`,
  `HurwitzZeta.hurwitzZeta_add_half_eq_two_cpow_mul`,
  `HurwitzZeta.hurwitzZeta_half_one_eq_riemannZeta_add`
- `HurwitzZeta.hurwitzZeta_half`, `HurwitzZeta.hurwitzZeta_third_add_two_thirds`,
  `HurwitzZeta.hurwitzZeta_quarter_add_three_quarters`,
  `HurwitzZeta.hurwitzZeta_sixth_add_five_sixths`
- `HurwitzZeta.hurwitzZetaEven_half`, `HurwitzZeta.hurwitzZetaEven_third`,
  `HurwitzZeta.hurwitzZetaEven_quarter`, `HurwitzZeta.hurwitzZetaEven_sixth`

## References

* Laurent Bétermin, Ladislav Šamaj, Igor Travěnec, *On off-critical zeros of lattice energies in
  the neighborhood of the Riemann zeta function*, arXiv:2307.06002 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Complex Real Set Filter
open scoped Topology BigOperators

namespace HurwitzZeta

private lemma unitAddCircle_one : ((1 : ℝ) : UnitAddCircle) = 0 :=
  AddCircle.coe_period 1

private lemma unitAddCircle_one_sub (a : ℝ) :
    (((1 - a : ℝ) : UnitAddCircle)) = -(a : UnitAddCircle) := by
  rw [sub_eq_add_neg, AddCircle.coe_add, unitAddCircle_one, zero_add, AddCircle.coe_neg]

private lemma isPreconnected_compl_one : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) 1).isPreconnected

private lemma hasSum_hurwitzZeta_mul_div_nat {k : ℕ} (hk : 0 < k) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / (k : ℝ))) {s : ℂ} (hs : 1 < s.re) :
    ∑ j ∈ Finset.range k, hurwitzZeta (((x + (j : ℝ) / (k : ℝ) : ℝ) : UnitAddCircle)) s =
      (k : ℂ) ^ s * hurwitzZeta (((k : ℝ) * x : ℝ) : UnitAddCircle) s := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hmem_kx : (k : ℝ) * x ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg hk_pos.le hx.1, ?_⟩
    calc (k : ℝ) * x ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hx.2 hk_pos.le
      _ = 1 := mul_one_div_cancel hk_pos.ne'
  have hRHS := (hasSum_hurwitzZeta_of_one_lt_re hmem_kx hs).mul_left ((k : ℂ) ^ s)
  have hfin : ∀ j : Fin k,
      HasSum (fun m : ℕ ↦ (k : ℂ) ^ s * (1 / (((k * m + j.val : ℕ) : ℂ) + ((k : ℝ) * x : ℂ)) ^ s))
        (hurwitzZeta (((x + (j.val : ℝ) / (k : ℝ) : ℝ) : UnitAddCircle)) s) := by
    intro j
    have hj_lt : j.val < k := j.isLt
    have hmem_j : x + (j.val : ℝ) / (k : ℝ) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨add_nonneg hx.1 (div_nonneg (Nat.cast_nonneg _) hk_pos.le), ?_⟩
      have h1 : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj_lt
      calc x + (j.val : ℝ) / (k : ℝ) ≤ 1 / (k : ℝ) + (j.val : ℝ) / (k : ℝ) := by gcongr; exact hx.2
        _ = ((j.val : ℝ) + 1) / (k : ℝ) := by ring
        _ ≤ (k : ℝ) / (k : ℝ) := by gcongr
        _ = 1 := div_self hk_pos.ne'
    refine (hasSum_hurwitzZeta_of_one_lt_re hmem_j hs).congr_fun fun m ↦ ?_
    have h1 : (((k * m + j.val : ℕ) : ℂ) + ((k : ℝ) * x : ℂ)) =
        (((k : ℝ) * ((m : ℝ) + (x + (j.val : ℝ) / (k : ℝ))) : ℝ) : ℂ) := by
      push_cast; field_simp [hk_pos.ne']; ring
    have hcp : (((k * m + j.val : ℕ) : ℂ) + ((k : ℝ) * x : ℂ)) ^ s =
        (k : ℂ) ^ s * ((m : ℂ) + ((x + (j.val : ℝ) / (k : ℝ) : ℝ) : ℂ)) ^ s := by
      rw [h1, Complex.ofReal_mul, Complex.ofReal_mul_cpow hk_pos.le]
      push_cast; rfl
    rw [hcp, mul_one_div, div_mul_eq_div_div, div_self (cpow_ne_zero_iff.mpr (Or.inl hk_ne)),
      one_div]
  let he : (Fin k × ℕ) ≃ ℕ :=
    ⟨fun p ↦ k * p.2 + p.1.val, fun n ↦ (⟨n % k, Nat.mod_lt n hk⟩, n / k),
      fun ⟨j, m⟩ ↦ by
        dsimp only
        refine Prod.ext (Fin.ext ?_) ?_
        · simp [Nat.add_comm, Nat.mod_eq_of_lt j.isLt]
        · rw [Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt]; rfl,
      fun n ↦ Nat.div_add_mod n k⟩
  have hprod : HasSum (fun p : Fin k × ℕ ↦
      (k : ℂ) ^ s * (1 / (((k * p.2 + p.1.val : ℕ) : ℂ) + ((k : ℝ) * x : ℂ)) ^ s))
      ((k : ℂ) ^ s * hurwitzZeta (((k : ℝ) * x : ℝ) : UnitAddCircle) s) :=
    ((Equiv.hasSum_iff he).mpr hRHS).congr_fun fun p ↦ by
      have hp : k * p.2 + p.1.val = he p := rfl
      simp only [hp, Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hfib := hprod.prod_fiberwise hfin
  have huniq := ((hasSum_fintype _).unique hfib)
  have hsum_eq :
      ∑ j : Fin k, hurwitzZeta (((x + (j.val : ℝ) / (k : ℝ) : ℝ) : UnitAddCircle)) s =
      ∑ j ∈ Finset.range k, hurwitzZeta (((x + (j : ℝ) / (k : ℝ) : ℝ) : UnitAddCircle)) s := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Finset.mem_range.mp hj]
  rw [← hsum_eq]
  exact huniq

/-- Gauss multiplication formula for the Hurwitz zeta function on $\mathbb{C} \setminus \{1\}$:
for $k \ge 1$, $x \in [0, 1/k]$, and $s \neq 1$,
$\sum_{j=0}^{k-1} \zeta(s, x + j/k) = k^s \zeta(s, k x)$. -/
theorem hurwitzZeta_sum_div_nat {k : ℕ} (hk : 0 < k) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (1 / (k : ℝ))) {s : ℂ} (hs : s ≠ 1) :
    ∑ j ∈ Finset.range k, hurwitzZeta (((x + (j : ℝ) / (k : ℝ) : ℝ) : UnitAddCircle)) s =
      (k : ℂ) ^ s * hurwitzZeta (((k : ℝ) * x : ℝ) : UnitAddCircle) s := by
  let U : Set ℂ := {(1 : ℂ)}ᶜ
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hLHS : AnalyticOnNhd ℂ (fun z : ℂ ↦
      ∑ j ∈ Finset.range k, hurwitzZeta (((x + (j : ℝ) / (k : ℝ) : ℝ) : UnitAddCircle)) z) U :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦ (DifferentiableAt.fun_sum fun j _ ↦
      differentiableAt_hurwitzZeta _ hz).differentiableWithinAt) isOpen_compl_singleton
  have hRHS : AnalyticOnNhd ℂ (fun z : ℂ ↦
      (k : ℂ) ^ z * hurwitzZeta (((k : ℝ) * x : ℝ) : UnitAddCircle) z) U :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦ ((differentiable_id.const_cpow (Or.inl hk_ne) z).mul
      (differentiableAt_hurwitzZeta _ hz)).differentiableWithinAt) isOpen_compl_singleton
  have h2U : (2 : ℂ) ∈ U := by norm_num [U]
  have hev : (fun z : ℂ ↦
      ∑ j ∈ Finset.range k,
        hurwitzZeta (((x + (j : ℝ) / (k : ℝ) : ℝ) : UnitAddCircle)) z) =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ ↦ (k : ℂ) ^ z * hurwitzZeta (((k : ℝ) * x : ℝ) : UnitAddCircle) z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hasSum_hurwitzZeta_mul_div_nat hk hx hz
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS isPreconnected_compl_one h2U hev hs

/-- Distribution formula for `hurwitzZeta` summed over $1 \le n \le k$ for all $s \neq 1$:
$\sum_{n=1}^k \zeta(s, n / k) = k^s \zeta(s)$. -/
theorem hurwitzZeta_sum_Icc_div_nat {k : ℕ} (hk : 0 < k) {s : ℂ} (hs : s ≠ 1) :
    ∑ n ∈ Finset.Icc 1 k, hurwitzZeta (((n : ℝ) / (k : ℝ) : ℝ) : UnitAddCircle) s =
      (k : ℂ) ^ s * riemannZeta s := by
  have hx0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / (k : ℝ)) := ⟨le_rfl, by positivity⟩
  have h := hurwitzZeta_sum_div_nat hk hx0 hs
  simp only [zero_add, mul_zero, QuotientAddGroup.mk_zero, hurwitzZeta_zero] at h
  rw [← h]
  have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsplit' : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, hsplit', Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h0 : hurwitzZeta (((((0 : ℕ) : ℝ) / (k : ℝ)) : ℝ) : UnitAddCircle) s =
      hurwitzZeta (((((k : ℝ) / (k : ℝ)) : ℝ) : UnitAddCircle)) s := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp [div_self hk0, unitAddCircle_one, QuotientAddGroup.mk_zero]
  rw [← h0]

/-- Duplication identity for `hurwitzZeta` valid for all $x \in [0, 1/2]$ and $s \neq 1$:
$\zeta(s, x) + \zeta(s, 1/2 + x) = 2^s \zeta(s, 2 x)$. -/
theorem hurwitzZeta_add_half_eq_two_cpow_mul {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2))
    {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta (x : UnitAddCircle) s + hurwitzZeta (((1 / 2 + x : ℝ) : UnitAddCircle)) s =
      (2 : ℂ) ^ s * hurwitzZeta (((2 * x : ℝ) : UnitAddCircle)) s := by
  have h := hurwitzZeta_sum_div_nat (k := 2) two_pos (by simpa [one_div] using hx) hs
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one, Nat.cast_ofNat] at h
  simpa [one_div, add_comm x (2⁻¹ : ℝ)] using h

/-- Specialization at $a = 1/2$ for all $s \neq 1$: $\zeta(s, 1/2) = (2^s - 1)\zeta(s)$. -/
theorem hurwitzZeta_half {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s = ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  have h := hurwitzZeta_add_half_eq_two_cpow_mul (left_mem_Icc.mpr (by norm_num)) hs
  simp only [QuotientAddGroup.mk_zero, add_zero, mul_zero, hurwitzZeta_zero] at h
  linear_combination h

/-- Sharpness at $s = 1$: the regularized Hurwitz value satisfies
$\zeta(1, 1/2) = \zeta(1) + 2 \log 2$, so the duplication law fails at $s = 1$. -/
theorem hurwitzZeta_half_one_eq_riemannZeta_add :
    hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) 1 = riemannZeta 1 + (2 : ℂ) * Real.log 2 := by
  have hlim1 : Tendsto (fun s : ℂ ↦ hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s -
      1 / (s - 1) / Gammaℝ s) (𝓝[≠] 1)
      (𝓝 (hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) 1)) :=
    (tendsto_hurwitzZeta_sub_one_div_nhds_one _).mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (fun s : ℂ ↦ riemannZeta s - 1 / (s - 1) / Gammaℝ s) (𝓝[≠] 1)
      (𝓝 (riemannZeta 1)) := by
    simpa only [← HurwitzZeta.hurwitzZeta_zero] using
      (tendsto_hurwitzZeta_sub_one_div_nhds_one 0).mono_left nhdsWithin_le_nhds
  have hpow_deriv : HasDerivAt (fun s : ℂ ↦ (2 : ℂ) ^ s) ((2 : ℂ) * Complex.log 2) 1 := by
    have h := (hasDerivAt_id (1 : ℂ)).const_cpow (Or.inl two_ne_zero)
    simpa [mul_comm] using h
  have hlim_pow : Tendsto (fun s : ℂ ↦ ((2 : ℂ) ^ s - 2) / (s - 1)) (𝓝[≠] 1)
      (𝓝 ((2 : ℂ) * Complex.log 2)) := by
    rw [hasDerivAt_iff_tendsto_slope] at hpow_deriv
    refine hpow_deriv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [slope_def_field]
  have hlim_gamma : Tendsto (fun s : ℂ ↦ (Gammaℝ s)⁻¹) (𝓝[≠] 1) (𝓝 1) := by
    have h := differentiable_Gammaℝ_inv.continuous.tendsto 1
    simpa [Gammaℝ_one] using h.mono_left nhdsWithin_le_nhds
  have hlim_g1 : Tendsto (fun s : ℂ ↦ ((2 : ℂ) ^ s - 2) / (s - 1) / Gammaℝ s) (𝓝[≠] 1)
      (𝓝 ((2 : ℂ) * Complex.log 2)) := by
    have h := hlim_pow.mul hlim_gamma
    simp only [mul_one, ← div_eq_mul_inv] at h
    exact h
  have hlim_2s : Tendsto (fun s : ℂ ↦ (2 : ℂ) ^ s - 1) (𝓝[≠] 1) (𝓝 1) := by
    have h := (hasDerivAt_id (1 : ℂ)).const_cpow (Or.inl two_ne_zero) |>.continuousAt.tendsto
    have h1 : Tendsto (fun x : ℂ ↦ (2 : ℂ) ^ id x - 1) (𝓝 1) (𝓝 ((2 : ℂ) ^ id (1 : ℂ) - 1)) :=
      h.sub tendsto_const_nhds
    have h2 : (2 : ℂ) ^ id (1 : ℂ) - 1 = 1 := by norm_num
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun s : ℂ ↦ hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s -
      1 / (s - 1) / Gammaℝ s) (𝓝[≠] 1)
      (𝓝 (riemannZeta 1 + (2 : ℂ) * Real.log 2)) := by
    have hlog2 : Complex.log 2 = (Real.log 2 : ℂ) := (Complex.ofReal_log zero_le_two).symm
    have hprod := (hlim_2s.mul hlim0).add hlim_g1
    rw [one_mul, hlog2] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
    rw [hurwitzZeta_half hs]
    ring
  exact tendsto_nhds_unique hlim1 hlim2

/-- Specialization at $a = 1/3, 2/3$ for all $s \neq 1$:
$\zeta(s, 1/3) + \zeta(s, 2/3) = (3^s - 1)\zeta(s)$. -/
theorem hurwitzZeta_third_add_two_thirds {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) s + hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) s =
      ((3 : ℂ) ^ s - 1) * riemannZeta s := by
  have h := hurwitzZeta_sum_Icc_div_nat (k := 3) (by decide) hs
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    or_self, not_false_eq_true, show (2 : ℕ) ≠ 3 by decide, Finset.sum_singleton, Nat.cast_one,
    Nat.cast_ofNat, div_self (by norm_num : (3 : ℝ) ≠ 0), unitAddCircle_one,
    hurwitzZeta_zero] at h
  linear_combination h

/-- Specialization at $a = 1/4, 3/4$ for all $s \neq 1$:
$\zeta(s, 1/4) + \zeta(s, 3/4) = (4^s - 2^s)\zeta(s)$. -/
theorem hurwitzZeta_quarter_add_three_quarters {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s + hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s =
      ((4 : ℂ) ^ s - (2 : ℂ) ^ s) * riemannZeta s := by
  have h := hurwitzZeta_add_half_eq_two_cpow_mul
    (x := (1 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩ hs
  have h1 : (1 / 2 + 1 / 4 : ℝ) = 3 / 4 := by norm_num
  have h2 : (2 * (1 / 4 : ℝ) : ℝ) = 1 / 2 := by norm_num
  rw [h1, h2, hurwitzZeta_half hs] at h
  have h4 : (2 : ℂ) ^ s * ((2 : ℂ) ^ s - 1) = (4 : ℂ) ^ s - (2 : ℂ) ^ s := by
    have hmul := Complex.ofReal_mul_cpow (a := (2 : ℝ)) (by norm_num) (2 : ℂ) s
    norm_num at hmul
    rw [mul_sub, mul_one, ← hmul]
  rw [h, ← mul_assoc, h4]

/-- Specialization at $a = 1/6, 5/6$ for all $s \neq 1$:
$\zeta(s, 1/6) + \zeta(s, 5/6) = (6^s - 3^s - 2^s + 1)\zeta(s)$. -/
theorem hurwitzZeta_sixth_add_five_sixths {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta ((1 / 6 : ℝ) : UnitAddCircle) s + hurwitzZeta ((5 / 6 : ℝ) : UnitAddCircle) s =
      ((6 : ℂ) ^ s - (3 : ℂ) ^ s - (2 : ℂ) ^ s + 1) * riemannZeta s := by
  have h := hurwitzZeta_sum_Icc_div_nat (k := 6) (by decide) hs
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    not_false_eq_true, OfNat.one_ne_ofNat, or_self, show (2 : ℕ) ≠ 3 by decide,
    show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 6 by decide,
    show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 5 by decide, show (3 : ℕ) ≠ 6 by decide,
    show (4 : ℕ) ≠ 5 by decide, show (4 : ℕ) ≠ 6 by decide, show (5 : ℕ) ≠ 6 by decide,
    Nat.cast_one, Nat.cast_ofNat, div_self (by norm_num : (6 : ℝ) ≠ 0),
    unitAddCircle_one, hurwitzZeta_zero] at h
  have h26 : ((2 : ℝ) / 6 : ℝ) = 1 / 3 := by norm_num
  have h36 : ((3 : ℝ) / 6 : ℝ) = 1 / 2 := by norm_num
  have h46 : ((4 : ℝ) / 6 : ℝ) = 2 / 3 := by norm_num
  rw [h26, h36, h46, hurwitzZeta_half hs] at h
  have hthird := hurwitzZeta_third_add_two_thirds hs
  linear_combination h - hthird

/-- Even Hurwitz zeta at $a = 1/2$ for all $s \neq 1$. -/
theorem hurwitzZetaEven_half {s : ℂ} (hs : s ≠ 1) :
    hurwitzZetaEven ((1 / 2 : ℝ) : UnitAddCircle) s = ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  have hneg : -(((1 / 2 : ℝ) : UnitAddCircle)) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [← unitAddCircle_one_sub]; norm_num
  rw [hurwitzZetaEven_eq, hneg, hurwitzZeta_half hs]
  ring

/-- Even Hurwitz zeta at $a = 1/3$ for all $s \neq 1$. -/
theorem hurwitzZetaEven_third {s : ℂ} (hs : s ≠ 1) :
    hurwitzZetaEven ((1 / 3 : ℝ) : UnitAddCircle) s = (((3 : ℂ) ^ s - 1) / 2) * riemannZeta s := by
  have hneg : -(((1 / 3 : ℝ) : UnitAddCircle)) = ((2 / 3 : ℝ) : UnitAddCircle) := by
    rw [← unitAddCircle_one_sub]; norm_num
  rw [hurwitzZetaEven_eq, hneg, hurwitzZeta_third_add_two_thirds hs]
  ring

/-- Even Hurwitz zeta at $a = 1/4$ for all $s \neq 1$. -/
theorem hurwitzZetaEven_quarter {s : ℂ} (hs : s ≠ 1) :
    hurwitzZetaEven ((1 / 4 : ℝ) : UnitAddCircle) s =
      (((4 : ℂ) ^ s - (2 : ℂ) ^ s) / 2) * riemannZeta s := by
  have hneg : -(((1 / 4 : ℝ) : UnitAddCircle)) = ((3 / 4 : ℝ) : UnitAddCircle) := by
    rw [← unitAddCircle_one_sub]; norm_num
  rw [hurwitzZetaEven_eq, hneg, hurwitzZeta_quarter_add_three_quarters hs]
  ring

/-- Even Hurwitz zeta at $a = 1/6$ for all $s \neq 1$. -/
theorem hurwitzZetaEven_sixth {s : ℂ} (hs : s ≠ 1) :
    hurwitzZetaEven ((1 / 6 : ℝ) : UnitAddCircle) s =
      (((6 : ℂ) ^ s - (3 : ℂ) ^ s - (2 : ℂ) ^ s + 1) / 2) * riemannZeta s := by
  have hneg : -(((1 / 6 : ℝ) : UnitAddCircle)) = ((5 / 6 : ℝ) : UnitAddCircle) := by
    rw [← unitAddCircle_one_sub]; norm_num
  rw [hurwitzZetaEven_eq, hneg, hurwitzZeta_sixth_add_five_sixths hs]
  ring

end HurwitzZeta
