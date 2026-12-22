module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.Analysis.CompactAbelianProjection.PolytorusSidonLower
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Homogeneous Dirichlet Sidon Lower Bound on $\Omega$-Shells

This module establishes the unconditional polynomial lower bound for the finite Dirichlet
Sidon constant `SteinhausMultiplicative.dirichletSidonConstant` on the $m$-homogeneous
prime-factor shells $N_\Omega(m, x) = \{1 \le n \le \lfloor x \rfloor : \Omega(n) = m\}$
(`SteinhausMultiplicative.omegaShell m x`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with the prime-power reconstruction and dyadic
prime-counting bounds shared with `SteinhausMultiplicative.HomogeneousSidon`.

## Main declarations

- `SteinhausMultiplicative.prodNthPrimePow`,
  `SteinhausMultiplicative.prodNthPrimePow_def`,
  `SteinhausMultiplicative.prodNthPrimePow_pos`,
  `SteinhausMultiplicative.cardFactors_prodNthPrimePow`,
  `SteinhausMultiplicative.prodNthPrimePow_truncExpVec`,
  `SteinhausMultiplicative.truncExpVec_prodNthPrimePow`
- `SteinhausMultiplicative.exists_dyadic_primeCounting_upper`
- `SteinhausMultiplicative.homogeneous_sidon_lower_ge_two`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Real

namespace SteinhausMultiplicative

/-- Integer reconstructed from a finite non-negative exponent vector over the first `r` primes:
$\prod_{j=0}^{r-1} p_j^{|\alpha_j|}$. -/
def prodNthPrimePow {r : ℕ} (α : Fin r → ℤ) : ℕ :=
  ∏ j : Fin r, nthPrime j.val ^ (α j).natAbs

/-- Definitional expansion of `prodNthPrimePow`. -/
lemma prodNthPrimePow_def {r : ℕ} (α : Fin r → ℤ) :
    prodNthPrimePow α = ∏ j : Fin r, nthPrime j.val ^ (α j).natAbs := by
  unfold prodNthPrimePow; rfl

/-- Every reconstructed integer `prodNthPrimePow α` is at least `1`. -/
lemma prodNthPrimePow_pos {r : ℕ} (α : Fin r → ℤ) : 1 ≤ prodNthPrimePow α :=
  Finset.one_le_prod fun j _ ↦ Nat.one_le_pow _ _ (Nat.one_le_of_lt (two_le_nthPrime j.val))

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℤ) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih => rw [Finset.sum_cons, add_apply, ih, Finset.sum_cons]

private lemma primeExpFinsupp_finset_prod {r : ℕ} (s : Finset (Fin r)) (e : Fin r → ℕ) :
    primeExpFinsupp (∏ j ∈ s, nthPrime j.val ^ e j) =
      ∑ j ∈ s, e j • Finsupp.single j.val (1 : ℤ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    have ha_ne : nthPrime a.val ^ e a ≠ 0 := pow_ne_zero _ (prime_nthPrime a.val).ne_zero
    have ht_ne : (∏ j ∈ t, nthPrime j.val ^ e j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (prime_nthPrime j.val).ne_zero
    rw [Finset.prod_cons, primeExpFinsupp_mul ha_ne ht_ne, primeExpFinsupp_pow,
      primeExpFinsupp_prime, ih, Finset.sum_cons]

private lemma primeExpFinsupp_prodNthPrimePow {r : ℕ} {α : Fin r → ℤ} (hα : ∀ j, 0 ≤ α j)
    (k : ℕ) :
    primeExpFinsupp (prodNthPrimePow α) k = if h : k < r then α ⟨k, h⟩ else 0 := by
  rw [prodNthPrimePow, primeExpFinsupp_finset_prod, finsupp_sum_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [Int.natAbs_of_nonneg (hα ⟨k, hk⟩)]
    · intro j _ hj; simp [show j.val ≠ k from fun h ↦ hj (Fin.ext h)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.val ≠ k by omega]

/-- Truncating prime exponents of `prodNthPrimePow α` recovers `α` for non-negative `α`. -/
lemma truncExpVec_prodNthPrimePow {r : ℕ} {α : Fin r → ℤ} (hα : ∀ j, 0 ≤ α j) :
    truncExpVec r (prodNthPrimePow α) = α := by
  ext j; simp [truncExpVec_apply, primeExpFinsupp_prodNthPrimePow hα j.val, j.isLt]

private lemma cardFactors_finset_prod {r : ℕ} (s : Finset (Fin r)) (e : Fin r → ℕ) :
    ArithmeticFunction.cardFactors (∏ j ∈ s, nthPrime j.val ^ e j) = ∑ j ∈ s, e j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    have ha_ne : nthPrime a.val ^ e a ≠ 0 := pow_ne_zero _ (prime_nthPrime a.val).ne_zero
    have ht_ne : (∏ j ∈ t, nthPrime j.val ^ e j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (prime_nthPrime j.val).ne_zero
    rw [Finset.prod_cons, ArithmeticFunction.cardFactors_mul ha_ne ht_ne,
      ArithmeticFunction.cardFactors_pow,
      ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr (prime_nthPrime a.val),
      mul_one, ih, Finset.sum_cons]

/-- Total prime-factor multiplicity $\Omega(n(\alpha))$ equals $\sum_{j=0}^{r-1} |\alpha_j|$. -/
lemma cardFactors_prodNthPrimePow {r : ℕ} (α : Fin r → ℤ) :
    ArithmeticFunction.cardFactors (prodNthPrimePow α) = ∑ j : Fin r, (α j).natAbs :=
  cardFactors_finset_prod Finset.univ (fun j ↦ (α j).natAbs)

/-- Reconstructing from `truncExpVec r n` recovers `n` when `1 ≤ n` is supported on the first
`r` primes. -/
lemma prodNthPrimePow_truncExpVec {r n : ℕ} (hn : 1 ≤ n)
    (hr : ∀ k ≥ r, primeExpFinsupp n k = 0) :
    prodNthPrimePow (truncExpVec r n) = n := by
  have hnn : ∀ j : Fin r, 0 ≤ truncExpVec r n j := fun j ↦ by
    rw [truncExpVec_apply]; exact primeExpFinsupp_nonneg n j.val
  rw [← primeExpFinsupp_eq_iff (prodNthPrimePow_pos _) hn]
  ext k; rw [primeExpFinsupp_prodNthPrimePow hnn k]
  by_cases hk : k < r
  · simp [hk, truncExpVec_apply]
  · simp [hk, hr k (not_lt.mp hk)]

private lemma primeCounting_lower_eventually :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      (1 / 2 : ℝ) * (y / Real.log y) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp <|
    Nat.tendsto_primeCounting_floor_div_div_log.eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  refine ⟨max 3 Y₁, le_max_left _ _, fun y hy ↦ ?_⟩
  have hy3 : 3 ≤ y := (le_max_left 3 Y₁).trans hy
  have hdiv_pos : 0 < y / Real.log y := div_pos (by linarith) (Real.log_pos (by linarith))
  exact (le_div_iff₀ hdiv_pos).mp (hY₁ y ((le_max_right 3 Y₁).trans hy))

/-- Uniform Chebyshev-type upper bound on prime counts up to dyadic cutoffs $2^{s+1}$ for all
$s \ge 1$. -/
lemma exists_dyadic_primeCounting_upper :
    ∃ C_P : ℝ, 1 ≤ C_P ∧ ∀ s : ℕ, 1 ≤ s →
      (Nat.primeCounting (2 ^ (s + 1)) : ℝ) ≤ C_P * ((2 : ℝ) ^ s / (s : ℝ)) := by
  obtain ⟨U₁, hU₁⟩ := Filter.eventually_atTop.mp <|
    Nat.tendsto_primeCounting_floor_div_div_log.eventually
      (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
  set S₀ : ℕ := ⌈max 4 U₁⌉₊ + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_P : ℝ := max 1 (max (4 / Real.log 2) (4 * (S₀ : ℝ)))
  refine ⟨C_P, le_max_left _ _, fun s hs ↦ ?_⟩
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  by_cases hbig : S₀ ≤ s
  · have hnat_le : ⌈max 4 U₁⌉₊ ≤ 2 ^ (s + 1) := by
      have hs1 : S₀ ≤ s + 1 := hbig.trans (Nat.le_succ s)
      have hpow : s + 1 ≤ 2 ^ (s + 1) := Nat.lt_two_pow_self.le
      have hceil : ⌈max 4 U₁⌉₊ ≤ S₀ := Nat.le_succ _
      exact hceil.trans (hs1.trans hpow)
    have hu_ge : max 4 U₁ ≤ ((2 ^ (s + 1) : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat_le)
    have hratio := hU₁ ((2 ^ (s + 1) : ℕ) : ℝ) ((le_max_right 4 U₁).trans hu_ge)
    rw [Nat.floor_natCast, Nat.cast_pow, Nat.cast_ofNat] at hratio
    have hlog_eq : Real.log ((2 : ℝ) ^ (s + 1)) = ((s + 1 : ℕ) : ℝ) * Real.log 2 :=
      Real.log_pow 2 (s + 1)
    have hdiv_pos : 0 < (2 : ℝ) ^ (s + 1) / Real.log ((2 : ℝ) ^ (s + 1)) := by
      rw [hlog_eq]; positivity
    have hpc_le := (div_le_iff₀ hdiv_pos).mp hratio
    rw [hlog_eq] at hpc_le
    have hC1 : 4 / Real.log 2 ≤ C_P := (le_max_left _ _).trans (le_max_right _ _)
    calc (Nat.primeCounting (2 ^ (s + 1)) : ℝ)
        ≤ 2 * ((2 : ℝ) ^ (s + 1) / (((s + 1 : ℕ) : ℝ) * Real.log 2)) := hpc_le
      _ = (4 / Real.log 2) * ((2 : ℝ) ^ s / ((s + 1 : ℕ) : ℝ)) := by
          rw [pow_succ]; field_simp [hlog2_pos.ne']; ring
      _ ≤ (4 / Real.log 2) * ((2 : ℝ) ^ s / (s : ℝ)) := by
          gcongr; exact_mod_cast Nat.le_succ s
      _ ≤ C_P * ((2 : ℝ) ^ s / (s : ℝ)) :=
          mul_le_mul_of_nonneg_right hC1 (by positivity)
  · push Not at hbig
    have hpc_nat : Nat.primeCounting (2 ^ (s + 1)) ≤ 2 * 2 ^ (s + 1) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      have hcard := Finset.card_le_card (s := Nat.primesLE (2 ^ (s + 1)))
        (t := Finset.range (2 ^ (s + 1) + 1)) fun p hp ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
      rw [Finset.card_range] at hcard
      have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hC2 : 4 * (s : ℝ) ≤ C_P := by
      have hsS : (s : ℝ) ≤ S₀ := by exact_mod_cast hbig.le
      exact (by linarith : 4 * (s : ℝ) ≤ 4 * (S₀ : ℝ)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    calc (Nat.primeCounting (2 ^ (s + 1)) : ℝ)
        ≤ ((2 * 2 ^ (s + 1) : ℕ) : ℝ) := by exact_mod_cast hpc_nat
      _ = (4 * (s : ℝ)) * ((2 : ℝ) ^ s / (s : ℝ)) := by
          push_cast; rw [pow_succ]; field_simp [hs_pos.ne']; ring
      _ ≤ C_P * ((2 : ℝ) ^ s / (s : ℝ)) :=
          mul_le_mul_of_nonneg_right hC2 (by positivity)

/-- Lower bound of the Balasubramanian–Calado–Queffélec homogeneous Dirichlet Sidon estimate for
every integer $m \ge 2$. -/
lemma homogeneous_sidon_lower_ge_two {m : ℕ} (hm : 2 ≤ m) :
    ∃ x₀ c₁ : ℝ, 3 ≤ x₀ ∧ 0 < c₁ ∧
      ∀ x : ℝ, x₀ ≤ x →
        c₁ * (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) /
          (Real.log x) ^ (((m : ℝ) - 1) / 2)) ≤
          dirichletSidonConstant (omegaShell m x) := by
  obtain ⟨Y₀, hY₀3, hY₀⟩ := primeCounting_lower_eventually
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  set e : ℝ := ((m : ℝ) - 1) / 2
  have he_nn : 0 ≤ e :=
    div_nonneg (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1]) zero_le_two
  set c₁ : ℝ := (500 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (-e)
  have hx₀_ge3 : 3 ≤ Y₀ ^ m :=
    (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)).trans
      (pow_le_pow_left₀ (by norm_num) hY₀3 m)
  refine ⟨Y₀ ^ m, c₁, hx₀_ge3, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set y : ℝ := x ^ (1 / (m : ℝ))
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos _
  have hy_ge : Y₀ ≤ y := by
    calc Y₀ = (Y₀ ^ m) ^ (1 / (m : ℝ)) := by
          rw [← Real.rpow_natCast Y₀ m, ← Real.rpow_mul (by linarith),
            mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      _ ≤ x ^ (1 / (m : ℝ)) := Real.rpow_le_rpow (by positivity) hx (by positivity)
  have hy3 : 3 ≤ y := hY₀3.trans hy_ge
  set r : ℕ := Nat.primeCounting ⌊y⌋₊
  have hr1 : 1 ≤ r := nthPrime_le_iff_lt_primeCounting.mp
    (by rw [nthPrime_zero]; exact Nat.le_floor (by norm_num; linarith))
  have hr_lb : (1 / 2 : ℝ) * (y / Real.log y) ≤ (r : ℝ) := hY₀ y hy_ge
  have hrm_lb : (2 : ℝ)⁻¹ * (y / Real.log x) ≤ ((r : ℝ) + (m : ℝ)) / (m : ℝ) := by
    have hdiv_eq : y / Real.log y = (m : ℝ) * (y / Real.log x) := by
      rw [show Real.log y = (1 / (m : ℝ)) * Real.log x from Real.log_rpow hx_pos _]
      field_simp [hm_pos.ne', hlogx_pos.ne']
    rw [hdiv_eq] at hr_lb
    have hmul_le : (2 : ℝ)⁻¹ * (y / Real.log x) * (m : ℝ) ≤ (r : ℝ) + (m : ℝ) :=
      calc (2 : ℝ)⁻¹ * (y / Real.log x) * (m : ℝ)
          = (1 / 2 : ℝ) * ((m : ℝ) * (y / Real.log x)) := by ring
        _ ≤ (r : ℝ) := hr_lb
        _ ≤ (r : ℝ) + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg m)
    exact (le_div_iff₀ hm_pos).mpr hmul_le
  set J₀ : Finset ℕ := (torusAnalyticL1Sphere m r).image prodNthPrimePow
  have hJ₀_sub : J₀ ⊆ omegaShell m x := by
    intro n hn
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨_, hsum⟩ := mem_torusAnalyticL1Sphere_iff_natAbs.mp hα
    rw [mem_omegaShell]
    refine ⟨prodNthPrimePow_pos α, ?_, by rw [cardFactors_prodNthPrimePow, hsum]⟩
    calc (prodNthPrimePow α : ℝ)
        = ∏ j : Fin r, (nthPrime j.val : ℝ) ^ (α j).natAbs := by simp [prodNthPrimePow]
      _ ≤ ∏ j : Fin r, y ^ (α j).natAbs :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by
            have hj_y : (nthPrime j.val : ℝ) ≤ y :=
              (Nat.cast_le.mpr (nthPrime_le_iff_lt_primeCounting.mpr j.isLt)).trans
                (Nat.floor_le hy_pos.le)
            exact pow_le_pow_left₀ (by positivity) hj_y _
      _ = y ^ (∑ j : Fin r, (α j).natAbs) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = x := by
          rw [hsum]; dsimp [y]
          rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hx_pos.le,
            one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  have hJ₀_supp : ∀ n ∈ J₀, ∀ k ≥ r, primeExpFinsupp n k = 0 := by
    intro n hn k hk
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hn
    simp [primeExpFinsupp_prodNthPrimePow (mem_torusAnalyticL1Sphere_iff_natAbs.mp hα).1 k,
      show ¬ k < r by omega]
  have hJ₀_img : J₀.image (truncExpVec r) = torusAnalyticL1Sphere m r := by
    ext α; simp only [J₀, Finset.mem_image]
    refine ⟨?_, fun hα ↦ ⟨prodNthPrimePow α, ⟨α, hα, rfl⟩,
      truncExpVec_prodNthPrimePow (mem_torusAnalyticL1Sphere_iff_natAbs.mp hα).1⟩⟩
    rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    rwa [truncExpVec_prodNthPrimePow (mem_torusAnalyticL1Sphere_iff_natAbs.mp hβ).1]
  have hsid_mono := dirichletSidonConstant_mono hJ₀_sub
  rw [dirichletSidonConstant_eq_torus_sidonConstant hJ₀_supp, hJ₀_img] at hsid_mono
  have hks := (PontryaginDual.le_sidonConstant_torusAnalyticL1Sphere hm1 hr1).trans hsid_mono
  have hrpow := Real.rpow_le_rpow (by positivity) hrm_lb he_nn
  have hscale : ((2 : ℝ)⁻¹ * (y / Real.log x)) ^ e =
      (2 : ℝ) ^ (-e) * (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (Real.log x) ^ e) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, Real.div_rpow hy_pos.le hlogx_pos.le]
    congr 2; dsimp [y, e]; rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
  calc c₁ * (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (Real.log x) ^ e)
      = (500 : ℝ) ^ (-(m : ℤ)) * (((2 : ℝ)⁻¹ * (y / Real.log x)) ^ e) := by
        rw [hscale]; dsimp [c₁]; ring
    _ ≤ (500 : ℝ) ^ (-(m : ℤ)) * ((((r : ℝ) + (m : ℝ)) / (m : ℝ)) ^ e) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ ≤ dirichletSidonConstant (omegaShell m x) := hks

end SteinhausMultiplicative

end

end
