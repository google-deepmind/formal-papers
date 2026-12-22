module

public import PaperLib.NumberTheory.Pretentious.Basic
public import PaperLib.NumberTheory.Pretentious.ZetaBound

import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.PrimeValues

/-!
# Pretentious Repulsion and Klurman's Convergence Theorem

Unconditional analytic convergence theory for Granville–Soundararajan pretentious distances
against twisted Dirichlet characters $\chi(n) n^{it}$:

1. **Euler-product lower bounds & small-parameter upper bound**:
   `Pretentious.log_log_sub_log_norm_LFunction_le_distanceSq` and
   `Pretentious.log_log_sub_log_norm_riemannZeta_le_distanceSq` bound
   $\log\log x - \log \|L(\psi^{-1}, 1 + 1/\log x + it)\| - C_1$ by
   $\mathbb{D}^2(1, \psi n^{it}; x)$, while `Pretentious.exists_distanceSq_one_archTwist_le`
   gives $\mathbb{D}^2(1, n^{i\tau}; x) \le C_2 (\tau \log x)^2$.
2. **Archimedean and Dirichlet repulsion**:
   `Pretentious.exists_abs_le_div_log_of_distance_one_archTwist_le`,
   `Pretentious.exists_eq_one_and_abs_le_div_log_of_distance_dirichletTwist_le`, and
   `Pretentious.exists_eq_and_abs_sub_le_div_log_of_distance_dirichletTwist_le` force character
   equality and $|t_2 - t_1| \le C / \log x$ from bounded pretentious distance.
3. **Klurman's pretentious convergence theorem and sharpness**:
   `Pretentious.exists_primitive_isPretentious_of_bounded_distance_rpow`,
   `Pretentious.exists_primitive_isPretentious_of_bounded_distance`, and the sharpness
   counterexample `Pretentious.exists_bounded_seq_distance_zero_not_isPretentious` showing the
   divergence hypothesis $x_n \to \infty$ cannot be dropped.

## Main declarations

* `Pretentious.log_log_sub_log_norm_LFunction_le_distanceSq`
* `Pretentious.log_log_sub_log_norm_riemannZeta_le_distanceSq`
* `Pretentious.exists_distanceSq_one_archTwist_le`
* `Pretentious.exists_abs_le_div_log_of_distance_one_archTwist_le`
* `Pretentious.exists_eq_one_and_abs_le_div_log_of_distance_dirichletTwist_le`
* `Pretentious.exists_eq_and_abs_sub_le_div_log_of_distance_dirichletTwist_le`
* `Pretentious.exists_primitive_isPretentious_of_bounded_distance_rpow`
* `Pretentious.exists_primitive_isPretentious_of_bounded_distance`
* `Pretentious.exists_bounded_seq_distance_zero_not_isPretentious`

## References

* Pierre-Alexandre Bazin, Ihor Pylaiev, Fred Tyrrell, *Bounded Exponential Sums with
  Multiplicative Coefficients*, arXiv:2506.12845 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Finset
open scoped BigOperators Topology

namespace Pretentious

/-! ### Section 1: Euler-product lower bounds and small-parameter upper bound -/

section EulerProductAndUpperBound

private lemma primesInRange_zero_eq_primesLE {x : ℝ} (hx : 0 ≤ x) :
    primesInRange 0 x = Nat.primesLE ⌊x⌋₊ := by
  ext p; rw [mem_primesInRange, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨(Nat.le_floor_iff hx).mpr hpx, hp⟩,
    fun ⟨hpx, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff hx).mp hpx⟩⟩

private lemma primesInRange_zero_eq_filter_Icc {x : ℝ} (hx : 0 ≤ x) :
    primesInRange 0 x = (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
  rw [primesInRange_zero_eq_primesLE hx, Nat.primesLE_eq_filter_Icc_one]

private lemma conj_dirichletCharacter_eq_inv {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (a : ZMod Q) :
    starRingEnd ℂ (ψ a) = ψ⁻¹ a := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases ha : IsUnit a
  · have hnorm : ‖ψ a‖ = 1 := by simpa only [IsUnit.unit_spec] using ψ.unit_norm_eq_one ha.unit
    exact eq_inv_of_mul_eq_one_right <| by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  · rw [MulChar.map_nonunit ψ ha, map_zero, inv_zero]

private lemma star_cpow_I_mul_ofReal {p : ℕ} (hp : p ≠ 0) (t : ℝ) :
    starRingEnd ℂ ((p : ℂ) ^ (Complex.I * (t : ℂ))) = (p : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
  have h := star_archTwist t p
  rwa [archTwist_apply_of_ne_zero t hp, archTwist_apply_of_ne_zero (-t) hp, Complex.ofReal_neg,
    mul_neg] at h

private lemma archTwist_natMul (k : ℕ) (τ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    archTwist ((k : ℝ) * τ) n = archTwist τ n ^ k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero, archTwist_apply_of_ne_zero 0 hn,
      Complex.ofReal_zero, mul_zero, Complex.cpow_zero]
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) * τ = (k : ℝ) * τ + τ by push_cast; ring, archTwist_add, ih,
      pow_succ]

private lemma le_log_log_of_exp_exp_le {A x : ℝ} (h : Real.exp (Real.exp A) ≤ x) :
    A ≤ Real.log (Real.log x) := by
  have h1 : Real.exp A ≤ Real.log x :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h)
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)

private lemma one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  nlinarith

private lemma distanceSq_le_add_primeFactors_of_dvd {f₁ g₁ f₂ g₂ : ℕ → ℂ} {Q : ℕ} [NeZero Q]
    {x : ℝ} (hf₂ : ∀ p ∈ primesInRange 0 x, ‖f₂ p‖ ≤ 1)
    (hg₂ : ∀ p ∈ primesInRange 0 x, ‖g₂ p‖ ≤ 1)
    (hdvd : ∀ p ∈ primesInRange 0 x, p ∣ Q → f₁ p * starRingEnd ℂ (g₁ p) = 0)
    (hcop : ∀ p ∈ primesInRange 0 x, ¬ p ∣ Q →
      f₁ p * starRingEnd ℂ (g₁ p) = f₂ p * starRingEnd ℂ (g₂ p)) :
    distanceSq f₁ g₁ x ≤ distanceSq f₂ g₂ x + ∑ p ∈ Q.primeFactors, (1 : ℝ) / p := by
  suffices hsub : distanceSq f₁ g₁ x - distanceSq f₂ g₂ x ≤ ∑ p ∈ Q.primeFactors, (1 : ℝ) / p by
    linarith
  rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def, ← Finset.sum_sub_distrib]
  refine le_trans ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (s := (primesInRange 0 x).filter (· ∣ Q))
      (fun p hp ↦ Nat.mem_primeFactors.mpr
        ⟨(mem_primesInRange.mp (Finset.mem_filter.mp hp).1).1,
          (Finset.mem_filter.mp hp).2, NeZero.ne Q⟩)
      (fun _ _ _ ↦ by positivity))
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  split_ifs with hpQ
  · rw [hdvd p hp hpQ, Complex.zero_re, sub_zero]
    have hre : (f₂ p * starRingEnd ℂ (g₂ p)).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      simpa only [mul_one] using mul_le_mul (hf₂ p hp) (hg₂ p hp) (norm_nonneg _) zero_le_one
    linarith [div_nonneg (show 0 ≤ 1 - (f₂ p * starRingEnd ℂ (g₂ p)).re by linarith)
      (Nat.cast_nonneg p)]
  · rw [hcop p hp hpQ, sub_self]

/-- Uniform Euler-product lower bound for `Pretentious.distanceSq` against a twisted Dirichlet
character: there exists an absolute constant `C₁ ≥ 0` such that for every modulus `Q ≥ 1`,
every `ψ : DirichletCharacter ℂ Q`, every `t : ℝ`, and every `x ≥ 3`,
$\log\log x - \log \|L(\psi^{-1}, 1 + 1/\log x + it)\| - C_1 \le \mathbb{D}^2(1, \psi n^{it}; x)$.
-/
theorem log_log_sub_log_norm_LFunction_le_distanceSq :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (t : ℝ) {x : ℝ},
      3 ≤ x →
      Real.log (Real.log x) - Real.log ‖ψ⁻¹.LFunction (1 + 1 / Real.log x + Complex.I * t)‖ - C₁ ≤
        distanceSq (fun _ ↦ 1) (dirichletTwist ψ t) x := by
  obtain ⟨C₀, hC₀, hL⟩ := exists_abs_sum_primes_re_sub_log_norm_LFunction_le
  refine ⟨C₀ + 23, by linarith, fun {Q} _ ψ t {x} hx ↦ ?_⟩
  have hmertens := (abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le (by linarith : 2 ≤ x))).1
  have hbridge := (abs_le.mp (hL ψ⁻¹ t hx)).2
  have hdist : distanceSq (fun _ ↦ 1) (dirichletTwist ψ t) x =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) -
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (ψ⁻¹ (p : ZMod Q) * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ) := by
    rw [distanceSq_def, distanceSqOn_def, primesInRange_zero_eq_filter_Icc (by linarith),
      Nat.primesLE_eq_filter_Icc_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [one_mul, dirichletTwist_apply_of_ne_zero ψ t hprime.ne_zero, map_mul,
      conj_dirichletCharacter_eq_inv, star_cpow_I_mul_ofReal hprime.ne_zero t, sub_div]
  linarith

/-- Uniform Euler-product lower bound for `Pretentious.distanceSq` against an Archimedean twist
$n^{it}$ via `riemannZeta`. -/
theorem log_log_sub_log_norm_riemannZeta_le_distanceSq :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (t : ℝ) {x : ℝ}, 3 ≤ x →
      Real.log (Real.log x) - Real.log ‖riemannZeta (1 + 1 / Real.log x + Complex.I * t)‖ - C₁ ≤
        distanceSq (fun _ ↦ 1) (archTwist t) x := by
  obtain ⟨C₁, hC₁, hL⟩ := log_log_sub_log_norm_LFunction_le_distanceSq
  refine ⟨C₁, hC₁, fun t {x} hx ↦ ?_⟩
  have h1 := hL (1 : DirichletCharacter ℂ 1) t hx
  rw [inv_one, DirichletCharacter.LFunction_modOne_eq] at h1
  refine h1.trans_eq ?_
  rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hne : p ≠ 0 := (mem_primesInRange.mp hp).1.ne_zero
  rw [dirichletTwist_apply_of_ne_zero _ t hne, archTwist_apply_of_ne_zero t hne,
    show (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 by
      rw [Subsingleton.elim (p : ZMod 1) 1, map_one], one_mul, one_mul, one_mul]

/-- Small-parameter quadratic upper bound on `Pretentious.distanceSq` against
`Pretentious.archTwist`: there exists an absolute constant `C₂ ≥ 0` such that
$\mathbb{D}^2(1, n^{i\tau}; x) \le C_2 (\tau \log x)^2$ for all $\tau \in \mathbb{R}$ and $x \ge 2$.
-/
theorem exists_distanceSq_one_archTwist_le :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (τ : ℝ) {x : ℝ}, 2 ≤ x →
      distanceSq (fun _ ↦ 1) (archTwist τ) x ≤ C₂ * (τ * Real.log x) ^ 2 := by
  obtain ⟨C, hC, hM⟩ := exists_sum_primes_log_div_le
  refine ⟨C / 2, by positivity, fun τ {x} hx ↦ ?_⟩
  have h0 : 0 ≤ x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [distanceSq_def, distanceSqOn_def, primesInRange_zero_eq_filter_Icc h0]
  have hterm : ∀ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      (1 - (1 * starRingEnd ℂ (archTwist τ p)).re) / (p : ℝ) ≤
        (τ ^ 2 / 2 * Real.log x) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp ↦ by
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hprime.one_le)
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log x := Real.log_le_log hp_pos
      ((Nat.le_floor_iff h0).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
    have hre : (1 * starRingEnd ℂ (archTwist τ p)).re = Real.cos (τ * Real.log (p : ℝ)) := by
      rw [one_mul, archTwist_apply_of_ne_zero τ hprime.ne_zero,
        star_cpow_I_mul_ofReal hprime.ne_zero τ,
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hprime.ne_zero),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le,
        show (Real.log (p : ℝ) : ℂ) * -(Complex.I * (τ : ℂ)) =
          ((-(τ * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [hre]
    calc (1 - Real.cos (τ * Real.log (p : ℝ))) / (p : ℝ)
        ≤ ((τ * Real.log (p : ℝ)) ^ 2 / 2) / (p : ℝ) :=
          div_le_div_of_nonneg_right (one_sub_cos_le_sq_div_two _) hp_pos.le
      _ = (τ ^ 2 / 2 * Real.log (p : ℝ)) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      _ ≤ (τ ^ 2 / 2 * Real.log x) * (Real.log (p : ℝ) / (p : ℝ)) := by gcongr
  calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (1 - (1 * starRingEnd ℂ (archTwist τ p)).re) / (p : ℝ)
      ≤ (τ ^ 2 / 2 * Real.log x) *
          ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ (τ ^ 2 / 2 * Real.log x) * (C * Real.log x) := by gcongr; exact hM hx
    _ = C / 2 * (τ * Real.log x) ^ 2 := by ring

end EulerProductAndUpperBound

/-! ### Section 2: Archimedean and Dirichlet repulsion theorems -/

section Repulsion

/-- **Archimedean repulsion theorem**: if `distance (fun _ ↦ 1) (archTwist t) x ≤ R` and
$|t| \le B x^a$ for sufficiently large $x \ge X_0(R, B, a)$, then $|t| \le C / \log x$. -/
theorem exists_abs_le_div_log_of_distance_one_archTwist_le
    {R B a : ℝ} (hB : 1 ≤ B) (ha : 0 ≤ a) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {x t : ℝ}, X₀ ≤ x → |t| ≤ B * x ^ a →
        distance (fun _ ↦ 1) (archTwist t) x ≤ R → |t| ≤ C / Real.log x := by
  obtain ⟨T₀, hT₀, Cv, hCv, hvino⟩ := exists_norm_riemannZeta_le_log_rpow_four_fifths
  obtain ⟨K, hK, hpole⟩ := exists_norm_riemannZeta_le_div_abs_im (by linarith : 0 < T₀)
  obtain ⟨C₁, hC₁, hlower⟩ := log_log_sub_log_norm_riemannZeta_le_distanceSq
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  let M_v : ℝ := Real.exp (C₁ + R ^ 2) * Cv * (Real.log B + a + 1) ^ (4 / 5 : ℝ)
  have hMv_nn : 0 ≤ M_v := by positivity
  let X₀ : ℝ := max 3 (Real.exp ((M_v + 1) ^ (5 : ℕ)))
  refine ⟨X₀, le_max_left _ _, K * Real.exp (C₁ + R ^ 2), by positivity,
    fun {x t} hx ht_bd hdist ↦ ?_⟩
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hlogx_gt1 : 1 < Real.log x :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_three.trans_le hx3)
  have hlogx_pos : 0 < Real.log x := by linarith
  set s : ℂ := 1 + 1 / (Real.log x : ℂ) + Complex.I * (t : ℂ)
  have hs_re : s.re = 1 + 1 / Real.log x := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_re_gt1 : 1 < s.re := by rw [hs_re]; linarith [show 0 < 1 / Real.log x by positivity]
  have hs_re_le2 : s.re ≤ 2 := by
    rw [hs_re]; linarith [(div_le_one hlogx_pos).mpr hlogx_gt1.le]
  have hdsq_le : distanceSq (fun _ ↦ 1) (archTwist t) x ≤ R ^ 2 := by
    rw [distanceSq_def, ← sq_distanceOn (fun _ _ ↦ by simp) (fun p _ ↦ norm_archTwist_le_one t p)]
    exact pow_le_pow_left₀ (distance_nonneg _ _ _) hdist 2
  have hzeta_pos : 0 < ‖riemannZeta s‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re hs_re_gt1.le)
  have hzeta_ge : Real.exp (-(C₁ + R ^ 2)) * Real.log x ≤ ‖riemannZeta s‖ := by
    have hlow : Real.log (Real.log x) - (C₁ + R ^ 2) ≤ Real.log ‖riemannZeta s‖ := by
      have h1 := hlower t hx3
      rw [show (1 + 1 / (Real.log x : ℂ) + Complex.I * (t : ℂ)) = s by rfl] at h1
      linarith
    have h2 := Real.exp_le_exp.mpr hlow
    rwa [Real.exp_sub, Real.exp_log hlogx_pos, Real.exp_log hzeta_pos, div_eq_mul_inv,
      ← Real.exp_neg, mul_comm] at h2
  have hcancel : Real.exp (C₁ + R ^ 2) * Real.exp (-(C₁ + R ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  by_cases ht_small : |t| ≤ T₀
  · by_cases ht0 : t = 0
    · rw [ht0, abs_zero]; positivity
    · have hp : ‖riemannZeta s‖ ≤ K / |t| := by
        simpa only [hs_im] using hpole s hs_re_gt1 hs_re_le2
          (by simpa only [hs_im] using abs_pos.mpr ht0) (by simpa only [hs_im])
      have hmul := (le_div_iff₀ (abs_pos.mpr ht0)).mp (hzeta_ge.trans hp)
      rw [le_div_iff₀ hlogx_pos]
      have hprod := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (C₁ + R ^ 2)).le
      linarith [show Real.exp (C₁ + R ^ 2) * (Real.exp (-(C₁ + R ^ 2)) * Real.log x * |t|) =
        |t| * Real.log x by rw [← mul_assoc, ← mul_assoc, hcancel, one_mul, mul_comm]]
  · push Not at ht_small
    have hv : ‖riemannZeta s‖ ≤ Cv * (Real.log |t|) ^ (4 / 5 : ℝ) := by
      simpa only [hs_im] using hvino s (by simpa only [hs_im] using ht_small.le)
        hs_re_gt1.le hs_re_le2
    have hlogt_le : Real.log |t| ≤ (Real.log B + a + 1) * Real.log x := by
      calc Real.log |t| ≤ Real.log (B * x ^ a) := Real.log_le_log (by linarith) ht_bd
        _ = Real.log B + a * Real.log x := by
            rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow (by linarith)]
        _ ≤ (Real.log B + a + 1) * Real.log x := by nlinarith
    have hv2 : ‖riemannZeta s‖ ≤
        Cv * (Real.log B + a + 1) ^ (4 / 5 : ℝ) * (Real.log x) ^ (4 / 5 : ℝ) := by
      have hlogt_nn : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
      calc ‖riemannZeta s‖ ≤ Cv * ((Real.log B + a + 1) * Real.log x) ^ (4 / 5 : ℝ) :=
            hv.trans (by gcongr)
        _ = Cv * (Real.log B + a + 1) ^ (4 / 5 : ℝ) * (Real.log x) ^ (4 / 5 : ℝ) := by
            rw [Real.mul_rpow (by linarith) hlogx_pos.le]; ring
    have h1 : Real.exp (-(C₁ + R ^ 2)) * (Real.log x) ^ (1 / 5 : ℝ) *
        (Real.log x) ^ (4 / 5 : ℝ) ≤
        Cv * (Real.log B + a + 1) ^ (4 / 5 : ℝ) * (Real.log x) ^ (4 / 5 : ℝ) := by
      have hlog_eq : Real.log x = (Real.log x) ^ (1 / 5 : ℝ) * (Real.log x) ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_add hlogx_pos]; norm_num
      rw [mul_assoc, ← hlog_eq]; exact hzeta_ge.trans hv2
    have hbound1 : (Real.log x) ^ (1 / 5 : ℝ) ≤ M_v := by
      have h3 := mul_le_mul_of_nonneg_left
        (le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hlogx_pos _))
        (Real.exp_pos (C₁ + R ^ 2)).le
      rw [show Real.exp (C₁ + R ^ 2) * (Real.exp (-(C₁ + R ^ 2)) * (Real.log x) ^ (1 / 5 : ℝ)) =
        (Real.log x) ^ (1 / 5 : ℝ) by rw [← mul_assoc, hcancel, one_mul]] at h3
      exact h3.trans_eq (by dsimp only [M_v]; ring)
    have hlogx_ge : (M_v + 1) ^ (5 : ℕ) ≤ Real.log x :=
      (Real.log_exp _).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx))
    have hbound2 : M_v + 1 ≤ (Real.log x) ^ (1 / 5 : ℝ) := by
      calc M_v + 1 = ((M_v + 1) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ (Real.log x) ^ (1 / 5 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hlogx_ge (by norm_num)
    linarith

private lemma dirichletCharacter_pow_totient_eq_one {Q : ℕ}
    (ψ : DirichletCharacter ℂ Q) {p : ℕ} (hcop : p.Coprime Q) :
    ψ (p : ZMod Q) ^ Q.totient = 1 := by
  have hu : IsUnit (p : ZMod Q) := (ZMod.isUnit_iff_coprime p Q).mpr hcop
  have hpow : (p : ZMod Q) ^ Q.totient = 1 := by
    have h1 : (hu.unit : ZMod Q) ^ Q.totient = 1 := by
      rw [← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
    simpa only [IsUnit.unit_spec] using h1
  rw [← map_pow, hpow, map_one]

private lemma distanceSq_one_archTwist_totient_le {Q : ℕ} [NeZero Q]
    (ψ : DirichletCharacter ℂ Q) (τ x : ℝ) :
    distanceSq (fun _ ↦ 1) (archTwist ((Q.totient : ℝ) * τ)) x ≤
      2 * distanceSq (fun _ ↦ 1) (fun n ↦ dirichletTwist ψ τ n ^ Q.totient) x := by
  have hphi_pos : 0 < Q.totient := Nat.totient_pos.mpr (NeZero.pos Q)
  rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hprime : p.Prime := (mem_primesInRange.mp hp).1
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
  have hre_abs : |(1 * starRingEnd ℂ (archTwist ((Q.totient : ℝ) * τ) p)).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [one_mul, Complex.norm_conj]; exact norm_archTwist_le_one _ p
  by_cases hpQ : p ∣ Q
  · have hnonunit : ¬ IsUnit (p : ZMod Q) := by
      rw [ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]; exact not_not.mpr hpQ
    rw [dirichletTwist_apply_of_ne_zero ψ τ hprime.ne_zero, MulChar.map_nonunit ψ hnonunit,
      zero_mul, zero_pow hphi_pos.ne', map_zero, mul_zero, Complex.zero_re, sub_zero, mul_one]
    linarith [(abs_le.mp hre_abs).1]
  · have heq : dirichletTwist ψ τ p ^ Q.totient = archTwist ((Q.totient : ℝ) * τ) p := by
      rw [dirichletTwist_apply_of_ne_zero ψ τ hprime.ne_zero, mul_pow,
        dirichletCharacter_pow_totient_eq_one ψ (hprime.coprime_iff_not_dvd.mpr hpQ), one_mul,
        ← archTwist_apply_of_ne_zero τ hprime.ne_zero,
        ← archTwist_natMul Q.totient τ hprime.ne_zero]
    rw [heq]; linarith [(abs_le.mp hre_abs).2]

/-- **Dirichlet character repulsion theorem**: at a fixed modulus `Q ≥ 1`, if
`distance (fun _ ↦ 1) (dirichletTwist ψ τ) x ≤ R` and $|\tau| \le B x^a$ for sufficiently large
$x \ge X_0(Q, R, B, a)$, then $\psi = 1$ and $|\tau| \le C / \log x$. -/
theorem exists_eq_one_and_abs_le_div_log_of_distance_dirichletTwist_le
    {Q : ℕ} [NeZero Q] {R B a : ℝ} (hB : 1 ≤ B) (ha : 0 ≤ a) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {x : ℝ} (ψ : DirichletCharacter ℂ Q) (τ : ℝ), X₀ ≤ x → |τ| ≤ B * x ^ a →
        distance (fun _ ↦ 1) (dirichletTwist ψ τ) x ≤ R →
        ψ = 1 ∧ |τ| ≤ C / Real.log x := by
  have hphi_ge1 : (1 : ℝ) ≤ (Q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos Q)
  obtain ⟨X₁, hX₁, C_arch, hC_arch, harch⟩ :=
    exists_abs_le_div_log_of_distance_one_archTwist_le
      (R := Real.sqrt 2 * (Q.totient : ℝ) * R) (B := (Q.totient : ℝ) * B) (a := a)
      (by nlinarith) ha
  obtain ⟨C₁, hC₁, hL⟩ := log_log_sub_log_norm_LFunction_le_distanceSq
  obtain ⟨C₂, hC₂, hupper⟩ := exists_distanceSq_one_archTwist_le
  let R' : ℝ := R + Real.sqrt (C₂ * C_arch ^ 2)
  let M_L : ℝ := Real.log (Q : ℝ) + C₁ + R' ^ 2 + 1
  let X₀ : ℝ := max X₁ (Real.exp (Real.exp M_L))
  refine ⟨X₀, hX₁.trans (le_max_left _ _), C_arch, hC_arch, fun {x} ψ τ hx hτ hdist ↦ ?_⟩
  have hR : 0 ≤ R := (distance_nonneg _ _ _).trans hdist
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := hX₁.trans hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have harch_dist : distance (fun _ ↦ 1) (archTwist ((Q.totient : ℝ) * τ)) x ≤
      Real.sqrt 2 * (Q.totient : ℝ) * R := by
    have h1 : distance (fun _ ↦ 1) (archTwist ((Q.totient : ℝ) * τ)) x ≤
        Real.sqrt 2 * distance (fun _ ↦ 1) (fun n ↦ dirichletTwist ψ τ n ^ Q.totient) x := by
      rw [distance_def, distance_def, distanceOn_def, distanceOn_def, ← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (distanceSq_one_archTwist_totient_le ψ τ x)
    have h2 := distance_one_pow_le (g := dirichletTwist ψ τ) (x := x)
      (fun p _ ↦ norm_dirichletTwist_le_one ψ τ p) Q.totient
    calc distance (fun _ ↦ 1) (archTwist ((Q.totient : ℝ) * τ)) x
        ≤ Real.sqrt 2 * ((Q.totient : ℝ) * distance (fun _ ↦ 1) (dirichletTwist ψ τ) x) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
      _ ≤ Real.sqrt 2 * ((Q.totient : ℝ) * R) := by gcongr
      _ = Real.sqrt 2 * (Q.totient : ℝ) * R := by ring
  have hτ_le_phi : |(Q.totient : ℝ) * τ| ≤ C_arch / Real.log x :=
    harch hx1 (by rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith) harch_dist
  have hτ_le : |τ| ≤ C_arch / Real.log x := by
    rw [abs_mul, abs_of_nonneg (by positivity)] at hτ_le_phi; nlinarith [abs_nonneg τ]
  refine ⟨?_, hτ_le⟩
  by_contra hψ_ne
  have hψinv_ne : ψ⁻¹ ≠ 1 := fun h ↦ hψ_ne (inv_eq_one.mp h)
  have hdist0 : distance (fun _ ↦ 1) (dirichletTwist ψ 0) x ≤ R' := by
    have heq : distance (fun _ ↦ 1) (dirichletTwist ψ 0) x =
        distance (fun _ ↦ 1) (fun n ↦ dirichletTwist ψ τ n * archTwist (-τ) n) x := by
      rw [distance_def, distance_def, distanceOn_def, distanceOn_def, distanceSqOn_def,
        distanceSqOn_def]
      congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p ≠ 0 := (mem_primesInRange.mp hp).1.ne_zero
      rw [show dirichletTwist ψ 0 p = dirichletTwist ψ τ p * archTwist (-τ) p by
        rw [dirichletTwist_apply_of_ne_zero ψ 0 hne, dirichletTwist_apply_of_ne_zero ψ τ hne,
          ← archTwist_apply_of_ne_zero τ hne, mul_assoc, ← archTwist_add, add_neg_cancel,
          archTwist_apply_of_ne_zero 0 hne]]
    have hmul : distance (fun _ ↦ 1) (fun n ↦ dirichletTwist ψ τ n * archTwist (-τ) n) x ≤
        distance (fun _ ↦ 1) (dirichletTwist ψ τ) x +
          distance (fun _ ↦ 1) (archTwist (-τ)) x :=
      distanceOn_one_mul_le (fun p _ ↦ norm_dirichletTwist_le_one ψ τ p)
        (fun p _ ↦ norm_archTwist_le_one (-τ) p)
    have harch_sq : distanceSq (fun _ ↦ 1) (archTwist (-τ)) x ≤ C₂ * C_arch ^ 2 := by
      have hsq : ((-τ) * Real.log x) ^ 2 ≤ C_arch ^ 2 := by
        rw [show ((-τ) * Real.log x) ^ 2 = (|τ| * Real.log x) ^ 2 by
          rw [mul_pow, mul_pow, neg_sq, sq_abs]]
        exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hlogx_pos).mp hτ_le) 2
      exact (hupper (-τ) (by linarith : 2 ≤ x)).trans (mul_le_mul_of_nonneg_left hsq hC₂)
    have harch_d : distance (fun _ ↦ 1) (archTwist (-τ)) x ≤ Real.sqrt (C₂ * C_arch ^ 2) :=
      Real.sqrt_le_sqrt harch_sq
    rw [heq]; linarith
  have hdsq0 : distanceSq (fun _ ↦ 1) (dirichletTwist ψ 0) x ≤ R' ^ 2 := by
    rw [distanceSq_def, ← sq_distanceOn (fun _ _ ↦ by simp)
      (fun p _ ↦ norm_dirichletTwist_le_one ψ 0 p)]
    exact pow_le_pow_left₀ (distance_nonneg _ _ _) hdist0 2
  set s : ℂ := 1 + 1 / (Real.log x : ℂ) + Complex.I * ((0 : ℝ) : ℂ)
  have hs_eq : s = ((1 + 1 / Real.log x : ℝ) : ℂ) := by simp [s]
  have hs_re : s.re = 1 + 1 / Real.log x := by simp [s]
  have hs_re_gt1 : 1 < s.re := by rw [hs_re]; linarith [show 0 < 1 / Real.log x by positivity]
  have hL_pos : 0 < ‖ψ⁻¹.LFunction s‖ :=
    norm_pos_iff.mpr (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (.inl hψinv_ne)
      hs_re_gt1.le)
  have hL_le : ‖ψ⁻¹.LFunction s‖ ≤ (Q : ℝ) := by
    have hb := DirichletCharacter.norm_LFunction_le_level_mul_norm_div_re ψ⁻¹ hψinv_ne
      (by linarith : 0 < s.re)
    have hnorm_s : ‖s‖ = s.re := by
      rw [hs_re, hs_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rwa [hnorm_s, mul_div_cancel_right₀ _ (by linarith : s.re ≠ 0)] at hb
  have hll_ge : M_L ≤ Real.log (Real.log x) :=
    le_log_log_of_exp_exp_le ((le_max_right _ _).trans hx)
  dsimp only [M_L] at hll_ge
  linarith [Real.log_le_log hL_pos hL_le, hL ψ 0 hx3]

private lemma distanceSq_one_mul_changeLevel_le {q₁ q₂ Q : ℕ} [NeZero Q]
    (h1 : q₁ ∣ Q) (h2 : q₂ ∣ Q) (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (t₁ t₂ x : ℝ) :
    distanceSq (fun _ ↦ 1)
        (dirichletTwist ((DirichletCharacter.changeLevel h1 χ₁)⁻¹ *
          DirichletCharacter.changeLevel h2 χ₂) (t₂ - t₁)) x ≤
      distanceSq (dirichletTwist χ₁ t₁) (dirichletTwist χ₂ t₂) x +
        ∑ p ∈ Q.primeFactors, (1 : ℝ) / p := by
  let ψ : DirichletCharacter ℂ Q :=
    (DirichletCharacter.changeLevel h1 χ₁)⁻¹ * DirichletCharacter.changeLevel h2 χ₂
  refine distanceSq_le_add_primeFactors_of_dvd (Q := Q)
    (fun p _ ↦ norm_dirichletTwist_le_one χ₁ t₁ p)
    (fun p _ ↦ norm_dirichletTwist_le_one χ₂ t₂ p) (fun p hp hpQ ↦ ?_) (fun p hp hpQ ↦ ?_)
  · have hprime : p.Prime := (mem_primesInRange.mp hp).1
    have hnonunit : ¬ IsUnit (p : ZMod Q) := by
      rw [ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]; exact not_not.mpr hpQ
    rw [one_mul, dirichletTwist_apply_of_ne_zero ψ _ hprime.ne_zero,
      MulChar.map_nonunit ψ hnonunit, zero_mul, map_zero]
  · have hprime : p.Prime := (mem_primesInRange.mp hp).1
    have hcopZ : IsCoprime (p : ℤ) (Q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hprime.coprime_iff_not_dvd.mpr hpQ)
    have hc1 : (DirichletCharacter.changeLevel h1 χ₁) (p : ZMod Q) = χ₁ (p : ZMod q₁) := by
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ h1 hcopZ
    have hc2 : (DirichletCharacter.changeLevel h2 χ₂) (p : ZMod Q) = χ₂ (p : ZMod q₂) := by
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ h2 hcopZ
    rw [one_mul, dirichletTwist_apply_of_ne_zero ψ _ hprime.ne_zero,
      dirichletTwist_apply_of_ne_zero χ₁ _ hprime.ne_zero,
      dirichletTwist_apply_of_ne_zero χ₂ _ hprime.ne_zero, map_mul, map_mul,
      show ψ (p : ZMod Q) = (DirichletCharacter.changeLevel h1 χ₁)⁻¹ (p : ZMod Q) *
        (DirichletCharacter.changeLevel h2 χ₂) (p : ZMod Q) from rfl,
      map_mul, conj_dirichletCharacter_eq_inv, inv_inv, hc1, hc2,
      ← archTwist_apply_of_ne_zero (t₂ - t₁) hprime.ne_zero, star_archTwist,
      ← archTwist_apply_of_ne_zero t₁ hprime.ne_zero,
      ← archTwist_apply_of_ne_zero t₂ hprime.ne_zero, star_archTwist,
      show -(t₂ - t₁) = t₁ + (-t₂) by ring, archTwist_add]
    ring

/-- **Two-character primitive repulsion theorem**: if two primitive Dirichlet characters $\chi_1$
(mod $q_1$) and $\chi_2$ (mod $q_2$) with $q_1, q_2 \le M$ satisfy
$\mathbb{D}(\chi_1(n)n^{it_1}, \chi_2(n)n^{it_2}; x) \le R$ and $|t_2 - t_1| \le B x^a$ at a
sufficiently large scale $x \ge X_0(M, R, B, a)$, then $q_1 = q_2$, $\chi_1 \asymp \chi_2$
(`HEq χ₁ χ₂`), and $|t_2 - t_1| \le C / \log x$. -/
theorem exists_eq_and_abs_sub_le_div_log_of_distance_dirichletTwist_le
    {M R B a : ℝ} (hB : 1 ≤ B) (ha : 0 ≤ a) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {x : ℝ} {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
        {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂} {t₁ t₂ : ℝ},
        X₀ ≤ x → (q₁ : ℝ) ≤ M → (q₂ : ℝ) ≤ M →
        χ₁.IsPrimitive → χ₂.IsPrimitive →
        |t₂ - t₁| ≤ B * x ^ a →
        distance (dirichletTwist χ₁ t₁) (dirichletTwist χ₂ t₂) x ≤ R →
        q₁ = q₂ ∧ HEq χ₁ χ₂ ∧ |t₂ - t₁| ≤ C / Real.log x := by
  let Q₀ : ℕ := Nat.factorial (max 1 ⌊M⌋₊)
  have : NeZero Q₀ := ⟨(Nat.factorial_pos _).ne'⟩
  let S₀ : ℝ := ∑ p ∈ Q₀.primeFactors, (1 : ℝ) / p
  obtain ⟨X₀, hX₀, C, hC, hrep⟩ :=
    exists_eq_one_and_abs_le_div_log_of_distance_dirichletTwist_le (Q := Q₀)
      (R := Real.sqrt (R ^ 2 + S₀)) (B := B) (a := a) hB ha
  refine ⟨X₀, hX₀, C, hC, fun {x q₁ q₂} _ _ {χ₁ χ₂ t₁ t₂} hx hq₁ hq₂ hprim₁ hprim₂ htd hdist ↦ ?_⟩
  have hM0 : 0 ≤ M := (Nat.cast_nonneg q₁).trans hq₁
  have hq₁_dvd : q₁ ∣ Q₀ :=
    Nat.dvd_factorial (NeZero.pos q₁) (((Nat.le_floor_iff hM0).mpr hq₁).trans (le_max_right _ _))
  have hq₂_dvd : q₂ ∣ Q₀ :=
    Nat.dvd_factorial (NeZero.pos q₂) (((Nat.le_floor_iff hM0).mpr hq₂).trans (le_max_right _ _))
  let ψ : DirichletCharacter ℂ Q₀ :=
    (DirichletCharacter.changeLevel hq₁_dvd χ₁)⁻¹ * DirichletCharacter.changeLevel hq₂_dvd χ₂
  have hdsq_le : distanceSq (dirichletTwist χ₁ t₁) (dirichletTwist χ₂ t₂) x ≤ R ^ 2 := by
    rw [distanceSq_def, ← sq_distanceOn (fun p _ ↦ norm_dirichletTwist_le_one χ₁ t₁ p)
      (fun p _ ↦ norm_dirichletTwist_le_one χ₂ t₂ p)]
    exact pow_le_pow_left₀ (distance_nonneg _ _ _) hdist 2
  have hψ_dist : distance (fun _ ↦ 1) (dirichletTwist ψ (t₂ - t₁)) x ≤ Real.sqrt (R ^ 2 + S₀) := by
    rw [distance_def, distanceOn_def, ← distanceSq_def]
    exact Real.sqrt_le_sqrt <| by
      linarith [distanceSq_one_mul_changeLevel_le hq₁_dvd hq₂_dvd χ₁ χ₂ t₁ t₂ x]
  obtain ⟨hψ1, htle⟩ := hrep ψ (t₂ - t₁) hx htd hψ_dist
  have hcl_eq : DirichletCharacter.changeLevel hq₁_dvd χ₁ =
      DirichletCharacter.changeLevel hq₂_dvd χ₂ := by
    simpa only [ψ, mul_one, ← mul_assoc, mul_inv_cancel, one_mul] using
      (congrArg (DirichletCharacter.changeLevel hq₁_dvd χ₁ * ·) hψ1).symm
  have hev : ∀ᶠ p : ℕ in Filter.cofinite, p.Prime → χ₁ (p : ZMod q₁) = χ₂ (p : ZMod q₂) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop Q₀] with p hpQ hprime
    have hcop : IsCoprime (p : ℤ) (Q₀ : ℤ) := Nat.isCoprime_iff_coprime.mpr <|
      hprime.coprime_iff_not_dvd.mpr fun hdvd ↦ (Nat.le_of_dvd (NeZero.pos Q₀) hdvd).not_gt hpQ
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ hq₁_dvd hcop
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ hq₂_dvd hcop
    simp only [Int.cast_natCast] at h1 h2; rw [← h1, ← h2, hcl_eq]
  have hqeq : q₁ = q₂ := hprim₁.level_eq_of_eventually_apply_prime_eq hprim₂ hev
  refine ⟨hqeq, ?_, htle⟩
  subst hqeq; exact heq_of_eq (DirichletCharacter.eq_iff_eventually_apply_prime_eq.mpr hev)

end Repulsion

/-! ### Section 3: Klurman's pretentious convergence theorem and sharpness -/

section KlurmanConvergence

private lemma distanceSq_dirichletTwist_same_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s₁ s₂ x : ℝ) :
    distanceSq (dirichletTwist χ s₁) (dirichletTwist χ s₂) x ≤
      distanceSq (fun _ ↦ 1) (archTwist (s₂ - s₁)) x + ∑ p ∈ q.primeFactors, (1 : ℝ) / p := by
  refine distanceSq_le_add_primeFactors_of_dvd (Q := q) (fun _ _ ↦ by simp)
    (fun p _ ↦ norm_archTwist_le_one (s₂ - s₁) p) (fun p hp hpq ↦ ?_) (fun p hp hpq ↦ ?_)
  · have hprime : p.Prime := (mem_primesInRange.mp hp).1
    have hnonunit : ¬ IsUnit (p : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]; exact not_not.mpr hpq
    rw [dirichletTwist_apply_of_ne_zero χ s₁ hprime.ne_zero, MulChar.map_nonunit χ hnonunit,
      zero_mul, zero_mul]
  · have hprime : p.Prime := (mem_primesInRange.mp hp).1
    have hu : IsUnit (p : ZMod q) :=
      (ZMod.isUnit_iff_coprime p q).mpr (hprime.coprime_iff_not_dvd.mpr hpq)
    have hnorm : ‖χ (p : ZMod q)‖ = 1 := by
      simpa only [IsUnit.unit_spec] using χ.unit_norm_eq_one hu.unit
    have hmul_conj : χ (p : ZMod q) * starRingEnd ℂ (χ (p : ZMod q)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
    rw [one_mul, dirichletTwist_apply_of_ne_zero χ s₁ hprime.ne_zero,
      dirichletTwist_apply_of_ne_zero χ s₂ hprime.ne_zero, map_mul,
      ← archTwist_apply_of_ne_zero s₁ hprime.ne_zero,
      ← archTwist_apply_of_ne_zero s₂ hprime.ne_zero, star_archTwist, star_archTwist,
      show -(s₂ - s₁) = s₁ + (-s₂) by ring, archTwist_add]
    calc χ (p : ZMod q) * archTwist s₁ p * (starRingEnd ℂ (χ (p : ZMod q)) * archTwist (-s₂) p)
        = (χ (p : ZMod q) * starRingEnd ℂ (χ (p : ZMod q))) *
            (archTwist s₁ p * archTwist (-s₂) p) := by ring
      _ = archTwist s₁ p * archTwist (-s₂) p := by rw [hmul_conj, one_mul]

private lemma neZero_of_distance_dirichletTwist_le {f : ℕ → ℂ} {q : ℕ}
    {χ : DirichletCharacter ℂ q} {t x M : ℝ}
    (hx : Real.exp (Real.exp (M ^ 2 + 24)) ≤ x)
    (hdist : distance f (dirichletTwist χ t) x ≤ M) : q ≠ 0 := by
  intro hq0; subst hq0
  have hx2 : 2 ≤ x :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      ((Real.exp_le_exp.mpr (Real.one_le_exp (by positivity))).trans hx)
  have hdsq_eq : distanceSq f (dirichletTwist χ t) x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p := by
    rw [distanceSq_def, distanceSqOn_def, primesInRange_zero_eq_primesLE (by linarith)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hprime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hnonunit : ¬ IsUnit (p : ZMod 0) := fun hu ↦ by
      rcases Int.isUnit_iff.mp hu with h1 | h1 <;> have := hprime.two_le <;> omega
    rw [dirichletTwist_apply_of_ne_zero χ t hprime.ne_zero, MulChar.map_nonunit χ hnonunit,
      zero_mul, map_zero, mul_zero, Complex.zero_re, sub_zero]
  have hdsq_le : distanceSq f (dirichletTwist χ t) x ≤ M ^ 2 := by
    rw [← Real.sq_sqrt (by rw [hdsq_eq]; positivity : 0 ≤ distanceSq f (dirichletTwist χ t) x),
      distanceSq_def, ← distanceOn_def, ← distance_def]
    exact pow_le_pow_left₀ (distance_nonneg _ _ _) hdist 2
  linarith [(abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le hx2)).1,
    le_log_log_of_exp_exp_le hx]

private lemma dirichletTwist_congr_heq {q₁ q₂ : ℕ} {χ₁ : DirichletCharacter ℂ q₁}
    {χ₂ : DirichletCharacter ℂ q₂} (hq : q₁ = q₂) (hχ : HEq χ₁ χ₂) (t : ℝ) :
    dirichletTwist χ₁ t = dirichletTwist χ₂ t := by
  subst hq; cases eq_of_heq hχ; rfl

private lemma exists_subseq_sq_rpow {x : ℕ → ℝ} {b : ℝ} (hb : 1 ≤ b)
    (hx2 : ∀ n : ℕ, 2 ≤ x n) (hx_pow : ∀ n : ℕ, x (n + 1) ≤ (x n) ^ b)
    (hx_top : Tendsto x atTop atTop) (N₀ : ℕ) :
    ∃ m : ℕ → ℕ, m 0 = N₀ ∧ StrictMono m ∧
      (∀ k : ℕ, x (m (k + 1)) ≤ (x (m k)) ^ (2 * b)) ∧
      (∀ k j : ℕ, (2 : ℝ) ^ j * Real.log (x (m k)) ≤ Real.log (x (m (k + j)))) := by
  have hne : ∀ r : ℕ, {j : ℕ | r < j ∧ (x r) ^ 2 ≤ x j}.Nonempty := fun r ↦ by
    obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp
      ((hx_top.eventually_ge_atTop ((x r) ^ 2)).and (eventually_gt_atTop r))
    exact ⟨j, (hj j le_rfl).2, (hj j le_rfl).1⟩
  let m : ℕ → ℕ := Nat.rec N₀ (fun _ r ↦ sInf {j : ℕ | r < j ∧ (x r) ^ 2 ≤ x j})
  have hm_spec : ∀ k : ℕ, m k < m (k + 1) ∧ (x (m k)) ^ 2 ≤ x (m (k + 1)) := fun k ↦
    Nat.sInf_mem (hne (m k))
  refine ⟨m, rfl, strictMono_nat_of_lt_succ (fun k ↦ (hm_spec k).1), fun k ↦ ?_, fun k j ↦ ?_⟩
  · have hlt := (hm_spec k).1
    set j : ℕ := m (k + 1) - 1
    rw [show m (k + 1) = j + 1 by omega]
    rcases (show m k ≤ j by omega).eq_or_lt with heq | hgt
    · rw [← heq]
      exact (hx_pow (m k)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [hx2 (m k)]) (by linarith))
    · have hj_lt : x j < (x (m k)) ^ 2 := by
        by_contra hge; push Not at hge
        have : m (k + 1) ≤ j := Nat.sInf_le ⟨hgt, hge⟩; omega
      calc x (j + 1) ≤ (x j) ^ b := hx_pow j
        _ ≤ ((x (m k)) ^ 2) ^ b := Real.rpow_le_rpow (by linarith [hx2 j]) hj_lt.le (by linarith)
        _ = (x (m k)) ^ (2 * b) := by
            rw [← Real.rpow_natCast (x (m k)) 2, ← Real.rpow_mul (by linarith [hx2 (m k)])]
            norm_num
  · induction j with
    | zero => simp
    | succ j ih =>
      have hpos : 0 < x (m (k + j)) := by linarith [hx2 (m (k + j))]
      have hstep : 2 * Real.log (x (m (k + j))) ≤ Real.log (x (m (k + j + 1))) := by
        rw [show 2 * Real.log (x (m (k + j))) = Real.log ((x (m (k + j))) ^ 2) by
          rw [Real.log_pow]; norm_num]
        exact Real.log_le_log (sq_pos_of_pos hpos) (hm_spec (k + j)).2
      calc (2 : ℝ) ^ (j + 1) * Real.log (x (m k))
          = 2 * ((2 : ℝ) ^ j * Real.log (x (m k))) := by rw [pow_succ]; ring
        _ ≤ 2 * Real.log (x (m (k + j))) := by gcongr
        _ ≤ Real.log (x (m (k + j + 1))) := hstep

/-- **Klurman's pretentious convergence theorem** (general exponent `b ≥ 1`): if $f : \mathbb{N} \to
\mathbb{C}$ is `1`-bounded and along a strictly increasing diverging sequence $x_n \ge 2$ with
$x_{n+1} \le x_n^b$ there exist primitive Dirichlet characters $\chi_n$ (mod $q_n \le M$) and
real shifts $|t_n| \le M x_n^a$ with $\mathbb{D}(f, \chi_n(n) n^{it_n}; x_n) \le M$, then $f$ is
pretentious to a fixed primitive twist $\chi_0(n) n^{it_0}$. -/
theorem exists_primitive_isPretentious_of_bounded_distance_rpow
    {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {M a b : ℝ} (hM : 1 ≤ M) (ha : 0 ≤ a) (hb : 1 ≤ b)
    {x : ℕ → ℝ} (hx2 : ∀ n : ℕ, 2 ≤ x n) (hx_lt : ∀ n : ℕ, x n < x (n + 1))
    (hx_pow : ∀ n : ℕ, x (n + 1) ≤ (x n) ^ b) (hx_top : Tendsto x atTop atTop)
    {q : ℕ → ℕ} {χ : (n : ℕ) → DirichletCharacter ℂ (q n)} {t : ℕ → ℝ}
    (hprim : ∀ n : ℕ, (χ n).IsPrimitive) (hq_le : ∀ n : ℕ, (q n : ℝ) ≤ M)
    (ht_le : ∀ n : ℕ, |t n| ≤ M * (x n) ^ a)
    (hdist : ∀ n : ℕ, distance f (dirichletTwist (χ n) (t n)) (x n) ≤ M) :
    ∃ (q₀ : ℕ) (_ : NeZero q₀) (χ₀ : DirichletCharacter ℂ q₀) (t₀ : ℝ),
      χ₀.IsPrimitive ∧ IsPretentious f (dirichletTwist χ₀ t₀) := by
  have hx_mono : StrictMono x := strictMono_nat_of_lt_succ hx_lt
  obtain ⟨X₀, _, C, hC, hrep⟩ :=
    exists_eq_and_abs_sub_le_div_log_of_distance_dirichletTwist_le
      (M := M) (R := 2 * M) (B := 2 * M) (a := 2 * b * a) (by linarith) (by positivity)
  obtain ⟨C₂, hC₂, hupper⟩ := exists_distanceSq_one_archTwist_le
  let X_star : ℝ := max X₀ (Real.exp (Real.exp (M ^ 2 + 24)))
  obtain ⟨N₀, hN₀⟩ := (hx_top.eventually_ge_atTop X_star).exists
  obtain ⟨m, hm0, hm_mono, hm_le, hlog_shift⟩ := exists_subseq_sq_rpow hb hx2 hx_pow hx_top N₀
  have hxm_ge_star : ∀ k : ℕ, X_star ≤ x (m k) := fun k ↦
    hN₀.trans (by rw [← hm0]; exact hx_mono.monotone (hm_mono.monotone (Nat.zero_le k)))
  have hqm_ne : ∀ k : ℕ, q (m k) ≠ 0 := fun k ↦
    neZero_of_distance_dirichletTwist_le ((le_max_right _ _).trans (hxm_ge_star k)) (hdist (m k))
  have hstep_rep : ∀ k : ℕ,
      q (m k) = q (m (k + 1)) ∧ HEq (χ (m k)) (χ (m (k + 1))) ∧
        |t (m (k + 1)) - t (m k)| ≤ C / Real.log (x (m k)) := fun k ↦ by
    have : NeZero (q (m k)) := ⟨hqm_ne k⟩
    have : NeZero (q (m (k + 1))) := ⟨hqm_ne (k + 1)⟩
    have hdist_pair : distance (dirichletTwist (χ (m k)) (t (m k)))
        (dirichletTwist (χ (m (k + 1))) (t (m (k + 1)))) (x (m k)) ≤ 2 * M := by
      have htri := distance_triangle (f := dirichletTwist (χ (m k)) (t (m k))) (g := f)
        (h := dirichletTwist (χ (m (k + 1))) (t (m (k + 1)))) (x := x (m k))
        (fun p _ ↦ norm_dirichletTwist_le_one _ _ p) (fun p _ ↦ hf p)
        (fun p _ ↦ norm_dirichletTwist_le_one _ _ p)
      have hsym : distance (dirichletTwist (χ (m k)) (t (m k))) f (x (m k)) =
          distance f (dirichletTwist (χ (m k)) (t (m k))) (x (m k)) := distanceOn_symm _ _ _ _
      have hmono : distance f (dirichletTwist (χ (m (k + 1))) (t (m (k + 1)))) (x (m k)) ≤
          distance f (dirichletTwist (χ (m (k + 1))) (t (m (k + 1)))) (x (m (k + 1))) :=
        distanceOn_mono le_rfl (hx_mono (hm_mono (Nat.lt_succ_self k))).le (fun p _ ↦ hf p)
          (fun p _ ↦ norm_dirichletTwist_le_one _ _ p)
      linarith [hdist (m k), hdist (m (k + 1))]
    have htdiff : |t (m (k + 1)) - t (m k)| ≤ (2 * M) * (x (m k)) ^ (2 * b * a) := by
      have hx_pow_a : (x (m (k + 1))) ^ a ≤ (x (m k)) ^ (2 * b * a) :=
        (Real.rpow_le_rpow (by linarith [hx2 (m (k + 1))]) (hm_le k) ha).trans_eq
          (by rw [← Real.rpow_mul (by linarith [hx2 (m k)])])
      have hxa_le : (x (m k)) ^ a ≤ (x (m k)) ^ (2 * b * a) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hx2 (m k)]) (by nlinarith)
      calc |t (m (k + 1)) - t (m k)| ≤ |t (m (k + 1))| + |t (m k)| := abs_sub _ _
        _ ≤ M * (x (m (k + 1))) ^ a + M * (x (m k)) ^ a := add_le_add (ht_le _) (ht_le _)
        _ ≤ M * (x (m k)) ^ (2 * b * a) + M * (x (m k)) ^ (2 * b * a) := by gcongr
        _ = (2 * M) * (x (m k)) ^ (2 * b * a) := by ring
    exact hrep ((le_max_left _ _).trans (hxm_ge_star k)) (hq_le (m k)) (hq_le (m (k + 1)))
      (hprim (m k)) (hprim (m (k + 1))) htdiff hdist_pair
  have hqχ_const : ∀ k : ℕ, q (m k) = q (m 0) ∧ HEq (χ (m k)) (χ (m 0)) := fun k ↦ by
    induction k with
    | zero => exact ⟨rfl, HEq.rfl⟩
    | succ k ih =>
      obtain ⟨hq1, hχ1, _⟩ := hstep_rep k
      exact ⟨hq1.symm.trans ih.1, hχ1.symm.trans ih.2⟩
  let q₀ : ℕ := q (m 0)
  have : NeZero q₀ := ⟨hqm_ne 0⟩
  let χ₀ : DirichletCharacter ℂ q₀ := χ (m 0)
  have hlog0_pos : 0 < Real.log (x (m 0)) := Real.log_pos (by linarith [hx2 (m 0)])
  have hcauchy : CauchySeq (fun k : ℕ ↦ t (m k)) :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) (C / Real.log (x (m 0))) (by norm_num) fun k ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      calc |t (m (k + 1)) - t (m k)| ≤ C / Real.log (x (m k)) := (hstep_rep k).2.2
        _ ≤ C / ((2 : ℝ) ^ k * Real.log (x (m 0))) := by
            gcongr; simpa only [zero_add] using hlog_shift 0 k
        _ = C / Real.log (x (m 0)) * (1 / 2 : ℝ) ^ k := by rw [one_div_pow]; ring
  obtain ⟨t₀, ht₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have ht₀_tail : ∀ k : ℕ, |t₀ - t (m k)| ≤ 2 * C / Real.log (x (m k)) := fun k ↦ by
    have hlogk_pos : 0 < Real.log (x (m k)) := Real.log_pos (by linarith [hx2 (m k)])
    have hdist0 := dist_le_of_le_geometric_of_tendsto₀ (f := fun j ↦ t (m (j + k)))
      (r := (1 / 2 : ℝ)) (C := C / Real.log (x (m k))) (by norm_num)
      (fun j ↦ by
        rw [Real.dist_eq, abs_sub_comm, show j + 1 + k = j + k + 1 by omega]
        calc |t (m (j + k + 1)) - t (m (j + k))| ≤ C / Real.log (x (m (j + k))) :=
              (hstep_rep (j + k)).2.2
          _ ≤ C / ((2 : ℝ) ^ j * Real.log (x (m k))) := by
              gcongr; simpa only [add_comm] using hlog_shift k j
          _ = C / Real.log (x (m k)) * (1 / 2 : ℝ) ^ j := by rw [one_div_pow]; ring)
      (ht₀.comp (tendsto_add_atTop_nat k))
    rw [zero_add, Real.dist_eq, abs_sub_comm] at hdist0
    exact hdist0.trans_eq (by ring)
  let S₀ : ℝ := ∑ p ∈ q₀.primeFactors, (1 : ℝ) / p
  let D : ℝ := M + Real.sqrt (C₂ * (2 * C) ^ 2 + S₀)
  have hdist_mk : ∀ k : ℕ, distance f (dirichletTwist χ₀ t₀) (x (m k)) ≤ D := fun k ↦ by
    have hlogk_pos : 0 < Real.log (x (m k)) := Real.log_pos (by linarith [hx2 (m k)])
    have htri := distance_triangle (f := f) (g := dirichletTwist χ₀ (t (m k)))
      (h := dirichletTwist χ₀ t₀) (x := x (m k))
      (fun p _ ↦ hf p) (fun p _ ↦ norm_dirichletTwist_le_one _ _ p)
      (fun p _ ↦ norm_dirichletTwist_le_one _ _ p)
    have h1 : distance f (dirichletTwist χ₀ (t (m k))) (x (m k)) ≤ M := by
      rw [← dirichletTwist_congr_heq (hqχ_const k).1 (hqχ_const k).2 (t (m k))]; exact hdist (m k)
    have h2 : distance (dirichletTwist χ₀ (t (m k))) (dirichletTwist χ₀ t₀) (x (m k)) ≤
        Real.sqrt (C₂ * (2 * C) ^ 2 + S₀) := by
      rw [distance_def, distanceOn_def, ← distanceSq_def]
      refine Real.sqrt_le_sqrt ?_
      have hprod : ((t₀ - t (m k)) * Real.log (x (m k))) ^ 2 ≤ (2 * C) ^ 2 := by
        rw [← sq_abs ((t₀ - t (m k)) * Real.log (x (m k))), abs_mul, abs_of_pos hlogk_pos]
        exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hlogk_pos).mp (ht₀_tail k)) 2
      have hup := (hupper (t₀ - t (m k)) (hx2 (m k))).trans (mul_le_mul_of_nonneg_left hprod hC₂)
      linarith [distanceSq_dirichletTwist_same_le χ₀ (t (m k)) t₀ (x (m k))]
    dsimp only [D]; linarith
  refine ⟨q₀, inferInstance, χ₀, t₀, hprim (m 0), ?_⟩
  rw [isPretentious_iff_bddAbove_distance (fun p _ ↦ hf p)
    (fun p _ ↦ norm_dirichletTwist_le_one χ₀ t₀ p)]
  refine ⟨D, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨k, hk⟩ := ((hx_top.comp hm_mono.tendsto_atTop).eventually_ge_atTop y).exists
  exact (distanceOn_mono le_rfl hk (fun p _ ↦ hf p)
    (fun p _ ↦ norm_dirichletTwist_le_one χ₀ t₀ p)).trans (hdist_mk k)

/-- **Klurman's pretentious convergence theorem** (quadratic step bound $x_{n+1} \le x_n^2$):
if $f : \mathbb{N} \to \mathbb{C}$ is `1`-bounded and along a strictly increasing diverging sequence
$x_n \ge 2$ with $x_{n+1} \le x_n^2$ there exist primitive Dirichlet characters $\chi_n$
(mod $q_n \le M$) and real shifts $|t_n| \le M x_n^a$ with
$\mathbb{D}(f, \chi_n(n) n^{it_n}; x_n) \le M$, then $f$ is pretentious to a fixed primitive twist
$\chi_0(n) n^{it_0}$. -/
theorem exists_primitive_isPretentious_of_bounded_distance
    {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {M a : ℝ} (hM : 1 ≤ M) (ha : 0 ≤ a)
    {x : ℕ → ℝ} (hx2 : ∀ n : ℕ, 2 ≤ x n) (hx_lt : ∀ n : ℕ, x n < x (n + 1))
    (hx_sq : ∀ n : ℕ, x (n + 1) ≤ (x n) ^ 2) (hx_top : Tendsto x atTop atTop)
    {q : ℕ → ℕ} {χ : (n : ℕ) → DirichletCharacter ℂ (q n)} {t : ℕ → ℝ}
    (hprim : ∀ n : ℕ, (χ n).IsPrimitive) (hq_le : ∀ n : ℕ, (q n : ℝ) ≤ M)
    (ht_le : ∀ n : ℕ, |t n| ≤ M * (x n) ^ a)
    (hdist : ∀ n : ℕ, distance f (dirichletTwist (χ n) (t n)) (x n) ≤ M) :
    ∃ (q₀ : ℕ) (_ : NeZero q₀) (χ₀ : DirichletCharacter ℂ q₀) (t₀ : ℝ),
      χ₀.IsPrimitive ∧ IsPretentious f (dirichletTwist χ₀ t₀) :=
  exists_primitive_isPretentious_of_bounded_distance_rpow hf hM ha (b := 2) (by norm_num)
    hx2 hx_lt (fun n ↦ by simpa only [Real.rpow_two] using hx_sq n) hx_top hprim hq_le ht_le hdist

/-- **Sharpness counterexample** for Klurman's convergence theorem: omitting the divergence
hypothesis `Tendsto x atTop atTop` makes the conclusion fail. Taking $x_n = 3 - 1/(n+2)$ and the
completely multiplicative indicator $f$ of powers of $2$, one has $2 \le x_n < x_{n+1} \le x_n^2$
and $\mathbb{D}(f, 1; x_n) = 0$ for all $n$, yet $f$ is not pretentious to any twisted Dirichlet
character $\chi_0(n) n^{it_0}$. -/
theorem exists_bounded_seq_distance_zero_not_isPretentious :
    ∃ (f : ArithmeticFunction ℂ) (x : ℕ → ℝ),
      f.IsCompletelyMultiplicative ∧ (∀ n : ℕ, ‖f n‖ ≤ 1) ∧
      (∀ n : ℕ, 2 ≤ x n) ∧ (∀ n : ℕ, x n < x (n + 1)) ∧ (∀ n : ℕ, x (n + 1) ≤ (x n) ^ 2) ∧
      (∀ n : ℕ, distance f (dirichletTwist (1 : DirichletCharacter ℂ 1) 0) (x n) = 0) ∧
      (∀ (q₀ : ℕ) (χ₀ : DirichletCharacter ℂ q₀) (t₀ : ℝ),
        ¬ IsPretentious f (dirichletTwist χ₀ t₀)) := by
  let f : ArithmeticFunction ℂ :=
    { toFun := fun n ↦ if n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p = 2 then 1 else 0
      map_zero' := by simp }
  let x : ℕ → ℝ := fun n ↦ 3 - 1 / ((n : ℝ) + 2)
  have hf_cm : f.IsCompletelyMultiplicative := by
    refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨by simp [f], ?_⟩
    intro m n hm hn
    have hiff : (m * n ≠ 0 ∧ ∀ p ∈ (m * n).primeFactors, p = 2) ↔
        (m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p = 2) ∧ (n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p = 2) := by
      simp only [mul_ne_zero_iff, hm, hn, ne_eq, not_false_eq_true, and_self, true_and,
        Nat.primeFactors_mul hm hn, Finset.mem_union, or_imp, forall_and]
    change (if m * n ≠ 0 ∧ ∀ p ∈ (m * n).primeFactors, p = 2 then (1 : ℂ) else 0) =
      (if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p = 2 then 1 else 0) *
        (if n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p = 2 then 1 else 0)
    by_cases h1 : m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p = 2 <;>
      by_cases h2 : n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p = 2
    · rw [ite_eq_left (hiff.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
    · rw [ite_eq_right (fun h ↦ h2 (hiff.mp h).2), ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right (fun h ↦ h1 (hiff.mp h).1), ite_eq_right h1, ite_eq_left h2, zero_mul]
    · rw [ite_eq_right (fun h ↦ h1 (hiff.mp h).1), ite_eq_right h1, ite_eq_right h2, zero_mul]
  have hx_lo : ∀ n : ℕ, (5 / 2 : ℝ) ≤ x n := fun n ↦ by
    dsimp only [x]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ (n : ℝ) + 2)]
  have hx_hi : ∀ n : ℕ, x n < 3 := fun n ↦ by
    dsimp only [x]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  refine ⟨f, x, hf_cm, fun n ↦ by dsimp only [f, ArithmeticFunction.coe_mk]; split_ifs <;> simp,
    fun n ↦ by linarith [hx_lo n], fun n ↦ ?_, fun n ↦ by nlinarith [hx_lo n, hx_hi (n + 1)],
    fun n ↦ ?_, fun q₀ χ₀ t₀ hpret ↦ ?_⟩
  · dsimp only [x]
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (n : ℝ) + 2)
      (by push_cast; linarith : (n : ℝ) + 2 < ((n + 1 : ℕ) : ℝ) + 2)]
  · rw [distance_def, distanceOn_def, distanceSqOn_def]
    suffices h0 : ∑ p ∈ primesInRange 0 (x n),
        (1 - (f p * starRingEnd ℂ (dirichletTwist (1 : DirichletCharacter ℂ 1) 0 p)).re) /
          (p : ℝ) = 0 by rw [h0, Real.sqrt_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases mem_primesInRange.mp hp with ⟨hprime, _, hpx⟩
    have hp3 : p < 3 := by exact_mod_cast hpx.trans_lt (hx_hi n)
    have hp2 : p = 2 := le_antisymm (by omega) hprime.two_le
    subst hp2
    have hf2 : f 2 = 1 := by simp [f, Nat.Prime.primeFactors Nat.prime_two]
    have hd2 : dirichletTwist (1 : DirichletCharacter ℂ 1) 0 2 = 1 := by
      rw [dirichletTwist_apply_of_ne_zero _ 0 (by norm_num),
        show (1 : DirichletCharacter ℂ 1) ((2 : ℕ) : ZMod 1) = 1 by
          rw [Subsingleton.elim ((2 : ℕ) : ZMod 1) 1, map_one],
        Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one]
    rw [hf2, hd2, map_one, mul_one, Complex.one_re, sub_self, zero_div]
  · rw [isPretentious_iff] at hpret
    refine Nat.Primes.not_summable_one_div ((summable_congr_cofinite ?_).mp hpret)
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton (⟨2, Nat.prime_two⟩ : Nat.Primes)).subset fun p hp ↦ ?_
    simp only [Set.mem_singleton_iff]
    by_contra hp2
    have hfp0 : f p.val = 0 := by
      simp only [f, ArithmeticFunction.coe_mk, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      intro _ hall
      exact (fun h ↦ hp2 (Subtype.ext h))
        (hall p.val (Nat.mem_primeFactors.mpr ⟨p.property, dvd_rfl, p.property.ne_zero⟩))
    exact hp (by simp [hfp0])

end KlurmanConvergence

end Pretentious
