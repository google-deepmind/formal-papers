module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiMaximum

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Gamma-Ratio Asymptotics, Sonin Energy, and Liouville Energy for Jacobi Polynomials

Two-sided `Θ`-asymptotics for real Gamma ratios, generalized binomial coefficients, and squared
`L²` norms of classical Jacobi polynomials `Polynomial.jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`),
together with continuity and monotonicity extensions for Sonin's ODE energy
`Polynomial.jacobiSoninEnergy` (from `PaperLib.Analysis.OrthogonalPolynomials.JacobiMaximum`),
the Liouville normal-form Jacobi ODE for `Polynomial.liouvilleJacobi`, Grönwall propagation,
smooth-bump integration by parts, and the uniform `O(n⁻¹)` Liouville energy bound
`Polynomial.jacobiLiouvilleEnergy_le_of_mem_Icc`.

## Main declarations

* `Real.isTheta_Gamma_add_div_Gamma_add`, `Real.isTheta_Gamma_two_mul_add_div_Gamma_two_mul_add`.
* `Polynomial.isTheta_ringChoose_add_nat`, `Polynomial.isTheta_ringChoose_add_nat_of_one_le`,
  `Polynomial.isTheta_integral_jacobiPoly_sq`.
* `Polynomial.jacobiSoninEnergy_zero_deg`, `Polynomial.continuous_jacobiSoninEnergy`,
  `Polynomial.antitoneOn_jacobiSoninEnergy_of_nonpos`,
  `Polynomial.monotoneOn_jacobiSoninEnergy_of_nonneg` (extending `jacobiSoninEnergy` from
  `JacobiMaximum`).
* `Polynomial.liouvilleJacobi`, `Polynomial.liouvilleJacobi_def`,
  `Polynomial.liouvilleJacobi_zero_deg`, `Polynomial.jacobiLiouvilleQ`,
  `Polynomial.jacobiLiouvilleQ_def`, `Polynomial.jacobiLiouvilleQ_half_half`,
  `Polynomial.jacobiLiouvilleEnergy`, `Polynomial.jacobiLiouvilleEnergy_def`,
  `Polynomial.sq_liouvilleJacobi_le_energy`, `Polynomial.nonneg_jacobiLiouvilleEnergy`,
  `Polynomial.hasDerivAt_liouvilleJacobi`, `Polynomial.hasDerivAt_deriv_liouvilleJacobi`,
  `Polynomial.liouvilleJacobi_ode`, `Polynomial.hasDerivAt_jacobiLiouvilleQ`,
  `Polynomial.hasDerivAt_jacobiLiouvilleEnergy`, `Polynomial.jacobiLiouvilleEnergy_gronwall`.
* `Polynomial.exists_jacobiLiouvilleQ_lower_and_gronwall_bound`,
  `Polynomial.integral_jacobiLiouvilleEnergy_Icc_pi_div_three_le`,
  `Polynomial.jacobiLiouvilleEnergy_le_of_mem_Icc`,
  `Polynomial.eventually_jacobiLiouvilleEnergy_le_of_mem_Icc`.

## References

* Leonardo Cunha, Gauthier Gidel, Fabian Pedregosa, Damien Scieur, Courtney Paquette, *Only
  Tails Matter: Average-Case Universality and Robustness in the Convex Regime*, arXiv:2206.09901
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace Real

/-! ### Gamma-ratio Θ-asymptotics -/

/-- Two-sided `Θ(t ^ (a - b))` asymptotic for `Real.Gamma (t + a) / Real.Gamma (t + b)` along
`ℕ` for arbitrary `a b : ℝ`. -/
theorem isTheta_Gamma_add_div_Gamma_add (a b : ℝ) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      c * (t : ℝ) ^ (a - b) ≤ Gamma ((t : ℝ) + a) / Gamma ((t : ℝ) + b) ∧
        Gamma ((t : ℝ) + a) / Gamma ((t : ℝ) + b) ≤ C * (t : ℝ) ^ (a - b) := by
  set R : ℝ := max |a| |b|; refine ⟨1 / 2, 3 / 2, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 ⌈32 + 24 * R ^ 2 + 8 * R⌉₊)] with t ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (le_trans (le_max_left _ _) ht)
  have hceil : 32 + 24 * R ^ 2 + 8 * R ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) ht)
  have hbound := PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le (R := R) (by positivity)
    (n := t) (by nlinarith)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_max_left _ _)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_max_right _ _)
  set q : ℝ := Gamma ((t : ℝ) + a) / Gamma ((t : ℝ) + b) / (t : ℝ) ^ (a - b)
  have hqC : ((q - 1 : ℝ) : ℂ) = Complex.Gamma ((t : ℂ) + (a : ℂ)) /
      Complex.Gamma ((t : ℂ) + (b : ℂ)) / ((t : ℂ) ^ ((a : ℂ) - (b : ℂ))) - 1 := by
    dsimp [q]; rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_div,
      ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_add,
      Complex.ofReal_cpow ht_pos.le, Complex.ofReal_sub, Complex.ofReal_natCast]
  have hq_norm : |q - 1| ≤ 1 / 2 :=
    (by rw [← Real.norm_eq_abs, ← Complex.norm_real, hqC]; exact hbound :
      |q - 1| ≤ (16 + 12 * R ^ 2 + 4 * R) / (t : ℝ)).trans ((div_le_iff₀ ht_pos).mpr (by linarith))
  have hq_bounds := abs_le.mp hq_norm
  have hmul : q * (t : ℝ) ^ (a - b) = Gamma ((t : ℝ) + a) / Gamma ((t : ℝ) + b) :=
    div_mul_cancel₀ _ (rpow_pos_of_pos ht_pos (a - b)).ne'
  exact ⟨by rw [← hmul]; gcongr; linarith, by rw [← hmul]; gcongr; linarith⟩

/-- Two-sided `Θ(t ^ (a - b))` asymptotic for `Real.Gamma (2 * t + a) / Real.Gamma (2 * t + b)`
along `ℕ` via the `(2 * t : ℕ)` cast. -/
theorem isTheta_Gamma_two_mul_add_div_Gamma_two_mul_add (a b : ℝ) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      c * (t : ℝ) ^ (a - b) ≤ Gamma (2 * (t : ℝ) + a) / Gamma (2 * (t : ℝ) + b) ∧
        Gamma (2 * (t : ℝ) + a) / Gamma (2 * (t : ℝ) + b) ≤ C * (t : ℝ) ^ (a - b) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := isTheta_Gamma_add_div_Gamma_add a b
  have h2 : Tendsto (fun t : ℕ ↦ 2 * t) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Nat.le_mul_of_pos_left t zero_lt_two) tendsto_id
  refine ⟨c * (2 : ℝ) ^ (a - b), C * (2 : ℝ) ^ (a - b), by positivity, by positivity, ?_⟩
  filter_upwards [h2.eventually hbound, eventually_ge_atTop 1] with t ht ht1
  have hpow : ((2 * t : ℕ) : ℝ) ^ (a - b) = (2 : ℝ) ^ (a - b) * (t : ℝ) ^ (a - b) := by
    push_cast; exact mul_rpow zero_le_two (Nat.cast_pos.mpr (by omega)).le
  rw [hpow] at ht; push_cast at ht; exact ⟨by linarith, by linarith⟩

end Real

namespace Polynomial

/-! ### Generalized binomial and Jacobi L²-norm Θ-asymptotics -/

/-- Two-sided `Θ(t ^ β)` asymptotic for `Ring.choose ((t : ℝ) + β) t` when `-1 < β`. -/
theorem isTheta_ringChoose_add_nat {β : ℝ} (hβ : -1 < β) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      c * (t : ℝ) ^ β ≤ Ring.choose ((t : ℝ) + β) t ∧
        Ring.choose ((t : ℝ) + β) t ≤ C * (t : ℝ) ^ β := by
  obtain ⟨c, C, hc, hC, hbound⟩ := Real.isTheta_Gamma_add_div_Gamma_add (β + 1) 1
  have hΓ : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨c / Real.Gamma (β + 1), C / Real.Gamma (β + 1), div_pos hc hΓ, div_pos hC hΓ, ?_⟩
  filter_upwards [hbound] with t ht
  have hid := Gamma_add_nat_add_one_div_factorial hβ t
  rw [← Real.Gamma_nat_eq_factorial, add_comm β (t : ℝ), add_assoc] at hid
  have hch : Ring.choose ((t : ℝ) + β) t =
      (Real.Gamma ((t : ℝ) + (β + 1)) / Real.Gamma ((t : ℝ) + 1)) / Real.Gamma (β + 1) := by
    rw [eq_div_iff hΓ.ne', mul_comm, ← hid]
  rw [show (β + 1) - 1 = β by ring] at ht; rw [hch, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact ⟨div_le_div_of_nonneg_right ht.1 hΓ.le, div_le_div_of_nonneg_right ht.2 hΓ.le⟩

private lemma exists_const_lower_nat_of_eventually {f g : ℕ → ℝ}
    (hf : ∀ n, 1 ≤ n → 0 < f n) (hg : ∀ n, 1 ≤ n → 0 < g n)
    (hev : ∃ c, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * g n ≤ f n) :
    ∃ c, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * g n ≤ f n := by
  obtain ⟨c₀, hc₀, hbound⟩ := hev; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbound
  let S : Finset ℕ := Ico 1 (max N₀ 2)
  have hSne : S.Nonempty := ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let c₁ := S.inf' hSne (fun n ↦ f n / g n)
  have hc₁ : 0 < c₁ := (lt_inf'_iff hSne).mpr fun n hn ↦
    div_pos (hf n (mem_Ico.mp hn).1) (hg n (mem_Ico.mp hn).1)
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, fun n hn ↦ ?_⟩
  by_cases hnN : max N₀ 2 ≤ n
  · exact (mul_le_mul_of_nonneg_right (min_le_left c₀ c₁) (hg n hn).le).trans
      (hN₀ n ((le_max_left N₀ 2).trans hnN))
  · exact (mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) (hg n hn).le).trans
      ((le_div_iff₀ (hg n hn)).mp (inf'_le _ (mem_Ico.mpr ⟨hn, not_le.mp hnN⟩)))

private lemma exists_const_bounds_nat_of_eventually {f g : ℕ → ℝ} (hf : ∀ n, 1 ≤ n → 0 < f n)
    (hg : ∀ n, 1 ≤ n → 0 < g n)
    (hev : ∃ c C, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, c * g n ≤ f n ∧ f n ≤ C * g n) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → c * g n ≤ f n ∧ f n ≤ C * g n := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbound⟩ := hev
  obtain ⟨c, hc, hlo⟩ :=
    exists_const_lower_nat_of_eventually hf hg ⟨c₀, hc₀, hbound.mono fun _ h ↦ h.1⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbound; let S : Finset ℕ := Ico 1 (max N₀ 2)
  let C₁ := S.sup' ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ (fun n ↦ f n / g n)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (div_pos (hf 1 le_rfl) (hg 1 le_rfl))
    (le_sup' (fun n ↦ f n / g n) (mem_Ico.mpr ⟨le_rfl, by omega⟩))
  refine ⟨c, max C₀ C₁, hc, lt_max_iff.mpr (Or.inl hC₀), fun n hn ↦ ⟨hlo n hn, ?_⟩⟩
  by_cases hnN : max N₀ 2 ≤ n
  · exact (hN₀ n ((le_max_left N₀ 2).trans hnN)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) (hg n hn).le)
  · exact ((div_le_iff₀ (hg n hn)).mp (le_sup' (fun m ↦ f m / g m)
      (mem_Ico.mpr ⟨hn, not_le.mp hnN⟩))).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) (hg n hn).le)

/-- All-`n ≥ 1` two-sided `Θ(n ^ β)` bound for `Ring.choose ((n : ℝ) + β) n` when `-1 < β`. -/
theorem isTheta_ringChoose_add_nat_of_one_le {β : ℝ} (hβ : -1 < β) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ β ≤ Ring.choose ((n : ℝ) + β) n ∧
        Ring.choose ((n : ℝ) + β) n ≤ C * (n : ℝ) ^ β := by
  refine exists_const_bounds_nat_of_eventually (fun n _ ↦ ?_)
    (fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
    (isTheta_ringChoose_add_nat hβ)
  simpa [show (n : ℝ) + (β + 1) - 1 = (n : ℝ) + β by ring] using
    ring_choose_add_sub_one_pos (r := β + 1) (by linarith) n

/-- Two-sided `Θ(n⁻¹)` asymptotic for the squared `L²` norm of `jacobiPoly ℝ α β n` for all
`-1 < α`, `-1 < β`, and `n ≥ 1`. -/
theorem isTheta_integral_jacobiPoly_sq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c / (n : ℝ) ≤ ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 ∧
      ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤ C / (n : ℝ) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h1⟩ := Real.isTheta_Gamma_add_div_Gamma_add (α + 1) 1
  obtain ⟨c₂, C₂, hc₂, hC₂, h2⟩ := Real.isTheta_Gamma_add_div_Gamma_add (β + 1) (α + β + 1)
  have h2pos : 0 < (2 : ℝ) ^ (α + β + 1) := Real.rpow_pos_of_pos two_pos _
  have hev : ∃ c C, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ)⁻¹ ≤ ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 ∧
      ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤ C * (n : ℝ)⁻¹ := by
    refine ⟨(2 : ℝ) ^ (α + β + 1) / 3 * (c₁ * c₂), (2 : ℝ) ^ (α + β + 1) * (C₁ * C₂),
      by positivity, by positivity, ?_⟩
    filter_upwards [h1, h2, eventually_ge_atTop (max 1 (⌈|α + β + 1|⌉₊ + 1))] with n hn1 hn2 hn
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < n := by linarith
    have hd_le : |α + β + 1| ≤ n := (Nat.le_ceil _).trans
      (by exact_mod_cast (Nat.le_add_right _ 1).trans (le_trans (le_max_right _ _) hn))
    have hden_lo : (n : ℝ) ≤ 2 * (n : ℝ) + α + β + 1 := by linarith [(abs_le.mp hd_le).1]
    have hden_hi : 2 * (n : ℝ) + α + β + 1 ≤ 3 * (n : ℝ) := by linarith [(abs_le.mp hd_le).2]
    have hden_pos : 0 < 2 * (n : ℝ) + α + β + 1 := by linarith
    rw [integral_jacobiPoly_sq hα hβ n (Or.inl (by
      have := le_trans (le_max_left _ _) hn; omega)), ← Real.Gamma_nat_eq_factorial n]
    have hcancel : (n : ℝ) ^ α * (n : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    simp only [show (α + 1) - 1 = α by ring, show (β + 1) - (α + β + 1) = -α by ring] at hn1 hn2
    have hG1n : 0 ≤ Real.Gamma ((n : ℝ) + (α + 1)) / Real.Gamma ((n : ℝ) + 1) :=
      div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
    have hG2n : 0 ≤ Real.Gamma ((n : ℝ) + (β + 1)) / Real.Gamma ((n : ℝ) + (α + β + 1)) :=
      div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
    have hprod_lo : c₁ * c₂ ≤ (Real.Gamma ((n : ℝ) + (α + 1)) / Real.Gamma ((n : ℝ) + 1)) *
        (Real.Gamma ((n : ℝ) + (β + 1)) / Real.Gamma ((n : ℝ) + (α + β + 1))) :=
      (mul_le_mul hn1.1 hn2.1 (mul_nonneg hc₂.le (Real.rpow_nonneg hn_pos.le _)) hG1n).trans_eq'
        (by rw [mul_mul_mul_comm, hcancel, mul_one])
    have hprod_hi : (Real.Gamma ((n : ℝ) + (α + 1)) / Real.Gamma ((n : ℝ) + 1)) *
        (Real.Gamma ((n : ℝ) + (β + 1)) / Real.Gamma ((n : ℝ) + (α + β + 1))) ≤ C₁ * C₂ :=
      (mul_le_mul hn1.2 hn2.2 hG2n (mul_nonneg hC₁.le (Real.rpow_nonneg hn_pos.le _))).trans_eq
        (by rw [mul_mul_mul_comm, hcancel, mul_one])
    have hpref_lo : 2 ^ (α + β + 1) / 3 * (n : ℝ)⁻¹ ≤
        2 ^ (α + β + 1) / (2 * (n : ℝ) + α + β + 1) := by
      rw [show (2 : ℝ) ^ (α + β + 1) / 3 * (n : ℝ)⁻¹ = 2 ^ (α + β + 1) / (3 * (n : ℝ)) by ring]
      exact div_le_div_of_nonneg_left h2pos.le hden_pos hden_hi
    have hpref_hi : 2 ^ (α + β + 1) / (2 * (n : ℝ) + α + β + 1) ≤ 2 ^ (α + β + 1) * (n : ℝ)⁻¹ :=
      by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left h2pos.le hn_pos hden_lo
    rw [show 2 ^ (α + β + 1) / (2 * (n : ℝ) + α + β + 1) *
        (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
          (Real.Gamma ((n : ℝ) + α + β + 1) * Real.Gamma ((n : ℝ) + 1))) =
        (2 ^ (α + β + 1) / (2 * (n : ℝ) + α + β + 1)) *
          ((Real.Gamma ((n : ℝ) + (α + 1)) / Real.Gamma ((n : ℝ) + 1)) *
            (Real.Gamma ((n : ℝ) + (β + 1)) / Real.Gamma ((n : ℝ) + (α + β + 1)))) by
      simp only [add_assoc]; ring]
    exact ⟨(mul_le_mul hpref_lo hprod_lo (by positivity)
        (div_nonneg h2pos.le hden_pos.le)).trans_eq' (by ring),
      (mul_le_mul hpref_hi hprod_hi (mul_nonneg hG1n hG2n) (by positivity)).trans_eq (by ring)⟩
  obtain ⟨c, C, hc, hC, hbound⟩ := exists_const_bounds_nat_of_eventually
    (fun n hn ↦ by
      rw [integral_jacobiPoly_sq hα hβ n (Or.inl (by omega))]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_pos (div_pos h2pos (by linarith)) (div_pos (mul_pos
        (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
        (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Nat.cast_pos.mpr n.factorial_pos))))
    (fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr (by omega))) hev
  exact ⟨c, C, hc, hC, fun n hn ↦ by simpa only [div_eq_mul_inv] using hbound n hn⟩

/-! ### Sonin energy extensions on `[-1, 1]` -/

/-- Degree-zero evaluation of `Polynomial.jacobiSoninEnergy`. -/
@[simp, grind =] theorem jacobiSoninEnergy_zero_deg (α β : ℝ) (x : ℝ) :
    jacobiSoninEnergy α β 0 x = 1 := by
  simp [jacobiSoninEnergy_def]

/-- Continuity of `Polynomial.jacobiSoninEnergy α β n` on `ℝ`. -/
theorem continuous_jacobiSoninEnergy (α β : ℝ) (n : ℕ) :
    Continuous (jacobiSoninEnergy α β n) := by
  have hfun : jacobiSoninEnergy α β n = fun x : ℝ ↦
      ((jacobiPoly ℝ α β n).eval x) ^ 2 +
        ((1 - x ^ 2) / ((n : ℝ) * ((n : ℝ) + α + β + 1))) *
          ((jacobiPoly ℝ α β n).derivative.eval x) ^ 2 :=
    _root_.funext fun x ↦ jacobiSoninEnergy_def α β n x
  rw [hfun]; fun_prop

/-- Antitonicity of `jacobiSoninEnergy α β n` on `[x₀, 1]` when
`(α - β) + (α + β + 1) * x ≤ 0`. -/
theorem antitoneOn_jacobiSoninEnergy_of_nonpos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n) {x₀ : ℝ} (hsign : ∀ x ∈ Ioo x₀ 1, (α - β) + (α + β + 1) * x ≤ 0) :
    AntitoneOn (jacobiSoninEnergy α β n) (Icc x₀ 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam : 0 < (n : ℝ) * ((n : ℝ) + α + β + 1) := by nlinarith
  refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ 1)
    (continuous_jacobiSoninEnergy α β n).continuousOn
    (fun x _ ↦
      (hasDerivAt_jacobiSoninEnergy hlam.ne' x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hasDerivAt_jacobiSoninEnergy hlam.ne' x).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by positivity) hlam.le)
        (by linarith [hsign x hx])

/-- Monotonicity of `jacobiSoninEnergy α β n` on `[x₀, 1]` when
`0 ≤ (α - β) + (α + β + 1) * x`. -/
theorem monotoneOn_jacobiSoninEnergy_of_nonneg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n) {x₀ : ℝ} (hsign : ∀ x ∈ Ioo x₀ 1, 0 ≤ (α - β) + (α + β + 1) * x) :
    MonotoneOn (jacobiSoninEnergy α β n) (Icc x₀ 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam : 0 < (n : ℝ) * ((n : ℝ) + α + β + 1) := by nlinarith
  refine monotoneOn_of_deriv_nonneg (convex_Icc x₀ 1)
    (continuous_jacobiSoninEnergy α β n).continuousOn
    (fun x _ ↦
      (hasDerivAt_jacobiSoninEnergy hlam.ne' x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hasDerivAt_jacobiSoninEnergy hlam.ne' x).deriv]
      exact mul_nonneg (div_nonneg (by positivity) hlam.le) (by linarith [hsign x hx])

/-! ### Liouville transformation, ODE, and Liouville energy -/

/-- Liouville-transformed Jacobi function
`u(θ) = (sin (θ / 2)) ^ (α + 1 / 2) * (cos (θ / 2)) ^ (β + 1 / 2) * P_n^{(α, β)}(cos θ)`. -/
@[expose] def liouvilleJacobi (α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) *
    (jacobiPoly ℝ α β n).eval (Real.cos θ)

/-- Definitional unfolding of `Polynomial.liouvilleJacobi`. -/
theorem liouvilleJacobi_def (α β : ℝ) (n : ℕ) (θ : ℝ) :
    liouvilleJacobi α β n θ = Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) *
      (jacobiPoly ℝ α β n).eval (Real.cos θ) := rfl

/-- Degree-zero simplification of `Polynomial.liouvilleJacobi`. -/
@[simp, grind =] theorem liouvilleJacobi_zero_deg (α β : ℝ) (θ : ℝ) :
    liouvilleJacobi α β 0 θ = Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) := by
  simp [liouvilleJacobi_def]

/-- Liouville potential `Q` for `u'' + Q u = 0`. -/
@[expose] def jacobiLiouvilleQ (α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ((n : ℝ) + (α + β + 1) / 2) ^ 2 + (1 / 4 - α ^ 2) / (4 * Real.sin (θ / 2) ^ 2) +
    (1 / 4 - β ^ 2) / (4 * Real.cos (θ / 2) ^ 2)

/-- Definitional unfolding of `Polynomial.jacobiLiouvilleQ`. -/
theorem jacobiLiouvilleQ_def (α β : ℝ) (n : ℕ) (θ : ℝ) :
    jacobiLiouvilleQ α β n θ = ((n : ℝ) + (α + β + 1) / 2) ^ 2 +
      (1 / 4 - α ^ 2) / (4 * Real.sin (θ / 2) ^ 2) +
      (1 / 4 - β ^ 2) / (4 * Real.cos (θ / 2) ^ 2) := rfl

/-- Chebyshev-II specialization `(α, β) = (2⁻¹, 2⁻¹)` of `jacobiLiouvilleQ`. -/
@[simp, grind =] theorem jacobiLiouvilleQ_half_half (n : ℕ) (θ : ℝ) :
    jacobiLiouvilleQ 2⁻¹ 2⁻¹ n θ = ((n : ℝ) + 1) ^ 2 := by
  rw [jacobiLiouvilleQ_def]; norm_num

/-- Liouville-Sonin energy `E(θ) = u(θ)^2 + (deriv u θ)^2 / Q(θ)`. -/
@[expose] def jacobiLiouvilleEnergy (α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  liouvilleJacobi α β n θ ^ 2 + deriv (liouvilleJacobi α β n) θ ^ 2 / jacobiLiouvilleQ α β n θ

/-- Definitional unfolding of `Polynomial.jacobiLiouvilleEnergy`. -/
theorem jacobiLiouvilleEnergy_def (α β : ℝ) (n : ℕ) (θ : ℝ) :
    jacobiLiouvilleEnergy α β n θ = liouvilleJacobi α β n θ ^ 2 +
      deriv (liouvilleJacobi α β n) θ ^ 2 / jacobiLiouvilleQ α β n θ := rfl

/-- Pointwise bound `u(θ)^2 ≤ E(θ)` whenever `0 ≤ jacobiLiouvilleQ α β n θ`. -/
theorem sq_liouvilleJacobi_le_energy {α β : ℝ} {n : ℕ} {θ : ℝ}
    (hQ : 0 ≤ jacobiLiouvilleQ α β n θ) :
    liouvilleJacobi α β n θ ^ 2 ≤ jacobiLiouvilleEnergy α β n θ := by
  rw [jacobiLiouvilleEnergy_def]
  linarith [div_nonneg (sq_nonneg (deriv (liouvilleJacobi α β n) θ)) hQ]

/-- Nonnegativity of `jacobiLiouvilleEnergy` whenever `0 ≤ jacobiLiouvilleQ`. -/
theorem nonneg_jacobiLiouvilleEnergy {α β : ℝ} {n : ℕ} {θ : ℝ}
    (hQ : 0 ≤ jacobiLiouvilleQ α β n θ) : 0 ≤ jacobiLiouvilleEnergy α β n θ :=
  (sq_nonneg _).trans (sq_liouvilleJacobi_le_energy hQ)

private lemma sin_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])

private lemma cos_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

private lemma hasDerivAt_sin_half (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (t / 2)) (Real.cos (θ / 2) / 2) θ := by
  have h := (Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
  simpa [Function.comp_def, div_eq_mul_inv] using
    h.congr_deriv (by simp [div_eq_mul_inv, mul_comm])

private lemma hasDerivAt_cos_half (θ : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (t / 2)) (-Real.sin (θ / 2) / 2) θ := by
  have h := (Real.hasDerivAt_cos (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
  simpa [Function.comp_def, div_eq_mul_inv] using
    h.congr_deriv (by simp [div_eq_mul_inv, mul_comm])

private lemma hasDerivAt_sin_half_rpow {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (p : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (t / 2) ^ p)
      ((p / 2) * Real.sin (θ / 2) ^ (p - 1) * Real.cos (θ / 2)) θ := by
  have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (sin_half_pos_of_mem_Ioo hθ).ne')).comp
    θ (hasDerivAt_sin_half θ)
  simp only [Function.comp_def] at h; exact h.congr_deriv (by ring)

private lemma hasDerivAt_cos_half_rpow {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (p : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (t / 2) ^ p)
      (-(p / 2) * Real.cos (θ / 2) ^ (p - 1) * Real.sin (θ / 2)) θ := by
  have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (cos_half_pos_of_mem_Ioo hθ).ne')).comp
    θ (hasDerivAt_cos_half θ)
  simp only [Function.comp_def] at h; exact h.congr_deriv (by ring)

private lemma hasDerivAt_poly_cos (P : ℝ[X]) (θ : ℝ) :
    HasDerivAt (fun t ↦ P.eval (Real.cos t))
      (-(2 * Real.sin (θ / 2) * Real.cos (θ / 2)) * P.derivative.eval (Real.cos θ)) θ := by
  have h := (P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  simp only [Function.comp_def] at h; refine h.congr_deriv ?_
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  rw [hsin]; ring

private noncomputable def liouvilleJacobiDerivExpr (α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sin (θ / 2) ^ (α - 1 / 2) * Real.cos (θ / 2) ^ (β - 1 / 2) *
    (((2 * α + 1) / 4 * Real.cos (θ / 2) ^ 2 - (2 * β + 1) / 4 * Real.sin (θ / 2) ^ 2) *
        (jacobiPoly ℝ α β n).eval (Real.cos θ) -
      2 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 *
        (jacobiPoly ℝ α β n).derivative.eval (Real.cos θ))

/-- Explicit first derivative of `liouvilleJacobi α β n` at any `θ ∈ (0, π)`. -/
theorem hasDerivAt_liouvilleJacobi (α β : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (liouvilleJacobi α β n)
      (Real.sin (θ / 2) ^ (α - 1 / 2) * Real.cos (θ / 2) ^ (β - 1 / 2) *
        (((2 * α + 1) / 4 * Real.cos (θ / 2) ^ 2 - (2 * β + 1) / 4 * Real.sin (θ / 2) ^ 2) *
            (jacobiPoly ℝ α β n).eval (Real.cos θ) -
          2 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 *
            (jacobiPoly ℝ α β n).derivative.eval (Real.cos θ))) θ := by
  have hs_pos := sin_half_pos_of_mem_Ioo hθ; have hc_pos := cos_half_pos_of_mem_Ioo hθ
  have hprod := ((hasDerivAt_sin_half_rpow hθ (α + 1 / 2)).mul
    (hasDerivAt_cos_half_rpow hθ (β + 1 / 2))).mul (hasDerivAt_poly_cos (jacobiPoly ℝ α β n) θ)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [show α + 1 / 2 - 1 = α - 1 / 2 by ring, show β + 1 / 2 - 1 = β - 1 / 2 by ring,
    show Real.sin (θ / 2) ^ (α + 1 / 2) = Real.sin (θ / 2) ^ (α - 1 / 2) * Real.sin (θ / 2) by
      rw [show α + 1 / 2 = (α - 1 / 2) + 1 by ring, Real.rpow_add_one hs_pos.ne'],
    show Real.cos (θ / 2) ^ (β + 1 / 2) = Real.cos (θ / 2) ^ (β - 1 / 2) * Real.cos (θ / 2) by
      rw [show β + 1 / 2 = (β - 1 / 2) + 1 by ring, Real.rpow_add_one hc_pos.ne']]
  ring

private lemma deriv_liouvilleJacobi_eq_on_Ioo (α β : ℝ) (n : ℕ) :
    EqOn (deriv (liouvilleJacobi α β n)) (liouvilleJacobiDerivExpr α β n) (Ioo 0 Real.pi) :=
  fun _ hθ ↦ (hasDerivAt_liouvilleJacobi α β n hθ).deriv

private lemma continuousOn_liouvilleJacobiDerivExpr (α β : ℝ) (n : ℕ) :
    ContinuousOn (liouvilleJacobiDerivExpr α β n) (Ioo 0 Real.pi) := by
  unfold liouvilleJacobiDerivExpr
  exact ((ContinuousOn.rpow (by fun_prop) continuousOn_const
      (fun _ hθ ↦ Or.inl (sin_half_pos_of_mem_Ioo hθ).ne')).mul
    (ContinuousOn.rpow (by fun_prop) continuousOn_const
      (fun _ hθ ↦ Or.inl (cos_half_pos_of_mem_Ioo hθ).ne'))).mul (by fun_prop)

private lemma hasDerivAt_liouvilleJacobiDerivExpr (α β : ℝ) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (liouvilleJacobiDerivExpr α β n)
      (-(jacobiLiouvilleQ α β n θ * liouvilleJacobi α β n θ)) θ := by
  set P := jacobiPoly ℝ α β n; set s := Real.sin (θ / 2); set c := Real.cos (θ / 2)
  have hs_pos := sin_half_pos_of_mem_Ioo hθ; have hc_pos := cos_half_pos_of_mem_Ioo hθ
  have hc2 : HasDerivAt (fun t ↦ Real.cos (t / 2) ^ 2) (-c * s) θ :=
    ((hasDerivAt_cos_half θ).pow 2).congr_deriv (by dsimp [s, c]; simp; ring)
  have hs2 : HasDerivAt (fun t ↦ Real.sin (t / 2) ^ 2) (s * c) θ :=
    ((hasDerivAt_sin_half θ).pow 2).congr_deriv (by dsimp [s, c]; simp; ring)
  have hA := ((hc2.const_mul ((2 * α + 1) / 4)).sub (hs2.const_mul ((2 * β + 1) / 4))).mul
    (hasDerivAt_poly_cos P θ)
  have hB := ((hs2.const_mul 2).mul hc2).mul (hasDerivAt_poly_cos P.derivative θ)
  have hw := (hasDerivAt_sin_half_rpow hθ (α - 1 / 2)).mul (hasDerivAt_cos_half_rpow hθ (β - 1 / 2))
  refine ((hw.mul (hA.sub hB)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  have hsc_id : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have hc_sq : c ^ 2 = 1 - s ^ 2 := by linarith [hsc_id]
  have hcos_id : Real.cos θ = 1 - 2 * s ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
    dsimp [s, c] at h ⊢; linarith [hsc_id]
  have hode : (1 - (Real.cos θ) ^ 2) * P.derivative.derivative.eval (Real.cos θ) +
      ((β - α) - (α + β + 2) * Real.cos θ) * P.derivative.eval (Real.cos θ) +
      (n : ℝ) * ((n : ℝ) + α + β + 1) * P.eval (Real.cos θ) = 0 := by
    simpa [P, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat] using
      congrArg (eval (Real.cos θ)) (jacobiPoly_ode ℝ α β n)
  have hP'' : P.derivative.derivative.eval (Real.cos θ) =
      (-((β - α) - (α + β + 2) * (1 - 2 * s ^ 2)) * P.derivative.eval (Real.cos θ) -
        (n : ℝ) * ((n : ℝ) + α + β + 1) * P.eval (Real.cos θ)) / (4 * s ^ 2 * c ^ 2) := by
    rw [eq_div_iff (by positivity : 4 * s ^ 2 * c ^ 2 ≠ 0), ← hcos_id,
      show 4 * s ^ 2 * c ^ 2 = 1 - Real.cos θ ^ 2 by rw [hcos_id, hc_sq]; ring]
    linarith [hode]
  rw [show α - 1 / 2 - 1 = α - 3 / 2 by ring, show β - 1 / 2 - 1 = β - 3 / 2 by ring,
    jacobiLiouvilleQ_def, liouvilleJacobi_def]
  change _ = -((((n : ℝ) + (α + β + 1) / 2) ^ 2 + (1 / 4 - α ^ 2) / (4 * s ^ 2) +
      (1 / 4 - β ^ 2) / (4 * c ^ 2)) * (s ^ (α + 1 / 2) * c ^ (β + 1 / 2) * P.eval (Real.cos θ)))
  rw [show Real.sin (θ / 2) = s from rfl, show Real.cos (θ / 2) = c from rfl,
    show s ^ (α - 1 / 2) = s ^ (α - 3 / 2) * s by
      rw [show α - 1 / 2 = (α - 3 / 2) + 1 by ring, Real.rpow_add_one hs_pos.ne'],
    show c ^ (β - 1 / 2) = c ^ (β - 3 / 2) * c by
      rw [show β - 1 / 2 = (β - 3 / 2) + 1 by ring, Real.rpow_add_one hc_pos.ne'],
    show s ^ (α + 1 / 2) = s ^ (α - 3 / 2) * s ^ 2 by
      rw [show α + 1 / 2 = (α - 3 / 2) + 2 by ring, Real.rpow_add hs_pos, Real.rpow_two],
    show c ^ (β + 1 / 2) = c ^ (β - 3 / 2) * c ^ 2 by
      rw [show β + 1 / 2 = (β - 3 / 2) + 2 by ring, Real.rpow_add hc_pos, Real.rpow_two], hP'']
  have hs_canc : (1 / 4 - α ^ 2) / (4 * s ^ 2) * s ^ 2 = (1 / 4 - α ^ 2) / 4 := by
    calc _ = ((1 / 4 - α ^ 2) / 4) * (s ^ 2 / s ^ 2) := by ring
      _ = (1 / 4 - α ^ 2) / 4 := by rw [div_self (sq_pos_of_pos hs_pos).ne', mul_one]
  have hc_canc : (1 / 4 - β ^ 2) / (4 * c ^ 2) * c ^ 2 = (1 / 4 - β ^ 2) / 4 := by
    calc _ = ((1 / 4 - β ^ 2) / 4) * (c ^ 2 / c ^ 2) := by ring
      _ = (1 / 4 - β ^ 2) / 4 := by rw [div_self (sq_pos_of_pos hc_pos).ne', mul_one]
  have hRHS : -((((n : ℝ) + (α + β + 1) / 2) ^ 2 + (1 / 4 - α ^ 2) / (4 * s ^ 2) +
      (1 / 4 - β ^ 2) / (4 * c ^ 2)) *
      ((s ^ (α - 3 / 2) * s ^ 2) * (c ^ (β - 3 / 2) * c ^ 2) * P.eval (Real.cos θ))) =
      s ^ (α - 3 / 2) * c ^ (β - 3 / 2) * (-(((n : ℝ) + (α + β + 1) / 2) ^ 2 * s ^ 2 * c ^ 2 +
        (1 / 4 - α ^ 2) / 4 * c ^ 2 + (1 / 4 - β ^ 2) / 4 * s ^ 2) * P.eval (Real.cos θ)) := by
    rw [add_mul, add_mul, show (1 / 4 - α ^ 2) / (4 * s ^ 2) *
        (s ^ (α - 3 / 2) * s ^ 2 * (c ^ (β - 3 / 2) * c ^ 2) * P.eval (Real.cos θ)) =
        s ^ (α - 3 / 2) * c ^ (β - 3 / 2) *
          (((1 / 4 - α ^ 2) / (4 * s ^ 2) * s ^ 2) * c ^ 2 * P.eval (Real.cos θ)) by ring,
      show (1 / 4 - β ^ 2) / (4 * c ^ 2) *
        (s ^ (α - 3 / 2) * s ^ 2 * (c ^ (β - 3 / 2) * c ^ 2) * P.eval (Real.cos θ)) =
        s ^ (α - 3 / 2) * c ^ (β - 3 / 2) *
          (((1 / 4 - β ^ 2) / (4 * c ^ 2) * c ^ 2) * s ^ 2 * P.eval (Real.cos θ)) by ring,
      hs_canc, hc_canc]
    ring
  rw [hRHS]; field_simp [hs_pos.ne', hc_pos.ne']; rw [hc_sq]; ring

/-- Second derivative of `liouvilleJacobi α β n` at `θ ∈ (0, π)`. -/
theorem hasDerivAt_deriv_liouvilleJacobi (α β : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (deriv (liouvilleJacobi α β n))
      (-(jacobiLiouvilleQ α β n θ * liouvilleJacobi α β n θ)) θ :=
  (hasDerivAt_liouvilleJacobiDerivExpr α β n hθ).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθ) fun _ ht ↦
      deriv_liouvilleJacobi_eq_on_Ioo α β n ht)

/-- **Liouville normal-form Jacobi ODE** on `(0, π)`: `u''(θ) + Q(θ) * u(θ) = 0`. -/
theorem liouvilleJacobi_ode (α β : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    deriv (deriv (liouvilleJacobi α β n)) θ +
      jacobiLiouvilleQ α β n θ * liouvilleJacobi α β n θ = 0 := by
  rw [(hasDerivAt_deriv_liouvilleJacobi α β n hθ).deriv]; ring

/-- Explicit derivative of the Liouville potential `jacobiLiouvilleQ α β n` on `(0, π)`. -/
theorem hasDerivAt_jacobiLiouvilleQ (α β : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (jacobiLiouvilleQ α β n)
      (-((1 / 4 - α ^ 2) / 4) * Real.cos (θ / 2) / Real.sin (θ / 2) ^ 3 +
        ((1 / 4 - β ^ 2) / 4) * Real.sin (θ / 2) / Real.cos (θ / 2) ^ 3) θ := by
  have hs0 := (sin_half_pos_of_mem_Ioo hθ).ne'; have hc0 := (cos_half_pos_of_mem_Ioo hθ).ne'
  have hs2 : HasDerivAt (fun t ↦ 4 * Real.sin (t / 2) ^ 2)
      (4 * Real.sin (θ / 2) * Real.cos (θ / 2)) θ :=
    (((hasDerivAt_sin_half θ).pow 2).const_mul 4).congr_deriv (by simp; ring)
  have hc2 : HasDerivAt (fun t ↦ 4 * Real.cos (t / 2) ^ 2)
      (-4 * Real.cos (θ / 2) * Real.sin (θ / 2)) θ :=
    (((hasDerivAt_cos_half θ).pow 2).const_mul 4).congr_deriv (by simp; ring)
  have htot := ((hasDerivAt_const θ (((n : ℝ) + (α + β + 1) / 2) ^ 2)).add
    ((hs2.inv (by positivity)).const_mul (1 / 4 - α ^ 2))).add
    ((hc2.inv (by positivity)).const_mul (1 / 4 - β ^ 2))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp only [Pi.add_apply, Pi.inv_apply, jacobiLiouvilleQ_def, div_eq_mul_inv])).congr_deriv ?_
  field_simp [hs0, hc0]; ring

private lemma continuousOn_deriv_jacobiLiouvilleQ (α β : ℝ) (n : ℕ) :
    ContinuousOn (deriv (jacobiLiouvilleQ α β n)) (Ioo 0 Real.pi) :=
  ContinuousOn.congr ((ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun θ hθ ↦ pow_ne_zero 3 (sin_half_pos_of_mem_Ioo hθ).ne')).add
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun θ hθ ↦ pow_ne_zero 3 (cos_half_pos_of_mem_Ioo hθ).ne')))
    (fun θ hθ ↦ (hasDerivAt_jacobiLiouvilleQ α β n hθ).deriv)

/-- Exact derivative of `jacobiLiouvilleEnergy` at any `θ ∈ (0, π)` where `Q(θ) ≠ 0`. -/
theorem hasDerivAt_jacobiLiouvilleEnergy (α β : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hQ : jacobiLiouvilleQ α β n θ ≠ 0) :
    HasDerivAt (jacobiLiouvilleEnergy α β n)
      (-(deriv (jacobiLiouvilleQ α β n) θ / jacobiLiouvilleQ α β n θ ^ 2) *
        deriv (liouvilleJacobi α β n) θ ^ 2) θ := by
  have hu := (hasDerivAt_liouvilleJacobi α β n hθ).differentiableAt.hasDerivAt
  have hu' := hasDerivAt_deriv_liouvilleJacobi α β n hθ
  have hQd := (hasDerivAt_jacobiLiouvilleQ α β n hθ).differentiableAt.hasDerivAt
  refine (((hu.pow 2).add ((hu'.pow 2).div hQd hQ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [Pi.pow_apply]; field_simp [hQ]; ring

private lemma continuousOn_jacobiLiouvilleEnergy {α β : ℝ} {n : ℕ} {a b : ℝ}
    (hab : Icc a b ⊆ Ioo 0 Real.pi) (hQ : ∀ θ ∈ Icc a b, jacobiLiouvilleQ α β n θ ≠ 0) :
    ContinuousOn (jacobiLiouvilleEnergy α β n) (Icc a b) := by
  have huc : ContinuousOn (liouvilleJacobi α β n) (Icc a b) := fun θ hθ ↦
    (hasDerivAt_liouvilleJacobi α β n (hab hθ)).continuousAt.continuousWithinAt
  have hu'c : ContinuousOn (deriv (liouvilleJacobi α β n)) (Icc a b) :=
    ((continuousOn_liouvilleJacobiDerivExpr α β n).congr
      (deriv_liouvilleJacobi_eq_on_Ioo α β n)).mono hab
  have hQc : ContinuousOn (jacobiLiouvilleQ α β n) (Icc a b) := fun θ hθ ↦
    (hasDerivAt_jacobiLiouvilleQ α β n (hab hθ)).continuousAt.continuousWithinAt
  exact (huc.pow 2).add ((hu'c.pow 2).div hQc hQ)

/-! ### Grönwall propagation, smooth-bump IBP, and uniform energy bound -/

private lemma jacobiLiouvilleEnergy_gronwall_of_le {α β : ℝ} {n : ℕ} {a b M : ℝ}
    (ha : 0 < a) (hb : b < Real.pi) (hQ : ∀ θ ∈ Icc a b, 0 < jacobiLiouvilleQ α β n θ)
    (hM : ∫ θ in a..b, |deriv (jacobiLiouvilleQ α β n) θ| / jacobiLiouvilleQ α β n θ ≤ M)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    Real.exp (-M) * jacobiLiouvilleEnergy α β n s ≤ jacobiLiouvilleEnergy α β n t ∧
      Real.exp (-M) * jacobiLiouvilleEnergy α β n t ≤ jacobiLiouvilleEnergy α β n s := by
  have hab_sub : Icc a b ⊆ Ioo 0 Real.pi := fun θ hθ ↦ ⟨ha.trans_le hθ.1, hθ.2.trans_lt hb⟩
  have hE_cont := continuousOn_jacobiLiouvilleEnergy hab_sub (fun θ hθ ↦ (hQ θ hθ).ne')
  set k : ℝ → ℝ := fun θ ↦ |deriv (jacobiLiouvilleQ α β n) θ| / jacobiLiouvilleQ α β n θ
  have hk_nn : ∀ θ ∈ Icc a b, 0 ≤ k θ := fun θ hθ ↦ div_nonneg (abs_nonneg _) (hQ θ hθ).le
  have hk_cont : ContinuousOn k (Icc a b) := ((continuousOn_deriv_jacobiLiouvilleQ α β n).mono
    hab_sub).abs.div (fun θ hθ ↦ (hasDerivAt_jacobiLiouvilleQ α β n (hab_sub hθ)).continuousAt
      |>.continuousWithinAt) fun θ hθ ↦ (hQ θ hθ).ne'
  have hab_le : a ≤ b := hs.1.trans (hst.trans ht.2)
  have hk_int := hk_cont.intervalIntegrable_of_Icc (μ := volume) hab_le
  let K : ℝ → ℝ := fun θ ↦ ∫ u in a..θ, k u
  have hK_cont : ContinuousOn K (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (f := k) (μ := volume)
      (a := a) (b := b) ((uIcc_of_le hab_le).symm ▸ hk_cont.integrableOn_Icc)
    rwa [uIcc_of_le hab_le] at h
  have hK_deriv : ∀ θ ∈ Ioo a b, HasDerivAt K (k θ) θ := fun θ hθ ↦
    intervalIntegral.integral_hasDerivAt_right (hk_int.mono_set (by
      rw [uIcc_of_le hab_le, uIcc_of_le hθ.1.le]; exact Icc_subset_Icc_right hθ.2.le))
      ((hk_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo θ hθ)
      ((hk_cont θ (Ioo_subset_Icc_self hθ)).continuousAt (Icc_mem_nhds hθ.1 hθ.2))
  have hE_bound : ∀ θ ∈ Ioo a b,
      |deriv (jacobiLiouvilleEnergy α β n) θ| ≤ k θ * jacobiLiouvilleEnergy α β n θ := fun θ hθ ↦ by
    have hθI := Ioo_subset_Icc_self hθ
    rw [(hasDerivAt_jacobiLiouvilleEnergy α β n (hab_sub hθI) (hQ θ hθI).ne').deriv,
      abs_mul, abs_neg, abs_div, abs_sq, abs_sq]
    have hdiv : deriv (liouvilleJacobi α β n) θ ^ 2 / jacobiLiouvilleQ α β n θ ≤
        jacobiLiouvilleEnergy α β n θ := by
      rw [jacobiLiouvilleEnergy_def]; linarith [sq_nonneg (liouvilleJacobi α β n θ)]
    exact (mul_le_mul_of_nonneg_left hdiv (hk_nn θ hθI)).trans_eq' (by dsimp [k]; ring)
  have hK_diff : K t - K s ≤ M := by
    have h1 : IntervalIntegrable k volume a s := hk_int.mono_set
      (by rw [uIcc_of_le hab_le, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    have h2 : IntervalIntegrable k volume s t := hk_int.mono_set
      (by rw [uIcc_of_le hab_le, uIcc_of_le hst]; exact Icc_subset_Icc hs.1 ht.2)
    have hsum := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hsub : ∫ u in s..t, k u ≤ M := (intervalIntegral.integral_mono_interval hs.1 hst ht.2
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact hk_nn u (Ioc_subset_Icc_self hu)) hk_int).trans hM
    dsimp [K]; linarith
  have hexp_le : Real.exp (-M) ≤ Real.exp (-(K t - K s)) := Real.exp_le_exp.mpr (by linarith)
  have hh_mono : MonotoneOn (fun θ ↦ jacobiLiouvilleEnergy α β n θ * Real.exp (K θ)) (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (hE_cont.mul (Real.continuous_exp.comp_continuousOn hK_cont))
      (fun θ hθ ↦ by
        rw [interior_Icc] at hθ; have hθI := Ioo_subset_Icc_self hθ
        exact ((hasDerivAt_jacobiLiouvilleEnergy α β n (hab_sub hθI)
          (hQ θ hθI).ne').differentiableAt.mul
          (hK_deriv θ hθ).differentiableAt.exp).differentiableWithinAt)
      (fun θ hθ ↦ by
        rw [interior_Icc] at hθ; have hθI := Ioo_subset_Icc_self hθ
        have hdE := hasDerivAt_jacobiLiouvilleEnergy α β n (hab_sub hθI) (hQ θ hθI).ne'
        have hd1 : HasDerivAt (fun θ ↦ jacobiLiouvilleEnergy α β n θ * Real.exp (K θ)) _ θ :=
          (hdE.mul (hK_deriv θ hθ).exp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        rw [hd1.deriv, ← hdE.deriv]; have hlo := (abs_le.mp (hE_bound θ hθ)).1
        nlinarith [Real.exp_pos (K θ)])
  have hg_anti : AntitoneOn (fun θ ↦ jacobiLiouvilleEnergy α β n θ * Real.exp (-K θ)) (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (hE_cont.mul (Real.continuous_exp.comp_continuousOn hK_cont.neg))
      (fun θ hθ ↦ by
        rw [interior_Icc] at hθ; have hθI := Ioo_subset_Icc_self hθ
        exact ((hasDerivAt_jacobiLiouvilleEnergy α β n (hab_sub hθI)
          (hQ θ hθI).ne').differentiableAt.mul
          (hK_deriv θ hθ).neg.differentiableAt.exp).differentiableWithinAt)
      (fun θ hθ ↦ by
        rw [interior_Icc] at hθ; have hθI := Ioo_subset_Icc_self hθ
        have hdE := hasDerivAt_jacobiLiouvilleEnergy α β n (hab_sub hθI) (hQ θ hθI).ne'
        have hd2 : HasDerivAt (fun θ ↦ jacobiLiouvilleEnergy α β n θ * Real.exp (-K θ)) _ θ :=
          (hdE.mul (hK_deriv θ hθ).neg.exp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        rw [hd2.deriv, ← hdE.deriv]; simp only [Pi.neg_apply]
        have hhi := (abs_le.mp (hE_bound θ hθ)).2
        nlinarith [Real.exp_pos (-K θ)])
  refine ⟨?_, ?_⟩
  · calc _ ≤ Real.exp (-(K t - K s)) * jacobiLiouvilleEnergy α β n s :=
          mul_le_mul_of_nonneg_right hexp_le (nonneg_jacobiLiouvilleEnergy (hQ s hs).le)
      _ = (jacobiLiouvilleEnergy α β n s * Real.exp (K s)) * Real.exp (-K t) := by
          rw [neg_sub, Real.exp_sub, Real.exp_neg]; ring
      _ ≤ (jacobiLiouvilleEnergy α β n t * Real.exp (K t)) * Real.exp (-K t) :=
          mul_le_mul_of_nonneg_right (hh_mono hs ht hst) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · calc _ ≤ Real.exp (-(K t - K s)) * jacobiLiouvilleEnergy α β n t :=
          mul_le_mul_of_nonneg_right hexp_le (nonneg_jacobiLiouvilleEnergy (hQ t ht).le)
      _ = (jacobiLiouvilleEnergy α β n t * Real.exp (-K t)) * Real.exp (K s) := by
          rw [neg_sub, Real.exp_sub, Real.exp_neg]; ring
      _ ≤ (jacobiLiouvilleEnergy α β n s * Real.exp (-K s)) * Real.exp (K s) :=
          mul_le_mul_of_nonneg_right (hg_anti hs ht hst) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- **Two-sided Grönwall energy ratio bound** on `[a, b] ⊆ (0, π)` where `0 < Q`:
if `∫ θ in a..b, |Q'(θ)| / Q(θ) ≤ M`, then `exp (-M) * E(θ₁) ≤ E(θ₂)` for all `θ₁, θ₂ ∈ [a, b]`.
-/
theorem jacobiLiouvilleEnergy_gronwall {α β : ℝ} {n : ℕ} {a b M : ℝ}
    (ha : 0 < a) (hb : b < Real.pi) (hQ : ∀ θ ∈ Icc a b, 0 < jacobiLiouvilleQ α β n θ)
    (hM : ∫ θ in a..b, |deriv (jacobiLiouvilleQ α β n) θ| / jacobiLiouvilleQ α β n θ ≤ M)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Icc a b) (hθ₂ : θ₂ ∈ Icc a b) :
    Real.exp (-M) * jacobiLiouvilleEnergy α β n θ₁ ≤ jacobiLiouvilleEnergy α β n θ₂ := by
  rcases le_total θ₁ θ₂ with h12 | h21
  · exact (jacobiLiouvilleEnergy_gronwall_of_le ha hb hQ hM hθ₁ hθ₂ h12).1
  · exact (jacobiLiouvilleEnergy_gronwall_of_le ha hb hQ hM hθ₂ hθ₁ h21).2

private lemma sin_half_ge_div_pi {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    θ / Real.pi ≤ Real.sin (θ / 2) := by
  calc θ / Real.pi = 2 / Real.pi * (θ / 2) := by field_simp [Real.pi_ne_zero]
    _ ≤ Real.sin (θ / 2) := Real.mul_le_sin (div_nonneg h0 zero_le_two) (by linarith)

private lemma cos_half_ge_sub_div_pi {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    (Real.pi - θ) / Real.pi ≤ Real.cos (θ / 2) := by
  have h := sin_half_ge_div_pi (sub_nonneg.mpr hpi) (by linarith)
  rwa [show (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 by ring, Real.sin_pi_div_two_sub] at h

private lemma integral_inv_cube_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ θ in a..b, (1 : ℝ) / θ ^ 3 ≤ 1 / (2 * a ^ 2) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ : ℝ ↦ -(1 / 2 : ℝ) / θ ^ 2) (f' := fun θ : ℝ ↦ (1 : ℝ) / θ ^ 3)
    (fun θ hθ ↦ by
      rw [uIcc_of_le hab] at hθ; have hθ0 : θ ≠ 0 := (ha.trans_le hθ.1).ne'
      have hd := ((hasDerivAt_pow 2 θ).inv (pow_ne_zero 2 hθ0)).const_mul (-(1 / 2 : ℝ))
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp [div_eq_mul_inv])).congr_deriv (by field_simp [hθ0]; ring))
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab (ContinuousOn.div continuousOn_const
      (by fun_prop) fun θ hθ ↦ pow_ne_zero 3 (ha.trans_le hθ.1).ne'))
  rw [hftc]; have hpos : 0 ≤ (1 / 2 : ℝ) / b ^ 2 := by positivity
  calc -(1 / 2 : ℝ) / b ^ 2 - -(1 / 2 : ℝ) / a ^ 2
      = 1 / (2 * a ^ 2) - (1 / 2 : ℝ) / b ^ 2 := by ring
    _ ≤ 1 / (2 * a ^ 2) := by linarith

/-- Quantitative lower bound for `Q` and uniform Grönwall integral bound on `[c / n, π - c / n]`.
-/
theorem exists_jacobiLiouvilleQ_lower_and_gronwall_bound (α β : ℝ) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      c / (n : ℝ) < Real.pi / 4 ∧
        (∀ θ ∈ Icc (c / (n : ℝ)) (Real.pi - c / (n : ℝ)),
          (n : ℝ) ^ 2 / 4 ≤ jacobiLiouvilleQ α β n θ) ∧
        (∀ θ ∈ Icc (Real.pi / 4) (3 * Real.pi / 4),
          jacobiLiouvilleQ α β n θ ≤ 3 * (n : ℝ) ^ 2) ∧
        (∫ θ in (c / (n : ℝ))..(Real.pi - c / (n : ℝ)),
          |deriv (jacobiLiouvilleQ α β n) θ| / jacobiLiouvilleQ α β n θ ≤ M) := by
  set A := |1 / 4 - α ^ 2| / 4; set B := |1 / 4 - β ^ 2| / 4; set S := A + B + 1
  have hS : 0 < S := by positivity
  set c := 4 * Real.pi * Real.sqrt S; set M := 2 * S * Real.pi ^ 3 / c ^ 2
  have hc : 0 < c := by positivity
  set N₀ := max 2 (⌈4 * |α + β + 1| + 4 * c / Real.pi + 4 * Real.sqrt S⌉₊ + 1)
  refine ⟨c, M, hc, by positivity, N₀, le_trans (by decide) (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN_ge : 4 * |α + β + 1| + 4 * c / Real.pi + 4 * Real.sqrt S + 1 ≤ (n : ℝ) := by
    have hle : (⌈4 * |α + β + 1| + 4 * c / Real.pi + 4 * Real.sqrt S⌉₊ + 1 : ℝ) ≤ n := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    linarith [Nat.le_ceil (4 * |α + β + 1| + 4 * c / Real.pi + 4 * Real.sqrt S)]
  have h4c_nn : 0 ≤ 4 * c / Real.pi := by positivity
  have h4cn : 4 * c / Real.pi < (n : ℝ) := by linarith [abs_nonneg (α + β + 1), Real.sqrt_nonneg S]
  have hcn_lt : c / (n : ℝ) < Real.pi / 4 := by
    rw [div_lt_div_iff₀ hn_pos (by positivity : (0 : ℝ) < 4)]
    have hmul := (div_lt_iff₀ Real.pi_pos).mp h4cn; linarith
  have hN_sq : (n : ℝ) ^ 2 / 2 ≤ ((n : ℝ) + (α + β + 1) / 2) ^ 2 ∧
      ((n : ℝ) + (α + β + 1) / 2) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by
    have habs := abs_le.mp (le_refl |α + β + 1|)
    have hlo : (7 / 8 : ℝ) * (n : ℝ) ≤ (n : ℝ) + (α + β + 1) / 2 := by linarith [Real.sqrt_nonneg S]
    have hhi : (n : ℝ) + (α + β + 1) / 2 ≤ (9 / 8 : ℝ) * (n : ℝ) := by linarith [Real.sqrt_nonneg S]
    have h0 : 0 ≤ (n : ℝ) + (α + β + 1) / 2 := by linarith
    exact ⟨by nlinarith [pow_le_pow_left₀ (by positivity) hlo 2],
      by nlinarith [pow_le_pow_left₀ h0 hhi 2]⟩
  have hc_sq : c ^ 2 = 16 * Real.pi ^ 2 * S := by
    dsimp [c]; rw [mul_pow, mul_pow, Real.sq_sqrt hS.le]; ring
  have hQ_lo : ∀ θ ∈ Icc (c / (n : ℝ)) (Real.pi - c / (n : ℝ)),
      (n : ℝ) ^ 2 / 4 ≤ jacobiLiouvilleQ α β n θ := fun θ hθ ↦ by
    have h0 : 0 ≤ θ := (div_pos hc hn_pos).le.trans hθ.1
    have hpi : θ ≤ Real.pi := hθ.2.trans (by linarith [div_pos hc hn_pos])
    have hs_ge := ((div_le_div_of_nonneg_right hθ.1 Real.pi_pos.le).trans'
      (by rw [div_div, mul_comm])).trans (sin_half_ge_div_pi h0 hpi)
    have hc_ge : c / (Real.pi * (n : ℝ)) ≤ Real.cos (θ / 2) :=
      ((div_le_div_of_nonneg_right (by linarith [hθ.2] : c / (n : ℝ) ≤ Real.pi - θ)
        Real.pi_pos.le).trans' (by rw [div_div, mul_comm])).trans (cos_half_ge_sub_div_pi h0 hpi)
    have hterm : ∀ (γ : ℝ) {s : ℝ}, c / (Real.pi * (n : ℝ)) ≤ s → |1 / 4 - γ ^ 2| / 4 ≤ S →
        -((n : ℝ) ^ 2 / 16) ≤ (1 / 4 - γ ^ 2) / (4 * s ^ 2) := fun γ s hs hγS ↦ by
      have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs
      have hsq : c ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) ≤ s ^ 2 := by
        simpa [div_pow, mul_pow] using pow_le_pow_left₀ (by positivity) hs 2
      have habs : |1 / 4 - γ ^ 2| / (4 * s ^ 2) ≤ (n : ℝ) ^ 2 / 16 :=
        calc _ = (|1 / 4 - γ ^ 2| / 4) / s ^ 2 := by ring
          _ ≤ S / (c ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2)) := div_le_div₀ hS.le hγS (by positivity) hsq
          _ = (n : ℝ) ^ 2 / 16 := by rw [hc_sq]; field_simp [Real.pi_ne_zero, hS.ne']
      have hdiv := div_le_div_of_nonneg_right (neg_le_abs (1 / 4 - γ ^ 2))
        (by positivity : 0 ≤ 4 * s ^ 2)
      rw [neg_div] at hdiv; linarith
    have hAS : A ≤ S := by dsimp [S, B]; linarith [abs_nonneg (1 / 4 - β ^ 2)]
    have hBS : B ≤ S := by dsimp [S, A]; linarith [abs_nonneg (1 / 4 - α ^ 2)]
    rw [jacobiLiouvilleQ_def]; linarith [hN_sq.1, hterm α hs_ge hAS, hterm β hc_ge hBS]
  have hQ_hi : ∀ θ ∈ Icc (Real.pi / 4) (3 * Real.pi / 4),
      jacobiLiouvilleQ α β n θ ≤ 3 * (n : ℝ) ^ 2 := fun θ hθ ↦ by
    have h0 : 0 ≤ θ := by linarith [hθ.1, Real.pi_pos]
    have hpi : θ ≤ Real.pi := by linarith [hθ.2, Real.pi_pos]
    have hs_ge := (by field_simp [Real.pi_ne_zero]; linarith [hθ.1] :
      (1 / 4 : ℝ) ≤ θ / Real.pi).trans (sin_half_ge_div_pi h0 hpi)
    have hc_ge := (by field_simp [Real.pi_ne_zero]; linarith [hθ.2] :
      (1 / 4 : ℝ) ≤ (Real.pi - θ) / Real.pi).trans (cos_half_ge_sub_div_pi h0 hpi)
    have hterm : ∀ (γ : ℝ) {s : ℝ}, (1 / 4 : ℝ) ≤ s →
        (1 / 4 - γ ^ 2) / (4 * s ^ 2) ≤ 4 * |1 / 4 - γ ^ 2| := fun γ s hs ↦ by
      have hs_sq : (1 / 16 : ℝ) ≤ s ^ 2 := by nlinarith
      calc (1 / 4 - γ ^ 2) / (4 * s ^ 2) ≤ |1 / 4 - γ ^ 2| / (4 * s ^ 2) :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |1 / 4 - γ ^ 2| / (4 * (1 / 16 : ℝ)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
        _ = 4 * |1 / 4 - γ ^ 2| := by ring
    have hS_le : 16 * S ≤ (n : ℝ) ^ 2 := by
      have h4S : 4 * Real.sqrt S ≤ (n : ℝ) := by linarith [abs_nonneg (α + β + 1)]
      have hsq := pow_le_pow_left₀ (by positivity) h4S 2; rw [mul_pow, Real.sq_sqrt hS.le] at hsq
      linarith
    rw [jacobiLiouvilleQ_def]; dsimp [S, A, B] at hS_le
    linarith [hN_sq.2, hterm α hs_ge, hterm β hc_ge]
  refine ⟨hcn_lt, hQ_lo, hQ_hi, ?_⟩
  set a := c / (n : ℝ); set b := Real.pi - c / (n : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; linarith [Real.pi_pos]
  have ha0 : 0 < a := div_pos hc hn_pos; have hbπ : b < Real.pi := by dsimp [b]; linarith
  have hsub : Icc a b ⊆ Ioo 0 Real.pi := fun θ hθ ↦ ⟨ha0.trans_le hθ.1, hθ.2.trans_lt hbπ⟩
  have hk_int : IntervalIntegrable (fun θ ↦ |deriv (jacobiLiouvilleQ α β n) θ| /
      jacobiLiouvilleQ α β n θ) volume a b :=
    (((continuousOn_deriv_jacobiLiouvilleQ α β n).mono hsub).abs.div
      (fun θ hθ ↦ (hasDerivAt_jacobiLiouvilleQ α β n (hsub hθ)).continuousAt.continuousWithinAt)
      fun θ hθ ↦ ne_of_gt (lt_of_lt_of_le (by positivity) (hQ_lo θ hθ))).intervalIntegrable_of_Icc
      (μ := volume) hab
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ (4 * A * Real.pi ^ 3 / (n : ℝ) ^ 2) * (1 / θ ^ 3))
      volume a b := (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab (ContinuousOn.div
      continuousOn_const (by fun_prop)
      fun θ hθ ↦ pow_ne_zero 3 (ha0.trans_le hθ.1).ne')).const_mul _
  have hint2 : IntervalIntegrable
      (fun θ : ℝ ↦ (4 * B * Real.pi ^ 3 / (n : ℝ) ^ 2) * (1 / (Real.pi - θ) ^ 3)) volume a b :=
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab (ContinuousOn.div continuousOn_const
      (by fun_prop) fun θ hθ ↦ pow_ne_zero 3 (sub_pos.mpr (hθ.2.trans_lt hbπ)).ne')).const_mul _
  have hmono : ∫ θ in a..b, |deriv (jacobiLiouvilleQ α β n) θ| / jacobiLiouvilleQ α β n θ ≤
      ∫ θ in a..b, ((4 * A * Real.pi ^ 3 / (n : ℝ) ^ 2) * (1 / θ ^ 3) +
        (4 * B * Real.pi ^ 3 / (n : ℝ) ^ 2) * (1 / (Real.pi - θ) ^ 3)) := by
    refine intervalIntegral.integral_mono_on hab hk_int (hint1.add hint2) fun θ hθ ↦ ?_
    have hθI := hsub hθ; have hθ0 := hθI.1; have hπθ := sub_pos.mpr hθI.2
    rw [(hasDerivAt_jacobiLiouvilleQ α β n hθI).deriv]
    have hcube : ∀ (γ : ℝ) {s t : ℝ} (f : ℝ), 0 < t → t ≤ s → |f| ≤ 1 →
        |(1 / 4 - γ ^ 2) / 4 * f / s ^ 3| ≤ (|1 / 4 - γ ^ 2| / 4) / t ^ 3 := by
      intro γ s t f ht hts hf; rw [abs_div, abs_mul, abs_of_pos (pow_pos (ht.trans_le hts) 3)]
      have hnum : |(1 / 4 - γ ^ 2) / 4| * |f| ≤ (|1 / 4 - γ ^ 2| / 4) * 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul_of_nonneg_left hf (by positivity)
      exact (div_le_div₀ (by positivity) hnum (pow_pos ht 3)
        (pow_le_pow_left₀ ht.le hts 3)).trans_eq (by ring)
    have h1 : |-((1 / 4 - α ^ 2) / 4) * Real.cos (θ / 2) / Real.sin (θ / 2) ^ 3| ≤
        A * Real.pi ^ 3 / θ ^ 3 := by
      rw [neg_mul, neg_div, abs_neg]
      exact (hcube α (Real.cos (θ / 2)) (div_pos hθ0 Real.pi_pos)
        (sin_half_ge_div_pi hθ0.le hθI.2.le) (Real.abs_cos_le_one _)).trans_eq
        (by dsimp [A]; field_simp [Real.pi_ne_zero])
    have h2 : |(1 / 4 - β ^ 2) / 4 * Real.sin (θ / 2) / Real.cos (θ / 2) ^ 3| ≤
        B * Real.pi ^ 3 / (Real.pi - θ) ^ 3 :=
      (hcube β (Real.sin (θ / 2)) (div_pos hπθ Real.pi_pos)
        (cos_half_ge_sub_div_pi hθ0.le hθI.2.le) (Real.abs_sin_le_one _)).trans_eq
        (by dsimp [B]; field_simp [Real.pi_ne_zero])
    have hAB_nn : 0 ≤ A * Real.pi ^ 3 / θ ^ 3 + B * Real.pi ^ 3 / (Real.pi - θ) ^ 3 := by
      have hA0 : 0 ≤ A := by dsimp [A]; positivity
      have hB0 : 0 ≤ B := by dsimp [B]; positivity
      positivity
    calc _ ≤ (A * Real.pi ^ 3 / θ ^ 3 + B * Real.pi ^ 3 / (Real.pi - θ) ^ 3) /
            ((n : ℝ) ^ 2 / 4) := div_le_div₀ hAB_nn
          ((abs_add_le _ _).trans (add_le_add h1 h2)) (by positivity) (hQ_lo θ hθ)
      _ = _ := by ring
  have hI1 : ∫ θ in a..b, (1 : ℝ) / θ ^ 3 ≤ (n : ℝ) ^ 2 / (2 * c ^ 2) :=
    (integral_inv_cube_le ha0 hab).trans_eq (by
      dsimp [a]; rw [div_pow]; field_simp [hn_pos.ne', hc.ne'])
  have hI2 : ∫ θ in a..b, (1 : ℝ) / (Real.pi - θ) ^ 3 ≤ (n : ℝ) ^ 2 / (2 * c ^ 2) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (1 : ℝ) / u ^ 3) Real.pi]
    exact (integral_inv_cube_le (sub_pos.mpr hbπ) (by linarith)).trans_eq (by
      dsimp [b]; rw [show Real.pi - (Real.pi - c / (n : ℝ)) = c / (n : ℝ) by ring, div_pow]
      field_simp [hn_pos.ne', hc.ne'])
  calc _ ≤ (4 * A * Real.pi ^ 3 / (n : ℝ) ^ 2) * (∫ θ in a..b, (1 : ℝ) / θ ^ 3) +
          (4 * B * Real.pi ^ 3 / (n : ℝ) ^ 2) * (∫ θ in a..b, (1 : ℝ) / (Real.pi - θ) ^ 3) := by
        refine hmono.trans_eq ?_; rw [intervalIntegral.integral_add hint1 hint2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ (4 * A * Real.pi ^ 3 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / (2 * c ^ 2)) +
          (4 * B * Real.pi ^ 3 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / (2 * c ^ 2)) := by gcongr
    _ = 2 * (A + B) * Real.pi ^ 3 / c ^ 2 := by field_simp [hn_pos.ne', hc.ne']; ring
    _ ≤ M := by
        have hAB : A + B ≤ S := by dsimp [S]; linarith
        dsimp [M]; exact div_le_div_of_nonneg_right (by gcongr) (by positivity)

private lemma one_fourth_le_sin_sq_two_mul_sub {θ : ℝ}
    (hθ : θ ∈ Icc (Real.pi / 3) (2 * Real.pi / 3)) :
    (1 / 4 : ℝ) ≤ Real.sin (2 * (θ - Real.pi / 4)) ^ 2 := by
  set t := 2 * (θ - Real.pi / 4)
  have hsin_ge : 1 / 2 ≤ Real.sin t := by
    rcases le_total t (Real.pi / 2) with hle | hge
    · rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle
        (by dsimp [t]; linarith [hθ.1])
    · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_six]; dsimp [t] at hge ⊢
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith [hθ.2])
  nlinarith

private lemma integral_liouvilleJacobi_sq_pi_div_four_le {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (_hn : 1 ≤ n) {CL2 : ℝ}
    (hL2 : ∫ x in (-1 : ℝ)..1,
      (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤ CL2 / (n : ℝ)) :
    ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), liouvilleJacobi α β n θ ^ 2 ≤
      (2 : ℝ) ^ (-(α + β + 1)) * CL2 / (n : ℝ) := by
  let g : ℝ → ℝ := fun x ↦ (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2
  have hab : Real.pi / 4 ≤ 3 * Real.pi / 4 := by linarith [Real.pi_pos]
  have hsubst := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := g)
    (a := Real.pi / 4) (b := 3 * Real.pi / 4) Real.continuous_cos.continuousOn
    (fun θ _ ↦ Real.hasDerivAt_cos θ) (fun θ hθ ↦ by
      rw [min_eq_left hab, max_eq_right hab] at hθ
      exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos])).le)
  have hcon : ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), liouvilleJacobi α β n θ ^ 2 =
      (2 : ℝ) ^ (-(α + β + 1)) *
        ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), Real.sin θ * g (Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ ?_)
    rw [uIoc_of_le hab] at hθ
    have hθI : θ ∈ Ioo 0 Real.pi :=
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hs_pos := sin_half_pos_of_mem_Ioo hθI; have hc_pos := cos_half_pos_of_mem_Ioo hθI
    have hp1 : (1 - Real.cos θ) ^ α = (2 : ℝ) ^ α * Real.sin (θ / 2) ^ (2 * α) := by
      have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
      rw [show 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 by
          linarith [Real.sin_sq_add_cos_sq (θ / 2)],
        Real.mul_rpow two_pos.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hs_pos.le, mul_comm 2 α]; congr 2; push_cast; ring
    have hp2 : (1 + Real.cos θ) ^ β = (2 : ℝ) ^ β * Real.cos (θ / 2) ^ (2 * β) := by
      have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
      rw [show 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 by linarith,
        Real.mul_rpow two_pos.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hc_pos.le, mul_comm 2 β]; congr 2; push_cast; ring
    have hpow_2 : (2 : ℝ) ^ (-(α + β + 1)) * ((2 : ℝ) ^ α * (2 : ℝ) ^ β * 2) = 1 := by
      have h2a : (2 : ℝ) ^ (α + β + 1) = (2 : ℝ) ^ α * (2 : ℝ) ^ β * 2 := by
        rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
      rw [← h2a, Real.rpow_neg two_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne']
    have hs_sq : (Real.sin (θ / 2) ^ (α + 1 / 2)) ^ 2 =
        Real.sin (θ / 2) ^ (2 * α) * Real.sin (θ / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_pos.le,
        show (α + 1 / 2) * (2 : ℕ) = 2 * α + 1 by push_cast; ring, Real.rpow_add_one hs_pos.ne']
    have hc_sq : (Real.cos (θ / 2) ^ (β + 1 / 2)) ^ 2 =
        Real.cos (θ / 2) ^ (2 * β) * Real.cos (θ / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc_pos.le,
        show (β + 1 / 2) * (2 : ℕ) = 2 * β + 1 by push_cast; ring, Real.rpow_add_one hc_pos.ne']
    rw [liouvilleJacobi_def, mul_pow, mul_pow, hs_sq, hc_sq]; dsimp [g]
    rw [show Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) by
        simpa [two_mul] using Real.sin_two_mul (θ / 2), hp1, hp2]
    calc _ = ((2 : ℝ) ^ (-(α + β + 1)) * ((2 : ℝ) ^ α * (2 : ℝ) ^ β * 2)) *
          (Real.sin (θ / 2) ^ (2 * α) * Real.sin (θ / 2) *
            (Real.cos (θ / 2) ^ (2 * β) * Real.cos (θ / 2)) *
            ((jacobiPoly ℝ α β n).eval (Real.cos θ)) ^ 2) := by rw [hpow_2, one_mul]
      _ = _ := by ring
  have hneg_sub : ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), Real.sin θ * g (Real.cos θ) =
      ∫ x in Real.cos (3 * Real.pi / 4)..Real.cos (Real.pi / 4), g x := by
    have h1 : ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), (-Real.sin θ) • (g ∘ Real.cos) θ =
        -(∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), Real.sin θ * g (Real.cos θ)) := by
      simp only [Function.comp_def, smul_eq_mul, neg_mul]; exact intervalIntegral.integral_neg
    rw [h1, intervalIntegral.integral_symm (f := g)] at hsubst; exact neg_inj.mp hsubst
  have hg_int : IntervalIntegrable g volume (-1) 1 := by
    have h0 := intervalIntegrable_one_sub_rpow_mul_one_add_rpow_mul_jacobi hα hβ n n
    exact ⟨h0.1.congr_fun (fun x _ ↦ by dsimp [g]; ring) measurableSet_Ioc,
      h0.2.congr_fun (fun x _ ↦ by dsimp [g]; ring) measurableSet_Ioc⟩
  have hsub_int : ∫ x in Real.cos (3 * Real.pi / 4)..Real.cos (Real.pi / 4), g x ≤
      ∫ x in (-1 : ℝ)..1, g x := by
    refine intervalIntegral.integral_mono_interval (Real.neg_one_le_cos _)
      (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) (Real.cos_le_one _) ?_ hg_int
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _)
      (Real.rpow_nonneg (by linarith [hx.1]) _)) (sq_nonneg _)
  have h2nn : 0 ≤ (2 : ℝ) ^ (-(α + β + 1)) := (Real.rpow_pos_of_pos two_pos _).le
  have hg_eq : ∫ x in (-1 : ℝ)..1, g x ≤ CL2 / (n : ℝ) := by simpa [g, sq] using hL2
  calc _ = (2 : ℝ) ^ (-(α + β + 1)) *
          ∫ x in Real.cos (3 * Real.pi / 4)..Real.cos (Real.pi / 4), g x := by rw [hcon, hneg_sub]
    _ ≤ (2 : ℝ) ^ (-(α + β + 1)) * ∫ x in (-1 : ℝ)..1, g x := by gcongr
    _ ≤ (2 : ℝ) ^ (-(α + β + 1)) * (CL2 / (n : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ (-(α + β + 1)) * CL2 / (n : ℝ) := by ring

/-- Smooth-bump integration by parts on `[π / 4, 3 * π / 4]`: for `-1 < α` and `-1 < β`,
`∫ θ in (π / 3)..(2 * π / 3), E(θ) ≤ C₁ / n` for all sufficiently large `n`. -/
theorem integral_jacobiLiouvilleEnergy_Icc_pi_div_three_le {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∃ C₁ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), jacobiLiouvilleEnergy α β n θ ≤ C₁ / (n : ℝ) := by
  obtain ⟨_, _, _, _, Nq, _, hQ_all⟩ := exists_jacobiLiouvilleQ_lower_and_gronwall_bound α β
  obtain ⟨_, CL2, _, _, hL2⟩ := isTheta_integral_jacobiPoly_sq hα hβ
  let N₀ := max Nq 2; let C₁ : ℝ := 4 * 19 * (2 : ℝ) ^ (-(α + β + 1)) * CL2
  refine ⟨C₁, by positivity, N₀, le_trans (by decide) (le_max_right _ _), fun n hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right Nq 2) hn
  have hn_pos : (0 : ℝ) < n := by linarith
  obtain ⟨hcn_lt, hQ_lo, hQ_hi, _⟩ := hQ_all n (le_trans (le_max_left Nq 2) hn)
  have hsub_4 : Icc (Real.pi / 4) (3 * Real.pi / 4) ⊆ Ioo 0 Real.pi :=
    fun θ hθ ↦ ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hQ_ge_quarter : ∀ θ ∈ Icc (Real.pi / 4) (3 * Real.pi / 4),
      (n : ℝ) ^ 2 / 4 ≤ jacobiLiouvilleQ α β n θ := fun θ hθ ↦
    hQ_lo θ ⟨by linarith [hθ.1, hcn_lt], by linarith [hθ.2, hcn_lt]⟩
  have hQ_pos_4 : ∀ θ ∈ Icc (Real.pi / 4) (3 * Real.pi / 4), 0 < jacobiLiouvilleQ α β n θ :=
    fun θ hθ ↦ by linarith [hQ_ge_quarter θ hθ, sq_pos_of_pos hn_pos]
  let bump : ℝ → ℝ := fun θ ↦ Real.sin (2 * (θ - Real.pi / 4)) ^ 2
  let bump' : ℝ → ℝ := fun θ ↦ 2 * Real.sin (4 * (θ - Real.pi / 4))
  let bump'' : ℝ → ℝ := fun θ ↦ 8 * Real.cos (4 * (θ - Real.pi / 4))
  have hbump_d : ∀ θ : ℝ, HasDerivAt bump (bump' θ) θ := fun θ ↦ by
    have ht : HasDerivAt (fun t : ℝ ↦ 2 * (t - Real.pi / 4)) 2 θ := by
      simpa using ((hasDerivAt_id θ).sub_const (Real.pi / 4)).const_mul 2
    have h1 := ((Real.hasDerivAt_sin (2 * (θ - Real.pi / 4))).comp θ ht).pow 2
    simp only [Function.comp_def] at h1; refine h1.congr_deriv ?_
    have h2 : Real.sin (4 * (θ - Real.pi / 4)) =
        2 * Real.sin (2 * (θ - Real.pi / 4)) * Real.cos (2 * (θ - Real.pi / 4)) := by
      rw [show 4 * (θ - Real.pi / 4) = 2 * (2 * (θ - Real.pi / 4)) by ring, Real.sin_two_mul]
    dsimp [bump']; linarith
  have hbump'_d : ∀ θ : ℝ, HasDerivAt bump' (bump'' θ) θ := fun θ ↦ by
    have ht : HasDerivAt (fun t : ℝ ↦ 4 * (t - Real.pi / 4)) 4 θ := by
      simpa using ((hasDerivAt_id θ).sub_const (Real.pi / 4)).const_mul 4
    have h1 := ((Real.hasDerivAt_sin (4 * (θ - Real.pi / 4))).comp θ ht).const_mul 2
    simp only [Function.comp_def] at h1; exact h1.congr_deriv (by dsimp [bump'']; ring)
  let u := liouvilleJacobi α β n; let u' := deriv (liouvilleJacobi α β n)
  let G : ℝ → ℝ := fun θ ↦ bump θ * u θ * u' θ - (1 / 2 : ℝ) * bump' θ * u θ ^ 2
  have hG_a : G (Real.pi / 4) = 0 := by simp [G, bump, bump', sub_self, Real.sin_zero]
  have hG_b : G (3 * Real.pi / 4) = 0 := by
    simp [G, bump, bump', show 2 * (3 * Real.pi / 4 - Real.pi / 4) = Real.pi by ring,
      show 4 * (3 * Real.pi / 4 - Real.pi / 4) = 2 * Real.pi by ring, Real.sin_pi, Real.sin_two_pi]
  have hab : Real.pi / 4 ≤ 3 * Real.pi / 4 := by linarith [Real.pi_pos]
  have hu_cont : ContinuousOn u (Icc (Real.pi / 4) (3 * Real.pi / 4)) := fun θ hθ ↦
    (hasDerivAt_liouvilleJacobi α β n (hsub_4 hθ)).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn u' (Icc (Real.pi / 4) (3 * Real.pi / 4)) :=
    ((continuousOn_liouvilleJacobiDerivExpr α β n).congr
      (deriv_liouvilleJacobi_eq_on_Ioo α β n)).mono hsub_4
  have hQ_cont : ContinuousOn (jacobiLiouvilleQ α β n) (Icc (Real.pi / 4) (3 * Real.pi / 4)) :=
    fun θ hθ ↦ (hasDerivAt_jacobiLiouvilleQ α β n (hsub_4 hθ)).continuousAt.continuousWithinAt
  have hE_cont := continuousOn_jacobiLiouvilleEnergy hsub_4 (fun θ hθ ↦ (hQ_pos_4 θ hθ).ne')
  have h_rhs : IntervalIntegrable (fun θ ↦ (bump θ * jacobiLiouvilleQ α β n θ + bump'' θ / 2) *
      u θ ^ 2) volume (Real.pi / 4) (3 * Real.pi / 4) :=
    ((((by fun_prop : Continuous bump).continuousOn.mul hQ_cont).add
      ((by fun_prop : Continuous bump'').continuousOn.div_const 2)).mul
      (hu_cont.pow 2)).intervalIntegrable_of_Icc (μ := volume) hab
  have h_lhs : IntervalIntegrable (fun θ ↦ bump θ * u' θ ^ 2) volume (Real.pi / 4)
      (3 * Real.pi / 4) := ((by fun_prop : Continuous bump).continuousOn.mul
    (hu'_cont.pow 2)).intervalIntegrable_of_Icc (μ := volume) hab
  have hIBP_le : ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), bump θ * u' θ ^ 2 ≤
      (4 * (n : ℝ) ^ 2) * ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), u θ ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun θ hθ ↦ by
      rw [uIcc_of_le hab] at hθ; have hθI := hsub_4 hθ
      have hu_d := (hasDerivAt_liouvilleJacobi α β n hθI).differentiableAt.hasDerivAt
      have hd := (((hbump_d θ).mul hu_d).mul (hasDerivAt_deriv_liouvilleJacobi α β n hθI)).sub
        (((hbump'_d θ).const_mul (1 / 2 : ℝ)).mul (hu_d.pow 2))
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.pow_apply]; dsimp [u, u']; ring) (h_lhs.sub h_rhs)
    rw [hG_b, hG_a, sub_zero, intervalIntegral.integral_sub h_lhs h_rhs] at hftc
    rw [show ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), bump θ * u' θ ^ 2 =
        ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4),
          (bump θ * jacobiLiouvilleQ α β n θ + bump'' θ / 2) * u θ ^ 2 by linarith,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab h_rhs
      (((hu_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hab).const_mul _) fun θ hθ ↦ ?_
    have hbump_le : bump θ ≤ 1 := by
      dsimp [bump]; exact (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one _)
    have hbump''_le : bump'' θ / 2 ≤ 4 := by
      dsimp [bump'']; linarith [(abs_le.mp (Real.abs_cos_le_one (4 * (θ - Real.pi / 4)))).2]
    have h1 := mul_le_mul hbump_le (hQ_hi θ hθ) (hQ_pos_4 θ hθ).le zero_le_one
    have hn4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h_u2_int := integral_liouvilleJacobi_sq_pi_div_four_le hα hβ (by omega)
    (hL2 n (by omega)).2
  have h_int_u2 : IntervalIntegrable (fun θ ↦ bump θ * u θ ^ 2) volume (Real.pi / 4)
      (3 * Real.pi / 4) := ((by fun_prop : Continuous bump).continuousOn.mul
    (hu_cont.pow 2)).intervalIntegrable_of_Icc (μ := volume) hab
  have h_int_u'2 : IntervalIntegrable (fun θ ↦ bump θ * u' θ ^ 2 / jacobiLiouvilleQ α β n θ)
      volume (Real.pi / 4) (3 * Real.pi / 4) :=
    (((by fun_prop : Continuous bump).continuousOn.mul (hu'_cont.pow 2)).div hQ_cont
      fun θ hθ ↦ (hQ_pos_4 θ hθ).ne').intervalIntegrable_of_Icc (μ := volume) hab
  have hsplit : ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4),
        bump θ * jacobiLiouvilleEnergy α β n θ =
      (∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), bump θ * u θ ^ 2) +
        ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), bump θ * u' θ ^ 2 / jacobiLiouvilleQ α β n θ := by
    rw [← intervalIntegral.integral_add h_int_u2 h_int_u'2]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ _ ↦ by
      simp only [jacobiLiouvilleEnergy_def, u, u', mul_add, mul_div_assoc])
  have hterm1 : ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), bump θ * u θ ^ 2 ≤
      ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), u θ ^ 2 :=
    intervalIntegral.integral_mono_on hab h_int_u2
      ((hu_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hab) fun θ _ ↦ by
        have hbump_le : bump θ ≤ 1 := by
          dsimp [bump]; exact (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one _)
        nlinarith [sq_nonneg (u θ)]
  have hterm2 : ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4),
        bump θ * u' θ ^ 2 / jacobiLiouvilleQ α β n θ ≤
      (4 / (n : ℝ) ^ 2) * ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), bump θ * u' θ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab h_int_u'2 (h_lhs.const_mul _) fun θ hθ ↦ ?_
    calc _ ≤ bump θ * u' θ ^ 2 / ((n : ℝ) ^ 2 / 4) :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
            (hQ_ge_quarter θ hθ)
      _ = (4 / (n : ℝ) ^ 2) * (bump θ * u' θ ^ 2) := by ring
  have hcancel : (4 / (n : ℝ) ^ 2) * (4 * (n : ℝ) ^ 2) = 16 := by field_simp [hn_pos.ne']; norm_num
  have hφE_le : ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4),
        bump θ * jacobiLiouvilleEnergy α β n θ ≤
      17 * ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), u θ ^ 2 := by
    calc _ ≤ (∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), u θ ^ 2) +
          (4 / (n : ℝ) ^ 2) * ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), bump θ * u' θ ^ 2 := by
          rw [hsplit]; linarith
      _ ≤ (∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), u θ ^ 2) +
          (4 / (n : ℝ) ^ 2) * ((4 * (n : ℝ) ^ 2) * ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4),
            u θ ^ 2) := by gcongr
      _ = 17 * ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), u θ ^ 2 := by
          rw [← mul_assoc, hcancel]; ring
  have hsub_3 : Icc (Real.pi / 3) (2 * Real.pi / 3) ⊆ Icc (Real.pi / 4) (3 * Real.pi / 4) :=
    fun θ hθ ↦ ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have h_quarter : (1 / 4 : ℝ) * ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
        jacobiLiouvilleEnergy α β n θ ≤
      ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3), bump θ * jacobiLiouvilleEnergy α β n θ := by
    rw [← intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun θ ↦ (1 / 4 : ℝ) * jacobiLiouvilleEnergy α β n θ)
        volume (Real.pi / 3) (2 * Real.pi / 3) :=
      ((hE_cont.mono hsub_3).intervalIntegrable_of_Icc (μ := volume)
        (by linarith [Real.pi_pos])).const_mul _
    have hi2 : IntervalIntegrable (fun θ ↦ bump θ * jacobiLiouvilleEnergy α β n θ)
        volume (Real.pi / 3) (2 * Real.pi / 3) :=
      ((by fun_prop : Continuous bump).continuousOn.mul
        (hE_cont.mono hsub_3)).intervalIntegrable_of_Icc (μ := volume) (by linarith [Real.pi_pos])
    exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hi1 hi2 fun θ hθ ↦
      mul_le_mul_of_nonneg_right (one_fourth_le_sin_sq_two_mul_sub hθ)
        (nonneg_jacobiLiouvilleEnergy (hQ_pos_4 θ (hsub_3 hθ)).le)
  have h_sub_int : ∫ θ in (Real.pi / 3)..(2 * Real.pi / 3),
        bump θ * jacobiLiouvilleEnergy α β n θ ≤
      ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), bump θ * jacobiLiouvilleEnergy α β n θ := by
    refine intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_
      (((by fun_prop : Continuous bump).continuousOn.mul hE_cont).intervalIntegrable_of_Icc
        (μ := volume) hab)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact mul_nonneg (sq_nonneg _)
      (nonneg_jacobiLiouvilleEnergy (hQ_pos_4 θ (Ioc_subset_Icc_self hθ)).le)
  calc _ ≤ 4 * ∫ θ in (Real.pi / 4)..(3 * Real.pi / 4), bump θ * jacobiLiouvilleEnergy α β n θ := by
        linarith
    _ ≤ 4 * (17 * ((2 : ℝ) ^ (-(α + β + 1)) * CL2 / (n : ℝ))) := by
        gcongr; exact hφE_le.trans (by gcongr)
    _ = (4 * 17 * (2 : ℝ) ^ (-(α + β + 1)) * CL2) / (n : ℝ) := by ring
    _ ≤ C₁ / (n : ℝ) := by dsimp [C₁]; gcongr; norm_num

/-- Uniform `O(n⁻¹)` Liouville energy bound on `[c / n, π - c / n]` for all `n ≥ N₀`. -/
theorem jacobiLiouvilleEnergy_le_of_mem_Icc {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ θ ∈ Icc (c / (n : ℝ)) (Real.pi - c / (n : ℝ)),
        jacobiLiouvilleEnergy α β n θ ≤ C / (n : ℝ) := by
  obtain ⟨c, M, hc, _, Nq, hNq, hQ_all⟩ := exists_jacobiLiouvilleQ_lower_and_gronwall_bound α β
  obtain ⟨C₁, hC₁, Ni, _, hI_all⟩ := integral_jacobiLiouvilleEnergy_Icc_pi_div_three_le hα hβ
  refine ⟨c, Real.exp M * (4 * C₁ / Real.pi), hc, by positivity, max Nq Ni,
    le_trans hNq (le_max_left _ _), fun n hn θ hθ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨hcn_lt, hQ_lo, _, hgron_int⟩ := hQ_all n (le_trans (le_max_left Nq Ni) hn)
  have hint := hI_all n (le_trans (le_max_right Nq Ni) hn)
  have hQ_pos : ∀ ψ ∈ Icc (c / (n : ℝ)) (Real.pi - c / (n : ℝ)), 0 < jacobiLiouvilleQ α β n ψ :=
    fun ψ hψ ↦ by linarith [hQ_lo ψ hψ, sq_pos_of_pos hn_pos]
  have hsub3 : Icc (Real.pi / 3) (2 * Real.pi / 3) ⊆ Ioo 0 Real.pi :=
    fun ψ hψ ↦ ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2, Real.pi_pos]⟩
  have hQ_pos3 : ∀ ψ ∈ Icc (Real.pi / 3) (2 * Real.pi / 3), jacobiLiouvilleQ α β n ψ ≠ 0 :=
    fun ψ hψ ↦ (hQ_pos ψ ⟨by linarith [hψ.1, hcn_lt, Real.pi_pos],
      by linarith [hψ.2, hcn_lt, Real.pi_pos]⟩).ne'
  have hE_cont := continuousOn_jacobiLiouvilleEnergy hsub3 hQ_pos3
  have hex : ∃ θ₀ ∈ Icc (Real.pi / 3) (2 * Real.pi / 3),
      jacobiLiouvilleEnergy α β n θ₀ ≤ 4 * C₁ / (Real.pi * (n : ℝ)) := by
    by_contra hnot; push Not at hnot
    have hint_const := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (intervalIntegrable_const (μ := (volume : Measure ℝ)))
      (hE_cont.intervalIntegrable_of_Icc (μ := volume) (by linarith [Real.pi_pos]))
      fun ψ hψ ↦ (hnot ψ hψ).le
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hint_const
    rw [show (2 * Real.pi / 3 - Real.pi / 3) * (4 * C₁ / (Real.pi * (n : ℝ))) =
        (4 / 3 : ℝ) * (C₁ / (n : ℝ)) by
          field_simp [Real.pi_ne_zero, hn_pos.ne']; ring] at hint_const
    linarith [div_pos hC₁ hn_pos]
  obtain ⟨θ₀, hθ₀_Icc, hθ₀_le⟩ := hex
  have hθ₀_sub : θ₀ ∈ Icc (c / (n : ℝ)) (Real.pi - c / (n : ℝ)) :=
    ⟨by linarith [hθ₀_Icc.1, hcn_lt, Real.pi_pos], by linarith [hθ₀_Icc.2, hcn_lt, Real.pi_pos]⟩
  have hgron := jacobiLiouvilleEnergy_gronwall (div_pos hc hn_pos)
    (by linarith [div_pos hc hn_pos]) hQ_pos hgron_int hθ hθ₀_sub
  have hE_le : jacobiLiouvilleEnergy α β n θ ≤ Real.exp M * jacobiLiouvilleEnergy α β n θ₀ := by
    have hmul := mul_le_mul_of_nonneg_left hgron (Real.exp_pos M).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  calc _ ≤ Real.exp M * jacobiLiouvilleEnergy α β n θ₀ := hE_le
    _ ≤ Real.exp M * (4 * C₁ / (Real.pi * (n : ℝ))) := by gcongr
    _ = Real.exp M * (4 * C₁ / Real.pi) / (n : ℝ) := by ring

/-- Eventual `∀ᶠ n in atTop` version of `Polynomial.jacobiLiouvilleEnergy_le_of_mem_Icc`. -/
theorem eventually_jacobiLiouvilleEnergy_le_of_mem_Icc {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ θ ∈ Icc (c / (n : ℝ)) (Real.pi - c / (n : ℝ)),
        jacobiLiouvilleEnergy α β n θ ≤ C / (n : ℝ) := by
  obtain ⟨c, C, hc, hC, N₀, _, h⟩ := jacobiLiouvilleEnergy_le_of_mem_Icc hα hβ
  exact ⟨c, C, hc, hC, eventually_atTop.mpr ⟨N₀, h⟩⟩

end Polynomial

