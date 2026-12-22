module

public import PaperLib.Analysis.OrthogonalPolynomials.MonicClassical

import Mathlib.Topology.Algebra.Polynomial

/-!
# Askey-Scheme Confluence Limits to Monic Laguerre and Hermite Polynomials

Establishes the continuous classical Askey-scheme confluence limits connecting monic Jacobi,
generalized Laguerre, and physicists'-scaled Hermite polynomials under positive and negative
parameter regimes with arbitrary real parameter shifts:

1. **Monic Jacobi-to-Laguerre limits**: sending the second Jacobi parameter to `±∞` near `X = 1`
   contracts `\beta^n \widehat{P}_n^{(\alpha, \pm\beta + d)}(1 - 2x / \beta)` onto
   `(-2)^n \widehat{L}_n^{(\alpha)}(x)` and `2^n \widehat{L}_n^{(\alpha)}(-x)`.
2. **Symmetric monic Jacobi-to-Hermite limits**: sending equal ultraspherical parameters to `±∞`
   under diffusive scaling `x / \sqrt{\alpha}` contracts
   `\alpha^{n/2} \widehat{P}_n^{(\pm\alpha + c, \pm\alpha + c)}(z / \sqrt{\alpha})` onto
   `\widehat{H}_n(z)` and `(-\mathrm{i})^n \widehat{H}_n(\mathrm{i} z)`.
3. **Monic Laguerre-to-Hermite limits**: sending the Laguerre parameter to `±∞` around the gamma
   mode `±\alpha` at scale `\sqrt{2\alpha}` contracts
   `(2\alpha)^{-n/2} \widehat{L}_n^{(\pm\alpha + c)}(\pm\sqrt{2\alpha}\, z \pm \alpha)` onto
   `\widehat{H}_n(z)` and `\mathrm{i}^n \widehat{H}_n(\mathrm{i} z)`.
4. **Sharpness of the `±\alpha` centering shift and degree-`2` witnesses**: omitting the `±\alpha`
   translation in the Laguerre-to-Hermite scaling causes divergence to `∓∞` already at degree `1`,
   complemented by explicit degree-`2` evaluations across both positive and negative regimes.

## Main declarations

* Monic Jacobi-to-Laguerre confluence limits:
  `Polynomial.tendsto_monicJacobi_to_monicLaguerre_shift`,
  `Polynomial.tendsto_monicJacobi_neg_to_monicLaguerre_shift`,
  `Polynomial.tendsto_monicJacobi_to_monicLaguerre`,
  `Polynomial.tendsto_monicJacobi_neg_to_monicLaguerre`.
* Symmetric monic Jacobi-to-Hermite confluence limits:
  `Polynomial.tendsto_monicJacobi_symm_to_monicHermite_complex_shift`,
  `Polynomial.tendsto_monicJacobi_symm_to_monicHermite_complex`,
  `Polynomial.tendsto_monicJacobi_symm_to_monicHermite_shift`,
  `Polynomial.tendsto_monicJacobi_symm_to_monicHermite`,
  `Polynomial.tendsto_monicJacobi_symm_neg_to_monicHermite_complex_shift`,
  `Polynomial.tendsto_monicJacobi_symm_neg_to_monicHermite_complex`,
  `Polynomial.tendsto_monicJacobi_symm_neg_to_monicHermite_shift`,
  `Polynomial.tendsto_monicJacobi_symm_neg_to_monicHermite`.
* Monic Laguerre-to-Hermite confluence limits:
  `Polynomial.tendsto_monicLaguerre_to_monicHermite_complex_shift`,
  `Polynomial.tendsto_monicLaguerre_to_monicHermite_complex`,
  `Polynomial.tendsto_monicLaguerre_to_monicHermite_shift`,
  `Polynomial.tendsto_monicLaguerre_to_monicHermite`,
  `Polynomial.tendsto_monicLaguerre_neg_to_monicHermite_complex_shift`,
  `Polynomial.tendsto_monicLaguerre_neg_to_monicHermite_complex`,
  `Polynomial.tendsto_monicLaguerre_neg_to_monicHermite_shift`,
  `Polynomial.tendsto_monicLaguerre_neg_to_monicHermite`.
* Centering-shift sharpness and degree-`2` non-vacuity witnesses:
  `Polynomial.tendsto_monicLaguerre_one_uncentered_atBot`,
  `Polynomial.tendsto_monicLaguerre_neg_one_uncentered_atTop`,
  `Polynomial.not_exists_tendsto_monicLaguerre_neg_one_uncentered_complex`,
  `Polynomial.tendsto_monicJacobi_to_monicLaguerre_two_witness`,
  `Polynomial.tendsto_monicJacobi_symm_to_monicHermite_two_witness`,
  `Polynomial.tendsto_monicJacobi_symm_neg_to_monicHermite_two_witness`,
  `Polynomial.tendsto_monicLaguerre_to_monicHermite_two_witness`,
  `Polynomial.tendsto_monicLaguerre_neg_to_monicHermite_two_witness`.

## References

* Christiane Quesne, *Connecting Exceptional Orthogonal Polynomials of Different Kind*,
  arXiv:2310.16674 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter
open scoped Nat Topology

namespace Polynomial

/-! ### Section 1: Shared Asymptotic and Algebraic Helpers -/

section Helpers

private lemma factorial_mul_choose_eq_ascPochhammer (r : ℝ) (j : ℕ) :
    (j ! : ℝ) * Ring.choose (r + j - 1) j = (ascPochhammer ℝ j).eval r := by
  have h1 : (j ! : ℝ) * Ring.multichoose r j = (ascPochhammer ℕ j).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r j
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma sqrt_pow_eq_rpow_div_two {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    Real.sqrt y ^ n = y ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy]
  congr 1; ring

private lemma tendsto_sqrt_atTop_local : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 0 b ^ 2, fun x hx ↦ (le_max_right 0 b).trans ?_⟩
  simpa [Real.sqrt_sq (le_max_left 0 b)] using Real.sqrt_le_sqrt hx

private lemma tendsto_sqrt_two_mul_atTop :
    Tendsto (fun α : ℝ ↦ Real.sqrt (2 * α)) atTop atTop :=
  tendsto_sqrt_atTop_local.comp (tendsto_id.const_mul_atTop zero_lt_two)

private lemma tendsto_ofReal {f : ℝ → ℝ} {l : ℝ} (hf : Tendsto f atTop (𝓝 l)) :
    Tendsto (fun α : ℝ ↦ ((f α : ℝ) : ℂ)) atTop (𝓝 (l : ℂ)) :=
  (Complex.continuous_ofReal.tendsto l).comp hf

private lemma ofReal_eval_poly (p : ℝ[X]) (y : ℝ) :
    ((p.eval y : ℝ) : ℂ) = (p.map (algebraMap ℝ ℂ)).eval (y : ℂ) := by
  change algebraMap ℝ ℂ (p.eval y) = (p.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ y)
  rw [eval_eq_sum_range, eval_map, eval₂_eq_sum_range, map_sum]
  simp

private lemma ofReal_eval_monicHermite (n : ℕ) (x : ℝ) :
    (((monicHermite ℝ n).eval x : ℝ) : ℂ) = (monicHermite ℂ n).eval (x : ℂ) := by
  rw [ofReal_eval_poly, map_monicHermite]

private lemma ofReal_eval_monicJacobi (α β y : ℝ) (n : ℕ) :
    (((monicJacobi ℝ α β n).eval y : ℝ) : ℂ) =
      (monicJacobi ℂ (α : ℂ) (β : ℂ) n).eval (y : ℂ) := by
  rw [ofReal_eval_poly, map_monicJacobi]; rfl

private lemma ofReal_eval_monicLaguerre (α y : ℝ) (n : ℕ) :
    (((monicLaguerre ℝ α n).eval y : ℝ) : ℂ) =
      (monicLaguerre ℂ (α : ℂ) n).eval (y : ℂ) := by
  rw [ofReal_eval_poly, map_monicLaguerre]; rfl

end Helpers

/-! ### Section 2: Monic Jacobi-to-Laguerre Confluence Limits -/

section JacobiToLaguerre

private lemma tendsto_ascPochhammer_linear_div_pow (ε d₀ : ℝ) (j : ℕ) :
    Tendsto (fun β : ℝ ↦ (ascPochhammer ℝ j).eval (ε * β + d₀) / β ^ j) atTop (𝓝 (ε ^ j)) := by
  induction j with
  | zero =>
    simp only [ascPochhammer_zero, eval_one, pow_zero, div_one]
    exact tendsto_const_nhds
  | succ k ih =>
    have h0 : Tendsto (fun β : ℝ ↦ (d₀ + (k : ℝ)) / β) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlin : Tendsto (fun β : ℝ ↦ ε + (d₀ + (k : ℝ)) / β) atTop (𝓝 ε) := by
      simpa using (tendsto_const_nhds (x := ε)).add h0
    have hmul : Tendsto (fun β : ℝ ↦
        ((ascPochhammer ℝ k).eval (ε * β + d₀) / β ^ k) * (ε + (d₀ + (k : ℝ)) / β))
        atTop (𝓝 (ε ^ (k + 1))) := by
      rw [pow_succ]; exact ih.mul hlin
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [ascPochhammer_succ_eval, pow_succ]
    field_simp [hβ.ne']; ring

private lemma tendsto_ringChoose_linear_div_pow (ε c : ℝ) (j : ℕ) :
    Tendsto (fun β : ℝ ↦ Ring.choose (ε * β + c) j / β ^ j)
      atTop (𝓝 (ε ^ j / (j ! : ℝ))) := by
  have hlim := (tendsto_ascPochhammer_linear_div_pow ε (c - (j : ℝ) + 1) j).div_const (j ! : ℝ)
  refine hlim.congr fun β ↦ ?_
  have hpoch := factorial_mul_choose_eq_ascPochhammer (ε * β + (c - (j : ℝ) + 1)) j
  rw [show ε * β + (c - (j : ℝ) + 1) + (j : ℝ) - 1 = ε * β + c by ring] at hpoch
  have hj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [← hpoch]; field_simp [hj]

private lemma tendsto_monicJacobi_linear_to_genLaguerre {ε : ℝ} (hε : ε ^ 2 = 1)
    (α d x : ℝ) (n : ℕ) :
    Tendsto (fun β : ℝ ↦ β ^ n * (monicJacobi ℝ α (ε * β + d) n).eval (1 - 2 * x / β))
      atTop (𝓝 ((2 : ℝ) ^ n * ε ^ n * (n ! : ℝ) * (genLaguerre ℝ α n).eval (ε * x))) := by
  have hε0 : ε ≠ 0 := fun hz ↦ zero_ne_one ((zero_pow two_ne_zero).symm.trans (hz ▸ hε))
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hlead_lim :
      Tendsto (fun β : ℝ ↦ (Ring.choose (ε * β + (d + α + 2 * (n : ℝ))) n / β ^ n)⁻¹)
        atTop (𝓝 ((ε ^ n / (n ! : ℝ))⁻¹)) :=
    (tendsto_ringChoose_linear_div_pow ε (d + α + 2 * (n : ℝ)) n).inv₀
      (div_ne_zero (pow_ne_zero n hε0) hfac)
  have hsum_lim :
      Tendsto (fun β : ℝ ↦ ∑ j ∈ range (n + 1),
        ((-1 : ℝ) ^ j * Ring.choose (α + n) (n - j) * x ^ j) *
          (Ring.choose (ε * β + (d + (n : ℝ) + α + j)) j / β ^ j))
        atTop (𝓝 (∑ j ∈ range (n + 1),
          ((-1 : ℝ) ^ j * Ring.choose (α + n) (n - j) * x ^ j) * (ε ^ j / (j ! : ℝ)))) :=
    tendsto_finsetSum _ fun j _ ↦
      (tendsto_ringChoose_linear_div_pow ε (d + (n : ℝ) + α + j) j).const_mul _
  have hsum_target :
      (∑ j ∈ range (n + 1),
        ((-1 : ℝ) ^ j * Ring.choose (α + n) (n - j) * x ^ j) * (ε ^ j / (j ! : ℝ))) =
        (genLaguerre ℝ α n).eval (ε * x) := by
    rw [genLaguerre_def, eval_finsetSum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, mul_pow]; ring
  rw [hsum_target] at hsum_lim
  have hε_pow_sq : ε ^ n * ε ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul, hε, one_pow]
  have hinv_target : (2 : ℝ) ^ n * (ε ^ n / (n ! : ℝ))⁻¹ = (2 : ℝ) ^ n * ε ^ n * (n ! : ℝ) := by
    rw [inv_div, div_eq_mul_inv, inv_eq_of_mul_eq_one_right hε_pow_sq]; ring
  have hcomb := (hlead_lim.const_mul ((2 : ℝ) ^ n)).mul hsum_lim
  rw [hinv_target] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [monicJacobi_def, eval_mul, eval_C, jacobiPoly_eq_sum_sub_one, eval_finsetSum]
  have hlead_eq :
      β ^ n * ((2 : ℝ) ^ n * (Ring.choose (α + (ε * β + d) + 2 * (n : ℝ)) n)⁻¹) =
        (2 : ℝ) ^ n * (Ring.choose (ε * β + (d + α + 2 * (n : ℝ))) n / β ^ n)⁻¹ := by
    rw [inv_div, show α + (ε * β + d) + 2 * (n : ℝ) = ε * β + (d + α + 2 * (n : ℝ)) by ring,
      div_eq_mul_inv]; ring
  have hsum_eq :
      (∑ j ∈ range (n + 1),
        (C (Ring.choose (α + (n : ℝ)) (n - j) *
            Ring.choose ((n : ℝ) + α + (ε * β + d) + (j : ℝ)) j) *
          (C (2 : ℝ)⁻¹ * (X - 1)) ^ j).eval (1 - 2 * x / β)) =
      ∑ j ∈ range (n + 1),
        ((-1 : ℝ) ^ j * Ring.choose (α + n) (n - j) * x ^ j) *
          (Ring.choose (ε * β + (d + (n : ℝ) + α + j)) j / β ^ j) := by
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
    have harg : (2 : ℝ)⁻¹ * (1 - 2 * x / β - 1) = (-1) * x / β := by field_simp [hβ.ne']; ring
    rw [harg, div_pow, mul_pow,
      show (n : ℝ) + α + (ε * β + d) + (j : ℝ) = ε * β + (d + (n : ℝ) + α + j) by ring]; ring
  rw [← mul_assoc, hlead_eq, hsum_eq]

/-- Positive-parameter monic Jacobi-to-Laguerre confluence limit with shift `d : ℝ`: as `β → +∞`,
`β ^ n * \widehat{P}_n^{(α, β + d)}(1 - 2 x / β) → (-2) ^ n * \widehat{L}_n^{(α)}(x)`. -/
theorem tendsto_monicJacobi_to_monicLaguerre_shift (α d x : ℝ) (n : ℕ) :
    Tendsto (fun β : ℝ ↦ β ^ n * (monicJacobi ℝ α (β + d) n).eval (1 - 2 * x / β))
      atTop (𝓝 ((-2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval x)) := by
  have h := tendsto_monicJacobi_linear_to_genLaguerre (ε := 1) (by norm_num) α d x n
  have hrhs : (2 : ℝ) ^ n * (1 : ℝ) ^ n * (n ! : ℝ) * (genLaguerre ℝ α n).eval (1 * x) =
      (-2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval x := by
    rw [one_pow, mul_one, one_mul, monicLaguerre_def, eval_mul, eval_C,
      show (-2 : ℝ) = -1 * 2 by norm_num, mul_pow]
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (2 : ℝ) ^ n * (n ! : ℝ) * (genLaguerre ℝ α n).eval x * hsign.symm
  rw [hrhs] at h
  simpa using h

/-- Negative-parameter monic Jacobi-to-Laguerre confluence limit with shift `d : ℝ`: as `β → +∞`,
`β ^ n * \widehat{P}_n^{(α, -β + d)}(1 - 2 x / β) → 2 ^ n * \widehat{L}_n^{(α)}(-x)`. -/
theorem tendsto_monicJacobi_neg_to_monicLaguerre_shift (α d x : ℝ) (n : ℕ) :
    Tendsto (fun β : ℝ ↦ β ^ n * (monicJacobi ℝ α (-β + d) n).eval (1 - 2 * x / β))
      atTop (𝓝 ((2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval (-x))) := by
  have h := tendsto_monicJacobi_linear_to_genLaguerre (ε := -1) (by norm_num) α d x n
  have hrhs : (2 : ℝ) ^ n * (-1 : ℝ) ^ n * (n ! : ℝ) * (genLaguerre ℝ α n).eval (-1 * x) =
      (2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval (-x) := by
    rw [neg_one_mul, monicLaguerre_def, eval_mul, eval_C, mul_assoc ((2 : ℝ) ^ n),
      mul_assoc ((2 : ℝ) ^ n)]
  rw [hrhs] at h
  simpa [neg_one_mul] using h

/-- Unshifted positive-parameter monic Jacobi-to-Laguerre confluence limit: as `β → +∞`,
`β ^ n * \widehat{P}_n^{(α, β)}(1 - 2 x / β) → (-2) ^ n * \widehat{L}_n^{(α)}(x)`. -/
theorem tendsto_monicJacobi_to_monicLaguerre (α x : ℝ) (n : ℕ) :
    Tendsto (fun β : ℝ ↦ β ^ n * (monicJacobi ℝ α β n).eval (1 - 2 * x / β))
      atTop (𝓝 ((-2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval x)) := by
  simpa using tendsto_monicJacobi_to_monicLaguerre_shift α 0 x n

/-- Unshifted negative-parameter monic Jacobi-to-Laguerre confluence limit: as `β → +∞`,
`β ^ n * \widehat{P}_n^{(α, -β)}(1 - 2 x / β) → 2 ^ n * \widehat{L}_n^{(α)}(-x)`. -/
theorem tendsto_monicJacobi_neg_to_monicLaguerre (α x : ℝ) (n : ℕ) :
    Tendsto (fun β : ℝ ↦ β ^ n * (monicJacobi ℝ α (-β) n).eval (1 - 2 * x / β))
      atTop (𝓝 ((2 : ℝ) ^ n * (monicLaguerre ℝ α n).eval (-x))) := by
  simpa using tendsto_monicJacobi_neg_to_monicLaguerre_shift α 0 x n

end JacobiToLaguerre

/-! ### Section 3: Symmetric Monic Jacobi-to-Hermite Confluence Limits -/

section JacobiToHermite

private lemma two_mul_linear_ne_zero {ε : ℝ} (hε : ε ^ 2 = 1) (c α s : ℝ) (hs0 : 0 ≤ s)
    (hα : |c| + s / 2 < α) : 2 * ε * α + 2 * c + s ≠ 0 := by
  have hc1 : -|c| ≤ c := neg_abs_le c
  have hc2 : c ≤ |c| := le_abs_self c
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;> intro hz <;> linarith

private lemma ringChoose_symm_jacobi_complex_ne_zero {ε c α : ℝ} (hε : ε ^ 2 = 1) (m : ℕ)
    (hα : |c| + (m : ℝ) + 1 < α) :
    Ring.choose (2 * (((ε * α + c : ℝ) : ℂ)) + 2 * (m : ℂ)) m ≠ 0 := by
  have hreal : Ring.choose (2 * (ε * α + c) + 2 * (m : ℝ)) m ≠ 0 := by
    have heq : (ε * α + c) + (ε * α + c) + 2 * (m : ℝ) = 2 * (ε * α + c) + 2 * (m : ℝ) := by ring
    rw [← heq, ringChoose_jacobi_ne_zero_iff]
    intro j hj hz
    have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    exact two_mul_linear_ne_zero hε c α ((m : ℝ) + 1 + (j : ℝ)) (by positivity) (by linarith)
      (by linarith)
  have hmap := Ring.map_choose (algebraMap ℝ ℂ) (2 * (ε * α + c) + 2 * (m : ℝ)) m
  have hcast : (algebraMap ℝ ℂ) (2 * (ε * α + c) + 2 * (m : ℝ)) =
      2 * (((ε * α + c : ℝ) : ℂ)) + 2 * (m : ℂ) := by
    change ((2 * (ε * α + c) + 2 * (m : ℝ) : ℝ) : ℂ) = _; push_cast; ring
  rw [← hcast, ← hmap]
  exact fun hz ↦ hreal ((injective_iff_map_eq_zero _).mp (RingHom.injective _) _ hz)

private lemma two_mul_add_symm_jacobi_ne_zero {ε c α : ℝ} (hε : ε ^ 2 = 1) (k : ℕ)
    (hα : |c| + (k : ℝ) + 1 < α) :
    2 * (k : ℂ) + 2 * (((ε * α + c : ℝ) : ℂ)) + 1 ≠ 0 := by
  intro hz
  have hcast : 2 * (k : ℂ) + 2 * (((ε * α + c : ℝ) : ℂ)) + 1 =
      ((2 * ε * α + 2 * c + (2 * (k : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_eq_zero] at hz
  exact two_mul_linear_ne_zero hε c α (2 * (k : ℝ) + 1) (by positivity) (by linarith) hz

private lemma tendsto_jacobi_symm_recurrence_coeff {ε : ℝ} (hε : ε ^ 2 = 1) (c : ℝ) (k : ℕ) :
    Tendsto (fun α : ℝ ↦
      α * (((k : ℝ) + 1) * ((k : ℝ) + 1 + 2 * (ε * α + c))) /
        ((2 * (k : ℝ) + 2 * (ε * α + c) + 1) * (2 * (k : ℝ) + 2 * (ε * α + c) + 3)))
      atTop (𝓝 (ε * (((k : ℝ) + 1) / 2))) := by
  have hlin : ∀ r : ℝ, Tendsto (fun α : ℝ ↦ 2 * ε + r / α) atTop (𝓝 (2 * ε)) := fun r ↦ by
    have h0 : Tendsto (fun α : ℝ ↦ r / α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := 2 * ε)).add h0
  have hnum : Tendsto (fun α : ℝ ↦ ((k : ℝ) + 1) * (2 * ε + (2 * c + (k : ℝ) + 1) / α))
      atTop (𝓝 (((k : ℝ) + 1) * (2 * ε))) :=
    (tendsto_const_nhds (x := (k : ℝ) + 1)).mul (hlin (2 * c + (k : ℝ) + 1))
  have h4 : (2 * ε) * (2 * ε) = 4 := by
    calc (2 * ε) * (2 * ε) = 4 * ε ^ 2 := by ring
      _ = 4 := by rw [hε, mul_one]
  have hquot := hnum.div ((hlin (2 * c + 2 * (k : ℝ) + 1)).mul (hlin (2 * c + 2 * (k : ℝ) + 3)))
    (by rw [h4]; norm_num)
  rw [h4, show ((k : ℝ) + 1) * (2 * ε) / 4 = ε * (((k : ℝ) + 1) / 2) by ring] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
  exact (calc α * (((k : ℝ) + 1) * ((k : ℝ) + 1 + 2 * (ε * α + c))) /
          ((2 * (k : ℝ) + 2 * (ε * α + c) + 1) * (2 * (k : ℝ) + 2 * (ε * α + c) + 3))
      = (α * (((k : ℝ) + 1) * ((k : ℝ) + 1 + 2 * (ε * α + c))) / α ^ 2) /
          (((2 * (k : ℝ) + 2 * (ε * α + c) + 1) *
            (2 * (k : ℝ) + 2 * (ε * α + c) + 3)) / α ^ 2) :=
        (div_div_div_cancel_right₀ hα2 _ _).symm
    _ = (((k : ℝ) + 1) * (2 * ε + (2 * c + (k : ℝ) + 1) / α)) /
          ((2 * ε + (2 * c + 2 * (k : ℝ) + 1) / α) *
            (2 * ε + (2 * c + 2 * (k : ℝ) + 3) / α)) := by
        congr 1 <;> { field_simp [hα.ne']; ring }).symm

private lemma tendsto_monicJacobi_symm_pair {ε : ℝ} {a b : ℂ} (hε : ε ^ 2 = 1)
    (hab : a * b = 1) (ha2 : a ^ 2 = (ε : ℂ)) (c : ℝ) (z : ℂ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (monicJacobi ℂ ((ε * α + c : ℝ) : ℂ) ((ε * α + c : ℝ) : ℂ) n).eval
          (z / (Real.sqrt α : ℂ)))
      atTop (𝓝 (a ^ n * (monicHermite ℂ n).eval (b * z))) ∧
    Tendsto (fun α : ℝ ↦ ((α ^ (((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        (monicJacobi ℂ ((ε * α + c : ℝ) : ℂ) ((ε * α + c : ℝ) : ℂ) (n + 1)).eval
          (z / (Real.sqrt α : ℂ)))
      atTop (𝓝 (a ^ (n + 1) * (monicHermite ℂ (n + 1)).eval (b * z))) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [Nat.cast_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul,
        monicJacobi_zero, eval_one, pow_zero, monicHermite_zero]
      exact tendsto_const_nhds
    · have htarget : a ^ (0 + 1) * (monicHermite ℂ (0 + 1)).eval (b * z) = z := by
        rw [zero_add, pow_one, monicHermite_one, eval_X, ← mul_assoc, hab, one_mul]
      rw [htarget]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (|c| + 2)] with α hα
      have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα
      have hs_ne : (Real.sqrt α : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα_pos).ne'
      have h2γ : 2 * (((ε * α + c : ℝ) : ℂ)) + 2 ≠ 0 := by
        have hch := ringChoose_symm_jacobi_complex_ne_zero hε 1
          (by push_cast; linarith : |c| + ((1 : ℕ) : ℝ) + 1 < α)
        simpa [Ring.choose_one_right] using hch
      rw [zero_add, ← sqrt_pow_eq_rpow_div_two hα_pos.le 1, pow_one, monicJacobi_symm_one h2γ,
        eval_X, mul_div_cancel₀ _ hs_ne]
  | succ k ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, ?_⟩
    have hcoeff_cpx := tendsto_ofReal (tendsto_jacobi_symm_recurrence_coeff hε c k)
    rw [show ((ε * (((k : ℝ) + 1) / 2) : ℝ) : ℂ) = (ε : ℂ) * (((k : ℂ) + 1) / 2) by
      push_cast; rfl] at hcoeff_cpx
    have hlim := (ih1.const_mul z).sub (hcoeff_cpx.mul ih0)
    have htarget : z * (a ^ (k + 1) * (monicHermite ℂ (k + 1)).eval (b * z)) -
        (ε : ℂ) * (((k : ℂ) + 1) / 2) * (a ^ k * (monicHermite ℂ k).eval (b * z)) =
        a ^ (k + 1 + 1) * (monicHermite ℂ (k + 1 + 1)).eval (b * z) := by
      rw [show k + 1 + 1 = k + 2 by omega, monicHermite_add_two]
      simp only [eval_sub, eval_mul, eval_X, eval_C]
      calc z * (a ^ (k + 1) * (monicHermite ℂ (k + 1)).eval (b * z)) -
            (ε : ℂ) * (((k : ℂ) + 1) / 2) * (a ^ k * (monicHermite ℂ k).eval (b * z))
          = (a * b) * z * (a ^ (k + 1) * (monicHermite ℂ (k + 1)).eval (b * z)) -
              a ^ 2 * (((k : ℂ) + 1) / 2) * (a ^ k * (monicHermite ℂ k).eval (b * z)) := by
            rw [hab, ha2, one_mul]
        _ = a ^ (k + 2) * (b * z * (monicHermite ℂ (k + 1)).eval (b * z) -
              ((k : ℂ) + 1) / 2 * (monicHermite ℂ k).eval (b * z)) := by
            rw [pow_succ, pow_succ]; ring
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (|c| + ((k + 2 : ℕ) : ℝ) + 1)] with α hα
    have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα
    have hk_lt : |c| + (k : ℝ) + 1 < α := by push_cast at hα; linarith
    have hk1_lt : |c| + ((k + 1 : ℕ) : ℝ) + 1 < α := by push_cast at hα ⊢; linarith
    have h0 := ringChoose_symm_jacobi_complex_ne_zero hε k hk_lt
    have h1 : Ring.choose (2 * (((ε * α + c : ℝ) : ℂ)) + 2 * (k : ℂ) + 2) (k + 1) ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_one, mul_add, add_assoc] using
        ringChoose_symm_jacobi_complex_ne_zero hε (k + 1) hk1_lt
    have h2 : Ring.choose (2 * (((ε * α + c : ℝ) : ℂ)) + 2 * (k : ℂ) + 4) (k + 2) ≠ 0 := by
      convert ringChoose_symm_jacobi_complex_ne_zero hε (k + 2) hα using 2; push_cast; ring
    have hden := two_mul_add_symm_jacobi_ne_zero hε k hk_lt
    have hrec := congrArg (eval (z / (Real.sqrt α : ℂ)))
      (monicJacobi_symm_add_two h0 h1 h2 hden)
    simp only [eval_sub, eval_mul, eval_X, eval_C] at hrec
    rw [show k + 1 + 1 = k + 2 by omega, ← sqrt_pow_eq_rpow_div_two hα_pos.le (k + 2),
      ← sqrt_pow_eq_rpow_div_two hα_pos.le (k + 1), ← sqrt_pow_eq_rpow_div_two hα_pos.le k, hrec]
    have hs_ne : (Real.sqrt α : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα_pos).ne'
    have hs_sq : ((Real.sqrt α ^ (k + 2) : ℝ) : ℂ) =
        (α : ℂ) * ((Real.sqrt α ^ k : ℝ) : ℂ) := by
      norm_cast; rw [pow_succ, pow_succ, mul_assoc, ← sq, Real.sq_sqrt hα_pos.le, mul_comm]
    have hs_step : ((Real.sqrt α ^ (k + 2) : ℝ) : ℂ) =
        (Real.sqrt α : ℂ) * ((Real.sqrt α ^ (k + 1) : ℝ) : ℂ) := by
      norm_cast; rw [pow_succ']
    rw [mul_sub, hs_step,
      show (Real.sqrt α : ℂ) * ((Real.sqrt α ^ (k + 1) : ℝ) : ℂ) *
          (z / (Real.sqrt α : ℂ) *
            (monicJacobi ℂ ((ε * α + c : ℝ) : ℂ) ((ε * α + c : ℝ) : ℂ) (k + 1)).eval
              (z / (Real.sqrt α : ℂ))) =
        ((Real.sqrt α : ℂ) * (z / (Real.sqrt α : ℂ))) *
          (((Real.sqrt α ^ (k + 1) : ℝ) : ℂ) *
            (monicJacobi ℂ ((ε * α + c : ℝ) : ℂ) ((ε * α + c : ℝ) : ℂ) (k + 1)).eval
              (z / (Real.sqrt α : ℂ))) by ring,
      mul_div_cancel₀ _ hs_ne]
    congr 1
    rw [← hs_step, hs_sq]; push_cast; ring

/-- Complex positive-parameter symmetric monic Jacobi-to-Hermite confluence limit with shift
`c : ℝ`: for every `z : ℂ` and `n : ℕ`,
`α ^ (n / 2) * \widehat{P}_n^{(α + c, α + c)}(z / \sqrt{α}) → \widehat{H}_n(z)` as `α → +∞`. -/
theorem tendsto_monicJacobi_symm_to_monicHermite_complex_shift (c : ℝ) (z : ℂ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (monicJacobi ℂ ((α + c : ℝ) : ℂ) ((α + c : ℝ) : ℂ) n).eval (z / (Real.sqrt α : ℂ)))
      atTop (𝓝 ((monicHermite ℂ n).eval z)) := by
  simpa using (tendsto_monicJacobi_symm_pair (ε := 1) (a := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) c z n).1

/-- Complex unshifted positive-parameter symmetric monic Jacobi-to-Hermite confluence limit:
`α ^ (n / 2) * \widehat{P}_n^{(α, α)}(z / \sqrt{α}) → \widehat{H}_n(z)` as `α → +∞`. -/
theorem tendsto_monicJacobi_symm_to_monicHermite_complex (z : ℂ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (monicJacobi ℂ (α : ℂ) (α : ℂ) n).eval (z / (Real.sqrt α : ℂ)))
      atTop (𝓝 ((monicHermite ℂ n).eval z)) := by
  simpa using tendsto_monicJacobi_symm_to_monicHermite_complex_shift 0 z n

/-- Real positive-parameter symmetric monic Jacobi-to-Hermite confluence limit with shift `c : ℝ`:
for all `x : ℝ` and `n : ℕ`,
`α ^ (n / 2) * \widehat{P}_n^{(α + c, α + c)}(x / \sqrt{α}) → \widehat{H}_n(x)` as `α → +∞`. -/
theorem tendsto_monicJacobi_symm_to_monicHermite_shift (c x : ℝ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦
        α ^ ((n : ℝ) / 2) * (monicJacobi ℝ (α + c) (α + c) n).eval (x / Real.sqrt α))
      atTop (𝓝 ((monicHermite ℝ n).eval x)) := by
  have hcpx := (Complex.continuous_re.tendsto _).comp
    (tendsto_monicJacobi_symm_to_monicHermite_complex_shift c (x : ℂ) n)
  rw [← ofReal_eval_monicHermite, Complex.ofReal_re] at hcpx
  refine hcpx.congr fun α ↦ ?_
  change (((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
      (monicJacobi ℂ ((α + c : ℝ) : ℂ) ((α + c : ℝ) : ℂ) n).eval
        ((x : ℂ) / (Real.sqrt α : ℂ))).re = _
  rw [← Complex.ofReal_div, ← ofReal_eval_monicJacobi, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Real unshifted positive-parameter symmetric monic Jacobi-to-Hermite confluence limit:
`α ^ (n / 2) * \widehat{P}_n^{(α, α)}(x / \sqrt{α}) → \widehat{H}_n(x)` as `α → +∞`. -/
theorem tendsto_monicJacobi_symm_to_monicHermite (x : ℝ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ α ^ ((n : ℝ) / 2) * (monicJacobi ℝ α α n).eval (x / Real.sqrt α))
      atTop (𝓝 ((monicHermite ℝ n).eval x)) := by
  simpa using tendsto_monicJacobi_symm_to_monicHermite_shift 0 x n

/-- Complex negative-parameter symmetric monic Jacobi-to-Hermite confluence limit with shift
`c : ℝ`: for every `z : ℂ` and `n : ℕ`, as `α → +∞`,
`α ^ (n / 2) * \widehat{P}_n^{(-α + c, -α + c)}(z / \sqrt{α})` converges to
`(-\mathrm{i}) ^ n \widehat{H}_n(\mathrm{i} z)`. -/
theorem tendsto_monicJacobi_symm_neg_to_monicHermite_complex_shift (c : ℝ) (z : ℂ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (monicJacobi ℂ ((-α + c : ℝ) : ℂ) ((-α + c : ℝ) : ℂ) n).eval (z / (Real.sqrt α : ℂ)))
      atTop (𝓝 ((-Complex.I) ^ n * (monicHermite ℂ n).eval (Complex.I * z))) := by
  have hab : (-Complex.I) * Complex.I = 1 := by simp
  have ha2 : (-Complex.I) ^ 2 = ((-1 : ℝ) : ℂ) := by simp [sq]
  simpa [neg_one_mul] using (tendsto_monicJacobi_symm_pair (ε := -1) (a := -Complex.I)
    (b := Complex.I) (by norm_num) hab ha2 c z n).1

/-- Complex unshifted negative-parameter symmetric monic Jacobi-to-Hermite confluence limit:
`α ^ (n / 2) * \widehat{P}_n^{(-α, -α)}(z / \sqrt{α})` converges to
`(-\mathrm{i}) ^ n \widehat{H}_n(\mathrm{i} z)` as `α → +∞`. -/
theorem tendsto_monicJacobi_symm_neg_to_monicHermite_complex (z : ℂ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (monicJacobi ℂ (-(α : ℂ)) (-(α : ℂ)) n).eval (z / (Real.sqrt α : ℂ)))
      atTop (𝓝 ((-Complex.I) ^ n * (monicHermite ℂ n).eval (Complex.I * z))) := by
  simpa using tendsto_monicJacobi_symm_neg_to_monicHermite_complex_shift 0 z n

/-- Real-argument negative-parameter symmetric monic Jacobi-to-Hermite confluence limit with shift
`c : ℝ`, casting `\widehat{P}_n^{(-α + c, -α + c)}(x / \sqrt{α})` to `ℂ`: as `α → +∞`, the rescaled
values converge to `(-\mathrm{i}) ^ n \widehat{H}_n(\mathrm{i} x)`. -/
theorem tendsto_monicJacobi_symm_neg_to_monicHermite_shift (c x : ℝ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (((monicJacobi ℝ (-α + c) (-α + c) n).eval (x / Real.sqrt α) : ℝ) : ℂ))
      atTop (𝓝 ((-Complex.I) ^ n * (monicHermite ℂ n).eval (Complex.I * (x : ℂ)))) := by
  refine (tendsto_monicJacobi_symm_neg_to_monicHermite_complex_shift c (x : ℂ) n).congr fun α ↦ ?_
  rw [ofReal_eval_monicJacobi, Complex.ofReal_div]

/-- Real-argument unshifted negative-parameter symmetric monic Jacobi-to-Hermite confluence limit,
casting `\widehat{P}_n^{(-α, -α)}(x / \sqrt{α})` to `ℂ`. -/
theorem tendsto_monicJacobi_symm_neg_to_monicHermite (x : ℝ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ ((α ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (((monicJacobi ℝ (-α) (-α) n).eval (x / Real.sqrt α) : ℝ) : ℂ))
      atTop (𝓝 ((-Complex.I) ^ n * (monicHermite ℂ n).eval (Complex.I * (x : ℂ)))) := by
  simpa using tendsto_monicJacobi_symm_neg_to_monicHermite_shift 0 x n

end JacobiToHermite

/-! ### Section 4: Monic Laguerre-to-Hermite Confluence Limits -/

section LaguerreToHermite

private lemma tendsto_sub_div_sqrt_two_mul (ε : ℝ) (z : ℂ) (r : ℝ) :
    Tendsto (fun α : ℝ ↦ (ε : ℂ) * z - ((r / Real.sqrt (2 * α) : ℝ) : ℂ))
      atTop (𝓝 ((ε : ℂ) * z)) := by
  have h0 := tendsto_ofReal (tendsto_const_nhds (x := r).div_atTop tendsto_sqrt_two_mul_atTop)
  rw [Complex.ofReal_zero] at h0
  simpa using (tendsto_const_nhds (x := (ε : ℂ) * z)).sub h0

private lemma tendsto_monicLaguerre_pair {ε : ℝ} {a b : ℂ}
    (hab : a * b = (ε : ℂ)) (ha2 : a ^ 2 = (ε : ℂ)) (c : ℝ) (z : ℂ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ (((2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        (monicLaguerre ℂ ((ε * α + c : ℝ) : ℂ) n).eval
          ((ε : ℂ) * (Real.sqrt (2 * α) : ℂ) * z + (ε : ℂ) * (α : ℂ)))
      atTop (𝓝 (a ^ n * (monicHermite ℂ n).eval (b * z))) ∧
    Tendsto (fun α : ℝ ↦ (((2 * α) ^ (((n + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        (monicLaguerre ℂ ((ε * α + c : ℝ) : ℂ) (n + 1)).eval
          ((ε : ℂ) * (Real.sqrt (2 * α) : ℂ) * z + (ε : ℂ) * (α : ℂ)))
      atTop (𝓝 (a ^ (n + 1) * (monicHermite ℂ (n + 1)).eval (b * z))) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [Nat.cast_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, inv_one, one_mul,
        monicLaguerre_zero, eval_one, pow_zero, monicHermite_zero]
      exact tendsto_const_nhds
    · have hshift : Tendsto (fun α : ℝ ↦ (ε : ℂ) * z - (((c + 1) / Real.sqrt (2 * α) : ℝ) : ℂ))
          atTop (𝓝 (a ^ (0 + 1) * (monicHermite ℂ (0 + 1)).eval (b * z))) := by
        have htarget : (ε : ℂ) * z = a ^ (0 + 1) * (monicHermite ℂ (0 + 1)).eval (b * z) := by
          rw [zero_add, pow_one, monicHermite_one, eval_X, ← mul_assoc, hab]
        exact htarget ▸ tendsto_sub_div_sqrt_two_mul ε z (c + 1)
      refine hshift.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      have h2α : 0 < 2 * α := by linarith
      have hs_ne : (Real.sqrt (2 * α) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2α).ne'
      rw [zero_add, ← sqrt_pow_eq_rpow_div_two h2α.le 1, pow_one, monicLaguerre_one, eval_sub,
        eval_X, eval_C]
      push_cast; field_simp [hs_ne]; ring
  | succ k ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, ?_⟩
    have hc1 := tendsto_sub_div_sqrt_two_mul ε z (2 * (k : ℝ) + c + 3)
    have hc2_real : Tendsto (fun α : ℝ ↦
        ((k : ℝ) + 1) * (ε / 2 + (c + (k : ℝ) + 1) / (2 * α)))
        atTop (𝓝 (ε * (((k : ℝ) + 1) / 2))) := by
      have h0 : Tendsto (fun α : ℝ ↦ (c + (k : ℝ) + 1) / (2 * α)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)
      have hm := (tendsto_const_nhds (x := (k : ℝ) + 1)).mul
        ((tendsto_const_nhds (x := ε / 2)).add h0)
      rw [show ((k : ℝ) + 1) * (ε / 2 + 0) = ε * (((k : ℝ) + 1) / 2) by ring] at hm
      exact hm
    have hc2 := tendsto_ofReal hc2_real
    rw [show ((ε * (((k : ℝ) + 1) / 2) : ℝ) : ℂ) = (ε : ℂ) * (((k : ℂ) + 1) / 2) by
      push_cast; rfl] at hc2
    have hlim := (hc1.mul ih1).sub (hc2.mul ih0)
    have htarget :
        (ε : ℂ) * z * (a ^ (k + 1) * (monicHermite ℂ (k + 1)).eval (b * z)) -
          (ε : ℂ) * (((k : ℂ) + 1) / 2) * (a ^ k * (monicHermite ℂ k).eval (b * z)) =
        a ^ (k + 1 + 1) * (monicHermite ℂ (k + 1 + 1)).eval (b * z) := by
      rw [show k + 1 + 1 = k + 2 by omega, monicHermite_add_two]
      simp only [eval_sub, eval_mul, eval_X, eval_C]
      calc (ε : ℂ) * z * (a ^ (k + 1) * (monicHermite ℂ (k + 1)).eval (b * z)) -
            (ε : ℂ) * (((k : ℂ) + 1) / 2) * (a ^ k * (monicHermite ℂ k).eval (b * z))
          = (a * b) * z * (a ^ (k + 1) * (monicHermite ℂ (k + 1)).eval (b * z)) -
              a ^ 2 * (((k : ℂ) + 1) / 2) * (a ^ k * (monicHermite ℂ k).eval (b * z)) := by
            rw [hab, ha2]
        _ = a ^ (k + 2) * (b * z * (monicHermite ℂ (k + 1)).eval (b * z) -
              ((k : ℂ) + 1) / 2 * (monicHermite ℂ k).eval (b * z)) := by
            rw [pow_succ, pow_succ]; ring
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    have h2α : 0 < 2 * α := by linarith
    set W : ℂ := (ε : ℂ) * (Real.sqrt (2 * α) : ℂ) * z + (ε : ℂ) * (α : ℂ)
    set γ : ℂ := ((ε * α + c : ℝ) : ℂ)
    have hrec := congrArg (eval W) (monicLaguerre_add_two ℂ γ k)
    simp only [eval_sub, eval_mul, eval_X, eval_C] at hrec
    rw [show k + 1 + 1 = k + 2 by omega, ← sqrt_pow_eq_rpow_div_two h2α.le (k + 2),
      ← sqrt_pow_eq_rpow_div_two h2α.le (k + 1), ← sqrt_pow_eq_rpow_div_two h2α.le k, hrec]
    have hs_ne : (Real.sqrt (2 * α) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2α).ne'
    have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hs_step : (((Real.sqrt (2 * α) ^ (k + 2) : ℝ) : ℂ))⁻¹ =
        (Real.sqrt (2 * α) : ℂ)⁻¹ * (((Real.sqrt (2 * α) ^ (k + 1) : ℝ) : ℂ))⁻¹ := by
      rw [← mul_inv]; congr 1; norm_cast; rw [pow_succ']
    have hs_sq : (((Real.sqrt (2 * α) ^ (k + 2) : ℝ) : ℂ))⁻¹ =
        (2 * (α : ℂ))⁻¹ * (((Real.sqrt (2 * α) ^ k : ℝ) : ℂ))⁻¹ := by
      rw [← mul_inv]; congr 1; norm_cast
      rw [pow_succ, pow_succ, mul_assoc, ← sq, Real.sq_sqrt h2α.le, mul_comm]
    have hterm1 : (Real.sqrt (2 * α) : ℂ)⁻¹ * (W - (2 * (k : ℂ) + γ + 3)) =
        (ε : ℂ) * z - (((2 * (k : ℝ) + c + 3) / Real.sqrt (2 * α) : ℝ) : ℂ) := by
      dsimp only [W, γ]; push_cast; field_simp [hs_ne]; ring
    have hterm2 : (2 * (α : ℂ))⁻¹ * (((k : ℂ) + 1) * ((k : ℂ) + 1 + γ)) =
        ((((k : ℝ) + 1) * (ε / 2 + (c + (k : ℝ) + 1) / (2 * α)) : ℝ) : ℂ) := by
      dsimp only [γ]; push_cast; field_simp [hα_ne]; ring
    rw [mul_sub, hs_step,
      show (Real.sqrt (2 * α) : ℂ)⁻¹ * (((Real.sqrt (2 * α) ^ (k + 1) : ℝ) : ℂ))⁻¹ *
          ((W - (2 * (k : ℂ) + γ + 3)) * (monicLaguerre ℂ γ (k + 1)).eval W) =
        ((Real.sqrt (2 * α) : ℂ)⁻¹ * (W - (2 * (k : ℂ) + γ + 3))) *
          ((((Real.sqrt (2 * α) ^ (k + 1) : ℝ) : ℂ))⁻¹ * (monicLaguerre ℂ γ (k + 1)).eval W) by
            ring,
      hterm1]
    congr 1
    rw [← hs_step, hs_sq,
      show (2 * (α : ℂ))⁻¹ * (((Real.sqrt (2 * α) ^ k : ℝ) : ℂ))⁻¹ *
          (((k : ℂ) + 1) * ((k : ℂ) + 1 + γ) * (monicLaguerre ℂ γ k).eval W) =
        ((2 * (α : ℂ))⁻¹ * (((k : ℂ) + 1) * ((k : ℂ) + 1 + γ))) *
          ((((Real.sqrt (2 * α) ^ k : ℝ) : ℂ))⁻¹ * (monicLaguerre ℂ γ k).eval W) by ring,
      hterm2]

/-- Complex positive-parameter monic Laguerre-to-Hermite confluence limit with shift `c : ℝ`:
for every `z : ℂ` and `n : ℕ`,
`(2α)^{-n/2} \widehat{L}_n^{(α + c)}(\sqrt{2α}\, z + α) → \widehat{H}_n(z)` as `α → +∞`. -/
theorem tendsto_monicLaguerre_to_monicHermite_complex_shift (c : ℝ) (z : ℂ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ (((2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        (monicLaguerre ℂ ((α + c : ℝ) : ℂ) n).eval ((Real.sqrt (2 * α) : ℂ) * z + (α : ℂ)))
      atTop (𝓝 ((monicHermite ℂ n).eval z)) := by
  simpa using (tendsto_monicLaguerre_pair (ε := 1) (a := 1) (b := 1)
    (by norm_num) (by norm_num) c z n).1

/-- Complex unshifted positive-parameter monic Laguerre-to-Hermite confluence limit:
`(2α)^{-n/2} \widehat{L}_n^{(α)}(\sqrt{2α}\, z + α) → \widehat{H}_n(z)` as `α → +∞`. -/
theorem tendsto_monicLaguerre_to_monicHermite_complex (z : ℂ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ (((2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        (monicLaguerre ℂ (α : ℂ) n).eval ((Real.sqrt (2 * α) : ℂ) * z + (α : ℂ)))
      atTop (𝓝 ((monicHermite ℂ n).eval z)) := by
  simpa using tendsto_monicLaguerre_to_monicHermite_complex_shift 0 z n

/-- Real positive-parameter monic Laguerre-to-Hermite confluence limit with shift `c : ℝ`:
for all `x : ℝ` and `n : ℕ`,
`((2 * α) ^ (n / 2))⁻¹ * \widehat{L}_n^{(α + c)}(\sqrt{2α}\, x + α) → \widehat{H}_n(x)` as
`α → +∞` (note `y⁻¹ = 1 / y` via `one_div`, and `((2 * α) ^ (n / 2))⁻¹ = (2 * α) ^ (-n / 2)` for
`0 ≤ α`). -/
theorem tendsto_monicLaguerre_to_monicHermite_shift (c x : ℝ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ ((2 * α) ^ ((n : ℝ) / 2))⁻¹ *
        (monicLaguerre ℝ (α + c) n).eval (Real.sqrt (2 * α) * x + α))
      atTop (𝓝 ((monicHermite ℝ n).eval x)) := by
  have hcpx := (Complex.continuous_re.tendsto _).comp
    (tendsto_monicLaguerre_to_monicHermite_complex_shift c (x : ℂ) n)
  rw [← ofReal_eval_monicHermite, Complex.ofReal_re] at hcpx
  refine hcpx.congr fun α ↦ ?_
  change ((((2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
      (monicLaguerre ℂ ((α + c : ℝ) : ℂ) n).eval
        ((Real.sqrt (2 * α) : ℂ) * (x : ℂ) + (α : ℂ))).re = _
  have harg : (Real.sqrt (2 * α) : ℂ) * (x : ℂ) + (α : ℂ) =
      ((Real.sqrt (2 * α) * x + α : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, ← ofReal_eval_monicLaguerre, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Real unshifted positive-parameter monic Laguerre-to-Hermite confluence limit:
`((2 * α) ^ (n / 2))⁻¹ * \widehat{L}_n^{(α)}(\sqrt{2α}\, x + α) → \widehat{H}_n(x)` as `α → +∞`. -/
theorem tendsto_monicLaguerre_to_monicHermite (x : ℝ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦
        ((2 * α) ^ ((n : ℝ) / 2))⁻¹ * (monicLaguerre ℝ α n).eval (Real.sqrt (2 * α) * x + α))
      atTop (𝓝 ((monicHermite ℝ n).eval x)) := by
  simpa using tendsto_monicLaguerre_to_monicHermite_shift 0 x n

/-- Complex negative-parameter monic Laguerre-to-Hermite confluence limit with shift `c : ℝ`:
for every `z : ℂ` and `n : ℕ`, as `α → +∞`,
`(2α)^{-n/2} \widehat{L}_n^{(-α + c)}(-\sqrt{2α}\, z - α)` converges to
`\mathrm{i} ^ n \widehat{H}_n(\mathrm{i} z)`. -/
theorem tendsto_monicLaguerre_neg_to_monicHermite_complex_shift (c : ℝ) (z : ℂ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ (((2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        (monicLaguerre ℂ ((-α + c : ℝ) : ℂ) n).eval (-(Real.sqrt (2 * α) : ℂ) * z - (α : ℂ)))
      atTop (𝓝 (Complex.I ^ n * (monicHermite ℂ n).eval (Complex.I * z))) := by
  have hab : Complex.I * Complex.I = ((-1 : ℝ) : ℂ) := by simp
  have ha2 : Complex.I ^ 2 = ((-1 : ℝ) : ℂ) := by simp [sq]
  have h := (tendsto_monicLaguerre_pair (ε := -1) (a := Complex.I) (b := Complex.I)
    hab ha2 c z n).1
  refine h.congr fun α ↦ ?_
  rw [neg_one_mul]; congr 2; push_cast; ring

/-- Complex unshifted negative-parameter monic Laguerre-to-Hermite confluence limit:
`(2α)^{-n/2} \widehat{L}_n^{(-α)}(-\sqrt{2α}\, z - α)` converges to
`\mathrm{i} ^ n \widehat{H}_n(\mathrm{i} z)` as `α → +∞`. -/
theorem tendsto_monicLaguerre_neg_to_monicHermite_complex (z : ℂ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ (((2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        (monicLaguerre ℂ (-(α : ℂ)) n).eval (-(Real.sqrt (2 * α) : ℂ) * z - (α : ℂ)))
      atTop (𝓝 (Complex.I ^ n * (monicHermite ℂ n).eval (Complex.I * z))) := by
  simpa using tendsto_monicLaguerre_neg_to_monicHermite_complex_shift 0 z n

/-- Real-argument negative-parameter monic Laguerre-to-Hermite confluence limit with shift `c : ℝ`,
casting `\widehat{L}_n^{(-α + c)}(-\sqrt{2α}\, x - α)` to `ℂ`: as `α → +∞`, the rescaled values
converge to `\mathrm{i} ^ n \widehat{H}_n(\mathrm{i} x)`. -/
theorem tendsto_monicLaguerre_neg_to_monicHermite_shift (c x : ℝ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ (((2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        (((monicLaguerre ℝ (-α + c) n).eval (-Real.sqrt (2 * α) * x - α) : ℝ) : ℂ))
      atTop (𝓝 (Complex.I ^ n * (monicHermite ℂ n).eval (Complex.I * (x : ℂ)))) := by
  refine (tendsto_monicLaguerre_neg_to_monicHermite_complex_shift c (x : ℂ) n).congr fun α ↦ ?_
  rw [ofReal_eval_monicLaguerre]; congr 2; push_cast; ring

/-- Real-argument unshifted negative-parameter monic Laguerre-to-Hermite confluence limit, casting
`\widehat{L}_n^{(-α)}(-\sqrt{2α}\, x - α)` to `ℂ`. -/
theorem tendsto_monicLaguerre_neg_to_monicHermite (x : ℝ) (n : ℕ) :
    Tendsto (fun α : ℝ ↦ (((2 * α) ^ ((n : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        (((monicLaguerre ℝ (-α) n).eval (-Real.sqrt (2 * α) * x - α) : ℝ) : ℂ))
      atTop (𝓝 (Complex.I ^ n * (monicHermite ℂ n).eval (Complex.I * (x : ℂ)))) := by
  simpa using tendsto_monicLaguerre_neg_to_monicHermite_shift 0 x n

end LaguerreToHermite

/-! ### Section 5: Sharpness of the Centering Shift and Degree-`2` Witnesses -/

section SharpnessAndWitnesses

/-- Sharpness of the `+α` centering shift in the positive-parameter Laguerre-to-Hermite limit:
omitting `+α` at degree `1` makes `((2 * α) ^ (1 / 2))⁻¹ * \widehat{L}_1^{(α + c)}(\sqrt{2α}\, x)`
diverge to `-∞` as `α → +∞` for all `c, x : ℝ`. -/
theorem tendsto_monicLaguerre_one_uncentered_atBot (c x : ℝ) :
    Tendsto (fun α : ℝ ↦
        ((2 * α) ^ ((1 : ℝ) / 2))⁻¹ * (monicLaguerre ℝ (α + c) 1).eval (Real.sqrt (2 * α) * x))
      atTop atBot := by
  have hbounded : Tendsto (fun α : ℝ ↦ x - (c + 1) / Real.sqrt (2 * α)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub
      (tendsto_const_nhds.div_atTop tendsto_sqrt_two_mul_atTop)
  have hbot : Tendsto (fun α : ℝ ↦ -(Real.sqrt (2 * α) / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_sqrt_two_mul_atTop.atTop_div_const zero_lt_two)
  refine (hbounded.add_atBot hbot).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have h2α : 0 < 2 * α := by linarith
  have hs_pos : 0 < Real.sqrt (2 * α) := Real.sqrt_pos.mpr h2α
  have hsq : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt h2α.le
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, ← sqrt_pow_eq_rpow_div_two h2α.le 1, pow_one,
    monicLaguerre_one, eval_sub, eval_X, eval_C]
  field_simp [hs_pos.ne']
  linear_combination -hsq

/-- Sharpness of the `-α` centering shift in the negative-parameter Laguerre-to-Hermite limit:
omitting `-α` at degree `1` makes
`((2 * α) ^ (1 / 2))⁻¹ * \widehat{L}_1^{(-α + c)}(-\sqrt{2α}\, x)` diverge to `+∞` as `α → +∞` for
all `c, x : ℝ`. -/
theorem tendsto_monicLaguerre_neg_one_uncentered_atTop (c x : ℝ) :
    Tendsto (fun α : ℝ ↦
        ((2 * α) ^ ((1 : ℝ) / 2))⁻¹ * (monicLaguerre ℝ (-α + c) 1).eval (-Real.sqrt (2 * α) * x))
      atTop atTop := by
  have hbounded : Tendsto (fun α : ℝ ↦ -x - (c + 1) / Real.sqrt (2 * α)) atTop (𝓝 (-x)) := by
    simpa using (tendsto_const_nhds (x := -x)).sub
      (tendsto_const_nhds.div_atTop tendsto_sqrt_two_mul_atTop)
  have htop : Tendsto (fun α : ℝ ↦ Real.sqrt (2 * α) / 2) atTop atTop :=
    tendsto_sqrt_two_mul_atTop.atTop_div_const zero_lt_two
  refine (hbounded.add_atTop htop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have h2α : 0 < 2 * α := by linarith
  have hs_pos : 0 < Real.sqrt (2 * α) := Real.sqrt_pos.mpr h2α
  have hsq : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt h2α.le
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, ← sqrt_pow_eq_rpow_div_two h2α.le 1, pow_one,
    monicLaguerre_one, eval_sub, eval_X, eval_C]
  field_simp [hs_pos.ne']
  linear_combination hsq

/-- Complex uncentered divergence at degree `1`: for every `c : ℝ` and `z : ℂ`, the uncentered
rescaled polynomial `((2 * α) ^ (1 / 2))⁻¹ * \widehat{L}_1^{(-α + c)}(-\sqrt{2α}\, z)` has no finite
limit in `ℂ` as `α → +∞`. -/
theorem not_exists_tendsto_monicLaguerre_neg_one_uncentered_complex (c : ℝ) (z : ℂ) :
    ¬ ∃ w : ℂ, Tendsto (fun α : ℝ ↦ (((2 * α) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        (monicLaguerre ℂ ((-α + c : ℝ) : ℂ) 1).eval (-(Real.sqrt (2 * α) : ℂ) * z))
      atTop (𝓝 w) := by
  rintro ⟨w, hw⟩
  have hre : Tendsto (fun α : ℝ ↦ ((2 * α) ^ ((1 : ℝ) / 2))⁻¹ *
      (monicLaguerre ℝ (-α + c) 1).eval (-Real.sqrt (2 * α) * z.re)) atTop (𝓝 w.re) := by
    refine ((Complex.continuous_re.tendsto w).comp hw).congr fun α ↦ ?_
    change ((((2 * α) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        (monicLaguerre ℂ ((-α + c : ℝ) : ℂ) 1).eval (-(Real.sqrt (2 * α) : ℂ) * z)).re = _
    rw [monicLaguerre_one, monicLaguerre_one]
    simp only [eval_sub, eval_X, eval_C, ← Complex.ofReal_inv]
    rw [Complex.re_ofReal_mul]
    congr 1
    simp [Complex.sub_re, Complex.mul_re]
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_monicLaguerre_neg_one_uncentered_atTop c z.re) _ hre

/-- Explicit degree-`2` evaluation of the shifted monic Jacobi-to-Laguerre limit:
`β ^ 2 * \widehat{P}_2^{(α, β + d)}(1 - 2 x / β) → 4 (x ^ 2 - (2α + 4) x + (α + 1)(α + 2))`. -/
theorem tendsto_monicJacobi_to_monicLaguerre_two_witness (α d x : ℝ) :
    Tendsto (fun β : ℝ ↦ β ^ 2 * (monicJacobi ℝ α (β + d) 2).eval (1 - 2 * x / β))
      atTop (𝓝 (4 * (x ^ 2 - (2 * α + 4) * x + (α + 1) * (α + 2)))) := by
  have h := tendsto_monicJacobi_to_monicLaguerre_shift α d x 2
  have hrhs : (-2 : ℝ) ^ 2 * (monicLaguerre ℝ α 2).eval x =
      4 * (x ^ 2 - (2 * α + 4) * x + (α + 1) * (α + 2)) := by
    rw [monicLaguerre_two]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  rwa [hrhs] at h

/-- Explicit degree-`2` evaluation of the positive-parameter symmetric monic Jacobi-to-Hermite
limit: `α * \widehat{P}_2^{(α + c, α + c)}(x / \sqrt{α}) → x ^ 2 - 1 / 2` as `α → +∞`. -/
theorem tendsto_monicJacobi_symm_to_monicHermite_two_witness (c x : ℝ) :
    Tendsto (fun α : ℝ ↦ α * (monicJacobi ℝ (α + c) (α + c) 2).eval (x / Real.sqrt α))
      atTop (𝓝 (x ^ 2 - 1 / 2)) := by
  have h := tendsto_monicJacobi_symm_to_monicHermite_shift c x 2
  rw [monicHermite_two] at h
  simp only [eval_sub, eval_pow, eval_X, eval_C] at h
  exact h.congr fun α ↦ by rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

/-- Explicit degree-`2` evaluation of the negative-parameter symmetric monic Jacobi-to-Hermite
limit, exhibiting the sign flip `-1 / 2 ↦ +1 / 2`:
`α * \widehat{P}_2^{(-α + c, -α + c)}(z / \sqrt{α}) → z ^ 2 + 1 / 2` as `α → +∞`. -/
theorem tendsto_monicJacobi_symm_neg_to_monicHermite_two_witness (c : ℝ) (z : ℂ) :
    Tendsto (fun α : ℝ ↦
        (α : ℂ) * (monicJacobi ℂ ((-α + c : ℝ) : ℂ) ((-α + c : ℝ) : ℂ) 2).eval
          (z / (Real.sqrt α : ℂ)))
      atTop (𝓝 (z ^ 2 + 1 / 2)) := by
  have h := tendsto_monicJacobi_symm_neg_to_monicHermite_complex_shift c z 2
  have hrhs : (-Complex.I) ^ 2 * (monicHermite ℂ 2).eval (Complex.I * z) = z ^ 2 + 1 / 2 := by
    rw [monicHermite_two]
    simp only [eval_sub, eval_pow, eval_X, eval_C, mul_pow, neg_sq, Complex.I_sq]; ring
  rw [hrhs] at h
  exact h.congr fun α ↦ by rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

/-- Explicit degree-`2` evaluation of the positive-parameter monic Laguerre-to-Hermite limit:
`(2 * α)⁻¹ * \widehat{L}_2^{(α + c)}(\sqrt{2α}\, x + α) → x ^ 2 - 1 / 2` as `α → +∞`. -/
theorem tendsto_monicLaguerre_to_monicHermite_two_witness (c x : ℝ) :
    Tendsto (fun α : ℝ ↦ (2 * α)⁻¹ * (monicLaguerre ℝ (α + c) 2).eval (Real.sqrt (2 * α) * x + α))
      atTop (𝓝 (x ^ 2 - 1 / 2)) := by
  have h := tendsto_monicLaguerre_to_monicHermite_shift c x 2
  rw [monicHermite_two] at h
  simp only [eval_sub, eval_pow, eval_X, eval_C] at h
  exact h.congr fun α ↦ by rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

/-- Explicit degree-`2` evaluation of the negative-parameter monic Laguerre-to-Hermite limit:
`(2 * α)⁻¹ * \widehat{L}_2^{(-α + c)}(-\sqrt{2α}\, z - α) → z ^ 2 + 1 / 2` as `α → +∞`. -/
theorem tendsto_monicLaguerre_neg_to_monicHermite_two_witness (c : ℝ) (z : ℂ) :
    Tendsto (fun α : ℝ ↦ (2 * (α : ℂ))⁻¹ *
        (monicLaguerre ℂ ((-α + c : ℝ) : ℂ) 2).eval (-(Real.sqrt (2 * α) : ℂ) * z - (α : ℂ)))
      atTop (𝓝 (z ^ 2 + 1 / 2)) := by
  have h := tendsto_monicLaguerre_neg_to_monicHermite_complex_shift c z 2
  have hrhs : Complex.I ^ 2 * (monicHermite ℂ 2).eval (Complex.I * z) = z ^ 2 + 1 / 2 := by
    rw [monicHermite_two]
    simp only [eval_sub, eval_pow, eval_X, eval_C, mul_pow, Complex.I_sq]; ring
  rw [hrhs] at h
  refine h.congr fun α ↦ ?_
  rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]

end SharpnessAndWitnesses

end Polynomial
