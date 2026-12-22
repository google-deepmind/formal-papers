/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Geometry.HyperbolicPolyhedra.IdealTetrahedron
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values

import PaperLib.Analysis.SpecialFunctions.GammaTriplication
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-!
# Bloch–Wigner / Lobachevsky Catalan Identities, Gieseking's Constant, and Rational Barnes G Values

This module establishes connections between `PaperLib.DirichletBeta.catalanConstant` and the
Bloch–Wigner and Lobachevsky functions, defines Gieseking's constant `Real.giesekingConstant`,
proves trigamma values at $1/4, 3/4, 1/3, 2/3, 4/3, 5/6$, and evaluates
$\log G(3/4) - \log G(1/4)$, $\log G(1/3)$, and $\log G(5/6)$ via the $6 \times 6$ rational linear
system for $\int_{(j-1)/6}^{j/6} \log\Gamma(t)\,dt$.

## Main declarations

* `Real.blochWigner_I_eq_dirichletBeta_catalanConstant`,
  `Real.two_mul_lobachevsky_pi_div_four_eq_catalanConstant`,
  `Real.polygamma_one_one_fourth_sub_three_fourths_eq_dirichletBeta`: Bloch–Wigner and Lobachevsky
  representations of `PaperLib.DirichletBeta.catalanConstant` and the trigamma difference at
  $1/4, 3/4$.
* `Real.giesekingConstant`, `Real.giesekingConstant_def`, `Real.giesekingConstant_pos`,
  `Real.giesekingConstant_eq_two_mul_lobachevsky_pi_div_six`,
  `Real.giesekingConstant_eq_blochWigner_exp_I_pi_div_three`,
  `Real.giesekingConstant_eq_polylog_two_exp_im`, `Real.giesekingConstant_eq_tsum_sin_pi_div_three`,
  `Real.giesekingConstant_eq_polygamma_diff`,
  `Real.giesekingConstant_eq_polygamma_two_thirds_four_thirds`, `Real.polygamma_one_one_third`,
  `Real.polygamma_one_five_sixths`: Gieseking's constant, Fourier sine series, and exact trigamma
  values at third and sixth integers.
* `Real.log_barnesG_three_fourths_sub_one_fourth`: exact value of
  $\log G(3/4) - \log G(1/4)$.
* `Real.log_barnesG_one_third_eq_gieseking`, `Real.log_barnesG_one_third`,
  `Real.log_barnesG_five_sixths_eq_gieseking`, `Real.log_barnesG_five_sixths`: exact values of
  $\log G(1/3)$ and $\log G(5/6)$ in terms of Gieseking's constant and $\psi^{(1)}$.

## References

* Vincent Nguyen, *On Some Series Involving Harmonic and Skew-Harmonic Numbers*,
  arXiv:2304.11614 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Catalan's constant identities -/

/-- The Bloch–Wigner dilogarithm at $i$ equals Catalan's constant:
`TauCeti.Polylog.blochWigner Complex.I = PaperLib.DirichletBeta.catalanConstant`. -/
theorem blochWigner_I_eq_dirichletBeta_catalanConstant :
    TauCeti.Polylog.blochWigner Complex.I = PaperLib.DirichletBeta.catalanConstant := by
  rw [TauCeti.Polylog.blochWigner_I, PaperLib.DirichletBeta.catalanConstant_eq_tsum]

/-- Lobachevsky representation of Catalan's constant:
$2\,\Lambda(\pi / 4) = G_{\mathrm{Cat}}$. -/
theorem two_mul_lobachevsky_pi_div_four_eq_catalanConstant :
    2 * HyperbolicSurface.lobachevsky (Real.pi / 4) =
      PaperLib.DirichletBeta.catalanConstant := by
  have hexp : Complex.exp (2 * ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [show 2 * ((Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [← HyperbolicSurface.blochWigner_exp_two_mul_I, hexp,
    blochWigner_I_eq_dirichletBeta_catalanConstant]

/-- Quarter-integer trigamma difference:
$\psi^{(1)}(1/4) - \psi^{(1)}(3/4) = 16\,G_{\mathrm{Cat}}$. -/
theorem polygamma_one_one_fourth_sub_three_fourths_eq_dirichletBeta :
    polygamma 1 (1 / 4) - polygamma 1 (3 / 4) = 16 * PaperLib.DirichletBeta.catalanConstant := by
  let a : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2)
  have h1 := (hasSum_polygamma_of_pos (le_refl 1) (by norm_num : (0 : ℝ) < 1 / 4)).div_const 16
  have h3 := (hasSum_polygamma_of_pos (le_refl 1) (by norm_num : (0 : ℝ) < 3 / 4)).div_const (-16)
  have heven : HasSum (fun k : ℕ ↦ a (2 * k)) (polygamma 1 (1 / 4) / 16) := by
    refine h1.congr_fun fun k ↦ ?_
    dsimp only [a]
    rw [pow_mul, neg_one_sq, one_pow, Nat.factorial_one, Nat.cast_one, mul_one]
    push_cast
    field_simp
    ring
  have hodd : HasSum (fun k : ℕ ↦ a (2 * k + 1)) (polygamma 1 (3 / 4) / (-16)) := by
    refine h3.congr_fun fun k ↦ ?_
    dsimp only [a]
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, Nat.factorial_one, Nat.cast_one, mul_one]
    push_cast
    field_simp
    ring
  have hsum := heven.even_add_odd hodd
  have htsum :
      PaperLib.DirichletBeta.catalanConstant =
        (polygamma 1 (1 / 4) - polygamma 1 (3 / 4)) / 16 := by
    rw [PaperLib.DirichletBeta.catalanConstant_eq_tsum,
      show (∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) = ∑' n : ℕ, a n from
        tsum_congr fun n ↦ by dsimp only [a],
      hsum.tsum_eq]
    ring
  linarith

/-! ### Gieseking's constant and trigamma evaluations at thirds and sixths -/

/-- **Gieseking's constant**, the volume $3\,\Lambda(\pi / 3)$ of the regular ideal hyperbolic
tetrahedron. -/
noncomputable def giesekingConstant : ℝ :=
  3 * HyperbolicSurface.lobachevsky (Real.pi / 3)

/-- Definitional unfolding of `Real.giesekingConstant`. -/
theorem giesekingConstant_def :
    giesekingConstant = 3 * HyperbolicSurface.lobachevsky (Real.pi / 3) :=
  rfl

/-- Strict positivity of Gieseking's constant: `0 < giesekingConstant`. -/
theorem giesekingConstant_pos : 0 < giesekingConstant :=
  mul_pos (by norm_num) HyperbolicSurface.lobachevsky_pi_div_three_pos

/-- Relation to the maximum of the Lobachevsky function:
`giesekingConstant = 2 * HyperbolicSurface.lobachevsky (Real.pi / 6)`. -/
theorem giesekingConstant_eq_two_mul_lobachevsky_pi_div_six :
    giesekingConstant = 2 * HyperbolicSurface.lobachevsky (Real.pi / 6) := by
  rw [giesekingConstant_def, HyperbolicSurface.two_mul_lobachevsky_pi_div_six_eq]

/-- Gieseking's constant equals the Bloch–Wigner dilogarithm at $e^{i\pi/3}$. -/
theorem giesekingConstant_eq_blochWigner_exp_I_pi_div_three :
    giesekingConstant =
      TauCeti.Polylog.blochWigner (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) := by
  rw [giesekingConstant_def, TauCeti.Polylog.blochWigner_exp_pi_div_three_mul_I]

/-- Gieseking's constant equals $\mathrm{Im}\,\mathrm{Li}_2(e^{i\pi/3})$. -/
theorem giesekingConstant_eq_polylog_two_exp_im :
    giesekingConstant =
      (TauCeti.Polylog.polylog 2 (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I))).im := by
  rw [giesekingConstant_eq_blochWigner_exp_I_pi_div_three, TauCeti.Polylog.blochWigner_def,
    Complex.norm_exp_ofReal_mul_I, Real.log_one, mul_zero, add_zero]

private lemma hasSum_sin_pi_div_three_div_sq :
    HasSum (fun n : ℕ ↦ Real.sin (((n : ℝ) + 1) * (Real.pi / 3)) / (((n : ℝ) + 1) ^ 2))
      giesekingConstant := by
  let z : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
  have hz_norm : ‖z‖ ≤ 1 := by
    dsimp only [z]
    rw [show ((Real.pi / 3 : ℝ) : ℂ) * Complex.I = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I from rfl,
      Complex.norm_exp_ofReal_mul_I]
  have hsum := Complex.imCLM.hasSum (TauCeti.Polylog.hasSum_polylog_two hz_norm)
  change HasSum (fun b : ℕ ↦ (z ^ (b + 1) / ((b : ℂ) + 1) ^ 2).im)
    (TauCeti.Polylog.polylog 2 z).im at hsum
  rw [← giesekingConstant_eq_polylog_two_exp_im] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hzpow : z ^ (n + 1) =
      Complex.exp ((((n : ℝ) + 1) * (Real.pi / 3) : ℝ) * Complex.I) := by
    dsimp only [z]
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hden : ((n : ℂ) + 1) ^ 2 = ((((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hzpow, hden, Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]

/-- Fourier sine series for Gieseking's constant:
$3\,\Lambda(\pi / 3) = \sum_{n=0}^{\infty} \frac{\sin((n + 1)\pi/3)}{(n + 1)^2}$. -/
theorem giesekingConstant_eq_tsum_sin_pi_div_three :
    giesekingConstant =
      ∑' n : ℕ, Real.sin (((n : ℝ) + 1) * (Real.pi / 3)) / (((n : ℝ) + 1) ^ 2) :=
  hasSum_sin_pi_div_three_div_sq.tsum_eq.symm

private lemma tsum_eq_sum_mod_six {f : ℕ → ℝ} {S₀ S₁ S₂ S₃ S₄ S₅ : ℝ}
    (hf : Summable f)
    (h₀ : HasSum (fun j : ℕ ↦ f (6 * j)) S₀)
    (h₁ : HasSum (fun j : ℕ ↦ f (6 * j + 1)) S₁)
    (h₂ : HasSum (fun j : ℕ ↦ f (6 * j + 2)) S₂)
    (h₃ : HasSum (fun j : ℕ ↦ f (6 * j + 3)) S₃)
    (h₄ : HasSum (fun j : ℕ ↦ f (6 * j + 4)) S₄)
    (h₅ : HasSum (fun j : ℕ ↦ f (6 * j + 5)) S₅) :
    ∑' n : ℕ, f n = S₀ + S₁ + S₂ + S₃ + S₄ + S₅ := by
  have hsum_blk : HasSum (fun j : ℕ ↦
      f (6 * j) + f (6 * j + 1) + f (6 * j + 2) +
        f (6 * j + 3) + f (6 * j + 4) + f (6 * j + 5))
      (S₀ + S₁ + S₂ + S₃ + S₄ + S₅) :=
    ((((h₀.add h₁).add h₂).add h₃).add h₄).add h₅
  have hpart (M : ℕ) :
      ∑ n ∈ Finset.range (6 * M), f n =
        ∑ j ∈ Finset.range M,
          (f (6 * j) + f (6 * j + 1) + f (6 * j + 2) +
            f (6 * j + 3) + f (6 * j + 4) + f (6 * j + 5)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 6 * (M + 1) = (((((6 * M + 1) + 1) + 1) + 1) + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ring
  have ht1 : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (6 * M), f n) atTop (𝓝 (∑' n : ℕ, f n)) :=
    hf.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun M : ℕ ↦ Nat.le_mul_of_pos_left M (by decide)) tendsto_id)
  have ht2 : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (6 * M), f n) atTop
      (𝓝 (S₀ + S₁ + S₂ + S₃ + S₄ + S₅)) := by
    simpa only [hpart] using hsum_blk.tendsto_sum_nat
  exact tendsto_nhds_unique ht1 ht2

private lemma hasSum_even_of_hasSum_odd {u : ℕ → ℝ} {S T : ℝ}
    (hu : HasSum u S) (hodd : HasSum (fun j : ℕ ↦ u (2 * j + 1)) T) :
    HasSum (fun j : ℕ ↦ u (2 * j)) (S - T) := by
  have he_sum : Summable (fun j : ℕ ↦ u (2 * j)) :=
    hu.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have heq := hu.unique (he_sum.hasSum.even_add_odd hodd)
  have hts : ∑' j : ℕ, u (2 * j) = S - T := by linarith
  exact hts ▸ he_sum.hasSum

private lemma hasSum_odd_of_hasSum_even {u : ℕ → ℝ} {S T : ℝ}
    (hu : HasSum u S) (heven : HasSum (fun j : ℕ ↦ u (2 * j)) T) :
    HasSum (fun j : ℕ ↦ u (2 * j + 1)) (S - T) := by
  have ho_sum : Summable (fun j : ℕ ↦ u (2 * j + 1)) :=
    hu.summable.comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have heq := hu.unique (heven.even_add_odd ho_sum.hasSum)
  have hts : ∑' j : ℕ, u (2 * j + 1) = S - T := by linarith
  exact hts ▸ ho_sum.hasSum

/-- Trigamma difference representation of Gieseking's constant:
$3\,\Lambda(\pi / 3) = \frac{\psi^{(1)}(1/3) - \psi^{(1)}(2/3)}{4\sqrt{3}}$. -/
theorem giesekingConstant_eq_polygamma_diff :
    giesekingConstant = (polygamma 1 (1 / 3) - polygamma 1 (2 / 3)) / (4 * Real.sqrt 3) := by
  let A : ℝ := polygamma 1 (1 / 3) / 9
  let B : ℝ := polygamma 1 (2 / 3) / 9
  have hu1 : HasSum (fun k : ℕ ↦ 1 / ((3 * (k : ℝ) + 1) ^ 2)) A := by
    refine ((hasSum_polygamma_of_pos (le_refl 1) (by norm_num : (0 : ℝ) < 1 / 3)).div_const
      9).congr_fun fun k ↦ ?_
    norm_num [Nat.factorial_one]
    field_simp
    ring
  have hu2 : HasSum (fun k : ℕ ↦ 1 / ((3 * (k : ℝ) + 2) ^ 2)) B := by
    refine ((hasSum_polygamma_of_pos (le_refl 1) (by norm_num : (0 : ℝ) < 2 / 3)).div_const
      9).congr_fun fun k ↦ ?_
    norm_num [Nat.factorial_one]
    field_simp
    ring
  have h62 : HasSum (fun j : ℕ ↦ 1 / ((6 * (j : ℝ) + 2) ^ 2)) (A / 4) := by
    refine (hu1.div_const 4).congr_fun fun j ↦ ?_
    field_simp
    ring
  have h64 : HasSum (fun j : ℕ ↦ 1 / ((6 * (j : ℝ) + 4) ^ 2)) (B / 4) := by
    refine (hu2.div_const 4).congr_fun fun j ↦ ?_
    field_simp
    ring
  have h61 : HasSum (fun j : ℕ ↦ 1 / ((6 * (j : ℝ) + 1) ^ 2)) (A - B / 4) := by
    have hodd : HasSum (fun j : ℕ ↦ 1 / ((3 * ((2 * j + 1 : ℕ) : ℝ) + 1) ^ 2)) (B / 4) := by
      refine h64.congr_fun fun j ↦ ?_
      push_cast; ring_nf
    refine (hasSum_even_of_hasSum_odd hu1 hodd).congr_fun fun j ↦ ?_
    push_cast; ring_nf
  have h65 : HasSum (fun j : ℕ ↦ 1 / ((6 * (j : ℝ) + 5) ^ 2)) (B - A / 4) := by
    have heven : HasSum (fun j : ℕ ↦ 1 / ((3 * ((2 * j : ℕ) : ℝ) + 2) ^ 2)) (A / 4) := by
      refine h62.congr_fun fun j ↦ ?_
      push_cast; ring_nf
    refine (hasSum_odd_of_hasSum_even hu2 heven).congr_fun fun j ↦ ?_
    push_cast; ring_nf
  let s : ℕ → ℝ := fun n ↦ Real.sin (((n : ℝ) + 1) * (Real.pi / 3)) / (((n : ℝ) + 1) ^ 2)
  have hsin_per (j : ℕ) (r : ℝ) :
      Real.sin (((6 * (j : ℝ) + r) * (Real.pi / 3))) = Real.sin (r * (Real.pi / 3)) := by
    rw [show (6 * (j : ℝ) + r) * (Real.pi / 3) = r * (Real.pi / 3) + (j : ℤ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_add_int_mul_two_pi]
  have hs0 : HasSum (fun j : ℕ ↦ s (6 * j)) (Real.sqrt 3 / 2 * (A - B / 4)) := by
    refine (h61.mul_left (Real.sqrt 3 / 2)).congr_fun fun j ↦ ?_
    dsimp only [s]
    push_cast
    rw [hsin_per j 1, one_mul, Real.sin_pi_div_three]
    ring
  have hs1 : HasSum (fun j : ℕ ↦ s (6 * j + 1)) (Real.sqrt 3 / 2 * (A / 4)) := by
    refine (h62.mul_left (Real.sqrt 3 / 2)).congr_fun fun j ↦ ?_
    dsimp only [s]
    push_cast
    rw [show (6 * (j : ℝ) + 1 + 1) = 6 * (j : ℝ) + 2 by ring, hsin_per j 2,
      show (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
    ring
  have hs2 : HasSum (fun j : ℕ ↦ s (6 * j + 2)) 0 := by
    refine (hasSum_zero (α := ℝ) (β := ℕ)).congr_fun fun j ↦ ?_
    dsimp only [s]
    push_cast
    rw [show (6 * (j : ℝ) + 2 + 1) = 6 * (j : ℝ) + 3 by ring, hsin_per j 3,
      show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring, Real.sin_pi, zero_div]
  have hs3 : HasSum (fun j : ℕ ↦ s (6 * j + 3)) (-(Real.sqrt 3 / 2) * (B / 4)) := by
    refine (h64.mul_left (-(Real.sqrt 3 / 2))).congr_fun fun j ↦ ?_
    dsimp only [s]
    push_cast
    rw [show (6 * (j : ℝ) + 3 + 1) = 6 * (j : ℝ) + 4 by ring, hsin_per j 4,
      show (4 : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
    ring
  have hs4 : HasSum (fun j : ℕ ↦ s (6 * j + 4)) (-(Real.sqrt 3 / 2) * (B - A / 4)) := by
    refine (h65.mul_left (-(Real.sqrt 3 / 2))).congr_fun fun j ↦ ?_
    dsimp only [s]
    push_cast
    rw [show (6 * (j : ℝ) + 4 + 1) = 6 * (j : ℝ) + 5 by ring, hsin_per j 5,
      show (5 : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub,
      Real.sin_pi_div_three]
    ring
  have hs5 : HasSum (fun j : ℕ ↦ s (6 * j + 5)) 0 := by
    refine (hasSum_zero (α := ℝ) (β := ℕ)).congr_fun fun j ↦ ?_
    dsimp only [s]
    push_cast
    rw [show (6 * (j : ℝ) + 5 + 1) = 6 * (j : ℝ) + 6 by ring, hsin_per j 6,
      show (6 : ℝ) * (Real.pi / 3) = 2 * Real.pi by ring, Real.sin_two_pi, zero_div]
  have htsum := tsum_eq_sum_mod_six hasSum_sin_pi_div_three_div_sq.summable hs0 hs1 hs2 hs3 hs4 hs5
  rw [← giesekingConstant_eq_tsum_sin_pi_div_three] at htsum
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [htsum]
  dsimp only [A, B]
  field_simp [hsq_ne]
  ring_nf
  rw [hsq]
  ring

/-- Shifted trigamma difference representation of Gieseking's constant:
$3\,\Lambda(\pi / 3) = \frac{9 - \psi^{(1)}(2/3) + \psi^{(1)}(4/3)}{4\sqrt{3}}$. -/
theorem giesekingConstant_eq_polygamma_two_thirds_four_thirds :
    giesekingConstant = (9 - polygamma 1 (2 / 3) + polygamma 1 (4 / 3)) / (4 * Real.sqrt 3) := by
  have hshift := polygamma_add_one_of_pos (le_refl 1) (by norm_num : (0 : ℝ) < 1 / 3)
  rw [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num] at hshift
  norm_num at hshift
  rw [giesekingConstant_eq_polygamma_diff, show polygamma 1 (1 / 3) = 9 + polygamma 1 (4 / 3) by
    linarith]
  ring

/-- Exact trigamma value at $1 / 3$:
$\psi^{(1)}(1/3) = 2\sqrt{3}\,G_{\mathrm{Gies}} + \frac{2\pi^2}{3}$. -/
theorem polygamma_one_one_third :
    polygamma 1 (1 / 3) = 2 * Real.sqrt 3 * giesekingConstant + 2 * Real.pi ^ 2 / 3 := by
  have href := polygamma_one_one_sub_add (x := 1 / 3) (fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ 0 ∨ 1 ≤ (k : ℝ) := by
      rcases le_or_gt k 0 with hk0 | hk1
      · exact Or.inl (by exact_mod_cast hk0)
      · exact Or.inr (by exact_mod_cast hk1)
    rcases hk_le with h | h <;> linarith)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
  have hsum : polygamma 1 (2 / 3) + polygamma 1 (1 / 3) = 4 * Real.pi ^ 2 / 3 := by
    rw [href, div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hdiff := giesekingConstant_eq_polygamma_diff
  have hsq_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [eq_div_iff (by positivity)] at hdiff
  linarith

/-- Exact trigamma value at $5 / 6$:
$\psi^{(1)}(5/6) = \frac{16\pi^2}{3} - 5\,\psi^{(1)}(1/3)$. -/
theorem polygamma_one_five_sixths :
    polygamma 1 (5 / 6) = 16 * Real.pi ^ 2 / 3 - 5 * polygamma 1 (1 / 3) := by
  have hdup := two_pow_mul_polygamma_two_mul_of_pos (le_refl 1) (by norm_num : (0 : ℝ) < 1 / 3)
  rw [show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num,
    show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num] at hdup
  have href := polygamma_one_one_sub_add (x := 1 / 3) (fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ 0 ∨ 1 ≤ (k : ℝ) := by
      rcases le_or_gt k 0 with hk0 | hk1
      · exact Or.inl (by exact_mod_cast hk0)
      · exact Or.inr (by exact_mod_cast hk1)
    rcases hk_le with h | h <;> linarith)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
  have hsum : polygamma 1 (2 / 3) + polygamma 1 (1 / 3) = 4 * Real.pi ^ 2 / 3 := by
    rw [href, div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  norm_num at hdup
  linarith

/-! ### Shared log-Gamma integral helpers and $\log G(3/4) - \log G(1/4)$ -/

private lemma intervalIntegrable_log_Gamma_sub (a b : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (Gamma t)) volume a b :=
  intervalIntegrable_log_Gamma.mono_set
    (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb)

private lemma intervalIntegrable_log_two_sin (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log |2 * Real.sin t|) volume a b := by
  rw [show (fun t : ℝ ↦ Real.log |2 * Real.sin t|) = fun t ↦ Real.log (2 * Real.sin t) from
    funext fun _ ↦ Real.log_abs _]
  exact ((analyticOnNhd_const (v := (2 : ℝ))).mul
    Real.analyticOnNhd_sin).meromorphicOn.intervalIntegrable_log

private lemma log_barnesG_eq_integral_of_pos {c : ℝ} (hc0 : 0 < c) :
    Real.log (barnesG c) =
      (Real.log (2 * Real.pi) / 2 - 1 / 2) * (c - 1) - (c - 1) ^ 2 / 2 +
        (c - 1) * Real.log (Gamma c) + ∫ u in c..1, Real.log (Gamma u) := by
  have hx := log_barnesG_add_one_eq_integral (x := c - 1) (by linarith)
  rw [show c - 1 + 1 = c by ring] at hx
  have hshift : ∫ t in (0 : ℝ)..(c - 1), Real.log (Gamma (t + 1)) =
      -∫ u in c..1, Real.log (Gamma u) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ Real.log (Gamma u)) (1 : ℝ) (a := (0 : ℝ)) (b := c - 1)
    rw [zero_add, sub_add_cancel] at h
    rw [h]
    exact intervalIntegral.integral_symm c 1
  rw [hshift] at hx
  linarith

private lemma integral_log_Gamma_add_reflection {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t in a..b, Real.log (Gamma t)) + ∫ t in (1 - b)..(1 - a), Real.log (Gamma t) =
      (b - a) * Real.log (2 * Real.pi) +
        (HyperbolicSurface.lobachevsky (Real.pi * b) -
          HyperbolicSurface.lobachevsky (Real.pi * a)) / Real.pi := by
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.log (Gamma t)) volume a b :=
    intervalIntegrable_log_Gamma_sub a b ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.log (Gamma (1 - t))) volume a b := by
    have hc := (intervalIntegrable_log_Gamma_sub (1 - b) (1 - a)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).comp_sub_left 1
    simp only [sub_sub_cancel] at hc
    exact hc.symm
  have hcomp_ref : ∫ t in a..b, Real.log (Gamma (1 - t)) =
      ∫ u in (1 - b)..(1 - a), Real.log (Gamma u) :=
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ Real.log (Gamma u)) (1 : ℝ)
  have hi_sin : IntervalIntegrable (fun t : ℝ ↦ Real.log |2 * Real.sin (Real.pi * t)|)
      volume a b := by
    simpa [Real.pi_ne_zero] using
      (intervalIntegrable_log_two_sin (Real.pi * a) (Real.pi * b)).comp_mul_left (c := Real.pi)
  have hint_sin : ∫ t in a..b, Real.log |2 * Real.sin (Real.pi * t)| =
      (HyperbolicSurface.lobachevsky (Real.pi * a) -
        HyperbolicSurface.lobachevsky (Real.pi * b)) / Real.pi := by
    have hc := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ Real.log |2 * Real.sin θ|) (c := Real.pi) Real.pi_ne_zero (a := a) (b := b)
    rw [smul_eq_mul] at hc
    have hl : ∫ θ in (Real.pi * a)..(Real.pi * b), Real.log |2 * Real.sin θ| =
        HyperbolicSurface.lobachevsky (Real.pi * a) -
          HyperbolicSurface.lobachevsky (Real.pi * b) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_log_two_sin 0 (Real.pi * a))
        (intervalIntegrable_log_two_sin (Real.pi * a) (Real.pi * b))
      rw [HyperbolicSurface.lobachevsky_def (Real.pi * a),
        HyperbolicSurface.lobachevsky_def (Real.pi * b)]
      linarith
    rw [hl] at hc
    rw [hc, div_eq_inv_mul]
  have hae0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  have hae1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  have hcongr : ∫ t in a..b, (Real.log (Gamma t) + Real.log (Gamma (1 - t))) =
      ∫ t in a..b, (Real.log (2 * Real.pi) - Real.log |2 * Real.sin (Real.pi * t)|) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae0, hae1] with t ht0 ht1 ht
    rw [uIoc_of_le hab] at ht
    have hgt0 : 0 < t := lt_of_le_of_ne (ha.trans ht.1.le) ht0.symm
    have hlt1 : t < 1 := lt_of_le_of_ne (ht.2.trans hb) ht1
    have hsin_pos : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hgt0) (by nlinarith [Real.pi_pos])
    have href := congrArg Real.log (Gamma_mul_Gamma_one_sub t)
    rw [Real.log_mul (Gamma_pos_of_pos hgt0).ne' (Gamma_pos_of_pos (sub_pos.mpr hlt1)).ne',
      Real.log_div Real.pi_ne_zero hsin_pos.ne'] at href
    rw [abs_of_pos (mul_pos two_pos hsin_pos),
      Real.log_mul two_pos.ne' Real.pi_pos.ne', Real.log_mul two_pos.ne' hsin_pos.ne']
    linarith
  rw [← hcomp_ref, ← intervalIntegral.integral_add hi1 hi2, hcongr,
    intervalIntegral.integral_sub intervalIntegrable_const hi_sin,
    intervalIntegral.integral_const, smul_eq_mul, hint_sin]
  ring

/-- Quarter-integer Barnes $G$ difference:
$\log G(3/4) - \log G(1/4) = \frac{G}{2\pi} - \frac{\log 2}{8} - \frac{\log \pi}{4} +
\log \Gamma(1/4)$. -/
theorem log_barnesG_three_fourths_sub_one_fourth :
    Real.log (barnesG (3 / 4)) - Real.log (barnesG (1 / 4)) =
      PaperLib.DirichletBeta.catalanConstant / (2 * Real.pi) - Real.log 2 / 8 -
        Real.log Real.pi / 4 + Real.log (Gamma (1 / 4)) := by
  have h34 := log_barnesG_eq_integral_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have h14 := log_barnesG_eq_integral_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have href_gam : Real.log (Gamma (3 / 4)) =
      Real.log 2 / 2 + Real.log Real.pi - Real.log (Gamma (1 / 4)) := by
    have hr := congrArg Real.log (Gamma_mul_Gamma_one_sub (1 / 4))
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four,
      div_div_eq_mul_div, Real.log_mul (Gamma_pos_of_pos (by norm_num)).ne'
        (Gamma_pos_of_pos (by norm_num)).ne',
      Real.log_div (by positivity) (Real.sqrt_pos.mpr (by norm_num)).ne',
      Real.log_mul Real.pi_ne_zero two_ne_zero, Real.log_sqrt (by norm_num)] at hr
    linarith
  have href_int := integral_log_Gamma_add_reflection (a := 1 / 4) (b := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (3 / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring,
    HyperbolicSurface.lobachevsky_pi_sub,
    show -HyperbolicSurface.lobachevsky (Real.pi / 4) -
        HyperbolicSurface.lobachevsky (Real.pi / 4) =
      -(2 * HyperbolicSurface.lobachevsky (Real.pi / 4)) by ring,
    two_mul_lobachevsky_pi_div_four_eq_catalanConstant] at href_int
  have hsplit : ∫ u in (1 / 4 : ℝ)..1, Real.log (Gamma u) =
      (∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Gamma u)) +
        ∫ u in (3 / 4 : ℝ)..1, Real.log (Gamma u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_Gamma_sub (1 / 4) (3 / 4) (by norm_num) (by norm_num))
      (intervalIntegrable_log_Gamma_sub (3 / 4) 1 (by norm_num) (by norm_num))).symm
  have hI : ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Gamma u) =
      Real.log (2 * Real.pi) / 4 - PaperLib.DirichletBeta.catalanConstant / (2 * Real.pi) := by
    have h2 : 2 * ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log (Gamma u) =
        (3 / 4 - 1 / 4) * Real.log (2 * Real.pi) +
          (-PaperLib.DirichletBeta.catalanConstant) / Real.pi := by
      linarith
    field_simp [Real.pi_ne_zero] at h2 ⊢
    linarith
  rw [h34, h14, hsplit, href_gam, hI, Real.log_mul two_ne_zero Real.pi_ne_zero]
  ring

/-! ### The $6 \times 6$ rational system and $\log G(1/3), \log G(5/6)$ -/

private lemma six_part_integral_system :
    (∫ u in (1 / 3 : ℝ)..1, Real.log (Gamma u) =
      Real.log 2 / 3 + Real.log Real.pi / 3 + Real.log 3 / 72 -
        4 / 3 * Real.log glaisherKinkelinConstant - giesekingConstant / (6 * Real.pi)) ∧
    (∫ u in (5 / 6 : ℝ)..1, Real.log (Gamma u) =
      5 * Real.log 2 / 72 + Real.log Real.pi / 12 - Real.log 3 / 144 -
        5 / 6 * Real.log glaisherKinkelinConstant + giesekingConstant / (4 * Real.pi)) := by
  let I₁ := ∫ t in (0 : ℝ)..(1 / 6 : ℝ), Real.log (Gamma t)
  let I₂ := ∫ t in (1 / 6 : ℝ)..(1 / 3 : ℝ), Real.log (Gamma t)
  let I₃ := ∫ t in (1 / 3 : ℝ)..(1 / 2 : ℝ), Real.log (Gamma t)
  let I₄ := ∫ t in (1 / 2 : ℝ)..(2 / 3 : ℝ), Real.log (Gamma t)
  let I₅ := ∫ t in (2 / 3 : ℝ)..(5 / 6 : ℝ), Real.log (Gamma t)
  let I₆ := ∫ t in (5 / 6 : ℝ)..(1 : ℝ), Real.log (Gamma t)
  let M := giesekingConstant / Real.pi
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_ne_zero
  have hl_pi6 : HyperbolicSurface.lobachevsky (Real.pi / 6) = giesekingConstant / 2 := by
    linarith [giesekingConstant_eq_two_mul_lobachevsky_pi_div_six]
  have hl_pi3 : HyperbolicSurface.lobachevsky (Real.pi / 3) = giesekingConstant / 3 := by
    rw [giesekingConstant_def]; ring
  have href1 : I₁ + I₆ = (Real.log 2 + Real.log Real.pi) / 6 + M / 2 := by
    have h := integral_log_Gamma_add_reflection (a := 0) (b := 1 / 6)
      le_rfl (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, sub_zero, mul_zero,
      HyperbolicSurface.lobachevsky_zero, sub_zero,
      show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, hl_pi6, hlog2pi] at h
    rw [show (giesekingConstant / 2 - 0) / Real.pi = M / 2 by dsimp only [M]; ring] at h
    dsimp only [I₁, I₆]
    linarith
  have href2 : I₂ + I₅ = (Real.log 2 + Real.log Real.pi) / 6 - M / 6 := by
    have h := integral_log_Gamma_add_reflection (a := 1 / 6) (b := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
      show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, hl_pi6, hl_pi3, hlog2pi] at h
    have hdiv : (giesekingConstant / 3 - giesekingConstant / 2) / Real.pi = -M / 6 := by
      dsimp only [M]; ring
    rw [hdiv] at h
    dsimp only [I₂, I₅]
    linarith
  have href3 : I₃ + I₄ = (Real.log 2 + Real.log Real.pi) / 6 - M / 3 := by
    have h := integral_log_Gamma_add_reflection (a := 1 / 3) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring,
      show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      HyperbolicSurface.lobachevsky_pi_div_two, hl_pi3, hlog2pi] at h
    have hdiv : (0 - giesekingConstant / 3) / Real.pi = -M / 3 := by
      dsimp only [M]; ring
    rw [hdiv] at h
    dsimp only [I₃, I₄]
    linarith
  have hhalf : I₁ + I₂ + I₃ =
      5 * Real.log 2 / 24 + Real.log Real.pi / 4 + 3 / 2 * Real.log glaisherKinkelinConstant := by
    have h := integral_log_Gamma_zero_one_half
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_Gamma_sub 0 (1 / 6) (by norm_num) (by norm_num))
      (intervalIntegrable_log_Gamma_sub (1 / 6) (1 / 3) (by norm_num) (by norm_num))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_Gamma_sub 0 (1 / 3) (by norm_num) (by norm_num))
      (intervalIntegrable_log_Gamma_sub (1 / 3) (1 / 2) (by norm_num) (by norm_num))
    have h012 : I₁ + I₂ + I₃ = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.log (Gamma t) := by
      dsimp only [I₁, I₂, I₃]
      rw [hadj1, hadj2]
    rw [h012, h, hlog2pi, glaisherKinkelinLog_eq_log_glaisherKinkelinConstant]
    ring
  have hdup : I₁ + I₄ =
      (I₁ + I₂) / 2 + 5 * Real.log 2 / 36 + Real.log Real.pi / 12 := by
    have hi0 : IntervalIntegrable (fun t : ℝ ↦ Real.log (Gamma t)) volume 0 (1 / 6) :=
      intervalIntegrable_log_Gamma_sub 0 (1 / 6) (by norm_num) (by norm_num)
    have hi_h : IntervalIntegrable (fun t : ℝ ↦ Real.log (Gamma (t + 1 / 2))) volume 0 (1 / 6) := by
      have hc := (intervalIntegrable_log_Gamma_sub (1 / 2) (2 / 3)
        (by norm_num) (by norm_num)).comp_add_right (1 / 2)
      norm_num at hc
      exact hc
    have hi_2 : IntervalIntegrable (fun t : ℝ ↦ Real.log (Gamma (2 * t))) volume 0 (1 / 6) := by
      have hc := (intervalIntegrable_log_Gamma_sub 0 (1 / 3)
        (by norm_num) (by norm_num)).comp_mul_left (c := 2)
      norm_num at hc
      exact hc
    have hshift4 : ∫ t in (0 : ℝ)..(1 / 6 : ℝ), Real.log (Gamma (t + 1 / 2)) = I₄ := by
      have hc := intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ Real.log (Gamma u)) (1 / 2 : ℝ) (a := (0 : ℝ)) (b := 1 / 6)
      norm_num at hc
      exact hc
    have hmul2 : ∫ t in (0 : ℝ)..(1 / 6 : ℝ), Real.log (Gamma (2 * t)) = (I₁ + I₂) / 2 := by
      have hc := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ Real.log (Gamma u)) (c := (2 : ℝ)) (by norm_num) (a := (0 : ℝ)) (b := 1 / 6)
      norm_num at hc
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_log_Gamma_sub 0 (1 / 6) (by norm_num) (by norm_num))
        (intervalIntegrable_log_Gamma_sub (1 / 6) (1 / 3) (by norm_num) (by norm_num))
      dsimp only [I₁, I₂]
      rw [← hadj] at hc
      linarith
    have hlin_int : ∫ t in (0 : ℝ)..(1 / 6 : ℝ), ((1 - 2 * t) * Real.log 2 + Real.log Real.pi / 2) =
        5 * Real.log 2 / 36 + Real.log Real.pi / 12 := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 6 : ℝ),
          HasDerivAt (fun s : ℝ ↦ (s - s ^ 2) * Real.log 2 + s * (Real.log Real.pi / 2))
            ((1 - 2 * t) * Real.log 2 + Real.log Real.pi / 2) t := fun t _ ↦
        ((((hasDerivAt_id t).sub (hasDerivAt_pow 2 t)).mul_const (Real.log 2)).add
          ((hasDerivAt_id t).mul_const (Real.log Real.pi / 2))).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ ↦
          (1 - 2 * t) * Real.log 2 + Real.log Real.pi / 2).intervalIntegrable 0 (1 / 6))]
      norm_num
      ring
    have hae0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    have hcongr : ∫ t in (0 : ℝ)..(1 / 6 : ℝ), (Real.log (Gamma t) + Real.log (Gamma (t + 1 / 2))) =
        ∫ t in (0 : ℝ)..(1 / 6 : ℝ),
          (Real.log (Gamma (2 * t)) + ((1 - 2 * t) * Real.log 2 + Real.log Real.pi / 2)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae0] with t ht0 ht
      rw [uIoc_of_le (by norm_num)] at ht
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1.le ht0.symm
      have hd := congrArg Real.log (Gamma_mul_Gamma_add_half t)
      rw [Real.log_mul (Gamma_pos_of_pos ht_pos).ne'
          (Gamma_pos_of_pos (by positivity)).ne',
        Real.log_mul (mul_pos (Gamma_pos_of_pos (by positivity))
          (Real.rpow_pos_of_pos two_pos _)).ne' (Real.sqrt_pos.mpr Real.pi_pos).ne',
        Real.log_mul (Gamma_pos_of_pos (by positivity)).ne'
          (Real.rpow_pos_of_pos two_pos _).ne',
        Real.log_rpow two_pos, Real.log_sqrt Real.pi_pos.le] at hd
      linarith
    rw [intervalIntegral.integral_add hi0 hi_h, hshift4,
      intervalIntegral.integral_add hi_2
        ((by fun_prop : Continuous fun t : ℝ ↦
          (1 - 2 * t) * Real.log 2 + Real.log Real.pi / 2).intervalIntegrable 0 (1 / 6)),
      hmul2, hlin_int] at hcongr
    change I₁ + I₄ = _ at hcongr
    linarith
  have htri : I₁ + I₃ + I₅ =
      (Real.log 2 + Real.log Real.pi) / 6 + Real.log 3 / 24 + (I₁ + I₂ + I₃) / 3 := by
    have hi0 : IntervalIntegrable (fun t : ℝ ↦ Real.log (Gamma t)) volume 0 (1 / 6) :=
      intervalIntegrable_log_Gamma_sub 0 (1 / 6) (by norm_num) (by norm_num)
    have hi_13 :
        IntervalIntegrable (fun t : ℝ ↦ Real.log (Gamma (t + 1 / 3))) volume 0 (1 / 6) := by
      have hc := (intervalIntegrable_log_Gamma_sub (1 / 3) (1 / 2)
        (by norm_num) (by norm_num)).comp_add_right (1 / 3)
      norm_num at hc
      exact hc
    have hi_23 :
        IntervalIntegrable (fun t : ℝ ↦ Real.log (Gamma (t + 2 / 3))) volume 0 (1 / 6) := by
      have hc := (intervalIntegrable_log_Gamma_sub (2 / 3) (5 / 6)
        (by norm_num) (by norm_num)).comp_add_right (2 / 3)
      norm_num at hc
      exact hc
    have hi_3 : IntervalIntegrable (fun t : ℝ ↦ Real.log (Gamma (3 * t))) volume 0 (1 / 6) := by
      have hc := (intervalIntegrable_log_Gamma_sub 0 (1 / 2)
        (by norm_num) (by norm_num)).comp_mul_left (c := 3)
      norm_num at hc
      exact hc
    have hshift3 : ∫ t in (0 : ℝ)..(1 / 6 : ℝ), Real.log (Gamma (t + 1 / 3)) = I₃ := by
      have hc := intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ Real.log (Gamma u)) (1 / 3 : ℝ) (a := (0 : ℝ)) (b := 1 / 6)
      norm_num at hc
      exact hc
    have hshift5 : ∫ t in (0 : ℝ)..(1 / 6 : ℝ), Real.log (Gamma (t + 2 / 3)) = I₅ := by
      have hc := intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ Real.log (Gamma u)) (2 / 3 : ℝ) (a := (0 : ℝ)) (b := 1 / 6)
      norm_num at hc
      exact hc
    have hmul3 : ∫ t in (0 : ℝ)..(1 / 6 : ℝ), Real.log (Gamma (3 * t)) = (I₁ + I₂ + I₃) / 3 := by
      have hc := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ Real.log (Gamma u)) (c := (3 : ℝ)) (by norm_num) (a := (0 : ℝ)) (b := 1 / 6)
      norm_num at hc
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_log_Gamma_sub 0 (1 / 6) (by norm_num) (by norm_num))
        (intervalIntegrable_log_Gamma_sub (1 / 6) (1 / 3) (by norm_num) (by norm_num))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_log_Gamma_sub 0 (1 / 3) (by norm_num) (by norm_num))
        (intervalIntegrable_log_Gamma_sub (1 / 3) (1 / 2) (by norm_num) (by norm_num))
      dsimp only [I₁, I₂, I₃]
      rw [← hadj2, ← hadj1] at hc
      linarith
    have hlin_int : ∫ t in (0 : ℝ)..(1 / 6 : ℝ),
        (Real.log (2 * Real.pi) + (1 / 2 - 3 * t) * Real.log 3) =
        (Real.log 2 + Real.log Real.pi) / 6 + Real.log 3 / 24 := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 6 : ℝ),
          HasDerivAt (fun s : ℝ ↦ s * Real.log (2 * Real.pi) +
              (s / 2 - 3 / 2 * s ^ 2) * Real.log 3)
            (Real.log (2 * Real.pi) + (1 / 2 - 3 * t) * Real.log 3) t := fun t _ ↦
        (((hasDerivAt_id t).mul_const (Real.log (2 * Real.pi))).add
          ((((hasDerivAt_id t).div_const 2).sub
            ((hasDerivAt_pow 2 t).const_mul (3 / 2))).mul_const (Real.log 3))).congr_deriv
          (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ ↦
          Real.log (2 * Real.pi) + (1 / 2 - 3 * t) * Real.log 3).intervalIntegrable 0 (1 / 6))]
      norm_num
      rw [hlog2pi]
      ring
    have hae0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    have hcongr : ∫ t in (0 : ℝ)..(1 / 6 : ℝ),
        (Real.log (Gamma t) + Real.log (Gamma (t + 1 / 3)) + Real.log (Gamma (t + 2 / 3))) =
        ∫ t in (0 : ℝ)..(1 / 6 : ℝ),
          (Real.log (Gamma (3 * t)) +
            (Real.log (2 * Real.pi) + (1 / 2 - 3 * t) * Real.log 3)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae0] with t ht0 ht
      rw [uIoc_of_le (by norm_num)] at ht
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1.le ht0.symm
      have hgt := congrArg Real.log (Gamma_mul_Gamma_add_one_third_mul_add_two_thirds_of_pos ht_pos)
      rw [Real.log_mul (mul_pos (Gamma_pos_of_pos ht_pos)
          (Gamma_pos_of_pos (by positivity))).ne' (Gamma_pos_of_pos (by positivity)).ne',
        Real.log_mul (Gamma_pos_of_pos ht_pos).ne' (Gamma_pos_of_pos (by positivity)).ne',
        Real.log_mul (mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)).ne'
          (Gamma_pos_of_pos (by positivity)).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_rpow (by norm_num)] at hgt
      linarith
    rw [intervalIntegral.integral_add (hi0.add hi_13) hi_23,
      intervalIntegral.integral_add hi0 hi_13, hshift3, hshift5,
      intervalIntegral.integral_add hi_3
        ((by fun_prop : Continuous fun t : ℝ ↦
          Real.log (2 * Real.pi) + (1 / 2 - 3 * t) * Real.log 3).intervalIntegrable 0 (1 / 6)),
      hmul3, hlin_int] at hcongr
    change I₁ + I₃ + I₅ = _ at hcongr
    linarith
  have hI3456 : I₃ + I₄ + I₅ + I₆ =
      Real.log 2 / 3 + Real.log Real.pi / 3 + Real.log 3 / 72 -
        4 / 3 * Real.log glaisherKinkelinConstant - M / 6 := by
    linarith
  have hI6 : I₆ =
      5 * Real.log 2 / 72 + Real.log Real.pi / 12 - Real.log 3 / 144 -
        5 / 6 * Real.log glaisherKinkelinConstant + M / 4 := by
    linarith
  have hsplit31 : ∫ u in (1 / 3 : ℝ)..1, Real.log (Gamma u) = I₃ + I₄ + I₅ + I₆ := by
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_Gamma_sub (1 / 3) (1 / 2) (by norm_num) (by norm_num))
      (intervalIntegrable_log_Gamma_sub (1 / 2) (2 / 3) (by norm_num) (by norm_num))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_Gamma_sub (1 / 3) (2 / 3) (by norm_num) (by norm_num))
      (intervalIntegrable_log_Gamma_sub (2 / 3) (5 / 6) (by norm_num) (by norm_num))
    have hadj3 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_Gamma_sub (1 / 3) (5 / 6) (by norm_num) (by norm_num))
      (intervalIntegrable_log_Gamma_sub (5 / 6) 1 (by norm_num) (by norm_num))
    dsimp only [I₃, I₄, I₅, I₆]
    rw [hadj1, hadj2, hadj3]
  refine ⟨?_, ?_⟩
  · rw [hsplit31, hI3456]; dsimp only [M]; ring
  · change I₆ = _; rw [hI6]; dsimp only [M]; ring

/-- Exact value of $\log G(1/3)$ in terms of Gieseking's constant:
$\log G(1/3) = \frac{1}{9} + \frac{\log 3}{72} - \frac{2}{3}\log\Gamma(1/3) -
\frac{4}{3}\log A - \frac{G_{\mathrm{Gies}}}{6\pi}$. -/
theorem log_barnesG_one_third_eq_gieseking :
    Real.log (barnesG (1 / 3)) =
      1 / 9 + Real.log 3 / 72 - 2 / 3 * Real.log (Gamma (1 / 3)) -
        4 / 3 * Real.log glaisherKinkelinConstant - giesekingConstant / (6 * Real.pi) := by
  have h := log_barnesG_eq_integral_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  rw [h, six_part_integral_system.1, Real.log_mul two_ne_zero Real.pi_ne_zero]
  ring

/-- Exact value of $\log G(1/3)$ in terms of $\psi^{(1)}(1/3)$:
$\log G(1/3) = \frac{\log 3}{72} + \frac{\pi}{18\sqrt{3}} - \frac{2}{3}\log\Gamma(1/3) -
\frac{4}{3}\log A - \frac{\psi^{(1)}(1/3)}{12\pi\sqrt{3}} + \frac{1}{9}$. -/
theorem log_barnesG_one_third :
    Real.log (barnesG (1 / 3)) =
      Real.log 3 / 72 + Real.pi / (18 * Real.sqrt 3) - 2 / 3 * Real.log (Gamma (1 / 3)) -
        4 / 3 * Real.log glaisherKinkelinConstant -
        polygamma 1 (1 / 3) / (12 * Real.pi * Real.sqrt 3) + 1 / 9 := by
  rw [log_barnesG_one_third_eq_gieseking, polygamma_one_one_third]
  have hsq_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [Real.pi_ne_zero, hsq_ne]
  ring

/-- Exact value of $\log G(5/6)$ in terms of Gieseking's constant:
$\log G(5/6) = \frac{5}{72} - \frac{\log 2}{72} - \frac{\log 3}{144} - \frac{1}{6}\log\Gamma(5/6)
- \frac{5}{6}\log A + \frac{G_{\mathrm{Gies}}}{4\pi}$. -/
theorem log_barnesG_five_sixths_eq_gieseking :
    Real.log (barnesG (5 / 6)) =
      5 / 72 - Real.log 2 / 72 - Real.log 3 / 144 - 1 / 6 * Real.log (Gamma (5 / 6)) -
        5 / 6 * Real.log glaisherKinkelinConstant + giesekingConstant / (4 * Real.pi) := by
  have h := log_barnesG_eq_integral_of_pos (by norm_num : (0 : ℝ) < 5 / 6)
  rw [h, six_part_integral_system.2, Real.log_mul two_ne_zero Real.pi_ne_zero]
  ring

/-- Exact value of $\log G(5/6)$ in terms of $\psi^{(1)}(5/6)$:
$\log G(5/6) = -\frac{\log 12}{144} + \frac{\pi}{20\sqrt{3}} - \frac{1}{6}\log\Gamma(5/6) -
\frac{5}{6}\log A - \frac{\psi^{(1)}(5/6)}{40\pi\sqrt{3}} + \frac{5}{72}$. -/
theorem log_barnesG_five_sixths :
    Real.log (barnesG (5 / 6)) =
      -Real.log 12 / 144 + Real.pi / (20 * Real.sqrt 3) - 1 / 6 * Real.log (Gamma (5 / 6)) -
        5 / 6 * Real.log glaisherKinkelinConstant -
        polygamma 1 (5 / 6) / (40 * Real.pi * Real.sqrt 3) + 5 / 72 := by
  rw [log_barnesG_five_sixths_eq_gieseking, polygamma_one_five_sixths, polygamma_one_one_third]
  have hlog12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have hsq_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hlog12]
  field_simp [Real.pi_ne_zero, hsq_ne]
  ring

end Real
