module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import PaperLib.Probability.SpinGlassConformalKPZ.AiryIntegral
import PaperLib.Analysis.OrthogonalPolynomials.Hermite
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

import all PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit

/-!
# Uniform Muckenhoupt Turning-Point Bounds and Odd-Grid Spacing

This module establishes Muckenhoupt's uniform turning-point envelope for the
$L^2(\mathbb{R})$-normalized Hermite functions `TauCeti.hermiteFunction` ($h_k$, with
eigenvalue $\lambda_k = 2k + 1$), the matching uniform $O((k + 1)^{-1/12})$ upper and supremum
lower bounds, and the odd-grid spacing and monotone rearrangement inequalities.

## Main declarations

* `Real.exists_abs_hermiteFunction_le_turningPoint`: global Muckenhoupt envelope
  $|h_k(x)| \le C (\lambda_k^{1/3} + |x^2 - \lambda_k|)^{-1/4}$ uniformly over all
  $k \in \mathbb{N}$ and $x \in \mathbb{R}$.
* `Real.exists_abs_hermiteFunction_le_pow`: uniform sup-norm bound
  $|h_k(x)| \le C (k + 1)^{-1/12}$.
* `Real.exists_abs_hermiteFunction_sup_lower`,
  `Real.exists_ciSup_abs_hermiteFunction_ge`: matching lower bound
  $c (k + 1)^{-1/12} \le \sup_{x \in \mathbb{R}} |h_k(x)|$ via the soft-edge Airy limit and
  $L^2$-normalization.
* `Finset.card_filter_abs_sq_sub_odd_lt`: odd-grid spacing bound showing at most $m$ indices
  $k \in S$ satisfy $|x^2 - (2k + 1)| < m$.
* `Finset.sum_rpow_add_abs_sq_sub_odd_le`: monotone rearrangement bound for
  $\sum_{k \in S} (A + |x^2 - (2k + 1)|)^{-q}$.
* `Real.hermiteFunction_zero_abs_pos`, `Finset.oddGrid_sum_witness`: concrete non-vacuity and
  numerical evaluation witnesses.

## References

* S. G. Solodky, Y. A. Volynets, *Diagonal recovery from noisy Fourier--Hermite coefficients:
  exact orders of the error*, arXiv:2610.15610 (2026) (source licensed under CC0 1.0).
-/

public section

open PaperLib.Polynomial

noncomputable section

open Filter MeasureTheory Polynomial Set TauCeti
open scoped Nat Topology

namespace Real

/-! ### Private bridge helpers for `HermiteEdgeLimit` -/

private lemma gueEdgeScale_eq (N : ℕ) (u : ℝ) :
    ProbabilityTheory.gueEdgeScale N u =
      Real.sqrt (2 * (N : ℝ)) + u / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) :=
  rfl

private lemma rescaledHermiteFunc_eq (N n : ℕ) (u : ℝ) :
    ProbabilityTheory.rescaledHermiteFunc N n u =
      (2 : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) *
        hermiteFunction n (ProbabilityTheory.gueEdgeScale N u) :=
  rfl

private lemma airyEdgeFunc_eq_airyAi (u : ℝ) :
    ProbabilityTheory.airyEdgeFunc u = Real.airyAi u := by
  have hdef : ProbabilityTheory.airyEdgeFunc u = (ProbabilityTheory.airyContour 1 (u : ℂ)).re := by
    rw [ProbabilityTheory.airyContour_def]
    change (2 * Real.pi)⁻¹ * _ = _
    simp
  rw [hdef, ProbabilityTheory.airyContour_ofReal_eq_airyAi zero_lt_one u, Complex.ofReal_re]

/-! ### Finite-index turning-point bound via Schwartz decay -/

private lemma exists_bound_turningPoint_single (k : ℕ) :
    ∃ C > 0, ∀ x : ℝ,
      |hermiteFunction k x| ≤
        C * ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := (hermiteSchwartzMap k).decay' 0 0
  obtain ⟨C₂, hC₂⟩ := (hermiteSchwartzMap k).decay' 2 0
  let lam : ℝ := 2 * (k : ℝ) + 1
  have hlam1 : 1 ≤ lam := by dsimp [lam]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let C : ℝ := 2 * lam * (|C₀| + |C₂| + 1)
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  let A : ℝ := lam ^ (1 / 3 : ℝ) + |x ^ 2 - lam|
  have hlam3 : 1 ≤ lam ^ (1 / 3 : ℝ) := Real.one_le_rpow hlam1 (by norm_num)
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg (x ^ 2 - lam)]
  have hA_pos : 0 < A := by linarith
  have hA_rpow : A ^ (1 / 4 : ℝ) ≤ A := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hlam3_le : lam ^ (1 / 3 : ℝ) ≤ lam := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hlam1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hA_le : A ≤ 2 * lam * (1 + x ^ 2) := by
    have habs : |x ^ 2 - lam| ≤ x ^ 2 + lam := by
      calc |x ^ 2 - lam| ≤ |x ^ 2| + |lam| := abs_sub _ _
        _ = x ^ 2 + lam := by rw [abs_of_nonneg (sq_nonneg x), abs_of_pos (by linarith)]
    have h1 : A ≤ 2 * lam + x ^ 2 := by dsimp [A]; linarith
    nlinarith [sq_nonneg x]
  have h0 : |hermiteFunction k x| ≤ |C₀| := by
    have hd := hC₀ x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hd
    change |(hermiteSchwartzMap k) x| ≤ C₀ at hd
    rw [hermiteSchwartzMap_apply] at hd
    exact hd.trans (le_abs_self C₀)
  have h2 : x ^ 2 * |hermiteFunction k x| ≤ |C₂| := by
    have hd := hC₂ x
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at hd
    change x ^ 2 * |(hermiteSchwartzMap k) x| ≤ C₂ at hd
    rw [hermiteSchwartzMap_apply] at hd
    exact hd.trans (le_abs_self C₂)
  have hprod : A ^ (1 / 4 : ℝ) * |hermiteFunction k x| ≤ C := by
    have hsum : |hermiteFunction k x| + x ^ 2 * |hermiteFunction k x| ≤ |C₀| + |C₂| + 1 := by
      linarith
    calc A ^ (1 / 4 : ℝ) * |hermiteFunction k x|
        ≤ (2 * lam * (1 + x ^ 2)) * |hermiteFunction k x| :=
          mul_le_mul_of_nonneg_right (hA_rpow.trans hA_le) (abs_nonneg _)
      _ = 2 * lam * (|hermiteFunction k x| + x ^ 2 * |hermiteFunction k x|) := by ring
      _ ≤ 2 * lam * (|C₀| + |C₂| + 1) := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hneg : A ^ (-(1 / 4 : ℝ)) = (A ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hA_pos.le (1 / 4)
  rw [show ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) =
      A ^ (-(1 / 4 : ℝ)) from rfl, hneg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hA_pos _)]
  linarith [hprod, mul_comm (A ^ (1 / 4 : ℝ)) |hermiteFunction k x|]

private lemma exists_bound_turningPoint_lt (M : ℕ) :
    ∃ C > 0, ∀ k < M, ∀ x : ℝ,
      |hermiteFunction k x| ≤
        C * ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) := by
  choose Cfun hCpos hCbd using exists_bound_turningPoint_single
  refine ⟨1 + ∑ j ∈ Finset.range M, Cfun j,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ (hCpos j).le),
    fun k hk x ↦ ?_⟩
  have hkC : Cfun k ≤ 1 + ∑ j ∈ Finset.range M, Cfun j := by
    have hmem := Finset.single_le_sum (fun j _ ↦ (hCpos j).le) (Finset.mem_range.mpr hk)
    linarith
  exact (hCbd k x).trans (mul_le_mul_of_nonneg_right hkC (Real.rpow_nonneg (by positivity) _))

/-! ### Region 1: Turning-point edge and right tail -/

private lemma abs_rpow_one_add_mul_exp_neg_le {c : ℝ} (hc : 0 < c) {u : ℝ} (hu : -2 ≤ u) :
    (1 + |u|) ^ (1 / 2 : ℝ) * Real.exp (-c * u) ≤ 3 * Real.exp (2 * c) + 1 + c⁻¹ := by
  have hroot : (1 + |u|) ^ (1 / 2 : ℝ) ≤ 1 + |u| := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u]) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rcases le_total u 0 with hu0 | hu0
  · have habs : 1 + |u| ≤ 3 := by rw [abs_of_nonpos hu0]; linarith
    have hexp : Real.exp (-c * u) ≤ Real.exp (2 * c) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : (1 + |u|) ^ (1 / 2 : ℝ) * Real.exp (-c * u) ≤ 3 * Real.exp (2 * c) :=
      mul_le_mul (hroot.trans habs) hexp (Real.exp_pos _).le (by norm_num)
    linarith [inv_pos.mpr hc]
  · have hcu : c * u * Real.exp (-c * u) ≤ 1 := by
      have hle : c * u ≤ Real.exp (c * u) := by linarith [Real.add_one_le_exp (c * u)]
      calc c * u * Real.exp (-c * u)
          ≤ Real.exp (c * u) * Real.exp (-c * u) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = Real.exp (c * u + (-c * u)) := (Real.exp_add _ _).symm
        _ = 1 := by rw [show c * u + (-c * u) = 0 by ring, Real.exp_zero]
    have hu_exp : u * Real.exp (-c * u) ≤ c⁻¹ :=
      le_of_mul_le_mul_left (by
        calc c * (u * Real.exp (-c * u)) = c * u * Real.exp (-c * u) := by ring
          _ ≤ 1 := hcu
          _ = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm) hc
    have h1_exp : Real.exp (-c * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [abs_of_nonneg hu0] at hroot ⊢
    calc (1 + u) ^ (1 / 2 : ℝ) * Real.exp (-c * u)
        ≤ (1 + u) * Real.exp (-c * u) :=
          mul_le_mul_of_nonneg_right hroot (Real.exp_pos _).le
      _ = Real.exp (-c * u) + u * Real.exp (-c * u) := by ring
      _ ≤ 1 + c⁻¹ := add_le_add h1_exp hu_exp
      _ ≤ 3 * Real.exp (2 * c) + 1 + c⁻¹ := by linarith [Real.exp_pos (2 * c)]

private lemma turningPoint_region_one_bound {C₁ c₁ : ℝ} (hC₁ : 0 < C₁) (hc₁ : 0 < c₁)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : Real.sqrt (2 * (k : ℝ)) - Real.sqrt 2 * (k : ℝ) ^ (-(1 / 6 : ℝ)) ≤ x)
    (hres : |ProbabilityTheory.rescaledHermiteFunc k k
        (Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) * (x - Real.sqrt (2 * (k : ℝ))))| ≤
      C₁ * Real.exp (-c₁ * (Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) * (x - Real.sqrt (2 * (k : ℝ)))))) :
    |hermiteFunction k x| ≤
      ((2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * C₁ *
        (3 * Real.exp (2 * c₁) + 1 + c₁⁻¹)) *
        ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk3_pos : 0 < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  have hk3_ge : 1 ≤ (k : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let u : ℝ := Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) * (x - Real.sqrt (2 * (k : ℝ)))
  have hu_ge : -2 ≤ u := by
    have hmul : Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) *
        (-(Real.sqrt 2 * (k : ℝ) ^ (-(1 / 6 : ℝ)))) = -2 := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hpow : (k : ℝ) ^ (1 / 6 : ℝ) * (k : ℝ) ^ (-(1 / 6 : ℝ)) = 1 := by
        rw [← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero]
      calc Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) * (-(Real.sqrt 2 * (k : ℝ) ^ (-(1 / 6 : ℝ))))
          = -((Real.sqrt 2 * Real.sqrt 2) *
              ((k : ℝ) ^ (1 / 6 : ℝ) * (k : ℝ) ^ (-(1 / 6 : ℝ)))) := by ring
        _ = -2 := by rw [hsq2, hpow]; norm_num
    calc -2 = Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) *
          (-(Real.sqrt 2 * (k : ℝ) ^ (-(1 / 6 : ℝ)))) := hmul.symm
      _ ≤ u := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hgue : ProbabilityTheory.gueEdgeScale k u = x := by
    rw [gueEdgeScale_eq]
    have hden : Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := by positivity
    dsimp only [u]; field_simp [hden]; ring
  have hh_le : |hermiteFunction k x| ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * C₁ * (k : ℝ) ^ (-(1 / 12 : ℝ)) * Real.exp (-c₁ * u) := by
    rw [rescaledHermiteFunc_eq, hgue, abs_mul, abs_of_pos (by positivity :
      0 < (2 : ℝ) ^ (-(1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 12))] at hres
    have h2_eq : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add zero_lt_two]; norm_num
    have hk_eq : (k : ℝ) ^ (-(1 / 12 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 12) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    calc |hermiteFunction k x|
        = ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 4)) *
            ((k : ℝ) ^ (-(1 / 12 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 12)) * |hermiteFunction k x| := by
          rw [h2_eq, hk_eq, one_mul, one_mul]
      _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (-(1 / 12 : ℝ))) *
            ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 12) * |hermiteFunction k x|) := by
          ring
      _ ≤ ((2 : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (-(1 / 12 : ℝ))) * (C₁ * Real.exp (-c₁ * u)) :=
          mul_le_mul_of_nonneg_left hres (by positivity)
      _ = _ := by ring
  have hsq_diff : x ^ 2 - 2 * (k : ℝ) =
      2 * (k : ℝ) ^ (1 / 3 : ℝ) * u + u ^ 2 / (2 * (k : ℝ) ^ (1 / 3 : ℝ)) := by
    have hx_eq : x = Real.sqrt (2 * (k : ℝ)) + u / (Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ)) := by
      have hden : Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := by positivity
      dsimp only [u]; field_simp [hden]; ring
    have h1 : Real.sqrt (2 * (k : ℝ)) / (Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ)) =
        (k : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.sqrt_mul zero_le_two, mul_div_mul_left _ _ hs2_pos.ne', Real.sqrt_eq_rpow,
        ← Real.rpow_sub hk_pos]
      norm_num
    have h2 : (Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ)) ^ 2 = 2 * (k : ℝ) ^ (1 / 3 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
      norm_num
    have hcross : 2 * Real.sqrt (2 * (k : ℝ)) * (u / (Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ))) =
        2 * (k : ℝ) ^ (1 / 3 : ℝ) * u := by
      rw [← h1]; ring
    calc x ^ 2 - 2 * (k : ℝ)
        = (Real.sqrt (2 * (k : ℝ)) + u / (Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ))) ^ 2 -
            2 * (k : ℝ) := by rw [hx_eq]
      _ = Real.sqrt (2 * (k : ℝ)) ^ 2 +
            2 * Real.sqrt (2 * (k : ℝ)) * (u / (Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ))) +
            (u / (Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ))) ^ 2 - 2 * (k : ℝ) := by ring
      _ = 2 * (k : ℝ) ^ (1 / 3 : ℝ) * u + u ^ 2 / (2 * (k : ℝ) ^ (1 / 3 : ℝ)) := by
          rw [Real.sq_sqrt (by positivity), hcross, div_pow, h2]; ring
  have hlam3 : (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 3 : ℝ) := by
    have hle : 2 * (k : ℝ) + 1 ≤ 8 * (k : ℝ) := by linarith
    calc (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ)
        ≤ (8 * (k : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = (8 : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) :=
          Real.mul_rpow (by norm_num) hk_pos.le
      _ = 2 * (k : ℝ) ^ (1 / 3 : ℝ) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
          norm_num
  have hdiff_le : |x ^ 2 - (2 * (k : ℝ) + 1)| ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (1 + |u|) ^ 2 := by
    have htri : |x ^ 2 - (2 * (k : ℝ) + 1)| ≤ |x ^ 2 - 2 * (k : ℝ)| + 1 := by
      have h := abs_sub (x ^ 2 - 2 * (k : ℝ)) (1 : ℝ)
      simpa [sub_sub, abs_one] using h
    have hinv_le : ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ (k : ℝ) ^ (1 / 3 : ℝ) :=
      (inv_le_one_of_one_le₀ hk3_ge).trans hk3_ge
    have hquad_tail :
        u ^ 2 / (2 * (k : ℝ) ^ (1 / 3 : ℝ)) ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (u ^ 2 / 2) := by
      calc u ^ 2 / (2 * (k : ℝ) ^ (1 / 3 : ℝ))
          = ((k : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (u ^ 2 / 2) := by ring
        _ ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (u ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hinv_le (by positivity)
    have hquad : |x ^ 2 - 2 * (k : ℝ)| ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (2 * |u| + u ^ 2 / 2) := by
      rw [hsq_diff]
      calc |2 * (k : ℝ) ^ (1 / 3 : ℝ) * u + u ^ 2 / (2 * (k : ℝ) ^ (1 / 3 : ℝ))|
          ≤ |2 * (k : ℝ) ^ (1 / 3 : ℝ) * u| + |u ^ 2 / (2 * (k : ℝ) ^ (1 / 3 : ℝ))| :=
            abs_add_le _ _
        _ = 2 * (k : ℝ) ^ (1 / 3 : ℝ) * |u| + u ^ 2 / (2 * (k : ℝ) ^ (1 / 3 : ℝ)) := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (k : ℝ) ^ (1 / 3 : ℝ)),
              abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / (2 * (k : ℝ) ^ (1 / 3 : ℝ)))]
        _ ≤ 2 * (k : ℝ) ^ (1 / 3 : ℝ) * |u| + (k : ℝ) ^ (1 / 3 : ℝ) * (u ^ 2 / 2) := by
            linarith [hquad_tail]
        _ = (k : ℝ) ^ (1 / 3 : ℝ) * (2 * |u| + u ^ 2 / 2) := by ring
    calc |x ^ 2 - (2 * (k : ℝ) + 1)|
        ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (2 * |u| + u ^ 2 / 2) + 1 := by linarith
      _ ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (2 * |u| + u ^ 2 / 2) + (k : ℝ) ^ (1 / 3 : ℝ) * 1 := by
          gcongr; linarith
      _ ≤ (k : ℝ) ^ (1 / 3 : ℝ) * (1 + |u|) ^ 2 := by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ hk3_pos.le
          have : (1 + |u|) ^ 2 = 1 + 2 * |u| + |u| ^ 2 := by ring
          rw [this, sq_abs]
          linarith [sq_nonneg u]
  let A : ℝ := (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|
  have hA_pos : 0 < A := by positivity
  have hA_le : A ≤ 3 * (k : ℝ) ^ (1 / 3 : ℝ) * (1 + |u|) ^ 2 := by
    have h1 : 1 ≤ (1 + |u|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg u])
    calc A ≤ 2 * (k : ℝ) ^ (1 / 3 : ℝ) + (k : ℝ) ^ (1 / 3 : ℝ) * (1 + |u|) ^ 2 :=
          add_le_add hlam3 hdiff_le
      _ ≤ 2 * ((k : ℝ) ^ (1 / 3 : ℝ) * (1 + |u|) ^ 2) + (k : ℝ) ^ (1 / 3 : ℝ) * (1 + |u|) ^ 2 := by
          gcongr; exact le_mul_of_one_le_right hk3_pos.le h1
      _ = 3 * (k : ℝ) ^ (1 / 3 : ℝ) * (1 + |u|) ^ 2 := by ring
  have hA_rpow : A ^ (1 / 4 : ℝ) ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 12 : ℝ) * (1 + |u|) ^ (1 / 2 : ℝ) := by
    have hpow := Real.rpow_le_rpow hA_pos.le hA_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hsplit : (3 * (k : ℝ) ^ (1 / 3 : ℝ) * (1 + |u|) ^ 2) ^ (1 / 4 : ℝ) =
        (3 : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 12 : ℝ) * (1 + |u|) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (1 + |u|) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    exact hpow.trans_eq hsplit
  have hprod : A ^ (1 / 4 : ℝ) * |hermiteFunction k x| ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * C₁ *
        (3 * Real.exp (2 * c₁) + 1 + c₁⁻¹) := by
    have hk12 : (k : ℝ) ^ (1 / 12 : ℝ) * (k : ℝ) ^ (-(1 / 12 : ℝ)) = 1 := by
      rw [← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero]
    calc A ^ (1 / 4 : ℝ) * |hermiteFunction k x|
        ≤ ((3 : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 12 : ℝ) * (1 + |u|) ^ (1 / 2 : ℝ)) *
            ((2 : ℝ) ^ (1 / 4 : ℝ) * C₁ * (k : ℝ) ^ (-(1 / 12 : ℝ)) * Real.exp (-c₁ * u)) :=
          mul_le_mul hA_rpow hh_le (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * C₁ *
            ((k : ℝ) ^ (1 / 12 : ℝ) * (k : ℝ) ^ (-(1 / 12 : ℝ))) *
            ((1 + |u|) ^ (1 / 2 : ℝ) * Real.exp (-c₁ * u)) := by ring
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * C₁ *
            ((1 + |u|) ^ (1 / 2 : ℝ) * Real.exp (-c₁ * u)) := by rw [hk12, mul_one]
      _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * C₁ *
            (3 * Real.exp (2 * c₁) + 1 + c₁⁻¹) :=
          mul_le_mul_of_nonneg_left (abs_rpow_one_add_mul_exp_neg_le hc₁ hu_ge) (by positivity)
  rw [show ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) =
      (A ^ (1 / 4 : ℝ))⁻¹ from Real.rpow_neg hA_pos.le (1 / 4),
    ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hA_pos _)]
  linarith [hprod, mul_comm (A ^ (1 / 4 : ℝ)) |hermiteFunction k x|]

/-! ### Region 2: Origin values and Muckenhoupt Lyapunov function -/

private lemma hermiteFunction_two_mul_add_one_zero (r : ℕ) :
    hermiteFunction (2 * r + 1) 0 = 0 := by
  rw [hermiteFunction_def, zero_mul, aeval_hermite_eq_physicistsHermite_real, zero_div,
    aeval_zero_physicistsHermite_two_mul_add_one]
  simp

private lemma deriv_hermiteFunction_two_mul_zero (r : ℕ) :
    deriv (hermiteFunction (2 * r)) 0 = 0 := by
  rw [deriv_hermiteFunction]
  rcases r with _ | r
  · simp [hermiteFunction_two_mul_add_one_zero 0]
  · rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
      hermiteFunction_two_mul_add_one_zero r, hermiteFunction_two_mul_add_one_zero (r + 1)]
    ring

private lemma doubleFactorial_sq_mul_four_pow (r : ℕ) :
    (2 * r - 1)‼ ^ 2 * 4 ^ r = Nat.centralBinom r * (2 * r)! := by
  have h2rf : (2 * r)! = (2 * r)‼ * (2 * r - 1)‼ := by
    cases r with
    | zero => simp
    | succ m => simpa [Nat.mul_add] using Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
  have hchoose : Nat.centralBinom r * r ! ^ 2 = (2 * r)! := by
    rw [Nat.centralBinom_eq_two_mul_choose, pow_two, ← mul_assoc]
    simpa [show 2 * r - r = r by omega] using
      Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
  have hpow : (4 ^ r : ℕ) = (2 ^ r) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpos : 0 < r ! ^ 2 := by positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc (2 * r - 1)‼ ^ 2 * 4 ^ r * r ! ^ 2
      = ((2 ^ r * r !) * (2 * r - 1)‼) ^ 2 := by rw [hpow]; ring
    _ = ((2 * r)‼ * (2 * r - 1)‼) ^ 2 := by rw [Nat.doubleFactorial_two_mul]
    _ = (2 * r)! * (2 * r)! := by rw [← h2rf, pow_two]
    _ = Nat.centralBinom r * (2 * r)! * r ! ^ 2 := by rw [← hchoose]; ring

private lemma hermiteFunction_two_mul_zero_sq (r : ℕ) :
    (hermiteFunction (2 * r) 0) ^ 2 = Real.centralBinomHalf r / Real.sqrt Real.pi := by
  rw [hermiteFunction_def, zero_mul, aeval_hermite_eq_physicistsHermite_real, zero_div,
    aeval_zero_physicistsHermite_two_mul]
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one]
  have hfac2 : ((Real.sqrt 2)⁻¹ ^ (2 * r) * ((-2 : ℝ) ^ r * ((2 * r - 1)‼ : ℝ))) ^ 2 =
      ((2 * r - 1)‼ : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, pow_mul (Real.sqrt 2)⁻¹ 2 r, inv_pow, Real.sq_sqrt zero_le_two,
      ← pow_mul, mul_comm 2 r, pow_mul, ← mul_assoc]
    have h1 : ((2⁻¹ : ℝ) ^ r) ^ 2 * ((-2 : ℝ) ^ r) ^ 2 = 1 := by
      rw [← mul_pow, ← mul_pow, show (2⁻¹ : ℝ) * -2 = -1 by norm_num, ← pow_mul, mul_comm r 2,
        pow_mul]
      norm_num
    rw [h1, one_mul]
  rw [div_pow, hfac2, Real.sq_sqrt (by positivity), Real.centralBinomHalf_def, div_div,
    div_eq_div_iff (by positivity) (by positivity)]
  have hcast : ((2 * r - 1)‼ : ℝ) ^ 2 * (4 : ℝ) ^ r =
      (Nat.centralBinom r : ℝ) * ((2 * r).factorial : ℝ) := by
    exact_mod_cast doubleFactorial_sq_mul_four_pow r
  linear_combination Real.sqrt Real.pi * hcast

private def muckP (k : ℕ) (y : ℝ) : ℝ := 2 * (k : ℝ) + 1 - y ^ 2

private def muckU (k : ℕ) (y : ℝ) : ℝ := (muckP k y) ^ (1 / 4 : ℝ) * hermiteFunction k y

private def muckV (k : ℕ) (y : ℝ) : ℝ :=
  (muckP k y) ^ (-(1 / 4 : ℝ)) * deriv (hermiteFunction k) y -
    (y / 2) * (muckP k y) ^ (-(5 / 4 : ℝ)) * hermiteFunction k y

private def muckD (k : ℕ) (y : ℝ) : ℝ :=
  1 + (2 * (2 * (k : ℝ) + 1) + 3 * y ^ 2) / (4 * (muckP k y) ^ 3)

private def muckM (k : ℕ) (y : ℝ) : ℝ := (muckU k y) ^ 2 + (muckV k y) ^ 2 / muckD k y

private lemma muckenhoupt_origin_bound (k : ℕ) :
    muckM k 0 ≤ Real.sqrt 2 / Real.sqrt Real.pi := by
  let lam : ℝ := 2 * (k : ℝ) + 1
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hP0 : muckP k 0 = lam := by simp [muckP, lam]
  have hD0_ge : 1 ≤ muckD k 0 := by
    rw [muckD, hP0]
    linarith [show 0 ≤ (2 * lam + 3 * (0 : ℝ) ^ 2) / (4 * lam ^ 3) by positivity]
  have hsqrt_lam : (lam ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt lam := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le, Real.sqrt_eq_rpow]; norm_num
  have hsqrt_inv : (lam ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt lam)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le,
      show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hlam_pos.le,
      Real.sqrt_eq_rpow]
  rw [muckM, muckU, muckV, hP0]
  simp only [zero_div, zero_mul, sub_zero]
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hderiv : deriv (hermiteFunction (r + r)) 0 = 0 := by
      rw [← two_mul]; exact deriv_hermiteFunction_two_mul_zero r
    rw [hderiv, mul_zero, zero_pow (by norm_num), zero_div, add_zero, mul_pow, hsqrt_lam,
      ← two_mul, hermiteFunction_two_mul_zero_sq]
    have hlam_le : lam ≤ 2 * (2 * (r : ℝ) + 1) := by
      dsimp [lam]; push_cast; linarith
    have hsq_le : Real.sqrt lam ≤ Real.sqrt 2 * Real.sqrt (2 * (r : ℝ) + 1) := by
      rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt hlam_le
    have hw := Real.centralBinomHalf_le_inv_sqrt r
    have hprod : Real.sqrt lam * Real.centralBinomHalf r ≤ Real.sqrt 2 := by
      calc Real.sqrt lam * Real.centralBinomHalf r
          ≤ (Real.sqrt 2 * Real.sqrt (2 * (r : ℝ) + 1)) * (1 / Real.sqrt (2 * (r : ℝ) + 1)) :=
            mul_le_mul hsq_le hw (Real.centralBinomHalf_pos r).le (by positivity)
        _ = Real.sqrt 2 := by
            have hne : Real.sqrt (2 * (r : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hne]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hprod (Real.sqrt_nonneg _)
  · have hval : hermiteFunction (2 * r + 1) 0 = 0 := hermiteFunction_two_mul_add_one_zero r
    have hd : deriv (hermiteFunction (2 * r + 1)) 0 =
        Real.sqrt (2 * (2 * (r : ℝ) + 1)) * hermiteFunction (2 * r) 0 := by
      have h := mul_add_deriv_hermiteFunction (2 * r + 1) 0
      simp only [zero_mul, zero_add, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one] at h
      exact h
    rw [hval, mul_zero, zero_pow (by norm_num), zero_add]
    have hdiv_le : (lam ^ (-(1 / 4 : ℝ)) * deriv (hermiteFunction (2 * r + 1)) 0) ^ 2 /
          muckD (2 * r + 1) 0 ≤
        (lam ^ (-(1 / 4 : ℝ)) * deriv (hermiteFunction (2 * r + 1)) 0) ^ 2 :=
      div_le_self (sq_nonneg _) hD0_ge
    refine hdiv_le.trans ?_
    rw [mul_pow, hsqrt_inv, hd, mul_pow, Real.sq_sqrt (by positivity),
      hermiteFunction_two_mul_zero_sq]
    have hlam_eq : lam = 4 * (r : ℝ) + 3 := by dsimp [lam]; push_cast; ring
    have h2_le : 2 * (2 * (r : ℝ) + 1) ≤
        Real.sqrt 2 * (Real.sqrt (2 * (r : ℝ) + 1) * Real.sqrt lam) := by
      have h4r : 2 * (2 * (r : ℝ) + 1) ≤ lam := by rw [hlam_eq]; linarith
      have hsq_2r : Real.sqrt 2 * Real.sqrt (2 * (r : ℝ) + 1) ≤ Real.sqrt lam := by
        rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt h4r
      have hleft : 2 * (2 * (r : ℝ) + 1) =
          Real.sqrt 2 * (Real.sqrt (2 * (r : ℝ) + 1) *
            (Real.sqrt 2 * Real.sqrt (2 * (r : ℝ) + 1))) := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        have hsqr : Real.sqrt (2 * (r : ℝ) + 1) * Real.sqrt (2 * (r : ℝ) + 1) = 2 * (r : ℝ) + 1 :=
          Real.mul_self_sqrt (by positivity)
        calc 2 * (2 * (r : ℝ) + 1)
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt (2 * (r : ℝ) + 1) *
                Real.sqrt (2 * (r : ℝ) + 1)) := by rw [hsq2, hsqr]
          _ = Real.sqrt 2 * (Real.sqrt (2 * (r : ℝ) + 1) *
                (Real.sqrt 2 * Real.sqrt (2 * (r : ℝ) + 1))) := by ring
      rw [hleft]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq_2r (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hw := Real.centralBinomHalf_le_inv_sqrt r
    have hnum : (Real.sqrt lam)⁻¹ * (2 * (2 * (r : ℝ) + 1) * Real.centralBinomHalf r) ≤
        Real.sqrt 2 := by
      have hne_lam : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
      have hne_r : Real.sqrt (2 * (r : ℝ) + 1) ≠ 0 := by positivity
      calc (Real.sqrt lam)⁻¹ * (2 * (2 * (r : ℝ) + 1) * Real.centralBinomHalf r)
          ≤ (Real.sqrt lam)⁻¹ *
              (Real.sqrt 2 * (Real.sqrt (2 * (r : ℝ) + 1) * Real.sqrt lam) *
                (1 / Real.sqrt (2 * (r : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h2_le hw (Real.centralBinomHalf_pos r).le (by positivity))
              (by positivity)
        _ = Real.sqrt 2 := by field_simp [hne_lam, hne_r]
    calc (Real.sqrt lam)⁻¹ * (2 * (2 * (r : ℝ) + 1) * (Real.centralBinomHalf r / Real.sqrt Real.pi))
        = ((Real.sqrt lam)⁻¹ * (2 * (2 * (r : ℝ) + 1) * Real.centralBinomHalf r)) /
            Real.sqrt Real.pi := by ring
      _ ≤ Real.sqrt 2 / Real.sqrt Real.pi := div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)

private lemma muckenhoupt_lyapunov_hasDerivAt (k : ℕ) (x : ℝ) (hp : 0 < muckP k x) :
    HasDerivAt (muckM k)
      (-((muckV k x) ^ 2 * (3 * x * (3 * (2 * (k : ℝ) + 1) + 2 * x ^ 2) /
        (2 * (muckP k x) ^ 4)) / (muckD k x) ^ 2)) x := by
  let lam : ℝ := 2 * (k : ℝ) + 1
  have hp_d : ∀ y, HasDerivAt (muckP k) (-2 * y) y := fun y ↦ by
    change HasDerivAt (fun i : ℝ ↦ lam - i ^ 2) (-2 * y) y
    exact ((hasDerivAt_pow 2 y).const_sub lam).congr_deriv (by ring)
  have hrpow_d : ∀ r : ℝ,
      HasDerivAt (fun y ↦ (muckP k y) ^ r) ((-2 * x) * r * (muckP k x) ^ (r - 1)) x :=
    fun r ↦ (hp_d x).rpow_const (Or.inl hp.ne')
  have hh_d : HasDerivAt (hermiteFunction k) (deriv (hermiteFunction k) x) x :=
    ((contDiff_hermiteFunction k).differentiable (by simp) x).hasDerivAt
  have hdh_d : HasDerivAt (deriv (hermiteFunction k)) (-muckP k x * hermiteFunction k x) x :=
    (hasDerivAt_deriv_hermiteFunction k x).congr_deriv (by simp [muckP])
  have hu_d : HasDerivAt (muckU k) ((muckP k x) ^ (1 / 2 : ℝ) * muckV k x) x := by
    have h1 := (hrpow_d (1 / 4 : ℝ)).fun_mul hh_d
    refine h1.congr_deriv ?_
    have he1 : (muckP k x) ^ (1 / 2 : ℝ) * (muckP k x) ^ (-(1 / 4 : ℝ)) =
        (muckP k x) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    have he2 : (muckP k x) ^ (1 / 2 : ℝ) * (muckP k x) ^ (-(5 / 4 : ℝ)) =
        (muckP k x) ^ (1 / 4 - 1 : ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    dsimp only [muckV]
    linear_combination deriv (hermiteFunction k) x * he1.symm -
      (x / 2) * hermiteFunction k x * he2.symm
  have hv_d : HasDerivAt (muckV k) (-(muckP k x) ^ (1 / 2 : ℝ) * muckD k x * muckU k x) x := by
    have hterm1 := (hrpow_d (-(1 / 4 : ℝ))).fun_mul hdh_d
    have hterm2 :=
      (((hasDerivAt_id' x).div_const 2).fun_mul (hrpow_d (-(5 / 4 : ℝ)))).fun_mul hh_d
    refine (hterm1.fun_sub hterm2).congr_deriv ?_
    have he1 : (muckP k x) ^ (-(1 / 4 : ℝ)) * muckP k x =
        (muckP k x) ^ (1 / 2 : ℝ) * (muckP k x) ^ (1 / 4 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (muckP k x)]
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
    have he2 : (muckP k x) ^ (-(5 / 4 : ℝ)) =
        (muckP k x) ^ (1 / 2 : ℝ) * (muckP k x) ^ (1 / 4 : ℝ) / (muckP k x) ^ 2 := by
      rw [← Real.rpow_add hp,
        show (muckP k x) ^ 2 = (muckP k x) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
        ← Real.rpow_sub hp]
      norm_num
    have he3 : (muckP k x) ^ (-(5 / 4 : ℝ) - 1) =
        (muckP k x) ^ (1 / 2 : ℝ) * (muckP k x) ^ (1 / 4 : ℝ) / (muckP k x) ^ 3 := by
      rw [← Real.rpow_add hp,
        show (muckP k x) ^ 3 = (muckP k x) ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast],
        ← Real.rpow_sub hp]
      norm_num
    have hpx_ne : muckP k x ≠ 0 := hp.ne'
    have hid_d : -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) := by norm_num
    have hD_alg : muckD k x =
        1 + 1 / (2 * (muckP k x) ^ 2) + (5 / 4 : ℝ) * x ^ 2 / (muckP k x) ^ 3 := by
      have hp_eq : 2 * (k : ℝ) + 1 = muckP k x + x ^ 2 := by dsimp [muckP]; ring
      dsimp only [muckD]; rw [hp_eq]; field_simp [hpx_ne]; ring
    dsimp only [muckU]
    rw [hid_d, hD_alg]
    linear_combination -hermiteFunction k x * he1 -
      (1 / 2 * hermiteFunction k x) * he2 -
      (5 / 4 * x ^ 2 * hermiteFunction k x) * he3
  have hD_pos : 0 < muckD k x := by
    have hnn : 0 ≤ (2 * lam + 3 * x ^ 2) / (4 * (muckP k x) ^ 3) := by
      have : 0 < lam := by dsimp [lam]; positivity
      positivity
    dsimp only [muckD]; linarith
  have hD_d : HasDerivAt (muckD k)
      (3 * x * (3 * lam + 2 * x ^ 2) / (2 * (muckP k x) ^ 4)) x := by
    have hnum : HasDerivAt (fun y ↦ 2 * lam + 3 * y ^ 2) (6 * x) x := by
      simpa using
        ((hasDerivAt_const x (2 * lam)).fun_add ((hasDerivAt_pow 2 x).const_mul 3)).congr_deriv
          (by ring)
    have hden : HasDerivAt (fun y ↦ 4 * (muckP k y) ^ 3) (-24 * x * (muckP k x) ^ 2) x := by
      simpa using (((hp_d x).pow 3).const_mul 4).congr_deriv (by ring)
    have hq := (hnum.fun_div hden (by positivity)).const_add 1
    refine hq.congr_deriv ?_
    have hpx_ne : muckP k x ≠ 0 := hp.ne'
    have hp_eq : lam = muckP k x + x ^ 2 := by dsimp [lam, muckP]; ring
    rw [hp_eq]; field_simp [hpx_ne]; ring
  have hM_d := (hu_d.pow 2).fun_add ((hv_d.pow 2).fun_div hD_d hD_pos.ne')
  refine hM_d.congr_deriv ?_
  have hD_ne : muckD k x ≠ 0 := hD_pos.ne'
  dsimp only [Pi.pow_apply, lam]
  field_simp [hD_ne]; ring

private lemma turningPoint_region_two_gap {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < Real.sqrt (2 * (k : ℝ)) - Real.sqrt 2 * (k : ℝ) ^ (-(1 / 6 : ℝ))) :
    (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) ≤ muckP k x ∧
      (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)| ≤ 2 * muckP k x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  let x1 : ℝ := Real.sqrt (2 * (k : ℝ)) - Real.sqrt 2 * (k : ℝ) ^ (-(1 / 6 : ℝ))
  have hx_sq : x ^ 2 < x1 ^ 2 := sq_lt_sq' (by linarith) hx1
  have hcross : Real.sqrt (2 * (k : ℝ)) * (Real.sqrt 2 * (k : ℝ) ^ (-(1 / 6 : ℝ))) =
      2 * (k : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_mul zero_le_two, mul_assoc, mul_left_comm (Real.sqrt (k : ℝ)),
      ← mul_assoc (Real.sqrt 2), Real.mul_self_sqrt zero_le_two, Real.sqrt_eq_rpow,
      ← Real.rpow_add hk_pos]
    norm_num
  have hx1_sq : x1 ^ 2 =
      2 * (k : ℝ) - 4 * (k : ℝ) ^ (1 / 3 : ℝ) + 2 * (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
    dsimp only [x1]
    rw [sub_sq, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt zero_le_two,
      ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le,
      show -(1 / 6 : ℝ) * (2 : ℕ) = -(1 / 3 : ℝ) by norm_num]
    linear_combination -2 * hcross
  have hk_cmp : (k : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (k : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have h2k_gap : 2 * (k : ℝ) ^ (1 / 3 : ℝ) ≤ muckP k x := by
    dsimp only [muckP]; linarith
  have hlam3 : (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 3 : ℝ) := by
    have hle : 2 * (k : ℝ) + 1 ≤ 8 * (k : ℝ) := by linarith
    calc (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ)
        ≤ (8 * (k : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = (8 : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) :=
          Real.mul_rpow (by norm_num) hk_pos.le
      _ = 2 * (k : ℝ) ^ (1 / 3 : ℝ) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
          norm_num
  have hgap : (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) ≤ muckP k x := hlam3.trans h2k_gap
  have hp_pos : 0 < muckP k x := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hgap
  refine ⟨hgap, ?_⟩
  rw [show |x ^ 2 - (2 * (k : ℝ) + 1)| = muckP k x by
    rw [abs_sub_comm]; exact abs_of_pos hp_pos]
  linarith

private lemma turningPoint_region_two_bound {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < Real.sqrt (2 * (k : ℝ)) - Real.sqrt 2 * (k : ℝ) ^ (-(1 / 6 : ℝ))) :
    |hermiteFunction k x| ≤
      Real.sqrt (2 / Real.sqrt Real.pi) *
        ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) := by
  have hp_Icc : ∀ y ∈ Set.Icc 0 x, 0 < muckP k y := fun y hy ↦ by
    have hgap := (turningPoint_region_two_gap hk hy.1 (hy.2.trans_lt hx1)).1
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hgap
  have hanti : AntitoneOn (muckM k) (Set.Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
    · exact fun y hy ↦
        (muckenhoupt_lyapunov_hasDerivAt k y (hp_Icc y hy)).continuousAt.continuousWithinAt
    · exact fun y hy ↦
        (muckenhoupt_lyapunov_hasDerivAt k y
          (hp_Icc y (interior_subset hy))).differentiableAt.differentiableWithinAt
    · intro y hy
      have hyIcc := interior_subset hy
      rw [(muckenhoupt_lyapunov_hasDerivAt k y (hp_Icc y hyIcc)).deriv]
      have hy0 : 0 ≤ y := hyIcc.1
      have hpy : 0 < muckP k y := hp_Icc y hyIcc
      have hnum : 0 ≤ (muckV k y) ^ 2 *
          (3 * y * (3 * (2 * (k : ℝ) + 1) + 2 * y ^ 2) / (2 * (muckP k y) ^ 4)) := by
        positivity
      have hden : 0 ≤ (muckD k y) ^ 2 := sq_nonneg _
      linarith [div_nonneg hnum hden]
  have hM_le : muckM k x ≤ muckM k 0 := hanti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hM0_le : muckM k 0 ≤ Real.sqrt 2 / Real.sqrt Real.pi := muckenhoupt_origin_bound k
  have hD_pos : 0 < muckD k x := by
    have hpx := hp_Icc x ⟨hx0, le_rfl⟩
    dsimp only [muckD]; positivity
  have hu_sq_le : (muckU k x) ^ 2 ≤ Real.sqrt 2 / Real.sqrt Real.pi := by
    have hv_nonneg : 0 ≤ (muckV k x) ^ 2 / muckD k x := div_nonneg (sq_nonneg _) hD_pos.le
    dsimp only [muckM] at hM_le hM0_le
    linarith
  have hpx_pos : 0 < muckP k x := hp_Icc x ⟨hx0, le_rfl⟩
  have hgap2 := (turningPoint_region_two_gap hk hx0 hx1).2
  let A : ℝ := (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA_sq : A ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * (muckP k x) ^ (1 / 2 : ℝ) := by
    have hpow := Real.rpow_le_rpow hA_pos.le hgap2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [Real.mul_rpow zero_le_two hpx_pos.le, ← Real.sqrt_eq_rpow 2] at hpow
  have hu_eq : (muckU k x) ^ 2 = (muckP k x) ^ (1 / 2 : ℝ) * (hermiteFunction k x) ^ 2 := by
    dsimp only [muckU]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpx_pos.le]
    norm_num
  have hA_eq : (A ^ (1 / 4 : ℝ) * |hermiteFunction k x|) ^ 2 =
      A ^ (1 / 2 : ℝ) * (hermiteFunction k x) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le, sq_abs]
    norm_num
  have hsq_bound : (A ^ (1 / 4 : ℝ) * |hermiteFunction k x|) ^ 2 ≤ 2 / Real.sqrt Real.pi := by
    calc (A ^ (1 / 4 : ℝ) * |hermiteFunction k x|) ^ 2
        = A ^ (1 / 2 : ℝ) * (hermiteFunction k x) ^ 2 := hA_eq
      _ ≤ (Real.sqrt 2 * (muckP k x) ^ (1 / 2 : ℝ)) * (hermiteFunction k x) ^ 2 :=
          mul_le_mul_of_nonneg_right hA_sq (sq_nonneg _)
      _ = Real.sqrt 2 * (muckU k x) ^ 2 := by rw [hu_eq]; ring
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 / Real.sqrt Real.pi) :=
          mul_le_mul_of_nonneg_left hu_sq_le (Real.sqrt_nonneg 2)
      _ = 2 / Real.sqrt Real.pi := by
          rw [mul_div_assoc', Real.mul_self_sqrt zero_le_two]
  have hlin_bound :
      A ^ (1 / 4 : ℝ) * |hermiteFunction k x| ≤ Real.sqrt (2 / Real.sqrt Real.pi) := by
    have h1 := Real.sqrt_le_sqrt hsq_bound
    rwa [Real.sqrt_sq (by positivity)] at h1
  rw [show ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) =
      (A ^ (1 / 4 : ℝ))⁻¹ from Real.rpow_neg hA_pos.le (1 / 4),
    ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hA_pos _)]
  linarith [hlin_bound, mul_comm (A ^ (1 / 4 : ℝ)) |hermiteFunction k x|]

/-! ### Main Muckenhoupt bounds -/

/-- **Uniform Muckenhoupt turning-point envelope.** There exists an absolute constant `C > 0`
such that for all `k : ℕ` and `x : ℝ`,
`|hermiteFunction k x| ≤ C * ((2 * k + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * k + 1)|) ^ (-(1 / 4 : ℝ))`.
-/
theorem exists_abs_hermiteFunction_le_turningPoint :
    ∃ C > 0, ∀ k : ℕ, ∀ x : ℝ,
      |hermiteFunction k x| ≤
        C * ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, N₀, hres⟩ := ProbabilityTheory.exists_exp_bound_rescaledHermiteFunc (-2)
  let M : ℕ := max N₀ 2
  obtain ⟨C_small, hC_small, hsmall⟩ := exists_bound_turningPoint_lt M
  let C_reg1 : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * C₁ *
    (3 * Real.exp (2 * c₁) + 1 + c₁⁻¹)
  let C_reg2 : ℝ := Real.sqrt (2 / Real.sqrt Real.pi)
  let C : ℝ := max C_small (max C_reg1 C_reg2)
  have hC_pos : 0 < C := lt_of_lt_of_le hC_small (le_max_left _ _)
  refine ⟨C, hC_pos, fun k x ↦ ?_⟩
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y →
      |hermiteFunction k y| ≤
        C * ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |y ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have h := hnonneg (-x) (neg_nonneg.mpr hx)
      rwa [hermiteFunction_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        neg_sq] at h
  intro y hy
  by_cases hkM : k < M
  · refine (hsmall k hkM y).trans ?_
    gcongr
    exact le_max_left _ _
  · have hk_ge : M ≤ k := Nat.le_of_not_lt hkM
    have hkN₀ : N₀ ≤ k := (le_max_left N₀ 2).trans hk_ge
    have hk2 : 2 ≤ k := (le_max_right N₀ 2).trans hk_ge
    have hk1 : 1 ≤ k := by omega
    by_cases hy1 : Real.sqrt (2 * (k : ℝ)) - Real.sqrt 2 * (k : ℝ) ^ (-(1 / 6 : ℝ)) ≤ y
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      let u : ℝ := Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) * (y - Real.sqrt (2 * (k : ℝ)))
      have hu_ge : -2 ≤ u := by
        have hmul : Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) *
            (-(Real.sqrt 2 * (k : ℝ) ^ (-(1 / 6 : ℝ)))) = -2 := by
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
          have hpow : (k : ℝ) ^ (1 / 6 : ℝ) * (k : ℝ) ^ (-(1 / 6 : ℝ)) = 1 := by
            rw [← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero]
          calc Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) *
                (-(Real.sqrt 2 * (k : ℝ) ^ (-(1 / 6 : ℝ))))
              = -((Real.sqrt 2 * Real.sqrt 2) *
                  ((k : ℝ) ^ (1 / 6 : ℝ) * (k : ℝ) ^ (-(1 / 6 : ℝ)))) := by ring
            _ = -2 := by rw [hsq2, hpow]; norm_num
        calc -2 = Real.sqrt 2 * (k : ℝ) ^ (1 / 6 : ℝ) *
              (-(Real.sqrt 2 * (k : ℝ) ^ (-(1 / 6 : ℝ)))) := hmul.symm
          _ ≤ u := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hres_u := hres k hkN₀ k (Or.inl rfl) u hu_ge
      refine (turningPoint_region_one_bound hC₁ hc₁ hk1 hy1 hres_u).trans ?_
      gcongr
      exact (le_max_left _ _).trans (le_max_right _ _)
    · refine (turningPoint_region_two_bound hk2 hy (lt_of_not_ge hy1)).trans ?_
      gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Uniform polynomial sup-norm upper bound.** There exists `C > 0` such that
`|hermiteFunction k x| ≤ C * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ))` for all `k : ℕ` and `x : ℝ`. -/
theorem exists_abs_hermiteFunction_le_pow :
    ∃ C > 0, ∀ k : ℕ, ∀ x : ℝ,
      |hermiteFunction k x| ≤ C * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) := by
  obtain ⟨C, hC, htp⟩ := exists_abs_hermiteFunction_le_turningPoint
  refine ⟨C, hC, fun k x ↦ ?_⟩
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbase : ((k : ℝ) + 1) ^ (1 / 3 : ℝ) ≤
      (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)| := by
    have h1 : ((k : ℝ) + 1) ^ (1 / 3 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hk1_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
    linarith [abs_nonneg (x ^ 2 - (2 * (k : ℝ) + 1))]
  have hrpow : ((2 * (k : ℝ) + 1) ^ (1 / 3 : ℝ) + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 / 4 : ℝ)) ≤
      ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) := by
    have hr := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hk1_pos _) hbase
      (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    rwa [← Real.rpow_mul hk1_pos.le, show (1 / 3 : ℝ) * -(1 / 4 : ℝ) = -(1 / 12 : ℝ) by norm_num]
      at hr
  exact (htp k x).trans (mul_le_mul_of_nonneg_left hrpow hC.le)

private lemma exists_pos_abs_hermiteFunction (k : ℕ) : ∃ x : ℝ, 0 < |hermiteFunction k x| := by
  by_contra! hle
  have hzero : (fun x : ℝ ↦ hermiteFunction k x * hermiteFunction k x) = fun _ ↦ 0 := by
    funext x
    have hx : hermiteFunction k x = 0 := abs_eq_zero.mp (le_antisymm (hle x) (abs_nonneg _))
    simp [hx]
  have hint := integral_hermiteFunction_mul_hermiteFunction k k
  simp [hzero] at hint

/-- **Uniform supremum lower bound (pointwise witness form).** There exists `c > 0` such that
for every `k : ℕ`, there exists `x : ℝ` with
`c * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ |hermiteFunction k x|`. -/
theorem exists_abs_hermiteFunction_sup_lower :
    ∃ c > 0, ∀ k : ℕ, ∃ x : ℝ,
      c * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ |hermiteFunction k x| := by
  have hlim : Tendsto (fun N ↦ ProbabilityTheory.rescaledHermiteFunc N N 0)
      atTop (𝓝 (Real.airyAi 0)) := by
    simpa only [airyEdgeFunc_eq_airyAi] using ProbabilityTheory.tendsto_rescaledHermiteFunc_self 0
  have hai_pos : 0 < Real.airyAi 0 := ProbabilityTheory.airyAi_pos_of_nonneg le_rfl
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (Real.airyAi 0 / 2) (half_pos hai_pos)
  let M : ℕ := max N₀ 1
  have hlarge : ∀ k ≥ M,
      (2 ^ (1 / 4 : ℝ) * (Real.airyAi 0 / 2)) * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤
        |hermiteFunction k (Real.sqrt (2 * (k : ℝ)))| := by
    intro k hk
    have hkN₀ : N₀ ≤ k := (le_max_left N₀ 1).trans hk
    have hk1 : 1 ≤ k := (le_max_right N₀ 1).trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hdist := hN₀ k hkN₀
    rw [Real.dist_eq] at hdist
    have hge : Real.airyAi 0 / 2 ≤ |ProbabilityTheory.rescaledHermiteFunc k k 0| := by
      have h1 : Real.airyAi 0 / 2 ≤ ProbabilityTheory.rescaledHermiteFunc k k 0 := by
        linarith [(abs_lt.mp hdist).1]
      exact h1.trans (le_abs_self _)
    rw [rescaledHermiteFunc_eq, ProbabilityTheory.gueEdgeScale_zero_arg, abs_mul,
      abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (-(1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 12))]
      at hge
    have hpow_le : ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 12 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hk_pos (by linarith) (by norm_num)
    have h2_eq : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add zero_lt_two]; norm_num
    have hk_eq : (k : ℝ) ^ (-(1 / 12 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 12) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    calc (2 ^ (1 / 4 : ℝ) * (Real.airyAi 0 / 2)) * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ))
        ≤ (2 ^ (1 / 4 : ℝ) * (Real.airyAi 0 / 2)) * (k : ℝ) ^ (-(1 / 12 : ℝ)) := by
          gcongr
      _ ≤ (2 ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 12) *
            |hermiteFunction k (Real.sqrt (2 * (k : ℝ)))|)) * (k : ℝ) ^ (-(1 / 12 : ℝ)) := by
          gcongr
      _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 4)) *
            ((k : ℝ) ^ (-(1 / 12 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 12)) *
            |hermiteFunction k (Real.sqrt (2 * (k : ℝ)))| := by ring
      _ = |hermiteFunction k (Real.sqrt (2 * (k : ℝ)))| := by rw [h2_eq, hk_eq, one_mul, one_mul]
  choose x0 hx0 using exists_pos_abs_hermiteFunction
  let f : ℕ → ℝ := fun k ↦ |hermiteFunction k (x0 k)| * ((k : ℝ) + 1) ^ (1 / 12 : ℝ)
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ mul_pos (hx0 k) (Real.rpow_pos_of_pos (by positivity) _)
  have hne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k_min, _, hk_min⟩ := (Finset.range M).exists_min_image f hne
  let c : ℝ := min (2 ^ (1 / 4 : ℝ) * (Real.airyAi 0 / 2)) (f k_min)
  refine ⟨c, lt_min (by positivity) (hf_pos k_min), fun k ↦ ?_⟩
  by_cases hk : M ≤ k
  · refine ⟨Real.sqrt (2 * (k : ℝ)), ?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)).trans
      (hlarge k hk)
  · refine ⟨x0 k, ?_⟩
    have hfk : c ≤ f k :=
      (min_le_right _ _).trans (hk_min k (Finset.mem_range.mpr (Nat.lt_of_not_ge hk)))
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk12 : ((k : ℝ) + 1) ^ (1 / 12 : ℝ) * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) = 1 := by
      rw [← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero]
    calc c * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ))
        ≤ f k * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) :=
          mul_le_mul_of_nonneg_right hfk (Real.rpow_nonneg hk_pos.le _)
      _ = |hermiteFunction k (x0 k)| *
            (((k : ℝ) + 1) ^ (1 / 12 : ℝ) * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ))) := by
          dsimp [f]; ring
      _ = |hermiteFunction k (x0 k)| := by rw [hk12, mul_one]

/-- **Uniform supremum lower bound (`ciSup` form).** There exists `c > 0` such that for every
`k : ℕ`, `x ↦ |hermiteFunction k x|` is bounded above on `ℝ` and
`c * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ ⨆ x : ℝ, |hermiteFunction k x|`. -/
theorem exists_ciSup_abs_hermiteFunction_ge :
    ∃ c > 0, ∀ k : ℕ,
      BddAbove (Set.range fun x ↦ |hermiteFunction k x|) ∧
        c * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ ⨆ x : ℝ, |hermiteFunction k x| := by
  obtain ⟨C, _, hup⟩ := exists_abs_hermiteFunction_le_pow
  obtain ⟨c, hc, hlow⟩ := exists_abs_hermiteFunction_sup_lower
  refine ⟨c, hc, fun k ↦ ?_⟩
  have hbdd : BddAbove (Set.range fun x ↦ |hermiteFunction k x|) :=
    ⟨C * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)), Set.forall_mem_range.mpr (hup k)⟩
  obtain ⟨x, hx⟩ := hlow k
  exact ⟨hbdd, hx.trans (le_ciSup hbdd x)⟩

/-- Non-vacuity witness: the ground-state Hermite function has strictly positive modulus at `0`. -/
theorem hermiteFunction_zero_abs_pos : 0 < |hermiteFunction 0 0| := by
  rw [hermiteFunction_zero, zero_pow (by norm_num), zero_div, neg_zero, Real.exp_zero]
  positivity

end Real

namespace Finset

/-! ### Odd-grid spacing and monotone rearrangement bound -/

/-- **Odd-grid spacing bound.** For any finite index set `S : Finset ℕ`, real `x : ℝ`, and
`m : ℕ`, at most `m` indices `k ∈ S` satisfy `|x ^ 2 - (2 * (k : ℝ) + 1)| < m`. -/
theorem card_filter_abs_sq_sub_odd_lt (S : Finset ℕ) (x : ℝ) (m : ℕ) :
    (S.filter fun k : ℕ ↦ |x ^ 2 - (2 * (k : ℝ) + 1)| < (m : ℝ)).card ≤ m := by
  let T : Finset ℕ := S.filter fun k : ℕ ↦ |x ^ 2 - (2 * (k : ℝ) + 1)| < (m : ℝ)
  change T.card ≤ m
  by_cases hT : T.Nonempty
  · let a : ℕ := T.min' hT
    let b : ℕ := T.max' hT
    have ha_mem : a ∈ T := min'_mem T hT
    have hb_mem : b ∈ T := max'_mem T hT
    have ha_lt : |x ^ 2 - (2 * (a : ℝ) + 1)| < (m : ℝ) := (mem_filter.mp ha_mem).2
    have hb_lt : |x ^ 2 - (2 * (b : ℝ) + 1)| < (m : ℝ) := (mem_filter.mp hb_mem).2
    have h2 : 2 * ((b : ℝ) - (a : ℝ)) < 2 * (m : ℝ) := by
      linarith [(abs_lt.mp ha_lt).2, (abs_lt.mp hb_lt).1]
    have hba : b < a + m := by
      have : (b : ℝ) < (a : ℝ) + (m : ℝ) := by linarith
      exact_mod_cast this
    have hsub : T ⊆ Icc a b := fun k hk ↦
      mem_Icc.mpr ⟨min'_le T k hk, le_max' T k hk⟩
    calc T.card ≤ (Icc a b).card := card_le_card hsub
      _ = b + 1 - a := Nat.card_Icc a b
      _ ≤ m := by omega
  · rw [not_nonempty_iff_eq_empty.mp hT, card_empty]
    exact Nat.zero_le m

/-- **Monotone rearrangement bound on odd grids.** For any `S : Finset ℕ`, `x : ℝ`, `A > 0`, and
`q ≥ 0`, `∑ k ∈ S, (A + |x ^ 2 - (2 * k + 1)|) ^ (-q) ≤ ∑ j ∈ range S.card, (A + j) ^ (-q)`. -/
theorem sum_rpow_add_abs_sq_sub_odd_le (S : Finset ℕ) (x : ℝ) {A : ℝ} (hA : 0 < A)
    {q : ℝ} (hq : 0 ≤ q) :
    ∑ k ∈ S, (A + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-q) ≤
      ∑ j ∈ range S.card, (A + (j : ℝ)) ^ (-q) := by
  let e : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let d : Fin S.card → ℝ := fun i ↦ |x ^ 2 - (2 * ((e i : ℕ) : ℝ) + 1)|
  let σ : Equiv.Perm (Fin S.card) := Tuple.sort d
  have hmono : Monotone (d ∘ σ) := Tuple.monotone_sort d
  have hge : ∀ j : Fin S.card, (j.val : ℝ) ≤ (d ∘ σ) j := fun j ↦ by
    by_contra! hlt
    have hj_lt : j.val <
        (univ.filter fun i : Fin S.card ↦ (d ∘ σ) i < (j.val : ℝ)).card :=
      (Tuple.lt_card_lt_iff_apply_lt_of_monotone hmono).mpr hlt
    have hcard_le :
        (univ.filter fun i : Fin S.card ↦ (d ∘ σ) i < (j.val : ℝ)).card ≤
          (S.filter fun k : ℕ ↦ |x ^ 2 - (2 * (k : ℝ) + 1)| < (j.val : ℝ)).card := by
      refine card_le_card_of_injOn (fun i ↦ (e (σ i) : ℕ)) (fun i hi ↦ ?_)
        (fun i₁ _ i₂ _ h ↦ σ.injective (e.injective (Subtype.ext h)))
      have hi' : (d ∘ σ) i < (j.val : ℝ) := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨(e (σ i)).property, hi'⟩
    have hT_le :
        (S.filter fun k : ℕ ↦ |x ^ 2 - (2 * (k : ℝ) + 1)| < (j.val : ℝ)).card ≤ j.val :=
      card_filter_abs_sq_sub_odd_lt S x j.val
    omega
  have hlhs : ∑ k ∈ S, (A + |x ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-q) =
      ∑ j : Fin S.card, (A + (d ∘ σ) j) ^ (-q) := by
    rw [← sum_coe_sort S, ← e.sum_comp, ← Equiv.sum_comp (σ : Fin S.card ≃ Fin S.card)]
    rfl
  have hrhs : ∑ j : Fin S.card, (A + (j.val : ℝ)) ^ (-q) =
      ∑ j ∈ range S.card, (A + (j : ℝ)) ^ (-q) :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (A + (j : ℝ)) ^ (-q)) S.card
  rw [hlhs, ← hrhs]
  refine sum_le_sum fun j _ ↦ ?_
  have hAj : 0 < A + (j.val : ℝ) := by positivity
  exact Real.rpow_le_rpow_of_nonpos hAj (by linarith [hge j]) (neg_nonpos.mpr hq)

/-- Concrete numerical witness for the odd-grid rearrangement bound at `S = {0, 1, 2}`,
`x = 1`, `A = 1`, `q = 1`: the exact sum equals `23 / 15 < 11 / 6`. -/
theorem oddGrid_sum_witness :
    ∑ k ∈ range 3, ((1 : ℝ) + |(1 : ℝ) ^ 2 - (2 * (k : ℝ) + 1)|) ^ (-(1 : ℝ)) = 23 / 15 ∧
      ∑ j ∈ range 3, ((1 : ℝ) + (j : ℝ)) ^ (-(1 : ℝ)) = 11 / 6 := by
  constructor
  · simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    norm_num [Real.rpow_neg_one]
  · simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    norm_num [Real.rpow_neg_one]

end Finset

end
