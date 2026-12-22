/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.NumberTheory.Analytic.CircleMethod.DiagonalQuadTheta
public import PaperLib.NumberTheory.Analytic.CircleMethod.QuaternaryKloosterman

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumberTheory.Analytic.CircleMethod.QuaternaryArcEstimates
import PaperLib.NumberTheory.Analytic.CircleMethod.QuaternaryKloostermanInv
import PaperLib.NumberTheory.Analytic.RomanoffSumset.FareyDissection

/-!
# Kloosterman Circle Method for General Diagonal Quaternary Quadratic Forms

This module defines the quaternary singular series $\mathfrak{S}(a; m)$ and singular integral
$I(a; m; Y)$ for an arbitrary nonzero diagonal quaternary quadratic form
$\sum_{j=0}^{3} a_j x_j^2$ ($a_j \in \mathbb{Z} \setminus \{0\}$) of any signature, proves
their reality and absolute convergence, and establishes the Kloosterman circle-method asymptotic
formula for $N_w(a; m; Y)$ with error
$O_\varepsilon((\prod_j |a_j|^{3/2}) (\sum_{d \mid |m|} d^{-3/4}) Y^{7/4 + \varepsilon})$ and
$O_{\varepsilon,\theta}((\prod_j |a_j|^{3/2}) |m|^\theta Y^{7/4 + \varepsilon})$ for all $Y \ge 1$
and $m \ne 0$.

## Main definitions

- `PaperLib.NumberTheory.Analytic.CircleMethod.singularSeries`: the quaternary singular series
  $\mathfrak{S}(a; m) = \sum_{q=1}^{\infty} q^{-4} S(q; a, 0, m, 0)$.
- `PaperLib.NumberTheory.Analytic.CircleMethod.singularIntegral`: the quaternary singular integral
  $I(a; m; Y) = (\prod_{j=0}^{3} \sqrt{|a_j|})^{-1} I_{\mathrm{intSign} \circ a}(Y; m)$.

## Main results

- `PaperLib.NumberTheory.Analytic.CircleMethod.im_singularSeries_eq_zero`: reality of
  $\mathfrak{S}(a; m)$.
- `PaperLib.NumberTheory.Analytic.CircleMethod.singularSeries_summable`: absolute convergence of
  $\mathfrak{S}(a; m)$ for nonzero $a_j$ and $m \ne 0$.
- `PaperLib.NumberTheory.Analytic.CircleMethod.im_singularIntegral_eq_zero`,
  `PaperLib.NumberTheory.Analytic.CircleMethod.norm_singularIntegral_le`,
  `PaperLib.NumberTheory.Analytic.CircleMethod.singularIntegral_eq_of_balanced`: reality, uniform
  upper bound, and balanced signature $(2, 2)$ evaluation of $I(a; m; Y)$.
- `PaperLib.NumberTheory.Analytic.CircleMethod.exists_weightedQuatCount_approx_divisorSum`:
  divisor-sum error bound for $N_w(a; m; Y)$ uniformly for $Y \ge 1$ and $m \ne 0$.
- `PaperLib.NumberTheory.Analytic.CircleMethod.exists_weightedQuatCount_approx`,
  `PaperLib.NumberTheory.Analytic.CircleMethod.exists_weightedQuatCount_approx_balanced`:
  polynomial-in-$|m|$ error bounds for general and balanced $(2, 2)$ forms.

## References

- H. D. Kloosterman, *On the representation of numbers in the form $ax^2 + by^2 + cz^2 + dt^2$*,
  Acta Mathematica 49 (1926), 407–464.
- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004.
- R. C. Vaughan, *The Hardy-Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  Cambridge University Press, 1997 (DOI: `10.1017/cbo9780511470929`).

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
* Xiao-Hui Yan, Ya-Ting Xu, *A necessary condition for a Romanoff type theorem*,
  arXiv:2610.28237 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberTheory.Analytic.CircleMethod

open Filter Finset MeasureTheory
open PaperLib.NumberTheory.RomanoffSumset

private lemma one_le_prod4 {f : Fin 4 → ℝ} (hf : ∀ j, 1 ≤ f j) : 1 ≤ ∏ j : Fin 4, f j := by
  simpa using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ hf j

/-! ### 2. Quaternary Singular Series and Singular Integral -/

/-- Quaternary singular series $\mathfrak{S}(a; m) = \sum_{q \ge 1} q^{-4} S(q; a, 0, m, 0)$. -/
noncomputable def singularSeries (a : Fin 4 → ℤ) (m : ℤ) : ℂ :=
  ∑' q : ℕ, if q = 0 then 0 else diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4

/-- Definitional unfolding of `singularSeries`. -/
theorem singularSeries_def (a : Fin 4 → ℤ) (m : ℤ) :
    singularSeries a m =
      ∑' q : ℕ, if q = 0 then 0 else diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4 := by
  rfl

private lemma im_diagQuadKloostermanSum_zero_eq_zero (q : ℕ) (a : Fin 4 → ℤ) (m : ℤ) :
    (diagQuadKloostermanSum q a 0 m 0).im = 0 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [diagQuadKloostermanSum_def]
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    have hcop_neg : ∀ c, c < q → Nat.Coprime c q → Nat.Coprime ((q - c) % q) q := fun c hc h ↦ by
      rcases eq_or_ne c 0 with rfl | hc0
      · simpa using h
      · rw [Nat.mod_eq_of_lt (by omega : q - c < q)]
        have h1 : c.Coprime (q - c) := (Nat.coprime_sub_self_right (by omega : c ≤ q)).mpr h
        have h2 : q - (q - c) = c := by omega
        exact ((Nat.coprime_sub_self_left (by omega : q - c ≤ q)).mp (by simpa [h2] using h1)).symm
    have hconj : star (diagQuadKloostermanSum q a 0 m 0) = diagQuadKloostermanSum q a 0 m 0 := by
      rw [diagQuadKloostermanSum_def, star_sum]
      refine Finset.sum_bij (fun c _ ↦ (q - c) % q)
        (fun c hc ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hc ⊢
          exact ⟨Nat.mod_lt _ hq_pos, hcop_neg c hc.1 hc.2⟩)
        (fun c₁ hc₁ c₂ hc₂ h ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hc₁ hc₂
          rcases eq_or_ne c₁ 0 with rfl | h1 <;> rcases eq_or_ne c₂ 0 with rfl | h2
          · rfl
          · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : q - c₂ < q)] at h; omega
          · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : q - c₁ < q)] at h; omega
          · rw [Nat.mod_eq_of_lt (by omega : q - c₁ < q),
              Nat.mod_eq_of_lt (by omega : q - c₂ < q)] at h; omega)
        (fun c hc ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hc
          refine ⟨(q - c) % q, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq_pos), hcop_neg c hc.1 hc.2⟩, ?_⟩
          rcases eq_or_ne c 0 with rfl | hc0
          · simp
          · rw [Nat.mod_eq_of_lt (by omega : q - c < q), show q - (q - c) = c by omega,
              Nat.mod_eq_of_lt hc.1])
        (fun c hc ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hc
          have hq_dvd : (q : ℤ) ∣ -(c : ℤ) - (((q - c) % q : ℕ) : ℤ) := by
            rcases eq_or_ne c 0 with rfl | hc0
            · simp
            · rw [Nat.mod_eq_of_lt (by omega : q - c < q)]
              exact ⟨-1, by push_cast [show c ≤ q by omega]; ring⟩
          rw [star_mul, mul_comm, star_prod, star_addCharZMod]; congr 1
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [quadGaussSum_def, quadGaussSum_def, star_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Pi.zero_apply, zero_mul, add_zero, star_addCharZMod]
            exact addCharZMod_eq_of_dvd_sub (by
              rw [show -((c : ℤ) * a j * (r : ℤ) ^ 2) -
                  (((q - c) % q : ℕ) : ℤ) * a j * (r : ℤ) ^ 2 =
                  (-(c : ℤ) - (((q - c) % q : ℕ) : ℤ)) * (a j * (r : ℤ) ^ 2) by ring]
              exact dvd_mul_of_dvd_left hq_dvd _)
          · exact addCharZMod_eq_of_dvd_sub (by
              rw [show -(-(c : ℤ) * m + 0) - (-(((q - c) % q : ℕ) : ℤ) * m + 0) =
                  -(-(c : ℤ) - (((q - c) % q : ℕ) : ℤ)) * m by ring]
              exact dvd_mul_of_dvd_left hq_dvd.neg_right m))
    have him := congrArg Complex.im hconj
    rw [Complex.star_def, Complex.conj_im] at him; linarith

/-- Absolute convergence of the quaternary singular series for nonzero `a_j` and `m ≠ 0`. -/
theorem singularSeries_summable {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    Summable (fun q : ℕ ↦
      if q = 0 then (0 : ℂ) else diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4) := by
  obtain ⟨CK, _, hK⟩ := exists_norm_diagQuadKloostermanSum_le_abs (ε := (1 : ℝ) / 4) (by norm_num)
  let C : ℝ := CK * (m.natAbs : ℝ) ^ ((1 : ℝ) / 2) *
    ∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)
  refine Summable.of_norm_bounded
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < (5 : ℝ) / 4)).mul_left C) fun q ↦ ?_
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    simp only [hq0, ↓reduceIte, norm_div, norm_pow, Complex.norm_natCast]
    have hgcd : ((Nat.gcd q m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤
        (m.natAbs : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (Nat.gcd_dvd_right _ _))
        (by norm_num)
    have hq_exp : (q : ℝ) ^ ((5 : ℝ) / 2 + 1 / 4) * ((q : ℝ) ^ 4)⁻¹ =
        ((q : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
      rw [← Real.rpow_natCast (q : ℝ) 4, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos,
        ← Real.rpow_neg hq_pos.le]; congr 1; norm_num
    calc ‖diagQuadKloostermanSum q a 0 m 0‖ / (q : ℝ) ^ 4
        ≤ (CK * (q : ℝ) ^ ((5 : ℝ) / 2 + 1 / 4) * ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
            (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2))) / (q : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right (hK q hq1 a 0 ha m hm) (by positivity)
      _ ≤ (CK * (q : ℝ) ^ ((5 : ℝ) / 2 + 1 / 4) * ((m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
            (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2))) / (q : ℝ) ^ 4 := by gcongr
      _ = C * ((q : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
          dsimp only [C]; rw [div_eq_mul_inv, ← hq_exp]; ring

/-- Reality of `singularSeries`: `(singularSeries a m).im = 0` for nonzero `a_j` and `m ≠ 0`. -/
@[simp]
theorem im_singularSeries_eq_zero {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    (singularSeries a m).im = 0 := by
  have hf_im : ∀ q : ℕ,
      (if q = 0 then (0 : ℂ) else diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4).im = 0 :=
    fun q ↦ by
      split_ifs with hq0
      · simp
      · rw [show (q : ℂ) ^ 4 = (((q : ℝ) ^ 4 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im,
          im_diagQuadKloostermanSum_zero_eq_zero, zero_div]
  change Complex.imCLM (∑' q : ℕ,
      if q = 0 then (0 : ℂ) else diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4) = 0
  rw [Complex.imCLM.map_tsum (singularSeries_summable ha hm)]
  simp only [Complex.imCLM_apply, hf_im, tsum_zero]

private lemma norm_singularSeries_sub_sum_le {ε₁ CK : ℝ} (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 8)
    (hCK : 0 < CK)
    (hK : ∀ (q : ℕ), 1 ≤ q → ∀ (a h : Fin 4 → ℤ), (∀ j, a j ≠ 0) →
      ∀ (m : ℤ), m ≠ 0 → ‖diagQuadKloostermanSum q a h m 0‖ ≤
        CK * (q : ℝ) ^ ((5 : ℝ) / 2 + ε₁) * ((Nat.gcd q m.natAbs : ℝ) ^ ((1 : ℝ) / 2)) *
          (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)))
    {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0) {m : ℤ} (hm : m ≠ 0) {Q : ℕ} (hQ : 1 ≤ Q) :
    ‖singularSeries a m - ∑ q ∈ Finset.Icc 1 Q, diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4‖ ≤
      CK * (1 + 1 / ((5 : ℝ) / 4 - ε₁ - 1)) * (∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)) *
        (Q : ℝ) ^ (-((1 : ℝ) / 4 - ε₁)) *
        ∑ d ∈ m.natAbs.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4) := by
  let α : ℝ := (5 : ℝ) / 4 - ε₁
  have hα : 1 < α := by dsimp [α]; linarith
  have hM : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  have hsplit : singularSeries a m -
      ∑ q ∈ Finset.Icc 1 Q, diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4 =
      ∑' k : ℕ, diagQuadKloostermanSum (k + Q + 1) a 0 m 0 / ((k + Q + 1 : ℕ) : ℂ) ^ 4 := by
    have h1 := (singularSeries_summable ha hm).sum_add_tsum_nat_add (Q + 1)
    have hhead : (∑ q ∈ Finset.range (Q + 1),
          if q = 0 then (0 : ℂ) else diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4) =
        ∑ q ∈ Finset.Icc 1 Q, diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4 := by
      rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ Q + 1), ite_eq_left_iff.mpr (by omega),
        zero_add]
      exact Finset.sum_congr (by ext x; simp) fun q hq ↦
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by have := (Finset.mem_Ico.mp hq).1; omega)
    have htail : (∑' k : ℕ, if k + (Q + 1) = 0 then (0 : ℂ) else
          diagQuadKloostermanSum (k + (Q + 1)) a 0 m 0 / ((k + (Q + 1) : ℕ) : ℂ) ^ 4) =
        ∑' k : ℕ, diagQuadKloostermanSum (k + Q + 1) a 0 m 0 / ((k + Q + 1 : ℕ) : ℂ) ^ 4 :=
      tsum_congr fun k ↦ by simp [show k + (Q + 1) = k + Q + 1 by omega]
    rw [singularSeries, ← h1, hhead, htail, add_sub_cancel_left]
  rw [hsplit]
  let P_half : ℝ := ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)
  have hP_eq : (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((1 : ℝ) / 2)) = P_half :=
    Finset.prod_congr rfl fun j _ ↦ (Real.sqrt_eq_rpow _).symm
  have hpt : ∀ k : ℕ, ‖diagQuadKloostermanSum (k + Q + 1) a 0 m 0 / ((k + Q + 1 : ℕ) : ℂ) ^ 4‖ ≤
      CK * P_half * (((Nat.gcd (k + Q + 1) m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
        ((k + Q + 1 : ℕ) : ℝ) ^ (-α)) := fun k ↦ by
    have hq1 : 1 ≤ k + Q + 1 := by omega
    have hq_pos : (0 : ℝ) < ((k + Q + 1 : ℕ) : ℝ) := by exact_mod_cast hq1
    have hgcd_pos : (0 : ℝ) < (Nat.gcd (k + Q + 1) m.natAbs : ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_left m.natAbs hq1
    simp only [norm_div, norm_pow, Complex.norm_natCast]
    have hgcd_le : ((Nat.gcd (k + Q + 1) m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤
        ((Nat.gcd (k + Q + 1) m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
          ((k + Q + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show (1 : ℝ) / 2 = (1 : ℝ) / 4 + (1 : ℝ) / 4 by norm_num, Real.rpow_add hgcd_pos]
      gcongr; exact_mod_cast Nat.gcd_le_left m.natAbs hq1
    have hq_inv : (((k + Q + 1 : ℕ) : ℝ) ^ 4)⁻¹ = ((k + Q + 1 : ℕ) : ℝ) ^ (-(4 : ℝ)) := by
      rw [Real.rpow_neg hq_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hq_pow : ((k + Q + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε₁) *
          ((k + Q + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ((k + Q + 1 : ℕ) : ℝ) ^ (-(4 : ℝ)) =
        ((k + Q + 1 : ℕ) : ℝ) ^ (-α) := by
      rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 1; dsimp [α]; ring
    have hK0 := hK (k + Q + 1) hq1 a 0 ha m hm; rw [hP_eq] at hK0
    calc _ ≤ (CK * ((k + Q + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε₁) *
              ((Nat.gcd (k + Q + 1) m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * P_half) /
            ((k + Q + 1 : ℕ) : ℝ) ^ 4 := div_le_div_of_nonneg_right hK0 (by positivity)
      _ ≤ (CK * ((k + Q + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε₁) *
              (((Nat.gcd (k + Q + 1) m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
                ((k + Q + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) * P_half) /
            ((k + Q + 1 : ℕ) : ℝ) ^ 4 := by gcongr
      _ = CK * P_half * (((Nat.gcd (k + Q + 1) m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
            ((k + Q + 1 : ℕ) : ℝ) ^ (-α)) := by
          rw [div_eq_mul_inv, hq_inv, ← hq_pow]; ring
  have hdom_sum : Summable (fun k : ℕ ↦ CK * P_half *
      (((Nat.gcd (k + Q + 1) m.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
        ((k + Q + 1 : ℕ) : ℝ) ^ (-α))) :=
    (((summable_nat_add_iff (Q + 1)).mpr (summable_gcd_rpow_div_rpow hα hM)).mul_left
      (CK * P_half)).congr fun k ↦ by simp [show k + (Q + 1) = k + Q + 1 by omega]
  have htail_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom_sum
  have h1 := (norm_tsum_le_tsum_norm htail_norm).trans (htail_norm.tsum_le_tsum hpt hdom_sum)
  rw [tsum_mul_left] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left (tsum_tail_gcd_rpow_le hα hQ hM)
    (mul_nonneg hCK.le (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _))).trans (le_of_eq ?_))
  dsimp [α, P_half]; ring_nf

/-- Quaternary singular integral for general diagonal coefficients `a : Fin 4 → ℤ`:
$$I(a; m; Y) = \left(\prod_{j=0}^{3} \sqrt{|a_j|}\right)^{-1}
  I_{\mathrm{intSign} \circ a}(Y; m).$$ -/
noncomputable def singularIntegral (a : Fin 4 → ℤ) (m Y : ℝ) : ℂ :=
  (((∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
    signedSingularIntegral (fun j ↦ intSign (a j)) Y m

/-- Definitional unfolding of `singularIntegral`. -/
theorem singularIntegral_def (a : Fin 4 → ℤ) (m Y : ℝ) :
    singularIntegral a m Y =
      (((∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
        signedSingularIntegral (fun j ↦ intSign (a j)) Y m := by
  rfl

private lemma signedLorentzian_eq_prod_cpow {s : Fin 4 → ℤ} (hs : ∀ j, s j ^ 2 = 1)
    {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    signedLorentzian s Y β =
      ∏ j : Fin 4,
        ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2) := by
  have hs_ne : ∀ j, s j ≠ 0 := fun j h0 ↦ by have := hs j; rw [h0] at this; norm_num at this
  have hpi := prod_cpow_half_diagQuad_eq hs_ne hY β
  have hnat : ∀ j, ((s j).natAbs : ℝ) = 1 := fun j ↦ by
    rcases sq_eq_one_iff.mp (hs j) with h1 | h1 <;> simp [h1]
  have hsign : (fun j ↦ intSign (s j)) = s := funext fun j ↦ by
    rcases sq_eq_one_iff.mp (hs j) with h1 | h1
    · rw [h1, intSign_eq_one_of_pos (by norm_num)]
    · rw [h1, intSign_eq_neg_one_of_neg (by norm_num)]
  simp_rw [hnat, Real.sqrt_one, Finset.prod_const_one, inv_one, Complex.ofReal_one, one_mul,
    hsign] at hpi
  exact hpi.symm

/-- Reality of `singularIntegral`: `(singularIntegral a m Y).im = 0`
for nonzero `a_j` and `Y > 0`. -/
theorem im_singularIntegral_eq_zero {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0) {Y : ℝ} (hY : 0 < Y)
    (m : ℝ) : (singularIntegral a m Y).im = 0 := by
  let _ := ha
  let s : Fin 4 → ℤ := fun j ↦ intSign (a j)
  have hs : ∀ j, s j ^ 2 = 1 := fun j ↦ intSign_sq (a j)
  have hY2C : (Y : ℂ) ^ 2 = (((Y ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
  have hstar_fn : ∀ β : ℝ,
      star (signedLorentzian s Y β * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))) =
        signedLorentzian s Y (-β) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * ((-β : ℝ) : ℂ)) := fun β ↦ by
    rw [star_mul, mul_comm, signedLorentzian_eq_prod_cpow hs hY β,
      signedLorentzian_eq_prod_cpow hs hY (-β), star_prod]; congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      let w : ℂ := (Real.pi : ℂ) /
        ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ))
      have hz_re : ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ)).re =
          1 / Y ^ 2 := by
        rw [hY2C, Complex.sub_re, Complex.div_ofReal_re]; simp [Complex.mul_re, Complex.mul_im]
      have hz_ne : (1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ) ≠ 0 :=
        fun h0 ↦ by
          rw [h0, Complex.zero_re] at hz_re; exact (by positivity : (0 : ℝ) < 1 / Y ^ 2).ne hz_re
      have hw_re : 0 < w.re := by
        dsimp only [w]; rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, hz_re]
        have := Complex.normSq_pos.mpr hz_ne; positivity
      have hwc_re : 0 < ((starRingEnd ℂ) w).re := by simpa using hw_re
      have hwc_arg : ((starRingEnd ℂ) w).arg ≠ Real.pi := by
        linarith [(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hwc_re))).2,
          Real.pi_pos]
      have hconj_w : (starRingEnd ℂ) w = (Real.pi : ℂ) /
          ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s j : ℂ) * ((-β : ℝ) : ℂ)) := by
        simp only [w, map_div₀, map_sub, map_one, map_pow, map_mul, Complex.conj_ofReal,
          Complex.conj_I, map_intCast, map_ofNat]; push_cast; ring
      change (starRingEnd ℂ) (w ^ ((1 : ℂ) / 2)) = _
      calc (starRingEnd ℂ) (w ^ ((1 : ℂ) / 2))
          = (starRingEnd ℂ) (((starRingEnd ℂ) ((starRingEnd ℂ) w)) ^ ((1 : ℂ) / 2)) := by
              rw [Complex.conj_conj]
        _ = ((starRingEnd ℂ) w) ^ ((starRingEnd ℂ) ((1 : ℂ) / 2)) :=
              (Complex.cpow_conj ((starRingEnd ℂ) w) ((1 : ℂ) / 2) hwc_arg).symm
        _ = _ := by rw [show (starRingEnd ℂ) ((1 : ℂ) / 2) = 1 / 2 by simp [map_ofNat], hconj_w]
    · change (starRingEnd ℂ) (Complex.exp _) = _
      rw [← Complex.exp_conj]; congr 1
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  have hF_im : ∀ {δ : ℝ}, 0 < δ → (∫ β in (-δ)..δ,
      signedLorentzian s Y β * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))).im = 0 :=
    fun {δ} _ ↦ by
      let f : ℝ → ℂ := fun β ↦
        signedLorentzian s Y β * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))
      have hint : IntervalIntegrable f volume (-δ) δ :=
        (integrable_signedLorentzian_cexp hs hY m).intervalIntegrable
      have hconj : star (∫ β in (-δ)..δ, f β) = ∫ β in (-δ)..δ, f β := by
        change Complex.conjCLE.toContinuousLinearMap (∫ β in (-δ)..δ, f β) = _
        rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint]
        have hrew : ∫ β in (-δ)..δ, Complex.conjCLE.toContinuousLinearMap (f β) =
            ∫ β in (-δ)..δ, f (-β) := intervalIntegral.integral_congr fun β _ ↦ hstar_fn β
        rw [hrew, intervalIntegral.integral_comp_neg (a := -δ) (b := δ) (f := f)]; simp
      have him := congrArg Complex.im hconj
      rw [Complex.star_def, Complex.conj_im] at him; linarith
  have hs_im : (signedSingularIntegral s Y m).im = 0 := by
    by_contra hne
    have hpos : 0 < |(signedSingularIntegral s Y m).im| := abs_pos.mpr hne
    let δ : ℝ := 1 / |(signedSingularIntegral s Y m).im|; have hδ : 0 < δ := by positivity
    have habs : |(signedSingularIntegral s Y m).im| ≤ 1 / (2 * δ) := calc
      _ = |((∫ β in (-δ)..δ, signedLorentzian s Y β *
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))) -
            signedSingularIntegral s Y m).im| := by rw [Complex.sub_im, hF_im hδ, zero_sub, abs_neg]
      _ ≤ ‖(∫ β in (-δ)..δ, signedLorentzian s Y β *
              Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))) -
            signedSingularIntegral s Y m‖ := Complex.abs_im_le_norm _
      _ ≤ 1 / (4 * δ) + 1 / (4 * δ) := signedLorentzian_main_err_le hs hY hδ hδ m
      _ = 1 / (2 * δ) := by ring
    have hhalf : 1 / (2 * δ) = |(signedSingularIntegral s Y m).im| / 2 := by
      dsimp [δ]; field_simp [hpos.ne']
    linarith
  rw [singularIntegral, Complex.im_ofReal_mul, hs_im, mul_zero]

/-- Uniform upper bound for `singularIntegral` when `a_j ≠ 0` and `Y > 0`:
`‖singularIntegral a m Y‖ ≤ (π^2 / 2) * Y^2 / ∏ j, √|a_j|`. -/
theorem norm_singularIntegral_le {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0) {Y : ℝ} (hY : 0 < Y)
    (m : ℝ) :
    ‖singularIntegral a m Y‖ ≤
      (Real.pi ^ 2 / 2) * Y ^ 2 / ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ) := by
  have hP_pos : 0 < ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ) :=
    Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (ha j))
  let s : Fin 4 → ℤ := fun j ↦ intSign (a j)
  have hs : ∀ j, s j ^ 2 = 1 := fun j ↦ intSign_sq (a j)
  let s₀ : Fin 4 → ℤ := fun j ↦ if j.val < 2 then 1 else -1
  have hs₀ : ∀ j, s₀ j ^ 2 = 1 := fun j ↦ by fin_cases j <;> decide
  have hbal₀ : ∑ j : Fin 4, s₀ j = 0 := by decide
  have hss_le : ‖signedSingularIntegral s Y m‖ ≤ (Real.pi ^ 2 / 2) * Y ^ 2 := by
    by_contra hlt; push Not at hlt
    let gap : ℝ := ‖signedSingularIntegral s Y m‖ - (Real.pi ^ 2 / 2) * Y ^ 2
    have hgap : 0 < gap := by dsimp [gap]; linarith
    let δ : ℝ := 2 / gap; have hδ : 0 < δ := by positivity
    let f : ℝ → ℂ := fun β ↦
      signedLorentzian s Y β * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))
    have hF_norm : ‖∫ β in (-δ)..δ, f β‖ ≤ (Real.pi ^ 2 / 2) * Y ^ 2 + 1 / (2 * δ) := by
      have h1 : ‖∫ β in (-δ)..δ, f β‖ ≤ ∫ β in (-δ)..δ, ‖f β‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
      have hfn : ∀ β : ℝ, ‖f β‖ = Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) :=
        fun β ↦ by
          dsimp [f]
          rw [norm_mul, Complex.norm_exp, show (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)).re = 0
            by simp [Complex.mul_re, Complex.mul_im], Real.exp_zero, mul_one,
            signedLorentzian_eq_prod_cpow hs hY β, norm_prod_four_cpow_half_eq_lorentzian hs hY β]
      have hre_eq : ((∫ β in (-δ)..δ, ‖f β‖ : ℝ) : ℂ) =
          ∫ β in (-δ)..δ, signedLorentzian s₀ Y β *
            Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (β : ℂ)) := by
        rw [← intervalIntegral.integral_ofReal]; refine intervalIntegral.integral_congr fun β _ ↦ ?_
        rw [prod_four_cpow_half_eq_lorentzian_of_balanced hs₀ hbal₀ hY β, hfn β]; simp
      have hbal_err := signedLorentzian_main_err_le hs₀ hY hδ hδ 0
      rw [signedSingularIntegral_eq_of_balanced hs₀ hbal₀ hY 0] at hbal_err
      simp only [abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at hbal_err
      have hsub : |(∫ β in (-δ)..δ, ‖f β‖) - (Real.pi ^ 2 / 2 * Y ^ 2)| ≤ 1 / (2 * δ) := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hre_eq]
        exact hbal_err.trans (by ring_nf; rfl)
      linarith [(abs_le.mp hsub).2]
    have hme := signedLorentzian_main_err_le hs hY hδ hδ m
    have htri : ‖signedSingularIntegral s Y m‖ ≤
        ‖∫ β in (-δ)..δ, f β‖ + ‖(∫ β in (-δ)..δ, f β) - signedSingularIntegral s Y m‖ := by
      have h_eq : signedSingularIntegral s Y m =
          (∫ β in (-δ)..δ, f β) - ((∫ β in (-δ)..δ, f β) - signedSingularIntegral s Y m) := by
        ring
      conv_lhs => rw [h_eq]
      exact norm_sub_le _ _
    have hinv : 1 / δ = gap / 2 := by dsimp [δ]; field_simp [hgap.ne']
    have hgap_def : gap = ‖signedSingularIntegral s Y m‖ - (Real.pi ^ 2 / 2) * Y ^ 2 := rfl
    linarith [hF_norm, hme, htri, hinv, hgap_def,
      show 1 / (2 * δ) + (1 / (4 * δ) + 1 / (4 * δ)) = 1 / δ by ring]
  rw [singularIntegral, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hP_pos.le),
    div_eq_mul_inv, mul_comm ((Real.pi ^ 2 / 2) * Y ^ 2)]
  exact mul_le_mul_of_nonneg_left hss_le (inv_nonneg.mpr hP_pos.le)

/-- Exact evaluation of `singularIntegral a m Y` in balanced signature `(2, 2)`
(`∀ j, a j ≠ 0` and `∑ j, intSign (a j) = 0`). -/
theorem singularIntegral_eq_of_balanced {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0)
    (hbal : ∑ j : Fin 4, intSign (a j) = 0) {Y : ℝ} (hY : 0 < Y) (m : ℝ) :
    singularIntegral a m Y =
      ((Real.pi ^ 2 / 2 * Y ^ 2 * Real.exp (-|m| / Y ^ 2) /
        ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ) : ℝ) : ℂ) := by
  let _ := ha
  rw [singularIntegral,
    signedSingularIntegral_eq_of_balanced (fun j ↦ intSign_sq (a j)) hbal hY m,
    ← Complex.ofReal_mul]
  congr 1; ring

/-! ### 5. Main Kloosterman Circle Method Asymptotic Theorems -/

private lemma sum_Icc_err_divisor_le {α A Y ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h1α : 1 - α ≤ 3 / 4 + ε) (hA : 0 ≤ A) (hY : 1 ≤ Y) {M : ℕ} (hM1 : 1 ≤ M) :
    (∑ q ∈ Finset.Icc 1 (Nat.floor Y),
        A * Y * ((Nat.gcd q M : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-α)) ≤
      A * (1 / (1 - α)) * (∑ d ∈ M.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) *
        Y ^ ((7 : ℝ) / 4 + ε) := by
  have hY_pos : 0 < Y := by linarith
  have hQY : (Nat.floor Y : ℝ) ≤ Y := Nat.floor_le hY_pos.le
  have hY_pow : Y * Y ^ (1 - α) ≤ Y ^ ((7 : ℝ) / 4 + ε) := by
    rw [show Y * Y ^ (1 - α) = Y ^ (1 : ℝ) * Y ^ (1 - α) by rw [Real.rpow_one],
      ← Real.rpow_add hY_pos]
    exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  calc _ = A * Y * ∑ q ∈ Finset.Icc 1 (Nat.floor Y),
            ((Nat.gcd q M : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ (-α) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ A * Y * ((1 / (1 - α)) * (Nat.floor Y : ℝ) ^ (1 - α) *
            ∑ d ∈ M.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_gcd_rpow_le hα0 hα1 hM1) (by positivity)
    _ ≤ A * Y * ((1 / (1 - α)) * Y ^ (1 - α) * ∑ d ∈ M.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) := by
          have h1α_nn : 0 ≤ 1 - α := by linarith
          have hD_nn : 0 ≤ ∑ d ∈ M.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4) :=
            Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hQY h1α_nn)
              (by positivity)) hD_nn) (mul_nonneg hA hY_pos.le)
    _ = A * (1 / (1 - α)) * (∑ d ∈ M.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) * (Y * Y ^ (1 - α)) := by
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hY_pow (mul_nonneg (mul_nonneg hA
          (div_nonneg zero_le_one (by linarith)))
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- **Kloosterman circle method asymptotic with divisor-sum error**: for every `ε > 0`, there is
`C > 0` such that for all nonzero `a : Fin 4 → ℤ`, all `Y ≥ 1`, and all `m ≠ 0`,
`|N_w(a; m; Y) - Re(I(a; m; Y) * S(a; m))|` is bounded by
`C * (∏ j, |a_j|^(3/2)) * (∑_{d | |m|} d^(-3/4)) * Y^(7/4 + ε)`. -/
theorem exists_weightedQuatCount_approx_divisorSum {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : Fin 4 → ℤ), (∀ j, a j ≠ 0) →
      ∀ (Y : ℝ), 1 ≤ Y → ∀ (m : ℤ), m ≠ 0 →
        |weightedQuatCount a m Y - (singularIntegral a m Y * singularSeries a m).re| ≤
          C * (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2)) *
            (∑ d ∈ m.natAbs.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) *
            Y ^ ((7 : ℝ) / 4 + ε) := by
  let ε₀ : ℝ := min ε (1 / 8); let ε₁ : ℝ := ε₀ / 2
  have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ 1 / 8 := min_le_right _ _
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; linarith
  have hε₁_le : ε₁ ≤ 1 / 16 := by dsimp [ε₁]; linarith
  have hpos1 : (0 : ℝ) < (5 : ℝ) / 4 - ε₁ - 1 := by linarith
  have hpos2 : (0 : ℝ) < 1 - (1 / 4 - ε₁) := by linarith
  have hpos3 : (0 : ℝ) < 1 - (1 / 4 - 2 * ε₁) := by linarith
  obtain ⟨CK, hCK, hK⟩ := exists_norm_diagQuadKloostermanSum_le_abs hε₁
  obtain ⟨CK_inv, hCK_inv, hK_inv⟩ := exists_norm_diagQuadKloostermanInvSum_le_abs hε₁
  let C_tail : ℝ := (Real.pi ^ 2 / 2) * CK * (1 + 1 / ((5 : ℝ) / 4 - ε₁ - 1)) * 2
  let C_core : ℝ := (CK + CK_inv * (4 * 22 ^ 4)) * (1 / (1 - (1 / 4 - ε₁)))
  let C_sliv : ℝ := CK_inv * (2 + 1 / ε₁) * (1 + 2 * 22 ^ 4) * (1 / (1 - (1 / 4 - 2 * ε₁)))
  refine ⟨C_tail + C_core + 2 * C_sliv, by
    dsimp [C_tail, C_core, C_sliv]; have := Real.pi_pos; positivity,
    fun a ha Y hY m hm ↦ ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hY_pow_mono : Y ^ ((7 : ℝ) / 4 + ε₀) ≤ Y ^ ((7 : ℝ) / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have ha_prod_eq : (∏ j : Fin 4, ((a j).natAbs : ℝ)) *
        (∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)) =
      ∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have haj : (0 : ℝ) < ((a j).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (ha j)
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add haj,
      Real.rpow_one]
  have ha32_ge1 : 1 ≤ ∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← ha_prod_eq]
    simpa using mul_le_mul (one_le_prod4 fun j ↦ Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (ha j)))
      (one_le_prod4 fun j ↦ Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (ha j))))
      zero_le_one (by positivity)
  let Q : ℕ := Nat.floor Y
  have hQ1 : 1 ≤ Q := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ Y by push_cast; linarith)
  have hQ_ge : Y / 2 ≤ (Q : ℝ) := by
    have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    have hlt : Y < (Q : ℝ) + 1 := Nat.lt_floor_add_one Y
    by_cases hY2 : Y < 2 <;> linarith
  have hM1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  have hre_diff : |weightedQuatCount a m Y - (singularIntegral a m Y * singularSeries a m).re| ≤
      ‖(weightedQuatCount a m Y : ℂ) - singularIntegral a m Y * singularSeries a m‖ := by
    rw [← Complex.ofReal_re (weightedQuatCount a m Y), ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  refine hre_diff.trans ?_
  rw [← integral_diagQuadTheta_prod_eq_weightedQuatCount a ha m hY_pos]
  change ‖(∫ α in (0 : ℝ)..1, diagIntegrand a m Y α) -
      singularIntegral a m Y * singularSeries a m‖ ≤ _
  rw [intervalIntegral_eq_sum_fareyArcs (diagIntegrand_continuous ha hY_pos m)
    (diagIntegrand_periodic ha hY_pos m) hQ1]
  let Aq : ℕ → ℝ := fun q ↦ 1 / ((q : ℝ) * ((q : ℝ) + (Q : ℝ)))
  let coreSum : ℕ → ℂ := fun q ↦ ∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q),
    ∫ β in (-Aq q)..(Aq q), diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β)
  have hsplit_arc : ∀ q ∈ Finset.Icc 1 Q,
      (∑ c ∈ (Finset.range q).filter (fun c ↦ Nat.Coprime c q),
        ∫ β in (-fareyLeftArc Q q c)..(fareyRightArc Q q c),
          diagIntegrand a m Y ((c : ℝ) / (q : ℝ) + β)) =
      coreSum q + sliverSum a m Y Q q false + sliverSum a m Y Q q true := by
    intro q hq; rcases Finset.mem_Icc.mp hq with ⟨hq1, hqQ⟩
    exact integral_diagIntegrand_fareyArc_eq ha hY_pos m hq1 hqQ
  rw [Finset.sum_congr rfl hsplit_arc, Finset.sum_add_distrib, Finset.sum_add_distrib]
  let truncMain : ℂ := singularIntegral a m Y *
    ∑ q ∈ Finset.Icc 1 Q, diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4
  have htrunc_eq : truncMain = ∑ q ∈ Finset.Icc 1 Q,
      singularIntegral a m Y * (diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4) := by
    dsimp [truncMain]; rw [Finset.mul_sum]
  let S_core : ℂ := ∑ q ∈ Finset.Icc 1 Q,
    (coreSum q - singularIntegral a m Y * (diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4))
  let S_right : ℂ := ∑ q ∈ Finset.Icc 1 Q, sliverSum a m Y Q q false
  let S_left : ℂ := ∑ q ∈ Finset.Icc 1 Q, sliverSum a m Y Q q true
  rw [show (∑ q ∈ Finset.Icc 1 Q, coreSum q) + S_right + S_left -
        singularIntegral a m Y * singularSeries a m =
      (truncMain - singularIntegral a m Y * singularSeries a m) + S_core + S_right + S_left by
    have : S_core = (∑ q ∈ Finset.Icc 1 Q, coreSum q) - truncMain := by
      dsimp [S_core]; rw [Finset.sum_sub_distrib, ← htrunc_eq]
    rw [this]; ring]
  let P_half : ℝ := ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)
  have hP_pos : 0 < P_half := Finset.prod_pos fun j _ ↦
    Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (ha j))
  have hE_tail : ‖truncMain - singularIntegral a m Y * singularSeries a m‖ ≤
      C_tail * (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2)) *
        (∑ d ∈ m.natAbs.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) * Y ^ ((7 : ℝ) / 4 + ε₀) := by
    rw [show truncMain - singularIntegral a m Y * singularSeries a m = -(singularIntegral a m Y *
          (singularSeries a m -
            ∑ q ∈ Finset.Icc 1 Q, diagQuadKloostermanSum q a 0 m 0 / (q : ℂ) ^ 4))
      by dsimp [truncMain]; ring, norm_neg, norm_mul]
    have h2p : (2 : ℝ) ^ ((1 : ℝ) / 4 - ε₁) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (Real.rpow_one 2).le
    have hQ_pow : (Q : ℝ) ^ (-((1 : ℝ) / 4 - ε₁)) ≤ 2 * Y ^ (-((1 : ℝ) / 4 - ε₁)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hY_pos.le]
      calc _ ≤ ((Y / 2) ^ ((1 : ℝ) / 4 - ε₁))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) hQ_ge (by linarith))
        _ = (2 : ℝ) ^ ((1 : ℝ) / 4 - ε₁) * (Y ^ ((1 : ℝ) / 4 - ε₁))⁻¹ := by
            rw [Real.div_rpow hY_pos.le (by norm_num), inv_div, div_eq_mul_inv, mul_comm]
        _ ≤ 2 * (Y ^ ((1 : ℝ) / 4 - ε₁))⁻¹ := by gcongr
    have hY_pow : Y ^ 2 * Y ^ (-((1 : ℝ) / 4 - ε₁)) ≤ Y ^ ((7 : ℝ) / 4 + ε₀) := by
      rw [← Real.rpow_natCast Y 2, ← Real.rpow_add hY_pos]
      exact Real.rpow_le_rpow_of_exponent_le hY (by dsimp [ε₁]; linarith)
    have hD_nn : 0 ≤ ∑ d ∈ m.natAbs.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hpi := Real.pi_pos
    calc _ ≤ ((Real.pi ^ 2 / 2) * Y ^ 2 / P_half) *
          (CK * (1 + 1 / ((5 : ℝ) / 4 - ε₁ - 1)) * P_half * (Q : ℝ) ^ (-((1 : ℝ) / 4 - ε₁)) *
            ∑ d ∈ m.natAbs.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul (norm_singularIntegral_le ha hY_pos (m : ℝ))
              (norm_singularSeries_sub_sum_le hε₁ (by linarith) hCK hK ha hm hQ1)
              (norm_nonneg _) (by positivity)
      _ = (Real.pi ^ 2 / 2) * CK * (1 + 1 / ((5 : ℝ) / 4 - ε₁ - 1)) *
            (∑ d ∈ m.natAbs.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) *
            (Y ^ 2 * (Q : ℝ) ^ (-((1 : ℝ) / 4 - ε₁))) := by field_simp [hP_pos.ne']
      _ ≤ (Real.pi ^ 2 / 2) * CK * (1 + 1 / ((5 : ℝ) / 4 - ε₁ - 1)) *
            (∑ d ∈ m.natAbs.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) *
            (Y ^ 2 * (2 * Y ^ (-((1 : ℝ) / 4 - ε₁)))) := by gcongr
      _ = C_tail * 1 * (∑ d ∈ m.natAbs.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) *
            (Y ^ 2 * Y ^ (-((1 : ℝ) / 4 - ε₁))) := by dsimp [C_tail]; ring
      _ ≤ _ := by gcongr
  have hE_core : ‖S_core‖ ≤
      C_core * (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2)) *
        (∑ d ∈ m.natAbs.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) * Y ^ ((7 : ℝ) / 4 + ε₀) := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq ↦ by
      rcases Finset.mem_Icc.mp hq with ⟨hq1, hqQ⟩
      have hcore := norm_core_sub_main_le hCK hCK_inv hK hK_inv ha hY hq1 hqQ hm
      rw [← singularIntegral_def] at hcore
      exact hcore.trans_eq (by ring))).trans
      ((sum_Icc_err_divisor_le (α := 1 / 4 - ε₁) (A := (CK + CK_inv * (4 * 22 ^ 4)) *
        (∏ j : Fin 4, ((a j).natAbs : ℝ)) * P_half) (ε := ε₀)
        (by linarith) (by linarith) (by dsimp [ε₁]; linarith) (by positivity) hY hM1).trans_eq ?_)
    dsimp [C_core, P_half]; rw [← ha_prod_eq]; ring
  have hE_sliver : ∀ leftSide : Bool,
      ‖∑ q ∈ Finset.Icc 1 Q, sliverSum a m Y Q q leftSide‖ ≤
        C_sliv * (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2)) *
          (∑ d ∈ m.natAbs.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) * Y ^ ((7 : ℝ) / 4 + ε₀) :=
    fun leftSide ↦ by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq ↦ by
        rcases Finset.mem_Icc.mp hq with ⟨hq1, hqQ⟩
        exact (norm_sliverSum_le hε₁ hCK_inv hK_inv ha hY hq1 hqQ m leftSide).trans_eq
          (by ring))).trans ((sum_Icc_err_divisor_le (α := 1 / 4 - 2 * ε₁)
        (A := CK_inv * (2 + 1 / ε₁) * (1 + 2 * 22 ^ 4) *
          (∏ j : Fin 4, ((a j).natAbs : ℝ)) * P_half) (ε := ε₀)
        (by dsimp [ε₁]; linarith) (by dsimp [ε₁]; linarith) (by dsimp [ε₁]; linarith)
        (by positivity) hY hM1).trans_eq ?_)
      dsimp [C_sliv, P_half]; rw [← ha_prod_eq]; ring
  have hE_right := hE_sliver false; have hE_left := hE_sliver true
  let E₀ : ℂ := truncMain - singularIntegral a m Y * singularSeries a m
  have htri : ‖E₀ + S_core + S_right + S_left‖ ≤
      (C_tail + C_core + 2 * C_sliv) * (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2)) *
        (∑ d ∈ m.natAbs.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) * Y ^ ((7 : ℝ) / 4 + ε₀) := by
    dsimp [E₀, S_right, S_left] at hE_tail hE_right hE_left ⊢
    linarith [norm_add_le (E₀ + S_core + S_right) S_left,
      norm_add_le (E₀ + S_core) S_right, norm_add_le E₀ S_core]
  exact htri.trans (by gcongr)

/-- **Kloosterman circle method asymptotic for general diagonal quaternary quadratic forms**:
for every `ε > 0` and `θ > 0`, there exists `C > 0` such that for all nonzero `a : Fin 4 → ℤ`,
all `Y ≥ 1`, and all nonzero integers `m ≠ 0`,
`|N_w(a; m; Y) - Re(I(a; m; Y) * S(a; m))| ≤ C * (∏ j, |a_j|^(3/2)) * |m|^θ * Y^(7/4 + ε)`. -/
theorem exists_weightedQuatCount_approx {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : Fin 4 → ℤ), (∀ j, a j ≠ 0) →
      ∀ (Y : ℝ), 1 ≤ Y → ∀ (m : ℤ), m ≠ 0 →
        |weightedQuatCount a m Y - (singularIntegral a m Y * singularSeries a m).re| ≤
          C * (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2)) *
            ((m.natAbs : ℝ) ^ θ) * Y ^ ((7 : ℝ) / 4 + ε) := by
  obtain ⟨C₁, hC₁, happrox⟩ := exists_weightedQuatCount_approx_divisorSum hε
  obtain ⟨C₂, hC₂, hdiv⟩ := sum_divisors_rpow_neg_three_fourths_le_rpow hθ
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun a ha Y hY m hm ↦ ?_⟩
  have h1 := happrox a ha Y hY m hm
  have h2 := hdiv m.natAbs (Int.natAbs_pos.mpr hm)
  calc |weightedQuatCount a m Y - (singularIntegral a m Y * singularSeries a m).re|
      ≤ C₁ * (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2)) *
          (∑ d ∈ m.natAbs.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4)) * Y ^ ((7 : ℝ) / 4 + ε) := h1
    _ ≤ C₁ * (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2)) *
          (C₂ * (m.natAbs : ℝ) ^ θ) * Y ^ ((7 : ℝ) / 4 + ε) := by gcongr
    _ = _ := by ring

/-- **Balanced `(2, 2)` specialization of the Kloosterman circle method asymptotic**:
when `∑ j, intSign (a j) = 0`, for every `ε > 0` and `θ > 0`, there exists `C > 0` such that
for all nonzero `a : Fin 4 → ℤ`, all `Y ≥ 1`, and all `m ≠ 0`,
`|N_w(a; m; Y) - (π^2 / 2) * Y^2 * exp(-|m| / Y^2) * Re(S(a; m)) / ∏_j √|a_j||`
is bounded by `C * (∏ j, |a_j|^(3/2)) * |m|^θ * Y^(7/4 + ε)`. -/
theorem exists_weightedQuatCount_approx_balanced {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : Fin 4 → ℤ), (∀ j, a j ≠ 0) → (∑ j : Fin 4, intSign (a j) = 0) →
      ∀ (Y : ℝ), 1 ≤ Y → ∀ (m : ℤ), m ≠ 0 →
        |weightedQuatCount a m Y -
          (Real.pi ^ 2 / 2) * Y ^ 2 * Real.exp (-((m.natAbs : ℝ)) / Y ^ 2) *
            ((singularSeries a m).re / ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ))| ≤
          C * (∏ j : Fin 4, ((a j).natAbs : ℝ) ^ ((3 : ℝ) / 2)) *
            ((m.natAbs : ℝ) ^ θ) * Y ^ ((7 : ℝ) / 4 + ε) := by
  obtain ⟨C, hC, happrox⟩ := exists_weightedQuatCount_approx hε hθ
  refine ⟨C, hC, fun a ha hbal Y hY m hm ↦ ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hI := singularIntegral_eq_of_balanced ha hbal hY_pos (m : ℝ)
  have hm_abs : |(m : ℝ)| = (m.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hre : (singularIntegral a m Y * singularSeries a m).re =
      (Real.pi ^ 2 / 2) * Y ^ 2 * Real.exp (-((m.natAbs : ℝ)) / Y ^ 2) *
        ((singularSeries a m).re / ∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ)) := by
    rw [hI, hm_abs, Complex.re_ofReal_mul]; ring
  rw [← hre]
  exact happrox a ha Y hY m hm

-- Concrete non-vacuity check of `im_singularIntegral_eq_zero` and `norm_singularIntegral_le`
-- on the balanced diagonal form `x₀^2 + x₁^2 - x₂^2 - x₃^2`.
example :
    (singularIntegral (fun j : Fin 4 ↦ if j.val < 2 then 1 else -1) 1 1).im = 0 ∧
    ‖singularIntegral (fun j : Fin 4 ↦ if j.val < 2 then 1 else -1) 1 1‖ ≤
      (Real.pi ^ 2 / 2) * 1 ^ 2 /
        ∏ j : Fin 4, Real.sqrt (((if j.val < 2 then (1 : ℤ) else -1).natAbs : ℝ)) :=
  have ha : ∀ j : Fin 4, (if j.val < 2 then (1 : ℤ) else -1) ≠ 0 := fun j ↦ by
    fin_cases j <;> decide
  ⟨im_singularIntegral_eq_zero ha one_pos 1, norm_singularIntegral_le ha one_pos 1⟩

end PaperLib.NumberTheory.Analytic.CircleMethod
