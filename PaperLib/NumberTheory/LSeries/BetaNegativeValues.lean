/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Special Values and Conductor Properties of the Modulo-4 Dirichlet Beta L-Function

This module establishes the conductor, Gauss sum, root number, Hurwitz zeta decomposition, and
exact special values at $s = 1$, $s = 0$, and nonpositive integers $s = -n$ for the Dirichlet
$L$-function $L(s, \chi_4)$ associated with
`ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4`.

## Main declarations

* `DirichletCharacter.isPrimitive_chi4`, `DirichletCharacter.gaussSum_chi4`,
  `DirichletCharacter.rootNumber_chi4`: primitivity of conductor $4$, Gauss sum $2i$, and global
  root number $1$ for $\chi_4$.
* `DirichletCharacter.LFunction_chi4_eq_four_cpow_sub`, `DirichletCharacter.LFunction_chi4_one`,
  `DirichletCharacter.LFunction_chi4_zero`: global Hurwitz-zeta representation
  $4^{-s}(\zeta(s, 1/4) - \zeta(s, 3/4))$ and special values $L(1, \chi_4) = \pi / 4$ and
  $L(0, \chi_4) = 1 / 2$.
* `DirichletCharacter.LFunction_chi4_neg_nat_hurwitz`,
  `DirichletCharacter.LFunction_chi4_neg_nat_eq_eulerNumber`,
  `DirichletCharacter.LFunction_chi4_neg_nat`: negative-integer evaluations
  $L(-n, \chi_4) = \frac{4^n}{n + 1}(B_{n+1}(3/4) - B_{n+1}(1/4)) = E_n / 2$.

## References

* Joshua W. E. Farrell, *Wallis-type products with polynomial exponents and the Dirichlet beta
  function at negative integers*, arXiv:2608.29741 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Nat

namespace DirichletCharacter

private lemma chi4_apply (a : ZMod 4) :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) a = (ZMod.χ₄ a : ℂ) := rfl

private lemma chi4_zero :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) 0 = 0 := by
  rw [chi4_apply, show ZMod.χ₄ 0 = 0 by decide]; simp

private lemma chi4_one :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) 1 = 1 := by
  rw [chi4_apply, show ZMod.χ₄ 1 = 1 by decide]; simp

private lemma chi4_two :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) 2 = 0 := by
  rw [chi4_apply, show ZMod.χ₄ 2 = 0 by decide]; simp

private lemma chi4_three :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) 3 = -1 := by
  rw [chi4_apply, show ZMod.χ₄ 3 = -1 by decide]; simp

private lemma chi4_natCast_two_mul (m : ℕ) :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (2 * m : ℕ) = 0 := by
  rw [chi4_apply, ZMod.χ₄_nat_eq_if_mod_four]
  simp

private lemma chi4_natCast_two_mul_add_one (m : ℕ) :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (2 * m + 1 : ℕ) =
      (-1 : ℂ) ^ m := by
  rw [chi4_apply, ZMod.χ₄_eq_neg_one_pow (by omega)]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv]
  push_cast
  rfl

private lemma chi4_odd :
    DirichletCharacter.Odd (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) := by
  rw [DirichletCharacter.Odd, show (-1 : ZMod 4) = 3 by decide, chi4_three]

private lemma chi4_ne_one :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) ≠ 1 := by
  intro h
  have h1 := congrArg (fun χ : DirichletCharacter ℂ 4 ↦ χ (-1)) h
  rw [chi4_odd, MulChar.one_apply isUnit_one.neg] at h1
  norm_num at h1

private lemma isQuadratic_chi4 :
    MulChar.IsQuadratic
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) :=
  ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)

private lemma chi4_inv :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4)⁻¹ =
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) :=
  isQuadratic_chi4.inv

private lemma sum_zmod_four (f : ZMod 4 → ℂ) :
    (∑ a : ZMod 4, f a) = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The nontrivial complex character modulo `4` is primitive of conductor `4`. -/
theorem isPrimitive_chi4 :
    DirichletCharacter.IsPrimitive
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  change χ.IsPrimitive
  rw [isPrimitive_def]
  have hdvd : χ.conductor ∣ 4 := χ.conductor_dvd_level
  have hne0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hle : χ.conductor ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hdvd4 : ∀ d ∈ Finset.Icc 1 4, d ∣ 4 → d = 1 ∨ d = 2 ∨ d = 4 := by decide
  have hmem : χ.conductor ∈ Finset.Icc 1 4 :=
    Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne0, hle⟩
  rcases hdvd4 _ hmem hdvd with h1 | h2 | h4
  · exact False.elim (chi4_ne_one (eq_one_iff_conductor_eq_one.mpr h1))
  · exfalso
    have hft : χ.FactorsThrough 2 := h2 ▸ χ.factorsThrough_conductor
    obtain ⟨hm, χ₀, hχ₀⟩ := hft
    have h3 : χ ((3 : ℤ) : ZMod 4) = changeLevel hm χ₀ ((3 : ℤ) : ZMod 4) := by rw [hχ₀]
    rw [changeLevel_eq_cast_of_dvd' χ₀ hm (by decide : IsCoprime (3 : ℤ) 4)] at h3
    have h34 : ((3 : ℤ) : ZMod 4) = 3 := by decide
    have h32 : ((3 : ℤ) : ZMod 2) = 1 := by decide
    change (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4)
        ((3 : ℤ) : ZMod 4) = _ at h3
    rw [h34, chi4_three, h32, map_one] at h3
    norm_num at h3
  · exact h4

/-- The Gauss sum of `ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)` with respect to `ZMod.stdAddChar`
is $2i$. -/
theorem gaussSum_chi4 :
    gaussSum (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar = 2 * Complex.I := by
  rw [gaussSum, sum_zmod_four]
  have he1 : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
    rw [show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) by decide, ZMod.stdAddChar_coe]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / (4 : ℕ) =
        (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have he3 : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
    rw [show (3 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by decide, ZMod.stdAddChar_coe]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) / (4 : ℕ) =
        -((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [show (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) 0 = 0 from chi4_zero,
    show (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) 1 = 1 from chi4_one,
    show (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) 2 = 0 from chi4_two,
    show (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) 3 = -1 from chi4_three, he1, he3]
  ring

/-- The global root number of `ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)` is `1`. -/
theorem rootNumber_chi4 :
    rootNumber (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) = 1 := by
  classical
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  change rootNumber χ = 1
  rw [rootNumber, gaussSum_chi4,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (DirichletCharacter.Odd.not_even χ chi4_odd)), pow_one]
  have h4 : ((4 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    rw [show ((4 : ℕ) : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num), ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [h4]
  field_simp [Complex.I_ne_zero]

/-- Global Hurwitz-zeta representation of the Dirichlet beta $L$-function:
$L(s, \chi_4) = 4^{-s}\bigl(\zeta(s, 1 / 4) - \zeta(s, 3 / 4)\bigr)$ for every
$s \in \mathbb{C}$. -/
theorem LFunction_chi4_eq_four_cpow_sub (s : ℂ) :
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s =
      (4 : ℂ) ^ (-s) *
        (HurwitzZeta.hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s -
          HurwitzZeta.hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s) := by
  rw [DirichletCharacter.LFunction, ZMod.LFunction, sum_zmod_four]
  have hc1 : ZMod.toAddCircle (1 : ZMod 4) = ((1 / 4 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, show (1 : ZMod 4).val = 1 by decide]
    norm_num
  have hc3 : ZMod.toAddCircle (3 : ZMod 4) = ((3 / 4 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, show (3 : ZMod 4).val = 3 by decide]
    norm_num
  rw [show (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) 0 = 0 from chi4_zero,
    show (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) 1 = 1 from chi4_one,
    show (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) 2 = 0 from chi4_two,
    show (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) 3 = -1 from chi4_three, hc1, hc3]
  ring

private lemma hasSum_LFunction_chi4_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / ((2 * m + 1 : ℝ) : ℂ) ^ s)
      (DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s) := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  rw [LFunction_eq_LSeries χ hs]
  have hL : HasSum (LSeries.term (fun n : ℕ ↦ χ n) s) (LSeries (fun n : ℕ ↦ χ n) s) :=
    (ZMod.LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum
  have hsub : HasSum (fun n : {n : ℕ // n % 2 = 1} ↦ LSeries.term (fun k : ℕ ↦ χ k) s n.val)
      (LSeries (fun k : ℕ ↦ χ k) s) := by
    refine (hasSum_subtype_iff_of_support_subset (s := {n : ℕ | n % 2 = 1}) ?_).mpr hL
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    by_contra hnot
    simp only [Set.mem_ofPred_eq] at hnot
    have hev : n % 2 = 0 := by omega
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hev
    rw [LSeries.term, show χ (2 * m : ℕ) = 0 from chi4_natCast_two_mul m] at hn
    simp only [zero_div, ite_self, not_true_eq_false] at hn
  let e : ℕ ≃ {n : ℕ // n % 2 = 1} :=
    { toFun := fun m ↦ ⟨2 * m + 1, by omega⟩
      invFun := fun n ↦ n.val / 2
      left_inv := fun m ↦ by dsimp only; omega
      right_inv := fun n ↦ Subtype.ext (by have := n.property; dsimp only; omega) }
  refine (e.hasSum_iff.mpr hsub).congr_fun fun m ↦ ?_
  change (-1 : ℂ) ^ m / ((2 * m + 1 : ℝ) : ℂ) ^ s = LSeries.term (fun k : ℕ ↦ χ k) s (2 * m + 1)
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero (2 * m)),
    show χ (2 * m + 1 : ℕ) = (-1 : ℂ) ^ m from chi4_natCast_two_mul_add_one m]
  push_cast
  rfl

private lemma summable_inv_two_mul_add_one_rpow {x : ℝ} (hx : 1 < x) :
    Summable (fun m : ℕ ↦ 1 / (2 * (m : ℝ) + 1) ^ x) := by
  have hs : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ x) := by
    simpa only [Nat.cast_add, Nat.cast_one, one_div] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hx)
  refine hs.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
  gcongr; linarith

private lemma tendsto_LFunction_chi4_nhdsGT_one :
    Tendsto (fun x : ℝ ↦ ∑' m : ℕ, (-1 : ℝ) ^ m * (1 / (2 * (m : ℝ) + 1) ^ x))
      (𝓝[>] (1 : ℝ)) (𝓝 (Real.pi / 4)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp Real.tendsto_sum_pi_div_four (ε / 3) (by positivity)
  set N : ℕ := max N₀ N₁
  have htail_le : 1 / (2 * (N : ℝ) + 1) < ε / 3 := by
    have hN0 : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr (le_max_left _ _)
    exact (by gcongr; linarith : 1 / (2 * (N : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1)).trans_lt hN₀
  have hsum_pi :
      |∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) - Real.pi / 4| < ε / 3 := by
    simpa [Real.dist_eq] using hN₁ N (le_max_right _ _)
  let P : ℝ → ℝ := fun x ↦ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * (1 / (2 * (m : ℝ) + 1) ^ x)
  have hP_cont : ContinuousAt P 1 :=
    (continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_const.div
      (continuous_const.rpow continuous_id fun _ ↦ Or.inl (by positivity))
      fun _ ↦ by positivity)).continuousAt
  have hP_one : P 1 = ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [Real.rpow_one, mul_one_div]
  have hP_ev : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), |P x - P 1| < ε / 3 := by
    filter_upwards [(Metric.tendsto_nhds.mp hP_cont.tendsto) (ε / 3)
      (by positivity) |>.filter_mono nhdsWithin_le_nhds] with x hx
    simpa [Real.dist_eq] using hx
  filter_upwards [self_mem_nhdsWithin, hP_ev] with x hx hPx
  change (1 : ℝ) < x at hx
  have hanti : Antitone (fun m : ℕ ↦ 1 / (2 * (m : ℝ) + 1) ^ x) := fun _ _ hab ↦
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have herr := alternating_series_error_bound (fun m : ℕ ↦ 1 / (2 * (m : ℝ) + 1) ^ x)
    hanti (summable_inv_two_mul_add_one_rpow hx) N
  have hterm : 1 / (2 * (N : ℝ) + 1) ^ x ≤ 1 / (2 * (N : ℝ) + 1) := by
    have hrpow : (2 * (N : ℝ) + 1) ^ (1 : ℝ) ≤ (2 * (N : ℝ) + 1) ^ x :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hx.le
    rw [Real.rpow_one] at hrpow
    exact one_div_le_one_div_of_le (by positivity) hrpow
  rw [Real.dist_eq]
  have h1 : |∑' m : ℕ, (-1 : ℝ) ^ m * (1 / (2 * (m : ℝ) + 1) ^ x) - Real.pi / 4| ≤
      |∑' m : ℕ, (-1 : ℝ) ^ m * (1 / (2 * (m : ℝ) + 1) ^ x) - P x| + |P x - Real.pi / 4| :=
    abs_sub_le _ _ _
  have h2 : |P x - Real.pi / 4| ≤ |P x - P 1| + |P 1 - Real.pi / 4| := abs_sub_le _ _ _
  have h3 : |∑' m : ℕ, (-1 : ℝ) ^ m * (1 / (2 * (m : ℝ) + 1) ^ x) - P x| < ε / 3 :=
    (herr.trans hterm).trans_lt htail_le
  have h4 : |P 1 - Real.pi / 4| < ε / 3 := by rwa [hP_one]
  linarith

/-- Exact value at $s = 1$: $L(1, \chi_4) = \pi / 4$. -/
theorem LFunction_chi4_one :
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) 1 =
      (Real.pi : ℂ) / 4 := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hcont : Tendsto (fun x : ℝ ↦ DirichletCharacter.LFunction χ (x : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1)) :=
    ((differentiable_LFunction chi4_ne_one).continuous.tendsto 1).comp
      ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
  have hlim : Tendsto (fun x : ℝ ↦ DirichletCharacter.LFunction χ (x : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 ((Real.pi : ℂ) / 4)) := by
    have hC : Tendsto
        (fun x : ℝ ↦ ((∑' m : ℕ, (-1 : ℝ) ^ m * (1 / (2 * (m : ℝ) + 1) ^ x) : ℝ) : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (((Real.pi / 4 : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.tendsto _).comp tendsto_LFunction_chi4_nhdsGT_one
    rw [show ((Real.pi / 4 : ℝ) : ℂ) = (Real.pi : ℂ) / 4 by push_cast; rfl] at hC
    refine hC.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change (1 : ℝ) < x at hx
    have htsum : DirichletCharacter.LFunction χ (x : ℂ) =
        ∑' m : ℕ, (-1 : ℂ) ^ m / ((2 * m + 1 : ℝ) : ℂ) ^ (x : ℂ) :=
      (hasSum_LFunction_chi4_of_one_lt_re (by simpa using hx)).tsum_eq.symm
    rw [htsum, Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_
    have hm : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_one, ← Complex.ofReal_cpow hm.le, mul_one_div]
  exact tendsto_nhds_unique hcont hlim

/-- Exact value at $s = 0$: $L(0, \chi_4) = 1 / 2$. -/
theorem LFunction_chi4_zero :
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) 0 = 1 / 2 := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  change DirichletCharacter.LFunction χ 0 = 1 / 2
  have hfe := DirichletCharacter.IsPrimitive.completedLFunction_one_sub isPrimitive_chi4 1
  change completedLFunction χ (1 - 1) =
      ((4 : ℕ) : ℂ) ^ (1 - 1 / 2 : ℂ) * rootNumber χ * completedLFunction χ⁻¹ 1 at hfe
  rw [sub_self] at hfe
  have hinv : χ⁻¹ = χ := chi4_inv
  have hrn : rootNumber χ = 1 := rootNumber_chi4
  rw [hinv, hrn, mul_one] at hfe
  have h4 : ((4 : ℕ) : ℂ) ^ ((1 : ℂ) - 1 / 2) = 2 := by
    rw [show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show ((4 : ℕ) : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num), ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h0 : DirichletCharacter.LFunction χ 0 = completedLFunction χ 0 := by
    rw [LFunction_eq_completed_div_gammaFactor χ 0 (.inr (by decide)),
      DirichletCharacter.Odd.gammaFactor_def chi4_odd, zero_add, Complex.Gammaℝ_one, div_one]
  have h1 : completedLFunction χ 1 = DirichletCharacter.LFunction χ 1 * Complex.Gammaℝ 2 := by
    rw [LFunction_eq_completed_div_gammaFactor χ 1 (.inr (by decide)),
      DirichletCharacter.Odd.gammaFactor_def chi4_odd, show (1 : ℂ) + 1 = 2 by norm_num]
    rw [div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))]
  have hGam2 : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
    rw [Complex.Gammaℝ_def, show -(2 : ℂ) / 2 = -1 by ring, show (2 : ℂ) / 2 = 1 by ring,
      Complex.Gamma_one, mul_one, Complex.cpow_neg_one]
  have hL1 : DirichletCharacter.LFunction χ 1 = (Real.pi : ℂ) / 4 := LFunction_chi4_one
  rw [h0, hfe, h4, h1, hGam2, hL1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- Bernoulli-polynomial evaluation at nonpositive integers: for every $n \in \mathbb{N}$,
$L(-n, \chi_4) = \frac{4^n}{n + 1}\bigl(B_{n+1}(3 / 4) - B_{n+1}(1 / 4)\bigr)$. -/
theorem LFunction_chi4_neg_nat_hurwitz (n : ℕ) :
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-n) =
      (4 : ℂ) ^ n / ((n : ℂ) + 1) *
        ((bernoulliFun (n + 1) (3 / 4) : ℂ) - (bernoulliFun (n + 1) (1 / 4) : ℂ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, neg_zero, pow_zero, zero_add, div_one]
    rw [LFunction_chi4_zero, bernoulliFun_one, bernoulliFun_one]
    norm_num
  · rw [LFunction_chi4_eq_four_cpow_sub (-(n : ℂ)), neg_neg, Complex.cpow_natCast,
      HurwitzZeta.hurwitzZeta_neg_nat hn (by constructor <;> norm_num),
      HurwitzZeta.hurwitzZeta_neg_nat hn (by constructor <;> norm_num)]
    have hb1 : ((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval ((1 / 4 : ℝ) : ℂ) =
        (bernoulliFun (n + 1) (1 / 4) : ℂ) := by
      rw [ofReal_bernoulliFun_eq_aeval, Polynomial.aeval_def, Polynomial.eval_map]
    have hb3 : ((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval ((3 / 4 : ℝ) : ℂ) =
        (bernoulliFun (n + 1) (3 / 4) : ℂ) := by
      rw [ofReal_bernoulliFun_eq_aeval, Polynomial.aeval_def, Polynomial.eval_map]
    rw [hb1, hb3]
    ring

private lemma eulerNumber_div_two_eq_bernoulli_diff (n : ℕ) :
    (eulerNumber n : ℝ) / 2 =
      (4 : ℝ) ^ n / ((n : ℝ) + 1) *
        (bernoulliFun (n + 1) (3 / 4) - bernoulliFun (n + 1) (1 / 4)) := by
  rw [eulerNumber_cast_real, eulerFun_eq_bernoulliFun]
  have hdup := bernoulliFun_duplication (n + 1) (1 / 2)
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
    show ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 by norm_num] at hdup
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2pow : (2 : ℝ) ^ (n + 1) * (bernoulliFun (n + 1) (1 / 4) +
      bernoulliFun (n + 1) (3 / 4)) = 2 * bernoulliFun (n + 1) (1 / 2) := hdup
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := pow_succ' 2 n
  have hdiff : bernoulliFun (n + 1) (1 / 2) - 2 ^ (n + 1) * bernoulliFun (n + 1) (1 / 4) =
      2 ^ n * (bernoulliFun (n + 1) (3 / 4) - bernoulliFun (n + 1) (1 / 4)) := by
    rw [hpow] at h2pow ⊢
    linarith
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, hdiff,
    show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
  field_simp [hn1]

/-- Euler-number evaluation at nonpositive integers: $L(-n, \chi_4) = E_n / 2$ for every
$n \in \mathbb{N}$. -/
theorem LFunction_chi4_neg_nat_eq_eulerNumber (n : ℕ) :
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-n) =
      ((eulerNumber n : ℚ) : ℂ) / 2 := by
  rw [LFunction_chi4_neg_nat_hurwitz n]
  have hR := congrArg (fun x : ℝ ↦ (x : ℂ)) (eulerNumber_div_two_eq_bernoulli_diff n)
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_sub,
    Complex.ofReal_ratCast, Complex.ofReal_ofNat] at hR
  exact hR.symm

/-- Exact value at nonpositive integers: $L(-n, \chi_4) = 0$ when $n$ is odd and $E_n / 2$ when
$n$ is even. -/
theorem LFunction_chi4_neg_nat (n : ℕ) :
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (-n) =
      if _root_.Odd n then 0 else ((eulerNumber n : ℚ) : ℂ) / 2 := by
  rw [LFunction_chi4_neg_nat_eq_eulerNumber n]
  split_ifs with hn
  · rw [eulerNumber_eq_zero_of_odd hn, Rat.cast_zero, zero_div]
  · rfl

end DirichletCharacter
