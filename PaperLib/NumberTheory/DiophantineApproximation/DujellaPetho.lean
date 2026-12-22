module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.Dynamics.Circle.Ostrowski
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Dujella--Pethő Reduction, Legendre Lower Bounds, and Continued-Fraction Prefix Certification

This module provides three closely related tools in effective Diophantine approximation, proved
under standard Lean axioms:

1. **Dujella--Pethő (Baker--Davenport) reduction** (`Real.dujella_petho_lt`,
   `Real.dujella_petho_no_solution`, `Real.dujella_petho_convergent`): given an inhomogeneous
   linear form `|u * γ - v + μ| < A * B ^ (-w)` with `u ≤ M` and a positive integer `q`
   satisfying `ε := distInt (q * μ) - M * distInt (q * γ) > 0`, the exponent satisfies
   `w < log (A * q / ε) / log B`.
2. **Bounded-partial-quotient Legendre lower bound** (`Real.legendre_bound_of_convDen_gt`): if
   the `N`-th convergent denominator of an irrational real number `τ` exceeds `M`, then every
   rational `r / s` with `0 < s < M` satisfies
   `1 / ((max_{0 ≤ i ≤ N} a_i(τ) + 2) * s ^ 2) < |τ - r / s|`.
3. **Interval-certified continued-fraction prefix verification** (`Dynamics.checkCFPrefix`,
   `Dynamics.cfPartQuot_eq_of_checkCFPrefix`, `Dynamics.cfPartQuotNat_eq_of_checkCFPrefix`,
   `Dynamics.convDen_eq_of_checkCFPrefix`, `Dynamics.cfDenOfList`,
   `Dynamics.convDen_eq_cfDenOfList_of_checkCFPrefix`,
   `Dynamics.sup_cfPartQuotNat_eq_of_checkCFPrefix`): a computable rational-interval checker
   certifying an initial prefix of partial quotients, convergent denominators, and partial-quotient
   suprema from a rational enclosure `(nL / dL, nU / dU)` of a real number `x`.

## Main declarations

- `Real.dujella_petho_lt`, `Real.dujella_petho_no_solution`, `Real.dujella_petho_convergent`
- `Real.legendre_bound_of_convDen_gt`
- `Dynamics.checkCFPrefix`, `Dynamics.checkCFPrefix_nil`, `Dynamics.checkCFPrefix_cons`
- `Dynamics.cfPartQuot_eq_of_checkCFPrefix`, `Dynamics.cfPartQuotNat_eq_of_checkCFPrefix`
- `Dynamics.convDen_eq_of_checkCFPrefix`, `Dynamics.cfDenPairAux`, `Dynamics.cfDenOfList`,
  `Dynamics.cfDenOfList_eq_cfDen`, `Dynamics.convDen_eq_cfDenOfList_of_checkCFPrefix`,
  `Dynamics.sup_cfPartQuotNat_eq_of_checkCFPrefix`
- `Dynamics.cfPartQuotNat_sqrt_two_prefix`, `Real.legendre_bound_sqrt_two_example`,
  `Real.dujella_petho_sqrt_two_example`

## References

- A. Dujella and A. Pethő, *A generalization of a theorem of Baker and Davenport*,
  Quart. J. Math. Oxford Ser. (2) **49** (1998), no. 195, 291--306.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Chapter X
  (continued fractions and Legendre's criterion).
* Elchin Hasanalizade, *Sums of Fibonacci numbers close to a power of 2*, arXiv:2206.10356
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Real

/-! ### Part 1: Dujella--Pethő / Baker--Davenport reduction -/

private lemma distInt_natCast_mul_le_aux (u : ℕ) (x : ℝ) :
    distInt ((u : ℝ) * x) ≤ (u : ℝ) * distInt x := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (distInt_add_le _ _).trans (add_le_add ih le_rfl)

/-- The Dujella--Pethő (generalized Baker--Davenport) reduction inequality: if
`|(u : ℝ) * γ - v + μ| < A * B ^ (-w)` with `u ≤ M`, `1 ≤ q`, `0 < A`, `1 < B`, and
`ε := distInt (q * μ) - M * distInt (q * γ) > 0`, then `w < log (A * q / ε) / log B`. -/
theorem dujella_petho_lt {γ μ A B M w : ℝ} {q u : ℕ} {v : ℤ}
    (hq : 1 ≤ q) (hA : 0 < A) (hB : 1 < B) (hu : (u : ℝ) ≤ M)
    (hε : 0 < distInt ((q : ℝ) * μ) - M * distInt ((q : ℝ) * γ))
    (happrox : |(u : ℝ) * γ - (v : ℝ) + μ| < A * B ^ (-w)) :
    w < Real.log (A * (q : ℝ) /
      (distInt ((q : ℝ) * μ) - M * distInt ((q : ℝ) * γ))) / Real.log B := by
  set ε : ℝ := distInt ((q : ℝ) * μ) - M * distInt ((q : ℝ) * γ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < B := by linarith
  have hAq_pos : (0 : ℝ) < A * (q : ℝ) := mul_pos hA hq_pos
  have h1 : distInt ((q : ℝ) * μ) ≤
      distInt ((q : ℝ) * ((u : ℝ) * γ - (v : ℝ) + μ)) +
        distInt (-((u : ℝ) * ((q : ℝ) * γ))) := by
    have heq : (q : ℝ) * μ - (((q : ℤ) * v : ℤ) : ℝ) =
        (q : ℝ) * ((u : ℝ) * γ - (v : ℝ) + μ) + (-((u : ℝ) * ((q : ℝ) * γ))) := by
      push_cast
      ring
    rw [← distInt_sub_intCast ((q : ℝ) * μ) ((q : ℤ) * v), heq]
    exact distInt_add_le _ _
  have h2 : distInt (-((u : ℝ) * ((q : ℝ) * γ))) ≤ M * distInt ((q : ℝ) * γ) := by
    rw [distInt_neg]
    exact (distInt_natCast_mul_le_aux u ((q : ℝ) * γ)).trans
      (mul_le_mul_of_nonneg_right hu (distInt_nonneg _))
  have h3 : distInt ((q : ℝ) * ((u : ℝ) * γ - (v : ℝ) + μ)) <
      A * (q : ℝ) * B ^ (-w) := by
    have hle : distInt ((q : ℝ) * ((u : ℝ) * γ - (v : ℝ) + μ)) ≤
        (q : ℝ) * |(u : ℝ) * γ - (v : ℝ) + μ| := by
      calc distInt ((q : ℝ) * ((u : ℝ) * γ - (v : ℝ) + μ))
          ≤ |(q : ℝ) * ((u : ℝ) * γ - (v : ℝ) + μ) - ((0 : ℤ) : ℝ)| :=
            distInt_le_abs_sub_int _ 0
        _ = |(q : ℝ) * ((u : ℝ) * γ - (v : ℝ) + μ)| := by simp
        _ = |(q : ℝ)| * |(u : ℝ) * γ - (v : ℝ) + μ| := abs_mul _ _
        _ = (q : ℝ) * |(u : ℝ) * γ - (v : ℝ) + μ| := by rw [abs_of_pos hq_pos]
    have hmul : (q : ℝ) * |(u : ℝ) * γ - (v : ℝ) + μ| < (q : ℝ) * (A * B ^ (-w)) :=
      mul_lt_mul_of_pos_left happrox hq_pos
    linarith [show (q : ℝ) * (A * B ^ (-w)) = A * (q : ℝ) * B ^ (-w) by ring]
  have hε_lt : ε < A * (q : ℝ) * B ^ (-w) := by linarith
  have hlog : Real.log ε < Real.log (A * (q : ℝ) * B ^ (-w)) := Real.log_lt_log hε hε_lt
  have hpow_pos : (0 : ℝ) < B ^ (-w) := Real.rpow_pos_of_pos hB_pos (-w)
  rw [Real.log_mul hAq_pos.ne' hpow_pos.ne', Real.log_rpow hB_pos] at hlog
  have hlog_div : Real.log (A * (q : ℝ) / ε) = Real.log (A * (q : ℝ)) - Real.log ε :=
    Real.log_div hAq_pos.ne' hε.ne'
  have hlogB_pos : (0 : ℝ) < Real.log B := Real.log_pos hB
  exact (lt_div_iff₀ hlogB_pos).mpr (by linarith)

/-- Contrapositive form of the Dujella--Pethő reduction lemma: once `w` is at least
`log (A * q / ε) / log B`, no pair `(u, v)` with `u ≤ M` can satisfy
`|(u : ℝ) * γ - v + μ| < A * B ^ (-w)`. -/
theorem dujella_petho_no_solution {γ μ A B M w : ℝ} {q u : ℕ} {v : ℤ}
    (hq : 1 ≤ q) (hA : 0 < A) (hB : 1 < B) (hu : (u : ℝ) ≤ M)
    (hε : 0 < distInt ((q : ℝ) * μ) - M * distInt ((q : ℝ) * γ))
    (hw : Real.log (A * (q : ℝ) /
      (distInt ((q : ℝ) * μ) - M * distInt ((q : ℝ) * γ))) / Real.log B ≤ w) :
    ¬ |(u : ℝ) * γ - (v : ℝ) + μ| < A * B ^ (-w) :=
  fun happrox ↦ not_lt_of_ge hw (dujella_petho_lt hq hA hB hu hε happrox)

/-- Specialization of `Real.dujella_petho_lt` to the denominator `q = (γ.convergent k).den` of
the `k`-th regular continued-fraction convergent of `γ`. -/
theorem dujella_petho_convergent {γ μ A B M w : ℝ} {k u : ℕ} {v : ℤ}
    (hA : 0 < A) (hB : 1 < B) (hu : (u : ℝ) ≤ M)
    (hε : 0 < distInt (((γ.convergent k).den : ℝ) * μ) -
      M * distInt (((γ.convergent k).den : ℝ) * γ))
    (happrox : |(u : ℝ) * γ - (v : ℝ) + μ| < A * B ^ (-w)) :
    w < Real.log (A * ((γ.convergent k).den : ℝ) /
      (distInt (((γ.convergent k).den : ℝ) * μ) -
        M * distInt (((γ.convergent k).den : ℝ) * γ))) / Real.log B :=
  dujella_petho_lt (γ.convergent k).pos hA hB hu hε happrox

/-! ### Part 2: Bounded-partial-quotient Legendre lower bound -/

private lemma rat_den_le_of_div (r : ℤ) {s : ℕ} (hs : 0 < s) :
    ((r : ℚ) / (s : ℚ)).den ≤ s := by
  set q : ℚ := (r : ℚ) / (s : ℚ)
  have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hmul_q : ((q.num * (s : ℤ) : ℤ) : ℚ) = ((r * (q.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc (q.num : ℚ) * (s : ℚ)
        = (q * (q.den : ℚ)) * (s : ℚ) := by rw [← q.mul_den_eq_num]
      _ = (q * (s : ℚ)) * (q.den : ℚ) := by ring
      _ = (r : ℚ) * (q.den : ℚ) := by rw [div_mul_cancel₀ _ hs_ne]
  have hmul_z : q.num * (s : ℤ) = r * (q.den : ℤ) := Int.cast_injective hmul_q
  have hdvd_z : (q.den : ℤ) ∣ q.num * (s : ℤ) := ⟨r, by linarith⟩
  have hdvd_n : q.den ∣ q.num.natAbs * s := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd_z
    simpa [Int.natAbs_mul] using h
  have hdvd : q.den ∣ s := q.reduced.symm.dvd_of_dvd_mul_left hdvd_n
  exact Nat.le_of_dvd hs hdvd

private lemma convDenPred_le_convDen {τ : ℝ} (hτ : Irrational τ) (k : ℕ) :
    Dynamics.convDenPred τ k ≤ Dynamics.convDen τ k := by
  cases k with
  | zero =>
    rw [Dynamics.convDenPred_zero, Dynamics.convDen_zero]
    exact Nat.zero_le 1
  | succ j =>
    rw [Dynamics.convDenPred_succ, Dynamics.convDen_succ_eq]
    have ha : 1 ≤ Dynamics.cfPartQuotNat τ (j + 1) := Dynamics.one_le_cfPartQuotNat_succ hτ j
    calc Dynamics.convDen τ j
        = 1 * Dynamics.convDen τ j := (one_mul _).symm
      _ ≤ Dynamics.cfPartQuotNat τ (j + 1) * Dynamics.convDen τ j :=
        Nat.mul_le_mul_right _ ha
      _ ≤ Dynamics.cfPartQuotNat τ (j + 1) * Dynamics.convDen τ j +
            Dynamics.convDenPred τ j := Nat.le_add_right _ _

/-- Effective Legendre-type irrationality measure bound from a finite continued-fraction prefix:
if `τ` is irrational and its `N`-th convergent denominator satisfies `M < convDen τ N` with
`1 ≤ M`, then every rational approximation `r / s` with `0 < s < M` satisfies
`1 / ((a_max + 2) * s ^ 2) < |τ - r / s|`, where
`a_max = (Finset.range (N + 1)).sup (Dynamics.cfPartQuotNat τ)`. -/
theorem legendre_bound_of_convDen_gt {τ : ℝ} (hτ : Irrational τ) {M N : ℕ}
    (hM : 1 ≤ M) (hqN : M < Dynamics.convDen τ N) {r : ℤ} {s : ℕ}
    (hs0 : 0 < s) (hsM : s < M) :
    1 / (((Finset.range (N + 1)).sup (Dynamics.cfPartQuotNat τ) + 2 : ℕ) * (s : ℝ) ^ 2) <
      |τ - (r : ℝ) / (s : ℝ)| := by
  set aM : ℕ := (Finset.range (N + 1)).sup (Dynamics.cfPartQuotNat τ)
  have hN_pos : 1 ≤ N := by
    by_contra hN
    have hN0 : N = 0 := by omega
    subst hN0
    rw [Dynamics.convDen_zero] at hqN
    exact Nat.not_lt_of_ge hM hqN
  have ha1_le : 1 ≤ aM := by
    have h1_mem : (1 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    exact (Dynamics.one_le_cfPartQuotNat_succ hτ 0).trans
      (Finset.le_sup (f := Dynamics.cfPartQuotNat τ) h1_mem)
  by_contra hnot
  push Not at hnot
  set q : ℚ := (r : ℚ) / (s : ℚ)
  have hq_cast : (q : ℝ) = (r : ℝ) / (s : ℝ) := by simp [q]
  have hqden_le_s : q.den ≤ s := rat_den_le_of_div r hs0
  have hqden_pos_r : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hqden_le_s_r : (q.den : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hqden_le_s
  have hqden_sq_le : (q.den : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by
    nlinarith
  have haM_gt_two : (2 : ℝ) < ((aM + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 < aM + 2)
  have hdenom_lt : 2 * (q.den : ℝ) ^ 2 < ((aM + 2 : ℕ) : ℝ) * (s : ℝ) ^ 2 := by
    nlinarith [sq_pos_of_pos hqden_pos_r]
  have hq_lt : |τ - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    rw [hq_cast]
    exact hnot.trans_lt (one_div_lt_one_div_of_lt (by positivity) hdenom_lt)
  obtain ⟨k, hk⟩ := Real.exists_rat_eq_convergent hq_lt
  have hconvk_eq : Dynamics.convDen τ k = q.den := by
    rw [← Dynamics.den_convergent_eq_convDen hτ k, ← hk]
  have hk_lt_N : k < N := by
    by_contra hNk
    have hle : N ≤ k := by omega
    have hmono : (τ.convergent N).den ≤ (τ.convergent k).den :=
      Real.monotone_den_convergent τ hle
    rw [Dynamics.den_convergent_eq_convDen hτ N, Dynamics.den_convergent_eq_convDen hτ k] at hmono
    omega
  have hak1_le : Dynamics.cfPartQuotNat τ (k + 1) ≤ aM :=
    Finset.le_sup (f := Dynamics.cfPartQuotNat τ) (Finset.mem_range.mpr (by omega))
  have hconv_succ_le : Dynamics.convDen τ (k + 1) ≤ (aM + 1) * Dynamics.convDen τ k := by
    rw [Dynamics.convDen_succ_eq]
    have hpred := convDenPred_le_convDen hτ k
    have hmul := Nat.mul_le_mul_right (Dynamics.convDen τ k) hak1_le
    nlinarith
  have hsum_le : Dynamics.convDen τ k + Dynamics.convDen τ (k + 1) ≤
      (aM + 2) * Dynamics.convDen τ k := by
    linarith
  have hprod_le_nat :
      Dynamics.convDen τ k * (Dynamics.convDen τ k + Dynamics.convDen τ (k + 1)) ≤
        (aM + 2) * s ^ 2 := by
    have h1 : Dynamics.convDen τ k * (Dynamics.convDen τ k + Dynamics.convDen τ (k + 1)) ≤
        Dynamics.convDen τ k * ((aM + 2) * Dynamics.convDen τ k) :=
      Nat.mul_le_mul_left _ hsum_le
    have h2 : Dynamics.convDen τ k ≤ s := hconvk_eq.symm ▸ hqden_le_s
    have h3 : Dynamics.convDen τ k * Dynamics.convDen τ k ≤ s * s :=
      Nat.mul_le_mul h2 h2
    nlinarith
  have hprod_le_r :
      ((τ.convergent k).den : ℝ) *
          (((τ.convergent k).den : ℝ) + ((τ.convergent (k + 1)).den : ℝ)) ≤
        ((aM + 2 : ℕ) : ℝ) * (s : ℝ) ^ 2 := by
    rw [Dynamics.den_convergent_eq_convDen hτ k, Dynamics.den_convergent_eq_convDen hτ (k + 1)]
    exact_mod_cast hprod_le_nat
  have hprod_pos :
      (0 : ℝ) < ((τ.convergent k).den : ℝ) *
        (((τ.convergent k).den : ℝ) + ((τ.convergent (k + 1)).den : ℝ)) := by
    have h1 : (0 : ℝ) < ((τ.convergent k).den : ℝ) := Nat.cast_pos.mpr (τ.convergent k).pos
    have h2 : (0 : ℝ) < ((τ.convergent (k + 1)).den : ℝ) :=
      Nat.cast_pos.mpr (τ.convergent (k + 1)).pos
    positivity
  have hlower := Real.one_div_lt_abs_sub_convergent hτ k
  have hsub : |τ - (τ.convergent k : ℝ)| = |τ - (r : ℝ) / (s : ℝ)| := by
    rw [← hk, hq_cast]
  rw [hsub] at hlower
  have hfrac_le :
      1 / (((aM + 2 : ℕ) : ℝ) * (s : ℝ) ^ 2) ≤
        1 / (((τ.convergent k).den : ℝ) *
          (((τ.convergent k).den : ℝ) + ((τ.convergent (k + 1)).den : ℝ))) :=
    one_div_le_one_div_of_le hprod_pos hprod_le_r
  exact not_lt_of_ge hnot (hfrac_le.trans_lt hlower)

end Real

namespace Dynamics

/-! ### Part 3: Interval-certified continued-fraction prefix verification -/

/-- Computable rational-interval verifier for an initial prefix `cs` of regular continued-fraction
partial quotients. Given a strict rational enclosure `nL / dL < x < nU / dU` with positive
denominators `dL, dU`, returning `true` certifies that `cfPartQuot x i = cs[i]` for every
`i < cs.length`. -/
@[expose] public def checkCFPrefix : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, _, [] => true
  | nL, dL, nU, dU, a :: rest =>
      dL != 0 && dU != 0 &&
      a * dL < nL && nU < (a + 1) * dU &&
      checkCFPrefix dU (nU - a * dU) dL (nL - a * dL) rest

/-- Base equation for `Dynamics.checkCFPrefix` on the empty prefix. -/
@[simp, grind =]
theorem checkCFPrefix_nil (nL dL nU dU : ℕ) :
    checkCFPrefix nL dL nU dU [] = true :=
  rfl

/-- Recursive step equation for `Dynamics.checkCFPrefix` on a nonempty prefix `a :: rest`. -/
@[simp, grind =]
theorem checkCFPrefix_cons (nL dL nU dU a : ℕ) (rest : List ℕ) :
    checkCFPrefix nL dL nU dU (a :: rest) =
      (dL != 0 && dU != 0 && a * dL < nL && nU < (a + 1) * dU &&
        checkCFPrefix dU (nU - a * dU) dL (nL - a * dL) rest) :=
  rfl

/-- Soundness of `Dynamics.checkCFPrefix` for integer partial quotients: if
`checkCFPrefix nL dL nU dU cs = true` and `(nL : ℝ) / dL < x < (nU : ℝ) / dU` with `0 < dL` and
`0 < dU`, then `cfPartQuot x i = (cs[i] : ℤ)` for every `i < cs.length`. -/
theorem cfPartQuot_eq_of_checkCFPrefix {nL dL nU dU : ℕ} {cs : List ℕ} {x : ℝ}
    (hcheck : checkCFPrefix nL dL nU dU cs = true)
    (hdL : 0 < dL) (hdU : 0 < dU)
    (hL : (nL : ℝ) / (dL : ℝ) < x) (hU : x < (nU : ℝ) / (dU : ℝ))
    {i : ℕ} (hi : i < cs.length) :
    cfPartQuot x i = (cs[i] : ℤ) := by
  induction cs generalizing nL dL nU dU x i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a rest ih =>
    rw [checkCFPrefix_cons] at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨_, _⟩, haL⟩, haU⟩, hrest⟩ := hcheck
    have hdL_pos : (0 : ℝ) < (dL : ℝ) := Nat.cast_pos.mpr hdL
    have hdU_pos : (0 : ℝ) < (dU : ℝ) := Nat.cast_pos.mpr hdU
    have haL_r : (a : ℝ) < (nL : ℝ) / (dL : ℝ) := by
      rw [lt_div_iff₀ hdL_pos]
      exact_mod_cast haL
    have haU_r : (nU : ℝ) / (dU : ℝ) < (a : ℝ) + 1 := by
      rw [div_lt_iff₀ hdU_pos]
      exact_mod_cast haU
    have hfloor : ⌊x⌋ = (a : ℤ) := by
      rw [Int.floor_eq_iff]
      refine ⟨by exact_mod_cast (haL_r.trans hL).le, ?_⟩
      exact_mod_cast hU.trans haU_r
    cases i with
    | zero =>
      simp [cfPartQuot_zero, hfloor]
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
      have hfract_eq : Int.fract x = x - (a : ℝ) := by
        rw [Int.fract, hfloor, Int.cast_natCast]
      have haU_lt : a * dU < nU := by
        have h : (a : ℝ) * (dU : ℝ) < (nU : ℝ) := by
          rw [← lt_div_iff₀ hdU_pos]
          exact haL_r.trans (hL.trans hU)
        exact_mod_cast h
      have hdL'_pos_n : 0 < nU - a * dU := Nat.sub_pos_of_lt haU_lt
      have hdU'_pos_n : 0 < nL - a * dL := Nat.sub_pos_of_lt haL
      have hdL'_cast : ((nU - a * dU : ℕ) : ℝ) = (nU : ℝ) - (a : ℝ) * (dU : ℝ) := by
        rw [Nat.cast_sub haU_lt.le, Nat.cast_mul]
      have hdU'_cast : ((nL - a * dL : ℕ) : ℝ) = (nL : ℝ) - (a : ℝ) * (dL : ℝ) := by
        rw [Nat.cast_sub haL.le, Nat.cast_mul]
      have hfract_lo : ((nL - a * dL : ℕ) : ℝ) / (dL : ℝ) < Int.fract x := by
        rw [hdU'_cast, sub_div, mul_div_cancel_right₀ _ hdL_pos.ne', hfract_eq]
        linarith
      have hfract_hi : Int.fract x < ((nU - a * dU : ℕ) : ℝ) / (dU : ℝ) := by
        rw [hdL'_cast, sub_div, mul_div_cancel_right₀ _ hdU_pos.ne', hfract_eq]
        linarith
      have hlo_pos : (0 : ℝ) < ((nL - a * dL : ℕ) : ℝ) / (dL : ℝ) := by
        exact div_pos (Nat.cast_pos.mpr hdU'_pos_n) hdL_pos
      have hfract_pos : (0 : ℝ) < Int.fract x := hlo_pos.trans hfract_lo
      have hL' : (dU : ℝ) / ((nU - a * dU : ℕ) : ℝ) < (Int.fract x)⁻¹ := by
        have h := inv_strictAnti₀ hfract_pos hfract_hi
        simpa [inv_div] using h
      have hU' : (Int.fract x)⁻¹ < (dL : ℝ) / ((nL - a * dL : ℕ) : ℝ) := by
        have h := inv_strictAnti₀ hlo_pos hfract_lo
        simpa [inv_div] using h
      have hstep : cfPartQuot x (j + 1) = cfPartQuot (Int.fract x)⁻¹ j := by
        rw [cfPartQuot_def, cfPartQuot_def, cfIter_succ_eq_cfIter_inv_fract]
      rw [hstep]
      exact ih hrest hdL'_pos_n hdU'_pos_n hL' hU' hj

/-- Soundness of `Dynamics.checkCFPrefix` for natural-number partial quotients: under the same
rational enclosure hypotheses as `Dynamics.cfPartQuot_eq_of_checkCFPrefix`,
`cfPartQuotNat x i = cs[i]` for every `i < cs.length`. -/
theorem cfPartQuotNat_eq_of_checkCFPrefix {nL dL nU dU : ℕ} {cs : List ℕ} {x : ℝ}
    (hcheck : checkCFPrefix nL dL nU dU cs = true)
    (hdL : 0 < dL) (hdU : 0 < dU)
    (hL : (nL : ℝ) / (dL : ℝ) < x) (hU : x < (nU : ℝ) / (dU : ℝ))
    {i : ℕ} (hi : i < cs.length) :
    cfPartQuotNat x i = cs[i] := by
  rw [cfPartQuotNat_def, cfPartQuot_eq_of_checkCFPrefix hcheck hdL hdU hL hU hi]
  exact Int.toNat_natCast _

/-- Soundness of `Dynamics.checkCFPrefix` for convergent denominators: if
`checkCFPrefix nL dL nU dU cs = true` and `(nL : ℝ) / dL < x < (nU : ℝ) / dU` with `0 < dL` and
`0 < dU`, then for all `k < cs.length`,
`convDen x k = GenContFract.cfDen (fun j ↦ cs.getD (j + 1) 0) k`. -/
theorem convDen_eq_of_checkCFPrefix {nL dL nU dU : ℕ} {cs : List ℕ} {x : ℝ}
    (hcheck : checkCFPrefix nL dL nU dU cs = true)
    (hdL : 0 < dL) (hdU : 0 < dU)
    (hL : (nL : ℝ) / (dL : ℝ) < x) (hU : x < (nU : ℝ) / (dU : ℝ))
    {k : ℕ} (hk : k < cs.length) :
    convDen x k = GenContFract.cfDen (fun j ↦ cs.getD (j + 1) 0) k := by
  rw [convDen_def]
  refine GenContFract.cfDen_congr fun j hj ↦ ?_
  have hj1 : j + 1 < cs.length := by omega
  rw [cfPartQuotNat_eq_of_checkCFPrefix hcheck hdL hdU hL hU hj1]
  simp [List.getD_eq_getElem?_getD, hj1]

/-- Linear-time tail-recursive accumulator computing consecutive continuant denominator pairs
`(q_{j-1}, q_j)` along a list of partial quotients `[a_1, a_2, ...]`. -/
@[expose] public def cfDenPairAux : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], prev, curr => (prev, curr)
  | a :: rest, prev, curr => cfDenPairAux rest curr (a * curr + prev)

/-- Base equation for `Dynamics.cfDenPairAux` on the empty list. -/
@[simp, grind =]
theorem cfDenPairAux_nil (prev curr : ℕ) :
    cfDenPairAux [] prev curr = (prev, curr) :=
  rfl

/-- Cons step equation for `Dynamics.cfDenPairAux`. -/
@[simp, grind =]
theorem cfDenPairAux_cons (a : ℕ) (rest : List ℕ) (prev curr : ℕ) :
    cfDenPairAux (a :: rest) prev curr = cfDenPairAux rest curr (a * curr + prev) :=
  rfl

/-- Composition law of `Dynamics.cfDenPairAux` under list concatenation. -/
theorem cfDenPairAux_append (l₁ l₂ : List ℕ) (prev curr : ℕ) :
    cfDenPairAux (l₁ ++ l₂) prev curr =
      cfDenPairAux l₂ (cfDenPairAux l₁ prev curr).1 (cfDenPairAux l₁ prev curr).2 := by
  induction l₁ generalizing prev curr with
  | nil => rfl
  | cons a rest ih => exact ih curr (a * curr + prev)

/-- Linear-time computable `k`-th continuant denominator associated with a continued-fraction
prefix `cs = [a_0, a_1, ..., a_N]`, suitable for kernel reduction (`decide`/`rfl`) even for
large `k`. -/
@[expose] public def cfDenOfList (cs : List ℕ) (k : ℕ) : ℕ :=
  (cfDenPairAux (cs.tail.take k) 0 1).2

/-- Definitional equation for `Dynamics.cfDenOfList`. -/
theorem cfDenOfList_def (cs : List ℕ) (k : ℕ) :
    cfDenOfList cs k = (cfDenPairAux (cs.tail.take k) 0 1).2 :=
  rfl

private lemma cfDenPairAux_tail_take (cs : List ℕ) :
    ∀ {m : ℕ}, m + 1 < cs.length →
      cfDenPairAux (cs.tail.take (m + 1)) 0 1 =
        (GenContFract.cfDen (fun j ↦ cs.getD (j + 1) 0) m,
         GenContFract.cfDen (fun j ↦ cs.getD (j + 1) 0) (m + 1)) := by
  intro m hm
  induction m with
  | zero =>
    have htake : cs.tail.take 1 = [cs[1]] := by
      cases cs with
      | nil => simp at hm
      | cons a rest =>
        cases rest with
        | nil => simp at hm
        | cons b rest' => rfl
    rw [htake]
    simp [GenContFract.cfDen_zero, GenContFract.cfDen_one, List.getD_eq_getElem?_getD, hm]
  | succ m ih =>
    have hm' : m + 1 < cs.length := by omega
    have ht : m + 1 < cs.tail.length := by simp; omega
    have htake : cs.tail.take (m + 2) = cs.tail.take (m + 1) ++ [cs.tail[m + 1]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht]
      rfl
    have htail_elem : cs.tail[m + 1] = cs.getD (m + 2) 0 := by
      rw [List.getElem_tail, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
      rfl
    rw [htake, cfDenPairAux_append, ih hm', htail_elem]
    simp [GenContFract.cfDen_add_two]

/-- Agreement of the linear-time `Dynamics.cfDenOfList` with `GenContFract.cfDen` for every
`k < cs.length`. -/
theorem cfDenOfList_eq_cfDen {cs : List ℕ} {k : ℕ} (hk : k < cs.length) :
    cfDenOfList cs k = GenContFract.cfDen (fun j ↦ cs.getD (j + 1) 0) k := by
  cases k with
  | zero =>
    simp [cfDenOfList_def, GenContFract.cfDen_zero]
  | succ m =>
    rw [cfDenOfList_def, cfDenPairAux_tail_take cs hk]

/-- Linear-time certified evaluation of `Dynamics.convDen x k` from `Dynamics.checkCFPrefix`. -/
theorem convDen_eq_cfDenOfList_of_checkCFPrefix {nL dL nU dU : ℕ} {cs : List ℕ} {x : ℝ}
    (hcheck : checkCFPrefix nL dL nU dU cs = true)
    (hdL : 0 < dL) (hdU : 0 < dU)
    (hL : (nL : ℝ) / (dL : ℝ) < x) (hU : x < (nU : ℝ) / (dU : ℝ))
    {k : ℕ} (hk : k < cs.length) :
    convDen x k = cfDenOfList cs k := by
  rw [convDen_eq_of_checkCFPrefix hcheck hdL hdU hL hU hk, cfDenOfList_eq_cfDen hk]

private lemma sup_range_getD_eq_foldl_max (cs : List ℕ) :
    ∀ {m : ℕ}, m ≤ cs.length →
      (Finset.range m).sup (fun i ↦ cs.getD i 0) = (cs.take m).foldl max 0 := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < cs.length := by omega
    have htake : cs.take (m + 1) = cs.take m ++ [cs[m]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hm_lt]
      rfl
    rw [Finset.range_add_one, Finset.sup_insert, ih (by omega), htake, List.foldl_append]
    simp [List.getD_eq_getElem?_getD, hm_lt, max_comm]

/-- Exact certified evaluation of `(Finset.range (N + 1)).sup (cfPartQuotNat x)` as a computable
list fold from `Dynamics.checkCFPrefix`. -/
theorem sup_cfPartQuotNat_eq_of_checkCFPrefix {nL dL nU dU : ℕ} {cs : List ℕ} {x : ℝ}
    (hcheck : checkCFPrefix nL dL nU dU cs = true)
    (hdL : 0 < dL) (hdU : 0 < dU)
    (hL : (nL : ℝ) / (dL : ℝ) < x) (hU : x < (nU : ℝ) / (dU : ℝ))
    {N : ℕ} (hN : N < cs.length) :
    (Finset.range (N + 1)).sup (cfPartQuotNat x) = (cs.take (N + 1)).foldl max 0 := by
  have hcongr :
      (Finset.range (N + 1)).sup (cfPartQuotNat x) =
        (Finset.range (N + 1)).sup (fun i ↦ cs.getD i 0) := by
    refine Finset.sup_congr rfl fun i hi ↦ ?_
    have hi' : i < cs.length := by
      have := Finset.mem_range.mp hi
      omega
    rw [cfPartQuotNat_eq_of_checkCFPrefix hcheck hdL hdU hL hU hi']
    simp [List.getD_eq_getElem?_getD, hi']
  rw [hcongr, sup_range_getD_eq_foldl_max cs (by omega)]

/-! ### Part 4: Concrete non-vacuity certifications on `√2` -/

private lemma sqrt_two_bounds :
    ((14142 : ℕ) : ℝ) / (10000 : ℕ) < √2 ∧ √2 < ((14143 : ℕ) : ℝ) / (10000 : ℕ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Concrete continued-fraction prefix certification for `√2`: its first four partial quotients
are `[1, 2, 2, 2]`, verified from the rational enclosure `14142 / 10000 < √2 < 14143 / 10000`. -/
theorem cfPartQuotNat_sqrt_two_prefix {i : ℕ} (hi : i < 4) :
    cfPartQuotNat (√2) i = ([1, 2, 2, 2] : List ℕ)[i] := by
  have hcheck : checkCFPrefix 14142 10000 14143 10000 [1, 2, 2, 2] = true := by decide
  exact cfPartQuotNat_eq_of_checkCFPrefix hcheck (by decide) (by decide)
    sqrt_two_bounds.1 sqrt_two_bounds.2 hi

end Dynamics

namespace Real

/-- Concrete non-vacuity application of `Real.legendre_bound_of_convDen_gt` to `τ = √2`:
every rational `r / s` with `0 < s < 10` satisfies `1 / (4 * s ^ 2) < |√2 - r / s|`. -/
theorem legendre_bound_sqrt_two_example {r : ℤ} {s : ℕ} (hs0 : 0 < s) (hs : s < 10) :
    1 / (4 * (s : ℝ) ^ 2) < |√2 - (r : ℝ) / (s : ℝ)| := by
  have hcheck : Dynamics.checkCFPrefix 14142 10000 14143 10000 [1, 2, 2, 2] = true := by decide
  have hden : Dynamics.convDen (√2) 3 = 12 := by
    rw [Dynamics.convDen_eq_cfDenOfList_of_checkCFPrefix hcheck (by decide) (by decide)
      Dynamics.sqrt_two_bounds.1 Dynamics.sqrt_two_bounds.2 (by decide)]
    decide
  have hsup : (Finset.range 4).sup (Dynamics.cfPartQuotNat (√2)) = 2 := by
    rw [Dynamics.sup_cfPartQuotNat_eq_of_checkCFPrefix hcheck (by decide) (by decide)
      Dynamics.sqrt_two_bounds.1 Dynamics.sqrt_two_bounds.2 (by decide)]
    decide
  have hbound := legendre_bound_of_convDen_gt irrational_sqrt_two (M := 10) (N := 3)
    (by decide) (by omega) hs0 hs (r := r)
  rw [hsup] at hbound
  simpa using hbound

/-- Concrete non-vacuity application of `Real.dujella_petho_convergent` (and hence
`Real.dujella_petho_lt`) to `γ = √2`, `μ = 1 / 3`, `q = ((√2).convergent 2).den = 5`, `M = 2`,
`A = 1`, and `B = 2`: any `(u, v, w)` with `u ≤ 2` and `|u * √2 - v + 1 / 3| < 2 ^ (-w)`
satisfies `w < 5`. -/
theorem dujella_petho_sqrt_two_example {u : ℕ} {v : ℤ} {w : ℝ}
    (hu : u ≤ 2) (happrox : |(u : ℝ) * √2 - (v : ℝ) + 1 / 3| < 1 * (2 : ℝ) ^ (-w)) :
    w < 5 := by
  have hcheck : Dynamics.checkCFPrefix 14142 10000 14143 10000 [1, 2, 2, 2] = true := by decide
  have hq5 : ((√2).convergent 2).den = 5 := by
    rw [Dynamics.den_convergent_eq_convDen irrational_sqrt_two 2,
      Dynamics.convDen_eq_cfDenOfList_of_checkCFPrefix hcheck (by decide) (by decide)
        Dynamics.sqrt_two_bounds.1 Dynamics.sqrt_two_bounds.2 (by decide)]
    decide
  have hdist_mu : distInt ((5 : ℝ) * (1 / 3 : ℝ)) = 1 / 3 := by
    have hround : round ((5 : ℝ) * (1 / 3 : ℝ)) = 2 := by
      rw [round_eq, Int.floor_eq_iff]
      norm_num
    rw [distInt_def, hround]
    norm_num
  have hdist_gamma : distInt ((5 : ℝ) * √2) ≤ 3 / 40 := by
    calc distInt ((5 : ℝ) * √2)
        ≤ |(5 : ℝ) * √2 - ((7 : ℤ) : ℝ)| := distInt_le_abs_sub_int _ 7
      _ ≤ 3 / 40 := by
        have hlo := Dynamics.sqrt_two_bounds.1
        have hhi := Dynamics.sqrt_two_bounds.2
        rw [abs_le]
        constructor <;> norm_num at hlo hhi ⊢ <;> linarith
  have hε_ge : (11 : ℝ) / 60 ≤
      distInt (((√2).convergent 2).den * (1 / 3 : ℝ)) -
        2 * distInt (((√2).convergent 2).den * √2) := by
    rw [hq5]
    push_cast
    rw [hdist_mu]
    linarith
  have hε_pos : (0 : ℝ) <
      distInt (((√2).convergent 2).den * (1 / 3 : ℝ)) -
        2 * distInt (((√2).convergent 2).den * √2) := by
    linarith
  have hdp := dujella_petho_convergent (γ := √2) (μ := 1 / 3) (A := 1) (B := 2) (M := 2)
    (k := 2) (u := u) (v := v) (w := w) (by norm_num) (by norm_num)
    (by exact_mod_cast hu) hε_pos happrox
  have hquot_lt :
      1 * (((√2).convergent 2).den : ℝ) /
        (distInt (((√2).convergent 2).den * (1 / 3 : ℝ)) -
          2 * distInt (((√2).convergent 2).den * √2)) < (2 : ℝ) ^ (5 : ℕ) := by
    have hnum : 1 * (((√2).convergent 2).den : ℝ) = 5 := by
      rw [hq5]
      norm_num
    rw [hnum, div_lt_iff₀ hε_pos]
    linarith
  have hlog_lt :
      Real.log (1 * (((√2).convergent 2).den : ℝ) /
        (distInt (((√2).convergent 2).den * (1 / 3 : ℝ)) -
          2 * distInt (((√2).convergent 2).den * √2))) / Real.log 2 < 5 := by
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ hlog2_pos]
    have hq_pos : (0 : ℝ) < 1 * (((√2).convergent 2).den : ℝ) /
        (distInt (((√2).convergent 2).den * (1 / 3 : ℝ)) -
          2 * distInt (((√2).convergent 2).den * √2)) :=
      div_pos (by rw [hq5]; norm_num) hε_pos
    have hlt := Real.log_lt_log hq_pos hquot_lt
    rw [Real.log_pow] at hlt
    simpa using hlt
  exact hdp.trans hlog_lt

end Real
