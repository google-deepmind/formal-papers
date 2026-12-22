module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Algebra.ContinuedFractions.Basic

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.ClassicalBaileyPairs
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence

/-!
# Analytic Ramanujan General Theta Function and Rogers--Ramanujan Continued Fraction

This module develops the analytic theory of Ramanujan's symmetric general theta function
$f(a, b) = \sum_{n \in \mathbb{Z}} a^{n(n + 1)/2} b^{n(n - 1)/2}$ over normed fields, Ramanujan's
Entry 30 multiplication and parity-decomposition identities, the analytic first and second
Rogers--Ramanujan identities via Bailey pairs, and convergence of the generalized continued
fraction for the reciprocal Rogers--Ramanujan quotient:

1. **Analytic Ramanujan general theta function & specializations** (`QSeries.ramanujanF`,
   `QSeries.ramanujanPsiAnalytic`): boundary evaluations at `0`, symmetry `f(a, b) = f(b, a)`,
   absolute summability on `‖a * b‖ < 1`, Ramanujan's symmetric Jacobi triple product
   $f(a, b) = (-a; a b)_\infty (-b; a b)_\infty (a b; a b)_\infty$, nonvanishing criteria, and
   analytic specializations $\psi(q) = f(q, q^3) = (q^2; q^2)_\infty / (q; q^2)_\infty$ and
   $f(-q, -q^2) = (q; q)_\infty$.
2. **Ramanujan's Entry 30 identities**: the product identity
   $f(a, a b^2) f(b, a^2 b) = f(a, b) \psi(a b)$ and the parity decompositions for
   $f(a, b) + f(-a, -b)$, $f(a, b) - f(-a, -b)$, and $f(-a, -b)$.
3. **Rogers--Ramanujan identities & continued fraction** (`QSeries.tsum_rogers_ramanujan_first`,
   `QSeries.tsum_rogers_ramanujan_second`, `QSeries.rogersRamanujanDenomContFract`,
   `QSeries.tendsto_convs_rogersRamanujanDenomContFract`): Bailey-pair proofs of both
   Rogers--Ramanujan identities over any complete normed field and convergence of the generalized
   continued fraction $1 + q / (1 + q^2 / (1 + q^3 / (1 + \cdots)))$ to
   $f(-q^2, -q^3) / f(-q, -q^4)$.
4. **Non-vacuity & sharpness witnesses**: concrete real nonvanishing and convergence witnesses at
   $q = 1 / 2$ over $\mathbb{R}$, together with `QSeries.ramanujanF_sub_neg_zero_counterexample`
   establishing sharpness of `ha : a ≠ 0` in `QSeries.ramanujanF_sub_neg`.

## Main declarations

* `QSeries.ramanujanF`, `QSeries.ramanujanF_def`, `QSeries.ramanujanF_zero_left`,
  `QSeries.ramanujanF_zero_right`, `QSeries.ramanujanF_comm`, `QSeries.summable_norm_ramanujanF`,
  `QSeries.summable_ramanujanF`, `QSeries.hasSum_ramanujanF`,
  `QSeries.ramanujanF_eq_qPochhammerInf`, `QSeries.ramanujanF_ne_zero`,
  `QSeries.ramanujanF_ne_zero_of_norm_lt_one`.
* `QSeries.ramanujanPsiAnalytic`, `QSeries.ramanujanPsiAnalytic_def`,
  `QSeries.ramanujanPsiAnalytic_zero`, `QSeries.summable_norm_ramanujanPsiAnalytic`,
  `QSeries.summable_ramanujanPsiAnalytic`, `QSeries.hasSum_ramanujanPsiAnalytic`,
  `QSeries.ramanujanPsiAnalytic_eq_ramanujanF`,
  `QSeries.ramanujanPsiAnalytic_eq_div_qPochhammerInf`,
  `QSeries.tsum_pentagonal_eq_ramanujanF`, `QSeries.ramanujanF_neg_self_sq_eq_qPochhammerInf`.
* `QSeries.ramanujanF_mul_ramanujanF_eq_mul_psi`, `QSeries.ramanujanF_add_neg`,
  `QSeries.ramanujanF_sub_neg`, `QSeries.ramanujanF_neg_eq_sub`.
* `QSeries.tsum_rogers_ramanujan_first`, `QSeries.tsum_rogers_ramanujan_second`,
  `QSeries.rogersRamanujanDenomContFract`, `QSeries.rogersRamanujanDenomContFract_def`,
  `QSeries.tendsto_convs_rogersRamanujanDenomContFract`,
  `QSeries.ramanujanF_rogers_ramanujan_quotient`.
* `QSeries.ramanujanF_half_ne_zero`, `QSeries.ramanujanPsiAnalytic_half_ne_zero`,
  `QSeries.rogers_ramanujan_half_witness`, `QSeries.ramanujanF_sub_neg_zero_counterexample`.

## References

* Shruthi C. Bhat, B. R. Srivatsa Kumar, *On Ramanujan's Continued Fractions of Orders Five,
  Ten, and Twenty and Associated Lambert Series Identities*, arXiv:2601.10752 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace QSeries

/-! ### Private triangular-exponent and nonnegative `zpow` helpers -/

section PrivateHelpers

private lemma int_tri_pos_nonneg (n : ℤ) : 0 ≤ n * (n + 1) / 2 := by
  have h : 0 ≤ n * (n + 1) := by rcases le_or_gt 0 n with hn | hn <;> nlinarith
  omega

private lemma int_tri_neg_nonneg (n : ℤ) : 0 ≤ n * (n - 1) / 2 := by
  have h : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with hn | hn <;> nlinarith
  omega

private lemma two_mul_int_tri_neg (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  obtain ⟨k, hk⟩ := (Int.even_mul_pred_self n).two_dvd
  omega

private lemma two_mul_int_tri_pos (n : ℤ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have h := two_mul_int_tri_neg (n + 1)
  rw [add_sub_cancel_right, mul_comm (n + 1) n] at h
  exact h

private lemma int_tri_pos_eq_add (n : ℤ) : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
  have h1 := two_mul_int_tri_pos n
  have h2 := two_mul_int_tri_neg n
  linarith

private lemma int_tri_neg_natCast (m : ℕ) :
    ((m : ℤ) * ((m : ℤ) - 1) / 2) = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Nat.cast_succ, add_sub_cancel_right, Nat.add_sub_cancel]
    norm_cast

private lemma int_tri_pos_natCast (m : ℕ) :
    ((m : ℤ) * ((m : ℤ) + 1) / 2) = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
  norm_cast

private lemma zpow_add_of_nonneg {K : Type*} [Field K] (x : K) {e₁ e₂ : ℤ}
    (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂) : x ^ (e₁ + e₂) = x ^ e₁ * x ^ e₂ := by
  lift e₁ to ℕ using h₁
  lift e₂ to ℕ using h₂
  norm_cast
  exact pow_add x e₁ e₂

private lemma zpow_natCast_mul_of_nonneg {K : Type*} [Field K] (x : K) (k : ℕ) {e : ℤ}
    (he : 0 ≤ e) : (x ^ k) ^ e = x ^ ((k : ℤ) * e) := by
  lift e to ℕ using he
  norm_cast
  exact (pow_mul x k e).symm

private lemma neg_zpow_of_nonneg {K : Type*} [Field K] (x : K) {e : ℤ} (he : 0 ≤ e) :
    (-x) ^ e = (-1 : K) ^ e * x ^ e := by
  lift e to ℕ using he
  rw [zpow_natCast, zpow_natCast, zpow_natCast, neg_pow]

private lemma norm_pow_lt_one_of_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma prod_one_add_pow_succ_le_exp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∏ k ∈ Finset.range m, (1 + r ^ (k + 1))) ≤ Real.exp (r / (1 - r)) := by
  calc (∏ k ∈ Finset.range m, (1 + r ^ (k + 1)))
      ≤ ∏ k ∈ Finset.range m, Real.exp (r ^ (k + 1)) := by
        gcongr with k _
        rw [add_comm]; exact Real.add_one_le_exp (r ^ (k + 1))
    _ = Real.exp (∑ k ∈ Finset.range m, r ^ (k + 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (r / (1 - r)) := by
        refine Real.exp_le_exp.mpr ?_
        have hs : Summable fun k : ℕ ↦ r ^ (k + 1) :=
          (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
        calc (∑ k ∈ Finset.range m, r ^ (k + 1))
            ≤ ∑' k : ℕ, r ^ (k + 1) :=
              hs.sum_le_tsum (Finset.range m) fun _ _ ↦ pow_nonneg hr0 _
          _ = r / (1 - r) := by
              simp_rw [pow_succ']
              rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

private lemma summable_pow_choose_two_mul_pow {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : 0 ≤ c) : Summable fun m : ℕ ↦ r ^ m.choose 2 * c ^ m := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have heul := QCalculus.summable_norm_euler_qPochhammerInf hnorm c
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (heul.mul_left (Real.exp (r / (1 - r))))
  have hpos := TauCeti.qPochhammer_pos hr1 hr0 hr1.le m
  have hne : ‖TauCeti.qPochhammer r r m‖ ≠ 0 := norm_ne_zero_iff.mpr hpos.ne'
  have hpoch : ‖TauCeti.qPochhammer r r m‖ ≤ Real.exp (r / (1 - r)) := by
    rw [TauCeti.qPochhammer_def, norm_prod]
    calc (∏ k ∈ Finset.range m, ‖1 - r * r ^ k‖)
        ≤ ∏ k ∈ Finset.range m, (1 + r ^ (k + 1)) := by
          gcongr with k _
          exact (norm_sub_le (1 : ℝ) (r * r ^ k)).trans
            (by rw [norm_one, ← pow_succ', Real.norm_of_nonneg (pow_nonneg hr0 _)])
      _ ≤ Real.exp (r / (1 - r)) := prod_one_add_pow_succ_le_exp hr0 hr1 m
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg hr0, Real.norm_of_nonneg hc]
  have hle := mul_le_mul_of_nonneg_right hpoch
    (div_nonneg (by positivity : 0 ≤ r ^ m.choose 2 * c ^ m)
      (norm_nonneg (TauCeti.qPochhammer r r m)))
  rwa [mul_div_cancel₀ _ hne] at hle

private lemma qPochhammer_five_mul {R : Type*} [CommRing R] (a q : R) (k : ℕ) :
    TauCeti.qPochhammer a q (5 * k) =
      TauCeti.qPochhammer a (q ^ 5) k * TauCeti.qPochhammer (a * q) (q ^ 5) k *
        TauCeti.qPochhammer (a * q ^ 2) (q ^ 5) k * TauCeti.qPochhammer (a * q ^ 3) (q ^ 5) k *
        TauCeti.qPochhammer (a * q ^ 4) (q ^ 5) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h5 : 5 * (k + 1) = ((((5 * k + 1) + 1) + 1) + 1) + 1 := by omega
    rw [h5, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, ← pow_mul, pow_succ q (5 * k + 3), pow_succ q (5 * k + 2),
      pow_succ q (5 * k + 1), pow_succ q (5 * k)]
    ring

private lemma qPochhammerInf_eq_mul_five {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q =
      TauCeti.qPochhammerInf a (q ^ 5) * TauCeti.qPochhammerInf (a * q) (q ^ 5) *
        TauCeti.qPochhammerInf (a * q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (a * q ^ 3) (q ^ 5) *
        TauCeti.qPochhammerInf (a * q ^ 4) (q ^ 5) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have h5_atTop : Filter.Tendsto (fun k : ℕ ↦ 5 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 5 h)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b (by decide)⟩
  exact tendsto_nhds_unique ((TauCeti.tendsto_qPochhammer hq a).comp h5_atTop)
    ((((((TauCeti.tendsto_qPochhammer hq5 a).mul (TauCeti.tendsto_qPochhammer hq5 (a * q))).mul
      (TauCeti.tendsto_qPochhammer hq5 (a * q ^ 2))).mul
      (TauCeti.tendsto_qPochhammer hq5 (a * q ^ 3))).mul
      (TauCeti.tendsto_qPochhammer hq5 (a * q ^ 4))).congr
        fun k ↦ (qPochhammer_five_mul a q k).symm)

private lemma qPochhammerInf_self_eq_mul_five {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) := by
  have h := qPochhammerInf_eq_mul_five q hq
  rwa [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring,
    show q * q ^ 3 = q ^ 4 by ring, show q * q ^ 4 = q ^ 5 by ring] at h

private lemma qPochhammerInf_first_five_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 5) ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) ≠ 0 ∧
      TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  exact ⟨TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq,
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one_of_pos hq two_pos),
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5
      (norm_pow_lt_one_of_pos hq (m := 3) (by decide)),
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5
      (norm_pow_lt_one_of_pos hq (m := 4) (by decide)),
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5⟩

private lemma tsum_int_eq_tsum_nat_add_neg_succ {𝕜 : Type*} [NormedField 𝕜] {f : ℤ → 𝕜}
    (hf₁ : Summable fun r : ℕ ↦ f r) (hf₂ : Summable fun r : ℕ ↦ f (-(r + 1 : ℤ))) :
    (∑' n : ℤ, f n) = ∑' r : ℕ, (f r + f (-(r + 1 : ℤ))) := by
  rw [(hf₁.hasSum.of_nat_of_neg_add_one hf₂.hasSum).tsum_eq, ← hf₁.tsum_add hf₂]

end PrivateHelpers

/-! ### 1. Analytic Ramanujan general theta function and specializations -/

section RamanujanGeneralThetaDefs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Ramanujan's analytic general theta function
$f(a, b) = \sum_{n \in \mathbb{Z}} a^{n(n + 1)/2} b^{n(n - 1)/2}$ over a normed field `𝕜`. Since
both triangular exponents $n(n + 1)/2$ and $n(n - 1)/2$ are nonnegative for all $n \in \mathbb{Z}$,
each summand is well-defined even at $a = 0$ or $b = 0$. -/
noncomputable def ramanujanF (a b : 𝕜) : 𝕜 :=
  ∑' n : ℤ, a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)

/-- Defining bilateral series expansion of `QSeries.ramanujanF`. -/
theorem ramanujanF_def (a b : 𝕜) :
    ramanujanF a b = ∑' n : ℤ, a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) :=
  rfl

/-- Symmetric parameter swap $f(a, b) = f(b, a)$ for `QSeries.ramanujanF`, obtained by reindexing
$n \mapsto -n$. -/
theorem ramanujanF_comm (a b : 𝕜) : ramanujanF a b = ramanujanF b a := by
  rw [ramanujanF_def, ramanujanF_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have h1 : (-n) * (-n + 1) = n * (n - 1) := by ring
  have h2 : (-n) * (-n - 1) = n * (n + 1) := by ring
  simp only [Equiv.neg_apply, h1, h2, mul_comm]

@[simp, grind =]
theorem ramanujanF_zero_left (b : 𝕜) : ramanujanF 0 b = 1 + b := by
  rw [ramanujanF_def, tsum_eq_sum (s := ({0, -1} : Finset ℤ))]
  · rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]
    norm_num
  · intro n hn
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hpos : 0 < n * (n + 1) / 2 := by
      have h2 : 2 ≤ n * (n + 1) := by
        rcases lt_or_gt_of_ne hn.1 with h | h
        · have : n ≤ -2 := by omega
          nlinarith
        · have : 1 ≤ n := by omega
          nlinarith
      omega
    rw [zero_zpow _ hpos.ne', zero_mul]

@[simp, grind =]
theorem ramanujanF_zero_right (a : 𝕜) : ramanujanF a 0 = 1 + a := by
  rw [ramanujanF_comm, ramanujanF_zero_left]

private lemma ramanujanF_nat_norm_eq (a b : 𝕜) (m : ℕ) :
    ‖a ^ ((m : ℤ) * ((m : ℤ) + 1) / 2) * b ^ ((m : ℤ) * ((m : ℤ) - 1) / 2)‖ =
      ‖a * b‖ ^ m.choose 2 * ‖a‖ ^ m := by
  have hexp : m * (m + 1) / 2 = m.choose 2 + m := by
    have h1 := int_tri_pos_eq_add (m : ℤ)
    rw [int_tri_pos_natCast, int_tri_neg_natCast, ← Nat.choose_two_right] at h1
    exact_mod_cast h1
  rw [int_tri_pos_natCast, int_tri_neg_natCast, ← Nat.choose_two_right, zpow_natCast, zpow_natCast,
    hexp, pow_add a, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_mul, mul_pow]
  ring

/-- Absolute summability of the bilateral series defining `QSeries.ramanujanF a b` whenever
$\lVert a b \rVert < 1$ in a normed field `𝕜`. -/
theorem summable_norm_ramanujanF {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    Summable fun n : ℤ ↦ ‖a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)‖ := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(summable_pow_choose_two_mul_pow (norm_nonneg _) hab (norm_nonneg a)).congr
      fun m ↦ (ramanujanF_nat_norm_eq a b m).symm,
    (summable_pow_choose_two_mul_pow (norm_nonneg _) hab (norm_nonneg b)).congr fun m ↦ ?_⟩
  have h1 : (-(m : ℤ)) * (-(m : ℤ) + 1) = (m : ℤ) * ((m : ℤ) - 1) := by ring
  have h2 : (-(m : ℤ)) * (-(m : ℤ) - 1) = (m : ℤ) * ((m : ℤ) + 1) := by ring
  rw [h1, h2, mul_comm (a ^ _), ramanujanF_nat_norm_eq b a m, mul_comm b a]

/-- Analytic Ramanujan theta series $\psi(q) = \sum_{n = 0}^\infty q^{n(n + 1)/2}$ over a normed
field `𝕜`. -/
noncomputable def ramanujanPsiAnalytic (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (n * (n + 1) / 2)

/-- Defining series expansion of `QSeries.ramanujanPsiAnalytic`. -/
theorem ramanujanPsiAnalytic_def (q : 𝕜) :
    ramanujanPsiAnalytic q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) :=
  rfl

@[simp, grind =]
theorem ramanujanPsiAnalytic_zero : ramanujanPsiAnalytic (0 : 𝕜) = 1 := by
  rw [ramanujanPsiAnalytic_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rcases n with _ | m
    · exact absurd rfl hn
    · exact zero_pow (Nat.div_pos (by nlinarith) two_pos).ne'

/-- Absolute summability of `QSeries.ramanujanPsiAnalytic q` for $\lVert q \rVert < 1$. -/
theorem summable_norm_ramanujanPsiAnalytic {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q ^ (n * (n + 1) / 2)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [norm_pow]
  refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  rcases n with _ | m
  · simp
  · nlinarith

/-- Pointwise identification of Euler's bilateral pentagonal series with
`QSeries.ramanujanF (-q) (-q ^ 2)` over any normed field `𝕜`. -/
theorem tsum_pentagonal_eq_ramanujanF (q : 𝕜) :
    (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n * (3 * n - 1) / 2)) = ramanujanF (-q) (-q ^ 2) := by
  rw [ramanujanF_def]
  refine tsum_congr fun n ↦ ?_
  have he1 := int_tri_pos_nonneg n
  have he2 := int_tri_neg_nonneg n
  have hsign : (-1 : 𝕜) ^ (n * (n + 1) / 2) * (-1 : 𝕜) ^ (n * (n - 1) / 2) = (-1 : 𝕜) ^ n := by
    rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), int_tri_pos_eq_add n,
      show n * (n - 1) / 2 + n + n * (n - 1) / 2 = 2 * (n * (n - 1) / 2) + n by ring,
      zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow,
      one_mul]
  have hexp : n * (n + 1) / 2 + 2 * (n * (n - 1) / 2) = n * (3 * n - 1) / 2 := by
    have h1 := two_mul_int_tri_pos n
    have h2 := two_mul_int_tri_neg n
    have h3 : 2 * (n * (3 * n - 1) / 2) = n * (3 * n - 1) := by
      have hdvd : 2 ∣ n * (3 * n - 1) := by
        obtain ⟨k, hk⟩ := (Int.even_mul_pred_self n).two_dvd
        exact ⟨k + n ^ 2, by linear_combination hk⟩
      obtain ⟨m, hm⟩ := hdvd
      omega
    linarith
  rw [neg_zpow_of_nonneg q he1, neg_zpow_of_nonneg (q ^ 2) he2,
    zpow_natCast_mul_of_nonneg q 2 he2]
  calc (-1 : 𝕜) ^ n * q ^ (n * (3 * n - 1) / 2)
      = ((-1 : 𝕜) ^ (n * (n + 1) / 2) * (-1 : 𝕜) ^ (n * (n - 1) / 2)) *
          (q ^ (n * (n + 1) / 2) * q ^ ((2 : ℕ) * (n * (n - 1) / 2))) := by
        rw [hsign, Nat.cast_ofNat, ← zpow_add_of_nonneg q he1 (by positivity), hexp]
    _ = (-1 : 𝕜) ^ (n * (n + 1) / 2) * q ^ (n * (n + 1) / 2) *
          ((-1 : 𝕜) ^ (n * (n - 1) / 2) * q ^ ((2 : ℕ) * (n * (n - 1) / 2))) := by ring

end RamanujanGeneralThetaDefs

section RamanujanGeneralThetaComplete

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Summability of the bilateral series defining `QSeries.ramanujanF a b` for
$\lVert a b \rVert < 1$ over a complete normed field `𝕜`. -/
theorem summable_ramanujanF {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    Summable fun n : ℤ ↦ a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) :=
  (summable_norm_ramanujanF hab).of_norm

/-- `HasSum` evaluation of `QSeries.ramanujanF a b` for $\lVert a b \rVert < 1$ over a complete
normed field `𝕜`. -/
theorem hasSum_ramanujanF {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    HasSum (fun n : ℤ ↦ a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)) (ramanujanF a b) :=
  (summable_ramanujanF hab).hasSum

/-- **Jacobi triple product in Ramanujan's symmetric form**: for $\lVert a b \rVert < 1$ in a
complete normed field `𝕜`,
$f(a, b) = (-a; a b)_\infty (-b; a b)_\infty (a b; a b)_\infty$. -/
theorem ramanujanF_eq_qPochhammerInf {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    ramanujanF a b =
      TauCeti.qPochhammerInf (-a) (a * b) * TauCeti.qPochhammerInf (-b) (a * b) *
        TauCeti.qPochhammerInf (a * b) (a * b) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · rw [ramanujanF_def]
      have hjtp := QCalculus.tsum_jacobi_triple_product_pos hab ha
      rw [show -(a * b) / a = -b by field_simp [ha]] at hjtp
      have hterm : (∑' n : ℤ, a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)) =
          ∑' n : ℤ, (a * b) ^ (n * (n - 1) / 2) * a ^ n := by
        refine tsum_congr fun n ↦ ?_
        rw [mul_zpow, int_tri_pos_eq_add n, zpow_add₀ ha]
        ring
      rw [hterm, hjtp]
      ring

/-- Nonvanishing criterion for `QSeries.ramanujanF a b` when $\lVert a b \rVert < 1$ and no factor
$1 + a (a b)^k$ or $1 + b (a b)^k$ vanishes. -/
theorem ramanujanF_ne_zero {a b : 𝕜} (hab : ‖a * b‖ < 1)
    (ha : ∀ k : ℕ, 1 + a * (a * b) ^ k ≠ 0) (hb : ∀ k : ℕ, 1 + b * (a * b) ^ k ≠ 0) :
    ramanujanF a b ≠ 0 := by
  rw [ramanujanF_eq_qPochhammerInf hab]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hab hab)
  · refine TauCeti.qPochhammerInf_ne_zero hab fun k hk ↦ ha k ?_
    linear_combination -hk
  · refine TauCeti.qPochhammerInf_ne_zero hab fun k hk ↦ hb k ?_
    linear_combination -hk

/-- Convenience nonvanishing criterion: if $\lVert a \rVert < 1$ and $\lVert b \rVert < 1$ in a
complete normed field `𝕜`, then `QSeries.ramanujanF a b ≠ 0`. -/
theorem ramanujanF_ne_zero_of_norm_lt_one {a b : 𝕜} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ramanujanF a b ≠ 0 := by
  have hab : ‖a * b‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg a) hb.le).trans_lt ha
  rw [ramanujanF_eq_qPochhammerInf hab]
  exact mul_ne_zero
    (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hab (by rwa [norm_neg]))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hab (by rwa [norm_neg])))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hab hab)

/-- Summability of `QSeries.ramanujanPsiAnalytic q` for $\lVert q \rVert < 1$ in a complete normed
field `𝕜`. -/
theorem summable_ramanujanPsiAnalytic {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (n * (n + 1) / 2) :=
  (summable_norm_ramanujanPsiAnalytic hq).of_norm

/-- `HasSum` evaluation of `QSeries.ramanujanPsiAnalytic q` for $\lVert q \rVert < 1$ in a complete
normed field `𝕜`. -/
theorem hasSum_ramanujanPsiAnalytic {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (n * (n + 1) / 2)) (ramanujanPsiAnalytic q) :=
  (summable_ramanujanPsiAnalytic hq).hasSum

/-- Specialization $\psi(q) = f(q, q^3)$ relating `QSeries.ramanujanPsiAnalytic` and
`QSeries.ramanujanF` for $\lVert q \rVert < 1$. -/
theorem ramanujanPsiAnalytic_eq_ramanujanF {q : 𝕜} (hq : ‖q‖ < 1) :
    ramanujanPsiAnalytic q = ramanujanF q (q ^ 3) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
  have hq4 : ‖q * q ^ 3‖ < 1 := by
    rw [show q * q ^ 3 = q ^ 4 by ring]
    exact norm_pow_lt_one_of_pos hq (by decide)
  rw [ramanujanPsiAnalytic_def, tsum_pow_tri_eq_qPochhammerInf hq, ramanujanF_eq_qPochhammerInf hq4,
    show q * q ^ 3 = q ^ 4 by ring]
  have hev_odd : TauCeti.qPochhammerInf (-q) (q ^ 2) =
      TauCeti.qPochhammerInf (-q) (q ^ 4) * TauCeti.qPochhammerInf (-q ^ 3) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show -q * q ^ 2 = -q ^ 3 by ring] using
      QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq2
  have hsq4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    have h := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
  have hev2 : TauCeti.qPochhammerInf (-q) q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    simpa [show -q * q = -q ^ 2 by ring] using QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [hsq4, hev2, hev_odd]
  ring

/-- Quotient product formula $\psi(q) = (q^2; q^2)_\infty / (q; q^2)_\infty$ for
`QSeries.ramanujanPsiAnalytic` when $\lVert q \rVert < 1$. -/
theorem ramanujanPsiAnalytic_eq_div_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    ramanujanPsiAnalytic q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
  have hne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  rw [ramanujanPsiAnalytic_def, tsum_pow_tri_eq_qPochhammerInf hq, eq_div_iff hne]
  calc TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf q (q ^ 2)
      = (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
          TauCeti.qPochhammerInf (-q) q := by ring
    _ = TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q := by
        rw [qPochhammerInf_odd_mul_even hq]
    _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := (QCalculus.qPochhammerInf_sq_eq_mul_neg q hq).symm

/-- Euler's pentagonal specialization $f(-q, -q^2) = (q; q)_\infty$ for $\lVert q \rVert < 1$ in a
complete normed field `𝕜`. -/
theorem ramanujanF_neg_self_sq_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    ramanujanF (-q) (-q ^ 2) = TauCeti.qPochhammerInf q q := by
  rw [← tsum_pentagonal_eq_ramanujanF, QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]

/-! ### 2. Ramanujan's Entry 30 identities -/

/-- **Ramanujan's Entry 30(ii)**: for $\lVert a b \rVert < 1$ in a complete normed field `𝕜`,
$f(a, a b^2) f(b, a^2 b) = f(a, b) \psi(a b)$. -/
theorem ramanujanF_mul_ramanujanF_eq_mul_psi {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    ramanujanF a (a * b ^ 2) * ramanujanF b (a ^ 2 * b) =
      ramanujanF a b * ramanujanPsiAnalytic (a * b) := by
  set q := a * b
  have h1 : ‖a * (a * b ^ 2)‖ < 1 := by
    rw [show a * (a * b ^ 2) = q ^ 2 by dsimp [q]; ring]
    exact norm_pow_lt_one_of_pos hab two_pos
  have h2 : ‖b * (a ^ 2 * b)‖ < 1 := by
    rw [show b * (a ^ 2 * b) = q ^ 2 by dsimp [q]; ring]
    exact norm_pow_lt_one_of_pos hab two_pos
  rw [ramanujanF_eq_qPochhammerInf h1, ramanujanF_eq_qPochhammerInf h2,
    ramanujanF_eq_qPochhammerInf hab, ramanujanPsiAnalytic_def, tsum_pow_tri_eq_qPochhammerInf hab,
    show a * (a * b ^ 2) = q ^ 2 by dsimp [q]; ring,
    show b * (a ^ 2 * b) = q ^ 2 by dsimp [q]; ring,
    show -(a * b ^ 2) = -b * q by dsimp [q]; ring,
    show -(a ^ 2 * b) = -a * q by dsimp [q]; ring]
  have hea := QCalculus.qPochhammerInf_eq_mul_even_odd (-a) hab
  have heb := QCalculus.qPochhammerInf_eq_mul_even_odd (-b) hab
  have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg q hab
  calc (TauCeti.qPochhammerInf (-a) (q ^ 2) * TauCeti.qPochhammerInf (-b * q) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
        (TauCeti.qPochhammerInf (-b) (q ^ 2) * TauCeti.qPochhammerInf (-a * q) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))
      = (TauCeti.qPochhammerInf (-a) (q ^ 2) * TauCeti.qPochhammerInf (-a * q) (q ^ 2)) *
          (TauCeti.qPochhammerInf (-b) (q ^ 2) * TauCeti.qPochhammerInf (-b * q) (q ^ 2)) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by ring
    _ = TauCeti.qPochhammerInf (-a) q * TauCeti.qPochhammerInf (-b) q *
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by rw [← hea, ← heb, ← hsq]
    _ = (TauCeti.qPochhammerInf (-a) q * TauCeti.qPochhammerInf (-b) q *
          TauCeti.qPochhammerInf q q) *
          (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by ring

omit [CompleteSpace 𝕜] in
private lemma ramanujanF_neg_term_eq (a b : 𝕜) (n : ℤ) :
    (-a) ^ (n * (n + 1) / 2) * (-b) ^ (n * (n - 1) / 2) =
      (-1 : 𝕜) ^ n * (a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)) := by
  rw [neg_zpow_of_nonneg a (int_tri_pos_nonneg n), neg_zpow_of_nonneg b (int_tri_neg_nonneg n)]
  have hsign : (-1 : 𝕜) ^ (n * (n + 1) / 2) * (-1 : 𝕜) ^ (n * (n - 1) / 2) = (-1 : 𝕜) ^ n := by
    rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), int_tri_pos_eq_add n,
      show n * (n - 1) / 2 + n + n * (n - 1) / 2 = 2 * (n * (n - 1) / 2) + n by ring,
      zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow,
      one_mul]
  calc (-1 : 𝕜) ^ (n * (n + 1) / 2) * a ^ (n * (n + 1) / 2) *
        ((-1 : 𝕜) ^ (n * (n - 1) / 2) * b ^ (n * (n - 1) / 2))
      = ((-1 : 𝕜) ^ (n * (n + 1) / 2) * (-1 : 𝕜) ^ (n * (n - 1) / 2)) *
          (a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)) := by ring
    _ = _ := by rw [hsign]

omit [CompleteSpace 𝕜] in
private lemma ramanujanF_even_term_eq (a b : 𝕜) (m : ℤ) :
    a ^ ((2 * m) * (2 * m + 1) / 2) * b ^ ((2 * m) * (2 * m - 1) / 2) =
      (a ^ 3 * b) ^ (m * (m + 1) / 2) * (a * b ^ 3) ^ (m * (m - 1) / 2) := by
  have hp := int_tri_pos_nonneg m
  have hn := int_tri_neg_nonneg m
  have hea : (3 : ℤ) * (m * (m + 1) / 2) + m * (m - 1) / 2 = (2 * m) * (2 * m + 1) / 2 := by
    have h1 := two_mul_int_tri_pos m
    have h2 := two_mul_int_tri_neg m
    have h3 := two_mul_int_tri_pos (2 * m)
    nlinarith
  have heb : m * (m + 1) / 2 + (3 : ℤ) * (m * (m - 1) / 2) = (2 * m) * (2 * m - 1) / 2 := by
    have h1 := two_mul_int_tri_pos m
    have h2 := two_mul_int_tri_neg m
    have h3 := two_mul_int_tri_neg (2 * m)
    nlinarith
  rw [mul_zpow, mul_zpow, zpow_natCast_mul_of_nonneg a 3 hp, zpow_natCast_mul_of_nonneg b 3 hn,
    Nat.cast_ofNat]
  calc a ^ ((2 * m) * (2 * m + 1) / 2) * b ^ ((2 * m) * (2 * m - 1) / 2)
      = (a ^ (3 * (m * (m + 1) / 2)) * a ^ (m * (m - 1) / 2)) *
          (b ^ (m * (m + 1) / 2) * b ^ (3 * (m * (m - 1) / 2))) := by
        rw [← zpow_add_of_nonneg a (by positivity) hn, ← zpow_add_of_nonneg b hp (by positivity),
          hea, heb]
    _ = _ := by ring

omit [CompleteSpace 𝕜] in
private lemma ramanujanF_odd_term_eq {a : 𝕜} (ha : a ≠ 0) (b : 𝕜) (m : ℤ) :
    a ^ ((1 - 2 * m) * (1 - 2 * m + 1) / 2) * b ^ ((1 - 2 * m) * (1 - 2 * m - 1) / 2) =
      a * ((b / a) ^ (m * (m + 1) / 2) * (a ^ 5 * b ^ 3) ^ (m * (m - 1) / 2)) := by
  have hp := int_tri_pos_nonneg m
  have hn := int_tri_neg_nonneg m
  have hea : 1 + -(m * (m + 1) / 2) + 5 * (m * (m - 1) / 2) =
      (1 - 2 * m) * (1 - 2 * m + 1) / 2 := by
    have h1 := two_mul_int_tri_pos m
    have h2 := two_mul_int_tri_neg m
    have h3 := two_mul_int_tri_pos (1 - 2 * m)
    nlinarith
  have heb : m * (m + 1) / 2 + 3 * (m * (m - 1) / 2) =
      (1 - 2 * m) * (1 - 2 * m - 1) / 2 := by
    have h1 := two_mul_int_tri_pos m
    have h2 := two_mul_int_tri_neg m
    have h3 := two_mul_int_tri_neg (1 - 2 * m)
    nlinarith
  rw [div_zpow, div_eq_mul_inv, ← zpow_neg, mul_zpow, zpow_natCast_mul_of_nonneg a 5 hn,
    zpow_natCast_mul_of_nonneg b 3 hn, Nat.cast_ofNat, Nat.cast_ofNat]
  calc a ^ ((1 - 2 * m) * (1 - 2 * m + 1) / 2) * b ^ ((1 - 2 * m) * (1 - 2 * m - 1) / 2)
      = (a ^ (1 : ℤ) * a ^ (-(m * (m + 1) / 2)) * a ^ (5 * (m * (m - 1) / 2))) *
          (b ^ (m * (m + 1) / 2) * b ^ (3 * (m * (m - 1) / 2))) := by
        rw [← zpow_add₀ ha, ← zpow_add₀ ha, ← zpow_add_of_nonneg b hp (by positivity), hea, heb]
    _ = _ := by rw [zpow_one]; ring

omit [CompleteSpace 𝕜] in
private lemma tsum_ramanujanF_even {a b : 𝕜} :
    (∑' n : ℤ, if n % 2 = 0 then a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) else 0) =
      ramanujanF (a ^ 3 * b) (a * b ^ 3) := by
  have hinj : Function.Injective (fun m : ℤ ↦ 2 * m) := fun _ _ h ↦ by dsimp at h; omega
  have hrew := hinj.tsum_eq
    (f := fun n : ℤ ↦ if n % 2 = 0 then a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) else 0)
    fun n hn ↦ ⟨n / 2, by
      by_cases hmod : n % 2 = 0
      · dsimp; omega
      · exact (hn (ite_eq_right_iff.mpr fun h ↦ (hmod h).elim)).elim⟩
  rw [← hrew, ramanujanF_def]
  refine tsum_congr fun m ↦ ?_
  simp only [Int.mul_emod_right, ↓reduceIte, ramanujanF_even_term_eq a b m]

omit [CompleteSpace 𝕜] in
private lemma tsum_ramanujanF_odd {a b : 𝕜} (ha : a ≠ 0) :
    (∑' n : ℤ, if n % 2 = 0 then 0 else a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)) =
      a * ramanujanF (b / a) (a ^ 5 * b ^ 3) := by
  have hinj : Function.Injective (fun m : ℤ ↦ 1 - 2 * m) := fun _ _ h ↦ by dsimp at h; omega
  have hrew := hinj.tsum_eq
    (f := fun n : ℤ ↦ if n % 2 = 0 then 0 else a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2))
    fun n hn ↦ ⟨(1 - n) / 2, by
      rcases Int.emod_two_eq_zero_or_one n with h0 | h1
      · exact (hn (ite_eq_left_iff.mpr fun h ↦ (h h0).elim)).elim
      · dsimp; omega⟩
  rw [← hrew, ramanujanF_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [ite_eq_right_iff.mpr (by omega), ramanujanF_odd_term_eq ha b m]

private lemma ramanujanF_parity_split {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    let gEven : ℤ → 𝕜 := fun n ↦
      if n % 2 = 0 then a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2) else 0
    let gOdd : ℤ → 𝕜 := fun n ↦
      if n % 2 = 0 then 0 else a ^ (n * (n + 1) / 2) * b ^ (n * (n - 1) / 2)
    ramanujanF a b = (∑' n : ℤ, gEven n) + (∑' n : ℤ, gOdd n) ∧
      ramanujanF (-a) (-b) = (∑' n : ℤ, gEven n) - (∑' n : ℤ, gOdd n) := by
  intro gEven gOdd
  have hnorm := summable_norm_ramanujanF hab
  have hsE : Summable gEven := Summable.of_norm_bounded hnorm fun n ↦ by
    dsimp only [gEven]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hsO : Summable gOdd := Summable.of_norm_bounded hnorm fun n ↦ by
    dsimp only [gOdd]
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · rw [← hsE.tsum_add hsO, ramanujanF_def]
    exact tsum_congr fun n ↦ by dsimp [gEven, gOdd]; split_ifs <;> simp
  · rw [← hsE.tsum_sub hsO, ramanujanF_def]
    refine tsum_congr fun n ↦ ?_
    rw [ramanujanF_neg_term_eq]
    dsimp [gEven, gOdd]
    rcases Int.emod_two_eq_zero_or_one n with h0 | h1
    · have hk : n = 2 * (n / 2) := by omega
      have hsign : (-1 : 𝕜) ^ n = 1 := by
        rw [hk, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
      simp [h0, hsign]
    · have hk : n = 2 * (n / 2) + 1 := by omega
      have hsign : (-1 : 𝕜) ^ n = -1 := by
        rw [hk, zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), zpow_mul, zpow_two, neg_mul_neg, one_mul,
          one_zpow, zpow_one, one_mul]
      simp [h1, hsign]

/-- **Ramanujan's Entry 30(iii) (even part)**: for $\lVert a b \rVert < 1$ in a complete normed
field `𝕜`, $f(a, b) + f(-a, -b) = 2 f(a^3 b, a b^3)$. -/
theorem ramanujanF_add_neg {a b : 𝕜} (hab : ‖a * b‖ < 1) :
    ramanujanF a b + ramanujanF (-a) (-b) = 2 * ramanujanF (a ^ 3 * b) (a * b ^ 3) := by
  obtain ⟨hpos, hneg⟩ := ramanujanF_parity_split hab
  rw [hpos, hneg, ← tsum_ramanujanF_even]
  ring

/-- **Ramanujan's Entry 30(iii) (odd part)**: for $\lVert a b \rVert < 1$ and $a \ne 0$ in a
complete normed field `𝕜`, $f(a, b) - f(-a, -b) = 2 a f(b / a, a^5 b^3)$. -/
theorem ramanujanF_sub_neg {a b : 𝕜} (hab : ‖a * b‖ < 1) (ha : a ≠ 0) :
    ramanujanF a b - ramanujanF (-a) (-b) = 2 * a * ramanujanF (b / a) (a ^ 5 * b ^ 3) := by
  obtain ⟨hpos, hneg⟩ := ramanujanF_parity_split hab
  rw [hpos, hneg, mul_assoc 2 a, ← tsum_ramanujanF_odd ha]
  ring

/-- **Ramanujan's Entry 30(iv)**: for $\lVert a b \rVert < 1$ and $a \ne 0$ in a complete normed
field `𝕜`, $f(-a, -b) = f(a^3 b, a b^3) - a f(b / a, a^5 b^3)$. -/
theorem ramanujanF_neg_eq_sub {a b : 𝕜} (hab : ‖a * b‖ < 1) (ha : a ≠ 0) :
    ramanujanF (-a) (-b) =
      ramanujanF (a ^ 3 * b) (a * b ^ 3) - a * ramanujanF (b / a) (a ^ 5 * b ^ 3) := by
  obtain ⟨_, hneg⟩ := ramanujanF_parity_split hab
  rw [hneg, tsum_ramanujanF_even, tsum_ramanujanF_odd ha]

/-! ### 3. Rogers--Ramanujan identities and generalized continued fraction -/

/-- **First Rogers--Ramanujan identity**: for $\lVert q \rVert < 1$ in a complete normed field `𝕜`,
$\sum_{n = 0}^\infty \frac{q^{n^2}}{(q; q)_n} = \frac{1}{(q; q^5)_\infty (q^4; q^5)_\infty}$. -/
theorem tsum_rogers_ramanujan_first {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n ^ 2) / TauCeti.qPochhammer q q n) =
      (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹ := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rw [zero_pow (pow_ne_zero 2 hn), zero_div]
  · have hqinf : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hq_ne : ∀ m : ℕ, TauCeti.qPochhammer q q m ≠ 0 :=
      QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqinf
    have haq : TauCeti.qPochhammerInf ((1 : 𝕜) * q) q ≠ 0 := by rwa [one_mul]
    have hα : Summable fun r : ℕ ↦
        ‖QCalculus.eulerPentagonalAlpha q r‖ * ‖(1 : 𝕜)‖ ^ r * ‖q‖ ^ (r ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
      have hr2 : ‖q‖ ^ (r ^ 2) ≤ ‖q‖ ^ r :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      have hαb : ‖QCalculus.eulerPentagonalAlpha q r‖ ≤ 2 := by
        cases r with
        | zero => simp
        | succ m =>
          rw [QCalculus.eulerPentagonalAlpha_succ, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
            one_pow, one_mul, norm_pow]
          have h1 : ‖q‖ ^ ((m + 1) * (3 * (m + 1) - 1) / 2) ≤ 1 :=
            pow_le_one₀ (norm_nonneg q) hq.le
          have h2 : ‖1 + q ^ (m + 1)‖ ≤ 2 :=
            (norm_add_le 1 (q ^ (m + 1))).trans (by
              rw [norm_one, norm_pow]
              linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := m + 1)])
          nlinarith [norm_nonneg (1 + q ^ (m + 1))]
      rw [norm_one, one_pow, mul_one]
      exact mul_le_mul hαb hr2 (by positivity) (by positivity)
    have hwb := QCalculus.tsum_weak_bailey_lemma (QCalculus.isBaileyPair_eulerPentagonal hq_ne)
      hq haq hα
    have hlhs : (∑' n : ℕ, q ^ (n ^ 2) / TauCeti.qPochhammer q q n) =
        ∑' n : ℕ, (1 : 𝕜) ^ n * q ^ (n ^ 2) * QCalculus.eulerPentagonalBeta q n :=
      tsum_congr fun n ↦ by rw [QCalculus.eulerPentagonalBeta_def, one_pow, one_mul, div_eq_mul_inv]
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
    have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    let jTerm : ℤ → 𝕜 := fun n ↦ (-1 : 𝕜) ^ n * (q ^ 5) ^ (n * (n - 1) / 2) * (q ^ 2) ^ n
    have hj_sum : Summable jTerm :=
      (QCalculus.summable_norm_jacobi_triple_product hq5 hq2_ne).of_norm
    have hj_pos : Summable fun r : ℕ ↦ jTerm (r + 1) :=
      (hj_sum.comp_injective Nat.cast_injective).comp_injective Nat.succ_injective
    have hj_neg : Summable fun r : ℕ ↦ jTerm (-(r + 1 : ℤ)) :=
      hj_sum.comp_injective fun _ _ h ↦ by omega
    have hrhs_eq : (∑' r : ℕ, (1 : 𝕜) ^ r * q ^ (r ^ 2) * QCalculus.eulerPentagonalAlpha q r) =
        ∑' n : ℤ, jTerm n := by
      have hα_sum : Summable fun r : ℕ ↦
          (1 : 𝕜) ^ r * q ^ (r ^ 2) * QCalculus.eulerPentagonalAlpha q r :=
        QCalculus.summable_weak_bailey_lemma_rhs hα
      rw [hα_sum.tsum_eq_zero_add, tsum_of_add_one_of_neg_add_one hj_pos hj_neg,
        add_comm _ (jTerm 0), add_assoc, ← hj_pos.tsum_add hj_neg]
      have h0 : (1 : 𝕜) ^ 0 * q ^ (0 ^ 2) * QCalculus.eulerPentagonalAlpha q 0 = jTerm 0 := by
        simp [jTerm]
      rw [h0]
      congr 1
      refine tsum_congr fun r ↦ ?_
      dsimp only [jTerm]
      rw [QCalculus.eulerPentagonalAlpha_succ, one_pow, one_mul]
      have h2 : 2 * ((r + 1) * (3 * (r + 1) - 1) / 2) = (r + 1) * (3 * r + 2) := by
        have hdvd : 2 ∣ (r + 1) * (3 * r + 2) := by
          rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩
          · exact ⟨(k + 1) * (6 * k + 5), by ring⟩
        rw [show 3 * (r + 1) - 1 = 3 * r + 2 by omega]
        exact Nat.mul_div_cancel' hdvd
      have he_pos : 5 * (((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - 1) / 2) +
          2 * ((r + 1 : ℕ) : ℤ) =
          (((r + 1) ^ 2 + (r + 1) * (3 * (r + 1) - 1) / 2 : ℕ) : ℤ) := by
        have ht := two_mul_int_tri_neg ((r + 1 : ℕ) : ℤ)
        zify at h2
        push_cast at ht ⊢
        nlinarith
      have he_neg : 5 * ((-(r + 1 : ℤ)) * (-(r + 1 : ℤ) - 1) / 2) + 2 * (-(r + 1 : ℤ)) =
          (((r + 1) ^ 2 + (r + 1) * (3 * (r + 1) - 1) / 2 + (r + 1) : ℕ) : ℤ) := by
        have ht := two_mul_int_tri_neg (-(r + 1 : ℤ))
        zify at h2
        push_cast
        nlinarith
      have ht1 : (-1 : 𝕜) ^ ((r : ℤ) + 1) * (q ^ 5) ^ (((r : ℤ) + 1) * ((r : ℤ) + 1 - 1) / 2) *
          (q ^ 2) ^ ((r : ℤ) + 1) =
          (-1 : 𝕜) ^ (r + 1) * q ^ ((r + 1) ^ 2 + (r + 1) * (3 * (r + 1) - 1) / 2) := by
        rw [← Nat.cast_succ, zpow_natCast (-1 : 𝕜), mul_assoc, ← zpow_natCast q 5,
          ← zpow_natCast q 2, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat,
          Nat.cast_ofNat, he_pos, zpow_natCast]
      have ht2 : (-1 : 𝕜) ^ (-(r + 1 : ℤ)) *
          (q ^ 5) ^ ((-(r + 1 : ℤ)) * (-(r + 1 : ℤ) - 1) / 2) * (q ^ 2) ^ (-(r + 1 : ℤ)) =
          (-1 : 𝕜) ^ (r + 1) *
            q ^ ((r + 1) ^ 2 + (r + 1) * (3 * (r + 1) - 1) / 2 + (r + 1)) := by
        have hs_neg : (-1 : 𝕜) ^ (-(r + 1 : ℤ)) = (-1 : 𝕜) ^ (r + 1) := by
          rw [zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, inv_neg, inv_one]
        rw [hs_neg, mul_assoc, ← zpow_natCast q 5, ← zpow_natCast q 2, ← zpow_mul, ← zpow_mul,
          ← zpow_add₀ hq0, Nat.cast_ofNat, Nat.cast_ofNat, he_neg, zpow_natCast]
      rw [ht1, ht2, pow_add q ((r + 1) ^ 2 + (r + 1) * (3 * (r + 1) - 1) / 2),
        pow_add q ((r + 1) ^ 2)]
      ring
    have hjtp := QCalculus.tsum_jacobi_triple_product hq5 hq2_ne
    rw [show q ^ 5 / q ^ 2 = q ^ 3 by field_simp [hq0]] at hjtp
    obtain ⟨hne1, hne2, hne3, hne4, hne5⟩ := qPochhammerInf_first_five_ne_zero hq
    rw [hlhs, hwb, one_mul, hrhs_eq, hjtp, qPochhammerInf_self_eq_mul_five hq]
    field_simp [hne1, hne2, hne3, hne4, hne5]

/-- **Second Rogers--Ramanujan identity**: for $\lVert q \rVert < 1$ in a complete normed field `𝕜`,
$\sum_{n = 0}^\infty \frac{q^{n^2 + n}}{(q; q)_n} =
\frac{1}{(q^2; q^5)_\infty (q^3; q^5)_\infty}$. -/
theorem tsum_rogers_ramanujan_second {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹ := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      have hpos : n ^ 2 + n ≠ 0 := by positivity
      rw [zero_pow hpos, zero_div]
  · have hqinf : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hq_ne : ∀ m : ℕ, TauCeti.qPochhammer q q m ≠ 0 :=
      QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqinf
    have h1q : 1 - q ≠ 0 := by simpa using hq_ne 1
    have haq : TauCeti.qPochhammerInf (q * q) q ≠ 0 := by
      rw [← sq]
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_pow_lt_one_of_pos hq two_pos)
    have hα : Summable fun r : ℕ ↦
        ‖QCalculus.slaterPentagonalAlpha q r‖ * ‖q‖ ^ r * ‖q‖ ^ (r ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 / ‖1 - q‖))
      have hr2 : ‖q‖ ^ (r ^ 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      have hαb : ‖QCalculus.slaterPentagonalAlpha q r‖ ≤ 2 / ‖1 - q‖ := by
        rw [QCalculus.slaterPentagonalAlpha_def, norm_div, norm_mul, norm_mul, norm_pow, norm_neg,
          norm_one, one_pow, one_mul, norm_pow]
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
        have h1 : ‖q‖ ^ (r * (3 * r + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        have h2 : ‖1 - q ^ (2 * r + 1)‖ ≤ 2 :=
          (norm_sub_le 1 (q ^ (2 * r + 1))).trans (by
            rw [norm_one, norm_pow]
            linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * r + 1)])
        nlinarith [norm_nonneg (1 - q ^ (2 * r + 1))]
      calc ‖QCalculus.slaterPentagonalAlpha q r‖ * ‖q‖ ^ r * ‖q‖ ^ (r ^ 2)
          ≤ (2 / ‖1 - q‖) * ‖q‖ ^ r * 1 := by gcongr
        _ = (2 / ‖1 - q‖) * ‖q‖ ^ r := mul_one _
    have hwb := QCalculus.tsum_weak_bailey_lemma (QCalculus.isBaileyPair_slaterPentagonal hq_ne)
      hq haq hα
    have hlhs : (∑' n : ℕ, q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n) =
        ∑' n : ℕ, q ^ n * q ^ (n ^ 2) * QCalculus.slaterPentagonalBeta q n :=
      tsum_congr fun n ↦ by
        rw [QCalculus.slaterPentagonalBeta_def, pow_add, mul_comm (q ^ (n ^ 2)), div_eq_mul_inv]
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
    have hq4_ne : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
    let jTerm : ℤ → 𝕜 := fun n ↦ (-1 : 𝕜) ^ n * (q ^ 5) ^ (n * (n - 1) / 2) * (q ^ 4) ^ n
    have hj_sum : Summable jTerm :=
      (QCalculus.summable_norm_jacobi_triple_product hq5 hq4_ne).of_norm
    have hj_nat : Summable fun r : ℕ ↦ jTerm r := hj_sum.comp_injective Nat.cast_injective
    have hj_neg : Summable fun r : ℕ ↦ jTerm (-(r + 1 : ℤ)) :=
      hj_sum.comp_injective fun _ _ h ↦ by omega
    have hrhs_eq : (∑' r : ℕ, q ^ r * q ^ (r ^ 2) * QCalculus.slaterPentagonalAlpha q r) =
        (1 - q)⁻¹ * ∑' n : ℤ, jTerm n := by
      rw [tsum_int_eq_tsum_nat_add_neg_succ hj_nat hj_neg, ← tsum_mul_left]
      refine tsum_congr fun r ↦ ?_
      dsimp only [jTerm]
      rw [QCalculus.slaterPentagonalAlpha_def]
      have h2 : 2 * (r * (3 * r + 1) / 2) = r * (3 * r + 1) := by
        have hdvd : 2 ∣ r * (3 * r + 1) := by
          rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k * (6 * k + 1), by ring⟩
          · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
        exact Nat.mul_div_cancel' hdvd
      have he_pos : 5 * ((r : ℤ) * ((r : ℤ) - 1) / 2) + 4 * (r : ℤ) =
          ((r + r ^ 2 + r * (3 * r + 1) / 2 : ℕ) : ℤ) := by
        have ht := two_mul_int_tri_neg (r : ℤ)
        zify at h2
        push_cast
        nlinarith
      have he_neg : 5 * ((-(r + 1 : ℤ)) * (-(r + 1 : ℤ) - 1) / 2) + 4 * (-(r + 1 : ℤ)) =
          ((r + r ^ 2 + r * (3 * r + 1) / 2 + (2 * r + 1) : ℕ) : ℤ) := by
        have ht := two_mul_int_tri_neg (-(r + 1 : ℤ))
        zify at h2
        push_cast
        nlinarith
      have ht1 : (-1 : 𝕜) ^ (r : ℤ) * (q ^ 5) ^ ((r : ℤ) * ((r : ℤ) - 1) / 2) *
          (q ^ 4) ^ (r : ℤ) = (-1 : 𝕜) ^ r * q ^ (r + r ^ 2 + r * (3 * r + 1) / 2) := by
        rw [zpow_natCast (-1 : 𝕜) r, mul_assoc, ← zpow_natCast q 5, ← zpow_natCast q 4,
          ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat, Nat.cast_ofNat, he_pos,
          zpow_natCast]
      have ht2 : (-1 : 𝕜) ^ (-(r + 1 : ℤ)) *
          (q ^ 5) ^ ((-(r + 1 : ℤ)) * (-(r + 1 : ℤ) - 1) / 2) * (q ^ 4) ^ (-(r + 1 : ℤ)) =
          (-1 : 𝕜) ^ (r + 1) * q ^ (r + r ^ 2 + r * (3 * r + 1) / 2 + (2 * r + 1)) := by
        have hs_neg : (-1 : 𝕜) ^ (-(r + 1 : ℤ)) = (-1 : 𝕜) ^ (r + 1) := by
          rw [zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, inv_neg, inv_one]
        rw [hs_neg, mul_assoc, ← zpow_natCast q 5, ← zpow_natCast q 4, ← zpow_mul, ← zpow_mul,
          ← zpow_add₀ hq0, Nat.cast_ofNat, Nat.cast_ofNat, he_neg, zpow_natCast]
      rw [ht1, ht2, pow_add q (r + r ^ 2 + r * (3 * r + 1) / 2), pow_add q (r + r ^ 2),
        pow_add q r, pow_succ (-1 : 𝕜) r, div_eq_mul_inv]
      ring
    have hjtp := QCalculus.tsum_jacobi_triple_product hq5 hq4_ne
    rw [show q ^ 5 / q ^ 4 = q by field_simp [hq0]] at hjtp
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq q
    obtain ⟨hne1, hne2, hne3, hne4, hne5⟩ := qPochhammerInf_first_five_ne_zero hq
    rw [hlhs, hwb, hrhs_eq, ← mul_assoc, ← mul_inv, mul_comm (TauCeti.qPochhammerInf (q * q) q),
      ← hshift, hjtp, qPochhammerInf_self_eq_mul_five hq]
    field_simp [hne1, hne2, hne3, hne4, hne5]

end RamanujanGeneralThetaComplete

section RogersRamanujanContFractAPI

variable {K : Type*} [Field K]

/-- Generalized continued fraction $1 + \cfrac{q}{1 + \cfrac{q^2}{1 + \cfrac{q^3}{1 + \cdots}}}$
representing the reciprocal Rogers--Ramanujan quotient $G(q) / H(q)$. -/
def rogersRamanujanDenomContFract (q : K) : GenContFract K :=
  ⟨1, Stream'.Seq.ofStream fun n ↦ ⟨q ^ (n + 1), 1⟩⟩

/-- Defining representation of `QSeries.rogersRamanujanDenomContFract`. -/
theorem rogersRamanujanDenomContFract_def (q : K) :
    rogersRamanujanDenomContFract q = ⟨1, Stream'.Seq.ofStream fun n ↦ ⟨q ^ (n + 1), 1⟩⟩ :=
  rfl

@[simp, grind =]
theorem rogersRamanujanDenomContFract_h (q : K) :
    (rogersRamanujanDenomContFract q).h = 1 :=
  rfl

@[simp, grind =]
theorem rogersRamanujanDenomContFract_s_get? (q : K) (n : ℕ) :
    (rogersRamanujanDenomContFract q).s.get? n = some ⟨q ^ (n + 1), 1⟩ :=
  rfl

@[simp]
theorem not_terminatedAt_rogersRamanujanDenomContFract (q : K) (n : ℕ) :
    ¬ (rogersRamanujanDenomContFract q).TerminatedAt n := by
  rw [GenContFract.terminatedAt_iff_s_none]
  simp

@[simp, grind =]
theorem nums_rogersRamanujanDenomContFract_zero (q : K) :
    (rogersRamanujanDenomContFract q).nums 0 = 1 :=
  rfl

@[simp, grind =]
theorem nums_rogersRamanujanDenomContFract_one (q : K) :
    (rogersRamanujanDenomContFract q).nums 1 = 1 + q := by
  rw [GenContFract.first_num_eq (rogersRamanujanDenomContFract_s_get? q 0),
    rogersRamanujanDenomContFract_h]
  simp

/-- Two-term recurrence $A_{n + 2} = A_{n + 1} + q^{n + 2} A_n$ for the numerators of
`QSeries.rogersRamanujanDenomContFract`. -/
theorem nums_rogersRamanujanDenomContFract_succ_succ (q : K) (n : ℕ) :
    (rogersRamanujanDenomContFract q).nums (n + 2) =
      (rogersRamanujanDenomContFract q).nums (n + 1) +
        q ^ (n + 2) * (rogersRamanujanDenomContFract q).nums n := by
  rw [GenContFract.nums_recurrence (rogersRamanujanDenomContFract_s_get? q (n + 1)) rfl rfl]
  simp

@[simp, grind =]
theorem dens_rogersRamanujanDenomContFract_zero (q : K) :
    (rogersRamanujanDenomContFract q).dens 0 = 1 :=
  rfl

@[simp, grind =]
theorem dens_rogersRamanujanDenomContFract_one (q : K) :
    (rogersRamanujanDenomContFract q).dens 1 = 1 := by
  rw [GenContFract.first_den_eq (rogersRamanujanDenomContFract_s_get? q 0)]

/-- Two-term recurrence $B_{n + 2} = B_{n + 1} + q^{n + 2} B_n$ for the denominators of
`QSeries.rogersRamanujanDenomContFract`. -/
theorem dens_rogersRamanujanDenomContFract_succ_succ (q : K) (n : ℕ) :
    (rogersRamanujanDenomContFract q).dens (n + 2) =
      (rogersRamanujanDenomContFract q).dens (n + 1) +
        q ^ (n + 2) * (rogersRamanujanDenomContFract q).dens n := by
  rw [GenContFract.dens_recurrence (rogersRamanujanDenomContFract_s_get? q (n + 1)) rfl rfl]
  simp

/-- Zeroth convergent of `QSeries.rogersRamanujanDenomContFract`. -/
@[grind =]
theorem convs_rogersRamanujanDenomContFract_zero (q : K) :
    (rogersRamanujanDenomContFract q).convs 0 = 1 := by
  simp

@[simp, grind =]
theorem convs_rogersRamanujanDenomContFract_one (q : K) :
    (rogersRamanujanDenomContFract q).convs 1 = 1 + q := by
  simp [GenContFract.conv_eq_num_div_den]

end RogersRamanujanContFractAPI

section RogersRamanujanContFractConvergence

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private noncomputable def rrSeries (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (n ^ 2) * z ^ n / TauCeti.qPochhammer q q n

private lemma summable_norm_rrSeries {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦ ‖q ^ (n ^ 2) * z ^ n / TauCeti.qPochhammer q q n‖ := by
  have hqinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let C : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have htri := summable_pow_choose_two_mul_pow (norm_nonneg q) hq (norm_nonneg z)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (htri.mul_left C)
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow]
  have hinv := QCalculus.norm_inv_qPochhammer_le hq hqinf n
  have hpow : ‖q‖ ^ (n ^ 2) ≤ ‖q‖ ^ n.choose 2 := by
    refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ 2).trans
      ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq (sq n).symm)
  calc ‖q‖ ^ (n ^ 2) * ‖z‖ ^ n * ‖(TauCeti.qPochhammer q q n)⁻¹‖
      ≤ ‖q‖ ^ n.choose 2 * ‖z‖ ^ n * C := by gcongr
    _ = C * (‖q‖ ^ n.choose 2 * ‖z‖ ^ n) := by ring

private lemma rrSeries_step {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    rrSeries q z = rrSeries q (z * q) + z * q * rrSeries q (z * q ^ 2) := by
  have hqinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hs1 := (summable_norm_rrSeries hq z).of_norm
  have hs2 := (summable_norm_rrSeries hq (z * q)).of_norm
  have hdiff : rrSeries q z - rrSeries q (z * q) = z * q * rrSeries q (z * q ^ 2) := by
    dsimp only [rrSeries]
    rw [← hs1.tsum_sub hs2, (hs1.sub hs2).tsum_eq_zero_add]
    simp only [pow_zero, TauCeti.qPochhammer_zero, mul_one, div_one, sub_self, zero_add]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hqn := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqinf n
    have hqn1 := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqinf (n + 1)
    have h1q : 1 - q ^ (n + 1) ≠ 0 :=
      right_ne_zero_of_mul (by rwa [TauCeti.qPochhammer_succ, ← pow_succ'] at hqn1)
    rw [TauCeti.qPochhammer_succ q q n, ← pow_succ' q n,
      show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, pow_add q (n ^ 2 + 2 * n) 1,
      pow_add q (n ^ 2) (2 * n), pow_one, mul_pow z q (n + 1), pow_succ z n, mul_pow z (q ^ 2) n,
      ← pow_mul q 2 n]
    field_simp [hqn, h1q]
  linear_combination hdiff

private lemma tendsto_rrSeries_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun m : ℕ ↦ rrSeries q (q ^ m)) Filter.atTop (nhds 1) := by
  let g : ℕ → ℝ := fun r ↦ ‖q ^ ((r + 1) ^ 2) / TauCeti.qPochhammer q q (r + 1)‖
  have hg : Summable g := by
    have h1 := (summable_norm_rrSeries hq 1).comp_injective Nat.succ_injective
    exact h1.congr fun r ↦ by dsimp [g]; simp
  have hlim : Filter.Tendsto (fun m : ℕ ↦ ‖q‖ ^ m * ∑' r : ℕ, g r) Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const (∑' r : ℕ, g r)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim
  have hsm := (summable_norm_rrSeries hq (q ^ m)).of_norm
  have htail : rrSeries q (q ^ m) - 1 =
      ∑' r : ℕ, q ^ ((r + 1) ^ 2) * (q ^ m) ^ (r + 1) / TauCeti.qPochhammer q q (r + 1) := by
    dsimp only [rrSeries]
    rw [hsm.tsum_eq_zero_add]
    simp
  rw [htail]
  have hnorm_tail : Summable fun r : ℕ ↦
      ‖q ^ ((r + 1) ^ 2) * (q ^ m) ^ (r + 1) / TauCeti.qPochhammer q q (r + 1)‖ :=
    (summable_norm_rrSeries hq (q ^ m)).comp_injective Nat.succ_injective
  refine (norm_tsum_le_tsum_norm hnorm_tail).trans ?_
  calc (∑' r : ℕ, ‖q ^ ((r + 1) ^ 2) * (q ^ m) ^ (r + 1) / TauCeti.qPochhammer q q (r + 1)‖)
      ≤ ∑' r : ℕ, ‖q‖ ^ m * g r := by
        refine hnorm_tail.tsum_le_tsum (fun r ↦ ?_) (hg.mul_left (‖q‖ ^ m))
        dsimp only [g]
        rw [mul_div_right_comm, norm_mul, norm_pow, norm_pow, ← pow_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right m (by omega))
    _ = ‖q‖ ^ m * ∑' r : ℕ, g r := tsum_mul_left

private lemma tendsto_of_rr_continuant_rec {q L : 𝕜} (hq : ‖q‖ < 1) {u : ℕ → 𝕜}
    (hu0 : ‖u 0‖ ≤ 1) (hu1 : ‖u 1‖ ≤ 1 + ‖q‖)
    (hrec : ∀ k : ℕ, u (k + 2) = u (k + 1) + q ^ (k + 2) * u k)
    (hexp : ∀ k : ℕ,
      L = u (k + 1) * rrSeries q (q ^ (k + 2)) + q ^ (k + 2) * u k * rrSeries q (q ^ (k + 3))) :
    Filter.Tendsto u Filter.atTop (nhds L) := by
  let P : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, (1 + ‖q‖ ^ (j + 1))
  have hP_pos : ∀ k : ℕ, 0 ≤ P k := fun k ↦
    Finset.prod_nonneg fun j _ ↦ by positivity
  have hP_mono : ∀ k : ℕ, P k ≤ P (k + 1) := fun k ↦ by
    dsimp only [P]
    rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right (hP_pos k) (by linarith [pow_nonneg (norm_nonneg q) (k + 1)])
  have hP_step : ∀ k : ℕ, P (k + 2) = P (k + 1) * (1 + ‖q‖ ^ (k + 2)) := fun k ↦
    Finset.prod_range_succ _ (k + 1)
  have hpair : ∀ k : ℕ, ‖u k‖ ≤ P k ∧ ‖u (k + 1)‖ ≤ P (k + 1) := by
    intro k
    induction k with
    | zero =>
      dsimp only [P]
      simp only [Finset.range_zero, Finset.prod_empty, Finset.range_one, Finset.prod_singleton,
        zero_add, pow_one]
      exact ⟨hu0, hu1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec k]
      calc ‖u (k + 1) + q ^ (k + 2) * u k‖
          ≤ ‖u (k + 1)‖ + ‖q ^ (k + 2) * u k‖ := norm_add_le _ _
        _ = ‖u (k + 1)‖ + ‖q‖ ^ (k + 2) * ‖u k‖ := by rw [norm_mul, norm_pow]
        _ ≤ P (k + 1) + ‖q‖ ^ (k + 2) * P (k + 1) := by
            have hk := ih.1.trans (hP_mono k)
            have hk1 := ih.2
            gcongr
        _ = P (k + 2) := by
            rw [hP_step k]
            ring
  let M : ℝ := Real.exp (‖q‖ / (1 - ‖q‖))
  have hub : ∀ k : ℕ, ‖u k‖ ≤ M := fun k ↦
    (hpair k).1.trans (prod_one_add_pow_succ_le_exp (norm_nonneg q) hq k)
  have hF2 : Filter.Tendsto (fun k : ℕ ↦ rrSeries q (q ^ (k + 2))) Filter.atTop (nhds 1) :=
    (tendsto_rrSeries_pow hq).comp (Filter.tendsto_add_atTop_nat 2)
  have hF3 : Filter.Tendsto (fun k : ℕ ↦ rrSeries q (q ^ (k + 3))) Filter.atTop (nhds 1) :=
    (tendsto_rrSeries_pow hq).comp (Filter.tendsto_add_atTop_nat 3)
  have hqu : Filter.Tendsto (fun k : ℕ ↦ q ^ (k + 2) * u k) Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖q‖ ^ (k + 2) * M) Filter.atTop (nhds 0) := by
      simpa using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
          (Filter.tendsto_add_atTop_nat 2)).mul_const M
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    rw [sub_zero, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hub k) (by positivity)
  have hrem : Filter.Tendsto
      (fun k : ℕ ↦ q ^ (k + 2) * u k * rrSeries q (q ^ (k + 3))) Filter.atTop (nhds 0) := by
    simpa using hqu.mul hF3
  have hprod : Filter.Tendsto
      (fun k : ℕ ↦ u (k + 1) * rrSeries q (q ^ (k + 2))) Filter.atTop (nhds L) := by
    have hsub : Filter.Tendsto
        (fun k : ℕ ↦ L - q ^ (k + 2) * u k * rrSeries q (q ^ (k + 3)))
        Filter.atTop (nhds L) := by
      simpa using tendsto_const_nhds.sub hrem
    exact hsub.congr fun k ↦ by rw [hexp k]; ring
  have hdiv := hprod.div hF2 one_ne_zero
  rw [div_one] at hdiv
  have hshift : Filter.Tendsto (fun k : ℕ ↦ u (k + 1)) Filter.atTop (nhds L) := by
    refine hdiv.congr' ?_
    filter_upwards [hF2.eventually_ne one_ne_zero] with k hk
    exact mul_div_cancel_right₀ (u (k + 1)) hk
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

/-- Infinite $q$-Pochhammer quotient representation of the Rogers--Ramanujan theta ratio
$f(-q^2, -q^3) / f(-q, -q^4)$ for $\lVert q \rVert < 1$. -/
theorem ramanujanF_rogers_ramanujan_quotient {q : 𝕜} (hq : ‖q‖ < 1) :
    ramanujanF (-q ^ 2) (-q ^ 3) / ramanujanF (-q) (-q ^ 4) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5)) /
        (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5)) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
  have h23 : ‖(-q ^ 2) * (-q ^ 3)‖ < 1 := by rwa [show (-q ^ 2) * (-q ^ 3) = q ^ 5 by ring]
  have h14 : ‖(-q) * (-q ^ 4)‖ < 1 := by rwa [show (-q) * (-q ^ 4) = q ^ 5 by ring]
  obtain ⟨hne1, _, _, hne4, hne5⟩ := qPochhammerInf_first_five_ne_zero hq
  rw [ramanujanF_eq_qPochhammerInf h23, ramanujanF_eq_qPochhammerInf h14,
    show (-q ^ 2) * (-q ^ 3) = q ^ 5 by ring, show (-q) * (-q ^ 4) = q ^ 5 by ring,
    neg_neg, neg_neg, neg_neg, neg_neg]
  field_simp [hne1, hne4, hne5]

/-- **Convergence of the Rogers--Ramanujan generalized continued fraction**: for
$\lVert q \rVert < 1$ in a complete normed field `𝕜`, the convergents of
`QSeries.rogersRamanujanDenomContFract q` converge to $f(-q^2, -q^3) / f(-q, -q^4)$. -/
theorem tendsto_convs_rogersRamanujanDenomContFract {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (rogersRamanujanDenomContFract q).convs Filter.atTop
      (nhds (ramanujanF (-q ^ 2) (-q ^ 3) / ramanujanF (-q) (-q ^ 4))) := by
  let g := rogersRamanujanDenomContFract q
  have hstep_pow : ∀ m : ℕ,
      rrSeries q (q ^ m) = rrSeries q (q ^ (m + 1)) + q ^ (m + 1) * rrSeries q (q ^ (m + 2)) := by
    intro m
    have h := rrSeries_step hq (q ^ m)
    rwa [← pow_succ q m, show q ^ m * q ^ 2 = q ^ (m + 2) by ring] at h
  have hnums_exp : ∀ k : ℕ,
      rrSeries q 1 =
        g.nums (k + 1) * rrSeries q (q ^ (k + 2)) +
          q ^ (k + 2) * g.nums k * rrSeries q (q ^ (k + 3)) := by
    intro k
    induction k with
    | zero =>
      dsimp only [g]
      rw [nums_rogersRamanujanDenomContFract_zero, nums_rogersRamanujanDenomContFract_one]
      have h0 := hstep_pow 0
      have h1 := hstep_pow 1
      simp only [zero_add, pow_zero, pow_one] at h0 h1
      rw [h0, h1]
      ring
    | succ k ih =>
      dsimp only [g] at ih ⊢
      have hs := hstep_pow (k + 2)
      rw [nums_rogersRamanujanDenomContFract_succ_succ, ih, hs]
      ring
  have hdens_exp : ∀ k : ℕ,
      rrSeries q q =
        g.dens (k + 1) * rrSeries q (q ^ (k + 2)) +
          q ^ (k + 2) * g.dens k * rrSeries q (q ^ (k + 3)) := by
    intro k
    induction k with
    | zero =>
      dsimp only [g]
      rw [dens_rogersRamanujanDenomContFract_zero, dens_rogersRamanujanDenomContFract_one]
      have h1 := hstep_pow 1
      simp only [pow_one] at h1
      rw [h1]
      ring
    | succ k ih =>
      dsimp only [g] at ih ⊢
      have hs := hstep_pow (k + 2)
      rw [dens_rogersRamanujanDenomContFract_succ_succ, ih, hs]
      ring
  have hnums_lim : Filter.Tendsto g.nums Filter.atTop (nhds (rrSeries q 1)) :=
    tendsto_of_rr_continuant_rec hq (by simp [g])
      (by
        dsimp [g]
        rw [nums_rogersRamanujanDenomContFract_one]
        exact (norm_add_le 1 q).trans (by simp))
      (nums_rogersRamanujanDenomContFract_succ_succ q) hnums_exp
  have hdens_lim : Filter.Tendsto g.dens Filter.atTop (nhds (rrSeries q q)) :=
    tendsto_of_rr_continuant_rec hq (by simp [g])
      (by
        dsimp [g]
        rw [dens_rogersRamanujanDenomContFract_one, norm_one]
        linarith [norm_nonneg q])
      (dens_rogersRamanujanDenomContFract_succ_succ q) hdens_exp
  have hF1 : rrSeries q 1 =
      (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹ := by
    rw [← tsum_rogers_ramanujan_first hq]
    exact tsum_congr fun n ↦ by simp
  have hFq : rrSeries q q =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹ := by
    rw [← tsum_rogers_ramanujan_second hq]
    exact tsum_congr fun n ↦ by rw [← pow_add]
  obtain ⟨hne1, hne2, hne3, hne4, _⟩ := qPochhammerInf_first_five_ne_zero hq
  have hFq_ne : rrSeries q q ≠ 0 := by
    rw [hFq]
    exact inv_ne_zero (mul_ne_zero hne2 hne3)
  have hquot : rrSeries q 1 / rrSeries q q =
      ramanujanF (-q ^ 2) (-q ^ 3) / ramanujanF (-q) (-q ^ 4) := by
    rw [hF1, hFq, ramanujanF_rogers_ramanujan_quotient hq]
    field_simp [hne1, hne2, hne3, hne4]
  rw [← hquot]
  exact (hnums_lim.div hdens_lim hFq_ne).congr fun n ↦ (GenContFract.conv_eq_num_div_den).symm

end RogersRamanujanContFractConvergence

/-! ### 4. Concrete non-vacuity and hypothesis-sharpness witnesses -/

section RealWitnesses

/-- Concrete nonvanishing witness for `QSeries.ramanujanF` at $(a, b) = (1 / 2, 1 / 4)$ over
$\mathbb{R}$. -/
theorem ramanujanF_half_ne_zero : ramanujanF (1 / 2 : ℝ) (1 / 4) ≠ 0 :=
  ramanujanF_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)

/-- Concrete nonvanishing witness for `QSeries.ramanujanPsiAnalytic` at $q = 1 / 2$ over
$\mathbb{R}$. -/
theorem ramanujanPsiAnalytic_half_ne_zero : ramanujanPsiAnalytic (1 / 2 : ℝ) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hq2 : ‖(1 / 2 : ℝ) ^ 2‖ < 1 := by norm_num
  rw [ramanujanPsiAnalytic_eq_div_qPochhammerInf hq]
  exact div_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq)

/-- Concrete non-vacuity witness at $q = 1 / 2$ over $\mathbb{R}$ for the Rogers--Ramanujan theta
quotient and continued fraction: both `ramanujanF` factors are nonzero, their quotient is nonzero,
and `(rogersRamanujanDenomContFract (1 / 2 : ℝ)).convs` converges to that nonzero quotient. -/
theorem rogers_ramanujan_half_witness :
    ramanujanF (-(1 / 2 : ℝ) ^ 2) (-(1 / 2 : ℝ) ^ 3) /
        ramanujanF (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) ^ 4) ≠ 0 ∧
      Filter.Tendsto (rogersRamanujanDenomContFract (1 / 2 : ℝ)).convs Filter.atTop
        (nhds (ramanujanF (-(1 / 2 : ℝ) ^ 2) (-(1 / 2 : ℝ) ^ 3) /
          ramanujanF (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) ^ 4))) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  refine ⟨div_ne_zero
    (ramanujanF_ne_zero_of_norm_lt_one (by norm_num) (by norm_num))
    (ramanujanF_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)),
    tendsto_convs_rogersRamanujanDenomContFract hq⟩

/-- **Hypothesis-sharpness witness** for `ha : a ≠ 0` in `QSeries.ramanujanF_sub_neg`: at
$a = 0$ and $b = 1 / 2$ over $\mathbb{R}$ (where $\lVert a b \rVert = 0 < 1$ holds),
$f(0, 1 / 2) - f(0, -1 / 2) = 1 \ne 0$, whereas the right-hand side
$2 a f(b / a, a^5 b^3)$ vanishes, so `ha : a ≠ 0` cannot be omitted. -/
theorem ramanujanF_sub_neg_zero_counterexample :
    ramanujanF (0 : ℝ) (1 / 2) - ramanujanF (-(0 : ℝ)) (-(1 / 2)) = 1 ∧
      ramanujanF (0 : ℝ) (1 / 2) - ramanujanF (-(0 : ℝ)) (-(1 / 2)) ≠
        2 * (0 : ℝ) * ramanujanF ((1 / 2 : ℝ) / 0) ((0 : ℝ) ^ 5 * (1 / 2) ^ 3) := by
  have hval : ramanujanF (0 : ℝ) (1 / 2) - ramanujanF (-(0 : ℝ)) (-(1 / 2)) = 1 := by
    simp
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end RealWitnesses

end QSeries
