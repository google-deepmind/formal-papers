module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import Mathlib.Analysis.Analytic.IsolatedZeros
import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QBinomial
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Ramanujan's ${}_1\psi_1$ Summation Theorem and Bilateral Lambert Series

Analytic development of the bilateral basic hypergeometric ${}_1\psi_1$ coefficient ratio
`QCalculus.psi11Ratio` over arbitrary fields, Ramanujan's ${}_1\psi_1$ summation theorem on
$\mathbb{C}$ via Ismail's (1977) analytic-continuation proof in pole-cleared form, and the
Jordan--Kronecker / Ramanujan bilateral Lambert series summation on the annulus
$\lVert q \rVert < \lVert z \rVert < 1$, together with sharp divergence results and concrete
non-vacuity and cancellation witnesses.

## Main declarations

* Bilateral shifted $q$-Pochhammer ratio: `QCalculus.psi11Ratio`, `QCalculus.psi11Ratio_def`,
  `QCalculus.psi11Ratio_zero`, `QCalculus.psi11Ratio_ofNat`, `QCalculus.psi11Ratio_negSucc`,
  `QCalculus.psi11Ratio_neg_add_one`, `QCalculus.psi11Ratio_neg_add_one_inv`,
  `QCalculus.psi11Ratio_add_one`, `QCalculus.psi11Ratio_mul_self`.
* Ramanujan's ${}_1\psi_1$ summation theorem on $\mathbb{C}$:
  `QCalculus.summable_norm_ramanujan_psi11`, `QCalculus.summable_ramanujan_psi11`,
  `QCalculus.hasSum_ramanujan_psi11`, `QCalculus.tsum_ramanujan_psi11`.
* Jordan--Kronecker / Ramanujan bilateral Lambert summation and annulus sharpness:
  `QCalculus.summable_norm_bilateral_lambert`, `QCalculus.summable_bilateral_lambert`,
  `QCalculus.hasSum_bilateral_lambert`, `QCalculus.tsum_bilateral_lambert`,
  `QCalculus.not_summable_bilateral_lambert_of_one_le_norm`,
  `QCalculus.not_summable_bilateral_lambert_of_norm_le`.
* Concrete non-vacuity, cancellation, and sharpness witnesses:
  `QCalculus.tsum_ramanujan_psi11_witness`, `QCalculus.tsum_bilateral_lambert_witness`,
  `QCalculus.tsum_ramanujan_psi11_zero_witness`, `QCalculus.tsum_bilateral_lambert_zero_witness`,
  `QCalculus.not_summable_bilateral_lambert_at_one`.

## References

* Shruthi C. Bhat, B. R. Srivatsa Kumar, *On Ramanujan's Continued Fractions of Orders Five,
  Ten, and Twenty and Associated Lambert Series Identities*, arXiv:2601.10752 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

/-! ### Bilateral shifted $q$-Pochhammer ratio `psi11Ratio` -/

section Field

variable {F : Type*} [Field F]

/-- The bilateral shifted $q$-Pochhammer ratio $(a; q)_n / (b; q)_n$ for $n \in \mathbb{Z}$ over a
field `F`: for $n \ge 0$ it is `TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n`, and for
$n = -(m + 1) < 0$ it is the cleared product ratio
$\prod_{j = 0}^m (q^{j + 1} - b) / \prod_{j = 0}^m (q^{j + 1} - a)$. -/
def psi11Ratio (a b q : F) : ℤ → F
  | Int.ofNat n => TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n
  | Int.negSucc m =>
      (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - b)) /
        (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - a))

/-- Explicit pattern-matched formula for `QCalculus.psi11Ratio`. -/
theorem psi11Ratio_def (a b q : F) (n : ℤ) :
    psi11Ratio a b q n = match n with
      | Int.ofNat k => TauCeti.qPochhammer a q k / TauCeti.qPochhammer b q k
      | Int.negSucc m =>
          (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - b)) /
            (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - a)) := rfl

/-- At index $0$, the bilateral shifted $q$-Pochhammer ratio evaluates to $1$. -/
@[simp, grind =]
theorem psi11Ratio_zero (a b q : F) : psi11Ratio a b q 0 = 1 := by
  simp [psi11Ratio_def]

/-- At a nonnegative integer index $n \in \mathbb{N}$, `QCalculus.psi11Ratio a b q n` equals
`TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n`. -/
@[simp, grind =]
theorem psi11Ratio_ofNat (a b q : F) (n : ℕ) :
    psi11Ratio a b q n = TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n := rfl

/-- At a negative integer index `Int.negSucc m`, `QCalculus.psi11Ratio` evaluates to the cleared
finite product ratio $\prod_{j = 0}^m (q^{j + 1} - b) / \prod_{j = 0}^m (q^{j + 1} - a)$. -/
@[simp, grind =]
theorem psi11Ratio_negSucc (a b q : F) (m : ℕ) :
    psi11Ratio a b q (Int.negSucc m) =
      (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - b)) /
        (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - a)) := rfl

/-- Negative-index evaluation of `QCalculus.psi11Ratio` written in terms of `-(m + 1 : ℤ)`. -/
theorem psi11Ratio_neg_add_one (a b q : F) (m : ℕ) :
    psi11Ratio a b q (-(m + 1 : ℤ)) =
      (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - b)) /
        (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - a)) := by
  rw [show (-(m + 1 : ℤ)) = Int.negSucc m by omega, psi11Ratio_negSucc]

/-- Reciprocal-base representation of `QCalculus.psi11Ratio` at negative indices $-(m + 1)$
whenever $q \ne 0$:
`psi11Ratio a b q (-(m + 1)) = (∏_{j=0}^m (1 - b q^{-(j+1)})) / (∏_{j=0}^m (1 - a q^{-(j+1)}))`. -/
theorem psi11Ratio_neg_add_one_inv {a b q : F} (hq0 : q ≠ 0) (m : ℕ) :
    psi11Ratio a b q (-(m + 1 : ℤ)) =
      (∏ j ∈ Finset.range (m + 1), (1 - b * (q ^ (j + 1))⁻¹)) /
        (∏ j ∈ Finset.range (m + 1), (1 - a * (q ^ (j + 1))⁻¹)) := by
  rw [psi11Ratio_neg_add_one]
  have hfac : ∀ c : F,
      (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - c)) =
        (∏ j ∈ Finset.range (m + 1), q ^ (j + 1)) *
          ∏ j ∈ Finset.range (m + 1), (1 - c * (q ^ (j + 1))⁻¹) := fun c ↦ by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_sub, mul_one, mul_comm (q ^ (j + 1)) (c * _), mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero (j + 1) hq0), mul_one]
  have hq_prod : (∏ j ∈ Finset.range (m + 1), q ^ (j + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero (j + 1) hq0
  rw [hfac b, hfac a, mul_div_mul_left _ _ hq_prod]

/-- Bilateral one-step shift recurrence for `QCalculus.psi11Ratio`: whenever $q \ne 0$ and (for
$n < 0$) both $1 - a q^n \ne 0$ and $1 - b q^n \ne 0$,
`psi11Ratio a b q (n + 1) = psi11Ratio a b q n * ((1 - a * q ^ n) / (1 - b * q ^ n))`. -/
theorem psi11Ratio_add_one {a b q : F} (hq0 : q ≠ 0) {n : ℤ}
    (ha : n < 0 → 1 - a * q ^ n ≠ 0) (hb : n < 0 → 1 - b * q ^ n ≠ 0) :
    psi11Ratio a b q (n + 1) = psi11Ratio a b q n * ((1 - a * q ^ n) / (1 - b * q ^ n)) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      psi11Ratio_ofNat, psi11Ratio_ofNat, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      mul_div_mul_comm]
  | negSucc m =>
    have hlt : Int.negSucc m < 0 := Int.negSucc_lt_zero m
    have ha' := ha hlt
    have hb' := hb hlt
    have hqm : q ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hq0
    have hsub : ∀ c : F, q ^ (m + 1) - c = q ^ (m + 1) * (1 - c * q ^ Int.negSucc m) := fun c ↦ by
      rw [zpow_negSucc, mul_sub, mul_one, mul_comm (q ^ (m + 1)) (c * _), mul_assoc,
        inv_mul_cancel₀ hqm, mul_one]
    have hrat : (q ^ (m + 1) - b) / (q ^ (m + 1) - a) =
        (1 - b * q ^ Int.negSucc m) / (1 - a * q ^ Int.negSucc m) := by
      rw [hsub b, hsub a, mul_div_mul_left _ _ hqm]
    cases m with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 by rfl, psi11Ratio_zero, psi11Ratio_negSucc,
        Finset.prod_range_one, Finset.prod_range_one, hrat, div_mul_div_comm,
        mul_comm (1 - b * _), div_self (mul_ne_zero ha' hb')]
    | succ k =>
      rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega, psi11Ratio_negSucc,
        psi11Ratio_negSucc, Finset.prod_range_succ _ (k + 1), Finset.prod_range_succ _ (k + 1),
        mul_div_mul_comm, hrat, mul_assoc, div_mul_div_comm, mul_comm (1 - b * _),
        div_self (mul_ne_zero ha' hb'), mul_one]

/-- Telescoping specialization of `QCalculus.psi11Ratio` at $b = a q$: whenever $q \ne 0$ and
$1 - a q^n \ne 0$ for every $n \in \mathbb{Z}$,
`psi11Ratio a (a * q) q n = (1 - a) / (1 - a * q ^ n)` for all $n \in \mathbb{Z}$. -/
theorem psi11Ratio_mul_self {a q : F} (hq0 : q ≠ 0) (ha : ∀ n : ℤ, 1 - a * q ^ n ≠ 0) (n : ℤ) :
    psi11Ratio a (a * q) q n = (1 - a) / (1 - a * q ^ n) := by
  have hshift : ∀ k : ℤ, a * q * q ^ k = a * q ^ (k + 1) := fun k ↦ by
    rw [mul_assoc, ← zpow_one_add₀ hq0, add_comm]
  induction n using Int.induction_on with
  | zero =>
    have h0 : 1 - a ≠ 0 := by simpa using ha 0
    rw [psi11Ratio_zero, zpow_zero, mul_one, div_self h0]
  | succ k ih =>
    have hk1 : (k : ℤ) < 0 → 1 - a * q * q ^ (k : ℤ) ≠ 0 := fun _ ↦ by
      rw [hshift]; exact ha ((k : ℤ) + 1)
    rw [psi11Ratio_add_one hq0 (fun _ ↦ ha k) hk1, ih, hshift, div_mul_div_cancel₀ (ha k)]
  | pred k ih =>
    set m : ℤ := -(k : ℤ) - 1
    have hm1 : m + 1 = -(k : ℤ) := by omega
    have hmk : m < 0 → 1 - a * q * q ^ m ≠ 0 := fun _ ↦ by rw [hshift, hm1]; exact ha (-(k : ℤ))
    have hstep := psi11Ratio_add_one hq0 (fun _ ↦ ha m) hmk
    rw [hshift, hm1, ih] at hstep
    calc psi11Ratio a (a * q) q m
        = psi11Ratio a (a * q) q m * ((1 - a * q ^ m) / (1 - a * q ^ (-(k : ℤ)))) *
            ((1 - a * q ^ (-(k : ℤ))) / (1 - a * q ^ m)) := by
          rw [mul_assoc, div_mul_div_comm, mul_comm (1 - a * q ^ m),
            div_self (mul_ne_zero (ha (-(k : ℤ))) (ha m)), mul_one]
      _ = (1 - a) / (1 - a * q ^ m) := by
          rw [← hstep, div_mul_div_cancel₀ (ha (-(k : ℤ)))]

end Field

/-! ### Ramanujan's ${}_1\psi_1$ summation theorem on $\mathbb{C}$ -/

section RamanujanPsi11

private lemma prod_pow_succ_sub_eq {F : Type*} [Field F] {a : F} (ha0 : a ≠ 0) (q : F) (m : ℕ) :
    (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - a)) =
      (-a) ^ (m + 1) * TauCeti.qPochhammer (q / a) q (m + 1) := by
  have hc : (-a) ^ (m + 1) = ∏ _j ∈ Finset.range (m + 1), (-a) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [TauCeti.qPochhammer_def, hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [pow_succ']
  field_simp [ha0]
  ring

private lemma norm_prod_pow_succ_sub_le {q w : ℂ} (hq1 : ‖q‖ < 1) {r : ℝ} (hr0 : 0 < r)
    (hw : ‖w‖ ≤ r) (m : ℕ) :
    ‖∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - w)‖ ≤
      Real.exp (1 / (r * (1 - ‖q‖))) * r ^ (m + 1) := by
  rw [norm_prod]
  calc (∏ j ∈ Finset.range (m + 1), ‖q ^ (j + 1) - w‖)
      ≤ ∏ j ∈ Finset.range (m + 1), (r * Real.exp (‖q‖ ^ (j + 1) / r)) := by
        gcongr with j
        have htri : ‖q ^ (j + 1) - w‖ ≤ r + ‖q‖ ^ (j + 1) := by
          have h1 := norm_sub_le (q ^ (j + 1)) w
          rw [norm_pow] at h1
          linarith
        have hdiv : r + ‖q‖ ^ (j + 1) = r * (‖q‖ ^ (j + 1) / r + 1) := by field_simp [hr0.ne']; ring
        exact htri.trans (hdiv.trans_le (mul_le_mul_of_nonneg_left
          (Real.add_one_le_exp _) hr0.le))
    _ = r ^ (m + 1) * Real.exp (∑ j ∈ Finset.range (m + 1), ‖q‖ ^ (j + 1) / r) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Real.exp_sum]
    _ ≤ Real.exp (1 / (r * (1 - ‖q‖))) * r ^ (m + 1) := by
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg hr0.le _)
        have hle_sum : (∑ j ∈ Finset.range (m + 1), ‖q‖ ^ (j + 1) / r) ≤
            r⁻¹ * ∑ j ∈ Finset.range (m + 1), ‖q‖ ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (Nat.le_succ j)) (inv_nonneg.mpr hr0.le)
        have hgeom : (∑ j ∈ Finset.range (m + 1), ‖q‖ ^ j) ≤ (1 - ‖q‖)⁻¹ := by
          rw [← tsum_geometric_of_lt_one (norm_nonneg q) hq1]
          exact (summable_geometric_of_lt_one (norm_nonneg q) hq1).sum_le_tsum
            (Finset.range (m + 1)) fun j _ ↦ pow_nonneg (norm_nonneg q) j
        calc (∑ j ∈ Finset.range (m + 1), ‖q‖ ^ (j + 1) / r)
            ≤ r⁻¹ * (1 - ‖q‖)⁻¹ := hle_sum.trans
              (mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr hr0.le))
          _ = 1 / (r * (1 - ‖q‖)) := by rw [one_div, mul_inv]

private noncomputable def psi11ClearedPos (a q z w : ℂ) : ℂ :=
  ∑' n : ℕ, TauCeti.qPochhammer a q n * TauCeti.qPochhammerInf (w * q ^ n) q * z ^ n

private noncomputable def psi11NegTerm (a q z w : ℂ) (m : ℕ) : ℂ :=
  (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - w)) /
    ((∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - a)) * z ^ (m + 1))

private noncomputable def psi11ClearedNeg (a q z w : ℂ) : ℂ :=
  ∑' m : ℕ, psi11NegTerm a q z w m

private noncomputable def psi11ClearedLHS (a q z w : ℂ) : ℂ :=
  psi11ClearedPos a q z w + TauCeti.qPochhammerInf w q * psi11ClearedNeg a q z w

private noncomputable def psi11ClearedRHS (a q z w : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q *
    TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (w / a) q /
  (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (w / (a * z)) q *
    TauCeti.qPochhammerInf (q / a) q)

private lemma norm_psi11NegTerm_le {a q z w : ℂ} (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0) (hz0 : z ≠ 0)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) {r : ℝ} (hr0 : 0 < r) (hw : ‖w‖ ≤ r)
    (m : ℕ) :
    ‖psi11NegTerm a q z w m‖ ≤
      (Real.exp (1 / (r * (1 - ‖q‖))) *
        ((1 + ‖q / a‖) * Real.exp (‖q / a‖ / (1 - ‖q‖)) /
          ‖TauCeti.qPochhammerInf (q / a) q‖)) *
        (r / ‖a * z‖) ^ (m + 1) := by
  have haz_pos : 0 < ‖a * z‖ := norm_pos_iff.mpr (mul_ne_zero ha0 hz0)
  rw [psi11NegTerm, prod_pow_succ_sub_eq ha0 q m,
    show (-a) ^ (m + 1) * TauCeti.qPochhammer (q / a) q (m + 1) * z ^ (m + 1) =
      (-a * z) ^ (m + 1) * TauCeti.qPochhammer (q / a) q (m + 1) by rw [mul_pow]; ring,
    div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_inv, norm_pow, neg_mul, norm_neg]
  have hnum := norm_prod_pow_succ_sub_le hq1 hr0 hw m
  have hden := norm_inv_qPochhammer_le hq1 hqa_inf (m + 1)
  calc ‖∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - w)‖ *
          ((‖a * z‖ ^ (m + 1))⁻¹ * ‖(TauCeti.qPochhammer (q / a) q (m + 1))⁻¹‖)
      ≤ (Real.exp (1 / (r * (1 - ‖q‖))) * r ^ (m + 1)) *
          ((‖a * z‖ ^ (m + 1))⁻¹ *
            ((1 + ‖q / a‖) * Real.exp (‖q / a‖ / (1 - ‖q‖)) /
              ‖TauCeti.qPochhammerInf (q / a) q‖)) := by gcongr
    _ = (Real.exp (1 / (r * (1 - ‖q‖))) *
          ((1 + ‖q / a‖) * Real.exp (‖q / a‖ / (1 - ‖q‖)) /
            ‖TauCeti.qPochhammerInf (q / a) q‖)) *
          (r / ‖a * z‖) ^ (m + 1) := by rw [div_pow, div_eq_mul_inv]; ring

private lemma summable_psi11NegTerm_bound {a z : ℂ} (q : ℂ) (ha0 : a ≠ 0) (hz0 : z ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr : r < ‖a * z‖) :
    Summable fun m : ℕ ↦
      (Real.exp (1 / (r * (1 - ‖q‖))) *
        ((1 + ‖q / a‖) * Real.exp (‖q / a‖ / (1 - ‖q‖)) /
          ‖TauCeti.qPochhammerInf (q / a) q‖)) *
        (r / ‖a * z‖) ^ (m + 1) := by
  have haz_pos : 0 < ‖a * z‖ := norm_pos_iff.mpr (mul_ne_zero ha0 hz0)
  have hrat0 : 0 ≤ r / ‖a * z‖ := div_nonneg hr0.le haz_pos.le
  have hrat1 : r / ‖a * z‖ < 1 := (div_lt_one haz_pos).mpr hr
  exact (((summable_geometric_of_lt_one hrat0 hrat1).comp_injective Nat.succ_injective).mul_left _)

/-- Absolute summability of Ramanujan's bilateral ${}_1\psi_1$ series on $\mathbb{C}$ when
$\lVert q \rVert < 1$, $\lVert b \rVert < \lVert a z \rVert$, $\lVert z \rVert < 1$,
$(b; q)_\infty \ne 0$, and $(q / a; q)_\infty \ne 0$. -/
theorem summable_norm_ramanujan_psi11 {a b q z : ℂ} (hq1 : ‖q‖ < 1) (hbz : ‖b‖ < ‖a * z‖)
    (hz1 : ‖z‖ < 1) (hb_inf : TauCeti.qPochhammerInf b q ≠ 0)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    Summable fun n : ℤ ↦ ‖psi11Ratio a b q n * z ^ n‖ := by
  have haz_ne : a * z ≠ 0 := norm_pos_iff.mp ((norm_nonneg b).trans_lt hbz)
  have ha0 : a ≠ 0 := left_ne_zero_of_mul haz_ne
  have hz0 : z ≠ 0 := right_ne_zero_of_mul haz_ne
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · let Cpos : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) *
      ((1 + ‖b‖) * Real.exp (‖b‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf b q‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left Cpos)
    rw [psi11Ratio_ofNat, zpow_natCast, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    have h1 := norm_qPochhammer_le_exp a hq1 n
    have h2 := norm_inv_qPochhammer_le hq1 hb_inf n
    dsimp only [Cpos]; gcongr
  · let r : ℝ := (‖b‖ + ‖a * z‖) / 2
    have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg b]
    have hr_lt : r < ‖a * z‖ := by dsimp only [r]; linarith
    have hbr : ‖b‖ ≤ r := by dsimp only [r]; linarith
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_psi11NegTerm_bound q ha0 hz0 hr0 hr_lt)
    have hterm : psi11Ratio a b q (-(m + 1 : ℤ)) * z ^ (-(m + 1 : ℤ)) = psi11NegTerm a q z b m := by
      rw [psi11Ratio_neg_add_one, show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, psi11NegTerm]
      ring
    rw [hterm]
    exact norm_psi11NegTerm_le hq1 ha0 hz0 hqa_inf hr0 hbr m

/-- Summability of Ramanujan's bilateral ${}_1\psi_1$ series on $\mathbb{C}$. -/
theorem summable_ramanujan_psi11 {a b q z : ℂ} (hq1 : ‖q‖ < 1) (hbz : ‖b‖ < ‖a * z‖)
    (hz1 : ‖z‖ < 1) (hb_inf : TauCeti.qPochhammerInf b q ≠ 0)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    Summable fun n : ℤ ↦ psi11Ratio a b q n * z ^ n :=
  (summable_norm_ramanujan_psi11 hq1 hbz hz1 hb_inf hqa_inf).of_norm

private lemma psi11ClearedLHS_eq_mul_tsum {a q z w : ℂ} (hq1 : ‖q‖ < 1) (hwz : ‖w‖ < ‖a * z‖)
    (hz1 : ‖z‖ < 1) (hw_inf : TauCeti.qPochhammerInf w q ≠ 0)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    psi11ClearedLHS a q z w =
      TauCeti.qPochhammerInf w q * ∑' n : ℤ, psi11Ratio a w q n * z ^ n := by
  have hs := summable_norm_ramanujan_psi11 hq1 hwz hz1 hw_inf hqa_inf
  have hs_pos : Summable fun n : ℕ ↦ psi11Ratio a w q n * z ^ (n : ℤ) :=
    (hs.comp_injective Nat.cast_injective).of_norm
  have hs_neg : Summable fun m : ℕ ↦ psi11Ratio a w q (-(m + 1 : ℤ)) * z ^ (-(m + 1 : ℤ)) :=
    (hs.comp_injective fun m₁ m₂ h ↦ by omega).of_norm
  rw [tsum_of_nat_of_neg_add_one hs_pos hs_neg, mul_add, ← tsum_mul_left, psi11ClearedLHS]
  congr 1
  · rw [psi11ClearedPos]
    refine tsum_congr fun n ↦ ?_
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 w n
    have hwn_ne : TauCeti.qPochhammer w q n ≠ 0 := left_ne_zero_of_mul (hfac ▸ hw_inf)
    rw [psi11Ratio_ofNat, zpow_natCast, hfac]
    field_simp [hwn_ne]
  · congr 1
    rw [psi11ClearedNeg]
    refine tsum_congr fun m ↦ ?_
    rw [psi11Ratio_neg_add_one, show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, psi11NegTerm]
    ring

private lemma differentiableOn_psi11ClearedLHS {a q z : ℂ} (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    DifferentiableOn ℂ (psi11ClearedLHS a q z) (Metric.ball 0 ‖a * z‖) := by
  let U : Set ℂ := Metric.ball 0 ‖a * z‖
  have hpos : DifferentiableOn ℂ (psi11ClearedPos a q z) U := by
    let C : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) *
      ((1 + ‖a * z‖) * Real.exp (‖q‖ * ‖a * z‖ / (1 - ‖q‖)))
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left C)
      (fun n ↦ ?_) Metric.isOpen_ball (fun n w hw ↦ ?_)
    · exact (((TauCeti.differentiable_qPochhammerInf_left hq1).comp
        (differentiable_id.mul_const (q ^ n))).const_mul (TauCeti.qPochhammer a q n)).mul_const
        (z ^ n) |>.differentiableOn
    · rw [Metric.mem_ball, dist_zero_right] at hw
      have hwq : ‖w * q ^ n‖ ≤ ‖a * z‖ := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg w)
          (pow_le_one₀ (norm_nonneg q) hq1.le)).trans hw.le
      have h1 := norm_qPochhammer_le_exp a hq1 n
      have h2 : ‖TauCeti.qPochhammerInf (w * q ^ n) q‖ ≤
          (1 + ‖a * z‖) * Real.exp (‖q‖ * ‖a * z‖ / (1 - ‖q‖)) :=
        (TauCeti.norm_qPochhammerInf_le hq1 (w * q ^ n)).trans <|
          mul_le_mul ((norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith))
            (Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hwq (norm_nonneg q)) (sub_pos.mpr hq1).le)
            (Real.exp_nonneg _) (by positivity)
      rw [norm_mul, norm_mul, norm_pow]
      dsimp only [C]; gcongr
  have hneg : DifferentiableOn ℂ (psi11ClearedNeg a q z) U := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    let r : ℝ := (‖w‖ + ‖a * z‖) / 2
    have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg w]
    have hr_lt : r < ‖a * z‖ := by dsimp only [r]; linarith
    have hwr : w ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r]; linarith
    have hball : DifferentiableOn ℂ (psi11ClearedNeg a q z) (Metric.ball 0 r) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (summable_psi11NegTerm_bound q ha0 hz0 hr0 hr_lt) (fun m ↦ ?_) Metric.isOpen_ball
        (fun m u hu ↦ norm_psi11NegTerm_le hq1 ha0 hz0 hqa_inf hr0
          (by rw [Metric.mem_ball, dist_zero_right] at hu; exact hu.le) m)
      have hnum_diff : Differentiable ℂ
          fun u : ℂ ↦ ∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - u) := by
        induction m with
        | zero =>
          simpa only [zero_add, Finset.prod_range_one, id_eq] using
            (differentiable_const (q ^ 1)).fun_sub (differentiable_id (𝕜 := ℂ))
        | succ m ih =>
          rw [show (fun u : ℂ ↦ ∏ j ∈ Finset.range (m + 2), (q ^ (j + 1) - u)) =
              fun u : ℂ ↦ (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - u)) *
                (q ^ (m + 2) - id u) from funext fun u ↦ Finset.prod_range_succ _ (m + 1)]
          exact ih.fun_mul ((differentiable_const _).fun_sub (differentiable_id (𝕜 := ℂ)))
      exact (hnum_diff.div_const _).differentiableOn
    exact (hball.differentiableAt (Metric.isOpen_ball.mem_nhds hwr)).differentiableWithinAt
  exact hpos.add ((TauCeti.differentiable_qPochhammerInf_left hq1).differentiableOn.mul hneg)

private lemma differentiableOn_psi11ClearedRHS {a q z : ℂ} (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    DifferentiableOn ℂ (psi11ClearedRHS a q z) (Metric.ball 0 ‖a * z‖) := by
  have haz_pos : 0 < ‖a * z‖ := norm_pos_iff.mpr (mul_ne_zero ha0 hz0)
  have hnum : DifferentiableOn ℂ
      (fun w : ℂ ↦ TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q *
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (w / a) q)
      (Metric.ball 0 ‖a * z‖) :=
    (((TauCeti.differentiable_qPochhammerInf_left hq1).comp
      (differentiable_id.div_const a)).const_mul _).differentiableOn
  have hden : DifferentiableOn ℂ
      (fun w : ℂ ↦ TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (w / (a * z)) q *
        TauCeti.qPochhammerInf (q / a) q)
      (Metric.ball 0 ‖a * z‖) :=
    ((((TauCeti.differentiable_qPochhammerInf_left hq1).comp
      (differentiable_id.div_const (a * z))).const_mul _).mul_const _).differentiableOn
  refine hnum.div hden fun w hw ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hwaz : ‖w / (a * z)‖ < 1 := by rw [norm_div]; exact (div_lt_one haz_pos).mpr hw
  exact mul_ne_zero (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hz1)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hwaz)) hqa_inf

private lemma psi11Ratio_pow_succ_neg_nat {a q : ℂ} (hq0 : q ≠ 0) (ha0 : a ≠ 0) (k : ℕ) :
    psi11Ratio a (q ^ (k + 1)) q (-(k : ℤ)) =
      TauCeti.qPochhammer q q k / TauCeti.qPochhammer (a * (q ^ k)⁻¹) q k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.cast_succ, psi11Ratio_neg_add_one, prod_pow_succ_sub_eq ha0 q m]
    have hnum : (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - q ^ (m + 2))) =
        q ^ ((m + 2).choose 2) * TauCeti.qPochhammer q q (m + 1) := by
      have h1 : (∏ j ∈ Finset.range (m + 1), (q ^ (j + 1) - q ^ (m + 2))) =
          (∏ j ∈ Finset.range (m + 1), q ^ (j + 1)) *
            ∏ j ∈ Finset.range (m + 1), (1 - q * q ^ (m - j)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [mul_sub, mul_one, ← pow_succ', ← pow_add,
          show j + 1 + (m - j + 1) = m + 2 by omega]
      have hpow_sum : (∑ j ∈ Finset.range (m + 1), (j + 1)) = (m + 2).choose 2 := by
        clear h1
        induction m with
        | zero => rfl
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' (n + 2) 1, Nat.choose_one_right]
          change (n + 2).choose 2 + (n + 1 + 1) = n + 2 + (n + 2).choose 2
          omega
      have hrev : (∏ j ∈ Finset.range (m + 1), (1 - q * q ^ (m - j))) =
          TauCeti.qPochhammer q q (m + 1) := by
        rw [TauCeti.qPochhammer_def, ← Finset.prod_range_reflect]
        exact Finset.prod_congr rfl fun j hj ↦ by
          rw [Finset.mem_range] at hj
          rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
      rw [h1, Finset.prod_pow_eq_pow_sum, hpow_sum, hrev]
    have hden := qPochhammer_mul_inv_pow_eq hq0 ha0 (m + 1)
    have hqch : q ^ ((m + 2).choose 2) ≠ 0 := pow_ne_zero _ hq0
    have hden' : (-a) ^ (m + 1) * TauCeti.qPochhammer (q / a) q (m + 1) =
        q ^ ((m + 2).choose 2) * TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1) := by
      rw [hden, neg_eq_neg_one_mul a, mul_pow]
      field_simp [hqch]
    rw [hnum, hden', mul_div_mul_left _ _ hqch]

private lemma psi11Ratio_pow_succ_sub {a q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) (k r : ℕ) :
    psi11Ratio a (q ^ (k + 1)) q ((r : ℤ) - (k : ℤ)) =
      (TauCeti.qPochhammer q q k / TauCeti.qPochhammer (a * (q ^ k)⁻¹) q k) *
        (TauCeti.qPochhammer (a * (q ^ k)⁻¹) q r / TauCeti.qPochhammer q q r) := by
  induction r with
  | zero =>
    simpa only [Nat.cast_zero, zero_sub, TauCeti.qPochhammer_zero, div_one, mul_one] using
      psi11Ratio_pow_succ_neg_nat hq0 ha0 k
  | succ r ih =>
    set n : ℤ := (r : ℤ) - (k : ℤ)
    have hn_succ : (((r + 1 : ℕ) : ℤ) - (k : ℤ)) = n + 1 := by dsimp only [n]; push_cast; ring
    have hqn_a : a * q ^ n = a * (q ^ k)⁻¹ * q ^ r := by
      dsimp only [n]
      rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
      ring
    have hqn_b : q ^ (k + 1) * q ^ n = q * q ^ r := by
      dsimp only [n]
      rw [← zpow_natCast q (k + 1), ← zpow_add₀ hq0,
        show ((k + 1 : ℕ) : ℤ) + ((r : ℤ) - (k : ℤ)) = ((r + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, pow_succ']
    have ha_neg : n < 0 → 1 - a * q ^ n ≠ 0 := fun hlt ↦ by
      obtain ⟨m, hm⟩ := Int.eq_negSucc_of_lt_zero hlt
      rw [hm, zpow_negSucc]
      intro hzero
      have h1 : q ^ (m + 1) - a = 0 := by
        calc q ^ (m + 1) - a
            = q ^ (m + 1) * (1 - a * (q ^ (m + 1))⁻¹) := by
              field_simp [pow_ne_zero (m + 1) hq0]
          _ = 0 := by rw [hzero, mul_zero]
      have h2 : 1 - (q / a) * q ^ m = 0 := by
        calc 1 - (q / a) * q ^ m
            = (-a)⁻¹ * (q ^ (m + 1) - a) := by
              rw [pow_succ']; field_simp [ha0]; ring
          _ = 0 := by rw [h1, mul_zero]
      have hpoch := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq1 hqa_inf (m + 1)
      rw [TauCeti.qPochhammer_succ, h2, mul_zero] at hpoch
      exact hpoch rfl
    have hb_neg : n < 0 → 1 - q ^ (k + 1) * q ^ n ≠ 0 := fun _ hzero ↦ by
      rw [hqn_b, ← pow_succ'] at hzero
      have hlt1 : ‖q ^ (r + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero r)
      rw [(sub_eq_zero.mp hzero).symm, norm_one] at hlt1
      exact lt_irrefl 1 hlt1
    rw [hn_succ, psi11Ratio_add_one hq0 ha_neg hb_neg, ih, hqn_a, hqn_b, mul_assoc,
      div_mul_div_comm, ← TauCeti.qPochhammer_succ, ← TauCeti.qPochhammer_succ]

private lemma psi11ClearedLHS_eq_RHS_at_pow_succ {a q z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) (k : ℕ)
    (hwk : ‖q ^ (k + 1)‖ < ‖a * z‖) :
    psi11ClearedLHS a q z (q ^ (k + 1)) = psi11ClearedRHS a q z (q ^ (k + 1)) := by
  have hqk1_lt : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero k)
  have hqk1_inf : TauCeti.qPochhammerInf (q ^ (k + 1)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hqk1_lt
  rw [psi11ClearedLHS_eq_mul_tsum hq1 hwk hz1 hqk1_inf hqa_inf]
  have hsupp : ∀ j < -(k : ℤ), psi11Ratio a (q ^ (k + 1)) q j * z ^ j = 0 := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero (hj.trans_le (neg_nonpos.mpr (Nat.cast_nonneg k)))
    have hkm : k < m + 1 := by omega
    have hprod_zero : (∏ i ∈ Finset.range (m + 1), (q ^ (i + 1) - q ^ (k + 1))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hkm) (sub_self _)
    rw [psi11Ratio_negSucc, hprod_zero, zero_div, zero_mul]
  have hs_int := summable_ramanujan_psi11 hq1 hwk hz1 hqk1_inf hqa_inf
  have hshift_sum : (∑' n : ℤ, psi11Ratio a (q ^ (k + 1)) q n * z ^ n) =
      ∑' r : ℕ, psi11Ratio a (q ^ (k + 1)) q ((r : ℤ) - (k : ℤ)) * z ^ ((r : ℤ) - (k : ℤ)) :=
    ((TauCeti.hasSum_int_iff_natCast_sub hsupp).mp hs_int.hasSum).tsum_eq.symm
  have hterm_eq : ∀ r : ℕ,
      psi11Ratio a (q ^ (k + 1)) q ((r : ℤ) - (k : ℤ)) * z ^ ((r : ℤ) - (k : ℤ)) =
        (TauCeti.qPochhammer q q k / TauCeti.qPochhammer (a * (q ^ k)⁻¹) q k * (z ^ k)⁻¹) *
          (TauCeti.qPochhammer (a * (q ^ k)⁻¹) q r / TauCeti.qPochhammer q q r * z ^ r) :=
    fun r ↦ by
      rw [psi11Ratio_pow_succ_sub hq0 hq1 ha0 hqa_inf k r, zpow_sub₀ hz0, zpow_natCast,
        zpow_natCast, div_eq_mul_inv]
      ring
  rw [hshift_sum, tsum_congr hterm_eq, tsum_mul_left, tsum_qBinomial (a * (q ^ k)⁻¹) hq1 hz1]
  have hqq_split := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 q k
  rw [ ← pow_succ' q k] at hqq_split
  have hqa_split := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (q / a) k
  rw [show q / a * q ^ k = q ^ (k + 1) / a by rw [pow_succ']; ring] at hqa_split
  have hqaz_split := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (q / (a * z)) k
  rw [show q / (a * z) * q ^ k = q ^ (k + 1) / (a * z) by rw [pow_succ']; ring] at hqaz_split
  have haz_split := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (a * z * (q ^ k)⁻¹) k
  rw [mul_assoc (a * z), inv_mul_cancel₀ (pow_ne_zero k hq0), mul_one] at haz_split
  have hrev_a := qPochhammer_mul_inv_pow_eq hq0 ha0 k
  have hrev_az := qPochhammer_mul_inv_pow_eq hq0 (mul_ne_zero ha0 hz0) k
  have hq_ak_ne : TauCeti.qPochhammer (q / a) q k ≠ 0 := left_ne_zero_of_mul (hqa_split ▸ hqa_inf)
  have hqk_az_lt : ‖q ^ (k + 1) / (a * z)‖ < 1 := by
    rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr (mul_ne_zero ha0 hz0))).mpr hwk
  have hqk_az_inf : TauCeti.qPochhammerInf (q ^ (k + 1) / (a * z)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hqk_az_lt
  have hz_inf : TauCeti.qPochhammerInf z q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hz1
  have hqch_ne : q ^ ((k + 1).choose 2) ≠ 0 := pow_ne_zero _ hq0
  have hak_ne : a ^ k ≠ 0 := pow_ne_zero k ha0
  have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k hz0
  have hsign_ne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [show a * (q ^ k)⁻¹ * z = a * z * (q ^ k)⁻¹ by ring, haz_split, hrev_a, hrev_az,
    psi11ClearedRHS, hqq_split, hqa_split, hqaz_split]
  field_simp [hq_ak_ne, hqk_az_inf, hz_inf, hqch_ne, hak_ne, hzk_ne, hsign_ne,
    right_ne_zero_of_mul (hqa_split ▸ hqa_inf)]
  ring

private lemma psi11ClearedLHS_eq_RHS {a q z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    Set.EqOn (psi11ClearedLHS a q z) (psi11ClearedRHS a q z) (Metric.ball 0 ‖a * z‖) := by
  let U : Set ℂ := Metric.ball 0 ‖a * z‖
  have haz_pos : 0 < ‖a * z‖ := norm_pos_iff.mpr (mul_ne_zero ha0 hz0)
  have h0_mem : (0 : ℂ) ∈ U := Metric.mem_ball_self haz_pos
  have hL : AnalyticOnNhd ℂ (psi11ClearedLHS a q z) U :=
    (differentiableOn_psi11ClearedLHS hq1 ha0 hz0 hz1 hqa_inf).analyticOnNhd Metric.isOpen_ball
  have hR : AnalyticOnNhd ℂ (psi11ClearedRHS a q z) U :=
    (differentiableOn_psi11ClearedRHS hq1 ha0 hz0 hz1 hqa_inf).analyticOnNhd Metric.isOpen_ball
  have hpow_tendsto : Filter.Tendsto (fun k : ℕ ↦ q ^ (k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).comp (Filter.tendsto_add_atTop_nat 1)
  have hpow_within : Filter.Tendsto (fun k : ℕ ↦ q ^ (k + 1)) Filter.atTop
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow_tendsto
      (Filter.Eventually.of_forall fun k ↦ pow_ne_zero (k + 1) hq0)
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      psi11ClearedLHS a q z (q ^ (k + 1)) = psi11ClearedRHS a q z (q ^ (k + 1)) := by
    filter_upwards [hpow_tendsto.eventually (Metric.isOpen_ball.mem_nhds h0_mem)] with k hk
    rw [dist_zero_right] at hk
    exact psi11ClearedLHS_eq_RHS_at_pow_succ hq0 hq1 ha0 hz0 hz1 hqa_inf k hk
  have hfreq : ∃ᶠ w in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ,
      psi11ClearedLHS a q z w = psi11ClearedRHS a q z w :=
    (show ∃ᶠ w in Filter.map (fun k : ℕ ↦ q ^ (k + 1)) Filter.atTop,
      psi11ClearedLHS a q z w = psi11ClearedRHS a q z w from hev.frequently).filter_mono
      hpow_within
  exact hL.eqOn_of_preconnected_of_frequently_eq hR (convex_ball 0 ‖a * z‖).isPreconnected
    h0_mem hfreq

/-- **Ramanujan's ${}_1\psi_1$ summation theorem** (`tsum` form) on $\mathbb{C}$: for $q \ne 0$,
$\lVert q \rVert < 1$, $a \ne 0$, $\lVert b \rVert < \lVert a z \rVert$, $\lVert z \rVert < 1$,
$(b; q)_\infty \ne 0$, and $(q / a; q)_\infty \ne 0$,
\[
  \sum_{n \in \mathbb{Z}} R_{a, b; q}(n)\,z^n
  = \frac{(a z; q)_\infty (q / (a z); q)_\infty (q; q)_\infty (b / a; q)_\infty}
         {(z; q)_\infty (b / (a z); q)_\infty (b; q)_\infty (q / a; q)_\infty},
\]
where $R_{a, b; q}(n)$ denotes `QCalculus.psi11Ratio a b q n`. -/
theorem tsum_ramanujan_psi11 {a b q z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hbz : ‖b‖ < ‖a * z‖) (hz1 : ‖z‖ < 1) (hb_inf : TauCeti.qPochhammerInf b q ≠ 0)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    (∑' n : ℤ, psi11Ratio a b q n * z ^ n) =
      TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q *
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (b / a) q /
      (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (b / (a * z)) q *
        TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (q / a) q) := by
  have hz0 : z ≠ 0 := right_ne_zero_of_mul (norm_pos_iff.mp ((norm_nonneg b).trans_lt hbz))
  have hb_mem : b ∈ Metric.ball (0 : ℂ) ‖a * z‖ := by rwa [Metric.mem_ball, dist_zero_right]
  have heq := psi11ClearedLHS_eq_RHS hq0 hq1 ha0 hz0 hz1 hqa_inf hb_mem
  rw [psi11ClearedLHS_eq_mul_tsum hq1 hbz hz1 hb_inf hqa_inf, psi11ClearedRHS] at heq
  calc (∑' n : ℤ, psi11Ratio a b q n * z ^ n)
      = (TauCeti.qPochhammerInf b q * ∑' n : ℤ, psi11Ratio a b q n * z ^ n) /
          TauCeti.qPochhammerInf b q := (mul_div_cancel_left₀ _ hb_inf).symm
    _ = _ := by rw [heq, div_div]; congr 1; ring

/-- **Ramanujan's ${}_1\psi_1$ summation theorem** (`HasSum` form) on $\mathbb{C}$. -/
theorem hasSum_ramanujan_psi11 {a b q z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hbz : ‖b‖ < ‖a * z‖) (hz1 : ‖z‖ < 1) (hb_inf : TauCeti.qPochhammerInf b q ≠ 0)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    HasSum (fun n : ℤ ↦ psi11Ratio a b q n * z ^ n)
      (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q *
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (b / a) q /
      (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (b / (a * z)) q *
        TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (q / a) q)) :=
  tsum_ramanujan_psi11 hq0 hq1 ha0 hbz hz1 hb_inf hqa_inf ▸
    (summable_ramanujan_psi11 hq1 hbz hz1 hb_inf hqa_inf).hasSum

end RamanujanPsi11

/-! ### Jordan--Kronecker / Ramanujan bilateral Lambert summation -/

section BilateralLambert

private lemma qPochhammerInf_mul_ne_zero_of_all_int {a q : ℂ} (hq1 : ‖q‖ < 1)
    (ha : ∀ n : ℤ, 1 - a * q ^ n ≠ 0) :
    TauCeti.qPochhammerInf (a * q) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero hq1 fun k hk ↦ ha ((k + 1 : ℕ) : ℤ) <| by
    rw [zpow_natCast, pow_succ', ← mul_assoc, hk, sub_self]

private lemma qPochhammerInf_div_ne_zero_of_all_int {a q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ n : ℤ, 1 - a * q ^ n ≠ 0) :
    TauCeti.qPochhammerInf (q / a) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero hq1 fun k hk ↦ ha (-(k + 1 : ℤ)) <| by
    have hqk1 : q ^ (k + 1) = a := by
      calc q ^ (k + 1) = a * (q / a * q ^ k) := by rw [pow_succ']; field_simp [ha0]
        _ = a := by rw [hk, mul_one]
    rw [show (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← hqk1,
      mul_inv_cancel₀ (pow_ne_zero (k + 1) hq0), sub_self]

/-- Absolute summability of the bilateral Lambert series $\sum_{n \in \mathbb{Z}}
\frac{z^n}{1 - a q^n}$ on the annulus $\lVert q \rVert < \lVert z \rVert < 1$ in $\mathbb{C}$
when $q \ne 0$, $a \ne 0$, and $1 - a q^n \ne 0$ for all $n \in \mathbb{Z}$. -/
theorem summable_norm_bilateral_lambert {a q z : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖)
    (hz1 : ‖z‖ < 1) (ha0 : a ≠ 0) (ha : ∀ n : ℤ, 1 - a * q ^ n ≠ 0) :
    Summable fun n : ℤ ↦ ‖z ^ n / (1 - a * q ^ n)‖ := by
  have hq1 : ‖q‖ < 1 := hqz.trans hz1
  have hbz : ‖a * q‖ < ‖a * z‖ := by
    rw [norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left hqz (norm_pos_iff.mpr ha0)
  have h1a : 1 - a ≠ 0 := by simpa using ha 0
  have hs := (summable_norm_ramanujan_psi11 hq1 hbz hz1
    (qPochhammerInf_mul_ne_zero_of_all_int hq1 ha)
    (qPochhammerInf_div_ne_zero_of_all_int hq0 hq1 ha0 ha)).mul_left ‖1 - a‖⁻¹
  refine hs.congr fun n ↦ ?_
  rw [psi11Ratio_mul_self hq0 ha n, div_mul_eq_mul_div, mul_div_assoc, norm_mul,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h1a)]

/-- Summability of the bilateral Lambert series $\sum_{n \in \mathbb{Z}} \frac{z^n}{1 - a q^n}$ on
$\lVert q \rVert < \lVert z \rVert < 1$. -/
theorem summable_bilateral_lambert {a q z : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖) (hz1 : ‖z‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ n : ℤ, 1 - a * q ^ n ≠ 0) :
    Summable fun n : ℤ ↦ z ^ n / (1 - a * q ^ n) :=
  (summable_norm_bilateral_lambert hq0 hqz hz1 ha0 ha).of_norm

/-- **Jordan--Kronecker / Ramanujan bilateral Lambert summation** (`tsum` form) on $\mathbb{C}$:
for $q \ne 0$, $\lVert q \rVert < \lVert z \rVert < 1$, $a \ne 0$, and $1 - a q^n \ne 0$ for all
$n \in \mathbb{Z}$,
\[
  \sum_{n \in \mathbb{Z}} \frac{z^n}{1 - a q^n}
  = \frac{(a z; q)_\infty (q / (a z); q)_\infty (q; q)_\infty^2}
         {(a; q)_\infty (q / a; q)_\infty (z; q)_\infty (q / z; q)_\infty}.
\] -/
theorem tsum_bilateral_lambert {a q z : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖) (hz1 : ‖z‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ n : ℤ, 1 - a * q ^ n ≠ 0) :
    (∑' n : ℤ, z ^ n / (1 - a * q ^ n)) =
      TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q *
        TauCeti.qPochhammerInf q q ^ 2 /
      (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (q / a) q *
        TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q) := by
  have hq1 : ‖q‖ < 1 := hqz.trans hz1
  have hbz : ‖a * q‖ < ‖a * z‖ := by
    rw [norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left hqz (norm_pos_iff.mpr ha0)
  have h1a : 1 - a ≠ 0 := by simpa using ha 0
  have hpsi := tsum_ramanujan_psi11 hq0 hq1 ha0 hbz hz1
    (qPochhammerInf_mul_ne_zero_of_all_int hq1 ha)
    (qPochhammerInf_div_ne_zero_of_all_int hq0 hq1 ha0 ha)
  have hlhs : (∑' n : ℤ, psi11Ratio a (a * q) q n * z ^ n) =
      (1 - a) * ∑' n : ℤ, z ^ n / (1 - a * q ^ n) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [psi11Ratio_mul_self hq0 ha n]; ring
  rw [hlhs, mul_div_cancel_left₀ q ha0, mul_div_mul_left q z ha0] at hpsi
  have ha_shift := TauCeti.qPochhammerInf_eq_mul_shift hq1 a
  calc (∑' n : ℤ, z ^ n / (1 - a * q ^ n))
      = ((1 - a) * ∑' n : ℤ, z ^ n / (1 - a * q ^ n)) / (1 - a) :=
        (mul_div_cancel_left₀ _ h1a).symm
    _ = _ := by
        rw [hpsi, div_div, sq (TauCeti.qPochhammerInf q q), ha_shift]
        congr 1 <;> ring

/-- **Jordan--Kronecker / Ramanujan bilateral Lambert summation** (`HasSum` form) on $\mathbb{C}$.
-/
theorem hasSum_bilateral_lambert {a q z : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖) (hz1 : ‖z‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ n : ℤ, 1 - a * q ^ n ≠ 0) :
    HasSum (fun n : ℤ ↦ z ^ n / (1 - a * q ^ n))
      (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q *
        TauCeti.qPochhammerInf q q ^ 2 /
      (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (q / a) q *
        TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q)) :=
  tsum_bilateral_lambert hq0 hqz hz1 ha0 ha ▸
    (summable_bilateral_lambert hq0 hqz hz1 ha0 ha).hasSum

/-- Outer-boundary sharpness of the annulus $\lVert q \rVert < \lVert z \rVert < 1$: whenever
$\lVert q \rVert < 1$ and $1 \le \lVert z \rVert$, the bilateral Lambert series
$\sum_{n \in \mathbb{Z}} \frac{z^n}{1 - a q^n}$ fails to be summable. -/
theorem not_summable_bilateral_lambert_of_one_le_norm (a : ℂ) {q z : ℂ} (hq1 : ‖q‖ < 1)
    (hz : 1 ≤ ‖z‖) :
    ¬ Summable fun n : ℤ ↦ z ^ n / (1 - a * q ^ n) := by
  intro hs
  have hs_nat : Summable fun n : ℕ ↦ z ^ n / (1 - a * q ^ n) :=
    (hs.comp_injective Nat.cast_injective).congr fun n ↦ by simp
  have hzero : Filter.Tendsto (fun n : ℕ ↦ ‖z ^ n / (1 - a * q ^ n)‖) Filter.atTop (nhds 0) := by
    simpa using hs_nat.tendsto_atTop_zero.norm
  have hden : Filter.Tendsto (fun n : ℕ ↦ ‖1 - a * q ^ n‖) Filter.atTop (nhds 1) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ a * q ^ n) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1)
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub hpow).norm
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) ≤ ‖z ^ n / (1 - a * q ^ n)‖ := by
    filter_upwards [hden.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hden.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn2 hn0
    rw [norm_div, norm_pow]
    calc (1 / 2 : ℝ) ≤ 1 / ‖1 - a * q ^ n‖ :=
          div_le_div_of_nonneg_left zero_le_one hn0 hn2.le
      _ ≤ ‖z‖ ^ n / ‖1 - a * q ^ n‖ :=
          div_le_div_of_nonneg_right (one_le_pow₀ hz) hn0.le
  have hbad : (1 / 2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hzero hev
  norm_num at hbad

/-- Inner-boundary sharpness of the annulus $\lVert q \rVert < \lVert z \rVert < 1$: whenever
$\lVert q \rVert < 1$, $a \ne 0$, $z \ne 0$, and $\lVert z \rVert \le \lVert q \rVert$, the
bilateral Lambert series $\sum_{n \in \mathbb{Z}} \frac{z^n}{1 - a q^n}$ fails to be summable. -/
theorem not_summable_bilateral_lambert_of_norm_le {a q z : ℂ} (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hz0 : z ≠ 0) (hzq : ‖z‖ ≤ ‖q‖) :
    ¬ Summable fun n : ℤ ↦ z ^ n / (1 - a * q ^ n) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hz0).trans_le hzq)
  intro hs
  have hs_neg : Summable fun m : ℕ ↦ z ^ Int.negSucc m / (1 - a * q ^ Int.negSucc m) :=
    hs.comp_injective (@Int.negSucc.inj)
  have hzero : Filter.Tendsto
      (fun m : ℕ ↦ ‖z ^ Int.negSucc m / (1 - a * q ^ Int.negSucc m)‖) Filter.atTop (nhds 0) := by
    simpa using hs_neg.tendsto_atTop_zero.norm
  have hden : Filter.Tendsto (fun m : ℕ ↦ ‖q ^ (m + 1) - a‖) Filter.atTop (nhds ‖a‖) := by
    have hpow : Filter.Tendsto (fun m : ℕ ↦ q ^ (m + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).comp (Filter.tendsto_add_atTop_nat 1)
    simpa using (hpow.sub (tendsto_const_nhds (x := a))).norm
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hqz_ge : 1 ≤ ‖q / z‖ := by
    rw [norm_div]; exact (one_le_div (norm_pos_iff.mpr hz0)).mpr hzq
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      1 / (2 * ‖a‖) ≤ ‖z ^ Int.negSucc m / (1 - a * q ^ Int.negSucc m)‖ := by
    filter_upwards [hden.eventually (gt_mem_nhds (show ‖a‖ < 2 * ‖a‖ by linarith)),
      hden.eventually (lt_mem_nhds (half_lt_self ha_pos))] with m hm2 hm0
    have hden_pos : 0 < ‖q ^ (m + 1) - a‖ := (half_pos ha_pos).trans hm0
    have hrewrite : z ^ Int.negSucc m / (1 - a * q ^ Int.negSucc m) =
        (q / z) ^ (m + 1) / (q ^ (m + 1) - a) := by
      rw [zpow_negSucc, zpow_negSucc, div_pow]
      field_simp [pow_ne_zero (m + 1) hq0, pow_ne_zero (m + 1) hz0]
    rw [hrewrite, norm_div, norm_pow]
    calc 1 / (2 * ‖a‖) ≤ 1 / ‖q ^ (m + 1) - a‖ :=
          div_le_div_of_nonneg_left zero_le_one hden_pos hm2.le
      _ ≤ ‖q / z‖ ^ (m + 1) / ‖q ^ (m + 1) - a‖ :=
          div_le_div_of_nonneg_right (one_le_pow₀ hqz_ge) hden_pos.le
  have hbad : 1 / (2 * ‖a‖) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hzero hev
  linarith [div_pos one_pos (mul_pos two_pos ha_pos)]

end BilateralLambert

/-! ### Concrete non-vacuity, cancellation, and sharpness witnesses -/

section Witnesses

private lemma one_sub_half_mul_pow_ne_zero {q : ℂ} (hq_lt : ‖q‖ < 1) (hq_inv : 2 < ‖q⁻¹‖)
    (n : ℤ) :
    1 - (1 / 2 : ℂ) * q ^ n ≠ 0 := by
  cases n with
  | ofNat k =>
    intro h
    have hlt : ‖(1 / 2 : ℂ) * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (norm_nonneg q) hq_lt.le)).trans_lt (by norm_num)
    rw [Int.ofNat_eq_natCast, zpow_natCast] at h
    rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  | negSucc m =>
    intro h
    have hgt : 1 < ‖(1 / 2 : ℂ) * q ^ Int.negSucc m‖ := by
      rw [zpow_negSucc, ← inv_pow, norm_mul, norm_pow]
      have hpow : (2 : ℝ) < ‖q⁻¹‖ ^ (m + 1) :=
        hq_inv.trans_le (le_self_pow₀ (by linarith) (Nat.succ_ne_zero m))
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      linarith
    rw [(sub_eq_zero.mp h).symm, norm_one] at hgt
    exact lt_irrefl 1 hgt

/-- Concrete convergent nonzero witness on $\mathbb{C}$ for Ramanujan's ${}_1\psi_1$ summation at
$(a, b, q, z) = (1 / 2, 1 / 32, 1 / 16, 1 / 4)$, proving both the closed-form infinite-product
evaluation and nonvanishing of the bilateral sum. -/
theorem tsum_ramanujan_psi11_witness :
    (∑' n : ℤ, psi11Ratio (1 / 2 : ℂ) (1 / 32) (1 / 16) n * (1 / 4 : ℂ) ^ n) =
      TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 16) *
        TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 16) *
        TauCeti.qPochhammerInf (1 / 16 : ℂ) (1 / 16) *
        TauCeti.qPochhammerInf (1 / 16 : ℂ) (1 / 16) /
      (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 16) *
        TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 16) *
        TauCeti.qPochhammerInf (1 / 32 : ℂ) (1 / 16) *
        TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 16)) ∧
      (∑' n : ℤ, psi11Ratio (1 / 2 : ℂ) (1 / 32) (1 / 16) n * (1 / 4 : ℂ) ^ n) ≠ 0 := by
  have hq : ‖(1 / 16 : ℂ)‖ < 1 := by norm_num
  have hb_inf : TauCeti.qPochhammerInf (1 / 32 : ℂ) (1 / 16) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hqa_inf : TauCeti.qPochhammerInf ((1 / 16 : ℂ) / (1 / 2)) (1 / 16) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have heval := tsum_ramanujan_psi11 (a := (1 / 2 : ℂ)) (b := 1 / 32) (q := 1 / 16) (z := 1 / 4)
    (by norm_num) hq (by norm_num) (by norm_num) (by norm_num) hb_inf hqa_inf
  norm_num at heval
  refine ⟨heval, ?_⟩
  rw [heval]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)))
      hb_inf)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)))

/-- Concrete convergent nonzero witness on $\mathbb{C}$ for the bilateral Lambert summation at
$(a, q, z) = (1 / 2, 1 / 16, 1 / 4)$, proving both the closed-form evaluation and nonvanishing of
the bilateral sum. -/
theorem tsum_bilateral_lambert_witness :
    (∑' n : ℤ, (1 / 4 : ℂ) ^ n / (1 - (1 / 2 : ℂ) * (1 / 16 : ℂ) ^ n)) =
      TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 16) *
        TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 16) *
        TauCeti.qPochhammerInf (1 / 16 : ℂ) (1 / 16) ^ 2 /
      (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 16) *
        TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 16) *
        TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 16) *
        TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 16)) ∧
      (∑' n : ℤ, (1 / 4 : ℂ) ^ n / (1 - (1 / 2 : ℂ) * (1 / 16 : ℂ) ^ n)) ≠ 0 := by
  have hq : ‖(1 / 16 : ℂ)‖ < 1 := by norm_num
  have ha : ∀ n : ℤ, 1 - (1 / 2 : ℂ) * (1 / 16 : ℂ) ^ n ≠ 0 :=
    one_sub_half_mul_pow_ne_zero hq (by norm_num)
  have heval := tsum_bilateral_lambert (a := (1 / 2 : ℂ)) (q := 1 / 16) (z := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha
  norm_num at heval
  refine ⟨heval, ?_⟩
  rw [heval]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)))
      (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)))

/-- Concrete bilateral cancellation witness on $\mathbb{C}$ for Ramanujan's ${}_1\psi_1$ series at
$(a, b, q, z) = (1 / 2, 1 / 16, 1 / 8, 1 / 4)$ (where $a z = q$, so $(q / (a z); q)_\infty =
(1; 1 / 8)_\infty = 0$): the series is absolutely summable and its bilateral sum vanishes. -/
theorem tsum_ramanujan_psi11_zero_witness :
    Summable (fun n : ℤ ↦ ‖psi11Ratio (1 / 2 : ℂ) (1 / 16) (1 / 8) n * (1 / 4 : ℂ) ^ n‖) ∧
      (∑' n : ℤ, psi11Ratio (1 / 2 : ℂ) (1 / 16) (1 / 8) n * (1 / 4 : ℂ) ^ n) = 0 := by
  have hq : ‖(1 / 8 : ℂ)‖ < 1 := by norm_num
  have hb_inf : TauCeti.qPochhammerInf (1 / 16 : ℂ) (1 / 8) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hqa_inf : TauCeti.qPochhammerInf ((1 / 8 : ℂ) / (1 / 2)) (1 / 8) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  refine ⟨summable_norm_ramanujan_psi11 hq (by norm_num) (by norm_num) hb_inf hqa_inf, ?_⟩
  rw [tsum_ramanujan_psi11 (by norm_num) hq (by norm_num) (by norm_num) (by norm_num)
    hb_inf hqa_inf]
  norm_num [TauCeti.qPochhammerInf_one_left]

/-- Concrete bilateral cancellation witness on $\mathbb{C}$ for the bilateral Lambert series at
$(a, q, z) = (1 / 2, 1 / 8, 1 / 4)$ (where $a z = q$): the series is absolutely summable and its
positive and negative tails cancel to $0$. -/
theorem tsum_bilateral_lambert_zero_witness :
    Summable (fun n : ℤ ↦ ‖(1 / 4 : ℂ) ^ n / (1 - (1 / 2 : ℂ) * (1 / 8 : ℂ) ^ n)‖) ∧
      (∑' n : ℤ, (1 / 4 : ℂ) ^ n / (1 - (1 / 2 : ℂ) * (1 / 8 : ℂ) ^ n)) = 0 := by
  have hq : ‖(1 / 8 : ℂ)‖ < 1 := by norm_num
  have ha : ∀ n : ℤ, 1 - (1 / 2 : ℂ) * (1 / 8 : ℂ) ^ n ≠ 0 :=
    one_sub_half_mul_pow_ne_zero hq (by norm_num)
  refine ⟨summable_norm_bilateral_lambert (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ha, ?_⟩
  rw [tsum_bilateral_lambert (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha]
  norm_num [TauCeti.qPochhammerInf_one_left]

/-- Concrete outer-boundary divergence witness: at $(a, q, z) = (1 / 2, 1 / 8, 1)$ on
$\mathbb{C}$, the bilateral Lambert series $\sum_{n \in \mathbb{Z}} \frac{z^n}{1 - a q^n}$ is not
summable. -/
theorem not_summable_bilateral_lambert_at_one :
    ¬ Summable fun n : ℤ ↦ (1 : ℂ) ^ n / (1 - (1 / 2 : ℂ) * (1 / 8 : ℂ) ^ n) :=
  not_summable_bilateral_lambert_of_one_le_norm (1 / 2 : ℂ) (by norm_num) (by norm_num)

end Witnesses

end QCalculus
