module

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Complex $q$-Gamma Function and its Classical Limit

Foundational Layer 3 development of Jackson's complex $q$-Gamma function
$\Gamma_q(z) = (1 - q)^{1 - z} \frac{(q; q)_\infty}{(q^z; q)_\infty}$ on the right half-plane
$\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$ for $q \in (0, 1)$, built on
`TauCeti.qPochhammerInf`, `QCalculus.qGammaNat`, and `Complex.Gamma`:

1. **Definition and basic API**: `QCalculus.qGamma`, unit evaluation `qGamma_one`,
   $q$-functional equation `qGamma_add_one`, agreement with `QCalculus.qGammaNat` at positive
   integers (`qGamma_natCast_add_one`), nonvanishing (`qGamma_ne_zero`), infinite $q$-Pochhammer
   ratio identity (`qPochhammerInf_cpow_div_eq_qGamma_div`), and continuity on the right half-plane
   (`continuousOn_qGamma`).
2. **Euler infinite products**: exact infinite-product representations for both $\Gamma_q(z)$
   (`qGamma_eq_inv_mul_tprod`) and $\Gamma(z)$ (`Gamma_eq_inv_mul_tprod`) on
   $\{\mathrm{Re}(z) > 0\}$, proved via telescoping partial products and `Complex.GammaSeq`.
3. **Locally uniform classical limit $q \to 1^-$**: uniform convergence
   $\Gamma_q \to \Gamma$ on every compact subset $K \subseteq \{\mathrm{Re}(z) > 0\}$
   (`tendstoUniformlyOn_qGamma`), its pointwise specialization (`tendsto_qGamma`), and the
   uniform balanced $q$-Pochhammer ratio limit along vertical lines
   (`tendstoUniformlyOn_qPochhammerInf_cpow_div`).
4. **Non-vacuity and separation witnesses**: explicit evaluations $\Gamma_{1/2}(1) = 1$,
   $\Gamma_{1/2}(3) = 3/2$, and $\Gamma_{1/2}(3) \ne \Gamma(3)$.

## Main declarations

* `QCalculus.qGamma`, `QCalculus.qGamma_def`, `QCalculus.qGamma_one`, `QCalculus.qGamma_add_one`,
  `QCalculus.qGamma_natCast_add_one`, `QCalculus.qGamma_ne_zero`,
  `QCalculus.qPochhammerInf_cpow_div_eq_qGamma_div`, `QCalculus.continuousOn_qGamma`.
* `QCalculus.qGamma_eq_inv_mul_tprod`, `QCalculus.Gamma_eq_inv_mul_tprod`.
* `QCalculus.tendstoUniformlyOn_qGamma`, `QCalculus.tendsto_qGamma`,
  `QCalculus.tendstoUniformlyOn_qPochhammerInf_cpow_div`.
* `QCalculus.qGamma_one_half_one`, `QCalculus.qGamma_one_half_three`,
  `QCalculus.qGamma_one_half_three_ne_Gamma`.

## References

* Aswathy KR, Rickmoy Samanta, *Collective Dynamics of Vortex Clusters in Compact Fluid Domains:
  From Pair Interactions to a Quadrupole Description*, arXiv:2604.07373 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

open Filter Finset
open scoped Topology

/-! ### Definition and basic properties of the complex $q$-Gamma function -/

section Basic

/-- Jackson's complex $q$-Gamma function
$\Gamma_q(z) = (1 - q)^{1 - z} \frac{(q; q)_\infty}{(q^z; q)_\infty}$ for $q \in \mathbb{R}$
and $z \in \mathbb{C}$. -/
noncomputable def qGamma (q : ℝ) (z : ℂ) : ℂ :=
  ((1 - q : ℝ) : ℂ) ^ (1 - z) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) /
    TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ)

/-- Defining quotient formula for `QCalculus.qGamma`. -/
theorem qGamma_def (q : ℝ) (z : ℂ) :
    qGamma q z =
      ((1 - q : ℝ) : ℂ) ^ (1 - z) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) /
        TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) := rfl

private lemma norm_ofReal_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg hq0.le]; exact hq1

private lemma norm_cpow_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re) :
    ‖(q : ℂ) ^ z‖ < 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]
  exact Real.rpow_lt_one hq0.le hq1 hz

private lemma qPochhammerInf_cpow_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : 0 < z.re) : TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1)
    (norm_cpow_lt_one hq0 hq1 hz)

/-- Unit evaluation $\Gamma_q(1) = 1$ for $0 < q < 1$. -/
@[simp, grind =]
theorem qGamma_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : qGamma q 1 = 1 := by
  have hq : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  rw [qGamma_def, sub_self, Complex.cpow_zero, one_mul, Complex.cpow_one]
  exact div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

/-- Functional equation $\Gamma_q(z + 1) = \frac{1 - q^z}{1 - q}\,\Gamma_q(z)$ for $0 < q < 1$
and $\mathrm{Re}(z) > 0$. -/
theorem qGamma_add_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re) :
    qGamma q (z + 1) = ((1 - (q : ℂ) ^ z) / (1 - (q : ℂ))) * qGamma q z := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hpow : ((1 - q : ℝ) : ℂ) ^ (1 - (z + 1)) = ((1 - q : ℝ) : ℂ) ^ (1 - z) / (1 - (q : ℂ)) := by
    rw [show (1 : ℂ) - (z + 1) = (1 - z) - 1 by ring, Complex.cpow_sub _ _ h1q_ne, Complex.cpow_one]
    push_cast; rfl
  have hqz : (q : ℂ) ^ (z + 1) = (q : ℂ) ^ z * (q : ℂ) := by
    rw [Complex.cpow_add _ _ hq_ne, Complex.cpow_one]
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq_norm ((q : ℂ) ^ z)
  have h1qz_ne : 1 - (q : ℂ) ^ z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt := norm_cpow_lt_one hq0 hq1 hz
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hpoch_z1 : TauCeti.qPochhammerInf ((q : ℂ) ^ z * (q : ℂ)) (q : ℂ) ≠ 0 := by
    rw [← hqz]; exact qPochhammerInf_cpow_ne_zero hq0 hq1 (by simp; linarith)
  have h1q_ne' : (1 : ℂ) - (q : ℂ) ≠ 0 := by simpa using h1q_ne
  rw [qGamma_def, qGamma_def, hpow, hqz, hshift]
  field_simp [h1q_ne', h1qz_ne, hpoch_z1]

/-- Agreement with `QCalculus.qGammaNat` at positive integers:
$\Gamma_q(n + 1) = [n]_q!$ for $0 < q < 1$ and $n \in \mathbb{N}$. -/
theorem qGamma_natCast_add_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    qGamma q (n + 1 : ℕ) = qGammaNat (q : ℂ) (n + 1) := by
  induction n with
  | zero => simpa using qGamma_one hq0 hq1
  | succ n ih =>
    have hre : 0 < (((n + 1 : ℕ) : ℂ)).re := by rw [Complex.natCast_re]; positivity
    have hq_ne : (q : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hq1.ne
    rw [show ((n + 1 + 1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      qGamma_add_one hq0 hq1 hre, ih, Complex.cpow_natCast, ← qInt_eq_one_sub_pow_div hq_ne,
      qGammaNat_succ, qGammaNat_succ, QAnalogue.qFactorial_succ, mul_comm]

/-- Nonvanishing of $\Gamma_q(z)$ on the right half-plane $\mathrm{Re}(z) > 0$ for $0 < q < 1$. -/
theorem qGamma_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re) :
    qGamma q z ≠ 0 := by
  have hq : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  rw [qGamma_def]
  refine div_ne_zero (mul_ne_zero ?_ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))
    (qPochhammerInf_cpow_ne_zero hq0 hq1 hz)
  rw [Complex.cpow_def_of_ne_zero h1q_ne]
  exact Complex.exp_ne_zero _

/-- Infinite $q$-Pochhammer ratio identity in terms of `QCalculus.qGamma`:
for $0 < q < 1$ and $\mathrm{Re}(x), \mathrm{Re}(y) > 0$,
$\frac{(q^x; q)_\infty}{(q^y; q)_\infty} = (1 - q)^{y - x} \frac{\Gamma_q(y)}{\Gamma_q(x)}$. -/
theorem qPochhammerInf_cpow_div_eq_qGamma_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x y : ℂ}
    (hx : 0 < x.re) (hy : 0 < y.re) :
    TauCeti.qPochhammerInf ((q : ℂ) ^ x) (q : ℂ) /
        TauCeti.qPochhammerInf ((q : ℂ) ^ y) (q : ℂ) =
      ((1 - q : ℝ) : ℂ) ^ (y - x) * (qGamma q y / qGamma q x) := by
  have hq : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have hpq : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hpx : TauCeti.qPochhammerInf ((q : ℂ) ^ x) (q : ℂ) ≠ 0 :=
    qPochhammerInf_cpow_ne_zero hq0 hq1 hx
  have hpy : TauCeti.qPochhammerInf ((q : ℂ) ^ y) (q : ℂ) ≠ 0 :=
    qPochhammerInf_cpow_ne_zero hq0 hq1 hy
  have hpow : ((1 - q : ℝ) : ℂ) ^ (y - x) * ((1 - q : ℝ) : ℂ) ^ (1 - y) =
      ((1 - q : ℝ) : ℂ) ^ (1 - x) := by
    rw [← Complex.cpow_add _ _ h1q_ne]; congr 1; ring
  have hpow_x : ((1 - q : ℝ) : ℂ) ^ (1 - x) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1q_ne]; exact Complex.exp_ne_zero _
  rw [qGamma_def, qGamma_def]
  field_simp [hpq, hpx, hpy, hpow_x]
  exact hpow.symm

/-- Continuity of $z \mapsto \Gamma_q(z)$ on the right half-plane $\{z \in \mathbb{C} :
\mathrm{Re}(z) > 0\}$ for $0 < q < 1$. -/
theorem continuousOn_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContinuousOn (qGamma q) {z : ℂ | 0 < z.re} := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have hpow1 : Continuous fun z : ℂ ↦ ((1 - q : ℝ) : ℂ) ^ (1 - z) :=
    Continuous.congr (by fun_prop) fun z ↦ (Complex.cpow_def_of_ne_zero h1q_ne (1 - z)).symm
  have hpowq : Continuous fun z : ℂ ↦ (q : ℂ) ^ z :=
    Continuous.congr (by fun_prop) fun z ↦ (Complex.cpow_def_of_ne_zero hq_ne z).symm
  have hden : Continuous fun z : ℂ ↦ TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) :=
    (TauCeti.continuous_qPochhammerInf_left hq_norm).comp hpowq
  have hnum : Continuous fun z : ℂ ↦
      ((1 - q : ℝ) : ℂ) ^ (1 - z) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) :=
    hpow1.mul continuous_const
  exact (hnum.continuousOn.div hden.continuousOn
    fun z hz ↦ qPochhammerInf_cpow_ne_zero hq0 hq1 hz).congr fun _ _ ↦ rfl

end Basic

/-! ### Euler infinite-product representations of $\Gamma_q$ and $\Gamma$ -/

section EulerProducts

private noncomputable def eulerWeight (q : ℝ) (k : ℕ) : ℝ :=
  q ^ k * (1 - q) / (1 - q ^ k)

private noncomputable def qBracket (q : ℝ) (z : ℂ) : ℂ :=
  (1 - (q : ℂ) ^ z) / (1 - (q : ℂ))

private noncomputable def qGammaLogTerm (q : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  z * Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) -
    Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z)

private noncomputable def gammaLogTerm (z : ℂ) (k : ℕ) : ℂ :=
  z * Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) -
    Complex.log (1 + z / ((k + 1 : ℕ) : ℂ))

private lemma eulerWeight_eq_div_qInt {q : ℝ} (hq1 : q < 1) (k : ℕ) :
    eulerWeight q k = q ^ k / QAnalogue.qInt q k := by
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  rw [eulerWeight, ← QAnalogue.one_sub_mul_qInt, mul_comm (1 - q), mul_div_mul_right _ _ h1q]

private lemma eulerWeight_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 0 < k) :
    0 < eulerWeight q k := by
  rw [eulerWeight_eq_div_qInt hq1]
  exact div_pos (pow_pos hq0 k) (qInt_pos hq0.le hk)

private lemma eulerWeight_lt_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 0 < k) :
    eulerWeight q k < 1 / (k : ℝ) := by
  rw [eulerWeight_eq_div_qInt hq1, div_lt_div_iff₀ (qInt_pos hq0.le hk) (by positivity), one_mul]
  have hlt : (k : ℝ) * q ^ k < QAnalogue.qInt q k := by
    rw [QAnalogue.qInt_def]
    calc (k : ℝ) * q ^ k = ∑ _j ∈ range k, q ^ k := by simp [sum_const]
      _ < ∑ j ∈ range k, q ^ j :=
        sum_lt_sum (fun j hj ↦ pow_le_pow_of_le_one hq0.le hq1.le (mem_range.mp hj).le)
          ⟨0, mem_range.mpr hk, by rw [pow_zero]; exact pow_lt_one₀ hq0.le hq1 hk.ne'⟩
  linarith

private lemma eulerWeight_le_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    eulerWeight q (k + 1) ≤ q ^ (k + 1) := by
  rw [eulerWeight_eq_div_qInt hq1]
  have hge1 : (1 : ℝ) ≤ QAnalogue.qInt q (k + 1) := by
    rw [QAnalogue.qInt_succ']
    have hnn : 0 ≤ QAnalogue.qInt q k := by
      rw [QAnalogue.qInt_def]; exact sum_nonneg fun _ _ ↦ pow_nonneg hq0.le _
    linarith [mul_nonneg hq0.le hnn]
  exact div_le_self (pow_nonneg hq0.le _) hge1

private lemma summable_eulerWeight {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun k : ℕ ↦ eulerWeight q (k + 1) := by
  have hgeom : Summable fun k : ℕ ↦ q ^ (k + 1) := by
    simpa only [pow_succ'] using (summable_geometric_of_lt_one hq0.le hq1).mul_left q
  exact hgeom.of_nonneg_of_le (fun k ↦ (eulerWeight_pos hq0 hq1 (Nat.succ_pos k)).le)
    (eulerWeight_le_pow hq0 hq1)

private lemma one_add_eulerWeight {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    1 + eulerWeight q (k + 1) = (1 - q ^ (k + 2)) / (1 - q ^ (k + 1)) := by
  have hden : 1 - q ^ (k + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))).ne'
  rw [eulerWeight]; field_simp [hden]; ring

private lemma one_add_eulerWeight_mul_qBracket {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ)
    (k : ℕ) :
    1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z =
      (1 - (q : ℂ) ^ z * (q : ℂ) ^ (k + 1)) / (1 - (q : ℂ) ^ (k + 1)) := by
  have h1q : (1 : ℂ) - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne).symm
  have h1qk : (1 : ℂ) - (q : ℂ) ^ (k + 1) ≠ 0 := by
    have hpos : 0 < 1 - q ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))
    exact_mod_cast hpos.ne'
  rw [eulerWeight, qBracket]; push_cast; field_simp [h1q, h1qk]; ring

private lemma one_add_eulerWeight_mul_qBracket_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z ≠ 0 := by
  rw [one_add_eulerWeight_mul_qBracket hq0 hq1 z k]
  have h1qk : (1 : ℂ) - (q : ℂ) ^ (k + 1) ≠ 0 := by
    have hpos : 0 < 1 - q ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))
    exact_mod_cast hpos.ne'
  refine div_ne_zero (sub_ne_zero.mpr fun h ↦ ?_) h1qk
  have hlt : ‖(q : ℂ) ^ z * (q : ℂ) ^ (k + 1)‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hq0.le]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ hq0.le hq1.le)).trans_lt (norm_cpow_lt_one hq0 hq1 hz)
  rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma cexp_qGammaLogTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re)
    (k : ℕ) :
    Complex.exp (qGammaLogTerm q z k) =
      (1 + (eulerWeight q (k + 1) : ℂ)) ^ z /
        (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) := by
  have h1w : (1 : ℂ) + (eulerWeight q (k + 1) : ℂ) ≠ 0 := by
    have hpos : 0 < 1 + eulerWeight q (k + 1) :=
      add_pos zero_lt_one (eulerWeight_pos hq0 hq1 (Nat.succ_pos k))
    exact_mod_cast hpos.ne'
  rw [qGammaLogTerm, Complex.exp_sub, Complex.exp_log
    (one_add_eulerWeight_mul_qBracket_ne_zero hq0 hq1 hz k),
    Complex.cpow_def_of_ne_zero h1w, mul_comm z]

private lemma summable_qGammaLogTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    Summable (qGammaLogTerm q z) := by
  have hw : Summable fun k : ℕ ↦ (eulerWeight q (k + 1) : ℂ) :=
    Complex.summable_ofReal.mpr (summable_eulerWeight hq0 hq1)
  exact ((Complex.summable_log_one_add_of_summable hw).mul_left z).sub
    (Complex.summable_log_one_add_of_summable (hw.mul_right (qBracket q z)))

private lemma hasProd_qGamma_euler {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re) :
    HasProd
      (fun k : ℕ ↦ (1 + (eulerWeight q (k + 1) : ℂ)) ^ z /
        (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z))
      (Complex.exp (∑' k : ℕ, qGammaLogTerm q z k)) :=
  (summable_qGammaLogTerm hq0 hq1 z).hasSum.cexp.congr fun _ ↦
    prod_congr rfl fun k _ ↦ cexp_qGammaLogTerm hq0 hq1 hz k

private lemma prod_one_add_eulerWeight_cpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) (N : ℕ) :
    ∏ k ∈ range N, (1 + (eulerWeight q (k + 1) : ℂ)) ^ z =
      (((1 - q ^ (N + 1)) / (1 - q) : ℝ) : ℂ) ^ z := by
  induction N with
  | zero =>
    have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
    simp [div_self h1q]
  | succ N ih =>
    rw [prod_range_succ, ih]
    have hstep : (1 : ℂ) + (eulerWeight q (N + 1) : ℂ) =
        (((1 - q ^ (N + 2)) / (1 - q ^ (N + 1)) : ℝ) : ℂ) := by
      exact_mod_cast one_add_eulerWeight hq0 hq1 N
    rw [hstep]
    have hpos1 : 0 < (1 - q ^ (N + 1)) / (1 - q) :=
      div_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero N))) (sub_pos.mpr hq1)
    rw [← Complex.ofReal_mul_cpow hpos1.le, ← Complex.ofReal_mul]
    congr 2
    have hden : 1 - q ^ (N + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero N))).ne'
    field_simp [hden]

private lemma partial_euler_prod_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : 0 < z.re) (N : ℕ) :
    (qBracket q z)⁻¹ *
        ∏ k ∈ range N,
          (1 + (eulerWeight q (k + 1) : ℂ)) ^ z /
            (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) =
      ((1 - q : ℝ) : ℂ) ^ (1 - z) * ((1 - q ^ (N + 1) : ℝ) : ℂ) ^ z *
        (TauCeti.qPochhammer (q : ℂ) (q : ℂ) N /
          TauCeti.qPochhammer ((q : ℂ) ^ z) (q : ℂ) (N + 1)) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1q_pos.ne'
  have h1q_ne' : (1 : ℂ) - (q : ℂ) ≠ 0 := by simpa using h1q_ne
  have h1qz_ne : 1 - (q : ℂ) ^ z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt := norm_cpow_lt_one hq0 hq1 hz
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hden_prod :
      ∏ k ∈ range N, (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) =
        TauCeti.qPochhammer ((q : ℂ) ^ z * (q : ℂ)) (q : ℂ) N /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) N := by
    calc
      ∏ k ∈ range N, (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z)
          = ∏ k ∈ range N, ((1 - (q : ℂ) ^ z * (q : ℂ) ^ (k + 1)) / (1 - (q : ℂ) ^ (k + 1))) :=
            prod_congr rfl fun k _ ↦ one_add_eulerWeight_mul_qBracket hq0 hq1 z k
      _ = (∏ k ∈ range N, (1 - (q : ℂ) ^ z * (q : ℂ) ^ (k + 1))) /
            ∏ k ∈ range N, (1 - (q : ℂ) ^ (k + 1)) := by rw [prod_div_distrib]
      _ = TauCeti.qPochhammer ((q : ℂ) ^ z * (q : ℂ)) (q : ℂ) N /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) N := by
            rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
            congr 1
            · refine prod_congr rfl fun k _ ↦ ?_; rw [pow_succ', mul_assoc]
            · refine prod_congr rfl fun k _ ↦ ?_; rw [pow_succ']
  have hcpow_split :
      ((1 - q : ℝ) : ℂ) ^ (1 - z) * ((1 - q ^ (N + 1) : ℝ) : ℂ) ^ z =
        ((1 - q : ℝ) : ℂ) * (((1 - q ^ (N + 1)) / (1 - q) : ℝ) : ℂ) ^ z := by
    have hmul : ((1 - q ^ (N + 1) : ℝ) : ℂ) ^ z =
        ((1 - q : ℝ) : ℂ) ^ z * (((1 - q ^ (N + 1)) / (1 - q) : ℝ) : ℂ) ^ z := by
      rw [← Complex.ofReal_mul_cpow h1q_pos.le, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ h1q_pos.ne']
    rw [hmul, ← mul_assoc, ← Complex.cpow_add _ _ h1q_ne, sub_add_cancel, Complex.cpow_one]
  have hpoch_q : TauCeti.qPochhammer (q : ℂ) (q : ℂ) N ≠ 0 :=
    qPochhammer_self_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) N
  have hpoch_qz : TauCeti.qPochhammer ((q : ℂ) ^ z * (q : ℂ)) (q : ℂ) N ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro k _ hk
    have hlt : ‖(q : ℂ) ^ z * (q : ℂ) * (q : ℂ) ^ k‖ < 1 := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hq0.le]
      have h1 : ‖(q : ℂ) ^ z‖ * q < 1 :=
        (mul_le_of_le_one_right (norm_nonneg _) hq1.le).trans_lt (norm_cpow_lt_one hq0 hq1 hz)
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1.le)).trans_lt h1
    rw [hk, norm_one] at hlt; exact lt_irrefl 1 hlt
  rw [prod_div_distrib, prod_one_add_eulerWeight_cpow hq0 hq1 z N, hden_prod,
    hcpow_split, TauCeti.qPochhammer_succ', qBracket]
  have h1q_cast : ((1 - q : ℝ) : ℂ) = 1 - (q : ℂ) := by push_cast; rfl
  rw [h1q_cast]
  field_simp [h1q_ne', h1qz_ne, hpoch_q, hpoch_qz]

private lemma qGamma_eq_inv_mul_exp_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : 0 < z.re) :
    qGamma q z = (qBracket q z)⁻¹ * Complex.exp (∑' k : ℕ, qGammaLogTerm q z k) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hlim1 := (tendsto_const_nhds (x := (qBracket q z)⁻¹)).mul
    (hasProd_qGamma_euler hq0 hq1 hz).tendsto_prod_nat
  have h1qn : Tendsto (fun N : ℕ ↦ ((1 - q ^ (N + 1) : ℝ) : ℂ) ^ z) atTop (𝓝 (1 : ℂ)) := by
    have hreal : Tendsto (fun N : ℕ ↦ 1 - q ^ (N + 1)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [Function.comp_def, sub_zero] using tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat 1))
    have hbase : Tendsto (fun N : ℕ ↦ ((1 - q ^ (N + 1) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto 1).comp hreal
    have hcont : ContinuousAt (fun w : ℂ ↦ w ^ z) 1 :=
      (Complex.hasStrictDerivAt_cpow_const Complex.one_mem_slitPlane).hasDerivAt.continuousAt
    simpa only [Function.comp_def, Complex.one_cpow] using hcont.tendsto.comp hbase
  have hpoch_num := TauCeti.tendsto_qPochhammer hq_norm (q : ℂ)
  have hpoch_den := (TauCeti.tendsto_qPochhammer hq_norm ((q : ℂ) ^ z)).comp
    (tendsto_add_atTop_nat 1)
  have hlim2 :
      Tendsto
        (fun N : ℕ ↦ ((1 - q : ℝ) : ℂ) ^ (1 - z) * ((1 - q ^ (N + 1) : ℝ) : ℂ) ^ z *
          (TauCeti.qPochhammer (q : ℂ) (q : ℂ) N /
            TauCeti.qPochhammer ((q : ℂ) ^ z) (q : ℂ) (N + 1)))
        atTop (𝓝 (qGamma q z)) := by
    have hcomb := ((tendsto_const_nhds (x := ((1 - q : ℝ) : ℂ) ^ (1 - z))).mul h1qn).mul
      (hpoch_num.div hpoch_den (qPochhammerInf_cpow_ne_zero hq0 hq1 hz))
    simpa only [Function.comp_def, Pi.div_apply, mul_one, ← mul_div_assoc, ← qGamma_def] using hcomb
  exact tendsto_nhds_unique hlim2 (hlim1.congr (partial_euler_prod_qGamma hq0 hq1 hz))

/-- Exact Euler infinite-product representation of `QCalculus.qGamma` on the right half-plane:
for $0 < q < 1$ and $\mathrm{Re}(z) > 0$,
$\Gamma_q(z) = [z]_q^{-1} \prod_{k=1}^\infty \frac{(1 + w_k)^z}{1 + w_k [z]_q}$,
where $w_k = \frac{q^k (1 - q)}{1 - q^k}$ and $[z]_q = \frac{1 - q^z}{1 - q}$. -/
theorem qGamma_eq_inv_mul_tprod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : 0 < z.re) :
    qGamma q z =
      ((1 - (q : ℂ) ^ z) / (1 - (q : ℂ)))⁻¹ *
        ∏' k : ℕ,
          (1 + ((q ^ (k + 1) * (1 - q) / (1 - q ^ (k + 1)) : ℝ) : ℂ)) ^ z /
            (1 + ((q ^ (k + 1) * (1 - q) / (1 - q ^ (k + 1)) : ℝ) : ℂ) *
              ((1 - (q : ℂ) ^ z) / (1 - (q : ℂ)))) := by
  rw [qGamma_eq_inv_mul_exp_tsum hq0 hq1 hz, ← (hasProd_qGamma_euler hq0 hq1 hz).tprod_eq]
  rfl

private lemma norm_log_one_add_sub_self_le_sq {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 := by
  have hu1 : ‖u‖ < 1 := hu.trans_lt one_half_lt_one
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sub_pos.mpr hu1) two_pos]; linarith
  refine (Complex.norm_log_one_add_sub_self_le hu1).trans ?_
  calc ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖u‖ ^ 2 := by ring

private lemma summable_gammaLogTerm (z : ℂ) : Summable (gammaLogTerm z) := by
  have hinv2 : Summable fun k : ℕ ↦ (‖z‖ + ‖z‖ ^ 2) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
    have hp : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact ((hp.comp_injective (add_left_injective 1)).mul_left (‖z‖ + ‖z‖ ^ 2)).congr fun k ↦ by
      simp [div_eq_mul_inv]
  refine hinv2.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (‖z‖ + 1))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk_gt : 2 * (‖z‖ + 1) < ((k + 1 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hk
    linarith
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1_half : ‖(1 : ℂ) / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_natCast, div_le_div_iff₀ hk_pos two_pos]
    linarith [norm_nonneg z]
  have hz_half : ‖z / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hk_pos two_pos]
    linarith [norm_nonneg z]
  have hsplit : gammaLogTerm z k =
      z * (Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) - 1 / ((k + 1 : ℕ) : ℂ)) -
        (Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)) - z / ((k + 1 : ℕ) : ℂ)) := by
    rw [gammaLogTerm]; ring
  rw [hsplit]
  calc
    ‖z * (Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) - 1 / ((k + 1 : ℕ) : ℂ)) -
        (Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)) - z / ((k + 1 : ℕ) : ℂ))‖
        ≤ ‖z‖ * ‖Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) - 1 / ((k + 1 : ℕ) : ℂ)‖ +
          ‖Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)) - z / ((k + 1 : ℕ) : ℂ)‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ ‖z‖ * ‖(1 : ℂ) / ((k + 1 : ℕ) : ℂ)‖ ^ 2 + ‖z / ((k + 1 : ℕ) : ℂ)‖ ^ 2 :=
          add_le_add
            (mul_le_mul_of_nonneg_left (norm_log_one_add_sub_self_le_sq h1_half) (norm_nonneg z))
            (norm_log_one_add_sub_self_le_sq hz_half)
    _ = (‖z‖ + ‖z‖ ^ 2) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [norm_div, norm_one, Complex.norm_natCast, norm_div, Complex.norm_natCast]; ring

private lemma div_natCast_re (z : ℂ) (k : ℕ) : (z / ((k : ℕ) : ℂ)).re = z.re / (k : ℝ) := by
  rw [show ((k : ℕ) : ℂ) = ((k : ℝ) : ℂ) by simp, Complex.div_ofReal_re]

private lemma cexp_gammaLogTerm {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    Complex.exp (gammaLogTerm z k) =
      (1 + 1 / ((k + 1 : ℕ) : ℂ)) ^ z / (1 + z / ((k + 1 : ℕ) : ℂ)) := by
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1_ne : (1 : ℂ) + 1 / ((k + 1 : ℕ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    rw [show (1 : ℂ) + 1 / ((k + 1 : ℕ) : ℂ) = ((1 + 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) by
      push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hz_ne : (1 : ℂ) + z / ((k + 1 : ℕ) : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, div_natCast_re, Complex.zero_re] at hre
    have : 0 < z.re / ((k + 1 : ℕ) : ℝ) := div_pos hz hk_pos
    linarith
  rw [gammaLogTerm, Complex.exp_sub, Complex.exp_log hz_ne, Complex.cpow_def_of_ne_zero h1_ne,
    mul_comm z]

private lemma hasProd_Gamma_euler {z : ℂ} (hz : 0 < z.re) :
    HasProd (fun k : ℕ ↦ (1 + 1 / ((k + 1 : ℕ) : ℂ)) ^ z / (1 + z / ((k + 1 : ℕ) : ℂ)))
      (Complex.exp (∑' k : ℕ, gammaLogTerm z k)) :=
  (summable_gammaLogTerm z).hasSum.cexp.congr fun _ ↦
    prod_congr rfl fun k _ ↦ cexp_gammaLogTerm hz k

private lemma prod_one_add_inv_cpow (z : ℂ) (N : ℕ) :
    ∏ k ∈ range N, (1 + 1 / ((k + 1 : ℕ) : ℂ)) ^ z = ((N + 1 : ℕ) : ℂ) ^ z := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ih]
    have hpos1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℂ) + 1 / ((N + 1 : ℕ) : ℂ) =
        ((((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    have hcast1 : ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) := by simp
    rw [hstep, hcast1, ← Complex.ofReal_mul_cpow hpos1.le, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hpos1.ne', Complex.ofReal_natCast]

private lemma partial_euler_prod_Gamma {z : ℂ} (hz : 0 < z.re) {N : ℕ} (hN : 0 < N) :
    z⁻¹ * ∏ k ∈ range N, (1 + 1 / ((k + 1 : ℕ) : ℂ)) ^ z / (1 + z / ((k + 1 : ℕ) : ℂ)) =
      ((((N + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ z * Complex.GammaSeq z N := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hrat_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
  have hfac : ∀ M : ℕ, ∏ k ∈ range M, ((k + 1 : ℕ) : ℂ) = (M.factorial : ℂ) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  have hden : ∏ k ∈ range N, (1 + z / ((k + 1 : ℕ) : ℂ)) =
      (∏ k ∈ range N, (z + ((k + 1 : ℕ) : ℂ))) / (N.factorial : ℂ) := by
    rw [← hfac N, ← prod_div_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk]; ring
  have hcpow : ((N + 1 : ℕ) : ℂ) ^ z =
      ((((N + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ z * (N : ℂ) ^ z := by
    have h1 : (N : ℂ) = ((N : ℝ) : ℂ) := by simp
    rw [h1, ← Complex.ofReal_mul_cpow hrat_pos.le, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hN_pos.ne']
    simp
  have hprod_shift : z * ∏ k ∈ range N, (z + ((k + 1 : ℕ) : ℂ)) =
      ∏ j ∈ range (N + 1), (z + (j : ℂ)) := by
    rw [prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
  rw [prod_div_distrib, prod_one_add_inv_cpow z N, hden, hcpow, Complex.GammaSeq, ← hprod_shift]
  have hprod_ne : ∏ k ∈ range N, (z + ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun k _ h ↦ ?_
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
  have hfac_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  field_simp [hz_ne, hprod_ne, hfac_ne]

private lemma Gamma_eq_inv_mul_exp_tsum {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z = z⁻¹ * Complex.exp (∑' k : ℕ, gammaLogTerm z k) := by
  have hlim1 := (tendsto_const_nhds (x := z⁻¹)).mul (hasProd_Gamma_euler hz).tendsto_prod_nat
  have hrat_tend :
      Tendsto (fun N : ℕ ↦ ((((N + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ z) atTop (𝓝 (1 : ℂ)) := by
    have hreal : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (1 : ℝ)) := by
        simpa only [add_zero] using tendsto_const_nhds.add
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast; field_simp [hN']
    have hcont : ContinuousAt (fun w : ℂ ↦ w ^ z) 1 :=
      (Complex.hasStrictDerivAt_cpow_const Complex.one_mem_slitPlane).hasDerivAt.continuousAt
    simpa only [Function.comp_def, Complex.ofReal_one, Complex.one_cpow] using
      hcont.tendsto.comp ((Complex.continuous_ofReal.tendsto 1).comp hreal)
  have hlim2 :
      Tendsto (fun N : ℕ ↦ ((((N + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ z * Complex.GammaSeq z N)
        atTop (𝓝 (Complex.Gamma z)) := by
    simpa only [one_mul] using hrat_tend.mul (Complex.GammaSeq_tendsto_Gamma z)
  have hlim1' :
      Tendsto (fun N : ℕ ↦ ((((N + 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ z * Complex.GammaSeq z N)
        atTop (𝓝 (z⁻¹ * Complex.exp (∑' k : ℕ, gammaLogTerm z k))) := by
    refine hlim1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact partial_euler_prod_Gamma hz hN
  exact tendsto_nhds_unique hlim2 hlim1'

/-- Euler's infinite-product formula for `Complex.Gamma` on the right half-plane:
for $\mathrm{Re}(z) > 0$,
$\Gamma(z) = z^{-1} \prod_{k=1}^\infty \frac{(1 + 1 / k)^z}{1 + z / k}$. -/
theorem Gamma_eq_inv_mul_tprod {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z =
      z⁻¹ * ∏' k : ℕ, (1 + 1 / ((k + 1 : ℕ) : ℂ)) ^ z / (1 + z / ((k + 1 : ℕ) : ℂ)) := by
  rw [Gamma_eq_inv_mul_exp_tsum hz, ← (hasProd_Gamma_euler hz).tprod_eq]

end EulerProducts

/-! ### Locally uniform classical limit $\Gamma_q \to \Gamma$ as $q \to 1^-$ -/

section ClassicalLimit

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ 1 - q) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hid : Tendsto (fun q : ℝ ↦ q) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid

private lemma one_sub_mul_tsum_eulerWeight_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    (1 - q) * ∑' k : ℕ, eulerWeight q (k + 1) ≤ (1 - q) * (N : ℝ) + 1 / ((N + 1 : ℕ) : ℝ) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hsum : Summable fun k : ℕ ↦ eulerWeight q (k + 1) := summable_eulerWeight hq0 hq1
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hhead : ∑ k ∈ range N, eulerWeight q (k + 1) ≤ (N : ℝ) := by
    calc
      ∑ k ∈ range N, eulerWeight q (k + 1)
          ≤ ∑ _k ∈ range N, (1 : ℝ) :=
            sum_le_sum fun k _ ↦ (eulerWeight_lt_inv hq0 hq1 (Nat.succ_pos k)).le.trans
              (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity))
      _ = (N : ℝ) := by simp
  have hden_pos : 0 < 1 - q ^ (N + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero N))
  have htail_le :
      ∀ j : ℕ, eulerWeight q (j + N + 1) ≤ ((1 - q) / (1 - q ^ (N + 1))) * (q ^ (N + 1) * q ^ j) :=
    fun j ↦ by
      rw [eulerWeight]
      have hpow_le : q ^ (j + N + 1) ≤ q ^ (N + 1) :=
        pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      have hden_le : 1 - q ^ (N + 1) ≤ 1 - q ^ (j + N + 1) := by linarith
      calc
        q ^ (j + N + 1) * (1 - q) / (1 - q ^ (j + N + 1))
            ≤ q ^ (j + N + 1) * (1 - q) / (1 - q ^ (N + 1)) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        _ = ((1 - q) / (1 - q ^ (N + 1))) * (q ^ (N + 1) * q ^ j) := by
              rw [show j + N + 1 = (N + 1) + j by omega, pow_add]; ring
  have hgeom : Summable fun j : ℕ ↦ ((1 - q) / (1 - q ^ (N + 1))) * (q ^ (N + 1) * q ^ j) :=
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left (q ^ (N + 1))).mul_left _
  have htail_sum :
      ∑' j : ℕ, eulerWeight q (j + N + 1) ≤ q ^ (N + 1) / (1 - q ^ (N + 1)) := by
    have hshift : Summable fun j : ℕ ↦ eulerWeight q (j + N + 1) :=
      hsum.comp_injective (add_left_injective N)
    calc
      ∑' j : ℕ, eulerWeight q (j + N + 1)
          ≤ ∑' j : ℕ, ((1 - q) / (1 - q ^ (N + 1))) * (q ^ (N + 1) * q ^ j) :=
            hshift.tsum_le_tsum htail_le hgeom
      _ = ((1 - q) / (1 - q ^ (N + 1))) * (q ^ (N + 1) * (1 - q)⁻¹) := by
            rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
      _ = q ^ (N + 1) / (1 - q ^ (N + 1)) := by field_simp [h1q_pos.ne', hden_pos.ne']
  have htail_mul :
      (1 - q) * ∑' j : ℕ, eulerWeight q (j + N + 1) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
    calc
      (1 - q) * ∑' j : ℕ, eulerWeight q (j + N + 1)
          ≤ (1 - q) * (q ^ (N + 1) / (1 - q ^ (N + 1))) :=
            mul_le_mul_of_nonneg_left htail_sum h1q_pos.le
      _ = eulerWeight q (N + 1) := by rw [eulerWeight]; ring
      _ ≤ 1 / ((N + 1 : ℕ) : ℝ) := (eulerWeight_lt_inv hq0 hq1 (Nat.succ_pos N)).le
  rw [← hsplit, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hhead h1q_pos.le) htail_mul

private lemma tendsto_one_sub_mul_tsum_eulerWeight :
    Tendsto (fun q : ℝ ↦ (1 - q) * ∑' k : ℕ, eulerWeight q (k + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
  have h1q_tend : Tendsto (fun q : ℝ ↦ (1 - q) * (N : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using tendsto_one_sub_nhdsLT_one.mul_const (N : ℝ)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    h1q_tend.eventually (gt_mem_nhds (half_pos hε))] with q hq hNsmall
  have hnn : 0 ≤ (1 - q) * ∑' k : ℕ, eulerWeight q (k + 1) :=
    mul_nonneg (sub_pos.mpr hq.2).le
      (tsum_nonneg fun k ↦ (eulerWeight_pos hq.1 hq.2 (Nat.succ_pos k)).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hle := one_sub_mul_tsum_eulerWeight_le hq.1 hq.2 N
  have hN' : 1 / ((N + 1 : ℕ) : ℝ) < ε / 2 := by simpa only [Nat.cast_add, Nat.cast_one] using hN
  linarith

private lemma tendsto_eulerWeight (k : ℕ) :
    Tendsto (fun q : ℝ ↦ eulerWeight q (k + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (1 / ((k + 1 : ℕ) : ℝ))) := by
  have hid : Tendsto (fun q : ℝ ↦ q) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun q : ℝ ↦ q ^ (k + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa only [one_pow] using hid.pow (k + 1)
  have hden : Tendsto (fun q : ℝ ↦ QAnalogue.qInt q (k + 1)) (𝓝[<] (1 : ℝ))
      (𝓝 (((k + 1 : ℕ) : ℝ))) := by
    have hsum : Tendsto (fun q : ℝ ↦ ∑ i ∈ range (k + 1), q ^ i) (𝓝[<] (1 : ℝ))
        (𝓝 (∑ _i ∈ range (k + 1), (1 : ℝ))) :=
      tendsto_finsetSum (range (k + 1)) fun i _ ↦ by simpa only [one_pow] using hid.pow i
    simpa only [QAnalogue.qInt_def, sum_const, card_range, nsmul_eq_mul, mul_one] using hsum
  have hdiv := hnum.div hden (by positivity)
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (eulerWeight_eq_div_qInt hq (k + 1)).symm

private lemma norm_qBracket_sub_le {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq1 : q < 1) {z : ℂ}
    (hz : 0 ≤ z.re) :
    ‖qBracket q z - z‖ ≤ 4 * ‖z‖ * (‖z‖ + 1) * (1 - q) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_half_pos hq_half
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hinner : ∀ t ∈ Set.Icc q 1, ‖(t : ℂ) ^ (z - 1) - 1‖ ≤ 4 * (‖z‖ + 1) * (1 - q) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hq0 ht.1
    have hderiv : ∀ u ∈ Set.Icc t 1,
        HasDerivWithinAt (fun s : ℝ ↦ (s : ℂ) ^ (z - 1))
          ((z - 1) * (u : ℂ) ^ (z - 2)) (Set.Icc t 1) u := fun u hu ↦ by
      have hu0 : 0 < u := lt_of_lt_of_le ht0 hu.1
      have h := (Complex.hasStrictDerivAt_cpow_const (c := z - 1)
        (Complex.ofReal_mem_slitPlane.mpr hu0)).hasDerivAt.comp_ofReal.hasDerivWithinAt
        (s := Set.Icc t 1)
      simpa only [show z - 1 - 1 = z - 2 by ring] using h
    have hbound : ∀ u ∈ Set.Icc t 1, ‖(z - 1) * (u : ℂ) ^ (z - 2)‖ ≤ 4 * (‖z‖ + 1) := fun u hu ↦ by
      have hu_half : 1 / 2 ≤ u := hq_half.trans (ht.1.trans hu.1)
      have hu0 : 0 < u := lt_of_lt_of_le one_half_pos hu_half
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re,
        show (2 : ℂ).re = 2 by norm_num]
      have hpow_le : u ^ (z.re - 2) ≤ 4 := calc
        u ^ (z.re - 2) ≤ u ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hu0 hu.2 (by linarith)
        _ ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos one_half_pos hu_half (by norm_num)
        _ = 4 := by norm_num
      have hz1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa only [norm_one] using norm_sub_le z 1
      calc ‖z - 1‖ * u ^ (z.re - 2) ≤ (‖z‖ + 1) * 4 :=
            mul_le_mul hz1 hpow_le (Real.rpow_nonneg hu0.le _) (by positivity)
        _ = 4 * (‖z‖ + 1) := by ring
    have hmvt := (convex_Icc t 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (Set.right_mem_Icc.mpr ht.2) (Set.left_mem_Icc.mpr ht.2)
    rw [Complex.ofReal_one, Complex.one_cpow, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ht.2)] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity))
  have hderiv_f : ∀ u ∈ Set.Icc q 1,
      HasDerivWithinAt (fun s : ℝ ↦ (s : ℂ) ^ z - z * (s : ℂ))
        (z * ((u : ℂ) ^ (z - 1) - 1)) (Set.Icc q 1) u := fun u hu ↦ by
    have hu0 : 0 < u := lt_of_lt_of_le hq0 hu.1
    have h1 : HasDerivWithinAt (fun s : ℝ ↦ (s : ℂ) ^ z) (z * (u : ℂ) ^ (z - 1)) (Set.Icc q 1) u :=
      (Complex.hasStrictDerivAt_cpow_const (c := z)
        (Complex.ofReal_mem_slitPlane.mpr hu0)).hasDerivAt.comp_ofReal.hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun s : ℝ ↦ z * (s : ℂ)) z (Set.Icc q 1) u := by
      have hclm := ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul z).hasDerivWithinAt
        (s := Set.Icc q 1)
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using hclm
    simpa only [mul_sub, mul_one] using h1.fun_sub h2
  have hbound_f : ∀ u ∈ Set.Icc q 1,
      ‖z * ((u : ℂ) ^ (z - 1) - 1)‖ ≤ 4 * ‖z‖ * (‖z‖ + 1) * (1 - q) := fun u hu ↦ by
    rw [norm_mul]
    calc ‖z‖ * ‖(u : ℂ) ^ (z - 1) - 1‖ ≤ ‖z‖ * (4 * (‖z‖ + 1) * (1 - q)) :=
          mul_le_mul_of_nonneg_left (hinner u hu) (norm_nonneg z)
      _ = 4 * ‖z‖ * (‖z‖ + 1) * (1 - q) := by ring
  have hmvt := (convex_Icc q 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_f hbound_f
    (Set.left_mem_Icc.mpr hq1.le) (Set.right_mem_Icc.mpr hq1.le)
  rw [Complex.ofReal_one, Complex.one_cpow, mul_one, Real.norm_of_nonneg h1q_pos.le] at hmvt
  have h1q_ne : (1 : ℂ) - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hq1.ne).symm
  have hfactor : ((1 : ℂ) - z) - ((q : ℂ) ^ z - z * (q : ℂ)) =
      ((1 - q : ℝ) : ℂ) * (qBracket q z - z) := by
    rw [qBracket]; push_cast; field_simp [h1q_ne]; ring
  rw [hfactor, norm_mul, Complex.norm_of_nonneg h1q_pos.le] at hmvt
  exact le_of_mul_le_mul_left (by linarith) h1q_pos

private lemma norm_log_sub_log_le_of_re_ge_half {w₁ w₂ : ℂ} (h₁ : 1 / 2 ≤ w₁.re)
    (h₂ : 1 / 2 ≤ w₂.re) : ‖Complex.log w₁ - Complex.log w₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
  let S : Set ℂ := {w : ℂ | (1 / 2 : ℝ) ≤ w.re}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    change (1 / 2 : ℝ) ≤ u.re at hu
    change (1 / 2 : ℝ) ≤ v.re at hv
    change (1 / 2 : ℝ) ≤ (a • u + b • v).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hderiv : ∀ w ∈ S, HasDerivWithinAt Complex.log w⁻¹ S w := fun w hw ↦
    (Complex.hasDerivAt_log (Or.inl (lt_of_lt_of_le one_half_pos hw))).hasDerivWithinAt
  have hbound : ∀ w ∈ S, ‖w⁻¹‖ ≤ (2 : ℝ) := fun w hw ↦ by
    change (1 / 2 : ℝ) ≤ w.re at hw
    rw [norm_inv]
    have hre_le : w.re ≤ ‖w‖ := Complex.re_le_norm w
    rw [inv_le_comm₀ (lt_of_lt_of_le one_half_pos (hw.trans hre_le)) two_pos]
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  exact hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound h₂ h₁

private lemma norm_qGammaLogTerm_sub_head_le {q M : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz_pos : 0 < z.re) (hz_le : ‖z‖ ≤ M)
    (hqbr_diff : ‖qBracket q z - z‖ ≤ 4 * M * (M + 1) * (1 - q)) {k : ℕ}
    (hu_small : M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| +
      4 * M * (M + 1) * (1 - q) ≤ 1 / 2) :
    ‖qGammaLogTerm q z k - gammaLogTerm z k‖ ≤
      4 * M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| +
        8 * M * (M + 1) * (1 - q) := by
  have hM_nn : 0 ≤ M := (norm_nonneg z).trans hz_le
  have hw_pos : 0 < eulerWeight q (k + 1) := eulerWeight_pos hq0 hq1 (Nat.succ_pos k)
  have hw_le1 : eulerWeight q (k + 1) ≤ 1 :=
    (eulerWeight_lt_inv hq0 hq1 (Nat.succ_pos k)).le.trans
      (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity))
  have hre_w1 : (1 / 2 : ℝ) ≤ (1 + (eulerWeight q (k + 1) : ℂ)).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]; linarith
  have hre_w2 : (1 / 2 : ℝ) ≤ (1 + 1 / ((k + 1 : ℕ) : ℂ)).re := by
    rw [Complex.add_re, Complex.one_re, div_natCast_re, Complex.one_re]
    have : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hlog1 :
      ‖Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) -
          Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ))‖ ≤
        2 * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| := by
    refine (norm_log_sub_log_le_of_re_ge_half hre_w1 hre_w2).trans_eq ?_
    congr 1
    have heq : (1 + (eulerWeight q (k + 1) : ℂ)) - (1 + 1 / ((k + 1 : ℕ) : ℂ)) =
        ((eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hu_diff :
      ‖(1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
          (1 + z / ((k + 1 : ℕ) : ℂ))‖ ≤
        M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| + 4 * M * (M + 1) * (1 - q) := by
    have hdecomp :
        (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) - (1 + z / ((k + 1 : ℕ) : ℂ)) =
          ((eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * z +
            (eulerWeight q (k + 1) : ℂ) * (qBracket q z - z) := by push_cast; ring
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
      Complex.norm_of_nonneg hw_pos.le]
    have h1 : |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| * ‖z‖ ≤
        M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hz_le (abs_nonneg _)
    have h2 : eulerWeight q (k + 1) * ‖qBracket q z - z‖ ≤ 4 * M * (M + 1) * (1 - q) :=
      (mul_le_of_le_one_left (norm_nonneg _) hw_le1).trans hqbr_diff
    linarith
  have hre_u2 : (1 : ℝ) ≤ (1 + z / ((k + 1 : ℕ) : ℂ)).re := by
    rw [Complex.add_re, Complex.one_re, div_natCast_re]
    have : 0 < z.re / ((k + 1 : ℕ) : ℝ) := div_pos hz_pos (by positivity)
    linarith
  have hre_u1 : (1 / 2 : ℝ) ≤ (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z).re := by
    have hre_diff := (Complex.abs_re_le_norm _).trans (hu_diff.trans hu_small)
    rw [Complex.sub_re] at hre_diff
    linarith [(abs_le.mp hre_diff).1]
  have hlog2 :
      ‖Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
          Complex.log (1 + z / ((k + 1 : ℕ) : ℂ))‖ ≤
        2 * (M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| +
          4 * M * (M + 1) * (1 - q)) :=
    (norm_log_sub_log_le_of_re_ge_half hre_u1 (by linarith)).trans
      (mul_le_mul_of_nonneg_left hu_diff zero_le_two)
  have hsplit : qGammaLogTerm q z k - gammaLogTerm z k =
      z * (Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) -
          Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ))) -
        (Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
          Complex.log (1 + z / ((k + 1 : ℕ) : ℂ))) := by
    rw [qGammaLogTerm, gammaLogTerm]; ring
  rw [hsplit]
  have htri := norm_sub_le
    (z * (Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) -
        Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ))))
    (Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
        Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)))
  rw [norm_mul] at htri
  have hmul1 := mul_le_mul hz_le hlog1 (norm_nonneg _) hM_nn
  linarith

private lemma norm_qGammaLogTerm_sub_tail_le {q M : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz_le : ‖z‖ ≤ M) (hqbr_diff : ‖qBracket q z - z‖ ≤ 4 * M * (M + 1) * (1 - q))
    (hqbr_le : ‖qBracket q z‖ ≤ M + 1) {k : ℕ} (hk_gt : 2 * (M + 1) < ((k + 1 : ℕ) : ℝ)) :
    ‖qGammaLogTerm q z k - gammaLogTerm z k‖ ≤
      4 * M * (M + 1) * (1 - q) * eulerWeight q (k + 1) +
        (2 * (M + (M + 1) ^ 2)) * (1 / (((k + 1 : ℕ) : ℝ)) ^ 2) := by
  have hM_nn : 0 ≤ M := (norm_nonneg z).trans hz_le
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hw_pos : 0 < eulerWeight q (k + 1) := eulerWeight_pos hq0 hq1 (Nat.succ_pos k)
  have hw_lt : eulerWeight q (k + 1) < 1 / ((k + 1 : ℕ) : ℝ) :=
    eulerWeight_lt_inv hq0 hq1 (Nat.succ_pos k)
  have hw_half : ‖(eulerWeight q (k + 1) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_of_nonneg hw_pos.le]
    exact hw_lt.le.trans (by rw [div_le_div_iff₀ hk_pos two_pos]; linarith)
  have hwb_half : ‖(eulerWeight q (k + 1) : ℂ) * qBracket q z‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_of_nonneg hw_pos.le]
    calc eulerWeight q (k + 1) * ‖qBracket q z‖
        ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (M + 1) :=
          mul_le_mul hw_lt.le hqbr_le (norm_nonneg _) (by positivity)
      _ ≤ 1 / 2 := by rw [one_div_mul_eq_div, div_le_div_iff₀ hk_pos two_pos]; linarith
  have h1_half : ‖(1 : ℂ) / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_natCast, div_le_div_iff₀ hk_pos two_pos]; linarith
  have hz_half : ‖z / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hk_pos two_pos]; linarith
  have hLq_split : qGammaLogTerm q z k =
      (eulerWeight q (k + 1) : ℂ) * (z - qBracket q z) +
        z * (Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) - (eulerWeight q (k + 1) : ℂ)) -
        (Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
          (eulerWeight q (k + 1) : ℂ) * qBracket q z) := by
    rw [qGammaLogTerm]; ring
  have hLq_le :
      ‖qGammaLogTerm q z k‖ ≤
        4 * M * (M + 1) * (1 - q) * eulerWeight q (k + 1) +
          (M + (M + 1) ^ 2) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [hLq_split]
    have h1 : ‖(eulerWeight q (k + 1) : ℂ) * (z - qBracket q z)‖ ≤
        4 * M * (M + 1) * (1 - q) * eulerWeight q (k + 1) := by
      rw [norm_mul, Complex.norm_of_nonneg hw_pos.le, norm_sub_rev, mul_comm]
      exact mul_le_mul_of_nonneg_right hqbr_diff hw_pos.le
    have h2 : ‖z * (Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) -
          (eulerWeight q (k + 1) : ℂ))‖ ≤ M / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [norm_mul]
      calc ‖z‖ * ‖Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) - (eulerWeight q (k + 1) : ℂ)‖
          ≤ M * ‖(eulerWeight q (k + 1) : ℂ)‖ ^ 2 :=
            mul_le_mul hz_le (norm_log_one_add_sub_self_le_sq hw_half) (norm_nonneg _) hM_nn
        _ ≤ M * (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 := by
            rw [Complex.norm_of_nonneg hw_pos.le]; gcongr
        _ = M / (((k + 1 : ℕ) : ℝ)) ^ 2 := by ring
    have h3 : ‖Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
          (eulerWeight q (k + 1) : ℂ) * qBracket q z‖ ≤
          (M + 1) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
      calc _ ≤ ‖(eulerWeight q (k + 1) : ℂ) * qBracket q z‖ ^ 2 :=
            norm_log_one_add_sub_self_le_sq hwb_half
        _ = (eulerWeight q (k + 1) * ‖qBracket q z‖) ^ 2 := by
            rw [norm_mul, Complex.norm_of_nonneg hw_pos.le]
        _ ≤ ((1 / ((k + 1 : ℕ) : ℝ)) * (M + 1)) ^ 2 := by gcongr
        _ = (M + 1) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 := by ring
    have htri :
        ‖(eulerWeight q (k + 1) : ℂ) * (z - qBracket q z) +
            z * (Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) - (eulerWeight q (k + 1) : ℂ)) -
            (Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
              (eulerWeight q (k + 1) : ℂ) * qBracket q z)‖ ≤
          ‖(eulerWeight q (k + 1) : ℂ) * (z - qBracket q z)‖ +
            ‖z * (Complex.log (1 + (eulerWeight q (k + 1) : ℂ)) - (eulerWeight q (k + 1) : ℂ))‖ +
            ‖Complex.log (1 + (eulerWeight q (k + 1) : ℂ) * qBracket q z) -
              (eulerWeight q (k + 1) : ℂ) * qBracket q z‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hadd : M / (((k + 1 : ℕ) : ℝ)) ^ 2 + (M + 1) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 =
        (M + (M + 1) ^ 2) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by ring
    linarith
  have hL1_le : ‖gammaLogTerm z k‖ ≤ (M + (M + 1) ^ 2) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
    have hL1_split : gammaLogTerm z k =
        z * (Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) - 1 / ((k + 1 : ℕ) : ℂ)) -
          (Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)) - z / ((k + 1 : ℕ) : ℂ)) := by
      rw [gammaLogTerm]; ring
    rw [hL1_split]
    have htri := norm_sub_le
      (z * (Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) - 1 / ((k + 1 : ℕ) : ℂ)))
      (Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)) - z / ((k + 1 : ℕ) : ℂ))
    rw [norm_mul] at htri
    have h1 : ‖z‖ * ‖Complex.log (1 + 1 / ((k + 1 : ℕ) : ℂ)) - 1 / ((k + 1 : ℕ) : ℂ)‖ ≤
        M / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
      calc _ ≤ M * ‖(1 : ℂ) / ((k + 1 : ℕ) : ℂ)‖ ^ 2 :=
            mul_le_mul hz_le (norm_log_one_add_sub_self_le_sq h1_half) (norm_nonneg _) hM_nn
        _ = M / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
            rw [norm_div, norm_one, Complex.norm_natCast]; ring
    have h2 : ‖Complex.log (1 + z / ((k + 1 : ℕ) : ℂ)) - z / ((k + 1 : ℕ) : ℂ)‖ ≤
        (M + 1) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
      calc _ ≤ ‖z / ((k + 1 : ℕ) : ℂ)‖ ^ 2 := norm_log_one_add_sub_self_le_sq hz_half
        _ = ‖z‖ ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 := by rw [norm_div, Complex.norm_natCast, div_pow]
        _ ≤ (M + 1) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 := by gcongr; linarith
    have hadd : M / (((k + 1 : ℕ) : ℝ)) ^ 2 + (M + 1) ^ 2 / (((k + 1 : ℕ) : ℝ)) ^ 2 =
        (M + (M + 1) ^ 2) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by ring
    linarith
  exact ((norm_sub_le _ _).trans (add_le_add hLq_le hL1_le)).trans_eq (by ring)

private lemma tendstoUniformlyOn_logSeries {K : Set ℂ} (hK : IsCompact K)
    (hK_pos : ∀ z ∈ K, 0 < z.re) :
    TendstoUniformlyOn (fun q : ℝ ↦ fun z : ℂ ↦ ∑' k : ℕ, qGammaLogTerm q z k)
      (fun z : ℂ ↦ ∑' k : ℕ, gammaLogTerm z k) (𝓝[<] (1 : ℝ)) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let M : ℝ := max M₀ 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_bound : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)
  let C₂ : ℝ := 2 * (M + (M + 1) ^ 2)
  have hC₂_pos : 0 < C₂ := by positivity
  have hinv2_sum : Summable fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ)) ^ 2 := by
    have hp : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact hp.comp_injective (add_left_injective 1)
  have htail_tend :
      Tendsto (fun N : ℕ ↦ ∑' j : ℕ, (1 : ℝ) / (((j + N + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [add_assoc] using tendsto_sum_nat_add (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ)) ^ 2)
  obtain ⟨N₁, hN₁⟩ := (htail_tend.eventually
    (gt_mem_nhds (div_pos (by linarith : 0 < ε / 3) hC₂_pos))).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (M + 1))
  let N₀ : ℕ := max N₁ N₂
  have hN₀_tail : C₂ * ∑' j : ℕ, (1 : ℝ) / (((j + N₀ + 1 : ℕ) : ℝ)) ^ 2 < ε / 3 :=
    (lt_div_iff₀' hC₂_pos).mp (hN₁ N₀ (le_max_left _ _))
  have hN₀_gt : 2 * (M + 1) < (N₀ : ℝ) := hN₂.trans_le (by exact_mod_cast le_max_right N₁ N₂)
  have hlin_tend :
      Tendsto (fun q : ℝ ↦ 4 * M * (M + 1) * ((1 - q) * ∑' k : ℕ, eulerWeight q (k + 1)))
        (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_one_sub_mul_tsum_eulerWeight.const_mul (4 * M * (M + 1))
  have hw_abs : ∀ k : ℕ,
      Tendsto (fun q : ℝ ↦ |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)|)
        (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := fun k ↦ by
    simpa only [sub_self, abs_zero] using
      ((tendsto_eulerWeight k).sub_const (1 / ((k + 1 : ℕ) : ℝ))).abs
  have hhead_tend :
      Tendsto
        (fun q : ℝ ↦
          ∑ k ∈ range N₀,
            (4 * M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| +
              8 * M * (M + 1) * (1 - q)))
        (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hterm : ∀ k ∈ range N₀,
        Tendsto
          (fun q : ℝ ↦
            4 * M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| +
              8 * M * (M + 1) * (1 - q))
          (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := fun k _ ↦ by
      simpa only [mul_zero, add_zero] using
        ((hw_abs k).const_mul (4 * M)).add (tendsto_one_sub_nhdsLT_one.const_mul (8 * M * (M + 1)))
    simpa only [sum_const_zero] using tendsto_finsetSum (range N₀) hterm
  have hsmall_u :
      ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ),
        ∀ k ∈ range N₀,
          M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| +
            4 * M * (M + 1) * (1 - q) ≤ 1 / 2 := by
    refine (eventually_all_finset (range N₀)).mpr fun k _ ↦ ?_
    have hsum_t : Tendsto
        (fun q : ℝ ↦
          M * |eulerWeight q (k + 1) - 1 / ((k + 1 : ℕ) : ℝ)| + 4 * M * (M + 1) * (1 - q))
        (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero, add_zero] using
        ((hw_abs k).const_mul M).add (tendsto_one_sub_nhdsLT_one.const_mul (4 * M * (M + 1)))
    filter_upwards [hsum_t.eventually (gt_mem_nhds one_half_pos)] with q hq using hq.le
  have h4M_tend : Tendsto (fun q : ℝ ↦ 4 * M * (M + 1) * (1 - q)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_one_sub_nhdsLT_one.const_mul (4 * M * (M + 1))
  have hqbr_small : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), 4 * M * (M + 1) * (1 - q) ≤ 1 := by
    filter_upwards [h4M_tend.eventually (gt_mem_nhds one_pos)] with q hq using hq.le
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num),
    hlin_tend.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)),
    hhead_tend.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)),
    hsmall_u, hqbr_small] with q hq hlin_lt hhead_lt hu_small hqbr_one z hzK
  have hq0 : 0 < q := one_half_pos.trans hq.1
  have hq1 : q < 1 := hq.2
  have hz_pos : 0 < z.re := hK_pos z hzK
  have hz_le : ‖z‖ ≤ M := hM_bound z hzK
  have hqbr_diff : ‖qBracket q z - z‖ ≤ 4 * M * (M + 1) * (1 - q) := by
    have h1q_nn : 0 ≤ 1 - q := (sub_pos.mpr hq1).le
    refine (norm_qBracket_sub_le hq.1.le hq1 hz_pos.le).trans ?_
    gcongr
  have hqbr_le : ‖qBracket q z‖ ≤ M + 1 := by
    linarith [norm_le_norm_sub_add (qBracket q z) z]
  have hs_diff : Summable fun k : ℕ ↦ qGammaLogTerm q z k - gammaLogTerm z k :=
    (summable_qGammaLogTerm hq0 hq1 z).sub (summable_gammaLogTerm z)
  rw [dist_comm, dist_eq_norm,
    ← (summable_qGammaLogTerm hq0 hq1 z).tsum_sub (summable_gammaLogTerm z),
    ← hs_diff.sum_add_tsum_nat_add N₀]
  have hhead_bound : ‖∑ k ∈ range N₀, (qGammaLogTerm q z k - gammaLogTerm z k)‖ < ε / 3 :=
    (norm_sum_le _ _).trans_lt <| lt_of_le_of_lt
      (sum_le_sum fun k hk ↦ norm_qGammaLogTerm_sub_head_le hq0 hq1 hz_pos hz_le hqbr_diff
        (hu_small k hk)) hhead_lt
  have htail_term :
      ∀ j : ℕ,
        ‖qGammaLogTerm q z (j + N₀) - gammaLogTerm z (j + N₀)‖ ≤
          4 * M * (M + 1) * (1 - q) * eulerWeight q (j + N₀ + 1) +
            C₂ * (1 / (((j + N₀ + 1 : ℕ) : ℝ)) ^ 2) := fun j ↦
    norm_qGammaLogTerm_sub_tail_le hq0 hq1 hz_le hqbr_diff hqbr_le <| by
      have : (N₀ : ℝ) ≤ ((j + N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ j + N₀ + 1)
      linarith
  have hs_w : Summable fun j : ℕ ↦ 4 * M * (M + 1) * (1 - q) * eulerWeight q (j + N₀ + 1) :=
    ((summable_eulerWeight hq0 hq1).comp_injective (add_left_injective N₀)).mul_left _
  have hs_inv2 : Summable fun j : ℕ ↦ C₂ * (1 / (((j + N₀ + 1 : ℕ) : ℝ)) ^ 2) :=
    (hinv2_sum.comp_injective (add_left_injective N₀)).mul_left C₂
  have hs_tail_norm : Summable fun j : ℕ ↦ ‖qGammaLogTerm q z (j + N₀) - gammaLogTerm z (j + N₀)‖ :=
    (hs_w.add hs_inv2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_term
  have hw_tail_le : ∑' j : ℕ, eulerWeight q (j + N₀ + 1) ≤ ∑' k : ℕ, eulerWeight q (k + 1) := by
    have hsp := (summable_eulerWeight hq0 hq1).sum_add_tsum_nat_add N₀
    have hnn : 0 ≤ ∑ k ∈ range N₀, eulerWeight q (k + 1) :=
      sum_nonneg fun k _ ↦ (eulerWeight_pos hq0 hq1 (Nat.succ_pos k)).le
    linarith
  have htail_bound :
      ‖∑' j : ℕ, (qGammaLogTerm q z (j + N₀) - gammaLogTerm z (j + N₀))‖ < ε / 3 + ε / 3 := by
    calc
      ‖∑' j : ℕ, (qGammaLogTerm q z (j + N₀) - gammaLogTerm z (j + N₀))‖
          ≤ ∑' j : ℕ, ‖qGammaLogTerm q z (j + N₀) - gammaLogTerm z (j + N₀)‖ :=
            norm_tsum_le_tsum_norm hs_tail_norm
      _ ≤ ∑' j : ℕ, (4 * M * (M + 1) * (1 - q) * eulerWeight q (j + N₀ + 1) +
            C₂ * (1 / (((j + N₀ + 1 : ℕ) : ℝ)) ^ 2)) :=
            hs_tail_norm.tsum_le_tsum htail_term (hs_w.add hs_inv2)
      _ = 4 * M * (M + 1) * (1 - q) * (∑' j : ℕ, eulerWeight q (j + N₀ + 1)) +
            C₂ * ∑' j : ℕ, (1 : ℝ) / (((j + N₀ + 1 : ℕ) : ℝ)) ^ 2 := by
            rw [hs_w.tsum_add hs_inv2, tsum_mul_left, tsum_mul_left]
      _ ≤ 4 * M * (M + 1) * ((1 - q) * ∑' k : ℕ, eulerWeight q (k + 1)) +
            C₂ * ∑' j : ℕ, (1 : ℝ) / (((j + N₀ + 1 : ℕ) : ℝ)) ^ 2 := by
            rw [mul_assoc (4 * M * (M + 1))]
            have h1q_nn : 0 ≤ 1 - q := (sub_pos.mpr hq1).le
            gcongr
      _ < ε / 3 + ε / 3 := add_lt_add hlin_lt hN₀_tail
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma tendstoUniformlyOn_mul_of_bdd {α ι : Type*} {l : Filter ι} {s : Set α}
    {F G : ι → α → ℂ} {f g : α → ℂ}
    (hF : TendstoUniformlyOn F f l s) (hG : TendstoUniformlyOn G g l s)
    (hf : ∃ C : ℝ, ∀ x ∈ s, ‖f x‖ ≤ C) (hg : ∃ C : ℝ, ∀ x ∈ s, ‖g x‖ ≤ C) :
    TendstoUniformlyOn (fun i x ↦ F i x * G i x) (fun x ↦ f x * g x) l s := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  have hCf' : 0 < max Cf 0 + 1 := by positivity
  have hCg' : 0 < max Cg 0 + 1 := by positivity
  intro ε hε
  filter_upwards [hF (min 1 (ε / (2 * (max Cg 0 + 1)))) (lt_min one_pos (by positivity)),
    hG (ε / (2 * (max Cf 0 + 2))) (by positivity)] with i hFi hGi x hx
  have hfx : ‖f x‖ ≤ max Cf 0 := (hCf x hx).trans (le_max_left _ _)
  have hgx : ‖g x‖ ≤ max Cg 0 := (hCg x hx).trans (le_max_left _ _)
  have hFdiff : ‖F i x - f x‖ < min 1 (ε / (2 * (max Cg 0 + 1))) := by
    simpa only [dist_comm, dist_eq_norm] using hFi x hx
  have hGdiff : ‖G i x - g x‖ < ε / (2 * (max Cf 0 + 2)) := by
    simpa only [dist_comm, dist_eq_norm] using hGi x hx
  have hFx_le : ‖F i x‖ ≤ max Cf 0 + 1 := by
    linarith [norm_le_norm_sub_add (F i x) (f x), hFdiff.trans_le (min_le_left _ _)]
  rw [dist_comm, dist_eq_norm,
    show F i x * G i x - f x * g x = F i x * (G i x - g x) + (F i x - f x) * g x by ring]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul]
  have hterm1 : ‖F i x‖ * ‖G i x - g x‖ < ε / 2 := by
    calc ‖F i x‖ * ‖G i x - g x‖
        ≤ (max Cf 0 + 1) * (ε / (2 * (max Cf 0 + 2))) :=
          mul_le_mul hFx_le hGdiff.le (norm_nonneg _) (by positivity)
      _ < (max Cf 0 + 2) * (ε / (2 * (max Cf 0 + 2))) := by gcongr; linarith
      _ = ε / 2 := by field_simp [show max Cf 0 + 2 ≠ 0 by positivity]
  have hterm2 : ‖F i x - f x‖ * ‖g x‖ < ε / 2 := by
    calc ‖F i x - f x‖ * ‖g x‖
        ≤ (ε / (2 * (max Cg 0 + 1))) * (max Cg 0) :=
          mul_le_mul (hFdiff.le.trans (min_le_right _ _)) hgx (norm_nonneg _) (by positivity)
      _ < (ε / (2 * (max Cg 0 + 1))) * (max Cg 0 + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp [hCg'.ne']
  linarith

/-- Locally uniform classical limit of `QCalculus.qGamma` on the right half-plane:
for every compact $K \subseteq \{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$,
$\Gamma_q(z) \to \Gamma(z)$ uniformly for $z \in K$ as $q \to 1^-$. -/
theorem tendstoUniformlyOn_qGamma {K : Set ℂ} (hK : IsCompact K) (hK_pos : ∀ z ∈ K, 0 < z.re) :
    TendstoUniformlyOn (fun q : ℝ ↦ fun z : ℂ ↦ qGamma q z) Complex.Gamma (𝓝[<] (1 : ℝ)) K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [Metric.tendstoUniformlyOn_iff]
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  let δ : ℝ := z₀.re
  have hδ_pos : 0 < δ := hK_pos z₀ hz₀
  have hδ_le : ∀ z ∈ K, δ ≤ ‖z‖ := fun z hz ↦ (hmin hz).trans (Complex.re_le_norm z)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)
  have h4M_tend : Tendsto (fun q : ℝ ↦ 4 * M * (M + 1) * (1 - q)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_one_sub_nhdsLT_one.const_mul (4 * M * (M + 1))
  have hinv_unif :
      TendstoUniformlyOn (fun q : ℝ ↦ fun z : ℂ ↦ (qBracket q z)⁻¹) (fun z : ℂ ↦ z⁻¹)
        (𝓝[<] (1 : ℝ)) K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hq_small : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), 4 * M * (M + 1) * (1 - q) ≤ δ / 2 := by
      filter_upwards [h4M_tend.eventually (gt_mem_nhds (half_pos hδ_pos))] with q hq using hq.le
    have hq_eps : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), 4 * M * (M + 1) * (1 - q) < ε * (δ / 2 * δ) :=
      h4M_tend.eventually (gt_mem_nhds (by positivity))
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num),
      hq_small, hq_eps] with q hq hsmall heps z hzK
    have h1q_nn : 0 ≤ 1 - q := (sub_pos.mpr hq.2).le
    have hz_ge : δ ≤ ‖z‖ := hδ_le z hzK
    have hz_ne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz_ge; linarith
    have hdiff : ‖qBracket q z - z‖ ≤ 4 * M * (M + 1) * (1 - q) := by
      refine (norm_qBracket_sub_le hq.1.le hq.2 (hK_pos z hzK).le).trans ?_
      have := hM_bound z hzK; gcongr
    have hqbr_ge : δ / 2 ≤ ‖qBracket q z‖ := by
      have := norm_sub_norm_le z (qBracket q z); rw [norm_sub_rev] at this; linarith
    have hqbr_ne : qBracket q z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hqbr_ge; linarith
    rw [dist_comm, dist_eq_norm, inv_sub_inv hqbr_ne hz_ne, norm_div, norm_mul, norm_sub_rev]
    calc
      ‖qBracket q z - z‖ / (‖qBracket q z‖ * ‖z‖)
          ≤ (4 * M * (M + 1) * (1 - q)) / (δ / 2 * δ) :=
            div_le_div₀ (by positivity) hdiff (by positivity)
              (mul_le_mul hqbr_ge hz_ge hδ_pos.le (norm_nonneg _))
      _ < ε := (div_lt_iff₀ (by positivity)).mpr heps
  have hexp_bdd : ∃ C : ℝ, ∀ z ∈ K, ‖Complex.exp (∑' k : ℕ, gammaLogTerm z k)‖ ≤ C := by
    have hcont : ContinuousOn (fun z : ℂ ↦ z * Complex.Gamma z) K :=
      continuousOn_id.mul fun z hz ↦
        (Complex.differentiableAt_Gamma z fun m hm ↦ by
          have hre := congrArg Complex.re hm
          simp only [Complex.neg_re, Complex.natCast_re] at hre
          linarith [hK_pos z hz, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨C, fun z hz ↦ ?_⟩
    have hz_ne : z ≠ 0 := fun h ↦ by
      have hpos := hK_pos z hz; rw [h, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
    have heq : Complex.exp (∑' k : ℕ, gammaLogTerm z k) = z * Complex.Gamma z := by
      rw [Gamma_eq_inv_mul_exp_tsum (hK_pos z hz), mul_inv_cancel_left₀ hz_ne]
    rw [heq]; exact hC z hz
  have hexp_unif :
      TendstoUniformlyOn
        (fun q : ℝ ↦ fun z : ℂ ↦ Complex.exp (∑' k : ℕ, qGammaLogTerm q z k))
        (fun z : ℂ ↦ Complex.exp (∑' k : ℕ, gammaLogTerm z k)) (𝓝[<] (1 : ℝ)) K := by
    obtain ⟨C, hC⟩ := hexp_bdd
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hCpos : 0 < max C 0 + 1 := by positivity
    obtain ⟨η, hη, hη_exp⟩ := Metric.tendsto_nhds_nhds.mp (Complex.continuous_exp.tendsto 0)
      (ε / (max C 0 + 1)) (by positivity)
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_logSeries hK hK_pos))
      η hη] with q hq z hzK
    have hdiff_lt : dist ((∑' k : ℕ, qGammaLogTerm q z k) - ∑' k : ℕ, gammaLogTerm z k) 0 < η := by
      rw [dist_zero_right, ← dist_eq_norm, dist_comm]; exact hq z hzK
    have hexp_lt := hη_exp hdiff_lt
    rw [Complex.exp_zero, dist_eq_norm] at hexp_lt
    rw [dist_comm, dist_eq_norm,
      show Complex.exp (∑' k : ℕ, qGammaLogTerm q z k) - Complex.exp (∑' k : ℕ, gammaLogTerm z k) =
        Complex.exp (∑' k : ℕ, gammaLogTerm z k) *
          (Complex.exp ((∑' k : ℕ, qGammaLogTerm q z k) - ∑' k : ℕ, gammaLogTerm z k) - 1) by
        rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel], norm_mul]
    calc
      ‖Complex.exp (∑' k : ℕ, gammaLogTerm z k)‖ *
          ‖Complex.exp ((∑' k : ℕ, qGammaLogTerm q z k) - ∑' k : ℕ, gammaLogTerm z k) - 1‖
          ≤ (max C 0) * (ε / (max C 0 + 1)) :=
            mul_le_mul ((hC z hzK).trans (le_max_left _ _)) hexp_lt.le (norm_nonneg _)
              (le_max_right _ _)
      _ < (max C 0 + 1) * (ε / (max C 0 + 1)) := by gcongr; linarith
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  have hprod := tendstoUniformlyOn_mul_of_bdd hinv_unif hexp_unif
    ⟨δ⁻¹, fun z hz ↦ by rw [norm_inv]; exact inv_anti₀ hδ_pos (hδ_le z hz)⟩ hexp_bdd
  rw [Metric.tendstoUniformlyOn_iff] at hprod ⊢
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hprod ε hε] with q hq hεq z hzK
  have h := hεq z hzK
  rwa [← qGamma_eq_inv_mul_exp_tsum hq.1 hq.2 (hK_pos z hzK),
    ← Gamma_eq_inv_mul_exp_tsum (hK_pos z hzK)] at h

/-- Pointwise classical limit $\lim_{q \to 1^-} \Gamma_q(z) = \Gamma(z)$ for
$\mathrm{Re}(z) > 0$. -/
theorem tendsto_qGamma {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun q : ℝ ↦ qGamma q z) (𝓝[<] (1 : ℝ)) (𝓝 (Complex.Gamma z)) :=
  (tendstoUniformlyOn_qGamma isCompact_singleton (fun _ hw ↦ by rwa [Set.mem_singleton_iff.mp hw]))
    |>.tendsto_at (Set.mem_singleton z)

/-- Uniform classical limit of balanced vertical-line infinite $q$-Pochhammer ratios:
for $a, b > 0$, $c \in \mathbb{R}$, and every compact $K \subseteq \mathbb{R}$,
$\frac{(q^a; q)_\infty}{(q^{a - i c \theta}; q)_\infty}
 \frac{(q^b; q)_\infty}{(q^{b + i c \theta}; q)_\infty}
 \to \frac{\Gamma(a - i c \theta)\,\Gamma(b + i c \theta)}{\Gamma(a)\,\Gamma(b)}$
uniformly for $\theta \in K$ as $q \to 1^-$. -/
theorem tendstoUniformlyOn_qPochhammerInf_cpow_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun q : ℝ ↦ fun θ : ℝ ↦
        (TauCeti.qPochhammerInf ((q : ℂ) ^ (a : ℂ)) (q : ℂ) /
          TauCeti.qPochhammerInf ((q : ℂ) ^ ((a : ℂ) - Complex.I * (c : ℂ) * (θ : ℂ))) (q : ℂ)) *
        (TauCeti.qPochhammerInf ((q : ℂ) ^ (b : ℂ)) (q : ℂ) /
          TauCeti.qPochhammerInf ((q : ℂ) ^ ((b : ℂ) + Complex.I * (c : ℂ) * (θ : ℂ))) (q : ℂ)))
      (fun θ : ℝ ↦
        Complex.Gamma ((a : ℂ) - Complex.I * (c : ℂ) * (θ : ℂ)) *
          Complex.Gamma ((b : ℂ) + Complex.I * (c : ℂ) * (θ : ℂ)) /
          (Complex.Gamma (a : ℂ) * Complex.Gamma (b : ℂ)))
      (𝓝[<] (1 : ℝ)) K := by
  let φ₁ : ℝ → ℂ := fun θ ↦ (a : ℂ) - Complex.I * (c : ℂ) * (θ : ℂ)
  let φ₂ : ℝ → ℂ := fun θ ↦ (b : ℂ) + Complex.I * (c : ℂ) * (θ : ℂ)
  have hre₁ : ∀ θ : ℝ, (φ₁ θ).re = a := fun θ ↦ by
    dsimp only [φ₁]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have hre₂ : ∀ θ : ℝ, (φ₂ θ).re = b := fun θ ↦ by
    dsimp only [φ₂]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have hcont₁ : Continuous φ₁ := by dsimp only [φ₁]; fun_prop
  have hcont₂ : Continuous φ₂ := by dsimp only [φ₂]; fun_prop
  have hu₁ : TendstoUniformlyOn (fun q θ ↦ qGamma q (φ₁ θ)) (fun θ ↦ Complex.Gamma (φ₁ θ))
      (𝓝[<] (1 : ℝ)) K :=
    ((tendstoUniformlyOn_qGamma (hK.image hcont₁) fun z ⟨θ, _, hθ⟩ ↦ by
      rw [← hθ, hre₁]; exact ha).comp φ₁).mono (Set.subset_preimage_image φ₁ K)
  have hu₂ : TendstoUniformlyOn (fun q θ ↦ qGamma q (φ₂ θ)) (fun θ ↦ Complex.Gamma (φ₂ θ))
      (𝓝[<] (1 : ℝ)) K :=
    ((tendstoUniformlyOn_qGamma (hK.image hcont₂) fun z ⟨θ, _, hθ⟩ ↦ by
      rw [← hθ, hre₂]; exact hb).comp φ₂).mono (Set.subset_preimage_image φ₂ K)
  have hbdd₁ : ∃ C : ℝ, ∀ θ ∈ K, ‖Complex.Gamma (φ₁ θ)‖ ≤ C :=
    hK.exists_bound_of_continuousOn fun θ _ ↦
      ((Complex.differentiableAt_Gamma (φ₁ θ) fun n hn ↦ by
        have hre := congrArg Complex.re hn
        simp only [hre₁, Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]).continuousAt.comp
        hcont₁.continuousAt).continuousWithinAt
  have hbdd₂ : ∃ C : ℝ, ∀ θ ∈ K, ‖Complex.Gamma (φ₂ θ)‖ ≤ C :=
    hK.exists_bound_of_continuousOn fun θ _ ↦
      ((Complex.differentiableAt_Gamma (φ₂ θ) fun n hn ↦ by
        have hre := congrArg Complex.re hn
        simp only [hre₂, Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]).continuousAt.comp
        hcont₂.continuousAt).continuousWithinAt
  have hnum := tendstoUniformlyOn_mul_of_bdd hu₁ hu₂ hbdd₁ hbdd₂
  have hGa_ne : Complex.Gamma (a : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using ha)
  have hGb_ne : Complex.Gamma (b : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hb)
  have hden_inv :
      Tendsto (fun q : ℝ ↦ (qGamma q (a : ℂ) * qGamma q (b : ℂ))⁻¹)
        (𝓝[<] (1 : ℝ)) (𝓝 ((Complex.Gamma (a : ℂ) * Complex.Gamma (b : ℂ))⁻¹)) :=
    ((tendsto_qGamma (by simpa using ha)).mul (tendsto_qGamma (by simpa using hb))).inv₀
      (mul_ne_zero hGa_ne hGb_ne)
  have hden_unif :
      TendstoUniformlyOn (fun q _ ↦ (qGamma q (a : ℂ) * qGamma q (b : ℂ))⁻¹)
        (fun _ ↦ (Complex.Gamma (a : ℂ) * Complex.Gamma (b : ℂ))⁻¹) (𝓝[<] (1 : ℝ)) K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hden_inv) ε hε] with q hq _ _
    rwa [dist_comm]
  have hbdd_num : ∃ C : ℝ, ∀ θ ∈ K, ‖Complex.Gamma (φ₁ θ) * Complex.Gamma (φ₂ θ)‖ ≤ C := by
    obtain ⟨C₁, hC₁⟩ := hbdd₁
    obtain ⟨C₂, hC₂⟩ := hbdd₂
    exact ⟨max C₁ 0 * max C₂ 0, fun θ hθ ↦ by
      rw [norm_mul]
      exact mul_le_mul ((hC₁ θ hθ).trans (le_max_left _ _)) ((hC₂ θ hθ).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)⟩
  have hcomb := tendstoUniformlyOn_mul_of_bdd hnum hden_unif hbdd_num
    ⟨‖(Complex.Gamma (a : ℂ) * Complex.Gamma (b : ℂ))⁻¹‖, fun _ _ ↦ le_rfl⟩
  rw [Metric.tendstoUniformlyOn_iff] at hcomb ⊢
  intro ε hε
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hcomb ε hε] with q hq hεq θ hθ
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq.2).ne'
  have hr₁ := qPochhammerInf_cpow_div_eq_qGamma_div hq.1 hq.2 (x := (a : ℂ)) (y := φ₁ θ)
    (by simpa using ha) (by rw [hre₁]; exact ha)
  have hr₂ := qPochhammerInf_cpow_div_eq_qGamma_div hq.1 hq.2 (x := (b : ℂ)) (y := φ₂ θ)
    (by simpa using hb) (by rw [hre₂]; exact hb)
  have hcancel :
      ((1 - q : ℝ) : ℂ) ^ (φ₁ θ - (a : ℂ)) * ((1 - q : ℝ) : ℂ) ^ (φ₂ θ - (b : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ h1q_ne,
      show (φ₁ θ - (a : ℂ)) + (φ₂ θ - (b : ℂ)) = 0 by dsimp only [φ₁, φ₂]; ring,
      Complex.cpow_zero]
  have heq :
      (TauCeti.qPochhammerInf ((q : ℂ) ^ (a : ℂ)) (q : ℂ) /
          TauCeti.qPochhammerInf ((q : ℂ) ^ φ₁ θ) (q : ℂ)) *
        (TauCeti.qPochhammerInf ((q : ℂ) ^ (b : ℂ)) (q : ℂ) /
          TauCeti.qPochhammerInf ((q : ℂ) ^ φ₂ θ) (q : ℂ)) =
        (qGamma q (φ₁ θ) * qGamma q (φ₂ θ)) * (qGamma q (a : ℂ) * qGamma q (b : ℂ))⁻¹ := by
    rw [hr₁, hr₂]
    calc
      ((1 - q : ℝ) : ℂ) ^ (φ₁ θ - (a : ℂ)) * (qGamma q (φ₁ θ) / qGamma q (a : ℂ)) *
          (((1 - q : ℝ) : ℂ) ^ (φ₂ θ - (b : ℂ)) * (qGamma q (φ₂ θ) / qGamma q (b : ℂ)))
          = (((1 - q : ℝ) : ℂ) ^ (φ₁ θ - (a : ℂ)) * ((1 - q : ℝ) : ℂ) ^ (φ₂ θ - (b : ℂ))) *
              ((qGamma q (φ₁ θ) / qGamma q (a : ℂ)) * (qGamma q (φ₂ θ) / qGamma q (b : ℂ))) := by
            ring
      _ = (qGamma q (φ₁ θ) * qGamma q (φ₂ θ)) * (qGamma q (a : ℂ) * qGamma q (b : ℂ))⁻¹ := by
            rw [hcancel, one_mul, div_mul_div_comm, div_eq_mul_inv]
  have hgoal := hεq θ hθ
  rw [← heq, ← div_eq_mul_inv] at hgoal
  exact hgoal

end ClassicalLimit

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete evaluation witness $\Gamma_{1/2}(1) = 1$. -/
theorem qGamma_one_half_one : qGamma (1 / 2) 1 = 1 :=
  qGamma_one (by norm_num) (by norm_num)

/-- Concrete evaluation witness $\Gamma_{1/2}(3) = 3/2$. -/
theorem qGamma_one_half_three : qGamma (1 / 2) 3 = 3 / 2 := by
  have h := qGamma_natCast_add_one (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 2
  rw [show ((2 + 1 : ℕ) : ℂ) = 3 by norm_num] at h
  rw [h, qGammaNat_succ, QAnalogue.qFactorial_succ, QAnalogue.qFactorial_succ,
    QAnalogue.qFactorial_zero, QAnalogue.qInt_succ', QAnalogue.qInt_succ', QAnalogue.qInt_zero]
  norm_num

/-- Concrete separation witness $\Gamma_{1/2}(3) \ne \Gamma(3)$ showing that the $q$-Gamma
function genuinely differs from the classical Gamma function for $q < 1$. -/
theorem qGamma_one_half_three_ne_Gamma : qGamma (1 / 2) 3 ≠ Complex.Gamma 3 := by
  rw [qGamma_one_half_three, show (3 : ℂ) = (2 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
  norm_num

end Witnesses

end QCalculus
