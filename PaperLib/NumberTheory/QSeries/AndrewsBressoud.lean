module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PaperLib.Analysis.QCalculus.RamanujanPsi11
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Data.Nat.ModEq

/-!
# Andrews--Bressoud $w$-Dissection and Vanishing Coefficients in $q$-Pochhammer Quotients

This module formalizes the $w$-dissection identity of G. E. Andrews and D. Bressoud
(*Vanishing coefficients in infinite product expansions*, J. Aust. Math. Soc. Ser. A 27 (1979),
199--202) and the resulting general vanishing-coefficient theorem for symmetric infinite
$q$-Pochhammer quotients on the open unit disk, proved completely under standard Lean axioms.

## Main declarations

* `QSeries.andrewsBressoud_dissection_complex`: the general analytic Andrews--Bressoud
  $w$-dissection identity on $\mathbb{C}$ for $w \ge 1$ and
  $0 < \lVert Q \rVert < \lVert z \rVert < 1$, derived from Jordan--Kronecker / Ramanujan
  bilateral Lambert summation by splitting the summation index $n \in \mathbb{Z}$ into residue
  classes modulo $w$.
* `QSeries.andrewsBressoud_dissection_pow`: the integer-exponent specialization of the
  Andrews--Bressoud $w$-dissection at $a = q^z$, $z = q^y$, $Q = q^x$ for $0 < y < x$,
  $0 < z < x$, and $0 < \lVert q \rVert < 1$, using exact integer exponents (`zpow`) for
  differences that change sign across residue classes.
* `QSeries.differentiableOn_qPochhammerInf_pow`: holomorphy of
  $q \mapsto (q^a; q^m)_\infty$ on the open unit disk `Metric.ball 0 1` for $m \ge 1$.
* `QSeries.exists_hasSum_qPochhammerInf_quotient`: existence of a convergent Maclaurin expansion
  on $\lVert q \rVert < 1$ for any quotient
  $(q^{a_1}; q^m)_\infty (q^{a_2}; q^m)_\infty / ((q^{b_1}; q^m)_\infty (q^{b_2}; q^m)_\infty)$
  with $m, b_1, b_2 \ge 1$.
* `QSeries.hasSum_eq_zero_of_eq_zero_on_punctured_ball` and
  `QSeries.coeff_eq_zero_of_rootOfUnity_sum_eq_zero`: power-series coefficient vanishing from
  vanishing on the punctured unit disk and from root-of-unity multisection vanishing.
* `QSeries.andrewsBressoud_vanishing_coeff`: for odd $y$ with $0 < y < w$ and
  $\gcd(y, w) = 1$, the Maclaurin coefficients $c_n$ of
  $(q^{w - y}; q^{2w})_\infty (q^{w + y}; q^{2w})_\infty /
    ((q^y; q^{2w})_\infty (q^{2w - y}; q^{2w})_\infty)$
  satisfy $c_{w n + r} = 0$ for all $n \in \mathbb{N}$, where
  $r = \bigl(\frac{2w - y - 1}{2} y\bigr) \bmod w$.
* `QSeries.andrewsBressoud_dissection_pow_witness` and
  `QSeries.andrewsBressoud_vanishing_coeff_witness_three`: concrete non-vacuity witnesses.

## References

* Dipika Sarkar, S. N. Fathima, *On Ramanujan's $q$-Continued Fractions of Order Thirty-Four and
  Sixty-Eight*, arXiv:2605.28841 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace QSeries

open Filter Topology

section Dissection

private def intResidueEquiv {w : ℕ} (hw : 1 ≤ w) : ℤ × Fin w ≃ ℤ where
  toFun p := (w : ℤ) * p.1 + (p.2 : ℤ)
  invFun n :=
    (n / (w : ℤ),
      ⟨(n % (w : ℤ)).toNat, by
        have hw0 : (0 : ℤ) < (w : ℤ) := by omega
        have hlt : n % (w : ℤ) < (w : ℤ) := Int.emod_lt_of_pos n hw0
        omega⟩)
  left_inv p := by
    rcases p with ⟨m, ⟨j, hj⟩⟩
    have hw0 : (0 : ℤ) < (w : ℤ) := by omega
    have hdiv : ((w : ℤ) * m + (j : ℤ)) / (w : ℤ) = m := by
      rw [Int.mul_add_ediv_left m (j : ℤ) (by omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    have hmod : ((w : ℤ) * m + (j : ℤ)) % (w : ℤ) = (j : ℤ) := by
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    ext
    · exact hdiv
    · simp [hmod]
  right_inv n := by
    have hw0 : (0 : ℤ) < (w : ℤ) := by omega
    have hnonneg : 0 ≤ n % (w : ℤ) := Int.emod_nonneg n (by omega)
    dsimp only
    rw [Int.toNat_of_nonneg hnonneg, Int.mul_ediv_add_emod]

/-- **Andrews--Bressoud $w$-dissection identity** on $\mathbb{C}$: for $w \ge 1$ and
$a, z, Q \in \mathbb{C}$ with $Q \ne 0$, $\lVert Q \rVert < \lVert z \rVert < 1$, $a \ne 0$, and
$1 - a Q^n \ne 0$ for all $n \in \mathbb{Z}$,
\[
  \frac{(a z; Q)_\infty (Q / (a z); Q)_\infty (Q; Q)_\infty^2}
       {(a; Q)_\infty (Q / a; Q)_\infty (z; Q)_\infty (Q / z; Q)_\infty}
  = \sum_{j = 0}^{w - 1} z^j
    \frac{(a Q^j z^w; Q^w)_\infty (Q^w / (a Q^j z^w); Q^w)_\infty (Q^w; Q^w)_\infty^2}
         {(a Q^j; Q^w)_\infty (Q^w / (a Q^j); Q^w)_\infty
          (z^w; Q^w)_\infty (Q^w / z^w; Q^w)_\infty}.
\] -/
theorem andrewsBressoud_dissection_complex {w : ℕ} (hw : 1 ≤ w) {a z Q : ℂ}
    (hQ0 : Q ≠ 0) (hQz : ‖Q‖ < ‖z‖) (hz1 : ‖z‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ n : ℤ, 1 - a * Q ^ n ≠ 0) :
    TauCeti.qPochhammerInf (a * z) Q * TauCeti.qPochhammerInf (Q / (a * z)) Q *
        TauCeti.qPochhammerInf Q Q ^ 2 /
      (TauCeti.qPochhammerInf a Q * TauCeti.qPochhammerInf (Q / a) Q *
        TauCeti.qPochhammerInf z Q * TauCeti.qPochhammerInf (Q / z) Q) =
      ∑ j ∈ Finset.range w, z ^ j *
        (TauCeti.qPochhammerInf (a * Q ^ j * z ^ w) (Q ^ w) *
          TauCeti.qPochhammerInf (Q ^ w / (a * Q ^ j * z ^ w)) (Q ^ w) *
          TauCeti.qPochhammerInf (Q ^ w) (Q ^ w) ^ 2 /
        (TauCeti.qPochhammerInf (a * Q ^ j) (Q ^ w) *
          TauCeti.qPochhammerInf (Q ^ w / (a * Q ^ j)) (Q ^ w) *
          TauCeti.qPochhammerInf (z ^ w) (Q ^ w) *
          TauCeti.qPochhammerInf (Q ^ w / z ^ w) (Q ^ w))) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hQ0).trans hQz)
  have hw0 : w ≠ 0 := by omega
  let f : ℤ → ℂ := fun n ↦ z ^ n / (1 - a * Q ^ n)
  have hf : Summable f := QCalculus.summable_bilateral_lambert hQ0 hQz hz1 ha0 ha
  have hlhs :
      TauCeti.qPochhammerInf (a * z) Q * TauCeti.qPochhammerInf (Q / (a * z)) Q *
          TauCeti.qPochhammerInf Q Q ^ 2 /
        (TauCeti.qPochhammerInf a Q * TauCeti.qPochhammerInf (Q / a) Q *
          TauCeti.qPochhammerInf z Q * TauCeti.qPochhammerInf (Q / z) Q) =
        ∑' n : ℤ, f n :=
    (QCalculus.tsum_bilateral_lambert hQ0 hQz hz1 ha0 ha).symm
  rw [hlhs]
  have hsplit : (∑' n : ℤ, f n) = ∑ j ∈ Finset.range w, ∑' m : ℤ, f ((w : ℤ) * m + (j : ℤ)) := by
    let e := intResidueEquiv hw
    have hcomp : Summable (fun p : Fin w × ℤ ↦ f (e (Equiv.prodComm (Fin w) ℤ p))) :=
      (hf.comp_injective e.injective).comp_injective (Equiv.prodComm (Fin w) ℤ).injective
    have hslice : ∀ j : Fin w, Summable (fun m : ℤ ↦ f (e (Equiv.prodComm (Fin w) ℤ (j, m)))) :=
      fun j ↦ hcomp.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
    calc
      (∑' n : ℤ, f n) = ∑' p : ℤ × Fin w, f (e p) := (Equiv.tsum_eq e f).symm
      _ = ∑' p : Fin w × ℤ, f (e (Equiv.prodComm (Fin w) ℤ p)) :=
          (Equiv.tsum_eq (Equiv.prodComm (Fin w) ℤ) (fun p ↦ f (e p))).symm
      _ = ∑' j : Fin w, ∑' m : ℤ, f ((w : ℤ) * m + (j : ℤ)) := hcomp.tsum_prod' hslice
      _ = ∑ j : Fin w, ∑' m : ℤ, f ((w : ℤ) * m + (j : ℤ)) := tsum_fintype _
      _ = ∑ j ∈ Finset.range w, ∑' m : ℤ, f ((w : ℤ) * m + (j : ℤ)) :=
          Fin.sum_univ_eq_sum_range (fun j ↦ ∑' m : ℤ, f ((w : ℤ) * m + (j : ℤ))) w
  rw [hsplit]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hQw0 : Q ^ w ≠ 0 := pow_ne_zero w hQ0
  have hQwz : ‖Q ^ w‖ < ‖z ^ w‖ := by
    rw [norm_pow, norm_pow]
    exact pow_lt_pow_left₀ hQz (norm_nonneg Q) hw0
  have hzw1 : ‖z ^ w‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz1 hw0
  have haQj0 : a * Q ^ j ≠ 0 := mul_ne_zero ha0 (pow_ne_zero j hQ0)
  have hpow_z : ∀ m : ℤ, z ^ ((w : ℤ) * m + (j : ℤ)) = z ^ j * (z ^ w) ^ m := fun m ↦ by
    rw [zpow_add₀ hz0, zpow_mul, zpow_natCast, zpow_natCast, mul_comm]
  have hpow_Q : ∀ m : ℤ, a * Q ^ ((w : ℤ) * m + (j : ℤ)) = (a * Q ^ j) * (Q ^ w) ^ m := fun m ↦ by
    rw [zpow_add₀ hQ0, zpow_mul, zpow_natCast, zpow_natCast]
    ring
  have haQj : ∀ m : ℤ, 1 - (a * Q ^ j) * (Q ^ w) ^ m ≠ 0 := fun m ↦ by
    rw [← hpow_Q m]
    exact ha ((w : ℤ) * m + (j : ℤ))
  calc
    (∑' m : ℤ, f ((w : ℤ) * m + (j : ℤ)))
      = ∑' m : ℤ, z ^ j * ((z ^ w) ^ m / (1 - (a * Q ^ j) * (Q ^ w) ^ m)) := by
          refine tsum_congr fun m ↦ ?_
          dsimp only [f]
          rw [hpow_z m, hpow_Q m, mul_div_assoc]
    _ = z ^ j * ∑' m : ℤ, (z ^ w) ^ m / (1 - (a * Q ^ j) * (Q ^ w) ^ m) := tsum_mul_left
    _ = _ := by
          rw [QCalculus.tsum_bilateral_lambert hQw0 hQwz hzw1 haQj0 haQj]

private lemma zpow_ne_one_of_norm_lt_one {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {k : ℤ} (hk : k ≠ 0) : q ^ k ≠ 1 := by
  intro h
  have hnorm : ‖q ^ k‖ = 1 := by rw [h, norm_one]
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hpos' : 0 < (-k).toNat := by omega
    have hk_eq : k = -((-k).toNat : ℤ) := by omega
    rw [hk_eq, zpow_neg, zpow_natCast, norm_inv, norm_pow] at hnorm
    have hlt : ‖q‖ ^ (-k).toNat < 1 := pow_lt_one₀ (norm_nonneg q) hq1 hpos'.ne'
    have hgt : 1 < (‖q‖ ^ (-k).toNat)⁻¹ := one_lt_inv_iff₀.mpr ⟨pow_pos hq0 _, hlt⟩
    linarith
  · have hpos' : 0 < k.toNat := by omega
    have hk_eq : k = (k.toNat : ℤ) := by omega
    rw [hk_eq, zpow_natCast, norm_pow] at hnorm
    have hlt : ‖q‖ ^ k.toNat < 1 := pow_lt_one₀ (norm_nonneg q) hq1 hpos'.ne'
    linarith

private lemma pow_div_pow_eq_pow_sub {q : ℂ} (hq : q ≠ 0) {a b : ℕ} (hba : b ≤ a) :
    q ^ a / q ^ b = q ^ (a - b) := by
  rw [div_eq_iff (pow_ne_zero b hq), ← pow_add, Nat.sub_add_cancel hba]

private lemma pow_div_pow_eq_zpow_sub {q : ℂ} (hq : q ≠ 0) (a b : ℕ) :
    q ^ a / q ^ b = q ^ ((a : ℤ) - (b : ℤ)) := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hq]

/-- **Integer-exponent Andrews--Bressoud $w$-dissection** on the punctured open unit disk:
for $x, y, z, w \in \mathbb{N}$ with $1 \le w$, $0 < y < x$, $0 < z < x$, and
$0 < \lVert q \rVert < 1$,
\[
  \frac{(q^{y + z}; q^x)_\infty (q^{x - y - z}; q^x)_\infty (q^x; q^x)_\infty^2}
       {(q^z; q^x)_\infty (q^{x - z}; q^x)_\infty (q^y; q^x)_\infty (q^{x - y}; q^x)_\infty}
  = \sum_{j = 0}^{w - 1} q^{j y}
    \frac{(q^{w y + z + j x}; q^{w x})_\infty (q^{(w - j) x - w y - z}; q^{w x})_\infty
          (q^{w x}; q^{w x})_\infty^2}
         {(q^{j x + z}; q^{w x})_\infty (q^{(w - j) x - z}; q^{w x})_\infty
          (q^{w y}; q^{w x})_\infty (q^{(x - y) w}; q^{w x})_\infty}.
\] -/
theorem andrewsBressoud_dissection_pow {x y z w : ℕ} (hw : 1 ≤ w)
    (hy0 : 0 < y) (hyx : y < x) (hz0 : 0 < z) (hzx : z < x)
    {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ (y + z)) (q ^ x) *
        TauCeti.qPochhammerInf (q ^ ((x : ℤ) - (y : ℤ) - (z : ℤ))) (q ^ x) *
        TauCeti.qPochhammerInf (q ^ x) (q ^ x) ^ 2 /
      (TauCeti.qPochhammerInf (q ^ z) (q ^ x) *
        TauCeti.qPochhammerInf (q ^ (x - z)) (q ^ x) *
        TauCeti.qPochhammerInf (q ^ y) (q ^ x) *
        TauCeti.qPochhammerInf (q ^ (x - y)) (q ^ x)) =
      ∑ j ∈ Finset.range w, q ^ (j * y) *
        (TauCeti.qPochhammerInf (q ^ (w * y + z + j * x)) (q ^ (w * x)) *
          TauCeti.qPochhammerInf
            (q ^ ((((w - j) * x : ℕ) : ℤ) - (w * y : ℤ) - (z : ℤ))) (q ^ (w * x)) *
          TauCeti.qPochhammerInf (q ^ (w * x)) (q ^ (w * x)) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ (j * x + z)) (q ^ (w * x)) *
          TauCeti.qPochhammerInf (q ^ ((w - j) * x - z)) (q ^ (w * x)) *
          TauCeti.qPochhammerInf (q ^ (w * y)) (q ^ (w * x)) *
          TauCeti.qPochhammerInf (q ^ ((x - y) * w)) (q ^ (w * x)))) := by
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq0
  have hQ0 : q ^ x ≠ 0 := pow_ne_zero x hq_ne
  have hQz : ‖q ^ x‖ < ‖q ^ y‖ := by
    rw [norm_pow, norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ hq0 hq1 hyx
  have hz1 : ‖q ^ y‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 hy0.ne'
  have ha0 : q ^ z ≠ 0 := pow_ne_zero z hq_ne
  have ha : ∀ n : ℤ, 1 - q ^ z * (q ^ x) ^ n ≠ 0 := fun n ↦ by
    have hpow : q ^ z * (q ^ x) ^ n = q ^ ((z : ℤ) + (x : ℤ) * n) := by
      rw [← zpow_natCast q z, ← zpow_natCast q x, ← zpow_mul, ← zpow_add₀ hq_ne]
    rw [hpow, sub_ne_zero]
    refine (zpow_ne_one_of_norm_lt_one hq0 hq1 ?_).symm
    intro hzero
    have hmul : (x : ℤ) * (-n) = (z : ℤ) := by linarith
    have hlt : (-n) < 1 := by nlinarith
    have hgt : 0 < (-n) := by nlinarith
    omega
  have hmain := andrewsBressoud_dissection_complex hw hQ0 hQz hz1 ha0 ha
  have hlhs_az : q ^ z * q ^ y = q ^ (y + z) := by rw [← pow_add, add_comm]
  have hlhs_Qaz : q ^ x / (q ^ z * q ^ y) = q ^ ((x : ℤ) - (y : ℤ) - (z : ℤ)) := by
    rw [hlhs_az, pow_div_pow_eq_zpow_sub hq_ne]
    congr 1
    push_cast
    ring
  have hlhs_Qa : q ^ x / q ^ z = q ^ (x - z) := pow_div_pow_eq_pow_sub hq_ne hzx.le
  have hlhs_Qz : q ^ x / q ^ y = q ^ (x - y) := pow_div_pow_eq_pow_sub hq_ne hyx.le
  rw [hlhs_Qaz, hlhs_az, hlhs_Qa, hlhs_Qz] at hmain
  rw [hmain]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjw : j < w := Finset.mem_range.mp hj
  have hzj : z ≤ (w - j) * x := by
    have h1 : 1 ≤ w - j := by omega
    calc z ≤ x := hzx.le
      _ = 1 * x := (one_mul x).symm
      _ ≤ (w - j) * x := Nat.mul_le_mul_right x h1
  have hr1 : (q ^ y) ^ j = q ^ (j * y) := by rw [← pow_mul, mul_comm]
  have hrQ : (q ^ x) ^ w = q ^ (w * x) := by rw [← pow_mul, mul_comm]
  have hr_zw : (q ^ y) ^ w = q ^ (w * y) := by rw [← pow_mul, mul_comm]
  have hr_aQj : q ^ z * (q ^ x) ^ j = q ^ (j * x + z) := by
    rw [← pow_mul, ← pow_add, mul_comm x j, add_comm z (j * x)]
  have hr_aQjzw : q ^ z * (q ^ x) ^ j * (q ^ y) ^ w = q ^ (w * y + z + j * x) := by
    rw [hr_aQj, hr_zw, ← pow_add]
    congr 1
    ring
  have hr_QwaQjzw :
      (q ^ x) ^ w / (q ^ z * (q ^ x) ^ j * (q ^ y) ^ w) =
        q ^ ((((w - j) * x : ℕ) : ℤ) - (w * y : ℤ) - (z : ℤ)) := by
    rw [hrQ, hr_aQjzw, pow_div_pow_eq_zpow_sub hq_ne]
    congr 1
    have hsub : ((w - j) * x : ℕ) + j * x = w * x := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hjw.le]
    omega
  have hr_QwaQj : (q ^ x) ^ w / (q ^ z * (q ^ x) ^ j) = q ^ ((w - j) * x - z) := by
    rw [hrQ, hr_aQj, pow_div_pow_eq_pow_sub hq_ne]
    · congr 1
      have hsub : ((w - j) * x : ℕ) + j * x = w * x := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hjw.le]
      omega
    · have hsub : ((w - j) * x : ℕ) + j * x = w * x := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hjw.le]
      omega
  have hr_Qwzw : (q ^ x) ^ w / (q ^ y) ^ w = q ^ ((x - y) * w) := by
    rw [hrQ, hr_zw, pow_div_pow_eq_pow_sub hq_ne (Nat.mul_le_mul_left w hyx.le)]
    congr 1
    rw [mul_comm (x - y) w, Nat.mul_sub_left_distrib]
  rw [hr1, hr_QwaQjzw, hr_aQjzw, hr_QwaQj, hr_Qwzw, hr_aQj, hr_zw, hrQ]

end Dissection

section PowerSeries

/-- For any $a, m \in \mathbb{N}$ with $1 \le m$, the infinite $q$-Pochhammer function
$q \mapsto (q^a; q^m)_\infty$ is holomorphic on the open unit disk `Metric.ball 0 1`. -/
theorem differentiableOn_qPochhammerInf_pow {a m : ℕ} (hm : 1 ≤ m) :
    DifferentiableOn ℂ (fun q : ℂ ↦ TauCeti.qPochhammerInf (q ^ a) (q ^ m))
      (Metric.ball 0 1) := by
  have htprod :
      DifferentiableOn ℂ (fun q : ℂ ↦ ∏' n : ℕ, (1 - (q ^ m) ^ (n + 1) * q ^ a))
        (Metric.ball 0 1) :=
    TauCeti.differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball
      (differentiable_pow m).differentiableOn
      (fun q hq ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hq
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by omega))
      (differentiable_pow a).differentiableOn
  have hmul :=
    (((differentiable_const (1 : ℂ)).fun_sub
      (differentiable_pow a)).differentiableOn).fun_mul htprod
  simpa only [TauCeti.qPochhammerInf_def] using hmul

/-- Any quotient of products of two infinite $q$-Pochhammer symbols
$(q^{a_1}; q^m)_\infty (q^{a_2}; q^m)_\infty / ((q^{b_1}; q^m)_\infty (q^{b_2}; q^m)_\infty)$
with $m, b_1, b_2 \ge 1$ admits a convergent power-series expansion on the open unit disk
$\lVert q \rVert < 1$. -/
theorem exists_hasSum_qPochhammerInf_quotient {a₁ a₂ b₁ b₂ m : ℕ}
    (hm : 1 ≤ m) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) :
    ∃ c : ℕ → ℂ, ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n ↦ c n * q ^ n)
        ((TauCeti.qPochhammerInf (q ^ a₁) (q ^ m) *
          TauCeti.qPochhammerInf (q ^ a₂) (q ^ m)) /
        (TauCeti.qPochhammerInf (q ^ b₁) (q ^ m) *
          TauCeti.qPochhammerInf (q ^ b₂) (q ^ m))) := by
  let f : ℂ → ℂ := fun q ↦
    (TauCeti.qPochhammerInf (q ^ a₁) (q ^ m) * TauCeti.qPochhammerInf (q ^ a₂) (q ^ m)) /
      (TauCeti.qPochhammerInf (q ^ b₁) (q ^ m) * TauCeti.qPochhammerInf (q ^ b₂) (q ^ m))
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    refine ((differentiableOn_qPochhammerInf_pow hm).mul
      (differentiableOn_qPochhammerInf_pow hm)).div
      ((differentiableOn_qPochhammerInf_pow hm).mul
        (differentiableOn_qPochhammerInf_pow hm)) fun q hq ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hq
    have hqm : ‖q ^ m‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hqb₁ : ‖q ^ b₁‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hqb₂ : ‖q ^ b₂‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    exact mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqm hqb₁)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqm hqb₂)
  refine ⟨fun n ↦ (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n f 0, fun q hq ↦ ?_⟩
  have hmem : q ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
  have hts := Complex.hasSum_taylorSeries_on_ball hf hmem
  refine hts.congr_fun fun n ↦ ?_
  simp only [sub_zero, smul_eq_mul]
  ring

private lemma hasFPowerSeriesOnBall_of_hasSum {c : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (f q)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  have hrad : (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    have hlt_top : x < ⊤ := hx.trans (by simp)
    set r : NNReal := x.toNNReal
    have hrx : (r : ENNReal) = x := ENNReal.coe_toNNReal hlt_top.ne
    have hr1 : (r : ℝ) < 1 := by
      have : (r : ENNReal) < (1 : NNReal) := by simpa [hrx] using hx
      exact_mod_cast (ENNReal.coe_lt_coe.mp this)
    have hrC : ‖((r : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
      exact hr1
    have hsum : HasSum (fun n ↦ c n * ((r : ℝ) : ℂ) ^ n) (f (r : ℝ)) := hf (r : ℝ) hrC
    have htend0 : Tendsto (fun n ↦ c n * ((r : ℝ) : ℂ) ^ n) atTop (nhds 0) := by
      simpa [Nat.cofinite_eq_atTop] using hsum.summable.tendsto_cofinite_zero
    have hnorm0 : Tendsto (fun n ↦ ‖FormalMultilinearSeries.ofScalars ℂ c n‖ * (r : ℝ) ^ n)
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n ↦ ‖c n * ((r : ℝ) : ℂ) ^ n‖) atTop (nhds 0) := by
        simpa using htend0.norm
      refine h1.congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg,
        FormalMultilinearSeries.ofScalars_norm]
    have hle : (r : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius :=
      (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_tendsto hnorm0
    exact hrx ▸ hle
  refine ⟨hrad, one_pos, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right] at hy
  have hy' : ‖y‖ < 1 := by
    have : ENNReal.ofReal ‖y‖ < ENNReal.ofReal 1 := by simpa [ofReal_norm] using hy
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp this
  simpa [FormalMultilinearSeries.ofScalars, mul_comm] using hf y hy'

/-- If a power series $\sum_{n=0}^\infty c_n q^n$ converges to $f(q)$ on the open unit disk
$\lVert q \rVert < 1$ and $f(q) = 0$ on the punctured disk $0 < \lVert q \rVert < 1$, then
$c_n = 0$ for every $n \in \mathbb{N}$. -/
theorem hasSum_eq_zero_of_eq_zero_on_punctured_ball {c : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (f q))
    (hzero : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 → f q = 0) :
    ∀ n : ℕ, c n = 0 := by
  have hps : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 1 :=
    hasFPowerSeriesOnBall_of_hasSum hf
  have hf0 : f 0 = 0 := by
    have hcont : ContinuousAt f 0 := hps.analyticAt.continuousAt
    have htend : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℂ)⁻¹) atTop (nhds 0) := by
      have hnat : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      have hinv : Tendsto (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hnat
      have hreal := (Complex.continuous_ofReal.tendsto 0).comp hinv
      rw [Complex.ofReal_zero] at hreal
      refine hreal.congr fun k ↦ ?_
      simp
    have hcomp : Tendsto (fun k : ℕ ↦ f (((k + 2 : ℕ) : ℂ)⁻¹)) atTop (nhds (f 0)) :=
      hcont.tendsto.comp htend
    have hconst : Tendsto (fun k : ℕ ↦ f (((k + 2 : ℕ) : ℂ)⁻¹)) atTop (nhds 0) := by
      refine tendsto_const_nhds.congr fun k ↦ (hzero _ ?_ ?_).symm
      · rw [norm_inv, Complex.norm_natCast]
        positivity
      · rw [norm_inv, Complex.norm_natCast]
        have hk : (1 : ℝ) < (k + 2 : ℕ) := by exact_mod_cast (by omega : 1 < k + 2)
        exact inv_lt_one_of_one_lt₀ hk
    exact tendsto_nhds_unique hcomp hconst
  have hall : ∀ᶠ q in 𝓝 (0 : ℂ), f q = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    by_cases hq0 : q = 0
    · rw [hq0, hf0]
    · exact hzero q (norm_pos_iff.mpr hq0) hq
  have h0ps :
      HasFPowerSeriesAt (fun _ : ℂ ↦ (0 : ℂ))
        (FormalMultilinearSeries.ofScalars ℂ fun _ ↦ (0 : ℂ)) 0 :=
    (hasFPowerSeriesOnBall_of_hasSum (c := fun _ ↦ (0 : ℂ)) (f := fun _ ↦ (0 : ℂ))
      fun _ _ ↦ by simp).hasFPowerSeriesAt
  have heq :
      FormalMultilinearSeries.ofScalars ℂ c =
        FormalMultilinearSeries.ofScalars ℂ (fun _ ↦ (0 : ℂ)) :=
    hps.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually h0ps hall
  intro n
  have hval := congr_arg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ 1)) heq
  simpa [FormalMultilinearSeries.ofScalars] using hval

private lemma rootOfUnity_pow_eq_one {w : ℕ} (hw : 1 ≤ w) :
    Complex.exp (2 * Real.pi * Complex.I / (w : ℂ)) ^ w = 1 := by
  have hwC : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hwC, Complex.exp_two_pi_mul_I]

private lemma norm_rootOfUnity (w : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (w : ℂ))‖ = 1 := by
  have harg : 2 * Real.pi * Complex.I / (w : ℂ) =
      ((2 * Real.pi / (w : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma rootOfUnity_orthogonality {w : ℕ} (hw : 1 ≤ w) {r : ℕ} (hr : r < w) (n : ℕ) :
    (∑ k ∈ Finset.range w,
      Complex.exp (2 * Real.pi * Complex.I / (w : ℂ)) ^ (-(k * r : ℤ)) *
        (Complex.exp (2 * Real.pi * Complex.I / (w : ℂ)) ^ k) ^ n) =
      if n % w = r then (w : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (w : ℂ))
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζw : ζ ^ w = 1 := rootOfUnity_pow_eq_one hw
  have hterm : ∀ k : ℕ,
      ζ ^ (-(k * r : ℤ)) * (ζ ^ k) ^ n = (ζ ^ ((n : ℤ) - (r : ℤ))) ^ k := fun k ↦ by
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hζ0, ← zpow_natCast (ζ ^ ((n : ℤ) - (r : ℤ))) k,
      ← zpow_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  set ξ : ℂ := ζ ^ ((n : ℤ) - (r : ℤ))
  split_ifs with hmod
  · have hdiv : (w : ℤ) ∣ ((n : ℤ) - (r : ℤ)) := by
      have h1 : (n : ℤ) % (w : ℤ) = (r : ℤ) := by
        rw [← Int.natCast_emod, hmod]
      exact ⟨n / w, by
        have hed := Int.mul_ediv_add_emod (n : ℤ) (w : ℤ)
        have hq : (n : ℤ) / (w : ℤ) = ((n / w : ℕ) : ℤ) := rfl
        linarith⟩
    rcases hdiv with ⟨m, hm⟩
    have hξ : ξ = 1 := by
      dsimp only [ξ]
      rw [hm, zpow_mul, zpow_natCast, hζw, one_zpow]
    simp [hξ]
  · have hξw : ξ ^ w = 1 := by
      dsimp only [ξ]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζw, one_zpow]
    have hξ1 : ξ ≠ 1 := by
      intro hξ
      dsimp only [ξ, ζ] at hξ
      rw [← Complex.exp_intCast_mul, Complex.exp_eq_one_iff] at hξ
      rcases hξ with ⟨m, hm⟩
      have hwC : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (((n : ℤ) - (r : ℤ) : ℤ) : ℂ) = ((m * (w : ℤ) : ℤ) : ℂ) := by
        have h1 : (((n : ℤ) - (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) * (w : ℂ) := by
          have h0 := congr_arg (· * (w : ℂ)) hm
          rw [mul_assoc, div_mul_cancel₀ _ hwC] at h0
          exact h0
        have h2 : (((n : ℤ) - (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
            ((m * (w : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast at h1 ⊢
          linear_combination h1
        exact mul_right_cancel₀ h2piI h2
      have hint : (n : ℤ) - (r : ℤ) = m * (w : ℤ) := Int.cast_injective hmul
      have hmod' : (n : ℤ) % (w : ℤ) = (r : ℤ) := by
        have h1 : (n : ℤ) = (w : ℤ) * m + (r : ℤ) := by linarith
        rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have hnat : n % w = r := by
        exact_mod_cast (by simpa [Int.natCast_emod] using hmod' : ((n % w : ℕ) : ℤ) = (r : ℤ))
      exact hmod hnat
    rw [geom_sum_eq hξ1, hξw, sub_self, zero_div]

/-- **Root-of-unity multisection vanishing criterion**: if $\sum_{n=0}^\infty c_n q^n = f(q)$ on
the open unit disk $\lVert q \rVert < 1$, and for $w \ge 1$, $r < w$, and
$\zeta = \exp(2\pi i / w)$ the multisection sum
$\sum_{k=0}^{w-1} \zeta^{-k r} f(\zeta^k q)$ vanishes on $0 < \lVert q \rVert < 1$, then
$c_{w n + r} = 0$ for every $n \in \mathbb{N}$. -/
theorem coeff_eq_zero_of_rootOfUnity_sum_eq_zero {w r : ℕ} (hw : 1 ≤ w) (hr : r < w)
    {c : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ c n * q ^ n) (f q))
    (hsum : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
      ∑ k ∈ Finset.range w,
        Complex.exp (2 * Real.pi * Complex.I / (w : ℂ)) ^ (-(k * r : ℤ)) *
          f (Complex.exp (2 * Real.pi * Complex.I / (w : ℂ)) ^ k * q) = 0) :
    ∀ n : ℕ, c (w * n + r) = 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (w : ℂ))
  let d : ℕ → ℂ := fun n ↦ if n % w = r then (w : ℂ) * c n else 0
  let g : ℂ → ℂ := fun q ↦ ∑ k ∈ Finset.range w, ζ ^ (-(k * r : ℤ)) * f (ζ ^ k * q)
  have hg : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n ↦ d n * q ^ n) (g q) := fun q hq ↦ by
    have hterm : ∀ k ∈ Finset.range w,
        HasSum (fun n ↦ ζ ^ (-(k * r : ℤ)) * (c n * (ζ ^ k * q) ^ n))
          (ζ ^ (-(k * r : ℤ)) * f (ζ ^ k * q)) := fun k _ ↦ by
      have hnorm : ‖ζ ^ k * q‖ < 1 := by
        rw [norm_mul, norm_pow, norm_rootOfUnity, one_pow, one_mul]
        exact hq
      exact (hf (ζ ^ k * q) hnorm).mul_left _
    have htot := hasSum_sum hterm
    refine htot.congr_fun fun n ↦ ?_
    have hfac :
        (∑ k ∈ Finset.range w, ζ ^ (-(k * r : ℤ)) * (c n * (ζ ^ k * q) ^ n)) =
          (∑ k ∈ Finset.range w, ζ ^ (-(k * r : ℤ)) * (ζ ^ k) ^ n) * (c n * q ^ n) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow]
      ring
    rw [hfac, rootOfUnity_orthogonality hw hr n]
    dsimp only [d]
    split_ifs <;> ring
  have hd : ∀ n : ℕ, d n = 0 := hasSum_eq_zero_of_eq_zero_on_punctured_ball hg hsum
  intro n
  have hdn := hd (w * n + r)
  have hmod : (w * n + r) % w = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp only [d, hmod, ↓reduceIte] at hdn
  exact (mul_eq_zero.mp hdn).resolve_left (Nat.cast_ne_zero.mpr (by omega))

end PowerSeries

section VanishingTheorem

/-- **Andrews--Bressoud Vanishing Coefficient Theorem** (1979): let $w, y \in \mathbb{N}$ satisfy
$0 < y < w$, `Odd y`, and `Nat.Coprime y w`. If $c : \mathbb{N} \to \mathbb{C}$ is the
power-series coefficient sequence of
\[
  \frac{(q^{w - y}; q^{2w})_\infty (q^{w + y}; q^{2w})_\infty}
       {(q^y; q^{2w})_\infty (q^{2w - y}; q^{2w})_\infty}
\]
on the open unit disk $\lVert q \rVert < 1$, then
$c_{w n + r} = 0$ for all $n \in \mathbb{N}$, where
$r = \bigl(\frac{2w - y - 1}{2} \cdot y\bigr) \bmod w$. -/
theorem andrewsBressoud_vanishing_coeff {w y : ℕ}
    (hy0 : 0 < y) (hyw : y < w) (hodd : Odd y) (hcop : Nat.Coprime y w)
    {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n ↦ c n * q ^ n)
        ((TauCeti.qPochhammerInf (q ^ (w - y)) (q ^ (2 * w)) *
          TauCeti.qPochhammerInf (q ^ (w + y)) (q ^ (2 * w))) /
        (TauCeti.qPochhammerInf (q ^ y) (q ^ (2 * w)) *
          TauCeti.qPochhammerInf (q ^ (2 * w - y)) (q ^ (2 * w))))) :
    ∀ n : ℕ, c (w * n + ((2 * w - y - 1) / 2 * y) % w) = 0 := by
  have hw1 : 1 ≤ w := by omega
  set j₀ : ℕ := (2 * w - y - 1) / 2
  set r : ℕ := (j₀ * y) % w
  have hr : r < w := Nat.mod_lt _ (by omega)
  have hj₀_mul : 2 * j₀ = 2 * w - y - 1 := by
    rcases hodd with ⟨t, ht⟩
    dsimp only [j₀]
    omega
  have hj₀_lt : j₀ < w := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (w : ℂ))
  have hζw : ζ ^ w = 1 := rootOfUnity_pow_eq_one hw1
  let F : ℂ → ℂ := fun q ↦
    (TauCeti.qPochhammerInf (q ^ (w - y)) (q ^ (2 * w)) *
      TauCeti.qPochhammerInf (q ^ (w + y)) (q ^ (2 * w))) /
    (TauCeti.qPochhammerInf (q ^ y) (q ^ (2 * w)) *
      TauCeti.qPochhammerInf (q ^ (2 * w - y)) (q ^ (2 * w)))
  refine coeff_eq_zero_of_rootOfUnity_sum_eq_zero hw1 hr hc fun q hq0 hq1 ↦ ?_
  let H : ℕ → ℂ → ℂ := fun j q ↦
    (TauCeti.qPochhammerInf (q ^ w) (q ^ (2 * w)) ^ 2 /
      TauCeti.qPochhammerInf (q ^ (2 * w)) (q ^ (2 * w)) ^ 2) *
    (TauCeti.qPochhammerInf (q ^ (w * y + w + j * (2 * w))) (q ^ (w * (2 * w))) *
      TauCeti.qPochhammerInf
        (q ^ ((((w - j) * (2 * w) : ℕ) : ℤ) - (w * y : ℤ) - (w : ℤ))) (q ^ (w * (2 * w))) *
      TauCeti.qPochhammerInf (q ^ (w * (2 * w))) (q ^ (w * (2 * w))) ^ 2 /
    (TauCeti.qPochhammerInf (q ^ (j * (2 * w) + w)) (q ^ (w * (2 * w))) *
      TauCeti.qPochhammerInf (q ^ ((w - j) * (2 * w) - w)) (q ^ (w * (2 * w))) *
      TauCeti.qPochhammerInf (q ^ (w * y)) (q ^ (w * (2 * w))) *
      TauCeti.qPochhammerInf (q ^ ((2 * w - y) * w)) (q ^ (w * (2 * w)))))
  have hF_eq : ∀ q' : ℂ, 0 < ‖q'‖ → ‖q'‖ < 1 →
      F q' = ∑ j ∈ Finset.range w, q' ^ (j * y) * H j q' := fun q' hq'0 hq'1 ↦ by
    have hdis := andrewsBressoud_dissection_pow hw1 hy0 (by omega : y < 2 * w)
      (by omega : 0 < w) (by omega : w < 2 * w) hq'0 hq'1
    have h2w_ne : TauCeti.qPochhammerInf (q' ^ (2 * w)) (q' ^ (2 * w)) ≠ 0 := by
      have hnorm : ‖q' ^ (2 * w)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q') hq'1 (by omega)
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm hnorm
    have hw_ne : TauCeti.qPochhammerInf (q' ^ w) (q' ^ (2 * w)) ≠ 0 := by
      have hnorm1 : ‖q' ^ (2 * w)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q') hq'1 (by omega)
      have hnorm2 : ‖q' ^ w‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q') hq'1 (by omega)
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm1 hnorm2
    have hexp_sub : ((2 * w : ℕ) : ℤ) - (y : ℤ) - (w : ℤ) = ((w - y : ℕ) : ℤ) := by omega
    have hsub_w : 2 * w - w = w := by omega
    have hadd_wy : y + w = w + y := add_comm y w
    rw [hadd_wy, hexp_sub, zpow_natCast, hsub_w] at hdis
    have hfac :
        F q' =
          (TauCeti.qPochhammerInf (q' ^ w) (q' ^ (2 * w)) ^ 2 /
            TauCeti.qPochhammerInf (q' ^ (2 * w)) (q' ^ (2 * w)) ^ 2) *
          (TauCeti.qPochhammerInf (q' ^ (w + y)) (q' ^ (2 * w)) *
            TauCeti.qPochhammerInf (q' ^ (w - y)) (q' ^ (2 * w)) *
            TauCeti.qPochhammerInf (q' ^ (2 * w)) (q' ^ (2 * w)) ^ 2 /
          (TauCeti.qPochhammerInf (q' ^ w) (q' ^ (2 * w)) *
            TauCeti.qPochhammerInf (q' ^ w) (q' ^ (2 * w)) *
            TauCeti.qPochhammerInf (q' ^ y) (q' ^ (2 * w)) *
            TauCeti.qPochhammerInf (q' ^ (2 * w - y)) (q' ^ (2 * w)))) := by
      dsimp only [F]
      field_simp [h2w_ne, hw_ne]
    rw [hfac, hdis, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [H]
    ring
  have hH_inv : ∀ j ∈ Finset.range w, ∀ k : ℕ, H j (ζ ^ k * q) = H j q := fun j hj k ↦ by
    have hjw : j < w := Finset.mem_range.mp hj
    have hpow_w : (ζ ^ k * q) ^ w = q ^ w := by
      rw [mul_pow, ← pow_mul, mul_comm k w, pow_mul, hζw, one_pow, one_mul]
    have hmul_pow : ∀ m : ℕ, (ζ ^ k * q) ^ (w * m) = q ^ (w * m) := fun m ↦ by
      rw [pow_mul, pow_mul, hpow_w]
    have hmul_pow' : ∀ m : ℕ, (ζ ^ k * q) ^ (m * w) = q ^ (m * w) := fun m ↦ by
      rw [mul_comm m w]; exact hmul_pow m
    have hmul_zpow : ∀ m : ℤ, (ζ ^ k * q) ^ ((w : ℤ) * m) = q ^ ((w : ℤ) * m) := fun m ↦ by
      rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hpow_w]
    have he1 : w * y + w + j * (2 * w) = w * (y + 1 + 2 * j) := by ring
    have he2 : j * (2 * w) + w = w * (2 * j + 1) := by ring
    have he3 : (w - j) * (2 * w) - w = w * (2 * (w - j) - 1) := by
      have h1 : 1 ≤ w - j := by omega
      have h2 : w ≤ (w - j) * (2 * w) := by
        calc w = 1 * (1 * w) := by ring
          _ ≤ (w - j) * (2 * w) := Nat.mul_le_mul h1 (by omega)
      zify [h1, h2, (by omega : 1 ≤ 2 * (w - j))]
      ring
    have he4 : (((w - j) * (2 * w) : ℕ) : ℤ) - (w * y : ℤ) - (w : ℤ) =
        (w : ℤ) * (2 * ((w - j : ℕ) : ℤ) - (y : ℤ) - 1) := by
      push_cast
      ring
    dsimp only [H]
    rw [he1, he2, he3, he4, hpow_w, hmul_pow' 2, hmul_pow (2 * w), hmul_pow (y + 1 + 2 * j),
      hmul_zpow, hmul_pow (2 * j + 1), hmul_pow (2 * (w - j) - 1), hmul_pow y,
      hmul_pow' (2 * w - y)]
  have hH_j0 : H j₀ q = 0 := by
    have hexp0 : (((w - j₀) * (2 * w) : ℕ) : ℤ) - (w * y : ℤ) - (w : ℤ) = 0 := by
      have h1 : 2 * (w - j₀) = y + 1 := by omega
      have h2 : (w - j₀) * (2 * w) = w * (2 * (w - j₀)) := by ring
      rw [h2, h1]
      push_cast
      ring
    dsimp only [H]
    rw [hexp0, zpow_zero, TauCeti.qPochhammerInf_one_left]
    ring
  have hrewrite :
      (∑ k ∈ Finset.range w, ζ ^ (-(k * r : ℤ)) * F (ζ ^ k * q)) =
        ∑ j ∈ Finset.range w,
          (∑ k ∈ Finset.range w, ζ ^ (-(k * r : ℤ)) * (ζ ^ k) ^ (j * y)) *
            (q ^ (j * y) * H j q) := by
    have h1 :
        (∑ k ∈ Finset.range w, ζ ^ (-(k * r : ℤ)) * F (ζ ^ k * q)) =
          ∑ k ∈ Finset.range w, ∑ j ∈ Finset.range w,
            ζ ^ (-(k * r : ℤ)) * ((ζ ^ k) ^ (j * y) * (q ^ (j * y) * H j q)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnorm : ‖ζ ^ k * q‖ = ‖q‖ := by
        rw [norm_mul, norm_pow, norm_rootOfUnity, one_pow, one_mul]
      rw [hF_eq (ζ ^ k * q) (by rwa [hnorm]) (by rwa [hnorm]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hH_inv j hj k, mul_pow, mul_assoc]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hrewrite]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  by_cases hjj₀ : j = j₀
  · rw [hjj₀, hH_j0, mul_zero, mul_zero]
  · rw [rootOfUnity_orthogonality hw1 hr (j * y)]
    have hne : (j * y) % w ≠ r := by
      intro heq
      have hmod : y * j ≡ y * j₀ [MOD w] := by
        change (y * j) % w = (y * j₀) % w
        rw [mul_comm y j, mul_comm y j₀]
        exact heq
      have hmod' : j ≡ j₀ [MOD w] := hmod.cancel_left_of_coprime hcop.symm
      have hjw : j < w := Finset.mem_range.mp hj
      have hjeq : j = j₀ := by
        have h1 : j % w = j₀ % w := hmod'
        rwa [Nat.mod_eq_of_lt hjw, Nat.mod_eq_of_lt hj₀_lt] at h1
      exact hjj₀ hjeq
    simp [hne]

end VanishingTheorem

section Witnesses

/-- Concrete non-vacuity witness for `andrewsBressoud_dissection_pow` at
$w = 2$, $x = 4$, $y = 1$, $z = 2$, and $q = 1 / 2 \in \mathbb{C}$, showing that both sides are
equal and strictly nonzero. -/
theorem andrewsBressoud_dissection_pow_witness :
    let q : ℂ := (1 / 2 : ℂ)
    TauCeti.qPochhammerInf (q ^ 3) (q ^ 4) *
        TauCeti.qPochhammerInf (q ^ ((4 : ℤ) - 1 - 2)) (q ^ 4) *
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2 /
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) *
        TauCeti.qPochhammerInf (q ^ 1) (q ^ 4) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 4)) =
      ∑ j ∈ Finset.range 2, q ^ (j * 1) *
        (TauCeti.qPochhammerInf (q ^ (2 * 1 + 2 + j * 4)) (q ^ (2 * 4)) *
          TauCeti.qPochhammerInf
            (q ^ ((((2 - j) * 4 : ℕ) : ℤ) - (2 * 1 : ℤ) - 2)) (q ^ (2 * 4)) *
          TauCeti.qPochhammerInf (q ^ (2 * 4)) (q ^ (2 * 4)) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ (j * 4 + 2)) (q ^ (2 * 4)) *
          TauCeti.qPochhammerInf (q ^ ((2 - j) * 4 - 2)) (q ^ (2 * 4)) *
          TauCeti.qPochhammerInf (q ^ (2 * 1)) (q ^ (2 * 4)) *
          TauCeti.qPochhammerInf (q ^ ((4 - 1) * 2)) (q ^ (2 * 4)))) ∧
    TauCeti.qPochhammerInf (q ^ 3) (q ^ 4) *
        TauCeti.qPochhammerInf (q ^ ((4 : ℤ) - 1 - 2)) (q ^ 4) *
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2 /
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) *
        TauCeti.qPochhammerInf (q ^ 1) (q ^ 4) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 4)) ≠ 0 := by
  dsimp only
  have hq0 : 0 < ‖(1 / 2 : ℂ)‖ := by norm_num
  have hq1 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine ⟨andrewsBressoud_dissection_pow (x := 4) (y := 1) (z := 2) (w := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) hq0 hq1, ?_⟩
  have hq4 : ‖(1 / 2 : ℂ) ^ 4‖ < 1 := by norm_num
  have hq3 : ‖(1 / 2 : ℂ) ^ 3‖ < 1 := by norm_num
  have hq2 : ‖(1 / 2 : ℂ) ^ 2‖ < 1 := by norm_num
  have hq1' : ‖(1 / 2 : ℂ) ^ 1‖ < 1 := by norm_num
  have h1 : TauCeti.qPochhammerInf ((1 / 2 : ℂ) ^ ((4 : ℤ) - 1 - 2)) ((1 / 2 : ℂ) ^ 4) ≠ 0 := by
    have he : ((4 : ℤ) - 1 - 2) = 1 := by norm_num
    rw [he, zpow_one]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq1
  refine div_ne_zero
    (mul_ne_zero
      (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq3) h1)
      (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4)))
    (mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq2)
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq2))
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq1'))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq3))

/-- Concrete non-vacuity witness for `andrewsBressoud_vanishing_coeff` at $w = 3$ and $y = 1$:
the quotient $(q^2; q^6)_\infty (q^4; q^6)_\infty / ((q; q^6)_\infty (q^5; q^6)_\infty)$ has a
convergent power series $\sum_{n=0}^\infty c_n q^n$ on $\lVert q \rVert < 1$ with $c_0 = 1$
and $c_{3n + 2} = 0$ for every $n \in \mathbb{N}$. -/
theorem andrewsBressoud_vanishing_coeff_witness_three :
    ∃ c : ℕ → ℂ,
      (∀ q : ℂ, ‖q‖ < 1 →
        HasSum (fun n ↦ c n * q ^ n)
          ((TauCeti.qPochhammerInf (q ^ 2) (q ^ 6) *
            TauCeti.qPochhammerInf (q ^ 4) (q ^ 6)) /
          (TauCeti.qPochhammerInf (q ^ 1) (q ^ 6) *
            TauCeti.qPochhammerInf (q ^ 5) (q ^ 6)))) ∧
      c 0 = 1 ∧
      ∀ n : ℕ, c (3 * n + 2) = 0 := by
  obtain ⟨c, hc⟩ := exists_hasSum_qPochhammerInf_quotient
    (a₁ := 2) (a₂ := 4) (b₁ := 1) (b₂ := 5) (m := 6) (by decide) (by decide) (by decide)
  refine ⟨c, hc, ?_, ?_⟩
  · have h0 := hc 0 (by simp)
    have hsum0 : HasSum (fun n : ℕ ↦ c n * (0 : ℂ) ^ n) (c 0) := by
      simpa using hasSum_ite_eq (0 : ℕ) (c 0) |>.congr_fun fun n ↦ by
        cases n with
        | zero => simp
        | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
    have hval := hsum0.unique h0
    simpa [TauCeti.qPochhammerInf_zero_left] using hval
  · have hvan := andrewsBressoud_vanishing_coeff (w := 3) (y := 1)
      (by decide) (by decide) (by decide) (by decide) hc
    simpa using hvan

end Witnesses

end QSeries
