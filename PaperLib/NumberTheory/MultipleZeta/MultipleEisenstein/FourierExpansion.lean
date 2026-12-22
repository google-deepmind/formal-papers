module

public import PaperLib.NumberTheory.MultipleZeta.MultipleEisenstein.Basic
public import PaperLib.NumberTheory.MultipleZeta.MultipleEisenstein.DivisorSeries
public import PaperLib.NumberTheory.MultipleZeta.Basic

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Fourier Expansions of Single and Double Multiple Eisenstein Series

This module establishes the Gangl--Kaneko--Zagier Fourier expansions ($q$-expansions with
$q = \exp(2\pi i \tau)$) for depth-$1$ (`PaperLib.MultipleEisenstein.singleEisenstein`) and
depth-$2$ (`PaperLib.MultipleEisenstein.doubleEisenstein`) multiple Eisenstein series on the upper
half-plane $\mathbb{H}$ under standard Lean axioms:

- `PaperLib.MultipleEisenstein.multipleZeta_two_coe` and
  `PaperLib.MultipleEisenstein.multipleZeta_four_coe`: explicit evaluations $\zeta(2) = \pi^2 / 6$
  and $\zeta(4) = \pi^4 / 90$ in $\mathbb{C}$.
- `PaperLib.MultipleEisenstein.singleEisenstein_eq_fourier`: depth-$1$ Fourier expansion
  $$G_k(\tau) = \zeta(k) + (-2\pi i)^k g_k(q) \qquad (k \ge 3).$$
- `PaperLib.MultipleEisenstein.doubleEisenstein_eq_fourier`: depth-$2$ Fourier expansion
  $$G_{a,b}(\tau) = \zeta(a,b) + (-2\pi i)^a \zeta(b)\,g_a(q) + (-2\pi i)^{a+b} g_{a,b}(q)$$
  $$+ \sum_{j=2}^a (-1)^b \binom{a+b-j-1}{b-1} \zeta(a+b-j) (-2\pi i)^j g_j(q)$$
  $$+ \sum_{j=2}^b (-1)^{b-j} \binom{a+b-j-1}{a-1} \zeta(a+b-j) (-2\pi i)^j g_j(q)$$
  for all integers $a \ge 3$ and $b \ge 2$, proved by partitioning the lattice summation domain
  into four regimes and applying partial fractions, telescoping of the simple-pole difference over
  $\mathbb{Z}$, and the Lipschitz summation identity on horizontal rows.

## Main declarations

- `PaperLib.MultipleEisenstein.multipleZeta_two_coe`,
  `PaperLib.MultipleEisenstein.multipleZeta_four_coe`
- `PaperLib.MultipleEisenstein.singleEisenstein_eq_fourier`
- `PaperLib.MultipleEisenstein.doubleEisenstein_eq_fourier`

## References

* Herbert Gangl, Masanobu Kaneko, and Don Zagier, *Double Zeta Values and Modular Forms*, in
  *Automorphic Forms and Zeta Functions*, World Scientific, 2006,
  `doi:10.1142/9789812774415_0004`.
* Henrik Bachmann, *The algebra of bi-brackets and regularized multiple Eisenstein series*, Journal
  of Number Theory **200** (2019), 260–294, `doi:10.1016/j.jnt.2018.12.006`.
* Tom M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Graduate Texts in
  Mathematics, Springer New York, 1990, `doi:10.1007/978-1-4612-0999-7`.
* Jianqiang Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*,
  Series on Number Theory and Its Applications, World Scientific, 2015, `doi:10.1142/9634`.
* Henrik Bachmann, *A Weighted Sum Formula for Double Eisenstein Series*, arXiv:2607.21358
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset
open scoped Topology UpperHalfPlane

namespace PaperLib.MultipleEisenstein

/-! ### Section 1: Special Zeta Values -/

/-- Explicit complex evaluation $\zeta(2) = \pi^2 / 6$. -/
theorem multipleZeta_two_coe :
    (MultipleZeta.multipleZeta [2] : ℂ) = (Real.pi : ℂ) ^ 2 / 6 := by
  rw [MultipleZeta.multipleZeta_singleton_eq_riemannZeta (by decide), Nat.cast_ofNat,
    riemannZeta_two]

/-- Explicit complex evaluation $\zeta(4) = \pi^4 / 90$. -/
theorem multipleZeta_four_coe :
    (MultipleZeta.multipleZeta [4] : ℂ) = (Real.pi : ℂ) ^ 4 / 90 := by
  rw [MultipleZeta.multipleZeta_singleton_eq_riemannZeta (by decide), Nat.cast_ofNat,
    riemannZeta_four]

/-! ### Section 2: Horizontal Row Evaluations, Telescoping, and Partial Fractions -/

private def natSuccPNatEquiv : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun n := n.val - 1
  left_inv _ := rfl
  right_inv n := PNat.eq (Nat.sub_add_cancel n.pos)

private lemma summable_norm_pnat_one_div_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℕ+ ↦ ‖1 / ((n : ℂ) ^ k)‖) := by
  have hreal : Summable (fun n : ℕ ↦ ((n : ℝ) ^ k)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega)
  refine (hreal.comp_injective PNat.coe_injective).congr fun n ↦ ?_
  simp only [Function.comp_apply, one_div, norm_inv, norm_pow, Complex.norm_natCast]

private lemma summable_norm_nat_succ_one_div_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℕ ↦ ‖1 / ((n + 1 : ℂ) ^ k)‖) :=
  (natSuccPNatEquiv.summable_iff.mpr (summable_norm_pnat_one_div_pow hk)).congr fun n ↦ by
    change ‖1 / (((n + 1 : ℕ) : ℂ) ^ k)‖ = _; push_cast; rfl

private lemma multipleZeta_singleton_coe_eq_tsum_nat (k : ℕ) :
    (MultipleZeta.multipleZeta [k] : ℂ) = ∑' n : ℕ, 1 / ((n + 1 : ℂ) ^ k) := by
  rw [MultipleZeta.multipleZeta_singleton, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by push_cast; rfl

private lemma multipleZeta_singleton_coe_eq_tsum_pnat (k : ℕ) :
    (MultipleZeta.multipleZeta [k] : ℂ) = ∑' n : ℕ+, 1 / ((n : ℂ) ^ k) := by
  rw [multipleZeta_singleton_coe_eq_tsum_nat, ← natSuccPNatEquiv.tsum_eq]
  exact tsum_congr fun n ↦ by change _ = 1 / (((n + 1 : ℕ) : ℂ) ^ k); push_cast; rfl

private lemma pnat_mul_uhp_im_pos (m : ℕ+) (τ : ℍ) : 0 < ((m : ℂ) * (τ : ℂ)).im := by
  simpa using mul_pos (Nat.cast_pos.mpr m.pos : (0 : ℝ) < (m : ℕ)) τ.im_pos

private lemma pnat_mul_tau_add_int_ne_zero (m : ℕ+) (τ : ℍ) (n : ℤ) :
    (m : ℂ) * (τ : ℂ) + (n : ℂ) ≠ 0 := by
  intro h
  have him : ((m : ℂ) * (τ : ℂ) + (n : ℂ)).im = 0 := by rw [h, Complex.zero_im]
  exact (by simpa using pnat_mul_uhp_im_pos m τ : 0 < ((m : ℂ) * (τ : ℂ) + (n : ℂ)).im).ne' him

private lemma summable_row_norm {k : ℕ} (hk : 2 ≤ k) (m : ℕ+) (τ : ℍ) :
    Summable (fun n : ℤ ↦ ‖1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ k‖) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hb := (EisensteinSeries.linear_inv_isBigO_right (m : ℤ) τ).norm_left.norm_right.pow k
  have hsum : Summable (fun n : ℤ ↦ (|(n : ℝ)| ^ (k : ℝ))⁻¹) :=
    (Real.summable_abs_int_rpow hk').congr fun b ↦ Real.rpow_neg (abs_nonneg _) k
  exact summable_of_isBigO hsum <| hb.congr'
    (Eventually.of_forall fun n ↦ by simp [one_div])
    (Eventually.of_forall fun n ↦ by simp [Real.rpow_natCast])

private lemma summable_row {k : ℕ} (hk : 2 ≤ k) (m : ℕ+) (τ : ℍ) :
    Summable (fun n : ℤ ↦ 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ k) :=
  (summable_row_norm hk m τ).of_norm

private lemma tsum_row_eq_qExpansion {k : ℕ} (hk : 2 ≤ k) (m : ℕ+) (τ : ℍ) :
    (∑' n : ℤ, 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ k) =
      (-2 * Real.pi * Complex.I) ^ k *
        ∑' n : ℕ+, (((n : ℂ) ^ (k - 1)) / (((k - 1).factorial : ℕ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * τ) ^ ((m : ℕ) * (n : ℕ)) := by
  have H := EisensteinSeries.qExpansion_identity_pnat (k := k - 1) (by omega)
    ⟨(m : ℂ) * (τ : ℂ), pnat_mul_uhp_im_pos m τ⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at H
  change (∑' n : ℤ, 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ k) = _ at H
  rw [H, div_eq_mul_inv, mul_assoc,
    ← congrArg ((-2 * Real.pi * Complex.I) ^ k * ·) (tsum_mul_left)]
  refine congrArg _ (tsum_congr fun n ↦ ?_)
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (τ : ℂ))) ^ (n : ℕ) =
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ ((m : ℕ) * (n : ℕ)) := by
    rw [← exp_natCast_mul, ← exp_natCast_mul]; congr 1; push_cast; ring
  change (((k - 1).factorial : ℕ) : ℂ)⁻¹ * ((n : ℂ) ^ (k - 1) *
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (τ : ℂ))) ^ (n : ℕ)) = _
  rw [hexp, div_eq_mul_inv]; ring

private lemma summable_pnat_tsum_int {k : ℕ} (hk : 2 ≤ k) (τ : ℍ) :
    Summable (fun m : ℕ+ ↦ ∑' n : ℤ, 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ k) :=
  ((summable_singleGSeries_pnat k (by omega)
    (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)).prod.mul_left
    ((-2 * Real.pi * Complex.I) ^ k)).congr fun m ↦ (tsum_row_eq_qExpansion hk m τ).symm

private lemma tsum_pnat_tsum_int_eq_singleGSeries {k : ℕ} (hk : 2 ≤ k) (τ : ℍ) :
    (∑' m : ℕ+, ∑' n : ℤ, 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ k) =
      (-2 * Real.pi * Complex.I) ^ k *
        singleGSeries k (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
  rw [singleGSeries_eq_tsum_pnat k (by omega) (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ),
    ← tsum_mul_left]
  exact tsum_congr fun m ↦ tsum_row_eq_qExpansion hk m τ

private lemma summable_row_sub_succ (m : ℕ+) (τ : ℍ) :
    Summable (fun n : ℤ ↦
      1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ) + 1) - 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ))) := by
  refine (EisensteinSeries.summable_linear_right_add_one_mul_linear_right
    (τ : ℂ) (m : ℤ) (m : ℤ)).neg.congr fun n ↦ ?_
  have h1 : (m : ℂ) * (τ : ℂ) + (n : ℂ) ≠ 0 := pnat_mul_tau_add_int_ne_zero m τ n
  have h2 : (m : ℂ) * (τ : ℂ) + (n : ℂ) + 1 ≠ 0 := by
    simpa [Int.cast_add, Int.cast_one, add_assoc] using pnat_mul_tau_add_int_ne_zero m τ (n + 1)
  change -((((m : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ) + 1) * (((m : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)))⁻¹ = _
  rw [Int.cast_natCast]; field_simp; ring

private lemma tendsto_Ico_neg_int :
    Tendsto (fun N : ℕ ↦ Finset.Ico (-(N : ℤ)) (N : ℤ)) atTop atTop :=
  Filter.tendsto_atTop.mpr fun F ↦ Filter.eventually_atTop.mpr ⟨F.sup Int.natAbs + 1,
    fun N hN x hx ↦ by
      have hle : x.natAbs ≤ F.sup Int.natAbs := Finset.le_sup hx
      rw [Finset.mem_Ico]; omega⟩

private lemma sum_Ico_neg_sub_succ (f : ℤ → ℂ) :
    ∀ N : ℕ, ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (f (n + 1) - f n) = f N - f (-N)
  | 0 => by simp
  | N + 1 => by
    have hIco : Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-(N : ℤ) - 1) (insert (N : ℤ) (Finset.Ico (-(N : ℤ)) (N : ℤ))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), sum_Ico_neg_sub_succ f N,
      show (-(N : ℤ) - 1) + 1 = -(N : ℤ) by ring,
      show -((N + 1 : ℕ) : ℤ) = -(N : ℤ) - 1 by omega,
      show ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 by omega]
    ring

private lemma tsum_row_sub_succ (m : ℕ+) (τ : ℍ) :
    (∑' n : ℤ,
      (1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ) + 1) - 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)))) = 0 := by
  have ht1 := (summable_row_sub_succ m τ).hasSum.comp tendsto_Ico_neg_int
  have hcongr : ∀ N : ℕ,
      ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        (1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ) + 1) - 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ))) =
      1 / ((m : ℂ) * (τ : ℂ) + (N : ℂ)) - 1 / ((m : ℂ) * (τ : ℂ) - (N : ℂ)) := fun N ↦ by
    have hsum := sum_Ico_neg_sub_succ (fun n : ℤ ↦ 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ))) N
    simp only [Int.cast_add, Int.cast_one, add_assoc] at hsum ⊢
    rw [hsum]; simp [sub_eq_add_neg]
  exact tendsto_nhds_unique (ht1.congr hcongr) <| by
    simpa using (EisensteinSeries.tendsto_zero_inv_linear (τ : ℂ) (m : ℤ)).sub
      (EisensteinSeries.tendsto_zero_inv_linear_sub (τ : ℂ) (m : ℤ))

private lemma summable_and_tsum_row_sub_add (m c : ℕ+) (τ : ℍ) :
    Summable (fun n : ℤ ↦
      1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ) + (c : ℂ)) - 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ))) ∧
    (∑' n : ℤ,
      (1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ) + (c : ℂ)) -
        1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)))) = 0 := by
  let h : ℤ → ℂ := fun n ↦
    1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ) + 1) - 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ))
  have hdecomp :
      (fun n : ℤ ↦
        1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ) + (c : ℂ)) - 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ))) =
      fun n : ℤ ↦ ∑ j ∈ Finset.range (c : ℕ), h (n + (j : ℤ)) := by
    ext n
    have htele :=
      Finset.sum_range_sub (fun j : ℕ ↦ 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ) + (j : ℂ))) (c : ℕ)
    simp only [Nat.cast_zero, add_zero] at htele
    rw [← htele]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [h, Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one]; ring_nf
  have hshift : ∀ j : ℕ, Summable (fun n : ℤ ↦ h (n + (j : ℤ))) := fun j ↦
    (Equiv.addRight (j : ℤ)).summable_iff.mpr (summable_row_sub_succ m τ)
  have hshift_tsum : ∀ j : ℕ, ∑' n : ℤ, h (n + (j : ℤ)) = 0 := fun j ↦
    ((Equiv.addRight (j : ℤ)).tsum_eq h).trans (tsum_row_sub_succ m τ)
  rw [hdecomp]
  refine ⟨summable_sum fun j _ ↦ hshift j, ?_⟩
  rw [Summable.tsum_finsetSum fun j _ ↦ hshift j]
  simp [hshift_tsum]

private lemma choose_pred_add_choose (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.choose m (k - 1) + Nat.choose m k = Nat.choose (m + 1) k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa [Nat.succ_eq_add_one] using (Nat.choose_succ_succ m k').symm

private noncomputable def pfLeft (X c : ℂ) (a b : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 a,
    (-1 : ℂ) ^ b * (Nat.choose (a + b - j - 1) (b - 1) : ℂ) / (c ^ (a + b - j) * (X + c) ^ j)

private noncomputable def pfRight (X c : ℂ) (a b : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 b,
    (-1 : ℂ) ^ (b - j) * (Nat.choose (a + b - j - 1) (a - 1) : ℂ) / (c ^ (a + b - j) * X ^ j)

private lemma pfLeft_one_left (X c : ℂ) {b : ℕ} (hb : 1 ≤ b) :
    pfLeft X c 1 b = (-1 : ℂ) ^ b / (c ^ b * (X + c)) := by
  simp [pfLeft, show 1 + b - 1 = b by omega]

private lemma pfRight_one_right (X c : ℂ) {a : ℕ} (ha : 1 ≤ a) :
    pfRight X c a 1 = 1 / (c ^ a * X) := by
  simp [pfRight, show a + 1 - 1 = a by omega]

private lemma pfRight_one_left_step (X c : ℂ) {b' : ℕ} (hb' : 1 ≤ b') (hc : c ≠ 0) :
    (1 / c) * (1 / X ^ (b' + 1) - pfRight X c 1 b') = pfRight X c 1 (b' + 1) := by
  unfold pfRight
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ b' + 1)]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
    show b' + 1 - (b' + 1) = 0 by omega, pow_zero,
    show 1 + (b' + 1) - (b' + 1) = 1 by omega, pow_one]
  have hcongr :
      (1 / c) * ∑ j ∈ Finset.Icc 1 b', (-1 : ℂ) ^ (b' - j) / (c ^ (1 + b' - j) * X ^ j) =
        -∑ j ∈ Finset.Icc 1 b', (-1 : ℂ) ^ (b' + 1 - j) / (c ^ (1 + (b' + 1) - j) * X ^ j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show b' + 1 - j = (b' - j) + 1 by have := (Finset.mem_Icc.mp hj).2; omega,
      show 1 + (b' + 1) - j = (1 + b' - j) + 1 by have := (Finset.mem_Icc.mp hj).2; omega,
      pow_succ (-1 : ℂ), pow_succ c]
    field_simp
  rw [mul_sub, hcongr]; field_simp; ring

private lemma pfLeft_one_right_step (X c : ℂ) {a' : ℕ} (ha' : 1 ≤ a') (hc : c ≠ 0) :
    (1 / c) * (pfLeft X c a' 1 - 1 / (X + c) ^ (a' + 1)) = pfLeft X c (a' + 1) 1 := by
  unfold pfLeft
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ a' + 1)]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
    show a' + 1 + 1 - (a' + 1) = 1 by omega]
  have hcongr :
      (1 / c) * ∑ j ∈ Finset.Icc 1 a', (-1 : ℂ) / (c ^ (a' + 1 - j) * (X + c) ^ j) =
        ∑ j ∈ Finset.Icc 1 a', (-1 : ℂ) / (c ^ (a' + 1 + 1 - j) * (X + c) ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show a' + 1 + 1 - j = (a' + 1 - j) + 1 by have := (Finset.mem_Icc.mp hj).2; omega,
      pow_succ c]
    field_simp
  rw [mul_sub, hcongr]; field_simp; ring

private lemma pfLeft_step (X c : ℂ) {a' b' : ℕ} (ha' : 1 ≤ a') (hb' : 1 ≤ b') (hc : c ≠ 0) :
    (1 / c) * (pfLeft X c a' (b' + 1) - pfLeft X c (a' + 1) b') =
      pfLeft X c (a' + 1) (b' + 1) := by
  unfold pfLeft
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ a' + 1),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ a' + 1)]
  simp only [Nat.add_sub_cancel, show a' + 1 + b' - (a' + 1) = b' by omega,
    show a' + 1 + (b' + 1) - (a' + 1) = b' + 1 by omega, Nat.choose_self, Nat.cast_one, mul_one]
  have hcomb :
      (1 / c) * (∑ j ∈ Finset.Icc 1 a', (-1 : ℂ) ^ (b' + 1) *
          (Nat.choose (a' + (b' + 1) - j - 1) b' : ℂ) /
            (c ^ (a' + (b' + 1) - j) * (X + c) ^ j)) -
        (1 / c) * (∑ j ∈ Finset.Icc 1 a', (-1 : ℂ) ^ b' *
          (Nat.choose (a' + 1 + b' - j - 1) (b' - 1) : ℂ) /
            (c ^ (a' + 1 + b' - j) * (X + c) ^ j)) =
        ∑ j ∈ Finset.Icc 1 a', (-1 : ℂ) ^ (b' + 1) *
          (Nat.choose (a' + 1 + (b' + 1) - j - 1) b' : ℂ) /
            (c ^ (a' + 1 + (b' + 1) - j) * (X + c) ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ a' := (Finset.mem_Icc.mp hj).2
    have hpas : (Nat.choose (a' + b' - j) (b' - 1) : ℂ) + (Nat.choose (a' + b' - j) b' : ℂ) =
        (Nat.choose ((a' + b' - j) + 1) b' : ℂ) := by
      exact_mod_cast choose_pred_add_choose (a' + b' - j) hb'
    rw [show a' + (b' + 1) - j - 1 = a' + b' - j by omega,
      show a' + 1 + b' - j - 1 = a' + b' - j by omega,
      show a' + 1 + (b' + 1) - j - 1 = (a' + b' - j) + 1 by omega,
      show a' + 1 + (b' + 1) - j = (a' + (b' + 1) - j) + 1 by omega,
      show a' + 1 + b' - j = a' + (b' + 1) - j by omega, pow_succ c, pow_succ (-1 : ℂ) b',
      ← hpas]
    field_simp; ring
  rw [← hcomb, pow_succ c b', pow_succ (-1 : ℂ) b']; field_simp; ring

private lemma pfRight_step (X c : ℂ) {a' b' : ℕ} (ha' : 1 ≤ a') (hb' : 1 ≤ b') (hc : c ≠ 0) :
    (1 / c) * (pfRight X c a' (b' + 1) - pfRight X c (a' + 1) b') =
      pfRight X c (a' + 1) (b' + 1) := by
  unfold pfRight
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ b' + 1),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ b' + 1)]
  simp only [Nat.add_sub_cancel, show b' + 1 - (b' + 1) = 0 by omega, pow_zero,
    show a' + (b' + 1) - (b' + 1) = a' by omega,
    show a' + 1 + (b' + 1) - (b' + 1) = a' + 1 by omega, Nat.choose_self, Nat.cast_one, mul_one]
  have hcomb :
      (1 / c) * (∑ j ∈ Finset.Icc 1 b', (-1 : ℂ) ^ (b' + 1 - j) *
          (Nat.choose (a' + (b' + 1) - j - 1) (a' - 1) : ℂ) /
            (c ^ (a' + (b' + 1) - j) * X ^ j)) -
        (1 / c) * (∑ j ∈ Finset.Icc 1 b', (-1 : ℂ) ^ (b' - j) *
          (Nat.choose (a' + 1 + b' - j - 1) a' : ℂ) / (c ^ (a' + 1 + b' - j) * X ^ j)) =
        ∑ j ∈ Finset.Icc 1 b', (-1 : ℂ) ^ (b' + 1 - j) *
          (Nat.choose (a' + 1 + (b' + 1) - j - 1) a' : ℂ) /
            (c ^ (a' + 1 + (b' + 1) - j) * X ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ b' := (Finset.mem_Icc.mp hj).2
    have hpas : (Nat.choose (a' + b' - j) (a' - 1) : ℂ) + (Nat.choose (a' + b' - j) a' : ℂ) =
        (Nat.choose ((a' + b' - j) + 1) a' : ℂ) := by
      exact_mod_cast choose_pred_add_choose (a' + b' - j) ha'
    rw [show a' + (b' + 1) - j - 1 = a' + b' - j by omega,
      show a' + 1 + b' - j - 1 = a' + b' - j by omega,
      show a' + 1 + (b' + 1) - j - 1 = (a' + b' - j) + 1 by omega,
      show a' + 1 + (b' + 1) - j = (a' + (b' + 1) - j) + 1 by omega,
      show a' + 1 + b' - j = a' + (b' + 1) - j by omega,
      show b' + 1 - j = (b' - j) + 1 by omega, pow_succ c, pow_succ (-1 : ℂ) (b' - j), ← hpas]
    field_simp; ring
  rw [← hcomb, pow_succ c a']; field_simp; ring

private lemma one_div_add_pow_mul_pow_aux :
    ∀ (n a b : ℕ), a + b = n → 1 ≤ a → 1 ≤ b →
      ∀ {X c : ℂ}, X ≠ 0 → c ≠ 0 → X + c ≠ 0 →
        1 / ((X + c) ^ a * X ^ b) = pfLeft X c a b + pfRight X c a b := by
  intro n
  induction n with
  | zero => intro a b hab ha _; omega
  | succ n ih =>
    intro a b hab ha hb X c hX hc hXc
    by_cases ha1 : a = 1 <;> by_cases hb1 : b = 1
    · subst ha1 hb1; rw [pfLeft_one_left X c le_rfl, pfRight_one_right X c le_rfl]
      field_simp; ring
    · subst ha1
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hrec : 1 / ((X + c) ^ 1 * X ^ (b' + 1)) =
          (1 / c) * (1 / X ^ (b' + 1) - 1 / ((X + c) ^ 1 * X ^ b')) := by field_simp; ring
      rw [hrec, ih 1 b' (by omega) le_rfl (by omega) hX hc hXc,
        pfLeft_one_left X c (by omega), pfLeft_one_left X c (by omega : 1 ≤ b' + 1),
        ← pfRight_one_left_step X c (by omega) hc, pow_succ (-1 : ℂ) b', pow_succ c b']
      field_simp; ring
    · subst hb1
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have hrec : 1 / ((X + c) ^ (a' + 1) * X ^ 1) =
          (1 / c) * (1 / ((X + c) ^ a' * X ^ 1) - 1 / (X + c) ^ (a' + 1)) := by field_simp; ring
      rw [hrec, ih a' 1 (by omega) (by omega) le_rfl hX hc hXc,
        pfRight_one_right X c (by omega), pfRight_one_right X c (by omega : 1 ≤ a' + 1),
        ← pfLeft_one_right_step X c (by omega) hc, pow_succ c a']
      field_simp; ring
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hrec : 1 / ((X + c) ^ (a' + 1) * X ^ (b' + 1)) =
          (1 / c) * (1 / ((X + c) ^ a' * X ^ (b' + 1)) -
            1 / ((X + c) ^ (a' + 1) * X ^ b')) := by field_simp; ring
      rw [hrec, ih a' (b' + 1) (by omega) (by omega) (by omega) hX hc hXc,
        ih (a' + 1) b' (by omega) (by omega) (by omega) hX hc hXc,
        ← pfLeft_step X c (by omega) (by omega) hc, ← pfRight_step X c (by omega) (by omega) hc]
      ring

private lemma one_div_add_pow_mul_pow (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {X c : ℂ} (hX : X ≠ 0) (hc : c ≠ 0) (hXc : X + c ≠ 0) :
    1 / ((X + c) ^ a * X ^ b) =
      ∑ j ∈ Finset.Icc 1 a, (-1 : ℂ) ^ b * (Nat.choose (a + b - j - 1) (b - 1) : ℂ) /
          (c ^ (a + b - j) * (X + c) ^ j) +
      ∑ j ∈ Finset.Icc 1 b, (-1 : ℂ) ^ (b - j) * (Nat.choose (a + b - j - 1) (a - 1) : ℂ) /
          (c ^ (a + b - j) * X ^ j) :=
  one_div_add_pow_mul_pow_aux (a + b) a b rfl ha hb hX hc hXc

/-! ### Section 3: Depth-One Fourier Expansion -/

private def singleDomainEquiv (τ : ℍ) :
    {p : Fin 1 → ℤ × ℤ //
      (∀ ⦃i j : Fin 1⦄, i < j → latticeGt (eisLattice τ (p i)) (eisLattice τ (p j))) ∧
        ∀ i : Fin 1, isPosCone (eisLattice τ (p i))} ≃
      {p : ℤ × ℤ // isPosCone (eisLattice τ p)} where
  toFun p := ⟨p.val 0, p.property.2 0⟩
  invFun q := ⟨fun _ ↦ q.val, fun i j hij ↦ absurd
      (Subsingleton.elim i j) hij.ne, fun _ ↦ q.property⟩
  left_inv p := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
  right_inv _ := rfl

private lemma summable_singleEisenstein_tsum {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    Summable (fun p : {p : ℤ × ℤ // isPosCone (eisLattice τ p)} ↦
      1 / (eisLattice τ p.val) ^ k) := by
  have hbase := summable_multipleEisensteinSeries (k := [k])
    (fun _ ↦ hk) (fun _ hc ↦ by simp at hc) τ
  refine ((singleDomainEquiv τ).symm.summable_iff.mpr hbase).congr fun p ↦ ?_
  dsimp only [Function.comp_apply, List.length_singleton]; rw [Fin.prod_univ_one]; rfl

private def posConeSingleEquiv (τ : ℍ) :
    {p : ℤ × ℤ // isPosCone (eisLattice τ p)} ≃ ℕ ⊕ (ℕ+ × ℤ) where
  toFun p :=
    let hp := (isPosCone_eisLattice_iff τ p.val).mp p.property
    if h0 : p.val.1 = 0 then Sum.inl (p.val.2 - 1).toNat
    else Sum.inr (⟨p.val.1.toNat, by
      rcases Prod.Lex.toLex_lt_toLex.mp hp with hpos | ⟨hzero, _⟩
      · omega
      · exact absurd hzero.symm h0⟩, p.val.2)
  invFun
    | .inl n => ⟨(0, (n + 1 : ℤ)), (isPosCone_eisLattice_iff τ _).mpr
        (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, by omega⟩))⟩
    | .inr mn => ⟨((mn.1 : ℤ), mn.2), (isPosCone_eisLattice_iff τ _).mpr
        (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Int.natCast_pos.mpr mn.1.pos)))⟩
  left_inv p := by
    have hlex := Prod.Lex.toLex_lt_toLex.mp ((isPosCone_eisLattice_iff τ p.val).mp p.property)
    apply Subtype.ext
    by_cases h0 : p.val.1 = 0
    · simp only [h0, ↓reduceDIte]
      rcases hlex with hpos | ⟨_, hn⟩
      · omega
      · ext <;> omega
    · simp only [h0, ↓reduceDIte]
      rcases hlex with hpos | ⟨hzero, _⟩
      · ext
        · simp only [PNat.mk_coe]; omega
        · rfl
      · exact absurd hzero.symm h0
  right_inv
    | .inl _ => by simp only [↓reduceDIte]; congr 1; simp
    | .inr ⟨m, _⟩ => by
      have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr m.pos.ne'
      simp only [hm, ↓reduceDIte]; congr 1

private lemma posConeSingleEquiv_symm_inl_val (τ : ℍ) (n : ℕ) :
    ((posConeSingleEquiv τ).symm (.inl n)).val = (0, (n + 1 : ℤ)) := rfl

private lemma posConeSingleEquiv_symm_inr_val (τ : ℍ) (mn : ℕ+ × ℤ) :
    ((posConeSingleEquiv τ).symm (.inr mn)).val = ((mn.1 : ℤ), mn.2) := rfl

/-- Fourier expansion ($q$-expansion) of the depth-$1$ multiple Eisenstein series:
$$G_k(\tau) = \zeta(k) + (-2\pi i)^k g_k(q), \qquad q = \exp(2\pi i \tau),$$
for all integers $k \ge 3$ and $\tau \in \mathbb{H}$. -/
theorem singleEisenstein_eq_fourier {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    singleEisenstein k τ =
      (MultipleZeta.multipleZeta [k] : ℂ) +
        (-2 * Real.pi * Complex.I) ^ k *
          singleGSeries k (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
  rw [singleEisenstein_eq_tsum k τ, ← (posConeSingleEquiv τ).symm.tsum_eq]
  have hsum : Summable (fun x : ℕ ⊕ (ℕ+ × ℤ) ↦
      1 / (eisLattice τ ((posConeSingleEquiv τ).symm x).val) ^ k) :=
    (posConeSingleEquiv τ).symm.summable_iff.mpr (summable_singleEisenstein_tsum hk τ)
  have hsum_inl := hsum.comp_injective Sum.inl_injective
  have hsum_inr := hsum.comp_injective Sum.inr_injective
  have hsum_inr' : Summable (fun mn : ℕ+ × ℤ ↦ 1 / ((mn.1 : ℂ) * (τ : ℂ) + (mn.2 : ℂ)) ^ k) :=
    hsum_inr.congr fun mn ↦ by
      dsimp only [Function.comp_apply]
      rw [posConeSingleEquiv_symm_inr_val, eisLattice_apply, Int.cast_natCast]
  rw [hsum_inl.tsum_sum hsum_inr]
  congr 1
  · rw [multipleZeta_singleton_coe_eq_tsum_nat k]
    exact tsum_congr fun n ↦ by rw [posConeSingleEquiv_symm_inl_val, eisLattice_apply]; simp
  · have hinr :
        (∑' mn : ℕ+ × ℤ, 1 / (eisLattice τ ((posConeSingleEquiv τ).symm (.inr mn)).val) ^ k) =
          ∑' mn : ℕ+ × ℤ, 1 / ((mn.1 : ℂ) * (τ : ℂ) + (mn.2 : ℂ)) ^ k :=
      tsum_congr fun mn ↦ by
        rw [posConeSingleEquiv_symm_inr_val, eisLattice_apply, Int.cast_natCast]
    rw [hinr, hsum_inr'.tsum_prod' hsum_inr'.prod_factor]
    exact tsum_pnat_tsum_int_eq_singleGSeries (by omega) τ

/-! ### Section 4: Depth-Two Domain Partition and Fourier Expansion -/

private abbrev DoubleDomain (τ : ℍ) : Type :=
  {pq : (ℤ × ℤ) × (ℤ × ℤ) //
    latticeGt (eisLattice τ pq.1) (eisLattice τ pq.2) ∧ isPosCone (eisLattice τ pq.2)}

private abbrev DoubleSplit : Type :=
  ({n : Fin 2 → ℕ // StrictAnti n} ⊕ ((ℕ+ × ℤ) × ℕ)) ⊕
    (({m : ℕ+ × ℕ+ // m.2 < m.1} × (ℤ × ℤ)) ⊕ (ℕ+ × (ℕ+ × ℤ)))

private def doubleListDomainEquiv (τ : ℍ) :
    {p : Fin 2 → ℤ × ℤ //
      (∀ ⦃i j : Fin 2⦄, i < j → latticeGt (eisLattice τ (p i)) (eisLattice τ (p j))) ∧
        ∀ i : Fin 2, isPosCone (eisLattice τ (p i))} ≃
      DoubleDomain τ where
  toFun p := ⟨(p.val 0, p.val 1), p.property.1 (by decide : (0 : Fin 2) < 1), p.property.2 1⟩
  invFun pq :=
    ⟨![pq.val.1, pq.val.2],
      by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd hij (lt_irrefl _)
          | exact pq.property.1
          | exact absurd hij (by decide),
      by
        intro i
        fin_cases i
        · change isPosCone (eisLattice τ pq.val.1)
          simpa only [sub_add_cancel] using
            isPosCone_add ((latticeGt_iff _ _).mp pq.property.1) pq.property.2
        · exact pq.property.2⟩
  left_inv p := Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  right_inv _ := rfl

private lemma doubleListDomainEquiv_symm_apply (τ : ℍ) (pq : DoubleDomain τ) :
    ((doubleListDomainEquiv τ).symm pq).val = ![pq.val.1, pq.val.2] := rfl

private lemma summable_norm_doubleEisenstein_tsum {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (τ : ℍ) :
    Summable (fun pq : DoubleDomain τ ↦
      ‖1 / ((eisLattice τ pq.val.1) ^ a * (eisLattice τ pq.val.2) ^ b)‖) := by
  have hhead : ∀ hne : ([a, b] : List ℕ) ≠ [], 3 ≤ ([a, b] : List ℕ).head hne := fun _ ↦ ha
  have htail : ∀ c ∈ ([a, b] : List ℕ).tail, 2 ≤ c := by
    intro c hc; simp only [List.tail_cons, List.mem_singleton] at hc; simpa [hc] using hb
  have hbase := summable_norm_multipleEisensteinSeries (k := [a, b]) hhead htail τ
  refine ((doubleListDomainEquiv τ).symm.summable_iff.mpr hbase).congr fun pq ↦ ?_
  dsimp only [Function.comp_apply, List.length_cons, List.length_nil, Nat.zero_add]
  rw [Fin.prod_univ_two, doubleListDomainEquiv_symm_apply]; simp [mul_comm]

private def doubleSplitVal : DoubleSplit → (ℤ × ℤ) × (ℤ × ℤ)
  | .inl (.inl n) => ((0, (n.val 0 + 1 : ℤ)), (0, (n.val 1 + 1 : ℤ)))
  | .inl (.inr x) => (((x.1.1 : ℤ), x.1.2), (0, (x.2 + 1 : ℤ)))
  | .inr (.inl x) => (((x.1.val.1 : ℤ), x.2.1), ((x.1.val.2 : ℤ), x.2.2))
  | .inr (.inr x) => (((x.1 : ℤ), x.2.2 + (x.2.1 : ℤ)), ((x.1 : ℤ), x.2.2))

private def doubleDomainSplitEquiv (τ : ℍ) : DoubleDomain τ ≃ DoubleSplit where
  toFun pq :=
    let hgt := Prod.Lex.toLex_lt_toLex.mp ((latticeGt_eisLattice_iff τ _ _).mp pq.property.1)
    let hpos := Prod.Lex.toLex_lt_toLex.mp ((isPosCone_eisLattice_iff τ _).mp pq.property.2)
    if hm1 : pq.val.1.1 = 0 then
      Sum.inl (Sum.inl ⟨![(pq.val.1.2 - 1).toNat, (pq.val.2.2 - 1).toNat], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact absurd hij (lt_irrefl _) | (dsimp; omega) | exact absurd hij (by decide)⟩)
    else if hm2 : pq.val.2.1 = 0 then
      Sum.inl (Sum.inr ((⟨pq.val.1.1.toNat, by omega⟩, pq.val.1.2), (pq.val.2.2 - 1).toNat))
    else if hlt : pq.val.2.1 < pq.val.1.1 then
      Sum.inr (Sum.inl (⟨(⟨pq.val.1.1.toNat, by omega⟩, ⟨pq.val.2.1.toNat, by omega⟩),
        by change pq.val.2.1.toNat < pq.val.1.1.toNat; omega⟩, (pq.val.1.2, pq.val.2.2)))
    else
      Sum.inr (Sum.inr (⟨pq.val.1.1.toNat, by omega⟩,
        (⟨(pq.val.1.2 - pq.val.2.2).toNat, by omega⟩, pq.val.2.2)))
  invFun
    | .inl (.inl n) => ⟨((0, (n.val 0 + 1 : ℤ)), (0, (n.val 1 + 1 : ℤ))),
        (latticeGt_eisLattice_iff τ _ _).mpr (Prod.Lex.toLex_lt_toLex.mpr
          (Or.inr ⟨rfl, by have := n.property (by decide : (0 : Fin 2) < 1); dsimp only; omega⟩)),
        (isPosCone_eisLattice_iff τ _).mpr (Prod.Lex.toLex_lt_toLex.mpr
          (Or.inr ⟨rfl, by dsimp only; omega⟩))⟩
    | .inl (.inr x) => ⟨(((x.1.1 : ℤ), x.1.2), (0, (x.2 + 1 : ℤ))),
        (latticeGt_eisLattice_iff τ _ _).mpr (Prod.Lex.toLex_lt_toLex.mpr
          (Or.inl (Int.natCast_pos.mpr x.1.1.pos))),
        (isPosCone_eisLattice_iff τ _).mpr (Prod.Lex.toLex_lt_toLex.mpr
          (Or.inr ⟨rfl, by dsimp only; omega⟩))⟩
    | .inr (.inl x) => ⟨(((x.1.val.1 : ℤ), x.2.1), ((x.1.val.2 : ℤ), x.2.2)),
        (latticeGt_eisLattice_iff τ _ _).mpr (Prod.Lex.toLex_lt_toLex.mpr
          (Or.inl (Int.ofNat_lt.mpr x.1.property))),
        (isPosCone_eisLattice_iff τ _).mpr (Prod.Lex.toLex_lt_toLex.mpr
          (Or.inl (Int.natCast_pos.mpr x.1.val.2.pos)))⟩
    | .inr (.inr x) => ⟨(((x.1 : ℤ), x.2.2 + (x.2.1 : ℤ)), ((x.1 : ℤ), x.2.2)),
        (latticeGt_eisLattice_iff τ _ _).mpr (Prod.Lex.toLex_lt_toLex.mpr
          (Or.inr ⟨rfl, by have := x.2.1.pos; dsimp only; omega⟩)),
        (isPosCone_eisLattice_iff τ _).mpr (Prod.Lex.toLex_lt_toLex.mpr
          (Or.inl (Int.natCast_pos.mpr x.1.pos)))⟩
  left_inv pq := by
    have hgt := Prod.Lex.toLex_lt_toLex.mp ((latticeGt_eisLattice_iff τ _ _).mp pq.property.1)
    have hpos := Prod.Lex.toLex_lt_toLex.mp ((isPosCone_eisLattice_iff τ _).mp pq.property.2)
    apply Subtype.ext
    by_cases hm1 : pq.val.1.1 = 0
    · simp only [hm1, ↓reduceDIte]
      ext <;> dsimp only <;> (try simp only [Matrix.cons_val_zero, Matrix.cons_val_one]) <;> omega
    · simp only [hm1, ↓reduceDIte]
      by_cases hm2 : pq.val.2.1 = 0
      · simp only [hm2, ↓reduceDIte]
        ext <;> dsimp only <;> (try simp only [PNat.mk_coe]) <;> omega
      · simp only [hm2, ↓reduceDIte]
        by_cases hlt : pq.val.2.1 < pq.val.1.1
        · simp only [hlt, ↓reduceDIte]; ext <;> dsimp only <;> simp only [PNat.mk_coe] <;> omega
        · simp only [hlt, ↓reduceDIte]; ext <;> dsimp only <;> simp only [PNat.mk_coe] <;> omega
  right_inv
    | .inl (.inl n) => by
      simp only [↓reduceDIte]
      exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (funext fun i ↦ by fin_cases i <;> simp))
    | .inl (.inr ⟨⟨m₁, _⟩, _⟩) => by
      have hm1 : (m₁ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr m₁.pos.ne'
      simp only [hm1, ↓reduceDIte, Int.toNat_natCast, add_sub_cancel_right]
      exact congrArg (Sum.inl ∘ Sum.inr) (Prod.ext (Prod.ext (PNat.eq rfl) rfl) rfl)
    | .inr (.inl ⟨m, _⟩) => by
      have hm1 : (m.val.1 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr m.val.1.pos.ne'
      have hm2 : (m.val.2 : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr m.val.2.pos.ne'
      have hlt : (m.val.2 : ℤ) < (m.val.1 : ℤ) := Int.ofNat_lt.mpr m.property
      simp only [hm1, hm2, hlt, ↓reduceDIte]
      exact congrArg (Sum.inr ∘ Sum.inl)
        (Prod.ext (Subtype.ext (Prod.ext (PNat.eq (by simp)) (PNat.eq (by simp)))) rfl)
    | .inr (.inr ⟨m, _, _⟩) => by
      have hm1 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr m.pos.ne'
      simp only [hm1, lt_self_iff_false, ↓reduceDIte]
      exact congrArg (Sum.inr ∘ Sum.inr)
        (Prod.ext (PNat.eq (by simp)) (Prod.ext (PNat.eq (by simp)) rfl))

private lemma doubleDomainSplitEquiv_symm_val (τ : ℍ) (x : DoubleSplit) :
    ((doubleDomainSplitEquiv τ).symm x).val = doubleSplitVal x := by
  rcases x with (n | x) | (x | x) <;> rfl

private lemma tsum_double_piece1 (a b : ℕ) (τ : ℍ) :
    (∑' n : {n : Fin 2 → ℕ // StrictAnti n},
      1 / ((eisLattice τ (doubleSplitVal (.inl (.inl n))).1) ^ a *
        (eisLattice τ (doubleSplitVal (.inl (.inl n))).2) ^ b)) =
      (MultipleZeta.multipleZeta [a, b] : ℂ) := by
  rw [MultipleZeta.multipleZeta_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add, doubleSplitVal]
  rw [Fin.prod_univ_two]
  simp only [eisLattice_apply, Int.cast_zero, zero_mul, zero_add, Fin.getElem_fin, Fin.val_zero,
    List.getElem_cons_zero, Fin.val_one, List.getElem_cons_succ]
  push_cast; rw [one_div_mul_one_div]

private lemma tsum_double_piece2 {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (τ : ℍ)
    (hsum2_norm : Summable (fun x : (ℕ+ × ℤ) × ℕ ↦
      ‖1 / ((eisLattice τ (doubleSplitVal (.inl (.inr x))).1) ^ a *
        (eisLattice τ (doubleSplitVal (.inl (.inr x))).2) ^ b)‖)) :
    (∑' x : (ℕ+ × ℤ) × ℕ,
      1 / ((eisLattice τ (doubleSplitVal (.inl (.inr x))).1) ^ a *
        (eisLattice τ (doubleSplitVal (.inl (.inr x))).2) ^ b)) =
      (-2 * Real.pi * Complex.I) ^ a * (MultipleZeta.multipleZeta [b] : ℂ) *
        singleGSeries a (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
  have h1_norm : Summable (fun mn : ℕ+ × ℤ ↦ ‖1 / ((mn.1 : ℂ) * (τ : ℂ) + (mn.2 : ℂ)) ^ a‖) := by
    refine (hsum2_norm.comp_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).1 :
      Function.Injective (fun mn : ℕ+ × ℤ ↦ (mn, (0 : ℕ))))).congr fun mn ↦ ?_
    dsimp only [Function.comp_apply, doubleSplitVal]; simp [eisLattice_apply]
  have h1 := h1_norm.of_norm
  have hmul := tsum_mul_tsum_of_summable_norm h1_norm (summable_norm_nat_succ_one_div_pow hb)
  have hcongr :
      (∑' x : (ℕ+ × ℤ) × ℕ,
        1 / ((eisLattice τ (doubleSplitVal (.inl (.inr x))).1) ^ a *
          (eisLattice τ (doubleSplitVal (.inl (.inr x))).2) ^ b)) =
      ∑' x : (ℕ+ × ℤ) × ℕ,
        (1 / ((x.1.1 : ℂ) * (τ : ℂ) + (x.1.2 : ℂ)) ^ a) * (1 / ((x.2 + 1 : ℂ) ^ b)) :=
    tsum_congr fun x ↦ by
      dsimp only [doubleSplitVal]
      simp only [eisLattice_apply, Int.cast_zero, zero_mul, zero_add, Int.cast_natCast,
        Int.cast_add, Int.cast_one]
      ring
  rw [hcongr, ← hmul, h1.tsum_prod' h1.prod_factor,
    tsum_pnat_tsum_int_eq_singleGSeries (by omega) τ, ← multipleZeta_singleton_coe_eq_tsum_nat b]
  ring

private lemma tsum_double_piece3 {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (τ : ℍ)
    (hsum3 : Summable (fun x : {m : ℕ+ × ℕ+ // m.2 < m.1} × (ℤ × ℤ) ↦
      1 / ((eisLattice τ (doubleSplitVal (.inr (.inl x))).1) ^ a *
        (eisLattice τ (doubleSplitVal (.inr (.inl x))).2) ^ b))) :
    (∑' x : {m : ℕ+ × ℕ+ // m.2 < m.1} × (ℤ × ℤ),
      1 / ((eisLattice τ (doubleSplitVal (.inr (.inl x))).1) ^ a *
        (eisLattice τ (doubleSplitVal (.inr (.inl x))).2) ^ b)) =
      (-2 * Real.pi * Complex.I) ^ (a + b) *
        doubleGSeries a b (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
  rw [hsum3.tsum_prod' hsum3.prod_factor,
    doubleGSeries_eq_tsum_pnat a b (by omega) (by omega)
      (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ),
    ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hinner :
      (∑' n : ℤ × ℤ,
        1 / ((eisLattice τ (doubleSplitVal (.inr (.inl (m, n)))).1) ^ a *
          (eisLattice τ (doubleSplitVal (.inr (.inl (m, n)))).2) ^ b)) =
      (∑' n₁ : ℤ, 1 / ((m.val.1 : ℂ) * (τ : ℂ) + (n₁ : ℂ)) ^ a) *
        (∑' n₂ : ℤ, 1 / ((m.val.2 : ℂ) * (τ : ℂ) + (n₂ : ℂ)) ^ b) := by
    rw [tsum_mul_tsum_of_summable_norm
      (summable_row_norm (by omega : 2 ≤ a) m.val.1 τ) (summable_row_norm hb m.val.2 τ)]
    refine tsum_congr fun n ↦ ?_
    dsimp only [doubleSplitVal]; simp only [eisLattice_apply, Int.cast_natCast]; ring
  rw [hinner, tsum_row_eq_qExpansion (by omega) m.val.1 τ, tsum_row_eq_qExpansion hb m.val.2 τ,
    pow_add]
  ring

private lemma tsum_double_piece4_inner {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (m c : ℕ+) (τ : ℍ) :
    (∑' n : ℤ,
      1 / (((m : ℂ) * (τ : ℂ) + (n : ℂ) + (c : ℂ)) ^ a *
        ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ b)) =
      (∑ j ∈ Finset.Icc 2 a,
        ((-1 : ℂ) ^ b * (Nat.choose (a + b - j - 1) (b - 1) : ℂ) / (c : ℂ) ^ (a + b - j)) *
          (∑' n : ℤ, 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ j)) +
      (∑ j ∈ Finset.Icc 2 b,
        ((-1 : ℂ) ^ (b - j) * (Nat.choose (a + b - j - 1) (a - 1) : ℂ) /
            (c : ℂ) ^ (a + b - j)) *
          (∑' n : ℤ, 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ j)) := by
  let cL (j : ℕ) : ℂ :=
    (-1 : ℂ) ^ b * (Nat.choose (a + b - j - 1) (b - 1) : ℂ) / (c : ℂ) ^ (a + b - j)
  let cR (j : ℕ) : ℂ :=
    (-1 : ℂ) ^ (b - j) * (Nat.choose (a + b - j - 1) (a - 1) : ℂ) / (c : ℂ) ^ (a + b - j)
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr c.pos.ne'
  have hIcc : ∀ n : ℕ, 1 ≤ n → Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := fun n hn ↦ by
    ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hneg_pow : (-1 : ℂ) ^ (b - 1) = -(-1 : ℂ) ^ b := by
    nth_rw 2 [show b = (b - 1) + 1 by omega]; rw [pow_succ (-1 : ℂ)]; ring
  have hdecomp :
      (fun n : ℤ ↦
        1 / (((m : ℂ) * (τ : ℂ) + (n : ℂ) + (c : ℂ)) ^ a *
          ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ b)) =
      fun n : ℤ ↦
        cL 1 * (1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ) + (c : ℂ)) -
            1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ))) +
          ((∑ j ∈ Finset.Icc 2 a, cL j * (1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ) + (c : ℂ)) ^ j)) +
            ∑ j ∈ Finset.Icc 2 b, cR j * (1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ j)) := by
    ext n
    have hX0 := pnat_mul_tau_add_int_ne_zero m τ n
    have hXc0 : (m : ℂ) * (τ : ℂ) + (n : ℂ) + (c : ℂ) ≠ 0 := by
      simpa [Int.cast_add, Int.cast_natCast, add_assoc] using
        pnat_mul_tau_add_int_ne_zero m τ (n + (c : ℤ))
    rw [one_div_add_pow_mul_pow a b (by omega) (by omega) hX0 hc0 hXc0,
      hIcc a (by omega), hIcc b (by omega),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_congr rfl (fun j _ ↦ show (-1 : ℂ) ^ b * (Nat.choose (a + b - j - 1)
          (b - 1) : ℂ) / ((c : ℂ) ^ (a + b - j) * ((m : ℂ) * τ + n + c) ^ j) =
        cL j * (1 / ((m : ℂ) * τ + n + c) ^ j) by dsimp only [cL]; field_simp),
      Finset.sum_congr rfl (fun j _ ↦ show (-1 : ℂ) ^ (b - j) * (Nat.choose (a + b - j - 1)
          (a - 1) : ℂ) / ((c : ℂ) ^ (a + b - j) * ((m : ℂ) * τ + n) ^ j) =
        cR j * (1 / ((m : ℂ) * τ + n) ^ j) by dsimp only [cR]; field_simp)]
    have hch : Nat.choose (a + b - 2) (a - 1) = Nat.choose (a + b - 2) (b - 1) := by
      rw [← show a + b - 2 - (b - 1) = a - 1 by omega]
      exact Nat.choose_symm (by omega : b - 1 ≤ a + b - 2)
    dsimp only [cL]; rw [show a + b - 1 - 1 = a + b - 2 by omega, hch, hneg_pow, pow_one]
    field_simp; ring
  obtain ⟨htele_sum, htele_tsum⟩ := summable_and_tsum_row_sub_add m c τ
  have hshift_row : ∀ {j : ℕ}, 2 ≤ j →
      Summable (fun n : ℤ ↦ 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ) + (c : ℂ)) ^ j) := fun hj ↦
    ((Equiv.addRight (c : ℤ)).summable_iff.mpr (summable_row hj m τ)).congr fun n ↦ by
      simp [Int.cast_add, Int.cast_natCast, add_assoc]
  have hL_sum : ∀ j ∈ Finset.Icc 2 a, Summable (fun n : ℤ ↦
      cL j * (1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ) + (c : ℂ)) ^ j)) := fun j hj ↦
    (hshift_row (Finset.mem_Icc.mp hj).1).mul_left _
  have hR_sum : ∀ j ∈ Finset.Icc 2 b, Summable (fun n : ℤ ↦
      cR j * (1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ j)) := fun j hj ↦
    (summable_row (Finset.mem_Icc.mp hj).1 m τ).mul_left _
  rw [hdecomp, (htele_sum.mul_left _).tsum_add ((summable_sum hL_sum).add (summable_sum hR_sum)),
    (summable_sum hL_sum).tsum_add (summable_sum hR_sum), tsum_mul_left, htele_tsum, mul_zero,
    zero_add, Summable.tsum_finsetSum hL_sum, Summable.tsum_finsetSum hR_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_left]
    refine congrArg _ ?_
    rw [← (Equiv.addRight (c : ℤ)).tsum_eq (fun n : ℤ ↦ 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ j)]
    exact tsum_congr fun n ↦ by simp [Int.cast_add, Int.cast_natCast, add_assoc]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [tsum_mul_left]

private lemma tsum_double_piece4 {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (τ : ℍ)
    (hsum4 : Summable (fun x : ℕ+ × (ℕ+ × ℤ) ↦
      1 / ((eisLattice τ (doubleSplitVal (.inr (.inr x))).1) ^ a *
        (eisLattice τ (doubleSplitVal (.inr (.inr x))).2) ^ b))) :
    (∑' x : ℕ+ × (ℕ+ × ℤ),
      1 / ((eisLattice τ (doubleSplitVal (.inr (.inr x))).1) ^ a *
        (eisLattice τ (doubleSplitVal (.inr (.inr x))).2) ^ b)) =
      ∑ j ∈ Finset.Icc 2 a,
        ((-1 : ℂ) ^ b * (Nat.choose (a + b - j - 1) (b - 1) : ℂ) *
          (MultipleZeta.multipleZeta [a + b - j] : ℂ) * (-2 * Real.pi * Complex.I) ^ j) *
          singleGSeries j (Complex.exp (2 * Real.pi * Complex.I * τ)) +
      ∑ j ∈ Finset.Icc 2 b,
        ((-1 : ℂ) ^ (b - j) * (Nat.choose (a + b - j - 1) (a - 1) : ℂ) *
          (MultipleZeta.multipleZeta [a + b - j] : ℂ) * (-2 * Real.pi * Complex.I) ^ j) *
          singleGSeries j (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
  let S : ℕ+ → ℕ → ℂ := fun m j ↦ ∑' n : ℤ, 1 / ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ j
  let kL (j : ℕ) : ℂ := (-1 : ℂ) ^ b * (Nat.choose (a + b - j - 1) (b - 1) : ℂ)
  let kR (j : ℕ) : ℂ := (-1 : ℂ) ^ (b - j) * (Nat.choose (a + b - j - 1) (a - 1) : ℂ)
  have hinner : ∀ m c : ℕ+,
      (∑' n : ℤ,
        1 / ((eisLattice τ (doubleSplitVal (.inr (.inr (m, (c, n))))).1) ^ a *
          (eisLattice τ (doubleSplitVal (.inr (.inr (m, (c, n))))).2) ^ b)) =
        (∑ j ∈ Finset.Icc 2 a, (kL j * S m j) * (1 / (c : ℂ) ^ (a + b - j))) +
        (∑ j ∈ Finset.Icc 2 b, (kR j * S m j) * (1 / (c : ℂ) ^ (a + b - j))) := by
    intro m c
    rw [show (fun n : ℤ ↦
        1 / ((eisLattice τ (doubleSplitVal (.inr (.inr (m, (c, n))))).1) ^ a *
          (eisLattice τ (doubleSplitVal (.inr (.inr (m, (c, n))))).2) ^ b)) =
        fun n : ℤ ↦
          1 / (((m : ℂ) * (τ : ℂ) + (n : ℂ) + (c : ℂ)) ^ a * ((m : ℂ) * (τ : ℂ) + (n : ℂ)) ^ b)
        from funext fun n ↦ by
          dsimp only [doubleSplitVal]
          simp [eisLattice_apply, Int.cast_add, Int.cast_natCast, add_assoc],
      tsum_double_piece4_inner ha hb m c τ]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> dsimp only [kL, kR, S] <;> ring
  have hc_sum_a : ∀ m : ℕ+, ∀ j ∈ Finset.Icc 2 a,
      Summable (fun c : ℕ+ ↦ (kL j * S m j) * (1 / (c : ℂ) ^ (a + b - j))) := fun m j hj ↦
    ((summable_norm_pnat_one_div_pow
      (by have := (Finset.mem_Icc.mp hj).2; omega)).of_norm).mul_left _
  have hc_sum_b : ∀ m : ℕ+, ∀ j ∈ Finset.Icc 2 b,
      Summable (fun c : ℕ+ ↦ (kR j * S m j) * (1 / (c : ℂ) ^ (a + b - j))) := fun m j hj ↦
    ((summable_norm_pnat_one_div_pow
      (by have := (Finset.mem_Icc.mp hj).2; omega)).of_norm).mul_left _
  have hc_eval : ∀ m : ℕ+,
      (∑' c : ℕ+, ∑' n : ℤ,
        1 / ((eisLattice τ (doubleSplitVal (.inr (.inr (m, (c, n))))).1) ^ a *
          (eisLattice τ (doubleSplitVal (.inr (.inr (m, (c, n))))).2) ^ b)) =
        (∑ j ∈ Finset.Icc 2 a, (kL j * (MultipleZeta.multipleZeta [a + b - j] : ℂ)) * S m j) +
        (∑ j ∈ Finset.Icc 2 b,
          (kR j * (MultipleZeta.multipleZeta [a + b - j] : ℂ)) * S m j) := by
    intro m; simp_rw [hinner m]
    rw [(summable_sum (hc_sum_a m)).tsum_add (summable_sum (hc_sum_b m)),
      Summable.tsum_finsetSum (hc_sum_a m), Summable.tsum_finsetSum (hc_sum_b m)]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;>
      rw [tsum_mul_left, ← multipleZeta_singleton_coe_eq_tsum_pnat] <;> ring
  rw [hsum4.tsum_prod' hsum4.prod_factor]
  have hmc :
      (∑' m : ℕ+, ∑' cn : ℕ+ × ℤ,
        1 / ((eisLattice τ (doubleSplitVal (.inr (.inr (m, cn)))).1) ^ a *
          (eisLattice τ (doubleSplitVal (.inr (.inr (m, cn)))).2) ^ b)) =
      ∑' m : ℕ+,
        ((∑ j ∈ Finset.Icc 2 a, (kL j * (MultipleZeta.multipleZeta [a + b - j] : ℂ)) * S m j) +
          ∑ j ∈ Finset.Icc 2 b, (kR j * (MultipleZeta.multipleZeta [a + b - j] : ℂ)) * S m j) :=
    tsum_congr fun m ↦ by
      have hm := hsum4.prod_factor m
      rw [hm.tsum_prod' hm.prod_factor, hc_eval m]
  have hm_sum_a : ∀ j ∈ Finset.Icc 2 a, Summable (fun m : ℕ+ ↦
      (kL j * (MultipleZeta.multipleZeta [a + b - j] : ℂ)) * S m j) := fun j hj ↦
    (summable_pnat_tsum_int (Finset.mem_Icc.mp hj).1 τ).mul_left _
  have hm_sum_b : ∀ j ∈ Finset.Icc 2 b, Summable (fun m : ℕ+ ↦
      (kR j * (MultipleZeta.multipleZeta [a + b - j] : ℂ)) * S m j) := fun j hj ↦
    (summable_pnat_tsum_int (Finset.mem_Icc.mp hj).1 τ).mul_left _
  rw [hmc, (summable_sum hm_sum_a).tsum_add (summable_sum hm_sum_b),
    Summable.tsum_finsetSum hm_sum_a, Summable.tsum_finsetSum hm_sum_b]
  congr 1 <;> refine Finset.sum_congr rfl fun j hj ↦ ?_ <;>
    rw [tsum_mul_left, tsum_pnat_tsum_int_eq_singleGSeries (Finset.mem_Icc.mp hj).1 τ] <;>
    dsimp only [kL, kR] <;> ring

/-- Fourier expansion ($q$-expansion) of the depth-$2$ multiple Eisenstein series
(Gangl--Kaneko--Zagier): for all integers $a \ge 3$, $b \ge 2$, and $\tau \in \mathbb{H}$ with
$q = \exp(2\pi i \tau)$,
$$G_{a, b}(\tau) = \zeta(a, b) + (-2\pi i)^a \zeta(b)\,g_a(q) + (-2\pi i)^{a+b} g_{a, b}(q)$$
$$+ \sum_{j=2}^a (-1)^b \binom{a+b-j-1}{b-1} \zeta(a+b-j) (-2\pi i)^j g_j(q)$$
$$+ \sum_{j=2}^b (-1)^{b-j} \binom{a+b-j-1}{a-1} \zeta(a+b-j) (-2\pi i)^j g_j(q).$$ -/
theorem doubleEisenstein_eq_fourier {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (τ : ℍ) :
    doubleEisenstein a b τ =
      (MultipleZeta.multipleZeta [a, b] : ℂ) +
        (-2 * Real.pi * Complex.I) ^ a * (MultipleZeta.multipleZeta [b] : ℂ) *
          singleGSeries a (Complex.exp (2 * Real.pi * Complex.I * τ)) +
        (-2 * Real.pi * Complex.I) ^ (a + b) *
          doubleGSeries a b (Complex.exp (2 * Real.pi * Complex.I * τ)) +
        (∑ j ∈ Finset.Icc 2 a,
          ((-1 : ℂ) ^ b * (Nat.choose (a + b - j - 1) (b - 1) : ℂ) *
            (MultipleZeta.multipleZeta [a + b - j] : ℂ) * (-2 * Real.pi * Complex.I) ^ j) *
            singleGSeries j (Complex.exp (2 * Real.pi * Complex.I * τ))) +
        (∑ j ∈ Finset.Icc 2 b,
          ((-1 : ℂ) ^ (b - j) * (Nat.choose (a + b - j - 1) (a - 1) : ℂ) *
            (MultipleZeta.multipleZeta [a + b - j] : ℂ) * (-2 * Real.pi * Complex.I) ^ j) *
            singleGSeries j (Complex.exp (2 * Real.pi * Complex.I * τ))) := by
  let f : DoubleSplit → ℂ := fun x ↦
    1 / ((eisLattice τ (doubleSplitVal x).1) ^ a * (eisLattice τ (doubleSplitVal x).2) ^ b)
  rw [doubleEisenstein_eq_tsum a b τ, ← (doubleDomainSplitEquiv τ).symm.tsum_eq]
  have hsum_norm : Summable (fun x : DoubleSplit ↦ ‖f x‖) := by
    refine ((doubleDomainSplitEquiv τ).symm.summable_iff.mpr
      (summable_norm_doubleEisenstein_tsum ha hb τ)).congr fun x ↦ ?_
    change ‖1 / ((eisLattice τ ((doubleDomainSplitEquiv τ).symm x).val.1) ^ a *
      (eisLattice τ ((doubleDomainSplitEquiv τ).symm x).val.2) ^ b)‖ = ‖f x‖
    rw [doubleDomainSplitEquiv_symm_val]
  have hsum := hsum_norm.of_norm
  have hsum_inl := hsum.comp_injective Sum.inl_injective
  have hsum_inr := hsum.comp_injective Sum.inr_injective
  have hsum1 := hsum_inl.comp_injective Sum.inl_injective
  have hsum2 := hsum_inl.comp_injective Sum.inr_injective
  have hsum3 := hsum_inr.comp_injective Sum.inl_injective
  have hsum4 := hsum_inr.comp_injective Sum.inr_injective
  have hsplit : (∑' x : DoubleSplit, f x) =
      (∑' n, f (.inl (.inl n))) + (∑' x, f (.inl (.inr x))) +
        ((∑' x, f (.inr (.inl x))) + (∑' x, f (.inr (.inr x)))) := by
    rw [hsum_inl.tsum_sum hsum_inr]
    congr 1
    · exact hsum1.tsum_sum hsum2
    · exact hsum3.tsum_sum hsum4
  rw [show (∑' x : DoubleSplit,
        1 / ((eisLattice τ ((doubleDomainSplitEquiv τ).symm x).val.1) ^ a *
          (eisLattice τ ((doubleDomainSplitEquiv τ).symm x).val.2) ^ b)) = ∑' x : DoubleSplit, f x
      from tsum_congr fun x ↦ by rw [doubleDomainSplitEquiv_symm_val],
    hsplit, tsum_double_piece1 a b τ,
    tsum_double_piece2 ha hb τ
      ((hsum_norm.comp_injective Sum.inl_injective).comp_injective Sum.inr_injective),
    tsum_double_piece3 ha hb τ hsum3, tsum_double_piece4 ha hb τ hsum4]
  ring

end PaperLib.MultipleEisenstein
