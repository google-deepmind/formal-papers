module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import PaperLib.Analysis.Asymptotics.Tauberian.Ingham
import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.NumberTheory.ModularForms.HalfWeightEta
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Asymptotic Behavior of the Integer Partition Function

This module establishes basic monotonicity, strict growth, non-vanishing, and the asymptotic
Hardy--Ramanujan formula
$$p(n) \sim \frac{1}{4\sqrt{3}\,n}\,\mathrm{e}^{\pi\sqrt{2n/3}} \qquad (n \to \infty)$$
for the ordinary integer partition function `n ↦ Fintype.card n.Partition`, together with its
logarithmic corollary $\log p(n) = \pi\sqrt{2n/3} - \log n + O(1)$.

The proof combines Euler's analytic infinite-product identity for the partition generating series
(`Combinatorics.tsum_complex_card_partition_eq_tprod`), the half-weight modular transformation of
$\eta(\tau)^{-1}$ under $S \in \mathrm{SL}_2(\mathbb{Z})$ (`Derivative.inv_eta_SL_smul`), and
Ingham's Tauberian theorem (`Asymptotics.isEquivalent_of_stolz_powerSeries_exp_inv`), all under
standard Lean axioms.

## Main declarations

- `Nat.Partition.card_zero`, `Nat.Partition.card_one`, `Nat.Partition.card_two`: small exact
  values $p(0) = p(1) = 1$ and $p(2) = 2$.
- `Nat.Partition.card_pos`: positivity $0 < p(n)$ for all $n \in \mathbb{N}$.
- `Nat.Partition.card_mono`, `Nat.Partition.card_lt_card_succ`: weak monotonicity for all $n$
  and strict monotonicity $p(n) < p(n + 1)$ for $n \ge 1$.
- `Nat.Partition.card_isEquivalent_hardyRamanujan`: the Hardy--Ramanujan asymptotic equivalence
  $p(n) \sim \frac{1}{4\sqrt{3}\,n}\exp(\pi\sqrt{2n/3})$ as $n \to \infty$.
- `Nat.Partition.log_card_sub_pi_sqrt_isBigO`: the logarithmic estimate
  $\log p(n) - (\pi\sqrt{2n/3} - \log n) = O(1)$ as $n \to \infty$.

## References

* Krystian Gajdzica, Maciej Zakarczemny, *The asymptotic behavior of the rectangle partition
  function $p(m,n)$*, arXiv:2608.22955 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Asymptotics Complex Real ModularForm Derivative
open UpperHalfPlane hiding I
open scoped Asymptotics Real Topology ModularForm

namespace Nat.Partition

/-! ### Elementary Values and Monotonicity -/

/-- The unique partition of $0$ is the empty partition, so $p(0) = 1$. -/
theorem card_zero : Fintype.card (Partition 0) = 1 :=
  Fintype.card_unique

/-- The unique partition of $1$ is $(1)$, so $p(1) = 1$. -/
theorem card_one : Fintype.card (Partition 1) = 1 :=
  Fintype.card_unique

/-- There are two partitions of $2$, namely $(2)$ and $(1, 1)$, so $p(2) = 2$. -/
theorem card_two : Fintype.card (Partition 2) = 2 := by
  rw [← Combinatorics.weightedPartitionCount_const_one]
  exact Combinatorics.weightedPartitionCount_const_one_two

/-- Every nonnegative integer admits at least one partition, so $0 < p(n)$ for all $n$. -/
theorem card_pos (n : ℕ) : 0 < Fintype.card n.Partition :=
  Fintype.card_pos_iff.mpr ⟨indiscrete n⟩

private def consOne (n : ℕ) (p : n.Partition) : (n + 1).Partition where
  parts := 1 ::ₘ p.parts
  parts_pos hi := by
    rcases Multiset.mem_cons.mp hi with rfl | hp
    · exact Nat.one_pos
    · exact p.parts_pos hp
  parts_sum := by
    rw [Multiset.sum_cons, p.parts_sum, add_comm]

private lemma consOne_injective (n : ℕ) : Function.Injective (consOne n) := by
  intro p q h
  exact Partition.ext ((Multiset.cons_inj_right 1).mp (congrArg Partition.parts h))

/-- Adding a part of size $1$ yields an injection from `n.Partition` into `(n + 1).Partition`,
so the partition function `n ↦ Fintype.card n.Partition` is weakly increasing. -/
theorem card_mono : Monotone fun n : ℕ ↦ Fintype.card n.Partition := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  exact Fintype.card_le_of_injective (consOne n) (consOne_injective n)

/-- For $n \ge 1$, the indiscrete partition $(n + 1)$ lacks any part equal to $1$, showing that
`n ↦ Fintype.card n.Partition` is strictly increasing on $n \ge 1$. -/
theorem card_lt_card_succ {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card n.Partition < Fintype.card (n + 1).Partition := by
  have hne : indiscrete (n + 1) ∉ Set.range (consOne n) := by
    rintro ⟨p, hp⟩
    have h1 : (1 : ℕ) ∈ (indiscrete (n + 1)).parts := by
      rw [← hp]; simp [consOne]
    rw [indiscrete_parts (Nat.succ_ne_zero n), Multiset.mem_singleton] at h1
    omega
  exact Fintype.card_lt_of_injective_of_notMem (consOne n) (consOne_injective n)
    (b := indiscrete (n + 1)) (by simpa only [Set.mem_range] using hne)

/-! ### Modular Transformation of the Partition Generating Series -/

private lemma etaInvMultiplier_S_mul_I :
    etaInvMultiplier ModularGroup.S * etaHalfWeightFactor ModularGroup.S UpperHalfPlane.I = 1 := by
  have hS := inv_eta_SL_smul ModularGroup.S UpperHalfPlane.I
  have hSI : ((ModularGroup.S • UpperHalfPlane.I : ℍ) : ℂ) = (UpperHalfPlane.I : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    simp
  have hne : (η (UpperHalfPlane.I : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (ModularForm.eta_ne_zero UpperHalfPlane.I.coe_im_pos)
  rw [hSI] at hS
  exact mul_right_cancel₀ hne (by simpa only [one_mul] using hS.symm)

private lemma stolz_tau_im_pos {z : ℂ} (hz : 0 < z.re) :
    0 < ((Complex.I / (2 * (Real.pi : ℂ))) * z).im := by
  have hc_eq : (Complex.I / (2 * (Real.pi : ℂ))) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hc_eq, Complex.mul_im]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.mul_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero, zero_add]
  exact mul_pos (inv_pos.mpr (by positivity)) hz

private lemma denom_eq_linear (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) :
    UpperHalfPlane.denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma etaInvMultiplier_S_mul_factor {z : ℂ} (hz : 0 < z.re) :
    let τ : ℍ := ⟨(Complex.I / (2 * (Real.pi : ℂ))) * z, stolz_tau_im_pos hz⟩
    etaInvMultiplier ModularGroup.S * etaHalfWeightFactor ModularGroup.S τ =
      (Real.sqrt (2 * Real.pi) : ℂ) * z ^ (-(1 / 2 : ℂ)) := by
  intro τ
  have hmult : etaInvMultiplier ModularGroup.S =
      (etaHalfWeightFactor ModularGroup.S UpperHalfPlane.I)⁻¹ :=
    eq_inv_of_mul_eq_one_left etaInvMultiplier_S_mul_I
  have hS10 : ModularGroup.S 1 0 ≠ 0 := by simp [ModularGroup.S]
  have hdenI : UpperHalfPlane.denom ModularGroup.S (UpperHalfPlane.I : ℍ) = Complex.I := by
    rw [denom_eq_linear]; simp [ModularGroup.S]
  have hdenτ : UpperHalfPlane.denom ModularGroup.S τ = (τ : ℂ) := by
    rw [denom_eq_linear]; simp [ModularGroup.S]
  have hfI : etaHalfWeightFactor ModularGroup.S UpperHalfPlane.I =
      Complex.I ^ (-(1 / 2 : ℂ)) := by
    rw [etaHalfWeightFactor_apply, ite_eq_right hS10, hdenI]
  have hfτ : etaHalfWeightFactor ModularGroup.S τ = (τ : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [etaHalfWeightFactor_apply, ite_eq_right hS10, hdenτ]
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hr_pos : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
  have hc_eq : (Complex.I / (2 * (Real.pi : ℂ))) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hc0 : (Complex.I / (2 * (Real.pi : ℂ))) ≠ 0 := by
    rw [hc_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') Complex.I_ne_zero
  have hτ0 : (τ : ℂ) ≠ 0 := mul_ne_zero hc0 hz0
  have harg_c : Complex.arg (Complex.I / (2 * (Real.pi : ℂ))) = Real.pi / 2 := by
    rw [hc_eq, (Complex.arg_mul_eq_add_arg_iff
      (Complex.ofReal_ne_zero.mpr hr_pos.ne') Complex.I_ne_zero).mpr ?_,
      Complex.arg_ofReal_of_nonneg hr_pos.le, zero_add, Complex.arg_I]
    rw [Complex.arg_ofReal_of_nonneg hr_pos.le, zero_add, Complex.arg_I]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg_z_abs : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have harg_sum : Complex.arg (Complex.I / (2 * (Real.pi : ℂ))) + Complex.arg z ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [harg_c]
    have hlt := abs_lt.mp harg_z_abs
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlog_τ : Complex.log (τ : ℂ) =
      (Real.log (2 * Real.pi)⁻¹ : ℂ) + Complex.log Complex.I + Complex.log z := by
    change Complex.log ((Complex.I / (2 * (Real.pi : ℂ))) * z) = _
    rw [(Complex.log_mul_eq_add_log_iff hc0 hz0).mpr harg_sum, hc_eq,
      Complex.log_ofReal_mul hr_pos Complex.I_ne_zero]
  have hcpow_τ : (τ : ℂ) ^ (-(1 / 2 : ℂ)) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ (-(1 / 2 : ℂ)) * z ^ (-(1 / 2 : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hτ0, hlog_τ, add_mul, add_mul, Complex.exp_add, Complex.exp_add,
      ← Complex.cpow_def_of_ne_zero Complex.I_ne_zero, ← Complex.cpow_def_of_ne_zero hz0]
    have hreal : Complex.exp ((Real.log (2 * Real.pi)⁻¹ : ℂ) * -(1 / 2 : ℂ)) =
        (Real.sqrt (2 * Real.pi) : ℂ) := by
      have harg0 : ((Real.log (2 * Real.pi)⁻¹ : ℂ) * -(1 / 2 : ℂ)) =
          ((-(1 / 2 : ℝ) * Real.log (2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; ring
      rw [harg0, ← Complex.ofReal_exp]
      congr 1
      rw [Real.log_inv, neg_mul_neg, mul_comm (1 / 2 : ℝ),
        ← Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.pi), Real.sqrt_eq_rpow]
    rw [hreal]
  rw [hmult, hfI, hfτ, hcpow_τ]
  have hI0 : Complex.I ^ (-(1 / 2 : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero]
    exact Complex.exp_ne_zero _
  field_simp [hI0]

private lemma partition_genfun_modular_identity {z : ℂ} (hz : 0 < z.re) :
    (∑' n : ℕ, ((Fintype.card n.Partition : ℝ) : ℂ) * (Complex.exp (-z)) ^ n) =
      (((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) *
        Complex.exp (((Real.pi ^ 2 / 6 : ℝ) : ℂ) / z)) *
      (Complex.exp (-z / 24) *
        (∏' k : ℕ, (1 - (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z)) ^ (k + 1)))⁻¹) := by
  have hnorm_q : ‖Complex.exp (-z)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hz
  have htsum := Combinatorics.tsum_complex_card_partition_eq_tprod hnorm_q
  simp only [Complex.ofReal_natCast] at htsum ⊢
  let τ : ℍ := ⟨(Complex.I / (2 * (Real.pi : ℂ))) * z, stolz_tau_im_pos hz⟩
  have h2pi_tau : 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) = -z := by
    dsimp only [τ]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I / (2 * (Real.pi : ℂ)) * z)
        = (Complex.I * Complex.I) * z := by field_simp [hpi]
      _ = -z := by rw [Complex.I_mul_I, neg_one_mul]
  have hq24 : Function.Periodic.qParam 24 (τ : ℂ) = Complex.exp (-z / 24) := by
    simp only [Function.Periodic.qParam]
    congr 1
    calc 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) / (24 : ℝ) = -z / (24 : ℝ) := by rw [h2pi_tau]
      _ = -z / 24 := by norm_num
  have hq1 : Function.Periodic.qParam 1 (τ : ℂ) = Complex.exp (-z) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [h2pi_tau]
  have heta_tau : η (τ : ℂ) =
      Complex.exp (-z / 24) * ∏' k : ℕ, (1 - (Complex.exp (-z)) ^ (k + 1)) := by
    rw [ModularForm.eta, hq24]
    congr 1
    refine tprod_congr fun k ↦ ?_
    rw [ModularForm.eta_q, hq1]
  have htprod_q : (∏' k : ℕ, (1 - (Complex.exp (-z)) ^ (k + 1))⁻¹) =
      Complex.exp (-z / 24) * (η (τ : ℂ))⁻¹ := by
    have hmul : Multipliable fun k : ℕ ↦ 1 - (Complex.exp (-z)) ^ (k + 1) :=
      ModularForm.multipliable_one_sub_pow hnorm_q
    have hne : (∏' k : ℕ, (1 - (Complex.exp (-z)) ^ (k + 1))) ≠ 0 := by
      have h0 := ModularForm.eta_tprod_ne_zero τ.coe_im_pos
      simp only [ModularForm.eta_q, hq1] at h0
      exact h0
    rw [hmul.tprod_inv₀ hne, heta_tau, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hS_tau : ((ModularGroup.S • τ : ℍ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I / z := by
    rw [UpperHalfPlane.modular_S_smul]
    change (-(τ : ℂ))⁻¹ = _
    dsimp only [τ]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc (-((Complex.I / (2 * (Real.pi : ℂ))) * z))⁻¹
        = (-(2 * (Real.pi : ℂ)) / (Complex.I * z)) := by field_simp [hpi, hz0]
      _ = 2 * (Real.pi : ℂ) * Complex.I / z := by
          field_simp [hz0]
          rw [Complex.I_sq]
  have h2pi_Stau : 2 * (Real.pi : ℂ) * Complex.I * ((ModularGroup.S • τ : ℍ) : ℂ) =
      -4 * (Real.pi : ℂ) ^ 2 / z := by
    rw [hS_tau]
    calc 2 * (Real.pi : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I / z)
        = 4 * (Real.pi : ℂ) ^ 2 * (Complex.I * Complex.I) / z := by ring
      _ = -4 * (Real.pi : ℂ) ^ 2 / z := by rw [Complex.I_mul_I]; ring
  have heta_Stau : (η ((ModularGroup.S • τ : ℍ) : ℂ))⁻¹ =
      Complex.exp (((Real.pi ^ 2 / 6 : ℝ) : ℂ) / z) *
        (∏' k : ℕ, (1 - (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z)) ^ (k + 1)))⁻¹ := by
    have hq24S : Function.Periodic.qParam 24 ((ModularGroup.S • τ : ℍ) : ℂ) =
        Complex.exp (-(((Real.pi ^ 2 / 6 : ℝ) : ℂ) / z)) := by
      simp only [Function.Periodic.qParam]
      congr 1
      rw [h2pi_Stau]
      push_cast; ring
    have hq1S : Function.Periodic.qParam 1 ((ModularGroup.S • τ : ℍ) : ℂ) =
        Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z) := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, h2pi_Stau]
    rw [ModularForm.eta, mul_inv, hq24S, ← Complex.exp_neg, neg_neg]
    congr 2
    refine tprod_congr fun k ↦ ?_
    rw [ModularForm.eta_q, hq1S]
  have hinv_eta : (η (τ : ℂ))⁻¹ =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) *
        (η ((ModularGroup.S • τ : ℍ) : ℂ))⁻¹ := by
    have htr := Derivative.inv_eta_SL_smul ModularGroup.S τ
    have hfac := etaInvMultiplier_S_mul_factor hz
    dsimp only at hfac
    rw [hfac] at htr
    have hsqrt0 : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    have hpow0 : z ^ (-(1 / 2 : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _
    have hinv_pow : (z ^ (-(1 / 2 : ℂ)))⁻¹ = z ^ ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, inv_inv]
      push_cast; rfl
    calc (η (τ : ℂ))⁻¹
        = ((Real.sqrt (2 * Real.pi) : ℂ) * z ^ (-(1 / 2 : ℂ)))⁻¹ *
            ((Real.sqrt (2 * Real.pi) : ℂ) * z ^ (-(1 / 2 : ℂ)) * (η (τ : ℂ))⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hsqrt0 hpow0), one_mul]
      _ = ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) *
            (η ((ModularGroup.S • τ : ℍ) : ℂ))⁻¹ := by
          rw [← htr, mul_inv, hinv_pow]
          push_cast; ring
  rw [htsum, htprod_q, hinv_eta, heta_Stau]
  ring

private lemma tendsto_stolz_re_inv_atTop {Δ : ℝ} :
    Tendsto (fun z : ℂ ↦ (z⁻¹).re) (𝓝[Asymptotics.stolzSector Δ] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  let r : ℝ := 1 / ((1 + Δ ^ 2) * max M 1)
  have hr : 0 < r := by positivity
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz hmem
  have hz_re : 0 < z.re := hmem.1
  have hz_im : |z.im| ≤ Δ * z.re := hmem.2
  have hz_norm : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hre_le : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hz_re_lt : z.re < r := lt_of_le_of_lt hre_le hz_norm
  have hden_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr fun h ↦ by
    rw [h, Complex.zero_re] at hz_re; exact lt_irrefl 0 hz_re
  have hnsq_le : Complex.normSq z ≤ (1 + Δ ^ 2) * z.re ^ 2 := by
    rw [Complex.normSq_apply, ← sq, ← sq, ← sq_abs z.im]
    have him2 : |z.im| ^ 2 ≤ (Δ * z.re) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hz_im 2
    nlinarith [sq_nonneg z.re]
  have hinv_re : (z⁻¹).re = z.re / Complex.normSq z := by
    simp [Complex.inv_re, div_eq_mul_inv]
  have hbound : 1 / ((1 + Δ ^ 2) * z.re) ≤ (z⁻¹).re := by
    rw [hinv_re, div_le_div_iff₀ (by positivity) hden_pos]
    calc 1 * Complex.normSq z = Complex.normSq z := one_mul _
      _ ≤ (1 + Δ ^ 2) * z.re ^ 2 := hnsq_le
      _ = z.re * ((1 + Δ ^ 2) * z.re) := by ring
  have hM_le : M ≤ 1 / ((1 + Δ ^ 2) * z.re) := by
    have hle1 : (1 + Δ ^ 2) * z.re ≤ (max M 1)⁻¹ := by
      have : z.re ≤ 1 / ((1 + Δ ^ 2) * max M 1) := hz_re_lt.le
      calc (1 + Δ ^ 2) * z.re
          ≤ (1 + Δ ^ 2) * (1 / ((1 + Δ ^ 2) * max M 1)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (max M 1)⁻¹ := by field_simp [show (1 + Δ ^ 2) ≠ 0 by positivity]
    calc M ≤ max M 1 := le_max_left _ _
      _ = ((max M 1)⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ ((1 + Δ ^ 2) * z.re)⁻¹ := inv_anti₀ (by positivity) hle1
      _ = 1 / ((1 + Δ ^ 2) * z.re) := (one_div _).symm
  exact hM_le.trans hbound

private lemma tendsto_stolz_correction_one {Δ : ℝ} :
    Tendsto
      (fun z : ℂ ↦ Complex.exp (-z / 24) *
        (∏' k : ℕ, (1 - (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z)) ^ (k + 1)))⁻¹)
      (𝓝[Asymptotics.stolzSector Δ] 0) (𝓝 1) := by
  have hexp1 : Tendsto (fun z : ℂ ↦ Complex.exp (-z / 24))
      (𝓝[Asymptotics.stolzSector Δ] 0) (𝓝 1) := by
    have hc : Continuous (fun z : ℂ ↦ Complex.exp (-z / 24)) := by fun_prop
    have h0 : Complex.exp (-(0 : ℂ) / 24) = 1 := by simp
    simpa only [h0] using
      (hc.continuousAt.continuousWithinAt (x := (0 : ℂ)) (s := Asymptotics.stolzSector Δ)).tendsto
  have hq0 : Tendsto (fun z : ℂ ↦ Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z))
      (𝓝[Asymptotics.stolzSector Δ] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : Tendsto (fun z : ℂ ↦ (-4 * Real.pi ^ 2) * (z⁻¹).re)
        (𝓝[Asymptotics.stolzSector Δ] 0) atBot := by
      have hneg : -4 * Real.pi ^ 2 < 0 := by nlinarith [sq_pos_of_pos Real.pi_pos]
      exact tendsto_stolz_re_inv_atTop.const_mul_atTop_of_neg hneg
    refine (Real.tendsto_exp_atBot.comp hre).congr fun z ↦ ?_
    rw [Function.comp_apply, Complex.norm_exp]
    congr 1
    have hcoef : (-4 * (Real.pi : ℂ) ^ 2 / z).re = (-4 * Real.pi ^ 2) * (z⁻¹).re := by
      rw [div_eq_mul_inv]
      have hcoe : (-4 * (Real.pi : ℂ) ^ 2) * z⁻¹ = (-4 * Real.pi ^ 2 : ℝ) • z⁻¹ := by
        rw [Complex.real_smul]; push_cast; ring
      rw [hcoe, Complex.smul_re, smul_eq_mul]
    exact hcoef.symm
  have htprod1 : Tendsto
      (fun q : ℂ ↦ ∏' k : ℕ, (1 - q ^ (k + 1))) (𝓝 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun q : ℂ ↦ ∏' k : ℕ, (1 - q ^ (k + 1))) 0 :=
      ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (by simp))
    have hval : (∏' k : ℕ, (1 - (0 : ℂ) ^ (k + 1))) = 1 := by
      have h1 : (fun k : ℕ ↦ (1 - (0 : ℂ) ^ (k + 1))) = fun _ ↦ (1 : ℂ) := by
        ext k; simp
      rw [h1, tprod_one]
    simpa only [hval] using hcont.tendsto
  have htprod_inv : Tendsto
      (fun z : ℂ ↦ (∏' k : ℕ, (1 - (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z)) ^ (k + 1)))⁻¹)
      (𝓝[Asymptotics.stolzSector Δ] 0) (𝓝 1) := by
    simpa only [Function.comp_def, inv_one] using (htprod1.comp hq0).inv₀ one_ne_zero
  simpa only [mul_one] using hexp1.mul htprod_inv

/-! ### Hardy--Ramanujan Asymptotic Formula -/

private lemma hardy_ramanujan_algebra (n : ℕ) (hn : 1 ≤ n) :
    (1 / Real.sqrt (2 * Real.pi)) * (Real.pi ^ 2 / 6) ^ ((2 * (1 / 2 : ℝ) + 1) / 4) /
        (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * (1 / 2 : ℝ) + 3) / 4)) *
        Real.exp (2 * Real.sqrt ((Real.pi ^ 2 / 6) * n)) =
      1 / (4 * Real.sqrt 3 * (n : ℝ)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hexp1 : (2 * (1 / 2 : ℝ) + 1) / 4 = 1 / 2 := by norm_num
  have hexp2 : (2 * (1 / 2 : ℝ) + 3) / 4 = 1 := by norm_num
  rw [hexp1, hexp2, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq_pi6 : Real.sqrt (Real.pi ^ 2 / 6) = Real.pi / Real.sqrt 6 := by
    rw [Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq hpi_pos.le]
  have hsq_6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq_2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi
  have hcoef : (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi ^ 2 / 6) /
      (2 * Real.sqrt Real.pi * (n : ℝ)) = 1 / (4 * Real.sqrt 3 * (n : ℝ)) := by
    rw [hsq_pi6, hsq_2pi, hsq_6]
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hp : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi_pos
    field_simp [h2, h3, hp, hpi_pos.ne', hn_pos.ne']
    rw [sq, sq, Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt hpi_pos.le]
    ring
  have hrad : 2 * Real.sqrt ((Real.pi ^ 2 / 6) * n) =
      Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 6), hsq_pi6]
    have hinner : 2 * Real.sqrt n / Real.sqrt 6 = Real.sqrt (2 * (n : ℝ) / 3) := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      calc 2 * (n : ℝ) / 3 = 4 * (n : ℝ) / 6 := by ring
        _ = 4 * (Real.sqrt n * Real.sqrt n) / (Real.sqrt 6 * Real.sqrt 6) := by
            rw [Real.mul_self_sqrt hn_pos.le, Real.mul_self_sqrt (by norm_num)]
        _ = (2 * Real.sqrt n / Real.sqrt 6) * (2 * Real.sqrt n / Real.sqrt 6) := by ring
    calc 2 * (Real.pi / Real.sqrt 6 * Real.sqrt n)
        = Real.pi * (2 * Real.sqrt n / Real.sqrt 6) := by ring
      _ = Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by rw [hinner]
  rw [hcoef, hrad]

/-- **Hardy--Ramanujan asymptotic formula** for the integer partition function:
$$p(n) \sim \frac{1}{4\sqrt{3}\,n}\,\mathrm{e}^{\pi\sqrt{2n/3}} \qquad (n \to \infty).$$ -/
theorem card_isEquivalent_hardyRamanujan :
    (fun n : ℕ ↦ (Fintype.card n.Partition : ℝ)) ~[atTop]
      fun n : ℕ ↦
        1 / (4 * Real.sqrt 3 * (n : ℝ)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  have hR_nonneg : ∀ n : ℕ, 0 ≤ (Fintype.card n.Partition : ℝ) := fun n ↦ Nat.cast_nonneg _
  have hR_mono : Monotone fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) :=
    fun _ _ h ↦ Nat.cast_le.mpr (card_mono h)
  have hR_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * r ^ n := by
    intro r hr
    have hsum := Combinatorics.summable_real_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩)
    exact hsum.congr fun n ↦ by rw [Combinatorics.weightedPartitionCount_const_one]
  let ρ : ℝ := 1 / Real.sqrt (2 * Real.pi)
  let τ : ℝ := 1 / 2
  let ξ : ℝ := Real.pi ^ 2 / 6
  have hρ : 0 < ρ := by positivity
  have hξ : 0 < ξ := by positivity [Real.pi_pos]
  have hT : ∀ Δ > 0,
      (fun z : ℂ ↦ ∑' n : ℕ, ((Fintype.card n.Partition : ℝ) : ℂ) * (Complex.exp (-z)) ^ n)
        ~[𝓝[Asymptotics.stolzSector Δ] 0]
      (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
    intro Δ _
    let G : ℂ → ℂ := fun z ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)
    let C : ℂ → ℂ := fun z ↦
      Complex.exp (-z / 24) *
        (∏' k : ℕ, (1 - (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / z)) ^ (k + 1)))⁻¹
    have h_eq : (fun z : ℂ ↦
        ∑' n : ℕ, ((Fintype.card n.Partition : ℝ) : ℂ) * (Complex.exp (-z)) ^ n)
        =ᶠ[𝓝[Asymptotics.stolzSector Δ] 0] fun z : ℂ ↦ G z * C z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact partition_genfun_modular_identity hz.1
    have hG_ne : ∀ᶠ z in 𝓝[Asymptotics.stolzSector Δ] 0, G z ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := fun h ↦ by
        have hre := hz.1; rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
      have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
      have hp0 : z ^ (τ : ℂ) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _
      exact mul_ne_zero (mul_ne_zero hρ0 hp0) (Complex.exp_ne_zero _)
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hquot :
        (fun z : ℂ ↦
          (∑' n : ℕ, ((Fintype.card n.Partition : ℝ) : ℂ) * (Complex.exp (-z)) ^ n) / G z)
        =ᶠ[𝓝[Asymptotics.stolzSector Δ] 0] C := by
      filter_upwards [h_eq, hG_ne] with z hz1 hz2
      rw [hz1, mul_div_cancel_left₀ _ hz2]
    exact tendsto_stolz_correction_one.congr' hquot.symm
  have hing := Asymptotics.isEquivalent_of_stolz_powerSeries_exp_inv
    hR_nonneg hR_mono hR_sum hρ hξ hT
  refine hing.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hardy_ramanujan_algebra n hn

/-- Logarithmic consequence of the Hardy--Ramanujan formula:
$\log p(n) = \pi\sqrt{2n/3} - \log n + O(1)$ as $n \to \infty$. -/
theorem log_card_sub_pi_sqrt_isBigO :
    (fun n : ℕ ↦ Real.log (Fintype.card n.Partition) -
        (Real.pi * Real.sqrt (2 * (n : ℝ) / 3) - Real.log n)) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) := by
  let M : ℕ → ℝ := fun n ↦
    1 / (4 * Real.sqrt 3 * (n : ℝ)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))
  have heq : (fun n : ℕ ↦ (Fintype.card n.Partition : ℝ)) ~[atTop] M :=
    card_isEquivalent_hardyRamanujan
  have hM_pos : ∀ᶠ n : ℕ in atTop, 0 < M n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [M]
    positivity
  have hratio : Tendsto (fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) / M n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (hM_pos.mono fun _ h ↦ h.ne')).mp heq
  have hbd_ratio : ∀ᶠ n : ℕ in atTop,
      |Real.log ((Fintype.card n.Partition : ℝ) / M n)| ≤ Real.log 2 := by
    have hmem : Set.Ioo (1 / 2 : ℝ) (3 / 2) ∈ 𝓝 (1 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hratio.eventually hmem] with n hn
    rw [abs_le]
    have hlo : Real.log (1 / 2 : ℝ) ≤ Real.log ((Fintype.card n.Partition : ℝ) / M n) :=
      Real.log_le_log (by norm_num) hn.1.le
    have hhi : Real.log ((Fintype.card n.Partition : ℝ) / M n) ≤ Real.log (3 / 2 : ℝ) :=
      Real.log_le_log (by linarith [hn.1]) hn.2.le
    have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hlog32 : Real.log (3 / 2 : ℝ) ≤ Real.log 2 :=
      Real.log_le_log (by norm_num) (by norm_num)
    exact ⟨by linarith [hlog12], by linarith [hlog32]⟩
  refine Asymptotics.IsBigO.of_bound (Real.log 2 + |Real.log (4 * Real.sqrt 3)|) ?_
  filter_upwards [eventually_ge_atTop 1, hbd_ratio] with n hn hlogr
  have hp_pos : (0 : ℝ) < Fintype.card n.Partition := Nat.cast_pos.mpr (card_pos n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h4s_pos : 0 < 4 * Real.sqrt 3 := by positivity
  have hM_n_pos : 0 < M n := by dsimp only [M]; positivity
  have hlogM : Real.log (M n) =
      (Real.pi * Real.sqrt (2 * (n : ℝ) / 3) - Real.log n) - Real.log (4 * Real.sqrt 3) := by
    dsimp only [M]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv,
      Real.log_mul h4s_pos.ne' hn_pos.ne']
    ring
  have hdiff : Real.log (Fintype.card n.Partition) -
      (Real.pi * Real.sqrt (2 * (n : ℝ) / 3) - Real.log n) =
      Real.log ((Fintype.card n.Partition : ℝ) / M n) - Real.log (4 * Real.sqrt 3) := by
    rw [Real.log_div hp_pos.ne' hM_n_pos.ne', hlogM]
    ring
  rw [Real.norm_eq_abs, norm_one, mul_one, hdiff]
  calc |Real.log ((Fintype.card n.Partition : ℝ) / M n) - Real.log (4 * Real.sqrt 3)|
      ≤ |Real.log ((Fintype.card n.Partition : ℝ) / M n)| + |Real.log (4 * Real.sqrt 3)| :=
        abs_sub _ _
    _ ≤ Real.log 2 + |Real.log (4 * Real.sqrt 3)| := by gcongr

end Nat.Partition
