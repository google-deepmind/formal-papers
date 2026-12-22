/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.Padics.BinomialPowerSeries
public import PaperLib.NumberTheory.Padics.StrictDeriv
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.PowerSeries.Bounded
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Ultrametric Bounded Power Series and $p$-adic Degenerate Exponentials

For any prime $p$ and complete ultrametric extension $K / \mathbb{Q}_p$ (including $\mathbb{Q}_p$
and $\mathbb{C}_p$), this module develops the sharp exponential radius $r_p = p^{-1/(p-1)}$,
bounded ultrametric power series with sharp unit inversion and identity theorem at $0$, and
$\exp(z) = \sum z^k / k!$, $L_\lambda(t) = \sum (-\lambda)^k t^{k+1}/(k+1)$, and
$e_\lambda^x(t) = \sum (x)_{k,\lambda} t^k / k!$. Using recursive difference quotients
`Padic.degDescFactorialQuotient`, we prove $y \mapsto e_\lambda^{x+y}(t) \in C^1(\mathbb{Z}_p, K)$
for $\max(1, \|x\|, \|\lambda\|)\,\|t\| < r_p$, with strict derivative
$L_\lambda(t)\, e_\lambda^{x+a}(t)$ (covering $\lambda = 0$).

## Main declarations
* `Padic.expRadius`, `Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one`,
  `Padic.tendsto_norm_div_factorial_mul_pow_zero`: sharp radius $r_p$ and Legendre bounds.
* `PowerSeries.IsBoundedPadic`, `PowerSeries.ultrametricEval`,
  `PowerSeries.IsBoundedPadic.invOfUnit`, `PowerSeries.eq_of_ultrametricEval_eq`,
  `PowerSeries.coeff_eq_of_tsum_eq_eventually`.
* `Padic.exp`, `Padic.degLog`, `Padic.degenerateExp`: addition laws, isometries, `NormedSpace.exp`
  and `padicLogOneAdd` bridges, and factorization $e_\lambda^x(t) = \exp(x L_\lambda(t))$.
* `Padic.degDescFactorialQuotient`, `Padic.contDiffOne_degenerateExp_add`,
  `Padic.padicDeriv_degenerateExp_add`, `Padic.contDiffOne_exp_add`,
  `Padic.degenerateExp_half_sub_neg_half_ne_zero`, `Padic.degenerateExp_half_add_neg_half_ne_zero`.

## References

* Dae San Kim, Taekyun Kim, Jong Jin Seo, *A note on q-analogue of Boole polynomials*,
  arXiv:1403.4447 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Topology Finset
open scoped Nat PowerSeries

private lemma norm_sub_le_max {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma pow_succ_le_of_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    q ^ (k + 1) ≤ q :=
  ((pow_succ' q k).trans_le (mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1) hq0)).trans_eq
    (mul_one q)

private lemma norm_tsum_le_mul_div {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {A q r : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hq0 : 0 ≤ q) (hq : q ≤ r) {u : ℕ → E} {c : ℕ → ℝ}
    (hc : ∀ k, c k ≤ 1) (hu : ∀ k, ‖u k‖ = A * c k * (q / r) ^ (k + 1)) :
    ‖∑' k : ℕ, u k‖ ≤ A * (q / r) :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg hA (div_nonneg hq0 hr.le))
    fun k ↦ (hu k).trans_le (mul_le_mul (mul_le_of_le_one_right hA (hc k))
      (pow_succ_le_of_le_one (div_nonneg hq0 hr.le) ((div_le_one hr).mpr hq) k) (by positivity) hA)

private lemma norm_eq_of_sub_lt {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {a b : E} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  rw [show a = b + (a - b) by abel, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne',
    max_eq_left h.le]

private lemma norm_eq_of_sub_le_mul_div {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {a b : E} {q r : ℝ} (hr : 0 < r) (hq : q < r) (hle : ‖a - b‖ ≤ ‖b‖ * (q / r)) : ‖a‖ = ‖b‖ := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [sub_zero, norm_zero, zero_mul] at hle; rw [norm_zero]; exact le_antisymm hle (norm_nonneg _)
  · refine norm_eq_of_sub_lt (hle.trans_lt (by
      simpa only [mul_one] using
        mul_lt_mul_of_pos_left ((div_lt_one hr).mpr hq) (norm_pos_iff.mpr hb)))

private lemma summable_succ_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * q ^ k) := by
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1)
  simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
    h1.add (summable_geometric_of_lt_one hq0 hq1)

/-! ### 1. Sharp $p$-adic exponential convergence radius and Legendre factorial bounds -/
namespace Padic
/-- The sharp $p$-adic exponential convergence radius $r_p = p^{-1 / (p - 1)} \in (0, 1)$. -/
noncomputable def expRadius (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))

theorem expRadius_def (p : ℕ) : expRadius p = (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := rfl

@[simp, grind =] theorem expRadius_two : expRadius 2 = (2 : ℝ)⁻¹ := by rw [expRadius_def]; norm_num

section ExpRadius
variable {p : ℕ} [hp : Fact p.Prime]

/-- For every prime `p`, `0 < expRadius p`. -/
theorem expRadius_pos : 0 < expRadius p := Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _

/-- For every prime `p`, `expRadius p < 1`. -/
theorem expRadius_lt_one : expRadius p < 1 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  exact Real.rpow_lt_one_of_one_lt_of_neg h1
    (by rw [neg_div]; exact neg_neg_of_pos (div_pos one_pos (sub_pos.mpr h1)))

/-- For every odd prime `p ≠ 2`, `p⁻¹ < expRadius p`. -/
theorem inv_lt_expRadius (hp2 : p ≠ 2) : (p : ℝ)⁻¹ < expRadius p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp3 : (3 : ℝ) ≤ p := by have := hp.out.two_le; exact_mod_cast (by omega : 3 ≤ p)
  rw [expRadius_def, ← Real.rpow_neg_one (p : ℝ)]
  exact Real.rpow_lt_rpow_of_exponent_lt hp1
    (by rw [neg_div, neg_lt_neg_iff, div_lt_one (by linarith)]; linarith)

omit hp in
private lemma expRadius_pow_eq (k : ℕ) :
    expRadius p ^ k = (p : ℝ) ^ (-((k : ℝ) / ((p : ℝ) - 1))) := by
  rw [expRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring

private lemma mul_add_one_le_pow_prime (v : ℕ) : (p - 1) * v + 1 ≤ p ^ v := by induction v with
  | zero => simp
  | succ v ih =>
    have h2 : p - 1 ≤ (p - 1) * p ^ v := Nat.le_mul_of_pos_right _ (Nat.one_le_pow v p hp.out.pos)
    have h3 : (1 + (p - 1)) * p ^ v = p * p ^ v := by congr 1; have := hp.out.one_le; omega
    rw [add_mul, one_mul] at h3; rw [pow_succ', ← h3, mul_add_one]; omega

variable {K : Type*} [NormedField K] [hK : NormedAlgebra ℚ_[p] K]
private lemma norm_inv_natCast_mul_expRadius_pow_le {m r : ℕ} (hm : m ≠ 0)
    (hle : (p - 1) * padicValNat p m ≤ r) : ‖(m : K)⁻¹‖ * expRadius p ^ r ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [norm_inv, TauCeti.norm_natCast_eq_norm_padic (p := p),
    inv_mul_le_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hm)), mul_one, expRadius_pow_eq,
    Padic.norm_natCast_eq_zpow hm, ← Real.rpow_intCast]; simp only [Int.cast_neg, Int.cast_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg ((le_div_iff₀ (sub_pos.mpr hp1)).mpr (by
    simpa only [Nat.cast_mul, Nat.cast_sub hp.out.one_le, Nat.cast_one, mul_comm] using
      (Nat.cast_le (α := ℝ)).mpr hle)))

/-- Legendre bound in `K / ℚ_[p]`: `‖(k! : K)⁻¹‖ * expRadius p ^ k ≤ 1`. -/
theorem norm_inv_natCast_factorial_mul_expRadius_pow_le_one (k : ℕ) :
    ‖((k.factorial : K)⁻¹)‖ * expRadius p ^ k ≤ 1 := by
  rw [norm_inv, TauCeti.norm_natCast_eq_norm_padic (p := p), expRadius_pow_eq,
    inv_mul_le_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))), mul_one]
  exact Padic.rpow_neg_div_le_norm_factorial (p := p) k

/-- Sharp Legendre bound for `k ≥ 1`: `‖(k! : K)⁻¹‖ * expRadius p ^ (k - 1) ≤ 1`. -/
theorem norm_inv_natCast_factorial_mul_expRadius_pow_sub_one_le_one {k : ℕ} (hk : 1 ≤ k) :
    ‖((k.factorial : K)⁻¹)‖ * expRadius p ^ (k - 1) ≤ 1 := by
  refine norm_inv_natCast_mul_expRadius_pow_le (Nat.factorial_ne_zero k) ?_
  rw [Nat.padicValNat_def, Nat.Prime.sub_one_mul_multiplicity_factorial hp.out]
  have hsum : 1 ≤ (p.digits k).sum := (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p
    (by omega))).trans_le (List.le_sum_of_mem (List.getLast_mem
      (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))))
  omega

/-- Sharp logarithm-divisor bound: `‖((n + 1 : K)⁻¹)‖ * expRadius p ^ n ≤ 1`. -/
theorem norm_inv_natCast_mul_expRadius_pow_le_one (n : ℕ) :
    ‖(((n + 1 : ℕ) : K)⁻¹)‖ * expRadius p ^ n ≤ 1 := by
  refine norm_inv_natCast_mul_expRadius_pow_le (Nat.succ_ne_zero n) ?_
  have hle : p ^ padicValNat p (n + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n)
    (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p (n + 1))
  have := mul_add_one_le_pow_prime (p := p) (padicValNat p (n + 1)); omega

include hK in
private lemma norm_inv_natCast_le (n : ℕ) : ‖(((n + 1 : ℕ) : K)⁻¹)‖ ≤ (n + 1 : ℝ) := by
  rw [norm_inv, TauCeti.norm_natCast_eq_norm_padic (p := p),
    Padic.norm_natCast_eq_zpow (Nat.succ_ne_zero n), zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.succ_pos n)
    (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p (n + 1))

private lemma norm_pow_div_factorial_le (z : K) (k : ℕ) :
    ‖z ^ k / (k.factorial : K)‖ ≤ (‖z‖ / expRadius p) ^ k := by
  rw [norm_div, norm_pow, div_eq_mul_inv, div_pow, ← norm_inv,
    show ‖z‖ ^ k * ‖((k.factorial : K)⁻¹)‖ = (‖z‖ ^ k / expRadius p ^ k) *
      (‖((k.factorial : K)⁻¹)‖ * expRadius p ^ k) by field_simp [(expRadius_pos (p := p)).ne']]
  exact mul_le_of_le_one_right (div_nonneg (by positivity) (pow_nonneg expRadius_pos.le _))
    (norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) k)

/-- For `‖z‖ < expRadius p`, `‖z ^ k / k!‖ → 0` as `k → ∞`. -/
theorem tendsto_norm_div_factorial_mul_pow_zero {z : K} (hz : ‖z‖ < expRadius p) :
    Tendsto (fun k : ℕ ↦ ‖z ^ k / (k.factorial : K)‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _) (norm_pow_div_factorial_le (p := p) z)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg z) expRadius_pos.le)
      ((div_lt_one expRadius_pos).mpr hz))

/-- For `‖z‖ < expRadius p` in a complete extension `K / ℚ_[p]`, `z ^ k / k!` is summable. -/
theorem summable_pow_div_factorial [CompleteSpace K] {z : K} (hz : ‖z‖ < expRadius p) :
    Summable (fun k : ℕ ↦ z ^ k / (k.factorial : K)) :=
  Summable.of_norm_bounded (g := fun k : ℕ ↦ (‖z‖ / expRadius p) ^ k)
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) expRadius_pos.le)
      ((div_lt_one expRadius_pos).mpr hz)) (norm_pow_div_factorial_le (p := p) z)

private lemma norm_two_eq_one (hp2 : p ≠ 2) : ‖(2 : K)‖ = 1 := by
  rw [← map_ofNat (TauCeti.padicIntAlgebraMap p K) 2, TauCeti.norm_padicIntAlgebraMap]
  exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_two hp2)
end ExpRadius
end Padic

/-! ### 2. Bounded ultrametric power series, evaluation, and identity theorem -/
namespace PowerSeries

section BoundedDef
variable {K : Type*} [NormedCommRing K]
/-- `f ∈ K⟦X⟧` is bounded at radius `r` if `∃ C ≥ 0, ∀ n, ‖coeff n f‖ * r ^ n ≤ C`. -/
def IsBoundedPadic (r : ℝ) (f : K⟦X⟧) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖coeff n f‖ * r ^ n ≤ C

theorem isBoundedPadic_def (r : ℝ) (f : K⟦X⟧) :
    IsBoundedPadic r f ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖coeff n f‖ * r ^ n ≤ C := Iff.rfl

@[simp, grind =] theorem isBoundedPadic_iff (r : ℝ) (f : K⟦X⟧) :
    IsBoundedPadic r f ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖coeff n f‖ * r ^ n ≤ C := Iff.rfl

theorem isBoundedPadic_iff_hasGaussNorm (r : ℝ) (f : K⟦X⟧) :
    IsBoundedPadic r f ↔ PowerSeries.HasGaussNorm norm r f :=
  ⟨fun ⟨C, _, hC⟩ ↦ ⟨C, Set.forall_mem_range.mpr hC⟩, fun ⟨C, hC⟩ ↦
    ⟨max C 0, le_max_right _ _, fun n ↦ (hC ⟨n, rfl⟩).trans (le_max_left _ _)⟩⟩

theorem IsBoundedPadic.of_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) {f : K⟦X⟧}
    (hf : IsBoundedPadic r₂ f) : IsBoundedPadic r₁ f := let ⟨C, h0, hC⟩ := hf; ⟨C, h0, fun n ↦
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ h n) (norm_nonneg _)).trans (hC n)⟩

theorem IsBoundedPadic.zero (r : ℝ) : IsBoundedPadic r (0 : K⟦X⟧) := ⟨0, le_rfl, fun _ ↦ by simp⟩

theorem IsBoundedPadic.C (r : ℝ) (a : K) : IsBoundedPadic r (C a) :=
  ⟨‖a‖, norm_nonneg a, fun n ↦ by cases n <;> simp [norm_nonneg]⟩

theorem IsBoundedPadic.one (r : ℝ) : IsBoundedPadic r (1 : K⟦X⟧) := by
  simpa only [map_one] using IsBoundedPadic.C r (1 : K)

theorem IsBoundedPadic.X (r : ℝ) : IsBoundedPadic r (X : K⟦X⟧) :=
  ⟨‖(1 : K)‖ * max 0 r, mul_nonneg (norm_nonneg _) (le_max_left _ _), fun n ↦ by
    rcases eq_or_ne n 1 with rfl | hn
    · simp only [coeff_X, ↓reduceIte, pow_one]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
    · simp only [coeff_X, hn, ↓reduceIte, norm_zero, zero_mul]; positivity⟩

theorem IsBoundedPadic.neg {r : ℝ} {f : K⟦X⟧} (hf : IsBoundedPadic r f) : IsBoundedPadic r (-f) :=
  let ⟨C, h0, hC⟩ := hf; ⟨C, h0, fun n ↦ by simpa only [map_neg, norm_neg] using hC n⟩

theorem IsBoundedPadic.add {r : ℝ} (hr : 0 ≤ r) {f g : K⟦X⟧} (hf : IsBoundedPadic r f)
    (hg : IsBoundedPadic r g) : IsBoundedPadic r (f + g) := let ⟨C₁, h1, hC₁⟩ := hf
  let ⟨C₂, h2, hC₂⟩ := hg; ⟨C₁ + C₂, add_nonneg h1 h2, fun n ↦ by
    rw [map_add]; exact ((mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)).trans_eq
      (add_mul _ _ _)).trans (add_le_add (hC₁ n) (hC₂ n))⟩

theorem IsBoundedPadic.sub {r : ℝ} (hr : 0 ≤ r) {f g : K⟦X⟧} (hf : IsBoundedPadic r f)
    (hg : IsBoundedPadic r g) : IsBoundedPadic r (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hr hg.neg

theorem IsBoundedPadic.smul {r : ℝ} (hr : 0 ≤ r) (c : K) {f : K⟦X⟧}
    (hf : IsBoundedPadic r f) : IsBoundedPadic r (c • f) :=
  let ⟨C, h0, hC⟩ := hf; ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) h0, fun n ↦ by
    rw [coeff_smul, smul_eq_mul]; exact ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (pow_nonneg hr n)).trans_eq (mul_assoc _ _ _)).trans
        (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg c))⟩

theorem IsBoundedPadic.mul [IsUltrametricDist K] {r : ℝ} (hr : 0 ≤ r) {f g : K⟦X⟧}
    (hf : IsBoundedPadic r f) (hg : IsBoundedPadic r g) : IsBoundedPadic r (f * g) :=
  (isBoundedPadic_iff_hasGaussNorm r (f * g)).mpr (TauCeti.PowerSeries.hasGaussNorm_mul hr
    ((isBoundedPadic_iff_hasGaussNorm r f).mp hf) ((isBoundedPadic_iff_hasGaussNorm r g).mp hg))

theorem IsBoundedPadic.pow [IsUltrametricDist K] {r : ℝ} (hr : 0 ≤ r) {f : K⟦X⟧}
    (hf : IsBoundedPadic r f) (k : ℕ) : IsBoundedPadic r (f ^ k) := by induction k with
  | zero => simpa only [pow_zero] using IsBoundedPadic.one r
  | succ k ih => simpa only [pow_succ] using ih.mul hr hf
end BoundedDef

section InvOfUnit
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
/-- Sharp ultrametric bound for `invOfUnit f u` under `∀ k ≥ 1, ‖coeff k f‖ * r ^ k ≤ ‖(u : K)‖`. -/
theorem norm_coeff_invOfUnit_mul_pow_le {r : ℝ} (hr : 0 ≤ r) (f : K⟦X⟧) (u : Kˣ)
    (hdom : ∀ k, 1 ≤ k → ‖coeff k f‖ * r ^ k ≤ ‖(u : K)‖) (n : ℕ) :
    ‖coeff n (invOfUnit f u)‖ * r ^ n ≤ ‖(↑u⁻¹ : K)‖ := by
  induction n using Nat.strong_induction_on with | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [coeff_invOfUnit]
    · rw [coeff_invOfUnit, ite_eq_right hn, neg_mul, norm_neg, norm_mul]
      rcases eq_or_lt_of_le (pow_nonneg hr n) with hr0 | hrpos
      · rw [← hr0, mul_zero]; exact norm_nonneg _
      · rw [mul_assoc]; refine mul_le_of_le_one_right (norm_nonneg _) ((le_div_iff₀ hrpos).mp ?_)
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ij hij ↦ ?_
        rw [le_div_iff₀ hrpos]; split_ifs with hlt
        · rw [show ‖coeff ij.1 f * coeff ij.2 (invOfUnit f u)‖ * r ^ n =
              (‖coeff ij.1 f‖ * r ^ ij.1) * (‖coeff ij.2 (invOfUnit f u)‖ * r ^ ij.2) by
            rw [norm_mul, ← mem_antidiagonal.mp hij, pow_add]; ring]
          exact (mul_le_mul (hdom ij.1 (by have := mem_antidiagonal.mp hij; omega)) (ih ij.2 hlt)
            (by positivity) (norm_nonneg _)).trans_eq (by rw [← norm_mul, Units.mul_inv, norm_one])
        · simp

/-- Sharp radius-preserving inversion of bounded power series under unit dominance. -/
theorem IsBoundedPadic.invOfUnit {r : ℝ} (hr : 0 ≤ r) {f : K⟦X⟧} (u : Kˣ)
    (hdom : ∀ k, 1 ≤ k → ‖coeff k f‖ * r ^ k ≤ ‖(u : K)‖) :
    IsBoundedPadic r (PowerSeries.invOfUnit f u) :=
  ⟨‖(↑u⁻¹ : K)‖, norm_nonneg _, norm_coeff_invOfUnit_mul_pow_le hr f u hdom⟩

/-- Every bounded series at `r > 0` admits `0 < r' ≤ r` on which `invOfUnit f u` is bounded. -/
theorem IsBoundedPadic.exists_invOfUnit {r : ℝ} (hr : 0 < r) {f : K⟦X⟧}
    (hf : IsBoundedPadic r f) (u : Kˣ) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ IsBoundedPadic r' (PowerSeries.invOfUnit f u) := by
  obtain ⟨C, _, hC⟩ := hf; have hu : 0 < ‖(u : K)‖ := norm_pos_iff.mpr u.ne_zero
  set M := max C ‖(u : K)‖; have hM : 0 < M := hu.trans_le (le_max_right _ _)
  set q := ‖(u : K)‖ / M; have hq0 : 0 < q := div_pos hu hM
  have hq1 : q ≤ 1 := (div_le_one hM).mpr (le_max_right _ _)
  refine ⟨q * r, mul_pos hq0 hr, mul_le_of_le_one_left hr.le hq1,
    IsBoundedPadic.invOfUnit (mul_pos hq0 hr).le u fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [mul_pow, show ‖coeff (m + 1) f‖ * (q ^ (m + 1) * r ^ (m + 1)) =
    (‖coeff (m + 1) f‖ * r ^ (m + 1)) * q ^ (m + 1) by ring]
  exact (mul_le_mul ((hC _).trans (le_max_left _ _)) (pow_succ_le_of_le_one hq0.le hq1 m)
    (by positivity) hM.le).trans_eq (mul_div_cancel₀ _ hM.ne')
end InvOfUnit

section Eval
variable {K : Type*} [CommRing K] [TopologicalSpace K]
/-- Evaluation of `f ∈ K⟦X⟧` at `t : K` as `∑' n, coeff n f * t ^ n` (`0` if divergent). -/
noncomputable def ultrametricEval (f : K⟦X⟧) (t : K) : K := ∑' n : ℕ, coeff n f * t ^ n

theorem ultrametricEval_def (f : K⟦X⟧) (t : K) :
    ultrametricEval f t = ∑' n : ℕ, coeff n f * t ^ n := rfl

theorem ultrametricEval_eq_evalAt (f : K⟦X⟧) (t : K) :
    ultrametricEval f t = PowerSeries.evalAt f t := by
  rw [ultrametricEval_def, evalAt_def]; simp only [smul_eq_mul]

@[simp, grind =] theorem ultrametricEval_zero (t : K) : ultrametricEval (0 : K⟦X⟧) t = 0 := by
  rw [ultrametricEval_eq_evalAt, evalAt_zero]

@[simp, grind =] theorem ultrametricEval_one (t : K) : ultrametricEval (1 : K⟦X⟧) t = 1 := by
  rw [ultrametricEval_eq_evalAt, evalAt_one]

@[simp, grind =] theorem ultrametricEval_C (a t : K) : ultrametricEval (C a) t = a := by
  rw [ultrametricEval_eq_evalAt, evalAt_C, Algebra.algebraMap_self_apply]

@[simp, grind =] theorem ultrametricEval_X (t : K) : ultrametricEval (X : K⟦X⟧) t = t := by
  rw [ultrametricEval_eq_evalAt, evalAt_X]

@[simp, grind =] theorem ultrametricEval_at_zero (f : K⟦X⟧) :
    ultrametricEval f (0 : K) = constantCoeff f := by
  rw [ultrametricEval_eq_evalAt, evalAt_at_zero, Algebra.algebraMap_self_apply]

@[simp, grind =] theorem ultrametricEval_neg [IsTopologicalAddGroup K] [T2Space K]
    (f : K⟦X⟧) (t : K) : ultrametricEval (-f) t = -ultrametricEval f t := by
  rw [ultrametricEval_eq_evalAt, evalAt_neg, ultrametricEval_eq_evalAt]
end Eval

section CompleteEval
variable {K : Type*} [NormedCommRing K]
theorem IsBoundedPadic.onOpenDisc {r : ℝ} {f : K⟦X⟧} (hf : IsBoundedPadic r f) :
    PowerSeries.OnOpenDisc r f := ((isBoundedPadic_iff_hasGaussNorm r f).mp hf).onOpenDisc

theorem IsBoundedPadic.summable_norm {r : ℝ} {f : K⟦X⟧} (hf : IsBoundedPadic r f) {t : K}
    (ht : ‖t‖ < r) : Summable (fun n : ℕ ↦ ‖coeff n f * t ^ n‖) := by
  simpa only [smul_eq_mul] using hf.onOpenDisc.summable_norm_smul_pow ht
variable [CompleteSpace K]
theorem IsBoundedPadic.summable {r : ℝ} {f : K⟦X⟧} (hf : IsBoundedPadic r f) {t : K}
    (ht : ‖t‖ < r) : Summable (fun n : ℕ ↦ coeff n f * t ^ n) := (hf.summable_norm ht).of_norm

theorem IsBoundedPadic.hasSum {r : ℝ} {f : K⟦X⟧} (hf : IsBoundedPadic r f) {t : K}
    (ht : ‖t‖ < r) : HasSum (fun n : ℕ ↦ coeff n f * t ^ n) (ultrametricEval f t) :=
  (hf.summable ht).hasSum

theorem ultrametricEval_add {r : ℝ} {f g : K⟦X⟧} (hf : IsBoundedPadic r f)
    (hg : IsBoundedPadic r g) {t : K} (ht : ‖t‖ < r) :
    ultrametricEval (f + g) t = ultrametricEval f t + ultrametricEval g t := by
  simp only [ultrametricEval_eq_evalAt]; exact hf.onOpenDisc.evalAt_add hg.onOpenDisc ht

theorem ultrametricEval_sub {r : ℝ} {f g : K⟦X⟧} (hf : IsBoundedPadic r f)
    (hg : IsBoundedPadic r g) {t : K} (ht : ‖t‖ < r) :
    ultrametricEval (f - g) t = ultrametricEval f t - ultrametricEval g t := by
  rw [sub_eq_add_neg, ultrametricEval_add hf hg.neg ht, ultrametricEval_neg, ← sub_eq_add_neg]

theorem ultrametricEval_smul {r : ℝ} (c : K) {f : K⟦X⟧} (hf : IsBoundedPadic r f) {t : K}
    (ht : ‖t‖ < r) : ultrametricEval (c • f) t = c * ultrametricEval f t := by
  simp only [ultrametricEval_eq_evalAt]
  simpa only [smul_eq_mul] using hf.onOpenDisc.evalAt_smul c ht

/-- Multiplicativity (Cauchy product) of `ultrametricEval` inside `‖t‖ < r`. -/
theorem ultrametricEval_mul {r : ℝ} {f g : K⟦X⟧} (hf : IsBoundedPadic r f)
    (hg : IsBoundedPadic r g) {t : K} (ht : ‖t‖ < r) :
    ultrametricEval (f * g) t = ultrametricEval f t * ultrametricEval g t := by
  simp only [ultrametricEval_eq_evalAt]; exact hf.onOpenDisc.evalAt_mul hg.onOpenDisc ht

theorem ultrametricEval_pow [IsUltrametricDist K] {r : ℝ} {f : K⟦X⟧} (hf : IsBoundedPadic r f)
    {t : K} (ht : ‖t‖ < r) (k : ℕ) : ultrametricEval (f ^ k) t = ultrametricEval f t ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ultrametricEval_mul (hf.pow ((norm_nonneg t).trans ht.le) k) hf ht, ih, pow_succ]
end CompleteEval
/-- Evaluation of `invOfUnit f u` is the multiplicative inverse of `ultrametricEval f t`. -/
theorem ultrametricEval_invOfUnit {K : Type*} [NormedField K]
    [CompleteSpace K] {r : ℝ} {f : K⟦X⟧} (u : Kˣ) (hu : constantCoeff f = (u : K))
    (hf : IsBoundedPadic r f) (hinv : IsBoundedPadic r (PowerSeries.invOfUnit f u)) {t : K}
    (ht : ‖t‖ < r) : ultrametricEval f t * ultrametricEval (PowerSeries.invOfUnit f u) t = 1 := by
  rw [← ultrametricEval_mul hf hinv ht, mul_invOfUnit f u hu, ultrametricEval_one]

section IdentityTheorem
/-- **Raw `tsum` identity theorem at `0`**: bounded coefficient sequences agreeing along a nonzero
sequence `s m → 0` in a complete ultrametric normed field are equal. -/
theorem coeff_eq_of_tsum_eq_eventually {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {r : ℝ} (hr : 0 < r) {a b : ℕ → K}
    (ha : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖a n‖ * r ^ n ≤ C)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖b n‖ * r ^ n ≤ C)
    {s : ℕ → K} (hs0 : Tendsto s atTop (𝓝 0)) (hs_ne : ∀ m, s m ≠ 0)
    (heq : ∀ᶠ m in atTop, ∑' n : ℕ, a n * s m ^ n = ∑' n : ℕ, b n * s m ^ n) :
    ∀ n : ℕ, a n = b n := by
  classical
  obtain ⟨Ca, hCa0, hCa⟩ := ha; obtain ⟨Cb, hCb0, hCb⟩ := hb
  set d : ℕ → K := fun n ↦ a n - b n; set C : ℝ := max Ca Cb
  have hd_bdd : ∀ n : ℕ, ‖d n‖ * r ^ n ≤ C := fun n ↦
    ((mul_le_mul_of_nonneg_right (norm_sub_le_max _ _) (pow_nonneg hr.le n)).trans_eq
      (max_mul_of_nonneg _ _ (pow_nonneg hr.le n))).trans (max_le_max (hCa n) (hCb n))
  have hd_zero : ∀ n, d n = 0 := by
    by_contra hnot; push Not at hnot; set N := Nat.find hnot
    have hlt : ∀ k < N, d k = 0 := fun k hk ↦ by by_contra h; exact Nat.find_min hnot hk h
    have hfa : IsBoundedPadic r (mk a) := ⟨Ca, hCa0, fun k ↦ by simpa using hCa k⟩
    have hfb : IsBoundedPadic r (mk b) := ⟨Cb, hCb0, fun k ↦ by simpa using hCb k⟩
    have hbound : ∀ᶠ m in atTop, ‖d N‖ ≤ C * r⁻¹ ^ N * (‖s m‖ / r) := by
      filter_upwards [heq, (tendsto_zero_iff_norm_tendsto_zero.mp hs0).eventually (Iio_mem_nhds hr)]
        with m hm hsm
      have hsa : Summable (fun k ↦ a k * s m ^ k) := by simpa using hfa.summable hsm
      have hsb : Summable (fun k ↦ b k * s m ^ k) := by simpa using hfb.summable hsm
      have h0 : ∑' k : ℕ, d k * s m ^ k = 0 := by
        simpa only [sub_mul, d, hm, sub_self] using hsa.tsum_sub hsb
      have hshift := (show Summable (fun k ↦ d k * s m ^ k) by
        simpa only [sub_mul, d] using hsa.sub hsb).sum_add_tsum_nat_add (N + 1)
      rw [h0, Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ by
        rw [hlt k (Finset.mem_range.mp hk), zero_mul]), zero_add] at hshift
      have h1 := eq_neg_of_add_eq_zero_left hshift
      have h2 : ∑' k : ℕ, d (k + (N + 1)) * s m ^ (k + (N + 1)) =
          (∑' k : ℕ, d (k + (N + 1)) * s m ^ (k + 1)) * s m ^ N := by
        rw [← tsum_mul_right]; exact tsum_congr fun k ↦ by rw [mul_assoc, ← pow_add]; congr 2; omega
      rw [h2, ← neg_mul] at h1; rw [mul_right_cancel₀ (pow_ne_zero N (hs_ne m)) h1, norm_neg]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k ↦ ?_
      rw [show ‖d (k + (N + 1)) * s m ^ (k + 1)‖ =
          (‖d (k + (N + 1))‖ * r ^ (k + (N + 1))) * r⁻¹ ^ N * (‖s m‖ / r) ^ (k + 1) by
        rw [norm_mul, norm_pow, show r ^ (k + (N + 1)) = r ^ (k + 1) * r ^ N by
          rw [← pow_add]; congr 1; omega, div_pow, inv_pow]; field_simp [hr.ne']]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hd_bdd _) (by positivity))
        (pow_succ_le_of_le_one (div_nonneg (norm_nonneg _) hr.le) ((div_le_one hr).mpr hsm.le) k)
        (by positivity) (by positivity)
    exact Nat.find_spec hnot (norm_eq_zero.mp (le_antisymm (ge_of_tendsto (by
      simpa only [zero_div, mul_zero] using ((tendsto_zero_iff_norm_tendsto_zero.mp hs0).div_const
        r).const_mul (C * r⁻¹ ^ N)) hbound) (norm_nonneg _)))
  exact fun n ↦ sub_eq_zero.mp (hd_zero n)
section EvalId
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [hK : NormedAlgebra ℚ_[p] K] [CompleteSpace K]
include hp hK
/-- **Identity theorem for bounded ultrametric power series over `K / ℚ_[p]`**: if `f, g ∈ K⟦X⟧`
are bounded at `r` and agree on `‖t‖ < r'` (`0 < r' ≤ r`), then `f = g`. -/
theorem eq_of_ultrametricEval_eq {r r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r) {f g : K⟦X⟧}
    (hf : IsBoundedPadic r f) (hg : IsBoundedPadic r g)
    (heq : ∀ t : K, ‖t‖ < r' → ultrametricEval f t = ultrametricEval g t) : f = g := by
  let s : ℕ → K := fun m ↦ algebraMap ℚ_[p] K ((p : ℚ_[p]) ^ m)
  have hsn : ∀ m, ‖s m‖ = (p : ℝ)⁻¹ ^ m := fun m ↦ by
    simp only [s, norm_algebraMap', norm_pow, Padic.norm_p]
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simp_rw [hsn]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)))
  ext n; exact coeff_eq_of_tsum_eq_eventually (hr'.trans_le hrr) hf hg hs0 (fun m ↦
    norm_ne_zero_iff.mp (by
      rw [hsn]; exact pow_ne_zero m (inv_ne_zero (by exact_mod_cast hp.out.ne_zero))))
    (by filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hs0).eventually (Iio_mem_nhds hr')]
        with m hm; exact heq (s m) hm) n

/-- Coefficient extraction form of `PowerSeries.eq_of_ultrametricEval_eq`. -/
theorem coeff_eq_of_ultrametricEval_eq {r r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r) {f g : K⟦X⟧}
    (hf : IsBoundedPadic r f) (hg : IsBoundedPadic r g)
    (heq : ∀ t : K, ‖t‖ < r' → ultrametricEval f t = ultrametricEval g t) (n : ℕ) :
    coeff n f = coeff n g :=
  congrArg (coeff n) (eq_of_ultrametricEval_eq (p := p) hr' hrr hf hg heq)
end EvalId
end IdentityTheorem
end PowerSeries

/-! ### 3. `Padic.exp`, `Padic.degLog`, and `Padic.degenerateExp` on `K / ℚ_[p]` -/
namespace Padic

section BasicDefs
variable {K : Type*} [Field K] [TopologicalSpace K]
/-- The $p$-adic exponential series $\exp(z) = \sum_{k=0}^\infty z^k / k!$ in `K`. -/
noncomputable def exp (z : K) : K := ∑' k : ℕ, (k.factorial : K)⁻¹ * z ^ k

theorem exp_def (z : K) : exp z = ∑' k : ℕ, (k.factorial : K)⁻¹ * z ^ k := rfl

@[simp, grind =] theorem exp_zero : exp (0 : K) = 1 := by
  rw [exp_def, tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]]; simp

/-- The degenerate logarithm $L_\lambda(t) = \sum_{k=0}^\infty (-\lambda)^k t^{k+1}/(k+1)$. -/
noncomputable def degLog (lam t : K) : K := ∑' k : ℕ, (-lam) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : K)

theorem degLog_def (lam t : K) :
    degLog lam t = ∑' k : ℕ, (-lam) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : K) := rfl

@[simp, grind =] theorem degLog_zero_left (t : K) : degLog (0 : K) t = t := by
  rw [degLog_def, tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]]; simp

@[simp, grind =] theorem degLog_zero_right (lam : K) : degLog lam (0 : K) = 0 := by
  simp [degLog_def]

/-- The degenerate exponential $e_\lambda^x(t) = \sum_{k=0}^\infty (x)_{k,\lambda} t^k/k!$. -/
noncomputable def degenerateExp (lam x t : K) : K :=
  ∑' k : ℕ, degenerateDescFactorial lam x k * (t ^ k / (k.factorial : K))

theorem degenerateExp_def (lam x t : K) : degenerateExp lam x t =
    ∑' k : ℕ, degenerateDescFactorial lam x k * (t ^ k / (k.factorial : K)) := rfl

@[simp, grind =] theorem degenerateExp_zero_left (x t : K) :
    degenerateExp (0 : K) x t = exp (x * t) := by
  rw [degenerateExp_def, exp_def]
  exact tsum_congr fun k ↦ by rw [degenerateDescFactorial_zero_left, mul_pow, div_eq_mul_inv]; ring

@[simp, grind =] theorem degenerateExp_zero_right (lam x : K) :
    degenerateExp lam x (0 : K) = 1 := by
  rw [degenerateExp_def, tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]]; simp

@[simp, grind =] theorem degenerateExp_zero_arg (lam t : K) : degenerateExp lam (0 : K) t = 1 := by
  rw [degenerateExp_def, tsum_eq_single 0 fun k hk ↦ by cases k <;> simp_all]; simp
end BasicDefs

section DegExpAndExp
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K]
/-- Ultrametric norm bound `‖(x)_{k, lam}‖ ≤ (max ‖x‖ ‖lam‖) ^ k`. -/
theorem norm_degenerateDescFactorial_le [IsUltrametricDist K] (lam x : K) (k : ℕ) :
    ‖degenerateDescFactorial lam x k‖ ≤ (max ‖x‖ ‖lam‖) ^ k := by induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ, norm_mul, pow_succ]
    refine mul_le_mul ih ((norm_sub_le_max _ _).trans (max_le_max_left _ ?_)) (norm_nonneg _)
      (by positivity)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg lam) (IsUltrametricDist.norm_natCast_le_one K k)

theorem exp_eq_ultrametricEval [Algebra ℚ K] (z : K) :
    exp z = PowerSeries.ultrametricEval (PowerSeries.exp K) z := by
  rw [exp_def, PowerSeries.ultrametricEval_def]
  exact tsum_congr fun k ↦ by rw [PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]

theorem degLog_eq_ultrametricEval [Algebra ℚ K] (lam t : K) :
    degLog lam t = PowerSeries.ultrametricEval (PowerSeries.degLog lam) t := by
  rw [degLog_def, PowerSeries.ultrametricEval_def]
  have hsucc : ∀ k : ℕ, PowerSeries.coeff (k + 1) (PowerSeries.degLog lam) * t ^ (k + 1) =
      (-lam) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : K) := fun k ↦ by
    rw [PowerSeries.coeff_degLog_succ, map_div₀, map_one, map_add, map_natCast, map_one,
      Nat.cast_add, Nat.cast_one, one_div, div_eq_mul_inv]; ring
  refine (tsum_eq_tsum_of_ne_zero_bij (fun k ↦ (k : ℕ) + 1)
    (fun _ _ h ↦ Subtype.ext (Nat.succ.inj h)) (fun n hn ↦ ?_) (fun k ↦ hsucc k)).symm
  cases n with
  | zero => exact (hn (by simp)).elim
  | succ k => exact ⟨⟨k, by
      change (-lam) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : K) ≠ 0; rw [← hsucc k]; exact hn⟩, rfl⟩

theorem degenerateExp_eq_ultrametricEval [Algebra ℚ K] (lam x t : K) :
    degenerateExp lam x t = PowerSeries.ultrametricEval (PowerSeries.degExp lam x) t := by
  rw [degenerateExp_def, PowerSeries.ultrametricEval_def]; exact tsum_congr fun k ↦ by
    rw [PowerSeries.coeff_degExp, Algebra.smul_def, map_inv₀, map_natCast, div_eq_mul_inv]; ring

/-- On `ℚ_[p]`, `Padic.exp` agrees identically with Mathlib's `NormedSpace.exp`. -/
theorem exp_eq_normedSpace_exp (z : ℚ_[p]) : exp z = NormedSpace.exp z := by
  rw [exp_def, NormedSpace.exp_eq_expSeries_sum ℚ_[p], NormedSpace.expSeries_sum_eq]
  exact tsum_congr fun k ↦ by rw [smul_eq_mul]

private lemma norm_coeff_degLog_succ_mul_pow [Algebra ℚ K] (lam : K) (r : ℝ) (k : ℕ) :
    ‖PowerSeries.coeff (k + 1) (PowerSeries.degLog lam)‖ * r ^ (k + 1) =
      r * (‖(((k + 1 : ℕ) : K)⁻¹)‖ * (‖lam‖ * r) ^ k) := by
  rw [PowerSeries.coeff_degLog_succ, map_div₀, map_one, map_add, map_natCast, map_one, one_div,
    norm_mul, norm_pow, norm_neg, show (k : K) + 1 = ((k + 1 : ℕ) : K) by push_cast; rfl,
    mul_pow, pow_succ]; ring

variable [hK : NormedAlgebra ℚ_[p] K]
/-- `PowerSeries.exp K` is bounded at radius `expRadius p` with bound `1`. -/
theorem isBoundedPadic_exp [Algebra ℚ K] :
    PowerSeries.IsBoundedPadic (expRadius p) (PowerSeries.exp K) := ⟨1, zero_le_one, fun k ↦ by
  rw [PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]
  exact norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) k⟩

/-- Sharp bound for `PowerSeries.degLog lam`: bounded by `r` when `‖lam‖ * r ≤ expRadius p`. -/
theorem isBoundedPadic_degLog_of_le_expRadius [Algebra ℚ K] {lam : K} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖lam‖ * r ≤ expRadius p) : PowerSeries.IsBoundedPadic r (PowerSeries.degLog lam) :=
  ⟨r, hr, fun n ↦ by
    cases n with
    | zero => simpa using hr
    | succ k =>
      rw [norm_coeff_degLog_succ_mul_pow]; exact mul_le_of_le_one_right hr
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hr) h k)
          (norm_nonneg _)).trans (norm_inv_natCast_mul_expRadius_pow_le_one (p := p) (K := K) k))⟩

include hK in
/-- `PowerSeries.degLog lam` is bounded at every radius `r ≥ 0` with `‖lam‖ * r < 1`. -/
theorem isBoundedPadic_degLog [Algebra ℚ K] {lam : K} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖lam‖ * r < 1) : PowerSeries.IsBoundedPadic r (PowerSeries.degLog lam) := by
  obtain ⟨C, hC⟩ := (summable_succ_mul_pow (mul_nonneg (norm_nonneg lam) hr)
    h).tendsto_atTop_zero.bddAbove_range
  refine ⟨r * max C 0, mul_nonneg hr (le_max_right _ _), fun n ↦ ?_⟩; cases n with
  | zero => simp only [PowerSeries.coeff_degLog_zero, norm_zero, pow_zero, mul_one]; positivity
  | succ k =>
    have hk : ‖(((k + 1 : ℕ) : K)⁻¹)‖ ≤ ((k + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using norm_inv_natCast_le (p := p) (K := K) k
    rw [norm_coeff_degLog_succ_mul_pow]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hk (by positivity)).trans
      ((hC ⟨k, rfl⟩).trans (le_max_left _ _))) hr

/-- `PowerSeries.degExp lam x` is bounded at `r ≥ 0` when `max ‖x‖ ‖lam‖ * r ≤ expRadius p`. -/
theorem isBoundedPadic_degExp [IsUltrametricDist K] [Algebra ℚ K] {lam x : K} {r : ℝ} (hr : 0 ≤ r)
    (h : max ‖x‖ ‖lam‖ * r ≤ expRadius p) :
    PowerSeries.IsBoundedPadic r (PowerSeries.degExp lam x) := ⟨1, zero_le_one, fun k ↦ by
  rw [PowerSeries.coeff_degExp, Algebra.smul_def, map_inv₀, map_natCast, norm_mul]
  exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (norm_degenerateDescFactorial_le lam x k) (norm_nonneg _)) (pow_nonneg hr k)).trans_eq
    (by rw [mul_assoc, ← mul_pow])).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (le_max_of_le_left (norm_nonneg _)) hr) h k) (norm_nonneg _)).trans
      (norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) k))⟩

theorem summable_exp_term [CompleteSpace K] {z : K} (hz : ‖z‖ < expRadius p) :
    Summable (fun k : ℕ ↦ (k.factorial : K)⁻¹ * z ^ k) := by
  simpa only [div_eq_mul_inv, mul_comm] using summable_pow_div_factorial (p := p) hz

theorem hasSum_exp [CompleteSpace K] {z : K} (hz : ‖z‖ < expRadius p) :
    HasSum (fun k : ℕ ↦ (k.factorial : K)⁻¹ * z ^ k) (exp z) := (summable_exp_term hz).hasSum

include hK in
/-- The defining series of `Padic.degLog lam t` is summable whenever `‖lam * t‖ < 1`. -/
theorem summable_degLog_term [CompleteSpace K] {lam t : K} (h : ‖lam * t‖ < 1) :
    Summable (fun k : ℕ ↦ (-lam) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : K)) := by
  refine Summable.of_norm_bounded ((summable_succ_mul_pow (norm_nonneg _) h).mul_left ‖t‖)
    fun k ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, pow_succ',
    show ‖lam‖ ^ k * (‖t‖ * ‖t‖ ^ k) * ‖(((k + 1 : ℕ) : K)⁻¹)‖ =
      ‖t‖ * (‖(((k + 1 : ℕ) : K)⁻¹)‖ * ‖lam * t‖ ^ k) by rw [norm_mul, mul_pow]; ring]
  gcongr; simpa only [Nat.cast_add, Nat.cast_one] using norm_inv_natCast_le (p := p) k

include hK in
theorem hasSum_degLog [CompleteSpace K] {lam t : K} (h : ‖lam * t‖ < 1) :
    HasSum (fun k : ℕ ↦ (-lam) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : K)) (degLog lam t) :=
  (summable_degLog_term (p := p) h).hasSum

/-- On `ℚ_[p]`, `lam * degLog lam t = padicLogOneAdd (lam * t)` whenever `‖lam * t‖ < 1`. -/
theorem mul_degLog_eq_padicLogOneAdd {lam t : ℚ_[p]} (h : ‖lam * t‖ < 1) :
    lam * degLog lam t = padicLogOneAdd (lam * t) := by
  have hshift : HasSum (fun k : ℕ ↦ (-1 : ℚ_[p]) ^ k * (lam * t) ^ (k + 1) / ((k + 1 : ℕ) : ℚ_[p]))
      (padicLogOneAdd (lam * t)) := by
    simpa only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_sub_cancel] using (hasSum_nat_add_iff' 1).mpr (hasSum_padicLogOneAdd h)
  refine ((hasSum_degLog (p := p) h).mul_left lam |>.congr_fun fun k ↦ ?_).unique hshift
  rw [neg_eq_neg_one_mul lam, mul_pow, mul_pow, pow_succ']; ring

variable [IsUltrametricDist K]
private lemma norm_degExp_term_le (lam x t : K) (k : ℕ) :
    ‖degenerateDescFactorial lam x k * (t ^ k / (k.factorial : K))‖ ≤
      (max ‖x‖ ‖lam‖ * ‖t‖ / expRadius p) ^ k := by
  rw [norm_mul]; exact (mul_le_mul (norm_degenerateDescFactorial_le lam x k)
    (norm_pow_div_factorial_le (p := p) t k) (norm_nonneg _)
    (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _)).trans_eq (by rw [← mul_pow]; congr 1; ring)

variable [CompleteSpace K]
/-- Summability of the terms of `degenerateExp lam x t` for `max ‖x‖ ‖lam‖ * ‖t‖ < expRadius p`. -/
theorem summable_degenerateExp_term {lam x t : K} (h : max ‖x‖ ‖lam‖ * ‖t‖ < expRadius p) :
    Summable (fun k : ℕ ↦ degenerateDescFactorial lam x k * (t ^ k / (k.factorial : K))) :=
  Summable.of_norm_bounded (g := fun k : ℕ ↦ (max ‖x‖ ‖lam‖ * ‖t‖ / expRadius p) ^ k)
    (summable_geometric_of_lt_one (div_nonneg (mul_nonneg (le_max_of_le_left (norm_nonneg _))
      (norm_nonneg t)) expRadius_pos.le) ((div_lt_one expRadius_pos).mpr h))
    (norm_degExp_term_le (p := p) lam x t)

theorem hasSum_degenerateExp {lam x t : K} (h : max ‖x‖ ‖lam‖ * ‖t‖ < expRadius p) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam x k * (t ^ k / (k.factorial : K)))
      (degenerateExp lam x t) := (summable_degenerateExp_term h).hasSum

/-- Addition law $e_\lambda^{x + y}(t) = e_\lambda^x(t)\, e_\lambda^y(t)$ inside `expRadius p`. -/
theorem degenerateExp_add {lam x y t : K}
    (hx : max ‖x‖ ‖lam‖ * ‖t‖ < expRadius p) (hy : max ‖y‖ ‖lam‖ * ‖t‖ < expRadius p) :
    degenerateExp lam (x + y) t = degenerateExp lam x t * degenerateExp lam y t := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : Algebra ℚ K := DivisionRing.toRatAlgebra
  set M := max (max ‖x‖ ‖lam‖) (max ‖y‖ ‖lam‖)
  rcases eq_or_lt_of_le (le_max_of_le_left (le_max_of_le_left (norm_nonneg x)) : 0 ≤ M) with
    hM0 | hM
  · have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm
      ((le_max_left _ _).trans ((le_max_left _ _).trans hM0.symm.le)) (norm_nonneg _))
    have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm
      ((le_max_left _ _).trans ((le_max_right _ _).trans hM0.symm.le)) (norm_nonneg _))
    simp [hx0, hy0]
  · have hr : 0 < expRadius p / M := div_pos expRadius_pos hM
    rw [degenerateExp_eq_ultrametricEval, degenerateExp_eq_ultrametricEval,
      degenerateExp_eq_ultrametricEval, PowerSeries.degExp_add]
    exact PowerSeries.ultrametricEval_mul (isBoundedPadic_degExp (p := p) hr.le
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le).trans_eq (mul_div_cancel₀ _ hM.ne')))
      (isBoundedPadic_degExp (p := p) hr.le ((mul_le_mul_of_nonneg_right (le_max_right _ _)
        hr.le).trans_eq (mul_div_cancel₀ _ hM.ne'))) ((lt_div_iff₀' hM).mpr
          (by rw [max_mul_of_nonneg _ _ (norm_nonneg t)]; exact max_lt hx hy))

theorem degenerateExp_ne_zero {lam x t : K} (h : max ‖x‖ ‖lam‖ * ‖t‖ < expRadius p) :
    degenerateExp lam x t ≠ 0 := left_ne_zero_of_mul_eq_one (by
  rw [← degenerateExp_add h (show max ‖-x‖ ‖lam‖ * ‖t‖ < expRadius p by rwa [norm_neg]),
    add_neg_cancel, degenerateExp_zero_arg])

theorem degenerateExp_neg {lam x t : K} (h : max ‖x‖ ‖lam‖ * ‖t‖ < expRadius p) :
    degenerateExp lam (-x) t = (degenerateExp lam x t)⁻¹ := eq_inv_of_mul_eq_one_left (by
  rw [← degenerateExp_add (show max ‖-x‖ ‖lam‖ * ‖t‖ < expRadius p by rwa [norm_neg]) h,
    neg_add_cancel, degenerateExp_zero_arg])

/-- Multiplicative law `exp (z + w) = exp z * exp w` on `‖z‖, ‖w‖ < expRadius p`. -/
theorem exp_add {z w : K} (hz : ‖z‖ < expRadius p) (hw : ‖w‖ < expRadius p) :
    exp (z + w) = exp z * exp w := by
  simpa only [degenerateExp_zero_left, mul_one] using
    degenerateExp_add (p := p) (lam := (0 : K)) (x := z) (y := w) (t := 1)
      (by simpa [norm_zero, max_eq_left (norm_nonneg z)] using hz)
      (by simpa [norm_zero, max_eq_left (norm_nonneg w)] using hw)

theorem exp_ne_zero {z : K} (hz : ‖z‖ < expRadius p) : exp z ≠ 0 := left_ne_zero_of_mul_eq_one (by
  rw [← exp_add hz (show ‖-z‖ < expRadius p by rwa [norm_neg]), add_neg_cancel, exp_zero])

theorem exp_neg {z : K} (hz : ‖z‖ < expRadius p) : exp (-z) = (exp z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← exp_add (show ‖-z‖ < expRadius p by rwa [norm_neg]) hz, neg_add_cancel, exp_zero])

private lemma exp_neg_mul_two {z : K} (hz : ‖z‖ < expRadius p) (h2z : ‖2 * z‖ < expRadius p) :
    exp (-z) * exp (2 * z) = exp z := by
  rw [← exp_add (show ‖-z‖ < expRadius p by rwa [norm_neg]) h2z, show -z + 2 * z = z by ring]

private lemma norm_exp_sub_one_sub_self_le {z : K} (hz : ‖z‖ < expRadius p) :
    ‖exp z - 1 - z‖ ≤ ‖z‖ * (‖z‖ / expRadius p) := by
  have hs := (summable_exp_term (p := p) hz).sum_add_tsum_nat_add 2
  rw [← exp_def, Finset.sum_range_succ, Finset.sum_range_one] at hs
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    Nat.factorial_one, pow_one, one_mul] at hs
  rw [show exp z - 1 - z = ∑' k : ℕ, (((k + 2).factorial : K)⁻¹ * z ^ (k + 2)) by
    linear_combination -hs]
  refine norm_tsum_le_mul_div (norm_nonneg z) expRadius_pos (norm_nonneg z) hz.le
    (c := fun k ↦ ‖((k + 2).factorial : K)⁻¹‖ * expRadius p ^ (k + 1)) (fun k ↦ by
      simpa only [show k + 2 - 1 = k + 1 by omega] using
        norm_inv_natCast_factorial_mul_expRadius_pow_sub_one_le_one (p := p) (K := K)
          (k := k + 2) (by omega)) fun k ↦ by
    rw [norm_mul, norm_pow, pow_succ' ‖z‖ (k + 1), div_pow]
    field_simp [(expRadius_pos (p := p)).ne']

/-- Exact isometry `‖exp z - 1‖ = ‖z‖` on the sharp disc `‖z‖ < expRadius p`. -/
theorem norm_exp_sub_one_eq {z : K} (hz : ‖z‖ < expRadius p) : ‖exp z - 1‖ = ‖z‖ :=
  norm_eq_of_sub_le_mul_div expRadius_pos hz (norm_exp_sub_one_sub_self_le hz)

theorem norm_exp_sub_one_le {z : K} (hz : ‖z‖ < expRadius p) : ‖exp z - 1‖ ≤ ‖z‖ :=
  (norm_exp_sub_one_eq hz).le

theorem norm_exp_eq_one {z : K} (hz : ‖z‖ < expRadius p) : ‖exp z‖ = 1 := by
  rw [← norm_one (α := K)]
  exact norm_eq_of_sub_lt (by
    rw [norm_exp_sub_one_eq hz, norm_one]; exact hz.trans expRadius_lt_one)

/-- Nonvanishing of `exp z - exp (-z)` for `z ≠ 0` with `‖z‖ < expRadius p` (all primes `p`). -/
theorem exp_sub_exp_neg_ne_zero {z : K} (hz0 : z ≠ 0) (hz : ‖z‖ < expRadius p) :
    exp z - exp (-z) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have h2z : ‖2 * z‖ < expRadius p := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg z)
    (by simpa using IsUltrametricDist.norm_natCast_le_one K 2)).trans_lt hz
  rw [show exp z - exp (-z) = exp (-z) * (exp (2 * z) - 1) by
    rw [mul_sub, mul_one, exp_neg_mul_two hz h2z]]
  refine mul_ne_zero (exp_ne_zero (by rwa [norm_neg])) (norm_ne_zero_iff.mp ?_)
  rw [norm_exp_sub_one_eq h2z]; exact (norm_pos_iff.mpr (mul_ne_zero (by norm_num) hz0)).ne'

/-- Nonvanishing of `exp z + exp (-z)` for odd primes `p ≠ 2` and `‖z‖ < expRadius p`. -/
theorem exp_add_exp_neg_ne_zero (hp2 : p ≠ 2) {z : K} (hz : ‖z‖ < expRadius p) :
    exp z + exp (-z) ≠ 0 := by
  have h2 : ‖(2 : K)‖ = 1 := norm_two_eq_one hp2
  have h2z : ‖2 * z‖ < expRadius p := by rw [norm_mul, h2, one_mul]; exact hz
  rw [show exp z + exp (-z) = exp (-z) * (exp (2 * z) + 1) by
    rw [mul_add, mul_one, exp_neg_mul_two hz h2z]]
  refine mul_ne_zero (exp_ne_zero (by rwa [norm_neg])) (norm_ne_zero_iff.mp ?_)
  rw [norm_eq_of_sub_lt (b := (2 : K)) (by
    rw [show exp (2 * z) + 1 - 2 = exp (2 * z) - 1 by ring, norm_exp_sub_one_eq h2z, h2]
    exact h2z.trans expRadius_lt_one), h2]; exact one_ne_zero

/-- Linear truncation bound `‖degLog lam t - t‖ ≤ ‖t‖ * (‖lam * t‖ / expRadius p)`. -/
theorem norm_degLog_sub_self_le {lam t : K} (h : ‖lam * t‖ < expRadius p) :
    ‖degLog lam t - t‖ ≤ ‖t‖ * (‖lam * t‖ / expRadius p) := by
  have hs := (summable_degLog_term (p := p) (h.trans expRadius_lt_one)).sum_add_tsum_nat_add 1
  rw [← degLog_def, Finset.sum_range_one] at hs
  simp only [pow_zero, zero_add, pow_one, one_mul, Nat.cast_one, div_one] at hs
  rw [sub_eq_of_eq_add' hs.symm]
  refine norm_tsum_le_mul_div (norm_nonneg t) expRadius_pos (norm_nonneg _) h.le
    (fun k ↦ norm_inv_natCast_mul_expRadius_pow_le_one (p := p) (K := K) (k + 1)) fun k ↦ by
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow,
      pow_succ' ‖t‖ (k + 1), norm_mul, div_pow, mul_pow]; field_simp [(expRadius_pos (p := p)).ne']

/-- Exact isometry `‖degLog lam t‖ = ‖t‖` whenever `‖lam * t‖ < expRadius p`. -/
theorem norm_degLog_eq {lam t : K} (h : ‖lam * t‖ < expRadius p) : ‖degLog lam t‖ = ‖t‖ :=
  norm_eq_of_sub_le_mul_div expRadius_pos h (norm_degLog_sub_self_le h)

theorem norm_degLog_le {lam t : K} (h : ‖lam * t‖ < expRadius p) : ‖degLog lam t‖ ≤ ‖t‖ :=
  (norm_degLog_eq h).le

theorem degLog_ne_zero {lam t : K} (ht0 : t ≠ 0) (h : ‖lam * t‖ < expRadius p) :
    degLog lam t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_degLog_eq h]; exact (norm_pos_iff.mpr ht0).ne')

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma coeff_degLog_pow [CharZero K] [Algebra ℚ K] (lam : K) (l n : ℕ) :
    PowerSeries.coeff n (PowerSeries.degLog lam ^ l) =
      (l.factorial : K) * (n.factorial : K)⁻¹ * degenerateStirlingFirst lam n l := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · rw [PowerSeries.degLog_zero, PowerSeries.coeff_X_pow, degenerateStirlingFirst_zero_left]
    split_ifs with h
    · subst h; rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_one]
    · simp
  · have hc := congrArg (PowerSeries.coeff n) (show PowerSeries.C (lam ^ l) *
        PowerSeries.degLog lam ^ l = PowerSeries.rescale lam (PowerSeries.log K ^ l) by
      rw [map_pow, ← mul_pow, PowerSeries.C_mul_degLog, map_pow])
    rw [PowerSeries.coeff_C_mul, PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
      PowerSeries.coeff_rescale, PowerSeries.coeff_smul, PowerSeries.coeff_stirlingFirstPow] at hc
    simp only [smul_eq_mul, map_div₀, map_intCast, map_natCast] at hc
    rcases lt_or_ge n l with hlt | hle
    · rw [Nat.signedStirlingFirst_eq_zero_of_lt hlt, Int.cast_zero, zero_div, mul_zero,
        mul_zero] at hc; rw [degenerateStirlingFirst_eq_zero_of_lt lam hlt, mul_zero]
      exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero l hlam)
    · rw [show lam ^ n = lam ^ l * lam ^ (n - l) by rw [← pow_add, Nat.add_sub_cancel' hle]] at hc
      exact mul_left_cancel₀ (pow_ne_zero l hlam)
        (by rw [hc, degenerateStirlingFirst_def, div_eq_mul_inv]; ring)

/-- **Exponential-logarithm factorization** $e_\lambda^x(t) = \exp(x\, L_\lambda(t))$ under the
sharp convergence condition `max ‖x‖ ‖lam‖ * ‖t‖ < expRadius p`. -/
theorem degenerateExp_eq_exp_mul_degLog {lam x t : K} (h : max ‖x‖ ‖lam‖ * ‖t‖ < expRadius p) :
    degenerateExp lam x t = exp (x * degLog lam t) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have : Algebra ℚ K := DivisionRing.toRatAlgebra
  set M := max ‖x‖ ‖lam‖; set q := M * ‖t‖ / expRadius p
  have hM0 : 0 ≤ M := le_max_of_le_left (norm_nonneg x)
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hM0 (norm_nonneg t)) expRadius_pos.le
  let F : ℕ → ℕ → K := fun n l ↦
    degenerateStirlingFirst lam n l * x ^ l * (t ^ n / (n.factorial : K))
  have hF_sum : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded (g := fun p' : ℕ × ℕ ↦ if p'.2 ≤ p'.1 then q ^ p'.1 else 0)
      ((summable_prod_of_nonneg fun ⟨_, _⟩ ↦ by split_ifs <;> positivity).mpr ⟨fun n ↦
        summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun l hl ↦
          ite_eq_right (by rw [Finset.mem_range, not_lt] at hl; omega), ?_⟩) ?_
    · have hrow_r : ∀ n : ℕ, (∑' l : ℕ, if l ≤ n then q ^ n else 0) =
          ((n + 1 : ℕ) : ℝ) * q ^ n := fun n ↦ by
        rw [tsum_eq_sum (s := Finset.range (n + 1)) fun l hl ↦
          ite_eq_right (by rw [Finset.mem_range, not_lt] at hl; omega), Finset.sum_congr rfl
            fun l hl ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]; simp
      simpa only [hrow_r] using summable_succ_mul_pow hq0 ((div_lt_one expRadius_pos).mpr h)
    · rintro ⟨n, l⟩; dsimp only [Function.uncurry, F]; split_ifs with hln
      · rw [degenerateStirlingFirst_def, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
          mul_assoc ‖(Nat.signedStirlingFirst n l : K)‖]
        exact ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
          (IsUltrametricDist.norm_intCast_le_one K _)) (norm_nonneg _)).trans
          (mul_le_mul ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _) (by positivity)
            (pow_nonneg hM0 _)).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hln]))
            (norm_pow_div_factorial_le (p := p) t n) (norm_nonneg _) (pow_nonneg hM0 _))).trans_eq
          (by rw [← mul_pow]; congr 1; ring)
      · rw [degenerateStirlingFirst_eq_zero_of_lt lam (by omega), zero_mul, zero_mul, norm_zero]
  have hrow : ∀ n : ℕ, ∑' l : ℕ, F n l =
      degenerateDescFactorial lam x n * (t ^ n / (n.factorial : K)) := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun l hl ↦ by
      dsimp only [F]; rw [degenerateStirlingFirst_eq_zero_of_lt lam
        (by rw [Finset.mem_range] at hl; omega), zero_mul, zero_mul],
      degenerateDescFactorial_eq_sum_degenerateStirlingFirst, Finset.sum_mul]
  have hcol : ∀ l : ℕ, ∑' n : ℕ, F n l = (l.factorial : K)⁻¹ * (x * degLog lam t) ^ l := fun l ↦ by
    have hpow_eval : degLog lam t ^ l =
        ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.degLog lam ^ l) * t ^ n := by
      rw [degLog_eq_ultrametricEval]; rcases eq_or_ne lam 0 with rfl | hlam0
      · rw [← PowerSeries.ultrametricEval_pow (r := ‖t‖ + 1) (by
          rw [PowerSeries.degLog_zero]; exact PowerSeries.IsBoundedPadic.X _) (by linarith) l,
          PowerSeries.ultrametricEval_def]
      · have hlp : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
        rw [← PowerSeries.ultrametricEval_pow (isBoundedPadic_degLog_of_le_expRadius (p := p)
          (div_pos (expRadius_pos (p := p)) hlp).le (mul_div_cancel₀ _ hlp.ne').le)
          ((lt_div_iff₀' hlp).mpr ((mul_le_mul_of_nonneg_right (le_max_right _ _)
            (norm_nonneg t)).trans_lt h)) l, PowerSeries.ultrametricEval_def]
    rw [mul_pow, ← mul_assoc, hpow_eval, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_; dsimp only [F]; rw [coeff_degLog_pow, div_eq_mul_inv]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)]
  rw [degenerateExp_def, exp_def]; simp_rw [← hrow, ← hcol]
  exact (hF_sum.tsum_comm' hF_sum.prod_factor hF_sum.prod_symm.prod_factor).symm
end DegExpAndExp

/-! ### 4. Continuity and $C^1$ strict differentiability of $y \mapsto e_\lambda^{x + y}(t)$ -/
section ContinuityAndC1
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]
omit [IsUltrametricDist K] in
private lemma norm_padicInt_cast_le (y : ℤ_[p]) : ‖algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ 1 := by
  rw [norm_algebraMap']; exact y.norm_le_one

private lemma max_norm_add_padicInt_le (lam x : K) (y : ℤ_[p]) :
    max ‖x + algebraMap ℚ_[p] K (y : ℚ_[p])‖ ‖lam‖ ≤ max 1 (max ‖x‖ ‖lam‖) :=
  max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (le_max_of_le_right (le_max_left _ _)) ((norm_padicInt_cast_le y).trans (le_max_left _ _))))
    (le_max_of_le_right (le_max_right _ _))

private lemma norm_add_padicInt_le {lam x t : K}
    (h : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < expRadius p) (y : ℤ_[p]) :
    max ‖x + algebraMap ℚ_[p] K (y : ℚ_[p])‖ ‖lam‖ * ‖t‖ < expRadius p :=
  (mul_le_mul_of_nonneg_right (max_norm_add_padicInt_le lam x y) (norm_nonneg t)).trans_lt h

/-- Uniform ultrametric bound `‖(x + y)_{k, lam}‖ ≤ (max 1 (max ‖x‖ ‖lam‖)) ^ k` for `y : ℤ_[p]`. -/
theorem norm_degenerateDescFactorial_add_le (lam x : K) (y : ℤ_[p]) (k : ℕ) :
    ‖degenerateDescFactorial lam (x + algebraMap ℚ_[p] K (y : ℚ_[p])) k‖ ≤
      (max 1 (max ‖x‖ ‖lam‖)) ^ k := (norm_degenerateDescFactorial_le lam _ k).trans
  (pow_le_pow_left₀ (by positivity) (max_norm_add_padicInt_le lam x y) k)

/-- Continuity of `y ↦ (x + y)_{k, lam}` on `ℤ_[p]`. -/
theorem continuous_degenerateDescFactorial_add (lam x : K) (k : ℕ) :
    Continuous (fun y : ℤ_[p] ↦
      degenerateDescFactorial lam (x + algebraMap ℚ_[p] K (y : ℚ_[p])) k) := by
  induction k with
  | zero => simpa only [degenerateDescFactorial_zero] using continuous_const
  | succ m ih =>
    simp_rw [degenerateDescFactorial_succ]
    exact ih.mul ((continuous_const.add
      ((continuous_algebraMap ℚ_[p] K).comp continuous_subtypeVal)).sub continuous_const)

/-- Continuous difference-quotient polynomial `Φ_k ∈ C(ℤ_[p] × ℤ_[p], K)` of `y ↦ (x + y)_{k, lam}`,
satisfying `(x + u)_{k, lam} - (x + v)_{k, lam} = (u - v) • Φ_k(u, v)`. -/
noncomputable def degDescFactorialQuotient (lam x : K) : ℕ → C(ℤ_[p] × ℤ_[p], K)
  | 0 => 0
  | k + 1 => degDescFactorialQuotient lam x k *
      ⟨fun q ↦ x + algebraMap ℚ_[p] K (q.2 : ℚ_[p]) - (k : K) * lam,
        (continuous_const.add ((continuous_algebraMap ℚ_[p] K).comp
          (continuous_subtypeVal.comp continuous_snd))).sub continuous_const⟩ +
      ⟨fun q ↦ degenerateDescFactorial lam (x + algebraMap ℚ_[p] K (q.1 : ℚ_[p])) k,
        (continuous_degenerateDescFactorial_add (p := p) lam x k).comp continuous_fst⟩

@[simp, grind =] theorem degDescFactorialQuotient_zero (lam x : K) (q : ℤ_[p] × ℤ_[p]) :
    degDescFactorialQuotient (p := p) lam x 0 q = 0 := rfl

theorem degDescFactorialQuotient_succ (lam x : K) (k : ℕ) (q : ℤ_[p] × ℤ_[p]) :
    degDescFactorialQuotient (p := p) lam x (k + 1) q =
      degDescFactorialQuotient (p := p) lam x k q *
          (x + algebraMap ℚ_[p] K (q.2 : ℚ_[p]) - (k : K) * lam) +
        degenerateDescFactorial lam (x + algebraMap ℚ_[p] K (q.1 : ℚ_[p])) k := rfl

/-- Exact algebraic factorization of the two-point difference of degenerate falling factorials. -/
theorem sub_degenerateDescFactorial_eq_smul_quotient (lam x : K) (k : ℕ) (u v : ℤ_[p]) :
    degenerateDescFactorial lam (x + algebraMap ℚ_[p] K (u : ℚ_[p])) k -
      degenerateDescFactorial lam (x + algebraMap ℚ_[p] K (v : ℚ_[p])) k =
      ((u - v : ℤ_[p]) : ℚ_[p]) • degDescFactorialQuotient (p := p) lam x k (u, v) := by
  induction k with | zero => simp | succ k ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, degDescFactorialQuotient_succ,
      smul_add, Algebra.smul_def, Algebra.smul_def, PadicInt.coe_sub, map_sub]
    rw [Algebra.smul_def, PadicInt.coe_sub, map_sub] at ih
    linear_combination (x + algebraMap ℚ_[p] K (v : ℚ_[p]) - (k : K) * lam) * ih

/-- Pointwise ultrametric norm bound on `degDescFactorialQuotient lam x k`. -/
theorem norm_degDescFactorialQuotient_apply_le (lam x : K) (k : ℕ) (q : ℤ_[p] × ℤ_[p]) :
    ‖degDescFactorialQuotient (p := p) lam x k q‖ ≤ (max 1 (max ‖x‖ ‖lam‖)) ^ (k - 1) := by
  set M := max 1 (max ‖x‖ ‖lam‖); have hM1 : 1 ≤ M := le_max_left _ _
  induction k with | zero => simp | succ k ih =>
    rw [degDescFactorialQuotient_succ]; refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (by simpa only [Nat.add_sub_cancel] using
        norm_degenerateDescFactorial_add_le lam x q.1 k))
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hfac : ‖x + algebraMap ℚ_[p] K (q.2 : ℚ_[p]) - (k : K) * lam‖ ≤ M :=
        (norm_sub_le_max _ _).trans (max_le ((le_max_left _ _).trans
          (max_norm_add_padicInt_le lam x q.2)) (by
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg lam)
              (IsUltrametricDist.norm_natCast_le_one K k)).trans
              (le_max_of_le_right (le_max_right _ _))))
      rw [norm_mul, Nat.add_sub_cancel]
      exact (mul_le_mul ih hfac (norm_nonneg _) (pow_nonneg (zero_le_one.trans hM1) _)).trans_eq
        (by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)])

theorem norm_degDescFactorialQuotient_le (lam x : K) (k : ℕ) :
    ‖degDescFactorialQuotient (p := p) lam x k‖ ≤ (max 1 (max ‖x‖ ‖lam‖)) ^ (k - 1) :=
  (ContinuousMap.norm_le _ (pow_nonneg (le_max_of_le_left zero_le_one) _)).mpr fun q ↦
    norm_degDescFactorialQuotient_apply_le lam x k q

private lemma norm_degDescFactorialQuotient_mul_le (lam x t : K) (k : ℕ) :
    ‖degDescFactorialQuotient (p := p) lam x k‖ * ‖t ^ k / (k.factorial : K)‖ ≤
      (max 1 (max ‖x‖ ‖lam‖) * ‖t‖ / expRadius p) ^ k := by
  set M := max 1 (max ‖x‖ ‖lam‖); have hM1 : 1 ≤ M := le_max_left _ _
  exact ((mul_le_mul (norm_degDescFactorialQuotient_le lam x k)
    (norm_pow_div_factorial_le (p := p) t k) (norm_nonneg _)
    (pow_nonneg (zero_le_one.trans hM1) _)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hM1 (Nat.sub_le k 1))
      (pow_nonneg (div_nonneg (norm_nonneg _) expRadius_pos.le) k))).trans_eq
    (by rw [← mul_pow]; congr 1; ring)

/-- Geometric decay of termwise difference-quotient norms inside `expRadius p`. -/
theorem tendsto_norm_degDescFactorialQuotient_mul_pow_div_factorial_zero {lam x t : K}
    (h : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < expRadius p) :
    Tendsto (fun k : ℕ ↦ ‖degDescFactorialQuotient (p := p) lam x k‖ *
      ‖t ^ k / (k.factorial : K)‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ by positivity) (norm_degDescFactorialQuotient_mul_le (p := p) lam x t)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (mul_nonneg
      (le_max_of_le_left zero_le_one) (norm_nonneg t)) expRadius_pos.le)
      ((div_lt_one expRadius_pos).mpr h))

private lemma degDescFactorialQuotient_zero_diag (lam : K) (k : ℕ) :
    degDescFactorialQuotient (p := p) lam 0 (k + 1) (0, 0) = (-lam) ^ k * (k.factorial : K) := by
  induction k with | zero => simp [degDescFactorialQuotient_succ] | succ k ih =>
    rw [degDescFactorialQuotient_succ, ih]; simp only [PadicInt.coe_zero, map_zero, zero_sub,
      degenerateDescFactorial_zero_arg_succ, add_zero, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast; ring

variable [CompleteSpace K]
private lemma degExp_quotient_spec {lam x t : K}
    (h : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < expRadius p) :
    ∃ Φ : C(ℤ_[p] × ℤ_[p], K), (∀ q, HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : K)) *
        degDescFactorialQuotient (p := p) lam x k q) (Φ q)) ∧
      (∀ u v : ℤ_[p], u ≠ v → Φ (u, v) = ((u - v : ℤ_[p]) : ℚ_[p])⁻¹ •
        (degenerateExp lam (x + algebraMap ℚ_[p] K (u : ℚ_[p])) t -
          degenerateExp lam (x + algebraMap ℚ_[p] K (v : ℚ_[p])) t)) := by
  let term : ℕ → C(ℤ_[p] × ℤ_[p], K) :=
    fun k ↦ (t ^ k / (k.factorial : K)) • degDescFactorialQuotient (p := p) lam x k
  have hsum : Summable term := Summable.of_norm_bounded (summable_geometric_of_lt_one
    (div_nonneg (mul_nonneg (le_max_of_le_left zero_le_one) (norm_nonneg t)) expRadius_pos.le)
    ((div_lt_one expRadius_pos).mpr h)) fun k ↦ by
    rw [norm_smul, mul_comm]; exact norm_degDescFactorialQuotient_mul_le (p := p) lam x t k
  have hpt : ∀ q, HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : K)) *
      degDescFactorialQuotient (p := p) lam x k q) ((∑' k, term k) q) := fun q ↦ by
    let ev : C(ℤ_[p] × ℤ_[p], K) →+ K :=
      { toFun := fun f ↦ f q, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    exact hsum.hasSum.map ev (continuous_eval_const q)
  refine ⟨∑' k, term k, hpt, fun u v huv ↦ ?_⟩
  have hsub := (hasSum_degenerateExp (norm_add_padicInt_le h u)).sub
    (hasSum_degenerateExp (norm_add_padicInt_le h v))
  have hne : ((u - v : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    fun h0 ↦ huv (sub_eq_zero.mp (PadicInt.coe_inj.mp (by simpa using h0)))
  rw [← (hpt (u, v)).tsum_eq]
  exact ((hsub.const_smul ((u - v : ℤ_[p]) : ℚ_[p])⁻¹).congr_fun fun k ↦ by
    rw [← sub_mul, sub_degenerateDescFactorial_eq_smul_quotient, smul_mul_assoc,
      inv_smul_smul₀ hne, mul_comm]).tsum_eq

/-- Strict $C^1$ regularity of `y ↦ degenerateExp lam (x + y) t` on `ℤ_[p]`. -/
theorem contDiffOne_degenerateExp_add {lam x t : K}
    (h : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < expRadius p) :
    PadicInt.ContDiffOne (fun y : ℤ_[p] ↦
      degenerateExp lam (x + algebraMap ℚ_[p] K (y : ℚ_[p])) t) :=
  let ⟨Φ, _, hΦ⟩ := degExp_quotient_spec h; PadicInt.contDiffOne_iff.mpr ⟨Φ, hΦ⟩

theorem continuous_degenerateExp_add {lam x t : K}
    (h : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < expRadius p) :
    Continuous (fun y : ℤ_[p] ↦ degenerateExp lam (x + algebraMap ℚ_[p] K (y : ℚ_[p])) t) :=
  (contDiffOne_degenerateExp_add h).continuous

/-- Exact $p$-adic derivative `padicDeriv (fun y ↦ e_λ^{x + y}(t)) a = L_λ(t) * e_λ^{x + a}(t)`. -/
theorem padicDeriv_degenerateExp_add {lam x t : K}
    (h : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < expRadius p) (a : ℤ_[p]) :
    PadicInt.padicDeriv (fun y : ℤ_[p] ↦
        degenerateExp lam (x + algebraMap ℚ_[p] K (y : ℚ_[p])) t) a =
      degLog lam t * degenerateExp lam (x + algebraMap ℚ_[p] K (a : ℚ_[p])) t := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have h0 : max 1 (max ‖(0 : K)‖ ‖lam‖) * ‖t‖ < expRadius p := by
    have hle : max 1 (max ‖(0 : K)‖ ‖lam‖) ≤ max 1 (max ‖x‖ ‖lam‖) :=
      max_le (le_max_left _ _) (max_le
        (by rw [norm_zero]; exact le_max_of_le_left zero_le_one)
        (le_max_of_le_right (le_max_right _ _)))
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg t)).trans_lt h
  have hc := contDiffOne_degenerateExp_add h; have hc0 := contDiffOne_degenerateExp_add h0
  obtain ⟨Φ₀, hpt0, hΦ₀⟩ := degExp_quotient_spec h0
  have hdiag0 : hc0.quotient (0, 0) = degLog lam t := by
    rw [← DFunLike.congr_fun (hc0.quotient_eq_of_offDiag hΦ₀) (0, 0), ← (hpt0 (0, 0)).tsum_eq,
      (hpt0 (0, 0)).summable.tsum_eq_zero_add, degDescFactorialQuotient_zero, mul_zero, zero_add,
      degLog_def]
    exact tsum_congr fun k ↦ by
      rw [degDescFactorialQuotient_zero_diag, Nat.factorial_succ, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  set c := degenerateExp lam (x + algebraMap ℚ_[p] K (a : ℚ_[p])) t
  let Ψ : C(ℤ_[p] × ℤ_[p], K) := ⟨fun q ↦ c * hc0.quotient (q.1 - a, q.2 - a),
    continuous_const.mul (hc0.quotient.continuous.comp
      ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)))⟩
  have hΨ : Ψ = hc.quotient := hc.quotient_eq_of_offDiag fun u v huv ↦ by
    have hmul : ∀ y : ℤ_[p], degenerateExp lam (x + algebraMap ℚ_[p] K (y : ℚ_[p])) t =
        c * degenerateExp lam (0 + algebraMap ℚ_[p] K ((y - a : ℤ_[p]) : ℚ_[p])) t := fun y ↦ by
      rw [← degenerateExp_add (norm_add_padicInt_le h a) (norm_add_padicInt_le h0 (y - a))]
      congr 1; rw [PadicInt.coe_sub, map_sub]; ring
    change c * hc0.quotient (u - a, v - a) = _
    rw [hc0.quotient_of_ne (fun heq ↦ huv (sub_left_inj.mp heq)),
      show (u - a) - (v - a) = u - v by ring, mul_smul_comm, mul_sub, ← hmul u, ← hmul v]
  rw [← hc.quotient_diag a, ← DFunLike.congr_fun hΨ (a, a)]
  change c * hc0.quotient (a - a, a - a) = _; rw [sub_self, hdiag0, mul_comm]

theorem hasStrictPadicDerivAt_degenerateExp_add {lam x t : K}
    (h : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < expRadius p) (a : ℤ_[p]) :
    PadicInt.HasStrictPadicDerivAt
      (fun y : ℤ_[p] ↦ degenerateExp lam (x + algebraMap ℚ_[p] K (y : ℚ_[p])) t)
      (degLog lam t * degenerateExp lam (x + algebraMap ℚ_[p] K (a : ℚ_[p])) t) a := by
  have hc1 := contDiffOne_degenerateExp_add h
  rw [← padicDeriv_degenerateExp_add h a, ← hc1.quotient_diag a]; exact hc1.hasStrictPadicDerivAt a

/-- Classical specialization (`lam = 0`): `y ↦ exp ((x + y) * t)` belongs to `C^1(ℤ_[p], K)`. -/
theorem contDiffOne_exp_add {x t : K} (h : max 1 ‖x‖ * ‖t‖ < expRadius p) :
    PadicInt.ContDiffOne (fun y : ℤ_[p] ↦ exp ((x + algebraMap ℚ_[p] K (y : ℚ_[p])) * t)) := by
  simpa only [degenerateExp_zero_left] using contDiffOne_degenerateExp_add
    (by simpa only [norm_zero, max_eq_left (norm_nonneg x)] using h :
      max 1 (max ‖x‖ ‖(0 : K)‖) * ‖t‖ < expRadius p)

theorem padicDeriv_exp_add {x t : K} (h : max 1 ‖x‖ * ‖t‖ < expRadius p) (a : ℤ_[p]) :
    PadicInt.padicDeriv (fun y : ℤ_[p] ↦ exp ((x + algebraMap ℚ_[p] K (y : ℚ_[p])) * t)) a =
      t * exp ((x + algebraMap ℚ_[p] K (a : ℚ_[p])) * t) := by
  simpa only [degenerateExp_zero_left, degLog_zero_left] using padicDeriv_degenerateExp_add
    (by simpa only [norm_zero, max_eq_left (norm_nonneg x)] using h :
      max 1 (max ‖x‖ ‖(0 : K)‖) * ‖t‖ < expRadius p) a

private lemma degExp_half_aux (hp2 : p ≠ 2) {lam t : K} (h : max 1 ‖lam‖ * ‖t‖ < expRadius p) :
    let z : K := (1 / 2 : K) * degLog lam t
    ‖z‖ < expRadius p ∧ ‖lam * t‖ < expRadius p ∧ ‖(1 / 2 : K)‖ = 1 ∧
      degenerateExp lam (1 / 2 : K) t = exp z ∧ degenerateExp lam (-1 / 2 : K) t = exp (-z) := by
  have hhalf : ‖(1 / 2 : K)‖ = 1 := by rw [norm_div, norm_one, norm_two_eq_one hp2, div_one]
  have hlt : ‖lam * t‖ < expRadius p := by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg t)).trans_lt h
  refine ⟨by rw [norm_mul, hhalf, one_mul, norm_degLog_eq hlt]
             exact (le_mul_of_one_le_left (norm_nonneg t) (le_max_left _ _)).trans_lt h,
    hlt, hhalf, degenerateExp_eq_exp_mul_degLog (by rwa [hhalf]), ?_⟩
  rw [degenerateExp_eq_exp_mul_degLog (by rwa [neg_div, norm_neg, hhalf]),
    show (-1 / 2 : K) * degLog lam t = -((1 / 2 : K) * degLog lam t) by ring]

/-- Nonvanishing of $e_\lambda^{1/2}(t) - e_\lambda^{-1/2}(t)$ for odd `p ≠ 2`, `t ≠ 0`. -/
theorem degenerateExp_half_sub_neg_half_ne_zero (hp2 : p ≠ 2) {lam t : K} (ht0 : t ≠ 0)
    (h : max 1 ‖lam‖ * ‖t‖ < expRadius p) :
    degenerateExp lam (1 / 2 : K) t - degenerateExp lam (-1 / 2 : K) t ≠ 0 := by
  obtain ⟨hz, hlt, hhalf, h1, h2⟩ := degExp_half_aux hp2 h; rw [h1, h2]
  exact exp_sub_exp_neg_ne_zero (mul_ne_zero
    (norm_ne_zero_iff.mp (by rw [hhalf]; exact one_ne_zero)) (degLog_ne_zero ht0 hlt)) hz

/-- Nonvanishing of $e_\lambda^{1/2}(t) + e_\lambda^{-1/2}(t)$ for odd `p ≠ 2`. -/
theorem degenerateExp_half_add_neg_half_ne_zero (hp2 : p ≠ 2) {lam t : K}
    (h : max 1 ‖lam‖ * ‖t‖ < expRadius p) :
    degenerateExp lam (1 / 2 : K) t + degenerateExp lam (-1 / 2 : K) t ≠ 0 := by
  obtain ⟨hz, _, _, h1, h2⟩ := degExp_half_aux hp2 h
  rw [h1, h2]; exact exp_add_exp_neg_ne_zero hp2 hz
end ContinuityAndC1
end Padic

/-! ### 5. Positive and negative `[Nontrivial]` witnesses on `ℚ_[3]` and `ℂ_[3]` -/
section Witnesses
open PowerSeries (IsBoundedPadic degExp mk coeff_mk)
open Padic (expRadius degenerateExp)
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma norm_three_padic : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 3)

private lemma norm_three_padicComplex : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
  simpa using (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans
    (by simpa using Padic.norm_p (p := 3))

private lemma not_isBoundedPadic_geometric {K : Type*} [NormedField K]
    (h3 : ‖(3 : K)‖ = (3 : ℝ)⁻¹) : ¬ IsBoundedPadic 1 (mk fun n : ℕ ↦ ((3 : K)⁻¹) ^ n) := by
  rintro ⟨C, _, hC⟩; obtain ⟨n, hn⟩ := exists_nat_gt C; have h1 := hC n
  simp only [coeff_mk, one_pow, mul_one, norm_pow, norm_inv, h3, inv_inv] at h1
  have h2 : (n : ℝ) < (3 : ℝ) ^ n := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 3)
  linarith

private lemma exists_degExp_witness_three {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[3] K] [CompleteSpace K] (h3 : ‖(3 : K)‖ = (3 : ℝ)⁻¹) :
    PadicInt.ContDiffOne (fun y : ℤ_[3] ↦
      degenerateExp (1 : K) (1 + algebraMap ℚ_[3] K (y : ℚ_[3])) 3) ∧
      degenerateExp (1 : K) (1 / 2) 3 - degenerateExp (1 : K) (-1 / 2) 3 ≠ 0 ∧
      degenerateExp (1 : K) (1 / 2) 3 + degenerateExp (1 : K) (-1 / 2) 3 ≠ 0 := by
  have hlt : ‖(3 : K)‖ < expRadius 3 := by rw [h3]; exact Padic.inv_lt_expRadius (by decide)
  have hne : (3 : K) ≠ 0 := norm_ne_zero_iff.mp (by rw [h3]; norm_num)
  exact ⟨Padic.contDiffOne_degenerateExp_add (by simpa using hlt :
      max (1 : ℝ) (max ‖(1 : K)‖ ‖(1 : K)‖) * ‖(3 : K)‖ < expRadius 3),
    Padic.degenerateExp_half_sub_neg_half_ne_zero (p := 3) (by decide) hne (by simpa using hlt),
    Padic.degenerateExp_half_add_neg_half_ne_zero (p := 3) (by decide) (by simpa using hlt)⟩

theorem PowerSeries.isBoundedPadic_exp_padic_three :
    IsBoundedPadic (expRadius 3) (PowerSeries.exp ℚ_[3]) := Padic.isBoundedPadic_exp

theorem PowerSeries.not_isBoundedPadic_geometric_padic_three :
    ¬ IsBoundedPadic 1 (mk fun n : ℕ ↦ ((3 : ℚ_[3])⁻¹) ^ n) :=
  not_isBoundedPadic_geometric norm_three_padic

theorem PowerSeries.isBoundedPadic_degExp_padicComplex_three :
    IsBoundedPadic (expRadius 3) (degExp (1 : ℂ_[3]) (1 : ℂ_[3])) :=
  Padic.isBoundedPadic_degExp (p := 3) Padic.expRadius_pos.le (by simp)

theorem PowerSeries.not_isBoundedPadic_geometric_padicComplex_three :
    ¬ IsBoundedPadic 1 (mk fun n : ℕ ↦ ((3 : ℂ_[3])⁻¹) ^ n) :=
  not_isBoundedPadic_geometric norm_three_padicComplex

/-- Negative convergence witness on `ℚ_[3]`: the exponential series diverges at `z = 1`. -/
theorem Padic.not_summable_exp_term_one_padic_three :
    ¬ Summable (fun k : ℕ ↦ (k.factorial : ℚ_[3])⁻¹ * (1 : ℚ_[3]) ^ k) := by
  intro hs; have ht := tendsto_zero_iff_norm_tendsto_zero.mp hs.tendsto_atTop_zero
  have hge : ∀ k : ℕ, (1 : ℝ) ≤ ‖(k.factorial : ℚ_[3])⁻¹ * (1 : ℚ_[3]) ^ k‖ := fun k ↦ by
    simp only [one_pow, mul_one, norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))).mpr
      (by simpa using Padic.norm_int_le_one (p := 3) (k.factorial : ℤ))
  linarith [ge_of_tendsto ht (Eventually.of_forall hge)]

/-- Active `[Nontrivial]` witness on `ℚ_[3]` at `lam = 1, x = 1, t = 3`. -/
theorem Padic.exists_degenerateExp_witness_padic_three :
    PadicInt.ContDiffOne (fun y : ℤ_[3] ↦ degenerateExp (1 : ℚ_[3]) (1 + (y : ℚ_[3])) 3) ∧
      degenerateExp (1 : ℚ_[3]) (1 / 2) 3 - degenerateExp (1 : ℚ_[3]) (-1 / 2) 3 ≠ 0 ∧
      degenerateExp (1 : ℚ_[3]) (1 / 2) 3 + degenerateExp (1 : ℚ_[3]) (-1 / 2) 3 ≠ 0 := by
  simpa using exists_degExp_witness_three norm_three_padic

/-- Active `[Nontrivial]` witness on `ℂ_[3]` at `lam = 1, x = 1, t = 3`. -/
theorem Padic.exists_degenerateExp_witness_padicComplex_three :
    PadicInt.ContDiffOne (fun y : ℤ_[3] ↦
      degenerateExp (1 : ℂ_[3]) (1 + algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])) 3) ∧
      degenerateExp (1 : ℂ_[3]) (1 / 2) 3 - degenerateExp (1 : ℂ_[3]) (-1 / 2) 3 ≠ 0 ∧
      degenerateExp (1 : ℂ_[3]) (1 / 2) 3 + degenerateExp (1 : ℂ_[3]) (-1 / 2) 3 ≠ 0 :=
  exists_degExp_witness_three norm_three_padicComplex
end Witnesses
