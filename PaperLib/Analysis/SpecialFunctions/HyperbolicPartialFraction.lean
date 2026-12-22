module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Addition
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanhSeries

/-!
# Mittag-Leffler Partial-Fraction Expansions of Hyperbolic Functions

This module establishes the Mittag-Leffler partial-fraction series expansions on $\mathbb{R}$ for
all four reciprocal and ratio hyperbolic functions:

1. **Hyperbolic cotangent (`Real.coth`)**: for $x \neq 0$,
   $$\coth x - \frac{1}{x} = \sum_{n=0}^{\infty} \frac{2x}{x^2 + (n + 1)^2 \pi^2}, \qquad
     \coth x = x \sum_{n \in \mathbb{Z}} \frac{1}{x^2 + n^2 \pi^2}.$$
2. **Hyperbolic cosecant (`Real.csch`)**: via $\mathrm{csch}\,x = \coth(x / 2) - \coth x$ and
   even-odd pole decomposition, for $x \neq 0$,
   $$\mathrm{csch}\,x - \frac{1}{x}
     = \sum_{n=0}^{\infty} \frac{2(-1)^{n+1} x}{x^2 + (n + 1)^2 \pi^2}, \qquad
     \mathrm{csch}\,x = x \sum_{n \in \mathbb{Z}} \frac{(-1)^n}{x^2 + n^2 \pi^2}.$$
3. **Hyperbolic tangent (`Real.tanh`)**: for all $x \in \mathbb{R}$,
   $$\tanh x = \sum_{n=0}^{\infty} \frac{8x}{4x^2 + (2n + 1)^2 \pi^2}.$$
4. **Hyperbolic secant (`Real.sech`)**: for all $x \in \mathbb{R}$, the ungrouped alternating series
   $$4\pi \sum_{n=0}^{\infty} (-1)^n \frac{2n + 1}{4x^2 + (2n + 1)^2 \pi^2}$$
   converges conditionally in the ordered partial-sum sense (`Filter.Tendsto` over `Finset.range N`)
   to $\mathrm{sech}\,x$ and is absolutely summable after pairing consecutive $(2k, 2k + 1)$
   terms, whereas the ungrouped sequence is never absolutely summable on $\mathbb{N}$.

## Main declarations

* `Real.hasSum_coth_sub_inv`, `Real.coth_eq_inv_add_tsum`, `Real.summable_coth_int_term`,
  `Real.coth_eq_tsum_int`: one-sided and bilateral partial-fraction expansions of `Real.coth`.
* `Real.coth_div_two_sub_coth`, `Real.hasSum_csch_sub_inv`, `Real.csch_eq_inv_add_tsum`,
  `Real.summable_csch_int_term`, `Real.csch_eq_tsum_int`: half-angle identity and one-sided and
  bilateral alternating partial-fraction expansions of `Real.csch`.
* `Real.hasSum_tanh`, `Real.tanh_eq_tsum`: partial-fraction expansion of `Real.tanh`.
* `Real.tendsto_sum_sech`, `Real.hasSum_sech_paired`: ordered partial-sum convergence and paired
  absolute summability of the partial-fraction expansion of `Real.sech`.
* `Real.not_summable_sech_term`, `Real.not_tendsto_coth_nhdsNE_zero`: sharpness witnesses showing
  failure of ungrouped absolute summability for `Real.sech` and pole divergence of `Real.coth` at
  `0`.

## References

* Paavo Salminen, Christophe Vignat, *Probabilistic aspects of Jacobi theta functions*,
  arXiv:2303.05942 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Topology
open scoped Real

namespace Real

private def boolNatEquivInt : Bool × ℕ ≃ ℤ where
  toFun
    | (true, k) => (k : ℤ)
    | (false, k) => -((k + 1 : ℕ) : ℤ)
  invFun
    | Int.ofNat k => (true, k)
    | Int.negSucc k => (false, k)
  left_inv p := by rcases p with ⟨b, k⟩; cases b <;> rfl
  right_inv n := by cases n <;> rfl

private lemma tsum_int_eq_zero_add_pair_real {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + ∑' n : ℕ, (f (n + 1) + f (-((n : ℤ) + 1))) := by
  have he : Summable (fun p : Bool × ℕ ↦ f (boolNatEquivInt p)) :=
    boolNatEquivInt.summable_iff.mpr hf
  have hs1 : Summable (fun n : ℕ ↦ f n) := hf.comp_injective Nat.cast_injective
  have hs2 : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) :=
    hf.comp_injective fun a b h ↦ by omega
  have hsplit : ∑' n : ℤ, f n = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-((n : ℤ) + 1)) := by
    rw [← boolNatEquivInt.tsum_eq f,
      he.tsum_prod' (fun _ ↦ he.comp_injective (Prod.mk_right_injective _)), tsum_fintype]
    simp only [Fintype.sum_bool, boolNatEquivInt, Equiv.coe_fn_mk, Nat.cast_add, Nat.cast_one]
  have hs1' : Summable (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) :=
    hs1.comp_injective Nat.succ_injective
  rw [hsplit, hs1.tsum_eq_zero_add, add_assoc, ← hs1'.tsum_add hs2]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]

private lemma summable_int_of_pair {f : ℤ → ℝ}
    (hpos : Summable fun n : ℕ ↦ f ((n : ℤ) + 1))
    (hneg : Summable fun n : ℕ ↦ f (-((n : ℤ) + 1))) : Summable f := by
  refine Summable.of_nat_of_neg ?_ ?_
  · rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hpos
  · rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one, neg_add_rev, add_comm] using hneg

/-! ### 1. Hyperbolic cotangent (`Real.coth`) -/

/-- Mittag-Leffler series for `Real.coth x - 1 / x`: for `x ≠ 0`,
`∑_{n ≥ 0} 2x / (x² + (n + 1)² π²) = coth x - 1 / x`. -/
theorem hasSum_coth_sub_inv {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun n : ℕ ↦ 2 * x / (x ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2))
      (Real.coth x - 1 / x) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hy : x / Real.pi ≠ 0 := div_ne_zero hx hpi
  let y : ℝ := x / Real.pi
  have hz : (y : ℂ) * I ∈ integerComplement := by
    rintro ⟨k, hk⟩
    exact hy (by simpa [y] using congrArg Complex.im hk.symm)
  have hcot : HasSum (cotTerm ((y : ℂ) * I))
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((y : ℂ) * I)) - 1 / ((y : ℂ) * I)) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have hmul := hcot.mul_left (I / (Real.pi : ℂ))
  have hterm : ∀ n : ℕ,
      I / (Real.pi : ℂ) * cotTerm ((y : ℂ) * I) n =
        ((2 * x / (x ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) : ℝ) : ℂ) := by
    intro n
    have hd_real : 0 < x ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by positivity
    have hd : ((x : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast hd_real.ne'
    have h1 : (y : ℂ) * I - ((n : ℂ) + 1) ≠ 0 := by
      intro h0
      exact hy (by simpa [y] using congrArg Complex.im h0)
    have h2 : (y : ℂ) * I + ((n : ℂ) + 1) ≠ 0 := by
      intro h0
      exact hy (by simpa [y] using congrArg Complex.im h0)
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
    rw [cotTerm]
    push_cast at h1 h2 ⊢
    rw [div_add_div _ _ h1 h2, mul_div_assoc',
      show (2 * (x : ℂ) / ((x : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2 * (Real.pi : ℂ) ^ 2)) =
        (2 * (x : ℂ)) / ((x : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2 * (Real.pi : ℂ) ^ 2) by rfl,
      div_eq_div_iff (mul_ne_zero h1 h2) hd]
    simp only [y, Complex.ofReal_div]
    field_simp [hpiC]
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp only [hterm] at hmul
  rw [← Complex.hasSum_ofReal]
  convert hmul using 1
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have harg : (Real.pi : ℂ) * ((y : ℂ) * I) = (x : ℂ) * I := by
    simp only [y, Complex.ofReal_div]
    field_simp [hpiC]
  rw [harg, Complex.cot_mul_I (x : ℂ), ← Complex.ofReal_coth]
  simp only [y, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hpiC, hxC, Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- One-sided partial-fraction representation of `Real.coth x` for `x ≠ 0`. -/
theorem coth_eq_inv_add_tsum {x : ℝ} (hx : x ≠ 0) :
    Real.coth x = 1 / x + 2 * x * ∑' n : ℕ, 1 / (x ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
  have h := hasSum_coth_sub_inv hx
  have h1 : HasSum (fun n : ℕ ↦ 1 / (x ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2))
      ((Real.coth x - 1 / x) / (2 * x)) := by
    have hdiv := h.div_const (2 * x)
    refine hdiv.congr_fun fun n ↦ ?_
    have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
    field_simp [h2x]
  have htsum := h1.tsum_eq
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
  rw [htsum, mul_div_cancel₀ _ h2x]
  ring

/-- Summability over `ℤ` of `1 / (x² + n² π²)` for `x ≠ 0`. -/
theorem summable_coth_int_term {x : ℝ} (hx : x ≠ 0) :
    Summable fun n : ℤ ↦ 1 / (x ^ 2 + (n : ℝ) ^ 2 * Real.pi ^ 2) := by
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
  have hnat : Summable fun n : ℕ ↦ 1 / (x ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
    have h := ((hasSum_coth_sub_inv hx).div_const (2 * x)).summable
    refine h.congr fun n ↦ ?_
    field_simp [h2x]
  refine summable_int_of_pair ?_ ?_
  · refine hnat.congr fun n ↦ ?_
    push_cast; rfl
  · refine hnat.congr fun n ↦ ?_
    push_cast; ring_nf

/-- Bilateral partial-fraction representation `coth x = x ∑_{n ∈ ℤ} 1 / (x² + n² π²)` for `x ≠ 0`.
-/
theorem coth_eq_tsum_int {x : ℝ} (hx : x ≠ 0) :
    Real.coth x = x * ∑' n : ℤ, 1 / (x ^ 2 + (n : ℝ) ^ 2 * Real.pi ^ 2) := by
  rw [tsum_int_eq_zero_add_pair_real (summable_coth_int_term hx)]
  simp only [Int.cast_zero, zero_pow two_ne_zero, zero_mul, add_zero]
  have hpair : (fun n : ℕ ↦
      1 / (x ^ 2 + (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 * Real.pi ^ 2) +
        1 / (x ^ 2 + ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2 * Real.pi ^ 2)) =
      fun n : ℕ ↦ 2 * (1 / (x ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2)) := by
    ext n
    push_cast
    have : (-((n : ℝ) + 1)) ^ 2 = ((n : ℝ) + 1) ^ 2 := by ring
    rw [this]
    ring
  rw [hpair, tsum_mul_left, coth_eq_inv_add_tsum hx, mul_add]
  have hx2 : x * (1 / x ^ 2) = 1 / x := by field_simp [hx]
  rw [hx2]
  ring

/-! ### 2. Hyperbolic cosecant (`Real.csch`) -/

/-- Half-angle difference identity `coth (x / 2) - coth x = csch x` for `x ≠ 0`. -/
theorem coth_div_two_sub_coth {x : ℝ} (hx : x ≠ 0) :
    Real.coth (x / 2) - Real.coth x = Real.csch x := by
  have hs2 : Real.sinh (x / 2) ≠ 0 := Real.sinh_ne_zero.mpr (div_ne_zero hx two_ne_zero)
  have hc2 : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos (x / 2)).ne'
  have hs : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  rw [Real.coth_eq_cosh_div_sinh, Real.coth_eq_cosh_div_sinh, Real.csch_def]
  have hx_two : x = 2 * (x / 2) := by ring
  conv_lhs => rw [hx_two, Real.cosh_two_mul, Real.sinh_two_mul]
  conv_rhs => rw [hx_two, Real.sinh_two_mul]
  have hsq : Real.cosh (x / 2) ^ 2 - Real.sinh (x / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (x / 2)
  field_simp [hs2, hc2]
  linear_combination hsq

/-- Alternating Mittag-Leffler series for `Real.csch x - 1 / x`: for `x ≠ 0`,
`∑_{n ≥ 0} 2x (-1)^(n+1) / (x² + (n + 1)² π²) = csch x - 1 / x`. -/
theorem hasSum_csch_sub_inv {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun n : ℕ ↦
      2 * x * (-1 : ℝ) ^ (n + 1) / (x ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2))
      (Real.csch x - 1 / x) := by
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have hall := hasSum_coth_sub_inv hx
  have hhalf := hasSum_coth_sub_inv hx2
  let g : ℕ → ℝ := fun m ↦
    if Even m then 0
    else 2 * (2 * x / (x ^ 2 + ((m : ℝ) + 1) ^ 2 * Real.pi ^ 2))
  have hg_even : HasSum (fun k : ℕ ↦ g (2 * k)) 0 := by
    have heq : (fun k : ℕ ↦ g (2 * k)) = fun _ ↦ 0 := by
      ext k; simp [g]
    rw [heq]; exact hasSum_zero
  have hg_odd : HasSum (fun k : ℕ ↦ g (2 * k + 1)) (Real.coth (x / 2) - 1 / (x / 2)) := by
    refine hhalf.congr_fun fun k ↦ ?_
    have hnot : ¬ Even (2 * k + 1) := Nat.not_even_bit1 k
    simp only [g, hnot, ↓reduceIte]
    have hd1 : 0 < (x / 2) ^ 2 + ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by positivity
    have hd2 : 0 < x ^ 2 + (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by positivity
    push_cast at hd2 ⊢
    field_simp [hd1.ne', hd2.ne']
    ring
  have hg : HasSum g (Real.coth (x / 2) - 1 / (x / 2)) := by
    simpa [zero_add] using hg_even.even_add_odd hg_odd
  have hsub := hg.sub hall
  have hval : Real.coth (x / 2) - 1 / (x / 2) - (Real.coth x - 1 / x) =
      Real.csch x - 1 / x := by
    have hhalf_inv : 1 / (x / 2) = 2 / x := by field_simp [hx]
    have hdiff := coth_div_two_sub_coth hx
    rw [hhalf_inv]
    linear_combination hdiff
  rw [← hval]
  refine hsub.congr_fun fun n ↦ ?_
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp only [g, even_two_mul, ↓reduceIte, zero_sub, pow_add, pow_mul, neg_one_sq, one_pow,
      pow_one, mul_neg, mul_one, neg_div]
  · have hnot : ¬ Even (2 * k + 1) := Nat.not_even_bit1 k
    have hpow : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
    simp only [g, hnot, ↓reduceIte, hpow, mul_one]
    ring

/-- One-sided alternating partial-fraction representation of `Real.csch x` for `x ≠ 0`. -/
theorem csch_eq_inv_add_tsum {x : ℝ} (hx : x ≠ 0) :
    Real.csch x = 1 / x +
      2 * x * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / (x ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
  have h := hasSum_csch_sub_inv hx
  have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
  have h1 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) / (x ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2))
      ((Real.csch x - 1 / x) / (2 * x)) := by
    refine (h.div_const (2 * x)).congr_fun fun n ↦ ?_
    field_simp [h2x]
  rw [h1.tsum_eq, mul_div_cancel₀ _ h2x]
  ring

/-- Summability over `ℤ` of `(-1)^n / (x² + n² π²)` for `x ≠ 0`. -/
theorem summable_csch_int_term {x : ℝ} (hx : x ≠ 0) :
    Summable fun n : ℤ ↦ (-1 : ℝ) ^ n / (x ^ 2 + (n : ℝ) ^ 2 * Real.pi ^ 2) := by
  refine (summable_coth_int_term hx).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_zpow, abs_neg, abs_one, one_zpow,
    abs_of_pos (by positivity : 0 < x ^ 2 + (n : ℝ) ^ 2 * Real.pi ^ 2)]

/-- Bilateral alternating partial-fraction representation
`csch x = x ∑_{n ∈ ℤ} (-1)^n / (x² + n² π²)` for `x ≠ 0`. -/
theorem csch_eq_tsum_int {x : ℝ} (hx : x ≠ 0) :
    Real.csch x = x * ∑' n : ℤ, (-1 : ℝ) ^ n / (x ^ 2 + (n : ℝ) ^ 2 * Real.pi ^ 2) := by
  rw [tsum_int_eq_zero_add_pair_real (summable_csch_int_term hx)]
  simp only [zpow_zero, Int.cast_zero, zero_pow two_ne_zero, zero_mul, add_zero]
  have hpair : (fun n : ℕ ↦
      (-1 : ℝ) ^ ((n : ℤ) + 1) / (x ^ 2 + (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 * Real.pi ^ 2) +
        (-1 : ℝ) ^ (-((n : ℤ) + 1)) / (x ^ 2 + ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2 * Real.pi ^ 2)) =
      fun n : ℕ ↦ 2 * ((-1 : ℝ) ^ (n + 1) / (x ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2)) := by
    ext n
    have hz1 : (-1 : ℝ) ^ ((n : ℤ) + 1) = (-1 : ℝ) ^ (n + 1) := by
      rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    have hz2 : (-1 : ℝ) ^ (-((n : ℤ) + 1)) = (-1 : ℝ) ^ (n + 1) := by
      rw [zpow_neg, inv_eq_one_div, hz1]
      rcases Nat.even_or_odd' (n + 1) with ⟨k, hk | hk⟩
      · rw [hk, pow_mul, neg_one_sq, one_pow, div_one]
      · rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; norm_num
    rw [hz1, hz2]
    push_cast
    have hsq : (-((n : ℝ) + 1)) ^ 2 = ((n : ℝ) + 1) ^ 2 := by ring
    rw [hsq]
    ring
  rw [hpair, tsum_mul_left, csch_eq_inv_add_tsum hx, mul_add]
  have hx2 : x * (1 / x ^ 2) = 1 / x := by field_simp [hx]
  rw [hx2]
  ring

/-! ### 3. Hyperbolic tangent (`Real.tanh`) -/

/-- Mittag-Leffler series for `Real.tanh x` over all `x : ℝ`:
`∑_{n ≥ 0} 8x / (4x² + (2n + 1)² π²) = tanh x`. -/
private theorem hasSum_tanh (x : ℝ) :
    HasSum (fun n : ℕ ↦ 8 * x / (4 * x ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2))
      (Real.tanh x) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let y : ℝ := 2 * x / Real.pi
  have h := (TauCeti.hasSum_pi_div_two_mul_tanh y).mul_left (2 / Real.pi)
  refine (h.congr_fun fun n ↦ ?_).trans_eq ?_
  · simp only [y]
    have hd1 : 0 < (2 * x / Real.pi) ^ 2 + (2 * (n : ℝ) + 1) ^ 2 := by positivity
    have hd2 : 0 < 4 * x ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by positivity
    field_simp [hpi, hd1.ne', hd2.ne']
    ring
  · simp only [y]
    have harg : Real.pi * (2 * x / Real.pi) / 2 = x := by field_simp [hpi]
    rw [harg]
    field_simp [hpi]

/-- Partial-fraction `tsum` formula for `Real.tanh x` over all `x : ℝ`. -/
private theorem tanh_eq_tsum (x : ℝ) :
    Real.tanh x = 8 * x * ∑' n : ℕ, 1 / (4 * x ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h8x : 8 * x ≠ 0 := mul_ne_zero (by norm_num) hx
    have h1 : HasSum (fun n : ℕ ↦ 1 / (4 * x ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2))
        (Real.tanh x / (8 * x)) := by
      refine ((hasSum_tanh x).div_const (8 * x)).congr_fun fun n ↦ ?_
      field_simp [h8x]
    rw [h1.tsum_eq, mul_div_cancel₀ _ h8x]

/-! ### 4. Hyperbolic secant (`Real.sech`) -/

private def sechTerm (x : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (4 * Real.pi * (2 * (n : ℝ) + 1) /
    (4 * x ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2))

private lemma tendsto_sechTerm_zero (x : ℝ) :
    Tendsto (sechTerm x) atTop (𝓝 0) := by
  have hbound_lim : Tendsto (fun n : ℕ ↦ (4 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 : ℝ)
  refine squeeze_zero_norm (a := fun n : ℕ ↦ (4 : ℝ) * (1 / ((n : ℝ) + 1))) (fun n ↦ ?_) hbound_lim
  rw [Real.norm_eq_abs, sechTerm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnum : 0 < 4 * Real.pi * (2 * (n : ℝ) + 1) := by positivity
  have hden : 0 < 4 * x ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  rw [abs_of_pos (div_pos hnum hden), mul_one_div, div_le_div_iff₀ hden hn1]
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hn_sq : (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ≤ (2 * (n : ℝ) + 1) ^ 2 := by nlinarith
  have hpi_sq : Real.pi * ((2 * (n : ℝ) + 1) ^ 2) ≤ (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
    have hpos : 0 < (2 * (n : ℝ) + 1) ^ 2 * Real.pi := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpi_ge hpos.le]
  nlinarith [sq_nonneg x, mul_le_mul_of_nonneg_left hn_sq hpi.le]

private lemma cot_pi_div_four_add_mul_I_re (x : ℝ) :
    (Complex.cot (((Real.pi / 4 : ℝ) : ℂ) + ((x / 2 : ℝ) : ℂ) * I)).re = Real.sech x := by
  set θ : ℝ := Real.pi / 4
  set u : ℝ := x / 2
  have hcθ : Real.cos θ = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsθ : Real.sin θ = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hnum : Complex.cos ((θ : ℂ) + (u : ℂ) * I) =
      ((Real.cos θ * Real.cosh u : ℝ) : ℂ) + ((-(Real.sin θ * Real.sinh u) : ℝ) : ℂ) * I := by
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast
    ring
  have hden : Complex.sin ((θ : ℂ) + (u : ℂ) * I) =
      ((Real.sin θ * Real.cosh u : ℝ) : ℂ) + ((Real.cos θ * Real.sinh u : ℝ) : ℂ) * I := by
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast
    ring
  rw [Complex.cot_eq_cos_div_sin, hnum, hden]
  set A : ℝ := Real.cos θ * Real.cosh u
  set B : ℝ := -(Real.sin θ * Real.sinh u)
  set C : ℝ := Real.sin θ * Real.cosh u
  set D : ℝ := Real.cos θ * Real.sinh u
  have hz_re : (((A : ℂ) + (B : ℂ) * I)).re = A := by simp
  have hz_im : (((A : ℂ) + (B : ℂ) * I)).im = B := by simp
  have hw_re : (((C : ℂ) + (D : ℂ) * I)).re = C := by simp
  have hw_im : (((C : ℂ) + (D : ℂ) * I)).im = D := by simp
  have hns : Complex.normSq ((C : ℂ) + (D : ℂ) * I) = C ^ 2 + D ^ 2 := by
    rw [Complex.normSq_apply, hw_re, hw_im]
    ring
  rw [Complex.div_re, hz_re, hz_im, hw_re, hw_im, hns]
  have hc2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hCD : C ^ 2 + D ^ 2 = (1 / 2 : ℝ) * Real.cosh x := by
    simp only [C, D, hcθ, hsθ]
    have h2u : 2 * u = x := by simp [u]; ring
    rw [← h2u, Real.cosh_two_mul]
    linear_combination (Real.cosh u ^ 2 + Real.sinh u ^ 2) * hc2
  have hAB : A * C + B * D = (1 / 2 : ℝ) := by
    simp only [A, B, C, D, hcθ, hsθ]
    have hdiff := Real.cosh_sq_sub_sinh_sq u
    linear_combination (Real.cosh u ^ 2 - Real.sinh u ^ 2) * hc2 + (1 / 2) * hdiff
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  rw [← add_div, hAB, hCD, Real.sech_def]
  field_simp [hcosh_pos.ne']

private lemma inv_quarter_shift_re (x m : ℝ) :
    (((m / 4 : ℝ) : ℂ) + ((x / (2 * Real.pi) : ℝ) : ℂ) * I)⁻¹.re / Real.pi =
      4 * Real.pi * m / (4 * x ^ 2 + m ^ 2 * Real.pi ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  set a : ℝ := m / 4
  set b : ℝ := x / (2 * Real.pi)
  have hw_re : (((a : ℂ) + (b : ℂ) * I)).re = a := by simp
  have hw_im : (((a : ℂ) + (b : ℂ) * I)).im = b := by simp
  rw [Complex.inv_re, Complex.normSq_apply, hw_re, hw_im]
  by_cases h0 : 4 * x ^ 2 + m ^ 2 * Real.pi ^ 2 = 0
  · have hmpi : (m * Real.pi) ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg (m * Real.pi)]
    have hm0 : m = 0 := by
      rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hmpi) with hm | hp
      · exact hm
      · exact absurd hp hpi
    simp [a, hm0]
  · have hab : a * a + b * b = (4 * x ^ 2 + m ^ 2 * Real.pi ^ 2) / (16 * Real.pi ^ 2) := by
      simp only [a, b]
      field_simp [hpi]
      ring
    rw [hab]
    simp only [a]
    field_simp [hpi, h0]
    ring

/-- Ordered Mittag-Leffler series convergence for `Real.sech x`: for every `x : ℝ`,
`4π ∑_{n=0}^{N-1} (-1)^n (2n + 1) / (4x² + (2n + 1)² π²) → sech x` as `N → ∞`. -/
theorem tendsto_sum_sech (x : ℝ) :
    Tendsto (fun N : ℕ ↦ 4 * Real.pi * ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ n * ((2 * (n : ℝ) + 1) / (4 * x ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2)))
      atTop (𝓝 (Real.sech x)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let w : ℂ := ((1 / 4 : ℝ) : ℂ) + ((x / (2 * Real.pi) : ℝ) : ℂ) * I
  have hw : w ∈ integerComplement := by
    rintro ⟨k, hk⟩
    have hre := congrArg Complex.re hk
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.intCast_re] at hre
    have h4 : (4 : ℝ) * (k : ℝ) = 1 := by linarith
    have h4z : (4 * k : ℤ) = 1 := by exact_mod_cast h4
    omega
  have hcot : HasSum (cotTerm w) ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) - 1 / w) := by
    rw [cot_series_rep' hw]
    exact (summable_cotTerm hw).hasSum
  have hre_hasSum : HasSum (fun k : ℕ ↦ (cotTerm w k).re / Real.pi)
      (((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) - 1 / w).re / Real.pi) := by
    have h1 := Complex.reCLM.hasSum hcot
    exact h1.div_const Real.pi
  have hw0 : (1 / w).re / Real.pi = sechTerm x 0 := by
    simp only [w, one_div, sechTerm, pow_zero, Nat.cast_zero, mul_zero, zero_add, one_pow, one_mul]
    simpa using inv_quarter_shift_re x 1
  have hwk : ∀ k : ℕ,
      (cotTerm w k).re / Real.pi = sechTerm x (2 * k + 1) + sechTerm x (2 * k + 2) := by
    intro k
    have hsub : w - ((k : ℂ) + 1) =
        (((-(4 * (k : ℝ) + 3)) / 4 : ℝ) : ℂ) + ((x / (2 * Real.pi) : ℝ) : ℂ) * I := by
      simp only [w]; push_cast; ring
    have hadd : w + ((k : ℂ) + 1) =
        (((4 * (k : ℝ) + 5) / 4 : ℝ) : ℂ) + ((x / (2 * Real.pi) : ℝ) : ℂ) * I := by
      simp only [w]; push_cast; ring
    rw [cotTerm, one_div, one_div, Complex.add_re, add_div, hsub, hadd,
      inv_quarter_shift_re x (-(4 * (k : ℝ) + 3)), inv_quarter_shift_re x (4 * (k : ℝ) + 5)]
    simp only [sechTerm]
    have hp1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    have hp2 : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow]
    rw [hp1, hp2]
    push_cast
    have hsq1 : (-(4 * (k : ℝ) + 3)) ^ 2 = (2 * (2 * (k : ℝ) + 1) + 1) ^ 2 := by ring
    have hsq2 : (4 * (k : ℝ) + 5) ^ 2 = (2 * (2 * (k : ℝ) + 2) + 1) ^ 2 := by ring
    rw [hsq1, hsq2]
    ring
  have hlim_val : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) - 1 / w).re / Real.pi +
      sechTerm x 0 = Real.sech x := by
    have hpiw : (Real.pi : ℂ) * w = ((Real.pi / 4 : ℝ) : ℂ) + ((x / 2 : ℝ) : ℂ) * I := by
      simp only [w]
      push_cast
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
      field_simp [hpiC]
    rw [hpiw, Complex.sub_re, sub_div, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, cot_pi_div_four_add_mul_I_re x, hw0]
    field_simp [hpi]
    ring
  have hodd_partial : ∀ K : ℕ,
      (∑ n ∈ Finset.range (2 * K + 1), sechTerm x n) =
        sechTerm x 0 + ∑ k ∈ Finset.range K, (cotTerm w k).re / Real.pi := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, hwk K]
      ring
  have htend_odd : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (2 * K + 1), sechTerm x n)
      atTop (𝓝 (Real.sech x)) := by
    simp only [hodd_partial]
    have h := (tendsto_const_nhds (x := sechTerm x 0)).add hre_hasSum.tendsto_sum_nat
    rwa [add_comm (sechTerm x 0), hlim_val] at h
  have h2K_atTop : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    tendsto_atTop_mono (f := id) (g := fun K : ℕ ↦ 2 * K) (fun K ↦ by simp; omega) tendsto_id
  have htend_even : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (2 * K), sechTerm x n)
      atTop (𝓝 (Real.sech x)) := by
    have heq : (fun K : ℕ ↦ ∑ n ∈ Finset.range (2 * K), sechTerm x n) =
        fun K : ℕ ↦ (∑ n ∈ Finset.range (2 * K + 1), sechTerm x n) - sechTerm x (2 * K) := by
      ext K; rw [Finset.sum_range_succ]; ring
    rw [heq, ← sub_zero (Real.sech x)]
    exact htend_odd.sub ((tendsto_sechTerm_zero x).comp h2K_atTop)
  have htend_all : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, sechTerm x n)
      atTop (𝓝 (Real.sech x)) := by
    rw [Metric.tendsto_atTop] at htend_even htend_odd ⊢
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := htend_even ε hε
    obtain ⟨K₂, hK₂⟩ := htend_odd ε hε
    refine ⟨max (2 * K₁) (2 * K₂ + 1), fun N hN ↦ ?_⟩
    rcases Nat.even_or_odd' N with ⟨K, rfl | rfl⟩
    · exact hK₁ K (by omega)
    · exact hK₂ K (by omega)
  refine htend_all.congr fun N ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [sechTerm]
  ring

/-- Paired absolute summability of the `Real.sech` partial-fraction series: grouping consecutive
`(2k, 2k + 1)` terms yields an absolutely summable series on `ℕ` with sum `Real.sech x`. -/
theorem hasSum_sech_paired (x : ℝ) :
    HasSum (fun k : ℕ ↦ 4 * Real.pi *
      ((4 * (k : ℝ) + 1) / (4 * x ^ 2 + (4 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) -
        (4 * (k : ℝ) + 3) / (4 * x ^ 2 + (4 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2)))
      (Real.sech x) := by
  let pair : ℕ → ℝ := fun k ↦ 4 * Real.pi *
    ((4 * (k : ℝ) + 1) / (4 * x ^ 2 + (4 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) -
      (4 * (k : ℝ) + 3) / (4 * x ^ 2 + (4 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2))
  have hsum_pair : Summable pair := by
    have hpseries : Summable fun k : ℕ ↦
        (8 * Real.pi ^ 3 / Real.pi ^ 4) * (1 / ((k : ℝ) + 1) ^ 2) := by
      refine Summable.mul_left _ ?_
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      rw [← summable_nat_add_iff 1] at h
      simpa [one_div] using h
    refine Summable.of_norm_bounded hpseries fun k ↦ ?_
    have hd1 : 0 < 4 * x ^ 2 + (4 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by positivity
    have hd2 : 0 < 4 * x ^ 2 + (4 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2 := by positivity
    have hnum' : pair k = 4 * Real.pi *
        ((2 * (4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) * Real.pi ^ 2 - 8 * x ^ 2) /
          ((4 * x ^ 2 + (4 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) *
            (4 * x ^ 2 + (4 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2))) := by
      simp only [pair]
      congr 1
      field_simp [hd1.ne', hd2.ne']
      ring
    rw [Real.norm_eq_abs, hnum', abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
      abs_div, abs_of_pos (mul_pos hd1 hd2)]
    have htri : |2 * (4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) * Real.pi ^ 2 - 8 * x ^ 2| ≤
        2 * (4 * x ^ 2 + (4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) * Real.pi ^ 2) := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg x, Real.pi_pos]
    have hle1 : 4 * x ^ 2 + (4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) * Real.pi ^ 2 ≤
        4 * x ^ 2 + (4 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2 := by
      nlinarith [sq_nonneg Real.pi]
    have hle_num : |2 * (4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) * Real.pi ^ 2 - 8 * x ^ 2| ≤
        2 * (4 * x ^ 2 + (4 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2) := htri.trans (by linarith)
    have hstep1 : 4 * Real.pi *
        (|2 * (4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) * Real.pi ^ 2 - 8 * x ^ 2| /
          ((4 * x ^ 2 + (4 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) *
            (4 * x ^ 2 + (4 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2))) ≤
        8 * Real.pi / (4 * x ^ 2 + (4 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
      calc
        4 * Real.pi *
            (|2 * (4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) * Real.pi ^ 2 - 8 * x ^ 2| /
              ((4 * x ^ 2 + (4 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) *
                (4 * x ^ 2 + (4 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2)))
          ≤ 4 * Real.pi *
              (2 * (4 * x ^ 2 + (4 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2) /
                ((4 * x ^ 2 + (4 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) *
                  (4 * x ^ 2 + (4 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2))) := by
            gcongr
        _ = 8 * Real.pi / (4 * x ^ 2 + (4 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
            field_simp [hd1.ne', hd2.ne']
            ring
    refine hstep1.trans ?_
    have hk_le : ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≤
        4 * x ^ 2 + (4 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
      have hk4 : ((k : ℝ) + 1) ^ 2 ≤ (4 * (k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg x, sq_nonneg Real.pi]
    have hk_pos : 0 < ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by positivity
    calc
      8 * Real.pi / (4 * x ^ 2 + (4 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2)
        ≤ 8 * Real.pi / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hk_pos hk_le
      _ = (8 * Real.pi ^ 3 / Real.pi ^ 4) * (1 / ((k : ℝ) + 1) ^ 2) := by
          field_simp [Real.pi_ne_zero]
  have hpartial : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, pair k) =
        4 * Real.pi * ∑ n ∈ Finset.range (2 * K),
          (-1 : ℝ) ^ n * ((2 * (n : ℝ) + 1) /
            (4 * x ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (K + 1) = 2 * K + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hp_even : (-1 : ℝ) ^ (2 * K) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have hp_odd : (-1 : ℝ) ^ (2 * K + 1) = -1 := by rw [pow_add, hp_even, pow_one, one_mul]
      simp only [pair, hp_even, hp_odd]
      push_cast
      ring
  have h2K_atTop : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    tendsto_atTop_mono (f := id) (g := fun K : ℕ ↦ 2 * K) (fun K ↦ by simp; omega) tendsto_id
  have htend_pair : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, pair k)
      atTop (𝓝 (Real.sech x)) := by
    simp only [hpartial]
    exact (tendsto_sum_sech x).comp h2K_atTop
  exact (tendsto_nhds_unique hsum_pair.hasSum.tendsto_sum_nat htend_pair) ▸ hsum_pair.hasSum

/-! ### 5. Sharpness Witnesses -/

/-- For every `x : ℝ`, the ungrouped alternating `Real.sech` partial-fraction sequence is not
absolutely summable on `ℕ` (in Lean's `Summable` sense). -/
theorem not_summable_sech_term (x : ℝ) :
    ¬ Summable fun n : ℕ ↦
      (-1 : ℝ) ^ n * ((2 * (n : ℝ) + 1) / (4 * x ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2)) := by
  intro hsum
  have habs := hsum.abs
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habs
  obtain ⟨M, hM⟩ := exists_nat_gt (|x| / Real.pi)
  have hshift : Summable fun k : ℕ ↦
      |(2 * ((k + M : ℕ) : ℝ) + 1) /
        (4 * x ^ 2 + (2 * ((k + M : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2)| :=
    (summable_nat_add_iff M).mpr habs
  have hharm : Summable fun k : ℕ ↦ (1 / (4 * Real.pi ^ 2)) * (((k + M + 1 : ℕ) : ℝ)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hshift
    have hnum_pos : 0 < 2 * ((k + M : ℕ) : ℝ) + 1 := by positivity
    have hden_pos : 0 < 4 * x ^ 2 + (2 * ((k + M : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by positivity
    rw [abs_of_pos (div_pos hnum_pos hden_pos)]
    have hx_le : 2 * |x| ≤ (2 * ((k + M : ℕ) : ℝ) + 1) * Real.pi := by
      have h1 : |x| < (M : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hM
      have h2 : (M : ℝ) ≤ ((k + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left M k
      nlinarith [Real.pi_pos]
    have hx2_le : 4 * x ^ 2 ≤ (2 * ((k + M : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
      have hsq : (2 * |x|) ^ 2 ≤ ((2 * ((k + M : ℕ) : ℝ) + 1) * Real.pi) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hx_le 2
      have habs2 : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith
    have hden_le : 4 * x ^ 2 + (2 * ((k + M : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≤
        2 * (2 * ((k + M : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by linarith
    have hinv_pos : 0 < ((k + M + 1 : ℕ) : ℝ) := by positivity
    have hlhs_eq : (1 / (4 * Real.pi ^ 2)) * (((k + M + 1 : ℕ) : ℝ)⁻¹) =
        1 / (4 * Real.pi ^ 2 * ((k + M + 1 : ℕ) : ℝ)) := by
      field_simp [Real.pi_ne_zero, hinv_pos.ne']
    rw [hlhs_eq, div_le_div_iff₀ (mul_pos (by positivity) hinv_pos) hden_pos]
    have hkM : 2 * ((k + M + 1 : ℕ) : ℝ) ≥ 2 * ((k + M : ℕ) : ℝ) + 1 := by
      push_cast; linarith
    nlinarith [sq_nonneg Real.pi, Real.pi_pos]
  have hinv_sum : Summable fun k : ℕ ↦ (((k + (M + 1) : ℕ) : ℝ)⁻¹) := by
    have hmul := hharm.mul_left (4 * Real.pi ^ 2)
    refine hmul.congr fun k ↦ ?_
    rw [show k + M + 1 = k + (M + 1) by omega]
    field_simp [Real.pi_ne_zero]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (M + 1)).mp hinv_sum)

/-- Sharpness witness for the `x ≠ 0` hypothesis in `Real.coth` partial-fraction identities:
`Real.coth` does not converge to `0` along `𝓝[≠] 0`. -/
theorem not_tendsto_coth_nhdsNE_zero : ¬ Tendsto Real.coth (𝓝[≠] 0) (𝓝 0) := by
  intro h
  have hright : Tendsto Real.coth (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    h.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne')
  have hge : ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ Real.coth x :=
    eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ (Real.coth_gt_one hx).le
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hright hge
  linarith

end Real

end
end
