module

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Nonharmonic Infinite Sinc-Type Products

This module develops the complex-analytic theory of nonharmonic infinite sinc-type products
associated with a complex node sequence $t : \mathbb{Z} \to \mathbb{C}$ satisfying $t(n) \ne 0$
for $n \ne 0$ and bounded integer perturbation $\sup_{n \in \mathbb{Z}} |t(n) - n| \le M$:
$$Q(z) = (z - t(0)) \prod_{n=1}^{\infty} \left(1 - \frac{z}{t(n)}\right)
  \left(1 - \frac{z}{t(-n)}\right).$$

In particular, we establish:
1. **Euler sinc product and sequence truncation**: pairing factors `Complex.nonharmonicPairFactor`,
   the canonical product `Complex.nonharmonicProd`, the truncated sequence `Complex.truncSeq`,
   Euler's product formula `Complex.tprod_one_sub_sq_div_eq_sinc`, its finite-tail splitting
   `Complex.sinc_pi_mul_eq_prod_mul_tprod`, and the integer specialization
   `Complex.nonharmonicProd_intCast`.
2. **Uniform tail bounds, entireness, simple zeros, and truncation limits**: the uniform-in-$t$
   $O(n^{-2})$ pair-factor bound `Complex.norm_nonharmonicPairFactor_sub_one_le`, local uniform
   convergence on $\mathbb{C}$, entireness `Complex.differentiable_nonharmonicProd`, zero locus
   vanishing `Complex.nonharmonicProd_apply_eq_zero`, locally uniform convergence of the truncated
   products and their derivatives (`Complex.tendstoLocallyUniformlyOn_nonharmonicProd_truncSeq`,
   `Complex.tendstoLocallyUniformlyOn_deriv_nonharmonicProd_truncSeq`), and simplicity of zeros
   under injectivity (`Complex.deriv_nonharmonicProd_ne_zero`).
3. **Finite truncation `dslope` sinc expansion and real-axis symmetry**: Lagrange polynomial
   interpolation at $-l, \dots, l$ giving the exact finite sinc representation
   `Complex.dslope_nonharmonicProd_truncSeq_eq_sum_sinc`, pointwise convergence
   `Complex.tendsto_dslope_nonharmonicProd_truncSeq_div` of normalized divided differences as
   $l \to \infty$, and reality on $\mathbb{R}$ for real node sequences
   (`Complex.nonharmonicProd_ofReal_im`, `Complex.deriv_nonharmonicProd_ofReal`).
4. **Positive and sharpness witnesses**: exact evaluation for single-origin shifts
   `Complex.nonharmonicProd_single_shift` and a double-zero collision witness
   `Complex.deriv_nonharmonicProd_collision_eq_zero` showing sharpness of injectivity.

## Main declarations

* `Complex.nonharmonicPairFactor`, `Complex.nonharmonicPairFactor_def`,
  `Complex.nonharmonicPairFactor_apply`, `Complex.nonharmonicPairFactor_eq_one_sub_sq_div`
* `Complex.nonharmonicProd`, `Complex.nonharmonicProd_def`, `Complex.nonharmonicProd_apply`
* `Complex.truncSeq`, `Complex.truncSeq_def`, `Complex.truncSeq_apply_le`,
  `Complex.truncSeq_apply_gt`, `Complex.truncSeq_ne_zero`,
  `Complex.norm_truncSeq_sub_intCast_le`
* `Complex.tprod_one_sub_sq_div_eq_sinc`, `Complex.multipliable_one_sub_sq_div`,
  `Complex.sinc_pi_mul_eq_prod_mul_tprod`, `Complex.nonharmonicProd_intCast`
* `Complex.norm_nonharmonicPairFactor_sub_one_le`, `Complex.multipliable_nonharmonicPairFactor`,
  `Complex.hasProdLocallyUniformlyOn_nonharmonicPairFactor`,
  `Complex.differentiable_nonharmonicProd`, `Complex.continuous_nonharmonicProd`,
  `Complex.analyticAt_nonharmonicProd`, `Complex.nonharmonicProd_apply_eq_zero`,
  `Complex.tendstoLocallyUniformlyOn_nonharmonicProd_truncSeq`,
  `Complex.tendstoLocallyUniformlyOn_deriv_nonharmonicProd_truncSeq`,
  `Complex.deriv_nonharmonicProd_ne_zero`
* `Complex.dslope_nonharmonicProd_truncSeq_eq_sum_sinc`,
  `Complex.tendsto_dslope_nonharmonicProd_truncSeq_div`,
  `Complex.nonharmonicProd_ofReal_im`, `Complex.deriv_nonharmonicProd_ofReal_im`,
  `Complex.deriv_nonharmonicProd_ofReal`
* `Complex.nonharmonicProd_single_shift`, `Complex.deriv_nonharmonicProd_collision_eq_zero`,
  `Complex.exists_collision_deriv_nonharmonicProd_eq_zero`

## References

* Benjamin Aaron Bailey, *Sampling and Recovery of Multidimensional Bandlimited Functions via
  Frames*, arXiv:1009.2043 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section
noncomputable section

open Filter Polynomial Set Topology
open scoped Real

namespace Complex

/-! ### 1. Euler sinc product and sequence truncation -/

section Definitions

/-- The `n`-th paired linear factor `(1 - z / t n) * (1 - z / t (-n))` of the nonharmonic
infinite product for `n : ℕ+`. -/
def nonharmonicPairFactor (t : ℤ → ℂ) (n : ℕ+) (z : ℂ) : ℂ :=
  (1 - z / t n) * (1 - z / t (-n))

/-- Definitional unfolding of `Complex.nonharmonicPairFactor`. -/
theorem nonharmonicPairFactor_def (t : ℤ → ℂ) (n : ℕ+) :
    nonharmonicPairFactor t n = fun z ↦ (1 - z / t n) * (1 - z / t (-n)) := rfl

/-- Pointwise evaluation formula for `Complex.nonharmonicPairFactor`. -/
@[simp, grind =]
theorem nonharmonicPairFactor_apply (t : ℤ → ℂ) (n : ℕ+) (z : ℂ) :
    nonharmonicPairFactor t n z = (1 - z / t n) * (1 - z / t (-n)) := rfl

/-- When `t n = n` and `t (-n) = -n`, `nonharmonicPairFactor t n z` simplifies to
`1 - z ^ 2 / (n : ℂ) ^ 2`. -/
theorem nonharmonicPairFactor_eq_one_sub_sq_div {t : ℤ → ℂ} {n : ℕ+}
    (hp : t n = (n : ℂ)) (hm : t (-n) = -(n : ℂ)) (z : ℂ) :
    nonharmonicPairFactor t n z = 1 - z ^ 2 / (n : ℂ) ^ 2 := by
  rw [nonharmonicPairFactor_apply, hp, hm, div_neg, sub_neg_eq_add]
  ring

/-- The canonical nonharmonic infinite product
`(z - t 0) * ∏' n : ℕ+, (1 - z / t n) * (1 - z / t (-n))`. -/
def nonharmonicProd (t : ℤ → ℂ) (z : ℂ) : ℂ :=
  (z - t 0) * ∏' n : ℕ+, nonharmonicPairFactor t n z

/-- Definitional unfolding of `Complex.nonharmonicProd`. -/
theorem nonharmonicProd_def (t : ℤ → ℂ) :
    nonharmonicProd t = fun z ↦ (z - t 0) * ∏' n : ℕ+, nonharmonicPairFactor t n z := rfl

/-- Pointwise evaluation formula for `Complex.nonharmonicProd`. -/
@[simp, grind =]
theorem nonharmonicProd_apply (t : ℤ → ℂ) (z : ℂ) :
    nonharmonicProd t z = (z - t 0) * ∏' n : ℕ+, nonharmonicPairFactor t n z := rfl

/-- Finite truncation of a sequence `t : ℤ → ℂ` at level `l : ℕ`, replacing entries with
`n.natAbs > l` by the exact integer `(n : ℂ)`. -/
def truncSeq (t : ℤ → ℂ) (l : ℕ) (n : ℤ) : ℂ :=
  if n.natAbs ≤ l then t n else (n : ℂ)

/-- Definitional unfolding of `Complex.truncSeq`. -/
theorem truncSeq_def (t : ℤ → ℂ) (l : ℕ) :
    truncSeq t l = fun n ↦ if n.natAbs ≤ l then t n else (n : ℂ) := rfl

/-- On indices `n` with `n.natAbs ≤ l`, `truncSeq t l n` agrees with `t n`. -/
@[simp, grind =]
theorem truncSeq_apply_le {t : ℤ → ℂ} {l : ℕ} {n : ℤ} (hn : n.natAbs ≤ l) :
    truncSeq t l n = t n := by
  simp [truncSeq_def, hn]

/-- On indices `n` with `l < n.natAbs`, `truncSeq t l n` equals `(n : ℂ)`. -/
@[simp, grind =]
theorem truncSeq_apply_gt {t : ℤ → ℂ} {l : ℕ} {n : ℤ} (hn : l < n.natAbs) :
    truncSeq t l n = (n : ℂ) := by
  simp [truncSeq_def, not_le.mpr hn]

/-- Truncation preserves nonvanishing on nonzero indices. -/
theorem truncSeq_ne_zero {t : ℤ → ℂ} (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (l : ℕ) (n : ℤ)
    (hn : n ≠ 0) : truncSeq t l n ≠ 0 := by
  rcases le_or_gt n.natAbs l with hle | hgt
  · rw [truncSeq_apply_le hle]
    exact ht0 n hn
  · rw [truncSeq_apply_gt hgt]
    exact Int.cast_ne_zero.mpr hn

/-- Truncation preserves any uniform perturbation bound `‖t n - n‖ ≤ M`. -/
theorem norm_truncSeq_sub_intCast_le {t : ℤ → ℂ} {M : ℝ} (htbd : ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    (l : ℕ) (n : ℤ) : ‖truncSeq t l n - (n : ℂ)‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (htbd 0)
  rcases le_or_gt n.natAbs l with hle | hgt
  · rw [truncSeq_apply_le hle]
    exact htbd n
  · rw [truncSeq_apply_gt hgt, sub_self, norm_zero]
    exact hM

end Definitions

section EulerSincProduct

private lemma one_add_sineTerm_eq (z : ℂ) (i : ℕ) :
    1 + sineTerm z i = 1 - z ^ 2 / ((i : ℂ) + 1) ^ 2 := by
  simp [sineTerm, neg_div, sub_eq_add_neg]

/-- Euler's infinite product formula for `PaperLib.Complex.sinc`:
`∏' i : ℕ, (1 - z ^ 2 / ((i : ℂ) + 1) ^ 2) = PaperLib.Complex.sinc (Real.pi * z)`. -/
theorem tprod_one_sub_sq_div_eq_sinc (z : ℂ) :
    ∏' i : ℕ, (1 - z ^ 2 / ((i : ℂ) + 1) ^ 2) = PaperLib.Complex.sinc (Real.pi * z) := by
  by_cases hz : z = 0
  · subst hz
    simp [PaperLib.Complex.sinc_zero]
  · have hpi_z : (Real.pi : ℂ) * z ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hz
    rw [PaperLib.Complex.sinc_of_ne_zero hpi_z, ← euler_sineTerm_tprod hz]
    exact tprod_congr fun i ↦ (one_add_sineTerm_eq z i).symm

/-- For every `z : ℂ`, the Euler sinc factors `1 - z ^ 2 / ((i : ℂ) + 1) ^ 2` are multipliable. -/
theorem multipliable_one_sub_sq_div (z : ℂ) :
    Multipliable fun i : ℕ ↦ (1 - z ^ 2 / ((i : ℂ) + 1) ^ 2) :=
  (multipliable_sineTerm z).congr fun i ↦ one_add_sineTerm_eq z i

/-- Finite-tail splitting of Euler's product for `PaperLib.Complex.sinc (Real.pi * z)`
at cutoff `l : ℕ`. -/
theorem sinc_pi_mul_eq_prod_mul_tprod (z : ℂ) (l : ℕ) :
    PaperLib.Complex.sinc (Real.pi * z) =
      (∏ k ∈ Finset.Icc 1 l, (1 - z ^ 2 / (k : ℂ) ^ 2)) *
        ∏' n : ℕ, (1 - z ^ 2 / ((n + l + 1 : ℕ) : ℂ) ^ 2) := by
  have hsum_full : Summable (fun i : ℕ ↦ -z ^ 2 / ((i : ℂ) + 1) ^ 2) := by
    have hnat : Summable (fun i : ℕ ↦ ‖z‖ ^ 2 / ((i : ℝ) + 1) ^ 2) := by
      have h1 := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      simpa [div_eq_mul_inv] using h1.mul_left (‖z‖ ^ 2)
    refine Summable.of_norm (hnat.congr fun i ↦ ?_)
    rw [norm_div, norm_neg, norm_pow, norm_pow,
      show ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast
    rfl
  have htail_mul : Multipliable (fun n : ℕ ↦ 1 - z ^ 2 / (((n + l : ℕ) : ℂ) + 1) ^ 2) := by
    have hs : Summable (fun n : ℕ ↦ -z ^ 2 / (((n + l : ℕ) : ℂ) + 1) ^ 2) := by
      simpa using (summable_nat_add_iff l).mpr hsum_full
    have hm := Complex.multipliable_one_add_of_summable hs
    refine hm.congr fun n ↦ ?_
    ring
  have hsplit := Multipliable.prod_mul_tprod_nat_mul'
    (f := fun i : ℕ ↦ 1 - z ^ 2 / ((i : ℂ) + 1) ^ 2) (k := l) htail_mul
  rw [tprod_one_sub_sq_div_eq_sinc] at hsplit
  have hpref : (∏ i ∈ Finset.range l, (1 - z ^ 2 / ((i : ℂ) + 1) ^ 2)) =
      ∏ k ∈ Finset.Icc 1 l, (1 - z ^ 2 / (k : ℂ) ^ 2) := by
    refine Finset.prod_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ?_) (fun i _ ↦ ?_)
    · rw [Finset.mem_range] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · push_cast
      rfl
  have htail : (∏' n : ℕ, (1 - z ^ 2 / (((n + l : ℕ) : ℂ) + 1) ^ 2)) =
      ∏' n : ℕ, (1 - z ^ 2 / ((n + l + 1 : ℕ) : ℂ) ^ 2) := by
    refine tprod_congr fun n ↦ ?_
    push_cast
    ring_nf
  rw [← hsplit, hpref, htail]

/-- On the unperturbed integers `n ↦ (n : ℂ)`, `Complex.nonharmonicProd` equals
`z * PaperLib.Complex.sinc (Real.pi * z)`. -/
theorem nonharmonicProd_intCast (z : ℂ) :
    nonharmonicProd (fun n : ℤ ↦ (n : ℂ)) z = z * PaperLib.Complex.sinc (Real.pi * z) := by
  rw [nonharmonicProd_apply, Int.cast_zero, sub_zero]
  congr 1
  have hfac : (fun n : ℕ+ ↦ nonharmonicPairFactor (fun m : ℤ ↦ (m : ℂ)) n z) =
      fun n : ℕ+ ↦ 1 - z ^ 2 / (n : ℂ) ^ 2 := by
    ext n
    exact nonharmonicPairFactor_eq_one_sub_sq_div rfl (by push_cast; rfl) z
  rw [hfac, tprod_pnat_eq_tprod_succ (f := fun i : ℕ ↦ 1 - z ^ 2 / (i : ℂ) ^ 2),
    ← tprod_one_sub_sq_div_eq_sinc]
  refine tprod_congr fun i ↦ ?_
  push_cast
  rfl

end EulerSincProduct

/-! ### 2. Convergence, entireness, simple zeros, and truncation limits -/

section ConvergenceAndLimits

private lemma summable_pnat_one_div_sq :
    Summable fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective PNat.coe_injective

private lemma succPNat_coe_int (k : ℕ) : ((k.succPNat : ℕ+) : ℤ) = (k + 1 : ℤ) := by
  simp

private lemma neg_succPNat_coe_int (k : ℕ) : (-((k.succPNat : ℕ+) : ℤ)) = -(k + 1 : ℤ) := by
  simp

/-- Uniform $O(n^{-2})$ pair-factor bound: for `max 1 (Nat.ceil (2 * M) + 1) ≤ (n : ℕ)`,
`‖nonharmonicPairFactor t n z - 1‖ ≤ 4 * (‖z‖ ^ 2 + 2 * M * ‖z‖) / (n : ℝ) ^ 2`. -/
theorem norm_nonharmonicPairFactor_sub_one_le {t : ℤ → ℂ} {M : ℝ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    {n : ℕ+} (hn : max 1 (Nat.ceil (2 * M) + 1) ≤ (n : ℕ)) (z : ℂ) :
    ‖nonharmonicPairFactor t n z - 1‖ ≤ 4 * (‖z‖ ^ 2 + 2 * M * ‖z‖) / (n : ℝ) ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (htbd 0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hn_ge : 2 * M ≤ (n : ℝ) := by
    have h1 : 2 * M ≤ (Nat.ceil (2 * M) : ℝ) := Nat.le_ceil (2 * M)
    have h2 : (Nat.ceil (2 * M) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le ((le_max_right _ _).trans hn)
    exact h1.trans h2
  have hp0 : t n ≠ 0 := ht0 (n : ℤ) (Int.natCast_ne_zero.mpr n.ne_zero)
  have hm0 : t (-n) ≠ 0 := ht0 (-(n : ℤ)) (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr n.ne_zero))
  have hid : nonharmonicPairFactor t n z - 1 =
      (z ^ 2 - z * (t n + t (-n))) / (t n * t (-n)) := by
    rw [nonharmonicPairFactor_apply]
    field_simp [hp0, hm0]
    ring
  have hsum_bd : ‖t n + t (-n)‖ ≤ 2 * M := by
    have heq : t n + t (-n) = (t n - ((n : ℤ) : ℂ)) + (t (-n) - ((-(n : ℤ) : ℤ) : ℂ)) := by
      push_cast
      ring
    rw [heq]
    calc ‖(t n - ((n : ℤ) : ℂ)) + (t (-n) - ((-(n : ℤ) : ℤ) : ℂ))‖
        ≤ ‖t n - ((n : ℤ) : ℂ)‖ + ‖t (-n) - ((-(n : ℤ) : ℤ) : ℂ)‖ := norm_add_le _ _
      _ ≤ M + M := add_le_add (htbd (n : ℤ)) (htbd (-(n : ℤ)))
      _ = 2 * M := by ring
  have hnum_bd : ‖z ^ 2 - z * (t n + t (-n))‖ ≤ ‖z‖ ^ 2 + 2 * M * ‖z‖ := by
    calc ‖z ^ 2 - z * (t n + t (-n))‖
        ≤ ‖z ^ 2‖ + ‖z * (t n + t (-n))‖ := norm_sub_le _ _
      _ = ‖z‖ ^ 2 + ‖z‖ * ‖t n + t (-n)‖ := by rw [norm_pow, norm_mul]
      _ ≤ ‖z‖ ^ 2 + ‖z‖ * (2 * M) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hsum_bd (norm_nonneg _)) _
      _ = ‖z‖ ^ 2 + 2 * M * ‖z‖ := by ring
  have hlow_p : (n : ℝ) / 2 ≤ ‖t n‖ := by
    have htri := norm_sub_norm_le ((n : ℤ) : ℂ) (t n)
    rw [norm_sub_rev, show ‖((n : ℤ) : ℂ)‖ = (n : ℝ) by simp] at htri
    linarith [htbd (n : ℤ)]
  have hlow_m : (n : ℝ) / 2 ≤ ‖t (-n)‖ := by
    have htri := norm_sub_norm_le ((-(n : ℤ) : ℤ) : ℂ) (t (-n))
    rw [norm_sub_rev, show ‖((-(n : ℤ) : ℤ) : ℂ)‖ = (n : ℝ) by simp] at htri
    linarith [htbd (-(n : ℤ))]
  have hden_bd : (n : ℝ) ^ 2 / 4 ≤ ‖t n * t (-n)‖ := by
    rw [norm_mul]
    calc (n : ℝ) ^ 2 / 4 = ((n : ℝ) / 2) * ((n : ℝ) / 2) := by ring
      _ ≤ ‖t n‖ * ‖t (-n)‖ := mul_le_mul hlow_p hlow_m (by positivity) (norm_nonneg _)
  rw [hid, norm_div]
  calc ‖z ^ 2 - z * (t n + t (-n))‖ / ‖t n * t (-n)‖
      ≤ (‖z‖ ^ 2 + 2 * M * ‖z‖) / ((n : ℝ) ^ 2 / 4) :=
        div_le_div₀ (by positivity) hnum_bd (by positivity) hden_bd
    _ = 4 * (‖z‖ ^ 2 + 2 * M * ‖z‖) / (n : ℝ) ^ 2 := by ring

private lemma norm_nonharmonicPairFactor_sub_one_le_of_le {t : ℤ → ℂ} {M R : ℝ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    {n : ℕ+} (hn : max 1 (Nat.ceil (2 * M) + 1) ≤ (n : ℕ)) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖nonharmonicPairFactor t n z - 1‖ ≤ 4 * (R ^ 2 + 2 * M * R) / (n : ℝ) ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (htbd 0)
  exact (norm_nonharmonicPairFactor_sub_one_le ht0 htbd hn z).trans (by gcongr)

private lemma hasProdUniformlyOn_one_add_of_tail_bound {f : ℕ+ → ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hcts : ∀ n : ℕ+, ContinuousOn (f n) K)
    (hbd : ∃ N : ℕ, ∃ C : ℝ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ z ∈ K, ‖f n z - 1‖ ≤ C / (n : ℝ) ^ 2) :
    HasProdUniformlyOn f (fun z ↦ ∏' n : ℕ+, f n z) K := by
  obtain ⟨N, C, hNC⟩ := hbd
  let u : ℕ+ → ℝ := fun n ↦ C / (n : ℝ) ^ 2
  have hu : Summable u := by
    simpa [u, div_eq_mul_inv] using summable_pnat_one_div_sq.mul_left C
  have hfin : {n : ℕ+ | (n : ℕ) < N}.Finite := by
    refine ((Finset.range N).finite_toSet.preimage PNat.coe_injective.injOn).subset ?_
    intro n hn
    simpa [Finset.mem_range] using hn
  have hev : ∀ᶠ n : ℕ+ in cofinite, ∀ z ∈ K, ‖f n z - 1‖ ≤ u n := by
    rw [Filter.eventually_cofinite]
    refine hfin.subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq]
    by_contra hnot
    exact hn (hNC n (not_lt.mp hnot))
  have hprod :=
    Summable.hasProdUniformlyOn_one_add hK hu hev fun n ↦ (hcts n).sub continuousOn_const
  have h1 : (fun n z ↦ 1 + (f n z - 1)) = f := by ext n z; ring
  have h2 : (fun z ↦ ∏' n : ℕ+, (1 + (f n z - 1))) = fun z ↦ ∏' n : ℕ+, f n z := by
    ext z; exact tprod_congr fun n ↦ by ring
  rwa [h1, h2] at hprod

private lemma hasProdLocallyUniformlyOn_one_add_of_tail_bound {f : ℕ+ → ℂ → ℂ}
    (hcts : ∀ n : ℕ+, Continuous (f n))
    (hbd : ∀ R : ℝ, 0 ≤ R →
      ∃ N : ℕ, ∃ C : ℝ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ z : ℂ, ‖z‖ ≤ R → ‖f n z - 1‖ ≤ C / (n : ℝ) ^ 2) :
    HasProdLocallyUniformlyOn f (fun z ↦ ∏' n : ℕ+, f n z) Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hKR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦ by
    have hz0 : dist z 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hz)
    rw [dist_zero_right] at hz0
    exact hz0.trans (le_max_left R₀ 0)
  obtain ⟨N, C, hNC⟩ := hbd R (le_max_right R₀ 0)
  exact hasProdUniformlyOn_one_add_of_tail_bound hK (fun n ↦ (hcts n).continuousOn)
    ⟨N, C, fun n hn z hz ↦ hNC n hn z (hKR z hz)⟩

private lemma differentiable_tprod_of_tail_bound {f : ℕ+ → ℂ → ℂ}
    (hdiff : ∀ n : ℕ+, Differentiable ℂ (f n))
    (hbd : ∀ R : ℝ, 0 ≤ R →
      ∃ N : ℕ, ∃ C : ℝ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ z : ℂ, ‖z‖ ≤ R → ‖f n z - 1‖ ≤ C / (n : ℝ) ^ 2) :
    Differentiable ℂ (fun z ↦ ∏' n : ℕ+, f n z) := by
  rw [← differentiableOn_univ]
  have hloc := hasProdLocallyUniformlyOn_one_add_of_tail_bound
    (fun n ↦ (hdiff n).continuous) hbd
  refine hloc.differentiableOn (Eventually.of_forall fun s ↦ ?_) isOpen_univ
  exact (Differentiable.fun_finsetProd fun n _ ↦ hdiff n).differentiableOn

private lemma continuous_nonharmonicPairFactor (t : ℤ → ℂ) (n : ℕ+) :
    Continuous (nonharmonicPairFactor t n) := by
  rw [nonharmonicPairFactor_def]
  fun_prop

private lemma differentiable_nonharmonicPairFactor (t : ℤ → ℂ) (n : ℕ+) :
    Differentiable ℂ (nonharmonicPairFactor t n) := by
  rw [nonharmonicPairFactor_def]
  fun_prop

/-- Under nonvanishing away from `0` and bounded integer perturbation, the pairing factors
converge locally uniformly on `ℂ` to `∏' n : ℕ+, nonharmonicPairFactor t n z`. -/
theorem hasProdLocallyUniformlyOn_nonharmonicPairFactor {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M) :
    HasProdLocallyUniformlyOn (fun n : ℕ+ ↦ nonharmonicPairFactor t n)
      (fun z ↦ ∏' n : ℕ+, nonharmonicPairFactor t n z) Set.univ := by
  obtain ⟨M, hM⟩ := htbd
  refine hasProdLocallyUniformlyOn_one_add_of_tail_bound
    (continuous_nonharmonicPairFactor t) fun R _ ↦ ?_
  exact ⟨max 1 (Nat.ceil (2 * M) + 1), 4 * (R ^ 2 + 2 * M * R),
    fun n hn z hz ↦ norm_nonharmonicPairFactor_sub_one_le_of_le ht0 hM hn hz⟩

/-- Under nonvanishing away from `0` and bounded integer perturbation, the pairing factors
`nonharmonicPairFactor t n z` are multipliable for every `z : ℂ`. -/
theorem multipliable_nonharmonicPairFactor {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    (z : ℂ) :
    Multipliable (fun n : ℕ+ ↦ nonharmonicPairFactor t n z) :=
  ((hasProdLocallyUniformlyOn_nonharmonicPairFactor ht0 htbd).hasProd
    (Set.mem_univ z)).multipliable

/-- Under nonvanishing away from `0` and bounded integer perturbation, `Complex.nonharmonicProd t`
is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_nonharmonicProd {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M) :
    Differentiable ℂ (nonharmonicProd t) := by
  obtain ⟨M, hM⟩ := htbd
  have hprod : Differentiable ℂ (fun z ↦ ∏' n : ℕ+, nonharmonicPairFactor t n z) := by
    refine differentiable_tprod_of_tail_bound (differentiable_nonharmonicPairFactor t) fun R _ ↦ ?_
    exact ⟨max 1 (Nat.ceil (2 * M) + 1), 4 * (R ^ 2 + 2 * M * R),
      fun n hn z hz ↦ norm_nonharmonicPairFactor_sub_one_le_of_le ht0 hM hn hz⟩
  rw [nonharmonicProd_def]
  exact (differentiable_id.sub_const (t 0)).mul hprod

/-- Under nonvanishing away from `0` and bounded integer perturbation, `Complex.nonharmonicProd t`
is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_nonharmonicProd {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M) :
    Continuous (nonharmonicProd t) :=
  (differentiable_nonharmonicProd ht0 htbd).continuous

/-- Under nonvanishing away from `0` and bounded integer perturbation, `Complex.nonharmonicProd t`
is complex analytic at every point `z : ℂ`. -/
@[fun_prop]
theorem analyticAt_nonharmonicProd {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    (z : ℂ) : AnalyticAt ℂ (nonharmonicProd t) z :=
  (analyticOnNhd_univ_iff_differentiable.mpr (differentiable_nonharmonicProd ht0 htbd))
    z (Set.mem_univ z)

/-- Every node `t m` (`m : ℤ`) is a zero of `Complex.nonharmonicProd t`. -/
theorem nonharmonicProd_apply_eq_zero {t : ℤ → ℂ} (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (m : ℤ) :
    nonharmonicProd t (t m) = 0 := by
  rw [nonharmonicProd_apply]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · let n : ℕ+ := ⟨(-m).toNat, by omega⟩
    have hn_eq : -(n : ℤ) = m := by
      change -(((-m).toNat : ℕ) : ℤ) = m
      omega
    have hfac0 : nonharmonicPairFactor t n (t m) = 0 := by
      rw [nonharmonicPairFactor_apply, hn_eq, div_self (ht0 m hm.ne), sub_self, mul_zero]
    rw [tprod_of_exists_eq_zero ⟨n, hfac0⟩, mul_zero]
  · rw [sub_self, zero_mul]
  · let n : ℕ+ := ⟨m.toNat, by omega⟩
    have hn_eq : (n : ℤ) = m := by
      change ((m.toNat : ℕ) : ℤ) = m
      omega
    have hfac0 : nonharmonicPairFactor t n (t m) = 0 := by
      rw [nonharmonicPairFactor_apply, hn_eq, div_self (ht0 m hm.ne'), sub_self, zero_mul]
    rw [tprod_of_exists_eq_zero ⟨n, hfac0⟩, mul_zero]

private lemma summable_norm_nonharmonicPairFactor_sub_one {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    (z : ℂ) :
    Summable (fun n : ℕ+ ↦ ‖nonharmonicPairFactor t n z - 1‖) := by
  obtain ⟨M, hM⟩ := htbd
  let N₀ : ℕ := max 1 (Nat.ceil (2 * M) + 1)
  let C : ℝ := 4 * (‖z‖ ^ 2 + 2 * M * ‖z‖)
  have hfin : {n : ℕ+ | (n : ℕ) < N₀}.Finite := by
    refine ((Finset.range N₀).finite_toSet.preimage PNat.coe_injective.injOn).subset ?_
    intro n hn
    simpa [Finset.mem_range] using hn
  refine (summable_pnat_one_div_sq.mul_left C).of_norm_bounded_eventually ?_
  rw [Filter.eventually_cofinite]
  refine hfin.subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq]
  by_contra hnot
  have hbd := norm_nonharmonicPairFactor_sub_one_le ht0 hM (not_lt.mp hnot) z
  simp only [Real.norm_eq_abs, abs_norm, mul_one_div] at hn
  exact hn hbd

private lemma multipliable_nonharmonicPairFactor_tail {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    (z : ℂ) (N : ℕ) :
    Multipliable (fun k : ℕ ↦ nonharmonicPairFactor t (k + N).succPNat z) := by
  have hsum : Summable (fun k : ℕ ↦ ‖nonharmonicPairFactor t (k + N).succPNat z - 1‖) := by
    have h1 := Equiv.pnatEquivNat.symm.summable_iff.mpr
      (summable_norm_nonharmonicPairFactor_sub_one ht0 htbd z)
    exact (summable_nat_add_iff N).mpr h1
  have hm := Complex.multipliable_one_add_of_summable (Summable.of_norm hsum)
  refine hm.congr fun k ↦ ?_
  ring

private lemma tprod_nonharmonicPairFactor_split {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    (z : ℂ) (N : ℕ) :
    ∏' n : ℕ+, nonharmonicPairFactor t n z =
      (∏ k ∈ Finset.range N, nonharmonicPairFactor t k.succPNat z) *
        ∏' k : ℕ, nonharmonicPairFactor t (k + N).succPNat z := by
  have htail := multipliable_nonharmonicPairFactor_tail ht0 htbd z N
  have hsplit := (Multipliable.prod_mul_tprod_nat_mul'
    (f := fun k : ℕ ↦ nonharmonicPairFactor t k.succPNat z) (k := N) htail).symm
  have heq : ∏' n : ℕ+, nonharmonicPairFactor t n z =
      ∏' k : ℕ, nonharmonicPairFactor t k.succPNat z :=
    (Equiv.pnatEquivNat.symm.tprod_eq (fun n : ℕ+ ↦ nonharmonicPairFactor t n z)).symm
  rw [heq, hsplit]

private lemma norm_tprod_tail_sub_one_le {s : ℤ → ℂ} {M R : ℝ}
    (hs0 : ∀ n : ℤ, n ≠ 0 → s n ≠ 0) (hsbd : ∀ n : ℤ, ‖s n - (n : ℂ)‖ ≤ M)
    {N : ℕ} (hN : max 1 (Nat.ceil (2 * M) + 1) ≤ N) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(∏' k : ℕ, nonharmonicPairFactor s (k + N).succPNat z) - 1‖ ≤
      Real.exp (∑' k : ℕ, 4 * (R ^ 2 + 2 * M * R) / ((k + N + 1 : ℕ) : ℝ) ^ 2) - 1 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hsbd 0)
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  let C : ℝ := 4 * (R ^ 2 + 2 * M * R)
  have hC : 0 ≤ C := by positivity
  let f : ℕ → ℂ := fun k ↦ nonharmonicPairFactor s (k + N).succPNat z - 1
  have hmul := multipliable_nonharmonicPairFactor_tail hs0 ⟨M, hsbd⟩ z N
  have hterm : ∀ k : ℕ, ‖f k‖ ≤ C / ((k + N + 1 : ℕ) : ℝ) ^ 2 := fun k ↦ by
    have hk_le : max 1 (Nat.ceil (2 * M) + 1) ≤ ((k + N).succPNat : ℕ) := by
      rw [Nat.succPNat_coe]; exact hN.trans (by omega)
    simpa [f, Nat.succPNat_coe] using norm_nonharmonicPairFactor_sub_one_le_of_le hs0 hsbd hk_le hz
  have hsum : Summable (fun k : ℕ ↦ C / ((k + N + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : Summable (fun k : ℕ ↦ C / (k : ℝ) ^ 2) := by
      simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C
    refine ((summable_nat_add_iff (N + 1)).mpr h1).congr fun k ↦ ?_
    push_cast
    ring_nf
  have hfin : ∀ K : ℕ,
      ‖(∏ k ∈ Finset.range K, (1 + f k)) - 1‖ ≤
        Real.exp (∑' k : ℕ, C / ((k + N + 1 : ℕ) : ℝ) ^ 2) - 1 := fun K ↦ by
    calc ‖(∏ k ∈ Finset.range K, (1 + f k)) - 1‖
        ≤ Real.exp (∑ k ∈ Finset.range K, ‖f k‖) - 1 :=
          Finset.norm_prod_one_add_sub_one_le (Finset.range K) f
      _ ≤ Real.exp (∑ k ∈ Finset.range K, C / ((k + N + 1 : ℕ) : ℝ) ^ 2) - 1 := by
          gcongr with k _; exact hterm k
      _ ≤ Real.exp (∑' k : ℕ, C / ((k + N + 1 : ℕ) : ℝ) ^ 2) - 1 := by
          gcongr; exact hsum.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity
  have h1f : (fun k : ℕ ↦ 1 + f k) = fun k : ℕ ↦ nonharmonicPairFactor s (k + N).succPNat z := by
    ext k; simp [f]
  have htend : Tendsto (fun K : ℕ ↦ ‖(∏ k ∈ Finset.range K, (1 + f k)) - 1‖) atTop
      (𝓝 ‖(∏' k : ℕ, (1 + f k)) - 1‖) := by
    rw [h1f]
    exact ((continuous_norm.comp (continuous_id.sub continuous_const)).tendsto _).comp
      hmul.hasProd.tendsto_prod_nat
  have hle := le_of_tendsto htend (Eventually.of_forall hfin)
  rwa [h1f] at hle

/-- As the truncation cutoff `l → ∞`, `Complex.nonharmonicProd (truncSeq t l)` converges locally
uniformly on `ℂ` to `Complex.nonharmonicProd t`. -/
theorem tendstoLocallyUniformlyOn_nonharmonicProd_truncSeq {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M) :
    TendstoLocallyUniformlyOn (fun l z ↦ nonharmonicProd (truncSeq t l) z)
      (nonharmonicProd t) atTop Set.univ := by
  obtain ⟨M, hM⟩ := htbd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right R₀ 0
  have hKR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦ by
    have hz0 : dist z 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hz)
    rw [dist_zero_right] at hz0
    exact hz0.trans (le_max_left R₀ 0)
  let N₀ : ℕ := max 1 (Nat.ceil (2 * M) + 1)
  let C : ℝ := 4 * (R ^ 2 + 2 * M * R)
  have hC0 : 0 ≤ C := by positivity
  let u : ℕ → ℝ := fun k ↦ C / ((k + 1 : ℕ) : ℝ) ^ 2
  have hu : Summable u := by
    have h1 : Summable (fun k : ℕ ↦ C / (k : ℝ) ^ 2) := by
      simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C
    simpa [u] using (summable_nat_add_iff 1).mpr h1
  let B₀ : ℝ := ∏ k ∈ Finset.range N₀,
    ((1 + R / ‖t (k + 1 : ℤ)‖) * (1 + R / ‖t (-(k + 1 : ℤ))‖))
  have hB₀ : 0 ≤ B₀ := Finset.prod_nonneg fun k _ ↦ by positivity
  let B : ℝ := (R + ‖t 0‖ + 1) * (B₀ * Real.exp (∑' k : ℕ, u k) + 1)
  have hB_pos : 0 < B := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail_zero : Tendsto (fun N : ℕ ↦ Real.exp (∑' k : ℕ, u (k + N)) - 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ Real.exp (∑' k : ℕ, u (k + N)) - 1) atTop (𝓝 (Real.exp 0 - 1)) :=
      (Real.continuous_exp.tendsto 0 |>.sub_const 1).comp (tendsto_sum_nat_add u)
    simpa using h1
  obtain ⟨N₁, hN₁⟩ :=
    (htail_zero.eventually (gt_mem_nhds (show 0 < ε / (2 * B) by
      positivity))).exists_forall_of_atTop
  let N : ℕ := max N₀ N₁
  have hN_ge0 : N₀ ≤ N := le_max_left N₀ N₁
  have htail_lt : Real.exp (∑' k : ℕ, u (k + N)) - 1 < ε / (2 * B) := hN₁ N (le_max_right N₀ N₁)
  rw [eventually_atTop]
  refine ⟨N, fun l hl z hz ↦ ?_⟩
  have hzR : ‖z‖ ≤ R := hKR z hz
  have htrunc0 := truncSeq_ne_zero ht0 l
  have htrunc_bd := norm_truncSeq_sub_intCast_le hM l
  have hsplit_t := tprod_nonharmonicPairFactor_split ht0 ⟨M, hM⟩ z N
  have hsplit_l := tprod_nonharmonicPairFactor_split htrunc0 ⟨M, htrunc_bd⟩ z N
  let P_N : ℂ := ∏ k ∈ Finset.range N, nonharmonicPairFactor t k.succPNat z
  let T_N : ℂ := ∏' k : ℕ, nonharmonicPairFactor t (k + N).succPNat z
  let T_lN : ℂ := ∏' k : ℕ, nonharmonicPairFactor (truncSeq t l) (k + N).succPNat z
  have hpref_eq : (∏ k ∈ Finset.range N,
      nonharmonicPairFactor (truncSeq t l) k.succPNat z) = P_N := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkN : k + 1 ≤ l := Nat.succ_le_of_lt ((Finset.mem_range.mp hk).trans_le hl)
    have hp_abs : ((k.succPNat : ℕ+) : ℤ).natAbs ≤ l := by
      rw [succPNat_coe_int]; omega
    have hm_abs : (-((k.succPNat : ℕ+) : ℤ)).natAbs ≤ l := by
      rw [neg_succPNat_coe_int]; omega
    rw [nonharmonicPairFactor_apply, nonharmonicPairFactor_apply,
      truncSeq_apply_le hp_abs, truncSeq_apply_le hm_abs]
  have hP_bd : ‖P_N‖ ≤ B₀ * Real.exp (∑' k : ℕ, u k) := by
    dsimp only [P_N]
    rw [← Finset.prod_range_mul_prod_Ico _ hN_ge0, norm_mul]
    have hlow : ‖∏ k ∈ Finset.range N₀, nonharmonicPairFactor t k.succPNat z‖ ≤ B₀ := by
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
      rw [nonharmonicPairFactor_apply, norm_mul, succPNat_coe_int]
      have hp : ‖1 - z / t ((k : ℤ) + 1)‖ ≤ 1 + R / ‖t ((k : ℤ) + 1)‖ :=
        (norm_sub_le _ _).trans (by rw [norm_one, norm_div]; gcongr)
      have hm : ‖1 - z / t (-((k : ℤ) + 1))‖ ≤ 1 + R / ‖t (-((k : ℤ) + 1))‖ :=
        (norm_sub_le _ _).trans (by rw [norm_one, norm_div]; gcongr)
      exact mul_le_mul hp hm (norm_nonneg _) (by positivity)
    have hhigh : ‖∏ k ∈ Finset.Ico N₀ N, nonharmonicPairFactor t k.succPNat z‖ ≤
        Real.exp (∑' k : ℕ, u k) := by
      rw [norm_prod]
      have hterm : ∀ k ∈ Finset.Ico N₀ N,
          ‖nonharmonicPairFactor t k.succPNat z‖ ≤ Real.exp (u k) := by
        intro k hk
        have hkN₀ : N₀ ≤ (k.succPNat : ℕ) := by
          rw [Nat.succPNat_coe]; exact (Finset.mem_Ico.mp hk).1.trans (Nat.le_succ k)
        have hbd1 := norm_nonharmonicPairFactor_sub_one_le_of_le ht0 hM hkN₀ hzR
        rw [Nat.succPNat_coe] at hbd1
        have h1 : ‖nonharmonicPairFactor t k.succPNat z‖ ≤ u k + 1 := by
          have htri := norm_le_norm_sub_add (nonharmonicPairFactor t k.succPNat z) 1
          rw [norm_one] at htri
          exact htri.trans (by linarith)
        exact h1.trans (Real.add_one_le_exp (u k))
      calc ∏ k ∈ Finset.Ico N₀ N, ‖nonharmonicPairFactor t k.succPNat z‖
          ≤ ∏ k ∈ Finset.Ico N₀ N, Real.exp (u k) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hterm
        _ = Real.exp (∑ k ∈ Finset.Ico N₀ N, u k) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑' k : ℕ, u k) := by
            gcongr; exact hu.sum_le_tsum (Finset.Ico N₀ N) fun _ _ ↦ by positivity
    exact mul_le_mul hlow hhigh (norm_nonneg _) hB₀
  have hT_bd : ‖T_N - 1‖ < ε / (2 * B) := by
    have h1 := norm_tprod_tail_sub_one_le ht0 hM hN_ge0 hzR
    have heq : (∑' k : ℕ, 4 * (R ^ 2 + 2 * M * R) / ((k + N + 1 : ℕ) : ℝ) ^ 2) =
        ∑' k : ℕ, u (k + N) := tsum_congr fun k ↦ by
      dsimp only [u, C]
    rw [heq] at h1
    exact h1.trans_lt htail_lt
  have hTl_bd : ‖T_lN - 1‖ < ε / (2 * B) := by
    have h1 := norm_tprod_tail_sub_one_le htrunc0 htrunc_bd hN_ge0 hzR
    have heq : (∑' k : ℕ, 4 * (R ^ 2 + 2 * M * R) / ((k + N + 1 : ℕ) : ℝ) ^ 2) =
        ∑' k : ℕ, u (k + N) := tsum_congr fun k ↦ by
      dsimp only [u, C]
    rw [heq] at h1
    exact h1.trans_lt htail_lt
  have hdiff_eq : nonharmonicProd t z - nonharmonicProd (truncSeq t l) z =
      (z - t 0) * (P_N * ((T_N - 1) - (T_lN - 1))) := by
    rw [nonharmonicProd_apply, nonharmonicProd_apply, truncSeq_apply_le (by simp),
      hsplit_t, hsplit_l, hpref_eq]
    dsimp only [P_N, T_N, T_lN]
    ring
  rw [dist_eq_norm, hdiff_eq, norm_mul, norm_mul]
  have hz0_bd : ‖z - t 0‖ ≤ R + ‖t 0‖ + 1 :=
    (norm_sub_le z (t 0)).trans (by linarith)
  have hT_diff : ‖(T_N - 1) - (T_lN - 1)‖ < ε / B := by
    calc ‖(T_N - 1) - (T_lN - 1)‖
        ≤ ‖T_N - 1‖ + ‖T_lN - 1‖ := norm_sub_le _ _
      _ < ε / (2 * B) + ε / (2 * B) := add_lt_add hT_bd hTl_bd
      _ = ε / B := by field_simp [hB_pos.ne']; ring
  have hprod_bd : ‖z - t 0‖ * ‖P_N‖ ≤ B :=
    mul_le_mul hz0_bd (by linarith [hP_bd]) (norm_nonneg _) (by positivity)
  calc ‖z - t 0‖ * (‖P_N‖ * ‖(T_N - 1) - (T_lN - 1)‖)
      = (‖z - t 0‖ * ‖P_N‖) * ‖(T_N - 1) - (T_lN - 1)‖ := by ring
    _ ≤ B * ‖(T_N - 1) - (T_lN - 1)‖ := mul_le_mul_of_nonneg_right hprod_bd (norm_nonneg _)
    _ < B * (ε / B) := mul_lt_mul_of_pos_left hT_diff hB_pos
    _ = ε := mul_div_cancel₀ ε hB_pos.ne'

/-- As the truncation cutoff `l → ∞`, `deriv (nonharmonicProd (truncSeq t l))` converges locally
uniformly on `ℂ` to `deriv (nonharmonicProd t)`. -/
theorem tendstoLocallyUniformlyOn_deriv_nonharmonicProd_truncSeq {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M) :
    TendstoLocallyUniformlyOn (fun l z ↦ deriv (nonharmonicProd (truncSeq t l)) z)
      (deriv (nonharmonicProd t)) atTop Set.univ := by
  obtain ⟨M, hM⟩ := htbd
  refine (tendstoLocallyUniformlyOn_nonharmonicProd_truncSeq ht0 ⟨M, hM⟩).deriv
    (Eventually.of_forall fun l ↦ ?_) isOpen_univ
  exact (differentiable_nonharmonicProd (truncSeq_ne_zero ht0 l)
    ⟨M, norm_truncSeq_sub_intCast_le hM l⟩).differentiableOn

private lemma hasDerivAt_sub_mul_continuousAt {g : ℂ → ℂ} {c : ℂ} (hg : ContinuousAt g c) :
    HasDerivAt (fun w ↦ (w - c) * g w) (g c) c := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : slope (fun w ↦ (w - c) * g w) c =ᶠ[𝓝[≠] c] g := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hwc : w - c ≠ 0 := sub_ne_zero.mpr hw
    simp only [slope_def_field, sub_self, zero_mul, sub_zero]
    field_simp [hwc]
  exact (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hslope.symm

private lemma deriv_sub_mul_of_differentiableAt {Q : ℂ → ℂ} {c : ℂ} (hQ : DifferentiableAt ℂ Q c) :
    deriv (fun z ↦ (z - c) * Q z) c = Q c :=
  (hasDerivAt_sub_mul_continuousAt hQ.continuousAt).deriv

private lemma multipliable_pairFactor_ite {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    (P : ℕ+ → Prop) [DecidablePred P] (z : ℂ) :
    Multipliable (fun n : ℕ+ ↦ if P n then (1 : ℂ) else nonharmonicPairFactor t n z) := by
  have hsum : Summable (fun n : ℕ+ ↦
      ‖(if P n then (1 : ℂ) else nonharmonicPairFactor t n z) - 1‖) := by
    refine (summable_norm_nonharmonicPairFactor_sub_one ht0 htbd z).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    split_ifs <;> simp
  simpa using Complex.multipliable_one_add_of_summable (Summable.of_norm hsum)

private lemma differentiable_tprod_pairFactor_ite {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    (P : ℕ+ → Prop) [DecidablePred P] :
    Differentiable ℂ
      (fun z ↦ ∏' n : ℕ+, if P n then (1 : ℂ) else nonharmonicPairFactor t n z) := by
  obtain ⟨M, hM⟩ := htbd
  refine differentiable_tprod_of_tail_bound (fun n ↦ ?_) fun R _ ↦ ?_
  · split_ifs
    · exact differentiable_const _
    · exact differentiable_nonharmonicPairFactor t n
  · refine ⟨max 1 (Nat.ceil (2 * M) + 1), 4 * (R ^ 2 + 2 * M * R), fun n hn z hz ↦ ?_⟩
    split_ifs
    · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
      have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
      simpa using by positivity
    · exact norm_nonharmonicPairFactor_sub_one_le_of_le ht0 hM hn hz

private lemma tprod_pairFactor_erase_ne_zero {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    (k : ℕ+) {z : ℂ} (hz : ∀ n : ℕ+, n ≠ k → nonharmonicPairFactor t n z ≠ 0) :
    (∏' n : ℕ+, if n = k then (1 : ℂ) else nonharmonicPairFactor t n z) ≠ 0 := by
  let f : ℕ+ → ℂ := fun n ↦ (if n = k then (1 : ℂ) else nonharmonicPairFactor t n z) - 1
  have h1f : ∀ n : ℕ+, 1 + f n ≠ 0 := fun n ↦ by
    dsimp only [f]
    split_ifs with h
    · norm_num
    · simpa using hz n h
  have hf_sum : Summable (fun n : ℕ+ ↦ ‖f n‖) := by
    refine (summable_norm_nonharmonicPairFactor_sub_one ht0 htbd z).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    dsimp only [f]
    split_ifs <;> simp
  have hne := tprod_one_add_ne_zero_of_summable h1f hf_sum
  have heq : (fun n : ℕ+ ↦ 1 + f n) =
      fun n : ℕ+ ↦ if n = k then (1 : ℂ) else nonharmonicPairFactor t n z := by
    ext n; dsimp only [f]; ring
  rwa [heq] at hne

/-- Under injectivity of `t`, every zero `t m` of `Complex.nonharmonicProd t` is simple:
`deriv (nonharmonicProd t) (t m) ≠ 0`. -/
theorem deriv_nonharmonicProd_ne_zero {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    (htinj : Function.Injective t) (m : ℤ) :
    deriv (nonharmonicProd t) (t m) ≠ 0 := by
  obtain ⟨M, hM⟩ := htbd
  rcases eq_or_ne m 0 with rfl | hm
  · let G : ℂ → ℂ := fun z ↦ ∏' n : ℕ+, nonharmonicPairFactor t n z
    have hG_diff : Differentiable ℂ G := by
      refine differentiable_tprod_of_tail_bound (differentiable_nonharmonicPairFactor t)
        fun R _ ↦ ?_
      exact ⟨max 1 (Nat.ceil (2 * M) + 1), 4 * (R ^ 2 + 2 * M * R),
        fun n hn z hz ↦ norm_nonharmonicPairFactor_sub_one_le_of_le ht0 hM hn hz⟩
    rw [nonharmonicProd_def, deriv_sub_mul_of_differentiableAt (hG_diff (t 0))]
    have heq : G (t 0) = ∏' n : ℕ+, (1 + (nonharmonicPairFactor t n (t 0) - 1)) :=
      tprod_congr fun _ ↦ by ring
    rw [heq]
    refine tprod_one_add_ne_zero_of_summable (fun n ↦ ?_)
      (by simpa using summable_norm_nonharmonicPairFactor_sub_one ht0 ⟨M, hM⟩ (t 0))
    rw [add_sub_cancel, nonharmonicPairFactor_apply]
    have hp_inj : t 0 ≠ t n := fun h ↦ (Int.natCast_ne_zero.mpr n.ne_zero).symm (htinj h)
    have hm_inj : t 0 ≠ t (-n) :=
      fun h ↦ (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr n.ne_zero)).symm (htinj h)
    exact mul_ne_zero (sub_ne_zero.mpr (div_ne_one_of_ne hp_inj).symm)
      (sub_ne_zero.mpr (div_ne_one_of_ne hm_inj).symm)
  · let k : ℕ+ := ⟨m.natAbs, Int.natAbs_pos.mpr hm⟩
    let G_k : ℂ → ℂ := fun z ↦ ∏' n : ℕ+, if n = k then (1 : ℂ) else nonharmonicPairFactor t n z
    have hGk_diff : Differentiable ℂ G_k :=
      differentiable_tprod_pairFactor_ite ht0 ⟨M, hM⟩ (fun n ↦ n = k)
    have hGk_ne : G_k (t m) ≠ 0 := by
      refine tprod_pairFactor_erase_ne_zero ht0 ⟨M, hM⟩ k fun n hnk ↦ ?_
      rw [nonharmonicPairFactor_apply]
      have hne_p : (n : ℤ) ≠ m := fun hnm ↦ hnk <| Subtype.ext <| by
        change (n : ℕ) = m.natAbs
        have := congrArg Int.natAbs hnm
        simpa using this
      have hne_m : -(n : ℤ) ≠ m := fun hnm ↦ hnk <| Subtype.ext <| by
        change (n : ℕ) = m.natAbs
        have := congrArg Int.natAbs hnm
        simpa using this
      exact mul_ne_zero
        (sub_ne_zero.mpr (div_ne_one_of_ne fun h ↦ hne_p.symm (htinj h)).symm)
        (sub_ne_zero.mpr (div_ne_one_of_ne fun h ↦ hne_m.symm (htinj h)).symm)
    have hsplit : ∀ z : ℂ,
        ∏' n : ℕ+, nonharmonicPairFactor t n z = nonharmonicPairFactor t k z * G_k z := fun z ↦ by
      have hupd : Multipliable
          (Function.update (fun n : ℕ+ ↦ nonharmonicPairFactor t n z) k 1) := by
        have hm := multipliable_pairFactor_ite ht0 ⟨M, hM⟩ (fun n ↦ n = k) z
        refine hm.congr fun n ↦ ?_
        by_cases hnk : n = k <;> simp [Function.update, hnk]
      exact Multipliable.tprod_eq_mul_tprod_ite'
        (f := fun n : ℕ+ ↦ nonharmonicPairFactor t n z) k hupd
    have htm_ne : t m ≠ 0 := ht0 m hm
    have htm_0 : t m - t 0 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hm (htinj h))
    rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
    · have hk_eq : -(k : ℤ) = m := by change -((m.natAbs : ℕ) : ℤ) = m; omega
      have hk_pos_ne : (k : ℤ) ≠ m := by omega
      let Q : ℂ → ℂ := fun z ↦ -(t m)⁻¹ * (1 - z / t k) * ((z - t 0) * G_k z)
      have hQ_diff : Differentiable ℂ Q := by
        dsimp only [Q]; fun_prop
      have hprod_eq : nonharmonicProd t = fun z ↦ (z - t m) * Q z := by
        ext z
        rw [nonharmonicProd_apply, hsplit z, nonharmonicPairFactor_apply, hk_eq]
        dsimp only [Q]; field_simp [htm_ne]; ring
      rw [hprod_eq, deriv_sub_mul_of_differentiableAt (hQ_diff (t m))]
      have hfac_p : 1 - t m / t k ≠ 0 :=
        sub_ne_zero.mpr (div_ne_one_of_ne fun h ↦ hk_pos_ne.symm (htinj h)).symm
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero htm_ne)) hfac_p)
        (mul_ne_zero htm_0 hGk_ne)
    · have hk_eq : (k : ℤ) = m := by change ((m.natAbs : ℕ) : ℤ) = m; omega
      have hk_neg_ne : -(k : ℤ) ≠ m := by omega
      let Q : ℂ → ℂ := fun z ↦ -(t m)⁻¹ * (1 - z / t (-k)) * ((z - t 0) * G_k z)
      have hQ_diff : Differentiable ℂ Q := by
        dsimp only [Q]; fun_prop
      have hprod_eq : nonharmonicProd t = fun z ↦ (z - t m) * Q z := by
        ext z
        rw [nonharmonicProd_apply, hsplit z, nonharmonicPairFactor_apply]
        dsimp only [Q]; rw [hk_eq]; field_simp [htm_ne]; ring
      rw [hprod_eq, deriv_sub_mul_of_differentiableAt (hQ_diff (t m))]
      have hfac_m : 1 - t m / t (-k) ≠ 0 :=
        sub_ne_zero.mpr (div_ne_one_of_ne fun h ↦ hk_neg_ne.symm (htinj h)).symm
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero htm_ne)) hfac_m)
        (mul_ne_zero htm_0 hGk_ne)

end ConvergenceAndLimits

/-! ### 3. Finite truncation `dslope` sinc expansion and real-axis symmetry -/

section DSlopeAndRealAxis

private lemma prod_Icc_neg_int_eq {α : Type*} [CommMonoid α] (f : ℤ → α) (l : ℕ) :
    ∏ j ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), f j =
      f 0 * ∏ r ∈ Finset.Icc 1 l, (f (r : ℤ) * f (-(r : ℤ))) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h_ins1 : Finset.Icc (-(l + 1 : ℤ)) (l + 1 : ℤ) =
        insert (-(l + 1 : ℤ)) (insert (l + 1 : ℤ) (Finset.Icc (-(l : ℤ)) (l : ℤ))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem1 : (l + 1 : ℤ) ∉ Finset.Icc (-(l : ℤ)) (l : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hmem2 : (-(l + 1 : ℤ)) ∉ insert (l + 1 : ℤ) (Finset.Icc (-(l : ℤ)) (l : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnat : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem3 : l + 1 ∉ Finset.Icc 1 l := by
      simp only [Finset.mem_Icc]; omega
    push_cast
    rw [h_ins1, Finset.prod_insert hmem2, Finset.prod_insert hmem1, ih, hnat,
      Finset.prod_insert hmem3]
    push_cast
    simp only [mul_assoc, mul_left_comm]

private lemma truncSeq_bounded_of_nat (t : ℤ → ℂ) (l : ℕ) :
    ∃ M : ℝ, ∀ n : ℤ, ‖truncSeq t l n - (n : ℂ)‖ ≤ M := by
  refine ⟨∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖t k - (k : ℂ)‖, fun n ↦ ?_⟩
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖t k - (k : ℂ)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rcases le_or_gt n.natAbs l with hle | hgt
  · rw [truncSeq_apply_le hle]
    have hmem : n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ) := Finset.mem_Icc.mpr (by omega)
    exact Finset.single_le_sum (f := fun k : ℤ ↦ ‖t k - (k : ℂ)‖) (fun _ _ ↦ norm_nonneg _) hmem
  · rw [truncSeq_apply_gt hgt, sub_self, norm_zero]
    exact hsum_nonneg

private noncomputable def sincTail (l : ℕ) (z : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - z ^ 2 / ((n + l + 1 : ℕ) : ℂ) ^ 2)

private lemma continuous_sincTail (l : ℕ) : Continuous (sincTail l) := by
  let g : ℕ+ → ℂ → ℂ := fun n z ↦ 1 - z ^ 2 / (((n : ℕ) + l : ℕ) : ℂ) ^ 2
  have hg_diff : ∀ n : ℕ+, Differentiable ℂ (g n) := fun n ↦ by
    dsimp only [g]; fun_prop
  have hdiff : Differentiable ℂ (fun z ↦ ∏' n : ℕ+, g n z) := by
    refine differentiable_tprod_of_tail_bound hg_diff fun R hR ↦ ⟨1, R ^ 2, fun n _ z hz ↦ ?_⟩
    dsimp only [g]
    rw [sub_sub_cancel_left, norm_neg, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
    have hle : (n : ℝ) ≤ ((n + l : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n l
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    calc ‖z‖ ^ 2 / ((n + l : ℕ) : ℝ) ^ 2
        ≤ R ^ 2 / ((n + l : ℕ) : ℝ) ^ 2 := by gcongr
      _ ≤ R ^ 2 / (n : ℝ) ^ 2 := by gcongr
  have heq : sincTail l = fun z ↦ ∏' n : ℕ+, g n z := by
    ext z
    dsimp only [sincTail]
    rw [← Equiv.pnatEquivNat.symm.tprod_eq (fun n : ℕ+ ↦ g n z)]
    refine tprod_congr fun k ↦ ?_
    change 1 - z ^ 2 / ((k + l + 1 : ℕ) : ℂ) ^ 2 =
      1 - z ^ 2 / (((k.succPNat : ℕ) + l : ℕ) : ℂ) ^ 2
    rw [Nat.succPNat_coe]
    congr 2
    push_cast
    ring
  rw [heq]
  exact hdiff.continuous

private lemma dslope_nonharmonicProd_truncSeq_eq_sum_sinc_aux {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) {m : ℤ} {l : ℕ} (hm : m.natAbs ≤ l) :
    ∀ z : ℂ,
      dslope (nonharmonicProd (truncSeq t l)) (t m) z =
        ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          dslope (nonharmonicProd (truncSeq t l)) (t m) (k : ℂ) *
            PaperLib.Complex.sinc (Real.pi * (z - (k : ℂ))) := by
  have htrunc0 := truncSeq_ne_zero ht0 l
  have htrunc_bd := truncSeq_bounded_of_nat t l
  have hQ_diff : Differentiable ℂ (nonharmonicProd (truncSeq t l)) :=
    differentiable_nonharmonicProd htrunc0 htrunc_bd
  have hQ_cont : Continuous (dslope (nonharmonicProd (truncSeq t l)) (t m)) := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases eq_or_ne z (t m) with rfl | hz
    · exact continuousAt_dslope_same.mpr (hQ_diff (t m))
    · exact (continuousAt_dslope_of_ne hz).mpr hQ_diff.continuous.continuousAt
  let P : ℂ[X] := (X - C (t 0)) * ∏ r ∈ Finset.Icc 1 l,
    ((1 - C (t (r : ℤ))⁻¹ * X) * (1 - C (t (-(r : ℤ)))⁻¹ * X))
  have hP_ne : P ≠ 0 := by
    refine mul_ne_zero (X_sub_C_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
    refine mul_ne_zero ?_ ?_ <;> intro h0 <;> simpa using congrArg (Polynomial.eval 0) h0
  have hP_deg : P.degree ≤ ↑(2 * l + 1) := by
    have hdeg_lin : ∀ a : ℂ, (1 - C a * X).degree ≤ (1 : WithBot ℕ) := fun a ↦
      (degree_sub_le _ _).trans (max_le (degree_one_le.trans (by decide)) (degree_C_mul_X_le a))
    have hdeg_prod : (∏ r ∈ Finset.Icc 1 l,
        ((1 - C (t (r : ℤ))⁻¹ * X) * (1 - C (t (-(r : ℤ)))⁻¹ * X))).degree ≤ ↑(2 * l) := by
      refine (degree_prod_le _ _).trans ?_
      have hterm : ∀ r ∈ Finset.Icc 1 l,
          ((1 - C (t (r : ℤ))⁻¹ * X) * (1 - C (t (-(r : ℤ)))⁻¹ * X)).degree ≤ (2 : WithBot ℕ) :=
        fun r _ ↦ (degree_mul_le _ _).trans (add_le_add (hdeg_lin _) (hdeg_lin _))
      have hsum_le : (∑ r ∈ Finset.Icc 1 l,
            ((1 - C (t (r : ℤ))⁻¹ * X) * (1 - C (t (-(r : ℤ)))⁻¹ * X)).degree) ≤
          ∑ _r ∈ Finset.Icc 1 l, (2 : WithBot ℕ) := Finset.sum_le_sum hterm
      have hsum_eq : (∑ _r ∈ Finset.Icc 1 l, (2 : WithBot ℕ)) = ↑(2 * l) := by
        rw [Finset.sum_const, Nat.card_Icc, show l + 1 - 1 = l by omega, nsmul_eq_mul]
        norm_cast
        omega
      exact hsum_le.trans_eq hsum_eq
    have hP_le : P.degree ≤ (1 : WithBot ℕ) + ↑(2 * l) :=
      (degree_mul_le _ _).trans (add_le_add (by rw [degree_X_sub_C]) hdeg_prod)
    exact hP_le.trans_eq (by norm_cast; omega)
  have hP_root : P.IsRoot (t m) := by
    rw [Polynomial.IsRoot, eval_mul, eval_sub, eval_X, eval_C]
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have hr : m.natAbs ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, hm⟩
      have hfac0 : eval (t m) ((1 - C (t (m.natAbs : ℤ))⁻¹ * X) *
          (1 - C (t (-(m.natAbs : ℤ)))⁻¹ * X)) = 0 := by
        have hmr : -(m.natAbs : ℤ) = m := by omega
        simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, hmr,
          inv_mul_cancel₀ (ht0 m hm_neg.ne), sub_self, mul_zero]
      rw [eval_prod, Finset.prod_eq_zero hr hfac0, mul_zero]
    · simp
    · have hr : m.natAbs ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, hm⟩
      have hfac0 : eval (t m) ((1 - C (t (m.natAbs : ℤ))⁻¹ * X) *
          (1 - C (t (-(m.natAbs : ℤ)))⁻¹ * X)) = 0 := by
        have hmr : (m.natAbs : ℤ) = m := by omega
        simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, hmr,
          inv_mul_cancel₀ (ht0 m hm_pos.ne'), sub_self, zero_mul]
      rw [eval_prod, Finset.prod_eq_zero hr hfac0, mul_zero]
  let R : ℂ[X] := P / (X - C (t m))
  have hPR : (X - C (t m)) * R = P := hP_root.mul_div_eq
  have hR_deg : R.degree < ↑((Finset.Icc (-(l : ℤ)) (l : ℤ)).card) := by
    have hcard : (Finset.Icc (-(l : ℤ)) (l : ℤ)).card = 2 * l + 1 := by
      rw [Int.card_Icc]; omega
    rw [hcard]
    exact (Polynomial.degree_div_lt hP_ne
      (by rw [degree_X_sub_C]; exact zero_lt_one)).trans_le hP_deg
  have hQ_eq : ∀ z : ℂ,
      nonharmonicProd (truncSeq t l) z = (z - t m) * (R.eval z * sincTail l z) := by
    intro z
    have hsplit := tprod_nonharmonicPairFactor_split htrunc0 htrunc_bd z l
    have hpref : (∏ k ∈ Finset.range l, nonharmonicPairFactor (truncSeq t l) k.succPNat z) =
        ∏ r ∈ Finset.Icc 1 l, ((1 - (t (r : ℤ))⁻¹ * z) * (1 - (t (-(r : ℤ)))⁻¹ * z)) := by
      refine Finset.prod_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun r hr ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [Finset.mem_Icc] at hr; exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · rw [Finset.mem_range] at hk
        have hp_abs : ((k.succPNat : ℕ+) : ℤ).natAbs ≤ l := by rw [succPNat_coe_int]; omega
        have hm_abs : (-((k.succPNat : ℕ+) : ℤ)).natAbs ≤ l := by rw [neg_succPNat_coe_int]; omega
        rw [nonharmonicPairFactor_apply, truncSeq_apply_le hp_abs, truncSeq_apply_le hm_abs,
          succPNat_coe_int]
        simp only [div_eq_inv_mul]
        norm_cast
    have htail : (∏' k : ℕ, nonharmonicPairFactor (truncSeq t l) (k + l).succPNat z) =
        sincTail l z := by
      refine tprod_congr fun k ↦ ?_
      have hp_gt : l < (((k + l).succPNat : ℕ+) : ℤ).natAbs := by rw [succPNat_coe_int]; omega
      have hm_gt : l < (-(((k + l).succPNat : ℕ+) : ℤ)).natAbs := by
        rw [neg_succPNat_coe_int]; omega
      have hp_eq : truncSeq t l (k + l).succPNat = (((k + l).succPNat : ℕ) : ℂ) := by
        simpa using truncSeq_apply_gt (t := t) hp_gt
      have hm_eq : truncSeq t l (-(k + l).succPNat) = -(((k + l).succPNat : ℕ) : ℂ) := by
        simpa using truncSeq_apply_gt (t := t) hm_gt
      rw [nonharmonicPairFactor_eq_one_sub_sq_div hp_eq hm_eq z, Nat.succPNat_coe]
    have hP_eval : P.eval z = (z - t 0) *
        ∏ r ∈ Finset.Icc 1 l, ((1 - (t (r : ℤ))⁻¹ * z) * (1 - (t (-(r : ℤ)))⁻¹ * z)) := by
      simp [P, eval_prod]
    have hPR_eval : (z - t m) * R.eval z = P.eval z := by
      simpa [eval_mul, eval_sub, eval_X, eval_C] using congrArg (Polynomial.eval z) hPR
    rw [nonharmonicProd_apply, truncSeq_apply_le (by simp), hsplit, hpref, htail,
      ← mul_assoc, ← hP_eval, ← hPR_eval, mul_assoc]
  have hdslope_eq : ∀ z : ℂ,
      dslope (nonharmonicProd (truncSeq t l)) (t m) z = R.eval z * sincTail l z := by
    have hne_eq : ∀ z ≠ t m,
        dslope (nonharmonicProd (truncSeq t l)) (t m) z = R.eval z * sincTail l z := fun z hz ↦ by
      rw [dslope_of_ne _ hz, slope_def_field, ← truncSeq_apply_le (t := t) hm,
        nonharmonicProd_apply_eq_zero htrunc0 m, truncSeq_apply_le hm, sub_zero, hQ_eq z]
      field_simp [sub_ne_zero.mpr hz]
    intro z
    rcases eq_or_ne z (t m) with rfl | hz
    · have hR_cont : Continuous (fun w ↦ R.eval w * sincTail l w) :=
        R.continuous.mul (continuous_sincTail l)
      have hev : dslope (nonharmonicProd (truncSeq t l)) (t m) =ᶠ[𝓝[≠] (t m)]
          fun w ↦ R.eval w * sincTail l w := by
        filter_upwards [self_mem_nhdsWithin] with w hw; exact hne_eq w hw
      exact tendsto_nhds_unique
        ((hQ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
        (hR_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · exact hne_eq z hz
  let s : Finset ℤ := Finset.Icc (-(l : ℤ)) (l : ℤ)
  let v : ℤ → ℂ := fun k ↦ (k : ℂ)
  let N_l : ℂ[X] := Lagrange.nodal s v
  let a_l : ℂ := (-1 : ℂ) ^ l * ∏ r ∈ Finset.Icc 1 l, (r : ℂ) ^ 2
  have hN_eval : ∀ z : ℂ,
      N_l.eval z * sincTail l z = a_l * (Complex.sin (Real.pi * z) / Real.pi) := by
    intro z
    have hprod_z := prod_Icc_neg_int_eq (fun j : ℤ ↦ z - (j : ℂ)) l
    have hN_eq : N_l.eval z =
        z * ∏ r ∈ Finset.Icc 1 l, ((z - (r : ℂ)) * (z - (-(r : ℂ)))) := by
      dsimp only [N_l, v]
      rw [Lagrange.eval_nodal, hprod_z]
      simp
    have hpair_prod : (∏ r ∈ Finset.Icc 1 l, ((z - (r : ℂ)) * (z - (-(r : ℂ))))) =
        a_l * ∏ r ∈ Finset.Icc 1 l, (1 - z ^ 2 / (r : ℂ) ^ 2) := by
      have hfac : ∀ r ∈ Finset.Icc 1 l,
          (z - (r : ℂ)) * (z - (-(r : ℂ))) = -(r : ℂ) ^ 2 * (1 - z ^ 2 / (r : ℂ) ^ 2) := by
        intro r hr
        have hr_pos : (r : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
        field_simp [hr_pos]; ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_neg, Nat.card_Icc,
        show l + 1 - 1 = l by omega]
    have hsinc_eq := sinc_pi_mul_eq_prod_mul_tprod z l
    have hmul_sinc :
        z * PaperLib.Complex.sinc (Real.pi * z) = Complex.sin (Real.pi * z) / Real.pi := by
      by_cases hz : z = 0
      · subst hz; simp
      · have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
        rw [PaperLib.Complex.sinc_of_ne_zero (mul_ne_zero hpi hz)]
        field_simp [hpi, hz]
    calc N_l.eval z * sincTail l z
        = a_l * (z * ((∏ r ∈ Finset.Icc 1 l, (1 - z ^ 2 / (r : ℂ) ^ 2)) * sincTail l z)) := by
          rw [hN_eq, hpair_prod]; ring
      _ = a_l * (z * PaperLib.Complex.sinc (Real.pi * z)) := by
          dsimp only [sincTail]; rw [← hsinc_eq]
      _ = a_l * (Complex.sin (Real.pi * z) / Real.pi) := by rw [hmul_sinc]
  have hcos_sq : ∀ k : ℤ, Complex.cos (Real.pi * (k : ℂ)) ^ 2 = 1 := fun k ↦ by
    have hsin0 : Complex.sin (Real.pi * (k : ℂ)) = 0 := by
      simpa [mul_comm] using Complex.sin_int_mul_pi k
    have hsq := Complex.sin_sq_add_cos_sq (Real.pi * (k : ℂ))
    rw [hsin0, zero_pow two_ne_zero, zero_add] at hsq
    exact hsq
  have hnodal_tail_k : ∀ k ∈ s,
      (Lagrange.nodal (s.erase k) v).eval (k : ℂ) * sincTail l (k : ℂ) =
        a_l * Complex.cos (Real.pi * (k : ℂ)) := by
    intro k hk
    let g_k : ℂ → ℂ := fun w ↦ (Lagrange.nodal (s.erase k) v).eval w * sincTail l w
    have hg_cont : ContinuousAt g_k (k : ℂ) :=
      ((Lagrange.nodal (s.erase k) v).continuous.mul (continuous_sincTail l)).continuousAt
    have hd1 : HasDerivAt (fun w ↦ N_l.eval w * sincTail l w) (g_k (k : ℂ)) (k : ℂ) := by
      have heq_fn : (fun w ↦ N_l.eval w * sincTail l w) = fun w ↦ (w - (k : ℂ)) * g_k w := by
        ext w
        have hnod := congrArg (Polynomial.eval w) (Lagrange.nodal_eq_mul_nodal_erase (v := v) hk)
        simp only [eval_mul, eval_sub, eval_X, eval_C] at hnod
        dsimp only [N_l, v, g_k]
        rw [hnod, mul_assoc]
      rw [heq_fn]
      exact hasDerivAt_sub_mul_continuousAt hg_cont
    have hd2 : HasDerivAt (fun w ↦ N_l.eval w * sincTail l w)
        (a_l * Complex.cos (Real.pi * (k : ℂ))) (k : ℂ) := by
      rw [show (fun w ↦ N_l.eval w * sincTail l w) =
        fun w ↦ a_l * (Complex.sin (Real.pi * w) / Real.pi) from funext hN_eval]
      have hlin : HasDerivAt (fun w : ℂ ↦ Real.pi * w) Real.pi (k : ℂ) := by
        simpa using (hasDerivAt_id (k : ℂ)).const_mul (Real.pi : ℂ)
      have hsin : HasDerivAt (fun w : ℂ ↦ Complex.sin (Real.pi * w))
          (Complex.cos (Real.pi * (k : ℂ)) * Real.pi) (k : ℂ) := by
        simpa only [Function.comp_def] using
          (Complex.hasDerivAt_sin (Real.pi * (k : ℂ))).comp (k : ℂ) hlin
      have hdiv := (hsin.div_const (Real.pi : ℂ)).const_mul a_l
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      convert hdiv using 1
      field_simp [hpi]
    exact hd1.unique hd2
  have hbasis_mul : ∀ k ∈ s, ∀ z : ℂ, z ∉ s.image v →
      (Lagrange.basis s v k).eval z * sincTail l z =
        sincTail l (k : ℂ) * PaperLib.Complex.sinc (Real.pi * (z - (k : ℂ))) := by
    intro k hk z hz
    have hzk : z ≠ (k : ℂ) := fun h ↦ hz (Finset.mem_image.mpr ⟨k, hk, h.symm⟩)
    have hbas := Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (v := v) hk
    rw [← Lagrange.nodal_erase_eq_nodal_div (v := v) hk] at hbas
    have hbas_eval : (Lagrange.basis s v k).eval z =
        Lagrange.nodalWeight s v k * (Lagrange.nodal (s.erase k) v).eval z := by
      simpa [eval_mul, eval_C] using congrArg (Polynomial.eval z) hbas
    have hnod_erase_z : (z - (k : ℂ)) * (Lagrange.nodal (s.erase k) v).eval z = N_l.eval z := by
      have hnod := congrArg (Polynomial.eval z) (Lagrange.nodal_eq_mul_nodal_erase (v := v) hk)
      simpa [N_l, v, eval_mul, eval_sub, eval_X, eval_C] using hnod.symm
    have hnod_erase_ne : (Lagrange.nodal (s.erase k) v).eval (k : ℂ) ≠ 0 :=
      Lagrange.eval_nodal_not_at_node fun j hj hkj ↦
        (Finset.mem_erase.mp hj).1 (Int.cast_injective hkj.symm)
    have hwt : Lagrange.nodalWeight s v k = ((Lagrange.nodal (s.erase k) v).eval (k : ℂ))⁻¹ :=
      Lagrange.nodalWeight_eq_eval_nodal_erase_inv
    have hsin_diff : Complex.sin (Real.pi * (z - (k : ℂ))) =
        Complex.sin (Real.pi * z) * Complex.cos (Real.pi * (k : ℂ)) := by
      have hsin0 : Complex.sin (Real.pi * (k : ℂ)) = 0 := by
        simpa [mul_comm] using Complex.sin_int_mul_pi k
      rw [mul_sub, Complex.sin_sub, hsin0, mul_zero, sub_zero]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsinc_diff : PaperLib.Complex.sinc (Real.pi * (z - (k : ℂ))) =
        (Complex.sin (Real.pi * z) / Real.pi) / (z - (k : ℂ)) *
          Complex.cos (Real.pi * (k : ℂ)) := by
      rw [PaperLib.Complex.sinc_of_ne_zero (mul_ne_zero hpi (sub_ne_zero.mpr hzk)), hsin_diff]
      field_simp [hpi, sub_ne_zero.mpr hzk]
    have h1 : (Lagrange.basis s v k).eval z * sincTail l z =
        ((Lagrange.nodal (s.erase k) v).eval (k : ℂ))⁻¹ *
          ((N_l.eval z * sincTail l z) / (z - (k : ℂ))) := by
      rw [hbas_eval, hwt, ← hnod_erase_z]
      field_simp [sub_ne_zero.mpr hzk]
    have hratio : ((Lagrange.nodal (s.erase k) v).eval (k : ℂ))⁻¹ * a_l =
        sincTail l (k : ℂ) * Complex.cos (Real.pi * (k : ℂ)) := by
      have hk_eq := hnodal_tail_k k hk
      have hc2 := hcos_sq k
      have hmul : a_l = ((Lagrange.nodal (s.erase k) v).eval (k : ℂ) * sincTail l (k : ℂ)) *
          Complex.cos (Real.pi * (k : ℂ)) := by
        calc a_l = a_l * Complex.cos (Real.pi * (k : ℂ)) ^ 2 := by rw [hc2, mul_one]
          _ = (a_l * Complex.cos (Real.pi * (k : ℂ))) * Complex.cos (Real.pi * (k : ℂ)) := by ring
          _ = ((Lagrange.nodal (s.erase k) v).eval (k : ℂ) * sincTail l (k : ℂ)) *
                Complex.cos (Real.pi * (k : ℂ)) := by rw [hk_eq]
      rw [hmul]
      field_simp [hnod_erase_ne]
    rw [h1, hN_eval z]
    calc ((Lagrange.nodal (s.erase k) v).eval (k : ℂ))⁻¹ *
          ((a_l * (Complex.sin (Real.pi * z) / Real.pi)) / (z - (k : ℂ)))
        = (((Lagrange.nodal (s.erase k) v).eval (k : ℂ))⁻¹ * a_l) *
            ((Complex.sin (Real.pi * z) / Real.pi) / (z - (k : ℂ))) := by ring
      _ = (sincTail l (k : ℂ) * Complex.cos (Real.pi * (k : ℂ))) *
            ((Complex.sin (Real.pi * z) / Real.pi) / (z - (k : ℂ))) := by rw [hratio]
      _ = sincTail l (k : ℂ) * PaperLib.Complex.sinc (Real.pi * (z - (k : ℂ))) := by
            rw [hsinc_diff]; ring
  have hoff_nodes : ∀ z : ℂ, z ∉ s.image v →
      dslope (nonharmonicProd (truncSeq t l)) (t m) z =
        ∑ k ∈ s, dslope (nonharmonicProd (truncSeq t l)) (t m) (k : ℂ) *
          PaperLib.Complex.sinc (Real.pi * (z - (k : ℂ))) := by
    intro z hz
    have hR_interp : R = Lagrange.interpolate s v (fun k ↦ R.eval (k : ℂ)) :=
      Lagrange.eq_interpolate Int.cast_injective.injOn hR_deg
    have hR_eval : R.eval z = ∑ k ∈ s, R.eval (k : ℂ) * (Lagrange.basis s v k).eval z := by
      simpa [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] using
        congrArg (Polynomial.eval z) hR_interp
    rw [hdslope_eq z, hR_eval, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [mul_assoc, hbasis_mul k hk z hz, ← mul_assoc, ← hdslope_eq (k : ℂ)]
  intro z
  have hRHS_cont : Continuous fun w : ℂ ↦
      ∑ k ∈ s, dslope (nonharmonicProd (truncSeq t l)) (t m) (k : ℂ) *
        PaperLib.Complex.sinc (Real.pi * (w - (k : ℂ))) :=
    continuous_finsetSum s fun k _ ↦ continuous_const.mul
      (PaperLib.Complex.continuous_sinc.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))
  have hev : (fun w : ℂ ↦ dslope (nonharmonicProd (truncSeq t l)) (t m) w) =ᶠ[𝓝[≠] z]
      fun w : ℂ ↦ ∑ k ∈ s, dslope (nonharmonicProd (truncSeq t l)) (t m) (k : ℂ) *
        PaperLib.Complex.sinc (Real.pi * (w - (k : ℂ))) := by
    have hopen : IsOpen ((↑((s.image v).erase z) : Set ℂ)ᶜ) :=
      ((s.image v).erase z).finite_toSet.isClosed.isOpen_compl
    have hz_mem : z ∈ ((↑((s.image v).erase z) : Set ℂ)ᶜ) := by simp
    filter_upwards [inter_mem_nhdsWithin ({z}ᶜ) (hopen.mem_nhds hz_mem)] with w hw
    exact hoff_nodes w fun hmem ↦ hw.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw.1, hmem⟩))
  exact tendsto_nhds_unique ((hQ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    (hRHS_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Exact finite sinc expansion of the normalized Lagrange kernel of the truncated product
`Complex.nonharmonicProd (truncSeq t l)` at any node `t m` with `m.natAbs ≤ l`. -/
theorem dslope_nonharmonicProd_truncSeq_eq_sum_sinc {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) {m : ℤ} {l : ℕ} (hm : m.natAbs ≤ l) :
    ∀ z : ℂ,
      dslope (nonharmonicProd (truncSeq t l)) (t m) z /
          deriv (nonharmonicProd (truncSeq t l)) (t m) =
        ∑ k ∈ Finset.Icc (-(l : ℤ)) l,
          (dslope (nonharmonicProd (truncSeq t l)) (t m) (k : ℂ) /
              deriv (nonharmonicProd (truncSeq t l)) (t m)) *
            PaperLib.Complex.sinc (Real.pi * (z - (k : ℂ))) := by
  intro z
  rw [dslope_nonharmonicProd_truncSeq_eq_sum_sinc_aux ht0 hm z, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Pointwise convergence as `l → ∞` of the truncated normalized Lagrange kernel
`dslope (nonharmonicProd (truncSeq t l)) (t m) z / deriv (nonharmonicProd (truncSeq t l)) (t m)`
to `dslope (nonharmonicProd t) (t m) z / deriv (nonharmonicProd t) (t m)`. -/
theorem tendsto_dslope_nonharmonicProd_truncSeq_div {t : ℤ → ℂ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M)
    (htinj : Function.Injective t) (m : ℤ) (z : ℂ) :
    Tendsto
      (fun l : ℕ ↦
        dslope (nonharmonicProd (truncSeq t l)) (t m) z /
          deriv (nonharmonicProd (truncSeq t l)) (t m))
      atTop
      (𝓝 (dslope (nonharmonicProd t) (t m) z / deriv (nonharmonicProd t) (t m))) := by
  have hloc := tendstoLocallyUniformlyOn_nonharmonicProd_truncSeq ht0 htbd
  have hloc_deriv := tendstoLocallyUniformlyOn_deriv_nonharmonicProd_truncSeq ht0 htbd
  have hden : Tendsto (fun l : ℕ ↦ deriv (nonharmonicProd (truncSeq t l)) (t m))
      atTop (𝓝 (deriv (nonharmonicProd t) (t m))) :=
    hloc_deriv.tendsto_at (Set.mem_univ (t m))
  have hden_ne : deriv (nonharmonicProd t) (t m) ≠ 0 :=
    deriv_nonharmonicProd_ne_zero ht0 htbd htinj m
  have hnum : Tendsto (fun l : ℕ ↦ dslope (nonharmonicProd (truncSeq t l)) (t m) z)
      atTop (𝓝 (dslope (nonharmonicProd t) (t m) z)) := by
    rcases eq_or_ne z (t m) with rfl | hz
    · simpa [dslope_same] using hden
    · have hz_ev : (fun l : ℕ ↦ dslope (nonharmonicProd (truncSeq t l)) (t m) z) =
          fun l : ℕ ↦ (nonharmonicProd (truncSeq t l) z -
            nonharmonicProd (truncSeq t l) (t m)) / (z - t m) := by
        ext l; rw [dslope_of_ne _ hz, slope_def_field]
      rw [hz_ev, dslope_of_ne _ hz, slope_def_field]
      exact ((hloc.tendsto_at (Set.mem_univ z)).sub
        (hloc.tendsto_at (Set.mem_univ (t m)))).div_const (z - t m)
  exact hnum.div hden hden_ne

/-- For any real sequence `t : ℤ → ℝ`, `Complex.nonharmonicProd (fun n ↦ (t n : ℂ))` takes real
values on the real axis (`im = 0`). -/
theorem nonharmonicProd_ofReal_im (t : ℤ → ℝ) (x : ℝ) :
    (nonharmonicProd (fun n ↦ (t n : ℂ)) (x : ℂ)).im = 0 := by
  rw [nonharmonicProd_apply]
  let r : ℕ+ → ℝ := fun n ↦ (1 - x / t n) * (1 - x / t (-n))
  have hfun : (fun n : ℕ+ ↦ nonharmonicPairFactor (fun m ↦ (t m : ℂ)) n (x : ℂ)) =
      fun n : ℕ+ ↦ (r n : ℂ) := by
    ext n; rw [nonharmonicPairFactor_apply]; push_cast [r]; rfl
  have him_prod : (∏' n : ℕ+, nonharmonicPairFactor (fun m ↦ (t m : ℂ)) n (x : ℂ)).im = 0 := by
    rw [hfun]
    by_cases hmul : Multipliable (fun n : ℕ+ ↦ (r n : ℂ))
    · have him : Tendsto (fun s : Finset ℕ+ ↦ (∏ n ∈ s, (r n : ℂ)).im) atTop
          (𝓝 (∏' n : ℕ+, (r n : ℂ)).im) :=
        (Complex.continuous_im.tendsto _).comp hmul.hasProd
      have hzero : (fun s : Finset ℕ+ ↦ (∏ n ∈ s, (r n : ℂ)).im) = fun _ ↦ 0 := by
        ext s; rw [← Complex.ofReal_prod, Complex.ofReal_im]
      rw [hzero] at him
      exact tendsto_nhds_unique him tendsto_const_nhds
    · rw [tprod_eq_one_of_not_multipliable hmul, Complex.one_im]
  have hsub : ((x : ℂ) - (t 0 : ℂ)).im = 0 := by rw [← Complex.ofReal_sub, Complex.ofReal_im]
  rw [Complex.mul_im, hsub, him_prod, zero_mul, mul_zero, add_zero]

/-- For a real sequence `t : ℤ → ℝ` satisfying nonvanishing away from `0` and bounded integer
perturbation, the complex derivative of `Complex.nonharmonicProd (fun n ↦ (t n : ℂ))` along the
real axis has zero imaginary part. -/
theorem deriv_nonharmonicProd_ofReal_im {t : ℤ → ℝ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, |t n - (n : ℝ)| ≤ M)
    (x : ℝ) :
    (deriv (nonharmonicProd fun n ↦ (t n : ℂ)) (x : ℂ)).im = 0 := by
  obtain ⟨M, hM⟩ := htbd
  have ht0C : ∀ n : ℤ, n ≠ 0 → (t n : ℂ) ≠ 0 := fun n hn ↦ Complex.ofReal_ne_zero.mpr (ht0 n hn)
  have htbdC : ∃ M : ℝ, ∀ n : ℤ, ‖(t n : ℂ) - (n : ℂ)‖ ≤ M := ⟨M, fun n ↦ by
    simpa [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hM n⟩
  have hdC := (differentiable_nonharmonicProd ht0C htbdC (x : ℂ)).hasDerivAt
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdC.comp_ofReal
  have him_fun : (⇑Complex.imCLM ∘ fun y : ℝ ↦ nonharmonicProd (fun n ↦ (t n : ℂ)) (y : ℂ)) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦ nonharmonicProd_ofReal_im t y
  rw [him_fun] at him
  have heq : (deriv (nonharmonicProd fun n ↦ (t n : ℂ)) (x : ℂ)).im = (0 : ℝ) := by
    simpa using him.unique (hasDerivAt_const x (0 : ℝ))
  exact heq

/-- Real-axis derivative identity: for a real sequence `t : ℤ → ℝ` satisfying nonvanishing away
from `0` and bounded integer perturbation, the complex derivative at `x : ℝ` equals the cast of
the real derivative of `y ↦ (nonharmonicProd (fun n ↦ (t n : ℂ)) y).re`. -/
theorem deriv_nonharmonicProd_ofReal {t : ℤ → ℝ}
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) (htbd : ∃ M : ℝ, ∀ n : ℤ, |t n - (n : ℝ)| ≤ M)
    (x : ℝ) :
    deriv (nonharmonicProd fun n ↦ (t n : ℂ)) (x : ℂ) =
      ((deriv (fun y : ℝ ↦ (nonharmonicProd (fun n ↦ (t n : ℂ)) (y : ℂ)).re) x : ℝ) : ℂ) := by
  obtain ⟨M, hM⟩ := htbd
  have ht0C : ∀ n : ℤ, n ≠ 0 → (t n : ℂ) ≠ 0 := fun n hn ↦ Complex.ofReal_ne_zero.mpr (ht0 n hn)
  have htbdC : ∃ M : ℝ, ∀ n : ℤ, ‖(t n : ℂ) - (n : ℂ)‖ ≤ M := ⟨M, fun n ↦ by
    simpa [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hM n⟩
  have hdC := (differentiable_nonharmonicProd ht0C htbdC (x : ℂ)).hasDerivAt
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdC.comp_ofReal
  have hre_fun : (⇑Complex.reCLM ∘ fun y : ℝ ↦ nonharmonicProd (fun n ↦ (t n : ℂ)) (y : ℂ)) =
      fun y : ℝ ↦ (nonharmonicProd (fun n ↦ (t n : ℂ)) (y : ℂ)).re := rfl
  rw [hre_fun] at hre
  have him0 := deriv_nonharmonicProd_ofReal_im ht0 ⟨M, hM⟩ x
  have hre_eq : (deriv (nonharmonicProd fun n ↦ (t n : ℂ)) (x : ℂ)).re =
      deriv (fun y : ℝ ↦ (nonharmonicProd (fun n ↦ (t n : ℂ)) (y : ℂ)).re) x := by
    rw [← Complex.reCLM_apply]
    exact hre.deriv.symm
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact hre_eq
  · rw [Complex.ofReal_im]
    exact him0

end DSlopeAndRealAxis

/-! ### 4. Positive and sharpness witnesses -/

section Witnesses

/-- Positive shift witness: shifting only the origin node `0` to `D : ℂ` produces
`(z - D) * PaperLib.Complex.sinc (Real.pi * z)`. -/
theorem nonharmonicProd_single_shift (D z : ℂ) :
    nonharmonicProd (fun n : ℤ ↦ if n = 0 then D else (n : ℂ)) z =
      (z - D) * PaperLib.Complex.sinc (Real.pi * z) := by
  rw [nonharmonicProd_apply]
  simp only [↓reduceIte]
  congr 1
  have hfac : (fun n : ℕ+ ↦
      nonharmonicPairFactor (fun m : ℤ ↦ if m = 0 then D else (m : ℂ)) n z) =
      fun n : ℕ+ ↦ 1 - z ^ 2 / (n : ℂ) ^ 2 := by
    ext n
    have hp_ne : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr n.ne_zero
    have hm_ne : -(n : ℤ) ≠ 0 := neg_ne_zero.mpr hp_ne
    exact nonharmonicPairFactor_eq_one_sub_sq_div
      (by simp) (by simp [hm_ne]) z
  rw [hfac, tprod_pnat_eq_tprod_succ (f := fun i : ℕ ↦ 1 - z ^ 2 / (i : ℂ) ^ 2),
    ← tprod_one_sub_sq_div_eq_sinc]
  refine tprod_congr fun i ↦ ?_
  push_cast; rfl

/-- Sharpness witness for injectivity: setting `t 2 = 1 = t 1` in
`fun n : ℤ ↦ if n = 2 then 1 else n` creates a double zero at `1`, forcing
`deriv (nonharmonicProd t) 1 = 0`. -/
theorem deriv_nonharmonicProd_collision_eq_zero :
    deriv (nonharmonicProd fun n : ℤ ↦ if n = 2 then (1 : ℂ) else (n : ℂ)) 1 = 0 := by
  let t : ℤ → ℂ := fun n ↦ if n = 2 then (1 : ℂ) else (n : ℂ)
  have ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0 := fun n hn ↦ by
    dsimp only [t]; split_ifs
    · exact one_ne_zero
    · exact Int.cast_ne_zero.mpr hn
  have htbd : ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ 1 := fun n ↦ by
    dsimp only [t]; split_ifs with h
    · subst h; norm_num
    · simp
  let K : ℂ → ℂ := fun z ↦
    ∏' n : ℕ+, if n = (1 : ℕ+) then (1 : ℂ) else if n = (2 : ℕ+) then 1 else
      nonharmonicPairFactor t n z
  have hK_diff : Differentiable ℂ K := by
    have hK_eq : K = fun z ↦ ∏' n : ℕ+,
        if (n = (1 : ℕ+) ∨ n = (2 : ℕ+)) then (1 : ℂ) else nonharmonicPairFactor t n z := by
      ext z; refine tprod_congr fun n ↦ ?_; by_cases h1 : n = (1 : ℕ+) <;> simp [h1]
    rw [hK_eq]
    exact differentiable_tprod_pairFactor_ite ht0 ⟨1, htbd⟩ (fun n ↦ n = (1 : ℕ+) ∨ n = (2 : ℕ+))
  have hprod_eq : nonharmonicProd t =
      fun z ↦ (z - 1) ^ 2 * (z * (1 + z) * (1 + z / 2) * K z) := by
    ext z
    have hmul2 : Multipliable (fun n : ℕ+ ↦ if n = (2 : ℕ+) then (1 : ℂ) else
        nonharmonicPairFactor t n z) :=
      multipliable_pairFactor_ite ht0 ⟨1, htbd⟩ (fun n ↦ n = (2 : ℕ+)) z
    have hupd2 :
        Multipliable (Function.update (fun n : ℕ+ ↦ nonharmonicPairFactor t n z) (2 : ℕ+) 1) := by
      refine hmul2.congr fun n ↦ ?_
      by_cases h2 : n = (2 : ℕ+) <;> simp [Function.update, h2]
    have hsplit2 := Multipliable.tprod_eq_mul_tprod_ite'
      (f := fun n : ℕ+ ↦ nonharmonicPairFactor t n z) (2 : ℕ+) hupd2
    have hmul1 : Multipliable (Function.update (fun n : ℕ+ ↦ if n = (2 : ℕ+) then (1 : ℂ) else
        nonharmonicPairFactor t n z) (1 : ℕ+) 1) := by
      have h12 : Multipliable (fun n : ℕ+ ↦
          if (n = (1 : ℕ+) ∨ n = (2 : ℕ+)) then (1 : ℂ) else nonharmonicPairFactor t n z) :=
        multipliable_pairFactor_ite ht0 ⟨1, htbd⟩ (fun n ↦ n = (1 : ℕ+) ∨ n = (2 : ℕ+)) z
      refine h12.congr fun n ↦ ?_
      by_cases h1 : n = (1 : ℕ+)
      · simp [Function.update, h1]
      · by_cases h2 : n = (2 : ℕ+) <;> simp [Function.update, h1, h2]
    have hsplit1 := Multipliable.tprod_eq_mul_tprod_ite'
      (f := fun n : ℕ+ ↦ if n = (2 : ℕ+) then (1 : ℂ) else nonharmonicPairFactor t n z)
      (1 : ℕ+) hmul1
    have h12 : (1 : ℕ+) ≠ (2 : ℕ+) := by decide
    have hf1 : nonharmonicPairFactor t 1 z = (1 - z) * (1 + z) := by
      have ht1 : t 1 = 1 := by simp [t]
      have htm1 : t (-1) = -1 := by simp [t]
      rw [nonharmonicPairFactor_apply]
      change (1 - z / t 1) * (1 - z / t (-1)) = (1 - z) * (1 + z)
      rw [ht1, htm1, div_one, div_neg, div_one, sub_neg_eq_add]
    have hf2 : nonharmonicPairFactor t 2 z = (1 - z) * (1 + z / 2) := by
      have ht2 : t 2 = 1 := by simp [t]
      have htm2 : t (-2) = -2 := by simp [t]
      rw [nonharmonicPairFactor_apply]
      change (1 - z / t 2) * (1 - z / t (-2)) = (1 - z) * (1 + z / 2)
      rw [ht2, htm2, div_one, div_neg, sub_neg_eq_add]
    have hK_eq : (∏' n : ℕ+, if n = (1 : ℕ+) then (1 : ℂ) else
        if n = (2 : ℕ+) then 1 else nonharmonicPairFactor t n z) = K z := rfl
    rw [nonharmonicProd_apply, show t 0 = 0 by simp [t], sub_zero, hsplit2, hsplit1]
    simp only [h12, ↓reduceIte, hK_eq]
    rw [hf1, hf2]
    ring
  let Q : ℂ → ℂ := fun z ↦ z * (1 + z) * (1 + z / 2) * K z
  have hQ_diff : DifferentiableAt ℂ Q 1 := by
    dsimp only [Q]; fun_prop
  have hsq : HasDerivAt (fun z : ℂ ↦ (z - 1) ^ 2) 0 1 := by
    have h0 := ((hasDerivAt_id (1 : ℂ)).sub_const 1).pow 2
    convert h0 using 1
    · ext w; simp
    · norm_num
  have hmul_deriv := hsq.mul hQ_diff.hasDerivAt
  have hfn : ((fun z : ℂ ↦ (z - 1) ^ 2) * Q) = fun z ↦ (z - 1) ^ 2 * Q z := rfl
  rw [hprod_eq, ← hfn, hmul_deriv.deriv]
  ring

/-- Sharpness witness packaging all standing assumptions except injectivity: there exists
`t : ℤ → ℂ` nonvanishing on `ℤ \ {0}` and within `1` of `Int.cast`, with `t 1 = t 2` and
`deriv (nonharmonicProd t) 1 = 0`. -/
theorem exists_collision_deriv_nonharmonicProd_eq_zero :
    ∃ t : ℤ → ℂ, (∀ n : ℤ, n ≠ 0 → t n ≠ 0) ∧ (∃ M : ℝ, ∀ n : ℤ, ‖t n - (n : ℂ)‖ ≤ M) ∧
      t 1 = t 2 ∧ deriv (nonharmonicProd t) 1 = 0 := by
  refine ⟨fun n : ℤ ↦ if n = 2 then (1 : ℂ) else (n : ℂ), ?_, ⟨1, ?_⟩, ?_,
    deriv_nonharmonicProd_collision_eq_zero⟩
  · intro n hn
    dsimp only; split_ifs
    · exact one_ne_zero
    · exact Int.cast_ne_zero.mpr hn
  · intro n
    dsimp only; split_ifs with h
    · subst h; norm_num
    · simp
  · norm_num

end Witnesses

end Complex
