module

public import PaperLib.NumberTheory.Analytic.DedekindAxiomA.Defs
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Deriv

import PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.NumberTheory.AbelSummation

/-!
# Ideal Zeta Function, Continuation, Euler Product, and 3-4-1 Nonvanishing under Axiom A

Under standard Lean axioms, this module develops the analytic theory of the ideal zeta function
$\zeta_D(w)$ of a Dedekind domain `D` with finite quotients (`Ring.HasFiniteQuotients D`)
satisfying Knopfmacher's Axiom A with exponent `ρ > 0`: convergence on `Re w > ρ`, meromorphic
continuation across `Re w = ρ` via `PaperLib.IsDedekindDomain.idealArithmeticSemigroup`, the
unconditional Euler product and `3-4-1` nonvanishing on `Re w ≥ ρ` away from `w = ρ`, and the
logarithmic derivative / Wiener--Ikehara boundary data.

## Main declarations

- `PaperLib.IsDedekindDomain.idealZeta`, `PaperLib.IsDedekindDomain.idealZeta_def`: the ideal zeta
  function `LSeries (fun n ↦ (idealNormCount D n : ℂ))`.
- `PaperLib.IsDedekindDomain.IsAxiomA.LSeriesSummable_idealNormCount`,
  `PaperLib.IsDedekindDomain.IsAxiomA.abscissaOfAbsConv_idealNormCount_le`,
  `PaperLib.IsDedekindDomain.IsAxiomA.summable_idealTerm_one_of_lt_re`,
  `PaperLib.IsDedekindDomain.IsAxiomA.idealZeta_eq_tsum`: convergence and ideal-indexed expansion
  on `Re w > ρ`.
- `PaperLib.IsDedekindDomain.shiftedIdealCount`, `PaperLib.IsDedekindDomain.shiftedIdealCount_def`,
  `PaperLib.IsDedekindDomain.shiftedIdealCount_zero`,
  `PaperLib.IsDedekindDomain.shiftedIdealCount_of_ne_zero`,
  `PaperLib.IsDedekindDomain.LSeries_shiftedIdealCount`: shifted coefficients `c_{D,ρ}(n)` and
  shifted `L`-series identity `LSeries (shiftedIdealCount D ρ) s = idealZeta D (s + ρ - 1)`.
- `PaperLib.IsDedekindDomain.IsAxiomA.exists_isBigO_sum_Icc_shiftedIdealCount_sub`,
  `PaperLib.IsDedekindDomain.IsAxiomA.exists_differentiableOn_eq_idealZeta_sub`: Abel summation
  remainder bound and holomorphic continuation of `ζ_D(s + ρ - 1) - ρ · κ_D / (s - 1)` to
  `Re s > r` (`r < 1`).
- `PaperLib.IsDedekindDomain.hasProd_eulerFactor_idealZeta`,
  `PaperLib.IsDedekindDomain.exp_tsum_neg_log_one_sub_eq_idealZeta`,
  `PaperLib.IsDedekindDomain.idealZeta_ne_zero_of_lt_re`,
  `PaperLib.IsDedekindDomain.norm_idealZeta_threeFourOne_ge_one`,
  `PaperLib.IsDedekindDomain.IsAxiomA.ne_zero_of_eqOn_idealZeta`: Euler product, `3-4-1` bound,
  and nonvanishing on `Re w ≥ ρ` away from `w = ρ`.
- `PaperLib.IsDedekindDomain.convolution_idealVonMangoldtNormCoeff_idealNormCount`,
  `PaperLib.IsDedekindDomain.IsAxiomA.LSeriesSummable_idealVonMangoldtNormCoeff`,
  `PaperLib.IsDedekindDomain.IsAxiomA.LSeriesHasSum_idealVonMangoldtNormCoeff`,
  `PaperLib.IsDedekindDomain.IsAxiomA.exists_continuousOn_eq_neg_deriv_idealZeta_div_sub`:
  convolution identity, logarithmic derivative series, and continuous extension of
  `-ζ_D'/ζ_D - 1/(w - ρ)` to `Re w ≥ ρ`.

## References

- J. Knopfmacher, *Abstract Analytic Number Theory*, North-Holland, 1975, Chapters 4 and 6.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Chapter II.1.
* Jihui Chen, *Weighted density bounds for covering systems over Dedekind domains*,
  arXiv:2610.35139 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.IsDedekindDomain

open _root_.IsDedekindDomain
open Asymptotics Complex Filter MeasureTheory
open scoped nonZeroDivisors Topology

/-! ### Ideal zeta function and convergence on `Re w > ρ` -/

section IdealZetaDefs

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- The ideal zeta function $\zeta_D(w) = \sum_{n=1}^{\infty} a_D(n) n^{-w}$ attached to a
Dedekind domain `D` with finite quotients. -/
noncomputable def idealZeta (w : ℂ) : ℂ :=
  LSeries (fun n ↦ (idealNormCount D n : ℂ)) w

/-- Definitional equality for `PaperLib.IsDedekindDomain.idealZeta`. -/
theorem idealZeta_def (w : ℂ) :
    idealZeta D w = LSeries (fun n ↦ (idealNormCount D n : ℂ)) w := by rfl

private theorem fiber_tsum_idealTerm_one (w : ℂ) (n : ℕ) :
    ∑' I : (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) ⁻¹' {n},
        (Ideal.absNorm ((I : (Ideal D)⁰) : Ideal D) : ℂ) ^ (-w) =
      LSeries.term (fun k ↦ (idealNormCount D k : ℂ)) w n := by
  have hset : (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) ⁻¹' {n} =
      (normFiber D n : Set ((Ideal D)⁰)) := by
    ext I
    simp [mem_normFiber]
  rw [hset, Finset.tsum_subtype' (normFiber D n)
    (fun I ↦ (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w))]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [normFiber_zero]
  · rw [LSeries.term_of_ne_zero hn, idealNormCount_def, div_eq_mul_inv, ← Complex.cpow_neg]
    calc ∑ I ∈ normFiber D n, (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)
        = ∑ _I ∈ normFiber D n, (n : ℂ) ^ (-w) :=
          Finset.sum_congr rfl fun I hI ↦ by rw [mem_normFiber.mp hI]
      _ = ((normFiber D n).card : ℂ) * (n : ℂ) ^ (-w) := by
          rw [Finset.sum_const, nsmul_eq_mul]

end IdealZetaDefs

section Convergence

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private theorem isBigO_sum_Icc_norm_idealNormCount {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖(idealNormCount D k : ℂ)‖) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ρ := by
  have hsum (n : ℕ) :
      ∑ k ∈ Finset.Icc 1 n, ‖(idealNormCount D k : ℂ)‖ = (idealCount D n : ℝ) := by
    have hfloor : ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ)⌋₊, idealNormCount D k = idealCount D n :=
      sum_Icc_idealNormCount_eq_idealCount D n.cast_nonneg
    rw [Nat.floor_natCast] at hfloor
    simp_rw [Complex.norm_natCast, ← Nat.cast_sum, hfloor]
  simp_rw [hsum]
  exact hA.idealCount_isBigO_rpow.comp_tendsto tendsto_natCast_atTop_atTop

/-- Under Axiom A with exponent `ρ`, the `L`-series of `idealNormCount D` converges absolutely on
`Re w > ρ`. -/
theorem IsAxiomA.LSeriesSummable_idealNormCount {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) :
    LSeriesSummable (fun n ↦ (idealNormCount D n : ℂ)) w := by
  have hρ : 0 ≤ ρ := ((isAxiomA_iff D ρ).mp hA).1.le
  exact LSeriesSummable_of_sum_norm_bigO (isBigO_sum_Icc_norm_idealNormCount hA) hρ hw

/-- Under Axiom A with exponent `ρ`, the abscissa of absolute convergence of `idealNormCount D` is
at most `ρ`. -/
theorem IsAxiomA.abscissaOfAbsConv_idealNormCount_le {ρ : ℝ} (hA : IsAxiomA D ρ) :
    LSeries.abscissaOfAbsConv (fun n ↦ (idealNormCount D n : ℂ)) ≤ ρ :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    hA.LSeriesSummable_idealNormCount (by simpa using hy)

/-- Under Axiom A with exponent `ρ`, the ideal-indexed series `∑_{I ≠ 0} N(I)^{-w}` converges
absolutely on `Re w > ρ`, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.summable_norm_cpow_neg`. -/
theorem IsAxiomA.summable_idealTerm_one_of_lt_re {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) :
    Summable (fun I : (Ideal D)⁰ ↦ (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)) := by
  obtain ⟨η, -, hS⟩ := hA.satisfiesAxiomA
  simpa only [idealArithmeticSemigroup_norm, Complex.ofReal_natCast] using
    hS.summable_norm_cpow_neg hw

/-- Under Axiom A with exponent `ρ`, `idealZeta D w` equals the ideal-indexed sum
`∑' I : (Ideal D)⁰, (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)` on `Re w > ρ`. -/
theorem IsAxiomA.idealZeta_eq_tsum {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ} (hw : ρ < w.re) :
    idealZeta D w = ∑' I : (Ideal D)⁰, (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w) := by
  have hsum := hA.summable_idealTerm_one_of_lt_re hw
  have hfib := hsum.hasSum.tsum_fiberwise fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)
  have hL : LSeriesHasSum (fun n ↦ (idealNormCount D n : ℂ)) w
      (∑' I : (Ideal D)⁰, (Ideal.absNorm (I : Ideal D) : ℂ) ^ (-w)) := by
    refine hfib.congr_fun fun n ↦ (fiber_tsum_idealTerm_one D w n).symm
  rw [idealZeta_def]
  exact hL.LSeries_eq

private theorem IsAxiomA.idealZeta_eq_semigroupZeta {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) :
    idealZeta D w = NumberTheory.semigroupZeta (idealArithmeticSemigroup D) w := by
  rw [hA.idealZeta_eq_tsum hw, NumberTheory.semigroupZeta_def]
  simp only [idealArithmeticSemigroup_norm, Complex.ofReal_natCast]

end Convergence

/-! ### Meromorphic continuation across `Re w = ρ` -/

section Continuation

section ShiftedDefs

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Coefficients shifted by `n ^ (1 - ρ)` so that `LSeries (shiftedIdealCount D ρ) s` equals
`idealZeta D (s + ρ - 1)` and has its simple pole at `s = 1`. -/
noncomputable def shiftedIdealCount (ρ : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (idealNormCount D n : ℂ) * (n : ℂ) ^ ((1 - ρ : ℝ) : ℂ)

/-- Definitional equality for `PaperLib.IsDedekindDomain.shiftedIdealCount`. -/
theorem shiftedIdealCount_def (ρ : ℝ) (n : ℕ) :
    shiftedIdealCount D ρ n =
      if n = 0 then 0 else (idealNormCount D n : ℂ) * (n : ℂ) ^ ((1 - ρ : ℝ) : ℂ) := by rfl

/-- The zeroth shifted ideal-norm coefficient is `0`. -/
@[simp]
theorem shiftedIdealCount_zero (ρ : ℝ) : shiftedIdealCount D ρ 0 = 0 := by
  rw [shiftedIdealCount_def, ite_eq_left rfl]

/-- Evaluation of `PaperLib.IsDedekindDomain.shiftedIdealCount` at positive integers. -/
@[simp]
theorem shiftedIdealCount_of_ne_zero (ρ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    shiftedIdealCount D ρ n =
      (idealNormCount D n : ℂ) * (n : ℂ) ^ ((1 - ρ : ℝ) : ℂ) := by
  rw [shiftedIdealCount_def, ite_eq_right hn]

private theorem term_shiftedIdealCount (ρ : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (shiftedIdealCount D ρ) s n =
      LSeries.term (fun k ↦ (idealNormCount D k : ℂ)) (s + ((ρ - 1 : ℝ) : ℂ)) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      shiftedIdealCount_of_ne_zero D ρ hn, mul_div_assoc, ← Complex.cpow_sub _ _ hn0]
    have hexp : ((1 - ρ : ℝ) : ℂ) - s = -(s + ((ρ - 1 : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hexp, Complex.cpow_neg, div_eq_mul_inv]

/-- The `L`-series of `shiftedIdealCount D ρ` agrees everywhere with the shifted ideal zeta
function `idealZeta D (s + (ρ - 1))`. -/
theorem LSeries_shiftedIdealCount (ρ : ℝ) (s : ℂ) :
    LSeries (shiftedIdealCount D ρ) s = idealZeta D (s + ((ρ - 1 : ℝ) : ℂ)) := by
  rw [idealZeta_def]
  exact tsum_congr (term_shiftedIdealCount D ρ s)

private theorem sum_Icc_shiftedIdealCount_eq_real (ρ : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, shiftedIdealCount D ρ k =
      ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (1 - ρ) * (idealNormCount D k : ℝ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by
    have hk1 := (Finset.mem_Icc.mp hk).1
    omega
  rw [shiftedIdealCount_of_ne_zero D ρ hk0, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_cpow k.cast_nonneg, Complex.ofReal_natCast, mul_comm]

end ShiftedDefs

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private theorem integral_rpow_neg_mul_sum_Icc_eq {ρ κ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (c : ℕ → ℝ) (hc : ∀ t : ℝ, 0 ≤ t → ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k = (idealCount D t : ℝ)) :
    ∫ t in (1 : ℝ)..n, t ^ ((1 - ρ) - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k =
      κ * ((n : ℝ) - 1) +
        ∫ t in (1 : ℝ)..n, t ^ (-ρ) * ((idealCount D t : ℝ) - κ * t ^ ρ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (-ρ)) (Set.uIcc 1 n) := by
    intro t ht
    rw [Set.uIcc_of_le hn1] at ht
    exact (Real.continuousAt_rpow_const t (-ρ) (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hS_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (-ρ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k)
      volume 1 n := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hn1]
    exact integrableOn_mul_sum_Icc c zero_le_one
      (hrpow_cont.mono (by rw [Set.uIcc_of_le hn1])).integrableOn_Icc
  have hκ_int : IntervalIntegrable (fun _ : ℝ ↦ κ) volume 1 n :=
    continuous_const.intervalIntegrable 1 n
  have hdiff_eq : Set.EqOn
      (fun t : ℝ ↦ t ^ (-ρ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k - κ)
      (fun t : ℝ ↦ t ^ (-ρ) * ((idealCount D t : ℝ) - κ * t ^ ρ))
      (Set.uIcc 1 n) := by
    intro t ht
    rw [Set.uIcc_of_le hn1] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    dsimp only
    rw [hc t ht0.le, mul_sub, ← mul_assoc, mul_comm (t ^ (-ρ)) κ, mul_assoc,
      ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one]
  have heq_lhs : ∫ t in (1 : ℝ)..n, t ^ ((1 - ρ) - 1) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k =
      ∫ t in (1 : ℝ)..n, t ^ (-ρ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show (1 - ρ) - 1 = -ρ by ring]
  rw [heq_lhs, ← intervalIntegral.integral_congr hdiff_eq,
    intervalIntegral.integral_sub hS_int hκ_int, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Abel summation remainder bound for shifted ideal counts.** Under Axiom A with exponent `ρ`,
there exists `r < 1` such that `∑_{k=1}^n idealNormCount D k * k ^ (1 - ρ) - ρ * κ_D * n =
O(n ^ r)` as `n → ∞`. -/
theorem IsAxiomA.exists_isBigO_sum_Icc_shiftedIdealCount_sub {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ r < (1 : ℝ),
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, shiftedIdealCount D ρ k -
        (ρ * axiomAConstant D ρ : ℂ) * n) =O[atTop] fun n ↦ (n : ℝ) ^ r := by
  obtain ⟨η, hη, C, hC0, hC⟩ := hA.exists_abs_sub_le
  set κ : ℝ := axiomAConstant D ρ
  set m : ℝ := max 0 (1 + η - ρ)
  have hm_nonneg : 0 ≤ m := le_max_left 0 _
  have hm_lt : m < 1 := max_lt zero_lt_one (by linarith [hη.2])
  set r : ℝ := (1 + m) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hmr : m < r := by dsimp [r]; linarith
  have hηρ_le : 1 + η - ρ ≤ r := (le_max_right 0 _).trans hmr.le
  have hηρ_sub : η - ρ ≤ r - 1 := by linarith
  refine ⟨r, hr_lt, IsBigO.of_bound (|1 - ρ| * κ + C + |1 - ρ| * (C / r)) ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let c : ℕ → ℝ := fun k ↦ (idealNormCount D k : ℝ)
  have hc_sum (t : ℝ) (ht : 0 ≤ t) :
      ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k = (idealCount D t : ℝ) := by
    rw [← Nat.cast_sum, sum_Icc_idealNormCount_eq_idealCount D ht]
  have hc_sum_nat : ∑ k ∈ Finset.Icc 1 n, c k = (idealCount D n : ℝ) := by
    simpa [Nat.floor_natCast] using hc_sum n hn0.le
  have habel := TauCeti.sum_Icc_rpow_mul_eq c (1 - ρ) (n : ℝ)
  rw [Nat.floor_natCast, hc_sum_nat,
    integral_rpow_neg_mul_sum_Icc_eq hn c hc_sum (κ := κ)] at habel
  let E : ℝ → ℝ := fun t ↦ (idealCount D t : ℝ) - κ * t ^ ρ
  have hE_n : (idealCount D n : ℝ) = κ * (n : ℝ) ^ ρ + E n := by simp [E]
  have hpow : (n : ℝ) ^ (1 - ρ) * (n : ℝ) ^ ρ = n := by
    rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one]
  have hreal_diff :
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (1 - ρ) * c k - ρ * κ * n =
        (1 - ρ) * κ + (n : ℝ) ^ (1 - ρ) * E n -
          (1 - ρ) * ∫ t in (1 : ℝ)..n, t ^ (-ρ) * E t := by
    rw [habel, hE_n]
    change (n : ℝ) ^ (1 - ρ) * (κ * (n : ℝ) ^ ρ + E n) -
        (1 - ρ) * (κ * ((n : ℝ) - 1) + ∫ t in (1 : ℝ)..n, t ^ (-ρ) * E t) - ρ * κ * n = _
    rw [mul_add, ← mul_assoc, mul_comm ((n : ℝ) ^ (1 - ρ)) κ, mul_assoc, hpow]
    ring
  have hint_bound : |∫ t in (1 : ℝ)..n, t ^ (-ρ) * E t| ≤ (C / r) * (n : ℝ) ^ r := by
    have hI : ∫ t in (1 : ℝ)..n, |t ^ (-ρ) * E t| ≤ ∫ t in (1 : ℝ)..n, C * t ^ (r - 1) := by
      have hmaj_cont : ContinuousOn (fun t : ℝ ↦ C * t ^ (r - 1)) (Set.Icc 1 n) :=
        continuousOn_const.mul fun t ht ↦
          (Real.continuousAt_rpow_const t (r - 1) (Or.inl (by linarith [ht.1]))).continuousWithinAt
      refine intervalIntegral.integral_mono_on hn1 ?_ (hmaj_cont.intervalIntegrable_of_Icc hn1)
        fun t ht ↦ ?_
      · have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (-ρ)) (Set.Icc 1 n) := fun t ht ↦
          (Real.continuousAt_rpow_const t (-ρ) (Or.inl (by linarith [ht.1]))).continuousWithinAt
        have hS_int : IntegrableOn (fun t : ℝ ↦ t ^ (-ρ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k)
            (Set.Icc 1 n) := integrableOn_mul_sum_Icc c zero_le_one hrpow_cont.integrableOn_Icc
        have hmul_int : IntegrableOn (fun t : ℝ ↦ t ^ (-ρ) * E t) (Set.Icc 1 n) := by
          refine IntegrableOn.congr_fun
            (hS_int.sub ((continuousOn_const (c := κ)).integrableOn_Icc)) (fun t ht ↦ ?_)
            measurableSet_Icc
          have ht0 : 0 < t := by linarith [ht.1]
          dsimp only [Pi.sub_apply]
          rw [hc_sum t ht0.le]
          simp only [E]
          rw [mul_sub, ← mul_assoc, mul_comm (t ^ (-ρ)) κ, mul_assoc, ← Real.rpow_add ht0,
            neg_add_cancel, Real.rpow_zero, mul_one]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hn1).mpr hmul_int.abs
      · have ht0 : 0 < t := by linarith [ht.1]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
        calc t ^ (-ρ) * |E t|
            ≤ t ^ (-ρ) * (C * t ^ η) :=
              mul_le_mul_of_nonneg_left (hC t ht.1) (Real.rpow_nonneg ht0.le _)
          _ = C * t ^ (η - ρ) := by
              rw [← mul_assoc, mul_comm (t ^ (-ρ)) C, mul_assoc, ← Real.rpow_add ht0,
                neg_add_eq_sub]
          _ ≤ C * t ^ (r - 1) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.1 hηρ_sub) hC0
    have hI_val : ∫ t in (1 : ℝ)..n, C * t ^ (r - 1) = C * (((n : ℝ) ^ r - 1) / r) := by
      have h0 : (0 : ℝ) ∉ Set.uIcc 1 (n : ℝ) := by
        rw [Set.uIcc_of_le hn1]; exact fun h ↦ by linarith [h.1]
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0⟩),
        Real.one_rpow, sub_add_cancel]
    have hI_le : C * (((n : ℝ) ^ r - 1) / r) ≤ (C / r) * (n : ℝ) ^ r := by
      calc C * (((n : ℝ) ^ r - 1) / r)
          ≤ C * ((n : ℝ) ^ r / r) := by gcongr; linarith
        _ = (C / r) * (n : ℝ) ^ r := by ring
    exact (intervalIntegral.abs_integral_le_integral_abs hn1).trans (hI.trans (hI_val ▸ hI_le))
  have h1 : |(1 - ρ) * κ| ≤ (|1 - ρ| * κ) * (n : ℝ) ^ r := by
    rw [abs_mul, abs_of_nonneg hA.axiomAConstant_pos.le]
    exact le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hA.axiomAConstant_pos.le)
      (Real.one_le_rpow hn1 hr_pos.le)
  have h2 : |(n : ℝ) ^ (1 - ρ) * E n| ≤ C * (n : ℝ) ^ r := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn0.le _)]
    calc (n : ℝ) ^ (1 - ρ) * |E n|
        ≤ (n : ℝ) ^ (1 - ρ) * (C * (n : ℝ) ^ η) :=
          mul_le_mul_of_nonneg_left (hC n hn1) (Real.rpow_nonneg hn0.le _)
      _ = C * (n : ℝ) ^ (1 + η - ρ) := by
          rw [← mul_assoc, mul_comm ((n : ℝ) ^ (1 - ρ)) C, mul_assoc, ← Real.rpow_add hn0,
            show (1 - ρ) + η = 1 + η - ρ by ring]
      _ ≤ C * (n : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hηρ_le) hC0
  have h3 : |(1 - ρ) * ∫ t in (1 : ℝ)..n, t ^ (-ρ) * E t| ≤ (|1 - ρ| * (C / r)) * (n : ℝ) ^ r := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hint_bound (abs_nonneg _)
  have hcast : ∑ k ∈ Finset.Icc 1 n, shiftedIdealCount D ρ k - (ρ * κ : ℂ) * n =
      ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (1 - ρ) * c k - ρ * κ * n : ℝ) : ℂ) := by
    rw [sum_Icc_shiftedIdealCount_eq_real, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, hreal_diff,
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le r)]
  have htri1 := abs_sub ((1 - ρ) * κ + (n : ℝ) ^ (1 - ρ) * E n)
    ((1 - ρ) * ∫ t in (1 : ℝ)..n, t ^ (-ρ) * E t)
  have htri2 := abs_add_le ((1 - ρ) * κ) ((n : ℝ) ^ (1 - ρ) * E n)
  linarith [htri1, htri2, h1, h2, h3]

/-- **Meromorphic continuation across `Re w = ρ`.** Under Axiom A with exponent `ρ`, there exists
`r < 1` and a function holomorphic on `Re s > r` agreeing with
`idealZeta D (s + ρ - 1) - (ρ * axiomAConstant D ρ) / (s - 1)` on `Re s > 1`, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.exists_differentiableOn_semigroupZeta_sub`. -/
theorem IsAxiomA.exists_differentiableOn_eq_idealZeta_sub {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ r < (1 : ℝ), ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {s : ℂ | r < s.re} ∧
        ∀ s : ℂ, 1 < s.re →
          G s = idealZeta D (s + ((ρ - 1 : ℝ) : ℂ)) -
            ((ρ * axiomAConstant D ρ : ℝ) : ℂ) / (s - 1) := by
  obtain ⟨η, hη, hS⟩ := hA.satisfiesAxiomA
  obtain ⟨H, hH, hH_eq⟩ := hS.exists_differentiableOn_semigroupZeta_sub
  set c : ℂ := ((ρ - 1 : ℝ) : ℂ)
  refine ⟨1 + η - ρ, by linarith [hη.2], fun s ↦ H (s + c), ?_, fun s hs ↦ ?_⟩
  · refine hH.comp (differentiableOn_id.add_const c) fun s hs ↦ ?_
    change η < (s + c).re
    rw [Set.mem_ofPred_eq] at hs
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  · have hw : ρ < (s + c).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      linarith
    dsimp only
    rw [hH_eq (s + c) hw, hA.idealZeta_eq_semigroupZeta hw]
    have hden : s + c - (ρ : ℂ) = s - 1 := by
      simp only [c]
      push_cast
      ring
    rw [hden, mul_comm (axiomAConstant D ρ) ρ]

end Continuation

/-! ### Euler product, nonvanishing on `Re w > ρ`, and 3-4-1 nonvanishing on `Re w = ρ` -/

section EulerProductAndThreeFourOne

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private theorem norm_absNorm_cpow_neg_lt_one (P : HeightOneSpectrum D) {w : ℂ} (hw : 0 < w.re) :
    ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-w)‖ < 1 := by
  have hP2 : 2 ≤ P.asIdeal.absNorm := two_le_absNorm_asIdeal P
  have hP0 : 0 < P.asIdeal.absNorm := by omega
  have hP1 : (1 : ℝ) < P.asIdeal.absNorm := by exact_mod_cast (by omega : 1 < P.asIdeal.absNorm)
  rw [Complex.norm_natCast_cpow_of_pos hP0, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hP1 (neg_lt_zero.mpr hw)

private theorem one_sub_absNorm_cpow_neg_ne_zero (P : HeightOneSpectrum D) {w : ℂ}
    (hw : 0 < w.re) :
    1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w) ≠ 0 := fun h ↦ by
  have hlt := norm_absNorm_cpow_neg_lt_one P hw
  rw [sub_eq_zero] at h
  rw [← h] at hlt
  simp at hlt

/-- **Exponential Euler product of `idealZeta D`.** Under Axiom A with exponent `ρ`, on
`Re w > ρ` the exponential of `∑' P, -log (1 - N(P)^{-w})` equals `idealZeta D w`, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.exp_tsum_neg_log_one_sub_eq_semigroupZeta`. -/
theorem exp_tsum_neg_log_one_sub_eq_idealZeta {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) :
    Complex.exp (∑' P : HeightOneSpectrum D,
      -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w))) = idealZeta D w := by
  obtain ⟨η, -, hS⟩ := hA.satisfiesAxiomA
  let f : (idealArithmeticSemigroup D).primes → ℂ := fun p ↦
    -Complex.log (1 - ((idealArithmeticSemigroup D).norm p.val : ℂ) ^ (-w))
  calc Complex.exp (∑' P : HeightOneSpectrum D,
        -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w)))
      = Complex.exp (∑' p : (idealArithmeticSemigroup D).primes, f p) :=
        congrArg Complex.exp ((heightOneSpectrumEquivPrimes D).tsum_eq f)
    _ = NumberTheory.semigroupZeta (idealArithmeticSemigroup D) w :=
        hS.exp_tsum_neg_log_one_sub_eq_semigroupZeta hw
    _ = idealZeta D w := (hA.idealZeta_eq_semigroupZeta hw).symm

/-- **The analytic Euler product of `idealZeta D`.** Under Axiom A with exponent `ρ`, on
`Re w > ρ` the local Euler factors `(1 - N(P)^{-w})⁻¹` multiply unconditionally to
`idealZeta D w`. -/
theorem hasProd_eulerFactor_idealZeta {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ} (hw : ρ < w.re) :
    HasProd (fun P : HeightOneSpectrum D ↦ (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w))⁻¹)
      (idealZeta D w) := by
  have hw0 : 0 < w.re := ((isAxiomA_iff D ρ).mp hA).1.trans hw
  have hsumP : Summable fun P : HeightOneSpectrum D ↦
      -((Ideal.absNorm P.asIdeal : ℂ) ^ (-w)) := by
    refine ((hA.summable_idealTerm_one_of_lt_re hw).comp_injective
      HeightOneSpectrum.primeIdealPow_one_injective).neg.congr fun P ↦ ?_
    simp [HeightOneSpectrum.coe_primeIdealPow]
  have hlog : Summable fun P : HeightOneSpectrum D ↦
      -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-w)) :=
    (Complex.summable_log_one_add_of_summable hsumP).neg.congr fun P ↦ by
      simp [sub_eq_add_neg]
  rw [← exp_tsum_neg_log_one_sub_eq_idealZeta hA hw]
  refine hlog.hasSum.cexp.congr_fun fun P ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Complex.exp_neg, Complex.exp_log (one_sub_absNorm_cpow_neg_ne_zero P hw0)]

/-- Under Axiom A with exponent `ρ`, `idealZeta D w ≠ 0` on the half-plane `Re w > ρ`, transferred
from `NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.semigroupZeta_ne_zero`. -/
theorem idealZeta_ne_zero_of_lt_re {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ} (hw : ρ < w.re) :
    idealZeta D w ≠ 0 := by
  obtain ⟨η, -, hS⟩ := hA.satisfiesAxiomA
  rw [hA.idealZeta_eq_semigroupZeta hw]
  exact hS.semigroupZeta_ne_zero hw

/-- **The `3-4-1` bound for `idealZeta D`.** Under Axiom A with exponent `ρ`, for every real
`σ > ρ` and `t : ℝ`, `1 ≤ ‖ζ_D(σ) ^ 3 * ζ_D(σ + it) ^ 4 * ζ_D(σ + 2it)‖`, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.norm_semigroupZeta_threeFourOne_ge_one`. -/
theorem norm_idealZeta_threeFourOne_ge_one {ρ : ℝ} (hA : IsAxiomA D ρ) {σ : ℝ} (hσ : ρ < σ)
    (t : ℝ) :
    1 ≤ ‖idealZeta D (σ : ℂ) ^ 3 * idealZeta D ((σ : ℂ) + Complex.I * t) ^ 4 *
      idealZeta D ((σ : ℂ) + 2 * Complex.I * t)‖ := by
  obtain ⟨η, -, hS⟩ := hA.satisfiesAxiomA
  rw [hA.idealZeta_eq_semigroupZeta (by simpa using hσ),
    hA.idealZeta_eq_semigroupZeta (by simpa using hσ),
    hA.idealZeta_eq_semigroupZeta (by simpa using hσ)]
  exact hS.norm_semigroupZeta_threeFourOne_ge_one hσ t

/-- **Boundary nonvanishing on `Re w = ρ`.** Under Axiom A with exponent `ρ`, any continuation `f`
of `idealZeta D` from `Re z > ρ` that is complex differentiable at `w` with `w.re = ρ` and
`w ≠ ρ` satisfies `f w ≠ 0`, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.exists_meromorphicExtension_semigroupZeta`. -/
theorem IsAxiomA.ne_zero_of_eqOn_idealZeta {ρ : ℝ} (hA : IsAxiomA D ρ) {f : ℂ → ℂ} {w : ℂ}
    (hw : w.re = ρ) (hwρ : w ≠ (ρ : ℂ)) (hf : DifferentiableAt ℂ f w)
    (hfζ : Set.EqOn f (idealZeta D) {z : ℂ | ρ < z.re}) : f w ≠ 0 := by
  obtain ⟨η, hη, hS⟩ := hA.satisfiesAxiomA
  obtain ⟨Z, hZ_diff, hZ_eq, -, hZ_ne⟩ := hS.exists_meromorphicExtension_semigroupZeta
  have hopen : IsOpen ({z : ℂ | η < z.re} \ {(ρ : ℂ)}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hw_mem : w ∈ {z : ℂ | η < z.re} \ {(ρ : ℂ)} :=
    ⟨by change η < w.re; linarith [hη.2], hwρ⟩
  have hZ_cont : ContinuousAt Z w := (hZ_diff.differentiableAt (hopen.mem_nhds hw_mem)).continuousAt
  have htend : Tendsto (fun ε : ℝ ↦ w + (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ w + (ε : ℂ)) 0 :=
      continuousAt_const.add Complex.continuous_ofReal.continuousAt
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have heq : f w = Z w := tendsto_nhds_unique (hf.continuousAt.tendsto.comp htend)
    ((hZ_cont.tendsto.comp htend).congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by
      have hre : ρ < (w + (ε : ℂ)).re := by
        rw [Complex.add_re, Complex.ofReal_re, hw]
        linarith
      dsimp only [Function.comp_apply]
      rw [hfζ hre, hA.idealZeta_eq_semigroupZeta hre, hZ_eq _ hre]))
  rw [heq]
  exact hZ_ne w hw.ge hwρ

end EulerProductAndThreeFourOne

/-! ### Logarithmic derivative and Wiener--Ikehara boundary data -/

section Convolution

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- **Dirichlet convolution identity for the ideal von Mangoldt coefficients:**
`(idealVonMangoldtNormCoeff D) ⍟ (idealNormCount D) = logMul (idealNormCount D)`. -/
theorem convolution_idealVonMangoldtNormCoeff_idealNormCount :
    LSeries.convolution (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ))
        (fun n ↦ (idealNormCount D n : ℂ)) =
      LSeries.logMul (fun n ↦ (idealNormCount D n : ℂ)) := by
  classical
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.logMul]
  · have hreal :
        ∑ p ∈ n.divisorsAntidiagonal,
            idealVonMangoldtNormCoeff D p.1 * (idealNormCount D p.2 : ℝ) =
          (idealNormCount D n : ℝ) * Real.log n := by
      have h1 :
          ∑ p ∈ n.divisorsAntidiagonal,
              idealVonMangoldtNormCoeff D p.1 * (idealNormCount D p.2 : ℝ) =
            ∑ x ∈ n.divisorsAntidiagonal.sigma
                (fun p ↦ normFiber D p.1 ×ˢ normFiber D p.2),
              idealVonMangoldt D x.2.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_product, idealVonMangoldtNormCoeff_def, idealNormCount_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((normFiber D p.2).card : ℝ)]
      have h2 :
          (idealNormCount D n : ℝ) * Real.log n =
            ∑ y ∈ (normFiber D n).sigma idealDivisorsAntidiagonal,
              idealVonMangoldt D y.2.1 := by
        rw [Finset.sum_sigma, idealNormCount_def, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        rw [← mem_normFiber.mp hI, ← sum_idealVonMangoldt_dvd_eq_log_absNorm I]
      rw [h1, h2]
      refine Finset.sum_bij (fun x _ ↦ ⟨x.2.1 * x.2.2, x.2⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro ⟨⟨a, b⟩, ⟨B, C⟩⟩ hx
        rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_product, mem_normFiber,
          mem_normFiber] at hx
        rw [Finset.mem_sigma, mem_normFiber, mem_idealDivisorsAntidiagonal]
        refine ⟨?_, rfl⟩
        rw [Submonoid.coe_mul, map_mul, hx.2.1, hx.2.2, hx.1.1]
      · rintro ⟨⟨a₁, b₁⟩, ⟨B₁, C₁⟩⟩ hx₁ ⟨⟨a₂, b₂⟩, ⟨B₂, C₂⟩⟩ hx₂ heq
        rw [Finset.mem_sigma, Finset.mem_product, mem_normFiber, mem_normFiber] at hx₁ hx₂
        have hBC : (B₁, C₁) = (B₂, C₂) := by simpa using congrArg Sigma.snd heq
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hBC
        have ha : a₁ = a₂ := hx₁.2.1.symm.trans hx₂.2.1
        have hb : b₁ = b₂ := hx₁.2.2.symm.trans hx₂.2.2
        cases ha
        cases hb
        rfl
      · rintro ⟨I, ⟨B, C⟩⟩ hy
        rw [Finset.mem_sigma, mem_normFiber, mem_idealDivisorsAntidiagonal] at hy
        refine ⟨⟨(Ideal.absNorm (B : Ideal D), Ideal.absNorm (C : Ideal D)), (B, C)⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_product, mem_normFiber,
            mem_normFiber]
          refine ⟨⟨?_, hn⟩, rfl, rfl⟩
          rw [← map_mul, ← Submonoid.coe_mul, hy.2, hy.1]
        · rw [hy.2]
    rw [LSeries.convolution_def, LSeries.logMul, ← Complex.natCast_log,
      ← Complex.ofReal_natCast, mul_comm ((Real.log n : ℝ) : ℂ), ← Complex.ofReal_mul, ← hreal]
    simp

end Convolution

section LogarithmicDerivative

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Under Axiom A with exponent `ρ`, the `L`-series of `idealVonMangoldtNormCoeff D` converges
absolutely on `Re w > ρ`. -/
theorem IsAxiomA.LSeriesSummable_idealVonMangoldtNormCoeff {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) :
    LSeriesSummable (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ)) w := by
  set δ : ℝ := (w.re - ρ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set σ : ℝ := ρ + δ
  have hσρ : ρ < (σ : ℂ).re := by
    simp only [Complex.ofReal_re, σ]
    linarith
  have hwσ : w.re = σ + δ := by
    dsimp [σ, δ]
    ring
  have hsumσ := summable_norm_iff.mpr (hA.LSeriesSummable_idealNormCount hσρ)
  refine (hsumσ.mul_left δ⁻¹).of_norm_bounded fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcoeff : idealVonMangoldtNormCoeff D n ≤ (idealNormCount D n : ℝ) * Real.log n := by
      rw [idealVonMangoldtNormCoeff_def, idealNormCount_def]
      calc ∑ I ∈ normFiber D n, idealVonMangoldt D I
          ≤ ∑ _I ∈ normFiber D n, Real.log n := by
            refine Finset.sum_le_sum fun I hI ↦ ?_
            have hle := idealVonMangoldt_le_log_absNorm I
            rwa [mem_normFiber.mp hI] at hle
        _ = ((normFiber D n).card : ℝ) * Real.log n := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hlog : Real.log n ≤ (n : ℝ) ^ δ / δ := Real.log_le_rpow_div n.cast_nonneg hδ
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn,
      Complex.norm_real, Real.norm_of_nonneg (idealVonMangoldtNormCoeff_nonneg D n),
      Complex.norm_natCast, Complex.ofReal_re]
    calc idealVonMangoldtNormCoeff D n / (n : ℝ) ^ w.re
        ≤ ((idealNormCount D n : ℝ) * Real.log n) / (n : ℝ) ^ w.re := by gcongr
      _ ≤ ((idealNormCount D n : ℝ) * ((n : ℝ) ^ δ / δ)) / (n : ℝ) ^ w.re := by gcongr
      _ = δ⁻¹ * ((idealNormCount D n : ℝ) / (n : ℝ) ^ σ) := by
          rw [hwσ, Real.rpow_add hn0]
          field_simp

/-- Under Axiom A with exponent `ρ`, the `L`-series of `idealVonMangoldtNormCoeff D` sums to
`-deriv (idealZeta D) w / idealZeta D w` on `Re w > ρ`. -/
theorem IsAxiomA.LSeriesHasSum_idealVonMangoldtNormCoeff {ρ : ℝ} (hA : IsAxiomA D ρ) {w : ℂ}
    (hw : ρ < w.re) :
    LSeriesHasSum (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ)) w
      (-deriv (idealZeta D) w / idealZeta D w) := by
  have hΛ : LSeriesSummable (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ)) w :=
    hA.LSeriesSummable_idealVonMangoldtNormCoeff hw
  have ha : LSeriesSummable (fun n ↦ (idealNormCount D n : ℂ)) w :=
    hA.LSeriesSummable_idealNormCount hw
  have hconv : LSeries (LSeries.convolution (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ))
      (fun n ↦ (idealNormCount D n : ℂ))) w =
      LSeries (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ)) w * idealZeta D w := by
    rw [LSeries_convolution' hΛ ha, idealZeta_def]
  have habs : LSeries.abscissaOfAbsConv (fun n ↦ (idealNormCount D n : ℂ)) < w.re :=
    hA.abscissaOfAbsConv_idealNormCount_le.trans_lt (by exact_mod_cast hw)
  have hderiv : deriv (idealZeta D) w =
      -LSeries (LSeries.logMul (fun n ↦ (idealNormCount D n : ℂ))) w := by
    rw [funext (idealZeta_def D), LSeries_deriv habs]
  have hmul : LSeries (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ)) w * idealZeta D w =
      -deriv (idealZeta D) w := by
    rw [← hconv, convolution_idealVonMangoldtNormCoeff_idealNormCount, hderiv, neg_neg]
  have heq : LSeries (fun n ↦ (idealVonMangoldtNormCoeff D n : ℂ)) w =
      -deriv (idealZeta D) w / idealZeta D w :=
    eq_div_of_mul_eq (idealZeta_ne_zero_of_lt_re hA hw) hmul
  exact heq ▸ hΛ.LSeriesHasSum

/-- **Boundary data for the Wiener--Ikehara theorem under Axiom A.** Under Axiom A with exponent
`ρ`, `-deriv (idealZeta D) w / idealZeta D w - 1 / (w - ρ)` extends from `Re w > ρ` to a function
continuous on `Re w ≥ ρ`, transferred from
`NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.exists_meromorphicExtension_semigroupZeta`. -/
theorem IsAxiomA.exists_continuousOn_eq_neg_deriv_idealZeta_div_sub {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ G : ℂ → ℂ, ContinuousOn G {w : ℂ | ρ ≤ w.re} ∧
      ∀ w : ℂ, ρ < w.re → G w = -deriv (idealZeta D) w / idealZeta D w - 1 / (w - (ρ : ℂ)) := by
  obtain ⟨η, hη, hS⟩ := hA.satisfiesAxiomA
  obtain ⟨Z, _, hZ_eq, ⟨H, hH_diff, hZ_H⟩, hZ_ne⟩ := hS.exists_meromorphicExtension_semigroupZeta
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  set κ₀ : ℂ := ((axiomAConstant D ρ * ρ : ℝ) : ℂ)
  set U : Set ℂ := {s : ℂ | η < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsubU : {s : ℂ | ρ ≤ s.re} ⊆ U := fun _ hs ↦ hη.2.trans_le hs
  set W : ℂ → ℂ := fun s ↦ (s - (ρ : ℂ)) * H s + κ₀
  have hW : DifferentiableOn ℂ W U := ((differentiableOn_id.sub_const _).mul hH_diff).add_const κ₀
  have hW_eq {z : ℂ} (hz : z ≠ (ρ : ℂ)) : W z = (z - (ρ : ℂ)) * Z z := by
    dsimp only [W]
    rw [hZ_H z]
    field_simp [sub_ne_zero.mpr hz]
  have hW0 {s : ℂ} (hs : ρ ≤ s.re) : W s ≠ 0 := by
    rcases eq_or_ne s (ρ : ℂ) with rfl | hsρ
    · have hpos : 0 < axiomAConstant D ρ * ρ := mul_pos hA.axiomAConstant_pos hρ
      simpa [W, κ₀] using Complex.ofReal_ne_zero.mpr hpos.ne'
    · rw [hW_eq hsρ]
      exact mul_ne_zero (sub_ne_zero.mpr hsρ) (hZ_ne s hs hsρ)
  refine ⟨fun w ↦ -logDeriv W w, ?_, fun w hw ↦ ?_⟩
  · have hcont : ContinuousOn (fun w : ℂ ↦ -deriv W w / W w) {w : ℂ | ρ ≤ w.re} :=
      ((hW.deriv hU).continuousOn.mono hsubU).neg.div (hW.continuousOn.mono hsubU)
        fun _ hs ↦ hW0 hs
    refine hcont.congr fun w _ ↦ ?_
    simp [logDeriv_apply, neg_div]
  · have hwρ : w - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hw
    have hw_ne : w ≠ (ρ : ℂ) := sub_ne_zero.mp hwρ
    have hW_at : DifferentiableAt ℂ W w := hW.differentiableAt (hU.mem_nhds (hsubU hw.le))
    have hL : logDeriv (idealZeta D) w =
        logDeriv (W / fun z ↦ z - (ρ : ℂ)) w := by
      refine (logDeriv_congr_nhds <| eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw) fun z hz ↦ ?_).eq_of_nhds
      have hz_ne : z ≠ (ρ : ℂ) := fun h ↦ by simp [h] at hz
      dsimp only [Pi.div_apply]
      rw [hA.idealZeta_eq_semigroupZeta hz, ← hZ_eq z hz, hW_eq hz_ne,
        mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz_ne)]
    have hdiv := logDeriv_div (f := W) (g := fun z : ℂ ↦ z - (ρ : ℂ)) w (hW0 hw.le) hwρ
      hW_at (differentiableAt_fun_id.sub_const (ρ : ℂ))
    dsimp only
    rw [neg_div, ← logDeriv_apply, hL, hdiv, logDeriv_apply (fun z ↦ z - (ρ : ℂ)),
      deriv_sub_const, deriv_id'']
    ring

end LogarithmicDerivative

end PaperLib.IsDedekindDomain
