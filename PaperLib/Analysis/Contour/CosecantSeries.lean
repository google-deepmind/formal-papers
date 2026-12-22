module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Fourier.Poisson.CauchyLattice
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanhSeries

/-!
# Mittag–Leffler Cosecant Partial-Fraction Series and Closed-Form Rational Summations

Building on Mathlib's cotangent expansion (`cot_series_rep'`), `TauCeti.hasSum_cotTerm_two_mul`,
and the Cauchy lattice sum `TauCeti.tsum_int_inv_sq_add_sq`, this module establishes:

1. **Mittag–Leffler cosecant partial-fraction corollaries**: combined-denominator `HasSum` and
   `tsum` representations of $\frac{\pi}{\sin(\pi w)}$ over $\mathbb{N}_+$ for
   $w \in \mathbb{C} \setminus \mathbb{Z}$, symmetric conditional convergence over $[-N, N]$, and
   failure of unconditional summability of $n \mapsto \frac{(-1)^n}{w - n}$ on $\mathbb{Z}$.
2. **Closed-form rational series evaluations**: exact hyperbolic evaluations of
   $\sum_{n \in \mathbb{Z}} \frac{1}{n^2 + a^2} = \frac{\pi \cosh(\pi a)}{a \sinh(\pi a)}$ and
   $\sum_{n \in \mathbb{Z}} \frac{(-1)^n}{n^2 + a^2} = \frac{\pi}{a \sinh(\pi a)}$ for all real
   $a > 0$.

## Main declarations

- `TauCeti.Contour.hasSum_neg_one_pow_mul_two_mul_div_sq_sub_sq`,
  `TauCeti.Contour.pi_div_sin_pi_mul_eq_inv_add_tsum_two_mul_div_sq_sub_sq`
- `TauCeti.Contour.tendsto_sum_Icc_neg_one_zpow_div_sub_pi_div_sin`,
  `TauCeti.Contour.not_summable_int_neg_one_zpow_div_sub`
- `TauCeti.Contour.hasSum_int_inv_sq_add_sq`, `TauCeti.Contour.tsum_int_inv_sq_add_sq`,
  `TauCeti.Contour.hasSum_int_neg_one_zpow_div_sq_add_sq`,
  `TauCeti.Contour.tsum_int_neg_one_zpow_div_sq_add_sq`
-/

public section

noncomputable section

open Complex Filter Topology Set

namespace TauCeti.Contour

/-! ### Mittag–Leffler cosecant partial-fraction corollaries and conditional sharpness -/

private lemma hasSum_alternating_cotTerm_aux {z : ℂ} (hz : z ∈ integerComplement) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * cotTerm z n)
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) - 1 / z) := by
  have hz₂ : z / 2 ∈ integerComplement := by
    rintro ⟨k, hk⟩
    exact hz ⟨2 * k, by push_cast; rw [hk]; ring⟩
  let f : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ (n + 1) * cotTerm z n
  have heven : HasSum (fun n : ℕ ↦ f (2 * n))
      (-((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) -
        (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * (z / 2)))) := by
    refine (TauCeti.hasSum_cotTerm_two_mul hz).neg.congr_fun fun n ↦ ?_
    have hsign : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    simp only [f, hsign, neg_one_mul]
  have hodd : HasSum (fun n : ℕ ↦ f (2 * n + 1))
      (((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z / 2)) - 1 / (z / 2)) / 2) := by
    have h := (summable_cotTerm hz₂).hasSum
    rw [← cot_series_rep' hz₂] at h
    refine (h.div_const 2).congr_fun fun n ↦ ?_
    have hsign : (-1 : ℂ) ^ ((2 * n + 1) + 1) = 1 := by
      rw [show (2 * n + 1) + 1 = 2 * (n + 1) by ring, pow_mul, neg_one_sq, one_pow]
    simp only [f, hsign, one_mul, TauCeti.cotTerm_div_two]
    ring
  have hsum : HasSum f
      (-((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) -
          (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * (z / 2))) +
        ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z / 2)) - 1 / (z / 2)) / 2) :=
    HasSum.even_add_odd (f := f) heven hodd
  have hval : -((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) -
      (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * (z / 2))) +
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z / 2)) - 1 / (z / 2)) / 2 =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) - 1 / z := by
    set u : ℂ := (Real.pi : ℂ) * (z / 2) with hu_def
    have h2u : (Real.pi : ℂ) * z = 2 * u := by rw [hu_def]; ring
    have hsin2 : Complex.sin (2 * u) ≠ 0 := h2u ▸ sin_pi_mul_ne_zero hz
    rw [Complex.sin_two_mul] at hsin2
    have hsinu : Complex.sin u ≠ 0 := fun h ↦ hsin2 (by simp [h])
    have hcosu : Complex.cos u ≠ 0 := fun h ↦ hsin2 (by simp [h])
    have hz0 : z ≠ 0 := fun h ↦ hz ⟨0, by simp [h]⟩
    rw [h2u, Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin,
      Complex.sin_two_mul, Complex.cos_two_mul]
    field_simp [hsinu, hcosu, hz0]
    ring
  rwa [hval] at hsum

private lemma sum_Icc_filter_ne_zero_eq_sum_range {E : Type*} [AddCommMonoid E]
    (a : ℤ → E) (N : ℕ) :
    ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0), a n =
      ∑ k ∈ Finset.range N, (a ((k + 1 : ℕ) : ℤ) + a (-((k + 1 : ℕ) : ℤ))) := by
  induction N with
  | zero =>
    have hempty : (Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ)).filter (fun n : ℤ ↦ n ≠ 0) = ∅ := by
      ext n
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.mem_filter,
        Finset.mem_singleton, Finset.notMem_empty, iff_false]
      exact fun ⟨h1, h2⟩ ↦ h2 h1
    rw [hempty]
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have heq : (Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)).filter (fun n : ℤ ↦ n ≠ 0) =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ))
          ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0))) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ))
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      omega
    have h2 : -((N + 1 : ℕ) : ℤ) ∉
        (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [heq, Finset.sum_insert h1, Finset.sum_insert h2]
    abel

/-- Combined-denominator form of the Mittag–Leffler cosecant expansion (`HasSum` over `ℕ+`): for
$w \in \mathbb{C} \setminus \mathbb{Z}$,
$\sum_{n = 1}^\infty \frac{(-1)^n\,2 w}{w^2 - n^2} = \frac{\pi}{\sin(\pi w)} - \frac{1}{w}$. -/
theorem hasSum_neg_one_pow_mul_two_mul_div_sq_sub_sq {w : ℂ} (hw : ∀ n : ℤ, w ≠ (n : ℂ)) :
    HasSum (fun n : ℕ+ ↦ (-1 : ℂ) ^ (n : ℕ) * (2 * w) / (w ^ 2 - (n : ℂ) ^ 2))
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) - 1 / w) := by
  have hw_ic : w ∈ integerComplement :=
    mem_integerComplement_iff.mpr fun ⟨n, hn⟩ ↦ hw n hn.symm
  have hbase := hasSum_alternating_cotTerm_aux hw_ic
  refine (hasSum_pnat_iff_hasSum_succ
    (f := fun k : ℕ ↦ (-1 : ℂ) ^ k * (2 * w) / (w ^ 2 - (k : ℂ) ^ 2))).mpr ?_
  refine hbase.congr_fun fun k ↦ ?_
  have h1 : w - ((k : ℂ) + 1) ≠ 0 := by
    refine sub_ne_zero.mpr fun h ↦ hw ((k + 1 : ℕ) : ℤ) ?_
    push_cast
    exact h
  have h2 : w + ((k : ℂ) + 1) ≠ 0 := fun h ↦
    hw (-((k + 1 : ℕ) : ℤ)) (by push_cast; linear_combination h)
  have h3 : w ^ 2 - ((k : ℂ) + 1) ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero h2 h1
  simp only [cotTerm, Nat.cast_add, Nat.cast_one]
  field_simp [h1, h2, h3]
  ring

/-- Combined-denominator `tsum` identity for $\frac{\pi}{\sin(\pi w)}$ ($w \notin \mathbb{Z}$):
$\frac{\pi}{\sin(\pi w)} = \frac{1}{w} + \sum_{n = 1}^\infty \frac{(-1)^n\,2 w}{w^2 - n^2}$. -/
theorem pi_div_sin_pi_mul_eq_inv_add_tsum_two_mul_div_sq_sub_sq {w : ℂ}
    (hw : ∀ n : ℤ, w ≠ (n : ℂ)) :
    (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) =
      1 / w + ∑' n : ℕ+, (-1 : ℂ) ^ (n : ℕ) * (2 * w) / (w ^ 2 - (n : ℂ) ^ 2) := by
  rw [(hasSum_neg_one_pow_mul_two_mul_div_sq_sub_sq hw).tsum_eq]
  ring

/-- **Symmetric conditional convergence of the ungrouped cosecant partial-fraction series.** For
every $w \in \mathbb{C} \setminus \mathbb{Z}$, the symmetric partial sums
$\sum_{n = -N}^N \frac{(-1)^n}{w - n}$ converge as $N \to \infty$ to $\frac{\pi}{\sin(\pi w)}$. -/
theorem tendsto_sum_Icc_neg_one_zpow_div_sub_pi_div_sin {w : ℂ} (hw : ∀ n : ℤ, w ≠ (n : ℂ)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℂ) ^ n / (w - (n : ℂ)))
      atTop (𝓝 ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w))) := by
  have hw_ic : w ∈ integerComplement :=
    mem_integerComplement_iff.mpr fun ⟨n, hn⟩ ↦ hw n hn.symm
  have hp := hasSum_alternating_cotTerm_aux hw_ic
  have hlim := hp.tendsto_sum_nat.const_add (1 / w)
  have hrhs : 1 / w + ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) - 1 / w) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) := by ring
  rw [hrhs] at hlim
  refine hlim.congr fun N ↦ ?_
  classical
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsplit := Finset.add_sum_erase (Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun n : ℤ ↦ (-1 : ℂ) ^ n / (w - (n : ℂ))) h0_mem
  have herase : (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 =
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0) := by
    ext n
    simp [Finset.mem_erase, and_comm]
  rw [← hsplit, herase, sum_Icc_filter_ne_zero_eq_sum_range]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm1 : (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ (k + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    rw [zpow_natCast, hm1]
    simp only [cotTerm]
    push_cast
    ring

/-- **Failure of unconditional summability on `ℤ` for the ungrouped cosecant series.** For every
$w \in \mathbb{C}$, the bilateral family $n \mapsto \frac{(-1)^n}{w - n}$ is not unconditionally
summable on $\mathbb{Z}$, witnessing that symmetric truncation is essential when
$f(z) = O(\|z\|^{-1})$ lacks quadratic decay. -/
theorem not_summable_int_neg_one_zpow_div_sub (w : ℂ) :
    ¬ Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n / (w - (n : ℂ))) := by
  intro h
  have hnat : Summable (fun n : ℕ ↦ ‖(-1 : ℂ) ^ (n : ℤ) / (w - (n : ℂ))‖) :=
    (h.comp_injective Nat.cast_injective).norm
  set K : ℕ := Nat.ceil ‖w‖ + 1
  have hshift : Summable (fun n : ℕ ↦ ‖(-1 : ℂ) ^ ((n + K : ℕ) : ℤ) / (w - ((n + K : ℕ) : ℂ))‖) :=
    (summable_nat_add_iff K).mpr hnat
  have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + (2 * K : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hshift
    rw [norm_div, zpow_natCast, norm_pow, norm_neg, norm_one, one_pow]
    have hpos : 0 < ‖w - ((n + K : ℕ) : ℂ)‖ := by
      have hwK : ‖w‖ < (K : ℝ) := by
        calc ‖w‖ ≤ Nat.ceil ‖w‖ := Nat.le_ceil ‖w‖
          _ < (Nat.ceil ‖w‖ : ℝ) + 1 := lt_add_one _
          _ = (K : ℝ) := by push_cast [K]; rfl
      have htri := norm_sub_norm_le ((n + K : ℕ) : ℂ) w
      rw [norm_sub_rev, Complex.norm_natCast, Nat.cast_add] at htri
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine one_div_le_one_div_of_le hpos ?_
    calc ‖w - ((n + K : ℕ) : ℂ)‖ ≤ ‖w‖ + ‖((n + K : ℕ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖w‖ + ((n : ℝ) + K) := by rw [Complex.norm_natCast, Nat.cast_add]
      _ ≤ (K : ℝ) + ((n : ℝ) + K) := by
        have : ‖w‖ ≤ K := (Nat.le_ceil ‖w‖).trans (by exact_mod_cast Nat.le_succ _)
        linarith
      _ = (n : ℝ) + (2 * K : ℝ) := by ring
  have hnot := (Real.summable_one_div_nat_add_rpow (2 * K : ℝ) 1).not.mpr (lt_irrefl 1)
  refine hnot (hharm.congr fun n ↦ ?_)
  have hnn : 0 ≤ (n : ℝ) + (2 * K : ℝ) := by positivity
  rw [abs_of_nonneg hnn, Real.rpow_one]

/-! ### Closed-form rational series evaluations -/

private lemma sin_pi_mul_ofReal_mul_I (a : ℝ) :
    Complex.sin ((Real.pi : ℂ) * ((a : ℂ) * I)) = I * (Real.sinh (Real.pi * a) : ℂ) := by
  have h1 : (Real.pi : ℂ) * ((a : ℂ) * I) = ((Real.pi * a : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h1, Complex.sin_mul_I, ← ofReal_sinh, mul_comm]

/-- **Closed-form evaluation of $\sum_{n \in \mathbb{Z}} \frac{1}{n^2 + a^2}$ (`HasSum`).** For
every real $a > 0$, the bilateral rational series $\sum_{n \in \mathbb{Z}} \frac{1}{n^2 + a^2}$ has
sum $\frac{\pi \coth(\pi a)}{a} = \frac{\pi \cosh(\pi a)}{a \sinh(\pi a)}$. -/
theorem hasSum_int_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℤ ↦ (1 : ℝ) / ((n : ℝ) ^ 2 + a ^ 2))
      (Real.pi * (Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a)) / a) := by
  have hpa : 0 < Real.pi * a := mul_pos Real.pi_pos ha
  have htsum : (∑' n : ℤ, (1 : ℝ) / ((n : ℝ) ^ 2 + a ^ 2)) =
      Real.pi * (Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a)) / a := by
    have h := TauCeti.tsum_int_inv_sq_add_sq ha
    have hcongr : (∑' n : ℤ, (1 : ℝ) / ((n : ℝ) ^ 2 + a ^ 2)) =
        ∑' n : ℤ, (a ^ 2 + (n : ℝ) ^ 2)⁻¹ :=
      tsum_congr fun n ↦ by rw [one_div, add_comm]
    rw [hcongr, h, Real.cosh_eq, Real.sinh_eq]
    have hexp : Real.exp (Real.pi * a) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : Real.exp (-(2 * Real.pi * a)) = (Real.exp (Real.pi * a) ^ 2)⁻¹ := by
      rw [Real.exp_neg, show 2 * Real.pi * a = Real.pi * a + Real.pi * a by ring,
        Real.exp_add, sq]
    have h1 : Real.exp (-(Real.pi * a)) = (Real.exp (Real.pi * a))⁻¹ := Real.exp_neg _
    have hsub1 : 1 - (Real.exp (Real.pi * a) ^ 2)⁻¹ ≠ 0 := by
      rw [← h2]
      exact sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith)))
    have hsub2 : Real.exp (Real.pi * a) - (Real.exp (Real.pi * a))⁻¹ ≠ 0 := by
      rw [← h1]
      have : Real.exp (-(Real.pi * a)) < Real.exp (Real.pi * a) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    rw [h2, h1]
    field_simp [ha.ne', hexp, hsub1, hsub2]
  have hpos : 0 < Real.pi * (Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a)) / a :=
    div_pos (mul_pos Real.pi_pos (div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr hpa))) ha
  have hsum : Summable (fun n : ℤ ↦ (1 : ℝ) / ((n : ℝ) ^ 2 + a ^ 2)) := by
    by_contra hnot
    rw [tsum_eq_zero_of_not_summable hnot] at htsum
    linarith
  exact htsum ▸ hsum.hasSum

/-- Closed-form `tsum` evaluation of $\sum_{n \in \mathbb{Z}} \frac{1}{n^2 + a^2}$ ($a > 0$). -/
theorem tsum_int_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, (1 : ℝ) / ((n : ℝ) ^ 2 + a ^ 2)) =
      Real.pi * (Real.cosh (Real.pi * a) / Real.sinh (Real.pi * a)) / a :=
  (hasSum_int_inv_sq_add_sq ha).tsum_eq

/-- **Closed-form evaluation of $\sum_{n \in \mathbb{Z}} \frac{(-1)^n}{n^2 + a^2}$ (`HasSum`).**
For every real $a > 0$, the alternating bilateral rational series
$\sum_{n \in \mathbb{Z}} \frac{(-1)^n}{n^2 + a^2}$ has sum $\frac{\pi}{a \sinh(\pi a)}$. -/
theorem hasSum_int_neg_one_zpow_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℤ ↦ (-1 : ℝ) ^ n / ((n : ℝ) ^ 2 + a ^ 2))
      (Real.pi / (a * Real.sinh (Real.pi * a))) := by
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hsh : Real.sinh (Real.pi * a) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ha)).ne'
  have hshC : (Real.sinh (Real.pi * a) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsh
  have hw : ∀ n : ℤ, (a : ℂ) * I ≠ (n : ℂ) := fun n h ↦ by
    have him := congr_arg Complex.im h
    simp at him
    linarith
  have h1 := (hasSum_neg_one_pow_mul_two_mul_div_sq_sub_sq hw).mul_left (I / (2 * (a : ℂ)))
  have hrhs : I / (2 * (a : ℂ)) *
      ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((a : ℂ) * I)) - 1 / ((a : ℂ) * I)) =
      (((Real.pi / (a * Real.sinh (Real.pi * a)) - 1 / a ^ 2) / 2 : ℝ) : ℂ) := by
    rw [sin_pi_mul_ofReal_mul_I a]
    push_cast
    field_simp [haC, hshC, I_ne_zero]
  rw [hrhs] at h1
  have hpnatC : HasSum
      (fun n : ℕ+ ↦ (((-1 : ℝ) ^ (n : ℕ) / ((n : ℝ) ^ 2 + a ^ 2) : ℝ) : ℂ))
      (((Real.pi / (a * Real.sinh (Real.pi * a)) - 1 / a ^ 2) / 2 : ℝ) : ℂ) := by
    refine h1.congr_fun fun n ↦ ?_
    have hdenR : (n : ℝ) ^ 2 + a ^ 2 ≠ 0 := by positivity
    have hdenC : ((n : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hdenR
    have hsq : ((a : ℂ) * I) ^ 2 - (n : ℂ) ^ 2 = -((n : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
      linear_combination (a : ℂ) ^ 2 * I_sq
    rw [hsq]
    push_cast
    field_simp [haC, hdenC]
    rw [I_sq]
    ring
  have hpnat : HasSum (fun n : ℕ+ ↦ (-1 : ℝ) ^ (n : ℕ) / ((n : ℝ) ^ 2 + a ^ 2))
      ((Real.pi / (a * Real.sinh (Real.pi * a)) - 1 / a ^ 2) / 2) :=
    Complex.hasSum_ofReal.mp hpnatC
  have hnat : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 + a ^ 2))
      ((Real.pi / (a * Real.sinh (Real.pi * a)) - 1 / a ^ 2) / 2) :=
    (hasSum_pnat_iff_hasSum_succ
      (f := fun k : ℕ ↦ (-1 : ℝ) ^ k / ((k : ℝ) ^ 2 + a ^ 2))).mp hpnat
  have hlim_symm : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℝ) ^ n / ((n : ℝ) ^ 2 + a ^ 2))
      atTop (𝓝 (Real.pi / (a * Real.sinh (Real.pi * a)))) := by
    have hlim := (hnat.tendsto_sum_nat.const_mul 2).const_add (1 / a ^ 2)
    have hval : 1 / a ^ 2 + 2 * ((Real.pi / (a * Real.sinh (Real.pi * a)) - 1 / a ^ 2) / 2) =
        Real.pi / (a * Real.sinh (Real.pi * a)) := by ring
    rw [hval] at hlim
    refine hlim.congr fun N ↦ ?_
    classical
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsplit := Finset.add_sum_erase (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun n : ℤ ↦ (-1 : ℝ) ^ n / ((n : ℝ) ^ 2 + a ^ 2)) h0_mem
    have herase : (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 =
        (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ n ≠ 0) := by
      ext n
      simp [Finset.mem_erase, and_comm]
    rw [← hsplit, herase, sum_Icc_filter_ne_zero_eq_sum_range, Finset.mul_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hm1 : (-1 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (-1 : ℝ) ^ (k + 1) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
      rw [zpow_natCast, hm1]
      simp only [Int.cast_neg, Int.cast_natCast, even_two.neg_pow]
      ring
  have hsum : Summable (fun n : ℤ ↦ (-1 : ℝ) ^ n / ((n : ℝ) ^ 2 + a ^ 2)) := by
    refine Summable.of_norm ((hasSum_int_inv_sq_add_sq ha).summable.congr fun n ↦ ?_)
    have hden_pos : 0 < (n : ℝ) ^ 2 + a ^ 2 := by positivity
    rw [norm_div, Real.norm_eq_abs, abs_zpow, abs_neg, abs_one, one_zpow,
      Real.norm_of_nonneg hden_pos.le]
  have hlim_tsum : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℝ) ^ n / ((n : ℝ) ^ 2 + a ^ 2))
      atTop (𝓝 (∑' n : ℤ, (-1 : ℝ) ^ n / ((n : ℝ) ^ 2 + a ^ 2))) :=
    SummationFilter.hasSum_symmetricIcc_iff.mp
      (Tendsto.mono_left hsum.hasSum SummationFilter.instLeAtTopSymmetricIcc.le_atTop)
  exact (tendsto_nhds_unique hlim_tsum hlim_symm) ▸ hsum.hasSum

/-- Closed-form `tsum` evaluation of $\sum_{n \in \mathbb{Z}} \frac{(-1)^n}{n^2 + a^2}$
($a > 0$). -/
theorem tsum_int_neg_one_zpow_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, (-1 : ℝ) ^ n / ((n : ℝ) ^ 2 + a ^ 2)) =
      Real.pi / (a * Real.sinh (Real.pi * a)) :=
  (hasSum_int_neg_one_zpow_div_sq_add_sq ha).tsum_eq

end TauCeti.Contour
