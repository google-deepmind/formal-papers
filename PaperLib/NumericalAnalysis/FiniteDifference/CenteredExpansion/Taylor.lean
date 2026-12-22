module

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbolic `arsinh` Inversion Symbols, Subgrid Chebyshev Coefficients, and Taylor Consistency

This module develops the hyperbolic `arsinh` inversion coefficients, discrete subgrid Chebyshev
coefficients, arbitrary-order Taylor expansions of centered differences, and $\mathcal{O}(h^{2p})$
consistency with polynomial exactness and sharp leading-error witnesses:

1. **Hyperbolic `arsinh` inversion and subgrid Chebyshev coefficients**: `arsinhHalfSqCoeff`,
   `evenCenteredDiffPolyCoeff`, the all-orders combinatorial cancellation identity
   $\sum_{k=1}^{\min(p, m)} c_k \alpha_{k, m} = \delta_{m, 1}$ ($1 \le m \le p$), and
   `subgridDiffCoeff` converging to `arsinhHalfSqCoeff` as $n \to \infty$.
2. **Arbitrary-order Taylor expansions and $\mathcal{O}(h^{2p})$ consistency**:
   `evenCenteredDiff_taylor_isBigO`, low-order expansions, the $\mathcal{O}(h^{2p})$ consistency
   theorem for `truncatedArsinhLaplacian1D`, polynomial exactness on degree $< 2p + 2$, and a
   sharp non-vanishing leading-error witness on $t \mapsto t^{2p+2}$.

## Main declarations

* `NumericalAnalysis.arsinhHalfSqCoeff`, `NumericalAnalysis.evenCenteredDiffPolyCoeff`,
  `NumericalAnalysis.sum_arsinhHalfSqCoeff_mul_evenCenteredDiffPolyCoeff`,
  `NumericalAnalysis.subgridDiffCoeff`, `NumericalAnalysis.tendsto_subgridDiffCoeff`.
* `NumericalAnalysis.evenCenteredDiff_taylor_isBigO`,
  `NumericalAnalysis.evenCenteredDiff_one_taylor_isBigO`,
  `NumericalAnalysis.evenCenteredDiff_two_taylor_isBigO`,
  `NumericalAnalysis.evenCenteredDiff_three_taylor_isBigO`,
  `NumericalAnalysis.oddAvgDiff_taylor_isBigO`,
  `NumericalAnalysis.oddMixedCenteredDiff_one_taylor_isBigO`.
* `NumericalAnalysis.truncatedArsinhLaplacian1D`,
  `NumericalAnalysis.truncatedArsinhLaplacian1D_sub_deriv2_isBigO`,
  `NumericalAnalysis.truncatedArsinhLaplacian1D_pow_eq_iteratedDeriv`,
  `NumericalAnalysis.truncatedArsinhLaplacian1D_pow_leading_error`.

## References

* Elena Celledoni, James Jackaman, Davide Murari, Brynjulf Owren, *Predictions Based on Pixel
  Data: Insights from PDEs and Finite Differences*, arXiv:2305.00723 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Asymptotics Topology

namespace NumericalAnalysis

private theorem finset_sum_range_split' {M : Type*} [AddCommMonoid M] (f : ℕ → M) {k n : ℕ}
    (hkn : k ≤ n) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range k, f i + ∑ i ∈ Finset.Ico k n, f i := by
  have hunion : Finset.range n = Finset.range k ∪ Finset.Ico k n := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]

private theorem isBigO_fun_sum {ι α : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {g : α → ℝ} (h : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g :=
  (Asymptotics.IsBigO.sum h).congr_left fun x ↦ Finset.sum_apply x s f

private theorem isLittleO_fun_sum {ι α : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {g : α → ℝ} (h : ∀ i ∈ s, f i =o[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =o[l] g :=
  (Asymptotics.IsLittleO.sum h).congr_left fun x ↦ Finset.sum_apply x s f

/-! ### 1. Hyperbolic `arsinh` Inversion & Subgrid Chebyshev Coefficients -/

section ArsinhAndSubgridCoefficients

/-- The `k`-th coefficient in the expansion of `(2 * arsinh (z / 2))^2` in powers of `z^2`:
`c 0 = 0` and `c k = 2 * (-1)^(k - 1) * ((k - 1)!)^2 / (2k)!` for `k ≥ 1`. -/
noncomputable def arsinhHalfSqCoeff : ℕ → ℝ
  | 0 => 0
  | k + 1 => 2 * (-1 : ℝ) ^ k * ((k.factorial : ℝ) ^ 2) / (((2 * (k + 1)).factorial : ℝ))

theorem arsinhHalfSqCoeff_def {k : ℕ} (hk : 1 ≤ k) :
    arsinhHalfSqCoeff k =
      2 * (-1 : ℝ) ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2) / ((2 * k).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [arsinhHalfSqCoeff]

@[simp, grind =] theorem arsinhHalfSqCoeff_zero : arsinhHalfSqCoeff 0 = 0 := rfl

/-- Exact value `arsinhHalfSqCoeff 1 = 1`. -/
@[simp, grind =] theorem arsinhHalfSqCoeff_one : arsinhHalfSqCoeff 1 = 1 := by
  norm_num [arsinhHalfSqCoeff, Nat.factorial]

/-- Exact value `arsinhHalfSqCoeff 2 = -1 / 12`. -/
@[simp, grind =] theorem arsinhHalfSqCoeff_two : arsinhHalfSqCoeff 2 = -1 / 12 := by
  norm_num [arsinhHalfSqCoeff, Nat.factorial]

/-- Exact value `arsinhHalfSqCoeff 3 = 1 / 90`. -/
@[simp, grind =] theorem arsinhHalfSqCoeff_three : arsinhHalfSqCoeff 3 = 1 / 90 := by
  norm_num [arsinhHalfSqCoeff, Nat.factorial]

/-- Exact value `arsinhHalfSqCoeff 4 = -1 / 560`. -/
@[simp, grind =] theorem arsinhHalfSqCoeff_four : arsinhHalfSqCoeff 4 = -1 / 560 := by
  norm_num [arsinhHalfSqCoeff, Nat.factorial]

/-- Two-term recurrence `2 * (2k + 1) * (k + 1) * c (k + 1) = -k^2 * c k` for `k ≥ 1`. -/
theorem arsinhHalfSqCoeff_succ_mul (k : ℕ) (hk : 1 ≤ k) :
    (2 * (2 * k + 1) * (k + 1) : ℝ) * arsinhHalfSqCoeff (k + 1) =
      -((k : ℝ) ^ 2) * arsinhHalfSqCoeff k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp only [arsinhHalfSqCoeff]
  have hfac1 : (2 * (m + 1 + 1)).factorial =
      (2 * m + 4) * (2 * m + 3) * (2 * (m + 1)).factorial := by
    rw [show 2 * (m + 1 + 1) = (2 * m + 3) + 1 by omega, Nat.factorial_succ,
      show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
      show 2 * m + 2 = 2 * (m + 1) by omega]; ring
  rw [hfac1, Nat.factorial_succ m]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * (m + 1))),
    (by positivity : (2 * (m : ℝ) + 4) ≠ 0), (by positivity : (2 * (m : ℝ) + 3) ≠ 0)]; ring

/-- Polynomial expansion coefficient `α_{k, m}` of `evenCenteredDiff k h (fun t ↦ t^(2m)) 0`,
divided by `(2m)!`. -/
noncomputable def evenCenteredDiffPolyCoeff (k m : ℕ) : ℝ :=
  ((2 * m).factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (2 * k + 1),
    (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) * ((j : ℝ) - (k : ℝ)) ^ (2 * m)

theorem evenCenteredDiffPolyCoeff_def (k m : ℕ) :
    evenCenteredDiffPolyCoeff k m = ((2 * m).factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (2 * k + 1),
      (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) * ((j : ℝ) - (k : ℝ)) ^ (2 * m) := rfl

private theorem neg_one_pow_two_mul_sub {k j : ℕ} (hle : j ≤ 2 * k) :
    (-1 : ℝ) ^ (2 * k - j) = (-1 : ℝ) ^ j := by
  have h1 : (-1 : ℝ) ^ (2 * k - j) * (-1 : ℝ) ^ j = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hle, pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ (2 * k - j)
      = ((-1 : ℝ) ^ (2 * k - j) * (-1 : ℝ) ^ j) * (-1 : ℝ) ^ j := by rw [mul_assoc, h2, mul_one]
    _ = (-1 : ℝ) ^ j := by rw [h1, one_mul]

/-- Odd-degree monomial sum of `evenCenteredDiff` vanishes by reflection symmetry `j ↦ 2k - j`. -/
theorem sum_choose_centered_pow_odd (k r : ℕ) :
    ∑ j ∈ Finset.range (2 * k + 1),
      (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) * ((j : ℝ) - (k : ℝ)) ^ (2 * r + 1) = 0 := by
  have hsym : ∑ j ∈ Finset.range (2 * k + 1),
        (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) * ((j : ℝ) - (k : ℝ)) ^ (2 * r + 1) =
      -(∑ j ∈ Finset.range (2 * k + 1),
        (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) * ((j : ℝ) - (k : ℝ)) ^ (2 * r + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun j ↦ 2 * k - j)
      (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)
      (fun _ ha _ hb hab ↦ by
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb; dsimp at hab; omega)
      (fun j hj ↦ ⟨2 * k - j, by simp only [Finset.mem_coe, Finset.mem_range] at hj ⊢; omega,
        by simp only [Finset.mem_coe, Finset.mem_range] at hj; dsimp; omega⟩) fun j hj ↦ ?_
    have hle : j ≤ 2 * k := by rw [Finset.mem_range] at hj; omega
    rw [Nat.choose_symm hle, neg_one_pow_two_mul_sub hle, Nat.cast_sub hle,
      show ((2 * k : ℕ) : ℝ) - j - k = -((j : ℝ) - k) by push_cast; ring, Odd.neg_pow ⟨r, rfl⟩]
    ring
  linarith

private theorem two_mul_sinh_half_pow_two_mul (k : ℕ) (t : ℝ) :
    (2 * Real.sinh (t / 2)) ^ (2 * k) = ∑ j ∈ Finset.range (2 * k + 1),
      (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) * Real.exp (((j : ℝ) - (k : ℝ)) * t) := by
  rw [show 2 * Real.sinh (t / 2) = Real.exp (t / 2) + -Real.exp (-(t / 2)) by
      rw [Real.sinh_eq]; ring, add_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ 2 * k := by rw [Finset.mem_range] at hj; omega
  rw [show (-Real.exp (-(t / 2))) ^ (2 * k - j) =
      (-1 : ℝ) ^ (2 * k - j) * Real.exp (-(2 * k - j : ℕ) * (t / 2)) by
      rw [neg_eq_neg_one_mul, mul_pow, ← Real.exp_natCast_mul]; congr 2; ring,
    ← Real.exp_natCast_mul, neg_one_pow_two_mul_sub hle]
  have hexp : Real.exp ((j : ℝ) * (t / 2)) * Real.exp (-(2 * k - j : ℕ) * (t / 2)) =
      Real.exp (((j : ℝ) - k) * t) := by
    rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hle]; push_cast; ring
  calc Real.exp ((j : ℝ) * (t / 2)) * ((-1 : ℝ) ^ j * Real.exp (-(2 * k - j : ℕ) * (t / 2))) *
        (Nat.choose (2 * k) j : ℝ)
      = (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) *
          (Real.exp ((j : ℝ) * (t / 2)) * Real.exp (-(2 * k - j : ℕ) * (t / 2))) := by ring
    _ = (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) * Real.exp (((j : ℝ) - k) * t) := by rw [hexp]

private theorem iteratedDeriv_fun_sum {ι : Type*} (s : Finset ι) {n : ℕ} {f : ι → ℝ → ℝ}
    {x : ℝ} (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) x) :
    iteratedDeriv n (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, iteratedDeriv n (f i) x := by
  rw [show (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i by ext t; simp]
  exact iteratedDeriv_sum (I := s) hf

private theorem iteratedDeriv_two_mul_sinh_half_pow_zero (k n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ (2 * Real.sinh (t / 2)) ^ (2 * k)) 0 =
      ∑ j ∈ Finset.range (2 * k + 1),
        (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) * ((j : ℝ) - (k : ℝ)) ^ n := by
  rw [funext (two_mul_sinh_half_pow_two_mul k)]
  have hsum : iteratedDeriv n (fun t : ℝ ↦ ∑ j ∈ Finset.range (2 * k + 1),
        (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) * Real.exp (((j : ℝ) - k) * t)) 0 =
      ∑ j ∈ Finset.range (2 * k + 1), iteratedDeriv n (fun t : ℝ ↦
        (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) * Real.exp (((j : ℝ) - k) * t)) 0 :=
    iteratedDeriv_fun_sum (Finset.range (2 * k + 1)) fun j _ ↦
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]; simp

private theorem eq_zero_of_const_mul_pow_isLittleO {c : ℝ} {d : ℕ}
    (h : (fun t : ℝ ↦ c * t ^ d) =o[𝓝 0] (fun t : ℝ ↦ t ^ d)) : c = 0 := by
  by_contra hne
  have hc_pos : 0 < |c| := abs_pos.mpr hne
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (h.bound (half_pos hc_pos))
  have hle : ‖c * (δ / 2) ^ d‖ ≤ |c| / 2 * ‖(δ / 2) ^ d‖ := hδ <| by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδpos)]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (half_pos hδpos)] at hle
  have hpow_pos : 0 < (δ / 2) ^ d := pow_pos (half_pos hδpos) d
  nlinarith

private theorem iteratedDeriv_eq_zero_of_isLittleO_pow {f : ℝ → ℝ} {N : ℕ}
    (hf : ContDiff ℝ N f) (hlo : f =o[𝓝 0] (fun t : ℝ ↦ t ^ N)) :
    ∀ d ≤ N, iteratedDeriv d f 0 = 0 := by
  have hpoly_lo : (fun t : ℝ ↦ taylorWithinEval f N univ 0 t) =o[𝓝 0] (fun t : ℝ ↦ t ^ N) := by
    have htay : (fun t : ℝ ↦ f t - taylorWithinEval f N univ 0 t) =o[𝓝 0] (fun t : ℝ ↦ t ^ N) := by
      simpa using taylor_isLittleO_univ (x₀ := 0) (n := N) hf
    exact (hlo.sub htay).congr_left fun _ ↦ by ring
  intro d hd
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hlo_d : (fun t : ℝ ↦ taylorWithinEval f N univ 0 t) =o[𝓝 0] (fun t : ℝ ↦ t ^ d) := by
      rcases eq_or_lt_of_le hd with rfl | hlt
      · exact hpoly_lo
      · exact hpoly_lo.trans (Asymptotics.isLittleO_pow_pow hlt)
    have hsplit : ∀ t : ℝ, taylorWithinEval f N univ 0 t =
        ((d.factorial : ℝ)⁻¹ * iteratedDeriv d f 0) * t ^ d +
        ∑ r ∈ Finset.Ico (d + 1) (N + 1),
          ((r.factorial : ℝ)⁻¹ * iteratedDeriv r f 0) * t ^ r := fun t ↦ by
      rw [taylor_within_apply, finset_sum_range_split' _ (by omega : d + 1 ≤ N + 1)]
      have hlow : ∑ r ∈ Finset.range (d + 1),
            ((r.factorial : ℝ)⁻¹ * (t - 0) ^ r) • iteratedDerivWithin r f univ 0 =
          ((d.factorial : ℝ)⁻¹ * iteratedDeriv d f 0) * t ^ d := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun r hr ↦ by
          rw [Finset.mem_range] at hr
          rw [iteratedDerivWithin_univ, ih r hr (by omega), smul_zero],
          zero_add, sub_zero, iteratedDerivWithin_univ, smul_eq_mul]; ring
      rw [hlow]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [sub_zero, iteratedDerivWithin_univ, smul_eq_mul]; ring
    have htail_lo : (fun t : ℝ ↦ ∑ r ∈ Finset.Ico (d + 1) (N + 1),
          ((r.factorial : ℝ)⁻¹ * iteratedDeriv r f 0) * t ^ r) =o[𝓝 0] (fun t : ℝ ↦ t ^ d) :=
      isLittleO_fun_sum fun _ hr ↦
        (Asymptotics.isLittleO_pow_pow (Finset.mem_Ico.mp hr).1).const_mul_left _
    have hlead_lo : (fun t : ℝ ↦ ((d.factorial : ℝ)⁻¹ * iteratedDeriv d f 0) * t ^ d) =o[𝓝 0]
        (fun t : ℝ ↦ t ^ d) := by simpa using (hlo_d.congr_left hsplit).sub htail_lo
    exact (mul_eq_zero.mp (eq_zero_of_const_mul_pow_isLittleO hlead_lo)).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)))

private theorem two_mul_sinh_half_isLittleO_and_isBigO :
    ((fun t : ℝ ↦ 2 * Real.sinh (t / 2) - t) =o[𝓝 0] (fun t : ℝ ↦ t)) ∧
    ((fun t : ℝ ↦ 2 * Real.sinh (t / 2)) =O[𝓝 0] (fun t : ℝ ↦ t)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.sinh (t / 2)) 1 0 := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
    simpa using ((Real.hasDerivAt_sinh (0 / 2)).comp 0 hdiv).const_mul 2
  have hlo : (fun t : ℝ ↦ 2 * Real.sinh (t / 2) - t) =o[𝓝 0] (fun t : ℝ ↦ t) := by
    simpa using hd.isLittleO
  exact ⟨hlo, by simpa using hlo.isBigO.add (Asymptotics.isBigO_refl (fun t : ℝ ↦ t) (𝓝 0))⟩

/-- Vanishing of `evenCenteredDiffPolyCoeff k m` for `m < k`. -/
theorem evenCenteredDiffPolyCoeff_eq_zero_of_lt {k m : ℕ} (hmk : m < k) :
    evenCenteredDiffPolyCoeff k m = 0 := by
  rw [evenCenteredDiffPolyCoeff]
  have hcd : ContDiff ℝ (2 * m) (fun t : ℝ ↦ (2 * Real.sinh (t / 2)) ^ (2 * k)) :=
    (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_id.div_const 2))).pow (2 * k)
  have hlo : (fun t : ℝ ↦ (2 * Real.sinh (t / 2)) ^ (2 * k)) =o[𝓝 0] (fun t : ℝ ↦ t ^ (2 * m)) :=
    (two_mul_sinh_half_isLittleO_and_isBigO.2.pow (2 * k)).trans_isLittleO
      (Asymptotics.isLittleO_pow_pow (by omega))
  have h0 := iteratedDeriv_eq_zero_of_isLittleO_pow hcd hlo (2 * m) le_rfl
  rw [iteratedDeriv_two_mul_sinh_half_pow_zero] at h0; rw [h0, mul_zero]

/-- Diagonal value `evenCenteredDiffPolyCoeff k k = 1`. -/
@[simp, grind =] theorem evenCenteredDiffPolyCoeff_self (k : ℕ) :
    evenCenteredDiffPolyCoeff k k = 1 := by
  have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [evenCenteredDiffPolyCoeff, inv_mul_eq_one₀ hfac_ne,
    ← iteratedDeriv_two_mul_sinh_half_pow_zero]
  have hpow_diff_lo : (fun t : ℝ ↦ (2 * Real.sinh (t / 2)) ^ (2 * k) - t ^ (2 * k)) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ (2 * k)) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hsum_O : (fun t : ℝ ↦ ∑ i ∈ Finset.range (2 * k),
            (2 * Real.sinh (t / 2)) ^ i * t ^ (2 * k - 1 - i)) =O[𝓝 0]
          (fun t : ℝ ↦ t ^ (2 * k - 1)) :=
        isBigO_fun_sum fun i hi ↦ by
          refine ((two_mul_sinh_half_isLittleO_and_isBigO.2.pow i).mul
            (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ (2 * k - 1 - i)) (𝓝 0))).congr_right
            fun t ↦ ?_
          rw [← pow_add, show i + (2 * k - 1 - i) = 2 * k - 1 by rw [Finset.mem_range] at hi; omega]
      refine (two_mul_sinh_half_isLittleO_and_isBigO.1.mul_isBigO hsum_O).congr
        (fun t ↦ by rw [mul_comm, geom_sum₂_mul]) fun t ↦ ?_
      rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
  have hcd : ContDiff ℝ (2 * k) (fun t : ℝ ↦ (2 * Real.sinh (t / 2)) ^ (2 * k) - t ^ (2 * k)) :=
    ((contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_id.div_const 2))).pow (2 * k)).sub
      (contDiff_id.pow (2 * k))
  have h0 := iteratedDeriv_eq_zero_of_isLittleO_pow hcd hpow_diff_lo (2 * k) le_rfl
  have hcd1 : ContDiffAt ℝ (2 * k) (fun t : ℝ ↦ (2 * Real.sinh (t / 2)) ^ (2 * k)) 0 :=
    ((contDiff_const.mul
      (Real.contDiff_sinh.comp (contDiff_id.div_const 2))).pow (2 * k)).contDiffAt
  have hsub := iteratedDeriv_sub hcd1 (contDiff_id.pow (2 * k)).contDiffAt
  change iteratedDeriv (2 * k) (fun t : ℝ ↦ (2 * Real.sinh (t / 2)) ^ (2 * k) - t ^ (2 * k)) 0 =
    iteratedDeriv (2 * k) (fun t : ℝ ↦ (2 * Real.sinh (t / 2)) ^ (2 * k)) 0 -
      iteratedDeriv (2 * k) (fun t : ℝ ↦ t ^ (2 * k)) 0 at hsub
  rw [hsub, iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
    sub_eq_zero] at h0
  exact h0.symm

/-- Exact value `evenCenteredDiffPolyCoeff 1 2 = 1 / 12`. -/
theorem evenCenteredDiffPolyCoeff_one_two : evenCenteredDiffPolyCoeff 1 2 = 1 / 12 := by
  simp [evenCenteredDiffPolyCoeff, Finset.sum_range_succ, Nat.factorial, Nat.choose]; norm_num

/-- Exact value `evenCenteredDiffPolyCoeff 1 3 = 1 / 360`. -/
theorem evenCenteredDiffPolyCoeff_one_three : evenCenteredDiffPolyCoeff 1 3 = 1 / 360 := by
  simp [evenCenteredDiffPolyCoeff, Finset.sum_range_succ, Nat.factorial, Nat.choose]; norm_num

/-- Exact value `evenCenteredDiffPolyCoeff 2 3 = 1 / 6`. -/
theorem evenCenteredDiffPolyCoeff_two_three : evenCenteredDiffPolyCoeff 2 3 = 1 / 6 := by
  simp [evenCenteredDiffPolyCoeff, Finset.sum_range_succ, Nat.factorial, Nat.choose]; norm_num

private theorem ode_four_mul_arsinh_half_sq (x : ℝ) :
    let g : ℝ → ℝ := fun z ↦ (2 * Real.arsinh (z / 2)) ^ 2
    (4 + x ^ 2) * deriv (deriv g) x + x * deriv g x = 8 := by
  intro g
  have hsq : ∀ z : ℝ, 0 < 1 + (z / 2) ^ 2 := fun _ ↦ by positivity
  have hg1 : ∀ z : ℝ, HasDerivAt g (4 * Real.arsinh (z / 2) * (√(1 + (z / 2) ^ 2))⁻¹) z :=
    fun z ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) z := by
        simpa using (hasDerivAt_id z).div_const (2 : ℝ)
      convert (h1.arsinh.const_mul 2).pow 2 using 1; simp only [smul_eq_mul]; ring
  rw [show deriv g = fun z ↦ 4 * Real.arsinh (z / 2) * (√(1 + (z / 2) ^ 2))⁻¹ from
    funext fun z ↦ (hg1 z).deriv]
  set r : ℝ := √(1 + (x / 2) ^ 2)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (hsq x)).ne'
  have hr_sq : 4 * r ^ 2 = 4 + x ^ 2 := by rw [Real.sq_sqrt (hsq x).le]; ring
  have h1 : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const (2 : ℝ)
  have hd_u : HasDerivAt (fun z : ℝ ↦ 4 * Real.arsinh (z / 2)) (2 * r⁻¹) x := by
    convert h1.arsinh.const_mul 4 using 1; simp only [smul_eq_mul]; ring
  have hd_inner : HasDerivAt (fun z : ℝ ↦ 1 + (z / 2) ^ 2) (x / 2) x := by
    convert (h1.pow 2).const_add 1 using 1; ring
  have hd2 : HasDerivAt (fun z : ℝ ↦ 4 * Real.arsinh (z / 2) * (√(1 + (z / 2) ^ 2))⁻¹) _ x :=
    hd_u.mul ((HasDerivAt.sqrt hd_inner (hsq x).ne').inv hr_ne)
  rw [hd2.deriv]
  change (4 + x ^ 2) * (2 * r⁻¹ * r⁻¹ + 4 * Real.arsinh (x / 2) * (-((x / 2) / (2 * r)) / r ^ 2)) +
      x * (4 * Real.arsinh (x / 2) * r⁻¹) = 8
  rw [← hr_sq]; field_simp [hr_ne]; ring

private theorem iteratedDeriv_four_mul_arsinh_half_sq_rec {n : ℕ} (hn : 1 ≤ n) :
    4 * iteratedDeriv (n + 2) (fun z : ℝ ↦ (2 * Real.arsinh (z / 2)) ^ 2) 0 +
      (n : ℝ) ^ 2 * iteratedDeriv n (fun z : ℝ ↦ (2 * Real.arsinh (z / 2)) ^ 2) 0 = 0 := by
  set g : ℝ → ℝ := fun z ↦ (2 * Real.arsinh (z / 2)) ^ 2
  have hg_inf : ContDiff ℝ (⊤ : ℕ∞) g :=
    (contDiff_const.mul (Real.contDiff_arsinh.comp (contDiff_id.div_const 2))).pow 2
  have hode_fun : (fun x : ℝ ↦ (4 + x ^ 2) * iteratedDeriv 2 g x + x * iteratedDeriv 1 g x) =
      fun _ ↦ (8 : ℝ) := funext fun x ↦ by
    rw [show iteratedDeriv 2 g x = deriv (deriv g) x by rw [iteratedDeriv_succ, iteratedDeriv_one],
      iteratedDeriv_one]; exact ode_four_mul_arsinh_half_sq x
  have hcomp_iter : ∀ (a b : ℕ) (f : ℝ → ℝ) (x : ℝ),
      iteratedDeriv a (iteratedDeriv b f) x = iteratedDeriv (a + b) f x := fun _ _ _ _ ↦ by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  have hp2_2_fun : iteratedDeriv 2 (fun x : ℝ ↦ 4 + x ^ 2) = fun _ ↦ (2 : ℝ) := funext fun _ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun y : ℝ ↦ 4 + y ^ 2) = fun y ↦ 2 * y from funext fun _ ↦ by simp]; simp
  have hp2_ge3 : ∀ i ≥ 3, iteratedDeriv i (fun x : ℝ ↦ 4 + x ^ 2) 0 = 0 := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [show j + 3 = (j + 1) + 2 by omega, ← hcomp_iter, hp2_2_fun,
      iteratedDeriv_const, ite_eq_right (by omega)]
  have hp1_ge2 : ∀ i ≥ 2, iteratedDeriv i (id : ℝ → ℝ) 0 = 0 := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [show j + 2 = (j + 1) + 1 by omega, ← hcomp_iter,
      show iteratedDeriv 1 (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) by ext _; simp,
      iteratedDeriv_const, ite_eq_right (by omega)]
  have hzero : iteratedDeriv n
      (fun x : ℝ ↦ (4 + x ^ 2) * iteratedDeriv 2 g x + x * iteratedDeriv 1 g x) 0 = 0 := by
    rw [hode_fun, iteratedDeriv_const, ite_eq_right (by omega : n ≠ 0)]
  have hcd_g : ∀ r, ContDiffAt ℝ n (iteratedDeriv r g) 0 := fun r ↦ by
    have : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv r g) := by
      rw [iteratedDeriv_eq_iterate]; exact hg_inf.iterate_deriv r
    exact (this.of_le (by simp)).contDiffAt
  have hcd_p2 : ContDiffAt ℝ n (fun x : ℝ ↦ 4 + x ^ 2) 0 :=
    (contDiff_const.add (contDiff_id.pow 2)).contDiffAt
  have hadd := iteratedDeriv_add (hcd_p2.mul (hcd_g 2)) (contDiff_id.contDiffAt.mul (hcd_g 1))
  change iteratedDeriv n
      (fun x : ℝ ↦ (4 + x ^ 2) * iteratedDeriv 2 g x + x * iteratedDeriv 1 g x) 0 =
    iteratedDeriv n (fun x : ℝ ↦ (4 + x ^ 2) * iteratedDeriv 2 g x) 0 +
      iteratedDeriv n (fun x : ℝ ↦ x * iteratedDeriv 1 g x) 0 at hadd
  have hmul2 := iteratedDeriv_mul hcd_p2 (hcd_g 2)
  change iteratedDeriv n (fun x : ℝ ↦ (4 + x ^ 2) * iteratedDeriv 2 g x) 0 = _ at hmul2
  have hmul1 := iteratedDeriv_mul contDiff_id.contDiffAt (hcd_g 1)
  change iteratedDeriv n (fun x : ℝ ↦ x * iteratedDeriv 1 g x) 0 = _ at hmul1
  rw [hadd, hmul2, hmul1] at hzero
  have hp2_0 : iteratedDeriv 0 (fun x : ℝ ↦ 4 + x ^ 2) 0 = 4 := by simp
  have hp2_1 : iteratedDeriv 1 (fun x : ℝ ↦ 4 + x ^ 2) 0 = 0 := by rw [iteratedDeriv_one]; simp
  have hsum1 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        iteratedDeriv i (fun x : ℝ ↦ 4 + x ^ 2) 0 * iteratedDeriv (n - i) (iteratedDeriv 2 g) 0 =
      4 * iteratedDeriv (n + 2) g 0 +
        (if 2 ≤ n then (n * (n - 1) : ℝ) * iteratedDeriv n g 0 else 0) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [Finset.sum_range_succ, hp2_0, hp2_1, hcomp_iter]
    · rw [finset_sum_range_split' _ (by omega : 3 ≤ n + 1)]
      nth_rw 2 [Finset.sum_eq_zero fun i hi ↦ by
        rw [hp2_ge3 i (Finset.mem_Ico.mp hi).1, mul_zero, zero_mul]]
      rw [add_zero, ite_eq_left (by omega : 2 ≤ n)]
      have hp2_2 : iteratedDeriv 2 (fun x : ℝ ↦ 4 + x ^ 2) 0 = 2 := congrFun hp2_2_fun 0
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, hp2_0, hp2_1, hp2_2,
        Nat.sub_zero, mul_zero, zero_mul, add_zero, hcomp_iter, show n - 2 + 2 = n by omega]
      have hch2 : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
        have hmul : n.choose 2 * 2 = n * (n - 1) := by
          rw [Nat.choose_two_right, mul_comm]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
        have hc : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
        rw [hc, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      calc (1 : ℝ) * 4 * iteratedDeriv (n + 2) g 0 + (n.choose 2 : ℝ) * 2 * iteratedDeriv n g 0
          = 4 * iteratedDeriv (n + 2) g 0 + ((n.choose 2 : ℝ) * 2) * iteratedDeriv n g 0 := by ring
        _ = 4 * iteratedDeriv (n + 2) g 0 + (n : ℝ) * ((n : ℝ) - 1) * iteratedDeriv n g 0 := by
            rw [hch2]
  have hsum2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        iteratedDeriv i id 0 * iteratedDeriv (n - i) (iteratedDeriv 1 g) 0 =
      (n : ℝ) * iteratedDeriv n g 0 := by
    rw [finset_sum_range_split' _ (by omega : 2 ≤ n + 1)]
    nth_rw 2 [Finset.sum_eq_zero fun i hi ↦ by
      rw [hp1_ge2 i (Finset.mem_Ico.mp hi).1, mul_zero, zero_mul]]
    rw [add_zero]
    have hp1_1 : iteratedDeriv 1 (id : ℝ → ℝ) 0 = 1 := by simp
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right, iteratedDeriv_zero, id_eq, hp1_1, mul_zero,
      zero_mul, mul_one, hcomp_iter, show n - 1 + 1 = n by omega]
  rw [hsum1, hsum2] at hzero
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using hzero
  · rw [ite_eq_left (by omega : 2 ≤ n)] at hzero; linarith

private theorem iteratedDeriv_four_mul_arsinh_half_sq_zero :
    let g : ℝ → ℝ := fun z ↦ (2 * Real.arsinh (z / 2)) ^ 2
    (∀ k : ℕ, iteratedDeriv (2 * k + 1) g 0 = 0) ∧
    (∀ k : ℕ, iteratedDeriv (2 * k) g 0 = ((2 * k).factorial : ℝ) * arsinhHalfSqCoeff k) := by
  intro g
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have hcomp := iteratedDeriv_comp_neg (2 * k + 1) g 0
    have heq : (fun z ↦ g (-z)) = g := funext fun z ↦ by
      simp only [g, neg_div, Real.arsinh_neg]; ring
    rw [heq, neg_zero, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_smul] at hcomp; linarith
  · induction k with
    | zero => simp [g]
    | succ k ih =>
      rcases k with _ | k
      · have h0 := ode_four_mul_arsinh_half_sq 0
        rw [show 2 * 1 = 2 by norm_num, iteratedDeriv_succ, iteratedDeriv_one,
          arsinhHalfSqCoeff_one]
        norm_num [Nat.factorial]; linarith
      · have hr : 4 * iteratedDeriv (2 * (k + 1) + 2) g 0 +
            ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * iteratedDeriv (2 * (k + 1)) g 0 = 0 :=
          iteratedDeriv_four_mul_arsinh_half_sq_rec (n := 2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) + 2 = 2 * (k + 1 + 1) by omega, ih] at hr
        have hstep := arsinhHalfSqCoeff_succ_mul (k + 1) (by omega)
        have hfac : ((2 * (k + 1 + 1)).factorial : ℝ) =
            (2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ) * ((2 * (k + 1)).factorial : ℝ) := by
          exact_mod_cast (by
            rw [show 2 * (k + 1 + 1) = (2 * (k + 1) + 1) + 1 by omega, Nat.factorial_succ,
              Nat.factorial_succ]; ring :
            (2 * (k + 1 + 1)).factorial =
              (2 * (k + 1) + 2) * (2 * (k + 1) + 1) * (2 * (k + 1)).factorial)
        rw [hfac]
        have hmul : 4 * ((2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ) *
              ((2 * (k + 1)).factorial : ℝ) * arsinhHalfSqCoeff (k + 1 + 1)) =
            -((2 * (k + 1) : ℕ) : ℝ) ^ 2 *
              (((2 * (k + 1)).factorial : ℝ) * arsinhHalfSqCoeff (k + 1)) := by
          calc 4 * ((2 * (k + 1) + 2 : ℝ) * (2 * (k + 1) + 1 : ℝ) *
                ((2 * (k + 1)).factorial : ℝ) * arsinhHalfSqCoeff (k + 1 + 1))
              = 4 * ((2 * (k + 1)).factorial : ℝ) *
                ((2 * (2 * ((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1)) *
                  arsinhHalfSqCoeff (k + 1 + 1)) := by push_cast; ring
            _ = -((2 * (k + 1) : ℕ) : ℝ) ^ 2 *
                (((2 * (k + 1)).factorial : ℝ) * arsinhHalfSqCoeff (k + 1)) := by
                rw [hstep]; push_cast; ring
        linarith

/-- All-orders exact combinatorial cancellation identity for `arsinhHalfSqCoeff` and
`evenCenteredDiffPolyCoeff`: for `1 ≤ m ≤ p`,
`∑ k ∈ Icc 1 (min p m), arsinhHalfSqCoeff k * evenCenteredDiffPolyCoeff k m` equals `1` if `m = 1`
and `0` otherwise. -/
theorem sum_arsinhHalfSqCoeff_mul_evenCenteredDiffPolyCoeff {p m : ℕ}
    (hm1 : 1 ≤ m) (hmp : m ≤ p) :
    ∑ k ∈ Finset.Icc 1 (min p m), arsinhHalfSqCoeff k * evenCenteredDiffPolyCoeff k m =
      if m = 1 then 1 else 0 := by
  rw [Nat.min_eq_right hmp]
  set g : ℝ → ℝ := fun z ↦ (2 * Real.arsinh (z / 2)) ^ 2
  set s : ℝ → ℝ := fun t ↦ 2 * Real.sinh (t / 2)
  set P : ℝ → ℝ := fun z ↦ ∑ k ∈ Finset.Icc 1 m, arsinhHalfSqCoeff k * z ^ (2 * k)
  have hg_cd : ContDiff ℝ (2 * m) g :=
    (contDiff_const.mul (Real.contDiff_arsinh.comp (contDiff_id.div_const 2))).pow 2
  have hderivs := iteratedDeriv_four_mul_arsinh_half_sq_zero
  have htay_eq_P : ∀ z : ℝ, taylorWithinEval g (2 * m) univ 0 z = P z := fun z ↦ by
    rw [taylor_within_apply]
    have hrange : ∀ n : ℕ, ∑ r ∈ Finset.range (2 * n + 1),
          ((r.factorial : ℝ)⁻¹ * (z - 0) ^ r) • iteratedDerivWithin r g univ 0 =
        ∑ k ∈ Finset.range (n + 1),
          (((2 * k).factorial : ℝ)⁻¹ * z ^ (2 * k)) * iteratedDeriv (2 * k) g 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n + 1),
          iteratedDerivWithin_univ, iteratedDerivWithin_univ, hderivs.1 n, smul_zero,
          add_zero, sub_zero, smul_eq_mul, show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    have h0term : (((2 * 0).factorial : ℝ)⁻¹ * z ^ (2 * 0)) * iteratedDeriv (2 * 0) g 0 = 0 := by
      simp [g]
    rw [hrange m, Finset.sum_range_succ', h0term, add_zero]; simp only [P]
    refine Finset.sum_nbij (· + 1)
      (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ hab ↦ by dsimp at hab; omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr
          (by simp only [Finset.mem_coe, Finset.mem_Icc] at hk; omega),
        by simp only [Finset.mem_coe, Finset.mem_Icc] at hk; dsimp; omega⟩) fun k _ ↦ ?_
    rw [hderivs.2 (k + 1)]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * (k + 1)))]
  have hgP_lo : (fun z : ℝ ↦ g z - P z) =o[𝓝 0] (fun z : ℝ ↦ z ^ (2 * m)) := by
    simpa [htay_eq_P] using taylor_isLittleO_univ (x₀ := 0) (n := 2 * m) hg_cd
  have hs_tendsto : Tendsto s (𝓝 0) (𝓝 0) := by
    have hc : Continuous s :=
      continuous_const.mul (Real.continuous_sinh.comp (continuous_id.div_const 2))
    simpa [s] using hc.tendsto 0
  have hcomp_lo : (fun t : ℝ ↦ t ^ 2 - P (s t)) =o[𝓝 0] (fun t : ℝ ↦ t ^ (2 * m)) := by
    refine ((hgP_lo.comp_tendsto hs_tendsto).trans_isBigO
      (two_mul_sinh_half_isLittleO_and_isBigO.2.pow (2 * m))).congr_left fun t ↦ ?_
    simp only [g, s, Function.comp_apply,
      show 2 * Real.sinh (t / 2) / 2 = Real.sinh (t / 2) by ring, Real.arsinh_sinh]; ring
  set R : ℝ → ℝ := fun t ↦ t ^ 2 - P (s t)
  have hPs_cd : ∀ k ∈ Finset.Icc 1 m,
      ContDiffAt ℝ (2 * m) (fun t : ℝ ↦ arsinhHalfSqCoeff k * s t ^ (2 * k)) 0 := fun k _ ↦
    (contDiff_const.mul ((contDiff_const.mul
      (Real.contDiff_sinh.comp (contDiff_id.div_const 2))).pow (2 * k))).contDiffAt
  have hR_cd : ContDiff ℝ (2 * m) R :=
    (contDiff_id.pow 2).sub <| ContDiff.sum fun k _ ↦ contDiff_const.mul
      ((contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_id.div_const 2))).pow (2 * k))
  have hR_deriv_zero := iteratedDeriv_eq_zero_of_isLittleO_pow hR_cd hcomp_lo (2 * m) le_rfl
  have hsub := iteratedDeriv_sub (contDiff_id.pow 2).contDiffAt (ContDiffAt.sum hPs_cd)
  change iteratedDeriv (2 * m) R 0 = iteratedDeriv (2 * m) (fun t : ℝ ↦ t ^ 2) 0 -
    iteratedDeriv (2 * m) (fun t : ℝ ↦ P (s t)) 0 at hsub
  have hfac_ne : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsum_d : iteratedDeriv (2 * m) (fun t : ℝ ↦ P (s t)) 0 = ((2 * m).factorial : ℝ) *
      ∑ k ∈ Finset.Icc 1 m, arsinhHalfSqCoeff k * evenCenteredDiffPolyCoeff k m := by
    rw [show (fun t : ℝ ↦ P (s t)) =
        fun t ↦ ∑ k ∈ Finset.Icc 1 m, arsinhHalfSqCoeff k * s t ^ (2 * k) from rfl,
      iteratedDeriv_fun_sum (Finset.Icc 1 m) hPs_cd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_mul_sinh_half_pow_zero,
      evenCenteredDiffPolyCoeff]; field_simp [hfac_ne]
  have hderiv_sq : iteratedDeriv (2 * m) (fun t : ℝ ↦ t ^ 2) 0 =
      if m = 1 then ((2 * m).factorial : ℝ) else 0 := by
    rw [iteratedDeriv_pow]; split_ifs with hm
    · subst hm; simp [Nat.descFactorial, Nat.factorial]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 2 < 2 * m)]
  rw [hsub, hsum_d, hderiv_sq, sub_eq_zero] at hR_deriv_zero
  split_ifs at hR_deriv_zero ⊢
  · exact mul_left_cancel₀ hfac_ne (by linarith)
  · exact (mul_eq_zero.mp hR_deriv_zero.symm).resolve_left hfac_ne

/-- Discrete subgrid Chebyshev finite-difference coefficient for refinement `n` and order `k`. -/
noncomputable def subgridDiffCoeff (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (-1 : ℝ) ^ k * 2 / (((2 * (k + 1)).factorial : ℝ)) *
      ∏ j ∈ Finset.range k, (((j + 1 : ℝ) ^ 2) - (1 / (n : ℝ)) ^ 2)

theorem subgridDiffCoeff_def (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    subgridDiffCoeff n k = (-1 : ℝ) ^ (k - 1) * 2 / ((2 * k).factorial : ℝ) *
      ∏ j ∈ Finset.range (k - 1), (((j + 1 : ℝ) ^ 2) - (1 / (n : ℝ)) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [subgridDiffCoeff]

@[simp, grind =] theorem subgridDiffCoeff_zero (n : ℕ) : subgridDiffCoeff n 0 = 0 := rfl

/-- Exact value `subgridDiffCoeff n 1 = 1`. -/
@[simp, grind =] theorem subgridDiffCoeff_one (n : ℕ) : subgridDiffCoeff n 1 = 1 := by
  norm_num [subgridDiffCoeff, Nat.factorial]

/-- Exact value `subgridDiffCoeff n 2 = -(1 / 12) * (1 - 1 / n^2)`. -/
theorem subgridDiffCoeff_two (n : ℕ) :
    subgridDiffCoeff n 2 = -(1 / 12 : ℝ) * (1 - 1 / (n : ℝ) ^ 2) := by
  simp [subgridDiffCoeff, Nat.factorial]; ring

/-- Exact value `subgridDiffCoeff n 3 = (1 / 90) * (1 - 1 / n^2) * (1 - 1 / (4 * n^2))`. -/
theorem subgridDiffCoeff_three (n : ℕ) :
    subgridDiffCoeff n 3 =
      (1 / 90 : ℝ) * (1 - 1 / (n : ℝ) ^ 2) * (1 - 1 / (4 * (n : ℝ) ^ 2)) := by
  simp [subgridDiffCoeff, Finset.prod_range_succ, Nat.factorial]; ring

/-- Continuum limit: `subgridDiffCoeff n k → arsinhHalfSqCoeff k` as `n → ∞`. -/
theorem tendsto_subgridDiffCoeff (k : ℕ) :
    Tendsto (fun n : ℕ ↦ subgridDiffCoeff n k) atTop (𝓝 (arsinhHalfSqCoeff k)) := by
  cases k with
  | zero => simp
  | succ k =>
    have hprod_eq : ∏ j ∈ Finset.range k, ((j + 1 : ℝ) ^ 2) = ((k.factorial : ℝ) ^ 2) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
    have hprod_tendsto :
        Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range k, (((j + 1 : ℝ) ^ 2) - (1 / (n : ℝ)) ^ 2))
          atTop (𝓝 (((k.factorial : ℝ) ^ 2))) := by
      rw [← hprod_eq]; refine tendsto_finsetProd (Finset.range k) fun j _ ↦ ?_
      have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_inv_atTop_zero.comp hnat).pow 2
      simpa using (tendsto_const_nhds (x := (j + 1 : ℝ) ^ 2)).sub hinv
    refine (hprod_tendsto.const_mul ((-1 : ℝ) ^ k * 2 / (((2 * (k + 1)).factorial : ℝ)))).congr'
      (Eventually.of_forall fun _ ↦ rfl) |>.trans ?_
    rw [show (-1 : ℝ) ^ k * 2 / (((2 * (k + 1)).factorial : ℝ)) * ((k.factorial : ℝ) ^ 2) =
      arsinhHalfSqCoeff (k + 1) by simp only [arsinhHalfSqCoeff]; ring]

end ArsinhAndSubgridCoefficients

/-! ### 2. Arbitrary-Order Taylor Expansions and `O(h^(2p))` Consistency -/

section TaylorConsistency

private theorem eval_add_mul_taylor_isBigO {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiff ℝ (N + 1) u) (x c : ℝ) :
    (fun h : ℝ ↦ u (x + c * h) - ∑ r ∈ Finset.range (N + 1),
      ((r.factorial : ℝ)⁻¹ * iteratedDeriv r u x) * (c * h) ^ r)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
  have htay_O : (fun y : ℝ ↦ u y - taylorWithinEval u N univ x y) =O[𝓝 x]
      (fun y : ℝ ↦ (y - x) ^ (N + 1)) := by
    refine ((taylor_isLittleO_univ hu).isBigO.add ((Asymptotics.isBigO_refl _ _).const_mul_left
      (((N + 1).factorial : ℝ)⁻¹ * iteratedDeriv (N + 1) u x))).congr_left fun _ ↦ ?_
    rw [taylorWithinEval_succ, iteratedDerivWithin_univ, smul_eq_mul, Nat.factorial_succ]
    push_cast; ring
  have htend : Tendsto (fun h : ℝ ↦ x + c * h) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun h : ℝ ↦ x + c * h) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa using hc.tendsto 0
  have hpow : (fun h : ℝ ↦ (x + c * h - x) ^ (N + 1)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
    rw [show (fun h : ℝ ↦ (x + c * h - x) ^ (N + 1)) = fun h ↦ c ^ (N + 1) * h ^ (N + 1) by
      ext h; rw [add_sub_cancel_left, mul_pow]]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine ((htay_O.comp_tendsto htend).trans hpow).congr_left fun _ ↦ ?_
  simp only [Function.comp_apply, taylor_within_apply]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [iteratedDerivWithin_univ, add_sub_cancel_left, smul_eq_mul]; ring

/-- Arbitrary-order Taylor expansion of `evenCenteredDiff k h u x`: for `ContDiff ℝ (2 * p + 2) u`
and `k ≤ p`,
`evenCenteredDiff k h u x - ∑ m ∈ Icc k p, (α_{k,m} * u^(2m)(x)) * h^(2m) = O(h^(2p + 2))`. -/
theorem evenCenteredDiff_taylor_isBigO {u : ℝ → ℝ} {p k : ℕ}
    (hu : ContDiff ℝ (2 * p + 2) u) (hkp : k ≤ p) (x : ℝ) :
    (fun h : ℝ ↦ evenCenteredDiff k h u x -
      ∑ m ∈ Finset.Icc k p,
        (evenCenteredDiffPolyCoeff k m * iteratedDeriv (2 * m) u x) * h ^ (2 * m))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (2 * p + 2)) := by
  have hu' : ContDiff ℝ ((2 * p + 1 : ℕ) + 1) u := by convert hu using 1; push_cast; ring
  refine (isBigO_fun_sum (s := Finset.range (2 * k + 1)) fun j _ ↦
    (eval_add_mul_taylor_isBigO hu' x ((j : ℝ) - k)).const_mul_left
      ((-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ))).congr_left fun h ↦ ?_
  rw [evenCenteredDiff_eq_sum_choose, Finset.sum_congr rfl fun j _ ↦ show
    ((-1 : ℤ) ^ j * (Nat.choose (2 * k) j : ℤ)) • u (x + ((j : ℤ) - (k : ℤ)) • h) =
    ((-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ)) * u (x + ((j : ℝ) - k) * h) by
      simp only [zsmul_eq_mul]; push_cast; rfl]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
  have hcomm : ∑ x_1 ∈ Finset.range (2 * k + 1), ∑ x_2 ∈ Finset.range (2 * p + 2),
        (-1 : ℝ) ^ x_1 * (Nat.choose (2 * k) x_1 : ℝ) *
          (((x_2.factorial : ℝ)⁻¹ * iteratedDeriv x_2 u x) * (((x_1 : ℝ) - k) * h) ^ x_2) =
      ∑ r ∈ Finset.range (2 * p + 2), ((r.factorial : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) *
          ((j : ℝ) - k) ^ r) * iteratedDeriv r u x * h ^ r := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
  rw [hcomm]
  have haux : ∀ n : ℕ, ∑ r ∈ Finset.range (2 * n), ((r.factorial : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) *
          ((j : ℝ) - k) ^ r) * iteratedDeriv r u x * h ^ r =
      ∑ m ∈ Finset.range n,
        (evenCenteredDiffPolyCoeff k m * iteratedDeriv (2 * m) u x) * h ^ (2 * m) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n), sum_choose_centered_pow_odd,
        mul_zero, zero_mul, zero_mul, add_zero]; rfl
  rw [show 2 * p + 2 = 2 * (p + 1) by omega, haux (p + 1),
    finset_sum_range_split' _ (by omega : k ≤ p + 1), Finset.sum_eq_zero fun m hm ↦ by
      rw [evenCenteredDiffPolyCoeff_eq_zero_of_lt (Finset.mem_range.mp hm), zero_mul, zero_mul],
    zero_add]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

/-- Explicit `O(h^6)` Taylor expansion for `evenCenteredDiff 1`. -/
theorem evenCenteredDiff_one_taylor_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 6 u) (x : ℝ) :
    (fun h : ℝ ↦ evenCenteredDiff 1 h u x -
      (iteratedDeriv 2 u x * h ^ 2 + (1 / 12 : ℝ) * iteratedDeriv 4 u x * h ^ 4))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 6) := by
  refine (evenCenteredDiff_taylor_isBigO (p := 2) (k := 1) hu (by omega) x).congr_left fun _ ↦ ?_
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2),
    evenCenteredDiffPolyCoeff_self, evenCenteredDiffPolyCoeff_one_two]; ring

/-- Explicit `O(h^8)` Taylor expansion for `evenCenteredDiff 2`. -/
theorem evenCenteredDiff_two_taylor_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 8 u) (x : ℝ) :
    (fun h : ℝ ↦ evenCenteredDiff 2 h u x -
      (iteratedDeriv 4 u x * h ^ 4 + (1 / 6 : ℝ) * iteratedDeriv 6 u x * h ^ 6))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 8) := by
  refine (evenCenteredDiff_taylor_isBigO (p := 3) (k := 2) hu (by omega) x).congr_left fun _ ↦ ?_
  rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide : 2 ≠ 3),
    evenCenteredDiffPolyCoeff_self, evenCenteredDiffPolyCoeff_two_three]; ring

/-- Explicit `O(h^8)` Taylor expansion for `evenCenteredDiff 3`. -/
theorem evenCenteredDiff_three_taylor_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 8 u) (x : ℝ) :
    (fun h : ℝ ↦ evenCenteredDiff 3 h u x - iteratedDeriv 6 u x * h ^ 6)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 8) := by
  refine (evenCenteredDiff_taylor_isBigO (p := 3) (k := 3) hu le_rfl x).congr_left fun _ ↦ ?_
  simp [evenCenteredDiffPolyCoeff_self]

/-- Explicit `O(h^5)` Taylor expansion for `oddAvgDiff`. -/
theorem oddAvgDiff_taylor_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (x : ℝ) :
    (fun h : ℝ ↦ oddAvgDiff h u x -
      (iteratedDeriv 1 u x * h + (1 / 6 : ℝ) * iteratedDeriv 3 u x * h ^ 3))
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  refine (((eval_add_mul_taylor_isBigO (N := 4) hu x 1).sub
    (eval_add_mul_taylor_isBigO (N := 4) hu x (-1))).const_mul_left (1 / 2 : ℝ)).congr_left
    fun h ↦ ?_
  simp only [oddAvgDiff_def, smul_eq_mul, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.factorial, one_mul, neg_one_mul]
  rw [show x + (-h) = x - h by ring]; norm_num; ring

/-- Explicit `O(h^5)` Taylor expansion for `oddMixedCenteredDiff 1`. -/
theorem oddMixedCenteredDiff_one_taylor_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (x : ℝ) :
    (fun h : ℝ ↦ oddMixedCenteredDiff 1 h u x - iteratedDeriv 3 u x * h ^ 3)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  refine (((((eval_add_mul_taylor_isBigO (N := 4) hu x 2).sub
    ((eval_add_mul_taylor_isBigO (N := 4) hu x 1).const_mul_left 2)).add
    ((eval_add_mul_taylor_isBigO (N := 4) hu x (-1)).const_mul_left 2)).sub
    (eval_add_mul_taylor_isBigO (N := 4) hu x (-2))).const_mul_left (1 / 2 : ℝ)).congr_left
    fun h ↦ ?_
  simp only [oddMixedCenteredDiff_one, smul_eq_mul, zsmul_eq_mul, Int.cast_ofNat,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
    one_mul, neg_one_mul]
  rw [show x + (-2 : ℝ) * h = x - 2 * h by ring, show x + (-h) = x - h by ring]; norm_num; ring

/-- The `p`-term truncated hyperbolic `arsinh` centered-difference Laplacian in 1D. -/
noncomputable def truncatedArsinhLaplacian1D (p : ℕ) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  h ^ (-2 : ℤ) * ∑ k ∈ Finset.Icc 1 p, arsinhHalfSqCoeff k * evenCenteredDiff k h u x

theorem truncatedArsinhLaplacian1D_def (p : ℕ) (h : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    truncatedArsinhLaplacian1D p h u x =
      h ^ (-2 : ℤ) * ∑ k ∈ Finset.Icc 1 p, arsinhHalfSqCoeff k * evenCenteredDiff k h u x := rfl

/-- Main arbitrary-order consistency theorem: for every `p ≥ 1`, `ContDiff ℝ (2 * p + 2) u`,
and `x : ℝ`, `truncatedArsinhLaplacian1D p h u x - u''(x) = O(h^(2p))` as `h → 0`, `h ≠ 0`. -/
theorem truncatedArsinhLaplacian1D_sub_deriv2_isBigO {u : ℝ → ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hu : ContDiff ℝ (2 * p + 2) u) (x : ℝ) :
    (fun h : ℝ ↦ truncatedArsinhLaplacian1D p h u x - iteratedDeriv 2 u x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (2 * p)) := by
  have hsum_O : (fun h : ℝ ↦
        (∑ k ∈ Finset.Icc 1 p, arsinhHalfSqCoeff k * evenCenteredDiff k h u x) -
          iteratedDeriv 2 u x * h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ (2 * p + 2)) := by
    refine (isBigO_fun_sum (s := Finset.Icc 1 p) fun k hk ↦
      (evenCenteredDiff_taylor_isBigO hu (Finset.mem_Icc.mp hk).2 x).const_mul_left
        (arsinhHalfSqCoeff k)).congr_left fun h ↦ ?_
    simp only [mul_sub, Finset.sum_sub_distrib]; congr 1
    have hswap : ∑ k ∈ Finset.Icc 1 p, arsinhHalfSqCoeff k * ∑ m ∈ Finset.Icc k p,
          (evenCenteredDiffPolyCoeff k m * iteratedDeriv (2 * m) u x) * h ^ (2 * m) =
        ∑ m ∈ Finset.Icc 1 p, (∑ k ∈ Finset.Icc 1 (min p m),
          arsinhHalfSqCoeff k * evenCenteredDiffPolyCoeff k m) *
          (iteratedDeriv (2 * m) u x * h ^ (2 * m)) := by
      have h1 : ∀ k ∈ Finset.Icc 1 p, arsinhHalfSqCoeff k * ∑ m ∈ Finset.Icc k p,
            (evenCenteredDiffPolyCoeff k m * iteratedDeriv (2 * m) u x) * h ^ (2 * m) =
          ∑ m ∈ Finset.Icc 1 p, if k ≤ m then
            (arsinhHalfSqCoeff k * evenCenteredDiffPolyCoeff k m) *
              (iteratedDeriv (2 * m) u x * h ^ (2 * m)) else 0 := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ by ring
        ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm; rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hswap]
    have hsum_eval : ∑ m ∈ Finset.Icc 1 p, (∑ k ∈ Finset.Icc 1 (min p m),
          arsinhHalfSqCoeff k * evenCenteredDiffPolyCoeff k m) *
          (iteratedDeriv (2 * m) u x * h ^ (2 * m)) =
        ∑ m ∈ Finset.Icc 1 p,
          (if m = 1 then 1 else 0) * (iteratedDeriv (2 * m) u x * h ^ (2 * m)) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        rw [sum_arsinhHalfSqCoeff_mul_evenCenteredDiffPolyCoeff hm.1 hm.2]
    rw [hsum_eval]; simp [Finset.mem_Icc, hp]
  refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (-2 : ℤ)) (𝓝[≠] 0)).mul
    (hsum_O.mono nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [truncatedArsinhLaplacian1D, mul_sub]; congr 1
    rw [zpow_neg, zpow_ofNat, mul_comm (h ^ 2)⁻¹, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hh),
      mul_one]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [zpow_neg, zpow_ofNat, pow_add, mul_comm (h ^ (2 * p)), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hh), one_mul]

/-- Exact formula for `evenCenteredDiff k h (fun t ↦ t ^ d) 0` on monomials. -/
theorem evenCenteredDiff_pow_zero (k d : ℕ) (h : ℝ) :
    evenCenteredDiff k h (fun t : ℝ ↦ t ^ d) 0 =
      (∑ j ∈ Finset.range (2 * k + 1),
        (-1 : ℝ) ^ j * (Nat.choose (2 * k) j : ℝ) * ((j : ℝ) - k) ^ d) * h ^ d := by
  rw [evenCenteredDiff_eq_sum_choose, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [zero_add, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_sub, mul_pow]; ring

/-- Polynomial exactness witness: for `d < 2 * p + 2` and `h ≠ 0`,
`truncatedArsinhLaplacian1D p h (fun t ↦ t ^ d) 0 = iteratedDeriv 2 (fun t ↦ t ^ d) 0`. -/
theorem truncatedArsinhLaplacian1D_pow_eq_iteratedDeriv {p d : ℕ}
    (hd : d < 2 * p + 2) {h : ℝ} (hh : h ≠ 0) :
    truncatedArsinhLaplacian1D p h (fun t : ℝ ↦ t ^ d) 0 =
      iteratedDeriv 2 (fun t : ℝ ↦ t ^ d) 0 := by
  rw [truncatedArsinhLaplacian1D]
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [mul_zero, show (fun t : ℝ ↦ t ^ 0) = fun _ ↦ (1 : ℝ) by ext; simp,
        iteratedDeriv_const, ite_eq_right (by decide : 2 ≠ 0), Finset.sum_eq_zero fun k hk ↦ by
        rw [evenCenteredDiff_const (Finset.mem_Icc.mp hk).1, mul_zero], mul_zero]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hmp : m ≤ p := by omega
      have hsum : ∑ k ∈ Finset.Icc 1 p,
            arsinhHalfSqCoeff k * evenCenteredDiff k h (fun t : ℝ ↦ t ^ (2 * m)) 0 =
          ((2 * m).factorial : ℝ) * h ^ (2 * m) *
            ∑ k ∈ Finset.Icc 1 (min p m), arsinhHalfSqCoeff k * evenCenteredDiffPolyCoeff k m := by
        have hterm : ∀ k ∈ Finset.Icc 1 p,
            arsinhHalfSqCoeff k * evenCenteredDiff k h (fun t : ℝ ↦ t ^ (2 * m)) 0 =
              ((2 * m).factorial : ℝ) * h ^ (2 * m) *
                (arsinhHalfSqCoeff k * evenCenteredDiffPolyCoeff k m) := fun k _ ↦ by
          rw [evenCenteredDiff_pow_zero, evenCenteredDiffPolyCoeff]
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
        have htail :
            ∑ k ∈ Finset.Ioc m p, arsinhHalfSqCoeff k * evenCenteredDiffPolyCoeff k m = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [evenCenteredDiffPolyCoeff_eq_zero_of_lt (Finset.mem_Ioc.mp hk).1, mul_zero]
        rw [Nat.min_eq_right hmp,
          show Finset.Icc 1 p = Finset.Icc 1 m ∪ Finset.Ioc m p by
            ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega,
          Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
            simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega), htail, add_zero]
      rw [hsum, sum_arsinhHalfSqCoeff_mul_evenCenteredDiffPolyCoeff hm1 hmp, iteratedDeriv_pow]
      split_ifs with hm
      · subst hm
        rw [show 2 * 1 = 2 by norm_num, zpow_neg, zpow_ofNat, mul_one,
          mul_comm ((2 : ℕ).factorial : ℝ), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hh),
          one_mul, Nat.sub_self, pow_zero, mul_one]
        norm_num [Nat.factorial, Nat.descFactorial]
      · simp [zero_pow (by omega : 2 * m - 2 ≠ 0)]
  · rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [evenCenteredDiff_pow_zero, sum_choose_centered_pow_odd, zero_mul, mul_zero],
      mul_zero, iteratedDeriv_pow]
    rcases m with _ | m
    · simp [Nat.descFactorial]
    · rw [zero_pow (by omega : 2 * (m + 1) + 1 - 2 ≠ 0), mul_zero]

/-- Sharp leading-error witness on `u(t) = t ^ (2 * p + 2)` at `x = 0`:
for every `p ≥ 1` and `h ≠ 0`, the truncation error equals
`-((2 * p + 2)! * arsinhHalfSqCoeff (p + 1)) * h ^ (2 * p)` with non-vanishing leading constant,
showing that the `O(h^(2p))` rate in `truncatedArsinhLaplacian1D_sub_deriv2_isBigO` is sharp. -/
theorem truncatedArsinhLaplacian1D_pow_leading_error {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : h ≠ 0) :
    truncatedArsinhLaplacian1D p h (fun t : ℝ ↦ t ^ (2 * p + 2)) 0 -
        iteratedDeriv 2 (fun t : ℝ ↦ t ^ (2 * p + 2)) 0 =
      -(((2 * p + 2).factorial : ℝ) * arsinhHalfSqCoeff (p + 1)) * h ^ (2 * p) ∧
    -(((2 * p + 2).factorial : ℝ) * arsinhHalfSqCoeff (p + 1)) ≠ 0 := by
  have hcancel := sum_arsinhHalfSqCoeff_mul_evenCenteredDiffPolyCoeff (p := p + 1) (m := p + 1)
    (by omega) le_rfl
  rw [min_self, ite_eq_right (by omega : p + 1 ≠ 1),
    show Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), evenCenteredDiffPolyCoeff_self, mul_one] at hcancel
  have hsum_p : ∑ k ∈ Finset.Icc 1 p, arsinhHalfSqCoeff k * evenCenteredDiffPolyCoeff k (p + 1) =
      -arsinhHalfSqCoeff (p + 1) := by linarith
  have hderiv2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ (2 * p + 2)) 0 = 0 := by
    rw [iteratedDeriv_pow, zero_pow (by omega : 2 * p + 2 - 2 ≠ 0), mul_zero]
  have hval : truncatedArsinhLaplacian1D p h (fun t : ℝ ↦ t ^ (2 * p + 2)) 0 =
      -(((2 * p + 2).factorial : ℝ) * arsinhHalfSqCoeff (p + 1)) * h ^ (2 * p) := by
    rw [truncatedArsinhLaplacian1D]
    have hsum : ∑ k ∈ Finset.Icc 1 p,
          arsinhHalfSqCoeff k * evenCenteredDiff k h (fun t : ℝ ↦ t ^ (2 * p + 2)) 0 =
        ((2 * p + 2).factorial : ℝ) * h ^ (2 * p + 2) *
          ∑ k ∈ Finset.Icc 1 p, arsinhHalfSqCoeff k * evenCenteredDiffPolyCoeff k (p + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [evenCenteredDiff_pow_zero, evenCenteredDiffPolyCoeff,
        show 2 * (p + 1) = 2 * p + 2 by omega]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * p + 2))]
    rw [hsum, hsum_p, zpow_neg, zpow_ofNat, pow_add]; field_simp [pow_ne_zero 2 hh]
  refine ⟨by rw [hval, hderiv2, sub_zero], neg_ne_zero.mpr (mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ?_)⟩
  simp only [arsinhHalfSqCoeff]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero p (by norm_num)))
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

end TaylorConsistency

end NumericalAnalysis
