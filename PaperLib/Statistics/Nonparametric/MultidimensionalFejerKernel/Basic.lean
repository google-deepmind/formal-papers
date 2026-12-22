module

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Univariate Bartlett Weights, Dirichlet Kernels, and Fejér Kernels on the Unit Circle

This module develops the one-dimensional harmonic-analytic kernels on the additive unit circle
`UnitAddCircle = ℝ / ℤ` underlying Cesàro–Fejér summation and Bartlett spectral-density estimation:

1. The discrete **Bartlett (triangular) lag weight** `PaperLib.AddCircle.bartlettWeight N k`
   supported on `|k| < N`, together with its exact diagonal pair-counting identity over
   `Finset.range N ×ˢ Finset.range N`, sum identity, and asymptotic limit as `N → ∞`.
2. The **Dirichlet kernel** `PaperLib.AddCircle.dirichletKernel N x`, its complex exponential sum
   representation, symmetry, unit integral, closed-form trigonometric telescoping identity, and
   explicit negative value at `1 / 2` demonstrating sign-indefiniteness.
3. The **Fejér kernel** `PaperLib.AddCircle.fejerKernel N x`, its three classical algebraic
   equivalences (Bartlett-weighted Fourier polynomial, Cesàro mean of Dirichlet kernels, and
   squared trigonometric quotient), Fourier coefficients, unit mass, Jordan off-origin `L^∞` bound
   in the quotient norm, neighborhood-complement tail decay, and sharp `O(N^{-α})`
   fractional-moment bound for `α ∈ (0, 1)`.

## Main declarations

* `PaperLib.AddCircle.bartlettWeight`, `PaperLib.AddCircle.bartlettWeight_ne_zero_iff`: discrete
  Bartlett lag weight `(1 - |k| / N)_+` for `N : ℕ`, `k : ℤ`, and its open-interval support `{k :
  |k| < N}`.
* `PaperLib.AddCircle.mul_bartlettWeight_eq_card_diag`,
  `PaperLib.AddCircle.summable_bartlettWeight`, `PaperLib.AddCircle.tsum_bartlettWeight`,
  `PaperLib.AddCircle.tsum_bartlettWeight_zero`: diagonal pair-counting identity on `{0, …, N -
  1}²`, summability on `ℤ`, and `ℓ¹` mass `N` (`0` at `N = 0`).
* `PaperLib.AddCircle.dirichletKernel`: symmetric Dirichlet kernel on `UnitAddCircle`.
* `PaperLib.AddCircle.sin_pi_mul_dirichletKernel_coe`,
  `PaperLib.AddCircle.dirichletKernel_coe_of_sin_ne_zero`: trigonometric telescoping and
  closed-form quotient identities for the Dirichlet kernel.
* `PaperLib.AddCircle.dirichletKernel_one_half`: witness `dirichletKernel 1 (1 / 2) = -1` of
  negativity.
* `PaperLib.AddCircle.fejerKernel`: univariate Fejér kernel on `UnitAddCircle`.
* `PaperLib.AddCircle.ofReal_fejerKernel_eq_sum_bartlettWeight`: Bartlett–Fourier expansion of the
  Fejér kernel.
* `PaperLib.AddCircle.fejerKernel_eq_cesaro_dirichletKernel`: Cesàro-mean Dirichlet representation
  of the Fejér kernel.
* `PaperLib.AddCircle.mul_sin_sq_fejerKernel_coe`,
  `PaperLib.AddCircle.fejerKernel_coe_of_sin_ne_zero`: closed-form trigonometric identity for the
  Fejér kernel.
* `PaperLib.AddCircle.fourierCoeff_fejerKernel`: Fourier coefficients of the Fejér kernel equal the
  Bartlett weights.
* `PaperLib.AddCircle.integral_fejerKernel`: unit integral of `fejerKernel N` on `UnitAddCircle`
  for `0 < N`.
* `PaperLib.AddCircle.fejerKernel_le_inv_four_mul_norm_sq`: Jordan off-origin bound `(4 N ‖x‖²)⁻¹`.
* `PaperLib.AddCircle.tendsto_setIntegral_compl_fejerKernel`: approximate-identity tail
  concentration.
* `PaperLib.AddCircle.integral_fejerKernel_mul_norm_rpow_le`: fractional-moment bound for `0 < α <
  1`.

## References

* Krystian Kazaniecki, Michał Wojciechowski, *On Bernstein type quantitative estimates for
  Ornstein non-inequalities*, arXiv:2206.13666 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal Finset Topology

namespace PaperLib.AddCircle

open _root_.AddCircle (coe_equivIoc equivIoc haarAddCircle lintegral_comp_norm_le
  norm_coe_eq_abs_iff)

/-! ### 1. Discrete Bartlett (triangular) lag weight -/

/-- Discrete Bartlett (triangular) lag weight `(1 - |k| / N)_+` for bandwidth `N : ℕ` and integer
lag `k : ℤ`, taking value `0` whenever `N ≤ |k|` (in particular identically `0` at `N = 0`). -/
def bartlettWeight (N : ℕ) (k : ℤ) : ℝ :=
  if k.natAbs < N then 1 - (k.natAbs : ℝ) / N else 0

/-- Definitional unfolding of `PaperLib.AddCircle.bartlettWeight`. -/
theorem bartlettWeight_def (N : ℕ) (k : ℤ) :
    bartlettWeight N k = if k.natAbs < N then 1 - (k.natAbs : ℝ) / N else 0 := by
  rfl

/-- At zero bandwidth `N = 0`, the discrete Bartlett weight vanishes for every lag `k`. -/
@[simp, grind =]
theorem bartlettWeight_zero_left (k : ℤ) : bartlettWeight 0 k = 0 := by
  simp [bartlettWeight]

/-- At zero lag `k = 0`, the discrete Bartlett weight equals `1` for every positive bandwidth
`0 < N`. -/
@[simp, grind =]
theorem bartlettWeight_zero_right {N : ℕ} (hN : 0 < N) : bartlettWeight N 0 = 1 := by
  simp [bartlettWeight, hN]

/-- The discrete Bartlett weight is even in the integer lag `k`. -/
@[simp, grind =]
theorem bartlettWeight_neg (N : ℕ) (k : ℤ) : bartlettWeight N (-k) = bartlettWeight N k := by
  simp [bartlettWeight]

/-- Explicit formula `1 - |k| / N` for `PaperLib.AddCircle.bartlettWeight N k` when `|k| < N`. -/
theorem bartlettWeight_of_lt {N : ℕ} {k : ℤ} (hk : k.natAbs < N) :
    bartlettWeight N k = 1 - (k.natAbs : ℝ) / N := by
  simp [bartlettWeight, hk]

/-- Vanishing of `PaperLib.AddCircle.bartlettWeight N k` when `N ≤ |k|`. -/
theorem bartlettWeight_of_le {N : ℕ} {k : ℤ} (hk : N ≤ k.natAbs) :
    bartlettWeight N k = 0 := by
  simp [bartlettWeight, Nat.not_lt.mpr hk]

/-- For positive bandwidth `0 < N`, `bartlettWeight N k` coincides with the positive-part formula
`max 0 (1 - |k| / N)`. -/
theorem bartlettWeight_eq_max {N : ℕ} (hN : 0 < N) (k : ℤ) :
    bartlettWeight N k = max 0 (1 - (k.natAbs : ℝ) / N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hk : k.natAbs < N
  · rw [bartlettWeight_of_lt hk, max_eq_right]
    have hle : (k.natAbs : ℝ) ≤ N := Nat.cast_le.mpr hk.le
    exact sub_nonneg.mpr ((div_le_one hN_pos).mpr hle)
  · have hge : N ≤ k.natAbs := Nat.not_lt.mp hk
    rw [bartlettWeight_of_le hge, max_eq_left]
    have hle : (N : ℝ) ≤ k.natAbs := Nat.cast_le.mpr hge
    exact sub_nonpos.mpr ((one_le_div hN_pos).mpr hle)

/-- Bartlett weights are nonnegative for all `N : ℕ` and `k : ℤ`. -/
theorem bartlettWeight_nonneg (N : ℕ) (k : ℤ) : 0 ≤ bartlettWeight N k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [bartlettWeight_eq_max hN]
    exact le_max_left _ _

/-- Bartlett weights never exceed `1`. -/
theorem bartlettWeight_le_one (N : ℕ) (k : ℤ) : bartlettWeight N k ≤ 1 := by
  by_cases hk : k.natAbs < N
  · rw [bartlettWeight_of_lt hk]
    linarith [div_nonneg (Nat.cast_nonneg k.natAbs : (0 : ℝ) ≤ k.natAbs)
      (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · rw [bartlettWeight_of_le (Nat.not_lt.mp hk)]
    exact zero_le_one

/-- The support of `bartlettWeight N` is the open-boundary discrete interval `{k : ℤ | |k| < N}`:
`bartlettWeight N k ≠ 0` if and only if `k.natAbs < N`. -/
theorem bartlettWeight_ne_zero_iff (N : ℕ) (k : ℤ) :
    bartlettWeight N k ≠ 0 ↔ k.natAbs < N := by
  constructor
  · intro h
    by_contra hge
    exact h (bartlettWeight_of_le (Nat.not_lt.mp hge))
  · intro hk
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hk)
    have hlt : (k.natAbs : ℝ) / N < 1 := (div_lt_one hN).mpr (Nat.cast_lt.mpr hk)
    rw [bartlettWeight_of_lt hk]
    linarith

private lemma card_diag_range_eq (N : ℕ) (k : ℤ) :
    #{p ∈ Finset.range N ×ˢ Finset.range N | (p.1 : ℤ) - p.2 = k} = N - k.natAbs := by
  by_cases hk : k.natAbs < N
  · rcases le_or_gt 0 k with hk0 | hk0
    · have hk_eq : k = (k.natAbs : ℤ) := (Int.natAbs_of_nonneg hk0).symm
      rw [ ← Finset.card_range (N - k.natAbs)]
      symm
      refine Finset.card_bij (fun j _ ↦ (j + k.natAbs, j)) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        refine ⟨⟨by omega, by omega⟩, by omega⟩
      · intro j₁ _ j₂ _ h
        exact (Prod.mk.inj h).2
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        exact ⟨p.2, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
    · have hk_eq : k = -(k.natAbs : ℤ) := by omega
      rw [← Finset.card_range (N - k.natAbs)]
      symm
      refine Finset.card_bij (fun i _ ↦ (i, i + k.natAbs)) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        refine ⟨⟨by omega, by omega⟩, by omega⟩
      · intro i₁ _ i₂ _ h
        exact (Prod.mk.inj h).1
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        exact ⟨p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
  · have hge : N ≤ k.natAbs := Nat.not_lt.mp hk
    rw [Nat.sub_eq_zero_of_le hge, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    omega

/-- **Diagonal pair-counting identity**: `N * bartlettWeight N k` counts the ordered index pairs
`(m₁, m₂) ∈ {0, …, N - 1}²` at lag `m₁ - m₂ = k`, for every `N : ℕ` (including `N = 0`). -/
theorem mul_bartlettWeight_eq_card_diag (N : ℕ) (k : ℤ) :
    (N : ℝ) * bartlettWeight N k =
      (#{p ∈ Finset.range N ×ˢ Finset.range N | (p.1 : ℤ) - p.2 = k} : ℝ) := by
  rw [card_diag_range_eq]
  by_cases hk : k.natAbs < N
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
    rw [bartlettWeight_of_lt hk, Nat.cast_sub hk.le]
    field_simp [hN_ne]
  · have hge : N ≤ k.natAbs := Nat.not_lt.mp hk
    rw [bartlettWeight_of_le hge, mul_zero, Nat.sub_eq_zero_of_le hge, Nat.cast_zero]

/-- For `0 < N`, the Bartlett weights over `[-N, N]` sum to `N`. -/
theorem sum_bartlettWeight {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, bartlettWeight N k = N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  apply mul_left_cancel₀ hN_ne
  rw [Finset.mul_sum]
  simp_rw [mul_bartlettWeight_eq_card_diag]
  have hmaps : ∀ p ∈ Finset.range N ×ˢ Finset.range N,
      (p.1 : ℤ) - p.2 ∈ Finset.Icc (-(N : ℤ)) N := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_Icc]
    omega
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  simp only [Finset.card_product, Finset.card_range] at hfib
  rw [← Nat.cast_sum, hfib.symm, Nat.cast_mul]

/-- For every bandwidth `N : ℕ`, `bartlettWeight N` vanishes outside `[-N, N]` and is therefore
summable on `ℤ`. -/
theorem summable_bartlettWeight (N : ℕ) : Summable (bartlettWeight N) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun k hk ↦
    bartlettWeight_of_le (by rw [Finset.mem_Icc] at hk; omega)

/-- For `0 < N`, the infinite sum of `bartlettWeight N` over `ℤ` equals `N`. -/
theorem tsum_bartlettWeight {N : ℕ} (hN : 0 < N) :
    ∑' k : ℤ, bartlettWeight N k = N := by
  rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N) fun k hk ↦
    bartlettWeight_of_le (by rw [Finset.mem_Icc] at hk; omega)]
  exact sum_bartlettWeight hN

/-- At bandwidth `N = 0`, `bartlettWeight 0` vanishes identically and its `ℤ`-series sums to
`0`. -/
theorem tsum_bartlettWeight_zero : ∑' k : ℤ, bartlettWeight 0 k = 0 := by
  simp

/-- For every fixed integer lag `k`, `bartlettWeight N k → 1` as `N → ∞`. -/
theorem tendsto_bartlettWeight_atTop (k : ℤ) :
    Tendsto (fun N ↦ bartlettWeight N k) atTop (nhds 1) := by
  have hev : (fun N : ℕ ↦ 1 - (k.natAbs : ℝ) / N) =ᶠ[atTop] fun N ↦ bartlettWeight N k := by
    filter_upwards [eventually_gt_atTop k.natAbs] with N hN
    exact (bartlettWeight_of_lt hN).symm
  refine Tendsto.congr' hev ?_
  have hdiv : Tendsto (fun N : ℕ ↦ (k.natAbs : ℝ) / N) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv

/-! ### 2. Univariate Dirichlet kernel on `UnitAddCircle` -/

/-- The symmetric **Dirichlet kernel** of order `N` on `UnitAddCircle`, defined as the real part of
the symmetric Fourier partial sum over `[-N, N]`. -/
noncomputable def dirichletKernel (N : ℕ) (x : UnitAddCircle) : ℝ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (AddCircle.fourier k x).re

/-- Definitional unfolding of `PaperLib.AddCircle.dirichletKernel`. -/
theorem dirichletKernel_def (N : ℕ) (x : UnitAddCircle) :
    dirichletKernel N x = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (AddCircle.fourier k x).re := by
  rfl

/-- Complex exponential sum form of `dirichletKernel`: pairing `k` and `-k` cancels imaginary parts,
so `(dirichletKernel N x : ℂ) = ∑_{k = -N}^N e_k(x)`. -/
theorem ofReal_dirichletKernel (N : ℕ) (x : UnitAddCircle) :
    (dirichletKernel N x : ℂ) = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, AddCircle.fourier k x := by
  set S : ℂ := ∑ k ∈ Finset.Icc (-(N : ℤ)) N, AddCircle.fourier k x
  have hconj : conj S = S := by
    simp only [S, map_sum, ← AddCircle.fourier_neg]
    refine Finset.sum_nbij (fun k ↦ -k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ _ k₂ _ h
      exact neg_inj.mp h
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨-k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), neg_neg k⟩
  have hre : (S.re : ℂ) = S := Complex.conj_eq_iff_re.mp hconj
  simpa [S, dirichletKernel, Complex.re_sum] using hre

/-- The order-`0` Dirichlet kernel is identically `1` on `UnitAddCircle`. -/
@[simp, grind =]
theorem dirichletKernel_zero_left (x : UnitAddCircle) : dirichletKernel 0 x = 1 := by
  simp [dirichletKernel]

/-- At the origin `0 : UnitAddCircle`, `dirichletKernel N 0 = 2 * N + 1`. -/
@[simp, grind =]
theorem dirichletKernel_zero_right (N : ℕ) : dirichletKernel N 0 = 2 * (N : ℝ) + 1 := by
  simp only [dirichletKernel, AddCircle.fourier_eval_zero, Complex.one_re, Finset.sum_const,
    Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul]
  have h : ((N : ℤ) + 1 + N).toNat = 2 * N + 1 := by omega
  rw [h]
  push_cast
  ring

/-- The Dirichlet kernel is an even function on `UnitAddCircle`. -/
@[simp, grind =]
theorem dirichletKernel_neg (N : ℕ) (x : UnitAddCircle) :
    dirichletKernel N (-x) = dirichletKernel N x := by
  simp only [dirichletKernel, AddCircle.fourier_apply, smul_neg, AddCircle.fourier_neg',
    Complex.conj_re]

/-- The Dirichlet kernel `dirichletKernel N` is continuous on `UnitAddCircle`. -/
@[fun_prop]
theorem continuous_dirichletKernel (N : ℕ) : Continuous (dirichletKernel N) := by
  rw [show dirichletKernel N = _ from funext (dirichletKernel_def N)]
  fun_prop

/-- Uniform bound `|D_N(x)| ≤ 2 N + 1` on `UnitAddCircle`. -/
theorem abs_dirichletKernel_le (N : ℕ) (x : UnitAddCircle) :
    |dirichletKernel N x| ≤ 2 * (N : ℝ) + 1 := by
  calc
    |dirichletKernel N x|
        ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, |(AddCircle.fourier k x).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact (Complex.abs_re_le_norm _).trans_eq (by rw [AddCircle.fourier_apply, Circle.norm_coe])
    _ = 2 * (N : ℝ) + 1 := by
      rw [← dirichletKernel_zero_right N]
      simp [dirichletKernel]

private lemma integral_unitAddCircle_eq_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddCircle → E) :
    ∫ x : UnitAddCircle, f x = ∫ x : UnitAddCircle, f x ∂haarAddCircle := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]

/-- Every Dirichlet kernel has unit integral over `UnitAddCircle`. -/
theorem integral_dirichletKernel (N : ℕ) : ∫ x : UnitAddCircle, dirichletKernel N x = 1 := by
  apply Complex.ofReal_injective
  have hint_D : Integrable (dirichletKernel N) :=
    (continuous_dirichletKernel N).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcast : ((∫ x : UnitAddCircle, dirichletKernel N x : ℝ) : ℂ) =
      ∫ x : UnitAddCircle, (dirichletKernel N x : ℂ) :=
    (Complex.ofRealCLM.integral_comp_comm hint_D).symm
  rw [hcast, Complex.ofReal_one]
  simp_rw [ofReal_dirichletKernel]
  rw [integral_finsetSum _ fun k _ ↦
    (AddCircle.fourier k).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)]
  have hterm (k : ℤ) : ∫ x : UnitAddCircle, AddCircle.fourier k x = if k = 0 then 1 else 0 := by
    have hc := congr_fun (AddCircle.fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-k)
    rw [AddCircle.fourierCoeff, ← integral_unitAddCircle_eq_haar] at hc
    simpa [Pi.single_apply, neg_eq_zero] using hc
  simp_rw [hterm]
  simp

private lemma fourier_coe_unitAddCircle_re (k : ℤ) (t : ℝ) :
    (AddCircle.fourier k (t : UnitAddCircle)).re = Real.cos (2 * Real.pi * k * t) := by
  have hexp : (2 * (Real.pi : ℂ) * Complex.I * k * t / ((1 : ℝ) : ℂ)) =
      ((2 * Real.pi * k * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [AddCircle.fourier_coe_apply, hexp, Complex.exp_ofReal_mul_I_re]

private lemma dirichletKernel_succ_coe (N : ℕ) (t : ℝ) :
    dirichletKernel (N + 1) (t : UnitAddCircle) =
      dirichletKernel N (t : UnitAddCircle) + 2 * Real.cos (2 * ((N : ℝ) + 1) * Real.pi * t) := by
  have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) =
      insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hmem₁ : -((N + 1 : ℕ) : ℤ) ∉ insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hmem₂ : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) N := by
    simp only [Finset.mem_Icc]
    omega
  rw [dirichletKernel, hset, Finset.sum_insert hmem₁, Finset.sum_insert hmem₂, ← dirichletKernel,
    fourier_coe_unitAddCircle_re, fourier_coe_unitAddCircle_re]
  have ha₁ : 2 * Real.pi * (((-((N + 1 : ℕ) : ℤ)) : ℤ) : ℝ) * t =
      -(2 * ((N : ℝ) + 1) * Real.pi * t) := by
    push_cast
    ring
  have ha₂ : 2 * Real.pi * (((N + 1 : ℕ) : ℤ) : ℝ) * t =
      2 * ((N : ℝ) + 1) * Real.pi * t := by
    push_cast
    ring
  rw [ha₁, ha₂, Real.cos_neg]
  ring

/-- **Trigonometric telescoping identity** for the Dirichlet kernel on `UnitAddCircle`:
`sin (π t) * dirichletKernel N t = sin ((2 N + 1) π t)` for all `N : ℕ` and `t : ℝ`. -/
theorem sin_pi_mul_dirichletKernel_coe (N : ℕ) (t : ℝ) :
    Real.sin (Real.pi * t) * dirichletKernel N (t : UnitAddCircle) =
      Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [dirichletKernel_succ_coe, mul_add, ih]
    set A : ℝ := Real.pi * t
    set B : ℝ := 2 * ((N : ℝ) + 1) * Real.pi * t
    have hprod : 2 * Real.sin A * Real.cos B = Real.sin (B + A) - Real.sin (B - A) := by
      rw [Real.sin_add, Real.sin_sub]
      ring
    have hBA_add : B + A = (2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.pi * t := by
      simp only [A, B, Nat.cast_add, Nat.cast_one]
      ring
    have hBA_sub : B - A = (2 * (N : ℝ) + 1) * Real.pi * t := by
      simp only [A, B]
      ring
    calc
      Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) + Real.sin A * (2 * Real.cos B)
          = Real.sin (B - A) + (Real.sin (B + A) - Real.sin (B - A)) := by
            rw [← hBA_sub, ← hprod]
            ring
      _ = Real.sin ((2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.pi * t) := by
            rw [← hBA_add]
            ring

/-- **Closed-form trigonometric quotient** for the Dirichlet kernel away from lattice points:
whenever `sin (π t) ≠ 0`, `dirichletKernel N t = sin ((2 N + 1) π t) / sin (π t)`. -/
theorem dirichletKernel_coe_of_sin_ne_zero (N : ℕ) {t : ℝ}
    (ht : Real.sin (Real.pi * t) ≠ 0) :
    dirichletKernel N (t : UnitAddCircle) =
      Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) := by
  apply mul_left_cancel₀ ht
  rw [sin_pi_mul_dirichletKernel_coe, mul_div_cancel₀ _ ht]

/-- Explicit sign-indefiniteness witness: `dirichletKernel 1 (1 / 2) = -1 < 0`. -/
theorem dirichletKernel_one_half :
    dirichletKernel 1 ((1 / 2 : ℝ) : UnitAddCircle) = -1 := by
  have h := dirichletKernel_succ_coe 0 (1 / 2)
  rw [Nat.zero_add, Nat.cast_zero, dirichletKernel_zero_left,
    show 2 * ((0 : ℝ) + 1) * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at h
  linarith

/-! ### 3. Univariate Fejér kernel on `UnitAddCircle` -/

/-- The univariate **Fejér kernel** of order `N` on `UnitAddCircle`, defined as the normalized
squared modulus `N⁻¹ * ‖∑_{m = 0}^{N - 1} e_m(x)‖²` (taking value `0` at `N = 0`). -/
noncomputable def fejerKernel (N : ℕ) (x : UnitAddCircle) : ℝ :=
  (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) x‖ ^ 2

/-- Definitional unfolding of `PaperLib.AddCircle.fejerKernel`. -/
theorem fejerKernel_def (N : ℕ) (x : UnitAddCircle) :
    fejerKernel N x = (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) x‖ ^ 2 := by
  rfl

/-- The order-`0` Fejér kernel vanishes identically on `UnitAddCircle`. -/
@[simp, grind =]
theorem fejerKernel_zero_left (x : UnitAddCircle) : fejerKernel 0 x = 0 := by
  simp [fejerKernel]

/-- The order-`1` Fejér kernel is identically `1` on `UnitAddCircle`. -/
@[simp, grind =]
theorem fejerKernel_one_left (x : UnitAddCircle) : fejerKernel 1 x = 1 := by
  simp [fejerKernel]

/-- At the origin `0 : UnitAddCircle`, `fejerKernel N 0 = N`. -/
@[simp, grind =]
theorem fejerKernel_zero_right (N : ℕ) : fejerKernel N 0 = N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [fejerKernel, AddCircle.fourier_eval_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Complex.norm_natCast]
    field_simp [hN_ne]

/-- The Fejér kernel is an even function on `UnitAddCircle`. -/
@[simp, grind =]
theorem fejerKernel_neg (N : ℕ) (x : UnitAddCircle) :
    fejerKernel N (-x) = fejerKernel N x := by
  have hsum : (∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) (-x)) =
      conj (∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [AddCircle.fourier_apply, smul_neg, AddCircle.fourier_neg']
  rw [fejerKernel, fejerKernel, hsum, Complex.norm_conj]

/-- The Fejér kernel is everywhere nonnegative. -/
theorem fejerKernel_nonneg (N : ℕ) (x : UnitAddCircle) : 0 ≤ fejerKernel N x := by
  rw [fejerKernel_def]
  positivity

/-- Uniform upper bound `fejerKernel N x ≤ N` on `UnitAddCircle`. -/
theorem fejerKernel_le (N : ℕ) (x : UnitAddCircle) : fejerKernel N x ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hnorm : ‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) x‖ ≤ N := by
      calc
        ‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) x‖
            ≤ ∑ m ∈ Finset.range N, ‖AddCircle.fourier (m : ℤ) x‖ := norm_sum_le _ _
        _ = ∑ _m ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [AddCircle.fourier_apply, Circle.norm_coe]
        _ = N := by simp
    have hsq : ‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) x‖ ^ 2 ≤ (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc
      fejerKernel N x ≤ (N : ℝ)⁻¹ * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = N := by field_simp [hN_ne]

/-- The Fejér kernel `fejerKernel N` is continuous on `UnitAddCircle`. -/
@[fun_prop]
theorem continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel N) := by
  rw [show fejerKernel N = _ from funext (fejerKernel_def N)]
  fun_prop

/-- The Fejér kernel `fejerKernel N` is integrable with respect to Haar volume on
`UnitAddCircle`. -/
theorem integrable_fejerKernel (N : ℕ) : Integrable (fejerKernel N) :=
  (continuous_fejerKernel N).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **Bartlett–Fourier expansion** (complex form): the Fejér kernel equals the symmetric Fourier
polynomial weighted by `bartlettWeight N`. -/
theorem ofReal_fejerKernel_eq_sum_bartlettWeight (N : ℕ) (x : UnitAddCircle) :
    (fejerKernel N x : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (bartlettWeight N k : ℂ) * AddCircle.fourier k x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    apply mul_left_cancel₀ hN_ne
    have hlhs : (N : ℂ) * (fejerKernel N x : ℂ) =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, AddCircle.fourier ((p.1 : ℤ) - p.2) x := by
      have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hmul : (N : ℝ) * fejerKernel N x =
          ‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) x‖ ^ 2 := by
        rw [fejerKernel, ← mul_assoc, mul_inv_cancel₀ hN_real, one_mul]
      calc
        (N : ℂ) * (fejerKernel N x : ℂ)
            = ((‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) x‖ ^ 2 : ℝ) : ℂ) := by
              exact_mod_cast hmul
        _ = (∑ m₁ ∈ Finset.range N, AddCircle.fourier (m₁ : ℤ) x) *
              conj (∑ m₂ ∈ Finset.range N, AddCircle.fourier (m₂ : ℤ) x) := by
              rw [Complex.ofReal_pow, ← Complex.mul_conj']
        _ = ∑ p ∈ Finset.range N ×ˢ Finset.range N, AddCircle.fourier ((p.1 : ℤ) - p.2) x := by
              rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← AddCircle.fourier_neg, ← AddCircle.fourier_add, sub_eq_add_neg]
    have hmaps : ∀ p ∈ Finset.range N ×ˢ Finset.range N,
        (p.1 : ℤ) - p.2 ∈ Finset.Icc (-(N : ℤ)) N := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      omega
    rw [hlhs, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcongr : ∑ p ∈ {p ∈ Finset.range N ×ˢ Finset.range N | (p.1 : ℤ) - p.2 = k},
          AddCircle.fourier ((p.1 : ℤ) - p.2) x =
        (#{p ∈ Finset.range N ×ˢ Finset.range N | (p.1 : ℤ) - p.2 = k} : ℂ) *
          AddCircle.fourier k x := by
      trans ∑ _p ∈ {p ∈ Finset.range N ×ˢ Finset.range N | (p.1 : ℤ) - p.2 = k},
          AddCircle.fourier k x
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2]
      · simp
    rw [hcongr, ← mul_assoc]
    congr 1
    exact_mod_cast (mul_bartlettWeight_eq_card_diag N k).symm

/-- **Bartlett–Fourier expansion** (real form): `fejerKernel N x` is the Bartlett-weighted sum of
`(AddCircle.fourier k x).re` over `k ∈ [-N, N]`. -/
theorem fejerKernel_eq_sum_bartlettWeight (N : ℕ) (x : UnitAddCircle) :
    fejerKernel N x =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, bartlettWeight N k * (AddCircle.fourier k x).re := by
  have h := congrArg Complex.re (ofReal_fejerKernel_eq_sum_bartlettWeight N x)
  simpa [Complex.re_sum, Complex.re_ofReal_mul] using h

/-- **Cesàro–Dirichlet representation**: the Fejér kernel of order `N` equals the arithmetic mean
of the first `N` Dirichlet kernels `D_0, …, D_{N - 1}`. -/
theorem fejerKernel_eq_cesaro_dirichletKernel (N : ℕ) (x : UnitAddCircle) :
    fejerKernel N x = (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, dirichletKernel m x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    suffices hsum : ∑ m ∈ Finset.range N, dirichletKernel m x = (N : ℝ) * fejerKernel N x by
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    have hexpand (m : ℕ) (hm : m ∈ Finset.range N) :
        dirichletKernel m x =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            if k.natAbs ≤ m then (AddCircle.fourier k x).re else 0 := by
      rw [Finset.mem_range] at hm
      rw [dirichletKernel, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    calc
      ∑ m ∈ Finset.range N, dirichletKernel m x
          = ∑ m ∈ Finset.range N, ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
              if k.natAbs ≤ m then (AddCircle.fourier k x).re else 0 :=
            Finset.sum_congr rfl hexpand
      _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (#{m ∈ Finset.range N | k.natAbs ≤ m} : ℝ) * (AddCircle.fourier k x).re := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℝ) * fejerKernel N x := by
            rw [fejerKernel_eq_sum_bartlettWeight, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mul_assoc, mul_bartlettWeight_eq_card_diag, card_diag_range_eq]
            have hcard : #{m ∈ Finset.range N | k.natAbs ≤ m} = N - k.natAbs := by
              have hfilt : {m ∈ Finset.range N | k.natAbs ≤ m} = Finset.Ico k.natAbs N := by
                ext m
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
              rw [hfilt, Nat.card_Ico]
            rw [hcard]

/-- **Closed-form trigonometric identity** (cleared-denominator form):
`N * sin(π t)² * fejerKernel N t = sin(N π t)²` for all `N : ℕ` and `t : ℝ`. -/
theorem mul_sin_sq_fejerKernel_coe (N : ℕ) (t : ℝ) :
    (N : ℝ) * Real.sin (Real.pi * t) ^ 2 * fejerKernel N (t : UnitAddCircle) =
      Real.sin ((N : ℝ) * Real.pi * t) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hN_mul : (N : ℝ) * fejerKernel N (t : UnitAddCircle) =
        ∑ m ∈ Finset.range N, dirichletKernel m (t : UnitAddCircle) := by
      rw [fejerKernel_eq_cesaro_dirichletKernel, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
    have hstep (m : ℕ) :
        Real.sin (Real.pi * t) ^ 2 * dirichletKernel m (t : UnitAddCircle) =
          Real.sin (((m + 1 : ℕ) : ℝ) * (Real.pi * t)) ^ 2 -
            Real.sin ((m : ℝ) * (Real.pi * t)) ^ 2 := by
      calc
        Real.sin (Real.pi * t) ^ 2 * dirichletKernel m (t : UnitAddCircle)
            = Real.sin (Real.pi * t) *
                (Real.sin (Real.pi * t) * dirichletKernel m (t : UnitAddCircle)) := by ring
        _ = Real.sin (Real.pi * t) * Real.sin ((2 * (m : ℝ) + 1) * Real.pi * t) := by
              rw [sin_pi_mul_dirichletKernel_coe]
        _ = Real.sin (((m + 1 : ℕ) : ℝ) * (Real.pi * t)) ^ 2 -
              Real.sin ((m : ℝ) * (Real.pi * t)) ^ 2 := by
              set θ : ℝ := Real.pi * t
              have h1 : (2 * (m : ℝ) + 1) * Real.pi * t = 2 * ((m : ℝ) * θ) + θ := by
                simp only [θ]
                ring
              have h2 : ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ := by
                push_cast
                ring
              rw [h1, h2, Real.sin_add, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
              have hpyth := Real.sin_sq_add_cos_sq θ
              linear_combination -Real.sin ((m : ℝ) * θ) ^ 2 * hpyth
    calc
      (N : ℝ) * Real.sin (Real.pi * t) ^ 2 * fejerKernel N (t : UnitAddCircle)
          = Real.sin (Real.pi * t) ^ 2 * ((N : ℝ) * fejerKernel N (t : UnitAddCircle)) := by ring
      _ = ∑ m ∈ Finset.range N,
            Real.sin (Real.pi * t) ^ 2 * dirichletKernel m (t : UnitAddCircle) := by
          rw [hN_mul, Finset.mul_sum]
      _ = ∑ m ∈ Finset.range N,
            (Real.sin (((m + 1 : ℕ) : ℝ) * (Real.pi * t)) ^ 2 -
              Real.sin ((m : ℝ) * (Real.pi * t)) ^ 2) :=
          Finset.sum_congr rfl fun m _ ↦ hstep m
      _ = Real.sin ((N : ℝ) * Real.pi * t) ^ 2 := by
          rw [Finset.sum_range_sub fun m : ℕ ↦ Real.sin ((m : ℝ) * (Real.pi * t)) ^ 2]
          simp [mul_assoc]

/-- **Closed-form trigonometric quotient** of the Fejér kernel away from lattice points: for
`0 < N` and `sin (π t) ≠ 0`, `fejerKernel N t = (sin (N π t) / sin (π t))² / N`. -/
theorem fejerKernel_coe_of_sin_ne_zero {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : Real.sin (Real.pi * t) ≠ 0) :
    fejerKernel N (t : UnitAddCircle) =
      (Real.sin ((N : ℝ) * Real.pi * t) / Real.sin (Real.pi * t)) ^ 2 / N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  apply mul_left_cancel₀ (mul_ne_zero hN_ne (pow_ne_zero 2 ht))
  rw [mul_sin_sq_fejerKernel_coe]
  field_simp [hN_ne, ht]

/-- **Fourier coefficients of the Fejér kernel**: the `k`-th Fourier coefficient of `fejerKernel N`
equals the Bartlett lag weight `bartlettWeight N k`. -/
theorem fourierCoeff_fejerKernel (N : ℕ) (k : ℤ) :
    AddCircle.fourierCoeff (fun x : UnitAddCircle ↦ (fejerKernel N x : ℂ)) k =
      bartlettWeight N k := by
  have hfun : (fun x : UnitAddCircle ↦ (fejerKernel N x : ℂ)) =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N, fun x : UnitAddCircle ↦
        (bartlettWeight N m : ℂ) * AddCircle.fourier m x := by
    ext x
    simp [ofReal_fejerKernel_eq_sum_bartlettWeight]
  rw [hfun]
  have hint : ∀ m ∈ Finset.Icc (-(N : ℤ)) N,
      Integrable (fun x : UnitAddCircle ↦ (bartlettWeight N m : ℂ) * AddCircle.fourier m x)
        haarAddCircle :=
    fun m _ ↦
      (continuous_const.mul (AddCircle.fourier m).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hsum := congr_fun (AddCircle.fourierCoeff_sum (Finset.Icc (-(N : ℤ)) N) _ hint) k
  rw [hsum, Finset.sum_apply]
  simp_rw [AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier, Pi.single_apply]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hmk
      simp [hmk.symm]
    · intro hk'
      exact absurd hk hk'
  · rw [Finset.sum_eq_zero]
    · have hle : N ≤ k.natAbs := by
        rw [Finset.mem_Icc] at hk
        omega
      simp [bartlettWeight_of_le hle]
    · intro m hm
      have hmk : k ≠ m := fun h ↦ hk (h ▸ hm)
      simp [hmk]

/-- For `0 < N`, the Fejér kernel integrates to `1` over `UnitAddCircle`. -/
theorem integral_fejerKernel {N : ℕ} (hN : 0 < N) :
    ∫ x : UnitAddCircle, fejerKernel N x = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [fejerKernel_eq_cesaro_dirichletKernel]
  rw [integral_const_mul, integral_finsetSum _ fun m _ ↦
    (continuous_dirichletKernel m).integrable_of_hasCompactSupport (.of_compactSpace _)]
  simp [integral_dirichletKernel, inv_mul_cancel₀ hN_ne]

/-- At `N = 0`, `fejerKernel 0` integrates to `0`, showing that `0 < N` in `integral_fejerKernel`
is sharp. -/
theorem integral_fejerKernel_zero : ∫ x : UnitAddCircle, fejerKernel 0 x = 0 := by
  simp

/-- **Jordan off-origin bound** on `UnitAddCircle`: for every `x ≠ 0` and every `N : ℕ`,
`fejerKernel N x ≤ (4 * N * ‖x‖²)⁻¹`, where `‖x‖` is the quotient distance to `0` on `ℝ / ℤ`. -/
theorem fejerKernel_le_inv_four_mul_norm_sq (N : ℕ) {x : UnitAddCircle} (hx : x ≠ 0) :
    fejerKernel N x ≤ (4 * (N : ℝ) * ‖x‖ ^ 2)⁻¹ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · set y := equivIoc (1 : ℝ) (-1 / 2) x
    set t : ℝ := y.val
    have ht_coe : (t : UnitAddCircle) = x := coe_equivIoc (p := (1 : ℝ)) (a := -1 / 2) (y := x)
    have ht_mem : t ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := y.property
    have ht_abs : |t| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_le]
      exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    have hnorm : ‖x‖ = |t| := by
      rw [← ht_coe, (norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr ht_abs]
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hjordan : 2 * ‖x‖ ≤ Real.sin (Real.pi * |t|) := by
      have harg₀ : 0 ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le (abs_nonneg t)
      have harg₁ : Real.pi * |t| ≤ Real.pi / 2 := by
        have hle : |t| ≤ 1 / 2 := by simpa using ht_abs
        linarith [mul_le_mul_of_nonneg_left hle Real.pi_pos.le]
      have hm := Real.mul_le_sin harg₀ harg₁
      have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * ‖x‖ := by
        rw [hnorm]
        field_simp [Real.pi_ne_zero]
      rwa [hsimp] at hm
    have hsin_sq : 4 * ‖x‖ ^ 2 ≤ Real.sin (Real.pi * t) ^ 2 := by
      have hsq_abs : Real.sin (Real.pi * |t|) ^ 2 = Real.sin (Real.pi * t) ^ 2 := by
        rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]
        · rw [h, mul_neg, Real.sin_neg, neg_sq]
      rw [← hsq_abs]
      calc
        4 * ‖x‖ ^ 2 = (2 * ‖x‖) ^ 2 := by ring
        _ ≤ Real.sin (Real.pi * |t|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hjordan 2
    have hden_pos : 0 < 4 * (N : ℝ) * ‖x‖ ^ 2 := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      positivity
    rw [← one_div, le_div_iff₀' hden_pos]
    calc
      4 * (N : ℝ) * ‖x‖ ^ 2 * fejerKernel N x
          = (N : ℝ) * (4 * ‖x‖ ^ 2) * fejerKernel N (t : UnitAddCircle) := by
            rw [ht_coe]
            ring
      _ ≤ (N : ℝ) * Real.sin (Real.pi * t) ^ 2 * fejerKernel N (t : UnitAddCircle) := by
            gcongr
            exact fejerKernel_nonneg N _
      _ = Real.sin ((N : ℝ) * Real.pi * t) ^ 2 := mul_sin_sq_fejerKernel_coe N t
      _ ≤ 1 := Real.sin_sq_le_one _

/-- **Approximate-identity tail concentration**: for every neighborhood `U ∈ nhds 0` in
`UnitAddCircle`, `∫ x in Uᶜ, fejerKernel N x → 0` as `N → ∞`. -/
theorem tendsto_setIntegral_compl_fejerKernel {U : Set UnitAddCircle} (hU : U ∈ nhds 0) :
    Tendsto (fun N : ℕ ↦ ∫ x in Uᶜ, fejerKernel N x) atTop (nhds 0) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsub : Uᶜ ⊆ (Metric.ball (0 : UnitAddCircle) δ)ᶜ := Set.compl_subset_compl.mpr hball
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun N : ℕ ↦ (4 * (N : ℝ) * δ ^ 2)⁻¹) ?_
    (Eventually.of_forall fun N ↦ setIntegral_nonneg_of_ae_restrict
      (Eventually.of_forall fun x ↦ fejerKernel_nonneg N x)) ?_
  · have hmul : Tendsto (fun N : ℕ ↦ (4 * δ ^ 2) * (N : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun N : ℕ ↦ ((4 * δ ^ 2) * (N : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hmul
    refine hinv.congr fun N ↦ ?_
    ring
  · filter_upwards [eventually_gt_atTop 0] with N hN
    calc
      ∫ x in Uᶜ, fejerKernel N x
          ≤ ∫ x in (Metric.ball (0 : UnitAddCircle) δ)ᶜ, fejerKernel N x :=
        setIntegral_mono_set (integrable_fejerKernel N).integrableOn
          (Eventually.of_forall fun x ↦ fejerKernel_nonneg N x)
          (Eventually.of_forall hsub)
      _ ≤ ∫ _x in (Metric.ball (0 : UnitAddCircle) δ)ᶜ, (4 * (N : ℝ) * δ ^ 2)⁻¹ := by
        refine setIntegral_mono_on (integrable_fejerKernel N).integrableOn
          (integrableOn_const (by finiteness)) Metric.isOpen_ball.measurableSet.compl fun x hx ↦ ?_
        have hx_norm : δ ≤ ‖x‖ := by
          simpa [Metric.mem_ball, dist_zero_right] using hx
        have hx_ne : x ≠ 0 := norm_pos_iff.mp (hδ.trans_le hx_norm)
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        exact (fejerKernel_le_inv_four_mul_norm_sq N hx_ne).trans
          (inv_anti₀ (by positivity) (by gcongr))
      _ ≤ (4 * (N : ℝ) * δ ^ 2)⁻¹ := by
        rw [setIntegral_const, smul_eq_mul]
        have hm : volume.real (Metric.ball (0 : UnitAddCircle) δ)ᶜ ≤ 1 := by
          calc
            volume.real (Metric.ball (0 : UnitAddCircle) δ)ᶜ
                ≤ volume.real (Set.univ : Set UnitAddCircle) :=
              measureReal_mono (Set.subset_univ _)
            _ = 1 := by simp [Measure.real, AddCircle.measure_univ]
        exact mul_le_of_le_one_left (by positivity) hm

/-- **Fractional-moment bound** for Hölder bias: for every `0 < N` and `0 < α < 1`,
`∫ x : UnitAddCircle, fejerKernel N x * ‖x‖ ^ α ≤ (3 - 2 * α) / (2 * (1 - α)) * N ^ (-α)`. -/
theorem integral_fejerKernel_mul_norm_rpow_le {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∫ x : UnitAddCircle, fejerKernel N x * ‖x‖ ^ α ≤
      (3 - 2 * α) / (2 * (1 - α)) * (N : ℝ) ^ (-α) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcont_rpow : Continuous fun x : UnitAddCircle ↦ ‖x‖ ^ α :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hα₀.le
  have hint_prod : Integrable fun x : UnitAddCircle ↦ fejerKernel N x * ‖x‖ ^ α :=
    ((continuous_fejerKernel N).mul hcont_rpow).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  set B : Set UnitAddCircle := Metric.closedBall 0 (N : ℝ)⁻¹
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  rw [← integral_add_compl hB_meas hint_prod]
  have hinner : ∫ x in B, fejerKernel N x * ‖x‖ ^ α ≤ (N : ℝ) ^ (-α) := by
    calc
      ∫ x in B, fejerKernel N x * ‖x‖ ^ α
          ≤ ∫ x in B, fejerKernel N x * (N : ℝ) ^ (-α) := by
            refine setIntegral_mono_on hint_prod.integrableOn
              ((integrable_fejerKernel N).mul_const _).integrableOn hB_meas fun x hx ↦ ?_
            have hx_le : ‖x‖ ≤ (N : ℝ)⁻¹ := by
              simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
            have hrpow : ‖x‖ ^ α ≤ (N : ℝ) ^ (-α) := by
              calc
                ‖x‖ ^ α ≤ ((N : ℝ)⁻¹) ^ α := Real.rpow_le_rpow (norm_nonneg x) hx_le hα₀.le
                _ = (N : ℝ) ^ (-α) := by rw [Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]
            exact mul_le_mul_of_nonneg_left hrpow (fejerKernel_nonneg N x)
      _ ≤ ∫ x : UnitAddCircle, fejerKernel N x * (N : ℝ) ^ (-α) :=
            setIntegral_le_integral ((integrable_fejerKernel N).mul_const _)
              (Eventually.of_forall fun x ↦ mul_nonneg (fejerKernel_nonneg N x)
                (Real.rpow_nonneg hN_pos.le _))
      _ = (N : ℝ) ^ (-α) := by
            rw [integral_mul_const, integral_fejerKernel hN, one_mul]
  have houter : ∫ x in Bᶜ, fejerKernel N x * ‖x‖ ^ α ≤
      1 / (2 * (1 - α)) * (N : ℝ) ^ (-α) := by
    set g : ℝ → ℝ := (Set.Ioi (N : ℝ)⁻¹).indicator fun t ↦ (4 * (N : ℝ))⁻¹ * t ^ (α - 2)
    have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by
      by_cases ht : t ∈ Set.Ioi (N : ℝ)⁻¹
      · simp only [g, Set.indicator_of_mem ht]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_trans (by positivity) ht.le) _)
      · simp [g, ht]
    have hg_meas : Measurable g :=
      ((measurable_const.mul (measurable_id.pow_const (α - 2))).indicator measurableSet_Ioi)
    have hp_lt : α - 2 < -1 := by linarith
    have hint_ray : IntegrableOn (fun t : ℝ ↦ t ^ (α - 2)) (Set.Ioi (N : ℝ)⁻¹) :=
      integrableOn_Ioi_rpow_of_lt hp_lt (inv_pos.mpr hN_pos)
    have hint_g_pos : IntegrableOn g (Set.Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr
        (hint_ray.const_mul (4 * (N : ℝ))⁻¹)).integrableOn
    have hpt (x : UnitAddCircle) :
        Bᶜ.indicator (fun x ↦ fejerKernel N x * ‖x‖ ^ α) x ≤ g ‖x‖ := by
      by_cases hx : x ∈ Bᶜ
      · have hx_gt : (N : ℝ)⁻¹ < ‖x‖ := by
          simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
        have hx_pos : 0 < ‖x‖ := lt_trans (inv_pos.mpr hN_pos) hx_gt
        have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
        simp only [g, Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_Ioi.mpr hx_gt)]
        calc
          fejerKernel N x * ‖x‖ ^ α
              ≤ (4 * (N : ℝ) * ‖x‖ ^ 2)⁻¹ * ‖x‖ ^ α :=
                mul_le_mul_of_nonneg_right (fejerKernel_le_inv_four_mul_norm_sq N hx_ne)
                  (Real.rpow_nonneg hx_pos.le α)
          _ = (4 * (N : ℝ))⁻¹ * (‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ α) := by
                rw [mul_inv, mul_assoc, Real.rpow_neg hx_pos.le, Real.rpow_two]
          _ = (4 * (N : ℝ))⁻¹ * ‖x‖ ^ (α - 2) := by
                rw [← Real.rpow_add hx_pos, show (-2 : ℝ) + α = α - 2 by ring]
      · rw [Set.indicator_of_notMem hx]
        exact hg_nonneg ‖x‖
    have hlint : ∫⁻ x : UnitAddCircle,
          ENNReal.ofReal (Bᶜ.indicator (fun x ↦ fejerKernel N x * ‖x‖ ^ α) x) ≤
        2 * ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t) := by
      calc
        ∫⁻ x : UnitAddCircle,
            ENNReal.ofReal (Bᶜ.indicator (fun x ↦ fejerKernel N x * ‖x‖ ^ α) x)
            ≤ ∫⁻ x : UnitAddCircle, ENNReal.ofReal (g ‖x‖) :=
              lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpt x)
        _ ≤ 2 * ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t) :=
              lintegral_comp_norm_le hg_meas.ennreal_ofReal
    have hlhs_eq : ∫ x in Bᶜ, fejerKernel N x * ‖x‖ ^ α =
        (∫⁻ x : UnitAddCircle,
          ENNReal.ofReal (Bᶜ.indicator (fun x ↦ fejerKernel N x * ‖x‖ ^ α) x)).toReal := by
      rw [← integral_indicator hB_meas.compl,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun y _ ↦
            mul_nonneg (fejerKernel_nonneg N y) (Real.rpow_nonneg (norm_nonneg y) α)) x)
          (hint_prod.indicator hB_meas.compl).aestronglyMeasurable]
    have hrhs_fin : ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t) ≠ ⊤ := by
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hg_nonneg _)] using
        hint_g_pos.hasFiniteIntegral.ne
    have hrhs_eq : (2 * ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t)).toReal =
        2 * ∫ t in Set.Ioi (N : ℝ)⁻¹, (4 * (N : ℝ))⁻¹ * t ^ (α - 2) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t ↦ hg_nonneg t)
          hint_g_pos.aestronglyMeasurable]
      congr 1
      have hsub_ray : Set.Ioi (N : ℝ)⁻¹ ⊆ Set.Ioi 0 :=
        Set.Ioi_subset_Ioi (inv_nonneg.mpr hN_pos.le)
      have hind_eq : (Set.Ioi (0 : ℝ)).indicator g = g := by
        funext t
        by_cases ht : t ∈ Set.Ioi (N : ℝ)⁻¹
        · exact Set.indicator_of_mem (hsub_ray ht) g
        · have hg0 : g t = 0 := Set.indicator_of_notMem ht _
          simp [hg0]
      rw [← integral_indicator measurableSet_Ioi, hind_eq, integral_indicator measurableSet_Ioi]
    calc
      ∫ x in Bᶜ, fejerKernel N x * ‖x‖ ^ α
          ≤ (2 * ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t)).toReal := by
            rw [hlhs_eq]
            exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hrhs_fin) hlint
      _ = 2 * ((4 * (N : ℝ))⁻¹ * ∫ t in Set.Ioi (N : ℝ)⁻¹, t ^ (α - 2)) := by
            rw [hrhs_eq, integral_const_mul]
      _ = 2 * ((4 * (N : ℝ))⁻¹ * (-((N : ℝ)⁻¹) ^ (α - 2 + 1) / (α - 2 + 1))) := by
            rw [integral_Ioi_rpow_of_lt hp_lt (inv_pos.mpr hN_pos)]
      _ = 1 / (2 * (1 - α)) * (N : ℝ) ^ (-α) := by
            have h1α : 1 - α ≠ 0 := by linarith
            have hα2 : α - 2 + 1 = -(1 - α) := by ring
            have hinv_pow : ((N : ℝ)⁻¹) ^ (-(1 - α)) = (N : ℝ) ^ (1 - α) := by
              rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_mul hN_pos.le]
              congr 1
              ring
            rw [hα2, hinv_pow]
            have hpow : (N : ℝ)⁻¹ * (N : ℝ) ^ (1 - α) = (N : ℝ) ^ (-α) := by
              rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]
              congr 1
              ring
            calc
              2 * ((4 * (N : ℝ))⁻¹ * (-(N : ℝ) ^ (1 - α) / -(1 - α)))
                  = 1 / (2 * (1 - α)) * ((N : ℝ)⁻¹ * (N : ℝ) ^ (1 - α)) := by
                    field_simp [hN_pos.ne', h1α]
                    ring
              _ = 1 / (2 * (1 - α)) * (N : ℝ) ^ (-α) := by rw [hpow]
  have h1α : 1 - α ≠ 0 := by linarith
  calc
    (∫ x in B, fejerKernel N x * ‖x‖ ^ α) + ∫ x in Bᶜ, fejerKernel N x * ‖x‖ ^ α
        ≤ (N : ℝ) ^ (-α) + 1 / (2 * (1 - α)) * (N : ℝ) ^ (-α) := add_le_add hinner houter
    _ = (3 - 2 * α) / (2 * (1 - α)) * (N : ℝ) ^ (-α) := by
          field_simp [h1α]
          ring

end PaperLib.AddCircle
