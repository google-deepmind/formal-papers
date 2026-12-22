module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GammaPairBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Regularized Wilson Integral, Analytic Continuation, and Shift Step

This module develops the analytic and shift-reduction machinery for the complex
de Branges--Wilson integral using the regularized complex gamma pair
`Complex.complexPairGammaPos`, under standard Lean axioms.

## Main Declarations

* `Complex.deBrangesWilsonIntegrandPos`, `Complex.deBrangesWilsonRHSPos`,
  `Complex.integral_deBrangesWilsonIntegrand_eq_pos`, `Complex.deBrangesWilsonRHS_eq_pos`:
  regularized integrand and right-hand side and their agreement with the `complexPairGamma` forms.
* `Complex.integrable_deBrangesWilsonIntegrandPos`,
  `Complex.summable_norm_integral_deBrangesWilsonIntegrandPos`,
  `Complex.deBrangesWilson_eq_of_eq_on_ball`:
  integrability, absolute summability, and one-dimensional analytic continuation on the balanced
  domain `Ω = {a | (∀ i, (a i).im < 0) ∧ -2 < ∑ i, (a i).im}`.
* `Complex.deBrangesWilson_neg_u`, `Complex.deBrangesWilson_shift_step`:
  index-negation symmetry `u ↦ -u` and the discrete parameter shift reduction.

## References

* Erdal Catak, Mustafa Mullahasanoglu, *More solutions to the decoration transformation*,
  arXiv:2509.11842 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Topology Set MeasureTheory
open scoped Real

/-! ### Section 1: Regularized Integrand and Right-Hand Side -/

/-- The regularized de Branges--Wilson integrand constructed with `complexPairGammaPos`. -/
noncomputable def deBrangesWilsonIntegrandPos (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ)
    (z : ℂ) : ℂ :=
  ((z ^ 2 + (y : ℂ) ^ 2) *
    ∏ i : Fin 4,
      complexPairGammaPos (a i + z) (u i + y) * complexPairGammaPos (a i - z) (u i - y)) /
    (8 * Real.pi)

/-- Unapplied definitional equation for `deBrangesWilsonIntegrandPos`. -/
theorem deBrangesWilsonIntegrandPos_def :
    deBrangesWilsonIntegrandPos = fun (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) (z : ℂ) ↦
      ((z ^ 2 + (y : ℂ) ^ 2) *
        ∏ i : Fin 4,
          complexPairGammaPos (a i + z) (u i + y) * complexPairGammaPos (a i - z) (u i - y)) /
        (8 * Real.pi) := by
  rfl

/-- Pointwise evaluation of `deBrangesWilsonIntegrandPos`. -/
@[simp, grind =]
theorem deBrangesWilsonIntegrandPos_apply (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) (z : ℂ) :
    deBrangesWilsonIntegrandPos a u y z =
      ((z ^ 2 + (y : ℂ) ^ 2) *
        ∏ i : Fin 4,
          complexPairGammaPos (a i + z) (u i + y) * complexPairGammaPos (a i - z) (u i - y)) /
        (8 * Real.pi) := by
  rfl

/-- The regularized de Branges--Wilson right-hand side constructed with `complexPairGammaPos`. -/
noncomputable def deBrangesWilsonRHSPos (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) : ℂ :=
  (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, complexPairGammaPos (a i + a j) (u i + u j)) /
    complexPairGammaPos (∑ i : Fin 4, a i) (∑ i : Fin 4, u i)

/-- Unapplied definitional equation for `deBrangesWilsonRHSPos`. -/
theorem deBrangesWilsonRHSPos_def :
    deBrangesWilsonRHSPos = fun (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) ↦
      (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, complexPairGammaPos (a i + a j) (u i + u j)) /
        complexPairGammaPos (∑ i : Fin 4, a i) (∑ i : Fin 4, u i) := by
  rfl

/-- Pointwise evaluation of `deBrangesWilsonRHSPos`. -/
@[simp, grind =]
theorem deBrangesWilsonRHSPos_apply (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) :
    deBrangesWilsonRHSPos a u =
      (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, complexPairGammaPos (a i + a j) (u i + u j)) /
        complexPairGammaPos (∑ i : Fin 4, a i) (∑ i : Fin 4, u i) := by
  rfl

private lemma deBrangesWilsonRHSPos_eq_six_prod (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) :
    deBrangesWilsonRHSPos a u =
      (complexPairGammaPos (a 0 + a 1) (u 0 + u 1) *
        complexPairGammaPos (a 0 + a 2) (u 0 + u 2) *
        complexPairGammaPos (a 0 + a 3) (u 0 + u 3) *
        complexPairGammaPos (a 1 + a 2) (u 1 + u 2) *
        complexPairGammaPos (a 1 + a 3) (u 1 + u 3) *
        complexPairGammaPos (a 2 + a 3) (u 2 + u 3)) /
      complexPairGammaPos (a 0 + a 1 + a 2 + a 3) (u 0 + u 1 + u 2 + u 3) := by
  have hIoi0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have hIoi2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have hIoi3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [deBrangesWilsonRHSPos_apply, Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
    hIoi0, hIoi1, hIoi2, hIoi3]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.prod_singleton, Finset.prod_empty, mul_one]
  congr 1; ring

/-- The unregularized and regularized de Branges--Wilson integrands have identical Lebesgue
integrals over `ℝ`, because they agree outside a finite set of real points. -/
theorem integral_deBrangesWilsonIntegrand_eq_pos (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) :
    ∫ z : ℝ,
        (((z : ℂ) ^ 2 + (y : ℂ) ^ 2) *
          ∏ i : Fin 4,
            complexPairGamma (a i + (z : ℂ)) (u i + y) *
              complexPairGamma (a i - (z : ℂ)) (u i - y)) /
          (8 * Real.pi) =
      ∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ) := by
  let S : Set ℝ :=
    ↑(Finset.univ.image (fun i : Fin 4 ↦ -(a i).re) ∪
      Finset.univ.image (fun i : Fin 4 ↦ (a i).re))
  have hS : Sᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]
    exact (Finset.finite_toSet _).measure_zero volume
  refine integral_congr_ae ?_
  filter_upwards [hS] with z hz
  simp only [deBrangesWilsonIntegrandPos_apply]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hre1 : (a i + (z : ℂ)).re ≠ 0 := fun h0 ↦ hz <| by
    simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range]
    exact Or.inl ⟨i, by simp only [add_re, ofReal_re] at h0; linarith⟩
  have hre2 : (a i - (z : ℂ)).re ≠ 0 := fun h0 ↦ hz <| by
    simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range]
    exact Or.inr ⟨i, by simp only [sub_re, ofReal_re] at h0; linarith⟩
  rw [complexPairGammaPos_eq_complexPairGamma_of_re_ne_zero hre1,
    complexPairGammaPos_eq_complexPairGamma_of_re_ne_zero hre2]

/-- On the lower half-plane `∀ i, (a i).im < 0`, the unregularized right-hand side agrees with
`deBrangesWilsonRHSPos a u` whenever all denominator gamma factors are nonzero. -/
theorem deBrangesWilsonRHS_eq_pos {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (ha : ∀ i : Fin 4, (a i).im < 0)
    (hden_pair : ∀ i j : Fin 4, i < j →
      Gamma (1 + (((u i + u j : ℤ) : ℂ) - I * (a i + a j)) / 2) ≠ 0)
    (hden_sum₂ :
      Gamma (1 + (((∑ i : Fin 4, u i : ℤ) : ℂ) - I * (∑ i : Fin 4, a i)) / 2) ≠ 0) :
    (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, complexPairGamma (a i + a j) (u i + u j)) /
        complexPairGamma (∑ i : Fin 4, a i) (∑ i : Fin 4, u i) =
      deBrangesWilsonRHSPos a u := by
  rw [deBrangesWilsonRHSPos_apply]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have him : (a i + a j).im < 0 := by simp only [add_im]; linarith [ha i, ha j]
    exact (complexPairGammaPos_eq_complexPairGamma_of_im_neg him (hden_pair i j hij)).symm
  · have hsum_im : (∑ i : Fin 4, a i).im < 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_neg (fun i _ ↦ ha i) Finset.univ_nonempty
    exact (complexPairGammaPos_eq_complexPairGamma_of_im_neg hsum_im hden_sum₂).symm

/-! ### Section 2: Uniform 2D Bounds, Integrability, Summability, and Analytic Continuation -/

private lemma integrable_one_add_abs_rpow {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun z : ℝ ↦ (1 + |z|) ^ (-1 - δ)) := by
  have hcont : Continuous (fun z : ℝ ↦ (1 + |z|) ^ (-1 - δ)) :=
    (continuous_const.add continuous_abs).rpow_const fun z ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + |z|).ne'
  have hIoi1 : IntegrableOn (fun z : ℝ ↦ (1 + |z|) ^ (-1 - δ)) (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -1 - δ) (c := 1) (by linarith) one_pos).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : (0 : ℝ) < z := lt_trans one_pos hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hz0]
    exact Real.rpow_le_rpow_of_nonpos hz0 (by linarith) (by linarith)
  have hIoc : IntegrableOn (fun z : ℝ ↦ (1 + |z|) ^ (-1 - δ)) (Ioc (0 : ℝ) 1) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun z : ℝ ↦ (1 + |z|) ^ (-1 - δ)) (Ioi (0 : ℝ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
    exact hIoc.union hIoi1
  have hIic : IntegrableOn (fun z : ℝ ↦ (1 + |z|) ^ (-1 - δ)) (Iic (0 : ℝ)) := by
    have hIio : IntegrableOn (fun z : ℝ ↦ (1 + |z|) ^ (-1 - δ)) (Iio (0 : ℝ)) := by
      simpa [abs_neg] using hIoi.comp_neg
    simpa [Iio_union_right] using
      hIio.union (integrableOn_singleton (x := (0 : ℝ)) (by simp) (by simp))
  simpa [Iic_union_Ioi, integrableOn_univ] using hIic.union hIoi

private lemma summable_one_add_abs_int_rpow {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun y : ℤ ↦ (1 + |(y : ℝ)|) ^ (-1 - δ)) := by
  have hnat : Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-1 - δ)) := by
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 + δ))⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith))
    refine hshift.congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℝ) 1,
      show (-1 - δ : ℝ) = -(1 + δ) by ring, Real.rpow_neg (by positivity)]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)],
    hnat.congr fun n ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]⟩

private lemma exists_norm_deBrangesWilsonIntegrandPos_uniform (u : Fin 4 → ℤ)
    (R : ℝ) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) (_hε1 : ε < 1) (δ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : Fin 4 → ℂ,
      (∀ i : Fin 4, |(a i).re| ≤ R) →
      (∀ i : Fin 4, -2 + ε ≤ (a i).im ∧ (a i).im ≤ -ε) →
      -2 + δ ≤ ∑ i : Fin 4, (a i).im →
      ∀ (y : ℤ) (z : ℝ),
        ‖deBrangesWilsonIntegrandPos a u y (z : ℂ)‖ ≤
          M * (1 + |(y : ℝ)| + |z|) ^ (-2 - 2 * δ) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_complexPairGammaPos_2d_le R hR ε hε
  set U : ℝ := ∑ i : Fin 4, |(u i : ℝ)|
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hU_ge : ∀ i : Fin 4, |(u i : ℝ)| ≤ U := fun i ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j : ℝ)) (Finset.mem_univ i)
  set K : ℝ := C * (1 + U)
  have hK_pos : 0 < K := mul_pos hC (by positivity)
  refine ⟨K ^ 8 / (8 * Real.pi), by positivity, ?_⟩
  intro a hre him hbal y z
  have hbase_ge1 : 1 ≤ 1 + |(y : ℝ)| + |z| := by linarith [abs_nonneg (y : ℝ), abs_nonneg z]
  have hbase_pos : 0 < 1 + |(y : ℝ)| + |z| := by linarith
  have hfactor : ∀ (i : Fin 4) (s : ℤ) (w : ℝ),
      |s| ≤ |(u i : ℤ)| + |y| → |y| ≤ |s| + |(u i : ℤ)| → |w| = |z| →
      ‖complexPairGammaPos (a i + (w : ℂ)) s‖ ≤
        K * (1 + |(y : ℝ)| + |z|) ^ (-1 - (a i).im) := by
    intro i s w hs_hi hs_lo hw
    have h1 := hbd (a i) (hre i) (him i).1 (him i).2 s w
    have hs_hiR : |(s : ℝ)| ≤ U + |(y : ℝ)| := by
      have h' : |(s : ℝ)| ≤ |(u i : ℝ)| + |(y : ℝ)| := by exact_mod_cast hs_hi
      linarith [hU_ge i]
    have hs_loR : |(y : ℝ)| ≤ |(s : ℝ)| + U := by
      have h' : |(y : ℝ)| ≤ |(s : ℝ)| + |(u i : ℝ)| := by exact_mod_cast hs_lo
      linarith [hU_ge i]
    have hpos_s : 0 < 1 + |(s : ℝ)| + |w| := by positivity
    have hup : 1 + |(s : ℝ)| + |w| ≤ (1 + U) * (1 + |(y : ℝ)| + |z|) := by
      rw [hw]; nlinarith [abs_nonneg (y : ℝ), abs_nonneg z]
    have hlo : (1 + U)⁻¹ * (1 + |(y : ℝ)| + |z|) ≤ 1 + |(s : ℝ)| + |w| := by
      rw [hw, inv_mul_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg (s : ℝ), abs_nonneg z]
    set α : ℝ := -1 - (a i).im
    have hα_lo : -1 ≤ α := by linarith [(him i).2]
    have hα_hi : α ≤ 1 := by linarith [(him i).1]
    have hrpow : (1 + |(s : ℝ)| + |w|) ^ α ≤ (1 + U) * (1 + |(y : ℝ)| + |z|) ^ α := by
      by_cases hα : 0 ≤ α
      · calc (1 + |(s : ℝ)| + |w|) ^ α
            ≤ ((1 + U) * (1 + |(y : ℝ)| + |z|)) ^ α := Real.rpow_le_rpow hpos_s.le hup hα
          _ = (1 + U) ^ α * (1 + |(y : ℝ)| + |z|) ^ α :=
              Real.mul_rpow (by positivity) hbase_pos.le
          _ ≤ (1 + U) ^ (1 : ℝ) * (1 + |(y : ℝ)| + |z|) ^ α :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by linarith) hα_hi) (by positivity)
          _ = (1 + U) * (1 + |(y : ℝ)| + |z|) ^ α := by rw [Real.rpow_one]
      · push Not at hα
        calc (1 + |(s : ℝ)| + |w|) ^ α
            ≤ ((1 + U)⁻¹ * (1 + |(y : ℝ)| + |z|)) ^ α :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlo hα.le
          _ = (1 + U)⁻¹ ^ α * (1 + |(y : ℝ)| + |z|) ^ α :=
              Real.mul_rpow (by positivity) hbase_pos.le
          _ = (1 + U) ^ (-α) * (1 + |(y : ℝ)| + |z|) ^ α := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
          _ ≤ (1 + U) ^ (1 : ℝ) * (1 + |(y : ℝ)| + |z|) ^ α :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
          _ = (1 + U) * (1 + |(y : ℝ)| + |z|) ^ α := by rw [Real.rpow_one]
    calc ‖complexPairGammaPos (a i + (w : ℂ)) s‖
        ≤ C * (1 + |(s : ℝ)| + |w|) ^ α := h1
      _ ≤ C * ((1 + U) * (1 + |(y : ℝ)| + |z|) ^ α) := by gcongr
      _ = K * (1 + |(y : ℝ)| + |z|) ^ (-1 - (a i).im) := by simp only [K, α]; ring
  have hpair : ∀ i : Fin 4,
      ‖complexPairGammaPos (a i + (z : ℂ)) (u i + y) *
          complexPairGammaPos (a i - (z : ℂ)) (u i - y)‖ ≤
        K ^ 2 * (1 + |(y : ℝ)| + |z|) ^ (-2 - 2 * (a i).im) := by
    intro i
    rw [norm_mul]
    have h1 := hfactor i (u i + y) z (abs_add_le _ _)
      (by have h := abs_sub (u i + y) (u i); rwa [add_sub_cancel_left] at h) rfl
    have h2_eq : a i - (z : ℂ) = a i + ((-z : ℝ) : ℂ) := by push_cast; ring
    have h2 := hfactor i (u i - y) (-z) (abs_sub _ _)
      (by have h := abs_sub (u i) (u i - y); rw [sub_sub_cancel] at h; linarith) (abs_neg z)
    rw [← h2_eq] at h2
    calc ‖complexPairGammaPos (a i + (z : ℂ)) (u i + y)‖ *
          ‖complexPairGammaPos (a i - (z : ℂ)) (u i - y)‖
        ≤ (K * (1 + |(y : ℝ)| + |z|) ^ (-1 - (a i).im)) *
            (K * (1 + |(y : ℝ)| + |z|) ^ (-1 - (a i).im)) := by gcongr
      _ = K ^ 2 * ((1 + |(y : ℝ)| + |z|) ^ (-1 - (a i).im) *
            (1 + |(y : ℝ)| + |z|) ^ (-1 - (a i).im)) := by ring
      _ = K ^ 2 * (1 + |(y : ℝ)| + |z|) ^ (-2 - 2 * (a i).im) := by
          rw [← Real.rpow_add hbase_pos]; congr 2; ring
  have hprod :
      ‖∏ i : Fin 4,
          complexPairGammaPos (a i + (z : ℂ)) (u i + y) *
            complexPairGammaPos (a i - (z : ℂ)) (u i - y)‖ ≤
        K ^ 8 * (1 + |(y : ℝ)| + |z|) ^ (-8 - 2 * ∑ i : Fin 4, (a i).im) := by
    rw [norm_prod]
    calc ∏ i : Fin 4,
            ‖complexPairGammaPos (a i + (z : ℂ)) (u i + y) *
              complexPairGammaPos (a i - (z : ℂ)) (u i - y)‖
        ≤ ∏ i : Fin 4, (K ^ 2 * (1 + |(y : ℝ)| + |z|) ^ (-2 - 2 * (a i).im)) := by
          gcongr with i _; exact hpair i
      _ = (∏ _i : Fin 4, K ^ 2) *
            ∏ i : Fin 4, (1 + |(y : ℝ)| + |z|) ^ (-2 - 2 * (a i).im) := Finset.prod_mul_distrib
      _ = K ^ 8 * (1 + |(y : ℝ)| + |z|) ^ (∑ i : Fin 4, (-2 - 2 * (a i).im)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
            ← Real.rpow_sum_of_pos hbase_pos]
      _ = K ^ 8 * (1 + |(y : ℝ)| + |z|) ^ (-8 - 2 * ∑ i : Fin 4, (a i).im) := by
          congr 2; simp [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hpoly : ‖(z : ℂ) ^ 2 + (y : ℂ) ^ 2‖ ≤ (1 + |(y : ℝ)| + |z|) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    calc ‖(z : ℂ) ^ 2 + (y : ℂ) ^ 2‖
        ≤ ‖(z : ℂ) ^ 2‖ + ‖(y : ℂ) ^ 2‖ := norm_add_le _ _
      _ = |z| ^ 2 + |(y : ℝ)| ^ 2 := by
          simp only [norm_pow, norm_real, norm_intCast, Real.norm_eq_abs]
      _ ≤ (1 + |(y : ℝ)| + |z|) ^ 2 := by nlinarith [abs_nonneg (y : ℝ), abs_nonneg z]
  have hden : ‖(8 : ℂ) * Real.pi‖ = 8 * Real.pi := by
    rw [norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [deBrangesWilsonIntegrandPos_apply, norm_div, norm_mul, hden]
  calc ‖(z : ℂ) ^ 2 + (y : ℂ) ^ 2‖ *
        ‖∏ i : Fin 4,
            complexPairGammaPos (a i + (z : ℂ)) (u i + y) *
              complexPairGammaPos (a i - (z : ℂ)) (u i - y)‖ / (8 * Real.pi)
      ≤ ((1 + |(y : ℝ)| + |z|) ^ (2 : ℝ) *
          (K ^ 8 * (1 + |(y : ℝ)| + |z|) ^ (-8 - 2 * ∑ i : Fin 4, (a i).im))) /
          (8 * Real.pi) := by gcongr
    _ = (K ^ 8 / (8 * Real.pi)) *
          ((1 + |(y : ℝ)| + |z|) ^ (2 : ℝ) *
            (1 + |(y : ℝ)| + |z|) ^ (-8 - 2 * ∑ i : Fin 4, (a i).im)) := by ring
    _ = (K ^ 8 / (8 * Real.pi)) *
          (1 + |(y : ℝ)| + |z|) ^ (-6 - 2 * ∑ i : Fin 4, (a i).im) := by
        rw [← Real.rpow_add hbase_pos]; congr 2; ring
    _ ≤ (K ^ 8 / (8 * Real.pi)) * (1 + |(y : ℝ)| + |z|) ^ (-2 - 2 * δ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hbase_ge1 (by linarith)) (by positivity)

private lemma rpow_two_sub_le_split {δ : ℝ} (hδ : 0 < δ) (y : ℤ) (z : ℝ) :
    (1 + |(y : ℝ)| + |z|) ^ (-2 - 2 * δ) ≤
      (1 + |(y : ℝ)|) ^ (-1 - δ) * (1 + |z|) ^ (-1 - δ) := by
  have hpos : 0 < 1 + |(y : ℝ)| + |z| := by positivity
  have h1 : (1 + |(y : ℝ)| + |z|) ^ (-1 - δ) ≤ (1 + |(y : ℝ)|) ^ (-1 - δ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [abs_nonneg z]) (by linarith)
  have h2 : (1 + |(y : ℝ)| + |z|) ^ (-1 - δ) ≤ (1 + |z|) ^ (-1 - δ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [abs_nonneg (y : ℝ)]) (by linarith)
  calc (1 + |(y : ℝ)| + |z|) ^ (-2 - 2 * δ)
      = (1 + |(y : ℝ)| + |z|) ^ (-1 - δ) * (1 + |(y : ℝ)| + |z|) ^ (-1 - δ) := by
        rw [← Real.rpow_add hpos]; congr 1; ring
    _ ≤ (1 + |(y : ℝ)|) ^ (-1 - δ) * (1 + |z|) ^ (-1 - δ) := by gcongr

private lemma exists_norm_deBrangesWilsonIntegrandPos_at {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (ha : ∀ i : Fin 4, (a i).im < 0) (hbal : -2 < ∑ i : Fin 4, (a i).im) :
    ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ (y : ℤ) (z : ℝ),
      ‖deBrangesWilsonIntegrandPos a u y (z : ℂ)‖ ≤
        M * (1 + |(y : ℝ)|) ^ (-1 - δ) * (1 + |z|) ^ (-1 - δ) := by
  have hlo : ∀ i : Fin 4, -2 < (a i).im := fun i ↦ by
    have hrest : ∑ j ∈ Finset.univ.erase i, (a j).im ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ (ha j).le
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ (a j).im) (Finset.mem_univ i)
    linarith
  set R : ℝ := ∑ i : Fin 4, |(a i).re|
  set ε : ℝ := min (1 / 2)
    (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 4 ↦ min (-(a i).im) ((a i).im + 2)))
  set δ : ℝ := (∑ i : Fin 4, (a i).im + 2) / 2
  have hε : 0 < ε := lt_min (by norm_num)
    ((Finset.lt_inf'_iff _).mpr fun i _ ↦ lt_min (by linarith [ha i]) (by linarith [hlo i]))
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨M, hM, hbd⟩ := exists_norm_deBrangesWilsonIntegrandPos_uniform u R
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ε hε hε1 δ
  refine ⟨M, hM, δ, hδ, fun y z ↦ ?_⟩
  have hre : ∀ i : Fin 4, |(a i).re| ≤ R := fun i ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j).re) (Finset.mem_univ i)
  have him : ∀ i : Fin 4, -2 + ε ≤ (a i).im ∧ (a i).im ≤ -ε := fun i ↦ by
    have hle : ε ≤ min (-(a i).im) ((a i).im + 2) :=
      le_trans (min_le_right _ _) (Finset.inf'_le
        (f := fun j : Fin 4 ↦ min (-(a j).im) ((a j).im + 2)) (Finset.mem_univ i))
    exact ⟨by linarith [le_trans hle (min_le_right _ _)],
      by linarith [le_trans hle (min_le_left _ _)]⟩
  calc ‖deBrangesWilsonIntegrandPos a u y (z : ℂ)‖
      ≤ M * (1 + |(y : ℝ)| + |z|) ^ (-2 - 2 * δ) :=
        hbd a hre him (by dsimp only [δ]; linarith) y z
    _ ≤ M * ((1 + |(y : ℝ)|) ^ (-1 - δ) * (1 + |z|) ^ (-1 - δ)) := by
        gcongr; exact rpow_two_sub_le_split hδ y z
    _ = M * (1 + |(y : ℝ)|) ^ (-1 - δ) * (1 + |z|) ^ (-1 - δ) := by ring

private lemma continuous_deBrangesWilsonIntegrandPos_real {a : Fin 4 → ℂ}
    (ha : ∀ i : Fin 4, (a i).im < 0) (hbal : -2 < ∑ i : Fin 4, (a i).im)
    (u : Fin 4 → ℤ) (y : ℤ) :
    Continuous (fun z : ℝ ↦ deBrangesWilsonIntegrandPos a u y (z : ℂ)) := by
  have hlo : ∀ i : Fin 4, -2 < (a i).im := fun i ↦ by
    have hrest : ∑ j ∈ Finset.univ.erase i, (a j).im ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ (ha j).le
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ (a j).im) (Finset.mem_univ i)
    linarith
  have hfac : ∀ (i : Fin 4) (s : ℤ) (σ : ℝ → ℂ),
      Continuous σ → (∀ z : ℝ, (σ z).im = (a i).im) →
      Continuous (fun z : ℝ ↦ complexPairGammaPos (σ z) s) := by
    intro i s σ hσ him
    rw [continuous_iff_continuousAt]
    intro z
    exact (analyticOnNhd_complexPairGammaPos s (σ z)
      ⟨by rw [him]; exact hlo i, by rw [him]; exact ha i⟩).continuousAt.comp hσ.continuousAt
  have hpair : ∀ i : Fin 4,
      Continuous (fun z : ℝ ↦ complexPairGammaPos (a i + (z : ℂ)) (u i + y) *
        complexPairGammaPos (a i - (z : ℂ)) (u i - y)) := fun i ↦
    (hfac i (u i + y) (fun z : ℝ ↦ a i + (z : ℂ)) (by fun_prop) (fun _ ↦ by simp)).mul
      (hfac i (u i - y) (fun z : ℝ ↦ a i - (z : ℂ)) (by fun_prop) (fun _ ↦ by simp))
  simp only [deBrangesWilsonIntegrandPos_def, Fin.prod_univ_four]
  refine Continuous.div_const (Continuous.mul (by fun_prop) ?_) _
  exact (((hpair 0).mul (hpair 1)).mul (hpair 2)).mul (hpair 3)

/-- For every `a` in the balanced lower half-plane domain `Ω`, the regularized integrand is
integrable over `ℝ` for each integer `y : ℤ`. -/
theorem integrable_deBrangesWilsonIntegrandPos {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (ha : ∀ i : Fin 4, (a i).im < 0) (hbal : -2 < ∑ i : Fin 4, (a i).im) (y : ℤ) :
    Integrable (fun z : ℝ ↦ deBrangesWilsonIntegrandPos a u y (z : ℂ)) := by
  obtain ⟨M, _, δ, hδ, hbd⟩ := exists_norm_deBrangesWilsonIntegrandPos_at (u := u) ha hbal
  exact ((integrable_one_add_abs_rpow hδ).const_mul (M * (1 + |(y : ℝ)|) ^ (-1 - δ))).mono'
    (continuous_deBrangesWilsonIntegrandPos_real ha hbal u y).aestronglyMeasurable
    (ae_of_all _ fun z ↦ hbd y z)

/-- For every `a` in the balanced lower half-plane domain `Ω`, the sequence of norms of the
`z`-integrals is summable over `y : ℤ`. -/
theorem summable_norm_integral_deBrangesWilsonIntegrandPos {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (ha : ∀ i : Fin 4, (a i).im < 0) (hbal : -2 < ∑ i : Fin 4, (a i).im) :
    Summable (fun y : ℤ ↦ ‖∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ)‖) := by
  obtain ⟨M, _, δ, hδ, hbd⟩ := exists_norm_deBrangesWilsonIntegrandPos_at (u := u) ha hbal
  set I₀ : ℝ := ∫ z : ℝ, (1 + |z|) ^ (-1 - δ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
    ((summable_one_add_abs_int_rpow hδ).mul_left (M * I₀))
  calc ‖∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ)‖
      ≤ ∫ z : ℝ, ‖deBrangesWilsonIntegrandPos a u y (z : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : ℝ, M * (1 + |(y : ℝ)|) ^ (-1 - δ) * (1 + |z|) ^ (-1 - δ) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((integrable_one_add_abs_rpow hδ).const_mul _) (ae_of_all _ fun z ↦ hbd y z)
    _ = M * I₀ * (1 + |(y : ℝ)|) ^ (-1 - δ) := by
        rw [integral_const_mul]; simp only [I₀]; ring

private lemma tendsto_sum_Icc_of_summable {f : ℤ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ y ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f y) atTop (𝓝 (∑' y : ℤ, f y)) := by
  refine hf.hasSum.comp (tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN ↦ ?_⟩)
  intro x hx
  rw [Finset.mem_Icc]
  have hle : x.natAbs ≤ N := le_trans (Finset.le_sup (f := Int.natAbs) hx) hN
  exact ⟨by omega, by omega⟩

private lemma tendsto_tsum_tail_Icc_le {g : ℤ → ℂ} {B : ℤ → ℝ} (hB : Summable B)
    (hgb : ∀ y : ℤ, ‖g y‖ ≤ B y) (N : ℕ) :
    ‖(∑' y : ℤ, g y) - ∑ y ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g y‖ ≤
      (∑' y : ℤ, B y) - ∑ y ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), B y := by
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let T : Set ℤ := (↑S : Set ℤ)ᶜ
  have hg : Summable g := Summable.of_norm_bounded hB hgb
  have hsub_g : (∑' y : ℤ, g y) - ∑ y ∈ S, g y = ∑' y : T, g y := by
    have h := hg.sum_add_tsum_compl (s := S)
    linear_combination h.symm
  have hsub_B : (∑' y : ℤ, B y) - ∑ y ∈ S, B y = ∑' y : T, B y := by
    have h := hB.sum_add_tsum_compl (s := S)
    linear_combination h.symm
  rw [hsub_g, hsub_B]
  have hg_sub : Summable (fun y : T ↦ ‖g y‖) := hg.norm.subtype (· ∈ T)
  have hB_sub : Summable (fun y : T ↦ B y) := hB.subtype (· ∈ T)
  exact le_trans (norm_tsum_le_tsum_norm hg_sub)
    (hg_sub.tsum_le_tsum (fun y ↦ hgb y) hB_sub)

private def wilsonSeg (b a : Fin 4 → ℂ) (t : ℂ) (i : Fin 4) : ℂ :=
  (1 - t) * b i + t * a i

private def wilsonSegDomain (b a : Fin 4 → ℂ) : Set ℂ :=
  {t : ℂ | (∀ i : Fin 4, (wilsonSeg b a t i).im < 0) ∧ -2 < ∑ i : Fin 4, (wilsonSeg b a t i).im}

private lemma continuous_wilsonSeg (b a : Fin 4 → ℂ) (i : Fin 4) :
    Continuous (fun t : ℂ ↦ wilsonSeg b a t i) := by
  unfold wilsonSeg; fun_prop

private lemma continuous_sum_im_wilsonSeg (b a : Fin 4 → ℂ) :
    Continuous (fun t : ℂ ↦ ∑ i : Fin 4, (wilsonSeg b a t i).im) := by
  simp_rw [Fin.sum_univ_four]
  exact (((continuous_im.comp (continuous_wilsonSeg b a 0)).add
    (continuous_im.comp (continuous_wilsonSeg b a 1))).add
    (continuous_im.comp (continuous_wilsonSeg b a 2))).add
    (continuous_im.comp (continuous_wilsonSeg b a 3))

private lemma analyticOnNhd_wilsonSeg (b a : Fin 4 → ℂ) (i : Fin 4) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦ wilsonSeg b a t i) Set.univ := fun _ _ ↦
  ((analyticAt_const.fun_sub analyticAt_id).fun_mul analyticAt_const).fun_add
    (analyticAt_id.fun_mul analyticAt_const)

private lemma wilsonSegDomain_im_gt_neg_two {b a : Fin 4 → ℂ} {t : ℂ}
    (ht : t ∈ wilsonSegDomain b a) (i : Fin 4) : -2 < (wilsonSeg b a t i).im := by
  have hrest : ∑ j ∈ Finset.univ.erase i, (wilsonSeg b a t j).im ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ (ht.1 j).le
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j ↦ (wilsonSeg b a t j).im) (Finset.mem_univ i)
  linarith [ht.2]

private lemma isOpen_wilsonSegDomain (b a : Fin 4 → ℂ) : IsOpen (wilsonSegDomain b a) := by
  have h1 : IsOpen {t : ℂ | ∀ i : Fin 4, (wilsonSeg b a t i).im < 0} := by
    have heq : {t : ℂ | ∀ i : Fin 4, (wilsonSeg b a t i).im < 0} =
        ⋂ i : Fin 4, {t : ℂ | (wilsonSeg b a t i).im < 0} := by ext t; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_im.comp (continuous_wilsonSeg b a i)) continuous_const
  exact h1.inter (isOpen_lt continuous_const (continuous_sum_im_wilsonSeg b a))

private lemma convex_wilsonSegDomain (b a : Fin 4 → ℂ) : Convex ℝ (wilsonSegDomain b a) := by
  intro t₁ ht₁ t₂ ht₂ p q hp hq hpq
  have haff : ∀ i : Fin 4,
      wilsonSeg b a ((p : ℂ) * t₁ + (q : ℂ) * t₂) i =
        (p : ℂ) * wilsonSeg b a t₁ i + (q : ℂ) * wilsonSeg b a t₂ i := fun i ↦ by
    have hpqC : (p : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hpq
    simp only [wilsonSeg]; linear_combination -(b i) * hpqC
  have him_aff : ∀ i : Fin 4,
      (wilsonSeg b a ((p : ℂ) * t₁ + (q : ℂ) * t₂) i).im =
        p * (wilsonSeg b a t₁ i).im + q * (wilsonSeg b a t₂ i).im := fun i ↦ by
    rw [haff i]; simp
  simp only [wilsonSegDomain, Set.mem_ofPred_eq, Complex.real_smul]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [him_aff i]
    rcases eq_or_lt_of_le hp with rfl | hp'
    · have hq1 : q = 1 := by linarith
      rw [hq1]; simpa using ht₂.1 i
    · nlinarith [ht₁.1 i, ht₂.1 i]
  · simp_rw [him_aff, Finset.sum_add_distrib, ← Finset.mul_sum]
    rcases eq_or_lt_of_le hp with rfl | hp'
    · have hq1 : q = 1 := by linarith
      rw [hq1]; simpa using ht₂.2
    · nlinarith [ht₁.2, ht₂.2]

private lemma analyticOnNhd_deBrangesWilsonRHSPos_seg (b a : Fin 4 → ℂ) (u : Fin 4 → ℤ) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦ deBrangesWilsonRHSPos (wilsonSeg b a t) u)
      (wilsonSegDomain b a) := by
  intro t ht
  have hnum : AnalyticAt ℂ (fun s : ℂ ↦
      ∏ i : Fin 4, ∏ j ∈ Finset.Ioi i,
        complexPairGammaPos (wilsonSeg b a s i + wilsonSeg b a s j) (u i + u j)) t := by
    refine Finset.analyticAt_fun_prod _ fun i _ ↦ Finset.analyticAt_fun_prod _ fun j hj ↦ ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hpair_im :
        -2 < (wilsonSeg b a t i + wilsonSeg b a t j).im ∧
          (wilsonSeg b a t i + wilsonSeg b a t j).im < 0 := by
      refine ⟨?_, by simp only [add_im]; linarith [ht.1 i, ht.1 j]⟩
      have hcompl : ∑ k ∈ Finset.univ \ {i, j}, (wilsonSeg b a t k).im ≤ 0 :=
        Finset.sum_nonpos fun k _ ↦ (ht.1 k).le
      have hsum := Finset.sum_sdiff (Finset.subset_univ ({i, j} : Finset (Fin 4)))
        (f := fun k ↦ (wilsonSeg b a t k).im)
      rw [Finset.sum_pair hij.ne] at hsum
      simp only [add_im]; linarith [ht.2]
    have harg : AnalyticAt ℂ (fun s : ℂ ↦ wilsonSeg b a s i + wilsonSeg b a s j) t :=
      (analyticOnNhd_wilsonSeg b a i t trivial).fun_add (analyticOnNhd_wilsonSeg b a j t trivial)
    exact AnalyticAt.fun_comp (f := fun s : ℂ ↦ wilsonSeg b a s i + wilsonSeg b a s j)
      (analyticOnNhd_complexPairGammaPos (u i + u j) _ hpair_im) harg
  have hsum_im :
      -2 < (∑ i : Fin 4, wilsonSeg b a t i).im ∧ (∑ i : Fin 4, wilsonSeg b a t i).im < 0 := by
    rw [Complex.im_sum]
    exact ⟨ht.2, Finset.sum_neg (fun i _ ↦ ht.1 i) Finset.univ_nonempty⟩
  have hden_arg : AnalyticAt ℂ (fun s : ℂ ↦ ∑ i : Fin 4, wilsonSeg b a s i) t :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ analyticOnNhd_wilsonSeg b a i t trivial
  have hden : AnalyticAt ℂ (fun s : ℂ ↦
      complexPairGammaPos (∑ i : Fin 4, wilsonSeg b a s i) (∑ i : Fin 4, u i)) t :=
    AnalyticAt.fun_comp (f := fun s : ℂ ↦ ∑ i : Fin 4, wilsonSeg b a s i)
      (analyticOnNhd_complexPairGammaPos (∑ i : Fin 4, u i) _ hsum_im) hden_arg
  have hfun : (fun s : ℂ ↦ deBrangesWilsonRHSPos (wilsonSeg b a s) u) = fun s ↦
      (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i,
        complexPairGammaPos (wilsonSeg b a s i + wilsonSeg b a s j) (u i + u j)) /
        complexPairGammaPos (∑ i : Fin 4, wilsonSeg b a s i) (∑ i : Fin 4, u i) := by
    funext s; exact deBrangesWilsonRHSPos_apply (wilsonSeg b a s) u
  rw [hfun]
  exact hnum.fun_div hden (complexPairGammaPos_ne_zero hsum_im.1 hsum_im.2)

private lemma analyticOnNhd_deBrangesWilsonIntegrandPos_seg (b a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    (y : ℤ) (z : ℝ) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦ deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ))
      (wilsonSegDomain b a) := by
  intro t ht
  have hlo := wilsonSegDomain_im_gt_neg_two ht
  simp only [deBrangesWilsonIntegrandPos_def]
  refine (analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ ↦ ?_)).fun_div
    analyticAt_const (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h1 : AnalyticAt ℂ
      (fun s ↦ complexPairGammaPos (wilsonSeg b a s i + (z : ℂ)) (u i + y)) t :=
    (analyticOnNhd_complexPairGammaPos (u i + y) _
      ⟨by simp only [add_im, ofReal_im, add_zero]; exact hlo i,
        by simp only [add_im, ofReal_im, add_zero]; exact ht.1 i⟩).fun_comp
      ((analyticOnNhd_wilsonSeg b a i t trivial).fun_add analyticAt_const)
  have h2 : AnalyticAt ℂ
      (fun s ↦ complexPairGammaPos (wilsonSeg b a s i - (z : ℂ)) (u i - y)) t :=
    (analyticOnNhd_complexPairGammaPos (u i - y) _
      ⟨by simp only [sub_im, ofReal_im, sub_zero]; exact hlo i,
        by simp only [sub_im, ofReal_im, sub_zero]; exact ht.1 i⟩).fun_comp
      ((analyticOnNhd_wilsonSeg b a i t trivial).fun_sub analyticAt_const)
  exact h1.fun_mul h2

private lemma exists_local_bound_deBrangesWilsonIntegrandPos_seg (b a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    {t₀ : ℂ} (ht₀ : t₀ ∈ wilsonSegDomain b a) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall t₀ (2 * ρ) ⊆ wilsonSegDomain b a ∧
      ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ t ∈ Metric.closedBall t₀ (2 * ρ), ∀ (y : ℤ) (z : ℝ),
          ‖deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ)‖ ≤
            M * (1 + |(y : ℝ)| + |z|) ^ (-2 - 2 * δ) := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp (isOpen_wilsonSegDomain b a) t₀ ht₀
  set ρ : ℝ := r₀ / 3
  have hρ : 0 < ρ := by positivity
  have hcb : Metric.closedBall t₀ (2 * ρ) ⊆ wilsonSegDomain b a := fun t ht ↦
    hball₀ (lt_of_le_of_lt (Metric.mem_closedBall.mp ht) (by simp only [ρ]; linarith))
  have hcomp : IsCompact (Metric.closedBall t₀ (2 * ρ)) := isCompact_closedBall _ _
  have hne : (Metric.closedBall t₀ (2 * ρ)).Nonempty :=
    ⟨t₀, Metric.mem_closedBall_self (by positivity)⟩
  have hre_bd : ∀ i : Fin 4, ∃ R_i : ℝ, 0 ≤ R_i ∧
      ∀ t ∈ Metric.closedBall t₀ (2 * ρ), |(wilsonSeg b a t i).re| ≤ R_i := fun i ↦ by
    obtain ⟨M_i, hM_i⟩ := hcomp.exists_bound_of_continuousOn
      (continuous_re.comp (continuous_wilsonSeg b a i)).continuousOn
    exact ⟨max M_i 0, le_max_right _ _, fun t ht ↦
      le_trans (by simpa [Real.norm_eq_abs] using hM_i t ht) (le_max_left _ _)⟩
  choose Ri hRi_nn hRi using hre_bd
  set R : ℝ := ∑ i : Fin 4, Ri i
  have him_bd : ∀ i : Fin 4, ∃ ε_i : ℝ, 0 < ε_i ∧
      ∀ t ∈ Metric.closedBall t₀ (2 * ρ),
        -2 + ε_i ≤ (wilsonSeg b a t i).im ∧ (wilsonSeg b a t i).im ≤ -ε_i := fun i ↦ by
    have hc : ContinuousOn (fun t ↦ min (-(wilsonSeg b a t i).im) ((wilsonSeg b a t i).im + 2))
        (Metric.closedBall t₀ (2 * ρ)) :=
      ((continuous_im.comp (continuous_wilsonSeg b a i)).neg.min
        ((continuous_im.comp (continuous_wilsonSeg b a i)).add continuous_const)).continuousOn
    obtain ⟨t_m, ht_m, hmin⟩ := hcomp.exists_isMinOn hne hc
    refine ⟨min (-(wilsonSeg b a t_m i).im) ((wilsonSeg b a t_m i).im + 2),
      lt_min (by linarith [(hcb ht_m).1 i])
        (by linarith [wilsonSegDomain_im_gt_neg_two (hcb ht_m) i]),
      fun t ht ↦ ?_⟩
    have hle := hmin ht
    exact ⟨by linarith [le_trans hle (min_le_right _ _)],
      by linarith [le_trans hle (min_le_left _ _)]⟩
  choose εi hεi_pos hεi using him_bd
  set ε : ℝ := min (1 / 2) (Finset.univ.inf' Finset.univ_nonempty εi)
  have hε_pos : 0 < ε := lt_min (by norm_num) ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hεi_pos i)
  obtain ⟨t_b, ht_b, hmin_b⟩ := hcomp.exists_isMinOn hne
    ((continuous_sum_im_wilsonSeg b a).add continuous_const).continuousOn
  set δ : ℝ := (∑ i : Fin 4, (wilsonSeg b a t_b i).im) + 2
  obtain ⟨M, hM, hbd⟩ := exists_norm_deBrangesWilsonIntegrandPos_uniform u R
    (Finset.sum_nonneg fun i _ ↦ hRi_nn i) ε hε_pos
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num)) δ
  refine ⟨ρ, hρ, hcb, M, hM, δ, by dsimp only [δ]; linarith [(hcb ht_b).2], fun t ht y z ↦ ?_⟩
  have htb : (∑ i : Fin 4, (wilsonSeg b a t_b i).im) + 2 ≤
      (∑ i : Fin 4, (wilsonSeg b a t i).im) + 2 := hmin_b ht
  refine hbd (wilsonSeg b a t) (fun i ↦ le_trans (hRi i t ht)
    (Finset.single_le_sum (fun j _ ↦ hRi_nn j) (Finset.mem_univ i))) (fun i ↦ ?_)
    (by dsimp only [δ]; linarith) y z
  have hle : ε ≤ εi i := le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ i))
  exact ⟨by linarith [(hεi i t ht).1], by linarith [(hεi i t ht).2]⟩

private lemma differentiableOn_integral_deBrangesWilsonIntegrandPos_seg (b a : Fin 4 → ℂ)
    (u : Fin 4 → ℤ) (y : ℤ) :
    DifferentiableOn ℂ
      (fun t : ℂ ↦ ∫ z : ℝ, deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ))
      (wilsonSegDomain b a) := by
  intro t₀ ht₀
  obtain ⟨ρ, hρ, hcb, M, _, δ, hδ, hbd⟩ :=
    exists_local_bound_deBrangesWilsonIntegrandPos_seg b a u ht₀
  let F : ℂ → ℝ → ℂ := fun t z ↦ deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ)
  let F' : ℂ → ℝ → ℂ := fun t z ↦ deriv (fun s : ℂ ↦ F s z) t
  let bound : ℝ → ℝ := fun z ↦ (M / ρ) * (1 + |(y : ℝ)|) ^ (-1 - δ) * (1 + |z|) ^ (-1 - δ)
  have hF_diff : ∀ z : ℝ, ∀ t ∈ Metric.closedBall t₀ (2 * ρ),
      DifferentiableAt ℂ (fun s ↦ F s z) t :=
    fun z t ht ↦
      (analyticOnNhd_deBrangesWilsonIntegrandPos_seg b a u y z t (hcb ht)).differentiableAt
  have hF'_bound : ∀ z : ℝ, ∀ t ∈ Metric.ball t₀ ρ, ‖F' t z‖ ≤ bound z := by
    intro z t ht
    have hsub : Metric.closedBall t ρ ⊆ Metric.closedBall t₀ (2 * ρ) := fun s hs ↦
      le_trans (dist_triangle s t t₀) (by
        linarith [Metric.mem_closedBall.mp hs, Metric.mem_ball.mp ht])
    have hd : DiffContOnCl ℂ (fun s ↦ F s z) (Metric.ball t ρ) :=
      ⟨fun s hs ↦
        (hF_diff z s (hsub (Metric.ball_subset_closedBall hs))).differentiableWithinAt,
      fun s hs ↦
        (hF_diff z s
          (hsub (Metric.closure_ball_subset_closedBall hs))).continuousAt.continuousWithinAt⟩
    have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd
      (fun s hs ↦ hbd s (hsub (Metric.sphere_subset_closedBall hs)) y z)
    calc ‖F' t z‖ ≤ M * (1 + |(y : ℝ)| + |z|) ^ (-2 - 2 * δ) / ρ := hderiv
      _ ≤ M * ((1 + |(y : ℝ)|) ^ (-1 - δ) * (1 + |z|) ^ (-1 - δ)) / ρ := by
          gcongr; exact rpow_two_sub_le_split hδ y z
      _ = bound z := by simp only [bound]; ring
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume := by
    filter_upwards [Metric.ball_mem_nhds t₀ hρ] with t ht
    have htW : t ∈ wilsonSegDomain b a := hcb (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)) ht)
    exact (continuous_deBrangesWilsonIntegrandPos_real htW.1 htW.2 u y).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
    let step : ℕ → ℂ := fun n ↦ (((ρ / ((n : ℝ) + 2) : ℝ) : ℂ))
    have hstep_ne : ∀ n : ℕ, step n ≠ 0 := fun n ↦ ofReal_ne_zero.mpr (by positivity)
    have hlim : ∀ z : ℝ, Tendsto
        (fun n : ℕ ↦ (step n)⁻¹ * (F (t₀ + step n) z - F t₀ z)) atTop (𝓝 (F' t₀ z)) := by
      intro z
      have hd := (hF_diff z t₀ (Metric.mem_closedBall_self (by positivity))).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd
      have hu : Tendsto step atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall hstep_ne⟩
        have hR : Tendsto (fun n : ℕ ↦ ρ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul ρ
        simpa only [step, Function.comp_def, ofReal_zero] using
          (continuous_ofReal.tendsto 0).comp hR
      simpa only [Function.comp_def, smul_eq_mul, F'] using hd.comp hu
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) (ae_of_all _ hlim)
    have htW : t₀ + step n ∈ wilsonSegDomain b a := by
      refine hcb (Metric.mem_closedBall.mpr ?_)
      rw [dist_eq_norm, add_sub_cancel_left]
      have hnorm : ‖step n‖ = ρ / ((n : ℝ) + 2) := by
        simp only [step, norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < ρ / ((n : ℝ) + 2))]
      rw [hnorm]
      have hle : ρ / ((n : ℝ) + 2) ≤ ρ :=
        div_le_self hρ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    exact aestronglyMeasurable_const.mul
      ((continuous_deBrangesWilsonIntegrandPos_real htW.1 htW.2 u y).aestronglyMeasurable.sub
        (continuous_deBrangesWilsonIntegrandPos_real ht₀.1 ht₀.2 u y).aestronglyMeasurable)
  have hhas := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hρ)
    hF_meas (integrable_deBrangesWilsonIntegrandPos ht₀.1 ht₀.2 y) hF'_meas
    (ae_of_all _ fun z t ht ↦ hF'_bound z t ht)
    ((integrable_one_add_abs_rpow hδ).const_mul _)
    (ae_of_all _ fun z t ht ↦
      (hF_diff z t (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)) ht)).hasDerivAt)
  exact hhas.2.differentiableAt.differentiableWithinAt

private lemma differentiableOn_tsum_deBrangesWilsonIntegrandPos_seg (b a : Fin 4 → ℂ)
    (u : Fin 4 → ℤ) :
    DifferentiableOn ℂ
      (fun t : ℂ ↦ ∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ))
      (wilsonSegDomain b a) := by
  let F_n : ℕ → ℂ → ℂ := fun N t ↦
    ∑ y ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ∫ z : ℝ, deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ)
  have hloc : TendstoLocallyUniformlyOn F_n
      (fun t : ℂ ↦ ∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ))
      atTop (wilsonSegDomain b a) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε' hε' t₀ ht₀
    obtain ⟨ρ, hρ, hcb, M, _, δ, hδ, hbd⟩ :=
      exists_local_bound_deBrangesWilsonIntegrandPos_seg b a u ht₀
    refine ⟨Metric.ball t₀ ρ, nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hρ), ?_⟩
    set I₀ : ℝ := ∫ z : ℝ, (1 + |z|) ^ (-1 - δ)
    let B : ℤ → ℝ := fun y ↦ M * I₀ * (1 + |(y : ℝ)|) ^ (-1 - δ)
    have hB : Summable B := (summable_one_add_abs_int_rpow hδ).mul_left (M * I₀)
    have htail : Tendsto
        (fun N : ℕ ↦ (∑' y : ℤ, B y) - ∑ y ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), B y)
        atTop (𝓝 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' y : ℤ, B y)).sub (tendsto_sum_Icc_of_summable hB)
    filter_upwards [htail.eventually (gt_mem_nhds hε')] with N hN t ht
    rw [dist_eq_norm]
    have hgb : ∀ y : ℤ,
        ‖∫ z : ℝ, deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ)‖ ≤ B y := by
      intro y
      have ht_cb : t ∈ Metric.closedBall t₀ (2 * ρ) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) ht
      calc ‖∫ z : ℝ, deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ)‖
          ≤ ∫ z : ℝ, ‖deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z : ℝ, M * (1 + |(y : ℝ)|) ^ (-1 - δ) * (1 + |z|) ^ (-1 - δ) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((integrable_one_add_abs_rpow hδ).const_mul _) (ae_of_all _ fun z ↦ ?_)
            calc ‖deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ)‖
                ≤ M * (1 + |(y : ℝ)| + |z|) ^ (-2 - 2 * δ) := hbd t ht_cb y z
              _ ≤ M * ((1 + |(y : ℝ)|) ^ (-1 - δ) * (1 + |z|) ^ (-1 - δ)) := by
                  gcongr; exact rpow_two_sub_le_split hδ y z
              _ = M * (1 + |(y : ℝ)|) ^ (-1 - δ) * (1 + |z|) ^ (-1 - δ) := by ring
        _ = B y := by rw [integral_const_mul]; simp only [B, I₀]; ring
    exact lt_of_le_of_lt (tendsto_tsum_tail_Icc_le hB hgb N) hN
  exact hloc.differentiableOn
    (Filter.Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun y _ ↦
      differentiableOn_integral_deBrangesWilsonIntegrandPos_seg b a u y)
    (isOpen_wilsonSegDomain b a)

/-- Analytic continuation of the regularized de Branges--Wilson identity from an open ball
inside the balanced lower half-plane domain `Ω` to all of `Ω`, along complex affine segments. -/
theorem deBrangesWilson_eq_of_eq_on_ball {u : Fin 4 → ℤ} {b : Fin 4 → ℂ} {r : ℝ}
    (hr : 0 < r) (hb : ∀ i : Fin 4, (b i).im < 0) (hbbal : -2 < ∑ i : Fin 4, (b i).im)
    (hball : ∀ c : Fin 4 → ℂ, (∀ i : Fin 4, ‖c i - b i‖ < r) →
      (∀ i : Fin 4, (c i).im < 0) → -2 < ∑ i : Fin 4, (c i).im →
      (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ)) =
        deBrangesWilsonRHSPos c u)
    {a : Fin 4 → ℂ} (ha : ∀ i : Fin 4, (a i).im < 0) (hbal : -2 < ∑ i : Fin 4, (a i).im) :
    (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ)) =
      deBrangesWilsonRHSPos a u := by
  have h0_mem : (0 : ℂ) ∈ wilsonSegDomain b a := by
    simpa [wilsonSegDomain, wilsonSeg] using And.intro hb hbbal
  have h1_mem : (1 : ℂ) ∈ wilsonSegDomain b a := by
    simpa [wilsonSegDomain, wilsonSeg] using And.intro ha hbal
  have hev :
      (fun t : ℂ ↦ ∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ))
        =ᶠ[𝓝 0]
      (fun t : ℂ ↦ deBrangesWilsonRHSPos (wilsonSeg b a t) u) := by
    have hcont_ball : ∀ i : Fin 4, ∀ᶠ t in 𝓝 (0 : ℂ), ‖wilsonSeg b a t i - b i‖ < r := fun i ↦
      ((continuous_wilsonSeg b a i).sub continuous_const).norm.continuousAt.eventually
        (gt_mem_nhds (by simpa [wilsonSeg] using hr))
    have hall :
        ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ wilsonSegDomain b a ∧ ∀ i : Fin 4, ‖wilsonSeg b a t i - b i‖ < r :=
      Filter.inter_mem ((isOpen_wilsonSegDomain b a).mem_nhds h0_mem)
        (Filter.eventually_all.mpr hcont_ball)
    filter_upwards [hall] with t ht
    exact hball (wilsonSeg b a t) ht.2 ht.1.1 ht.1.2
  have hLHS_an : AnalyticOnNhd ℂ
      (fun t : ℂ ↦ ∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos (wilsonSeg b a t) u y (z : ℂ))
      (wilsonSegDomain b a) :=
    (differentiableOn_tsum_deBrangesWilsonIntegrandPos_seg b a u).analyticOnNhd
      (isOpen_wilsonSegDomain b a)
  have heq := hLHS_an.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_deBrangesWilsonRHSPos_seg b a u)
    (convex_wilsonSegDomain b a).isPreconnected h0_mem hev
  simpa [wilsonSeg] using heq h1_mem

/-! ### Section 3: Index-Negation Symmetry and Discrete Shift Step -/

/-- Exact reflection symmetry under `u ↦ -u` for both sides of the regularized de Branges--Wilson
identity. -/
theorem deBrangesWilson_neg_u {a : Fin 4 → ℂ} (u : Fin 4 → ℤ) :
    (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a (-u) y (z : ℂ)) =
      (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ)) ∧
    deBrangesWilsonRHSPos a (-u) = deBrangesWilsonRHSPos a u := by
  have hpow2 : ∀ n : ℤ, (-1 : ℂ) ^ (2 * n) = 1 := fun n ↦ by
    rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  constructor
  · rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun y ↦ congrArg (fun f ↦ ∫ z : ℝ, f z) (funext fun z ↦ ?_)
    simp only [Equiv.neg_apply, deBrangesWilsonIntegrandPos_apply, Pi.neg_apply]
    congr 2
    · push_cast; ring
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show -u i + -y = -(u i + y) by ring, show -u i - -y = -(u i - y) by ring,
        complexPairGammaPos_neg_right, complexPairGammaPos_neg_right]
      have hsign : (-1 : ℂ) ^ (u i + y) * (-1 : ℂ) ^ (u i - y) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
          show (u i + y) + (u i - y) = 2 * u i by ring, hpow2]
      calc ((-1 : ℂ) ^ (u i + y) * complexPairGammaPos (a i + (z : ℂ)) (u i + y)) *
            ((-1 : ℂ) ^ (u i - y) * complexPairGammaPos (a i - (z : ℂ)) (u i - y))
          = ((-1 : ℂ) ^ (u i + y) * (-1 : ℂ) ^ (u i - y)) *
              (complexPairGammaPos (a i + (z : ℂ)) (u i + y) *
                complexPairGammaPos (a i - (z : ℂ)) (u i - y)) := by ring
        _ = complexPairGammaPos (a i + (z : ℂ)) (u i + y) *
              complexPairGammaPos (a i - (z : ℂ)) (u i - y) := by rw [hsign, one_mul]
  · rw [deBrangesWilsonRHSPos_eq_six_prod, deBrangesWilsonRHSPos_eq_six_prod]
    simp only [Pi.neg_apply]
    have hneg_add : ∀ x y : ℤ, -x + -y = -(x + y) := fun _ _ ↦ by ring
    have hneg4 : -u 0 + -u 1 + -u 2 + -u 3 = -(u 0 + u 1 + u 2 + u 3) := by ring
    rw [hneg4, hneg_add, hneg_add, hneg_add, hneg_add, hneg_add, hneg_add,
      complexPairGammaPos_neg_right, complexPairGammaPos_neg_right,
      complexPairGammaPos_neg_right, complexPairGammaPos_neg_right,
      complexPairGammaPos_neg_right, complexPairGammaPos_neg_right,
      complexPairGammaPos_neg_right]
    have hne : (-1 : ℂ) ≠ 0 := by norm_num
    have hnum_sign :
        (-1 : ℂ) ^ (u 0 + u 1) * (-1 : ℂ) ^ (u 0 + u 2) * (-1 : ℂ) ^ (u 0 + u 3) *
        (-1 : ℂ) ^ (u 1 + u 2) * (-1 : ℂ) ^ (u 1 + u 3) * (-1 : ℂ) ^ (u 2 + u 3) =
        (-1 : ℂ) ^ (u 0 + u 1 + u 2 + u 3) := by
      simp only [← zpow_add₀ hne]
      rw [show (u 0 + u 1) + (u 0 + u 2) + (u 0 + u 3) + (u 1 + u 2) + (u 1 + u 3) +
          (u 2 + u 3) = 2 * (u 0 + u 1 + u 2 + u 3) + (u 0 + u 1 + u 2 + u 3) by ring,
        zpow_add₀ hne, hpow2, one_mul]
    have hne_s : (-1 : ℂ) ^ (u 0 + u 1 + u 2 + u 3) ≠ 0 := zpow_ne_zero _ hne
    calc ((-1 : ℂ) ^ (u 0 + u 1) * complexPairGammaPos (a 0 + a 1) (u 0 + u 1) *
            ((-1 : ℂ) ^ (u 0 + u 2) * complexPairGammaPos (a 0 + a 2) (u 0 + u 2)) *
            ((-1 : ℂ) ^ (u 0 + u 3) * complexPairGammaPos (a 0 + a 3) (u 0 + u 3)) *
            ((-1 : ℂ) ^ (u 1 + u 2) * complexPairGammaPos (a 1 + a 2) (u 1 + u 2)) *
            ((-1 : ℂ) ^ (u 1 + u 3) * complexPairGammaPos (a 1 + a 3) (u 1 + u 3)) *
            ((-1 : ℂ) ^ (u 2 + u 3) * complexPairGammaPos (a 2 + a 3) (u 2 + u 3))) /
          ((-1 : ℂ) ^ (u 0 + u 1 + u 2 + u 3) *
            complexPairGammaPos (a 0 + a 1 + a 2 + a 3) (u 0 + u 1 + u 2 + u 3))
        = (((-1 : ℂ) ^ (u 0 + u 1) * (-1 : ℂ) ^ (u 0 + u 2) * (-1 : ℂ) ^ (u 0 + u 3) *
            (-1 : ℂ) ^ (u 1 + u 2) * (-1 : ℂ) ^ (u 1 + u 3) * (-1 : ℂ) ^ (u 2 + u 3)) *
            (complexPairGammaPos (a 0 + a 1) (u 0 + u 1) *
              complexPairGammaPos (a 0 + a 2) (u 0 + u 2) *
              complexPairGammaPos (a 0 + a 3) (u 0 + u 3) *
              complexPairGammaPos (a 1 + a 2) (u 1 + u 2) *
              complexPairGammaPos (a 1 + a 3) (u 1 + u 3) *
              complexPairGammaPos (a 2 + a 3) (u 2 + u 3))) /
          ((-1 : ℂ) ^ (u 0 + u 1 + u 2 + u 3) *
            complexPairGammaPos (a 0 + a 1 + a 2 + a 3) (u 0 + u 1 + u 2 + u 3)) := by ring
      _ = _ := by rw [hnum_sign, mul_div_mul_left _ _ hne_s]

private lemma deBrangesWilsonIntegrandPos_shift_update {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (ha_lo : ∀ i : Fin 4, -(3 / 4 : ℝ) < (a i).im) (ha_hi : ∀ i : Fin 4, (a i).im < 0)
    (k : Fin 4) (y : ℤ) (z : ℝ) :
    deBrangesWilsonIntegrandPos (Function.update a k (a k - I))
        (Function.update u k (u k + 1)) y (z : ℂ) =
      ((((u k : ℂ) + I * a k) ^ 2 - ((y : ℂ) + I * (z : ℂ)) ^ 2) / 4) *
        deBrangesWilsonIntegrandPos a u y (z : ℂ) := by
  simp only [deBrangesWilsonIntegrandPos_apply]
  have hprod_split : ∀ (f : Fin 4 → ℂ),
      ∏ i : Fin 4, f i = f k * ∏ i ∈ Finset.univ.erase k, f i := fun f ↦
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ k)).symm
  rw [hprod_split, hprod_split (fun i ↦ complexPairGammaPos (a i + (z : ℂ)) (u i + y) *
    complexPairGammaPos (a i - (z : ℂ)) (u i - y))]
  have herase :
      ∏ i ∈ Finset.univ.erase k,
        (complexPairGammaPos (Function.update a k (a k - I) i + (z : ℂ))
            (Function.update u k (u k + 1) i + y) *
          complexPairGammaPos (Function.update a k (a k - I) i - (z : ℂ))
            (Function.update u k (u k + 1) i - y)) =
      ∏ i ∈ Finset.univ.erase k,
        (complexPairGammaPos (a i + (z : ℂ)) (u i + y) *
          complexPairGammaPos (a i - (z : ℂ)) (u i - y)) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [herase, Function.update_self, Function.update_self]
  have hplus : complexPairGammaPos (a k - I + (z : ℂ)) (u k + 1 + y) =
      ((((u k : ℂ) + I * a k) + ((y : ℂ) + I * (z : ℂ))) / 2) *
        complexPairGammaPos (a k + (z : ℂ)) (u k + y) := by
    rw [show a k - I + (z : ℂ) = (a k + (z : ℂ)) - I by ring,
      show u k + 1 + y = (u k + y) + 1 by omega,
      complexPairGammaPos_sub_I_add_one_of_im_mem
        (by simp only [add_im, ofReal_im, add_zero]; linarith [ha_lo k])
        (by simp only [add_im, ofReal_im, add_zero]; exact ha_hi k)]
    congr 1; push_cast; ring
  have hminus : complexPairGammaPos (a k - I - (z : ℂ)) (u k + 1 - y) =
      ((((u k : ℂ) + I * a k) - ((y : ℂ) + I * (z : ℂ))) / 2) *
        complexPairGammaPos (a k - (z : ℂ)) (u k - y) := by
    rw [show a k - I - (z : ℂ) = (a k - (z : ℂ)) - I by ring,
      show u k + 1 - y = (u k - y) + 1 by omega,
      complexPairGammaPos_sub_I_add_one_of_im_mem
        (by simp only [sub_im, ofReal_im, sub_zero]; linarith [ha_lo k])
        (by simp only [sub_im, ofReal_im, sub_zero]; exact ha_hi k)]
    congr 1; push_cast; ring
  rw [hplus, hminus]; ring

private lemma shift_sub_algebra {w0 w1 w2 w3 g01 g02 g03 g12 g13 g23 gd : ℂ}
    (hsum : w0 + w1 + w2 + w3 ≠ 0) (hd : gd ≠ 0) :
    ((w0 + w1) / 2 * g01 * ((w0 + w2) / 2 * g02) * ((w0 + w3) / 2 * g03) * g12 * g13 * g23) /
        ((w0 + w1 + w2 + w3) / 2 * gd) -
      ((w0 + w1) / 2 * g01 * g02 * g03 * ((w1 + w2) / 2 * g12) * ((w1 + w3) / 2 * g13) * g23) /
        ((w0 + w1 + w2 + w3) / 2 * gd) =
      ((w0 ^ 2 - w1 ^ 2) / 4) * ((g01 * g02 * g03 * g12 * g13 * g23) / gd) := by
  field_simp [hsum, hd]
  ring

private lemma deBrangesWilsonRHSPos_shift_sub {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (ha_hi : ∀ i : Fin 4, (a i).im < 0) (hbal : -1 < ∑ i : Fin 4, (a i).im) :
    deBrangesWilsonRHSPos (Function.update a 0 (a 0 - I)) (Function.update u 0 (u 0 + 1)) -
      deBrangesWilsonRHSPos (Function.update a 1 (a 1 - I)) (Function.update u 1 (u 1 + 1)) =
      ((((u 0 : ℂ) + I * a 0) ^ 2 - ((u 1 : ℂ) + I * a 1) ^ 2) / 4) *
        deBrangesWilsonRHSPos a u := by
  let w : Fin 4 → ℂ := fun i ↦ (u i : ℂ) + I * a i
  have hsum4 : (a 0 + a 1 + a 2 + a 3).im = ∑ i : Fin 4, (a i).im := by
    simp [Fin.sum_univ_four]
  have hpair_shift : ∀ i j : Fin 4, i < j →
      complexPairGammaPos ((a i + a j) - I) ((u i + u j) + 1) =
        ((w i + w j) / 2) * complexPairGammaPos (a i + a j) (u i + u j) := by
    intro i j hij
    have him_hi : (a i + a j).im < 0 := by simp only [add_im]; linarith [ha_hi i, ha_hi j]
    have him_lo : -1 < (a i + a j).im := by
      have hcompl : ∑ k ∈ Finset.univ \ {i, j}, (a k).im ≤ 0 :=
        Finset.sum_nonpos fun k _ ↦ (ha_hi k).le
      have hsum := Finset.sum_sdiff (Finset.subset_univ ({i, j} : Finset (Fin 4)))
        (f := fun k ↦ (a k).im)
      rw [Finset.sum_pair hij.ne] at hsum
      simp only [add_im]; linarith
    rw [complexPairGammaPos_sub_I_add_one_of_im_mem him_lo him_hi]
    congr 1; simp only [w]; push_cast; ring
  have hsum_hi : (a 0 + a 1 + a 2 + a 3).im < 0 := by
    rw [hsum4]; exact Finset.sum_neg (fun i _ ↦ ha_hi i) Finset.univ_nonempty
  have hsum_lo : -1 < (a 0 + a 1 + a 2 + a 3).im := by rw [hsum4]; exact hbal
  have hsum_shift :
      complexPairGammaPos ((a 0 + a 1 + a 2 + a 3) - I) ((u 0 + u 1 + u 2 + u 3) + 1) =
      ((w 0 + w 1 + w 2 + w 3) / 2) *
        complexPairGammaPos (a 0 + a 1 + a 2 + a 3) (u 0 + u 1 + u 2 + u 3) := by
    rw [complexPairGammaPos_sub_I_add_one_of_im_mem hsum_lo hsum_hi]
    congr 1; simp only [w]; push_cast; ring
  have hsum_ne : w 0 + w 1 + w 2 + w 3 ≠ 0 := fun hzero ↦ by
    have hne_g := complexPairGammaPos_ne_zero
      (x := (a 0 + a 1 + a 2 + a 3) - I) (n := (u 0 + u 1 + u 2 + u 3) + 1)
      (by rw [sub_im, I_im]; linarith) (by rw [sub_im, I_im]; linarith)
    rw [hsum_shift, hzero, zero_div, zero_mul] at hne_g
    exact hne_g rfl
  have hden_ne : complexPairGammaPos (a 0 + a 1 + a 2 + a 3) (u 0 + u 1 + u 2 + u 3) ≠ 0 :=
    complexPairGammaPos_ne_zero (by linarith) hsum_hi
  rw [deBrangesWilsonRHSPos_eq_six_prod, deBrangesWilsonRHSPos_eq_six_prod,
    deBrangesWilsonRHSPos_eq_six_prod]
  have ha0 : Function.update a 0 (a 0 - I) 0 = a 0 - I ∧
      Function.update a 0 (a 0 - I) 1 = a 1 ∧ Function.update a 0 (a 0 - I) 2 = a 2 ∧
      Function.update a 0 (a 0 - I) 3 = a 3 := by simp
  have hu0 : Function.update u 0 (u 0 + 1) 0 = u 0 + 1 ∧
      Function.update u 0 (u 0 + 1) 1 = u 1 ∧ Function.update u 0 (u 0 + 1) 2 = u 2 ∧
      Function.update u 0 (u 0 + 1) 3 = u 3 := by simp
  have ha1 : Function.update a 1 (a 1 - I) 0 = a 0 ∧
      Function.update a 1 (a 1 - I) 1 = a 1 - I ∧ Function.update a 1 (a 1 - I) 2 = a 2 ∧
      Function.update a 1 (a 1 - I) 3 = a 3 := by simp
  have hu1 : Function.update u 1 (u 1 + 1) 0 = u 0 ∧
      Function.update u 1 (u 1 + 1) 1 = u 1 + 1 ∧ Function.update u 1 (u 1 + 1) 2 = u 2 ∧
      Function.update u 1 (u 1 + 1) 3 = u 3 := by simp
  rw [ha0.1, ha0.2.1, ha0.2.2.1, ha0.2.2.2, hu0.1, hu0.2.1, hu0.2.2.1, hu0.2.2.2,
    ha1.1, ha1.2.1, ha1.2.2.1, ha1.2.2.2, hu1.1, hu1.2.1, hu1.2.2.1, hu1.2.2.2]
  rw [show a 0 - I + a 1 + a 2 + a 3 = (a 0 + a 1 + a 2 + a 3) - I by ring,
    show a 0 + (a 1 - I) + a 2 + a 3 = (a 0 + a 1 + a 2 + a 3) - I by ring,
    show a 0 - I + a 1 = (a 0 + a 1) - I by ring,
    show a 0 - I + a 2 = (a 0 + a 2) - I by ring,
    show a 0 - I + a 3 = (a 0 + a 3) - I by ring,
    show a 0 + (a 1 - I) = (a 0 + a 1) - I by ring,
    show a 1 - I + a 2 = (a 1 + a 2) - I by ring,
    show a 1 - I + a 3 = (a 1 + a 3) - I by ring,
    show u 0 + 1 + u 1 + u 2 + u 3 = (u 0 + u 1 + u 2 + u 3) + 1 by ring,
    show u 0 + (u 1 + 1) + u 2 + u 3 = (u 0 + u 1 + u 2 + u 3) + 1 by ring,
    show u 0 + 1 + u 1 = (u 0 + u 1) + 1 by ring,
    show u 0 + 1 + u 2 = (u 0 + u 2) + 1 by ring,
    show u 0 + 1 + u 3 = (u 0 + u 3) + 1 by ring,
    show u 0 + (u 1 + 1) = (u 0 + u 1) + 1 by ring,
    show u 1 + 1 + u 2 = (u 1 + u 2) + 1 by ring,
    show u 1 + 1 + u 3 = (u 1 + u 3) + 1 by ring,
    hpair_shift 0 1 (by decide), hpair_shift 0 2 (by decide), hpair_shift 0 3 (by decide),
    hpair_shift 1 2 (by decide), hpair_shift 1 3 (by decide), hsum_shift]
  exact shift_sub_algebra hsum_ne hden_ne

/-- Discrete shift step: if the regularized de Branges--Wilson identity holds at the two shifted
parameter tuples `(a₀, u₀)` and `(a₁, u₁)` obtained by shifting index `0` or index `1` by
`(-I, +1)`, and `((u 0 : ℂ) + I * a 0) ^ 2 ≠ ((u 1 : ℂ) + I * a 1) ^ 2`, then it holds at
`(a, u)`. -/
theorem deBrangesWilson_shift_step {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (ha_lo : ∀ i : Fin 4, -(3 / 4 : ℝ) < (a i).im)
    (ha_hi : ∀ i : Fin 4, (a i).im < 0)
    (hbal : -1 < ∑ i : Fin 4, (a i).im)
    (hne : ((u 0 : ℂ) + I * a 0) ^ 2 ≠ ((u 1 : ℂ) + I * a 1) ^ 2)
    (h0 : (∑' y : ℤ, ∫ z : ℝ,
        deBrangesWilsonIntegrandPos (Function.update a 0 (a 0 - I))
          (Function.update u 0 (u 0 + 1)) y (z : ℂ)) =
      deBrangesWilsonRHSPos (Function.update a 0 (a 0 - I))
        (Function.update u 0 (u 0 + 1)))
    (h1 : (∑' y : ℤ, ∫ z : ℝ,
        deBrangesWilsonIntegrandPos (Function.update a 1 (a 1 - I))
          (Function.update u 1 (u 1 + 1)) y (z : ℂ)) =
      deBrangesWilsonRHSPos (Function.update a 1 (a 1 - I))
        (Function.update u 1 (u 1 + 1))) :
    (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ)) =
      deBrangesWilsonRHSPos a u := by
  let a₀ : Fin 4 → ℂ := Function.update a 0 (a 0 - I)
  let u₀ : Fin 4 → ℤ := Function.update u 0 (u 0 + 1)
  let a₁ : Fin 4 → ℂ := Function.update a 1 (a 1 - I)
  let u₁ : Fin 4 → ℤ := Function.update u 1 (u 1 + 1)
  have ha₀_hi : ∀ i : Fin 4, (a₀ i).im < 0 := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp only [a₀, Function.update_self, sub_im, I_im]; linarith [ha_hi 0]
    · simp [a₀, hi, ha_hi i]
  have ha₁_hi : ∀ i : Fin 4, (a₁ i).im < 0 := fun i ↦ by
    by_cases hi : i = 1
    · subst hi; simp only [a₁, Function.update_self, sub_im, I_im]; linarith [ha_hi 1]
    · simp [a₁, hi, ha_hi i]
  have ha₀_bal : -2 < ∑ i : Fin 4, (a₀ i).im := by
    have : ∑ i : Fin 4, (a₀ i).im = (∑ i : Fin 4, (a i).im) - 1 := by
      simp [a₀, Fin.sum_univ_four]; ring
    linarith
  have ha₁_bal : -2 < ∑ i : Fin 4, (a₁ i).im := by
    have : ∑ i : Fin 4, (a₁ i).im = (∑ i : Fin 4, (a i).im) - 1 := by
      simp [a₁, Fin.sum_univ_four]; ring
    linarith
  have hLHS_sub :
      (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a₀ u₀ y (z : ℂ)) -
        (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a₁ u₁ y (z : ℂ)) =
      ((((u 0 : ℂ) + I * a 0) ^ 2 - ((u 1 : ℂ) + I * a 1) ^ 2) / 4) *
        (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ)) := by
    have hs0 :=
      (summable_norm_integral_deBrangesWilsonIntegrandPos (u := u₀) ha₀_hi ha₀_bal).of_norm
    have hs1 :=
      (summable_norm_integral_deBrangesWilsonIntegrandPos (u := u₁) ha₁_hi ha₁_bal).of_norm
    rw [← hs0.tsum_sub hs1, ← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    rw [← integral_sub (integrable_deBrangesWilsonIntegrandPos (u := u₀) ha₀_hi ha₀_bal y)
        (integrable_deBrangesWilsonIntegrandPos (u := u₁) ha₁_hi ha₁_bal y),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [a₀, u₀, a₁, u₁]
    rw [deBrangesWilsonIntegrandPos_shift_update ha_lo ha_hi 0 y z,
      deBrangesWilsonIntegrandPos_shift_update ha_lo ha_hi 1 y z]
    ring
  have hRHS_sub := deBrangesWilsonRHSPos_shift_sub (u := u) ha_hi hbal
  have hcomb :
      ((((u 0 : ℂ) + I * a 0) ^ 2 - ((u 1 : ℂ) + I * a 1) ^ 2) / 4) *
        (∑' y : ℤ, ∫ z : ℝ, deBrangesWilsonIntegrandPos a u y (z : ℂ)) =
      ((((u 0 : ℂ) + I * a 0) ^ 2 - ((u 1 : ℂ) + I * a 1) ^ 2) / 4) *
        deBrangesWilsonRHSPos a u := by
    rw [← hLHS_sub, ← hRHS_sub, h0, h1]
  exact mul_left_cancel₀ (div_ne_zero (sub_ne_zero.mpr hne) (by norm_num)) hcomb

end Complex

end
