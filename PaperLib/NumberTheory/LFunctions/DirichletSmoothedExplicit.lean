module

public import PaperLib.NumberTheory.LFunctions.DirichletLogDeriv
public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.LSeries.Uncompleted
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Box
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.CoefficientBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ExceptionalPole
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Horizontal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.LeftContour
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PoleRemoved
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PowerLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Principal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Repulsion
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ResidueClass
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.SafeHeight
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Taylor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Truncation
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion

/-!
# Riesz-Weighted Explicit Formula and Conditional Quasi-RH Bounds for Dirichlet Characters

Defines the Riesz-mean weighted Chebyshev character sums `weightedPsi` and `weightedTheta`, proves
the Riesz-mean Perron identity for `y ^ s / (s * (s + 1))`, establishes the Riesz-weighted explicit
formula for primitive nonprincipal characters by contour shifting from `Re s = 2` to `Re s = -1/2`,
and deduces `‖weightedTheta x χ‖ ≤ C(σ₀) * x ^ σ₀ * log q` under `ModQuasiRiemannHypothesis q σ₀`.

## Main declarations

* `weightedPsi`, `weightedTheta` (`_def`, `_eq_zero_of_lt_two`, `_zero`, `_one`): Riesz-weighted
  von Mangoldt and prime character sums.
* `norm_weightedPsi_sub_weightedTheta_le`, `exists_norm_weightedPsi_sub_weightedTheta_le_mul_sqrt`,
  `norm_weightedTheta_sub_primitiveCharacter_le`: prime-power (`O(√x)`) and primitive reductions.
* `integral_rieszPerron_eq`, `weightedPsi_eq_vertical_integral`: Riesz Perron & `Re s = 2` integral.
* `exists_weightedPsi_smoothed_explicit_formula`: Riesz-weighted explicit formula.
* `exists_norm_weightedTheta_le_of_modQuasiRiemannHypothesis`: conditional `O_{σ₀}(x^σ₀ log q)`.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction LSeries.notation

namespace DirichletCharacter

/-! ### Section 1: Riesz-weighted Chebyshev character sums and elementary reductions -/

/-- Riesz-weighted von Mangoldt character sum `∑_{n ≤ x} (1 - n / x) * Λ(n) * χ(n)`. -/
noncomputable def weightedPsi {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Iic ⌊x⌋₊, ((1 - (n : ℝ) / x : ℝ) : ℂ) * (Λ n : ℂ) * χ n

/-- Definitional expansion of `DirichletCharacter.weightedPsi`. -/
theorem weightedPsi_def {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) :
    weightedPsi x χ = ∑ n ∈ Finset.Iic ⌊x⌋₊, ((1 - (n : ℝ) / x : ℝ) : ℂ) * (Λ n : ℂ) * χ n := rfl

/-- Riesz-weighted prime character sum `∑_{p ≤ x} (1 - p / x) * χ(p) * log p`. -/
noncomputable def weightedTheta {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
    ((1 - (p : ℝ) / x : ℝ) : ℂ) * χ p * (Real.log p : ℂ)

/-- Definitional expansion of `DirichletCharacter.weightedTheta`. -/
theorem weightedTheta_def {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) :
    weightedTheta x χ = ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
      ((1 - (p : ℝ) / x : ℝ) : ℂ) * χ p * (Real.log p : ℂ) := rfl

/-- `weightedPsi x χ = 0` whenever `x < 2`. -/
theorem weightedPsi_eq_zero_of_lt_two {q : ℕ} {x : ℝ} (hx : x < 2)
    (χ : DirichletCharacter ℂ q) : weightedPsi x χ = 0 := by
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hlt : n < 2 := lt_of_le_of_lt (Finset.mem_Iic.mp hn)
    ((Nat.floor_lt' (by norm_num)).mpr (by exact_mod_cast hx))
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp

/-- `weightedTheta x χ = 0` whenever `x < 2`. -/
theorem weightedTheta_eq_zero_of_lt_two {q : ℕ} {x : ℝ} (hx : x < 2)
    (χ : DirichletCharacter ℂ q) : weightedTheta x χ = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hple, hpr⟩ := Finset.mem_filter.mp hp
  have hfl : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).mpr (by exact_mod_cast hx)
  exact absurd hpr.two_le (by have := lt_of_le_of_lt (Finset.mem_Iic.mp hple) hfl; omega)

/-- `DirichletCharacter.weightedPsi 0 χ = 0`. -/
@[simp] theorem weightedPsi_zero {q : ℕ} (χ : DirichletCharacter ℂ q) : weightedPsi 0 χ = 0 :=
  weightedPsi_eq_zero_of_lt_two zero_lt_two χ

/-- `DirichletCharacter.weightedPsi 1 χ = 0`. -/
@[simp] theorem weightedPsi_one {q : ℕ} (χ : DirichletCharacter ℂ q) : weightedPsi 1 χ = 0 :=
  weightedPsi_eq_zero_of_lt_two one_lt_two χ

/-- `DirichletCharacter.weightedTheta 0 χ = 0`. -/
@[simp] theorem weightedTheta_zero {q : ℕ} (χ : DirichletCharacter ℂ q) : weightedTheta 0 χ = 0 :=
  weightedTheta_eq_zero_of_lt_two zero_lt_two χ

/-- `DirichletCharacter.weightedTheta 1 χ = 0`. -/
@[simp] theorem weightedTheta_one {q : ℕ} (χ : DirichletCharacter ℂ q) : weightedTheta 1 χ = 0 :=
  weightedTheta_eq_zero_of_lt_two one_lt_two χ

private lemma rieszWeight_mem_Icc {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn1 : 1 ≤ n)
    (hnx : n ≤ ⌊x⌋₊) : 0 ≤ 1 - (n : ℝ) / x ∧ 1 - (n : ℝ) / x ≤ 1 := by
  have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnx).trans (Nat.floor_le hx)
  have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast hn1) hn_le_x
  exact ⟨by linarith [(div_le_one hx_pos).mpr hn_le_x],
    by linarith [div_nonneg (Nat.cast_nonneg n) hx_pos.le]⟩

/-- Removing higher prime powers from `weightedPsi x χ` incurs error at most
`Chebyshev.psi x - Chebyshev.theta x`. -/
theorem norm_weightedPsi_sub_weightedTheta_le {q : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (χ : DirichletCharacter ℂ q) :
    ‖weightedPsi x χ - weightedTheta x χ‖ ≤ Chebyshev.psi x - Chebyshev.theta x := by
  rw [weightedPsi_def, weightedTheta_def, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  have hsplit :
      (∑ n ∈ Finset.Iic ⌊x⌋₊, ((1 - (n : ℝ) / x : ℝ) : ℂ) * (Λ n : ℂ) * χ n) -
      (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
        ((1 - (p : ℝ) / x : ℝ) : ℂ) * χ p * (Real.log p : ℂ)) =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n ↦ ¬n.Prime),
        ((1 - (n : ℝ) / x : ℝ) : ℂ) * (Λ n : ℂ) * χ n := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    have hsub : ∑ n ∈ Finset.Iic ⌊x⌋₊,
        (((1 - (n : ℝ) / x : ℝ) : ℂ) * (Λ n : ℂ) * χ n -
          if n.Prime then ((1 - (n : ℝ) / x : ℝ) : ℂ) * χ n * (Real.log n : ℂ) else 0) =
        ∑ n ∈ Finset.Iic ⌊x⌋₊,
          if ¬n.Prime then ((1 - (n : ℝ) / x : ℝ) : ℂ) * (Λ n : ℂ) * χ n else 0 :=
      Finset.sum_congr rfl fun n _ ↦ by
        by_cases hp : n.Prime
        · simp only [hp, ↓reduceIte, not_true_eq_false,
            ArithmeticFunction.vonMangoldt_apply_prime hp]; ring
        · simp [hp]
    rw [hsub, show Finset.Iic ⌊x⌋₊ = insert 0 (Finset.Ioc 0 ⌊x⌋₊) by
        ext n; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Ioc]; omega,
      Finset.sum_insert (by simp)]
    simp [ArithmeticFunction.map_zero]
  rw [hsplit]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  obtain ⟨hnIoc, _⟩ := Finset.mem_filter.mp hn
  obtain ⟨hw0, hw1⟩ :=
    rieszWeight_mem_Icc hx (Finset.mem_Ioc.mp hnIoc).1 (Finset.mem_Ioc.mp hnIoc).2
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc (1 - (n : ℝ) / x) * Λ n * ‖χ n‖ ≤ 1 * Λ n * 1 := by gcongr; exact χ.norm_le_one _
    _ = Λ n := by ring

/-- Removing higher prime powers from `weightedPsi x χ` incurs error `O(√x)` uniformly in `q`,
`χ`, and `x ≥ 0`. -/
theorem exists_norm_weightedPsi_sub_weightedTheta_le_mul_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}, 0 ≤ x →
      ‖weightedPsi x χ - weightedTheta x χ‖ ≤ C * Real.sqrt x := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  exact ⟨max C 1, by positivity, fun {q} χ {x} hx ↦
    (norm_weightedPsi_sub_weightedTheta_le hx χ).trans
      ((hC x).trans (by gcongr; exact le_max_left _ _))⟩

/-- Replacing `χ` modulo `q` by `χ.primitiveCharacter` changes `weightedTheta x χ` by at most
`Real.log q`. -/
theorem norm_weightedTheta_sub_primitiveCharacter_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    ‖weightedTheta x χ - weightedTheta x χ.primitiveCharacter‖ ≤ Real.log q := by
  rw [weightedTheta_def, weightedTheta_def, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun p hp ↦ show _ = if p ∣ q then
        -((1 - (p : ℝ) / x : ℝ) : ℂ) * χ.primitiveCharacter p * (Real.log p : ℂ) else 0 by
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      by_cases hpdvd : p ∣ q
      · have hχp : χ p = 0 :=
          MulChar.map_nonunit _ fun hu ↦ (ZMod.isUnit_prime_iff_not_dvd hpr).mp hu hpdvd
        simp only [hpdvd, ↓reduceIte, hχp]; ring
      · have hprim := χ.primitiveCharacter_apply_of_isCoprime
          (Nat.isCoprime_iff_coprime.mpr (hpr.coprime_iff_not_dvd.mpr hpdvd))
        simp only [Int.cast_natCast] at hprim; simp only [hpdvd, ↓reduceIte, hprim, sub_self],
    ← Finset.sum_filter]
  have hsub : ((Finset.Iic ⌊x⌋₊).filter Nat.Prime).filter (fun p ↦ p ∣ q) ⊆ q.primeFactors :=
    fun p hp ↦ Nat.mem_primeFactors.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2,
        NeZero.ne q⟩
  calc _ ≤ ∑ p ∈ ((Finset.Iic ⌊x⌋₊).filter Nat.Prime).filter (fun p ↦ p ∣ q), Real.log p :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ by
          obtain ⟨hple, hpr⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          obtain ⟨hw0, hw1⟩ := rieszWeight_mem_Icc hx hpr.one_le (Finset.mem_Iic.mp hple)
          have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogp]
          calc (1 - (p : ℝ) / x) * ‖χ.primitiveCharacter p‖ * Real.log p
              ≤ 1 * 1 * Real.log p := by gcongr; exact χ.primitiveCharacter.norm_le_one _
            _ = Real.log p := by ring)
    _ ≤ ∑ p ∈ q.primeFactors, Real.log p := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        exact fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ Real.log q := Real.log_le_log
        (by exact_mod_cast Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos)
        (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q))

/-! ### Section 2: Shared analytic/contour helpers and Riesz-mean Perron identity -/

private lemma log_four_mul_le_three_log {q : ℕ} (hq : 3 ≤ q) :
    Real.log ((q : ℝ) * 4) ≤ 3 * Real.log q := by
  have hqr : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  exact (Real.log_le_log (by positivity) (by nlinarith : (q : ℝ) * 4 ≤ (q : ℝ) ^ (3 : ℕ))).trans_eq
    (by rw [Real.log_pow]; ring)

private lemma log_add_four_le_four_rpow {t : ℝ} (ht : 1 ≤ t) :
    Real.log (t + 4) ≤ 4 * t ^ (1 / 2 : ℝ) := by
  have ht_pos : 0 < t := by linarith
  have hlog5 : Real.log 5 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num),
      show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    nlinarith [Real.exp_one_gt_d9]
  have hrt : 1 ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have hlt := Real.log_le_rpow_div ht_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
  calc Real.log (t + 4) ≤ Real.log (5 * t) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 5 + Real.log t := Real.log_mul (by norm_num) ht_pos.ne'
    _ ≤ 4 * t ^ (1 / 2 : ℝ) := by linarith

private lemma summable_vonMangoldt_div_sq :
    Summable (fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ)) :=
  (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)).norm.congr
    fun n ↦ by
      rw [LSeries.norm_term_eq]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [ArithmeticFunction.map_zero]
      · simp [hn, Complex.norm_real, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private lemma windingNumber_rectBoundary_of_mem_Ioo {a b T₁ T₂ : ℝ} {s : ℂ}
    (ha : a < s.re) (hb : s.re < b) (h1 : T₁ < s.im) (h2 : s.im < T₂) :
    TauCeti.Contour.windingNumber
      (Complex.rectBoundary ((a : ℂ) + (T₁ : ℂ) * I) ((b : ℂ) + (T₂ : ℂ) * I)) 0 4 s = 1 :=
  TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
    rw [Complex.mem_reProdIm]; simp [ha, hb, h1, h2])

private lemma rect_contour_eq_sum_residues {F : ℂ → ℂ} {S : Finset ℂ}
    (a b T₁ T₂ d : ℝ) (hab : a ≤ b) (hT : T₁ ≤ T₂) (hd : 0 < d)
    (hdiff : DifferentiableOn ℂ F
      ((Set.Ioo (a - d) (b + 1) ×ℂ Set.Ioo (T₁ - 1) (T₂ + 1)) \ (S : Set ℂ)))
    (hfront : ∀ s ∈ S,
      ¬(((a ≤ s.re ∧ s.re ≤ b) ∧ (s.im = T₁ ∨ s.im = T₂)) ∨
        ((s.re = a ∨ s.re = b) ∧ (T₁ ≤ s.im ∧ s.im ≤ T₂)))) :
    (∫ σ in a..b, F ((σ : ℂ) + (T₁ : ℂ) * I)) - (∫ σ in a..b, F ((σ : ℂ) + (T₂ : ℂ) * I)) +
    I * (∫ t in T₁..T₂, F ((b : ℂ) + (t : ℂ) * I)) -
    I * (∫ t in T₁..T₂, F ((a : ℂ) + (t : ℂ) * I)) =
      2 * (π : ℂ) * I * ∑ s ∈ S,
        TauCeti.Contour.windingNumber
          (Complex.rectBoundary ((a : ℂ) + (T₁ : ℂ) * I) ((b : ℂ) + (T₂ : ℂ) * I)) 0 4 s *
          TauCeti.Contour.residue F s := by
  set z_bl : ℂ := (a : ℂ) + (T₁ : ℂ) * I
  set w_tr : ℂ := (b : ℂ) + (T₂ : ℂ) * I
  have hre : z_bl.re = a ∧ w_tr.re = b ∧ z_bl.im = T₁ ∧ w_tr.im = T₂ := by simp [z_bl, w_tr]
  have hRect : Complex.Rectangle z_bl w_tr ⊆
      Set.Ioo (a - d) (b + 1) ×ℂ Set.Ioo (T₁ - 1) (T₂ + 1) := by
    intro s hs
    rw [Complex.Rectangle, Complex.mem_reProdIm, hre.1, hre.2.1, hre.2.2.1, hre.2.2.2,
      Set.uIcc_of_le hab, Set.uIcc_of_le hT] at hs
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  have hfr_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S : Set ℂ) := by
    intro s hs hmem
    rw [Complex.frontier_rectangle, hre.1, hre.2.1, hre.2.2.1, hre.2.2.2,
      Set.uIcc_of_le hab, Set.uIcc_of_le hT] at hs
    exact hfront s (Finset.mem_coe.mp hmem)
      (by simpa [Complex.mem_reProdIm, Set.mem_Icc] using hs)
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hdiff
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfr_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect)
  have hcont : ContinuousOn F (frontier (Complex.Rectangle z_bl w_tr)) :=
    hdiff.continuousOn.mono fun s hs ↦
      ⟨hRect ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfr_off s hs⟩
  rw [Complex.integral_rectBoundary hcont, hre.1, hre.2.1, hre.2.2.1, hre.2.2.2] at hres
  simpa only [smul_eq_mul] using hres

private lemma norm_sub_of_rect_eq {a b c d r : ℂ}
    (h : a - b + I * c - I * d = 2 * (π : ℂ) * I * r) :
    ‖c - ((2 * π : ℝ) : ℂ) * r‖ ≤ ‖b‖ + ‖a‖ + ‖d‖ := by
  have h1 : I * (c - ((2 * π : ℝ) : ℂ) * r) = b - a + I * d := by push_cast; linear_combination h
  calc ‖c - ((2 * π : ℝ) : ℂ) * r‖ = ‖I * (c - ((2 * π : ℝ) : ℂ) * r)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ = ‖b - a + I * d‖ := by rw [h1]
    _ ≤ ‖b - a‖ + ‖I * d‖ := norm_add_le _ _
    _ ≤ (‖b‖ + ‖a‖) + ‖d‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]; exact add_le_add (norm_sub_le b a) le_rfl

private lemma norm_rieszKernel_le {y c : ℝ} (hy : 0 < y) (hc : 0 < c) (t : ℝ) :
    ‖(y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
      (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))‖ ≤
      y ^ c / (c ^ 2 + t ^ 2) := by
  set s : ℂ := (c : ℂ) + (t : ℂ) * I
  have hs_sq : ‖s‖ ^ 2 = c ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
  have hs1_sq : ‖s + 1‖ ^ 2 = (c + 1) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
  have hle : ‖s‖ ≤ ‖s + 1‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hs_sq, hs1_sq]; nlinarith)
  have hden : c ^ 2 + t ^ 2 ≤ ‖s * (s + 1)‖ := by
    rw [norm_mul, ← hs_sq, sq]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg s)
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, show s.re = c by simp [s]]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le c) (by positivity) hden

private lemma integrable_rieszKernel {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    Integrable (fun t : ℝ ↦
      (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
        (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
  have hmaj : Integrable (fun t : ℝ ↦ y ^ c / (c ^ 2 + t ^ 2)) :=
    ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')).const_mul
      (y ^ c / c ^ 2)).congr (Filter.Eventually.of_forall fun t ↦ by
        have hpos : c ^ 2 + t ^ 2 ≠ 0 := by positivity
        field_simp [hc.ne', pow_ne_zero 2 hc.ne', hpos])
  refine hmaj.mono' ?_ (Filter.Eventually.of_forall fun t ↦ norm_rieszKernel_le hy hc t)
  have hline : Continuous (fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * I) := by fun_prop
  exact ((hline.const_cpow (Or.inl (ofReal_ne_zero.mpr hy.ne'))).div
    (hline.mul (hline.add continuous_const)) fun t ↦ mul_ne_zero
      (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
      (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)).aestronglyMeasurable

private lemma integral_rieszPerron_eq_zero_of_le_one {y c : ℝ} (hy : 0 < y) (hy1 : y ≤ 1)
    (hc : 0 < c) :
    ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
      (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) = 0 := by
  set K : ℂ → ℂ := fun s ↦ (y : ℂ) ^ s / (s * (s + 1))
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral (integrable_rieszKernel hy hc) tendsto_neg_atTop_atBot
      tendsto_id)
    (squeeze_zero_norm' (a := fun R : ℝ ↦ 4 / R) ?_
      (by simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (4 : ℝ)))
  filter_upwards [eventually_ge_atTop (max 2 (c + 1))] with R hR
  obtain ⟨hR2, hRc⟩ := max_le_iff.mp hR
  have hRpos : 0 < R := by linarith
  have hrect := rect_contour_eq_sum_residues (F := K) (S := ∅) c R (-R) R (c / 2)
    (by linarith) (by linarith) (by linarith)
    (fun s hs ↦ ((Differentiable.const_cpow differentiable_id
      (Or.inl (ofReal_ne_zero.mpr hy.ne'))) s |>.div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero
        (fun h ↦ by have := hs.1.1.1; rw [h, zero_re] at this; linarith)
        (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith [hs.1.1.1]))
      ).differentiableWithinAt)
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
  rw [Finset.sum_empty, mul_zero] at hrect
  have hnorm_K : ∀ s : ℂ, 0 ≤ s.re → R ≤ ‖s‖ → R ≤ ‖s + 1‖ → ‖K s‖ ≤ 1 / R ^ 2 :=
    fun s hsre hns hns1 ↦ by
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
      exact div_le_div₀ zero_le_one (Real.rpow_le_one hy.le hy1 hsre) (by positivity) (by nlinarith)
  have hhor : ∀ u : ℝ, |u| = R → ‖∫ σ in c..R, K ((σ : ℂ) + (u : ℂ) * I)‖ ≤ 1 / R := fun u hu ↦
    calc _ ≤ (1 / R ^ 2) * |R - c| := intervalIntegral.norm_integral_le_of_norm_le_const
            fun σ hσ ↦ by
              rw [Set.uIoc_of_le (by linarith)] at hσ
              exact hnorm_K _ (by simp; linarith [hσ.1])
                (by simpa [hu] using Complex.abs_im_le_norm ((σ : ℂ) + (u : ℂ) * I))
                (by simpa [hu] using Complex.abs_im_le_norm ((σ : ℂ) + (u : ℂ) * I + 1))
      _ ≤ (1 / R ^ 2) * R := by rw [abs_of_nonneg (by linarith)]; gcongr; linarith
      _ = 1 / R := by field_simp [hRpos.ne']
  have hright : ‖∫ t in (-R)..R, K ((R : ℂ) + (t : ℂ) * I)‖ ≤ 2 / R :=
    calc _ ≤ (1 / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const
            fun t _ ↦ hnorm_K _ (by simp; linarith)
              (by simpa [abs_of_pos hRpos] using Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * I))
              (by have h := Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * I + 1)
                  rw [show ((R : ℂ) + (t : ℂ) * I + 1).re = R + 1 by simp,
                    abs_of_pos (by linarith)] at h; linarith)
      _ = (1 / R ^ 2) * (2 * R) := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
      _ = 2 / R := by field_simp [hRpos.ne']
  have hbd := norm_sub_of_rect_eq
    (a := ∫ σ in c..R, K ((σ : ℂ) + (R : ℂ) * I))
    (b := ∫ σ in c..R, K ((σ : ℂ) + ((-R : ℝ) : ℂ) * I))
    (c := ∫ t in (-R)..R, K ((c : ℂ) + (t : ℂ) * I))
    (d := ∫ t in (-R)..R, K ((R : ℂ) + (t : ℂ) * I)) (r := 0) (by linear_combination -hrect)
  rw [mul_zero, sub_zero] at hbd; dsimp only [id_eq]
  exact hbd.trans <| (add_le_add (add_le_add (hhor (-R) (by rw [abs_neg, abs_of_pos hRpos]))
    (hhor R (abs_of_pos hRpos))) hright).trans_eq (by ring)

private lemma integral_rieszPerron_eq_of_one_lt {y c : ℝ} (hy1 : 1 < y) (hc : 0 < c) :
    ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
      (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)) =
      (2 * π : ℝ) * ((1 - y⁻¹ : ℝ) : ℂ) := by
  have hy : 0 < y := by linarith
  set K : ℂ → ℂ := fun s ↦ (y : ℂ) ^ s / (s * (s + 1))
  have hpow_diff : Differentiable ℂ (fun z : ℂ ↦ (y : ℂ) ^ z) :=
    Differentiable.const_cpow differentiable_id (Or.inl (ofReal_ne_zero.mpr hy.ne'))
  have hK_mero : ∀ s : ℂ, MeromorphicAt K s := fun s ↦
    (hpow_diff.analyticAt s).meromorphicAt.div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)).meromorphicAt
  have hres0 : TauCeti.Contour.residue K 0 = 1 := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hK_mero 0) ?_
    have hcont : ContinuousAt (fun z : ℂ ↦ (y : ℂ) ^ z / (z + 1)) 0 :=
      hpow_diff.continuous.continuousAt.div (continuousAt_id.add continuousAt_const) (by norm_num)
    refine (show Tendsto (fun z : ℂ ↦ (y : ℂ) ^ z / (z + 1)) (𝓝[≠] 0) (𝓝 1) by
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun z (hz : z ≠ 0) ↦ by
        simp only [K, sub_zero]; field_simp [hz])
  have hresm1 : TauCeti.Contour.residue K (-1) = -((y⁻¹ : ℝ) : ℂ) := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hK_mero (-1)) ?_
    have hcont : ContinuousAt (fun z : ℂ ↦ (y : ℂ) ^ z / z) (-1) :=
      hpow_diff.continuous.continuousAt.div continuousAt_id (by norm_num)
    have hlim : Tendsto (fun z : ℂ ↦ (y : ℂ) ^ z / z) (𝓝[≠] (-1)) (𝓝 (-((y⁻¹ : ℝ) : ℂ))) := by
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-1 : ℂ)}ᶜ))
      rwa [show (y : ℂ) ^ (-1 : ℂ) / (-1 : ℂ) = -((y⁻¹ : ℝ) : ℂ) by
        rw [Complex.cpow_neg_one, div_neg, div_one, Complex.ofReal_inv]] at h
    refine hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun z (hz : z ≠ -1) ↦ ?_)
    have hz1 : z + 1 ≠ 0 := fun h ↦ hz (by linear_combination h)
    simp only [K, show z - (-1 : ℂ) = z + 1 by ring]; field_simp [hz1]
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral (integrable_rieszKernel hy hc) tendsto_neg_atTop_atBot
      tendsto_id)
    (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (g := fun R : ℝ ↦ (2 * y ^ c * (c + 1) + 4) / R)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [div_eq_mul_inv, mul_zero] using
        tendsto_inv_atTop_zero.const_mul (2 * y ^ c * (c + 1) + 4))))
  filter_upwards [eventually_ge_atTop (max 2 (c + 1))] with R hR
  obtain ⟨hR2, hRc⟩ := max_le_iff.mp hR
  have hRpos : 0 < R := by linarith
  set S : Finset ℂ := {0, -1}
  have hrect := rect_contour_eq_sum_residues (F := K) (S := S) (-R) c (-R) R 1
    (by linarith) (by linarith) one_pos
    (fun s hs ↦ ((hpow_diff s).div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero
        (fun h ↦ hs.2 (by simp [S, h]))
        (fun h ↦ hs.2 (by
          have hsm : s = -1 := by dsimp at h; linear_combination h
          simp [S, hsm])))).differentiableWithinAt)
    (fun s hs ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · simp only [zero_re, zero_im]; rintro (⟨_, h | h⟩ | ⟨h | h, _⟩) <;> linarith
      · simp only [neg_re, one_re, neg_im, one_im, neg_zero]
        rintro (⟨_, h | h⟩ | ⟨h | h, _⟩) <;> linarith)
  rw [Finset.sum_pair (by norm_num : (0 : ℂ) ≠ -1),
    windingNumber_rectBoundary_of_mem_Ioo (by simp; linarith) (by simp [hc]) (by simp; linarith)
      (by simp [hRpos]),
    windingNumber_rectBoundary_of_mem_Ioo (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp [hRpos]),
    one_mul, one_mul, hres0, hresm1,
    show (1 : ℂ) + -((y⁻¹ : ℝ) : ℂ) = ((1 - y⁻¹ : ℝ) : ℂ) by push_cast; ring] at hrect
  have hhor : ∀ u : ℝ, |u| = R →
      ‖∫ σ in (-R)..c, K ((σ : ℂ) + (u : ℂ) * I)‖ ≤ y ^ c * (c + 1) / R := fun u hu ↦
    calc _ ≤ (y ^ c / R ^ 2) * |c - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const
            fun σ hσ ↦ by
              rw [Set.uIoc_of_le (by linarith)] at hσ
              have hns : R ≤ ‖(σ : ℂ) + (u : ℂ) * I‖ := by
                simpa [hu] using Complex.abs_im_le_norm ((σ : ℂ) + (u : ℂ) * I)
              have hns1 : R ≤ ‖(σ : ℂ) + (u : ℂ) * I + 1‖ := by
                simpa [hu] using Complex.abs_im_le_norm ((σ : ℂ) + (u : ℂ) * I + 1)
              rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
              exact div_le_div₀ (Real.rpow_nonneg hy.le c)
                (by simpa using Real.rpow_le_rpow_of_exponent_le hy1.le hσ.2)
                (by positivity) (by nlinarith)
      _ ≤ (y ^ c / R ^ 2) * ((c + 1) * R) := by
          rw [sub_neg_eq_add, abs_of_pos (by linarith)]; gcongr; nlinarith
      _ = y ^ c * (c + 1) / R := by field_simp [hRpos.ne']
  have hleft : ‖∫ t in (-R)..R, K (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 4 / R :=
    calc _ ≤ (2 / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const
            fun t _ ↦ by
              have hns : R ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * I‖ := by
                simpa [abs_of_pos hRpos] using Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (t : ℂ) * I)
              have hns1 : R / 2 ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * I + 1‖ := by
                have h := Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (t : ℂ) * I + 1)
                rw [show (((-R : ℝ) : ℂ) + (t : ℂ) * I + 1).re = -R + 1 by simp,
                  abs_of_neg (by linarith)] at h; linarith
              rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
              calc _ ≤ 1 / (R * (R / 2)) := div_le_div₀ zero_le_one
                    (by simpa using Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith))
                    (by positivity) (by nlinarith)
                _ = 2 / R ^ 2 := by field_simp [hRpos.ne']
      _ = (2 / R ^ 2) * (2 * R) := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
      _ = 4 / R := by field_simp [hRpos.ne']; norm_num
  exact (norm_sub_of_rect_eq hrect).trans <| (add_le_add (add_le_add (hhor R (abs_of_pos hRpos))
    (hhor (-R) (by rw [abs_neg, abs_of_pos hRpos]))) hleft).trans_eq (by ring)

/-- **Riesz-mean Perron identity**: for all `y > 0` and `c > 0`,
`(2π)⁻¹ ∫_{-∞}^∞ y^{c+it} / ((c+it)(c+1+it)) dt = 1 - y⁻¹` if `1 ≤ y`, and `0` if `y < 1`. -/
theorem integral_rieszPerron_eq {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    ((2 * π : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
        (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) =
      if 1 ≤ y then ((1 - y⁻¹ : ℝ) : ℂ) else 0 := by
  rcases lt_or_ge 1 y with hy1 | hy1
  · rw [ite_eq_left hy1.le, integral_rieszPerron_eq_of_one_lt hy1 hc, ← mul_assoc,
      inv_mul_cancel₀ (ofReal_ne_zero.mpr (by positivity)), one_mul]
  · rw [integral_rieszPerron_eq_zero_of_le_one hy hy1 hc, mul_zero]
    by_cases h1 : 1 ≤ y
    · simp [le_antisymm hy1 h1]
    · simp [h1]

/-! ### Section 3: Vertical-line integral representation on `Re s = 2` -/

private lemma norm_LSeries_term_twist_vonMangoldt_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) :
    ‖LSeries.term (↗χ * ↗Λ) ((2 : ℂ) + (t : ℂ) * I) n‖ ≤ (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · simp only [hn, ↓reduceIte, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      show ((2 : ℂ) + (t : ℂ) * I).re = 2 by simp]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg) (by positivity)).trans_eq (by ring)

/-- **Vertical-line integral representation of `weightedPsi x χ`** on `Re s = 2`. -/
theorem weightedPsi_eq_vertical_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 0 < x) :
    weightedPsi x χ =
      ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (-logDeriv χ.LFunction ((2 : ℂ) + (t : ℂ) * I)) *
          ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))) := by
  set s : ℝ → ℂ := fun t ↦ (2 : ℂ) + (t : ℂ) * I
  set F : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term (↗χ * ↗Λ) (s t) n * ((x : ℂ) ^ (s t) / (s t * (s t + 1)))
  have hterm_eq : ∀ (n : ℕ) (hn : n ≠ 0) (t : ℝ),
      F n t = (χ n * (Λ n : ℂ)) * (((x / (n : ℝ) : ℝ) : ℂ) ^ (s t) / (s t * (s t + 1))) := by
    intro n hn t
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hxn_pos : 0 < x / (n : ℝ) := div_pos hx hn_pos
    have hdiv : (x : ℂ) ^ (s t) / (n : ℂ) ^ (s t) = ((x / (n : ℝ) : ℝ) : ℂ) ^ (s t) := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hxn_pos.ne'), ← Complex.exp_sub,
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hn_pos.le,
        ← Complex.ofReal_log hxn_pos.le, Real.log_div hx.ne' hn_pos.ne']
      congr 1; push_cast; ring
    simp only [F, LSeries.term_of_ne_zero hn, Pi.mul_apply]
    calc χ n * (Λ n : ℂ) / (n : ℂ) ^ (s t) * ((x : ℂ) ^ (s t) / (s t * (s t + 1)))
        = (χ n * (Λ n : ℂ)) * (((x : ℂ) ^ (s t) / (n : ℂ) ^ (s t)) / (s t * (s t + 1))) := by ring
      _ = _ := by rw [hdiv]
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term_zero]
    · rw [show F n = fun t ↦ (χ n * (Λ n : ℂ)) *
          (((x / (n : ℝ) : ℝ) : ℂ) ^ (s t) / (s t * (s t + 1))) from funext (hterm_eq n hn)]
      exact ((integrable_rieszKernel (div_pos hx (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
        (by norm_num : (0 : ℝ) < 2)).congr (Filter.Eventually.of_forall fun t ↦ by
          simp only [s, Complex.ofReal_ofNat])).const_mul _
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
      calc ∫ t : ℝ, ‖F n t‖
          ≤ ∫ t : ℝ, ((Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ)) * (x ^ 2 * (1 + t ^ 2)⁻¹) :=
            integral_mono (hF_int n).norm
              ((integrable_inv_one_add_sq.const_mul (x ^ 2)).const_mul _) fun t ↦ by
                have hker : ‖(x : ℂ) ^ (s t) / (s t * (s t + 1))‖ ≤ x ^ 2 * (1 + t ^ 2)⁻¹ := by
                  have h := norm_rieszKernel_le hx (by norm_num : (0 : ℝ) < 2) t
                  rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at h
                  exact h.trans <| (by gcongr; nlinarith :
                    x ^ (2 : ℝ) / ((2 : ℝ) ^ 2 + t ^ 2) ≤ x ^ (2 : ℝ) / (1 + t ^ 2)).trans_eq
                    (by rw [Real.rpow_two, div_eq_mul_inv])
                rw [norm_mul]
                exact mul_le_mul (norm_LSeries_term_twist_vonMangoldt_le χ t n) hker
                  (norm_nonneg _) (by positivity)
        _ = ((Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ)) * (x ^ 2 * π) := by
            rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq])
      (summable_vonMangoldt_div_sq.mul_right (x ^ 2 * π))
  simp_rw [show ∀ t : ℝ, (-logDeriv χ.LFunction ((2 : ℂ) + (t : ℂ) * I)) *
      ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) /
        (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))) = ∑' n : ℕ, F n t from
    fun t ↦ by
      rw [χ.logDeriv_LFunction_eq_neg_LSeries (by simp), neg_neg, LSeries, ← tsum_mul_right]]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  have hval : ∀ n : ℕ, ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, F n t) =
      if n ∈ Finset.Iic ⌊x⌋₊ then ((1 - (n : ℝ) / x : ℝ) : ℂ) * (Λ n : ℂ) * χ n else 0 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term_zero, ArithmeticFunction.map_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp_rw [hterm_eq n hn]; rw [MeasureTheory.integral_const_mul]
      rw [show ((2 * π : ℝ) : ℂ)⁻¹ * ((χ n * (Λ n : ℂ)) *
            ∫ t : ℝ, ((x / (n : ℝ) : ℝ) : ℂ) ^ (s t) / (s t * (s t + 1))) =
          (χ n * (Λ n : ℂ)) * (((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
            ((x / (n : ℝ) : ℝ) : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * I) /
              ((((2 : ℝ) : ℂ) + (t : ℂ) * I) * (((2 : ℝ) : ℂ) + (t : ℂ) * I + 1))) by
        simp only [s, Complex.ofReal_ofNat]; ring,
        integral_rieszPerron_eq (div_pos hx hn_pos) (by norm_num)]
      have hiff : 1 ≤ x / (n : ℝ) ↔ n ∈ Finset.Iic ⌊x⌋₊ := by
        rw [one_le_div hn_pos, Finset.mem_Iic, Nat.le_floor_iff hx.le]
      by_cases hmem : n ∈ Finset.Iic ⌊x⌋₊
      · rw [ite_eq_left (hiff.mpr hmem), ite_eq_left hmem, inv_div]; ring
      · rw [ite_eq_right (mt hiff.mp hmem), ite_eq_right hmem, mul_zero]
  simp_rw [hval]
  rw [tsum_eq_sum (s := Finset.Iic ⌊x⌋₊) (fun n hn ↦ ite_eq_right hn), weightedPsi_def]
  exact (Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn).symm

/-! ### Section 4: Residues of the smoothed explicit-formula integrand -/

private lemma meromorphicAt_smoothedIntegrand {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ -logDeriv χ.LFunction z * ((x : ℂ) ^ z / (z * (z + 1)))) s := by
  have hmL : MeromorphicAt χ.LFunction s := (analyticAt_LFunction_of_ne_one hne s).meromorphicAt
  have hmLD : MeromorphicAt (logDeriv χ.LFunction) s := by
    rw [show logDeriv χ.LFunction = fun z ↦ deriv χ.LFunction z / χ.LFunction z by
      ext z; exact logDeriv_apply _ z]
    exact hmL.deriv.div hmL
  exact hmLD.neg.mul (((Differentiable.const_cpow differentiable_id
    (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s).meromorphicAt.div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)).meromorphicAt)

private lemma residue_smoothedIntegrand_of_ne_zero_neg_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρm1 : ρ ≠ -1) :
    TauCeti.Contour.residue
      (fun z : ℂ ↦ -logDeriv χ.LFunction z * ((x : ℂ) ^ z / (z * (z + 1)))) ρ =
      -(dirichletZeroOrder χ ρ : ℂ) * (x : ℂ) ^ ρ / (ρ * (ρ + 1)) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_smoothedIntegrand hne hx ρ) ?_
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (analyticAt_LFunction_of_ne_one hne ρ).meromorphicAt (meromorphicOrderAt_LFunction_eq hne ρ)
  have hlogg_an := AnalyticAt.logDeriv hg_an hg_ne
  have hρ1 : ρ + 1 ≠ 0 := fun h ↦ hρm1 (by linear_combination h)
  have hf_cont : ContinuousAt
      (fun z : ℂ ↦ (-((dirichletZeroOrder χ ρ : ℂ) + (z - ρ) * logDeriv g z)) *
        ((x : ℂ) ^ z / (z * (z + 1)))) ρ :=
    (continuousAt_const.add
      ((continuousAt_id.sub continuousAt_const).mul hlogg_an.continuousAt)).neg.mul
      (((Differentiable.const_cpow differentiable_id
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div
        (continuousAt_id.mul (continuousAt_id.add continuousAt_const)) (mul_ne_zero hρ0 hρ1))
  have hlim : Tendsto
      (fun z : ℂ ↦ (-((dirichletZeroOrder χ ρ : ℂ) + (z - ρ) * logDeriv g z)) *
        ((x : ℂ) ^ z / (z * (z + 1))))
      (𝓝[≠] ρ) (𝓝 (-(dirichletZeroOrder χ ρ : ℂ) * (x : ℂ) ^ ρ / (ρ * (ρ + 1)))) := by
    have h := hf_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {ρ}ᶜ))
    rwa [show (-((dirichletZeroOrder χ ρ : ℂ) + (ρ - ρ) * logDeriv g ρ)) *
        ((x : ℂ) ^ ρ / (ρ * (ρ + 1))) =
        -(dirichletZeroOrder χ ρ : ℂ) * (x : ℂ) ^ ρ / (ρ * (ρ + 1)) by ring] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  rw [show logDeriv χ.LFunction z = (dirichletZeroOrder χ ρ : ℂ) * (z - ρ)⁻¹ + logDeriv g z by
    simpa only [Int.cast_natCast] using hgz]
  field_simp [sub_ne_zero.mpr hzρ]

/-- Uniform bound on the residue at `s = 0` of the smoothed integrand for both even (double pole)
and odd (simple pole) primitive nonprincipal characters `χ`. -/
private lemma exists_norm_residue_smoothedIntegrand_zero_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ x : ℝ, 2 ≤ x →
        ‖TauCeti.Contour.residue
          (fun z : ℂ ↦ -logDeriv χ.LFunction z * ((x : ℂ) ^ z / (z * (z + 1)))) 0‖ ≤
          Real.log x + C * Real.log q +
            ∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ := by
  obtain ⟨C_triv, hC_triv, hpf_triv⟩ := exists_norm_logDeriv_LFunction_sub_sum_trivial_le
  obtain ⟨C_dist, hC_dist, hpf_dist⟩ :=
    exists_norm_logDeriv_LFunction_sub_sum_le_of_dist (by norm_num : (0 : ℝ) < 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₀ : ℝ := max (3 * C_dist) (3 * C_triv + 1 / Real.log 2)
  refine ⟨C₀, by positivity, fun {q} _ χ hχ hne x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hlogq_ge : Real.log 2 ≤ Real.log q :=
    Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ q))
  have hlogq_nn : 0 ≤ Real.log q := hlog2.le.trans hlogq_ge
  have hlog4q := log_four_mul_le_three_log hq3
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log q := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogq_ge
  set B : Finset ℂ := dirichletZeroFinset χ (-1) 1
  have hsum_norm : ‖∑ ρ ∈ B, (dirichletZeroOrder χ ρ : ℂ) / ((0 : ℂ) - ρ)‖ ≤
      ∑ ρ ∈ B, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ ↦ by
      rw [zero_sub, norm_div, norm_neg, Complex.norm_natCast])
  rcases χ.even_or_odd with he | ho
  · have hord0 : meromorphicOrderAt χ.LFunction 0 = ((1 : ℤ) : WithTop ℤ) := by
      rw [meromorphicOrderAt_LFunction_eq hne 0, dirichletZeroOrder_zero_of_even hχ hne he]; rfl
    obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
      (analyticAt_LFunction_of_ne_one hne 0).meromorphicAt hord0
    have hlogg_an := AnalyticAt.logDeriv hg_an hg_ne
    set h₁ : ℂ → ℂ := fun z ↦ -((x : ℂ) ^ z / (z + 1))
    set h₂ : ℂ → ℂ := fun z ↦ -(logDeriv g z * (x : ℂ) ^ z / (z + 1))
    have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) 0 :=
      (Differentiable.const_cpow differentiable_id
        (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).analyticAt 0
    have h1_an : AnalyticAt ℂ h₁ 0 :=
      (hpow_an.div (analyticAt_id.add analyticAt_const) (by norm_num)).neg
    have h2_an : AnalyticAt ℂ h₂ 0 :=
      ((hlogg_an.mul hpow_an).div (analyticAt_id.add analyticAt_const) (by norm_num)).neg
    have hsplit : (fun z : ℂ ↦ -logDeriv χ.LFunction z * ((x : ℂ) ^ z / (z * (z + 1)))) =ᶠ[𝓝[≠] 0]
        (fun z : ℂ ↦ h₁ z / (z - 0) ^ (1 + 1)) + (fun z : ℂ ↦ h₂ z / (z - 0) ^ (0 + 1)) := by
      filter_upwards [self_mem_nhdsWithin, hgerm] with z (hz : z ≠ 0) hgz
      have hgz' : logDeriv χ.LFunction z = z⁻¹ + logDeriv g z := by
        simpa only [Int.cast_one, one_mul, sub_zero] using hgz
      simp only [Pi.add_apply, h₁, h₂, sub_zero, zero_add, pow_one, hgz']
      field_simp [hz]; ring
    have hres_eq : TauCeti.Contour.residue
        (fun z : ℂ ↦ -logDeriv χ.LFunction z * ((x : ℂ) ^ z / (z * (z + 1)))) 0 =
        -(((Real.log x : ℂ) - 1) + logDeriv g 0) := by
      have hm1 : MeromorphicAt (fun z : ℂ ↦ h₁ z / (z - 0) ^ (1 + 1)) 0 :=
        h1_an.meromorphicAt.div ((analyticAt_id.sub analyticAt_const).pow 2).meromorphicAt
      have hm2 : MeromorphicAt (fun z : ℂ ↦ h₂ z / (z - 0) ^ (0 + 1)) 0 :=
        h2_an.meromorphicAt.div ((analyticAt_id.sub analyticAt_const).pow 1).meromorphicAt
      rw [TauCeti.Contour.residue_congr_nhdsNE hsplit,
        TauCeti.Contour.residue_add
          (hm1.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
          (hm2.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt),
        TauCeti.Contour.residue_div_sub_pow_of_analyticAt h1_an 1,
        TauCeti.Contour.residue_div_sub_pow_of_analyticAt h2_an 0]
      have hd1 : deriv h₁ 0 = -((Real.log x : ℂ) - 1) := by
        have hd_pow : HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ z)
            ((x : ℂ) ^ (0 : ℂ) * Complex.log (x : ℂ)) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))
        have hd : HasDerivAt h₁ _ 0 :=
          (hd_pow.div ((hasDerivAt_id (0 : ℂ)).add_const 1) (by norm_num)).neg
        rw [hd.deriv, Complex.cpow_zero, Complex.ofReal_log hx_pos.le]; simp only [id_eq]; ring
      simp only [iteratedDeriv_one, iteratedDeriv_zero, Nat.factorial_one, Nat.factorial_zero,
        Nat.cast_one, div_one, hd1, h₂, Complex.cpow_zero, zero_add, mul_one]; ring
    have hL_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), χ.LFunction z ≠ 0 := by
      obtain ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ := (meromorphicOrderAt_ne_top_iff
        (analyticAt_LFunction_of_ne_one hne 0).meromorphicAt).mp
        (by rw [hord0]; exact WithTop.coe_ne_top)
      filter_upwards [hg₀_eq, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hg₀_an.continuousAt.eventually_ne hg₀_ne)] with z hzeq hz0 hgz0
      rw [hzeq, smul_eq_mul]; exact mul_ne_zero (zpow_ne_zero _ (sub_ne_zero.mpr hz0)) hgz0
    have htriv_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ‖logDeriv g (ε : ℂ) - ∑ ρ ∈ B, (dirichletZeroOrder χ ρ : ℂ) / ((ε : ℂ) - ρ)‖ ≤
          C_triv * Real.log ((q : ℝ) * 4) := by
      have htend0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ofReal_ne_zero.mpr hε.ne')
      filter_upwards [htend0.eventually hL_ne, htend0.eventually hgerm,
        Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hLε hgε hεIoo
      have hpf_ε := hpf_triv χ hχ hne (ε : ℂ) (by simp; linarith [hεIoo.1])
        (by simp; linarith [hεIoo.2]) hLε
      rw [show logDeriv χ.LFunction (ε : ℂ) - ((ε : ℂ) - trivialZeroPole χ)⁻¹ =
          logDeriv g (ε : ℂ) by rw [trivialZeroPole_of_even he, hgε]; simp,
        show dirichletZeroFinset χ (((ε : ℂ)).im - 1) (((ε : ℂ)).im + 1) = B by simp [B]] at hpf_ε
      simpa using hpf_ε
    have hcont_sum : ContinuousAt
        (fun z : ℂ ↦ ∑ ρ ∈ B, (dirichletZeroOrder χ ρ : ℂ) / (z - ρ)) 0 := by
      have haux : ∀ S : Finset ℂ, (∀ ρ ∈ S, (0 : ℂ) - ρ ≠ 0) →
          ContinuousAt (fun z : ℂ ↦ ∑ ρ ∈ S, (dirichletZeroOrder χ ρ : ℂ) / (z - ρ)) 0 := by
        intro S hS; induction S using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
            (hS a (Finset.mem_insert_self a s))).add
            (ih fun ρ hρ ↦ hS ρ (Finset.mem_insert_of_mem hρ))
      exact haux B fun ρ hρ h0 ↦ by
        have hpos := ((mem_dirichletZeroFinset hne).mp hρ).2.1
        have := congrArg Complex.re h0; simp at this; linarith
    have hcont_r : ContinuousAt
        (fun ε : ℝ ↦ ‖logDeriv g (ε : ℂ) - ∑ ρ ∈ B, (dirichletZeroOrder χ ρ : ℂ) / ((ε : ℂ) - ρ)‖)
        (0 : ℝ) :=
      (hlogg_an.continuousAt.sub hcont_sum).norm.comp
        (f := fun ε : ℝ ↦ (ε : ℂ)) (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ)))
    have hlim_bd := le_of_tendsto (hcont_r.tendsto.mono_left nhdsWithin_le_nhds) htriv_ev
    have htri := norm_add_le
      (logDeriv g 0 - ∑ ρ ∈ B, (dirichletZeroOrder χ ρ : ℂ) / ((0 : ℂ) - ρ))
      (∑ ρ ∈ B, (dirichletZeroOrder χ ρ : ℂ) / ((0 : ℂ) - ρ))
    rw [sub_add_cancel] at htri; rw [hres_eq, norm_neg]
    have htri1 : ‖((Real.log x : ℂ) - 1) + logDeriv g 0‖ ≤ Real.log x + 1 + ‖logDeriv g 0‖ :=
      (norm_add_le _ _).trans <| by
        have h := norm_sub_le (Real.log x : ℂ) 1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
          norm_one] at h; linarith
    have hC0 : (3 * C_triv + 1 / Real.log 2) * Real.log q ≤ C₀ * Real.log q := by
      gcongr; exact le_max_right _ _
    simp only [Complex.ofReal_zero] at hlim_bd; nlinarith
  · have hL0 : χ.LFunction 0 ≠ 0 := by
      rw [ne_eq, PaperLib.DirichletCharacter.LFunction_zero_eq_zero_iff_even hχ hne]
      exact Odd.not_even χ ho
    have hres_eq : TauCeti.Contour.residue
        (fun z : ℂ ↦ -logDeriv χ.LFunction z * ((x : ℂ) ^ z / (z * (z + 1)))) 0 =
        -logDeriv χ.LFunction 0 := by
      refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
        (meromorphicAt_smoothedIntegrand hne hx_pos 0) ?_
      have hcont : ContinuousAt
          (fun z : ℂ ↦ -logDeriv χ.LFunction z * ((x : ℂ) ^ z / (z + 1))) 0 :=
        (AnalyticAt.logDeriv
          (analyticAt_LFunction_of_ne_one hne 0) hL0).neg.continuousAt.mul
          (((Differentiable.const_cpow differentiable_id
            (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).continuous.continuousAt).div
            (continuousAt_id.add continuousAt_const) (by norm_num))
      refine (show Tendsto (fun z : ℂ ↦ -logDeriv χ.LFunction z * ((x : ℂ) ^ z / (z + 1)))
          (𝓝[≠] 0) (𝓝 (-logDeriv χ.LFunction 0)) by
        simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun z (hz : z ≠ 0) ↦ by
          simp only [sub_zero]; field_simp [hz])
    have hpf0 := hpf_dist χ hχ hne 0 (by norm_num) (by norm_num) hL0 (by
      rw [trivialZeroPole_of_odd ho]; simp)
    rw [show dirichletZeroFinset χ ((0 : ℂ).im - 1) ((0 : ℂ).im + 1) = B by simp [B]] at hpf0
    simp only [zero_im, abs_zero, zero_add] at hpf0; rw [hres_eq, norm_neg]
    have htri := norm_add_le
      (logDeriv χ.LFunction 0 - ∑ ρ ∈ B, (dirichletZeroOrder χ ρ : ℂ) / ((0 : ℂ) - ρ))
      (∑ ρ ∈ B, (dirichletZeroOrder χ ρ : ℂ) / ((0 : ℂ) - ρ))
    rw [sub_add_cancel] at htri
    have hC0 : 3 * C_dist * Real.log q ≤ C₀ * Real.log q := by gcongr; exact le_max_left _ _
    nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]

/-! ### Section 5: Edge bounds and the Riesz-weighted explicit formula -/

private lemma exists_right_tail_smoothedIntegrand_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ (x T' : ℝ), 0 < x → 1 ≤ T' →
        ‖(∫ t : ℝ, (-logDeriv χ.LFunction ((2 : ℂ) + (t : ℂ) * I)) *
            ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) /
              (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)))) -
          (∫ t in (-T')..T', (-logDeriv χ.LFunction ((2 : ℂ) + (t : ℂ) * I)) *
            ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) /
              (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))))‖ ≤
          C * (x ^ 2 / T') := by
  set M₂ : ℝ := max 1 (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ))
  refine ⟨2 * M₂, by positivity, fun {q} _ χ x T' hx hT' ↦ ?_⟩
  have hT'_pos : 0 < T' := by linarith
  set g : ℝ → ℂ := fun t ↦ (-logDeriv χ.LFunction ((2 : ℂ) + (t : ℂ) * I)) *
    ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) /
      (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)))
  have hg_norm : ∀ t : ℝ, ‖g t‖ ≤ M₂ * x ^ 2 / (4 + t ^ 2) := fun t ↦ by
    have hs1 : 1 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
    have hLD : ‖-logDeriv χ.LFunction ((2 : ℂ) + (t : ℂ) * I)‖ ≤ M₂ := by
      rw [χ.logDeriv_LFunction_eq_neg_LSeries hs1, neg_neg, LSeries]
      have hLs := χ.LSeriesSummable_twist_vonMangoldt hs1
      exact (norm_tsum_le_tsum_norm hLs.norm).trans
        ((hLs.norm.tsum_le_tsum (norm_LSeries_term_twist_vonMangoldt_le χ t)
          summable_vonMangoldt_div_sq).trans (le_max_right _ _))
    have hker := norm_rieszKernel_le hx (by norm_num : (0 : ℝ) < 2) t
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at hker
    dsimp only [g]; rw [norm_mul]
    exact (mul_le_mul hLD hker (norm_nonneg _) (by positivity)).trans_eq
      (by rw [Real.rpow_two]; ring)
  have hg_int : Integrable g := by
    refine (integrable_inv_one_add_sq.const_mul (M₂ * x ^ 2)).mono' ?_
      (Filter.Eventually.of_forall fun t ↦ (hg_norm t).trans (by
        rw [← div_eq_mul_inv]; gcongr; nlinarith))
    have hline : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) := by fun_prop
    have hdiff : DifferentiableOn ℂ χ.LFunction {z | 1 < z.re} := fun z hz ↦
      (differentiableAt_LFunction χ z
        (Or.inl fun h ↦ by subst h; simp at hz)).differentiableWithinAt
    have hLD_cont : Continuous (fun t : ℝ ↦ logDeriv χ.LFunction ((2 : ℂ) + (t : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hL_ne : χ.LFunction ((2 : ℂ) + (t : ℂ) * I) ≠ 0 := fun h0 ↦ by
          have := one_fourth_le_norm_LFunction_of_two_le_re χ (s := (2 : ℂ) + (t : ℂ) * I)
            (by simp); rw [h0, norm_zero] at this; norm_num at this
        exact (AnalyticAt.logDeriv
          (hdiff.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)))
          hL_ne).continuousAt.comp (f := fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * I) hline.continuousAt
    exact (hLD_cont.neg.mul ((hline.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))).div
      (hline.mul (hline.add continuous_const)) fun t ↦ mul_ne_zero
        (fun h ↦ by have := congrArg Complex.re h; simp at this)
        (fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this))
      ).aestronglyMeasurable
  rw [intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_add_compl measurableSet_Ioc hg_int, add_sub_cancel_left,
    Set.compl_Ioc, MeasureTheory.setIntegral_union
      (Set.disjoint_left.mpr fun t h1 h2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith)
      measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ (M₂ * x ^ 2) * t ^ (-2 : ℝ)) (Set.Ioi T') :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT'_pos).const_mul _
  have htail_half : ∀ h : ℝ → ℂ, Integrable h → (∀ t : ℝ, ‖h t‖ ≤ M₂ * x ^ 2 / (4 + t ^ 2)) →
      ∫ t in Set.Ioi T', ‖h t‖ ≤ M₂ * x ^ 2 / T' := fun h hh hbd ↦
    calc ∫ t in Set.Ioi T', ‖h t‖
        ≤ ∫ t in Set.Ioi T', (M₂ * x ^ 2) * t ^ (-2 : ℝ) :=
          MeasureTheory.setIntegral_mono_on hh.norm.integrableOn hint_rpow measurableSet_Ioi
            fun t ht ↦ (hbd t).trans <| (div_le_div_of_nonneg_left (by positivity)
              (sq_pos_of_pos (hT'_pos.trans ht)) (by linarith)).trans_eq
              (by rw [Real.rpow_neg (hT'_pos.trans ht).le, Real.rpow_two, div_eq_mul_inv])
      _ = (M₂ * x ^ 2) * (-T' ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1)) := by
          rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT'_pos]
      _ = M₂ * x ^ 2 / T' := by norm_num [Real.rpow_neg_one]; ring
  have h1 : ‖∫ t in Set.Iic (-T'), g t‖ ≤ M₂ * x ^ 2 / T' :=
    (MeasureTheory.norm_integral_le_integral_norm _).trans <| by
      rw [← integral_comp_neg_Ioi T' (fun t ↦ ‖g t‖)]
      exact htail_half (fun t ↦ g (-t)) hg_int.comp_neg fun t ↦ by simpa [neg_sq] using hg_norm (-t)
  exact (norm_add_le _ _).trans <| (add_le_add h1
    ((MeasureTheory.norm_integral_le_integral_norm _).trans (htail_half g hg_int hg_norm))).trans_eq
    (by ring)

private lemma exists_left_edge_smoothedIntegrand_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ (x T' : ℝ), 2 ≤ x → 2 ≤ T' →
        ‖∫ t in (-T')..T',
          (-logDeriv χ.LFunction (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
            ((x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) /
              (((((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
                ((((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) + 1)))‖ ≤
          C * x ^ (-1 / 2 : ℝ) * Real.log q := by
  obtain ⟨C_left, hC_left, hleft⟩ := exists_norm_logDeriv_LFunction_neg_half_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set f_log : ℝ → ℝ := fun t ↦ Real.log (|t| + 4) / (1 / 4 + t ^ 2)
  have hf_cont : Continuous f_log :=
    ((continuous_abs.add continuous_const).log fun t ↦ by dsimp; linarith [abs_nonneg t]).div
      (continuous_const.add (continuous_pow 2)) fun t ↦ by dsimp; linarith [sq_nonneg t]
  have hf_nn : ∀ t : ℝ, 0 ≤ f_log t := fun t ↦
    div_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by linarith [sq_nonneg t])
  have hf_int : Integrable f_log := by
    have hpos : IntegrableOn f_log (Set.Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1)
        one_pos).const_mul 4).mono' hf_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht_pos : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn t)]
      calc f_log t = Real.log (t + 4) / (1 / 4 + t ^ 2) := by simp [f_log, abs_of_pos ht_pos]
        _ ≤ (4 * t ^ (1 / 2 : ℝ)) / t ^ 2 := div_le_div₀ (by positivity)
            (log_add_four_le_four_rpow ht.le) (by positivity) (by linarith)
        _ = 4 * t ^ (-3 / 2 : ℝ) := by
            rw [mul_div_assoc, ← Real.rpow_two t, ← Real.rpow_sub ht_pos]; norm_num
    have hneg : IntegrableOn f_log (Set.Iio (-1)) :=
      (integrable_indicator_iff measurableSet_Iio).mp
        (((integrable_indicator_iff measurableSet_Ioi).mpr hpos).comp_neg.congr
          (Filter.Eventually.of_forall fun t ↦ by
            by_cases ht : t < -1
            · simp [Set.indicator_of_mem, ht, show 1 < -t by linarith, f_log]
            · simp [Set.indicator_of_notMem, ht, show ¬(1 < -t) by linarith]))
    have huniv : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 = Set.univ := by
      ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ,
        iff_true]
      exact (lt_or_ge t (-1)).elim (fun h ↦ Or.inl (Or.inl h))
        fun h ↦ (le_or_gt t 1).imp (fun h' ↦ Or.inr ⟨h, h'⟩) id
    exact integrableOn_univ.mp
      (huniv ▸ (hneg.union hf_cont.continuousOn.integrableOn_Icc).union hpos)
  set I_log : ℝ := ∫ t : ℝ, f_log t
  refine ⟨C_left * (4 * π + I_log / Real.log 2),
    mul_pos hC_left (add_pos_of_pos_of_nonneg (by positivity)
      (div_nonneg (integral_nonneg hf_nn) hlog2.le)),
    fun {q} _ χ hχ hne x T' hx2 hT' ↦ ?_⟩
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  have hlogq_ge : Real.log 2 ≤ Real.log q :=
    Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ q))
  have hlogq_nn : 0 ≤ Real.log q := hlog2.le.trans hlogq_ge
  set s : ℝ → ℂ := fun t ↦ ((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hpt : ∀ t : ℝ, ‖-logDeriv χ.LFunction (s t) * ((x : ℂ) ^ (s t) / (s t * (s t + 1)))‖ ≤
      C_left * x ^ (-1 / 2 : ℝ) * (4 * Real.log q * (1 + t ^ 2)⁻¹ + f_log t) := fun t ↦ by
    have hld : ‖-logDeriv χ.LFunction (s t)‖ ≤ C_left * (Real.log q + Real.log (|t| + 4)) := by
      rw [norm_neg, show s t = (-1 / 2 : ℂ) + (t : ℂ) * I by simp only [s]; push_cast; ring,
        ← Real.log_mul (by positivity) (by linarith [abs_nonneg t])]
      exact hleft χ hχ hne t
    have hden : ‖s t * (s t + 1)‖ = 1 / 4 + t ^ 2 := by
      rw [show s t * (s t + 1) = -(((1 / 4 + t ^ 2 : ℝ) : ℂ)) by
            simp only [s]; push_cast; linear_combination ((t : ℂ) ^ 2) * Complex.I_sq,
        norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [sq_nonneg t])]
    have h4 : (1 / 4 + t ^ 2)⁻¹ ≤ 4 * (1 + t ^ 2)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (by linarith [sq_nonneg t]),
        show 4 * (1 + t ^ 2)⁻¹ * (1 / 4 + t ^ 2) = (1 + 4 * t ^ 2) / (1 + t ^ 2) by
          rw [div_eq_mul_inv]; ring, one_le_div (by linarith [sq_nonneg t])]
      nlinarith
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hden,
      show (s t).re = -1 / 2 by simp [s]]
    calc _ ≤ (C_left * (Real.log q + Real.log (|t| + 4))) * (x ^ (-1 / 2 : ℝ) / (1 / 4 + t ^ 2)) :=
          mul_le_mul_of_nonneg_right hld (div_nonneg (by positivity) (by linarith [sq_nonneg t]))
      _ = C_left * x ^ (-1 / 2 : ℝ) * (Real.log q * (1 / 4 + t ^ 2)⁻¹ + f_log t) := by
          dsimp only [f_log]; rw [div_eq_mul_inv]; ring
      _ ≤ C_left * x ^ (-1 / 2 : ℝ) * (Real.log q * (4 * (1 + t ^ 2)⁻¹) + f_log t) := by gcongr
      _ = _ := by ring
  have h1_int : IntervalIntegrable (fun t : ℝ ↦ 4 * Real.log q * (1 + t ^ 2)⁻¹) volume (-T') T' :=
    (continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀ fun t ↦ by
      dsimp; linarith [sq_nonneg t])).intervalIntegrable (-T') T'
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T' ≤ T')
    (Filter.Eventually.of_forall fun t _ ↦ hpt t)
    ((h1_int.add (hf_cont.intervalIntegrable _ _)).const_mul _)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add h1_int (hf_cont.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hnorm_le
  have hint1 : ∫ t in (-T')..T', (1 + t ^ 2)⁻¹ ≤ π := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_univ_inv_one_add_sq]
    exact MeasureTheory.setIntegral_le_integral integrable_inv_one_add_sq
      (Filter.Eventually.of_forall fun t ↦ inv_nonneg.mpr (by linarith [sq_nonneg t]))
  have hint2 : ∫ t in (-T')..T', f_log t ≤ I_log := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)
  have hI_le : I_log ≤ (I_log / Real.log 2) * Real.log q := by
    have := mul_le_mul_of_nonneg_left ((one_le_div hlog2).mpr hlogq_ge)
      (integral_nonneg hf_nn : 0 ≤ I_log)
    linarith [show I_log * (Real.log q / Real.log 2) = (I_log / Real.log 2) * Real.log q by ring]
  exact hnorm_le.trans <| (by gcongr; nlinarith :
    _ ≤ C_left * x ^ (-1 / 2 : ℝ) * ((4 * π + I_log / Real.log 2) * Real.log q)).trans_eq (by ring)

/-- **Riesz-weighted explicit formula for primitive nonprincipal Dirichlet characters**. -/
theorem exists_weightedPsi_smoothed_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ (x T : ℝ), 2 ≤ x → 2 ≤ T →
        ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
          ‖weightedPsi x χ +
            ∑ ρ ∈ dirichletZeroFinset χ (-T') T',
              (dirichletZeroOrder χ ρ : ℂ) * (x : ℂ) ^ ρ / (ρ * (ρ + 1))‖ ≤
            C * (Real.log x + Real.log q +
              (∑ ρ ∈ dirichletZeroFinset χ (-1) 1, (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖) +
              x ^ 2 * (Real.log ((q : ℝ) * (T + 4))) ^ 2 / T) := by
  obtain ⟨C_res0, hC_res0, hres0_bd⟩ := exists_norm_residue_smoothedIntegrand_zero_le
  obtain ⟨C_hor, hC_hor, hhor⟩ := exists_horizontal_line_logDeriv_LFunction_le
  obtain ⟨C_left, hC_left, hleft⟩ := exists_left_edge_smoothedIntegrand_le
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_right_tail_smoothedIntegrand_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_h : ℝ := (5 * C_hor) / (2 * π)
  set C_t : ℝ := C_tail / (2 * π * (Real.log 2) ^ 2)
  set C_l : ℝ := C_left / (2 * π)
  set C_tot : ℝ := 1 + C_res0 + C_l + C_h + C_t
  refine ⟨C_tot, by positivity, fun {q} _ χ hχ hne x T hx2 hT ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hq3 : 3 ≤ q := three_le_level_of_ne_one_dirichlet_bounds hne
  obtain ⟨T', hT'lo, hT'hi, hno_zero, hhor_bd⟩ := hhor χ hχ hne T hT
  have hT'_pos : 0 < T' := by linarith
  refine ⟨T', hT'lo, hT'hi, ?_⟩
  set F : ℂ → ℂ := fun s ↦ -logDeriv χ.LFunction s * ((x : ℂ) ^ s / (s * (s + 1)))
  set S_all : Finset ℂ := insert 0 (dirichletZeroFinset χ (-(T' + 1)) (T' + 1))
  have hrect := rect_contour_eq_sum_residues (F := F) (S := S_all)
    (-1 / 2) 2 (-T') T' (1 / 4) (by norm_num) (by linarith) (by norm_num)
    (fun s hs ↦ by
      obtain ⟨hsU, hsS⟩ := hs
      rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
      have hs0 : s ≠ 0 := fun h ↦ hsS (by simp [S_all, h])
      have hs1 : s + 1 ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [hsU.1.1]
      have hLs : χ.LFunction s ≠ 0 := fun h0 ↦ by
        have ⟨hgt0, hlt1⟩ := re_mem_Ioo_of_LFunction_eq_zero hχ hne h0 (by linarith [hsU.1.1])
          hs0 (fun h ↦ hs1 (by rw [h]; ring))
        exact hsS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          ((mem_dirichletZeroFinset hne).mpr ⟨h0, hgt0, hlt1, by linarith [hsU.2.1],
            hsU.2.2.le⟩)))
      exact ((AnalyticAt.logDeriv
        (analyticAt_LFunction_of_ne_one hne s) hLs).differentiableAt.neg.mul
        (((Differentiable.const_cpow differentiable_id
          (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))) s).div
          (differentiableAt_id.mul (differentiableAt_id.add_const 1))
          (mul_ne_zero hs0 hs1))).differentiableWithinAt)
    (fun s hs ↦ by
      rw [Finset.mem_insert, mem_dirichletZeroFinset hne] at hs
      rcases hs with rfl | ⟨hL, hgt0, hlt1, _, _⟩
      · simp only [zero_re, zero_im]; rintro (⟨_, h | h⟩ | ⟨h | h, _⟩) <;> linarith
      · have him_ne := hno_zero s hL
        rintro (⟨_, h | h⟩ | ⟨h | h, _⟩)
        · exact him_ne (by rw [h, abs_neg, abs_of_pos hT'_pos])
        · exact him_ne (by rw [h, abs_of_pos hT'_pos])
        · linarith
        · linarith)
  set Z : ℂ := ∑ ρ ∈ dirichletZeroFinset χ (-T') T',
    (dirichletZeroOrder χ ρ : ℂ) * (x : ℂ) ^ ρ / (ρ * (ρ + 1))
  set z_bl : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * I
  set w_tr : ℂ := ((2 : ℝ) : ℂ) + (T' : ℂ) * I
  have hsum_res : ∑ s ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s = TauCeti.Contour.residue F 0 - Z := by
    have h0_not : (0 : ℂ) ∉ dirichletZeroFinset χ (-(T' + 1)) (T' + 1) := fun h ↦ by
      have := ((mem_dirichletZeroFinset hne).mp h).2.1; simp at this
    rw [Finset.sum_insert h0_not,
      windingNumber_rectBoundary_of_mem_Ioo (by norm_num) (by norm_num) (by simp; linarith)
        (by simp [hT'_pos]), one_mul]
    have hsub_box : dirichletZeroFinset χ (-T') T' ⊆
        dirichletZeroFinset χ (-(T' + 1)) (T' + 1) := fun ρ hρ ↦ by
      obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
      exact (mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1, by linarith, by linarith⟩
    rw [← Finset.sum_subset hsub_box]
    · have hzeq : ∑ ρ ∈ dirichletZeroFinset χ (-T') T',
          TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
            TauCeti.Contour.residue F ρ = -Z := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
        have him_lt : |ρ.im| < T' := lt_of_le_of_ne (abs_le.mpr ⟨hlo, hhi⟩) (hno_zero ρ hL)
        rw [windingNumber_rectBoundary_of_mem_Ioo (by linarith) (by linarith)
            (abs_lt.mp him_lt).1 (abs_lt.mp him_lt).2, one_mul,
          residue_smoothedIntegrand_of_ne_zero_neg_one hne hx_pos
            (fun h ↦ by rw [h, zero_re] at h0; linarith)
            (fun h ↦ by rw [h, neg_re, one_re] at h0; linarith)]
        ring
      rw [hzeq]; ring
    · intro ρ hρ hnot
      obtain ⟨hL, h0, h1, _, _⟩ := (mem_dirichletZeroFinset hne).mp hρ
      have hnotRect : ρ ∉ Complex.Rectangle z_bl w_tr := fun hmem ↦ by
        rw [Complex.Rectangle, Complex.mem_reProdIm,
          Set.uIcc_of_le (by simp [z_bl, w_tr]; norm_num),
          Set.uIcc_of_le (by simp [z_bl, w_tr]; linarith)] at hmem
        simp only [z_bl, w_tr, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add] at hmem
        exact hnot ((mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1, hmem.2.1, hmem.2.2⟩)
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]
  rw [hsum_res] at hrect
  set I_bot : ℂ := ∫ σ in (-1 / 2 : ℝ)..2, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)
  set I_top : ℂ := ∫ σ in (-1 / 2 : ℝ)..2, F ((σ : ℂ) + (T' : ℂ) * I)
  set I_left : ℂ := ∫ y in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
  set I_right : ℂ := ∫ y in (-T')..T', F ((2 : ℂ) + (y : ℂ) * I)
  set I_full : ℂ := ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I)
  have hrect_bd : ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - (TauCeti.Contour.residue F 0 - Z)‖ ≤
      (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) := by
    have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    rw [show ((2 * π : ℝ) : ℂ)⁻¹ * I_right - (TauCeti.Contour.residue F 0 - Z) =
        ((2 * π : ℝ) : ℂ)⁻¹ * (I_right - ((2 * π : ℝ) : ℂ) * (TauCeti.Contour.residue F 0 - Z)) by
          rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul],
      norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sub_of_rect_eq
      (by simpa only [I_bot, I_top, I_left, I_right, ofReal_ofNat] using hrect)) (by positivity)
  have hI_hor_gen : ∀ u : ℝ, |u| = T' →
      (∀ σ : ℝ, (-1 : ℝ) ≤ σ → σ ≤ 2 →
        ‖logDeriv χ.LFunction ((σ : ℂ) + (u : ℂ) * I)‖ ≤
          C_hor * (Real.log ((q : ℝ) * (T + 4))) ^ 2) →
      ‖∫ σ in (-1 / 2 : ℝ)..2, F ((σ : ℂ) + (u : ℂ) * I)‖ ≤
        (5 / 2 : ℝ) * C_hor * (x ^ 2 * (Real.log ((q : ℝ) * (T + 4))) ^ 2 / T) := fun u hu hbd ↦
    calc _ ≤ C_hor * (x ^ 2 * (Real.log ((q : ℝ) * (T + 4))) ^ 2 / T) * |2 - (-1 / 2 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ by
            rw [Set.uIoc_of_le (by norm_num)] at hσ
            have hld := hbd σ (by linarith [hσ.1]) hσ.2
            have hpow : ‖(x : ℂ) ^ ((σ : ℂ) + (u : ℂ) * I)‖ ≤ x ^ 2 := by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, ← Real.rpow_two]
              simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2
            have hns : T ≤ ‖(σ : ℂ) + (u : ℂ) * I‖ := by
              have h := Complex.abs_im_le_norm ((σ : ℂ) + (u : ℂ) * I); simp [hu] at h; linarith
            have hns1 : 1 ≤ ‖(σ : ℂ) + (u : ℂ) * I + 1‖ := by
              have h := Complex.abs_im_le_norm ((σ : ℂ) + (u : ℂ) * I + 1); simp [hu] at h; linarith
            dsimp only [F]; rw [norm_mul, norm_neg, norm_div, norm_mul]
            exact (mul_le_mul hld (div_le_div₀ (by positivity) hpow (by positivity)
              (mul_le_mul hns hns1 zero_le_one (by linarith))) (by positivity)
              (by positivity)).trans_eq (by ring)
      _ = (5 / 2 : ℝ) * C_hor * (x ^ 2 * (Real.log ((q : ℝ) * (T + 4))) ^ 2 / T) := by
          rw [show (2 : ℝ) - (-1 / 2 : ℝ) = 5 / 2 by norm_num, abs_of_pos (by norm_num)]; ring
  have hI_top := hI_hor_gen T' (abs_of_pos hT'_pos) fun σ h1 h2 ↦ (hhor_bd σ h1 h2).1
  have hI_bot := hI_hor_gen (-T') (by rw [abs_neg, abs_of_pos hT'_pos]) fun σ h1 h2 ↦ by
    rw [show (σ : ℂ) + ((-T' : ℝ) : ℂ) * I = (σ : ℂ) - (T' : ℂ) * I by push_cast; ring]
    exact (hhor_bd σ h1 h2).2
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hI_left : ‖I_left‖ ≤ C_left * Real.log q :=
    (hleft χ hχ hne x T' hx2 (by linarith)).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) hC_left.le)
        hlogq_nn).trans_eq (by ring)
  have hI_tail : ‖I_full - I_right‖ ≤
      (C_tail / (Real.log 2) ^ 2) * (x ^ 2 * (Real.log ((q : ℝ) * (T + 4))) ^ 2 / T) := by
    have h1_le : (1 : ℝ) ≤ (Real.log ((q : ℝ) * (T + 4))) ^ 2 / (Real.log 2) ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hlog2)]
      have hlog_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (T + 4)) :=
        Real.log_le_log zero_lt_two (by
          have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
          nlinarith)
      exact sq_le_sq' (by linarith) hlog_ge
    calc ‖I_full - I_right‖ ≤ C_tail * (x ^ 2 / T') := htail χ x T' hx_pos (by linarith)
      _ ≤ C_tail * (x ^ 2 / T) := by gcongr
      _ ≤ C_tail * (x ^ 2 / T) * ((Real.log ((q : ℝ) * (T + 4))) ^ 2 / (Real.log 2) ^ 2) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = _ := by ring
  have htri : ‖weightedPsi x χ + Z‖ ≤ ‖TauCeti.Contour.residue F 0‖ +
      (2 * π)⁻¹ * ‖I_full - I_right‖ + (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) := by
    rw [weightedPsi_eq_vertical_integral χ hx_pos,
      show ((2 * π : ℝ) : ℂ)⁻¹ * I_full + Z = TauCeti.Contour.residue F 0 +
        ((2 * π : ℝ) : ℂ)⁻¹ * (I_full - I_right) +
        (((2 * π : ℝ) : ℂ)⁻¹ * I_right - (TauCeti.Contour.residue F 0 - Z)) by ring]
    have h1 := norm_add_le (TauCeti.Contour.residue F 0 + ((2 * π : ℝ) : ℂ)⁻¹ * (I_full - I_right))
      (((2 * π : ℝ) : ℂ)⁻¹ * I_right - (TauCeti.Contour.residue F 0 - Z))
    have h2 := norm_add_le (TauCeti.Contour.residue F 0) (((2 * π : ℝ) : ℂ)⁻¹ * (I_full - I_right))
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
    linarith
  have hres0 := hres0_bd χ hχ hne x hx2
  have htail_c : (2 * π)⁻¹ * ‖I_full - I_right‖ ≤
      C_t * (x ^ 2 * (Real.log ((q : ℝ) * (T + 4))) ^ 2 / T) :=
    (mul_le_mul_of_nonneg_left hI_tail (by positivity)).trans_eq (by dsimp only [C_t]; ring)
  have hedges_c : (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) ≤
      C_h * (x ^ 2 * (Real.log ((q : ℝ) * (T + 4))) ^ 2 / T) + C_l * Real.log q :=
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hI_top hI_bot) hI_left)
      (by positivity)).trans_eq (by dsimp only [C_h, C_l]; ring)
  dsimp only [C_tot]
  nlinarith [hC_res0.le, Real.log_nonneg (by linarith : (1 : ℝ) ≤ x),
    Finset.sum_nonneg (s := dirichletZeroFinset χ (-1) 1)
      (f := fun ρ ↦ (dirichletZeroOrder χ ρ : ℝ) / ‖ρ‖) (fun _ _ ↦ by positivity),
    show 0 ≤ x ^ 2 * (Real.log ((q : ℝ) * (T + 4))) ^ 2 / T by positivity,
    show 0 ≤ C_l by positivity, show 0 ≤ C_h by positivity, show 0 ≤ C_t by positivity]

/-! ### Section 6: Conditional `O_{σ₀}(x ^ σ₀ * log q)` bound under `ModQuasiRiemannHypothesis` -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s ∪ t, f a ≤ (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  linarith [Finset.sum_nonneg fun a (_ : a ∈ s ∩ t) ↦ hf a]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {g : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion g, f b ≤ ∑ a ∈ s, ∑ b ∈ g a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

private lemma exists_norm_dirichletZeroFinset_rieszSum_le {σ₀ : ℝ} (hσ_hi : σ₀ < 1) :
    ∃ C_low C_high : ℝ, 0 < C_low ∧ 0 < C_high ∧
      ∀ {q₀ : ℕ} [NeZero q₀] (χ₀ : DirichletCharacter ℂ q₀),
        χ₀.IsPrimitive → χ₀ ≠ 1 →
        (∀ ρ : ℂ, χ₀.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 1 - σ₀ ≤ ρ.re ∧ ρ.re ≤ σ₀) →
        ∀ (x T' : ℝ), 2 ≤ x → 0 ≤ T' →
          (∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖ ≤
            C_low * Real.log q₀) ∧
          (‖∑ ρ ∈ dirichletZeroFinset χ₀ (-T') T',
            (dirichletZeroOrder χ₀ ρ : ℂ) * (x : ℂ) ^ ρ / (ρ * (ρ + 1))‖ ≤
            (C_low + C_high) * x ^ σ₀ * Real.log q₀) := by
  classical
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := exists_dirichletZeroCount_unit_band_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1mσ_pos : 0 < 1 - σ₀ := by linarith
  have hsum2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hsum32 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  set S₃₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  have hS₃₂_nn : 0 ≤ S₃₂ := tsum_nonneg fun _ ↦ by positivity
  set C_low : ℝ := 3 * C_cnt / (1 - σ₀)
  set C_high : ℝ := 2 * C_cnt * (S₂ + 4 * S₃₂ / Real.log 2 + 1)
  refine ⟨C_low, C_high, by positivity, by positivity,
    fun {q₀} _ χ₀ hχ₀_prim hχ₀_ne hzero_re x T' hx2 hT' ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hq₀_3 : 3 ≤ q₀ := three_le_level_of_ne_one_dirichlet_bounds hχ₀_ne
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hlogq₀_ge : Real.log 2 ≤ Real.log q₀ :=
    Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ q₀))
  have h1_le_logq₀ : 1 ≤ (1 / Real.log 2) * Real.log q₀ := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogq₀_ge
  have hlog4q₀ := log_four_mul_le_three_log hq₀_3
  have hlow_inv : ∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1,
      (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖ ≤ C_low * Real.log q₀ :=
    calc _ ≤ ∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / (1 - σ₀) :=
          Finset.sum_le_sum fun ρ hρ ↦ by
            obtain ⟨hL, h0, h1, _, _⟩ := (mem_dirichletZeroFinset hχ₀_ne).mp hρ
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h1mσ_pos
              (((hzero_re ρ hL h0 h1).1.trans (le_abs_self _)).trans (Complex.abs_re_le_norm ρ))
      _ = (dirichletZeroCount χ₀ (-1) 1 : ℝ) / (1 - σ₀) := by
          rw [← Finset.sum_div, dirichletZeroCount_def]; push_cast; rfl
      _ ≤ (C_cnt * Real.log ((q₀ : ℝ) * 4)) / (1 - σ₀) := by
          have hc := hcnt χ₀ hχ₀_prim hχ₀_ne 0; simp only [zero_sub, zero_add, abs_zero] at hc
          exact div_le_div_of_nonneg_right hc h1mσ_pos.le
      _ ≤ (C_cnt * (3 * Real.log q₀)) / (1 - σ₀) := by gcongr
      _ = C_low * Real.log q₀ := by dsimp only [C_low]; ring
  refine ⟨hlow_inv, ?_⟩
  set N : ℕ := ⌈T'⌉₊
  set f : ℂ → ℝ := fun ρ ↦ ‖(dirichletZeroOrder χ₀ ρ : ℂ) * (x : ℂ) ^ ρ / (ρ * (ρ + 1))‖
  have hf_nn : ∀ ρ : ℂ, 0 ≤ f ρ := fun _ ↦ norm_nonneg _
  have hcov : dirichletZeroFinset χ₀ (-T') T' ⊆
      dirichletZeroFinset χ₀ (-1) 1 ∪
      (Finset.Icc 1 N).biUnion fun n ↦
        dirichletZeroFinset χ₀ (n : ℝ) ((n : ℝ) + 1) ∪
        dirichletZeroFinset χ₀ (-((n : ℝ) + 1)) (-(n : ℝ)) := fun ρ hρ ↦ by
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hχ₀_ne).mp hρ
    rw [Finset.mem_union]
    by_cases habs : |ρ.im| ≤ 1
    · exact Or.inl <| (mem_dirichletZeroFinset hχ₀_ne).mpr
        ⟨hL, h0, h1, (abs_le.mp habs).1, (abs_le.mp habs).2⟩
    · right; push Not at habs; rw [Finset.mem_biUnion]
      rcases lt_or_ge 0 ρ.im with hpos | hnonpos
      · have hgt1 : 1 < ρ.im := by rwa [abs_of_pos hpos] at habs
        exact ⟨⌊ρ.im⌋₊, Finset.mem_Icc.mpr
          ⟨(Nat.le_floor_iff hpos.le).mpr (by exact_mod_cast hgt1.le),
            (Nat.floor_le_ceil _).trans (Nat.ceil_mono hhi)⟩,
          Finset.mem_union.mpr (Or.inl ((mem_dirichletZeroFinset hχ₀_ne).mpr
            ⟨hL, h0, h1, Nat.floor_le hpos.le, (Nat.lt_floor_add_one _).le⟩))⟩
      · have hltm1 : ρ.im < -1 := by have := abs_of_nonpos hnonpos; linarith
        exact ⟨⌊-ρ.im⌋₊, Finset.mem_Icc.mpr
          ⟨(Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast (by linarith : (1 : ℝ) ≤ -ρ.im)),
            (Nat.floor_le_ceil _).trans (Nat.ceil_mono (by linarith))⟩,
          Finset.mem_union.mpr (Or.inr ((mem_dirichletZeroFinset hχ₀_ne).mpr
            ⟨hL, h0, h1, by linarith [(Nat.lt_floor_add_one (-ρ.im)).le],
              by linarith [Nat.floor_le (by linarith : 0 ≤ -ρ.im)]⟩))⟩
  have hpow_le : ∀ ρ : ℂ, χ₀.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → ‖(x : ℂ) ^ ρ‖ ≤ x ^ σ₀ :=
    fun ρ hL h0 h1 ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (hzero_re ρ hL h0 h1).2
  have hlow_f : ∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, f ρ ≤ C_low * x ^ σ₀ * Real.log q₀ :=
    calc _ ≤ x ^ σ₀ * ∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖ :=
          (Finset.sum_le_sum fun ρ hρ ↦ by
            obtain ⟨hL, h0, h1, _, _⟩ := (mem_dirichletZeroFinset hχ₀_ne).mp hρ
            have hpow := hpow_le ρ hL h0 h1
            have hρ1 : 1 ≤ ‖ρ + 1‖ :=
              ((by simp; linarith : (1 : ℝ) ≤ (ρ + 1).re).trans (le_abs_self _)).trans
                (Complex.abs_re_le_norm _)
            have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h ↦ by rw [h, zero_re] at h0; linarith
            dsimp only [f]; rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast]
            exact (div_le_div₀ (by positivity) (by gcongr) (by positivity) (by nlinarith) :
              _ ≤ (dirichletZeroOrder χ₀ ρ : ℝ) * x ^ σ₀ / (‖ρ‖ * 1)).trans_eq (by ring)).trans_eq
            (Finset.mul_sum _ _ _).symm
      _ ≤ C_low * x ^ σ₀ * Real.log q₀ := by
          exact (mul_le_mul_of_nonneg_left hlow_inv (by positivity)).trans_eq (by ring)
  have hband_bd : ∀ (n : ℕ), 1 ≤ n → ∀ (a b : ℝ),
      (∀ y : ℝ, a ≤ y → y ≤ b → (n : ℝ) ≤ |y|) →
      (∃ u : ℝ, |u| = (n : ℝ) ∧ u - 1 ≤ a ∧ b ≤ u + 1) →
      ∑ ρ ∈ dirichletZeroFinset χ₀ a b, f ρ ≤
        C_cnt * x ^ σ₀ * (Real.log ((q₀ : ℝ) * ((n : ℝ) + 4)) / (n : ℝ) ^ 2) := by
    intro n hn a b hab ⟨u, hu, hua, hub⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcnt_ab : (dirichletZeroCount χ₀ a b : ℝ) ≤
        C_cnt * Real.log ((q₀ : ℝ) * ((n : ℝ) + 4)) :=
      (Nat.cast_le.mpr (dirichletZeroCount_mono hχ₀_ne hua hub)).trans
        (hu ▸ hcnt χ₀ hχ₀_prim hχ₀_ne u)
    refine ((Finset.sum_le_sum
      (g := fun ρ ↦ (x ^ σ₀ / (n : ℝ) ^ 2) * (dirichletZeroOrder χ₀ ρ : ℝ)) fun ρ hρ ↦ by
        obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hχ₀_ne).mp hρ
        have hpow := hpow_le ρ hL h0 h1
        have hρ_ge : (n : ℝ) ≤ ‖ρ‖ := (hab ρ.im hlo hhi).trans (Complex.abs_im_le_norm ρ)
        have hρ1_ge : (n : ℝ) ≤ ‖ρ + 1‖ :=
          (hab ρ.im hlo hhi).trans (by simpa using Complex.abs_im_le_norm (ρ + 1))
        dsimp only [f]; rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast]
        exact (div_le_div₀ (by positivity) (by gcongr) (by positivity) (by nlinarith) :
          _ ≤ (dirichletZeroOrder χ₀ ρ : ℝ) * x ^ σ₀ / ((n : ℝ) * (n : ℝ))).trans_eq
            (by ring)).trans_eq (by
        rw [← Finset.mul_sum, dirichletZeroCount_def]; push_cast; rfl)).trans <|
      (mul_le_mul_of_nonneg_left hcnt_ab (by positivity)).trans_eq (by ring)
  have hhigh_f : ∑ n ∈ Finset.Icc 1 N,
      ((∑ ρ ∈ dirichletZeroFinset χ₀ (n : ℝ) ((n : ℝ) + 1), f ρ) +
       (∑ ρ ∈ dirichletZeroFinset χ₀ (-((n : ℝ) + 1)) (-(n : ℝ)), f ρ)) ≤
      C_high * x ^ σ₀ * Real.log q₀ :=
    calc _ ≤ ∑ n ∈ Finset.Icc 1 N, 2 * C_cnt * x ^ σ₀ *
            (Real.log q₀ * ((n : ℝ) ^ (2 : ℝ))⁻¹ + 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          Finset.sum_le_sum fun n hn ↦ by
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
            have hpos_b := hband_bd n hn1 (n : ℝ) ((n : ℝ) + 1)
              (fun y h1 _ ↦ by rw [abs_of_pos (by linarith)]; exact h1)
              ⟨(n : ℝ), abs_of_pos hn_pos, by linarith, le_rfl⟩
            have hneg_b := hband_bd n hn1 (-((n : ℝ) + 1)) (-(n : ℝ))
              (fun y _ h2 ↦ by rw [abs_of_neg (by linarith)]; linarith)
              ⟨-(n : ℝ), by rw [abs_neg, abs_of_pos hn_pos], by linarith, by linarith⟩
            have hdiv_le : Real.log ((q₀ : ℝ) * ((n : ℝ) + 4)) / (n : ℝ) ^ 2 ≤
                Real.log q₀ * ((n : ℝ) ^ (2 : ℝ))⁻¹ + 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
              rw [Real.log_mul hq₀_pos.ne' (by positivity), add_div, Real.rpow_two, div_eq_mul_inv]
              have h2 : Real.log ((n : ℝ) + 4) / (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
                calc _ ≤ (4 * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) ^ (2 : ℝ) := by
                      rw [Real.rpow_two]; gcongr
                      exact log_add_four_le_four_rpow (by exact_mod_cast hn1)
                  _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
                      rw [mul_div_assoc, ← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
                      norm_num
              linarith
            have hmul := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ 2 * C_cnt * x ^ σ₀)
            linarith
      _ = 2 * C_cnt * x ^ σ₀ *
            (Real.log q₀ * (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ (2 : ℝ))⁻¹) +
             4 * (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * C_cnt * x ^ σ₀ * (Real.log q₀ * S₂ + 4 * S₃₂) := by
          gcongr
          · exact hsum2.sum_le_tsum (Finset.Icc 1 N) fun _ _ ↦ by positivity
          · exact hsum32.sum_le_tsum (Finset.Icc 1 N) fun _ _ ↦ by positivity
      _ ≤ 2 * C_cnt * x ^ σ₀ * ((S₂ + 4 * S₃₂ / Real.log 2 + 1) * Real.log q₀) := by
          gcongr
          have h4 := mul_le_mul_of_nonneg_left h1_le_logq₀ (by positivity : 0 ≤ 4 * S₃₂)
          linarith [show 4 * S₃₂ * (1 / Real.log 2 * Real.log q₀) =
            (4 * S₃₂ / Real.log 2) * Real.log q₀ by ring]
      _ = C_high * x ^ σ₀ * Real.log q₀ := by dsimp only [C_high]; ring
  have hsplit_le := (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ hf_nn _).trans <|
    (sum_union_le_of_nonneg hf_nn).trans <| add_le_add le_rfl <|
      (sum_biUnion_le_of_nonneg hf_nn).trans <|
        Finset.sum_le_sum fun _ _ ↦ sum_union_le_of_nonneg hf_nn
  exact (norm_sum_le _ _).trans (hsplit_le.trans (by linarith))

/-- Under `ModQuasiRiemannHypothesis q σ₀` (`1 / 2 ≤ σ₀ < 1`), for every nonprincipal character
`χ : DirichletCharacter ℂ q` and every `x ≥ 2`, the Riesz-weighted prime character sum satisfies
`‖weightedTheta x χ‖ ≤ C * x ^ σ₀ * Real.log q`, where `C > 0` depends only on `σ₀`. -/
theorem exists_norm_weightedTheta_le_of_modQuasiRiemannHypothesis
    {σ₀ : ℝ} (hσ_lo : 1 / 2 ≤ σ₀) (hσ_hi : σ₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ModQuasiRiemannHypothesis q σ₀ →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (x : ℝ), 2 ≤ x →
        ‖weightedTheta x χ‖ ≤ C * x ^ σ₀ * Real.log q := by
  obtain ⟨C_exp, hC_exp, hexp⟩ := exists_weightedPsi_smoothed_explicit_formula
  obtain ⟨C_diff, hC_diff, hdiff⟩ := exists_norm_weightedPsi_sub_weightedTheta_le_mul_sqrt
  obtain ⟨C_low, C_high, hC_low, hC_high, hzsum⟩ :=
    exists_norm_dirichletZeroFinset_rieszSum_le hσ_hi
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_tot : ℝ := 1 + C_diff / Real.log 2 +
    C_exp * (2 / Real.log 2 + 1 + C_low + 1 / Real.log 2) + C_low + C_high
  refine ⟨C_tot, by positivity, fun q _ hq3 hQRH χ hχ x hx2 ↦ ?_⟩
  have hlogq_ge : Real.log 2 ≤ Real.log q :=
    Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ q))
  have hxσ_ge1 : 1 ≤ x ^ σ₀ := Real.one_le_rpow (by linarith) (by linarith)
  have h1_le_logq : 1 ≤ (1 / Real.log 2) * Real.log q := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogq_ge
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set q₀ : ℕ := χ.conductor
  set χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
  have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ hχ (by
    rw [← χ.changeLevel_primitiveCharacter]; change changeLevel χ.conductor_dvd_level χ₀ = 1
    rw [h1, map_one])
  have hq₀_3 : 3 ≤ q₀ := three_le_level_of_ne_one_dirichlet_bounds hχ₀_ne
  have hlogq₀_le : Real.log q₀ ≤ Real.log q := Real.log_le_log (by positivity)
    (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
  set T : ℝ := max 4 ((32 * x ^ 2 * (q₀ : ℝ)) ^ 2)
  have hT_ge4 : 4 ≤ T := le_max_left _ _
  have herr_le1 : x ^ 2 * (Real.log ((q₀ : ℝ) * (T + 4))) ^ 2 / T ≤ 1 := by
    have hq₀_r : (3 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_3
    have hlog_bd : Real.log ((q₀ : ℝ) * (T + 4)) ≤ 4 * ((q₀ : ℝ) * (T + 4)) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div (by positivity : 0 ≤ (q₀ : ℝ) * (T + 4))
        (by norm_num : (0 : ℝ) < 1 / 4)
      linarith [show ((q₀ : ℝ) * (T + 4)) ^ (1 / 4 : ℝ) / (1 / 4) =
        4 * ((q₀ : ℝ) * (T + 4)) ^ (1 / 4 : ℝ) by ring]
    have hsq : (Real.log ((q₀ : ℝ) * (T + 4))) ^ 2 ≤ 16 * ((q₀ : ℝ) * (T + 4)) ^ (1 / 2 : ℝ) :=
      (sq_le_sq' (by linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ (q₀ : ℝ) * (T + 4))])
        hlog_bd).trans_eq (by
          rw [mul_pow, ← Real.rpow_natCast (((q₀ : ℝ) * (T + 4)) ^ (1 / 4 : ℝ)) 2,
            ← Real.rpow_mul (by positivity)]; norm_num)
    have hT4 : ((q₀ : ℝ) * (T + 4)) ^ (1 / 2 : ℝ) ≤ 2 * (q₀ : ℝ) * T ^ (1 / 2 : ℝ) :=
      (Real.rpow_le_rpow (by positivity)
        (by nlinarith [show (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 2 by nlinarith] :
          (q₀ : ℝ) * (T + 4) ≤ (2 * (q₀ : ℝ)) ^ 2 * T) (by norm_num)).trans_eq (by
          rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_natCast (2 * (q₀ : ℝ)) 2,
            ← Real.rpow_mul (by positivity)]; norm_num)
    have hT_rt : 32 * x ^ 2 * (q₀ : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (le_max_right _ _)
    rw [div_le_one (by linarith)]
    calc x ^ 2 * (Real.log ((q₀ : ℝ) * (T + 4))) ^ 2
        ≤ (32 * x ^ 2 * (q₀ : ℝ)) * T ^ (1 / 2 : ℝ) :=
          (mul_le_mul_of_nonneg_left (by linarith : (Real.log ((q₀ : ℝ) * (T + 4))) ^ 2 ≤
            32 * (q₀ : ℝ) * T ^ (1 / 2 : ℝ)) (by positivity)).trans_eq (by ring)
      _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := by gcongr
      _ = T := by rw [← Real.rpow_add (by linarith)]; norm_num
  obtain ⟨T', hT'lo, _, hexp_bd⟩ := hexp χ₀ χ.primitiveCharacter_isPrimitive hχ₀_ne x T hx2
    (by linarith)
  obtain ⟨hlow_inv, hzsum_bd⟩ := hzsum χ₀ χ.primitiveCharacter_isPrimitive hχ₀_ne
    (fun ρ hL h0 h1 ↦ hQRH.re_mem_Icc_of_primitiveCharacter_LFunction_eq_zero hχ h0 h1 hL)
    x T' hx2 (by linarith)
  have hlogx_le : Real.log x ≤ (2 / Real.log 2) * x ^ σ₀ * Real.log q := by
    have hlt := Real.log_le_rpow_div (by linarith : 0 ≤ x) (by norm_num : (0 : ℝ) < 1 / 2)
    have hx12 : x ^ (1 / 2 : ℝ) ≤ x ^ σ₀ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ_lo
    have h1 : Real.log x ≤ 2 * x ^ σ₀ := by
      linarith [show x ^ (1 / 2 : ℝ) / (1 / 2) = 2 * x ^ (1 / 2 : ℝ) by ring]
    exact (h1.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left h1_le_logq (by positivity : 0 ≤ 2 * x ^ σ₀))).trans_eq (by ring)
  have hlogq₀_x : Real.log q₀ ≤ x ^ σ₀ * Real.log q :=
    hlogq₀_le.trans (le_mul_of_one_le_left (hlog2.trans_le hlogq_ge).le hxσ_ge1)
  have hlow_x : C_low * Real.log q₀ ≤ C_low * x ^ σ₀ * Real.log q :=
    (mul_le_mul_of_nonneg_left hlogq₀_x hC_low.le).trans_eq (by ring)
  have h1_x : (1 : ℝ) ≤ (1 / Real.log 2) * x ^ σ₀ * Real.log q :=
    (h1_le_logq.trans (le_mul_of_one_le_left (by positivity) hxσ_ge1)).trans_eq (by ring)
  set Z₀ : ℂ := ∑ ρ ∈ dirichletZeroFinset χ₀ (-T') T',
    (dirichletZeroOrder χ₀ ρ : ℂ) * (x : ℂ) ^ ρ / (ρ * (ρ + 1))
  have hpsi_bd : ‖weightedPsi x χ₀‖ ≤
      (C_exp * (2 / Real.log 2 + 1 + C_low + 1 / Real.log 2) + C_low + C_high) *
        x ^ σ₀ * Real.log q := by
    have htri := norm_sub_le (weightedPsi x χ₀ + Z₀) Z₀; rw [add_sub_cancel_right] at htri
    have hz_q := hzsum_bd.trans (mul_le_mul_of_nonneg_left hlogq₀_le (by positivity))
    have hexp' := hexp_bd.trans (mul_le_mul_of_nonneg_left (by linarith :
      Real.log x + Real.log q₀ +
        (∑ ρ ∈ dirichletZeroFinset χ₀ (-1) 1, (dirichletZeroOrder χ₀ ρ : ℝ) / ‖ρ‖) +
        x ^ 2 * (Real.log ((q₀ : ℝ) * (T + 4))) ^ 2 / T ≤
        (2 / Real.log 2 + 1 + C_low + 1 / Real.log 2) * x ^ σ₀ * Real.log q) hC_exp.le)
    linarith
  have hprim_diff : ‖weightedTheta x χ - weightedTheta x χ₀‖ ≤ x ^ σ₀ * Real.log q :=
    (norm_weightedTheta_sub_primitiveCharacter_le χ (by linarith)).trans
      (le_mul_of_one_le_left (hlog2.trans_le hlogq_ge).le hxσ_ge1)
  have hpow_diff : ‖weightedTheta x χ₀ - weightedPsi x χ₀‖ ≤
      (C_diff / Real.log 2) * x ^ σ₀ * Real.log q := by
    rw [norm_sub_rev]
    have hsqrt_le : Real.sqrt x ≤ x ^ σ₀ := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hσ_lo
    have hstep : C_diff * x ^ σ₀ ≤ C_diff * x ^ σ₀ * (1 / Real.log 2 * Real.log q) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le_logq (by positivity)
    exact ((hdiff χ₀ (by linarith)).trans <|
      (mul_le_mul_of_nonneg_left hsqrt_le hC_diff.le).trans hstep).trans_eq (by ring)
  have h1 := norm_add_le (weightedTheta x χ - weightedTheta x χ₀) (weightedTheta x χ₀)
  have h2 := norm_add_le (weightedTheta x χ₀ - weightedPsi x χ₀) (weightedPsi x χ₀)
  rw [sub_add_cancel] at h1 h2; dsimp only [C_tot]; linarith
end DirichletCharacter
