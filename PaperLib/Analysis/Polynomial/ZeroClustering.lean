module

public import PaperLib.Analysis.Polynomial.Norm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Polynomial Zero-Counting Measure, Radial Localization, and Bounded-Lipschitz Discrepancy

This module develops the zero-counting distribution of univariate complex polynomials, its
Erdős--Turán discrepancy framework, and convergence to `Complex.unitCircleUniformMeasure`:
1. `Polynomial.zeroCountingMeasure` and `Polynomial.erdosTuranRatio`, with Mahler-measure $\ell^1$
   bounds and scaling invariance.
2. `Complex.circleAnnulus`, `Complex.circleSector`, `Complex.unitCircleUniformMeasure`, and
   `Polynomial.ClustersUniformlyAt` with cyclotomic and non-clustering witnesses.
3. standard Lean axioms Rosenbloom--Jensen radial bounds
   (`Polynomial.one_sub_zeroCountingMeasure_circleAnnulus_le_log_div`,
   `Polynomial.one_sub_zeroCountingMeasure_circleAnnulus_le`) and constant-`1` counterexample
   `Polynomial.not_rosenbloom_const_one`.
4. `Polynomial.HasErdosTuranAngularBound`, sharpness witness
   `Polynomial.not_hasErdosTuranAngularBound_one_tenth`, and cyclotomic bound
   `Polynomial.erdosTuranAngularBound_X_pow_sub_one`.
5. Quantitative bounded-Lipschitz discrepancy
   (`Polynomial.abs_integral_zeroCountingMeasure_sub_unitCircleUniformMeasure_le`,
   `Polynomial.abs_integral_zeroCountingMeasure_sub_unitCircleUniformMeasure_le_thirtyTwo`)
   conditional on `Polynomial.HasErdosTuranAngularBound 16`.

## Main declarations

- `Polynomial.zeroCountingMeasure`, `Polynomial.zeroCountingMeasure_def`,
  `Polynomial.isProbabilityMeasure_zeroCountingMeasure`, `Polynomial.integral_zeroCountingMeasure`,
  `Polynomial.zeroCountingMeasure_real_apply`, `Polynomial.zeroCountingMeasure_smul`.
- `Polynomial.erdosTuranRatio`, `Polynomial.erdosTuranRatio_def`,
  `Polynomial.two_le_erdosTuranRatio`, `Polynomial.one_le_erdosTuranRatio`,
  `Polynomial.erdosTuranRatio_smul`, `Polynomial.mahlerMeasure_le_l1Norm`,
  `Polynomial.mahlerMeasure_reverse_le_l1Norm`.
- `Complex.circleAnnulus`, `Complex.circleSector`, `Complex.unitCircleUniformMeasure`,
  `Complex.isProbabilityMeasure_unitCircleUniformMeasure`,
  `Complex.integral_unitCircleUniformMeasure`,
  `Complex.unitCircleUniformMeasure_real_circleSector`.
- `Polynomial.ClustersUniformlyAt`, `Polynomial.clustersUniformlyAt_def`,
  `Polynomial.clustersUniformlyAt_iff`, `Polynomial.clustersUniformlyAt_X_pow_sub_one`,
  `Polynomial.not_clustersUniformlyAt_const_X_sub_two`.
- `Polynomial.one_sub_zeroCountingMeasure_circleAnnulus_le_log_div`,
  `Polynomial.one_sub_zeroCountingMeasure_circleAnnulus_le`,
  `Polynomial.not_rosenbloom_const_one`.
- `Polynomial.HasErdosTuranAngularBound`, `Polynomial.hasErdosTuranAngularBound_def`,
  `Polynomial.hasErdosTuranAngularBound_iff`, `Polynomial.HasErdosTuranAngularBound.mono`,
  `Polynomial.not_hasErdosTuranAngularBound_one_tenth`,
  `Polynomial.erdosTuranAngularBound_X_pow_sub_one`.
- `Polynomial.abs_integral_zeroCountingMeasure_sub_unitCircleUniformMeasure_le`,
  `Polynomial.abs_integral_zeroCountingMeasure_sub_unitCircleUniformMeasure_le_thirtyTwo`.

## References

* Stamatis Dostoglou, Petros Valettas, *On the clustering of Pad\'e zeros and poles of random
  power series*, arXiv:2401.11532 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open scoped Polynomial Real ENNReal NNReal
open MeasureTheory Filter Topology

/-! ### Zero-Counting Measure and Erdős--Turán Ratio -/

namespace Polynomial

/-- The normalized zero-counting measure of a polynomial $P \in \mathbb{C}[X]$, assigning mass
$1 / \deg P$ to each root counted with multiplicity (and `0` when `P.natDegree = 0`). -/
def zeroCountingMeasure (P : ℂ[X]) : Measure ℂ :=
  if P.natDegree = 0 then 0 else ((P.natDegree : ℝ≥0∞)⁻¹) • (P.roots.map Measure.dirac).sum

/-- Unfolding equation for `Polynomial.zeroCountingMeasure`. -/
theorem zeroCountingMeasure_def (P : ℂ[X]) :
    P.zeroCountingMeasure = if P.natDegree = 0 then 0
      else ((P.natDegree : ℝ≥0∞)⁻¹) • (P.roots.map Measure.dirac).sum := rfl

@[simp, grind =]
theorem zeroCountingMeasure_of_natDegree_eq_zero {P : ℂ[X]} (hP : P.natDegree = 0) :
    P.zeroCountingMeasure = 0 := ite_eq_left hP

theorem zeroCountingMeasure_of_natDegree_ne_zero {P : ℂ[X]} (hP : P.natDegree ≠ 0) :
    P.zeroCountingMeasure = ((P.natDegree : ℝ≥0∞)⁻¹) • (P.roots.map Measure.dirac).sum :=
  ite_eq_right hP

private lemma multiset_sum_measure_apply {α : Type*} [MeasurableSpace α]
    (m : Multiset (Measure α)) (s : Set α) : m.sum s = (m.map (fun μ ↦ μ s)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons μ m ih => simp [ih]

/-- For every complex polynomial `P` with `1 ≤ P.natDegree`, `P.zeroCountingMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_zeroCountingMeasure {P : ℂ[X]} (hP : 1 ≤ P.natDegree) :
    IsProbabilityMeasure P.zeroCountingMeasure := by
  have hne0 : P.natDegree ≠ 0 := by omega
  refine ⟨?_⟩
  rw [zeroCountingMeasure_of_natDegree_ne_zero hne0, smul_apply, smul_eq_mul,
    multiset_sum_measure_apply, Multiset.map_map]
  have hmap : P.roots.map ((fun μ : Measure ℂ ↦ μ Set.univ) ∘ Measure.dirac) =
      Multiset.replicate P.roots.card (1 : ℝ≥0∞) :=
    Multiset.eq_replicate.mpr ⟨by simp, fun _ hx ↦ by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; simp⟩
  rw [hmap, Multiset.sum_replicate, nsmul_eq_mul, mul_one,
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hne0) (ENNReal.natCast_ne_top P.natDegree)]

/-- Integration against `P.zeroCountingMeasure` averages `f` over the roots of `P`. -/
theorem integral_zeroCountingMeasure (P : ℂ[X]) (f : ℂ → ℝ) :
    ∫ z, f z ∂P.zeroCountingMeasure = (P.roots.map f).sum / P.natDegree := by
  by_cases h0 : P.natDegree = 0
  · simp [h0]
  rw [zeroCountingMeasure_of_natDegree_ne_zero h0, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]; congr 1
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hint_s : Integrable f (s.map Measure.dirac).sum := by
      clear ih; induction s using Multiset.induction_on with
      | empty => simp
      | cons w t iht => simpa only [Multiset.map_cons, Multiset.sum_cons] using
          (integrable_dirac (by simp)).add_measure iht
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [integral_add_measure (integrable_dirac (by simp)) hint_s, integral_dirac, ih]

/-- Real measure of any decidable set `s : Set ℂ` under `P.zeroCountingMeasure`. -/
theorem zeroCountingMeasure_real_apply (P : ℂ[X]) (s : Set ℂ) [DecidablePred (· ∈ s)] :
    P.zeroCountingMeasure.real s = (P.roots.countP (· ∈ s) : ℝ) / P.natDegree := by
  by_cases h0 : P.natDegree = 0
  · simp [h0]
  rw [measureReal_def, zeroCountingMeasure_of_natDegree_ne_zero h0, smul_apply, smul_eq_mul,
    multiset_sum_measure_apply, Multiset.map_map, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_inv_mul]; congr 1
  have hsum : (P.roots.map ((fun μ : Measure ℂ ↦ μ s) ∘ Measure.dirac)).sum =
      (P.roots.countP (· ∈ s) : ℝ≥0∞) := by
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | cons z t ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_cons, Function.comp_apply, ih,
        Measure.dirac_apply]; by_cases hz : z ∈ s <;> simp [hz, add_comm]
  rw [hsum, ENNReal.toReal_natCast]

/-- Scaling by a nonzero complex constant leaves `Polynomial.zeroCountingMeasure` invariant. -/
theorem zeroCountingMeasure_smul {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    (c • P).zeroCountingMeasure = P.zeroCountingMeasure := by
  rw [smul_eq_C_mul]; simp only [zeroCountingMeasure_def, natDegree_C_mul hc, roots_C_mul P hc]

/-- The Erdős--Turán ratio $L(P) = \|P\|_1 / \sqrt{|a_0| |a_N|}$ of a complex polynomial. -/
def erdosTuranRatio (P : ℂ[X]) : ℝ := P.l1Norm / √(‖P.coeff 0‖ * ‖P.leadingCoeff‖)

/-- Unfolding equation for `Polynomial.erdosTuranRatio`. -/
theorem erdosTuranRatio_def (P : ℂ[X]) :
    P.erdosTuranRatio = P.l1Norm / √(‖P.coeff 0‖ * ‖P.leadingCoeff‖) := rfl

/-- The Erdős--Turán ratio is nonnegative. -/
theorem erdosTuranRatio_nonneg (P : ℂ[X]) : 0 ≤ P.erdosTuranRatio :=
  div_nonneg P.l1Norm_nonneg (Real.sqrt_nonneg _)

/-- For a polynomial `P` with `P.coeff 0 ≠ 0` and `1 ≤ P.natDegree`, `2 ≤ P.erdosTuranRatio`. -/
theorem two_le_erdosTuranRatio {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) (hdeg : 1 ≤ P.natDegree) :
    2 ≤ P.erdosTuranRatio := by
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  have ha0 : 0 < ‖P.coeff 0‖ := norm_pos_iff.mpr h0
  have haN : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP)
  have hpair : ‖P.coeff 0‖ + ‖P.leadingCoeff‖ ≤ P.l1Norm := by
    rw [P.l1Norm_eq_sum_range, leadingCoeff]
    have hsub : ({0, P.natDegree} : Finset ℕ) ⊆ Finset.range (P.natDegree + 1) := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ norm_nonneg (P.coeff k)
    rwa [Finset.sum_pair (by omega : (0 : ℕ) ≠ P.natDegree)] at hsum
  have hamgm : 2 * √(‖P.coeff 0‖ * ‖P.leadingCoeff‖) ≤ ‖P.coeff 0‖ + ‖P.leadingCoeff‖ := by
    have hsq : 0 ≤ (√‖P.coeff 0‖ - √‖P.leadingCoeff‖) ^ 2 := sq_nonneg _
    rw [Real.sqrt_mul ha0.le]; nlinarith [Real.sq_sqrt ha0.le, Real.sq_sqrt haN.le]
  rw [erdosTuranRatio_def, le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos ha0 haN))]
  exact hamgm.trans hpair

/-- Whenever `P.coeff 0 ≠ 0`, `1 ≤ P.erdosTuranRatio`. -/
theorem one_le_erdosTuranRatio {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) : 1 ≤ P.erdosTuranRatio := by
  by_cases hdeg : 1 ≤ P.natDegree
  · exact (by norm_num : (1 : ℝ) ≤ 2).trans (two_le_erdosTuranRatio h0 hdeg)
  · have hP : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    conv_rhs => rw [hP]
    rw [erdosTuranRatio_def, l1Norm_C, coeff_C_zero, leadingCoeff_C, ← sq,
      Real.sqrt_sq (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]

/-- Scaling by a nonzero complex constant preserves `Polynomial.erdosTuranRatio`. -/
theorem erdosTuranRatio_smul {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    (c • P).erdosTuranRatio = P.erdosTuranRatio := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hl1 : (c • P).l1Norm = ‖c‖ * P.l1Norm := by
    rw [l1Norm_eq_sum_of_support_subset _ (support_smul c P), l1Norm_eq_sum_support, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, norm_mul]
  have hlc : (c • P).leadingCoeff = c * P.leadingCoeff := by
    by_cases hP : P = 0 <;> simp [hP, smul_eq_C_mul, leadingCoeff_mul]
  rw [erdosTuranRatio_def, erdosTuranRatio_def, hl1, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, hlc, norm_mul, norm_mul, show ‖c‖ * ‖P.coeff 0‖ * (‖c‖ * ‖P.leadingCoeff‖) =
      ‖c‖ ^ 2 * (‖P.coeff 0‖ * ‖P.leadingCoeff‖) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le, mul_div_mul_left _ _ hc_pos.ne']

/-- Mahler's measure is bounded above by the coefficient $\ell^1$ norm. -/
theorem mahlerMeasure_le_l1Norm (P : ℂ[X]) : P.mahlerMeasure ≤ P.l1Norm :=
  P.mahlerMeasure_le_l2Norm.trans P.l2Norm_le_l1Norm

/-- The Mahler measure of `P.reverse` is bounded above by `P.l1Norm`. -/
theorem mahlerMeasure_reverse_le_l1Norm (P : ℂ[X]) : P.reverse.mahlerMeasure ≤ P.l1Norm :=
  P.reverse.mahlerMeasure_le_l2Norm.trans (by rw [P.l2Norm_reverse]; exact P.l2Norm_le_l1Norm)

end Polynomial

/-! ### Annuli, Sectors, Uniform Unit-Circle Measure, and Uniform Clustering -/

namespace Complex

/-- The open radial annulus $\{z \in \mathbb{C} : (1 - \rho) r < |z| < (1 + \rho) r\}$. -/
def circleAnnulus (r ρ : ℝ) : Set ℂ :=
  {z : ℂ | (1 - ρ) * r < ‖z‖ ∧ ‖z‖ < (1 + ρ) * r}

/-- Unfolding equation for `Complex.circleAnnulus`. -/
theorem circleAnnulus_def (r ρ : ℝ) :
    circleAnnulus r ρ = {z : ℂ | (1 - ρ) * r < ‖z‖ ∧ ‖z‖ < (1 + ρ) * r} := rfl

@[simp, grind =]
theorem mem_circleAnnulus_iff {r ρ : ℝ} {z : ℂ} :
    z ∈ circleAnnulus r ρ ↔ (1 - ρ) * r < ‖z‖ ∧ ‖z‖ < (1 + ρ) * r := Iff.rfl

/-- `Complex.circleAnnulus r ρ` is open in `ℂ`. -/
theorem isOpen_circleAnnulus (r ρ : ℝ) : IsOpen (circleAnnulus r ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- `Complex.circleAnnulus r ρ` is measurable. -/
theorem measurableSet_circleAnnulus (r ρ : ℝ) : MeasurableSet (circleAnnulus r ρ) :=
  (isOpen_circleAnnulus r ρ).measurableSet

/-- Monotonicity of `Complex.circleAnnulus` in `ρ` when `0 ≤ r`. -/
theorem circleAnnulus_mono {r ρ₁ ρ₂ : ℝ} (hr : 0 ≤ r) (hρ : ρ₁ ≤ ρ₂) :
    circleAnnulus r ρ₁ ⊆ circleAnnulus r ρ₂ := fun _ ⟨h1, h2⟩ ↦
  ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left hρ 1) hr) h1,
    lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right (add_le_add_right hρ 1) hr)⟩

/-- The half-open angular sector
$\{r e^{i t} : r > 0,\, t \in (\theta, \varphi]\}$ in $\mathbb{C}$. -/
def circleSector (θ φ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ t ∈ Set.Ioc θ φ, ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * Complex.exp (t * Complex.I)}

/-- Unfolding equation for `Complex.circleSector`. -/
theorem circleSector_def (θ φ : ℝ) :
    circleSector θ φ =
      {z : ℂ | ∃ t ∈ Set.Ioc θ φ, ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * Complex.exp (t * Complex.I)} :=
  rfl

@[simp, grind =]
theorem mem_circleSector_iff {θ φ : ℝ} {z : ℂ} :
    z ∈ circleSector θ φ ↔
      ∃ t ∈ Set.Ioc θ φ, ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * Complex.exp (t * Complex.I) := Iff.rfl

/-- `Complex.circleSector θ φ` is empty when `φ ≤ θ`. -/
theorem circleSector_empty_of_le {θ φ : ℝ} (h : φ ≤ θ) : circleSector θ φ = ∅ := by
  ext z; simp only [mem_circleSector_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun t ht ↦ absurd (ht.1.trans_le ht.2) (not_lt_of_ge h)

/-- Monotonicity of `Complex.circleSector` in its angular endpoints. -/
theorem circleSector_mono {θ₁ θ₂ φ₁ φ₂ : ℝ} (hθ : θ₂ ≤ θ₁) (hφ : φ₁ ≤ φ₂) :
    circleSector θ₁ φ₁ ⊆ circleSector θ₂ φ₂ :=
  fun _ ⟨t, ht, r, hr, hz⟩ ↦ ⟨t, ⟨hθ.trans_lt ht.1, ht.2.trans hφ⟩, r, hr, hz⟩

/-- Every `Complex.circleSector θ φ` is Borel measurable. -/
theorem measurableSet_circleSector (θ φ : ℝ) : MeasurableSet (circleSector θ φ) := by
  by_cases hle : φ ≤ θ
  · rw [circleSector_empty_of_le hle]; exact MeasurableSet.empty
  push Not at hle
  let γ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)
  have hIoi : Set.Ioi (0 : ℝ) = ⋃ m : ℕ, Set.Icc (1 / ((m : ℝ) + 1)) (m + 1) := by
    ext r; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Icc]
    refine ⟨fun hr ↦ ?_, fun ⟨m, hm1, _⟩ ↦ lt_of_lt_of_le (by positivity) hm1⟩
    obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt hr; obtain ⟨m₂, hm₂⟩ := exists_nat_ge r
    exact ⟨max m₁ m₂, le_trans (by gcongr; exact_mod_cast le_max_left m₁ m₂) hm₁.le,
      hm₂.trans (by exact_mod_cast (le_max_right m₁ m₂).trans (Nat.le_succ _))⟩
  have hIoc : Set.Ioc θ φ = ⋃ n : ℕ, Set.Icc (θ + (φ - θ) / ((n : ℝ) + 2)) φ := by
    ext t; simp only [Set.mem_Ioc, Set.mem_iUnion, Set.mem_Icc]
    refine ⟨fun ⟨ht1, ht2⟩ ↦ ?_, fun ⟨n, hn1, hn2⟩ ↦
      ⟨by have : 0 < (φ - θ) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hle) (by positivity)
          linarith, hn2⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr ht1) (sub_pos.mpr hle))
    have hdiv : (φ - θ) / ((n : ℝ) + 2) < (φ - θ) / ((n : ℝ) + 1) := by gcongr; linarith
    have hmul : (φ - θ) / ((n : ℝ) + 1) < t - θ := by
      rw [div_eq_mul_inv, mul_comm]; exact (lt_div_iff₀ (sub_pos.mpr hle)).mp (by simpa using hn)
    exact ⟨n, by linarith, ht2⟩
  have heq : circleSector θ φ = ⋃ m : ℕ, ⋃ n : ℕ, γ '' (Set.Icc (1 / ((m : ℝ) + 1)) (m + 1) ×ˢ
      Set.Icc (θ + (φ - θ) / ((n : ℝ) + 2)) φ) := by
    ext z
    simp only [mem_circleSector_iff, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨t, ht, r, hr, rfl⟩; have hr' : r ∈ Set.Ioi (0 : ℝ) := hr
      rw [hIoi, Set.mem_iUnion] at hr'; rw [hIoc, Set.mem_iUnion] at ht
      obtain ⟨m, hm⟩ := hr'; obtain ⟨n, hn⟩ := ht; exact ⟨m, n, r, t, ⟨hm, hn⟩, rfl⟩
    · rintro ⟨m, n, r, t, ⟨hm, hn⟩, rfl⟩
      exact ⟨t, hIoc ▸ Set.mem_iUnion.mpr ⟨n, hn⟩, r,
        Set.mem_Ioi.mp (hIoi ▸ Set.mem_iUnion.mpr ⟨m, hm⟩), rfl⟩
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop : Continuous γ)).measurableSet

/-- Disjointness of half-open sectors with consecutive intervals inside `(0, 2π]`. -/
theorem disjoint_circleSector {θ₁ φ₁ θ₂ φ₂ : ℝ} (h1 : 0 ≤ θ₁) (h12 : φ₁ ≤ θ₂)
    (h2 : φ₂ ≤ 2 * Real.pi) : Disjoint (circleSector θ₁ φ₁) (circleSector θ₂ φ₂) := by
  rw [Set.disjoint_left]
  rintro z ⟨t₁, ht₁, r₁, hr₁, rfl⟩ ⟨t₂, ht₂, r₂, hr₂, hz⟩
  have hr_eq : r₁ = r₂ := by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁.le,
      Real.norm_of_nonneg hr₂.le, Complex.norm_exp_ofReal_mul_I] using congrArg norm hz
  subst hr_eq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₁.ne') hz)
  have him : t₁ = t₂ + k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
  have hk_lt : k < 0 := by
    by_contra! hk0; have : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith [Real.two_pi_pos, ht₁.2, ht₂.1]
  have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
  nlinarith [Real.two_pi_pos, ht₁.1, ht₂.2]

/-- `Complex.circleSector 0 (2 * Real.pi)` covers `ℂ \ {0}`. -/
theorem circleSector_zero_two_pi : circleSector 0 (2 * Real.pi) = {z : ℂ | z ≠ 0} := by
  ext z; simp only [mem_circleSector_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, _, r, hr, rfl⟩; simp [hr.ne', Complex.exp_ne_zero]
  · intro hz; have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    by_cases harg : 0 < z.arg
    · exact ⟨z.arg, ⟨harg, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩,
        ‖z‖, hr, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
    · push Not at harg
      refine ⟨z.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩,
        ‖z‖, hr, ?_⟩
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        show (2 : ℂ) * Real.pi * Complex.I = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one, Complex.norm_mul_exp_arg_mul_I]

/-- Uniform probability measure on the unit circle $\{z \in \mathbb{C} : |z| = 1\}$. -/
def unitCircleUniformMeasure : Measure ℂ :=
  Measure.map (fun t : ℝ ↦ Complex.exp (t * Complex.I))
    ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ico 0 (2 * Real.pi)))

/-- Unfolding equation for `Complex.unitCircleUniformMeasure`. -/
theorem unitCircleUniformMeasure_def :
    unitCircleUniformMeasure = Measure.map (fun t : ℝ ↦ Complex.exp (t * Complex.I))
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ico 0 (2 * Real.pi))) := rfl

/-- `Complex.unitCircleUniformMeasure` is a probability measure. -/
theorem isProbabilityMeasure_unitCircleUniformMeasure :
    IsProbabilityMeasure unitCircleUniformMeasure := by
  refine ⟨?_⟩
  rw [unitCircleUniformMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ico, sub_zero,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top]

/-- Integration against `Complex.unitCircleUniformMeasure`. -/
theorem integral_unitCircleUniformMeasure {f : ℂ → ℝ}
    (hf : AEStronglyMeasurable f unitCircleUniformMeasure) :
    ∫ z, f z ∂unitCircleUniformMeasure =
      (2 * Real.pi)⁻¹ * ∫ t in Set.Ico 0 (2 * Real.pi), f (Complex.exp (t * Complex.I)) := by
  rw [unitCircleUniformMeasure_def, integral_map (by fun_prop) hf, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]

/-- The uniform unit-circle measure of `circleSector θ φ` for `0 ≤ θ ≤ φ ≤ 2 * π` is
`(φ - θ) / (2 * π)`. -/
theorem unitCircleUniformMeasure_real_circleSector {θ φ : ℝ} (hθ : 0 ≤ θ) (hθφ : θ ≤ φ)
    (hφ : φ ≤ 2 * Real.pi) :
    unitCircleUniformMeasure.real (circleSector θ φ) = (φ - θ) / (2 * Real.pi) := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp (t * Complex.I)
  have hpre : (Set.Ico 0 (2 * Real.pi) ∩ γ ⁻¹' circleSector θ φ) \ {(0 : ℝ)} =
      Set.Ioc θ φ \ {(2 * Real.pi)} := by
    ext t; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage,
      mem_circleSector_iff, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨ht0, ht2π⟩, s, ⟨hsθ, hsφ⟩, r, hr, hts⟩, htne0⟩
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne0)
      have hr1 : r = 1 := by
        simpa [γ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          Complex.norm_exp_ofReal_mul_I] using (congrArg norm hts).symm
      subst hr1; simp only [Complex.ofReal_one, one_mul] at hts
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hts
      have him : t = s + k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
      have hk0 : k = 0 := by
        by_contra hkne; rcases lt_or_gt_of_ne hkne with hneg | hpos
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          nlinarith [Real.two_pi_pos, hsφ.trans hφ]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
          nlinarith [Real.two_pi_pos, hθ.trans_lt hsθ]
      subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at him; subst him
      exact ⟨⟨hsθ, hsφ⟩, ht2π.ne⟩
    · rintro ⟨⟨htθ, htφ⟩, htne2π⟩; have ht0 : 0 < t := hθ.trans_lt htθ
      exact ⟨⟨⟨ht0.le, lt_of_le_of_ne (htφ.trans hφ) htne2π⟩,
        t, ⟨htθ, htφ⟩, 1, zero_lt_one, by simp [γ]⟩, ht0.ne'⟩
  have hvol : volume (Set.Ico 0 (2 * Real.pi) ∩ γ ⁻¹' circleSector θ φ) =
      ENNReal.ofReal (φ - θ) := by
    rw [← measure_sdiff_null (measure_singleton 0), hpre,
      measure_sdiff_null (measure_singleton (2 * Real.pi)), Real.volume_Ioc]
  rw [measureReal_def, unitCircleUniformMeasure_def,
    Measure.map_apply (by fun_prop) (measurableSet_circleSector θ φ), smul_apply, smul_eq_mul,
    Measure.restrict_apply ((measurableSet_circleSector θ φ).preimage (by fun_prop)),
    Set.inter_comm _ (Set.Ico 0 (2 * Real.pi)), hvol, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hθφ),
    div_eq_inv_mul, mul_comm]

end Complex

namespace Polynomial

/-- A sequence of polynomials `P : ℕ → ℂ[X]` clusters uniformly near the circle of radius `r` if
the fraction of roots in every open annulus `circleAnnulus r ρ` converges to `1` and the fraction
of roots in every sector `circleSector θ φ` (`0 ≤ θ < φ < 2 * π`) converges to
`(φ - θ) / (2 * π)`. -/
def ClustersUniformlyAt (P : ℕ → ℂ[X]) (r : ℝ) : Prop :=
  (∀ ρ > 0, Tendsto (fun m ↦ (P m).zeroCountingMeasure.real (Complex.circleAnnulus r ρ))
    atTop (𝓝 1)) ∧
  (∀ θ φ, 0 ≤ θ → θ < φ → φ < 2 * Real.pi →
    Tendsto (fun m ↦ (P m).zeroCountingMeasure.real (Complex.circleSector θ φ))
      atTop (𝓝 ((φ - θ) / (2 * Real.pi))))

/-- Unfolding equation for `Polynomial.ClustersUniformlyAt`. -/
theorem clustersUniformlyAt_def (P : ℕ → ℂ[X]) (r : ℝ) :
    ClustersUniformlyAt P r ↔
      (∀ ρ > 0, Tendsto (fun m ↦ (P m).zeroCountingMeasure.real (Complex.circleAnnulus r ρ))
        atTop (𝓝 1)) ∧
      (∀ θ φ, 0 ≤ θ → θ < φ → φ < 2 * Real.pi →
        Tendsto (fun m ↦ (P m).zeroCountingMeasure.real (Complex.circleSector θ φ))
          atTop (𝓝 ((φ - θ) / (2 * Real.pi)))) := Iff.rfl

@[simp, grind =]
theorem clustersUniformlyAt_iff (P : ℕ → ℂ[X]) (r : ℝ) :
    ClustersUniformlyAt P r ↔
      (∀ ρ > 0, Tendsto (fun m ↦ (P m).zeroCountingMeasure.real (Complex.circleAnnulus r ρ))
        atTop (𝓝 1)) ∧
      (∀ θ φ, 0 ≤ θ → θ < φ → φ < 2 * Real.pi →
        Tendsto (fun m ↦ (P m).zeroCountingMeasure.real (Complex.circleSector θ φ))
          atTop (𝓝 ((φ - θ) / (2 * Real.pi)))) := Iff.rfl

/-- `ClustersUniformlyAt` is invariant under nonzero termwise scalar multiplication. -/
theorem clustersUniformlyAt_smul {c : ℕ → ℂ} (hc : ∀ m, c m ≠ 0) (P : ℕ → ℂ[X]) (r : ℝ) :
    ClustersUniformlyAt (fun m ↦ c m • P m) r ↔ ClustersUniformlyAt P r := by
  simp only [clustersUniformlyAt_iff, zeroCountingMeasure_smul (hc _)]

/-- `ClustersUniformlyAt` is preserved under eventual equality of polynomial sequences. -/
theorem ClustersUniformlyAt.congr {P Q : ℕ → ℂ[X]} {r : ℝ} (h : ∀ᶠ m in atTop, P m = Q m)
    (hP : ClustersUniformlyAt P r) : ClustersUniformlyAt Q r :=
  ⟨fun ρ hρ ↦ (hP.1 ρ hρ).congr' (h.mono fun _ hm ↦ by simp [hm]),
    fun θ φ hθ hθφ hφ ↦ (hP.2 θ φ hθ hθφ hφ).congr' (h.mono fun _ hm ↦ by simp [hm])⟩

/-! ### Rosenbloom--Jensen Radial Concentration Bound -/

private lemma roots_reverse_of_coeff_zero_ne_zero {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) :
    P.reverse.roots = P.roots.map Inv.inv := by
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  have hne : ∀ z ∈ P.roots, z ≠ 0 := fun z hz hzx ↦ by
    subst hzx; exact h0 (by simpa [IsRoot, coeff_zero_eq_eval_zero] using (mem_roots hP).mp hz)
  have hfac : P = C P.leadingCoeff * (P.roots.map (fun z ↦ X - C z)).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  have hrev_prod : (P.roots.map (fun z ↦ X - C z)).prod.reverse =
      (P.roots.map (fun z ↦ C (-z) * (X - C z⁻¹))).prod := by
    have hm : ∀ q ∈ P.roots.map (fun z ↦ X - C z), q.Monic := fun q hq ↦ by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hq; exact monic_X_sub_C z
    rw [reverse_multiset_prod_of_monic hm, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun z hz ↦ ?_)
    have h1 : (X - C z).reverse = 1 - C z * X := by simpa using reverse_X_sub_C_pow z 1
    simp only [Function.comp_apply, h1]
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (hne z hz), C_neg, C_neg, C_1]; ring
  have hrev : P.reverse = C P.leadingCoeff * (P.roots.map (fun z ↦ C (-z) * (X - C z⁻¹))).prod :=
    by conv_lhs => rw [hfac, reverse_mul_of_domain, reverse_C, hrev_prod]
  rw [hrev]
  have hrec : ∀ (c : ℂ) (m : Multiset ℂ), c ≠ 0 → (∀ z ∈ m, z ≠ 0) →
      (C c * (m.map (fun z ↦ C (-z) * (X - C z⁻¹))).prod).roots = m.map Inv.inv := by
    intro c m hc hm; induction m using Multiset.induction_on generalizing c with
    | empty => simp
    | cons z m ih =>
      have hz0 : z ≠ 0 := hm z (Multiset.mem_cons_self _ _)
      have hm' : ∀ w ∈ m, w ≠ 0 := fun w hw ↦ hm w (Multiset.mem_cons_of_mem hw)
      have hc' : c * (-z) ≠ 0 := mul_ne_zero hc (neg_ne_zero.mpr hz0)
      have heq : C c * ((z ::ₘ m).map (fun w ↦ C (-w) * (X - C w⁻¹))).prod =
          (C (c * (-z)) * (m.map (fun w ↦ C (-w) * (X - C w⁻¹))).prod) * (X - C z⁻¹) := by
        simp only [Multiset.map_cons, Multiset.prod_cons, C_mul]; ring
      have hleft_ne : C (c * (-z)) * (m.map (fun w ↦ C (-w) * (X - C w⁻¹))).prod ≠ 0 := by
        refine mul_ne_zero (C_ne_zero.mpr hc') (Multiset.prod_ne_zero fun hq ↦ ?_)
        obtain ⟨w, hw, hzero⟩ := Multiset.mem_map.mp hq
        exact mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr (hm' w hw))) (X_sub_C_ne_zero _) hzero
      rw [heq, roots_mul (mul_ne_zero hleft_ne (X_sub_C_ne_zero _)), ih (c * (-z)) hc' hm',
        roots_X_sub_C, Multiset.map_cons, add_comm]; rfl
  exact hrec P.leadingCoeff P.roots (leadingCoeff_ne_zero.mpr hP) hne

private lemma prod_max_one_le_of_countP (m : Multiset ℂ) (p : ℂ → Prop) [DecidablePred p]
    (f : ℂ → ℝ) {c : ℝ} (hc : 1 ≤ c) (hf1 : ∀ z ∈ m, 1 ≤ f z)
    (hfc : ∀ z ∈ m, p z → c ≤ f z) : c ^ m.countP p ≤ (m.map f).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z m ih =>
    have hm1 : ∀ w ∈ m, 1 ≤ f w := fun w hw ↦ hf1 w (Multiset.mem_cons_of_mem hw)
    have ih' := ih hm1 (fun w hw hp ↦ hfc w (Multiset.mem_cons_of_mem hw) hp)
    have hprod_nonneg : 0 ≤ (m.map f).prod := Multiset.prod_nonneg fun _ hx ↦ by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx; linarith [hm1 w hw]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.countP_cons]
    by_cases hz : p z
    · simp only [hz, ↓reduceIte, pow_succ]; rw [mul_comm (f z)]
      exact mul_le_mul ih' (hfc z (Multiset.mem_cons_self _ _) hz) (by linarith) hprod_nonneg
    · simp only [hz, ↓reduceIte]
      exact (one_mul _).symm.trans_le (mul_le_mul (hf1 z (Multiset.mem_cons_self _ _)) ih'
        (by positivity) (by linarith [hf1 z (Multiset.mem_cons_self _ _)]))

private lemma countP_add_countP_not (m : Multiset ℂ) (p : ℂ → Prop) [DecidablePred p] :
    m.countP p + m.countP (fun z ↦ ¬ p z) = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z m ih =>
    simp only [Multiset.countP_cons, Multiset.card_cons]
    by_cases hz : p z <;> simp [hz] <;> omega

private lemma countP_notMem_circleAnnulus (m : Multiset ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    [DecidablePred (fun z : ℂ ↦ ¬ z ∈ Complex.circleAnnulus 1 ρ)]
    [DecidablePred (fun z : ℂ ↦ ‖z‖ ≤ 1 - ρ)] [DecidablePred (fun z : ℂ ↦ 1 + ρ ≤ ‖z‖)] :
    m.countP (fun z ↦ ¬ z ∈ Complex.circleAnnulus 1 ρ) =
      m.countP (fun z : ℂ ↦ ‖z‖ ≤ 1 - ρ) + m.countP (fun z : ℂ ↦ 1 + ρ ≤ ‖z‖) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z m ih =>
    simp only [Multiset.countP_cons, ih]
    by_cases h1 : ‖z‖ ≤ 1 - ρ
    · have h2 : ¬ (1 + ρ ≤ ‖z‖) := by linarith
      have hmem : ¬ z ∈ Complex.circleAnnulus 1 ρ := by
        simp only [Complex.mem_circleAnnulus_iff, mul_one, not_and]; intro hlt; linarith
      rw [ite_eq_left hmem, ite_eq_left h1, ite_eq_right h2, add_zero]; omega
    · by_cases h2 : 1 + ρ ≤ ‖z‖
      · have hmem : ¬ z ∈ Complex.circleAnnulus 1 ρ := by
          simp only [Complex.mem_circleAnnulus_iff, mul_one, not_and]; intro _; linarith
        rw [ite_eq_left hmem, ite_eq_right h1, ite_eq_left h2, add_zero]; omega
      · have hmem : z ∈ Complex.circleAnnulus 1 ρ := by
          simp only [Complex.mem_circleAnnulus_iff, mul_one]
          exact ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
        rw [ite_eq_right (not_not.mpr hmem), ite_eq_right h1, ite_eq_right h2]; omega

/-- **Rosenbloom--Jensen radial bound** (sharp logarithmic form): for $P \in \mathbb{C}[X]$ of
degree $N \ge 1$ with $P(0) \neq 0$ and $0 < \rho \le 1$,
$1 - \nu_P(R(1, \rho)) \le \frac{2 \log L(P)}{\log(1 + \rho) N}$. -/
theorem one_sub_zeroCountingMeasure_circleAnnulus_le_log_div {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    (hdeg : 1 ≤ P.natDegree) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    1 - P.zeroCountingMeasure.real (Complex.circleAnnulus 1 ρ) ≤
      2 * Real.log P.erdosTuranRatio / (Real.log (1 + ρ) * P.natDegree) := by
  classical
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  have hN_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  have hzero_not_root : ∀ z ∈ P.roots, z ≠ 0 := fun z hz hzx ↦ by
    subst hzx; exact h0 (by simpa [IsRoot, coeff_zero_eq_eval_zero] using (mem_roots hP).mp hz)
  let k₁ : ℕ := P.roots.countP (fun z : ℂ ↦ ‖z‖ ≤ 1 - ρ)
  let k₂ : ℕ := P.roots.countP (fun z : ℂ ↦ 1 + ρ ≤ ‖z‖)
  have hsplit : P.roots.countP (· ∈ Complex.circleAnnulus 1 ρ) + (k₁ + k₂) = P.natDegree := by
    have h1 := countP_add_countP_not P.roots (· ∈ Complex.circleAnnulus 1 ρ)
    rwa [(IsAlgClosed.splits P).natDegree_eq_card_roots.symm,
      countP_notMem_circleAnnulus P.roots hρ0] at h1
  have hcompl : 1 - P.zeroCountingMeasure.real (Complex.circleAnnulus 1 ρ) =
      ((k₁ + k₂ : ℕ) : ℝ) / P.natDegree := by
    rw [P.zeroCountingMeasure_real_apply (Complex.circleAnnulus 1 ρ), one_sub_div hN_pos.ne',
      ← show P.natDegree - P.roots.countP (· ∈ Complex.circleAnnulus 1 ρ) = k₁ + k₂ by omega,
      Nat.cast_sub (by omega)]
  have hk2 : ‖P.leadingCoeff‖ * (1 + ρ) ^ k₂ ≤ P.l1Norm := by
    have hprod := prod_max_one_le_of_countP P.roots (fun z : ℂ ↦ 1 + ρ ≤ ‖z‖)
      (fun z ↦ max 1 ‖z‖) (by linarith) (fun _ _ ↦ le_max_left 1 _)
      (fun z _ hz ↦ hz.trans (le_max_right 1 _))
    exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq
      (mahlerMeasure_eq_leadingCoeff_mul_prod_roots P).symm |>.trans P.mahlerMeasure_le_l1Norm
  have hk1 : ‖P.coeff 0‖ * (1 + ρ) ^ k₁ ≤ P.l1Norm := by
    rcases eq_or_lt_of_le hρ1 with rfl | hρ_lt
    · have hk1_zero : k₁ = 0 := by
        rw [Multiset.countP_eq_zero]; intro z hz; simp [hzero_not_root z hz]
      simp only [hk1_zero, pow_zero, mul_one]; exact P.norm_coeff_le_l1Norm 0
    · have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
      have hinv_le : 1 + ρ ≤ (1 - ρ)⁻¹ := by
        rw [le_inv_comm₀ (by linarith) h1mρ, ← one_div, le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg ρ]
      have hprod : (1 + ρ) ^ k₁ ≤ (P.roots.map (fun z ↦ max 1 ‖z⁻¹‖)).prod := by
        refine prod_max_one_le_of_countP P.roots (fun z : ℂ ↦ ‖z‖ ≤ 1 - ρ)
          (fun z ↦ max 1 ‖z⁻¹‖) (by linarith) (fun _ _ ↦ le_max_left 1 _) (fun z hz hzn ↦ ?_)
        have hinv : (1 - ρ)⁻¹ ≤ ‖z⁻¹‖ := by
          rw [norm_inv]; exact inv_anti₀ (norm_pos_iff.mpr (hzero_not_root z hz)) hzn
        exact (hinv_le.trans hinv).trans (le_max_right 1 _)
      have hrev_lc : P.reverse.leadingCoeff = P.coeff 0 := by
        rw [reverse_leadingCoeff, trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr h0)]
      have hrev_mm : P.reverse.mahlerMeasure =
          ‖P.coeff 0‖ * (P.roots.map (fun z ↦ max 1 ‖z⁻¹‖)).prod := by
        rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hrev_lc,
          roots_reverse_of_coeff_zero_ne_zero h0, Multiset.map_map]; rfl
      exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq hrev_mm.symm
        |>.trans P.mahlerMeasure_reverse_le_l1Norm
  have hdenom : 0 < ‖P.coeff 0‖ * ‖P.leadingCoeff‖ :=
    mul_pos (norm_pos_iff.mpr h0) (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP))
  have hpow : (1 + ρ) ^ (k₁ + k₂) ≤ P.erdosTuranRatio ^ 2 := by
    rw [erdosTuranRatio_def, div_pow, Real.sq_sqrt hdenom.le, le_div_iff₀ hdenom, mul_comm]
    calc (‖P.coeff 0‖ * ‖P.leadingCoeff‖) * (1 + ρ) ^ (k₁ + k₂)
        = (‖P.coeff 0‖ * (1 + ρ) ^ k₁) * (‖P.leadingCoeff‖ * (1 + ρ) ^ k₂) := by
          rw [pow_add]; ring
      _ ≤ P.l1Norm * P.l1Norm := mul_le_mul hk1 hk2 (by positivity) P.l1Norm_nonneg
      _ = P.l1Norm ^ 2 := (sq _).symm
  have hlog_pow := Real.log_le_log (pow_pos (by linarith) _) hpow
  rw [Real.log_pow, Real.log_pow, Nat.cast_add,
    show (↑(2 : ℕ) : ℝ) * Real.log P.erdosTuranRatio = 2 * Real.log P.erdosTuranRatio by norm_num]
    at hlog_pow
  have hlog1p : 0 < Real.log (1 + ρ) := Real.log_pos (by linarith)
  rw [hcompl, Nat.cast_add, div_le_div_iff₀ hN_pos (mul_pos hlog1p hN_pos)]
  calc (((k₁ : ℝ) + k₂) * (Real.log (1 + ρ) * P.natDegree))
      = (((k₁ : ℝ) + k₂) * Real.log (1 + ρ)) * P.natDegree := by ring
    _ ≤ (2 * Real.log P.erdosTuranRatio) * P.natDegree :=
        mul_le_mul_of_nonneg_right hlog_pow hN_pos.le

/-- **Rosenbloom--Jensen radial bound** (linearized denominator $\rho N$ with sharp constant $3$):
for $P \in \mathbb{C}[X]$ of degree $N \ge 1$ with $P(0) \neq 0$ and $0 < \rho \le 1$,
$1 - \nu_P(R(1, \rho)) \le \frac{3 \log L(P)}{\rho N}$. -/
theorem one_sub_zeroCountingMeasure_circleAnnulus_le {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    (hdeg : 1 ≤ P.natDegree) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    1 - P.zeroCountingMeasure.real (Complex.circleAnnulus 1 ρ) ≤
      3 * Real.log P.erdosTuranRatio / (ρ * P.natDegree) := by
  refine (one_sub_zeroCountingMeasure_circleAnnulus_le_log_div h0 hdeg hρ0 hρ1).trans ?_
  have hlogL : 0 ≤ Real.log P.erdosTuranRatio := Real.log_nonneg (one_le_erdosTuranRatio h0)
  have hN_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  have hlog1p : 0 < Real.log (1 + ρ) := Real.log_pos (by linarith)
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h23 : 2 * ρ ≤ 3 * Real.log (1 + ρ) := by
    rcases eq_or_lt_of_le hρ1 with rfl | hρ_lt
    · rw [one_add_one_eq_two]; linarith
    · have hconc := strictConcaveOn_log_Ioi.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
        (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num) (sub_pos.mpr hρ_lt) hρ0 (by ring)
      simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
      rw [show (1 - ρ) * 1 + ρ * 2 = 1 + ρ by ring] at hconc; nlinarith
  rw [div_le_div_iff₀ (mul_pos hlog1p hN_pos) (mul_pos hρ0 hN_pos)]
  calc 2 * Real.log P.erdosTuranRatio * (ρ * P.natDegree)
      = Real.log P.erdosTuranRatio * P.natDegree * (2 * ρ) := by ring
    _ ≤ Real.log P.erdosTuranRatio * P.natDegree * (3 * Real.log (1 + ρ)) :=
        mul_le_mul_of_nonneg_left h23 (mul_nonneg hlogL hN_pos.le)
    _ = 3 * Real.log P.erdosTuranRatio * (Real.log (1 + ρ) * P.natDegree) := by ring

/-- Counterexample refuting the informal constant-$1$ denominator $\rho N$ claim in Rosenbloom's
radial bound: at $P(X) = X - 2$ and $\rho = 1$, $1 - \nu_P(R(1, 1)) = 1 > \log L(P)$. -/
theorem not_rosenbloom_const_one :
    ¬ (∀ (P : ℂ[X]) (ρ : ℝ), P.coeff 0 ≠ 0 → 1 ≤ P.natDegree → 0 < ρ → ρ ≤ 1 →
      1 - P.zeroCountingMeasure.real (Complex.circleAnnulus 1 ρ) ≤
        Real.log P.erdosTuranRatio / (ρ * P.natDegree)) := by
  intro h; let P : ℂ[X] := X - C (2 : ℂ)
  have hdeg1 : P.natDegree = 1 := natDegree_X_sub_C 2
  have hbound := h P 1 (by simp [P]) (by rw [hdeg1]) zero_lt_one le_rfl
  have hnot : (2 : ℂ) ∉ Complex.circleAnnulus 1 1 := by
    simp only [Complex.mem_circleAnnulus_iff, mul_one, not_and]; intro _; norm_num
  have hreal0 : P.zeroCountingMeasure.real (Complex.circleAnnulus 1 1) = 0 := by
    classical
    rw [P.zeroCountingMeasure_real_apply, show P.roots = (2 : ℂ) ::ₘ 0 by simp [P],
      Multiset.countP_cons, Multiset.countP_zero, ite_eq_right hnot]; simp
  have hl1 : P.l1Norm = 3 := by
    rw [P.l1Norm_eq_sum_range, hdeg1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [P]; norm_num
  have hratio : P.erdosTuranRatio = 3 / √2 := by
    rw [erdosTuranRatio_def, hl1, show P.leadingCoeff = 1 from (monic_X_sub_C (2 : ℂ)).leadingCoeff,
      show P.coeff 0 = -2 by simp [P]]; simp
  have hlog_lt : Real.log (3 / √2) < 1 := by
    have hexp : 2.7 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (3 / √2) ^ 2 < (Real.exp 1) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
    have hlt : 3 / √2 < Real.exp 1 := by
      nlinarith [Real.exp_pos 1, show (0 : ℝ) ≤ 3 / √2 by positivity]
    exact (Real.log_lt_log (by positivity) hlt).trans_eq (Real.log_exp 1)
  rw [hreal0, sub_zero, hratio, hdeg1, Nat.cast_one, one_mul, div_one] at hbound; linarith

/-! ### Erdős--Turán Angular Discrepancy Interface and Witnesses -/

/-- Canonical Erdős--Turán angular discrepancy hypothesis with constant `C`: for every polynomial
`P : ℂ[X]` with `P.coeff 0 ≠ 0` and `1 ≤ P.natDegree`, and every sector `0 ≤ θ < φ < 2 * π`,
$|(\varphi - \theta)/(2\pi) - \nu_P(S(\theta, \varphi))| \le C \sqrt{\log L(P) / \deg P}$. -/
def HasErdosTuranAngularBound (C : ℝ) : Prop :=
  ∀ (P : ℂ[X]), P.coeff 0 ≠ 0 → 1 ≤ P.natDegree → ∀ θ φ : ℝ,
    0 ≤ θ → θ < φ → φ < 2 * Real.pi →
      |(φ - θ) / (2 * Real.pi) - P.zeroCountingMeasure.real (Complex.circleSector θ φ)| ≤
        C * Real.sqrt (Real.log P.erdosTuranRatio / P.natDegree)

/-- Unfolding equation for `Polynomial.HasErdosTuranAngularBound`. -/
theorem hasErdosTuranAngularBound_def (C : ℝ) :
    HasErdosTuranAngularBound C ↔
      ∀ (P : ℂ[X]), P.coeff 0 ≠ 0 → 1 ≤ P.natDegree → ∀ θ φ : ℝ,
        0 ≤ θ → θ < φ → φ < 2 * Real.pi →
          |(φ - θ) / (2 * Real.pi) - P.zeroCountingMeasure.real (Complex.circleSector θ φ)| ≤
            C * Real.sqrt (Real.log P.erdosTuranRatio / P.natDegree) := Iff.rfl

@[simp, grind =]
theorem hasErdosTuranAngularBound_iff (C : ℝ) :
    HasErdosTuranAngularBound C ↔
      ∀ (P : ℂ[X]), P.coeff 0 ≠ 0 → 1 ≤ P.natDegree → ∀ θ φ : ℝ,
        0 ≤ θ → θ < φ → φ < 2 * Real.pi →
          |(φ - θ) / (2 * Real.pi) - P.zeroCountingMeasure.real (Complex.circleSector θ φ)| ≤
            C * Real.sqrt (Real.log P.erdosTuranRatio / P.natDegree) := Iff.rfl

/-- Monotonicity of `HasErdosTuranAngularBound` in the constant `C`. -/
theorem HasErdosTuranAngularBound.mono {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (h : HasErdosTuranAngularBound C₁) : HasErdosTuranAngularBound C₂ :=
  fun P h0 hdeg θ φ hθ hθφ hφ ↦
    (h P h0 hdeg θ φ hθ hθφ hφ).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))

/-- Extension of `HasErdosTuranAngularBound` to the endpoint `φ = 2 * π`. -/
theorem HasErdosTuranAngularBound.bound_le_two_pi {C : ℝ} (hC : 0 ≤ C)
    (h : HasErdosTuranAngularBound C) {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) (hdeg : 1 ≤ P.natDegree)
    {θ φ : ℝ} (hθ : 0 ≤ θ) (hθφ : θ < φ) (hφ : φ ≤ 2 * Real.pi) :
    |(φ - θ) / (2 * Real.pi) - P.zeroCountingMeasure.real (Complex.circleSector θ φ)| ≤
      C * Real.sqrt (Real.log P.erdosTuranRatio / P.natDegree) := by
  classical
  rcases eq_or_lt_of_le hφ with rfl | hφ_lt
  · have hP : P ≠ 0 := fun hp ↦ h0 (by simp [hp])
    have hzero_not_root : (0 : ℂ) ∉ P.roots := fun hz ↦
      h0 (by simpa [IsRoot, coeff_zero_eq_eval_zero] using (mem_roots hP).mp hz)
    have hfull : P.zeroCountingMeasure.real (Complex.circleSector 0 (2 * Real.pi)) = 1 := by
      rw [Complex.circleSector_zero_two_pi, P.zeroCountingMeasure_real_apply]
      have hcnt : P.roots.countP (· ∈ ({z : ℂ | z ≠ 0})) = P.roots.card := by
        rw [Multiset.countP_eq_card_filter, Multiset.filter_eq_self.mpr]
        exact fun z hz hzx ↦ hzero_not_root (hzx ▸ hz)
      rw [hcnt, (IsAlgClosed.splits P).natDegree_eq_card_roots.symm,
        div_self (Nat.cast_ne_zero.mpr (by omega))]
    rcases eq_or_lt_of_le hθ with rfl | hθ_pos
    · rw [sub_zero, div_self Real.two_pi_pos.ne', hfull, sub_self, abs_zero]
      exact mul_nonneg hC (Real.sqrt_nonneg _)
    · have hunion : Complex.circleSector 0 (2 * Real.pi) =
          Complex.circleSector 0 θ ∪ Complex.circleSector θ (2 * Real.pi) := by
        ext z; simp only [Complex.mem_circleSector_iff, Set.mem_union]
        constructor
        · rintro ⟨t, ⟨ht0, ht2π⟩, r, hr, rfl⟩
          rcases le_or_gt t θ with htθ | hθt
          · exact Or.inl ⟨t, ⟨ht0, htθ⟩, r, hr, rfl⟩
          · exact Or.inr ⟨t, ⟨hθt, ht2π⟩, r, hr, rfl⟩
        · rintro (⟨t, ⟨ht0, htθ⟩, r, hr, rfl⟩ | ⟨t, ⟨hθt, ht2π⟩, r, hr, rfl⟩)
          · exact ⟨t, ⟨ht0, htθ.trans hθφ.le⟩, r, hr, rfl⟩
          · exact ⟨t, ⟨hθ_pos.trans hθt, ht2π⟩, r, hr, rfl⟩
      have : IsProbabilityMeasure P.zeroCountingMeasure :=
        isProbabilityMeasure_zeroCountingMeasure hdeg
      have hmeas : P.zeroCountingMeasure.real (Complex.circleSector 0 (2 * Real.pi)) =
          P.zeroCountingMeasure.real (Complex.circleSector 0 θ) +
            P.zeroCountingMeasure.real (Complex.circleSector θ (2 * Real.pi)) := by
        rw [hunion, measureReal_union (Complex.disjoint_circleSector le_rfl le_rfl hφ)
          (Complex.measurableSet_circleSector _ _)]
      have heq_abs : (2 * Real.pi - θ) / (2 * Real.pi) -
            P.zeroCountingMeasure.real (Complex.circleSector θ (2 * Real.pi)) =
          -((θ - 0) / (2 * Real.pi) - P.zeroCountingMeasure.real (Complex.circleSector 0 θ)) := by
        rw [sub_zero, sub_div, div_self Real.two_pi_pos.ne']; linarith [hfull, hmeas]
      rw [heq_abs, abs_neg]; exact h P h0 hdeg 0 θ le_rfl hθ_pos hθφ
  · exact h P h0 hdeg θ φ hθ hθφ hφ_lt

private lemma natDegree_X_pow_sub_one (n : ℕ) : (X ^ n - 1 : ℂ[X]).natDegree = n := by
  simpa only [C_1] using natDegree_X_pow_sub_C (1 : ℂ) (n := n)

private lemma l1Norm_X_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : (X ^ n - 1 : ℂ[X]).l1Norm = 2 := by
  have hn0 : n ≠ 0 := by omega
  rw [l1Norm_eq_sum_range, natDegree_X_pow_sub_one n]
  have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum : ∑ i ∈ Finset.range (n + 1), ‖(X ^ n - 1 : ℂ[X]).coeff i‖ =
      ∑ i ∈ ({0, n} : Finset ℕ), ‖(X ^ n - 1 : ℂ[X]).coeff i‖ := by
    refine (Finset.sum_subset hsub ?_).symm
    intro k _ hkn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkn
    simp [coeff_X_pow, coeff_one, hkn.1, hkn.2]
  rw [hsum, Finset.sum_pair hn0.symm]; simp [coeff_X_pow, coeff_one, hn0, hn0.symm]; norm_num

private lemma erdosTuranRatio_X_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (X ^ n - 1 : ℂ[X]).erdosTuranRatio = 2 := by
  have hn0 : n ≠ 0 := by omega
  rw [erdosTuranRatio_def, l1Norm_X_pow_sub_one hn, leadingCoeff, natDegree_X_pow_sub_one n]
  simp [coeff_X_pow, coeff_one, hn0, hn0.symm]

/-- Sharpness counterexample: `HasErdosTuranAngularBound (1 / 10)` fails on `X - 1`. -/
theorem not_hasErdosTuranAngularBound_one_tenth : ¬ HasErdosTuranAngularBound (1 / 10) := by
  intro h; let P : ℂ[X] := X - 1
  have hP_eq : P = X ^ 1 - 1 := by simp [P]
  have hbound := h P (by simp [P]) (by rw [hP_eq, natDegree_X_pow_sub_one 1])
    0 (3 * Real.pi / 2) le_rfl (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hnot : (1 : ℂ) ∉ Complex.circleSector 0 (3 * Real.pi / 2) := by
    rintro ⟨t, ⟨ht0, ht32⟩, r, hr, h1⟩
    have hr1 : r = 1 := by
      simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I] using (congrArg norm h1).symm
    subst hr1; simp only [Complex.ofReal_one, one_mul] at h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1.symm
    have him : t = k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
    have hk_pos : 0 < k := by
      by_contra! hk0; have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      nlinarith [Real.two_pi_pos]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    nlinarith [Real.pi_pos]
  have hreal0 : P.zeroCountingMeasure.real (Complex.circleSector 0 (3 * Real.pi / 2)) = 0 := by
    classical
    rw [P.zeroCountingMeasure_real_apply, show P.roots = (1 : ℂ) ::ₘ 0 by
      rw [show P = X - C 1 by simp [P], roots_X_sub_C]; rfl,
      Multiset.countP_cons, Multiset.countP_zero, ite_eq_right hnot]; simp
  have hlog_lt : Real.log 2 < 1 :=
    (Real.log_lt_log zero_lt_two (by linarith [Real.exp_one_gt_d9])).trans_eq (Real.log_exp 1)
  have hsqrt_lt : Real.sqrt (Real.log 2) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hpi : (3 * Real.pi / 2 - 0) / (2 * Real.pi) = 3 / 4 := by
    field_simp [Real.pi_ne_zero]; norm_num
  rw [hreal0, sub_zero, hpi, abs_of_pos (by norm_num), hP_eq, erdosTuranRatio_X_pow_sub_one le_rfl,
    natDegree_X_pow_sub_one 1, Nat.cast_one, div_one] at hbound; linarith

private lemma roots_X_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (X ^ n - 1 : ℂ[X]).roots = (Finset.range n).val.map
      (fun k : ℕ ↦ Complex.exp ((2 * Real.pi * k / n : ℝ) * Complex.I)) := by
  let ζ : ℕ → ℂ := fun k ↦ Complex.exp ((2 * Real.pi * k / n : ℝ) * Complex.I)
  have hne0 : (X ^ n - 1 : ℂ[X]) ≠ 0 := by rw [← C_1]; exact X_pow_sub_C_ne_zero hn 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinj : Set.InjOn ζ (Finset.range n) := by
    intro a ha b hb hab; rw [Finset.coe_range, Set.mem_Iio] at ha hb
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
    have him : 2 * Real.pi * (a : ℝ) / n = 2 * Real.pi * (b : ℝ) / n + m * (2 * Real.pi) := by
      simpa using congrArg Complex.im hm
    have ha_sub_b : ((a : ℝ) - b) / n = m := by
      field_simp [Real.two_pi_pos.ne', hn_pos.ne'] at him ⊢; linarith
    have hm0 : m = 0 := by
      by_contra hmne; rcases lt_or_gt_of_ne hmne with hm_neg | hm_pos
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        rw [← ha_sub_b, div_le_iff₀ hn_pos] at this
        have : (b : ℝ) < n := Nat.cast_lt.mpr hb; have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        rw [← ha_sub_b, le_div_iff₀ hn_pos] at this
        have : (a : ℝ) < n := Nat.cast_lt.mpr ha; have : (0 : ℝ) ≤ b := Nat.cast_nonneg b; linarith
    subst hm0; simp only [Int.cast_zero] at ha_sub_b
    exact_mod_cast (show (a : ℝ) = b by
      linarith [(div_eq_zero_iff.mp ha_sub_b).resolve_right hn_pos.ne'])
  have hnodup : ((Finset.range n).val.map ζ).Nodup :=
    Multiset.Nodup.map_on (fun _ ha _ hb ↦ hinj ha hb) (Finset.range n).nodup
  have hle : (Finset.range n).val.map ζ ≤ (X ^ n - 1 : ℂ[X]).roots := by
    rw [Multiset.le_iff_count]; intro z
    by_cases hz : z ∈ (Finset.range n).val.map ζ
    · rw [le_antisymm (Multiset.nodup_iff_count_le_one.mp hnodup z) (Multiset.count_pos.mpr hz)]
      obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hz
      have hroot : (X ^ n - 1 : ℂ[X]).IsRoot (ζ k) := by
        dsimp only [ζ]; simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
        rw [← Complex.exp_natCast_mul]
        have heq : (n : ℂ) * ((2 * Real.pi * k / n : ℝ) * Complex.I) =
            k * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
        rw [heq, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
      exact Multiset.count_pos.mpr ((mem_roots hne0).mpr hroot)
    · simp only [Multiset.count_eq_zero.mpr hz, zero_le]
  refine (Multiset.eq_of_le_of_card_le hle ?_).symm
  calc (X ^ n - 1 : ℂ[X]).roots.card ≤ (X ^ n - 1 : ℂ[X]).natDegree := card_roots' _
    _ = ((Finset.range n).val.map ζ).card := by
      rw [natDegree_X_pow_sub_one n, Multiset.card_map, Finset.range_val, Multiset.card_range]

private lemma abs_sub_zeroCountingMeasure_X_pow_sub_one_le {n : ℕ} (hn : 1 ≤ n) {θ φ : ℝ}
    (hθ : 0 ≤ θ) (hθφ : θ < φ) (hφ : φ < 2 * Real.pi) :
    |(φ - θ) / (2 * Real.pi) -
        (X ^ n - 1 : ℂ[X]).zeroCountingMeasure.real (Complex.circleSector θ φ)| ≤ 1 / n := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let ζ : ℕ → ℂ := fun k ↦ Complex.exp ((2 * Real.pi * k / n : ℝ) * Complex.I)
  have hmem : ∀ k < n, (ζ k ∈ Complex.circleSector θ φ) ↔
      n * θ / (2 * Real.pi) < (k : ℝ) ∧ (k : ℝ) ≤ n * φ / (2 * Real.pi) := by
    intro k hk; constructor
    · rintro ⟨t, ⟨htθ, htφ⟩, r, hr, hzk⟩
      have hr1 : r = 1 := by
        have hnr := congrArg norm hzk
        simp only [ζ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          Complex.norm_exp_ofReal_mul_I, mul_one] at hnr; exact hnr.symm
      subst hr1; simp only [Complex.ofReal_one, one_mul] at hzk
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hzk
      have him : 2 * Real.pi * k / n = t + m * (2 * Real.pi) := by
        simpa using congrArg Complex.im hm
      have hk_hi : 2 * Real.pi * (k : ℝ) / n < 2 * Real.pi := by
        rw [div_lt_iff₀ hn_pos]; have : (k : ℝ) < n := Nat.cast_lt.mpr hk; nlinarith [Real.pi_pos]
      have hk_lo : 0 ≤ 2 * Real.pi * (k : ℝ) / n := by positivity
      have hm0 : m = 0 := by
        by_contra hmne; rcases lt_or_gt_of_ne hmne with hm_neg | hm_pos
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
          have ht_lt : t < 2 * Real.pi := htφ.trans_lt hφ; nlinarith [Real.two_pi_pos]
        · have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
          nlinarith [Real.two_pi_pos, hθ.trans_lt htθ]
      subst hm0; simp only [Int.cast_zero, zero_mul, add_zero] at him; rw [← him] at htθ htφ
      exact ⟨by rw [div_lt_iff₀ Real.two_pi_pos]; rw [lt_div_iff₀ hn_pos] at htθ; linarith,
        by rw [le_div_iff₀ Real.two_pi_pos]; rw [div_le_iff₀ hn_pos] at htφ; linarith⟩
    · rintro ⟨hlo, hhi⟩; refine ⟨2 * Real.pi * k / n, ⟨?_, ?_⟩, 1, zero_lt_one, by simp [ζ]⟩
      · rw [lt_div_iff₀ hn_pos]; rw [div_lt_iff₀ Real.two_pi_pos] at hlo; linarith
      · rw [div_le_iff₀ hn_pos]; rw [le_div_iff₀ Real.two_pi_pos] at hhi; linarith
  let a : ℝ := n * θ / (2 * Real.pi); let b : ℝ := n * φ / (2 * Real.pi)
  have ha0 : 0 ≤ a := by positivity
  have hab : a < b := by dsimp [a, b]; gcongr
  have hbn : b < n := by dsimp [b]; rw [div_lt_iff₀ Real.two_pi_pos]; nlinarith
  have hfilt : (Finset.range n).filter (fun k ↦ ζ k ∈ Complex.circleSector θ φ) =
      Finset.Ioc (Nat.floor a) (Nat.floor b) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hk, hmem_k⟩; obtain ⟨hlo, hhi⟩ := (hmem k hk).mp hmem_k
      exact ⟨(Nat.floor_lt ha0).mpr hlo, Nat.le_floor hhi⟩
    · rintro ⟨hlo, hhi⟩
      have hkn : k < n := by
        have := Nat.cast_le (α := ℝ).mpr hhi; have := Nat.floor_le (ha0.trans hab.le)
        exact_mod_cast (by linarith : (k : ℝ) < n)
      exact ⟨hkn, (hmem k hkn).mpr
        ⟨(Nat.floor_lt ha0).mp hlo, (Nat.le_floor_iff (ha0.trans hab.le)).mp hhi⟩⟩
  have hcount : (X ^ n - 1 : ℂ[X]).roots.countP (· ∈ Complex.circleSector θ φ) =
      Nat.floor b - Nat.floor a := by
    rw [roots_X_pow_sub_one hn, Multiset.countP_map]
    have hfeq : Multiset.filter (fun k ↦ ζ k ∈ Complex.circleSector θ φ) (Finset.range n).val =
        ((Finset.range n).filter (fun k ↦ ζ k ∈ Complex.circleSector θ φ)).val := by
      rw [Finset.filter_val]
    change (Multiset.filter (fun k ↦ ζ k ∈ Complex.circleSector θ φ) (Finset.range n).val).card = _
    rw [hfeq, Finset.card_val, hfilt, Nat.card_Ioc]
  have hreal_eq : (X ^ n - 1 : ℂ[X]).zeroCountingMeasure.real (Complex.circleSector θ φ) =
      ((Nat.floor b : ℝ) - Nat.floor a) / n := by
    rw [zeroCountingMeasure_real_apply, hcount, natDegree_X_pow_sub_one n,
      Nat.cast_sub (Nat.floor_mono hab.le)]
  have hba : (φ - θ) / (2 * Real.pi) = (b - a) / n := by
    dsimp [a, b]; field_simp [Real.two_pi_pos.ne', hn_pos.ne']
  rw [hreal_eq, hba, ← sub_div, abs_div, abs_of_pos hn_pos, div_le_div_iff_of_pos_right hn_pos,
    abs_le]
  have := Nat.floor_le ha0; have := Nat.lt_floor_add_one a
  have := Nat.floor_le (ha0.trans hab.le); have := Nat.lt_floor_add_one b
  constructor <;> linarith

/-- Unconditional angular discrepancy witness for $X^n - 1$ ($n \ge 1$) with constant $C = 16$. -/
theorem erdosTuranAngularBound_X_pow_sub_one {n : ℕ} (hn : 1 ≤ n) {θ φ : ℝ} (hθ : 0 ≤ θ)
    (hθφ : θ < φ) (hφ : φ < 2 * Real.pi) :
    |(φ - θ) / (2 * Real.pi) -
        (X ^ n - 1 : ℂ[X]).zeroCountingMeasure.real (Complex.circleSector θ φ)| ≤
      16 * Real.sqrt (Real.log (X ^ n - 1 : ℂ[X]).erdosTuranRatio /
        (X ^ n - 1 : ℂ[X]).natDegree) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsq : (1 / (n : ℝ)) ^ 2 ≤ (16 * Real.sqrt (Real.log 2 / n)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, one_pow]
    have h1n : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have h128 : 1 / (n : ℝ) ≤ 256 * (Real.log 2 / n) := by
      rw [show 256 * (Real.log 2 / n) = (256 * Real.log 2) / n by ring,
        div_le_div_iff_of_pos_right hn_pos]; linarith
    linarith
  have h1n_le : 1 / (n : ℝ) ≤ 16 * Real.sqrt (Real.log 2 / n) := by
    have : 0 ≤ 16 * Real.sqrt (Real.log 2 / n) := by positivity
    nlinarith [show (0 : ℝ) ≤ 1 / n by positivity]
  refine (abs_sub_zeroCountingMeasure_X_pow_sub_one_le hn hθ hθφ hφ).trans ?_
  rwa [erdosTuranRatio_X_pow_sub_one hn, natDegree_X_pow_sub_one n]

/-- Positive non-vacuity witness for `ClustersUniformlyAt`: the cyclotomic sequence $X^{m + 1} - 1$
clusters uniformly at the unit circle $r = 1$. -/
theorem clustersUniformlyAt_X_pow_sub_one :
    ClustersUniformlyAt (fun m : ℕ ↦ (X ^ (m + 1) - 1 : ℂ[X])) 1 := by
  classical
  refine ⟨fun ρ hρ ↦ ?_, fun θ φ hθ hθφ hφ ↦ ?_⟩
  · have hev : ∀ m : ℕ,
        (X ^ (m + 1) - 1 : ℂ[X]).zeroCountingMeasure.real (Complex.circleAnnulus 1 ρ) = 1 := by
      intro m; let P : ℂ[X] := X ^ (m + 1) - 1
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hroots_ann : ∀ z ∈ P.roots, z ∈ Complex.circleAnnulus 1 ρ := fun z hz ↦ by
        have hP0 : P ≠ 0 := by dsimp [P]; rw [← C_1]; exact X_pow_sub_C_ne_zero hm1 1
        have hrz : z ^ (m + 1) - 1 = 0 := by simpa [P, IsRoot] using (mem_roots hP0).mp hz
        have hnz : ‖z‖ ^ (m + 1) = 1 := by rw [← norm_pow, sub_eq_zero.mp hrz, norm_one]
        have hz1 : ‖z‖ = 1 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (pow_lt_one₀ (norm_nonneg z) hlt (Nat.succ_ne_zero m)) hnz
          · exact ne_of_gt (one_lt_pow₀ hgt (Nat.succ_ne_zero m)) hnz
        simp only [Complex.mem_circleAnnulus_iff, mul_one, hz1]; exact ⟨by linarith, by linarith⟩
      rw [P.zeroCountingMeasure_real_apply, Multiset.countP_eq_card_filter,
        Multiset.filter_eq_self.mpr (fun z hz ↦ hroots_ann z hz),
        (IsAlgClosed.splits P).natDegree_eq_card_roots.symm,
        div_self (by dsimp [P]; rw [natDegree_X_pow_sub_one]; positivity)]
    exact tendsto_const_nhds.congr (fun m ↦ (hev m).symm)
  · rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun m hm ↦ ?_⟩
    have hbound := abs_sub_zeroCountingMeasure_X_pow_sub_one_le (Nat.succ_le_succ (Nat.zero_le m))
      hθ hθφ hφ
    rw [Real.dist_eq, abs_sub_comm]
    refine hbound.trans_lt ?_
    have hle : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    exact hle.trans_lt (by simpa [one_div] using hM)

/-- Negative non-vacuity witness for `ClustersUniformlyAt`: $X - 2$ does not cluster uniformly at
$r = 1$. -/
theorem not_clustersUniformlyAt_const_X_sub_two :
    ¬ ClustersUniformlyAt (fun _ : ℕ ↦ (X - C (2 : ℂ) : ℂ[X])) 1 := by
  intro h; have ht := h.1 (1 / 2) (by norm_num)
  have hconst : ∀ m : ℕ,
      (X - C (2 : ℂ) : ℂ[X]).zeroCountingMeasure.real (Complex.circleAnnulus 1 (1 / 2)) = 0 := by
    intro m; classical
    have hnot : (2 : ℂ) ∉ Complex.circleAnnulus 1 (1 / 2) := by
      simp only [Complex.mem_circleAnnulus_iff, mul_one, not_and]; intro _; norm_num
    rw [zeroCountingMeasure_real_apply, roots_X_sub_C,
      show ({(2 : ℂ)} : Multiset ℂ) = 2 ::ₘ 0 from rfl,
      Multiset.countP_cons, Multiset.countP_zero, ite_eq_right hnot]; simp
  exact zero_ne_one (tendsto_const_nhds_iff.mp (ht.congr hconst))

/-! ### Bounded-Lipschitz Discrepancy Estimate -/

private lemma dist_circle_mul_exp_le {r t s : ℝ} :
    dist ((r : ℂ) * Complex.exp (t * Complex.I)) (Complex.exp (s * Complex.I)) ≤
      |r - 1| + |t - s| := by
  rw [Complex.dist_eq, show (r : ℂ) * Complex.exp (t * Complex.I) - Complex.exp (s * Complex.I) =
      ((r - 1 : ℝ) : ℂ) * Complex.exp (t * Complex.I) +
        (Complex.exp (t * Complex.I) - Complex.exp (s * Complex.I)) by push_cast; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
  · simpa [circleMap, Complex.dist_eq, Real.dist_eq] using
      (lipschitzWith_circleMap 0 1).dist_le_mul t s

private lemma unitCircleUniformMeasure_sphere_compl :
    Complex.unitCircleUniformMeasure (Metric.sphere (0 : ℂ) 1)ᶜ = 0 := by
  rw [Complex.unitCircleUniformMeasure_def,
    Measure.map_apply (by fun_prop) Metric.isClosed_sphere.measurableSet.compl]
  have hpre : (fun t : ℝ ↦ Complex.exp (t * Complex.I)) ⁻¹' (Metric.sphere (0 : ℂ) 1)ᶜ = ∅ := by
    ext t; simp [Complex.norm_exp_ofReal_mul_I]
  simp [hpre]

private lemma unitCircleUniformMeasure_singleton_zero :
    Complex.unitCircleUniformMeasure {(0 : ℂ)} = 0 :=
  measure_mono_null (fun _ hz ↦ by simp_all) unitCircleUniformMeasure_sphere_compl

private lemma iUnion_circleSector_fin {m : ℕ} (hm : 1 ≤ m) :
    (⋃ j ∈ (Finset.univ : Finset (Fin m)),
        Complex.circleSector (2 * Real.pi * (j : ℝ) / m)
          (2 * Real.pi * ((j : ℝ) + 1) / m)) = {z : ℂ | z ≠ 0} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  ext z; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, t, _, r, hr, rfl⟩; simp [hr.ne', Complex.exp_ne_zero]
  · intro hz; have hz' : z ∈ ({w : ℂ | w ≠ 0}) := hz
    rw [← Complex.circleSector_zero_two_pi] at hz'
    obtain ⟨t, ⟨ht0, ht2π⟩, r, hr, rfl⟩ := hz'
    let q : ℝ := m * t / (2 * Real.pi)
    have hq_pos : 0 < q := by positivity
    have hq_le : q ≤ m := by dsimp [q]; rw [div_le_iff₀ Real.two_pi_pos]; nlinarith
    have hceil_pos : 1 ≤ Nat.ceil q := Nat.ceil_pos.mpr hq_pos
    have hceil_le : Nat.ceil q ≤ m := Nat.ceil_le.mpr hq_le
    let k : ℕ := Nat.ceil q - 1
    have hk_lo : (k : ℝ) < q := by by_contra! hle; have := Nat.ceil_le.mpr hle; omega
    have hk_hi : q ≤ (k : ℝ) + 1 := by
      have := Nat.le_ceil q
      rwa [← show k + 1 = Nat.ceil q by omega, Nat.cast_add, Nat.cast_one] at this
    refine ⟨⟨k, by omega⟩, t, ⟨?_, ?_⟩, r, hr, rfl⟩
    · rw [div_lt_iff₀ hm_pos]; dsimp [q] at hk_lo
      rw [lt_div_iff₀ Real.two_pi_pos] at hk_lo; linarith
    · rw [le_div_iff₀ hm_pos]; dsimp [q] at hk_hi
      rw [div_le_iff₀ Real.two_pi_pos] at hk_hi; linarith

private lemma pairwiseDisjoint_circleSector_fin {m : ℕ} (hm : 1 ≤ m) :
    (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun j ↦ Complex.circleSector (2 * Real.pi * (j : ℝ) / m)
        (2 * Real.pi * ((j : ℝ) + 1) / m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  intro j _ k _ hjk; rcases lt_or_gt_of_ne hjk with hlt | hgt
  · refine Complex.disjoint_circleSector (by positivity)
        (by gcongr; exact_mod_cast Nat.succ_le_of_lt hlt) ?_
    rw [div_le_iff₀ hm_pos]
    have : ((k : ℝ) + 1) ≤ m := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    nlinarith [Real.pi_pos]
  · refine (Complex.disjoint_circleSector (by positivity)
        (by gcongr; exact_mod_cast Nat.succ_le_of_lt hgt) ?_).symm
    rw [div_le_iff₀ hm_pos]
    have : ((j : ℝ) + 1) ≤ m := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    nlinarith [Real.pi_pos]

private lemma abs_setIntegral_sub_mul_measureReal_le {κ : Measure ℂ} [IsFiniteMeasure κ]
    {E : Set ℂ} {f : ℂ → ℝ} (hf : Integrable f κ) {ζ₀ : ℂ} {c : ℝ}
    (hc : ∀ᵐ z ∂(κ.restrict E), |f z - f ζ₀| ≤ c) :
    |∫ z in E, f z ∂κ - f ζ₀ * κ.real E| ≤ c * κ.real E := by
  have hconst : f ζ₀ * κ.real E = ∫ _z in E, f ζ₀ ∂κ := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hconst, ← integral_sub hf.integrableOn (integrableOn_const (hs := by simp))]
  have hae : ∀ᵐ z ∂(κ.restrict E), ‖f z - f ζ₀‖ ≤ c := by
    filter_upwards [hc] with z hz; simpa [Real.norm_eq_abs] using hz
  simpa [Real.norm_eq_abs, measureReal_restrict_apply, Set.univ_inter] using
    norm_integral_le_of_norm_le_const hae

/-- **Bounded-Lipschitz discrepancy bound** (conditional on `HasErdosTuranAngularBound 16`):
for $P \in \mathbb{C}[X]$ of degree $N \ge 1$ with $P(0) \neq 0$, and any bounded Lipschitz function
$f \colon \mathbb{C} \to \mathbb{R}$ with $\sup_z |f(z)| \le B$ and Lipschitz constant
$K_{\mathrm{lip}}$, $|\int f\,\mathrm{d}\nu_P - \int f\,\mathrm{d}\mu_{\mathbb{T}}| \le
31 (K_{\mathrm{lip}} + B) (\log L(P) / N)^{1/4}$. -/
theorem abs_integral_zeroCountingMeasure_sub_unitCircleUniformMeasure_le {P : ℂ[X]}
    (h0 : P.coeff 0 ≠ 0) (hdeg : 1 ≤ P.natDegree) (hET : HasErdosTuranAngularBound 16)
    {K_lip : ℝ≥0} {B : ℝ} {f : ℂ → ℝ} (hf_bdd : ∀ z, |f z| ≤ B)
    (hf_lip : LipschitzWith K_lip f) :
    |∫ z, f z ∂P.zeroCountingMeasure - ∫ z, f z ∂Complex.unitCircleUniformMeasure| ≤
      31 * ((K_lip : ℝ) + B) * (Real.log P.erdosTuranRatio / P.natDegree) ^ (1 / 4 : ℝ) := by
  let ν : Measure ℂ := P.zeroCountingMeasure; let μ : Measure ℂ := Complex.unitCircleUniformMeasure
  have : IsProbabilityMeasure ν := isProbabilityMeasure_zeroCountingMeasure hdeg
  have : IsProbabilityMeasure μ := Complex.isProbabilityMeasure_unitCircleUniformMeasure
  have hB : 0 ≤ B := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hN_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < Real.log P.erdosTuranRatio := lt_of_lt_of_le (Real.log_pos one_lt_two)
    (Real.log_le_log zero_lt_two (two_le_erdosTuranRatio h0 hdeg))
  let δ : ℝ := Real.log P.erdosTuranRatio / P.natDegree
  have hδ_pos : 0 < δ := div_pos hL_pos hN_pos
  let x : ℝ := δ ^ (1 / 4 : ℝ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hδ_pos _
  have hx_sq : x ^ 2 = Real.sqrt δ := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hδ_pos.le, Real.sqrt_eq_rpow]; norm_num
  have hx_pow4 : x ^ 4 = δ := by rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hδ_pos.le]; norm_num
  have hint_P : Integrable f ν :=
    Integrable.of_bound hf_lip.continuous.aestronglyMeasurable B (ae_of_all _ hf_bdd)
  have hint_T : Integrable f μ :=
    Integrable.of_bound hf_lip.continuous.aestronglyMeasurable B (ae_of_all _ hf_bdd)
  by_cases hcase : 1 ≤ (31 / 2 : ℝ) * x
  · have hP_le : |∫ z, f z ∂ν| ≤ B := by
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := B)
        (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z)
    have hT_le : |∫ z, f z ∂μ| ≤ B := by
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
        (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z)
    have hK : 0 ≤ (K_lip : ℝ) := K_lip.coe_nonneg
    exact (abs_sub _ _).trans (by nlinarith)
  push Not at hcase
  let m : ℕ := Nat.floor x⁻¹
  have hxinv_gt : (31 / 2 : ℝ) < x⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hx_pos]; linarith
  have hm_ge : 15 ≤ m := by rw [Nat.le_floor_iff (inv_nonneg.mpr hx_pos.le)]; linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmx_le : (m : ℝ) * x ≤ 1 := by
    rw [← le_div_iff₀ hx_pos, one_div]; exact Nat.floor_le (inv_nonneg.mpr hx_pos.le)
  have hinv_m_lt : 1 / (m : ℝ) < (16 / 15 : ℝ) * x := by
    have hm15 : (15 : ℝ) ≤ m := by exact_mod_cast hm_ge
    have hxinv_lt : x⁻¹ < (16 / 15 : ℝ) * m := (Nat.lt_floor_add_one x⁻¹).trans_le (by linarith)
    rw [div_lt_iff₀ hm_pos]
    calc 1 = x⁻¹ * x := (inv_mul_cancel₀ hx_pos.ne').symm
      _ < ((16 / 15 : ℝ) * m) * x := mul_lt_mul_of_pos_right hxinv_lt hx_pos
      _ = (16 / 15 : ℝ) * x * m := by ring
  let ρ : ℝ := 1 / (m : ℝ)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le : ρ ≤ 1 := by dsimp [ρ]; rw [div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ m)
  let A : Set ℂ := Complex.circleAnnulus 1 ρ
  have hA_meas : MeasurableSet A := Complex.measurableSet_circleAnnulus 1 ρ
  let θ : Fin m → ℝ := fun j ↦ 2 * Real.pi * (j : ℝ) / m
  let φ : Fin m → ℝ := fun j ↦ 2 * Real.pi * ((j : ℝ) + 1) / m
  let S : Fin m → Set ℂ := fun j ↦ Complex.circleSector (θ j) (φ j)
  let ζ : Fin m → ℂ := fun j ↦ Complex.exp (((θ j + φ j) / 2 : ℝ) * Complex.I)
  have hS_meas : ∀ j : Fin m, MeasurableSet (S j) := fun j ↦
    Complex.measurableSet_circleSector (θ j) (φ j)
  have hS_disj := pairwiseDisjoint_circleSector_fin (m := m) (by omega)
  have hS_cover := iUnion_circleSector_fin (m := m) (by omega)
  have hAS_disj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun j ↦ A ∩ S j) :=
    fun j hj k hk hjk ↦ (hS_disj hj hk hjk).mono Set.inter_subset_right Set.inter_subset_right
  have hA_cover : (⋃ j ∈ (Finset.univ : Finset (Fin m)), A ∩ S j) = A := by
    rw [← Set.inter_iUnion₂, hS_cover, Set.inter_eq_left]
    intro z hz hz0; simp only [A, Complex.mem_circleAnnulus_iff, mul_one, hz0, norm_zero] at hz
    have : 0 < 1 - ρ := by
      dsimp [ρ]; rw [sub_pos, div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m)
    linarith [hz.1]
  have hint_P_split :
      ∫ z, f z ∂ν = (∑ j : Fin m, ∫ z in A ∩ S j, f z ∂ν) + ∫ z in Aᶜ, f z ∂ν := by
    have hA_int : ∫ z in A, f z ∂ν = ∑ j : Fin m, ∫ z in A ∩ S j, f z ∂ν := by
      conv_lhs => rw [← hA_cover]
      exact integral_biUnion_finset Finset.univ (fun j _ ↦ hA_meas.inter (hS_meas j))
        hAS_disj fun _ _ ↦ hint_P.integrableOn
    rw [← hA_int, integral_add_compl hA_meas hint_P]
  have hint_T_split : ∫ z, f z ∂μ = ∑ j : Fin m, ∫ z in S j, f z ∂μ := by
    have hsp := integral_add_compl (MeasurableSet.singleton (0 : ℂ)) hint_T
    have hz0 : ∫ z in {(0 : ℂ)}, f z ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr unitCircleUniformMeasure_singleton_zero,
        integral_zero_measure]
    have hcompl : ({(0 : ℂ)} : Set ℂ)ᶜ = {z : ℂ | z ≠ 0} := by ext; simp
    rw [hz0, zero_add, hcompl, ← hS_cover] at hsp
    rw [← hsp, integral_biUnion_finset Finset.univ (fun j _ ↦ hS_meas j) hS_disj
      fun _ _ ↦ hint_T.integrableOn]
  have hdiff_eq :
      ∫ z, f z ∂ν - ∫ z, f z ∂μ =
        (∑ j : Fin m, (∫ z in A ∩ S j, f z ∂ν - f (ζ j) * ν.real (A ∩ S j))) +
        (∑ j : Fin m, f (ζ j) * (ν.real (A ∩ S j) - μ.real (S j))) +
        (∑ j : Fin m, (f (ζ j) * μ.real (S j) - ∫ z in S j, f z ∂μ)) +
        ∫ z in Aᶜ, f z ∂ν := by
    rw [hint_P_split, hint_T_split]; simp only [Finset.sum_sub_distrib, mul_sub]; ring
  have hterm1 : |∑ j : Fin m, (∫ z in A ∩ S j, f z ∂ν - f (ζ j) * ν.real (A ∩ S j))| ≤
      (K_lip : ℝ) * ((Real.pi + 1) / m) := by
    have hpiece : ∀ j : Fin m, |∫ z in A ∩ S j, f z ∂ν - f (ζ j) * ν.real (A ∩ S j)| ≤
        (K_lip : ℝ) * ((Real.pi + 1) / m) * ν.real (A ∩ S j) := fun j ↦ by
      refine abs_setIntegral_sub_mul_measureReal_le hint_P ?_
      filter_upwards [ae_restrict_mem (hA_meas.inter (hS_meas j))] with z ⟨hzA, hzS⟩
      simp only [A, Complex.mem_circleAnnulus_iff, mul_one] at hzA
      obtain ⟨t, ht, r, hr, rfl⟩ := hzS
      have hr_norm : r = ‖(r : ℂ) * Complex.exp (t * Complex.I)‖ := by
        simp [Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I]
      rw [← hr_norm] at hzA
      have hmid : (θ j + φ j) / 2 - θ j = Real.pi / m := by dsimp [θ, φ]; ring
      have hmid' : φ j - (θ j + φ j) / 2 = Real.pi / m := by dsimp [θ, φ]; ring
      have hdist : dist ((r : ℂ) * Complex.exp (t * Complex.I)) (ζ j) ≤ (Real.pi + 1) / m := by
        refine dist_circle_mul_exp_le.trans ?_
        have hr_d : |r - 1| ≤ 1 / (m : ℝ) := abs_le.mpr ⟨by linarith [hzA.1], by linarith [hzA.2]⟩
        have ht_d : |t - (θ j + φ j) / 2| ≤ Real.pi / m :=
          abs_le.mpr ⟨by linarith [ht.1, hmid], by linarith [ht.2, hmid']⟩
        calc |r - 1| + |t - (θ j + φ j) / 2| ≤ 1 / (m : ℝ) + Real.pi / m := add_le_add hr_d ht_d
          _ = (Real.pi + 1) / m := by ring
      have hlip := hf_lip.dist_le_mul ((r : ℂ) * Complex.exp (t * Complex.I)) (ζ j)
      rw [Real.dist_eq] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist K_lip.coe_nonneg)
    have hsum_meas : ∑ j : Fin m, ν.real (A ∩ S j) = ν.real A := by
      rw [← measureReal_biUnion_finset hAS_disj (fun j _ ↦ hA_meas.inter (hS_meas j)), hA_cover]
    calc |∑ j : Fin m, (∫ z in A ∩ S j, f z ∂ν - f (ζ j) * ν.real (A ∩ S j))|
        ≤ ∑ j : Fin m, |∫ z in A ∩ S j, f z ∂ν - f (ζ j) * ν.real (A ∩ S j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, (K_lip : ℝ) * ((Real.pi + 1) / m) * ν.real (A ∩ S j) :=
          Finset.sum_le_sum fun j _ ↦ hpiece j
      _ = (K_lip : ℝ) * ((Real.pi + 1) / m) * ν.real A := by rw [← Finset.mul_sum, hsum_meas]
      _ ≤ (K_lip : ℝ) * ((Real.pi + 1) / m) := by
          simpa using mul_le_mul_of_nonneg_left (measureReal_le_one : ν.real A ≤ 1) (by positivity)
  have hterm3 : |∑ j : Fin m, (f (ζ j) * μ.real (S j) - ∫ z in S j, f z ∂μ)| ≤
      (K_lip : ℝ) * (Real.pi / m) := by
    have hpiece : ∀ j : Fin m, |f (ζ j) * μ.real (S j) - ∫ z in S j, f z ∂μ| ≤
        (K_lip : ℝ) * (Real.pi / m) * μ.real (S j) := fun j ↦ by
      rw [abs_sub_comm]; refine abs_setIntegral_sub_mul_measureReal_le hint_T ?_
      have hsphere : ∀ᵐ z ∂(μ.restrict (S j)), z ∈ Metric.sphere (0 : ℂ) 1 :=
        ae_restrict_of_ae (ae_iff.mpr unitCircleUniformMeasure_sphere_compl)
      filter_upwards [ae_restrict_mem (hS_meas j), hsphere] with z hzS hz_sph
      obtain ⟨t, ht, r, hr, rfl⟩ := hzS
      have hr1 : r = 1 := by
        simpa [mem_sphere_zero_iff_norm, Complex.norm_real,
          Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I] using hz_sph
      subst hr1; simp only [Complex.ofReal_one, one_mul]
      have hdist : dist (Complex.exp (t * Complex.I)) (ζ j) ≤ Real.pi / m := by
        rw [Complex.dist_eq]
        have hlip := (lipschitzWith_circleMap 0 1).dist_le_mul t ((θ j + φ j) / 2)
        have hmid : (θ j + φ j) / 2 - θ j = Real.pi / m := by dsimp [θ, φ]; ring
        have hmid' : φ j - (θ j + φ j) / 2 = Real.pi / m := by dsimp [θ, φ]; ring
        have hd : ‖Complex.exp (t * Complex.I) - ζ j‖ ≤ |t - (θ j + φ j) / 2| := by
          dsimp [ζ]; simpa [circleMap, Complex.dist_eq, Real.dist_eq] using hlip
        exact hd.trans (abs_le.mpr ⟨by linarith [ht.1, hmid], by linarith [ht.2, hmid']⟩)
      have hlip := hf_lip.dist_le_mul (Complex.exp (t * Complex.I)) (ζ j)
      rw [Real.dist_eq] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist K_lip.coe_nonneg)
    have hsum_meas : ∑ j : Fin m, μ.real (S j) = 1 := by
      rw [← measureReal_biUnion_finset hS_disj (fun j _ ↦ hS_meas j), hS_cover]
      have hcompl : ({z : ℂ | z ≠ 0} : Set ℂ) = ({(0 : ℂ)} : Set ℂ)ᶜ := by ext; simp
      have hz0_real : μ.real {(0 : ℂ)} = 0 := by
        rw [measureReal_def, show μ {(0 : ℂ)} = 0 from unitCircleUniformMeasure_singleton_zero,
          ENNReal.toReal_zero]
      rw [hcompl, measureReal_compl (MeasurableSet.singleton 0), hz0_real, probReal_univ, sub_zero]
    calc |∑ j : Fin m, (f (ζ j) * μ.real (S j) - ∫ z in S j, f z ∂μ)|
        ≤ ∑ j : Fin m, |f (ζ j) * μ.real (S j) - ∫ z in S j, f z ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, (K_lip : ℝ) * (Real.pi / m) * μ.real (S j) :=
          Finset.sum_le_sum fun j _ ↦ hpiece j
      _ = (K_lip : ℝ) * (Real.pi / m) := by rw [← Finset.mul_sum, hsum_meas, mul_one]
  have hterm4 : |∫ z in Aᶜ, f z ∂ν| ≤ B * ν.real Aᶜ := by
    have hae : ∀ᵐ z ∂(ν.restrict Aᶜ), ‖f z‖ ≤ B :=
      ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z
    simpa [Real.norm_eq_abs, measureReal_restrict_apply, Set.univ_inter] using
      norm_integral_le_of_norm_le_const hae
  have hAc_nu : ν.real Aᶜ ≤ 3 * (m : ℝ) * x ^ 4 := by
    have hrj := one_sub_zeroCountingMeasure_circleAnnulus_le h0 hdeg hρ_pos hρ_le
    rw [measureReal_compl hA_meas, probReal_univ]
    have heq : 3 * Real.log P.erdosTuranRatio / (ρ * P.natDegree) = 3 * (m : ℝ) * x ^ 4 := by
      dsimp [ρ]; rw [hx_pow4]; dsimp [δ]; field_simp [hm_pos.ne', hN_pos.ne']
    exact hrj.trans_eq heq
  have hterm2 : |∑ j : Fin m, f (ζ j) * (ν.real (A ∩ S j) - μ.real (S j))| ≤
      B * (16 * (m : ℝ) * x ^ 2 + ν.real Aᶜ) := by
    have hsector_err : ∀ j : Fin m, |ν.real (S j) - μ.real (S j)| ≤ 16 * x ^ 2 := fun j ↦ by
      have hθ0 : 0 ≤ θ j := by dsimp [θ]; positivity
      have hθφ : θ j < φ j := by dsimp [θ, φ]; gcongr; linarith
      have hφ2π : φ j ≤ 2 * Real.pi := by
        dsimp [φ]; rw [div_le_iff₀ hm_pos]
        have : ((j : ℝ) + 1) ≤ m := by exact_mod_cast Nat.succ_le_of_lt j.isLt
        nlinarith [Real.pi_pos]
      have het_j := hET.bound_le_two_pi (by norm_num) h0 hdeg hθ0 hθφ hφ2π
      rw [← Complex.unitCircleUniformMeasure_real_circleSector hθ0 hθφ.le hφ2π,
        abs_sub_comm] at het_j
      simpa [ν, δ, hx_sq] using het_j
    have hsplit_j : ∀ j : Fin m,
        |ν.real (A ∩ S j) - μ.real (S j)| ≤ |ν.real (S j) - μ.real (S j)| + ν.real (S j \ A) :=
      fun j ↦ by
      have hms : ν.real (A ∩ S j) + ν.real (S j \ A) = ν.real (S j) := by
        rw [Set.inter_comm A (S j)]; exact measureReal_inter_add_sdiff hA_meas
      rw [show ν.real (A ∩ S j) - μ.real (S j) = (ν.real (S j) - μ.real (S j)) - ν.real (S j \ A)
        by linarith]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg measureReal_nonneg])
    have hsum_diff : ∑ j : Fin m, ν.real (S j \ A) ≤ ν.real Aᶜ := by
      have hdisj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
          (fun j ↦ S j \ A) :=
        fun j hj k hk hjk ↦ (hS_disj hj hk hjk).mono Set.sdiff_subset Set.sdiff_subset
      rw [← measureReal_biUnion_finset hdisj (fun j _ ↦ (hS_meas j).diff hA_meas)]
      refine measureReal_mono fun z hz ↦ ?_
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_sdiff] at hz
      exact hz.choose_spec.2
    have hsum_err : ∑ j : Fin m, |ν.real (S j) - μ.real (S j)| ≤ 16 * (m : ℝ) * x ^ 2 := by
      calc ∑ j : Fin m, |ν.real (S j) - μ.real (S j)|
          ≤ ∑ _j : Fin m, 16 * x ^ 2 := Finset.sum_le_sum fun j _ ↦ hsector_err j
        _ = 16 * (m : ℝ) * x ^ 2 := by simp; ring
    calc |∑ j : Fin m, f (ζ j) * (ν.real (A ∩ S j) - μ.real (S j))|
        ≤ ∑ j : Fin m, |f (ζ j) * (ν.real (A ∩ S j) - μ.real (S j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, B * |ν.real (A ∩ S j) - μ.real (S j)| := by
          gcongr with j; rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hf_bdd (ζ j)) (abs_nonneg _)
      _ = B * ∑ j : Fin m, |ν.real (A ∩ S j) - μ.real (S j)| := by rw [← Finset.mul_sum]
      _ ≤ B * ∑ j : Fin m, (|ν.real (S j) - μ.real (S j)| + ν.real (S j \ A)) := by
          gcongr with j; exact hsplit_j j
      _ ≤ B * (16 * (m : ℝ) * x ^ 2 + ν.real Aᶜ) := by
          rw [Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left (add_le_add hsum_err hsum_diff) hB
  have hK_coef : (2 * Real.pi + 1) / (m : ℝ) ≤ 31 * x := by
    have hpi : 2 * Real.pi + 1 ≤ 9 := by linarith [Real.pi_lt_four]
    calc (2 * Real.pi + 1) / (m : ℝ) = (2 * Real.pi + 1) * (1 / (m : ℝ)) := by ring
      _ ≤ 9 * ((16 / 15 : ℝ) * x) := mul_le_mul hpi hinv_m_lt.le (by positivity) (by norm_num)
      _ ≤ 31 * x := by linarith [hx_pos]
  have hB_coef : 16 * (m : ℝ) * x ^ 2 + 2 * ν.real Aᶜ ≤ 31 * x := by
    have hx_lt : x < 2 / 31 := by linarith
    have hm16 : 16 * (m : ℝ) * x ^ 2 ≤ 16 * x :=
      calc 16 * (m : ℝ) * x ^ 2 = 16 * ((m : ℝ) * x) * x := by ring
        _ ≤ 16 * 1 * x := by gcongr
        _ = 16 * x := by ring
    have hm6 : 6 * (m : ℝ) * x ^ 4 ≤ 6 * x ^ 3 :=
      calc 6 * (m : ℝ) * x ^ 4 = 6 * ((m : ℝ) * x) * x ^ 3 := by ring
        _ ≤ 6 * 1 * x ^ 3 := by gcongr
        _ = 6 * x ^ 3 := by ring
    have hx2 : x ^ 2 ≤ 1 / 6 := by nlinarith [hx_pos, hx_lt]
    have hx3 : 6 * x ^ 3 ≤ x :=
      calc 6 * x ^ 3 = 6 * x ^ 2 * x := by ring
        _ ≤ 6 * (1 / 6) * x := by gcongr
        _ = x := by ring
    linarith [hAc_nu, hm16, hm6, hx3]
  have hK_part : (K_lip : ℝ) * ((Real.pi + 1) / m) + (K_lip : ℝ) * (Real.pi / m) ≤
      31 * (K_lip : ℝ) * x := by
    rw [show (K_lip : ℝ) * ((Real.pi + 1) / m) + (K_lip : ℝ) * (Real.pi / m) =
      (K_lip : ℝ) * ((2 * Real.pi + 1) / m) by ring]
    exact (mul_le_mul_of_nonneg_left hK_coef K_lip.coe_nonneg).trans_eq (by ring)
  have hB_part : B * (16 * (m : ℝ) * x ^ 2 + ν.real Aᶜ) + B * ν.real Aᶜ ≤ 31 * B * x := by
    rw [show B * (16 * (m : ℝ) * x ^ 2 + ν.real Aᶜ) + B * ν.real Aᶜ =
      B * (16 * (m : ℝ) * x ^ 2 + 2 * ν.real Aᶜ) by ring]
    exact (mul_le_mul_of_nonneg_left hB_coef hB).trans_eq (by ring)
  calc |∫ z, f z ∂ν - ∫ z, f z ∂μ|
      ≤ |∑ j : Fin m, (∫ z in A ∩ S j, f z ∂ν - f (ζ j) * ν.real (A ∩ S j))| +
          |∑ j : Fin m, f (ζ j) * (ν.real (A ∩ S j) - μ.real (S j))| +
          |∑ j : Fin m, (f (ζ j) * μ.real (S j) - ∫ z in S j, f z ∂μ)| +
          |∫ z in Aᶜ, f z ∂ν| := by
        rw [hdiff_eq]
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (K_lip : ℝ) * ((Real.pi + 1) / m) + B * (16 * (m : ℝ) * x ^ 2 + ν.real Aᶜ) +
          (K_lip : ℝ) * (Real.pi / m) + B * ν.real Aᶜ :=
        add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4
    _ ≤ 31 * (K_lip : ℝ) * x + 31 * B * x := by linarith [hK_part, hB_part]
    _ = 31 * ((K_lip : ℝ) + B) * x := by ring

/-- Bounded-Lipschitz discrepancy bound with relaxed constant `32`. -/
theorem abs_integral_zeroCountingMeasure_sub_unitCircleUniformMeasure_le_thirtyTwo {P : ℂ[X]}
    (h0 : P.coeff 0 ≠ 0) (hdeg : 1 ≤ P.natDegree) (hET : HasErdosTuranAngularBound 16)
    {K_lip : ℝ≥0} {B : ℝ} {f : ℂ → ℝ} (hf_bdd : ∀ z, |f z| ≤ B)
    (hf_lip : LipschitzWith K_lip f) :
    |∫ z, f z ∂P.zeroCountingMeasure - ∫ z, f z ∂Complex.unitCircleUniformMeasure| ≤
      32 * ((K_lip : ℝ) + B) * (Real.log P.erdosTuranRatio / P.natDegree) ^ (1 / 4 : ℝ) := by
  have hB : 0 ≤ B := (abs_nonneg (f 0)).trans (hf_bdd 0)
  refine (abs_integral_zeroCountingMeasure_sub_unitCircleUniformMeasure_le
    h0 hdeg hET hf_bdd hf_lip).trans ?_
  have hKB : 0 ≤ (K_lip : ℝ) + B := add_nonneg K_lip.coe_nonneg hB
  have hrpow : 0 ≤ (Real.log P.erdosTuranRatio / P.natDegree) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (div_nonneg (Real.log_nonneg (one_le_erdosTuranRatio h0))
      (Nat.cast_nonneg _)) _
  gcongr; norm_num

end Polynomial
end
