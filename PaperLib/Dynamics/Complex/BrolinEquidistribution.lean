module

public import PaperLib.Dynamics.Complex.MandelbrotSet
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.Complex.LogarithmicPotential.PlanarPotential
import PaperLib.Dynamics.Complex.QuadraticEquilibriumMeasure
import PaperLib.Dynamics.Complex.QuadraticPreimageDecay
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Brolin's Equidistribution Theorem for Complex Quadratic Maps

This module formalizes the normalized iterated preimage measures
$\mu_{c,w,n}:= 2^{-n} \sum_{q_c^{\circ n}(z) = w} \delta_z$ (counted with multiplicity) for
complex quadratic polynomials $q_c(z) = z^2 + c$, proves Brolin's equidistribution theorem toward
the canonical equilibrium measure supported on the Julia set $\mathcal{J}(q_c)$ (H. Brolin,
*Ark. Mat.* **6** (1965), 103–144, Theorem 16.1; cf. L. Carleson and T. W. Gamelin,
*Complex Dynamics*, Springer, 1993, Theorem III.3.3), derives its backward-orbit density corollary,
and proves the base case and sharpness counterexamples at the exceptional monomial $c = 0$. All
results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Dynamics.quadraticPreimageMeasure`, `Dynamics.quadraticPreimageMeasure_def`,
  `Dynamics.isProbabilityMeasure_quadraticPreimageMeasure`,
  `Dynamics.integral_quadraticPreimageMeasure`,
  `Dynamics.quadraticPreimageMeasure_apply_eq_zero_of_disjoint`: normalized preimage probability
  measures for $q_c^{\circ n}(z) = w$.
- `Dynamics.brolin_equidistribution_quadratic`: Brolin's equidistribution theorem for $q_c$, proved
  via the dynamical Green function, Riesz–Markov–Kakutani representation, Weyl's lemma, the strong
  maximum principle, Prokhorov compactness, Montel/Jensen preimage decay in the Fatou interior,
  and the Evans–Vasilesco continuity principle.
- `Dynamics.juliaSet_subset_closure_preimage_quadraticMap`: backward-orbit density in
  $\mathcal{J}(q_c)$ for every non-exceptional $(c, w)$ with $c \neq 0 \lor w \neq 0$.
- `Dynamics.juliaSet_subset_closure_preimage_quadraticMap_zero_one`,
  `Dynamics.not_juliaSet_subset_closure_preimage_quadraticMap_zero_zero`,
  `Dynamics.not_exists_measure_equidistributed_zero_zero`: base case and sharpness
  counterexamples at $c = 0$.

## Source correspondence

- module overview of iterated quadratic preimage measures
  and Brolin's equidistribution theorem.
- `Dynamics.quadraticPreimageMeasure`,
  `Dynamics.quadraticPreimageMeasure_def`,
  `Dynamics.isProbabilityMeasure_quadraticPreimageMeasure`,
  `Dynamics.integral_quadraticPreimageMeasure`,
  `Dynamics.quadraticPreimageMeasure_apply_eq_zero_of_disjoint`.
- `Dynamics.brolin_equidistribution_quadratic`.
-
  `Dynamics.juliaSet_subset_closure_preimage_quadraticMap`.
-
  `Dynamics.juliaSet_subset_closure_preimage_quadraticMap_zero_one`,
  `Dynamics.not_juliaSet_subset_closure_preimage_quadraticMap_zero_zero`,
  `Dynamics.not_exists_measure_equidistributed_zero_zero`.

## References

* Shaosong Liu, *Fisher zeros and critical behavior for the Ising model on Sierpinski gasket*,
  arXiv:2312.05414 (2023) (source licensed under CC0 1.0).
-/

open Complex Filter MeasureTheory Metric PaperLib.Dynamics PaperLib.MeasureTheory Polynomial Set
  TopologicalSpace Topology
open scoped ContDiff ENNReal

namespace Dynamics

public section

/-! ### Normalized Preimage Measures for Complex Quadratic Polynomials -/

private lemma monic_quadraticPoly_polyIterate (c : ℂ) (n : ℕ) :
    ((Complex.quadraticPoly c).polyIterate n).Monic := by
  induction n with
  | zero =>
    rw [Polynomial.polyIterate_zero]
    exact Polynomial.monic_X
  | succ k ih =>
    rw [Polynomial.polyIterate_succ]
    exact (Complex.monic_quadraticPoly c).comp ih (by simp [Complex.natDegree_quadraticPoly])

private lemma natDegree_quadraticPoly_polyIterate (c : ℂ) (n : ℕ) :
    ((Complex.quadraticPoly c).polyIterate n).natDegree = 2 ^ n := by
  rw [Polynomial.natDegree_polyIterate, Complex.natDegree_quadraticPoly]

private lemma monic_quadraticPoly_polyIterate_sub_C (c w : ℂ) (n : ℕ) :
    ((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).Monic := by
  refine (monic_quadraticPoly_polyIterate c n).sub_of_left ?_
  refine lt_of_le_of_lt Polynomial.degree_C_le ?_
  rw [Polynomial.degree_eq_natDegree (monic_quadraticPoly_polyIterate c n).ne_zero,
    natDegree_quadraticPoly_polyIterate]
  exact_mod_cast pow_pos (by decide : 0 < 2) n

private lemma natDegree_quadraticPoly_polyIterate_sub_C (c w : ℂ) (n : ℕ) :
    ((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).natDegree = 2 ^ n := by
  rw [Polynomial.natDegree_sub_C, natDegree_quadraticPoly_polyIterate]

private lemma card_roots_quadraticPoly_polyIterate_sub_C (c w : ℂ) (n : ℕ) :
    ((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.card = 2 ^ n := by
  have hsplit := IsAlgClosed.splits ((Complex.quadraticPoly c).polyIterate n - Polynomial.C w)
  rw [← hsplit.natDegree_eq_card_roots, natDegree_quadraticPoly_polyIterate_sub_C]

private lemma mem_roots_quadraticPoly_polyIterate_sub_C {c w : ℂ} {n : ℕ} {z : ℂ} :
    z ∈ ((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots ↔
      (Complex.quadraticMap c)^[n] z = w := by
  rw [Polynomial.mem_roots (monic_quadraticPoly_polyIterate_sub_C c w n).ne_zero,
    Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero,
    Polynomial.eval_polyIterate]
  have hev : (fun y : ℂ ↦ (Complex.quadraticPoly c).eval y) = Complex.quadraticMap c := by
    ext y; exact Complex.eval_quadraticPoly c y
  rw [hev]

/-- Normalized iterated preimage measure $\mu_{c,w,n} = 2^{-n} \sum_{q_c^{\circ n}(z) = w}
\delta_z$ on $\mathbb{C}$ (counted with algebraic multiplicity) for $q_c(z) = z^2 + c$. -/
@[expose] noncomputable def quadraticPreimageMeasure (c w : ℂ) (n : ℕ) :
    MeasureTheory.Measure ℂ :=
  (((2 : ℝ≥0∞) ^ n)⁻¹) •
    (((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.map
      MeasureTheory.Measure.dirac).sum

/-- Definitional unfolding of `Dynamics.quadraticPreimageMeasure`. -/
theorem quadraticPreimageMeasure_def (c w : ℂ) (n : ℕ) :
    quadraticPreimageMeasure c w n =
      (((2 : ℝ≥0∞) ^ n)⁻¹) •
        (((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.map
          MeasureTheory.Measure.dirac).sum := rfl

private lemma multiset_sum_dirac_univ (s : Multiset ℂ) :
    (s.map MeasureTheory.Measure.dirac).sum Set.univ = (s.card : ℝ≥0∞) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp [ih, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ a), add_comm]

private lemma multiset_sum_dirac_apply_eq_zero {s : Multiset ℂ} {A : Set ℂ}
    (hs : ∀ z ∈ s, z ∉ A) :
    (s.map MeasureTheory.Measure.dirac).sum A = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a ∉ A := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)
    simp [MeasureTheory.Measure.dirac_apply, Set.indicator_of_notMem ha, ih']

private lemma integrable_multiset_sum_dirac (s : Multiset ℂ) {φ : ℂ → ℝ} (hφ : Measurable φ) :
    Integrable φ (s.map MeasureTheory.Measure.dirac).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact (integrable_dirac' hφ.stronglyMeasurable eNorm_lt_top).add_measure ih

private lemma integral_multiset_sum_dirac (s : Multiset ℂ) {φ : ℂ → ℝ} (hφ : Measurable φ) :
    ∫ z, φ z ∂(s.map MeasureTheory.Measure.dirac).sum = (s.map φ).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
      integral_add_measure (integrable_dirac' hφ.stronglyMeasurable eNorm_lt_top)
        (integrable_multiset_sum_dirac s hφ),
      integral_dirac' φ a hφ.stronglyMeasurable, ih]

/-- For every $c, w \in \mathbb{C}$ and $n \in \mathbb{N}$, `quadraticPreimageMeasure c w n` is a
Borel probability measure on $\mathbb{C}$. -/
theorem isProbabilityMeasure_quadraticPreimageMeasure (c w : ℂ) (n : ℕ) :
    IsProbabilityMeasure (quadraticPreimageMeasure c w n) := by
  refine ⟨?_⟩
  rw [quadraticPreimageMeasure_def, smul_apply, smul_eq_mul, multiset_sum_dirac_univ,
    card_roots_quadraticPoly_polyIterate_sub_C, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by simp))

private lemma integral_quadraticPreimageMeasure_of_measurable (c w : ℂ) (n : ℕ) {φ : ℂ → ℝ}
    (hφ : Measurable φ) :
    ∫ z, φ z ∂(quadraticPreimageMeasure c w n) =
      ((2 : ℝ) ^ n)⁻¹ *
        (((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.map φ).sum := by
  rw [quadraticPreimageMeasure_def, integral_smul_measure,
    integral_multiset_sum_dirac _ hφ, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_pow]
  norm_num

/-- Integration formula for `quadraticPreimageMeasure` against any continuous observable
$\varphi : \mathbb{C} \to \mathbb{R}$. -/
theorem integral_quadraticPreimageMeasure (c w : ℂ) (n : ℕ) {φ : ℂ → ℝ} (hφ : Continuous φ) :
    ∫ z, φ z ∂(quadraticPreimageMeasure c w n) =
      ((2 : ℝ) ^ n)⁻¹ *
        (((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.map φ).sum :=
  integral_quadraticPreimageMeasure_of_measurable c w n hφ.measurable

/-- A Borel subset disjoint from $\{z \in \mathbb{C} \mid q_c^{\circ n}(z) = w\}$ has zero
`quadraticPreimageMeasure c w n` mass. -/
theorem quadraticPreimageMeasure_apply_eq_zero_of_disjoint (c w : ℂ) (n : ℕ) {s : Set ℂ}
    (hs : Disjoint s {z : ℂ | (Complex.quadraticMap c)^[n] z = w}) :
    quadraticPreimageMeasure c w n s = 0 := by
  rw [quadraticPreimageMeasure_def, smul_apply, smul_eq_mul, multiset_sum_dirac_apply_eq_zero]
  · simp
  · intro z hz hzs
    exact Set.disjoint_left.mp hs hzs (mem_roots_quadraticPoly_polyIterate_sub_C.mp hz)

/-! ### Logarithmic Potentials and Distributional Laplacian of Preimage Measures -/

private lemma quadraticPreimageMeasure_compl_closedBall_eq_zero (c w : ℂ) (n : ℕ) :
    quadraticPreimageMeasure c w n
      (Metric.closedBall (0 : ℂ) (max (max ‖c‖ 2 + 1) (‖w‖ + 1)))ᶜ = 0 := by
  refine quadraticPreimageMeasure_apply_eq_zero_of_disjoint c w n
    (Set.disjoint_left.mpr fun z hz hzw ↦ ?_)
  have hle := norm_le_escapeBound_of_mem_roots_quadraticPoly_polyIterate_sub_C
    (mem_roots_quadraticPoly_polyIterate_sub_C.mpr hzw)
  exact hz (by simpa only [Metric.mem_closedBall, dist_zero_right] using hle)

private lemma norm_multiset_prod_eq (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun a ↦ ‖a‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma log_prod_multiset_norm_sub (s : Multiset ℂ) {z : ℂ} (hz : ∀ a ∈ s, z ≠ a) :
    Real.log (s.map fun a ↦ ‖z - a‖).prod = (s.map fun a ↦ Real.log ‖z - a‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have hs : ∀ b ∈ s, z ≠ b := fun b hb ↦ hz b (Multiset.mem_cons_of_mem hb)
    have hne : (s.map fun b ↦ ‖z - b‖).prod ≠ 0 := by
      intro h0
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨b, hb, hbn⟩
      exact hs b hb (sub_eq_zero.mp (norm_eq_zero.mp hbn))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Real.log_mul
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz a (Multiset.mem_cons_self a s)))) hne,
      ih hs]

private lemma preimagePotential_eq_neg_bochnerComplexLogPotential {c w : ℂ} {n : ℕ} {z : ℂ}
    (hz : (Complex.quadraticMap c)^[n] z ≠ w) :
    preimagePotential c w n z =
      -MeasureTheory.bochnerComplexLogPotential (quadraticPreimageMeasure c w n) z := by
  set P : ℂ[X] := (Complex.quadraticPoly c).polyIterate n - Polynomial.C w
  have hprod : (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod = P :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (monic_quadraticPoly_polyIterate_sub_C c w n)
      (by rw [card_roots_quadraticPoly_polyIterate_sub_C,
        natDegree_quadraticPoly_polyIterate_sub_C])
  have heval : (Complex.quadraticMap c)^[n] z - w = (P.roots.map fun a ↦ z - a).prod := by
    calc (Complex.quadraticMap c)^[n] z - w = P.eval z := by
          dsimp only [P]
          rw [Polynomial.eval_sub, Polynomial.eval_polyIterate,
            Complex.eval_quadraticPoly_eq_quadraticMap, Polynomial.eval_C]
      _ = ((P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod).eval z := by rw [hprod]
      _ = (P.roots.map fun a ↦ z - a).prod := by
          rw [Polynomial.eval_multiset_prod, Multiset.map_map]
          congr 1
          exact Multiset.map_congr rfl fun a _ ↦ by simp
  have hnorm : ‖(Complex.quadraticMap c)^[n] z - w‖ = (P.roots.map fun a ↦ ‖z - a‖).prod := by
    rw [heval, norm_multiset_prod_eq, Multiset.map_map]; rfl
  have hz_not_root : ∀ a ∈ P.roots, z ≠ a := fun a ha hza ↦ by
    subst hza; exact hz (mem_roots_quadraticPoly_polyIterate_sub_C.mp ha)
  have hmeas : Measurable (fun a : ℂ ↦ Real.log ‖z - a‖) :=
    Real.measurable_log.comp (continuous_norm.comp (continuous_const.sub continuous_id)).measurable
  rw [MeasureTheory.bochnerComplexLogPotential_def, ← integral_neg]
  simp only [neg_neg]
  rw [integral_quadraticPreimageMeasure_of_measurable c w n hmeas, preimagePotential_def, hnorm,
    log_prod_multiset_norm_sub P.roots hz_not_root]

private lemma preimagePotential_ae_eq_neg_bochnerComplexLogPotential (c w : ℂ) (n : ℕ) :
    preimagePotential c w n =ᵐ[volume]
      fun z ↦ -MeasureTheory.bochnerComplexLogPotential (quadraticPreimageMeasure c w n) z := by
  have hfin : Set.Finite {z : ℂ | (Complex.quadraticMap c)^[n] z = w} := by
    classical
    exact (Finset.finite_toSet
      ((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.toFinset).subset
      fun z hz ↦ Finset.mem_coe.mpr
        (Multiset.mem_toFinset.mpr (mem_roots_quadraticPoly_polyIterate_sub_C.mpr hz))
  have hae : ∀ᵐ z : ℂ ∂volume, (Complex.quadraticMap c)^[n] z ≠ w := by
    rw [ae_iff]; simpa only [not_not] using hfin.measure_zero volume
  exact hae.mono fun _ hz ↦ preimagePotential_eq_neg_bochnerComplexLogPotential hz

private lemma setAverage_preimagePotential_eq (c w : ℂ) (n : ℕ) (z : ℂ) (r : ℝ) :
    ⨍ ζ in Metric.ball z r, preimagePotential c w n ζ =
      ∫ ξ, logNormBallAvg r (ξ - z) ∂quadraticPreimageMeasure c w n := by
  let _ := isProbabilityMeasure_quadraticPreimageMeasure c w n
  rw [← setAverage_bochnerComplexLogPotential_eq
    (isCompact_closedBall (0 : ℂ) (max (max ‖c‖ 2 + 1) (‖w‖ + 1)))
    (quadraticPreimageMeasure_compl_closedBall_eq_zero c w n) z r]
  simp only [setAverage_eq]
  congr 1
  exact integral_congr_ae
    (ae_restrict_of_ae (preimagePotential_ae_eq_neg_bochnerComplexLogPotential c w n))

/-! ### Prokhorov Subsequence Identification and Full Equidistribution -/

private lemma norm_le_max_of_mem_filledJuliaSet_aux {c z : ℂ}
    (hz : z ∈ (Complex.quadraticPoly c).filledJuliaSet) : ‖z‖ ≤ max ‖c‖ 2 := by
  by_contra hlt
  push Not at hlt
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  have hesc := Complex.mem_escapingSet_quadraticPoly_of_max_lt hlt
  have hpos := (Polynomial.dynamicalGreen_pos_iff hd).mpr hesc
  have hzero := (Polynomial.dynamicalGreen_eq_zero_iff hd).mpr hz
  linarith

private lemma integral_abs_sub_le_of_prob {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {φ ψ : ℂ → ℝ} (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) {ε : ℝ}
    (hbound : ∀ z : ℂ, |φ z - ψ z| ≤ ε) :
    |∫ z, φ z ∂μ - ∫ z, ψ z ∂μ| ≤ ε := by
  rw [← integral_sub (hφ.integrable_of_hasCompactSupport hφs)
    (hψ.integrable_of_hasCompactSupport hψs)]
  calc |∫ z, (φ z - ψ z) ∂μ|
      ≤ ∫ z, |φ z - ψ z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _z, ε ∂μ := integral_mono
        ((hφ.sub hψ).integrable_of_hasCompactSupport (hφs.sub hψs)).abs
        (integrable_const ε) hbound
    _ = ε := by simp [Measure.real]

private lemma notMem_support_of_cutoff_integral_zero {μ : Measure ℂ} [IsFiniteMeasure μ]
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {ψ : ℂ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_nn : ∀ z, 0 ≤ ψ z)
    (hψ_one : ∀ z ∈ Metric.ball z₀ r, ψ z = 1) (hint0 : ∫ z, ψ z ∂μ = 0) :
    z₀ ∉ μ.support := by
  intro hz₀
  have hreal0 : μ.real (Metric.ball z₀ r) ≤ 0 := by
    have h1 : μ.real (Metric.ball z₀ r) = ∫ z in Metric.ball z₀ r, ψ z ∂μ := by
      have hconst : ∫ _z in Metric.ball z₀ r, (1 : ℝ) ∂μ = μ.real (Metric.ball z₀ r) := by
        simp [Measure.real]
      rw [← hconst]
      exact setIntegral_congr_fun measurableSet_ball fun z hz ↦ (hψ_one z hz).symm
    rw [h1, ← hint0]
    exact setIntegral_le_integral (hψ_cont.integrable_of_hasCompactSupport hψ_supp)
      (Eventually.of_forall hψ_nn)
  have hmeas0 : μ (Metric.ball z₀ r) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hreal0 ENNReal.toReal_nonneg)).resolve_right
      (measure_ne_top _ _)
  exact ((Measure.mem_support_iff_forall z₀).mp hz₀ (Metric.ball z₀ r)
    (Metric.ball_mem_nhds z₀ hr)).ne' hmeas0

private lemma multiset_map_sum_le_card_filter_ball (s : Multiset ℂ) {z₀ : ℂ} {r : ℝ}
    [DecidablePred (· ∈ Metric.ball z₀ r)]
    {χ : ℂ → ℝ} (hχ_le : ∀ z, χ z ≤ 1) (hχ_zero : ∀ z, z ∉ Metric.ball z₀ r → χ z = 0) :
    (s.map χ).sum ≤ ((s.filter (· ∈ Metric.ball z₀ r)).card : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    by_cases ha : a ∈ Metric.ball z₀ r
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [hχ_le a]
    · rw [Multiset.filter_cons_of_neg s ha, hχ_zero a ha, zero_add]
      exact ih

private noncomputable def boundedContinuous_of_compactSupport {φ : ℂ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) : BoundedContinuousFunction ℂ ℝ :=
  (⟨⟨φ, hφ⟩, hsupp⟩ : CompactlySupportedContinuousMap ℂ ℝ).toBoundedContinuousFunction

private lemma boundedContinuous_of_compactSupport_apply {φ : ℂ → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) (z : ℂ) :
    boundedContinuous_of_compactSupport hφ hsupp z = φ z := rfl

private lemma measure_compl_closedBall_eq_zero_of_support_subset_juliaSet {c w : ℂ}
    {μ : Measure ℂ} (hμ_supp : μ.support ⊆ juliaSet (Complex.quadraticMap c)) :
    μ (Metric.closedBall (0 : ℂ) (max (max ‖c‖ 2 + 1) (‖w‖ + 1)))ᶜ = 0 := by
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  refine measure_mono_null (compl_subset_compl.mpr fun ζ hζ ↦ ?_)
    (Measure.measure_compl_support (μ := μ))
  have hfr := Polynomial.juliaSet_eval_eq_frontier_filledJuliaSet hd
  rw [Complex.eval_quadraticPoly_eq_quadraticMap] at hfr
  have h1 := hμ_supp hζ
  rw [hfr, frontier, (Polynomial.isClosed_filledJuliaSet hd).closure_eq] at h1
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith [norm_le_max_of_mem_filledJuliaSet_aux h1.1, le_max_left (max ‖c‖ 2 + 1) (‖w‖ + 1)]

private lemma support_subseqLimit_subset_juliaSet {c w : ℂ} (hcw : c ≠ 0 ∨ w ≠ 0)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hlim : ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun k ↦ ∫ z, f z ∂quadraticPreimageMeasure c w (τ k)) atTop (𝓝 (∫ z, f z ∂μ))) :
    μ.support ⊆ juliaSet (Complex.quadraticMap c) := by
  classical
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  have hfatou_eq : fatouSet (Complex.quadraticMap c) =
      interior (Complex.quadraticPoly c).filledJuliaSet ∪
        (Complex.quadraticPoly c).escapingSet := by
    rw [← Complex.eval_quadraticPoly_eq_quadraticMap c]; exact Polynomial.fatouSet_eval_eq hd
  intro z₀ hz₀
  rw [juliaSet_def, hfatou_eq]
  have hkill : ∀ r > 0, Tendsto (fun n : ℕ ↦
      ((((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.filter
        (· ∈ Metric.ball z₀ r)).card : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) → False := by
    intro r hr hdecay
    obtain ⟨χ, hχ_sm, hχ_rng, hχ_one, hχ_supp, hχ_tsupp⟩ :=
      (isCompact_closedBall z₀ (r / 2)).exists_contDiff_cutoff Metric.isOpen_ball
        (Metric.closedBall_subset_ball (by linarith : r / 2 < r))
    have hf_lim : Tendsto (fun k ↦ ∫ z, χ z ∂quadraticPreimageMeasure c w (τ k)) atTop
        (𝓝 (∫ z, χ z ∂μ)) := hlim (boundedContinuous_of_compactSupport hχ_sm.continuous hχ_supp)
    have hupper : Tendsto (fun k ↦ ∫ z, χ z ∂quadraticPreimageMeasure c w (τ k)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ integral_nonneg fun z ↦ (hχ_rng ⟨z, rfl⟩).1) (fun k ↦ by
        rw [integral_quadraticPreimageMeasure c w (τ k) hχ_sm.continuous, Function.comp_apply,
          div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (multiset_map_sum_le_card_filter_ball _ (fun z ↦ (hχ_rng ⟨z, rfl⟩).2)
            fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hz (hχ_tsupp h))
          (by positivity)) (hdecay.comp hτ.tendsto_atTop)
    exact notMem_support_of_cutoff_integral_zero (half_pos hr) hχ_sm.continuous hχ_supp
      (fun z ↦ (hχ_rng ⟨z, rfl⟩).1)
      (fun z hz ↦ interior_subset (hχ_one (Metric.ball_subset_closedBall hz)))
      (tendsto_nhds_unique hf_lim hupper) hz₀
  rintro (hz_int | hz_esc)
  · obtain ⟨r, hr, hdecay⟩ :=
      tendsto_card_roots_ball_div_two_pow_of_mem_interior_filledJuliaSet hcw hz_int
    exact hkill r hr hdecay
  · obtain ⟨r, hr, hev⟩ :=
      eventually_countP_roots_ball_eq_zero_of_mem_escapingSet (w := w) hz_esc
    exact hkill r hr (tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by
      simp only [Metric.mem_ball] at hn; simp [hn]))

private lemma neg_bochnerComplexLogPotential_subseqLimit_eq_of_ne_zero {c w : ℂ}
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {μ : Measure ℂ}
    (hlim : ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun k ↦ ∫ z, f z ∂quadraticPreimageMeasure c w (τ k)) atTop (𝓝 (∫ z, f z ∂μ)))
    (hμ_supp : μ.support ⊆ juliaSet (Complex.quadraticMap c))
    {z : ℂ} (hz : (Complex.quadraticPoly c).dynamicalGreen z ≠ 0) :
    -MeasureTheory.bochnerComplexLogPotential μ z = (Complex.quadraticPoly c).dynamicalGreen z := by
  classical
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  have hz_esc : z ∈ (Complex.quadraticPoly c).escapingSet :=
    (Polynomial.dynamicalGreen_pos_iff hd).mp
      (lt_of_le_of_ne (Polynomial.dynamicalGreen_nonneg hd z) hz.symm)
  obtain ⟨r₁, hr₁, hev⟩ :=
    eventually_countP_roots_ball_eq_zero_of_mem_escapingSet (w := w) hz_esc
  have hz_not_supp : z ∉ μ.support := fun h ↦ by
    have hj := hμ_supp h
    rw [juliaSet_def, ← Complex.eval_quadraticPoly_eq_quadraticMap c,
      Polynomial.fatouSet_eval_eq hd] at hj
    exact hj (Or.inr hz_esc)
  obtain ⟨U, hU_nhds, hU_zero⟩ := Measure.notMem_support_iff_exists.mp hz_not_supp
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let ρ : ℝ := min 1 (min r₁ r₂)
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (lt_min hr₁ hr₂)
  let R_w : ℝ := max (max ‖c‖ 2 + 1) (‖w‖ + 1)
  let M_z : ℝ := ‖z‖ + R_w + 1
  have hρ_le_M : ρ ≤ M_z := by
    have hRw : 0 ≤ R_w := le_trans (by positivity) (le_max_right _ _)
    dsimp only [M_z]; linarith [min_le_left (1 : ℝ) (min r₁ r₂), norm_nonneg z]
  let g_fun : ℂ → ℝ := fun ζ ↦ Real.log (max ρ (min M_z ‖z - ζ‖))
  let g : BoundedContinuousFunction ℂ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g_fun
    (Continuous.log (continuous_const.max (continuous_const.min
      (continuous_norm.comp (continuous_const.sub continuous_id))))
      fun _ ↦ (hρ_pos.trans_le (le_max_left _ _)).ne')
    (max |Real.log ρ| |Real.log M_z|) (fun ζ ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have hlo : ρ ≤ max ρ (min M_z ‖z - ζ‖) := le_max_left _ _
      have hhi : max ρ (min M_z ‖z - ζ‖) ≤ M_z := max_le hρ_le_M (min_le_left _ _)
      exact ⟨by linarith [Real.log_le_log hρ_pos hlo, neg_abs_le (Real.log ρ),
          le_max_left |Real.log ρ| |Real.log M_z|],
        by linarith [Real.log_le_log (hρ_pos.trans_le hlo) hhi, le_abs_self (Real.log M_z),
          le_max_right |Real.log ρ| |Real.log M_z|]⟩)
  have hg_eq_on : ∀ ζ : ℂ, ζ ∈ Metric.closedBall (0 : ℂ) R_w → ζ ∉ Metric.ball z ρ →
      g ζ = Real.log ‖z - ζ‖ := fun ζ hζK hζb ↦ by
    change Real.log (max ρ (min M_z ‖z - ζ‖)) = Real.log ‖z - ζ‖
    rw [Metric.mem_closedBall, dist_zero_right] at hζK
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt] at hζb
    rw [min_eq_right ((norm_sub_le z ζ).trans (by dsimp only [M_z]; linarith)), max_eq_right hζb]
  have hint_μ : ∫ ζ, g ζ ∂μ = -MeasureTheory.bochnerComplexLogPotential μ z := by
    rw [MeasureTheory.bochnerComplexLogPotential_def, ← integral_neg]
    simp only [neg_neg]
    have hμ_ballρ : μ (Metric.ball z ρ) = 0 := measure_mono_null
      ((Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hball₂) hU_zero
    exact integral_congr_ae <| (Filter.Eventually.and
      (by rw [ae_iff]; exact measure_compl_closedBall_eq_zero_of_support_subset_juliaSet hμ_supp)
      (by rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hμ_ballρ)).mono
      fun _ h ↦ hg_eq_on _ h.1 h.2
  have hev_k : ∀ᶠ k in atTop,
      ∫ ζ, g ζ ∂quadraticPreimageMeasure c w (τ k) = preimagePotential c w (τ k) z := by
    filter_upwards [hτ.tendsto_atTop.eventually hev] with k hk
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil] at hk
    have hnot_root : (Complex.quadraticMap c)^[τ k] z ≠ w := fun hzw ↦
      hk z (mem_roots_quadraticPoly_polyIterate_sub_C.mpr hzw) (Metric.mem_ball_self hr₁)
    rw [preimagePotential_eq_neg_bochnerComplexLogPotential hnot_root,
      MeasureTheory.bochnerComplexLogPotential_def, ← integral_neg]
    simp only [neg_neg]
    have hball_k : quadraticPreimageMeasure c w (τ k) (Metric.ball z ρ) = 0 :=
      quadraticPreimageMeasure_apply_eq_zero_of_disjoint c w (τ k)
        (Set.disjoint_left.mpr fun ζ hζb hζw ↦
          hk ζ (mem_roots_quadraticPoly_polyIterate_sub_C.mpr hζw)
            (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hζb))
    exact integral_congr_ae <| (Filter.Eventually.and
      (by rw [ae_iff]; exact quadraticPreimageMeasure_compl_closedBall_eq_zero c w (τ k))
      (by rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hball_k)).mono
      fun _ h ↦ hg_eq_on _ h.1 h.2
  exact tendsto_nhds_unique (hint_μ ▸ hlim g)
    (((tendsto_preimagePotential_of_mem_escapingSet c w hz_esc).comp hτ.tendsto_atTop).congr'
      (hev_k.mono fun _ h ↦ h.symm))

private lemma integral_logNormBallAvg_subseqLimit_le {c w : ℂ}
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {μ : Measure ℂ}
    (hlim : ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun k ↦ ∫ z, f z ∂quadraticPreimageMeasure c w (τ k)) atTop (𝓝 (∫ z, f z ∂μ)))
    (hμ_supp : μ.support ⊆ juliaSet (Complex.quadraticMap c))
    (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ ξ, logNormBallAvg r (ξ - z) ∂μ ≤
      ⨍ ζ in Metric.ball z r, (Complex.quadraticPoly c).dynamicalGreen ζ := by
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  let R_w : ℝ := max (max ‖c‖ 2 + 1) (‖w‖ + 1)
  let K_w : Set ℂ := Metric.closedBall (0 : ℂ) R_w
  obtain ⟨χ, hχ_sm, _, hχ_one, hχ_supp, _⟩ :=
    (isCompact_closedBall (0 : ℂ) R_w).exists_contDiff_cutoff isOpen_univ (Set.subset_univ K_w)
  let h_fun : ℂ → ℝ := fun ξ ↦ χ ξ * logNormBallAvg r (ξ - z)
  let f := boundedContinuous_of_compactSupport (φ := h_fun) (hχ_sm.continuous.mul
    ((continuous_logNormBallAvg r).comp (continuous_id.sub continuous_const)))
    hχ_supp.mul_right
  have hint_μ : ∫ ξ, f ξ ∂μ = ∫ ξ, logNormBallAvg r (ξ - z) ∂μ :=
    integral_congr_ae <|
      (by rw [ae_iff]; exact measure_compl_closedBall_eq_zero_of_support_subset_juliaSet hμ_supp :
        ∀ᵐ ξ ∂μ, ξ ∈ K_w).mono fun ξ hξ ↦ by
        rw [boundedContinuous_of_compactSupport_apply]; dsimp only [h_fun]
        rw [interior_subset (hχ_one hξ), one_mul]
  have hint_k : ∀ k, ∫ ξ, f ξ ∂quadraticPreimageMeasure c w (τ k) =
      ⨍ ζ in Metric.ball z r, preimagePotential c w (τ k) ζ := fun k ↦ by
    rw [setAverage_preimagePotential_eq c w (τ k) z r]
    exact integral_congr_ae <|
      (by rw [ae_iff]; exact quadraticPreimageMeasure_compl_closedBall_eq_zero c w (τ k) :
        ∀ᵐ ξ ∂quadraticPreimageMeasure c w (τ k), ξ ∈ K_w).mono fun ξ hξ ↦ by
        rw [boundedContinuous_of_compactSupport_apply]; dsimp only [h_fun]
        rw [interior_subset (hχ_one hξ), one_mul]
  have hlhs : Tendsto (fun k ↦ ⨍ ζ in Metric.ball z r, preimagePotential c w (τ k) ζ) atTop
      (𝓝 (∫ ξ, logNormBallAvg r (ξ - z) ∂μ)) := by
    simp_rw [← hint_k, ← hint_μ]; exact hlim f
  have hvol_pos : 0 < volume.real (Metric.ball z r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne
  have _ : IsFiniteMeasure (volume.restrict (Metric.ball z r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hgreen_int : Tendsto (fun k ↦ ∫ ζ in Metric.ball z r,
      (Complex.quadraticPoly c).greenApprox (τ k) ζ) atTop
      (𝓝 (∫ ζ in Metric.ball z r, (Complex.quadraticPoly c).dynamicalGreen ζ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun ζ ↦ (Complex.quadraticPoly c).dynamicalGreen ζ + 1)
      (Eventually.of_forall fun k ↦
        (Polynomial.continuous_greenApprox _ (τ k)).aestronglyMeasurable)
      ?_
      ((((Polynomial.continuous_dynamicalGreen hd).add
        continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall z r)).mono_set Metric.ball_subset_closedBall)
      (Eventually.of_forall fun ζ ↦ (Polynomial.tendsto_greenApprox hd ζ).comp hτ.tendsto_atTop)
    filter_upwards [hτ.tendsto_atTop.eventually
      (Metric.tendstoUniformly_iff.mp (Polynomial.tendstoUniformly_greenApprox hd) 1 zero_lt_one)]
      with k hk
    refine Eventually.of_forall fun ζ ↦ ?_
    have h1 := hk ζ; rw [Real.dist_eq, abs_lt] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (Polynomial.greenApprox_nonneg _ (τ k) ζ)]
    linarith
  have hgreen_avg : Tendsto (fun k ↦ ⨍ ζ in Metric.ball z r,
      (Complex.quadraticPoly c).greenApprox (τ k) ζ) atTop
      (𝓝 (⨍ ζ in Metric.ball z r, (Complex.quadraticPoly c).dynamicalGreen ζ)) := by
    simpa only [setAverage_eq, smul_eq_mul] using
      hgreen_int.const_mul (volume.real (Metric.ball z r))⁻¹
  have hrhs : Tendsto (fun k ↦ ((2 : ℝ) ^ (τ k))⁻¹ * Real.log (1 + ‖w‖) +
      ⨍ ζ in Metric.ball z r, (Complex.quadraticPoly c).greenApprox (τ k) ζ) atTop
      (𝓝 (⨍ ζ in Metric.ball z r, (Complex.quadraticPoly c).dynamicalGreen ζ)) := by
    have hinv : Tendsto (fun k ↦ ((2 : ℝ) ^ (τ k))⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).comp hτ.tendsto_atTop
    simpa only [zero_mul, zero_add] using (hinv.mul_const (Real.log (1 + ‖w‖))).add hgreen_avg
  refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hg_int : IntegrableOn ((Complex.quadraticPoly c).greenApprox (τ k))
      (Metric.ball z r) volume :=
    ((Polynomial.continuous_greenApprox _ (τ k)).continuousOn.integrableOn_compact
      (isCompact_closedBall z r)).mono_set Metric.ball_subset_closedBall
  have hmono : ∫ ζ in Metric.ball z r, preimagePotential c w (τ k) ζ ≤
      ∫ ζ in Metric.ball z r,
        (((2 : ℝ) ^ (τ k))⁻¹ * Real.log (1 + ‖w‖) +
          (Complex.quadraticPoly c).greenApprox (τ k) ζ) :=
    integral_mono (integrableOn_preimagePotential_ball c w (τ k) z r)
      ((integrable_const (((2 : ℝ) ^ (τ k))⁻¹ * Real.log (1 + ‖w‖))).add hg_int)
      (fun ζ ↦ preimagePotential_le_greenApprox_add c w (τ k) ζ)
  rw [integral_add (integrable_const _) hg_int, setIntegral_const, smul_eq_mul] at hmono
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc (volume.real (Metric.ball z r))⁻¹ *
        ∫ ζ in Metric.ball z r, preimagePotential c w (τ k) ζ
      ≤ (volume.real (Metric.ball z r))⁻¹ *
          (volume.real (Metric.ball z r) * (((2 : ℝ) ^ (τ k))⁻¹ * Real.log (1 + ‖w‖)) +
            ∫ ζ in Metric.ball z r, (Complex.quadraticPoly c).greenApprox (τ k) ζ) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hvol_pos.le)
    _ = ((2 : ℝ) ^ (τ k))⁻¹ * Real.log (1 + ‖w‖) +
          (volume.real (Metric.ball z r))⁻¹ *
            ∫ ζ in Metric.ball z r, (Complex.quadraticPoly c).greenApprox (τ k) ζ := by
        field_simp [hvol_pos.ne']

private lemma integral_eq_quadraticEquilibriumMeasure_of_subseqLimit {c w : ℂ}
    (hcw : c ≠ 0 ∨ w ≠ 0) {τ : ℕ → ℕ} (hτ : StrictMono τ) {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hlim : ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun k ↦ ∫ z, f z ∂quadraticPreimageMeasure c w (τ k)) atTop (𝓝 (∫ z, f z ∂μ)))
    {φ : ℂ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    ∫ z, φ z ∂μ = ∫ z, φ z ∂quadraticEquilibriumMeasure c := by
  let _ := isProbabilityMeasure_quadraticEquilibriumMeasure c
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  have hzero_eq : {z : ℂ | (Complex.quadraticPoly c).dynamicalGreen z = 0} =
      (Complex.quadraticPoly c).filledJuliaSet := Set.ext fun _ ↦
    Polynomial.dynamicalGreen_eq_zero_iff hd
  have hμ_supp := support_subseqLimit_subset_juliaSet hcw hτ hlim
  have hμ_supp_fr :
      μ.support ⊆ frontier {z : ℂ | (Complex.quadraticPoly c).dynamicalGreen z = 0} := by
    rw [hzero_eq, ← Polynomial.juliaSet_eval_eq_frontier_filledJuliaSet hd,
      Complex.eval_quadraticPoly_eq_quadraticMap]
    exact hμ_supp
  have hsmooth_eq := (eq_distributional_laplacian_of_logPotential_eq_on_compl
    (Polynomial.continuous_dynamicalGreen hd) (Polynomial.dynamicalGreen_nonneg hd)
    (by rw [hzero_eq]; exact Polynomial.isCompact_filledJuliaSet hd) hμ_supp_fr
    (fun z hz ↦ neg_bochnerComplexLogPotential_subseqLimit_eq_of_ne_zero hτ hlim hμ_supp hz)
    (fun z r hr ↦ integral_logNormBallAvg_subseqLimit_le hτ hlim hμ_supp z hr)).2
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨ψ, hψ_sm, hψ_supp, hψ_bound⟩ :=
    exists_contDiff_hasCompactSupport_norm_sub_le hφ hsupp (half_pos hε)
  have hψ_eq : ∫ z, ψ z ∂μ = ∫ z, ψ z ∂quadraticEquilibriumMeasure c := by
    rw [hsmooth_eq ψ (hψ_sm.of_le (by simp)) hψ_supp,
      integral_quadraticEquilibriumMeasure_eq_laplacian c (hψ_sm.of_le (by simp)) hψ_supp]
  calc dist (∫ z, φ z ∂μ) (∫ z, φ z ∂quadraticEquilibriumMeasure c)
      ≤ dist (∫ z, φ z ∂μ) (∫ z, ψ z ∂μ) +
        dist (∫ z, ψ z ∂quadraticEquilibriumMeasure c)
          (∫ z, φ z ∂quadraticEquilibriumMeasure c) := by
        rw [hψ_eq]; exact dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add
        (Real.dist_eq _ _ ▸ integral_abs_sub_le_of_prob (μ := μ) hφ hsupp hψ_sm.continuous
          hψ_supp hψ_bound)
        ((dist_comm _ _).trans_le (Real.dist_eq _ _ ▸
          integral_abs_sub_le_of_prob (μ := quadraticEquilibriumMeasure c) hφ hsupp
            hψ_sm.continuous hψ_supp hψ_bound))
    _ = ε := by ring

/-! ### Brolin's Equidistribution Theorem and Backward-Orbit Density -/

/-- **Brolin's Equidistribution Theorem for Complex Quadratic Maps** (H. Brolin, *Invariant sets
under iteration of rational functions*, Ark. Mat. **6** (1965), 103–144, Theorem 16.1; cf.
L. Carleson and T. W. Gamelin, *Complex Dynamics*, Springer, 1993, Theorem III.3.3): for every
$c \in \mathbb{C}$, there exists a Borel probability measure $\nu$ on $\mathbb{C}$ with
$\mathrm{supp}(\nu) = \mathcal{J}(q_c)$ such that whenever $c \neq 0 \lor w \neq 0$, the
normalized preimage measures `quadraticPreimageMeasure c w n` converge weakly to $\nu$ against
every compactly supported continuous observable $\varphi : \mathbb{C} \to \mathbb{R}$. -/
theorem brolin_equidistribution_quadratic (c : ℂ) :
    ∃ ν : MeasureTheory.Measure ℂ,
      MeasureTheory.IsProbabilityMeasure ν ∧
      ν.support = juliaSet (Complex.quadraticMap c) ∧
      ∀ w : ℂ, c ≠ 0 ∨ w ≠ 0 →
        ∀ φ : ℂ → ℝ, Continuous φ → HasCompactSupport φ →
          Filter.Tendsto (fun n ↦ ∫ z, φ z ∂quadraticPreimageMeasure c w n)
            Filter.atTop (nhds (∫ z, φ z ∂ν)) := by
  refine ⟨quadraticEquilibriumMeasure c, isProbabilityMeasure_quadraticEquilibriumMeasure c,
    support_quadraticEquilibriumMeasure_eq_juliaSet c, fun w hcw φ₀ hφ₀ hφ₀_supp ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  obtain ⟨σ, hσ, hσ_ge⟩ := Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr
    fun N ↦ let ⟨n, hn, hd⟩ := hfreq N; ⟨n, hn, by rwa [Real.dist_eq] at hd⟩)
  let μ_seq : ℕ → ProbabilityMeasure ℂ := fun k ↦
    ⟨quadraticPreimageMeasure c w (σ k), isProbabilityMeasure_quadraticPreimageMeasure c w (σ k)⟩
  have htight :
      IsTightMeasureSet {((μ : ProbabilityMeasure ℂ) : Measure ℂ) | μ ∈ Set.range μ_seq} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨Metric.closedBall (0 : ℂ) (max (max ‖c‖ 2 + 1) (‖w‖ + 1)),
      isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    change quadraticPreimageMeasure c w (σ k) _ᶜ ≤ ε
    rw [quadraticPreimageMeasure_compl_closedBall_eq_zero]; exact bot_le
  obtain ⟨μ_prob, _, ψ, hψ, hψ_lim⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight).isSeqCompact fun k ↦ subset_closure ⟨k, rfl⟩
  have hlim : ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun k ↦ ∫ z, f z ∂quadraticPreimageMeasure c w ((σ ∘ ψ) k)) atTop
        (𝓝 (∫ z, f z ∂(μ_prob : Measure ℂ))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).mp hψ_lim
  have htend₀ : Tendsto (fun k ↦ ∫ z, φ₀ z ∂quadraticPreimageMeasure c w ((σ ∘ ψ) k)) atTop
      (𝓝 (∫ z, φ₀ z ∂quadraticEquilibriumMeasure c)) :=
    (integral_eq_quadraticEquilibriumMeasure_of_subseqLimit hcw (hσ.comp hψ) hlim hφ₀ hφ₀_supp) ▸
      hlim (boundedContinuous_of_compactSupport hφ₀ hφ₀_supp)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend₀ ε₀ hε₀
  have hlt := hK K le_rfl
  rw [Real.dist_eq, Function.comp_apply] at hlt
  linarith [hσ_ge (ψ K), hlt]

/-- **Backward-orbit density in the quadratic Julia set.** For every $c, w \in \mathbb{C}$ with
$c \neq 0 \lor w \neq 0$, the Julia set $\mathcal{J}(q_c)$ is contained in the closure of the
backward orbit $\bigcup_{j \ge 0} q_c^{-j}(w)$. -/
theorem juliaSet_subset_closure_preimage_quadraticMap (c w : ℂ) (hcw : c ≠ 0 ∨ w ≠ 0) :
    juliaSet (Complex.quadraticMap c) ⊆
      closure (⋃ j : ℕ, {z : ℂ | (Complex.quadraticMap c)^[j] z = w}) := by
  obtain ⟨ν, hprob, hsupp_eq, hconv⟩ := brolin_equidistribution_quadratic c
  intro z₀ hz₀
  rw [Metric.mem_closure_iff]
  intro r hr
  let φ : ℂ → ℝ := fun z ↦ max 0 (r - dist z z₀)
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ r) fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    rw [Metric.mem_closedBall]
    by_contra! hgt
    apply hz
    dsimp only [φ]
    exact max_eq_left (by linarith)
  have hφ_nonneg : ∀ z : ℂ, 0 ≤ φ z := fun z ↦ le_max_left _ _
  have hφ_int : Integrable φ ν :=
    hφ_cont.integrable_of_hasCompactSupport hφ_supp
  let U : Set ℂ := Metric.ball z₀ (r / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hz₀_U : z₀ ∈ U := Metric.mem_ball_self (half_pos hr)
  have hz₀_supp : z₀ ∈ ν.support := hsupp_eq.symm ▸ hz₀
  have hνU_pos : 0 < ν U :=
    (Measure.mem_support_iff_forall z₀).mp hz₀_supp U (hU_open.mem_nhds hz₀_U)
  have hνU_ne_top : ν U ≠ ⊤ := measure_ne_top ν U
  have hνU_real_pos : 0 < ν.real U := ENNReal.toReal_pos hνU_pos.ne' hνU_ne_top
  have hφ_lower : ∀ z ∈ U, r / 2 ≤ φ z := fun z hz ↦ by
    have hlt : dist z z₀ < r / 2 := hz
    exact le_trans (by linarith) (le_max_right _ _)
  have hint_set : (r / 2) * ν.real U ≤ ∫ z in U, φ z ∂ν := by
    have hconst : ∫ _ in U, (r / 2 : ℝ) ∂ν = (r / 2) * ν.real U := by
      simp [Measure.real, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν U))
      hφ_int.integrableOn hU_open.measurableSet hφ_lower
  have hint_le : ∫ z in U, φ z ∂ν ≤ ∫ z, φ z ∂ν :=
    setIntegral_le_integral hφ_int (Eventually.of_forall hφ_nonneg)
  have hint_pos : 0 < ∫ z, φ z ∂ν :=
    lt_of_lt_of_le (mul_pos (half_pos hr) hνU_real_pos) (le_trans hint_set hint_le)
  have htend := hconv w hcw φ hφ_cont hφ_supp
  obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hint_pos)).exists
  change 0 < ∫ z, φ z ∂quadraticPreimageMeasure c w n at hn
  rw [integral_quadraticPreimageMeasure c w n hφ_cont] at hn
  have hsum_pos :
      0 < (((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.map φ).sum := by
    by_contra! hle
    have hmul :
        ((2 : ℝ) ^ n)⁻¹ *
            (((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.map φ).sum ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  have hmult_nonpos : ∀ s : Multiset ℝ, (∀ y ∈ s, y ≤ 0) → s.sum ≤ 0 := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.sum_cons]
      exact add_nonpos (hs a (Multiset.mem_cons_self a s))
        (ih fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy))
  have hex_root : ∃ z ∈ ((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots,
      0 < φ z := by
    by_contra! hall
    have hle : (((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.map φ).sum ≤ 0 :=
      hmult_nonpos _ fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨z, hz, rfl⟩
        exact hall z hz
    linarith
  rcases hex_root with ⟨z, hz_root, hz_pos⟩
  have hz_dist : dist z z₀ < r := by
    by_contra! hle
    have hzero : φ z = 0 := max_eq_left (by linarith)
    linarith
  refine ⟨z, mem_iUnion.mpr ⟨n, mem_roots_quadraticPoly_polyIterate_sub_C.mp hz_root⟩, ?_⟩
  rwa [dist_comm]

/-! ### Unconditional Base Case and Sharpness Counterexamples at $c = 0$ -/

private lemma quadraticMap_zero_eq_pow :
    Complex.quadraticMap (0 : ℂ) = fun z : ℂ ↦ z ^ 2 := by
  ext z
  simp [Complex.quadraticMap_def]

private lemma quadraticMap_zero_iterate (j : ℕ) (z : ℂ) :
    (Complex.quadraticMap (0 : ℂ))^[j] z = z ^ (2 ^ j) := by
  induction j generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, quadraticMap_zero_eq_pow, ← pow_mul, mul_comm 2, pow_succ]

private lemma norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfact : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let θ : ℝ := a - b
  have hnorm_sq :
      ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
        (((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]
      push_cast
      ring
    rw [h1, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [h2] at h
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rwa [h2] at h
    rw [hcos, hsin]
    have hsc : (Real.sin (θ / 2)) ^ 2 + (Real.cos (θ / 2)) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (θ / 2)
    calc (1 - 2 * Real.sin (θ / 2) ^ 2 - 1) * (1 - 2 * Real.sin (θ / 2) ^ 2 - 1) +
          2 * Real.sin (θ / 2) * Real.cos (θ / 2) * (2 * Real.sin (θ / 2) * Real.cos (θ / 2))
        = 4 * Real.sin (θ / 2) ^ 2 * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
      _ = (2 * Real.sin (θ / 2)) ^ 2 := by rw [hsc]; ring
  have hnorm_eq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    have h := congr_arg Real.sqrt hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact h
  rw [hnorm_eq]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

/-- **Unconditional base case ($c = 0, w = 1$, standard Lean axioms):** the Julia set
$\mathcal{J}(z \mapsto z^2) = S^1$ lies in the closure of the $2^j$-th roots of unity
$\bigcup_{j \ge 0} q_0^{-j}(1)$. -/
theorem juliaSet_subset_closure_preimage_quadraticMap_zero_one :
    juliaSet (Complex.quadraticMap 0) ⊆
      closure (⋃ j : ℕ, {z : ℂ | (Complex.quadraticMap 0)^[j] z = 1}) := by
  intro z hz
  rw [quadraticMap_zero_eq_pow, juliaSet_pow (d := 2) (by decide),
    Metric.mem_sphere, dist_zero_right] at hz
  rw [Metric.mem_closure_iff]
  intro r hr
  have htend : Tendsto (fun j : ℕ ↦ 2 * Real.pi / ((2 : ℝ) ^ j)) atTop (nhds 0) := by
    have h0 : Tendsto (fun j : ℕ ↦ ((2 : ℝ) ^ j)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    simpa only [div_eq_mul_inv, mul_zero] using h0.const_mul (2 * Real.pi)
  obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hr)).exists
  let θ : ℝ := z.arg / (2 * Real.pi)
  let k : ℤ := Int.floor (θ * (2 : ℝ) ^ j)
  let α : ℝ := 2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ j
  let w : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hw_iter : (Complex.quadraticMap 0)^[j] w = 1 := by
    rw [quadraticMap_zero_iterate]
    dsimp only [w, α]
    rw [← exp_natCast_mul]
    have h2c : ((2 : ℂ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
    have hexp : (((2 ^ j : ℕ) : ℂ) * ((2 * Real.pi * (k : ℝ) / (2 : ℝ) ^ j : ℝ) : ℂ) *
        Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [h2c]
    rw [← mul_assoc, hexp]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hz_exp : z = Complex.exp ((z.arg : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hdiff : |z.arg - α| < r := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hfl_le : (k : ℝ) ≤ θ * (2 : ℝ) ^ j := Int.floor_le _
    have hlt_fl : θ * (2 : ℝ) ^ j < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have harg_eq : z.arg = θ * (2 * Real.pi) := by
      dsimp only [θ]; field_simp [Real.pi_ne_zero]
    have hsub_eq : z.arg - α =
        (θ * (2 : ℝ) ^ j - (k : ℝ)) * (2 * Real.pi / (2 : ℝ) ^ j) := by
      rw [harg_eq]
      dsimp only [α]
      field_simp [hpow_pos.ne']
    rw [hsub_eq, abs_mul, abs_of_nonneg (by linarith),
      abs_of_pos (div_pos Real.two_pi_pos hpow_pos)]
    have hfrac_lt : θ * (2 : ℝ) ^ j - (k : ℝ) ≤ 1 := by linarith
    exact lt_of_le_of_lt (mul_le_of_le_one_left (div_pos Real.two_pi_pos hpow_pos).le hfrac_lt) hj
  refine ⟨w, mem_iUnion.mpr ⟨j, hw_iter⟩, ?_⟩
  rw [dist_eq_norm, hz_exp]
  exact lt_of_le_of_lt (norm_exp_ofReal_mul_I_sub_le z.arg α) hdiff

/-- **Sharpness counterexample for backward-orbit density at $(c, w) = (0, 0)$ (standard Lean
axioms):** the hypothesis $c \neq 0 \lor w \neq 0$ cannot be omitted in
`Dynamics.juliaSet_subset_closure_preimage_quadraticMap`, since $q_0^{-j}(0) = \{0\}$ while
$1 \in S^1 = \mathcal{J}(q_0)$. -/
theorem not_juliaSet_subset_closure_preimage_quadraticMap_zero_zero :
    ¬ (juliaSet (Complex.quadraticMap 0) ⊆
        closure (⋃ j : ℕ, {z : ℂ | (Complex.quadraticMap 0)^[j] z = 0})) := by
  intro hsub
  have h1_mem : (1 : ℂ) ∈ juliaSet (Complex.quadraticMap 0) := by
    rw [quadraticMap_zero_eq_pow, juliaSet_pow (d := 2) (by decide),
      Metric.mem_sphere, dist_zero_right, norm_one]
  have hpre_sub : (⋃ j : ℕ, {z : ℂ | (Complex.quadraticMap 0)^[j] z = 0}) ⊆ {(0 : ℂ)} := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨j, hj⟩
    change (Complex.quadraticMap 0)^[j] z = 0 at hj
    rw [quadraticMap_zero_iterate] at hj
    exact (pow_eq_zero_iff (pow_pos (by decide : (0 : ℕ) < 2) j).ne').mp hj
  have hcl : (1 : ℂ) ∈ ({(0 : ℂ)} : Set ℂ) :=
    closure_minimal hpre_sub isClosed_singleton (hsub h1_mem)
  norm_num at hcl

/-- **Sharpness counterexample for Brolin equidistribution at $(c, w) = (0, 0)$ (standard Lean
axioms):** every preimage measure `quadraticPreimageMeasure 0 0 n` equals $\delta_0$, so no
probability measure supported on $\mathcal{J}(q_0) = S^1$ can arise as its weak-$*$ limit. -/
theorem not_exists_measure_equidistributed_zero_zero :
    ¬ ∃ ν : MeasureTheory.Measure ℂ,
      MeasureTheory.IsProbabilityMeasure ν ∧
      ν.support = juliaSet (Complex.quadraticMap 0) ∧
      ∀ φ : ℂ → ℝ, Continuous φ → HasCompactSupport φ →
        Filter.Tendsto (fun n ↦ ∫ z, φ z ∂quadraticPreimageMeasure 0 0 n)
          Filter.atTop (nhds (∫ z, φ z ∂ν)) := by
  rintro ⟨ν, hprob, hsupp_eq, hconv⟩
  let φ : ℂ → ℝ := fun z ↦ max 0 (1 / 2 - ‖z‖)
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.sub continuous_norm)
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (1 / 2))
      fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hgt
    apply hz
    dsimp only [φ]
    exact max_eq_left (by linarith)
  have hpoly0 : ∀ n : ℕ, (Complex.quadraticPoly 0).polyIterate n = Polynomial.X ^ (2 ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Polynomial.polyIterate_succ, ih, Complex.quadraticPoly_def, Polynomial.C_0, add_zero,
        Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, ← pow_succ]
  have hint_n : ∀ n : ℕ, ∫ z, φ z ∂quadraticPreimageMeasure 0 0 n = 1 / 2 := by
    intro n
    rw [integral_quadraticPreimageMeasure 0 0 n hφ_cont, hpoly0 n, Polynomial.C_0, sub_zero,
      Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul,
      Multiset.sum_singleton, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    dsimp only [φ]
    rw [norm_zero, sub_zero, max_eq_right (by norm_num), ← mul_assoc, inv_mul_cancel₀ hpow_ne,
      one_mul]
  have hint_nu : ∫ z, φ z ∂ν = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.support_mem_ae (μ := ν)] with z hz
    rw [hsupp_eq, quadraticMap_zero_eq_pow, juliaSet_pow (d := 2) (by decide),
      Metric.mem_sphere, dist_zero_right] at hz
    dsimp only [φ]
    rw [hz]
    norm_num
  have htend := hconv φ hφ_cont hφ_supp
  simp_rw [hint_n, hint_nu] at htend
  rw [tendsto_const_nhds_iff] at htend
  norm_num at htend

end

end Dynamics
