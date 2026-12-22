module

public import PaperLib.Dynamics.Complex.MandelbrotSet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.Complex.LogarithmicPotential.PlanarPotential
import PaperLib.Dynamics.Complex.QuadraticPreimageDecay
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Dynamical Equilibrium Measure for Complex Quadratic Polynomials

This module constructs the canonical dynamical equilibrium measure $\nu_c$ of a complex quadratic
polynomial $q_c(z) = z^2 + c$ and establishes its logarithmic potential theory, distributional
Laplacian identity $\nu_c = \frac{1}{2\pi} \Delta G_c$, harmonicity of the dynamical Green function
$G_c$ on the Fatou set $\mathcal{F}(q_c)$, and exact support identification
$\mathrm{supp}(\nu_c) = \mathcal{J}(q_c)$. All results are proved unconditionally under standard
Lean axioms.

## Main definitions

- `PaperLib.Dynamics.preimagePotential`, `PaperLib.Dynamics.preimagePotential_def`: normalized
  logarithmic preimage potential $u_{c,w,n}(z) = 2^{-n} \log \lvert q_c^{\circ n}(z) - w \rvert$.
- `PaperLib.Dynamics.quadraticEquilibriumMeasure`: Riesz–Markov–Kakutani construction of the
  equilibrium probability measure $\nu_c$ via the escaping target.

## Main results

- `PaperLib.Dynamics.preimagePotential_le_greenApprox_add`,
  `PaperLib.Dynamics.tendsto_preimagePotential_of_mem_escapingSet`,
  `PaperLib.Dynamics.integrableOn_preimagePotential_ball`: upper bound against the Green
  approximants, pointwise convergence on the escaping set, and local integrability on every disk.
- `PaperLib.Dynamics.isProbabilityMeasure_quadraticEquilibriumMeasure`,
  `PaperLib.Dynamics.integral_quadraticEquilibriumMeasure_eq_laplacian`: probability mass and
  distributional Laplacian identity $\int \varphi \, \mathrm{d}\nu_c = (2\pi)^{-1} \int (\Delta
  \varphi) G_c$ for all $\varphi \in C_c^2(\mathbb{C})$.
- `PaperLib.Dynamics.harmonicOnNhd_dynamicalGreen_fatouSet`: harmonicity of $G_c$ on the Fatou
  set.
- `PaperLib.Dynamics.support_quadraticEquilibriumMeasure_eq_juliaSet`: exact support identity
  $\mathrm{supp}(\nu_c) = \mathcal{J}(q_c)$.

## References

- H. Brolin, *Invariant sets under iteration of rational functions*, Ark. Mat. **6** (1965),
  103–144.
- L. Carleson and T. W. Gamelin, *Complex Dynamics*, Universitext, Springer-Verlag, 1993.
* Shaosong Liu, *Fisher zeros and critical behavior for the Ising model on Sierpinski gasket*,
  arXiv:2312.05414 (2023) (source licensed under CC0 1.0).
-/

open Complex Dynamics Filter MeasureTheory Metric PaperLib.MeasureTheory Polynomial Set
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Laplacian

namespace PaperLib.Dynamics

public section

/-! ### Internal Root-Average Measures and Preimage Potentials -/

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

private noncomputable def rootAverageMeasure (c w : ℂ) (n : ℕ) : Measure ℂ :=
  (((2 : ℝ≥0∞) ^ n)⁻¹) •
    (((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.map
      MeasureTheory.Measure.dirac).sum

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

private lemma isProbabilityMeasure_rootAverageMeasure (c w : ℂ) (n : ℕ) :
    IsProbabilityMeasure (rootAverageMeasure c w n) := by
  refine ⟨?_⟩
  rw [rootAverageMeasure, smul_apply, smul_eq_mul, multiset_sum_dirac_univ,
    card_roots_quadraticPoly_polyIterate_sub_C, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by simp))

private lemma integral_rootAverageMeasure_of_measurable (c w : ℂ) (n : ℕ) {φ : ℂ → ℝ}
    (hφ : Measurable φ) :
    ∫ z, φ z ∂(rootAverageMeasure c w n) =
      ((2 : ℝ) ^ n)⁻¹ *
        (((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.map φ).sum := by
  rw [rootAverageMeasure, integral_smul_measure,
    integral_multiset_sum_dirac _ hφ, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_pow]
  norm_num

private lemma rootAverageMeasure_compl_closedBall_eq_zero (c w : ℂ) (n : ℕ) :
    rootAverageMeasure c w n
      (Metric.closedBall (0 : ℂ) (max (max ‖c‖ 2 + 1) (‖w‖ + 1)))ᶜ = 0 := by
  rw [rootAverageMeasure, smul_apply, smul_eq_mul, multiset_sum_dirac_apply_eq_zero]
  · simp
  · intro z hz hzs
    have hle := norm_le_escapeBound_of_mem_roots_quadraticPoly_polyIterate_sub_C hz
    exact hzs (by simpa only [Metric.mem_closedBall, dist_zero_right] using hle)

/-- Normalized logarithmic potential $u_{c,w,n}(z) = 2^{-n} \log \lvert q_c^{\circ n}(z) - w
\rvert$ associated to the $n$-th preimage fiber of $w$ under $q_c(z) = z^2 + c$. -/
noncomputable def preimagePotential (c w : ℂ) (n : ℕ) (z : ℂ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * Real.log ‖(Complex.quadraticMap c)^[n] z - w‖

/-- Definitional formula for `Dynamics.preimagePotential`. -/
theorem preimagePotential_def (c w : ℂ) (n : ℕ) (z : ℂ) :
    preimagePotential c w n z =
      ((2 : ℝ) ^ n)⁻¹ * Real.log ‖(Complex.quadraticMap c)^[n] z - w‖ := by rfl

private lemma measurable_preimagePotential (c w : ℂ) (n : ℕ) :
    Measurable (preimagePotential c w n) := by
  have heq : preimagePotential c w n =
      fun z ↦ ((2 : ℝ) ^ n)⁻¹ * Real.log ‖(Complex.quadraticMap c)^[n] z - w‖ :=
    funext fun z ↦ preimagePotential_def c w n z
  rw [heq]
  exact measurable_const.mul (Real.measurable_log.comp
    (continuous_norm.comp
      (((Complex.continuous_quadraticMap c).iterate n).sub continuous_const)).measurable)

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
      -MeasureTheory.bochnerComplexLogPotential (rootAverageMeasure c w n) z := by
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
  rw [integral_rootAverageMeasure_of_measurable c w n hmeas, preimagePotential_def, hnorm,
    log_prod_multiset_norm_sub P.roots hz_not_root]

private lemma preimagePotential_ae_eq_neg_bochnerComplexLogPotential (c w : ℂ) (n : ℕ) :
    preimagePotential c w n =ᵐ[volume]
      fun z ↦ -MeasureTheory.bochnerComplexLogPotential (rootAverageMeasure c w n) z := by
  have hfin : Set.Finite {z : ℂ | (Complex.quadraticMap c)^[n] z = w} := by
    classical
    exact (Finset.finite_toSet
      ((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.toFinset).subset
      fun z hz ↦ Finset.mem_coe.mpr
        (Multiset.mem_toFinset.mpr (mem_roots_quadraticPoly_polyIterate_sub_C.mpr hz))
  have hae : ∀ᵐ z : ℂ ∂volume, (Complex.quadraticMap c)^[n] z ≠ w := by
    rw [ae_iff]; simpa only [not_not] using hfin.measure_zero volume
  exact hae.mono fun _ hz ↦ preimagePotential_eq_neg_bochnerComplexLogPotential hz

private lemma integral_rootAverageMeasure_eq_laplacian (c w : ℂ) (n : ℕ) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    ∫ ζ : ℂ, φ ζ ∂rootAverageMeasure c w n =
      (2 * Real.pi)⁻¹ * ∫ z : ℂ, Laplacian.laplacian φ z * preimagePotential c w n z := by
  let _ := isProbabilityMeasure_rootAverageMeasure c w n
  rw [← MeasureTheory.integral_laplacian_mul_neg_bochnerComplexLogPotential
    (isCompact_closedBall (0 : ℂ) (max (max ‖c‖ 2 + 1) (‖w‖ + 1)))
    (rootAverageMeasure_compl_closedBall_eq_zero c w n) hφ hsupp]
  congr 1
  exact integral_congr_ae <|
    (preimagePotential_ae_eq_neg_bochnerComplexLogPotential c w n).mono fun _ hz ↦ by
      dsimp only at hz ⊢; rw [hz]

/-! ### Uniform Upper Bound, Escaping-Set Limit, and Local Integrability -/

/-- The preimage potential is bounded above by the $n$-th Green approximant plus
$2^{-n} \log(1 + \lvert w \rvert)$. -/
theorem preimagePotential_le_greenApprox_add (c w : ℂ) (n : ℕ) (z : ℂ) :
    preimagePotential c w n z ≤
      ((2 : ℝ) ^ n)⁻¹ * Real.log (1 + ‖w‖) + (Complex.quadraticPoly c).greenApprox n z := by
  rw [preimagePotential_def, Polynomial.greenApprox_def, Complex.natDegree_quadraticPoly,
    Complex.eval_quadraticPoly_eq_quadraticMap, Nat.cast_ofNat, ← inv_pow]
  by_cases h0 : (Complex.quadraticMap c)^[n] z - w = 0
  · rw [h0, norm_zero, Real.log_zero, mul_zero]
    have h1 : 0 ≤ Real.log (1 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
    have h2 : 0 ≤ Real.log (max 1 ‖(Complex.quadraticMap c)^[n] z‖) :=
      Real.log_nonneg (le_max_left _ _)
    positivity
  · have hmax1 : 1 ≤ max 1 ‖(Complex.quadraticMap c)^[n] z‖ := le_max_left _ _
    have hle : ‖(Complex.quadraticMap c)^[n] z - w‖ ≤
        (1 + ‖w‖) * max 1 ‖(Complex.quadraticMap c)^[n] z‖ := by
      have htri := norm_sub_le ((Complex.quadraticMap c)^[n] z) w
      have hzm : ‖(Complex.quadraticMap c)^[n] z‖ ≤ max 1 ‖(Complex.quadraticMap c)^[n] z‖ :=
        le_max_right _ _
      nlinarith [norm_nonneg w]
    have hlog : Real.log ‖(Complex.quadraticMap c)^[n] z - w‖ ≤
        Real.log (1 + ‖w‖) + Real.log (max 1 ‖(Complex.quadraticMap c)^[n] z‖) := by
      rw [← Real.log_mul (by linarith [norm_nonneg w]) (by linarith)]
      exact Real.log_le_log (norm_pos_iff.mpr h0) hle
    have hpow : 0 ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
    linarith [mul_le_mul_of_nonneg_left hlog hpow]

private lemma norm_le_max_of_mem_filledJuliaSet_aux {c z : ℂ}
    (hz : z ∈ (Complex.quadraticPoly c).filledJuliaSet) : ‖z‖ ≤ max ‖c‖ 2 := by
  by_contra hlt
  push Not at hlt
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  have hesc := Complex.mem_escapingSet_quadraticPoly_of_max_lt hlt
  have hpos := (Polynomial.dynamicalGreen_pos_iff hd).mpr hesc
  have hzero := (Polynomial.dynamicalGreen_eq_zero_iff hd).mpr hz
  linarith

private lemma iterate_mem_filledJuliaSet_aux {c z : ℂ}
    (hz : z ∈ (Complex.quadraticPoly c).filledJuliaSet) (n : ℕ) :
    (Complex.quadraticMap c)^[n] z ∈ (Complex.quadraticPoly c).filledJuliaSet := by
  rw [← Complex.eval_quadraticPoly_eq_quadraticMap c]
  induction n with
  | zero => simpa using hz
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (Set.ext_iff.mp (Polynomial.preimage_filledJuliaSet (Complex.quadraticPoly c)) _).mpr ih

/-- On the escaping set of $q_c$, the preimage potentials $u_{c,w,n}(z)$ converge pointwise to the
dynamical Green function $G_c(z)$. -/
theorem tendsto_preimagePotential_of_mem_escapingSet (c w : ℂ) {z : ℂ}
    (hz : z ∈ (Complex.quadraticPoly c).escapingSet) :
    Tendsto (fun n ↦ preimagePotential c w n z) atTop
      (𝓝 ((Complex.quadraticPoly c).dynamicalGreen z)) := by
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  have hgreen := Polynomial.tendsto_greenApprox hd z
  have hnorm_top : Tendsto (fun n ↦ ‖(Complex.quadraticMap c)^[n] z‖) atTop atTop := by
    rwa [Polynomial.mem_escapingSet_iff_tendsto_norm_atTop hd,
      Complex.eval_quadraticPoly_eq_quadraticMap] at hz
  have hinv_zero : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [zero_mul, add_zero] using hgreen.add (hinv_zero.mul_const (Real.log (1 / 2))))
    (by simpa only [zero_mul, add_zero] using hgreen.add (hinv_zero.mul_const (Real.log (3 / 2))))
    ?_ ?_
  · filter_upwards [hnorm_top.eventually_ge_atTop (max 1 (2 * ‖w‖))] with n hn
    have h1 : 1 ≤ ‖(Complex.quadraticMap c)^[n] z‖ := (le_max_left _ _).trans hn
    have h2 : 2 * ‖w‖ ≤ ‖(Complex.quadraticMap c)^[n] z‖ := (le_max_right _ _).trans hn
    have hlog : Real.log ‖(Complex.quadraticMap c)^[n] z‖ + Real.log (1 / 2) ≤
        Real.log ‖(Complex.quadraticMap c)^[n] z - w‖ := by
      rw [add_comm, ← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity)
        (by linarith [norm_sub_norm_le ((Complex.quadraticMap c)^[n] z) w])
    rw [preimagePotential_def, Polynomial.greenApprox_def, Complex.natDegree_quadraticPoly,
      Complex.eval_quadraticPoly_eq_quadraticMap, Nat.cast_ofNat, ← inv_pow,
      max_eq_right h1, ← mul_add]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  · filter_upwards [hnorm_top.eventually_ge_atTop (max 1 (2 * ‖w‖))] with n hn
    have h1 : 1 ≤ ‖(Complex.quadraticMap c)^[n] z‖ := (le_max_left _ _).trans hn
    have h2 : 2 * ‖w‖ ≤ ‖(Complex.quadraticMap c)^[n] z‖ := (le_max_right _ _).trans hn
    have hlog : Real.log ‖(Complex.quadraticMap c)^[n] z - w‖ ≤
        Real.log ‖(Complex.quadraticMap c)^[n] z‖ + Real.log (3 / 2) := by
      rw [add_comm, ← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log
        (by linarith [norm_sub_norm_le ((Complex.quadraticMap c)^[n] z) w])
        (by linarith [norm_sub_le ((Complex.quadraticMap c)^[n] z) w])
    rw [preimagePotential_def, Polynomial.greenApprox_def, Complex.natDegree_quadraticPoly,
      Complex.eval_quadraticPoly_eq_quadraticMap, Nat.cast_ofNat, ← inv_pow,
      max_eq_right h1, ← mul_add]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)

private noncomputable def escapeTarget (c : ℂ) : ℂ := ((max ‖c‖ 2 + 2 : ℝ) : ℂ)

private lemma tendsto_preimagePotential_escapeTarget (c z : ℂ) :
    Tendsto (fun n ↦ preimagePotential c (escapeTarget c) n z) atTop
      (𝓝 ((Complex.quadraticPoly c).dynamicalGreen z)) := by
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  rcases eq_or_lt_of_le (Polynomial.dynamicalGreen_nonneg hd z) with h0 | hpos
  · have hzK := (Polynomial.dynamicalGreen_eq_zero_iff hd).mp h0.symm
    have hw_norm : ‖escapeTarget c‖ = max ‖c‖ 2 + 2 := by
      dsimp only [escapeTarget]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hge1 : ∀ n, 1 ≤ ‖(Complex.quadraticMap c)^[n] z - escapeTarget c‖ := fun n ↦ by
      have htri := norm_sub_norm_le (escapeTarget c) ((Complex.quadraticMap c)^[n] z)
      rw [norm_sub_rev] at htri
      linarith [norm_le_max_of_mem_filledJuliaSet_aux (iterate_mem_filledJuliaSet_aux hzK n)]
    have hinv : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * Real.log (2 * (max ‖c‖ 2 + 1)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      simpa only [zero_mul] using h1.mul_const (Real.log (2 * (max ‖c‖ 2 + 1)))
    rw [← h0]
    refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) (Real.log_nonneg (hge1 n)))
      (fun n ↦ mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hge1 n]) (by
        linarith [norm_sub_le ((Complex.quadraticMap c)^[n] z) (escapeTarget c),
          norm_le_max_of_mem_filledJuliaSet_aux (iterate_mem_filledJuliaSet_aux hzK n)]))
        (by positivity)) hinv
  · exact tendsto_preimagePotential_of_mem_escapingSet c (escapeTarget c)
      ((Polynomial.dynamicalGreen_pos_iff hd).mp hpos)

private lemma sq_multiset_sum_le_card_mul_sum_sq (s : Multiset ℝ) :
    s.sum ^ 2 ≤ (s.card : ℝ) * (s.map fun x ↦ x ^ 2).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      Multiset.map_cons, Multiset.sum_cons]
    have haux : 0 ≤ (s.card : ℝ) * a ^ 2 - 2 * a * s.sum + (s.map fun x ↦ x ^ 2).sum := by
      clear ih
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons b t iht =>
        rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.sum_cons,
          Multiset.map_cons, Multiset.sum_cons]
        nlinarith [sq_nonneg (a - b)]
    linarith

private lemma setIntegral_sq_preimagePotential_le (c w : ℂ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      IntegrableOn (fun z ↦ (preimagePotential c w n z) ^ 2) (Metric.ball 0 R) volume ∧
      ∫ z in Metric.ball 0 R, (preimagePotential c w n z) ^ 2 ≤ C := by
  let S : ℝ := max (max ‖c‖ 2 + 1) (‖w‖ + 1)
  obtain ⟨C, hC_nonneg, hC⟩ := MeasureTheory.setIntegral_sq_log_norm_sub_le R S
  refine ⟨C, hC_nonneg, fun n ↦ ?_⟩
  set roots := ((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots
  have hsum_int : ∀ s : Multiset ℂ, (∀ a ∈ s, ‖a‖ ≤ S) →
      IntegrableOn (fun z : ℂ ↦ (s.map fun a ↦ (Real.log ‖z - a‖) ^ 2).sum)
        (Metric.ball 0 R) volume ∧
      ∫ z in Metric.ball 0 R, (s.map fun a ↦ (Real.log ‖z - a‖) ^ 2).sum ≤ (s.card : ℝ) * C := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @cons a t ih =>
      have ha := hC a (hs a (Multiset.mem_cons_self a t))
      have ht := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
      have heq : (fun z : ℂ ↦ ((a ::ₘ t).map fun b ↦ (Real.log ‖z - b‖) ^ 2).sum) =
          fun z : ℂ ↦ (Real.log ‖z - a‖) ^ 2 + (t.map fun b ↦ (Real.log ‖z - b‖) ^ 2).sum :=
        funext fun _ ↦ by rw [Multiset.map_cons, Multiset.sum_cons]
      rw [heq]
      refine ⟨ha.1.add ht.1, ?_⟩
      rw [integral_add ha.1 ht.1, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [ha.2, ht.2]
  obtain ⟨hdom_int, hdom_le⟩ :=
    hsum_int roots fun _ ha ↦ norm_le_escapeBound_of_mem_roots_quadraticPoly_polyIterate_sub_C ha
  have hcard : (roots.card : ℝ) = (2 : ℝ) ^ n := by
    rw [card_roots_quadraticPoly_polyIterate_sub_C, Nat.cast_pow, Nat.cast_ofNat]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hae_le : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : ℂ) R)),
      (preimagePotential c w n z) ^ 2 ≤
        ((2 : ℝ) ^ n)⁻¹ * (roots.map fun a ↦ (Real.log ‖z - a‖) ^ 2).sum := by
    have hfin : Set.Finite {z : ℂ | (Complex.quadraticMap c)^[n] z = w} := by
      classical
      exact (Finset.finite_toSet roots.toFinset).subset fun _ hz ↦
        Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
          (mem_roots_quadraticPoly_polyIterate_sub_C.mpr hz))
    have hae : ∀ᵐ z : ℂ ∂volume, (Complex.quadraticMap c)^[n] z ≠ w := by
      rw [ae_iff]; simpa only [not_not] using hfin.measure_zero volume
    filter_upwards [ae_restrict_of_ae hae] with z hz
    have heq := preimagePotential_eq_neg_bochnerComplexLogPotential hz
    rw [MeasureTheory.bochnerComplexLogPotential_def, ← integral_neg] at heq
    simp only [neg_neg] at heq
    rw [integral_rootAverageMeasure_of_measurable c w n (φ := fun a : ℂ ↦ Real.log ‖z - a‖)
      (Real.measurable_log.comp
        (continuous_norm.comp (continuous_const.sub continuous_id)).measurable)] at heq
    rw [heq, mul_pow]
    have hcs := sq_multiset_sum_le_card_mul_sum_sq (roots.map fun a ↦ Real.log ‖z - a‖)
    rw [Multiset.card_map, hcard, Multiset.map_map] at hcs
    calc (((2 : ℝ) ^ n)⁻¹) ^ 2 * (roots.map fun a ↦ Real.log ‖z - a‖).sum ^ 2
        ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 * ((2 : ℝ) ^ n *
            (roots.map fun a ↦ (Real.log ‖z - a‖) ^ 2).sum) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((2 : ℝ) ^ n)⁻¹ * (roots.map fun a ↦ (Real.log ‖z - a‖) ^ 2).sum := by
          field_simp [h2pos.ne']
  have hsq_int : IntegrableOn (fun z ↦ (preimagePotential c w n z) ^ 2)
      (Metric.ball 0 R) volume :=
    (hdom_int.const_mul ((2 : ℝ) ^ n)⁻¹).mono'
      ((measurable_preimagePotential c w n).pow_const 2).aestronglyMeasurable
      (hae_le.mono fun _ hz ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  refine ⟨hsq_int, ?_⟩
  have hint_le := integral_mono_ae hsq_int (hdom_int.const_mul ((2 : ℝ) ^ n)⁻¹) hae_le
  rw [integral_const_mul] at hint_le
  calc ∫ z in Metric.ball (0 : ℂ) R, (preimagePotential c w n z) ^ 2
      ≤ ((2 : ℝ) ^ n)⁻¹ * ∫ z in Metric.ball (0 : ℂ) R,
          (roots.map fun a ↦ (Real.log ‖z - a‖) ^ 2).sum := hint_le
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * C) :=
        mul_le_mul_of_nonneg_left (by rwa [hcard] at hdom_le) (by positivity)
    _ = C := by field_simp [h2pos.ne']

/-- For every $c, w, z \in \mathbb{C}$, $n \in \mathbb{N}$, and $r \in \mathbb{R}$, the preimage
potential `preimagePotential c w n` is Lebesgue integrable on `Metric.ball z r`. -/
theorem integrableOn_preimagePotential_ball (c w : ℂ) (n : ℕ) (z : ℂ) (r : ℝ) :
    IntegrableOn (preimagePotential c w n) (Metric.ball z r) volume := by
  let R : ℝ := ‖z‖ + max 0 r + 1
  obtain ⟨_, _, hL2⟩ := setIntegral_sq_preimagePotential_le c w R
  have hsub : Metric.ball z r ⊆ Metric.ball (0 : ℂ) R := fun ζ hζ ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [R]
    linarith [norm_sub_norm_le ζ z, le_max_right (0 : ℝ) r]
  have _ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hbig : IntegrableOn (preimagePotential c w n) (Metric.ball (0 : ℂ) R) volume :=
    ((integrable_const (1 : ℝ)).add (hL2 n).1).mono'
      (measurable_preimagePotential c w n).aestronglyMeasurable
      (Eventually.of_forall fun ζ ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|preimagePotential c w n ζ| - 1),
          sq_abs (preimagePotential c w n ζ)])
  exact hbig.mono_set hsub

/-! ### Equilibrium Measure Construction via Riesz–Markov–Kakutani -/

private lemma tsupport_laplacian_subset_aux {φ : ℂ → ℝ} :
    tsupport (Laplacian.laplacian φ) ⊆ tsupport φ := by
  refine closure_minimal (fun z hz ↦ by_contra fun hnot ↦ ?_) (isClosed_tsupport φ)
  have h0 : φ =ᶠ[𝓝 z] (fun _ : ℂ ↦ (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  exact hz (by simpa [InnerProductSpace.laplacian_const] using
    (InnerProductSpace.laplacian_congr_nhds h0).self_of_nhds)

private lemma tendsto_integral_rootAverageMeasure_escapeTarget_of_contDiff (c : ℂ)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun n ↦ ∫ ζ, φ ζ ∂rootAverageMeasure c (escapeTarget c) n) atTop
      (𝓝 ((2 * Real.pi)⁻¹ *
        ∫ z : ℂ, Laplacian.laplacian φ z * (Complex.quadraticPoly c).dynamicalGreen z)) := by
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  have hΔ_cont : Continuous (Laplacian.laplacian φ) := hφ.continuous_laplacian
  have hΔ_supp : HasCompactSupport (Laplacian.laplacian φ) :=
    hsupp.of_isClosed_subset (isClosed_tsupport _) tsupport_laplacian_subset_aux
  obtain ⟨R, hR⟩ := hΔ_supp.isBounded.subset_ball (0 : ℂ)
  obtain ⟨M₀, hM₀⟩ := hΔ_supp.exists_bound_of_continuousOn hΔ_cont.continuousOn
  let M : ℝ := max 0 M₀
  have hM_bound : ∀ z : ℂ, |Laplacian.laplacian φ z| ≤ M := fun z ↦ by
    by_cases hz : z ∈ tsupport (Laplacian.laplacian φ)
    · exact (Real.norm_eq_abs _ ▸ hM₀ z hz).trans (le_max_right 0 M₀)
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact le_max_left 0 M₀
  have hG_cont : Continuous (Complex.quadraticPoly c).dynamicalGreen :=
    Polynomial.continuous_dynamicalGreen hd
  obtain ⟨C, _, hC⟩ := setIntegral_sq_preimagePotential_le c (escapeTarget c) R
  have hL1 : Tendsto (fun n ↦ ∫ z in Metric.ball (0 : ℂ) R,
      |preimagePotential c (escapeTarget c) n z - (Complex.quadraticPoly c).dynamicalGreen z|)
      atTop (𝓝 0) :=
    MeasureTheory.tendsto_setIntegral_abs_sub_of_l2_bound
      measure_ball_lt_top.ne
      (fun n ↦ (measurable_preimagePotential c (escapeTarget c) n).aestronglyMeasurable)
      hG_cont.aestronglyMeasurable hC
      (((hG_cont.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : ℂ) R)).mono_set Metric.ball_subset_closedBall)
      (Eventually.of_forall fun z ↦ tendsto_preimagePotential_escapeTarget c z)
  have hG_int_ball : IntegrableOn (Complex.quadraticPoly c).dynamicalGreen
      (Metric.ball 0 R) volume :=
    (hG_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)).mono_set
      Metric.ball_subset_closedBall
  have hΔG_int : Integrable
      (fun z ↦ Laplacian.laplacian φ z * (Complex.quadraticPoly c).dynamicalGreen z) volume :=
    (hΔ_cont.mul hG_cont).integrable_of_hasCompactSupport hΔ_supp.mul_right
  have hΔu_int : ∀ n, Integrable
      (fun z ↦ Laplacian.laplacian φ z * preimagePotential c (escapeTarget c) n z) volume :=
    fun n ↦ (IntegrableOn.integrable_indicator
      ((integrableOn_preimagePotential_ball c (escapeTarget c) n 0 R).abs.const_mul M)
      measurableSet_ball).mono'
      (hΔ_cont.aestronglyMeasurable.mul
        (measurable_preimagePotential c (escapeTarget c) n).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ Metric.ball (0 : ℂ) R
        · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hM_bound z) (abs_nonneg _)
        · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hR h)),
            zero_mul, norm_zero])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hL1.const_mul ((2 * Real.pi)⁻¹ * M))
  rw [integral_rootAverageMeasure_eq_laplacian c (escapeTarget c) n hφ hsupp,
    ← mul_sub, ← integral_sub (hΔu_int n) hΔG_int, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  have hsub_eq : ∫ z : ℂ, (Laplacian.laplacian φ z * preimagePotential c (escapeTarget c) n z -
      Laplacian.laplacian φ z * (Complex.quadraticPoly c).dynamicalGreen z) =
      ∫ z in Metric.ball (0 : ℂ) R, Laplacian.laplacian φ z *
        (preimagePotential c (escapeTarget c) n z -
          (Complex.quadraticPoly c).dynamicalGreen z) := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R
    · rw [indicator_of_mem hz, mul_sub]
    · rw [indicator_of_notMem hz]
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hR h)), zero_mul, zero_mul, sub_self]
  rw [hsub_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
  have h2 : ∫ z in Metric.ball (0 : ℂ) R,
      |Laplacian.laplacian φ z * (preimagePotential c (escapeTarget c) n z -
        (Complex.quadraticPoly c).dynamicalGreen z)| ≤
      ∫ z in Metric.ball (0 : ℂ) R,
        M * |preimagePotential c (escapeTarget c) n z -
          (Complex.quadraticPoly c).dynamicalGreen z| :=
    integral_mono
      (((hΔu_int n).sub hΔG_int).integrableOn.congr_fun
        (fun z _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_ball).abs
      (((integrableOn_preimagePotential_ball c (escapeTarget c) n 0 R).sub
        hG_int_ball).abs.const_mul M)
      fun z ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM_bound z) (abs_nonneg _)
  rw [integral_const_mul] at h2
  exact abs_integral_le_integral_abs.trans h2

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

private lemma exists_tendsto_integral_rootAverageMeasure_escapeTarget (c : ℂ)
    {φ : ℂ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    ∃ l : ℝ, Tendsto (fun n ↦ ∫ z, φ z ∂rootAverageMeasure c (escapeTarget c) n)
      atTop (𝓝 l) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨ψ, hψ_sm, hψ_supp, hψ_bound⟩ :=
    MeasureTheory.exists_contDiff_hasCompactSupport_norm_sub_le hφ hsupp
      (by linarith : (0 : ℝ) < ε / 3)
  have hψ_tend := tendsto_integral_rootAverageMeasure_escapeTarget_of_contDiff c
    (hψ_sm.of_le (by simp)) hψ_supp
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hψ_tend.cauchySeq (ε / 3) (by linarith)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  let _ := isProbabilityMeasure_rootAverageMeasure c (escapeTarget c) m
  let _ := isProbabilityMeasure_rootAverageMeasure c (escapeTarget c) n
  have h1 : dist (∫ z, φ z ∂rootAverageMeasure c (escapeTarget c) m)
      (∫ z, ψ z ∂rootAverageMeasure c (escapeTarget c) m) ≤ ε / 3 := by
    rw [Real.dist_eq]
    exact integral_abs_sub_le_of_prob hφ hsupp hψ_sm.continuous hψ_supp hψ_bound
  have h2 : dist (∫ z, ψ z ∂rootAverageMeasure c (escapeTarget c) n)
      (∫ z, φ z ∂rootAverageMeasure c (escapeTarget c) n) ≤ ε / 3 := by
    rw [dist_comm, Real.dist_eq]
    exact integral_abs_sub_le_of_prob hφ hsupp hψ_sm.continuous hψ_supp hψ_bound
  calc dist (∫ z, φ z ∂rootAverageMeasure c (escapeTarget c) m)
        (∫ z, φ z ∂rootAverageMeasure c (escapeTarget c) n)
      ≤ dist (∫ z, φ z ∂rootAverageMeasure c (escapeTarget c) m)
          (∫ z, ψ z ∂rootAverageMeasure c (escapeTarget c) m) +
        dist (∫ z, ψ z ∂rootAverageMeasure c (escapeTarget c) m)
          (∫ z, ψ z ∂rootAverageMeasure c (escapeTarget c) n) +
        dist (∫ z, ψ z ∂rootAverageMeasure c (escapeTarget c) n)
          (∫ z, φ z ∂rootAverageMeasure c (escapeTarget c) n) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hN m hm n hn]
    _ = ε := by ring

private noncomputable def equilibriumFunctional (c : ℂ) :
    PositiveLinearMap ℝ (CompactlySupportedContinuousMap ℂ ℝ) ℝ where
  toFun f := limUnder atTop fun n ↦
    ∫ z, f z ∂rootAverageMeasure c (escapeTarget c) n
  map_add' f g := by
    obtain ⟨lf, hlf⟩ := exists_tendsto_integral_rootAverageMeasure_escapeTarget c
      (φ := fun z ↦ f z) f.continuous f.hasCompactSupport
    obtain ⟨lg, hlg⟩ := exists_tendsto_integral_rootAverageMeasure_escapeTarget c
      (φ := fun z ↦ g z) g.continuous g.hasCompactSupport
    have hfg : Tendsto (fun n ↦ ∫ z, (f + g) z ∂rootAverageMeasure c (escapeTarget c) n)
        atTop (𝓝 (lf + lg)) := by
      have heq : (fun n ↦ ∫ z, (f + g) z ∂rootAverageMeasure c (escapeTarget c) n) =
          fun n ↦ (∫ z, f z ∂rootAverageMeasure c (escapeTarget c) n) +
            ∫ z, g z ∂rootAverageMeasure c (escapeTarget c) n := funext fun n ↦ by
        let _ := isProbabilityMeasure_rootAverageMeasure c (escapeTarget c) n
        exact integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
          (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
      rw [heq]; exact hlf.add hlg
    rw [hfg.limUnder_eq, hlf.limUnder_eq, hlg.limUnder_eq]
  map_smul' r f := by
    obtain ⟨lf, hlf⟩ := exists_tendsto_integral_rootAverageMeasure_escapeTarget c
      (φ := fun z ↦ f z) f.continuous f.hasCompactSupport
    have hrf : Tendsto (fun n ↦ ∫ z, (r • f) z ∂rootAverageMeasure c (escapeTarget c) n)
        atTop (𝓝 (r * lf)) := by
      have heq : (fun n ↦ ∫ z, (r • f) z ∂rootAverageMeasure c (escapeTarget c) n) =
          fun n ↦ r * ∫ z, f z ∂rootAverageMeasure c (escapeTarget c) n := funext fun n ↦ by
        simpa only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul] using
          integral_const_mul r (fun z ↦ f z)
      rw [heq]; exact hlf.const_mul r
    rw [hrf.limUnder_eq, hlf.limUnder_eq, RingHom.id_apply, smul_eq_mul]
  monotone' f g hfg := by
    obtain ⟨lf, hlf⟩ := exists_tendsto_integral_rootAverageMeasure_escapeTarget c
      (φ := fun z ↦ f z) f.continuous f.hasCompactSupport
    obtain ⟨lg, hlg⟩ := exists_tendsto_integral_rootAverageMeasure_escapeTarget c
      (φ := fun z ↦ g z) g.continuous g.hasCompactSupport
    dsimp only
    rw [hlf.limUnder_eq, hlg.limUnder_eq]
    refine le_of_tendsto_of_tendsto hlf hlg (Eventually.of_forall fun n ↦ ?_)
    let _ := isProbabilityMeasure_rootAverageMeasure c (escapeTarget c) n
    exact integral_mono (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport) hfg

/-- The canonical dynamical equilibrium measure $\nu_c = \frac{1}{2\pi} \Delta G_c$ of the
complex quadratic map $q_c(z) = z^2 + c$, constructed via the Riesz–Markov–Kakutani representation
of the weak-$*$ limit along an escaping target. -/
noncomputable def quadraticEquilibriumMeasure (c : ℂ) : MeasureTheory.Measure ℂ :=
  RealRMK.rieszMeasure (equilibriumFunctional c)

private lemma tendsto_integral_escapeTarget_quadraticEquilibriumMeasure (c : ℂ) {φ : ℂ → ℝ}
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun n ↦ ∫ z, φ z ∂rootAverageMeasure c (escapeTarget c) n) atTop
      (𝓝 (∫ z, φ z ∂quadraticEquilibriumMeasure c)) := by
  let f : CompactlySupportedContinuousMap ℂ ℝ := ⟨⟨φ, hφ⟩, hsupp⟩
  obtain ⟨l, hl⟩ := exists_tendsto_integral_rootAverageMeasure_escapeTarget c hφ hsupp
  have hint : ∫ z, φ z ∂quadraticEquilibriumMeasure c = equilibriumFunctional c f :=
    RealRMK.integral_rieszMeasure (equilibriumFunctional c) f
  rw [hint]
  have hf_eq : equilibriumFunctional c f = l := by
    change limUnder atTop (fun n ↦ ∫ z, φ z ∂rootAverageMeasure c (escapeTarget c) n) = l
    exact hl.limUnder_eq
  rw [hf_eq]
  exact hl

/-- Distributional Laplacian identity for `quadraticEquilibriumMeasure c`: for every
$\varphi \in C_c^2(\mathbb{C})$,
$\int \varphi \, \mathrm{d}\nu_c = (2\pi)^{-1} \int (\Delta \varphi)(z) G_c(z) \, \mathrm{d}z$. -/
theorem integral_quadraticEquilibriumMeasure_eq_laplacian (c : ℂ) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    ∫ z, φ z ∂quadraticEquilibriumMeasure c =
      (2 * Real.pi)⁻¹ *
        ∫ z : ℂ, Laplacian.laplacian φ z * (Complex.quadraticPoly c).dynamicalGreen z :=
  tendsto_nhds_unique
    (tendsto_integral_escapeTarget_quadraticEquilibriumMeasure c hφ.continuous hsupp)
    (tendsto_integral_rootAverageMeasure_escapeTarget_of_contDiff c hφ hsupp)

/-- For every $c \in \mathbb{C}$, `quadraticEquilibriumMeasure c` is a Borel probability measure
on $\mathbb{C}$. -/
theorem isProbabilityMeasure_quadraticEquilibriumMeasure (c : ℂ) :
    IsProbabilityMeasure (quadraticEquilibriumMeasure c) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · have hK_le : ∀ K : Set ℂ, IsCompact K → quadraticEquilibriumMeasure c K ≤ 1 := by
      intro K hK
      obtain ⟨ψ, hψ_sm, hψ_rng, hψ_one, hψ_supp, _⟩ :=
        hK.exists_contDiff_cutoff isOpen_univ (Set.subset_univ K)
      let f : CompactlySupportedContinuousMap ℂ ℝ := ⟨⟨ψ, hψ_sm.continuous⟩, hψ_supp⟩
      have hΛ_le : equilibriumFunctional c f ≤ 1 := by
        rw [← RealRMK.integral_rieszMeasure (equilibriumFunctional c) f]
        refine le_of_tendsto (tendsto_integral_escapeTarget_quadraticEquilibriumMeasure c
          hψ_sm.continuous hψ_supp) (Eventually.of_forall fun n ↦ ?_)
        let _ := isProbabilityMeasure_rootAverageMeasure c (escapeTarget c) n
        calc ∫ z, ψ z ∂rootAverageMeasure c (escapeTarget c) n
            ≤ ∫ _z, (1 : ℝ) ∂rootAverageMeasure c (escapeTarget c) n :=
              integral_mono (hψ_sm.continuous.integrable_of_hasCompactSupport hψ_supp)
                (integrable_const 1) fun z ↦ (hψ_rng ⟨z, rfl⟩).2
          _ = 1 := by simp [Measure.real]
      exact (RealRMK.rieszMeasure_le_of_eq_one (Λ := equilibriumFunctional c) (f := f)
        (fun z ↦ (hψ_rng ⟨z, rfl⟩).1) hK (fun z hz ↦ interior_subset (hψ_one hz))).trans
        (by simpa using ENNReal.ofReal_le_ofReal hΛ_le)
    let _ : (quadraticEquilibriumMeasure c).Regular :=
      RealRMK.regular_rieszMeasure (equilibriumFunctional c)
    rw [isOpen_univ.measure_eq_iSup_isCompact (μ := quadraticEquilibriumMeasure c)]
    exact iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hK ↦ hK_le K hK
  · let K₀ : Set ℂ := Metric.closedBall (0 : ℂ) (max (max ‖c‖ 2 + 1) (‖escapeTarget c‖ + 1))
    obtain ⟨χ, hχ_sm, hχ_rng, hχ_one, hχ_supp, hχ_tsupp⟩ :=
      (isCompact_closedBall _ _).exists_contDiff_cutoff isOpen_univ (Set.subset_univ K₀)
    let f : CompactlySupportedContinuousMap ℂ ℝ := ⟨⟨χ, hχ_sm.continuous⟩, hχ_supp⟩
    have hΛ_eq : equilibriumFunctional c f = 1 := by
      rw [← RealRMK.integral_rieszMeasure (equilibriumFunctional c) f]
      have htend := tendsto_integral_escapeTarget_quadraticEquilibriumMeasure c
        hχ_sm.continuous hχ_supp
      have hconst : ∀ n, ∫ z, χ z ∂rootAverageMeasure c (escapeTarget c) n = 1 := fun n ↦ by
        let _ := isProbabilityMeasure_rootAverageMeasure c (escapeTarget c) n
        have hae : ∀ᵐ z ∂rootAverageMeasure c (escapeTarget c) n, χ z = 1 :=
          (by rw [ae_iff]; exact rootAverageMeasure_compl_closedBall_eq_zero c _ n :
            ∀ᵐ z ∂rootAverageMeasure c (escapeTarget c) n, z ∈ K₀).mono fun _ hz ↦
            interior_subset (hχ_one hz)
        rw [integral_congr_ae hae]; simp [Measure.real]
      simp_rw [hconst] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
    have hge := RealRMK.le_rieszMeasure_tsupport_subset (Λ := equilibriumFunctional c) (f := f)
      (fun z ↦ hχ_rng ⟨z, rfl⟩) hχ_tsupp
    simpa [quadraticEquilibriumMeasure, hΛ_eq] using hge

/-! ### Harmonicity of the Dynamical Green Function and Support Identification -/

private lemma norm_le_norm_iterate_quadraticMap_aux {c z : ℂ} (hz : max ‖c‖ 2 < ‖z‖) (n : ℕ) :
    ‖z‖ ≤ ‖(Complex.quadraticMap c)^[n] z‖ := by
  have hc : ‖c‖ < ‖z‖ := (le_max_left ‖c‖ 2).trans_lt hz
  have h2 : 2 < ‖z‖ := (le_max_right ‖c‖ 2).trans_lt hz
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have htri := norm_add_le (((Complex.quadraticMap c)^[k] z) ^ 2 + c) (-c)
    rw [add_neg_cancel_right, norm_pow, norm_neg, ← Complex.quadraticMap_def] at htri
    nlinarith [norm_nonneg ((Complex.quadraticMap c)^[k] z)]

/-- The dynamical Green function $G_c$ of $q_c(z) = z^2 + c$ is harmonic on the entire Fatou set
$\mathcal{F}(q_c)$. -/
theorem harmonicOnNhd_dynamicalGreen_fatouSet (c : ℂ) :
    InnerProductSpace.HarmonicOnNhd (Complex.quadraticPoly c).dynamicalGreen
      (fatouSet (Complex.quadraticMap c)) := by
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  have hfatou : fatouSet (Complex.quadraticMap c) =
      interior (Complex.quadraticPoly c).filledJuliaSet ∪
        (Complex.quadraticPoly c).escapingSet := by
    rw [← Complex.eval_quadraticPoly_eq_quadraticMap c]; exact Polynomial.fatouSet_eval_eq hd
  intro z₀ hz₀
  rw [hfatou] at hz₀
  rcases hz₀ with hz_int | hz_esc
  · have hzero : (Complex.quadraticPoly c).dynamicalGreen =ᶠ[𝓝 z₀] (fun _ : ℂ ↦ (0 : ℝ)) := by
      filter_upwards [isOpen_interior.mem_nhds hz_int] with z hz
      exact (Polynomial.dynamicalGreen_eq_zero_iff hd).mpr (interior_subset hz)
    exact ⟨contDiffAt_const.congr_of_eventuallyEq hzero,
      (InnerProductSpace.laplacian_congr_nhds hzero).trans
        (Eventually.of_forall fun z ↦ congr_fun InnerProductSpace.laplacian_const z)⟩
  · rw [Polynomial.mem_escapingSet_iff_tendsto_norm_atTop hd,
      Complex.eval_quadraticPoly_eq_quadraticMap] at hz_esc
    obtain ⟨N, hN⟩ := (hz_esc.eventually_gt_atTop (max ‖c‖ 2 + 1)).exists
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const
        (continuous_norm.comp ((Complex.continuous_quadraticMap c).iterate N))) z₀ hN
    let Ω : Opens ℂ := ⟨Metric.ball z₀ r, Metric.isOpen_ball⟩
    have hharm_ball : InnerProductSpace.HarmonicOnNhd (Complex.quadraticPoly c).dynamicalGreen
        (Ω : Set ℂ) := by
      refine (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (Ω := Ω)
        (Polynomial.continuous_dynamicalGreen hd).continuousOn).mpr ?_
      rw [TauCeti.weaklyHarmonicOn_iff]
      refine ⟨(Polynomial.continuous_dynamicalGreen hd).locallyIntegrable.locallyIntegrableOn _,
        fun φ ↦ ?_⟩
      have hharm_n : ∀ n ≥ N, InnerProductSpace.HarmonicOnNhd
          ((Complex.quadraticPoly c).greenApprox n) (Ω : Set ℂ) := fun n hn z hz ↦ by
        have hNz : max ‖c‖ 2 + 1 < ‖(Complex.quadraticMap c)^[N] z‖ := hball hz
        have hnz_gt : 1 < ‖(Complex.quadraticMap c)^[n] z‖ := by
          have hgrow := norm_le_norm_iterate_quadraticMap_aux
            (by linarith : max ‖c‖ 2 < _) (n - N)
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn] at hgrow
          linarith [le_max_right ‖c‖ 2]
        have hnz_ne : (Complex.quadraticMap c)^[n] z ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero] at hnz_gt; linarith
        have han : AnalyticAt ℂ ((Complex.quadraticMap c)^[n]) z := by
          clear hn hz hNz hnz_gt hnz_ne
          induction n with
          | zero => exact analyticAt_id
          | succ k ih =>
            simpa only [Function.iterate_succ'] using
              (Complex.analyticAt_quadraticMap c ((Complex.quadraticMap c)^[k] z)).comp ih
        have hlog_harm := InnerProductSpace.HarmonicAt.const_smul (c := ((2 : ℝ) ^ n)⁻¹)
          (han.harmonicAt_log_norm hnz_ne)
        have heq_nhds : (Complex.quadraticPoly c).greenApprox n =ᶠ[𝓝 z]
            (((2 : ℝ) ^ n)⁻¹ • fun w ↦ Real.log ‖(Complex.quadraticMap c)^[n] w‖) := by
          filter_upwards [(isOpen_lt continuous_const
            (continuous_norm.comp ((Complex.continuous_quadraticMap c).iterate n))).mem_nhds
            hnz_gt] with w hw
          have hw' : 1 < ‖(Complex.quadraticMap c)^[n] w‖ := hw
          rw [Polynomial.greenApprox_def, Complex.natDegree_quadraticPoly,
            Complex.eval_quadraticPoly_eq_quadraticMap, Nat.cast_ofNat, ← inv_pow,
            max_eq_right hw'.le, Pi.smul_apply, smul_eq_mul]
        exact ⟨hlog_harm.1.congr_of_eventuallyEq heq_nhds,
          (InnerProductSpace.laplacian_congr_nhds heq_nhds).trans hlog_harm.2⟩
      have hΔ_cont := (φ.contDiff.of_le (by simp)).continuous_laplacian
      have hΔ_supp : HasCompactSupport (Laplacian.laplacian (φ : ℂ → ℝ)) :=
        φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_laplacian_subset_aux
      have htend : Tendsto (fun n ↦ ∫ z : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) z •
          (Complex.quadraticPoly c).greenApprox n z) atTop
          (𝓝 (∫ z : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) z •
            (Complex.quadraticPoly c).dynamicalGreen z)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (bound := fun z ↦ |Laplacian.laplacian (φ : ℂ → ℝ) z| *
            ((Complex.quadraticPoly c).dynamicalGreen z + 1))
          (Eventually.of_forall fun n ↦
            (hΔ_cont.smul (Polynomial.continuous_greenApprox _ n)).aestronglyMeasurable)
          ?_
          ((hΔ_cont.abs.mul ((Polynomial.continuous_dynamicalGreen hd).add
            continuous_const)).integrable_of_hasCompactSupport hΔ_supp.abs.mul_right)
          (Eventually.of_forall fun z ↦
            tendsto_const_nhds.smul (Polynomial.tendsto_greenApprox hd z))
        filter_upwards [Metric.tendstoUniformly_iff.mp (Polynomial.tendstoUniformly_greenApprox hd)
          1 zero_lt_one] with n hn
        refine Eventually.of_forall fun z ↦ ?_
        have h1 := hn z
        rw [Real.dist_eq, abs_lt] at h1
        rw [Real.norm_eq_abs, smul_eq_mul, abs_mul,
          abs_of_nonneg (Polynomial.greenApprox_nonneg _ n z)]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      exact tendsto_nhds_unique htend
        (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦
          ((hharm_n n hn).weaklyHarmonicOn.integral_laplacian_smul_eq_zero φ).symm⟩))
    exact hharm_ball z₀ (Metric.mem_ball_self hr)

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

/-- The topological support of `quadraticEquilibriumMeasure c` equals the Julia set
$\mathcal{J}(q_c)$. -/
theorem support_quadraticEquilibriumMeasure_eq_juliaSet (c : ℂ) :
    (quadraticEquilibriumMeasure c).support = juliaSet (Complex.quadraticMap c) := by
  let _ := isProbabilityMeasure_quadraticEquilibriumMeasure c
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  have hfatou_eq : fatouSet (Complex.quadraticMap c) =
      interior (Complex.quadraticPoly c).filledJuliaSet ∪
        (Complex.quadraticPoly c).escapingSet := by
    rw [← Complex.eval_quadraticPoly_eq_quadraticMap c]; exact Polynomial.fatouSet_eval_eq hd
  ext z₀
  constructor
  · intro hz₀
    rw [juliaSet_def]
    intro hfat
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (hfatou_eq.symm ▸ isOpen_interior.union (Polynomial.isOpen_escapingSet hd)) z₀ hfat
    obtain ⟨ψ, hψ_sm, hψ_rng, hψ_one, hψ_supp, hψ_tsupp⟩ :=
      (isCompact_closedBall z₀ (r / 2)).exists_contDiff_cutoff Metric.isOpen_ball
        (Metric.closedBall_subset_ball (by linarith : r / 2 < r))
    let Ω : Opens ℂ := ⟨Metric.ball z₀ r, Metric.isOpen_ball⟩
    let φ : 𝓓(Ω, ℝ) := ⟨ψ, hψ_sm, hψ_supp, hψ_tsupp⟩
    have hharm_Ω : InnerProductSpace.HarmonicOnNhd (Complex.quadraticPoly c).dynamicalGreen
        (Ω : Set ℂ) := (harmonicOnNhd_dynamicalGreen_fatouSet c).mono hball
    have hlap0 : ∫ z : ℂ, Laplacian.laplacian ψ z * (Complex.quadraticPoly c).dynamicalGreen z =
        0 := by
      have h0 := (hharm_Ω.weaklyHarmonicOn (μ := volume)).integral_laplacian_smul_eq_zero φ
      have hφ_coe : (φ : ℂ → ℝ) = ψ := rfl
      rw [hφ_coe] at h0; simpa only [smul_eq_mul] using h0
    exact notMem_support_of_cutoff_integral_zero (half_pos hr) hψ_sm.continuous hψ_supp
      (fun z ↦ (hψ_rng ⟨z, rfl⟩).1)
      (fun z hz ↦ interior_subset (hψ_one (Metric.ball_subset_closedBall hz)))
      (by
        rw [integral_quadraticEquilibriumMeasure_eq_laplacian c (hψ_sm.of_le (by simp)) hψ_supp,
          hlap0, mul_zero]) hz₀
  · intro hz₀
    by_contra hnot
    obtain ⟨U, hU_nhds, hU_zero⟩ := Measure.notMem_support_iff_exists.mp hnot
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    have hball_zero := measure_mono_null hball hU_zero
    let Ω : Opens ℂ := ⟨Metric.ball z₀ r, Metric.isOpen_ball⟩
    have hharm : InnerProductSpace.HarmonicOnNhd (Complex.quadraticPoly c).dynamicalGreen
        (Metric.ball z₀ r) := by
      refine (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (Ω := Ω)
        (Polynomial.continuous_dynamicalGreen hd).continuousOn).mpr ?_
      rw [TauCeti.weaklyHarmonicOn_iff]
      refine ⟨(Polynomial.continuous_dynamicalGreen hd).locallyIntegrable.locallyIntegrableOn _,
        fun φ ↦ ?_⟩
      have hφ_zero : ∫ z, (φ : ℂ → ℝ) z ∂quadraticEquilibriumMeasure c = 0 :=
        integral_eq_zero_of_ae <|
          (by rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hball_zero :
            ∀ᵐ z ∂quadraticEquilibriumMeasure c, z ∉ Metric.ball z₀ r).mono fun _ hz ↦
            image_eq_zero_of_notMem_tsupport fun h ↦ hz (φ.tsupport_subset h)
      have hlap := integral_quadraticEquilibriumMeasure_eq_laplacian c
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
      rw [hφ_zero] at hlap
      simpa only [smul_eq_mul] using
        (mul_eq_zero.mp hlap.symm).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
    have hz₀_K : z₀ ∈ (Complex.quadraticPoly c).filledJuliaSet := by
      have hfr := Polynomial.juliaSet_eval_eq_frontier_filledJuliaSet hd
      rw [Complex.eval_quadraticPoly_eq_quadraticMap] at hfr
      rw [hfr, frontier, (Polynomial.isClosed_filledJuliaSet hd).closure_eq] at hz₀
      exact hz₀.1
    have heq0 := TauCeti.eq_zero_on_of_harmonicOnNhd_of_nonneg_of_eq_zero_of_isOpen
      Metric.isOpen_ball (Metric.mem_ball_self hr) (convex_ball z₀ r).isPreconnected hharm
      (fun z _ ↦ Polynomial.dynamicalGreen_nonneg hd z)
      ((Polynomial.dynamicalGreen_eq_zero_iff hd).mpr hz₀_K)
    rw [juliaSet_def] at hz₀
    exact hz₀ (hfatou_eq.symm ▸ Or.inl (interior_maximal
      (fun z hz ↦ (Polynomial.dynamicalGreen_eq_zero_iff hd).mp (heq0 hz))
      Metric.isOpen_ball (Metric.mem_ball_self hr)))

end

end PaperLib.Dynamics
