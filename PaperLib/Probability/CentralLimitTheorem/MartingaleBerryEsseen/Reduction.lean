module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Perturbation Bounds and $L^4$ Unit-Quadratic-Variation Reduction for Martingale Berry–Esseen

This module develops the quantitative Gaussian Kolmogorov–Smirnov perturbation inequalities and the
first stage of Bolthausen's / Fan's martingale Berry–Esseen proof: reducing any uniformly bounded
martingale difference sequence with arbitrary predictable quadratic variation to a clean unit
predictable quadratic variation martingale at an $L^4$ error cost.

## Main declarations

- `ProbabilityTheory.abs_cdf_gaussianReal_mul_sub_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_mul_gaussianReal_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_div_gaussianReal_le`: Gaussian scale-comparison and
  Kolmogorov–Smirnov scale-transfer inequalities.
- `ProbabilityTheory.kolmogorovSmirnovDist_map_add_gaussianReal_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_add_gaussianReal_le_l2`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_add_gaussianReal_le_variance`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_add_gaussianReal_le_l4`: additive Slutsky-type,
  $L^2$, centered-variance, and $L^4$ Kolmogorov–Smirnov perturbation inequalities against
  `gaussianReal 0 1`.
- `ProbabilityTheory.integral_martingale_sum_pow_four_le`: explicit `L⁴` Burkholder–Rosenthal
  inequality for bounded-increment martingale difference sums.
- `ProbabilityTheory.IsCleanUnitQVMartingale`, `ProbabilityTheory.bolthausenSup`: clean
  $\varepsilon$-bounded martingale differences with deterministic unit predictable quadratic
  variation and their extremal Kolmogorov–Smirnov discrepancy `bolthausenSup ε`.
- `ProbabilityTheory.kolmogorovSmirnovDist_le_bolthausenSup_add_l4`: Stage 1 $L^4$ truncation and
  Rademacher-padding reduction bounding any $\varepsilon$-bounded martingale difference sum by
  `bolthausenSup ε` plus an explicit fifth-root quadratic-variation and maximal fourth-moment error.

## References

* Partha S. Dey, Jaya M. Manthripragada, *Limit Theorems for the Complete Feedback Card Guessing
  Game*, arXiv:2610.17479 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Gaussian Kolmogorov–Smirnov Perturbation and Scale-Transfer Inequalities -/

section PerturbationAndScale

private lemma one_le_sqrt_two_mul_pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
  rw [Real.le_sqrt zero_le_one (by positivity), one_pow]; linarith [Real.two_le_pi]

private lemma mul_gaussianPDFReal_zero_one_le (z : ℝ) :
    |z| * gaussianPDFReal 0 1 z ≤ 1 := by
  have h1 : |z| ≤ Real.exp (z ^ 2 / 2) := by
    rcases le_or_gt |z| 1 with hz | hz
    · exact hz.trans (Real.one_le_exp (by positivity))
    · exact (show |z| ≤ 1 + z ^ 2 / 2 by nlinarith [sq_nonneg (|z| - 1), sq_abs z]).trans
        (by linarith [Real.add_one_le_exp (z ^ 2 / 2)])
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
  calc |z| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2))
      ≤ |z| * Real.exp (-z ^ 2 / 2) := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (inv_le_one_of_one_le₀ one_le_sqrt_two_mul_pi) (Real.exp_pos _).le)
          (abs_nonneg z)).trans_eq (by ring)
    _ ≤ Real.exp (z ^ 2 / 2) * Real.exp (-z ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, show z ^ 2 / 2 + -z ^ 2 / 2 = 0 by ring, Real.exp_zero]

/-- **Gaussian scale-comparison inequality**: for any positive scale `0 < s` and threshold `x : ℝ`,
`|cdf (gaussianReal 0 1) (s * x) - cdf (gaussianReal 0 1) x| ≤ 2 * |s - 1|`. -/
theorem abs_cdf_gaussianReal_mul_sub_le {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |cdf (gaussianReal 0 1) (s * x) - cdf (gaussianReal 0 1) x| ≤ 2 * |s - 1| := by
  rcases le_or_gt (1 / 2 : ℝ) s with hs_ge | hs_lt
  · let g : ℝ → ℝ := (cdf (gaussianReal 0 1)) ∘ fun u : ℝ ↦ u * x
    have hg_deriv (u : ℝ) : HasDerivAt g (gaussianPDFReal 0 1 (u * x) * x) u :=
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (u * x)).comp u
        (by simpa [one_mul] using (hasDerivAt_id u).mul_const x)
    have hg_bound : ∀ u ∈ Set.Ici (1 / 2 : ℝ), ‖gaussianPDFReal 0 1 (u * x) * x‖ ≤ 2 := by
      intro u hu; have hu_pos : 0 < u := by linarith [Set.mem_Ici.mp hu]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), mul_comm]
      have hux : |x| ≤ 2 * |u * x| := by
        rw [abs_mul, abs_of_pos hu_pos]; nlinarith [abs_nonneg x, Set.mem_Ici.mp hu]
      exact (mul_le_mul_of_nonneg_right hux (gaussianPDFReal_nonneg 0 1 _)).trans
        (by linarith [mul_gaussianPDFReal_zero_one_le (u * x)])
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun u ↦ gaussianPDFReal 0 1 (u * x) * x)
      (fun u _ ↦ (hg_deriv u).hasDerivWithinAt) hg_bound (convex_Ici (1 / 2 : ℝ))
      (Set.mem_Ici.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)) (Set.mem_Ici.mpr hs_ge)
    simpa only [g, Function.comp_apply, Real.norm_eq_abs, one_mul] using hmvt
  · have hdiff : |cdf (gaussianReal 0 1) (s * x) - cdf (gaussianReal 0 1) x| ≤ 1 :=
      abs_sub_le_iff.mpr
        ⟨by linarith [cdf_le_one (gaussianReal 0 1) (s * x), cdf_nonneg (gaussianReal 0 1) x],
         by linarith [cdf_le_one (gaussianReal 0 1) x, cdf_nonneg (gaussianReal 0 1) (s * x)]⟩
    rw [abs_of_neg (by linarith : s - 1 < 0)]; linarith

/-- **Multiplicative Kolmogorov–Smirnov inequality for `gaussianReal 0 1`**: for any `0 < s`,
`kolmogorovSmirnovDist ((gaussianReal 0 1).map (fun z ↦ s * z)) (gaussianReal 0 1) ≤
  2 * |s - 1|`. -/
theorem kolmogorovSmirnovDist_map_mul_gaussianReal_le {s : ℝ} (hs : 0 < s) :
    kolmogorovSmirnovDist ((gaussianReal 0 1).map (fun z ↦ s * z)) (gaussianReal 0 1) ≤
      2 * |s - 1| := by
  rw [kolmogorovSmirnovDist_le_iff]; intro x
  have hcdf_scale : cdf ((gaussianReal 0 1).map (fun z ↦ s * z)) x =
      cdf (gaussianReal 0 1) (s⁻¹ * x) := by
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply (measurable_const_mul s) measurableSet_Iic]
    congr 1; ext z; simp only [Set.mem_preimage, Set.mem_Iic, inv_mul_eq_div, ← le_div_iff₀' hs]
  rw [hcdf_scale]
  simpa only [mul_inv_cancel_left₀ hs.ne', abs_sub_comm] using
    abs_cdf_gaussianReal_mul_sub_le hs (s⁻¹ * x)

section MeasureMapBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Scale-transfer Kolmogorov–Smirnov inequality**: for any probability measure `P` on `Ω`,
a.e.-measurable `W : Ω → ℝ`, and positive scale `0 < s`,
`kolmogorovSmirnovDist (P.map (fun ω ↦ W ω / s)) (gaussianReal 0 1) ≤
  kolmogorovSmirnovDist (P.map W) (gaussianReal 0 1) + 2 * |s - 1|`. -/
theorem kolmogorovSmirnovDist_map_div_gaussianReal_le [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : AEMeasurable W P) {s : ℝ} (hs : 0 < s) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ W ω / s)) (gaussianReal 0 1) ≤
      kolmogorovSmirnovDist (P.map W) (gaussianReal 0 1) + 2 * |s - 1| := by
  rw [kolmogorovSmirnovDist_le_iff]; intro x
  have hcdf_div : cdf (P.map (fun ω ↦ W ω / s)) x = cdf (P.map W) (s * x) := by
    rw [cdf_eq_real, cdf_eq_real,
      map_measureReal_apply_of_aemeasurable (hW.div_const s) measurableSet_Iic,
      map_measureReal_apply_of_aemeasurable hW measurableSet_Iic]
    congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_Iic, div_le_iff₀ hs, mul_comm x s]
  rw [hcdf_div]
  exact (abs_sub_le _ (cdf (gaussianReal 0 1) (s * x)) _).trans (add_le_add
    (abs_cdf_sub_le_kolmogorovSmirnovDist (P.map W) (gaussianReal 0 1) (s * x))
    (abs_cdf_gaussianReal_mul_sub_le hs x))

/-- **Additive Slutsky-type Kolmogorov–Smirnov perturbation bound** against `gaussianReal 0 1`:
for a.e.-measurable random variables `Z, U : Ω → ℝ` on a probability space `(Ω, P)` and any
threshold `0 < δ`,
`kolmogorovSmirnovDist (P.map (fun ω ↦ Z ω + U ω)) (gaussianReal 0 1) ≤
  kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 1) + δ / √(2 * π) + P.real {ω | δ < |U ω|}`. -/
theorem kolmogorovSmirnovDist_map_add_gaussianReal_le [IsProbabilityMeasure P] {Z U : Ω → ℝ}
    (hZ : AEMeasurable Z P) (hU : AEMeasurable U P) {δ : ℝ} (hδ : 0 < δ) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ Z ω + U ω)) (gaussianReal 0 1) ≤
      kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 1) +
        δ / Real.sqrt (2 * Real.pi) + P.real {ω | δ < |U ω|} := by
  rw [kolmogorovSmirnovDist_le_iff]; intro x
  have hZU : AEMeasurable (fun ω ↦ Z ω + U ω) P := hZ.add hU
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hZU measurableSet_Iic]
  have hcdf_z (t : ℝ) : P.real (Z ⁻¹' Set.Iic t) = cdf (P.map Z) t := by
    rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hZ measurableSet_Iic]
  have hupper : P.real ((fun ω ↦ Z ω + U ω) ⁻¹' Set.Iic x) ≤
      cdf (P.map Z) (x + δ) + P.real {ω | δ < |U ω|} := by
    rw [← hcdf_z (x + δ)]
    refine (measureReal_mono (μ := P) fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    exact or_iff_not_imp_right.mpr fun h ↦ by linarith [(abs_le.mp (not_lt.mp h)).1]
  have hlower : cdf (P.map Z) (x - δ) - P.real {ω | δ < |U ω|} ≤
      P.real ((fun ω ↦ Z ω + U ω) ⁻¹' Set.Iic x) := by
    rw [← hcdf_z (x - δ), sub_le_iff_le_add]
    refine (measureReal_mono (μ := P) fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    exact or_iff_not_imp_right.mpr fun h ↦ by linarith [(abs_le.mp (not_lt.mp h)).2]
  have hlip_plus : cdf (gaussianReal 0 1) (x + δ) - cdf (gaussianReal 0 1) x ≤
      δ / Real.sqrt (2 * Real.pi) := by
    have h := abs_cdf_gaussianReal_sub_le 0 one_ne_zero (x + δ) x
    simp only [NNReal.coe_one, mul_one, add_sub_cancel_left, abs_of_pos hδ, inv_mul_eq_div] at h
    exact (le_abs_self _).trans h
  have hlip_minus : cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (x - δ) ≤
      δ / Real.sqrt (2 * Real.pi) := by
    have h := abs_cdf_gaussianReal_sub_le 0 one_ne_zero x (x - δ)
    simp only [NNReal.coe_one, mul_one, sub_sub_cancel, abs_of_pos hδ, inv_mul_eq_div] at h
    exact (le_abs_self _).trans h
  have hks_plus := (abs_le.mp
    (abs_cdf_sub_le_kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 1) (x + δ))).2
  have hks_minus := (abs_le.mp
    (abs_cdf_sub_le_kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 1) (x - δ))).1
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma kolmogorovSmirnovDist_map_add_gaussianReal_le_pow [IsProbabilityMeasure P]
    {Z U : Ω → ℝ} {k : ℕ} (hk : 1 ≤ k) (hZ : AEMeasurable Z P) (hU : MemLp U k P)
    (hpow_eq : ∀ ω, |U ω| ^ k = U ω ^ k) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ Z ω + U ω)) (gaussianReal 0 1) ≤
      kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 1) +
        2 * (∫ ω, U ω ^ k ∂P) ^ (1 / ((k : ℝ) + 1)) := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hp_int : Integrable (fun ω ↦ U ω ^ k) P :=
    (hU.integrable_norm_pow hk0).congr (.of_forall fun ω ↦ by
      change ‖U ω‖ ^ k = U ω ^ k; rw [Real.norm_eq_abs, hpow_eq])
  have hp_nn : ∀ ω, (0 : ℝ) ≤ U ω ^ k := fun ω ↦ by rw [← hpow_eq]; positivity
  set mk : ℝ := ∫ ω, U ω ^ k ∂P with hmk_def
  rcases (integral_nonneg (μ := P) (f := fun ω ↦ U ω ^ k) hp_nn).eq_or_lt with hm0 | hm_pos
  · have hae := (integral_eq_zero_iff_of_nonneg hp_nn hp_int).mp hm0.symm
    have hadd : (fun ω ↦ Z ω + U ω) =ᵐ[P] Z := hae.mono fun ω hω ↦ by
      simp [pow_eq_zero_iff hk0 |>.mp (hω : U ω ^ k = 0)]
    rw [Measure.map_congr hadd, hmk_def, ← hm0, Real.zero_rpow (by positivity), mul_zero, add_zero]
  · set δ : ℝ := mk ^ (1 / ((k : ℝ) + 1))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hm_pos _
    have hδ_pow : δ ^ (k + 1) = mk := by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [← Real.rpow_natCast δ (k + 1), ← Real.rpow_mul hm_pos.le]
      push_cast; rw [one_div_mul_cancel hk1, Real.rpow_one]
    have hmarkov : P.real {ω | δ < |U ω|} ≤ δ := by
      have hsub : {ω | δ < |U ω|} ⊆ {ω | δ ^ k ≤ U ω ^ k} := fun ω (hω : δ < |U ω|) ↦
        (pow_le_pow_left₀ hδ_pos.le hω.le k).trans_eq (hpow_eq ω)
      have hmul : δ ^ k * P.real {ω | δ ^ k ≤ U ω ^ k} ≤ δ ^ k * δ :=
        (mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω ↦ U ω ^ k)
          (.of_forall hp_nn) hp_int (δ ^ k)).trans_eq (by rw [← hmk_def, ← hδ_pow, pow_succ])
      exact (measureReal_mono hsub).trans (le_of_mul_le_mul_left hmul (pow_pos hδ_pos k))
    exact (kolmogorovSmirnovDist_map_add_gaussianReal_le hZ hU.aestronglyMeasurable.aemeasurable
      hδ_pos).trans (by linarith [div_le_self hδ_pos.le one_le_sqrt_two_mul_pi])

/-- **Optimized `L²` Kolmogorov–Smirnov perturbation bound**: for a.e.-measurable `Z : Ω → ℝ` and
`U ∈ L²(P)` on a probability space `(Ω, P)`, balancing `δ = (∫ ω, U ω ^ 2 ∂P) ^ (1 / 3 : ℝ)` yields
`kolmogorovSmirnovDist (P.map (fun ω ↦ Z ω + U ω)) (gaussianReal 0 1) ≤
  kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 1) + 2 * (∫ ω, U ω ^ 2 ∂P) ^ (1 / 3 : ℝ)`. -/
theorem kolmogorovSmirnovDist_map_add_gaussianReal_le_l2 [IsProbabilityMeasure P] {Z U : Ω → ℝ}
    (hZ : AEMeasurable Z P) (hU : MemLp U 2 P) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ Z ω + U ω)) (gaussianReal 0 1) ≤
      kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 1) +
        2 * (∫ ω, U ω ^ 2 ∂P) ^ (1 / 3 : ℝ) := by
  have h := kolmogorovSmirnovDist_map_add_gaussianReal_le_pow (k := 2) (by omega) hZ hU
    fun ω ↦ sq_abs (U ω)
  rwa [show (1 : ℝ) / ((2 : ℕ) + 1) = 1 / 3 by norm_num] at h

/-- **Centered variance `L²` Kolmogorov–Smirnov perturbation bound**: when `U ∈ L²(P)` has zero
mean `∫ ω, U ω ∂P = 0`,
`kolmogorovSmirnovDist (P.map (fun ω ↦ Z ω + U ω)) (gaussianReal 0 1) ≤
  kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 1) + 2 * Var[U; P] ^ (1 / 3 : ℝ)`. -/
theorem kolmogorovSmirnovDist_map_add_gaussianReal_le_variance [IsProbabilityMeasure P]
    {Z U : Ω → ℝ} (hZ : AEMeasurable Z P) (hU : MemLp U 2 P) (hmean : ∫ ω, U ω ∂P = 0) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ Z ω + U ω)) (gaussianReal 0 1) ≤
      kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 1) +
        2 * Var[U; P] ^ (1 / 3 : ℝ) := by
  rw [variance_eq_integral hU.aestronglyMeasurable.aemeasurable, hmean]; simp only [sub_zero]
  exact kolmogorovSmirnovDist_map_add_gaussianReal_le_l2 hZ hU

/-- **Optimized `L⁴` Kolmogorov–Smirnov perturbation bound**: for a.e.-measurable `Z : Ω → ℝ` and
`U ∈ L⁴(P)` on a probability space `(Ω, P)`, balancing `δ = (∫ ω, U ω ^ 4 ∂P) ^ (1 / 5 : ℝ)` yields
`kolmogorovSmirnovDist (P.map (fun ω ↦ Z ω + U ω)) (gaussianReal 0 1) ≤
  kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 1) + 2 * (∫ ω, U ω ^ 4 ∂P) ^ (1 / 5 : ℝ)`. -/
theorem kolmogorovSmirnovDist_map_add_gaussianReal_le_l4 [IsProbabilityMeasure P] {Z U : Ω → ℝ}
    (hZ : AEMeasurable Z P) (hU : MemLp U 4 P) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ Z ω + U ω)) (gaussianReal 0 1) ≤
      kolmogorovSmirnovDist (P.map Z) (gaussianReal 0 1) +
        2 * (∫ ω, U ω ^ 4 ∂P) ^ (1 / 5 : ℝ) := by
  have h := kolmogorovSmirnovDist_map_add_gaussianReal_le_pow (k := 4) (by omega) hZ hU
    fun ω ↦ by rw [show |U ω| ^ 4 = (|U ω| ^ 2) ^ 2 by ring, sq_abs]; ring
  rwa [show (1 : ℝ) / ((4 : ℕ) + 1) = 1 / 5 by norm_num] at h

end MeasureMapBounds

end PerturbationAndScale

/-! ### Stage 1: Clean Unit-QV Martingales and `L⁴` Reduction -/

section UnitQuadVarReduction

private lemma fold_max_nonneg (m : ℕ) (f : ℕ → ℝ) : 0 ≤ (Finset.range m).fold max 0 f := by
  suffices h : ∀ s : Finset ℕ, 0 ≤ s.fold max (0 : ℝ) f from h (Finset.range m)
  intro s; induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.fold_insert hat]; exact ih.trans (le_max_right _ _)

private lemma stronglyMeasurable_fold_max {Ω₀ : Type*} [MeasurableSpace Ω₀] (m : ℕ)
    (g : ℕ → Ω₀ → ℝ) (hg : ∀ j < m, StronglyMeasurable (g j)) :
    StronglyMeasurable (fun ω ↦ (Finset.range m).fold max 0 (fun j ↦ g j ω)) := by
  suffices ∀ s : Finset ℕ, (∀ j ∈ s, j < m) →
      StronglyMeasurable (fun ω ↦ s.fold max (0 : ℝ) (fun j ↦ g j ω)) from
    this _ fun _ hj ↦ Finset.mem_range.mp hj
  intro s; induction s using Finset.induction with
  | empty => exact fun _ ↦ stronglyMeasurable_const
  | insert a t hat ih =>
    intro hsub
    have heq : (fun ω ↦ (insert a t).fold max (0 : ℝ) (fun j ↦ g j ω)) =
        fun ω ↦ max (g a ω) (t.fold max (0 : ℝ) (fun j ↦ g j ω)) :=
      funext fun _ ↦ Finset.fold_insert hat
    exact heq ▸ (hg a (hsub a (Finset.mem_insert_self a t))).sup
      (ih fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))

private lemma le_fold_max_of_lt {m j : ℕ} (hj : j < m) (f : ℕ → ℝ) :
    f j ≤ (Finset.range m).fold max 0 f := by
  suffices ∀ s : Finset ℕ, j ∈ s → f j ≤ s.fold max (0 : ℝ) f from this _ (Finset.mem_range.mpr hj)
  intro s; induction s using Finset.induction with
  | empty => exact fun hi ↦ (Finset.notMem_empty _ hi).elim
  | insert a t hat ih =>
    intro hi; rw [Finset.fold_insert hat]
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact le_max_left _ _
    · exact (ih hit).trans (le_max_right _ _)

private lemma fold_max_le_of_le {m : ℕ} {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j < m, f j ≤ C) : (Finset.range m).fold max 0 f ≤ C := by
  suffices ∀ s : Finset ℕ, (∀ j ∈ s, j < m) → s.fold max (0 : ℝ) f ≤ C from
    this _ fun _ hj ↦ Finset.mem_range.mp hj
  intro s; induction s using Finset.induction with
  | empty => exact fun _ ↦ by simpa using hC
  | insert a t hat ih =>
    intro hsub; rw [Finset.fold_insert hat]
    exact max_le (hf a (hsub a (Finset.mem_insert_self a t)))
      (ih fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))

private lemma memLp_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ} (hf : StronglyMeasurable f)
    (hb : ∀ᵐ ω ∂μ, |f ω| ≤ C) (p : ℝ≥0∞) : MemLp f p μ :=
  MemLp.of_bound hf.aestronglyMeasurable C (hb.mono fun _ hω ↦ (Real.norm_eq_abs _).trans_le hω)

private lemma memLp_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ} (hf : StronglyMeasurable f)
    (hb : ∀ ω, |f ω| ≤ C) (p : ℝ≥0∞) : MemLp f p μ :=
  memLp_of_ae_abs_le hf (.of_forall hb) p

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ} (hf : StronglyMeasurable f)
    (hb : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  (memLp_of_abs_le hf hb 1).integrable le_rfl

private lemma integrable_pow_four_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 μ) : Integrable (fun ω ↦ f ω ^ 4) μ :=
  (hf.integrable_norm_pow (by norm_num)).congr (.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_eq_abs, show |f ω| ^ 4 = (|f ω| ^ 2) ^ 2 by ring, sq_abs]; ring)

private lemma condExp_mul_bdd_left {Ω₀ : Type*} {m₀ mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsFiniteMeasure μ] (hm : m₀ ≤ mΩ₀) {f g h : Ω₀ → ℝ}
    (hf : StronglyMeasurable[m₀] f) (hg : Integrable g μ) (B : ℝ)
    (hb : ∀ ω, ‖f ω‖ ≤ B) (hce : μ[g | m₀] =ᵐ[μ] h) :
    μ[fun ω ↦ f ω * g ω | m₀] =ᵐ[μ] fun ω ↦ f ω * h ω :=
  (condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) hm hf hg B (.of_forall hb)).trans
    (hce.mono fun _ hω ↦ by simp [hω])

private lemma abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring

private lemma integral_mul_eq_of_ae_abs_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {F X Y : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : StronglyMeasurable[m] F) (hFb : ∀ᵐ ω ∂μ, |F ω| ≤ C) (hX : Integrable X μ)
    (hY : μ[X | m] =ᵐ[μ] Y) :
    Integrable (fun ω ↦ F ω * X ω) μ ∧ ∫ ω, F ω * X ω ∂μ = ∫ ω, F ω * Y ω ∂μ := by
  let G : Ω → ℝ := fun ω ↦ if |F ω| ≤ C then F ω else 0
  have hG_sm : StronglyMeasurable[m] G := hF.piecewise
    ((continuous_abs.comp_stronglyMeasurable hF).measurable measurableSet_Iic)
    stronglyMeasurable_const
  have hG_bdd (ω : Ω) : ‖G ω‖ ≤ C := by
    dsimp only [G]; split_ifs with h <;> simp [Real.norm_eq_abs, h, hC]
  have hGF : G =ᵐ[μ] F := hFb.mono fun ω h ↦ by simp [G, h]
  refine ⟨(Integrable.bdd_mul hX (hG_sm.mono hm).aestronglyMeasurable
    (.of_forall hG_bdd)).congr (hGF.mono fun _ h ↦ by dsimp only at h ⊢; rw [h]), ?_⟩
  have hpull : μ[fun ω ↦ G ω * X ω | m] =ᵐ[μ] fun ω ↦ G ω * Y ω :=
    condExp_mul_bdd_left hm hG_sm hX C hG_bdd hY
  have hc1 : ∫ ω, F ω * X ω ∂μ = ∫ ω, G ω * X ω ∂μ :=
    integral_congr_ae (hGF.symm.mono fun _ h ↦ by dsimp only at h ⊢; rw [h])
  rw [hc1, ← integral_condExp hm, integral_congr_ae hpull]
  exact integral_congr_ae (hGF.mono fun _ h ↦ by dsimp only at h ⊢; rw [h])

private lemma sum_integral_martingale_diff_pow_four_le {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {ℱ₀ : Filtration ℕ mΩ₀}
    {d w : ℕ → Ω₀ → ℝ} {m : ℕ} {B : ℝ}
    (hd_sm : ∀ j < m, StronglyMeasurable[ℱ₀ (j + 1)] (d j))
    (hd_bdd : ∀ j < m, ∀ᵐ ω ∂μ, |d j ω| ≤ B)
    (hw_sm : ∀ j < m, StronglyMeasurable[ℱ₀ j] (w j))
    (hw_ae : ∀ j < m, w j =ᵐ[μ] μ[fun ω ↦ d j ω ^ 2 | ℱ₀ j])
    (hw_nn : ∀ j < m, ∀ ω, 0 ≤ w j ω) (hw_bdd : ∀ j < m, ∀ ω, w j ω ≤ B ^ 2) :
    ∑ p ∈ Finset.range m, ∫ ω, d p ω ^ 4 ∂μ ≤
      4 * ∫ ω, (Finset.range m).fold max 0 (fun j ↦ d j ω ^ 4) ∂μ +
        4 * ∫ ω, (∑ j ∈ Finset.range m, w j ω) ^ 2 ∂μ := by
  have hd_mem (j : ℕ) (hj : j < m) (r : ℝ≥0∞) : MemLp (d j) r μ :=
    memLp_of_ae_abs_le ((hd_sm j hj).mono (ℱ₀.le (j + 1))) (hd_bdd j hj) r
  have hint_dp4 (p : ℕ) (hp : p < m) := integrable_pow_four_of_memLp (hd_mem p hp 4)
  have hint_dp2 (p : ℕ) (hp : p < m) := (hd_mem p hp 2).integrable_sq
  let W : Ω₀ → ℝ := fun ω ↦ ∑ j ∈ Finset.range m, w j ω
  have hW_mem2 : MemLp W 2 μ := memLp_of_abs_le (C := m * B ^ 2)
    (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hw_sm j (Finset.mem_range.mp hj)).mono (ℱ₀.le j)) (fun ω ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun j hj ↦ hw_nn j (Finset.mem_range.mp hj) ω)]
      exact (Finset.sum_le_sum (g := fun _ ↦ B ^ 2) fun j hj ↦
        hw_bdd j (Finset.mem_range.mp hj) ω).trans_eq (by simp)) 2
  let D_max : Ω₀ → ℝ := fun ω ↦ (Finset.range m).fold max 0 (fun j ↦ d j ω ^ 4)
  have hDmax_nn (ω : Ω₀) : 0 ≤ D_max ω := fold_max_nonneg m (fun j ↦ d j ω ^ 4)
  have hDmax_int : Integrable D_max μ := by
    refine (memLp_of_ae_abs_le (C := B ^ 4) (stronglyMeasurable_fold_max m
      (fun j ω ↦ d j ω ^ 4) fun j hj ↦ ((hd_sm j hj).mono (ℱ₀.le (j + 1))).pow 4) ?_ 1).integrable
      le_rfl
    filter_upwards [eventually_all.mpr fun j : Fin m ↦ hd_bdd j.val j.isLt] with ω hω
    rw [abs_of_nonneg (hDmax_nn ω)]
    exact fold_max_le_of_le (by positivity) fun j hj ↦
      (abs_pow_four (d j ω)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hω ⟨j, hj⟩) 4)
  let Q_d : Ω₀ → ℝ := fun ω ↦ ∑ j ∈ Finset.range m, d j ω ^ 2
  have hQd_mem2 : MemLp Q_d 2 μ := by
    refine memLp_of_ae_abs_le (C := m * B ^ 2) (f := Q_d) (Finset.stronglyMeasurable_fun_sum _
      fun j hj ↦ ((hd_sm j (Finset.mem_range.mp hj)).mono (ℱ₀.le (j + 1))).pow 2) ?_ 2
    filter_upwards [eventually_all.mpr fun j : Fin m ↦ hd_bdd j.val j.isLt] with ω hω
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine (Finset.sum_le_sum (g := fun _ ↦ B ^ 2) fun j hj ↦ ?_).trans_eq (by simp)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hω ⟨j, Finset.mem_range.mp hj⟩) 2
  let S₄ : ℝ := ∑ p ∈ Finset.range m, ∫ ω, d p ω ^ 4 ∂μ
  have horth : ∫ ω, (Q_d ω - W ω) ^ 2 ∂μ ≤ S₄ := by
    let e : ℕ → Ω₀ → ℝ := fun j ω ↦ d j ω ^ 2 - w j ω
    have he_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ₀ (j + 1)] (e j) :=
      ((hd_sm j hj).pow 2).sub ((hw_sm j hj).mono (ℱ₀.mono (Nat.le_succ j)))
    have he_mem2 (j : ℕ) (hj : j < m) : MemLp (e j) 2 μ :=
      memLp_of_ae_abs_le (C := 2 * B ^ 2) ((he_sm j hj).mono (ℱ₀.le (j + 1)))
        ((hd_bdd j hj).mono fun ω hω ↦ abs_le.mpr
          ⟨by linarith [sq_nonneg (d j ω), sq_nonneg B, hw_bdd j hj ω],
           by linarith [sq_nonneg B, hw_nn j hj ω,
             (sq_abs (d j ω)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hω 2)]⟩) 2
    have he_cond (j : ℕ) (hj : j < m) : μ[e j | ℱ₀ j] =ᵐ[μ] 0 := by
      have hw_int : Integrable (w j) μ := integrable_condExp.congr (hw_ae j hj).symm
      refine (condExp_sub (hint_dp2 j hj) hw_int (ℱ₀ j)).trans ?_
      have hwc := condExp_of_stronglyMeasurable (ℱ₀.le j) (hw_sm j hj) hw_int
      filter_upwards [hw_ae j hj] with ω hω; simp [Pi.sub_apply, hwc, hω]
    have hcross_zero (i j : ℕ) (hij : i < j) (hj : j < m) : ∫ ω, e i ω * e j ω ∂μ = 0 := by
      have hi : i < m := hij.trans hj
      have hpull : μ[e i * e j | ℱ₀ j] =ᵐ[μ] 0 :=
        (condExp_mul_of_stronglyMeasurable_left
          ((he_sm i hi).mono (ℱ₀.mono (Nat.succ_le_of_lt hij)))
          ((he_mem2 i hi).integrable_mul (he_mem2 j hj))
          ((he_mem2 j hj).integrable one_le_two)).trans ((he_cond j hj).mono fun _ h ↦ by simp [h])
      change ∫ ω, (e i * e j) ω ∂μ = 0
      rw [← integral_condExp (ℱ₀.le j), integral_congr_ae hpull]; simp
    have hdiag_le (j : ℕ) (hj : j < m) : ∫ ω, e j ω * e j ω ∂μ ≤ ∫ ω, d j ω ^ 4 ∂μ := by
      obtain ⟨hw_d2_int, hw_d2_eq⟩ := integral_mul_eq_of_ae_abs_le (ℱ₀.le j) (sq_nonneg B)
        (hw_sm j hj) (.of_forall fun ω ↦ by rw [abs_of_nonneg (hw_nn j hj ω)]; exact hw_bdd j hj ω)
        (hint_dp2 j hj) (hw_ae j hj).symm
      have hw2_int := (memLp_of_abs_le (μ := μ) ((hw_sm j hj).mono (ℱ₀.le j)) (fun ω ↦ by
        rw [abs_of_nonneg (hw_nn j hj ω)]; exact hw_bdd j hj ω) 2).integrable_sq
      have hadd := integral_add ((hint_dp4 j hj).sub (hw_d2_int.const_mul 2)) hw2_int
      have hsub := integral_sub (hint_dp4 j hj) (hw_d2_int.const_mul 2)
      simp only [Pi.sub_apply] at hadd hsub
      rw [show (fun ω ↦ e j ω * e j ω) = fun ω ↦ d j ω ^ 4 - 2 * (w j ω * d j ω ^ 2) + w j ω ^ 2 by
        ext ω; dsimp only [e]; ring, hadd, hsub, integral_const_mul, hw_d2_eq]
      linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (w j ω),
        show ∫ ω, w j ω * w j ω ∂μ = ∫ ω, w j ω ^ 2 ∂μ by simp_rw [sq]]
    have hprod_int (i j : ℕ) (hi : i ∈ Finset.range m) (hj : j ∈ Finset.range m) :
        Integrable (fun ω ↦ e i ω * e j ω) μ :=
      (he_mem2 i (Finset.mem_range.mp hi)).integrable_mul (he_mem2 j (Finset.mem_range.mp hj))
    rw [show (fun ω ↦ (Q_d ω - W ω) ^ 2) =
        fun ω ↦ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, e i ω * e j ω by
      ext ω; simp only [Q_d, W, e, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum],
      integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hprod_int i j hi hj]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [integral_finsetSum _ fun j hj ↦ hprod_int i j hi hj, Finset.sum_eq_single i
      (fun j hj hji ↦ (lt_or_gt_of_ne hji).elim
        (fun hlt ↦ by
          simp_rw [mul_comm (e i _)]; exact hcross_zero j i hlt (Finset.mem_range.mp hi))
        (fun hgt ↦ hcross_zero i j hgt (Finset.mem_range.mp hj))) (fun h ↦ (h hi).elim)]
    exact hdiag_le i (Finset.mem_range.mp hi)
  have hQd2_le : ∫ ω, Q_d ω ^ 2 ∂μ ≤ 2 * S₄ + 2 * ∫ ω, W ω ^ 2 ∂μ := by
    have hs : Integrable (fun ω ↦ (Q_d ω - W ω) ^ 2) μ := (hQd_mem2.sub hW_mem2).integrable_sq
    have hm := (integral_mono hQd_mem2.integrable_sq ((hs.const_mul 2).add
      (hW_mem2.integrable_sq.const_mul 2)) fun ω ↦ by
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (Q_d ω - 2 * W ω)]).trans_eq
      (integral_add (hs.const_mul 2) (hW_mem2.integrable_sq.const_mul 2))
    rw [integral_const_mul, integral_const_mul] at hm; linarith
  have hpt (ω : Ω₀) : ∑ j ∈ Finset.range m, d j ω ^ 4 ≤ 2 * D_max ω + (1 / 8 : ℝ) * Q_d ω ^ 2 := by
    have hs : ∑ j ∈ Finset.range m, d j ω ^ 4 ≤ Real.sqrt (D_max ω) * Q_d ω := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hdj2 : d j ω ^ 2 ≤ Real.sqrt (D_max ω) := by
        rw [Real.le_sqrt (sq_nonneg _) (hDmax_nn ω), show (d j ω ^ 2) ^ 2 = d j ω ^ 4 by ring]
        exact le_fold_max_of_lt (Finset.mem_range.mp hj) (fun r ↦ d r ω ^ 4)
      exact (show d j ω ^ 4 = d j ω ^ 2 * d j ω ^ 2 by ring).trans_le
        (mul_le_mul_of_nonneg_right hdj2 (sq_nonneg _))
    nlinarith [sq_nonneg (2 * Real.sqrt (D_max ω) - Q_d ω / 2), Real.sq_sqrt (hDmax_nn ω)]
  have hm := (integral_mono (integrable_finsetSum _ fun j hj ↦ hint_dp4 j (Finset.mem_range.mp hj))
    ((hDmax_int.const_mul 2).add (hQd_mem2.integrable_sq.const_mul (1 / 8 : ℝ))) hpt).trans_eq
    (integral_add (hDmax_int.const_mul 2) (hQd_mem2.integrable_sq.const_mul (1 / 8 : ℝ)))
  rw [integral_finsetSum _ fun j hj ↦ hint_dp4 j (Finset.mem_range.mp hj),
    integral_const_mul, integral_const_mul] at hm
  linarith [integral_nonneg (μ := μ) (f := D_max) hDmax_nn,
    integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (W ω)]

/-- **Explicit `L⁴` Burkholder–Rosenthal inequality** for a bounded-increment martingale difference
sequence on `Finset.range m`: the fourth moment of `∑ j < m, d j` is bounded by
`400 * ∫ (∑ j < m, w j)^2 + 24 * ∫ max_{j < m} d_j^4`. -/
theorem integral_martingale_sum_pow_four_le {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {ℱ₀ : Filtration ℕ mΩ₀}
    {d w : ℕ → Ω₀ → ℝ} {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hd_sm : ∀ j < m, StronglyMeasurable[ℱ₀ (j + 1)] (d j))
    (hd_bdd : ∀ j < m, ∀ᵐ ω ∂μ, |d j ω| ≤ B) (hd_cond : ∀ j < m, μ[d j | ℱ₀ j] =ᵐ[μ] 0)
    (hw_sm : ∀ j < m, StronglyMeasurable[ℱ₀ j] (w j))
    (hw_ae : ∀ j < m, w j =ᵐ[μ] μ[fun ω ↦ d j ω ^ 2 | ℱ₀ j])
    (hw_nn : ∀ j < m, ∀ ω, 0 ≤ w j ω) (hw_bdd : ∀ j < m, ∀ ω, w j ω ≤ B ^ 2) :
    ∫ ω, (∑ j ∈ Finset.range m, d j ω) ^ 4 ∂μ ≤
      400 * ∫ ω, (∑ j ∈ Finset.range m, w j ω) ^ 2 ∂μ +
        24 * ∫ ω, (Finset.range m).fold max 0 (fun j ↦ d j ω ^ 4) ∂μ := by
  let d' : ℕ → Ω₀ → ℝ := fun j ω ↦ if j < m then d j ω else 0
  let M : ℕ → Ω₀ → ℝ := fun p ω ↦ ∑ j ∈ Finset.range p, d' j ω
  have hd'_sm (j : ℕ) : StronglyMeasurable[ℱ₀ (j + 1)] (d' j) := by
    by_cases hj : j < m
    · simpa only [d', ite_eq_left hj] using hd_sm j hj
    · simpa only [d', ite_eq_right hj] using stronglyMeasurable_const
  have hd'_bdd (j : ℕ) : ∀ᵐ ω ∂μ, |d' j ω| ≤ B := by
    by_cases hj : j < m
    · simpa only [d', ite_eq_left hj] using hd_bdd j hj
    · exact .of_forall fun _ ↦ by simp [d', hj, hB]
  have hd'_mem (j : ℕ) (r : ℝ≥0∞) :=
    memLp_of_ae_abs_le ((hd'_sm j).mono (ℱ₀.le (j + 1))) (hd'_bdd j) r
  have hM_sm (p : ℕ) : StronglyMeasurable[ℱ₀ p] (M p) :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hd'_sm j).mono (ℱ₀.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
  have hM_bdd (p : ℕ) : ∀ᵐ ω ∂μ, |M p ω| ≤ p * B := by
    filter_upwards [eventually_all.mpr fun j : Fin p ↦ hd'_bdd j.val] with ω hω
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ B) fun j hj ↦
      hω ⟨j, Finset.mem_range.mp hj⟩).trans_eq (by simp))
  have hM_mem (p : ℕ) (r : ℝ≥0∞) := memLp_of_ae_abs_le ((hM_sm p).mono (ℱ₀.le p)) (hM_bdd p) r
  have hM_mart : Martingale M ℱ₀ μ :=
    martingale_of_condExp_sub_eq_zero_nat hM_sm (fun p ↦ (hM_mem p 1).integrable le_rfl) fun p ↦ by
      rw [show M (p + 1) - M p = d' p by ext ω; simp [M, Finset.sum_range_succ]]
      by_cases hp : p < m
      · simpa only [d', ite_eq_left hp] using hd_cond p hp
      · simp only [d', ite_eq_right hp]
        change μ[(0 : Ω₀ → ℝ) | ℱ₀ p] =ᵐ[μ] 0; rw [condExp_zero]
  have hN_sub : Submartingale (fun p ω ↦ |M p ω|) ℱ₀ μ := by
    simpa only [Real.norm_eq_abs] using hM_mart.submartingale_norm
  have hmax_l4 : ∫ ω, partialSups (fun p ω' ↦ |M p ω'|) m ω ^ 4 ∂μ ≤
      (4 / 3 : ℝ) ^ 4 * ∫ ω, M m ω ^ 4 ∂μ := by
    have hdoob := hN_sub.integral_rpow_partialSups_le_of_nonneg (p := 4)
      (.of_forall fun _ ↦ abs_nonneg _) m (.of_forall fun _ ↦ abs_nonneg _) (by norm_num)
      (by simpa using (hM_mem m (ENNReal.ofReal 4)).norm)
    have h43 : ((4 : ℝ) / (4 - 1)) ^ (4 : ℝ) = (4 / 3 : ℝ) ^ 4 := by
      rw [show (4 : ℝ) - 1 = 3 by norm_num, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hlhs : ∫ ω, partialSups (fun p ω' ↦ |M p ω'|) m ω ^ (4 : ℝ) ∂μ =
        ∫ ω, partialSups (fun p ω' ↦ |M p ω'|) m ω ^ 4 ∂μ := by
      congr 1 with ω; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrhs : ∫ ω, |M m ω| ^ (4 : ℝ) ∂μ = ∫ ω, M m ω ^ 4 ∂μ := by
      congr 1 with ω; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_pow_four]
    linarith [hdoob, h43, hlhs, hrhs]
  have hstep (p : ℕ) (hp : p < m) : ∫ ω, M (p + 1) ω ^ 4 ∂μ - ∫ ω, M p ω ^ 4 ∂μ ≤
      8 * ∫ ω, M p ω ^ 2 * w p ω ∂μ + 3 * ∫ ω, d p ω ^ 4 ∂μ := by
    have hint_Mp4 := integrable_pow_four_of_memLp (hM_mem p 4)
    have hint_Mp1_4 := integrable_pow_four_of_memLp (hM_mem (p + 1) 4)
    have hint_dp : Integrable (d p) μ := by
      simpa only [d', ite_eq_left hp] using (hd'_mem p 1).integrable le_rfl
    have hint_dp2 : Integrable (fun ω ↦ d p ω ^ 2) μ := by
      simpa only [d', ite_eq_left hp] using (hd'_mem p 2).integrable_sq
    have hint_dp4 : Integrable (fun ω ↦ d p ω ^ 4) μ :=
      (integrable_pow_four_of_memLp (hd'_mem p 4)).congr
        (.of_forall fun _ ↦ by simp only [d', ite_eq_left hp])
    obtain ⟨hcub_int, hcub_zero⟩ := integral_mul_eq_of_ae_abs_le (ℱ₀.le p)
      (by positivity : 0 ≤ 4 * (p * B) ^ 3)
      (F := fun ω ↦ 4 * M p ω ^ 3) (((hM_sm p).pow 3).const_mul 4)
      ((hM_bdd p).mono fun ω hω ↦ by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hω 3) (by norm_num))
      hint_dp (hd_cond p hp)
    obtain ⟨hM2_d2_int, hM2_eq⟩ := integral_mul_eq_of_ae_abs_le (ℱ₀.le p) (sq_nonneg (p * B))
      (F := fun ω ↦ M p ω ^ 2) ((hM_sm p).pow 2) ((hM_bdd p).mono fun ω hω ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
      hint_dp2 (hw_ae p hp).symm
    rw [← integral_sub hint_Mp1_4 hint_Mp4]
    have hdom_int : Integrable
        (fun ω ↦ 4 * M p ω ^ 3 * d p ω + 8 * (M p ω ^ 2 * d p ω ^ 2) + 3 * d p ω ^ 4) μ :=
      (hcub_int.add (hM2_d2_int.const_mul 8)).add (hint_dp4.const_mul 3)
    refine (integral_mono (hint_Mp1_4.sub hint_Mp4) hdom_int fun ω ↦ ?_).trans_eq ?_
    · dsimp only [Pi.sub_apply]
      rw [show M (p + 1) ω = M p ω + d p ω by simp [M, Finset.sum_range_succ, d', hp]]
      linarith [sq_nonneg (M p ω * d p ω - d p ω ^ 2)]
    · have h12 := integral_add (hcub_int.add (hM2_d2_int.const_mul 8)) (hint_dp4.const_mul 3)
      have h1 := integral_add hcub_int (hM2_d2_int.const_mul 8)
      simp only [Pi.add_apply] at h12 h1
      rw [h12, h1, hcub_zero, integral_const_mul, integral_const_mul, hM2_eq]; simp
  have htel : ∫ ω, M m ω ^ 4 ∂μ ≤ 8 * ∑ p ∈ Finset.range m, ∫ ω, M p ω ^ 2 * w p ω ∂μ +
      3 * ∑ p ∈ Finset.range m, ∫ ω, d p ω ^ 4 ∂μ := by
    rw [show ∫ ω, M m ω ^ 4 ∂μ = ∑ p ∈ Finset.range m,
        (∫ ω, M (p + 1) ω ^ 4 ∂μ - ∫ ω, M p ω ^ 4 ∂μ) by
      rw [Finset.sum_range_sub (fun p ↦ ∫ ω, M p ω ^ 4 ∂μ) m]; simp [M]]
    exact (Finset.sum_le_sum fun p hp ↦ hstep p (Finset.mem_range.mp hp)).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  let W : Ω₀ → ℝ := fun ω ↦ ∑ j ∈ Finset.range m, w j ω
  have hW_sq_int : Integrable (fun ω ↦ W ω ^ 2) μ :=
    (memLp_of_abs_le (C := m * B ^ 2) (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hw_sm j (Finset.mem_range.mp hj)).mono (ℱ₀.le j)) (fun ω ↦ by
        rw [abs_of_nonneg (Finset.sum_nonneg fun j hj ↦ hw_nn j (Finset.mem_range.mp hj) ω)]
        exact (Finset.sum_le_sum (g := fun _ ↦ B ^ 2) fun j hj ↦
          hw_bdd j (Finset.mem_range.mp hj) ω).trans_eq (by simp)) 2).integrable_sq
  let N_star : Ω₀ → ℝ := fun ω ↦ partialSups (fun p ω' ↦ |M p ω'|) m ω
  have hN_eq (ω : Ω₀) : N_star ω = partialSups (fun p ↦ |M p ω|) m := by
    simp [N_star, Pi.partialSups_apply]
  have hN4_int : Integrable (fun ω ↦ N_star ω ^ 4) μ := by
    refine integrable_pow_four_of_memLp (memLp_of_ae_abs_le (C := m * B) (f := N_star)
      ((hN_sub.stronglyAdapted.partialSups m).mono (ℱ₀.le m)) ?_ 4)
    filter_upwards [eventually_all.mpr fun j : Fin (m + 1) ↦ hM_bdd j.val] with ω hω
    rw [hN_eq ω, abs_of_nonneg ((abs_nonneg (M 0 ω)).trans
      (le_partialSups_of_le (fun p ↦ |M p ω|) (Nat.zero_le m)))]
    exact partialSups_le (fun p ↦ |M p ω|) m (m * B) fun p hp ↦
      (hω ⟨p, Nat.lt_succ_of_le hp⟩).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) hB)
  have hM2_w_int (p : ℕ) (hp : p < m) : Integrable (fun ω ↦ M p ω ^ 2 * w p ω) μ :=
    (Integrable.bdd_mul (hM_mem p 2).integrable_sq
      ((hw_sm p hp).mono (ℱ₀.le p)).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hw_nn p hp ω)]; exact hw_bdd p hp ω)).congr
      (.of_forall fun _ ↦ mul_comm _ _)
  have hcross : 8 * ∑ p ∈ Finset.range m, ∫ ω, M p ω ^ 2 * w p ω ∂μ ≤
      (1 / 8 : ℝ) * ∫ ω, N_star ω ^ 4 ∂μ + 128 * ∫ ω, W ω ^ 2 ∂μ := by
    rw [← integral_finsetSum _ fun p hp ↦ hM2_w_int p (Finset.mem_range.mp hp),
      ← integral_const_mul]
    refine (integral_mono ((integrable_finsetSum _ fun p hp ↦
      hM2_w_int p (Finset.mem_range.mp hp)).const_mul 8)
      ((hN4_int.const_mul (1 / 8 : ℝ)).add (hW_sq_int.const_mul 128)) fun ω ↦ ?_).trans_eq ?_
    · dsimp only [Pi.add_apply]
      have hs : ∑ p ∈ Finset.range m, M p ω ^ 2 * w p ω ≤ N_star ω ^ 2 * W ω := by
        rw [Finset.mul_sum, hN_eq ω]
        refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right ?_
          (hw_nn p (Finset.mem_range.mp hp) ω)
        rw [← sq_abs (M p ω)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (le_partialSups_of_le (fun j ↦ |M j ω|) (Finset.mem_range.mp hp).le) 2
      linarith [sq_nonneg (N_star ω ^ 2 - 32 * W ω)]
    · simp only [Pi.add_apply]
      rw [integral_add (hN4_int.const_mul (1 / 8 : ℝ)) (hW_sq_int.const_mul 128),
        integral_const_mul, integral_const_mul]
  have hM4_from_S4 : ∫ ω, M m ω ^ 4 ∂μ ≤
      256 * ∫ ω, W ω ^ 2 ∂μ + 6 * ∑ p ∈ Finset.range m, ∫ ω, d p ω ^ 4 ∂μ := by
    have h43 : (1 / 8 : ℝ) * (4 / 3 : ℝ) ^ 4 ≤ 1 / 2 := by norm_num
    have hM4_nn : 0 ≤ ∫ ω, M m ω ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
    have hN4_bd : (1 / 8 : ℝ) * ∫ ω, N_star ω ^ 4 ∂μ ≤ (1 / 2 : ℝ) * ∫ ω, M m ω ^ 4 ∂μ :=
      (mul_le_mul_of_nonneg_left hmax_l4 (by positivity)).trans (by nlinarith)
    linarith
  have hS4_le := sum_integral_martingale_diff_pow_four_le hd_sm hd_bdd hw_sm hw_ae hw_nn hw_bdd
  rw [← show (fun ω ↦ M m ω ^ 4) = fun ω ↦ (∑ j ∈ Finset.range m, d j ω) ^ 4 by
    ext ω; dsimp only [M, d']; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)]
  linarith [hM4_from_S4, hS4_le, integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (W ω)]

/-- Predicate asserting that `(d, v)` is a clean `ε`-bounded martingale difference sequence on
`Finset.range m` with respect to filtration `ℱ` and measure `ν`, with pointwise bounded increments
`|d j ω| ≤ ε`, predictable conditional variances `0 ≤ v j ω ≤ ε ^ 2`, and deterministic unit
predictable quadratic variation `∑ j ∈ Finset.range m, v j ω = 1`. -/
def IsCleanUnitQVMartingale {Ω : Type*} [mΩ : MeasurableSpace Ω] (m : ℕ) (ε : ℝ)
    (ν : Measure Ω) (ℱ : Filtration ℕ mΩ) (d v : ℕ → Ω → ℝ) : Prop :=
  (∀ j < m, StronglyMeasurable[ℱ (j + 1)] (d j)) ∧ (∀ j < m, ∀ ω, |d j ω| ≤ ε) ∧
  (∀ j < m, ν[d j | ℱ j] =ᵐ[ν] 0) ∧ (∀ j < m, StronglyMeasurable[ℱ j] (v j)) ∧
  (∀ j < m, ∀ ω, 0 ≤ v j ω ∧ v j ω ≤ ε ^ 2) ∧
  (∀ j < m, ν[fun ω ↦ d j ω ^ 2 | ℱ j] =ᵐ[ν] v j) ∧ (∀ ω, ∑ j ∈ Finset.range m, v j ω = 1)

lemma isCleanUnitQVMartingale_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] (m : ℕ) (ε : ℝ)
    (ν : Measure Ω) (ℱ : Filtration ℕ mΩ) (d v : ℕ → Ω → ℝ) :
    IsCleanUnitQVMartingale m ε ν ℱ d v ↔
      (∀ j < m, StronglyMeasurable[ℱ (j + 1)] (d j)) ∧ (∀ j < m, ∀ ω, |d j ω| ≤ ε) ∧
      (∀ j < m, ν[d j | ℱ j] =ᵐ[ν] 0) ∧ (∀ j < m, StronglyMeasurable[ℱ j] (v j)) ∧
      (∀ j < m, ∀ ω, 0 ≤ v j ω ∧ v j ω ≤ ε ^ 2) ∧
      (∀ j < m, ν[fun ω ↦ d j ω ^ 2 | ℱ j] =ᵐ[ν] v j) ∧ (∀ ω, ∑ j ∈ Finset.range m, v j ω = 1) := by
  rfl

/-- On a nonempty sample space, horizon `m = 0` cannot have unit predictable quadratic variation. -/
@[simp] lemma not_isCleanUnitQVMartingale_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] [Nonempty Ω]
    (ε : ℝ) (ν : Measure Ω) (ℱ : Filtration ℕ mΩ) (d v : ℕ → Ω → ℝ) :
    ¬ IsCleanUnitQVMartingale 0 ε ν ℱ d v := by
  rintro ⟨_, _, _, _, _, _, hv⟩; simpa using hv (Classical.arbitrary Ω)

/-- The set of Kolmogorov–Smirnov distances to `gaussianReal 0 1` achieved by clean `ε`-bounded
martingale difference sequences with deterministic unit predictable quadratic variation on
probability spaces `Ω : Type`. -/
def bolthausenSet (ε : ℝ) : Set ℝ :=
  { r : ℝ | ∃ (m : ℕ) (Ω : Type) (mΩ : MeasurableSpace Ω) (ν : Measure Ω)
      (_ : IsProbabilityMeasure ν) (ℱ : Filtration ℕ mΩ) (d v : ℕ → Ω → ℝ),
      @IsCleanUnitQVMartingale Ω mΩ m ε ν ℱ d v ∧
      r = kolmogorovSmirnovDist (ν.map (fun ω ↦ ∑ j ∈ Finset.range m, d j ω)) (gaussianReal 0 1) }

/-- The Bolthausen extremal Kolmogorov–Smirnov discrepancy over all clean `ε`-bounded martingale
difference sequences with deterministic unit predictable quadratic variation (with `0` inserted so
the supremum is well-defined for all `ε : ℝ`). -/
def bolthausenSup (ε : ℝ) : ℝ := sSup (insert 0 (bolthausenSet ε))

lemma bolthausenSup_def (ε : ℝ) :
    bolthausenSup ε = sSup (insert 0 (bolthausenSet ε)) := by rfl

private lemma bddAbove_insert_bolthausenSet (ε : ℝ) :
    BddAbove (insert (0 : ℝ) (bolthausenSet ε)) := ⟨1, fun r hr ↦ by
  rcases Set.mem_insert_iff.mp hr with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · exact zero_le_one
  · exact kolmogorovSmirnovDist_le_one _ _⟩

/-- `bolthausenSup ε` is nonnegative for every `ε : ℝ`. -/
@[simp] lemma bolthausenSup_nonneg (ε : ℝ) : 0 ≤ bolthausenSup ε :=
  le_csSup (bddAbove_insert_bolthausenSet ε) (Set.mem_insert 0 _)

/-- `bolthausenSup ε` is bounded above by `1` for every `ε : ℝ`. -/
lemma bolthausenSup_le_one (ε : ℝ) : bolthausenSup ε ≤ 1 :=
  csSup_le ⟨0, Set.mem_insert 0 _⟩ fun r hr ↦ by
    rcases Set.mem_insert_iff.mp hr with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · exact zero_le_one
    · exact kolmogorovSmirnovDist_le_one _ _

/-- Universal upper-bound characterization of `bolthausenSup ε`: to prove `bolthausenSup ε ≤ B`
for `0 ≤ B`, it suffices to bound every clean unit-QV `ε`-bounded martingale on `Ω : Type`. -/
lemma bolthausenSup_le_of_forall {ε B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (m : ℕ) (Ω : Type) (mΩ : MeasurableSpace Ω) (ν : Measure Ω)
      [IsProbabilityMeasure ν] (ℱ : Filtration ℕ mΩ) (d v : ℕ → Ω → ℝ),
      @IsCleanUnitQVMartingale Ω mΩ m ε ν ℱ d v →
      kolmogorovSmirnovDist (ν.map (fun ω ↦ ∑ j ∈ Finset.range m, d j ω)) (gaussianReal 0 1) ≤ B) :
    bolthausenSup ε ≤ B :=
  csSup_le ⟨0, Set.mem_insert 0 _⟩ fun r hr ↦ by
    rcases Set.mem_insert_iff.mp hr with rfl | ⟨m, Ω, mΩ, ν, hprob, ℱ, d, v, hclean, rfl⟩
    · exact hB
    · exact @h m Ω mΩ ν hprob ℱ d v hclean

/-- Universe-polymorphic domination by `bolthausenSup ε`: every clean unit-QV `ε`-bounded
martingale difference sequence on an arbitrary probability space `Ω₁ : Type*` has Kolmogorov–Smirnov
distance to `gaussianReal 0 1` at most `bolthausenSup ε`. -/
theorem kolmogorovSmirnovDist_le_bolthausenSup {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁}
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {ℱ₁ : Filtration ℕ mΩ₁}
    {d₁ v₁ : ℕ → Ω₁ → ℝ} {m : ℕ} {ε : ℝ}
    (hclean : IsCleanUnitQVMartingale m ε μ₁ ℱ₁ d₁ v₁) :
    kolmogorovSmirnovDist (μ₁.map (fun ω ↦ ∑ j ∈ Finset.range m, d₁ j ω)) (gaussianReal 0 1) ≤
      bolthausenSup ε := by
  rcases hclean with ⟨hd_sm, hd_bdd, hd_cond, hv_sm, hv_bdd, hv_cond, hv_sum⟩
  let Φ : Ω₁ → ℕ → ℝ × ℝ := fun ω k ↦
    (if k < m then d₁ k ω else 0, if k < m then v₁ k ω else 0)
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun k ↦ by
    by_cases hk : k < m
    · simp only [Φ, ite_eq_left hk]
      exact ((hd_sm k hk).mono (ℱ₁.le (k + 1))).measurable.prodMk
        ((hv_sm k hk).mono (ℱ₁.le k)).measurable
    · simp only [Φ, ite_eq_right hk]; exact measurable_const
  let S : Set (ℕ → ℝ × ℝ) :=
    { x | (∀ j < m, |(x j).1| ≤ ε ∧ 0 ≤ (x j).2 ∧ (x j).2 ≤ ε ^ 2) ∧
      ∑ j ∈ Finset.range m, (x j).2 = 1 }
  have hΦ_mem (ω : Ω₁) : Φ ω ∈ S := ⟨fun j hj ↦ by
    simp only [Φ, ite_eq_left hj]; exact ⟨hd_bdd j hj ω, (hv_bdd j hj ω).1, (hv_bdd j hj ω).2⟩,
    by simp only [Φ]; exact (Finset.sum_congr rfl fun j hj ↦
      ite_eq_left (Finset.mem_range.mp hj)).trans (hv_sum ω)⟩
  let Φ_sub : Ω₁ → ↥S := fun ω ↦ ⟨Φ ω, hΦ_mem ω⟩
  have hΦs_meas : Measurable Φ_sub := hΦ_meas.subtype_mk
  let ν : Measure ↥S := μ₁.map Φ_sub
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΦs_meas.aemeasurable).mpr inferInstance
  let dS : ℕ → ↥S → ℝ := fun k x ↦ (x.val k).1
  let vS : ℕ → ↥S → ℝ := fun k x ↦ (x.val k).2
  have hdS_meas (k : ℕ) : Measurable (dS k) :=
    measurable_fst.comp ((measurable_pi_apply k).comp measurable_subtypeVal)
  have hvS_meas (k : ℕ) : Measurable (vS k) :=
    measurable_snd.comp ((measurable_pi_apply k).comp measurable_subtypeVal)
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace ↥S) :=
    { seq := fun j ↦ (⨆ k < j, MeasurableSpace.comap (dS k) inferInstance) ⊔
        (⨆ k ≤ j, MeasurableSpace.comap (vS k) inferInstance)
      mono' := fun i j hij ↦ sup_le_sup
        (iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hk.trans_le hij) le_rfl)
        (iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hk.trans hij) le_rfl)
      le' := fun j ↦ sup_le (iSup₂_le fun k _ ↦ (hdS_meas k).comap_le)
        (iSup₂_le fun k _ ↦ (hvS_meas k).comap_le) }
  have hcomap_le (j : ℕ) : (𝒢 j).comap Φ_sub ≤ ℱ₁ j := by
    change ((⨆ k < j, MeasurableSpace.comap (dS k) inferInstance) ⊔
      (⨆ k ≤ j, MeasurableSpace.comap (vS k) inferInstance)).comap Φ_sub ≤ ℱ₁ j
    rw [MeasurableSpace.comap_sup]
    refine sup_le ?_ ?_ <;> rw [MeasurableSpace.comap_iSup] <;> refine iSup_le fun k ↦ ?_ <;>
      rw [MeasurableSpace.comap_iSup] <;> refine iSup_le fun hk ↦ ?_ <;>
      rw [MeasurableSpace.comap_comp] <;> by_cases hkm : k < m
    · rw [show dS k ∘ Φ_sub = d₁ k by ext ω; simp [dS, Φ_sub, Φ, hkm]]
      exact ((hd_sm k hkm).mono (ℱ₁.mono (Nat.succ_le_of_lt hk))).measurable.comap_le
    · rw [show dS k ∘ Φ_sub = fun _ ↦ (0 : ℝ) by ext ω; simp [dS, Φ_sub, Φ, hkm]]
      exact (@measurable_const ℝ Ω₁ _ (ℱ₁ j) 0).comap_le
    · rw [show vS k ∘ Φ_sub = v₁ k by ext ω; simp [vS, Φ_sub, Φ, hkm]]
      exact ((hv_sm k hkm).mono (ℱ₁.mono hk)).measurable.comap_le
    · rw [show vS k ∘ Φ_sub = fun _ ↦ (0 : ℝ) by ext ω; simp [vS, Φ_sub, Φ, hkm]]
      exact (@measurable_const ℝ Ω₁ _ (ℱ₁ j) 0).comap_le
  have hdS_sm (j : ℕ) : StronglyMeasurable[𝒢 (j + 1)] (dS j) :=
    (@comap_measurable _ _ _ (dS j)).stronglyMeasurable.mono
      (le_sup_of_le_left (le_iSup₂_of_le j (Nat.lt_succ_self j) le_rfl))
  have hvS_sm (j : ℕ) : StronglyMeasurable[𝒢 j] (vS j) :=
    (@comap_measurable _ _ _ (vS j)).stronglyMeasurable.mono
      (le_sup_of_le_right (le_iSup₂_of_le j le_rfl le_rfl))
  have hpush_ce {f g : ↥S → ℝ} {f₁ g₁ : Ω₁ → ℝ} (j : ℕ) (hf_m : Measurable f)
      (hf_int : Integrable f ν) (hg_sm : StronglyMeasurable[𝒢 j] g) (hg_int : Integrable g ν)
      (hf_comp : f ∘ Φ_sub = f₁) (hg_comp : g ∘ Φ_sub = g₁) (hf1_int : Integrable f₁ μ₁)
      (hce : μ₁[f₁ | ℱ₁ j] =ᵐ[μ₁] g₁) : ν[f | 𝒢 j] =ᵐ[ν] g := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝒢.le j) hf_int (fun _ _ _ ↦ hg_int.integrableOn)
      (fun A hA _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
    have hA_pre : MeasurableSet[ℱ₁ j] (Φ_sub ⁻¹' A) := hcomap_le j _ ⟨A, hA, rfl⟩
    rw [setIntegral_map (𝒢.le j A hA) (hg_sm.mono (𝒢.le j)).aestronglyMeasurable
      hΦs_meas.aemeasurable, setIntegral_map (𝒢.le j A hA) hf_m.aestronglyMeasurable
      hΦs_meas.aemeasurable, show (fun ω ↦ g (Φ_sub ω)) = g₁ from congrArg id hg_comp,
      show (fun ω ↦ f (Φ_sub ω)) = f₁ from congrArg id hf_comp,
      ← setIntegral_condExp (ℱ₁.le j) hf1_int hA_pre]
    exact setIntegral_congr_ae (ℱ₁.le j _ hA_pre) (hce.symm.mono fun _ h _ ↦ h)
  have hcleanS : IsCleanUnitQVMartingale m ε ν 𝒢 dS vS :=
    ⟨fun j _ ↦ hdS_sm j, fun j hj x ↦ (x.property.1 j hj).1, fun j hj ↦
      hpush_ce j (hdS_meas j) (integrable_of_abs_le (μ := ν) (hdS_meas j).stronglyMeasurable
        fun x ↦ (x.property.1 j hj).1) stronglyMeasurable_const (integrable_zero _ _ _)
        (by ext ω; simp [dS, Φ_sub, Φ, hj]) rfl
        (integrable_of_abs_le (μ := μ₁) ((hd_sm j hj).mono (ℱ₁.le (j + 1))) (hd_bdd j hj))
        (hd_cond j hj),
     fun j _ ↦ hvS_sm j, fun j hj x ↦ (x.property.1 j hj).2, fun j hj ↦
      hpush_ce j ((hdS_meas j).pow_const 2) (integrable_of_abs_le (μ := ν)
        ((hdS_meas j).pow_const 2).stronglyMeasurable fun x ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (x.property.1 j hj).1 2)
        (hvS_sm j) (integrable_of_abs_le (μ := ν) (hvS_meas j).stronglyMeasurable fun x ↦ by
          rw [abs_of_nonneg (x.property.1 j hj).2.1]; exact (x.property.1 j hj).2.2)
        (by ext ω; simp [dS, Φ_sub, Φ, hj]) (by ext ω; simp [vS, Φ_sub, Φ, hj])
        ((memLp_of_abs_le (μ := μ₁) ((hd_sm j hj).mono (ℱ₁.le (j + 1)))
          (hd_bdd j hj) 2).integrable_sq) (hv_cond j hj),
     fun x ↦ x.property.2⟩
  have hmap_eq : ν.map (fun x : ↥S ↦ ∑ j ∈ Finset.range m, dS j x) =
      μ₁.map (fun ω ↦ ∑ j ∈ Finset.range m, d₁ j ω) := by
    rw [Measure.map_map (Finset.measurable_sum _ fun j _ ↦ hdS_meas j) hΦs_meas]
    congr 1; ext ω; exact Finset.sum_congr rfl fun j hj ↦ by
      simp [dS, Φ_sub, Φ, Finset.mem_range.mp hj]
  rw [← hmap_eq]
  exact le_csSup (bddAbove_insert_bolthausenSet ε)
    (Set.mem_insert_of_mem _ ⟨m, ↥S, inferInstance, ν, hν_prob, 𝒢, dS, vS, hcleanS, rfl⟩)

/-- Countable product of independent symmetric Rademacher probability measures on `ℕ → ℝ`, used to
pad partial martingales to deterministic unit predictable quadratic variation. -/
def radInfMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

instance : IsProbabilityMeasure radInfMeasure := by dsimp [radInfMeasure]; infer_instance

private def radSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma measurable_radSign : Measurable radSign :=
  measurable_const.piecewise measurableSet_Ici measurable_const

private def radCoord (r : ℕ) (z : ℕ → ℝ) : ℝ := radSign (z r)

private lemma abs_radCoord (r : ℕ) (z : ℕ → ℝ) : |radCoord r z| = 1 := by
  dsimp [radCoord, radSign]; split_ifs <;> norm_num

private lemma sq_radCoord (r : ℕ) (z : ℕ → ℝ) : radCoord r z ^ 2 = 1 := by
  rw [← sq_abs, abs_radCoord, one_pow]

private lemma stronglyMeasurable_radCoord (r : ℕ) : StronglyMeasurable (radCoord r) :=
  (measurable_radSign.comp (measurable_pi_apply r)).stronglyMeasurable

private def radFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq j := match j with
    | 0 => ⊥
    | j + 1 => Filtration.natural radCoord stronglyMeasurable_radCoord j
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i => cases j with
      | zero => omega
      | succ j => exact (Filtration.natural radCoord stronglyMeasurable_radCoord).mono (by omega)
  le' j := by cases j with
    | zero => exact bot_le
    | succ j => exact (Filtration.natural radCoord stronglyMeasurable_radCoord).le j

private lemma stronglyMeasurable_radCoord_succ (r : ℕ) :
    StronglyMeasurable[radFiltration (r + 1)] (radCoord r) :=
  (@comap_measurable _ _ _ (radCoord r)).stronglyMeasurable.mono
    (le_iSup₂ (f := fun i (_ : i ≤ r) ↦ MeasurableSpace.comap (radCoord i) inferInstance) r le_rfl)

private lemma condExp_radCoord_ae_eq_zero (r : ℕ) :
    radInfMeasure[radCoord r | radFiltration r] =ᵐ[radInfMeasure] 0 := by
  have hind : iIndepFun radCoord radInfMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ ↦ radSign) fun _ ↦ measurable_radSign
  have hmean (k : ℕ) : ∫ z, radCoord k z ∂radInfMeasure = 0 := by
    have hmp := measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k
    have hm := integral_map (μ := radInfMeasure) (φ := fun z : ℕ → ℝ ↦ z k)
      (measurable_pi_apply k).aemeasurable measurable_radSign.aestronglyMeasurable
    dsimp only [radInfMeasure] at hm; rw [hmp.map_eq] at hm
    exact hm.symm.trans (by rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num [radSign])
  cases r with
  | zero => change radInfMeasure[radCoord 0 | ⊥] =ᵐ[radInfMeasure] 0; rw [condExp_bot, hmean 0]; rfl
  | succ r =>
    change radInfMeasure[radCoord (r + 1) |
      Filtration.natural radCoord stronglyMeasurable_radCoord r] =ᵐ[radInfMeasure] 0
    exact (hind.condExp_natural_ae_eq_of_lt stronglyMeasurable_radCoord
      (Nat.lt_succ_self r)).trans (by simp only [hmean (r + 1)]; rfl)

private lemma integral_radCoord_sum_sq_and_pow_four (a : ℕ → ℝ) (N : ℕ) :
    ∫ z, (∑ r ∈ Finset.range N, a r * radCoord r z) ^ 2 ∂radInfMeasure =
      ∑ r ∈ Finset.range N, a r ^ 2 ∧
    ∫ z, (∑ r ∈ Finset.range N, a r * radCoord r z) ^ 4 ∂radInfMeasure ≤
      3 * (∑ r ∈ Finset.range N, a r ^ 2) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    let T : (ℕ → ℝ) → ℝ := fun z ↦ ∑ r ∈ Finset.range N, a r * radCoord r z
    have hT_sm : StronglyMeasurable[radFiltration N] T :=
      Finset.stronglyMeasurable_fun_sum _ fun r hr ↦
        ((stronglyMeasurable_radCoord_succ r).const_mul (a r)).mono
          (radFiltration.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hr)))
    let B : ℝ := ∑ r ∈ Finset.range N, |a r|
    have hT_bdd (z : ℕ → ℝ) : |T z| ≤ B := (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_radCoord, mul_one])
    have hY_int := integrable_of_abs_le (μ := radInfMeasure) (stronglyMeasurable_radCoord N)
      fun z ↦ (abs_radCoord N z).le
    have horth (k : ℕ) : Integrable (fun z ↦ T z ^ k * radCoord N z) radInfMeasure ∧
        ∫ z, T z ^ k * radCoord N z ∂radInfMeasure = 0 := by
      obtain ⟨hi, heq⟩ := integral_mul_eq_of_ae_abs_le (radFiltration.le N)
        (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) k) (F := fun z ↦ T z ^ k)
        (hT_sm.pow k) (.of_forall fun z ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hT_bdd z) k)
        hY_int (condExp_radCoord_ae_eq_zero N)
      exact ⟨hi, heq.trans (by simp)⟩
    have hT_amb := hT_sm.mono (radFiltration.le N)
    have hT2_int := (memLp_of_abs_le (μ := radInfMeasure) hT_amb hT_bdd 2).integrable_sq
    have hT4_int :=
      integrable_pow_four_of_memLp (memLp_of_abs_le (μ := radInfMeasure) hT_amb hT_bdd 4)
    constructor
    · have hexp2 : (fun z ↦ (∑ r ∈ Finset.range (N + 1), a r * radCoord r z) ^ 2) =
          fun z ↦ T z ^ 2 + 2 * a N * (T z ^ 1 * radCoord N z) + a N ^ 2 := by
        ext z; rw [Finset.sum_range_succ]; linear_combination (a N) ^ 2 * sq_radCoord N z
      have h12 := integral_add (hT2_int.add ((horth 1).1.const_mul (2 * a N)))
        (integrable_const (a N ^ 2))
      have h1 := integral_add hT2_int ((horth 1).1.const_mul (2 * a N))
      simp only [Pi.add_apply] at h12 h1
      rw [hexp2, h12, h1, integral_const_mul, (horth 1).2, mul_zero, add_zero, integral_const,
        probReal_univ, smul_eq_mul, one_mul, ih.1, Finset.sum_range_succ]
    · have hexp4 : (fun z ↦ (∑ r ∈ Finset.range (N + 1), a r * radCoord r z) ^ 4) =
          fun z ↦ (T z ^ 4 + 6 * a N ^ 2 * T z ^ 2 + a N ^ 4) +
            (4 * a N * (T z ^ 3 * radCoord N z) + 4 * a N ^ 3 * (T z ^ 1 * radCoord N z)) := by
        ext z; rw [Finset.sum_range_succ]
        linear_combination (6 * a N ^ 2 * T z ^ 2 + 4 * a N ^ 3 * T z * radCoord N z +
          a N ^ 4 * (radCoord N z ^ 2 + 1)) * sq_radCoord N z
      have hA := integral_add ((hT4_int.add (hT2_int.const_mul (6 * a N ^ 2))).add
        (integrable_const (a N ^ 4))) (((horth 3).1.const_mul (4 * a N)).add
          ((horth 1).1.const_mul (4 * a N ^ 3)))
      have hB := integral_add ((horth 3).1.const_mul (4 * a N))
        ((horth 1).1.const_mul (4 * a N ^ 3))
      have hC := integral_add (hT4_int.add (hT2_int.const_mul (6 * a N ^ 2)))
        (integrable_const (a N ^ 4))
      have hD := integral_add hT4_int (hT2_int.const_mul (6 * a N ^ 2))
      simp only [Pi.add_apply] at hA hB hC hD
      rw [hexp4, hA, hB, integral_const_mul, integral_const_mul, (horth 3).2, (horth 1).2,
        mul_zero, mul_zero, add_zero, add_zero, hC, hD, integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul, ih.1, Finset.sum_range_succ]
      nlinarith [ih.2, sq_nonneg (a N ^ 2)]

private lemma condExp_fst_prod_ae_eq {Ω α : Type*} {m mΩ : MeasurableSpace Ω}
    [mα : MeasurableSpace α] {μ : Measure Ω} {ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : Integrable f μ) :
    (μ.prod ν)[fun p ↦ f p.1 | m.prod (⊥ : MeasurableSpace α)] =ᵐ[μ.prod ν]
      fun p ↦ (μ[f | m]) p.1 := by
  have hm_eq : m.prod (⊥ : MeasurableSpace α) = m.comap Prod.fst := by
    change m.comap Prod.fst ⊔ (⊥ : MeasurableSpace α).comap Prod.snd = m.comap Prod.fst; simp
  rw [hm_eq]
  have hm' : m.comap Prod.fst ≤ mΩ.prod mα := (measurable_fst.mono le_rfl hm).comap_le
  have hf_prod := (measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp_of_integrable hf
  have hg_prod := (measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp_of_integrable
    (integrable_condExp (μ := μ) (m := m) (f := f))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hf_prod (fun _ _ _ ↦ hg_prod.integrableOn)
    (fun s hs _ ↦ ?_) (stronglyMeasurable_condExp.comp_measurable
      (@comap_measurable _ _ m Prod.fst)).aestronglyMeasurable).symm
  rcases hs with ⟨A, hA, rfl⟩
  rw [show (Prod.fst ⁻¹' A : Set (Ω × α)) = A ×ˢ (Set.univ : Set α) by ext p; simp]
  change ∫ p in A ×ˢ (Set.univ : Set α), (μ[f | m]) p.1 ∂(μ.prod ν) =
    ∫ p in A ×ˢ (Set.univ : Set α), f p.1 ∂(μ.prod ν)
  rw [show (fun p : Ω × α ↦ (μ[f | m]) p.1) = fun p ↦ (μ[f | m]) p.1 * (1 : ℝ) by simp,
    show (fun p : Ω × α ↦ f p.1) = fun p ↦ f p.1 * (1 : ℝ) by simp,
    setIntegral_prod_mul (μ[f | m]) (fun _ ↦ (1 : ℝ)) A Set.univ,
    setIntegral_prod_mul f (fun _ ↦ (1 : ℝ)) A Set.univ, setIntegral_condExp hm hf hA]

private lemma condExp_snd_prod_ae_eq_zero {Ω α : Type*} {m₁ mΩ : MeasurableSpace Ω}
    {m₂ mα : MeasurableSpace α} {μ : Measure Ω} {ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mα) {g : α → ℝ} (hg : Integrable g ν)
    (hg0 : ν[g | m₂] =ᵐ[ν] 0) :
    (μ.prod ν)[fun p ↦ g p.2 | m₁.prod m₂] =ᵐ[μ.prod ν] 0 := by
  have hm' : m₁.prod m₂ ≤ mΩ.prod mα := MeasurableSpace.prod_mono hm₁ hm₂
  have hg_prod := (measurePreserving_snd (μ := μ) (ν := ν)).integrable_comp_of_integrable hg
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hg_prod (fun _ _ _ ↦ integrable_zero _ _ _)
    (fun s hs _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable).symm
  have hs_amb : MeasurableSet s := hm' s hs
  simp only [Pi.zero_apply, integral_zero]
  rw [← integral_indicator hs_amb, integral_prod _ (hg_prod.indicator hs_amb)]
  symm; refine integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)
  have hs_sec : MeasurableSet[m₂] (Prod.mk ω ⁻¹' s) := by
    let _ : MeasurableSpace Ω := m₁; let _ : MeasurableSpace α := m₂
    exact (measurable_const.prodMk measurable_id) hs
  dsimp only [Pi.zero_apply]
  rw [show (fun z : α ↦ s.indicator (g ∘ Prod.snd) (ω, z)) =
      (Prod.mk ω ⁻¹' s).indicator g by ext z; by_cases h : (ω, z) ∈ s <;> simp [h],
    integral_indicator (hm₂ _ hs_sec), ← setIntegral_condExp hm₂ hg hs_sec,
    setIntegral_congr_ae (hm₂ _ hs_sec) (hg0.mono fun _ hz _ ↦ hz)]
  simp

/-- Rademacher padding of a sub-unit predictable quadratic variation `ε`-bounded martingale
difference sequence on `Finset.range m`: there exists a measurable Rademacher tail `W` on
`Ω₀ × (ℕ → ℝ)` (under `μ.prod radInfMeasure`) whose sum with `∑ j < m, d j` achieves
Kolmogorov–Smirnov distance at most `bolthausenSup ε` to `gaussianReal 0 1`, with conditional
variance `1 - ∑ j < m, v j ω` and conditional fourth moment at most `3 * (1 - ∑ j < m, v j ω)^2`. -/
lemma rademacher_pad_spec {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {ℱ₀ : Filtration ℕ mΩ₀}
    {d v : ℕ → Ω₀ → ℝ} {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hd_sm : ∀ j < m, StronglyMeasurable[ℱ₀ (j + 1)] (d j))
    (hd_bdd : ∀ j < m, ∀ ω, |d j ω| ≤ ε) (hd_cond : ∀ j < m, μ[d j | ℱ₀ j] =ᵐ[μ] 0)
    (hv_sm : ∀ j < m, StronglyMeasurable[ℱ₀ j] (v j))
    (hv_bdd : ∀ j < m, ∀ ω, 0 ≤ v j ω ∧ v j ω ≤ ε ^ 2)
    (hv_cond : ∀ j < m, μ[fun ω ↦ d j ω ^ 2 | ℱ₀ j] =ᵐ[μ] v j)
    (hv_sum_le : ∀ ω, ∑ j ∈ Finset.range m, v j ω ≤ 1) :
    ∃ W : Ω₀ × (ℕ → ℝ) → ℝ, StronglyMeasurable W ∧ MemLp W 4 (μ.prod radInfMeasure) ∧
      kolmogorovSmirnovDist
        ((μ.prod radInfMeasure).map (fun p ↦ (∑ j ∈ Finset.range m, d j p.1) + W p))
        (gaussianReal 0 1) ≤ bolthausenSup ε ∧
      (∀ ω, ∫ z, W (ω, z) ^ 2 ∂radInfMeasure = 1 - ∑ j ∈ Finset.range m, v j ω) ∧
      (∀ ω, ∫ z, W (ω, z) ^ 4 ∂radInfMeasure ≤ 3 * (1 - ∑ j ∈ Finset.range m, v j ω) ^ 2) := by
  let N : ℕ := Nat.floor (ε ^ 2)⁻¹ + 1
  have hN_gt : 1 < (N : ℝ) * ε ^ 2 := by
    have hlt : (ε ^ 2)⁻¹ < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
    rwa [inv_lt_iff_one_lt_mul₀ (sq_pos_of_pos hε)] at hlt
  let R₀ : Ω₀ → ℝ := fun ω ↦ 1 - ∑ j ∈ Finset.range m, v j ω
  have hR₀_sm : StronglyMeasurable[ℱ₀ m] R₀ := by
    let _ : MeasurableSpace Ω₀ := ℱ₀ m
    exact stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hv_sm j (Finset.mem_range.mp hj)).mono (ℱ₀.mono (Finset.mem_range.mp hj).le))
  have hR₀_nn (ω : Ω₀) : 0 ≤ R₀ ω := sub_nonneg.mpr (hv_sum_le ω)
  have hR₀_le_one (ω : Ω₀) : R₀ ω ≤ 1 :=
    sub_le_self 1 (Finset.sum_nonneg fun j hj ↦ (hv_bdd j (Finset.mem_range.mp hj) ω).1)
  let u : ℕ → Ω₀ → ℝ := fun r ω ↦
    min (R₀ ω) (((r + 1 : ℕ) : ℝ) * ε ^ 2) - min (R₀ ω) ((r : ℝ) * ε ^ 2)
  have hu_sm (r : ℕ) : StronglyMeasurable[ℱ₀ m] (u r) := by
    let _ : MeasurableSpace Ω₀ := ℱ₀ m
    exact (hR₀_sm.inf stronglyMeasurable_const).sub (hR₀_sm.inf stronglyMeasurable_const)
  have hu_bdd (r : ℕ) (ω : Ω₀) : 0 ≤ u r ω ∧ u r ω ≤ ε ^ 2 := by
    dsimp only [u]; push_cast
    refine ⟨sub_nonneg.mpr (min_le_min_left _ (by linarith [sq_nonneg ε])), ?_⟩
    rcases le_total (R₀ ω) ((r : ℝ) * ε ^ 2) with h1 | h1
    · rw [min_eq_left h1, min_eq_left (h1.trans (by linarith [sq_nonneg ε])), sub_self]; positivity
    · rw [min_eq_right h1]; linarith [min_le_right (R₀ ω) (((r : ℝ) + 1) * ε ^ 2)]
  have hu_sum (ω : Ω₀) : ∑ r ∈ Finset.range N, u r ω = R₀ ω := by
    dsimp only [u]
    rw [Finset.sum_range_sub (fun r ↦ min (R₀ ω) ((r : ℝ) * ε ^ 2)) N, Nat.cast_zero, zero_mul,
      min_eq_right (hR₀_nn ω), min_eq_left ((hR₀_le_one ω).trans hN_gt.le), sub_zero]
  let ℱ' : Filtration ℕ (inferInstance : MeasurableSpace (Ω₀ × (ℕ → ℝ))) :=
    { seq := fun k ↦ if k ≤ m then (ℱ₀ k).prod ⊥ else (ℱ₀ m).prod (radFiltration (k - m))
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs with hi hj hj
        · exact MeasurableSpace.prod_mono (ℱ₀.mono hij) le_rfl
        · exact MeasurableSpace.prod_mono (ℱ₀.mono hi) bot_le
        · omega
        · exact MeasurableSpace.prod_mono le_rfl (radFiltration.mono (by omega))
      le' := fun k ↦ by
        split_ifs with hk
        · exact MeasurableSpace.prod_mono (ℱ₀.le k) bot_le
        · exact MeasurableSpace.prod_mono (ℱ₀.le m) (radFiltration.le _) }
  have hℱ'_le (k : ℕ) (hk : k ≤ m) : ℱ' k = (ℱ₀ k).prod ⊥ := ite_eq_left hk
  have hℱ'_ge (k : ℕ) (hk : m ≤ k) : ℱ' k = (ℱ₀ m).prod (radFiltration (k - m)) := by
    rcases hk.eq_or_lt with rfl | hlt
    · change (if m ≤ m then _ else _) = _; simp [radFiltration]
    · exact ite_eq_right (not_le.mpr hlt)
  let d' : ℕ → Ω₀ × (ℕ → ℝ) → ℝ := fun k p ↦
    if k < m then d k p.1 else if k < m + N then Real.sqrt (u (k - m) p.1) * radCoord (k - m) p.2
    else 0
  let v' : ℕ → Ω₀ × (ℕ → ℝ) → ℝ := fun k p ↦
    if k < m then v k p.1 else if k < m + N then u (k - m) p.1 else 0
  let W : Ω₀ × (ℕ → ℝ) → ℝ := fun p ↦ ∑ r ∈ Finset.range N, Real.sqrt (u r p.1) * radCoord r p.2
  have hW_sm : StronglyMeasurable W := Finset.stronglyMeasurable_fun_sum _ fun r _ ↦
    ((Real.continuous_sqrt.comp_stronglyMeasurable ((hu_sm r).mono (ℱ₀.le m))).comp_measurable
      measurable_fst).mul ((stronglyMeasurable_radCoord r).comp_measurable measurable_snd)
  have hW_mem : MemLp W 4 (μ.prod radInfMeasure) := memLp_of_abs_le (C := N * ε) hW_sm (fun p ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ε) fun r _ ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_radCoord, mul_one]
      exact Real.sqrt_le_iff.mpr ⟨hε.le, (hu_bdd r p.1).2⟩).trans_eq (by simp))) 4
  have hv'_sm (k : ℕ) (hk : k < m + N) : StronglyMeasurable[ℱ' k] (v' k) := by
    by_cases hkm : k < m
    · rw [hℱ'_le k hkm.le, show v' k = fun p ↦ v k p.1 by ext p; simp [v', hkm]]
      exact (hv_sm k hkm).comp_measurable (@measurable_fst Ω₀ (ℕ → ℝ) (ℱ₀ k) ⊥)
    · rw [hℱ'_ge k (le_of_not_gt hkm),
        show v' k = fun p ↦ u (k - m) p.1 by ext p; simp [v', hkm, hk]]
      exact (hu_sm (k - m)).comp_measurable
        (@measurable_fst Ω₀ (ℕ → ℝ) (ℱ₀ m) (radFiltration (k - m)))
  have hclean' : IsCleanUnitQVMartingale (m + N) ε (μ.prod radInfMeasure) ℱ' d' v' := by
    refine ⟨?_, ?_, ?_, hv'_sm, ?_, ?_, ?_⟩
    · intro k hk; by_cases hkm : k < m
      · rw [hℱ'_le (k + 1) (Nat.succ_le_of_lt hkm),
          show d' k = fun p ↦ d k p.1 by ext p; simp [d', hkm]]
        exact (hd_sm k hkm).comp_measurable (@measurable_fst Ω₀ (ℕ → ℝ) (ℱ₀ (k + 1)) ⊥)
      · rw [hℱ'_ge (k + 1) (by omega), show k + 1 - m = (k - m) + 1 by omega,
          show d' k = fun p ↦ Real.sqrt (u (k - m) p.1) * radCoord (k - m) p.2 by
            ext p; simp [d', hkm, hk]]
        let _ : MeasurableSpace (Ω₀ × (ℕ → ℝ)) := (ℱ₀ m).prod (radFiltration ((k - m) + 1))
        have hrad_sm : StronglyMeasurable[radFiltration ((k - m) + 1)] (radCoord (k - m)) :=
          (@comap_measurable _ _ _ (radCoord (k - m))).stronglyMeasurable.mono
            (le_iSup₂ (f := fun i (_ : i ≤ k - m) ↦
              MeasurableSpace.comap (radCoord i) inferInstance) (k - m) le_rfl)
        exact ((Real.continuous_sqrt.comp_stronglyMeasurable (hu_sm (k - m))).comp_measurable
          (@measurable_fst Ω₀ (ℕ → ℝ) (ℱ₀ m) (radFiltration ((k - m) + 1)))).mul
          (hrad_sm.comp_measurable
            (@measurable_snd Ω₀ (ℕ → ℝ) (ℱ₀ m) (radFiltration ((k - m) + 1))))
    · intro k hk p; by_cases hkm : k < m
      · simp only [d', ite_eq_left hkm]; exact hd_bdd k hkm p.1
      · simp only [d', ite_eq_right hkm, ite_eq_left hk, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_radCoord, mul_one]
        exact Real.sqrt_le_iff.mpr ⟨hε.le, (hu_bdd (k - m) p.1).2⟩
    · intro k hk; by_cases hkm : k < m
      · rw [hℱ'_le k hkm.le, show d' k = fun p ↦ d k p.1 by ext p; simp [d', hkm]]
        exact (condExp_fst_prod_ae_eq (ℱ₀.le k) (integrable_of_abs_le
          ((hd_sm k hkm).mono (ℱ₀.le (k + 1))) (hd_bdd k hkm))).trans
          ((measurePreserving_fst (μ := μ) (ν := radInfMeasure)).quasiMeasurePreserving.ae_eq_comp
            (hd_cond k hkm))
      · rw [hℱ'_ge k (le_of_not_gt hkm), show d' k = fun p ↦
          Real.sqrt (u (k - m) p.1) * (radCoord (k - m) ∘ Prod.snd) p by ext p; simp [d', hkm, hk]]
        have hF_sm : StronglyMeasurable[(ℱ₀ m).prod (radFiltration (k - m))]
            (fun p : Ω₀ × (ℕ → ℝ) ↦ Real.sqrt (u (k - m) p.1)) :=
          (Real.continuous_sqrt.comp_stronglyMeasurable (hu_sm (k - m))).comp_measurable
            (@measurable_fst Ω₀ (ℕ → ℝ) (ℱ₀ m) (radFiltration (k - m)))
        have hY_int := integrable_of_abs_le (μ := radInfMeasure)
          (stronglyMeasurable_radCoord (k - m)) fun z ↦ (abs_radCoord _ z).le
        have hY_prod := (measurePreserving_snd (μ := μ)
          (ν := radInfMeasure)).integrable_comp_of_integrable hY_int
        have h0 := condExp_snd_prod_ae_eq_zero (μ := μ) (ℱ₀.le m) (radFiltration.le (k - m))
          hY_int (condExp_radCoord_ae_eq_zero (k - m))
        refine (condExp_mul_bdd_left (MeasurableSpace.prod_mono (ℱ₀.le m)
          (radFiltration.le (k - m))) hF_sm hY_prod ε (fun p ↦ by
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_iff.mpr ⟨hε.le, (hu_bdd (k - m) p.1).2⟩) h0).trans
          (.of_forall fun p ↦ by simp)
    · intro k hk p; by_cases hkm : k < m
      · simp only [v', ite_eq_left hkm]; exact hv_bdd k hkm p.1
      · simp only [v', ite_eq_right hkm, ite_eq_left hk]; exact hu_bdd (k - m) p.1
    · intro k hk; by_cases hkm : k < m
      · rw [hℱ'_le k hkm.le, show (fun p ↦ d' k p ^ 2) = fun p ↦ d k p.1 ^ 2 by
          ext p; simp [d', hkm], show v' k = fun p ↦ v k p.1 by ext p; simp [v', hkm]]
        exact (condExp_fst_prod_ae_eq (ℱ₀.le k) ((memLp_of_abs_le
          ((hd_sm k hkm).mono (ℱ₀.le (k + 1))) (hd_bdd k hkm) 2).integrable_sq)).trans
          ((measurePreserving_fst (μ := μ) (ν := radInfMeasure)).quasiMeasurePreserving.ae_eq_comp
            (hv_cond k hkm))
      · have hsq_eq : (fun p : Ω₀ × (ℕ → ℝ) ↦ d' k p ^ 2) = v' k := by
          ext p; simp only [d', v', ite_eq_right hkm, ite_eq_left hk, mul_pow, sq_radCoord, mul_one,
            Real.sq_sqrt (hu_bdd (k - m) p.1).1]
        have hv'_int := integrable_of_abs_le (μ := μ.prod radInfMeasure)
          ((hv'_sm k hk).mono (ℱ'.le k)) fun p ↦ by
            simp only [v', ite_eq_right hkm, ite_eq_left hk, abs_of_nonneg (hu_bdd _ p.1).1]
            exact (hu_bdd _ p.1).2
        rw [hsq_eq, condExp_of_stronglyMeasurable (ℱ'.le k) (hv'_sm k hk) hv'_int]
    · intro p; rw [Finset.sum_range_add]
      rw [Finset.sum_congr rfl fun j hj ↦ show v' j p = v j p.1 by
          simp [v', Finset.mem_range.mp hj],
        Finset.sum_congr rfl fun r hr ↦ show v' (m + r) p = u r p.1 by
          have := Finset.mem_range.mp hr; simp [v', show ¬m + r < m by omega, by omega],
        hu_sum p.1]; dsimp [R₀]; ring
  have hsum_d' : (fun p ↦ ∑ k ∈ Finset.range (m + N), d' k p) =
      fun p ↦ (∑ j ∈ Finset.range m, d j p.1) + W p := by
    ext p; rw [Finset.sum_range_add]; congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [d', Finset.mem_range.mp hj]
    · exact Finset.sum_congr rfl fun r hr ↦ by
        have := Finset.mem_range.mp hr; simp [d', show ¬m + r < m by omega, by omega]
  refine ⟨W, hW_sm, hW_mem, hsum_d' ▸ kolmogorovSmirnovDist_le_bolthausenSup hclean', fun ω ↦ ?_,
    fun ω ↦ ?_⟩ <;>
    have hmoms := integral_radCoord_sum_sq_and_pow_four (fun r ↦ Real.sqrt (u r ω)) N <;>
    have hsq : ∑ r ∈ Finset.range N, Real.sqrt (u r ω) ^ 2 = R₀ ω :=
      (Finset.sum_congr rfl fun r _ ↦ Real.sq_sqrt (hu_bdd r ω).1).trans (hu_sum ω)
  · exact hmoms.1.trans hsq
  · exact hmoms.2.trans_eq (by rw [hsq])

private lemma integrable_fold_max_pow_four {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] (m : ℕ) (B : ℝ) (g : ℕ → Ω₀ → ℝ)
    (hsm : ∀ j < m, StronglyMeasurable (g j)) (hb : ∀ j < m, ∀ᵐ ω ∂μ, |g j ω| ≤ B) :
    Integrable (fun ω ↦ (Finset.range m).fold max 0 (fun j ↦ g j ω ^ 4)) μ := by
  refine (memLp_of_ae_abs_le (C := B ^ 4) (stronglyMeasurable_fold_max m (fun j ω ↦ g j ω ^ 4)
    fun j hj ↦ (hsm j hj).pow 4) ?_ 1).integrable le_rfl
  filter_upwards [eventually_all.mpr fun j : Fin m ↦ hb j.val j.isLt] with ω hω
  rw [abs_of_nonneg (fold_max_nonneg m _)]
  exact fold_max_le_of_le (by positivity) fun j hj ↦ by
    rw [show g j ω ^ 4 = (|g j ω| ^ 2) ^ 2 by rw [sq_abs]; ring, ← pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (hω ⟨j, hj⟩) 4

/-- **Stage 1 `L⁴` unit-quadratic-variation reduction**: for any `ε`-bounded martingale difference
sequence `ξ` on `Finset.range m` (`0 < ε`), the Kolmogorov–Smirnov distance of `∑ j < m, ξ j` to
`gaussianReal 0 1` is bounded by `bolthausenSup ε` plus an explicit fifth-root `L⁴` error in the
predictable quadratic variation discrepancy `∫ (V - 1)^2` and the maximal fourth-moment term
`∫ max_{j < m} ξ_j^4`; when the predictable quadratic variation equals `1` a.e., the error vanishes
and the distance is at most `bolthausenSup ε`. -/
theorem kolmogorovSmirnovDist_le_bolthausenSup_add_l4
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hξ_sm : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hξ_bdd : ∀ j < m, ∀ᵐ ω ∂P, |ξ j ω| ≤ ε) (hξ_cond : ∀ j < m, P[ξ j | ℱ j] =ᵐ[P] 0) :
    (∀ V : Ω → ℝ, V =ᵐ[P] (fun ω ↦ ∑ j ∈ Finset.range m, P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω) →
      kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range m, ξ j ω)) (gaussianReal 0 1) ≤
        bolthausenSup ε + 12 * (∫ ω, (V ω - 1) ^ 2 ∂P +
          ∫ ω, (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4) ∂P) ^ (1 / 5 : ℝ)) ∧
    ((fun ω ↦ ∑ j ∈ Finset.range m, P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω) =ᵐ[P] 1 →
      kolmogorovSmirnovDist (P.map (fun ω ↦ ∑ j ∈ Finset.range m, ξ j ω)) (gaussianReal 0 1) ≤
        bolthausenSup ε) := by
  let ξ₁ : ℕ → Ω → ℝ := fun j ω ↦ if j < m then max (-ε) (min ε (ξ j ω)) else 0
  have hξ₁_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ (j + 1)] (ξ₁ j) := by
    let _ : MeasurableSpace Ω := ℱ (j + 1); simp only [ξ₁, ite_eq_left hj]
    exact stronglyMeasurable_const.sup (stronglyMeasurable_const.inf (hξ_sm j hj))
  have hξ₁_bdd (j : ℕ) (hj : j < m) (ω : Ω) : |ξ₁ j ω| ≤ ε := by
    simp only [ξ₁, ite_eq_left hj, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hξ₁_ae (j : ℕ) (hj : j < m) : ξ₁ j =ᵐ[P] ξ j := (hξ_bdd j hj).mono fun ω hω ↦ by
    rcases abs_le.mp hω with ⟨h1, h2⟩; simp [ξ₁, hj, min_eq_right h2, max_eq_right h1]
  have hξ₁_cond (j : ℕ) (hj : j < m) : P[ξ₁ j | ℱ j] =ᵐ[P] 0 :=
    (condExp_congr_ae (hξ₁_ae j hj)).trans (hξ_cond j hj)
  let v₀ : ℕ → Ω → ℝ := fun j ω ↦
    if j < m then max 0 (min (ε ^ 2) (P[fun ω' ↦ ξ₁ j ω' ^ 2 | ℱ j] ω)) else 0
  have hv₀_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ j] (v₀ j) := by
    have hce : StronglyMeasurable[ℱ j] (P[fun ω' ↦ ξ₁ j ω' ^ 2 | ℱ j]) := stronglyMeasurable_condExp
    let _ : MeasurableSpace Ω := ℱ j; simp only [v₀, ite_eq_left hj]
    exact stronglyMeasurable_const.sup (stronglyMeasurable_const.inf hce)
  have hv₀_bdd (j : ℕ) (hj : j < m) (ω : Ω) : 0 ≤ v₀ j ω ∧ v₀ j ω ≤ ε ^ 2 := by
    simp only [v₀, ite_eq_left hj]; exact ⟨le_max_left _ _, max_le (sq_nonneg ε) (min_le_left _ _)⟩
  have hv₀_cond (j : ℕ) (hj : j < m) : P[fun ω ↦ ξ₁ j ω ^ 2 | ℱ j] =ᵐ[P] v₀ j := by
    have hnn : 0 ≤ᵐ[P] P[fun ω ↦ ξ₁ j ω ^ 2 | ℱ j] :=
      condExp_nonneg (.of_forall fun ω ↦ sq_nonneg (ξ₁ j ω))
    have hle : P[fun ω ↦ ξ₁ j ω ^ 2 | ℱ j] ≤ᵐ[P] fun _ ↦ ε ^ 2 := by
      rw [← condExp_const (μ := P) (ℱ.le j) (ε ^ 2)]
      exact condExp_mono ((memLp_of_abs_le (μ := P) ((hξ₁_sm j hj).mono (ℱ.le (j + 1)))
        (hξ₁_bdd j hj) 2).integrable_sq) (integrable_const (ε ^ 2)) (.of_forall fun ω ↦ by
          dsimp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hξ₁_bdd j hj ω) 2)
    filter_upwards [hnn, hle] with ω h1 h2
    have h1' : 0 ≤ P[fun ω ↦ ξ₁ j ω ^ 2 | ℱ j] ω := h1
    simp [v₀, hj, min_eq_right h2, max_eq_right h1']
  have hv₀_ae_orig (j : ℕ) (hj : j < m) : v₀ j =ᵐ[P] P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] :=
    (hv₀_cond j hj).symm.trans (condExp_congr_ae ((hξ₁_ae j hj).mono fun _ h ↦ by dsimp; rw [h]))
  let pref : ℕ → Ω → ℝ := fun j ω ↦ ∑ r ∈ Finset.range j, v₀ r ω
  have hpref_sm (j : ℕ) (hj : j ≤ m) : StronglyMeasurable[ℱ j] (pref j) :=
    Finset.stronglyMeasurable_fun_sum _ fun r hr ↦
      (hv₀_sm r ((Finset.mem_range.mp hr).trans_le hj)).mono (ℱ.mono (Finset.mem_range.mp hr).le)
  let v_tr : ℕ → Ω → ℝ := fun j ω ↦ min (pref (j + 1) ω) 1 - min (pref j ω) 1
  have hvtr_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ j] (v_tr j) := by
    have hpj := hpref_sm j hj.le; have hvj := hv₀_sm j hj; let _ : MeasurableSpace Ω := ℱ j
    have hp1 : StronglyMeasurable (pref (j + 1)) := by
      rw [show pref (j + 1) = fun ω ↦ pref j ω + v₀ j ω by ext ω; exact Finset.sum_range_succ _ j]
      exact hpj.add hvj
    exact (hp1.inf stronglyMeasurable_const).sub (hpj.inf stronglyMeasurable_const)
  have hvtr_le (j : ℕ) (hj : j < m) (ω : Ω) : 0 ≤ v_tr j ω ∧ v_tr j ω ≤ v₀ j ω := by
    dsimp only [v_tr]
    have hstep : pref (j + 1) ω = pref j ω + v₀ j ω := Finset.sum_range_succ _ j
    have hv0_nn := (hv₀_bdd j hj ω).1
    refine ⟨sub_nonneg.mpr (min_le_min_right 1 (by linarith)), ?_⟩
    rcases le_total (pref j ω) 1 with h1 | h1
    · rw [min_eq_left h1]; linarith [min_le_left (pref (j + 1) ω) 1]
    · rw [min_eq_right h1, min_eq_right (by linarith), sub_self]; exact hv0_nn
  let c : ℕ → Ω → ℝ := fun j ω ↦ if v₀ j ω = 0 then 1 else Real.sqrt (v_tr j ω / v₀ j ω)
  have hc_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ j] (c j) := by
    have hvj := hv₀_sm j hj; have hvt := hvtr_sm j hj; let _ : MeasurableSpace Ω := ℱ j
    exact stronglyMeasurable_const.piecewise (hvj.measurable (measurableSet_singleton 0))
      (Real.continuous_sqrt.comp_stronglyMeasurable (hvt.div hvj))
  have hc_bdd (j : ℕ) (hj : j < m) (ω : Ω) : 0 ≤ c j ω ∧ c j ω ≤ 1 := by
    dsimp only [c]; split_ifs with hz
    · exact ⟨zero_le_one, le_rfl⟩
    · have hvpos : 0 < v₀ j ω := lt_of_le_of_ne (hv₀_bdd j hj ω).1 (Ne.symm hz)
      exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((div_le_one hvpos).mpr (hvtr_le j hj ω).2)⟩
  have hc_sq (j : ℕ) (hj : j < m) (ω : Ω) : c j ω ^ 2 * v₀ j ω = v_tr j ω := by
    dsimp only [c]; split_ifs with hz
    · rw [hz, le_antisymm ((hvtr_le j hj ω).2.trans_eq hz) (hvtr_le j hj ω).1, mul_zero]
    · rw [Real.sq_sqrt (div_nonneg (hvtr_le j hj ω).1 (hv₀_bdd j hj ω).1), div_mul_cancel₀ _ hz]
  let ξ_tr : ℕ → Ω → ℝ := fun j ω ↦ c j ω * ξ₁ j ω
  let ξ_ex : ℕ → Ω → ℝ := fun j ω ↦ (1 - c j ω) * ξ₁ j ω
  have hmul_cond (g : ℕ → Ω → ℝ) (hg_sm : ∀ j < m, StronglyMeasurable[ℱ j] (g j))
      (hg_bdd : ∀ j < m, ∀ ω, 0 ≤ g j ω ∧ g j ω ≤ 1) (j : ℕ) (hj : j < m) :
      P[fun ω ↦ g j ω * ξ₁ j ω | ℱ j] =ᵐ[P] 0 ∧
      P[fun ω ↦ (g j ω * ξ₁ j ω) ^ 2 | ℱ j] =ᵐ[P] fun ω ↦ g j ω ^ 2 * v₀ j ω := by
    have hξ1_int := integrable_of_abs_le (μ := P) ((hξ₁_sm j hj).mono (ℱ.le (j + 1))) (hξ₁_bdd j hj)
    have hξ12_int := (memLp_of_abs_le (μ := P) ((hξ₁_sm j hj).mono (ℱ.le (j + 1)))
      (hξ₁_bdd j hj) 2).integrable_sq
    refine ⟨(condExp_mul_bdd_left (ℱ.le j) (hg_sm j hj) hξ1_int 1
      (fun ω ↦ by rw [Real.norm_of_nonneg (hg_bdd j hj ω).1]; exact (hg_bdd j hj ω).2)
      (hξ₁_cond j hj)).trans (.of_forall fun _ ↦ by simp), ?_⟩
    rw [show (fun ω ↦ (g j ω * ξ₁ j ω) ^ 2) = fun ω ↦ (g j ^ 2) ω * ξ₁ j ω ^ 2 by ext ω; simp; ring]
    exact condExp_mul_bdd_left (ℱ.le j) ((hg_sm j hj).pow 2) hξ12_int 1
      (fun ω ↦ by dsimp only [Pi.pow_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
                  exact pow_le_one₀ (hg_bdd j hj ω).1 (hg_bdd j hj ω).2) (hv₀_cond j hj)
  have hvtr_sum (ω : Ω) : ∑ j ∈ Finset.range m, v_tr j ω = min (pref m ω) 1 := by
    dsimp only [v_tr]; rw [Finset.sum_range_sub (fun j ↦ min (pref j ω) 1) m]; simp [pref]
  have h1mc_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ j] (fun ω ↦ 1 - c j ω) := by
    have hcj := hc_sm j hj; let _ : MeasurableSpace Ω := ℱ j; exact stronglyMeasurable_const.sub hcj
  have h1mc_bdd (j : ℕ) (hj : j < m) (ω : Ω) : 0 ≤ 1 - c j ω ∧ 1 - c j ω ≤ 1 :=
    ⟨sub_nonneg.mpr (hc_bdd j hj ω).2, sub_le_self 1 (hc_bdd j hj ω).1⟩
  have hξex_bdd (j : ℕ) (hj : j < m) (ω : Ω) : |ξ_ex j ω| ≤ ε := by
    change |(1 - c j ω) * ξ₁ j ω| ≤ ε; rw [abs_mul, abs_of_nonneg (h1mc_bdd j hj ω).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h1mc_bdd j hj ω).2).trans (hξ₁_bdd j hj ω)
  have hξex_sm (j : ℕ) (hj : j < m) : StronglyMeasurable[ℱ (j + 1)] (ξ_ex j) :=
    ((h1mc_sm j hj).mono (ℱ.mono (Nat.le_succ j))).mul (hξ₁_sm j hj)
  obtain ⟨W, hW_sm, hW_mem, hks_pad, _, hW_l4⟩ := rademacher_pad_spec (d := ξ_tr) (v := v_tr) hε
    (fun j hj ↦ ((hc_sm j hj).mono (ℱ.mono (Nat.le_succ j))).mul (hξ₁_sm j hj))
    (fun j hj ω ↦ by
      rw [abs_mul, abs_of_nonneg (hc_bdd j hj ω).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hc_bdd j hj ω).2).trans (hξ₁_bdd j hj ω))
    (fun j hj ↦ (hmul_cond c hc_sm hc_bdd j hj).1) hvtr_sm
    (fun j hj ω ↦ ⟨(hvtr_le j hj ω).1, (hvtr_le j hj ω).2.trans (hv₀_bdd j hj ω).2⟩)
    (fun j hj ↦ (hmul_cond c hc_sm hc_bdd j hj).2.trans (.of_forall fun ω ↦ hc_sq j hj ω))
    (fun ω ↦ (hvtr_sum ω).trans_le (min_le_right _ _))
  let U_ex : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range m, ξ_ex j ω
  have hU_mem : MemLp U_ex 4 P := memLp_of_abs_le (C := m * ε)
    (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ (hξex_sm j (Finset.mem_range.mp hj)).mono
      (ℱ.le _)) (fun ω ↦ (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ε)
      fun j hj ↦ hξex_bdd j (Finset.mem_range.mp hj) ω).trans_eq (by simp))) 4
  let w_ex : ℕ → Ω → ℝ := fun j ω ↦ (1 - c j ω) ^ 2 * v₀ j ω
  have hU_l4 : ∫ ω, U_ex ω ^ 4 ∂P ≤ 400 * ∫ ω, (∑ j ∈ Finset.range m, w_ex j ω) ^ 2 ∂P +
      24 * ∫ ω, (Finset.range m).fold max 0 (fun j ↦ ξ_ex j ω ^ 4) ∂P :=
    integral_martingale_sum_pow_four_le (B := ε) hε.le hξex_sm
      (fun j hj ↦ .of_forall (hξex_bdd j hj)) (fun j hj ↦ (hmul_cond _ h1mc_sm h1mc_bdd j hj).1)
      (fun j hj ↦ ((h1mc_sm j hj).pow 2).mul (hv₀_sm j hj))
      (fun j hj ↦ (hmul_cond _ h1mc_sm h1mc_bdd j hj).2.symm)
      (fun j hj ω ↦ mul_nonneg (sq_nonneg _) (hv₀_bdd j hj ω).1)
      (fun j hj ω ↦ (mul_le_of_le_one_left (hv₀_bdd j hj ω).1
        (pow_le_one₀ (h1mc_bdd j hj ω).1 (h1mc_bdd j hj ω).2)).trans (hv₀_bdd j hj ω).2)
  have hmap_sum : P.map (fun ω ↦ ∑ j ∈ Finset.range m, ξ j ω) = (P.prod radInfMeasure).map
      (fun p ↦ ((∑ j ∈ Finset.range m, ξ_tr j p.1) + W p) + (U_ex p.1 - W p)) := by
    have hsum_ae : (fun ω ↦ ∑ j ∈ Finset.range m, ξ j ω) =ᵐ[P]
        fun ω ↦ ∑ j ∈ Finset.range m, ξ₁ j ω := by
      filter_upwards [eventually_all.mpr fun j : Fin m ↦ (hξ₁_ae j.val j.isLt).symm] with ω hω
      exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    rw [Measure.map_congr hsum_ae]
    nth_rw 1 [← (measurePreserving_fst (μ := P) (ν := radInfMeasure)).map_eq]
    rw [Measure.map_map (Finset.measurable_sum _ fun j hj ↦
      ((hξ₁_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).measurable) measurable_fst]
    congr 1; ext p; simp only [Function.comp_apply, U_ex, ξ_tr, ξ_ex]
    linarith [show ∑ j ∈ Finset.range m, ξ₁ j p.1 = (∑ j ∈ Finset.range m, c j p.1 * ξ₁ j p.1) +
      ∑ j ∈ Finset.range m, (1 - c j p.1) * ξ₁ j p.1 by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hZ_aem : AEMeasurable (fun p : Ω × (ℕ → ℝ) ↦ (∑ j ∈ Finset.range m, ξ_tr j p.1) + W p)
      (P.prod radInfMeasure) :=
    ((Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      ((((hc_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _)).mul
        ((hξ₁_sm j (Finset.mem_range.mp hj)).mono (ℱ.le _))).comp_measurable
          measurable_fst)).add hW_sm).aemeasurable
  have hU_prod_mem : MemLp (fun p : Ω × (ℕ → ℝ) ↦ U_ex p.1) 4 (P.prod radInfMeasure) :=
    hU_mem.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := radInfMeasure))
  have hpert := kolmogorovSmirnovDist_map_add_gaussianReal_le_l4 (U := fun p ↦ U_ex p.1 - W p)
    hZ_aem (hU_prod_mem.sub hW_mem)
  rw [← hmap_sum] at hpert
  have hp4_int_W := integrable_pow_four_of_memLp hW_mem
  have hp4_int_U := integrable_pow_four_of_memLp hU_prod_mem
  have hdiff4_le : ∫ p, (U_ex p.1 - W p) ^ 4 ∂(P.prod radInfMeasure) ≤
      8 * ∫ ω, U_ex ω ^ 4 ∂P + 8 * ∫ p, W p ^ 4 ∂(P.prod radInfMeasure) := by
    have hm := (integral_mono (integrable_pow_four_of_memLp (hU_prod_mem.sub hW_mem))
      ((hp4_int_U.const_mul 8).add (hp4_int_W.const_mul 8)) fun p ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]
        nlinarith [sq_nonneg (U_ex p.1 ^ 2 - W p ^ 2),
          sq_nonneg (U_ex p.1 ^ 2 - 2 * U_ex p.1 * W p - W p ^ 2),
          sq_nonneg (U_ex p.1 + W p), sq_nonneg (U_ex p.1 - W p)]).trans_eq
      (integral_add (hp4_int_U.const_mul 8) (hp4_int_W.const_mul 8))
    have hU_fst : ∫ p : Ω × (ℕ → ℝ), U_ex p.1 ^ 4 ∂(P.prod radInfMeasure) =
        ∫ ω, U_ex ω ^ 4 ∂P := by
      simpa [Measure.restrict_univ] using setIntegral_prod_mul (fun ω ↦ U_ex ω ^ 4)
        (fun _ : ℕ → ℝ ↦ (1 : ℝ)) (μ := P) (ν := radInfMeasure) Set.univ Set.univ
    rw [integral_const_mul, integral_const_mul, hU_fst] at hm; exact hm
  have h1min_int : Integrable (fun ω ↦ (1 - min (pref m ω) 1) ^ 2) P :=
    (memLp_of_abs_le (C := 1) (f := fun ω ↦ 1 - min (pref m ω) 1)
      (stronglyMeasurable_const.sub (((hpref_sm m le_rfl).mono (ℱ.le m)).inf
        stronglyMeasurable_const)) (fun ω ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
        exact sub_le_self 1 (le_min (Finset.sum_nonneg fun r hr ↦
          (hv₀_bdd r (Finset.mem_range.mp hr) ω).1) zero_le_one)) 2).integrable_sq
  have hW4_le : ∫ p, W p ^ 4 ∂(P.prod radInfMeasure) ≤
      3 * ∫ ω, (1 - min (pref m ω) 1) ^ 2 ∂P := by
    rw [integral_prod _ hp4_int_W, ← integral_const_mul]
    exact integral_mono hp4_int_W.integral_prod_left (h1min_int.const_mul 3) fun ω ↦ by
      simpa [hvtr_sum ω] using hW_l4 ω
  have hpref_ae : pref m =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.range m, P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω := by
    filter_upwards [eventually_all.mpr fun j : Fin m ↦ hv₀_ae_orig j.val j.isLt] with ω hω
    exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
  have hwex_sum_le (ω : Ω) : (∑ j ∈ Finset.range m, w_ex j ω) ^ 2 ≤ (pref m ω - 1) ^ 2 := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range m, w_ex j ω :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (sq_nonneg _) (hv₀_bdd j (Finset.mem_range.mp hj) ω).1
    have hle : ∑ j ∈ Finset.range m, w_ex j ω ≤ pref m ω - min (pref m ω) 1 := by
      calc ∑ j ∈ Finset.range m, w_ex j ω
          ≤ ∑ j ∈ Finset.range m, (v₀ j ω - v_tr j ω) := Finset.sum_le_sum fun j hj ↦ by
            have hlt := Finset.mem_range.mp hj; have hc01 := hc_bdd j hlt ω
            calc (1 - c j ω) ^ 2 * v₀ j ω ≤ (1 - c j ω ^ 2) * v₀ j ω :=
                  mul_le_mul_of_nonneg_right (by nlinarith) (hv₀_bdd j hlt ω).1
              _ = v₀ j ω - v_tr j ω := by rw [sub_mul, one_mul, hc_sq j hlt ω]
        _ = pref m ω - min (pref m ω) 1 := by rw [Finset.sum_sub_distrib, hvtr_sum ω]
    rcases le_total (pref m ω) 1 with h1 | h1
    · rw [le_antisymm (hle.trans_eq (by rw [min_eq_left h1, sub_self])) hnn, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [min_eq_right h1] at hle; exact pow_le_pow_left₀ hnn hle 2
  have hmax_ex_le : ∫ ω, (Finset.range m).fold max 0 (fun j ↦ ξ_ex j ω ^ 4) ∂P ≤
      ∫ ω, (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4) ∂P := by
    refine integral_mono_ae (integrable_fold_max_pow_four m ε ξ_ex
        (fun j hj ↦ (hξex_sm j hj).mono (ℱ.le _)) (fun j hj ↦ .of_forall (hξex_bdd j hj)))
      (integrable_fold_max_pow_four m ε ξ (fun j hj ↦ (hξ_sm j hj).mono (ℱ.le _)) hξ_bdd) ?_
    filter_upwards [eventually_all.mpr fun j : Fin m ↦ hξ₁_ae j.val j.isLt] with ω hω
    refine fold_max_le_of_le (fold_max_nonneg m _) fun j hj ↦
      (?_ : ξ_ex j ω ^ 4 ≤ ξ j ω ^ 4).trans (le_fold_max_of_lt hj (fun r ↦ ξ r ω ^ 4))
    dsimp only [ξ_ex]; rw [mul_pow, hω ⟨j, hj⟩]
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (h1mc_bdd j hj ω).1 (h1mc_bdd j hj ω).2)
  constructor
  · intro V hV
    have hV0_ae : V =ᵐ[P] pref m := hV.trans hpref_ae.symm
    have hp_sq_int : Integrable (fun ω ↦ (pref m ω - 1) ^ 2) P :=
      (memLp_of_abs_le (C := m * ε ^ 2 + 1) (f := fun ω ↦ pref m ω - 1)
        (((hpref_sm m le_rfl).mono (ℱ.le m)).sub stronglyMeasurable_const) (fun ω ↦ by
          have hnn := Finset.sum_nonneg fun j hj ↦ (hv₀_bdd j (Finset.mem_range.mp hj) ω).1
          have hub : pref m ω ≤ m * ε ^ 2 := (Finset.sum_le_sum (g := fun _ ↦ ε ^ 2) fun j hj ↦
            (hv₀_bdd j (Finset.mem_range.mp hj) ω).2).trans_eq (by simp)
          exact abs_le.mpr ⟨by linarith [sq_nonneg ε], by linarith⟩) 2).integrable_sq
    have hw_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range m, w_ex j ω) ^ 2) P :=
      (memLp_of_abs_le (C := m * ε ^ 2) (f := fun ω ↦ ∑ j ∈ Finset.range m, w_ex j ω)
        (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
          (((h1mc_sm j (Finset.mem_range.mp hj)).pow 2).mul
            (hv₀_sm j (Finset.mem_range.mp hj))).mono (ℱ.le j)) (fun ω ↦ by
            rw [abs_of_nonneg (Finset.sum_nonneg fun j hj ↦
              mul_nonneg (sq_nonneg _) (hv₀_bdd j (Finset.mem_range.mp hj) ω).1)]
            exact (Finset.sum_le_sum (g := fun _ ↦ ε ^ 2) fun j hj ↦
              (mul_le_of_le_one_left (hv₀_bdd j (Finset.mem_range.mp hj) ω).1
                (pow_le_one₀ (h1mc_bdd j (Finset.mem_range.mp hj) ω).1
                  (h1mc_bdd j (Finset.mem_range.mp hj) ω).2)).trans
                (hv₀_bdd j (Finset.mem_range.mp hj) ω).2).trans_eq (by simp)) 2).integrable_sq
    have hV_congr : ∫ ω, (pref m ω - 1) ^ 2 ∂P = ∫ ω, (V ω - 1) ^ 2 ∂P :=
      integral_congr_ae (hV0_ae.symm.mono fun _ h ↦ by dsimp only; rw [h])
    have hwex_int_le := (integral_mono hw_int hp_sq_int hwex_sum_le).trans_eq hV_congr
    have h1min_le : ∫ ω, (1 - min (pref m ω) 1) ^ 2 ∂P ≤ ∫ ω, (V ω - 1) ^ 2 ∂P :=
      (integral_mono h1min_int hp_sq_int fun ω ↦ by
        rcases le_total (pref m ω) 1 with h1 | h1
        · rw [min_eq_left h1]; dsimp only; ring_nf; rfl
        · rw [min_eq_right h1]; dsimp only; norm_num; positivity).trans_eq hV_congr
    set I_tot : ℝ := ∫ ω, (V ω - 1) ^ 2 ∂P +
      ∫ ω, (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4) ∂P
    have hfold_nn : 0 ≤ ∫ ω, (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4) ∂P :=
      integral_nonneg (f := fun ω ↦ (Finset.range m).fold max 0 (fun j ↦ ξ j ω ^ 4))
        fun ω ↦ fold_max_nonneg m _
    have hI_nn : 0 ≤ I_tot := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hfold_nn
    have hm4_le : ∫ p, (U_ex p.1 - W p) ^ 4 ∂(P.prod radInfMeasure) ≤ 3224 * I_tot := by
      dsimp only [I_tot]; linarith
    have h3224 : (3224 : ℝ) ^ (1 / 5 : ℝ) ≤ 6 := by
      rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 5),
        ← Real.rpow_mul (by positivity)]; norm_num
    have hrpow_le : 2 * (∫ p, (U_ex p.1 - W p) ^ 4 ∂(P.prod radInfMeasure)) ^ (1 / 5 : ℝ) ≤
        12 * I_tot ^ (1 / 5 : ℝ) := by
      calc 2 * (∫ p, (U_ex p.1 - W p) ^ 4 ∂(P.prod radInfMeasure)) ^ (1 / 5 : ℝ)
          ≤ 2 * (3224 * I_tot) ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hm4_le (by positivity))
            zero_le_two
        _ = 2 * ((3224 : ℝ) ^ (1 / 5 : ℝ) * I_tot ^ (1 / 5 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) hI_nn]
        _ ≤ 12 * I_tot ^ (1 / 5 : ℝ) := by nlinarith [Real.rpow_nonneg hI_nn (1 / 5 : ℝ)]
    linarith [hpert, hks_pad, hrpow_le]
  · intro hV1
    have hp1 : pref m =ᵐ[P] (1 : Ω → ℝ) := hpref_ae.trans hV1
    have hU0 : U_ex =ᵐ[P] 0 := hp1.mono fun ω hω ↦ Finset.sum_eq_zero fun j hj ↦ by
      have hlt := Finset.mem_range.mp hj
      have hsub : pref (j + 1) ω ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hlt))
          fun r hr _ ↦ (hv₀_bdd r (Finset.mem_range.mp hr) ω).1).trans_eq hω
      have hp_le : pref j ω ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono j.le_succ)
          fun r hr _ ↦ (hv₀_bdd r ((Finset.mem_range.mp hr).trans_le hlt) ω).1).trans hsub
      have hv_eq : v_tr j ω = v₀ j ω := by
        dsimp only [v_tr]; rw [min_eq_left hsub, min_eq_left hp_le]
        change (∑ r ∈ Finset.range (j + 1), v₀ r ω) - ∑ r ∈ Finset.range j, v₀ r ω = v₀ j ω
        rw [Finset.sum_range_succ, add_sub_cancel_left]
      have hc1 : c j ω = 1 := by
        dsimp only [c]; split_ifs with hz
        · rfl
        · rw [hv_eq, div_self hz, Real.sqrt_one]
      simp [ξ_ex, hc1]
    have hU4_0 : ∫ ω, U_ex ω ^ 4 ∂P = 0 := integral_eq_zero_of_ae (hU0.mono fun ω h ↦ by
      change U_ex ω ^ 4 = 0; rw [show U_ex ω = 0 from h]; norm_num)
    have hW4_0 : ∫ p, W p ^ 4 ∂(P.prod radInfMeasure) = 0 :=
      le_antisymm (hW4_le.trans (by
        rw [integral_eq_zero_of_ae (hp1.mono fun ω h ↦ by
          change (1 - min (pref m ω) 1) ^ 2 = 0
          rw [show pref m ω = 1 from h, min_self, sub_self, zero_pow two_ne_zero]), mul_zero]))
        (integral_nonneg fun _ ↦ by positivity)
    have hm4_0 : ∫ p, (U_ex p.1 - W p) ^ 4 ∂(P.prod radInfMeasure) = 0 :=
      le_antisymm (hdiff4_le.trans_eq (by rw [hU4_0, hW4_0]; ring))
        (integral_nonneg fun _ ↦ by positivity)
    rw [hm4_0, Real.zero_rpow (by positivity), mul_zero, add_zero] at hpert
    exact hpert.trans hks_pad

end UnitQuadVarReduction

end ProbabilityTheory

end
