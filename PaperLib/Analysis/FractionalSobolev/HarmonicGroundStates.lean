module

public import PaperLib.Analysis.FractionalSobolev.HarmonicTrapping

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Harmonic Ground States: Attainment, Unconditional Pohožaev Identity, Morse Index `1`, & Sharpness

Building on `PaperLib.Analysis.FractionalSobolev.HarmonicTrapping`, this module establishes
purely under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Spatial dilation on `HarmonicFracSobolev E hs`**:
   `harmonicDilate` with exact scaling laws for `harmonicKineticEnergy`, `harmonicPotentialEnergy`,
   `harmonicMass`, and `∫ |u x|^q dx`.
2. **Existence of nonnegative harmonic ground states (`0 < s ≤ 1`, `2 < q < 2^*_s`,
   `λ < λ_{1,s}`)**:
   `exists_nonneg_harmonicGroundState` via constrained `L^q`-sphere minimization, modulus
   contraction `harmonicAbs`, and Euler–Lagrange stationarity.
3. **Unconditional ground-state Pohožaev identity and Morse index `1`**:
   `pohozaev_of_isHarmonicGroundState` proves `HarmonicPohozaevIdentity q lam u` for every ground
   state by Nehari fiber dilation stationarity at `r = 1`, and
   `hasHarmonicMorseIndexOne_of_isHarmonicGroundState` proves `HasHarmonicMorseIndexOne q lam u` via
   second variation of the Nehari quotient.
4. **Off-shell sharpness counterexample**:
   `exists_harmonicNehari_not_pohozaev` constructs a nonzero state on the Nehari manifold violating
   `HarmonicPohozaevIdentity` when `IsHarmonicWeakSolution` is omitted.

## Main declarations

* `TauCeti.RealFracSobolev.harmonicDilate`,
  `TauCeti.RealFracSobolev.harmonicKineticEnergy_dilate`,
  `TauCeti.RealFracSobolev.harmonicPotentialEnergy_dilate`,
  `TauCeti.RealFracSobolev.harmonicMass_dilate`,
  `TauCeti.RealFracSobolev.integral_abs_rpow_harmonicDilate`.
* `TauCeti.RealFracSobolev.harmonicActionFunctional_le_nehari_quotient`,
  `TauCeti.RealFracSobolev.hasDerivAt_integral_abs_rpow_harmonic`,
  `TauCeti.RealFracSobolev.exists_nonneg_harmonicGroundState`.
* `TauCeti.RealFracSobolev.pohozaev_of_isHarmonicGroundState`,
  `TauCeti.RealFracSobolev.hasHarmonicMorseIndexOne_of_isHarmonicGroundState`,
  `TauCeti.RealFracSobolev.exists_harmonicNehari_not_pohozaev`.

## References

* Hichem Hajaiej, Linjie Song, *Comment on the Uniqueness of the Ground State Solutions of a
  Fractional NLS with a Harmonic Potential*, arXiv:2209.05389 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Spatial Dilation and Nehari Fiber Projection -/

section DilationAndNehari

/-- Spatial dilation `x ↦ u(r • x)` (`r > 0`) lifted to `HarmonicFracSobolev E hs`. -/
def harmonicDilate {s : ℝ} {hs : 0 < s} {r : ℝ} (hr : 0 < r) (u : HarmonicFracSobolev E hs) :
    HarmonicFracSobolev E hs where
  toFracSobolev := u.toFracSobolev.dilate hs.le hr
  integrable_potential_sq := by
    have hmp := Measure.map_addHaar_smul (volume : Measure E) hr.ne'
    have hmeas_map : AEStronglyMeasurable
        (fun y : E ↦ harmonicPot E y * (u.toFracSobolev.toLp y) ^ 2)
        (Measure.map (fun x : E ↦ r • x) volume) := by
      rw [hmp]
      exact (aestronglyMeasurable_harmonicPot.mul
        ((Lp.aestronglyMeasurable u.toFracSobolev.toLp).pow 2)).smul_measure _
    have hcomp : Integrable (fun x : E ↦ ‖r • x‖ ^ 2 * (u.toFracSobolev.toLp (r • x)) ^ 2)
        volume := by
      refine (integrable_map_measure hmeas_map (measurable_const_smul r).aemeasurable).mp ?_
      rw [hmp]
      exact u.integrable_potential_sq.smul_measure ENNReal.ofReal_ne_top
    refine (hcomp.const_mul (r ^ (-2 : ℝ))).congr ?_
    filter_upwards [u.toFracSobolev.dilate_toLp_ae hs.le hr] with x hx
    have hr2 : r ^ (-2 : ℝ) * r ^ 2 = 1 := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
      norm_num
    rw [harmonicPot_apply, hx, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
    calc r ^ (-2 : ℝ) * (r ^ 2 * ‖x‖ ^ 2 * (u.toFracSobolev.toLp (r • x)) ^ 2)
        = (r ^ (-2 : ℝ) * r ^ 2) * (‖x‖ ^ 2 * (u.toFracSobolev.toLp (r • x)) ^ 2) := by ring
      _ = ‖x‖ ^ 2 * (u.toFracSobolev.toLp (r • x)) ^ 2 := by rw [hr2, one_mul]

theorem harmonicKineticEnergy_dilate {s : ℝ} {hs : 0 < s} {r : ℝ} (hr : 0 < r)
    (u : HarmonicFracSobolev E hs) :
    harmonicKineticEnergy (harmonicDilate hr u) =
      r ^ (2 * s - (Module.finrank ℝ E : ℝ)) * harmonicKineticEnergy u :=
  u.toFracSobolev.fracSeminormSq_dilate hs.le hr

theorem harmonicMass_dilate {s : ℝ} {hs : 0 < s} {r : ℝ} (hr : 0 < r)
    (u : HarmonicFracSobolev E hs) :
    harmonicMass (harmonicDilate hr u) =
      r ^ (-(Module.finrank ℝ E : ℝ)) * harmonicMass u := by
  rw [harmonicMass_eq_norm_toLp_sq, harmonicMass_eq_norm_toLp_sq]
  exact u.toFracSobolev.norm_toLp_dilate_sq hs.le hr

theorem harmonicPotentialEnergy_dilate {s : ℝ} {hs : 0 < s} {r : ℝ} (hr : 0 < r)
    (u : HarmonicFracSobolev E hs) :
    harmonicPotentialEnergy (harmonicDilate hr u) =
      r ^ (-(Module.finrank ℝ E : ℝ) - 2) * harmonicPotentialEnergy u := by
  let N : ℝ := (Module.finrank ℝ E : ℝ)
  have hmp := Measure.map_addHaar_smul (volume : Measure E) hr.ne'
  have hchg : ∫ x : E, ‖r • x‖ ^ 2 * (u.toFracSobolev.toLp (r • x)) ^ 2 =
      r ^ (-N) * harmonicPotentialEnergy u := by
    have hmeas_map : AEStronglyMeasurable
        (fun y : E ↦ ‖y‖ ^ 2 * (u.toFracSobolev.toLp y) ^ 2)
        (Measure.map (fun x : E ↦ r • x) volume) := by
      rw [hmp]
      exact (aestronglyMeasurable_harmonicPot.mul
        ((Lp.aestronglyMeasurable u.toFracSobolev.toLp).pow 2)).smul_measure _
    have hmap := integral_map (measurable_const_smul r).aemeasurable hmeas_map
    rw [hmp, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), ← Real.rpow_natCast r (Module.finrank ℝ E),
      ← Real.rpow_neg hr.le, smul_eq_mul] at hmap
    exact hmap.symm
  have hcongr : harmonicPotentialEnergy (harmonicDilate hr u) =
      r ^ (-2 : ℝ) * ∫ x : E, ‖r • x‖ ^ 2 * (u.toFracSobolev.toLp (r • x)) ^ 2 := by
    rw [harmonicPotentialEnergy_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [u.toFracSobolev.dilate_toLp_ae hs.le hr] with x hx
    change ‖x‖ ^ 2 * ((u.toFracSobolev.dilate hs.le hr).toLp x) ^ 2 = _
    have hr2 : r ^ (-2 : ℝ) * r ^ 2 = 1 := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
      norm_num
    rw [hx, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
    calc ‖x‖ ^ 2 * (u.toFracSobolev.toLp (r • x)) ^ 2
        = (r ^ (-2 : ℝ) * r ^ 2) * (‖x‖ ^ 2 * (u.toFracSobolev.toLp (r • x)) ^ 2) := by
          rw [hr2, one_mul]
      _ = r ^ (-2 : ℝ) * (r ^ 2 * ‖x‖ ^ 2 * (u.toFracSobolev.toLp (r • x)) ^ 2) := by ring
  rw [hcongr, hchg, ← mul_assoc, ← Real.rpow_add hr]
  congr 2
  dsimp only [N]
  ring

theorem integral_abs_rpow_harmonicDilate {s q : ℝ} {hs : 0 < s} {r : ℝ} (hr : 0 < r)
    (u : HarmonicFracSobolev E hs) :
    (∫ x : E, |(harmonicDilate hr u).toFracSobolev.toLp x| ^ q) =
      r ^ (-(Module.finrank ℝ E : ℝ)) * ∫ x : E, |u.toFracSobolev.toLp x| ^ q := by
  let N : ℝ := (Module.finrank ℝ E : ℝ)
  have hmp := Measure.map_addHaar_smul (volume : Measure E) hr.ne'
  have hmeas : AEStronglyMeasurable (fun y : E ↦ |u.toFracSobolev.toLp y| ^ q)
      (Measure.map (fun x : E ↦ r • x) volume) := by
    rw [hmp]
    exact (((Lp.aestronglyMeasurable u.toFracSobolev.toLp).norm.aemeasurable.pow_const
      q).aestronglyMeasurable).smul_measure _
  have hmap := integral_map (measurable_const_smul r).aemeasurable hmeas
  rw [hmp, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr (pow_pos hr _)), ← Real.rpow_natCast r (Module.finrank ℝ E),
    ← Real.rpow_neg hr.le, smul_eq_mul] at hmap
  have hcongr : (∫ x : E, |(harmonicDilate hr u).toFracSobolev.toLp x| ^ q) =
      ∫ x : E, |u.toFracSobolev.toLp (r • x)| ^ q := by
    refine integral_congr_ae ?_
    filter_upwards [u.toFracSobolev.dilate_toLp_ae hs.le hr] with x hx
    change |(u.toFracSobolev.dilate hs.le hr).toLp x| ^ q = _
    rw [hx]
  exact hcongr.trans hmap.symm

/-- Nehari fiber projection bound: for every `v` with `0 < A = E(v) - λ M(v)` and `0 < B = ∫ |v|^q`,
`t = (A / B)^{1/(q - 2)}` places `t • v` on the Nehari manifold with action
`(1/2 - 1/q) * A^{q/(q-2)} / B^{2/(q-2)}`. -/
theorem harmonicActionFunctional_le_nehari_quotient {s q lam : ℝ} {hs : 0 < s}
    (hq2 : 2 < q) {u : HarmonicFracSobolev E hs} (hu : IsHarmonicGroundState q lam u)
    (v : HarmonicFracSobolev E hs)
    (hA : 0 < harmonicSchrodingerEnergy v - lam * harmonicMass v)
    (hB : 0 < ∫ x : E, |v.toFracSobolev.toLp x| ^ q) :
    harmonicActionFunctional q lam u ≤
      (1 / 2 - 1 / q) *
        (harmonicSchrodingerEnergy v - lam * harmonicMass v) ^ (q / (q - 2)) /
          (∫ x : E, |v.toFracSobolev.toLp x| ^ q) ^ (2 / (q - 2)) := by
  set A := harmonicSchrodingerEnergy v - lam * harmonicMass v
  set B := ∫ x : E, |v.toFracSobolev.toLp x| ^ q
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq2
  set t : ℝ := (A / B) ^ (1 / (q - 2))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hA hB) _
  have htv_ne : t • v ≠ 0 := smul_ne_zero ht_pos.ne' (fun hv0 ↦ by
    subst hv0
    simp [A, harmonicSchrodingerEnergy_def, harmonicKineticEnergy_zero,
      harmonicPotentialEnergy_zero,
      harmonicMass_zero] at hA)
  have ht_q : (∫ x : E, |(t • v).toFracSobolev.toLp x| ^ q) = t ^ q * B := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul t v.toFracSobolev.toLp] with x hx
    change |(t • v.toFracSobolev).toLp x| ^ q = _
    rw [RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos ht_pos, Real.mul_rpow ht_pos.le (abs_nonneg _)]
  have ht_quad : harmonicSchrodingerEnergy (t • v) - lam * harmonicMass (t • v) = t ^ 2 * A := by
    rw [harmonicSchrodingerEnergy_def, harmonicKineticEnergy_smul, harmonicPotentialEnergy_smul,
      harmonicMass_smul]
    dsimp only [A, harmonicSchrodingerEnergy_def]; ring
  have ht_pow : t ^ (q - 2) = A / B := by
    dsimp only [t]
    rw [← Real.rpow_mul (div_pos hA hB).le, one_div_mul_cancel hqm2.ne', Real.rpow_one]
  have ht_eq : t ^ 2 * A = t ^ q * B := by
    have h1 : t ^ q = t ^ 2 * t ^ (q - 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; congr 1; push_cast; ring
    rw [h1, ht_pow]
    field_simp [hB.ne']
  have hneh : harmonicNehariFunctional q lam (t • v) = 0 := by
    rw [harmonicNehariFunctional_def, ht_quad, ht_q, ht_eq, sub_self]
  have hmin := hu.2.2 (t • v) htv_ne hneh
  have hact : harmonicActionFunctional q lam (t • v) =
      (1 / 2 - 1 / q) * A ^ (q / (q - 2)) / B ^ (2 / (q - 2)) := by
    rw [harmonicActionFunctional_def, ht_quad, ht_q, ← ht_eq]
    have ht2 : t ^ 2 = A ^ (2 / (q - 2)) / B ^ (2 / (q - 2)) := by
      dsimp only [t]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_pos hA hB).le,
        Real.div_rpow hA.le hB.le, show (1 / (q - 2)) * (2 : ℕ) = 2 / (q - 2) by push_cast; ring]
    have hA_comb : A ^ (2 / (q - 2)) * A = A ^ (q / (q - 2)) := by
      calc A ^ (2 / (q - 2)) * A = A ^ (2 / (q - 2)) * A ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = A ^ (q / (q - 2)) := by rw [← Real.rpow_add hA]; congr 1; field_simp [hqm2.ne']; ring
    rw [ht2]
    calc (1 / 2) * (A ^ (2 / (q - 2)) / B ^ (2 / (q - 2)) * A) -
          (1 / q) * (A ^ (2 / (q - 2)) / B ^ (2 / (q - 2)) * A)
        = (1 / 2 - 1 / q) * (A ^ (2 / (q - 2)) * A) / B ^ (2 / (q - 2)) := by ring
      _ = (1 / 2 - 1 / q) * A ^ (q / (q - 2)) / B ^ (2 / (q - 2)) := by rw [hA_comb]
  rwa [hact] at hmin

end DilationAndNehari

/-! ### 2. Existence of Nonnegative Ground States -/

section Existence

private lemma hasDerivAt_abs_rpow_of_one_lt_aux {q : ℝ} (hq1 : 1 < q) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ q) (q * |y| ^ (q - 2) * y) y := by
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
    have hq0 : 0 < q := zero_lt_one.trans hq1
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ |t| ^ (q - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hq1_pos.le
      have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ (q - 1))) :=
        hcont.continuousAt.tendsto
      rw [abs_zero, Real.zero_rpow hq1_pos.ne'] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hta : 0 < |t| := abs_pos.mpr ht
    rw [zero_add, abs_zero, Real.zero_rpow hq0.ne', sub_zero, smul_eq_mul, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.rpow_nonneg hta.le q),
      ← Real.rpow_neg_one, ← Real.rpow_add hta, show -1 + q = q - 1 by ring]
  · rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
    · have h1 : HasDerivAt (fun x : ℝ ↦ (-x) ^ q) (q * (-y) ^ (q - 1) * (-1)) y :=
        (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hy_neg).ne')).comp y (hasDerivAt_neg y)
      have hderiv : q * (-y) ^ (q - 1) * (-1) = q * |y| ^ (q - 2) * y := by
        rw [abs_of_neg hy_neg, show q - 1 = (q - 2) + 1 by ring,
          Real.rpow_add (neg_pos.mpr hy_neg), Real.rpow_one]
        ring
      rw [hderiv] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hy_neg] with x hx
      rw [abs_of_neg hx]
    · have h1 : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * y ^ (q - 1)) y :=
        Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')
      have hderiv : q * y ^ (q - 1) = q * |y| ^ (q - 2) * y := by
        rw [abs_of_pos hy_pos, show q - 1 = (q - 2) + 1 by ring,
          Real.rpow_add hy_pos, Real.rpow_one]
        ring
      rw [hderiv] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hy_pos] with x hx
      rw [abs_of_pos hx]

private lemma abs_add_mul_rpow_sub_one_mul_le_aux {q : ℝ} (hq1 : 1 < q) {a b t : ℝ}
    (ht : |t| ≤ 1) :
    |a + t * b| ^ (q - 1) * |b| ≤ (2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q) := by
  have hq1_nn : 0 ≤ q - 1 := sub_nonneg.mpr hq1.le
  have hsum : |a + t * b| ≤ |a| + |b| := by
    calc |a + t * b| ≤ |a| + |t * b| := abs_add_le a (t * b)
      _ = |a| + |t| * |b| := by rw [abs_mul]
      _ ≤ |a| + 1 * |b| := add_le_add_right (mul_le_mul_of_nonneg_right ht (abs_nonneg b)) _
      _ = |a| + |b| := by rw [one_mul]
  have hab : |a| + |b| ≤ 2 * max |a| |b| := by
    linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  have hmax_nn : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  calc |a + t * b| ^ (q - 1) * |b|
      ≤ (2 * max |a| |b|) ^ (q - 1) * max |a| |b| :=
        mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hsum.trans hab) hq1_nn)
          (le_max_right |a| |b|) (abs_nonneg b) (by positivity)
    _ = (2 : ℝ) ^ (q - 1) * (max |a| |b| ^ (q - 1) * max |a| |b|) := by
        rw [Real.mul_rpow zero_le_two hmax_nn, mul_assoc]
    _ = (2 : ℝ) ^ (q - 1) * max |a| |b| ^ q := by
        congr 1
        by_cases h0 : max |a| |b| = 0
        · rw [h0, mul_zero, Real.zero_rpow (by linarith)]
        · have hpos : 0 < max |a| |b| := lt_of_le_of_ne hmax_nn (Ne.symm h0)
          conv_rhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    _ ≤ (2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total |a| |b| with hle | hle
        · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (abs_nonneg a) q]
        · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (abs_nonneg b) q]

/-- Directional derivative of `t ↦ ∫ |u(x) + t v(x)|^q dx` at `t = 0` on
`HarmonicFracSobolev E hs`. -/
theorem hasDerivAt_integral_abs_rpow_harmonic [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (u v : HarmonicFracSobolev E hs) :
    HasDerivAt (fun t : ℝ ↦ ∫ x : E, |(u + t • v).toFracSobolev.toLp x| ^ q)
      (q * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) 0 := by
  have hq1 : 1 < q := by linarith [hq.1]
  have hq0 : 0 < q := by linarith [hq.1]
  have hu_int := integrable_abs_rpow_of_harmonicSubcritical hs hq.1.le hq.2 u
  have hv_int := integrable_abs_rpow_of_harmonicSubcritical hs hq.1.le hq.2 v
  set F : ℝ → E → ℝ := fun t x ↦ |u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x| ^ q
  set F' : ℝ → E → ℝ := fun t x ↦
    q * |u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x| ^ (q - 2) *
      (u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x) * v.toFracSobolev.toLp x
  set bound : E → ℝ := fun x ↦
    (q * (2 : ℝ) ^ (q - 1)) * (|u.toFracSobolev.toLp x| ^ q + |v.toFracSobolev.toLp x| ^ q)
  have hF_eq : ∀ t : ℝ, (∫ x : E, |(u + t • v).toFracSobolev.toLp x| ^ q) = ∫ x : E, F t x :=
    fun t ↦ integral_congr_ae <| by
      filter_upwards [Lp.coeFn_add u.toFracSobolev.toLp (t • v.toFracSobolev).toLp,
        Lp.coeFn_smul t v.toFracSobolev.toLp] with x hx1 hx2
      change |(u.toFracSobolev + t • v.toFracSobolev).toLp x| ^ q = F t x
      dsimp only [F]
      rw [RealFracSobolev.toLp_add, hx1, Pi.add_apply, RealFracSobolev.toLp_smul, hx2,
        Pi.smul_apply, smul_eq_mul]
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun t ↦
      (((Lp.aestronglyMeasurable u.toFracSobolev.toLp).add
        ((Lp.aestronglyMeasurable v.toFracSobolev.toLp).const_mul t)).norm.aemeasurable.pow_const
        q).aestronglyMeasurable
  have hF_int0 : Integrable (F 0) volume := by simpa [F] using hu_int
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have h0 : F' 0 = fun x : E ↦
        q * |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x *
          v.toFracSobolev.toLp x := by
      ext x; simp [F']
    rw [h0]
    exact ((((aemeasurable_const.mul
      ((Lp.aestronglyMeasurable u.toFracSobolev.toLp).norm.aemeasurable.pow_const (q - 2))).mul
      (Lp.aestronglyMeasurable u.toFracSobolev.toLp).aemeasurable).mul
      (Lp.aestronglyMeasurable v.toFracSobolev.toLp).aemeasurable)).aestronglyMeasurable
  have hbound_int : Integrable bound volume := (hu_int.add hv_int).const_mul _
  have hbound : ∀ᵐ x : E ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x :=
    Filter.Eventually.of_forall fun x t ht ↦ by
      have ht_le : |t| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using ht : |t| < 1).le
      have hfactor : |u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x| ^ (q - 2) *
          |u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x| =
          |u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x| ^ (q - 1) := by
        by_cases h0 : u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x = 0
        · rw [h0, abs_zero, mul_zero, Real.zero_rpow (sub_pos.mpr hq1).ne']
        · rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add (abs_pos.mpr h0), Real.rpow_one]
      have hnorm : ‖F' t x‖ =
          q * (|u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x| ^ (q - 1) *
            |v.toFracSobolev.toLp x|) := by
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hq0,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        calc q * |u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x| ^ (q - 2) *
              |u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x| * |v.toFracSobolev.toLp x|
            = q * ((|u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x| ^ (q - 2) *
                |u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x|) *
                |v.toFracSobolev.toLp x|) := by ring
          _ = _ := by rw [hfactor]
      rw [hnorm]
      calc q * (|u.toFracSobolev.toLp x + t * v.toFracSobolev.toLp x| ^ (q - 1) *
            |v.toFracSobolev.toLp x|)
          ≤ q * ((2 : ℝ) ^ (q - 1) * (|u.toFracSobolev.toLp x| ^ q +
              |v.toFracSobolev.toLp x| ^ q)) :=
            mul_le_mul_of_nonneg_left (abs_add_mul_rpow_sub_one_mul_le_aux hq1 ht_le) hq0.le
        _ = bound x := by dsimp only [bound]; ring
  have hderiv : ∀ᵐ x : E ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ F τ x) (F' t x) t :=
    Filter.Eventually.of_forall fun x t _ ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ u.toFracSobolev.toLp x + τ * v.toFracSobolev.toLp x)
          (v.toFracSobolev.toLp x) t := by
        simpa [one_mul] using
          ((hasDerivAt_id t).mul_const (v.toFracSobolev.toLp x)).const_add (u.toFracSobolev.toLp x)
      simpa only [F, F', Function.comp_def] using
        (hasDerivAt_abs_rpow_of_one_lt_aux hq1 _).comp t hlin
  have hmain :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      hF_meas hF_int0 hF'_meas hbound hbound_int hderiv).2
  have hval : (∫ x : E, F' 0 x) =
      q * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        u.toFracSobolev.toLp x * v.toFracSobolev.toLp x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [F', zero_mul, add_zero]; ring
  rw [hval] at hmain
  exact hmain.congr_of_eventuallyEq (.of_forall hF_eq)

/-- **Existence of nonnegative harmonic ground states** under standard Lean axioms for all
`N ≥ 1`, `0 < s ≤ 1`, `2 < q < 2^*_s`, and `λ < harmonicFirstEigenvalue E hs`. -/
theorem exists_nonneg_harmonicGroundState [Nontrivial E] {s q : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hq : IsHarmonicSobolevSubcritical E s q) {lam : ℝ}
    (hlam : lam < harmonicFirstEigenvalue E hs) :
    ∃ u : HarmonicFracSobolev E hs,
      IsHarmonicGroundState q lam u ∧ ∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := isCoercive_harmonicShiftedFormCLM (E := E) hs hlam
  set B_form := harmonicShiftedFormCLM (E := E) hs lam
  have hq0 : 0 < q := by linarith [hq.1]
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  set S : Set ℝ := {r : ℝ | ∃ v : HarmonicFracSobolev E hs,
    (∫ x : E, |v.toFracSobolev.toLp x| ^ q) = 1 ∧ r = B_form v v}
  obtain ⟨w₀, hw₀_ne, -⟩ := exists_nonzero_harmonicFracSobolev (E := E) hs
  have hw₀_q : 0 < ∫ x : E, |w₀.toFracSobolev.toLp x| ^ q :=
    integral_abs_rpow_pos_of_ne_zero hq hw₀_ne
  have hS_ne : S.Nonempty := by
    let α : ℝ := (∫ x : E, |w₀.toFracSobolev.toLp x| ^ q) ^ (-1 / q)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hw₀_q _
    refine ⟨B_form (α • w₀) (α • w₀), α • w₀, ?_, rfl⟩
    have hsmul : (∫ x : E, |(α • w₀).toFracSobolev.toLp x| ^ q) =
        α ^ q * ∫ x : E, |w₀.toFracSobolev.toLp x| ^ q := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul α w₀.toFracSobolev.toLp] with x hx
      change |(α • w₀.toFracSobolev).toLp x| ^ q = _
      rw [RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos hα_pos, Real.mul_rpow hα_pos.le (abs_nonneg _)]
    rw [hsmul]
    dsimp only [α]
    rw [← Real.rpow_mul hw₀_q.le, show -1 / q * q = -1 by field_simp [hq0.ne'],
      Real.rpow_neg_one, inv_mul_cancel₀ hw₀_q.ne']
  have hS_bdd : BddBelow S := ⟨0, fun r hr ↦ by
    rcases hr with ⟨v, -, rfl⟩
    exact le_trans (by positivity) (hc₀ v)⟩
  set m₀ : ℝ := sInf S
  have hseq : ∀ n : ℕ, ∃ v : HarmonicFracSobolev E hs,
      (∫ x : E, |v.toFracSobolev.toLp x| ^ q) = 1 ∧
        B_form v v < m₀ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : m₀ < m₀ + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right m₀ (by positivity)
    obtain ⟨r, ⟨v, hv1, rfl⟩, hr⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
    exact ⟨v, hv1, hr⟩
  choose v hv_q hv_B using hseq
  have hm₀_nn : 0 ≤ m₀ := le_csInf hS_ne fun r hr ↦ by
    rcases hr with ⟨w, -, rfl⟩; exact le_trans (by positivity) (hc₀ w)
  have hbdd : ∃ M : ℝ, ∀ n, ‖v n‖ ≤ M := by
    refine ⟨Real.sqrt ((m₀ + 2) / c₀), fun n ↦ ?_⟩
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have h1 : c₀ * ‖v n‖ ^ 2 ≤ m₀ + 2 := by
      have hc_v := hc₀ (v n)
      rw [mul_assoc, ← sq] at hc_v
      linarith [hv_B n]
    have hsq : ‖v n‖ ^ 2 ≤ (Real.sqrt ((m₀ + 2) / c₀)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ hc₀_pos, mul_comm]
      exact h1
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  obtain ⟨v₀, ψ, hψ, hw⟩ := InhomogFracSobolev.exists_weak_tendsto_subseq hbdd
  have hq_lim := tendsto_integral_abs_rpow_of_weak hs hq.1.le hq.2 hw
  have hv₀_q : (∫ x : E, |v₀.toFracSobolev.toLp x| ^ q) = 1 :=
    tendsto_nhds_unique hq_lim (tendsto_const_nhds.congr fun k ↦ (hv_q (ψ k)).symm)
  have hB_lsc : B_form v₀ v₀ ≤ m₀ := by
    have hB_lim : Tendsto (fun k ↦ B_form (v (ψ k)) (v (ψ k))) atTop (𝓝 m₀) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun k ↦ csInf_le hS_bdd ⟨v (ψ k), hv_q (ψ k), rfl⟩) fun k ↦ (hv_B (ψ k)).le
      simpa using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop)
    have hB_inner : Tendsto (fun k ↦ B_form v₀ (v (ψ k))) atTop (𝓝 (B_form v₀ v₀)) := by
      rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw
      exact hw (B_form v₀)
    have hpos_diff : ∀ k, 0 ≤ B_form (v (ψ k) - v₀) (v (ψ k) - v₀) := fun k ↦
      le_trans (by positivity) (hc₀ (v (ψ k) - v₀))
    have hsub_eq : ∀ k, B_form (v (ψ k) - v₀) (v (ψ k) - v₀) =
        B_form (v (ψ k)) (v (ψ k)) - 2 * B_form v₀ (v (ψ k)) + B_form v₀ v₀ := fun k ↦ by
      simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
      linarith [harmonicShiftedFormCLM_symm hs lam (v (ψ k)) v₀]
    have hle_seq : ∀ k, 2 * B_form v₀ (v (ψ k)) - B_form v₀ v₀ ≤ B_form (v (ψ k)) (v (ψ k)) :=
      fun k ↦ by linarith [hpos_diff k, hsub_eq k]
    exact le_of_tendsto_of_tendsto
      (by simpa [two_mul] using (hB_inner.const_mul 2).sub_const (B_form v₀ v₀))
      hB_lim (.of_forall hle_seq)
  let v₁ : HarmonicFracSobolev E hs := harmonicAbs hs₁ v₀
  have hv₁_q : (∫ x : E, |v₁.toFracSobolev.toLp x| ^ q) = 1 := by
    rw [← hv₀_q]
    refine integral_congr_ae ?_
    filter_upwards [harmonicAbs_toLp_ae hs₁ v₀] with x hx
    rw [hx, abs_abs]
  have hv₁_B_le : B_form v₁ v₁ ≤ B_form v₀ v₀ := by
    rw [harmonicShiftedFormCLM_self, harmonicShiftedFormCLM_self, harmonicSchrodingerEnergy_def,
      harmonicSchrodingerEnergy_def, harmonicPotentialEnergy_abs, harmonicMass_abs]
    linarith [harmonicKineticEnergy_abs_le hs₁ v₀]
  have hv₁_B : B_form v₁ v₁ = m₀ :=
    le_antisymm (hv₁_B_le.trans hB_lsc) (csInf_le hS_bdd ⟨v₁, hv₁_q, rfl⟩)
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
    rw [h0, InhomogFracSobolev.toFracSobolev_zero, RealFracSobolev.toLp_zero] at hv₁_q
    have hz : (∫ x : E, |(0 : Lp ℝ 2 (volume : Measure E)) x| ^ q) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero E ℝ)
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx
      rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hq0.ne']
    linarith
  have hm₀_pos : 0 < m₀ := by
    rw [← hv₁_B]
    have hc_v₁ := hc₀ v₁
    rw [mul_assoc, ← sq] at hc_v₁
    exact lt_of_lt_of_le (mul_pos hc₀_pos (sq_pos_of_pos (norm_pos_iff.mpr hv₁_ne))) hc_v₁
  have hel : ∀ φ : HarmonicFracSobolev E hs,
      B_form v₁ φ = m₀ * ∫ x : E, |v₁.toFracSobolev.toLp x| ^ (q - 2) *
        v₁.toFracSobolev.toLp x * φ.toFracSobolev.toLp x := fun φ ↦ by
    set g : ℝ → ℝ := fun t ↦ ∫ x : E, |(v₁ + t • φ).toFracSobolev.toLp x| ^ q
    have hg0 : g 0 = 1 := by simpa [g] using hv₁_q
    have hg_deriv : HasDerivAt g
        (q * ∫ x : E, |v₁.toFracSobolev.toLp x| ^ (q - 2) *
          v₁.toFracSobolev.toLp x * φ.toFracSobolev.toLp x) 0 :=
      hasDerivAt_integral_abs_rpow_harmonic hq v₁ φ
    set num : ℝ → ℝ := fun t ↦ B_form v₁ v₁ + 2 * t * B_form v₁ φ + t ^ 2 * B_form φ φ
    have hnum_eq : ∀ t : ℝ, num t = B_form (v₁ + t • φ) (v₁ + t • φ) := fun t ↦ by
      simp only [num, map_add, map_smul, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [harmonicShiftedFormCLM_symm hs lam φ v₁]; ring
    have hnum_deriv : HasDerivAt num (2 * B_form v₁ φ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ B_form v₁ v₁ + 2 * t * B_form v₁ φ)
          (2 * B_form v₁ φ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (B_form v₁ φ)).const_add
          (B_form v₁ v₁)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * B_form φ φ) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (B_form φ φ))
      exact (h1.add h2).congr_deriv (add_zero _)
    have hg_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t :=
      hg_deriv.continuousAt.tendsto.eventually (hg0 ▸ lt_mem_nhds zero_lt_one)
    set R : ℝ → ℝ := fun t ↦ num t / (g t) ^ (2 / q)
    have hR_min : IsLocalMin R 0 := by
      filter_upwards [hg_pos] with t ht
      have hgt_ne : g t ≠ 0 := ht.ne'
      let α : ℝ := (g t) ^ (-1 / q)
      have hα_pos : 0 < α := Real.rpow_pos_of_pos ht _
      have hnorm1 : (∫ x : E, |(α • (v₁ + t • φ)).toFracSobolev.toLp x| ^ q) = 1 := by
        have hsmul : (∫ x : E, |(α • (v₁ + t • φ)).toFracSobolev.toLp x| ^ q) = α ^ q * g t := by
          dsimp only [g]
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul α (v₁ + t • φ).toFracSobolev.toLp] with x hx
          change |(α • (v₁ + t • φ).toFracSobolev).toLp x| ^ q = _
          rw [RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul, abs_mul,
            abs_of_pos hα_pos, Real.mul_rpow hα_pos.le (abs_nonneg _)]
        rw [hsmul]
        dsimp only [α]
        rw [← Real.rpow_mul ht.le, show -1 / q * q = -1 by field_simp [hq0.ne'],
          Real.rpow_neg_one, inv_mul_cancel₀ hgt_ne]
      have hle_m₀ : m₀ ≤ α ^ 2 * num t := by
        have h := csInf_le hS_bdd ⟨α • (v₁ + t • φ), hnorm1, rfl⟩
        simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← hnum_eq] at h
        linarith
      have hα2 : α ^ 2 * num t = R t := by
        dsimp only [α, R]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le,
          show -1 / q * (2 : ℕ) = -(2 / q) by push_cast; ring, Real.rpow_neg ht.le,
          inv_mul_eq_div]
      have hR0 : R 0 = m₀ := by
        dsimp only [R, num]
        rw [hg0, Real.one_rpow, div_one]
        linarith [hv₁_B]
      linarith
    have hpow_deriv : HasDerivAt (fun t ↦ (g t) ^ (2 / q))
        (2 * ∫ x : E, |v₁.toFracSobolev.toLp x| ^ (q - 2) *
          v₁.toFracSobolev.toLp x * φ.toFracSobolev.toLp x) 0 := by
      have hc := (Real.hasDerivAt_rpow_const (p := 2 / q) (Or.inl (by rw [hg0]; exact one_ne_zero))
        ).comp (0 : ℝ) hg_deriv
      rw [hg0, Real.one_rpow, mul_one] at hc
      refine hc.congr_deriv ?_
      field_simp [hq0.ne']
    have hR_deriv : HasDerivAt R
        (2 * B_form v₁ φ - m₀ * (2 * ∫ x : E, |v₁.toFracSobolev.toLp x| ^ (q - 2) *
          v₁.toFracSobolev.toLp x * φ.toFracSobolev.toLp x)) 0 := by
      have hdiv := hnum_deriv.div hpow_deriv (by rw [hg0, Real.one_rpow]; exact one_ne_zero)
      refine hdiv.congr_deriv ?_
      have hnum0 : num 0 = m₀ := by dsimp only [num]; linarith [hv₁_B]
      rw [hg0, Real.one_rpow, hnum0]; ring
    have hz := hR_min.hasDerivAt_eq_zero hR_deriv
    linarith
  set κ : ℝ := m₀ ^ (1 / (q - 2))
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos hm₀_pos _
  let u : HarmonicFracSobolev E hs := κ • v₁
  have hu_ne : u ≠ 0 := smul_ne_zero hκ_pos.ne' hv₁_ne
  have hu_nn : ∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x := by
    filter_upwards [Lp.coeFn_smul κ v₁.toFracSobolev.toLp, harmonicAbs_nonneg_ae hs₁ v₀]
      with x hx hnn
    change 0 ≤ (κ • v₁.toFracSobolev).toLp x
    rw [RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hκ_pos.le hnn
  have hκ_pow : κ ^ (q - 2) = m₀ := by
    dsimp only [κ]
    rw [← Real.rpow_mul hm₀_pos.le, one_div_mul_cancel hqm2.ne', Real.rpow_one]
  have hu_weak : IsHarmonicWeakSolution q lam u := fun φ ↦ by
    have h1 : B_form u φ = κ * (m₀ * ∫ x : E, |v₁.toFracSobolev.toLp x| ^ (q - 2) *
        v₁.toFracSobolev.toLp x * φ.toFracSobolev.toLp x) := by
      dsimp only [u]
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hel φ]
    rw [← harmonicShiftedFormCLM_apply hs lam u φ, h1, ← hκ_pow]
    have hmul : κ * (κ ^ (q - 2) * ∫ x : E, |v₁.toFracSobolev.toLp x| ^ (q - 2) *
        v₁.toFracSobolev.toLp x * φ.toFracSobolev.toLp x) =
        ∫ x : E, (κ ^ (q - 2) * κ) * (|v₁.toFracSobolev.toLp x| ^ (q - 2) *
          v₁.toFracSobolev.toLp x * φ.toFracSobolev.toLp x) := by
      rw [integral_const_mul]; ring
    rw [hmul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul κ v₁.toFracSobolev.toLp] with x hx
    change _ = |(κ • v₁.toFracSobolev).toLp x| ^ (q - 2) *
      (κ • v₁.toFracSobolev).toLp x * φ.toFracSobolev.toLp x
    rw [RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos hκ_pos, Real.mul_rpow hκ_pos.le (abs_nonneg _)]
    ring
  refine ⟨u, ⟨hu_ne, hu_weak, fun w hw_ne hw_neh ↦ ?_⟩, hu_nn⟩
  have hw_B_eq_q : B_form w w = ∫ x : E, |w.toFracSobolev.toLp x| ^ q := by
    rw [harmonicShiftedFormCLM_self]
    rw [harmonicNehariFunctional_def] at hw_neh
    linarith
  have hw_q_pos : 0 < ∫ x : E, |w.toFracSobolev.toLp x| ^ q :=
    integral_abs_rpow_pos_of_ne_zero hq hw_ne
  let β : ℝ := (∫ x : E, |w.toFracSobolev.toLp x| ^ q) ^ (-1 / q)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hw_q_pos _
  have hβw_q : (∫ x : E, |(β • w).toFracSobolev.toLp x| ^ q) = 1 := by
    have hsmul : (∫ x : E, |(β • w).toFracSobolev.toLp x| ^ q) =
        β ^ q * ∫ x : E, |w.toFracSobolev.toLp x| ^ q := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul β w.toFracSobolev.toLp] with x hx
      change |(β • w.toFracSobolev).toLp x| ^ q = _
      rw [RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos hβ_pos, Real.mul_rpow hβ_pos.le (abs_nonneg _)]
    rw [hsmul]
    dsimp only [β]
    rw [← Real.rpow_mul hw_q_pos.le, show -1 / q * q = -1 by field_simp [hq0.ne'],
      Real.rpow_neg_one, inv_mul_cancel₀ hw_q_pos.ne']
  have hm₀_le : m₀ ≤ B_form (β • w) (β • w) := csInf_le hS_bdd ⟨β • w, hβw_q, rfl⟩
  have hβ_B : B_form (β • w) (β • w) = (B_form w w) ^ ((q - 2) / q) := by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    dsimp only [β]
    rw [← sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hw_q_pos.le, ← hw_B_eq_q]
    calc (B_form w w) ^ (-1 / q * (2 : ℕ)) * B_form w w
        = (B_form w w) ^ (-1 / q * (2 : ℕ)) * (B_form w w) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (B_form w w) ^ ((q - 2) / q) := by
          rw [← Real.rpow_add (hw_B_eq_q ▸ hw_q_pos)]
          congr 1; push_cast; field_simp [hq0.ne']; ring
  rw [hβ_B] at hm₀_le
  have hm₀_rpow : m₀ ^ (q / (q - 2)) ≤ B_form w w := by
    have h := Real.rpow_le_rpow hm₀_pos.le hm₀_le (div_nonneg hq0.le hqm2.le)
    rwa [← Real.rpow_mul (hw_B_eq_q ▸ hw_q_pos).le,
      show (q - 2) / q * (q / (q - 2)) = 1 by field_simp [hq0.ne', hqm2.ne'],
      Real.rpow_one] at h
  have hu_B : B_form u u = m₀ ^ (q / (q - 2)) := by
    dsimp only [u]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hv₁_B]
    dsimp only [κ]
    rw [← mul_assoc, ← sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hm₀_pos.le]
    conv_lhs => rw [show m₀ ^ (1 / (q - 2) * (2 : ℕ)) * m₀ =
      m₀ ^ (1 / (q - 2) * (2 : ℕ)) * m₀ ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hm₀_pos]
    congr 1; push_cast; field_simp [hqm2.ne']; ring
  have hu_neh := isHarmonicWeakSolution_implies_nehari (by linarith [hq.1]) hu_weak
  have hu_act : harmonicActionFunctional q lam u = (1 / 2 - 1 / q) * B_form u u := by
    rw [harmonicActionFunctional_def, ← harmonicShiftedFormCLM_self]
    have h1 : (∫ x : E, |u.toFracSobolev.toLp x| ^ q) = B_form u u := by
      rw [harmonicNehariFunctional_def, ← harmonicShiftedFormCLM_self] at hu_neh; linarith
    rw [h1]; ring
  have hw_act : harmonicActionFunctional q lam w = (1 / 2 - 1 / q) * B_form w w := by
    rw [harmonicActionFunctional_def, ← harmonicShiftedFormCLM_self, ← hw_B_eq_q]; ring
  rw [hu_act, hw_act, hu_B]
  have hcoef : 0 < 1 / 2 - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hq.1)
  exact mul_le_mul_of_nonneg_left hm₀_rpow hcoef.le

end Existence

/-! ### 3. Unconditional Ground-State Pohožaev Identity, Morse Index `1`, and Sharpness -/

section PohozaevMorseAndSharpness

/-- **Ground-state Pohožaev identity under standard Lean axioms**: every ground state
`u ∈ HarmonicFracSobolev E hs` satisfies `HarmonicPohozaevIdentity q lam u` unconditionally, via
stationarity of the Nehari fiber projection along spatial dilations `r ↦ harmonicDilate r u` at
`r = 1`. -/
theorem pohozaev_of_isHarmonicGroundState [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs}
    (hu : IsHarmonicGroundState q lam u) :
    HarmonicPohozaevIdentity q lam u := by
  let N : ℝ := (Module.finrank ℝ E : ℝ)
  set K := harmonicKineticEnergy u
  set P := harmonicPotentialEnergy u
  set M := harmonicMass u
  set Q := ∫ x : E, |u.toFracSobolev.toLp x| ^ q
  have hQ_pos : 0 < Q := integral_abs_rpow_pos_of_ne_zero hq hu.1
  have hneh := isHarmonicWeakSolution_implies_nehari (by linarith [hq.1]) hu.2.1
  have hKP_eq : K + P - lam * M = Q := by
    rw [harmonicNehariFunctional_def, harmonicSchrodingerEnergy_def] at hneh
    linarith
  have hq0 : 0 < q := by linarith [hq.1]
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  set A : ℝ → ℝ := fun r ↦ r ^ (2 * s - N) * K + r ^ (-N - 2) * P - lam * (r ^ (-N) * M)
  set B : ℝ → ℝ := fun r ↦ r ^ (-N) * Q
  have hA1 : A 1 = Q := by simp [A, hKP_eq]
  have hB1 : B 1 = Q := by simp [B]
  have hA_deriv : HasDerivAt A
      ((2 * s - N) * K + (-N - 2) * P - lam * (-N * M)) 1 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ (2 * s - N) * K) ((2 * s - N) * K) 1 := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).mul_const K
    have h2 : HasDerivAt (fun r : ℝ ↦ r ^ (-N - 2) * P) ((-N - 2) * P) 1 := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).mul_const P
    have h3 : HasDerivAt (fun r : ℝ ↦ lam * (r ^ (-N) * M)) (lam * (-N * M)) 1 := by
      simpa [mul_assoc] using
        ((Real.hasDerivAt_rpow_const (p := -N) (Or.inl one_ne_zero)).mul_const M).const_mul lam
    exact (h1.add h2).sub h3
  have hB_deriv : HasDerivAt B (-N * Q) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := -N) (Or.inl one_ne_zero)).mul_const Q
  have hA_pos : ∀ᶠ r in 𝓝 (1 : ℝ), 0 < A r :=
    hA_deriv.continuousAt.tendsto.eventually (hA1 ▸ lt_mem_nhds hQ_pos)
  have hr_pos : ∀ᶠ r in 𝓝 (1 : ℝ), 0 < r := lt_mem_nhds zero_lt_one
  set G : ℝ → ℝ := fun r ↦ (1 / 2 - 1 / q) * A r ^ (q / (q - 2)) / B r ^ (2 / (q - 2))
  have hG1 : G 1 = harmonicActionFunctional q lam u := by
    dsimp only [G]
    rw [hA1, hB1, mul_div_assoc, ← Real.rpow_sub hQ_pos, show q / (q - 2) - 2 / (q - 2) = 1 by
      rw [← sub_div, div_self hqm2.ne'], Real.rpow_one, harmonicActionFunctional_def,
      harmonicSchrodingerEnergy_def]
    dsimp only [K, P, M, Q]
    linarith [hKP_eq]
  have hG_min : IsLocalMin G 1 := by
    filter_upwards [hr_pos, hA_pos] with r hr hAr
    rw [hG1]
    have hA_dil : harmonicSchrodingerEnergy (harmonicDilate hr u) -
        lam * harmonicMass (harmonicDilate hr u) = A r := by
      rw [harmonicSchrodingerEnergy_def, harmonicKineticEnergy_dilate hr u,
        harmonicPotentialEnergy_dilate hr u, harmonicMass_dilate hr u]
    have hB_dil : (∫ x : E, |(harmonicDilate hr u).toFracSobolev.toLp x| ^ q) = B r :=
      integral_abs_rpow_harmonicDilate hr u
    have hBr_pos : 0 < B r := mul_pos (Real.rpow_pos_of_pos hr _) hQ_pos
    have hle := harmonicActionFunctional_le_nehari_quotient hq.1 hu (harmonicDilate hr u)
      (hA_dil ▸ hAr) (hB_dil ▸ hBr_pos)
    rwa [hA_dil, hB_dil] at hle
  set p1 := q / (q - 2)
  set p2 := 2 / (q - 2)
  set dA := (2 * s - N) * K + (-N - 2) * P - lam * (-N * M)
  set dB := -N * Q
  have hd_num : HasDerivAt (fun r ↦ A r ^ p1) (p1 * Q ^ (p1 - 1) * dA) 1 := by
    have hc := (Real.hasDerivAt_rpow_const (p := p1) (Or.inl (hA1 ▸ hQ_pos.ne'))).comp 1 hA_deriv
    exact (hc.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by rw [hA1])
  have hd_den : HasDerivAt (fun r ↦ B r ^ p2) (p2 * Q ^ (p2 - 1) * dB) 1 := by
    have hc := (Real.hasDerivAt_rpow_const (p := p2) (Or.inl (hB1 ▸ hQ_pos.ne'))).comp 1 hB_deriv
    exact (hc.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by rw [hB1])
  have hB1_pow_ne : B 1 ^ p2 ≠ 0 := (Real.rpow_pos_of_pos (hB1 ▸ hQ_pos) _).ne'
  have hd_quot := hd_num.div hd_den hB1_pow_ne
  have hd_G : HasDerivAt G
      ((1 / 2 - 1 / q) * ((p1 * Q ^ (p1 - 1) * dA * B 1 ^ p2 -
        A 1 ^ p1 * (p2 * Q ^ (p2 - 1) * dB)) / (B 1 ^ p2) ^ 2)) 1 := by
    simpa [G, mul_div_assoc] using hd_quot.const_mul (1 / 2 - 1 / q)
  have hz := hG_min.hasDerivAt_eq_zero hd_G
  have hcoef_ne : (1 / 2 - 1 / q : ℝ) ≠ 0 :=
    (sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hq.1)).ne'
  have hz1 : p1 * Q ^ (p1 - 1) * dA * Q ^ p2 - Q ^ p1 * (p2 * Q ^ (p2 - 1) * dB) = 0 := by
    rw [hA1, hB1] at hz
    have hden_ne : (Q ^ p2) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.rpow_pos_of_pos hQ_pos _).ne'
    have h0 := (mul_eq_zero.mp hz).resolve_left hcoef_ne
    exact (div_eq_zero_iff.mp h0).resolve_right hden_ne
  have hp_exp1 : Q ^ (p1 - 1) * Q ^ p2 = Q ^ (p1 + p2 - 1) := by
    rw [← Real.rpow_add hQ_pos]; congr 1; ring
  have hp_exp2 : Q ^ p1 * Q ^ (p2 - 1) = Q ^ (p1 + p2 - 1) := by
    rw [← Real.rpow_add hQ_pos]; congr 1; ring
  have hQpow_ne : Q ^ (p1 + p2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hQ_pos _).ne'
  have hz2 : p1 * dA - p2 * dB = 0 := by
    have hfactor : p1 * Q ^ (p1 - 1) * dA * Q ^ p2 - Q ^ p1 * (p2 * Q ^ (p2 - 1) * dB) =
        Q ^ (p1 + p2 - 1) * (p1 * dA - p2 * dB) := by
      calc p1 * Q ^ (p1 - 1) * dA * Q ^ p2 - Q ^ p1 * (p2 * Q ^ (p2 - 1) * dB)
          = p1 * dA * (Q ^ (p1 - 1) * Q ^ p2) - p2 * dB * (Q ^ p1 * Q ^ (p2 - 1)) := by ring
        _ = Q ^ (p1 + p2 - 1) * (p1 * dA - p2 * dB) := by rw [hp_exp1, hp_exp2]; ring
    rw [hfactor] at hz1
    exact (mul_eq_zero.mp hz1).resolve_left hQpow_ne
  have hz3 : q * dA = 2 * dB := by
    dsimp only [p1, p2] at hz2
    field_simp [hqm2.ne'] at hz2
    linarith
  dsimp only [dA, dB] at hz3
  rw [HarmonicPohozaevIdentity_def]
  change (N - 2 * s) * K + (N + 2) * P - lam * N * M = (2 * N / q) * Q
  have hz4 : q * ((N - 2 * s) * K + (N + 2) * P - lam * N * M) = 2 * N * Q := by linarith
  field_simp [hq0.ne']
  linarith

private lemma tendsto_second_diff_abs_rpow [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (u v : HarmonicFracSobolev E hs)
    (horth : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
      u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) = 0) :
    Tendsto (fun t : ℝ ↦
        ((∫ x : E, |(u + t • v).toFracSobolev.toLp x| ^ q) -
          ∫ x : E, |u.toFracSobolev.toLp x| ^ q) / t ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((q * (q - 1) / 2) *
        ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2)) := by
  have hq1 : 1 < q := by linarith [hq.1]
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  set a : E → ℝ := ⇑u.toFracSobolev.toLp
  set b : E → ℝ := ⇑v.toFracSobolev.toLp
  set G : ℝ → E → ℝ := fun t x ↦
    (|a x + t * b x| ^ q - |a x| ^ q - q * t * |a x| ^ (q - 2) * a x * b x) / t ^ 2
  set G0 : E → ℝ := fun x ↦ (q * (q - 1) / 2) * |a x| ^ (q - 2) * (b x) ^ 2
  have hlin_int : Integrable (fun x : E ↦ |a x| ^ (q - 2) * a x * b x) volume :=
    integrable_rpow_sub_two_mul_mul hq u u v
  have hu_int := integrable_abs_rpow_of_harmonicSubcritical hs hq.1.le hq.2 u
  have hv_int := integrable_abs_rpow_of_harmonicSubcritical hs hq.1.le hq.2 v
  have hG_eq : ∀ t : ℝ, t ≠ 0 →
      ((∫ x : E, |(u + t • v).toFracSobolev.toLp x| ^ q) - ∫ x : E, |a x| ^ q) / t ^ 2 =
        ∫ x : E, G t x := fun t ht ↦ by
    have h1 : (∫ x : E, |(u + t • v).toFracSobolev.toLp x| ^ q) =
        ∫ x : E, |a x + t * b x| ^ q := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add u.toFracSobolev.toLp (t • v.toFracSobolev).toLp,
        Lp.coeFn_smul t v.toFracSobolev.toLp] with x hx1 hx2
      change |(u.toFracSobolev + t • v.toFracSobolev).toLp x| ^ q = _
      rw [RealFracSobolev.toLp_add, hx1, Pi.add_apply, RealFracSobolev.toLp_smul, hx2,
        Pi.smul_apply, smul_eq_mul]
    have h1_int : Integrable (fun x : E ↦ |a x + t * b x| ^ q) volume :=
      (integrable_abs_rpow_of_harmonicSubcritical hs hq.1.le hq.2 (u + t • v)).congr <| by
        filter_upwards [Lp.coeFn_add u.toFracSobolev.toLp (t • v.toFracSobolev).toLp,
          Lp.coeFn_smul t v.toFracSobolev.toLp] with x hx1 hx2
        change |(u.toFracSobolev + t • v.toFracSobolev).toLp x| ^ q = _
        rw [RealFracSobolev.toLp_add, hx1, Pi.add_apply, RealFracSobolev.toLp_smul, hx2,
          Pi.smul_apply, smul_eq_mul]
    have hlin0 : (∫ x : E, q * t * (|a x| ^ (q - 2) * a x * b x)) = 0 := by
      rw [integral_const_mul, horth, mul_zero]
    have hsub_int : Integrable (fun x : E ↦ |a x + t * b x| ^ q - |a x| ^ q) volume :=
      h1_int.sub hu_int
    have hlin_t : Integrable (fun x : E ↦ q * t * (|a x| ^ (q - 2) * a x * b x)) volume :=
      hlin_int.const_mul (q * t)
    rw [h1, ← sub_zero (_ - _), ← hlin0, ← integral_sub h1_int hu_int,
      ← integral_sub hsub_int hlin_t, ← integral_div]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [G]; ring
  have hpt_bound_and_lim : ∀ x : E,
      (∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
        ‖G t x‖ ≤ ((q * (q - 1) / 2) * (2 : ℝ) ^ (q - 2)) *
          (|a x| ^ (q - 2) * (b x) ^ 2 + |b x| ^ q)) ∧
      Tendsto (fun t : ℝ ↦ G t x) (𝓝[≠] 0) (𝓝 (G0 x)) := fun x ↦ by
    set h : ℝ → ℝ := fun r ↦ |r| ^ q
    set h' : ℝ → ℝ := fun r ↦ q * |r| ^ (q - 2) * r
    have hh : ∀ r, HasDerivAt h (h' r) r := hasDerivAt_abs_rpow_of_one_lt_aux hq1
    have hh' : ∀ r, HasDerivAt h' (q * (q - 1) * |r| ^ (q - 2)) r := fun r ↦ by
      by_cases hr0 : r = 0
      · subst hr0
        rw [abs_zero, Real.zero_rpow hqm2.ne', mul_zero]
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hlim : Tendsto (fun t : ℝ ↦ q * |t| ^ (q - 2)) (𝓝[≠] 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ ↦ q * |t| ^ (q - 2)) :=
            continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hqm2.le)
          have h0 := hc.tendsto 0
          rw [abs_zero, Real.zero_rpow hqm2.ne', mul_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        dsimp only [h']
        rw [zero_add, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_mul, abs_mul, abs_of_pos (by linarith : 0 < q),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
          mul_left_comm |t|⁻¹, inv_mul_cancel₀ (abs_pos.mpr ht).ne', mul_one]
      · rcases lt_or_gt_of_ne hr0 with hneg | hpos
        · have hc := ((Real.hasDerivAt_rpow_const (p := q - 1)
              (Or.inl (neg_pos.mpr hneg).ne')).comp r (hasDerivAt_neg r)).const_mul (-q)
          refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
          · filter_upwards [gt_mem_nhds hneg] with s hs
            dsimp only [h', Function.comp_apply]
            rw [abs_of_neg hs, show q - 1 = (q - 2) + 1 by ring,
              Real.rpow_add (neg_pos.mpr hs), Real.rpow_one]; ring
          · rw [show q - 1 - 1 = q - 2 by ring, abs_of_neg hneg]; ring
        · have hc := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hpos.ne')).const_mul q
          refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
          · filter_upwards [lt_mem_nhds hpos] with s hs
            dsimp only [h']
            rw [abs_of_pos hs, show q - 1 = (q - 2) + 1 by ring,
              Real.rpow_add hs, Real.rpow_one]; ring
          · rw [show q - 1 - 1 = q - 2 by ring, abs_of_pos hpos]; ring
    have hmvt : ∀ t : ℝ, t ≠ 0 → ∃ c : ℝ, |c| ≤ |t| ∧
        G t x = (q * (q - 1) / 2) * |a x + c * b x| ^ (q - 2) * (b x) ^ 2 := fun t ht ↦ by
      by_cases hb0 : b x = 0
      · refine ⟨0, by simp, ?_⟩
        dsimp only [G]; simp [hb0]
      · set φ : ℝ → ℝ := fun τ ↦ h (a x + τ * b x) - h (a x) - τ * b x * h' (a x)
        set φ' : ℝ → ℝ := fun τ ↦ b x * (h' (a x + τ * b x) - h' (a x))
        have hφ0 : φ 0 = 0 := by simp [φ]
        have hφ'0 : φ' 0 = 0 := by simp [φ']
        have hφ_d : ∀ τ, HasDerivAt φ (φ' τ) τ := fun τ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ a x + s * b x) (b x) τ := by
            have hd := ((hasDerivAt_id τ).mul_const (b x)).const_add (a x)
            exact hd.congr_deriv (one_mul _)
          have h1 := (hh (a x + τ * b x)).comp τ hlin
          have h2 : HasDerivAt (fun s : ℝ ↦ s * b x * h' (a x)) (b x * h' (a x)) τ := by
            have hd := (hasDerivAt_id τ).mul_const (b x * h' (a x))
            exact (hd.congr_of_eventuallyEq
              (.of_forall fun s ↦ by dsimp only [id]; ring)).congr_deriv (one_mul _)
          exact (((h1.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).sub_const
            (h (a x))).sub h2).congr_deriv (by dsimp only [φ']; ring)
        have hφ'_d : ∀ τ,
            HasDerivAt φ' (q * (q - 1) * |a x + τ * b x| ^ (q - 2) * (b x) ^ 2) τ :=
          fun τ ↦ by
            have hlin : HasDerivAt (fun s : ℝ ↦ a x + s * b x) (b x) τ := by
              have hd := ((hasDerivAt_id τ).mul_const (b x)).const_add (a x)
              exact hd.congr_deriv (one_mul _)
            have h1 := (hh' (a x + τ * b x)).comp τ hlin
            exact (((h1.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).sub_const
              (h' (a x))).const_mul (b x)).congr_deriv (by ring)
        rcases lt_or_gt_of_ne ht with hneg | hpos
        · obtain ⟨ξ, hξ, hcauchy⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ'
            hneg (fun τ _ ↦ (hφ_d τ).continuousAt.continuousWithinAt)
            (fun τ _ ↦ hφ_d τ) (fun τ ↦ τ ^ 2) (fun τ ↦ 2 * τ)
            (continuous_pow 2).continuousOn (fun τ _ ↦ by simpa using hasDerivAt_pow 2 τ)
          rw [hφ0, zero_pow two_ne_zero, zero_sub, zero_sub] at hcauchy
          obtain ⟨c, hc_mem, hmvt2⟩ := exists_hasDerivAt_eq_slope φ'
            (fun τ ↦ q * (q - 1) * |a x + τ * b x| ^ (q - 2) * (b x) ^ 2) hξ.2
            (fun τ _ ↦ (hφ'_d τ).continuousAt.continuousWithinAt) (fun τ _ ↦ hφ'_d τ)
          rw [hφ'0, zero_sub, zero_sub, neg_div_neg_eq] at hmvt2
          refine ⟨c, ?_, ?_⟩
          · rw [abs_of_neg hc_mem.2, abs_of_neg hneg]; linarith [hc_mem.1, hξ.1]
          · have hG_φ : G t x = φ t / t ^ 2 := by dsimp only [G, φ, h, h']; ring
            have hξ_ne : ξ ≠ 0 := hξ.2.ne
            have hmvt2' : φ' ξ = ξ * (q * (q - 1) * |a x + c * b x| ^ (q - 2) * (b x) ^ 2) := by
              field_simp [hξ_ne] at hmvt2; linarith
            rw [hG_φ, div_eq_iff (sq_pos_of_ne_zero ht).ne']
            rw [hmvt2'] at hcauchy
            have hstep : 2 * ξ * (φ t -
                (q * (q - 1) / 2) * |a x + c * b x| ^ (q - 2) * (b x) ^ 2 * t ^ 2) = 0 := by
              linear_combination hcauchy
            exact sub_eq_zero.mp
              ((mul_eq_zero.mp hstep).resolve_left (mul_ne_zero two_ne_zero hξ_ne))
        · obtain ⟨ξ, hξ, hcauchy⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ'
            hpos (fun τ _ ↦ (hφ_d τ).continuousAt.continuousWithinAt)
            (fun τ _ ↦ hφ_d τ) (fun τ ↦ τ ^ 2) (fun τ ↦ 2 * τ)
            (continuous_pow 2).continuousOn (fun τ _ ↦ by simpa using hasDerivAt_pow 2 τ)
          rw [hφ0, zero_pow two_ne_zero, sub_zero, sub_zero] at hcauchy
          obtain ⟨c, hc_mem, hmvt2⟩ := exists_hasDerivAt_eq_slope φ'
            (fun τ ↦ q * (q - 1) * |a x + τ * b x| ^ (q - 2) * (b x) ^ 2) hξ.1
            (fun τ _ ↦ (hφ'_d τ).continuousAt.continuousWithinAt) (fun τ _ ↦ hφ'_d τ)
          rw [hφ'0, sub_zero, sub_zero] at hmvt2
          refine ⟨c, ?_, ?_⟩
          · rw [abs_of_pos hc_mem.1, abs_of_pos hpos]; linarith [hc_mem.2, hξ.2]
          · have hG_φ : G t x = φ t / t ^ 2 := by dsimp only [G, φ, h, h']; ring
            have hξ_ne : ξ ≠ 0 := hξ.1.ne'
            have hmvt2' : φ' ξ = ξ * (q * (q - 1) * |a x + c * b x| ^ (q - 2) * (b x) ^ 2) := by
              field_simp [hξ_ne] at hmvt2; linarith
            rw [hG_φ, div_eq_iff (sq_pos_of_ne_zero ht).ne']
            rw [hmvt2'] at hcauchy
            have hstep : 2 * ξ * (φ t -
                (q * (q - 1) / 2) * |a x + c * b x| ^ (q - 2) * (b x) ^ 2 * t ^ 2) = 0 := by
              linear_combination -hcauchy
            exact sub_eq_zero.mp
              ((mul_eq_zero.mp hstep).resolve_left (mul_ne_zero two_ne_zero hξ_ne))
    refine ⟨fun t ht ht1 ↦ ?_, ?_⟩
    · obtain ⟨c, hc, hGc⟩ := hmvt t ht
      have hc1 : |c| ≤ 1 := hc.trans ht1
      have htri : |a x + c * b x| ≤ 2 * max |a x| |b x| := by
        have h1 : |a x + c * b x| ≤ |a x| + |c| * |b x| := by
          simpa [abs_mul] using abs_add_le (a x) (c * b x)
        have h2 : |c| * |b x| ≤ 1 * |b x| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
        linarith [le_max_left |a x| |b x|, le_max_right |a x| |b x|]
      have hmax_nn : 0 ≤ max |a x| |b x| := le_trans (abs_nonneg _) (le_max_left _ _)
      rw [hGc, Real.norm_of_nonneg (by positivity)]
      calc (q * (q - 1) / 2) * |a x + c * b x| ^ (q - 2) * (b x) ^ 2
          ≤ ((q * (q - 1) / 2) * (2 : ℝ) ^ (q - 2)) *
              ((max |a x| |b x|) ^ (q - 2) * (b x) ^ 2) := by
            have hrp := Real.rpow_le_rpow (abs_nonneg _) htri hqm2.le
            rw [Real.mul_rpow zero_le_two hmax_nn] at hrp
            have h1 := mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ q * (q - 1) / 2)
            have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (b x))
            linarith
        _ ≤ ((q * (q - 1) / 2) * (2 : ℝ) ^ (q - 2)) *
              (|a x| ^ (q - 2) * (b x) ^ 2 + |b x| ^ q) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases max_choice |a x| |b x| with hma | hmb
            · rw [hma]; linarith [Real.rpow_nonneg (abs_nonneg (b x)) q]
            · rw [hmb]
              have hbq : |b x| ^ (q - 2) * (b x) ^ 2 = |b x| ^ q := by
                by_cases hb0 : b x = 0
                · simp [hb0, Real.zero_rpow (by linarith : q ≠ 0)]
                · rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hb0)]
                  congr 1; ring
              rw [hbq]; linarith [mul_nonneg (Real.rpow_nonneg (abs_nonneg (a x)) (q - 2))
                (sq_nonneg (b x))]
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hcont : Continuous (fun s : ℝ ↦ (q * (q - 1) / 2) * |a x + s * b x| ^ (q - 2) *
          (b x) ^ 2) :=
        (continuous_const.mul (((continuous_const.add (continuous_id.mul
          continuous_const)).abs).rpow_const fun _ ↦ Or.inr hqm2.le)).mul continuous_const
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
      refine ⟨δ, hδ_pos, fun t ht_ne ht_dist ↦ ?_⟩
      obtain ⟨c, hc, hGc⟩ := hmvt t (mem_compl_singleton_iff.mp ht_ne)
      rw [hGc]
      have hc_dist : dist c 0 < δ := by
        rw [Real.dist_eq, sub_zero] at ht_dist ⊢
        exact lt_of_le_of_lt hc ht_dist
      simpa [G0] using hδ hc_dist
  set bound : E → ℝ := fun x ↦
    ((q * (q - 1) / 2) * (2 : ℝ) ^ (q - 2)) * (|a x| ^ (q - 2) * (b x) ^ 2 + |b x| ^ q)
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun x : E ↦ |a x| ^ (q - 2) * (b x) ^ 2) volume :=
      (integrable_rpow_sub_two_mul_mul hq u v v).congr
        (.of_forall fun x ↦ by dsimp only [a, b]; ring)
    exact ((h1.add hv_int).const_mul _).congr (.of_forall fun _ ↦ rfl)
  refine Filter.tendsto_iff_seq_tendsto.mpr fun t ht_nhds ↦ ?_
  obtain ⟨ht_lim, ht_mem_ev⟩ := tendsto_nhdsWithin_iff.mp ht_nhds
  have ht_ev : ∀ᶠ n in atTop, |t n| ≤ 1 := by
    have h0 : Tendsto (fun n ↦ |t n|) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using ht_lim.norm
    exact h0.eventually (ge_mem_nhds zero_lt_one)
  have hdom : Tendsto (fun n ↦ ∫ x : E, G (t n) x) atTop (𝓝 (∫ x : E, G0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine .of_forall fun n ↦ ?_
      exact (((((Lp.aestronglyMeasurable u.toFracSobolev.toLp).add
        ((Lp.aestronglyMeasurable v.toFracSobolev.toLp).const_mul
          (t n))).norm.aemeasurable.pow_const q).sub
        ((Lp.aestronglyMeasurable u.toFracSobolev.toLp).norm.aemeasurable.pow_const q)).sub
        ((((aemeasurable_const.mul ((Lp.aestronglyMeasurable
          u.toFracSobolev.toLp).norm.aemeasurable.pow_const
          (q - 2))).mul (Lp.aestronglyMeasurable u.toFracSobolev.toLp).aemeasurable).mul
          (Lp.aestronglyMeasurable v.toFracSobolev.toLp).aemeasurable))).div_const ((t n) ^ 2)
        |>.aestronglyMeasurable
    · refine (ht_mem_ev.and ht_ev).mono fun n ⟨hn_ne, hn⟩ ↦ .of_forall fun x ↦ ?_
      exact (hpt_bound_and_lim x).1 (t n) (mem_compl_singleton_iff.mp hn_ne) hn
    · refine .of_forall fun x ↦ ?_
      exact (hpt_bound_and_lim x).2.comp ht_nhds
  have hG0_val : (∫ x : E, G0 x) =
      (q * (q - 1) / 2) * ∫ x : E, |a x| ^ (q - 2) * (b x) ^ 2 := by
    dsimp only [G0]
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  rw [← hG0_val]
  exact hdom.congr' (ht_mem_ev.mono fun n hn_ne ↦
    (hG_eq (t n) (mem_compl_singleton_iff.mp hn_ne)).symm)

/-- **Unconditional Morse index `1` of every harmonic ground state** under standard Lean axioms. -/
theorem hasHarmonicMorseIndexOne_of_isHarmonicGroundState [Nontrivial E] {s q lam : ℝ}
    {hs : 0 < s} (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs}
    (hu : IsHarmonicGroundState q lam u) :
    HasHarmonicMorseIndexOne q lam u := by
  set Q₀ := ∫ x : E, |u.toFracSobolev.toLp x| ^ q
  have hQ₀_pos : 0 < Q₀ := integral_abs_rpow_pos_of_ne_zero hq hu.1
  have hneh := isHarmonicWeakSolution_implies_nehari (by linarith [hq.1]) hu.2.1
  have hBuu : harmonicSchrodingerEnergy u - lam * harmonicMass u = Q₀ := by
    rw [harmonicNehariFunctional_def] at hneh; linarith
  have hu_neg : harmonicLinearizedQuadForm q lam u u < 0 := by
    have hpow : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (u.toFracSobolev.toLp x) ^ 2) =
        Q₀ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : u.toFracSobolev.toLp x = 0
      · simp [hx, Real.zero_rpow (by linarith [hq.1] : q ≠ 0)]
      · rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hx)]; congr 1; ring
    rw [harmonicLinearizedQuadForm_def, hBuu, hpow]
    nlinarith [hq.1]
  set ℓ : StrongDual ℝ (HarmonicFracSobolev E hs) := harmonicShiftedFormCLM hs lam u
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by
    have huu : ℓ u = 0 := by rw [h0]; rfl
    rw [harmonicShiftedFormCLM_self, hBuu] at huu
    linarith
  refine ⟨hu_neg, ℓ, hℓ_ne, fun v hv ↦ ?_⟩
  have hBuv : harmonicSchrodingerForm u v - lam * ⟪u.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ =
      0 := by simpa [ℓ] using hv
  have horth : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
      u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) = 0 := by
    rw [← hu.2.1 v, hBuv]
  set Bv := harmonicSchrodingerEnergy v - lam * harmonicMass v
  set Iv := ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2
  set g : ℝ → ℝ := fun t ↦ ∫ x : E, |(u + t • v).toFracSobolev.toLp x| ^ q
  have hg0 : g 0 = Q₀ := by simp [g, Q₀]
  have hf_eq : ∀ t : ℝ,
      harmonicSchrodingerEnergy (u + t • v) - lam * harmonicMass (u + t • v) =
        Q₀ + t ^ 2 * Bv := fun t ↦ by
    have h := harmonicShiftedFormCLM_self hs lam (u + t • v)
    rw [← h]
    simp only [map_add, map_smul, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hsym := harmonicShiftedFormCLM_symm hs lam v u
    have huv0 : harmonicShiftedFormCLM hs lam u v = 0 := by
      rwa [harmonicShiftedFormCLM_apply]
    rw [harmonicShiftedFormCLM_self, harmonicShiftedFormCLM_self, hBuu, hsym, huv0]
    dsimp only [Bv]; ring
  have hg_cont : ContinuousAt g 0 :=
    (hasDerivAt_integral_abs_rpow_harmonic hq u v).continuousAt
  have hf_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < Q₀ + t ^ 2 * Bv := by
    have hc : Continuous (fun t : ℝ ↦ Q₀ + t ^ 2 * Bv) := by fun_prop
    exact hc.continuousAt.tendsto.eventually (by simpa using lt_mem_nhds hQ₀_pos)
  have hg_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t :=
    hg_cont.tendsto.eventually (hg0 ▸ lt_mem_nhds hQ₀_pos)
  have hq0 : 0 < q := by linarith [hq.1]
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  have hu_act : harmonicActionFunctional q lam u = (1 / 2 - 1 / q) * Q₀ := by
    rw [harmonicActionFunctional_def, hBuu]; ring
  have hineq : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (Q₀ ^ ((q - 2) / q) * (g t) ^ (2 / q) - Q₀) / t ^ 2 ≤ Bv := by
    filter_upwards [nhdsWithin_le_nhds hf_pos, nhdsWithin_le_nhds hg_pos, self_mem_nhdsWithin]
      with t hft hgt (ht : t ≠ 0)
    have hle := harmonicActionFunctional_le_nehari_quotient hq.1 hu (u + t • v)
      (by rwa [hf_eq]) hgt
    rw [hu_act, hf_eq] at hle
    have hcoef : 0 < 1 / 2 - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hq.1)
    have hdiv : Q₀ * (g t) ^ (2 / (q - 2)) ≤ (Q₀ + t ^ 2 * Bv) ^ (q / (q - 2)) := by
      have hgb : 0 < (g t) ^ (2 / (q - 2)) := Real.rpow_pos_of_pos hgt _
      rw [mul_div_assoc] at hle
      exact (le_div_iff₀ hgb).mp (le_of_mul_le_mul_left hle hcoef)
    have hrpow := Real.rpow_le_rpow (mul_pos hQ₀_pos (Real.rpow_pos_of_pos hgt _)).le hdiv
      (div_nonneg hqm2.le hq0.le)
    rw [Real.mul_rpow hQ₀_pos.le (Real.rpow_nonneg hgt.le _),
      ← Real.rpow_mul hgt.le, ← Real.rpow_mul hft.le,
      show q / (q - 2) * ((q - 2) / q) = 1 by field_simp [hq0.ne', hqm2.ne'], Real.rpow_one,
      show 2 / (q - 2) * ((q - 2) / q) = 2 / q by field_simp [hqm2.ne']] at hrpow
    exact (div_le_iff₀ (sq_pos_of_ne_zero ht)).mpr (by linarith)
  have hlim_g2 : Tendsto (fun t ↦ (g t - Q₀) / t ^ 2) (𝓝[≠] 0)
      (𝓝 ((q * (q - 1) / 2) * Iv)) :=
    tendsto_second_diff_abs_rpow hq u v horth
  have hrpow_d : HasDerivAt (fun y : ℝ ↦ Q₀ ^ ((q - 2) / q) * y ^ (2 / q))
      (2 / q) Q₀ := by
    have hd := (Real.hasDerivAt_rpow_const (p := 2 / q) (Or.inl hQ₀_pos.ne')).const_mul
      (Q₀ ^ ((q - 2) / q))
    refine hd.congr_deriv ?_
    have hcomb : Q₀ ^ ((q - 2) / q) * Q₀ ^ (2 / q - 1) = 1 := by
      rw [← Real.rpow_add hQ₀_pos, show (q - 2) / q + (2 / q - 1) = 0 by
        field_simp [hq0.ne']; ring, Real.rpow_zero]
    calc Q₀ ^ ((q - 2) / q) * (2 / q * Q₀ ^ (2 / q - 1))
        = (2 / q) * (Q₀ ^ ((q - 2) / q) * Q₀ ^ (2 / q - 1)) := by ring
      _ = 2 / q := by rw [hcomb, mul_one]
  have hQ₀_id : Q₀ ^ ((q - 2) / q) * Q₀ ^ (2 / q) = Q₀ := by
    rw [← Real.rpow_add hQ₀_pos, show (q - 2) / q + 2 / q = 1 by field_simp [hq0.ne']; ring,
      Real.rpow_one]
  have hchain : Tendsto (fun t ↦ (Q₀ ^ ((q - 2) / q) * (g t) ^ (2 / q) - Q₀) / t ^ 2)
      (𝓝[≠] 0) (𝓝 ((q - 1) * Iv)) := by
    set S : ℝ → ℝ := fun y ↦
      if y = Q₀ then 2 / q else (Q₀ ^ ((q - 2) / q) * y ^ (2 / q) - Q₀) / (y - Q₀)
    have hS0 : S Q₀ = 2 / q := by simp [S]
    have hS_cont : ContinuousAt S Q₀ := by
      rw [continuousAt_iff_punctured_nhds, hS0]
      refine hrpow_d.tendsto_slope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ Q₀)
      simp [S, hy, slope_def_field, hQ₀_id]
    have hSg : Tendsto (fun t ↦ S (g t) * ((g t - Q₀) / t ^ 2)) (𝓝[≠] 0)
        (𝓝 ((2 / q) * ((q * (q - 1) / 2) * Iv))) := by
      have h1 : Tendsto (fun t ↦ S (g t)) (𝓝[≠] 0) (𝓝 (2 / q)) := by
        have hg_lim : Tendsto g (𝓝[≠] 0) (𝓝 Q₀) :=
          (hg0 ▸ hg_cont.tendsto).mono_left nhdsWithin_le_nhds
        rw [← hS0]
        exact (hS_cont.tendsto.comp hg_lim).congr fun _ ↦ rfl
      exact h1.mul hlim_g2
    have hval : (2 / q) * ((q * (q - 1) / 2) * Iv) = (q - 1) * Iv := by
      field_simp [hq0.ne']
    rw [hval] at hSg
    refine hSg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    dsimp only [S]
    split_ifs with hgy
    · rw [hgy, hQ₀_id, sub_self, zero_div, mul_zero]
    · have hne : g t - Q₀ ≠ 0 := sub_ne_zero.mpr hgy
      field_simp [hne, (sq_pos_of_ne_zero ht).ne']
  have hle_lim : (q - 1) * Iv ≤ Bv :=
    le_of_tendsto hchain hineq
  rw [harmonicLinearizedQuadForm_def]
  dsimp only [Bv, Iv] at hle_lim
  linarith

/-- **Hypothesis-sharpness counterexample**: dropping `IsHarmonicWeakSolution` on the Nehari
manifold fails `HarmonicPohozaevIdentity`. -/
theorem exists_harmonicNehari_not_pohozaev [Nontrivial E] {s q lam : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) :
    ∃ u : HarmonicFracSobolev E hs,
      u ≠ 0 ∧ harmonicNehariFunctional q lam u = 0 ∧ ¬ HarmonicPohozaevIdentity q lam u := by
  obtain ⟨w, hw_ne, -⟩ := exists_nonzero_harmonicFracSobolev (E := E) hs
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := isCoercive_harmonicShiftedFormCLM (E := E) hs hlam
  have project : ∀ (r : ℝ) (hr : 0 < r), ∃ u : HarmonicFracSobolev E hs, u ≠ 0 ∧
      harmonicNehariFunctional q lam u = 0 ∧
      ∃ t : ℝ, 0 < t ∧ u = t • harmonicDilate hr w := fun r hr ↦ by
    let wr := harmonicDilate hr w
    have hwr_ne : wr ≠ 0 := fun h0 ↦ by
      have hm := harmonicMass_dilate hr w
      dsimp only [wr] at h0
      rw [h0, harmonicMass_zero] at hm
      exact (mul_pos (Real.rpow_pos_of_pos hr _) (harmonicMass_pos_of_ne_zero hw_ne)).ne' hm.symm
    have hA : 0 < harmonicSchrodingerEnergy wr - lam * harmonicMass wr := by
      rw [← harmonicShiftedFormCLM_self]
      have hc_wr := hc₀ wr
      rw [mul_assoc, ← sq] at hc_wr
      exact lt_of_lt_of_le (mul_pos hc₀_pos (sq_pos_of_pos (norm_pos_iff.mpr hwr_ne))) hc_wr
    have hB : 0 < ∫ x : E, |wr.toFracSobolev.toLp x| ^ q :=
      integral_abs_rpow_pos_of_ne_zero hq hwr_ne
    let t : ℝ := ((harmonicSchrodingerEnergy wr - lam * harmonicMass wr) /
      (∫ x : E, |wr.toFracSobolev.toLp x| ^ q)) ^ (1 / (q - 2))
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hA hB) _
    have hneh : harmonicNehariFunctional q lam (t • wr) = 0 := by
      have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
      have ht_pow : t ^ (q - 2) = (harmonicSchrodingerEnergy wr - lam * harmonicMass wr) /
          (∫ x : E, |wr.toFracSobolev.toLp x| ^ q) := by
        dsimp only [t]
        rw [← Real.rpow_mul (div_pos hA hB).le, one_div_mul_cancel hqm2.ne', Real.rpow_one]
      have ht_q : (∫ x : E, |(t • wr).toFracSobolev.toLp x| ^ q) =
          t ^ q * ∫ x : E, |wr.toFracSobolev.toLp x| ^ q := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul t wr.toFracSobolev.toLp] with x hx
        change |(t • wr.toFracSobolev).toLp x| ^ q = _
        rw [RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos ht_pos, Real.mul_rpow ht_pos.le (abs_nonneg _)]
      rw [harmonicNehariFunctional_def, harmonicSchrodingerEnergy_def, harmonicKineticEnergy_smul,
        harmonicPotentialEnergy_smul, harmonicMass_smul, ht_q]
      have h1 : t ^ q = t ^ 2 * t ^ (q - 2) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; congr 1; push_cast; ring
      rw [h1, ht_pow, ← mul_add, ← harmonicSchrodingerEnergy_def]
      field_simp [hB.ne']
      ring
    exact ⟨t • wr, smul_ne_zero ht_pos.ne' hwr_ne, hneh, t, ht_pos, rfl⟩
  set K₀ := harmonicKineticEnergy w
  set P₀ := harmonicPotentialEnergy w
  have hK₀_nn : 0 ≤ K₀ := harmonicKineticEnergy_nonneg w
  have hsK_pos : 0 < s * K₀ + 1 := by positivity
  have hP₀_pos : 0 < P₀ := harmonicPotentialEnergy_pos_of_ne_zero hw_ne
  let r : ℝ := min (1 / 2) ((P₀ / (s * K₀ + 1)) ^ (1 / (2 * s + 2)))
  have hr_pos : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hP₀_pos hsK_pos) _)
  obtain ⟨u, hu_ne, hu_neh, t, ht_pos, rfl⟩ := project r hr_pos
  refine ⟨_, hu_ne, hu_neh, fun hpoh ↦ ?_⟩
  let N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hq0 : 0 < q := by linarith [hq.1]
  have hneh' := hu_neh
  rw [harmonicNehariFunctional_def, harmonicSchrodingerEnergy_def] at hneh'
  rw [HarmonicPohozaevIdentity_def] at hpoh
  change (N - 2 * s) * harmonicKineticEnergy (t • harmonicDilate hr_pos w) +
    (N + 2) * harmonicPotentialEnergy (t • harmonicDilate hr_pos w) -
    lam * N * harmonicMass (t • harmonicDilate hr_pos w) =
      (2 * N / q) * ∫ x : E, |(t • harmonicDilate hr_pos w).toFracSobolev.toLp x| ^ q at hpoh
  set Ku := harmonicKineticEnergy (t • harmonicDilate hr_pos w)
  set Pu := harmonicPotentialEnergy (t • harmonicDilate hr_pos w)
  set Mu := harmonicMass (t • harmonicDilate hr_pos w)
  set Qu := ∫ x : E, |(t • harmonicDilate hr_pos w).toFracSobolev.toLp x| ^ q
  have hQu_pos : 0 < Qu := integral_abs_rpow_pos_of_ne_zero hq hu_ne
  have hlamM : lam * N * Mu = N * (Ku + Pu - Qu) := by nlinarith [hneh']
  rw [hlamM] at hpoh
  have hvir : 2 * Pu + N * ((q - 2) / q) * Qu = 2 * s * Ku := by
    field_simp [hq0.ne'] at hpoh ⊢
    linarith
  have hPu_lt : Pu < s * Ku := by
    have hpos_term : 0 < N * ((q - 2) / q) * Qu :=
      mul_pos (mul_pos hN_pos (div_pos (sub_pos.mpr hq.1) hq0)) hQu_pos
    linarith
  have hKu : Ku = t ^ 2 * r ^ (2 * s - N) * K₀ := by
    dsimp only [Ku, K₀]
    rw [harmonicKineticEnergy_smul, harmonicKineticEnergy_dilate, mul_assoc]
  have hPu : Pu = t ^ 2 * r ^ (-N - 2) * P₀ := by
    dsimp only [Pu, P₀]
    rw [harmonicPotentialEnergy_smul, harmonicPotentialEnergy_dilate, mul_assoc]
  have hr_le : r ^ (2 * s + 2) ≤ P₀ / (s * K₀ + 1) := by
    have hle : r ≤ (P₀ / (s * K₀ + 1)) ^ (1 / (2 * s + 2)) := min_le_right _ _
    have hp := Real.rpow_le_rpow hr_pos.le hle (by positivity : 0 ≤ 2 * s + 2)
    rwa [← Real.rpow_mul (div_pos hP₀_pos hsK_pos).le,
      one_div_mul_cancel (by positivity), Real.rpow_one] at hp
  have hsK_lt : s * K₀ * r ^ (2 * s + 2) < P₀ := by
    have h1 : (s * K₀ + 1) * r ^ (2 * s + 2) ≤ P₀ := by
      have := mul_le_mul_of_nonneg_left hr_le hsK_pos.le
      rwa [mul_div_cancel₀ _ hsK_pos.ne'] at this
    have hr2_pos : 0 < r ^ (2 * s + 2) := Real.rpow_pos_of_pos hr_pos _
    nlinarith
  have hscale : r ^ (2 * s - N) = r ^ (-N - 2) * r ^ (2 * s + 2) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  rw [hKu, hPu, hscale] at hPu_lt
  have hfac_pos : 0 < t ^ 2 * r ^ (-N - 2) :=
    mul_pos (sq_pos_of_pos ht_pos) (Real.rpow_pos_of_pos hr_pos _)
  nlinarith

end PohozaevMorseAndSharpness

end TauCeti.RealFracSobolev
