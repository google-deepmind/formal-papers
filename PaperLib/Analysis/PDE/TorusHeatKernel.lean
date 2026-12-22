/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Smooth
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Heat Kernel on the Unit Flat Torus

Develops the periodic heat kernel `torusHeatKernel` and its spatial gradient `torusHeatKernelGrad`
on `UnitAddTorus (Fin n)` (`t > 0`) by `ℤ^n`-periodization of `TauCeti.heatKernel t`, with Poisson
summation, exponential decay, short-time bounds, and Duhamel representation formulas.

## Main declarations

* `UnitAddTorus.torusHeatKernel`, `UnitAddTorus.torusHeatKernelGrad`: periodized heat kernel and
  spatial gradient on `UnitAddTorus (Fin n)`.
* `UnitAddTorus.mFourierCoeff_torusHeatKernel`, `UnitAddTorus.hasSum_torusHeatKernel_mFourier`:
  Fourier-series Poisson summation.
* `UnitAddTorus.exists_bound_torusHeatKernel_sub_one_ge_one`,
  `UnitAddTorus.integral_abs_torusHeatKernel_sub_one_le`,
  `UnitAddTorus.exists_bound_torusHeatKernel_off_ball`: large-time and short-time bounds (alongside
  gradient counterparts).
* `UnitAddTorus.hasDerivAt_torusHeatSemigroup`,
  `UnitAddTorus.sub_integral_eq_integral_torusHeatKernel`,
  `UnitAddTorus.gradient_eq_integral_torusHeatKernelGrad`: heat semigroup and Duhamel formulas.
-/

@[expose] public section

noncomputable section

open Complex Filter Function InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
  WithLp
open scoped ContDiff Convolution FourierTransform Gradient RealInnerProductSpace

namespace UnitAddTorus

/-! ### Private lattice, projection, tiling, and calculus helpers -/

private abbrev intVec {n : ℕ} (m : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 (fun i ↦ (m i : ℝ))

private abbrev projTorus {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i ↦ (x.ofLp i : UnitAddCircle)

private abbrev repIco {n : ℕ} (z : UnitAddTorus (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 (fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ))

private lemma norm_intVec_sq {n : ℕ} (m : Fin n → ℤ) :
    ‖intVec m‖ ^ 2 = ∑ i : Fin n, (m i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma projTorus_add_intVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (m : Fin n → ℤ) :
    projTorus (x + intVec m) = projTorus x := by ext i; simp [projTorus, intVec]

private lemma continuous_projTorus (n : ℕ) : Continuous (projTorus (n := n)) :=
  continuous_pi fun i ↦ continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)

private lemma surjective_projTorus (n : ℕ) : Function.Surjective (projTorus (n := n)) := fun z ↦
  let ⟨x, hx⟩ := TauCeti.UnitAddTorus.surjective_coe z; ⟨toLp 2 x, hx⟩

private lemma projTorus_repIco {n : ℕ} (z : UnitAddTorus (Fin n)) : projTorus (repIco z) = z := by
  ext i; exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := z i)

private lemma exists_bound_continuous {n : ℕ} {g : UnitAddTorus (Fin n) → ℝ} (hg : Continuous g) :
    ∃ M, 0 ≤ M ∧ ∀ z, |g z| ≤ M :=
  ⟨‖(⟨g, hg⟩ : C(UnitAddTorus (Fin n), ℝ))‖, norm_nonneg _,
    fun z ↦ (ContinuousMap.mk g hg).norm_coe_le_norm z⟩

private lemma tsum_repIco_projTorus_add_intVec {n : ℕ} {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] (F : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    ∑' m : Fin n → ℤ, F (repIco (projTorus x) + intVec m) =
      ∑' m : Fin n → ℤ, F (x + intVec m) := by
  obtain ⟨m₀, hm₀⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1 (projTorus_repIco (projTorus x))
  have hdiff : repIco (projTorus x) = x - intVec m₀ := by
    ext i; have hi := congr_fun hm₀ i; simp at hi ⊢; linarith
  rw [hdiff, ← (Equiv.subRight m₀).tsum_eq fun m ↦ F (x + intVec m)]
  congr 1 with m; congr 1; ext i; simp; ring

private lemma continuous_periodize_of_bound {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Continuous F)
    (hbd : ∀ R : ℝ, ∃ v : (Fin n → ℤ) → ℝ, Summable v ∧
      ∀ (m : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)), ‖x‖ ≤ R → ‖F (x + intVec m)‖ ≤ v m) :
    Continuous fun z : UnitAddTorus (Fin n) ↦ ∑' m : Fin n → ℤ, F (repIco z + intVec m) := by
  refine TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 ?_
  change Continuous fun y : Fin n → ℝ ↦
    ∑' m : Fin n → ℤ, F (repIco (fun i ↦ (y i : UnitAddCircle)) + intVec m)
  rw [show (fun y : Fin n → ℝ ↦
        ∑' m : Fin n → ℤ, F (repIco (fun i ↦ (y i : UnitAddCircle)) + intVec m)) =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑' m : Fin n → ℤ, F (x + intVec m)) ∘ (toLp 2) from
    funext fun y ↦ tsum_repIco_projTorus_add_intVec F (toLp 2 y)]
  refine Continuous.comp (continuous_iff_continuousAt.2 fun x₀ ↦ ?_)
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))
  obtain ⟨v, hv, hvb⟩ := hbd (‖x₀‖ + 1)
  exact (continuousOn_tsum (fun m ↦ (hF.comp (continuous_id.add continuous_const)).continuousOn)
    hv fun m x hx ↦ hvb m x (by
      rw [mem_ball, dist_eq_norm] at hx; linarith [norm_sub_norm_le x x₀])).continuousAt
    (ball_mem_nhds x₀ one_pos)

private lemma exists_rpow_mul_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ M > 0, ∀ r : ℝ, 0 < r → r ^ a * Real.exp (-b * r) ≤ M := by
  set m : ℕ := ⌈a⌉₊
  refine ⟨max 1 ((m.factorial : ℝ) / b ^ m), by positivity, fun r hr ↦ ?_⟩
  rcases le_or_gt r 1 with hr1 | hr1
  · exact (mul_le_mul (rpow_le_one hr.le hr1 ha) (Real.exp_le_one_iff.2 (by nlinarith))
      (Real.exp_pos _).le zero_le_one).trans (by simp)
  · have hrm : r ^ a ≤ r ^ m := by
      rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hr1.le (Nat.le_ceil a)
    have hexp := Real.pow_div_factorial_le_exp (b * r) (by positivity) m
    have hmul : r ^ m * Real.exp (-b * r) ≤ (m.factorial : ℝ) / b ^ m := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      rw [div_le_iff₀ (by positivity), mul_pow] at hexp; linarith
    exact (mul_le_mul_of_nonneg_right hrm (Real.exp_pos _).le).trans (hmul.trans (le_max_right _ _))

private lemma one_le_norm_intVec_sq {n : ℕ} {k : Fin n → ℤ} (hk : k ≠ 0) :
    1 ≤ ‖intVec k‖ ^ 2 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, k i ≠ 0 := by simpa [funext_iff] using hk
  have h1 : (1 : ℝ) ≤ |(k i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
  rw [norm_intVec_sq]
  exact (by nlinarith [sq_abs (k i₀ : ℝ)] : (1 : ℝ) ≤ (k i₀ : ℝ) ^ 2).trans
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (Finset.mem_univ i₀))

private lemma summable_exp_neg_mul_norm_intVec_sq {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable fun m : Fin n → ℤ ↦ Real.exp (-c * ‖intVec m‖ ^ 2) := by
  set d : ℕ := n + 1
  obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_neg_le (a := (d : ℝ) / 2) (b := c) (by positivity) hc
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_)
    ((TauCeti.summable_pi_int_one_add_norm_pow_inv (d := Fin n) (r := d)
      (by simp [d])).mul_left (2 ^ d * max 1 M))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, add_zero, one_pow,
      mul_one, show intVec (0 : Fin n → ℤ) = 0 by ext i; simp]
    nlinarith [one_le_pow₀ (a := (2 : ℝ)) (n := d) (by norm_num), le_max_left (1 : ℝ) M]
  · have hle : ‖m‖ ≤ ‖intVec m‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
      rw [← Int.norm_cast_real]; simpa using PiLp.norm_apply_le (intVec m) i
    have hge1 := one_le_norm_intVec_sq hm
    have hpow : (1 + ‖m‖) ^ d ≤ 2 ^ d * (‖intVec m‖ ^ 2) ^ ((d : ℝ) / 2) := by
      have h1 := pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg (intVec m)] :
        1 + ‖m‖ ≤ 2 * ‖intVec m‖) d
      rw [mul_pow, ← rpow_natCast ‖intVec m‖ d,
        show (d : ℝ) = (2 : ℝ) * ((d : ℝ) / 2) by ring, rpow_mul (norm_nonneg _), rpow_two] at h1
      exact h1
    calc Real.exp (-c * ‖intVec m‖ ^ 2) * (1 + ‖m‖) ^ d
        ≤ Real.exp (-c * ‖intVec m‖ ^ 2) * (2 ^ d * (‖intVec m‖ ^ 2) ^ ((d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = 2 ^ d * ((‖intVec m‖ ^ 2) ^ ((d : ℝ) / 2) * Real.exp (-c * ‖intVec m‖ ^ 2)) := by ring
      _ ≤ 2 ^ d * max 1 M := by gcongr; exact (hM _ (by linarith)).trans (le_max_right _ _)

private lemma tsum_exp_neg_mul_norm_intVec_sq_pos {n : ℕ} {c : ℝ} (hc : 0 < c) :
    0 < ∑' m : Fin n → ℤ, Real.exp (-c * ‖intVec m‖ ^ 2) :=
  lt_of_lt_of_le (Real.exp_pos _)
    ((summable_exp_neg_mul_norm_intVec_sq hc).le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)

private lemma summable_heatKernel_add_intVec {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    Summable fun m : Fin n → ℤ ↦ TauCeti.heatKernel t (x + intVec m) := by
  have hdom := (summable_exp_neg_mul_norm_intVec_sq (n := n) (c := (8 * t)⁻¹)
    (by positivity)).mul_left ((4 * π * t) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)
      / 2) * Real.exp ((4 * t)⁻¹ * ‖x‖ ^ 2))
  refine Summable.of_nonneg_of_le (fun _ ↦ (TauCeti.heatKernel_pos ht _).le) (fun m ↦ ?_) hdom
  rw [TauCeti.heatKernel_apply, mul_assoc _ (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have htri : ‖intVec m‖ ≤ ‖x + intVec m‖ + ‖x‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (x + intVec m) x
  have hsq : ‖intVec m‖ ^ 2 ≤ 2 * ‖x + intVec m‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x + intVec m‖ - ‖x‖), norm_nonneg (intVec m)]
  have h8 : (4 * t)⁻¹ = 2 * (8 * t)⁻¹ := by field_simp; ring
  have hpos : 0 < (8 * t)⁻¹ := by positivity
  rw [div_eq_mul_inv, show -‖x + intVec m‖ ^ 2 * (4 * t)⁻¹ = -(2 * (8 * t)⁻¹) * ‖x + intVec m‖ ^ 2
    by rw [h8]; ring, h8]; nlinarith

private lemma summable_norm_iteratedFDeriv_heatKernel_bound {n : ℕ} {t : ℝ} (ht : 0 < t)
    (k : ℕ) (R : ℝ) :
    ∃ v : (Fin n → ℤ) → ℝ, Summable v ∧
      ∀ (m : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)), ‖x‖ ≤ R →
        ‖iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦
          TauCeti.heatKernel t (y + intVec m)) x‖ ≤ v m := by
  obtain ⟨C, _, hC⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le (E := EuclideanSpace ℝ (Fin n)) ht k
  set A : ℝ := C * (2 ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2) *
    Real.exp (R ^ 2 / (4 * (2 * t))))
  refine ⟨fun m ↦ A * TauCeti.heatKernel (2 * (2 * t)) (intVec m),
    (by simpa using (summable_heatKernel_add_intVec (n := n) (t := 2 * (2 * t))
      (by positivity) 0).mul_left A), fun m x hx ↦ ?_⟩
  rw [iteratedFDeriv_comp_add_right]
  calc ‖iteratedFDeriv ℝ k (TauCeti.heatKernel t) (x + intVec m)‖
      ≤ C * TauCeti.heatKernel (2 * t) (intVec m + x) := by rw [add_comm]; exact hC _
    _ ≤ C * (2 ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2) *
          Real.exp (‖x‖ ^ 2 / (4 * (2 * t))) * TauCeti.heatKernel (2 * (2 * t)) (intVec m)) := by
        gcongr; exact TauCeti.heatKernel_add_le (by positivity) (intVec m) x
    _ ≤ A * TauCeti.heatKernel (2 * (2 * t)) (intVec m) := by
        dsimp only [A]; rw [mul_assoc, mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by gcongr))
            (TauCeti.heatKernel_pos (E := EuclideanSpace ℝ (Fin n)) (by positivity) _).le)
          (by positivity)) (by positivity)

private lemma summable_norm_grad_heatKernel_add_intVec {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    Summable fun m : Fin n → ℤ ↦
      ‖∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) (x + intVec m)‖ := by
  obtain ⟨v, hv, hvb⟩ := summable_norm_iteratedFDeriv_heatKernel_bound (n := n) ht 1 ‖x‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hv
  have h1 := hvb m x le_rfl
  rwa [norm_iteratedFDeriv_one, fderiv_comp_add_right,
    ← TauCeti.norm_gradient_eq_norm_fderiv] at h1

private def unitCube {n : ℕ} (m : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x.ofLp i ∈ Ioc (m i : ℝ) ((m i : ℝ) + 1)}

private lemma setIntegral_unitCube_zero_add {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : EuclideanSpace ℝ (Fin n) → E) (m : Fin n → ℤ) :
    ∫ x in unitCube (0 : Fin n → ℤ), F (x + intVec m) = ∫ x in unitCube m, F x := by
  have hpre : (fun x ↦ x + intVec m) ⁻¹' unitCube m = unitCube (0 : Fin n → ℤ) := by
    ext x; simp only [mem_preimage, unitCube, mem_ofPred_eq, PiLp.add_apply, Pi.zero_apply,
      Int.cast_zero, zero_add, mem_Ioc]
    exact forall_congr' fun i ↦ by constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← hpre]
  exact (measurePreserving_add_right volume (intVec m)).setIntegral_preimage_emb
    (Homeomorph.addRight (intVec m)).measurableEmbedding F (unitCube m)

private lemma integral_periodize_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : EuclideanSpace ℝ (Fin n) → E} (hF : Integrable F) :
    ∫ z : UnitAddTorus (Fin n),
        (∑' m : Fin n → ℤ, F (repIco z + intVec m)) = ∫ x, F x := by
  have hmeas (m : Fin n → ℤ) : MeasurableSet (unitCube m) := by
    rw [show unitCube m = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        Set.univ.pi (fun i ↦ Ioc (m i : ℝ) ((m i : ℝ) + 1)) by ext x; simp [unitCube]]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable
  have hdisj : Pairwise (Disjoint on (unitCube (n := n))) := fun m₁ m₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
    have h1 : m₁ i < m₂ i + 1 := by exact_mod_cast lt_of_lt_of_le (hx₁ i).1 (hx₂ i).2
    have h2 : m₂ i < m₁ i + 1 := by exact_mod_cast lt_of_lt_of_le (hx₂ i).1 (hx₁ i).2
    omega
  have hunion : ⋃ m : Fin n → ℤ, unitCube m = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨fun i ↦ ⌈x.ofLp i⌉ - 1, fun i ↦ ?_⟩
    simp only [Int.cast_sub, Int.cast_one, sub_add_cancel]
    exact ⟨by linarith [Int.ceil_lt_add_one (x.ofLp i)], Int.le_ceil (x.ofLp i)⟩
  have htorus (f : UnitAddTorus (Fin n) → E) :
      ∫ z : UnitAddTorus (Fin n), f z = ∫ x in unitCube (0 : Fin n → ℤ), f (projTorus x) := by
    have hpre : ∫ z : UnitAddTorus (Fin n), f z =
        ∫ (y : Fin n → ℝ) in {y : Fin n → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1},
          f (fun i ↦ (y i : UnitAddCircle)) := by
      have h1 := UnitAddTorus.integral_preimage f (0 : Fin n → ℝ)
      simp only [Pi.zero_apply, zero_add] at h1
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact h1
    rw [hpre, show unitCube (0 : Fin n → ℤ) = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
        {y : Fin n → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1} by ext x; simp [unitCube]]
    exact ((PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
      (fun y : Fin n → ℝ ↦ f (fun i ↦ (y i : UnitAddCircle))) _).symm
  have hnorm_sum :
      Summable fun m : Fin n → ℤ ↦ ∫ x in unitCube (0 : Fin n → ℤ), ‖F (x + intVec m)‖ := by
    simp_rw [setIntegral_unitCube_zero_add (fun y ↦ ‖F y‖)]
    exact (hasSum_integral_iUnion hmeas hdisj (by rw [hunion]; exact hF.norm.integrableOn)).summable
  rw [htorus]
  simp_rw [tsum_repIco_projTorus_add_intVec]
  rw [← integral_tsum_of_summable_integral_norm
    (fun m ↦ (hF.comp_add_right (intVec m)).integrableOn) hnorm_sum]
  simp_rw [setIntegral_unitCube_zero_add]
  rw [← integral_iUnion hmeas hdisj (by rw [hunion]; exact hF.integrableOn), hunion,
    setIntegral_univ]

private lemma integrable_heatKernel_smul_bounded {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t M : ℝ} (ht : 0 < t) {ψ : EuclideanSpace ℝ (Fin n) → E}
    (hψ : Continuous ψ) (hM : ∀ w, ‖ψ w‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable fun w : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel t w • ψ (x - w) :=
  ((TauCeti.integrable_heatKernel ht).mul_const M).mono'
    ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.smul
      (hψ.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun w ↦ by
      rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht w).le]
      exact mul_le_mul_of_nonneg_left (hM _) (TauCeti.heatKernel_pos ht w).le)

private lemma mem_smoothFunctions_ofReal {n : ℕ} {u : UnitAddTorus (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ u (projTorus x))) :
    (fun z : UnitAddTorus (Fin n) ↦ (u z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  exact (Complex.ofRealCLM.contDiff.comp hu).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.contDiff

private lemma lineDeriv_ofReal_projTorus {n : ℕ} {u : UnitAddTorus (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ u (projTorus x)))
    (v x : EuclideanSpace ℝ (Fin n)) :
    lineDeriv (fun w : UnitAddTorus (Fin n) ↦ (u w : ℂ)) v.ofLp (projTorus x) =
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (projTorus y)) x v : ℂ) := by
  have huC := mem_smoothFunctions_ofReal hu
  rw [lineDeriv_coe x.ofLp v.ofLp
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 huC).differentiable (by simp) _)]
  have hcomp : (fun y : Fin n → ℝ ↦ (u (fun i ↦ (y i : UnitAddCircle)) : ℂ)) =
      Complex.ofRealCLM ∘ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (projTorus y)) ∘
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm := rfl
  rw [hcomp, fderiv_comp _ Complex.ofRealCLM.differentiableAt
      ((hu.differentiable (by simp) _).comp _
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.differentiableAt),
    Complex.ofRealCLM.fderiv, fderiv_comp _ (hu.differentiable (by simp) _)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.differentiableAt,
    ContinuousLinearEquiv.fderiv]
  simp [PiLp.continuousLinearEquiv_symm_apply]

private lemma gradient_heatKernel_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (t : ℝ) (x : E) :
    ∇ (TauCeti.heatKernel t : E → ℝ) (-x) = -∇ (TauCeti.heatKernel t : E → ℝ) x := by
  have hgrad (y : E) : ∇ (TauCeti.heatKernel t : E → ℝ) y =
      -(2 * t)⁻¹ • (TauCeti.heatKernel t y • y) := by
    set c : ℝ := (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    have hfun : (TauCeti.heatKernel t : E → ℝ) =
        c • (Real.exp ∘ fun w : E ↦ (-(2 * t)⁻¹) / 2 * ‖w‖ ^ 2 + 0) := by
      funext w; rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, TauCeti.heatKernel_apply]
      congr 2; ring
    have hexp := (Real.hasDerivAt_exp _).comp_hasGradientAt
      (TauCeti.hasGradientAt_mul_norm_sq_add (E := E) (-(2 * t)⁻¹) 0 y)
    rw [hfun, TauCeti.gradient_const_smul, conj_trivial, hexp.gradient]
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, smul_smul]; congr 1; ring
  rw [hgrad, hgrad, TauCeti.heatKernel_neg, smul_neg, smul_neg]

private lemma norm_le_sum_abs_ofLp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ i : Fin n, |v.ofLp i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin n, |v.ofLp i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg fun i : Fin n ↦
      fun _ ↦ abs_nonneg (v.ofLp i)
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-! ### 1. Definition and Basic Properties of the Periodic Heat Kernel -/

/-- The **periodic heat kernel** `p_t` on the unit flat torus `UnitAddTorus (Fin n)` at time `t`,
defined by spatial periodization of the Euclidean heat kernel `TauCeti.heatKernel t`. It is
meaningful for `t > 0`. -/
def torusHeatKernel (n : ℕ) (t : ℝ) (z : UnitAddTorus (Fin n)) : ℝ :=
  ∑' m : Fin n → ℤ,
    TauCeti.heatKernel t (toLp 2 (fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ) + (m i : ℝ)))

/-- Unfolding formula for `torusHeatKernel`. -/
theorem torusHeatKernel_def (n : ℕ) (t : ℝ) (z : UnitAddTorus (Fin n)) :
    torusHeatKernel n t z =
      ∑' m : Fin n → ℤ,
        TauCeti.heatKernel t
          (toLp 2 (fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ) + (m i : ℝ))) := rfl

/-- The lift of the periodic heat kernel to `EuclideanSpace ℝ (Fin n)` is the sum of the integer
translates of the Euclidean heat kernel. -/
theorem torusHeatKernel_coe {n : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    torusHeatKernel n t (fun i ↦ (x.ofLp i : UnitAddCircle)) =
      ∑' m : Fin n → ℤ, TauCeti.heatKernel t (x + toLp 2 (fun i ↦ (m i : ℝ))) :=
  tsum_repIco_projTorus_add_intVec (TauCeti.heatKernel t) x

/-- The periodic heat kernel is strictly positive for `t > 0`. -/
theorem torusHeatKernel_pos {n : ℕ} {t : ℝ} (ht : 0 < t) (z : UnitAddTorus (Fin n)) :
    0 < torusHeatKernel n t z := by
  obtain ⟨x, rfl⟩ := surjective_projTorus n z
  rw [torusHeatKernel_coe]
  exact lt_of_lt_of_le (TauCeti.heatKernel_pos ht (x + intVec 0))
    ((summable_heatKernel_add_intVec ht x).le_tsum 0 fun _ _ ↦ (TauCeti.heatKernel_pos ht _).le)

/-- The periodic heat kernel is even: `p_t(-z) = p_t(z)`. -/
@[simp]
theorem torusHeatKernel_neg {n : ℕ} (t : ℝ) (z : UnitAddTorus (Fin n)) :
    torusHeatKernel n t (-z) = torusHeatKernel n t z := by
  obtain ⟨x, rfl⟩ := surjective_projTorus n z
  rw [show -projTorus x = projTorus (-x) by ext i; simp [projTorus], torusHeatKernel_coe,
    torusHeatKernel_coe,
    ← (Equiv.neg (Fin n → ℤ)).tsum_eq fun m ↦ TauCeti.heatKernel t (x + intVec m)]
  congr 1 with m; rw [← TauCeti.heatKernel_neg]; congr 1; ext i; simp [add_comm]

/-- The periodic heat kernel has total mass `1` on the unit torus for `t > 0`. -/
theorem integral_torusHeatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ z : UnitAddTorus (Fin n), torusHeatKernel n t z = 1 := by
  have heq : torusHeatKernel n t =
      fun z ↦ ∑' m : Fin n → ℤ, TauCeti.heatKernel t (repIco z + intVec m) := rfl
  rw [heq, integral_periodize_eq (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) ht),
    TauCeti.integral_heatKernel ht]

/-- Convolution on the unit torus with `torusHeatKernel n t` equals Euclidean heat kernel
convolution with the periodic lift of `g`. -/
theorem torusHeatKernel_conv_eq_heatKernel_conv {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : UnitAddTorus (Fin n) → ℝ} (hg : Continuous g) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y : UnitAddTorus (Fin n),
        torusHeatKernel n t ((fun i ↦ (x.ofLp i : UnitAddCircle)) - y) * g y =
      (TauCeti.heatKernel t ⋆
        (fun w : EuclideanSpace ℝ (Fin n) ↦ g (fun i ↦ (w.ofLp i : UnitAddCircle)))) x := by
  obtain ⟨M, _, hM⟩ := exists_bound_continuous hg
  have hF_int : Integrable fun w : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.heatKernel t w * g (projTorus (x - w)) :=
    integrable_heatKernel_smul_bounded ht (hg.comp (continuous_projTorus n)) (fun w ↦ hM _) x
  have hsub : ∫ y : UnitAddTorus (Fin n), torusHeatKernel n t (projTorus x - y) * g y =
      ∫ z : UnitAddTorus (Fin n), torusHeatKernel n t z * g (projTorus x - z) := by
    simpa [sub_sub_cancel] using integral_sub_left_eq_self
      (fun y ↦ torusHeatKernel n t y * g (projTorus x - y))
      (volume : Measure (UnitAddTorus (Fin n))) (projTorus x)
  rw [hsub]
  have hterm (z : UnitAddTorus (Fin n)) :
      torusHeatKernel n t z * g (projTorus x - z) =
        ∑' m : Fin n → ℤ, TauCeti.heatKernel t (repIco z + intVec m) *
          g (projTorus (x - (repIco z + intVec m))) := by
    change (∑' m : Fin n → ℤ, TauCeti.heatKernel t (repIco z + intVec m)) * _ = _
    rw [← (summable_heatKernel_add_intVec ht (repIco z)).tsum_mul_right]
    congr 1 with m
    rw [show projTorus (x - (repIco z + intVec m)) = projTorus x - z by
      ext i; simp [projTorus, intVec, AddCircle.coe_equivIco]]
  simp_rw [hterm]; rw [integral_periodize_eq hF_int, convolution_def]; rfl

/-! ### 2. Fourier Expansion and Smoothness -/

/-- The `k`-th Fourier coefficient of the periodic heat kernel `torusHeatKernel n t` is
`exp (-4 * π^2 * t * ∑ i, (k i)^2)`. -/
theorem mFourierCoeff_torusHeatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) (k : Fin n → ℤ) :
    mFourierCoeff (fun z : UnitAddTorus (Fin n) ↦ (torusHeatKernel n t z : ℂ)) k =
      (Real.exp (-4 * π ^ 2 * t * ∑ i : Fin n, (k i : ℝ) ^ 2) : ℂ) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hsum (z : UnitAddTorus (Fin n)) :
      mFourier (-k) z • (torusHeatKernel n t z : ℂ) =
        ∑' m : Fin n → ℤ,
          mFourier (-k) (projTorus (repIco z + intVec m)) •
            (TauCeti.heatKernel t (repIco z + intVec m) : ℂ) := by
    have hsm : Summable fun m : Fin n → ℤ ↦ (TauCeti.heatKernel t (repIco z + intVec m) : ℂ) :=
      Complex.ofRealCLM.summable (summable_heatKernel_add_intVec ht (repIco z))
    change mFourier (-k) z •
      Complex.ofRealCLM (∑' m, TauCeti.heatKernel t (repIco z + intVec m)) = _
    rw [Complex.ofRealCLM.map_tsum (summable_heatKernel_add_intVec ht (repIco z))]
    change mFourier (-k) z • (∑' m, (TauCeti.heatKernel t (repIco z + intVec m) : ℂ)) = _
    rw [← hsm.tsum_const_smul (mFourier (-k) z)]
    congr 1 with m; rw [projTorus_add_intVec, projTorus_repIco]
  simp_rw [hsum]
  set F : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ↦ mFourier (-k) (projTorus x) • (TauCeti.heatKernel t x : ℂ)
  have hF_int : Integrable F :=
    (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) ht).mono'
      ((((mFourier (-k)).continuous.comp (continuous_projTorus n)).smul
        (Complex.continuous_ofReal.comp
          (TauCeti.contDiff_heatKernel t (k := 0)).continuous)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        simp [F, norm_mFourier_apply, Complex.norm_real,
          Real.norm_of_nonneg (TauCeti.heatKernel_pos ht x).le])
  rw [integral_periodize_eq hF_int]
  have hFour : ∫ x : EuclideanSpace ℝ (Fin n), F x =
      𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t x : ℂ)) (intVec k) := by
    rw [Real.fourier_eq']; congr 1 with x
    simp only [F, TauCeti.UnitAddTorus.mFourier_coe_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Pi.neg_apply,
      Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    congr 2; push_cast
    rw [show ∑ i : Fin n, (k i : ℂ) * (x.ofLp i : ℂ) = ∑ i : Fin n, (x.ofLp i : ℂ) * (k i : ℂ)
      from Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    ring
  rw [hFour, TauCeti.fourier_heatKernel ht, norm_intVec_sq]; congr 2; ring

/-- The periodic heat kernel is continuous on `UnitAddTorus (Fin n)` for `t > 0`. -/
theorem continuous_torusHeatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (torusHeatKernel n t) :=
  continuous_periodize_of_bound (TauCeti.contDiff_heatKernel t (k := 0)).continuous fun R ↦
    let ⟨v, hv, hvb⟩ := summable_norm_iteratedFDeriv_heatKernel_bound (n := n) ht 0 R
    ⟨v, hv, fun m x hx ↦ by simpa [norm_iteratedFDeriv_zero] using hvb m x hx⟩

private lemma summable_exp_fourier_mul_pow {n : ℕ} {t : ℝ} (ht : 0 < t) (j : ℕ) :
    Summable fun k : Fin n → ℤ ↦
      ‖(Real.exp (-4 * π ^ 2 * t * ∑ i : Fin n, (k i : ℝ) ^ 2) : ℂ)‖ * ‖k‖ ^ j := by
  obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_neg_le (a := (j : ℝ) / 2) (b := 2 * π ^ 2 * t)
    (by positivity) (by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_exp_neg_mul_norm_intVec_sq (n := n) (c := 2 * π ^ 2 * t) (by positivity)).mul_left
      (max 1 M))
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← norm_intVec_sq]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [norm_zero, show intVec (0 : Fin n → ℤ) = 0 by ext i; simp, norm_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · simp [zero_pow hj.ne']
  · have hle : ‖k‖ ≤ ‖intVec k‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
      rw [← Int.norm_cast_real]; simpa using PiLp.norm_apply_le (intVec k) i
    have hpos : 0 < ‖intVec k‖ ^ 2 := lt_of_lt_of_le one_pos (one_le_norm_intVec_sq hk)
    have hpow : ‖intVec k‖ ^ j = (‖intVec k‖ ^ 2) ^ ((j : ℝ) / 2) := by
      conv_lhs => rw [← rpow_natCast ‖intVec k‖ j, show (j : ℝ) = (2 : ℝ) * ((j : ℝ) / 2) by ring,
        rpow_mul (norm_nonneg _), rpow_two]
    calc Real.exp (-4 * π ^ 2 * t * ‖intVec k‖ ^ 2) * ‖k‖ ^ j
        ≤ Real.exp (-4 * π ^ 2 * t * ‖intVec k‖ ^ 2) * ‖intVec k‖ ^ j := by gcongr
      _ = ((‖intVec k‖ ^ 2) ^ ((j : ℝ) / 2) * Real.exp (-(2 * π ^ 2 * t) * ‖intVec k‖ ^ 2)) *
            Real.exp (-(2 * π ^ 2 * t) * ‖intVec k‖ ^ 2) := by
          rw [show -4 * π ^ 2 * t * ‖intVec k‖ ^ 2 =
            -(2 * π ^ 2 * t) * ‖intVec k‖ ^ 2 + -(2 * π ^ 2 * t) * ‖intVec k‖ ^ 2 by ring,
            Real.exp_add, hpow]; ring
      _ ≤ M * Real.exp (-(2 * π ^ 2 * t) * ‖intVec k‖ ^ 2) := by
          gcongr; simpa [neg_mul] using hM (‖intVec k‖ ^ 2) hpos
      _ ≤ max 1 M * Real.exp (-(2 * π ^ 2 * t) * ‖intVec k‖ ^ 2) := by
          gcongr; exact le_max_right _ _

/-- **Poisson summation for the periodic heat kernel**: for `t > 0`, the Fourier series
`∑ k, exp (-4π²t ∑ (k i)²) • mFourier k` converges uniformly in `C(UnitAddTorus (Fin n), ℂ)` to
`torusHeatKernel n t`. -/
theorem hasSum_torusHeatKernel_mFourier {n : ℕ} {t : ℝ} (ht : 0 < t) :
    HasSum
      (fun k : Fin n → ℤ ↦
        (Real.exp (-4 * π ^ 2 * t * ∑ i : Fin n, (k i : ℝ) ^ 2) : ℂ) • mFourier k)
      (⟨fun z ↦ (torusHeatKernel n t z : ℂ),
        Complex.continuous_ofReal.comp (continuous_torusHeatKernel ht)⟩ :
        C(UnitAddTorus (Fin n), ℂ)) := by
  have hsum : Summable (mFourierCoeff (⟨fun z ↦ (torusHeatKernel n t z : ℂ),
      Complex.continuous_ofReal.comp (continuous_torusHeatKernel ht)⟩ :
      C(UnitAddTorus (Fin n), ℂ))) :=
    Summable.of_norm <| by
      simpa only [ContinuousMap.coe_mk, mFourierCoeff_torusHeatKernel ht, pow_zero, mul_one] using
        summable_exp_fourier_mul_pow (n := n) ht 0
  simpa only [ContinuousMap.coe_mk, mFourierCoeff_torusHeatKernel ht] using
    hasSum_mFourier_series_of_summable hsum

/-- The lift of the periodic heat kernel to `EuclideanSpace ℝ (Fin n)` is `C^∞` for `t > 0`. -/
theorem contDiff_torusHeatKernel_coe {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        torusHeatKernel n t (fun i ↦ (x.ofLp i : UnitAddCircle))) := by
  set c : (Fin n → ℤ) → ℂ :=
    fun k ↦ (Real.exp (-4 * π ^ 2 * t * ∑ i : Fin n, (k i : ℝ) ^ 2) : ℂ)
  have hsm := TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions
    (summable_exp_fourier_mul_pow (n := n) ht)
  have heq : (fun y : Fin n → ℝ ↦
      (torusHeatKernel n t (fun i ↦ (y i : UnitAddCircle)) : ℂ)) =
      fun y ↦ ∑' k : Fin n → ℤ, c k • mFourier k (fun i ↦ (y i : UnitAddCircle)) :=
    funext fun y ↦ ((hasSum_torusHeatKernel_mFourier (n := n) ht).map
      (ContinuousMap.evalCLM ℂ (fun i ↦ (y i : UnitAddCircle)))
      (ContinuousMap.evalCLM ℂ _).continuous).tsum_eq.symm
  have hcdR : ContDiff ℝ ∞ fun y : Fin n → ℝ ↦
      torusHeatKernel n t (fun i ↦ (y i : UnitAddCircle)) := by
    have hcdC : ContDiff ℝ ∞ fun y : Fin n → ℝ ↦
        (torusHeatKernel n t (fun i ↦ (y i : UnitAddCircle)) : ℂ) := by
      rw [heq]; exact TauCeti.UnitAddTorus.mem_smoothFunctions.1 hsm
    simpa [Function.comp_def] using Complex.reCLM.contDiff.comp hcdC
  exact hcdR.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).contDiff

/-! ### 3. Gradient of the Periodic Heat Kernel -/

/-- The **gradient of the periodic heat kernel** on `UnitAddTorus (Fin n)` at time `t`, defined by
spatial periodization of `∇ (TauCeti.heatKernel t)` over `ℤ^n`. -/
def torusHeatKernelGrad (n : ℕ) (t : ℝ) (z : UnitAddTorus (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑' m : Fin n → ℤ,
    ∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ)
      (toLp 2 (fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ) + (m i : ℝ)))

/-- Unfolding formula for `torusHeatKernelGrad`. -/
theorem torusHeatKernelGrad_def (n : ℕ) (t : ℝ) (z : UnitAddTorus (Fin n)) :
    torusHeatKernelGrad n t z =
      ∑' m : Fin n → ℤ,
        ∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ)
          (toLp 2 (fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ) + (m i : ℝ))) := rfl

/-- The lift of `torusHeatKernelGrad` equals the lattice sum of `∇ (TauCeti.heatKernel t)`. -/
theorem torusHeatKernelGrad_coe {n : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    torusHeatKernelGrad n t (fun i ↦ (x.ofLp i : UnitAddCircle)) =
      ∑' m : Fin n → ℤ,
        ∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ)
          (x + toLp 2 (fun i ↦ (m i : ℝ))) :=
  tsum_repIco_projTorus_add_intVec (∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ)) x

/-- The gradient of the lifted periodic heat kernel equals `torusHeatKernelGrad`. -/
theorem gradient_torusHeatKernel_coe {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦
        torusHeatKernel n t (fun i ↦ (y.ofLp i : UnitAddCircle))) x =
      torusHeatKernelGrad n t (fun i ↦ (x.ofLp i : UnitAddCircle)) := by
  simp_rw [torusHeatKernel_coe, torusHeatKernelGrad_coe]
  obtain ⟨v, hv, hvb⟩ := summable_norm_iteratedFDeriv_heatKernel_bound (n := n) ht 1 (‖x‖ + 1)
  have hfderiv : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑' m : Fin n → ℤ, TauCeti.heatKernel t (y + intVec m))
      (∑' m : Fin n → ℤ, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        TauCeti.heatKernel t (y + intVec m)) x) x := by
    refine hasFDerivAt_tsum_of_isPreconnected hv isOpen_ball (convex_ball x 1).isPreconnected
      (fun m y _ ↦ (((TauCeti.contDiff_heatKernel t (k := ⊤)).comp
        (contDiff_id.add contDiff_const)).differentiable (by simp) y).hasFDerivAt)
      (fun m y hy ↦ by
        simpa [norm_iteratedFDeriv_one] using hvb m y (by
          rw [mem_ball, dist_eq_norm] at hy; linarith [norm_sub_norm_le y x]))
      (mem_ball_self one_pos) (summable_heatKernel_add_intVec ht x) (mem_ball_self one_pos)
  have hsum_fd : Summable fun m : Fin n → ℤ ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel t (y + intVec m)) x :=
    Summable.of_norm_bounded hv fun m ↦ by
      simpa [norm_iteratedFDeriv_one] using hvb m x (by linarith)
  rw [gradient, hfderiv.fderiv]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
    (∑' m, fderiv ℝ (fun y ↦ TauCeti.heatKernel t (y + intVec m)) x) = _
  rw [(InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.map_tsum hsum_fd]
  refine tsum_congr fun m ↦ ?_
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (fun y ↦ TauCeti.heatKernel t (y + intVec m)) x) = _
  rw [fderiv_comp_add_right]; rfl

/-- The periodic heat kernel gradient is odd: `∇ p_t(-z) = -∇ p_t(z)`. -/
@[simp]
theorem torusHeatKernelGrad_neg {n : ℕ} (t : ℝ) (z : UnitAddTorus (Fin n)) :
    torusHeatKernelGrad n t (-z) = -torusHeatKernelGrad n t z := by
  obtain ⟨x, rfl⟩ := surjective_projTorus n z
  rw [show -projTorus x = projTorus (-x) by ext i; simp [projTorus], torusHeatKernelGrad_coe,
    torusHeatKernelGrad_coe, ← tsum_neg,
    ← (Equiv.neg (Fin n → ℤ)).tsum_eq fun m ↦
      -∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) (x + intVec m)]
  refine tsum_congr fun m ↦ ?_
  have h1 : -x + intVec m = -(x + intVec (-m)) := by ext i; simp [add_comm]
  exact (congrArg (∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ)) h1).trans
    (gradient_heatKernel_neg t _)

/-- The lift of `torusHeatKernelGrad` to `EuclideanSpace ℝ (Fin n)` is `C^∞` for `t > 0`. -/
theorem contDiff_torusHeatKernelGrad_coe {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        torusHeatKernelGrad n t (fun i ↦ (x.ofLp i : UnitAddCircle))) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ torusHeatKernelGrad n t (projTorus x)) =
      ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ torusHeatKernel n t (projTorus y)) from
    funext fun x ↦ (gradient_torusHeatKernel_coe ht x).symm]
  exact (contDiff_torusHeatKernel_coe ht).gradient_right (by simp)

/-- The periodic heat kernel gradient is continuous on `UnitAddTorus (Fin n)` for `t > 0`. -/
theorem continuous_torusHeatKernelGrad {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (torusHeatKernelGrad n t) :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2
    ((contDiff_torusHeatKernelGrad_coe ht).continuous.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)))

/-- Convolution on the unit torus with `torusHeatKernelGrad n t` equals the gradient of the
Euclidean heat convolution with the periodic lift of `g`. -/
theorem torusHeatKernelGrad_conv_eq {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : UnitAddTorus (Fin n) → ℝ} (hg : Continuous g) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y : UnitAddTorus (Fin n),
        g y • torusHeatKernelGrad n t ((fun i ↦ (x.ofLp i : UnitAddCircle)) - y) =
      ∇ (TauCeti.heatKernel t ⋆
        (fun w : EuclideanSpace ℝ (Fin n) ↦ g (fun i ↦ (w.ofLp i : UnitAddCircle)))) x := by
  set glift : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ g (projTorus w)
  have hglift_cont : Continuous glift := hg.comp (continuous_projTorus n)
  obtain ⟨M, _, hM⟩ := exists_bound_continuous hg
  have hgrad_int : Integrable (∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    (TauCeti.integrable_iteratedFDeriv_heatKernel (E := EuclideanSpace ℝ (Fin n)) ht 1).norm.mono'
      (TauCeti.measurable_gradient _).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by rw [TauCeti.norm_gradient_eq_norm_fderiv, norm_iteratedFDeriv_one])
  have hF_int : Integrable fun w : EuclideanSpace ℝ (Fin n) ↦
      glift (x - w) • ∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) w :=
    (hgrad_int.norm.const_mul M).mono'
      (((hglift_cont.comp (continuous_const.sub continuous_id)).smul
        ((TauCeti.contDiff_heatKernel t (k := ⊤)).continuous_gradient (by simp)))
          |>.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  have hsub : ∫ y : UnitAddTorus (Fin n), g y • torusHeatKernelGrad n t (projTorus x - y) =
      ∫ z : UnitAddTorus (Fin n), g (projTorus x - z) • torusHeatKernelGrad n t z := by
    simpa [sub_sub_cancel] using integral_sub_left_eq_self
      (fun y ↦ g (projTorus x - y) • torusHeatKernelGrad n t y)
      (volume : Measure (UnitAddTorus (Fin n))) (projTorus x)
  have hterm (z : UnitAddTorus (Fin n)) :
      g (projTorus x - z) • torusHeatKernelGrad n t z =
        ∑' m : Fin n → ℤ,
          glift (x - (repIco z + intVec m)) •
            ∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) (repIco z + intVec m) := by
    change g (projTorus x - z) •
      (∑' m, ∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) (repIco z + intVec m)) = _
    rw [← (summable_norm_grad_heatKernel_add_intVec ht (repIco z)).of_norm.tsum_const_smul
      (g (projTorus x - z))]
    congr 1 with m
    rw [show glift (x - (repIco z + intVec m)) = g (projTorus x - z) by
      dsimp only [glift]; congr 1; ext i; simp [projTorus, intVec, AddCircle.coe_equivIco]]
  rw [hsub]; simp_rw [hterm]; rw [integral_periodize_eq hF_int]
  refine (ext_inner_right ℝ fun v ↦ ?_).symm
  rw [inner_gradient_left]
  have hconv := TauCeti.iteratedFDeriv_heatKernel_convolution ht hglift_cont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ hM (projTorus y)) 1 x
  have hint_ml : Integrable fun w : EuclideanSpace ℝ (Fin n) ↦
      (iteratedFDeriv ℝ 1 (TauCeti.heatKernel t) w).smulRight (glift (x - w)) :=
    ((TauCeti.integrable_iteratedFDeriv_heatKernel ht 1).norm.mul_const M).mono'
      ((((ContinuousMultilinearMap.smulRightL ℝ
          (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin n)) ℝ).continuous.comp
        ((TauCeti.contDiff_heatKernel t (k := ⊤)).continuous_iteratedFDeriv le_top)).clm_apply
          (hglift_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [ContinuousMultilinearMap.norm_smulRight]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
  rw [show fderiv ℝ (TauCeti.heatKernel t ⋆ glift) x v =
      (iteratedFDeriv ℝ 1 (TauCeti.heatKernel t ⋆ glift) x) ![v] by
      rw [iteratedFDeriv_one_apply]; rfl,
    hconv, ContinuousMultilinearMap.integral_apply hint_ml, real_inner_comm,
    ← innerSL_apply_apply ℝ v, ← (innerSL ℝ v).integral_comp_comm hF_int]
  congr 1 with w
  simp [ContinuousMultilinearMap.smulRight_apply, iteratedFDeriv_one_apply, innerSL_apply_apply,
    mul_comm]

/-! ### 4. Large-Time Exponential Decay (`t ≥ 1`) -/

/-- For `t ≥ 1`, `|torusHeatKernel n t z - 1|` decays exponentially in `t`, uniformly in `z`. -/
theorem exists_bound_torusHeatKernel_sub_one_ge_one (n : ℕ) :
    ∃ C > 0, ∀ t ≥ 1, ∀ z : UnitAddTorus (Fin n),
      |torusHeatKernel n t z - 1| ≤ C * Real.exp (-2 * π ^ 2 * t) := by
  have hsum_lat := summable_exp_neg_mul_norm_intVec_sq (n := n) (c := 2 * π ^ 2) (by positivity)
  set S : ℝ := ∑' k : Fin n → ℤ, Real.exp (-(2 * π ^ 2) * ‖intVec k‖ ^ 2)
  refine ⟨S, tsum_exp_neg_mul_norm_intVec_sq_pos (by positivity), fun t ht z ↦ ?_⟩
  have hpt := (hasSum_torusHeatKernel_mFourier (n := n) (by linarith : 0 < t)).map
    (ContinuousMap.evalCLM ℂ z) (ContinuousMap.evalCLM ℂ z).continuous
  have hdiff : ((torusHeatKernel n t z - 1 : ℝ) : ℂ) =
      ∑' k : Fin n → ℤ, if k = 0 then (0 : ℂ) else
        (Real.exp (-4 * π ^ 2 * t * ∑ i : Fin n, (k i : ℝ) ^ 2) : ℂ) • mFourier k z := by
    have hval : (torusHeatKernel n t z : ℂ) = ∑' k : Fin n → ℤ,
        (Real.exp (-4 * π ^ 2 * t * ∑ i : Fin n, (k i : ℝ) ^ 2) : ℂ) • mFourier k z :=
      hpt.tsum_eq.symm
    rw [Complex.ofReal_sub, Complex.ofReal_one, hval,
      (show Summable fun k : Fin n → ℤ ↦
        (Real.exp (-4 * π ^ 2 * t * ∑ i : Fin n, (k i : ℝ) ^ 2) : ℂ) • mFourier k z from
        hpt.summable).tsum_eq_add_tsum_ite 0]
    simp [mFourier_zero]
  have hbound (k : Fin n → ℤ) :
      ‖if k = 0 then (0 : ℂ) else
          (Real.exp (-4 * π ^ 2 * t * ∑ i : Fin n, (k i : ℝ) ^ 2) : ℂ) • mFourier k z‖ ≤
        Real.exp (-2 * π ^ 2 * t) * Real.exp (-(2 * π ^ 2) * ‖intVec k‖ ^ 2) := by
    split_ifs with hk
    · rw [norm_zero]; positivity
    · rw [norm_smul, norm_mFourier_apply, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← norm_intVec_sq]
      have hge1 := one_le_norm_intVec_sq hk
      exact Real.exp_le_exp.2 (by
        have : t ≤ t * ‖intVec k‖ ^ 2 := by nlinarith
        have : ‖intVec k‖ ^ 2 ≤ t * ‖intVec k‖ ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos Real.pi_pos])
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
  exact (tsum_of_norm_bounded (hsum_lat.mul_left _).hasSum hbound).trans_eq
    (by rw [tsum_mul_left, mul_comm])

/-- For `t ≥ 1`, `‖torusHeatKernelGrad n t z‖` decays exponentially in `t`, uniformly in `z`. -/
theorem exists_bound_torusHeatKernelGrad_ge_one (n : ℕ) :
    ∃ C > 0, ∀ t ≥ 1, ∀ z : UnitAddTorus (Fin n),
      ‖torusHeatKernelGrad n t z‖ ≤ C * Real.exp (-2 * π ^ 2 * t) := by
  have hsum_lat := summable_exp_neg_mul_norm_intVec_sq (n := n) (c := π ^ 2) (by positivity)
  obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_neg_le (a := (1 : ℝ) / 2) (b := π ^ 2)
    (by positivity) (by positivity)
  set S : ℝ := ∑' k : Fin n → ℤ, Real.exp (-(π ^ 2) * ‖intVec k‖ ^ 2)
  have hS : 0 < S := tsum_exp_neg_mul_norm_intVec_sq_pos (by positivity)
  refine ⟨2 * π * (n + 1 : ℝ) * max 1 M * S, by positivity, fun t ht z ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  obtain ⟨x, rfl⟩ := surjective_projTorus n z
  rw [← gradient_torusHeatKernel_coe ht0 x]
  set fC : UnitAddTorus (Fin n) → ℂ := fun w ↦ (torusHeatKernel n t w : ℂ)
  have hfC_sm : fC ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
    mem_smoothFunctions_ofReal (contDiff_torusHeatKernel_coe (n := n) ht0)
  have hcoord (j : Fin n) :
      |((∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ torusHeatKernel n t (projTorus y)) x).ofLp j)| ≤
        2 * π * max 1 M * S * Real.exp (-2 * π ^ 2 * t) := by
    set g : UnitAddTorus (Fin n) → ℂ := lineDeriv fC (Pi.single j 1)
    have hcoeff (k : Fin n → ℤ) :
        mFourierCoeff g k = (2 * π * I * (k j : ℂ)) * mFourierCoeff fC k := by
      rw [mFourierCoeff_lineDeriv ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 hfC_sm).of_le
          (by simp)) (Pi.single j 1) k,
        Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
          (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
      simp
    have hval : ((∇ (fun y : EuclideanSpace ℝ (Fin n) ↦
          torusHeatKernel n t (projTorus y)) x).ofLp j : ℂ) = g (projTorus x) := by
      have hproj : (∇ (fun y : EuclideanSpace ℝ (Fin n) ↦
            torusHeatKernel n t (projTorus y)) x).ofLp j =
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ torusHeatKernel n t (projTorus y)) x
            (EuclideanSpace.single j 1) := by
        rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
      have hsi : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j 1 := by
        ext i; simp [EuclideanSpace.single, Pi.single_apply]
      rw [hproj, ← lineDeriv_ofReal_projTorus (contDiff_torusHeatKernel_coe ht0)
        (EuclideanSpace.single j 1) x, hsi]
    have hg_tsum : g (projTorus x) = ∑' k : Fin n → ℤ,
        ((2 * π * I * (k j : ℂ)) * mFourierCoeff fC k) • mFourier k (projTorus x) :=
      (Pi.hasSum.1 (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier
        (lineDeriv_mem_smoothFunctions hfC_sm _)) (projTorus x)).tsum_eq.symm.trans
        (tsum_congr fun k ↦ by rw [Pi.smul_apply, ← hcoeff k])
    have hterm_bound (k : Fin n → ℤ) :
        ‖((2 * π * I * (k j : ℂ)) * mFourierCoeff fC k) • mFourier k (projTorus x)‖ ≤
          2 * π * max 1 M * Real.exp (-2 * π ^ 2 * t) * Real.exp (-(π ^ 2) * ‖intVec k‖ ^ 2) := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul, smul_eq_mul, norm_zero]
        positivity
      · rw [mFourierCoeff_torusHeatKernel ht0, norm_smul, norm_mFourier_apply, mul_one, norm_mul,
          norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← norm_intVec_sq]
        have hge1 := one_le_norm_intVec_sq hk
        have hkj : |(k j : ℝ)| ≤ ‖intVec k‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intVec k) j
        have hsqrt : ‖intVec k‖ = (‖intVec k‖ ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← rpow_two ‖intVec k‖, ← rpow_mul (norm_nonneg _)]; norm_num
        have hexp_le : -4 * π ^ 2 * t * ‖intVec k‖ ^ 2 ≤
            (-2 * π ^ 2 * t) + (-(π ^ 2) * ‖intVec k‖ ^ 2) + (-(π ^ 2) * ‖intVec k‖ ^ 2) := by
          have : t ≤ t * ‖intVec k‖ ^ 2 := by nlinarith
          have : ‖intVec k‖ ^ 2 ≤ t * ‖intVec k‖ ^ 2 := by nlinarith
          nlinarith [sq_pos_of_pos Real.pi_pos]
        set q : ℝ := ‖intVec k‖ ^ 2
        calc (2 * π * |(k j : ℝ)|) * Real.exp (-4 * π ^ 2 * t * q)
            ≤ (2 * π * q ^ ((1 : ℝ) / 2)) * (Real.exp (-2 * π ^ 2 * t) *
                Real.exp (-(π ^ 2) * q) * Real.exp (-(π ^ 2) * q)) := by
              refine mul_le_mul (by rw [← hsqrt]; gcongr) ?_ (Real.exp_pos _).le (by positivity)
              rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 hexp_le
          _ = 2 * π * (q ^ ((1 : ℝ) / 2) * Real.exp (-(π ^ 2) * q)) *
                Real.exp (-2 * π ^ 2 * t) * Real.exp (-(π ^ 2) * q) := by ring
          _ ≤ 2 * π * max 1 M * Real.exp (-2 * π ^ 2 * t) * Real.exp (-(π ^ 2) * q) := by
              gcongr
              exact (show q ^ ((1 : ℝ) / 2) * Real.exp (-(π ^ 2) * q) ≤ M by
                simpa [neg_mul] using hM q (by linarith)).trans (le_max_right _ _)
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hval, hg_tsum]
    exact (tsum_of_norm_bounded (hsum_lat.mul_left _).hasSum hterm_bound).trans_eq
      (by rw [tsum_mul_left]; ring)
  calc ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ torusHeatKernel n t (projTorus y)) x‖
      ≤ ∑ j : Fin n,
          |(∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ torusHeatKernel n t (projTorus y)) x).ofLp j| :=
        norm_le_sum_abs_ofLp _
    _ ≤ ∑ _j : Fin n, (2 * π * max 1 M * S * Real.exp (-2 * π ^ 2 * t)) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ ≤ 2 * π * (n + 1 : ℝ) * max 1 M * S * Real.exp (-2 * π ^ 2 * t) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpos : 0 ≤ 2 * π * max 1 M * S * Real.exp (-2 * π ^ 2 * t) := by positivity
        nlinarith

/-! ### 5. Small-Time `L¹` and Off-Diagonal Bounds (`0 < t ≤ 1`) -/

/-- For every `t > 0`, `∫ z, |torusHeatKernel n t z - 1| ≤ 2`. -/
theorem integral_abs_torusHeatKernel_sub_one_le {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ z : UnitAddTorus (Fin n), |torusHeatKernel n t z - 1| ≤ 2 := by
  have hp_int : Integrable (torusHeatKernel n t) :=
    (continuous_torusHeatKernel ht).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc ∫ z : UnitAddTorus (Fin n), |torusHeatKernel n t z - 1|
      ≤ ∫ z : UnitAddTorus (Fin n), (torusHeatKernel n t z + 1) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hp_int.add (integrable_const 1))
          (ae_of_all _ fun z ↦ (abs_sub _ _).trans_eq <| by
            rw [abs_of_pos (torusHeatKernel_pos ht z), abs_one])
    _ = 2 := by
        rw [integral_add hp_int (integrable_const 1), integral_torusHeatKernel ht]
        simp [probReal_univ]; norm_num

/-- Scale-invariant `L¹` bound on the periodic heat kernel gradient: there exists `C > 0` such that
`∫ z, ‖torusHeatKernelGrad n t z‖ ≤ C * t ^ (-1/2)` for all `t > 0`. -/
theorem exists_integral_norm_torusHeatKernelGrad_le (n : ℕ) :
    ∃ C > 0, ∀ t, 0 < t →
      ∫ z : UnitAddTorus (Fin n), ‖torusHeatKernelGrad n t z‖ ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := EuclideanSpace ℝ (Fin n)) 1
  refine ⟨max C₀ 1, by positivity, fun t ht ↦ ?_⟩
  have hgrad_norm_int :
      Integrable fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) x‖ :=
    (TauCeti.integrable_iteratedFDeriv_heatKernel (E := EuclideanSpace ℝ (Fin n)) ht 1).norm.congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [norm_iteratedFDeriv_one,
        TauCeti.norm_gradient_eq_norm_fderiv])
  have hper_int : Integrable fun z : UnitAddTorus (Fin n) ↦
      ∑' m : Fin n → ℤ,
        ‖∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) (repIco z + intVec m)‖ :=
    (continuous_periodize_of_bound
      ((TauCeti.contDiff_heatKernel t (k := ⊤)).continuous_gradient (by simp)).norm fun R ↦
        let ⟨v', hv', hv'b⟩ := summable_norm_iteratedFDeriv_heatKernel_bound (n := n) ht 1 R
        ⟨v', hv', fun m x hx ↦ by
          have h1 := hv'b m x hx
          rw [norm_iteratedFDeriv_one, fderiv_comp_add_right,
            ← TauCeti.norm_gradient_eq_norm_fderiv] at h1
          simpa using h1⟩).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc ∫ z : UnitAddTorus (Fin n), ‖torusHeatKernelGrad n t z‖
      ≤ ∫ z : UnitAddTorus (Fin n), ∑' m : Fin n → ℤ,
          ‖∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) (repIco z + intVec m)‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hper_int
          (ae_of_all _ fun z ↦ norm_tsum_le_tsum_norm
            (summable_norm_grad_heatKernel_add_intVec ht (repIco z)))
    _ = ∫ x : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) x‖ := by
        rw [integral_periodize_eq hgrad_norm_int]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [norm_iteratedFDeriv_one, TauCeti.norm_gradient_eq_norm_fderiv])
    _ ≤ C₀ * t ^ (-(1 : ℝ) / 2) := by simpa using hC₀ t ht
    _ ≤ max C₀ 1 * t ^ (-(1 / 2 : ℝ)) := by rw [neg_div]; gcongr; exact le_max_left _ _

private lemma exists_bound_tsum_iteratedFDeriv_heatKernel_off_ball (n k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n),
      (∀ i, |x.ofLp i| ≤ 1 / 2) → δ ≤ ‖x‖ →
      ∑' m : Fin n → ℤ, ‖iteratedFDeriv ℝ k (TauCeti.heatKernel t) (x + intVec m)‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp
    (E := EuclideanSpace ℝ (Fin n)) k
  set r : ℝ := min δ (1 / 2); have hr : 0 < r := lt_min hδ (by norm_num)
  set a : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + k : ℝ) / 2
  obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_neg_le (a := a) (b := r ^ 2 / 16)
    (by positivity) (by positivity)
  have hsum_lat := summable_exp_neg_mul_norm_intVec_sq (n := n) (c := 1 / 32) (by positivity)
  set S : ℝ := ∑' m : Fin n → ℤ, Real.exp (-(1 / 32 : ℝ) * ‖intVec m‖ ^ 2)
  have hS : 0 < S := tsum_exp_neg_mul_norm_intVec_sq_pos (by positivity)
  set B : ℝ := max C₀ 1 * M * Real.exp ((n : ℝ) / 64)
  refine ⟨B * S, by positivity, fun t ⟨ht0, ht1⟩ x hx_box hxδ ↦ ?_⟩
  have hnorm_x_sq : ‖x‖ ^ 2 ≤ (n : ℝ) / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x.ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx_box i) 2
      _ = (n : ℝ) / 4 := by simp; ring
  have hterm (m : Fin n → ℤ) :
      ‖iteratedFDeriv ℝ k (TauCeti.heatKernel t) (x + intVec m)‖ ≤
        B * Real.exp (-(1 / 32 : ℝ) * ‖intVec m‖ ^ 2) := by
    have hxm_ge_r : r ≤ ‖x + intVec m‖ := by
      rcases eq_or_ne m 0 with rfl | hm
      · rw [show intVec (0 : Fin n → ℤ) = 0 by ext i; simp, add_zero]
        exact (min_le_left _ _).trans hxδ
      · obtain ⟨i₀, hi₀⟩ : ∃ i, m i ≠ 0 := by simpa [funext_iff] using hm
        have hm1 : (1 : ℝ) ≤ |(m i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
        have hcoord : (1 / 2 : ℝ) ≤ |x.ofLp i₀ + (m i₀ : ℝ)| := by
          have h1 := abs_sub_abs_le_abs_add (m i₀ : ℝ) (x.ofLp i₀)
          rw [add_comm] at h1; linarith [hx_box i₀]
        exact (min_le_right _ _).trans (hcoord.trans (by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x + intVec m) i₀))
    have hxm_sq_ge : r ^ 2 ≤ ‖x + intVec m‖ ^ 2 := pow_le_pow_left₀ hr.le hxm_ge_r 2
    have hm_sq_le : ‖intVec m‖ ^ 2 ≤ 2 * ‖x + intVec m‖ ^ 2 + (n : ℝ) / 2 := by
      have : ‖intVec m‖ ≤ ‖x + intVec m‖ + ‖x‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (x + intVec m) x
      nlinarith [sq_nonneg (‖x + intVec m‖ - ‖x‖), norm_nonneg (intVec m), hnorm_x_sq]
    have hexp_le : -‖x + intVec m‖ ^ 2 / (8 * t) ≤
        -(r ^ 2 / 16) * t⁻¹ + ((n : ℝ) / 64 + -(1 / 32 : ℝ) * ‖intVec m‖ ^ 2) := by
      have h1 : -‖x + intVec m‖ ^ 2 / (16 * t) ≤ -(r ^ 2 / 16) * t⁻¹ := by
        rw [show -‖x + intVec m‖ ^ 2 / (16 * t) = -(‖x + intVec m‖ ^ 2 / 16) * t⁻¹ by ring]
        nlinarith [inv_pos.2 ht0]
      have h2 : -‖x + intVec m‖ ^ 2 / (16 * t) ≤ -‖x + intVec m‖ ^ 2 / 16 := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      linarith [show -‖x + intVec m‖ ^ 2 / (8 * t) =
        -‖x + intVec m‖ ^ 2 / (16 * t) + -‖x + intVec m‖ ^ 2 / (16 * t) by ring]
    have htpow : t ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + k : ℝ) / 2) = (t⁻¹) ^ a := by
      rw [inv_rpow ht0.le, ← rpow_neg ht0.le]; congr 1; simp only [a, neg_div]
    calc ‖iteratedFDeriv ℝ k (TauCeti.heatKernel t) (x + intVec m)‖
        ≤ C₀ * t ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + k : ℝ) / 2) *
            Real.exp (-‖x + intVec m‖ ^ 2 / (8 * t)) := hC₀ t ht0 (x + intVec m)
      _ ≤ max C₀ 1 * (t⁻¹) ^ a * (Real.exp (-(r ^ 2 / 16) * t⁻¹) *
            (Real.exp ((n : ℝ) / 64) * Real.exp (-(1 / 32 : ℝ) * ‖intVec m‖ ^ 2))) := by
          rw [htpow]
          refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ?_
            (Real.exp_pos _).le (by positivity)
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 hexp_le
      _ = max C₀ 1 * ((t⁻¹) ^ a * Real.exp (-(r ^ 2 / 16) * t⁻¹)) *
            Real.exp ((n : ℝ) / 64) * Real.exp (-(1 / 32 : ℝ) * ‖intVec m‖ ^ 2) := by ring
      _ ≤ B * Real.exp (-(1 / 32 : ℝ) * ‖intVec m‖ ^ 2) := by
          dsimp only [B]; gcongr; simpa [neg_mul] using hM t⁻¹ (inv_pos.2 ht0)
  exact (Summable.tsum_le_tsum hterm
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hsum_lat.mul_left B))
    (hsum_lat.mul_left B)).trans_eq tsum_mul_left

/-- Off-diagonal uniform bound on `torusHeatKernel` for small times `t ∈ (0, 1]`. -/
theorem exists_bound_torusHeatKernel_off_ball (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n),
      (∀ i, |x.ofLp i| ≤ 1 / 2) → δ ≤ ‖x‖ →
      |torusHeatKernel n t (fun i ↦ (x.ofLp i : UnitAddCircle))| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_tsum_iteratedFDeriv_heatKernel_off_ball n 0 hδ
  refine ⟨C, hC0, fun t ht x hx_box hxδ ↦ ?_⟩
  rw [abs_of_pos (torusHeatKernel_pos ht.1 _), torusHeatKernel_coe]
  refine (le_of_eq ?_).trans (hC t ht x hx_box hxδ)
  congr 1 with m
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht.1 _).le]

/-- Off-diagonal uniform bound on `torusHeatKernelGrad` for small times `t ∈ (0, 1]`. -/
theorem exists_bound_torusHeatKernelGrad_off_ball (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n),
      (∀ i, |x.ofLp i| ≤ 1 / 2) → δ ≤ ‖x‖ →
      ‖torusHeatKernelGrad n t (fun i ↦ (x.ofLp i : UnitAddCircle))‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_tsum_iteratedFDeriv_heatKernel_off_ball n 1 hδ
  refine ⟨C, hC0, fun t ht x hx_box hxδ ↦ ?_⟩
  rw [torusHeatKernelGrad_coe]
  refine (norm_tsum_le_tsum_norm (summable_norm_grad_heatKernel_add_intVec ht.1 x)).trans ?_
  refine (le_of_eq ?_).trans (hC t ht x hx_box hxδ)
  congr 1 with m; rw [norm_iteratedFDeriv_one, TauCeti.norm_gradient_eq_norm_fderiv]

/-! ### 6. Heat Semigroup Duhamel and Representation Identities -/

private lemma continuous_of_contDiff_projTorus {n : ℕ} {u : UnitAddTorus (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ u (projTorus x))) : Continuous u :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2
    (hu.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)))

private lemma contDiff_of_eq_neg_laplacian {n : ℕ} {u F : UnitAddTorus (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ u (projTorus x)))
    (hF : ∀ x : EuclideanSpace ℝ (Fin n),
      F (projTorus x) = -Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (projTorus y)) x) :
    ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin n) ↦ F (projTorus w)) := by
  rw [show (fun w ↦ F (projTorus w)) = fun w ↦ -Δ (fun y ↦ u (projTorus y)) w from funext hF]
  exact (hu.laplacian (by simp)).neg

private lemma integral_eq_zero_of_mFourierCoeff_zero {n : ℕ} {g : UnitAddTorus (Fin n) → ℝ}
    (hg : Continuous g)
    (h0 : mFourierCoeff (fun z : UnitAddTorus (Fin n) ↦ (g z : ℂ)) 0 = 0) :
    ∫ z : UnitAddTorus (Fin n), g z = 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero, mFourier_zero] at h0
  have hint : Integrable g := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre : Complex.reCLM (∫ z : UnitAddTorus (Fin n), Complex.ofRealCLM (g z)) = 0 := by
    rw [show ∫ z : UnitAddTorus (Fin n), Complex.ofRealCLM (g z) = 0 by
      simpa [one_apply] using h0, map_zero]
  rw [← Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint)] at hre
  simpa using hre

private lemma exists_descend_fderiv {n : ℕ} {u : UnitAddTorus (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ u (projTorus x)))
    (v : EuclideanSpace ℝ (Fin n)) :
    ∃ g : UnitAddTorus (Fin n) → ℝ,
      (∀ x : EuclideanSpace ℝ (Fin n),
        g (projTorus x) = fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (projTorus y)) x v) ∧
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ g (projTorus x)) ∧
      (∀ z : UnitAddTorus (Fin n),
        (g z : ℂ) = lineDeriv (fun w : UnitAddTorus (Fin n) ↦ (u w : ℂ)) v.ofLp z) ∧
      ∫ z : UnitAddTorus (Fin n), g z = 0 := by
  set g : UnitAddTorus (Fin n) → ℝ :=
    fun z ↦ (lineDeriv (fun w : UnitAddTorus (Fin n) ↦ (u w : ℂ)) v.ofLp z).re
  have hlift (x : EuclideanSpace ℝ (Fin n)) :
      g (projTorus x) = fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (projTorus y)) x v := by
    simp [g, lineDeriv_ofReal_projTorus hu v x]
  have hg_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ g (projTorus x)) := by
    simpa only [hlift] using (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hg_C (z : UnitAddTorus (Fin n)) :
      (g z : ℂ) = lineDeriv (fun w : UnitAddTorus (Fin n) ↦ (u w : ℂ)) v.ofLp z := by
    obtain ⟨x, rfl⟩ := surjective_projTorus n z; rw [hlift, lineDeriv_ofReal_projTorus hu v x]
  refine ⟨g, hlift, hg_cd, hg_C, integral_eq_zero_of_mFourierCoeff_zero
    (continuous_of_contDiff_projTorus hg_cd) ?_⟩
  rw [show (fun z ↦ (g z : ℂ)) = lineDeriv (fun w ↦ (u w : ℂ)) v.ofLp from funext hg_C,
    mFourierCoeff_lineDeriv ((TauCeti.UnitAddTorus.mem_smoothFunctions.1
      (mem_smoothFunctions_ofReal hu)).of_le (by simp)) v.ofLp 0]
  simp

private lemma exists_bound_iteratedFDeriv_periodic {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : UnitAddTorus (Fin n) → E}
    (hu : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ u (projTorus x))) (k : ℕ) :
    ∃ M, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ u (projTorus y)) x‖ ≤ M := by
  have hper (m : Fin n → ℤ) : Function.Periodic
      (fun y : Fin n → ℝ ↦
        iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin n) ↦ u (projTorus w)) (toLp 2 y))
      (fun i ↦ (m i : ℝ)) := fun y ↦ by
    dsimp only
    rw [show toLp 2 (y + fun i ↦ (m i : ℝ)) = toLp 2 y + intVec m by ext i; simp]
    exact (show Function.Periodic (fun w ↦ u (projTorus w)) (intVec m) from
      fun w ↦ by simp [projTorus_add_intVec]).iteratedFDeriv k (toLp 2 y)
  obtain ⟨g, hg, hgx⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
    ((hu.continuous_iteratedFDeriv (by simp)).comp (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)))
    hper
  exact ⟨‖(⟨g, hg⟩ : C(UnitAddTorus (Fin n), _))‖, fun x ↦ by
    rw [show iteratedFDeriv ℝ k (fun y ↦ u (projTorus y)) x = g (projTorus x) from
      (hgx x.ofLp).symm]
    exact (ContinuousMap.mk g hg).norm_coe_le_norm _⟩

private lemma fderiv_heatKernel_convolution_right {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin n) → E} (hφ : ContDiff ℝ 1 φ)
    (hM0 : ∃ M, ∀ x, ‖φ x‖ ≤ M) (hM1 : ∃ M, ∀ x, ‖fderiv ℝ φ x‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (TauCeti.heatKernel t ⋆ φ) x =
      ∫ y, TauCeti.heatKernel t y • fderiv ℝ φ (x - y) := by
  obtain ⟨M₀, hM₀⟩ := hM0; obtain ⟨M₁, hM₁⟩ := hM1
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun x y ↦ TauCeti.heatKernel t y • φ (x - y))
    (F' := fun x y ↦ TauCeti.heatKernel t y • fderiv ℝ φ (x - y))
    (bound := fun y ↦ TauCeti.heatKernel t y * M₁) (x₀ := x) univ_mem
    (Eventually.of_forall fun z ↦
      ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.smul
        (hφ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (integrable_heatKernel_smul_bounded ht hφ.continuous hM₀ x)
    (((TauCeti.contDiff_heatKernel t (k := 0)).continuous.smul
      ((hφ.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (ae_of_all _ fun y z _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht y).le]
      exact mul_le_mul_of_nonneg_left (hM₁ _) (TauCeti.heatKernel_pos ht y).le)
    ((TauCeti.integrable_heatKernel ht).mul_const M₁)
    (ae_of_all _ fun y z _ ↦ by
      have h1 : HasFDerivAt (fun w ↦ φ (w - y)) (fderiv ℝ φ (z - y)) z := by
        simpa [Function.comp_def] using
          (hφ.differentiable one_ne_zero (z - y)).hasFDerivAt.comp z
            ((hasFDerivAt_id z).sub_const y)
      exact h1.const_smul (TauCeti.heatKernel t y))
  rw [show (TauCeti.heatKernel t ⋆ φ) = fun z ↦ ∫ y, TauCeti.heatKernel t y • φ (z - y) from
    funext fun z ↦ by simp [convolution_def]]
  exact hdiff.fderiv

private lemma laplacian_heatKernel_convolution_right {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin n) → E} (hφ : ContDiff ℝ 2 φ)
    (hM0 : ∃ M, ∀ x, ‖φ x‖ ≤ M) (hM1 : ∃ M, ∀ x, ‖fderiv ℝ φ x‖ ≤ M)
    (hM2 : ∃ M, ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (TauCeti.heatKernel t ⋆ φ) x = (TauCeti.heatKernel t ⋆ Δ φ) x := by
  have h1 : fderiv ℝ (TauCeti.heatKernel t ⋆ φ) = TauCeti.heatKernel t ⋆ fderiv ℝ φ :=
    funext fun z ↦ by
      rw [fderiv_heatKernel_convolution_right ht (hφ.of_le (by norm_num)) hM0 hM1 z,
        convolution_def]; rfl
  have h2 : fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t ⋆ φ)) x =
      ∫ y, TauCeti.heatKernel t y • fderiv ℝ (fderiv ℝ φ) (x - y) := by
    rw [h1]; exact fderiv_heatKernel_convolution_right ht (hφ.fderiv_right (by norm_num)) hM1 hM2 x
  obtain ⟨M₂, hM₂⟩ := hM2
  have hint2 := integrable_heatKernel_smul_bounded ht
    ((hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero) hM₂ x
  rw [TauCeti.laplacian_eq_traceL, h2, ← TauCeti.traceL.integral_comp_comm hint2, convolution_def]
  congr 1 with y; simp [TauCeti.laplacian_eq_traceL]

private lemma mFourierCoeff_neg_laplacian {n : ℕ} {u F : UnitAddTorus (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ u (projTorus x)))
    (hF : ∀ x : EuclideanSpace ℝ (Fin n),
      F (projTorus x) = -Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (projTorus y)) x)
    (k : Fin n → ℤ) :
    mFourierCoeff (fun z : UnitAddTorus (Fin n) ↦ (F z : ℂ)) k =
      (4 * π ^ 2 * ∑ i : Fin n, (k i : ℂ) ^ 2) *
        mFourierCoeff (fun z : UnitAddTorus (Fin n) ↦ (u z : ℂ)) k := by
  have huC := mem_smoothFunctions_ofReal hu
  set Fsm : TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
    ⟨fun z ↦ (F z : ℂ), mem_smoothFunctions_ofReal (contDiff_of_eq_neg_laplacian hu hF)⟩
  set Lsm : Fin n → TauCeti.UnitAddTorus.smoothFunctions (Fin n) := fun i ↦
    ⟨lineDeriv (lineDeriv (fun w ↦ (u w : ℂ)) (Pi.single i 1)) (Pi.single i 1),
      lineDeriv_mem_smoothFunctions (lineDeriv_mem_smoothFunctions huC _) _⟩
  have hF_eq : Fsm = -∑ i : Fin n, Lsm i := by
    ext z; obtain ⟨x, rfl⟩ := surjective_projTorus n z
    have hΔ := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ)
      ((hu.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
    simp only [Fsm, Lsm, Submodule.coe_neg, Submodule.coe_sum, Pi.neg_apply, Finset.sum_apply]
    rw [hF x, hΔ]; push_cast; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨g₁, hg₁_lift, hg₁_cd, hg₁_C, _⟩ := exists_descend_fderiv hu (EuclideanSpace.single i 1)
    obtain ⟨g₂, hg₂_lift, _, hg₂_C, _⟩ := exists_descend_fderiv hg₁_cd (EuclideanSpace.single i 1)
    have hsi : (EuclideanSpace.single i (1 : ℝ)).ofLp = Pi.single i 1 := by
      ext j; simp [EuclideanSpace.single, Pi.single_apply]
    have h1 : lineDeriv (fun w ↦ (u w : ℂ)) (Pi.single i 1) = fun w ↦ (g₁ w : ℂ) :=
      funext fun w ↦ by rw [← hsi, hg₁_C w]
    rw [h1, ← hsi, ← hg₂_C, hg₂_lift]
    simp_rw [hg₁_lift]
    rw [show EuclideanSpace.basisFun (Fin n) ℝ i = EuclideanSpace.single i 1 by
      ext j; simp [EuclideanSpace.single]]
  have happly := congrArg (TauCeti.UnitAddTorus.mFourierCoeffₗ k) hF_eq
  rw [map_neg, map_sum] at happly; simp only [TauCeti.UnitAddTorus.mFourierCoeffₗ_apply] at happly
  rw [show mFourierCoeff (fun z ↦ (F z : ℂ)) k = -∑ i, mFourierCoeff (Lsm i : _) k from happly]
  have hterm (i : Fin n) :
      mFourierCoeff (Lsm i : UnitAddTorus (Fin n) → ℂ) k =
        -(4 * π ^ 2 * (k i : ℂ) ^ 2) *
          mFourierCoeff (fun w : UnitAddTorus (Fin n) ↦ (u w : ℂ)) k := by
    change mFourierCoeff (lineDeriv (lineDeriv _ _) _) k = _
    rw [mFourierCoeff_lineDeriv ((TauCeti.UnitAddTorus.mem_smoothFunctions.1
          (lineDeriv_mem_smoothFunctions huC _)).of_le (by simp)) _ k,
      mFourierCoeff_lineDeriv ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 huC).of_le
          (by simp)) _ k,
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one, ← mul_assoc]
    congr 1; ring_nf; rw [I_sq]; ring
  simp_rw [hterm, neg_mul, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul, ← Finset.mul_sum]

/-- **Time derivative of the torus heat semigroup**: for smooth periodic `u` and
`F ∘ π = -Δ (u ∘ π)`, `d/dt ∫ p_t(z - y) u(y) dy = -∫ p_t(z - y) F(y) dy` at every `t > 0`. -/
theorem hasDerivAt_torusHeatSemigroup {n : ℕ} {u F : UnitAddTorus (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦
      u (fun i ↦ (x.ofLp i : UnitAddCircle))))
    (hF : ∀ x : EuclideanSpace ℝ (Fin n),
      F (fun i ↦ (x.ofLp i : UnitAddCircle)) =
        -Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (fun i ↦ (y.ofLp i : UnitAddCircle))) x)
    {t : ℝ} (ht : 0 < t) (z : UnitAddTorus (Fin n)) :
    HasDerivAt (fun s ↦ ∫ y : UnitAddTorus (Fin n), torusHeatKernel n s (z - y) * u y)
      (-(∫ y : UnitAddTorus (Fin n), torusHeatKernel n t (z - y) * F y)) t := by
  obtain ⟨x, rfl⟩ := surjective_projTorus n z
  have hu_cont := continuous_of_contDiff_projTorus hu
  have hF_cont := continuous_of_contDiff_projTorus (contDiff_of_eq_neg_laplacian hu hF)
  obtain ⟨M₀, hM₀⟩ := exists_bound_iteratedFDeriv_periodic hu 0
  obtain ⟨M₁, hM₁⟩ := exists_bound_iteratedFDeriv_periodic hu 1
  obtain ⟨M₂, hM₂⟩ := exists_bound_iteratedFDeriv_periodic hu 2
  have hM : ∀ w : EuclideanSpace ℝ (Fin n), ‖u (projTorus w)‖ ≤ M₀ :=
    fun w ↦ by simpa [norm_iteratedFDeriv_zero] using hM₀ w
  have hd := TauCeti.hasDerivAt_heatKernel_convolution ht (ae_of_all _ hM) x
  have hlap := laplacian_heatKernel_convolution_right ht (hu.of_le (by simp)) ⟨M₀, hM⟩
    ⟨M₁, fun w ↦ by simpa [norm_iteratedFDeriv_one] using hM₁ w⟩
    ⟨M₂, fun w ↦ by
      have h := hM₂ w; rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h⟩ x
  have hneg : (TauCeti.heatKernel t ⋆
      Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (projTorus y))) x =
      -(TauCeti.heatKernel t ⋆ (fun y : EuclideanSpace ℝ (Fin n) ↦ F (projTorus y))) x := by
    rw [show Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (projTorus y)) =
      fun y ↦ -F (projTorus y) from funext fun y ↦ by simp [hF y]]
    simp [convolution_def, integral_neg]
  rw [hlap, hneg, ← torusHeatKernel_conv_eq_heatKernel_conv ht hF_cont x] at hd
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
    torusHeatKernel_conv_eq_heatKernel_conv hs hu_cont x)

/-- **Small-time limit of the torus heat semigroup**: as `t → 0⁺`, `∫ p_t(z - y) u(y) dy → u(z)`. -/
theorem torusHeatSemigroup_tendsto_self {n : ℕ} {u : UnitAddTorus (Fin n) → ℝ}
    (hu : Continuous u) (z : UnitAddTorus (Fin n)) :
    Tendsto (fun t ↦ ∫ y : UnitAddTorus (Fin n), torusHeatKernel n t (z - y) * u y)
      (𝓝[>] 0) (𝓝 (u z)) := by
  obtain ⟨x, rfl⟩ := surjective_projTorus n z
  have hulift_cont := hu.comp (continuous_projTorus n)
  obtain ⟨M, _, hM⟩ := exists_bound_continuous hu
  exact ((TauCeti.tendsto_heatKernel_convolution hulift_cont.aestronglyMeasurable
    (ae_of_all _ fun w ↦ hM (projTorus w)) (x₀ := x) hulift_cont.continuousAt).comp
    (tendsto_id.prodMk tendsto_const_nhds)).congr'
    (eventually_mem_nhdsWithin.mono fun t ht ↦
      (torusHeatKernel_conv_eq_heatKernel_conv ht hu x).symm)

private lemma integrableOn_Ioi_of_bounds {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : ContinuousOn g (Ioi 0)) {A B r : ℝ} (hr : -1 < r)
    (h1 : ∀ t ∈ Ioc (0 : ℝ) 1, ‖g t‖ ≤ A * t ^ r)
    (h2 : ∀ t ∈ Ioi (1 : ℝ), ‖g t‖ ≤ B * Real.exp (-2 * π ^ 2 * t)) :
    IntegrableOn g (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (((intervalIntegral.intervalIntegrable_rpow' hr).1).const_mul A).mono'
      ((hg.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono h1)
  · refine ((integrableOn_exp_mul_Ioi (a := -2 * π ^ 2) (by nlinarith [Real.pi_pos]) 1).const_mul
      B).mono' ((hg.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono h2)

private lemma norm_integral_smul_torus_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : UnitAddTorus (Fin n) → ℝ} {K : UnitAddTorus (Fin n) → E}
    (hK : Continuous K) {M : ℝ} (hM : ∀ y, |F y| ≤ M) (z : UnitAddTorus (Fin n)) :
    ‖∫ y : UnitAddTorus (Fin n), F y • K (z - y)‖ ≤ M * ∫ y : UnitAddTorus (Fin n), ‖K y‖ := by
  have hint : Integrable fun y : UnitAddTorus (Fin n) ↦ M * ‖K (z - y)‖ :=
    ((hK.comp (continuous_const.sub continuous_id)).norm.const_mul M)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc ‖∫ y : UnitAddTorus (Fin n), F y • K (z - y)‖
      ≤ ∫ y : UnitAddTorus (Fin n), ‖F y • K (z - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : UnitAddTorus (Fin n), M * ‖K (z - y)‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint
          (ae_of_all _ fun y ↦ by
            dsimp only; rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))
    _ = M * ∫ y : UnitAddTorus (Fin n), ‖K y‖ := by
        rw [integral_const_mul]
        exact congrArg (M * ·) (integral_sub_left_eq_self (fun y ↦ ‖K y‖) volume z)

private lemma norm_integral_smul_torus_le_const {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : UnitAddTorus (Fin n) → ℝ} {K : UnitAddTorus (Fin n) → E}
    {M C : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |F y| ≤ M) (hK : ∀ y, ‖K y‖ ≤ C)
    (z : UnitAddTorus (Fin n)) :
    ‖∫ y : UnitAddTorus (Fin n), F y • K (z - y)‖ ≤ C * M :=
  (norm_integral_le_integral_norm _).trans <|
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
      (ae_of_all _ fun y ↦ by
        dsimp only; rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hM y) (hK _) (norm_nonneg _) hM0).trans_eq (mul_comm _ _))).trans_eq
      (by simp [probReal_univ])

/-- **Large-time limit of the torus heat semigroup**: as `t → ∞`,
`∫ p_t(z - y) u(y) dy → ∫ y, u(y) dy`. -/
theorem torusHeatSemigroup_tendsto_mean {n : ℕ} {u : UnitAddTorus (Fin n) → ℝ}
    (hu : Continuous u) (z : UnitAddTorus (Fin n)) :
    Tendsto (fun t ↦ ∫ y : UnitAddTorus (Fin n), torusHeatKernel n t (z - y) * u y)
      atTop (𝓝 (∫ y : UnitAddTorus (Fin n), u y)) := by
  obtain ⟨C, _, hC⟩ := exists_bound_torusHeatKernel_sub_one_ge_one n
  obtain ⟨M, hM0, hM⟩ := exists_bound_continuous hu
  have hzero : Tendsto (fun t : ℝ ↦ C * Real.exp (-2 * π ^ 2 * t) * M) atTop (𝓝 0) := by
    have hneg : -2 * π ^ 2 < 0 := by nlinarith [Real.pi_pos]
    simpa [mul_assoc] using ((Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)).const_mul C).mul_const M
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [Ici_mem_atTop (1 : ℝ), hzero.eventually (gt_mem_nhds hε)] with t (ht1 : 1 ≤ t) hte
  have hpu : Integrable fun y : UnitAddTorus (Fin n) ↦ torusHeatKernel n t (z - y) * u y :=
    (((continuous_torusHeatKernel (by linarith)).comp (continuous_const.sub continuous_id)).mul hu)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Real.dist_eq, ← integral_sub hpu (hu.integrable_of_hasCompactSupport (.of_compactSpace _)),
    show (fun y ↦ torusHeatKernel n t (z - y) * u y - u y) =
      fun y ↦ u y • (torusHeatKernel n t (z - y) - 1) from funext fun y ↦ by simp; ring]
  exact lt_of_le_of_lt
    (norm_integral_smul_torus_le_const (K := fun w ↦ torusHeatKernel n t w - 1) hM0 hM
      (fun w ↦ by simpa [Real.norm_eq_abs] using hC t ht1 w) z) hte

/-- **Duhamel/FTC representation formula for smooth periodic functions**:
`u(z) - ∫ u = ∫_{t > 0} ∫_{y ∈ 𝕋ⁿ} (p_t(z - y) - 1) F(y) dy dt`, where `F ∘ π = -Δ (u ∘ π)`. -/
theorem sub_integral_eq_integral_torusHeatKernel {n : ℕ} {u F : UnitAddTorus (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦
      u (fun i ↦ (x.ofLp i : UnitAddCircle))))
    (hF : ∀ x : EuclideanSpace ℝ (Fin n),
      F (fun i ↦ (x.ofLp i : UnitAddCircle)) =
        -Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (fun i ↦ (y.ofLp i : UnitAddCircle))) x)
    (z : UnitAddTorus (Fin n)) :
    u z - ∫ y : UnitAddTorus (Fin n), u y =
      ∫ t in Ioi (0 : ℝ),
        ∫ y : UnitAddTorus (Fin n), (torusHeatKernel n t (z - y) - 1) * F y := by
  have hu_cont := continuous_of_contDiff_projTorus hu
  have hF_cont := continuous_of_contDiff_projTorus (contDiff_of_eq_neg_laplacian hu hF)
  have hF_int : Integrable F := hF_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hF_mean : ∫ y : UnitAddTorus (Fin n), F y = 0 :=
    integral_eq_zero_of_mFourierCoeff_zero hF_cont (by simp [mFourierCoeff_neg_laplacian hu hF 0])
  obtain ⟨M, hM0, hM⟩ := exists_bound_continuous hF_cont
  set P : ℝ → ℝ := fun t ↦ if t ≤ 0 then u z else
    ∫ y : UnitAddTorus (Fin n), torusHeatKernel n t (z - y) * u y
  set P' : ℝ → ℝ := fun t ↦ -(∫ y : UnitAddTorus (Fin n), (torusHeatKernel n t (z - y) - 1) * F y)
  have hP'_eq (t : ℝ) (ht : 0 < t) :
      P' t = -(∫ y : UnitAddTorus (Fin n), torusHeatKernel n t (z - y) * F y) := by
    have hpF : Integrable fun y : UnitAddTorus (Fin n) ↦ torusHeatKernel n t (z - y) * F y :=
      (((continuous_torusHeatKernel ht).comp (continuous_const.sub continuous_id)).mul hF_cont)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [P', sub_mul, one_mul, integral_sub hpF hF_int, hF_mean, sub_zero]
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt P (P' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_torusHeatSemigroup hu hF ht z; rw [← hP'_eq t ht] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs; simp [P, not_le.2 hs]
  have hcont0 : ContinuousWithinAt P (Ici 0) 0 := by
    rw [ContinuousWithinAt, show P 0 = u z by simp [P], ← nhdsGT_sup_nhdsWithin_singleton,
      nhdsWithin_singleton, tendsto_sup]
    exact ⟨(torusHeatSemigroup_tendsto_self hu_cont z).congr'
      (eventually_mem_nhdsWithin.mono fun s hs ↦ by simp [P, not_le.2 hs]),
      by simpa [P] using tendsto_pure_nhds P 0⟩
  have htend_top : Tendsto P atTop (𝓝 (∫ y : UnitAddTorus (Fin n), u y)) := by
    refine (torusHeatSemigroup_tendsto_mean hu_cont z).congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs; simp [P, not_le.2 hs]
  obtain ⟨C, _, hC⟩ := exists_bound_torusHeatKernel_sub_one_ge_one n
  have hP'_cont : ContinuousOn P' (Ioi 0) := fun t ht ↦ by
    obtain ⟨x, rfl⟩ := surjective_projTorus n z
    have hdF := TauCeti.hasDerivAt_heatKernel_convolution (g := F ∘ projTorus) ht
      (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hM (projTorus w)) x
    refine hdF.continuousAt.neg.continuousWithinAt.congr_of_eventuallyEq
      (eventually_mem_nhdsWithin.mono fun s hs ↦ by
        simp only [Pi.neg_apply, hP'_eq s hs,
          torusHeatKernel_conv_eq_heatKernel_conv hs hF_cont x]; rfl)
      (by simp only [Pi.neg_apply, hP'_eq t ht,
            torusHeatKernel_conv_eq_heatKernel_conv ht hF_cont x]; rfl)
  have hP'_int : IntegrableOn P' (Ioi 0) :=
    integrableOn_Ioi_of_bounds hP'_cont (A := 2 * M) (B := C * M) (r := 0) (by norm_num)
      (fun t ⟨ht0, _⟩ ↦ by
        have h := norm_integral_smul_torus_le (K := fun w ↦ torusHeatKernel n t w - 1)
          ((continuous_torusHeatKernel ht0).sub continuous_const) hM z
        simp only [smul_eq_mul, mul_comm (F _), Real.norm_eq_abs] at h
        rw [Real.rpow_zero, mul_one, show ‖P' t‖ = |∫ y, (torusHeatKernel n t (z - y) - 1) * F y|
          by simp [P', Real.norm_eq_abs]]
        exact h.trans <| (mul_le_mul_of_nonneg_left (integral_abs_torusHeatKernel_sub_one_le ht0)
          hM0).trans_eq (mul_comm _ _))
      (fun t ht1 ↦ by
        have h := norm_integral_smul_torus_le_const (K := fun w ↦ torusHeatKernel n t w - 1)
          hM0 hM (fun w ↦ by rw [Real.norm_eq_abs]; exact hC t (le_of_lt ht1) w) z
        simp only [smul_eq_mul, mul_comm (F _)] at h
        rw [show ‖P' t‖ = ‖∫ y, (torusHeatKernel n t (z - y) - 1) * F y‖ by simp [P']]
        exact h.trans_eq (by ring))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hP'_int htend_top
  rw [show P 0 = u z by simp [P]] at hftc
  have hneg : ∫ t in Ioi (0 : ℝ), (-P' t) = -((∫ y : UnitAddTorus (Fin n), u y) - u z) := by
    rw [integral_neg, hftc]
  simp only [P', neg_neg] at hneg; linarith

/-- **Gradient Duhamel/FTC representation formula for smooth periodic functions**:
`∇ (u ∘ π) x = ∫_{t > 0} ∫_{y ∈ 𝕋ⁿ} F(y) • ∇ p_t(π(x) - y) dy dt`, where `F ∘ π = -Δ (u ∘ π)`. -/
theorem gradient_eq_integral_torusHeatKernelGrad {n : ℕ} {u F : UnitAddTorus (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦
      u (fun i ↦ (x.ofLp i : UnitAddCircle))))
    (hF : ∀ x : EuclideanSpace ℝ (Fin n),
      F (fun i ↦ (x.ofLp i : UnitAddCircle)) =
        -Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (fun i ↦ (y.ofLp i : UnitAddCircle))) x)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (fun i ↦ (y.ofLp i : UnitAddCircle))) x =
      ∫ t in Ioi (0 : ℝ),
        ∫ y : UnitAddTorus (Fin n),
          F y • torusHeatKernelGrad n t ((fun i ↦ (x.ofLp i : UnitAddCircle)) - y) := by
  have hF_cd := contDiff_of_eq_neg_laplacian hu hF
  have hF_cont := continuous_of_contDiff_projTorus hF_cd
  obtain ⟨M, hM0, hM⟩ := exists_bound_continuous hF_cont
  obtain ⟨MF1, hMF1⟩ := exists_bound_iteratedFDeriv_periodic hF_cd 1
  have hMF1' : ∀ w, ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ F (projTorus y)) w‖ ≤ MF1 :=
    fun w ↦ by simpa [norm_iteratedFDeriv_one] using hMF1 w
  have hgradF_comm (s : ℝ) (hs : 0 < s) :
      (TauCeti.heatKernel s ⋆ ∇ (fun w : EuclideanSpace ℝ (Fin n) ↦ F (projTorus w))) x =
        ∫ y : UnitAddTorus (Fin n), F y • torusHeatKernelGrad n s (projTorus x - y) := by
    have hfd := fderiv_heatKernel_convolution_right hs (hF_cd.of_le (by simp))
      ⟨M, fun w ↦ by simpa [Real.norm_eq_abs] using hM (projTorus w)⟩ ⟨MF1, hMF1'⟩ x
    have hint_fd := integrable_heatKernel_smul_bounded hs (hF_cd.continuous_fderiv (by simp))
      hMF1' x
    rw [torusHeatKernelGrad_conv_eq hs hF_cont x, gradient, hfd]
    change _ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
      (∫ y, TauCeti.heatKernel s y •
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ F (projTorus w)) (x - y))
    rw [← (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.integral_comp_comm hint_fd,
      convolution_def]
    congr 1 with y; simp [gradient]
  have hQ_cont : ContinuousOn
      (fun t ↦ ∫ y : UnitAddTorus (Fin n), F y • torusHeatKernelGrad n t (projTorus x - y))
      (Ioi 0) := fun t ht ↦ by
    have hdF := TauCeti.hasDerivAt_heatKernel_convolution
      (g := ∇ (fun w : EuclideanSpace ℝ (Fin n) ↦ F (projTorus w))) ht
      (ae_of_all _ fun w ↦ by rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hMF1' w) x
    exact hdF.continuousAt.continuousWithinAt.congr_of_eventuallyEq
      (eventually_mem_nhdsWithin.mono fun s hs ↦ (hgradF_comm s hs).symm) (hgradF_comm t ht).symm
  obtain ⟨C₁, _, hC₁⟩ := exists_integral_norm_torusHeatKernelGrad_le n
  obtain ⟨C₂, _, hC₂⟩ := exists_bound_torusHeatKernelGrad_ge_one n
  have hQ_int : IntegrableOn
      (fun t ↦ ∫ y : UnitAddTorus (Fin n), F y • torusHeatKernelGrad n t (projTorus x - y))
      (Ioi 0) :=
    integrableOn_Ioi_of_bounds hQ_cont (A := C₁ * M) (B := C₂ * M) (r := -(1 / 2 : ℝ))
      (by norm_num)
      (fun t ⟨ht0, _⟩ ↦
        (norm_integral_smul_torus_le (continuous_torusHeatKernelGrad ht0) hM _).trans
          ((mul_le_mul_of_nonneg_left (hC₁ t ht0) hM0).trans_eq (by ring)))
      (fun t ht1 ↦ (norm_integral_smul_torus_le_const hM0 hM
        (fun w ↦ hC₂ t (le_of_lt ht1) w) _).trans_eq (by ring))
  refine ext_inner_right ℝ fun v ↦ ?_
  obtain ⟨uvT, huvT_lift, huvT_cd, huvT_C, huvT_mean⟩ := exists_descend_fderiv hu v
  obtain ⟨FvT, hFvT_lift, hFvT_cd, hFvT_C, hFvT_mean⟩ := exists_descend_fderiv hF_cd v
  have hFvT_cont := continuous_of_contDiff_projTorus hFvT_cd
  have hFvT_lap (w : EuclideanSpace ℝ (Fin n)) :
      FvT (projTorus w) = -Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ uvT (projTorus y)) w := by
    have hΔuv_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦
        -Δ (fun q : EuclideanSpace ℝ (Fin n) ↦ uvT (projTorus q)) y) :=
      (huvT_cd.laplacian (by simp)).neg
    have hΔuv_per (m : Fin n → ℤ) : Function.Periodic
        (fun y : Fin n → ℝ ↦ -Δ (fun q : EuclideanSpace ℝ (Fin n) ↦ uvT (projTorus q)) (toLp 2 y))
        (fun i ↦ (m i : ℝ)) := fun y ↦ by
      dsimp only
      rw [show toLp 2 (y + fun i ↦ (m i : ℝ)) = toLp 2 y + intVec m by ext i; simp]
      have hper_uv : Function.Periodic (fun q ↦ uvT (projTorus q)) (intVec m) :=
        fun q ↦ by simp [projTorus_add_intVec]
      simp only [TauCeti.laplacian_eq_traceL, hper_uv.fderiv.fderiv (toLp 2 y)]
    obtain ⟨G, _, hG_eq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
      (hΔuv_cd.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))) hΔuv_per
    have hG_lift (y : EuclideanSpace ℝ (Fin n)) :
        G (projTorus y) = -Δ (fun q : EuclideanSpace ℝ (Fin n) ↦ uvT (projTorus q)) y :=
      hG_eq y.ofLp
    have hG_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ G (projTorus y)) := by
      simpa only [hG_lift] using hΔuv_cd
    have hcoeff_eq (k : Fin n → ℤ) :
        mFourierCoeff (fun z : UnitAddTorus (Fin n) ↦ (FvT z : ℂ)) k =
          mFourierCoeff (fun z : UnitAddTorus (Fin n) ↦ (G z : ℂ)) k := by
      rw [show (fun z ↦ (FvT z : ℂ)) = lineDeriv (fun z ↦ (F z : ℂ)) v.ofLp from funext hFvT_C,
        mFourierCoeff_lineDeriv ((TauCeti.UnitAddTorus.mem_smoothFunctions.1
          (mem_smoothFunctions_ofReal hF_cd)).of_le (by simp)) v.ofLp k,
        mFourierCoeff_neg_laplacian hu hF k, mFourierCoeff_neg_laplacian huvT_cd hG_lift k,
        show (fun z ↦ (uvT z : ℂ)) = lineDeriv (fun z ↦ (u z : ℂ)) v.ofLp from funext huvT_C,
        mFourierCoeff_lineDeriv ((TauCeti.UnitAddTorus.mem_smoothFunctions.1
          (mem_smoothFunctions_ofReal hu)).of_le (by simp)) v.ofLp k]
      ring
    have heqC : (fun z : UnitAddTorus (Fin n) ↦ (FvT z : ℂ)) = fun z ↦ (G z : ℂ) := by
      ext z
      have h1 := (Pi.hasSum.1 (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier
        (mem_smoothFunctions_ofReal hFvT_cd)) z).tsum_eq.symm
      have h2 := (Pi.hasSum.1 (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier
        (mem_smoothFunctions_ofReal hG_cd)) z).tsum_eq.symm
      rw [h1, h2]
      refine tsum_congr fun k ↦ ?_
      simp only [Pi.smul_apply, hcoeff_eq k]
    simpa [hG_lift] using congrArg Complex.re (congrFun heqC (projTorus w))
  have hrep := sub_integral_eq_integral_torusHeatKernel huvT_cd hFvT_lap (projTorus x)
  rw [huvT_mean, sub_zero, huvT_lift] at hrep
  have hinner_t (t : ℝ) (ht : 0 < t) :
      ∫ y : UnitAddTorus (Fin n), (torusHeatKernel n t (projTorus x - y) - 1) * FvT y =
        ⟪∫ y : UnitAddTorus (Fin n), F y • torusHeatKernelGrad n t (projTorus x - y), v⟫ := by
    have hpFv : Integrable fun y : UnitAddTorus (Fin n) ↦
        torusHeatKernel n t (projTorus x - y) * FvT y :=
      (((continuous_torusHeatKernel ht).comp (continuous_const.sub continuous_id)).mul hFvT_cont)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp_rw [sub_mul, one_mul]
    rw [integral_sub hpFv (hFvT_cont.integrable_of_hasCompactSupport (.of_compactSpace _)),
      hFvT_mean, sub_zero, torusHeatKernel_conv_eq_heatKernel_conv ht hFvT_cont x,
      ← hgradF_comm t ht]
    have hK_gradF_int := integrable_heatKernel_smul_bounded ht (hF_cd.continuous_gradient (by simp))
      (fun w ↦ by rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hMF1' w) x
    rw [convolution_def, convolution_def, real_inner_comm, ← innerSL_apply_apply ℝ v]
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [← (innerSL ℝ v).integral_comp_comm hK_gradF_int]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [innerSL_apply_apply, real_inner_comm, real_inner_smul_left, inner_gradient_left,
      ← hFvT_lift (x - w), smul_eq_mul]
  rw [inner_gradient_left, hrep, setIntegral_congr_fun measurableSet_Ioi hinner_t]
  simpa [innerSL_apply_apply, real_inner_comm] using (innerSL ℝ v).integral_comp_comm hQ_int

/-! ### 7. Non-Vacuity Witnesses on `UnitAddTorus (Fin 1)` -/

/-- Non-vacuity witness: `torusHeatKernel 1 1 0 > 0`. -/
theorem torusHeatKernel_one_one_zero_pos : 0 < torusHeatKernel 1 1 0 :=
  torusHeatKernel_pos one_pos 0

/-- Non-vacuity witness: `∫ z, torusHeatKernel 1 1 z = 1`. -/
theorem integral_torusHeatKernel_one_one :
    ∫ z : UnitAddTorus (Fin 1), torusHeatKernel 1 1 z = 1 :=
  integral_torusHeatKernel one_pos

/-- Non-vacuity witness: `torusHeatKernelGrad 1 1 0 = 0` by oddness. -/
theorem torusHeatKernelGrad_one_one_zero : torusHeatKernelGrad 1 1 0 = 0 := by
  have h := torusHeatKernelGrad_neg (n := 1) 1 0; rw [neg_zero] at h
  exact (smul_eq_zero.1 (show (2 : ℝ) • torusHeatKernelGrad 1 1 0 = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h)).resolve_left two_ne_zero

/-- Non-vacuity witness: the `0`-th Fourier coefficient of `torusHeatKernel 1 1` equals `1`. -/
theorem mFourierCoeff_torusHeatKernel_one_one_zero :
    mFourierCoeff (fun z : UnitAddTorus (Fin 1) ↦ (torusHeatKernel 1 1 z : ℂ)) 0 = 1 := by
  rw [mFourierCoeff_torusHeatKernel one_pos]; simp

end UnitAddTorus

end
