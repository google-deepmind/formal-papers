/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Even `2L`-Periodic Reflection Extension and the Homogeneous 1D Neumann Heat Semigroup

Constructs the even `2L`-periodic reflection folding and extension on `[0, L]` (`0 < L`) together
with the homogeneous one-dimensional Neumann heat semigroup via the whole-space Gaussian Cauchy
heat potential `TauCeti.heatCauchyPotential`, proving joint continuity, the semigroup law,
classical `C^{2,1}` interior solvability of `∂_t u - d ∂_{xx} u = 0`, homogeneous Neumann boundary
derivatives at `x = 0` and `x = L`, and maximum/minimum/supremum bounds:

1. **Even `2L`-periodic reflection folding and extension** (`PDE.foldEvenPeriodic`,
   `PDE.extendEvenPeriodic`): projects `ℝ` onto `[0, L]` via distance to `2 L ℤ`, fixing `[0, L]`
   pointwise and preserving `1`-Lipschitz continuity, evenness, `2L`-periodicity, and symmetry
   across `x = L`.
2. **Whole-space 1D Cauchy heat potential symmetries and smoothing bounds**
   (`PDE.heatCauchyPotential_even`, `PDE.heatCauchyPotential_add_period`,
   `PDE.heatCauchyPotential_add_time`, `PDE.norm_fderiv_heatCauchyPotential_le_1d`,
   `PDE.norm_iteratedFDeriv_two_heatCauchyPotential_le_1d`,
   `PDE.norm_iteratedFDeriv_two_heatCauchyPotential_sub_le_1d`):
   symmetry preservation, convolution semigroup law on `ℝ`, and spatial `C¹`/`C²` and temporal
   second-derivative difference estimates.
3. **Homogeneous 1D Neumann heat semigroup** (`PDE.neumannHeatSemigroup`):
   joint space-time continuity on `[0, L] × [0, ∞)`, semigroup identity `S(s + t) = S(t) ∘ S(s)`,
   classical `C^{2,1}` interior heat equation, homogeneous Neumann boundary conditions at `0` and
   `L`, and pointwise `[m, M]` and `L^∞` maximum principles.

## Main declarations

* `PDE.foldEvenPeriodic`, `PDE.eq_comp_foldEvenPeriodic_of_even_periodic`
* `PDE.extendEvenPeriodic`, `PDE.continuous_extendEvenPeriodic`, `PDE.extendEvenPeriodic_mem_Icc`
* `PDE.continuous_deriv_deriv_of_contDiff`, `PDE.deriv_eq_zero_of_even`,
  `PDE.deriv_eq_zero_of_reflect_at`, `PDE.laplacian_eq_deriv_deriv`,
  `PDE.norm_iteratedFDeriv_two_real`
* `PDE.heatCauchyPotential_const`, `PDE.heatCauchyPotential_even`,
  `PDE.heatCauchyPotential_add_period`, `PDE.heatCauchyPotential_continuous_param`,
  `PDE.heatCauchyPotential_add_time`, `PDE.heatCauchyPotential_le_of_forall_le`,
  `PDE.le_heatCauchyPotential_of_forall_le`, `PDE.norm_fderiv_heatCauchyPotential_le_1d`,
  `PDE.norm_iteratedFDeriv_two_heatCauchyPotential_le_1d`,
  `PDE.norm_iteratedFDeriv_two_heatCauchyPotential_sub_le_1d`
* `PDE.neumannHeatSemigroup`, `PDE.continuousOn_neumannHeatSemigroup`,
  `PDE.neumannHeatSemigroup_add_time`, `PDE.contDiff_neumannHeatSemigroup`,
  `PDE.hasDerivAt_neumannHeatSemigroup`, `PDE.neumannHeatSemigroup_heat_eq`,
  `PDE.hasDerivWithinAt_neumannHeatSemigroup_zero`,
  `PDE.hasDerivWithinAt_neumannHeatSemigroup_right`,
  `PDE.abs_neumannHeatSemigroup_le`, `PDE.neumannHeatSemigroup_mem_Icc`

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution NNReal

/-! ### Section 1: Even `2L`-Periodic Reflection Folding and Extension -/

section FoldEvenPeriodic

/-- Even `2 L`-periodic reflection folding map sending `ℝ` onto `[0, L]` (`0 < L`) and fixing
`[0, L]` pointwise. -/
def foldEvenPeriodic (L x : ℝ) : ℝ :=
  Metric.infDist x (Set.range fun k : ℤ ↦ (k : ℝ) * (2 * L))

theorem foldEvenPeriodic_def (L x : ℝ) :
    foldEvenPeriodic L x = Metric.infDist x (Set.range fun k : ℤ ↦ (k : ℝ) * (2 * L)) := by rfl

/-- The reflection folding `foldEvenPeriodic L x` is nonnegative for all `L, x ∈ ℝ`. -/
theorem foldEvenPeriodic_nonneg (L x : ℝ) : 0 ≤ foldEvenPeriodic L x := by
  exact Metric.infDist_nonneg

@[simp]
theorem foldEvenPeriodic_zero (L : ℝ) : foldEvenPeriodic L 0 = 0 := by
  refine le_antisymm ?_ (foldEvenPeriodic_nonneg L 0)
  rw [foldEvenPeriodic_def]
  have hmem : (0 : ℝ) ∈ Set.range fun k : ℤ ↦ (k : ℝ) * (2 * L) := ⟨0, by simp⟩
  exact (Metric.infDist_le_dist_of_mem hmem).trans_eq (by simp)

/-- For `0 < L`, `foldEvenPeriodic L` maps `ℝ` into `[0, L]`. -/
theorem foldEvenPeriodic_le {L : ℝ} (hL : 0 < L) (x : ℝ) : foldEvenPeriodic L x ≤ L := by
  let k : ℤ := ⌊x / (2 * L) + 1 / 2⌋
  have hk := Int.floor_le (x / (2 * L) + 1 / 2)
  have hk' := Int.lt_floor_add_one (x / (2 * L) + 1 / 2)
  have habs : |x / (2 * L) - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdist : dist x ((k : ℝ) * (2 * L)) ≤ L := by
    rw [Real.dist_eq, show x - (k : ℝ) * (2 * L) = (x / (2 * L) - (k : ℝ)) * (2 * L) by
      field_simp [hL.ne'], abs_mul, abs_of_pos (by linarith : 0 < 2 * L)]
    nlinarith
  have hmem : (k : ℝ) * (2 * L) ∈ Set.range fun j : ℤ ↦ (j : ℝ) * (2 * L) := ⟨k, rfl⟩
  exact (Metric.infDist_le_dist_of_mem hmem).trans hdist

/-- For `0 < L`, `foldEvenPeriodic L x` lies in `[0, L]` for every `x : ℝ`. -/
theorem foldEvenPeriodic_mem_Icc {L : ℝ} (hL : 0 < L) (x : ℝ) :
    foldEvenPeriodic L x ∈ Icc 0 L :=
  ⟨foldEvenPeriodic_nonneg L x, foldEvenPeriodic_le hL x⟩

@[simp]
theorem foldEvenPeriodic_of_mem_Icc {L x : ℝ} (hL : 0 < L) (hx : x ∈ Icc 0 L) :
    foldEvenPeriodic L x = x := by
  refine le_antisymm ?_ ((Metric.le_infDist (Set.range_nonempty _)).mpr ?_)
  · rw [foldEvenPeriodic_def]
    have hmem : (0 : ℝ) ∈ Set.range fun k : ℤ ↦ (k : ℝ) * (2 * L) := ⟨0, by simp⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans_eq (by simp [abs_of_nonneg hx.1])
  · rintro _ ⟨k, rfl⟩
    rw [Real.dist_eq]
    rcases le_or_gt k 0 with hk0 | hk1
    · rcases eq_or_lt_of_le hk0 with rfl | hk_neg
      · simp [abs_of_nonneg hx.1]
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        have : (k : ℝ) * (2 * L) ≤ -(2 * L) := by nlinarith
        rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have : 2 * L ≤ (k : ℝ) * (2 * L) := by nlinarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.2]

/-- The reflection folding `foldEvenPeriodic L` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_foldEvenPeriodic (L : ℝ) : LipschitzWith 1 (foldEvenPeriodic L) := by
  exact Metric.lipschitz_infDist_pt _

/-- The reflection folding `foldEvenPeriodic L` is continuous on `ℝ`. -/
theorem continuous_foldEvenPeriodic (L : ℝ) : Continuous (foldEvenPeriodic L) :=
  (lipschitzWith_foldEvenPeriodic L).continuous

@[simp]
theorem foldEvenPeriodic_neg (L x : ℝ) : foldEvenPeriodic L (-x) = foldEvenPeriodic L x := by
  have hle : ∀ y : ℝ, foldEvenPeriodic L (-y) ≤ foldEvenPeriodic L y := fun y ↦
    (Metric.le_infDist (Set.range_nonempty _)).mpr fun _ ⟨k, hk⟩ ↦ by
      rw [← hk]
      have hmem : ((-k : ℤ) : ℝ) * (2 * L) ∈ Set.range fun j : ℤ ↦ (j : ℝ) * (2 * L) :=
        ⟨-k, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
      simp only [Int.cast_neg, Real.dist_eq, neg_mul]
      rw [show -y - -((k : ℝ) * (2 * L)) = -(y - (k : ℝ) * (2 * L)) by ring, abs_neg]
  exact le_antisymm (hle x) (by simpa using hle (-x))

/-- The reflection folding `foldEvenPeriodic L` is `2 L`-periodic. -/
theorem foldEvenPeriodic_add_two_mul (L x : ℝ) :
    foldEvenPeriodic L (x + 2 * L) = foldEvenPeriodic L x := by
  have hsh : ∀ a : ℝ, ∀ s : ℤ,
      foldEvenPeriodic L (a + (s : ℝ) * (2 * L)) ≤ foldEvenPeriodic L a :=
    fun a s ↦ (Metric.le_infDist (Set.range_nonempty _)).mpr fun _ ⟨k, hk⟩ ↦ by
      rw [← hk]
      have hmem : ((k + s : ℤ) : ℝ) * (2 * L) ∈ Set.range fun j : ℤ ↦ (j : ℝ) * (2 * L) :=
        ⟨k + s, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
      simp only [Int.cast_add, Real.dist_eq]; congr 1; ring
  exact le_antisymm (by simpa using hsh x 1) (by simpa [add_assoc] using hsh (x + 2 * L) (-1))

/-- The reflection folding `foldEvenPeriodic L` is symmetric about `x = L`. -/
theorem foldEvenPeriodic_two_mul_sub (L x : ℝ) :
    foldEvenPeriodic L (2 * L - x) = foldEvenPeriodic L x := by
  rw [show 2 * L - x = -x + 2 * L by ring, foldEvenPeriodic_add_two_mul, foldEvenPeriodic_neg]

private lemma periodic_add_int_mul {p : ℝ} {h : ℝ → ℝ} (hper : ∀ x, h (x + p) = h x)
    (a : ℝ) (n : ℤ) : h (a + (n : ℝ) * p) = h a := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i hi => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hper, hi]
  | pred i hi =>
    have hneg : ∀ y, h (y - p) = h y := fun y ↦ by simpa using (hper (y - p)).symm
    rw [show a + ((-(i : ℤ) - 1 : ℤ) : ℝ) * p = (a + ((-(i : ℤ) : ℤ) : ℝ) * p) - p by
      push_cast; ring, hneg, hi]

/-- Any even `2 L`-periodic function on `ℝ` (`0 < L`) factors through `foldEvenPeriodic L`. -/
theorem eq_comp_foldEvenPeriodic_of_even_periodic {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (heven : ∀ x, h (-x) = h x) (hper : ∀ x, h (x + 2 * L) = h x) (x : ℝ) :
    h x = h (foldEvenPeriodic L x) := by
  let k : ℤ := ⌊x / (2 * L) + 1 / 2⌋
  set r : ℝ := x - (k : ℝ) * (2 * L)
  have hk := Int.floor_le (x / (2 * L) + 1 / 2)
  have hk' := Int.lt_floor_add_one (x / (2 * L) + 1 / 2)
  have hr_abs : |r| ≤ L := by
    have habs : |x / (2 * L) - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show r = (x / (2 * L) - (k : ℝ)) * (2 * L) by dsimp [r]; field_simp [hL.ne'],
      abs_mul, abs_of_pos (by linarith : 0 < 2 * L)]
    nlinarith
  have hx_eq : x = r + (k : ℝ) * (2 * L) := by dsimp [r]; ring
  have hf_eq : foldEvenPeriodic L x = |r| := by
    rw [hx_eq, periodic_add_int_mul (foldEvenPeriodic_add_two_mul L) r k]
    rcases le_total 0 r with hr0 | hr0
    · rw [abs_of_nonneg hr0,
        foldEvenPeriodic_of_mem_Icc hL ⟨hr0, by linarith [abs_of_nonneg hr0]⟩]
    · rw [abs_of_nonpos hr0, ← foldEvenPeriodic_neg,
        foldEvenPeriodic_of_mem_Icc hL ⟨by linarith, by linarith [abs_of_nonpos hr0]⟩]
  rw [hf_eq, hx_eq, periodic_add_int_mul hper r k]
  rcases le_total 0 r with hr0 | hr0 <;> simp [abs_of_nonneg, abs_of_nonpos, hr0, heven]

/-- Even `2 L`-periodic extension of an interval function `u₀ : ℝ → ℝ` from `[0, L]` to `ℝ`. -/
def extendEvenPeriodic (L : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  u₀ (foldEvenPeriodic L x)

theorem extendEvenPeriodic_def (L : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    extendEvenPeriodic L u₀ x = u₀ (foldEvenPeriodic L x) := by rfl

@[simp]
theorem extendEvenPeriodic_zero (L : ℝ) (u₀ : ℝ → ℝ) :
    extendEvenPeriodic L u₀ 0 = u₀ 0 := by
  simp [extendEvenPeriodic]

@[simp]
theorem extendEvenPeriodic_of_mem_Icc {L x : ℝ} (hL : 0 < L) (u₀ : ℝ → ℝ) (hx : x ∈ Icc 0 L) :
    extendEvenPeriodic L u₀ x = u₀ x := by
  simp [extendEvenPeriodic, foldEvenPeriodic_of_mem_Icc hL hx]

@[simp]
theorem extendEvenPeriodic_neg (L : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    extendEvenPeriodic L u₀ (-x) = extendEvenPeriodic L u₀ x := by
  simp [extendEvenPeriodic]

/-- The reflection extension `extendEvenPeriodic L u₀` is `2 L`-periodic. -/
theorem extendEvenPeriodic_add_two_mul (L : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    extendEvenPeriodic L u₀ (x + 2 * L) = extendEvenPeriodic L u₀ x := by
  simp [extendEvenPeriodic, foldEvenPeriodic_add_two_mul]

/-- The reflection extension `extendEvenPeriodic L u₀` is symmetric across `x = L`. -/
theorem extendEvenPeriodic_two_mul_sub (L : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    extendEvenPeriodic L u₀ (2 * L - x) = extendEvenPeriodic L u₀ x := by
  simp [extendEvenPeriodic, foldEvenPeriodic_two_mul_sub]

/-- If `u₀` is continuous on `[0, L]` (`0 < L`), then `extendEvenPeriodic L u₀` is globally
continuous on `ℝ`. -/
theorem continuous_extendEvenPeriodic {L : ℝ} (hL : 0 < L) {u₀ : ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ (Icc 0 L)) : Continuous (extendEvenPeriodic L u₀) := by
  exact hu₀.comp_continuous (continuous_foldEvenPeriodic L) (foldEvenPeriodic_mem_Icc hL)

/-- Pointwise `[m, M]` range preservation for `extendEvenPeriodic L u₀` (`0 < L`). -/
theorem extendEvenPeriodic_mem_Icc {L m M : ℝ} (hL : 0 < L) {u₀ : ℝ → ℝ}
    (hu₀ : ∀ y ∈ Icc 0 L, u₀ y ∈ Icc m M) (x : ℝ) :
    extendEvenPeriodic L u₀ x ∈ Icc m M := by
  exact hu₀ (foldEvenPeriodic L x) (foldEvenPeriodic_mem_Icc hL x)

/-- Uniform supremum bound for `extendEvenPeriodic L u₀` (`0 < L`). -/
theorem abs_extendEvenPeriodic_le {L M : ℝ} (hL : 0 < L) {u₀ : ℝ → ℝ}
    (hu₀ : ∀ y ∈ Icc 0 L, |u₀ y| ≤ M) (x : ℝ) :
    |extendEvenPeriodic L u₀ x| ≤ M := by
  exact hu₀ (foldEvenPeriodic L x) (foldEvenPeriodic_mem_Icc hL x)

end FoldEvenPeriodic

/-! ### Section 2: 1D Second-Derivative Identities and Reflection Boundary Conditions -/

section Helpers1D

/-- On `ℝ`, the Euclidean Laplacian `Δ φ x` coincides with the iterated derivative
`deriv (deriv φ) x` wherever `fderiv ℝ φ` is differentiable. -/
theorem laplacian_eq_deriv_deriv {φ : ℝ → ℝ} {x : ℝ}
    (hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x) : Δ φ x = deriv (deriv φ) x := by
  let b : OrthonormalBasis (Fin 1) ℝ ℝ := OrthonormalBasis.singleton (Fin 1) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff, Finset.univ_unique,
    Finset.sum_singleton]
  have hb0 : b default = (1 : ℝ) := OrthonormalBasis.singleton_apply default
  simp only [hb0, fderiv_apply_one_eq_deriv]

/-- On `ℝ`, the operator norm of the second iterated Fréchet derivative equals
`|deriv (deriv φ) x|` wherever `fderiv ℝ φ` is differentiable. -/
theorem norm_iteratedFDeriv_two_real {φ : ℝ → ℝ} {x : ℝ}
    (hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x) :
    ‖iteratedFDeriv ℝ 2 φ x‖ = |deriv (deriv φ) x| := by
  have h1 := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp_hasDerivAt x
    hdiff.hasDerivAt).deriv
  rw [show (⇑(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ φ) = deriv φ from
    funext fun _ ↦ fderiv_apply_one_eq_deriv] at h1
  have heq : iteratedFDeriv ℝ 2 φ x (fun _ ↦ (1 : ℝ)) = deriv (deriv φ) x := by
    rw [iteratedFDeriv_two_apply, fderiv_apply_one_eq_deriv]; exact h1.symm
  refine le_antisymm ((ContinuousMultilinearMap.opNorm_le_iff (abs_nonneg _)).mpr fun v ↦ ?_) ?_
  · have hmap := (iteratedFDeriv ℝ 2 φ x).map_smul_univ v (fun _ : Fin 2 ↦ (1 : ℝ))
    rw [show (fun i : Fin 2 ↦ v i • (1 : ℝ)) = v from funext fun _ ↦ by simp, smul_eq_mul,
      Fin.prod_univ_two] at hmap
    rw [hmap, heq, Real.norm_eq_abs, abs_mul, abs_mul, Fin.prod_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith [mul_comm |deriv (deriv φ) x| (|v 0| * |v 1|)]
  · calc |deriv (deriv φ) x| = ‖iteratedFDeriv ℝ 2 φ x (fun _ ↦ (1 : ℝ))‖ := by
          rw [heq, Real.norm_eq_abs]
      _ ≤ ‖iteratedFDeriv ℝ 2 φ x‖ * ∏ _i : Fin 2, ‖(1 : ℝ)‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 φ x‖ := by simp

/-- The second derivative `deriv (deriv φ)` of a `C²` function `φ : ℝ → ℝ` is continuous. -/
theorem continuous_deriv_deriv_of_contDiff {φ : ℝ → ℝ} (hcd : ContDiff ℝ 2 φ) :
    Continuous (deriv (deriv φ)) := by
  have hcd1 : ContDiff ℝ 1 (deriv φ) := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff (n := 1)).comp
      (hcd.fderiv_right (m := 1) (by norm_num))
    simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using h1
  exact hcd1.continuous_deriv (by norm_num)

/-- An even function `φ : ℝ → ℝ` differentiable at `0` has `deriv φ 0 = 0`. -/
theorem deriv_eq_zero_of_even {φ : ℝ → ℝ} (hdiff : DifferentiableAt ℝ φ 0)
    (heven : ∀ x, φ (-x) = φ x) : deriv φ 0 = 0 := by
  have hcomp : HasDerivAt φ (deriv φ 0) (-0) := by simpa using hdiff.hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ ↦ φ (-x)) (deriv φ 0 * (-1)) 0 :=
    hcomp.comp 0 (hasDerivAt_neg (0 : ℝ))
  have heq : (fun x ↦ φ (-x)) = φ := funext heven
  rw [heq] at h1
  linarith [h1.deriv]

/-- A function `φ : ℝ → ℝ` symmetric about `L` (`φ (2 * L - x) = φ x`) and differentiable at `L`
has `deriv φ L = 0`. -/
theorem deriv_eq_zero_of_reflect_at {φ : ℝ → ℝ} {L : ℝ} (hdiff : DifferentiableAt ℝ φ L)
    (hsym : ∀ x, φ (2 * L - x) = φ x) : deriv φ L = 0 := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 2 * L - x) (-1) L := by
    simpa using (hasDerivAt_id L).const_sub (2 * L)
  have hcomp : HasDerivAt φ (deriv φ L) (2 * L - L) := by
    simpa [show 2 * L - L = L by ring] using hdiff.hasDerivAt
  have h1 : HasDerivAt (fun x ↦ φ (2 * L - x)) (deriv φ L * (-1)) L := hcomp.comp L hsub
  have heq : (fun x ↦ φ (2 * L - x)) = φ := funext hsym
  rw [heq] at h1
  linarith [h1.deriv]

end Helpers1D

/-! ### Section 3: Whole-Space 1D Cauchy Heat Potential Symmetries and Smoothing Estimates -/

section CauchyPotential1D

/-- The whole-space Cauchy heat potential of a constant function `fun _ ↦ c` is identically `c`. -/
@[simp]
theorem heatCauchyPotential_const (c τ x : ℝ) :
    TauCeti.heatCauchyPotential (fun _ : ℝ ↦ c) τ x = c := by
  rw [TauCeti.heatCauchyPotential_def, integral_smul_const,
    TauCeti.integral_heatKernel one_pos, one_smul]

/-- The 1D Cauchy heat potential preserves evenness in space. -/
theorem heatCauchyPotential_even {g : ℝ → ℝ} (heven : ∀ y, g (-y) = g y) (τ x : ℝ) :
    TauCeti.heatCauchyPotential g τ (-x) = TauCeti.heatCauchyPotential g τ x := by
  rw [TauCeti.heatCauchyPotential_def, TauCeti.heatCauchyPotential_def, ← integral_neg_eq_self]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    have hK : TauCeti.heatKernel 1 (-y) = TauCeti.heatKernel 1 y := by
      simp [TauCeti.heatKernel_apply]
    simp only [smul_eq_mul, hK]
    rw [show -x - √τ * -y = -(x - √τ * y) by ring, heven])

/-- The 1D Cauchy heat potential preserves spatial periodicity of period `p`. -/
theorem heatCauchyPotential_add_period {g : ℝ → ℝ} (p : ℝ) (hper : ∀ y, g (y + p) = g y)
    (τ x : ℝ) : TauCeti.heatCauchyPotential g τ (x + p) = TauCeti.heatCauchyPotential g τ x := by
  rw [TauCeti.heatCauchyPotential_def, TauCeti.heatCauchyPotential_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    simp only [smul_eq_mul]
    rw [show x + p - √τ * y = (x - √τ * y) + p by ring, hper])

/-- Joint continuity in `(s, τ, x)` of `TauCeti.heatCauchyPotential (f s) (d * τ) x` for a bounded
jointly continuous family `f`. -/
theorem heatCauchyPotential_continuous_param {f : ℝ → ℝ → ℝ} {M : ℝ}
    (hf : Continuous (Function.uncurry f)) (hM : ∀ s y, |f s y| ≤ M) (d : ℝ) :
    Continuous fun q : ℝ × ℝ × ℝ ↦ TauCeti.heatCauchyPotential (f q.1) (d * q.2.1) q.2.2 := by
  rw [show (fun q : ℝ × ℝ × ℝ ↦ TauCeti.heatCauchyPotential (f q.1) (d * q.2.1) q.2.2) =
      fun q ↦ ∫ y : ℝ, TauCeti.heatKernel 1 y * f q.1 (q.2.2 - √(d * q.2.1) * y) from
    funext fun q ↦ TauCeti.heatCauchyPotential_def _ _ _]
  refine continuous_of_dominated (bound := fun y ↦ TauCeti.heatKernel 1 y * M)
    (fun q ↦ ((TauCeti.contDiff_heatKernel (k := 0) 1).continuous.mul (hf.comp
      (continuous_const.prodMk (continuous_const.sub
        (continuous_const.mul continuous_id))))).aestronglyMeasurable)
    (fun q ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos one_pos y)]
      exact mul_le_mul_of_nonneg_left (hM q.1 _) (TauCeti.heatKernel_pos one_pos y).le)
    ((TauCeti.integrable_heatKernel one_pos).mul_const M)
    (ae_of_all _ fun y ↦ (continuous_const (y := TauCeti.heatKernel 1 y)).mul (hf.comp
      (continuous_fst.prodMk (continuous_snd.snd.sub ((continuous_sqrt.comp
        (continuous_const.mul continuous_snd.fst)).smul continuous_const)))))

/-- Expresses the 1D heat-kernel convolution `(heatKernel τ ⋆ g) x` as
`∫ y, heatKernel τ (x - y) * g y`. -/
theorem heatKernel_convolution_eq_integral_sub_1d {τ : ℝ} {g : ℝ → ℝ} (x : ℝ) :
    (TauCeti.heatKernel τ ⋆ g) x = ∫ y : ℝ, TauCeti.heatKernel τ (x - y) * g y := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun z : ℝ ↦ TauCeti.heatKernel τ z * g (x - z)) volume x).symm

/-- Semigroup convolution law on `ℝ` for `TauCeti.heatCauchyPotential` at positive times `0 < a`
and `0 < b`. -/
theorem heatCauchyPotential_add_time {g : ℝ → ℝ} {M a b : ℝ}
    (hg : StronglyMeasurable g) (hM : ∀ y, |g y| ≤ M) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    TauCeti.heatCauchyPotential (TauCeti.heatCauchyPotential g a) b x =
      TauCeti.heatCauchyPotential g (a + b) x := by
  rw [TauCeti.heatCauchyPotential_eq_convolution _ hb x,
    TauCeti.heatCauchyPotential_eq_convolution_fun g ha,
    TauCeti.heatCauchyPotential_eq_convolution _ (add_pos ha hb) x]
  have hassoc := congrFun (convolution_assoc_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun _ _ _ ↦ by simp [mul_assoc])
    (TauCeti.integrable_heatKernel hb) (TauCeti.integrable_heatKernel ha)
    hg.aestronglyMeasurable (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hM y)) x
  rw [TauCeti.heatKernel_convolution_heatKernel hb ha, add_comm b a] at hassoc
  exact hassoc.symm

/-- Upper bound preservation `heatCauchyPotential g τ x ≤ M` for continuous bounded `g ≤ M`. -/
theorem heatCauchyPotential_le_of_forall_le {g : ℝ → ℝ} {B M : ℝ}
    (hg_c : Continuous g) (hg_bd : ∀ y, |g y| ≤ B) (hle : ∀ y, g y ≤ M) (τ x : ℝ) :
    TauCeti.heatCauchyPotential g τ x ≤ M := by
  rw [TauCeti.heatCauchyPotential_def, ← heatCauchyPotential_const M τ x,
    TauCeti.heatCauchyPotential_def]
  have hint_g : Integrable (fun y : ℝ ↦ TauCeti.heatKernel 1 y • g (x - √τ • y)) := by
    have hc : Continuous (fun y : ℝ ↦ TauCeti.heatKernel 1 y • g (x - √τ • y)) :=
      (TauCeti.contDiff_heatKernel (k := 0) 1).continuous.smul
        (hg_c.comp (continuous_const.sub (continuous_id.const_smul √τ)))
    refine ((TauCeti.integrable_heatKernel one_pos).mul_const B).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos one_pos y)]
    exact mul_le_mul_of_nonneg_left (hg_bd _) (TauCeti.heatKernel_pos one_pos y).le
  have hint_M : Integrable (fun y : ℝ ↦ TauCeti.heatKernel 1 y • M) :=
    (TauCeti.integrable_heatKernel one_pos).smul_const M
  exact integral_mono hint_g hint_M fun y ↦
    smul_le_smul_of_nonneg_left (hle _) (TauCeti.heatKernel_pos one_pos y).le

/-- Lower bound preservation `m ≤ heatCauchyPotential g τ x` for continuous bounded `m ≤ g`. -/
theorem le_heatCauchyPotential_of_forall_le {g : ℝ → ℝ} {B m : ℝ}
    (hg_c : Continuous g) (hg_bd : ∀ y, |g y| ≤ B) (hge : ∀ y, m ≤ g y) (τ x : ℝ) :
    m ≤ TauCeti.heatCauchyPotential g τ x := by
  have hneg := heatCauchyPotential_le_of_forall_le (g := fun y ↦ -g y) (B := B) (M := -m)
    hg_c.neg (fun y ↦ by simp [hg_bd y]) (fun y ↦ neg_le_neg (hge y)) τ x
  have hsmul := TauCeti.heatCauchyPotential_smul (-1 : ℝ) g τ x
  rw [show ((-1 : ℝ) • g) = fun y ↦ -g y from funext fun _ ↦ by simp, neg_one_smul] at hsmul
  linarith

/-- Spatial `ContDiff ℝ k` regularity of the 1D Cauchy heat potential at positive time `0 < τ`
for bounded continuous data. -/
theorem contDiff_heatCauchyPotential_1d {g : ℝ → ℝ} {M τ : ℝ} (k : ℕ∞)
    (hg_c : Continuous g) (hg_bd : ∀ y, |g y| ≤ M) (hτ : 0 < τ) :
    ContDiff ℝ k (TauCeti.heatCauchyPotential g τ) := by
  let _ := hg_c
  rw [TauCeti.heatCauchyPotential_eq_convolution_fun g hτ]
  exact (TauCeti.contDiff_heatKernel_convolution hτ
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg_bd y)).of_le
    (WithTop.coe_le_coe.mpr le_top)

/-- Time derivative of `s ↦ heatCauchyPotential g (d * (s - T₀)) x` for `s > T₀` (`0 < d`) on `ℝ`
in terms of `deriv (deriv ...)`. -/
theorem hasDerivAt_heatCauchyPotential_scaled {g : ℝ → ℝ} {M d T₀ s : ℝ}
    (hd : 0 < d) (hs : T₀ < s) (hg_c : Continuous g) (hg_bd : ∀ y, |g y| ≤ M) (x : ℝ) :
    HasDerivAt (fun r ↦ TauCeti.heatCauchyPotential g (d * (r - T₀)) x)
      (d * deriv (deriv (TauCeti.heatCauchyPotential g (d * (s - T₀)))) x) s := by
  have hτ : 0 < d * (s - T₀) := mul_pos hd (sub_pos.mpr hs)
  have hs_lin : HasDerivAt (fun r : ℝ ↦ d * (r - T₀)) d s := by
    simpa using ((hasDerivAt_id s).sub_const T₀).const_mul d
  have hd1 := (TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg_bd y)
    hτ x).comp s hs_lin
  have hcd : ContDiff ℝ 2 (TauCeti.heatCauchyPotential g (d * (s - T₀))) :=
    contDiff_heatCauchyPotential_1d 2 hg_c hg_bd hτ
  have hlap := laplacian_eq_deriv_deriv
    ((hcd.fderiv_right (by norm_num)).differentiable one_ne_zero x)
  exact hd1.congr_deriv (by rw [← hlap]; ring)

/-- Spatial first-derivative smoothing bound `‖fderiv ℝ (heatCauchyPotential g τ) x‖ ≤
K₁ * τ₀ ^ (-1 / 2) * M₀` uniformly for `0 < τ₀ ≤ τ`. -/
theorem norm_fderiv_heatCauchyPotential_le_1d {g : ℝ → ℝ} {M₀ τ₀ τ : ℝ}
    (hM₀ : 0 ≤ M₀) (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ)
    (hg_c : Continuous g) (hg_bd : ∀ y, |g y| ≤ M₀) (x : ℝ) :
    ‖fderiv ℝ (TauCeti.heatCauchyPotential g τ) x‖ ≤
      Classical.choose (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 1) *
        τ₀ ^ (-1 / 2 : ℝ) * M₀ := by
  have hτ_pos : 0 < τ := hτ₀.trans_le hτ
  set K₁ : ℝ := Classical.choose
    (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 1)
  have hK₁ : ∀ t : ℝ, 0 < t →
      ∫ z : ℝ, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel t : ℝ → ℝ) z‖ ≤
        K₁ * t ^ (-(1 : ℕ) / (2 : ℝ)) :=
    Classical.choose_spec (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 1)
  let _ := hg_c
  rw [TauCeti.heatCauchyPotential_eq_convolution_fun g hτ_pos, ← norm_iteratedFDeriv_one]
  have h1 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (g := g) hτ_pos
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg_bd y) 1 x
  have h2 : ∫ z : ℝ, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : ℝ → ℝ) z‖ ≤
      K₁ * τ ^ (-1 / 2 : ℝ) := by
    simpa only [Nat.cast_one] using hK₁ τ hτ_pos
  have hK₁_nn : 0 ≤ K₁ :=
    (integral_nonneg fun _ ↦ norm_nonneg _).trans (by simpa using hK₁ 1 one_pos)
  have hpow := rpow_le_rpow_of_nonpos hτ₀ hτ (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  calc _ ≤ (∫ z : ℝ, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ : ℝ → ℝ) z‖) * M₀ := h1
    _ ≤ (K₁ * τ ^ (-1 / 2 : ℝ)) * M₀ := mul_le_mul_of_nonneg_right h2 hM₀
    _ ≤ (K₁ * τ₀ ^ (-1 / 2 : ℝ)) * M₀ := by gcongr

/-- Spatial second-derivative smoothing bound `‖iteratedFDeriv ℝ 2 (heatCauchyPotential g τ) x‖ ≤
K₂ * τ₀⁻¹ * M₀` uniformly for `0 < τ₀ ≤ τ`. -/
theorem norm_iteratedFDeriv_two_heatCauchyPotential_le_1d {g : ℝ → ℝ} {M₀ τ₀ τ : ℝ}
    (hM₀ : 0 ≤ M₀) (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ)
    (hg_c : Continuous g) (hg_bd : ∀ y, |g y| ≤ M₀) (x : ℝ) :
    ‖iteratedFDeriv ℝ 2 (TauCeti.heatCauchyPotential g τ) x‖ ≤
      Classical.choose (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 2) *
        τ₀⁻¹ * M₀ := by
  have hτ_pos : 0 < τ := hτ₀.trans_le hτ
  set K₂ : ℝ := Classical.choose
    (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 2)
  have hK₂ : ∀ t : ℝ, 0 < t →
      ∫ z : ℝ, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel t : ℝ → ℝ) z‖ ≤
        K₂ * t ^ (-(2 : ℕ) / (2 : ℝ)) :=
    Classical.choose_spec (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 2)
  let _ := hg_c
  rw [TauCeti.heatCauchyPotential_eq_convolution_fun g hτ_pos]
  have h1 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (g := g) hτ_pos
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg_bd y) 2 x
  have h2 : ∫ z : ℝ, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ : ℝ → ℝ) z‖ ≤ K₂ * τ⁻¹ :=
    (hK₂ τ hτ_pos).trans_eq (by rw [show -(2 : ℕ) / (2 : ℝ) = -1 by norm_num, rpow_neg_one])
  have hinv := inv_anti₀ hτ₀ hτ
  have hK₂_nn : 0 ≤ K₂ :=
    (integral_nonneg fun _ ↦ norm_nonneg _).trans (by simpa using hK₂ 1 one_pos)
  calc _ ≤ (∫ z : ℝ, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ : ℝ → ℝ) z‖) * M₀ := h1
    _ ≤ (K₂ * τ⁻¹) * M₀ := mul_le_mul_of_nonneg_right h2 hM₀
    _ ≤ (K₂ * τ₀⁻¹) * M₀ := by gcongr

/-- Temporal Lipschitz estimate on the spatial second Fréchet derivative of
`heatCauchyPotential g τ` for Lipschitz initial data `g` on `0 < τ_s ≤ τ_t ≤ 2 * τ_s`. -/
theorem norm_iteratedFDeriv_two_heatCauchyPotential_sub_le_1d {g : ℝ → ℝ} {M₀ τ_s τ_t : ℝ}
    {L_g : ℝ≥0} (hτ_s : 0 < τ_s) (hτ_st : τ_s ≤ τ_t) (hτ_2 : τ_t ≤ 2 * τ_s)
    (hg_c : Continuous g) (hg_bd : ∀ y, |g y| ≤ M₀) (hg_lip : LipschitzWith L_g g) (x : ℝ) :
    ‖iteratedFDeriv ℝ 2 (TauCeti.heatCauchyPotential g τ_t) x -
        iteratedFDeriv ℝ 2 (TauCeti.heatCauchyPotential g τ_s) x‖ ≤
      (L_g : ℝ) * Classical.choose
        (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le
          (E := ℝ) 2 one_pos.le) *
        (τ_t - τ_s) * τ_s ^ ((-3 : ℝ) / 2) := by
  set K_sub : ℝ := Classical.choose
    (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le
      (E := ℝ) 2 one_pos.le)
  have hK_sub : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 2 * a →
      ∫ z : ℝ,
        ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel b : ℝ → ℝ) z -
          iteratedFDeriv ℝ 2 (TauCeti.heatKernel a : ℝ → ℝ) z‖ * ‖z‖ ^ (1 : ℝ) ≤
        K_sub * (b - a) * a ^ (((1 : ℝ) - (2 : ℕ) - 2) / 2) :=
    (Classical.choose_spec
      (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le
        (E := ℝ) 2 one_pos.le)).2
  let _ := hg_c
  rw [TauCeti.heatCauchyPotential_eq_convolution_fun g (hτ_s.trans_le hτ_st),
    TauCeti.heatCauchyPotential_eq_convolution_fun g hτ_s]
  have h1 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_sub_le_of_holderWith
    hτ_s (hτ_s.trans_le hτ_st)
    (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hg_bd z)
    hg_lip.holderWith two_ne_zero x
  have h2 : ∫ z : ℝ,
      ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ_t : ℝ → ℝ) z -
        iteratedFDeriv ℝ 2 (TauCeti.heatKernel τ_s : ℝ → ℝ) z‖ * ‖z‖ ^ ((1 : ℝ≥0) : ℝ) ≤
      K_sub * (τ_t - τ_s) * τ_s ^ ((-3 : ℝ) / 2) := by
    simpa only [NNReal.coe_one] using (hK_sub τ_s τ_t hτ_s hτ_st hτ_2).trans_eq
      (by rw [show ((1 : ℝ) - (2 : ℕ) - 2) / 2 = (-3 : ℝ) / 2 by norm_num])
  calc _ ≤ (L_g : ℝ) * (K_sub * (τ_t - τ_s) * τ_s ^ ((-3 : ℝ) / 2)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 L_g.coe_nonneg)
    _ = _ := by ring

end CauchyPotential1D

/-! ### Section 4: Homogeneous 1D Neumann Heat Semigroup on `[0, L]` -/

section NeumannHeatSemigroup

/-- Homogeneous one-dimensional Neumann heat semigroup on `[0, L]` with diffusivity `d`, defined
via the whole-space Cauchy heat potential applied to the even `2 L`-periodic extension of `u₀`. -/
def neumannHeatSemigroup (L d : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  TauCeti.heatCauchyPotential (extendEvenPeriodic L u₀) (d * t) x

theorem neumannHeatSemigroup_def (L d : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) :
    neumannHeatSemigroup L d u₀ t x =
      TauCeti.heatCauchyPotential (extendEvenPeriodic L u₀) (d * t) x := by rfl

@[simp]
theorem neumannHeatSemigroup_zero (L d : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    neumannHeatSemigroup L d u₀ 0 x = extendEvenPeriodic L u₀ x := by
  simp [neumannHeatSemigroup]

/-- At `t = 0`, `neumannHeatSemigroup L d u₀ 0` reproduces `u₀` on `[0, L]` (`0 < L`). -/
theorem neumannHeatSemigroup_zero_of_mem_Icc {L x : ℝ} (hL : 0 < L) (d : ℝ) (u₀ : ℝ → ℝ)
    (hx : x ∈ Icc 0 L) : neumannHeatSemigroup L d u₀ 0 x = u₀ x := by
  simp [neumannHeatSemigroup, extendEvenPeriodic_of_mem_Icc hL u₀ hx]

@[simp]
theorem neumannHeatSemigroup_neg (L d : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) :
    neumannHeatSemigroup L d u₀ t (-x) = neumannHeatSemigroup L d u₀ t x := by
  exact heatCauchyPotential_even (extendEvenPeriodic_neg L u₀) (d * t) x

/-- The homogeneous Neumann heat semigroup is `2 L`-periodic in `x`. -/
theorem neumannHeatSemigroup_add_two_mul (L d : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) :
    neumannHeatSemigroup L d u₀ t (x + 2 * L) = neumannHeatSemigroup L d u₀ t x := by
  exact heatCauchyPotential_add_period (2 * L) (extendEvenPeriodic_add_two_mul L u₀) (d * t) x

/-- The homogeneous Neumann heat semigroup is symmetric across `x = L`. -/
theorem neumannHeatSemigroup_two_mul_sub (L d : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) :
    neumannHeatSemigroup L d u₀ t (2 * L - x) = neumannHeatSemigroup L d u₀ t x := by
  rw [show 2 * L - x = -x + 2 * L by ring, neumannHeatSemigroup_add_two_mul,
    neumannHeatSemigroup_neg]

private lemma exists_abs_extendEvenPeriodic_le {L : ℝ} (hL : 0 < L) {u₀ : ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ (Icc 0 L)) :
    ∃ M ≥ 0, ∀ y, |extendEvenPeriodic L u₀ y| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₀
  refine ⟨max M₀ 0, le_max_right _ _, fun y ↦ ?_⟩
  have h1 : |u₀ (foldEvenPeriodic L y)| ≤ M₀ := by
    simpa [Real.norm_eq_abs] using hM₀ (foldEvenPeriodic L y) (foldEvenPeriodic_mem_Icc hL y)
  exact h1.trans (le_max_left _ _)

/-- Global space-time continuity of `(x, t) ↦ neumannHeatSemigroup L d u₀ t x` for
`u₀ ∈ C⁰([0, L])` (`0 < L`). -/
theorem continuous_neumannHeatSemigroup {L : ℝ} (hL : 0 < L) (d : ℝ) {u₀ : ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ (Icc 0 L)) :
    Continuous fun p : ℝ × ℝ ↦ neumannHeatSemigroup L d u₀ p.2 p.1 := by
  obtain ⟨M, _, hM⟩ := exists_abs_extendEvenPeriodic_le hL hu₀
  exact (TauCeti.continuous_heatCauchyPotential (continuous_extendEvenPeriodic hL hu₀)
    (fun y ↦ by simpa [Real.norm_eq_abs] using hM y)).comp
    ((continuous_const.mul continuous_snd).prodMk continuous_fst)

/-- Space-time continuity of `(x, t) ↦ neumannHeatSemigroup L d u₀ t x` on `[0, L] × [0, ∞)`
(`0 < L`). -/
theorem continuousOn_neumannHeatSemigroup {L : ℝ} (hL : 0 < L) (d : ℝ) {u₀ : ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ (Icc 0 L)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ neumannHeatSemigroup L d u₀ p.2 p.1) (Icc 0 L ×ˢ Ici 0) :=
  (continuous_neumannHeatSemigroup hL d hu₀).continuousOn

/-- Supremum contraction `|neumannHeatSemigroup L d u₀ t x| ≤ M` (`0 < L`). -/
theorem abs_neumannHeatSemigroup_le {L M : ℝ} (hL : 0 < L) (d : ℝ) {u₀ : ℝ → ℝ}
    (hu₀ : ∀ y ∈ Icc 0 L, |u₀ y| ≤ M) (t x : ℝ) :
    |neumannHeatSemigroup L d u₀ t x| ≤ M := by
  rw [← Real.norm_eq_abs, neumannHeatSemigroup_def]
  exact TauCeti.norm_heatCauchyPotential_le
    (fun y ↦ by rw [Real.norm_eq_abs]; exact abs_extendEvenPeriodic_le hL hu₀ y) (d * t) x

/-- Pointwise upper bound `neumannHeatSemigroup L d u₀ t x ≤ M` (`0 < L`). -/
theorem neumannHeatSemigroup_le_of_forall_le {L M : ℝ} (hL : 0 < L) (d : ℝ) {u₀ : ℝ → ℝ}
    (hu₀_c : ContinuousOn u₀ (Icc 0 L)) (hle : ∀ y ∈ Icc 0 L, u₀ y ≤ M) (t x : ℝ) :
    neumannHeatSemigroup L d u₀ t x ≤ M := by
  obtain ⟨B, _, hB⟩ := exists_abs_extendEvenPeriodic_le hL hu₀_c
  rw [neumannHeatSemigroup_def]
  exact heatCauchyPotential_le_of_forall_le (continuous_extendEvenPeriodic hL hu₀_c) hB
    (fun y ↦ hle _ (foldEvenPeriodic_mem_Icc hL y)) (d * t) x

/-- Pointwise lower bound `m ≤ neumannHeatSemigroup L d u₀ t x` (`0 < L`). -/
theorem le_neumannHeatSemigroup_of_forall_le {L m : ℝ} (hL : 0 < L) (d : ℝ) {u₀ : ℝ → ℝ}
    (hu₀_c : ContinuousOn u₀ (Icc 0 L)) (hge : ∀ y ∈ Icc 0 L, m ≤ u₀ y) (t x : ℝ) :
    m ≤ neumannHeatSemigroup L d u₀ t x := by
  obtain ⟨B, _, hB⟩ := exists_abs_extendEvenPeriodic_le hL hu₀_c
  rw [neumannHeatSemigroup_def]
  exact le_heatCauchyPotential_of_forall_le (continuous_extendEvenPeriodic hL hu₀_c) hB
    (fun y ↦ hge _ (foldEvenPeriodic_mem_Icc hL y)) (d * t) x

/-- Pointwise `[m, M]` box invariance of `neumannHeatSemigroup L d u₀ t x` (`0 < L`). -/
theorem neumannHeatSemigroup_mem_Icc {L m M : ℝ} (hL : 0 < L) (d : ℝ) {u₀ : ℝ → ℝ}
    (hu₀_c : ContinuousOn u₀ (Icc 0 L)) (hbox : ∀ y ∈ Icc 0 L, u₀ y ∈ Icc m M) (t x : ℝ) :
    neumannHeatSemigroup L d u₀ t x ∈ Icc m M :=
  ⟨le_neumannHeatSemigroup_of_forall_le hL d hu₀_c (fun y hy ↦ (hbox y hy).1) t x,
   neumannHeatSemigroup_le_of_forall_le hL d hu₀_c (fun y hy ↦ (hbox y hy).2) t x⟩

/-- Semigroup law `S(t)(S(s) u₀) = S(s + t) u₀` for `0 ≤ s` and `0 ≤ t` (`0 < L`, `0 < d`). -/
theorem neumannHeatSemigroup_add_time {L d s t : ℝ} (hL : 0 < L) (hd : 0 < d)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ (Icc 0 L)) (x : ℝ) :
    neumannHeatSemigroup L d (neumannHeatSemigroup L d u₀ s) t x =
      neumannHeatSemigroup L d u₀ (s + t) x := by
  have hext_s : extendEvenPeriodic L (neumannHeatSemigroup L d u₀ s) =
      neumannHeatSemigroup L d u₀ s := funext fun y ↦
    (eq_comp_foldEvenPeriodic_of_even_periodic hL (neumannHeatSemigroup_neg L d u₀ s)
      (neumannHeatSemigroup_add_two_mul L d u₀ s) y).symm
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [neumannHeatSemigroup_def, hext_s, funext (neumannHeatSemigroup_zero L d u₀), zero_add,
      neumannHeatSemigroup_def]
  · rcases ht.eq_or_lt with rfl | ht_pos
    · rw [neumannHeatSemigroup_zero, hext_s, add_zero]
    · obtain ⟨M, _, hM⟩ := exists_abs_extendEvenPeriodic_le hL hu₀
      have hfn : neumannHeatSemigroup L d u₀ s =
          TauCeti.heatCauchyPotential (extendEvenPeriodic L u₀) (d * s) :=
        funext (neumannHeatSemigroup_def L d u₀ s)
      rw [neumannHeatSemigroup_def, hext_s, hfn, neumannHeatSemigroup_def,
        heatCauchyPotential_add_time (continuous_extendEvenPeriodic hL hu₀).stronglyMeasurable hM
          (mul_pos hd hs_pos) (mul_pos hd ht_pos) x, mul_add]

/-- Smooth spatial regularity `ContDiff ℝ k (neumannHeatSemigroup L d u₀ t)` for `t > 0`
(`0 < L`, `0 < d`). -/
theorem contDiff_neumannHeatSemigroup {L d t : ℝ} (hL : 0 < L) (hd : 0 < d) (ht : 0 < t)
    (k : ℕ∞) {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ (Icc 0 L)) :
    ContDiff ℝ k (neumannHeatSemigroup L d u₀ t) := by
  obtain ⟨M, _, hM⟩ := exists_abs_extendEvenPeriodic_le hL hu₀
  have hfn : neumannHeatSemigroup L d u₀ t =
      TauCeti.heatCauchyPotential (extendEvenPeriodic L u₀) (d * t) :=
    funext (neumannHeatSemigroup_def L d u₀ t)
  rw [hfn]
  exact contDiff_heatCauchyPotential_1d k (continuous_extendEvenPeriodic hL hu₀) hM
    (mul_pos hd ht)

/-- Classical time derivative of `s ↦ neumannHeatSemigroup L d u₀ s x` at `t > 0` (`0 < L`,
`0 < d`). -/
theorem hasDerivAt_neumannHeatSemigroup {L d t : ℝ} (hL : 0 < L) (hd : 0 < d) (ht : 0 < t)
    {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ (Icc 0 L)) (x : ℝ) :
    HasDerivAt (fun s ↦ neumannHeatSemigroup L d u₀ s x)
      (d * deriv (deriv (neumannHeatSemigroup L d u₀ t)) x) t := by
  obtain ⟨M, _, hM⟩ := exists_abs_extendEvenPeriodic_le hL hu₀
  have hfn : neumannHeatSemigroup L d u₀ t =
      TauCeti.heatCauchyPotential (extendEvenPeriodic L u₀) (d * t) :=
    funext (neumannHeatSemigroup_def L d u₀ t)
  simp only [neumannHeatSemigroup_def, hfn]
  simpa only [sub_zero] using
    hasDerivAt_heatCauchyPotential_scaled (T₀ := 0) hd ht (continuous_extendEvenPeriodic hL hu₀)
      hM x

/-- Pointwise classical heat equation `∂_t u - d ∂_{xx} u = 0` for `neumannHeatSemigroup` at
`t > 0`. -/
theorem neumannHeatSemigroup_heat_eq {L d t : ℝ} (hL : 0 < L) (hd : 0 < d) (ht : 0 < t)
    {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ (Icc 0 L)) (x : ℝ) :
    deriv (fun s ↦ neumannHeatSemigroup L d u₀ s x) t -
      d * deriv (deriv (neumannHeatSemigroup L d u₀ t)) x = 0 := by
  rw [(hasDerivAt_neumannHeatSemigroup hL hd ht hu₀ x).deriv, sub_self]

/-- Vanishing spatial derivative at `x = 0` for `neumannHeatSemigroup` at `t > 0`. -/
theorem deriv_neumannHeatSemigroup_zero {L d t : ℝ} (hL : 0 < L) (hd : 0 < d) (ht : 0 < t)
    {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ (Icc 0 L)) :
    deriv (neumannHeatSemigroup L d u₀ t) 0 = 0 :=
  deriv_eq_zero_of_even ((contDiff_neumannHeatSemigroup hL hd ht 1 hu₀).differentiable one_ne_zero
    0) (neumannHeatSemigroup_neg L d u₀ t)

/-- Vanishing spatial derivative at `x = L` for `neumannHeatSemigroup` at `t > 0`. -/
theorem deriv_neumannHeatSemigroup_right {L d t : ℝ} (hL : 0 < L) (hd : 0 < d) (ht : 0 < t)
    {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ (Icc 0 L)) :
    deriv (neumannHeatSemigroup L d u₀ t) L = 0 :=
  deriv_eq_zero_of_reflect_at
    ((contDiff_neumannHeatSemigroup hL hd ht 1 hu₀).differentiable one_ne_zero L)
    (neumannHeatSemigroup_two_mul_sub L d u₀ t)

/-- Right-hand homogeneous Neumann boundary condition at `x = 0` for `neumannHeatSemigroup` at
`t > 0`. -/
theorem hasDerivWithinAt_neumannHeatSemigroup_zero {L d t : ℝ} (hL : 0 < L) (hd : 0 < d)
    (ht : 0 < t) {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ (Icc 0 L)) :
    HasDerivWithinAt (neumannHeatSemigroup L d u₀ t) 0 (Ici 0) 0 := by
  have hd0 := ((contDiff_neumannHeatSemigroup hL hd ht 1 hu₀).differentiable one_ne_zero 0)
    |>.hasDerivAt.hasDerivWithinAt (s := Ici 0)
  rwa [deriv_neumannHeatSemigroup_zero hL hd ht hu₀] at hd0

/-- Left-hand homogeneous Neumann boundary condition at `x = L` for `neumannHeatSemigroup` at
`t > 0`. -/
theorem hasDerivWithinAt_neumannHeatSemigroup_right {L d t : ℝ} (hL : 0 < L) (hd : 0 < d)
    (ht : 0 < t) {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ (Icc 0 L)) :
    HasDerivWithinAt (neumannHeatSemigroup L d u₀ t) 0 (Iic L) L := by
  have hdL := ((contDiff_neumannHeatSemigroup hL hd ht 1 hu₀).differentiable one_ne_zero L)
    |>.hasDerivAt.hasDerivWithinAt (s := Iic L)
  rwa [deriv_neumannHeatSemigroup_right hL hd ht hu₀] at hdL

end NeumannHeatSemigroup

end PDE

end
