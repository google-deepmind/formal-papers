module

public import PaperLib.Analysis.PDE.WeylChamber.DihedralHarmonic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Dihedral Weyl Chamber Heat-Kernel Conjecture and Boundary-Distance Equivalence

Formulates the open conjecture (`DihedralChamberHeatKernelConjectureFor`,
`DihedralChamberHeatKernelConjecture`) predicting genuinely sharp uniform comparability of the
Dirichlet heat kernel on the planar dihedral Weyl chamber `dihedralChamber m` (`1 ≤ m`) to the
product of rational saturation profiles built from the linear factors `dihedralHarmonicFactor m j`,
computes exact Euclidean distances (`Metric.infDist`) to the two boundary rays
`dihedralBoundaryRay1 m`, `dihedralBoundaryRay2 m` and to the vertex `{0}`, establishes uniform
comparability of the interior linear factors, and proves the unconditional equivalence between the
factorized conjecture and its boundary-and-vertex distance formulation for all `m ≥ 2`.

## Main declarations

* `WeylChamber.DihedralChamberHeatKernelConjectureFor`,
  `WeylChamber.DihedralChamberHeatKernelConjecture`: open conjecture predicates and unfolding API.
* `WeylChamber.dihedralBoundaryRay1`, `WeylChamber.dihedralBoundaryRay2`,
  `WeylChamber.infDist_origin_eq_norm`, `WeylChamber.infDist_dihedralBoundaryRay1_even`,
  `WeylChamber.infDist_dihedralBoundaryRay2_even`, `WeylChamber.infDist_dihedralBoundaryRay1_odd`,
  `WeylChamber.infDist_dihedralBoundaryRay2_odd`, `WeylChamber.infDist_dihedralBoundaryRay1`,
  `WeylChamber.infDist_dihedralBoundaryRay2`.
* `WeylChamber.isUniformlyComparableOn_coord_zero_norm`,
  `WeylChamber.isUniformlyComparableOn_dihedralHarmonicFactor_even`,
  `WeylChamber.isUniformlyComparableOn_dihedralHarmonicFactor_odd`,
  `WeylChamber.isUniformlyComparableOn_dihedralHarmonicFactor_div_add_even`,
  `WeylChamber.isUniformlyComparableOn_dihedralHarmonicFactor_div_add_odd`,
  `WeylChamber.dihedralChamberHeatKernelConjectureFor_iff_dist`.

## References

* Krzysztof Stempak, *Genuinely sharp estimates for heat kernels on some planar cones being Weyl
  chambers*, arXiv:2401.03957 (2024) (source licensed under CC0 1.0).
-/

public section
noncomputable section

namespace WeylChamber

open Metric Real Set
open scoped RealInnerProductSpace

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

section ConjectureDefinition

/-- Open conjecture for a fixed dihedral order `m`: when `1 ≤ m`, the Dirichlet (`weylSignDet`)
heat kernel on `dihedralChamber m` is uniformly comparable on
`dihedralChamber m × dihedralChamber m × (0, ∞)` to the product of rational saturation profiles
`∏ j : Fin m, (h_{j,m}(x) h_{j,m}(y)) / (h_{j,m}(x) h_{j,m}(y) + t)` times the 2D Gaussian heat
kernel `TauCeti.heatKernel t (x - y)`. -/
@[expose] def DihedralChamberHeatKernelConjectureFor (m : ℕ) : Prop :=
  1 ≤ m → IsUniformlyComparableOn
    {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
    (fun p ↦ weylEtaHeatKernel (dihedralRootSystem m) (weylSignDet (dihedralRootSystem m))
      p.2.2 p.1 p.2.1)
    (fun p ↦ (∏ j : Fin m,
        (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1) /
          (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1 + p.2.2)) *
      TauCeti.heatKernel p.2.2 (p.1 - p.2.1))

theorem dihedralChamberHeatKernelConjectureFor_def (m : ℕ) :
    DihedralChamberHeatKernelConjectureFor m ↔
      (1 ≤ m → IsUniformlyComparableOn
        {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
        (fun p ↦ weylEtaHeatKernel (dihedralRootSystem m) (weylSignDet (dihedralRootSystem m))
          p.2.2 p.1 p.2.1)
        (fun p ↦ (∏ j : Fin m,
            (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1) /
              (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1 + p.2.2)) *
          TauCeti.heatKernel p.2.2 (p.1 - p.2.1))) := Iff.rfl

@[simp] theorem dihedralChamberHeatKernelConjectureFor_iff {m : ℕ} :
    DihedralChamberHeatKernelConjectureFor m ↔
      (1 ≤ m → IsUniformlyComparableOn
        {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
        (fun p ↦ weylEtaHeatKernel (dihedralRootSystem m) (weylSignDet (dihedralRootSystem m))
          p.2.2 p.1 p.2.1)
        (fun p ↦ (∏ j : Fin m,
            (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1) /
              (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1 + p.2.2)) *
          TauCeti.heatKernel p.2.2 (p.1 - p.2.1))) := Iff.rfl

/-- Universal dihedral Weyl chamber Dirichlet heat-kernel conjecture:
`DihedralChamberHeatKernelConjectureFor m` holds for every integer `m ≥ 1`. -/
@[expose] def DihedralChamberHeatKernelConjecture : Prop :=
  ∀ m, 1 ≤ m → DihedralChamberHeatKernelConjectureFor m

theorem dihedralChamberHeatKernelConjecture_def :
    DihedralChamberHeatKernelConjecture ↔ ∀ m, 1 ≤ m → DihedralChamberHeatKernelConjectureFor m :=
  Iff.rfl

@[simp] theorem dihedralChamberHeatKernelConjecture_iff :
    DihedralChamberHeatKernelConjecture ↔ ∀ m, 1 ≤ m → DihedralChamberHeatKernelConjectureFor m :=
  Iff.rfl

end ConjectureDefinition

section BoundaryRaysAndDistances

/-- First boundary half-line `L_{1,m}` of `dihedralChamber m`: `{s • (1, 0) | s ≥ 0}` for even `m`,
and `{s • planarUnitVec (π / (2m)) | s ≥ 0}` for odd `m`. -/
@[expose] def dihedralBoundaryRay1 (m : ℕ) : Set E₂ :=
  if Even m then {z | ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec 0}
  else {z | ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec (Real.pi / (2 * (m : ℝ)))}

theorem dihedralBoundaryRay1_def (m : ℕ) :
    dihedralBoundaryRay1 m =
      if Even m then {z | ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec 0}
      else {z | ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec (Real.pi / (2 * (m : ℝ)))} := rfl

@[simp, grind =] theorem mem_dihedralBoundaryRay1_iff {m : ℕ} {z : E₂} :
    z ∈ dihedralBoundaryRay1 m ↔
      if Even m then ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec 0
      else ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec (Real.pi / (2 * (m : ℝ))) := by
  by_cases he : Even m <;> simp [dihedralBoundaryRay1_def, he]

/-- Second boundary half-line `L_{2,m}` of `dihedralChamber m`:
`{s • planarUnitVec (π / m) | s ≥ 0}` for even `m`, and
`{s • planarUnitVec (-π / (2m)) | s ≥ 0}` for odd `m`. -/
@[expose] def dihedralBoundaryRay2 (m : ℕ) : Set E₂ :=
  if Even m then {z | ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec (Real.pi / (m : ℝ))}
  else {z | ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec (-(Real.pi / (2 * (m : ℝ))))}

theorem dihedralBoundaryRay2_def (m : ℕ) :
    dihedralBoundaryRay2 m =
      if Even m then {z | ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec (Real.pi / (m : ℝ))}
      else {z | ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec (-(Real.pi / (2 * (m : ℝ))))} := rfl

@[simp, grind =] theorem mem_dihedralBoundaryRay2_iff {m : ℕ} {z : E₂} :
    z ∈ dihedralBoundaryRay2 m ↔
      if Even m then ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec (Real.pi / (m : ℝ))
      else ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec (-(Real.pi / (2 * (m : ℝ)))) := by
  by_cases he : Even m <;> simp [dihedralBoundaryRay2_def, he]

/-- The Euclidean distance from `x : E₂` to the cone vertex `{0}` equals `‖x‖`. -/
theorem infDist_origin_eq_norm (x : E₂) : Metric.infDist x {(0 : E₂)} = ‖x‖ := by
  rw [Metric.infDist_singleton, dist_zero_right]

private lemma sin_le_cos_of_le_pi_div_four {α : ℝ} (h0 : 0 ≤ α) (hpi : α ≤ Real.pi / 4) :
    Real.sin α ≤ Real.cos α := by
  have h1 : Real.sin α ≤ Real.sin (Real.pi / 4) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hpi
  have h2 : Real.cos (Real.pi / 4) ≤ Real.cos α :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hpi
  rw [Real.sin_pi_div_four] at h1; rw [Real.cos_pi_div_four] at h2; linarith

private lemma dist_sq_sub_smul_planarUnitVec (x : E₂) (α s : ℝ) :
    dist x (s • planarUnitVec α) ^ 2 =
      (x 0 * Real.cos α + x 1 * Real.sin α - s) ^ 2 +
        (x 0 * Real.sin α - x 1 * Real.cos α) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, planarUnitVec_apply_zero,
    planarUnitVec_apply_one, RCLike.inner_apply, conj_trivial]
  linear_combination (x 0 ^ 2 + x 1 ^ 2 - s ^ 2) * (Real.cos_sq_add_sin_sq α).symm

private lemma infDist_ray_eq_abs (x : E₂) (α : ℝ)
    (hproj : 0 ≤ x 0 * Real.cos α + x 1 * Real.sin α) :
    Metric.infDist x {z | ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec α} =
      |x 0 * Real.sin α - x 1 * Real.cos α| := by
  let L : Set E₂ := {z | ∃ s : ℝ, 0 ≤ s ∧ z = s • planarUnitVec α}
  have hne : L.Nonempty := ⟨0, 0, le_rfl, by simp⟩
  apply le_antisymm
  · let s₀ : ℝ := x 0 * Real.cos α + x 1 * Real.sin α
    have hmem : s₀ • planarUnitVec α ∈ L := ⟨s₀, hproj, rfl⟩
    have hdist : dist x (s₀ • planarUnitVec α) = |x 0 * Real.sin α - x 1 * Real.cos α| := by
      have hsq : dist x (s₀ • planarUnitVec α) ^ 2 = |x 0 * Real.sin α - x 1 * Real.cos α| ^ 2 := by
        rw [dist_sq_sub_smul_planarUnitVec, sub_self, zero_pow two_ne_zero, zero_add, sq_abs]
      exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp hsq
    exact hdist ▸ Metric.infDist_le_dist_of_mem hmem
  · refine (Metric.le_infDist hne).mpr fun z hz ↦ ?_
    rcases hz with ⟨s, _, rfl⟩
    have hsq : |x 0 * Real.sin α - x 1 * Real.cos α| ^ 2 ≤ dist x (s • planarUnitVec α) ^ 2 := by
      rw [dist_sq_sub_smul_planarUnitVec, sq_abs]
      nlinarith [sq_nonneg (x 0 * Real.cos α + x 1 * Real.sin α - s)]
    exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp hsq

/-- Exact distance from `x ∈ dihedralChamber m` to `dihedralBoundaryRay1 m` for even `m ≥ 2`. -/
theorem infDist_dihedralBoundaryRay1_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {x : E₂}
    (hx : x ∈ dihedralChamber m) : Metric.infDist x (dihedralBoundaryRay1 m) = x 1 := by
  have hx0 : 0 < x 0 := by
    simpa [dihedralHarmonicFactor_zero (by omega : 1 ≤ m)] using
      dihedralHarmonicFactor_pos_of_mem_dihedralChamber (by omega : 1 ≤ m) ⟨0, by omega⟩ hx
  have hx1 : 0 < x 1 := ((mem_dihedralChamber_even_iff hm heven).mp hx).1
  rw [dihedralBoundaryRay1_def, ite_eq_left heven,
    infDist_ray_eq_abs x 0 (by simp [hx0.le])]
  simp [abs_of_pos hx1]

/-- Exact distance from `x ∈ dihedralChamber m` to `dihedralBoundaryRay2 m` for even `m ≥ 2`. -/
theorem infDist_dihedralBoundaryRay2_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {x : E₂}
    (hx : x ∈ dihedralChamber m) :
    Metric.infDist x (dihedralBoundaryRay2 m) =
      x 0 * Real.sin (Real.pi / (m : ℝ)) - x 1 * Real.cos (Real.pi / (m : ℝ)) := by
  have hx0 : 0 < x 0 := by
    simpa [dihedralHarmonicFactor_zero (by omega : 1 ≤ m)] using
      dihedralHarmonicFactor_pos_of_mem_dihedralChamber (by omega : 1 ≤ m) ⟨0, by omega⟩ hx
  obtain ⟨hx1, hx_in⟩ := (mem_dihedralChamber_even_iff hm heven).mp hx
  have hm2r : (2 : ℝ) ≤ m := mod_cast hm
  have hsin : 0 < Real.sin (Real.pi / (m : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith))
  have hcos : 0 ≤ Real.cos (Real.pi / (m : ℝ)) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (m : ℝ) by positivity],
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm2r⟩
  rw [dihedralBoundaryRay2_def, ite_eq_left heven,
    infDist_ray_eq_abs x (Real.pi / (m : ℝ)) (by nlinarith), abs_of_pos hx_in]

private lemma odd_ray_proj_nonneg {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {x : E₂}
    (hx : x ∈ dihedralChamber m) :
    0 ≤ x 0 * Real.cos (Real.pi / (2 * (m : ℝ))) - |x 1| * Real.sin (Real.pi / (2 * (m : ℝ))) := by
  have hm3r : (3 : ℝ) ≤ m := mod_cast hm
  have hineq := (mem_dihedralChamber_odd_iff hm hodd).mp hx
  have hle : Real.sin (Real.pi / (2 * (m : ℝ))) ≤ Real.cos (Real.pi / (2 * (m : ℝ))) :=
    sin_le_cos_of_le_pi_div_four (by positivity)
      (by rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]; linarith)
  have hx0 : 0 < x 0 := by
    simpa [dihedralHarmonicFactor_zero (by omega : 1 ≤ m)] using
      dihedralHarmonicFactor_pos_of_mem_dihedralChamber (by omega : 1 ≤ m) ⟨0, by omega⟩ hx
  have h1 : |x 1| * Real.sin (Real.pi / (2 * (m : ℝ))) ≤
      |x 1| * Real.cos (Real.pi / (2 * (m : ℝ))) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have h2 : x 0 * Real.sin (Real.pi / (2 * (m : ℝ))) ≤
      x 0 * Real.cos (Real.pi / (2 * (m : ℝ))) := mul_le_mul_of_nonneg_left hle hx0.le
  linarith

/-- Exact distance from `x ∈ dihedralChamber m` to `dihedralBoundaryRay1 m` for odd `m ≥ 3`. -/
theorem infDist_dihedralBoundaryRay1_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {x : E₂}
    (hx : x ∈ dihedralChamber m) :
    Metric.infDist x (dihedralBoundaryRay1 m) =
      x 0 * Real.sin (Real.pi / (2 * (m : ℝ))) - x 1 * Real.cos (Real.pi / (2 * (m : ℝ))) := by
  have hm3r : (3 : ℝ) ≤ m := mod_cast hm
  have hproj := odd_ray_proj_nonneg hm hodd hx
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith))
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (m : ℝ))) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (m : ℝ)) by positivity],
      by rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]; linarith⟩
  have hineq := (mem_dihedralChamber_odd_iff hm hodd).mp hx
  have hpos : 0 < x 0 * Real.sin (Real.pi / (2 * (m : ℝ))) -
      x 1 * Real.cos (Real.pi / (2 * (m : ℝ))) := by
    have hle := mul_le_mul_of_nonneg_right (le_abs_self (x 1)) hcos_pos.le; linarith
  have hge : 0 ≤ x 0 * Real.cos (Real.pi / (2 * (m : ℝ))) +
      x 1 * Real.sin (Real.pi / (2 * (m : ℝ))) := by
    have hle := mul_le_mul_of_nonneg_right (neg_abs_le (x 1)) hsin_pos.le; linarith
  rw [dihedralBoundaryRay1_def, ite_eq_right (Nat.not_even_iff_odd.mpr hodd),
    infDist_ray_eq_abs x _ hge, abs_of_pos hpos]

/-- Exact distance from `x ∈ dihedralChamber m` to `dihedralBoundaryRay2 m` for odd `m ≥ 3`. -/
theorem infDist_dihedralBoundaryRay2_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {x : E₂}
    (hx : x ∈ dihedralChamber m) :
    Metric.infDist x (dihedralBoundaryRay2 m) =
      x 0 * Real.sin (Real.pi / (2 * (m : ℝ))) + x 1 * Real.cos (Real.pi / (2 * (m : ℝ))) := by
  have hm3r : (3 : ℝ) ≤ m := mod_cast hm
  have hproj := odd_ray_proj_nonneg hm hodd hx
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith))
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (m : ℝ))) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (m : ℝ)) by positivity],
      by rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]; linarith⟩
  have hineq := (mem_dihedralChamber_odd_iff hm hodd).mp hx
  have hpos : 0 < x 0 * Real.sin (Real.pi / (2 * (m : ℝ))) +
      x 1 * Real.cos (Real.pi / (2 * (m : ℝ))) := by
    have hle := mul_le_mul_of_nonneg_right (neg_abs_le (x 1)) hcos_pos.le; linarith
  have hge : 0 ≤ x 0 * Real.cos (-(Real.pi / (2 * (m : ℝ)))) +
      x 1 * Real.sin (-(Real.pi / (2 * (m : ℝ)))) := by
    rw [Real.cos_neg, Real.sin_neg]
    have hle := mul_le_mul_of_nonneg_right (le_abs_self (x 1)) hsin_pos.le; linarith
  rw [dihedralBoundaryRay2_def, ite_eq_right (Nat.not_even_iff_odd.mpr hodd),
    infDist_ray_eq_abs x _ hge, Real.sin_neg, Real.cos_neg,
    show x 0 * -Real.sin (Real.pi / (2 * (m : ℝ))) - x 1 * Real.cos (Real.pi / (2 * (m : ℝ))) =
      -(x 0 * Real.sin (Real.pi / (2 * (m : ℝ))) + x 1 * Real.cos (Real.pi / (2 * (m : ℝ)))) by
        ring, abs_neg, abs_of_pos hpos]

/-- Unified distance formula to `dihedralBoundaryRay1 m` on `dihedralChamber m` (`2 ≤ m`). -/
theorem infDist_dihedralBoundaryRay1 {m : ℕ} (hm : 2 ≤ m) {x : E₂} (hx : x ∈ dihedralChamber m) :
    Metric.infDist x (dihedralBoundaryRay1 m) =
      if Even m then x 1
      else x 0 * Real.sin (Real.pi / (2 * (m : ℝ))) -
        x 1 * Real.cos (Real.pi / (2 * (m : ℝ))) := by
  by_cases he : Even m
  · rw [ite_eq_left he]; exact infDist_dihedralBoundaryRay1_even hm he hx
  · have hodd : Odd m := Nat.not_even_iff_odd.mp he
    rw [ite_eq_right he]
    exact infDist_dihedralBoundaryRay1_odd (by obtain ⟨r, rfl⟩ := hodd; omega) hodd hx

/-- Unified distance formula to `dihedralBoundaryRay2 m` on `dihedralChamber m` (`2 ≤ m`). -/
theorem infDist_dihedralBoundaryRay2 {m : ℕ} (hm : 2 ≤ m) {x : E₂} (hx : x ∈ dihedralChamber m) :
    Metric.infDist x (dihedralBoundaryRay2 m) =
      if Even m then
        x 0 * Real.sin (Real.pi / (m : ℝ)) - x 1 * Real.cos (Real.pi / (m : ℝ))
      else
        x 0 * Real.sin (Real.pi / (2 * (m : ℝ))) +
          x 1 * Real.cos (Real.pi / (2 * (m : ℝ))) := by
  by_cases he : Even m
  · rw [ite_eq_left he]; exact infDist_dihedralBoundaryRay2_even hm he hx
  · have hodd : Odd m := Nat.not_even_iff_odd.mp he
    rw [ite_eq_right he]
    exact infDist_dihedralBoundaryRay2_odd (by obtain ⟨r, rfl⟩ := hodd; omega) hodd hx

end BoundaryRaysAndDistances

section FactorComparabilityAndEquivalence

private lemma abs_coord_one_le_coord_zero {m : ℕ} (hm : 3 ≤ m) {x : E₂}
    (hx : x ∈ dihedralChamber m) : |x 1| ≤ x 0 := by
  by_cases he : Even m
  · have hm4 : 4 ≤ m := by obtain ⟨r, rfl⟩ := he; omega
    have hm4r : (4 : ℝ) ≤ m := mod_cast hm4
    obtain ⟨hx1, hx_in⟩ := (mem_dihedralChamber_even_iff (by omega) he).mp hx
    have hsin : 0 < Real.sin (Real.pi / (m : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith))
    have hle : Real.sin (Real.pi / (m : ℝ)) ≤ Real.cos (Real.pi / (m : ℝ)) :=
      sin_le_cos_of_le_pi_div_four (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm4r)
    have hmul : x 1 * Real.sin (Real.pi / (m : ℝ)) < x 0 * Real.sin (Real.pi / (m : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hle hx1.le; linarith
    rw [abs_of_pos hx1]; exact (lt_of_mul_lt_mul_right hmul hsin.le).le
  · have hodd : Odd m := Nat.not_even_iff_odd.mp he
    have hm3r : (3 : ℝ) ≤ m := mod_cast hm
    have hineq := (mem_dihedralChamber_odd_iff hm hodd).mp hx
    have hsin : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith))
    have hle : Real.sin (Real.pi / (2 * (m : ℝ))) ≤ Real.cos (Real.pi / (2 * (m : ℝ))) :=
      sin_le_cos_of_le_pi_div_four (by positivity)
        (by rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]; linarith)
    have hmul : |x 1| * Real.sin (Real.pi / (2 * (m : ℝ))) <
        x 0 * Real.sin (Real.pi / (2 * (m : ℝ))) := by
      have := mul_le_mul_of_nonneg_left hle (abs_nonneg (x 1)); linarith
    exact (lt_of_mul_lt_mul_right hmul hsin.le).le

/-- On `dihedralChamber m` (`3 ≤ m`), the horizontal coordinate `x 0` is uniformly comparable to
the Euclidean norm `‖x‖` (`(√2)⁻¹ ‖x‖ ≤ x 0 ≤ ‖x‖`). -/
theorem isUniformlyComparableOn_coord_zero_norm {m : ℕ} (hm : 3 ≤ m) :
    IsUniformlyComparableOn (dihedralChamber m) (fun x : E₂ ↦ x 0) (fun x : E₂ ↦ ‖x‖) := by
  refine ⟨Real.sqrt 2, by rw [Real.one_le_sqrt]; norm_num, fun x hx ↦ ?_⟩
  have hx0 : 0 < x 0 := by
    simpa [dihedralHarmonicFactor_zero (by omega : 1 ≤ m)] using
      dihedralHarmonicFactor_pos_of_mem_dihedralChamber (by omega : 1 ≤ m) ⟨0, by omega⟩ hx
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
  have habs := abs_coord_one_le_coord_zero hm hx
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hx0
  have hle1 : x 0 ≤ ‖x‖ := (sq_le_sq₀ hx0.le hnorm_pos.le).mp (by nlinarith [sq_nonneg (x 1)])
  have hle2 : ‖x‖ ≤ Real.sqrt 2 * x 0 := by
    refine (sq_le_sq₀ hnorm_pos.le (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm_sq]
    have hsq : x 1 ^ 2 ≤ x 0 ^ 2 := by rw [← sq_abs (x 1)]; nlinarith [abs_nonneg (x 1)]
    linarith
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hnorm_pos, ?_, hle1.trans (le_mul_of_one_le_left hnorm_pos.le
    (by rw [Real.one_le_sqrt]; norm_num))⟩
  rw [inv_mul_le_iff₀ hs2]; exact hle2

/-- For even `m ≥ 4`, every non-boundary linear factor `dihedralHarmonicFactor m j`
(`j.1 = 0 ∨ 3 ≤ j.1`) is uniformly comparable to `x ↦ x 0` on `dihedralChamber m`. -/
theorem isUniformlyComparableOn_dihedralHarmonicFactor_even {m : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {j : Fin m} (hj : j.val = 0 ∨ 3 ≤ j.val) :
    IsUniformlyComparableOn (dihedralChamber m)
      (fun x ↦ dihedralHarmonicFactor m j x) (fun x ↦ x 0) := by
  have hx0_pos : ∀ x ∈ dihedralChamber m, 0 < x 0 := fun x hx ↦ by
    simpa [dihedralHarmonicFactor_zero (by omega : 1 ≤ m)] using
      dihedralHarmonicFactor_pos_of_mem_dihedralChamber (by omega : 1 ≤ m) ⟨0, by omega⟩ hx
  have hux : ∀ x ∈ dihedralChamber m, dihedralRootSlope m 1 * x 1 < x 0 := fun x hx ↦ by
    obtain ⟨_, hx_in⟩ := (mem_dihedralChamber_even_iff (by omega) heven).mp hx
    have hsin : 0 < Real.sin (Real.pi / (m : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < m)))
    rw [dihedralRootSlope_even heven, Nat.cast_one, mul_one, Real.tan_eq_sin_div_cos, inv_div,
      div_mul_eq_mul_div, div_lt_iff₀ hsin]; linarith
  rcases hj with hj0 | hj3
  · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hjeq]
    simpa only [dihedralHarmonicFactor_zero (by omega : 1 ≤ m)] using
      IsUniformlyComparableOn.refl hx0_pos
  · let k : ℕ := j.val / 2
    have hk1 : 1 ≤ k := by omega
    have hk2 : k < m / 2 := by obtain ⟨r, rfl⟩ := heven; have := j.isLt; dsimp [k]; omega
    have hu1_pos : 0 < dihedralRootSlope m 1 :=
      dihedralRootSlope_pos_of_even heven le_rfl (by obtain ⟨r, rfl⟩ := heven; omega)
    have huk_pos : 0 < dihedralRootSlope m k := dihedralRootSlope_pos_of_even heven hk1 hk2
    by_cases hje : Even j.val
    · have hk_ge2 : 2 ≤ k := by obtain ⟨q, hq⟩ := hje; dsimp [k]; omega
      have hlt : dihedralRootSlope m k < dihedralRootSlope m 1 :=
        strictAntiOn_dihedralRootSlope_even heven ⟨le_rfl, by obtain ⟨r, rfl⟩ := heven; omega⟩
          ⟨hk1, hk2⟩ (by omega)
      let r : ℝ := dihedralRootSlope m k / dihedralRootSlope m 1
      have hr1 : r < 1 := (div_lt_one hu1_pos).mpr hlt
      rw [isUniformlyComparableOn_iff_exists_pos]
      refine ⟨1 - r, 1, sub_pos.mpr hr1, zero_lt_one, fun x hx ↦ ?_⟩
      have hx1 : 0 < x 1 := ((mem_dihedralChamber_even_iff (by omega) heven).mp hx).1
      have hval : dihedralHarmonicFactor m j x = x 0 - dihedralRootSlope m k * x 1 := by
        have hjeq : j = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp [k]; obtain ⟨q, hq⟩ := hje; omega)
        rw [hjeq, dihedralHarmonicFactor_two_mul_of_even heven hk1]
      rw [hval]
      have hbound : dihedralRootSlope m k * x 1 < r * x 0 := by
        have hmul := mul_lt_mul_of_pos_left (hux x hx) (div_pos huk_pos hu1_pos)
        rwa [show r * (dihedralRootSlope m 1 * x 1) = dihedralRootSlope m k * x 1 by
          dsimp [r]; field_simp [hu1_pos.ne']] at hmul
      exact ⟨hx0_pos x hx, by linarith, by linarith [mul_pos huk_pos hx1]⟩
    · rw [isUniformlyComparableOn_iff_exists_pos]
      refine ⟨1, 2, zero_lt_one, by norm_num, fun x hx ↦ ?_⟩
      have hx1 : 0 < x 1 := ((mem_dihedralChamber_even_iff (by omega) heven).mp hx).1
      have hval : dihedralHarmonicFactor m j x = x 0 + dihedralRootSlope m k * x 1 := by
        have hjeq : j = ⟨2 * k + 1, by omega⟩ := Fin.ext (by
          rcases Nat.even_or_odd j.val with h | ⟨q, hq⟩; · exact absurd h hje
          dsimp [k]; omega)
        rw [hjeq, dihedralHarmonicFactor_two_mul_add_one_of_even heven hk1]
      have hle_slope : dihedralRootSlope m k ≤ dihedralRootSlope m 1 := by
        rcases eq_or_lt_of_le hk1 with heq | hlt; · rw [← heq]
        exact (strictAntiOn_dihedralRootSlope_even heven
          ⟨le_rfl, by obtain ⟨r, rfl⟩ := heven; omega⟩ ⟨hk1, hk2⟩ hlt).le
      rw [hval]
      have hbound : dihedralRootSlope m k * x 1 < x 0 :=
        (mul_le_mul_of_nonneg_right hle_slope hx1.le).trans_lt (hux x hx)
      exact ⟨hx0_pos x hx, by linarith [mul_pos huk_pos hx1], by linarith⟩

/-- For odd `m ≥ 3`, every non-boundary linear factor `dihedralHarmonicFactor m j`
(`j.1 = 0 ∨ 3 ≤ j.1`) is uniformly comparable to `x ↦ x 0` on `dihedralChamber m`. -/
theorem isUniformlyComparableOn_dihedralHarmonicFactor_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    {j : Fin m} (hj : j.val = 0 ∨ 3 ≤ j.val) :
    IsUniformlyComparableOn (dihedralChamber m)
      (fun x ↦ dihedralHarmonicFactor m j x) (fun x ↦ x 0) := by
  have hx0_pos : ∀ x ∈ dihedralChamber m, 0 < x 0 := fun x hx ↦ by
    simpa [dihedralHarmonicFactor_zero (by omega : 1 ≤ m)] using
      dihedralHarmonicFactor_pos_of_mem_dihedralChamber (by omega : 1 ≤ m) ⟨0, by omega⟩ hx
  rcases hj with hj0 | hj3
  · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hjeq]
    simpa only [dihedralHarmonicFactor_zero (by omega : 1 ≤ m)] using
      IsUniformlyComparableOn.refl hx0_pos
  · let k : ℕ := (j.val - 1) / 2
    have hk1 : 1 ≤ k := by omega
    have hk2 : k < (m - 1) / 2 := by obtain ⟨r, rfl⟩ := hodd; have := j.isLt; dsimp [k]; omega
    have hu0_pos : 0 < dihedralRootSlope m 0 :=
      dihedralRootSlope_pos_of_odd hodd (lt_trans (Nat.lt_of_lt_of_le zero_lt_one hk1) hk2)
    have huk_pos : 0 < dihedralRootSlope m k := dihedralRootSlope_pos_of_odd hodd hk2
    have hlt : dihedralRootSlope m k < dihedralRootSlope m 0 :=
      strictAntiOn_dihedralRootSlope_odd hodd
        (Set.mem_Iio.mpr (lt_trans (Nat.lt_of_lt_of_le zero_lt_one hk1) hk2))
        hk2 (Nat.lt_of_lt_of_le zero_lt_one hk1)
    let r : ℝ := dihedralRootSlope m k / dihedralRootSlope m 0
    have hr1 : r < 1 := (div_lt_one hu0_pos).mpr hlt
    rw [isUniformlyComparableOn_iff_exists_pos]
    refine ⟨1 - r, 2, sub_pos.mpr hr1, by norm_num, fun x hx ↦ ?_⟩
    have hsin0 : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) := Real.sin_pos_of_pos_of_lt_pi
      (by positivity) (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < 2 * m)))
    have hu0x : dihedralRootSlope m 0 * |x 1| < x 0 := by
      have hineq := (mem_dihedralChamber_odd_iff hm hodd).mp hx
      rw [dihedralRootSlope_odd hodd, Nat.cast_zero, zero_add, one_div,
        show Real.pi * 2⁻¹ / (m : ℝ) = Real.pi / (2 * (m : ℝ)) by ring,
        Real.tan_eq_sin_div_cos, inv_div, div_mul_eq_mul_div, div_lt_iff₀ hsin0]; linarith
    have habs_lt : |dihedralRootSlope m k * x 1| < r * x 0 := by
      rw [abs_mul, abs_of_pos huk_pos]
      have hmul := mul_lt_mul_of_pos_left hu0x (div_pos huk_pos hu0_pos)
      rwa [show r * (dihedralRootSlope m 0 * |x 1|) = dihedralRootSlope m k * |x 1| by
        dsimp [r]; field_simp [hu0_pos.ne']] at hmul
    rcases abs_lt.mp habs_lt with ⟨hl, hr'⟩
    have hx0 := hx0_pos x hx
    rw [dihedralHarmonicFactor_def, ite_eq_right (Nat.not_even_iff_odd.mpr hodd),
      ite_eq_right (by omega : j.val ≠ 0)]
    split_ifs <;> exact ⟨hx0, by linarith, by nlinarith⟩

/-- Rational saturation factor comparability for non-boundary indices (`j.1 = 0 ∨ 3 ≤ j.1`) when
`m ≥ 4` is even. -/
theorem isUniformlyComparableOn_dihedralHarmonicFactor_div_add_even {m : ℕ} (hm : 4 ≤ m)
    (heven : Even m) {j : Fin m} (hj : j.val = 0 ∨ 3 ≤ j.val) :
    IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
      (fun p ↦ (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1) /
        (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1 + p.2.2))
      (fun p ↦ (p.1 0 * p.2.1 0) / (p.1 0 * p.2.1 0 + p.2.2)) := by
  let S : Set (E₂ × E₂ × ℝ) :=
    {p | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
  have h1 := isUniformlyComparableOn_dihedralHarmonicFactor_even hm heven hj
  exact isUniformlyComparableOn_div_add_of_comparable
    ((h1.comp_mapsTo (T := S) (f := fun p : E₂ × E₂ × ℝ ↦ p.1) (fun _ hp ↦ hp.1)).mul
      (h1.comp_mapsTo (T := S) (f := fun p : E₂ × E₂ × ℝ ↦ p.2.1) (fun _ hp ↦ hp.2.1)))
    (fun _ hp ↦ hp.2.2)

/-- Rational saturation factor comparability for non-boundary indices (`j.1 = 0 ∨ 3 ≤ j.1`) when
`m ≥ 3` is odd. -/
theorem isUniformlyComparableOn_dihedralHarmonicFactor_div_add_odd {m : ℕ} (hm : 3 ≤ m)
    (hodd : Odd m) {j : Fin m} (hj : j.val = 0 ∨ 3 ≤ j.val) :
    IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
      (fun p ↦ (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1) /
        (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1 + p.2.2))
      (fun p ↦ (p.1 0 * p.2.1 0) / (p.1 0 * p.2.1 0 + p.2.2)) := by
  let S : Set (E₂ × E₂ × ℝ) :=
    {p | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
  have h1 := isUniformlyComparableOn_dihedralHarmonicFactor_odd hm hodd hj
  exact isUniformlyComparableOn_div_add_of_comparable
    ((h1.comp_mapsTo (T := S) (f := fun p : E₂ × E₂ × ℝ ↦ p.1) (fun _ hp ↦ hp.1)).mul
      (h1.comp_mapsTo (T := S) (f := fun p : E₂ × E₂ × ℝ ↦ p.2.1) (fun _ hp ↦ hp.2.1)))
    (fun _ hp ↦ hp.2.2)

private lemma div_add_min_of_comparable_factor {m : ℕ} {f g : E₂ → ℝ}
    (hfg : IsUniformlyComparableOn (dihedralChamber m) f g) :
    IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
      (fun p ↦ (f p.1 * f p.2.1) / (f p.1 * f p.2.1 + p.2.2))
      (fun p ↦ min 1 (g p.1 * g p.2.1 / p.2.2)) := by
  let S : Set (E₂ × E₂ × ℝ) :=
    {p | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
  have hprod : IsUniformlyComparableOn S (fun p ↦ f p.1 * f p.2.1) (fun p ↦ g p.1 * g p.2.1) :=
    (hfg.comp_mapsTo (T := S) (f := fun p : E₂ × E₂ × ℝ ↦ p.1) (fun _ hp ↦ hp.1)).mul
      (hfg.comp_mapsTo (T := S) (f := fun p : E₂ × E₂ × ℝ ↦ p.2.1) (fun _ hp ↦ hp.2.1))
  have hrat := isUniformlyComparableOn_div_add_of_comparable hprod (fun _ hp ↦ hp.2.2)
  have hmin : IsUniformlyComparableOn S (fun p ↦ (g p.1 * g p.2.1) / (g p.1 * g p.2.1 + p.2.2))
      (fun p ↦ min 1 (g p.1 * g p.2.1 / p.2.2)) :=
    isUniformlyComparableOn_div_add_min.comp_mapsTo
      (f := fun p : E₂ × E₂ × ℝ ↦ (g p.1 * g p.2.1, p.2.2))
      fun p hp ↦ ⟨mul_pos (hfg.pos_right p.1 hp.1) (hfg.pos_right p.2.1 hp.2.1), hp.2.2⟩
  exact hrat.trans hmin

/-- Unconditional equivalence between the factorized dihedral chamber heat-kernel conjecture and its
boundary-and-vertex distance formulation for every `m ≥ 2`. -/
theorem dihedralChamberHeatKernelConjectureFor_iff_dist {m : ℕ} (hm : 2 ≤ m) :
    DihedralChamberHeatKernelConjectureFor m ↔
      IsUniformlyComparableOn
        {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
        (fun p ↦ weylEtaHeatKernel (dihedralRootSystem m) (weylSignDet (dihedralRootSystem m))
          p.2.2 p.1 p.2.1)
        (fun p ↦ (min 1 (‖p.1‖ * ‖p.2.1‖ / p.2.2)) ^ (m - 2) *
          min 1 (Metric.infDist p.1 (dihedralBoundaryRay1 m) *
            Metric.infDist p.2.1 (dihedralBoundaryRay1 m) / p.2.2) *
          min 1 (Metric.infDist p.1 (dihedralBoundaryRay2 m) *
            Metric.infDist p.2.1 (dihedralBoundaryRay2 m) / p.2.2) *
          TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) := by
  let S : Set (E₂ × E₂ × ℝ) :=
    {p | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
  let F : E₂ × E₂ × ℝ → ℝ := fun p ↦ (∏ j : Fin m,
      (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1) /
        (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1 + p.2.2)) *
    TauCeti.heatKernel p.2.2 (p.1 - p.2.1)
  let G : E₂ × E₂ × ℝ → ℝ := fun p ↦ (min 1 (‖p.1‖ * ‖p.2.1‖ / p.2.2)) ^ (m - 2) *
    min 1 (Metric.infDist p.1 (dihedralBoundaryRay1 m) *
      Metric.infDist p.2.1 (dihedralBoundaryRay1 m) / p.2.2) *
    min 1 (Metric.infDist p.1 (dihedralBoundaryRay2 m) *
      Metric.infDist p.2.1 (dihedralBoundaryRay2 m) / p.2.2) *
    TauCeti.heatKernel p.2.2 (p.1 - p.2.1)
  suffices hFG : IsUniformlyComparableOn S F G by
    rw [dihedralChamberHeatKernelConjectureFor_iff]
    exact ⟨fun h ↦ (h (by omega)).trans hFG, fun h _ ↦ h.trans hFG.symm⟩
  have hgauss : IsUniformlyComparableOn S (fun p ↦ TauCeti.heatKernel p.2.2 (p.1 - p.2.1))
      (fun p ↦ TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) :=
    IsUniformlyComparableOn.refl fun p hp ↦ TauCeti.heatKernel_pos hp.2.2 _
  by_cases hm2 : m = 2
  · subst hm2
    have hL1 : IsUniformlyComparableOn (dihedralChamber 2)
        (fun x ↦ dihedralHarmonicFactor 2 ⟨1, by decide⟩ x)
        (fun x ↦ Metric.infDist x (dihedralBoundaryRay1 2)) :=
      (IsUniformlyComparableOn.congr (fun x _ ↦ rfl) fun x hx ↦ by
        rw [infDist_dihedralBoundaryRay1_even le_rfl (by decide) hx,
          dihedralHarmonicFactor_one_of_even le_rfl (by decide)]).mpr
        (IsUniformlyComparableOn.refl fun x hx ↦
          dihedralHarmonicFactor_pos_of_mem_dihedralChamber (by decide) ⟨1, by decide⟩ hx)
    have hL2 : IsUniformlyComparableOn (dihedralChamber 2)
        (fun x ↦ dihedralHarmonicFactor 2 ⟨0, by decide⟩ x)
        (fun x ↦ Metric.infDist x (dihedralBoundaryRay2 2)) :=
      (IsUniformlyComparableOn.congr (fun x _ ↦ rfl) fun x hx ↦ by
        rw [infDist_dihedralBoundaryRay2_even le_rfl (by decide) hx,
          dihedralHarmonicFactor_zero (by decide)]
        simp).mpr
        (IsUniformlyComparableOn.refl fun x hx ↦
          dihedralHarmonicFactor_pos_of_mem_dihedralChamber (by decide) ⟨0, by decide⟩ hx)
    have hprod := ((div_add_min_of_comparable_factor hL2).mul
      (div_add_min_of_comparable_factor hL1)).mul hgauss
    refine (IsUniformlyComparableOn.congr (fun p _ ↦ ?_) (fun p _ ↦ ?_)).mp hprod
    · dsimp [F]; rw [Fin.prod_univ_two]
    · dsimp [G]; simp only [pow_zero, one_mul]; ring
  · have hm3 : 3 ≤ m := by omega
    let j1 : Fin m := ⟨1, by omega⟩
    let j2 : Fin m := ⟨2, by omega⟩
    let T : Finset (Fin m) := (Finset.univ.erase j1).erase j2
    have hj12 : j1 ≠ j2 := by intro h; have := congr_arg Fin.val h; dsimp [j1, j2] at this; omega
    have hj1_nmem : j1 ∉ insert j2 T := by simp [T, hj12]
    have hj2_nmem : j2 ∉ T := Finset.notMem_erase j2 _
    have huniv : Finset.univ = insert j1 (insert j2 T) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, T, true_iff]
      by_cases h1 : i = j1; · exact Or.inl h1
      by_cases h2 : i = j2; · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨h2, h1, trivial⟩)
    have hT_card : T.card = m - 2 := by
      have h1 : (Finset.univ.erase j1).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ _⟩), h1]; omega
    have hT_comp : ∀ j ∈ T, IsUniformlyComparableOn (dihedralChamber m)
        (fun x ↦ dihedralHarmonicFactor m j x) (fun x ↦ ‖x‖) := by
      intro j hj
      have hj_ne2 : j ≠ j2 := (Finset.mem_erase.mp hj).1
      have hj_ne1 : j ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj_cond : j.val = 0 ∨ 3 ≤ j.val := by
        have h1 : j.val ≠ 1 := fun h ↦ hj_ne1 (Fin.ext h)
        have h2 : j.val ≠ 2 := fun h ↦ hj_ne2 (Fin.ext h); omega
      by_cases he : Even m
      · exact (isUniformlyComparableOn_dihedralHarmonicFactor_even
          (by obtain ⟨r, rfl⟩ := he; omega) he hj_cond).trans
            (isUniformlyComparableOn_coord_zero_norm hm3)
      · exact (isUniformlyComparableOn_dihedralHarmonicFactor_odd hm3
          (Nat.not_even_iff_odd.mp he) hj_cond).trans
            (isUniformlyComparableOn_coord_zero_norm hm3)
    have hT_prod : IsUniformlyComparableOn S
        (fun p ↦ ∏ j ∈ T, (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1) /
          (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1 + p.2.2))
        (fun p ↦ (min 1 (‖p.1‖ * ‖p.2.1‖ / p.2.2)) ^ (m - 2)) := by
      have hp := IsUniformlyComparableOn.finset_prod fun j hj ↦
        div_add_min_of_comparable_factor (hT_comp j hj)
      refine (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun p _ ↦ ?_).mp hp
      rw [Finset.prod_const, hT_card]
    have hL1 : IsUniformlyComparableOn (dihedralChamber m)
        (fun x ↦ dihedralHarmonicFactor m j1 x)
        (fun x ↦ Metric.infDist x (dihedralBoundaryRay1 m)) := by
      by_cases he : Even m
      · exact (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun x hx ↦ by
          rw [infDist_dihedralBoundaryRay1_even hm he hx,
            dihedralHarmonicFactor_one_of_even hm he]).mpr
          (IsUniformlyComparableOn.refl fun x hx ↦
            dihedralHarmonicFactor_pos_of_mem_dihedralChamber (by omega) j1 hx)
      · have hodd : Odd m := Nat.not_even_iff_odd.mp he
        have hsin : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) := Real.sin_pos_of_pos_of_lt_pi
          (by positivity) (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < 2 * m)))
        have hrel : ∀ x ∈ dihedralChamber m,
            Metric.infDist x (dihedralBoundaryRay1 m) =
              Real.sin (Real.pi / (2 * (m : ℝ))) * dihedralHarmonicFactor m j1 x := fun x hx ↦ by
          rw [infDist_dihedralBoundaryRay1_odd hm3 hodd hx,
            show j1 = ⟨2 * 0 + 1, by omega⟩ from rfl,
            dihedralHarmonicFactor_two_mul_add_one_of_odd hodd, dihedralRootSlope_odd hodd,
            Nat.cast_zero, zero_add, one_div,
            show Real.pi * 2⁻¹ / (m : ℝ) = Real.pi / (2 * (m : ℝ)) by ring,
            Real.tan_eq_sin_div_cos, inv_div]; field_simp [hsin.ne']
        have hrefl := IsUniformlyComparableOn.refl fun x hx ↦
          dihedralHarmonicFactor_pos_of_mem_dihedralChamber (by omega) j1 hx
        exact (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun x hx ↦ (hrel x hx).symm).mp
          (hrefl.const_mul_right hsin)
    have hL2 : IsUniformlyComparableOn (dihedralChamber m)
        (fun x ↦ dihedralHarmonicFactor m j2 x)
        (fun x ↦ Metric.infDist x (dihedralBoundaryRay2 m)) := by
      by_cases he : Even m
      · have hsin : 0 < Real.sin (Real.pi / (m : ℝ)) := Real.sin_pos_of_pos_of_lt_pi
          (by positivity) (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < m)))
        have hrel : ∀ x ∈ dihedralChamber m,
            Metric.infDist x (dihedralBoundaryRay2 m) =
              Real.sin (Real.pi / (m : ℝ)) * dihedralHarmonicFactor m j2 x := fun x hx ↦ by
          rw [infDist_dihedralBoundaryRay2_even hm he hx,
            show j2 = ⟨2 * 1, by omega⟩ from rfl,
            dihedralHarmonicFactor_two_mul_of_even he le_rfl, dihedralRootSlope_even he,
            Nat.cast_one, mul_one, Real.tan_eq_sin_div_cos, inv_div]; field_simp [hsin.ne']
        have hrefl := IsUniformlyComparableOn.refl fun x hx ↦
          dihedralHarmonicFactor_pos_of_mem_dihedralChamber (by omega) j2 hx
        exact (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun x hx ↦ (hrel x hx).symm).mp
          (hrefl.const_mul_right hsin)
      · have hodd : Odd m := Nat.not_even_iff_odd.mp he
        have hsin : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) := Real.sin_pos_of_pos_of_lt_pi
          (by positivity) (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < 2 * m)))
        have hrel : ∀ x ∈ dihedralChamber m,
            Metric.infDist x (dihedralBoundaryRay2 m) =
              Real.sin (Real.pi / (2 * (m : ℝ))) * dihedralHarmonicFactor m j2 x := fun x hx ↦ by
          rw [infDist_dihedralBoundaryRay2_odd hm3 hodd hx,
            show j2 = ⟨2 * 0 + 2, by omega⟩ from rfl,
            dihedralHarmonicFactor_two_mul_add_two_of_odd hodd, dihedralRootSlope_odd hodd,
            Nat.cast_zero, zero_add, one_div,
            show Real.pi * 2⁻¹ / (m : ℝ) = Real.pi / (2 * (m : ℝ)) by ring,
            Real.tan_eq_sin_div_cos, inv_div]; field_simp [hsin.ne']
        have hrefl := IsUniformlyComparableOn.refl fun x hx ↦
          dihedralHarmonicFactor_pos_of_mem_dihedralChamber (by omega) j2 hx
        exact (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun x hx ↦ (hrel x hx).symm).mp
          (hrefl.const_mul_right hsin)
    have hcomb := ((hT_prod.mul (div_add_min_of_comparable_factor hL1)).mul
      (div_add_min_of_comparable_factor hL2)).mul hgauss
    refine (IsUniformlyComparableOn.congr (fun p _ ↦ ?_) (fun _ _ ↦ rfl)).mp hcomb
    dsimp [F]; rw [huniv, Finset.prod_insert hj1_nmem, Finset.prod_insert hj2_nmem]; ring

end FactorComparabilityAndEquivalence

end WeylChamber
