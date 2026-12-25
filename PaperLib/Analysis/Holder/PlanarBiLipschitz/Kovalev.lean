module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.PlanarBiLipschitz.DiskToSquare
public import PaperLib.Analysis.PlanarBiLipschitz.LineSeparation
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.LineExtension
import Mathlib.Topology.Piecewise
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Kovalev's Planar Extension Pillars and Standard Corollaries
This module declares Kovalev's planar bi-Lipschitz and injective Lipschitz extension pillars on
`EuclideanSpace ℝ (Fin 2)` together with isometric, anisotropic-linear, and vertical-shear base
cases, hypothesis-sharpness counterexamples, Jordan domain homeomorphism machinery, and
half-plane reflection, and extension consequences for Jordan domains, disks and the unit square,
bi-Lipschitz quadrilateral images `T([0, 1]²)`, and component-preserving straightening of planar
bi-Lipschitz curves:

1. **Base cases, sharpness counterexamples, Jordan homeomorphisms, and half-plane infrastructure**
   under standard Lean axioms: isometric circle and line extensions, vertical shear graphs,
   disconnected-domain / antilipschitz-omission / non-Lipschitz sharpness counterexamples,
   anisotropic linear base case, `1 ≤ C` constant lower bound, Jordan domain homeomorphisms
   for continuous injective disk maps, and the open half-plane partition of `ℝ² \ (ℝ × {0})`.
2. **Published extension pillars (the line theorem is proved)**:
   - `PaperLib.EuclideanSpace.exists_kovalev_circle_extension` (Kovalev 2019, *Bull. Lond. Math.
     Soc.* 51(4), 622–632, Theorem 1.1): linear `(2 * 10 ^ 14 * L)`-bi-Lipschitz extension from
     `sphere 0 1` to `closedBall 0 1`.
   - `PaperLib.EuclideanSpace.exists_kovalev_line_extension` (Kovalev 2012, *Conform. Geom. Dyn.*
     16(7), 124–131, Theorem 1.2): global `(2000 * L)`-bi-Lipschitz extension from `ℝ`
     (`t ↦ !₂[t, 0]`) to `ℝ²`, proved by the conformal-side and averaging construction.
   - `PaperLib.EuclideanSpace.exists_kovalev_circle_lipschitz_extension` (Kovalev 2019,
     *Bull. Lond. Math. Soc.* 51(4), 622–632): optimal linear `(C * L)`-Lipschitz injective
     extension from `sphere 0 1` to `closedBall 0 1` for arbitrary injective `L`-Lipschitz maps.
3. **Standard extension consequences**: rescaled disk extensions, sharp/rounded
   unit-square and bi-Lipschitz quadrilateral extensions, component-preserving curve straightening,
   and injective Lipschitz extensions with Jordan domain homeomorphisms across unit circles
   (ambient and subtype), arbitrary disks, unit squares, and bi-Lipschitz quadrilaterals.

## Main declarations

- `PaperLib.EuclideanSpace.exists_isometry_circle_extension`,
  `PaperLib.EuclideanSpace.exists_isometry_line_extension`, `PaperLib.EuclideanSpace.verticalShear`,
  `PaperLib.EuclideanSpace.symmBiLipschitzWith_verticalShear`
- `PaperLib.EuclideanSpace.kovalev_disconnected_domain_counterexample`,
  `PaperLib.EuclideanSpace.kovalev_lipschitz_only_counterexample`
- `PaperLib.EuclideanSpace.kovalev_anisotropic_lipschitz_base`,
  `PaperLib.EuclideanSpace.kovalev_lipschitz_circle_pos`,
  `PaperLib.EuclideanSpace.kovalev_lipschitz_extension_const_one_le`,
  `PaperLib.EuclideanSpace.kovalev_lipschitz_condition_necessary`
- `PaperLib.EuclideanSpace.disk_jordanDomain_homeomorph_of_continuousOn_injOn`
- `PaperLib.EuclideanSpace.planarLowerHalfPlane`, `PaperLib.EuclideanSpace.planarUpperHalfPlane`,
  `PaperLib.EuclideanSpace.planarLowerHalfPlane_union_planarUpperHalfPlane`
- `PaperLib.EuclideanSpace.exists_kovalev_circle_extension` (`megatheorem`)
- `PaperLib.EuclideanSpace.exists_kovalev_line_extension` (proved)
- `PaperLib.EuclideanSpace.exists_kovalev_circle_lipschitz_extension` (`megatheorem`)
- `PaperLib.EuclideanSpace.exists_kovalev_disk_extension` (`@[megatheorem_corollary]`)
- `PaperLib.EuclideanSpace.exists_kovalev_unitSquare_extension_sharp`,
  `PaperLib.EuclideanSpace.exists_kovalev_unitSquare_extension_five`,
  `PaperLib.EuclideanSpace.exists_kovalev_unitSquare_extension` (`@[megatheorem_corollary]`)
- `PaperLib.EuclideanSpace.exists_kovalev_deformedSquare_extension_five`,
  `PaperLib.EuclideanSpace.exists_kovalev_deformedSquare_extension` (`@[megatheorem_corollary]`)
- `PaperLib.EuclideanSpace.exists_kovalev_straightening` (proved)
- `PaperLib.EuclideanSpace.exists_kovalev_circle_lipschitz_homeomorph`,
  `PaperLib.EuclideanSpace.exists_kovalev_circle_lipschitz_subtype_homeomorph`,
  `PaperLib.EuclideanSpace.exists_kovalev_disk_lipschitz_homeomorph`,
  `PaperLib.EuclideanSpace.exists_kovalev_unitSquare_lipschitz_sharp`,
  `PaperLib.EuclideanSpace.exists_kovalev_unitSquare_lipschitz`,
  `PaperLib.EuclideanSpace.exists_kovalev_deformedSquare_lipschitz` (`@[megatheorem_corollary]`)

## References

- L. V. Kovalev, *Optimal extension of Lipschitz embeddings in the plane*, Bull. Lond. Math. Soc.
  51(4) (2019), 622–632, DOI `10.1112/blms.12255`.
- L. V. Kovalev, *Sharp distortion growth for bilipschitz extension of planar maps*, Conform.
  Geom. Dyn. 16(7) (2012), 124–131, DOI `10.1090/s1088-4173-2012-00243-3`.
- S. Daneri, A. Pratelli, *A planar bi-Lipschitz extension theorem*, Adv. Calc. Var. 8(3) (2015),
  221–266, DOI `10.1515/acv-2012-0013`.
- P. Tukia, *The planar Schönflies theorem for Lipschitz maps*, Ann. Acad. Sci. Fenn. Math. 5
  (1980), 49–72, DOI `10.5186/aasfm.1980.0529`.
* Michael Dymond, Vojtěch Kaluža, *Planar bilipschitz extension from separated nets*,
  arXiv:2410.22294 (2026) (CC BY 4.0). -/

public section

open Filter Function Metric Set Topology EuclideanSpace

namespace PaperLib.EuclideanSpace

/-! ### 1. Isometric Circle Base Case and Horizontal-Axis Reflection -/

section PureZFCInfrastructure

private lemma norm_sq_eq_coords (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Isometric circle-to-disk extension** (`prop:pbl-kovalev-isometry-circle`): under standard
Lean axioms, every map `f : ℝ² → ℝ²` preserving pairwise distances on `sphere 0 1` extends to a
global isometric bijection `F : ℝ² → ℝ²` (in particular symmetrically `1`-bi-Lipschitz on
`closedBall 0 1`) agreeing with `f` on `sphere 0 1`. -/
theorem exists_isometry_circle_extension
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, dist (f x) (f y) = dist x y) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Bijective F ∧ Isometry F ∧ SymmBiLipschitzOnWith 1 F (closedBall 0 1) ∧
      EqOn F f (sphere 0 1) := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let q₁ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hp₁ : p₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [p₁]
  have hq₁ : q₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [q₁]
  have hp₂ : p₂ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [p₂]
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (f p₁ + f q₁)
  let e₁ : EuclideanSpace ℝ (Fin 2) := f p₁ - m
  let e₂ : EuclideanSpace ℝ (Fin 2) := f p₂ - m
  have he₁_eq : e₁ = (1 / 2 : ℝ) • (f p₁ - f q₁) := by simp only [e₁, m]; module
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have hdist := hf p₁ hp₁ q₁ hq₁
    rw [dist_eq_norm, dist_eq_norm] at hdist
    have hpq_sq : ‖p₁ - q₁‖ ^ 2 = 4 := by
      rw [norm_sq_eq_coords]; simp [p₁, q₁]; norm_num
    have hfpq_sq : (f p₁ 0 - f q₁ 0) ^ 2 + (f p₁ 1 - f q₁ 1) ^ 2 = 4 := by
      have h1 : ‖f p₁ - f q₁‖ ^ 2 = 4 := by rw [hdist, hpq_sq]
      simpa [norm_sq_eq_coords] using h1
    have hc0 : e₁ 0 = (1 / 2 : ℝ) * (f p₁ 0 - f q₁ 0) := by simp [he₁_eq]
    have hc1 : e₁ 1 = (1 / 2 : ℝ) * (f p₁ 1 - f q₁ 1) := by simp [he₁_eq]
    rw [hc0, hc1]
    linear_combination (1 / 4 : ℝ) * hfpq_sq
  have hpolar : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((f x - m) 0 ^ 2 + (f x - m) 1 ^ 2 = 1) ∧
      ((f x - m) 0 * e₁ 0 + (f x - m) 1 * e₁ 1 = x 0) := by
    intro x hx
    have hx_sq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have h1 : ‖x‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp hx, one_pow]
      simpa [norm_sq_eq_coords] using h1
    have hd_p₁ : ((f x - m) 0 - e₁ 0) ^ 2 + ((f x - m) 1 - e₁ 1) ^ 2 = 2 - 2 * x 0 := by
      have hsub : f x - f p₁ = (f x - m) - e₁ := by simp only [e₁]; abel
      have hd := hf x hx p₁ hp₁
      rw [dist_eq_norm, dist_eq_norm, hsub] at hd
      have hsq : ‖(f x - m) - e₁‖ ^ 2 = ‖x - p₁‖ ^ 2 := by rw [hd]
      rw [norm_sq_eq_coords, norm_sq_eq_coords] at hsq
      simp only [PiLp.sub_apply, p₁, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq ⊢
      linear_combination hsq + hx_sq
    have hd_q₁ : ((f x - m) 0 + e₁ 0) ^ 2 + ((f x - m) 1 + e₁ 1) ^ 2 = 2 + 2 * x 0 := by
      have hsub : f x - f q₁ = (f x - m) + e₁ := by
        simp only [m, he₁_eq]
        module
      have hd := hf x hx q₁ hq₁
      rw [dist_eq_norm, dist_eq_norm, hsub] at hd
      have hsq : ‖(f x - m) + e₁‖ ^ 2 = ‖x - q₁‖ ^ 2 := by rw [hd]
      rw [norm_sq_eq_coords, norm_sq_eq_coords] at hsq
      simp only [PiLp.add_apply, PiLp.sub_apply, q₁, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hsq ⊢
      linear_combination hsq + hx_sq
    exact ⟨by linear_combination (1 / 2 : ℝ) * hd_p₁ + (1 / 2 : ℝ) * hd_q₁ - he₁_sq,
      by linear_combination (1 / 4 : ℝ) * hd_q₁ - (1 / 4 : ℝ) * hd_p₁⟩
  obtain ⟨he₂_sq, he₁₂_ortho⟩ := hpolar p₂ hp₂
  have hp₂0 : p₂ 0 = 0 := by simp [p₂]
  rw [hp₂0] at he₁₂_ortho
  have hf_on_sph : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f x = m + x 0 • e₁ + x 1 • e₂ := by
    intro x hx
    obtain ⟨hw_sq, hw_e₁⟩ := hpolar x hx
    have hx_sq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have h1 : ‖x‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hx, one_pow]
      simpa [norm_sq_eq_coords] using h1
    have hw_e₂ : (f x - m) 0 * e₂ 0 + (f x - m) 1 * e₂ 1 = x 1 := by
      have hsub : f x - f p₂ = (f x - m) - e₂ := by simp only [e₂]; abel
      have hd := hf x hx p₂ hp₂
      rw [dist_eq_norm, dist_eq_norm, hsub] at hd
      have hsq : ‖(f x - m) - e₂‖ ^ 2 = ‖x - p₂‖ ^ 2 := by rw [hd]
      rw [norm_sq_eq_coords, norm_sq_eq_coords] at hsq
      simp only [PiLp.sub_apply, p₂, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq hw_sq ⊢
      linear_combination -(1 / 2 : ℝ) * hsq + (1 / 2 : ℝ) * hw_sq +
        (1 / 2 : ℝ) * he₂_sq - (1 / 2 : ℝ) * hx_sq
    have hdiff_zero :
        ((f x - m) 0 - x 0 * e₁ 0 - x 1 * e₂ 0) ^ 2 +
          ((f x - m) 1 - x 0 * e₁ 1 - x 1 * e₂ 1) ^ 2 = 0 := by
      linear_combination hw_sq - 2 * x 0 * hw_e₁ - 2 * x 1 * hw_e₂ +
        x 0 ^ 2 * he₁_sq + x 1 ^ 2 * he₂_sq + 2 * x 0 * x 1 * he₁₂_ortho - hx_sq
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [PiLp.sub_apply] at hdiff_zero
    fin_cases i <;>
      · dsimp
        nlinarith [sq_nonneg (f x 0 - m 0 - x 0 * e₁ 0 - x 1 * e₂ 0),
          sq_nonneg (f x 1 - m 1 - x 0 * e₁ 1 - x 1 * e₂ 1)]
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ m + z 0 • e₁ + z 1 • e₂
  have hF_iso : Isometry F := by
    refine Isometry.of_dist_eq fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖F u - F v‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [norm_sq_eq_coords, norm_sq_eq_coords]
      simp only [F, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (u 0 - v 0) ^ 2 * he₁_sq + (u 1 - v 1) ^ 2 * he₂_sq +
        2 * (u 0 - v 0) * (u 1 - v 1) * he₁₂_ortho
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
  have hF_bi : SymmBiLipschitzWith 1 F := hF_iso.symmBiLipschitzWith
  exact ⟨F, ⟨hF_bi.injective, hF_bi.surjective_of_finiteDimensional⟩, hF_iso,
    hF_iso.symmBiLipschitzOnWith (closedBall 0 1), fun x hx ↦ (hf_on_sph x hx).symm⟩

private def planarReflectY (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0, -x 1]

@[simp] private lemma planarReflectY_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY x 0 = x 0 := rfl

@[simp] private lemma planarReflectY_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY x 1 = -x 1 := rfl

@[simp] private lemma planarReflectY_planarReflectY (x : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY (planarReflectY x) = x := by ext i; fin_cases i <;> simp

@[simp] private lemma planarReflectY_line (t : ℝ) :
    planarReflectY !₂[t, (0 : ℝ)] = !₂[t, 0] := by ext i; fin_cases i <;> simp

private lemma isometry_planarReflectY : Isometry planarReflectY := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖planarReflectY x - planarReflectY y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [norm_sq_eq_coords, norm_sq_eq_coords]
    simp only [PiLp.sub_apply, planarReflectY_apply_zero, planarReflectY_apply_one]
    ring
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private noncomputable def planarReflectYHomeomorph :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := planarReflectY
  invFun := planarReflectY
  left_inv := planarReflectY_planarReflectY
  right_inv := planarReflectY_planarReflectY
  continuous_toFun := isometry_planarReflectY.continuous
  continuous_invFun := isometry_planarReflectY.continuous

/-- The open lower half-plane `{p ∈ ℝ² | p 1 < 0}` (`ℝ × (-∞, 0)`). -/
@[expose] def planarLowerHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 < 0}

/-- The open upper half-plane `{p ∈ ℝ² | 0 < p 1}` (`ℝ × (0, ∞)`). -/
@[expose] def planarUpperHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 1}

theorem planarLowerHalfPlane_def :
    planarLowerHalfPlane = {p : EuclideanSpace ℝ (Fin 2) | p 1 < 0} :=
  rfl

theorem planarUpperHalfPlane_def :
    planarUpperHalfPlane = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1} :=
  rfl

@[simp, grind =]
theorem mem_planarLowerHalfPlane_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarLowerHalfPlane ↔ p 1 < 0 :=
  Iff.rfl

@[simp, grind =]
theorem mem_planarUpperHalfPlane_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarUpperHalfPlane ↔ 0 < p 1 :=
  Iff.rfl

theorem isOpen_planarLowerHalfPlane : IsOpen planarLowerHalfPlane :=
  isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 1)

theorem isOpen_planarUpperHalfPlane : IsOpen planarUpperHalfPlane :=
  isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 1)

theorem nonempty_planarLowerHalfPlane : planarLowerHalfPlane.Nonempty :=
  ⟨!₂[0, -1], by simp⟩

theorem nonempty_planarUpperHalfPlane : planarUpperHalfPlane.Nonempty :=
  ⟨!₂[0, 1], by simp⟩

theorem convex_planarLowerHalfPlane : Convex ℝ planarLowerHalfPlane :=
    fun x hx y hy a b ha hb hab ↦ by
  simp only [mem_planarLowerHalfPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hy
  · linarith [mul_neg_of_pos_of_neg ha' hx, mul_nonpos_of_nonneg_of_nonpos hb hy.le]

theorem convex_planarUpperHalfPlane : Convex ℝ planarUpperHalfPlane :=
    fun x hx y hy a b ha hb hab ↦ by
  simp only [mem_planarUpperHalfPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hy
  · linarith [mul_pos ha' hx, mul_nonneg hb hy.le]

theorem isConnected_planarLowerHalfPlane : IsConnected planarLowerHalfPlane :=
  ⟨nonempty_planarLowerHalfPlane, convex_planarLowerHalfPlane.isPreconnected⟩

theorem isConnected_planarUpperHalfPlane : IsConnected planarUpperHalfPlane :=
  ⟨nonempty_planarUpperHalfPlane, convex_planarUpperHalfPlane.isPreconnected⟩

theorem disjoint_planarLowerHalfPlane_planarUpperHalfPlane :
    Disjoint planarLowerHalfPlane planarUpperHalfPlane :=
  disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_planarLowerHalfPlane_iff.mp h1)
    (mem_planarUpperHalfPlane_iff.mp h2)

/-- The complement in `ℝ²` of the horizontal axis `range (fun t : ℝ ↦ !₂[t, 0])` is the disjoint
union `planarLowerHalfPlane ∪ planarUpperHalfPlane`. -/
theorem planarLowerHalfPlane_union_planarUpperHalfPlane :
    planarLowerHalfPlane ∪ planarUpperHalfPlane =
      (range (fun t : ℝ ↦ (!₂[t, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))))ᶜ := by
  ext p
  simp only [mem_union, mem_planarLowerHalfPlane_iff, mem_planarUpperHalfPlane_iff, mem_compl_iff,
    mem_range]
  refine ⟨fun h ⟨t, ht⟩ ↦ by rcases h with h | h <;> simp [← ht] at h, fun hne ↦ ?_⟩
  exact lt_or_gt_of_ne fun hp0 ↦ hne ⟨p 0, by ext i; fin_cases i <;> simp [hp0]⟩

@[simp]
private lemma image_planarReflectY_planarLowerHalfPlane :
    planarReflectY '' planarLowerHalfPlane = planarUpperHalfPlane := by
  ext p; simp only [mem_image, mem_planarLowerHalfPlane_iff, mem_planarUpperHalfPlane_iff]
  exact ⟨fun ⟨q, hq, h⟩ ↦ by simpa [← h] using hq,
    fun hp ↦ ⟨planarReflectY p, by simpa using hp, planarReflectY_planarReflectY p⟩⟩

@[simp]
private lemma image_planarReflectY_planarUpperHalfPlane :
    planarReflectY '' planarUpperHalfPlane = planarLowerHalfPlane := by
  ext p; simp only [mem_image, mem_planarLowerHalfPlane_iff, mem_planarUpperHalfPlane_iff]
  exact ⟨fun ⟨q, hq, h⟩ ↦ by simpa [← h] using hq,
    fun hp ↦ ⟨planarReflectY p, by simpa using hp, planarReflectY_planarReflectY p⟩⟩

private lemma symmBiLipschitzWith_of_leftInverse {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {L : ℝ} (hL : 0 < L) {f : E → F} {g : F → E}
    (hleft : LeftInverse g f) (hf : ∀ x y : E, ‖f x - f y‖ ≤ L * ‖x - y‖)
    (hg : ∀ u v : F, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    SymmBiLipschitzWith L f := by
  rw [symmBiLipschitzWith_iff_norm]
  refine ⟨hL, fun x y ↦ ⟨(inv_mul_le_iff₀ hL).mpr ?_, hf x y⟩⟩
  simpa only [hleft x, hleft y] using hg (f x) (f y)

private lemma norm_linComb_ortho_sq {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (u v : ℝ) :
    ‖u • e + v • (!₂[-e 1, e 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = u ^ 2 + v ^ 2 := by
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h1 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  linear_combination (u ^ 2 + v ^ 2) * he_sq

/-- **Isometric line extension to `ℝ²`** (`prop:pbl-kovalev-line-base-cases(i)`). Every isometric
map `ξ : ℝ → ℝ²` extends under standard Lean axioms to a global isometric (hence symmetrically
`1`-bi-Lipschitz) bijection `Δ : ℝ² → ℝ²` satisfying `Δ !₂[t, 0] = ξ t` for all `t : ℝ`. -/
theorem exists_isometry_line_extension {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : Isometry ξ) :
    ∃ Δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Bijective Δ ∧ Isometry Δ ∧ SymmBiLipschitzWith 1 Δ ∧ ∀ t : ℝ, Δ !₂[t, 0] = ξ t := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := ξ 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := ξ 1 - ξ 0
  let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[-e₁ 1, e₁ 0]
  have he₁_norm : ‖e₁‖ = 1 := by
    change ‖ξ 1 - ξ 0‖ = 1
    rw [← dist_eq_norm, hξ.dist_eq]
    simp
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h1 : ‖e₁‖ ^ 2 = 1 := by rw [he₁_norm, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hξ_eq : ∀ t : ℝ, ξ t = p₀ + t • e₁ := by
    intro t
    have h_t0 : (ξ t 0 - p₀ 0) ^ 2 + (ξ t 1 - p₀ 1) ^ 2 = t ^ 2 := by
      have hsq : ‖ξ t - p₀‖ ^ 2 = t ^ 2 := by
        change ‖ξ t - ξ 0‖ ^ 2 = t ^ 2
        rw [← dist_eq_norm, hξ.dist_eq, Real.dist_eq, sub_zero, sq_abs]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have h_t1 : (ξ t 0 - p₀ 0 - e₁ 0) ^ 2 + (ξ t 1 - p₀ 1 - e₁ 1) ^ 2 = (t - 1) ^ 2 := by
      have hsq : ‖ξ t - ξ 1‖ ^ 2 = (t - 1) ^ 2 := by
        rw [← dist_eq_norm, hξ.dist_eq, Real.dist_eq, sq_abs]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at hsq
      have hc0 : (ξ t - ξ 1) 0 = ξ t 0 - p₀ 0 - e₁ 0 := by simp [p₀, e₁]
      have hc1 : (ξ t - ξ 1) 1 = ξ t 1 - p₀ 1 - e₁ 1 := by simp [p₀, e₁]
      simpa [hc0, hc1, Real.norm_eq_abs, sq_abs] using hsq
    have hzero : (ξ t 0 - p₀ 0 - t * e₁ 0) ^ 2 + (ξ t 1 - p₀ 1 - t * e₁ 1) ^ 2 = 0 := by
      linear_combination (1 - t) * h_t0 + t * h_t1 + (t ^ 2 - t) * he₁_sq
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;>
      · dsimp
        nlinarith [sq_nonneg (ξ t 0 - p₀ 0 - t * e₁ 0), sq_nonneg (ξ t 1 - p₀ 1 - t * e₁ 1)]
  let Δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ p₀ + x 0 • e₁ + x 1 • e₂
  have hΔ_iso : Isometry Δ := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Δ x - Δ y = (x 0 - y 0) • e₁ + (x 1 - y 1) • e₂ := by simp only [Δ]; module
    have hsq : ‖Δ x - Δ y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [hsub, norm_linComb_ortho_sq he₁_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
  have hΔ_biLip : SymmBiLipschitzWith 1 Δ := hΔ_iso.symmBiLipschitzWith
  exact ⟨Δ, ⟨hΔ_biLip.injective, hΔ_biLip.surjective_of_finiteDimensional⟩, hΔ_iso, hΔ_biLip,
    fun t ↦ by simp [Δ, hξ_eq t]⟩

/-- Vertical shear `(x₀, x₁) ↦ (x₀, x₁ + g x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def verticalShear (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0, x 1 + g (x 0)]

/-- Definitional unfolding of `PaperLib.EuclideanSpace.verticalShear`. -/
theorem verticalShear_def (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    verticalShear g x = !₂[x 0, x 1 + g (x 0)] := rfl

/-- Coordinate `0` of `verticalShear g x`. -/
@[simp, grind =]
theorem verticalShear_apply_zero (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    verticalShear g x 0 = x 0 := rfl

/-- Coordinate `1` of `verticalShear g x`. -/
@[simp, grind =]
theorem verticalShear_apply_one (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    verticalShear g x 1 = x 1 + g (x 0) := rfl

/-- `verticalShear (-g)` is the two-sided inverse of `verticalShear g`. -/
@[simp]
theorem verticalShear_neg_apply (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    verticalShear (-g) (verticalShear g x) = x := by ext i; fin_cases i <;> simp

/-- `verticalShear g` maps the horizontal axis point `!₂[t, 0]` to the graph point `!₂[t, g t]`. -/
@[simp]
theorem verticalShear_line (g : ℝ → ℝ) (t : ℝ) :
    verticalShear g !₂[t, 0] = !₂[t, g t] := by ext i; fin_cases i <;> simp

private lemma norm_verticalShear_sub_le {K : ℝ} (hK : 0 ≤ K) {g : ℝ → ℝ}
    (hg : ∀ s t : ℝ, |g s - g t| ≤ K * |s - t|) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖verticalShear g x - verticalShear g y‖ ≤ (1 + K) * ‖x - y‖ := by
  have hdecomp : verticalShear g x - verticalShear g y =
      (x - y) + (!₂[0, g (x 0) - g (y 0)] : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp [verticalShear]; ring
  have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
    have hsq : |x 0 - y 0| ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [sq_abs, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 1 - y 1)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hvec :
      ‖(!₂[(0 : ℝ), g (x 0) - g (y 0)] : EuclideanSpace ℝ (Fin 2))‖ = |g (x 0) - g (y 0)| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hdecomp]
  calc ‖(x - y) + (!₂[(0 : ℝ), g (x 0) - g (y 0)] : EuclideanSpace ℝ (Fin 2))‖
      ≤ ‖x - y‖ + ‖(!₂[(0 : ℝ), g (x 0) - g (y 0)] : EuclideanSpace ℝ (Fin 2))‖ := norm_add_le _ _
    _ = ‖x - y‖ + |g (x 0) - g (y 0)| := by rw [hvec]
    _ ≤ ‖x - y‖ + K * |x 0 - y 0| := add_le_add le_rfl (hg (x 0) (y 0))
    _ ≤ ‖x - y‖ + K * ‖x - y‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcoord hK)
    _ = (1 + K) * ‖x - y‖ := by ring

/-- **Vertical-shear extension of a `K`-Lipschitz graph** (`prop:pbl-kovalev-line-base-cases(ii)`).
For `0 ≤ K` and any `K`-Lipschitz `g : ℝ → ℝ`, `verticalShear g` (`x ↦ !₂[x 0, x 1 + g (x 0)]`)
is bijective, globally symmetrically `(1 + K)`-bi-Lipschitz on `ℝ²`, and maps `!₂[t, 0]` to
`!₂[t, g t]` for all `t : ℝ`. -/
theorem symmBiLipschitzWith_verticalShear {K : ℝ} (hK : 0 ≤ K) {g : ℝ → ℝ}
    (hg : ∀ s t : ℝ, |g s - g t| ≤ K * |s - t|) :
    Bijective (verticalShear g) ∧
      SymmBiLipschitzWith (1 + K) (verticalShear g) ∧
      ∀ t : ℝ, verticalShear g !₂[t, 0] = !₂[t, g t] := by
  have hsurj : Surjective (verticalShear g) := fun y ↦
    ⟨verticalShear (-g) y, by
      have h1 := verticalShear_neg_apply (-g) y
      rwa [neg_neg] at h1⟩
  have hbij : Bijective (verticalShear g) :=
    ⟨fun x y hxy ↦ by simpa using congrArg (verticalShear (-g)) hxy, hsurj⟩
  have hneg_lip : ∀ s t : ℝ, |(-g) s - (-g) t| ≤ K * |s - t| := by
    intro s t
    have heq : (-g) s - (-g) t = -(g s - g t) := by simp only [Pi.neg_apply]; ring
    rw [heq, abs_neg]
    exact hg s t
  exact ⟨hbij, symmBiLipschitzWith_of_leftInverse (by linarith) (verticalShear_neg_apply g)
    (norm_verticalShear_sub_le hK hg) (norm_verticalShear_sub_le hK hneg_lip), verticalShear_line g⟩

/-- **Topological obstruction to bi-Lipschitz extension from a disconnected subset of the closed
unit disk** (`prop:pbl-kovalev-sharpness(i)`). On `A := sphere 0 1 ∪ {0} ⊆ ℝ²`, the map sending
`0` to `!₂[2, 0]` and fixing every nonzero point is symmetrically `3`-bi-Lipschitz on `A`, yet
admits no continuous injective extension to `closedBall 0 1`. -/
theorem kovalev_disconnected_domain_counterexample :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 1 ∪ {0}
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ if x = 0 then !₂[2, 0] else x
    SymmBiLipschitzOnWith 3 f A ∧
      ¬ ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧ EqOn F f A := by
  intro A f
  have hnorm_two : ‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hf_zero : f 0 = !₂[2, 0] := by simp [f]
  have hf_sphere : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x = x := by
    intro x hx
    have hne : x ≠ 0 := by intro rfl; simp at hx
    simp [f, hne]
  constructor
  · rw [symmBiLipschitzOnWith_iff_norm]
    refine ⟨by positivity, fun x hx y hy ↦ ?_⟩
    have hcross : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (3 : ℝ)⁻¹ * ‖u - 0‖ ≤ ‖f u - f 0‖ ∧ ‖f u - f 0‖ ≤ 3 * ‖u - 0‖ := by
      intro u hu
      have hu_norm : ‖u‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hu
      rw [sub_zero, hu_norm, hf_sphere u hu, hf_zero]
      have hdiff := norm_sub_norm_le (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) u
      rw [hnorm_two, hu_norm, norm_sub_rev] at hdiff
      refine ⟨by linarith, ?_⟩
      calc ‖u - (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖
          ≤ ‖u‖ + ‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ := norm_sub_le _ _
        _ = 3 * 1 := by rw [hu_norm, hnorm_two]; ring
    rcases hx with hx_sph | rfl
    · rcases hy with hy_sph | rfl
      · rw [hf_sphere x hx_sph, hf_sphere y hy_sph]
        exact ⟨by nlinarith [norm_nonneg (x - y)], by nlinarith [norm_nonneg (x - y)]⟩
      · exact hcross x hx_sph
    · rcases hy with hy_sph | rfl
      · rw [norm_sub_rev (0 : EuclideanSpace ℝ (Fin 2)) y, norm_sub_rev (f 0) (f y)]
        exact hcross y hy_sph
      · simp
  · rintro ⟨F, hF_cont, hF_inj, hF_eq⟩
    let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_closedBall_self zero_le_one
    obtain ⟨xStar, hxStarK, hmax⟩ :=
      (isCompact_closedBall 0 1).exists_isMaxOn ⟨0, h0K⟩ (continuous_norm.comp_continuousOn hF_cont)
    have hF0 : F 0 = !₂[2, 0] := (hF_eq (mem_union_right _ rfl)).trans hf_zero
    have htwo_le : 2 ≤ ‖F xStar‖ := by simpa [hF0, hnorm_two] using hmax h0K
    have hxStar_not_sph : xStar ∉ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      intro hx_sph
      have hFx : F xStar = xStar :=
        (hF_eq (mem_union_left _ hx_sph)).trans (hf_sphere xStar hx_sph)
      have h1 : ‖F xStar‖ = 1 := by simpa [hFx] using mem_sphere_zero_iff_norm.mp hx_sph
      linarith
    have hxStar_ball : xStar ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      mem_ball_zero_iff.mpr <| lt_of_le_of_ne (by simpa [K] using hxStarK)
        fun heq ↦ hxStar_not_sph (mem_sphere_zero_iff_norm.mpr heq)
    have hU_open : IsOpen (F '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isOpen_ball.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2)) (hF_cont.mono ball_subset_closedBall)
        (hF_inj.mono ball_subset_closedBall) rfl
    obtain ⟨ε, hε_pos, hball_sub⟩ :=
      Metric.isOpen_iff.mp hU_open (F xStar) (mem_image_of_mem F hxStar_ball)
    have hFx_pos : 0 < ‖F xStar‖ := by linarith
    let c : ℝ := 1 + ε / (2 * ‖F xStar‖)
    let w : EuclideanSpace ℝ (Fin 2) := c • F xStar
    have hw_mem_ball : w ∈ ball (F xStar) ε := by
      rw [mem_ball, dist_eq_norm]
      have hsub : w - F xStar = (ε / (2 * ‖F xStar‖)) • F xStar := by
        simp only [w, c, add_smul, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hhalf : ε / (2 * ‖F xStar‖) * ‖F xStar‖ = ε / 2 := by field_simp [hFx_pos.ne']
      linarith
    obtain ⟨x', hx'_ball, hFx'_eq⟩ := hball_sub hw_mem_ball
    have hle_max : ‖w‖ ≤ ‖F xStar‖ := hFx'_eq ▸ hmax (ball_subset_closedBall hx'_ball)
    have hw_norm : ‖w‖ = ‖F xStar‖ + ε / 2 := by
      simp only [w, c, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c)]
      field_simp [hFx_pos.ne']
    linarith

/-- **Necessity of the lower antilipschitz bound on `sphere 0 1`**
(`prop:pbl-kovalev-sharpness(ii)`). The constant zero map `f₀ := fun _ ↦ 0` is `1`-Lipschitz on
`sphere 0 1 ⊆ ℝ²`, yet admits no injective extension to `closedBall 0 1`. -/
theorem kovalev_lipschitz_only_counterexample :
    let f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (∀ x ∈ sphere 0 1, ∀ y ∈ sphere 0 1, dist (f₀ x) (f₀ y) ≤ 1 * dist x y) ∧
      ¬ ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        InjOn F (closedBall 0 1) ∧ EqOn F f₀ (sphere 0 1) := by
  intro f₀
  refine ⟨fun x _ y _ ↦ by simp [f₀], ?_⟩
  rintro ⟨F, hF_inj, hF_eq⟩
  let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  have hp_sph : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [p]
  have hq_sph : q ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [q]
  have hpq : p = q := hF_inj (sphere_subset_closedBall hp_sph) (sphere_subset_closedBall hq_sph)
    (by rw [hF_eq hp_sph, hF_eq hq_sph])
  have h0 : p 0 = q 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
  norm_num [p, q] at h0

private lemma lipschitzOnWith_of_dist_le {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ L * dist x y) :
    LipschitzOnWith ⟨L, hL⟩ f s :=
  lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
    change dist (f x) (f y) ≤ L * dist x y
    exact hf x hx y hy

private lemma mem_unit_sphere_of_sq {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    !₂[a, b] ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [h]

private lemma unit_antipodal_x_props :
    (!₂[(1 : ℝ), 0] ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (!₂[(-1 : ℝ), 0] ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ((!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[-1, 0]) ∧
      dist (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[-1, 0] = 2 := by
  refine ⟨mem_unit_sphere_of_sq (by norm_num), mem_unit_sphere_of_sq (by norm_num), ?_, ?_⟩
  · intro h; exact absurd (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h) (by norm_num)
  · rw [dist_eq_norm, show (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[-1, 0] = !₂[2, 0] by
      ext i; fin_cases i <;> simp; norm_num, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp

/-- **Anisotropic linear base case for planar Lipschitz extensions**
(`prop:pbl-kovalev-lipschitz-base-and-optimality(i)`): for `0 < L` and `ε ∈ (0, 1]`, the linear
map `f (x 0, x 1) := (L * x 0, ε * L * x 1)` is injective and `L`-Lipschitz on both `sphere 0 1`
and `closedBall 0 1`, while compressing vertical antipodes `!₂[0, 1]` and `!₂[0, -1]` by
`ε * L`. -/
theorem kovalev_anisotropic_lipschitz_base {L ε : ℝ} (hL : 0 < L) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1) :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[L * x 0, ε * L * x 1]
    InjOn f (sphere 0 1) ∧
      (∀ x ∈ sphere 0 1, ∀ y ∈ sphere 0 1, dist (f x) (f y) ≤ L * dist x y) ∧
      (!₂[(0 : ℝ), 1] ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (!₂[(0 : ℝ), -1] ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      dist (f !₂[0, 1]) (f !₂[0, -1]) =
        ε * L * dist (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) !₂[0, -1] ∧
      InjOn f (closedBall 0 1) ∧
      (∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, dist (f x) (f y) ≤ L * dist x y) := by
  intro f
  have hlip : ∀ x y, dist (f x) (f y) ≤ L * dist x y := fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, norm_sq_eq_coords, norm_sq_eq_coords]
    simp only [f, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (L * (x 1 - y 1))]
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy
    ext i; fin_cases i
    · exact mul_left_cancel₀ hL.ne' (by simpa [f] using h0)
    · exact mul_left_cancel₀ (mul_pos hε_pos hL).ne' (by simpa [f] using h1)
  have hcomp : dist (f !₂[0, 1]) (f !₂[0, -1]) =
      ε * L * dist (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) !₂[0, -1] := by
    rw [dist_eq_norm, dist_eq_norm,
      show f !₂[0, 1] - f !₂[0, -1] = !₂[0, 2 * (ε * L)] by ext i; fin_cases i <;> simp [f]; ring,
      show (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) - !₂[0, -1] = !₂[0, 2] by
        ext i; fin_cases i <;> simp; norm_num,
      EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)]; ring
  exact ⟨hinj.injOn, fun x _ y _ ↦ hlip x y, mem_unit_sphere_of_sq (by norm_num),
    mem_unit_sphere_of_sq (by norm_num), hcomp, hinj.injOn, fun x _ y _ ↦ hlip x y⟩

/-- **Automatic positivity of `L` for injective `L`-Lipschitz circle maps**
(`prop:pbl-kovalev-lipschitz-base-and-optimality(ii)`): if `0 ≤ L` and `f : ℝ² → ℝ²` is
injective and `L`-Lipschitz on `sphere 0 1`, then `0 < L`. -/
theorem kovalev_lipschitz_circle_pos {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf_inj : InjOn f (sphere 0 1))
    (hf_lip : ∀ x ∈ sphere 0 1, ∀ y ∈ sphere 0 1, dist (f x) (f y) ≤ L * dist x y) : 0 < L := by
  rcases eq_or_lt_of_le hL with rfl | hpos
  · obtain ⟨hp, hq, hne, _⟩ := unit_antipodal_x_props
    have hpos_dist : 0 < dist (f !₂[1, 0]) (f !₂[-1, 0]) :=
      dist_pos.mpr fun h ↦ hne (hf_inj hp hq h)
    linarith [hf_lip !₂[1, 0] hp !₂[-1, 0] hq]
  · exact hpos

/-- **Universal extension constant lower bound `1 ≤ C`**
(`prop:pbl-kovalev-lipschitz-base-and-optimality(ii)`): any constant `C : ℝ` for which every
injective `1`-Lipschitz map on `sphere 0 1` extends to an injective `C`-Lipschitz map on
`closedBall 0 1` satisfies `1 ≤ C`. -/
theorem kovalev_lipschitz_extension_const_one_le {C : ℝ}
    (hExt : ∀ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), InjOn f (sphere 0 1) →
      (∀ x ∈ sphere 0 1, ∀ y ∈ sphere 0 1, dist (f x) (f y) ≤ 1 * dist x y) →
      ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), InjOn F (closedBall 0 1) ∧
        (∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, dist (F x) (F y) ≤ C * dist x y) ∧
        EqOn F f (sphere 0 1)) :
    1 ≤ C := by
  obtain ⟨F, -, hF_lip, hF_eq⟩ := hExt id (injOn_id _) fun x _ y _ ↦ by simp
  obtain ⟨hp, hq, -, hdist⟩ := unit_antipodal_x_props
  have hle := hF_lip !₂[1, 0] (sphere_subset_closedBall hp) !₂[-1, 0] (sphere_subset_closedBall hq)
  rw [hF_eq hp, hF_eq hq, id_eq, id_eq, hdist] at hle
  linarith

/-- **Necessity of the Lipschitz hypothesis on `sphere 0 1`**
(`prop:pbl-kovalev-lipschitz-base-and-optimality(iii)`): the map `g (x₀, x₁) := (φ x₀, x₁)` with
`φ t := if 0 ≤ t then √t else -√(-t)` is continuous and injective on `sphere 0 1` (indeed
globally on `ℝ²`), yet for every `0 ≤ L` fails to be `L`-Lipschitz on `sphere 0 1` and admits no
`L`-Lipschitz extension to `closedBall 0 1`. -/
theorem kovalev_lipschitz_condition_necessary :
    let φ : ℝ → ℝ := fun t ↦ if 0 ≤ t then Real.sqrt t else -Real.sqrt (-t)
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[φ (x 0), x 1]
    ContinuousOn g (sphere 0 1) ∧ InjOn g (sphere 0 1) ∧
      (∀ L : ℝ, 0 ≤ L → ¬ ∀ x ∈ sphere 0 1, ∀ y ∈ sphere 0 1, dist (g x) (g y) ≤ L * dist x y) ∧
      (∀ L : ℝ, 0 ≤ L → ¬ ∃ G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        (∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, dist (G x) (G y) ≤ L * dist x y) ∧
        EqOn G g (sphere 0 1)) := by
  intro φ g
  have hφ_cont : Continuous φ := Continuous.if
    (fun t ht ↦ by
      rw [show ({x : ℝ | 0 ≤ x} : Set ℝ) = Ici 0 from rfl, frontier_Ici, mem_singleton_iff] at ht
      simp [ht])
    Real.continuous_sqrt (Real.continuous_sqrt.comp continuous_neg).neg
  have hg_cont : Continuous g := by
    rw [show g = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun x ↦ ![φ (x 0), x 1] from rfl]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact hφ_cont.comp (PiLp.continuous_apply 2 _ 0)
    · exact PiLp.continuous_apply 2 _ 1
  have hφ_left : ∀ t : ℝ, φ t * |φ t| = t := fun t ↦ by
    by_cases ht : 0 ≤ t
    · simp only [φ, ht, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg t)]; exact Real.mul_self_sqrt ht
    · have hneg : 0 ≤ -t := by linarith
      simp only [φ, ht, ↓reduceIte, abs_neg, abs_of_nonneg (Real.sqrt_nonneg (-t))]
      rw [neg_mul, Real.mul_self_sqrt hneg, neg_neg]
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    have h0 : φ (x 0) = φ (y 0) := by
      simpa [g] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy
    have h1 : x 1 = y 1 := by
      simpa [g] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy
    ext i; fin_cases i <;> dsimp
    · rw [← hφ_left (x 0), ← hφ_left (y 0), h0]
    · exact h1
  have hnot_lip : ∀ L : ℝ, 0 ≤ L →
      ¬ ∀ x ∈ sphere 0 1, ∀ y ∈ sphere 0 1, dist (g x) (g y) ≤ L * dist x y := by
    intro L hL hlip
    let t : ℝ := 1 / (4 * (L + 1) ^ 2)
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    let x : EuclideanSpace ℝ (Fin 2) := !₂[t, Real.sqrt (1 - t ^ 2)]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    have hx_sph : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      mem_unit_sphere_of_sq (by rw [Real.sq_sqrt (by nlinarith)]; ring)
    have hy_sph : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := mem_unit_sphere_of_sq (by norm_num)
    have hdist_xy : dist x y ≤ Real.sqrt 2 * t := by
      refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
      rw [dist_eq_norm, norm_sq_eq_coords, mul_pow, Real.sq_sqrt zero_le_two]
      simp only [x, y, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have hs_nonneg : 0 ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_nonneg _
      have hs_le : Real.sqrt (1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
      have hprod : (1 - Real.sqrt (1 - t ^ 2)) * (1 + Real.sqrt (1 - t ^ 2)) = t ^ 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith)]
      have h1 : 1 - Real.sqrt (1 - t ^ 2) ≤ t := by nlinarith
      nlinarith [sq_nonneg (t - (1 - Real.sqrt (1 - t ^ 2)))]
    have hL1 : L + 1 ≠ 0 := by linarith
    have hdist_g : 1 / (2 * (L + 1)) ≤ dist (g x) (g y) := by
      have hsq : |g x 0 - g y 0| ^ 2 ≤ dist (g x) (g y) ^ 2 := by
        rw [dist_eq_norm, norm_sq_eq_coords, sq_abs]
        simp only [PiLp.sub_apply]
        nlinarith [sq_nonneg (g x 1 - g y 1)]
      have hcoord := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp hsq
      have hgx0 : g x 0 = 1 / (2 * (L + 1)) := by
        have ht0 : 0 ≤ t := ht_pos.le
        have ht_eq : t = (1 / (2 * (L + 1))) ^ 2 := by simp only [t]; field_simp [hL1]; ring
        simp only [g, x, Matrix.cons_val_zero, φ, ht0, ↓reduceIte]
        rw [ht_eq, Real.sqrt_sq (by positivity)]
      have hgy0 : g y 0 = 0 := by simp [g, y, φ]
      rwa [hgx0, hgy0, sub_zero, abs_of_pos (by positivity)] at hcoord
    have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hlt1 : Real.sqrt 2 * L < 2 * (L + 1) := by nlinarith
    have hlt : L * dist x y < 1 / (2 * (L + 1)) := by
      calc L * dist x y
          ≤ Real.sqrt 2 * L * t := by nlinarith [mul_le_mul_of_nonneg_left hdist_xy hL]
        _ < (2 * (L + 1)) * t := mul_lt_mul_of_pos_right hlt1 ht_pos
        _ = 1 / (2 * (L + 1)) := by simp only [t]; field_simp [hL1]; norm_num
    linarith [hlip x hx_sph y hy_sph]
  refine ⟨hg_cont.continuousOn, hg_inj.injOn, hnot_lip, fun L hL ⟨G, hG_lip, hG_eq⟩ ↦ ?_⟩
  exact hnot_lip L hL fun x hx y hy ↦ by
    rw [← hG_eq hx, ← hG_eq hy]
    exact hG_lip x (sphere_subset_closedBall hx) y (sphere_subset_closedBall hy)
attribute [-instance] CommCStarAlgebra.toNormedCommRing in
/-- **Jordan domain homeomorphism for continuous injective disk maps**
(`lem:pbl-kovalev-disk-jordan-homeomorph`): if `0 < r` and `F : ℝ² → ℝ²` is continuous and
injective on `closedBall c r`, and `ι := Complex.orthonormalBasisOneI.repr.symm : ℝ² ≃ₗᵢ[ℝ] ℂ`,
then `K := ι '' (F '' sphere c r)` is a Jordan curve in `ℂ` bounding the nonempty bounded open
Jordan domain `Ω := TauCeti.filledHull K \ K` with `closure Ω = TauCeti.filledHull K`, `F` maps
`ball c r` onto `ι ⁻¹' Ω` and `closedBall c r` onto `ι ⁻¹' closure Ω`, and `F` restricts to
homeomorphisms `ball c r ≃ₜ (ι ⁻¹' Ω)` and `closedBall c r ≃ₜ (ι ⁻¹' closure Ω)`. -/
theorem disk_jordanDomain_homeomorph_of_continuousOn_injOn
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF_cont : ContinuousOn F (closedBall c r)) (hF_inj : InjOn F (closedBall c r)) :
    let K : Set ℂ := Complex.orthonormalBasisOneI.repr.symm '' (F '' sphere c r)
    let Ω : Set ℂ := TauCeti.filledHull K \ K
    TauCeti.IsJordanCurve K ∧
      Ω.Nonempty ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ closure Ω = TauCeti.filledHull K ∧
      F '' ball c r = Complex.orthonormalBasisOneI.repr.symm ⁻¹' Ω ∧
      F '' closedBall c r = Complex.orthonormalBasisOneI.repr.symm ⁻¹' closure Ω ∧
      ∃ (eOpen : ball c r ≃ₜ (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Ω))
        (eClosed : closedBall c r ≃ₜ
          (Complex.orthonormalBasisOneI.repr.symm ⁻¹' closure Ω)),
        (∀ x : ball c r, (eOpen x : EuclideanSpace ℝ (Fin 2)) = F x) ∧
        (∀ x : closedBall c r, (eClosed x : EuclideanSpace ℝ (Fin 2)) = F x) := by
  intro K Ω
  let eℂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := eℂ.toHomeomorph
  have he_sph : e '' sphere c r = sphere (e c) r := by
    ext z; simp only [mem_image, mem_sphere_iff_norm]
    refine ⟨?_, fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
    · rintro ⟨x, hx, rfl⟩; simpa [e, ← map_sub, eℂ.norm_map] using hx
    · have hsub : e.symm z - c = eℂ.symm (z - eℂ c) := by simp [e, map_sub]
      change ‖e.symm z - c‖ = r
      rw [hsub, eℂ.symm.norm_map]; exact hz
  have hSph_jc : TauCeti.IsJordanCurve (sphere c r) :=
    (TauCeti.isJordanCurve_image_homeomorph_iff e).mp
      (he_sph ▸ TauCeti.isJordanCurve_sphere (e c) hr)
  have hK_jc : TauCeti.IsJordanCurve K :=
    (hSph_jc.image (hF_cont.mono sphere_subset_closedBall)
      (hF_inj.mono sphere_subset_closedBall)).image_homeomorph e
  let W : Set (EuclideanSpace ℝ (Fin 2)) := F '' ball c r
  have hW_open : IsOpen W := isOpen_ball.image_of_continuousOn_of_injOn
    (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin 2))
    (hF_cont.mono ball_subset_closedBall) (hF_inj.mono ball_subset_closedBall) rfl
  have h_cl_cpt : IsCompact (F '' closedBall c r) :=
    (isCompact_closedBall c r).image_of_continuousOn hF_cont
  have hW_cl : closure W = F '' closedBall c r := Subset.antisymm
    (closure_minimal (image_mono ball_subset_closedBall) h_cl_cpt.isClosed)
    (by
      rw [← closure_ball c hr.ne']
      exact ContinuousOn.image_closure (by rwa [closure_ball c hr.ne']))
  have hW_fr : frontier W = F '' sphere c r := by
    rw [frontier, hW_open.interior_eq, hW_cl]; ext y
    simp only [Set.mem_sdiff, mem_image]
    refine ⟨fun ⟨⟨x, hx, hFx⟩, hy⟩ ↦
      ⟨x, mem_sphere.mpr (le_antisymm (mem_closedBall.mp hx)
        (not_lt.mp fun h ↦ hy ⟨x, mem_ball.mpr h, hFx⟩)), hFx⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, sphere_subset_closedBall hx, rfl⟩, fun ⟨z, hz, hFz⟩ ↦ ?_⟩
    have hzx : z = x := hF_inj (ball_subset_closedBall hz) (sphere_subset_closedBall hx) hFz
    subst hzx; exact absurd (mem_ball.mp hz) (not_lt.mpr (mem_sphere.mp hx).ge)
  have heW_bdd : Bornology.IsBounded (e '' W) :=
    (h_cl_cpt.image e.continuous).isBounded.subset (image_mono (image_mono ball_subset_closedBall))
  have hfr_eW : frontier (e '' W) = K := by rw [← e.image_frontier, hW_fr]; rfl
  have heW_eq : e '' W = Ω := (hfr_eW ▸ hK_jc).eq_filledHull_sdiff_of_isOpen_of_isBounded
    (e.isOpen_image.mpr hW_open) heW_bdd |>.trans (by rw [hfr_eW])
  have hW_eq : F '' ball c r = eℂ ⁻¹' Ω := by
    rw [← heW_eq]; exact (e.preimage_image W).symm
  have hCl_eq : F '' closedBall c r = eℂ ⁻¹' closure Ω := by
    rw [hK_jc.closure_filledHull_sdiff]
    have hball_sph : closedBall c r = ball c r ∪ sphere c r := by
      ext x; simp only [mem_union, mem_closedBall, mem_ball, mem_sphere, le_iff_lt_or_eq]
    rw [hball_sph, image_union, hW_eq, ← sdiff_union_of_subset TauCeti.subset_filledHull,
      preimage_union]
    congr 1
    exact (e.preimage_image (F '' sphere c r)).symm
  have : CompactSpace (closedBall c r) := isCompact_iff_compactSpace.mp (isCompact_closedBall c r)
  let fCl : closedBall c r → (eℂ ⁻¹' closure Ω) := fun x ↦
    ⟨F x.val, hCl_eq ▸ mem_image_of_mem F x.property⟩
  have hfCl_bij : Bijective fCl := ⟨fun x y hxy ↦ Subtype.ext
    (hF_inj x.property y.property (congrArg Subtype.val hxy)), fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx, rfl⟩ := hCl_eq ▸ hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  let eClosed : closedBall c r ≃ₜ (eℂ ⁻¹' closure Ω) :=
    (hF_cont.domRestrict.codRestrict _).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective fCl hfCl_bij)
  have heCl_mem : ∀ y : eℂ ⁻¹' Ω,
      (eClosed.symm ⟨y.val, subset_closure y.property⟩).val ∈ ball c r := fun y ↦ by
    have hy' : y.val ∈ F '' ball c r := hW_eq.symm ▸ y.property
    obtain ⟨x, hx_ball, hFx⟩ := hy'
    have hsymm : eClosed.symm ⟨y.val, subset_closure y.property⟩ =
        ⟨x, ball_subset_closedBall hx_ball⟩ :=
      eClosed.symm_apply_eq.mpr (Subtype.ext hFx.symm)
    rwa [hsymm]
  let incl : (eℂ ⁻¹' Ω) → (eℂ ⁻¹' closure Ω) := fun y ↦ ⟨y.val, subset_closure y.property⟩
  let eOpen : ball c r ≃ₜ (eℂ ⁻¹' Ω) :=
    { toFun := fun x ↦ ⟨F x.val, hW_eq ▸ mem_image_of_mem F x.property⟩
      invFun := fun y ↦ ⟨(eClosed.symm (incl y)).val, heCl_mem y⟩
      left_inv := fun x ↦ by
        let z : eℂ ⁻¹' closure Ω :=
          ⟨F x.val, hCl_eq ▸ mem_image_of_mem F (ball_subset_closedBall x.property)⟩
        exact Subtype.ext <| hF_inj (eClosed.symm z).property (ball_subset_closedBall x.property)
          (congrArg Subtype.val (eClosed.apply_symm_apply z))
      right_inv := fun y ↦
        let h : (eClosed (eClosed.symm (incl y))).val = y.val :=
          congrArg Subtype.val (eClosed.apply_symm_apply (incl y))
        Subtype.ext h
      continuous_toFun := (hF_cont.mono ball_subset_closedBall).domRestrict.codRestrict _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtypeVal.comp (eClosed.symm.continuous.comp
          (continuous_subtypeVal.subtype_mk _))) heCl_mem }
  have hΩ_open : IsOpen Ω := by
    change IsOpen (TauCeti.filledHull K \ K)
    rw [← hK_jc.interior_filledHull]
    exact isOpen_interior
  exact ⟨hK_jc, hK_jc.nonempty_filledHull_sdiff, hΩ_open,
    (TauCeti.isBounded_filledHull.mpr hK_jc.isCompact.isBounded).subset sdiff_subset,
    hK_jc.closure_filledHull_sdiff, hW_eq, hCl_eq, eOpen, eClosed, fun _ ↦ rfl, fun _ ↦ rfl⟩

end PureZFCInfrastructure

/-! ### 2. Kovalev's Planar Extension Pillars -/

/-- **Kovalev's optimal circle-to-disk bi-Lipschitz extension theorem**
(Kovalev 2019, *Bull. Lond. Math. Soc.* 51(4), 622–632, Theorem 1.1;
`thm:pbl-kovalev-circle`). Let `1 ≤ L` and let `f : ℝ² → ℝ²` be symmetrically
`L`-bi-Lipschitz on the unit circle `sphere 0 1`. Then there exists a map `F : ℝ² → ℝ²`
that is symmetrically `(2 * 10 ^ 14 * L)`-bi-Lipschitz on the closed unit disk `closedBall 0 1`
and agrees with `f` on `sphere 0 1`. -/
megatheorem exists_kovalev_circle_extension {L : ℝ} (hL : 1 ≤ L)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f (sphere 0 1)) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 14 * L) F (closedBall 0 1) ∧
      EqOn F f (sphere 0 1)

/-- **Kovalev's line-to-plane bi-Lipschitz extension theorem**
(Kovalev 2012, *Conform. Geom. Dyn.* 16(7), 124–131, Theorem 1.2;
`thm:pbl-kovalev-line`). Let `1 ≤ L` and let `ξ : ℝ → ℝ²` be a symmetrically `L`-bi-Lipschitz
map. Then there exists a bijective, globally symmetrically `(2000 * L)`-bi-Lipschitz map
`Δ : ℝ² → ℝ²` satisfying `Δ !₂[t, 0] = ξ t` for every `t : ℝ`. -/
theorem exists_kovalev_line_extension {L : ℝ} (hL : 1 ≤ L)
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : SymmBiLipschitzWith L ξ) :
    ∃ Δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Bijective Δ ∧ SymmBiLipschitzWith (2000 * L) Δ ∧ ∀ t : ℝ, Δ !₂[t, 0] = ξ t :=
  KovalevLine.exists_kovalev_line_extension_core hL hξ

/-- **Kovalev's optimal extension theorem for planar Lipschitz embeddings**
(Kovalev 2019, *Bull. Lond. Math. Soc.* 51(4), 622–632; `thm:pbl-kovalev-circle-lipschitz`):
there exists a universal constant `C > 0` such that for every `0 ≤ L` and every map `f : ℝ² → ℝ²`
that is injective and `L`-Lipschitz on `sphere 0 1`, there exists a map `F : ℝ² → ℝ²` that is
injective and `(C * L)`-Lipschitz on `closedBall 0 1` and satisfies `EqOn F f (sphere 0 1)`. -/
megatheorem exists_kovalev_circle_lipschitz_extension :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℝ}, 0 ≤ L →
        ∀ {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
          InjOn f (sphere 0 1) →
          (∀ x ∈ sphere 0 1, ∀ y ∈ sphere 0 1, dist (f x) (f y) ≤ L * dist x y) →
          ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
            InjOn F (closedBall 0 1) ∧
            (∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, dist (F x) (F y) ≤ C * L * dist x y) ∧
            EqOn F f (sphere 0 1)

/-! ### 3. Standard Corollaries: Disks, Jordan Domains, Unit Square, Quadrilaterals, and
Straightening -/

section Corollaries

private lemma sphere_rescale_mem {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    c + r • u ∈ sphere c r := by
  rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
    mem_sphere_zero_iff_norm.mp hu, mul_one]

private lemma inv_smul_sub_mem_closedBall {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedBall c r) :
    r⁻¹ • (x - c) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  exact (inv_mul_le_one₀ hr).mpr (mem_closedBall_iff_norm.mp hx)

private lemma inv_smul_sub_mem_sphere {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sphere c r) :
    r⁻¹ • (x - c) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    mem_sphere_iff_norm.mp hx, inv_mul_cancel₀ hr.ne']

private lemma rescale_dist_le_sphere {c : EuclideanSpace ℝ (Fin 2)} {r L : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ x ∈ sphere c r, ∀ y ∈ sphere c r, dist (f x) (f y) ≤ L * dist x y)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ sphere 0 1) (hv : v ∈ sphere 0 1) :
    dist (r⁻¹ • (f (c + r • u) - c)) (r⁻¹ • (f (c + r • v) - c)) ≤ L * dist u v := by
  rw [dist_eq_norm, dist_eq_norm,
    show r⁻¹ • (f (c + r • u) - c) - r⁻¹ • (f (c + r • v) - c) =
      r⁻¹ • (f (c + r • u) - f (c + r • v)) by simp only [← smul_sub, sub_sub_sub_cancel_right],
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have hle := hf (c + r • u) (sphere_rescale_mem hr hu) (c + r • v) (sphere_rescale_mem hr hv)
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hr.le] at hle
  calc r⁻¹ * ‖f (c + r • u) - f (c + r • v)‖ ≤ r⁻¹ * (L * (r * ‖u - v‖)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr.le)
    _ = L * ‖u - v‖ := by field_simp [hr.ne']

private lemma rescale_dist_le_closedBall {c : EuclideanSpace ℝ (Fin 2)} {r M : ℝ} (hr : 0 < r)
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hG : ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, dist (G x) (G y) ≤ M * dist x y)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    dist (c + r • G (r⁻¹ • (x - c))) (c + r • G (r⁻¹ • (y - c))) ≤ M * dist x y := by
  rw [dist_eq_norm, dist_eq_norm,
    show (c + r • G (r⁻¹ • (x - c))) - (c + r • G (r⁻¹ • (y - c))) =
      r • (G (r⁻¹ • (x - c)) - G (r⁻¹ • (y - c))) by
        simp only [add_sub_add_left_eq_sub, ← smul_sub],
    norm_smul, Real.norm_of_nonneg hr.le]
  have hle := hG _ (inv_smul_sub_mem_closedBall hr hx) _ (inv_smul_sub_mem_closedBall hr hy)
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hle
  calc r * ‖G (r⁻¹ • (x - c)) - G (r⁻¹ • (y - c))‖ ≤ r * (M * (r⁻¹ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hle hr.le
    _ = M * ‖x - y‖ := by field_simp [hr.ne']

/-- **Rescaled circle-to-disk bi-Lipschitz extension** (`cor:pbl-kovalev-square-and-domains(i)`):
for every center `c ∈ ℝ²`, radius `0 < r`, and map `f : ℝ² → ℝ²` that is symmetrically
`L`-bi-Lipschitz on `sphere c r`, there exists `F : ℝ² → ℝ²` agreeing with `f` on `sphere c r`
that is symmetrically `(2 * 10 ^ 14 * L)`-bi-Lipschitz on `closedBall c r`. -/
@[megatheorem_corollary]
theorem exists_kovalev_disk_extension {c : EuclideanSpace ℝ (Fin 2)} {r L : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f (sphere c r)) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 14 * L) F (closedBall c r) ∧
      EqOn F f (sphere c r) := by
  obtain ⟨hp, hq, hne, _⟩ := unit_antipodal_x_props
  have hL : 1 ≤ L := hf.one_le_of_dist_pos (sphere_rescale_mem hr hp) (sphere_rescale_mem hr hq)
    (dist_pos.mpr fun h ↦ hne (smul_right_injective _ hr.ne' (add_left_cancel h)))
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ r⁻¹ • (f (c + r • u) - c)
  have hg : SymmBiLipschitzOnWith L g (sphere 0 1) := by
    rw [symmBiLipschitzOnWith_iff_norm]
    refine ⟨hf.pos, fun u hu v hv ↦ ?_⟩
    obtain ⟨hlow, hup⟩ := (symmBiLipschitzOnWith_iff_norm.mp hf).right
      (sphere_rescale_mem hr hu) (sphere_rescale_mem hr hv)
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le] at hlow hup
    rw [show g u - g v = r⁻¹ • (f (c + r • u) - f (c + r • v)) by
        simp only [g, ← smul_sub, sub_sub_sub_cancel_right],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact ⟨by calc L⁻¹ * ‖u - v‖ = r⁻¹ * (L⁻¹ * (r * ‖u - v‖)) := by field_simp [hr.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hr.le),
      (mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hr.le)).trans_eq (by field_simp [hr.ne'])⟩
  obtain ⟨G, hG_bi, hG_eq⟩ := exists_kovalev_circle_extension hL hg
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ c + r • G (r⁻¹ • (x - c))
  refine ⟨F, ?_, fun x hx ↦ ?_⟩
  · rw [symmBiLipschitzOnWith_iff_norm]
    refine ⟨hG_bi.pos, fun x hx y hy ↦ ?_⟩
    obtain ⟨hlow, hup⟩ := (symmBiLipschitzOnWith_iff_norm.mp hG_bi).right
      (inv_smul_sub_mem_closedBall hr hx) (inv_smul_sub_mem_closedBall hr hy)
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hlow hup
    rw [show F x - F y = r • (G (r⁻¹ • (x - c)) - G (r⁻¹ • (y - c))) by
        simp only [F, add_sub_add_left_eq_sub, ← smul_sub],
      norm_smul, Real.norm_of_nonneg hr.le]
    exact ⟨by calc (2 * 10 ^ 14 * L)⁻¹ * ‖x - y‖
          = r * ((2 * 10 ^ 14 * L)⁻¹ * (r⁻¹ * ‖x - y‖)) := by field_simp [hr.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow hr.le,
      (mul_le_mul_of_nonneg_left hup hr.le).trans_eq (by field_simp [hr.ne'])⟩
  · simp only [F, hG_eq (inv_smul_sub_mem_sphere hr hx), g, smul_smul, mul_inv_cancel₀ hr.ne',
      one_smul, add_sub_cancel]

/-- **Sharp unit-square boundary bi-Lipschitz extension**
(`cor:pbl-kovalev-square-and-domains(ii)`): every map `f : ℝ² → ℝ²` that is symmetrically
`L`-bi-Lipschitz on `frontier unitSquare` extends to a map `F : ℝ² → ℝ²` agreeing with `f` on
`frontier unitSquare` that is symmetrically `(2 * 10 ^ 14 * (2 * (1 + √2)) ^ 2 * L)`-bi-Lipschitz
on `unitSquare`. -/
@[megatheorem_corollary]
theorem exists_kovalev_unitSquare_extension_sharp {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f (frontier unitSquare)) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 14 * (2 * (1 + Real.sqrt 2)) ^ 2 * L) F unitSquare ∧
      EqOn F f (frontier unitSquare) := by
  let C₀ : ℝ := 2 * (1 + Real.sqrt 2)
  have hfg : SymmBiLipschitzOnWith (C₀ * L) (f ∘ halfDiskToUnitSquare)
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :=
    hf.comp (symmBiLipschitzWith_halfDiskToUnitSquare.symmBiLipschitzOnWith _)
      bijOn_halfDiskToUnitSquare_frontier.mapsTo
  obtain ⟨G, hG_bi, hG_eq⟩ := exists_kovalev_disk_extension (by norm_num : (0 : ℝ) < 1 / 2) hfg
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := G ∘ unitSquareToHalfDisk
  have hmaps_inv : MapsTo unitSquareToHalfDisk unitSquare
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := fun y hy ↦ by
    rwa [← halfDiskToUnitSquare_mem_unitSquare_iff, halfDiskToUnitSquare_unitSquareToHalfDisk]
  have hF_bi : SymmBiLipschitzOnWith (C₀ * (2 * 10 ^ 14 * (C₀ * L))) F unitSquare :=
    hG_bi.comp (symmBiLipschitzWith_unitSquareToHalfDisk.symmBiLipschitzOnWith _) hmaps_inv
  have hconst_eq : C₀ * (2 * 10 ^ 14 * (C₀ * L)) = 2 * 10 ^ 14 * C₀ ^ 2 * L := by ring
  rw [hconst_eq] at hF_bi
  refine ⟨F, hF_bi, fun y hy ↦ ?_⟩
  have hu : unitSquareToHalfDisk y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    rwa [← halfDiskToUnitSquare_mem_frontier_iff, halfDiskToUnitSquare_unitSquareToHalfDisk]
  change G (unitSquareToHalfDisk y) = f y
  rw [hG_eq hu, Function.comp_apply, halfDiskToUnitSquare_unitSquareToHalfDisk]

private lemma square_const_sq_le_twentyFive : (2 * (1 + Real.sqrt 2)) ^ 2 ≤ 25 := by
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt zero_le_two]; norm_num) (by positivity)
  have h5 : 2 * (1 + Real.sqrt 2) ≤ 5 := by linarith
  exact (pow_le_pow_left₀ (by positivity) h5 2).trans_eq (by norm_num)

private lemma kovalev_square_const_le_five :
    2 * (10 : ℝ) ^ 14 * (2 * (1 + Real.sqrt 2)) ^ 2 ≤ 5 * 10 ^ 15 := by
  nlinarith [square_const_sq_le_twentyFive]

/-- **Unit-square boundary bi-Lipschitz extension with constant `5 * 10 ^ 15 * L`**
(`cor:pbl-kovalev-square-and-domains(ii)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_unitSquare_extension_five {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f (frontier unitSquare)) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (5 * 10 ^ 15 * L) F unitSquare ∧
      EqOn F f (frontier unitSquare) := by
  obtain ⟨F, hF_bi, hF_eq⟩ := exists_kovalev_unitSquare_extension_sharp hf
  exact ⟨F, hF_bi.mono Subset.rfl
    (mul_le_mul_of_nonneg_right kovalev_square_const_le_five hf.pos.le), hF_eq⟩

/-- **Unit-square boundary bi-Lipschitz extension with constant `2 * 10 ^ 16 * L`**
(`cor:pbl-kovalev-square-and-domains(ii)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_unitSquare_extension {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f (frontier unitSquare)) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 16 * L) F unitSquare ∧
      EqOn F f (frontier unitSquare) := by
  obtain ⟨F, hF_bi, hF_eq⟩ := exists_kovalev_unitSquare_extension_five hf
  exact ⟨F, hF_bi.mono Subset.rfl (by nlinarith [hf.pos]), hF_eq⟩

private lemma deformedSquare_rightInv {K : ℝ}
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : SymmBiLipschitzOnWith K T unitSquare) :
    ∃ Tinv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ x ∈ unitSquare, Tinv (T x) = x) ∧
      MapsTo Tinv (T '' unitSquare) unitSquare ∧
      RightInvOn Tinv T (T '' unitSquare) ∧
      SymmBiLipschitzOnWith K Tinv (T '' unitSquare) := by
  classical
  let Tinv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ if hy : y ∈ T '' unitSquare then hy.choose else 0
  have hspec : ∀ y ∈ T '' unitSquare, Tinv y ∈ unitSquare ∧ T (Tinv y) = y := fun y hy ↦ by
    simp only [Tinv, hy, ↓reduceDIte]
    exact hy.choose_spec
  have hmaps : MapsTo Tinv (T '' unitSquare) unitSquare := fun y hy ↦ (hspec y hy).left
  have hright : RightInvOn Tinv T (T '' unitSquare) := fun y hy ↦ (hspec y hy).right
  refine ⟨Tinv, fun x hx ↦ ?_, hmaps, hright, hT.symm_of_mapsTo_rightInvOn hmaps hright⟩
  have hTx : T x ∈ T '' unitSquare := mem_image_of_mem T hx
  exact hT.injOn (hspec (T x) hTx).left hx (hspec (T x) hTx).right

/-- **Bi-Lipschitz quadrilateral extension with constant `5 * 10 ^ 15 * K ^ 2 * L`**
(`cor:pbl-kovalev-square-and-domains(iii)`): if `T : ℝ² → ℝ²` is symmetrically `K`-bi-Lipschitz on
`unitSquare` and `f : ℝ² → ℝ²` is symmetrically `L`-bi-Lipschitz on `frontier (T '' unitSquare)`,
then `f` extends to a map `F : ℝ² → ℝ²` that is symmetrically
`(5 * 10 ^ 15 * K ^ 2 * L)`-bi-Lipschitz on `T '' unitSquare`. -/
@[megatheorem_corollary]
theorem exists_kovalev_deformedSquare_extension_five {K L : ℝ}
    {T f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : SymmBiLipschitzOnWith K T unitSquare)
    (hf : SymmBiLipschitzOnWith L f (frontier (T '' unitSquare))) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (5 * 10 ^ 15 * K ^ 2 * L) F (T '' unitSquare) ∧
      EqOn F f (frontier (T '' unitSquare)) := by
  have hfr_eq : frontier (T '' unitSquare) = T '' frontier unitSquare :=
    frontier_image_unitSquare_of_symmBiLipschitzOnWith hT
  have hg_bi : SymmBiLipschitzOnWith (K * L) (f ∘ T) (frontier unitSquare) :=
    hf.comp (hT.mono isClosed_unitSquare.frontier_subset le_rfl)
      (by rw [hfr_eq]; exact mapsTo_image T (frontier unitSquare))
  obtain ⟨G, hG_bi, hG_eq⟩ := exists_kovalev_unitSquare_extension_five hg_bi
  obtain ⟨Tinv, hTinv_left, hTinv_maps, -, hTinv_bi⟩ := deformedSquare_rightInv hT
  refine ⟨G ∘ Tinv, ?_, ?_⟩
  · have hconst_eq : K * (5 * 10 ^ 15 * (K * L)) = 5 * 10 ^ 15 * K ^ 2 * L := by ring
    simpa [hconst_eq] using hG_bi.comp hTinv_bi hTinv_maps
  · intro y hy
    rw [hfr_eq] at hy
    obtain ⟨x, hx_fr, rfl⟩ := hy
    have hx_sq : x ∈ unitSquare := isClosed_unitSquare.closure_eq ▸ hx_fr.left
    change G (Tinv (T x)) = f (T x)
    rw [hTinv_left x hx_sq, hG_eq hx_fr, Function.comp_apply]

/-- **Bi-Lipschitz quadrilateral extension with constant `2 * 10 ^ 16 * K ^ 2 * L`**
(`cor:pbl-kovalev-square-and-domains(iii)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_deformedSquare_extension {K L : ℝ}
    {T f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : SymmBiLipschitzOnWith K T unitSquare)
    (hf : SymmBiLipschitzOnWith L f (frontier (T '' unitSquare))) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 16 * K ^ 2 * L) F (T '' unitSquare) ∧
      EqOn F f (frontier (T '' unitSquare)) := by
  obtain ⟨F, hF_bi, hF_eq⟩ := exists_kovalev_deformedSquare_extension_five hT hf
  have hpos : 0 < K ^ 2 * L := mul_pos (sq_pos_of_pos hT.pos) hf.pos
  exact ⟨F, hF_bi.mono Subset.rfl (by nlinarith), hF_eq⟩

private lemma eq_halfPlanes_or_swapped {U_minus U_plus : Set (EuclideanSpace ℝ (Fin 2))}
    (h_minus_conn : IsConnected U_minus) (h_plus_conn : IsConnected U_plus)
    (h_union : U_minus ∪ U_plus = planarLowerHalfPlane ∪ planarUpperHalfPlane) :
    (U_minus = planarLowerHalfPlane ∧ U_plus = planarUpperHalfPlane) ∨
      (U_minus = planarUpperHalfPlane ∧ U_plus = planarLowerHalfPlane) := by
  have hdisj := disjoint_planarLowerHalfPlane_planarUpperHalfPlane
  have hsub : ∀ {U}, IsConnected U → U ⊆ planarLowerHalfPlane ∪ planarUpperHalfPlane →
      U ⊆ planarLowerHalfPlane ∨ U ⊆ planarUpperHalfPlane := fun hU ↦
    hU.isPreconnected.subset_or_subset isOpen_planarLowerHalfPlane isOpen_planarUpperHalfPlane hdisj
  have heq : ∀ {A B L R : Set (EuclideanSpace ℝ (Fin 2))}, A ∪ B = L ∪ R → Disjoint L R →
      A ⊆ L → B ⊆ R → A = L ∧ B = R := fun hU hd hA hB ↦
    ⟨Subset.antisymm hA fun p hp ↦ (hU.symm.subset (mem_union_left _ hp)).resolve_right
        fun h ↦ disjoint_left.mp hd hp (hB h),
      Subset.antisymm hB fun p hp ↦ (hU.symm.subset (mem_union_right _ hp)).resolve_left
        fun h ↦ disjoint_left.mp hd (hA h) hp⟩
  rcases hsub h_minus_conn (subset_union_left.trans_eq h_union) with hm | hm <;>
    rcases hsub h_plus_conn (subset_union_right.trans_eq h_union) with hp | hp
  · obtain ⟨p, hpU⟩ := nonempty_planarUpperHalfPlane
    exact absurd ((h_union.symm.subset (mem_union_right _ hpU)).elim (hm ·) (hp ·))
      (disjoint_right.mp hdisj hpU)
  · exact Or.inl (heq h_union hdisj hm hp)
  · exact Or.inr (heq (h_union.trans (union_comm _ _)) hdisj.symm hm hp)
  · obtain ⟨p, hpL⟩ := nonempty_planarLowerHalfPlane
    exact absurd ((h_union.symm.subset (mem_union_left _ hpL)).elim (hm ·) (hp ·))
      (disjoint_left.mp hdisj hpL)

/-- **Component-preserving straightening of planar bi-Lipschitz curves**
(`cor:pbl-kovalev-straightening`):
let `ξ : ℝ → ℝ²` be symmetrically `L`-bi-Lipschitz and let `W_minus, W_plus` be the two nonempty
connected subsets partitioning `(range ξ)ᶜ`. Then there exists a homeomorphism `Φ : ℝ² ≃ₜ ℝ²` such
that both `Φ` and `Φ.symm` are symmetrically `(2000 * L)`-bi-Lipschitz, `Φ (ξ t) = !₂[t, 0]` for
all `t : ℝ`, `Φ '' W_minus = planarLowerHalfPlane` (`ℝ × (-∞, 0)`), and
`Φ '' W_plus = planarUpperHalfPlane` (`ℝ × (0, ∞)`). -/
theorem exists_kovalev_straightening {L : ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : SymmBiLipschitzWith L ξ)
    {W_minus W_plus : Set (EuclideanSpace ℝ (Fin 2))}
    (hW_minus_conn : IsConnected W_minus) (hW_plus_conn : IsConnected W_plus)
    (hW_union : W_minus ∪ W_plus = (range ξ)ᶜ) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith (2000 * L) Φ ∧
      SymmBiLipschitzWith (2000 * L) Φ.symm ∧
      (∀ t : ℝ, Φ (ξ t) = !₂[t, 0]) ∧
      Φ '' W_minus = planarLowerHalfPlane ∧
      Φ '' W_plus = planarUpperHalfPlane := by
  have hL : 1 ≤ L := hξ.one_le
  obtain ⟨Δ, -, hΔ_bi, hΔ_line⟩ := exists_kovalev_line_extension hL hξ
  let Ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := hΔ_bi.toHomeomorph.symm
  have hΨ_bi : SymmBiLipschitzWith (2000 * L) Ψ := hΔ_bi.symmBiLipschitzWith_toHomeomorph_symm
  have hΨ_symm_bi : SymmBiLipschitzWith (2000 * L) Ψ.symm := hΔ_bi
  have hΨ_line : ∀ t : ℝ, Ψ (ξ t) = !₂[t, 0] := by
    intro t
    rw [← hΔ_line t]
    exact hΔ_bi.toHomeomorph_symm_apply_apply !₂[t, 0]
  have hΨ_range :
      Ψ '' range ξ = range (fun t : ℝ ↦ (!₂[t, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) := by
    rw [← range_comp]
    exact congrArg range (funext hΨ_line)
  have hU_union : Ψ '' W_minus ∪ Ψ '' W_plus = planarLowerHalfPlane ∪ planarUpperHalfPlane := by
    rw [← image_union, hW_union, Ψ.image_compl, hΨ_range,
      planarLowerHalfPlane_union_planarUpperHalfPlane]
  have h_cases := eq_halfPlanes_or_swapped (hW_minus_conn.image Ψ Ψ.continuous.continuousOn)
    (hW_plus_conn.image Ψ Ψ.continuous.continuousOn) hU_union
  rcases h_cases with ⟨hm, hp⟩ | ⟨hm, hp⟩
  · exact ⟨Ψ, hΨ_bi, hΨ_symm_bi, hΨ_line, hm, hp⟩
  · let Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      Ψ.trans planarReflectYHomeomorph
    have hΦ_bi : SymmBiLipschitzWith (2000 * L) Φ := by
      change SymmBiLipschitzWith (2000 * L) (planarReflectY ∘ Ψ)
      simpa only [mul_one] using isometry_planarReflectY.symmBiLipschitzWith.comp hΨ_bi
    have hΦ_symm_bi : SymmBiLipschitzWith (2000 * L) Φ.symm :=
      Φ.toEquiv.symmBiLipschitzWith_symm hΦ_bi
    refine ⟨Φ, hΦ_bi, hΦ_symm_bi, fun t ↦ ?_, ?_, ?_⟩
    · change planarReflectY (Ψ (ξ t)) = !₂[t, 0]
      rw [hΨ_line t, planarReflectY_line]
    · change (planarReflectY ∘ Ψ) '' W_minus = planarLowerHalfPlane
      rw [image_comp, hm, image_planarReflectY_planarUpperHalfPlane]
    · change (planarReflectY ∘ Ψ) '' W_plus = planarUpperHalfPlane
      rw [image_comp, hp, image_planarReflectY_planarLowerHalfPlane]

private lemma disk_lipschitz_ext_and_homeomorph {C : ℝ} (hC : 0 < C)
    (hExt : ∀ {L : ℝ}, 0 ≤ L →
      ∀ {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}, InjOn f (sphere 0 1) →
        (∀ x ∈ sphere 0 1, ∀ y ∈ sphere 0 1, dist (f x) (f y) ≤ L * dist x y) →
        ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), InjOn F (closedBall 0 1) ∧
          (∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, dist (F x) (F y) ≤ C * L * dist x y) ∧
          EqOn F f (sphere 0 1))
    {c : EuclideanSpace ℝ (Fin 2)} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf_inj : InjOn f (sphere c r))
    (hf_lip : ∀ x ∈ sphere c r, ∀ y ∈ sphere c r, dist (f x) (f y) ≤ L * dist x y) :
    let K : Set ℂ := Complex.orthonormalBasisOneI.repr.symm '' (f '' sphere c r)
    let Ω : Set ℂ := TauCeti.filledHull K \ K
    TauCeti.IsJordanCurve K ∧
      ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), InjOn F (closedBall c r) ∧
        (∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, dist (F x) (F y) ≤ C * L * dist x y) ∧
        EqOn F f (sphere c r) ∧ F '' ball c r = Complex.orthonormalBasisOneI.repr.symm ⁻¹' Ω ∧
        F '' closedBall c r = Complex.orthonormalBasisOneI.repr.symm ⁻¹' closure Ω ∧
        ∃ (eOpen : ball c r ≃ₜ (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Ω))
          (eClosed : closedBall c r ≃ₜ
            (Complex.orthonormalBasisOneI.repr.symm ⁻¹' closure Ω)),
          (∀ x : ball c r, (eOpen x : EuclideanSpace ℝ (Fin 2)) = F x) ∧
          (∀ x : closedBall c r, (eClosed x : EuclideanSpace ℝ (Fin 2)) = F x) := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ r⁻¹ • (f (c + r • u) - c)
  have hg_inj : InjOn g (sphere 0 1) := fun u hu v hv huv ↦ by
    have hfv : f (c + r • u) = f (c + r • v) := by
      simpa [g, smul_smul, mul_inv_cancel₀ hr.ne'] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ c + r • w) huv
    simpa [hr.ne'] using hf_inj (sphere_rescale_mem hr hu) (sphere_rescale_mem hr hv) hfv
  obtain ⟨G, hG_inj, hG_lip, hG_eq⟩ :=
    hExt hL hg_inj fun u hu v hv ↦ rescale_dist_le_sphere hr hf_lip hu hv
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ c + r • G (r⁻¹ • (x - c))
  have hF_inj : InjOn F (closedBall c r) := fun x hx y hy hxy ↦ by
    have hsub := hG_inj (inv_smul_sub_mem_closedBall hr hx) (inv_smul_sub_mem_closedBall hr hy)
      (by simpa [F, hr.ne'] using hxy)
    simpa [hr.ne'] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ c + r • w) hsub
  have hF_lip : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r,
      dist (F x) (F y) ≤ C * L * dist x y :=
    fun x hx y hy ↦ rescale_dist_le_closedBall hr hG_lip hx hy
  have hF_eq : EqOn F f (sphere c r) := fun x hx ↦ by
    simp [F, hG_eq (inv_smul_sub_mem_sphere hr hx), g, smul_smul, mul_inv_cancel₀ hr.ne']
  have hJD := disk_jordanDomain_homeomorph_of_continuousOn_injOn hr
    (lipschitzOnWith_of_dist_le (by positivity) hF_lip).continuousOn hF_inj
  rw [hF_eq.image_eq] at hJD
  obtain ⟨hK_jc, -, -, -, -, hW_eq, hCl_eq, eOpen, eClosed, heOpen, heClosed⟩ := hJD
  exact ⟨hK_jc, F, hF_inj, hF_lip, hF_eq, hW_eq, hCl_eq, eOpen, eClosed, heOpen, heClosed⟩
attribute [-instance] CommCStarAlgebra.toNormedCommRing in
/-- **Circle-to-disk injective Lipschitz extension with Jordan domain homeomorphism**
(`cor:pbl-kovalev-circle-lipschitz-homeomorph(i)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_circle_lipschitz_homeomorph :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℝ}, 0 ≤ L → ∀ {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
        InjOn f (sphere 0 1) →
        (∀ x ∈ sphere 0 1, ∀ y ∈ sphere 0 1, dist (f x) (f y) ≤ L * dist x y) →
        let K : Set ℂ := Complex.orthonormalBasisOneI.repr.symm '' (f '' sphere 0 1)
        let Ω : Set ℂ := TauCeti.filledHull K \ K
        TauCeti.IsJordanCurve K ∧
          ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), InjOn F (closedBall 0 1) ∧
            (∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, dist (F x) (F y) ≤ C * L * dist x y) ∧
            EqOn F f (sphere 0 1) ∧ F '' ball 0 1 = Complex.orthonormalBasisOneI.repr.symm ⁻¹' Ω ∧
            F '' closedBall 0 1 = Complex.orthonormalBasisOneI.repr.symm ⁻¹' closure Ω ∧
            ∃ (eOpen : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
                (Complex.orthonormalBasisOneI.repr.symm ⁻¹' Ω))
              (eClosed : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
                (Complex.orthonormalBasisOneI.repr.symm ⁻¹' closure Ω)),
              (∀ x : ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
                (eOpen x : EuclideanSpace ℝ (Fin 2)) = F x) ∧
              (∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
                (eClosed x : EuclideanSpace ℝ (Fin 2)) = F x) := by
  obtain ⟨C, hC, hExt⟩ := exists_kovalev_circle_lipschitz_extension
  exact ⟨C, hC, fun {L} hL {f} hf_inj hf_lip ↦
    disk_lipschitz_ext_and_homeomorph hC (fun {L'} ↦ hExt) one_pos hL hf_inj hf_lip⟩
attribute [-instance] CommCStarAlgebra.toNormedCommRing in
/-- **Intrinsic subtype circle-to-disk injective Lipschitz extension and Jordan homeomorphism**
(`cor:pbl-kovalev-circle-lipschitz-homeomorph(ii)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_circle_lipschitz_subtype_homeomorph :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℝ}, 0 ≤ L →
        ∀ (f₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)),
          Function.Injective f₀ →
          (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, dist (f₀ x) (f₀ y) ≤ L * dist x y) →
          let K : Set ℂ := Complex.orthonormalBasisOneI.repr.symm '' range f₀
          let Ω : Set ℂ := TauCeti.filledHull K \ K
          TauCeti.IsJordanCurve K ∧
            ∃ F₀ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2),
              Function.Injective F₀ ∧
              (∀ x y : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
                dist (F₀ x) (F₀ y) ≤ C * L * dist x y) ∧
              (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
                F₀ ⟨x.val, sphere_subset_closedBall x.property⟩ = f₀ x) ∧
              ∃ eClosed : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
                (Complex.orthonormalBasisOneI.repr.symm ⁻¹' closure Ω),
                ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
                  (eClosed x : EuclideanSpace ℝ (Fin 2)) = F₀ x := by
  classical
  obtain ⟨C, hC, hCirc⟩ := exists_kovalev_circle_lipschitz_homeomorph
  refine ⟨C, hC, fun {L} hL f₀ hf₀_inj hf₀_lip ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 then f₀ ⟨x, hx⟩ else 0
  have hImg : f '' sphere 0 1 = range f₀ := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, by simp only [f, hx, ↓reduceDIte]⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, by simp only [f, hx, ↓reduceDIte]⟩
  have hf_inj : InjOn f (sphere 0 1) := fun x hx y hy hxy ↦ by
    simp only [f, hx, hy, ↓reduceDIte] at hxy; exact congrArg Subtype.val (hf₀_inj hxy)
  have hf_lip : ∀ x ∈ sphere 0 1, ∀ y ∈ sphere 0 1, dist (f x) (f y) ≤ L * dist x y :=
    fun x hx y hy ↦ by simp only [f, hx, hy, ↓reduceDIte]; exact hf₀_lip ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨hK_jc, F, hF_inj, hF_lip, hF_eq, -, -, -, eClosed, -, heClosed⟩ :=
    hCirc hL hf_inj hf_lip
  rw [hImg] at hK_jc
  exact ⟨hK_jc, fun x ↦ F x.val, fun x y hxy ↦ Subtype.ext (hF_inj x.property y.property hxy),
    fun x y ↦ hF_lip x.val x.property y.val y.property,
    fun x ↦ by simpa [f, x.property] using hF_eq x.property,
    eClosed.trans (Homeomorph.setCongr (by rw [hImg])), fun x ↦ heClosed x⟩
attribute [-instance] CommCStarAlgebra.toNormedCommRing in
/-- **Arbitrary-circle to closed-disk injective Lipschitz extension with Jordan homeomorphism**
(`cor:pbl-kovalev-circle-lipschitz-homeomorph(iii)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_disk_lipschitz_homeomorph :
    ∃ C : ℝ, 0 < C ∧
      ∀ {c : EuclideanSpace ℝ (Fin 2)} {r L : ℝ}, 0 < r → 0 ≤ L →
        ∀ {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}, InjOn f (sphere c r) →
          (∀ x ∈ sphere c r, ∀ y ∈ sphere c r, dist (f x) (f y) ≤ L * dist x y) →
          let K : Set ℂ := Complex.orthonormalBasisOneI.repr.symm '' (f '' sphere c r)
          let Ω : Set ℂ := TauCeti.filledHull K \ K
          TauCeti.IsJordanCurve K ∧
            ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), InjOn F (closedBall c r) ∧
              (∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, dist (F x) (F y) ≤ C * L * dist x y) ∧
              EqOn F f (sphere c r) ∧ ∃ eClosed : closedBall c r ≃ₜ
                (Complex.orthonormalBasisOneI.repr.symm ⁻¹' closure Ω),
                ∀ x : closedBall c r, (eClosed x : EuclideanSpace ℝ (Fin 2)) = F x := by
  obtain ⟨C, hC, hExt⟩ := exists_kovalev_circle_lipschitz_extension
  refine ⟨C, hC, fun {c r L} hr hL {f} hf_inj hf_lip ↦ ?_⟩
  obtain ⟨hK_jc, F, hF_inj, hF_lip, hF_eq, -, -, -, eClosed, -, heClosed⟩ :=
    disk_lipschitz_ext_and_homeomorph hC (fun {L'} ↦ hExt) hr hL hf_inj hf_lip
  exact ⟨hK_jc, F, hF_inj, hF_lip, hF_eq, eClosed, heClosed⟩

/-- **Sharp unit-square injective Lipschitz extension**
(`cor:pbl-kovalev-circle-lipschitz-homeomorph(iv)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_unitSquare_lipschitz_sharp :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℝ}, 0 ≤ L → ∀ {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
        InjOn f (frontier unitSquare) →
        (∀ x ∈ frontier unitSquare, ∀ y ∈ frontier unitSquare, dist (f x) (f y) ≤ L * dist x y) →
        ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), InjOn F unitSquare ∧
          (∀ x ∈ unitSquare, ∀ y ∈ unitSquare,
            dist (F x) (F y) ≤ C * (2 * (1 + Real.sqrt 2)) ^ 2 * L * dist x y) ∧
          EqOn F f (frontier unitSquare) := by
  obtain ⟨C, hC, hDisk⟩ := exists_kovalev_disk_lipschitz_homeomorph
  refine ⟨C, hC, fun {L} hL {f} hf_inj hf_lip ↦ ?_⟩
  let C₀ : ℝ := 2 * (1 + Real.sqrt 2)
  have hC₀_pos : 0 < C₀ := by positivity
  have hfg_inj := hf_inj.comp bijOn_halfDiskToUnitSquare_frontier.injOn
    bijOn_halfDiskToUnitSquare_frontier.mapsTo
  have hfg_lip : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
      ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
      dist ((f ∘ halfDiskToUnitSquare) x) ((f ∘ halfDiskToUnitSquare) y) ≤ (C₀ * L) * dist x y :=
    fun x hx y hy ↦ by
      calc dist (f (halfDiskToUnitSquare x)) (f (halfDiskToUnitSquare y))
          ≤ L * dist (halfDiskToUnitSquare x) (halfDiskToUnitSquare y) := hf_lip _
            (bijOn_halfDiskToUnitSquare_frontier.mapsTo hx) _
            (bijOn_halfDiskToUnitSquare_frontier.mapsTo hy)
        _ ≤ C₀ * L * dist x y := by
            have := mul_le_mul_of_nonneg_left
              (symmBiLipschitzWith_halfDiskToUnitSquare.dist_le_mul x y) hL
            linarith
  obtain ⟨-, G, hG_inj, hG_lip, hG_eq, -, -⟩ :=
    hDisk (by norm_num : (0 : ℝ) < 1 / 2) (mul_nonneg hC₀_pos.le hL) hfg_inj hfg_lip
  have hmaps_inv : MapsTo unitSquareToHalfDisk unitSquare
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := fun y hy ↦ by
    rwa [← halfDiskToUnitSquare_mem_unitSquare_iff, halfDiskToUnitSquare_unitSquareToHalfDisk]
  refine ⟨G ∘ unitSquareToHalfDisk,
    hG_inj.comp symmBiLipschitzWith_unitSquareToHalfDisk.injective.injOn hmaps_inv,
    fun x hx y hy ↦ ?_, fun y hy ↦ ?_⟩
  · calc dist (G (unitSquareToHalfDisk x)) (G (unitSquareToHalfDisk y))
        ≤ C * (C₀ * L) * dist (unitSquareToHalfDisk x) (unitSquareToHalfDisk y) :=
          hG_lip _ (hmaps_inv hx) _ (hmaps_inv hy)
      _ ≤ C * (C₀ * L) * (C₀ * dist x y) :=
          mul_le_mul_of_nonneg_left (symmBiLipschitzWith_unitSquareToHalfDisk.dist_le_mul x y)
            (by positivity)
      _ = C * C₀ ^ 2 * L * dist x y := by ring
  · have hu : unitSquareToHalfDisk y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      rwa [← halfDiskToUnitSquare_mem_frontier_iff, halfDiskToUnitSquare_unitSquareToHalfDisk]
    change G (unitSquareToHalfDisk y) = f y
    rw [hG_eq hu, Function.comp_apply, halfDiskToUnitSquare_unitSquareToHalfDisk]

/-- **Unit-square injective Lipschitz extension with constant `25 * C * L`**
(`cor:pbl-kovalev-circle-lipschitz-homeomorph(iv)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_unitSquare_lipschitz :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℝ}, 0 ≤ L → ∀ {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
        InjOn f (frontier unitSquare) →
        (∀ x ∈ frontier unitSquare, ∀ y ∈ frontier unitSquare, dist (f x) (f y) ≤ L * dist x y) →
        ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), InjOn F unitSquare ∧
          (∀ x ∈ unitSquare, ∀ y ∈ unitSquare, dist (F x) (F y) ≤ 25 * C * L * dist x y) ∧
          EqOn F f (frontier unitSquare) := by
  obtain ⟨C, hC, hSq⟩ := exists_kovalev_unitSquare_lipschitz_sharp
  refine ⟨C, hC, fun {L} hL {f} hf_inj hf_lip ↦ ?_⟩
  obtain ⟨F, hF_inj, hF_lip, hF_eq⟩ := hSq hL hf_inj hf_lip
  refine ⟨F, hF_inj, fun x hx y hy ↦ (hF_lip x hx y hy).trans ?_, hF_eq⟩
  have hsq := mul_le_mul_of_nonneg_right square_const_sq_le_twentyFive
    (mul_nonneg (mul_nonneg hC.le hL) (dist_nonneg (x := x) (y := y)))
  linarith

/-- **Bi-Lipschitz quadrilateral injective Lipschitz extension with constant `25 * C * K ^ 2 * L`**
(`cor:pbl-kovalev-circle-lipschitz-homeomorph(iv)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_deformedSquare_lipschitz :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K L : ℝ}, 0 ≤ L → ∀ {T f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
        SymmBiLipschitzOnWith K T unitSquare → InjOn f (frontier (T '' unitSquare)) →
        (∀ x ∈ frontier (T '' unitSquare), ∀ y ∈ frontier (T '' unitSquare),
          dist (f x) (f y) ≤ L * dist x y) →
        ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), InjOn F (T '' unitSquare) ∧
          (∀ x ∈ T '' unitSquare, ∀ y ∈ T '' unitSquare,
            dist (F x) (F y) ≤ 25 * C * K ^ 2 * L * dist x y) ∧
          EqOn F f (frontier (T '' unitSquare)) := by
  obtain ⟨C, hC, hSq⟩ := exists_kovalev_unitSquare_lipschitz
  refine ⟨C, hC, fun {K L} hL {T f} hT hf_inj hf_lip ↦ ?_⟩
  have hfr_eq : frontier (T '' unitSquare) = T '' frontier unitSquare :=
    frontier_image_unitSquare_of_symmBiLipschitzOnWith hT
  have hT_fr_sub : frontier unitSquare ⊆ unitSquare := isClosed_unitSquare.frontier_subset
  have hfg_inj : InjOn (f ∘ T) (frontier unitSquare) := hf_inj.comp
    (hT.injOn.mono hT_fr_sub) (by rw [hfr_eq]; exact mapsTo_image T (frontier unitSquare))
  have hfg_lip : ∀ x ∈ frontier unitSquare, ∀ y ∈ frontier unitSquare,
      dist ((f ∘ T) x) ((f ∘ T) y) ≤ (K * L) * dist x y := fun x hx y hy ↦ by
    have hfx := hf_lip (T x) (hfr_eq ▸ mem_image_of_mem T hx)
      (T y) (hfr_eq ▸ mem_image_of_mem T hy)
    have hTx := hT.dist_le_mul (hT_fr_sub hx) (hT_fr_sub hy)
    calc dist (f (T x)) (f (T y)) ≤ L * dist (T x) (T y) := hfx
      _ ≤ (K * L) * dist x y := by nlinarith [mul_le_mul_of_nonneg_left hTx hL]
  obtain ⟨G, hG_inj, hG_lip, hG_eq⟩ := hSq (mul_nonneg hT.pos.le hL) hfg_inj hfg_lip
  obtain ⟨Tinv, hTinv_left, hTinv_maps, hTinv_right, hTinv_bi⟩ := deformedSquare_rightInv hT
  refine ⟨G ∘ Tinv, hG_inj.comp hTinv_right.injOn hTinv_maps, fun x hx y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hK : 0 ≤ K := hT.pos.le
    calc dist (G (Tinv x)) (G (Tinv y)) ≤ 25 * C * (K * L) * dist (Tinv x) (Tinv y) :=
          hG_lip _ (hTinv_maps hx) _ (hTinv_maps hy)
      _ ≤ 25 * C * (K * L) * (K * dist x y) :=
          mul_le_mul_of_nonneg_left (hTinv_bi.dist_le_mul hx hy) (by positivity)
      _ = 25 * C * K ^ 2 * L * dist x y := by ring
  · rw [hfr_eq] at hy
    obtain ⟨x, hx_fr, rfl⟩ := hy
    change G (Tinv (T x)) = f (T x)
    rw [hTinv_left x (hT_fr_sub hx_fr), hG_eq hx_fr, Function.comp_apply]

end Corollaries

end PaperLib.EuclideanSpace
