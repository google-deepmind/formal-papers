/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ClosedSpectrum
import PaperLib.Geometry.Riemannian.LatticeFlatTorus.Operators
public import PaperLib.Geometry.Riemannian.LatticeFlatTorus.Volume

/-!
# Lattice Flat Tori: Sobolev Equivalence, Dual Gram Matrix, and Isometry Classification

This module develops under standard Lean axioms Sobolev $H^1$ equivalence and uniform spectral
comparison between `UnitAddTorus.LatticeFlatTorus hB` and the canonical unit flat torus
`UnitAddTorus (Fin d)`, the dual Gram matrix `UnitAddTorus.dualGram`, the double-coset
classification of Riemannian isometry classes in
$\mathrm{O}(d, \mathbb{R}) \backslash \mathrm{GL}_d(\mathbb{R}) / \mathrm{GL}_d(\mathbb{Z})$,
and concrete rectangular and two-dimensional hexagonal lattice examples.

## Main declarations

* `UnitAddTorus.closedMassBilinForm_latticeTorus_eq_mul_flatMetric`,
  `UnitAddTorus.le_closedDirichletBilinForm_latticeTorus`,
  `UnitAddTorus.closedDirichletBilinForm_latticeTorus_le_flatMetric`,
  `UnitAddTorus.sobolevH1LatticeEquivFlat`,
  `UnitAddTorus.sobolevH1LatticeEquivFlat_ofSmooth`,
  `UnitAddTorus.sobolevH1LatticeEquivFlat_symm_ofSmooth`,
  `UnitAddTorus.laplaceEigenvalue_latticeTorus_ge_mul_flat`,
  `UnitAddTorus.laplaceEigenvalue_latticeTorus_le_mul_flat`: comparison of mass and Dirichlet
  forms, topological equivalence of `SobolevH1` spaces, and two-sided uniform spectral bounds
  comparing `LatticeFlatTorus hB` with the canonical flat torus.
* `UnitAddTorus.dualGram`, `UnitAddTorus.dualGram_def`, `UnitAddTorus.dualGram_apply`,
  `UnitAddTorus.dualGram_one`, `UnitAddTorus.dualGram_smul`,
  `UnitAddTorus.mul_transpose_mul_dualGram`: dual Gram matrix $G(B) = B^{-1} B^{-\mathsf{T}}$ and
  its algebraic identities.
* `UnitAddTorus.isSymm_dualGram`, `UnitAddTorus.dotProduct_dualGram_mulVec`,
  `UnitAddTorus.posDef_dualGram`, `UnitAddTorus.det_dualGram`, `UnitAddTorus.det_dualGram_pos`,
  `UnitAddTorus.dualGram_orthogonal_mul`, `UnitAddTorus.dualGram_mul_orthogonal_mul`: symmetry,
  positive definiteness, determinant, left orthogonal invariance, and double-coset transformation
  law for `dualGram`.
* `UnitAddTorus.nonempty_riemannianIsometry_latticeTorus_iff`,
  `UnitAddTorus.abs_det_eq_of_riemannianIsometry_latticeTorus`,
  `UnitAddTorus.laplaceEigenvalue_eq_of_riemannianIsometry_latticeTorus`,
  `UnitAddTorus.spectralGap_eq_of_riemannianIsometry_latticeTorus`: classification of Riemannian
  isometries between lattice flat tori via $\mathrm{O}(d, \mathbb{R}) \backslash
  \mathrm{GL}_d(\mathbb{R}) / \mathrm{GL}_d(\mathbb{Z})$ and invariance of volume, eigenvalues,
  and spectral gaps.
* `UnitAddTorus.riemannianTotalVolume_latticeTorus_diagonal`, `UnitAddTorus.dualGram_diagonal`,
  `UnitAddTorus.hexLatticeMatrix`, `UnitAddTorus.hexLatticeMatrix_def`,
  `UnitAddTorus.hexLatticeMatrix_apply`, `UnitAddTorus.det_hexLatticeMatrix`,
  `UnitAddTorus.riemannianTotalVolume_hexLatticeMatrix`,
  `UnitAddTorus.not_nonempty_riemannianIsometry_hexLatticeMatrix_one`: rectangular torus volume
  and dual Gram matrix, plus the unimodular hexagonal $2$-torus non-isometry witness against the
  unit square torus.

## References

* Chiu-Yen Kao, Braxton Osting, Jackson C. Turner, *Flat tori with large Laplacian eigenvalues
  in dimensions up to eight*, arXiv:2202.08351 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Function Matrix MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Gradient InnerProductSpace Manifold Real Topology

namespace UnitAddTorus

/-! ### Sobolev $H^1$ equivalence and uniform spectral comparison -/

section H1Equiv

open scoped FlatTorus

variable {d : ℕ}

private def liftSmoothFlat {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯ ≃ₗ[ℝ]
      C^∞⟮TorusModel d, LatticeFlatTorus hB; ℝ⟯ where
  toFun u := ⟨(u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric,
    u.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩
  invFun v := ⟨(v : LatticeFlatTorus hB → ℝ) ∘ WithMetric.toWithMetric (latticeFlatMetric hB),
    v.contMDiff.comp WithMetric.contMDiff_toWithMetric⟩
  left_inv u := DFunLike.ext _ _ fun z ↦ by simp
  right_inv v := DFunLike.ext _ _ fun z ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma mulVecEuclideanCLM_transpose_mul_inv_transpose {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (v : EuclideanSpace ℝ (Fin d)) :
    mulVecEuclideanCLM Bᵀ (mulVecEuclideanCLM B⁻¹ᵀ v) = v := by
  have hmat : Bᵀ * B⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
      Matrix.transpose_one]
  change (mulVecEuclideanCLM Bᵀ).comp (mulVecEuclideanCLM B⁻¹ᵀ) v = v
  rw [← mulVecEuclideanCLM_mul, hmat, mulVecEuclideanCLM_one]
  rfl

private lemma norm_mulVecEuclideanCLM_pos (hd : d ≠ 0) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.det ≠ 0) :
    0 < ‖mulVecEuclideanCLM M‖ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hne : mulVecEuclideanCLM M e₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (mulVecEuclideanCLM M⁻¹) h0
    rw [← ContinuousLinearMap.comp_apply, ← mulVecEuclideanCLM_mul,
      Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM), mulVecEuclideanCLM_one,
      ContinuousLinearMap.id_apply, map_zero] at h1
    have hnorm := congrArg norm h1
    rw [he₀, norm_zero] at hnorm
    norm_num at hnorm
  have hle := (mulVecEuclideanCLM M).le_opNorm e₀
  rw [he₀, mul_one] at hle
  exact (norm_pos_iff.mpr hne).trans_le hle

private lemma alphaMinus_pos {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    0 < (if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2) := by
  split_ifs with hd
  · exact one_pos
  · exact sq_pos_of_pos (inv_pos.mpr
      (norm_mulVecEuclideanCLM_pos hd (by rw [Matrix.det_transpose]; exact hB)))

private lemma alphaPlus_pos {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    0 < (if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2) := by
  split_ifs with hd
  · exact one_pos
  · exact sq_pos_of_pos (norm_mulVecEuclideanCLM_pos hd (by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hB))

private lemma mgradient_norm_sq_bounds {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯) (z : UnitAddTorus (Fin d)) :
    (if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2) *
        ‖mgradient (TorusModel d) (u : UnitAddTorus (Fin d) → ℝ) z‖ ^ 2 ≤
      ‖mgradient (TorusModel d) ((liftSmoothFlat hB u : LatticeFlatTorus hB → ℝ))
        (WithMetric.toWithMetric (latticeFlatMetric hB) z)‖ ^ 2 ∧
    ‖mgradient (TorusModel d) ((liftSmoothFlat hB u : LatticeFlatTorus hB → ℝ))
        (WithMetric.toWithMetric (latticeFlatMetric hB) z)‖ ^ 2 ≤
      (if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2) *
        ‖mgradient (TorusModel d) (u : UnitAddTorus (Fin d) → ℝ) z‖ ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    have h0a : mgradient (TorusModel 0) (u : UnitAddTorus (Fin 0) → ℝ) z = 0 :=
      Subsingleton.elim (α := Fin 0 → ℝ) _ _
    have h0b : mgradient (TorusModel 0) ((liftSmoothFlat hB u : LatticeFlatTorus hB → ℝ))
        (WithMetric.toWithMetric (latticeFlatMetric hB) z) = 0 :=
      Subsingleton.elim (α := Fin 0 → ℝ) _ _
    simp [h0a, h0b]
  · simp only [hd, ↓reduceIte]
    obtain ⟨y, rfl⟩ := surjective_ofEuclidean d z
    have hu0 : MDifferentiableAt (TorusModel d) 𝓘(ℝ) (u : UnitAddTorus (Fin d) → ℝ)
        (ofEuclidean d y) :=
      (u.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero _
    have huB : MDifferentiableAt (TorusModel d) 𝓘(ℝ) (liftSmoothFlat hB u : LatticeFlatTorus hB → ℝ)
        (WithMetric.toWithMetric (latticeFlatMetric hB) (ofEuclidean d y)) :=
      ((liftSmoothFlat hB u).contMDiff.of_le (by simp)).mdifferentiable one_ne_zero _
    have hcomp : ((liftSmoothFlat hB u : LatticeFlatTorus hB → ℝ) ∘
        WithMetric.toWithMetric (latticeFlatMetric hB) ∘ ofEuclidean d) =
        ((u : UnitAddTorus (Fin d) → ℝ) ∘ ofEuclidean d) := rfl
    rw [norm_mgradient_latticeTorus_ofEuclidean hB huB, norm_mgradient_ofEuclidean hu0, hcomp]
    set v : EuclideanSpace ℝ (Fin d) := ∇ ((u : UnitAddTorus (Fin d) → ℝ) ∘ ofEuclidean d) y
    have hupper_sq : ‖mulVecEuclideanCLM B⁻¹ᵀ v‖ ^ 2 ≤ ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((mulVecEuclideanCLM B⁻¹ᵀ).le_opNorm v) 2
    have hnorm_bt : 0 < ‖mulVecEuclideanCLM Bᵀ‖ :=
      norm_mulVecEuclideanCLM_pos hd (by rw [Matrix.det_transpose]; exact hB)
    have hlower : ‖mulVecEuclideanCLM Bᵀ‖⁻¹ * ‖v‖ ≤ ‖mulVecEuclideanCLM B⁻¹ᵀ v‖ := by
      rw [← div_eq_inv_mul, div_le_iff₀' hnorm_bt]
      calc ‖v‖ = ‖mulVecEuclideanCLM Bᵀ (mulVecEuclideanCLM B⁻¹ᵀ v)‖ := by
            rw [mulVecEuclideanCLM_transpose_mul_inv_transpose hB]
        _ ≤ ‖mulVecEuclideanCLM Bᵀ‖ * ‖mulVecEuclideanCLM B⁻¹ᵀ v‖ :=
            (mulVecEuclideanCLM Bᵀ).le_opNorm _
    have hlower_sq : ‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ ‖mulVecEuclideanCLM B⁻¹ᵀ v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hnorm_bt.le) (norm_nonneg _)) hlower 2
    exact ⟨hlower_sq, hupper_sq⟩

/-- On smooth functions `u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯`, the `L²` mass bilinear
form on `LatticeFlatTorus hB` equals `|B.det|` times the `L²` mass bilinear form of the canonical
flat metric. -/
theorem closedMassBilinForm_latticeTorus_eq_mul_flatMetric {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯) :
    closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)
        ⟨(u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric,
          u.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩
        ⟨(u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric,
          u.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩ =
      |B.det| * closedMassBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u := by
  let uB : C^∞⟮TorusModel d, LatticeFlatTorus hB; ℝ⟯ := liftSmoothFlat hB u
  change closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB) uB uB =
    |B.det| * closedMassBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u
  rw [closedMassBilinForm_apply, closedMassBilinForm_apply,
    integral_riemannianVolume_latticeTorus hB, riemannianVolume_flatMetric_eq_volume, smul_eq_mul]
  rfl

private lemma dirichlet_integral_bounds {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯) :
    (if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2) * |B.det| *
        closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u ≤
      closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)
        (liftSmoothFlat hB u) (liftSmoothFlat hB u) ∧
    closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)
        (liftSmoothFlat hB u) (liftSmoothFlat hB u) ≤
      (if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2) * |B.det| *
        closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u := by
  let uB := liftSmoothFlat hB u
  let α₁ := if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2
  let α₂ := if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2
  have hint0 : Integrable (fun z : UnitAddTorus (Fin d) ↦
      ‖mgradient (TorusModel d) (u : UnitAddTorus (Fin d) → ℝ) z‖ ^ 2) :=
    ((continuous_norm_mgradient (u.contMDiff.of_le (by simp))).pow 2
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintB : Integrable (fun z : UnitAddTorus (Fin d) ↦
      ‖mgradient (TorusModel d) (uB : LatticeFlatTorus hB → ℝ)
        (WithMetric.toWithMetric (latticeFlatMetric hB) z)‖ ^ 2) :=
    (((continuous_norm_mgradient (uB.contMDiff.of_le (by simp))).comp
      WithMetric.continuous_toWithMetric).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlo : α₁ * ∫ z : UnitAddTorus (Fin d),
        ‖mgradient (TorusModel d) (u : UnitAddTorus (Fin d) → ℝ) z‖ ^ 2 ≤
      ∫ z : UnitAddTorus (Fin d),
        ‖mgradient (TorusModel d) (uB : LatticeFlatTorus hB → ℝ)
          (WithMetric.toWithMetric (latticeFlatMetric hB) z)‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono (hint0.const_mul α₁) hintB fun z ↦ (mgradient_norm_sq_bounds hB u z).1
  have hhi : ∫ z : UnitAddTorus (Fin d),
        ‖mgradient (TorusModel d) (uB : LatticeFlatTorus hB → ℝ)
          (WithMetric.toWithMetric (latticeFlatMetric hB) z)‖ ^ 2 ≤
      α₂ * ∫ z : UnitAddTorus (Fin d),
        ‖mgradient (TorusModel d) (u : UnitAddTorus (Fin d) → ℝ) z‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono hintB (hint0.const_mul α₂) fun z ↦ (mgradient_norm_sq_bounds hB u z).2
  rw [closedDirichletBilinForm_apply, closedDirichletBilinForm_apply,
    riemannianVolume_flatMetric_eq_volume]
  simp only [real_inner_self_eq_norm_sq]
  rw [integral_riemannianVolume_latticeTorus hB, smul_eq_mul]
  have hmul_lo := mul_le_mul_of_nonneg_left hlo (abs_nonneg B.det)
  have hmul_hi := mul_le_mul_of_nonneg_left hhi (abs_nonneg B.det)
  exact ⟨by linarith, by linarith⟩

/-- Lower Dirichlet form comparison on smooth functions:
`α_- * |B.det| * D_{g_0}(u, u) ≤ D_{g_B}(u, u)` with `α_- = ‖Bᵀ‖⁻¹ ^ 2` (or `1` when `d = 0`). -/
theorem le_closedDirichletBilinForm_latticeTorus {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯) :
    (if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2) * |B.det| *
        closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u ≤
      closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)
        ⟨(u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric,
          u.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩
        ⟨(u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric,
          u.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩ :=
  (dirichlet_integral_bounds hB u).1

/-- Upper Dirichlet form comparison on smooth functions:
`D_{g_B}(u, u) ≤ α_+ * |B.det| * D_{g_0}(u, u)` with `α_+ = ‖B⁻¹ᵀ‖ ^ 2` (or `1` when `d = 0`). -/
theorem closedDirichletBilinForm_latticeTorus_le_flatMetric {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯) :
    closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)
        ⟨(u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric,
          u.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩
        ⟨(u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric,
          u.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩ ≤
      (if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2) * |B.det| *
        closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u :=
  (dirichlet_integral_bounds hB u).2

private lemma norm_sq_ofSmooth_flat_eq (u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯) :
    ‖SobolevH1.ofSmooth u‖ ^ 2 =
      closedMassBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u +
        closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u := by
  rw [← real_inner_self_eq_norm_sq, SobolevH1.inner_ofSmooth]
  simp only [closedMassBilinForm_apply, closedDirichletBilinForm_apply]

private lemma norm_sq_ofSmooth_lattice_eq {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (v : C^∞⟮TorusModel d, LatticeFlatTorus hB; ℝ⟯) :
    ‖SobolevH1.ofSmooth v‖ ^ 2 =
      closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB) v v +
        closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB) v v := by
  rw [← real_inner_self_eq_norm_sq, SobolevH1.inner_ofSmooth]
  simp only [closedMassBilinForm_apply, closedDirichletBilinForm_apply]

private lemma norm_sq_ofSmooth_flat_le_lattice {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯) :
    ‖SobolevH1.ofSmooth u‖ ^ 2 ≤
      (|B.det|⁻¹ * max 1 (if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2)⁻¹) *
        ‖SobolevH1.ofSmooth (liftSmoothFlat hB u)‖ ^ 2 := by
  let α := if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2
  have hα_pos : 0 < α := alphaMinus_pos hB
  have hdet_pos : 0 < |B.det| := abs_pos.mpr hB
  have hm : closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)
      (liftSmoothFlat hB u) (liftSmoothFlat hB u) =
      |B.det| * closedMassBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u :=
    closedMassBilinForm_latticeTorus_eq_mul_flatMetric hB u
  have hd := (dirichlet_integral_bounds hB u).1
  rw [norm_sq_ofSmooth_flat_eq, norm_sq_ofSmooth_lattice_eq]
  have hm_eq : closedMassBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u =
      |B.det|⁻¹ * closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)
        (liftSmoothFlat hB u) (liftSmoothFlat hB u) := by
    rw [hm, inv_mul_cancel_left₀ hdet_pos.ne']
  have hmul : 0 < α * |B.det| := mul_pos hα_pos hdet_pos
  have hd_le : closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u ≤
      (|B.det|⁻¹ * α⁻¹) * closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)
        (liftSmoothFlat hB u) (liftSmoothFlat hB u) := by
    calc closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u
        = (α * |B.det|)⁻¹ * (α * |B.det| *
            closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u) := by
          rw [inv_mul_cancel_left₀ hmul.ne']
      _ ≤ (α * |B.det|)⁻¹ * closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)
            (liftSmoothFlat hB u) (liftSmoothFlat hB u) :=
          mul_le_mul_of_nonneg_left hd (inv_pos.mpr hmul).le
      _ = (|B.det|⁻¹ * α⁻¹) * closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)
            (liftSmoothFlat hB u) (liftSmoothFlat hB u) := by rw [mul_inv, mul_comm α⁻¹]
  have h1 : |B.det|⁻¹ * closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)
        (liftSmoothFlat hB u) (liftSmoothFlat hB u) ≤
      (|B.det|⁻¹ * max 1 α⁻¹) * closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)
        (liftSmoothFlat hB u) (liftSmoothFlat hB u) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left 1 α⁻¹) (inv_nonneg.mpr hdet_pos.le))
      (closedMassBilinForm_self_nonneg _)
  have h2 : (|B.det|⁻¹ * α⁻¹) * closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)
        (liftSmoothFlat hB u) (liftSmoothFlat hB u) ≤
      (|B.det|⁻¹ * max 1 α⁻¹) * closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)
        (liftSmoothFlat hB u) (liftSmoothFlat hB u) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right 1 α⁻¹) (inv_nonneg.mpr hdet_pos.le))
      (closedDirichletBilinForm_self_nonneg _)
  change _ ≤ (|B.det|⁻¹ * max 1 α⁻¹) * _
  linarith

private lemma norm_sq_ofSmooth_lattice_le_flat {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯) :
    ‖SobolevH1.ofSmooth (liftSmoothFlat hB u)‖ ^ 2 ≤
      (|B.det| * max 1 (if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2)) *
        ‖SobolevH1.ofSmooth u‖ ^ 2 := by
  let α := if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2
  have hm : closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)
      (liftSmoothFlat hB u) (liftSmoothFlat hB u) =
      |B.det| * closedMassBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u :=
    closedMassBilinForm_latticeTorus_eq_mul_flatMetric hB u
  have hd := (dirichlet_integral_bounds hB u).2
  rw [norm_sq_ofSmooth_flat_eq, norm_sq_ofSmooth_lattice_eq]
  have h1 : |B.det| * closedMassBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u ≤
      (|B.det| * max 1 α) * closedMassBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left 1 α) (abs_nonneg B.det))
      (closedMassBilinForm_self_nonneg u)
  have h2 : α * |B.det| * closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u ≤
      (|B.det| * max 1 α) * closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u := by
    rw [mul_comm α |B.det|]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right 1 α) (abs_nonneg B.det))
      (closedDirichletBilinForm_self_nonneg u)
  change _ ≤ (|B.det| * max 1 α) * _
  linarith

/-- Continuous linear equivalence between the Sobolev space `H¹(T_B)` and `H¹(T_I)` induced by
the identity map on smooth functions. -/
def sobolevH1LatticeEquivFlat {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    SobolevH1 (TorusModel d) (LatticeFlatTorus hB) ≃L[ℝ]
      SobolevH1 (TorusModel d) (UnitAddTorus (Fin d)) :=
  let c₁ : ℝ := Real.sqrt (|B.det|⁻¹ *
    max 1 (if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2)⁻¹)
  let c₂ : ℝ := Real.sqrt (|B.det| *
    max 1 (if d = 0 then (1 : ℝ) else ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2))
  let preF : PreSobolevH1 (TorusModel d) (LatticeFlatTorus hB) →L[ℝ]
      SobolevH1 (TorusModel d) (UnitAddTorus (Fin d)) :=
    LinearMap.mkContinuous
      (SobolevH1.ofSmooth ∘ₗ (liftSmoothFlat hB).symm.toLinearMap ∘ₗ
        PreSobolevH1.ofPreSobolevH1.toLinearMap) c₁ fun v ↦ by
      obtain ⟨v, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective v
      let u := (liftSmoothFlat hB).symm v
      have hv_eq : liftSmoothFlat hB u = v := (liftSmoothFlat hB).apply_symm_apply v
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
        Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (abs_nonneg B.det))
          (le_trans zero_le_one (le_max_left 1 _)))]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]
      have hnorm : ‖PreSobolevH1.toPreSobolevH1 v‖ ^ 2 = ‖SobolevH1.ofSmooth v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SobolevH1.inner_ofSmooth,
          PreSobolevH1.inner_toPreSobolevH1]
      rw [hnorm, ← hv_eq]
      exact norm_sq_ofSmooth_flat_le_lattice hB u
  let preG : PreSobolevH1 (TorusModel d) (UnitAddTorus (Fin d)) →L[ℝ]
      SobolevH1 (TorusModel d) (LatticeFlatTorus hB) :=
    LinearMap.mkContinuous
      (SobolevH1.ofSmooth ∘ₗ (liftSmoothFlat hB).toLinearMap ∘ₗ
        PreSobolevH1.ofPreSobolevH1.toLinearMap) c₂ fun u ↦ by
      obtain ⟨u, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective u
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
        Real.sq_sqrt (mul_nonneg (abs_nonneg B.det) (le_trans zero_le_one (le_max_left 1 _)))]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]
      have hnorm : ‖PreSobolevH1.toPreSobolevH1 u‖ ^ 2 = ‖SobolevH1.ofSmooth u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SobolevH1.inner_ofSmooth,
          PreSobolevH1.inner_toPreSobolevH1]
      rw [hnorm]
      exact norm_sq_ofSmooth_lattice_le_flat hB u
  let F := preF.fromCompletion
  let G := preG.fromCompletion
  have hF : ∀ v, F (SobolevH1.ofSmooth v) = SobolevH1.ofSmooth ((liftSmoothFlat hB).symm v) :=
    fun v ↦ by
      rw [SobolevH1.ofSmooth_apply]
      exact (ContinuousLinearMap.fromCompletion_apply_coe preF
        (PreSobolevH1.toPreSobolevH1 v)).trans (by simp [preF])
  have hG : ∀ u, G (SobolevH1.ofSmooth u) = SobolevH1.ofSmooth (liftSmoothFlat hB u) :=
    fun u ↦ by
      rw [SobolevH1.ofSmooth_apply]
      exact (ContinuousLinearMap.fromCompletion_apply_coe preG
        (PreSobolevH1.toPreSobolevH1 u)).trans (by simp [preG])
  { toFun := F
    invFun := G
    left_inv := fun w ↦ by
      refine SobolevH1.induction_on w (isClosed_eq (by fun_prop) continuous_id) fun v ↦ ?_
      rw [hF, hG, (liftSmoothFlat hB).apply_symm_apply]
    right_inv := fun w ↦ by
      refine SobolevH1.induction_on w (isClosed_eq (by fun_prop) continuous_id) fun u ↦ ?_
      rw [hG, hF, (liftSmoothFlat hB).symm_apply_apply]
    map_add' := F.map_add
    map_smul' := F.map_smul
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }

/-- Action of `sobolevH1LatticeEquivFlat` on smooth functions. -/
@[simp]
theorem sobolevH1LatticeEquivFlat_ofSmooth {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (v : C^∞⟮TorusModel d, LatticeFlatTorus hB; ℝ⟯) :
    sobolevH1LatticeEquivFlat hB (SobolevH1.ofSmooth v) =
      SobolevH1.ofSmooth ⟨(v : LatticeFlatTorus hB → ℝ) ∘
          WithMetric.toWithMetric (latticeFlatMetric hB),
        v.contMDiff.comp WithMetric.contMDiff_toWithMetric⟩ := by
  dsimp only [sobolevH1LatticeEquivFlat]
  rw [SobolevH1.ofSmooth_apply]
  refine (ContinuousLinearMap.fromCompletion_apply_coe _ _).trans ?_
  simp only [LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]
  rfl

/-- Action of `(sobolevH1LatticeEquivFlat hB).symm` on smooth functions. -/
@[simp]
theorem sobolevH1LatticeEquivFlat_symm_ofSmooth {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (u : C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯) :
    (sobolevH1LatticeEquivFlat hB).symm (SobolevH1.ofSmooth u) =
      SobolevH1.ofSmooth ⟨(u : UnitAddTorus (Fin d) → ℝ) ∘ WithMetric.ofWithMetric,
        u.contMDiff.comp WithMetric.contMDiff_ofWithMetric⟩ := by
  dsimp only [sobolevH1LatticeEquivFlat]
  rw [SobolevH1.ofSmooth_apply]
  refine (ContinuousLinearMap.fromCompletion_apply_coe _ _).trans ?_
  simp only [LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PreSobolevH1.ofPreSobolevH1_toPreSobolevH1]
  rfl

private lemma contMDiff_mFourier_re (hd : 1 ≤ d) (n : ℕ) :
    ContMDiff (TorusModel d) 𝓘(ℝ) ∞
      (fun z : UnitAddTorus (Fin d) ↦
        (UnitAddTorus.mFourier ((n : ℤ) • (Pi.single ⟨0, hd⟩ (1 : ℤ) : Fin d → ℤ)) z).re) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let k₀ : Fin d → ℤ := (n : ℤ) • (Pi.single i₀ (1 : ℤ) : Fin d → ℤ)
  let u : UnitAddTorus (Fin d) → ℝ := fun z ↦ (UnitAddTorus.mFourier k₀ z).re
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i₀).comp
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  have hu_comp : u ∘ ofEuclidean d =
      fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos (2 * π * (n : ℝ) * L x) := by
    ext x
    have hprod : ∏ i : Fin d, AddCircle.fourier (k₀ i) (ofEuclidean d x i) =
        AddCircle.fourier (n : ℤ) (ofEuclidean d x i₀) := by
      rw [Finset.prod_eq_single i₀]
      · simp [k₀, i₀]
      · intro i _ hi; simp [k₀, Pi.single_eq_of_ne hi]
      · simp
    simp only [u, Function.comp_apply, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    rw [hprod]
    simp only [ofEuclidean_apply, AddCircle.fourier_coe_apply]
    rw [show (2 * ↑π * Complex.I * ↑(n : ℤ) * ↑(x.ofLp i₀) / ↑(1 : ℝ) : ℂ) =
        ↑(2 * π * (n : ℝ) * L x) * Complex.I by simp [L]; ring,
      Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [contMDiff_iff_contDiff_comp_ofEuclidean, hu_comp]
  exact Real.contDiff_cos.comp (contDiff_const.mul L.contDiff)

private def fourierMode (hd : 1 ≤ d) (n : ℕ) :
    C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯ :=
  ⟨fun z ↦ (UnitAddTorus.mFourier ((n : ℤ) • (Pi.single ⟨0, hd⟩ (1 : ℤ) : Fin d → ℤ)) z).re,
    contMDiff_mFourier_re hd n⟩

private lemma fourierMode_ofEuclidean_single (hd : 1 ≤ d) (n : ℕ) (t : ℝ) :
    fourierMode hd n (ofEuclidean d (t • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))) =
      Real.cos (2 * π * (n : ℝ) * t) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let x : EuclideanSpace ℝ (Fin d) := t • EuclideanSpace.single i₀ (1 : ℝ)
  change (UnitAddTorus.mFourier ((n : ℤ) • (Pi.single i₀ (1 : ℤ) : Fin d → ℤ))
    (ofEuclidean d x)).re = Real.cos (2 * π * (n : ℝ) * t)
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single i₀]
  · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ofEuclidean_apply,
      AddCircle.fourier_coe_apply]
    have hx0 : x.ofLp i₀ = t := by simp [x, i₀]
    rw [hx0, show (2 * ↑π * Complex.I * ↑(n : ℤ) * ↑t / ↑(1 : ℝ) : ℂ) =
        ↑(2 * π * (n : ℝ) * t) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · intro i _ hi; simp [i₀, Pi.single_eq_of_ne hi]
  · simp

private lemma nonempty_courantFischerSet_flatTorus (hd : 1 ≤ d) (k : ℕ) :
    ((closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d))).courantFischerSet
      (closedMassBilinForm (TorusModel d) (UnitAddTorus (Fin d))) ⊤ k).Nonempty := by
  let i₀ : Fin d := ⟨0, hd⟩
  let mode : Fin (k + 1) → C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯ :=
    fun m ↦ fourierMode hd m
  have hint_cos_zero (r : ℤ) (hr : r ≠ 0) :
      ∫ t in (0 : ℝ)..1, Real.cos (2 * π * (r : ℝ) * t) = 0 := by
    have hcoeff : 2 * π * (r : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hr)
    let F : ℝ → ℝ := fun t ↦ Real.sin (2 * π * (r : ℝ) * t) / (2 * π * (r : ℝ))
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.cos (2 * π * (r : ℝ) * t)) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s ↦ 2 * π * (r : ℝ) * s) (2 * π * (r : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * π * (r : ℝ))
      have hd2 := ((Real.hasDerivAt_sin (2 * π * (r : ℝ) * t)).comp t hd1).div_const
        (2 * π * (r : ℝ))
      exact hd2.congr_deriv (mul_div_cancel_right₀ _ hcoeff)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hsin1 : Real.sin (2 * π * (r : ℝ)) = 0 := by
      rw [show 2 * π * (r : ℝ) = ((2 * r : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * r)
    simp [F, hsin1]
  have hint_mul (m n : Fin (k + 1)) :
      ∫ t in (0 : ℝ)..1,
          Real.cos (2 * π * (n : ℝ) * t) * Real.cos (2 * π * (m : ℝ) * t) =
        if n = m then (if (m : ℕ) = 0 then 1 else 1 / 2) else 0 := by
    have htrig (t : ℝ) :
        Real.cos (2 * π * (n : ℝ) * t) * Real.cos (2 * π * (m : ℝ) * t) =
          (Real.cos (2 * π * (((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * t) +
            Real.cos (2 * π * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) / 2 := by
      rw [show 2 * π * (((n : ℤ) + (m : ℤ) : ℤ) : ℝ) * t =
          2 * π * (n : ℝ) * t + 2 * π * (m : ℝ) * t by push_cast; ring,
        show 2 * π * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t =
          2 * π * (n : ℝ) * t - 2 * π * (m : ℝ) * t by push_cast; ring,
        Real.cos_add, Real.cos_sub]
      ring
    simp_rw [htrig, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    by_cases hnm : n = m
    · subst hnm
      have hsub : ((n : ℤ) - (n : ℤ) : ℤ) = 0 := sub_self _
      rw [hsub]
      by_cases hn0 : (n : ℕ) = 0
      · have hadd : ((n : ℤ) + (n : ℤ) : ℤ) = 0 := by omega
        rw [hadd]
        simp [hn0]
      · have hadd_ne : ((n : ℤ) + (n : ℤ) : ℤ) ≠ 0 := by omega
        rw [hint_cos_zero _ hadd_ne]
        simp [hn0]
    · have hsub_ne : ((n : ℤ) - (m : ℤ) : ℤ) ≠ 0 := by
        intro h; exact hnm (Fin.ext (by omega))
      have hadd_ne : ((n : ℤ) + (m : ℤ) : ℤ) ≠ 0 := by omega
      rw [hint_cos_zero _ hadd_ne, hint_cos_zero _ hsub_ne]
      simp [hnm]
  have hli : LinearIndependent ℝ mode := by
    rw [Fintype.linearIndependent_iff]
    intro c hc m
    have hpt : ∀ t : ℝ, ∑ n : Fin (k + 1), c n * Real.cos (2 * π * (n : ℝ) * t) = 0 := fun t ↦ by
      have hcz := DFunLike.congr_fun hc (ofEuclidean d (t • EuclideanSpace.single i₀ (1 : ℝ)))
      have hsum_eval : ∀ (s : Finset (Fin (k + 1))),
          (∑ n ∈ s, c n • mode n) (ofEuclidean d (t • EuclideanSpace.single i₀ (1 : ℝ))) =
            ∑ n ∈ s, c n * Real.cos (2 * π * (n : ℝ) * t) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ContMDiffMap.coe_add, Pi.add_apply,
            ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
          change c a * (fourierMode hd a
            (ofEuclidean d (t • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)))) + _ = _
          rw [fourierMode_ofEuclidean_single hd a t]
      simpa using (hsum_eval Finset.univ).symm.trans hcz
    have hint0 : ∫ t in (0 : ℝ)..1,
        (∑ n : Fin (k + 1), c n * Real.cos (2 * π * (n : ℝ) * t)) *
          Real.cos (2 * π * (m : ℝ) * t) = 0 := by
      simp_rw [hpt, zero_mul, intervalIntegral.integral_zero]
    simp_rw [Finset.sum_mul, mul_assoc (c _)] at hint0
    have hint_sum : ∀ (s : Finset (Fin (k + 1))),
        ∫ t in (0 : ℝ)..1, ∑ n ∈ s,
            c n * (Real.cos (2 * π * (n : ℝ) * t) * Real.cos (2 * π * (m : ℝ) * t)) =
          ∑ n ∈ s, ∫ t in (0 : ℝ)..1,
            c n * (Real.cos (2 * π * (n : ℝ) * t) * Real.cos (2 * π * (m : ℝ) * t)) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1), ih]
    rw [hint_sum Finset.univ] at hint0
    have hsum_eq : ∑ x : Fin (k + 1),
          ∫ t in (0 : ℝ)..1, c x * (Real.cos (2 * π * (x : ℝ) * t) *
            Real.cos (2 * π * (m : ℝ) * t)) =
        ∑ x : Fin (k + 1),
          c x * (if x = m then (if (m : ℕ) = 0 then 1 else 1 / 2) else 0) :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [intervalIntegral.integral_const_mul, hint_mul m n]
    rw [hsum_eq] at hint0
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hint0
    by_cases hm0 : (m : ℕ) = 0 <;> simp only [hm0, ↓reduceIte, mul_one] at hint0 <;> linarith
  refine ⟨_, Submodule.span ℝ (Set.range mode),
    ⟨le_top, Module.Finite.span_of_finite ℝ (Set.finite_range mode), ?_⟩, rfl⟩
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma laplaceEigenvalue_latticeTorus_prep (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (k : ℕ) :
    let e := liftSmoothFlat hB
    laplaceEigenvalue (TorusModel d) (UnitAddTorus (Fin d)) k =
      (closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d))).courantFischer
        (closedMassBilinForm (TorusModel d) (UnitAddTorus (Fin d))) ⊤ k ∧
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k =
      ((closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)).comp
          e.toLinearMap e.toLinearMap).courantFischer
        ((closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)).comp
          e.toLinearMap e.toLinearMap) ⊤ k ∧
    (((closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)).comp
        e.toLinearMap e.toLinearMap).courantFischerSet
      ((closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)).comp
        e.toLinearMap e.toLinearMap) ⊤ k).Nonempty ∧
    ((closedDirichletBilinForm (TorusModel d) (UnitAddTorus (Fin d))).courantFischerSet
      (closedMassBilinForm (TorusModel d) (UnitAddTorus (Fin d))) ⊤ k).Nonempty ∧
    ((closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)).comp
      e.toLinearMap e.toLinearMap).IsPosDefOn ⊤ := by
  intro e
  have hne_flat := nonempty_courantFischerSet_flatTorus hd k
  have hne_B_comp : (((closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)).comp
      e.toLinearMap e.toLinearMap).courantFischerSet
      ((closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)).comp
        e.toLinearMap e.toLinearMap) ⊤ k).Nonempty := by
    obtain ⟨_, W, ⟨hW, hFin, hDim⟩, rfl⟩ := hne_flat
    exact ⟨_, W, ⟨hW, hFin, hDim⟩, rfl⟩
  have htop : (⊤ : Submodule ℝ C^∞⟮TorusModel d, UnitAddTorus (Fin d); ℝ⟯).map
      e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  have hne_lat : ((closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)).courantFischerSet
      (closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)) ⊤ k).Nonempty := by
    obtain ⟨_, W, ⟨hW, hFin, hDim⟩, rfl⟩ := hne_flat
    let eW : W ≃ₗ[ℝ] W.map e.toLinearMap :=
      Submodule.equivMapOfInjective e.toLinearMap e.injective W
    exact ⟨_, W.map e.toLinearMap, ⟨le_top, Module.Finite.equiv eW,
      by rw [← eW.finrank_eq, hDim]⟩, rfl⟩
  let _ : IsContMDiffRiemannianBundle (TorusModel d) 1 (Fin d → ℝ)
      (fun x : UnitAddTorus (Fin d) ↦ TangentSpace (TorusModel d) x) :=
    (flatIsContMDiffRiemannianBundle d).of_le (by simp)
  refine ⟨laplaceEigenvalue_eq_smooth hne_flat, ?_, hne_B_comp, hne_flat, ?_⟩
  · rw [laplaceEigenvalue_eq_smooth hne_lat, ← htop,
      ← LinearMap.BilinForm.courantFischer_comp_linearEquiv _ _ e ⊤ k]
  · intro u _ hu
    exact isPosDefOn_closedMassBilinForm (e u) trivial (fun h ↦ hu (e.injective (by simpa using h)))

/-- Lower spectral comparison for `1 ≤ d`:
`‖Bᵀ‖⁻¹ ^ 2 * λ_k(T_{I_d}) ≤ λ_k(T_B)`. -/
theorem laplaceEigenvalue_latticeTorus_ge_mul_flat (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (k : ℕ) :
    ‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2 * laplaceEigenvalue (TorusModel d) (UnitAddTorus (Fin d)) k ≤
      laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨hflat_eq, hlat_eq, hne_B, _, hbB⟩ := laplaceEigenvalue_latticeTorus_prep hd hB k
  rw [hflat_eq, hlat_eq]
  have hα : 0 < ‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2 := by
    simpa only [hd0, ↓reduceIte] using alphaMinus_pos hB
  have hdet : 0 < |B.det| := abs_pos.mpr hB
  have hle_comp := LinearMap.BilinForm.courantFischer_le_of_form_bounds
    (V := ⊤) (k := k) (c₁ := (‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2 * |B.det|)⁻¹) (c₂ := |B.det|⁻¹)
    (inv_pos.mpr (mul_pos hα hdet)).le (inv_pos.mpr hdet)
    closedDirichletBilinForm_isNonnegOn isPosDefOn_closedMassBilinForm hbB hne_B
    (fun u _ ↦ by
      have hdir := (dirichlet_integral_bounds hB u).1
      simp only [hd0, ↓reduceIte] at hdir
      rw [inv_mul_eq_div, le_div_iff₀' (mul_pos hα hdet)]
      exact hdir)
    (fun u _ ↦ by
      have hmass : closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)
          (liftSmoothFlat hB u) (liftSmoothFlat hB u) =
          |B.det| * closedMassBilinForm (TorusModel d) (UnitAddTorus (Fin d)) u u :=
        closedMassBilinForm_latticeTorus_eq_mul_flatMetric hB u
      change |B.det|⁻¹ * closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)
        (liftSmoothFlat hB u) (liftSmoothFlat hB u) ≤ _
      rw [hmass, inv_mul_cancel_left₀ hdet.ne'])
  have hdiv : (‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2 * |B.det|)⁻¹ / |B.det|⁻¹ =
      (‖mulVecEuclideanCLM Bᵀ‖⁻¹ ^ 2)⁻¹ := by field_simp [hα.ne', hdet.ne']
  rw [hdiv] at hle_comp
  have hmul := mul_le_mul_of_nonneg_left hle_comp hα.le
  rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at hmul

/-- Upper spectral comparison for `1 ≤ d`:
`λ_k(T_B) ≤ ‖B⁻¹ᵀ‖ ^ 2 * λ_k(T_{I_d})`. -/
theorem laplaceEigenvalue_latticeTorus_le_mul_flat (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) (k : ℕ) :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k ≤
      ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2 *
        laplaceEigenvalue (TorusModel d) (UnitAddTorus (Fin d)) k := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨hflat_eq, hlat_eq, _, hne_flat, hbB⟩ := laplaceEigenvalue_latticeTorus_prep hd hB k
  rw [hflat_eq, hlat_eq]
  have hα : 0 < ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2 := by
    simpa only [hd0, ↓reduceIte] using alphaPlus_pos hB
  have hdet : 0 < |B.det| := abs_pos.mpr hB
  let e := liftSmoothFlat hB
  have hle_comp := LinearMap.BilinForm.courantFischer_le_of_form_bounds
    (a₁ := (closedDirichletBilinForm (TorusModel d) (LatticeFlatTorus hB)).comp
      e.toLinearMap e.toLinearMap)
    (b₁ := (closedMassBilinForm (TorusModel d) (LatticeFlatTorus hB)).comp
      e.toLinearMap e.toLinearMap)
    (V := ⊤) (k := k) (c₁ := ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2 * |B.det|) (c₂ := |B.det|)
    (mul_pos hα hdet).le hdet
    (fun u _ ↦ closedDirichletBilinForm_self_nonneg (e u))
    hbB isPosDefOn_closedMassBilinForm hne_flat
    (fun u _ ↦ by
      have hdir := (dirichlet_integral_bounds hB u).2
      simp only [hd0, ↓reduceIte] at hdir
      exact hdir)
    (fun u _ ↦ (closedMassBilinForm_latticeTorus_eq_mul_flatMetric hB u).ge)
  have hdiv : (‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2 * |B.det|) / |B.det| =
      ‖mulVecEuclideanCLM B⁻¹ᵀ‖ ^ 2 := by field_simp [hdet.ne']
  rwa [hdiv] at hle_comp

end H1Equiv

/-! ### Dual Gram matrix and equivariance properties -/

section DualGram

variable {d : ℕ}

/-- The dual Gram matrix `G(B) := B⁻¹ * B⁻¹ᵀ` associated with a matrix
`B : Matrix (Fin d) (Fin d) ℝ`. -/
def dualGram (B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  B⁻¹ * B⁻¹ᵀ

/-- Unfolding formula for `UnitAddTorus.dualGram`. -/
theorem dualGram_def (B : Matrix (Fin d) (Fin d) ℝ) : dualGram B = B⁻¹ * B⁻¹ᵀ := (rfl)

/-- Entrywise formula for `UnitAddTorus.dualGram`. -/
@[simp]
theorem dualGram_apply (B : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    dualGram B i j = ∑ k, B⁻¹ i k * B⁻¹ j k := by
  rw [dualGram_def, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]

/-- The dual Gram matrix of the identity matrix is the identity matrix. -/
@[simp]
theorem dualGram_one : dualGram (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simp [dualGram_def]

/-- Scaling law for `dualGram` under `B ↦ c • B` (`c ≠ 0`): `G(c • B) = (c ^ 2)⁻¹ • G(B)`. -/
theorem dualGram_smul {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    dualGram (c • B) = (c ^ 2)⁻¹ • dualGram B := by
  have hinv : (c • B)⁻¹ = c⁻¹ • B⁻¹ := Matrix.inv_eq_left_inv (by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)])
  rw [dualGram_def, hinv, Matrix.transpose_smul, smul_mul_smul_comm, dualGram_def]
  congr 1
  field_simp [hc]

/-- `G(B)` is the inverse of the primal metric Gram matrix `Bᵀ * B`. -/
theorem mul_transpose_mul_dualGram {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    (Bᵀ * B) * dualGram B = 1 := by
  rw [dualGram_def, Matrix.mul_assoc, ← Matrix.mul_assoc B,
    Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mul,
    Matrix.transpose_nonsing_inv, Matrix.mul_nonsing_inv Bᵀ
      (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hB)]

/-- The dual Gram matrix `dualGram B` is symmetric. -/
theorem isSymm_dualGram (B : Matrix (Fin d) (Fin d) ℝ) : (dualGram B).IsSymm := by
  rw [Matrix.IsSymm, dualGram_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Quadratic-form identity for `dualGram B`: `v ⬝ᵥ (G(B) *ᵥ v) = ‖B⁻¹ᵀ *ᵥ v‖ ^ 2`. -/
theorem dotProduct_dualGram_mulVec (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ (dualGram B *ᵥ v) = ‖WithLp.toLp 2 (B⁻¹ᵀ *ᵥ v)‖ ^ 2 := by
  rw [dualGram_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- For an invertible matrix `B`, the dual Gram matrix `dualGram B` is positive definite. -/
theorem posDef_dualGram {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    (dualGram B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_dualGram B)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_dualGram_mulVec]
  refine sq_pos_of_ne_zero fun h0 ↦ hv ?_
  have h1 : B⁻¹ᵀ *ᵥ v = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp h0)
  have hmul : Bᵀ *ᵥ (B⁻¹ᵀ *ᵥ v) = 0 := by rw [h1, Matrix.mulVec_zero]
  rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), Matrix.transpose_one,
    one_mulVec] at hmul

/-- Determinant of the dual Gram matrix: `(dualGram B).det = (B.det ^ 2)⁻¹`. -/
theorem det_dualGram {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    (dualGram B).det = (B.det ^ 2)⁻¹ := by
  have hdet := congrArg Matrix.det (mul_transpose_mul_dualGram hB)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_one] at hdet
  exact eq_inv_of_mul_eq_one_right hdet

/-- Positivity of the determinant of the dual Gram matrix when `B.det ≠ 0`. -/
theorem det_dualGram_pos {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    0 < (dualGram B).det := by
  rw [det_dualGram hB]
  exact inv_pos.mpr (sq_pos_of_ne_zero hB)

private lemma orthogonal_mul_inv {Q B : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hB : B.det ≠ 0) :
    (Q * B)⁻¹ = B⁻¹ * Qᵀ := Matrix.inv_eq_left_inv (by
  have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q B, hQQ, Matrix.one_mul,
    Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)])

/-- Left $\mathrm{O}(d, \mathbb{R})$-invariance of the dual Gram matrix: `G(Q * B) = G(B)`. -/
theorem dualGram_orthogonal_mul {Q B : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hB : B.det ≠ 0) :
    dualGram (Q * B) = dualGram B := by
  have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  rw [dualGram_def, orthogonal_mul_inv hQ hB, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q B⁻¹ᵀ, hQQ, Matrix.one_mul, dualGram_def]

/-- Double-coset transformation law: for `Q ∈ O(d, ℝ)`, `B.det ≠ 0`, and `U.det ≠ 0`,
`G(Q * B * U) = U⁻¹ * G(B) * U⁻¹ᵀ`. -/
theorem dualGram_mul_orthogonal_mul {Q B U : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hB : B.det ≠ 0) (hU : U.det ≠ 0) :
    dualGram (Q * B * U) = U⁻¹ * dualGram B * U⁻¹ᵀ := by
  have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  have hQBU_inv : (Q * B * U)⁻¹ = U⁻¹ * (Q * B)⁻¹ := Matrix.inv_eq_left_inv (by
    rw [orthogonal_mul_inv hQ hB]
    calc U⁻¹ * (B⁻¹ * Qᵀ) * (Q * B * U)
        = U⁻¹ * (B⁻¹ * ((Qᵀ * Q) * B)) * U := by simp only [Matrix.mul_assoc]
      _ = U⁻¹ * (B⁻¹ * B) * U := by rw [hQQ, Matrix.one_mul]
      _ = U⁻¹ * U := by rw [Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU))
  rw [dualGram_def, hQBU_inv, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Q * B)⁻¹ (Q * B)⁻¹ᵀ U⁻¹ᵀ, ← dualGram_def, dualGram_orthogonal_mul hQ hB,
    ← Matrix.mul_assoc]

end DualGram

/-! ### Double-coset classification of isometry classes and spectral invariance -/

section IsometryClassification

variable {d : ℕ}

private def latticeGLZIsometry {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (U : GL (Fin d) ℤ)
    (hAB : A = (Q : Matrix (Fin d) (Fin d) ℝ) * B * (U : Matrix (Fin d) (Fin d) ℤ).map Int.cast) :
    TauCeti.RiemannianIsometry (TorusModel d) (TorusModel d) (LatticeFlatTorus hA)
      (LatticeFlatTorus hB) :=
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let Φ_diff : LatticeFlatTorus hA ≃ₘ^∞⟮TorusModel d, TorusModel d⟯ LatticeFlatTorus hB :=
    { toFun := fun z ↦ WithMetric.toWithMetric (latticeFlatMetric hB) (U • z.ofWithMetric)
      invFun := fun w ↦ WithMetric.toWithMetric (latticeFlatMetric hA) (U⁻¹ • w.ofWithMetric)
      left_inv := fun z ↦ by simp
      right_inv := fun w ↦ by simp
      contMDiff_toFun := WithMetric.contMDiff_toWithMetric.comp
        ((contMDiff_const_smul U).comp WithMetric.contMDiff_ofWithMetric)
      contMDiff_invFun := WithMetric.contMDiff_toWithMetric.comp
        ((contMDiff_const_smul U⁻¹).comp WithMetric.contMDiff_ofWithMetric) }
  { toDiffeomorph := Φ_diff
    inner_mfderiv' := fun z v w ↦ by
      let U_R : Matrix (Fin d) (Fin d) ℝ := (U : Matrix (Fin d) (Fin d) ℤ).map Int.cast
      have hsmul := AddCircle.hasMFDerivAt_generalLinearGroup_smul 1 U z.ofWithMetric
      have hcomp : HasMFDerivAt (TorusModel d) (TorusModel d) Φ_diff z
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin U_R)) := by
        have h1 := (WithMetric.hasMFDerivAt_toWithMetric (g := latticeFlatMetric hB)
          (U • z.ofWithMetric)).comp z (hsmul.comp z (WithMetric.hasMFDerivAt_ofWithMetric z))
        exact h1.congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
      have hmf (u : TangentSpace (TorusModel d) z) :
          (mfderiv (TorusModel d) (TorusModel d) Φ_diff z u : Fin d → ℝ) =
            U_R *ᵥ (u : Fin d → ℝ) := by
        rw [hcomp.mfderiv]; exact Matrix.mulVecLin_apply U_R u
      rw [inner_latticeTorus hB, inner_latticeTorus hA, hmf v, hmf w]
      let v' : Fin d → ℝ := v
      let w' : Fin d → ℝ := w
      have hQ : (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ * (Q : Matrix (Fin d) (Fin d) ℝ) = 1 :=
        (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp Q.property
      have hAv : A *ᵥ v' = (Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ (B *ᵥ (U_R *ᵥ v')) := by
        rw [hAB]; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]; rfl
      have hAw : A *ᵥ w' = (Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ (B *ᵥ (U_R *ᵥ w')) := by
        rw [hAB]; simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]; rfl
      change (B *ᵥ (U_R *ᵥ v')) ⬝ᵥ (B *ᵥ (U_R *ᵥ w')) = (A *ᵥ v') ⬝ᵥ (A *ᵥ w')
      rw [hAv, hAw]
      conv_rhs =>
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
          one_mulVec] }

private def latticeTranslation {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (c : UnitAddTorus (Fin d)) :
    TauCeti.RiemannianIsometry (TorusModel d) (TorusModel d) (LatticeFlatTorus hB)
      (LatticeFlatTorus hB) :=
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let τ_diff : LatticeFlatTorus hB ≃ₘ^∞⟮TorusModel d, TorusModel d⟯ LatticeFlatTorus hB :=
    { toFun := fun z ↦ WithMetric.toWithMetric (latticeFlatMetric hB) (z.ofWithMetric + c)
      invFun := fun z ↦ WithMetric.toWithMetric (latticeFlatMetric hB) (z.ofWithMetric - c)
      left_inv := fun z ↦ by simp
      right_inv := fun z ↦ by simp
      contMDiff_toFun := WithMetric.contMDiff_toWithMetric.comp
        (contMDiff_pi_iff.2 fun i ↦
          ((contMDiff_apply (i := i)).comp WithMetric.contMDiff_ofWithMetric).add contMDiff_const)
      contMDiff_invFun := WithMetric.contMDiff_toWithMetric.comp
        (contMDiff_pi_iff.2 fun i ↦
          ((contMDiff_apply (i := i)).comp WithMetric.contMDiff_ofWithMetric).sub contMDiff_const) }
  { toDiffeomorph := τ_diff
    inner_mfderiv' := fun z v w ↦ by
      have hpi : HasMFDerivAt (TorusModel d) (TorusModel d) (fun y : UnitAddTorus (Fin d) ↦ y + c)
          z.ofWithMetric (ContinuousLinearMap.id ℝ (Fin d → ℝ)) := by
        have hcoord : ∀ i : Fin d, HasMFDerivAt (TorusModel d) 𝓘(ℝ)
            (fun y : UnitAddTorus (Fin d) ↦ y i + c i) z.ofWithMetric
            (ContinuousLinearMap.proj (R := ℝ) i) := fun i ↦ by
          have hadd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : AddCircle (1 : ℝ) ↦ t + c i)
              (z.ofWithMetric i) (ContinuousLinearMap.id ℝ ℝ) := by
            have hdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (· + c i) (z.ofWithMetric i) :=
              ((contMDiffAt_id (I := 𝓘(ℝ))).add contMDiffAt_const).mdifferentiableAt one_ne_zero
            have hd := hdiff.hasMFDerivAt
            rwa [AddCircle.mfderiv_add_right] at hd
          exact (hadd.comp z.ofWithMetric
            (TauCeti.hasMFDerivAt_apply i z.ofWithMetric)).congr_mfderiv
            (ContinuousLinearMap.id_comp _)
        exact (TauCeti.hasMFDerivAt_pi hcoord).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
      have hcomp : HasMFDerivAt (TorusModel d) (TorusModel d) τ_diff z
          (ContinuousLinearMap.id ℝ (TangentSpace (TorusModel d) z)) :=
        ((WithMetric.hasMFDerivAt_toWithMetric (g := latticeFlatMetric hB)
          (z.ofWithMetric + c)).comp z
          (hpi.comp z (WithMetric.hasMFDerivAt_ofWithMetric z))).congr_mfderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl)
      rw [inner_latticeTorus hB, inner_latticeTorus hB, hcomp.mfderiv]
      rfl }

private lemma latticeTranslation_apply {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0)
    (c : UnitAddTorus (Fin d)) (z : LatticeFlatTorus hB) :
    (latticeTranslation hB c z).ofWithMetric = z.ofWithMetric + c := rfl

private lemma linear_orthogonal_of_contDiff_inner
    {Psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hPsi0 : Psi 0 = 0)
    (hPsi_smooth : ContDiff ℝ ∞ Psi)
    (hPsi_inner : ∀ x u v : EuclideanSpace ℝ (Fin d),
      ⟪fderiv ℝ Psi x u, fderiv ℝ Psi x v⟫_ℝ = ⟪u, v⟫_ℝ) :
    ∃ Q' : Matrix.orthogonalGroup (Fin d) ℝ,
      Psi = mulVecEuclideanCLM (Q' : Matrix (Fin d) (Fin d) ℝ) := by
  let g := fderiv ℝ Psi
  have hg_diff : Differentiable ℝ g :=
    (hPsi_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hsnd_zero : ∀ x : EuclideanSpace ℝ (Fin d), fderiv ℝ g x = 0 := fun x ↦ by
    have hdiff_eval (u : EuclideanSpace ℝ (Fin d)) :
        HasFDerivAt (fun y ↦ g y u) ((fderiv ℝ g x).flip u) x := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        (hg_diff x).hasFDerivAt.clm_apply (hasFDerivAt_const u x)
    have hderiv_const (w u v : EuclideanSpace ℝ (Fin d)) :
        ⟪fderiv ℝ g x w u, g x v⟫_ℝ + ⟪g x u, fderiv ℝ g x w v⟫_ℝ = 0 := by
      have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪g y u, g y v⟫_ℝ) =
          fun _ ↦ ⟪u, v⟫_ℝ := funext fun y ↦ hPsi_inner y u v
      have hzero : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪g y u, g y v⟫_ℝ) x = 0 := by
        rw [hfun]
        exact (hasFDerivAt_const ⟪u, v⟫_ℝ x).fderiv
      have hf1 := ((hdiff_eval u).inner ℝ (hdiff_eval v)).fderiv
      have hf1_w := DFunLike.congr_fun (hzero.symm.trans hf1) w
      simp only [zero_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.flip_apply] at hf1_w
      linarith [real_inner_comm (g x u) (fderiv ℝ g x w v)]
    have hsymm : ∀ a b : EuclideanSpace ℝ (Fin d), fderiv ℝ g x a b = fderiv ℝ g x b a :=
      (hPsi_smooth.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    have hortho (w u v : EuclideanSpace ℝ (Fin d)) : ⟪fderiv ℝ g x w u, g x v⟫_ℝ = 0 := by
      have h1 := hderiv_const w u v
      have h2 := hderiv_const u v w
      have h3 := hderiv_const v w u
      rw [hsymm u w] at h2
      rw [hsymm v w, hsymm v u] at h3
      have hc1 : ⟪g x u, fderiv ℝ g x w v⟫_ℝ = ⟪fderiv ℝ g x w v, g x u⟫_ℝ := real_inner_comm _ _
      have hc2 : ⟪g x v, fderiv ℝ g x w u⟫_ℝ = ⟪fderiv ℝ g x w u, g x v⟫_ℝ := real_inner_comm _ _
      have hc3 : ⟪g x w, fderiv ℝ g x u v⟫_ℝ = ⟪fderiv ℝ g x u v, g x w⟫_ℝ := real_inner_comm _ _
      linarith
    have hinj : Injective (g x) := fun a b hab ↦ by
      have hsq : ‖g x (a - b)‖ ^ 2 = ‖a - b‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hPsi_inner]
      rw [map_sub, hab, sub_self, norm_zero, zero_pow two_ne_zero] at hsq
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm))
    ext w u
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj) (fderiv ℝ g x w u)
    have hv' : (g x) v = fderiv ℝ g x w u := hv
    have h0 := hortho w u v
    rw [hv', inner_self_eq_zero] at h0
    simp [h0]
  have hg_const : ∀ x, g x = g 0 := fun x ↦ is_const_of_fderiv_eq_zero hg_diff hsnd_zero x 0
  have hPsi_lin : ∀ x, Psi x = g 0 x := fun x ↦ by
    have hdiff_sub : Differentiable ℝ (fun y ↦ Psi y - g 0 y) :=
      (hPsi_smooth.differentiable (by simp)).sub (g 0).differentiable
    have hf0 : ∀ y, fderiv ℝ (fun z ↦ Psi z - g 0 z) y = 0 := fun y ↦ by
      have hd := ((hPsi_smooth.differentiable (by simp) y).hasFDerivAt.sub
        (g 0).hasFDerivAt).fderiv
      change fderiv ℝ (fun z ↦ Psi z - g 0 z) y = fderiv ℝ Psi y - g 0 at hd
      exact hd.trans (by change g y - g 0 = 0; rw [hg_const y, sub_self])
    have hc := is_const_of_fderiv_eq_zero hdiff_sub hf0 x 0
    simp only [map_zero, hPsi0, sub_zero] at hc
    exact sub_eq_zero.mp hc
  let Q' : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ (g 0 (EuclideanSpace.single j 1)).ofLp i
  have hQ'_mulVec : ∀ x : EuclideanSpace ℝ (Fin d), g 0 x = mulVecEuclideanCLM Q' x := fun x ↦ by
    have hx : x = ∑ j : Fin d, x.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    ext i
    conv_lhs => rw [hx, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      mulVecEuclideanCLM_ofLp, Matrix.mulVec, dotProduct, Q', Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hQ'_orth : Q' ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner := hPsi_inner 0 (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    change ⟪g 0 (EuclideanSpace.single i 1), g 0 (EuclideanSpace.single j 1)⟫_ℝ = _ at hinner
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [Q', Matrix.of_apply, dotProduct, PiLp.ofLp_single, Pi.single_apply, eq_comm,
      mul_comm] using hinner
  exact ⟨⟨Q', hQ'_orth⟩, funext fun x ↦ (hPsi_lin x).trans (hQ'_mulVec x)⟩

private lemma exists_orthogonal_lift_of_isometry_zero {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (Φ : TauCeti.RiemannianIsometry (TorusModel d) (TorusModel d)
      (LatticeFlatTorus hA) (LatticeFlatTorus hB))
    (hΦ0 : Φ (WithMetric.toWithMetric (latticeFlatMetric hA) 0) =
      WithMetric.toWithMetric (latticeFlatMetric hB) 0) :
    ∃ (Q' : Matrix.orthogonalGroup (Fin d) ℝ) (U : Matrix (Fin d) (Fin d) ℤ),
      latticeCoveringMapLift hB ∘ mulVecEuclideanCLM (Q' : Matrix (Fin d) (Fin d) ℝ) =
        Φ ∘ latticeCoveringMapLift hA ∧
      U.map Int.cast = B⁻¹ * (Q' : Matrix (Fin d) (Fin d) ℝ) * A := by
  let f : C(EuclideanSpace ℝ (Fin d), UnitAddTorus (Fin d)) :=
    ⟨fun x ↦ (Φ (latticeCoveringMapLift hA x)).ofWithMetric,
      WithMetric.continuous_ofWithMetric.comp
        (Φ.toDiffeomorph.continuous.comp (contMDiff_latticeCoveringMapLift hA ∞).continuous)⟩
  have hf0 : latticeCoveringMap B 0 = f 0 := by
    change latticeCoveringMap B 0 = (Φ (latticeCoveringMapLift hA 0)).ofWithMetric
    rw [latticeCoveringMap_zero, latticeCoveringMapLift_def, latticeCoveringMap_zero, hΦ0,
      WithMetric.ofWithMetric_toWithMetric]
  obtain ⟨Psi, ⟨hPsi0, hPsi_lift⟩, _⟩ :=
    existsUnique_continuousMap_lift_latticeCoveringMap hB f 0 0 hf0
  have hlift : latticeCoveringMapLift hB ∘ Psi = Φ ∘ latticeCoveringMapLift hA := funext fun x ↦
    WithMetric.ofWithMetric_injective (by
      have hfx := congrFun hPsi_lift x
      dsimp only [f, ContinuousMap.coe_mk, Function.comp_apply] at hfx
      simpa only [Function.comp_apply, ofWithMetric_latticeCoveringMapLift] using hfx)
  have hPsi_smooth : ContDiff ℝ ∞ Psi := by
    rw [← contMDiff_iff_contDiff]
    intro x
    have hloc := isLocalDiffeomorph_latticeCoveringMapLift hB ∞ (Psi x)
    have hev : (hloc.localInverse ∘ Φ ∘ latticeCoveringMapLift hA) =ᶠ[𝓝 x] Psi := by
      have hcomp_ev : (hloc.localInverse ∘ latticeCoveringMapLift hB) ∘ Psi =ᶠ[𝓝 x] Psi :=
        Psi.continuous.continuousAt.tendsto.eventually hloc.localInverse_eventuallyEq_left
      simpa only [Function.comp_assoc, hlift] using hcomp_ev
    have hmd_loc : ContMDiffAt (TorusModel d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
        hloc.localInverse (Φ (latticeCoveringMapLift hA x)) := by
      rw [show Φ (latticeCoveringMapLift hA x) = latticeCoveringMapLift hB (Psi x) from
        (congrFun hlift x).symm]
      exact hloc.contMDiffAt_localInverse
    exact (hmd_loc.comp x (Φ.toDiffeomorph.contMDiff.contMDiffAt.comp x
      (contMDiff_latticeCoveringMapLift hA ∞).contMDiffAt)).congr_of_eventuallyEq hev.symm
  have hPsi_inner : ∀ x u v : EuclideanSpace ℝ (Fin d),
      ⟪fderiv ℝ Psi x u, fderiv ℝ Psi x v⟫_ℝ = ⟪u, v⟫_ℝ := fun x u v ↦ by
    have hchain (w : EuclideanSpace ℝ (Fin d)) :
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
          (latticeCoveringMapLift hB) (Psi x) (fderiv ℝ Psi x w) =
        mfderiv (TorusModel d) (TorusModel d) Φ (latticeCoveringMapLift hA x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
            (latticeCoveringMapLift hA) x w) := by
      have h1 := mfderiv_comp x
        ((contMDiff_latticeCoveringMapLift hB ∞).mdifferentiableAt (by simp))
        (hPsi_smooth.differentiable (by simp) x).mdifferentiableAt
      have h2 := mfderiv_comp x (Φ.mdifferentiableAt _)
        ((contMDiff_latticeCoveringMapLift hA ∞).mdifferentiableAt (by simp))
      have hmf : fderiv ℝ (Psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x w =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Psi x w := by
        rw [mfderiv_eq_fderiv]; rfl
      rw [hmf]
      have hcomp_eq : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
            (latticeCoveringMapLift hB ∘ Psi) x w : Fin d → ℝ) =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
            (Φ ∘ latticeCoveringMapLift hA) x w :=
        congrArg (fun F : EuclideanSpace ℝ (Fin d) → LatticeFlatTorus hB ↦
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) F x w : Fin d → ℝ)) hlift
      exact ((DFunLike.congr_fun h1 w).symm.trans hcomp_eq).trans (DFunLike.congr_fun h2 w)
    have hB_in := (isLocalRiemannianIsometry_latticeCoveringMapLift hB).inner_mfderiv
      (Psi x) (fderiv ℝ Psi x u) (fderiv ℝ Psi x v)
    have hΦ_in := Φ.inner_mfderiv (latticeCoveringMapLift hA x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMapLift hA) x u)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMapLift hA) x v)
    have hA_in := (isLocalRiemannianIsometry_latticeCoveringMapLift hA).inner_mfderiv x u v
    have hB_eq : inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
          (latticeCoveringMapLift hB) (Psi x) (fderiv ℝ Psi x u))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
            (latticeCoveringMapLift hB) (Psi x) (fderiv ℝ Psi x v)) =
        inner ℝ (mfderiv (TorusModel d) (TorusModel d) Φ (latticeCoveringMapLift hA x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d) (latticeCoveringMapLift hA) x u))
          (mfderiv (TorusModel d) (TorusModel d) Φ (latticeCoveringMapLift hA x)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (TorusModel d)
              (latticeCoveringMapLift hA) x v)) := by
      rw [inner_latticeTorus hB, inner_latticeTorus hB, hchain u, hchain v]
    exact (hB_in.symm.trans hB_eq).trans (hΦ_in.trans hA_in)
  obtain ⟨Q', hPsi_Q'⟩ := linear_orthogonal_of_contDiff_inner hPsi0 hPsi_smooth hPsi_inner
  have hU_ex : ∀ i j : Fin d, ∃ z : ℤ,
      (B⁻¹ * (Q' : Matrix (Fin d) (Fin d) ℝ) * A) i j = (z : ℝ) := fun i j ↦ by
    let e_j : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    have hA_zero : latticeCoveringMap A (mulVecEuclideanCLM A e_j) = 0 := by
      rw [latticeCoveringMap_mulVec_of_det_ne_zero hA]
      ext m
      simp only [ofEuclidean_apply, e_j, PiLp.ofLp_single, Pi.single_apply, Pi.zero_apply]
      split_ifs
      · exact (QuotientAddGroup.eq_zero_iff _).2 ⟨1, by simp⟩
      · simp
    have hB_zero : latticeCoveringMap B
        (mulVecEuclideanCLM (Q' : Matrix (Fin d) (Fin d) ℝ) (mulVecEuclideanCLM A e_j)) = 0 := by
      have h1 := congrFun hlift (mulVecEuclideanCLM A e_j)
      simp only [Function.comp_apply, hPsi_Q'] at h1
      have h2 := congrArg WithMetric.ofWithMetric h1
      rw [ofWithMetric_latticeCoveringMapLift, latticeCoveringMapLift_def, hA_zero] at h2
      rw [h2, hΦ0, WithMetric.ofWithMetric_toWithMetric]
    have hi : ((B⁻¹ *ᵥ ((Q' : Matrix (Fin d) (Fin d) ℝ) *ᵥ (A *ᵥ e_j.ofLp))) i : UnitAddCircle) =
        0 := by
      simpa [latticeCoveringMap_apply] using congrFun hB_zero i
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hi)
    refine ⟨z, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hz
    calc (B⁻¹ * (Q' : Matrix (Fin d) (Fin d) ℝ) * A) i j
        = ((B⁻¹ * (Q' : Matrix (Fin d) (Fin d) ℝ) * A) *ᵥ e_j.ofLp) i := by
          simp [Matrix.mulVec, dotProduct, e_j]
      _ = (B⁻¹ *ᵥ ((Q' : Matrix (Fin d) (Fin d) ℝ) *ᵥ (A *ᵥ e_j.ofLp))) i := by
          rw [Matrix.mul_assoc B⁻¹ (Q' : Matrix (Fin d) (Fin d) ℝ) A, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
      _ = z := hz.symm
  choose U_mat hU_mat using hU_ex
  exact ⟨Q', Matrix.of U_mat, by simpa only [hPsi_Q'] using hlift,
    by ext i j; simp [hU_mat i j]⟩

/-- **Double-coset classification of lattice flat torus isometries:**
$(\mathbb{T}^d, g_A)$ and $(\mathbb{T}^d, g_B)$ are Riemannian isometric if and only if
$A = Q B U$ for some $Q \in \mathrm{O}(d, \mathbb{R})$ and $U \in \mathrm{GL}_d(\mathbb{Z})$. -/
theorem nonempty_riemannianIsometry_latticeTorus_iff {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Nonempty (TauCeti.RiemannianIsometry (TorusModel d) (TorusModel d)
      (LatticeFlatTorus hA) (LatticeFlatTorus hB)) ↔
      ∃ (Q : Matrix.orthogonalGroup (Fin d) ℝ) (U : GL (Fin d) ℤ),
        A = (Q : Matrix (Fin d) (Fin d) ℝ) * B * (U : Matrix (Fin d) (Fin d) ℤ).map Int.cast := by
  constructor
  · rintro ⟨Ψ⟩
    let c : UnitAddTorus (Fin d) :=
      -(Ψ (WithMetric.toWithMetric (latticeFlatMetric hA) 0)).ofWithMetric
    let Ψ₀ := Ψ.trans (latticeTranslation hB c)
    have hΨ₀0 : Ψ₀ (WithMetric.toWithMetric (latticeFlatMetric hA) 0) =
        WithMetric.toWithMetric (latticeFlatMetric hB) 0 := by
      apply WithMetric.ofWithMetric_injective
      rw [TauCeti.RiemannianIsometry.trans_apply, latticeTranslation_apply]
      simp [c]
    have hΨ₀_symm0 : Ψ₀.symm (WithMetric.toWithMetric (latticeFlatMetric hB) 0) =
        WithMetric.toWithMetric (latticeFlatMetric hA) 0 := by
      rw [← hΨ₀0, Ψ₀.symm_apply_apply]
    obtain ⟨Q', U_mat, hlift₁, hU⟩ := exists_orthogonal_lift_of_isometry_zero hA hB Ψ₀ hΨ₀0
    obtain ⟨R', V_mat, hlift₂, hV⟩ :=
      exists_orthogonal_lift_of_isometry_zero hB hA Ψ₀.symm hΨ₀_symm0
    let fA : C(EuclideanSpace ℝ (Fin d), UnitAddTorus (Fin d)) :=
      ⟨latticeCoveringMap A, continuous_latticeCoveringMap A⟩
    obtain ⟨_, _, huniqA⟩ := existsUnique_continuousMap_lift_latticeCoveringMap hA fA 0 0 rfl
    let L₁ : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) :=
      ⟨mulVecEuclideanCLM ((R' : Matrix (Fin d) (Fin d) ℝ) * (Q' : Matrix (Fin d) (Fin d) ℝ)),
        (mulVecEuclideanCLM _).continuous⟩
    have hL₁_eq : L₁ = ContinuousMap.id _ := by
      have h1 : L₁ 0 = 0 ∧ latticeCoveringMap A ∘ L₁ = fA := by
        refine ⟨(mulVecEuclideanCLM _).map_zero, funext fun x ↦ ?_⟩
        rw [Function.comp_apply, show L₁ x = mulVecEuclideanCLM R' (mulVecEuclideanCLM Q' x) by
          simp [L₁, mulVecEuclideanCLM_mul]]
        have hcomp := congrFun hlift₂ (mulVecEuclideanCLM Q' x)
        simp only [Function.comp_apply] at hcomp
        rw [show latticeCoveringMapLift hB (mulVecEuclideanCLM Q' x) =
            Ψ₀ (latticeCoveringMapLift hA x) from congrFun hlift₁ x,
          Ψ₀.symm_apply_apply] at hcomp
        simpa only [fA, ContinuousMap.coe_mk, ofWithMetric_latticeCoveringMapLift] using
          congrArg WithMetric.ofWithMetric hcomp
      exact (huniqA L₁ h1).trans (huniqA _ ⟨rfl, rfl⟩).symm
    have hRQ' : (R' : Matrix (Fin d) (Fin d) ℝ) * (Q' : Matrix (Fin d) (Fin d) ℝ) = 1 := by
      ext i j
      have hpt := congrFun (congrArg
        (fun (F : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))) ↦
          fun x ↦ (F x).ofLp i) hL₁_eq) (EuclideanSpace.single j (1 : ℝ))
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [L₁, Matrix.mulVec, dotProduct] using hpt
    have hQR' : (Q' : Matrix (Fin d) (Fin d) ℝ) * (R' : Matrix (Fin d) (Fin d) ℝ) = 1 := by
      have hQ'inv := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp Q'.property
      calc (Q' : Matrix (Fin d) (Fin d) ℝ) * (R' : Matrix (Fin d) (Fin d) ℝ)
          = (Q' : Matrix (Fin d) (Fin d) ℝ) * (R' : Matrix (Fin d) (Fin d) ℝ) *
              ((Q' : Matrix (Fin d) (Fin d) ℝ) * (Q' : Matrix (Fin d) (Fin d) ℝ)ᵀ) := by
            rw [hQ'inv, Matrix.mul_one]
        _ = (Q' : Matrix (Fin d) (Fin d) ℝ) * ((R' : Matrix (Fin d) (Fin d) ℝ) *
              (Q' : Matrix (Fin d) (Fin d) ℝ)) * (Q' : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRQ', Matrix.mul_one, hQ'inv]
    have hinj_map : Injective (fun M : Matrix (Fin d) (Fin d) ℤ ↦ M.map (Int.cast : ℤ → ℝ)) :=
      Matrix.map_injective Int.cast_injective
    have hmap_mul (M N : Matrix (Fin d) (Fin d) ℤ) :
        (M * N).map (Int.cast : ℤ → ℝ) = M.map Int.cast * N.map Int.cast := by
      ext i j; simp [Matrix.mul_apply]
    have hmap_one : (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
      ext i j; simp [Matrix.one_apply, apply_ite]
    have hVU : V_mat * U_mat = 1 := by
      apply hinj_map
      dsimp only
      rw [hmap_mul, hmap_one, hV, hU]
      calc (A⁻¹ * (R' : Matrix (Fin d) (Fin d) ℝ) * B) *
            (B⁻¹ * (Q' : Matrix (Fin d) (Fin d) ℝ) * A)
          = A⁻¹ * (R' : Matrix (Fin d) (Fin d) ℝ) * (B * B⁻¹) *
              (Q' : Matrix (Fin d) (Fin d) ℝ) * A := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * ((R' : Matrix (Fin d) (Fin d) ℝ) * (Q' : Matrix (Fin d) (Fin d) ℝ)) * A := by
            rw [Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRQ', Matrix.mul_one, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)]
    have hUV : U_mat * V_mat = 1 := by
      apply hinj_map
      dsimp only
      rw [hmap_mul, hmap_one, hU, hV]
      calc (B⁻¹ * (Q' : Matrix (Fin d) (Fin d) ℝ) * A) *
            (A⁻¹ * (R' : Matrix (Fin d) (Fin d) ℝ) * B)
          = B⁻¹ * (Q' : Matrix (Fin d) (Fin d) ℝ) * (A * A⁻¹) *
              (R' : Matrix (Fin d) (Fin d) ℝ) * B := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * ((Q' : Matrix (Fin d) (Fin d) ℝ) * (R' : Matrix (Fin d) (Fin d) ℝ)) * B := by
            rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hQR', Matrix.mul_one, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)]
    let U : GL (Fin d) ℤ := ⟨U_mat, V_mat, hUV, hVU⟩
    refine ⟨R', U, ?_⟩
    calc A = ((R' : Matrix (Fin d) (Fin d) ℝ) * (Q' : Matrix (Fin d) (Fin d) ℝ)) * A := by
          rw [hRQ', Matrix.one_mul]
      _ = (R' : Matrix (Fin d) (Fin d) ℝ) * (B * B⁻¹) *
            (Q' : Matrix (Fin d) (Fin d) ℝ) * A := by
          rw [Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.mul_one]
      _ = (R' : Matrix (Fin d) (Fin d) ℝ) * B *
            (B⁻¹ * (Q' : Matrix (Fin d) (Fin d) ℝ) * A) := by simp only [Matrix.mul_assoc]
      _ = (R' : Matrix (Fin d) (Fin d) ℝ) * B * (U : Matrix (Fin d) (Fin d) ℤ).map Int.cast := by
          rw [← hU]
  · rintro ⟨Q, U, hAB⟩
    exact ⟨latticeGLZIsometry hA hB Q U hAB⟩

/-- Any smooth Riemannian isometry `LatticeFlatTorus hA ≃ LatticeFlatTorus hB` preserves `|det|`. -/
theorem abs_det_eq_of_riemannianIsometry_latticeTorus {A B : Matrix (Fin d) (Fin d) ℝ}
    {hA : A.det ≠ 0} {hB : B.det ≠ 0}
    (Φ : TauCeti.RiemannianIsometry (TorusModel d) (TorusModel d)
      (LatticeFlatTorus hA) (LatticeFlatTorus hB)) :
    |A.det| = |B.det| := by
  have hvol : TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hA) Set.univ =
      TauCeti.riemannianVolume (TorusModel d) (LatticeFlatTorus hB) Set.univ := by
    have hpre := Φ.measurePreserving_riemannianVolume.measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    simpa only [Set.preimage_univ] using hpre
  rw [riemannianVolume_latticeFlatTorus_univ hA, riemannianVolume_latticeFlatTorus_univ hB] at hvol
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg A.det) (abs_nonneg B.det)).mp hvol

/-- Smooth Riemannian isometry invariance of Laplace–Beltrami eigenvalues on lattice flat tori. -/
theorem laplaceEigenvalue_eq_of_riemannianIsometry_latticeTorus {A B : Matrix (Fin d) (Fin d) ℝ}
    {hA : A.det ≠ 0} {hB : B.det ≠ 0}
    (Φ : TauCeti.RiemannianIsometry (TorusModel d) (TorusModel d)
      (LatticeFlatTorus hA) (LatticeFlatTorus hB)) (k : ℕ) :
    laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hA) k =
      laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k :=
  TauCeti.Manifold.laplaceEigenvalue_eq_of_isometry Φ k

/-- Smooth Riemannian isometry invariance of spectral gaps on lattice flat tori. -/
theorem spectralGap_eq_of_riemannianIsometry_latticeTorus {A B : Matrix (Fin d) (Fin d) ℝ}
    {hA : A.det ≠ 0} {hB : B.det ≠ 0}
    (Φ : TauCeti.RiemannianIsometry (TorusModel d) (TorusModel d)
      (LatticeFlatTorus hA) (LatticeFlatTorus hB)) (i : ℕ) :
    spectralGap (TorusModel d) (LatticeFlatTorus hA) i =
      spectralGap (TorusModel d) (LatticeFlatTorus hB) i :=
  TauCeti.Manifold.spectralGap_eq_of_isometry Φ i

end IsometryClassification

/-! ### Rectangular and two-dimensional hexagonal lattice examples -/

section RectHexExamples

/-- Total Riemannian volume of a rectangular lattice flat torus `B = diag(ℓ₁, …, ℓ_d)` with
positive side lengths `ℓ i > 0`. -/
theorem riemannianTotalVolume_latticeTorus_diagonal {d : ℕ} {ℓ : Fin d → ℝ}
    (hℓ : ∀ i, 0 < ℓ i)
    (hdiag : (Matrix.diagonal ℓ).det ≠ 0 := by
      rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hℓ i).ne') :
    TauCeti.riemannianTotalVolume (TorusModel d) (LatticeFlatTorus hdiag) = ∏ i, ℓ i := by
  rw [riemannianTotalVolume_latticeFlatTorus, Matrix.det_diagonal,
    abs_of_pos (Finset.prod_pos fun i _ ↦ hℓ i)]

/-- Dual Gram matrix of a nonsingular diagonal matrix `B = diag(ℓ₁, …, ℓ_d)`. -/
theorem dualGram_diagonal {d : ℕ} {ℓ : Fin d → ℝ} (hℓ : ∀ i, ℓ i ≠ 0) :
    dualGram (Matrix.diagonal ℓ) = Matrix.diagonal (fun i ↦ (ℓ i ^ 2)⁻¹) := by
  have hinv : (Matrix.diagonal ℓ)⁻¹ = Matrix.diagonal (fun i ↦ (ℓ i)⁻¹) :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply, inv_mul_cancel₀ (hℓ _)])
  rw [dualGram_def, hinv, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rw [← sq, inv_pow]

/-- The unimodular two-dimensional hexagonal lattice matrix
$B_{\mathrm{hex}} = \sqrt{2/\sqrt{3}} \begin{pmatrix} 1 & 1/2 \\ 0 & \sqrt{3}/2 \end{pmatrix}$. -/
def hexLatticeMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.sqrt (2 / Real.sqrt 3) •
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else 1 / 2)
      else (if j = 0 then 0 else Real.sqrt 3 / 2)

/-- Unfolding formula for `UnitAddTorus.hexLatticeMatrix`. -/
theorem hexLatticeMatrix_def :
    hexLatticeMatrix = Real.sqrt (2 / Real.sqrt 3) •
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else 1 / 2)
        else (if j = 0 then 0 else Real.sqrt 3 / 2) := (rfl)

/-- Entrywise evaluation of `UnitAddTorus.hexLatticeMatrix`. -/
@[simp]
theorem hexLatticeMatrix_apply (i j : Fin 2) :
    hexLatticeMatrix i j = Real.sqrt (2 / Real.sqrt 3) *
      (if i = 0 then (if j = 0 then 1 else 1 / 2)
      else (if j = 0 then 0 else Real.sqrt 3 / 2)) := (rfl)

/-- The hexagonal lattice matrix `hexLatticeMatrix` is unimodular (`det = 1`). -/
theorem det_hexLatticeMatrix : hexLatticeMatrix.det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [hexLatticeMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero,
    sub_zero]
  have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [← mul_assoc, Real.mul_self_sqrt (div_nonneg (by norm_num) h3_pos.le)]
  field_simp [h3_pos.ne']

/-- Total Riemannian area of the hexagonal flat $2$-torus is `1`. -/
theorem riemannianTotalVolume_hexLatticeMatrix
    (hHex : hexLatticeMatrix.det ≠ 0 := by rw [det_hexLatticeMatrix]; exact one_ne_zero) :
    TauCeti.riemannianTotalVolume (TorusModel 2) (LatticeFlatTorus hHex) = 1 := by
  rw [riemannianTotalVolume_latticeFlatTorus, det_hexLatticeMatrix, abs_one]

/-- The unit-area hexagonal flat $2$-torus is not Riemannian isometric to the unit square
$2$-torus `LatticeFlatTorus (1 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem not_nonempty_riemannianIsometry_hexLatticeMatrix_one :
    ¬ Nonempty (TauCeti.RiemannianIsometry (TorusModel 2) (TorusModel 2)
      (LatticeFlatTorus (B := hexLatticeMatrix) (by rw [det_hexLatticeMatrix]; exact one_ne_zero))
      (LatticeFlatTorus (B := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by simp))) := by
  rw [nonempty_riemannianIsometry_latticeTorus_iff]
  rintro ⟨Q, U, hAB⟩
  let U_R : Matrix (Fin 2) (Fin 2) ℝ := (U : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast
  have hgram : hexLatticeMatrixᵀ * hexLatticeMatrix = U_Rᵀ * U_R := by
    have hQ : (Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (Q : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp Q.property
    calc hexLatticeMatrixᵀ * hexLatticeMatrix
        = ((Q : Matrix (Fin 2) (Fin 2) ℝ) * 1 * U_R)ᵀ *
            ((Q : Matrix (Fin 2) (Fin 2) ℝ) * 1 * U_R) := by rw [← hAB]
      _ = U_Rᵀ * ((Q : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (Q : Matrix (Fin 2) (Fin 2) ℝ)) * U_R := by
          simp only [Matrix.mul_one, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U_Rᵀ * U_R := by rw [hQ, Matrix.mul_one]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hgram
  have hlhs : (hexLatticeMatrixᵀ * hexLatticeMatrix) 0 0 = 2 / Real.sqrt 3 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, hexLatticeMatrix_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, mul_one, mul_zero, add_zero]
    exact Real.mul_self_sqrt (div_nonneg (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).le)
  let m : ℤ := (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ^ 2 + (U : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ^ 2
  have hrhs : (U_Rᵀ * U_R) 0 0 = (m : ℝ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [U_R, Matrix.transpose_apply, Matrix.map_apply, m]
    push_cast
    ring
  rw [hlhs, hrhs] at h00
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hmul : (m : ℝ) * Real.sqrt 3 = 2 := by rw [← h00, div_mul_cancel₀ _ h3_ne]
  have hsq : (m : ℝ) ^ 2 * 3 = 4 := by
    calc (m : ℝ) ^ 2 * 3 = ((m : ℝ) * Real.sqrt 3) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
      _ = 4 := by rw [hmul]; norm_num
  have hint : 3 * m ^ 2 = 4 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  have hm_le : m ≤ 1 := by nlinarith
  have hm_ge : -1 ≤ m := by nlinarith
  interval_cases m <;> omega

end RectHexExamples

end UnitAddTorus
