module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.ModelDecoupling
public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.HessianSpectrum

/-!
# Perturbed `C³` Hypersurface Decoupling via Pramanik–Seeger Scale Induction

Establishes the Pramanik–Seeger `C³` scale induction reducing nondegenerate normalized `C³`
perturbed phases on level-`M` grids to `bourgainDemeter_modelQuadratic_lp`.

## Main declarations

* `MeasureTheory.IsNormalizedC3Phase`: predicate for a normalized `C³` phase `(φ, G, H)` of
  signature `s` and cubic defect `η` on `U ⊆ ℝ^m`, with non-vacuity witnesses
  `MeasureTheory.isNormalizedC3Phase_modelQuadPhase` and
  `MeasureTheory.exists_not_isNormalizedC3Phase_fin2`.
* `MeasureTheory.isNormalizedC3Phase_rescale`: affine parabolic rescaling of `C³`
  Taylor/Hessian-Lipschitz phases.
* `MeasureTheory.affinePhaseCLE`, `MeasureTheory.tsupport_fourier_affinePhase_pullback`: parabolic
  frequency-rescaling equivalence and Fourier support transformation.
* `MeasureTheory.pramanikSeeger_grid_decoupling`: `C³` perturbed decoupling on level-`M` grids with
  fixed aperture `4` and factor `C_ps * M^ε * M^(m * (1/2 - 1/p))`.
-/

open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Pointwise SchwartzMap

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

section PramanikSeeger

/-- Explicit double-sum expansion of `⟪u, matMulLp H v⟫`. -/
lemma real_inner_matMulLp_eq_sum {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, matMulLp H v⟫ = ∑ i : Fin m, ∑ j : Fin m, H i j * v j * u i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matMulLp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (∑ j : Fin m, H i j * v.ofLp j) * u i = _
  rw [Finset.sum_mul]

/-- Symmetry of the bilinear form `⟪u, matMulLp H v⟫` for a symmetric matrix `H`. -/
lemma real_inner_matMulLp_symm {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsSymm)
    (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, matMulLp H v⟫ = ⟪v, matMulLp H u⟫ := by
  rw [real_inner_matMulLp_eq_sum, real_inner_matMulLp_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : H j i = H i j := congrFun (congrFun hH i) j
  rw [hij]; ring

/-- Normalized `C³` phase `(φ, G, H)` of signature `s` and cubic defect `η` on `U ⊆ ℝ^m`
containing `0`: `φ(0) = 0`, `G(0) = 0`, `H(0) = J_s`, `H(y)` is symmetric on `U`, and on `U`
the second-order Taylor remainder is `≤ η ‖y - y₀‖³` while `H` is `η`-Lipschitz. -/
def IsNormalizedC3Phase (m s : ℕ) (η : ℝ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (H : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  0 ∈ U ∧ φ 0 = 0 ∧ G 0 = 0 ∧
    (∀ u v, ⟪u, matMulLp (H 0) v⟫ = ⟪modelQuadInvolution m s u, v⟫) ∧
    (∀ y ∈ U, (H y).IsSymm) ∧
    (∀ y₀ ∈ U, ∀ y ∈ U,
      |φ y - φ y₀ - G y₀ (y - y₀) - (1 / 2 : ℝ) * ⟪y - y₀, matMulLp (H y₀) (y - y₀)⟫| ≤
        η * ‖y - y₀‖ ^ 3) ∧
    (∀ y₀ ∈ U, ∀ y ∈ U, ∀ u v,
      |⟪u, matMulLp (H y) v⟫ - ⟪u, matMulLp (H y₀) v⟫| ≤ η * ‖y - y₀‖ * ‖u‖ * ‖v‖)

/-- Characterization of `IsNormalizedC3Phase` in terms of its seven defining conditions. -/
@[grind =]
lemma isNormalizedC3Phase_iff {m s : ℕ} {η : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {H : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} :
    IsNormalizedC3Phase m s η U φ G H ↔
      0 ∈ U ∧ φ 0 = 0 ∧ G 0 = 0 ∧
        (∀ u v, ⟪u, matMulLp (H 0) v⟫ = ⟪modelQuadInvolution m s u, v⟫) ∧
        (∀ y ∈ U, (H y).IsSymm) ∧
        (∀ y₀ ∈ U, ∀ y ∈ U,
          |φ y - φ y₀ - G y₀ (y - y₀) - (1 / 2 : ℝ) * ⟪y - y₀, matMulLp (H y₀) (y - y₀)⟫| ≤
            η * ‖y - y₀‖ ^ 3) ∧
        (∀ y₀ ∈ U, ∀ y ∈ U, ∀ u v,
          |⟪u, matMulLp (H y) v⟫ - ⟪u, matMulLp (H y₀) v⟫| ≤ η * ‖y - y₀‖ * ‖u‖ * ‖v‖) :=
  Iff.rfl

/-- Deviation of a normalized `C³` phase from the model quadratic phase `modelQuadPhase m s`. -/
lemma IsNormalizedC3Phase.abs_sub_modelQuadPhase {m s : ℕ} {η : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {H : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (h : IsNormalizedC3Phase m s η U φ G H) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ U) :
    |φ y - modelQuadPhase m s y| ≤ η * ‖y‖ ^ 3 := by
  have h1 := h.2.2.2.2.2.1 0 h.1 y hy
  rw [h.2.1, h.2.2.1, sub_zero, zero_apply, sub_zero, sub_zero, h.2.2.2.1 y y] at h1
  simpa [modelQuadPhase_eq_half_inner] using h1

/-- Positive non-vacuity witness: the model quadratic phase `modelQuadPhase m s`, equipped with its
gradient `y ↦ innerSL ℝ (modelQuadInvolution m s y)` and constant diagonal Hessian
`Matrix.diagonal (modelQuadSign m s)`, satisfies `IsNormalizedC3Phase m s η U` for every `η ≥ 0`
and every set `U` containing `0`. -/
theorem isNormalizedC3Phase_modelQuadPhase (m s : ℕ) {η : ℝ} (hη : 0 ≤ η)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : (0 : EuclideanSpace ℝ (Fin m)) ∈ U) :
    IsNormalizedC3Phase m s η U (modelQuadPhase m s)
      (fun y ↦ innerSL ℝ (modelQuadInvolution m s y))
      (fun _ ↦ Matrix.diagonal (modelQuadSign m s)) := by
  have hmat : ∀ v : EuclideanSpace ℝ (Fin m),
      matMulLp (Matrix.diagonal (modelQuadSign m s)) v = modelQuadInvolution m s v := by
    intro v
    ext i
    simp [matMulLp_apply, Matrix.mulVec_diagonal, modelQuadInvolution_apply]
  refine ⟨hU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [modelQuadPhase_eq_half_inner]
  · simp
  · intro u v
    rw [hmat v, modelQuadInvolution_selfAdj]
  · intro _ _
    exact Matrix.isSymm_diagonal _
  · intro y₀ _ y _
    have hadd : modelQuadPhase m s y =
        modelQuadPhase m s y₀ + ⟪modelQuadInvolution m s y₀, y - y₀⟫ +
          modelQuadPhase m s (y - y₀) := by
      simpa [add_sub_cancel] using modelQuadPhase_add m s y₀ (y - y₀)
    have hrem : modelQuadPhase m s y - modelQuadPhase m s y₀ -
        innerSL ℝ (modelQuadInvolution m s y₀) (y - y₀) -
        (1 / 2 : ℝ) *
          ⟪y - y₀, matMulLp (Matrix.diagonal (modelQuadSign m s)) (y - y₀)⟫ = 0 := by
      rw [hadd, innerSL_apply_apply, hmat (y - y₀), ← modelQuadInvolution_selfAdj,
        ← modelQuadPhase_eq_half_inner]
      ring
    rw [hrem, abs_zero]
    positivity
  · intro y₀ _ y _ u v
    rw [sub_self, abs_zero]
    positivity

/-- Negative non-vacuity witness: on `ℝ²`, there exists a smooth phase failing
`IsNormalizedC3Phase` (for instance, the constant phase `φ = 1` fails `φ 0 = 0`). -/
theorem exists_not_isNormalizedC3Phase_fin2 :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      ¬ IsNormalizedC3Phase 2 2 1 Set.univ φ G H := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun h ↦ ?_⟩
  have h0 : (1 : ℝ) = 0 := h.2.1
  norm_num at h0

/-- Affine parabolic rescaling of any `C³` Taylor/Hessian-Lipschitz phase around an anchor `c₀ ∈ U`
with diagonalizing map `T` (`Tᵀ H(c₀) T = J_s`, `‖T u‖ ≤ C_T ‖u‖`) and horizontal scale `ρ > 0`:
produces a normalized `C³` phase of defect `η_new ≥ C_T^3 * ρ * η_old`. -/
theorem isNormalizedC3Phase_rescale {m s : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {H : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {c₀ : EuclideanSpace ℝ (Fin m)} (hc₀ : c₀ ∈ U)
    (T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    {C_T ρ η_old η_new : ℝ} (hρ : 0 < ρ) (hCT : 0 ≤ C_T) (hη : 0 ≤ η_old)
    (hscale : C_T ^ 3 * ρ * η_old ≤ η_new)
    (hdiag : ∀ u v, ⟪T u, matMulLp (H c₀) (T v)⟫ = ⟪modelQuadInvolution m s u, v⟫)
    (hT : ∀ u, ‖T u‖ ≤ C_T * ‖u‖)
    (hsymm : ∀ x ∈ U, (H x).IsSymm)
    (htaylor : ∀ x₀ ∈ U, ∀ x ∈ U,
      |φ x - φ x₀ - G x₀ (x - x₀) - (1 / 2 : ℝ) * ⟪x - x₀, matMulLp (H x₀) (x - x₀)⟫| ≤
        η_old * ‖x - x₀‖ ^ 3)
    (hlip : ∀ x₀ ∈ U, ∀ x ∈ U, ∀ u v,
      |⟪u, matMulLp (H x) v⟫ - ⟪u, matMulLp (H x₀) v⟫| ≤ η_old * ‖x - x₀‖ * ‖u‖ * ‖v‖) :
    ∃ (G' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
      (H' : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ),
      IsNormalizedC3Phase m s η_new {y | c₀ + ρ • T y ∈ U}
        (fun y ↦ ρ⁻¹ ^ 2 * (φ (c₀ + ρ • T y) - φ c₀ - G c₀ (ρ • T y))) G' H' := by
  let E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun y ↦ c₀ + ρ • T y
  let G' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun y ↦
    ρ⁻¹ • ((G (E y) - G c₀).comp T.toContinuousLinearMap)
  let H' : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ := fun y ↦
    Matrix.of fun i j ↦
      ⟪T (EuclideanSpace.single i 1), matMulLp (H (E y)) (T (EuclideanSpace.single j 1))⟫
  have hE0 : E 0 = c₀ := by simp [E]
  have hE_sub : ∀ y y₀, E y - E y₀ = ρ • T (y - y₀) := fun y y₀ ↦ by
    dsimp [E]; rw [map_sub, smul_sub]; abel
  have hH'_inner : ∀ y u v, ⟪u, matMulLp (H' y) v⟫ = ⟪T u, matMulLp (H (E y)) (T v)⟫ := by
    intro y u v
    have hbasis : ∀ w : EuclideanSpace ℝ (Fin m),
        w = ∑ i : Fin m, w i • EuclideanSpace.single i (1 : ℝ) := fun w ↦ by
      ext j
      simp [EuclideanSpace.single, Pi.single_apply]
    have hTu : T u = ∑ i : Fin m, u i • T (EuclideanSpace.single i (1 : ℝ)) := by
      conv_lhs => rw [hbasis u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ map_smul T (u i) _
    have hTv : T v = ∑ j : Fin m, v j • T (EuclideanSpace.single j (1 : ℝ)) := by
      conv_lhs => rw [hbasis v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ map_smul T (v j) _
    rw [real_inner_matMulLp_eq_sum, hTu, hTv, matMulLp_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [matMulLp_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    change ⟪T (EuclideanSpace.single i 1),
      matMulLp (H (E y)) (T (EuclideanSpace.single j 1))⟫ * v j * u i = _
    ring
  refine ⟨G', H', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [E] using hc₀
  · simp
  · simp [G', hE0]
  · intro u v; rw [hH'_inner, hE0, hdiag]
  · intro y hy
    ext i j
    simp only [Matrix.transpose_apply, H', Matrix.of_apply]
    exact real_inner_matMulLp_symm (hsymm (E y) hy) _ _
  · intro y₀ hy₀ y hy
    set d := y - y₀
    have hGd : G' y₀ d = ρ⁻¹ ^ 2 * (G (E y₀) (ρ • T d) - G c₀ (ρ • T d)) := by
      simp only [G', smul_apply, ContinuousLinearMap.comp_apply,
        sub_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul, map_smul]
      field_simp [hρ.ne']
    have hlin : G c₀ (ρ • T y) - G c₀ (ρ • T y₀) = G c₀ (ρ • T d) := by
      rw [← map_sub, ← smul_sub, ← map_sub]
    have hquad : ⟪d, matMulLp (H' y₀) d⟫ =
        ρ⁻¹ ^ 2 * ⟪ρ • T d, matMulLp (H (E y₀)) (ρ • T d)⟫ := by
      rw [hH'_inner, matMulLp_smul, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial]
      field_simp [hρ.ne']
    have hfact : ρ⁻¹ ^ 2 * (φ (E y) - φ c₀ - G c₀ (ρ • T y)) -
          ρ⁻¹ ^ 2 * (φ (E y₀) - φ c₀ - G c₀ (ρ • T y₀)) - G' y₀ d -
          (1 / 2 : ℝ) * ⟪d, matMulLp (H' y₀) d⟫ =
        ρ⁻¹ ^ 2 * (φ (E y) - φ (E y₀) - G (E y₀) (E y - E y₀) -
          (1 / 2 : ℝ) * ⟪E y - E y₀, matMulLp (H (E y₀)) (E y - E y₀)⟫) := by
      rw [hGd, hquad, hE_sub y y₀]
      have hsub := congrArg (fun t ↦ ρ⁻¹ ^ 2 * t) hlin
      linarith
    rw [hfact, abs_mul, abs_of_nonneg (sq_nonneg ρ⁻¹)]
    calc ρ⁻¹ ^ 2 * |φ (E y) - φ (E y₀) - G (E y₀) (E y - E y₀) -
            (1 / 2 : ℝ) * ⟪E y - E y₀, matMulLp (H (E y₀)) (E y - E y₀)⟫|
        ≤ ρ⁻¹ ^ 2 * (η_old * ‖E y - E y₀‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (htaylor (E y₀) hy₀ (E y) hy) (sq_nonneg ρ⁻¹)
      _ ≤ ρ⁻¹ ^ 2 * (η_old * (ρ * (C_T * ‖d‖)) ^ 3) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hη) (sq_nonneg ρ⁻¹)
          rw [hE_sub y y₀, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hT d) hρ.le) 3
      _ = (C_T ^ 3 * ρ * η_old) * ‖d‖ ^ 3 := by
          have hρ2 : ρ⁻¹ ^ 2 * ρ ^ 3 = ρ := by field_simp [hρ.ne']
          calc ρ⁻¹ ^ 2 * (η_old * (ρ * (C_T * ‖d‖)) ^ 3)
              = (ρ⁻¹ ^ 2 * ρ ^ 3) * (C_T ^ 3 * η_old * ‖d‖ ^ 3) := by ring
            _ = ρ * (C_T ^ 3 * η_old * ‖d‖ ^ 3) := by rw [hρ2]
            _ = (C_T ^ 3 * ρ * η_old) * ‖d‖ ^ 3 := by ring
      _ ≤ η_new * ‖d‖ ^ 3 := mul_le_mul_of_nonneg_right hscale (pow_nonneg (norm_nonneg d) 3)
  · intro y₀ hy₀ y hy u v
    rw [hH'_inner, hH'_inner]
    calc |⟪T u, matMulLp (H (E y)) (T v)⟫ - ⟪T u, matMulLp (H (E y₀)) (T v)⟫|
        ≤ η_old * ‖E y - E y₀‖ * ‖T u‖ * ‖T v‖ := hlip (E y₀) hy₀ (E y) hy (T u) (T v)
      _ ≤ η_old * (ρ * (C_T * ‖y - y₀‖)) * (C_T * ‖u‖) * (C_T * ‖v‖) := by
          have hE_le : ‖E y - E y₀‖ ≤ ρ * (C_T * ‖y - y₀‖) := by
            rw [hE_sub y y₀, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
            exact mul_le_mul_of_nonneg_left (hT (y - y₀)) hρ.le
          have h1 := mul_le_mul_of_nonneg_left hE_le hη
          have h2 := mul_le_mul h1 (hT u) (norm_nonneg _) (by positivity)
          exact mul_le_mul h2 (hT v) (norm_nonneg _) (by positivity)
      _ = (C_T ^ 3 * ρ * η_old) * ‖y - y₀‖ * ‖u‖ * ‖v‖ := by ring
      _ ≤ η_new * ‖y - y₀‖ * ‖u‖ * ‖v‖ := by
          have hnn : 0 ≤ ‖y - y₀‖ * ‖u‖ * ‖v‖ := by positivity
          calc (C_T ^ 3 * ρ * η_old) * ‖y - y₀‖ * ‖u‖ * ‖v‖
              = (C_T ^ 3 * ρ * η_old) * (‖y - y₀‖ * ‖u‖ * ‖v‖) := by ring
            _ ≤ η_new * (‖y - y₀‖ * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_right hscale hnn
            _ = η_new * ‖y - y₀‖ * ‖u‖ * ‖v‖ := by ring

/-- Parabolic frequency-rescaling linear equivalence `(y, t) ↦ (ρ • T y, L(ρ • T y) + ρ^2 * t)`
in `ℝ^(m + 1)`. -/
noncomputable def affinePhaseCLE {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (L_lin : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  let le : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := fun ξ ↦
        let u := hypersurfaceHorizProj ξ
        liftHoriz (ρ • T u) (L_lin (ρ • T u) + ρ ^ 2 * ξ (Fin.last m))
      invFun := fun ζ ↦
        let u := hypersurfaceHorizProj ζ
        liftHoriz (ρ⁻¹ • T.symm u) (ρ⁻¹ ^ 2 * (ζ (Fin.last m) - L_lin u))
      map_add' := fun a b ↦ by
        have hproj : hypersurfaceHorizProj (a + b) =
            hypersurfaceHorizProj a + hypersurfaceHorizProj b := rfl
        simp only [hproj, map_add, smul_add, PiLp.add_apply, mul_add, liftHoriz_add]
        congr 1; ring
      map_smul' := fun c a ↦ by
        have hproj : hypersurfaceHorizProj (c • a) = c • hypersurfaceHorizProj a := rfl
        simp only [hproj, map_smul, smul_comm ρ c, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply, liftHoriz_smul]
        congr 1; ring
      left_inv := fun ξ ↦ by
        dsimp only
        simp only [hypersurfaceHorizProj_liftHoriz, liftHoriz_last, map_smul,
          ContinuousLinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul,
          add_sub_cancel_left]
        have hρ2 : ρ⁻¹ ^ 2 * ρ ^ 2 = 1 := by field_simp [hρ.ne']
        rw [← mul_assoc, hρ2, one_mul, liftHoriz_proj]
      right_inv := fun ζ ↦ by
        dsimp only
        simp only [hypersurfaceHorizProj_liftHoriz, liftHoriz_last, map_smul,
          ContinuousLinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
        have hρ2 : ρ ^ 2 * ρ⁻¹ ^ 2 = 1 := by field_simp [hρ.ne']
        rw [← mul_assoc, hρ2, one_mul, add_sub_cancel, liftHoriz_proj] }
  le.toContinuousLinearEquiv

/-- Evaluation formula for the parabolic frequency-rescaling equivalence `affinePhaseCLE`. -/
@[simp]
lemma affinePhaseCLE_apply {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (L_lin : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    affinePhaseCLE T L_lin hρ ξ =
      liftHoriz (ρ • T (hypersurfaceHorizProj ξ))
        (L_lin (ρ • T (hypersurfaceHorizProj ξ)) + ρ ^ 2 * ξ (Fin.last m)) := rfl

/-- Inverse evaluation formula for `(affinePhaseCLE T L_lin hρ).symm`. -/
@[simp]
lemma affinePhaseCLE_symm_apply {m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (L_lin : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ζ : EuclideanSpace ℝ (Fin (m + 1))) :
    (affinePhaseCLE T L_lin hρ).symm ζ =
      liftHoriz (ρ⁻¹ • T.symm (hypersurfaceHorizProj ζ))
        (ρ⁻¹ ^ 2 * (ζ (Fin.last m) - L_lin (hypersurfaceHorizProj ζ))) := rfl

/-- Pulling back a Schwartz function's Fourier support via `(affinePhaseCLE T (G c₀) hρ).symm`
and shift `-b₀` transforms `hypersurfaceVerticalNbhd φ δ_v Ω` into
`hypersurfaceVerticalNbhd φ' (ρ⁻¹ ^ 2 * δ_v) {y | c₀ + ρ • T y ∈ Ω}`. -/
lemma tsupport_fourier_affinePhase_pullback {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (G₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (c₀ : EuclideanSpace ℝ (Fin m))
    (T : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    {ρ δ_v : ℝ} (hρ : 0 < ρ) {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {g : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hg : tsupport (𝓕 (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd φ δ_v Ω) :
    tsupport (𝓕 (schwartzFreqAffine (affinePhaseCLE T G₀ hρ).symm
        (-(affinePhaseCLE T G₀ hρ).symm (liftHoriz c₀ (φ c₀))) g :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd
        (fun y ↦ ρ⁻¹ ^ 2 * (φ (c₀ + ρ • T y) - φ c₀ - G₀ (ρ • T y)))
        (ρ⁻¹ ^ 2 * δ_v) {y | c₀ + ρ • T y ∈ Ω} := by
  let A := affinePhaseCLE T G₀ hρ
  let b₀ := liftHoriz c₀ (φ c₀)
  intro η hη
  rw [tsupport_fourier_schwartzFreqAffine] at hη
  rcases hη with ⟨ζ, hζ, rfl⟩
  have hζ_mem := hg hζ
  have hmap : A.symm ζ + -A.symm b₀ = A.symm (ζ - b₀) := by rw [map_sub]; abel
  dsimp only
  change A.symm ζ + -A.symm b₀ ∈ _
  rw [hmap]
  set x : EuclideanSpace ℝ (Fin m) := hypersurfaceHorizProj ζ
  have hproj_sub : hypersurfaceHorizProj (ζ - b₀) = x - c₀ := by
    ext i; simp [x, b₀]
  have hlast_sub : (ζ - b₀) (Fin.last m) = ζ (Fin.last m) - φ c₀ := by
    simp [b₀]
  have hy_eq : hypersurfaceHorizProj (A.symm (ζ - b₀)) = ρ⁻¹ • T.symm (x - c₀) := by
    simp [A, hproj_sub]
  have hx_eq : c₀ + ρ • T (hypersurfaceHorizProj (A.symm (ζ - b₀))) = x := by
    rw [hy_eq, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
      mul_inv_cancel₀ hρ.ne', one_smul]
    abel
  refine ⟨?_, ?_⟩
  · change c₀ + ρ • T (hypersurfaceHorizProj (A.symm (ζ - b₀))) ∈ Ω
    rw [hx_eq]; exact hζ_mem.1
  · have hlast : (A.symm (ζ - b₀)) (Fin.last m) =
        ρ⁻¹ ^ 2 * (ζ (Fin.last m) - φ c₀ - G₀ (x - c₀)) := by
      simp [A, hproj_sub, hlast_sub]
    have hρT : ρ • T (hypersurfaceHorizProj (A.symm (ζ - b₀))) = x - c₀ := by
      rw [hy_eq, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
        mul_inv_cancel₀ hρ.ne', one_smul]
    dsimp only
    rw [hlast, hx_eq, hρT]
    have hdiff : ρ⁻¹ ^ 2 * (ζ (Fin.last m) - φ c₀ - G₀ (x - c₀)) -
        ρ⁻¹ ^ 2 * (φ x - φ c₀ - G₀ (x - c₀)) = ρ⁻¹ ^ 2 * (ζ (Fin.last m) - φ x) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (sq_nonneg ρ⁻¹)]
    exact mul_le_mul_of_nonneg_left hζ_mem.2 (sq_nonneg ρ⁻¹)

/-- Exact invariance of `lintegral`-form `ℓ^p(L^p)` decoupling under `schwartzFreqAffine`. -/
lemma decoupling_schwartzFreqAffine_lintegral_iff {ι : Type*} {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : 0 < p) (C : ℝ≥0∞)
    (s : Finset ι) (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (∫⁻ x, ‖∑ c ∈ s, (schwartzFreqAffine A b (f c) :
        EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
        C * (∑ c ∈ s, ∫⁻ x, ‖(schwartzFreqAffine A b (f c) :
          EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p) ^ (1 / p) ↔
      (∫⁻ x, ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
        C * (∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hconv : ∀ (g : EuclideanSpace ℝ (Fin d) → ℂ), Continuous g →
      eLpNorm g (ENNReal.ofReal p) volume = (∫⁻ x, ‖g x‖ₑ ^ p) ^ (1 / p) := fun g hg ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg.aestronglyMeasurable, hpr]
  have hconv_pow : ∀ (g : EuclideanSpace ℝ (Fin d) → ℂ), Continuous g →
      eLpNorm g (ENNReal.ofReal p) volume ^ p = ∫⁻ x, ‖g x‖ₑ ^ p := fun g hg ↦ by
    rw [hconv g hg, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hiff := decoupling_schwartzFreqAffine_iff A b (ENNReal.ofReal p) hp C s f
  have hsum1 : (∑ c ∈ s, (schwartzFreqAffine A b (f c) : EuclideanSpace ℝ (Fin d) → ℂ)) =
      fun x ↦ ∑ c ∈ s, (schwartzFreqAffine A b (f c) : EuclideanSpace ℝ (Fin d) → ℂ) x := by
    ext x; simp
  have hsum2 : (∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) =
      fun x ↦ ∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x := by
    ext x; simp
  have hc1 : Continuous (∑ c ∈ s,
      (schwartzFreqAffine A b (f c) : EuclideanSpace ℝ (Fin d) → ℂ)) := by
    have heq : (∑ c ∈ s, (schwartzFreqAffine A b (f c) : EuclideanSpace ℝ (Fin d) → ℂ)) =
        ((∑ c ∈ s, schwartzFreqAffine A b (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) := by ext x; simp
    rw [heq]; exact (∑ c ∈ s, schwartzFreqAffine A b (f c)).continuous
  have hc2 : Continuous (∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) := by
    have heq : (∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) =
        ((∑ c ∈ s, f c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) := by ext x; simp
    rw [heq]; exact (∑ c ∈ s, f c).continuous
  rw [hconv _ hc1, hconv _ hc2] at hiff
  simp_rw [hsum1, hsum2] at hiff
  have hr1 : ∑ c ∈ s, eLpNorm (schwartzFreqAffine A b (f c) : EuclideanSpace ℝ (Fin d) → ℂ)
        (ENNReal.ofReal p) volume ^ p =
      ∑ c ∈ s, ∫⁻ x, ‖(schwartzFreqAffine A b (f c) : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p :=
    Finset.sum_congr rfl fun c _ ↦ hconv_pow _ (schwartzFreqAffine A b (f c)).continuous
  have hr2 : ∑ c ∈ s, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ p =
      ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p :=
    Finset.sum_congr rfl fun c _ ↦ hconv_pow _ (f c).continuous
  rwa [hr1, hr2] at hiff

/-- A Schwartz function whose Fourier transform has empty support vanishes identically. -/
lemma schwartz_eq_zero_of_tsupport_fourier_eq_empty {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (h : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)) = ∅) : f = 0 := by
  have hFc0 : 𝓕 f = 0 := by
    ext ξ
    rw [SchwartzMap.fourier_coe]
    exact image_eq_zero_of_notMem_tsupport fun hξ ↦ Set.notMem_empty ξ (h ▸ hξ)
  have hinv := congrArg 𝓕⁻ hFc0
  simpa [FourierTransform.fourierInv_fourier_eq] using hinv

/-- Finite-sum Fourier support inclusion into the union of piece supports (requires no closedness
hypothesis on the enclosing set). -/
lemma tsupport_fourier_sum_subset_biUnion {ι : Type*} {n : ℕ} (s : Finset ι)
    (g : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    tsupport (𝓕 ((∑ c ∈ s, g c : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      EuclideanSpace ℝ (Fin n) → ℂ)) ⊆
      ⋃ c ∈ s, tsupport (𝓕 (g c : EuclideanSpace ℝ (Fin n) → ℂ)) :=
  hpTsupport_fourierSumSubset s g (s.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_tsupport _)
    fun _ hc ↦ Set.subset_biUnion_of_mem (u := fun c ↦
      tsupport (𝓕 (g c : EuclideanSpace ℝ (Fin n) → ℂ))) hc

/-- `gridIdx` is a left inverse to `gridCenter`. -/
lemma gridIdx_gridCenter {m L : ℕ} (hL : 0 < L) (τ : Fin m → Fin (2 * L)) :
    gridIdx m L hL (gridCenter m L τ) = τ := by
  ext i
  have hLr : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  change min (2 * L - 1) ⌊(L : ℝ) * (gridCenter m L τ i + 1)⌋₊ = (τ i).val
  rw [gridCenter_apply]
  have hval : (L : ℝ) * (-1 + ((τ i : ℝ) + 1 / 2) / (L : ℝ) + 1) = (τ i : ℝ) + 1 / 2 := by
    field_simp [hLr.ne']; ring
  rw [hval]
  have hfl : ⌊(τ i : ℝ) + 1 / 2⌋₊ = (τ i).val := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  rw [hfl, min_eq_right]
  have hlt := (τ i).isLt
  omega

/-- Euclidean norm bound from a coordinatewise `ℓ∞` bound on `ℝ^m`. -/
lemma hpNorm_le_sqrt_mul_ofAbsLe {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} {r : ℝ}
    (hr : 0 ≤ r) (hx : ∀ i : Fin m, |x i| ≤ r) :
    ‖x‖ ≤ Real.sqrt (m : ℝ) * r := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * r) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ i : Fin m, (x i) ^ 2
        ≤ ∑ _i : Fin m, r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (x i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = (m : ℝ) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [norm_nonneg x, Real.sqrt_nonneg (m : ℝ), mul_nonneg (Real.sqrt_nonneg (m : ℝ)) hr]

/-- Single level-`L` bucket reduction in the Pramanik–Seeger induction: rescales all level-`M`
pieces in bucket `τ` around an anchor `c₀` via `perturbed_involution_diagonalize` and
`isNormalizedC3Phase_rescale`, re-bins onto the level-`M / L` grid with fiber multiplicity
`≤ (64 * m + 1) ^ m`, and invokes the level-`M / L` inductive hypothesis. -/
private lemma pramanikSeeger_step_rebin {m s L M : ℕ} (hm : 1 ≤ m) (hs : s ≤ m)
    (hL_pos : 0 < L) (hL_big : 64 * m + 1 ≤ L) (hM_ge : 2 * L ≤ M)
    {η₀ p D' : ℝ} (hη₀_pos : 0 < η₀) (hη₀_1 : η₀ * Real.sqrt (m : ℝ) ≤ 1 / 4) (hp : 2 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {H : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (hφ : IsNormalizedC3Phase m s η₀ U φ G H)
    (f : (Fin m → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hsupp : ∀ a : Fin m → Fin (2 * M),
      tsupport (𝓕 (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd φ (4 * ((M : ℝ)⁻¹) ^ 2)
          (U ∩ unitFreqCube m ∩ hypersurfaceCube (gridCenter m M a) (4 * (M : ℝ)⁻¹)))
    (hIH : ∀ (U' : Set (EuclideanSpace ℝ (Fin m)))
      (φ' : EuclideanSpace ℝ (Fin m) → ℝ)
      (G' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
      (H' : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ),
      IsNormalizedC3Phase m s η₀ U' φ' G' H' →
      ∀ (g : (Fin m → Fin (2 * (M / L))) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        (∀ b, tsupport (𝓕 (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
          hypersurfaceVerticalNbhd φ' (4 * (((M / L : ℕ) : ℝ)⁻¹) ^ 2)
            (U' ∩ unitFreqCube m ∩
              hypersurfaceCube (gridCenter m (M / L) b) (4 * ((M / L : ℕ) : ℝ)⁻¹))) →
        (∫⁻ x, ‖∑ b : Fin m → Fin (2 * (M / L)),
            (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
          ENNReal.ofReal D' *
            (∑ b : Fin m → Fin (2 * (M / L)),
              ∫⁻ x, ‖(g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p))
    (τ : Fin m → Fin (2 * L)) :
    let bucket := Finset.univ.filter fun a : Fin m → Fin (2 * M) ↦
      gridIdx m L hL_pos (gridCenter m M a) = τ
    ∫⁻ x, ‖∑ a ∈ bucket, (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
      ENNReal.ofReal ((((64 * m + 1) ^ m : ℕ) : ℝ) * D') ^ p *
        ∑ a ∈ bucket, ∫⁻ x, ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
  classical
  intro bucket
  have hM_pos : 0 < M := by omega
  have hLr : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hsm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hsm_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have hsm_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have h1 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    simpa [Real.sqrt_sq (Nat.cast_nonneg m)] using Real.sqrt_le_sqrt h1
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  -- Every piece `f a` (`a ∈ bucket`) is supported horizontally in `U ∩ [-1,1]^m ∩ Q(c_τ, 4/L)`.
  have hbucket_cube : ∀ a ∈ bucket, ∀ x ∈ hypersurfaceCube (gridCenter m M a) (4 * (M : ℝ)⁻¹),
      x ∈ hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹) := by
    intro a ha x hx i
    have hidx : gridIdx m L hL_pos (gridCenter m M a) = τ := (Finset.mem_filter.mp ha).2
    have h1 := mem_gridCube_gridIdx hL_pos (gridCenter_mem_unitFreqCube hM_pos a) i
    rw [hidx] at h1
    have h2 := hx i
    have hLM : 2 * (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
    have hinv : (M : ℝ)⁻¹ ≤ (2 * (L : ℝ))⁻¹ := inv_anti₀ (by positivity) hLM
    have htri : |x i - gridCenter m L τ i| ≤
        |x i - gridCenter m M a i| + |gridCenter m M a i - gridCenter m L τ i| := by
      have heq : x i - gridCenter m L τ i =
          (x i - gridCenter m M a i) + (gridCenter m M a i - gridCenter m L τ i) := by ring
      rw [heq]; exact abs_add_le _ _
    have h2M : 4 * (M : ℝ)⁻¹ / 2 ≤ (L : ℝ)⁻¹ := by
      calc 4 * (M : ℝ)⁻¹ / 2 = 2 * (M : ℝ)⁻¹ := by ring
        _ ≤ 2 * (2 * (L : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = (L : ℝ)⁻¹ := by field_simp [hLr.ne']
    linarith [inv_pos.mpr hLr]
  set Ω_τ : Set (EuclideanSpace ℝ (Fin m)) :=
    U ∩ unitFreqCube m ∩ hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹)
  -- Trivial case: `Ω_τ = ∅`, so every `f a` (`a ∈ bucket`) vanishes identically.
  by_cases hne : Ω_τ.Nonempty
  swap
  · have hzero : ∀ a ∈ bucket, f a = 0 := fun a ha ↦ by
      refine schwartz_eq_zero_of_tsupport_fourier_eq_empty (f a) ?_
      rw [Set.eq_empty_iff_forall_notMem]
      intro ξ hξ
      have hmem := hsupp a hξ
      exact hne ⟨hypersurfaceHorizProj ξ,
        ⟨hmem.1.1, hbucket_cube a ha _ hmem.1.2⟩⟩
    have hsum0 : ∀ x, ∑ a ∈ bucket, (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x = 0 := fun x ↦
      Finset.sum_eq_zero fun a ha ↦ by rw [hzero a ha]; rfl
    simp_rw [hsum0, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos, lintegral_zero]
    exact bot_le
  -- Nonempty case: anchor at `c₀ ∈ Ω_τ`, diagonalize `H c₀`, and rescale with `ρ = 8 √m / L`.
  rcases hne with ⟨c₀, hc₀⟩
  have hc₀_U : c₀ ∈ U := hc₀.1.1
  have hc₀_norm : ‖c₀‖ ≤ Real.sqrt (m : ℝ) := by
    have h1 := hpNorm_le_sqrt_mul_ofAbsLe zero_le_one (mem_unitFreqCube_iff_abs_le.mp hc₀.1.2)
    simpa only [mul_one] using h1
  have hclose : ∀ u v, |⟪u, matMulLp (H c₀) v⟫ - ⟪modelQuadInvolution m s u, v⟫| ≤
      (1 / 4 : ℝ) * ‖u‖ * ‖v‖ := fun u v ↦ by
    rw [← hφ.2.2.2.1 u v]
    have hlip := hφ.2.2.2.2.2.2 0 hφ.1 c₀ hc₀_U u v
    rw [sub_zero] at hlip
    calc |⟪u, matMulLp (H c₀) v⟫ - ⟪u, matMulLp (H 0) v⟫|
        ≤ η₀ * ‖c₀‖ * ‖u‖ * ‖v‖ := hlip
      _ ≤ (η₀ * Real.sqrt (m : ℝ)) * (‖u‖ * ‖v‖) := by
          have h1 := mul_le_mul_of_nonneg_left hc₀_norm hη₀_pos.le
          have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg u) (norm_nonneg v))
          linarith
      _ ≤ (1 / 4 : ℝ) * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_right hη₀_1 (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      _ = (1 / 4 : ℝ) * ‖u‖ * ‖v‖ := by ring
  obtain ⟨T, hT_diag, hT_le, hTs_le⟩ :=
    perturbed_involution_diagonalize hs (hφ.2.2.2.2.1 c₀ hc₀_U) hclose
  let ρ : ℝ := 8 * Real.sqrt (m : ℝ) * (L : ℝ)⁻¹
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hscale_η : (2 : ℝ) ^ 3 * ρ * η₀ ≤ η₀ := by
    have h8ρ : (2 : ℝ) ^ 3 * ρ ≤ 1 := by
      dsimp [ρ]
      have hL_ge : (64 * (m : ℝ)) ≤ (L : ℝ) := by exact_mod_cast (by omega : 64 * m ≤ L)
      have h64 : 64 * Real.sqrt (m : ℝ) ≤ (L : ℝ) := by nlinarith
      calc (2 : ℝ) ^ 3 * (8 * Real.sqrt (m : ℝ) * (L : ℝ)⁻¹)
          = (64 * Real.sqrt (m : ℝ)) * (L : ℝ)⁻¹ := by ring
        _ ≤ (L : ℝ) * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h64 (inv_nonneg.mpr hLr.le)
        _ = 1 := mul_inv_cancel₀ hLr.ne'
    nlinarith
  obtain ⟨G', H', hφ'⟩ := isNormalizedC3Phase_rescale hc₀_U T hρ_pos (by norm_num : (0 : ℝ) ≤ 2)
    hη₀_pos.le hscale_η hT_diag hT_le hφ.2.2.2.2.1 hφ.2.2.2.2.2.1 hφ.2.2.2.2.2.2
  let M' : ℕ := M / L
  have hM'_pos : 0 < M' := Nat.div_pos (by omega) hL_pos
  have hM'r_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'_pos
  have hLM'_le : (L : ℝ) * (M' : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.mul_div_le M L
  have hM_lt_2LM' : (M : ℝ) ≤ 2 * (L : ℝ) * (M' : ℝ) := by
    have h1 : M < L * (M' + 1) := by
      have := Nat.lt_div_mul_add (a := M) hL_pos
      dsimp [M']; linarith
    have h2 : M' + 1 ≤ 2 * M' := by omega
    have h3 : M ≤ 2 * L * M' := by nlinarith
    exact_mod_cast h3
  have hL_div_M : (L : ℝ) * (M : ℝ)⁻¹ ≤ (M' : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hMr, inv_mul_eq_div, le_div_iff₀ hM'r_pos]
    exact hLM'_le
  -- Define rescaled pieces `h a` and re-binned level-`M'` pieces `g b`.
  let A_cle := affinePhaseCLE T (G c₀) hρ_pos
  let b₀ := liftHoriz c₀ (φ c₀)
  let h : (Fin m → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun a ↦ schwartzFreqAffine A_cle.symm (-A_cle.symm b₀) (f a)
  let y_ctr : (Fin m → Fin (2 * M)) → EuclideanSpace ℝ (Fin m) :=
    fun a ↦ ρ⁻¹ • T.symm (gridCenter m M a - c₀)
  have hy_ctr_cube : ∀ a ∈ bucket, y_ctr a ∈ unitFreqCube m := by
    intro a ha
    have ha_in : gridCenter m M a ∈ hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹) := by
      refine hbucket_cube a ha _ ?_
      intro i; simp only [sub_self, abs_zero]; positivity
    have hdiff : ∀ i, |(gridCenter m M a - c₀) i| ≤ 4 * (L : ℝ)⁻¹ := fun i ↦ by
      have h1 := ha_in i
      have h2 := hc₀.2 i
      have heq : (gridCenter m M a - c₀) i =
          (gridCenter m M a i - gridCenter m L τ i) - (c₀ i - gridCenter m L τ i) := by
        simp only [PiLp.sub_apply]; ring
      rw [heq]
      exact (abs_sub _ _).trans (by linarith)
    have hnorm : ‖y_ctr a‖ ≤ 1 := by
      dsimp [y_ctr]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
      have h1 := hTs_le (gridCenter m M a - c₀)
      have h2 := hpNorm_le_sqrt_mul_ofAbsLe (by positivity) hdiff
      calc ρ⁻¹ * ‖T.symm (gridCenter m M a - c₀)‖
          ≤ ρ⁻¹ * (2 * (Real.sqrt (m : ℝ) * (4 * (L : ℝ)⁻¹))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
              (inv_nonneg.mpr hρ_pos.le)
        _ = ρ⁻¹ * ρ := by dsimp [ρ]; ring
        _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
    rw [mem_unitFreqCube_iff_abs_le]
    intro i
    exact (PiLp.norm_apply_le (y_ctr a) i).trans hnorm
  let fiber : (Fin m → Fin (2 * M')) → Finset (Fin m → Fin (2 * M)) :=
    fun b ↦ bucket.filter fun a ↦ gridIdx m M' hM'_pos (y_ctr a) = b
  let g : (Fin m → Fin (2 * M')) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun b ↦ ∑ a ∈ fiber b, h a
  -- Verify Fourier support of `g b` matches the level-`M'` Pramanik–Seeger hypothesis.
  have hg_supp : ∀ b : Fin m → Fin (2 * M'),
      tsupport (𝓕 (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd
          (fun y ↦ ρ⁻¹ ^ 2 * (φ (c₀ + ρ • T y) - φ c₀ - G c₀ (ρ • T y)))
          (4 * ((M' : ℝ)⁻¹) ^ 2)
          ({y | c₀ + ρ • T y ∈ U} ∩ unitFreqCube m ∩
            hypersurfaceCube (gridCenter m M' b) (4 * (M' : ℝ)⁻¹)) := by
    intro b ξ hξ
    have hmem_u := tsupport_fourier_sum_subset_biUnion (fiber b) h hξ
    rw [Set.mem_iUnion₂] at hmem_u
    rcases hmem_u with ⟨a, ha_fib, hξ_a⟩
    have ha_buck : a ∈ bucket := (Finset.mem_filter.mp ha_fib).1
    have ha_idx : gridIdx m M' hM'_pos (y_ctr a) = b := (Finset.mem_filter.mp ha_fib).2
    have hpb := tsupport_fourier_affinePhase_pullback (G c₀) c₀ T hρ_pos (hsupp a) hξ_a
    set y : EuclideanSpace ℝ (Fin m) := hypersurfaceHorizProj ξ
    have hx_mem : c₀ + ρ • T y ∈
        U ∩ unitFreqCube m ∩ hypersurfaceCube (gridCenter m M a) (4 * (M : ℝ)⁻¹) := hpb.1
    have hy_cube : y ∈ unitFreqCube m := by
      have hx_in : c₀ + ρ • T y ∈ hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹) :=
        hbucket_cube a ha_buck _ hx_mem.2
      have hdiff : ∀ i, |(ρ • T y) i| ≤ 4 * (L : ℝ)⁻¹ := fun i ↦ by
        have h1 := hx_in i
        have h2 := hc₀.2 i
        have heq : (ρ • T y) i =
            ((c₀ + ρ • T y) i - gridCenter m L τ i) - (c₀ i - gridCenter m L τ i) := by
          simp [PiLp.add_apply]
        rw [heq]; exact (abs_sub _ _).trans (by linarith)
      have hnorm : ‖y‖ ≤ 1 := by
        have hy_eq : y = ρ⁻¹ • T.symm (ρ • T y) := by
          rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
            inv_mul_cancel₀ hρ_pos.ne', one_smul]
        rw [hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
        have h1 := hTs_le (ρ • T y)
        have h2 := hpNorm_le_sqrt_mul_ofAbsLe (by positivity) hdiff
        calc ρ⁻¹ * ‖T.symm (ρ • T y)‖
            ≤ ρ⁻¹ * (2 * (Real.sqrt (m : ℝ) * (4 * (L : ℝ)⁻¹))) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
                (inv_nonneg.mpr hρ_pos.le)
          _ = ρ⁻¹ * ρ := by dsimp [ρ]; ring
          _ = 1 := inv_mul_cancel₀ hρ_pos.ne'
      rw [mem_unitFreqCube_iff_abs_le]
      intro i; exact (PiLp.norm_apply_le y i).trans hnorm
    have hy_near : y ∈ hypersurfaceCube (gridCenter m M' b) (4 * (M' : ℝ)⁻¹) := by
      have hdiff_x : ∀ i, |(c₀ + ρ • T y - gridCenter m M a) i| ≤ 2 * (M : ℝ)⁻¹ := fun i ↦ by
        have h1 := hx_mem.2 i
        have h2 : |(c₀ + ρ • T y) i - gridCenter m M a i| ≤ 2 * (M : ℝ)⁻¹ := by linarith
        simpa [PiLp.sub_apply] using h2
      have hy_sub : y - y_ctr a = ρ⁻¹ • T.symm (c₀ + ρ • T y - gridCenter m M a) := by
        dsimp [y_ctr]
        have hy_id : y = ρ⁻¹ • T.symm (ρ • T y) := by
          rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
            inv_mul_cancel₀ hρ_pos.ne', one_smul]
        conv_lhs => rw [hy_id]
        rw [← smul_sub, ← map_sub]
        congr 2; abel
      have hnorm_y : ‖y - y_ctr a‖ ≤ (M' : ℝ)⁻¹ / 2 := by
        rw [hy_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
        have h1 := hTs_le (c₀ + ρ • T y - gridCenter m M a)
        have h2 := hpNorm_le_sqrt_mul_ofAbsLe (by positivity) hdiff_x
        calc ρ⁻¹ * ‖T.symm (c₀ + ρ • T y - gridCenter m M a)‖
            ≤ ρ⁻¹ * (2 * (Real.sqrt (m : ℝ) * (2 * (M : ℝ)⁻¹))) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
                (inv_nonneg.mpr hρ_pos.le)
          _ = ((L : ℝ) * (M : ℝ)⁻¹) / 2 := by
              dsimp [ρ]; field_simp [hsm_pos.ne', hLr.ne', hMr.ne']; ring
          _ ≤ (M' : ℝ)⁻¹ / 2 := by linarith
      intro i
      have h1 : |y i - y_ctr a i| ≤ (M' : ℝ)⁻¹ / 2 :=
        (PiLp.norm_apply_le (y - y_ctr a) i).trans hnorm_y
      have h2 := mem_gridCube_gridIdx hM'_pos (hy_ctr_cube a ha_buck) i
      rw [ha_idx] at h2
      have htri : |y i - gridCenter m M' b i| ≤
          |y i - y_ctr a i| + |y_ctr a i - gridCenter m M' b i| := by
        have heq : y i - gridCenter m M' b i =
            (y i - y_ctr a i) + (y_ctr a i - gridCenter m M' b i) := by ring
        rw [heq]; exact abs_add_le _ _
      linarith [inv_pos.mpr hM'r_pos]
    refine ⟨⟨⟨hx_mem.1.1, hy_cube⟩, hy_near⟩, hpb.2.trans ?_⟩
    have hρ_inv_le : ρ⁻¹ ≤ (L : ℝ) / 8 := by
      dsimp [ρ]
      rw [mul_inv, mul_inv, inv_inv]
      have hsm_inv : (Real.sqrt (m : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsm_ge1
      have h1 : (8 : ℝ)⁻¹ * (Real.sqrt (m : ℝ))⁻¹ ≤ (8 : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hsm_inv (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 hLr.le
      linarith
    have hsq_le : ρ⁻¹ ^ 2 * (4 * ((M : ℝ)⁻¹) ^ 2) ≤ 4 * ((M' : ℝ)⁻¹) ^ 2 := by
      have h1 : ρ⁻¹ ^ 2 ≤ ((L : ℝ) / 8) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hρ_pos.le) hρ_inv_le 2
      have h2 : ((L : ℝ) * (M : ℝ)⁻¹) ^ 2 ≤ ((M' : ℝ)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hL_div_M 2
      calc ρ⁻¹ ^ 2 * (4 * ((M : ℝ)⁻¹) ^ 2)
          ≤ ((L : ℝ) / 8) ^ 2 * (4 * ((M : ℝ)⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 / 16 : ℝ) * ((L : ℝ) * (M : ℝ)⁻¹) ^ 2 := by ring
        _ ≤ 4 * ((M' : ℝ)⁻¹) ^ 2 := by nlinarith
    exact hsq_le
  -- Bound the fiber multiplicity `(fiber b).card ≤ (64 * m + 1) ^ m`.
  have hfib_card : ∀ b : Fin m → Fin (2 * M'), (fiber b).card ≤ (64 * m + 1) ^ m := by
    intro b
    by_cases hne_f : (fiber b).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_f, Finset.card_empty]; exact Nat.zero_le _
    rcases hne_f with ⟨a₀, ha₀⟩
    have hcoord_diff : ∀ a ∈ fiber b, ∀ i : Fin m,
        (a₀ i).val ≤ (a i).val + 32 * m ∧ (a i).val ≤ (a₀ i).val + 32 * m := by
      intro a ha
      have ha_buck : a ∈ bucket := (Finset.mem_filter.mp ha).1
      have ha₀_buck : a₀ ∈ bucket := (Finset.mem_filter.mp ha₀).1
      have ha_idx : gridIdx m M' hM'_pos (y_ctr a) = b := (Finset.mem_filter.mp ha).2
      have ha₀_idx : gridIdx m M' hM'_pos (y_ctr a₀) = b := (Finset.mem_filter.mp ha₀).2
      have hy_diff : ∀ i, |(y_ctr a - y_ctr a₀) i| ≤ (M' : ℝ)⁻¹ := fun i ↦ by
        have h1 := mem_gridCube_gridIdx hM'_pos (hy_ctr_cube a ha_buck) i
        have h2 := mem_gridCube_gridIdx hM'_pos (hy_ctr_cube a₀ ha₀_buck) i
        rw [ha_idx] at h1; rw [ha₀_idx] at h2
        have heq : (y_ctr a - y_ctr a₀) i =
            (y_ctr a i - gridCenter m M' b i) - (y_ctr a₀ i - gridCenter m M' b i) := by
          simp only [PiLp.sub_apply]; ring
        rw [heq]; exact (abs_sub _ _).trans (by linarith)
      have hx_sub : gridCenter m M a - gridCenter m M a₀ = ρ • T (y_ctr a - y_ctr a₀) := by
        dsimp [y_ctr]
        rw [← smul_sub, ← map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
          mul_inv_cancel₀ hρ_pos.ne', one_smul]
        abel
      have hx_norm : ‖gridCenter m M a - gridCenter m M a₀‖ ≤ 32 * (m : ℝ) * (M : ℝ)⁻¹ := by
        rw [hx_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        have h1 := hT_le (y_ctr a - y_ctr a₀)
        have h2 := hpNorm_le_sqrt_mul_ofAbsLe (inv_nonneg.mpr hM'r_pos.le) hy_diff
        have hinv_le : ((L : ℝ) * (M' : ℝ))⁻¹ ≤ 2 * (M : ℝ)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          calc (1 : ℝ) = (M : ℝ) * (M : ℝ)⁻¹ := (mul_inv_cancel₀ hMr.ne').symm
            _ ≤ (2 * (L : ℝ) * (M' : ℝ)) * (M : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hM_lt_2LM' (inv_nonneg.mpr hMr.le)
            _ = 2 * (M : ℝ)⁻¹ * ((L : ℝ) * (M' : ℝ)) := by ring
        calc ρ * ‖T (y_ctr a - y_ctr a₀)‖
            ≤ ρ * (2 * (Real.sqrt (m : ℝ) * (M' : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
                hρ_pos.le
          _ = 16 * (Real.sqrt (m : ℝ) ^ 2) * ((L : ℝ) * (M' : ℝ))⁻¹ := by
              dsimp [ρ]; rw [mul_inv]; ring
          _ = 16 * (m : ℝ) * ((L : ℝ) * (M' : ℝ))⁻¹ := by
              rw [Real.sq_sqrt (Nat.cast_nonneg m)]
          _ ≤ 16 * (m : ℝ) * (2 * (M : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ = 32 * (m : ℝ) * (M : ℝ)⁻¹ := by ring
      intro i
      have hi := (PiLp.norm_apply_le (gridCenter m M a - gridCenter m M a₀) i).trans hx_norm
      have hcoord : |(a i : ℝ) - (a₀ i : ℝ)| ≤ 32 * (m : ℝ) := by
        have heq : (gridCenter m M a - gridCenter m M a₀) i =
            ((a i : ℝ) - (a₀ i : ℝ)) * (M : ℝ)⁻¹ := by
          simp only [PiLp.sub_apply, gridCenter_apply]; field_simp [hMr.ne']; ring
        rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hMr)] at hi
        exact le_of_mul_le_mul_right hi (inv_pos.mpr hMr)
      have habs := abs_le.mp hcoord
      have hle1 : ((a₀ i).val : ℝ) ≤ ((a i).val + 32 * m : ℕ) := by push_cast; linarith
      have hle2 : ((a i).val : ℝ) ≤ ((a₀ i).val + 32 * m : ℕ) := by push_cast; linarith
      exact ⟨by exact_mod_cast hle1, by exact_mod_cast hle2⟩
    let emb : (Fin m → Fin (2 * M)) → (Fin m → Fin (64 * m + 1)) := fun a i ↦
      if hmem : a ∈ fiber b then ⟨(a i).val + 32 * m - (a₀ i).val, by
        have := hcoord_diff a hmem i; omega⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn emb (fiber b : Set (Fin m → Fin (2 * M))) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have ha₁' : a₁ ∈ fiber b := Finset.mem_coe.mp ha₁
      have ha₂' : a₂ ∈ fiber b := Finset.mem_coe.mp ha₂
      ext i
      have h1 := congrArg (fun u : Fin m → Fin (64 * m + 1) ↦ (u i).val) heq
      have hd1 := hcoord_diff a₁ ha₁' i
      have hd2 := hcoord_diff a₂ ha₂' i
      simp only [emb, ha₁', ha₂', ↓reduceDIte] at h1
      omega
    have hcard_le := Finset.card_le_card_of_injOn emb (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hcard_le
  -- Apply the level-`M'` inductive hypothesis to `g`, expand `g b`, and pull back via `A_cle`.
  have hIH_pow : ∫⁻ x, ‖∑ b : Fin m → Fin (2 * M'),
        (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
      ENNReal.ofReal D' ^ p *
        ∑ b : Fin m → Fin (2 * M'), ∫⁻ x, ‖(g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
    have h1 := ENNReal.rpow_le_rpow (hIH _ _ G' H' hφ' g hg_supp) hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h1
    exact h1
  have hrebin_b : ∀ b : Fin m → Fin (2 * M'),
      ∫⁻ x, ‖(g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
        ENNReal.ofReal (((64 * m + 1) ^ m : ℕ) : ℝ) ^ p *
          ∑ a ∈ fiber b, ∫⁻ x, ‖(h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := fun b ↦ by
    have hcard_pow : ((fiber b).card : ℝ≥0∞) ^ (p - 1) ≤
        ENNReal.ofReal (((64 * m + 1) ^ m : ℕ) : ℝ) ^ p := by
      have h1 : ((fiber b).card : ℝ≥0∞) ≤ ENNReal.ofReal (((64 * m + 1) ^ m : ℕ) : ℝ) := by
        rw [ENNReal.ofReal_natCast]; exact_mod_cast hfib_card b
      have h2 := ENNReal.rpow_le_rpow h1 (by linarith : (0 : ℝ) ≤ p - 1)
      refine h2.trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by linarith : (0 : ℝ) ≤ p - 1),
        ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hp_pos.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast Nat.one_le_pow m (64 * m + 1) (by omega)) (by linarith))
    calc ∫⁻ x, ‖(g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p
        = ∫⁻ x, ‖∑ a ∈ fiber b, (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
          lintegral_congr fun x ↦ by simp [g]
      _ ≤ ∫⁻ x, (ENNReal.ofReal (((64 * m + 1) ^ m : ℕ) : ℝ) ^ p *
            ∑ a ∈ fiber b, ‖(h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) := by
          refine lintegral_mono fun x ↦ ?_
          have h1 := ENNReal.rpow_le_rpow
            (eNorm_sum_le (fiber b) fun a ↦ (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) hp_pos.le
          have h2 := ennreal_sum_rpow_le_card_mul_sum_rpow (fiber b) hp1
            fun a ↦ ‖(h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ
          exact (h1.trans h2).trans (mul_le_mul_left hcard_pow _)
      _ = ENNReal.ofReal (((64 * m + 1) ^ m : ℕ) : ℝ) ^ p *
            ∑ a ∈ fiber b, ∫⁻ x, ‖(h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
          rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
          congr 1
          exact lintegral_finsetSum _ fun a _ ↦ (h a).continuous.eNorm.measurable.pow_const p
  have hsum_h : ∀ x, ∑ b : Fin m → Fin (2 * M'),
      (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
      ∑ a ∈ bucket, (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := fun x ↦ by
    simp only [g, sum_apply]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hsum_int : ∑ b : Fin m → Fin (2 * M'),
      ∑ a ∈ fiber b, ∫⁻ x, ‖(h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p =
      ∑ a ∈ bucket, ∫⁻ x, ‖(h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hbound_h : (∫⁻ x, ‖∑ a ∈ bucket, (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^
        (1 / p) ≤
      ENNReal.ofReal ((((64 * m + 1) ^ m : ℕ) : ℝ) * D') *
        (∑ a ∈ bucket, ∫⁻ x, ‖(h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
    have hpow : ∫⁻ x, ‖∑ a ∈ bucket, (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
        ENNReal.ofReal ((((64 * m + 1) ^ m : ℕ) : ℝ) * D') ^ p *
          ∑ a ∈ bucket, ∫⁻ x, ‖(h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
      calc ∫⁻ x, ‖∑ a ∈ bucket, (h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p
          = ∫⁻ x, ‖∑ b : Fin m → Fin (2 * M'),
              (g b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
            lintegral_congr fun x ↦ by rw [hsum_h x]
        _ ≤ ENNReal.ofReal D' ^ p *
              ∑ b : Fin m → Fin (2 * M'),
                (ENNReal.ofReal (((64 * m + 1) ^ m : ℕ) : ℝ) ^ p *
                  ∑ a ∈ fiber b, ∫⁻ x, ‖(h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) :=
            hIH_pow.trans (mul_le_mul_right (Finset.sum_le_sum fun b _ ↦ hrebin_b b) _)
        _ = ENNReal.ofReal ((((64 * m + 1) ^ m : ℕ) : ℝ) * D') ^ p *
              ∑ a ∈ bucket, ∫⁻ x, ‖(h a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
            rw [← Finset.mul_sum, hsum_int, ← mul_assoc,
              ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, mul_comm (ENNReal.ofReal D' ^ p)]
    have hr := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hr
    exact hr
  have hbound_f := (decoupling_schwartzFreqAffine_lintegral_iff A_cle.symm (-A_cle.symm b₀)
    hp_pos _ bucket f).mp hbound_h
  have hpow_f := ENNReal.rpow_le_rpow hbound_f hp_pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow_f
  exact hpow_f

/-- **Pramanik–Seeger `C³` perturbed decoupling on level-`M` grids**: for any dimension `m ≥ 1`,
`ε > 0`, and `2 ≤ p ≤ 2(m + 2)/m`, there exist `η₀ > 0` and `C_ps > 0` such that any family of
Schwartz pieces supported on the `4 / M^2`-vertical neighborhood of a normalized `C³` phase with
cubic defect `≤ η₀` obeys `ℓ^p(L^p)` decoupling with constant `C_ps * M^ε * M^(m * (1/2 - 1/p))`. -/
theorem pramanikSeeger_grid_decoupling {m : ℕ} (hm : 1 ≤ m) {ε p : ℝ}
    (hε : 0 < ε) (hp : 2 ≤ p) (hp_le : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ)) :
    ∃ (η₀ C_ps : ℝ), 0 < η₀ ∧ 0 < C_ps ∧
      ∀ (s : ℕ), s ≤ m →
        ∀ (U : Set (EuclideanSpace ℝ (Fin m)))
          (φ : EuclideanSpace ℝ (Fin m) → ℝ)
          (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
          (H : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ),
          IsNormalizedC3Phase m s η₀ U φ G H →
          ∀ (M : ℕ), 0 < M →
            ∀ f : (Fin m → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
              (∀ a : Fin m → Fin (2 * M),
                tsupport (𝓕 (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
                  hypersurfaceVerticalNbhd φ (4 * ((M : ℝ)⁻¹) ^ 2)
                    (U ∩ unitFreqCube m ∩
                      hypersurfaceCube (gridCenter m M a) (4 * (M : ℝ)⁻¹))) →
              (∫⁻ x, ‖∑ a : Fin m → Fin (2 * M),
                  (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
                ENNReal.ofReal (C_ps * (M : ℝ) ^ ε *
                    (M : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))) *
                  (∑ a : Fin m → Fin (2 * M),
                    ∫⁻ x, ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
  classical
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have h12p_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
    linarith
  have hsm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  obtain ⟨C_mod, hCmod_pos, hmod⟩ := modelQuad_decoupling_of_bounded_overlap
    (bourgainDemeter_modelQuadratic_lp hm) (ε := ε / 2) (B_h := 4) (B_v := 5)
    (by positivity) hp hp_le (by norm_num)
  let B_rebin : ℕ := (64 * m + 1) ^ m
  have hBrebin_pos : (0 : ℝ) < (B_rebin : ℝ) := by
    dsimp [B_rebin]; exact_mod_cast Nat.pow_pos (by omega : 0 < 64 * m + 1)
  let L : ℕ := max (64 * m + 1) (⌈(C_mod * (B_rebin : ℝ)) ^ (2 / ε)⌉₊ + 1)
  have hL_big : 64 * m + 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hL_absorb : C_mod * (B_rebin : ℝ) * (L : ℝ) ^ (-(ε / 2)) ≤ 1 := by
    have hL_ge : (C_mod * (B_rebin : ℝ)) ^ (2 / ε) ≤ (L : ℝ) := by
      have h1 : (C_mod * (B_rebin : ℝ)) ^ (2 / ε) ≤ (⌈(C_mod * (B_rebin : ℝ)) ^ (2 / ε)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈(C_mod * (B_rebin : ℝ)) ^ (2 / ε)⌉₊ : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _)
      exact h1.trans h2
    have hpow := Real.rpow_le_rpow (by positivity) hL_ge (by positivity : (0 : ℝ) ≤ ε / 2)
    rw [← Real.rpow_mul (by positivity), show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'],
      Real.rpow_one] at hpow
    rw [Real.rpow_neg hLr_pos.le]
    calc C_mod * (B_rebin : ℝ) * ((L : ℝ) ^ (ε / 2))⁻¹
        ≤ (L : ℝ) ^ (ε / 2) * ((L : ℝ) ^ (ε / 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  let η₀ : ℝ := min (1 / (4 * Real.sqrt (m : ℝ))) (((Real.sqrt (m : ℝ)) ^ 3 * (L : ℝ) ^ 2)⁻¹)
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₀_1 : η₀ * Real.sqrt (m : ℝ) ≤ 1 / 4 := by
    have h1 : η₀ ≤ 1 / (4 * Real.sqrt (m : ℝ)) := min_le_left _ _
    calc η₀ * Real.sqrt (m : ℝ)
        ≤ (1 / (4 * Real.sqrt (m : ℝ))) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hsm_pos.le
      _ = 1 / 4 := by field_simp [hsm_pos.ne']
  have hη₀_2 : η₀ * (Real.sqrt (m : ℝ)) ^ 3 ≤ ((L : ℝ)⁻¹) ^ 2 := by
    have h1 : η₀ ≤ ((Real.sqrt (m : ℝ)) ^ 3 * (L : ℝ) ^ 2)⁻¹ := min_le_right _ _
    calc η₀ * (Real.sqrt (m : ℝ)) ^ 3
        ≤ ((Real.sqrt (m : ℝ)) ^ 3 * (L : ℝ) ^ 2)⁻¹ * (Real.sqrt (m : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((L : ℝ)⁻¹) ^ 2 := by field_simp [hsm_pos.ne', hLr_pos.ne']
  let C_ps : ℝ := (4 * (L : ℝ)) ^ m
  have hCps_pos : 0 < C_ps := by dsimp [C_ps]; positivity
  refine ⟨η₀, C_ps, hη₀_pos, hCps_pos, fun s hs ↦ ?_⟩
  -- Strong induction on the grid level `M`.
  have hind : ∀ M : ℕ, 0 < M →
      ∀ (U : Set (EuclideanSpace ℝ (Fin m)))
        (φ : EuclideanSpace ℝ (Fin m) → ℝ)
        (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
        (H : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ),
        IsNormalizedC3Phase m s η₀ U φ G H →
        ∀ f : (Fin m → Fin (2 * M)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
          (∀ a : Fin m → Fin (2 * M),
            tsupport (𝓕 (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
              hypersurfaceVerticalNbhd φ (4 * ((M : ℝ)⁻¹) ^ 2)
                (U ∩ unitFreqCube m ∩
                  hypersurfaceCube (gridCenter m M a) (4 * (M : ℝ)⁻¹))) →
          (∫⁻ x, ‖∑ a : Fin m → Fin (2 * M),
              (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal (C_ps * (M : ℝ) ^ ε *
                (M : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))) *
              (∑ a : Fin m → Fin (2 * M),
                ∫⁻ x, ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih =>
      intro hM U φ G H hφ f hsupp
      have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hMr_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      by_cases hbase : M < 2 * L
      · -- Base case `M < 2 * L`: triangle inequality gives factor `((2M)^m)^(1-1/p) ≤ (4L)^m`.
        have hcard : (Finset.univ : Finset (Fin m → Fin (2 * M))).card = (2 * M) ^ m := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        have hpow : ∫⁻ x, ‖∑ a : Fin m → Fin (2 * M),
              (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
            (((2 * M) ^ m : ℕ) : ℝ≥0∞) ^ (p - 1) *
              ∑ a : Fin m → Fin (2 * M),
                ∫⁻ x, ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
          calc ∫⁻ x, ‖∑ a : Fin m → Fin (2 * M),
                (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p
              ≤ ∫⁻ x, ((((2 * M) ^ m : ℕ) : ℝ≥0∞) ^ (p - 1) *
                  ∑ a : Fin m → Fin (2 * M),
                    ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) := by
                refine lintegral_mono fun x ↦ ?_
                have h1 := ENNReal.rpow_le_rpow (eNorm_sum_le Finset.univ
                  fun a ↦ (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) hp_pos.le
                have h2 := ennreal_sum_rpow_le_card_mul_sum_rpow Finset.univ hp1
                  fun a ↦ ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ
                rw [hcard] at h2; exact h1.trans h2
            _ = _ := by
                rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
                  (ENNReal.natCast_ne_top _))]
                congr 1
                exact lintegral_finsetSum _ fun a _ ↦ (f a).continuous.eNorm.measurable.pow_const p
        have hr := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / p)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul] at hr
        refine hr.trans (mul_le_mul_left ?_ _)
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _)
          (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcard_ge1 : (1 : ℝ) ≤ (((2 * M) ^ m : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow m (2 * M) (by omega)
        have hexp_le1 : (p - 1) * (1 / p) ≤ 1 := by
          rw [mul_one_div, div_le_one hp_pos]; linarith
        have hcard_le : (((2 * M) ^ m : ℕ) : ℝ) ≤ C_ps := by
          dsimp [C_ps]; push_cast
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * M ≤ 4 * L)) m
        calc (((2 * M) ^ m : ℕ) : ℝ) ^ ((p - 1) * (1 / p))
            ≤ (((2 * M) ^ m : ℕ) : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hcard_ge1 hexp_le1
          _ = (((2 * M) ^ m : ℕ) : ℝ) := Real.rpow_one _
          _ ≤ C_ps := hcard_le
          _ ≤ C_ps * (M : ℝ) ^ ε * (M : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) := by
              have h1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := Real.one_le_rpow hMr_ge1 hε.le
              have h2 : (1 : ℝ) ≤ (M : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) :=
                Real.one_le_rpow hMr_ge1 (by positivity)
              have h3 : (1 : ℝ) ≤ (M : ℝ) ^ ε * (M : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) :=
                one_le_mul_of_one_le_of_one_le h1 h2
              nlinarith
      · -- Inductive step `2 * L ≤ M`: level-`L` decoupling plus `pramanikSeeger_step_rebin`.
        have hM_ge : 2 * L ≤ M := not_lt.mp hbase
        let M' : ℕ := M / L
        have hM'_pos : 0 < M' := Nat.div_pos (by omega) hL_pos
        have hM'_lt : M' < M := Nat.div_lt_self hM (by omega)
        let bucket : (Fin m → Fin (2 * L)) → Finset (Fin m → Fin (2 * M)) :=
          fun τ ↦ Finset.univ.filter fun a ↦ gridIdx m L hL_pos (gridCenter m M a) = τ
        let gL : (Fin m → Fin (2 * L)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
          fun τ ↦ ∑ a ∈ bucket τ, f a
        -- Outer level-`L` decoupling against `modelQuadPhase m s`.
        have hgL_supp : ∀ τ : Fin m → Fin (2 * L),
            tsupport (𝓕 (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
              hypersurfaceVerticalNbhd (modelQuadPhase m s) (5 * ((L : ℝ)⁻¹) ^ 2)
                (unitFreqCube m ∩ hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹)) := by
          intro τ ξ hξ
          have hu := tsupport_fourier_sum_subset_biUnion (bucket τ) f hξ
          rw [Set.mem_iUnion₂] at hu
          rcases hu with ⟨a, ha, hξa⟩
          have hmem := hsupp a hξa
          set x : EuclideanSpace ℝ (Fin m) := hypersurfaceHorizProj ξ
          have hx_cube : x ∈ hypersurfaceCube (gridCenter m L τ) (4 * (L : ℝ)⁻¹) := by
            intro i
            have hidx : gridIdx m L hL_pos (gridCenter m M a) = τ := (Finset.mem_filter.mp ha).2
            have h1 := mem_gridCube_gridIdx hL_pos (gridCenter_mem_unitFreqCube hM a) i
            rw [hidx] at h1
            have h2 := hmem.1.2 i
            have hinv : (M : ℝ)⁻¹ ≤ (2 * (L : ℝ))⁻¹ :=
              inv_anti₀ (by positivity) (by exact_mod_cast hM_ge)
            have h2M : 4 * (M : ℝ)⁻¹ / 2 ≤ (L : ℝ)⁻¹ := by
              calc 4 * (M : ℝ)⁻¹ / 2 = 2 * (M : ℝ)⁻¹ := by ring
                _ ≤ 2 * (2 * (L : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
                _ = (L : ℝ)⁻¹ := by field_simp [hLr_pos.ne']
            have htri : |x i - gridCenter m L τ i| ≤
                |x i - gridCenter m M a i| + |gridCenter m M a i - gridCenter m L τ i| := by
              have heq : x i - gridCenter m L τ i =
                  (x i - gridCenter m M a i) + (gridCenter m M a i - gridCenter m L τ i) := by ring
              rw [heq]; exact abs_add_le _ _
            linarith [inv_pos.mpr hLr_pos]
          have hx_norm : ‖x‖ ≤ Real.sqrt (m : ℝ) := by
            have h1 := hpNorm_le_sqrt_mul_ofAbsLe zero_le_one
              (mem_unitFreqCube_iff_abs_le.mp hmem.1.1.2)
            simpa only [mul_one] using h1
          have hφ_dev : |φ x - modelQuadPhase m s x| ≤ ((L : ℝ)⁻¹) ^ 2 := by
            calc |φ x - modelQuadPhase m s x|
                ≤ η₀ * ‖x‖ ^ 3 := hφ.abs_sub_modelQuadPhase hmem.1.1.1
              _ ≤ η₀ * (Real.sqrt (m : ℝ)) ^ 3 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx_norm 3) hη₀_pos.le
              _ ≤ ((L : ℝ)⁻¹) ^ 2 := hη₀_2
          have hM_inv_le : ((M : ℝ)⁻¹) ^ 2 ≤ ((L : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr hMr_pos.le)
              (inv_anti₀ hLr_pos (by exact_mod_cast (by omega : L ≤ M))) 2
          refine ⟨⟨hmem.1.1.2, hx_cube⟩, ?_⟩
          have htri : |ξ (Fin.last m) - modelQuadPhase m s x| ≤
              |ξ (Fin.last m) - φ x| + |φ x - modelQuadPhase m s x| := by
            have heq : ξ (Fin.last m) - modelQuadPhase m s x =
                (ξ (Fin.last m) - φ x) + (φ x - modelQuadPhase m s x) := by ring
            rw [heq]; exact abs_add_le _ _
          linarith [hmem.2]
        have hov_L : ∀ a : Fin m → Fin (2 * L),
            ((Finset.univ : Finset (Fin m → Fin (2 * L))).filter fun τ ↦
              gridIdx m L hL_pos (gridCenter m L τ) = a).card ≤ 1 := fun a ↦ by
          have heq : (Finset.univ.filter fun τ : Fin m → Fin (2 * L) ↦
              gridIdx m L hL_pos (gridCenter m L τ) = a) = {a} := by
            ext τ; simp [gridIdx_gridCenter hL_pos]
          rw [heq, Finset.card_singleton]
        have houter := hmod s L 1 hL_pos le_rfl Finset.univ (gridCenter m L) gL
          (fun τ _ ↦ gridCenter_mem_unitFreqCube hL_pos τ) hov_L (fun τ _ ↦ hgL_supp τ)
        -- Inner bucket decoupling via `pramanikSeeger_step_rebin` and IH at `M' = M / L`.
        let D' : ℝ := C_ps * (M' : ℝ) ^ ε * (M' : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))
        have hinner : ∀ τ : Fin m → Fin (2 * L),
            ∫⁻ x, ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
              ENNReal.ofReal ((B_rebin : ℝ) * D') ^ p *
                ∑ a ∈ bucket τ, ∫⁻ x, ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
          fun τ ↦ by
            have h1 := pramanikSeeger_step_rebin hm hs hL_pos hL_big hM_ge hη₀_pos hη₀_1 hp
              hφ f hsupp (fun U' φ' G' H' hφ' g hg ↦ ih M' hM'_lt hM'_pos U' φ' G' H'
                hφ' g hg) τ
            refine (lintegral_congr fun x ↦ ?_).le.trans h1
            simp [gL, bucket]
        have hsum_gL : ∀ x, ∑ a : Fin m → Fin (2 * M),
            (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
            ∑ τ : Fin m → Fin (2 * L), (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := fun x ↦ by
          simp only [gL, sum_apply]
          exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
        have hsum_int : ∑ τ : Fin m → Fin (2 * L),
            ∑ a ∈ bucket τ, ∫⁻ x, ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p =
            ∑ a : Fin m → Fin (2 * M),
              ∫⁻ x, ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        have hrhs_in : (∑ τ : Fin m → Fin (2 * L),
              ∫⁻ x, ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
            ENNReal.ofReal ((B_rebin : ℝ) * D') *
              (∑ a : Fin m → Fin (2 * M),
                ∫⁻ x, ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
          have h1 : ∑ τ : Fin m → Fin (2 * L),
                ∫⁻ x, ‖(gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p ≤
              ENNReal.ofReal ((B_rebin : ℝ) * D') ^ p *
                ∑ a : Fin m → Fin (2 * M),
                  ∫⁻ x, ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p := by
            calc _ ≤ ∑ τ : Fin m → Fin (2 * L), (ENNReal.ofReal ((B_rebin : ℝ) * D') ^ p *
                    ∑ a ∈ bucket τ, ∫⁻ x, ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) :=
                  Finset.sum_le_sum fun τ _ ↦ hinner τ
              _ = _ := by rw [← Finset.mul_sum, hsum_int]
          have hr := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 1 / p)
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hr
          exact hr
        have hlhs_eq : ∫⁻ x, ‖∑ a : Fin m → Fin (2 * M),
              (f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p =
            ∫⁻ x, ‖∑ τ : Fin m → Fin (2 * L),
              (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p :=
          lintegral_congr fun x ↦ by rw [hsum_gL x]
        rw [hlhs_eq]
        calc (∫⁻ x, ‖∑ τ : Fin m → Fin (2 * L),
              (gL τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)
            ≤ ENNReal.ofReal (C_mod * (1 : ℕ) * (L : ℝ) ^ (ε / 2) *
                (L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))) *
              (ENNReal.ofReal ((B_rebin : ℝ) * D') *
                (∑ a : Fin m → Fin (2 * M),
                  ∫⁻ x, ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)) :=
              houter.trans (mul_le_mul_right hrhs_in _)
          _ ≤ ENNReal.ofReal (C_ps * (M : ℝ) ^ ε * (M : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))) *
                (∑ a : Fin m → Fin (2 * M),
                  ∫⁻ x, ‖(f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              have hM'r_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'_pos
              have hLM'_le : (L : ℝ) * (M' : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.mul_div_le M L
              have hLM_eps : (L : ℝ) ^ (ε / 2) * (M' : ℝ) ^ ε ≤
                  (L : ℝ) ^ (-(ε / 2)) * (M : ℝ) ^ ε := by
                have h1 : (L : ℝ) ^ ε * (M' : ℝ) ^ ε ≤ (M : ℝ) ^ ε := by
                  rw [← Real.mul_rpow hLr_pos.le hM'r_pos.le]
                  exact Real.rpow_le_rpow (by positivity) hLM'_le hε.le
                have h2 : (L : ℝ) ^ (ε / 2) = (L : ℝ) ^ (-(ε / 2)) * (L : ℝ) ^ ε := by
                  rw [← Real.rpow_add hLr_pos]; congr 1; ring
                rw [h2, mul_assoc]
                exact mul_le_mul_of_nonneg_left h1 (by positivity)
              have hLM_p : (L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) *
                  (M' : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) ≤
                  (M : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) := by
                rw [← Real.mul_rpow hLr_pos.le hM'r_pos.le]
                exact Real.rpow_le_rpow (by positivity) hLM'_le (by positivity)
              dsimp [D']
              calc C_mod * ((1 : ℕ) : ℝ) * (L : ℝ) ^ (ε / 2) *
                    (L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) *
                    ((B_rebin : ℝ) * (C_ps * (M' : ℝ) ^ ε *
                      (M' : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))))
                  = (C_mod * (B_rebin : ℝ)) * C_ps *
                      ((L : ℝ) ^ (ε / 2) * (M' : ℝ) ^ ε) *
                      ((L : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) *
                        (M' : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))) := by push_cast; ring
                _ ≤ (C_mod * (B_rebin : ℝ)) * C_ps *
                      ((L : ℝ) ^ (-(ε / 2)) * (M : ℝ) ^ ε) *
                      (M : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p)) := by
                    have h1 := mul_le_mul_of_nonneg_left hLM_eps
                      (by positivity : 0 ≤ C_mod * (B_rebin : ℝ) * C_ps)
                    exact mul_le_mul h1 hLM_p (by positivity) (by positivity)
                _ = (C_mod * (B_rebin : ℝ) * (L : ℝ) ^ (-(ε / 2))) *
                      (C_ps * (M : ℝ) ^ ε * (M : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))) := by ring
                _ ≤ 1 * (C_ps * (M : ℝ) ^ ε * (M : ℝ) ^ ((m : ℝ) * (1 / 2 - 1 / p))) :=
                    mul_le_mul_of_nonneg_right hL_absorb (by positivity)
                _ = _ := one_mul _
  exact fun U φ G H hφ M hM f hsupp ↦ hind M hM U φ G H hφ f hsupp

end PramanikSeeger

end MeasureTheory
