module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.ModelPhaseGeometry

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Geometry, Third-Order Taylor Bounds, and Spectral Rescaling for Separable Phases

Under standard Lean axioms, calculus, spectral linear algebra, and anisotropic affine rescaling
primitives used in the
Pramanik–Seeger and one-time curvature-normalization steps of Bourgain–Demeter decoupling for
separable $C^2 \oplus C^3$ hypersurfaces.

## Main declarations

* Domain Hessian and third-order Taylor estimates: `MeasureTheory.domainHessianMatrix`,
  `MeasureTheory.domainHessianMatrix_apply`, `MeasureTheory.domainHessianMatrix_unitFreqCube`,
  `MeasureTheory.multilinear_two_eq_inner_mulVec`, `MeasureTheory.domainHessianMatrix_bilinear`,
  `MeasureTheory.norm_mulVec_le_of_multilinear_two`,
  `MeasureTheory.norm_domainHessianMatrix_sub_mulVec_le`,
  `MeasureTheory.third_order_taylor_on_convex`.
* Quantitative spectral diagonalization: `MeasureTheory.exists_spectral_diag_of_det_bound`,
  `MeasureTheory.exists_spectral_diag_of_near_diag`.
* Anisotropic parabolic–spectral rescaling: `MeasureTheory.sepRescaleHorizCLE`,
  `MeasureTheory.sepRescaleHorizCLE_zero`, `MeasureTheory.sepRescaleHorizCLE_tail`,
  `MeasureTheory.sepRescaleHorizCLE_symm_zero`, `MeasureTheory.sepRescaleHorizCLE_symm_tail`,
  `MeasureTheory.sepRescaleCLE`, `MeasureTheory.sepRescaleCLE_horiz`,
  `MeasureTheory.sepRescaleCLE_last`, `MeasureTheory.sepRescaleCLE_vertical_sub`.
* One-time curvature normalization: `MeasureTheory.rescaledPhase_props`.
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace Matrix Pointwise

/-! ### Section 1: Domain Hessian and Third-Order Taylor Bound on Convex Sets -/

section DomainTaylor

/-- Hessian matrix $(D^2_\Omega \psi(x))_{i, j} = D^2_\Omega \psi(x)(e_i, e_j)$ of
$\psi : \mathbb{R}^k \to \mathbb{R}$ relative to $\Omega \subseteq \mathbb{R}^k$. -/
noncomputable def domainHessianMatrix {k : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (ψ : EuclideanSpace ℝ (Fin k) → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ iteratedFDerivWithin ℝ 2 ψ Ω x
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- Coordinate entry $(i, j)$ of `domainHessianMatrix Ω ψ x`. -/
@[simp]
lemma domainHessianMatrix_apply {k : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (ψ : EuclideanSpace ℝ (Fin k) → ℝ) (x : EuclideanSpace ℝ (Fin k)) (i j : Fin k) :
    domainHessianMatrix Ω ψ x i j =
      iteratedFDerivWithin ℝ 2 ψ Ω x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := rfl

/-- On `unitFreqCube k`, `domainHessianMatrix` coincides with `hypersurfaceHessianMatrix`. -/
lemma domainHessianMatrix_unitFreqCube {k : ℕ} (ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    domainHessianMatrix (unitFreqCube k) ψ x = hypersurfaceHessianMatrix ψ x := by
  ext i j; rfl

/-- Evaluation of a bilinear map `B : E[×2]→L[ℝ] ℝ` on `(v, w)` as a quadratic matrix pairing
with its matrix in the standard orthonormal basis. -/
lemma multilinear_two_eq_inner_mulVec {k : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin k)) ℝ)
    (v w : EuclideanSpace ℝ (Fin k)) :
    B ![v, w] = ⟪v, WithLp.toLp 2 ((Matrix.of fun i j ↦
      B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) *ᵥ w.ofLp)⟫ := by
  have hv : v = ∑ i : Fin k, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext l
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hw : w = ∑ j : Fin k, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext l
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hB : B ![v, w] = ∑ i : Fin k, ∑ j : Fin k,
      v i * w j * B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    conv_lhs => rw [hv]
    have h1 : ![∑ i : Fin k, v i • EuclideanSpace.single i (1 : ℝ), w] =
        Function.update (![0, w]) 0 (∑ i : Fin k, v i • EuclideanSpace.single i (1 : ℝ)) := by
      ext a; fin_cases a <;> simp
    rw [h1]
    change B.toMultilinearMap
      (Function.update (![0, w]) 0 (∑ i : Fin k, v i • EuclideanSpace.single i (1 : ℝ))) = _
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change B (Function.update (![0, w]) 0 (v i • EuclideanSpace.single i (1 : ℝ))) = _
    rw [B.map_update_smul, smul_eq_mul]
    have h2 : Function.update (![0, w]) 0 (EuclideanSpace.single i (1 : ℝ)) =
        Function.update (![EuclideanSpace.single i 1, 0]) 1 w := by
      ext a; fin_cases a <;> simp
    rw [h2]
    conv_lhs => rw [hw]
    change v i * B.toMultilinearMap
      (Function.update (![EuclideanSpace.single i 1, 0]) 1
        (∑ j : Fin k, w j • EuclideanSpace.single j (1 : ℝ))) = _
    rw [MultilinearMap.map_update_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change v i * B (Function.update (![EuclideanSpace.single i 1, 0]) 1
      (w j • EuclideanSpace.single j (1 : ℝ))) = _
    rw [B.map_update_smul, smul_eq_mul]
    have h3 : Function.update (![EuclideanSpace.single i (1 : ℝ), 0]) 1
        (EuclideanSpace.single j (1 : ℝ)) =
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      ext a; fin_cases a <;> simp
    rw [h3]; ring
  rw [hB, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Evaluates `iteratedFDerivWithin ℝ 2 ψ Ω x` on `(v, w)` as the Euclidean inner product
`⟪v, WithLp.toLp 2 (domainHessianMatrix Ω ψ x *ᵥ w.ofLp)⟫`. -/
lemma domainHessianMatrix_bilinear {k : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (ψ : EuclideanSpace ℝ (Fin k) → ℝ) (x v w : EuclideanSpace ℝ (Fin k)) :
    iteratedFDerivWithin ℝ 2 ψ Ω x ![v, w] =
      ⟪v, WithLp.toLp 2 (domainHessianMatrix Ω ψ x *ᵥ w.ofLp)⟫ :=
  multilinear_two_eq_inner_mulVec (iteratedFDerivWithin ℝ 2 ψ Ω x) v w

/-- Operator-norm bound for a matrix induced by a bilinear `ContinuousMultilinearMap`:
`‖H *ᵥ v‖ ≤ ‖B‖ * ‖v‖` with no dimensional loss. -/
lemma norm_mulVec_le_of_multilinear_two {k : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin k)) ℝ)
    (H : Matrix (Fin k) (Fin k) ℝ)
    (hH : ∀ i j, H i j = B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])
    (v : EuclideanSpace ℝ (Fin k)) :
    ‖WithLp.toLp 2 (H *ᵥ v.ofLp)‖ ≤ ‖B‖ * ‖v‖ := by
  let z : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (H *ᵥ v.ofLp)
  have hH_eq : H = Matrix.of fun i j ↦
      B ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    ext i j; exact hH i j
  have hinner : ∀ w : EuclideanSpace ℝ (Fin k), ⟪w, z⟫ = B ![w, v] := fun w ↦ by
    dsimp only [z]; rw [hH_eq]; exact (multilinear_two_eq_inner_mulVec B w v).symm
  rcases eq_or_ne ‖z‖ 0 with hz0 | hz_ne
  · rw [hz0]; exact mul_nonneg (norm_nonneg B) (norm_nonneg v)
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) hz_ne.symm
  have hsq : ‖z‖ ^ 2 ≤ ‖B‖ * ‖z‖ * ‖v‖ := by
    calc ‖z‖ ^ 2 = ⟪z, z⟫ := (real_inner_self_eq_norm_sq z).symm
      _ = B ![z, v] := hinner z
      _ ≤ |B ![z, v]| := le_abs_self _
      _ = ‖B ![z, v]‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B‖ * ∏ i : Fin 2, ‖(![z, v] : Fin 2 → EuclideanSpace ℝ (Fin k)) i‖ := B.le_opNorm _
      _ = ‖B‖ * ‖z‖ * ‖v‖ := by rw [Fin.prod_univ_two]; simp [mul_assoc]
  nlinarith

/-- Operator-norm bound on the difference of domain Hessian matrices at `u` and `u₀` via the
bilinear operator norm of `iteratedFDerivWithin ℝ 2 ψ Ω u - iteratedFDerivWithin ℝ 2 ψ Ω u₀`. -/
lemma norm_domainHessianMatrix_sub_mulVec_le {k : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (ψ : EuclideanSpace ℝ (Fin k) → ℝ) (u u₀ v : EuclideanSpace ℝ (Fin k)) :
    ‖WithLp.toLp 2 ((domainHessianMatrix Ω ψ u - domainHessianMatrix Ω ψ u₀) *ᵥ v.ofLp)‖ ≤
      ‖iteratedFDerivWithin ℝ 2 ψ Ω u - iteratedFDerivWithin ℝ 2 ψ Ω u₀‖ * ‖v‖ :=
  norm_mulVec_le_of_multilinear_two
    (iteratedFDerivWithin ℝ 2 ψ Ω u - iteratedFDerivWithin ℝ 2 ψ Ω u₀)
    (domainHessianMatrix Ω ψ u - domainHessianMatrix Ω ψ u₀)
    (fun i j ↦ by simp [domainHessianMatrix_apply]) v

/-- Second-derivative Lipschitz bound and third-order Taylor remainder estimate on any convex
`UniqueDiffOn` domain $\Omega \subseteq \mathbb{R}^k$ via three applications of the mean value
theorem. -/
theorem third_order_taylor_on_convex {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin k))}
    (hΩ_conv : Convex ℝ Ω) (hΩ_u : UniqueDiffOn ℝ Ω)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiffOn ℝ 3 ψ Ω)
    {M₃ : ℝ} (hM₃ : 0 ≤ M₃)
    (hD3 : ∀ y ∈ Ω, ‖iteratedFDerivWithin ℝ 3 ψ Ω y‖ ≤ M₃)
    {u₀ u : EuclideanSpace ℝ (Fin k)} (hu₀ : u₀ ∈ Ω) (hu : u ∈ Ω)
    (hSymm : (domainHessianMatrix Ω ψ u₀).IsSymm) :
    ‖iteratedFDerivWithin ℝ 2 ψ Ω u - iteratedFDerivWithin ℝ 2 ψ Ω u₀‖ ≤ M₃ * ‖u - u₀‖ ∧
      |ψ u - ψ u₀ - fderivWithin ℝ ψ Ω u₀ (u - u₀) -
        (1 / 2 : ℝ) *
          ⟪u - u₀, WithLp.toLp 2 (domainHessianMatrix Ω ψ u₀ *ᵥ (u - u₀).ofLp)⟫| ≤
        M₃ * ‖u - u₀‖ ^ 3 := by
  let E := EuclideanSpace ℝ (Fin k)
  let seg : Set E := segment ℝ u₀ u
  have hseg_conv : Convex ℝ seg := convex_segment u₀ u
  have hseg_sub : seg ⊆ Ω := hΩ_conv.segment_subset hu₀ hu
  have hseg_dist : ∀ y ∈ seg, ‖y - u₀‖ ≤ ‖u - u₀‖ := fun y hy ↦ by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
    have heq : a • u₀ + b • u - u₀ = b • (u - u₀) := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq, sub_smul, one_smul, smul_sub]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    have hb1 : b ≤ 1 := by linarith
    exact mul_le_of_le_one_left (norm_nonneg _) hb1
  -- Step 1: MVT on F₂ := iteratedFDerivWithin ℝ 2 ψ Ω
  let F₂ : E → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ := iteratedFDerivWithin ℝ 2 ψ Ω
  have hF₂_diff : DifferentiableOn ℝ F₂ Ω :=
    hψ.differentiableOn_iteratedFDerivWithin (m := 2) (by norm_num) hΩ_u
  have hF₂_lip : ∀ y ∈ Ω, ‖F₂ y - F₂ u₀‖ ≤ M₃ * ‖y - u₀‖ := fun y hy ↦ by
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := F₂) (f' := fun z ↦ fderivWithin ℝ F₂ Ω z)
      (fun z hz ↦ (hF₂_diff z hz).hasFDerivWithinAt)
      (fun z hz ↦ by
        rw [norm_fderivWithin_iteratedFDerivWithin]
        exact hD3 z hz)
      hΩ_conv hu₀ hy
  refine ⟨hF₂_lip u hu, ?_⟩
  -- Step 2: MVT on G₁ y := fderivWithin ℝ ψ Ω y - fderivWithin ℝ ψ Ω u₀ - B₀ (y - u₀)
  let curry2 :
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ → (E →L[ℝ] E →L[ℝ] ℝ) :=
    fun B ↦
      (continuousMultilinearCurryFin1 ℝ E ℝ).toLinearIsometry.toContinuousLinearMap.comp
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) ℝ B)
  have hcurry2_apply : ∀ (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ) (v w : E),
      curry2 B v w = B ![v, w] := fun B v w ↦ by
    change B (Fin.cons v (Fin.snoc 0 w)) = B ![v, w]
    congr 1; ext i; fin_cases i <;> simp
  have hcurry2_norm : ∀ B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ,
      ‖curry2 B‖ ≤ ‖B‖ := fun B ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg v))
      fun w ↦ ?_
    rw [hcurry2_apply]
    have h := B.le_opNorm ![v, w]
    rw [Fin.prod_univ_two] at h
    simpa [mul_assoc] using h
  let B₀ : E →L[ℝ] (E →L[ℝ] ℝ) := curry2 (F₂ u₀)
  let G₁ : E → (E →L[ℝ] ℝ) := fun y ↦
    fderivWithin ℝ ψ Ω y - fderivWithin ℝ ψ Ω u₀ - B₀ (y - u₀)
  have hF₁_diff : DifferentiableOn ℝ (fderivWithin ℝ ψ Ω) Ω := by
    have h1 := hψ.differentiableOn_iteratedFDerivWithin (m := 1) (by norm_num) hΩ_u
    have h2 : DifferentiableOn ℝ
        ((continuousMultilinearCurryFin1 ℝ E ℝ) ∘ iteratedFDerivWithin ℝ 1 ψ Ω) Ω :=
      (continuousMultilinearCurryFin1 ℝ E ℝ).toLinearIsometry.toContinuousLinearMap
        |>.differentiable.comp_differentiableOn h1
    refine h2.congr fun y hy ↦ ?_
    ext v
    change fderivWithin ℝ ψ Ω y v = iteratedFDerivWithin ℝ 1 ψ Ω y (Fin.snoc 0 v)
    rw [iteratedFDerivWithin_one_apply (hΩ_u y hy),
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  have hfderiv_F₁ :
      ∀ y ∈ Ω, fderivWithin ℝ (fderivWithin ℝ ψ Ω) Ω y = curry2 (F₂ y) :=
    fun y hy ↦ by
      ext v w
      rw [hcurry2_apply]
      exact (iteratedFDerivWithin_two_apply' ψ hΩ_u hy v w).symm
  have hG₁_has :
      ∀ y ∈ seg, HasFDerivWithinAt G₁ (curry2 (F₂ y - F₂ u₀)) seg y := fun y hy ↦ by
    have hyΩ : y ∈ Ω := hseg_sub hy
    have h1 : HasFDerivWithinAt (fderivWithin ℝ ψ Ω) (curry2 (F₂ y)) seg y := by
      have hh := (hF₁_diff y hyΩ).hasFDerivWithinAt.mono hseg_sub
      rwa [hfderiv_F₁ y hyΩ] at hh
    have h12 : HasFDerivWithinAt (fun z : E ↦ fderivWithin ℝ ψ Ω z - fderivWithin ℝ ψ Ω u₀)
        (curry2 (F₂ y)) seg y := h1.sub_const (fderivWithin ℝ ψ Ω u₀)
    have h3 : HasFDerivWithinAt (fun z : E ↦ B₀ (z - u₀)) B₀ seg y := by
      have hsub : HasFDerivAt (fun z : E ↦ z - u₀) (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).sub_const u₀
      have hcomp := B₀.hasFDerivAt.comp y hsub
      rw [ContinuousLinearMap.comp_id] at hcomp
      exact hcomp.hasFDerivWithinAt
    have h4 : HasFDerivWithinAt G₁ (curry2 (F₂ y) - B₀) seg y := h12.sub h3
    have hderiv_eq : curry2 (F₂ y) - B₀ = curry2 (F₂ y - F₂ u₀) := by
      ext v w
      simp only [sub_apply, B₀, hcurry2_apply]
    rwa [hderiv_eq] at h4
  have hG₁_bound : ∀ y ∈ seg, ‖G₁ y‖ ≤ M₃ * ‖u - u₀‖ ^ 2 := fun y hy ↦ by
    have hG₁_0 : G₁ u₀ = 0 := by simp [G₁]
    have hnorm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := G₁) (f' := fun z ↦ curry2 (F₂ z - F₂ u₀))
      hG₁_has
      (fun z hz ↦ (hcurry2_norm _).trans ((hF₂_lip z (hseg_sub hz)).trans
        (mul_le_mul_of_nonneg_left (hseg_dist z hz) hM₃)))
      hseg_conv (left_mem_segment ℝ u₀ u) hy
    rw [hG₁_0, sub_zero] at hnorm
    calc ‖G₁ y‖ ≤ M₃ * ‖u - u₀‖ * ‖y - u₀‖ := hnorm
      _ ≤ M₃ * ‖u - u₀‖ * ‖u - u₀‖ :=
            mul_le_mul_of_nonneg_left (hseg_dist y hy) (mul_nonneg hM₃ (norm_nonneg _))
      _ = M₃ * ‖u - u₀‖ ^ 2 := by ring
  -- Step 3: MVT on the Taylor remainder R
  have hB₀_symm : ∀ v w : E, B₀ v w = B₀ w v := fun v w ↦ by
    have h1 : B₀ v w = ⟪v, WithLp.toLp 2 (domainHessianMatrix Ω ψ u₀ *ᵥ w.ofLp)⟫ := by
      rw [show B₀ v w = iteratedFDerivWithin ℝ 2 ψ Ω u₀ ![v, w] from hcurry2_apply _ v w]
      exact domainHessianMatrix_bilinear Ω ψ u₀ v w
    have h2 : B₀ w v = ⟪w, WithLp.toLp 2 (domainHessianMatrix Ω ψ u₀ *ᵥ v.ofLp)⟫ := by
      rw [show B₀ w v = iteratedFDerivWithin ℝ 2 ψ Ω u₀ ![w, v] from hcurry2_apply _ w v]
      exact domainHessianMatrix_bilinear Ω ψ u₀ w v
    rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : domainHessianMatrix Ω ψ u₀ j i = domainHessianMatrix Ω ψ u₀ i j :=
      congr_fun (congr_fun hSymm.eq i) j
    rw [hij]; ring
  let R : E → ℝ := fun y ↦
    ψ y - ψ u₀ - fderivWithin ℝ ψ Ω u₀ (y - u₀) - (1 / 2 : ℝ) * B₀ (y - u₀) (y - u₀)
  have hψ_diff : DifferentiableOn ℝ ψ Ω := hψ.differentiableOn (by norm_num)
  have hR_has : ∀ y ∈ seg, HasFDerivWithinAt R (G₁ y) seg y := fun y hy ↦ by
    have hyΩ : y ∈ Ω := hseg_sub hy
    have h1 : HasFDerivWithinAt ψ (fderivWithin ℝ ψ Ω y) seg y :=
      (hψ_diff y hyΩ).hasFDerivWithinAt.mono hseg_sub
    have h12 : HasFDerivWithinAt (fun z : E ↦ ψ z - ψ u₀)
        (fderivWithin ℝ ψ Ω y) seg y := h1.sub_const (ψ u₀)
    have h3 : HasFDerivWithinAt (fun z : E ↦ fderivWithin ℝ ψ Ω u₀ (z - u₀))
        (fderivWithin ℝ ψ Ω u₀) seg y := by
      have hsub : HasFDerivAt (fun z : E ↦ z - u₀) (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).sub_const u₀
      have hcomp := (fderivWithin ℝ ψ Ω u₀).hasFDerivAt.comp y hsub
      rw [ContinuousLinearMap.comp_id] at hcomp
      exact hcomp.hasFDerivWithinAt
    have hquad : HasFDerivWithinAt (fun z : E ↦ (1 / 2 : ℝ) * B₀ (z - u₀) (z - u₀))
        (B₀ (y - u₀)) seg y := by
      have hsub : HasFDerivAt (fun z : E ↦ z - u₀) (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).sub_const u₀
      have hL : HasFDerivAt (fun z : E ↦ B₀ (z - u₀)) B₀ y := by
        have hcomp := B₀.hasFDerivAt.comp y hsub
        rwa [ContinuousLinearMap.comp_id] at hcomp
      have hbil := hL.clm_apply hsub
      have hsc := hbil.const_mul (1 / 2 : ℝ)
      have hsc_eq :
          (1 / 2 : ℝ) • ((B₀ (y - u₀)).comp (ContinuousLinearMap.id ℝ E) +
            B₀.flip (y - u₀)) = B₀ (y - u₀) := by
        ext v
        simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [hB₀_symm v (y - u₀)]; ring
      have hsc_w := hsc.hasFDerivWithinAt (s := seg)
      rwa [hsc_eq] at hsc_w
    exact (h12.sub h3).sub hquad
  have hR_0 : R u₀ = 0 := by simp [R]
  have hR_le := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := R) (f' := G₁) hR_has hG₁_bound hseg_conv
    (left_mem_segment ℝ u₀ u) (right_mem_segment ℝ u₀ u)
  rw [hR_0, sub_zero, Real.norm_eq_abs] at hR_le
  have hB₀_eq : B₀ (u - u₀) (u - u₀) =
      ⟪u - u₀, WithLp.toLp 2 (domainHessianMatrix Ω ψ u₀ *ᵥ (u - u₀).ofLp)⟫ := by
    rw [show B₀ (u - u₀) (u - u₀) = iteratedFDerivWithin ℝ 2 ψ Ω u₀ ![u - u₀, u - u₀]
      from hcurry2_apply _ _ _]
    exact domainHessianMatrix_bilinear Ω ψ u₀ (u - u₀) (u - u₀)
  rw [← hB₀_eq]
  calc |R u| ≤ M₃ * ‖u - u₀‖ ^ 2 * ‖u - u₀‖ := hR_le
    _ = M₃ * ‖u - u₀‖ ^ 3 := by ring

end DomainTaylor

/-! ### Section 2: Spectral Diagonalization of Symmetric Matrices -/

section SpectralDiag

/-- Spectral diagonalization of any symmetric matrix `H` whose eigenvalues satisfy
`lam_min ≤ |μ j| ≤ lam_max`, producing a continuous linear equivalence `T` and sign tuple `σ`
such that `⟪T v, H *ᵥ T w⟫ = ∑ j, σ j * v j * w j`, `‖T‖ ≤ 1 / √lam_min`, and `‖T⁻¹‖ ≤ √lam_max`. -/
private lemma exists_spectral_diag_of_eig_bounds {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hHerm : H.IsHermitian) {lam_min lam_max : ℝ} (hmin : 0 < lam_min) (hmax : 0 < lam_max)
    (heig : ∀ j : Fin k, lam_min ≤ |hHerm.eigenvalues j| ∧ |hHerm.eigenvalues j| ≤ lam_max) :
    ∃ (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) (σ : Fin k → ℝ),
      IsSignTuple σ ∧
      (∀ v, ‖T v‖ ≤ (Real.sqrt lam_min)⁻¹ * ‖v‖) ∧
      (∀ v, ‖T.symm v‖ ≤ Real.sqrt lam_max * ‖v‖) ∧
      (∀ v w, ⟪T v, WithLp.toLp 2 (H *ᵥ (T w).ofLp)⟫ = ∑ j : Fin k, σ j * v j * w j) := by
  let e : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := hHerm.eigenvectorBasis
  let μ : Fin k → ℝ := hHerm.eigenvalues
  let σ : Fin k → ℝ := fun j ↦ if 0 < μ j then 1 else -1
  have hσ : IsSignTuple σ := fun j ↦ by dsimp [σ]; split_ifs <;> simp
  have hμ_pos : ∀ j, 0 < |μ j| := fun j ↦ lt_of_lt_of_le hmin (heig j).1
  have hμ_sign : ∀ j, μ j = σ j * |μ j| := fun j ↦ by
    dsimp [σ]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · have hne : μ j ≠ 0 := by intro h0; have := hμ_pos j; rw [h0, abs_zero] at this; linarith
      have hlt : μ j < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      rw [abs_of_neg hlt]; ring
  let d : Fin k → ℝ := fun j ↦ (Real.sqrt |μ j|)⁻¹
  let dinv : Fin k → ℝ := fun j ↦ Real.sqrt |μ j|
  have hd_mul : ∀ j, d j * dinv j = 1 := fun j ↦
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (hμ_pos j)).ne'
  have hdinv_mul : ∀ j, dinv j * d j = 1 := fun j ↦
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (hμ_pos j)).ne'
  let D_fwd : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ d j * v j
        map_add' := fun u v ↦ by ext j; simp [mul_add]
        map_smul' := fun r v ↦ by ext j; simp [mul_left_comm] }
  let D_bwd : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ dinv j * v j
        map_add' := fun u v ↦ by ext j; simp [mul_add]
        map_smul' := fun r v ↦ by ext j; simp [mul_left_comm] }
  let D_cle : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ContinuousLinearEquiv.ofContinuousLinearMap D_fwd D_bwd
      (by ext v j; change d j * (dinv j * v j) = v j; rw [← mul_assoc, hd_mul, one_mul])
      (by ext v j; change dinv j * (d j * v j) = v j; rw [← mul_assoc, hdinv_mul, one_mul])
  let T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    D_cle.trans e.repr.symm.toContinuousLinearEquiv
  have hT_eq : ∀ v, T v = ∑ j : Fin k, (d j * v j) • e j := fun v ↦ by
    apply e.repr.injective
    have hlhs : e.repr (T v) = D_fwd v := e.repr.apply_symm_apply (D_fwd v)
    rw [hlhs]
    ext j
    change d j * v j = (e.repr (∑ l : Fin k, (d l * v l) • e l)) j
    simp [map_sum, map_smul, e.repr_self, Pi.single_apply]
  have hT_norm : ∀ v, ‖T v‖ ≤ (Real.sqrt lam_min)⁻¹ * ‖v‖ := fun v ↦ by
    have h1 : ‖T v‖ = ‖D_fwd v‖ := by
      change ‖e.repr.symm (D_fwd v)‖ = ‖D_fwd v‖
      exact e.repr.symm.norm_map _
    rw [h1]
    have hsq : ‖D_fwd v‖ ^ 2 ≤ ((Real.sqrt lam_min)⁻¹ * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change ‖d j * v j‖ ^ 2 ≤ (Real.sqrt lam_min)⁻¹ ^ 2 * ‖v j‖ ^ 2
      rw [norm_mul, mul_pow, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hμ_pos j)))]
      have hdj : d j ≤ (Real.sqrt lam_min)⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hmin) (Real.sqrt_le_sqrt (heig j).1)
      have hdj_sq : d j ^ 2 ≤ (Real.sqrt lam_min)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdj 2
      exact mul_le_mul_of_nonneg_right hdj_sq (sq_nonneg _)
    exact le_of_sq_le_sq hsq (by positivity)
  have hTinv_norm : ∀ v, ‖T.symm v‖ ≤ Real.sqrt lam_max * ‖v‖ := fun v ↦ by
    let u : EuclideanSpace ℝ (Fin k) := e.repr v
    have hu_norm : ‖u‖ = ‖v‖ := e.repr.norm_map v
    have hsymm : T.symm v = D_bwd u := rfl
    rw [hsymm, ← hu_norm]
    have hsq : ‖D_bwd u‖ ^ 2 ≤ (Real.sqrt lam_max * ‖u‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change ‖dinv j * u j‖ ^ 2 ≤ Real.sqrt lam_max ^ 2 * ‖u j‖ ^ 2
      rw [norm_mul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hdj : dinv j ^ 2 ≤ Real.sqrt lam_max ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (heig j).2) 2
      exact mul_le_mul_of_nonneg_right hdj (sq_nonneg _)
    exact le_of_sq_le_sq hsq (by positivity)
  have hquad :
      ∀ v w, ⟪T v, WithLp.toLp 2 (H *ᵥ (T w).ofLp)⟫ = ∑ j : Fin k, σ j * v j * w j := by
    intro v w
    have hHTw : WithLp.toLp 2 (H *ᵥ (T w).ofLp) = ∑ j : Fin k, (d j * w j * μ j) • e j := by
      rw [hT_eq w]
      have hlin : H *ᵥ (∑ j : Fin k, (d j * w j) • e j).ofLp =
          ∑ j : Fin k, (d j * w j) • (H *ᵥ (e j).ofLp) := by
        rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul]
      rw [hlin]
      ext l
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hev := congr_fun (hHerm.mulVec_eigenvectorBasis j) l
      change (H *ᵥ (e j).ofLp) l = μ j * (e j) l at hev
      rw [hev]; ring
    rw [hT_eq v, hHTw, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    have hterm : ∀ j : Fin k,
        ⟪(d i * v i) • e i, (d j * w j * μ j) • e j⟫ =
          if i = j then σ i * v i * w i else 0 := fun j ↦ by
      rw [inner_smul_left, inner_smul_right, conj_trivial]
      split_ifs with hij
      · subst hij
        rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
        have hdsq : d i * d i * |μ i| = 1 := by
          dsimp only [d]
          rw [← mul_inv, ← sq, Real.sq_sqrt (abs_nonneg _), inv_mul_cancel₀ (hμ_pos i).ne']
        rw [hμ_sign i]
        calc d i * v i * (d i * w i * (σ i * |μ i|) * 1)
            = (d i * d i * |μ i|) * (σ i * v i * w i) := by ring
          _ = σ i * v i * w i := by rw [hdsq, one_mul]
      · rw [e.orthonormal.2 hij]; simp
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact ⟨T, σ, hσ, hT_norm, hTinv_norm, hquad⟩

/-- Spectral diagonalization of a symmetric matrix `H` with `|det H| ≥ K⁻¹` and operator norm
`‖H‖ ≤ M₁` (`K ≥ 1`, `M₁ ≥ 1`). Eigenvalues satisfy `(K * M₁ ^ k)⁻¹ ≤ |μ j| ≤ M₁`. -/
theorem exists_spectral_diag_of_det_bound {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.IsSymm) {K M₁ : ℝ} (hK : 1 ≤ K) (hM₁ : 1 ≤ M₁)
    (hdet : K⁻¹ ≤ |H.det|)
    (hop : ∀ v : EuclideanSpace ℝ (Fin k), ‖WithLp.toLp 2 (H *ᵥ v.ofLp)‖ ≤ M₁ * ‖v‖) :
    ∃ (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) (σ : Fin k → ℝ),
      IsSignTuple σ ∧
      (∀ v, ‖T v‖ ≤ Real.sqrt (K * M₁ ^ k) * ‖v‖) ∧
      (∀ v, ‖T.symm v‖ ≤ Real.sqrt M₁ * ‖v‖) ∧
      (∀ v w, ⟪T v, WithLp.toLp 2 (H *ᵥ (T w).ofLp)⟫ = ∑ j : Fin k, σ j * v j * w j) := by
  have hHerm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  have hM₁_pos : 0 < M₁ := by linarith
  have hK_pos : 0 < K := by linarith
  have hupper : ∀ j : Fin k, |hHerm.eigenvalues j| ≤ M₁ := fun j ↦ by
    let v : EuclideanSpace ℝ (Fin k) := hHerm.eigenvectorBasis j
    have hv_norm : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 j
    have hHv : WithLp.toLp 2 (H *ᵥ v.ofLp) = hHerm.eigenvalues j • v := by
      ext l
      exact congr_fun (hHerm.mulVec_eigenvectorBasis j) l
    have h := hop v
    rw [hHv, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, mul_one] at h
    exact h
  have hlower : ∀ j : Fin k, (K * M₁ ^ k)⁻¹ ≤ |hHerm.eigenvalues j| := fun j ↦ by
    have hdet_eq : |H.det| = ∏ i : Fin k, |hHerm.eigenvalues i| := by
      rw [hHerm.det_eq_prod_eigenvalues, Finset.abs_prod]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hsplit : ∏ i : Fin k, |hHerm.eigenvalues i| =
        |hHerm.eigenvalues j| * ∏ i ∈ Finset.univ.erase j, |hHerm.eigenvalues i| :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ |hHerm.eigenvalues i|)
        (Finset.mem_univ j)).symm
    have hprod_le : ∏ i ∈ Finset.univ.erase j, |hHerm.eigenvalues i| ≤ M₁ ^ k := by
      calc ∏ i ∈ Finset.univ.erase j, |hHerm.eigenvalues i|
          ≤ ∏ _ ∈ Finset.univ.erase j, M₁ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hupper i)
        _ = M₁ ^ (Finset.univ.erase j).card := Finset.prod_const _
        _ ≤ M₁ ^ k := by
            have hcard : (Finset.univ.erase j).card ≤ k := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
                Fintype.card_fin]
              omega
            exact pow_le_pow_right₀ hM₁ hcard
    have h1 : K⁻¹ ≤ |hHerm.eigenvalues j| * M₁ ^ k := by
      calc K⁻¹ ≤ |H.det| := hdet
        _ = |hHerm.eigenvalues j| * ∏ i ∈ Finset.univ.erase j, |hHerm.eigenvalues i| := by
              rw [hdet_eq, hsplit]
        _ ≤ |hHerm.eigenvalues j| * M₁ ^ k :=
              mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
    have hMk_pos : 0 < M₁ ^ k := pow_pos hM₁_pos k
    have h2 : K⁻¹ * (M₁ ^ k)⁻¹ ≤ |hHerm.eigenvalues j| := by
      rw [← div_eq_mul_inv, div_le_iff₀ hMk_pos]; exact h1
    rw [mul_inv]
    exact h2
  have hmin_pos : 0 < (K * M₁ ^ k)⁻¹ := by positivity
  obtain ⟨T, σ, hσ, hT, hTinv, hquad⟩ :=
    exists_spectral_diag_of_eig_bounds hHerm hmin_pos hM₁_pos (fun j ↦ ⟨hlower j, hupper j⟩)
  have hsqrt_inv : (Real.sqrt (K * M₁ ^ k)⁻¹)⁻¹ = Real.sqrt (K * M₁ ^ k) := by
    rw [Real.sqrt_inv, inv_inv]
  rw [hsqrt_inv] at hT
  exact ⟨T, σ, hσ, hT, hTinv, hquad⟩

/-- Spectral diagonalization of a symmetric matrix `H` within operator-norm distance `1 / 8` of
`Matrix.diagonal σ` (`IsSignTuple σ`). Every eigenvalue satisfies `7 / 8 ≤ |μ j| ≤ 9 / 8`, so both
`T` and `T⁻¹` have operator norm at most `2`. -/
theorem exists_spectral_diag_of_near_diag {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.IsSymm) {σ : Fin k → ℝ} (hσ : IsSignTuple σ)
    (hnear : ∀ v : EuclideanSpace ℝ (Fin k),
      ‖WithLp.toLp 2 ((H - Matrix.diagonal σ) *ᵥ v.ofLp)‖ ≤ (1 / 8 : ℝ) * ‖v‖) :
    ∃ (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) (σ₀ : Fin k → ℝ),
      IsSignTuple σ₀ ∧
      (∀ v, ‖T v‖ ≤ 2 * ‖v‖) ∧
      (∀ v, ‖T.symm v‖ ≤ 2 * ‖v‖) ∧
      (∀ v w, ⟪T v, WithLp.toLp 2 (H *ᵥ (T w).ofLp)⟫ = ∑ j : Fin k, σ₀ j * v j * w j) := by
  have hHerm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  have heig : ∀ j : Fin k, (7 / 8 : ℝ) ≤ |hHerm.eigenvalues j| ∧
      |hHerm.eigenvalues j| ≤ (9 / 8 : ℝ) := fun j ↦ by
    let v : EuclideanSpace ℝ (Fin k) := hHerm.eigenvectorBasis j
    have hv_norm : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 j
    let Hv : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (H *ᵥ v.ofLp)
    let Dv : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Matrix.diagonal σ *ᵥ v.ofLp)
    have hHv_norm : ‖Hv‖ = |hHerm.eigenvalues j| := by
      have hHv : Hv = hHerm.eigenvalues j • v := by
        ext l; exact congr_fun (hHerm.mulVec_eigenvectorBasis j) l
      rw [hHv, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
    have hDv_norm : ‖Dv‖ = 1 := by
      have hsq : ‖Dv‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        change ‖(Matrix.diagonal σ *ᵥ v.ofLp) l‖ ^ 2 = ‖v l‖ ^ 2
        rw [Matrix.mulVec_diagonal, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul, hσ.abs l, one_mul]
      rw [hv_norm, one_pow] at hsq
      nlinarith [norm_nonneg Dv]
    have hdiff : Hv - Dv = WithLp.toLp 2 ((H - Matrix.diagonal σ) *ᵥ v.ofLp) := by
      ext l; simp [Hv, Dv, Matrix.sub_mulVec]
    have hdist : ‖Hv - Dv‖ ≤ 1 / 8 := by
      rw [hdiff]; simpa [hv_norm] using hnear v
    have htri := abs_norm_sub_norm_le Hv Dv
    rw [hHv_norm, hDv_norm, abs_le] at htri
    exact ⟨by linarith, by linarith⟩
  obtain ⟨T, σ₀, hσ₀, hT, hTinv, hquad⟩ :=
    exists_spectral_diag_of_eig_bounds hHerm (by positivity : (0 : ℝ) < 7 / 8)
      (by positivity : (0 : ℝ) < 9 / 8) heig
  have h1 : (Real.sqrt (7 / 8 : ℝ))⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsq : (1 : ℝ) ^ 2 ≤ (2 * Real.sqrt (7 / 8 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    exact le_of_sq_le_sq hsq (by positivity)
  have h2 : Real.sqrt (9 / 8 : ℝ) ≤ 2 := by
    have hsq : Real.sqrt (9 / 8 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; norm_num
    exact le_of_sq_le_sq hsq (by positivity)
  exact ⟨T, σ₀, hσ₀,
    fun v ↦ (hT v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)),
    fun v ↦ (hTinv v).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v)),
    hquad⟩

end SpectralDiag

/-! ### Section 3: Anisotropic Separable Rescaling CLE and Support Transport -/

section SeparableRescaling

/-- Horizontal anisotropic scaling equivalence `(τ, v) ↦ (ρ * τ, ρ • T v)` on `ℝ^{k + 1}`. -/
noncomputable def sepRescaleHorizCLE {k : ℕ}
    (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  let fwd : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2
          (Fin.cons (ρ * x 0) fun j : Fin k ↦ ρ * T (hypersurfaceTailProj x) j)
        map_add' := fun x y ↦ by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [mul_add]
          · intro j; simp [map_add, mul_add]
        map_smul' := fun r x ↦ by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [mul_left_comm]
          · intro j; simp [map_smul, mul_left_comm] }
  let bwd : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2
          (Fin.cons (ρ⁻¹ * x 0) fun j : Fin k ↦ ρ⁻¹ * T.symm (hypersurfaceTailProj x) j)
        map_add' := fun x y ↦ by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [mul_add]
          · intro j; simp [map_add, mul_add]
        map_smul' := fun r x ↦ by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [mul_left_comm]
          · intro j; simp [map_smul, mul_left_comm] }
  ContinuousLinearEquiv.ofContinuousLinearMap fwd bwd
    (ContinuousLinearMap.ext fun x ↦ by
      have htail : hypersurfaceTailProj (bwd x) = ρ⁻¹ • T.symm (hypersurfaceTailProj x) := by
        ext l; rfl
      ext i; refine Fin.cases ?_ ?_ i
      · change ρ * (ρ⁻¹ * x 0) = x 0; rw [← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
      · intro j
        change ρ * T (hypersurfaceTailProj (bwd x)) j = x j.succ
        rw [htail, map_smul, ContinuousLinearEquiv.apply_symm_apply]
        simp [← mul_assoc, mul_inv_cancel₀ hρ])
    (ContinuousLinearMap.ext fun x ↦ by
      have htail : hypersurfaceTailProj (fwd x) = ρ • T (hypersurfaceTailProj x) := by
        ext l; rfl
      ext i; refine Fin.cases ?_ ?_ i
      · change ρ⁻¹ * (ρ * x 0) = x 0; rw [← mul_assoc, inv_mul_cancel₀ hρ, one_mul]
      · intro j
        change ρ⁻¹ * T.symm (hypersurfaceTailProj (fwd x)) j = x j.succ
        rw [htail, map_smul, ContinuousLinearEquiv.symm_apply_apply]
        simp [← mul_assoc, inv_mul_cancel₀ hρ])

/-- First coordinate of `sepRescaleHorizCLE T hρ x` scales `x 0` by `ρ`. -/
@[simp]
lemma sepRescaleHorizCLE_zero {k : ℕ}
    (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    {ρ : ℝ} (hρ : ρ ≠ 0) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    sepRescaleHorizCLE T hρ x 0 = ρ * x 0 := rfl

/-- Tail projection of `sepRescaleHorizCLE T hρ x` equals `ρ • T (hypersurfaceTailProj x)`. -/
@[simp]
lemma sepRescaleHorizCLE_tail {k : ℕ}
    (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    {ρ : ℝ} (hρ : ρ ≠ 0) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    hypersurfaceTailProj (sepRescaleHorizCLE T hρ x) = ρ • T (hypersurfaceTailProj x) := by
  ext j; rfl

/-- First coordinate of `(sepRescaleHorizCLE T hρ).symm x` scales `x 0` by `ρ⁻¹`. -/
@[simp]
lemma sepRescaleHorizCLE_symm_zero {k : ℕ}
    (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    {ρ : ℝ} (hρ : ρ ≠ 0) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    (sepRescaleHorizCLE T hρ).symm x 0 = ρ⁻¹ * x 0 := rfl

/-- Tail projection of `(sepRescaleHorizCLE T hρ).symm x` equals
`ρ⁻¹ • T.symm (hypersurfaceTailProj x)`. -/
@[simp]
lemma sepRescaleHorizCLE_symm_tail {k : ℕ}
    (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    {ρ : ℝ} (hρ : ρ ≠ 0) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    hypersurfaceTailProj ((sepRescaleHorizCLE T hρ).symm x) =
      ρ⁻¹ • T.symm (hypersurfaceTailProj x) := by
  ext j; rfl

/-- Full `(k + 2)`-dimensional anisotropic parabolic–spectral rescaling CLE:
`(τ, v, y) ↦ (ρ * τ, ρ • T v, d₀ * (ρ * τ) + g₀ (ρ • T v) + ρ^2 * y)`. -/
noncomputable def sepRescaleCLE {k : ℕ}
    (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (d₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    EuclideanSpace ℝ (Fin (k + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
  let fwd : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ζ ↦ WithLp.toLp 2 (Fin.snoc
          (fun i : Fin (k + 1) ↦ sepRescaleHorizCLE T hρ (hypersurfaceHorizProj ζ) i)
          (d₀ * (ρ * ζ 0) + g₀ (ρ • T (hypersurfaceTailProj (hypersurfaceHorizProj ζ))) +
            ρ ^ 2 * ζ (Fin.last (k + 1))))
        map_add' := fun ζ₁ ζ₂ ↦ by
          ext i; refine Fin.lastCases ?_ ?_ i
          · simp only [WithLp.ofLp_add, Pi.add_apply, Fin.snoc_last, map_add, smul_add]
            ring
          · intro j
            simp only [WithLp.ofLp_add, Pi.add_apply, Fin.snoc_castSucc, map_add]
        map_smul' := fun r ζ ↦ by
          ext i; refine Fin.lastCases ?_ ?_ i
          · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.snoc_last, map_smul,
              smul_comm ρ r, RingHom.id_apply]
            ring
          · intro j
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, map_smul,
              RingHom.id_apply] }
  let bwd : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ξ ↦ WithLp.toLp 2 (Fin.snoc
          (fun i : Fin (k + 1) ↦ (sepRescaleHorizCLE T hρ).symm (hypersurfaceHorizProj ξ) i)
          ((ρ ^ 2)⁻¹ * (ξ (Fin.last (k + 1)) - d₀ * ξ 0 -
            g₀ (hypersurfaceTailProj (hypersurfaceHorizProj ξ)))))
        map_add' := fun ξ₁ ξ₂ ↦ by
          ext i; refine Fin.lastCases ?_ ?_ i
          · simp only [WithLp.ofLp_add, Pi.add_apply, Fin.snoc_last, map_add]
            ring
          · intro j
            simp only [WithLp.ofLp_add, Pi.add_apply, Fin.snoc_castSucc, map_add]
        map_smul' := fun r ξ ↦ by
          ext i; refine Fin.lastCases ?_ ?_ i
          · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.snoc_last, map_smul,
              RingHom.id_apply]
            ring
          · intro j
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, map_smul,
              RingHom.id_apply] }
  ContinuousLinearEquiv.ofContinuousLinearMap fwd bwd
    (ContinuousLinearMap.ext fun ξ ↦ by
      have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
      have hhor : hypersurfaceHorizProj (bwd ξ) =
          (sepRescaleHorizCLE T hρ).symm (hypersurfaceHorizProj ξ) := by
        ext l; simp [bwd, hypersurfaceHorizProj_apply]
      have h0 : (bwd ξ) 0 = ρ⁻¹ * ξ 0 := by
        have h := congr_arg (fun w : EuclideanSpace ℝ (Fin (k + 1)) ↦ w 0) hhor
        simpa [hypersurfaceHorizProj_apply, Fin.castSucc_zero] using h
      have hlast : (bwd ξ) (Fin.last (k + 1)) =
          (ρ ^ 2)⁻¹ * (ξ (Fin.last (k + 1)) - d₀ * ξ 0 -
            g₀ (hypersurfaceTailProj (hypersurfaceHorizProj ξ))) := by
        simp [bwd]
      ext i; refine Fin.lastCases ?_ ?_ i
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          fwd, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Fin.snoc_last]
        rw [hhor, h0, hlast, sepRescaleHorizCLE_symm_tail]
        simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul]
        field_simp [hρ, hρ2]
        ring
      · intro j
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          fwd, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Fin.snoc_castSucc]
        rw [hhor, ContinuousLinearEquiv.apply_symm_apply]; rfl)
    (ContinuousLinearMap.ext fun ζ ↦ by
      have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
      have hhor : hypersurfaceHorizProj (fwd ζ) =
          sepRescaleHorizCLE T hρ (hypersurfaceHorizProj ζ) := by
        ext l; simp [fwd, hypersurfaceHorizProj_apply]
      have h0 : (fwd ζ) 0 = ρ * ζ 0 := by
        have h := congr_arg (fun w : EuclideanSpace ℝ (Fin (k + 1)) ↦ w 0) hhor
        simpa [hypersurfaceHorizProj_apply, Fin.castSucc_zero] using h
      have hlast : (fwd ζ) (Fin.last (k + 1)) =
          d₀ * (ρ * ζ 0) + g₀ (ρ • T (hypersurfaceTailProj (hypersurfaceHorizProj ζ))) +
            ρ ^ 2 * ζ (Fin.last (k + 1)) := by
        simp [fwd]
      ext i; refine Fin.lastCases ?_ ?_ i
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          bwd, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Fin.snoc_last]
        rw [hhor, h0, hlast, sepRescaleHorizCLE_tail]
        field_simp [hρ2]
        ring
      · intro j
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          bwd, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Fin.snoc_castSucc]
        rw [hhor, ContinuousLinearEquiv.symm_apply_apply]; rfl)

/-- Horizontal projection of `sepRescaleCLE T d₀ g₀ hρ ζ` agrees with
`sepRescaleHorizCLE T hρ (hypersurfaceHorizProj ζ)`. -/
@[simp]
lemma sepRescaleCLE_horiz {k : ℕ}
    (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (d₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (ζ : EuclideanSpace ℝ (Fin (k + 2))) :
    hypersurfaceHorizProj (sepRescaleCLE T d₀ g₀ hρ ζ) =
      sepRescaleHorizCLE T hρ (hypersurfaceHorizProj ζ) := by
  ext i; simp [sepRescaleCLE, hypersurfaceHorizProj_apply]

/-- Vertical coordinate of `sepRescaleCLE T d₀ g₀ hρ ζ`. -/
@[simp]
lemma sepRescaleCLE_last {k : ℕ}
    (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (d₀ : ℝ) (g₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (ζ : EuclideanSpace ℝ (Fin (k + 2))) :
    sepRescaleCLE T d₀ g₀ hρ ζ (Fin.last (k + 1)) =
      d₀ * (ρ * ζ 0) + g₀ (ρ • T (hypersurfaceTailProj (hypersurfaceHorizProj ζ))) +
        ρ ^ 2 * ζ (Fin.last (k + 1)) := by
  simp [sepRescaleCLE]

/-- Exact vertical identity under `sepRescaleCLE` and translation by
`graphPoint (hypersurfaceSeparableGraph η ψ) x_base`. -/
lemma sepRescaleCLE_vertical_sub {k : ℕ}
    (η : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin k) → ℝ)
    (x_base : EuclideanSpace ℝ (Fin (k + 1)))
    (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (g₀ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ζ : EuclideanSpace ℝ (Fin (k + 2))) :
    let L := sepRescaleCLE T (deriv η (x_base 0)) g₀ hρ.ne'
    let b := graphPoint (hypersurfaceSeparableGraph η ψ) x_base
    let ξ := L ζ + b
    let η_new := parabolicRescaleCurve η (x_base 0) ρ
    let ψ_new := fun u : EuclideanSpace ℝ (Fin k) ↦
      (ρ ^ 2)⁻¹ * (ψ (hypersurfaceTailProj x_base + ρ • T u) -
        ψ (hypersurfaceTailProj x_base) - g₀ (ρ • T u))
    ξ (Fin.last (k + 1)) - hypersurfaceSeparableGraph η ψ (hypersurfaceHorizProj ξ) =
      ρ ^ 2 * (ζ (Fin.last (k + 1)) -
        hypersurfaceSeparableGraph η_new ψ_new (hypersurfaceHorizProj ζ)) := by
  intro L b ξ η_new ψ_new
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.ne'
  have hhor : hypersurfaceHorizProj ξ =
      sepRescaleHorizCLE T hρ.ne' (hypersurfaceHorizProj ζ) + x_base := by
    ext i
    simp only [ξ, L, b, map_add, sepRescaleCLE_horiz, hypersurfaceHorizProj_apply,
      WithLp.ofLp_add, Pi.add_apply, graphPoint_castSucc]
  have h0 : hypersurfaceHorizProj ξ 0 = x_base 0 + ρ * ζ 0 := by
    rw [hhor, WithLp.ofLp_add, Pi.add_apply, sepRescaleHorizCLE_zero, hypersurfaceHorizProj_apply,
      Fin.castSucc_zero]
    ring
  have htail : hypersurfaceTailProj (hypersurfaceHorizProj ξ) =
      hypersurfaceTailProj x_base + ρ • T (hypersurfaceTailProj (hypersurfaceHorizProj ζ)) := by
    rw [hhor, map_add, sepRescaleHorizCLE_tail, add_comm]
  have hlast : ξ (Fin.last (k + 1)) =
      deriv η (x_base 0) * (ρ * ζ 0) +
        g₀ (ρ • T (hypersurfaceTailProj (hypersurfaceHorizProj ζ))) +
        ρ ^ 2 * ζ (Fin.last (k + 1)) +
        (η (x_base 0) + ψ (hypersurfaceTailProj x_base)) := by
    simp only [ξ, L, b, WithLp.ofLp_add, Pi.add_apply, sepRescaleCLE_last, graphPoint_last,
      hypersurfaceSeparableGraph_apply]
  rw [hypersurfaceSeparableGraph_apply, hypersurfaceSeparableGraph_apply, h0, htail, hlast]
  have hη_eq : η_new (hypersurfaceHorizProj ζ 0) =
      (ρ ^ 2)⁻¹ * (η (x_base 0 + ρ * ζ 0) - η (x_base 0) -
        deriv η (x_base 0) * (ρ * ζ 0)) := by
    change (η (x_base 0 + ρ * hypersurfaceHorizProj ζ 0) - η (x_base 0) -
        deriv η (x_base 0) * (ρ * hypersurfaceHorizProj ζ 0)) / ρ ^ 2 = _
    rw [hypersurfaceHorizProj_apply, Fin.castSucc_zero]
    field_simp [hρ2]
  rw [hη_eq]
  dsimp only [ψ_new]
  field_simp [hρ2]
  ring

end SeparableRescaling

/-! ### Section 4: One-Time Curvature Normalization for $C^3$ Phases -/

section RescaledPhase

/-- Iterated Fréchet derivatives of order `n ≥ 2` of an affine map `u ↦ c + L u` vanish. -/
private lemma iteratedFDeriv_const_add_clm_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (L : E →L[ℝ] ℝ) (u : E) :
    iteratedFDeriv ℝ 2 (fun z : E ↦ c + L z) u = 0 ∧
      iteratedFDeriv ℝ 3 (fun z : E ↦ c + L z) u = 0 := by
  have hfd1 : fderiv ℝ (fun z : E ↦ c + L z) = fun _ ↦ L := by
    ext z v
    have h : HasFDerivAt (fun w : E ↦ c + L w) (0 + L) z :=
      (hasFDerivAt_const c z).add L.hasFDerivAt
    rw [zero_add] at h
    exact DFunLike.congr_fun h.fderiv v
  have hfd2 : fderiv ℝ (fderiv ℝ (fun z : E ↦ c + L z)) = fun _ ↦ 0 := by
    rw [hfd1]; ext z v w; simp
  have h2 : iteratedFDeriv ℝ 2 (fun z : E ↦ c + L z) = 0 := by
    ext z m
    have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
    rw [hm, ← iteratedFDerivWithin_univ,
      iteratedFDerivWithin_two_apply' (𝕜 := ℝ) _ uniqueDiffOn_univ (Set.mem_univ z),
      fderivWithin_univ, fderivWithin_univ, hfd2]
    simp
  have h3 : iteratedFDeriv ℝ 3 (fun z : E ↦ c + L z) u = 0 := by
    ext m
    rw [← iteratedFDerivWithin_univ,
      iteratedFDerivWithin_succ_apply_left (n := 2), fderivWithin_univ]
    have h2' : iteratedFDerivWithin ℝ 2 (fun z : E ↦ c + L z) Set.univ = 0 := by
      ext z w; rw [iteratedFDerivWithin_univ]; exact congr_arg (fun F ↦ F z w) h2
    rw [h2']
    have h0 :
        fderiv ℝ (0 : E → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ) u = 0 := by
      change fderiv ℝ (fun _ : E ↦ (0 : _)) u = 0; simp
    rw [h0]; simp
  exact ⟨congr_fun h2 u, h3⟩

/-- One-time curvature normalization: given a `C^3([-1, 1]^k)` phase `ψ` with norm `≤ M`,
a basepoint `x₀ ∈ [-1, 1]^k`, a spectral CLE `T` diagonalizing `hypersurfaceHessianMatrix ψ x₀`
into `Matrix.diagonal σ` with `‖T‖ ≤ C_T`, and `r_s > 0` satisfying `r_s * M * C_T ^ 3 ≤ 1 / 16`,
the rescaled phase `ψ₀(u) = r_s⁻² (ψ(x₀ + r_s T u) - ψ(x₀) - g₀(r_s T u))` on the convex domain
`Ω = {u | x₀ + r_s T u ∈ [-1, 1]^k}` has `‖D³ ψ₀‖ ≤ 1 / 16`, symmetric Hessian on `Ω`,
and `‖(H(u) - diag σ) *ᵥ v‖ ≤ (1 / 8) * ‖v‖` for all `u ∈ Ω` with `‖u‖ ≤ 2`. -/
theorem rescaledPhase_props {k : ℕ} {ψ : EuclideanSpace ℝ (Fin k) → ℝ} {M : ℝ}
    (hψ : HasBoundedC3NormOnUnitCube k ψ M)
    {x₀ : EuclideanSpace ℝ (Fin k)} (hx₀ : x₀ ∈ unitFreqCube k)
    (T : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    {σ : Fin k → ℝ} {C_T r_s : ℝ} (hr : 0 < r_s)
    (hT_norm : ∀ v, ‖T v‖ ≤ C_T * ‖v‖)
    (hT_diag :
      ∀ v w, ⟪T v, WithLp.toLp 2 (hypersurfaceHessianMatrix ψ x₀ *ᵥ (T w).ofLp)⟫ =
        ∑ j : Fin k, σ j * v j * w j)
    (hr_small : r_s * M * C_T ^ 3 ≤ 1 / 16) :
    let E := EuclideanSpace ℝ (Fin k)
    let g₀ : E →L[ℝ] ℝ := fderivWithin ℝ ψ (unitFreqCube k) x₀
    let Ω : Set E := {u : E | x₀ + r_s • T u ∈ unitFreqCube k}
    let ψ₀ : E → ℝ :=
      fun u ↦ (r_s ^ 2)⁻¹ * (ψ (x₀ + r_s • T u) - ψ x₀ - g₀ (r_s • T u))
    Convex ℝ Ω ∧ UniqueDiffOn ℝ Ω ∧ (0 : E) ∈ Ω ∧ ContDiffOn ℝ 3 ψ₀ Ω ∧
      (∀ u ∈ Ω, (domainHessianMatrix Ω ψ₀ u).IsSymm) ∧
      (∀ u ∈ Ω, ‖iteratedFDerivWithin ℝ 3 ψ₀ Ω u‖ ≤ 1 / 16) ∧
      (∀ u ∈ Ω, ‖u‖ ≤ 2 → ∀ v : E,
        ‖WithLp.toLp 2 ((domainHessianMatrix Ω ψ₀ u - Matrix.diagonal σ) *ᵥ v.ofLp)‖ ≤
          (1 / 8 : ℝ) * ‖v‖) := by
  intro E g₀ Ω ψ₀
  let T_r : E ≃L[ℝ] E := T.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 r_s hr.ne'))
  have hTr_apply : ∀ u : E, T_r u = r_s • T u := fun _ ↦ rfl
  let s₁ : Set E := {w : E | x₀ + w ∈ unitFreqCube k}
  have hs₁_vadd : x₀ +ᵥ s₁ = unitFreqCube k := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hy
      exact ⟨y - x₀, show x₀ + (y - x₀) ∈ unitFreqCube k by rwa [add_sub_cancel], by simp⟩
  have hs₁_conv : Convex ℝ s₁ := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change x₀ + (a • w₁ + b • w₂) ∈ unitFreqCube k
    have heq : x₀ + (a • w₁ + b • w₂) = a • (x₀ + w₁) + b • (x₀ + w₂) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [heq]
    exact convex_unitFreqCube k hw₁ hw₂ ha hb hab
  have hs₁_int : (-x₀) ∈ interior s₁ := by
    have hcont : Continuous (fun w : E ↦ x₀ + w) := continuous_const.add continuous_id
    have hopen : IsOpen ((fun w : E ↦ x₀ + w) ⁻¹' interior (unitFreqCube k)) :=
      isOpen_interior.preimage hcont
    have hsub : (fun w : E ↦ x₀ + w) ⁻¹' interior (unitFreqCube k) ⊆ s₁ :=
      fun _ hw ↦ interior_subset (s := unitFreqCube k) hw
    exact interior_maximal hsub hopen (by simp [zero_mem_interior_unitFreqCube])
  have hs₁_u : UniqueDiffOn ℝ s₁ := uniqueDiffOn_convex hs₁_conv ⟨-x₀, hs₁_int⟩
  have hΩ_pre : Ω = T_r ⁻¹' s₁ := rfl
  have hΩ_conv : Convex ℝ Ω := hs₁_conv.linear_preimage T_r.toLinearMap
  have hΩ_int : T_r.symm (-x₀) ∈ interior Ω := by
    have hopen : IsOpen (T_r ⁻¹' interior s₁) := isOpen_interior.preimage T_r.continuous
    have hsub : T_r ⁻¹' interior s₁ ⊆ Ω := fun _ hu ↦ interior_subset (s := s₁) hu
    exact interior_maximal hsub hopen (by simpa using hs₁_int)
  have hΩ_u : UniqueDiffOn ℝ Ω := uniqueDiffOn_convex hΩ_conv ⟨T_r.symm (-x₀), hΩ_int⟩
  have h0_mem : (0 : E) ∈ Ω := by change x₀ + r_s • T 0 ∈ unitFreqCube k; simpa using hx₀
  let f₁ : E → ℝ := fun u ↦ ψ (x₀ + r_s • T u)
  let L_aff : E →L[ℝ] ℝ := g₀.comp (T_r : E →L[ℝ] E)
  let f₂ : E → ℝ := fun u ↦ ψ x₀ + L_aff u
  have hψ₀_eq : ψ₀ = (r_s ^ 2)⁻¹ • (f₁ - f₂) := by
    ext u
    change (r_s ^ 2)⁻¹ * (ψ (x₀ + r_s • T u) - ψ x₀ - g₀ (r_s • T u)) =
      (r_s ^ 2)⁻¹ * (ψ (x₀ + r_s • T u) - (ψ x₀ + g₀ (T_r u)))
    rw [hTr_apply]; ring
  have hf₁_sm : ContDiffOn ℝ 3 f₁ Ω := by
    have haff : ContDiff ℝ 3 (fun u : E ↦ x₀ + T_r u) := contDiff_const.add T_r.contDiff
    exact hψ.2.1.comp haff.contDiffOn (fun u hu ↦ hu)
  have hf₂_sm : ContDiff ℝ 3 f₂ := contDiff_const.add L_aff.contDiff
  have hψ₀_sm : ContDiffOn ℝ 3 ψ₀ Ω := by
    rw [hψ₀_eq]
    exact (hf₁_sm.sub hf₂_sm.contDiffOn).const_smul (r_s ^ 2)⁻¹
  -- Exact formula for iteratedFDerivWithin ℝ n ψ₀ Ω u (n = 2, 3)
  have hD_f₁ : ∀ (n : ℕ) (u : E), u ∈ Ω →
      iteratedFDerivWithin ℝ n f₁ Ω u =
        (iteratedFDerivWithin ℝ n ψ (unitFreqCube k)
          (x₀ + r_s • T u)).compContinuousLinearMap (fun _ ↦ (T_r : E →L[ℝ] E)) := fun n u hu ↦ by
    have h1 : f₁ = (fun w : E ↦ ψ (x₀ + w)) ∘ T_r := rfl
    rw [h1, hΩ_pre, T_r.iteratedFDerivWithin_comp_right (fun w ↦ ψ (x₀ + w)) hs₁_u hu n,
      iteratedFDerivWithin_comp_add_left n x₀ (T_r u), hs₁_vadd]
    rfl
  have hD2_ψ₀ : ∀ u ∈ Ω, iteratedFDerivWithin ℝ 2 ψ₀ Ω u =
      (r_s ^ 2)⁻¹ •
        ((iteratedFDerivWithin ℝ 2 ψ (unitFreqCube k)
          (x₀ + r_s • T u)).compContinuousLinearMap (fun _ ↦ (T_r : E →L[ℝ] E))) := fun u hu ↦ by
    have hsub : ContDiffWithinAt ℝ 2 (f₁ - f₂) Ω u :=
      (hf₁_sm u hu).of_le (by norm_num) |>.sub ((hf₂_sm.contDiffOn u hu).of_le (by norm_num))
    rw [hψ₀_eq, iteratedFDerivWithin_const_smul_apply hsub hΩ_u hu,
      iteratedFDerivWithin_sub_apply ((hf₁_sm u hu).of_le (by norm_num))
        ((hf₂_sm.contDiffOn u hu).of_le (by norm_num)) hΩ_u hu,
      iteratedFDerivWithin_eq_iteratedFDeriv hΩ_u (hf₂_sm.contDiffAt.of_le (by norm_num)) hu,
      (iteratedFDeriv_const_add_clm_eq_zero (ψ x₀) L_aff u).1, sub_zero, hD_f₁ 2 u hu]
  have hD3_ψ₀ : ∀ u ∈ Ω, iteratedFDerivWithin ℝ 3 ψ₀ Ω u =
      (r_s ^ 2)⁻¹ •
        ((iteratedFDerivWithin ℝ 3 ψ (unitFreqCube k)
          (x₀ + r_s • T u)).compContinuousLinearMap (fun _ ↦ (T_r : E →L[ℝ] E))) := fun u hu ↦ by
    have hsub : ContDiffWithinAt ℝ 3 (f₁ - f₂) Ω u :=
      (hf₁_sm u hu).sub (hf₂_sm.contDiffOn u hu)
    rw [hψ₀_eq, iteratedFDerivWithin_const_smul_apply hsub hΩ_u hu,
      iteratedFDerivWithin_sub_apply (hf₁_sm u hu) (hf₂_sm.contDiffOn u hu) hΩ_u hu,
      iteratedFDerivWithin_eq_iteratedFDeriv hΩ_u hf₂_sm.contDiffAt hu,
      (iteratedFDeriv_const_add_clm_eq_zero (ψ x₀) L_aff u).2, sub_zero, hD_f₁ 3 u hu]
  -- Evaluate D² ψ₀ on (v, w)
  have hD2_apply : ∀ u ∈ Ω, ∀ v w : E,
      iteratedFDerivWithin ℝ 2 ψ₀ Ω u ![v, w] =
        iteratedFDerivWithin ℝ 2 ψ (unitFreqCube k) (x₀ + r_s • T u) ![T v, T w] :=
    fun u hu v w ↦ by
      rw [hD2_ψ₀ u hu]
      simp only [smul_apply, smul_eq_mul,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe]
      have hvec :
          (fun i : Fin 2 ↦ T_r (![v, w] i)) = fun i : Fin 2 ↦ r_s • (![T v, T w] i) := by
        ext i; fin_cases i <;> rfl
      rw [hvec, ContinuousMultilinearMap.map_smul_univ]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hr.ne')]
  -- Symmetry of domainHessianMatrix Ω ψ₀ u
  have hSymm_all : ∀ u ∈ Ω, (domainHessianMatrix Ω ψ₀ u).IsSymm := fun u hu ↦ by
    have hψ_symm := isSymm_hypersurfaceHessianMatrix_of_contDiffOn
      (hψ.2.1.of_le (by norm_num)) hu
    ext i j
    rw [Matrix.transpose_apply, domainHessianMatrix_apply, domainHessianMatrix_apply,
      hD2_apply u hu, hD2_apply u hu,
      domainHessianMatrix_bilinear (unitFreqCube k), domainHessianMatrix_bilinear (unitFreqCube k),
      domainHessianMatrix_unitFreqCube,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hab : hypersurfaceHessianMatrix ψ (x₀ + r_s • T u) b a =
        hypersurfaceHessianMatrix ψ (x₀ + r_s • T u) a b :=
      congr_fun (congr_fun hψ_symm.eq a) b
    rw [hab]; ring
  -- Bound on ‖D³ ψ₀ u‖
  have hD3_bd :
      ∀ u ∈ Ω, ‖iteratedFDerivWithin ℝ 3 ψ₀ Ω u‖ ≤ 1 / 16 := fun u hu ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    rw [hD3_ψ₀ u hu]
    simp only [smul_apply, smul_eq_mul,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (pow_pos hr 2)]
    have hF3_le : ‖iteratedFDerivWithin ℝ 3 ψ (unitFreqCube k) (x₀ + r_s • T u)‖ ≤ M :=
      (hψ.2.2 (x₀ + r_s • T u) hu).2.2.2
    have hle := (iteratedFDerivWithin ℝ 3 ψ (unitFreqCube k) (x₀ + r_s • T u)).le_opNorm
      (fun i : Fin 3 ↦ T_r (m i))
    rw [Real.norm_eq_abs] at hle
    have hprod : ∏ i : Fin 3, ‖T_r (m i)‖ ≤ (r_s * C_T) ^ 3 * ∏ i : Fin 3, ‖m i‖ := by
      have hterm : ∀ i : Fin 3, ‖T_r (m i)‖ ≤ (r_s * C_T) * ‖m i‖ := fun i ↦ by
        rw [hTr_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hT_norm (m i)) hr.le
      calc ∏ i : Fin 3, ‖T_r (m i)‖
          ≤ ∏ i : Fin 3, ((r_s * C_T) * ‖m i‖) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hterm i)
        _ = (r_s * C_T) ^ 3 * ∏ i : Fin 3, ‖m i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_nn : 0 ≤ ∏ i : Fin 3, ‖m i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    calc (r_s ^ 2)⁻¹ * |iteratedFDerivWithin ℝ 3 ψ (unitFreqCube k) (x₀ + r_s • T u)
            (fun i ↦ T_r (m i))|
        ≤ (r_s ^ 2)⁻¹ * (M * ((r_s * C_T) ^ 3 * ∏ i : Fin 3, ‖m i‖)) := by
          refine mul_le_mul_of_nonneg_left (hle.trans ?_) (by positivity)
          exact mul_le_mul hF3_le hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hψ.1
      _ = (r_s * M * C_T ^ 3) * ∏ i : Fin 3, ‖m i‖ := by
          field_simp [hr.ne']
      _ ≤ (1 / 16 : ℝ) * ∏ i : Fin 3, ‖m i‖ :=
          mul_le_mul_of_nonneg_right hr_small hprod_nn
  -- Hessian at 0 equals Matrix.diagonal σ
  have hH0_eq : domainHessianMatrix Ω ψ₀ 0 = Matrix.diagonal σ := by
    ext i j
    rw [domainHessianMatrix_apply, hD2_apply 0 h0_mem, map_zero, smul_zero, add_zero,
      domainHessianMatrix_bilinear (unitFreqCube k), domainHessianMatrix_unitFreqCube, hT_diag]
    simp only [PiLp.single_apply, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hli : l = i
      · subst hli; simp [hij]
      · simp [hli]
  -- Perturbation bound for u ∈ Ω with ‖u‖ ≤ 2
  have hnear : ∀ u ∈ Ω, ‖u‖ ≤ 2 → ∀ v : E,
      ‖WithLp.toLp 2 ((domainHessianMatrix Ω ψ₀ u - Matrix.diagonal σ) *ᵥ v.ofLp)‖ ≤
        (1 / 8 : ℝ) * ‖v‖ := fun u hu hu2 v ↦ by
    rw [← hH0_eq]
    have hlip := (third_order_taylor_on_convex hΩ_conv hΩ_u hψ₀_sm (by positivity)
      hD3_bd h0_mem hu (hSymm_all 0 h0_mem)).1
    rw [sub_zero] at hlip
    calc ‖WithLp.toLp 2
            ((domainHessianMatrix Ω ψ₀ u - domainHessianMatrix Ω ψ₀ 0) *ᵥ v.ofLp)‖
        ≤ ‖iteratedFDerivWithin ℝ 2 ψ₀ Ω u - iteratedFDerivWithin ℝ 2 ψ₀ Ω 0‖ * ‖v‖ :=
          norm_domainHessianMatrix_sub_mulVec_le Ω ψ₀ u 0 v
      _ ≤ ((1 / 16 : ℝ) * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
      _ ≤ ((1 / 16 : ℝ) * 2) * ‖v‖ := by gcongr
      _ = (1 / 8 : ℝ) * ‖v‖ := by ring
  exact ⟨hΩ_conv, hΩ_u, h0_mem, hψ₀_sm, hSymm_all, hD3_bd, hnear⟩

end RescaledPhase

end MeasureTheory
