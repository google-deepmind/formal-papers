module

public import PaperLib.Geometry.SubRiemannian.CarnotDrift
public import PaperLib.Geometry.SubRiemannian.CarnotWord
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Carnot Nilpotency, Upper-Triangular Coordinate Law, and Bounded Horizontal Generation

This module develops the algebraic and smooth differential-geometric structure of arbitrary
stratified Carnot groups (`CarnotGroup`), proved under standard Lean axioms:

1. **Injectivity and smooth Gram left-inverse of `leftTransDiff`**:
   `CarnotGroup.contDiff_mulCoords_left`, `CarnotGroup.contDiff_mulCoords_right`,
   `CarnotGroup.fderiv_mulCoords_left_leftTransDiff`, `CarnotGroup.injective_leftTransDiff`, and
   `CarnotGroup.exists_contDiff_leftInverse_leftTransDiff`.
2. **Upper-triangular coordinate multiplication and nilpotency**:
   `CarnotGroup.natWeight`, `CarnotGroup.polyDil`, `CarnotGroup.truncLt`, `CarnotGroup.bchRem`,
   `CarnotGroup.mulCoords_eq_add_add_bchRem`, `CarnotGroup.mulCoords_eq_add_of_natWeight_eq_one`,
   `CarnotGroup.weightSubgroup`, `CarnotGroup.commutator_top_weightSubgroup_le`, and
   `CarnotGroup.isNilpotent`.
3. **Horizontal generation and Baire category bounded horizontal word factorization**:
   `CarnotGroup.horizontalClosure_eq_top` and
   `CarnotGroup.exists_bounded_horizontalWord_of_carnotGroup`.

## Main declarations

- `CarnotGroup.contDiff_mulCoords_left`, `CarnotGroup.contDiff_mulCoords_right`,
  `CarnotGroup.fderiv_mulCoords_left_leftTransDiff`
- `CarnotGroup.injective_leftTransDiff`, `CarnotGroup.exists_contDiff_leftInverse_leftTransDiff`
- `CarnotGroup.natWeight`, `CarnotGroup.polyDil`, `CarnotGroup.truncLt`, `CarnotGroup.bchRem`,
  `CarnotGroup.mulCoords_eq_add_add_bchRem`, `CarnotGroup.mulCoords_eq_add_of_natWeight_eq_one`,
  `CarnotGroup.weightSubgroup`, `CarnotGroup.commutator_top_weightSubgroup_le`,
  `CarnotGroup.isNilpotent`, `CarnotGroup.horizontalClosure_eq_top`,
  `CarnotGroup.exists_bounded_horizontalWord_of_carnotGroup`

## References

* Gareth Speight, Scott Zimmerman, *Directional Pliability, Whitney Extension, and Lusin
  Approximation for Curves in Carnot Groups*, arXiv:2505.14678 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped Topology InnerProductSpace commutatorElement

namespace CarnotGroup

/-! ### 1. Injectivity and Smooth Left-Inverse of `leftTransDiff` -/

section LeftTransDiffInverse

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Coordinate left-multiplication `w ↦ mulCoords u w` is $C^\infty$ for every fixed `u`. -/
theorem contDiff_mulCoords_left (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    ContDiff ℝ ⊤ (fun w : Fin (HomogeneousGroup.dim G) → ℝ ↦
      HomogeneousGroup.mulCoords (G := G) u w) :=
  HomogeneousGroup.contDiff_mulCoords.comp (contDiff_const.prodMk contDiff_id)

/-- Coordinate right-multiplication `w ↦ mulCoords w v` is $C^\infty$ for every fixed `v`. -/
theorem contDiff_mulCoords_right (v : Fin (HomogeneousGroup.dim G) → ℝ) :
    ContDiff ℝ ⊤ (fun w : Fin (HomogeneousGroup.dim G) → ℝ ↦
      HomogeneousGroup.mulCoords (G := G) w v) :=
  HomogeneousGroup.contDiff_mulCoords.comp (contDiff_id.prodMk contDiff_const)

/-- Intertwining of `leftTransDiff` with the differential of coordinate left-multiplication. -/
theorem fderiv_mulCoords_left_leftTransDiff
    (u₀ u : Fin (HomogeneousGroup.dim G) → ℝ) (v : EuclideanSpace ℝ (Fin (horDim G))) :
    (fderiv ℝ (fun w ↦ HomogeneousGroup.mulCoords (G := G) u₀ w) u)
        (leftTransDiff (G := G) u v) =
      leftTransDiff (G := G) (HomogeneousGroup.mulCoords (G := G) u₀ u) v := by
  let x₀ : G := HomogeneousGroup.coords.symm u₀
  let x : G := HomogeneousGroup.coords.symm u
  have hx : HomogeneousGroup.coords x = u := HomogeneousGroup.coords.apply_symm_apply u
  have hx₀x : HomogeneousGroup.coords (x₀ * x) = HomogeneousGroup.mulCoords (G := G) u₀ u := by
    rw [← HomogeneousGroup.mulCoords_coords]; simp [x₀, x]
  have hd₁ : HasDerivAt (fun τ : ℝ ↦ HomogeneousGroup.mulCoords (G := G) u₀
        (HomogeneousGroup.coords (x * horizontalEmbed (τ • v))))
      ((fderiv ℝ (fun w ↦ HomogeneousGroup.mulCoords (G := G) u₀ w) u)
        (leftTransDiff (G := G) u v)) 0 := by
    have hf' := ((contDiff_mulCoords_left (G := G) u₀).differentiable (by simp) u).hasFDerivAt
    have hcurve := hasDerivAt_coords_mul_horizontalEmbed x v
    rw [hx] at hcurve
    have h0 : HomogeneousGroup.coords (x * horizontalEmbed ((0 : ℝ) • v)) = u := by simp [hx]
    have hf : HasFDerivAt (fun w ↦ HomogeneousGroup.mulCoords (G := G) u₀ w)
        (fderiv ℝ (fun w ↦ HomogeneousGroup.mulCoords (G := G) u₀ w) u)
        (HomogeneousGroup.coords (x * horizontalEmbed ((0 : ℝ) • v))) := by
      rw [h0]; exact hf'
    exact hf.comp_hasDerivAt 0 hcurve
  have hd₂ : HasDerivAt (fun τ : ℝ ↦ HomogeneousGroup.coords ((x₀ * x) * horizontalEmbed (τ • v)))
      (leftTransDiff (G := G) (HomogeneousGroup.mulCoords (G := G) u₀ u) v) 0 := by
    simpa [hx₀x] using hasDerivAt_coords_mul_horizontalEmbed (x₀ * x) v
  have heq : (fun τ : ℝ ↦ HomogeneousGroup.mulCoords (G := G) u₀
        (HomogeneousGroup.coords (x * horizontalEmbed (τ • v)))) =
      fun τ : ℝ ↦ HomogeneousGroup.coords ((x₀ * x) * horizontalEmbed (τ • v)) := by
    ext τ
    rw [← HomogeneousGroup.coords.apply_symm_apply u₀, HomogeneousGroup.mulCoords_coords,
      mul_assoc]
  rw [heq] at hd₁
  exact hd₁.unique hd₂

/-- Fiberwise injectivity of `leftTransDiff u` at every coordinate point `u`. -/
theorem injective_leftTransDiff (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    Function.Injective (leftTransDiff (G := G) u) := by
  change Function.Injective (leftTransDiff (G := G) u :
    EuclideanSpace ℝ (Fin (horDim G)) →ₗ[ℝ] (Fin (HomogeneousGroup.dim G) → ℝ))
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  change leftTransDiff (G := G) u v = 0 at hv
  have hv0 : leftTransDiff (G := G) 0 v = 0 := by
    have h1 := fderiv_mulCoords_left_leftTransDiff (HomogeneousGroup.invCoords (G := G) u) u v
    have hinv : HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.invCoords (G := G) u) u =
        0 := by
      simp [HomogeneousGroup.mulCoords_def, HomogeneousGroup.invCoords_def]
    rw [hv, map_zero, hinv] at h1
    exact h1.symm
  let φ : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun t ↦ HomogeneousGroup.coords (horizontalEmbed (t • v))
  have hφ_deriv : ∀ b : ℝ, HasDerivAt φ 0 b := fun b ↦ by
    have hray0 : HasDerivAt
        (fun h : ℝ ↦ HomogeneousGroup.coords ((1 : G) * horizontalEmbed (h • v))) 0 0 := by
      simpa [HomogeneousGroup.coords_one, hv0] using hasDerivAt_coords_mul_horizontalEmbed (1 : G) v
    have hR' := ((contDiff_mulCoords_right (G := G) (φ b)).differentiable (by simp) 0).hasFDerivAt
    have h0 : HomogeneousGroup.coords ((1 : G) * horizontalEmbed ((0 : ℝ) • v)) = 0 := by simp
    have hR : HasFDerivAt (fun w ↦ HomogeneousGroup.mulCoords (G := G) w (φ b))
        (fderiv ℝ (fun w ↦ HomogeneousGroup.mulCoords (G := G) w (φ b)) 0)
        (HomogeneousGroup.coords ((1 : G) * horizontalEmbed ((0 : ℝ) • v))) := by
      rw [h0]; exact hR'
    have hcomp' := hR.comp_hasDerivAt 0 hray0
    rw [map_zero] at hcomp'
    have hcomp : HasDerivAt (fun h ↦ φ (h + b)) 0 0 := by
      refine hcomp'.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ ?_)
      dsimp [φ, Function.comp_apply]
      rw [one_mul, HomogeneousGroup.mulCoords_coords, ← horizontalEmbed_add_smul]
    have hshift : HasDerivAt (fun t : ℝ ↦ t - b) 1 b := by
      simpa using (hasDerivAt_id b).sub_const b
    have hcomp0 : HasDerivAt (fun h ↦ φ (h + b)) 0 (b - b) := by simpa [sub_self] using hcomp
    have hfin := hcomp0.scomp (h := fun t : ℝ ↦ t - b) b hshift
    simpa [Function.comp_def, sub_add_cancel] using hfin
  have hconst : φ 1 = φ 0 :=
    is_const_of_deriv_eq_zero (fun b ↦ (hφ_deriv b).differentiableAt)
      (fun b ↦ (hφ_deriv b).deriv) 1 0
  have hemb1 : horizontalEmbed v = (1 : G) := by
    apply HomogeneousGroup.coords.injective
    simpa [φ] using hconst
  calc v = piOne (horizontalEmbed v) := (piOne_horizontalEmbed v).symm
    _ = piOne (1 : G) := by rw [hemb1]
    _ = 0 := piOne_one

/-- Existence of a globally $C^\infty$ continuous-linear left-inverse family for `leftTransDiff`. -/
theorem exists_contDiff_leftInverse_leftTransDiff :
    ∃ L : (Fin (HomogeneousGroup.dim G) → ℝ) →
        ((Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (horDim G))),
      ContDiff ℝ ⊤ L ∧
      ∀ (u : Fin (HomogeneousGroup.dim G) → ℝ) (v : EuclideanSpace ℝ (Fin (horDim G))),
        L u (leftTransDiff (G := G) u v) = v := by
  let E₁ := EuclideanSpace ℝ (Fin (horDim G))
  let E₂ := EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G))
  let e₂ : (Fin (HomogeneousGroup.dim G) → ℝ) ≃L[ℝ] E₂ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ)).symm
  let B : (Fin (HomogeneousGroup.dim G) → ℝ) → (E₁ →L[ℝ] E₂) :=
    fun u ↦ (e₂ : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] E₂).comp (leftTransDiff (G := G) u)
  have hB : ContDiff ℝ ⊤ B := contDiff_const.clm_comp (contDiff_leftTransDiff (G := G))
  let adjEquiv : (E₁ →L[ℝ] E₂) ≃L[ℝ] (E₂ →L[ℝ] E₁) :=
    (ContinuousLinearMap.adjoint : (E₁ →L[ℝ] E₂) ≃ₗᵢ⋆[ℝ] (E₂ →L[ℝ] E₁)).toContinuousLinearEquiv
  let B_adj : (Fin (HomogeneousGroup.dim G) → ℝ) → (E₂ →L[ℝ] E₁) := fun u ↦ adjEquiv (B u)
  have hB_adj : ContDiff ℝ ⊤ B_adj := adjEquiv.contDiff.comp hB
  let gram : (Fin (HomogeneousGroup.dim G) → ℝ) → (E₁ →L[ℝ] E₁) :=
    fun u ↦ (B_adj u).comp (B u)
  have hgram : ContDiff ℝ ⊤ gram := hB_adj.clm_comp hB
  have hgram_inj : ∀ u, Function.Injective (gram u) := fun u ↦ by
    change Function.Injective (gram u : E₁ →ₗ[ℝ] E₁)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hgv : (gram u) v = 0 := hv
    have hin : @inner ℝ E₁ _ ((gram u) v) v = 0 := by rw [hgv, inner_zero_left]
    have hadj : @inner ℝ E₁ _ ((gram u) v) v = ‖B u v‖ ^ 2 := by
      change @inner ℝ E₁ _ ((ContinuousLinearMap.adjoint (B u)) (B u v)) v = ‖B u v‖ ^ 2
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [hadj, sq_eq_zero_iff, norm_eq_zero] at hin
    exact injective_leftTransDiff u (e₂.injective (by simpa [B] using hin))
  let gramEquiv (u : Fin (HomogeneousGroup.dim G) → ℝ) : E₁ ≃L[ℝ] E₁ :=
    (LinearEquiv.ofInjectiveEndo (gram u : E₁ →ₗ[ℝ] E₁) (hgram_inj u)).toContinuousLinearEquiv
  have hgramEquiv_coe : ∀ u, (gramEquiv u : E₁ →L[ℝ] E₁) = gram u := fun u ↦ by
    ext v; rfl
  have hinv_smooth : ContDiff ℝ ⊤ (fun u ↦ ContinuousLinearMap.inverse (gram u)) := by
    rw [contDiff_iff_contDiffAt]
    intro u
    have hc : ContDiffAt ℝ ⊤ ContinuousLinearMap.inverse (gram u) := by
      rw [← hgramEquiv_coe u]
      exact contDiffAt_map_inverse (gramEquiv u)
    exact hc.comp u hgram.contDiffAt
  let L : (Fin (HomogeneousGroup.dim G) → ℝ) →
      ((Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] E₁) :=
    fun u ↦ (ContinuousLinearMap.inverse (gram u)).comp
      ((B_adj u).comp (e₂ : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] E₂))
  refine ⟨L, hinv_smooth.clm_comp (hB_adj.clm_comp contDiff_const), fun u v ↦ ?_⟩
  change (ContinuousLinearMap.inverse (gram u)) (gram u v) = v
  rw [← hgramEquiv_coe u, ContinuousLinearMap.inverse_equiv]
  exact (gramEquiv u).symm_apply_apply v

end LeftTransDiffInverse

/-! ### 2. Upper-Triangularity of `mulCoords`, Nilpotency, and Bounded Horizontal Generation -/

section UpperTriangularAndGeneration

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Canonical natural-number dilation weight `natWeight i ∈ {1, ..., step G}` of coordinate `i`. -/
noncomputable def natWeight (i : Fin (HomogeneousGroup.dim G)) : ℕ :=
  Classical.choose (weights_mem_Icc (G := G) i)

/-- Definitional unfolding of `CarnotGroup.natWeight`. -/
theorem natWeight_def (i : Fin (HomogeneousGroup.dim G)) :
    natWeight (G := G) i = Classical.choose (weights_mem_Icc (G := G) i) := rfl

/-- Every coordinate weight is at least `1`. -/
theorem one_le_natWeight (i : Fin (HomogeneousGroup.dim G)) : 1 ≤ natWeight (G := G) i :=
  (Classical.choose_spec (weights_mem_Icc (G := G) i)).1

/-- Every coordinate weight is at most `step G`. -/
theorem natWeight_le_step (i : Fin (HomogeneousGroup.dim G)) :
    natWeight (G := G) i ≤ step G :=
  (Classical.choose_spec (weights_mem_Icc (G := G) i)).2.1

/-- Compatibility of `HomogeneousGroup.weights` with `natWeight`. -/
@[simp, grind =]
theorem weights_eq_natWeight (i : Fin (HomogeneousGroup.dim G)) :
    HomogeneousGroup.weights (G := G) i = (natWeight (G := G) i : ℝ) :=
  (Classical.choose_spec (weights_mem_Icc (G := G) i)).2.2

/-- Polynomial coordinate dilation `(r, u) ↦ (j ↦ r ^ natWeight j * u j)`, well-behaved for all
real `r : ℝ`. -/
noncomputable def polyDil (r : ℝ) (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    Fin (HomogeneousGroup.dim G) → ℝ :=
  fun j ↦ r ^ natWeight (G := G) j * u j

/-- Definitional unfolding of `CarnotGroup.polyDil`. -/
theorem polyDil_def (r : ℝ) (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    polyDil (G := G) r u = fun j ↦ r ^ natWeight (G := G) j * u j := rfl

@[simp, grind =]
theorem polyDil_apply (r : ℝ) (u : Fin (HomogeneousGroup.dim G) → ℝ)
    (j : Fin (HomogeneousGroup.dim G)) :
    polyDil (G := G) r u j = r ^ natWeight (G := G) j * u j := rfl

/-- For `r > 0`, `polyDil r` agrees with `HomogeneousGroup.dilationCLM r`. -/
theorem polyDil_eq_dilationCLM {r : ℝ} (_hr : 0 < r) (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    polyDil (G := G) r u = HomogeneousGroup.dilationCLM (G := G) r u := by
  ext j
  simp [polyDil_apply, HomogeneousGroup.dilationCLM_apply, weights_eq_natWeight]

/-- Coordinate homogeneity
`mulCoords (polyDil r u) (polyDil r v) i = r ^ natWeight i * mulCoords u v i` for `r > 0`. -/
theorem mulCoords_polyDil {r : ℝ} (hr : 0 < r) (u v : Fin (HomogeneousGroup.dim G) → ℝ)
    (i : Fin (HomogeneousGroup.dim G)) :
    HomogeneousGroup.mulCoords (G := G) (polyDil r u) (polyDil r v) i =
      r ^ natWeight (G := G) i * HomogeneousGroup.mulCoords (G := G) u v i := by
  let x : G := HomogeneousGroup.coords.symm u
  let y : G := HomogeneousGroup.coords.symm v
  have h1 : polyDil (G := G) r u = HomogeneousGroup.coords (HomogeneousGroup.dilation r x) := by
    rw [polyDil_eq_dilationCLM hr, ← HomogeneousGroup.dilationCLM_coords]; simp [x]
  have h2 : polyDil (G := G) r v = HomogeneousGroup.coords (HomogeneousGroup.dilation r y) := by
    rw [polyDil_eq_dilationCLM hr, ← HomogeneousGroup.dilationCLM_coords]; simp [y]
  rw [h1, h2, HomogeneousGroup.mulCoords_coords, ← HomogeneousGroup.dilation_mul hr,
    ← HomogeneousGroup.dilationCLM_coords, HomogeneousGroup.dilationCLM_apply,
    weights_eq_natWeight, Real.rpow_natCast]
  simp [HomogeneousGroup.mulCoords_def, x, y]

/-- Truncation of a coordinate tuple `u` to coordinates of strictly smaller weight `< m`. -/
noncomputable def truncLt (m : ℕ) (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    Fin (HomogeneousGroup.dim G) → ℝ :=
  fun j ↦ if natWeight (G := G) j < m then u j else 0

/-- Definitional unfolding of `CarnotGroup.truncLt`. -/
theorem truncLt_def (m : ℕ) (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    truncLt (G := G) m u = fun j ↦ if natWeight (G := G) j < m then u j else 0 := rfl

@[simp, grind =]
theorem truncLt_apply (m : ℕ) (u : Fin (HomogeneousGroup.dim G) → ℝ)
    (j : Fin (HomogeneousGroup.dim G)) :
    truncLt (G := G) m u j = if natWeight (G := G) j < m then u j else 0 := rfl

@[simp, grind =]
theorem truncLt_zero_vec (m : ℕ) :
    truncLt (G := G) m (0 : Fin (HomogeneousGroup.dim G) → ℝ) = 0 := by
  ext j; simp

@[simp, grind =]
theorem truncLt_one (u : Fin (HomogeneousGroup.dim G) → ℝ) :
    truncLt (G := G) 1 u = 0 := by
  ext j
  have h := one_le_natWeight (G := G) j
  simp [Nat.not_lt.mpr h]

/-- Strictly lower-weight Baker--Campbell--Hausdorff coordinate remainder
`Q_i(u, v) := mulCoords (truncLt (natWeight i) u) (truncLt (natWeight i) v) i`. -/
noncomputable def bchRem (u v : Fin (HomogeneousGroup.dim G) → ℝ)
    (i : Fin (HomogeneousGroup.dim G)) : ℝ :=
  HomogeneousGroup.mulCoords (G := G) (truncLt (natWeight i) u) (truncLt (natWeight i) v) i

/-- Definitional unfolding of `CarnotGroup.bchRem`. -/
theorem bchRem_def (u v : Fin (HomogeneousGroup.dim G) → ℝ)
    (i : Fin (HomogeneousGroup.dim G)) :
    bchRem (G := G) u v i =
      HomogeneousGroup.mulCoords (G := G) (truncLt (natWeight i) u) (truncLt (natWeight i) v) i :=
  rfl

private theorem fderiv_mulCoords_zero_zero (ξ η : Fin (HomogeneousGroup.dim G) → ℝ)
    (i : Fin (HomogeneousGroup.dim G)) :
    fderiv ℝ (fun p : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
      HomogeneousGroup.mulCoords (G := G) p.1 p.2 i) (0, 0) (ξ, η) = ξ i + η i := by
  let F : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) → ℝ :=
    fun p ↦ HomogeneousGroup.mulCoords (G := G) p.1 p.2 i
  let proj_i : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hF : ContDiff ℝ ⊤ F :=
    proj_i.contDiff.comp (HomogeneousGroup.contDiff_mulCoords (G := G))
  have hd := (hF.differentiable (by simp) (0, 0)).hasFDerivAt
  have hd_left : HasDerivAt (fun t : ℝ ↦ F (t • ξ, 0)) ((fderiv ℝ F (0, 0)) (ξ, 0)) 0 := by
    have hr : HasDerivAt (fun t : ℝ ↦ (t • ξ, (0 : Fin (HomogeneousGroup.dim G) → ℝ))) (ξ, 0) 0 :=
      HasDerivAt.prodMk (by simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const ξ)
        (hasDerivAt_const 0 0)
    have hpt : ((0 : ℝ) • ξ, (0 : Fin (HomogeneousGroup.dim G) → ℝ)) = (0, 0) := by simp
    have hd0 : HasFDerivAt F (fderiv ℝ F (0, 0)) ((0 : ℝ) • ξ, 0) := by rw [hpt]; exact hd
    exact hd0.comp_hasDerivAt 0 hr
  have hd_left' : HasDerivAt (fun t : ℝ ↦ F (t • ξ, 0)) (ξ i) 0 := by
    have heq : (fun t : ℝ ↦ F (t • ξ, 0)) = fun t : ℝ ↦ t * ξ i := by
      ext t; simp [F]
    rw [heq]; simpa using (hasDerivAt_id (0 : ℝ)).mul_const (ξ i)
  have hd_right : HasDerivAt (fun t : ℝ ↦ F (0, t • η)) ((fderiv ℝ F (0, 0)) (0, η)) 0 := by
    have hr : HasDerivAt (fun t : ℝ ↦ ((0 : Fin (HomogeneousGroup.dim G) → ℝ), t • η)) (0, η) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const 0 0)
        (by simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const η)
    have hpt : ((0 : Fin (HomogeneousGroup.dim G) → ℝ), (0 : ℝ) • η) = (0, 0) := by simp
    have hd0 : HasFDerivAt F (fderiv ℝ F (0, 0)) (0, (0 : ℝ) • η) := by rw [hpt]; exact hd
    exact hd0.comp_hasDerivAt 0 hr
  have hd_right' : HasDerivAt (fun t : ℝ ↦ F (0, t • η)) (η i) 0 := by
    have heq : (fun t : ℝ ↦ F (0, t • η)) = fun t : ℝ ↦ t * η i := by
      ext t; simp [F]
    rw [heq]; simpa using (hasDerivAt_id (0 : ℝ)).mul_const (η i)
  have hsplit : (ξ, η) = (ξ, 0) + (0, η) := by ext <;> simp
  rw [hsplit, map_add, hd_left.unique hd_left', hd_right.unique hd_right']

/-- **Upper-triangular coordinate multiplication theorem**: in any Carnot group,
`mulCoords u v i = u i + v i + bchRem u v i`, where `bchRem u v i` depends only on coordinates of
weight strictly less than `natWeight i`. -/
theorem mulCoords_eq_add_add_bchRem (u v : Fin (HomogeneousGroup.dim G) → ℝ)
    (i : Fin (HomogeneousGroup.dim G)) :
    HomogeneousGroup.mulCoords (G := G) u v i = u i + v i + bchRem (G := G) u v i := by
  let w : ℕ := natWeight (G := G) i
  let u₀ := truncLt (G := G) w u
  let v₀ := truncLt (G := G) w v
  let δu := u - u₀
  let δv := v - v₀
  have hδu_lt : ∀ j, natWeight (G := G) j < w → δu j = 0 := fun j hj ↦ by
    simp [δu, u₀, hj]
  have hδv_lt : ∀ j, natWeight (G := G) j < w → δv j = 0 := fun j hj ↦ by
    simp [δv, v₀, hj]
  let F : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) → ℝ :=
    fun p ↦ HomogeneousGroup.mulCoords (G := G) p.1 p.2 i
  let proj_i : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hF : ContDiff ℝ ⊤ F :=
    proj_i.contDiff.comp (HomogeneousGroup.contDiff_mulCoords (G := G))
  let ψ : ℝ → ℝ := fun s ↦ F (u₀ + s • δu, v₀ + s • δv)
  have hψ_deriv : ∀ s₀ : ℝ, HasDerivAt ψ (δu i + δv i) s₀ := fun s₀ ↦ by
    let a := u₀ + s₀ • δu
    let b := v₀ + s₀ • δv
    have hcurve : HasDerivAt ψ ((fderiv ℝ F (a, b)) (δu, δv)) s₀ := by
      have hp : HasDerivAt (fun s : ℝ ↦ (u₀ + s • δu, v₀ + s • δv)) (δu, δv) s₀ :=
        HasDerivAt.prodMk
          (by simpa [one_smul] using ((hasDerivAt_id s₀).smul_const δu).const_add u₀)
          (by simpa [one_smul] using ((hasDerivAt_id s₀).smul_const δv).const_add v₀)
      exact ((hF.differentiable (by simp) (a, b)).hasFDerivAt.comp_hasDerivAt s₀ hp)
    suffices hval : (fderiv ℝ F (a, b)) (δu, δv) = δu i + δv i by rwa [hval] at hcurve
    have hr_id : ∀ {r : ℝ}, 0 < r →
        (fderiv ℝ F (a, b)) (δu, δv) =
          (fderiv ℝ F (polyDil r a, polyDil r b))
            ((r ^ w)⁻¹ • polyDil r δu, (r ^ w)⁻¹ • polyDil r δv) := fun {r} hr ↦ by
      have hrw_ne : r ^ w ≠ 0 := pow_ne_zero w hr.ne'
      have hd₁ : HasDerivAt (fun t : ℝ ↦ r ^ w * F (a + t • δu, b + t • δv))
          (r ^ w * (fderiv ℝ F (a, b)) (δu, δv)) 0 := by
        have hp : HasDerivAt (fun t : ℝ ↦ (a + t • δu, b + t • δv)) (δu, δv) 0 :=
          HasDerivAt.prodMk
            (by simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const δu).const_add a)
            (by simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const δv).const_add b)
        have hf0 := (hF.differentiable (by simp) (a, b)).hasFDerivAt
        have hpt : (a + (0 : ℝ) • δu, b + (0 : ℝ) • δv) = (a, b) := by simp
        rw [← hpt] at hf0
        simpa [mul_comm] using (hf0.comp_hasDerivAt 0 hp).const_mul (r ^ w)
      have hd₂ : HasDerivAt
          (fun t : ℝ ↦ F (polyDil r a + t • polyDil r δu, polyDil r b + t • polyDil r δv))
          ((fderiv ℝ F (polyDil r a, polyDil r b)) (polyDil r δu, polyDil r δv)) 0 := by
        have hp : HasDerivAt
            (fun t : ℝ ↦ (polyDil r a + t • polyDil r δu, polyDil r b + t • polyDil r δv))
            (polyDil r δu, polyDil r δv) 0 :=
          HasDerivAt.prodMk
            (by simpa [one_smul] using
              ((hasDerivAt_id (0 : ℝ)).smul_const (polyDil r δu)).const_add (polyDil r a))
            (by simpa [one_smul] using
              ((hasDerivAt_id (0 : ℝ)).smul_const (polyDil r δv)).const_add (polyDil r b))
        have hf0 := (hF.differentiable (by simp) (polyDil r a, polyDil r b)).hasFDerivAt
        have hpt : (polyDil r a + (0 : ℝ) • polyDil r δu,
            polyDil r b + (0 : ℝ) • polyDil r δv) = (polyDil r a, polyDil r b) := by simp
        have hf0' : HasFDerivAt F (fderiv ℝ F (polyDil r a, polyDil r b))
            (polyDil r a + (0 : ℝ) • polyDil r δu, polyDil r b + (0 : ℝ) • polyDil r δv) := by
          rw [hpt]; exact hf0
        exact hf0'.comp_hasDerivAt 0 hp
      have heq : (fun t : ℝ ↦ r ^ w * F (a + t • δu, b + t • δv)) =
          fun t : ℝ ↦ F (polyDil r a + t • polyDil r δu, polyDil r b + t • polyDil r δv) := by
        ext t
        have hlin : ∀ x y : Fin (HomogeneousGroup.dim G) → ℝ,
            polyDil (G := G) r (x + t • y) = polyDil r x + t • polyDil r y := fun x y ↦ by
          ext j; simp [polyDil_apply]; ring
        dsimp [F, w]
        rw [← mulCoords_polyDil hr (a + t • δu) (b + t • δv) i, hlin, hlin]
      rw [heq] at hd₁
      have heq_d := hd₁.unique hd₂
      have hsmul : ((r ^ w)⁻¹ • polyDil r δu, (r ^ w)⁻¹ • polyDil r δv) =
          (r ^ w)⁻¹ • (polyDil r δu, polyDil r δv) := rfl
      rw [hsmul, map_smul, smul_eq_mul, ← heq_d, inv_mul_cancel_left₀ hrw_ne]
    let ξ₀ : Fin (HomogeneousGroup.dim G) → ℝ :=
      fun j ↦ if natWeight (G := G) j = w then δu j else 0
    let η₀ : Fin (HomogeneousGroup.dim G) → ℝ :=
      fun j ↦ if natWeight (G := G) j = w then δv j else 0
    have hpoly_tend : ∀ c : Fin (HomogeneousGroup.dim G) → ℝ,
        Tendsto (fun r : ℝ ↦ polyDil (G := G) r c) (𝓝[>] 0) (𝓝 0) := fun c ↦ by
      rw [tendsto_pi_nhds]; intro j
      have hk : 1 ≤ natWeight (G := G) j := one_le_natWeight j
      have h0 : Tendsto (fun r : ℝ ↦ r ^ natWeight (G := G) j * c j) (𝓝 0) (𝓝 0) := by
        have ht : Tendsto (fun r : ℝ ↦ r ^ natWeight (G := G) j * c j) (𝓝 0)
            (𝓝 ((0 : ℝ) ^ natWeight (G := G) j * c j)) :=
          ((continuous_pow (natWeight (G := G) j)).mul_const (c j)).tendsto 0
        simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hk)] using ht
      exact h0.mono_left nhdsWithin_le_nhds
    have hscale_tend : ∀ (c : Fin (HomogeneousGroup.dim G) → ℝ)
        (hc : ∀ j, natWeight (G := G) j < w → c j = 0),
        Tendsto (fun r : ℝ ↦ (r ^ w)⁻¹ • polyDil (G := G) r c) (𝓝[>] 0)
          (𝓝 (fun j ↦ if natWeight (G := G) j = w then c j else 0)) := fun c hc ↦ by
      rw [tendsto_pi_nhds]; intro j
      rcases lt_trichotomy (natWeight (G := G) j) w with hlt | heq | hgt
      · have hne : natWeight (G := G) j ≠ w := ne_of_lt hlt
        simp only [hne, ↓reduceIte]
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun r ↦ by
          simp [polyDil_apply, hc j hlt])
      · simp only [heq, ↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        simp [polyDil_apply, heq, inv_mul_cancel_left₀ (pow_ne_zero w hr.ne')]
      · have hne : natWeight (G := G) j ≠ w := ne_of_gt hgt
        simp only [hne, ↓reduceIte]
        have hpos : 1 ≤ natWeight (G := G) j - w := by omega
        have h0 : Tendsto (fun r : ℝ ↦ r ^ (natWeight (G := G) j - w) * c j) (𝓝 0) (𝓝 0) := by
          have ht : Tendsto (fun r : ℝ ↦ r ^ (natWeight (G := G) j - w) * c j) (𝓝 0)
              (𝓝 ((0 : ℝ) ^ (natWeight (G := G) j - w) * c j)) :=
            ((continuous_pow (natWeight (G := G) j - w)).mul_const (c j)).tendsto 0
          simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hpos)] using ht
        refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        simp only [Pi.smul_apply, smul_eq_mul, polyDil_apply]
        have hpow : r ^ natWeight (G := G) j = r ^ w * r ^ (natWeight (G := G) j - w) := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le]
        rw [hpow, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero w hr.ne')]
    have hrhs_tend : Tendsto
        (fun r : ℝ ↦ (fderiv ℝ F (polyDil r a, polyDil r b))
          ((r ^ w)⁻¹ • polyDil r δu, (r ^ w)⁻¹ • polyDil r δv))
        (𝓝[>] 0) (𝓝 ((fderiv ℝ F (0, 0)) (ξ₀, η₀))) := by
      have hcont_fd : Continuous (fun q :
          ((Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ)) ×
          ((Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ)) ↦
          (fderiv ℝ F q.1) q.2) := hF.continuous_fderiv_apply (by simp)
      exact (hcont_fd.tendsto ((0, 0), (ξ₀, η₀))).comp
        (((hpoly_tend a).prodMk_nhds (hpoly_tend b)).prodMk_nhds
          ((hscale_tend δu hδu_lt).prodMk_nhds (hscale_tend δv hδv_lt)))
    have hconst_tend : Tendsto
        (fun r : ℝ ↦ (fderiv ℝ F (polyDil r a, polyDil r b))
          ((r ^ w)⁻¹ • polyDil r δu, (r ^ w)⁻¹ • polyDil r δv))
        (𝓝[>] 0) (𝓝 ((fderiv ℝ F (a, b)) (δu, δv))) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); exact hr_id hr)
    have heq_lim := tendsto_nhds_unique hconst_tend hrhs_tend
    rw [heq_lim, fderiv_mulCoords_zero_zero]
    simp [ξ₀, η₀, w]
  let φ_diff : ℝ → ℝ := fun s ↦ ψ s - (δu i + δv i) * s
  have hφ_deriv0 : ∀ s : ℝ, HasDerivAt φ_diff 0 s := fun s ↦ by
    have hs := (hψ_deriv s).sub ((hasDerivAt_id s).const_mul (δu i + δv i))
    have h0 : (δu i + δv i) - (δu i + δv i) * 1 = 0 := by ring
    rw [h0] at hs
    exact hs
  have hφ_const : φ_diff 1 = φ_diff 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hφ_deriv0 s).differentiableAt)
      (fun s ↦ (hφ_deriv0 s).deriv) 1 0
  have hψ1 : ψ 1 = HomogeneousGroup.mulCoords (G := G) u v i := by
    have hu : u₀ + (1 : ℝ) • δu = u := by simp [δu]
    have hv : v₀ + (1 : ℝ) • δv = v := by simp [δv]
    dsimp [ψ, F]; rw [hu, hv]
  have hψ0 : ψ 0 = bchRem (G := G) u v i := by
    simp [ψ, F, u₀, v₀, w, bchRem_def]
  have hδi : δu i + δv i = u i + v i := by
    simp [δu, δv, u₀, v₀, w]
  dsimp [φ_diff] at hφ_const
  rw [hψ1, hψ0, hδi] at hφ_const
  linarith

/-- `bchRem` depends only on coordinates of weight `< natWeight i`. -/
theorem bchRem_congr {u u' v v' : Fin (HomogeneousGroup.dim G) → ℝ}
    {i : Fin (HomogeneousGroup.dim G)}
    (hu : truncLt (G := G) (natWeight i) u = truncLt (G := G) (natWeight i) u')
    (hv : truncLt (G := G) (natWeight i) v = truncLt (G := G) (natWeight i) v') :
    bchRem (G := G) u v i = bchRem (G := G) u' v' i := by
  rw [bchRem_def, bchRem_def, hu, hv]

/-- `bchRem u v i = 0` whenever `truncLt (natWeight i) u = 0`. -/
@[simp, grind =]
theorem bchRem_eq_zero_of_truncLt_left {u v : Fin (HomogeneousGroup.dim G) → ℝ}
    {i : Fin (HomogeneousGroup.dim G)} (hu : truncLt (G := G) (natWeight i) u = 0) :
    bchRem (G := G) u v i = 0 := by
  rw [bchRem_def, hu, HomogeneousGroup.mulCoords_zero_left, truncLt_apply,
    ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl _ h).elim)]

/-- `bchRem u v i = 0` whenever `truncLt (natWeight i) v = 0`. -/
@[simp, grind =]
theorem bchRem_eq_zero_of_truncLt_right {u v : Fin (HomogeneousGroup.dim G) → ℝ}
    {i : Fin (HomogeneousGroup.dim G)} (hv : truncLt (G := G) (natWeight i) v = 0) :
    bchRem (G := G) u v i = 0 := by
  rw [bchRem_def, hv, HomogeneousGroup.mulCoords_zero_right, truncLt_apply,
    ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl _ h).elim)]

/-- Coordinates of weight `1` are strictly additive under group multiplication. -/
theorem mulCoords_eq_add_of_natWeight_eq_one (u v : Fin (HomogeneousGroup.dim G) → ℝ)
    {i : Fin (HomogeneousGroup.dim G)} (hi : natWeight (G := G) i = 1) :
    HomogeneousGroup.mulCoords (G := G) u v i = u i + v i := by
  rw [mulCoords_eq_add_add_bchRem, bchRem_eq_zero_of_truncLt_left (by rw [hi, truncLt_one]),
    add_zero]

variable (G) in
/-- Filtration subgroup `G_m = {x : G | ∀ j, natWeight j < m → coords x j = 0}` of elements whose
coordinates of weight `< m` vanish. -/
noncomputable def weightSubgroup (m : ℕ) : Subgroup G where
  carrier := {x : G | ∀ j : Fin (HomogeneousGroup.dim G),
    natWeight (G := G) j < m → HomogeneousGroup.coords x j = 0}
  one_mem' j _ := by simp
  mul_mem' {x y} hx hy j hj := by
    have htx : truncLt (G := G) (natWeight j) (HomogeneousGroup.coords x) = 0 := by
      ext k; simp only [truncLt_apply, Pi.zero_apply]
      split_ifs with hk
      · exact hx k (hk.trans hj)
      · rfl
    rw [← HomogeneousGroup.mulCoords_coords, mulCoords_eq_add_add_bchRem,
      bchRem_eq_zero_of_truncLt_left htx, hx j hj, hy j hj, add_zero, add_zero]
  inv_mem' {x} hx j hj := by
    have htx : truncLt (G := G) (natWeight j) (HomogeneousGroup.coords x) = 0 := by
      ext k; simp only [truncLt_apply, Pi.zero_apply]
      split_ifs with hk
      · exact hx k (hk.trans hj)
      · rfl
    have h0 : HomogeneousGroup.coords (x * x⁻¹) j = 0 := by simp
    rw [← HomogeneousGroup.mulCoords_coords, mulCoords_eq_add_add_bchRem,
      bchRem_eq_zero_of_truncLt_left htx, hx j hj, zero_add, add_zero] at h0
    exact h0

@[simp, grind =]
theorem mem_weightSubgroup_iff {m : ℕ} {x : G} :
    x ∈ weightSubgroup G m ↔
      ∀ j : Fin (HomogeneousGroup.dim G),
        natWeight (G := G) j < m → HomogeneousGroup.coords x j = 0 :=
  Iff.rfl

@[simp, grind =]
theorem weightSubgroup_one : weightSubgroup G 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _ j hj
  exact absurd hj (Nat.not_lt.mpr (one_le_natWeight j))

@[simp, grind =]
theorem weightSubgroup_step_add_one : weightSubgroup G (step G + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  apply HomogeneousGroup.coords.injective
  ext j
  simpa using hx j (Nat.lt_succ_of_le (natWeight_le_step j))

/-- **Weight-filtration commutator shift**: for every `m : ℕ`,
`⁅(⊤ : Subgroup G), weightSubgroup G m⁆ ≤ weightSubgroup G (m + 1)`. -/
theorem commutator_top_weightSubgroup_le (m : ℕ) :
    ⁅(⊤ : Subgroup G), weightSubgroup G m⁆ ≤ weightSubgroup G (m + 1) := by
  rw [Subgroup.commutator_le]
  intro x _ y hy i hi
  have hinv_y : y⁻¹ ∈ weightSubgroup G m := Subgroup.inv_mem _ hy
  let w := natWeight (G := G) i
  have hwm : w ≤ m := Nat.le_of_lt_succ hi
  have hty : ∀ k ≤ m, truncLt (G := G) k (HomogeneousGroup.coords y) = 0 := fun k hk ↦ by
    ext j; simp only [truncLt_apply, Pi.zero_apply]
    split_ifs with hj
    · exact hy j (lt_of_lt_of_le hj hk)
    · rfl
  have hty_inv : ∀ k ≤ m, truncLt (G := G) k (HomogeneousGroup.coords y⁻¹) = 0 := fun k hk ↦ by
    ext j; simp only [truncLt_apply, Pi.zero_apply]
    split_ifs with hj
    · exact hinv_y j (lt_of_lt_of_le hj hk)
    · rfl
  have hxy_trunc : truncLt (G := G) w (HomogeneousGroup.coords (x * y)) =
      truncLt (G := G) w (HomogeneousGroup.coords x) := by
    ext j; simp only [truncLt_apply]
    split_ifs with hj
    · rw [← HomogeneousGroup.mulCoords_coords, mulCoords_eq_add_add_bchRem,
        bchRem_eq_zero_of_truncLt_right (hty _ (hj.le.trans hwm)), hy j (lt_of_lt_of_le hj hwm),
        add_zero, add_zero]
    · rfl
  have hxinv_trunc : truncLt (G := G) w (HomogeneousGroup.coords (x⁻¹ * y⁻¹)) =
      truncLt (G := G) w (HomogeneousGroup.coords x⁻¹) := by
    ext j; simp only [truncLt_apply]
    split_ifs with hj
    · rw [← HomogeneousGroup.mulCoords_coords, mulCoords_eq_add_add_bchRem,
        bchRem_eq_zero_of_truncLt_right (hty_inv _ (hj.le.trans hwm)),
        hinv_y j (lt_of_lt_of_le hj hwm), add_zero, add_zero]
    · rfl
  have hxy_i : HomogeneousGroup.coords (x * y) i =
      HomogeneousGroup.coords x i + HomogeneousGroup.coords y i := by
    rw [← HomogeneousGroup.mulCoords_coords, mulCoords_eq_add_add_bchRem,
      bchRem_eq_zero_of_truncLt_right (hty w hwm), add_zero]
  have hxinv_i : HomogeneousGroup.coords (x⁻¹ * y⁻¹) i =
      HomogeneousGroup.coords x⁻¹ i + HomogeneousGroup.coords y⁻¹ i := by
    rw [← HomogeneousGroup.mulCoords_coords, mulCoords_eq_add_add_bchRem,
      bchRem_eq_zero_of_truncLt_right (hty_inv w hwm), add_zero]
  have hy_cancel : HomogeneousGroup.coords y i + HomogeneousGroup.coords y⁻¹ i = 0 := by
    have h0 : HomogeneousGroup.coords (y * y⁻¹) i = 0 := by simp
    rw [← HomogeneousGroup.mulCoords_coords, mulCoords_eq_add_add_bchRem,
      bchRem_eq_zero_of_truncLt_left (hty w hwm), add_zero] at h0
    exact h0
  have hxx_cancel : HomogeneousGroup.coords x i + HomogeneousGroup.coords x⁻¹ i +
      bchRem (G := G) (HomogeneousGroup.coords x) (HomogeneousGroup.coords x⁻¹) i = 0 := by
    have h0 : HomogeneousGroup.coords (x * x⁻¹) i = 0 := by simp
    rwa [← HomogeneousGroup.mulCoords_coords, mulCoords_eq_add_add_bchRem] at h0
  have hcomm_eq : ⁅x, y⁆ = (x * y) * (x⁻¹ * y⁻¹) := by rw [commutatorElement_def, mul_assoc]
  rw [hcomm_eq, ← HomogeneousGroup.mulCoords_coords, mulCoords_eq_add_add_bchRem,
    bchRem_congr hxy_trunc hxinv_trunc, hxy_i, hxinv_i]
  linarith

variable (G) in
/-- **Every Carnot group is nilpotent** (`Group.IsNilpotent G`), of nilpotency class at most
`step G`. -/
instance isNilpotent : Group.IsNilpotent G := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  have hle : ∀ m : ℕ, (⊤ : Subgroup G).lowerCentralSeries m ≤ weightSubgroup G (m + 1) := by
    intro m
    induction m with
    | zero => rw [Subgroup.lowerCentralSeries_zero, weightSubgroup_one]
    | succ m ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      calc ⁅(⊤ : Subgroup G).lowerCentralSeries m, (⊤ : Subgroup G)⁆
        _ = ⁅(⊤ : Subgroup G), (⊤ : Subgroup G).lowerCentralSeries m⁆ :=
            Subgroup.commutator_comm _ _
        _ ≤ ⁅(⊤ : Subgroup G), weightSubgroup G (m + 1)⁆ := Subgroup.commutator_mono le_rfl ih
        _ ≤ weightSubgroup G (m + 2) := commutator_top_weightSubgroup_le (m + 1)
  refine ⟨step G, ?_⟩
  rw [← le_bot_iff, ← weightSubgroup_step_add_one (G := G)]
  exact hle (step G)

/-- In any nilpotent group `Γ`, a subgroup `H` satisfying `H ⊔ commutator Γ = ⊤` equals `⊤`. -/
private theorem eq_top_of_sup_commutator_eq_top {Γ : Type*} [Group Γ] [Group.IsNilpotent Γ]
    (H : Subgroup Γ) (h : H ⊔ commutator Γ = ⊤) : H = ⊤ := by
  revert H
  refine Group.nilpotent_center_quotient_ind (P := fun Γ _ _ ↦
    ∀ (H : Subgroup Γ), H ⊔ commutator Γ = ⊤ → H = ⊤) Γ ?_ ?_
  · intro Γ _ _ H _
    exact Subsingleton.elim H ⊤
  · intro Γ _ _ ih H h
    let q : Γ →* Γ ⧸ Subgroup.center Γ := QuotientGroup.mk' (Subgroup.center Γ)
    have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective _
    have hmap : H.map q ⊔ commutator (Γ ⧸ Subgroup.center Γ) = ⊤ := by
      rw [eq_top_iff]
      rintro y -
      obtain ⟨g, rfl⟩ := hsurj y
      have hg : g ∈ H ⊔ commutator Γ := h.symm ▸ Subgroup.mem_top g
      have hcomm_map : (commutator Γ).map q ≤ commutator (Γ ⧸ Subgroup.center Γ) := by
        rw [Subgroup.map_le_iff_le_comap, commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨a, b, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_comap, map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      have hsup_map : (H ⊔ commutator Γ).map q ≤ H.map q ⊔ commutator (Γ ⧸ Subgroup.center Γ) := by
        rw [Subgroup.map_sup]
        exact sup_le_sup_left hcomm_map _
      exact hsup_map (Subgroup.mem_map_of_mem q hg)
    have hquot_top : H.map q = ⊤ := ih (H.map q) hmap
    have hHZ : ∀ g : Γ, ∃ x ∈ H, ∃ z ∈ Subgroup.center Γ, g = x * z := fun g ↦ by
      have hqg : q g ∈ H.map q := hquot_top.symm ▸ Subgroup.mem_top (q g)
      obtain ⟨x, hxH, hqx⟩ := Subgroup.mem_map.mp hqg
      have hz : x⁻¹ * g ∈ Subgroup.center Γ := by
        rw [← QuotientGroup.ker_mk' (Subgroup.center Γ), MonoidHom.mem_ker]
        change q (x⁻¹ * g) = 1
        rw [map_mul, map_inv, hqx, inv_mul_cancel]
      exact ⟨x, hxH, x⁻¹ * g, hz, (mul_inv_cancel_left x g).symm⟩
    have hcomm_le : commutator Γ ≤ H := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨g₁, g₂, rfl⟩
      obtain ⟨x₁, hx₁, z₁, hz₁, rfl⟩ := hHZ g₁
      obtain ⟨x₂, hx₂, z₂, hz₂, rfl⟩ := hHZ g₂
      rw [Subgroup.mem_center_iff] at hz₁ hz₂
      have heq : ⁅x₁ * z₁, x₂ * z₂⁆ = ⁅x₁, x₂⁆ := by
        rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev]
        calc x₁ * z₁ * (x₂ * z₂) * (z₁⁻¹ * x₁⁻¹) * (z₂⁻¹ * x₂⁻¹)
          _ = x₁ * (z₁ * x₂) * (z₂ * z₁⁻¹) * x₁⁻¹ * (z₂⁻¹ * x₂⁻¹) := by group
          _ = x₁ * (x₂ * z₁) * (z₁⁻¹ * z₂) * x₁⁻¹ * (z₂⁻¹ * x₂⁻¹) := by
              rw [hz₁ x₂, ← hz₂ z₁⁻¹]
          _ = x₁ * x₂ * (z₂ * x₁⁻¹) * z₂⁻¹ * x₂⁻¹ := by group
          _ = x₁ * x₂ * (x₁⁻¹ * z₂) * z₂⁻¹ * x₂⁻¹ := by rw [hz₂ x₁⁻¹]
          _ = x₁ * x₂ * x₁⁻¹ * x₂⁻¹ := by group
      rw [SetLike.mem_coe, heq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hx₁ hx₂)
        (Subgroup.inv_mem _ hx₁)) (Subgroup.inv_mem _ hx₂)
    rw [← sup_eq_left.mpr hcomm_le, h]

/-- Coordinate horizontal basis steps generate the entire Carnot group `G` as an abstract group. -/
theorem horizontalClosure_eq_top :
    Subgroup.closure
        {g : G | ∃ (j : Fin (horDim G)) (s : ℝ),
          g = horizontalEmbed (s • EuclideanSpace.single j 1)} = ⊤ := by
  let S : Set G := {g : G | ∃ (j : Fin (horDim G)) (s : ℝ),
    g = horizontalEmbed (s • EuclideanSpace.single j 1)}
  let H : Subgroup G := Subgroup.closure S
  apply eq_top_of_sup_commutator_eq_top H
  rw [eq_top_iff]
  rintro g -
  let v : EuclideanSpace ℝ (Fin (horDim G)) := piOne g
  let L : List G := List.ofFn fun j : Fin (horDim G) ↦
    horizontalEmbed ((v j) • EuclideanSpace.single j 1)
  have hL_mem : L.prod ∈ H :=
    Subgroup.list_prod_mem _ fun x hx ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact Subgroup.subset_closure ⟨j, v j, rfl⟩
  have hpi_prod : ∀ {n : ℕ} (f : Fin n → G),
      piOne (List.ofFn f).prod = ∑ k : Fin n, piOne (f k) := by
    intro n; induction n with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [List.ofFn_succ, List.prod_cons, piOne_mul, Fin.sum_univ_succ, ih]
  have hpi_L : piOne L.prod = v := by
    dsimp [L]
    rw [hpi_prod]
    ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      piOne_horizontalEmbed, PiLp.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_univ]
  have hker : L.prod⁻¹ * g ∈ commutator G := by
    apply ker_piOne_le_commutator
    rw [piOne_mul, piOne_inv, hpi_L, neg_add_cancel]
  have hdecomp : g = L.prod * (L.prod⁻¹ * g) := (mul_inv_cancel_left L.prod g).symm
  rw [hdecomp]
  exact Subgroup.mul_mem_sup hL_mem hker

/-- Cyclic horizontal basis index sequence `0, ..., horDim G - 1` repeated `m` times. -/
private def cycIdx (m : ℕ) : Fin (m * horDim G) → Fin (horDim G) :=
  fun k ↦ ⟨k.val % horDim G, Nat.mod_lt _ (horDim_pos (G := G))⟩

/-- Compact `m`-cycle bounded horizontal word set `W_m ⊆ G`. -/
private noncomputable def cycWordSet (m : ℕ) : Set G :=
  (fun s : Fin (m * horDim G) → ℝ ↦
    horizontalWord (fun k ↦ EuclideanSpace.single (cycIdx (G := G) m k) 1) s) ''
      closedBall 0 (m : ℝ)

private theorem isClosed_cycWordSet (m : ℕ) : IsClosed (cycWordSet (G := G) m) := by
  have hcont : Continuous (fun s : Fin (m * horDim G) → ℝ ↦
      horizontalWord (fun k ↦ EuclideanSpace.single (cycIdx (G := G) m k) 1) s) := by
    have heq : (fun s : Fin (m * horDim G) → ℝ ↦
        horizontalWord (fun k ↦ EuclideanSpace.single (cycIdx (G := G) m k) 1) s) =
      HomogeneousGroup.coords.symm ∘
        (fun s ↦ HomogeneousGroup.coords (horizontalWord
          (fun k ↦ EuclideanSpace.single (cycIdx (G := G) m k) 1) s)) := by
      ext s; simp
    rw [heq]
    exact HomogeneousGroup.coords.symm.continuous.comp
      (((contDiff_coords_horizontalWord (G := G) (m * horDim G)).comp
        (contDiff_const.prodMk contDiff_id)).continuous)
  exact ((isCompact_closedBall (0 : Fin (m * horDim G) → ℝ) m).image hcont).isClosed

private theorem mul_mem_cycWordSet {m₁ m₂ : ℕ} {x y : G}
    (hx : x ∈ cycWordSet (G := G) m₁) (hy : y ∈ cycWordSet (G := G) m₂) :
    x * y ∈ cycWordSet (G := G) (m₁ + m₂) := by
  obtain ⟨s₁, hs₁, rfl⟩ := hx
  obtain ⟨s₂, hs₂, rfl⟩ := hy
  let d := horDim G
  let s : Fin ((m₁ + m₂) * d) → ℝ := fun k ↦
    if hk : k.val < m₁ * d then s₁ ⟨k.val, hk⟩
    else s₂ ⟨k.val - m₁ * d, by
      have hk_lt : k.val < (m₁ + m₂) * d := k.isLt
      have hadd : (m₁ + m₂) * d = m₁ * d + m₂ * d := Nat.add_mul m₁ m₂ d
      have hsub : k.val - m₁ * d < m₂ * d := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk)
        (hadd ▸ hk_lt)
      exact hsub⟩
  refine ⟨s, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
    dsimp [s]
    split_ifs with hk
    · have h1 := (norm_le_pi_norm s₁ ⟨k.val, hk⟩).trans
        (by simpa [dist_zero_right] using mem_closedBall.mp hs₁)
      exact h1.trans (by exact_mod_cast Nat.le_add_right m₁ m₂)
    · have hk_lt : k.val < (m₁ + m₂) * d := k.isLt
      have hadd : (m₁ + m₂) * d = m₁ * d + m₂ * d := Nat.add_mul m₁ m₂ d
      have hsub : k.val - m₁ * d < m₂ * d := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk)
        (hadd ▸ hk_lt)
      have h2 := (norm_le_pi_norm s₂ ⟨k.val - m₁ * d, hsub⟩).trans
        (by simpa [dist_zero_right] using mem_closedBall.mp hs₂)
      exact h2.trans (by exact_mod_cast Nat.le_add_left m₂ m₁)
  · have hlist : List.ofFn (fun k : Fin ((m₁ + m₂) * d) ↦
        signedHorizontalStep (s k) (EuclideanSpace.single (cycIdx (G := G) (m₁ + m₂) k) 1)) =
      List.ofFn (fun k : Fin (m₁ * d) ↦
        signedHorizontalStep (s₁ k) (EuclideanSpace.single (cycIdx (G := G) m₁ k) 1)) ++
      List.ofFn (fun k : Fin (m₂ * d) ↦
        signedHorizontalStep (s₂ k) (EuclideanSpace.single (cycIdx (G := G) m₂ k) 1)) := by
      apply List.ext_getElem
      · simp [Nat.add_mul]
      · intro k hk1 _
        have hlen : k < (m₁ + m₂) * d := by simpa using hk1
        rw [List.getElem_ofFn]
        by_cases hk : k < m₁ * d
        · rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]
          simp [s, hk, cycIdx]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          have hmod : k % d = (k - m₁ * d) % d := by
            have hk_eq : k = (k - m₁ * d) + m₁ * d := by omega
            conv_lhs => rw [hk_eq, Nat.add_mul_mod_self_right]
          have hadd : (m₁ + m₂) * d = m₁ * d + m₂ * d := Nat.add_mul m₁ m₂ d
          have hsub : k - m₁ * d < m₂ * d := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk)
            (hadd ▸ hlen)
          have hidx : cycIdx (G := G) (m₁ + m₂) ⟨k, hlen⟩ =
              cycIdx (G := G) m₂ ⟨k - m₁ * d, hsub⟩ := by
            ext; exact hmod
          simp [s, hk, hidx]
    change horizontalWord (fun k ↦ EuclideanSpace.single (cycIdx (G := G) (m₁ + m₂) k) 1) s =
      horizontalWord (fun k ↦ EuclideanSpace.single (cycIdx (G := G) m₁ k) 1) s₁ *
        horizontalWord (fun k ↦ EuclideanSpace.single (cycIdx (G := G) m₂ k) 1) s₂
    rw [horizontalWord_def, horizontalWord_def, horizontalWord_def, ← List.prod_append, ← hlist]

private theorem cycWordSet_mono {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    cycWordSet (G := G) m₁ ⊆ cycWordSet (G := G) m₂ := by
  intro x hx
  have h1 : (1 : G) ∈ cycWordSet (G := G) (m₂ - m₁) :=
    ⟨0, mem_closedBall_self (Nat.cast_nonneg _), by simp⟩
  have hprod := mul_mem_cycWordSet hx h1
  rwa [mul_one, Nat.add_sub_of_le hle] at hprod

private theorem gen_mem_cycWordSet (j : Fin (horDim G)) (t : ℝ) :
    ∃ m : ℕ, horizontalEmbed (t • EuclideanSpace.single j 1) ∈ cycWordSet (G := G) m := by
  let m : ℕ := max 1 ⌈|t|⌉₊
  have hm1 : 1 ≤ m := le_max_left _ _
  have ht_le : |t| ≤ (m : ℝ) := (Nat.le_ceil |t|).trans (by exact_mod_cast le_max_right 1 ⌈|t|⌉₊)
  have hmem1 : horizontalEmbed (t • EuclideanSpace.single j 1) ∈ cycWordSet (G := G) m := by
    let s_pad : Fin (m * horDim G) → ℝ := fun k ↦ if k.val = j.val then t else 0
    refine ⟨s_pad, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg m)).mpr fun k ↦ ?_
      dsimp [s_pad]; split_ifs
      · simpa [Real.norm_eq_abs] using ht_le
      · simp
    · have hj_lt : j.val < m * horDim G :=
        lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_left _ hm1)
      let k₀ : Fin (m * horDim G) := ⟨j.val, hj_lt⟩
      have hcyc : cycIdx (G := G) m k₀ = j := by
        ext; exact Nat.mod_eq_of_lt j.isLt
      have hprod_single : ∀ {N : ℕ} (f : Fin N → G) (i₀ : Fin N),
          (∀ k, k ≠ i₀ → f k = 1) → (List.ofFn f).prod = f i₀ := by
        intro N; induction N with
        | zero => intro _ i₀; exact Fin.elim0 i₀
        | succ n ih =>
          intro f i₀ hf
          rw [List.ofFn_succ, List.prod_cons]
          rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨i', rfl⟩
          · have htail : (List.ofFn fun k : Fin n ↦ f k.succ).prod = 1 :=
              List.prod_eq_one fun x hx ↦ by
                obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
                exact hf k.succ (Fin.succ_ne_zero k)
            rw [htail, mul_one]
          · rw [hf 0 (Fin.succ_ne_zero i').symm, one_mul,
              ih (fun k ↦ f k.succ) i' (fun k hk ↦ hf k.succ (Fin.succ_inj.not.mpr hk))]
      change horizontalWord (fun k ↦ EuclideanSpace.single (cycIdx (G := G) m k) 1) s_pad = _
      rw [horizontalWord_def,
        hprod_single _ k₀ (fun k hk ↦ by
          have hne : k.val ≠ j.val := fun hv ↦ hk (Fin.ext hv)
          simp [s_pad, hne])]
      simp [s_pad, k₀, hcyc, signedHorizontalStep_def]
  exact ⟨m, hmem1⟩

private theorem iUnion_cycWordSet_eq_univ :
    (⋃ m : ℕ, cycWordSet (G := G) m) = Set.univ := by
  let U : Subgroup G :=
    { carrier := {x : G | (∃ m, x ∈ cycWordSet (G := G) m) ∧ (∃ m, x⁻¹ ∈ cycWordSet (G := G) m)}
      one_mem' := ⟨⟨0, 0, mem_closedBall_self (Nat.cast_nonneg 0), by simp⟩,
        ⟨0, 0, mem_closedBall_self (Nat.cast_nonneg 0), by simp⟩⟩
      mul_mem' := fun {x y} ⟨⟨mx, hmx⟩, ⟨nx, hnx⟩⟩ ⟨⟨my, hmy⟩, ⟨ny, hny⟩⟩ ↦
        ⟨⟨mx + my, mul_mem_cycWordSet hmx hmy⟩,
         ⟨ny + nx, by rw [mul_inv_rev]; exact mul_mem_cycWordSet hny hnx⟩⟩
      inv_mem' := fun {x} ⟨h1, h2⟩ ↦ ⟨h2, by simpa using h1⟩ }
  have htop : (⊤ : Subgroup G) ≤ U := by
    rw [← horizontalClosure_eq_top (G := G), Subgroup.closure_le]
    rintro _ ⟨j, t, rfl⟩
    refine ⟨gen_mem_cycWordSet j t, ?_⟩
    rw [← horizontalEmbed_neg, ← neg_smul]
    exact gen_mem_cycWordSet j (-t)
  ext g
  simp only [mem_iUnion, mem_univ, iff_true]
  exact (htop (Subgroup.mem_top g)).1

/-- **Universal bounded horizontal word factorization on Carnot groups**: every Carnot group `G`
admits a fixed word length `M ≥ 1`, a basis index sequence `idx : Fin M → Fin (horDim G)`, and a
constant `C > 0` such that every `g : G` can be written as a product of `M` coordinate horizontal
steps with scalar parameters bounded by `C * homNorm g`. -/
theorem exists_bounded_horizontalWord_of_carnotGroup :
    ∃ (M : ℕ) (idx : Fin M → Fin (horDim G)) (C : ℝ),
      1 ≤ M ∧ 0 < C ∧
      ∀ g : G, ∃ s : Fin M → ℝ,
        g = horizontalWord (fun k ↦ EuclideanSpace.single (idx k) 1) s ∧
        ∀ k, |s k| ≤ C * homNorm g := by
  have hne_int : ∃ m₀ : ℕ, (interior (cycWordSet (G := G) m₀)).Nonempty := by
    by_contra h_all
    push Not at h_all
    have hnd : ∀ m : ℕ, IsNowhereDense (cycWordSet (G := G) m) := fun m ↦ by
      rw [IsNowhereDense, (isClosed_cycWordSet (G := G) m).closure_eq, h_all m]
    have hemp := interior_iUnion_eq_empty_of_isClosed_nat (isClosed_cycWordSet (G := G)) hnd
    rw [iUnion_cycWordSet_eq_univ, interior_univ] at hemp
    exact Set.univ_nonempty.ne_empty hemp
  obtain ⟨m₀, hm₀_ne⟩ := hne_int
  let m₁ : ℕ := max m₀ 1
  have hm₁_pos : 1 ≤ m₁ := le_max_right m₀ 1
  have hm₁_int : (interior (cycWordSet (G := G) m₁)).Nonempty :=
    hm₀_ne.mono (interior_mono (cycWordSet_mono (le_max_left m₀ 1)))
  obtain ⟨g₀, hg₀_int⟩ := hm₁_int
  obtain ⟨r₀, hr₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hg₀_int)
  have hg₀_mem : g₀ ∈ cycWordSet (G := G) m₁ := hball (mem_ball_self hr₀_pos)
  obtain ⟨s₀, hs₀_bd, hs₀_eq⟩ := hg₀_mem
  change horizontalWord (fun k ↦ EuclideanSpace.single (cycIdx (G := G) m₁ k) 1) s₀ = g₀ at hs₀_eq
  let N : ℕ := m₁ * horDim G
  have hN_pos : 1 ≤ N := Nat.mul_pos hm₁_pos (horDim_pos (G := G))
  let M : ℕ := 2 * N
  have hM_pos : 1 ≤ M := by omega
  let idx : Fin M → Fin (horDim G) := fun k ↦
    if hk : k.val < N then cycIdx (G := G) m₁ ⟨N - 1 - k.val, by omega⟩
    else cycIdx (G := G) m₁ ⟨k.val - N, by omega⟩
  have hcomb : ∀ s₁ s₂ : Fin N → ℝ,
      (horizontalWord (fun k ↦ EuclideanSpace.single (cycIdx (G := G) m₁ k) 1) s₁)⁻¹ *
        horizontalWord (fun k ↦ EuclideanSpace.single (cycIdx (G := G) m₁ k) 1) s₂ =
      horizontalWord (fun k ↦ EuclideanSpace.single (idx k) 1)
        (fun k ↦ if hk : k.val < N then -s₁ ⟨N - 1 - k.val, by omega⟩
          else s₂ ⟨k.val - N, by omega⟩) := fun s₁ s₂ ↦ by
    have hsplit : List.ofFn (fun k : Fin M ↦
        signedHorizontalStep
          (if hk : k.val < N then -s₁ ⟨N - 1 - k.val, by omega⟩ else s₂ ⟨k.val - N, by omega⟩)
          (EuclideanSpace.single (idx k) 1)) =
      ((List.ofFn fun k : Fin N ↦
        signedHorizontalStep (s₁ k)
          (EuclideanSpace.single (cycIdx (G := G) m₁ k) 1)).map (·⁻¹)).reverse ++
      List.ofFn (fun k : Fin N ↦
        signedHorizontalStep (s₂ k) (EuclideanSpace.single (cycIdx (G := G) m₁ k) 1)) := by
      apply List.ext_getElem
      · simp [M]; omega
      · intro k hk1 _
        have hkM : k < 2 * N := by simpa [M] using hk1
        rw [List.getElem_ofFn]
        by_cases hk : k < N
        · rw [List.getElem_append_left (by simp [hk]), List.getElem_reverse, List.getElem_map,
            List.getElem_ofFn]
          simp [idx, hk, signedHorizontalStep_inv]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          simp [idx, hk]
    rw [horizontalWord_def, horizontalWord_def, horizontalWord_def,
      List.prod_inv_reverse, ← List.prod_append, ← hsplit]
  let C : ℝ := 2 * (m₁ : ℝ) / r₀
  have hC_pos : 0 < C := div_pos (mul_pos zero_lt_two (by exact_mod_cast hm₁_pos)) hr₀_pos
  refine ⟨M, idx, C, hM_pos, hC_pos, fun g ↦ ?_⟩
  by_cases hg1 : g = 1
  · exact ⟨0, by simp [hg1], fun _ ↦ by simp [hg1]⟩
  · have hng_pos : 0 < homNorm g := homNorm_pos_iff.mpr hg1
    let R : ℝ := 2 * homNorm g / r₀
    have hR_pos : 0 < R := div_pos (mul_pos zero_lt_two hng_pos) hr₀_pos
    let y : G := HomogeneousGroup.dilation R⁻¹ g
    have hy_ball : g₀ * y ∈ ball g₀ r₀ := by
      rw [mem_ball, dist_comm, show dist g₀ (g₀ * y) = dist (g₀ * 1) (g₀ * y) by rw [mul_one],
        ← dist_mul_left g₀⁻¹ (g₀ * 1) (g₀ * y), inv_mul_cancel_left,
        inv_mul_cancel_left, dist_one_left, homNorm_dilation (inv_pos.mpr hR_pos).le]
      have hval : R⁻¹ * homNorm g = r₀ / 2 := by dsimp [R]; field_simp [hng_pos.ne', hr₀_pos.ne']
      rw [hval]; exact half_lt_self hr₀_pos
    obtain ⟨s₂, hs₂_bd, hs₂_eq⟩ := hball hy_ball
    change horizontalWord (fun k ↦ EuclideanSpace.single (cycIdx (G := G) m₁ k) 1) s₂ =
      g₀ * y at hs₂_eq
    let s_y : Fin M → ℝ := fun k ↦
      if hk : k.val < N then -s₀ ⟨N - 1 - k.val, by omega⟩ else s₂ ⟨k.val - N, by omega⟩
    have hy_eq : y = horizontalWord (fun k ↦ EuclideanSpace.single (idx k) 1) s_y := by
      have hy_prod : y = g₀⁻¹ * (g₀ * y) := (inv_mul_cancel_left g₀ y).symm
      rw [hy_prod, ← hs₂_eq, ← hs₀_eq]
      exact hcomb s₀ s₂
    refine ⟨R • s_y, ?_, fun k ↦ ?_⟩
    · calc g = HomogeneousGroup.dilation R y :=
          (HomogeneousGroup.dilation_dilation_inv hR_pos g).symm
        _ = HomogeneousGroup.dilation R
              (horizontalWord (fun k ↦ EuclideanSpace.single (idx k) 1) s_y) := by rw [hy_eq]
        _ = horizontalWord (fun k ↦ EuclideanSpace.single (idx k) 1) (R • s_y) :=
              dilation_horizontalWord hR_pos _ _
    · have hsy_le : |s_y k| ≤ (m₁ : ℝ) := by
        dsimp [s_y]
        split_ifs with hk
        · rw [abs_neg, ← Real.norm_eq_abs]
          exact (norm_le_pi_norm s₀ _).trans
            (by simpa [dist_zero_right] using mem_closedBall.mp hs₀_bd)
        · rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm s₂ _).trans
            (by simpa [dist_zero_right] using mem_closedBall.mp hs₂_bd)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hR_pos]
      calc R * |s_y k|
        _ ≤ R * (m₁ : ℝ) := mul_le_mul_of_nonneg_left hsy_le hR_pos.le
        _ = C * homNorm g := by dsimp [R, C]; ring

end UpperTriangularAndGeneration

end CarnotGroup
