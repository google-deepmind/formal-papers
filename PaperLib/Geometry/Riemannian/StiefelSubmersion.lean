/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Grassmannian
public import PaperLib.Geometry.Riemannian.StiefelBetaMetric
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Geometry.Manifold.Instances.Stiefel.Homogeneous
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Frobenius Metric on Stiefel Manifolds and the Grassmannian Riemannian Submersion

This module equips `TauCeti.stiefel E k` with its canonical ambient-Frobenius Riemannian metric
`stiefelMetric` (the $\beta = 1$ specialization of `Stiefel.betaFrameMetric` and
`Stiefel.betaMetric`), constructs the real-analytic (`C^ω`) Stiefel-to-Grassmannian quotient map
`toGrassmann`, computes the differential and exact Boumal §9.16 squared-norm identity,
characterizes the vertical and horizontal tangent spaces, and proves that `toGrassmannWithMetric`
is a smooth Riemannian submersion onto `(Gr(r, N), grassmannianMetric)` together with Riemannian
gradient lifting.

## Main declarations

* `Stiefel.stiefelAmbientEmbed`, `Stiefel.contMDiff_stiefelAmbientEmbed`,
  `Stiefel.injective_mvfderiv_stiefelAmbientEmbed`:
  analytic immersion of `stiefel E k` into `PiLp 2 (fun _ : Fin k ↦ E)`.
* `Stiefel.stiefelMetric`, `Stiefel.stiefelMetric_eq_betaFrameMetric`,
  `Stiefel.stiefelMetric_euclidean_eq_betaMetric`, `Stiefel.stiefelMetric_inner`,
  `Stiefel.stiefelMetric_inner_eq_sum`,
  `Stiefel.stiefelMetric_euclidean_inner_eq_trace`,
  `Stiefel.expDomain_stiefel_eq_univ`:
  canonical ambient-Frobenius `C^∞` Riemannian metric ($\beta = 1$) on `stiefel E k` and geodesic
  completeness.
* `Stiefel.toGrassmannFrame`, `Stiefel.toGrassmann`,
  `Stiefel.contMDiff_toGrassmann`, `Stiefel.toGrassmannWithMetric`,
  `Stiefel.contMDiff_toGrassmannWithMetric`,
  `Stiefel.toGrassmannWithMetric_surjective`:
  analytic Stiefel-to-Grassmannian quotient map and metric-equipped counterpart.
* `Stiefel.embDeriv`, `Stiefel.mvfderiv_projectorEuclidean_toGrassmann`,
  `Stiefel.norm_sq_mfderiv_toGrassmannWithMetric`:
  differential `Z Yᵀ + Y Zᵀ` and Boumal §9.16 squared-norm identity.
* `Stiefel.mem_ker_mfderiv_toGrassmannWithMetric_iff`,
  `Stiefel.mem_orthogonal_ker_mfderiv_toGrassmannWithMetric_iff`,
  `Stiefel.finrank_ker_mfderiv_toGrassmannWithMetric`,
  `Stiefel.surjective_mfderiv_toGrassmannWithMetric`:
  vertical/horizontal tangent space characterizations and Rank–Nullity surjectivity.
* `Stiefel.isSubmersion_toGrassmannWithMetric`,
  `Stiefel.isRiemannianSubmersion_toGrassmannWithMetric`,
  `Stiefel.mgradient_comp_toGrassmannWithMetric`,
  `Stiefel.mfderiv_mgradient_comp_toGrassmannWithMetric`,
  `Stiefel.norm_mgradient_comp_toGrassmannWithMetric`:
  Riemannian submersion property and isometric Riemannian gradient lifting.

## References

* Jeremy Coulson, Alberto Padoan, Cyrus Mostajeran, *Geometrically robust least squares through
  manifold optimization*, arXiv:2511.03644 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Function Manifold Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti

noncomputable section

namespace Stiefel

open TauCeti TauCeti.stiefel TauCeti.finiteGrassmannian Grassmannian

section StiefelAmbientEmbedDef

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ)

/-- Canonical ambient embedding of `TauCeti.stiefel E k` into the `L²` product space
`PiLp 2 (fun _ : Fin k ↦ E)` carrying the Frobenius inner product `∑ i, ⟪Z₁ i, Z₂ i⟫`. -/
def stiefelAmbientEmbed : stiefel E k → PiLp 2 (fun _ : Fin k ↦ E) :=
  fun Y ↦ WithLp.toLp 2 Y.val

variable {E k}

/-- Unfolding identity for `stiefelAmbientEmbed`. -/
theorem stiefelAmbientEmbed_def (Y : stiefel E k) :
    stiefelAmbientEmbed E k Y = WithLp.toLp 2 Y.val := by
  rw [stiefelAmbientEmbed]

/-- Coordinate evaluation of `stiefelAmbientEmbed`. -/
@[simp]
theorem stiefelAmbientEmbed_apply (Y : stiefel E k) (i : Fin k) :
    (stiefelAmbientEmbed E k Y).ofLp i = Y.val i := by
  rw [stiefelAmbientEmbed_def, WithLp.ofLp_toLp]

end StiefelAmbientEmbedDef

section StiefelMetric

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (k : ℕ)

variable {E k}

/-- `stiefelAmbientEmbed` is real-analytic (`C^ω`) and hence `C^m` for every `m : ℕ∞ω`. -/
theorem contMDiff_stiefelAmbientEmbed {m : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
      𝓘(ℝ, PiLp 2 (fun _ : Fin k ↦ E)) m (stiefelAmbientEmbed E k) := by
  have heq : stiefelAmbientEmbed E k =
      (WithLp.linearEquiv 2 ℝ (Fin k → E)).symm.toContinuousLinearMap ∘
        ((↑) : stiefel E k → Fin k → E) := rfl
  rw [heq]
  exact ((WithLp.linearEquiv 2 ℝ (Fin k → E)).symm.toContinuousLinearMap.contDiff (n := m)
    |>.contMDiff).comp (TauCeti.contMDiff_coe_stiefel E k)

/-- Differential relation between `stiefelAmbientEmbed` and the subtype inclusion `(↑)`. -/
theorem mvfderiv_stiefelAmbientEmbed (Y : stiefel E k)
    (v : TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) Y) :
    mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
        (stiefelAmbientEmbed E k) Y v =
      WithLp.toLp 2
        (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          ((↑) : stiefel E k → Fin k → E) Y v) := by
  let L : (Fin k → E) →L[ℝ] PiLp 2 (fun _ : Fin k ↦ E) :=
    (WithLp.linearEquiv 2 ℝ (Fin k → E)).symm.toContinuousLinearMap
  have heq : stiefelAmbientEmbed E k = L ∘ ((↑) : stiefel E k → Fin k → E) := rfl
  rw [heq]
  exact L.mvfderiv_comp_apply
    ((TauCeti.contMDiff_coe_stiefel E k (r := 1)).mdifferentiableAt one_ne_zero) v

/-- `stiefelAmbientEmbed` is an immersion: its manifold differential is everywhere injective. -/
theorem injective_mvfderiv_stiefelAmbientEmbed (Y : stiefel E k) :
    Function.Injective
      (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
        (stiefelAmbientEmbed E k) Y) := by
  intro v w hvw
  rw [mvfderiv_stiefelAmbientEmbed, mvfderiv_stiefelAmbientEmbed] at hvw
  have h1 := WithLp.toLp_injective 2 hvw
  exact (TauCeti.injective_mvfderiv_iff.2 (TauCeti.injective_mfderiv_coe_stiefel Y)) h1

variable (E k)

/-- The canonical ambient-Frobenius `C^∞` Riemannian metric on `TauCeti.stiefel E k`, defined as
the $\beta = 1$ specialization of `Stiefel.betaFrameMetric` (equivalently induced by
`stiefelAmbientEmbed E k : stiefel E k → PiLp 2 (fun _ : Fin k ↦ E)`). -/
def stiefelMetric :
    Bundle.ContMDiffRiemannianMetric
      𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) ∞
      (Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
      (fun Y : stiefel E k ↦
        TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) Y) :=
  betaFrameMetric E k 1 zero_lt_one

/-- `Stiefel.stiefelMetric` is definitionally `Stiefel.betaFrameMetric` at $\beta = 1$. -/
theorem stiefelMetric_eq_betaFrameMetric :
    stiefelMetric E k = betaFrameMetric E k 1 zero_lt_one := by
  rfl

/-- On `EuclideanSpace ℝ ι`, `Stiefel.stiefelMetric` coincides with `Stiefel.betaMetric`
at $\beta = 1$. -/
theorem stiefelMetric_euclidean_eq_betaMetric {ι : Type*} [Fintype ι] (p : ℕ) :
    stiefelMetric (EuclideanSpace ℝ ι) p = betaMetric ι p 1 zero_lt_one := by
  rw [stiefelMetric_eq_betaFrameMetric, betaMetric_eq_betaFrameMetric]

variable {E k}

/-- Inner product of `stiefelMetric` via `stiefelAmbientEmbed`. -/
theorem stiefelMetric_inner (Y : stiefel E k)
    (v w : TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) Y) :
    (stiefelMetric E k).inner Y v w =
      inner ℝ
        (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          (stiefelAmbientEmbed E k) Y v)
        (mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
          (stiefelAmbientEmbed E k) Y w) := by
  rw [stiefelMetric, betaFrameMetric_inner, betaFrameBilin_one, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mvfderiv_stiefelAmbientEmbed, WithLp.ofLp_toLp, mvfderiv_stiefelAmbientEmbed,
    WithLp.ofLp_toLp]

/-- Sum-of-vectors formula `g_Y(v, w) = ∑ i : Fin k, ⟪dι_Y(v) i, dι_Y(w) i⟫` for
`stiefelMetric`. -/
theorem stiefelMetric_inner_eq_sum (Y : stiefel E k)
    (v w : TangentSpace 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ) Y) :
    (stiefelMetric E k).inner Y v w =
      ∑ i : Fin k,
        inner ℝ
          ((mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
            (stiefelAmbientEmbed E k) Y v).ofLp i)
          ((mvfderiv 𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
            (stiefelAmbientEmbed E k) Y w).ofLp i) := by
  rw [stiefelMetric_inner, PiLp.inner_apply]

/-- Matrix trace formula `g_Y(v, w) = tr(Z₁ᵀ * Z₂)` on `stiefel (EuclideanSpace ℝ (Fin N)) k`,
where `Z_a : Matrix (Fin N) (Fin k) ℝ` has `i`-th column `(d(stiefelAmbientEmbed)_Y v_a) i`. -/
theorem stiefelMetric_euclidean_inner_eq_trace {N : ℕ}
    (Y : stiefel (EuclideanSpace ℝ (Fin N)) k)
    (v w : TangentSpace
      𝓘(ℝ, Fin (k * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (k + 1).choose 2) → ℝ) Y) :
    (stiefelMetric (EuclideanSpace ℝ (Fin N)) k).inner Y v w =
      ((Matrix.of fun j i ↦
          ((mvfderiv
              𝓘(ℝ, Fin (k * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (k + 1).choose 2) → ℝ)
              (stiefelAmbientEmbed (EuclideanSpace ℝ (Fin N)) k) Y v).ofLp i).ofLp j)ᵀ *
        Matrix.of fun j i ↦
          ((mvfderiv
              𝓘(ℝ, Fin (k * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (k + 1).choose 2) → ℝ)
              (stiefelAmbientEmbed (EuclideanSpace ℝ (Fin N)) k) Y w).ofLp i).ofLp j).trace := by
  rw [stiefelMetric_inner_eq_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `TauCeti.WithMetric (stiefelMetric E k)` is geodesically complete at every point. -/
theorem isGeodesicallyCompleteAt_stiefel
    (Y : TauCeti.WithMetric (stiefelMetric E k)) :
    TauCeti.Manifold.IsGeodesicallyCompleteAt
      𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
      (TauCeti.WithMetric (stiefelMetric E k)) Y :=
  TauCeti.Manifold.isGeodesicallyCompleteAt_of_compactSpace Y

/-- The exponential map of `TauCeti.WithMetric (stiefelMetric E k)` is defined globally on every
tangent space (`expDomain = univ`). -/
theorem expDomain_stiefel_eq_univ
    (Y : TauCeti.WithMetric (stiefelMetric E k)) :
    TauCeti.Manifold.expDomain
      𝓘(ℝ, Fin (k * finrank ℝ E - (k + 1).choose 2) → ℝ)
      (TauCeti.WithMetric (stiefelMetric E k)) Y = Set.univ :=
  TauCeti.Manifold.expDomain_eq_univ_of_compactSpace Y

end StiefelMetric

/-! ### 2. Stiefel-to-Grassmannian Quotient Map and Analyticity -/

section ToGrassmann

variable {r N : ℕ}

/-- Full-rank coordinate `r`-frame associated to an orthonormal frame
`Y : stiefel (EuclideanSpace ℝ (Fin N)) r`. -/
def toGrassmannFrame (Y : stiefel (EuclideanSpace ℝ (Fin N)) r) :
    finiteFullRankFrame ℝ r N :=
  ⟨fun i ↦ (Y.val i).ofLp,
    (TauCeti.mem_stiefel_iff.1 Y.property).linearIndependent.map'
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).ker⟩

/-- Underlying coordinate function of `toGrassmannFrame Y`. -/
@[simp]
theorem coe_toGrassmannFrame (Y : stiefel (EuclideanSpace ℝ (Fin N)) r) :
    (toGrassmannFrame Y : Fin r → Fin N → ℝ) = fun i ↦ (Y.val i).ofLp := by
  rw [toGrassmannFrame]

/-- Evaluation of `toGrassmannFrame Y` at frame index `i`. -/
@[simp]
theorem toGrassmannFrame_apply (Y : stiefel (EuclideanSpace ℝ (Fin N)) r) (i : Fin r) :
    (toGrassmannFrame Y).val i = (Y.val i).ofLp := by
  rw [coe_toGrassmannFrame]

private theorem toGrassmannFrame_eq_toFullRankFrame
    (Y : stiefel (EuclideanSpace ℝ (Fin N)) r) :
    toGrassmannFrame Y = (finiteOrthonormalFrameHomeomorph r N Y).toFullRankFrame := by
  ext i : 2
  rw [toGrassmannFrame_apply, finiteOrthonormalFrame.coe_toFullRankFrame,
    coe_finiteOrthonormalFrameHomeomorph_apply]

/-- Canonical Stiefel-to-Grassmannian projection sending an orthonormal `r`-frame `Y` in
`EuclideanSpace ℝ (Fin N)` to the `r`-dimensional subspace `frameSpan (toGrassmannFrame Y)`. -/
def toGrassmann (Y : stiefel (EuclideanSpace ℝ (Fin N)) r) :
    finiteGrassmannian ℝ r N :=
  finiteGrassmannian.frameSpan (toGrassmannFrame Y)

/-- Unfolding identity for `toGrassmann`. -/
theorem toGrassmann_def (Y : stiefel (EuclideanSpace ℝ (Fin N)) r) :
    toGrassmann Y = finiteGrassmannian.frameSpan (toGrassmannFrame Y) := by
  rw [toGrassmann]

/-- The Euclidean subspace `(toGrassmann Y).toEuclidean` is the span of the vectors of `Y`. -/
@[simp]
theorem toEuclidean_toGrassmann (Y : stiefel (EuclideanSpace ℝ (Fin N)) r) :
    (toGrassmann Y).toEuclidean = Submodule.span ℝ (Set.range Y.val) := by
  rw [toGrassmann_def, finiteGrassmannian.toEuclidean_frameSpan]
  simp only [toGrassmannFrame_apply, WithLp.toLp_ofLp]

/-- Every `r`-dimensional subspace in `finiteGrassmannian ℝ r N` is spanned by a Stiefel frame. -/
theorem toGrassmann_surjective :
    Function.Surjective (toGrassmann (r := r) (N := N)) := fun V ↦ by
  obtain ⟨f, hf⟩ := finiteGrassmannian.frameSpan_toFullRankFrame_surjective V
  refine ⟨(finiteOrthonormalFrameHomeomorph r N).symm f, ?_⟩
  rw [toGrassmann_def, toGrassmannFrame_eq_toFullRankFrame, Homeomorph.apply_symm_apply]
  exact hf

/-- Orthogonal projection onto `toGrassmann Y` expands in the orthonormal basis `Y.1`:
`P_{toGrassmann Y}(x) = ∑ i : Fin r, ⟪Y.1 i, x⟫ • Y.1 i`. -/
theorem starProjectionMap_toGrassmann (Y : stiefel (EuclideanSpace ℝ (Fin N)) r)
    (x : EuclideanSpace ℝ (Fin N)) :
    finiteGrassmannian.starProjectionMap (toGrassmann Y) x =
      ∑ i : Fin r, ⟪Y.val i, x⟫_ℝ • Y.val i := by
  rw [finiteGrassmannian.starProjectionMap_def]
  exact (TauCeti.mem_stiefel_iff.1 Y.property).starProjection_apply_eq_sum
    (toEuclidean_toGrassmann Y).symm x

/-- Matrix-entry formula for `projectorEuclidean (toGrassmann Y)`:
`(projectorEuclidean (toGrassmann Y)).ofLp (a, b) = ∑ i : Fin r, (Y.1 i).ofLp a * (Y.1 i).ofLp b`.
-/
theorem projectorEuclidean_toGrassmann (Y : stiefel (EuclideanSpace ℝ (Fin N)) r)
    (p : Fin N × Fin N) :
    (finiteGrassmannian.projectorEuclidean (toGrassmann Y)).ofLp p =
      ∑ i : Fin r, (Y.val i).ofLp p.1 * (Y.val i).ofLp p.2 := by
  rw [finiteGrassmannian.projectorEuclidean_apply, starProjectionMap_toGrassmann, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he (m : Fin N) (v : EuclideanSpace ℝ (Fin N)) :
      ⟪EuclideanSpace.basisFun (Fin N) ℝ m, v⟫_ℝ = v.ofLp m := by
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [inner_smul_right, he p.1 (Y.val i), real_inner_comm, he p.2 (Y.val i), mul_comm]

/-- Continuity of `toGrassmann`. -/
@[fun_prop]
theorem continuous_toGrassmann :
    Continuous (toGrassmann (r := r) (N := N)) := by
  have heq : (toGrassmann (r := r) (N := N)) =
      (fun f : finiteOrthonormalFrame ℝ r N ↦
        finiteGrassmannian.frameSpan f.toFullRankFrame) ∘
      finiteOrthonormalFrameHomeomorph r N := by
    ext1 Y
    rw [Function.comp_apply, toGrassmann_def, toGrassmannFrame_eq_toFullRankFrame]
  rw [heq]
  exact (finiteGrassmannian.continuous_frameSpan.comp
    finiteOrthonormalFrame.continuous_toFullRankFrame).comp
    (finiteOrthonormalFrameHomeomorph r N).continuous

/-- `toGrassmann` is real-analytic (`C^ω`) and hence `C^m` for every `m : ℕ∞ω`. -/
theorem contMDiff_toGrassmann {m : ℕ∞ω} :
    ContMDiff
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin r → Fin (N - r) → ℝ) m
      (toGrassmann (r := r) (N := N)) := by
  intro Y₀
  have hle : r ≤ N := finiteGrassmannian.nonempty_iff_le.1 ⟨toGrassmann Y₀⟩
  let V₀ := toGrassmann Y₀
  let σ := Classical.choose
    (finiteGrassmannian.exists_permGraph_eq
      ((finiteGrassmannian.ambientCongrHomeomorph (𝕜 := ℝ) hle).symm V₀))
  have hV₀ : V₀ ∈ (finiteGrassmannian.graphChartAt (𝕜 := ℝ) hle σ).source := by
    rw [finiteGrassmannian.graphChartAt_source]
    obtain ⟨A, hA⟩ := Classical.choose_spec
      (finiteGrassmannian.exists_permGraph_eq
        ((finiteGrassmannian.ambientCongrHomeomorph (𝕜 := ℝ) hle).symm V₀))
    exact ⟨_, ⟨A, hA⟩, Homeomorph.apply_symm_apply _ V₀⟩
  let U : Set (stiefel (EuclideanSpace ℝ (Fin N)) r) :=
    toGrassmann ⁻¹' (finiteGrassmannian.graphChartAt (𝕜 := ℝ) hle σ).source
  have hU_open : IsOpen U :=
    (finiteGrassmannian.graphChartAt (𝕜 := ℝ) hle σ).open_source.preimage continuous_toGrassmann
  have hY₀U : Y₀ ∈ U := hV₀
  let idxB (j : Fin r) : Fin N :=
    finCongr (Nat.add_sub_of_le hle) (σ (Fin.castAdd (N - r) j))
  let idxC (k : Fin (N - r)) : Fin N :=
    finCongr (Nat.add_sub_of_le hle) (σ (Fin.natAdd r k))
  let B (F : Fin r → EuclideanSpace ℝ (Fin N)) : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j ↦ (F i).ofLp (idxB j)
  let C (F : Fin r → EuclideanSpace ℝ (Fin N)) : Matrix (Fin r) (Fin (N - r)) ℝ :=
    Matrix.of fun i k ↦ (F i).ofLp (idxC k)
  have hcoord : ∀ (i : Fin r) (p : Fin N),
      ContDiff ℝ m (fun F : Fin r → EuclideanSpace ℝ (Fin N) ↦ (F i).ofLp p) := fun i p ↦ by
    let Lp : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj p
    exact Lp.contDiff.comp (contDiff_apply ℝ _ i)
  have hB_cd : ∀ i j, ContDiff ℝ m (fun F ↦ B F i j) := fun i j ↦ hcoord i (idxB j)
  have hC_cd : ∀ i k, ContDiff ℝ m (fun F ↦ C F i k) := fun i k ↦ hcoord i (idxC k)
  have hB_det_cd : ContDiff ℝ m (fun F ↦ (B F).det) := ContDiff.matrix_det hB_cd
  have hB_adj_cd : ∀ i j, ContDiff ℝ m (fun F ↦ (B F).adjugate i j) := fun i j ↦ by
    have hupd : ∀ a b, ContDiff ℝ m
        (fun F ↦ (B F).updateRow j (Pi.single i (1 : ℝ)) a b) := fun a b ↦ by
      by_cases ha : a = j
      · subst ha; simpa [Matrix.updateRow_self] using contDiff_const
      · simpa [Matrix.updateRow_ne ha] using hB_cd a b
    simpa [Matrix.adjugate_apply] using ContDiff.matrix_det hupd
  let W : Set (Fin r → EuclideanSpace ℝ (Fin N)) := {F | (B F).det ≠ 0}
  let ψ : (Fin r → EuclideanSpace ℝ (Fin N)) → Fin r → Fin (N - r) → ℝ :=
    fun F i k ↦ ∑ j : Fin r, (B F).det⁻¹ * (B F).adjugate i j * C F j k
  have hψ_cd : ContDiffOn ℝ m ψ W := by
    refine contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun k ↦ ?_
    refine ContDiffOn.sum fun j _ ↦ ?_
    exact ((hB_det_cd.contDiffOn.inv fun F hF ↦ hF).mul (hB_adj_cd i j).contDiffOn).mul
      (hC_cd j k).contDiffOn
  have hUW : ∀ Y ∈ U, Y.val ∈ W := fun Y hY ↦ by
    have hmem : finiteGrassmannian.frameSpan (toGrassmannFrame Y) ∈
        (finiteGrassmannian.graphChartAt (𝕜 := ℝ) hle σ).source := hY
    have hunit := (finiteGrassmannian.frameSpan_mem_graphChartAt_source_iff hle σ
      (toGrassmannFrame Y)).1 hmem
    exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hcomp_chart : ContMDiffOn
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin r → Fin (N - r) → ℝ) m
      (fun Y ↦ ψ Y.val) U :=
    hψ_cd.contMDiffOn.comp
      ((TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin N)) r (r := m)).contMDiffOn.mono
        (Set.subset_univ U))
      hUW
  have hsymm_cd : ContMDiff
      𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) m
      (finiteGrassmannian.graphChartAt (𝕜 := ℝ) hle σ).symm :=
    finiteGrassmannian.contMDiff_graphChartAt_symm (𝕜 := ℝ) hle σ m
  have hfull : ContMDiffOn
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin r → Fin (N - r) → ℝ) m
      ((finiteGrassmannian.graphChartAt (𝕜 := ℝ) hle σ).symm ∘ fun Y ↦ ψ Y.val) U :=
    hsymm_cd.comp_contMDiffOn hcomp_chart
  have heq : Set.EqOn (toGrassmann (r := r) (N := N))
      ((finiteGrassmannian.graphChartAt (𝕜 := ℝ) hle σ).symm ∘ fun Y ↦ ψ Y.val) U := by
    intro Y hY
    have hunit : IsUnit (B Y.val) :=
      (finiteGrassmannian.frameSpan_mem_graphChartAt_source_iff hle σ
        (toGrassmannFrame Y)).1 hY
    have hchart : finiteGrassmannian.graphChartAt (𝕜 := ℝ) hle σ (toGrassmann Y) = ψ Y.val := by
      rw [toGrassmann_def,
        finiteGrassmannian.graphChartAt_frameSpan hle σ (toGrassmannFrame Y) hunit]
      ext i k
      simp only [ψ, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv',
        Matrix.smul_apply, smul_eq_mul, B, C, idxB, idxC, toGrassmannFrame_apply, mul_assoc]
    simp only [Function.comp_apply, ← hchart,
      (finiteGrassmannian.graphChartAt (𝕜 := ℝ) hle σ).left_inv hY]
  exact (hfull.congr heq).contMDiffAt (hU_open.mem_nhds hY₀U)

/-- Metric-equipped Stiefel-to-Grassmannian projection
`(St(r, N), stiefelMetric) → (Gr(r, N), grassmannianMetric)`. -/
def toGrassmannWithMetric :
    TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r) →
      TauCeti.WithMetric (finiteGrassmannian.grassmannianMetric r N) :=
  fun Y ↦ TauCeti.WithMetric.toWithMetric (finiteGrassmannian.grassmannianMetric r N)
    (toGrassmann Y.ofWithMetric)

/-- Unfolding identity for `toGrassmannWithMetric`. -/
theorem toGrassmannWithMetric_def
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r)) :
    toGrassmannWithMetric Y =
      TauCeti.WithMetric.toWithMetric (finiteGrassmannian.grassmannianMetric r N)
        (toGrassmann Y.ofWithMetric) := by
  rw [toGrassmannWithMetric]

/-- Underlying Grassmannian point of `toGrassmannWithMetric Y`. -/
@[simp]
theorem ofWithMetric_toGrassmannWithMetric
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r)) :
    (toGrassmannWithMetric Y).ofWithMetric = toGrassmann Y.ofWithMetric := by
  rw [toGrassmannWithMetric_def, TauCeti.WithMetric.ofWithMetric_toWithMetric]

/-- Action of `toGrassmannWithMetric` on `WithMetric.toWithMetric`. -/
@[simp]
theorem toGrassmannWithMetric_toWithMetric
    (Y : stiefel (EuclideanSpace ℝ (Fin N)) r) :
    toGrassmannWithMetric
        (TauCeti.WithMetric.toWithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r) Y) =
      TauCeti.WithMetric.toWithMetric (finiteGrassmannian.grassmannianMetric r N)
        (toGrassmann Y) := by
  rw [toGrassmannWithMetric_def, TauCeti.WithMetric.ofWithMetric_toWithMetric]

/-- `toGrassmannWithMetric` is real-analytic (`C^ω`) and hence `C^m` for every `m : ℕ∞ω`. -/
theorem contMDiff_toGrassmannWithMetric {m : ℕ∞ω} :
    ContMDiff
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin r → Fin (N - r) → ℝ) m
      (toGrassmannWithMetric (r := r) (N := N)) := by
  have heq : (toGrassmannWithMetric (r := r) (N := N)) =
      TauCeti.WithMetric.toWithMetric (finiteGrassmannian.grassmannianMetric r N) ∘
        toGrassmann ∘ TauCeti.WithMetric.ofWithMetric := rfl
  rw [heq]
  exact TauCeti.WithMetric.contMDiff_toWithMetric.comp
    (contMDiff_toGrassmann.comp TauCeti.WithMetric.contMDiff_ofWithMetric)

/-- `toGrassmannWithMetric` is surjective onto `TauCeti.WithMetric (grassmannianMetric r N)`. -/
theorem toGrassmannWithMetric_surjective :
    Function.Surjective (toGrassmannWithMetric (r := r) (N := N)) := fun V ↦ by
  obtain ⟨Y, hY⟩ := toGrassmann_surjective V.ofWithMetric
  refine ⟨TauCeti.WithMetric.toWithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r) Y, ?_⟩
  rw [toGrassmannWithMetric_toWithMetric, hY, TauCeti.WithMetric.toWithMetric_ofWithMetric]

end ToGrassmann

/-! ### 3. Differential, Vertical/Horizontal Splitting, and Riemannian Submersion -/

section Submersion

variable {r N : ℕ}

/-- Ambient tangent matrix representation of a tangent vector on
`TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r)`, pushing forward along
`ofWithMetric` and `stiefelAmbientEmbed`. -/
def embDeriv
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    (v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y) :
    PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin N)) :=
  mvfderiv 𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
    (stiefelAmbientEmbed (EuclideanSpace ℝ (Fin N)) r) Y.ofWithMetric
    (mfderiv
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      TauCeti.WithMetric.ofWithMetric Y v)

/-- Unfolding identity for `embDeriv`. -/
theorem embDeriv_def
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    (v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y) :
    embDeriv Y v =
      mvfderiv 𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        (stiefelAmbientEmbed (EuclideanSpace ℝ (Fin N)) r) Y.ofWithMetric
        (mfderiv
          𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
          𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
          TauCeti.WithMetric.ofWithMetric Y v) := by
  rw [embDeriv]

private theorem embDeriv_ofLp_eq_mvfderiv_coe
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    (v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y) :
    (embDeriv Y v).ofLp =
      mvfderiv 𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        ((↑) : stiefel (EuclideanSpace ℝ (Fin N)) r → Fin r → EuclideanSpace ℝ (Fin N))
        Y.ofWithMetric
        (mfderiv
          𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
          𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
          TauCeti.WithMetric.ofWithMetric Y v) := by
  rw [embDeriv_def, mvfderiv_stiefelAmbientEmbed, WithLp.ofLp_toLp]

/-- Continuous linear map version of `embDeriv Y`. -/
private def embDerivCLM
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r)) :
    TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y →L[ℝ]
      PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin N)) :=
  (mvfderiv 𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      (stiefelAmbientEmbed (EuclideanSpace ℝ (Fin N)) r) Y.ofWithMetric).comp
    (mfderiv
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      TauCeti.WithMetric.ofWithMetric Y)

private theorem embDerivCLM_apply
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    (v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y) :
    embDerivCLM Y v = embDeriv Y v := by
  rw [embDerivCLM, ContinuousLinearMap.comp_apply, embDeriv_def]

/-- `embDeriv Y` is injective on the tangent space at `Y`. -/
theorem embDeriv_injective
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r)) :
    Function.Injective (embDeriv Y) := by
  intro v w hvw
  rw [embDeriv_def, embDeriv_def] at hvw
  have h1 := injective_mvfderiv_stiefelAmbientEmbed Y.ofWithMetric hvw
  rwa [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h1

/-- Inner product on `WithMetric (stiefelMetric ...)` equals the `PiLp 2` inner product of
`embDeriv`. -/
theorem inner_eq_inner_embDeriv
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    (v w : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y) :
    inner ℝ v w = inner ℝ (embDeriv Y v) (embDeriv Y w) := by
  rw [TauCeti.WithMetric.inner_def, stiefelMetric_inner, ← embDeriv_def, ← embDeriv_def]

/-- Squared norm on `WithMetric (stiefelMetric ...)` equals `‖embDeriv Y v‖ ^ 2`. -/
theorem norm_sq_eq_norm_sq_embDeriv
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    (v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y) :
    ‖v‖ ^ 2 = ‖embDeriv Y v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_inner_embDeriv]

/-- Skew-symmetry tangency relation `⟪Y.1 i, Z j⟫ + ⟪Z i, Y.1 j⟫ = 0` for `Z = embDeriv Y v`. -/
theorem inner_embDeriv_add_comm
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    (v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y)
    (i j : Fin r) :
    ⟪Y.ofWithMetric.val i, (embDeriv Y v).ofLp j⟫_ℝ +
      ⟪(embDeriv Y v).ofLp i, Y.ofWithMetric.val j⟫_ℝ = 0 := by
  let w := mfderiv
    𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
    𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
    TauCeti.WithMetric.ofWithMetric Y v
  have hgram := congrFun (TauCeti.gramSym2Deriv_mfderiv_coe_stiefel Y.ofWithMetric w) s(i, j)
  rw [Pi.zero_apply] at hgram
  have hmk := TauCeti.gramSym2Deriv_apply_mk (E := EuclideanSpace ℝ (Fin N)) (k := r)
    Y.ofWithMetric.val
    (mfderiv 𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin r → EuclideanSpace ℝ (Fin N))
      ((↑) : stiefel (EuclideanSpace ℝ (Fin N)) r → Fin r → EuclideanSpace ℝ (Fin N))
      Y.ofWithMetric w) i j
  rw [hgram] at hmk
  have hZ : (embDeriv Y v).ofLp =
      mfderiv 𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → EuclideanSpace ℝ (Fin N))
        ((↑) : stiefel (EuclideanSpace ℝ (Fin N)) r → Fin r → EuclideanSpace ℝ (Fin N))
        Y.ofWithMetric w := by
    rw [embDeriv_ofLp_eq_mvfderiv_coe, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply]
  rw [hZ]
  exact hmk.symm

/-- Differential of `projectorEuclidean ∘ toGrassmann` on `stiefel (EuclideanSpace ℝ (Fin N)) r`
via the product rule on `∑ i, (Y i) ⊗ (Y i)`: in matrix coordinates `(a, b)`,
`d(P ∘ π)_Y(v)_{a, b} = ∑ i, (Z_i(a) Y_i(b) + Y_i(a) Z_i(b))` (`Z Yᵀ + Y Zᵀ`). -/
theorem mvfderiv_projectorEuclidean_toGrassmann
    (Y : stiefel (EuclideanSpace ℝ (Fin N)) r)
    (v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y)
    (p : Fin N × Fin N) :
    (mvfderiv 𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      (finiteGrassmannian.projectorEuclidean ∘ toGrassmann (r := r) (N := N)) Y v).ofLp p =
      ∑ i : Fin r,
        (((mvfderiv
            𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
            (stiefelAmbientEmbed (EuclideanSpace ℝ (Fin N)) r) Y v).ofLp i).ofLp p.1 *
          (Y.val i).ofLp p.2 +
        (Y.val i).ofLp p.1 *
          ((mvfderiv
            𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
            (stiefelAmbientEmbed (EuclideanSpace ℝ (Fin N)) r) Y v).ofLp i).ofLp p.2) := by
  let Ip : EuclideanSpace ℝ (Fin N × Fin N) →L[ℝ] ℝ := EuclideanSpace.proj p
  have hcomp_diff : MDifferentiableAt
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin N × Fin N))
      (finiteGrassmannian.projectorEuclidean ∘ toGrassmann (r := r) (N := N)) Y :=
    ((finiteGrassmannian.contMDiff_projectorEuclidean.comp
      (contMDiff_toGrassmann (r := r) (N := N) (m := ω))) Y).mdifferentiableAt (by simp)
  have hIp := Ip.mvfderiv_comp_apply hcomp_diff v
  change Ip (mvfderiv _ (finiteGrassmannian.projectorEuclidean ∘ toGrassmann) Y v) = _
  rw [← hIp]
  have hfun : Ip ∘ (finiteGrassmannian.projectorEuclidean ∘ toGrassmann (r := r) (N := N)) =
      fun W : stiefel (EuclideanSpace ℝ (Fin N)) r ↦
        ∑ i : Fin r, ((fun Q : stiefel (EuclideanSpace ℝ (Fin N)) r ↦ (Q.val i).ofLp p.1) *
          (fun Q : stiefel (EuclideanSpace ℝ (Fin N)) r ↦ (Q.val i).ofLp p.2)) W := by
    ext1 W
    exact projectorEuclidean_toGrassmann W p
  rw [hfun]
  have hcoord_diff : ∀ (i : Fin r) (q : Fin N),
      MDifferentiableAt
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, ℝ) (fun W : stiefel (EuclideanSpace ℝ (Fin N)) r ↦ (W.val i).ofLp q) Y := by
    intro i q
    let Lq : (Fin r → EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj q).comp (ContinuousLinearMap.proj i)
    exact (Lq.contDiff.contMDiff.comp
      (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin N)) r (r := 1))
        Y).mdifferentiableAt one_ne_zero
  have hcoord_deriv : ∀ (i : Fin r) (q : Fin N),
      mvfderiv 𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        (fun W : stiefel (EuclideanSpace ℝ (Fin N)) r ↦ (W.val i).ofLp q) Y v =
        ((mvfderiv
          𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
          (stiefelAmbientEmbed (EuclideanSpace ℝ (Fin N)) r) Y v).ofLp i).ofLp q := by
    intro i q
    let Lq : (Fin r → EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj q).comp (ContinuousLinearMap.proj i)
    have h1 := Lq.mvfderiv_comp_apply
      ((TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ (Fin N)) r (r := 1)).mdifferentiableAt
        one_ne_zero) v
    rw [mvfderiv_stiefelAmbientEmbed, WithLp.ofLp_toLp]
    exact h1
  have hsum := DFunLike.congr_fun
    (TauCeti.mvfderiv_fun_sum (u := Finset.univ)
      (f := fun i : Fin r ↦ (fun Q : stiefel (EuclideanSpace ℝ (Fin N)) r ↦ (Q.val i).ofLp p.1) *
        (fun Q : stiefel (EuclideanSpace ℝ (Fin N)) r ↦ (Q.val i).ofLp p.2))
      (fun i _ ↦ (hcoord_diff i p.1).mul (hcoord_diff i p.2))) v
  rw [hsum, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm := DFunLike.congr_fun
    (mvfderiv_mul (f := fun W : stiefel (EuclideanSpace ℝ (Fin N)) r ↦ (W.val i).ofLp p.1)
      (g := fun W : stiefel (EuclideanSpace ℝ (Fin N)) r ↦ (W.val i).ofLp p.2)
      (hcoord_diff i p.1) (hcoord_diff i p.2)) v
  rw [hm]
  simp only [add_apply, smul_apply, smul_eq_mul, hcoord_deriv]
  ring

/-- Operator form of `d(starProjectionMap ∘ toGrassmann)_Y v`:
`(d(P ∘ π)_Y v) x = ∑ i : Fin r, (⟪Z i, x⟫ • Y.1 i + ⟪Y.1 i, x⟫ • Z i)`. -/
theorem mvfderiv_starProjectionMap_toGrassmann_apply
    (Y : stiefel (EuclideanSpace ℝ (Fin N)) r)
    (v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y)
    (x : EuclideanSpace ℝ (Fin N)) :
    mvfderiv 𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      (finiteGrassmannian.starProjectionMap ∘ toGrassmann (r := r) (N := N)) Y v x =
      ∑ i : Fin r,
        (⟪(mvfderiv
            𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
            (stiefelAmbientEmbed (EuclideanSpace ℝ (Fin N)) r) Y v).ofLp i, x⟫_ℝ • Y.val i +
          ⟪Y.val i, x⟫_ℝ •
            (mvfderiv
              𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
              (stiefelAmbientEmbed (EuclideanSpace ℝ (Fin N)) r) Y v).ofLp i) := by
  have heq : (finiteGrassmannian.starProjectionMap ∘ toGrassmann (r := r) (N := N)) =
      (opToFrobeniusEquiv N).symm.toContinuousLinearMap ∘
        (finiteGrassmannian.projectorEuclidean ∘ toGrassmann (r := r) (N := N)) := by
    ext1 W
    simp [Function.comp_apply, finiteGrassmannian.projectorEuclidean_def]
  have hcomp_diff : MDifferentiableAt
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin N × Fin N))
      (finiteGrassmannian.projectorEuclidean ∘ toGrassmann (r := r) (N := N)) Y :=
    ((finiteGrassmannian.contMDiff_projectorEuclidean.comp
      (contMDiff_toGrassmann (r := r) (N := N) (m := ω))) Y).mdifferentiableAt (by simp)
  rw [heq,
    (opToFrobeniusEquiv N).symm.toContinuousLinearMap.mvfderiv_comp_apply
      hcomp_diff v]
  ext a
  change (opToFrobeniusEquiv N).symm
      (mvfderiv _ (finiteGrassmannian.projectorEuclidean ∘ toGrassmann) Y v) x a = _
  rw [opToFrobeniusEquiv_symm_apply, Matrix.toEuclideanCLM_apply_apply]
  simp only [Matrix.of_apply, mvfderiv_projectorEuclidean_toGrassmann Y v, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Pushing `v` along `toGrassmannWithMetric` and `projectorEuclidean` gives `Z Yᵀ + Y Zᵀ` in
coordinates for `Z = embDeriv Y v`. -/
private theorem mvfderiv_projectorEuclidean_mfderiv_toGrassmannWithMetric
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    (v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y)
    (p : Fin N × Fin N) :
    (mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
      (finiteGrassmannian.projectorEuclidean (r := r) (N := N))
      (toGrassmannWithMetric Y).ofWithMetric
      (mfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        TauCeti.WithMetric.ofWithMetric (toGrassmannWithMetric Y)
        (mfderiv
          𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
          𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
          toGrassmannWithMetric Y v))).ofLp p =
      ∑ i : Fin r,
        (((embDeriv Y v).ofLp i).ofLp p.1 * (Y.ofWithMetric.val i).ofLp p.2 +
          (Y.ofWithMetric.val i).ofLp p.1 * ((embDeriv Y v).ofLp i).ofLp p.2) := by
  let w := mfderiv
    𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
    𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
    toGrassmannWithMetric Y v
  have hcomp_eq :
      (finiteGrassmannian.projectorEuclidean (r := r) (N := N) ∘
          TauCeti.WithMetric.ofWithMetric) ∘
        toGrassmannWithMetric (r := r) (N := N) =
      (finiteGrassmannian.projectorEuclidean (r := r) (N := N) ∘
          toGrassmann (r := r) (N := N)) ∘
        TauCeti.WithMetric.ofWithMetric := by
    ext1 W
    simp [Function.comp_apply]
  have hLHS :
      mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        (finiteGrassmannian.projectorEuclidean (r := r) (N := N))
        (toGrassmannWithMetric Y).ofWithMetric
        (mfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
          TauCeti.WithMetric.ofWithMetric (toGrassmannWithMetric Y) w) =
      mvfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        ((finiteGrassmannian.projectorEuclidean (r := r) (N := N) ∘
            TauCeti.WithMetric.ofWithMetric) ∘
          toGrassmannWithMetric (r := r) (N := N)) Y v := by
    have hdiff_outer : MDifferentiableAt
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N × Fin N))
        (finiteGrassmannian.projectorEuclidean (r := r) (N := N) ∘
          TauCeti.WithMetric.ofWithMetric) (toGrassmannWithMetric Y) :=
      ((finiteGrassmannian.contMDiff_projectorEuclidean.comp
        (TauCeti.WithMetric.contMDiff_ofWithMetric (k := ω)))
        (toGrassmannWithMetric Y)).mdifferentiableAt (by simp)
    have hdiff_inner : MDifferentiableAt
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        (toGrassmannWithMetric (r := r) (N := N)) Y :=
      (contMDiff_toGrassmannWithMetric (m := 1) Y).mdifferentiableAt one_ne_zero
    rw [mvfderiv_comp_apply Y hdiff_outer hdiff_inner v,
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
  rw [hLHS, hcomp_eq, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    mvfderiv_projectorEuclidean_toGrassmann, ← embDeriv_def]

/-- Exact Boumal §9.16 squared-norm identity for `d(toGrassmannWithMetric)_Y`:
`‖dπ_Y v‖² = ‖v‖² - ∑ i, ∑ j, ⟪Y.1 i, embDeriv Y v j⟫²`. -/
theorem norm_sq_mfderiv_toGrassmannWithMetric
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    (v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y) :
    ‖mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y v‖ ^ 2 =
      ‖v‖ ^ 2 - ∑ i : Fin r, ∑ j : Fin r, ⟪Y.ofWithMetric.val i, (embDeriv Y v).ofLp j⟫_ℝ ^ 2 := by
  set w := mfderiv
    𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
    𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
    toGrassmannWithMetric Y v
  set Z := (embDeriv Y v).ofLp
  set F := Y.ofWithMetric.val
  have horth : Orthonormal ℝ F := TauCeti.mem_stiefel_iff.1 Y.ofWithMetric.property
  have hskew : ∀ i j : Fin r, ⟪F i, Z j⟫_ℝ + ⟪Z i, F j⟫_ℝ = 0 :=
    inner_embDeriv_add_comm Y v
  rw [← real_inner_self_eq_norm_sq w, TauCeti.WithMetric.inner_def,
    finiteGrassmannian.grassmannianMetric_inner_eq_half_projector,
    real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  have hentry : ∀ p : Fin N × Fin N,
      ‖(mvfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        (finiteGrassmannian.projectorEuclidean (r := r) (N := N))
        (toGrassmannWithMetric Y).ofWithMetric
        (mfderiv 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
          TauCeti.WithMetric.ofWithMetric (toGrassmannWithMetric Y) w)).ofLp p‖ ^ 2 =
      (∑ i : Fin r, ((Z i).ofLp p.1 * (F i).ofLp p.2 + (F i).ofLp p.1 * (Z i).ofLp p.2)) ^ 2 := by
    intro p
    rw [Real.norm_eq_abs, sq_abs, mvfderiv_projectorEuclidean_mfderiv_toGrassmannWithMetric]
  simp_rw [hentry]
  -- Expand `(∑ i, (Z_i(a) F_i(b) + F_i(a) Z_i(b)))^2` summed over `(a, b) : Fin N × Fin N`
  have hsum_expand :
      (∑ p : Fin N × Fin N,
        (∑ i : Fin r, ((Z i).ofLp p.1 * (F i).ofLp p.2 + (F i).ofLp p.1 * (Z i).ofLp p.2)) ^ 2) =
      ∑ i : Fin r, ∑ j : Fin r,
        (⟪Z i, Z j⟫_ℝ * ⟪F i, F j⟫_ℝ + ⟪Z i, F j⟫_ℝ * ⟪F i, Z j⟫_ℝ +
          ⟪F i, Z j⟫_ℝ * ⟪Z i, F j⟫_ℝ + ⟪F i, F j⟫_ℝ * ⟪Z i, Z j⟫_ℝ) := by
    have hinner_eq : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin N),
        (∑ a : Fin N, u₁.ofLp a * u₂.ofLp a) = ⟪u₁, u₂⟫_ℝ := fun u₁ u₂ ↦ by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    have hprod_sum : ∀ (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin N)),
        (∑ p : Fin N × Fin N, (u₁.ofLp p.1 * u₂.ofLp p.1) * (v₁.ofLp p.2 * v₂.ofLp p.2)) =
        ⟪u₁, u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := fun u₁ u₂ v₁ v₂ ↦ by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hinner_eq]
    have hpt : ∀ p : Fin N × Fin N,
        (∑ i : Fin r, ((Z i).ofLp p.1 * (F i).ofLp p.2 + (F i).ofLp p.1 * (Z i).ofLp p.2)) ^ 2 =
        ∑ i : Fin r, ∑ j : Fin r,
          (((Z i).ofLp p.1 * (Z j).ofLp p.1) * ((F i).ofLp p.2 * (F j).ofLp p.2) +
            ((Z i).ofLp p.1 * (F j).ofLp p.1) * ((F i).ofLp p.2 * (Z j).ofLp p.2) +
            ((F i).ofLp p.1 * (Z j).ofLp p.1) * ((Z i).ofLp p.2 * (F j).ofLp p.2) +
            ((F i).ofLp p.1 * (F j).ofLp p.1) * ((Z i).ofLp p.2 * (Z j).ofLp p.2)) := fun p ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.sum_add_distrib, hprod_sum]
  rw [hsum_expand]
  have hnormZ : ‖v‖ ^ 2 = ∑ i : Fin r, ⟪Z i, Z i⟫_ℝ := by
    rw [norm_sq_eq_norm_sq_embDeriv, ← real_inner_self_eq_norm_sq (embDeriv Y v),
      PiLp.inner_apply]
  have hterm : ∀ i j : Fin r,
      ⟪Z i, Z j⟫_ℝ * ⟪F i, F j⟫_ℝ + ⟪Z i, F j⟫_ℝ * ⟪F i, Z j⟫_ℝ +
        ⟪F i, Z j⟫_ℝ * ⟪Z i, F j⟫_ℝ + ⟪F i, F j⟫_ℝ * ⟪Z i, Z j⟫_ℝ =
      (if i = j then 2 * ⟪Z i, Z i⟫_ℝ else 0) - 2 * ⟪F i, Z j⟫_ℝ ^ 2 := fun i j ↦ by
    have hFiFj : ⟪F i, F j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.1 horth i j
    have hZF : ⟪Z i, F j⟫_ℝ = -⟪F i, Z j⟫_ℝ := by linarith [hskew i j]
    rw [hFiFj, hZF]
    split_ifs with hij
    · subst hij; ring
    · ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdiag : (∑ i : Fin r, ∑ j : Fin r, if i = j then 2 * ⟪Z i, Z i⟫_ℝ else 0) =
      2 * ∑ i : Fin r, ⟪Z i, Z i⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hdiag, hnormZ]
  ring

/-- Helper: given any skew-symmetric `r × r` matrix `Ω` (`∀ i j, Ω i j + Ω j i = 0`), there is a
unique tangent vector `v` at `Y` with `(embDeriv Y v).ofLp j = ∑ k, Ω k j • Y.1 k`, and this `v`
lies in `ker (mfderiv toGrassmannWithMetric Y)` with `⟪Y.1 i, (embDeriv Y v).ofLp j⟫ = Ω i j`. -/
private theorem exists_vertical_of_skew
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    (Ω : Fin r → Fin r → ℝ) (hΩ : ∀ i j, Ω i j + Ω j i = 0) :
    ∃ v ∈ (mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y).ker,
      (∀ j : Fin r, (embDeriv Y v).ofLp j = ∑ k : Fin r, Ω k j • Y.ofWithMetric.val k) ∧
      (∀ i j : Fin r, ⟪Y.ofWithMetric.val i, (embDeriv Y v).ofLp j⟫_ℝ = Ω i j) := by
  set F := Y.ofWithMetric.val
  have horth : Orthonormal ℝ F := TauCeti.mem_stiefel_iff.1 Y.ofWithMetric.property
  let Z : Fin r → EuclideanSpace ℝ (Fin N) := fun j ↦ ∑ k : Fin r, Ω k j • F k
  have hinner : ∀ i j : Fin r, ⟪F i, Z j⟫_ℝ = Ω i j := fun i j ↦ by
    simp only [Z, inner_sum, inner_smul_right, orthonormal_iff_ite.1 horth i]
    simp
  have hZ_ker : TauCeti.gramSym2Deriv (EuclideanSpace ℝ (Fin N)) r F Z = 0 := by
    ext s
    induction s using Sym2.ind with | _ i j => ?_
    change TauCeti.gramSym2Deriv (EuclideanSpace ℝ (Fin N)) r F Z s(i, j) = 0
    rw [TauCeti.gramSym2Deriv_apply_mk, hinner i j, real_inner_comm (F j) (Z i), hinner j i]
    exact hΩ i j
  have hZ_mem := (SetLike.ext_iff.1 (TauCeti.range_mfderiv_coe_stiefel Y.ofWithMetric) Z).2
    (LinearMap.mem_ker.2 hZ_ker)
  obtain ⟨u, hu⟩ : ∃ u, mfderiv
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin r → EuclideanSpace ℝ (Fin N))
      ((↑) : stiefel (EuclideanSpace ℝ (Fin N)) r → Fin r → EuclideanSpace ℝ (Fin N))
      Y.ofWithMetric u = Z := hZ_mem
  let v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y :=
    mfderiv
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      (TauCeti.WithMetric.toWithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
      Y.ofWithMetric u
  have hv_emb : (embDeriv Y v).ofLp = Z := by
    rw [embDeriv_ofLp_eq_mvfderiv_coe,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply]
    exact hu
  have hv_norm :
      ‖mfderiv
          𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
          𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
          toGrassmannWithMetric Y v‖ ^ 2 = 0 := by
    rw [norm_sq_mfderiv_toGrassmannWithMetric, norm_sq_eq_norm_sq_embDeriv,
      ← real_inner_self_eq_norm_sq (embDeriv Y v), PiLp.inner_apply, hv_emb]
    have hZnorm : ∀ j : Fin r, ⟪Z j, Z j⟫_ℝ = ∑ i : Fin r, Ω i j ^ 2 := fun j ↦ by
      simp only [Z, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial,
        orthonormal_iff_ite.1 horth]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sq]
    have hsum1 : (∑ j : Fin r, ⟪Z j, Z j⟫_ℝ) = ∑ j : Fin r, ∑ i : Fin r, Ω i j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ hZnorm j
    have hsum2 : (∑ i : Fin r, ∑ j : Fin r, ⟪F i, Z j⟫_ℝ ^ 2) =
        ∑ i : Fin r, ∑ j : Fin r, Ω i j ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hinner i j]
    rw [hsum1, hsum2,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i ↦ Ω i j ^ 2),
      sub_self]
  have hv_ker : v ∈ (mfderiv
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
      toGrassmannWithMetric Y).ker := by
    rw [LinearMap.mem_ker]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hv_norm)
  exact ⟨v, hv_ker, fun j ↦ congrFun hv_emb j, fun i j ↦ by rw [hv_emb, hinner]⟩

/-- Vertical space characterization: a tangent vector `v` at `Y` belongs to
`ker (d(toGrassmannWithMetric)_Y)` if and only if every column `(embDeriv Y v).ofLp j` lies in the
spanned subspace `(toGrassmann Y.ofWithMetric).toEuclidean` (`Z = Y Ω` for skew-symmetric `Ω`). -/
theorem mem_ker_mfderiv_toGrassmannWithMetric_iff
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    (v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y) :
    v ∈ (mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y).ker ↔
      ∀ j : Fin r, (embDeriv Y v).ofLp j ∈ (toGrassmann Y.ofWithMetric).toEuclidean := by
  set F := Y.ofWithMetric.val
  have horth : Orthonormal ℝ F := TauCeti.mem_stiefel_iff.1 Y.ofWithMetric.property
  let Ω : Fin r → Fin r → ℝ := fun i j ↦ ⟪F i, (embDeriv Y v).ofLp j⟫_ℝ
  have hΩ : ∀ i j, Ω i j + Ω j i = 0 := fun i j ↦ by
    dsimp only [Ω]
    rw [real_inner_comm ((embDeriv Y v).ofLp i) (F j)]
    exact inner_embDeriv_add_comm Y v i j
  obtain ⟨v₀, hv₀_ker, hv₀_Z, hv₀_inner⟩ := exists_vertical_of_skew Y Ω hΩ
  constructor
  · intro hv j
    have hdiff_ker : v - v₀ ∈ (mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y).ker := Submodule.sub_mem _ hv hv₀_ker
    have h0 : mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y (v - v₀) = 0 := hdiff_ker
    have hnorm := norm_sq_mfderiv_toGrassmannWithMetric Y (v - v₀)
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
    have hZ_sub : embDeriv Y (v - v₀) = embDeriv Y v - embDeriv Y v₀ := by
      rw [← embDerivCLM_apply, map_sub, embDerivCLM_apply, embDerivCLM_apply]
    have hinner_sub : ∀ i k : Fin r, ⟪F i, (embDeriv Y (v - v₀)).ofLp k⟫_ℝ = 0 := fun i k ↦ by
      rw [hZ_sub, WithLp.ofLp_sub, Pi.sub_apply, inner_sub_right, hv₀_inner i k]
      exact sub_self (Ω i k)
    have hsum_zero :
        (∑ i : Fin r, ∑ k : Fin r, ⟪F i, (embDeriv Y (v - v₀)).ofLp k⟫_ℝ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hinner_sub i k, zero_pow two_ne_zero]
    rw [hsum_zero, sub_zero] at hnorm
    have hv_eq : v = v₀ := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm.symm))
    rw [hv_eq, hv₀_Z j, toEuclidean_toGrassmann]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro hmem
    have hZ_eq : ∀ j : Fin r, (embDeriv Y v).ofLp j = (embDeriv Y v₀).ofLp j := fun j ↦ by
      have hproj := horth.starProjection_apply_eq_sum
        (toEuclidean_toGrassmann Y.ofWithMetric).symm ((embDeriv Y v).ofLp j)
      rw [Submodule.starProjection_eq_self_iff.2 (hmem j)] at hproj
      exact hproj.trans (hv₀_Z j).symm
    have hv_eq : v = v₀ := embDeriv_injective Y (WithLp.ofLp_injective 2 (funext hZ_eq))
    rwa [hv_eq]

/-- Horizontal space characterization: `v ∈ (ker d(toGrassmannWithMetric)_Y)ᗮ` if and only if
`∀ i j : Fin r, ⟪Y.1 i, (embDeriv Y v).ofLp j⟫ = 0` (`Yᵀ Z = 0`). -/
theorem mem_orthogonal_ker_mfderiv_toGrassmannWithMetric_iff
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    (v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y) :
    v ∈ (mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y).kerᗮ ↔
      ∀ i j : Fin r, ⟪Y.ofWithMetric.val i, (embDeriv Y v).ofLp j⟫_ℝ = 0 := by
  set F := Y.ofWithMetric.val
  constructor
  · intro hv i j
    let Ω : Fin r → Fin r → ℝ := fun a b ↦ ⟪F a, (embDeriv Y v).ofLp b⟫_ℝ
    have hΩ : ∀ a b, Ω a b + Ω b a = 0 := fun a b ↦ by
      dsimp only [Ω]
      rw [real_inner_comm ((embDeriv Y v).ofLp a) (F b)]
      exact inner_embDeriv_add_comm Y v a b
    obtain ⟨w, hw_ker, hw_Z, -⟩ := exists_vertical_of_skew Y Ω hΩ
    have horth_wv : inner ℝ w v = 0 := hv w hw_ker
    rw [inner_eq_inner_embDeriv, PiLp.inner_apply] at horth_wv
    have hsum_sq : (∑ b : Fin r, ∑ a : Fin r, Ω a b ^ 2) = 0 := by
      rw [← horth_wv]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hw_Z b, sum_inner]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [real_inner_smul_left]
      dsimp only [Ω]
      ring
    have h0 : Ω i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).1 hsum_sq j (Finset.mem_univ j))
        i (Finset.mem_univ i)
    exact sq_eq_zero_iff.1 h0
  · intro hzero
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [mem_ker_mfderiv_toGrassmannWithMetric_iff, toEuclidean_toGrassmann] at hw
    rw [inner_eq_inner_embDeriv, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hw j)
    rw [← hc, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_left, hzero i j, mul_zero]

/-- On the horizontal space `(ker d(toGrassmannWithMetric)_Y)ᗮ`, the differential preserves norms:
`‖d(toGrassmannWithMetric)_Y v‖ = ‖v‖`. -/
theorem norm_mfderiv_toGrassmannWithMetric_eq_norm_of_horizontal
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r))
    {v : TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y}
    (hv : v ∈ (mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y).kerᗮ) :
    ‖mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y v‖ = ‖v‖ := by
  have hzero := (mem_orthogonal_ker_mfderiv_toGrassmannWithMetric_iff Y v).1 hv
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_mfderiv_toGrassmannWithMetric]
  simp [hzero]

/-- Linear equivalence between the vertical space `ker (d(toGrassmannWithMetric)_Y)` and strict
upper-triangular entries `{p : Fin r × Fin r // p.1 < p.2} → ℝ` via `v ↦ (p ↦ ⟪Y p.1, Z p.2⟫)`. -/
private def kerEquivStrictUpper
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r)) :
    (mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y).ker ≃ₗ[ℝ]
      ({p : Fin r × Fin r // p.1 < p.2} → ℝ) where
  toFun v p := ⟪Y.ofWithMetric.val p.val.1, (embDeriv Y v.val).ofLp p.val.2⟫_ℝ
  map_add' v₁ v₂ := by
    ext p
    have hZ : embDeriv Y (v₁.val + v₂.val) = embDeriv Y v₁.val + embDeriv Y v₂.val := by
      rw [← embDerivCLM_apply, map_add, embDerivCLM_apply, embDerivCLM_apply]
    simp [hZ, inner_add_right]
  map_smul' c v := by
    ext p
    have hZ : embDeriv Y (c • v.val) = c • embDeriv Y v.val := by
      rw [← embDerivCLM_apply, map_smul, embDerivCLM_apply]
    simp [hZ, inner_smul_right]
  invFun b := by
    let Ω : Fin r → Fin r → ℝ := fun i j ↦
      if hlt : i < j then b ⟨(i, j), hlt⟩
      else if hgt : j < i then -b ⟨(j, i), hgt⟩
      else 0
    have hΩ : ∀ i j, Ω i j + Ω j i = 0 := fun i j ↦ by
      dsimp only [Ω]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hnot : ¬ j < i := asymm hij
        simp [hij, hnot]
      · simp
      · have hnot : ¬ i < j := asymm hji
        simp [hji, hnot]
    exact ⟨Classical.choose (exists_vertical_of_skew Y Ω hΩ),
      (Classical.choose_spec (exists_vertical_of_skew Y Ω hΩ)).1⟩
  left_inv v := by
    apply Subtype.ext
    let Ω : Fin r → Fin r → ℝ := fun i j ↦
      if hlt : i < j then ⟪Y.ofWithMetric.val i, (embDeriv Y v.val).ofLp j⟫_ℝ
      else if hgt : j < i then -⟪Y.ofWithMetric.val j, (embDeriv Y v.val).ofLp i⟫_ℝ
      else 0
    have hΩ : ∀ i j, Ω i j + Ω j i = 0 := fun i j ↦ by
      dsimp only [Ω]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, asymm hij]
      · simp
      · simp [hji, asymm hji]
    set w := Classical.choose (exists_vertical_of_skew Y Ω hΩ)
    have hw := Classical.choose_spec (exists_vertical_of_skew Y Ω hΩ)
    change w = v.val
    have hdiff_ker : w - v.val ∈ (mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y).ker := Submodule.sub_mem _ hw.1 v.property
    have h0 : mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y (w - v.val) = 0 := hdiff_ker
    have hnorm := norm_sq_mfderiv_toGrassmannWithMetric Y (w - v.val)
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm
    have hZ_sub : embDeriv Y (w - v.val) = embDeriv Y w - embDeriv Y v.val := by
      rw [← embDerivCLM_apply, map_sub, embDerivCLM_apply, embDerivCLM_apply]
    have hinner_zero : ∀ i j : Fin r, ⟪Y.ofWithMetric.val i, (embDeriv Y (w -
        v.val)).ofLp j⟫_ℝ = 0 :=
      fun i j ↦ by
        rw [hZ_sub, WithLp.ofLp_sub, Pi.sub_apply, inner_sub_right, hw.2.2 i j]
        have hskew : ⟪Y.ofWithMetric.val i, (embDeriv Y v.val).ofLp j⟫_ℝ +
            ⟪Y.ofWithMetric.val j, (embDeriv Y v.val).ofLp i⟫_ℝ = 0 := by
          rw [real_inner_comm ((embDeriv Y v.val).ofLp i) (Y.ofWithMetric.val j)]
          exact inner_embDeriv_add_comm Y v.val i j
        dsimp only [Ω]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij]
        · simp only [lt_irrefl, ↓reduceDIte]
          linarith
        · have hnot : ¬ i < j := asymm hji
          simp only [hnot, hji, ↓reduceDIte]
          linarith
    have hsum_zero :
        (∑ i : Fin r, ∑ j : Fin r, ⟪Y.ofWithMetric.val i, (embDeriv Y (w - v.val)).ofLp j⟫_ℝ ^ 2) =
          0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hinner_zero i j, zero_pow two_ne_zero]
    rw [hsum_zero, sub_zero] at hnorm
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm.symm))
  right_inv b := by
    ext p
    have hw := Classical.choose_spec (exists_vertical_of_skew Y
      (fun i j ↦
        if hlt : i < j then b ⟨(i, j), hlt⟩
        else if hgt : j < i then -b ⟨(j, i), hgt⟩
        else 0)
      (fun i j ↦ by
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, asymm hij]
        · simp
        · simp [hji, asymm hji]))
    change ⟪Y.ofWithMetric.val p.val.1, (embDeriv Y (Classical.choose _)).ofLp p.val.2⟫_ℝ = b p
    rw [hw.2.2 p.val.1 p.val.2]
    simp [p.property]

/-- The vertical space `ker (d(toGrassmannWithMetric)_Y)` has dimension `r * (r - 1) / 2`. -/
theorem finrank_ker_mfderiv_toGrassmannWithMetric
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r)) :
    finrank ℝ (mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y).ker = r * (r - 1) / 2 := by
  rw [(kerEquivStrictUpper Y).finrank_eq, Module.finrank_pi, Fintype.card_subtype,
    Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]

/-- Surjectivity of `mfderiv ... toGrassmannWithMetric Y` at every point, proved by Rank–Nullity:
`dim St(r, N) - dim ker = (r N - r(r+1)/2) - r(r-1)/2 = r(N - r) = dim Gr(r, N)`. -/
theorem surjective_mfderiv_toGrassmannWithMetric
    (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r)) :
    Function.Surjective
      (mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y) := by
  have hle : r ≤ N := finiteGrassmannian.nonempty_iff_le.1 ⟨toGrassmann Y.ofWithMetric⟩
  let D := (mfderiv
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
      toGrassmannWithMetric Y).toLinearMap
  have hDOM : finrank ℝ (TangentSpace
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y) =
      r * N - (r + 1).choose 2 := by
    let eDOM := (tangentSpaceCastModel
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y).toLinearEquiv
    rw [eDOM.finrank_eq, Module.finrank_fin_fun, finrank_euclideanSpace_fin]
  have hCOD : finrank ℝ (TangentSpace 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) (toGrassmannWithMetric Y)) =
      r * (N - r) := by
    rw [(tangentSpaceCastModel 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        (toGrassmannWithMetric Y)).toLinearEquiv.finrank_eq,
      Module.finrank_pi_fintype]
    simp
  have hFD_cod : FiniteDimensional ℝ
      (TangentSpace 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) (toGrassmannWithMetric Y)) :=
    VectorBundle.finiteDimensional ℝ (Fin r → Fin (N - r) → ℝ)
      (TangentSpace 𝓘(ℝ, Fin r → Fin (N - r) → ℝ)) (toGrassmannWithMetric Y)
  have hFD_dom : FiniteDimensional ℝ
      (TangentSpace
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ) Y) :=
    VectorBundle.finiteDimensional ℝ
      (Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      (TangentSpace
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)) Y
  have hrn := LinearMap.finrank_range_add_finrank_ker D
  have hker : finrank ℝ (LinearMap.ker D) = r * (r - 1) / 2 :=
    finrank_ker_mfderiv_toGrassmannWithMetric Y
  have hchoose : (r + 1).choose 2 + r * (r - 1) / 2 = r * r := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have h2 : (r + 1) * r + r * (r - 1) = 2 * (r * r) := by
      rcases r with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]
        ring
    have heven1 : ∃ a, (r + 1) * r = a + a := by
      rw [mul_comm]
      exact Nat.even_mul_succ_self r
    have heven2 : ∃ b, r * (r - 1) = b + b := by
      rcases r with _ | m
      · exact ⟨0, rfl⟩
      · simp only [Nat.add_sub_cancel, mul_comm]
        exact Nat.even_mul_succ_self m
    obtain ⟨a, ha⟩ := heven1
    obtain ⟨b, hb⟩ := heven2
    omega
  have harith : finrank ℝ (LinearMap.range D) =
      finrank ℝ (TangentSpace 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) (toGrassmannWithMetric Y)) := by
    have hle_choose : (r + 1).choose 2 ≤ r * N := by
      have h1 : (r + 1).choose 2 ≤ r * r := by omega
      exact h1.trans (Nat.mul_le_mul_left r hle)
    have hmul_sub : r * (N - r) = r * N - r * r := Nat.mul_sub_left_distrib r N r
    rw [hDOM, hker] at hrn
    rw [hCOD]
    omega
  exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq harith)

/-- `toGrassmannWithMetric` is a smooth submersion. -/
theorem isSubmersion_toGrassmannWithMetric :
    Manifold.IsSubmersion
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin r → Fin (N - r) → ℝ) ∞
      (toGrassmannWithMetric (r := r) (N := N)) :=
  ((contMDiff_toGrassmannWithMetric (m := ∞)).isSubmersionOfComplement_of_surjective_mfderiv
    (by simp) surjective_mfderiv_toGrassmannWithMetric).isSubmersion

/-- **Stiefel-to-Grassmannian Riemannian Submersion Theorem** (Boumal §9.16, Edelman–Arias–Smith):
`toGrassmannWithMetric` from `(St(r, N), stiefelMetric)` (canonical Frobenius metric) onto
`(Gr(r, N), grassmannianMetric)` (`(1/2) tr(dP₁ dP₂)`) is a smooth Riemannian submersion. -/
theorem isRiemannianSubmersion_toGrassmannWithMetric :
    TauCeti.IsRiemannianSubmersion
      𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
      𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
      (toGrassmannWithMetric (r := r) (N := N)) where
  isSubmersion := isSubmersion_toGrassmannWithMetric
  norm_mfderiv Y _ hv := norm_mfderiv_toGrassmannWithMetric_eq_norm_of_horizontal Y hv

/-- Riemannian gradient lifting along `toGrassmannWithMetric`: for a differentiable function
`g : WithMetric (grassmannianMetric r N) → ℝ`, the Stiefel gradient of `g ∘ toGrassmannWithMetric`
at `Y` equals the isometric horizontal lift of the Grassmannian gradient of `g` at
`toGrassmannWithMetric Y`. -/
theorem mgradient_comp_toGrassmannWithMetric
    {g : TauCeti.WithMetric (finiteGrassmannian.grassmannianMetric r N) → ℝ}
    {Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r)}
    (hg : MDifferentiableAt 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ) g (toGrassmannWithMetric Y)) :
    TauCeti.Manifold.mgradient
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        (g ∘ toGrassmannWithMetric) Y =
      isRiemannianSubmersion_toGrassmannWithMetric.horizontalLift Y
        (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) g (toGrassmannWithMetric Y)) :=
  isRiemannianSubmersion_toGrassmannWithMetric.mgradient_comp hg

/-- Projecting the Stiefel Riemannian gradient of `g ∘ toGrassmannWithMetric` along
`d(toGrassmannWithMetric)_Y` recovers the Grassmannian Riemannian gradient of `g`. -/
@[simp]
theorem mfderiv_mgradient_comp_toGrassmannWithMetric
    {g : TauCeti.WithMetric (finiteGrassmannian.grassmannianMetric r N) → ℝ}
    {Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r)}
    (hg : MDifferentiableAt 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ) g (toGrassmannWithMetric Y)) :
    mfderiv
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        𝓘(ℝ, Fin r → Fin (N - r) → ℝ)
        toGrassmannWithMetric Y
        (TauCeti.Manifold.mgradient
          𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
          (g ∘ toGrassmannWithMetric) Y) =
      TauCeti.Manifold.mgradient 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) g (toGrassmannWithMetric Y) :=
  isRiemannianSubmersion_toGrassmannWithMetric.mfderiv_mgradient_comp hg

/-- Isometric gradient preservation: the Frobenius Riemannian norm of the lifted Stiefel gradient
`mgradient (g ∘ toGrassmannWithMetric) Y` equals the Grassmannian Riemannian norm of
`mgradient g (toGrassmannWithMetric Y)`. -/
theorem norm_mgradient_comp_toGrassmannWithMetric
    {g : TauCeti.WithMetric (finiteGrassmannian.grassmannianMetric r N) → ℝ}
    {Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin N)) r)}
    (hg : MDifferentiableAt 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) 𝓘(ℝ) g (toGrassmannWithMetric Y)) :
    ‖TauCeti.Manifold.mgradient
        𝓘(ℝ, Fin (r * finrank ℝ (EuclideanSpace ℝ (Fin N)) - (r + 1).choose 2) → ℝ)
        (g ∘ toGrassmannWithMetric) Y‖ =
      ‖TauCeti.Manifold.mgradient 𝓘(ℝ, Fin r → Fin (N - r) → ℝ) g (toGrassmannWithMetric Y)‖ := by
  rw [mgradient_comp_toGrassmannWithMetric hg, LinearIsometry.norm_map]

/-- Concrete nontrivial witness on `St(1, 2) → Gr(1, 2)`: the submersion maps distinct frames to
distinct lines and admits a nonzero horizontal lift with strictly positive norm preserved by
`mfderiv`. -/
private theorem exists_stiefel_one_two_horizontalLift_witness :
    Nontrivial (TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin 2)) 1)) ∧
      ∃ (Y : TauCeti.WithMetric (stiefelMetric (EuclideanSpace ℝ (Fin 2)) 1))
        (u : TangentSpace 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) (toGrassmannWithMetric Y)),
        u ≠ 0 ∧
        isRiemannianSubmersion_toGrassmannWithMetric.horizontalLift Y u ≠ 0 ∧
        0 < ‖isRiemannianSubmersion_toGrassmannWithMetric.horizontalLift Y u‖ ∧
        ‖isRiemannianSubmersion_toGrassmannWithMetric.horizontalLift Y u‖ = ‖u‖ := by
  let Y₀_raw : stiefel (EuclideanSpace ℝ (Fin 2)) 1 :=
    (finiteOrthonormalFrameHomeomorph 1 2).symm
      (finiteOrthonormalFrame.standard ℝ (by decide : 1 ≤ 2))
  let Y₁_raw : stiefel (EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨fun _ ↦ EuclideanSpace.single (1 : Fin 2) 1, by
      rw [TauCeti.mem_stiefel_iff, orthonormal_subsingleton_iff]
      intro _
      simp⟩
  let Y₀ := TauCeti.WithMetric.toWithMetric (stiefelMetric (EuclideanSpace ℝ (Fin 2)) 1) Y₀_raw
  let Y₁ := TauCeti.WithMetric.toWithMetric (stiefelMetric (EuclideanSpace ℝ (Fin 2)) 1) Y₁_raw
  have hY_ne : Y₀ ≠ Y₁ := by
    intro h
    have hraw : Y₀_raw = Y₁_raw :=
      (TauCeti.WithMetric.toWithMetric_inj (stiefelMetric (EuclideanSpace ℝ (Fin 2)) 1)).1 h
    have h0 := congrArg (fun Y : stiefel (EuclideanSpace ℝ (Fin 2)) 1 ↦ (Y.val 0).ofLp 0) hraw
    have hY₀_val : Y₀_raw.val 0 = EuclideanSpace.single (0 : Fin 2) 1 :=
      finiteOrthonormalFrameHomeomorph_symm_standard (by decide : 1 ≤ 2) 0
    simp [hY₀_val, Y₁_raw] at h0
  let u : TangentSpace 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) (toGrassmannWithMetric Y₀) :=
    (tangentSpaceCastModel 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ)
      (toGrassmannWithMetric Y₀)).symm (fun _ _ ↦ 1)
  have hu_ne : u ≠ 0 := by
    intro hu
    have hc := congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 1 → Fin (2 - 1) → ℝ) _) hu
    simp only [u, ContinuousLinearEquiv.apply_symm_apply, map_zero] at hc
    exact one_ne_zero (congrFun (congrFun hc 0) 0)
  have hlift_norm :
      ‖isRiemannianSubmersion_toGrassmannWithMetric.horizontalLift Y₀ u‖ = ‖u‖ :=
    LinearIsometry.norm_map _ u
  have hlift_ne : isRiemannianSubmersion_toGrassmannWithMetric.horizontalLift Y₀ u ≠ 0 := by
    rw [← norm_ne_zero_iff, hlift_norm, norm_ne_zero_iff]
    exact hu_ne
  exact ⟨⟨⟨Y₀, Y₁, hY_ne⟩⟩, Y₀, u, hu_ne, hlift_ne, norm_pos_iff.2 hlift_ne, hlift_norm⟩

end Submersion

end Stiefel
