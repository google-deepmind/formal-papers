/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Palais's Principle of Symmetric Criticality and Radial `W^{1,2}` Subspaces

This module develops Palais's Principle of Symmetric Criticality for smooth functionals on real
Hilbert spaces invariant under a family of linear isometry equivalences, together with its
instantiation on the radial Sobolev subspace of `TauCeti.W1p volume ⊤ 2` on a finite-dimensional
real inner product space.

## Main declarations

- `TauCeti.isometricFixedSubspace`, `TauCeti.isClosed_isometricFixedSubspace`,
  `TauCeti.completeSpace_isometricFixedSubspace`: closed fixed-point subspace of a family of
  linear isometry equivalences on a real normed or Banach space.
- `TauCeti.hasFDerivAt_restrict_isometricFixedSubspace`,
  `TauCeti.fderiv_restrict_isometricFixedSubspace`,
  `TauCeti.fderiv_apply_isometric_eq`, `TauCeti.fderiv_apply_isometric_symm_eq`:
  restricted Fréchet derivatives and equivariance of derivatives of invariant functionals.
- `TauCeti.toDual_symm_mem_isometricFixedSubspace`,
  `TauCeti.norm_comp_subtypeL_isometricFixedSubspace`,
  `TauCeti.palais_symmetricCriticality`,
  `TauCeti.palais_symmetricCriticality_iff_forall`,
  `TauCeti.norm_fderiv_restrict_isometricFixedSubspace`,
  `TauCeti.tendsto_norm_fderiv_of_restrict_isometricFixedSubspace`:
  Riesz-representative invariance, exact dual-norm preservation on the fixed subspace, Palais's
  Principle of Symmetric Criticality, and Palais--Smale norm preservation on real Hilbert spaces.
- `TauCeti.w1pLinearIsometryEquiv`, `TauCeti.w1pRadialSubspace`,
  `TauCeti.mem_w1pRadialSubspace_iff`, `TauCeti.mem_w1pRadialSubspace_iff_value_ae`,
  `TauCeti.isClosed_w1pRadialSubspace`, `TauCeti.completeSpace_w1pRadialSubspace`,
  `TauCeti.palais_symmetricCriticality_w1pRadial`,
  `TauCeti.norm_fderiv_restrict_w1pRadial`:
  orthogonal-group action by linear isometries on `TauCeti.W1p volume ⊤ 2`, the closed radial
  Hilbert subspace, and radial Palais symmetric criticality.
- `TauCeti.exists_isometricFixedSubspace_witnesses_euclidean_fin_two`:
  nontrivial positive and negative membership witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Bruno Barton-Singer, *Modelling the elliptical instability of magnetic skyrmions*,
  arXiv:2401.04569 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti

/-! ### Fixed-point subspaces of linear isometries -/

section FixedSubspace

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fixed-point subspace of a family `ρ : ι → (E ≃ₗᵢ[ℝ] E)` of linear isometry equivalences
on a real normed space `E`. -/
def isometricFixedSubspace (ρ : ι → (E ≃ₗᵢ[ℝ] E)) : Submodule ℝ E where
  carrier := {x : E | ∀ i, ρ i x = x}
  add_mem' {x y} hx hy i := by rw [map_add, hx i, hy i]
  zero_mem' i := map_zero (ρ i)
  smul_mem' c {x} hx i := by rw [map_smul, hx i]

/-- Definitional carrier identity for `TauCeti.isometricFixedSubspace`. -/
theorem isometricFixedSubspace_def (ρ : ι → (E ≃ₗᵢ[ℝ] E)) :
    (isometricFixedSubspace ρ : Set E) = {x : E | ∀ i, ρ i x = x} := rfl

@[simp, grind =]
theorem mem_isometricFixedSubspace_iff {ρ : ι → (E ≃ₗᵢ[ℝ] E)} {x : E} :
    x ∈ isometricFixedSubspace ρ ↔ ∀ i, ρ i x = x := Iff.rfl

/-- The fixed-point subspace of any family of linear isometry equivalences is closed. -/
theorem isClosed_isometricFixedSubspace (ρ : ι → (E ≃ₗᵢ[ℝ] E)) :
    IsClosed (isometricFixedSubspace ρ : Set E) := by
  have heq : (isometricFixedSubspace ρ : Set E) = ⋂ i, {x : E | ρ i x = x} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_eq (ρ i).continuous continuous_id

/-- The fixed-point subspace of a family of linear isometries on a Banach space is complete. -/
@[instance]
theorem completeSpace_isometricFixedSubspace [CompleteSpace E] (ρ : ι → (E ≃ₗᵢ[ℝ] E)) :
    CompleteSpace (isometricFixedSubspace ρ) :=
  (isClosed_isometricFixedSubspace ρ).completeSpace_coe

/-- Restricting a Fréchet-differentiable functional `I : E → ℝ` to `isometricFixedSubspace ρ`
has Fréchet derivative `f'.comp (isometricFixedSubspace ρ).subtypeL`. -/
theorem hasFDerivAt_restrict_isometricFixedSubspace {ρ : ι → (E ≃ₗᵢ[ℝ] E)} {I : E → ℝ}
    {f' : E →L[ℝ] ℝ} {x : E} (hx : x ∈ isometricFixedSubspace ρ) (hf' : HasFDerivAt I f' x) :
    HasFDerivAt (fun y : isometricFixedSubspace ρ ↦ I y)
      (f'.comp (isometricFixedSubspace ρ).subtypeL) ⟨x, hx⟩ :=
  HasFDerivAt.comp (⟨x, hx⟩ : isometricFixedSubspace ρ) hf'
    (isometricFixedSubspace ρ).subtypeL.hasFDerivAt

/-- Formula for the restricted Fréchet derivative of `I` on `isometricFixedSubspace ρ` given
`HasFDerivAt I f' x`. -/
theorem fderiv_restrict_isometricFixedSubspace {ρ : ι → (E ≃ₗᵢ[ℝ] E)} {I : E → ℝ}
    {f' : E →L[ℝ] ℝ} {x : E} (hx : x ∈ isometricFixedSubspace ρ) (hf' : HasFDerivAt I f' x) :
    fderiv ℝ (fun y : isometricFixedSubspace ρ ↦ I y) ⟨x, hx⟩ =
      f'.comp (isometricFixedSubspace ρ).subtypeL :=
  (hasFDerivAt_restrict_isometricFixedSubspace hx hf').fderiv

/-- Formula for the restricted Fréchet derivative of `I` on `isometricFixedSubspace ρ` given
`DifferentiableAt ℝ I x`. -/
theorem fderiv_restrict_isometricFixedSubspace_eq_comp {ρ : ι → (E ≃ₗᵢ[ℝ] E)} {I : E → ℝ}
    {x : isometricFixedSubspace ρ} (hI : DifferentiableAt ℝ I x) :
    fderiv ℝ (fun y : isometricFixedSubspace ρ ↦ I y) x =
      (fderiv ℝ I x).comp (isometricFixedSubspace ρ).subtypeL :=
  fderiv_restrict_isometricFixedSubspace x.property hI.hasFDerivAt

/-- At a fixed point `x ∈ isometricFixedSubspace ρ`, the Fréchet derivative of a `ρ`-invariant
functional is `ρ`-invariant. -/
theorem fderiv_apply_isometric_eq {ρ : ι → (E ≃ₗᵢ[ℝ] E)} {I : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hinv : ∀ i y, I (ρ i y) = I y) (hx : x ∈ isometricFixedSubspace ρ)
    (hf' : HasFDerivAt I f' x) (i : ι) (v : E) : f' (ρ i v) = f' v := by
  let L : E →L[ℝ] E := (ρ i).toLinearIsometry.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun y ↦ I (ρ i y)) (f'.comp L) x := by
    have h1 : HasFDerivAt I f' (L x) := by simpa [L, hx i] using hf'
    exact HasFDerivAt.comp x h1 L.hasFDerivAt
  have hfun : (fun y ↦ I (ρ i y)) = I := funext (hinv i)
  rw [hfun] at hcomp
  exact DFunLike.congr_fun (hcomp.unique hf') v

/-- At a fixed point `x ∈ isometricFixedSubspace ρ`, the Fréchet derivative of a `ρ`-invariant
functional is invariant under each inverse isometry `(ρ i).symm`. -/
theorem fderiv_apply_isometric_symm_eq {ρ : ι → (E ≃ₗᵢ[ℝ] E)} {I : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hinv : ∀ i y, I (ρ i y) = I y) (hx : x ∈ isometricFixedSubspace ρ)
    (hf' : HasFDerivAt I f' x) (i : ι) (v : E) : f' ((ρ i).symm v) = f' v := by
  have h := fderiv_apply_isometric_eq hinv hx hf' i ((ρ i).symm v)
  simpa using h.symm

end FixedSubspace

/-! ### Palais's Principle of Symmetric Criticality on real Hilbert spaces -/

section HilbertPalais

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Riesz-representative invariance.** At a fixed point `x ∈ isometricFixedSubspace ρ` of a
`ρ`-invariant functional `I : E → ℝ` on a real Hilbert space, the Riesz representative of the
Fréchet derivative `f'` lies in `isometricFixedSubspace ρ`. -/
theorem toDual_symm_mem_isometricFixedSubspace {ρ : ι → (E ≃ₗᵢ[ℝ] E)} {I : E → ℝ}
    {f' : E →L[ℝ] ℝ} {x : E} (hinv : ∀ i y, I (ρ i y) = I y)
    (hx : x ∈ isometricFixedSubspace ρ) (hf' : HasFDerivAt I f' x) :
    (InnerProductSpace.toDual ℝ E).symm f' ∈ isometricFixedSubspace ρ := by
  intro i
  refine ext_inner_right ℝ fun v ↦ ?_
  calc ⟪ρ i ((InnerProductSpace.toDual ℝ E).symm f'), v⟫_ℝ
      = ⟪ρ i ((InnerProductSpace.toDual ℝ E).symm f'), ρ i ((ρ i).symm v)⟫_ℝ := by simp
    _ = ⟪(InnerProductSpace.toDual ℝ E).symm f', (ρ i).symm v⟫_ℝ :=
          (ρ i).inner_map_map _ _
    _ = f' ((ρ i).symm v) := InnerProductSpace.toDual_symm_apply
    _ = f' v := fderiv_apply_isometric_symm_eq hinv hx hf' i v
    _ = ⟪(InnerProductSpace.toDual ℝ E).symm f', v⟫_ℝ :=
          InnerProductSpace.toDual_symm_apply.symm

/-- **Exact dual-norm preservation on the fixed subspace.** For a `ρ`-invariant functional on a
real Hilbert space, the operator norm of the restricted Fréchet derivative at a fixed point `x`
equals the ambient operator norm `‖f'‖`. -/
theorem norm_comp_subtypeL_isometricFixedSubspace {ρ : ι → (E ≃ₗᵢ[ℝ] E)} {I : E → ℝ}
    {f' : E →L[ℝ] ℝ} {x : E} (hinv : ∀ i y, I (ρ i y) = I y)
    (hx : x ∈ isometricFixedSubspace ρ) (hf' : HasFDerivAt I f' x) :
    ‖f'.comp (isometricFixedSubspace ρ).subtypeL‖ = ‖f'‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f') fun v ↦ ?_
    simpa using f'.le_opNorm (v : E)
  · set u : E := (InnerProductSpace.toDual ℝ E).symm f'
    have hu : u ∈ isometricFixedSubspace ρ :=
      toDual_symm_mem_isometricFixedSubspace hinv hx hf'
    have hnorm : ‖u‖ = ‖f'‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map f'
    rw [← hnorm]
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]
      exact norm_nonneg _
    · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have hle : ‖u‖ ^ 2 ≤ ‖f'.comp (isometricFixedSubspace ρ).subtypeL‖ * ‖u‖ := by
        have heval : (f'.comp (isometricFixedSubspace ρ).subtypeL) ⟨u, hu⟩ = ‖u‖ ^ 2 := by
          change f' u = ‖u‖ ^ 2
          rw [← InnerProductSpace.toDual_symm_apply (x := u) (y := f'),
            real_inner_self_eq_norm_sq]
        have hbound := (f'.comp (isometricFixedSubspace ρ).subtypeL).le_opNorm ⟨u, hu⟩
        rw [heval, Real.norm_of_nonneg (sq_nonneg _)] at hbound
        simpa using hbound
      nlinarith

/-- **Palais's Principle of Symmetric Criticality (Hilbert-space form).** At a fixed point `x` of a
family of linear isometries `ρ` on a real Hilbert space, a `ρ`-invariant functional `I` is critical
on `E` if and only if its restriction to `isometricFixedSubspace ρ` is critical at `x`. -/
theorem palais_symmetricCriticality {ρ : ι → (E ≃ₗᵢ[ℝ] E)} {I : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hinv : ∀ i y, I (ρ i y) = I y) (hx : x ∈ isometricFixedSubspace ρ)
    (hf' : HasFDerivAt I f' x) :
    f' = 0 ↔ f'.comp (isometricFixedSubspace ρ).subtypeL = 0 := by
  rw [← norm_eq_zero (a := f'), ← norm_eq_zero (a := f'.comp (isometricFixedSubspace ρ).subtypeL),
    norm_comp_subtypeL_isometricFixedSubspace hinv hx hf']

/-- **Palais's Principle of Symmetric Criticality (test-vector form).** At a fixed point `x`, the
Fréchet derivative `f'` of a `ρ`-invariant functional vanishes on `E` if and only if it vanishes on
all fixed vectors `v ∈ isometricFixedSubspace ρ`. -/
theorem palais_symmetricCriticality_iff_forall {ρ : ι → (E ≃ₗᵢ[ℝ] E)} {I : E → ℝ}
    {f' : E →L[ℝ] ℝ} {x : E} (hinv : ∀ i y, I (ρ i y) = I y)
    (hx : x ∈ isometricFixedSubspace ρ) (hf' : HasFDerivAt I f' x) :
    f' = 0 ↔ ∀ v ∈ isometricFixedSubspace ρ, f' v = 0 := by
  rw [palais_symmetricCriticality hinv hx hf', ContinuousLinearMap.ext_iff]
  simp

/-- At any `x : isometricFixedSubspace ρ` where a `ρ`-invariant functional `I` is differentiable,
the restricted Fréchet derivative has the same operator norm as the ambient Fréchet derivative. -/
theorem norm_fderiv_restrict_isometricFixedSubspace {ρ : ι → (E ≃ₗᵢ[ℝ] E)} {I : E → ℝ}
    {x : isometricFixedSubspace ρ} (hinv : ∀ i y, I (ρ i y) = I y)
    (hI : DifferentiableAt ℝ I x) :
    ‖fderiv ℝ (fun y : isometricFixedSubspace ρ ↦ I y) x‖ = ‖fderiv ℝ I x‖ := by
  rw [fderiv_restrict_isometricFixedSubspace_eq_comp hI,
    norm_comp_subtypeL_isometricFixedSubspace hinv x.property hI.hasFDerivAt]

/-- **Palais--Smale norm-preservation corollary.** If a sequence `u` in `isometricFixedSubspace ρ`
has vanishing restricted Fréchet derivatives for a `ρ`-invariant functional `I`, then its ambient
Fréchet derivatives in `E` also converge to zero in norm. -/
theorem tendsto_norm_fderiv_of_restrict_isometricFixedSubspace {ρ : ι → (E ≃ₗᵢ[ℝ] E)} {I : E → ℝ}
    {u : ℕ → isometricFixedSubspace ρ} (hinv : ∀ i y, I (ρ i y) = I y)
    (hdiff : ∀ n, DifferentiableAt ℝ I (u n))
    (hlim : Tendsto (fun n ↦ ‖fderiv ℝ (fun y : isometricFixedSubspace ρ ↦ I y) (u n)‖)
      atTop (nhds 0)) :
    Tendsto (fun n ↦ ‖fderiv ℝ I (u n)‖) atTop (nhds 0) :=
  hlim.congr fun n ↦ norm_fderiv_restrict_isometricFixedSubspace hinv (hdiff n)

end HilbertPalais

/-! ### Radial `W^{1,2}(E)` subspace and Palais symmetric criticality -/

section W1pRadial

section W1pAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Precomposition with a linear isometry equivalence `Q : E ≃ₗᵢ[ℝ] E` defines a linear isometry
equivalence of `TauCeti.W1p (volume : Measure E) (⊤ : Opens E) 2`. -/
noncomputable def w1pLinearIsometryEquiv (Q : E ≃ₗᵢ[ℝ] E) :
    W1p (volume : Measure E) (⊤ : Opens E) 2 ≃ₗᵢ[ℝ]
      W1p (volume : Measure E) (⊤ : Opens E) 2 where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (W1p.compAffineIsometryEquivL (p := 2) (U := ⊤) (V := ⊤) Q.toAffineIsometryEquiv
      (by simp)).toLinearMap
    (W1p.compAffineIsometryEquivL (p := 2) (U := ⊤) (V := ⊤) Q.toAffineIsometryEquiv.symm
      (by simp)).toLinearMap
    (LinearMap.ext fun u ↦
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
        Q.toAffineIsometryEquiv.symm (U := ⊤) (V := ⊤) (by simp) (by simp) u)
    (LinearMap.ext fun u ↦
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
        Q.toAffineIsometryEquiv (U := ⊤) (V := ⊤) (by simp) (by simp) u)
  norm_map' u := by
    refine le_antisymm (W1p.norm_compAffineIsometryEquivL_le _ _ u) ?_
    calc ‖u‖
        = ‖W1p.compAffineIsometryEquivL (p := 2) (U := ⊤) (V := ⊤)
            Q.toAffineIsometryEquiv.symm (by simp)
            (W1p.compAffineIsometryEquivL (p := 2) (U := ⊤) (V := ⊤)
              Q.toAffineIsometryEquiv (by simp) u)‖ := by
          rw [W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
            Q.toAffineIsometryEquiv (U := ⊤) (V := ⊤) (by simp) (by simp) u]
      _ ≤ ‖W1p.compAffineIsometryEquivL (p := 2) (U := ⊤) (V := ⊤)
            Q.toAffineIsometryEquiv (by simp) u‖ :=
          W1p.norm_compAffineIsometryEquivL_le _ _ _

/-- Definitional evaluation formula for `TauCeti.w1pLinearIsometryEquiv`. -/
theorem w1pLinearIsometryEquiv_def (Q : E ≃ₗᵢ[ℝ] E)
    (u : W1p (volume : Measure E) (⊤ : Opens E) 2) :
    w1pLinearIsometryEquiv Q u =
      W1p.compAffineIsometryEquivL (U := ⊤) (V := ⊤) Q.toAffineIsometryEquiv (by simp) u := rfl

/-- The value of `w1pLinearIsometryEquiv Q u` agrees almost everywhere with `x ↦ u (Q x)`. -/
theorem value_w1pLinearIsometryEquiv_ae (Q : E ≃ₗᵢ[ℝ] E)
    (u : W1p (volume : Measure E) (⊤ : Opens E) 2) :
    W1p.value (w1pLinearIsometryEquiv Q u) =ᵐ[volume.restrict (⊤ : Opens E)]
      fun x ↦ W1p.value u (Q x) :=
  W1p.value_compAffineIsometryEquivL_ae Q.toAffineIsometryEquiv (U := ⊤) (V := ⊤) (by simp) u

/-- The weak gradient of `w1pLinearIsometryEquiv Q u` agrees almost everywhere with
`x ↦ Q.symm (∇u (Q x))`. -/
theorem gradient_w1pLinearIsometryEquiv_ae (Q : E ≃ₗᵢ[ℝ] E)
    (u : W1p (volume : Measure E) (⊤ : Opens E) 2) :
    W1p.gradient (w1pLinearIsometryEquiv Q u) =ᵐ[volume.restrict (⊤ : Opens E)]
      fun x ↦ Q.symm (W1p.gradient u (Q x)) := by
  rw [w1pLinearIsometryEquiv_def]
  filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae Q.toAffineIsometryEquiv
    (U := ⊤) (V := ⊤) (by simp) u] with x hx
  simpa using hx

@[simp]
theorem w1pLinearIsometryEquiv_symm (Q : E ≃ₗᵢ[ℝ] E) :
    (w1pLinearIsometryEquiv Q).symm = w1pLinearIsometryEquiv Q.symm :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

@[simp]
theorem w1pLinearIsometryEquiv_refl :
    w1pLinearIsometryEquiv (LinearIsometryEquiv.refl ℝ E) =
      LinearIsometryEquiv.refl ℝ (W1p (volume : Measure E) (⊤ : Opens E) 2) := by
  refine LinearIsometryEquiv.ext fun u ↦ W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_w1pLinearIsometryEquiv_ae (LinearIsometryEquiv.refl ℝ E) u] with x hx
  simpa using hx

/-- Composition law for `w1pLinearIsometryEquiv`: precomposition is contravariant. -/
theorem w1pLinearIsometryEquiv_trans (Q₁ Q₂ : E ≃ₗᵢ[ℝ] E) :
    w1pLinearIsometryEquiv (Q₁.trans Q₂) =
      (w1pLinearIsometryEquiv Q₂).trans (w1pLinearIsometryEquiv Q₁) := by
  refine LinearIsometryEquiv.ext fun u ↦ W1p.ext_value (Lp.ext ?_)
  have hmp : MeasurePreserving Q₁ (volume.restrict ((⊤ : Opens E) : Set E))
      (volume.restrict ((⊤ : Opens E) : Set E)) := by
    simpa [Measure.restrict_univ] using Q₁.measurePreserving
  filter_upwards [value_w1pLinearIsometryEquiv_ae (Q₁.trans Q₂) u,
    value_w1pLinearIsometryEquiv_ae Q₁ (w1pLinearIsometryEquiv Q₂ u),
    hmp.quasiMeasurePreserving.ae (value_w1pLinearIsometryEquiv_ae Q₂ u)] with x h1 h2 h3
  simpa [h1, h2] using h3.symm

end W1pAction

/-- The radial subspace `H^1_{\mathrm{rad}}(E)` of `TauCeti.W1p (volume : Measure E) ⊤ 2`, defined
as the fixed-point subspace of all linear isometry equivalences `Q : E ≃ₗᵢ[ℝ] E`. -/
noncomputable def w1pRadialSubspace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Submodule ℝ (W1p (volume : Measure E) (⊤ : Opens E) 2) :=
  isometricFixedSubspace (w1pLinearIsometryEquiv (E := E))

section W1pRadialTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Definitional identity for `TauCeti.w1pRadialSubspace`. -/
theorem w1pRadialSubspace_def :
    w1pRadialSubspace E = isometricFixedSubspace (w1pLinearIsometryEquiv (E := E)) := rfl

@[simp, grind =]
theorem mem_w1pRadialSubspace_iff {u : W1p (volume : Measure E) (⊤ : Opens E) 2} :
    u ∈ w1pRadialSubspace E ↔ ∀ Q : E ≃ₗᵢ[ℝ] E, w1pLinearIsometryEquiv Q u = u := Iff.rfl

/-- Almost-everywhere value characterization of membership in `TauCeti.w1pRadialSubspace E`. -/
theorem mem_w1pRadialSubspace_iff_value_ae {u : W1p (volume : Measure E) (⊤ : Opens E) 2} :
    u ∈ w1pRadialSubspace E ↔
      ∀ Q : E ≃ₗᵢ[ℝ] E, W1p.value u =ᵐ[volume] fun x ↦ W1p.value u (Q x) := by
  rw [mem_w1pRadialSubspace_iff]
  refine forall_congr' fun Q ↦ ?_
  have hval : W1p.value (w1pLinearIsometryEquiv Q u) =ᵐ[volume] fun x ↦ W1p.value u (Q x) := by
    simpa [Opens.coe_top, Measure.restrict_univ] using value_w1pLinearIsometryEquiv_ae Q u
  constructor
  · intro hQ
    simpa [hQ] using hval
  · intro hae
    refine W1p.ext_value (Lp.ext ?_)
    simpa [Opens.coe_top, Measure.restrict_univ] using hval.trans hae.symm

/-- The radial subspace `TauCeti.w1pRadialSubspace E` is closed in `W^{1,2}(E)`. -/
theorem isClosed_w1pRadialSubspace :
    IsClosed (w1pRadialSubspace E : Set (W1p (volume : Measure E) (⊤ : Opens E) 2)) :=
  isClosed_isometricFixedSubspace (w1pLinearIsometryEquiv (E := E))

/-- The radial subspace `TauCeti.w1pRadialSubspace E` is a complete Hilbert space. -/
@[instance]
theorem completeSpace_w1pRadialSubspace : CompleteSpace (w1pRadialSubspace E) :=
  completeSpace_isometricFixedSubspace (w1pLinearIsometryEquiv (E := E))

/-- **Palais's Principle of Symmetric Criticality on `H^1_{\mathrm{rad}}(E)`.** A radially
invariant Fréchet-differentiable functional on `W^{1,2}(E)` has zero Fréchet derivative at a radial
function `u ∈ w1pRadialSubspace E` if and only if its restriction to `w1pRadialSubspace E` has zero
Fréchet derivative at `u`. -/
theorem palais_symmetricCriticality_w1pRadial
    {I : W1p (volume : Measure E) (⊤ : Opens E) 2 → ℝ}
    {f' : W1p (volume : Measure E) (⊤ : Opens E) 2 →L[ℝ] ℝ}
    {u : W1p (volume : Measure E) (⊤ : Opens E) 2}
    (hinv : ∀ (Q : E ≃ₗᵢ[ℝ] E) (v : W1p (volume : Measure E) (⊤ : Opens E) 2),
      I (w1pLinearIsometryEquiv Q v) = I v)
    (hu : u ∈ w1pRadialSubspace E) (hf' : HasFDerivAt I f' u) :
    f' = 0 ↔ f'.comp (w1pRadialSubspace E).subtypeL = 0 :=
  palais_symmetricCriticality hinv hu hf'

/-- Operator-norm preservation for the Fréchet derivative of a radially invariant functional on
`W^{1,2}(E)` restricted to `w1pRadialSubspace E`. -/
theorem norm_fderiv_restrict_w1pRadial
    {I : W1p (volume : Measure E) (⊤ : Opens E) 2 → ℝ}
    {u : w1pRadialSubspace E}
    (hinv : ∀ (Q : E ≃ₗᵢ[ℝ] E) (v : W1p (volume : Measure E) (⊤ : Opens E) 2),
      I (w1pLinearIsometryEquiv Q v) = I v)
    (hI : DifferentiableAt ℝ I u) :
    ‖fderiv ℝ (fun v : w1pRadialSubspace E ↦ I v) u‖ = ‖fderiv ℝ I u‖ :=
  norm_fderiv_restrict_isometricFixedSubspace hinv hI

end W1pRadialTheory

end W1pRadial

/-! ### Domain-authentic non-vacuity witnesses -/

section Witnesses

/-- On `EuclideanSpace ℝ (Fin 2)` under the coordinate-swap linear isometry, the fixed subspace is
nontrivial and proper: `(1, 1)` is a nonzero fixed point and `(1, 0)` is not fixed. -/
theorem exists_isometricFixedSubspace_witnesses_euclidean_fin_two :
    ∃ (ρ : Unit → (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)))
      (x y : EuclideanSpace ℝ (Fin 2)),
      x ≠ 0 ∧ x ∈ isometricFixedSubspace ρ ∧ y ∉ isometricFixedSubspace ρ := by
  let swap : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨fun _ ↦ swap, x, y, ?_, ?_, ?_⟩
  · intro hx
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx
    simp [x] at h0
  · intro _
    ext i
    fin_cases i <;> simp [swap, x]
  · intro hy
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hy ())
    simp [swap, y] at h0

end Witnesses

end TauCeti
