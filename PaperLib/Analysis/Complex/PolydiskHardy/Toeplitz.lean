/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import PaperLib.Analysis.Complex.PolydiskHardy.Basic

/-!
# Multivariate Toeplitz Operators, Coordinate Shifts, and Bidisk Slice Decomposition

Develops multivariate Toeplitz operators `UnitAddTorus.toeplitz` on the boundary polydisk Hardy
Hilbert space `UnitAddTorus.PolydiskHardySpace d`, the doubly commuting pure coordinate shift
isometries `UnitAddTorus.coordShift d i`, and the unitary slice decomposition
`UnitAddTorus.bidiskToLpHardy` identifying `PolydiskHardySpace (Fin 2)` with
`lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2`.

## Main declarations

* `UnitAddTorus.toeplitz`, `UnitAddTorus.toeplitz_apply`, `UnitAddTorus.coe_toeplitz_apply`,
  `UnitAddTorus.toeplitz_apply_eq_zero_iff`, `UnitAddTorus.inner_toeplitz_apply`,
  `UnitAddTorus.hardyBasis_repr_toeplitz_apply`,
  `UnitAddTorus.inner_hardyBasis_toeplitz_hardyBasis`, `UnitAddTorus.adjoint_toeplitz`,
  `UnitAddTorus.toeplitz_const`, `UnitAddTorus.norm_toeplitz_le`:
  multivariate Toeplitz compression, monomial matrix entries, adjoint law, and norm bound.
* `UnitAddTorus.coordShift`, `UnitAddTorus.coordShift_hardyBasis`,
  `UnitAddTorus.coe_coordShift_apply`, `UnitAddTorus.coe_coordShift_pow_apply`,
  `UnitAddTorus.norm_coordShift_apply`, `UnitAddTorus.isometry_coordShift`,
  `UnitAddTorus.hardyBasis_repr_adjoint_coordShift`,
  `UnitAddTorus.hardyBasis_repr_pow_adjoint_coordShift`,
  `UnitAddTorus.adjoint_coordShift_hardyBasis`,
  `UnitAddTorus.tendsto_pow_adjoint_coordShift_zero`,
  `UnitAddTorus.coordShift_comm`, `UnitAddTorus.adjoint_coordShift_comm_of_ne`:
  coordinate shifts as doubly commuting pure isometries on $H^2(\mathbb{T}^d)$.
* `UnitAddTorus.bidiskToLpHardy`, `UnitAddTorus.hardyBasis_repr_bidiskToLpHardy`,
  `UnitAddTorus.bidiskEmbedRight`, `UnitAddTorus.bidiskSliceZero`,
  `UnitAddTorus.diskFunction_bidiskEmbedRight`, `UnitAddTorus.diskFunction_bidiskSliceZero`,
  `UnitAddTorus.bidiskToLpHardy_coordShift_zero_pow_bidiskEmbedRight`,
  `UnitAddTorus.hasSum_coordShift_zero_pow_bidiskEmbedRight`,
  `UnitAddTorus.hasSum_inner_bidiskToLpHardy`:
  unitary bidisk slice isomorphism $H^2(\mathbb{T}^2) \simeq \ell^2(\mathbb{N}, H^2(\mathbb{T}))$,
  shift intertwining, fiber embedding and slice evaluation, and orthogonal fiber series.

## References

* Shunhua Sun, Anjian Xu, *Characterizations of functions in wandering subspaces of the Bergman
  Shift via the Hardy space of the Bidisc*, arXiv:2209.08981 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace UnitAddTorus

/-! ### Section 1: Multivariate Toeplitz Operators -/

section Toeplitz

private lemma norm_compress_multiplicationOperator_le {d : Type*} [Fintype d]
    (φ : Lp ℂ ∞ (torusMeasure d)) :
    ‖(hardySubmodule d).orthogonalProjectionOnto ∘L Lp.multiplicationOperator φ ∘L
      (hardySubmodule d).subtypeL‖ ≤ ‖φ‖ := by
  calc _ ≤ ‖(hardySubmodule d).orthogonalProjectionOnto‖ *
        (‖Lp.multiplicationOperator (E := ℂ) φ‖ * ‖(hardySubmodule d).subtypeL‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖φ‖ * 1) := by
        gcongr
        · exact (hardySubmodule d).orthogonalProjectionOnto_norm_le
        · exact Lp.norm_multiplicationOperator_le φ
        · exact Submodule.norm_subtypeL_le _
    _ = ‖φ‖ := by ring

/-- The multivariate Toeplitz operator map on `PolydiskHardySpace d`, compressing ambient `L²`
multiplication by an essentially bounded symbol `φ : Lp ℂ ∞ (torusMeasure d)` onto
`hardySubmodule d`. -/
def toeplitz (d : Type*) [Fintype d] :
    Lp ℂ ∞ (torusMeasure d) →L[ℂ] PolydiskHardySpace d →L[ℂ] PolydiskHardySpace d :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (hardySubmodule d).orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator φ ∘L (hardySubmodule d).subtypeL
      map_add' := fun φ ψ ↦ by
        simp only [Lp.multiplicationOperator_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_add]
      map_smul' := fun c φ ↦ by
        simp only [Lp.multiplicationOperator_smul, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, RingHom.id_apply] }
    1 fun φ ↦ (one_mul ‖φ‖).symm ▸ norm_compress_multiplicationOperator_le φ

variable {d : Type*} [Fintype d]

private lemma mFourierBasis_repr_torus (f : Lp ℂ 2 (torusMeasure d)) (n : d → ℤ) :
    (mFourierBasis (d := d)).repr f n = mFourierCoeff (f : UnitAddTorus d → ℂ) n :=
  mFourierBasis_repr f n

private lemma ae_norm_mFourierLp_eq_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : d → ℤ) :
    ∀ᵐ x ∂torusMeasure d, ‖mFourierLp (d := d) p n x‖ = 1 := by
  filter_upwards [coeFn_mFourierLp (d := d) p n] with x hx
  simp only [hx, mFourier, ContinuousMap.coe_mk, norm_prod, AddCircle.fourier_apply,
      Circle.norm_coe,
    Finset.prod_const_one]

private lemma mFourierLp_smul_mFourierBasis (m n : d → ℤ) :
    (mFourierLp ∞ m • mFourierBasis n : Lp ℂ 2 (torusMeasure d)) = mFourierBasis (m + n) := by
  apply Lp.ext
  filter_upwards [coeFn_mFourierLp_smul m (mFourierBasis n),
    coeFn_mFourierLp (d := d) 2 n, coeFn_mFourierLp (d := d) 2 (m + n)] with x hx hn hmn
  rw [hx, coe_mFourierBasis, hn, hmn, mFourier_add]

private lemma mFourierLp_smul_mFourierLp_smul (m n : d → ℤ) (f : Lp ℂ 2 (torusMeasure d)) :
    (mFourierLp ∞ m • (mFourierLp ∞ n • f) : Lp ℂ 2 (torusMeasure d)) =
      mFourierLp ∞ (m + n) • f := by
  apply Lp.ext
  filter_upwards [coeFn_mFourierLp_smul m (mFourierLp ∞ n • f),
    coeFn_mFourierLp_smul n f, coeFn_mFourierLp_smul (m + n) f] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, mFourier_add, mul_assoc]

private lemma mFourierLp_zero_smul (f : Lp ℂ 2 (torusMeasure d)) :
    (mFourierLp (d := d) ∞ 0 • f : Lp ℂ 2 (torusMeasure d)) = f := by
  apply Lp.ext
  filter_upwards [coeFn_mFourierLp_smul (0 : d → ℤ) f] with x hx
  rw [hx, mFourier_zero (d := d), one_apply, one_mul]

private lemma mFourierCoeff_smul_mFourierBasis (a : Lp ℂ ∞ (torusMeasure d)) (m n : d → ℤ) :
    mFourierCoeff ((a • mFourierBasis m : Lp ℂ 2 (torusMeasure d)) : UnitAddTorus d → ℂ) n =
      mFourierCoeff (a : UnitAddTorus d → ℂ) (n - m) := by
  have hae : (a • mFourierBasis m : Lp ℂ 2 (torusMeasure d)) =ᵐ[torusMeasure d]
      (mFourierLp ∞ m • a : Lp ℂ ∞ (torusMeasure d)) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) a (mFourierBasis m),
      coeFn_mFourierLp (d := d) 2 m, coeFn_mFourierLp_smul m a] with x hx hm hma
    rw [hx, Pi.smul_apply', coe_mFourierBasis, hm, hma, smul_eq_mul, mul_comm]
  rw [mFourierCoeff_congr_ae_torusMeasure hae, mFourierCoeff_mFourierLp_smul]

private lemma ext_hardyBasis {A B : PolydiskHardySpace d →L[ℂ] PolydiskHardySpace d}
    (h : ∀ α : d → ℕ, A (hardyBasis d α) = B (hardyBasis d α)) : A = B := by
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (hardyBasis d).dense_span) ?_
  rintro _ ⟨α, rfl⟩
  exact h α

/-- Definitional compression formula for `UnitAddTorus.toeplitz`. -/
theorem toeplitz_apply (φ : Lp ℂ ∞ (torusMeasure d)) :
    toeplitz d φ = (hardySubmodule d).orthogonalProjectionOnto ∘L
      Lp.multiplicationOperator φ ∘L (hardySubmodule d).subtypeL := by rfl

/-- Coercing `toeplitz d φ f` to ambient `L²` applies `(hardySubmodule d).starProjection` to
`φ • f`. -/
theorem coe_toeplitz_apply (φ : Lp ℂ ∞ (torusMeasure d)) (f : PolydiskHardySpace d) :
    (toeplitz d φ f : Lp ℂ 2 (torusMeasure d)) =
      (hardySubmodule d).starProjection (φ • (f : Lp ℂ 2 (torusMeasure d))) := by
  rw [toeplitz_apply, Submodule.starProjection_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Lp.multiplicationOperator_apply]

/-- `toeplitz d φ f = 0` if and only if `φ • f` lies in `(hardySubmodule d)ᗮ`. -/
theorem toeplitz_apply_eq_zero_iff (φ : Lp ℂ ∞ (torusMeasure d)) (f : PolydiskHardySpace d) :
    toeplitz d φ f = 0 ↔ φ • (f : Lp ℂ 2 (torusMeasure d)) ∈ (hardySubmodule d)ᗮ := by
  simp only [toeplitz_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Lp.multiplicationOperator_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff]

/-- Pairing `toeplitz d φ g` against any `f : PolydiskHardySpace d` equals the ambient `L²` inner
product `⟪f, φ • g⟫`. -/
theorem inner_toeplitz_apply (φ : Lp ℂ ∞ (torusMeasure d)) (f g : PolydiskHardySpace d) :
    ⟪f, toeplitz d φ g⟫_ℂ =
      ⟪(f : Lp ℂ 2 (torusMeasure d)), φ • (g : Lp ℂ 2 (torusMeasure d))⟫_ℂ := by
  rw [toeplitz_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Submodule.subtypeL_apply,
    Lp.multiplicationOperator_apply]

/-- Coordinates of `toeplitz d φ f` in `hardyBasis d` are the nonnegative Fourier coefficients of
`φ • f`. -/
@[simp]
theorem hardyBasis_repr_toeplitz_apply (φ : Lp ℂ ∞ (torusMeasure d))
    (f : PolydiskHardySpace d) (α : d → ℕ) :
    (hardyBasis d).repr (toeplitz d φ f) α =
      mFourierCoeff ((φ • (f : Lp ℂ 2 (torusMeasure d)) : Lp ℂ 2 (torusMeasure d)) :
        UnitAddTorus d → ℂ) (fun i ↦ (α i : ℤ)) := by
  rw [HilbertBasis.repr_apply_apply, inner_toeplitz_apply, coe_hardyBasis,
    ← HilbertBasis.repr_apply_apply, mFourierBasis_repr_torus]

/-- **Monomial matrix entries**: in `hardyBasis d`, `⟪e_α, T_φ e_β⟫ = φ̂(α - β)`. -/
theorem inner_hardyBasis_toeplitz_hardyBasis (φ : Lp ℂ ∞ (torusMeasure d)) (α β : d → ℕ) :
    ⟪hardyBasis d α, toeplitz d φ (hardyBasis d β)⟫_ℂ =
      mFourierCoeff (φ : UnitAddTorus d → ℂ) (fun i ↦ (α i : ℤ) - (β i : ℤ)) := by
  rw [← HilbertBasis.repr_apply_apply, hardyBasis_repr_toeplitz_apply, coe_hardyBasis,
    mFourierCoeff_smul_mFourierBasis]
  rfl

/-- The Hilbert-space adjoint of `toeplitz d φ` is `toeplitz d (star φ)`. -/
@[simp]
theorem adjoint_toeplitz (φ : Lp ℂ ∞ (torusMeasure d)) :
    ContinuousLinearMap.adjoint (toeplitz d φ) = toeplitz d (star φ) := by
  rw [toeplitz_apply, toeplitz_apply, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto, Lp.adjoint_multiplicationOperator,
    ContinuousLinearMap.comp_assoc]

/-- The Toeplitz operator of a constant symbol `c` is `c • id`. -/
@[simp]
theorem toeplitz_const (c : ℂ) :
    toeplitz d (Lp.const ∞ (torusMeasure d) c) =
      c • ContinuousLinearMap.id ℂ (PolydiskHardySpace d) := by
  ext f : 2
  rw [coe_toeplitz_apply, ← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_const]
  simp [Submodule.starProjection_eq_self_iff.mpr ((hardySubmodule d).smul_mem c f.property)]

/-- Contractivity of the Toeplitz compression: `‖toeplitz d φ‖ ≤ ‖φ‖`. -/
theorem norm_toeplitz_le (φ : Lp ℂ ∞ (torusMeasure d)) : ‖toeplitz d φ‖ ≤ ‖φ‖ :=
  norm_compress_multiplicationOperator_le φ

end Toeplitz

/-! ### Section 2: Coordinate Shifts and Doubly Commuting Pure Isometries -/

section CoordShift

/-- The `i`-th coordinate shift $T_{z_i} = T_{e_{\delta_i}}$ on `PolydiskHardySpace d`. -/
def coordShift (d : Type*) [Fintype d] [DecidableEq d] (i : d) :
    PolydiskHardySpace d →L[ℂ] PolydiskHardySpace d :=
  toeplitz d (mFourierLp ∞ (Pi.single i 1))

/-- Definitional formula for `UnitAddTorus.coordShift`. -/
theorem coordShift_def (d : Type*) [Fintype d] [DecidableEq d] (i : d) :
    coordShift d i = toeplitz d (mFourierLp ∞ (Pi.single i 1)) := by rfl

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- On ambient `L²`, `coordShift d i` acts directly as multiplication by
`mFourierLp ∞ (Pi.single i 1)` without projection loss. -/
theorem coe_coordShift_apply (i : d) (f : PolydiskHardySpace d) :
    (coordShift d i f : Lp ℂ 2 (torusMeasure d)) =
      mFourierLp ∞ (Pi.single i 1) • (f : Lp ℂ 2 (torusMeasure d)) := by
  rw [coordShift_def, coe_toeplitz_apply]
  refine Submodule.starProjection_eq_self_iff.mpr ?_
  have hcast : (Pi.single i (1 : ℤ) : d → ℤ) =
      fun j ↦ (((Pi.single i (1 : ℕ) : d → ℕ) j : ℕ) : ℤ) := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [hcast]
  exact mFourierLp_natCast_smul_mem_hardySubmodule (Pi.single i 1) f.property

/-- Iterates `coordShift d i ^ k` act on ambient `L²` as multiplication by
`mFourierLp ∞ (Pi.single i (k : ℤ))`. -/
theorem coe_coordShift_pow_apply (i : d) (k : ℕ) (f : PolydiskHardySpace d) :
    ((coordShift d i ^ k) f : Lp ℂ 2 (torusMeasure d)) =
      mFourierLp ∞ (Pi.single i (k : ℤ)) • (f : Lp ℂ 2 (torusMeasure d)) := by
  induction k with
  | zero =>
    rw [pow_zero, one_apply_eq_self, Nat.cast_zero, Pi.single_zero, mFourierLp_zero_smul]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_coordShift_apply, ih,
      mFourierLp_smul_mFourierLp_smul]
    refine congrArg (fun v : d → ℤ ↦ mFourierLp ∞ v • (f : Lp ℂ 2 (torusMeasure d)))
      (funext fun j ↦ ?_)
    by_cases hj : j = i <;> simp [hj, add_comm]

/-- `coordShift d i` shifts the multi-index of `hardyBasis d α` by `Pi.single i 1`. -/
@[simp]
theorem coordShift_hardyBasis (i : d) (α : d → ℕ) :
    coordShift d i (hardyBasis d α) = hardyBasis d (α + Pi.single i 1) := by
  apply Subtype.ext
  rw [coe_coordShift_apply, coe_hardyBasis, mFourierLp_smul_mFourierBasis, coe_hardyBasis]
  refine congrArg (mFourierBasis (d := d)) (funext fun j ↦ ?_)
  by_cases hj : j = i <;> simp [hj, add_comm]

/-- Every coordinate shift preserves the `PolydiskHardySpace d` norm. -/
theorem norm_coordShift_apply (i : d) (f : PolydiskHardySpace d) :
    ‖coordShift d i f‖ = ‖f‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe f, coe_coordShift_apply,
    ← Lp.multiplicationOperator_apply]
  exact Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one (ae_norm_mFourierLp_eq_one ∞ _) _

/-- Every coordinate shift is an isometry of `PolydiskHardySpace d`. -/
theorem isometry_coordShift (i : d) : Isometry (coordShift d i) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_coordShift_apply i)

/-- The adjoint of `coordShift d i` shifts `hardyBasis d` coordinates up by `Pi.single i 1`. -/
theorem hardyBasis_repr_adjoint_coordShift (i : d) (f : PolydiskHardySpace d) (α : d → ℕ) :
    (hardyBasis d).repr ((ContinuousLinearMap.adjoint (coordShift d i)) f) α =
      (hardyBasis d).repr f (α + Pi.single i 1) := by
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    coordShift_hardyBasis, ← HilbertBasis.repr_apply_apply]

/-- Iterates of `(coordShift d i)^*` shift `hardyBasis d` coordinates up by `Pi.single i k`. -/
theorem hardyBasis_repr_pow_adjoint_coordShift (i : d) (k : ℕ) (f : PolydiskHardySpace d)
    (α : d → ℕ) :
    (hardyBasis d).repr (((ContinuousLinearMap.adjoint (coordShift d i)) ^ k) f) α =
      (hardyBasis d).repr f (α + Pi.single i k) := by
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, hardyBasis_repr_adjoint_coordShift, ih]
    refine congrArg ((hardyBasis d).repr f) (funext fun j ↦ ?_)
    by_cases hj : j = i <;> simp [hj]; omega

/-- Action of the backward coordinate shift `(coordShift d i)^*` on `hardyBasis d α`. -/
theorem adjoint_coordShift_hardyBasis (i : d) (α : d → ℕ) :
    (ContinuousLinearMap.adjoint (coordShift d i)) (hardyBasis d α) =
      if α i = 0 then 0 else hardyBasis d (α - Pi.single i 1) := by
  refine (hardyBasis d).repr.injective (lp.ext (funext fun β ↦ ?_))
  rw [hardyBasis_repr_adjoint_coordShift, HilbertBasis.repr_self, lp.single_apply]
  split_ifs with hα0
  · rw [map_zero, FunLike.coe_zero, Pi.zero_apply, Pi.single_eq_of_ne]
    intro heq
    have hi := congrFun heq i
    simp only [Pi.add_apply, Pi.single_eq_same, hα0] at hi
    omega
  · rw [HilbertBasis.repr_self, lp.single_apply]
    have hiff : β + Pi.single i 1 = α ↔ β = α - Pi.single i 1 := by
      simp only [funext_iff, Pi.add_apply, Pi.sub_apply]
      refine forall_congr' fun j ↦ ?_
      by_cases hj : j = i
      · subst hj; simp only [Pi.single_eq_same]; omega
      · simp [hj]
    by_cases hβ : β = α - Pi.single i 1
    · rw [hiff.mpr hβ, hβ, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (mt hiff.mp hβ), Pi.single_eq_of_ne hβ]

private lemma hardyBasis_repr_coordShift (i : d) (f : PolydiskHardySpace d) (α : d → ℕ) :
    (hardyBasis d).repr (coordShift d i f) α =
      if α i = 0 then 0 else (hardyBasis d).repr f (α - Pi.single i 1) := by
  rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
    adjoint_coordShift_hardyBasis]
  split_ifs with hα0
  · simp
  · rw [← HilbertBasis.repr_apply_apply]

/-- **Pureness of coordinate shifts**: for every `i : d` and `f : PolydiskHardySpace d`,
`((coordShift d i)^* ^ n) f → 0` in norm as `n → ∞`. -/
theorem tendsto_pow_adjoint_coordShift_zero (i : d) (f : PolydiskHardySpace d) :
    Tendsto (fun n : ℕ ↦ ((ContinuousLinearMap.adjoint (coordShift d i)) ^ n) f) atTop (𝓝 0) := by
  let T := ContinuousLinearMap.adjoint (coordShift d i)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  suffices hsq : Tendsto (fun n : ℕ ↦ ‖(T ^ n) f‖ ^ 2) atTop (𝓝 0) by
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  let g : ℕ → (d → ℕ) → ℝ := fun n β ↦ if n ≤ β i then ‖(hardyBasis d).repr f β‖ ^ 2 else 0
  have hnorm_eq : ∀ n : ℕ, ‖(T ^ n) f‖ ^ 2 = ∑' β : d → ℕ, g n β := fun n ↦ by
    have hparseval := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((hardyBasis d).repr ((T ^ n) f))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map, T,
      hardyBasis_repr_pow_adjoint_coordShift] at hparseval
    rw [hparseval]
    let φ : (d → ℕ) → (d → ℕ) := fun α ↦ α + Pi.single i n
    have hφ_inj : Function.Injective φ := fun α₁ α₂ h ↦ funext fun j ↦ by
      have hj := congrFun h j; simp only [φ, Pi.add_apply] at hj; omega
    have hcomp : (fun α : d → ℕ ↦ ‖(hardyBasis d).repr f (α + Pi.single i n)‖ ^ 2) =
        fun α ↦ g n (φ α) := funext fun α ↦ by
      dsimp only [g, φ]
      rw [ite_eq_left (by simp only [Pi.add_apply, Pi.single_eq_same]; omega)]
    rw [hcomp]
    exact Function.Injective.tsum_eq hφ_inj fun β hβ ↦ by
      have hnβ : n ≤ β i := by
        by_contra hlt
        exact hβ (ite_eq_right hlt)
      refine ⟨β - Pi.single i n, funext fun j ↦ ?_⟩
      dsimp only [φ, Pi.add_apply, Pi.sub_apply]
      by_cases hj : j = i
      · subst hj; simp only [Pi.single_eq_same]; omega
      · simp [hj]
  simp_rw [hnorm_eq]
  have hdom : Summable fun β : d → ℕ ↦ ‖(hardyBasis d).repr f β‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ((hardyBasis d).repr f)).summable (by norm_num)
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := g) (g := fun _ ↦ 0)
    hdom (fun β ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop (β i + 1)] with n hn
      dsimp only [g]; rw [ite_eq_right (by omega)])
    (Eventually.of_forall fun n β ↦ by
      dsimp only [g]
      split_ifs <;> simp [Real.norm_of_nonneg (sq_nonneg _), sq_nonneg _])
  rwa [tsum_zero] at hlim

/-- Any two coordinate shifts commute on `PolydiskHardySpace d`. -/
theorem coordShift_comm (i j : d) : Commute (coordShift d i) (coordShift d j) := by
  rw [commute_iff_eq]
  refine ext_hardyBasis fun α ↦ ?_
  simp only [mul_apply_eq_comp, coordShift_hardyBasis, add_assoc, add_comm (Pi.single i 1)]

/-- **Doubly commuting property**: for `i ≠ j`, `(coordShift d i)^*` commutes with
`coordShift d j`. -/
theorem adjoint_coordShift_comm_of_ne {i j : d} (hij : i ≠ j) :
    Commute (ContinuousLinearMap.adjoint (coordShift d i)) (coordShift d j) := by
  rw [commute_iff_eq]
  refine ext_hardyBasis fun α ↦ ?_
  simp only [mul_apply_eq_comp, coordShift_hardyBasis, adjoint_coordShift_hardyBasis]
  have hαij : (α + (Pi.single j 1 : d → ℕ)) i = α i := by
    simp [Pi.single_eq_of_ne hij]
  rw [hαij]
  split_ifs with hα0
  · simp
  · rw [coordShift_hardyBasis]
    refine congrArg (hardyBasis d) (funext fun k ↦ ?_)
    by_cases hki : k = i
    · subst hki; simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hij]; omega
    · simp [hki]

end CoordShift

/-! ### Section 3: Bidisk Slice Decomposition -/

section BidiskSlice

private def finTwoArrowEquiv : ℕ × ℕ ≃ (Fin 2 → ℕ) where
  toFun p := ![p.1, p.2]
  invFun α := (α 0, α 1)
  left_inv p := by ext <;> rfl
  right_inv α := funext fun i ↦ by fin_cases i <;> rfl

private lemma summable_row_of_lp_fin_two (c : lp (fun _ : Fin 2 → ℕ ↦ ℂ) 2) :
    (∀ j : ℕ, Summable fun m : ℕ ↦ ‖c ![j, m]‖ ^ 2) ∧
      Summable fun j : ℕ ↦ ∑' m : ℕ, ‖c ![j, m]‖ ^ 2 := by
  have hc : Summable fun α : Fin 2 → ℕ ↦ ‖c α‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp c).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hprod : Summable fun p : ℕ × ℕ ↦ ‖c ![p.1, p.2]‖ ^ 2 :=
    finTwoArrowEquiv.summable_iff.mpr hc
  exact (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ ‖c ![p.1, p.2]‖ ^ 2)
    fun _ ↦ sq_nonneg _).mp hprod

private def curryRowHardy (c : lp (fun _ : Fin 2 → ℕ ↦ ℂ) 2) (j : ℕ) : TauCeti.HardySpace :=
  TauCeti.hardyBasis.repr.symm ⟨fun m ↦ c ![j, m], memℓp_gen <| by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (summable_row_of_lp_fin_two c).1 j⟩

private lemma hardyBasis_repr_curryRowHardy (c : lp (fun _ : Fin 2 → ℕ ↦ ℂ) 2) (j m : ℕ) :
    TauCeti.hardyBasis.repr (curryRowHardy c j) m = c ![j, m] :=
  DFunLike.congr_fun (TauCeti.hardyBasis.repr.apply_symm_apply _) m

private lemma norm_sq_curryRowHardy (c : lp (fun _ : Fin 2 → ℕ ↦ ℂ) 2) (j : ℕ) :
    ‖curryRowHardy c j‖ ^ 2 = ∑' m : ℕ, ‖c ![j, m]‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (TauCeti.hardyBasis.repr (curryRowHardy c j))
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    hardyBasis_repr_curryRowHardy] using h

private def curryLpFun (c : lp (fun _ : Fin 2 → ℕ ↦ ℂ) 2) :
    lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2 :=
  ⟨curryRowHardy c, memℓp_gen <| by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_sq_curryRowHardy] using
      (summable_row_of_lp_fin_two c).2⟩

private def uncurryLpFun (v : lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2) :
    lp (fun _ : Fin 2 → ℕ ↦ ℂ) 2 :=
  ⟨fun α ↦ TauCeti.hardyBasis.repr (v (α 0)) (α 1), memℓp_gen <| by
    have hrow : ∀ j : ℕ, HasSum (fun m : ℕ ↦ ‖TauCeti.hardyBasis.repr (v j) m‖ ^ 2)
        (‖v j‖ ^ 2) := fun j ↦ by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
        lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (TauCeti.hardyBasis.repr (v j))
    have hv : Summable fun j : ℕ ↦ ‖v j‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have hprod : Summable fun p : ℕ × ℕ ↦ ‖TauCeti.hardyBasis.repr (v p.1) p.2‖ ^ 2 :=
      (summable_prod_of_nonneg
        (f := fun p : ℕ × ℕ ↦ ‖TauCeti.hardyBasis.repr (v p.1) p.2‖ ^ 2)
        fun _ ↦ sq_nonneg _).mpr
        ⟨fun j ↦ (hrow j).summable, hv.congr fun j ↦ (hrow j).tsum_eq.symm⟩
    have hpull : Summable fun α : Fin 2 → ℕ ↦ ‖TauCeti.hardyBasis.repr (v (α 0)) (α 1)‖ ^ 2 :=
      finTwoArrowEquiv.symm.summable_iff.mpr hprod
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hpull⟩

private def curryLpEquiv :
    lp (fun _ : Fin 2 → ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2 where
  toFun := curryLpFun
  invFun := uncurryLpFun
  left_inv c := lp.ext <| funext fun α ↦ by
    change TauCeti.hardyBasis.repr (curryRowHardy c (α 0)) (α 1) = c α
    rw [hardyBasis_repr_curryRowHardy]
    exact congrArg c (finTwoArrowEquiv.right_inv α)
  right_inv v := lp.ext <| funext fun j ↦ TauCeti.hardyBasis.repr.injective <|
    lp.ext <| funext fun m ↦ by
      change TauCeti.hardyBasis.repr (curryRowHardy (uncurryLpFun v) j) m =
        TauCeti.hardyBasis.repr (v j) m
      rw [hardyBasis_repr_curryRowHardy]
      rfl
  map_add' c₁ c₂ := lp.ext <| funext fun j ↦ TauCeti.hardyBasis.repr.injective <|
    lp.ext <| funext fun m ↦ by
      change TauCeti.hardyBasis.repr (curryRowHardy (c₁ + c₂) j) m =
        TauCeti.hardyBasis.repr (curryRowHardy c₁ j + curryRowHardy c₂ j) m
      simp [map_add, hardyBasis_repr_curryRowHardy]
  map_smul' z c := lp.ext <| funext fun j ↦ TauCeti.hardyBasis.repr.injective <|
    lp.ext <| funext fun m ↦ by
      change TauCeti.hardyBasis.repr (curryRowHardy (z • c) j) m =
        TauCeti.hardyBasis.repr (z • curryRowHardy c j) m
      simp [map_smul, hardyBasis_repr_curryRowHardy]
  norm_map' c := by
    change ‖curryLpFun c‖ = ‖c‖
    have hprod_sum : HasSum (fun p : ℕ × ℕ ↦ ‖c ![p.1, p.2]‖ ^ 2) (‖c‖ ^ 2) := by
      have hc := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hc
      exact finTwoArrowEquiv.hasSum_iff.mpr hc
    have hfib := hprod_sum.prod_fiberwise fun j ↦ ((summable_row_of_lp_fin_two c).1 j).hasSum
    have hnorm_lhs := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (curryLpFun c)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm_lhs
    have hsq : ‖curryLpFun c‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [hnorm_lhs, ← hfib.tsum_eq]
      exact tsum_congr fun j ↦ norm_sq_curryRowHardy c j
    nlinarith [norm_nonneg (curryLpFun c), norm_nonneg c]

/-- **Bidisk slice decomposition**: the canonical linear isometric equivalence
$H^2(\mathbb{T}^2) \simeq \ell^2(\mathbb{N}, H^2(\mathbb{T}))$ expanding along the first torus
coordinate. -/
def bidiskToLpHardy :
    PolydiskHardySpace (Fin 2) ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2 :=
  (hardyBasis (Fin 2)).repr.trans curryLpEquiv

/-- Coordinate characterization of `UnitAddTorus.bidiskToLpHardy`: the `m`-th Hardy coefficient of
the `j`-th fiber `bidiskToLpHardy q j` equals `(hardyBasis (Fin 2)).repr q ![j, m]`. -/
theorem hardyBasis_repr_bidiskToLpHardy (q : PolydiskHardySpace (Fin 2)) (j m : ℕ) :
    TauCeti.hardyBasis.repr (bidiskToLpHardy q j) m = (hardyBasis (Fin 2)).repr q ![j, m] :=
  hardyBasis_repr_curryRowHardy ((hardyBasis (Fin 2)).repr q) j m

private lemma ext_hardySpace {f g : TauCeti.HardySpace}
    (h : ∀ m : ℕ, TauCeti.hardyBasis.repr f m = TauCeti.hardyBasis.repr g m) : f = g :=
  TauCeti.hardyBasis.repr.injective (lp.ext (funext h))

private lemma fin_two_add_single_zero (j m k : ℕ) :
    (![j, m] : Fin 2 → ℕ) + Pi.single 0 k = ![j + k, m] := by
  ext i; fin_cases i <;> simp

private lemma fin_two_add_single_one (j m k : ℕ) :
    (![j, m] : Fin 2 → ℕ) + Pi.single 1 k = ![j, m + k] := by
  ext i; fin_cases i <;> simp

/-- Applying `coordShift (Fin 2) 0` annihilates the `0`-th `bidiskToLpHardy` fiber. -/
@[simp]
theorem bidiskToLpHardy_coordShift_zero_zero (q : PolydiskHardySpace (Fin 2)) :
    bidiskToLpHardy (coordShift (Fin 2) 0 q) 0 = 0 := by
  refine ext_hardySpace fun m ↦ ?_
  rw [hardyBasis_repr_bidiskToLpHardy, hardyBasis_repr_coordShift]
  simp

/-- Applying `coordShift (Fin 2) 0` shifts the `j`-th `bidiskToLpHardy` fiber to `j + 1`. -/
@[simp]
theorem bidiskToLpHardy_coordShift_zero_succ (q : PolydiskHardySpace (Fin 2)) (j : ℕ) :
    bidiskToLpHardy (coordShift (Fin 2) 0 q) (j + 1) = bidiskToLpHardy q j := by
  refine ext_hardySpace fun m ↦ ?_
  rw [hardyBasis_repr_bidiskToLpHardy, hardyBasis_repr_coordShift,
    ite_eq_right (by simp : (![j + 1, m] : Fin 2 → ℕ) 0 ≠ 0), hardyBasis_repr_bidiskToLpHardy]
  refine congrArg ((hardyBasis (Fin 2)).repr q) (funext fun i ↦ ?_)
  fin_cases i <;> simp

/-- Applying `(coordShift (Fin 2) 0)^*` shifts `bidiskToLpHardy` fibers backward (`j + 1 ↦ j`). -/
@[simp]
theorem bidiskToLpHardy_adjoint_coordShift_zero (q : PolydiskHardySpace (Fin 2)) (j : ℕ) :
    bidiskToLpHardy ((ContinuousLinearMap.adjoint (coordShift (Fin 2) 0)) q) j =
      bidiskToLpHardy q (j + 1) := by
  refine ext_hardySpace fun m ↦ ?_
  rw [hardyBasis_repr_bidiskToLpHardy, hardyBasis_repr_adjoint_coordShift,
    fin_two_add_single_zero, hardyBasis_repr_bidiskToLpHardy]

/-- Applying `coordShift (Fin 2) 1` acts fiberwise as `TauCeti.hardyShift` on each slice. -/
@[simp]
theorem bidiskToLpHardy_coordShift_one (q : PolydiskHardySpace (Fin 2)) (j : ℕ) :
    bidiskToLpHardy (coordShift (Fin 2) 1 q) j = TauCeti.hardyShift (bidiskToLpHardy q j) := by
  refine ext_hardySpace fun m ↦ ?_
  have hrhs : TauCeti.hardyBasis.repr (TauCeti.hardyShift (bidiskToLpHardy q j)) m =
      if m = 0 then 0 else TauCeti.hardyBasis.repr (bidiskToLpHardy q j) (m - 1) := by
    rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
      ← TauCeti.hardyBackwardShift_def]
    cases m with
    | zero => simp
    | succ n => simp [← HilbertBasis.repr_apply_apply]
  rw [hrhs, hardyBasis_repr_bidiskToLpHardy, hardyBasis_repr_coordShift]
  cases m with
  | zero => simp
  | succ n =>
    rw [ite_eq_right (by simp : (![j, n + 1] : Fin 2 → ℕ) 1 ≠ 0),
      ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, hardyBasis_repr_bidiskToLpHardy]
    refine congrArg ((hardyBasis (Fin 2)).repr q) (funext fun i ↦ ?_)
    fin_cases i <;> simp

/-- Powers of `coordShift (Fin 2) 1` act fiberwise as powers of `TauCeti.hardyShift`. -/
theorem bidiskToLpHardy_coordShift_one_pow (k : ℕ) (q : PolydiskHardySpace (Fin 2)) (j : ℕ) :
    bidiskToLpHardy ((coordShift (Fin 2) 1 ^ k) q) j =
      (TauCeti.hardyShift ^ k) (bidiskToLpHardy q j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      bidiskToLpHardy_coordShift_one, ih]

/-- Applying `(coordShift (Fin 2) 1)^*` acts fiberwise as `TauCeti.hardyBackwardShift`. -/
@[simp]
theorem bidiskToLpHardy_adjoint_coordShift_one (q : PolydiskHardySpace (Fin 2)) (j : ℕ) :
    bidiskToLpHardy ((ContinuousLinearMap.adjoint (coordShift (Fin 2) 1)) q) j =
      TauCeti.hardyBackwardShift (bidiskToLpHardy q j) := by
  refine ext_hardySpace fun m ↦ ?_
  rw [hardyBasis_repr_bidiskToLpHardy, hardyBasis_repr_adjoint_coordShift,
    fin_two_add_single_one, TauCeti.hardyBasis_repr_hardyBackwardShift,
    hardyBasis_repr_bidiskToLpHardy]

/-- Powers of `(coordShift (Fin 2) 1)^*` act fiberwise as powers of `TauCeti.hardyBackwardShift`. -/
theorem bidiskToLpHardy_pow_adjoint_coordShift_one (k : ℕ) (q : PolydiskHardySpace (Fin 2))
    (j : ℕ) :
    bidiskToLpHardy (((ContinuousLinearMap.adjoint (coordShift (Fin 2) 1)) ^ k) q) j =
      (TauCeti.hardyBackwardShift ^ k) (bidiskToLpHardy q j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      bidiskToLpHardy_adjoint_coordShift_one, ih]

private def lpSingleZeroLI : TauCeti.HardySpace →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2 where
  toLinearMap :=
    { toFun := fun g ↦ lp.single (E := fun _ : ℕ ↦ TauCeti.HardySpace) 2 0 g
      map_add' := fun g₁ g₂ ↦ lp.single_add (E := fun _ : ℕ ↦ TauCeti.HardySpace) 2 0 g₁ g₂
      map_smul' := fun z g ↦ by
        rw [RingHom.id_apply]
        exact lp.single_smul (E := fun _ : ℕ ↦ TauCeti.HardySpace) 2 0 z g }
  norm_map' g := by
    change ‖lp.single (E := fun _ : ℕ ↦ TauCeti.HardySpace) 2 0 g‖ = ‖g‖
    exact lp.norm_single (E := fun _ : ℕ ↦ TauCeti.HardySpace) (by norm_num : (0 : ℝ≥0∞) < 2) 0 g

/-- Isometric embedding of `TauCeti.HardySpace` into the `j = 0` fiber of
`PolydiskHardySpace (Fin 2)` (functions independent of the first torus variable). -/
def bidiskEmbedRight : TauCeti.HardySpace →ₗᵢ[ℂ] PolydiskHardySpace (Fin 2) :=
  bidiskToLpHardy.symm.toLinearIsometry.comp lpSingleZeroLI

/-- Definitional formula for `UnitAddTorus.bidiskEmbedRight`. -/
theorem bidiskEmbedRight_def (g : TauCeti.HardySpace) :
    bidiskEmbedRight g = bidiskToLpHardy.symm (lp.single 2 0 g) := by rfl

/-- Applying `bidiskToLpHardy` to `bidiskEmbedRight g` recovers `lp.single 2 0 g`. -/
@[simp]
theorem bidiskToLpHardy_bidiskEmbedRight (g : TauCeti.HardySpace) :
    bidiskToLpHardy (bidiskEmbedRight g) = lp.single 2 0 g := by
  rw [bidiskEmbedRight_def, LinearIsometryEquiv.apply_symm_apply]

/-- `bidiskEmbedRight` intertwines `TauCeti.hardyShift` with `coordShift (Fin 2) 1`. -/
theorem coordShift_one_bidiskEmbedRight (g : TauCeti.HardySpace) :
    coordShift (Fin 2) 1 (bidiskEmbedRight g) = bidiskEmbedRight (TauCeti.hardyShift g) := by
  refine bidiskToLpHardy.injective (lp.ext (funext fun j ↦ ?_))
  rw [bidiskToLpHardy_coordShift_one, bidiskToLpHardy_bidiskEmbedRight,
    bidiskToLpHardy_bidiskEmbedRight, lp.single_apply, lp.single_apply]
  by_cases hj : j = 0 <;> simp [hj]

/-- `bidiskEmbedRight` intertwines `TauCeti.hardyBackwardShift` with
`(coordShift (Fin 2) 1)^*`. -/
theorem adjoint_coordShift_one_bidiskEmbedRight (g : TauCeti.HardySpace) :
    (ContinuousLinearMap.adjoint (coordShift (Fin 2) 1)) (bidiskEmbedRight g) =
      bidiskEmbedRight (TauCeti.hardyBackwardShift g) := by
  refine bidiskToLpHardy.injective (lp.ext (funext fun j ↦ ?_))
  rw [bidiskToLpHardy_adjoint_coordShift_one, bidiskToLpHardy_bidiskEmbedRight,
    bidiskToLpHardy_bidiskEmbedRight, lp.single_apply, lp.single_apply]
  by_cases hj : j = 0 <;> simp [hj]

private lemma fin_two_zero_right_injective :
    Function.Injective (fun m : ℕ ↦ (![0, m] : Fin 2 → ℕ)) := fun m₁ m₂ h ↦ by
  simpa using congrFun h 1

/-- On the open unit bidisk, the interior power series of `bidiskEmbedRight g` at `![z, w]`
evaluates to `g.diskFunction w`. -/
theorem diskFunction_bidiskEmbedRight (g : TauCeti.HardySpace) {z w : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (bidiskEmbedRight g).diskFunction ![z, w] = g.diskFunction w := by
  have hzw : ∀ i : Fin 2, ‖(![z, w] : Fin 2 → ℂ) i‖ < 1 := fun i ↦ by
    fin_cases i <;> simpa
  have hbi := (bidiskEmbedRight g).hasSum_diskFunction hzw
  have hpull := (Function.Injective.hasSum_iff fin_two_zero_right_injective (fun α hα ↦ by
    have hα0 : α 0 ≠ 0 := fun h0 ↦ hα ⟨α 1, funext fun i ↦ by fin_cases i <;> simp [h0]⟩
    have hrepr : (hardyBasis (Fin 2)).repr (bidiskEmbedRight g) α = 0 := by
      have hα_eq : α = ![α 0, α 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hα_eq, ← hardyBasis_repr_bidiskToLpHardy, bidiskToLpHardy_bidiskEmbedRight,
        lp.single_apply, Pi.single_eq_of_ne hα0, map_zero, FunLike.coe_zero, Pi.zero_apply]
    rw [hrepr, zero_mul])).mpr hbi
  refine hpull.unique ((g.hasSum_diskFunction hw).congr_fun fun m ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← TauCeti.hardyBasis_repr, ← hardyBasis_repr_bidiskToLpHardy,
    bidiskToLpHardy_bidiskEmbedRight, lp.single_apply, Pi.single_eq_same, Fin.prod_univ_two]
  simp

private def lpEvalZeroCLM : lp (fun _ : ℕ ↦ TauCeti.HardySpace) 2 →L[ℂ] TauCeti.HardySpace :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by
      change ‖v 0‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact lp.norm_apply_le_norm two_ne_zero v 0

/-- Continuous linear `j = 0` fiber projection `q ↦ bidiskToLpHardy q 0` restricting a bidisk
Hardy function to the second coordinate at `z = 0`. -/
def bidiskSliceZero : PolydiskHardySpace (Fin 2) →L[ℂ] TauCeti.HardySpace :=
  lpEvalZeroCLM.comp bidiskToLpHardy.toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional evaluation formula for `UnitAddTorus.bidiskSliceZero`. -/
theorem bidiskSliceZero_def (q : PolydiskHardySpace (Fin 2)) :
    bidiskSliceZero q = bidiskToLpHardy q 0 := by rfl

/-- Evaluation formula for `UnitAddTorus.bidiskSliceZero`. -/
theorem bidiskSliceZero_apply (q : PolydiskHardySpace (Fin 2)) :
    bidiskSliceZero q = bidiskToLpHardy q 0 := by rfl

/-- `bidiskSliceZero` is a left inverse to `bidiskEmbedRight`. -/
@[simp]
theorem bidiskSliceZero_bidiskEmbedRight (g : TauCeti.HardySpace) :
    bidiskSliceZero (bidiskEmbedRight g) = g := by
  rw [bidiskSliceZero_apply, bidiskToLpHardy_bidiskEmbedRight, lp.single_apply, Pi.single_eq_same]

/-- Hardy coordinates of `bidiskSliceZero q` recover `(hardyBasis (Fin 2)).repr q ![0, m]`. -/
theorem hardyBasis_repr_bidiskSliceZero (q : PolydiskHardySpace (Fin 2)) (m : ℕ) :
    TauCeti.hardyBasis.repr (bidiskSliceZero q) m = (hardyBasis (Fin 2)).repr q ![0, m] := by
  rw [bidiskSliceZero_apply, hardyBasis_repr_bidiskToLpHardy]

/-- On the open unit disk `‖w‖ < 1`, the 1D disk function of `bidiskSliceZero q` equals the
interior bidisk extension `q.diskFunction ![0, w]`. -/
theorem diskFunction_bidiskSliceZero (q : PolydiskHardySpace (Fin 2)) {w : ℂ} (hw : ‖w‖ < 1) :
    (bidiskSliceZero q).diskFunction w = q.diskFunction ![0, w] := by
  have h0w : ∀ i : Fin 2, ‖(![0, w] : Fin 2 → ℂ) i‖ < 1 := fun i ↦ by
    fin_cases i <;> simp [hw]
  have hq := q.hasSum_diskFunction h0w
  have hpull := (Function.Injective.hasSum_iff fin_two_zero_right_injective (fun α hα ↦ by
    have hα0 : α 0 ≠ 0 := fun h0 ↦ hα ⟨α 1, funext fun i ↦ by fin_cases i <;> simp [h0]⟩
    rw [Fin.prod_univ_two]
    simp [zero_pow hα0])).mpr hq
  refine ((bidiskSliceZero q).hasSum_diskFunction hw).unique (hpull.congr_fun fun m ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← TauCeti.hardyBasis_repr, hardyBasis_repr_bidiskSliceZero, Fin.prod_univ_two]
  simp

private lemma bidiskToLpHardy_coordShift_zero_pow (j k : ℕ) (q : PolydiskHardySpace (Fin 2)) :
    bidiskToLpHardy ((coordShift (Fin 2) 0 ^ j) q) k =
      if k < j then 0 else bidiskToLpHardy q (k - j) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    cases k with
    | zero => simp
    | succ m =>
      rw [bidiskToLpHardy_coordShift_zero_succ, ih m]
      by_cases hmj : m < j
      · rw [ite_eq_left hmj, ite_eq_left (Nat.succ_lt_succ hmj)]
      · rw [ite_eq_right hmj, ite_eq_right (by omega), Nat.succ_sub_succ_eq_sub]

/-- `coordShift (Fin 2) 0 ^ j` maps `bidiskEmbedRight g` into the pure `j`-th fiber of
`bidiskToLpHardy`. -/
theorem bidiskToLpHardy_coordShift_zero_pow_bidiskEmbedRight (j k : ℕ)
    (g : TauCeti.HardySpace) :
    bidiskToLpHardy ((coordShift (Fin 2) 0 ^ j) (bidiskEmbedRight g)) k =
      if k = j then g else 0 := by
  rw [bidiskToLpHardy_coordShift_zero_pow, bidiskToLpHardy_bidiskEmbedRight, lp.single_apply]
  rcases lt_trichotomy k j with hkj | rfl | hjk
  · rw [ite_eq_left hkj, ite_eq_right hkj.ne]
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right hjk.ne', Pi.single_eq_of_ne (by omega)]

/-- **Orthogonal fiber expansion**: every `q : PolydiskHardySpace (Fin 2)` expands unconditionally
in `PolydiskHardySpace (Fin 2)` as `∑' j, (coordShift (Fin 2) 0 ^ j) (bidiskEmbedRight (q_j))`. -/
theorem hasSum_coordShift_zero_pow_bidiskEmbedRight (q : PolydiskHardySpace (Fin 2)) :
    HasSum (fun j : ℕ ↦ (coordShift (Fin 2) 0 ^ j) (bidiskEmbedRight (bidiskToLpHardy q j))) q := by
  have hsingle : ∀ j : ℕ,
      (coordShift (Fin 2) 0 ^ j) (bidiskEmbedRight (bidiskToLpHardy q j)) =
        bidiskToLpHardy.symm (lp.single 2 j (bidiskToLpHardy q j)) := fun j ↦ by
    refine bidiskToLpHardy.injective (lp.ext (funext fun k ↦ ?_))
    rw [bidiskToLpHardy_coordShift_zero_pow_bidiskEmbedRight,
      LinearIsometryEquiv.apply_symm_apply, lp.single_apply]
    by_cases hkj : k = j <;> simp [hkj]
  simp_rw [hsingle]
  have hlp := (bidiskToLpHardy.symm.toContinuousLinearEquiv.toContinuousLinearMap).hasSum
    (lp.hasSum_single ENNReal.ofNat_ne_top (bidiskToLpHardy q))
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply] using hlp

/-- **Slice Parseval identity**: the inner product of `q₁, q₂ : PolydiskHardySpace (Fin 2)` is the
unconditional sum of the fiberwise `TauCeti.HardySpace` inner products. -/
theorem hasSum_inner_bidiskToLpHardy (q₁ q₂ : PolydiskHardySpace (Fin 2)) :
    HasSum (fun j : ℕ ↦ ⟪bidiskToLpHardy q₁ j, bidiskToLpHardy q₂ j⟫_ℂ) ⟪q₁, q₂⟫_ℂ := by
  rw [← bidiskToLpHardy.inner_map_map q₁ q₂]
  exact lp.hasSum_inner (bidiskToLpHardy q₁) (bidiskToLpHardy q₂)

end BidiskSlice

end UnitAddTorus
