/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.FrankRouthHurwitz.LowDegree

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Complex Matrix Hurwitz Stability, Exponential Decay, and Low-Dimensional Criteria

General theory of complex matrix Hurwitz stability `Matrix.IsComplexHurwitzStable`, invariance and
invertibility properties, exponential decay of homogeneous linear complex matrix ODEs via
`TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic`, equilibrium tracking for affine complex
linear ODEs `x'(t) = M *ᵥ x(t) + u`, and explicit `2 × 2` and `3 × 3` complex matrix criteria.

## Main declarations

* `Matrix.IsComplexHurwitzStable`: predicate asserting every complex eigenvalue (characteristic
  root) of `M : Matrix ι ι ℂ` has strictly negative real part, with real-matrix bridge
  `Matrix.isComplexHurwitzStable_map_real_iff` and eigenvector characterization
  `Matrix.isComplexHurwitzStable_iff_forall_eigenvector`.
* `Matrix.IsComplexHurwitzStable.det_ne_zero`, `Matrix.IsComplexHurwitzStable.isUnit_det`,
  `Matrix.IsComplexHurwitzStable.isUnit`, `Matrix.IsComplexHurwitzStable.mulVec_bijective`,
  `Matrix.IsComplexHurwitzStable.re_trace_neg`: nonsingularity and trace negativity.
* `Matrix.isComplexHurwitzStable_transpose_iff`, `Matrix.isComplexHurwitzStable_conjTranspose_iff`,
  `Matrix.isComplexHurwitzStable_reindex_iff`, `Matrix.isComplexHurwitzStable_smul_real_iff`,
  `Matrix.isComplexHurwitzStable_diagonal_iff`: invariance and diagonal characterizations.
* `Matrix.IsComplexHurwitzStable.exists_exp_decay`,
  `Matrix.IsComplexHurwitzStable.tendsto_atTop_zero`,
  `Matrix.IsComplexHurwitzStable.existsUnique_mulVec_add_eq_zero`,
  `Matrix.IsComplexHurwitzStable.exists_exp_decay_sub_equilibrium`,
  `Matrix.IsComplexHurwitzStable.tendsto_atTop_equilibrium_of_hasDerivAt_add_const`:
  exponential stability and affine equilibrium tracking for complex matrix ODEs.
* `Matrix.isComplexHurwitzStable_fin_two_iff`,
  `Matrix.isComplexHurwitzStable_fin_three_iff_of_charpoly`,
  `Matrix.isComplexHurwitzStable_fin_three_iff`: explicit `2 × 2` and `3 × 3` criteria.
* `Matrix.exists_isComplexHurwitzStable_fin_three_witnesses`: positive coupled complex and
  sharpness counterexample witnesses on `Matrix (Fin 3) (Fin 3) ℂ`.

## References

* Anthony Hastir, Riccardo Muolo, *A generalized Routh-Hurwitz criterion for the stability
  analysis of polynomials with complex coefficients: application to the PI-control of vibrating
  structures*, arXiv:2307.02823 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Polynomial Topology

namespace Matrix

section GeneralComplexHurwitz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A complex square matrix `M : Matrix ι ι ℂ` is **complex Hurwitz stable** if every root of
its characteristic polynomial `M.charpoly` has strictly negative real part. -/
def IsComplexHurwitzStable (M : Matrix ι ι ℂ) : Prop :=
  ∀ z : ℂ, M.charpoly.eval z = 0 → z.re < 0

/-- Definitional unfolding of `Matrix.IsComplexHurwitzStable`. -/
theorem isComplexHurwitzStable_def (M : Matrix ι ι ℂ) :
    M.IsComplexHurwitzStable = (∀ z : ℂ, M.charpoly.eval z = 0 → z.re < 0) := rfl

@[grind =] theorem isComplexHurwitzStable_iff (M : Matrix ι ι ℂ) :
    M.IsComplexHurwitzStable ↔ ∀ z : ℂ, M.charpoly.eval z = 0 → z.re < 0 := Iff.rfl

@[simp] theorem isComplexHurwitzStable_charpoly_iff (M : Matrix ι ι ℂ) :
    M.charpoly.IsComplexHurwitzStable ↔ M.IsComplexHurwitzStable := by
  rw [Polynomial.isComplexHurwitzStable_iff, isComplexHurwitzStable_iff]
  exact and_iff_right M.charpoly_monic.ne_zero

/-- For a real matrix `M : Matrix ι ι ℝ`, `(M.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable` holds
if and only if `M.IsHurwitzStable`. -/
theorem isComplexHurwitzStable_map_real_iff (M : Matrix ι ι ℝ) :
    (M.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable ↔ M.IsHurwitzStable := by
  rw [isComplexHurwitzStable_iff, isHurwitzStable_iff, Matrix.charpoly_map]
  simp only [Polynomial.eval_map_algebraMap]

/-- Eigenvector characterization of `Matrix.IsComplexHurwitzStable`. -/
theorem isComplexHurwitzStable_iff_forall_eigenvector (M : Matrix ι ι ℂ) :
    M.IsComplexHurwitzStable ↔
      ∀ (z : ℂ) (v : ι → ℂ), v ≠ 0 → M *ᵥ v = z • v → z.re < 0 := by
  have hroot_iff (z : ℂ) : M.charpoly.eval z = 0 ↔ ∃ v : ι → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
    rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]
  exact ⟨fun h z v hv hmv ↦ h z ((hroot_iff z).2 ⟨v, hv, hmv⟩),
    fun h z hz ↦ let ⟨v, hv, hmv⟩ := (hroot_iff z).1 hz; h z v hv hmv⟩

/-- Zero cannot be an eigenvalue of a complex Hurwitz-stable matrix. -/
theorem IsComplexHurwitzStable.charpoly_eval_zero_ne_zero {M : Matrix ι ι ℂ}
    (hM : M.IsComplexHurwitzStable) : M.charpoly.eval 0 ≠ 0 := fun h0 ↦ by
  have := hM 0 h0; simp at this

/-- Every complex Hurwitz-stable matrix has nonzero determinant. -/
theorem IsComplexHurwitzStable.det_ne_zero {M : Matrix ι ι ℂ} (hM : M.IsComplexHurwitzStable) :
    M.det ≠ 0 := by
  have h0 : M.charpoly.eval 0 = (-1 : ℂ) ^ Fintype.card ι * M.det := by
    rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg]
  intro hdet; apply hM.charpoly_eval_zero_ne_zero; rw [h0, hdet, mul_zero]

/-- Every complex Hurwitz-stable matrix has unit determinant. -/
theorem IsComplexHurwitzStable.isUnit_det {M : Matrix ι ι ℂ} (hM : M.IsComplexHurwitzStable) :
    IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_ne_zero

/-- Every complex Hurwitz-stable matrix is invertible (`IsUnit`). -/
theorem IsComplexHurwitzStable.isUnit {M : Matrix ι ι ℂ} (hM : M.IsComplexHurwitzStable) :
    IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hM.isUnit_det

/-- Multiplication by a complex Hurwitz-stable matrix `M` is bijective on `ι → ℂ`. -/
theorem IsComplexHurwitzStable.mulVec_bijective {M : Matrix ι ι ℂ}
    (hM : M.IsComplexHurwitzStable) : Function.Bijective M.mulVec :=
  ⟨fun _ _ h ↦ Matrix.eq_zero_of_mulVec_eq_zero hM.det_ne_zero (by rw [mulVec_sub, h, sub_self]) |>
      sub_eq_zero.mp,
    fun y ↦ ⟨M⁻¹ *ᵥ y, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM.isUnit_det, Matrix.one_mulVec]⟩⟩

/-- Linear equivalence version of `Matrix.IsComplexHurwitzStable.mulVec_bijective`. -/
theorem IsComplexHurwitzStable.mulVecLin_bijective {M : Matrix ι ι ℂ}
    (hM : M.IsComplexHurwitzStable) : Function.Bijective M.mulVecLin := hM.mulVec_bijective

private lemma multiset_sum_neg_of_forall_neg {s : Multiset ℝ} (hne : s ≠ 0)
    (hneg : ∀ x ∈ s, x < 0) : s.sum < 0 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a t ih =>
    rw [Multiset.sum_cons]; have ha := hneg a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · simp only [ht, Multiset.sum_zero, add_zero]; exact ha
    · linarith [ih ht fun x hx ↦ hneg x (Multiset.mem_cons_of_mem hx)]

/-- On any nonempty finite index type `ι`, every complex Hurwitz-stable matrix has `(M.trace).re <
0`. -/
theorem IsComplexHurwitzStable.re_trace_neg [Nonempty ι] {M : Matrix ι ι ℂ}
    (hM : M.IsComplexHurwitzStable) : M.trace.re < 0 := by
  let P : ℂ[X] := M.charpoly
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hmonic : P.Monic := M.charpoly_monic
  have hdeg : P.natDegree = Fintype.card ι := M.charpoly_natDegree_eq_dim
  have hcard : P.roots.card = Fintype.card ι := by rw [← hdeg, hsplits.natDegree_eq_card_roots]
  have hne : P.roots ≠ 0 := fun h0 ↦ by
    rw [h0, Multiset.card_zero] at hcard; exact Fintype.card_ne_zero hcard.symm
  have hnext : P.nextCoeff = -M.trace := by
    have hdeg_pos : P.natDegree ≠ 0 := by rw [hdeg]; exact Fintype.card_ne_zero
    rw [Polynomial.nextCoeff_of_natDegree_pos (Nat.pos_of_ne_zero hdeg_pos), hdeg]
    linear_combination Matrix.trace_eq_neg_charpoly_coeff M
  have hsum : P.roots.sum = M.trace := by
    have hns := hsplits.nextCoeff_eq_neg_sum_roots_of_monic hmonic
    rw [hnext] at hns; exact neg_inj.mp hns.symm
  have hre : (P.roots.map Complex.re).sum = M.trace.re := by
    have hs : (P.roots.map Complex.reAddGroupHom).sum = M.trace.re := by
      rw [← map_multiset_sum Complex.reAddGroupHom P.roots, hsum]; rfl
    simpa using hs
  rw [← hre]
  refine multiset_sum_neg_of_forall_neg (by simpa using hne) fun x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
  exact hM z (Polynomial.isRoot_of_mem_roots hz)

@[simp, grind =] theorem isComplexHurwitzStable_transpose_iff (M : Matrix ι ι ℂ) :
    Mᵀ.IsComplexHurwitzStable ↔ M.IsComplexHurwitzStable := by
  simp only [isComplexHurwitzStable_iff, Matrix.charpoly_transpose]

@[simp, grind =] theorem isComplexHurwitzStable_conjTranspose_iff (M : Matrix ι ι ℂ) :
    Mᴴ.IsComplexHurwitzStable ↔ M.IsComplexHurwitzStable := by
  have hct : Mᴴ = (M.map (starRingEnd ℂ))ᵀ := by ext i j; rfl
  rw [isComplexHurwitzStable_iff, isComplexHurwitzStable_iff, hct, Matrix.charpoly_transpose,
    Matrix.charpoly_map]
  constructor
  · intro h z hz
    have hs := congrArg (starRingEnd ℂ) hz
    rw [map_zero, ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id,
      ← Polynomial.eval_map] at hs
    simpa using h (starRingEnd ℂ z) hs
  · intro h z hz
    rw [Polynomial.eval_map] at hz
    have hs := congrArg (starRingEnd ℂ) hz
    rw [map_zero, Polynomial.hom_eval₂,
      show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ from
        RingHom.ext Complex.conj_conj, Polynomial.eval₂_id] at hs
    simpa using h (starRingEnd ℂ z) hs

/-- Reindexing both rows and columns preserves complex matrix Hurwitz stability. -/
theorem isComplexHurwitzStable_reindex_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    (Matrix.reindex e e M).IsComplexHurwitzStable ↔ M.IsComplexHurwitzStable := by
  simp only [isComplexHurwitzStable_iff, Matrix.charpoly_reindex]

/-- Scaling a complex matrix by a positive real scalar preserves complex Hurwitz stability. -/
theorem isComplexHurwitzStable_smul_real_iff {c : ℝ} (hc : 0 < c) (M : Matrix ι ι ℂ) :
    ((c : ℂ) • M).IsComplexHurwitzStable ↔ M.IsComplexHurwitzStable := by
  rw [isComplexHurwitzStable_iff_forall_eigenvector, isComplexHurwitzStable_iff_forall_eigenvector]
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  constructor
  · intro h z v hv hmv
    have hmul : ((c : ℂ) • M) *ᵥ v = ((c : ℂ) * z) • v := by
      rw [Matrix.smul_mulVec, hmv, smul_smul]
    have hre := h ((c : ℂ) * z) v hv hmul; rw [Complex.re_ofReal_mul] at hre
    exact neg_of_mul_neg_right hre hc.le
  · intro h z v hv hmv
    rw [Matrix.smul_mulVec] at hmv
    have hmv' : M *ᵥ v = ((c : ℂ)⁻¹ * z) • v := by
      simpa only [smul_smul, inv_mul_cancel₀ hc0, one_smul] using congrArg ((c : ℂ)⁻¹ • ·) hmv
    have hre := h ((c : ℂ)⁻¹ * z) v hv hmv'
    rw [show ((c : ℂ)⁻¹ * z).re = c⁻¹ * z.re by rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]]
      at hre
    exact neg_of_mul_neg_right hre (inv_pos.mpr hc).le

/-- A diagonal complex matrix is Hurwitz stable if and only if every diagonal entry has strictly
negative real part. -/
theorem isComplexHurwitzStable_diagonal_iff (d : ι → ℂ) :
    (Matrix.diagonal d).IsComplexHurwitzStable ↔ ∀ i, (d i).re < 0 := by
  rw [isComplexHurwitzStable_iff_forall_eigenvector]
  constructor
  · intro h i; let e : ι → ℂ := Pi.single i (1 : ℂ)
    have he : e ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [e] using congrFun h0 i)
    have hmv : Matrix.diagonal d *ᵥ e = d i • e := by
      ext j; by_cases hji : j = i
      · subst hji; simp [e, Matrix.mulVec_diagonal]
      · simp [e, Matrix.mulVec_diagonal, hji]
    exact h (d i) e he hmv
  · intro hd z v hv hmv; obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    have hcoord := congrFun hmv i
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
    rw [(mul_left_inj' hi).mp hcoord.symm]; exact hd i

/-- On a nonempty index type, `c • 1` is complex Hurwitz stable if and only if `c.re < 0`. -/
theorem isComplexHurwitzStable_smul_one_iff [Nonempty ι] (c : ℂ) :
    (c • (1 : Matrix ι ι ℂ)).IsComplexHurwitzStable ↔ c.re < 0 := by
  have hdiag : c • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι ↦ c) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, isComplexHurwitzStable_diagonal_iff]
  exact ⟨fun h ↦ h (Classical.arbitrary ι), fun hc _ ↦ hc⟩

/-- The negative identity matrix `-1 : Matrix ι ι ℂ` is complex Hurwitz stable. -/
theorem isComplexHurwitzStable_neg_one : (-1 : Matrix ι ι ℂ).IsComplexHurwitzStable := by
  have hdiag : (-1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι ↦ (-1 : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, isComplexHurwitzStable_diagonal_iff]; intro _; norm_num

/-- On a nonempty index type, `0 : Matrix ι ι ℂ` is not complex Hurwitz stable. -/
theorem not_isComplexHurwitzStable_zero [Nonempty ι] :
    ¬ (0 : Matrix ι ι ℂ).IsComplexHurwitzStable := by
  intro h; have h0 : (0 : Matrix ι ι ℂ) = (0 : ℂ) • (1 : Matrix ι ι ℂ) := by simp
  rw [h0, isComplexHurwitzStable_smul_one_iff] at h; exact lt_irrefl 0 h

/-- On a nonempty index type, `1 : Matrix ι ι ℂ` is not complex Hurwitz stable. -/
theorem not_isComplexHurwitzStable_one [Nonempty ι] :
    ¬ (1 : Matrix ι ι ℂ).IsComplexHurwitzStable := by
  intro h; have h1 : (1 : Matrix ι ι ℂ) = (1 : ℂ) • (1 : Matrix ι ι ℂ) := by simp
  rw [h1, isComplexHurwitzStable_smul_one_iff] at h; norm_num at h

end GeneralComplexHurwitz

/-! ### Exponential Decay and Equilibrium Tracking -/

section ExponentialDecay

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mulVecLin_toContinuousLinearMap_aeval (M : Matrix ι ι ℂ) (p : ℂ[X]) :
    aeval (LinearMap.toContinuousLinearMap M.mulVecLin) p =
      LinearMap.toContinuousLinearMap (aeval M p).mulVecLin := by
  let φ : Matrix ι ι ℂ →ₐ[ℂ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
    (Module.End.toContinuousLinearMap (ι → ℂ)).toAlgHom.comp Matrix.toLinAlgEquiv'.toAlgHom
  have hφ : ∀ N : Matrix ι ι ℂ, φ N = LinearMap.toContinuousLinearMap N.mulVecLin := fun _ ↦ rfl
  rw [← hφ M, ← hφ (aeval M p), Polynomial.aeval_algHom_apply]

/-- **Exponential decay for complex Hurwitz-stable matrix ODEs**: every solution
`e : ℝ → ι → ℂ` of `e'(t) = M *ᵥ e(t)` decays exponentially `‖e t‖ ≤ K * exp (-α t) * ‖e 0‖`
for all `t ≥ 0`. -/
theorem IsComplexHurwitzStable.exists_exp_decay {M : Matrix ι ι ℂ}
    (hM : M.IsComplexHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ e : ℝ → ι → ℂ,
      (∀ s, HasDerivAt e (M *ᵥ e s) s) → ‖e t‖ ≤ K * Real.exp (-α * t) * ‖e 0‖ := by
  let L : (ι → ℂ) →L[ℂ] (ι → ℂ) := LinearMap.toContinuousLinearMap M.mulVecLin
  let LR : (ι → ℂ) →L[ℝ] (ι → ℂ) := L.restrictScalars ℝ
  have hchar : aeval L M.charpoly = 0 := by
    rw [mulVecLin_toContinuousLinearMap_aeval, Matrix.aeval_self_charpoly,
      Matrix.mulVecLin_zero, map_zero]
  obtain ⟨K, α, hK, hα, hbound⟩ := L.exists_norm_exp_smul_le_of_aeval_eq_zero' hchar hM
  let ψ : ((ι → ℂ) →L[ℂ] (ι → ℂ)) →ₐ[ℝ] ((ι → ℂ) →L[ℝ] (ι → ℂ)) :=
    { toFun := fun T ↦ T.restrictScalars ℝ
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun r ↦ by ext v; simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul] }
  have hψ_cont : Continuous ψ :=
    (LinearMap.mkContinuous ψ.toLinearMap 1 fun T ↦ by
      simpa only [one_mul] using
        ContinuousLinearMap.opNorm_le_bound (ψ.toLinearMap T) (norm_nonneg T) fun x ↦
          T.le_opNorm x).continuous
  let +nondep : NormedAlgebra ℚ ((ι → ℂ) →L[ℂ] (ι → ℂ)) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ ((ι → ℂ) →L[ℝ] (ι → ℂ)) := .restrictScalars ℚ ℝ _
  refine ⟨K, α, hK, hα, fun t ht e he ↦ ?_⟩
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun s ↦ (he s).continuousAt
  have he_eq : e t = NormedSpace.exp (t • LR) (e 0) :=
    ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt he_cont.continuousOn
      (fun s _ ↦ (he s).hasDerivWithinAt) ht
  have hexp_arg : t • LR = ψ ((t : ℂ) • L) := by
    ext v x; exact Complex.real_smul
  have hexp : NormedSpace.exp (t • LR) = ψ (NormedSpace.exp ((t : ℂ) • L)) := by
    rw [hexp_arg, ← NormedSpace.map_exp ψ hψ_cont ((t : ℂ) • L)]
  rw [he_eq, hexp]
  calc ‖(ψ (NormedSpace.exp ((t : ℂ) • L))) (e 0)‖
      = ‖NormedSpace.exp ((t : ℂ) • L) (e 0)‖ := rfl
    _ ≤ ‖NormedSpace.exp ((t : ℂ) • L)‖ * ‖e 0‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K * Real.exp (-α * t)) * ‖e 0‖ :=
        mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

/-- Every global solution of `e'(t) = M *ᵥ e(t)` for a complex Hurwitz-stable matrix `M`
converges to `0` as `t → +∞`. -/
theorem IsComplexHurwitzStable.tendsto_atTop_zero {M : Matrix ι ι ℂ}
    (hM : M.IsComplexHurwitzStable) {e : ℝ → ι → ℂ} (he : ∀ s, HasDerivAt e (M *ᵥ e s) s) :
    Tendsto e atTop (𝓝 0) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hM.exists_exp_decay
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖e 0‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hdecay t ht e he
  · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖e 0‖

/-- Every affine equation `M *ᵥ x_eq + u = 0` with `M` complex Hurwitz stable has a unique
equilibrium solution `x_eq : ι → ℂ`. -/
theorem IsComplexHurwitzStable.existsUnique_mulVec_add_eq_zero {M : Matrix ι ι ℂ}
    (hM : M.IsComplexHurwitzStable) (u : ι → ℂ) :
    ∃! x_eq : ι → ℂ, M *ᵥ x_eq + u = 0 := by
  obtain ⟨x_eq, hx⟩ := hM.mulVec_bijective.surjective (-u)
  refine ⟨x_eq, by dsimp only; rw [hx, neg_add_cancel], fun y hy ↦ hM.mulVec_bijective.injective ?_⟩
  rw [hx, eq_neg_of_add_eq_zero_left hy]

omit [DecidableEq ι] in
private lemma hasDerivAt_sub_equilibrium {M : Matrix ι ι ℂ} {u x_eq : ι → ℂ}
    (heq : M *ᵥ x_eq + u = 0) {x : ℝ → ι → ℂ} (hx : ∀ t, HasDerivAt x (M *ᵥ x t + u) t)
    (s : ℝ) : HasDerivAt (fun t ↦ x t - x_eq) (M *ᵥ (x s - x_eq)) s := by
  refine ((hx s).sub (hasDerivAt_const s x_eq)).congr_deriv ?_
  rw [sub_zero, Matrix.mulVec_sub, eq_neg_of_add_eq_zero_right heq, sub_eq_add_neg]

/-- Exponential convergence to equilibrium `x_eq` for affine complex ODEs `x'(t) = M *ᵥ x(t) + u`
when `M` is complex Hurwitz stable. -/
theorem IsComplexHurwitzStable.exists_exp_decay_sub_equilibrium {M : Matrix ι ι ℂ}
    (hM : M.IsComplexHurwitzStable) {u x_eq : ι → ℂ} (heq : M *ᵥ x_eq + u = 0)
    {x : ℝ → ι → ℂ} (hx : ∀ t, HasDerivAt x (M *ᵥ x t + u) t) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖x t - x_eq‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x_eq‖ := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hM.exists_exp_decay
  exact ⟨K, α, hK, hα, fun t ht ↦
    hdecay t ht (fun s ↦ x s - x_eq) (hasDerivAt_sub_equilibrium heq hx)⟩

/-- Asymptotic tracking: every solution of `x'(t) = M *ᵥ x(t) + u` with `M` complex Hurwitz stable
converges to the equilibrium `x_eq` satisfying `M *ᵥ x_eq + u = 0`. -/
theorem IsComplexHurwitzStable.tendsto_atTop_equilibrium_of_hasDerivAt_add_const
    {M : Matrix ι ι ℂ} (hM : M.IsComplexHurwitzStable) {u x_eq : ι → ℂ}
    (heq : M *ᵥ x_eq + u = 0) {x : ℝ → ι → ℂ} (hx : ∀ t, HasDerivAt x (M *ᵥ x t + u) t) :
    Tendsto x atTop (𝓝 x_eq) := by
  have he : Tendsto (fun t ↦ x t - x_eq) atTop (𝓝 0) :=
    hM.tendsto_atTop_zero (hasDerivAt_sub_equilibrium heq hx)
  simpa only [sub_add_cancel, zero_add] using he.add_const x_eq

end ExponentialDecay

/-! ### `2 × 2` and `3 × 3` Complex Matrix Criteria -/

section LowDimComplexMatrices

/-- **`2 × 2` complex matrix Routh–Hurwitz criterion** from an explicit quadratic characteristic
polynomial `M.charpoly = X ^ 2 + C ((a₁ + i b₁)) * X + C (a₂ + i b₂)`. -/
theorem isComplexHurwitzStable_fin_two_iff_of_charpoly {M : Matrix (Fin 2) (Fin 2) ℂ}
    {a₁ b₁ a₂ b₂ : ℝ}
    (hchar : M.charpoly = X ^ 2 + C ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * X +
      C ((a₂ : ℂ) + Complex.I * (b₂ : ℂ))) :
    M.IsComplexHurwitzStable ↔ 0 < a₁ ∧ 0 < a₁ ^ 2 * a₂ + a₁ * b₁ * b₂ - b₂ ^ 2 := by
  rw [← isComplexHurwitzStable_charpoly_iff, hchar]
  exact Polynomial.isComplexHurwitzStable_quadratic_iff a₁ b₁ a₂ b₂

/-- **`2 × 2` complex matrix Routh–Hurwitz criterion** in terms of trace and determinant. -/
theorem isComplexHurwitzStable_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.IsComplexHurwitzStable ↔
      0 < -M.trace.re ∧
        0 < (-M.trace.re) ^ 2 * M.det.re + (-M.trace.re) * (-M.trace.im) * M.det.im -
          M.det.im ^ 2 := by
  refine isComplexHurwitzStable_fin_two_iff_of_charpoly ?_
  rw [Matrix.charpoly_fin_two]
  have htr : -M.trace = ((-M.trace.re : ℝ) : ℂ) + Complex.I * ((-M.trace.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hdet : M.det = ((M.det.re : ℝ) : ℂ) + Complex.I * ((M.det.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [← htr, ← hdet, map_neg]; ring

/-- **`3 × 3` complex matrix Routh–Hurwitz criterion** from an explicit cubic characteristic
polynomial `M.charpoly = X ^ 3 + C (a₁ + i b₁) * X ^ 2 + C (a₂ + i b₂) * X + C (a₃ + i b₃)`. -/
theorem isComplexHurwitzStable_fin_three_iff_of_charpoly {M : Matrix (Fin 3) (Fin 3) ℂ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (hchar : M.charpoly = X ^ 3 + C ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * X ^ 2 +
      C ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) * X + C ((a₃ : ℂ) + Complex.I * (b₃ : ℂ))) :
    M.IsComplexHurwitzStable ↔
      0 < a₁ ∧
      0 < a₁ ^ 2 * a₂ - a₁ * a₃ + a₁ * b₁ * b₂ - b₂ ^ 2 ∧
      0 < (a₁ ^ 2 * a₂ - a₁ * a₃ + a₁ * b₁ * b₂ - b₂ ^ 2) ^ 2 * a₃ +
        ((a₁ ^ 2 * a₂ - a₁ * a₃ + a₁ * b₁ * b₂ - b₂ ^ 2) * b₂ -
          a₁ * (a₁ ^ 2 * b₃ - (a₁ * b₁ - b₂) * a₃)) *
          (a₁ ^ 2 * b₃ - (a₁ * b₁ - b₂) * a₃) := by
  rw [← isComplexHurwitzStable_charpoly_iff, hchar]
  exact Polynomial.isComplexHurwitzStable_cubic_iff a₁ b₁ a₂ b₂ a₃ b₃

/-- **`3 × 3` complex matrix Routh–Hurwitz criterion** in terms of `M.trace`,
`M.principalMinorSum 2`, and `M.det`. -/
theorem isComplexHurwitzStable_fin_three_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M.IsComplexHurwitzStable ↔
      0 < -M.trace.re ∧
      0 < (-M.trace.re) ^ 2 * (M.principalMinorSum 2).re - (-M.trace.re) * (-M.det.re) +
        (-M.trace.re) * (-M.trace.im) * (M.principalMinorSum 2).im -
        (M.principalMinorSum 2).im ^ 2 ∧
      0 < ((-M.trace.re) ^ 2 * (M.principalMinorSum 2).re - (-M.trace.re) * (-M.det.re) +
          (-M.trace.re) * (-M.trace.im) * (M.principalMinorSum 2).im -
          (M.principalMinorSum 2).im ^ 2) ^ 2 * (-M.det.re) +
        (((-M.trace.re) ^ 2 * (M.principalMinorSum 2).re - (-M.trace.re) * (-M.det.re) +
            (-M.trace.re) * (-M.trace.im) * (M.principalMinorSum 2).im -
            (M.principalMinorSum 2).im ^ 2) * (M.principalMinorSum 2).im -
          (-M.trace.re) * ((-M.trace.re) ^ 2 * (-M.det.im) -
            ((-M.trace.re) * (-M.trace.im) - (M.principalMinorSum 2).im) * (-M.det.re))) *
          ((-M.trace.re) ^ 2 * (-M.det.im) -
            ((-M.trace.re) * (-M.trace.im) - (M.principalMinorSum 2).im) * (-M.det.re)) := by
  refine isComplexHurwitzStable_fin_three_iff_of_charpoly ?_
  rw [M.charpoly_fin_three]
  have htr : -M.trace = ((-M.trace.re : ℝ) : ℂ) + Complex.I * ((-M.trace.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hm2 : M.principalMinorSum 2 =
      ((M.principalMinorSum 2).re : ℂ) + Complex.I * ((M.principalMinorSum 2).im : ℂ) := by
    apply Complex.ext <;> simp
  have hdet : -M.det = ((-M.det.re : ℝ) : ℂ) + Complex.I * ((-M.det.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [← htr, ← hm2, ← hdet, map_neg, map_neg]; ring

end LowDimComplexMatrices

section Witnesses

/-- Non-vacuity positive and sharpness witnesses for `Matrix.IsComplexHurwitzStable` on
`Matrix (Fin 3) (Fin 3) ℂ`:
1. A coupled `3 × 3` complex matrix (`M 0 1 = 1`, `M 1 0 = -10`, `M 1 1 = -4 - 4i`, `M 1 2 = -1`,
   `M 2 0 = 1`) satisfying `M.IsComplexHurwitzStable`, `M.det ≠ 0`, and `M.mulVec` bijectivity.
2. A coupled `3 × 3` complex sharpness matrix with `-M.trace.re = 4 > 0` failing stability. -/
theorem exists_isComplexHurwitzStable_fin_three_witnesses :
    (∃ M : Matrix (Fin 3) (Fin 3) ℂ,
      M 1 1 = -(4 + 4 * Complex.I) ∧ M.IsComplexHurwitzStable ∧ M.det ≠ 0 ∧
        Function.Bijective M.mulVec) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℂ, 0 < -M.trace.re ∧ ¬ M.IsComplexHurwitzStable) := by
  let M₁ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => 1
      | 1, 0 => -10 | 1, 1 => -(4 + 4 * Complex.I) | 1, 2 => -1
      | 2, 0 => 1
      | _, _ => 0
  have hchar₁ : M₁.charpoly =
      X ^ 3 + C (((4 : ℝ) : ℂ) + Complex.I * ((4 : ℝ) : ℂ)) * X ^ 2 +
        C (((10 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * X +
        C (((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [M₁.charpoly_fin_three, Matrix.trace_fin_three, M₁.principalMinorSum_two_fin_three,
      Matrix.det_fin_three]
    simp only [M₁, Matrix.of_apply]
    norm_num; ring
  have hM₁ : M₁.IsComplexHurwitzStable := by
    rw [isComplexHurwitzStable_fin_three_iff_of_charpoly hchar₁]; norm_num
  let M₂ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => 1
      | 1, 0 => -2 | 1, 1 => -(4 + 4 * Complex.I) | 1, 2 => -1
      | 2, 0 => 1
      | _, _ => 0
  have hchar₂ : M₂.charpoly =
      X ^ 3 + C (((4 : ℝ) : ℂ) + Complex.I * ((4 : ℝ) : ℂ)) * X ^ 2 +
        C (((2 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * X +
        C (((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [M₂.charpoly_fin_three, Matrix.trace_fin_three, M₂.principalMinorSum_two_fin_three,
      Matrix.det_fin_three]
    simp only [M₂, Matrix.of_apply]
    norm_num; ring
  have hM₂_tr : 0 < -M₂.trace.re := by
    rw [Matrix.trace_fin_three]; simp [M₂]
  have hM₂_not : ¬ M₂.IsComplexHurwitzStable := by
    rw [isComplexHurwitzStable_fin_three_iff_of_charpoly hchar₂]; norm_num
  exact ⟨⟨M₁, rfl, hM₁, hM₁.det_ne_zero, hM₁.mulVec_bijective⟩, ⟨M₂, hM₂_tr, hM₂_not⟩⟩

end Witnesses

end Matrix
