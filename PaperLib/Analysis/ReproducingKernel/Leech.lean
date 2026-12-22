/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ReproducingKernel.CompletePick

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.LinearCombination

/-!
# Generalized Leech's Theorem, Agler–McCarthy Universality, and Invariant-Subspace Factoring

Continuation of `PaperLib.Analysis.ReproducingKernel.CompletePick` completing the complete Pick
kernel theory (`namespace RKHS`):

1. **Generalized Leech's theorem for Drury–Arveson / Ball-Szegő kernels**:
   `RKHS.exists_contractive_multiplier_leech_of_inv_one_sub` constructs the lurking isometry via a
   Hilbert-basis `ℓ²` realization and obtains the transfer-function contractive multiplier `Φ`.
2. **Agler–McCarthy / McCullough–Quiggin universality**:
   `RKHS.isCompletePickKernel_irreducible_tfae` proves the three-way equivalence between
   `IsCompletePickKernel s`, positivity of `schurKernel s z₀ / s`, and a rescaled
   `(1 - ⟪b z, b w⟫_ℂ)⁻¹` representation.
3. **Generalized Leech's theorem for arbitrary irreducible complete Pick kernels**:
   `RKHS.leech_of_isIrreducible_isCompletePickKernel`.
4. **Invariant-subspace kernel division**:
   `RKHS.posSemidef_div_of_isMultInvariant_of_completePickFactor` proves that for any closed
   `Mult(H)`-invariant subspace `M` of a scalar RKHS `H` with kernel `ℓ = s * g` where `s` is an
   irreducible complete Pick kernel, the quotient kernel `ℓ_M / s` is positive semidefinite.
5. **Positive and negative witnesses**: `RKHS.isCompletePickKernel_szego` on `Metric.ball (0 : ℂ) 1`
   and `RKHS.not_isCompletePickKernel_bergman` showing that the Bergman kernel fails to be a
   complete Pick kernel.

## Main declarations

* `RKHS.exists_contractive_multiplier_leech_of_inv_one_sub`,
  `RKHS.isCompletePickKernel_irreducible_tfae`,
  `RKHS.leech_of_isIrreducible_isCompletePickKernel`.
* `RKHS.posSemidef_div_of_isMultInvariant_of_completePickFactor`.
* `RKHS.isCompletePickKernel_szego`, `RKHS.not_isCompletePickKernel_bergman`.

## References

* Scott McCullough, Georgios Tsikalas, *The complete Pick property for pairs of kernels and
  Shimorin's factorization*, arXiv:2405.16319 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Matrix Submodule Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder

namespace RKHS

/-! ### 1. Private Hilbert-Basis, Operator-Kernel, and Lurking-Isometry Helpers -/

section Helpers

variable {X : Type*}

private lemma posSemidef_conj_apply' {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (z w : X) :
    conj (k z w) = k w z := by simpa [RCLike.star_def] using hk.isHermitian.apply w z

private lemma posSemidef_rankOne_conj' (f : X → ℂ) :
    Matrix.PosSemidef fun z w ↦ f z * conj (f w) := by
  have heq : Matrix.vecMulVec f (star f) = fun z w ↦ f z * conj (f w) := by
    ext z w; simp [Matrix.vecMulVec_apply, RCLike.star_def]
  exact heq ▸ Matrix.posSemidef_vecMulVec_self_star f

private lemma posSemidef_re_diag_pos' {k : X → X → ℂ} (hk : Matrix.PosSemidef k) {x : X}
    (hx : k x x ≠ 0) : 0 < (k x x).re :=
  lt_of_le_of_ne (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).1 fun h0 ↦
    hx (Complex.ext h0.symm (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).2)

private lemma posSemidef_im_diag_zero' {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    (k x x).im = 0 := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).2

private lemma posSemidef_diag_eq_ofReal_re' {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    k x x = ((k x x).re : ℂ) := Complex.ext (by simp) (posSemidef_im_diag_zero' hk x)

private lemma eq_zero_of_mul_conjTranspose_diag_nonpos' {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {c : ℂ} (hc_pos : 0 < c.re) (hc_im : c.im = 0)
    (h : ∀ a : Fin N, 0 ≤ (-(c * (A * Aᴴ) a a)).re) : A = 0 := by
  ext a b; have ha := h a
  have hre : ((A * Aᴴ) a a).re = ∑ r : Fin N, ‖A a r‖ ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.re_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have him : ((A * Aᴴ) a a).im = 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.im_sum]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [Complex.mul_conj, Complex.ofReal_im]
  rw [Complex.neg_re, Complex.mul_re, hc_im, him, mul_zero, sub_zero, hre] at ha
  have hsum : ∑ r : Fin N, ‖A a r‖ ^ 2 ≤ 0 := by
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
      (f := fun r ↦ ‖A a r‖ ^ 2) (fun r _ ↦ sq_nonneg _)]
  have h0 : ‖A a b‖ ^ 2 = 0 :=
    le_antisymm ((Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖A a r‖)
      (Finset.mem_univ b)).trans hsum) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

private def hilbertBasisTensorLeft {ι K M : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (e : HilbertBasis ι ℂ K) (v : K) : M →L[ℂ] lp (fun _ : ι ↦ M) 2 := by
  have hmem (m : M) : Memℓp (fun i : ι ↦ e.repr v i • m) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hv : Summable fun i : ι ↦ ‖e.repr v i‖ ^ (2 : ℝ) := by
      simpa using (lp.memℓp (e.repr v)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    refine (hv.mul_right (‖m‖ ^ (2 : ℝ))).congr fun i ↦ ?_
    simp only [ENNReal.toReal_ofNat, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  let Llin : M →ₗ[ℂ] lp (fun _ : ι ↦ M) 2 :=
    { toFun := fun m ↦ ⟨fun i ↦ e.repr v i • m, hmem m⟩
      map_add' := fun m₁ m₂ ↦ by
        ext i; change e.repr v i • (m₁ + m₂) = e.repr v i • m₁ + e.repr v i • m₂
        exact smul_add _ _ _
      map_smul' := fun c m ↦ by
        ext i; change e.repr v i • (c • m) = c • (e.repr v i • m)
        exact smul_comm _ _ _ }
  refine Llin.mkContinuous ‖v‖ fun m ↦ ?_
  have hsq : ‖Llin m‖ ^ 2 = ‖v‖ ^ 2 * ‖m‖ ^ 2 := by
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (Llin m)
    have hv_norm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (e.repr v)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, e.repr.norm_map] at hnorm hv_norm
    rw [hnorm, hv_norm, ← tsum_mul_right]
    exact tsum_congr fun i ↦ by
      change ‖e.repr v i • m‖ ^ 2 = ‖e.repr v i‖ ^ 2 * ‖m‖ ^ 2; rw [norm_smul, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    (by rw [hsq, mul_pow])

private lemma opNorm_hilbertBasisTensorLeft_le {ι K M : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (e : HilbertBasis ι ℂ K) (v : K) :
    ‖hilbertBasisTensorLeft e v (M := M)‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun m ↦ ?_
  have hsq : ‖hilbertBasisTensorLeft e v m‖ ^ 2 = ‖v‖ ^ 2 * ‖m‖ ^ 2 := by
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (hilbertBasisTensorLeft e v m)
    have hv_norm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (e.repr v)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, e.repr.norm_map] at hnorm hv_norm
    rw [hnorm, hv_norm, ← tsum_mul_right]
    exact tsum_congr fun i ↦ by
      change ‖e.repr v i • m‖ ^ 2 = ‖e.repr v i‖ ^ 2 * ‖m‖ ^ 2; rw [norm_smul, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    (by rw [hsq, mul_pow])

private lemma inner_hilbertBasisTensorLeft {ι K M : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (e : HilbertBasis ι ℂ K) (v w : K) (m₁ m₂ : M) :
    ⟪hilbertBasisTensorLeft e v m₁, hilbertBasisTensorLeft e w m₂⟫_ℂ =
      ⟪v, w⟫_ℂ * ⟪m₁, m₂⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  change ∑' i : ι, ⟪e.repr v i • m₁, e.repr w i • m₂⟫_ℂ = _
  simp only [inner_smul_left, inner_smul_right]
  have hinner : ⟪v, w⟫_ℂ = ∑' i : ι, conj (e.repr v i) * e.repr w i := by
    rw [← e.repr.inner_map_map v w, lp.inner_eq_tsum]
    exact tsum_congr fun i ↦ by rw [RCLike.inner_apply, mul_comm]
  rw [hinner, ← tsum_mul_right]; exact tsum_congr fun i ↦ by ring

private lemma adjoint_comp_hilbertBasisTensorLeft {ι K M : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    (e : HilbertBasis ι ℂ K) (v w : K) :
    (hilbertBasisTensorLeft e v (M := M)).adjoint ∘L hilbertBasisTensorLeft e w =
      ⟪v, w⟫_ℂ • ContinuousLinearMap.id ℂ M := by
  refine ContinuousLinearMap.ext fun m₂ ↦ ext_inner_left ℂ fun m₁ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_hilbertBasisTensorLeft, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]

private lemma posSemidef_opKernel_hadamard_scalar {X E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {s : X → X → ℂ} (hs : Matrix.PosSemidef s)
    {K : Matrix X X (E →L[ℂ] E)} (hK : K.PosSemidef) :
    (Matrix.of fun z w ↦ s z w • K z w).PosSemidef := by
  classical
  have hK_Herm := hK.isHermitian
  rw [posSemidef_iff_re_sum_kernel']; refine ⟨?_, fun vv ↦ ?_⟩
  · ext z w
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply,
      ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℂ)),
      posSemidef_conj_apply' hs, show (K w z).adjoint = K z w from hK_Herm.apply z w]
  · let : Fact K.PosSemidef := ⟨hK⟩
    let S : Finset X := vv.support
    let A : Matrix S S ℂ := Matrix.of fun x y ↦ s x.val y.val
    let B : Matrix S S ℂ := Matrix.gram ℂ fun x : S ↦ kerFun (OfKernel K) x.val (vv x.val)
    have hquad :
        0 ≤ (star (fun _ : S ↦ (1 : ℂ)) ⬝ᵥ (A ⊙ B) *ᵥ fun _ : S ↦ (1 : ℂ)).re :=
      ((hs.submatrix Subtype.val).hadamard (Matrix.posSemidef_gram ℂ _)).re_dotProduct_nonneg _
    have heq :
        (vv.sum fun w v ↦ vv.sum fun z u ↦ ⟪(s z w • K z w) v, u⟫_ℂ) =
          star (fun _ : S ↦ (1 : ℂ)) ⬝ᵥ (A ⊙ B) *ᵥ fun _ : S ↦ (1 : ℂ) := by
      simp only [smul_apply, inner_smul_left, posSemidef_conj_apply' hs, Finsupp.sum, dotProduct,
        Matrix.mulVec, Pi.star_apply, star_one, one_mul, mul_one, Matrix.hadamard_apply,
        Matrix.of_apply, Matrix.gram_apply, A, B, S]
      symm
      rw [Finset.sum_coe_sort (s := S) (f := fun w ↦ ∑ z : S,
        s w z.val * ⟪kerFun (OfKernel K) w (vv w), kerFun (OfKernel K) z.val (vv z.val)⟫_ℂ)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_coe_sort (s := S) (f := fun z ↦
        s w z * ⟪kerFun (OfKernel K) w (vv w), kerFun (OfKernel K) z (vv z)⟫_ℂ)]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [← kernel_inner, OfKernel.kernel_ofKernel]
    exact heq ▸ hquad

private lemma posSemidef_opKernel_add {X E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {K₁ K₂ : Matrix X X (E →L[ℂ] E)} (h₁ : K₁.PosSemidef) (h₂ : K₂.PosSemidef) :
    (K₁ + K₂).PosSemidef := by
  rw [posSemidef_iff_re_sum_kernel']; refine ⟨h₁.isHermitian.add h₂.isHermitian, fun vv ↦ ?_⟩
  have hsum :
      (vv.sum fun w v ↦ vv.sum fun z u ↦ ⟪(K₁ + K₂) z w v, u⟫_ℂ) =
        (vv.sum fun w v ↦ vv.sum fun z u ↦ ⟪K₁ z w v, u⟫_ℂ) +
          (vv.sum fun w v ↦ vv.sum fun z u ↦ ⟪K₂ z w v, u⟫_ℂ) := by
    simp only [Matrix.add_apply, add_apply, inner_add_left, Finsupp.sum, Finset.sum_add_distrib]
  rw [hsum, map_add]; exact add_nonneg (h₁.re_sum_kernel' vv) (h₂.re_sum_kernel' vv)

private lemma posSemidef_opKernel_comp_adjoint {X E M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    (H : X → (M →L[ℂ] E)) :
    (Matrix.of fun z w ↦ H z ∘L (H w).adjoint).PosSemidef := by
  rw [posSemidef_iff_re_sum_kernel']; refine ⟨?_, fun vv ↦ ?_⟩
  · ext z w
    simp [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp]
  · set ξ : M := vv.sum fun w v ↦ (H w).adjoint v
    have heq : (vv.sum fun w v ↦ vv.sum fun z u ↦
        ⟪(Matrix.of fun a b ↦ H a ∘L (H b).adjoint) z w v, u⟫_ℂ) = ⟪ξ, ξ⟫_ℂ := by
      simp only [ξ, Finsupp.sum_inner, Finsupp.inner_sum]; rw [Finsupp.sum_comm]
      exact Finsupp.sum_congr fun z _ ↦ Finsupp.sum_congr fun w _ ↦ by
        rw [Matrix.of_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.adjoint_inner_right]
    rw [heq]; exact inner_self_nonneg (𝕜 := ℂ)

private lemma exists_contraction_of_inner_eq {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (f : ι → E₁) (g : ι → E₂) (h : ∀ a b, ⟪f a, f b⟫_ℂ = ⟪g a, g b⟫_ℂ) :
    ∃ V : E₁ →L[ℂ] E₂, ‖V‖ ≤ 1 ∧ ∀ a, V (f a) = g a := by
  let domMap : (ι →₀ ℂ) →ₗ[ℂ] E₁ := Finsupp.linearCombination ℂ f
  let codMap : (ι →₀ ℂ) →ₗ[ℂ] E₂ := Finsupp.linearCombination ℂ g
  have hnorm (c : ι →₀ ℂ) : ‖codMap c‖ = ‖domMap c‖ :=
    c.norm_linearCombination_eq_of_inner_eq fun a b ↦ (h a b).symm
  let Dsub : Submodule ℂ E₁ := domMap.range.topologicalClosure
  have : CompleteSpace Dsub := domMap.range.isClosed_topologicalClosure.completeSpace_coe
  let domToD : (ι →₀ ℂ) →ₗ[ℂ] Dsub :=
    domMap.codRestrict Dsub fun c ↦ Submodule.le_topologicalClosure _ ⟨c, rfl⟩
  have hdense : DenseRange domToD := by
    change Dense (domToD.range : Set Dsub); rw [Metric.dense_iff]
    rintro ⟨x, hx⟩ r hr
    obtain ⟨y, hy_ran, hy_dist⟩ := Metric.mem_closure_iff.mp hx r hr
    rcases hy_ran with ⟨c, rfl⟩
    refine ⟨domToD c, ?_, ⟨c, rfl⟩⟩
    change dist (domMap c) x < r; rwa [dist_comm]
  have hbound (c : ι →₀ ℂ) : ‖codMap c‖ ≤ 1 * ‖domToD c‖ := by rw [one_mul]; exact (hnorm c).le
  let V₀ : Dsub →L[ℂ] E₂ := codMap.extendOfNorm domToD
  have hV₀_norm : ‖V₀‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hdense zero_le_one hbound
  refine ⟨V₀ ∘L Dsub.orthogonalProjectionOnto, ?_, fun a ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ContinuousLinearMap.comp_apply]
    exact (V₀.le_opNorm _).trans <| (mul_le_mul hV₀_norm
      (Dsub.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · have hmem : f a ∈ Dsub :=
      Submodule.le_topologicalClosure _ ⟨Finsupp.single a 1, by simp [domMap]⟩
    change V₀ (Dsub.orthogonalProjectionOnto (f a)) = g a
    have hproj : Dsub.orthogonalProjectionOnto (f a) = ⟨f a, hmem⟩ :=
      Dsub.orthogonalProjectionOnto_mem_subspace_eq_self ⟨f a, hmem⟩
    have hdom_single : domToD (Finsupp.single a 1) = ⟨f a, hmem⟩ :=
      Subtype.ext (by simp [domToD, domMap])
    rw [hproj, ← hdom_single]
    simpa [V₀, codMap] using LinearMap.extendOfNorm_eq hdense ⟨1, hbound⟩ (Finsupp.single a 1)

private lemma posSemidef_opKernel_conjugate_defect {X E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] [CompleteSpace E₃]
    {U : E₁ →L[ℂ] E₂} (hU : ‖U‖ ≤ 1) (R : X → (E₂ →L[ℂ] E₃)) :
    (Matrix.of fun z w ↦ R z ∘L (1 - U ∘L U.adjoint) ∘L (R w).adjoint).PosSemidef := by
  have hU_adj : ‖U.adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  rw [posSemidef_iff_re_sum_kernel']; refine ⟨?_, fun vv ↦ ?_⟩
  · ext z w
    simp [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.one_def]
  · set ξ : E₂ := vv.sum fun w v ↦ (R w).adjoint v
    have heq : (vv.sum fun w v ↦ vv.sum fun z u ↦
        ⟪(Matrix.of fun a b ↦ R a ∘L (1 - U ∘L U.adjoint) ∘L (R b).adjoint) z w v, u⟫_ℂ) =
        ⟪(1 - U ∘L U.adjoint) ξ, ξ⟫_ℂ := by
      simp only [ξ, map_finsuppSum, Finsupp.sum_inner, Finsupp.inner_sum]; rw [Finsupp.sum_comm]
      exact Finsupp.sum_congr fun z _ ↦ Finsupp.sum_congr fun w _ ↦ by
        simp only [Matrix.of_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.adjoint_inner_right]
    rw [heq, sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, inner_sub_left,
      map_sub, inner_self_eq_norm_sq, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq, sub_nonneg]
    have hle : ‖U.adjoint ξ‖ ≤ ‖ξ‖ := by
      simpa using (U.adjoint.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right hU_adj (norm_nonneg ξ))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2

end Helpers

/-! ### 2. Generalized Leech's Theorem and Agler–McCarthy Universality -/

section LeechAndAglerMcCarthy

private lemma transfer_function_Q_formula {E F M MK : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    [NormedAddCommGroup MK] [InnerProductSpace ℂ MK] [CompleteSpace MK]
    (U : WithLp 2 (F × M) →L[ℂ] WithLp 2 (E × MK))
    (Lz Lw : M →L[ℂ] MK) (Hz Hw : M →L[ℂ] E) (Φz Φw : F →L[ℂ] E) (c : ℂ)
    (hLL : Lz.adjoint ∘L Lw = c • ContinuousLinearMap.id ℂ M)
    (hrowz : (WithLp.fstL 2 ℂ E MK + (Hz ∘L Lz.adjoint) ∘L WithLp.sndL 2 ℂ E MK) ∘L U =
      Φz ∘L WithLp.fstL 2 ℂ F M + Hz ∘L WithLp.sndL 2 ℂ F M)
    (hroww : (WithLp.fstL 2 ℂ E MK + (Hw ∘L Lw.adjoint) ∘L WithLp.sndL 2 ℂ E MK) ∘L U =
      Φw ∘L WithLp.fstL 2 ℂ F M + Hw ∘L WithLp.sndL 2 ℂ F M) :
    (WithLp.fstL 2 ℂ E MK + (Hz ∘L Lz.adjoint) ∘L WithLp.sndL 2 ℂ E MK) ∘L
        (1 - U ∘L U.adjoint) ∘L
        (WithLp.fstL 2 ℂ E MK + (Hw ∘L Lw.adjoint) ∘L WithLp.sndL 2 ℂ E MK).adjoint =
      ContinuousLinearMap.id ℂ E - Φz ∘L Φw.adjoint - (1 - c) • (Hz ∘L Hw.adjoint) := by
  let Rz := WithLp.fstL 2 ℂ E MK + (Hz ∘L Lz.adjoint) ∘L WithLp.sndL 2 ℂ E MK
  let Rw := WithLp.fstL 2 ℂ E MK + (Hw ∘L Lw.adjoint) ∘L WithLp.sndL 2 ℂ E MK
  have hadjRw : Rw.adjoint = WithLp.inlL2 ℂ E MK + WithLp.inrL2 ℂ E MK ∘L Lw ∘L Hw.adjoint := by
    simp only [Rw, map_add, ContinuousLinearMap.adjoint_comp, WithLp.adjoint_fstL,
      WithLp.adjoint_sndL, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
  have hRR : Rz ∘L Rw.adjoint = ContinuousLinearMap.id ℂ E + c • (Hz ∘L Hw.adjoint) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hadjRw, add_apply]
    simp only [add_apply, ContinuousLinearMap.comp_apply, WithLp.inlL2_apply, WithLp.inrL2_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst,
      WithLp.toLp_snd, zero_add, add_zero, ContinuousLinearMap.id_apply, smul_apply]
    have h1 := congrArg (fun T : M →L[ℂ] M ↦ T (Hw.adjoint v)) hLL
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at h1
    rw [h1, map_smul]
  have hadjRUw : (Rw ∘L U).adjoint =
      WithLp.inlL2 ℂ F M ∘L Φw.adjoint + WithLp.inrL2 ℂ F M ∘L Hw.adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint hroww
    simpa only [Rw, map_add, ContinuousLinearMap.adjoint_comp, WithLp.adjoint_fstL,
      WithLp.adjoint_sndL] using h
  have hRUUR : (Rz ∘L U) ∘L (Rw ∘L U).adjoint = Φz ∘L Φw.adjoint + Hz ∘L Hw.adjoint := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hadjRUw, add_apply]
    change (Rz ∘L U) _ = _
    rw [hrowz]
    simp only [add_apply, ContinuousLinearMap.comp_apply, WithLp.inlL2_apply, WithLp.inrL2_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst,
      WithLp.toLp_snd, add_zero, zero_add]
  have hQ_exp : Rz ∘L (1 - U ∘L U.adjoint) ∘L Rw.adjoint =
      Rz ∘L Rw.adjoint - (Rz ∘L U) ∘L (Rw ∘L U).adjoint := by
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_assoc]
  rw [hQ_exp, hRR, hRUUR, sub_smul, one_smul]; abel

private lemma transfer_function_of_lurking_contraction {X K_E E F G M ι : Type*}
    [NormedAddCommGroup K_E] [InnerProductSpace ℂ K_E]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    {b : X → K_E} (hb : ∀ x, ‖b x‖ < 1) (e : HilbertBasis ι ℂ K_E)
    {Y : Set X} (A : Y → (E →L[ℂ] G)) (B : Y → (F →L[ℂ] G)) (g : Y → (M →L[ℂ] G))
    {V : WithLp 2 (E × lp (fun _ : ι ↦ M) 2) →L[ℂ] WithLp 2 (F × M)} (hV_norm : ‖V‖ ≤ 1)
    (hV_apply : ∀ (z : Y) (u : G),
      V (WithLp.toLp 2 ((A z).adjoint u, hilbertBasisTensorLeft e (b z.val) ((g z).adjoint u))) =
        WithLp.toLp 2 ((B z).adjoint u, (g z).adjoint u)) :
    ∃ Φ : X → (F →L[ℂ] E),
      (multiplierDefectKernel (fun z w ↦ (1 - ⟪b z, b w⟫_ℂ)⁻¹)
        (fun z w ↦ (1 - ⟪b z, b w⟫_ℂ)⁻¹) Φ).PosSemidef ∧
      ∀ z : Y, A z ∘L Φ z.val = B z := by
  let MK := lp (fun _ : ι ↦ M) 2
  let L : X → (M →L[ℂ] MK) := fun x ↦ hilbertBasisTensorLeft e (b x)
  let s₀ : X → X → ℂ := fun z w ↦ (1 - ⟪b z, b w⟫_ℂ)⁻¹
  have h1sub_ne (z w : X) : 1 - ⟪b z, b w⟫_ℂ ≠ 0 :=
    TauCeti.one_sub_inner_ne_zero_of_mem_ball ℂ
      ⟨b z, mem_ball_zero_iff.mpr (hb z)⟩ ⟨b w, mem_ball_zero_iff.mpr (hb w)⟩
  have hs₀_psd : Matrix.PosSemidef s₀ := by
    let f : X → Metric.ball (0 : K_E) 1 := fun x ↦ ⟨b x, mem_ball_zero_iff.mpr (hb x)⟩
    have heq : s₀ = Matrix.submatrix (Matrix.of (TauCeti.druryArvesonKernel ℂ (E := K_E))) f f := by
      ext z w; simp [s₀, f, TauCeti.druryArvesonKernel_def]
    exact heq ▸ (TauCeti.posSemidef_druryArvesonKernel ℂ (E := K_E)).submatrix f
  let U : WithLp 2 (F × M) →L[ℂ] WithLp 2 (E × MK) := V.adjoint
  have hU_norm : ‖U‖ ≤ 1 := by simpa only [U, ContinuousLinearMap.adjoint.norm_map] using hV_norm
  let A₀ : F →L[ℂ] E := U.blockEntry11
  let B₀ : M →L[ℂ] E := U.blockEntry12
  let C₀ : F →L[ℂ] MK := U.blockEntry21
  let D₀ : M →L[ℂ] MK := U.blockEntry22
  have hD₀_norm : ‖D₀‖ ≤ 1 := U.opNorm_blockEntry22_le.trans hU_norm
  have hU_eq : U = ContinuousLinearMap.blockOp A₀ B₀ C₀ D₀ := U.blockOp_blockEntries.symm
  have hV_eq : V = ContinuousLinearMap.blockOp A₀.adjoint C₀.adjoint B₀.adjoint D₀.adjoint := by
    rw [← ContinuousLinearMap.adjoint_adjoint V]; change U.adjoint = _
    rw [hU_eq, ContinuousLinearMap.adjoint_blockOp]
  have hLD_lt (x : X) : ‖(L x).adjoint ∘L D₀‖ < 1 := by
    calc ‖(L x).adjoint ∘L D₀‖
        ≤ ‖(L x).adjoint‖ * ‖D₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖L x‖ * ‖D₀‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖L x‖ * 1 := mul_le_mul_of_nonneg_left hD₀_norm (norm_nonneg (L x))
      _ = ‖L x‖ := mul_one _
      _ < 1 := (opNorm_hilbertBasisTensorLeft_le e (b x)).trans_lt (hb x)
  let invLD (x : X) : M →L[ℂ] M := ↑(Units.oneSub ((L x).adjoint ∘L D₀) (hLD_lt x))⁻¹
  have hinvLD_left (x : X) : invLD x ∘L (1 - (L x).adjoint ∘L D₀) = 1 :=
    (Units.oneSub ((L x).adjoint ∘L D₀) (hLD_lt x)).inv_mul
  have hinvLD_right (x : X) : (1 - (L x).adjoint ∘L D₀) ∘L invLD x = 1 :=
    (Units.oneSub ((L x).adjoint ∘L D₀) (hLD_lt x)).mul_inv
  let H : X → (M →L[ℂ] E) := fun x ↦ B₀ ∘L invLD x
  let Φ : X → (F →L[ℂ] E) := fun x ↦ A₀ + H x ∘L (L x).adjoint ∘L C₀
  have hinterp (z : Y) : A z ∘L Φ z.val = B z := by
    have hV1 : A₀.adjoint ∘L (A z).adjoint + C₀.adjoint ∘L L z.val ∘L (g z).adjoint =
        (B z).adjoint := ContinuousLinearMap.ext fun u ↦ by
      have h := congrArg WithLp.fst (hV_apply z u); rw [hV_eq] at h; simpa [L] using h
    have hV2 : B₀.adjoint ∘L (A z).adjoint + D₀.adjoint ∘L L z.val ∘L (g z).adjoint =
        (g z).adjoint := ContinuousLinearMap.ext fun u ↦ by
      have h := congrArg WithLp.snd (hV_apply z u); rw [hV_eq] at h; simpa [L] using h
    have hsub : (1 - D₀.adjoint ∘L L z.val) ∘L (g z).adjoint = B₀.adjoint ∘L (A z).adjoint := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_assoc]
      exact sub_eq_of_eq_add hV2.symm
    have hadj_inv : (invLD z.val).adjoint ∘L (1 - D₀.adjoint ∘L L z.val) = 1 := by
      have h := congrArg ContinuousLinearMap.adjoint (hinvLD_right z.val)
      simpa only [ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_one,
        ContinuousLinearMap.adjoint_adjoint] using h
    have hg_eq : (g z).adjoint = (H z.val).adjoint ∘L (A z).adjoint := by
      have h1 := congrArg ((invLD z.val).adjoint ∘L ·) hsub
      rw [← ContinuousLinearMap.comp_assoc, hadj_inv, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp, ← ContinuousLinearMap.comp_assoc] at h1
      simpa only [H, ContinuousLinearMap.adjoint_comp] using h1
    have hΦ_adj : (Φ z.val).adjoint ∘L (A z).adjoint = (B z).adjoint := by
      calc (Φ z.val).adjoint ∘L (A z).adjoint
          = (A₀.adjoint + C₀.adjoint ∘L L z.val ∘L (H z.val).adjoint) ∘L (A z).adjoint := by
            simp only [Φ, map_add, ContinuousLinearMap.adjoint_comp,
              ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
        _ = A₀.adjoint ∘L (A z).adjoint +
              C₀.adjoint ∘L L z.val ∘L ((H z.val).adjoint ∘L (A z).adjoint) := by
            simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]
        _ = (B z).adjoint := by rw [← hg_eq, hV1]
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using
      congrArg ContinuousLinearMap.adjoint hΦ_adj
  let R : X → (WithLp 2 (E × MK) →L[ℂ] E) := fun x ↦
    WithLp.fstL 2 ℂ E MK + (H x ∘L (L x).adjoint) ∘L WithLp.sndL 2 ℂ E MK
  have hrow (x : X) :
      R x ∘L U = Φ x ∘L WithLp.fstL 2 ℂ F M + H x ∘L WithLp.sndL 2 ℂ F M := by
    have hHD : B₀ + H x ∘L (L x).adjoint ∘L D₀ = H x := by
      have h2 : H x ∘L (1 - (L x).adjoint ∘L D₀) = B₀ := by
        change (B₀ ∘L invLD x) ∘L (1 - (L x).adjoint ∘L D₀) = B₀
        rw [ContinuousLinearMap.comp_assoc, hinvLD_left x, ContinuousLinearMap.one_def,
          ContinuousLinearMap.comp_id]
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
        at h2
      exact eq_of_sub_eq_zero (by rw [← h2]; abel)
    refine ContinuousLinearMap.ext fun y ↦ ?_; rw [hU_eq]
    simp only [R, ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.blockOp_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_add, Φ]
    have hterm := congrArg (fun T : M →L[ℂ] E ↦ T y.snd) hHD
    simp only [add_apply, ContinuousLinearMap.comp_apply] at hterm; rw [← hterm]; abel
  let Q : Matrix X X (E →L[ℂ] E) :=
    Matrix.of fun z w ↦ R z ∘L (1 - U ∘L U.adjoint) ∘L (R w).adjoint
  have hQ_psd : Q.PosSemidef := posSemidef_opKernel_conjugate_defect hU_norm R
  have hQ_formula (z w : X) :
      Q z w = ContinuousLinearMap.id ℂ E - Φ z ∘L (Φ w).adjoint -
        (1 - ⟪b z, b w⟫_ℂ) • (H z ∘L (H w).adjoint) :=
    transfer_function_Q_formula U (L z) (L w) (H z) (H w) (Φ z) (Φ w) ⟪b z, b w⟫_ℂ
      (adjoint_comp_hilbertBasisTensorLeft e (b z) (b w)) (hrow z) (hrow w)
  refine ⟨Φ, ?_, hinterp⟩
  have heq : multiplierDefectKernel s₀ s₀ Φ =
      (Matrix.of fun z w ↦ s₀ z w • Q z w) + Matrix.of fun z w ↦ H z ∘L (H w).adjoint := by
    ext z w v
    simp only [multiplierDefectKernel_apply, Matrix.add_apply, add_apply, Matrix.of_apply,
      smul_apply, hQ_formula, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, smul_sub, smul_smul, s₀, inv_mul_cancel₀ (h1sub_ne z w),
      one_smul]
    abel
  exact heq ▸ posSemidef_opKernel_add (posSemidef_opKernel_hadamard_scalar hs₀_psd hQ_psd)
    (posSemidef_opKernel_comp_adjoint H)

/-- **Generalized Leech's theorem for Ball-Szegő / Drury–Arveson-type kernels**: let `K_E` be a
complete complex Hilbert space, `b : X → K_E` with `∀ x, ‖b x‖ < 1`, `δ : X → ℂ` nonvanishing, and
`s z w = δ z * conj (δ w) / (1 - ⟪b z, b w⟫_ℂ)`. Given complete Hilbert spaces `E, F, G`, a subset
`Y : Set X`, and operator maps `A : Y → (E →L[ℂ] G)`, `B : Y → (F →L[ℂ] G)` whose Leech kernel
`(z, w) ↦ s z w • (A z ∘L (A w)† - B z ∘L (B w)†)` is positive semidefinite on `Y`, there exists
`Φ : X → (F →L[ℂ] E)` such that `(multiplierDefectKernel s s Φ).PosSemidef` and
`∀ z : Y, A z ∘L Φ z.1 = B z`. -/
theorem exists_contractive_multiplier_leech_of_inv_one_sub {X K_E E F G : Type*}
    [NormedAddCommGroup K_E] [InnerProductSpace ℂ K_E] [CompleteSpace K_E]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {b : X → K_E} (hb : ∀ x, ‖b x‖ < 1) {δ : X → ℂ} (hδ : ∀ x, δ x ≠ 0)
    {s : X → X → ℂ} (hs : ∀ z w, s z w = δ z * conj (δ w) / (1 - ⟪b z, b w⟫_ℂ))
    (Y : Set X) (A : Y → (E →L[ℂ] G)) (B : Y → (F →L[ℂ] G))
    (hAB : (Matrix.of fun z w : Y ↦
      s z.val w.val • (A z ∘L (A w).adjoint - B z ∘L (B w).adjoint)).PosSemidef) :
    ∃ Φ : X → (F →L[ℂ] E),
      (multiplierDefectKernel s s Φ).PosSemidef ∧ ∀ z : Y, A z ∘L Φ z.val = B z := by
  classical
  let s₀ : X → X → ℂ := fun z w ↦ (1 - ⟪b z, b w⟫_ℂ)⁻¹
  have h1sub_ne (z w : X) : 1 - ⟪b z, b w⟫_ℂ ≠ 0 :=
    TauCeti.one_sub_inner_ne_zero_of_mem_ball ℂ
      ⟨b z, mem_ball_zero_iff.mpr (hb z)⟩ ⟨b w, mem_ball_zero_iff.mpr (hb w)⟩
  have hs_eq : s = rescaleKernel δ s₀ := by
    ext z w; rw [hs z w, rescaleKernel_apply, div_eq_mul_inv]
  let K : Matrix Y Y (G →L[ℂ] G) :=
    Matrix.of fun z w ↦ s₀ z.val w.val • (A z ∘L (A w).adjoint - B z ∘L (B w).adjoint)
  have hK_psd : K.PosSemidef := by
    have hK_eq : K = Matrix.of fun z w : Y ↦
        ((δ z.val)⁻¹ * conj ((δ w.val)⁻¹)) •
          (s z.val w.val • (A z ∘L (A w).adjoint - B z ∘L (B w).adjoint)) := by
      ext z w u
      have hz : (δ z.val)⁻¹ * δ z.val = 1 := inv_mul_cancel₀ (hδ z.val)
      have hw_ne : conj (δ w.val) ≠ 0 := by
        simpa [RCLike.star_def] using star_ne_zero.mpr (hδ w.val)
      have hw : conj (δ w.val)⁻¹ * conj (δ w.val) = 1 := by
        rw [map_inv₀]; exact inv_mul_cancel₀ hw_ne
      simp only [K, Matrix.of_apply, smul_apply, smul_smul, hs z.val w.val, s₀, div_eq_mul_inv]
      congr 1
      calc (1 - ⟪b z.val, b w.val⟫_ℂ)⁻¹
          = ((δ z.val)⁻¹ * δ z.val) * (conj (δ w.val)⁻¹ * conj (δ w.val)) *
              (1 - ⟪b z.val, b w.val⟫_ℂ)⁻¹ := by
            rw [hz, hw, one_mul, one_mul]
        _ = (δ z.val)⁻¹ * conj (δ w.val)⁻¹ *
              (δ z.val * conj (δ w.val) * (1 - ⟪b z.val, b w.val⟫_ℂ)⁻¹) := by
            ring
    rw [hK_eq]
    exact posSemidef_opKernel_hadamard_scalar (posSemidef_rankOne_conj' fun z : Y ↦ (δ z.val)⁻¹) hAB
  let : Fact K.PosSemidef := ⟨hK_psd⟩
  let M := OfKernel K
  let g : Y → (M →L[ℂ] G) := fun z ↦ eval M z
  have hgg (z w : Y) : g z ∘L (g w).adjoint = K z w := by
    change eval M z ∘L (eval M w).adjoint = K z w
    rw [← kerFun_eq_adjoint_eval, ← ContinuousLinearMap.adjoint_adjoint (eval M z),
      ← kerFun_eq_adjoint_eval, ← kernel_apply, OfKernel.kernel_ofKernel]
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℂ K_E
  let MK := lp (fun _ : ι ↦ M) 2
  let domVec : Y × G → WithLp 2 (E × MK) := fun p ↦
    WithLp.toLp 2 ((A p.1).adjoint p.2, hilbertBasisTensorLeft e (b p.1.val) ((g p.1).adjoint p.2))
  let codVec : Y × G → WithLp 2 (F × M) := fun p ↦
    WithLp.toLp 2 ((B p.1).adjoint p.2, (g p.1).adjoint p.2)
  have hinner_eq (p q : Y × G) : ⟪domVec p, domVec q⟫_ℂ = ⟪codVec p, codVec q⟫_ℂ := by
    rcases p with ⟨z, u⟩; rcases q with ⟨w, v⟩
    simp only [domVec, codVec, WithLp.prod_inner_apply]
    change ⟪(A z).adjoint u, (A w).adjoint v⟫_ℂ +
        ⟪hilbertBasisTensorLeft e (b z.val) ((g z).adjoint u),
          hilbertBasisTensorLeft e (b w.val) ((g w).adjoint v)⟫_ℂ =
      ⟪(B z).adjoint u, (B w).adjoint v⟫_ℂ + ⟪(g z).adjoint u, (g w).adjoint v⟫_ℂ
    rw [inner_hilbertBasisTensorLeft]
    have hA_in : ⟪(A z).adjoint u, (A w).adjoint v⟫_ℂ = ⟪(A w ∘L (A z).adjoint) u, v⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    have hB_in : ⟪(B z).adjoint u, (B w).adjoint v⟫_ℂ = ⟪(B w ∘L (B z).adjoint) u, v⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    have hg_in : ⟪(g z).adjoint u, (g w).adjoint v⟫_ℂ = ⟪K w z u, v⟫_ℂ := by
      rw [← hgg w z, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [hA_in, hB_in, hg_in]
    have hclear :
        (1 - ⟪b w.val, b z.val⟫_ℂ) • K w z = A w ∘L (A z).adjoint - B w ∘L (B z).adjoint := by
      simp only [K, Matrix.of_apply, smul_smul, s₀,
        mul_inv_cancel₀ (h1sub_ne w.val z.val), one_smul]
    have h1 := congrArg (fun T : G →L[ℂ] G ↦ ⟪T u, v⟫_ℂ) hclear
    simp only [smul_apply, sub_apply, inner_smul_left, inner_sub_left, map_sub, map_one,
      inner_conj_symm] at h1
    linear_combination -h1
  obtain ⟨V, hV_norm, hV_apply⟩ := exists_contraction_of_inner_eq domVec codVec hinner_eq
  obtain ⟨Φ, hΦ_psd, hΦ_int⟩ :=
    transfer_function_of_lurking_contraction hb e A B g hV_norm (fun z u ↦ hV_apply (z, u))
  exact ⟨Φ, hs_eq ▸ (posSemidef_multiplierDefectKernel_rescaleKernel_iff hδ s₀ s₀ Φ).mpr hΦ_psd,
    hΦ_int⟩

universe u

/-- **Agler–McCarthy and McCullough–Quiggin characterization of irreducible complete Pick kernels**:
for a positive-semidefinite scalar kernel `s : X → X → ℂ` with nonvanishing diagonal and
`IsIrreducibleKernel s`, the following three assertions are equivalent:
1. `IsCompletePickKernel s`,
2. `s` is everywhere nonvanishing and `schurKernel s z₀ / s` is positive semidefinite for some
   `z₀ : X`,
3. `s` admits a rescaled Drury–Arveson / Ball-Szegő representation
   `s z w = δ z * conj (δ w) / (1 - ⟪b z, b w⟫_ℂ)` for a complete complex Hilbert space `K`,
   nowhere-vanishing `δ : X → ℂ`, and `b : X → K` with `‖b x‖ < 1` for all `x`. -/
theorem isCompletePickKernel_irreducible_tfae {X : Type u} {s : X → X → ℂ}
    (hs : Matrix.PosSemidef s) (hs_diag : ∀ x, s x x ≠ 0) (hirr : IsIrreducibleKernel s) :
    List.TFAE [
      IsCompletePickKernel s,
      (∀ z w, s z w ≠ 0) ∧ ∃ z₀ : X, Matrix.PosSemidef fun w v ↦ schurKernel s z₀ w v / s w v,
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (δ : X → ℂ) (b : X → K),
        (∀ x, δ x ≠ 0) ∧ (∀ x, ‖b x‖ < 1) ∧
          ∀ z w, s z w = δ z * conj (δ w) / (1 - ⟪b z, b w⟫_ℂ)] := by
  tfae_have 1 → 2 := fun hcp ↦ by
    have hne : ∀ z w, s z w ≠ 0 := ne_zero_of_isIrreducible_isCompletePickKernel hcp hs_diag hirr
    obtain ⟨z₀⟩ := (isIrreducibleKernel_iff.mp hirr).1
    refine ⟨hne, z₀, ?_⟩
    obtain ⟨g, hg_psd, hg_eq⟩ :=
      exists_posSemidef_mul_zeroKernel_of_isCompletePickKernel hcp hs_diag
        (Set.finite_singleton z₀)
    have hdiv : (fun w v ↦ schurKernel s z₀ w v / s w v) = g := by
      ext w v; have h := hg_eq w v
      rw [zeroKernel_singleton hs (hs_diag z₀)] at h; rw [h, mul_div_cancel_left₀ _ (hne w v)]
    exact hdiv ▸ hg_psd
  tfae_have 2 → 3 := by
    rintro ⟨hne, z₀, hp_psd⟩
    let K := hp_psd.KolmogorovSpace
    let b : X → K := hp_psd.kolmogorovFeature
    let r : ℂ := ((√(s z₀ z₀).re : ℝ) : ℂ)
    let δ : X → ℂ := fun z ↦ s z z₀ / r
    have hsz₀_pos := posSemidef_re_diag_pos' hs (hs_diag z₀)
    have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsz₀_pos).ne'
    have hr_sq : r * r = s z₀ z₀ := by
      dsimp only [r]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsz₀_pos.le,
        ← posSemidef_diag_eq_ofReal_re' hs z₀]
    have hδ_ne (x : X) : δ x ≠ 0 := div_ne_zero (hne x z₀) hr_ne
    have h1sub (z w : X) : 1 - ⟪b z, b w⟫_ℂ = δ z * conj (δ w) / s z w := by
      rw [Matrix.PosSemidef.inner_kolmogorovFeature hp_psd]
      have hconj : conj (s w z₀) = s z₀ w := posSemidef_conj_apply' hs w z₀
      have hr_conj : conj r = r := Complex.conj_ofReal _
      simp only [schurKernel_apply, δ, map_div₀, hr_conj, hconj]
      have hprod : s z z₀ / r * (s z₀ w / r) = s z z₀ * s z₀ w / s z₀ z₀ := by
        rw [div_mul_div_comm, hr_sq]
      rw [hprod]; field_simp [hne z w, hs_diag z₀]; ring
    have hb_lt (x : X) : ‖b x‖ < 1 := by
      have hsq : ‖b x‖ ^ 2 < 1 := by
        rw [Matrix.PosSemidef.norm_kolmogorovFeature_sq hp_psd]
        have hpxx : 1 - (schurKernel s z₀ x x / s x x).re = ‖δ x‖ ^ 2 / (s x x).re := by
          have h1 := congrArg Complex.re (h1sub x x)
          rw [Matrix.PosSemidef.inner_kolmogorovFeature hp_psd, Complex.sub_re, Complex.one_re,
            Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
          have h2 : (((‖δ x‖ ^ 2 : ℝ) : ℂ) / s x x).re = ‖δ x‖ ^ 2 / (s x x).re := by
            conv_lhs => rw [posSemidef_diag_eq_ofReal_re' hs x]
            rw [← Complex.ofReal_div, Complex.ofReal_re]
          exact h1.trans h2
        have hpos : 0 < ‖δ x‖ ^ 2 / (s x x).re :=
          div_pos (sq_pos_of_pos (norm_pos_iff.mpr (hδ_ne x)))
            (posSemidef_re_diag_pos' hs (hs_diag x))
        change (schurKernel s z₀ x x / s x x).re < 1; linarith
      exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    refine ⟨K, inferInstance, inferInstance, inferInstance, δ, b, hδ_ne, hb_lt, fun z w ↦ ?_⟩
    rw [h1sub z w]
    have hnum_ne : δ z * conj (δ w) ≠ 0 :=
      mul_ne_zero (hδ_ne z) (by simpa [RCLike.star_def] using star_ne_zero.mpr (hδ_ne w))
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hnum_ne]
  tfae_have 3 → 1 := by
    rintro ⟨K, _, _, _, δ, b, hδ, hb, hs_rep⟩
    refine isCompletePickKernel_iff.mpr (isCompletePickPair_iff.mpr ⟨hs, hs, fun n N z W hP ↦ ?_⟩)
    have hW_eq (i j : Fin n) (hij : z i = z j) : W i = W j := by
      refine sub_eq_zero.mp <| eq_zero_of_mul_conjTranspose_diag_nonpos'
        (posSemidef_re_diag_pos' hs (hs_diag (z i))) (posSemidef_im_diag_zero' hs (z i))
        fun a ↦ ?_
      let idx2 : Fin 2 → Fin n × Fin N := ![(i, a), (j, a)]
      let M2 := (pickMatrix s s z W).submatrix idx2 idx2
      have hquad : 0 ≤ (star (![(1 : ℂ), -1]) ⬝ᵥ M2 *ᵥ ![(1 : ℂ), -1]).re :=
        (hP.submatrix idx2).re_dotProduct_nonneg ![(1 : ℂ), -1]
      have hval : star (![(1 : ℂ), -1]) ⬝ᵥ M2 *ᵥ ![(1 : ℂ), -1] =
          -(s (z i) (z i) * (((W i - W j) * (W i - W j)ᴴ) a a)) := by
        simp only [M2, idx2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.star_apply, star_one, star_neg, Matrix.submatrix_apply,
          pickMatrix_apply, Matrix.one_apply_eq, mul_one, hij, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.conjTranspose_sub, Matrix.sub_apply]
        ring
      rwa [hval] at hquad
    let Y : Set X := Set.range z
    let idx : Y → Fin n := fun y ↦ y.property.choose
    have hidx (y : Y) : z (idx y) = y.val := y.property.choose_spec
    let A : Y → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
      fun _ ↦ ContinuousLinearMap.id ℂ _
    let B : Y → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
      fun y ↦ (W (idx y)).toEuclideanLin.toContinuousLinearMap
    have hAB_psd : (Matrix.of fun y₁ y₂ : Y ↦
        s y₁.val y₂.val • (A y₁ ∘L (A y₂).adjoint - B y₁ ∘L (B y₂).adjoint)).PosSemidef := by
      have hmat :
          (matrixMultiplierDefect
            (fun y₁ y₂ : Y ↦ s y₁.val y₂.val) (fun y₁ y₂ : Y ↦ s y₁.val y₂.val)
            (fun y : Y ↦ W (idx y))).PosSemidef := by
        have heq :
            matrixMultiplierDefect
                (fun y₁ y₂ : Y ↦ s y₁.val y₂.val) (fun y₁ y₂ : Y ↦ s y₁.val y₂.val)
                (fun y : Y ↦ W (idx y)) =
              (pickMatrix s s z W).submatrix (fun p : Y × Fin N ↦ (idx p.1, p.2))
                (fun p : Y × Fin N ↦ (idx p.1, p.2)) := by ext ⟨y₁, a⟩ ⟨y₂, b⟩; simp [hidx]
        exact heq ▸ hP.submatrix _
      have hop := (posSemidef_matrixMultiplierDefect_iff
        (fun y₁ y₂ : Y ↦ s y₁.val y₂.val) (fun y₁ y₂ : Y ↦ s y₁.val y₂.val)
        (fun y : Y ↦ W (idx y))).mp hmat
      have heq_op : (Matrix.of fun y₁ y₂ : Y ↦
            s y₁.val y₂.val • (A y₁ ∘L (A y₂).adjoint - B y₁ ∘L (B y₂).adjoint)) =
          multiplierDefectKernel (fun y₁ y₂ : Y ↦ s y₁.val y₂.val) (fun y₁ y₂ : Y ↦ s y₁.val y₂.val)
            (fun y : Y ↦ (W (idx y)).toEuclideanLin.toContinuousLinearMap) := by
        ext y₁ y₂ v; simp [A, B, smul_sub, ContinuousLinearMap.adjoint_id]
      exact heq_op ▸ hop
    obtain ⟨Φop, hΦop_psd, hΦop_int⟩ :=
      exists_contractive_multiplier_leech_of_inv_one_sub hb hδ hs_rep Y A B hAB_psd
    let Φ : X → Matrix (Fin N) (Fin N) ℂ := fun x ↦ Matrix.toEuclideanLin.symm (Φop x).toLinearMap
    have hΦ_eq (x : X) : (Φ x).toEuclideanLin.toContinuousLinearMap = Φop x :=
      ContinuousLinearMap.ext fun v ↦ by
        change Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm (Φop x).toLinearMap) v = Φop x v
        simp
    refine ⟨Φ, ?_, fun i ↦ ?_⟩
    · rw [posSemidef_matrixMultiplierDefect_iff]; simpa only [hΦ_eq] using hΦop_psd
    · let y : Y := ⟨z i, ⟨i, rfl⟩⟩
      have h1 : Φop (z i) = B y := by simpa [A, y] using hΦop_int y
      have h2 : Φ (z i) = W (idx y) := Matrix.toEuclideanLin.injective <| LinearMap.ext fun v ↦
        congrArg (fun T : _ →L[ℂ] _ ↦ T v) ((hΦ_eq (z i)).trans h1)
      exact h2.trans (hW_eq (idx y) i (hidx y))
  tfae_finish

/-- **Generalized Leech's theorem for any irreducible complete Pick kernel**: if `s : X → X → ℂ` is
an irreducible complete Pick kernel with nonvanishing diagonal and
`s z w • (A z ∘L (A w)† - B z ∘L (B w)†)` is positive semidefinite on `Y`, then there exists a
contractive multiplier `Φ : X → (F →L[ℂ] E)` satisfying `A z ∘L Φ z.1 = B z` for all `z : Y`. -/
theorem leech_of_isIrreducible_isCompletePickKernel {X E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {s : X → X → ℂ} (hs_cp : IsCompletePickKernel s) (hs_diag : ∀ x, s x x ≠ 0)
    (hirr : IsIrreducibleKernel s) (Y : Set X) (A : Y → (E →L[ℂ] G)) (B : Y → (F →L[ℂ] G))
    (hAB : (Matrix.of fun z w : Y ↦
      s z.val w.val • (A z ∘L (A w).adjoint - B z ∘L (B w).adjoint)).PosSemidef) :
    ∃ Φ : X → (F →L[ℂ] E),
      (multiplierDefectKernel s s Φ).PosSemidef ∧ ∀ z : Y, A z ∘L Φ z.val = B z := by
  obtain ⟨K, _, _, _, δ, b, hδ, hb, hs_rep⟩ :=
    ((isCompletePickKernel_irreducible_tfae hs_cp.posSemidef hs_diag hirr).out 1 3).mp hs_cp
  exact exists_contractive_multiplier_leech_of_inv_one_sub hb hδ hs_rep Y A B hAB

end LeechAndAglerMcCarthy

/-! ### 3. Invariant-Subspace Kernel Division -/

section InvariantSubspaceFactor

private lemma exists_coord_embedding_of_orthonormal {X H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ℓ : X → X → ℂ} (hℓ : Matrix.PosSemidef ℓ) (hH : RKHS.kernel H = scalarOpKernel ℓ ℂ)
    [Fact (scalarOpKernel ℓ K).PosSemidef] (u : K) (hu : ‖u‖ = 1) :
    ∃ J : H →L[ℂ] OfKernel (scalarOpKernel ℓ K),
      (∀ (h : H) (x : X), J h x = h x • u) ∧
      (∀ (w : X), J (kerFun H w 1) = kerFun (OfKernel (scalarOpKernel ℓ K)) w u) := by
  let v_op : X → (ℂ →L[ℂ] K) :=
    fun _ ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) u
  have hv_adj (x : X) (w : K) : (v_op x).adjoint w = ⟪u, w⟫_ℂ := by
    have h := ContinuousLinearMap.adjoint_inner_right (v_op x) (1 : ℂ) w
    simp only [v_op, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
      RCLike.inner_apply, map_one, mul_one] at h; exact h
  have hdef : (multiplierDefectKernel ℓ ℓ v_op).PosSemidef := by
    have heq : multiplierDefectKernel ℓ ℓ v_op =
        Matrix.of fun z w ↦
          ℓ z w • (ContinuousLinearMap.id ℂ K - InnerProductSpace.rankOne ℂ u u) := by
      ext z w y
      simp only [multiplierDefectKernel_apply, Matrix.of_apply, smul_apply, sub_apply,
        ContinuousLinearMap.id_apply, InnerProductSpace.rankOne_apply, smul_sub]
      congr 2; change (v_op w).adjoint y • u = ⟪u, y⟫_ℂ • u; rw [hv_adj w y]
    have hP : (Matrix.of fun _ _ : X ↦
        ContinuousLinearMap.id ℂ K - InnerProductSpace.rankOne ℂ u u).PosSemidef := by
      rw [posSemidef_iff_re_sum_kernel']; refine ⟨?_, fun vv ↦ ?_⟩
      · ext z w
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply,
          ContinuousLinearMap.star_eq_adjoint, map_sub, ContinuousLinearMap.adjoint_id,
          InnerProductSpace.adjoint_rankOne]
      · set ξ : K := vv.sum fun _ y ↦ y
        have hsum :
            (vv.sum fun w y ↦ vv.sum fun z y' ↦
                ⟪(Matrix.of fun _ _ : X ↦
                  ContinuousLinearMap.id ℂ K - InnerProductSpace.rankOne ℂ u u) z w y, y'⟫_ℂ) =
              ⟪ξ, ξ⟫_ℂ - ⟪u, ξ⟫_ℂ * conj ⟪u, ξ⟫_ℂ := by
          have hid :
              (vv.sum fun w y ↦ vv.sum fun z y' ↦ ⟪y, y'⟫_ℂ) = ⟪ξ, ξ⟫_ℂ := by
            simp only [ξ, Finsupp.sum, sum_inner, inner_sum]
            exact Finset.sum_comm
          have hrank :
              (vv.sum fun w y ↦ vv.sum fun z y' ↦ ⟪(InnerProductSpace.rankOne ℂ u u) y, y'⟫_ℂ) =
                ⟪u, ξ⟫_ℂ * conj ⟪u, ξ⟫_ℂ := by
            have h1 :
                (vv.sum fun w y ↦ vv.sum fun z y' ↦ ⟪(InnerProductSpace.rankOne ℂ u u) y, y'⟫_ℂ) =
                  (vv.sum fun w y ↦ ⟪u, y⟫_ℂ) * (vv.sum fun z y' ↦ ⟪y', u⟫_ℂ) := by
              simp only [Finsupp.sum, InnerProductSpace.rankOne_apply, inner_smul_left,
                Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun z _ ↦ by
                rw [inner_conj_symm (vv w) u, mul_comm]
            have h2 : (vv.sum fun w y ↦ ⟪u, y⟫_ℂ) = ⟪u, ξ⟫_ℂ := by
              simp only [ξ, Finsupp.sum, inner_sum]
            have h3 : (vv.sum fun z y' ↦ ⟪y', u⟫_ℂ) = conj ⟪u, ξ⟫_ℂ := by
              simp only [ξ, Finsupp.sum, sum_inner, inner_conj_symm]
            rw [h1, h2, h3]
          simp only [Matrix.of_apply, sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
            Finsupp.sum, Finset.sum_sub_distrib]
          simpa [Finsupp.sum] using congrArg₂ (· - ·) hid hrank
        rw [hsum, map_sub, inner_self_eq_norm_sq, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          show RCLike.re ((‖⟪u, ξ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ‖⟪u, ξ⟫_ℂ‖ ^ 2 from Complex.ofReal_re _,
          sub_nonneg]
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [hu] using norm_inner_le_norm u ξ) 2
    exact heq ▸ posSemidef_opKernel_hadamard_scalar hℓ hP
  obtain ⟨J, _, hJ_eq⟩ := isContractiveMultiplier_iff.mp <|
    (isContractiveMultiplier_iff_posSemidef (Hk := H) (Hℓ := OfKernel (scalarOpKernel ℓ K))
      hH OfKernel.kernel_ofKernel v_op).mpr hdef
  refine ⟨J, fun h x ↦ by simpa [v_op] using hJ_eq h x, fun w ↦ RKHS.ext fun x ↦ ?_⟩
  rw [hJ_eq, kerFun_apply, kerFun_apply, hH, OfKernel.kernel_ofKernel]; simp [v_op]

/-- **Invariant-subspace kernel division**: let `ℓ, s, g : X → X → ℂ` be positive-semidefinite
kernels with `∀ x, s x x ≠ 0`, `IsIrreducibleKernel s`, `IsCompletePickKernel s`, and
`∀ z w, ℓ z w = s z w * g z w`. If `H` is a complete scalar RKHS with kernel `ℓ` and
`M : Submodule ℂ H` is a closed `Mult(H)`-invariant subspace, then the quotient kernel
`(z, w) ↦ RKHS.kernel M z w 1 / s z w` is positive semidefinite. -/
theorem posSemidef_div_of_isMultInvariant_of_completePickFactor {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ]
    {ℓ s g : X → X → ℂ} (hℓ : Matrix.PosSemidef ℓ) (hg : Matrix.PosSemidef g)
    (hs_diag : ∀ x, s x x ≠ 0) (hirr : IsIrreducibleKernel s) (hs_cp : IsCompletePickKernel s)
    (hfac : ∀ z w, ℓ z w = s z w * g z w)
    (hH : RKHS.kernel H = TauCeti.positiveDefiniteKernelOperator ℓ)
    (M : Submodule ℂ H) [CompleteSpace M]
    (hMinv : ∀ (φ : X → ℂ) (f : H), f ∈ M → ∀ T : H →L[ℂ] H,
      (∀ (h : H) (x : X), T h x = φ x * h x) → T f ∈ M) :
    Matrix.PosSemidef fun z w ↦ RKHS.kernel M z w 1 / s z w := by
  classical
  obtain ⟨K, _, _, _, δ, b, hδ, hb, hs_rep⟩ :=
    ((isCompletePickKernel_irreducible_tfae hs_cp.posSemidef hs_diag hirr).out 1 3).mp hs_cp
  have h1sub_ne (z w : X) : 1 - ⟪b z, b w⟫_ℂ ≠ 0 :=
    TauCeti.one_sub_inner_ne_zero_of_mem_ball ℂ
      ⟨b z, mem_ball_zero_iff.mpr (hb z)⟩ ⟨b w, mem_ball_zero_iff.mpr (hb w)⟩
  let β : X → (K →L[ℂ] ℂ) := fun z ↦ InnerProductSpace.toDual ℂ K (b z)
  have hβ_adj (z : X) : (β z).adjoint (1 : ℂ) = b z :=
    ext_inner_right ℂ fun u ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, RCLike.inner_apply, map_one, mul_one]; rfl
  have hβ_defect : (multiplierDefectKernel ℓ ℓ β).PosSemidef := by
    have heq :
        multiplierDefectKernel ℓ ℓ β =
          TauCeti.positiveDefiniteKernelOperator (rescaleKernel δ g) := by
      ext z w
      rw [multiplierDefectKernel_apply, TauCeti.positiveDefiniteKernelOperator_apply, hβ_adj,
        rescaleKernel_apply]
      change ℓ z w • (1 : ℂ) - ℓ z w • ⟪b z, b w⟫_ℂ = δ z * conj (δ w) * g z w * 1
      simp only [smul_eq_mul, mul_one, hfac z w, hs_rep z w]; field_simp [h1sub_ne z w]
    exact heq ▸ TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_rescaleKernel δ hg)
  let : Fact (scalarOpKernel ℓ K).PosSemidef := ⟨posSemidef_scalarOpKernel hℓ⟩
  let HK := OfKernel (scalarOpKernel ℓ K)
  have hH_scalar : RKHS.kernel H = scalarOpKernel ℓ ℂ :=
    hH.trans (scalarOpKernel_self_eq_positiveDefiniteKernelOperator ℓ).symm
  obtain ⟨Mβ, hMβ_norm, hMβ_eq⟩ := isContractiveMultiplier_iff.mp <|
    (isContractiveMultiplier_iff_posSemidef (Hk := HK) (Hℓ := H)
      OfKernel.kernel_ofKernel hH_scalar β).mpr hβ_defect
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℂ K
  choose J hJ_apply hJ_ker using
    fun i : ι ↦ exists_coord_embedding_of_orthonormal hℓ hH_scalar (e i) (e.orthonormal.1 i)
  have hJ_inner (i j : ι) (h₁ h₂ : H) :
      ⟪J i h₁, J j h₂⟫_ℂ = (if i = j then (1 : ℂ) else 0) * ⟪h₁, h₂⟫_ℂ := by
    have hdense : Dense (Submodule.span ℂ {kerFun H w v | (w : X) (v : ℂ)} : Set H) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr (kerFun_dense H)
    have hlin :
        (J i).adjoint ∘L J j = (if i = j then (1 : ℂ) else 0) • ContinuousLinearMap.id ℂ H := by
      refine ContinuousLinearMap.ext_on hdense ?_
      rintro _ ⟨w, c, rfl⟩
      refine ext_inner_right ℂ fun f ↦ ?_
      have hc : kerFun H w c = c • kerFun H w 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      have hite_conj : conj (if i = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
        split_ifs <;> simp
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hc, map_smul,
        map_smul, hJ_ker j w, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
        inner_smul_left, inner_smul_left, hite_conj, kerFun_inner, hJ_apply, inner_smul_right,
        kerFun_inner, RCLike.inner_apply, map_one, mul_one]
      have hortho : ⟪e j, e i⟫_ℂ = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
        · simp [hij, e.orthonormal.2 (Ne.symm hij)]
      rw [hortho]; ring
    have h := congrArg conj (congrArg (fun T : H →L[ℂ] H ↦ ⟪T h₂, h₁⟫_ℂ) hlin)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, inner_conj_symm, map_mul,
      starRingEnd_self_apply] at h
    exact h
  let T : ι → (H →L[ℂ] H) := fun i ↦ Mβ ∘L J i
  have hT_apply (i : ι) (h : H) (x : X) : T i h x = ⟪b x, e i⟫_ℂ * h x := by
    rw [ContinuousLinearMap.comp_apply, hMβ_eq, hJ_apply]
    change ⟪b x, h x • e i⟫_ℂ = ⟪b x, e i⟫_ℂ * h x; rw [inner_smul_right, mul_comm]
  let TM : ι → (M →L[ℂ] M) := fun i ↦
    ((T i).comp M.subtypeL).codRestrict M fun m ↦
      hMinv (fun x ↦ ⟪b x, e i⟫_ℂ) m.val m.property (T i) (hT_apply i)
  have hTM_adj_ker (i : ι) (z : X) :
      (TM i).adjoint (kerFun M z 1) = conj ⟪b z, e i⟫_ℂ • kerFun M z 1 := by
    refine ext_inner_right ℂ fun m ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, starRingEnd_self_apply,
      kerFun_inner, kerFun_inner]
    change ⟪(1 : ℂ), T i m.val z⟫_ℂ = ⟪b z, e i⟫_ℂ * ⟪(1 : ℂ), m.val z⟫_ℂ
    rw [hT_apply, RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one, mul_one]
  have hBessel (F : Finset ι) (m : M) : ∑ i ∈ F, ‖(TM i).adjoint m‖ ^ 2 ≤ ‖m‖ ^ 2 := by
    let v : HK := ∑ i ∈ F, J i ((TM i).adjoint m).val
    have hv_norm_sq : ‖v‖ ^ 2 = ∑ i ∈ F, ‖(TM i).adjoint m‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
      have h1 :
          (∑ i ∈ F, ⟪J i ((TM i).adjoint m).val, ∑ j ∈ F, J j ((TM j).adjoint m).val⟫_ℂ) =
            ∑ i ∈ F, ∑ j ∈ F, ⟪J i ((TM i).adjoint m).val, J j ((TM j).adjoint m).val⟫_ℂ :=
        Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
      have hdiag :
          (∑ i ∈ F, ∑ j ∈ F, ⟪J i ((TM i).adjoint m).val, J j ((TM j).adjoint m).val⟫_ℂ) =
            ∑ i ∈ F, ⟪(TM i).adjoint m, (TM i).adjoint m⟫_ℂ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin :
            (∑ j ∈ F, ⟪J i ((TM i).adjoint m).val, J j ((TM j).adjoint m).val⟫_ℂ) =
              ⟪((TM i).adjoint m).val, ((TM i).adjoint m).val⟫_ℂ := by
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by
            rw [hJ_inner, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hji), zero_mul])
            (fun hi' ↦ absurd hi hi')]
          rw [hJ_inner, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
        exact hin
      change (∑ i ∈ F, ⟪J i ((TM i).adjoint m).val, v⟫_ℂ).re = _
      rw [show (∑ i ∈ F, ⟪J i ((TM i).adjoint m).val, v⟫_ℂ) =
          ∑ i ∈ F, ⟪J i ((TM i).adjoint m).val, ∑ j ∈ F, J j ((TM j).adjoint m).val⟫_ℂ from rfl,
        h1, hdiag, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hMβv_inner : ⟪Mβ v, m.val⟫_ℂ = ((∑ i ∈ F, ‖(TM i).adjoint m‖ ^ 2 : ℝ) : ℂ) := by
      have hMβv : Mβ v = ∑ i ∈ F, T i ((TM i).adjoint m).val := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ rfl
      rw [hMβv, sum_inner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪TM i ((TM i).adjoint m), m⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      exact (Complex.ofReal_pow _ 2).symm
    have hcs : ∑ i ∈ F, ‖(TM i).adjoint m‖ ^ 2 ≤ ‖Mβ v‖ * ‖m‖ := by
      have h1 : ‖⟪Mβ v, m.val⟫_ℂ‖ ≤ ‖Mβ v‖ * ‖m.val‖ := norm_inner_le_norm _ _
      rw [hMβv_inner, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
      exact h1
    have hMv_le : ‖Mβ v‖ ≤ ‖v‖ := by
      simpa using (Mβ.le_opNorm v).trans (mul_le_mul_of_nonneg_right hMβ_norm (norm_nonneg v))
    have hsq_le : (∑ i ∈ F, ‖(TM i).adjoint m‖ ^ 2) ^ 2 ≤
        (∑ i ∈ F, ‖(TM i).adjoint m‖ ^ 2) * ‖m‖ ^ 2 := by
      calc (∑ i ∈ F, ‖(TM i).adjoint m‖ ^ 2) ^ 2
          ≤ (‖Mβ v‖ * ‖m‖) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcs 2
        _ = ‖Mβ v‖ ^ 2 * ‖m‖ ^ 2 := mul_pow _ _ 2
        _ ≤ ‖v‖ ^ 2 * ‖m‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hMv_le 2) (sq_nonneg _)
        _ = (∑ i ∈ F, ‖(TM i).adjoint m‖ ^ 2) * ‖m‖ ^ 2 := by rw [hv_norm_sq]
    by_cases hsum0 : ∑ i ∈ F, ‖(TM i).adjoint m‖ ^ 2 = 0
    · rw [hsum0]; exact sq_nonneg _
    · have hpos : 0 < ∑ i ∈ F, ‖(TM i).adjoint m‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hsum0)
      nlinarith
  let ℓM : X → X → ℂ := fun z w ↦ RKHS.kernel M z w 1
  have hℓM_pair : Matrix.PosSemidef ℓM ∧ ∀ z w, ⟪kerFun M z 1, kerFun M w 1⟫_ℂ = ℓM z w :=
    TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := M) (fun _ _ ↦ rfl)
  have h1sub_ℓM : Matrix.PosSemidef fun z w ↦ (1 - ⟪b z, b w⟫_ℂ) * ℓM z w := by
    refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun z w ↦ ?_, fun {α} _ v c ↦ ?_⟩
    · simp only [RCLike.star_def, map_mul, map_sub, map_one, inner_conj_symm,
        posSemidef_conj_apply' hℓM_pair.1]
    · set m : M := ∑ j : α, c j • kerFun M (v j) 1
      have hm_sq : ‖m‖ ^ 2 = (∑ j : α, ∑ k : α, star (c j) * ℓM (v j) (v k) * c k).re := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; refine congrArg Complex.re ?_
        simp only [m, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hℓM_pair.2,
          RCLike.star_def, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have hterm_eq (i : ι) :
          ‖(TM i).adjoint m‖ ^ 2 =
            (∑ j : α, ∑ k : α,
              star (c j) * (conj (e.repr (b (v j)) i) * e.repr (b (v k)) i * ℓM (v j) (v k)) *
                c k).re := by
        have hTm : (TM i).adjoint m =
            ∑ j : α, (c j * conj ⟪b (v j), e i⟫_ℂ) • kerFun M (v j) 1 := by
          simp only [m, map_sum, map_smul, hTM_adj_ker, smul_smul]
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hTm]; refine congrArg Complex.re ?_
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hℓM_pair.2,
          RCLike.star_def, map_mul, starRingEnd_self_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hrepr (x : X) : e.repr (b x) i = ⟪e i, b x⟫_ℂ := e.repr_apply_apply (b x) i
        have hrepr_conj (x : X) : conj (e.repr (b x) i) = ⟪b x, e i⟫_ℂ := by
          rw [hrepr x, inner_conj_symm]
        rw [hrepr (v k), hrepr_conj (v j), inner_conj_symm (e i) (b (v k))]
        ring
      have hhasSum :
          HasSum (fun i : ι ↦ ‖(TM i).adjoint m‖ ^ 2)
            (∑ j : α, ∑ k : α, star (c j) * (⟪b (v j), b (v k)⟫_ℂ * ℓM (v j) (v k)) * c k).re := by
        have h1 :
            HasSum
              (fun i : ι ↦ ∑ j : α, ∑ k : α,
                star (c j) * (conj (e.repr (b (v j)) i) * e.repr (b (v k)) i * ℓM (v j) (v k)) *
                  c k)
              (∑ j : α, ∑ k : α, star (c j) * (⟪b (v j), b (v k)⟫_ℂ * ℓM (v j) (v k)) * c k) := by
          refine hasSum_sum fun j _ ↦ hasSum_sum fun k _ ↦ ?_
          have hpair :
              HasSum (fun i : ι ↦ conj (e.repr (b (v j)) i) * e.repr (b (v k)) i)
                ⟪b (v j), b (v k)⟫_ℂ := by
            have h := lp.hasSum_inner (𝕜 := ℂ) (e.repr (b (v j))) (e.repr (b (v k)))
            rw [e.repr.inner_map_map] at h
            exact h.congr_fun fun i ↦ by rw [RCLike.inner_apply, mul_comm]
          exact ((hpair.mul_right (ℓM (v j) (v k))).mul_left (star (c j))).mul_right (c k)
        exact (Complex.reCLM.hasSum h1).congr_fun fun i ↦ by
          rw [Complex.reCLM_apply, ← hterm_eq i]
      have htsum_le :
          (∑ j : α, ∑ k : α, star (c j) * (⟪b (v j), b (v k)⟫_ℂ * ℓM (v j) (v k)) * c k).re ≤
            ‖m‖ ^ 2 := by
        rw [← hhasSum.tsum_eq]
        exact hhasSum.summable.tsum_le_of_sum_le (fun F ↦ hBessel F m)
      have hre_nonneg :
          0 ≤ (∑ j : α, ∑ k : α,
              star (c j) * ((1 - ⟪b (v j), b (v k)⟫_ℂ) * ℓM (v j) (v k)) * c k).re := by
        have hsplit :
            (∑ j : α, ∑ k : α,
                star (c j) * ((1 - ⟪b (v j), b (v k)⟫_ℂ) * ℓM (v j) (v k)) * c k) =
              (∑ j : α, ∑ k : α, star (c j) * ℓM (v j) (v k) * c k) -
                ∑ j : α, ∑ k : α,
                  star (c j) * (⟪b (v j), b (v k)⟫_ℂ * ℓM (v j) (v k)) * c k := by
          simp_rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsplit, Complex.sub_re, ← hm_sq, sub_nonneg]; exact htsum_le
      have him_zero :
          (∑ j : α, ∑ k : α,
              star (c j) * ((1 - ⟪b (v j), b (v k)⟫_ℂ) * ℓM (v j) (v k)) * c k).im = 0 := by
        refine Complex.conj_eq_iff_im.mp ?_
        simp only [map_sum, map_mul, map_sub, map_one, RCLike.star_def, starRingEnd_self_apply,
          inner_conj_symm, posSemidef_conj_apply' hℓM_pair.1]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      exact RCLike.nonneg_iff.mpr ⟨hre_nonneg, him_zero⟩
  have heq_div :
      (fun z w ↦ RKHS.kernel M z w 1 / s z w) =
        rescaleKernel (fun x ↦ (δ x)⁻¹) (fun z w ↦ (1 - ⟪b z, b w⟫_ℂ) * ℓM z w) := by
    ext z w
    simp only [rescaleKernel_apply, hs_rep z w, ℓM, map_inv₀]
    have hne_d2 : conj (δ w) ≠ 0 := by simpa [RCLike.star_def] using star_ne_zero.mpr (hδ w)
    field_simp [hδ z, hne_d2, h1sub_ne z w]
  exact heq_div ▸ posSemidef_rescaleKernel (fun x ↦ (δ x)⁻¹) h1sub_ℓM

end InvariantSubspaceFactor

/-! ### 4. Positive and Negative Witnesses: Szegő and Bergman Kernels -/

section Witnesses

private lemma one_sub_mul_conj_ne_zero_ball (z w : Metric.ball (0 : ℂ) 1) :
    1 - (z : ℂ) * conj (w : ℂ) ≠ 0 := by
  have h := TauCeti.one_sub_inner_ne_zero_of_mem_ball ℂ z w
  have heq : 1 - (z : ℂ) * conj (w : ℂ) = conj (1 - ⟪(z : ℂ), (w : ℂ)⟫_ℂ) := by
    simp only [map_sub, map_one, RCLike.inner_apply', map_mul, starRingEnd_self_apply, mul_comm]
  rw [heq]; simpa [RCLike.star_def] using star_ne_zero.mpr h

private lemma posSemidef_szego_ball :
    Matrix.PosSemidef (fun z w : Metric.ball (0 : ℂ) 1 ↦ (1 - (z : ℂ) * conj (w : ℂ))⁻¹) := by
  have heq : (fun z w : Metric.ball (0 : ℂ) 1 ↦ (1 - (z : ℂ) * conj (w : ℂ))⁻¹) =
      fun z w ↦ conj (TauCeti.druryArvesonKernel ℂ z w) := by
    ext z w
    simp only [TauCeti.druryArvesonKernel_def, map_inv₀, map_sub, map_one, RCLike.inner_apply',
      map_mul, starRingEnd_self_apply, mul_comm]
  exact heq ▸ (TauCeti.posSemidef_druryArvesonKernel ℂ (E := ℂ)).conj

/-- **Positive witness**: the Szegő kernel `(z, w) ↦ (1 - z * conj w)⁻¹` on the open unit disc
`Metric.ball (0 : ℂ) 1` is an irreducible complete Pick kernel. -/
theorem isCompletePickKernel_szego :
    let 𝔻 := Metric.ball (0 : ℂ) 1
    let kS : 𝔻 → 𝔻 → ℂ := fun z w ↦ (1 - (z : ℂ) * conj (w : ℂ))⁻¹
    IsIrreducibleKernel kS ∧ IsCompletePickKernel kS := by
  intro 𝔻 kS
  have hkS_ne (z w : 𝔻) : kS z w ≠ 0 := inv_ne_zero (one_sub_mul_conj_ne_zero_ball z w)
  have hirr : IsIrreducibleKernel kS := isIrreducibleKernel_iff.mpr
    ⟨⟨⟨0, Metric.mem_ball_self zero_lt_one⟩⟩, fun ⟨_, _, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩, _, _, hzero⟩ ↦
      hkS_ne z₁ z₂ (hzero z₁ hz₁ z₂ hz₂)⟩
  refine ⟨hirr, ((isCompletePickKernel_irreducible_tfae posSemidef_szego_ball
    (fun z ↦ hkS_ne z z) hirr).out 3 1).mp ?_⟩
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, fun _ ↦ 1, fun z ↦ conj (z : ℂ),
    fun _ ↦ one_ne_zero,
    fun z ↦ by simpa [RCLike.norm_conj] using mem_ball_zero_iff.mp z.property,
    fun z w ↦ ?_⟩
  simp only [map_one, one_mul, one_div, RCLike.inner_apply', starRingEnd_self_apply]

/-- **Negative witness**: the Bergman kernel `(z, w) ↦ (1 - z * conj w)⁻²` on the open unit disc
`Metric.ball (0 : ℂ) 1` is positive semidefinite and irreducible, yet is *not* a complete Pick
kernel (its zero-vanishing quotient at `0` fails positive semidefiniteness on `{1/2, -1/2}`). -/
theorem not_isCompletePickKernel_bergman :
    let 𝔻 := Metric.ball (0 : ℂ) 1
    let kB : 𝔻 → 𝔻 → ℂ := fun z w ↦ ((1 - (z : ℂ) * conj (w : ℂ)) ^ 2)⁻¹
    Matrix.PosSemidef kB ∧ IsIrreducibleKernel kB ∧ ¬ IsCompletePickKernel kB := by
  intro 𝔻 kB
  have hkB_eq :
      (fun z w : 𝔻 ↦ (1 - (z : ℂ) * conj (w : ℂ))⁻¹) ⊙
        (fun z w : 𝔻 ↦ (1 - (z : ℂ) * conj (w : ℂ))⁻¹) = kB := by
    ext z w
    change (1 - (z : ℂ) * conj (w : ℂ))⁻¹ * (1 - (z : ℂ) * conj (w : ℂ))⁻¹ = kB z w
    simp [kB, sq]
  have hkB_psd : Matrix.PosSemidef kB :=
    hkB_eq ▸ posSemidef_szego_ball.hadamard posSemidef_szego_ball
  have hkB_ne (z w : 𝔻) : kB z w ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (one_sub_mul_conj_ne_zero_ball z w))
  have hirr : IsIrreducibleKernel kB := isIrreducibleKernel_iff.mpr
    ⟨⟨⟨0, Metric.mem_ball_self zero_lt_one⟩⟩, fun ⟨_, _, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩, _, _, hzero⟩ ↦
      hkB_ne z₁ z₂ (hzero z₁ hz₁ z₂ hz₂)⟩
  refine ⟨hkB_psd, hirr, fun hcp ↦ ?_⟩
  let z₀ : 𝔻 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨g, hg_psd, hg_eq⟩ :=
    exists_posSemidef_mul_zeroKernel_of_isCompletePickKernel hcp
      (fun z ↦ hkB_ne z z) (Set.finite_singleton z₀)
  have hg_formula (w v : 𝔻) :
      g w v = 2 * ((w : ℂ) * conj (v : ℂ)) - ((w : ℂ) * conj (v : ℂ)) ^ 2 := by
    have h := hg_eq w v
    rw [zeroKernel_singleton hkB_psd (hkB_ne z₀ z₀), schurKernel_apply] at h
    have h00 : kB z₀ z₀ = 1 := by simp [kB, z₀]
    have hw0 : kB w z₀ = 1 := by simp [kB, z₀]
    have h0v : kB z₀ v = 1 := by simp [kB, z₀]
    rw [h00, hw0, h0v, mul_one, div_one] at h
    have hdiv : g w v = (kB w v - 1) / kB w v :=
      (eq_div_iff (hkB_ne w v)).mpr (by rw [mul_comm, ← h])
    rw [hdiv]; simp only [kB]
    have h1 := one_sub_mul_conj_ne_zero_ball w v
    field_simp [h1]; ring
  let z₁ : 𝔻 := ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  let z₂ : 𝔻 := ⟨(-(1 / 2) : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  let G2 : Matrix (Fin 2) (Fin 2) ℂ := (Matrix.of g).submatrix ![z₁, z₂] ![z₁, z₂]
  have hnonneg : 0 ≤ (star (![(1 : ℂ), 1]) ⬝ᵥ G2 *ᵥ ![(1 : ℂ), 1]).re :=
    (hg_psd.submatrix ![z₁, z₂]).re_dotProduct_nonneg ![(1 : ℂ), 1]
  have hval : (star (![(1 : ℂ), 1]) ⬝ᵥ G2 *ᵥ ![(1 : ℂ), 1]).re = -(1 / 4 : ℝ) := by
    have hsum : star (![(1 : ℂ), 1]) ⬝ᵥ G2 *ᵥ ![(1 : ℂ), 1] = -(1 / 4 : ℂ) := by
      simp only [G2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.star_apply, star_one, one_mul, mul_one, Matrix.submatrix_apply,
        Matrix.of_apply, hg_formula, z₁, z₂, map_neg, map_div₀, map_one, map_ofNat]
      norm_num
    rw [hsum]; norm_num
  linarith

end Witnesses

end RKHS
