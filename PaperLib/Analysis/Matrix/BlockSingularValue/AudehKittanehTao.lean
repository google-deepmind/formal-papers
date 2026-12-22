module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.Normed.Lp.ProdLp

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import TauCeti.Analysis.InnerProductSpace.BlockSum
import TauCeti.Analysis.InnerProductSpace.FanDominance

/-!
# The Audeh–Kittaneh and Tao Block Singular Value Inequalities

This module formalizes the `J`-conjugation approach to singular-value inequalities for positive
`2 × 2` block operators and positive semidefinite block matrices, establishing the Audeh–Kittaneh
block inequality, the Hermitian sandwich corollary, and Tao's sharper block inequality along with
its Ky Fan sum and unitarily invariant seminorm consequences.

Given a positive `2 × 2` block operator `M = [[A, C†], [C, B]]` on `WithLp 2 (E × F)`,
conjugating by the involutive unitary `J = diag(1, -1)` yields `J M J = [[A, -C†], [-C, B]] ≥ 0`,
which exposes the Loewner inequalities
`-(A ⊕ B) ≤ H(C) ≤ A ⊕ B` and `2 H(C) ≤ M ≤ 2 (A ⊕ B)` for the Hermitian dilation
`H(C) = [[0, C†], [C, 0]]`. Combining these with Weyl's eigenvalue monotonicity theorem and the
exact spectral identification of `H(C)` yields:
- **Audeh–Kittaneh**: `σⱼ(C) ≤ σⱼ(A ⊕ B)` for all `j : ℕ`;
- **Tao**: `2 σⱼ(C) ≤ σⱼ(M) ≤ 2 σⱼ(A ⊕ B)` for all `j : ℕ`;
- **Hermitian sandwich**: if `X` is self-adjoint and `-Y ≤ X ≤ Y`, then `0 ≤ Y` and
  `σⱼ(X) ≤ σ_{⌊j/2⌋}(Y)` for all `j : ℕ`;
- **Unitarily invariant seminorms**: `2 N (blockOp 0 0 C 0) ≤ N M`, and analogously for matrices
  `fromBlocks 0 0 C 0` and `fromBlocks 0 Cᴴ 0 0`.

Explicit low-dimensional witnesses over any `RCLike` field—a `2 × 2` Hermitian sandwich witness
and a `2 × 2` block (`4 × 4`) witness—certify sharpness of the index halving in the Hermitian
sandwich inequality and strict separation `2 σⱼ(C) < σⱼ(M) < 2 σⱼ(A ⊕ B)` in Tao's refinement of
Audeh–Kittaneh.

## Main declarations

- **Linear-map singular-value and Hermitian-dilation spectral helpers (`PaperLib.LinearMap`)**:
  `PaperLib.LinearMap.singularValues_prodMap_withLpMap_zero_right`,
  `PaperLib.LinearMap.singularValues_prodMap_withLpMap_zero_left`,
  `PaperLib.LinearMap.singularValues_hermitianDilation`,
  `PaperLib.LinearMap.eigenvalues_hermitianDilation_of_lt`.
- **Operator-level `J`-conjugation, Audeh–Kittaneh, Hermitian sandwich, and Tao
  (`PaperLib.ContinuousLinearMap`, `PaperLib.UnitarilyInvariantSeminorm`)**:
  `PaperLib.ContinuousLinearMap.neg_prodMap_le_hermitianDilation_and_le_of_blockOp_nonneg`,
  `PaperLib.ContinuousLinearMap.singularValues_le_prodMap_of_blockOp_nonneg`,
  `PaperLib.ContinuousLinearMap.two_mul_singularValues_le_blockOp_of_nonneg`,
  `PaperLib.ContinuousLinearMap.singularValues_blockOp_le_two_mul_prodMap_of_nonneg`,
  `PaperLib.ContinuousLinearMap.singularValues_le_div_two_of_neg_le_and_le`,
  `PaperLib.ContinuousLinearMap.two_mul_kyFanSum_le_blockOp_of_nonneg`,
  `PaperLib.UnitarilyInvariantSeminorm.two_mul_map_blockOffDiag_le_blockOp`.
- **Block matrix inequalities and sharpness/refinement witnesses (`PaperLib.Matrix`,
  `PaperLib.UnitarilyInvariantSeminorm`)**:
  `PaperLib.Matrix.PosSemidef.singularValues_toEuclideanLin_le_fromBlocks_diag`,
  `PaperLib.Matrix.PosSemidef.two_mul_singularValues_toEuclideanLin_le_fromBlocks`,
  `PaperLib.Matrix.PosSemidef.singularValues_toEuclideanLin_fromBlocks_le_two_mul_diag`,
  `PaperLib.Matrix.IsHermitian.singularValues_toEuclideanLin_le_div_two_of_neg_le_and_le`,
  `PaperLib.Matrix.PosSemidef.two_mul_kyFanSum_toEuclideanLin_le_fromBlocks`,
  `PaperLib.UnitarilyInvariantSeminorm.two_mul_map_fromBlocks_zero_le_fromBlocks`,
  `PaperLib.UnitarilyInvariantSeminorm.two_mul_map_fromBlocks_conjTranspose_zero_le_fromBlocks`,
  `PaperLib.Matrix.exists_hermitian_sandwich_singularValues_one_lt`,
  `PaperLib.Matrix.exists_posSemidef_fromBlocks_strict_tao_refinement`.

## References

- W. Audeh and F. Kittaneh, *Singular value inequalities for compact operators*, Linear Algebra
  and its Applications **437** (2012), no. 10, 2516–2522.
- Y. Tao, *More results on singular value inequalities of matrices*, Linear Algebra and its
  Applications **416** (2006), no. 2–3, 724–729.
- R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics, vol. 169, Springer, New York, 1997.
- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press,
  Cambridge, 1991.
* Mohammad Sababheh, Hamid Reza Moradi, *New Orders Among Hilbert Space Operators*,
  arXiv:2212.06382 (2022) (source licensed under CC BY 4.0).
-/

public section

open Module
open scoped InnerProduct InnerProductSpace ComplexOrder Matrix MatrixOrder

namespace PaperLib

/-! ### Part A: Variational & Block-Sum Singular Value Helpers -/

namespace LinearMap

open _root_.LinearMap

section VariationalHelpers

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

omit [FiniteDimensional 𝕜 E] in
private lemma re_inner_le_of_le {T₁ T₂ : E →ₗ[𝕜] E} (h : T₁ ≤ T₂) (x : E) :
    RCLike.re ⟪T₁ x, x⟫_𝕜 ≤ RCLike.re ⟪T₂ x, x⟫_𝕜 := by
  have hx := (le_def.mp h).re_inner_nonneg_left x
  rw [LinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg] at hx
  exact hx

private lemma IsSymmetric.eigenvalues_two_smul {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank 𝕜 E = n) (k : Fin n) :
    (hT.add hT).eigenvalues hn k = 2 * hT.eigenvalues hn k := by
  let w := hT.eigenvectorBasis hn
  have hμ : Antitone (fun i : Fin n ↦ 2 * hT.eigenvalues hn i) := fun i₁ i₂ hi ↦
    mul_le_mul_of_nonneg_left (hT.eigenvalues_antitone hn hi) (by norm_num)
  have hw : ∀ i : Fin n, (T + T) (w.toBasis i) =
      ((2 * hT.eigenvalues hn i : ℝ) : 𝕜) • w.toBasis i := by
    intro i
    rw [OrthonormalBasis.coe_toBasis, LinearMap.add_apply, hT.apply_eigenvectorBasis hn i,
      ← two_smul 𝕜, smul_smul]
    congr 1
    push_cast
    ring
  exact congrArg (fun f ↦ f k) ((hT.add hT).eigenvalues_eq_of_eigenbasis hn w.toBasis hμ hw)

variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

private lemma singularValues_prodMap_withLpMap_zero_right_aux
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [FiniteDimensional 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [FiniteDimensional 𝕜 E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
    (A : E₁ →ₗ[𝕜] F₁) :
    ((A.prodMap (0 : E₂ →ₗ[𝕜] F₂)).withLpMap 2).singularValues = A.singularValues := by
  refine Finsupp.eq_of_antitone_of_ncard_eq (singularValues_antitone _)
    (singularValues_antitone _) fun s hs ↦ ?_
  rw [ncard_ofPred_singularValues_prodMap_withLpMap A (0 : E₂ →ₗ[𝕜] F₂)]
  have h0 : {i | (0 : E₂ →ₗ[𝕜] F₂).singularValues i = s} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi ↦ by
      simp only [Set.mem_ofPred_eq, singularValues_zero, zero_apply] at hi
      exact hs.ne hi
  rw [h0, Set.ncard_empty, add_zero]

/-- Padding a linear map by zero on the right in an `L²` direct sum preserves all singular
values. -/
theorem singularValues_prodMap_withLpMap_zero_right
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [FiniteDimensional 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [FiniteDimensional 𝕜 E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
    (A : E₁ →ₗ[𝕜] F₁) (j : ℕ) :
    ((A.prodMap (0 : E₂ →ₗ[𝕜] F₂)).withLpMap 2).singularValues j = A.singularValues j :=
  congrArg (fun σ : ℕ →₀ ℝ ↦ σ j) (singularValues_prodMap_withLpMap_zero_right_aux A)

/-- Padding a linear map by zero on the left in an `L²` direct sum preserves all singular
values. -/
theorem singularValues_prodMap_withLpMap_zero_left
    {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [FiniteDimensional 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [FiniteDimensional 𝕜 E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
    (B : E₂ →ₗ[𝕜] F₂) (j : ℕ) :
    (((0 : E₁ →ₗ[𝕜] F₁).prodMap B).withLpMap 2).singularValues j = B.singularValues j := by
  have heq : (((0 : E₁ →ₗ[𝕜] F₁).prodMap B).withLpMap 2).singularValues = B.singularValues := by
    refine Finsupp.eq_of_antitone_of_ncard_eq (singularValues_antitone _)
      (singularValues_antitone _) fun s hs ↦ ?_
    rw [ncard_ofPred_singularValues_prodMap_withLpMap (0 : E₁ →ₗ[𝕜] F₁) B]
    have h0 : {i | (0 : E₁ →ₗ[𝕜] F₁).singularValues i = s} = ∅ :=
      Set.eq_empty_of_forall_notMem fun i hi ↦ by
        simp only [Set.mem_ofPred_eq, singularValues_zero, zero_apply] at hi
        exact hs.ne hi
    rw [h0, Set.ncard_empty, zero_add]
  exact congrArg (fun σ : ℕ →₀ ℝ ↦ σ j) heq

/-- Every singular value of the Hermitian dilation `C.hermitianDilation` repeats each singular
value of `C` twice: `σₖ(H(C)) = σ_{⌊k/2⌋}(C)` for all `k : ℕ`. -/
theorem singularValues_hermitianDilation (C : E →ₗ[𝕜] F) (k : ℕ) :
    C.hermitianDilation.singularValues k = C.singularValues (k / 2) := by
  let d : ℕ →₀ ℝ :=
    Finsupp.ofSupportFinite (fun i ↦ C.singularValues (i / 2))
      ((Set.finite_Iio (2 * Module.finrank 𝕜 E)).subset fun i hi ↦ Set.mem_Iio.mpr <| by
        by_contra h
        exact hi (C.singularValues_of_finrank_le (by omega)))
  have hd (i : ℕ) : d i = C.singularValues (i / 2) := congrFun Finsupp.ofSupportFinite_coe i
  suffices C.hermitianDilation.singularValues = d by rw [this, hd]
  refine Finsupp.eq_of_antitone_of_ncard_eq (singularValues_antitone _)
    (fun i j hij ↦ by simpa only [hd] using C.singularValues_antitone (Nat.div_le_div_right hij))
    fun s hs ↦ ?_
  have hpos : IsUnit ((s ^ 2 : ℝ) : 𝕜) :=
    IsUnit.mk0 _ (by simpa [RCLike.ofReal_eq_zero] using (sq_pos_of_pos hs).ne')
  rw [ncard_ofPred_singularValues_eq _ hs, adjoint_hermitianDilation,
    hermitianDilation_comp_self, finrank_eigenspace_prodMap_withLpMap,
    Module.End.finrank_eigenspace_comp_comm C.adjoint C hpos, ← mul_two,
    ← ncard_ofPred_singularValues_eq C hs, ← Set.ncard_preimage_div]
  simp only [hd, Set.preimage_ofPred_eq]

private lemma finrank_withLp_prod :
    Module.finrank 𝕜 (WithLp 2 (E × F)) = Module.finrank 𝕜 E + Module.finrank 𝕜 F :=
  (WithLp.linearEquiv 2 𝕜 (E × F)).finrank_eq.trans (Module.finrank_prod)

/-- For `j < min (dim E) (dim F)`, the `j`-th sorted eigenvalue of the Hermitian dilation
`C.hermitianDilation` equals the `j`-th singular value of `C`. -/
theorem eigenvalues_hermitianDilation_of_lt (C : E →ₗ[𝕜] F) {j : ℕ}
    (hj : j < min (Module.finrank 𝕜 E) (Module.finrank 𝕜 F))
    (hjd : j < Module.finrank 𝕜 (WithLp 2 (E × F))) :
    C.isSymmetric_hermitianDilation.eigenvalues rfl ⟨j, hjd⟩ = C.singularValues j := by
  classical
  let p := Module.finrank 𝕜 E
  let q := Module.finrank 𝕜 F
  let r := min p q
  let N := Module.finrank 𝕜 (WithLp 2 (E × F))
  have hN : N = p + q := finrank_withLp_prod
  have hrp : r ≤ p := min_le_left p q
  have hrq : r ≤ q := min_le_right p q
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hjd
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  obtain ⟨v₀, w₀, hv₀, hw₀, hC⟩ := C.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  -- Extend `(v₀)` and `(w₀)` to orthonormal bases `v` of `E` and `w` of `F`.
  let sE : Set (Fin p) := {i | (i : ℕ) < r}
  let vExt : Fin p → E := fun i ↦ if hi : (i : ℕ) < r then v₀ ⟨i, hi⟩ else 0
  have hvExt_orth : Orthonormal 𝕜 (sE.domRestrict vExt) := by
    let f : sE → Fin r := fun i ↦ ⟨i.val.val, i.property⟩
    have hf : Function.Injective f := fun a b h ↦
      Subtype.ext (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
    have hEq : sE.domRestrict vExt = v₀ ∘ f := by
      funext i
      dsimp only [Set.domRestrict_apply, vExt, Function.comp_apply, f]
      split_ifs with h
      · rfl
      · exact (h i.property).elim
    rw [hEq]
    exact hv₀.comp f hf
  obtain ⟨v, hv⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [p]) hvExt_orth
  have hv_lt (i : Fin p) (hi : (i : ℕ) < r) : v i = v₀ ⟨i, hi⟩ := by
    rw [hv i hi]
    simp only [vExt, hi, ↓reduceDIte]
  let sF : Set (Fin q) := {i | (i : ℕ) < r}
  let wExt : Fin q → F := fun i ↦ if hi : (i : ℕ) < r then w₀ ⟨i, hi⟩ else 0
  have hwExt_orth : Orthonormal 𝕜 (sF.domRestrict wExt) := by
    let f : sF → Fin r := fun i ↦ ⟨i.val.val, i.property⟩
    have hf : Function.Injective f := fun a b h ↦
      Subtype.ext (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
    have hEq : sF.domRestrict wExt = w₀ ∘ f := by
      funext i
      dsimp only [Set.domRestrict_apply, wExt, Function.comp_apply, f]
      split_ifs with h
      · rfl
      · exact (h i.property).elim
    rw [hEq]
    exact hw₀.comp f hf
  obtain ⟨w, hw⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [q]) hwExt_orth
  have hw_lt (i : Fin q) (hi : (i : ℕ) < r) : w i = w₀ ⟨i, hi⟩ := by
    rw [hw i hi]
    simp only [wExt, hi, ↓reduceDIte]
  -- Compute `C (v i)` and `C.adjoint (w i)`.
  have hv₀_ite := orthonormal_iff_ite.mp hv₀
  have hw₀_ite := orthonormal_iff_ite.mp hw₀
  have hv_ite := orthonormal_iff_ite.mp v.orthonormal
  have hw_ite := orthonormal_iff_ite.mp w.orthonormal
  have hCv (i : Fin p) :
      C (v i) = if hi : (i : ℕ) < r then
        ((C.singularValues i : ℝ) : 𝕜) • w ⟨i, hi.trans_le hrq⟩ else 0 := by
    conv_lhs => rw [hC]
    simp only [coe_sum, coe_smul, ContinuousLinearMap.coe_coe, Finset.sum_apply, Pi.smul_apply,
      InnerProductSpace.rankOne_apply]
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · rw [hv_lt i hi, hv₀_ite ⟨i, hi⟩ ⟨i, hi⟩, hw_lt ⟨i, hi.trans_le hrq⟩ hi]
        simp
      · intro k _ hk
        rw [hv_lt i hi, hv₀_ite k ⟨i, hi⟩]
        simp [hk]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : (⟨k, k.isLt.trans_le hrp⟩ : Fin p) ≠ i := fun hEq ↦
        hi ((congrArg Fin.val hEq) ▸ k.isLt)
      have hvv : ⟪v₀ k, v i⟫_𝕜 = 0 := by
        rw [← hv_lt ⟨k, k.isLt.trans_le hrp⟩ k.isLt, hv_ite]
        simp [hne]
      rw [hvv, zero_smul, smul_zero]
  have hCadj_eq : C.adjoint = ∑ k : Fin r,
      ((C.singularValues k : ℝ) : 𝕜) •
        (InnerProductSpace.rankOne 𝕜 (v₀ k) (w₀ k)).toLinearMap := by
    refine LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ ?_
    rw [adjoint_inner_right]
    conv_lhs => rw [hC]
    simp only [coe_sum, coe_smul, ContinuousLinearMap.coe_coe, Finset.sum_apply, Pi.smul_apply,
      InnerProductSpace.rankOne_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← inner_conj_symm x (v₀ k)]
    ring
  have hCadjw (i : Fin q) :
      C.adjoint (w i) = if hi : (i : ℕ) < r then
        ((C.singularValues i : ℝ) : 𝕜) • v ⟨i, hi.trans_le hrp⟩ else 0 := by
    rw [hCadj_eq]
    simp only [coe_sum, coe_smul, ContinuousLinearMap.coe_coe, Finset.sum_apply, Pi.smul_apply,
      InnerProductSpace.rankOne_apply]
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · rw [hw_lt i hi, hw₀_ite ⟨i, hi⟩ ⟨i, hi⟩, hv_lt ⟨i, hi.trans_le hrp⟩ hi]
        simp
      · intro k _ hk
        rw [hw_lt i hi, hw₀_ite k ⟨i, hi⟩]
        simp [hk]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : (⟨k, k.isLt.trans_le hrq⟩ : Fin q) ≠ i := fun hEq ↦
        hi ((congrArg Fin.val hEq) ▸ k.isLt)
      have hww : ⟪w₀ k, w i⟫_𝕜 = 0 := by
        rw [← hw_lt ⟨k, k.isLt.trans_le hrq⟩ k.isLt, hw_ite]
        simp [hne]
      rw [hww, zero_smul, smul_zero]
  -- Assemble the orthonormal eigenbasis of `C.hermitianDilation` via `Sum` index.
  let ι := (Fin r ⊕ (Fin (p - r) ⊕ Fin (q - r))) ⊕ Fin r
  let inv2 : 𝕜 := (((√2 : ℝ)⁻¹ : ℝ) : 𝕜)
  have hinv2_mul : star inv2 * inv2 = ((2⁻¹ : ℝ) : 𝕜) := by
    have hconj : star inv2 = inv2 := by
      rw [RCLike.star_def]
      exact RCLike.conj_ofReal ((√2 : ℝ)⁻¹)
    rw [hconj]
    simp only [inv2, ← RCLike.ofReal_mul]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hinv2_two : inv2 * ((starRingEnd 𝕜) inv2 * (1 + 1)) = 1 := by
    have h1 : (starRingEnd 𝕜) inv2 * inv2 = ((2⁻¹ : ℝ) : 𝕜) := by
      simpa [RCLike.star_def] using hinv2_mul
    calc inv2 * ((starRingEnd 𝕜) inv2 * (1 + 1))
        = ((starRingEnd 𝕜) inv2 * inv2) * 2 := by ring
      _ = ((2⁻¹ : ℝ) : 𝕜) * ((2 : ℝ) : 𝕜) := by rw [h1]; norm_cast
      _ = 1 := by norm_cast; norm_num
  let bSum : ι → WithLp 2 (E × F) := fun x ↦
    match x with
    | .inl (.inl i) =>
        inv2 • WithLp.toLp 2 (v ⟨i, i.isLt.trans_le hrp⟩, w ⟨i, i.isLt.trans_le hrq⟩)
    | .inl (.inr (.inl a)) =>
        WithLp.toLp 2 (v ⟨r + a, by omega⟩, 0)
    | .inl (.inr (.inr b)) =>
        WithLp.toLp 2 (0, w ⟨r + b, by omega⟩)
    | .inr i =>
        inv2 • WithLp.toLp 2
          (v ⟨i.rev, i.rev.isLt.trans_le hrp⟩, -w ⟨i.rev, i.rev.isLt.trans_le hrq⟩)
  have hbSum_orth : Orthonormal 𝕜 bSum := by
    rw [orthonormal_iff_ite]
    intro x y
    rcases x with (i | (a | b)) | i <;> rcases y with (i' | (a' | b')) | i'
    · simp only [bSum, inner_smul_left, inner_smul_right, WithLp.prod_inner_apply,
        hv_ite, hw_ite, Fin.mk.injEq]
      by_cases hii' : i = i'
      · subst hii'
        simp only [↓reduceIte]
        exact hinv2_two
      · have hval : (i : ℕ) ≠ (i' : ℕ) := fun h ↦ hii' (Fin.ext h)
        have hsum : (Sum.inl (Sum.inl i) : ι) ≠ Sum.inl (Sum.inl i') := fun h ↦
          hii' (Sum.inl.inj (Sum.inl.inj h))
        simp only [hval, hsum, ↓reduceIte]
        ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp only [bSum, inner_smul_left, WithLp.prod_inner_apply, inner_zero_right, add_zero,
        hv_ite, Fin.mk.injEq]
      split_ifs with h1
      · omega
      · ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp only [bSum, inner_smul_left, WithLp.prod_inner_apply, inner_zero_right, zero_add,
        hw_ite, Fin.mk.injEq]
      split_ifs with h1
      · omega
      · ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp only [bSum, inner_smul_left, inner_smul_right, WithLp.prod_inner_apply,
        inner_neg_right, hv_ite, hw_ite, Fin.mk.injEq]
      split_ifs with h1 <;> ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp only [bSum, inner_smul_right, WithLp.prod_inner_apply, inner_zero_left, add_zero,
        hv_ite, Fin.mk.injEq]
      split_ifs with h1
      · omega
      · ring
    · simp only [bSum, WithLp.prod_inner_apply, inner_zero_left, add_zero, hv_ite,
        Fin.mk.injEq, Nat.add_left_cancel_iff]
      by_cases ha : a = a'
      · subst ha; simp
      · have hval : (a : ℕ) ≠ (a' : ℕ) := fun h ↦ ha (Fin.ext h)
        have hsum : (Sum.inl (Sum.inr (Sum.inl a)) : ι) ≠ Sum.inl (Sum.inr (Sum.inl a')) :=
          fun h ↦ ha (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))
        simp only [hval, hsum, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp only [bSum, WithLp.prod_inner_apply, inner_zero_left, inner_zero_right, add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp only [bSum, inner_smul_right, WithLp.prod_inner_apply, inner_zero_left, add_zero,
        hv_ite, Fin.mk.injEq]
      split_ifs with h1
      · omega
      · ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp only [bSum, inner_smul_right, WithLp.prod_inner_apply, inner_zero_left, zero_add,
        hw_ite, Fin.mk.injEq]
      split_ifs with h1
      · omega
      · ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp only [bSum, WithLp.prod_inner_apply, inner_zero_left, inner_zero_right, add_zero]
    · simp only [bSum, WithLp.prod_inner_apply, inner_zero_left, zero_add, hw_ite,
        Fin.mk.injEq, Nat.add_left_cancel_iff]
      by_cases hb : b = b'
      · subst hb; simp
      · have hval : (b : ℕ) ≠ (b' : ℕ) := fun h ↦ hb (Fin.ext h)
        have hsum : (Sum.inl (Sum.inr (Sum.inr b)) : ι) ≠ Sum.inl (Sum.inr (Sum.inr b')) :=
          fun h ↦ hb (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h)))
        simp only [hval, hsum, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp only [bSum, inner_smul_right, WithLp.prod_inner_apply, inner_zero_left, zero_add,
        inner_neg_right, hw_ite, Fin.mk.injEq]
      split_ifs with h1
      · omega
      · ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp only [bSum, inner_smul_left, inner_smul_right, WithLp.prod_inner_apply,
        inner_neg_left, hv_ite, hw_ite, Fin.mk.injEq]
      split_ifs with h1 <;> ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp only [bSum, inner_smul_left, WithLp.prod_inner_apply, inner_zero_right, add_zero,
        hv_ite, Fin.mk.injEq]
      split_ifs with h1
      · omega
      · ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp only [bSum, inner_smul_left, WithLp.prod_inner_apply, inner_zero_right, zero_add,
        inner_neg_left, hw_ite, Fin.mk.injEq]
      split_ifs with h1
      · omega
      · ring
    · simp only [bSum, inner_smul_left, inner_smul_right, WithLp.prod_inner_apply,
        inner_neg_left, inner_neg_right, neg_neg, hv_ite, hw_ite, Fin.mk.injEq]
      by_cases hii' : i = i'
      · subst hii'
        simp only [↓reduceIte]
        exact hinv2_two
      · have hval : (i.rev : ℕ) ≠ (i'.rev : ℕ) := fun h ↦
          hii' (Fin.rev_injective (Fin.ext h))
        have hsum : (Sum.inr i : ι) ≠ Sum.inr i' := fun h ↦ hii' (Sum.inr.inj h)
        simp only [hval, hsum, ↓reduceIte]
        ring
  let μSum : ι → ℝ := fun x ↦
    match x with
    | .inl (.inl i) => C.singularValues i
    | .inl (.inr _) => 0
    | .inr i => -C.singularValues i.rev
  have hEigSum (x : ι) : C.hermitianDilation (bSum x) = (μSum x : 𝕜) • bSum x := by
    rcases x with (i | (a | b)) | i
    · have hi : (i : ℕ) < r := i.isLt
      simp only [bSum, μSum, map_smul, hermitianDilation_apply]
      rw [hCv ⟨i, hi.trans_le hrp⟩, hCadjw ⟨i, hi.trans_le hrq⟩]
      simp only [hi, ↓reduceDIte]
      apply WithLp.ofLp_injective 2
      ext <;> simp [smul_smul, mul_comm]
    · have ha : ¬ r + (a : ℕ) < r := by omega
      simp only [bSum, μSum, hermitianDilation_apply, map_zero, zero_smul]
      rw [hCv ⟨r + a, by omega⟩]
      simp only [ha, ↓reduceDIte]
      apply WithLp.ofLp_injective 2
      ext <;> simp
    · have hb : ¬ r + (b : ℕ) < r := by omega
      simp only [bSum, μSum, hermitianDilation_apply, map_zero, zero_smul]
      rw [hCadjw ⟨r + b, by omega⟩]
      simp only [hb, ↓reduceDIte]
      apply WithLp.ofLp_injective 2
      ext <;> simp
    · have hi : (i.rev : ℕ) < r := i.rev.isLt
      simp only [bSum, μSum, map_smul, hermitianDilation_apply, map_neg]
      rw [hCv ⟨i.rev, hi.trans_le hrp⟩, hCadjw ⟨i.rev, hi.trans_le hrq⟩]
      simp only [hi, ↓reduceDIte]
      apply WithLp.ofLp_injective 2
      ext <;> simp [smul_smul, mul_comm]
  -- Reindex `bSum` to `Fin N` in nonincreasing order of eigenvalues.
  let eIdx : ι ≃ Fin N :=
    { toFun := fun x ↦
        match x with
        | .inl (.inl i) => ⟨i, by omega⟩
        | .inl (.inr (.inl a)) => ⟨r + a, by omega⟩
        | .inl (.inr (.inr b)) => ⟨p + b, by omega⟩
        | .inr i => ⟨p + q - r + i, by omega⟩
      invFun := fun k ↦
        if h₁ : (k : ℕ) < r then .inl (.inl ⟨k, h₁⟩)
        else if h₂ : (k : ℕ) < p then .inl (.inr (.inl ⟨k - r, by omega⟩))
        else if h₃ : (k : ℕ) < p + q - r then .inl (.inr (.inr ⟨k - p, by omega⟩))
        else .inr ⟨k - (p + q - r), by omega⟩
      left_inv := fun x ↦ by
        rcases x with (i | (a | b)) | i
        · simp [i.isLt]
        · have h1 : ¬ r + (a : ℕ) < r := by omega
          have h2 : r + (a : ℕ) < p := by omega
          simp [h1, h2]
        · have h1 : ¬ p + (b : ℕ) < r := by omega
          have h2 : ¬ p + (b : ℕ) < p := by omega
          have h3 : p + (b : ℕ) < p + q - r := by omega
          simp [h1, h2, h3]
        · have h1 : ¬ p + q - r + (i : ℕ) < r := by omega
          have h2 : ¬ p + q - r + (i : ℕ) < p := by omega
          have h3 : ¬ p + q - r + (i : ℕ) < p + q - r := by omega
          simp [h1, h2, h3]
      right_inv := fun k ↦ by
        dsimp
        split_ifs <;> ext <;> simp <;> omega }
  have hbFin_orth : Orthonormal 𝕜 (bSum ∘ eIdx.symm) :=
    hbSum_orth.comp eIdx.symm eIdx.symm.injective
  let B₀ : Module.Basis (Fin N) 𝕜 (WithLp 2 (E × F)) :=
    basisOfOrthonormalOfCardEqFinrank hbFin_orth (by simp [N])
  have hB₀ (k : Fin N) : B₀ k = bSum (eIdx.symm k) := by
    simp [B₀, coe_basisOfOrthonormalOfCardEqFinrank]
  have hμ_anti : Antitone (μSum ∘ eIdx.symm) := by
    intro k₁ k₂ hk
    have hk' : (k₁ : ℕ) ≤ (k₂ : ℕ) := hk
    change μSum (eIdx.invFun k₂) ≤ μSum (eIdx.invFun k₁)
    dsimp only [eIdx]
    split_ifs <;> dsimp only [μSum]
    all_goals
      first
      | omega
      | exact le_rfl
      | exact C.singularValues_nonneg _
      | exact neg_nonpos.mpr (C.singularValues_nonneg _)
      | exact le_trans (neg_nonpos.mpr (C.singularValues_nonneg _)) (C.singularValues_nonneg _)
      | exact C.singularValues_antitone hk'
      | (refine neg_le_neg (C.singularValues_antitone ?_)
         have hle : (⟨k₁ - (p + q - r), by omega⟩ : Fin r) ≤ ⟨k₂ - (p + q - r), by omega⟩ := by
           change k₁ - (p + q - r) ≤ k₂ - (p + q - r)
           omega
         exact Fin.rev_le_rev.mpr hle)
  have hEigFin (k : Fin N) :
      C.hermitianDilation (B₀ k) = ((μSum (eIdx.symm k) : ℝ) : 𝕜) • B₀ k := by
    rw [hB₀ k, hEigSum]
  have hEq := C.isSymmetric_hermitianDilation.eigenvalues_eq_of_eigenbasis rfl B₀ hμ_anti hEigFin
  have hval := congrArg (fun f ↦ f ⟨j, hjd⟩) hEq
  have hjr : j < r := hj
  have heIdx_j : eIdx.symm ⟨j, hjd⟩ = .inl (.inl ⟨j, hjr⟩) := by
    change eIdx.invFun ⟨j, hjd⟩ = _
    dsimp only [eIdx]
    simp only [hjr, ↓reduceDIte]
  rw [Function.comp_apply, heIdx_j] at hval
  exact hval

end VariationalHelpers

end LinearMap

/-! ### Part B: `J`-Conjugation, Audeh–Kittaneh, Hermitian Sandwich, and Tao -/

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section BlockJ

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private noncomputable def blockJ : WithLp 2 (E × F) ≃ₗᵢ[𝕜] WithLp 2 (E × F) where
  toFun x := WithLp.toLp 2 (x.fst, -x.snd)
  invFun x := WithLp.toLp 2 (x.fst, -x.snd)
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext rfl (neg_add x.snd y.snd)
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext rfl (smul_neg c x.snd).symm
  left_inv x := WithLp.ofLp_injective 2 <| Prod.ext rfl (neg_neg x.snd)
  right_inv x := WithLp.ofLp_injective 2 <| Prod.ext rfl (neg_neg x.snd)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp

private lemma withLpProdMap_eq_blockOp (A : E →L[𝕜] E) (B : F →L[𝕜] F) :
    A.withLpProdMap 2 B = blockOp A 0 0 B :=
  ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <|
    Prod.ext (by simp [withLpProdMap_apply, blockOp_apply])
      (by simp [withLpProdMap_apply, blockOp_apply])

variable [CompleteSpace E] [CompleteSpace F]

private lemma adjoint_blockJ :
    (blockJ (𝕜 := 𝕜) (E := E) (F := F) : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F))† =
      (blockJ (𝕜 := 𝕜) (E := E) (F := F) : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F)) :=
  ContinuousLinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [blockJ, WithLp.prod_inner_apply]

private lemma blockOp_conj_blockJ (A : E →L[𝕜] E) (B : F →L[𝕜] F) (C : E →L[𝕜] F) :
    (blockJ (𝕜 := 𝕜) (E := E) (F := F) : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F))† ∘L
        blockOp A (C†) C B ∘L
        (blockJ (𝕜 := 𝕜) (E := E) (F := F) : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F)) =
      blockOp A (-(C†)) (-C) B := by
  rw [adjoint_blockJ]
  exact ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
    (by simp [blockJ, blockOp_apply, ContinuousLinearMap.comp_apply])
    (by simp [blockJ, blockOp_apply, ContinuousLinearMap.comp_apply]; abel)

private lemma nonneg_withLpProdMap_of_nonneg {A : E →L[𝕜] E} {B : F →L[𝕜] F}
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ A.withLpProdMap 2 B := by
  have hApos := nonneg_iff_isPositive.mp hA
  have hBpos := nonneg_iff_isPositive.mp hB
  rw [withLpProdMap_eq_blockOp, nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_blockOp_iff.mpr ⟨hApos.isSelfAdjoint, hBpos.isSelfAdjoint, by simp⟩,
    fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.conj_re, inner_blockOp_apply]
  simp only [zero_apply, inner_zero_right, add_zero, map_add]
  exact add_nonneg (hApos.re_inner_nonneg_right x.fst) (hBpos.re_inner_nonneg_right x.snd)

end BlockJ

section BlockOperatorInequalities

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] [FiniteDimensional 𝕜 F]

private lemma hermitianDilation_toContinuousLinearMap_eq_blockOp (C : E →L[𝕜] F) :
    (C : E →ₗ[𝕜] F).hermitianDilation.toContinuousLinearMap =
      blockOp (0 : E →L[𝕜] E) (C†) C (0 : F →L[𝕜] F) :=
  ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <|
    Prod.ext (by simp [blockOp_apply, LinearMap.hermitianDilation_apply, adjoint_toLinearMap])
      (by simp [blockOp_apply, LinearMap.hermitianDilation_apply])

/-- **`J`-conjugation and Loewner chains for positive `2 × 2` block operators.** If
`0 ≤ blockOp A (C†) C B`, then `0 ≤ A`, `0 ≤ B`, `-(A ⊕ B) ≤ H(C) ≤ A ⊕ B`, and
`2 • H(C) ≤ blockOp A (C†) C B ≤ 2 • (A ⊕ B)`. -/
theorem neg_prodMap_le_hermitianDilation_and_le_of_blockOp_nonneg
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} {C : E →L[𝕜] F}
    (h : 0 ≤ blockOp A (C†) C B) :
    0 ≤ A ∧ 0 ≤ B ∧
      -(A.withLpProdMap 2 B) ≤ (C : E →ₗ[𝕜] F).hermitianDilation.toContinuousLinearMap ∧
      (C : E →ₗ[𝕜] F).hermitianDilation.toContinuousLinearMap ≤ A.withLpProdMap 2 B ∧
      2 • (C : E →ₗ[𝕜] F).hermitianDilation.toContinuousLinearMap ≤ blockOp A (C†) C B ∧
      blockOp A (C†) C B ≤ 2 • A.withLpProdMap 2 B := by
  have hA : 0 ≤ A := nonneg_left_of_blockOp_nonneg h
  have hB : 0 ≤ B := nonneg_right_of_blockOp_nonneg h
  have hJMJ : 0 ≤ blockOp A (-(C†)) (-C) B := by
    rw [← blockOp_conj_blockJ A B C]
    exact nonneg_iff_isPositive.mpr
      ((nonneg_iff_isPositive.mp h).adjoint_conj
        (blockJ (𝕜 := 𝕜) (E := E) (F := F) : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F)))
  have hH_eq := hermitianDilation_toContinuousLinearMap_eq_blockOp C
  have hD_eq := withLpProdMap_eq_blockOp A B
  have hneg_le : -(A.withLpProdMap 2 B) ≤
      (C : E →ₗ[𝕜] F).hermitianDilation.toContinuousLinearMap := by
    rw [le_def, sub_neg_eq_add, hH_eq, hD_eq, ← blockOp_add]
    simpa only [zero_add, add_zero] using nonneg_iff_isPositive.mp h
  have hle_diag : (C : E →ₗ[𝕜] F).hermitianDilation.toContinuousLinearMap ≤
      A.withLpProdMap 2 B := by
    rw [le_def, hH_eq, hD_eq, ← blockOp_sub]
    simpa only [sub_zero, zero_sub] using nonneg_iff_isPositive.mp hJMJ
  have htwo_H : 2 • (C : E →ₗ[𝕜] F).hermitianDilation.toContinuousLinearMap ≤
      blockOp A (C†) C B := by
    rw [le_def, two_nsmul, hH_eq, ← blockOp_add, ← blockOp_sub]
    have hdiff : blockOp A (C† - (C† + C†)) (C - (C + C)) B = blockOp A (-(C†)) (-C) B := by
      congr 1 <;> abel
    simpa only [add_zero, zero_add, sub_zero, hdiff] using nonneg_iff_isPositive.mp hJMJ
  have hle_two_D : blockOp A (C†) C B ≤ 2 • A.withLpProdMap 2 B := by
    rw [le_def, two_nsmul, hD_eq, ← blockOp_add, ← blockOp_sub]
    have hdiff : blockOp (A + A - A) (0 + 0 - C†) (0 + 0 - C) (B + B - B) =
        blockOp A (-(C†)) (-C) B := by
      congr 1 <;> abel
    rw [hdiff]
    exact nonneg_iff_isPositive.mp hJMJ
  exact ⟨hA, hB, hneg_le, hle_diag, htwo_H, hle_two_D⟩

/-- **Audeh–Kittaneh block singular-value inequality (operator form).** If
`0 ≤ blockOp A (C†) C B`, then `σⱼ(C) ≤ σⱼ(A ⊕ B)` for every `j : ℕ`. -/
theorem singularValues_le_prodMap_of_blockOp_nonneg
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} {C : E →L[𝕜] F}
    (h : 0 ≤ blockOp A (C†) C B) (j : ℕ) :
    (C : E →ₗ[𝕜] F).singularValues j ≤
      (((A : E →ₗ[𝕜] E).prodMap (B : F →ₗ[𝕜] F)).withLpMap 2).singularValues j := by
  have ⟨hA, hB, _, hle_diag, _, _⟩ :=
    neg_prodMap_le_hermitianDilation_and_le_of_blockOp_nonneg h
  by_cases hj : j < min (Module.finrank 𝕜 E) (Module.finrank 𝕜 F)
  · have hN : Module.finrank 𝕜 (WithLp 2 (E × F)) = Module.finrank 𝕜 E + Module.finrank 𝕜 F :=
      (WithLp.linearEquiv 2 𝕜 (E × F)).finrank_eq.trans Module.finrank_prod
    have hjd : j < Module.finrank 𝕜 (WithLp 2 (E × F)) := by omega
    have hABpos : (((A : E →ₗ[𝕜] E).prodMap (B : F →ₗ[𝕜] F)).withLpMap 2).IsPositive := by
      rw [← coe_withLpProdMap]
      exact (isPositive_toLinearMap_iff _).mpr
        (nonneg_iff_isPositive.mp (nonneg_withLpProdMap_of_nonneg hA hB))
    have hle_lin : (C : E →ₗ[𝕜] F).hermitianDilation ≤
        ((A : E →ₗ[𝕜] E).prodMap (B : F →ₗ[𝕜] F)).withLpMap 2 := by
      have h1 := coe_le_coe_iff.mpr hle_diag
      simpa only [LinearMap.coe_toContinuousLinearMap, coe_withLpProdMap] using h1
    have heig := (C : E →ₗ[𝕜] F).isSymmetric_hermitianDilation.eigenvalue_mono
      hABpos.isSymmetric rfl (fun x ↦ LinearMap.re_inner_le_of_le hle_lin x) ⟨j, hjd⟩
    rw [LinearMap.eigenvalues_hermitianDilation_of_lt _ hj hjd,
      hABpos.eigenvalues_eq_singularValues rfl ⟨j, hjd⟩] at heig
    exact heig
  · have hj' : Module.finrank 𝕜 E ≤ j ∨ Module.finrank 𝕜 F ≤ j := by omega
    rcases hj' with hE | hF
    · rw [LinearMap.singularValues_of_finrank_le _ hE]
      exact LinearMap.singularValues_nonneg _ _
    · rw [LinearMap.singularValues_of_finrank_le_right _ hF]
      exact LinearMap.singularValues_nonneg _ _

/-- **Tao's block singular-value inequality (operator form).** If `0 ≤ blockOp A (C†) C B`, then
`2 * σⱼ(C) ≤ σⱼ(blockOp A (C†) C B)` for every `j : ℕ`. -/
theorem two_mul_singularValues_le_blockOp_of_nonneg
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} {C : E →L[𝕜] F}
    (h : 0 ≤ blockOp A (C†) C B) (j : ℕ) :
    2 * (C : E →ₗ[𝕜] F).singularValues j ≤
      (blockOp A (C†) C B : WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)).singularValues j := by
  have ⟨_, _, _, _, htwo_H, _⟩ :=
    neg_prodMap_le_hermitianDilation_and_le_of_blockOp_nonneg h
  by_cases hj : j < min (Module.finrank 𝕜 E) (Module.finrank 𝕜 F)
  · have hN : Module.finrank 𝕜 (WithLp 2 (E × F)) = Module.finrank 𝕜 E + Module.finrank 𝕜 F :=
      (WithLp.linearEquiv 2 𝕜 (E × F)).finrank_eq.trans Module.finrank_prod
    have hjd : j < Module.finrank 𝕜 (WithLp 2 (E × F)) := by omega
    have hMpos :
        (blockOp A (C†) C B : WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)).IsPositive :=
      (isPositive_toLinearMap_iff _).mpr (nonneg_iff_isPositive.mp h)
    have hHC := (C : E →ₗ[𝕜] F).isSymmetric_hermitianDilation
    have hle_lin : (C : E →ₗ[𝕜] F).hermitianDilation + (C : E →ₗ[𝕜] F).hermitianDilation ≤
        (blockOp A (C†) C B : WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)) := by
      have h1 := coe_le_coe_iff.mpr htwo_H
      simpa only [two_nsmul, toLinearMap_add, LinearMap.coe_toContinuousLinearMap] using h1
    have heig := (hHC.add hHC).eigenvalue_mono hMpos.isSymmetric rfl
      (fun x ↦ LinearMap.re_inner_le_of_le hle_lin x) ⟨j, hjd⟩
    rw [LinearMap.IsSymmetric.eigenvalues_two_smul hHC rfl ⟨j, hjd⟩,
      LinearMap.eigenvalues_hermitianDilation_of_lt _ hj hjd,
      hMpos.eigenvalues_eq_singularValues rfl ⟨j, hjd⟩] at heig
    exact heig
  · have hj' : Module.finrank 𝕜 E ≤ j ∨ Module.finrank 𝕜 F ≤ j := by omega
    rcases hj' with hE | hF
    · rw [LinearMap.singularValues_of_finrank_le _ hE, mul_zero]
      exact LinearMap.singularValues_nonneg _ _
    · rw [LinearMap.singularValues_of_finrank_le_right _ hF, mul_zero]
      exact LinearMap.singularValues_nonneg _ _

/-- **Tao's refinement upper inequality (operator form).** If `0 ≤ blockOp A (C†) C B`, then
`σⱼ(blockOp A (C†) C B) ≤ 2 * σⱼ(A ⊕ B)` for every `j : ℕ`. -/
theorem singularValues_blockOp_le_two_mul_prodMap_of_nonneg
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} {C : E →L[𝕜] F}
    (h : 0 ≤ blockOp A (C†) C B) (j : ℕ) :
    (blockOp A (C†) C B : WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)).singularValues j ≤
      2 * (((A : E →ₗ[𝕜] E).prodMap (B : F →ₗ[𝕜] F)).withLpMap 2).singularValues j := by
  have ⟨hA, hB, _, _, _, hle_two_D⟩ :=
    neg_prodMap_le_hermitianDilation_and_le_of_blockOp_nonneg h
  by_cases hjd : j < Module.finrank 𝕜 (WithLp 2 (E × F))
  · have hMpos :
        (blockOp A (C†) C B : WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)).IsPositive :=
      (isPositive_toLinearMap_iff _).mpr (nonneg_iff_isPositive.mp h)
    have hABpos : (((A : E →ₗ[𝕜] E).prodMap (B : F →ₗ[𝕜] F)).withLpMap 2).IsPositive := by
      rw [← coe_withLpProdMap]
      exact (isPositive_toLinearMap_iff _).mpr
        (nonneg_iff_isPositive.mp (nonneg_withLpProdMap_of_nonneg hA hB))
    have hle_lin : (blockOp A (C†) C B : WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)) ≤
        ((A : E →ₗ[𝕜] E).prodMap (B : F →ₗ[𝕜] F)).withLpMap 2 +
          ((A : E →ₗ[𝕜] E).prodMap (B : F →ₗ[𝕜] F)).withLpMap 2 := by
      have h1 := coe_le_coe_iff.mpr hle_two_D
      simpa only [two_nsmul, toLinearMap_add, coe_withLpProdMap] using h1
    have heig := hMpos.isSymmetric.eigenvalue_mono (hABpos.isSymmetric.add hABpos.isSymmetric) rfl
      (fun x ↦ LinearMap.re_inner_le_of_le hle_lin x) ⟨j, hjd⟩
    rw [hMpos.eigenvalues_eq_singularValues rfl ⟨j, hjd⟩,
      LinearMap.IsSymmetric.eigenvalues_two_smul hABpos.isSymmetric rfl ⟨j, hjd⟩,
      hABpos.eigenvalues_eq_singularValues rfl ⟨j, hjd⟩] at heig
    exact heig
  · have hjle : Module.finrank 𝕜 (WithLp 2 (E × F)) ≤ j := Nat.le_of_not_lt hjd
    rw [LinearMap.singularValues_of_finrank_le _ hjle]
    exact mul_nonneg (by norm_num) (LinearMap.singularValues_nonneg _ _)

/-- **Hermitian sandwich singular-value inequality (operator form).** If `X, Y : E →L[𝕜] E`
satisfy `IsSelfAdjoint X`, `-Y ≤ X`, and `X ≤ Y`, then `0 ≤ Y` and
`σⱼ(X) ≤ σ_{⌊j/2⌋}(Y)` for every `j : ℕ`. -/
theorem singularValues_le_div_two_of_neg_le_and_le
    {X Y : E →L[𝕜] E} (hX : IsSelfAdjoint X) (hneg : -Y ≤ X) (hle : X ≤ Y) :
    0 ≤ Y ∧ ∀ j : ℕ, (X : E →ₗ[𝕜] E).singularValues j ≤ (Y : E →ₗ[𝕜] E).singularValues (j / 2) := by
  have h1 : 0 ≤ Y - X := sub_nonneg.mpr hle
  have h2 : 0 ≤ Y + X := by
    have h := sub_nonneg.mpr hneg
    rwa [sub_neg_eq_add, add_comm] at h
  have h2Y : 0 ≤ (2 : ℕ) • Y := by
    have hsum : 0 ≤ (Y - X) + (Y + X) := add_nonneg h1 h2
    have heq : (Y - X) + (Y + X) = (2 : ℕ) • Y := by
      ext v
      simp [two_nsmul, sub_eq_add_neg]
      abel
    rwa [heq] at hsum
  have hY : 0 ≤ Y := by
    have h := (nonneg_iff_isPositive.mp h2Y).smul_of_nonneg
      (show (0 : 𝕜) ≤ ((2⁻¹ : ℝ) : 𝕜) from RCLike.ofReal_nonneg.mpr (by norm_num))
    rw [two_nsmul, ← two_smul 𝕜, smul_smul,
      show ((2⁻¹ : ℝ) : 𝕜) * (2 : 𝕜) = 1 by norm_cast; norm_num, one_smul] at h
    exact nonneg_iff_isPositive.mpr h
  refine ⟨hY, fun j ↦ ?_⟩
  have hdiag : 0 ≤ blockOp (Y + X) 0 0 (Y - X) := by
    rw [← withLpProdMap_eq_blockOp]
    exact nonneg_withLpProdMap_of_nonneg h2 h1
  let U : WithLp 2 (E × E) →L[𝕜] WithLp 2 (E × E) := blockOp 1 1 1 (-1)
  have hUadj : U† = U := by
    simp only [U, adjoint_blockOp, adjoint_one, map_neg]
  have hconj : U† ∘L blockOp (Y + X) 0 0 (Y - X) ∘L U =
      (2 : ℕ) • blockOp Y (X†) X Y := by
    rw [hUadj]
    refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · simp [U, blockOp_apply, hX.adjoint_eq, two_nsmul, sub_eq_add_neg]
      abel
    · simp [U, blockOp_apply, two_nsmul, sub_eq_add_neg]
      abel
  have h2blk : 0 ≤ (2 : ℕ) • blockOp Y (X†) X Y := by
    rw [← hconj]
    exact nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp hdiag).adjoint_conj U)
  have hblk : 0 ≤ blockOp Y (X†) X Y := by
    have h := (nonneg_iff_isPositive.mp h2blk).smul_of_nonneg
      (show (0 : 𝕜) ≤ ((2⁻¹ : ℝ) : 𝕜) from RCLike.ofReal_nonneg.mpr (by norm_num))
    rw [two_nsmul, ← two_smul 𝕜, smul_smul,
      show ((2⁻¹ : ℝ) : 𝕜) * (2 : 𝕜) = 1 by norm_cast; norm_num, one_smul] at h
    exact nonneg_iff_isPositive.mpr h
  have hAK := singularValues_le_prodMap_of_blockOp_nonneg hblk j
  rwa [LinearMap.singularValues_prodMap_withLpMap_self] at hAK

/-- **Tao's Ky Fan sum inequality (operator form).** If `0 ≤ blockOp A (C†) C B`, then
`2 * Kₖ(C) ≤ Kₖ(blockOp A (C†) C B)` for every `k : ℕ`. -/
theorem two_mul_kyFanSum_le_blockOp_of_nonneg
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} {C : E →L[𝕜] F}
    (h : 0 ≤ blockOp A (C†) C B) (k : ℕ) :
    2 * (C : E →ₗ[𝕜] F).kyFanSum k ≤
      (blockOp A (C†) C B : WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)).kyFanSum k := by
  rw [LinearMap.kyFanSum_def, LinearMap.kyFanSum_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ two_mul_singularValues_le_blockOp_of_nonneg h j

end BlockOperatorInequalities

end ContinuousLinearMap

namespace UnitarilyInvariantSeminorm

section OperatorSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] [FiniteDimensional 𝕜 F]

/-- **Tao's inequality for unitarily invariant seminorms (block operator form).** If
`0 ≤ blockOp A (C†) C B`, then `2 * N (blockOp 0 0 C 0) ≤ N (blockOp A (C†) C B)` for every
unitarily invariant seminorm `N` on `WithLp 2 (E × F)`. -/
theorem two_mul_map_blockOffDiag_le_blockOp
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (WithLp 2 (E × F)) (WithLp 2 (E × F)))
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} {C : E →L[𝕜] F}
    (h : 0 ≤ ContinuousLinearMap.blockOp A (C†) C B) :
    2 * N (ContinuousLinearMap.blockOp (0 : E →L[𝕜] E) (0 : F →L[𝕜] E) C (0 : F →L[𝕜] F) :
        WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)) ≤
      N (ContinuousLinearMap.blockOp A (C†) C B :
        WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)) := by
  let S : WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F) :=
    ContinuousLinearMap.blockOp (0 : E →L[𝕜] E) (0 : F →L[𝕜] E) C (0 : F →L[𝕜] F)
  have hS_eq : S = (LinearIsometryEquiv.withLpProdComm 2 𝕜 F E :
      WithLp 2 (F × E) →ₗ[𝕜] WithLp 2 (E × F)) ∘ₗ
        (((C : E →ₗ[𝕜] F).prodMap (0 : F →ₗ[𝕜] E)).withLpMap 2) :=
    LinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
      (by simp [S, ContinuousLinearMap.blockOp_apply, LinearMap.withLpMap])
      (by simp [S, ContinuousLinearMap.blockOp_apply, LinearMap.withLpMap])
  have hS_kyFan (k : ℕ) : S.kyFanSum k = (C : E →ₗ[𝕜] F).kyFanSum k := by
    rw [hS_eq, LinearMap.kyFanSum_linearIsometryEquiv_comp, LinearMap.kyFanSum_def,
      LinearMap.kyFanSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact LinearMap.singularValues_prodMap_withLpMap_zero_right (C : E →ₗ[𝕜] F) j
  have hkyFan (k : ℕ) :
      ((2 : 𝕜) • S).kyFanSum k ≤
        (ContinuousLinearMap.blockOp A (C†) C B :
          WithLp 2 (E × F) →ₗ[𝕜] WithLp 2 (E × F)).kyFanSum k := by
    rw [LinearMap.kyFanSum_smul, show ‖(2 : 𝕜)‖ = (2 : ℝ) by norm_num, hS_kyFan]
    exact ContinuousLinearMap.two_mul_kyFanSum_le_blockOp_of_nonneg h k
  have hN := N.map_le_of_kyFanSum_le hkyFan
  rwa [map_smul_eq_mul N (2 : 𝕜) S, show ‖(2 : 𝕜)‖ = (2 : ℝ) by norm_num] at hN

end OperatorSeminorm

end UnitarilyInvariantSeminorm

/-! ### Part C: `Matrix` Block Singular Values & Sharpness/Refinement Witnesses -/

section MatrixBridge

private noncomputable def prodEuclideanEquivSum (𝕜 p q : Type*) [RCLike 𝕜]
    [Fintype p] [Fintype q] :
    WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (p ⊕ q) :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : p ⊕ q ↦ 𝕜)).symm

private lemma prodEuclideanEquivSum_apply {𝕜 p q : Type*} [RCLike 𝕜]
    [Fintype p] [Fintype q] (x : WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q)) :
    prodEuclideanEquivSum 𝕜 p q x = WithLp.toLp 2 (Sum.elim x.fst.ofLp x.snd.ofLp) := by
  ext i
  rcases i with i | j <;> rfl

private lemma prodEuclideanEquivSum_symm_apply {𝕜 p q : Type*} [RCLike 𝕜]
    [Fintype p] [Fintype q] (y : EuclideanSpace 𝕜 (p ⊕ q)) :
    (prodEuclideanEquivSum 𝕜 p q).symm y =
      WithLp.toLp 2 (WithLp.toLp 2 (y.ofLp ∘ Sum.inl), WithLp.toLp 2 (y.ofLp ∘ Sum.inr)) :=
  rfl

private lemma conj_toEuclideanCLM_fromBlocks {𝕜 p q : Type*} [RCLike 𝕜]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A : Matrix p p 𝕜) (B : Matrix p q 𝕜) (C : Matrix q p 𝕜) (D : Matrix q q 𝕜) :
    (prodEuclideanEquivSum 𝕜 p q).symm.toContinuousLinearMap ∘L
        (Matrix.fromBlocks A B C D).toEuclideanLin.toContinuousLinearMap ∘L
        (prodEuclideanEquivSum 𝕜 p q).toContinuousLinearMap =
      ContinuousLinearMap.blockOp A.toEuclideanLin.toContinuousLinearMap
        B.toEuclideanLin.toContinuousLinearMap C.toEuclideanLin.toContinuousLinearMap
        D.toEuclideanLin.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
    (by
      simp [prodEuclideanEquivSum_symm_apply, prodEuclideanEquivSum_apply,
        ContinuousLinearMap.blockOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.fromBlocks_mulVec, WithLp.toLp_add])
    (by
      simp [prodEuclideanEquivSum_symm_apply, prodEuclideanEquivSum_apply,
        ContinuousLinearMap.blockOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.fromBlocks_mulVec, WithLp.toLp_add])

private lemma blockOp_fromBlocks_pos_iff {𝕜 p q : Type*} [RCLike 𝕜]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A : Matrix p p 𝕜) (C : Matrix q p 𝕜) (B : Matrix q q 𝕜) :
    0 ≤ ContinuousLinearMap.blockOp A.toEuclideanLin.toContinuousLinearMap
        (C.toEuclideanLin.toContinuousLinearMap†)
        C.toEuclideanLin.toContinuousLinearMap B.toEuclideanLin.toContinuousLinearMap ↔
      (Matrix.fromBlocks A Cᴴ C B).PosSemidef := by
  have hadj : (C.toEuclideanLin.toContinuousLinearMap)† =
      Cᴴ.toEuclideanLin.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      exact (LinearMap.adjoint_inner_right _ _ _).symm
  rw [hadj, ← conj_toEuclideanCLM_fromBlocks A Cᴴ C B, ContinuousLinearMap.nonneg_iff_isPositive,
    ← ContinuousLinearMap.isPositive_toLinearMap_iff _]
  have hlin : ((prodEuclideanEquivSum 𝕜 p q).symm.toContinuousLinearMap ∘L
      (Matrix.fromBlocks A Cᴴ C B).toEuclideanLin.toContinuousLinearMap ∘L
      (prodEuclideanEquivSum 𝕜 p q).toContinuousLinearMap :
        WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q) →ₗ[𝕜]
          WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q)) =
      ((prodEuclideanEquivSum 𝕜 p q).symm.toLinearMap ∘ₗ
        (Matrix.fromBlocks A Cᴴ C B).toEuclideanLin ∘ₗ
        (prodEuclideanEquivSum 𝕜 p q).symm.symm.toLinearMap) :=
    LinearMap.ext fun _ ↦ rfl
  rw [hlin,
    LinearMap.isPositive_linearIsometryEquiv_conj_iff (f := (prodEuclideanEquivSum 𝕜 p q).symm),
    Matrix.isPositive_toEuclideanLin_iff]

private lemma singularValues_fromBlocks_eq_blockOp {𝕜 p q : Type*} [RCLike 𝕜]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A : Matrix p p 𝕜) (B : Matrix p q 𝕜) (C : Matrix q p 𝕜) (D : Matrix q q 𝕜) :
    (Matrix.fromBlocks A B C D).toEuclideanLin.singularValues =
      (ContinuousLinearMap.blockOp A.toEuclideanLin.toContinuousLinearMap
        B.toEuclideanLin.toContinuousLinearMap C.toEuclideanLin.toContinuousLinearMap
        D.toEuclideanLin.toContinuousLinearMap :
          WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q) →ₗ[𝕜]
            WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q)).singularValues := by
  have hL : ((prodEuclideanEquivSum 𝕜 p q).symm.toContinuousLinearMap :
      EuclideanSpace 𝕜 (p ⊕ q) →ₗ[𝕜]
        WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q)) =
      ((prodEuclideanEquivSum 𝕜 p q).symm : EuclideanSpace 𝕜 (p ⊕ q) →ₗ[𝕜]
        WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q)) :=
    LinearMap.ext fun _ ↦ rfl
  have hR : ((prodEuclideanEquivSum 𝕜 p q).toContinuousLinearMap :
      WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q) →ₗ[𝕜]
        EuclideanSpace 𝕜 (p ⊕ q)) =
      ((prodEuclideanEquivSum 𝕜 p q) :
        WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q) →ₗ[𝕜]
          EuclideanSpace 𝕜 (p ⊕ q)) :=
    LinearMap.ext fun _ ↦ rfl
  have hlin := congrArg ContinuousLinearMap.toLinearMap (conj_toEuclideanCLM_fromBlocks A B C D)
  rw [← hlin]
  simp only [ContinuousLinearMap.toLinearMap_comp, hL, hR]
  rw [LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]
  rfl

end MatrixBridge

namespace Matrix

open _root_.Matrix

section BlockMatrixInequalities

variable {𝕜 p q n : Type*} [RCLike 𝕜]
  [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]

/-- **Audeh–Kittaneh block singular-value inequality (matrix form).** If
`fromBlocks A Cᴴ C B` is positive semidefinite, then `A.PosSemidef`, `B.PosSemidef`, and
`σⱼ(C) ≤ σⱼ(fromBlocks A 0 0 B)` for every `j : ℕ`. -/
theorem PosSemidef.singularValues_toEuclideanLin_le_fromBlocks_diag
    {A : Matrix p p 𝕜} {B : Matrix q q 𝕜} {C : Matrix q p 𝕜}
    (h : (fromBlocks A Cᴴ C B).PosSemidef) :
    A.PosSemidef ∧ B.PosSemidef ∧
      ∀ j : ℕ, C.toEuclideanLin.singularValues j ≤
        (fromBlocks A (0 : Matrix p q 𝕜) (0 : Matrix q p 𝕜) B).toEuclideanLin.singularValues j := by
  have hblk := (blockOp_fromBlocks_pos_iff A C B).mpr h
  have hApos := ContinuousLinearMap.nonneg_left_of_blockOp_nonneg hblk
  have hBpos := ContinuousLinearMap.nonneg_right_of_blockOp_nonneg hblk
  refine ⟨isPositive_toEuclideanLin_iff.mp
      ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hApos)),
    isPositive_toEuclideanLin_iff.mp
      ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hBpos)), fun j ↦ ?_⟩
  have hAK := ContinuousLinearMap.singularValues_le_prodMap_of_blockOp_nonneg hblk j
  have hdiag :
      (fromBlocks A (0 : Matrix p q 𝕜) (0 : Matrix q p 𝕜) B).toEuclideanLin.singularValues =
        ((A.toEuclideanLin.prodMap B.toEuclideanLin).withLpMap 2).singularValues := by
    rw [singularValues_fromBlocks_eq_blockOp]
    congr 1
    exact LinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
      (by simp [ContinuousLinearMap.blockOp_apply, LinearMap.withLpMap])
      (by simp [ContinuousLinearMap.blockOp_apply, LinearMap.withLpMap])
  rw [hdiag]
  exact hAK

/-- **Tao's block singular-value inequality (matrix form).** If `fromBlocks A Cᴴ C B` is
positive semidefinite, then `2 * σⱼ(C) ≤ σⱼ(fromBlocks A Cᴴ C B)` for every `j : ℕ`. -/
theorem PosSemidef.two_mul_singularValues_toEuclideanLin_le_fromBlocks
    {A : Matrix p p 𝕜} {B : Matrix q q 𝕜} {C : Matrix q p 𝕜}
    (h : (fromBlocks A Cᴴ C B).PosSemidef) :
    ∀ j : ℕ, 2 * C.toEuclideanLin.singularValues j ≤
      (fromBlocks A Cᴴ C B).toEuclideanLin.singularValues j := by
  intro j
  have hblk := (blockOp_fromBlocks_pos_iff A C B).mpr h
  have hT := ContinuousLinearMap.two_mul_singularValues_le_blockOp_of_nonneg hblk j
  have hadj : (C.toEuclideanLin.toContinuousLinearMap)† =
      Cᴴ.toEuclideanLin.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, toEuclideanLin_conjTranspose_eq_adjoint]
      exact (LinearMap.adjoint_inner_right _ _ _).symm
  rw [singularValues_fromBlocks_eq_blockOp, ← hadj]
  exact hT

/-- **Tao's refinement upper inequality (matrix form).** If `fromBlocks A Cᴴ C B` is positive
semidefinite, then `σⱼ(fromBlocks A Cᴴ C B) ≤ 2 * σⱼ(fromBlocks A 0 0 B)` for every `j : ℕ`. -/
theorem PosSemidef.singularValues_toEuclideanLin_fromBlocks_le_two_mul_diag
    {A : Matrix p p 𝕜} {B : Matrix q q 𝕜} {C : Matrix q p 𝕜}
    (h : (fromBlocks A Cᴴ C B).PosSemidef) :
    ∀ j : ℕ, (fromBlocks A Cᴴ C B).toEuclideanLin.singularValues j ≤
      2 * (fromBlocks A (0 : Matrix p q 𝕜) (0 : Matrix q p 𝕜) B).toEuclideanLin.singularValues
        j := by
  intro j
  have hblk := (blockOp_fromBlocks_pos_iff A C B).mpr h
  have hT := ContinuousLinearMap.singularValues_blockOp_le_two_mul_prodMap_of_nonneg hblk j
  have hadj : (C.toEuclideanLin.toContinuousLinearMap)† =
      Cᴴ.toEuclideanLin.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, toEuclideanLin_conjTranspose_eq_adjoint]
      exact (LinearMap.adjoint_inner_right _ _ _).symm
  have hdiag :
      (fromBlocks A (0 : Matrix p q 𝕜) (0 : Matrix q p 𝕜) B).toEuclideanLin.singularValues =
        ((A.toEuclideanLin.prodMap B.toEuclideanLin).withLpMap 2).singularValues := by
    rw [singularValues_fromBlocks_eq_blockOp]
    congr 1
    exact LinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
      (by simp [ContinuousLinearMap.blockOp_apply, LinearMap.withLpMap])
      (by simp [ContinuousLinearMap.blockOp_apply, LinearMap.withLpMap])
  rw [singularValues_fromBlocks_eq_blockOp, ← hadj, hdiag]
  exact hT

/-- **Hermitian sandwich singular-value inequality (matrix form).** If `X, Y : Matrix n n 𝕜`
satisfy `X.IsHermitian`, `-Y ≤ X`, and `X ≤ Y`, then `Y.PosSemidef` and
`σⱼ(X) ≤ σ_{⌊j/2⌋}(Y)` for every `j : ℕ`. -/
theorem IsHermitian.singularValues_toEuclideanLin_le_div_two_of_neg_le_and_le
    {X Y : Matrix n n 𝕜} (hX : X.IsHermitian) (hneg : -Y ≤ X) (hle : X ≤ Y) :
    Y.PosSemidef ∧
      ∀ j : ℕ, X.toEuclideanLin.singularValues j ≤ Y.toEuclideanLin.singularValues (j / 2) := by
  have hXsa : IsSelfAdjoint X.toEuclideanLin.toContinuousLinearMap := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    exact isSymmetric_toEuclideanLin_iff.mpr hX
  have to_clm_le {U V : Matrix n n 𝕜} (hUV : U ≤ V) :
      U.toEuclideanLin.toContinuousLinearMap ≤ V.toEuclideanLin.toContinuousLinearMap := by
    rw [ContinuousLinearMap.le_def, ← map_sub, ← ContinuousLinearMap.isPositive_toLinearMap_iff _,
      LinearMap.coe_toContinuousLinearMap, ← map_sub]
    exact isPositive_toEuclideanLin_iff.mpr (le_iff.mp hUV)
  have hneg_op : -(Y.toEuclideanLin.toContinuousLinearMap) ≤
      X.toEuclideanLin.toContinuousLinearMap := by
    have h := to_clm_le hneg
    rwa [map_neg] at h
  have hle_op : X.toEuclideanLin.toContinuousLinearMap ≤
      Y.toEuclideanLin.toContinuousLinearMap := to_clm_le hle
  obtain ⟨hY_op, hsv⟩ :=
    ContinuousLinearMap.singularValues_le_div_two_of_neg_le_and_le hXsa hneg_op hle_op
  exact ⟨isPositive_toEuclideanLin_iff.mp
    ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hY_op)), hsv⟩

/-- **Tao's Ky Fan sum inequality (matrix form).** If `fromBlocks A Cᴴ C B` is positive
semidefinite, then `2 * Kₖ(C) ≤ Kₖ(fromBlocks A Cᴴ C B)` for every `k : ℕ`. -/
theorem PosSemidef.two_mul_kyFanSum_toEuclideanLin_le_fromBlocks
    {A : Matrix p p 𝕜} {B : Matrix q q 𝕜} {C : Matrix q p 𝕜}
    (h : (fromBlocks A Cᴴ C B).PosSemidef) (k : ℕ) :
    2 * C.toEuclideanLin.kyFanSum k ≤ (fromBlocks A Cᴴ C B).toEuclideanLin.kyFanSum k := by
  rw [LinearMap.kyFanSum_def, LinearMap.kyFanSum_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    PosSemidef.two_mul_singularValues_toEuclideanLin_le_fromBlocks h j

end BlockMatrixInequalities

end Matrix

namespace UnitarilyInvariantSeminorm

section MatrixSeminorm

variable {𝕜 p q : Type*} [RCLike 𝕜]
  [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- **Tao's inequality for unitarily invariant seminorms (matrix form, lower-left embedding).**
If `fromBlocks A Cᴴ C B` is positive semidefinite, then
`2 * N (fromBlocks 0 0 C 0).toEuclideanLin ≤ N (fromBlocks A Cᴴ C B).toEuclideanLin`. -/
theorem two_mul_map_fromBlocks_zero_le_fromBlocks
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜
      (EuclideanSpace 𝕜 (p ⊕ q)) (EuclideanSpace 𝕜 (p ⊕ q)))
    {A : Matrix p p 𝕜} {B : Matrix q q 𝕜} {C : Matrix q p 𝕜}
    (h : (Matrix.fromBlocks A Cᴴ C B).PosSemidef) :
    2 * N (Matrix.fromBlocks (0 : Matrix p p 𝕜) (0 : Matrix p q 𝕜) C
        (0 : Matrix q q 𝕜)).toEuclideanLin ≤
      N (Matrix.fromBlocks A Cᴴ C B).toEuclideanLin := by
  let Z : Matrix (p ⊕ q) (p ⊕ q) 𝕜 := Matrix.fromBlocks 0 0 C 0
  have hZ_sv (j : ℕ) : Z.toEuclideanLin.singularValues j = C.toEuclideanLin.singularValues j := by
    rw [singularValues_fromBlocks_eq_blockOp]
    simp only [map_zero]
    have hcomp :
        (ContinuousLinearMap.blockOp (0 : EuclideanSpace 𝕜 p →L[𝕜] EuclideanSpace 𝕜 p)
          (0 : EuclideanSpace 𝕜 q →L[𝕜] EuclideanSpace 𝕜 p)
          C.toEuclideanLin.toContinuousLinearMap
          (0 : EuclideanSpace 𝕜 q →L[𝕜] EuclideanSpace 𝕜 q) :
            WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q) →ₗ[𝕜]
              WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q)) =
          (LinearIsometryEquiv.withLpProdComm 2 𝕜 (EuclideanSpace 𝕜 q) (EuclideanSpace 𝕜 p) :
            WithLp 2 (EuclideanSpace 𝕜 q × EuclideanSpace 𝕜 p) →ₗ[𝕜]
              WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q)) ∘ₗ
            ((C.toEuclideanLin.prodMap
              (0 : EuclideanSpace 𝕜 q →ₗ[𝕜] EuclideanSpace 𝕜 p)).withLpMap 2) :=
      LinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by simp [ContinuousLinearMap.blockOp_apply, LinearMap.withLpMap])
        (by simp [ContinuousLinearMap.blockOp_apply, LinearMap.withLpMap])
    rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_prodMap_withLpMap_zero_right]
  have hky (k : ℕ) :
      ((2 : 𝕜) • Z.toEuclideanLin).kyFanSum k ≤
        (Matrix.fromBlocks A Cᴴ C B).toEuclideanLin.kyFanSum k := by
    rw [LinearMap.kyFanSum_smul, show ‖(2 : 𝕜)‖ = (2 : ℝ) by norm_num, LinearMap.kyFanSum_def,
      Finset.mul_sum]
    simp_rw [hZ_sv]
    rw [← Finset.mul_sum, ← LinearMap.kyFanSum_def]
    exact Matrix.PosSemidef.two_mul_kyFanSum_toEuclideanLin_le_fromBlocks h k
  have hN := N.map_le_of_kyFanSum_le hky
  rwa [map_smul_eq_mul N (2 : 𝕜) Z.toEuclideanLin, show ‖(2 : 𝕜)‖ = (2 : ℝ) by norm_num] at hN

/-- **Tao's inequality for unitarily invariant seminorms (matrix form, upper-right embedding).**
If `fromBlocks A Cᴴ C B` is positive semidefinite, then
`2 * N (fromBlocks 0 Cᴴ 0 0).toEuclideanLin ≤ N (fromBlocks A Cᴴ C B).toEuclideanLin`. -/
theorem two_mul_map_fromBlocks_conjTranspose_zero_le_fromBlocks
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜
      (EuclideanSpace 𝕜 (p ⊕ q)) (EuclideanSpace 𝕜 (p ⊕ q)))
    {A : Matrix p p 𝕜} {B : Matrix q q 𝕜} {C : Matrix q p 𝕜}
    (h : (Matrix.fromBlocks A Cᴴ C B).PosSemidef) :
    2 * N (Matrix.fromBlocks (0 : Matrix p p 𝕜) Cᴴ (0 : Matrix q p 𝕜)
        (0 : Matrix q q 𝕜)).toEuclideanLin ≤
      N (Matrix.fromBlocks A Cᴴ C B).toEuclideanLin := by
  have hadj : (Matrix.fromBlocks (0 : Matrix p p 𝕜) Cᴴ (0 : Matrix q p 𝕜)
      (0 : Matrix q q 𝕜)).toEuclideanLin.adjoint =
      (Matrix.fromBlocks (0 : Matrix p p 𝕜) (0 : Matrix p q 𝕜) C
        (0 : Matrix q q 𝕜)).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_conjTranspose]
  have hsame :
      N (Matrix.fromBlocks (0 : Matrix p p 𝕜) Cᴴ (0 : Matrix q p 𝕜)
          (0 : Matrix q q 𝕜)).toEuclideanLin =
        N (Matrix.fromBlocks (0 : Matrix p p 𝕜) (0 : Matrix p q 𝕜) C
          (0 : Matrix q q 𝕜)).toEuclideanLin := by
    refine N.map_eq_of_singularValues_eq ?_
    rw [← hadj, LinearMap.singularValues_adjoint]
  rw [hsame]
  exact two_mul_map_fromBlocks_zero_le_fromBlocks N h

end MatrixSeminorm

end UnitarilyInvariantSeminorm

namespace Matrix

open _root_.Matrix

section Witnesses

/-- **Sharpness witness for Hermitian sandwich doubling.** There exist `2 × 2` matrices `X, Y`
with `X.IsHermitian`, `-Y ≤ X`, and `X ≤ Y` such that `σ₁(Y) < σ₁(X)`, showing that index
halving `⌊j/2⌋` cannot be replaced by `j`. -/
theorem exists_hermitian_sandwich_singularValues_one_lt {𝕜 : Type*} [RCLike 𝕜] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) 𝕜, X.IsHermitian ∧ -Y ≤ X ∧ X ≤ Y ∧
      Y.toEuclideanLin.singularValues 1 < X.toEuclideanLin.singularValues 1 := by
  let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 2], ![2, 0]]
  let Y : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![(4 : 𝕜), 1]
  have hX : X.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hle : X ≤ Y := by
    rw [le_iff]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, -1], ![0, 0]]
    have hfac : Y - X = Bᴴ * B := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, Y, B, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
    rw [hfac]
    exact posSemidef_conjTranspose_mul_self B
  have hneg : -Y ≤ X := by
    rw [le_iff, sub_neg_eq_add]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, 1], ![0, 0]]
    have hfac : X + Y = Bᴴ * B := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, Y, B, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
    rw [hfac]
    exact posSemidef_conjTranspose_mul_self B
  have hσY : Y.toEuclideanLin.singularValues 1 = 1 := by
    let e := EuclideanSpace.basisFun (Fin 2) 𝕜
    have hanti : Antitone fun k : Fin 2 ↦ ‖(![(4 : 𝕜), 1] : Fin 2 → 𝕜) k‖ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have h1 := Matrix.singularValues_toLin_diagonal e ![(4 : 𝕜), 1] (Equiv.refl _) hanti 1
    simpa [Y, toEuclideanLin_eq_toLin_orthonormal] using h1
  have hσX : X.toEuclideanLin.singularValues 1 = 2 := by
    let e := EuclideanSpace.basisFun (Fin 2) 𝕜
    have hgram : Xᴴ * X = Matrix.diagonal (fun _ : Fin 2 ↦ (4 : 𝕜)) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
    have hcomp : X.toEuclideanLin.adjoint ∘ₗ X.toEuclideanLin = (Xᴴ * X).toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]
      exact (toLpLin_mul_same 2 Xᴴ X).symm
    have heig (i : Fin 2) :
        (X.toEuclideanLin.adjoint ∘ₗ X.toEuclideanLin) (e i) = ((4 : ℝ) : 𝕜) • e i := by
      rw [hcomp, hgram, toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_diagonal_apply_self]
      simp [e, EuclideanSpace.basisFun_apply]
      norm_cast
    have hsq := X.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e
      (fun _ _ _ ↦ le_rfl) heig 1
    have hsq_eq : X.toEuclideanLin.singularValues 1 ^ 2 = (2 : ℝ) ^ 2 := by
      simpa using hsq.trans (by norm_num)
    exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (by norm_num)).mp hsq_eq
  refine ⟨X, Y, hX, hneg, hle, ?_⟩
  rw [hσY, hσX]
  norm_num

/-- **Strict refinement witness for Tao's inequality.** With `A = B = 2 • 1` and
`C = diagonal ![1, 0]` in `M₂(𝕜)`, the block matrix `M = fromBlocks A Cᴴ C B` is positive
semidefinite and satisfies strict inequalities `2 * σⱼ(C) < σⱼ(M) < 2 * σⱼ(A ⊕ B)` at both
`j = 0` (`2 < 3 < 4`) and `j = 1` (`0 < 2 < 4`). -/
theorem exists_posSemidef_fromBlocks_strict_tao_refinement {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) 𝕜),
      (fromBlocks A Cᴴ C B).PosSemidef ∧
        2 * C.toEuclideanLin.singularValues 0 <
          (fromBlocks A Cᴴ C B).toEuclideanLin.singularValues 0 ∧
        (fromBlocks A Cᴴ C B).toEuclideanLin.singularValues 0 <
          2 * (fromBlocks A (0 : Matrix (Fin 2) (Fin 2) 𝕜) (0 : Matrix (Fin 2) (Fin 2) 𝕜)
            B).toEuclideanLin.singularValues 0 ∧
        2 * C.toEuclideanLin.singularValues 1 <
          (fromBlocks A Cᴴ C B).toEuclideanLin.singularValues 1 ∧
        (fromBlocks A Cᴴ C B).toEuclideanLin.singularValues 1 <
          2 * (fromBlocks A (0 : Matrix (Fin 2) (Fin 2) 𝕜) (0 : Matrix (Fin 2) (Fin 2) 𝕜)
            B).toEuclideanLin.singularValues 1 := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := (2 : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  let C : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![(1 : 𝕜), 0]
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜 := fromBlocks A Cᴴ C A
  let eL0 : EuclideanSpace 𝕜 (Fin 2 ⊕ Fin 2) := EuclideanSpace.single (Sum.inl 0) 1
  let eL1 : EuclideanSpace 𝕜 (Fin 2 ⊕ Fin 2) := EuclideanSpace.single (Sum.inl 1) 1
  let eR0 : EuclideanSpace 𝕜 (Fin 2 ⊕ Fin 2) := EuclideanSpace.single (Sum.inr 0) 1
  let eR1 : EuclideanSpace 𝕜 (Fin 2 ⊕ Fin 2) := EuclideanSpace.single (Sum.inr 1) 1
  let inv2 : 𝕜 := (((√2 : ℝ)⁻¹ : ℝ) : 𝕜)
  have hinv2_mul : star inv2 * inv2 = ((2⁻¹ : ℝ) : 𝕜) := by
    have hconj : star inv2 = inv2 := by
      rw [RCLike.star_def]
      exact RCLike.conj_ofReal ((√2 : ℝ)⁻¹)
    rw [hconj]
    simp only [inv2, ← RCLike.ofReal_mul]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hinv2_two : inv2 * ((starRingEnd 𝕜) inv2 + (starRingEnd 𝕜) inv2) = 1 := by
    have h1 : (starRingEnd 𝕜) inv2 * inv2 = ((2⁻¹ : ℝ) : 𝕜) := by
      simpa [RCLike.star_def] using hinv2_mul
    calc inv2 * ((starRingEnd 𝕜) inv2 + (starRingEnd 𝕜) inv2)
        = ((starRingEnd 𝕜) inv2 * inv2) * 2 := by ring
      _ = ((2⁻¹ : ℝ) : 𝕜) * ((2 : ℝ) : 𝕜) := by rw [h1]; norm_cast
      _ = 1 := by norm_cast; norm_num
  let wFun : Fin 4 → EuclideanSpace 𝕜 (Fin 2 ⊕ Fin 2) := fun i ↦
    match i with
    | 0 => inv2 • (eL0 + eR0)
    | 1 => eL1
    | 2 => eR1
    | 3 => inv2 • (eL0 - eR0)
  have hwFun_orth : Orthonormal 𝕜 wFun := by
    rw [orthonormal_iff_ite]
    intro i j
    have hsgl (a b : Fin 2 ⊕ Fin 2) :
        ⟪EuclideanSpace.single a (1 : 𝕜), EuclideanSpace.single b (1 : 𝕜)⟫_𝕜 =
          if a = b then 1 else 0 := by
      rw [EuclideanSpace.inner_single_left]
      simp
    fin_cases i <;> fin_cases j <;>
      simp only [wFun, eL0, eL1, eR0, eR1, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hsgl,
        ↓reduceIte, reduceCtorEq, mul_one, mul_zero, add_zero, zero_add, sub_zero, sub_self,
        Fin.mk.injEq, Nat.reduceEqDiff] <;>
      simp [hinv2_two]
  let w : OrthonormalBasis (Fin 4) 𝕜 (EuclideanSpace 𝕜 (Fin 2 ⊕ Fin 2)) :=
    (basisOfOrthonormalOfCardEqFinrank hwFun_orth (by simp)).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hw_eq (i : Fin 4) : w i = wFun i := by
    simp [w, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hML0 : M.toEuclideanLin eL0 = (2 : 𝕜) • eL0 + eR0 := by
    ext k
    rcases k with k | k <;> fin_cases k <;>
      simp [M, A, C, eL0, eR0, toEuclideanLin]
  have hML1 : M.toEuclideanLin eL1 = (2 : 𝕜) • eL1 := by
    ext k
    rcases k with k | k <;> fin_cases k <;>
      simp [M, A, C, eL1, toEuclideanLin]
  have hMR0 : M.toEuclideanLin eR0 = eL0 + (2 : 𝕜) • eR0 := by
    ext k
    rcases k with k | k <;> fin_cases k <;>
      simp [M, A, C, eL0, eR0, toEuclideanLin]
  have hMR1 : M.toEuclideanLin eR1 = (2 : 𝕜) • eR1 := by
    ext k
    rcases k with k | k <;> fin_cases k <;>
      simp [M, A, C, eR1, toEuclideanLin]
  let μ : Fin 4 → ℝ := ![3, 2, 2, 1]
  have hMw (i : Fin 4) : M.toEuclideanLin (w i) = (μ i : 𝕜) • w i := by
    rw [hw_eq i]
    fin_cases i
    · ext k
      simp [wFun, μ, hML0, hMR0, two_smul]
      module
    · ext k
      simp [wFun, μ, hML1, two_smul]
    · ext k
      simp [wFun, μ, hMR1, two_smul]
    · ext k
      simp [-mul_eq_mul_left_iff, wFun, μ, hML0, hMR0, two_smul]
      ring
  have hM_herm : M.IsHermitian := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [M, A, C]
  have hM_symm : M.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hM_herm
  have hM_psd : M.PosSemidef := by
    rw [← isPositive_toEuclideanLin_iff]
    refine ⟨hM_symm, fun x ↦ ?_⟩
    rw [LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis M.toEuclideanLin w hMw x]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
    fin_cases i <;> norm_num [μ]
  have hM_adj : M.toEuclideanLin.adjoint = M.toEuclideanLin :=
    (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp hM_symm
  have hM_gram (i : Fin 4) :
      (M.toEuclideanLin.adjoint ∘ₗ M.toEuclideanLin) (w i) = ((μ i ^ 2 : ℝ) : 𝕜) • w i := by
    rw [hM_adj, LinearMap.comp_apply, hMw i, map_smul, hMw i, smul_smul]
    push_cast
    rw [sq]
  have hμsq_anti : Antitone (fun i : Fin 4 ↦ μ i ^ 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [μ]
  have hM0 : M.toEuclideanLin.singularValues 0 = 3 := by
    have hsq := M.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w hμsq_anti
      hM_gram 0
    have hsq_eq : M.toEuclideanLin.singularValues 0 ^ 2 = (3 : ℝ) ^ 2 := by
      simpa [μ] using hsq
    exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (by norm_num)).mp hsq_eq
  have hM1 : M.toEuclideanLin.singularValues 1 = 2 := by
    have hsq := M.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w hμsq_anti
      hM_gram 1
    have hsq_eq : M.toEuclideanLin.singularValues 1 ^ 2 = (2 : ℝ) ^ 2 := by
      simpa [μ] using hsq
    exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (by norm_num)).mp hsq_eq
  have hC0 : C.toEuclideanLin.singularValues 0 = 1 := by
    let e := EuclideanSpace.basisFun (Fin 2) 𝕜
    have hanti : Antitone fun k : Fin 2 ↦ ‖(![(1 : 𝕜), 0] : Fin 2 → 𝕜) k‖ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have h := Matrix.singularValues_toLin_diagonal e ![(1 : 𝕜), 0] (Equiv.refl _) hanti 0
    simpa [C, toEuclideanLin_eq_toLin_orthonormal] using h
  have hC1 : C.toEuclideanLin.singularValues 1 = 0 := by
    let e := EuclideanSpace.basisFun (Fin 2) 𝕜
    have hanti : Antitone fun k : Fin 2 ↦ ‖(![(1 : 𝕜), 0] : Fin 2 → 𝕜) k‖ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have h := Matrix.singularValues_toLin_diagonal e ![(1 : 𝕜), 0] (Equiv.refl _) hanti 1
    simpa [C, toEuclideanLin_eq_toLin_orthonormal] using h
  have hD_diag :
      fromBlocks A (0 : Matrix (Fin 2) (Fin 2) 𝕜) (0 : Matrix (Fin 2) (Fin 2) 𝕜) A =
        Matrix.diagonal (fun _ : Fin 2 ⊕ Fin 2 ↦ (2 : 𝕜)) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [A]
  have hD_sv (k : Fin 4) :
      (fromBlocks A (0 : Matrix (Fin 2) (Fin 2) 𝕜) (0 : Matrix (Fin 2) (Fin 2) 𝕜)
        A).toEuclideanLin.singularValues k = 2 := by
    let e := EuclideanSpace.basisFun (Fin 2 ⊕ Fin 2) 𝕜
    let π : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
      (finCongr (by norm_num : 4 = 2 + 2)).trans finSumFinEquiv.symm
    have hanti : Antitone fun k : Fin 4 ↦ ‖(2 : 𝕜)‖ := fun _ _ _ ↦ le_rfl
    have h := Matrix.singularValues_toLin_diagonal e (fun _ : Fin 2 ⊕ Fin 2 ↦ (2 : 𝕜)) π hanti k
    rw [← toEuclideanLin_eq_toLin_orthonormal, ← hD_diag] at h
    simpa using h
  have h0 : (fromBlocks A (0 : Matrix (Fin 2) (Fin 2) 𝕜)
      (0 : Matrix (Fin 2) (Fin 2) 𝕜) A).toEuclideanLin.singularValues 0 = 2 := hD_sv 0
  have h1 : (fromBlocks A (0 : Matrix (Fin 2) (Fin 2) 𝕜)
      (0 : Matrix (Fin 2) (Fin 2) 𝕜) A).toEuclideanLin.singularValues 1 = 2 := hD_sv 1
  refine ⟨A, A, C, hM_psd, ?_, ?_, ?_, ?_⟩
  · rw [hC0, hM0]; norm_num
  · rw [hM0, h0]; norm_num
  · rw [hC1, hM1]; norm_num
  · rw [hM1, h1]; norm_num

end Witnesses

end Matrix

end PaperLib

