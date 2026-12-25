module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Data.Matrix.Block
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.BlockPolarReduction
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.PowerConcavity
import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Block Resolvent Compression and Audenaert Schatten-Norm Inequalities

This module proves the block-matrix resolvent compression eigenvalue and trace bounds and the
Audenaert block-matrix Schatten `p`-norm inequalities for `p ∈ [1, 2]` and `p ∈ [2, 3]` over an
`RCLike` scalar field `𝕜` under standard Lean axioms.

## Main results

- `PaperLib.Matrix.PosDef.eigenvalues₀_inv_add_mul_add_ge`: Courant–Fischer lower bound for the
  eigenvalues of `(R + D)^(1/2) (R⁻¹ + D) (R + D)^(1/2)`.
- `PaperLib.Matrix.PosDef.re_trace_neg_fromBlocks_add_smul_one_inv₁₂_mul_le`: off-diagonal block
  resolvent trace bound for `fromBlocks (P + s • 1) (t • Q) (t • Qᴴ) (R + s • 1)`.
- `PaperLib.Matrix.PosSemidef.schattenNorm_rpow_fromBlocks_le_of_mem_Icc_one_two`: Audenaert
  inequality for `1 ≤ p ≤ 2`.
- `PaperLib.Matrix.PosSemidef.le_schattenNorm_rpow_fromBlocks_of_mem_Icc_two_three`: Audenaert
  inequality for `2 ≤ p ≤ 3`.

## References

* K. M. R. Audenaert, *A norm compression inequality for block partitioned positive semidefinite
  matrices*, Linear Algebra Appl. 413(1):155–176, 2006.
* R. Bhatia, *Matrix Analysis*, Springer, 1997.
* Xing Li, Bin Zhou, *A negative exponent range for Audenaert's complementary McCarthy trace
  inequality*, arXiv:2608.20937 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology _root_.Matrix
open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder NNReal

namespace PaperLib.Matrix

/-! ### Private Linear Algebra, Inner Product, and Eigenvalue Helpers -/

section Helpers

private lemma posDef_fromBlocks_diag {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero,
    hA.isHermitian.eq, hD.isHermitian.eq], fun v hv ↦ ?_⟩
  have hmul : (fromBlocks A 0 0 D) *ᵥ v =
      Sum.elim (A *ᵥ (v ∘ Sum.inl)) (D *ᵥ (v ∘ Sum.inr)) := by
    rw [← Sum.elim_comp_inl_inr v, fromBlocks_mulVec]; simp [zero_mulVec]
  have hstar : star v = Sum.elim (star (v ∘ Sum.inl)) (star (v ∘ Sum.inr)) := by
    ext (i | j) <;> rfl
  have hdot : ∀ (u x : m → 𝕜) (w y : n → 𝕜),
      Sum.elim u w ⬝ᵥ Sum.elim x y = u ⬝ᵥ x + w ⬝ᵥ y := fun _ _ _ _ ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hmul, hstar, hdot]
  by_cases hl : v ∘ Sum.inl = 0
  · have hr : v ∘ Sum.inr ≠ 0 := fun hr ↦ hv <| funext fun
      | Sum.inl i => congrFun hl i
      | Sum.inr j => congrFun hr j
    simpa [hl] using hD.dotProduct_mulVec_pos hr
  · exact lt_of_lt_of_le (hA.dotProduct_mulVec_pos hl)
      (le_add_of_nonneg_right (hD.posSemidef.dotProduct_mulVec_nonneg _))

private lemma posSemidef_re_trace_mul_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  have hsqrt_herm : (CFC.sqrt B).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hsand : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    simpa only [hsqrt_herm.eq] using hA.conjTranspose_mul_mul_same (CFC.sqrt B)
  rw [← hB.trace_sqrt_mul_mul_sqrt A]
  simpa only [map_zero] using (RCLike.le_iff_re_im.mp hsand.trace_nonneg).1

variable {𝕜 n : Type*} [RCLike 𝕜]

private lemma isHermitian_real_smul (c : ℝ) {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (c • A).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

variable [Fintype n]

private lemma vecMulVec_self_star_mul_mul (u : EuclideanSpace 𝕜 n) (M : Matrix n n 𝕜) :
    vecMulVec u.ofLp (star u.ofLp) * M * vecMulVec u.ofLp (star u.ofLp) =
      (star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)) • vecMulVec u.ofLp (star u.ofLp) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable [DecidableEq n]

private lemma toEuclideanLin_real_smul (c : ℝ) (A : Matrix n n 𝕜) :
    (c • A).toEuclideanLin = (c : 𝕜) • A.toEuclideanLin := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c A, map_smul]

private lemma inner_toEuclideanLin_eq_star_dotProduct (A : Matrix n n 𝕜)
    (x y : EuclideanSpace 𝕜 n) :
    ⟪x, A.toEuclideanLin y⟫_𝕜 = star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪x.ofLp i, (A *ᵥ y.ofLp) i⟫_𝕜 = star (x.ofLp i) * (A *ᵥ y.ofLp) i
  rw [RCLike.inner_apply, mul_comm, RCLike.star_def]

private lemma re_inner_apply_self_eq_symm (A : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 = RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  rw [← inner_conj_symm, RCLike.conj_re]

private lemma isHermitian_posSemidef_of_re_inner_nonneg {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (h : ∀ x : EuclideanSpace 𝕜 n, 0 ≤ RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜) : A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]; refine ⟨hA, fun x ↦ ?_⟩
  let y : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
  have hxy : star x ⬝ᵥ (A *ᵥ x) = ⟪y, A.toEuclideanLin y⟫_𝕜 := by
    simpa [y] using (inner_toEuclideanLin_eq_star_dotProduct A y y).symm
  exact RCLike.nonneg_iff.mpr ⟨hxy ▸ h y, hA.im_star_dotProduct_mulVec_self x⟩

private lemma loewner_le_of_re_inner_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ x : EuclideanSpace 𝕜 n,
      RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 ≤ RCLike.re ⟪x, B.toEuclideanLin x⟫_𝕜) : A ≤ B := by
  rw [Matrix.le_iff]
  refine isHermitian_posSemidef_of_re_inner_nonneg (hB.sub hA) fun x ↦ ?_
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub, sub_nonneg]; exact h x

private lemma re_inner_toEuclideanLin_real_eq_inner {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (x : EuclideanSpace 𝕜 n) :
    ((RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 : ℝ) : 𝕜) = ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  apply RCLike.ext
  · simp
  · simp only [RCLike.ofReal_im, inner_toEuclideanLin_eq_star_dotProduct]
    exact (hA.im_star_dotProduct_mulVec_self x.ofLp).symm

private lemma vecMulVec_self_star_toEuclideanLin (u x : EuclideanSpace 𝕜 n) :
    (vecMulVec u.ofLp (star u.ofLp)).toEuclideanLin x = ⟪u, x⟫_𝕜 • u := by
  apply WithLp.ofLp_injective 2; ext i
  change ((vecMulVec u.ofLp (star u.ofLp)) *ᵥ x.ofLp) i = (⟪u, x⟫_𝕜 • u).ofLp i
  simp only [mulVec, vecMulVec_apply, dotProduct, PiLp.smul_apply, smul_eq_mul,
    Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.star_def]; ring

private lemma re_inner_vecMulVec_self_star (u x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, (vecMulVec u.ofLp (star u.ofLp)).toEuclideanLin x⟫_𝕜 = ‖⟪u, x⟫_𝕜‖ ^ 2 := by
  rw [vecMulVec_self_star_toEuclideanLin, inner_smul_right, mul_comm,
    ← inner_conj_symm x u, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma eigenvalues₀_smul_pos {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {s : ℝ} (hs : 0 < s) (k : Fin (Fintype.card n)) :
    (isHermitian_real_smul s hA).eigenvalues₀ k = s * hA.eigenvalues₀ k := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set w := hT.eigenvectorBasis finrank_euclideanSpace
  have hw : ∀ i, (s • A).toEuclideanLin (w i) =
      ((s * hA.eigenvalues₀ i : ℝ) : 𝕜) • w i := fun i ↦ by
    rw [toEuclideanLin_real_smul, LinearMap.smul_apply,
      hT.apply_eigenvectorBasis finrank_euclideanSpace i, IsHermitian.eigenvalues₀,
      smul_smul, RCLike.ofReal_mul]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_real_smul s hA)) finrank_euclideanSpace
    w.toBasis
    (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hs.le) hw) k

private lemma eigenvalues₀_sub_smul_one {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (c : ℝ) (k : Fin (Fintype.card n)) :
    (hA.sub (isHermitian_real_smul c isHermitian_one)).eigenvalues₀ k =
      hA.eigenvalues₀ k - c := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set w := hT.eigenvectorBasis finrank_euclideanSpace
  have hw : ∀ i, (A - c • (1 : Matrix n n 𝕜)).toEuclideanLin (w i) =
      ((hA.eigenvalues₀ i - c : ℝ) : 𝕜) • w i := fun i ↦ by
    rw [map_sub, toEuclideanLin_real_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      show (1 : Matrix n n 𝕜).toEuclideanLin = LinearMap.id from toLpLin_one 2,
      LinearMap.id_apply, hT.apply_eigenvectorBasis finrank_euclideanSpace i,
      IsHermitian.eigenvalues₀, RCLike.ofReal_sub, sub_smul]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (hA.sub (isHermitian_real_smul c isHermitian_one)))
    finrank_euclideanSpace w.toBasis
    (fun _ _ hij ↦ sub_le_sub_right (hA.eigenvalues₀_antitone hij) c) hw)
    k

private lemma eigenvalues₀_posDef_inv_rev {A : Matrix n n 𝕜} (hA : A.PosDef)
    (k : Fin (Fintype.card n)) :
    hA.inv.isHermitian.eigenvalues₀ k = (hA.isHermitian.eigenvalues₀ k.rev)⁻¹ := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let w := b.reindex Fin.revPerm
  let _ : Invertible A := hA.isUnit.invertible
  have hpos : ∀ i, 0 < hA.isHermitian.eigenvalues₀ i := fun i ↦ by
    rw [← hA.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hA.eigenvalues_pos _
  have hw : ∀ i, A⁻¹.toEuclideanLin (w i) =
      (((hA.isHermitian.eigenvalues₀ i.rev)⁻¹ : ℝ) : 𝕜) • w i := fun i ↦ by
    have hev : A.toEuclideanLin (w i) = ((hA.isHermitian.eigenvalues₀ i.rev : ℝ) : 𝕜) • w i := by
      simp only [w, b, OrthonormalBasis.reindex_apply, IsHermitian.eigenvalues₀]
      exact hT.apply_eigenvectorBasis finrank_euclideanSpace i.rev
    have hinv_eq : A⁻¹.toEuclideanLin (A.toEuclideanLin (w i)) = w i := by
      change (A⁻¹.toEuclideanLin ∘ₗ A.toEuclideanLin) (w i) = w i
      rw [toEuclideanLin, ← toLpLin_mul_same, Matrix.inv_mul_of_invertible, toLpLin_one,
        LinearMap.id_apply]
    have h1 := congrArg A⁻¹.toEuclideanLin hev
    rw [map_smul, hinv_eq] at h1
    have h2 := congrArg (fun x ↦ (((hA.isHermitian.eigenvalues₀ i.rev)⁻¹ : ℝ) : 𝕜) • x) h1
    rw [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ (hpos i.rev).ne', RCLike.ofReal_one,
      one_smul] at h2
    exact h2.symm
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hA.inv.isHermitian) finrank_euclideanSpace w.toBasis
    (fun _ _ hij ↦ inv_anti₀ (hpos _) (hA.isHermitian.eigenvalues₀_antitone (Fin.rev_anti hij)))
    hw) k

private lemma inv_sqrt_mul_inv_sqrt_eq_inv {X : Matrix n n 𝕜} (hX : X.PosDef) :
    (CFC.sqrt X)⁻¹ * (CFC.sqrt X)⁻¹ = X⁻¹ := by
  let _ : Invertible (CFC.sqrt X) := ((isUnit_iff_isUnit_det _).mpr hX.isUnit_det_sqrt).invertible
  symm; refine Matrix.inv_eq_left_inv ?_
  calc ((CFC.sqrt X)⁻¹ * (CFC.sqrt X)⁻¹) * X
      = (CFC.sqrt X)⁻¹ * ((CFC.sqrt X)⁻¹ * (CFC.sqrt X * CFC.sqrt X)) := by
        rw [CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg, Matrix.mul_assoc]
    _ = (CFC.sqrt X)⁻¹ * (((CFC.sqrt X)⁻¹ * CFC.sqrt X) * CFC.sqrt X) := by
        rw [Matrix.mul_assoc (CFC.sqrt X)⁻¹]
    _ = 1 := by simp [Matrix.inv_mul_of_invertible]

private lemma trace_inv_posDef_eq_sum {A : Matrix n n 𝕜} (hA : A.PosDef) :
    RCLike.re A⁻¹.trace = ∑ k : Fin (Fintype.card n), (hA.isHermitian.eigenvalues₀ k)⁻¹ := by
  rw [hA.inv.isHermitian.trace_eq_sum_eigenvalues, map_sum]; simp_rw [RCLike.ofReal_re]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  refine (Fintype.sum_equiv e (fun k ↦ hA.inv.isHermitian.eigenvalues₀ k) _ fun k ↦
    (hA.inv.isHermitian.eigenvalues_apply_equivOfCardEq k).symm).symm.trans
    (Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by
      rw [Fin.revPerm_apply, eigenvalues₀_posDef_inv_rev hA])

end Helpers

/-! ### Courant–Fischer Eigenvalue Bound for `(R + D)(R⁻¹ + D)` -/

/-- Courant–Fischer lower bound for the eigenvalues of
`(R + D)^(1/2) (R⁻¹ + D) (R + D)^(1/2)`. -/
theorem PosDef.eigenvalues₀_inv_add_mul_add_ge {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {R D : Matrix n n 𝕜} (hR : R.PosDef) (hD : D.PosSemidef)
    (k : Fin (Fintype.card n)) :
    (1 + hD.isHermitian.eigenvalues₀ k) ^ 2 ≤
      (isHermitian_sqrt_mul_mul_sqrt (R + D)
        (hR.inv.add_posSemidef hD).isHermitian).eigenvalues₀ k := by
  set μ : ℝ := hD.isHermitian.eigenvalues₀ k
  have hμ_nonneg : 0 ≤ μ := hD.eigenvalues₀_nonneg k
  set X₀ : Matrix n n 𝕜 := R + D
  set Y₀ : Matrix n n 𝕜 := R⁻¹ + D
  set W₀ : Matrix n n 𝕜 := CFC.sqrt X₀ * Y₀ * CFC.sqrt X₀
  have hX₀ : X₀.PosDef := hR.add_posSemidef hD
  have hY₀ : Y₀.PosDef := hR.inv.add_posSemidef hD
  have hW₀ : W₀.IsHermitian := isHermitian_sqrt_mul_mul_sqrt X₀ hY₀.isHermitian
  have hW₀_symm : W₀.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hW₀
  have hTD : D.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hD.isHermitian
  set b := hTD.eigenvectorBasis finrank_euclideanSpace
  set V : Submodule 𝕜 (EuclideanSpace 𝕜 n) := b.spanIndices ↑(Finset.Iic k)
  have hV_dim : Module.finrank 𝕜 V = (k : ℕ) + 1 := by rw [b.finrank_spanIndices, Fin.card_Iic]
  set P_V : Matrix n n 𝕜 := ∑ i ∈ Finset.Iic k, vecMulVec (b i).ofLp (star (b i).ofLp)
  have hP_V_psd : P_V.PosSemidef := Finset.sum_induction _ Matrix.PosSemidef
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) _root_.Matrix.PosSemidef.zero
    fun i _ ↦ posSemidef_vecMulVec_self_star _
  have hP_V_quad (z : EuclideanSpace 𝕜 n) :
      RCLike.re ⟪z, P_V.toEuclideanLin z⟫_𝕜 = ∑ i ∈ Finset.Iic k, ‖b.repr z i‖ ^ 2 := by
    rw [map_sum, LinearMap.sum_apply, inner_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [re_inner_vecMulVec_self_star, b.repr_apply_apply]
  have hμPV_le_D : μ • P_V ≤ D := by
    refine loewner_le_of_re_inner_le (isHermitian_real_smul μ hP_V_psd.isHermitian)
      hD.isHermitian fun z ↦ ?_
    rw [toEuclideanLin_real_smul, LinearMap.smul_apply, inner_smul_right, RCLike.re_ofReal_mul,
      hP_V_quad z, ← re_inner_apply_self_eq_symm D z,
      hTD.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace z, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
      (hD.isHermitian.eigenvalues₀_antitone (Finset.mem_Iic.mp hi)) (sq_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
        mul_nonneg (hD.eigenvalues₀_nonneg i) (sq_nonneg _))
  set S_inv : Matrix n n 𝕜 := (CFC.sqrt X₀)⁻¹
  have hS_inv_herm : S_inv.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X₀)).isHermitian.inv
  let _ : Invertible (CFC.sqrt X₀) := ((isUnit_iff_isUnit_det _).mpr hX₀.isUnit_det_sqrt).invertible
  have hS_inv_mul : S_inv * CFC.sqrt X₀ = 1 := Matrix.inv_mul_of_invertible (CFC.sqrt X₀)
  have hS_mul_inv : CFC.sqrt X₀ * S_inv = 1 := Matrix.mul_inv_of_invertible (CFC.sqrt X₀)
  have hS_inv_inj : Function.Injective S_inv.toEuclideanLin := fun x y hxy ↦ by
    have h1 := congrArg (CFC.sqrt X₀).toEuclideanLin hxy
    change ((CFC.sqrt X₀).toEuclideanLin ∘ₗ S_inv.toEuclideanLin) x =
      ((CFC.sqrt X₀).toEuclideanLin ∘ₗ S_inv.toEuclideanLin) y at h1
    simpa only [toEuclideanLin, ← toLpLin_mul_same, hS_mul_inv, toLpLin_one,
      LinearMap.id_apply] using h1
  set S_sub : Submodule 𝕜 (EuclideanSpace 𝕜 n) := V.map S_inv.toEuclideanLin
  have hS_dim : Module.finrank 𝕜 S_sub = (k : ℕ) + 1 := by
    rw [← (Submodule.equivMapOfInjective S_inv.toEuclideanLin hS_inv_inj V).finrank_eq, hV_dim]
  obtain ⟨x, hxS, hx1, hx_le⟩ :=
    hW₀_symm.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace k S_sub hS_dim
  obtain ⟨v, hvV, hvx⟩ := Submodule.mem_map.mp hxS
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, map_zero] at hvx; rw [← hvx, norm_zero] at hx1; exact zero_ne_one hx1
  set r : ℝ := ‖v‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hv_ne
  set u : EuclideanSpace 𝕜 n := ((r⁻¹ : ℝ) : 𝕜) • v
  have huV : u ∈ V := V.smul_mem _ hvV
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu1; exact zero_ne_one hu1
  have hv_eq : v = (r : 𝕜) • u := by
    simp only [u, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
      RCLike.ofReal_one, one_smul]
  have hx_eq : x = (r : 𝕜) • S_inv.toEuclideanLin u := by rw [← hvx, hv_eq, map_smul]
  have hTu_norm_sq_re : ‖S_inv.toEuclideanLin u‖ ^ 2 = RCLike.re ⟪u, X₀⁻¹.toEuclideanLin u⟫_𝕜 := by
    have h1 := S_inv.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n 𝕜) u
    dsimp only [toEuclideanLin] at h1
    rw [hS_inv_herm.eq, Matrix.mul_one, show S_inv * S_inv = X₀⁻¹ from inv_sqrt_mul_inv_sqrt_eq_inv
      hX₀, toLpLin_one, LinearMap.id_apply] at h1
    have h2 : ((‖S_inv.toEuclideanLin u‖ ^ 2 : ℝ) : 𝕜) = ⟪u, X₀⁻¹.toEuclideanLin u⟫_𝕜 := by
      rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]; exact h1
    simpa only [RCLike.ofReal_re] using congrArg RCLike.re h2
  have hr_sq_mul : r ^ 2 * RCLike.re ⟪u, X₀⁻¹.toEuclideanLin u⟫_𝕜 = 1 := by
    have hnorm : ‖x‖ = r * ‖S_inv.toEuclideanLin u‖ := by
      rw [hx_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
    rw [← hTu_norm_sq_re, ← mul_pow, ← hnorm, hx1, one_pow]
  have hX₀_inv_den_pos : 0 < RCLike.re ⟪u, X₀⁻¹.toEuclideanLin u⟫_𝕜 := by
    rw [inner_toEuclideanLin_eq_star_dotProduct]
    exact hX₀.inv.re_dotProduct_pos fun h0 ↦ hu_ne (WithLp.ofLp_injective 2 h0)
  have hW₀x_eq : RCLike.re ⟪W₀.toEuclideanLin x, x⟫_𝕜 =
      RCLike.re ⟪u, Y₀.toEuclideanLin u⟫_𝕜 / RCLike.re ⟪u, X₀⁻¹.toEuclideanLin u⟫_𝕜 := by
    have hW₀_conj : S_invᴴ * W₀ * S_inv = Y₀ := by
      rw [hS_inv_herm.eq, show S_inv * (CFC.sqrt X₀ * Y₀ * CFC.sqrt X₀) * S_inv =
        (S_inv * CFC.sqrt X₀) * Y₀ * (CFC.sqrt X₀ * S_inv) by simp only [Matrix.mul_assoc],
        hS_inv_mul, hS_mul_inv, Matrix.one_mul, Matrix.mul_one]
    have hx_inner : ⟪W₀.toEuclideanLin x, x⟫_𝕜 =
        ((r ^ 2 : ℝ) : 𝕜) * ⟪u, Y₀.toEuclideanLin u⟫_𝕜 := by
      rw [hW₀_symm x x, hx_eq]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, map_smul]
      rw [inner_toEuclideanLin_toEuclideanLin, hW₀_conj, RCLike.ofReal_pow]; ring
    have hx_re : RCLike.re ⟪W₀.toEuclideanLin x, x⟫_𝕜 =
        r ^ 2 * RCLike.re ⟪u, Y₀.toEuclideanLin u⟫_𝕜 := by
      simpa only [RCLike.re_ofReal_mul] using congrArg RCLike.re hx_inner
    rw [hx_re, eq_div_iff hX₀_inv_den_pos.ne']
    calc r ^ 2 * RCLike.re ⟪u, Y₀.toEuclideanLin u⟫_𝕜 * RCLike.re ⟪u, X₀⁻¹.toEuclideanLin u⟫_𝕜
        = (r ^ 2 * RCLike.re ⟪u, X₀⁻¹.toEuclideanLin u⟫_𝕜) *
            RCLike.re ⟪u, Y₀.toEuclideanLin u⟫_𝕜 := by ring
      _ = RCLike.re ⟪u, Y₀.toEuclideanLin u⟫_𝕜 := by rw [hr_sq_mul, one_mul]
  set P_u : Matrix n n 𝕜 := vecMulVec u.ofLp (star u.ofLp)
  have hP_u_psd : P_u.PosSemidef := posSemidef_vecMulVec_self_star _
  have hP_u_le_P_V : P_u ≤ P_V := by
    refine loewner_le_of_re_inner_le hP_u_psd.isHermitian hP_V_psd.isHermitian fun z ↦ ?_
    rw [re_inner_vecMulVec_self_star, hP_V_quad z]
    have hu_repr : u = ∑ i ∈ Finset.Iic k, b.repr u i • b i := by
      conv_lhs => rw [← b.sum_repr u]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic k))]
      intro i _ hi; rw [b.repr_eq_zero_of_mem_spanIndices huV (by simpa using hi), zero_smul]
    have hinner_u : ⟪u, z⟫_𝕜 = ∑ i ∈ Finset.Iic k, star (b.repr u i) * ⟪b i, z⟫_𝕜 := by
      conv_lhs => rw [hu_repr]
      rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, RCLike.star_def]
    have hu_parseval : ∑ i ∈ Finset.Iic k, ‖b.repr u i‖ ^ 2 = 1 := by
      have htot := b.sum_sq_norm_inner_right u
      simp_rw [← b.repr_apply_apply] at htot; rw [hu1, one_pow] at htot
      rw [← htot, Finset.sum_subset (Finset.subset_univ (Finset.Iic k))]
      intro i _ hi
      rw [b.repr_eq_zero_of_mem_spanIndices huV (by simpa using hi), norm_zero,
        zero_pow two_ne_zero]
    have hnorm_le : ‖⟪u, z⟫_𝕜‖ ≤ ∑ i ∈ Finset.Iic k, ‖b.repr u i‖ * ‖⟪b i, z⟫_𝕜‖ := by
      rw [hinner_u]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul, norm_star])
    calc ‖⟪u, z⟫_𝕜‖ ^ 2
        ≤ (∑ i ∈ Finset.Iic k, ‖b.repr u i‖ * ‖⟪b i, z⟫_𝕜‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ (∑ i ∈ Finset.Iic k, ‖b.repr u i‖ ^ 2) * (∑ i ∈ Finset.Iic k, ‖⟪b i, z⟫_𝕜‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.Iic k) (fun i ↦ ‖b.repr u i‖)
            (fun i ↦ ‖⟪b i, z⟫_𝕜‖)
      _ = ∑ i ∈ Finset.Iic k, ‖b.repr z i‖ ^ 2 := by
          simp_rw [hu_parseval, one_mul, b.repr_apply_apply]
  have hμPu_le_D : μ • P_u ≤ D :=
    (smul_le_smul_of_nonneg_left hP_u_le_P_V hμ_nonneg).trans hμPV_le_D
  have hR_Pu_pd : (R + μ • P_u).PosDef := hR.add_posSemidef (hP_u_psd.smul hμ_nonneg)
  have hX₀_inv_le : X₀⁻¹ ≤ (R + μ • P_u)⁻¹ := hR_Pu_pd.inv_le_inv (add_le_add_right hμPu_le_D R)
  have hY₀_ge : R⁻¹ + μ • P_u ≤ Y₀ := add_le_add_right hμPu_le_D R⁻¹
  set α : ℝ := RCLike.re ⟪u, R⁻¹.toEuclideanLin u⟫_𝕜
  have hα_pos : 0 < α := by
    rw [show α = RCLike.re (star u.ofLp ⬝ᵥ (R⁻¹ *ᵥ u.ofLp)) from by
      simp [α, inner_toEuclideanLin_eq_star_dotProduct]]
    exact hR.inv.re_dotProduct_pos fun h0 ↦ hu_ne (WithLp.ofLp_injective 2 h0)
  have huPu : RCLike.re ⟪u, P_u.toEuclideanLin u⟫_𝕜 = 1 := by
    simp only [P_u, re_inner_vecMulVec_self_star, inner_self_eq_norm_sq_to_K, hu1]; norm_num
  have hY₀_lb : α + μ ≤ RCLike.re ⟪u, Y₀.toEuclideanLin u⟫_𝕜 := by
    have hdiff := (Matrix.le_iff.mp hY₀_ge).re_dotProduct_nonneg u.ofLp
    rw [← inner_toEuclideanLin_eq_star_dotProduct, map_sub, map_add, map_add,
      toEuclideanLin_real_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, inner_sub_right, inner_add_right, inner_add_right,
      inner_smul_right, map_sub, map_add, map_add, RCLike.re_ofReal_mul, huPu,
      mul_one, sub_nonneg] at hdiff
    dsimp only [Y₀, α]; rw [map_add, LinearMap.add_apply, inner_add_right, map_add]; exact hdiff
  set denom : ℝ := 1 + μ * α
  have hdenom_pos : 0 < denom := by positivity
  set B_inv : Matrix n n 𝕜 := R⁻¹ - (μ / denom) • (R⁻¹ * P_u * R⁻¹)
  have hR_Pu_inv_eq : (R + μ • P_u)⁻¹ = B_inv := by
    let _ : Invertible R := hR.isUnit.invertible
    refine Matrix.inv_eq_right_inv ?_
    have hPu_Rinv_Pu : P_u * R⁻¹ * P_u = (α : 𝕜) • P_u := by
      rw [vecMulVec_self_star_mul_mul, ← inner_toEuclideanLin_eq_star_dotProduct,
        re_inner_toEuclideanLin_real_eq_inner hR.inv.isHermitian]
    have hcoeff : μ - μ / denom - μ * (μ / denom) * α = 0 := by
      field_simp [hdenom_pos.ne']; simp only [denom]; ring
    have hexpand : (R + μ • P_u) * (R⁻¹ - (μ / denom) • (R⁻¹ * P_u * R⁻¹)) =
        R * R⁻¹ - (μ / denom) • ((R * R⁻¹) * P_u * R⁻¹) +
          μ • (P_u * R⁻¹) - (μ * (μ / denom)) • ((P_u * R⁻¹ * P_u) * R⁻¹) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      module
    rw [hexpand, Matrix.mul_inv_of_invertible, Matrix.one_mul, hPu_Rinv_Pu, Matrix.smul_mul,
      ← RCLike.real_smul_eq_coe_smul]
    have hcomb : (1 : Matrix n n 𝕜) - (μ / denom) • (P_u * R⁻¹) + μ • (P_u * R⁻¹) -
        (μ * (μ / denom)) • α • (P_u * R⁻¹) =
        1 + (μ - μ / denom - μ * (μ / denom) * α) • (P_u * R⁻¹) := by module
    rw [hcomb, hcoeff, zero_smul, add_zero]
  have hRinv_Pu_Rinv_inner : RCLike.re ⟪u, (R⁻¹ * P_u * R⁻¹).toEuclideanLin u⟫_𝕜 = α ^ 2 := by
    have h1 : ⟪u, (R⁻¹ * P_u * R⁻¹).toEuclideanLin u⟫_𝕜 =
        ⟪R⁻¹.toEuclideanLin u, P_u.toEuclideanLin (R⁻¹.toEuclideanLin u)⟫_𝕜 := by
      nth_rewrite 1 [← hR.inv.isHermitian.eq]; rw [inner_toEuclideanLin_toEuclideanLin]
    rw [h1, vecMulVec_self_star_toEuclideanLin, inner_smul_right,
      ← inner_conj_symm (R⁻¹.toEuclideanLin u) u,
      ← re_inner_toEuclideanLin_real_eq_inner hR.inv.isHermitian u]
    simp [α, RCLike.conj_ofReal, sq]
  have hX₀_inv_ub : RCLike.re ⟪u, X₀⁻¹.toEuclideanLin u⟫_𝕜 ≤ (α⁻¹ + μ)⁻¹ := by
    have hdiff := (Matrix.le_iff.mp hX₀_inv_le).re_dotProduct_nonneg u.ofLp
    rw [← inner_toEuclideanLin_eq_star_dotProduct, map_sub, LinearMap.sub_apply, inner_sub_right,
      map_sub, sub_nonneg, hR_Pu_inv_eq] at hdiff
    have hBinv_val : RCLike.re ⟪u, B_inv.toEuclideanLin u⟫_𝕜 = α - (μ / denom) * α ^ 2 := by
      rw [map_sub, toEuclideanLin_real_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        inner_sub_right, inner_smul_right, map_sub, RCLike.re_ofReal_mul, hRinv_Pu_Rinv_inner]
    have hEq_inv : α - (μ / denom) * α ^ 2 = (α⁻¹ + μ)⁻¹ := by
      have hαinv : α⁻¹ + μ ≠ 0 := by positivity
      field_simp [hdenom_pos.ne', hα_pos.ne', hαinv]; simp only [denom]; ring
    rwa [hBinv_val, hEq_inv] at hdiff
  have hdiv_ge : (α + μ) * (α⁻¹ + μ) ≤
      RCLike.re ⟪u, Y₀.toEuclideanLin u⟫_𝕜 / RCLike.re ⟪u, X₀⁻¹.toEuclideanLin u⟫_𝕜 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hY₀_lb ((le_inv_comm₀ hX₀_inv_den_pos
      (add_pos_of_pos_of_nonneg (inv_pos.mpr hα_pos) hμ_nonneg)).mp hX₀_inv_ub)
      (by positivity) (by linarith)
  have htwo_le : 2 ≤ α + α⁻¹ := by
    have hmul : 2 * α ≤ α ^ 2 + 1 := by linarith [sq_nonneg (α - 1)]
    have h := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hα_pos.le)
    field_simp [hα_pos.ne'] at h ⊢; linarith
  have hprod_ge : (1 + μ) ^ 2 ≤ (α + μ) * (α⁻¹ + μ) := by
    rw [show (α + μ) * (α⁻¹ + μ) = 1 + μ * (α + α⁻¹) + μ ^ 2 by field_simp [hα_pos.ne']; ring]
    nlinarith [mul_le_mul_of_nonneg_left htwo_le hμ_nonneg]
  calc (1 + μ) ^ 2 ≤ (α + μ) * (α⁻¹ + μ) := hprod_ge
    _ ≤ RCLike.re ⟪u, Y₀.toEuclideanLin u⟫_𝕜 / RCLike.re ⟪u, X₀⁻¹.toEuclideanLin u⟫_𝕜 := hdiv_ge
    _ = RCLike.re ⟪W₀.toEuclideanLin x, x⟫_𝕜 := hW₀x_eq.symm
    _ ≤ hW₀.eigenvalues₀ k := hx_le

/-! ### Resolvent Off-Diagonal Block Trace Bound -/

/-- Off-diagonal block resolvent trace bound for
`fromBlocks (P + s • 1) (t • Q) (t • Qᴴ) (R + s • 1)`. -/
theorem PosDef.re_trace_neg_fromBlocks_add_smul_one_inv₁₂_mul_le {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {P Q R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosDef) (hQ : Q.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 < s) :
    RCLike.re (-(((fromBlocks (P + s • 1) (t • Q) (t • Qᴴ)
      (R + s • 1))⁻¹).toBlocks₁₂ * Q).trace) ≤
      ∑ j : Fin (Fintype.card n),
        (t * hQ.isHermitian.eigenvalues₀ j ^ 2) /
          ((hQ.isHermitian.eigenvalues₀ j + s) ^ 2 -
            t ^ 2 * hQ.isHermitian.eigenvalues₀ j ^ 2) := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp
  have hP : P.PosDef := (by ext i j; rfl : (fromBlocks P Q Qᴴ R).submatrix Sum.inl Sum.inl = P) ▸
    hM.submatrix Sum.inl_injective
  have hR : R.PosDef := (by ext i j; rfl : (fromBlocks P Q Qᴴ R).submatrix Sum.inr Sum.inr = R) ▸
    hM.submatrix Sum.inr_injective
  have hschur : Q * R⁻¹ * Q ≤ P := by
    have hql := (hR.posSemidef_fromBlocks_iff_quadOverLin_le Q P).mp
      ((by ext (i | i) (j | j) <;> simp [hQ.isHermitian.eq] :
        (fromBlocks P Q Qᴴ R).submatrix (Equiv.sumComm n n) (Equiv.sumComm n n) =
          fromBlocks R Q Qᴴ P) ▸ hM.posSemidef.submatrix _)
    rwa [quadOverLin_def, hQ.isHermitian.eq] at hql
  set S : Matrix n n 𝕜 := CFC.sqrt Q
  have hS_sq : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hS_herm : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  have hS_unit : IsUnit S := (isUnit_iff_isUnit_det _).mpr hQ.isUnit_det_sqrt
  have hS_inv_herm : S⁻¹.IsHermitian := hS_herm.inv
  let _ : Invertible S := hS_unit.invertible; let _ : Invertible R := hR.isUnit.invertible
  have hS_inv_unit : IsUnit S⁻¹ :=
    ⟨⟨S⁻¹, S, Matrix.inv_mul_of_invertible S, Matrix.mul_inv_of_invertible S⟩, rfl⟩
  set P_t : Matrix n n 𝕜 := S⁻¹ * P * S⁻¹
  set R_t : Matrix n n 𝕜 := S⁻¹ * R * S⁻¹
  have hR_t : R_t.PosDef := by
    have h1 := hR.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS_inv_unit)
    rwa [hS_inv_herm.eq] at h1
  have hR_t_inv : R_t⁻¹ = S * R⁻¹ * S := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show R_t * (S * R⁻¹ * S) =
      S⁻¹ * R * (S⁻¹ * S) * R⁻¹ * S by simp only [R_t, Matrix.mul_assoc],
      Matrix.inv_mul_of_invertible, Matrix.mul_one, show S⁻¹ * R * R⁻¹ * S = S⁻¹ * (R * R⁻¹) * S by
        simp only [Matrix.mul_assoc], Matrix.mul_inv_of_invertible, Matrix.mul_one,
      Matrix.inv_mul_of_invertible]
  have hR_t_inv_le_P_t : R_t⁻¹ ≤ P_t := by
    have hle := (Matrix.le_iff.mp hschur).conjTranspose_mul_mul_same S⁻¹
    rw [hS_inv_herm.eq, Matrix.mul_sub, Matrix.sub_mul, show S⁻¹ * (Q * R⁻¹ * Q) * S⁻¹ = R_t⁻¹ by
      rw [hR_t_inv, ← hS_sq, show S⁻¹ * (S * S * R⁻¹ * (S * S)) * S⁻¹ =
        (S⁻¹ * S) * S * R⁻¹ * S * (S * S⁻¹) by simp only [Matrix.mul_assoc],
        Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul,
          Matrix.mul_one]] at hle
    exact Matrix.le_iff.mpr hle
  set D : Matrix n n 𝕜 := s • Q⁻¹
  have hD : D.PosDef := hQ.inv.smul hs
  set X : Matrix n n 𝕜 := R_t + D
  set Y₀ : Matrix n n 𝕜 := R_t⁻¹ + D
  set Y' : Matrix n n 𝕜 := P_t + D
  have hX : X.PosDef := hR_t.add hD
  have hY₀ : Y₀.PosDef := hR_t.inv.add hD
  have hY₀_le_Y' : Y₀ ≤ Y' := by dsimp only [Y₀, Y']; gcongr
  have hY' : Y'.PosDef := by
    simpa only [add_sub_cancel] using hY₀.add_posSemidef (Matrix.le_iff.mp hY₀_le_Y')
  set A : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks (P + s • 1) (t • Q) (t • Qᴴ) (R + s • 1)
  have hA : A.PosDef := by
    have hdiag : (fromBlocks P (0 : Matrix n n 𝕜) 0 R).PosDef :=
      posDef_fromBlocks_diag hP hR
    have hconv : (fromBlocks P (t • Q) (t • Qᴴ) R).PosDef := by
      rw [show fromBlocks P (t • Q) (t • Qᴴ) R =
        (1 - t) • fromBlocks P 0 0 R + t • fromBlocks P Q Qᴴ R by
        ext (i | i) (j | j) <;> simp [Matrix.add_apply, Matrix.smul_apply] <;> module]
      exact _root_.Matrix.PosDef.one_sub_smul_add_smul hdiag hM ht
    rw [show A = fromBlocks P (t • Q) (t • Qᴴ) R + s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) by
      ext (i | i) (j | j) <;> simp [A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]]
    exact hconv.add (_root_.Matrix.PosDef.one.smul hs)
  set K : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks S 0 0 S
  set Kinv : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks S⁻¹ 0 0 S⁻¹
  set B : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks Y' (t • (1 : Matrix n n 𝕜)) (t • 1) X
  have hK_mul_Kinv : K * Kinv = 1 := by
    rw [fromBlocks_multiply]; simp [Matrix.mul_inv_of_invertible, fromBlocks_one]
  have hKinv_mul_K : Kinv * K = 1 := by
    rw [fromBlocks_multiply]; simp [Matrix.inv_mul_of_invertible, fromBlocks_one]
  have hA_eq : A = K * B * K := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    have hS_Qinv_S : S * D * S = s • (1 : Matrix n n 𝕜) := by
      have hQinv_eq : Q⁻¹ = S⁻¹ * S⁻¹ := by
        rw [← hS_sq]; let _ : Invertible (S * S) := (hS_unit.mul hS_unit).invertible
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc S S⁻¹, Matrix.mul_inv_of_invertible,
          Matrix.one_mul, Matrix.mul_inv_of_invertible]
      simp only [D, hQinv_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [Matrix.inv_mul_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]
    have hconj_mul (M : Matrix n n 𝕜) : S * (S⁻¹ * M * S⁻¹) * S = M := by
      rw [show S * (S⁻¹ * M * S⁻¹) * S = (S * S⁻¹) * M * (S⁻¹ * S) by simp only [Matrix.mul_assoc],
        Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.mul_one]
    have hSY'S : S * Y' * S = P + s • 1 := by
      simp only [Y', P_t, Matrix.mul_add, Matrix.add_mul, hS_Qinv_S, hconj_mul]
    have hSXS : S * X * S = R + s • 1 := by
      simp only [X, R_t, Matrix.mul_add, Matrix.add_mul, hS_Qinv_S, hconj_mul]
    have hStS : S * (t • (1 : Matrix n n 𝕜)) * S = t • Q := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS_sq]
    dsimp only [A]; rw [hQ.isHermitian.eq]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hSY'S, hSXS, hStS]
  have hB : B.PosDef := by
    have hKinv_herm : Kinvᴴ = Kinv := by simp [Kinv, fromBlocks_conjTranspose, hS_inv_herm.eq]
    have hB_eq : B = Kinvᴴ * A * Kinv := by
      rw [hKinv_herm, hA_eq, show Kinv * (K * B * K) * Kinv = (Kinv * K) * B * (K * Kinv) by
        simp only [Matrix.mul_assoc], hKinv_mul_K, hK_mul_Kinv, Matrix.one_mul, Matrix.mul_one]
    exact hB_eq ▸ hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit
      ⟨⟨Kinv, K, hKinv_mul_K, hK_mul_Kinv⟩, rfl⟩)
  have hA_inv_eq : A⁻¹ = Kinv * B⁻¹ * Kinv := by
    let _ : Invertible A := hA.isUnit.invertible; let _ : Invertible B := hB.isUnit.invertible
    refine Matrix.inv_eq_right_inv ?_
    rw [hA_eq, show K * B * K * (Kinv * B⁻¹ * Kinv) = K * B * (K * Kinv) * B⁻¹ * Kinv by
      simp only [Matrix.mul_assoc], hK_mul_Kinv, Matrix.mul_one,
      show K * B * B⁻¹ * Kinv = K * (B * B⁻¹) * Kinv by simp only [Matrix.mul_assoc],
      Matrix.mul_inv_of_invertible, Matrix.mul_one, hK_mul_Kinv]
  have hA_inv_12 : (A⁻¹).toBlocks₁₂ = S⁻¹ * (B⁻¹).toBlocks₁₂ * S⁻¹ := by
    rw [hA_inv_eq]; conv_lhs => rw [← fromBlocks_toBlocks B⁻¹]
    simp [Kinv, fromBlocks_multiply]
  set W' : Matrix n n 𝕜 := CFC.sqrt X * Y' * CFC.sqrt X
  have hW' : W'.IsHermitian := isHermitian_sqrt_mul_mul_sqrt X hY'.isHermitian
  set W₀ : Matrix n n 𝕜 := CFC.sqrt X * Y₀ * CFC.sqrt X
  have hW₀ : W₀.IsHermitian := isHermitian_sqrt_mul_mul_sqrt X hY₀.isHermitian
  have hW₀_le_W' : W₀ ≤ W' := by
    have hsqrt_herm : (CFC.sqrt X).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
    have h1 := (Matrix.le_iff.mp hY₀_le_Y').conjTranspose_mul_mul_same (CFC.sqrt X)
    rw [hsqrt_herm.eq, Matrix.mul_sub, Matrix.sub_mul] at h1; exact Matrix.le_iff.mpr h1
  have hW'_eig_ge (k : Fin (Fintype.card n)) :
      (1 + hD.isHermitian.eigenvalues₀ k) ^ 2 ≤ hW'.eigenvalues₀ k :=
    (PosDef.eigenvalues₀_inv_add_mul_add_ge hR_t hD.posSemidef k).trans
      ((PaperLib.Analysis.eigenvalues₀_le_eigenvalues₀_of_le hW₀) hW' hW₀_le_W' k)
  have hW'sub_pd : (W' - (t ^ 2) • (1 : Matrix n n 𝕜)).PosDef := by
    have hH := hW'.sub (isHermitian_real_smul (t ^ 2) isHermitian_one)
    rw [hH.posDef_iff_eigenvalues_pos]; intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    rw [← Equiv.apply_symm_apply e i, hH.eigenvalues_apply_equivOfCardEq,
      eigenvalues₀_sub_smul_one hW' (t ^ 2)]
    have hD_pos : 0 < hD.isHermitian.eigenvalues₀ (e.symm i) := by
      rw [← hD.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hD.eigenvalues_pos _
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hgt1 : 1 < (1 + hD.isHermitian.eigenvalues₀ (e.symm i)) ^ 2 := by nlinarith
    linarith [hW'_eig_ge (e.symm i)]
  set Δ : Matrix n n 𝕜 := X * Y' - (t ^ 2) • (1 : Matrix n n 𝕜)
  have hSX_unit : IsUnit (CFC.sqrt X) := (isUnit_iff_isUnit_det _).mpr hX.isUnit_det_sqrt
  let _ : Invertible (CFC.sqrt X) := hSX_unit.invertible
  have hSX_inv_mul : (CFC.sqrt X)⁻¹ * CFC.sqrt X = 1 := Matrix.inv_mul_of_invertible _
  have hSX_mul_inv : CFC.sqrt X * (CFC.sqrt X)⁻¹ = 1 := Matrix.mul_inv_of_invertible _
  have hΔ_eq : Δ = CFC.sqrt X * (W' - (t ^ 2) • 1) * (CFC.sqrt X)⁻¹ := by
    symm
    calc CFC.sqrt X * (W' - (t ^ 2) • 1) * (CFC.sqrt X)⁻¹
        = (CFC.sqrt X * CFC.sqrt X) * Y' * (CFC.sqrt X * (CFC.sqrt X)⁻¹) -
            (t ^ 2) • (CFC.sqrt X * (CFC.sqrt X)⁻¹) := by
          simp only [W', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = X * Y' - (t ^ 2) • (1 : Matrix n n 𝕜) := by
          rw [CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg, hSX_mul_inv, Matrix.mul_one]
  have hΔ_unit : IsUnit Δ := hΔ_eq ▸ (hSX_unit.mul hW'sub_pd.isUnit).mul
    ⟨⟨(CFC.sqrt X)⁻¹, CFC.sqrt X, hSX_inv_mul, hSX_mul_inv⟩, rfl⟩
  have hΔ_inv_eq : Δ⁻¹ = CFC.sqrt X * (W' - (t ^ 2) • 1)⁻¹ * (CFC.sqrt X)⁻¹ := by
    let _ : Invertible (W' - (t ^ 2) • (1 : Matrix n n 𝕜)) := hW'sub_pd.isUnit.invertible
    refine Matrix.inv_eq_right_inv ?_
    rw [hΔ_eq, show CFC.sqrt X * (W' - (t ^ 2) • 1) * (CFC.sqrt X)⁻¹ *
      (CFC.sqrt X * (W' - (t ^ 2) • 1)⁻¹ * (CFC.sqrt X)⁻¹) =
      CFC.sqrt X * (W' - (t ^ 2) • 1) * ((CFC.sqrt X)⁻¹ * CFC.sqrt X) *
      (W' - (t ^ 2) • 1)⁻¹ * (CFC.sqrt X)⁻¹ by simp only [Matrix.mul_assoc],
      hSX_inv_mul, Matrix.mul_one, show CFC.sqrt X * (W' - (t ^ 2) • 1) *
      (W' - (t ^ 2) • 1)⁻¹ * (CFC.sqrt X)⁻¹ =
      CFC.sqrt X * ((W' - (t ^ 2) • 1) * (W' - (t ^ 2) • 1)⁻¹) * (CFC.sqrt X)⁻¹ by
      simp only [Matrix.mul_assoc], Matrix.mul_inv_of_invertible, Matrix.mul_one, hSX_mul_inv]
  have hB12 : (B⁻¹).toBlocks₁₂ = -(t • Δ⁻¹) := by
    let _ : Invertible B := hB.isUnit.invertible; let _ : Invertible Δ := hΔ_unit.invertible
    have hBB' : B * fromBlocks (B⁻¹).toBlocks₁₁ (B⁻¹).toBlocks₁₂
        (B⁻¹).toBlocks₂₁ (B⁻¹).toBlocks₂₂ = fromBlocks (1 : Matrix n n 𝕜) 0 0 1 := by
      simpa only [fromBlocks_toBlocks, fromBlocks_one] using Matrix.mul_inv_of_invertible B
    nth_rewrite 1 [show B = fromBlocks Y' (t • (1 : Matrix n n 𝕜)) (t • 1) X from rfl] at hBB'
    rw [fromBlocks_multiply] at hBB'
    have h12 : Y' * (B⁻¹).toBlocks₁₂ = -(t • (B⁻¹).toBlocks₂₂) := by
      have h := congrArg toBlocks₁₂ hBB'
      rw [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₁₂, Matrix.smul_mul, Matrix.one_mul] at h
      exact eq_neg_of_add_eq_zero_left h
    have h22 : t • (B⁻¹).toBlocks₁₂ + X * (B⁻¹).toBlocks₂₂ = 1 := by
      have h := congrArg toBlocks₂₂ hBB'
      rwa [toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₂, Matrix.smul_mul, Matrix.one_mul] at h
    have hΔZ : Δ * (B⁻¹).toBlocks₁₂ = -(t • (1 : Matrix n n 𝕜)) := by
      calc Δ * (B⁻¹).toBlocks₁₂ = X * (Y' * (B⁻¹).toBlocks₁₂) - (t ^ 2) • (B⁻¹).toBlocks₁₂ := by
            rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul]
        _ = X * (-(t • (B⁻¹).toBlocks₂₂)) - (t * t) • (B⁻¹).toBlocks₁₂ := by rw [h12, sq]
        _ = -(t • (t • (B⁻¹).toBlocks₁₂ + X * (B⁻¹).toBlocks₂₂)) := by
            rw [Matrix.mul_neg, Matrix.mul_smul, smul_add, smul_smul]; abel
        _ = -(t • (1 : Matrix n n 𝕜)) := by rw [h22]
    rw [show (B⁻¹).toBlocks₁₂ = Δ⁻¹ * (Δ * (B⁻¹).toBlocks₁₂) by
      rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul], hΔZ,
      Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one]
  have htrace_eq : -((A⁻¹).toBlocks₁₂ * Q).trace =
      t • ((W' - (t ^ 2) • (1 : Matrix n n 𝕜))⁻¹).trace := by
    rw [hA_inv_12, hB12, ← hS_sq]
    have htr1 : ((S⁻¹ * -(t • Δ⁻¹) * S⁻¹) * (S * S)).trace = -(t • Δ⁻¹.trace) := by
      calc ((S⁻¹ * -(t • Δ⁻¹) * S⁻¹) * (S * S)).trace
          = (S⁻¹ * -(t • Δ⁻¹) * S).trace := by
            rw [show (S⁻¹ * -(t • Δ⁻¹) * S⁻¹) * (S * S) =
              S⁻¹ * (-(t • Δ⁻¹) * (S⁻¹ * S)) * S by simp only [Matrix.mul_assoc],
              Matrix.inv_mul_of_invertible, Matrix.mul_one]
        _ = (-(t • Δ⁻¹) * (S * S⁻¹)).trace := by
            rw [Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = -(t • Δ⁻¹.trace) := by
            rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, trace_neg,
              RCLike.real_smul_eq_coe_smul (K := 𝕜), trace_smul, smul_eq_mul,
              ← RCLike.real_smul_eq_coe_mul]
    have htr2 : Δ⁻¹.trace = ((W' - (t ^ 2) • (1 : Matrix n n 𝕜))⁻¹).trace := by
      rw [hΔ_inv_eq, Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
      rw [hSX_inv_mul, Matrix.mul_one]
    rw [htr1, htr2, neg_neg]
  rw [htrace_eq, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
    trace_inv_posDef_eq_sum hW'sub_pd]
  simp_rw [eigenvalues₀_sub_smul_one hW' (t ^ 2), Finset.mul_sum]
  have hD_eig (k : Fin (Fintype.card n)) :
      hD.isHermitian.eigenvalues₀ k = s / hQ.isHermitian.eigenvalues₀ k.rev := by
    rw [eigenvalues₀_smul_pos hQ.inv.isHermitian hs, eigenvalues₀_posDef_inv_rev hQ, div_eq_mul_inv]
  have hterm_le (k : Fin (Fintype.card n)) :
      t * (hW'.eigenvalues₀ k - t ^ 2)⁻¹ ≤
        (t * hQ.isHermitian.eigenvalues₀ k.rev ^ 2) /
          ((hQ.isHermitian.eigenvalues₀ k.rev + s) ^ 2 -
            t ^ 2 * hQ.isHermitian.eigenvalues₀ k.rev ^ 2) := by
    set μ := hQ.isHermitian.eigenvalues₀ k.rev
    have hμ_pos : 0 < μ := by
      dsimp only [μ]; rw [← hQ.isHermitian.eigenvalues_apply_equivOfCardEq k.rev]
      exact hQ.eigenvalues_pos _
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hden_pos : 0 < (μ + s) ^ 2 - t ^ 2 * μ ^ 2 := by
      have : t ^ 2 * μ ^ 2 ≤ 1 * μ ^ 2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg μ)
      nlinarith
    have hlb : ((μ + s) ^ 2 - t ^ 2 * μ ^ 2) / μ ^ 2 ≤ hW'.eigenvalues₀ k - t ^ 2 := by
      have h1 := hW'_eig_ge k; rw [hD_eig k] at h1
      have hsq_eq : (1 + s / μ) ^ 2 - t ^ 2 = ((μ + s) ^ 2 - t ^ 2 * μ ^ 2) / μ ^ 2 := by
        field_simp [hμ_pos.ne']
      linarith
    have hinv_le : (hW'.eigenvalues₀ k - t ^ 2)⁻¹ ≤ μ ^ 2 / ((μ + s) ^ 2 - t ^ 2 * μ ^ 2) := by
      rw [← inv_div]; exact inv_anti₀ (div_pos hden_pos (sq_pos_of_pos hμ_pos)) hlb
    calc t * (hW'.eigenvalues₀ k - t ^ 2)⁻¹
        ≤ t * (μ ^ 2 / ((μ + s) ^ 2 - t ^ 2 * μ ^ 2)) := mul_le_mul_of_nonneg_left hinv_le ht.1
      _ = (t * μ ^ 2) / ((μ + s) ^ 2 - t ^ 2 * μ ^ 2) := by ring
  exact (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq
    (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl)

section AudenaertHelpers

private lemma tendsto_audenaert_sides {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {p : ℝ} (hp : 1 ≤ p) (P Q R : Matrix n n 𝕜) (hQ : Q.IsHermitian) :
    Tendsto (fun ε : ℝ ↦ schattenNorm p (P + (2 * ε) • 1) ^ p +
      schattenNorm p (R + (2 * ε) • 1) ^ p +
      ((2 : ℝ) ^ p - 2) * schattenNorm p (Q + (1 * ε) • 1) ^ p) (𝓝[>] 0)
      (𝓝 (schattenNorm p P ^ p + schattenNorm p R ^ p +
        ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p)) ∧
    Tendsto (fun ε : ℝ ↦ schattenNorm p (fromBlocks (P + (2 * ε) • 1) (Q + ε • 1)
        (Q + ε • 1)ᴴ (R + (2 * ε) • 1)) ^ p) (𝓝[>] 0)
      (𝓝 (schattenNorm p (fromBlocks P Q Q R) ^ p)) := by
  have ht (A : Matrix n n 𝕜) (c : ℝ) :
      Tendsto (fun ε : ℝ ↦ schattenNorm p (A + (c * ε) • (1 : Matrix n n 𝕜)) ^ p)
        (𝓝[>] 0) (𝓝 (schattenNorm p A ^ p)) := by
    have hc : Continuous (fun ε : ℝ ↦ schattenNorm p (A + (c * ε) • (1 : Matrix n n 𝕜)) ^ p) :=
      (continuous_schattenNorm_rpow hp).comp (by fun_prop)
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨((ht P 2).add (ht R 2)).add (tendsto_const_nhds.mul (ht Q 1)), ?_⟩
  have hmat : Continuous (fun ε : ℝ ↦ fromBlocks (P + (2 * ε) • 1) (Q + ε • 1)
      (Q + ε • 1)ᴴ (R + (2 * ε) • 1)) := by
    refine continuous_matrix fun (i : n ⊕ n) (j : n ⊕ n) ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_one,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, conjTranspose_apply, RCLike.star_def, Matrix.smul_apply] <;>
      fun_prop
  have hc : Continuous (fun ε : ℝ ↦ schattenNorm p (fromBlocks (P + (2 * ε) • 1) (Q + ε • 1)
      (Q + ε • 1)ᴴ (R + (2 * ε) • 1)) ^ p) := (continuous_schattenNorm_rpow hp).comp hmat
  simpa [hQ.eq] using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private lemma hasDerivAt_traceSpectralFun_add_smul {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {f : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hf : ContDiffOn ℝ 1 f s) (A J : selfAdjoint (Matrix ι ι 𝕜)) (t : ℝ)
    (hspec : spectrum ℝ ((A + t • J : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜) ⊆ s) :
    HasDerivAt (fun u : ℝ ↦ traceSpectralFun f (A + u • J))
      (traceSpectralGradCLM f (A + t • J) J) t := by
  have : ContinuousSMul ℝ (selfAdjoint (Matrix ι ι 𝕜)) :=
    ⟨continuous_induced_rng.mpr
      (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))⟩
  let g : ℝ → selfAdjoint (Matrix ι ι 𝕜) := fun u ↦ A + u • J
  let L : ℝ →L[ℝ] selfAdjoint (Matrix ι ι 𝕜) := ContinuousLinearMap.toSpanSingleton ℝ J
  have hg_diff (u : ℝ) : g u - g t = L (u - t) := by
    simp only [g, L, ContinuousLinearMap.toSpanSingleton_apply, add_sub_add_left_eq_sub, sub_smul]
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk (Continuous.add continuous_const ?_) _
    exact continuous_id.smul continuous_const
  have hΦ : HasFDerivAt (traceSpectralFun f) (traceSpectralGradCLM f (g t)) (g t) :=
    hasFDerivAt_traceSpectralFun_of_contDiffOn hs_open hs_conv hf hspec
  have hLittle :
      (fun u : ℝ ↦ traceSpectralFun f (g u) - traceSpectralFun f (g t) -
        traceSpectralGradCLM f (g t) (L (u - t))) =o[ℝ; 𝓝 t] (fun u ↦ L (u - t)) :=
    (hΦ.isLittleOTVS.comp_tendsto hg_cont.continuousAt.tendsto).congr
      (fun u ↦ by dsimp only [Function.comp_apply]; rw [hg_diff u]) hg_diff
  have hLittle2 := hLittle.trans_isBigOTVS
    (L.isBigOTVS_comp (f := fun u : ℝ ↦ u - t) (l := 𝓝 t))
  rw [hasDerivAt_iff_hasFDerivAt]
  refine HasFDerivAt.of_isLittleOTVS (hLittle2.congr_left fun u ↦ ?_)
  have h1 : traceSpectralGradCLM f (g t) (L (u - t)) =
      ContinuousLinearMap.toSpanSingleton ℝ (traceSpectralGradCLM f (g t) J) (u - t) := by
    simp only [L, ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.map_smul]
  dsimp only [g] at h1 ⊢
  rw [h1]

private lemma hasDerivAt_re_traceSpectralFun_fromBlocks_rpow {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {P Q R : Matrix n n 𝕜} (hM : (fromBlocks P Q Qᴴ R).PosDef) (hQ : Q.PosDef)
    (p : ℝ) :
    let M_t : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fun t ↦ fromBlocks P (t • Q) (t • Q) R
    let J : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks 0 Q Q 0
    let M_sa : ℝ → selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜) := fun t ↦
      ⟨M_t t, isHermitian_iff_isSelfAdjoint.mp (by
        have hP : P.IsHermitian := by
          ext i j; simpa using hM.isHermitian.apply (Sum.inl i) (Sum.inl j)
        have hR : R.IsHermitian := by
          ext i j; simpa using hM.isHermitian.apply (Sum.inr i) (Sum.inr j)
        simp [M_t, IsHermitian, fromBlocks_conjTranspose, hP.eq, hR.eq, hQ.isHermitian.eq])⟩
    let F : ℝ → ℝ := fun t ↦ RCLike.re (traceSpectralFun (fun x : ℝ ↦ x ^ p) (M_sa t))
    ∀ t ∈ Icc (0 : ℝ) 1, (M_t t).PosDef ∧ F t = RCLike.re ((M_t t) ^ p).trace ∧
      HasDerivAt F (p * RCLike.re (((M_t t) ^ (p - 1) * J).trace)) t := by
  intro M_t J M_sa F t ht
  have hMt_pd : (M_t t).PosDef := PosDef.fromBlocks_smul_offDiag hM hQ.isHermitian ht
  refine ⟨hMt_pd, ?_, ?_⟩
  · simp only [F, M_sa, traceSpectralFun_def, CFC.rpow_eq_cfc_real hMt_pd.posSemidef.nonneg]
  · let A_sa : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜) := M_sa 0
    let J_sa : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜) :=
      ⟨J, isHermitian_iff_isSelfAdjoint.mp
        (by simp [J, IsHermitian, fromBlocks_conjTranspose, hQ.isHermitian.eq])⟩
    have hM_eq (u : ℝ) : M_sa u = A_sa + u • J_sa := by
      refine Subtype.ext ?_
      ext (i | i) (j | j) <;> simp [A_sa, M_sa, M_t, J_sa, J]
    have hspec : spectrum ℝ ((A_sa + t • J_sa : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜)) :
        Matrix (n ⊕ n) (n ⊕ n) 𝕜) ⊆ Ioi 0 := by
      rw [← hM_eq t]
      exact fun _ hx ↦ hMt_pd.isStrictlyPositive.spectrum_pos hx
    have hDeriv_K0 := hasDerivAt_traceSpectralFun_add_smul (f := fun x : ℝ ↦ x ^ p)
      isOpen_Ioi (convex_Ioi 0)
      (contDiffOn_id.rpow_const_of_ne (p := p) fun _ hx ↦ hx.ne') A_sa J_sa t hspec
    have hDeriv_K : HasDerivAt (fun u : ℝ ↦ traceSpectralFun (fun x : ℝ ↦ x ^ p) (M_sa u))
        (traceSpectralGradCLM (fun x : ℝ ↦ x ^ p) (M_sa t) J_sa) t := by
      rw [hM_eq t]
      refine hDeriv_K0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [hM_eq u]
    have hcomp := (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt t hDeriv_K
    refine hcomp.congr_deriv ?_
    rw [RCLike.reCLM_apply, traceSpectralGradCLM_apply]
    have hspec_Mt : spectrum ℝ (M_t t) ⊆ Ioi 0 :=
      fun _ hx ↦ hMt_pd.isStrictlyPositive.spectrum_pos hx
    have hcfc_deriv : cfc (deriv (fun x : ℝ ↦ x ^ p)) (M_t t) = p • (M_t t) ^ (p - 1) := by
      have hfin := (M_t t).finite_real_spectrum
      rw [cfc_congr (g := fun x : ℝ ↦ p * x ^ (p - 1)) fun x hx ↦ by
          simpa using ((hasDerivAt_id x).rpow_const (Or.inl (hspec_Mt hx).ne')).deriv,
        cfc_const_mul p (fun x : ℝ ↦ x ^ (p - 1)) (M_t t) (hfin.continuousOn _),
        ← CFC.rpow_eq_cfc_real hMt_pd.posSemidef.nonneg]
    change RCLike.re (cfc (deriv (fun x : ℝ ↦ x ^ p)) (M_t t) * J).trace = _
    rw [hcfc_deriv, Matrix.smul_mul, trace_smul, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul]

private lemma audenaert_posDef_of_deriv_bound {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {P Q R : Matrix n n 𝕜} (hM : (fromBlocks P Q Qᴴ R).PosDef) (hQ : Q.PosDef)
    {p : ℝ} (hp : 1 < p) (c : ℝ)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      c * RCLike.re ((fromBlocks P (t • Q) (t • Q) R) ^ (p - 1) * fromBlocks 0 Q Q 0).trace ≤
        c * (((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) * schattenNorm p Q ^ p)) :
    c * schattenNorm p (fromBlocks P Q Qᴴ R) ^ p ≤
      c * (schattenNorm p P ^ p + schattenNorm p R ^ p +
        ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hF_all := hasDerivAt_re_traceSpectralFun_fromBlocks_rpow hM hQ p
  let M_t : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fun t ↦ fromBlocks P (t • Q) (t • Q) R
  let M_sa : ℝ → selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) 𝕜) := fun t ↦
    ⟨M_t t, isHermitian_iff_isSelfAdjoint.mp (by
      have hP : P.IsHermitian := by
        ext i j; simpa using hM.isHermitian.apply (Sum.inl i) (Sum.inl j)
      have hR : R.IsHermitian := by
        ext i j; simpa using hM.isHermitian.apply (Sum.inr i) (Sum.inr j)
      simp [M_t, IsHermitian, fromBlocks_conjTranspose, hP.eq, hR.eq, hQ.isHermitian.eq])⟩
  let F : ℝ → ℝ := fun t ↦ RCLike.re (traceSpectralFun (fun x : ℝ ↦ x ^ p) (M_sa t))
  let G : ℝ → ℝ := fun t ↦ ((1 + t) ^ p + (1 - t) ^ p - 2) * schattenNorm p Q ^ p
  have hFc : ContinuousOn F (Icc 0 1) := fun t ht ↦
    (hF_all t ht).2.2.continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc 0 1) :=
    ((((Real.continuous_rpow_const hp0.le).comp (by fun_prop)).add
      ((Real.continuous_rpow_const hp0.le).comp (by fun_prop))).sub continuous_const).mul
      continuous_const |>.continuousOn
  have hF0 : F 0 = schattenNorm p P ^ p + schattenNorm p R ^ p := by
    have hP : P.PosSemidef :=
      (by ext i j; rfl : (fromBlocks P Q Qᴴ R).submatrix .inl .inl = P) ▸
        hM.posSemidef.submatrix Sum.inl
    have hR : R.PosSemidef :=
      (by ext i j; rfl : (fromBlocks P Q Qᴴ R).submatrix .inr .inr = R) ▸
        hM.posSemidef.submatrix Sum.inr
    have h0 : (M_sa 0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) = fromBlocks P 0 0 R := by simp [M_sa, M_t]
    dsimp only [F]
    rw [traceSpectralFun_def, h0,
      ← CFC.rpow_eq_cfc_real (PosSemidef.fromBlocks_diag hP hR).nonneg,
      fromBlocks_diag_rpow hP hR p, trace_fromBlocks, map_add,
      ← PosSemidef.schattenNorm_rpow_eq_re_trace hP hp0,
      ← PosSemidef.schattenNorm_rpow_eq_re_trace hR hp0]
  have hF1 : F 1 = schattenNorm p (fromBlocks P Q Qᴴ R) ^ p := by
    have h1 : (M_sa 1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) = fromBlocks P Q Qᴴ R := by
      simp [M_sa, M_t, hQ.isHermitian.eq]
    dsimp only [F]; rw [traceSpectralFun_def, h1, ← CFC.rpow_eq_cfc_real hM.posSemidef.nonneg,
      ← PosSemidef.schattenNorm_rpow_eq_re_trace hM.posSemidef hp0]
  have hG0 : G 0 = 0 := by simp only [G, add_zero, sub_zero, Real.one_rpow]; norm_num
  have hG1 : G 1 = ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p := by
    simp only [G, Real.zero_rpow hp0.ne', sub_self, add_zero]; norm_num
  have hGd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt G (p * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) * schattenNorm p Q ^ p) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) (p * (1 + t) ^ (p - 1)) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      simpa using ha.rpow_const (Or.inl (by linarith [ht.1] : (1 + t : ℝ) ≠ 0))
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ p) (-(p * (1 - t) ^ (p - 1))) t := by
      have hb : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa [mul_neg] using hb.rpow_const (Or.inl (by linarith [ht.2] : (1 - t : ℝ) ≠ 0))
    exact (((h1.add h2).sub (hasDerivAt_const t 2)).mul_const (schattenNorm p Q ^ p)).congr_deriv
      (by ring)
  let d : ℝ → ℝ := fun t ↦
    c * (p * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) * schattenNorm p Q ^ p -
      p * RCLike.re (((M_t t) ^ (p - 1) * fromBlocks 0 Q Q 0).trace))
  have hdh (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) :
      HasDerivWithinAt (fun u ↦ c * (G u - F u)) (d t) (interior (Icc 0 1)) t := by
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
    exact (((hGd t ht').sub (hF_all t ⟨ht'.1.le, ht'.2.le⟩).2.2).const_mul c).hasDerivWithinAt
  have hd (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) : 0 ≤ d t := by
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
    have hsc := mul_le_mul_of_nonneg_left (hderiv t ⟨ht'.1.le, ht'.2.le⟩) hp0.le
    calc 0 ≤ p * (c * (((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) * schattenNorm p Q ^ p)) -
          p * (c * RCLike.re ((M_t t) ^ (p - 1) * fromBlocks 0 Q Q 0).trace) := sub_nonneg.mpr hsc
      _ = d t := by dsimp only [d]; ring
  have hmono := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (continuousOn_const.mul (hGc.sub hFc)) hdh hd)
  have hmono' : c * (G 0 - F 0) ≤ c * (G 1 - F 1) :=
    hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [hF0, hF1, hG0, hG1] at hmono'
  linarith

private lemma cfc_inv_add_const {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {s : ℝ} (hs : 0 < s) :
    cfc (fun r : ℝ ↦ (s + r)⁻¹) A = (A + s • (1 : Matrix n n 𝕜))⁻¹ := by
  rw [show A + s • (1 : Matrix n n 𝕜) = cfc (fun r : ℝ ↦ s + r) A by
    rw [cfc_const_add (R := ℝ) s (fun r : ℝ ↦ r) A, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one, add_comm]]
  have hfin := A.finite_real_spectrum
  symm; apply Matrix.inv_eq_right_inv
  rw [← cfc_mul _ _ A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun r hr ↦ mul_inv_cancel₀
      (by linarith [spectrum_nonneg_of_nonneg hA.nonneg hr]),
    cfc_const (1 : ℝ) A, Algebra.algebraMap_eq_smul_one, one_smul]

private lemma re_trace_neg_inv_add_smul_one_mul_J {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {P Q R : Matrix n n 𝕜} (hM : (fromBlocks P Q Qᴴ R).PosDef) (hQ : Q.PosDef)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : 0 < s) :
    let A := fromBlocks P (t • Q) (t • Q) R
    RCLike.re (-((A + s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜))⁻¹ * fromBlocks 0 Q Q 0)).trace =
      2 * RCLike.re (-(((fromBlocks (P + s • 1) (t • Q) (t • Qᴴ)
        (R + s • 1))⁻¹).toBlocks₁₂ * Q).trace) := by
  intro A
  have hA_eq : A + s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) =
      fromBlocks (P + s • 1) (t • Q) (t • Qᴴ) (R + s • 1) := by
    rw [hQ.isHermitian.eq]
    ext (i | i) (j | j) <;> simp [A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  let B := (A + s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜))⁻¹
  have hB_herm : Bᴴ = B :=
    ((PosDef.fromBlocks_smul_offDiag hM hQ.isHermitian ht).add
      (_root_.Matrix.PosDef.one.smul hs)).inv.isHermitian.eq
  have hB21 : B.toBlocks₂₁ = B.toBlocks₁₂ᴴ := by
    have h1 := congrArg Matrix.toBlocks₂₁ hB_herm
    conv_lhs at h1 => rw [← fromBlocks_toBlocks B, fromBlocks_conjTranspose]
    exact h1.symm
  have hBJ : (B * fromBlocks 0 Q Q 0).trace =
      (B.toBlocks₁₂ * Q).trace + (B.toBlocks₁₂ᴴ * Q).trace := by
    conv_lhs => rw [← fromBlocks_toBlocks B, hB21]
    simp [fromBlocks_multiply]
  have hstar : (B.toBlocks₁₂ᴴ * Q).trace = star (B.toBlocks₁₂ * Q).trace := by
    nth_rewrite 1 [← hQ.isHermitian.eq]
    rw [← conjTranspose_conjTranspose B.toBlocks₁₂, ← conjTranspose_mul, trace_conjTranspose,
      conjTranspose_conjTranspose, trace_mul_comm]
  have hres : RCLike.re (-(B * fromBlocks 0 Q Q 0)).trace =
      2 * RCLike.re (-(B.toBlocks₁₂ * Q).trace) := by
    rw [trace_neg, map_neg, hBJ, hstar, map_add, RCLike.star_def, RCLike.conj_re]
    simp only [map_neg]; ring
  simpa only [B, hA_eq] using hres

private lemma posDef_eig_denominators {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {Q : Matrix n n 𝕜} (hQ : Q.PosDef) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : 0 < s)
    (j : Fin (Fintype.card n)) :
    let μj := hQ.isHermitian.eigenvalues₀ j
    0 < μj ∧ (μj + s) ^ 2 - t ^ 2 * μj ^ 2 ≠ 0 ∧
      s + (1 + t) * μj ≠ 0 ∧ s + (1 - t) * μj ≠ 0 := by
  intro μj
  have hμj : 0 < μj := by
    dsimp only [μj]
    rw [← hQ.isHermitian.eigenvalues_apply_equivOfCardEq j]
    exact hQ.eigenvalues_pos _
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hden : (μj + s) ^ 2 - t ^ 2 * μj ^ 2 ≠ 0 := by
    have : t ^ 2 * μj ^ 2 ≤ 1 * μj ^ 2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)
    linarith [show 0 < (μj + s) ^ 2 - μj ^ 2 by nlinarith]
  have h1t : s + (1 + t) * μj ≠ 0 := ne_of_gt (by nlinarith [ht.1])
  have h2t : s + (1 - t) * μj ≠ 0 := by
    have : 0 ≤ (1 - t) * μj := mul_nonneg (sub_nonneg.mpr ht.2) hμj.le; linarith
  exact ⟨hμj, hden, h1t, h2t⟩

section IntegralHelpers

open scoped Matrix.Norms.L2Operator

private local instance instBrcL2OpNormedAlgebraReal {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] : NormedAlgebra ℝ (Matrix m m 𝕜) :=
  Matrix.l2OpNormedAlgebraReal

private lemma cfcₙ_rpowIntegrand₀₁_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {α s : ℝ} (hα : α ∈ Ioo 0 1) (hs : 0 < s) :
    cfcₙ (Real.rpowIntegrand₀₁ α s) A =
      s ^ (α - 1) • (1 : Matrix n n 𝕜) - s ^ α • (A + s • (1 : Matrix n n 𝕜))⁻¹ := by
  have hfin := A.finite_real_spectrum
  have hqfin : (quasispectrum ℝ A).Finite :=
    quasispectrum_eq_spectrum_union_zero ℝ A ▸ hfin.union (finite_singleton 0)
  rw [cfcₙ_eq_cfc (hf := hqfin.continuousOn _) (hf0 := Real.rpowIntegrand₀₁_zero_right),
    Real.rpowIntegrand₀₁_eq_sub hα.2.ne hs,
      cfc_sub _ _ A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_const (s ^ (α - 1)) A, cfc_const_mul (s ^ α) _ A (hfin.continuousOn _),
    Algebra.algebraMap_eq_smul_one, cfc_inv_add_const hA hs]

private lemma cfcₙ_rpowIntegrand₁₂_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {β s : ℝ} (hβ : β ∈ Ioo 1 2) (hs : 0 < s) :
    cfcₙ (Real.rpowIntegrand₁₂ β s) A =
      s ^ (β - 1) • (s⁻¹ • A + s • (A + s • (1 : Matrix n n 𝕜))⁻¹ - 1) := by
  have hfin := A.finite_real_spectrum
  have hqfin : (quasispectrum ℝ A).Finite :=
    quasispectrum_eq_spectrum_union_zero ℝ A ▸ hfin.union (finite_singleton 0)
  rw [cfcₙ_eq_cfc (hf := hqfin.continuousOn _) (hf0 := Real.rpowIntegrand₁₂_zero hs),
    cfc_congr (g := fun x : ℝ ↦ s ^ (β - 1) * (s⁻¹ * x + s * (s + x)⁻¹ - 1)) fun x hx ↦ by
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA.nonneg hx
      have hsr : s + x ≠ 0 := by linarith
      rw [Real.rpowIntegrand₁₂_eq_mul_rpowIntegrand₀₁ hx0 hs,
        Real.rpowIntegrand₀₁_eq_sub (by linarith [hβ.2]) hs, Real.rpow_sub hs (β - 1) 1,
        Real.rpow_one]
      field_simp [hs.ne', hsr]; ring,
    cfc_const_mul (s ^ (β - 1)) _ A (hfin.continuousOn _)]
  congr 1
  rw [cfc_sub _ _ A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_add (f := fun x : ℝ ↦ s⁻¹ * x) (g := fun x : ℝ ↦ s * (s + x)⁻¹) (a := A)
      (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_const_mul s⁻¹ _ A (hfin.continuousOn _), cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
    cfc_const_mul s _ A (hfin.continuousOn _), cfc_const (1 : ℝ) A,
    Algebra.algebraMap_eq_smul_one, one_smul, cfc_inv_add_const hA hs]

private lemma diag_entry_rpow_integral {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {f : ℝ → ℝ → ℝ} {q : ℝ≥0} (hq : 0 < q) (μ : Measure ℝ)
    (hf0 : ∀ s > 0, f s 0 = 0)
    (hμ : ∀ a ∈ Ici (0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜),
      IntegrableOn (fun s ↦ cfcₙ (f s) a) (Ioi 0) μ ∧ a ^ q = ∫ s in Ioi 0, cfcₙ (f s) a ∂μ)
    {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun s ↦ f s x) (Ioi 0) μ ∧ x ^ (q : ℝ) = ∫ s in Ioi 0, f s x ∂μ := by
  let X : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := x • 1
  have hX : X ∈ Ici (0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) :=
    show (0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) ≤ X from smul_nonneg hx zero_le_one
  have hX_alg : X = algebraMap ℝ (Matrix (n ⊕ n) (n ⊕ n) 𝕜) x :=
    (Algebra.algebraMap_eq_smul_one x).symm
  have hX_pow : X ^ q = (x ^ (q : ℝ)) • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) := by
    rw [CFC.nnrpow_eq_rpow hq, CFC.rpow_eq_cfc_real hX, hX_alg,
      cfc_algebraMap x (fun y : ℝ ↦ y ^ (q : ℝ)), Algebra.algebraMap_eq_smul_one]
  have hcfc (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      cfcₙ (f s) X = (f s x) • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) := by
    have hqfin : (quasispectrum ℝ X).Finite :=
      quasispectrum_eq_spectrum_union_zero ℝ X ▸ X.finite_real_spectrum.union (finite_singleton 0)
    rw [cfcₙ_eq_cfc (hf := hqfin.continuousOn _) (hf0 := hf0 s hs), hX_alg,
      cfc_algebraMap x (f s), Algebra.algebraMap_eq_smul_one]
  obtain ⟨hint, heq⟩ := hμ X hX
  rw [hX_pow] at heq
  let i₀ : n := Classical.arbitrary n
  let L : Matrix (n ⊕ n) (n ⊕ n) 𝕜 →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re (M (Sum.inl i₀) (Sum.inl i₀))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r M ↦ by simp [RCLike.smul_re] }
  let eL : Matrix (n ⊕ n) (n ⊕ n) 𝕜 →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  have heL_smul (c : ℝ) : eL (c • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜)) = c := by simp [eL, L]
  have hint' : IntegrableOn (fun s ↦ (f s x) • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜)) (Ioi 0) μ :=
    hint.congr_fun (fun s hs ↦ hcfc s hs) measurableSet_Ioi
  refine ⟨(eL.integrable_comp hint').congr (Filter.Eventually.of_forall fun _ ↦ heL_smul _), ?_⟩
  have hcomm := eL.integral_comp_comm hint'
  rw [← setIntegral_congr_fun measurableSet_Ioi hcfc, ← heq, heL_smul] at hcomm
  simpa only [heL_smul] using hcomm.symm

private def re_trace_J_mul_trCLM {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (J : Matrix (n ⊕ n) (n ⊕ n) 𝕜) : Matrix (n ⊕ n) (n ⊕ n) 𝕜 →L[ℝ] ℝ :=
  let L : Matrix (n ⊕ n) (n ⊕ n) 𝕜 →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ RCLike.re (X * J).trace
      map_add' := fun X Y ↦ by simp [add_mul]
      map_smul' := fun r X ↦ by simp [RCLike.real_smul_eq_coe_mul] }
  { toLinearMap := L, cont := L.continuous_of_finiteDimensional }

private lemma integral_rpowIntegrand_diff_sum {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {f : ℝ → ℝ → ℝ} {q : ℝ≥0} (hq : 0 < q) (μ : Measure ℝ)
    (hf0 : ∀ s > 0, f s 0 = 0)
    (hμ : ∀ a ∈ Ici (0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜),
      IntegrableOn (fun s ↦ cfcₙ (f s) a) (Ioi 0) μ ∧ a ^ q = ∫ s in Ioi 0, cfcₙ (f s) a ∂μ)
    {Q : Matrix n n 𝕜} (hQ : Q.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let ev := hQ.isHermitian.eigenvalues₀
    let p := 1 + (q : ℝ)
    let g : Fin (Fintype.card n) → ℝ → ℝ :=
      fun j s ↦ ev j * (f s ((1 + t) * ev j) - f s ((1 - t) * ev j))
    IntegrableOn (fun s ↦ ∑ j : Fin (Fintype.card n), g j s) (Ioi 0) μ ∧
      ∫ s in Ioi 0, (∑ j : Fin (Fintype.card n), g j s) ∂μ =
        ((1 + t) ^ (q : ℝ) - (1 - t) ^ (q : ℝ)) * schattenNorm p Q ^ p := by
  intro ev p g
  have hp0 : 0 < p := by positivity
  have hQ_sum : ∑ j : Fin (Fintype.card n), ev j ^ p = schattenNorm p Q ^ p := by
    have hsum_nn : 0 ≤ ∑ i : Fin (Fintype.card n), Q.toEuclideanLin.singularValues i ^ p :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (Q.toEuclideanLin.singularValues_nonneg i) p
    rw [schattenNorm_def, ← Real.rpow_mul hsum_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [singularValues_toEuclideanLin_of_posSemidef hQ.posSemidef j]
  have hev_pos (j : Fin (Fintype.card n)) : 0 < ev j := (posDef_eig_denominators hQ ht one_pos j).1
  have hs_sc {x : ℝ} (hx : 0 ≤ x) := diag_entry_rpow_integral hq μ hf0 hμ hx
  have hg_int (j : Fin (Fintype.card n)) : IntegrableOn (g j) (Ioi 0) μ :=
    ((hs_sc (mul_nonneg (add_nonneg zero_le_one ht.1) (hev_pos j).le)).1.sub
      (hs_sc (mul_nonneg (sub_nonneg.mpr ht.2) (hev_pos j).le)).1).const_mul (ev j)
  refine ⟨MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hg_int j, ?_⟩
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hg_int j]
  have hterm (j : Fin (Fintype.card n)) : ∫ s in Ioi 0, g j s ∂μ =
      ((1 + t) ^ (q : ℝ) - (1 - t) ^ (q : ℝ)) * ev j ^ p := by
    have h1 := hs_sc (mul_nonneg (add_nonneg zero_le_one ht.1) (hev_pos j).le)
    have h2 := hs_sc (mul_nonneg (sub_nonneg.mpr ht.2) (hev_pos j).le)
    rw [integral_const_mul, integral_sub h1.1 h2.1, ← h1.2, ← h2.2,
      Real.mul_rpow (add_nonneg zero_le_one ht.1) (hev_pos j).le,
      Real.mul_rpow (sub_nonneg.mpr ht.2) (hev_pos j).le]
    have hpow : ev j * ev j ^ (q : ℝ) = ev j ^ p := by
      conv_lhs => arg 1; rw [← Real.rpow_one (ev j)]
      rw [← Real.rpow_add (hev_pos j)]
    calc ev j * ((1 + t) ^ (q : ℝ) * ev j ^ (q : ℝ) - (1 - t) ^ (q : ℝ) * ev j ^ (q : ℝ))
        = ((1 + t) ^ (q : ℝ) - (1 - t) ^ (q : ℝ)) * (ev j * ev j ^ (q : ℝ)) := by ring
      _ = ((1 + t) ^ (q : ℝ) - (1 - t) ^ (q : ℝ)) * ev j ^ p := by rw [hpow]
  simp_rw [hterm, ← Finset.mul_sum, hQ_sum]

private lemma audenaert_integral_deriv_bound {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {P Q R : Matrix n n 𝕜} (hM : (fromBlocks P Q Qᴴ R).PosDef) (hQ : Q.PosDef)
    {f : ℝ → ℝ → ℝ} {q : ℝ≥0} (hq : 0 < q) (μ : Measure ℝ) (hf0 : ∀ s > 0, f s 0 = 0)
    (hμ : ∀ a ∈ Ici (0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜),
      IntegrableOn (fun s ↦ cfcₙ (f s) a) (Ioi 0) μ ∧ a ^ q = ∫ s in Ioi 0, cfcₙ (f s) a ∂μ)
    (c : ℝ)
    (hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s > 0,
      c * RCLike.re (cfcₙ (f s) (fromBlocks P (t • Q) (t • Q) R) * fromBlocks 0 Q Q 0).trace ≤
        c * ∑ j : Fin (Fintype.card n), hQ.isHermitian.eigenvalues₀ j *
          (f s ((1 + t) * hQ.isHermitian.eigenvalues₀ j) -
            f s ((1 - t) * hQ.isHermitian.eigenvalues₀ j))) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      c * RCLike.re ((fromBlocks P (t • Q) (t • Q) R) ^ (q : ℝ) * fromBlocks 0 Q Q 0).trace ≤
        c * (((1 + t) ^ (q : ℝ) - (1 - t) ^ (q : ℝ)) *
          schattenNorm (1 + (q : ℝ)) Q ^ (1 + (q : ℝ))) := by
  intro t ht
  have hAt := hμ (fromBlocks P (t • Q) (t • Q) R)
    (PosDef.fromBlocks_smul_offDiag hM hQ.isHermitian ht).posSemidef.nonneg
  let trJ := re_trace_J_mul_trCLM (fromBlocks (0 : Matrix n n 𝕜) Q Q 0)
  have hL : RCLike.re ((fromBlocks P (t • Q) (t • Q) R) ^ (q : ℝ) * fromBlocks 0 Q Q 0).trace =
      ∫ s in Ioi 0, trJ (cfcₙ (f s) (fromBlocks P (t • Q) (t • Q) R)) ∂μ := by
    have hcomm := trJ.integral_comp_comm hAt.1
    change _ = trJ (∫ s in Ioi 0, _ ∂μ) at hcomm
    rw [← hAt.2, CFC.nnrpow_eq_rpow hq] at hcomm; exact hcomm.symm
  have hSum := integral_rpowIntegrand_diff_sum (q := q) hq μ hf0 hμ hQ ht
  rw [hL, ← hSum.2, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae ((trJ.integrable_comp hAt.1).const_mul c) (hSum.1.const_mul c) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  exact hpt t ht s hs

private lemma re_trace_rpow_mul_J_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {P Q R : Matrix n n 𝕜} (hM : (fromBlocks P Q Qᴴ R).PosDef) (hQ : Q.PosDef)
    {p : ℝ} (hp : p ∈ Ioo (1 : ℝ) 2) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      RCLike.re ((fromBlocks P (t • Q) (t • Q) R) ^ (p - 1) * fromBlocks 0 Q Q 0).trace ≤
        ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) * schattenNorm p Q ^ p := by
  let α : ℝ := p - 1
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.1, by linarith [hp.2]⟩
  let αnn : ℝ≥0 := ⟨α, hα.1.le⟩
  obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁
    (Matrix (n ⊕ n) (n ⊕ n) 𝕜) (⟨hα.1, hα.2⟩ : αnn ∈ Ioo (0 : ℝ≥0) 1)
  have hα_eq : (αnn : ℝ) = α := rfl
  have hα_p : (αnn : ℝ) = p - 1 := rfl
  have hp_eq : 1 + (p - 1) = p := by ring
  have hb := audenaert_integral_deriv_bound hM hQ hα.1 μ
    (fun _ _ ↦ Real.rpowIntegrand₀₁_zero_right) hμ 1 fun t ht s hs ↦ by
    have hMt := PosDef.fromBlocks_smul_offDiag hM hQ.isHermitian ht
    rw [one_mul, one_mul, hα_eq, cfcₙ_rpowIntegrand₀₁_eq hMt.posSemidef hα hs, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, trace_sub, trace_smul, trace_smul,
      show (fromBlocks (0 : Matrix n n 𝕜) Q Q 0).trace = 0 by simp,
      smul_zero, zero_sub, RCLike.real_smul_eq_coe_mul, ← mul_neg, ← trace_neg,
      RCLike.re_ofReal_mul, re_trace_neg_inv_add_smul_one_mul_J hM hQ ht hs]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (PosDef.re_trace_neg_fromBlocks_add_smul_one_inv₁₂_mul_le hM hQ ht hs) zero_le_two)
      (Real.rpow_nonneg hs.le α)).trans_eq ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨_, _, h1t, h2t⟩ := posDef_eig_denominators hQ ht hs j
    set μj := hQ.isHermitian.eigenvalues₀ j
    have hdiff_inv : (s + (1 - t) * μj)⁻¹ - (s + (1 + t) * μj)⁻¹ =
        (2 * t * μj) / ((μj + s) ^ 2 - t ^ 2 * μj ^ 2) := by
      rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ h2t h1t]
      congr 1 <;> ring
    simp only [Real.rpowIntegrand₀₁]
    calc s ^ α * (2 * (t * μj ^ 2 / ((μj + s) ^ 2 - t ^ 2 * μj ^ 2)))
        = μj * (s ^ α * ((2 * t * μj) / ((μj + s) ^ 2 - t ^ 2 * μj ^ 2))) := by ring
      _ = μj * (s ^ α * ((s + (1 - t) * μj)⁻¹ - (s + (1 + t) * μj)⁻¹)) := by rw [hdiff_inv]
      _ = μj * (s ^ α * (s⁻¹ - (s + (1 + t) * μj)⁻¹) -
            s ^ α * (s⁻¹ - (s + (1 - t) * μj)⁻¹)) := by ring
  simpa only [hα_p, hp_eq, one_mul] using hb

private lemma le_re_trace_rpow_mul_J {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {P Q R : Matrix n n 𝕜} (hM : (fromBlocks P Q Qᴴ R).PosDef) (hQ : Q.PosDef)
    {p : ℝ} (hp : p ∈ Ioo (2 : ℝ) 3) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (-1 : ℝ) * RCLike.re ((fromBlocks P (t • Q) (t • Q) R) ^ (p - 1) * fromBlocks 0 Q Q 0).trace ≤
        (-1 : ℝ) * (((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) * schattenNorm p Q ^ p) := by
  let β : ℝ := p - 1
  have hβ : β ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  let βnn : ℝ≥0 := ⟨β, by linarith [hβ.1]⟩
  have hβpos : (0 : ℝ≥0) < βnn := lt_trans zero_lt_one hβ.1
  have hβ_eq : (βnn : ℝ) = β := rfl
  have hβ_p : (βnn : ℝ) = p - 1 := rfl
  have hp_eq : 1 + (p - 1) = p := by ring
  obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₁₂
    (Matrix (n ⊕ n) (n ⊕ n) 𝕜) (⟨hβ.1, hβ.2⟩ : βnn ∈ Ioo (1 : ℝ≥0) 2)
  have hQ2_sum : RCLike.re (Q * Q).trace =
      ∑ j : Fin (Fintype.card n), hQ.isHermitian.eigenvalues₀ j ^ 2 := by
    have h2 : schattenNorm 2 Q ^ 2 = RCLike.re (Qᴴ * Q).trace :=
      schattenNorm_two_sq_eq_re_trace_conjTranspose_mul Q
    rw [hQ.isHermitian.eq] at h2
    rw [← h2, schattenNorm_two_sq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [singularValues_toEuclideanLin_of_posSemidef hQ.posSemidef j]
  have hb := audenaert_integral_deriv_bound hM hQ hβpos μ
    (fun _ hs ↦ Real.rpowIntegrand₁₂_zero hs) hμ (-1) fun t ht s hs ↦ by
    have hMt := PosDef.fromBlocks_smul_offDiag hM hQ.isHermitian ht
    have hMJ : RCLike.re (fromBlocks P (t • Q) (t • Q) R * fromBlocks 0 Q Q 0).trace =
        2 * t * ∑ j : Fin (Fintype.card n), hQ.isHermitian.eigenvalues₀ j ^ 2 := by
      have hmul : (fromBlocks P (t • Q) (t • Q) R * fromBlocks 0 Q Q 0).trace =
          (t • (Q * Q)).trace + (t • (Q * Q)).trace := by
        simp [fromBlocks_multiply]
      rw [hmul, trace_smul, RCLike.real_smul_eq_coe_mul, map_add, RCLike.re_ofReal_mul, hQ2_sum]
      ring
    simp only [neg_one_mul, neg_le_neg_iff]
    rw [hβ_eq, cfcₙ_rpowIntegrand₁₂_eq hMt.posSemidef hβ hs, Matrix.smul_mul, trace_smul,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, Matrix.sub_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_add, trace_smul,
      trace_smul, show (fromBlocks (0 : Matrix n n 𝕜) Q Q 0).trace = 0 by simp,
      sub_zero, map_add, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, hMJ,
      show RCLike.re (s • ((fromBlocks P (t • Q) (t • Q) R +
        s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜))⁻¹ * fromBlocks 0 Q Q 0).trace) =
        -(s * RCLike.re (-((fromBlocks P (t • Q) (t • Q) R +
          s • (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜))⁻¹ * fromBlocks 0 Q Q 0)).trace) by
        rw [RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, trace_neg, map_neg, mul_neg,
          neg_neg],
      re_trace_neg_inv_add_smul_one_mul_J hM hQ ht hs, ← sub_eq_add_neg]
    have h_inner :
        s⁻¹ * (2 * t * ∑ j : Fin (Fintype.card n), hQ.isHermitian.eigenvalues₀ j ^ 2) -
          2 * s * ∑ j : Fin (Fintype.card n), (t * hQ.isHermitian.eigenvalues₀ j ^ 2) /
            ((hQ.isHermitian.eigenvalues₀ j + s) ^ 2 -
              t ^ 2 * hQ.isHermitian.eigenvalues₀ j ^ 2) ≤
        s⁻¹ * (2 * t * ∑ j : Fin (Fintype.card n), hQ.isHermitian.eigenvalues₀ j ^ 2) -
          s * (2 * RCLike.re (-(((fromBlocks (P + s • 1) (t • Q) (t • Qᴴ)
            (R + s • 1))⁻¹).toBlocks₁₂ * Q).trace)) := by
      have hbd := PosDef.re_trace_neg_fromBlocks_add_smul_one_inv₁₂_mul_le hM hQ ht hs
      linarith [mul_le_mul_of_nonneg_left hbd (mul_nonneg zero_le_two hs.le)]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h_inner (Real.rpow_nonneg hs.le (β - 1)))
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨_, _, h1t, h2t⟩ := posDef_eig_denominators hQ ht hs j
    set μj := hQ.isHermitian.eigenvalues₀ j
    have hdiff_inv : (s + (1 - t) * μj)⁻¹ - (s + (1 + t) * μj)⁻¹ =
        (2 * t * μj) / ((μj + s) ^ 2 - t ^ 2 * μj ^ 2) := by
      rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ h2t h1t]
      congr 1 <;> ring
    simp only [Real.rpowIntegrand₁₂]
    calc μj * (s ^ (β - 1) * (s⁻¹ * ((1 + t) * μj) + s * (s + (1 + t) * μj)⁻¹ - 1) -
            s ^ (β - 1) * (s⁻¹ * ((1 - t) * μj) + s * (s + (1 - t) * μj)⁻¹ - 1))
        = s ^ (β - 1) * (s⁻¹ * (2 * t * μj ^ 2) -
            s * μj * ((s + (1 - t) * μj)⁻¹ - (s + (1 + t) * μj)⁻¹)) := by ring
      _ = s ^ (β - 1) * (s⁻¹ * (2 * t * μj ^ 2) -
            2 * s * (t * μj ^ 2 / ((μj + s) ^ 2 - t ^ 2 * μj ^ 2))) := by
          rw [hdiff_inv]; ring
  simpa only [hβ_p, hp_eq] using hb

end IntegralHelpers

private lemma schattenNorm_two_fromBlocks_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜} :
    schattenNorm 2 (fromBlocks P Q Qᴴ R) ^ (2 : ℝ) =
      schattenNorm 2 P ^ (2 : ℝ) + schattenNorm 2 R ^ (2 : ℝ) +
        ((2 : ℝ) ^ (2 : ℝ) - 2) * schattenNorm 2 Q ^ (2 : ℝ) := by
  have hr2 (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by norm_cast
  simp_rw [hr2, schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  rw [fromBlocks_conjTranspose, conjTranspose_conjTranspose, fromBlocks_multiply,
    trace_fromBlocks, trace_add, trace_add, trace_mul_comm Q Qᴴ]
  simp only [map_add]; norm_num; ring

private lemma audenaert_reduce_to_posDef {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {p : ℝ} (hp : 1 < p) (c : ℝ)
    (hpd : ∀ [Nonempty (m ⊕ n)] {P' Q' R' : Matrix (m ⊕ n) (m ⊕ n) 𝕜},
      (fromBlocks P' Q' Q'ᴴ R').PosDef → Q'.PosDef →
      c * schattenNorm p (fromBlocks P' Q' Q'ᴴ R') ^ p ≤
        c * (schattenNorm p P' ^ p + schattenNorm p R' ^ p +
          ((2 : ℝ) ^ p - 2) * schattenNorm p Q' ^ p)) :
    c * schattenNorm p (fromBlocks P Q Qᴴ R) ^ p ≤
      c * (schattenNorm p P ^ p + schattenNorm p R ^ p +
        ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [← schattenNorm_fromBlocks_topLeft (n := n) P hp0, ← schattenNorm_fromBlocks_topRight Q hp0,
    ← schattenNorm_fromBlocks_botRight (m := m) R hp0, ← schattenNorm_fromBlocks_pad P Q R hp0]
  obtain ⟨Q', R', hQ', hM', hsn⟩ :=
    PosSemidef.exists_polar_reduction_fromBlocks (PosSemidef.fromBlocks_pad hM)
  obtain ⟨hsnQ, hsnR, hsnM⟩ := hsn hp0
  rw [← hsnQ, ← hsnR, ← hsnM]
  let P₀ : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks P 0 0 0
  change c * schattenNorm p (fromBlocks P₀ Q' Q' R') ^ p ≤
    c * (schattenNorm p P₀ ^ p + schattenNorm p R' ^ p + ((2 : ℝ) ^ p - 2) * schattenNorm p Q' ^ p)
  rcases isEmpty_or_nonempty (m ⊕ n) with h_emp | h_ne
  · have h_emp2 : IsEmpty ((m ⊕ n) ⊕ (m ⊕ n)) :=
      ⟨fun x ↦ x.elim h_emp.false h_emp.false⟩
    have hM0 : fromBlocks P₀ Q' Q' R' = 0 := by ext i j; exact (h_emp2.false i).elim
    have hP0 : P₀ = 0 := by ext i j; exact (h_emp.false i).elim
    have hR0 : R' = 0 := by ext i j; exact (h_emp.false i).elim
    have hQ0 : Q' = 0 := by ext i j; exact (h_emp.false i).elim
    rw [hM0, hP0, hR0, hQ0]
    simp only [schattenNorm_zero hp0, Real.zero_rpow hp0.ne', add_zero, mul_zero, le_rfl]
  obtain ⟨hSum, hBlock⟩ := tendsto_audenaert_sides hp.le P₀ Q' R' hQ'.isHermitian
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hBlock) (tendsto_const_nhds.mul hSum) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨hQε, hMε⟩ := PosSemidef.fromBlocks_add_two_smul_one_posDef hM' hQ' hε
  simpa using hpd hMε hQε

end AudenaertHelpers

/-- **Audenaert block Schatten-norm inequality for `1 ≤ p ≤ 2`**: for any positive semidefinite
block matrix `fromBlocks P Q Qᴴ R` and `p ∈ [1, 2]`,
`‖fromBlocks P Q Qᴴ R‖_p^p ≤ ‖P‖_p^p + ‖R‖_p^p + (2^p - 2) ‖Q‖_p^p`. -/
theorem PosSemidef.schattenNorm_rpow_fromBlocks_le_of_mem_Icc_one_two
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
    schattenNorm p (fromBlocks P Q Qᴴ R) ^ p ≤
      schattenNorm p P ^ p + schattenNorm p R ^ p + ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp1
  · have hP : P.PosSemidef :=
      (by ext i j; rfl : (fromBlocks P Q Qᴴ R).submatrix .inl .inl = P) ▸ hM.submatrix Sum.inl
    have hR : R.PosSemidef :=
      (by ext i j; rfl : (fromBlocks P Q Qᴴ R).submatrix .inr .inr = R) ▸ hM.submatrix Sum.inr
    rw [PosSemidef.schattenNorm_rpow_eq_re_trace hM zero_lt_one,
      PosSemidef.schattenNorm_rpow_eq_re_trace hP zero_lt_one,
      PosSemidef.schattenNorm_rpow_eq_re_trace hR zero_lt_one,
      CFC.rpow_one _ hM.nonneg, CFC.rpow_one _ hP.nonneg, CFC.rpow_one _ hR.nonneg,
      trace_fromBlocks, map_add]; norm_num
  rcases eq_or_lt_of_le hp.2 with rfl | hp2
  · exact le_of_eq schattenNorm_two_fromBlocks_eq
  simpa using audenaert_reduce_to_posDef hM hp1 1 fun hMε hQε ↦
    audenaert_posDef_of_deriv_bound hMε hQε hp1 1 (by
      simpa using re_trace_rpow_mul_J_le hMε hQε ⟨hp1, hp2⟩)

private lemma schattenNorm_three_rpow {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι 𝕜} (hX : X.PosSemidef) :
    schattenNorm 3 X ^ (3 : ℝ) = RCLike.re (X * (X * X)).trace := by
  rw [PosSemidef.schattenNorm_rpow_eq_re_trace hX (by norm_num),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, CFC.rpow_natCast X 3 hX.nonneg]
  simp [pow_succ, Matrix.mul_assoc]

/-- **Audenaert block Schatten-norm inequality for `2 ≤ p ≤ 3`**: for any positive semidefinite
block matrix `fromBlocks P Q Qᴴ R` and `p ∈ [2, 3]`,
`‖P‖_p^p + ‖R‖_p^p + (2^p - 2) ‖Q‖_p^p ≤ ‖fromBlocks P Q Qᴴ R‖_p^p`. -/
theorem PosSemidef.le_schattenNorm_rpow_fromBlocks_of_mem_Icc_two_three
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {p : ℝ} (hp : p ∈ Icc (2 : ℝ) 3) :
    schattenNorm p P ^ p + schattenNorm p R ^ p + ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p ≤
      schattenNorm p (fromBlocks P Q Qᴴ R) ^ p := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp2
  · exact le_of_eq schattenNorm_two_fromBlocks_eq.symm
  rcases eq_or_lt_of_le hp.2 with rfl | hp3
  · have hp0 : (0 : ℝ) < 3 := by norm_num
    rw [← schattenNorm_fromBlocks_topLeft (n := n) P hp0, ← schattenNorm_fromBlocks_topRight Q hp0,
      ← schattenNorm_fromBlocks_botRight (m := m) R hp0, ← schattenNorm_fromBlocks_pad P Q R hp0]
    obtain ⟨Q', R', hQ', hM', hsn⟩ :=
      PosSemidef.exists_polar_reduction_fromBlocks (PosSemidef.fromBlocks_pad hM)
    obtain ⟨hsnQ, hsnR, hsnM⟩ := hsn hp0
    rw [← hsnQ, ← hsnR, ← hsnM]
    let P₀ : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks P 0 0 0
    change schattenNorm 3 P₀ ^ (3 : ℝ) + schattenNorm 3 R' ^ (3 : ℝ) +
        ((2 : ℝ) ^ (3 : ℝ) - 2) * schattenNorm 3 Q' ^ (3 : ℝ) ≤
      schattenNorm 3 (fromBlocks P₀ Q' Q' R') ^ (3 : ℝ)
    have hM'' : (fromBlocks P₀ Q' Q' R').PosSemidef := hM'
    have hP₀ : P₀.PosSemidef :=
      (by ext i j; rfl : (fromBlocks P₀ Q' Q' R').submatrix .inl .inl = P₀) ▸
        hM''.submatrix Sum.inl
    have hR' : R'.PosSemidef :=
      (by ext i j; rfl : (fromBlocks P₀ Q' Q' R').submatrix .inr .inr = R') ▸
        hM''.submatrix Sum.inr
    have hM_cube : (fromBlocks P₀ Q' Q' R' * (fromBlocks P₀ Q' Q' R' *
        fromBlocks P₀ Q' Q' R')).trace =
        (P₀ * (P₀ * P₀)).trace + (R' * (R' * R')).trace +
          3 • ((P₀ + R') * (Q' * Q')).trace := by
      simp only [fromBlocks_multiply, trace_fromBlocks, trace_add, Matrix.add_mul, Matrix.mul_add]
      rw [← Matrix.mul_assoc Q' Q' P₀, trace_mul_comm (Q' * Q') P₀,
        trace_mul_comm Q' (R' * Q'), Matrix.mul_assoc R' Q' Q',
        trace_mul_comm Q' (P₀ * Q'), Matrix.mul_assoc P₀ Q' Q',
        ← Matrix.mul_assoc Q' Q' R', trace_mul_comm (Q' * Q') R']
      module
    have hQ2 : (Q' * Q').PosSemidef := by
      simpa only [hQ'.isHermitian.eq] using posSemidef_conjTranspose_mul_self Q'
    have hdiff := posSemidef_re_trace_mul_nonneg
      (Matrix.le_iff.mp (PosSemidef.two_smul_le_add_of_fromBlocks hM'' hQ'.isHermitian)) hQ2
    rw [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, map_sub,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, sub_nonneg] at hdiff
    rw [schattenNorm_three_rpow hP₀, schattenNorm_three_rpow hR',
      schattenNorm_three_rpow hQ', schattenNorm_three_rpow hM'', hM_cube,
      map_add, map_add, map_nsmul, nsmul_eq_mul]
    norm_num at hdiff ⊢; linarith
  have h := audenaert_reduce_to_posDef hM (by linarith) (-1) fun hMε hQε ↦
    audenaert_posDef_of_deriv_bound hMε hQε (by linarith) (-1)
      (le_re_trace_rpow_mul_J hMε hQε ⟨hp2, hp3⟩)
  linarith

end PaperLib.Matrix
