module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Analysis.Matrix.UnitaryOrbit.Polar
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Convex.Monotone
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Convex and Concave Unitary-Orbit Matrix Inequalities

For finite Hermitian and positive semidefinite matrices over any `RCLike` field `𝕜` (`ℝ` or `ℂ`),
this module proves spectral intertwining between sorted eigenvalue order and unitary-orbit Loewner
dominance, monotone/antitone functional-calculus eigenvalue sorting, Bourin–Lee weighted-average
convex and concave unitary-orbit inequalities (with uniform-average and `CFC.rpow` corollaries),
Aujla–Bourin and Bourin–Lee convex sum inequalities, and concave sum inequalities (including
isometric sums on the positive definite cone via lower secant truncation).

## Main declarations

- `Matrix.IsHermitian.exists_mem_unitaryGroup_le_of_eigenvalues₀_le`,
  `Matrix.IsHermitian.exists_mem_unitaryGroup_conj_le_of_eigenvalues₀_le`,
  `Matrix.IsHermitian.eigenvalues₀_cfc_of_monotoneOn`,
  `Matrix.IsHermitian.eigenvalues₀_cfc_of_antitoneOn`
- `Matrix.IsHermitian.exists_mem_unitaryGroup_cfc_sum_smul_le`,
  `Matrix.IsHermitian.exists_mem_unitaryGroup_le_cfc_sum_smul`,
  `Matrix.PosSemidef.exists_mem_unitaryGroup_cfc_avg_le`,
  `Matrix.PosSemidef.exists_mem_unitaryGroup_le_cfc_avg`,
  `Matrix.PosSemidef.exists_mem_unitaryGroup_avg_rpow_le`,
  `Matrix.PosSemidef.exists_mem_unitaryGroup_le_avg_rpow`
- `Matrix.PosSemidef.exists_mem_unitaryGroup_cfc_add_ge`,
  `Matrix.PosSemidef.exists_mem_unitaryGroup_cfc_sum_ge`,
  `Matrix.PosSemidef.exists_mem_unitaryGroup_sum_rpow_le`
- `Matrix.PosSemidef.exists_mem_unitaryGroup_cfc_sum_le_of_map_zero`,
  `Matrix.PosSemidef.exists_isometry_cfc_sum_le_of_posDef`,
  `Matrix.PosSemidef.exists_mem_unitaryGroup_cfc_sum_le_of_posDef`,
  `Matrix.PosSemidef.exists_mem_unitaryGroup_cfc_sum_le`,
  `Matrix.PosSemidef.exists_mem_unitaryGroup_le_sum_rpow`
- `Matrix.posSemidef_noncomm_unitaryOrbit_witness_fin_two`,
  `Matrix.not_exists_mem_unitaryGroup_cfc_add_ge_const_one_fin_two`

## References

* Jean-Christophe Bourin, Eun-Young Lee, *A Pythagorean theorem for partitioned matrices*,
  arXiv:2011.13261 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix InnerProductSpace ComplexOrder MatrixOrder

namespace Matrix

section BasicHelpers

variable {𝕜 n : Type*} [RCLike 𝕜]

private lemma isHermitian_sum_smul {ι : Type*} (t : Finset ι) {X : ι → Matrix n n 𝕜}
    (hX : ∀ k ∈ t, (X k).IsHermitian) (w : ι → ℝ) : (∑ k ∈ t, w k • X k).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), conjTranspose_smul, RCLike.star_def,
      RCLike.conj_ofReal, (hX k hk).eq]

private lemma posSemidef_sum_finset {ι : Type*} (t : Finset ι) {X : ι → Matrix n n 𝕜}
    (hX : ∀ k ∈ t, (X k).PosSemidef) : (∑ k ∈ t, X k).PosSemidef := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hX a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hX k (Finset.mem_insert_of_mem hk))

open scoped Matrix.Norms.L2Operator in
private lemma eq_zero_of_conjTranspose_mul_self_eq_zero [Fintype n] {X : Matrix n n 𝕜}
    (hX : Xᴴ * X = 0) : X = 0 := by
  classical
  exact norm_eq_zero.mp (mul_self_eq_zero.mp <| by
    simpa only [star_eq_conjTranspose, hX, norm_zero] using
      (CStarRing.norm_star_mul_self (x := X)).symm)

end BasicHelpers

/-! ### 1. Spectral Intertwining and Monotone/Antitone Eigenvalue Sorting -/

section SpectralBridge

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma unitary_mul_conjTranspose (U : unitaryGroup n 𝕜) :
    (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 :=
  star_eq_conjTranspose (U : Matrix n n 𝕜) ▸ mem_unitaryGroup_iff.mp U.property

private lemma unitary_conjTranspose_mul (U : unitaryGroup n 𝕜) :
    (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 :=
  star_eq_conjTranspose (U : Matrix n n 𝕜) ▸ mem_unitaryGroup_iff'.mp U.property

private lemma isHermitian_cfc (f : ℝ → ℝ) (A : Matrix n n 𝕜) : (cfc f A).IsHermitian :=
  IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc

private lemma eigenvalues_eq_eigenvalues₀_symm {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i =
      hA.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i) := by
  simpa only [Equiv.apply_symm_apply] using hA.eigenvalues_apply_equivOfCardEq
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i)

private lemma eigenvalues₀_eq_of_unitary_conj {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (U : unitaryGroup n 𝕜)
    (h : A = (U : Matrix n n 𝕜) * B * (U : Matrix n n 𝕜)ᴴ) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h
  exact hB.eigenvalues₀_mul_mul_star U.property hA

private lemma cfc_unitary_conj {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (U : unitaryGroup n 𝕜) (f : ℝ → ℝ) :
    cfc f ((U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ) =
      (U : Matrix n n 𝕜) * cfc f A * (U : Matrix n n 𝕜)ᴴ := by
  have hUAU : ((U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ).IsHermitian := by
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hint : ((U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ) * (U : Matrix n n 𝕜) =
      (U : Matrix n n 𝕜) * A := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.mul_one]
  rw [← hUAU.cfc_mul_eq_mul_cfc hA hint f, Matrix.mul_assoc (cfc f _),
    unitary_mul_conjTranspose U, Matrix.mul_one]

private lemma unitary_conj_le_conj {A B : Matrix n n 𝕜} (hAB : A ≤ B) (U : unitaryGroup n 𝕜) :
    (U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ ≤
      (U : Matrix n n 𝕜) * B * (U : Matrix n n 𝕜)ᴴ := by
  rw [Matrix.le_iff, show (U : Matrix n n 𝕜) * B * (U : Matrix n n 𝕜)ᴴ -
      (U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ =
      (U : Matrix n n 𝕜) * (B - A) * (U : Matrix n n 𝕜)ᴴ by rw [Matrix.mul_sub, Matrix.sub_mul]]
  exact (Matrix.le_iff.mp hAB).mul_mul_conjTranspose_same (U : Matrix n n 𝕜)

/-- **Spectral intertwining (upper unitary orbit).** If Hermitian `A, B` satisfy
`hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k` for all `k`, then `∃ U, A ≤ U * B * Uᴴ`. -/
theorem IsHermitian.exists_mem_unitaryGroup_le_of_eigenvalues₀_le
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : ∀ k, hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k) :
    ∃ U : unitaryGroup n 𝕜, A ≤ (U : Matrix n n 𝕜) * B * (U : Matrix n n 𝕜)ᴴ := by
  let UA := hA.eigenvectorUnitary; let UB := hB.eigenvectorUnitary
  refine ⟨UA * star UB, ?_⟩
  have hspecA : A = (UA : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      (UA : Matrix n n 𝕜)ᴴ := by
    simpa [UA, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hA.spectral_theorem
  have hspecB : B = (UB : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hB.eigenvalues) *
      (UB : Matrix n n 𝕜)ᴴ := by
    simpa [UB, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hB.spectral_theorem
  have hdiff : ((UA * star UB : unitaryGroup n 𝕜) : Matrix n n 𝕜) * B *
        ((UA * star UB : unitaryGroup n 𝕜) : Matrix n n 𝕜)ᴴ - A =
      (UA : Matrix n n 𝕜) * diagonal (fun i ↦ ((hB.eigenvalues i - hA.eigenvalues i : ℝ) : 𝕜)) *
        (UA : Matrix n n 𝕜)ᴴ := by
    have hUBU : ((UA * star UB : unitaryGroup n 𝕜) : Matrix n n 𝕜) * B *
        ((UA * star UB : unitaryGroup n 𝕜) : Matrix n n 𝕜)ᴴ =
        (UA : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * (UA : Matrix n n 𝕜)ᴴ := by
      conv_lhs => rw [hspecB]
      simp only [Submonoid.coe_mul, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (UB : Matrix n n 𝕜)ᴴ, unitary_conjTranspose_mul UB, Matrix.one_mul,
        ← Matrix.mul_assoc (UB : Matrix n n 𝕜)ᴴ, unitary_conjTranspose_mul UB, Matrix.one_mul]
    conv_lhs => rw [hUBU, hspecA]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [Matrix.le_iff, hdiff]
  refine (posSemidef_diagonal_iff.mpr fun i ↦ ?_).mul_mul_conjTranspose_same (UA : Matrix n n 𝕜)
  rw [RCLike.ofReal_nonneg, sub_nonneg, eigenvalues_eq_eigenvalues₀_symm hA i,
    eigenvalues_eq_eigenvalues₀_symm hB i]
  exact hle _

/-- **Spectral intertwining (lower unitary orbit).** If Hermitian `A, B` satisfy
`hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k` for all `k`, then `∃ U, U * A * Uᴴ ≤ B`. -/
theorem IsHermitian.exists_mem_unitaryGroup_conj_le_of_eigenvalues₀_le
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : ∀ k, hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k) :
    ∃ U : unitaryGroup n 𝕜, (U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ ≤ B := by
  obtain ⟨V, hV⟩ := hA.exists_mem_unitaryGroup_le_of_eigenvalues₀_le hB hle
  refine ⟨star V, (unitary_conj_le_conj hV (star V)).trans_eq ?_⟩
  simp only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V : Matrix n n 𝕜)ᴴ, unitary_conjTranspose_mul V, Matrix.one_mul,
    Matrix.mul_one]

/-- **Monotone functional-calculus eigenvalue sorting.** If `f : ℝ → ℝ` is monotone nondecreasing on
`I` containing all eigenvalues of Hermitian `A`, then `(cfc f A).eigenvalues₀ k = f (λ_k(A))`. -/
theorem IsHermitian.eigenvalues₀_cfc_of_monotoneOn
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {f : ℝ → ℝ} {I : Set ℝ}
    (hf : MonotoneOn f I) (hI : ∀ j, hA.eigenvalues₀ j ∈ I) (k : Fin (Fintype.card n)) :
    (IsSelfAdjoint.isHermitian (IsSelfAdjoint.cfc (f := f) (a := A))).eigenvalues₀ k =
      f (hA.eigenvalues₀ k) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  exact congr_fun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_cfc f A)) finrank_euclideanSpace
    (hT.eigenvectorBasis finrank_euclideanSpace).toBasis
    (fun _ _ hij ↦ hf (hI _) (hI _) (hA.eigenvalues₀_antitone hij))
    (fun i ↦ by
      rw [OrthonormalBasis.coe_toBasis]
      exact hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f
        (hT.apply_eigenvectorBasis finrank_euclideanSpace i))) k

/-- **Antitone functional-calculus eigenvalue sorting.** If `f : ℝ → ℝ` is antitone on `I`
containing all eigenvalues of Hermitian `A`, then `(cfc f A).eigenvalues₀ k = f (λ_{n-1-k}(A))`. -/
theorem IsHermitian.eigenvalues₀_cfc_of_antitoneOn
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {f : ℝ → ℝ} {I : Set ℝ}
    (hf : AntitoneOn f I) (hI : ∀ j, hA.eigenvalues₀ j ∈ I) (k : Fin (Fintype.card n)) :
    (IsSelfAdjoint.isHermitian (IsSelfAdjoint.cfc (f := f) (a := A))).eigenvalues₀ k =
      f (hA.eigenvalues₀ k.rev) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  exact congr_fun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_cfc f A)) finrank_euclideanSpace
    ((hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm).toBasis
    (fun _ _ hij ↦ hf (hI _) (hI _) (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)))
    (fun i ↦ by
      rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply, Fin.revPerm_symm,
        Fin.revPerm_apply]
      exact hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f
        (hT.apply_eigenvectorBasis finrank_euclideanSpace i.rev))) k
end SpectralBridge

/-! ### 2. Bourin–Lee Weighted-Average Unitary-Orbit Inequalities -/

section BourinLeeAverage

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma re_inner_toEuclideanLin_eq_sum {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 =
      ∑ i : n, ‖⟪hA.eigenvectorBasis i, x⟫_𝕜‖ ^ 2 * hA.eigenvalues i := by
  conv_lhs => rw [← cfc_id' ℝ A hA.isSelfAdjoint]
  rw [re_inner_toEuclideanLin_cfc_eq_sum hA]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma re_inner_toEuclideanLin_mem_of_convex {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI : ∀ j, hA.eigenvalues₀ j ∈ I)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) : RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 ∈ I := by
  rw [re_inner_toEuclideanLin_eq_sum hA x]
  simpa only [smul_eq_mul] using hI_conv.sum_mem (fun _ _ ↦ sq_nonneg _)
    (by rw [hA.eigenvectorBasis.sum_sq_norm_inner_right x, hx, one_pow])
    (fun i _ ↦ eigenvalues_eq_eigenvalues₀_symm hA i ▸ hI _)

private lemma le_re_inner_toEuclideanLin_cfc_of_convexOn {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) (hI : ∀ j, hA.eigenvalues₀ j ∈ I)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    f (RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜) ≤ RCLike.re ⟪(cfc f A).toEuclideanLin x, x⟫_𝕜 := by
  rw [re_inner_toEuclideanLin_eq_sum hA x, re_inner_toEuclideanLin_cfc_eq_sum hA f x]
  simpa only [smul_eq_mul, mul_comm] using hf.map_sum_le (fun _ _ ↦ sq_nonneg _)
    (by rw [hA.eigenvectorBasis.sum_sq_norm_inner_right x, hx, one_pow])
    (fun i _ ↦ eigenvalues_eq_eigenvalues₀_symm hA i ▸ hI _)

private lemma re_inner_toEuclideanLin_cfc_le_of_concaveOn {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) (hI : ∀ j, hA.eigenvalues₀ j ∈ I)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    RCLike.re ⟪(cfc f A).toEuclideanLin x, x⟫_𝕜 ≤ f (RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜) := by
  have h := le_re_inner_toEuclideanLin_cfc_of_convexOn hA hf.neg hI hx
  rw [show cfc (-f) A = -cfc f A from cfc_neg f A, map_neg, LinearMap.neg_apply, inner_neg_left,
    map_neg, Pi.neg_apply] at h
  linarith

private lemma re_inner_toEuclideanLin_sum_smul {ι : Type*} (t : Finset ι)
    (X : ι → Matrix n n 𝕜) (w : ι → ℝ) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪(∑ k ∈ t, w k • X k).toEuclideanLin x, x⟫_𝕜 =
      ∑ k ∈ t, w k * RCLike.re ⟪(X k).toEuclideanLin x, x⟫_𝕜 := by
  rw [map_sum, LinearMap.sum_apply, sum_inner, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, LinearMap.smul_apply, inner_smul_left,
      RCLike.conj_ofReal, RCLike.re_ofReal_mul]

private lemma eigenvalues₀_sum_smul_mem_of_convex {ι : Type*} (t : Finset ι)
    {X : ι → Matrix n n 𝕜} (hX : ∀ k ∈ t, (X k).IsHermitian)
    {w : ι → ℝ} (hw : ∀ k ∈ t, 0 ≤ w k) (hw1 : ∑ k ∈ t, w k = 1)
    {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_eig : ∀ k (hk : k ∈ t), ∀ j, (hX k hk).eigenvalues₀ j ∈ I)
    (j : Fin (Fintype.card n)) : (isHermitian_sum_smul t hX w).eigenvalues₀ j ∈ I := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_sum_smul t hX w)
  let x := hT.eigenvectorBasis finrank_euclideanSpace j
  have hx1 : ‖x‖ = 1 := (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 j
  have heig : (isHermitian_sum_smul t hX w).eigenvalues₀ j =
      RCLike.re ⟪(∑ k ∈ t, w k • X k).toEuclideanLin x, x⟫_𝕜 := by
    rw [hT.apply_eigenvectorBasis finrank_euclideanSpace j, inner_smul_left, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul, inner_self_eq_norm_sq, hx1, one_pow, mul_one]; rfl
  rw [heig, re_inner_toEuclideanLin_sum_smul]
  simpa only [smul_eq_mul] using hI_conv.sum_mem hw hw1 fun k hk ↦
    re_inner_toEuclideanLin_mem_of_convex (hX k hk) hI_conv (hI_eig k hk) hx1

/-- **Bourin–Lee weighted-average convex unitary-orbit inequality.** For Hermitian matrices
`X k` (`k ∈ t`) whose spectra lie in a convex set `I ⊆ ℝ`, nonnegative weights summing to `1`,
and a monotone nondecreasing convex function `f : ℝ → ℝ` on `I`, there exists `U : unitaryGroup n 𝕜`
such that `cfc f (∑ k ∈ t, w k • X k) ≤ U * (∑ k ∈ t, w k • cfc f (X k)) * Uᴴ`. -/
theorem IsHermitian.exists_mem_unitaryGroup_cfc_sum_smul_le {ι : Type*}
    (t : Finset ι) {X : ι → Matrix n n 𝕜} (hX : ∀ k ∈ t, (X k).IsHermitian)
    {w : ι → ℝ} (hw : ∀ k ∈ t, 0 ≤ w k) (hw1 : ∑ k ∈ t, w k = 1)
    {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_eig : ∀ k (hk : k ∈ t), ∀ j, (hX k hk).eigenvalues₀ j ∈ I)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f I) (hf_conv : ConvexOn ℝ I f) :
    ∃ U : unitaryGroup n 𝕜,
      cfc f (∑ k ∈ t, w k • X k) ≤
        (U : Matrix n n 𝕜) * (∑ k ∈ t, w k • cfc f (X k)) * (U : Matrix n n 𝕜)ᴴ := by
  let A := ∑ k ∈ t, w k • X k; let B := ∑ k ∈ t, w k • cfc f (X k)
  have hA := isHermitian_sum_smul t hX w
  have hB := isHermitian_sum_smul t (fun k _ ↦ isHermitian_cfc f (X k)) w
  have hA_eig := eigenvalues₀_sum_smul_mem_of_convex t hX hw hw1 hI_conv hI_eig
  refine (isHermitian_cfc f A).exists_mem_unitaryGroup_le_of_eigenvalues₀_le hB fun j ↦ ?_
  rw [hA.eigenvalues₀_cfc_of_monotoneOn hf_mono hA_eig j]
  obtain ⟨V, hVdim, hVlow⟩ := (isSymmetric_toEuclideanLin_iff.mpr
    hA).exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace j
  obtain ⟨x, hxV, hx1, hxup⟩ := (isSymmetric_toEuclideanLin_iff.mpr
    hB).exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace j V hVdim
  calc f (hA.eigenvalues₀ j) ≤ f (RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜) :=
        hf_mono (hA_eig j) (re_inner_toEuclideanLin_mem_of_convex hA hI_conv hA_eig hx1)
          (hVlow x hxV hx1)
    _ ≤ ∑ k ∈ t, w k * f (RCLike.re ⟪(X k).toEuclideanLin x, x⟫_𝕜) := by
        rw [re_inner_toEuclideanLin_sum_smul]
        simpa only [smul_eq_mul] using hf_conv.map_sum_le hw hw1 fun k hk ↦
          re_inner_toEuclideanLin_mem_of_convex (hX k hk) hI_conv (hI_eig k hk) hx1
    _ ≤ RCLike.re ⟪B.toEuclideanLin x, x⟫_𝕜 := by
        rw [re_inner_toEuclideanLin_sum_smul]
        exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (le_re_inner_toEuclideanLin_cfc_of_convexOn (hX k hk) hf_conv (hI_eig k hk) hx1) (hw k hk)
    _ ≤ hB.eigenvalues₀ j := hxup

/-- **Bourin–Lee weighted-average concave unitary-orbit inequality.** For Hermitian matrices
`X k` (`k ∈ t`) whose spectra lie in a convex set `I ⊆ ℝ`, nonnegative weights summing to `1`,
and a monotone nondecreasing concave function `f : ℝ → ℝ` on `I`, there exists
`U : unitaryGroup n 𝕜` with `U * (∑ k ∈ t, w k • cfc f (X k)) * Uᴴ ≤ cfc f (∑ k ∈ t, w k • X k)`. -/
theorem IsHermitian.exists_mem_unitaryGroup_le_cfc_sum_smul {ι : Type*}
    (t : Finset ι) {X : ι → Matrix n n 𝕜} (hX : ∀ k ∈ t, (X k).IsHermitian)
    {w : ι → ℝ} (hw : ∀ k ∈ t, 0 ≤ w k) (hw1 : ∑ k ∈ t, w k = 1)
    {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_eig : ∀ k (hk : k ∈ t), ∀ j, (hX k hk).eigenvalues₀ j ∈ I)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f I) (hf_conc : ConcaveOn ℝ I f) :
    ∃ U : unitaryGroup n 𝕜,
      (U : Matrix n n 𝕜) * (∑ k ∈ t, w k • cfc f (X k)) * (U : Matrix n n 𝕜)ᴴ ≤
        cfc f (∑ k ∈ t, w k • X k) := by
  let A := ∑ k ∈ t, w k • X k; let B := ∑ k ∈ t, w k • cfc f (X k)
  have hA := isHermitian_sum_smul t hX w
  have hB := isHermitian_sum_smul t (fun k _ ↦ isHermitian_cfc f (X k)) w
  have hA_eig := eigenvalues₀_sum_smul_mem_of_convex t hX hw hw1 hI_conv hI_eig
  refine hB.exists_mem_unitaryGroup_conj_le_of_eigenvalues₀_le (isHermitian_cfc f A) fun j ↦ ?_
  rw [hA.eigenvalues₀_cfc_of_monotoneOn hf_mono hA_eig j]
  obtain ⟨V, hVdim, hVlow⟩ := (isSymmetric_toEuclideanLin_iff.mpr
    hB).exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace j
  obtain ⟨x, hxV, hx1, hxup⟩ := (isSymmetric_toEuclideanLin_iff.mpr
    hA).exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace j V hVdim
  calc hB.eigenvalues₀ j ≤ RCLike.re ⟪B.toEuclideanLin x, x⟫_𝕜 := hVlow x hxV hx1
    _ ≤ ∑ k ∈ t, w k * f (RCLike.re ⟪(X k).toEuclideanLin x, x⟫_𝕜) := by
        rw [re_inner_toEuclideanLin_sum_smul]
        exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (re_inner_toEuclideanLin_cfc_le_of_concaveOn (hX k hk) hf_conc (hI_eig k hk) hx1)
          (hw k hk)
    _ ≤ f (RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜) := by
        rw [re_inner_toEuclideanLin_sum_smul]
        simpa only [smul_eq_mul] using hf_conc.le_map_sum hw hw1 fun k hk ↦
          re_inner_toEuclideanLin_mem_of_convex (hX k hk) hI_conv (hI_eig k hk) hx1
    _ ≤ f (hA.eigenvalues₀ j) :=
        hf_mono (re_inner_toEuclideanLin_mem_of_convex hA hI_conv hA_eig hx1) (hA_eig j) hxup

/-- Uniform-average Bourin–Lee convex unitary-orbit inequality on `Fin r` (`0 < r`). -/
theorem PosSemidef.exists_mem_unitaryGroup_cfc_avg_le {r : ℕ} (hr : 0 < r)
    {X : Fin r → Matrix n n 𝕜} (hX : ∀ k, (X k).PosSemidef)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_conv : ConvexOn ℝ (Set.Ici 0) f) :
    ∃ U : unitaryGroup n 𝕜,
      cfc f ((1 / (r : ℝ)) • ∑ k : Fin r, X k) ≤
        (U : Matrix n n 𝕜) * ((1 / (r : ℝ)) • ∑ k : Fin r, cfc f (X k)) *
          (U : Matrix n n 𝕜)ᴴ := by
  simpa only [Finset.smul_sum] using IsHermitian.exists_mem_unitaryGroup_cfc_sum_smul_le
    Finset.univ (fun k _ ↦ (hX k).isHermitian) (w := fun _ ↦ 1 / (r : ℝ))
    (fun _ _ ↦ by positivity) (by simp [Nat.cast_ne_zero.mpr hr.ne']) (convex_Ici 0)
    (fun k _ j ↦ (hX k).eigenvalues₀_nonneg j) hf_mono hf_conv

/-- Uniform-average Bourin–Lee concave unitary-orbit inequality on `Fin r` (`0 < r`). -/
theorem PosSemidef.exists_mem_unitaryGroup_le_cfc_avg {r : ℕ} (hr : 0 < r)
    {X : Fin r → Matrix n n 𝕜} (hX : ∀ k, (X k).PosSemidef)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) :
    ∃ U : unitaryGroup n 𝕜,
      (U : Matrix n n 𝕜) * ((1 / (r : ℝ)) • ∑ k : Fin r, cfc f (X k)) * (U : Matrix n n 𝕜)ᴴ ≤
        cfc f ((1 / (r : ℝ)) • ∑ k : Fin r, X k) := by
  simpa only [Finset.smul_sum] using IsHermitian.exists_mem_unitaryGroup_le_cfc_sum_smul
    Finset.univ (fun k _ ↦ (hX k).isHermitian) (w := fun _ ↦ 1 / (r : ℝ))
    (fun _ _ ↦ by positivity) (by simp [Nat.cast_ne_zero.mpr hr.ne']) (convex_Ici 0)
    (fun k _ j ↦ (hX k).eigenvalues₀_nonneg j) hf_mono hf_conc

/-- Uniform-average convex `CFC.rpow` unitary-orbit inequality for `1 ≤ q`. -/
theorem PosSemidef.exists_mem_unitaryGroup_avg_rpow_le {r : ℕ} (hr : 0 < r)
    {X : Fin r → Matrix n n 𝕜} (hX : ∀ k, (X k).PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    ∃ U : unitaryGroup n 𝕜,
      ((1 / (r : ℝ)) • ∑ k : Fin r, X k) ^ q ≤
        (U : Matrix n n 𝕜) * ((1 / (r : ℝ)) • ∑ k : Fin r, X k ^ q) * (U : Matrix n n 𝕜)ᴴ := by
  obtain ⟨U, hU⟩ := PosSemidef.exists_mem_unitaryGroup_cfc_avg_le hr hX
    (fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy (zero_le_one.trans hq)) (convexOn_rpow hq)
  rw [← CFC.rpow_eq_cfc_real ((posSemidef_sum_finset Finset.univ fun k _ ↦ hX k).smul
    (by positivity : (0 : ℝ) ≤ 1 / r)).nonneg] at hU
  exact ⟨U, by simpa only [CFC.rpow_eq_cfc_real (hX _).nonneg] using hU⟩

/-- Uniform-average concave `CFC.rpow` unitary-orbit inequality for `0 < q ≤ 1`. -/
theorem PosSemidef.exists_mem_unitaryGroup_le_avg_rpow {r : ℕ} (hr : 0 < r)
    {X : Fin r → Matrix n n 𝕜} (hX : ∀ k, (X k).PosSemidef) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ U : unitaryGroup n 𝕜,
      (U : Matrix n n 𝕜) * ((1 / (r : ℝ)) • ∑ k : Fin r, X k ^ q) * (U : Matrix n n 𝕜)ᴴ ≤
        ((1 / (r : ℝ)) • ∑ k : Fin r, X k) ^ q := by
  obtain ⟨U, hU⟩ := PosSemidef.exists_mem_unitaryGroup_le_cfc_avg hr hX
    (fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy hq0.le) (Real.concaveOn_rpow hq0.le hq1)
  rw [← CFC.rpow_eq_cfc_real ((posSemidef_sum_finset Finset.univ fun k _ ↦ hX k).smul
    (by positivity : (0 : ℝ) ≤ 1 / r)).nonneg] at hU
  exact ⟨U, by simpa only [CFC.rpow_eq_cfc_real (hX _).nonneg] using hU⟩
end BourinLeeAverage

/-! ### 3. Aujla–Bourin and Bourin–Lee Convex Unitary-Orbit Sum Inequalities -/

section AujlaBourin

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma hermitianRangeProj_mul_eq_of_le {A S : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hS : S.PosSemidef) (hAS : A ≤ S) :
    S.hermitianRangeProj * A = A ∧ A * S.hermitianRangeProj = A := by
  set Q : Matrix n n 𝕜 := 1 - S.hermitianRangeProj
  have hP_h := isHermitian_hermitianRangeProj S
  have hQ_h : Q.IsHermitian := isHermitian_one.sub hP_h
  have hQS : Q * S = 0 := by
    rw [show Q = 1 - S.hermitianRangeProj from rfl, Matrix.sub_mul, Matrix.one_mul,
      hermitianRangeProj_mul_eq hS.isHermitian, sub_self]
  have hQAQ : Q * A * Q = 0 := by
    have h := (Matrix.le_iff.mp hAS).mul_mul_conjTranspose_same Q
    rw [hQ_h.eq, Matrix.mul_sub Q S A, Matrix.sub_mul (Q * S) (Q * A) Q, hQS, Matrix.zero_mul] at h
    exact le_antisymm (Matrix.le_iff.mpr h)
      (by simpa only [hQ_h.eq] using (hA.mul_mul_conjTranspose_same Q).nonneg)
  have hAsQ : CFC.sqrt A * Q = 0 := eq_zero_of_conjTranspose_mul_self_eq_zero <| by
    have hAs_h := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
    simp only [conjTranspose_mul, hQ_h.eq, hAs_h.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A hA.nonneg,
      ← Matrix.mul_assoc, hQAQ]
  have hAP : A * S.hermitianRangeProj = A := by
    have hAQ : A * Q = 0 := by
      rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg, Matrix.mul_assoc, hAsQ, Matrix.mul_zero]
    rw [show Q = 1 - S.hermitianRangeProj from rfl, Matrix.mul_sub, Matrix.mul_one,
      sub_eq_zero] at hAQ
    exact hAQ.symm
  exact ⟨by simpa only [conjTranspose_mul, hA.isHermitian.eq, hP_h.eq] using
    congrArg conjTranspose hAP, hAP⟩

private lemma hermitianRangeProj_le_one {R : Matrix n n 𝕜} : R.hermitianRangeProj ≤ 1 := by
  have hQ_h : (1 - R.hermitianRangeProj).IsHermitian :=
    isHermitian_one.sub (isHermitian_hermitianRangeProj R)
  rw [Matrix.le_iff, show 1 - R.hermitianRangeProj =
      (1 - R.hermitianRangeProj)ᴴ * (1 - R.hermitianRangeProj) by
    rw [hQ_h.eq]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      hermitianRangeProj_mul_self]; abel]
  exact posSemidef_conjTranspose_mul_self _

private lemma cfc_sqrt_sign_mul_hermitianRangeProj {S : Matrix n n 𝕜} (hS : S.PosSemidef)
    {g : ℝ → ℝ} (hg0 : g 0 = 0) {σ : ℝ} (hσS : (σ • cfc g S).PosSemidef) :
    CFC.sqrt (σ • cfc g S) * S.hermitianRangeProj = CFC.sqrt (σ • cfc g S) := by
  have hH_cfc : CFC.sqrt (σ • cfc g S) = cfc (fun t : ℝ ↦ Real.sqrt (σ * g t)) S := by
    rw [cfc_sqrt_eq_cfc_real_sqrt hσS,
      (cfc_const_mul σ g S (S.finite_real_spectrum.continuousOn g)).symm]
    exact (cfc_comp Real.sqrt (fun t : ℝ ↦ σ * g t) S hS.isHermitian.isSelfAdjoint
      Real.continuous_sqrt.continuousOn (S.finite_real_spectrum.continuousOn _)).symm
  rw [hH_cfc, hermitianRangeProj_eq_cfc_indicator hS.isHermitian,
    ← cfc_mul _ _ S (S.finite_real_spectrum.continuousOn _)
      (S.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun t _ ↦ by by_cases ht : t = 0 <;> simp [ht, hg0]

private lemma exists_unitary_conj_hermitian_sq {X Y : Matrix n n 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ∃ W : unitaryGroup n 𝕜,
      X * (Y * Y) * X = (W : Matrix n n 𝕜) * (Y * (X * X) * Y) * (W : Matrix n n 𝕜)ᴴ := by
  obtain ⟨W, hW, hgram⟩ := exists_mem_unitaryGroup_conj_gram (X * Y)
  exact ⟨⟨W, hW⟩, by simpa only [conjTranspose_mul, hX.eq, hY.eq, Matrix.mul_assoc] using hgram⟩

private lemma quadratic_compression_convex_bound {S K : Matrix n n 𝕜}
    (hS : S.PosSemidef) (hK : K.PosSemidef) (hK1 : K ≤ 1)
    {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ (Set.Ici 0) g) (hg0 : g 0 = 0)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    g (RCLike.re ⟪(CFC.sqrt K * S * CFC.sqrt K).toEuclideanLin x, x⟫_𝕜) ≤
      RCLike.re ⟪(CFC.sqrt K * cfc g S * CFC.sqrt K).toEuclideanLin x, x⟫_𝕜 := by
  let Ks := CFC.sqrt K; let v := Ks.toEuclideanLin x
  have hKs_symm : Ks.toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
  have hconj (T : Matrix n n 𝕜) :
      ⟪(Ks * T * Ks).toEuclideanLin x, x⟫_𝕜 = ⟪T.toEuclideanLin v, v⟫_𝕜 := by
    rw [show (Ks * T * Ks).toEuclideanLin x = Ks.toEuclideanLin (T.toEuclideanLin v) by
      simp [v, toEuclideanLin, toLpLin_mul_same], hKs_symm]
  change g (RCLike.re ⟪(Ks * S * Ks).toEuclideanLin x, x⟫_𝕜) ≤
    RCLike.re ⟪(Ks * cfc g S * Ks).toEuclideanLin x, x⟫_𝕜
  rw [hconj S, hconj (cfc g S)]
  by_cases hv : v = 0
  · simp [hv, hg0]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let θ : ℝ := ‖v‖ ^ 2; let y : EuclideanSpace 𝕜 n := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have hθ1 : θ ≤ 1 := by
    have hKs_norm : θ = RCLike.re ⟪K.toEuclideanLin x, x⟫_𝕜 := by
      have h1 : ⟪v, v⟫_𝕜 = ⟪K.toEuclideanLin x, x⟫_𝕜 := by
        rw [← hKs_symm, show Ks.toEuclideanLin (Ks.toEuclideanLin x) = K.toEuclideanLin x by
          rw [← CFC.sqrt_mul_sqrt_self K hK.nonneg]; simp [Ks, toEuclideanLin, toLpLin_mul_same]]
      simpa only [θ, inner_self_eq_norm_sq] using congrArg RCLike.re h1
    have hdiff := (isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp hK1)).re_inner_nonneg_left x
    rw [map_sub, LinearMap.sub_apply, inner_sub_left, map_sub, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply, inner_self_eq_norm_sq, hx, one_pow] at hdiff
    linarith
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hv_pos.ne']
  have hscale (T : Matrix n n 𝕜) :
      RCLike.re ⟪T.toEuclideanLin v, v⟫_𝕜 = θ * RCLike.re ⟪T.toEuclideanLin y, y⟫_𝕜 := by
    have hv_eq : v = ((‖v‖ : ℝ) : 𝕜) • y := by
      rw [show y = ((‖v‖⁻¹ : ℝ) : 𝕜) • v from rfl, smul_smul, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ hv_pos.ne', RCLike.ofReal_one, one_smul]
    conv_lhs => rw [hv_eq]
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
      ← RCLike.ofReal_mul, ← sq, RCLike.re_ofReal_mul]
  rw [hscale S, hscale (cfc g S)]
  have hsubhom : g (θ * RCLike.re ⟪S.toEuclideanLin y, y⟫_𝕜) ≤
      θ * g (RCLike.re ⟪S.toEuclideanLin y, y⟫_𝕜) := by
    simpa only [smul_eq_mul, mul_zero, zero_add, hg0] using
      hg_conv.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
        ((isPositive_toEuclideanLin_iff.mpr hS).re_inner_nonneg_left y)
        (sub_nonneg.mpr hθ1) (sq_nonneg _) (sub_add_cancel 1 θ)
  exact hsubhom.trans (mul_le_mul_of_nonneg_left
    (le_re_inner_toEuclideanLin_cfc_of_convexOn hS.isHermitian hg_conv
      hS.eigenvalues₀_nonneg hy_norm) (sq_nonneg _))

private lemma aujla_bourin_single_summand {S A K H : Matrix n n 𝕜}
    (hS : S.PosSemidef) (hK : K.PosSemidef) (hK1 : K ≤ 1)
    (hRKR : CFC.sqrt S * K * CFC.sqrt S = A)
    {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ (Set.Ici 0) g) (hg0 : g 0 = 0)
    (hg_mono : MonotoneOn g (Set.Ici 0) ∨ AntitoneOn g (Set.Ici 0))
    {σ : ℝ} (hσ2 : σ * σ = 1) (hH : H.PosSemidef) (hHH : H * H = σ • cfc g S) :
    ∃ U : unitaryGroup n 𝕜,
      (U : Matrix n n 𝕜) * cfc g A * (U : Matrix n n 𝕜)ᴴ ≤ σ • (H * K * H) := by
  let R := CFC.sqrt S; let Ks := CFC.sqrt K
  have hR_h : R.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hKs_h : Ks.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
  have hKsKs : Ks * Ks = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  let M := Ks * S * Ks; let N := Ks * cfc g S * Ks
  have hM_psd : M.PosSemidef := by simpa only [M, hKs_h.eq] using hS.mul_mul_conjTranspose_same Ks
  have hN_herm : N.IsHermitian := by
    simp only [N, IsHermitian, conjTranspose_mul, hKs_h.eq, (isHermitian_cfc g S).eq,
      Matrix.mul_assoc]
  have hHKH_herm : (σ • (H * K * H)).IsHermitian :=
    (show (H * K * H).IsHermitian by
      simp only [IsHermitian, conjTranspose_mul, hH.isHermitian.eq, hK.isHermitian.eq,
        Matrix.mul_assoc]).smul (IsSelfAdjoint.all σ)
  have heig_AM : (isHermitian_cfc g A).eigenvalues₀ = (isHermitian_cfc g M).eigenvalues₀ := by
    obtain ⟨W, hW⟩ := exists_unitary_conj_hermitian_sq hR_h hKs_h
    rw [hKsKs, CFC.sqrt_mul_sqrt_self S hS.nonneg, hRKR] at hW
    exact eigenvalues₀_eq_of_unitary_conj _ _ W (hW ▸ cfc_unitary_conj hM_psd.isHermitian W g)
  have heig_NH : hHKH_herm.eigenvalues₀ = hN_herm.eigenvalues₀ := by
    obtain ⟨W, hW⟩ := exists_unitary_conj_hermitian_sq hH.isHermitian hKs_h
    rw [hKsKs] at hW
    exact eigenvalues₀_eq_of_unitary_conj hHKH_herm hN_herm W (by
      rw [hW]; simp only [Matrix.mul_smul, Matrix.smul_mul, hHH, smul_smul, hσ2, one_smul, N])
  refine (isHermitian_cfc g A).exists_mem_unitaryGroup_conj_le_of_eigenvalues₀_le hHKH_herm
    fun j ↦ ?_
  rw [heig_AM, heig_NH]
  rcases hg_mono with hg_inc | hg_dec
  · rw [hM_psd.isHermitian.eigenvalues₀_cfc_of_monotoneOn hg_inc hM_psd.eigenvalues₀_nonneg j]
    obtain ⟨V, hVdim, hVlow⟩ := (isSymmetric_toEuclideanLin_iff.mpr
      hM_psd.isHermitian).exists_submodule_forall_unit_eigenvalue_le_re_inner
      finrank_euclideanSpace j
    obtain ⟨x, hxV, hx1, hxup⟩ := (isSymmetric_toEuclideanLin_iff.mpr
      hN_herm).exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace j V hVdim
    exact (hg_inc (hM_psd.eigenvalues₀_nonneg j)
      ((isPositive_toEuclideanLin_iff.mpr hM_psd).re_inner_nonneg_left x) (hVlow x hxV hx1)).trans
      ((quadratic_compression_convex_bound hS hK hK1 hg_conv hg0 hx1).trans hxup)
  · rw [hM_psd.isHermitian.eigenvalues₀_cfc_of_antitoneOn hg_dec hM_psd.eigenvalues₀_nonneg j]
    have hM_symm := isSymmetric_toEuclideanLin_iff.mpr hM_psd.isHermitian
    let b := hM_symm.eigenvectorBasis finrank_euclideanSpace
    obtain ⟨x, hxV, hx1, hxup⟩ := (isSymmetric_toEuclideanLin_iff.mpr
      hN_herm).exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace j
      (b.spanIndices ↑(Finset.Ici j.rev))
      (by rw [b.finrank_spanIndices, Fin.card_Ici, Fin.val_rev]; have := j.isLt; omega)
    have hMx_le : RCLike.re ⟪M.toEuclideanLin x, x⟫_𝕜 ≤ hM_psd.isHermitian.eigenvalues₀ j.rev := by
      simpa only [hx1, one_pow, mul_one] using hM_symm.re_inner_apply_self_le_of_mem_spanIndices
        finrank_euclideanSpace (fun _ hi ↦ hM_psd.isHermitian.eigenvalues₀_antitone
          (by simpa using hi)) hxV
    exact (hg_dec ((isPositive_toEuclideanLin_iff.mpr hM_psd).re_inner_nonneg_left x)
      (hM_psd.eigenvalues₀_nonneg j.rev) hMx_le).trans
      ((quadratic_compression_convex_bound hS hK hK1 hg_conv hg0 hx1).trans hxup)

private lemma posSemidef_exists_mem_unitaryGroup_cfc_add_ge_of_map_zero
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ (Set.Ici 0) g) (hg0 : g 0 = 0)
    (hg_mono : MonotoneOn g (Set.Ici 0) ∨ AntitoneOn g (Set.Ici 0)) :
    ∃ U V : unitaryGroup n 𝕜,
      (U : Matrix n n 𝕜) * cfc g A * (U : Matrix n n 𝕜)ᴴ +
        (V : Matrix n n 𝕜) * cfc g B * (V : Matrix n n 𝕜)ᴴ ≤ cfc g (A + B) := by
  let S := A + B; have hS : S.PosSemidef := hA.add hB
  let R := CFC.sqrt S; let Rp := R.hermitianPseudoInverse; let P := R.hermitianRangeProj
  have hRp_h : Rp.IsHermitian := isHermitian_hermitianPseudoInverse R
  have hP_eq : P = S.hermitianRangeProj := hermitianRangeProj_cfc_sqrt hS
  have hRRp : R * Rp = P := (hermitianRangeProj_def R).symm
  have hRpR : Rp * R = P := by rw [← (commute_hermitianPseudoInverse R).eq, hRRp]
  let K := Rp * A * Rp; let L := Rp * B * Rp
  have hK : K.PosSemidef := by simpa only [K, hRp_h.eq] using hA.mul_mul_conjTranspose_same Rp
  have hL : L.PosSemidef := by simpa only [L, hRp_h.eq] using hB.mul_mul_conjTranspose_same Rp
  have hKL : K + L = P := by
    calc K + L = Rp * S * Rp := by simp only [K, L, S, Matrix.mul_add, Matrix.add_mul]
      _ = (Rp * R) * (R * Rp) := by
          rw [← CFC.sqrt_mul_sqrt_self S hS.nonneg]; simp only [Matrix.mul_assoc]; rfl
      _ = P := by rw [hRpR, hRRp, hermitianRangeProj_mul_self R]
  have hRCR {C : Matrix n n 𝕜} (hC : C.PosSemidef) (hCS : C ≤ S) : R * (Rp * C * Rp) * R = C := by
    have hPC := hP_eq ▸ hermitianRangeProj_mul_eq_of_le hC hS hCS
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R, hRRp, ← Matrix.mul_assoc P, hPC.1, hRpR, hPC.2]
  obtain ⟨σ, hσ2, hσS⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ (σ • cfc g S).PosSemidef := by
    rcases hg_mono with hinc | hdec
    · refine ⟨1, by norm_num, ?_⟩; rw [one_smul]
      exact posSemidef_cfc_of_nonneg fun x hx ↦ by
        have hx0 := spectrum_nonneg_of_nonneg hS.nonneg hx
        simpa only [hg0] using hinc (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx0 hx0
    · refine ⟨-1, by norm_num, ?_⟩; rw [neg_one_smul, ← cfc_neg]
      exact posSemidef_cfc_of_nonneg fun x hx ↦ by
        have hx0 := spectrum_nonneg_of_nonneg hS.nonneg hx
        linarith [show g x ≤ 0 by
          simpa only [hg0] using hdec (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx0 hx0]
  let H := CFC.sqrt (σ • cfc g S)
  have hH : H.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hHH : H * H = σ • cfc g S := CFC.sqrt_mul_sqrt_self _ hσS.nonneg
  have hHP : H * P = H := hP_eq ▸ cfc_sqrt_sign_mul_hermitianRangeProj hS hg0 hσS
  obtain ⟨U, hU⟩ := aujla_bourin_single_summand hS hK
    ((show K ≤ P by rw [← hKL]; exact Matrix.le_iff.mpr (by simpa using hL)).trans
      hermitianRangeProj_le_one)
    (hRCR hA (Matrix.le_iff.mpr (by simpa [S] using hB))) hg_conv hg0 hg_mono hσ2 hH hHH
  obtain ⟨V, hV⟩ := aujla_bourin_single_summand hS hL
    ((show L ≤ P by rw [← hKL]; exact Matrix.le_iff.mpr (by simpa using hK)).trans
      hermitianRangeProj_le_one)
    (hRCR hB (Matrix.le_iff.mpr (by simpa [S] using hA))) hg_conv hg0 hg_mono hσ2 hH hHH
  refine ⟨U, V, (add_le_add hU hV).trans_eq ?_⟩
  rw [← smul_add, ← Matrix.add_mul, ← Matrix.mul_add, hKL, hHP, hHH, smul_smul, hσ2, one_smul]

/-- **Aujla–Bourin and Bourin–Lee convex unitary-orbit inequality for two summands.** For positive
semidefinite `A, B`, convex `g` on `[0, ∞)` with `g 0 ≤ 0` and monotone or antitone on `[0, ∞)`,
there exist `U, V : unitaryGroup n 𝕜` with `U * cfc g A * Uᴴ + V * cfc g B * Vᴴ ≤ cfc g (A + B)`. -/
theorem PosSemidef.exists_mem_unitaryGroup_cfc_add_ge
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ (Set.Ici 0) g) (hg0 : g 0 ≤ 0)
    (hg_mono : MonotoneOn g (Set.Ici 0) ∨ AntitoneOn g (Set.Ici 0)) :
    ∃ U V : unitaryGroup n 𝕜,
      (U : Matrix n n 𝕜) * cfc g A * (U : Matrix n n 𝕜)ᴴ +
        (V : Matrix n n 𝕜) * cfc g B * (V : Matrix n n 𝕜)ᴴ ≤ cfc g (A + B) := by
  let g₀ : ℝ → ℝ := fun t ↦ g t - g 0
  have hg₀_conv : ConvexOn ℝ (Set.Ici 0) g₀ :=
    ⟨hg_conv.1, fun x hx y hy a b ha hb hab ↦ by
      have h := hg_conv.2 hx hy ha hb hab; simp only [g₀, smul_eq_mul] at h ⊢; nlinarith⟩
  have hg₀_mono : MonotoneOn g₀ (Set.Ici 0) ∨ AntitoneOn g₀ (Set.Ici 0) :=
    hg_mono.imp (fun h _ hx _ hy hxy ↦ sub_le_sub_right (h hx hy hxy) (g 0))
      (fun h _ hx _ hy hxy ↦ sub_le_sub_right (h hx hy hxy) (g 0))
  obtain ⟨U, V, hUV⟩ := posSemidef_exists_mem_unitaryGroup_cfc_add_ge_of_map_zero
    hA hB hg₀_conv (sub_self (g 0)) hg₀_mono
  have hshift (M : Matrix n n 𝕜) (hM : M.IsHermitian) :
      cfc g M = cfc g₀ M + g 0 • (1 : Matrix n n 𝕜) := by
    rw [show cfc g₀ M = cfc g M - g 0 • (1 : Matrix n n 𝕜) by
      dsimp only [g₀]; rw [cfc_sub g (fun _ ↦ g 0) M (M.finite_real_spectrum.continuousOn _)
        (M.finite_real_spectrum.continuousOn _), cfc_const (g 0) M hM.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one], sub_add_cancel]
  have hg0_le : g 0 • (1 : Matrix n n 𝕜) ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, ← neg_smul]; exact PosSemidef.one.smul (neg_nonneg.mpr hg0)
  refine ⟨U, V, ?_⟩
  rw [hshift A hA.isHermitian, hshift B hB.isHermitian, hshift (A + B) (hA.add hB).isHermitian]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    unitary_mul_conjTranspose]
  have hadd := add_le_add hUV (add_le_add (le_refl (g 0 • (1 : Matrix n n 𝕜))) hg0_le)
  rw [add_zero] at hadd
  exact (le_of_eq (by abel)).trans hadd

/-- **Aujla–Bourin and Bourin–Lee convex unitary-orbit inequality for finite sums.** For nonempty
`t`, PSD `X k`, convex `g` on `[0, ∞)` with `g 0 ≤ 0` and monotone or antitone on `[0, ∞)`,
there exist `U k` with `∑ k ∈ t, U k * cfc g (X k) * (U k)ᴴ ≤ cfc g (∑ k ∈ t, X k)`. -/
theorem PosSemidef.exists_mem_unitaryGroup_cfc_sum_ge {ι : Type*}
    {t : Finset ι} (ht : t.Nonempty) {X : ι → Matrix n n 𝕜}
    (hX : ∀ k ∈ t, (X k).PosSemidef) {g : ℝ → ℝ}
    (hg_conv : ConvexOn ℝ (Set.Ici 0) g) (hg0 : g 0 ≤ 0)
    (hg_mono : MonotoneOn g (Set.Ici 0) ∨ AntitoneOn g (Set.Ici 0)) :
    ∃ U : ι → unitaryGroup n 𝕜,
      ∑ k ∈ t, (U k : Matrix n n 𝕜) * cfc g (X k) * (U k : Matrix n n 𝕜)ᴴ ≤
        cfc g (∑ k ∈ t, X k) := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ ↦ 1, by simp⟩
  | cons a s ha hs ih =>
    have hXs : ∀ k ∈ s, (X k).PosSemidef := fun k hk ↦ hX k (Finset.mem_cons_of_mem hk)
    obtain ⟨Us, hUs⟩ := ih hXs
    obtain ⟨Ua, V, hadd⟩ := (hX a (Finset.mem_cons_self a s)).exists_mem_unitaryGroup_cfc_add_ge
      (posSemidef_sum_finset s hXs) hg_conv hg0 hg_mono
    refine ⟨fun k ↦ if k = a then Ua else V * Us k, ?_⟩
    rw [Finset.sum_cons, Finset.sum_cons]; simp only [↓reduceIte]
    have htail :
        ∑ k ∈ s, ((if k = a then Ua else V * Us k : unitaryGroup n 𝕜) : Matrix n n 𝕜) *
          cfc g (X k) *
          ((if k = a then Ua else V * Us k : unitaryGroup n 𝕜) : Matrix n n 𝕜)ᴴ =
        (V : Matrix n n 𝕜) * (∑ k ∈ s, (Us k : Matrix n n 𝕜) * cfc g (X k) * (Us k : Matrix n n 𝕜)ᴴ)
          * (V : Matrix n n 𝕜)ᴴ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp only [show k ≠ a from fun h ↦ ha (h ▸ hk), ↓reduceIte, Submonoid.coe_mul,
          conjTranspose_mul, Matrix.mul_assoc]
    rw [htail]; exact (add_le_add le_rfl (unitary_conj_le_conj hUs V)).trans hadd

/-- Finite-sum convex `CFC.rpow` unitary-orbit inequality for `1 ≤ q`. -/
theorem PosSemidef.exists_mem_unitaryGroup_sum_rpow_le {ι : Type*}
    {t : Finset ι} (ht : t.Nonempty) {X : ι → Matrix n n 𝕜}
    (hX : ∀ k ∈ t, (X k).PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    ∃ U : ι → unitaryGroup n 𝕜,
      ∑ k ∈ t, (U k : Matrix n n 𝕜) * (X k ^ q) * (U k : Matrix n n 𝕜)ᴴ ≤
        (∑ k ∈ t, X k) ^ q := by
  obtain ⟨U, hU⟩ := PosSemidef.exists_mem_unitaryGroup_cfc_sum_ge ht hX (convexOn_rpow hq)
    (by rw [Real.zero_rpow (zero_lt_one.trans_le hq).ne'])
    (Or.inl fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy (zero_le_one.trans hq))
  rw [← CFC.rpow_eq_cfc_real (posSemidef_sum_finset t hX).nonneg] at hU
  exact ⟨U, (le_of_eq (Finset.sum_congr rfl fun k hk ↦ by
    rw [CFC.rpow_eq_cfc_real (hX k hk).nonneg])).trans hU⟩
end AujlaBourin

/-! ### 4. Concave Unitary-Orbit Matrix Inequalities -/

section ConcaveOrbit

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma cfc_sum_le_of_concaveOn_and_monotoneOn {ι : Type*}
    {t : Finset ι} (ht : t.Nonempty) {X : ι → Matrix n n 𝕜}
    (hX : ∀ k ∈ t, (X k).PosSemidef) {φ : ℝ → ℝ}
    (hφ_conc : ConcaveOn ℝ (Set.Ici 0) φ) (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ0 : 0 ≤ φ 0) :
    ∃ U : ι → unitaryGroup n 𝕜,
      cfc φ (∑ k ∈ t, X k) ≤
        ∑ k ∈ t, (U k : Matrix n n 𝕜) * cfc φ (X k) * (U k : Matrix n n 𝕜)ᴴ := by
  let g : ℝ → ℝ := fun x ↦ -φ x
  have hg_conv : ConvexOn ℝ (Set.Ici 0) g :=
    ⟨hφ_conc.1, fun x hx y hy a b ha hb hab ↦ by
      simpa only [g, smul_eq_mul, mul_neg, ← neg_add] using neg_le_neg (hφ_conc.2 hx hy ha hb hab)⟩
  obtain ⟨U, hU⟩ := PosSemidef.exists_mem_unitaryGroup_cfc_sum_ge ht hX hg_conv
    (neg_nonpos.mpr hφ0) (Or.inr fun _ hx _ hy hxy ↦ neg_le_neg (hφ_mono hx hy hxy))
  refine ⟨U, neg_le_neg_iff.mp ?_⟩
  rw [← cfc_neg φ (∑ k ∈ t, X k), ← Finset.sum_neg_distrib]
  refine (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)).trans hU
  dsimp only [g]; rw [cfc_neg, Matrix.mul_neg, Matrix.neg_mul]

private lemma secantTrunc_properties {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Ici 0) φ)
    (hnn : ∀ x, 0 ≤ x → 0 ≤ φ x) {δ : ℝ} (hδ : 0 < δ) :
    let ϕ : ℝ → ℝ := fun t ↦ if t ≤ δ then (t / δ) * φ δ else φ t
    ϕ 0 = 0 ∧ (∀ t, 0 ≤ t → 0 ≤ ϕ t) ∧ (∀ t, 0 ≤ t → ϕ t ≤ φ t) ∧
      (∀ t, δ ≤ t → ϕ t = φ t) ∧ ConcaveOn ℝ (Set.Ici 0) ϕ := by
  intro ϕ
  have hϕ_le_φ : ∀ t, 0 ≤ t → ϕ t ≤ φ t := fun t ht ↦ by
    dsimp only [ϕ]; split_ifs with h
    · have ha1 : 0 ≤ 1 - t / δ := sub_nonneg.mpr ((div_le_one hδ).mpr h)
      have hconc := hφ.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hδ.le ha1 (div_nonneg ht hδ.le)
        (sub_add_cancel 1 (t / δ))
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ t hδ.ne'] at hconc
      linarith [mul_nonneg ha1 (hnn 0 le_rfl)]
    · exact le_rfl
  have hϕ_le_ray : ∀ t, 0 ≤ t → ϕ t ≤ (t / δ) * φ δ := fun t ht ↦ by
    dsimp only [ϕ]; split_ifs with h
    · exact le_rfl
    · have ht_pos : 0 < t := hδ.trans (lt_of_not_ge h)
      have hb1 : 0 ≤ 1 - δ / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr (le_of_not_ge h))
      have hconc := hφ.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht hb1 (div_nonneg hδ.le ht_pos.le)
        (sub_add_cancel 1 (δ / t))
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ δ ht_pos.ne'] at hconc
      calc φ t = (t / δ) * ((δ / t) * φ t) := by
            rw [← mul_assoc, show (t / δ) * (δ / t) = 1 by field_simp [ht_pos.ne', hδ.ne'], one_mul]
        _ ≤ (t / δ) * φ δ := mul_le_mul_of_nonneg_left
            (by linarith [mul_nonneg hb1 (hnn 0 le_rfl)]) (div_nonneg ht_pos.le hδ.le)
  refine ⟨by simp [ϕ, hδ.le], fun t ht ↦ ?_, hϕ_le_φ, fun t ht ↦ ?_, convex_Ici 0, ?_⟩
  · dsimp only [ϕ]; split_ifs
    · exact mul_nonneg (div_nonneg ht hδ.le) (hnn δ hδ.le)
    · exact hnn t ht
  · dsimp only [ϕ]; split_ifs with h
    · rw [le_antisymm h ht, div_self hδ.ne', one_mul]
    · rfl
  · intro x hx y hy a b ha hb hab; simp only [smul_eq_mul]
    by_cases hz : a * x + b * y ≤ δ <;> simp only [ϕ, hz, ↓reduceIte]
    · exact (add_le_add (mul_le_mul_of_nonneg_left (hϕ_le_ray x hx) ha)
        (mul_le_mul_of_nonneg_left (hϕ_le_ray y hy) hb)).trans_eq (by ring)
    · exact (add_le_add (mul_le_mul_of_nonneg_left (hϕ_le_φ x hx) ha)
        (mul_le_mul_of_nonneg_left (hϕ_le_φ y hy) hb)).trans
        (by simpa only [smul_eq_mul] using hφ.2 hx hy ha hb hab)

/-- **Zero-vanishing concave unitary-orbit inequality.** For a nonempty finite family of PSD
matrices `X k` and concave monotone `φ : ℝ → ℝ` on `[0, ∞)` with `φ 0 = 0`, there exist unitaries
`U k` such that `cfc φ (∑ k ∈ t, X k) ≤ ∑ k ∈ t, U k * cfc φ (X k) * (U k)ᴴ`. -/
theorem PosSemidef.exists_mem_unitaryGroup_cfc_sum_le_of_map_zero {ι : Type*}
    {t : Finset ι} (ht : t.Nonempty) {X : ι → Matrix n n 𝕜}
    (hX : ∀ k ∈ t, (X k).PosSemidef) {φ : ℝ → ℝ}
    (hφ_conc : ConcaveOn ℝ (Set.Ici 0) φ) (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ0 : φ 0 = 0) :
    ∃ U : ι → unitaryGroup n 𝕜,
      cfc φ (∑ k ∈ t, X k) ≤
        ∑ k ∈ t, (U k : Matrix n n 𝕜) * cfc φ (X k) * (U k : Matrix n n 𝕜)ᴴ :=
  cfc_sum_le_of_concaveOn_and_monotoneOn ht hX hφ_conc hφ_mono hφ0.ge

/-- **Isometric concave unitary-orbit inequality on the positive definite cone.** If `B k` are PSD,
`U k` are isometries (`(U k)ᴴ * U k = 1`), `∑ U k * B k * (U k)ᴴ` is positive definite, and `φ` is
concave and nonnegative on `[0, ∞)`, then there exist isometries `V k` such that
`cfc φ (∑ U k * B k * (U k)ᴴ) ≤ ∑ V k * cfc φ (B k) * (V k)ᴴ`. -/
theorem PosSemidef.exists_isometry_cfc_sum_le_of_posDef {ι : Type*} {β : ι → Type*}
    [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)]
    {t : Finset ι} (ht : t.Nonempty)
    {B : ∀ k, Matrix (β k) (β k) 𝕜} (hB : ∀ k ∈ t, (B k).PosSemidef)
    {U : ∀ k, Matrix n (β k) 𝕜} (hU : ∀ k ∈ t, (U k)ᴴ * U k = 1)
    (hpos : (∑ k ∈ t, U k * B k * (U k)ᴴ).PosDef)
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Set.Ici 0) φ) (hφ_nn : ∀ x, 0 ≤ x → 0 ≤ φ x) :
    ∃ V : ∀ k, Matrix n (β k) 𝕜,
      (∀ k ∈ t, (V k)ᴴ * V k = 1) ∧
        cfc φ (∑ k ∈ t, U k * B k * (U k)ᴴ) ≤ ∑ k ∈ t, V k * cfc φ (B k) * (V k)ᴴ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨U, hU, le_of_eq (Subsingleton.elim _ _)⟩
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_min_image Finset.univ hpos.isHermitian.eigenvalues Finset.univ_nonempty
  let r₀ := hpos.isHermitian.eigenvalues i₀
  let ϕ : ℝ → ℝ := fun x ↦ if x ≤ r₀ then (x / r₀) * φ r₀ else φ x
  obtain ⟨hϕ0, hϕ_nn, hϕ_le, hϕ_eq, hϕ_conc⟩ :=
    secantTrunc_properties hφ_conc hφ_nn (hpos.eigenvalues_pos i₀)
  obtain ⟨W, hW⟩ := PosSemidef.exists_mem_unitaryGroup_cfc_sum_le_of_map_zero ht
    (fun k hk ↦ (hB k hk).mul_mul_conjTranspose_same (U k)) hϕ_conc
    (hϕ_conc.monotoneOn_of_bddBelow (not_bddAbove_Ici 0)
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hϕ_nn x hx⟩) hϕ0
  have hM_eq : cfc φ (∑ k ∈ t, U k * B k * (U k)ᴴ) = cfc ϕ (∑ k ∈ t, U k * B k * (U k)ᴴ) :=
    cfc_congr fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hpos.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
      exact (hϕ_eq _ (hi₀ i (Finset.mem_univ i))).symm
  refine ⟨fun k ↦ (W k : Matrix n n 𝕜) * U k, fun k hk ↦ ?_, hM_eq ▸ hW.trans
    (Finset.sum_le_sum fun k hk ↦ ?_)⟩
  · simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W k : Matrix n n 𝕜)ᴴ, unitary_conjTranspose_mul (W k),
      Matrix.one_mul, hU k hk]
  · rw [(hB k hk).isHermitian.cfc_isometry_conj_of_map_zero (hU k hk) hϕ0]
    have hle_B : cfc ϕ (B k) ≤ cfc φ (B k) := by
      rw [Matrix.le_iff, ← nonneg_iff_posSemidef, ← cfc_sub φ ϕ (B k)
        ((B k).finite_real_spectrum.continuousOn _) ((B k).finite_real_spectrum.continuousOn _)]
      exact cfc_nonneg fun x hx ↦
        sub_nonneg.mpr (hϕ_le x (spectrum_nonneg_of_nonneg (hB k hk).nonneg hx))
    have hconj := (Matrix.le_iff.mp hle_B).mul_mul_conjTranspose_same ((W k : Matrix n n 𝕜) * U k)
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff] at hconj
    change (W k : Matrix n n 𝕜) * (U k * cfc ϕ (B k) * (U k)ᴴ) * (W k : Matrix n n 𝕜)ᴴ ≤ _
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using hconj

/-- **Positive-definite concave unitary-orbit inequality** (via lower secant truncation). -/
theorem PosSemidef.exists_mem_unitaryGroup_cfc_sum_le_of_posDef {ι : Type*}
    {t : Finset ι} (ht : t.Nonempty) {X : ι → Matrix n n 𝕜}
    (hX : ∀ k ∈ t, (X k).PosSemidef) (hpos : (∑ k ∈ t, X k).PosDef) {φ : ℝ → ℝ}
    (hφ_conc : ConcaveOn ℝ (Set.Ici 0) φ) (hφ_nn : ∀ x, 0 ≤ x → 0 ≤ φ x) :
    ∃ U : ι → unitaryGroup n 𝕜,
      cfc φ (∑ k ∈ t, X k) ≤
        ∑ k ∈ t, (U k : Matrix n n 𝕜) * cfc φ (X k) * (U k : Matrix n n 𝕜)ᴴ := by
  obtain ⟨V, hV, hle⟩ := PosSemidef.exists_isometry_cfc_sum_le_of_posDef ht hX
    (U := fun _ ↦ (1 : Matrix n n 𝕜)) (fun _ _ ↦ by simp)
    (by simpa only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using hpos) hφ_conc hφ_nn
  classical
  refine ⟨fun k ↦ if hk : k ∈ t then ⟨V k, mem_unitaryGroup_iff'.mpr (hV k hk)⟩ else 1, ?_⟩
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hle
  exact hle.trans_eq (Finset.sum_congr rfl fun k hk ↦ by simp [hk])

/-- **General concave unitary-orbit inequality for sums of positive semidefinite matrices.** For
any nonempty finite family of PSD matrices `X k` (`k ∈ t`) over `𝕜` and any nonnegative concave
`φ : ℝ → ℝ` on `[0, ∞)`, there exist `U k : unitaryGroup n 𝕜` such that
`cfc φ (∑ k ∈ t, X k) ≤ ∑ k ∈ t, U k * cfc φ (X k) * (U k)ᴴ`. -/
theorem PosSemidef.exists_mem_unitaryGroup_cfc_sum_le {ι : Type*}
    {t : Finset ι} (ht : t.Nonempty) {X : ι → Matrix n n 𝕜}
    (hX : ∀ k ∈ t, (X k).PosSemidef) {φ : ℝ → ℝ}
    (hφ_conc : ConcaveOn ℝ (Set.Ici 0) φ) (hφ_nn : ∀ x, 0 ≤ x → 0 ≤ φ x) :
    ∃ U : ι → unitaryGroup n 𝕜,
      cfc φ (∑ k ∈ t, X k) ≤
        ∑ k ∈ t, (U k : Matrix n n 𝕜) * cfc φ (X k) * (U k : Matrix n n 𝕜)ᴴ :=
  cfc_sum_le_of_concaveOn_and_monotoneOn ht hX hφ_conc
    (hφ_conc.monotoneOn_of_bddBelow (not_bddAbove_Ici 0)
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hφ_nn x hx⟩)
    (hφ_nn 0 le_rfl)

/-- Finite-sum concave `CFC.rpow` unitary-orbit inequality for `0 < q ≤ 1`. -/
theorem PosSemidef.exists_mem_unitaryGroup_le_sum_rpow {ι : Type*}
    {t : Finset ι} (ht : t.Nonempty) {X : ι → Matrix n n 𝕜}
    (hX : ∀ k ∈ t, (X k).PosSemidef) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ U : ι → unitaryGroup n 𝕜,
      (∑ k ∈ t, X k) ^ q ≤
        ∑ k ∈ t, (U k : Matrix n n 𝕜) * (X k ^ q) * (U k : Matrix n n 𝕜)ᴴ := by
  obtain ⟨U, hU⟩ := PosSemidef.exists_mem_unitaryGroup_cfc_sum_le ht hX
    (Real.concaveOn_rpow hq0.le hq1) (fun x hx ↦ Real.rpow_nonneg hx q)
  rw [← CFC.rpow_eq_cfc_real (posSemidef_sum_finset t hX).nonneg] at hU
  exact ⟨U, hU.trans (le_of_eq (Finset.sum_congr rfl fun k hk ↦ by
    rw [CFC.rpow_eq_cfc_real (hX k hk).nonneg]))⟩

end ConcaveOrbit

/-! ### 5. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- **Non-commuting `Fin 2` complex positive semidefinite witness** satisfying Bourin–Lee convex
and concave averages (`q = 2, 1/2`), Aujla–Bourin convex sum (`q = 2`), and general concave sum
(`φ(t) = 1 + √t`, `φ 0 = 1 > 0`). -/
theorem posSemidef_noncomm_unitaryOrbit_witness_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ A * B ≠ B * A ∧
        (∃ U : unitaryGroup (Fin 2) ℂ, ((1 / (2 : ℝ)) • (A + B)) ^ (2 : ℝ) ≤
          (U : Matrix (Fin 2) (Fin 2) ℂ) * ((1 / (2 : ℝ)) • (A ^ (2 : ℝ) + B ^ (2 : ℝ))) *
            (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) ∧
        (∃ U : unitaryGroup (Fin 2) ℂ, (U : Matrix (Fin 2) (Fin 2) ℂ) *
            ((1 / (2 : ℝ)) • (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ))) *
            (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ≤ ((1 / (2 : ℝ)) • (A + B)) ^ (1 / 2 : ℝ)) ∧
        (∃ U V : unitaryGroup (Fin 2) ℂ,
          (U : Matrix (Fin 2) (Fin 2) ℂ) * (A ^ (2 : ℝ)) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ +
          (V : Matrix (Fin 2) (Fin 2) ℂ) * (B ^ (2 : ℝ)) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ≤
            (A + B) ^ (2 : ℝ)) ∧
        (∃ U V : unitaryGroup (Fin 2) ℂ, cfc (fun t : ℝ ↦ 1 + Real.sqrt t) (A + B) ≤
          (U : Matrix (Fin 2) (Fin 2) ℂ) * cfc (fun t : ℝ ↦ 1 + Real.sqrt t) A *
            (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ +
          (V : Matrix (Fin 2) (Fin 2) ℂ) * cfc (fun t : ℝ ↦ 1 + Real.sqrt t) B *
            (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
  let C : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then ![1, Complex.I] j else 0
  let B : Matrix (Fin 2) (Fin 2) ℂ := Cᴴ * C
  have hA : A.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hB : B.PosSemidef := posSemidef_conjTranspose_mul_self C
  have hne : A * B ≠ B * A := fun h ↦ by
    have h01 := congr_fun₂ h 0 1; simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_two] at h01
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![A, B]
  have hX : ∀ k : Fin 2, (X k).PosSemidef := fun k ↦ by fin_cases k <;> assumption
  have hφ_conc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ 1 + Real.sqrt t) :=
    (concaveOn_const (1 : ℝ) (convex_Ici 0)).add <| by
      rw [show Real.sqrt = fun x : ℝ ↦ x ^ (1 / 2 : ℝ) from funext Real.sqrt_eq_rpow]
      exact Real.concaveOn_rpow (by norm_num) (by norm_num)
  refine ⟨A, B, hA, hB, hne,
    by simpa only [X, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
      using PosSemidef.exists_mem_unitaryGroup_avg_rpow_le (by norm_num : 0 < 2) hX
        (by norm_num : (1 : ℝ) ≤ 2),
    by simpa only [X, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
      using PosSemidef.exists_mem_unitaryGroup_le_avg_rpow (by norm_num : 0 < 2) hX
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1), ?_, ?_⟩
  · obtain ⟨U, hU⟩ := PosSemidef.exists_mem_unitaryGroup_sum_rpow_le Finset.univ_nonempty
      (fun k _ ↦ hX k) (by norm_num : (1 : ℝ) ≤ 2)
    exact ⟨U 0, U 1, by simpa [X, Fin.sum_univ_two] using hU⟩
  · obtain ⟨U, hU⟩ := PosSemidef.exists_mem_unitaryGroup_cfc_sum_le Finset.univ_nonempty
      (fun k _ ↦ hX k) hφ_conc (fun _ _ ↦ by positivity)
    exact ⟨U 0, U 1, by simpa [X, Fin.sum_univ_two] using hU⟩

/-- **Hypothesis-sharpness witness for `PosSemidef.exists_mem_unitaryGroup_cfc_add_ge`.** For
`g(t) = 1` (`g 0 = 1 > 0`) and `A = B = 0`, no unitaries give `U g(A) Uᴴ + V g(B) Vᴴ ≤ g(A+B)`. -/
theorem not_exists_mem_unitaryGroup_cfc_add_ge_const_one_fin_two :
    let g : ℝ → ℝ := fun _ ↦ 1; let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    ConvexOn ℝ (Set.Ici 0) g ∧ MonotoneOn g (Set.Ici 0) ∧ AntitoneOn g (Set.Ici 0) ∧
      ¬ ∃ U V : unitaryGroup (Fin 2) ℝ,
          (U : Matrix (Fin 2) (Fin 2) ℝ) * cfc g A * (U : Matrix (Fin 2) (Fin 2) ℝ)ᴴ +
            (V : Matrix (Fin 2) (Fin 2) ℝ) * cfc g A * (V : Matrix (Fin 2) (Fin 2) ℝ)ᴴ ≤
            cfc g (A + A) := by
  dsimp only; let g : ℝ → ℝ := fun _ ↦ 1; let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  refine ⟨convexOn_const 1 (convex_Ici 0), fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, ?_⟩
  rintro ⟨U, V, hUV⟩
  rw [add_zero, show cfc g A = (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      rw [cfc_const (1 : ℝ) A isHermitian_zero.isSelfAdjoint, map_one],
    Matrix.mul_one, Matrix.mul_one, unitary_mul_conjTranspose U, unitary_mul_conjTranspose V,
    Matrix.le_iff] at hUV
  have hv := hUV.dotProduct_mulVec_nonneg ![1, 0]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply, Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
  norm_num at hv
end Witnesses
end Matrix
