module

public import PaperLib.RepresentationTheory.Character.RegularFourier
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# Random-Walk Spectral Correspondence, Hermitian Bounds, and Non-Abelian $S_3$ Witnesses

This module proves the complete general spectral correspondence for right- and left-invariant random
walks on arbitrary (possibly non-abelian) finite groups, derives central diagonalization and
Hermitian spectral convergence bounds for symmetric walks, and instantiates concrete non-abelian
witnesses on $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,3)$.

## Main declarations

- `Representation.charpoly_fourierTransform_leftRegular`,
  `Representation.charpoly_rightWalkMatrix`,
  `Representation.charpoly_leftWalkMatrix`: exact characteristic-polynomial factorization
  $\chi_{P_f}(X) = \chi_{L_f}(X) = \prod_{i \in I} \chi_{\widehat{f}(\rho_i)}(X)^{d_i}$.
- `Representation.hasEigenvalue_rightWalkMatrix_iff`,
  `Representation.hasEigenvalue_leftWalkMatrix_iff`,
  `Representation.mem_spectrum_rightWalkMatrix_iff`: exact eigenvalue and spectrum correspondence.
- `Representation.rootMultiplicity_charpoly_rightWalkMatrix`,
  `Representation.finrank_eigenspace_rightWalkMatrix`,
  `Representation.finrank_eigenspace_leftWalkMatrix`:
  algebraic and geometric multiplicity formulas on arbitrary finite groups.
- `Representation.charpoly_rightWalkMatrix_of_isConjInvariant`,
  `Representation.hasEigenvalue_rightWalkMatrix_iff_of_isConjInvariant`,
  `Representation.finrank_eigenspace_rightWalkMatrix_of_isConjInvariant`,
  `Representation.peterWeylRightMatrix_diagonalize_of_isConjInvariant`: central walk spectrum and
  unitary diagonalization.
- `Representation.isHermitian_toMatrix_fourierTransform`,
  `Representation.im_eq_zero_of_hasEigenvalue_fourierTransform`,
  `Representation.im_eq_zero_of_hasEigenvalue_rightWalkMatrix`,
  `Representation.norm_le_one_of_hasEigenvalue_fourierTransform`,
  `Representation.norm_le_one_of_hasEigenvalue_rightWalkMatrix`,
  `Representation.diaconis_shahshahani_upper_bound_symmetric_eigenvalues`,
  `Representation.diaconis_shahshahani_upper_bound_spectral_gap`: reality, contraction, and
  Hermitian spectral convergence bounds.
- `Representation.witness_s3_lazy_transpositions`,
  `Representation.witness_s3_two_swaps`: concrete central and non-central witnesses on $S_3$.

## References

* Yang Chen, Xuanrui Hu, *Spectra and eigenspaces of non-normal Cayley graphs*, arXiv:2504.04134
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace Matrix MonoidAlgebra

namespace Representation

open TauCeti

/-! ### 1. General Non-Abelian Spectral Correspondence -/

section WalkSpectralCorrespondence

private lemma rootMultiplicity_prod_pow {κ : Type*} (s : Finset κ) (p : κ → Polynomial ℂ)
    (d : κ → ℕ) (hp : ∀ i ∈ s, p i ≠ 0) (μ : ℂ) :
    (∏ i ∈ s, p i ^ d i).rootMultiplicity μ = ∑ i ∈ s, d i * (p i).rootMultiplicity μ := by
  classical
  have hpow : ∀ (q : Polynomial ℂ) (n : ℕ), q ≠ 0 →
      (q ^ n).rootMultiplicity μ = n * q.rootMultiplicity μ := fun q n hq ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih]
      ring
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hprod_ne : (∏ j ∈ s, p j ^ d j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _ (hp j (Finset.mem_insert_of_mem hj))
    have hpi : p i ≠ 0 := hp i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hpi) hprod_ne),
      hpow (p i) (d i) hpi, ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)]

private lemma finrank_eigenspace_conj {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (e : M₁ ≃ₗ[ℂ] M₂) (φ : Module.End ℂ M₁) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (e.conj φ) μ) =
      Module.finrank ℂ (Module.End.eigenspace φ μ) := by
  have hmap : Module.End.eigenspace (e.conj φ) μ =
      (Module.End.eigenspace φ μ).map e.toLinearMap := by
    ext y
    simp only [Module.End.mem_eigenspace_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      LinearEquiv.conj_apply]
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      apply e.injective
      simpa [map_smul] using hy
    · rintro ⟨x, hx, rfl⟩
      simp [hx, map_smul]
  rw [hmap, LinearEquiv.finrank_map_eq]

variable {G : Type*} [Group G] [Fintype G]
  {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

include hind hcard

/-- **Characteristic polynomial factorization of the left-regular Fourier transform**:
$\chi_{\widehat{f}(\rho_{\mathrm{reg}})}(X) =
\prod_{i \in I} \chi_{\widehat{f}(\rho_i)}(X)^{d_i}$. -/
theorem charpoly_fourierTransform_leftRegular (f : G → ℂ) :
    (fourierTransform f (Representation.leftRegular ℂ G)).charpoly =
      ∏ i : ι, (fourierTransform f (ρ i)).charpoly ^ Module.finrank ℂ (V i) := by
  classical
  let b : ∀ i : ι, Module.Basis (Fin (Module.finrank ℂ (V i))) ℂ (V i) :=
    fun i ↦ Module.finBasis ℂ (V i)
  let e := peterWeylLinearEquiv ρ hind hcard b
  rw [← LinearEquiv.charpoly_conj e, ← LinearMap.charpoly_toMatrix _
      (Pi.basis fun p : (Σ i : ι, Fin (Module.finrank ℂ (V i))) ↦ b p.1),
    toMatrix_conj_peterWeylLinearEquiv_fourierTransform, Matrix.charpoly_blockDiagonal',
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcongr : ∏ x : Fin (Module.finrank ℂ (V i)),
        (fourierTransform f (ρ (⟨i, x⟩ : Σ j : ι, Fin (Module.finrank ℂ (V j))).1)).charpoly =
      ∏ _x : Fin (Module.finrank ℂ (V i)), (fourierTransform f (ρ i)).charpoly :=
    Finset.prod_congr rfl fun _ _ ↦ rfl
  rw [Finset.prod_congr rfl fun _ _ ↦ LinearMap.charpoly_toMatrix _ _, hcongr,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Characteristic polynomial factorization of `rightWalkMatrix f`** on an arbitrary finite
group $G$:
$\chi_{P_f}(X) = \prod_{i \in I} \chi_{\widehat{f}(\rho_i)}(X)^{d_i}$. -/
theorem charpoly_rightWalkMatrix [DecidableEq G] (f : G → ℂ) :
    (rightWalkMatrix f).charpoly =
      ∏ i : ι, (fourierTransform f (ρ i)).charpoly ^ Module.finrank ℂ (V i) := by
  rw [← charpoly_fourierTransform_leftRegular_eq_rightWalkMatrix,
    charpoly_fourierTransform_leftRegular ρ hind hcard f]

/-- **Characteristic polynomial factorization of `leftWalkMatrix f`** on an arbitrary finite
group $G$:
$\chi_{L_f}(X) = \prod_{i \in I} \chi_{\widehat{f}(\rho_i)}(X)^{d_i}$. -/
theorem charpoly_leftWalkMatrix [DecidableEq G] (f : G → ℂ) :
    (leftWalkMatrix f).charpoly =
      ∏ i : ι, (fourierTransform f (ρ i)).charpoly ^ Module.finrank ℂ (V i) := by
  rw [leftWalkMatrix_eq_reindex_rightWalkMatrix_transpose, Matrix.charpoly_reindex,
    Matrix.charpoly_transpose, charpoly_rightWalkMatrix ρ hind hcard f]

omit [Fintype ι] in
/-- **Complete general non-abelian eigenvalue correspondence** for `rightWalkMatrix f`:
$\mu$ is an eigenvalue of `(rightWalkMatrix f).toLin'` iff $\mu$ is an eigenvalue of
$\widehat{f}(\rho_i)$ for some irreducible representation $\rho_i$. -/
theorem hasEigenvalue_rightWalkMatrix_iff [Finite ι] [DecidableEq G] (f : G → ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (rightWalkMatrix f)) μ ↔
      ∃ i : ι, Module.End.HasEigenvalue (fourierTransform f (ρ i)) μ := by
  cases nonempty_fintype ι
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin,
    charpoly_rightWalkMatrix ρ hind hcard f, Polynomial.IsRoot.def, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, hi⟩
    refine ⟨i, (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr ?_⟩
    rw [Polynomial.eval_pow, pow_eq_zero_iff (Representation.IsIrreducible.finrank_pos
      (inferInstance : (ρ i).IsIrreducible)).ne'] at hi
    exact hi
  · rintro ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [Polynomial.eval_pow, (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hi,
      zero_pow (Representation.IsIrreducible.finrank_pos
        (inferInstance : (ρ i).IsIrreducible)).ne']

omit [Fintype ι] in
/-- **Complete general non-abelian eigenvalue correspondence** for `leftWalkMatrix f`:
$\mu$ is an eigenvalue of `(leftWalkMatrix f).toLin'` iff $\mu$ is an eigenvalue of
$\widehat{f}(\rho_i)$ for some irreducible representation $\rho_i$. -/
theorem hasEigenvalue_leftWalkMatrix_iff [Finite ι] [DecidableEq G] (f : G → ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (leftWalkMatrix f)) μ ↔
      ∃ i : ι, Module.End.HasEigenvalue (fourierTransform f (ρ i)) μ := by
  cases nonempty_fintype ι
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin,
    charpoly_leftWalkMatrix ρ hind hcard f, Polynomial.IsRoot.def, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, hi⟩
    refine ⟨i, (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr ?_⟩
    rw [Polynomial.eval_pow, pow_eq_zero_iff (Representation.IsIrreducible.finrank_pos
      (inferInstance : (ρ i).IsIrreducible)).ne'] at hi
    exact hi
  · rintro ⟨i, hi⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [Polynomial.eval_pow, (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hi,
      zero_pow (Representation.IsIrreducible.finrank_pos
        (inferInstance : (ρ i).IsIrreducible)).ne']

omit [Fintype ι] in
/-- **Spectrum correspondence** for `rightWalkMatrix f`:
$\mu \in \mathrm{Spec}(P_f)$ iff $\mu \in \mathrm{Spec}(\widehat{f}(\rho_i))$ for some $i$. -/
theorem mem_spectrum_rightWalkMatrix_iff [Finite ι] [DecidableEq G] (f : G → ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ (rightWalkMatrix f) ↔
      ∃ i : ι, μ ∈ spectrum ℂ (fourierTransform f (ρ i)) := by
  cases nonempty_fintype ι
  rw [← Matrix.spectrum_toLpLin 2, Matrix.toLpLin_eq_toLin]
  change μ ∈ spectrum ℂ (Matrix.toLin (PiLp.basisFun 2 ℂ G)
    (PiLp.basisFun 2 ℂ G) (rightWalkMatrix f)) ↔ _
  simp only [← Module.End.hasUnifEigenvalue_iff_mem_spectrum]
  change Module.End.HasEigenvalue _ μ ↔
    ∃ i : ι, Module.End.HasEigenvalue (fourierTransform f (ρ i)) μ
  rw [← hasEigenvalue_rightWalkMatrix_iff ρ hind hcard f μ,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_toLin, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin]

/-- **Algebraic multiplicity formula** for `rightWalkMatrix f`:
$m_{\mathrm{alg}}(\mu, P_f) = \sum_{i \in I} d_i\,m_{\mathrm{alg}}(\mu, \widehat{f}(\rho_i))$. -/
theorem rootMultiplicity_charpoly_rightWalkMatrix [DecidableEq G] (f : G → ℂ) (μ : ℂ) :
    (rightWalkMatrix f).charpoly.rootMultiplicity μ =
      ∑ i : ι, Module.finrank ℂ (V i) * (fourierTransform f (ρ i)).charpoly.rootMultiplicity μ := by
  rw [charpoly_rightWalkMatrix ρ hind hcard f]
  exact rootMultiplicity_prod_pow Finset.univ _ _ (fun i _ ↦ (LinearMap.charpoly_monic _).ne_zero) μ

/-- **Geometric multiplicity formula** for `rightWalkMatrix f`:
$\dim \ker(P_f - \mu I) = \sum_{i \in I} d_i\,\dim \ker(\widehat{f}(\rho_i) - \mu I)$. -/
theorem finrank_eigenspace_rightWalkMatrix [DecidableEq G] (f : G → ℂ) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix f)) μ) =
      ∑ i : ι, Module.finrank ℂ (V i) *
        Module.finrank ℂ (Module.End.eigenspace (fourierTransform f (ρ i)) μ) := by
  classical
  have htr : Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix f)) μ) =
      Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix f)ᵀ) μ) := by
    let A : Matrix G G ℂ := rightWalkMatrix f - μ • 1
    have hker₁ : Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix f)) μ =
        LinearMap.ker A.toLin' := by
      ext x; simp [A, Module.End.eigenspace_def]
    have hker₂ : Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix f)ᵀ) μ =
        LinearMap.ker (Aᵀ).toLin' := by
      ext x; simp [A, Module.End.eigenspace_def, Matrix.transpose_sub, Matrix.transpose_smul]
    have h1 := LinearMap.finrank_range_add_finrank_ker A.toLin'
    have h2 := LinearMap.finrank_range_add_finrank_ker (Aᵀ).toLin'
    have hr1 : Module.finrank ℂ (LinearMap.range A.toLin') = A.rank := by
      rw [Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]
    have hr2 : Module.finrank ℂ (LinearMap.range (Aᵀ).toLin') = (Aᵀ).rank := by
      rw [Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]
    rw [hker₁, hker₂]
    rw [hr1] at h1
    rw [hr2, Matrix.rank_transpose] at h2
    omega
  have hreg : Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix f)ᵀ) μ) =
      Module.finrank ℂ
        (Module.End.eigenspace (fourierTransform f (Representation.leftRegular ℂ G)) μ) := by
    let bReg := MonoidAlgebra.basis G ℂ
    let eReg : ℂ[G] ≃ₗ[ℂ] (G → ℂ) := bReg.equivFun
    have hconj : eReg.conj (fourierTransform f (Representation.leftRegular ℂ G)) =
        Matrix.toLin' (rightWalkMatrix f)ᵀ := by
      rw [← toMatrix_fourierTransform_leftRegular f]
      apply (LinearMap.toMatrix (Pi.basisFun ℂ G) (Pi.basisFun ℂ G)).injective
      ext s t
      have h1 : bReg.equivFun.symm (Pi.single t (1 : ℂ)) = bReg t := by
        apply bReg.equivFun.injective
        ext r
        simp [Pi.single_apply, eq_comm]
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      simp only [Pi.basisFun_apply, Pi.basisFun_repr]
      change bReg.equivFun (fourierTransform f (Representation.leftRegular ℂ G)
          (bReg.equivFun.symm (Pi.single t (1 : ℂ)))) s =
        (Matrix.toLin' (LinearMap.toMatrix bReg bReg
          (fourierTransform f (Representation.leftRegular ℂ G))) (Pi.single t (1 : ℂ))) s
      rw [h1, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single t]
      · simp [LinearMap.toMatrix_apply]
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    rw [← hconj, finrank_eigenspace_conj]
  let b : ∀ i : ι, Module.Basis (Fin (Module.finrank ℂ (V i))) ℂ (V i) :=
    fun i ↦ Module.finBasis ℂ (V i)
  let ePW := peterWeylLinearEquiv ρ hind hcard b
  let B : Module.End ℂ (∀ p : (Σ i : ι, Fin (Module.finrank ℂ (V i))), V p.1) :=
    LinearMap.pi fun p ↦ (fourierTransform f (ρ p.1)).comp (LinearMap.proj p)
  have hconjPW : ePW.conj (fourierTransform f (Representation.leftRegular ℂ G)) = B := by
    refine LinearMap.ext fun x ↦ funext fun p ↦ ?_
    change ePW (fourierTransform f (Representation.leftRegular ℂ G) (ePW.symm x)) p =
      fourierTransform f (ρ p.1) (x p)
    rw [peterWeylLinearEquiv_fourierTransform_leftRegular, LinearEquiv.apply_symm_apply]
  have heigB : Module.finrank ℂ (Module.End.eigenspace B μ) =
      ∑ i : ι, Module.finrank ℂ (V i) *
        Module.finrank ℂ (Module.End.eigenspace (fourierTransform f (ρ i)) μ) := by
    let eSub : Module.End.eigenspace B μ ≃ₗ[ℂ]
        (∀ p : (Σ i : ι, Fin (Module.finrank ℂ (V i))),
          Module.End.eigenspace (fourierTransform f (ρ p.1)) μ) :=
      { toFun v p := ⟨v.val p, by
          have hv := Module.End.mem_eigenspace_iff.mp v.property
          exact Module.End.mem_eigenspace_iff.mpr (congrFun hv p)⟩
        invFun w := ⟨fun p ↦ (w p).val, Module.End.mem_eigenspace_iff.mpr (funext fun p ↦
          Module.End.mem_eigenspace_iff.mp (w p).property)⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    rw [eSub.finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (Finset.sum_const_nat (m := Module.finrank ℂ
        (Module.End.eigenspace (fourierTransform f (ρ i)) μ)) fun _ _ ↦ rfl).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
  rw [htr, hreg, ← finrank_eigenspace_conj ePW, hconjPW, heigB]

/-- **Geometric multiplicity formula** for `leftWalkMatrix f`:
$\dim \ker(L_f - \mu I) = \sum_{i \in I} d_i\,\dim \ker(\widehat{f}(\rho_i) - \mu I)$. -/
theorem finrank_eigenspace_leftWalkMatrix [DecidableEq G] (f : G → ℂ) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (leftWalkMatrix f)) μ) =
      ∑ i : ι, Module.finrank ℂ (V i) *
        Module.finrank ℂ (Module.End.eigenspace (fourierTransform f (ρ i)) μ) := by
  classical
  have htr : Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix f)) μ) =
      Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix f)ᵀ) μ) := by
    let A : Matrix G G ℂ := rightWalkMatrix f - μ • 1
    have hker₁ : Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix f)) μ =
        LinearMap.ker A.toLin' := by ext x; simp [A, Module.End.eigenspace_def]
    have hker₂ : Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix f)ᵀ) μ =
        LinearMap.ker (Aᵀ).toLin' := by
      ext x; simp [A, Module.End.eigenspace_def, Matrix.transpose_sub, Matrix.transpose_smul]
    have h1 := LinearMap.finrank_range_add_finrank_ker A.toLin'
    have h2 := LinearMap.finrank_range_add_finrank_ker (Aᵀ).toLin'
    have hr1 : Module.finrank ℂ (LinearMap.range A.toLin') = A.rank := by
      rw [Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]
    have hr2 : Module.finrank ℂ (LinearMap.range (Aᵀ).toLin') = (Aᵀ).rank := by
      rw [Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]
    rw [hker₁, hker₂]
    rw [hr1] at h1
    rw [hr2, Matrix.rank_transpose] at h2
    omega
  let eInv : (G → ℂ) ≃ₗ[ℂ] (G → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ (Equiv.inv G)
  have hconj : eInv.conj (Matrix.toLin' (rightWalkMatrix f)ᵀ) =
      Matrix.toLin' (leftWalkMatrix f) := by
    ext u s
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    dsimp [eInv]
    simp only [Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun t ↦ ?_
    simp [Matrix.transpose_apply, rightWalkMatrix_apply, leftWalkMatrix_apply]
  rw [← hconj, finrank_eigenspace_conj, ← htr, finrank_eigenspace_rightWalkMatrix ρ hind hcard f μ]

/-! ### 2. Central Diagonalization and Hermitian Spectral Bounds -/

section CentralAndSymmetric

/-- **Central characteristic-polynomial factorization**: when $f$ is conjugation-invariant,
$\chi_{P_f}(X) = \prod_{i \in I} (X - \lambda_i(f))^{d_i^2}$. -/
theorem charpoly_rightWalkMatrix_of_isConjInvariant [DecidableEq G] {f : G → ℂ}
    (hf : ∀ s t : G, f (t * s * t⁻¹) = f s) :
    (rightWalkMatrix f).charpoly =
      ∏ i : ι, (Polynomial.X - Polynomial.C
        ((∑ s : G, f s * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ))) ^
          (Module.finrank ℂ (V i) ^ 2) := by
  rw [charpoly_rightWalkMatrix ρ hind hcard f]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [fourierTransform_of_isConjInvariant hf (ρ i)]
  have hsmul : ∀ c : ℂ, (c • (1 : Module.End ℂ (V i))).charpoly =
      (Polynomial.X - Polynomial.C c) ^ Module.finrank ℂ (V i) := fun c ↦ by
    classical
    let b := Module.finBasis ℂ (V i)
    rw [← LinearMap.charpoly_toMatrix _ b]
    have hm : LinearMap.toMatrix b b (c • (1 : Module.End ℂ (V i))) =
        Matrix.diagonal (fun _ ↦ c) := by
      ext j k
      simp [LinearMap.toMatrix_apply, Matrix.diagonal_apply, Finsupp.single_apply]
    rw [hm, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show ((∑ s : G, f s * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ)) •
        (LinearMap.id : Module.End ℂ (V i)) =
      ((∑ s : G, f s * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ)) •
        (1 : Module.End ℂ (V i)) from rfl, hsmul, ← pow_mul, sq]

omit [Fintype ι] in
/-- **Central eigenvalue characterization**: when $f$ is conjugation-invariant, the eigenvalues of
`rightWalkMatrix f` are precisely the Fourier character ratios $\lambda_i(f) =
d_i^{-1} \sum_s f(s)\,\chi_{\rho_i}(s)$. -/
theorem hasEigenvalue_rightWalkMatrix_iff_of_isConjInvariant [Finite ι] [DecidableEq G]
    {f : G → ℂ} (hf : ∀ s t : G, f (t * s * t⁻¹) = f s) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (rightWalkMatrix f)) μ ↔
      ∃ i : ι, μ = (∑ s : G, f s * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ) := by
  classical
  cases nonempty_fintype ι
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin,
    charpoly_rightWalkMatrix_of_isConjInvariant ρ hind hcard hf, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, hi⟩
    have hpos : 0 < Module.finrank ℂ (V i) ^ 2 :=
      pow_pos (Representation.IsIrreducible.finrank_pos (inferInstance : (ρ i).IsIrreducible)) 2
    rw [Polynomial.eval_pow, pow_eq_zero_iff hpos.ne', Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hi
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    have hpos : 0 < Module.finrank ℂ (V i) ^ 2 :=
      pow_pos (Representation.IsIrreducible.finrank_pos (inferInstance : (ρ i).IsIrreducible)) 2
    exact ⟨i, Finset.mem_univ i, by simp [pow_eq_zero_iff hpos.ne']⟩

/-- **Central geometric multiplicity formula**: for conjugation-invariant $f$, the $\mu$-eigenspace
of `rightWalkMatrix f` has dimension $\sum_{\lambda_i(f) = \mu} d_i^2$. -/
theorem finrank_eigenspace_rightWalkMatrix_of_isConjInvariant [DecidableEq G] {f : G → ℂ}
    (hf : ∀ s t : G, f (t * s * t⁻¹) = f s) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (rightWalkMatrix f)) μ) =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦
          (∑ s : G, f s * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ) = μ),
        Module.finrank ℂ (V i) ^ 2 := by
  classical
  rw [finrank_eigenspace_rightWalkMatrix ρ hind hcard f μ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fourierTransform_of_isConjInvariant hf (ρ i)]
  set ev := (∑ s : G, f s * (ρ i).character s) / (Module.finrank ℂ (V i) : ℂ)
  by_cases hμ : ev = μ
  · have heig : Module.End.eigenspace (ev • (LinearMap.id : Module.End ℂ (V i))) μ = ⊤ := by
      ext v; simp [hμ]
    simp only [hμ, ↓reduceIte]
    rw [heig, finrank_top, sq]
  · have heig : Module.End.eigenspace (ev • (LinearMap.id : Module.End ℂ (V i))) μ = ⊥ := by
      ext v
      simp only [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, LinearMap.id_apply,
        Submodule.mem_bot]
      constructor
      · intro h
        have h0 : (ev - μ) • v = 0 := by rw [sub_smul, h, sub_self]
        exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hμ)
      · rintro rfl; simp
    simp only [hμ, ↓reduceIte]
    rw [heig, finrank_bot, mul_zero]

end CentralAndSymmetric

end WalkSpectralCorrespondence

section CentralUnitaryAndBounds

variable {G : Type*} [Group G] [Fintype G]

/-- **Unitary diagonalization of central random walks**: if $f$ is conjugation-invariant, the
unitary Peter–Weyl matrix $V$ diagonalizes `rightWalkMatrix f`. -/
theorem peterWeylRightMatrix_diagonalize_of_isConjInvariant {ι : Type*} [Finite ι] [DecidableEq ι]
    {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (σ : ∀ i, Representation ℂ G (W i)) [∀ i, (σ i).IsIrreducible]
    (hσind : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hunit : ∀ i g (u v : W i), ⟪σ i g u, σ i g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : ∀ i, OrthonormalBasis (κ i) ℂ (W i))
    {f : G → ℂ} (hf : ∀ s t : G, f (t * s * t⁻¹) = f s) :
    (peterWeylRightMatrix σ b)ᴴ * rightWalkMatrix f * peterWeylRightMatrix σ b =
      Matrix.diagonal (fun q : (Σ p : (Σ i : ι, κ i), κ p.1) ↦
        (∑ s : G, f s * (σ q.1.1).character s) / (Module.finrank ℂ (W q.1.1) : ℂ)) := by
  rw [peterWeylRightMatrix_blockDiagonalize σ b hσind hunit f]
  ext ⟨p, a⟩ ⟨q, c⟩
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.transpose_apply,
      fourierTransform_of_isConjInvariant hf (σ p.1)]
    have hmat : LinearMap.toMatrix (b p.1).toBasis (b p.1).toBasis
        (((∑ s : G, f s * (σ p.1).character s) / (Module.finrank ℂ (W p.1) : ℂ)) •
          (LinearMap.id : Module.End ℂ (W p.1))) =
        ((∑ s : G, f s * (σ p.1).character s) / (Module.finrank ℂ (W p.1) : ℂ)) •
          (1 : Matrix (κ p.1) (κ p.1) ℂ) := by
      change LinearMap.toMatrix (b p.1).toBasis (b p.1).toBasis (_ • (1 : Module.End ℂ (W p.1))) = _
      rw [map_smul, LinearMap.toMatrix_one]
    rw [hmat, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hca : a = c
    · subst hca; simp
    · have hneq : (⟨p, a⟩ : Σ r : (Σ i : ι, κ i), κ r.1) ≠ ⟨p, c⟩ := fun h ↦ by
        cases h; exact hca rfl
      simp [Ne.symm hca, hneq]
  · have hneq : (⟨p, a⟩ : Σ r : (Σ i : ι, κ i), κ r.1) ≠ ⟨q, c⟩ := fun h ↦
      hpq (congrArg Sigma.fst h)
    simp [Matrix.blockDiagonal'_apply, hpq, hneq]

section SymmetricAndSpectralGap

/-- In any orthonormal basis of a unitary representation, the Fourier transform of an
inversion-invariant real function $f : G \to \mathbb{R}$ has a Hermitian matrix. -/
theorem isHermitian_toMatrix_fourierTransform {W κ : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [Fintype κ] [DecidableEq κ]
    (σ : Representation ℂ G W) (hunit : ∀ g u v, ⟪σ g u, σ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (b : OrthonormalBasis κ ℂ W) {f : G → ℝ} (hf : ∀ s : G, f s⁻¹ = f s) :
    (LinearMap.toMatrix b.toBasis b.toBasis
      (fourierTransform (fun s ↦ (f s : ℂ)) σ)).IsHermitian := by
  rw [LinearMap.isHermitian_toMatrix_iff]
  have hadj : (fourierTransform (fun s ↦ (f s : ℂ)) σ).adjoint =
      fourierTransform (fun s ↦ (f s : ℂ)) σ := by
    rw [← fourierTransform_star_inv_eq_adjoint σ hunit]
    congr 1; funext s
    simp [hf s]
  intro u v
  rw [← LinearMap.adjoint_inner_right, hadj]

/-- Every eigenvalue of $\widehat{f}(\sigma)$ for a unitary representation $\sigma$ and an
inversion-invariant real function $f$ is real. -/
theorem im_eq_zero_of_hasEigenvalue_fourierTransform {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) (hunit : ∀ g u v, ⟪σ g u, σ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {f : G → ℝ} (hf : ∀ s : G, f s⁻¹ = f s) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (fourierTransform (fun s ↦ (f s : ℂ)) σ) μ) :
    μ.im = 0 := by
  have hadj : (fourierTransform (fun s ↦ (f s : ℂ)) σ).adjoint =
      fourierTransform (fun s ↦ (f s : ℂ)) σ := by
    rw [← fourierTransform_star_inv_eq_adjoint σ hunit]
    congr 1; funext s
    simp [hf s]
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eq : fourierTransform (fun s ↦ (f s : ℂ)) σ v = μ • v := hv.apply_eq_smul
  have hsym : ⟪μ • v, v⟫_ℂ = ⟪v, μ • v⟫_ℂ := by
    rw [← hv_eq, ← LinearMap.adjoint_inner_right, hadj]
  rw [inner_smul_left, inner_smul_right] at hsym
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv.2
  have hstar : starRingEnd ℂ μ = μ := mul_right_cancel₀ hvv hsym
  exact Complex.conj_eq_iff_im.mp hstar

/-- Every eigenvalue of `rightWalkMatrix f` for an inversion-invariant real function $f$ is real. -/
theorem im_eq_zero_of_hasEigenvalue_rightWalkMatrix [DecidableEq G] {f : G → ℝ}
    (hf : ∀ s : G, f s⁻¹ = f s) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (rightWalkMatrix (fun s ↦ (f s : ℂ)))) μ) :
    μ.im = 0 := by
  have hH : (rightWalkMatrix (fun s ↦ (f s : ℂ))).IsHermitian := isHermitian_rightWalkMatrix hf
  have hmem : μ ∈ spectrum ℂ (rightWalkMatrix (fun s ↦ (f s : ℂ))) := by
    rw [← Matrix.spectrum_toLpLin 2, Matrix.toLpLin_eq_toLin,
      ← Module.End.hasUnifEigenvalue_iff_mem_spectrum]
    change Module.End.HasEigenvalue _ μ
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin,
      ← Matrix.charpoly_mulVecLin, ← Matrix.toLin'_apply',
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  rw [hH.spectrum_eq_image_range] at hmem
  rcases hmem with ⟨r, -, rfl⟩
  simp

/-- Contraction bound: for any probability distribution $\nu$ on $G$ and any unitary representation
$\sigma$, every eigenvalue $\mu$ of $\widehat{\nu}(\sigma)$ satisfies $\|\mu\| \le 1$. -/
theorem norm_le_one_of_hasEigenvalue_fourierTransform {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (σ : Representation ℂ G W) (hunit : ∀ g u v, ⟪σ g u, σ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {ν : G → ℝ} (hν : ProbabilityTheory.IsProbDist ν) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (fourierTransform (fun s ↦ (ν s : ℂ)) σ) μ) :
    ‖μ‖ ≤ 1 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  have hnorm_eq : ∀ s : G, ‖σ s v‖ = ‖v‖ := fun s ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sq_eq_re_inner ℂ,
      @norm_sq_eq_re_inner ℂ, hunit]
  have hle : ‖μ‖ * ‖v‖ ≤ 1 * ‖v‖ := by
    calc ‖μ‖ * ‖v‖ = ‖μ • v‖ := (norm_smul μ v).symm
      _ = ‖fourierTransform (fun s ↦ (ν s : ℂ)) σ v‖ := by rw [hv.apply_eq_smul]
      _ = ‖∑ s : G, (ν s : ℂ) • σ s v‖ := by rw [fourierTransform_apply]
      _ ≤ ∑ s : G, ‖(ν s : ℂ) • σ s v‖ := norm_sum_le _ _
      _ = ∑ s : G, ν s * ‖v‖ := Finset.sum_congr rfl fun s _ ↦ by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hν.nonneg s), hnorm_eq s]
      _ = 1 * ‖v‖ := by rw [← Finset.sum_mul, hν.sum_eq_one]
  exact le_of_mul_le_mul_right hle hvpos

/-- Contraction bound: for any probability distribution $\nu$ on $G$, every eigenvalue $\mu$ of
`rightWalkMatrix ν` satisfies $\|\mu\| \le 1$. -/
theorem norm_le_one_of_hasEigenvalue_rightWalkMatrix [DecidableEq G]
    {ν : G → ℝ} (hν : ProbabilityTheory.IsProbDist ν) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (rightWalkMatrix (fun s ↦ (ν s : ℂ)))) μ) :
    ‖μ‖ ≤ 1 := by
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  obtain ⟨s₀, -, hs₀max⟩ := Finset.exists_max_image Finset.univ (fun s : G ↦ ‖u s‖)
    Finset.univ_nonempty
  have hus₀ : 0 < ‖u s₀‖ := by
    by_contra! hle
    apply hu.2
    funext s
    have hs0 : ‖u s‖ = 0 := le_antisymm ((hs₀max s (Finset.mem_univ s)).trans hle) (norm_nonneg _)
    exact norm_eq_zero.mp hs0
  have hrow : (rightWalkMatrix (fun s ↦ (ν s : ℂ))).mulVec u s₀ = μ * u s₀ :=
    congrFun hu.apply_eq_smul s₀
  have hle : ‖μ‖ * ‖u s₀‖ ≤ 1 * ‖u s₀‖ := by
    calc ‖μ‖ * ‖u s₀‖ = ‖μ * u s₀‖ := (norm_mul μ (u s₀)).symm
      _ = ‖∑ r : G, (ν r : ℂ) * u (r * s₀)‖ := by rw [← hrow, rightWalkMatrix_mulVec]
      _ ≤ ∑ r : G, ‖(ν r : ℂ) * u (r * s₀)‖ := norm_sum_le _ _
      _ ≤ ∑ r : G, ν r * ‖u s₀‖ := Finset.sum_le_sum fun r _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν.nonneg r)]
          exact mul_le_mul_of_nonneg_left (hs₀max (r * s₀) (Finset.mem_univ _)) (hν.nonneg r)
      _ = 1 * ‖u s₀‖ := by rw [← Finset.sum_mul, hν.sum_eq_one]
  exact le_of_mul_le_mul_right hle hus₀

/-- **Hermitian Spectral Diaconis–Shahshahani Upper-Bound Lemma**: for a symmetric probability
distribution $\nu$ on $G$ and a unitary complete family of irreps $\rho_i$ with orthonormal bases
$b_i$,
$4\,\mathrm{TV}(\nu^{\star k}, U_G)^2 \le \sum_{i \neq i_0} d_i \sum_{a \in \kappa_i}
\lambda_{i, a}^{2 k}$, where $\lambda_{i, a}$ are the real Hermitian eigenvalues of
$\widehat{\nu}(\rho_i)$. -/
theorem diaconis_shahshahani_upper_bound_symmetric_eigenvalues [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (σ : ∀ i, Representation ℂ G (W i)) [∀ i, (σ i).IsIrreducible]
    (hσind : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hσcard : Nat.card ι = Nat.card (ConjClasses G))
    (hunit : ∀ i g (u v : W i), ⟪σ i g u, σ i g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : ∀ i, OrthonormalBasis (κ i) ℂ (W i))
    {i₀ : ι} (hi₀ : Nonempty ((σ i₀).Equiv (Representation.trivial ℂ G ℂ)))
    {ν : G → ℝ} (hν : IsSymmetricProb ν) (k : ℕ) :
    let hM : ∀ i : ι, (LinearMap.toMatrix (b i).toBasis (b i).toBasis
        (fourierTransform (fun s ↦ (ν s : ℂ)) (σ i))).IsHermitian :=
      fun i ↦ isHermitian_toMatrix_fourierTransform (σ i) (hunit i) (b i) hν.inv_eq
    4 * ((1 / 2 : ℝ) * ∑ s : G, |groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹|) ^ 2 ≤
      ∑ i ∈ Finset.univ.erase i₀, (Module.finrank ℂ (W i) : ℝ) *
        ∑ a : κ i, (hM i).eigenvalues a ^ (2 * k) := by
  intro hM
  classical
  refine (diaconis_shahshahani_upper_bound σ hσind hσcard hunit hi₀ hν.isProbDist k).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 1
  let T := fourierTransform (fun s ↦ (ν s : ℂ)) (σ i)
  let M := LinearMap.toMatrix (b i).toBasis (b i).toBasis T
  have hsym : T.IsSymmetric := (LinearMap.isHermitian_toMatrix_iff (b i)).mp (hM i)
  have hsym_pow : ∀ m : ℕ, (T ^ m).IsSymmetric := by
    intro m
    induction m with
    | zero => exact fun u v ↦ rfl
    | succ m ih =>
      intro u v
      calc ⟪(T ^ (m + 1)) u, v⟫_ℂ
          = ⟪(T ^ m) (T u), v⟫_ℂ := by rw [pow_succ, mul_apply_eq_comp]
        _ = ⟪T u, (T ^ m) v⟫_ℂ := ih (T u) v
        _ = ⟪u, T ((T ^ m) v)⟫_ℂ := hsym u ((T ^ m) v)
        _ = ⟪u, (T ^ (m + 1)) v⟫_ℂ := by rw [← mul_apply_eq_comp, ← pow_succ']
  have hadj_pow : (T ^ k).adjoint = T ^ k := LinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ by
    rw [LinearMap.adjoint_inner_right, hsym_pow k v u]
  have hcomp : (T ^ k) ∘ₗ (T ^ k).adjoint = T ^ (2 * k) := by
    rw [hadj_pow, ← Module.End.mul_eq_comp, ← pow_add, two_mul]
  have hmat_pow : LinearMap.toMatrix (b i).toBasis (b i).toBasis (T ^ (2 * k)) = M ^ (2 * k) :=
    (LinearMap.toMatrixAlgEquiv (b i).toBasis).map_pow T (2 * k)
  have hspec := (hM i).spectral_theorem
  let U : Matrix.unitaryGroup (κ i) ℂ := (hM i).eigenvectorUnitary
  let D : Matrix (κ i) (κ i) ℂ := Matrix.diagonal (RCLike.ofReal ∘ (hM i).eigenvalues)
  have hspec' : M = Unitary.conjStarAlgAut ℂ (Matrix (κ i) (κ i) ℂ) U D := hspec
  have hpow_spec : M ^ (2 * k) = (U : Matrix (κ i) (κ i) ℂ) * (D ^ (2 * k)) *
      star (U : Matrix (κ i) (κ i) ℂ) := by
    calc M ^ (2 * k)
        = (Unitary.conjStarAlgAut ℂ (Matrix (κ i) (κ i) ℂ) U D) ^ (2 * k) := by rw [hspec']
      _ = Unitary.conjStarAlgAut ℂ (Matrix (κ i) (κ i) ℂ) U (D ^ (2 * k)) :=
            (map_pow (Unitary.conjStarAlgAut ℂ (Matrix (κ i) (κ i) ℂ) U) D (2 * k)).symm
      _ = (U : Matrix (κ i) (κ i) ℂ) * (D ^ (2 * k)) * star (U : Matrix (κ i) (κ i) ℂ) := by
            rw [Unitary.conjStarAlgAut_apply]
  have htr : LinearMap.trace ℂ (W i) ((T ^ k) ∘ₗ (T ^ k).adjoint) =
      ((∑ a : κ i, (hM i).eigenvalues a ^ (2 * k) : ℝ) : ℂ) := by
    rw [hcomp, LinearMap.trace_eq_matrix_trace ℂ (b i).toBasis, hmat_pow, hpow_spec,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self U, Matrix.one_mul]
    have hdp : D ^ (2 * k) =
        Matrix.diagonal (fun a : κ i ↦ ((hM i).eigenvalues a ^ (2 * k) : ℂ)) := by
      simp [D, Matrix.diagonal_pow]
    rw [hdp, Matrix.trace_diagonal]
    simp
  rw [htr, Complex.ofReal_re]

/-- **Spectral-gap Diaconis–Shahshahani Upper-Bound Lemma**: for a symmetric probability
distribution $\nu$ on $G$, if every nontrivial irreducible eigenvalue $\mu$ of
$\widehat{\nu}(\rho_i)$ ($i \neq i_0$) satisfies $\|\mu\| \le \Lambda$, then
$4\,\mathrm{TV}(\nu^{\star k}, U_G)^2 \le (|G| - 1)\,\Lambda^{2 k}$. -/
theorem diaconis_shahshahani_upper_bound_spectral_gap [DecidableEq G] {ι : Type*} [Finite ι]
    {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (σ : ∀ i, Representation ℂ G (W i)) [∀ i, (σ i).IsIrreducible]
    (hσind : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hσcard : Nat.card ι = Nat.card (ConjClasses G))
    (hunit : ∀ i g (u v : W i), ⟪σ i g u, σ i g v⟫_ℂ = ⟪u, v⟫_ℂ)
    {i₀ : ι} (hi₀ : Nonempty ((σ i₀).Equiv (Representation.trivial ℂ G ℂ)))
    {ν : G → ℝ} (hν : IsSymmetricProb ν) {Λ : ℝ}
    (hbound : ∀ i : ι, i ≠ i₀ → ∀ μ : ℂ,
      Module.End.HasEigenvalue (fourierTransform (fun s ↦ (ν s : ℂ)) (σ i)) μ → ‖μ‖ ≤ Λ)
    (k : ℕ) :
    4 * ((1 / 2 : ℝ) * ∑ s : G, |groupConvPow ν k s - (Fintype.card G : ℝ)⁻¹|) ^ 2 ≤
      ((Fintype.card G : ℝ) - 1) * Λ ^ (2 * k) := by
  classical
  cases nonempty_fintype ι
  let b : ∀ i : ι, OrthonormalBasis (Fin (Module.finrank ℂ (W i))) ℂ (W i) :=
    fun i ↦ stdOrthonormalBasis ℂ (W i)
  have h1 := diaconis_shahshahani_upper_bound_symmetric_eigenvalues σ hσind hσcard hunit b hi₀ hν k
  refine h1.trans ?_
  have hterm : ∀ i ∈ Finset.univ.erase i₀,
      (Module.finrank ℂ (W i) : ℝ) *
        ∑ a : Fin (Module.finrank ℂ (W i)),
          (isHermitian_toMatrix_fourierTransform (σ i) (hunit i) (b i) hν.inv_eq).eigenvalues a ^
            (2 * k) ≤
      (Module.finrank ℂ (W i) : ℝ) ^ 2 * Λ ^ (2 * k) := fun i hi ↦ by
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hM := isHermitian_toMatrix_fourierTransform (σ i) (hunit i) (b i) hν.inv_eq
    have ha : ∀ a : Fin (Module.finrank ℂ (W i)), hM.eigenvalues a ^ (2 * k) ≤ Λ ^ (2 * k) :=
      fun a ↦ by
        have hmem_R : hM.eigenvalues a ∈ spectrum ℝ
            (LinearMap.toMatrix (b i).toBasis (b i).toBasis
              (fourierTransform (fun s ↦ (ν s : ℂ)) (σ i))) :=
          hM.eigenvalues_mem_spectrum_real a
        have hmem_C : (hM.eigenvalues a : ℂ) ∈ spectrum ℂ
            (LinearMap.toMatrixAlgEquiv (b i).toBasis
              (fourierTransform (fun s ↦ (ν s : ℂ)) (σ i))) :=
          spectrum.algebraMap_mem_iff ℂ |>.mpr hmem_R
        rw [AlgEquiv.spectrum_eq] at hmem_C
        have heig : Module.End.HasEigenvalue (fourierTransform (fun s ↦ (ν s : ℂ)) (σ i))
            (hM.eigenvalues a : ℂ) :=
          (Module.End.hasUnifEigenvalue_iff_mem_spectrum).mpr hmem_C
        have hnorm : |hM.eigenvalues a| ≤ Λ := by
          simpa using hbound i hne (hM.eigenvalues a : ℂ) heig
        calc hM.eigenvalues a ^ (2 * k) ≤ |hM.eigenvalues a ^ (2 * k)| := le_abs_self _
          _ = |hM.eigenvalues a| ^ (2 * k) := abs_pow _ _
          _ ≤ Λ ^ (2 * k) := pow_le_pow_left₀ (abs_nonneg _) hnorm (2 * k)
    calc (Module.finrank ℂ (W i) : ℝ) * ∑ a, hM.eigenvalues a ^ (2 * k)
        ≤ (Module.finrank ℂ (W i) : ℝ) * ∑ _ : Fin (Module.finrank ℂ (W i)), Λ ^ (2 * k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ha a) (Nat.cast_nonneg _)
      _ = (Module.finrank ℂ (W i) : ℝ) ^ 2 * Λ ^ (2 * k) := by
          simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.sum_mul]
  congr 1
  have hdim0 : Module.finrank ℂ (W i₀) = 1 := by
    obtain ⟨e⟩ := hi₀
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]
  have hsum : ∑ i : ι, (Module.finrank ℂ (W i) : ℝ) ^ 2 = (Fintype.card G : ℝ) := by
    have hnat := sum_finrank_sq_eq_card σ hσind hσcard
    exact_mod_cast hnat
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hdim0] at hsum
  simp only [Nat.cast_one, one_pow] at hsum
  linarith

end SymmetricAndSpectralGap

end CentralUnitaryAndBounds

/-! ### 3. Concrete Non-Abelian `[Nontrivial]` Witnesses on $S_3$ -/

section PermFinThreeWitness

private noncomputable def s3PermRep :
    Representation ℂ (Equiv.Perm (Fin 3)) (EuclideanSpace ℂ (Fin 3)) where
  toFun σ :=
    { toFun x := WithLp.toLp 2 (fun i ↦ x (σ⁻¹ i))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := rfl
  map_mul' σ τ := by ext x i; simp [Equiv.Perm.inv_def, Equiv.Perm.mul_def]

@[simp]
private lemma s3PermRep_apply (σ : Equiv.Perm (Fin 3)) (x : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    s3PermRep σ x i = x (σ⁻¹ i) := (rfl)

private lemma s3PermRep_unitary (σ : Equiv.Perm (Fin 3)) (u v : EuclideanSpace ℂ (Fin 3)) :
    ⟪s3PermRep σ u, s3PermRep σ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  simp only [PiLp.inner_apply, s3PermRep_apply]
  exact Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ rfl

private noncomputable def s3AugFunctional : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] ℂ where
  toFun x := ∑ j : Fin 3, x j
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

private noncomputable def s3AugSubspace : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
  LinearMap.ker s3AugFunctional

@[simp]
private lemma mem_s3AugSubspace_iff {x : EuclideanSpace ℂ (Fin 3)} :
    x ∈ s3AugSubspace ↔ ∑ j : Fin 3, x j = 0 := Iff.rfl

private noncomputable def s3StdUnitarySubrep : Subrepresentation s3PermRep where
  toSubmodule := s3AugSubspace
  apply_mem_toSubmodule σ x hx := by
    rw [mem_s3AugSubspace_iff] at hx ⊢
    simpa [s3PermRep_apply] using (Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ rfl).trans hx

private noncomputable def s3StdUnitaryRep :
    Representation ℂ (Equiv.Perm (Fin 3)) s3AugSubspace :=
  s3StdUnitarySubrep.toRepresentation

@[simp]
private lemma coe_s3StdUnitaryRep_apply (σ : Equiv.Perm (Fin 3)) (u : s3AugSubspace) (i : Fin 3) :
    ((s3StdUnitaryRep σ u : EuclideanSpace ℂ (Fin 3)) i) =
      (u : EuclideanSpace ℂ (Fin 3)) (σ⁻¹ i) := (rfl)

private lemma s3StdUnitaryRep_unitary (σ : Equiv.Perm (Fin 3)) (u v : s3AugSubspace) :
    ⟪s3StdUnitaryRep σ u, s3StdUnitaryRep σ v⟫_ℂ = ⟪u, v⟫_ℂ :=
  s3PermRep_unitary σ u v

private lemma finrank_s3AugSubspace : Module.finrank ℂ s3AugSubspace = 2 := by
  have hsurj : Function.Surjective s3AugFunctional := fun c ↦
    ⟨WithLp.toLp 2 ![c, 0, 0], by simp [s3AugFunctional, Fin.sum_univ_three]⟩
  have hr : LinearMap.range s3AugFunctional = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim := LinearMap.finrank_range_add_finrank_ker s3AugFunctional
  rw [hr, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hdim
  change 1 + Module.finrank ℂ s3AugSubspace = 3 at hdim
  omega

private lemma coeff_sum_monoidAlgebra_single (g : Fin 3 → ℂ) (k : Fin 3) :
    (∑ j : Fin 3, MonoidAlgebra.single j (g j)).coeff k = g k := by
  rw [Fin.sum_univ_three, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
  fin_cases k <;> simp

private lemma coeff_sum_monoidAlgebra_perm_single (σ : Equiv.Perm (Fin 3)) (g : Fin 3 → ℂ)
    (k : Fin 3) :
    (∑ j : Fin 3, MonoidAlgebra.single (σ j) (g j)).coeff k = g (σ⁻¹ k) := by
  rw [Fin.sum_univ_three, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
  rcases h : σ⁻¹ k with ⟨r, hr⟩
  have hrk : σ ⟨r, hr⟩ = k := by rw [← h]; simp
  interval_cases r
  · have h0 : σ 0 = k := hrk
    have h1 : σ 1 ≠ k := fun h' ↦ by have := σ.injective (h'.trans h0.symm); contradiction
    have h2 : σ 2 ≠ k := fun h' ↦ by have := σ.injective (h'.trans h0.symm); contradiction
    simp [h0, h1, h2]
  · have h1 : σ 1 = k := hrk
    have h0 : σ 0 ≠ k := fun h' ↦ by have := σ.injective (h'.trans h1.symm); contradiction
    have h2 : σ 2 ≠ k := fun h' ↦ by have := σ.injective (h'.trans h1.symm); contradiction
    simp [h0, h1, h2]
  · have h2 : σ 2 = k := hrk
    have h0 : σ 0 ≠ k := fun h' ↦ by have := σ.injective (h'.trans h2.symm); contradiction
    have h1 : σ 1 ≠ k := fun h' ↦ by have := σ.injective (h'.trans h2.symm); contradiction
    simp [h0, h1, h2]

private noncomputable def s3AugLinearEquiv :
    s3AugSubspace ≃ₗ[ℂ]
      (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule where
  toFun u := ⟨∑ j : Fin 3, MonoidAlgebra.single j (u.val j), by
    rw [TauCeti.toSubmodule_augmentationSubrepresentation, LinearMap.mem_ker,
      Module.Basis.coe_sumCoords_of_fintype]
    simpa [Finset.sum_apply, MonoidAlgebra.coeff_single] using mem_s3AugSubspace_iff.mp u.property⟩
  invFun v := ⟨WithLp.toLp 2 (fun j ↦ (v.val : MonoidAlgebra ℂ (Fin 3)).coeff j), by
    let x : MonoidAlgebra ℂ (Fin 3) := v.val
    have hx : x ∈
        (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
      v.property
    rw [TauCeti.toSubmodule_augmentationSubrepresentation, LinearMap.mem_ker,
      Module.Basis.coe_sumCoords_of_fintype] at hx
    simpa [x] using hx⟩
  left_inv u := Subtype.ext (PiLp.ext fun j ↦ by
    dsimp only
    exact coeff_sum_monoidAlgebra_single (fun k ↦ (u.val : EuclideanSpace ℂ (Fin 3)) k) j)
  right_inv v := Subtype.ext (MonoidAlgebra.coeff_injective (Finsupp.ext fun j ↦ by
    exact coeff_sum_monoidAlgebra_single (fun k ↦ (v.val : MonoidAlgebra ℂ (Fin 3)).coeff k) j))
  map_add' u₁ u₂ := Subtype.ext (MonoidAlgebra.coeff_injective (Finsupp.ext fun j ↦ by
    change (∑ k : Fin 3, MonoidAlgebra.single k
        (((u₁ + u₂ : s3AugSubspace) : EuclideanSpace ℂ (Fin 3)) k)).coeff j =
      ((∑ k : Fin 3, MonoidAlgebra.single k ((u₁ : EuclideanSpace ℂ (Fin 3)) k)) +
        (∑ k : Fin 3, MonoidAlgebra.single k ((u₂ : EuclideanSpace ℂ (Fin 3)) k))).coeff j
    rw [MonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, coeff_sum_monoidAlgebra_single,
      coeff_sum_monoidAlgebra_single, coeff_sum_monoidAlgebra_single,
      Submodule.coe_add, PiLp.add_apply]))
  map_smul' c u := Subtype.ext (MonoidAlgebra.coeff_injective (Finsupp.ext fun j ↦ by
    change (∑ k : Fin 3, MonoidAlgebra.single k
        (((c • u : s3AugSubspace) : EuclideanSpace ℂ (Fin 3)) k)).coeff j =
      (c • ∑ k : Fin 3, MonoidAlgebra.single k ((u : EuclideanSpace ℂ (Fin 3)) k)).coeff j
    rw [MonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      coeff_sum_monoidAlgebra_single, coeff_sum_monoidAlgebra_single,
      Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]))

private noncomputable def s3StdUnitaryRepEquivStandard :
    s3StdUnitaryRep.Equiv (TauCeti.standardRepresentation ℂ (Fin 3)) :=
  Representation.Equiv.mk s3AugLinearEquiv fun σ ↦ LinearMap.ext fun u ↦
    Subtype.ext (MonoidAlgebra.coeff_injective (Finsupp.ext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [TauCeti.coe_standardRepresentation_apply]
      change (∑ i : Fin 3, MonoidAlgebra.single i
          ((s3StdUnitaryRep σ u : EuclideanSpace ℂ (Fin 3)) i)).coeff j =
        (Representation.ofMulAction ℂ (Equiv.Perm (Fin 3)) (Fin 3) σ
          (∑ i : Fin 3, MonoidAlgebra.single i ((u : EuclideanSpace ℂ (Fin 3)) i))).coeff j
      rw [coeff_sum_monoidAlgebra_single]
      simp_rw [coe_s3StdUnitaryRep_apply]
      rw [map_sum]
      simp_rw [Representation.ofMulAction_single, Equiv.Perm.smul_def]
      exact (coeff_sum_monoidAlgebra_perm_single σ _ j).symm))

private lemma isIrreducible_s3StdUnitaryRep : s3StdUnitaryRep.IsIrreducible := by
  have hstd : (TauCeti.standardRepresentation ℂ (Fin 3)).IsIrreducible :=
    TauCeti.isIrreducible_standardRepresentation_fin_three (by norm_num)
  exact Representation.isIrreducible_of_linearEquiv
    s3StdUnitaryRepEquivStandard.symm.toLinearEquiv
    (fun σ v ↦ by
      have hc := LinearMap.congr_fun (s3StdUnitaryRepEquivStandard.conj_apply_self σ) v
      rw [LinearEquiv.conj_apply] at hc
      change s3StdUnitaryRepEquivStandard
          (s3StdUnitaryRep σ (s3StdUnitaryRepEquivStandard.symm v)) =
          TauCeti.standardRepresentation ℂ (Fin 3) σ v at hc
      exact (s3StdUnitaryRepEquivStandard.toLinearEquiv.symm_apply_eq).mpr hc.symm)
    hstd

private def s3IrrepDim : Fin 3 → ℕ := ![1, 1, 2]

@[simp] private lemma s3IrrepDim_zero : s3IrrepDim 0 = 1 := rfl

@[simp] private lemma s3IrrepDim_one : s3IrrepDim 1 = 1 := rfl

@[simp] private lemma s3IrrepDim_two : s3IrrepDim 2 = 2 := rfl

private noncomputable def s3StdOrthonormalBasis : OrthonormalBasis (Fin 2) ℂ s3AugSubspace :=
  (stdOrthonormalBasis ℂ s3AugSubspace).reindex (finCongr finrank_s3AugSubspace)

private noncomputable def s3StdEuclideanRep :
    Representation ℂ (Equiv.Perm (Fin 3)) (EuclideanSpace ℂ (Fin 2)) where
  toFun σ := s3StdOrthonormalBasis.repr.toLinearEquiv.conj (s3StdUnitaryRep σ)
  map_one' := by ext x i; simp
  map_mul' σ τ := by
    ext x i
    simp [LinearEquiv.conj_apply, map_mul]

private noncomputable def s3SignRep :
    Representation ℂ (Equiv.Perm (Fin 3)) (EuclideanSpace ℂ (Fin 1)) where
  toFun σ := ((Equiv.Perm.sign σ : ℤ) : ℂ) • LinearMap.id
  map_one' := by ext x i; simp
  map_mul' σ τ := by ext x i; simp [mul_comm, mul_assoc]

private noncomputable def s3Irrep :
    ∀ i : Fin 3, Representation ℂ (Equiv.Perm (Fin 3)) (EuclideanSpace ℂ (Fin (s3IrrepDim i)))
  | ⟨0, _⟩ => Representation.trivial ℂ (Equiv.Perm (Fin 3)) (EuclideanSpace ℂ (Fin 1))
  | ⟨1, _⟩ => s3SignRep
  | ⟨2, _⟩ => s3StdEuclideanRep

private lemma s3Irrep_two_equiv_standardRepresentation :
    Nonempty ((s3Irrep 2).Equiv (TauCeti.standardRepresentation ℂ (Fin 3))) := by
  have he : (s3Irrep 2).Equiv s3StdUnitaryRep :=
    Representation.Equiv.mk s3StdOrthonormalBasis.repr.symm.toLinearEquiv fun σ ↦ by
      refine LinearMap.ext fun x ↦ ?_
      change s3StdOrthonormalBasis.repr.symm (s3StdOrthonormalBasis.repr
        (s3StdUnitaryRep σ (s3StdOrthonormalBasis.repr.symm x))) =
        s3StdUnitaryRep σ (s3StdOrthonormalBasis.repr.symm x)
      simp
  exact ⟨he.trans s3StdUnitaryRepEquivStandard⟩

private lemma s3Irrep_unitary (i : Fin 3) (σ : Equiv.Perm (Fin 3))
    (u v : EuclideanSpace ℂ (Fin (s3IrrepDim i))) :
    ⟪s3Irrep i σ u, s3Irrep i σ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  fin_cases i
  · change ⟪Representation.trivial ℂ (Equiv.Perm (Fin 3)) _ σ u,
        Representation.trivial ℂ (Equiv.Perm (Fin 3)) _ σ v⟫_ℂ = ⟪u, v⟫_ℂ
    rfl
  · dsimp only [s3Irrep]
    change ⟪(((Equiv.Perm.sign σ : ℤ) : ℂ) • (LinearMap.id : Module.End ℂ _)) u,
        (((Equiv.Perm.sign σ : ℤ) : ℂ) • (LinearMap.id : Module.End ℂ _)) v⟫_ℂ = ⟪u, v⟫_ℂ
    simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, inner_smul_right]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · change ⟪s3StdOrthonormalBasis.repr (s3StdUnitaryRep σ
        (s3StdOrthonormalBasis.repr.symm u)),
      s3StdOrthonormalBasis.repr (s3StdUnitaryRep σ
        (s3StdOrthonormalBasis.repr.symm v))⟫_ℂ = ⟪u, v⟫_ℂ
    rw [s3StdOrthonormalBasis.repr.inner_map_map, s3StdUnitaryRep_unitary]
    exact s3StdOrthonormalBasis.repr.symm.inner_map_map u v

private instance isIrreducible_s3Irrep (i : Fin 3) : (s3Irrep i).IsIrreducible := by
  rcases i with ⟨i, hi⟩
  interval_cases i
  · exact Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin
  · exact Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin
  · exact Representation.isIrreducible_of_linearEquiv s3StdOrthonormalBasis.repr.toLinearEquiv
      (fun σ v ↦ by
        change s3StdOrthonormalBasis.repr (s3StdUnitaryRep σ v) =
          s3StdEuclideanRep σ (s3StdOrthonormalBasis.repr v)
        simp [s3StdEuclideanRep, LinearEquiv.conj_apply])
      isIrreducible_s3StdUnitaryRep

private lemma char_ofMulAction_fin_three (σ : Equiv.Perm (Fin 3)) :
    (Representation.ofMulAction ℂ (Equiv.Perm (Fin 3)) (Fin 3)).character σ =
      ∑ a : Fin 3, if σ a = a then (1 : ℂ) else 0 := by
  rw [Representation.character,
    LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis (Fin 3) ℂ), Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
    Representation.ofMulAction_single, Equiv.Perm.smul_def, Finsupp.single_apply, eq_comm]

private lemma s3Irrep_char_eval (σ : Equiv.Perm (Fin 3)) :
    (s3Irrep 0).character σ = 1 ∧
      (s3Irrep 1).character σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) ∧
      (s3Irrep 2).character σ =
        (Representation.ofMulAction ℂ (Equiv.Perm (Fin 3)) (Fin 3)).character σ - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change (Representation.trivial ℂ (Equiv.Perm (Fin 3))
      (EuclideanSpace ℂ (Fin 1))).character σ = 1
    rw [Representation.character,
      show Representation.trivial ℂ (Equiv.Perm (Fin 3)) (EuclideanSpace ℂ (Fin 1)) σ =
        LinearMap.id from rfl,
      LinearMap.trace_id, finrank_euclideanSpace_fin, Nat.cast_one]
  · change s3SignRep.character σ = ((Equiv.Perm.sign σ : ℤ) : ℂ)
    simp only [s3SignRep, Representation.character, MonoidHom.coe_mk, OneHom.coe_mk, map_smul,
      LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul, Nat.cast_one, mul_one]
  · obtain ⟨e⟩ := s3Irrep_two_equiv_standardRepresentation
    rw [Representation.char_iso e, TauCeti.char_standardRepresentation]

private lemma pairwise_isEmpty_equiv_s3Irrep :
    Pairwise fun i j ↦ IsEmpty ((s3Irrep i).Equiv (s3Irrep j)) := by
  intro i j hij
  refine ⟨fun e ↦ ?_⟩
  have hc := congrArg (fun φ : Equiv.Perm (Fin 3) → ℂ ↦ φ) (Representation.char_iso e)
  have hstd1 : (s3Irrep 2).character 1 = 2 := by
    rw [(s3Irrep_char_eval 1).2.2, char_ofMulAction_fin_three, Fin.sum_univ_three]
    norm_num
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j
  · exact absurd rfl hij
  · have h := congrFun hc (Equiv.swap 0 1)
    change (s3Irrep 0).character _ = (s3Irrep 1).character _ at h
    rw [(s3Irrep_char_eval _).1, (s3Irrep_char_eval _).2.1, hs] at h
    norm_num at h
  · have h := congrFun hc 1
    change (s3Irrep 0).character 1 = (s3Irrep 2).character 1 at h
    rw [(s3Irrep_char_eval _).1, hstd1] at h
    norm_num at h
  · have h := congrFun hc (Equiv.swap 0 1)
    change (s3Irrep 1).character _ = (s3Irrep 0).character _ at h
    rw [(s3Irrep_char_eval _).1, (s3Irrep_char_eval _).2.1, hs] at h
    norm_num at h
  · exact absurd rfl hij
  · have h := congrFun hc 1
    change (s3Irrep 1).character 1 = (s3Irrep 2).character 1 at h
    rw [(s3Irrep_char_eval _).2.1, hstd1] at h
    norm_num at h
  · have h := congrFun hc 1
    change (s3Irrep 2).character 1 = (s3Irrep 0).character 1 at h
    rw [(s3Irrep_char_eval _).1, hstd1] at h
    norm_num at h
  · have h := congrFun hc 1
    change (s3Irrep 2).character 1 = (s3Irrep 1).character 1 at h
    rw [(s3Irrep_char_eval _).2.1, hstd1] at h
    norm_num at h
  · exact absurd rfl hij

private lemma natCard_conjClasses_perm_fin_three :
    Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 := by
  let c₀ : Equiv.Perm (Fin 3) := 1
  let c₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let f : Fin 3 → ConjClasses (Equiv.Perm (Fin 3))
    | 0 => ConjClasses.mk c₀
    | 1 => ConjClasses.mk c₁
    | 2 => ConjClasses.mk c₂
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases heq : a = b
    · exact heq
    exfalso
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl heq
      | (dsimp only [f] at hab
         rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hab
         exact absurd hab (by decide))
  have hsurj : Function.Surjective f := by
    intro C
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
        σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
      revert σ; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · refine ⟨1, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
      exact isConj_iff.mpr ⟨Equiv.swap 1 2, by decide⟩
    · refine ⟨1, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
      exact isConj_iff.mpr ⟨Equiv.swap 0 2, by decide⟩
    · exact ⟨2, rfl⟩
    · refine ⟨2, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
      exact isConj_iff.mpr ⟨Equiv.swap 0 1, by decide⟩
  conv_rhs => rw [← Nat.card_fin 3]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

private lemma sum_perm_fin_three {M : Type*} [AddCommMonoid M] (g : Equiv.Perm (Fin 3) → M) :
    ∑ σ : Equiv.Perm (Fin 3), g σ =
      g 1 + g (Equiv.swap 0 1) + g (Equiv.swap 0 2) + g (Equiv.swap 1 2) +
        g (Equiv.swap 0 1 * Equiv.swap 1 2) + g (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private noncomputable def s3LazyTranspositionProb : Equiv.Perm (Fin 3) → ℝ :=
  fun σ ↦ if σ = 1 then 1 / 4 else if Equiv.Perm.sign σ = -1 then 1 / 4 else 0

private noncomputable def s3TwoSwapProb : Equiv.Perm (Fin 3) → ℝ :=
  fun σ ↦ if σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 then 1 / 2 else 0

private lemma s3Lazy_eval_elems :
    s3LazyTranspositionProb 1 = 1 / 4 ∧
      s3LazyTranspositionProb (Equiv.swap 0 1) = 1 / 4 ∧
      s3LazyTranspositionProb (Equiv.swap 0 2) = 1 / 4 ∧
      s3LazyTranspositionProb (Equiv.swap 1 2) = 1 / 4 ∧
      s3LazyTranspositionProb (Equiv.swap 0 1 * Equiv.swap 1 2) = 0 ∧
      s3LazyTranspositionProb (Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := by
  have h1 : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  have h2 : Equiv.swap (0 : Fin 3) 2 ≠ 1 := by decide
  have h3 : Equiv.swap (1 : Fin 3) 2 ≠ 1 := by decide
  have h4 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ 1 := by decide
  have h5 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ≠ 1 := by decide
  have s1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have s2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  have s3 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  simp [s3LazyTranspositionProb, h1, h2, h3, h4, h5, s1, s2, s3]

/-- **Non-abelian central spectral witness on $S_3$**: the lazy random-transpositions walk
($1/4$ on $1$ and on each transposition) is symmetric and conjugation-invariant, factors its walk
polynomial as $(X - 1)(X + 1/2)(X - 1/4)^4$, and achieves geometric multiplicity $4 = 2^2$ at the
degree-$2$ standard eigenvalue $1/4$. -/
theorem witness_s3_lazy_transpositions :
    let ν : Equiv.Perm (Fin 3) → ℝ :=
      fun σ ↦ if σ = 1 then 1 / 4 else if Equiv.Perm.sign σ = -1 then 1 / 4 else 0
    IsSymmetricProb ν ∧
      (rightWalkMatrix (fun σ ↦ (ν σ : ℂ))).charpoly =
        (Polynomial.X - 1) * (Polynomial.X + Polynomial.C (1 / 2 : ℂ)) *
          (Polynomial.X - Polynomial.C (1 / 4 : ℂ)) ^ 4 ∧
      Module.finrank ℂ (Module.End.eigenspace
        (Matrix.toLin' (rightWalkMatrix (fun σ ↦ (ν σ : ℂ))))
        (1 / 4 : ℂ)) = 4 := by
  change IsSymmetricProb s3LazyTranspositionProb ∧
      (rightWalkMatrix (fun σ ↦ (s3LazyTranspositionProb σ : ℂ))).charpoly =
        (Polynomial.X - 1) * (Polynomial.X + Polynomial.C (1 / 2 : ℂ)) *
          (Polynomial.X - Polynomial.C (1 / 4 : ℂ)) ^ 4 ∧
      Module.finrank ℂ (Module.End.eigenspace
        (Matrix.toLin' (rightWalkMatrix (fun σ ↦ (s3LazyTranspositionProb σ : ℂ))))
        (1 / 4 : ℂ)) = 4
  have hcard : Nat.card (Fin 3) = Nat.card (ConjClasses (Equiv.Perm (Fin 3))) := by
    rw [natCard_conjClasses_perm_fin_three, Nat.card_fin]
  have hsym : IsSymmetricProb s3LazyTranspositionProb := by
    rw [isSymmetricProb_iff]
    refine ⟨⟨fun σ ↦ by unfold s3LazyTranspositionProb; split_ifs <;> norm_num, ?_⟩, ?_⟩
    · rw [sum_perm_fin_three]
      simp only [s3Lazy_eval_elems]
      norm_num
    · intro σ
      simp [s3LazyTranspositionProb, inv_eq_one, map_inv]
  have hconj : ∀ σ τ : Equiv.Perm (Fin 3),
      s3LazyTranspositionProb (τ * σ * τ⁻¹) = s3LazyTranspositionProb σ := fun σ τ ↦ by
    by_cases h1 : σ = 1
    · subst h1; simp [s3LazyTranspositionProb]
    · have hne : τ * σ * τ⁻¹ ≠ 1 := fun h ↦ h1 (by
        have h' : τ * σ = τ := by simpa [mul_assoc] using congrArg (· * τ) h
        exact mul_left_cancel (h'.trans (mul_one τ).symm))
      have hsgn : Equiv.Perm.sign (τ * σ * τ⁻¹) = Equiv.Perm.sign σ := by
        simp only [map_mul, map_inv, Int.units_inv_eq_self]
        rw [mul_right_comm, Int.units_mul_self, one_mul]
      simp [s3LazyTranspositionProb, h1, hne, hsgn]
  have hconjC : ∀ σ τ : Equiv.Perm (Fin 3),
      (s3LazyTranspositionProb (τ * σ * τ⁻¹) : ℂ) = (s3LazyTranspositionProb σ : ℂ) :=
    fun σ τ ↦ by rw [hconj σ τ]
  have hlazyC : (s3LazyTranspositionProb 1 : ℂ) = 1 / 4 ∧
      (s3LazyTranspositionProb (Equiv.swap 0 1) : ℂ) = 1 / 4 ∧
      (s3LazyTranspositionProb (Equiv.swap 0 2) : ℂ) = 1 / 4 ∧
      (s3LazyTranspositionProb (Equiv.swap 1 2) : ℂ) = 1 / 4 ∧
      (s3LazyTranspositionProb (Equiv.swap 0 1 * Equiv.swap 1 2) : ℂ) = 0 ∧
      (s3LazyTranspositionProb (Equiv.swap 1 2 * Equiv.swap 0 1) : ℂ) = 0 := by
    rcases s3Lazy_eval_elems with ⟨e0, e1, e2, e3, e4, e5⟩
    exact ⟨by norm_num [e0], by norm_num [e1], by norm_num [e2], by norm_num [e3],
      by norm_num [e4], by norm_num [e5]⟩
  have h0 : (∑ σ : Equiv.Perm (Fin 3), (s3LazyTranspositionProb σ : ℂ) *
        (s3Irrep 0).character σ) /
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin (s3IrrepDim 0))) : ℂ) = 1 := by
    have hdim0 : Module.finrank ℂ (EuclideanSpace ℂ (Fin (s3IrrepDim 0))) = 1 := by
      rw [finrank_euclideanSpace_fin, s3IrrepDim_zero]
    rw [sum_perm_fin_three, hdim0]
    simp only [(s3Irrep_char_eval _).1, hlazyC]
    norm_num
  have h1 : (∑ σ : Equiv.Perm (Fin 3), (s3LazyTranspositionProb σ : ℂ) *
        (s3Irrep 1).character σ) /
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin (s3IrrepDim 1))) : ℂ) = -1 / 2 := by
    have sgn1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
    have sgn2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
    have sgn3 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
    have hdim1 : Module.finrank ℂ (EuclideanSpace ℂ (Fin (s3IrrepDim 1))) = 1 := by
      rw [finrank_euclideanSpace_fin, s3IrrepDim_one]
    rw [sum_perm_fin_three, hdim1]
    simp only [(s3Irrep_char_eval _).2.1, hlazyC, sgn1, sgn2, sgn3]
    norm_num
  have h2 : (∑ σ : Equiv.Perm (Fin 3), (s3LazyTranspositionProb σ : ℂ) *
        (s3Irrep 2).character σ) /
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin (s3IrrepDim 2))) : ℂ) = 1 / 4 := by
    have hc2 : (s3Irrep 2).character 1 = 2 := by
      rw [(s3Irrep_char_eval _).2.2, char_ofMulAction_fin_three, Fin.sum_univ_three]
      norm_num
    have hcsw : ∀ x y : Fin 3, x ≠ y → (s3Irrep 2).character (Equiv.swap x y) = 0 := by
      intro x y hxy
      rw [(s3Irrep_char_eval _).2.2, char_ofMulAction_fin_three, Fin.sum_univ_three]
      fin_cases x <;> fin_cases y <;> try exact absurd rfl hxy
      all_goals simp [Equiv.swap_apply_def]
    have hdim2 : Module.finrank ℂ (EuclideanSpace ℂ (Fin (s3IrrepDim 2))) = 2 := by
      rw [finrank_euclideanSpace_fin, s3IrrepDim_two]
    rw [sum_perm_fin_three, hdim2]
    simp only [hlazyC, hc2, hcsw 0 1 (by decide), hcsw 0 2 (by decide), hcsw 1 2 (by decide)]
    norm_num
  have hlam : ∀ i : Fin 3,
      (∑ σ : Equiv.Perm (Fin 3), (s3LazyTranspositionProb σ : ℂ) * (s3Irrep i).character σ) /
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin (s3IrrepDim i))) : ℂ) =
        ![1, (-1 / 2 : ℂ), (1 / 4 : ℂ)] i := fun i ↦ by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine ⟨hsym, ?_, ?_⟩
  · rw [charpoly_rightWalkMatrix_of_isConjInvariant s3Irrep pairwise_isEmpty_equiv_s3Irrep hcard
      hconjC, Fin.prod_univ_three, h0, h1, h2]
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      s3IrrepDim_zero, s3IrrepDim_one, s3IrrepDim_two]
    norm_num [sub_neg_eq_add, mul_assoc]
  · rw [finrank_eigenspace_rightWalkMatrix_of_isConjInvariant s3Irrep
      pairwise_isEmpty_equiv_s3Irrep hcard hconjC]
    simp_rw [hlam]
    have hf : Finset.univ.filter (fun i : Fin 3 ↦ (![1, (-1 / 2 : ℂ), (1 / 4 : ℂ)] i) = 1 / 4) =
        {2} := by
      ext i; fin_cases i <;> norm_num
    rw [hf, Finset.sum_singleton, finrank_euclideanSpace_fin, s3IrrepDim_two]
    rfl

private lemma s3TwoSwap_eval_elems :
    s3TwoSwapProb 1 = 0 ∧
      s3TwoSwapProb (Equiv.swap 0 1) = 1 / 2 ∧
      s3TwoSwapProb (Equiv.swap 0 2) = 1 / 2 ∧
      s3TwoSwapProb (Equiv.swap 1 2) = 0 ∧
      s3TwoSwapProb (Equiv.swap 0 1 * Equiv.swap 1 2) = 0 ∧
      s3TwoSwapProb (Equiv.swap 1 2 * Equiv.swap 0 1) = 0 := by
  refine ⟨?_, by simp [s3TwoSwapProb], by simp [s3TwoSwapProb], ?_, ?_, ?_⟩
  all_goals
    rw [s3TwoSwapProb]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl

/-- **Non-abelian non-central walk witness on $S_3$**: the two-swap distribution
$\frac{1}{2}\delta_{(0\,1)} + \frac{1}{2}\delta_{(0\,2)}$ is symmetric yet not
conjugation-invariant, and its walk polynomial factors via `charpoly_rightWalkMatrix` as
$(X - 1)(X + 1)((X - 1/2)(X + 1/2))^2$, splitting the $2$-dimensional standard irrep into distinct
eigenvalues $1/2$ and $-1/2$. -/
theorem witness_s3_two_swaps :
    let ν : Equiv.Perm (Fin 3) → ℝ :=
      fun σ ↦ if σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 then 1 / 2 else 0
    IsSymmetricProb ν ∧
      (∃ σ τ : Equiv.Perm (Fin 3), ν (τ * σ * τ⁻¹) ≠ ν σ) ∧
      (rightWalkMatrix (fun σ ↦ (ν σ : ℂ))).charpoly =
        (Polynomial.X - 1) * (Polynomial.X + 1) *
          ((Polynomial.X - Polynomial.C (1 / 2 : ℂ)) *
            (Polynomial.X + Polynomial.C (1 / 2 : ℂ))) ^ 2 := by
  change IsSymmetricProb s3TwoSwapProb ∧
      (∃ σ τ : Equiv.Perm (Fin 3), s3TwoSwapProb (τ * σ * τ⁻¹) ≠ s3TwoSwapProb σ) ∧
      (rightWalkMatrix (fun σ ↦ (s3TwoSwapProb σ : ℂ))).charpoly =
        (Polynomial.X - 1) * (Polynomial.X + 1) *
          ((Polynomial.X - Polynomial.C (1 / 2 : ℂ)) *
            (Polynomial.X + Polynomial.C (1 / 2 : ℂ))) ^ 2
  have hcard : Nat.card (Fin 3) = Nat.card (ConjClasses (Equiv.Perm (Fin 3))) := by
    rw [natCard_conjClasses_perm_fin_three, Nat.card_fin]
  have hsym : IsSymmetricProb s3TwoSwapProb := by
    rw [isSymmetricProb_iff]
    refine ⟨⟨fun σ ↦ by unfold s3TwoSwapProb; split_ifs <;> norm_num, ?_⟩, ?_⟩
    · rw [sum_perm_fin_three]
      simp only [s3TwoSwap_eval_elems]
      norm_num
    · intro σ
      have heq : (σ⁻¹ = Equiv.swap (0 : Fin 3) 1 ∨ σ⁻¹ = Equiv.swap 0 2) ↔
          (σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2) := by
        constructor <;> rintro (h | h)
        · left; simpa using congrArg (·⁻¹) h
        · right; simpa using congrArg (·⁻¹) h
        · left; simp [h]
        · right; simp [h]
      simp [s3TwoSwapProb, heq]
  have hnc : ∃ σ τ : Equiv.Perm (Fin 3), s3TwoSwapProb (τ * σ * τ⁻¹) ≠ s3TwoSwapProb σ := by
    refine ⟨Equiv.swap 0 1, Equiv.swap 0 2, ?_⟩
    have hconj_eq : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ =
        Equiv.swap 1 2 := by decide
    rw [hconj_eq, s3TwoSwap_eval_elems.2.2.2.1, s3TwoSwap_eval_elems.2.1]
    norm_num
  let f : Equiv.Perm (Fin 3) → ℂ := fun σ ↦ (s3TwoSwapProb σ : ℂ)
  have hcp0 : (fourierTransform f (s3Irrep 0)).charpoly = Polynomial.X - 1 := by
    have hp : ∑ σ : Equiv.Perm (Fin 3), s3TwoSwapProb σ = 1 :=
      (isSymmetricProb_iff.mp hsym).1.sum_eq_one
    have hsum : ∑ σ : Equiv.Perm (Fin 3), f σ = 1 := by
      simpa [f] using congrArg ((↑) : ℝ → ℂ) hp
    have hT0 : fourierTransform f (s3Irrep 0) = (1 : ℂ) • LinearMap.id := by
      refine LinearMap.ext fun v ↦ ?_
      rw [fourierTransform_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have hterm : ∀ σ : Equiv.Perm (Fin 3), f σ • (s3Irrep 0 σ v) = f σ • v := fun _ ↦ rfl
      simp_rw [hterm, ← Finset.sum_smul, hsum]
    let b0 : Module.Basis (Fin 1) ℂ (EuclideanSpace ℂ (Fin (s3IrrepDim 0))) :=
      (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis
    rw [hT0, ← LinearMap.charpoly_toMatrix _ b0]
    have hm : LinearMap.toMatrix b0 b0 ((1 : ℂ) • (LinearMap.id : Module.End ℂ _)) =
        Matrix.diagonal (fun _ ↦ (1 : ℂ)) := by
      rw [map_smul, show (LinearMap.id : Module.End ℂ _) = 1 from rfl, LinearMap.toMatrix_one]
      ext j k
      simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [hm, Matrix.charpoly_diagonal, Fin.prod_univ_one]
    simp
  have hcp1 : (fourierTransform f (s3Irrep 1)).charpoly = Polynomial.X + 1 := by
    have hT : fourierTransform f (s3Irrep 1) = (-1 : ℂ) • LinearMap.id := by
      refine LinearMap.ext fun v ↦ ?_
      have hsum : ∑ σ : Equiv.Perm (Fin 3), f σ * ((Equiv.Perm.sign σ : ℤ) : ℂ) = -1 := by
        have sgn1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
        have sgn2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
        rw [sum_perm_fin_three]
        simp only [f, s3TwoSwap_eval_elems, sgn1, sgn2]
        norm_num
      rw [fourierTransform_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have hterm : ∀ σ : Equiv.Perm (Fin 3),
          f σ • (s3Irrep 1 σ v) = (f σ * ((Equiv.Perm.sign σ : ℤ) : ℂ)) • v := fun σ ↦ by
        change f σ • (((Equiv.Perm.sign σ : ℤ) : ℂ) • v) = _
        rw [smul_smul]
      simp_rw [hterm, ← Finset.sum_smul, hsum]
    rw [hT]
    let b1 : Module.Basis (Fin 1) ℂ (EuclideanSpace ℂ (Fin (s3IrrepDim 1))) :=
      (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis
    rw [← LinearMap.charpoly_toMatrix _ b1]
    have hm : LinearMap.toMatrix b1 b1 ((-1 : ℂ) • (LinearMap.id : Module.End ℂ _)) =
        Matrix.diagonal (fun _ ↦ (-1 : ℂ)) := by
      rw [map_smul, show (LinearMap.id : Module.End ℂ _) = 1 from rfl, LinearMap.toMatrix_one]
      ext j k
      simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [hm, Matrix.charpoly_diagonal, Fin.prod_univ_one]
    simp [sub_neg_eq_add]
  have hcp2 : (fourierTransform f (s3Irrep 2)).charpoly =
      (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) * (Polynomial.X + Polynomial.C (1 / 2 : ℂ)) := by
    let eStd : EuclideanSpace ℂ (Fin (s3IrrepDim 2)) ≃ₗ[ℂ] s3AugSubspace :=
      s3StdOrthonormalBasis.repr.symm.toLinearEquiv
    have hconj : eStd.conj (fourierTransform f (s3Irrep 2)) =
        fourierTransform f s3StdUnitaryRep := by
      refine LinearMap.ext fun u ↦ ?_
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap,
        fourierTransform_apply, fourierTransform_apply, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [map_smul]
      congr 1
      change s3StdOrthonormalBasis.repr.symm (s3StdOrthonormalBasis.repr
        (s3StdUnitaryRep σ (s3StdOrthonormalBasis.repr.symm (s3StdOrthonormalBasis.repr u)))) =
        s3StdUnitaryRep σ u
      simp
    rw [← LinearEquiv.charpoly_conj eStd, hconj]
    let v₀ : s3AugSubspace := ⟨WithLp.toLp 2 ![0, 1, -1], by
      rw [mem_s3AugSubspace_iff, Fin.sum_univ_three]; norm_num⟩
    let v₁ : s3AugSubspace := ⟨WithLp.toLp 2 ![2, -1, -1], by
      rw [mem_s3AugSubspace_iff, Fin.sum_univ_three]; norm_num⟩
    have hli : LinearIndependent ℂ ![v₀, v₁] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      have h0 := congrArg (fun w : s3AugSubspace ↦ (w : EuclideanSpace ℂ (Fin 3)) 0) hc
      have h1 := congrArg (fun w : s3AugSubspace ↦ (w : EuclideanSpace ℂ (Fin 3)) 1) hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero, PiLp.add_apply,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, v₀, v₁] at h0 h1
      norm_num at h0 h1
      have hc1 : c 1 = 0 := h0
      have hc0 : c 0 = 0 := by linear_combination h1 + hc1
      intro i; fin_cases i <;> assumption
    let b2 : Module.Basis (Fin 2) ℂ s3AugSubspace :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_s3AugSubspace])
    have hft_apply : ∀ u : s3AugSubspace,
        fourierTransform f s3StdUnitaryRep u =
          (1 / 2 : ℂ) • s3StdUnitaryRep (Equiv.swap 0 1) u +
            (1 / 2 : ℂ) • s3StdUnitaryRep (Equiv.swap 0 2) u := fun u ↦ by
      rw [fourierTransform_apply, sum_perm_fin_three]
      simp [f, s3TwoSwap_eval_elems, add_comm]
    have hv0 : fourierTransform f s3StdUnitaryRep v₀ = (1 / 2 : ℂ) • v₀ := by
      apply Subtype.ext
      refine PiLp.ext fun j ↦ ?_
      rw [hft_apply]
      fin_cases j <;> simp [v₀, Equiv.swap_apply_def]
    have hv1 : fourierTransform f s3StdUnitaryRep v₁ = (-1 / 2 : ℂ) • v₁ := by
      apply Subtype.ext
      refine PiLp.ext fun j ↦ ?_
      rw [hft_apply]
      fin_cases j <;> simp [v₁, Equiv.swap_apply_def] <;> norm_num
    have hm : LinearMap.toMatrix b2 b2 (fourierTransform f s3StdUnitaryRep) =
        Matrix.diagonal ![(1 / 2 : ℂ), (-1 / 2 : ℂ)] := by
      have hb0 : b2 0 = v₀ := by simp [b2]
      have hb1 : b2 1 = v₁ := by simp [b2]
      ext j k
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      fin_cases k
      · change (b2.repr ((fourierTransform f s3StdUnitaryRep) (b2 0))) j = _
        rw [hb0, hv0, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← hb0,
          Module.Basis.repr_self, Finsupp.single_apply]
        fin_cases j <;> simp
      · change (b2.repr ((fourierTransform f s3StdUnitaryRep) (b2 1))) j = _
        rw [hb1, hv1, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← hb1,
          Module.Basis.repr_self, Finsupp.single_apply]
        fin_cases j <;> simp
    rw [← LinearMap.charpoly_toMatrix _ b2, hm, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp [sub_neg_eq_add, neg_div]
  refine ⟨hsym, hnc, ?_⟩
  rw [charpoly_rightWalkMatrix s3Irrep pairwise_isEmpty_equiv_s3Irrep hcard f, Fin.prod_univ_three,
    hcp0, hcp1, hcp2]
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
    s3IrrepDim_zero, s3IrrepDim_one, s3IrrepDim_two]
  ring

end PermFinThreeWitness

end Representation

end
