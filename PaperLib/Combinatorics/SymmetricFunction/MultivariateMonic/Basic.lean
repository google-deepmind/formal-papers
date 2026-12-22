module

public import PaperLib.Combinatorics.SymmetricFunction.PartialSchur
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur

import Mathlib.RingTheory.Polynomial.Pochhammer
import PaperLib.Combinatorics.SymmetricFunction.HookContent
import PaperLib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Data.Fin.StrictAnti

/-!
# General Multivariate Monic Polynomials, Bialternant Identity, and Confluent Specialization

Given a sequence of univariate polynomials $\varphi = (\varphi_k)_{k \ge 0}$ over a commutative
ring $R$, this module defines the canonical multivariate symmetric polynomials
`MvPolynomial.multivariateMonicPoly`:
\[
  \Phi_\mu(x_0, \dots, x_{n-1})
  := \sum_{\nu \subseteq \mu}
     \det\bigl([X^{\beta_k(\nu)}]\,\varphi_{\beta_j(\mu)}\bigr)_{0 \le j, k < n}
     \, s_\nu(x_0, \dots, x_{n-1})
\]
for $\mu'_0 \le n$ (and $0$ when $\mu'_0 > n$), where $\beta_j(\mu) = \mu_j + n - 1 - j$ are the
row beta-numbers relative to $n$.

## Main declarations

- `MvPolynomial.multivariateMonicPoly`, `MvPolynomial.multivariateMonicPoly_def`,
  `MvPolynomial.multivariateMonicPoly_eq_zero_of_lt_colLen`,
  `MvPolynomial.multivariateMonicPoly_bot_of_coeff`, `MvPolynomial.multivariateMonicPoly_bot`,
  `MvPolynomial.isSymmetric_multivariateMonicPoly`, `MvPolynomial.map_multivariateMonicPoly`,
  `MvPolynomial.multivariateMonicPoly_X_pow`, `MvPolynomial.det_coeff_betaNumber_self`,
  `MvPolynomial.homogeneousComponent_card_multivariateMonicPoly`,
  `MvPolynomial.coeff_rowLenWeight_multivariateMonicPoly`,
  `MvPolynomial.coeff_schur_self_multivariateMonicPoly`: constructive Schur-expansion definition
  and basic structural API.
- `MvPolynomial.multivariateMonicPoly_mul_alternant`,
  `MvPolynomial.eval_multivariateMonicPoly_mul_alternant`,
  `MvPolynomial.det_eval_monic_orderEmb_eq_vandermonde_mul`: Jacobi's bialternant identity
  $\Phi_\mu(x) \cdot a_\delta(x) = \det(\varphi_{\beta_j(\mu)}(x_k))_{0 \le k, j < n}$.
- `MvPolynomial.multivariateMonicPoly_eq_sum_subdiagrams_ite`,
  `MvPolynomial.multivariateMonicPoly_eq_sum_subdiagrams`,
  `MvPolynomial.diagramSchurPoly_eq_sum_multivariateMonicPoly`: general determinant basis-change
  formula between two polynomial families $\varphi$ and $\psi$.
- `MvPolynomial.aeval_const_diagramSchurPoly`, `MvPolynomial.eval_const_multivariateMonicPoly`,
  `MvPolynomial.aeval_const_multivariateMonicPoly_eq_div`: confluent specialization
  $(t_0, \dots, t_{p-1}) \mapsto (t, \dots, t)$ expressing
  $\bigl(\prod_{j < p} j!\bigr) \Phi_\mu(t, \dots, t)$ as the Wronskian determinant
  $\det(\varphi_{\beta_{\mathrm{rev}(k)}(\mu)}^{(j)}(t))_{0 \le j, k < p}$.

## References

* Bhargavi Jonnadula, Jonathan P. Keating, Francesco Mezzadri, *On the moments of characteristic
  polynomials*, arXiv:2106.11743 (2021) (source licensed under CC BY 4.0).
-/

open Finset MvPolynomial TauCeti
open scoped Polynomial

public section

namespace MvPolynomial

/-! ### Pigeonhole non-containment determinant vanishing and triangular diagonals -/

section Pigeonhole

private lemma exists_ge_perm_le {r : ℕ} (π : Equiv.Perm (Fin r)) (i₀ : Fin r) :
    ∃ i : Fin r, i₀ ≤ i ∧ π i ≤ i₀ := by
  by_contra h
  push Not at h
  let s : Finset (Fin r) := univ.filter fun i ↦ i₀ ≤ i
  let t : Finset (Fin r) := univ.filter fun j ↦ i₀ < j
  have hsub : s.image π ⊆ t := fun j hj ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    simp only [s, t, mem_filter, mem_univ, true_and] at hi ⊢
    exact h i hi
  have htsub : t ⊂ s := _root_.ssubset_iff_subset_ne.mpr
    ⟨fun j hj ↦ by simp only [s, t, mem_filter, mem_univ, true_and] at hj ⊢; exact hj.le,
     fun heq ↦ by
       have hmem : i₀ ∈ t := heq ▸ (mem_filter.mpr ⟨mem_univ _, le_rfl⟩ : i₀ ∈ s)
       exact lt_irrefl i₀ (mem_filter.mp hmem).2⟩
  exact not_lt_of_ge ((card_image_of_injective s π.injective).symm.trans_le (card_le_card hsub))
    (card_lt_card htsub)

private theorem det_lower_betaNumber_eq_zero_of_not_le {R : Type*} [CommRing R]
    {μ ν : YoungDiagram} {n : ℕ} (hν : ν.colLen 0 ≤ n) (hnot : ¬ ν ≤ μ)
    (M : ℕ → ℕ → R) (hM : ∀ m r, m < r → M m r = 0) :
    (Matrix.of fun j k : Fin n ↦ M (μ.betaNumber n j) (ν.betaNumber n k)).det = 0 := by
  have hex : ∃ j₀ : Fin n, μ.rowLen j₀ < ν.rowLen j₀ := by
    by_contra hall; push Not at hall; apply hnot
    rintro ⟨i, j⟩ hij
    rw [YoungDiagram.mem_iff_lt_rowLen] at hij ⊢
    by_cases hin : i < n
    · exact hij.trans_le (hall ⟨i, hin⟩)
    · have hzero : ν.rowLen i = 0 :=
        YoungDiagram.rowLen_eq_zero_iff.mpr (hν.trans (Nat.not_lt.mp hin))
      omega
  obtain ⟨j₀, hj₀⟩ := hex
  rw [Matrix.det_apply]
  refine sum_eq_zero fun π _ ↦ ?_
  obtain ⟨j, hj_ge, hπinv_le⟩ := exists_ge_perm_le π⁻¹ j₀
  have hprod : ∏ k : Fin n,
      (Matrix.of fun a b : Fin n ↦ M (μ.betaNumber n a) (ν.betaNumber n b)) (π k) k = 0 := by
    refine prod_eq_zero (mem_univ (π⁻¹ j)) ?_
    rw [Matrix.of_apply, show π (π⁻¹ j) = j from π.apply_symm_apply j]
    have hrow_μ : μ.rowLen j ≤ μ.rowLen j₀ := μ.rowLen_anti j₀ j hj_ge
    have hrow_ν : ν.rowLen j₀ ≤ ν.rowLen (π⁻¹ j) := ν.rowLen_anti (π⁻¹ j) j₀ hπinv_le
    refine hM _ _ (by
      simp only [YoungDiagram.betaNumber_def]
      have hj1 : (j₀ : ℕ) ≤ j := hj_ge
      have hj2 : (π⁻¹ j : ℕ) ≤ j₀ := hπinv_le
      have hj3 : (j : ℕ) < n := j.isLt
      omega)
  rw [hprod, smul_zero]

private theorem det_lower_betaNumber_self {R : Type*} [CommRing R]
    (μ : YoungDiagram) (n : ℕ) (M : ℕ → ℕ → R) (hM : ∀ m r, m < r → M m r = 0) :
    (Matrix.of fun j k : Fin n ↦ M (μ.betaNumber n j) (μ.betaNumber n k)).det =
      ∏ j : Fin n, M (μ.betaNumber n j) (μ.betaNumber n j) := by
  rw [Matrix.det_of_isUpperTriangular]
  · rfl
  · exact fun j k hkj ↦ hM _ _ (μ.betaNumber_lt_betaNumber (Fin.lt_def.mp hkj) j.isLt)

private lemma natDegree_le_coeff_zero {R : Type*} [Semiring R] {p : Polynomial R} {m r : ℕ}
    (hp : p.natDegree ≤ m) (hmr : m < r) : p.coeff r = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hmr)

private lemma perm_sign_revPerm_sq {R : Type*} [CommRing R] (n : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : R) *
      ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;> simp [h]

private lemma betaNumber_lt_rowLen_add {μ : YoungDiagram} {n : ℕ} (j : Fin n) :
    μ.betaNumber n j < μ.rowLen 0 + n := by
  have hanti : μ.rowLen j ≤ μ.rowLen 0 := μ.rowLen_anti 0 j (Nat.zero_le _)
  have hj := j.isLt
  simp only [YoungDiagram.betaNumber_def]; omega

end Pigeonhole

/-! ### Definition and basic properties of `multivariateMonicPoly` -/

section DefinitionAndBasic

variable {R : Type*} [CommRing R]

/-- **Canonical multivariate monic polynomial** `Φ_μ(x₀, …, x_{n-1})` associated to a univariate
polynomial sequence `φ : ℕ → R[X]` and a Young diagram `μ`, defined constructively by its Schur
expansion over `ν ∈ μ.subdiagrams` when `μ.colLen 0 ≤ n` and as `0` otherwise. -/
noncomputable def multivariateMonicPoly (φ : ℕ → R[X]) (n : ℕ) (μ : YoungDiagram) :
    MvPolynomial (Fin n) R :=
  if μ.colLen 0 ≤ n then
    ∑ ν ∈ μ.subdiagrams,
      (Matrix.of fun j k : Fin n ↦ (φ (μ.betaNumber n j)).coeff (ν.betaNumber n k)).det •
        diagramSchurPoly n R ν
  else 0

/-- Definitional expansion of `MvPolynomial.multivariateMonicPoly`. -/
theorem multivariateMonicPoly_def (φ : ℕ → R[X]) (n : ℕ) (μ : YoungDiagram) :
    multivariateMonicPoly φ n μ =
      if μ.colLen 0 ≤ n then
        ∑ ν ∈ μ.subdiagrams,
          (Matrix.of fun j k : Fin n ↦ (φ (μ.betaNumber n j)).coeff (ν.betaNumber n k)).det •
            diagramSchurPoly n R ν
      else 0 := (rfl)

/-- A multivariate monic polynomial vanishes when the Young diagram has more rows than variables. -/
theorem multivariateMonicPoly_eq_zero_of_lt_colLen (φ : ℕ → R[X]) {n : ℕ} {μ : YoungDiagram}
    (h : n < μ.colLen 0) : multivariateMonicPoly φ n μ = 0 := by
  rw [multivariateMonicPoly_def, ite_eq_right (not_le.mpr h)]

/-- For any polynomial family with `natDegree (φ k) ≤ k` and `coeff (φ k) k = 1`, the empty-shape
multivariate polynomial equals `1`. -/
theorem multivariateMonicPoly_bot_of_coeff (φ : ℕ → R[X])
    (hdeg : ∀ k, (φ k).natDegree ≤ k) (hcoeff : ∀ k, (φ k).coeff k = 1) (n : ℕ) :
    multivariateMonicPoly φ n ⊥ = 1 := by
  have hcol : (⊥ : YoungDiagram).colLen 0 ≤ n := by simp
  rw [multivariateMonicPoly_def, ite_eq_left hcol, YoungDiagram.subdiagrams_bot, sum_singleton,
    diagramSchurPoly_bot, det_lower_betaNumber_self ⊥ n (fun m r ↦ (φ m).coeff r)
      (fun _ _ h ↦ natDegree_le_coeff_zero (hdeg _) h)]
  simp [hcoeff]

/-- For a monic polynomial family `(φ k).Monic` with `(φ k).natDegree = k`, the empty-shape
multivariate polynomial equals `1`. -/
@[simp]
theorem multivariateMonicPoly_bot (φ : ℕ → R[X]) (hmonic : ∀ k, (φ k).Monic)
    (hdeg : ∀ k, (φ k).natDegree = k) (n : ℕ) :
    multivariateMonicPoly φ n ⊥ = 1 :=
  multivariateMonicPoly_bot_of_coeff φ (fun k ↦ (hdeg k).le)
    (fun k ↦ by have h := (hmonic k).leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg k] at h) n

/-- Every `MvPolynomial.multivariateMonicPoly` is a symmetric polynomial in `Fin n`. -/
theorem isSymmetric_multivariateMonicPoly (φ : ℕ → R[X]) (n : ℕ) (μ : YoungDiagram) :
    (multivariateMonicPoly φ n μ).IsSymmetric := by
  rw [multivariateMonicPoly_def]
  split_ifs
  · intro e; rw [map_sum]
    refine sum_congr rfl fun ν _ ↦ ?_
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, rename_C,
      isSymmetric_diagramSchurPoly n R ν e]
  · exact IsSymmetric.zero

/-- Coefficient-ring homomorphisms commute with `MvPolynomial.multivariateMonicPoly`. -/
theorem map_multivariateMonicPoly {S : Type*} [CommRing S] (f : R →+* S) (φ : ℕ → R[X])
    (n : ℕ) (μ : YoungDiagram) :
    MvPolynomial.map f (multivariateMonicPoly φ n μ) =
      multivariateMonicPoly (fun k ↦ (φ k).map f) n μ := by
  rw [multivariateMonicPoly_def, multivariateMonicPoly_def]
  split_ifs
  · rw [map_sum]
    refine sum_congr rfl fun ν _ ↦ ?_
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C,
      map_diagramSchurPoly, RingHom.map_det, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    refine congrArg
        (fun M : Matrix (Fin n) (Fin n) S ↦ MvPolynomial.C M.det * diagramSchurPoly n S ν)
      (Matrix.ext fun j k ↦ ?_)
    simp [Polynomial.coeff_map]
  · simp

/-- Specializing `φ k = X ^ k` recovers `TauCeti.diagramSchurPoly`. -/
@[simp]
theorem multivariateMonicPoly_X_pow (n : ℕ) (μ : YoungDiagram) :
    multivariateMonicPoly (fun k ↦ (Polynomial.X : R[X]) ^ k) n μ = diagramSchurPoly n R μ := by
  rw [multivariateMonicPoly_def]
  split_ifs with hμ
  · rw [sum_eq_single μ]
    · have hdet : (Matrix.of fun j k : Fin n ↦
          ((Polynomial.X : R[X]) ^ μ.betaNumber n j).coeff (μ.betaNumber n k)).det = 1 := by
        rw [det_lower_betaNumber_self μ n (fun m r ↦ ((Polynomial.X : R[X]) ^ m).coeff r)
          (fun _ _ h ↦ natDegree_le_coeff_zero (Polynomial.natDegree_X_pow_le _) h)]
        exact prod_eq_one fun j _ ↦ by simp [Polynomial.coeff_X_pow]
      rw [hdet, one_smul]
    · intro ν hν hne
      have hνcol : ν.colLen 0 ≤ n :=
        (YoungDiagram.colLen_le_of_le (YoungDiagram.mem_subdiagrams.mp hν) 0).trans hμ
      have hdet0 : (Matrix.of fun j k : Fin n ↦
          ((Polynomial.X : R[X]) ^ μ.betaNumber n j).coeff (ν.betaNumber n k)).det = 0 := by
        rw [Matrix.det_apply]
        refine sum_eq_zero fun π _ ↦ ?_
        by_cases hall : ∀ k : Fin n, μ.betaNumber n (π k) = ν.betaNumber n k
        · have hanti : StrictAnti ((fun k : Fin n ↦ μ.betaNumber n k) ∘ ⇑π) := fun a b hab ↦ by
            dsimp only [Function.comp_apply]; rw [hall a, hall b]
            exact ν.strictAnti_betaNumber n hab
          have hperm : π = 1 :=
            StrictAnti.perm_eq hanti (by simpa using μ.strictAnti_betaNumber n)
          subst hperm
          exact absurd (YoungDiagram.eq_of_betaNumber_eq hμ hνcol fun i hi ↦ by
            simpa using hall ⟨i, hi⟩) hne.symm
        · push Not at hall; obtain ⟨k, hk⟩ := hall
          rw [Finset.prod_eq_zero (mem_univ k) (by
            simp only [Matrix.of_apply, Polynomial.coeff_X_pow]; exact ite_eq_right (Ne.symm hk)),
            smul_zero]
      rw [hdet0, zero_smul]
    · exact fun hnot ↦ absurd (YoungDiagram.self_mem_subdiagrams μ) hnot
  · exact (diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hμ)).symm

/-- For `(φ k).Monic` and `(φ k).natDegree = k`, the diagonal transition determinant at `ν = μ`
equals `1`. -/
theorem det_coeff_betaNumber_self (φ : ℕ → R[X]) (hmonic : ∀ k, (φ k).Monic)
    (hdeg : ∀ k, (φ k).natDegree = k) (n : ℕ) (μ : YoungDiagram) :
    (Matrix.of fun j k : Fin n ↦ (φ (μ.betaNumber n j)).coeff (μ.betaNumber n k)).det = 1 := by
  rw [det_lower_betaNumber_self μ n (fun m r ↦ (φ m).coeff r)
    (fun _ _ h ↦ natDegree_le_coeff_zero (hdeg _).le h)]
  exact prod_eq_one fun j _ ↦ by
    have h := (hmonic (μ.betaNumber n j)).leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg (μ.betaNumber n j)] at h

/-- Extracting the top homogeneous component of degree `μ.card` from `multivariateMonicPoly φ n μ`
recovers `diagramSchurPoly n R μ` when `μ.colLen 0 ≤ n` and `(φ k).Monic ∧ (φ k).natDegree = k`. -/
theorem homogeneousComponent_card_multivariateMonicPoly (φ : ℕ → R[X])
    (hmonic : ∀ k, (φ k).Monic) (hdeg : ∀ k, (φ k).natDegree = k)
    {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    MvPolynomial.homogeneousComponent μ.card (multivariateMonicPoly φ n μ) =
      diagramSchurPoly n R μ := by
  rw [multivariateMonicPoly_def, ite_eq_left hμ, map_sum, sum_eq_single μ]
  · rw [LinearMap.map_smul, det_coeff_betaNumber_self φ hmonic hdeg n μ, one_smul,
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
        isHomogeneous_diagramSchurPoly), ite_eq_left rfl]
  · intro ν hν hne
    have hlt : ν.card < μ.card := card_lt_card (_root_.ssubset_iff_subset_ne.mpr
      ⟨YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hν),
        fun h ↦ hne (YoungDiagram.ext h)⟩)
    rw [LinearMap.map_smul, homogeneousComponent_eq_zero' _ _ (fun d hd heq ↦ by
      have hhd : d.degree = ν.card := by
        rw [Finsupp.degree_eq_weight_one]
        exact isHomogeneous_diagramSchurPoly (mem_support_iff.mp hd)
      omega), smul_zero]
  · exact fun hnot ↦ absurd (YoungDiagram.self_mem_subdiagrams μ) hnot

/-- The coefficient of `multivariateMonicPoly φ n μ` at `rowLenWeight n μ` is `1`
whenever `μ.colLen 0 ≤ n` and `φ` is monic with `natDegree (φ k) = k`. -/
theorem coeff_rowLenWeight_multivariateMonicPoly (φ : ℕ → R[X])
    (hmonic : ∀ k, (φ k).Monic) (hdeg : ∀ k, (φ k).natDegree = k)
    {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (multivariateMonicPoly φ n μ).coeff (rowLenWeight n μ) = 1 := by
  have hdeg_wt : (rowLenWeight n μ).degree = μ.card := by
    rw [Finsupp.degree_eq_sum]; simp only [rowLenWeight_apply]
    rw [Fin.sum_univ_eq_sum_range, YoungDiagram.card_eq_sum_range_rowLen μ hμ]
  have hc := MvPolynomial.coeff_homogeneousComponent μ.card (multivariateMonicPoly φ n μ)
    (rowLenWeight n μ)
  rw [ite_eq_left hdeg_wt, homogeneousComponent_card_multivariateMonicPoly φ hmonic hdeg hμ,
    coeff_diagramSchurPoly_rowLenWeight hμ] at hc
  exact hc.symm

/-- In the Schur basis of degree `μ.card`, the top homogeneous component of
`multivariateMonicPoly φ n μ` has coordinate `1` at `shapePartition μ`. -/
theorem coeff_schur_self_multivariateMonicPoly (φ : ℕ → R[X])
    (hmonic : ∀ k, (φ k).Monic) (hdeg : ∀ k, (φ k).natDegree = k)
    {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    (schurPolyBasis (Fin n) R μ.card).repr
        ⟨MvPolynomial.homogeneousComponent μ.card (multivariateMonicPoly φ n μ),
          mem_symmetricHomogeneousSubmodule.mpr
            ⟨fun e ↦ by
              rw [MvPolynomial.rename_homogeneousComponent,
                isSymmetric_multivariateMonicPoly φ n μ e],
              MvPolynomial.homogeneousComponent_isHomogeneous μ.card _⟩⟩
        ⟨shapePartition μ, by
          simpa [YoungDiagram.colLen_zero_ofPartition] using hμ⟩ = 1 := by
  have hsub :
      (⟨MvPolynomial.homogeneousComponent μ.card (multivariateMonicPoly φ n μ),
          mem_symmetricHomogeneousSubmodule.mpr
            ⟨fun e ↦ by
              rw [MvPolynomial.rename_homogeneousComponent,
                isSymmetric_multivariateMonicPoly φ n μ e],
              MvPolynomial.homogeneousComponent_isHomogeneous μ.card _⟩⟩ :
          symmetricHomogeneousSubmodule (Fin n) R μ.card) =
        schurPolyBasis (Fin n) R μ.card
          ⟨shapePartition μ, by simpa [YoungDiagram.colLen_zero_ofPartition] using hμ⟩ :=
    Subtype.ext (by
      rw [coe_schurPolyBasis, schurPoly_fin_shapePartition]
      exact homogeneousComponent_card_multivariateMonicPoly φ hmonic hdeg hμ)
  rw [hsub, Module.Basis.repr_self, Finsupp.single_eq_same]

end DefinitionAndBasic

/-! ### Jacobi bialternant identity and general determinant basis-change formula -/

section BialternantAndBasisChange

private theorem sum_orderEmb_det_mul {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (T : ℕ → ℕ → R) (hT : ∀ m r, m < r → T m r = 0)
    {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (g : YoungDiagram → M) :
    ∑ ν ∈ μ.subdiagrams,
        (Matrix.of fun j k : Fin n ↦ T (μ.betaNumber n j) (ν.betaNumber n k)).det • g ν =
      ∑ z : Fin n ↪o Fin (μ.rowLen 0 + n),
        (Matrix.of fun j k : Fin n ↦
          T (μ.betaNumber n j) ((YoungDiagram.ofOrderEmb z).betaNumber n k)).det •
          g (YoungDiagram.ofOrderEmb z) := by
  let equiv := YoungDiagram.orderEmbEquivBox (Nat.le_add_left n (μ.rowLen 0))
  symm
  refine Finset.sum_bij_ne_zero (fun z _ _ ↦ YoungDiagram.ofOrderEmb z) ?_ ?_ ?_ (fun _ _ _ ↦ rfl)
  · intro z _ hnz
    refine mem_coe.mpr (YoungDiagram.mem_subdiagrams.mpr ?_)
    by_contra hnot
    exact hnz (by rw [det_lower_betaNumber_eq_zero_of_not_le
      (YoungDiagram.colLen_ofOrderEmb_le z) hnot T hT, zero_smul])
  · exact fun _ _ _ _ _ _ h ↦ YoungDiagram.ofOrderEmb_injective h
  · intro ν hν hnz
    have hle := YoungDiagram.mem_subdiagrams.mp hν
    have hcol : ν.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hle 0).trans hμ
    have hrow : ν.rowLen 0 ≤ μ.rowLen 0 + n - n := by
      rw [Nat.add_sub_cancel]; exact YoungDiagram.rowLen_le_of_le hle 0
    have hdiag : YoungDiagram.ofOrderEmb (equiv.symm ⟨ν, hcol, hrow⟩) = ν := by
      have heq := congrArg Subtype.val (equiv.apply_symm_apply ⟨ν, hcol, hrow⟩)
      exact (YoungDiagram.orderEmbEquivBox_apply_coe (Nat.le_add_left n (μ.rowLen 0))
        (equiv.symm ⟨ν, hcol, hrow⟩)).symm.trans heq
    exact ⟨equiv.symm ⟨ν, hcol, hrow⟩, mem_univ _, by rwa [hdiag], hdiag⟩

/-- **Jacobi's bialternant identity for `multivariateMonicPoly`**: for any sequence `φ : ℕ → R[X]`
with `(φ k).natDegree ≤ k` and any `μ` with `μ.colLen 0 ≤ n`,
`multivariateMonicPoly φ n μ * alternant (Fin n) R (fun j ↦ n - 1 - j) =
det (Polynomial.aeval (X k) (φ (μ.betaNumber n j)))`. -/
theorem multivariateMonicPoly_mul_alternant {R : Type*} [CommRing R] (φ : ℕ → R[X])
    (hφ : ∀ k, (φ k).natDegree ≤ k) {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    multivariateMonicPoly φ n μ * alternant (Fin n) R (fun j ↦ n - 1 - j) =
      (Matrix.of fun k j : Fin n ↦
        Polynomial.aeval (X k : MvPolynomial (Fin n) R) (φ (μ.betaNumber n j))).det := by
  let K : ℕ := μ.rowLen 0 + n
  let A : Matrix (Fin n) (Fin K) (MvPolynomial (Fin n) R) :=
    Matrix.of fun k r ↦ (X k : MvPolynomial (Fin n) R) ^ (r : ℕ)
  let C : Matrix (Fin K) (Fin n) (MvPolynomial (Fin n) R) :=
    Matrix.of fun r j ↦ MvPolynomial.C ((φ (μ.betaNumber n j)).coeff r)
  have hprod : A * C = Matrix.of fun k j : Fin n ↦
      Polynomial.aeval (X k : MvPolynomial (Fin n) R) (φ (μ.betaNumber n j)) := by
    refine Matrix.ext fun k j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, A, C]
    have hlt := Nat.lt_of_le_of_lt (hφ _) (betaNumber_lt_rowLen_add (μ := μ) j)
    have h1 := Polynomial.as_sum_range' (φ (μ.betaNumber n j)) K hlt
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial] at h1
    have h2 := Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
      Polynomial.aeval (X k : MvPolynomial (Fin n) R)
        (Polynomial.C ((φ (μ.betaNumber n j)).coeff r) * (Polynomial.X : R[X]) ^ r)) K
    nth_rw 2 [h1]
    rw [map_sum, ← h2]
    exact sum_congr rfl fun r _ ↦ by
      rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X,
        mul_comm]
  rw [← hprod, Matrix.det_mul_eq_sum_fin_orderEmb A C]
  have hterm (z : Fin n ↪o Fin K) :
      (A.submatrix id z).det * (C.submatrix z id).det =
        (Matrix.of fun j k : Fin n ↦
          (φ (μ.betaNumber n j)).coeff ((YoungDiagram.ofOrderEmb z).betaNumber n k)).det •
            (diagramSchurPoly n R (YoungDiagram.ofOrderEmb z) *
              alternant (Fin n) R (fun j ↦ n - 1 - j)) := by
    let ν := YoungDiagram.ofOrderEmb z
    have hA : (A.submatrix id z).det =
        ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : MvPolynomial (Fin n) R) *
          alternant (Fin n) R (fun j ↦ ν.betaNumber n j) := by
      have hmat : A.submatrix id z =
          (Matrix.of fun k j : Fin n ↦
            (X k : MvPolynomial (Fin n) R) ^ (ν.betaNumber n j)).submatrix
            id Fin.revPerm := by ext k l; simp [A, ν]
      rw [hmat, Matrix.det_permute', ← alternant_def]
    have hC : (C.submatrix z id).det =
        ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : MvPolynomial (Fin n) R) *
          MvPolynomial.C
            ((Matrix.of fun j k : Fin n ↦
              (φ (μ.betaNumber n j)).coeff (ν.betaNumber n k)).det) := by
      have hmat : Matrix.transpose (C.submatrix z id) =
          (MvPolynomial.C.mapMatrix (Matrix.of fun j k : Fin n ↦
            (φ (μ.betaNumber n j)).coeff (ν.betaNumber n k))).submatrix
              id Fin.revPerm := by ext j l; simp [C, ν]
      rw [← Matrix.det_transpose (C.submatrix z id), hmat, Matrix.det_permute',
        ← MvPolynomial.C.map_det]
    rw [hA, hC, diagramSchurPoly_mul_alternant n ν (YoungDiagram.colLen_ofOrderEmb_le z),
      Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_mul_mul_comm, perm_sign_revPerm_sq,
      one_mul, mul_comm (alternant _ _ _)]
  simp_rw [hterm]
  rw [multivariateMonicPoly_def, ite_eq_left hμ, sum_mul]
  simp_rw [smul_mul_assoc]
  exact sum_orderEmb_det_mul (fun m r ↦ (φ m).coeff r)
    (fun _ _ h ↦ natDegree_le_coeff_zero (hφ _) h) hμ _

/-- Evaluated form of Jacobi's bialternant identity in any commutative `R`-algebra `S`. -/
theorem eval_multivariateMonicPoly_mul_alternant {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (φ : ℕ → R[X]) (hφ : ∀ k, (φ k).natDegree ≤ k) {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (x : Fin n → S) :
    MvPolynomial.aeval x (multivariateMonicPoly φ n μ) *
        MvPolynomial.aeval x (alternant (Fin n) R (fun j ↦ n - 1 - j)) =
      (Matrix.of fun k j : Fin n ↦ Polynomial.aeval (x k) (φ (μ.betaNumber n j))).det := by
  have h := congrArg (MvPolynomial.aeval x) (multivariateMonicPoly_mul_alternant φ hφ hμ)
  rw [map_mul, AlgHom.map_det] at h
  refine h.trans (congrArg Matrix.det (Matrix.ext fun k j ↦ ?_))
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  induction (φ (μ.betaNumber n j)) using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a => simp [MvPolynomial.algebraMap_eq]

/-- Strictly-increasing order-embedding form of the bialternant identity: for
`z : Fin c ↪o Fin d`,
`det (aeval (x i) (φ (z j))) = det (vandermonde x) * aeval x (multivariateMonicPoly φ c z)`. -/
theorem det_eval_monic_orderEmb_eq_vandermonde_mul {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (φ : ℕ → R[X]) (hφ : ∀ k, (φ k).natDegree ≤ k) {c d : ℕ} (x : Fin c → S)
    (z : Fin c ↪o Fin d) :
    (Matrix.of fun i j : Fin c ↦ Polynomial.aeval (x i) (φ (z j : ℕ))).det =
      (Matrix.vandermonde x).det *
        MvPolynomial.aeval x (multivariateMonicPoly φ c (YoungDiagram.ofOrderEmb z)) := by
  let μ := YoungDiagram.ofOrderEmb z
  have hbi := eval_multivariateMonicPoly_mul_alternant φ hφ (YoungDiagram.colLen_ofOrderEmb_le z) x
  have hrev_lhs :
      (Matrix.of fun i j : Fin c ↦ Polynomial.aeval (x i) (φ (μ.betaNumber c j))).det =
        ((Equiv.Perm.sign (Fin.revPerm (n := c)) : ℤ) : S) *
          (Matrix.of fun i j : Fin c ↦ Polynomial.aeval (x i) (φ (z j : ℕ))).det := by
    have hmat :
        (Matrix.of fun i j : Fin c ↦ Polynomial.aeval (x i) (φ (μ.betaNumber c j))) =
          (Matrix.of fun i j : Fin c ↦ Polynomial.aeval (x i) (φ (z j : ℕ))).submatrix
            id Fin.revPerm := by ext i j; simp [μ]
    rw [hmat, Matrix.det_permute']
  have hrev_van :
      MvPolynomial.aeval x (alternant (Fin c) R (fun j ↦ c - 1 - j)) =
        ((Equiv.Perm.sign (Fin.revPerm (n := c)) : ℤ) : S) * (Matrix.vandermonde x).det := by
    rw [alternant_def, AlgHom.map_det]
    have hmat :
        (MvPolynomial.aeval x).mapMatrix
            (Matrix.of fun i j : Fin c ↦ (X i : MvPolynomial (Fin c) R) ^ (c - 1 - (j : ℕ))) =
          (Matrix.vandermonde x).submatrix id Fin.revPerm := by
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow,
        MvPolynomial.aeval_X, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply,
        Fin.revPerm_apply, Fin.val_rev]
      have hj := j.isLt; congr 1; omega
    rw [hmat, Matrix.det_permute']
  rw [hrev_lhs, hrev_van] at hbi
  have hsq := perm_sign_revPerm_sq (R := S) c
  calc (Matrix.of fun i j : Fin c ↦ Polynomial.aeval (x i) (φ (z j : ℕ))).det
      = (((Equiv.Perm.sign (Fin.revPerm (n := c)) : ℤ) : S) *
          ((Equiv.Perm.sign (Fin.revPerm (n := c)) : ℤ) : S)) *
          (Matrix.of fun i j : Fin c ↦ Polynomial.aeval (x i) (φ (z j : ℕ))).det := by
            rw [hsq, one_mul]
    _ = ((Equiv.Perm.sign (Fin.revPerm (n := c)) : ℤ) : S) *
          (MvPolynomial.aeval x (multivariateMonicPoly φ c (YoungDiagram.ofOrderEmb z)) *
            (((Equiv.Perm.sign (Fin.revPerm (n := c)) : ℤ) : S) * (Matrix.vandermonde x).det)) := by
            rw [mul_assoc, ← hbi]
    _ = (((Equiv.Perm.sign (Fin.revPerm (n := c)) : ℤ) : S) *
          ((Equiv.Perm.sign (Fin.revPerm (n := c)) : ℤ) : S)) *
          ((Matrix.vandermonde x).det * MvPolynomial.aeval x (multivariateMonicPoly φ c μ)) := by
            ring
    _ = (Matrix.vandermonde x).det * MvPolynomial.aeval x (multivariateMonicPoly φ c μ) := by
            rw [hsq, one_mul]

/-- **General determinant basis-change formula** (guarded matrix entries): for two sequences
`φ ψ : ℕ → R[X]` with `(ψ k).natDegree ≤ k` and transition coefficients
`φ m = ∑ r ≤ m, C (T m r) * ψ r`, expanding `multivariateMonicPoly φ n μ` in
`multivariateMonicPoly ψ n ν` yields the determinant of the
`(ν.betaNumber n k ≤ μ.betaNumber n j)`-guarded transition matrix. -/
theorem multivariateMonicPoly_eq_sum_subdiagrams_ite {R : Type*} [CommRing R]
    (φ ψ : ℕ → R[X]) (hψ : ∀ k, (ψ k).natDegree ≤ k)
    (T : ℕ → ℕ → R) (hT : ∀ m, φ m = ∑ r ∈ Finset.range (m + 1), Polynomial.C (T m r) * ψ r)
    {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    multivariateMonicPoly φ n μ =
      ∑ ν ∈ μ.subdiagrams,
        (Matrix.of fun j k : Fin n ↦
          if ν.betaNumber n k ≤ μ.betaNumber n j then
            T (μ.betaNumber n j) (ν.betaNumber n k)
          else 0).det • multivariateMonicPoly ψ n ν := by
  let T' : ℕ → ℕ → R := fun m r ↦ if r ≤ m then T m r else 0
  have hT'_zero : ∀ m r, m < r → T' m r = 0 := fun m r h ↦ ite_eq_right (not_le.mpr h)
  have hT'_sum : ∀ m, φ m = ∑ r ∈ Finset.range (m + 1), Polynomial.C (T' m r) * ψ r := fun m ↦ by
    rw [hT m]; exact sum_congr rfl fun r hr ↦ by simp [T', Nat.lt_succ_iff.mp (mem_range.mp hr)]
  let K : ℕ := μ.rowLen 0 + n
  have hcoeff_det (ξ : YoungDiagram) :
      (Matrix.of fun j k : Fin n ↦ (φ (μ.betaNumber n j)).coeff (ξ.betaNumber n k)).det =
        ∑ ν ∈ μ.subdiagrams,
          (Matrix.of fun j k : Fin n ↦ T' (μ.betaNumber n j) (ν.betaNumber n k)).det *
            (Matrix.of fun j k : Fin n ↦ (ψ (ν.betaNumber n j)).coeff (ξ.betaNumber n k)).det := by
    let A : Matrix (Fin n) (Fin K) R := Matrix.of fun j r ↦ T' (μ.betaNumber n j) r
    let B : Matrix (Fin K) (Fin n) R := Matrix.of fun r k ↦ (ψ r).coeff (ξ.betaNumber n k)
    have hmul : A * B = Matrix.of fun j k : Fin n ↦
        (φ (μ.betaNumber n j)).coeff (ξ.betaNumber n k) := by
      ext j k; simp only [Matrix.mul_apply, Matrix.of_apply, A, B]
      rw [Fin.sum_univ_eq_sum_range
            (fun r ↦ T' (μ.betaNumber n j) r * (ψ r).coeff (ξ.betaNumber n k)) K,
        ← sum_subset (range_mono (betaNumber_lt_rowLen_add (μ := μ) j)) fun r _ hnot ↦ by
          rw [hT'_zero _ _ (by simp only [mem_range] at hnot; omega), zero_mul],
        hT'_sum (μ.betaNumber n j), Polynomial.finsetSum_coeff]
      exact sum_congr rfl fun r _ ↦ by rw [Polynomial.coeff_C_mul]
    rw [← hmul, Matrix.det_mul_eq_sum_fin_orderEmb A B]
    have hterm (z : Fin n ↪o Fin K) :
        (A.submatrix id z).det * (B.submatrix z id).det =
          (Matrix.of fun j k : Fin n ↦
            T' (μ.betaNumber n j) ((YoungDiagram.ofOrderEmb z).betaNumber n k)).det *
          (Matrix.of fun j k : Fin n ↦
            (ψ ((YoungDiagram.ofOrderEmb z).betaNumber n j)).coeff (ξ.betaNumber n k)).det := by
      let ν := YoungDiagram.ofOrderEmb z
      have hA : (A.submatrix id z).det =
          ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : R) *
            (Matrix.of fun j k : Fin n ↦ T' (μ.betaNumber n j) (ν.betaNumber n k)).det := by
        have hmat : A.submatrix id z =
            (Matrix.of fun j k : Fin n ↦ T' (μ.betaNumber n j) (ν.betaNumber n k)).submatrix
              id Fin.revPerm := by ext j l; simp [A, ν]
        rw [hmat, Matrix.det_permute']
      have hB : (B.submatrix z id).det =
          ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : R) *
            (Matrix.of fun j k : Fin n ↦ (ψ (ν.betaNumber n j)).coeff (ξ.betaNumber n k)).det := by
        have hmat : B.submatrix z id =
            (Matrix.of fun j k : Fin n ↦ (ψ (ν.betaNumber n j)).coeff (ξ.betaNumber n k)).submatrix
              Fin.revPerm id := by ext l k; simp [B, ν]
        rw [hmat, Matrix.det_permute]
      rw [hA, hB, mul_mul_mul_comm, perm_sign_revPerm_sq, one_mul]
    simp_rw [hterm]
    simpa only [smul_eq_mul] using (sum_orderEmb_det_mul T' hT'_zero hμ
      (fun ν ↦
        (Matrix.of fun j k : Fin n ↦ (ψ (ν.betaNumber n j)).coeff (ξ.betaNumber n k)).det)).symm
  rw [multivariateMonicPoly_def, ite_eq_left hμ]
  have hrw :
      ∑ ξ ∈ μ.subdiagrams,
          (Matrix.of fun j k : Fin n ↦ (φ (μ.betaNumber n j)).coeff (ξ.betaNumber n k)).det •
            diagramSchurPoly n R ξ =
        ∑ ξ ∈ μ.subdiagrams,
          (∑ ν ∈ μ.subdiagrams,
            (Matrix.of fun j k : Fin n ↦ T' (μ.betaNumber n j) (ν.betaNumber n k)).det *
              (Matrix.of fun j k : Fin n ↦
                (ψ (ν.betaNumber n j)).coeff (ξ.betaNumber n k)).det) •
            diagramSchurPoly n R ξ :=
    sum_congr rfl fun ξ _ ↦ by rw [hcoeff_det ξ]
  rw [hrw]; simp_rw [sum_smul, mul_smul]; rw [sum_comm]
  refine sum_congr rfl fun ν hν ↦ ?_
  have hν_le := YoungDiagram.mem_subdiagrams.mp hν
  rw [← smul_sum]; congr 1
  rw [multivariateMonicPoly_def, ite_eq_left ((YoungDiagram.colLen_le_of_le hν_le 0).trans hμ)]
  refine (sum_subset (YoungDiagram.subdiagrams_mono hν_le) fun ξ hξ hnot ↦ ?_).symm
  have hξ_col := (YoungDiagram.colLen_le_of_le (YoungDiagram.mem_subdiagrams.mp hξ) 0).trans hμ
  rw [det_lower_betaNumber_eq_zero_of_not_le hξ_col
    (fun hle ↦ hnot (YoungDiagram.mem_subdiagrams.mpr hle)) (fun m r ↦ (ψ m).coeff r)
    (fun _ _ h ↦ natDegree_le_coeff_zero (hψ _) h), zero_smul]

/-- **General determinant basis-change formula** (lower-triangular transition matrix `T`): when
`T m r = 0` for `m < r`, `multivariateMonicPoly φ n μ` expands in `multivariateMonicPoly ψ n ν`
with coefficients `det (T (μ.betaNumber n j) (ν.betaNumber n k))`. -/
theorem multivariateMonicPoly_eq_sum_subdiagrams {R : Type*} [CommRing R]
    (φ ψ : ℕ → R[X]) (hψ : ∀ k, (ψ k).natDegree ≤ k)
    (T : ℕ → ℕ → R) (hT : ∀ m, φ m = ∑ r ∈ Finset.range (m + 1), Polynomial.C (T m r) * ψ r)
    (hT_zero : ∀ m r, m < r → T m r = 0)
    {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    multivariateMonicPoly φ n μ =
      ∑ ν ∈ μ.subdiagrams,
        (Matrix.of fun j k : Fin n ↦ T (μ.betaNumber n j) (ν.betaNumber n k)).det •
          multivariateMonicPoly ψ n ν := by
  rw [multivariateMonicPoly_eq_sum_subdiagrams_ite φ ψ hψ T hT hμ]
  refine sum_congr rfl fun ν _ ↦ ?_
  congr 2; ext j k; simp only [Matrix.of_apply]
  split_ifs with h
  · rfl
  · exact (hT_zero _ _ (not_le.mp h)).symm

/-- Expanding `diagramSchurPoly n R μ` in `multivariateMonicPoly ψ n ν` from the expansion of
`X ^ m` in `ψ`. -/
theorem diagramSchurPoly_eq_sum_multivariateMonicPoly {R : Type*} [CommRing R]
    (ψ : ℕ → R[X]) (hψ : ∀ k, (ψ k).natDegree ≤ k)
    (T : ℕ → ℕ → R)
    (hT : ∀ m, (Polynomial.X : R[X]) ^ m = ∑ r ∈ Finset.range (m + 1), Polynomial.C (T m r) * ψ r)
    (hT_zero : ∀ m r, m < r → T m r = 0)
    {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    diagramSchurPoly n R μ =
      ∑ ν ∈ μ.subdiagrams,
        (Matrix.of fun j k : Fin n ↦ T (μ.betaNumber n j) (ν.betaNumber n k)).det •
          multivariateMonicPoly ψ n ν := by
  rw [← multivariateMonicPoly_X_pow n μ]
  exact multivariateMonicPoly_eq_sum_subdiagrams (fun k ↦ (Polynomial.X : R[X]) ^ k) ψ
    hψ T hT hT_zero hμ

end BialternantAndBasisChange

/-! ### Confluent Specialization (`t₀ = ⋯ = t_{p-1} = t`) -/

section Confluent

private lemma prod_factorial_mul_card_boundedSSYT {p : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ p) :
    (∏ j ∈ Finset.range p, Nat.factorial j) * Nat.card (BoundedSSYT p μ) =
      ∏ i ∈ Finset.range p, ∏ j ∈ Finset.Ico (i + 1) p,
        (μ.betaNumber p i - μ.betaNumber p j) := by
  have hhook_pos : 0 < ∏ c ∈ μ.cells, μ.hookLength c :=
    Finset.prod_pos fun c _ ↦ μ.hookLength_pos c
  refine Nat.mul_right_cancel hhook_pos ?_
  have hrow_fac (i : ℕ) (hip : i < p) :
      Nat.factorial (p - 1 - i) * ∏ j ∈ Finset.range (μ.rowLen i), (p + j - i) =
        Nat.factorial (μ.betaNumber p i) := by
    rw [YoungDiagram.betaNumber_def, Nat.add_comm]
    induction μ.rowLen i with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc,
        show p + m - i = (p - 1 - i + m) + 1 by omega, Nat.factorial_succ, mul_comm]
  calc ((∏ j ∈ Finset.range p, Nat.factorial j) * Nat.card (BoundedSSYT p μ)) *
          ∏ c ∈ μ.cells, μ.hookLength c
      = (∏ j ∈ Finset.range p, Nat.factorial j) *
          (Nat.card (BoundedSSYT p μ) * ∏ c ∈ μ.cells, μ.hookLength c) := by ring
    _ = (∏ j ∈ Finset.range p, Nat.factorial j) * ∏ c ∈ μ.cells, (p + c.2 - c.1) := by
          rw [card_boundedSSYT_mul_prod_hookLength hμ]
    _ = (∏ i ∈ Finset.range p, Nat.factorial (p - 1 - i)) *
          ∏ i ∈ Finset.range p, ∏ j ∈ Finset.range (μ.rowLen i), (p + j - i) := by
          rw [← Finset.prod_range_reflect Nat.factorial p,
            YoungDiagram.prod_cells_eq_prod_range μ hμ]
    _ = ∏ i ∈ Finset.range p, Nat.factorial (μ.betaNumber p i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i hi ↦ hrow_fac i (Finset.mem_range.mp hi)
    _ = (∏ c ∈ μ.cells, μ.hookLength c) *
          ∏ i ∈ Finset.range p, ∏ j ∈ Finset.Ico (i + 1) p,
            (μ.betaNumber p i - μ.betaNumber p j) :=
          (YoungDiagram.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial μ hμ).symm
    _ = (∏ i ∈ Finset.range p, ∏ j ∈ Finset.Ico (i + 1) p,
            (μ.betaNumber p i - μ.betaNumber p j)) * ∏ c ∈ μ.cells, μ.hookLength c := by ring

private lemma iterate_derivative_X_pow_ring {R : Type*} [CommRing R] (m n : ℕ) :
    Polynomial.derivative^[n] ((Polynomial.X : R[X]) ^ m) =
      Polynomial.C ((m.descFactorial n : ℕ) : R) * Polynomial.X ^ (m - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      Nat.descFactorial_succ, Nat.cast_mul, map_mul, Nat.sub_sub]; ring

private theorem aeval_const_diagramSchurPoly_int {p : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ p) :
    (∏ j ∈ Finset.range p, (Nat.factorial j : ℤ)) •
        MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : ℤ[X])) (diagramSchurPoly p ℤ μ) =
      (Matrix.of fun j k : Fin p ↦
        Polynomial.derivative^[j] ((Polynomial.X : ℤ[X]) ^ (μ.betaNumber p (Fin.rev k)))).det := by
  let e : Fin p → ℕ := fun k ↦ μ.betaNumber p (Fin.rev k)
  have hsum_e : ∑ k : Fin p, e k = μ.card + ∑ j : Fin p, (j : ℕ) := by
    calc ∑ k : Fin p, e k = ∑ k : Fin p, μ.betaNumber p (Fin.revPerm k) := rfl
      _ = ∑ k : Fin p, μ.betaNumber p k :=
            Equiv.sum_comp Fin.revPerm (fun k : Fin p ↦ μ.betaNumber p k)
      _ = μ.card + ∑ j : Fin p, (p - 1 - (j : ℕ)) := YoungDiagram.sum_betaNumber μ hμ
      _ = μ.card + ∑ j : Fin p, (j : ℕ) := by
            congr 1; rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin p ↦ (j : ℕ))]
            exact sum_congr rfl fun j _ ↦ by simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  have hdet_eq :
      (Matrix.of fun j k : Fin p ↦ Polynomial.derivative^[j] ((Polynomial.X : ℤ[X]) ^ (e k))).det =
        (Matrix.of fun j k : Fin p ↦ (((e k).descFactorial j : ℕ) : ℤ)).det •
          (Polynomial.X : ℤ[X]) ^ μ.card := by
    rw [Matrix.det_apply, Matrix.det_apply, Finset.sum_smul]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [smul_assoc, Algebra.smul_def, Polynomial.algebraMap_eq]; congr 1
    by_cases hle : ∀ j : Fin p, (σ j : ℕ) ≤ e j
    · have hexp : ∑ j : Fin p, (e j - (σ j : ℕ)) = μ.card := by
        rw [Finset.sum_tsub_distrib _ (fun j _ ↦ hle j),
          Equiv.sum_comp σ (fun j ↦ (j : ℕ)), hsum_e, Nat.add_sub_cancel]
      have hprod : ∏ j : Fin p, Polynomial.derivative^[σ j] ((Polynomial.X : ℤ[X]) ^ e j) =
          Polynomial.C (∏ j : Fin p, (((e j).descFactorial (σ j) : ℕ) : ℤ)) *
            (Polynomial.X : ℤ[X]) ^ μ.card := by
        simp_rw [iterate_derivative_X_pow_ring, Finset.prod_mul_distrib, map_prod,
          Finset.prod_pow_eq_pow_sum, hexp]
      simpa [Matrix.of_apply] using hprod
    · push Not at hle; obtain ⟨j₀, hj₀⟩ := hle
      rw [prod_eq_zero (mem_univ j₀) (by
            simp only [Matrix.of_apply]
            rw [iterate_derivative_X_pow_ring, Nat.descFactorial_eq_zero_iff_lt.mpr hj₀]; simp),
          prod_eq_zero (mem_univ j₀) (by
            simp only [Matrix.of_apply]
            rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj₀, Nat.cast_zero]),
          map_zero, zero_mul]
  have hdesc_det :
      (Matrix.of fun j k : Fin p ↦ (((e k).descFactorial j : ℕ) : ℤ)).det =
        ((∏ j ∈ Finset.range p, Nat.factorial j) * Nat.card (BoundedSSYT p μ) : ℕ) := by
    rw [← Matrix.det_transpose]
    have hmat :
        Matrix.transpose (Matrix.of fun j k : Fin p ↦ (((e k).descFactorial j : ℕ) : ℤ)) =
          Matrix.of fun k j : Fin p ↦ (descPochhammer ℤ (j : ℕ)).eval (e k : ℤ) := by
      ext k j; simp [descPochhammer_eval_eq_descFactorial]
    have hvan := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun k : Fin p ↦ (e k : ℤ)) (fun j : Fin p ↦ descPochhammer ℤ (j : ℕ))
      (fun j ↦ descPochhammer_natDegree ℤ (j : ℕ)) (fun j ↦ monic_descPochhammer ℤ (j : ℕ))
    rw [hmat, ← hvan, Matrix.det_vandermonde, prod_factorial_mul_card_boundedSSYT hμ, Nat.cast_prod,
      ← Fin.prod_univ_eq_prod_range _ p]
    simp_rw [Nat.cast_prod]
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij
      (fun (jk : Σ _ : Fin p, Fin p) _ ↦ (⟨jk.2.rev, jk.1.rev.val⟩ : Σ _ : Fin p, ℕ))
      (fun ⟨j, k⟩ hjk ↦ ?_) (fun ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ h ↦ ?_)
      (fun ⟨i, j'⟩ hij' ↦ ?_) (fun ⟨j, k⟩ hjk ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and,
        Finset.mem_Ico] at hjk ⊢
      exact ⟨by have h1 : (k.rev : ℕ) < (j.rev : ℕ) := Fin.rev_lt_rev.mpr hjk; omega, j.rev.isLt⟩
    · simp only [Sigma.mk.inj_iff] at h
      have hk : k₁ = k₂ := Fin.rev_injective h.1
      have hj : j₁ = j₂ := Fin.rev_injective (Fin.ext (by simpa using h.2))
      subst hk hj; rfl
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ico, true_and] at hij'
      exact ⟨(⟨(⟨j', hij'.2⟩ : Fin p).rev, i.rev⟩ : Σ _ : Fin p, Fin p),
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_Ioi.mpr (Fin.rev_lt_rev.mpr (Fin.mk_lt_mk.mpr hij'.1))⟩,
        by simp [Fin.rev_rev]⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hjk
      have hlt : μ.betaNumber p j.rev ≤ μ.betaNumber p k.rev :=
        (μ.betaNumber_lt_betaNumber (Fin.rev_lt_rev.mpr hjk) j.rev.isLt).le
      dsimp only [e]
      exact (Nat.cast_sub hlt).symm
  have hlhs :
      MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : ℤ[X])) (diagramSchurPoly p ℤ μ) =
        (Nat.card (BoundedSSYT p μ) : ℤ) • (Polynomial.X : ℤ[X]) ^ μ.card := by
    rw [diagramSchurPoly_eq_sum, map_sum]
    have hterm (T : BoundedSSYT p μ) :
        MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : ℤ[X]))
            (monomial (BoundedSSYT.weight T) (1 : ℤ)) = (Polynomial.X : ℤ[X]) ^ μ.card := by
      rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finset.prod_pow_eq_pow_sum, BoundedSSYT.sum_weight]
    simp_rw [hterm]
    rw [sum_const, card_univ, ← Nat.card_eq_fintype_card]; rfl
  rw [hdet_eq, hdesc_det, hlhs, smul_smul, Nat.cast_mul, zsmul_eq_mul, zsmul_eq_mul, Nat.cast_prod]

/-- **Confluent specialization of Schur polynomials**: in `R[X]`,
`(∏ j ∈ range p, j!) • s_μ(X, …, X) = det (derivative^[j] (X ^ μ.betaNumber p (Fin.rev k)))`. -/
theorem aeval_const_diagramSchurPoly {R : Type*} [CommRing R] {p : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ p) :
    (∏ j ∈ Finset.range p, (Nat.factorial j : R)) •
        MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : R[X])) (diagramSchurPoly p R μ) =
      (Matrix.of fun j k : Fin p ↦
        Polynomial.derivative^[j] ((Polynomial.X : R[X]) ^ (μ.betaNumber p (Fin.rev k)))).det := by
  let f : ℤ[X] →+* R[X] := Polynomial.mapRingHom (Int.castRingHom R)
  have h := congrArg f (aeval_const_diagramSchurPoly_int hμ)
  have hmap_lhs : f (MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : ℤ[X]))
      (diagramSchurPoly p ℤ μ)) =
      MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : R[X])) (diagramSchurPoly p R μ) := by
    rw [← map_diagramSchurPoly (Int.castRingHom R)]
    induction (diagramSchurPoly p ℤ μ) using MvPolynomial.induction_on' with
    | monomial d c =>
      simp only [map_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Polynomial.algebraMap_eq, f, map_mul, Polynomial.coe_mapRingHom,
        map_prod, map_pow, Polynomial.map_X, Polynomial.map_C]
    | add a b ha hb => simp [ha, hb]
  have hmap_deriv (m j : ℕ) : f (Polynomial.derivative^[j] ((Polynomial.X : ℤ[X]) ^ m)) =
      Polynomial.derivative^[j] ((Polynomial.X : R[X]) ^ m) := by
    induction j with
    | zero => simp [f]
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; simp [f]
  rw [f.map_det, zsmul_eq_mul, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_intCast] at h
  change ((∏ j ∈ Finset.range p, (Nat.factorial j : ℤ) : ℤ) : R[X]) *
      f (MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : ℤ[X]))
        (diagramSchurPoly p ℤ μ)) = _ at h
  rw [hmap_lhs] at h
  have hcast : (∏ j ∈ Finset.range p, (Nat.factorial j : R)) •
      MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : R[X])) (diagramSchurPoly p R μ) =
      ((∏ j ∈ Finset.range p, (Nat.factorial j : ℤ) : ℤ) : R[X]) *
        MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : R[X])) (diagramSchurPoly p R μ) := by
    rw [Algebra.smul_def, Polynomial.algebraMap_eq, Int.cast_prod]
    simp only [Int.cast_natCast, map_prod, map_natCast]
  rw [hcast, h]; exact congrArg Matrix.det (Matrix.ext fun j k ↦ by simp [hmap_deriv])

/-- **Confluent specialization of `multivariateMonicPoly`**: for any `φ : ℕ → R[X]` with
`(φ k).natDegree ≤ k` and `μ.colLen 0 ≤ p`,
`(∏ j ∈ range p, j!) • Φ_μ(X, …, X) = det (derivative^[j] (φ (μ.betaNumber p (Fin.rev k))))`. -/
theorem eval_const_multivariateMonicPoly {R : Type*} [CommRing R] (φ : ℕ → R[X])
    (hφ : ∀ k, (φ k).natDegree ≤ k) {p : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ p) :
    (∏ j ∈ Finset.range p, (Nat.factorial j : R)) •
        MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : R[X]))
          (multivariateMonicPoly φ p μ) =
      (Matrix.of fun j k : Fin p ↦
        Polynomial.derivative^[j] (φ (μ.betaNumber p (Fin.rev k)))).det := by
  let K : ℕ := μ.rowLen 0 + p
  let A : Matrix (Fin p) (Fin K) R[X] :=
    Matrix.of fun j r ↦ Polynomial.derivative^[j] ((Polynomial.X : R[X]) ^ (r : ℕ))
  let C : Matrix (Fin K) (Fin p) R[X] :=
    Matrix.of fun r k ↦ Polynomial.C ((φ (μ.betaNumber p (Fin.rev k))).coeff r)
  have hprod : A * C = Matrix.of fun j k : Fin p ↦
      Polynomial.derivative^[j] (φ (μ.betaNumber p (Fin.rev k))) := by
    refine Matrix.ext fun j k ↦ ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, A, C]
    have hlt := Nat.lt_of_le_of_lt (hφ _) (betaNumber_lt_rowLen_add (μ := μ) (Fin.rev k))
    have hsum : φ (μ.betaNumber p (Fin.rev k)) =
        ∑ r : Fin K, Polynomial.C ((φ (μ.betaNumber p (Fin.rev k))).coeff r) *
          (Polynomial.X : R[X]) ^ (r : ℕ) := by
      have h1 := Polynomial.as_sum_range' (φ (μ.betaNumber p (Fin.rev k))) K hlt
      simp_rw [← Polynomial.C_mul_X_pow_eq_monomial] at h1
      exact h1.trans (Fin.sum_univ_eq_sum_range (fun r ↦
        Polynomial.C ((φ (μ.betaNumber p (Fin.rev k))).coeff r) * (Polynomial.X : R[X]) ^ r) K).symm
    conv_rhs => rw [hsum, Polynomial.iterate_derivative_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.iterate_derivative_C_mul, mul_comm]
  rw [← hprod, Matrix.det_mul_eq_sum_fin_orderEmb A C]
  have hterm (z : Fin p ↪o Fin K) :
      (A.submatrix id z).det * (C.submatrix z id).det =
        (Matrix.of fun j k : Fin p ↦
          (φ (μ.betaNumber p j)).coeff ((YoungDiagram.ofOrderEmb z).betaNumber p k)).det •
          ((∏ j ∈ Finset.range p, (Nat.factorial j : R)) •
            MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : R[X]))
              (diagramSchurPoly p R (YoungDiagram.ofOrderEmb z))) := by
    let ν := YoungDiagram.ofOrderEmb z
    have hA : (A.submatrix id z).det =
        (∏ j ∈ Finset.range p, (Nat.factorial j : R)) •
          MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : R[X]))
            (diagramSchurPoly p R ν) := by
      rw [aeval_const_diagramSchurPoly (YoungDiagram.colLen_ofOrderEmb_le z)]
      refine congrArg Matrix.det (Matrix.ext fun j k ↦ ?_)
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, A]
      nth_rw 1 [← Fin.rev_rev k]
      rw [← YoungDiagram.betaNumber_ofOrderEmb z (Fin.rev k)]
    have hC : (C.submatrix z id).det =
        Polynomial.C ((Matrix.of fun j k : Fin p ↦
          (φ (μ.betaNumber p j)).coeff (ν.betaNumber p k)).det) := by
      rw [← Matrix.det_transpose]
      have hmat : Matrix.transpose (C.submatrix z id) =
          (Polynomial.C.mapMatrix (Matrix.of fun j k : Fin p ↦
            (φ (μ.betaNumber p j)).coeff (ν.betaNumber p k))).submatrix
              Fin.revPerm Fin.revPerm := by ext j k; simp [C, ν]
      rw [hmat, Matrix.det_submatrix_equiv_self, ← Polynomial.C.map_det]
    rw [hA, hC, mul_comm, ← Polynomial.algebraMap_eq, ← Algebra.smul_def]
  have hrhs := (sum_orderEmb_det_mul (fun m r ↦ (φ m).coeff r)
    (fun _ _ h ↦ natDegree_le_coeff_zero (hφ _) h) hμ (fun ν ↦
      (∏ j ∈ Finset.range p, (Nat.factorial j : R)) •
        MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : R[X]))
          (diagramSchurPoly p R ν))).symm
  simp_rw [hterm]
  rw [multivariateMonicPoly_def, ite_eq_left hμ, map_sum, Finset.smul_sum, hrhs]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [map_smul, smul_comm]

/-- `ℚ`-algebra quotient form of the confluent specialization for `multivariateMonicPoly`. -/
theorem aeval_const_multivariateMonicPoly_eq_div {R : Type*} [CommRing R] [Algebra ℚ R]
    (φ : ℕ → R[X]) (hφ : ∀ k, (φ k).natDegree ≤ k) {p : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ p) :
    MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : R[X]))
        (multivariateMonicPoly φ p μ) =
      Polynomial.C (algebraMap ℚ R (∏ j ∈ Finset.range p, (Nat.factorial j : ℚ))⁻¹) *
        (Matrix.of fun j k : Fin p ↦
          Polynomial.derivative^[j] (φ (μ.betaNumber p (Fin.rev k)))).det := by
  have hprod_ne : (∏ j ∈ Finset.range p, (Nat.factorial j : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have h := congrArg (fun f : R[X] ↦
      Polynomial.C (algebraMap ℚ R (∏ j ∈ Finset.range p, (Nat.factorial j : ℚ))⁻¹) * f)
    (eval_const_multivariateMonicPoly φ hφ hμ)
  rw [Algebra.smul_def, Polynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
    show (∏ j ∈ Finset.range p, (Nat.factorial j : R)) =
      algebraMap ℚ R (∏ j ∈ Finset.range p, (Nat.factorial j : ℚ)) by simp [map_prod],
    ← map_mul, inv_mul_cancel₀ hprod_ne, map_one, map_one, one_mul] at h
  exact h

end Confluent

end MvPolynomial
