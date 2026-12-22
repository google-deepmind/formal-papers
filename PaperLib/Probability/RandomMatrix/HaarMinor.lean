module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Top-Left Principal Minors of Unitary Conjugates and Haar Column Dirichlet Laws

This module develops two pillars of random matrix spectral theory connecting Haar-distributed
unitary/orthogonal matrices with Dirichlet weights:

1. **Algebraic principal-minor cofactor identity**:
   over any commutative star ring `R`, for `U ∈ Matrix.unitaryGroup (Fin (m + 1)) R` and
   `d : Fin (m + 1) → R`, the top-left `m × m` principal minor of `Uᴴ * diagonal d * U` has
   determinant `∑ j, (star (U j (Fin.last m)) * U j (Fin.last m)) * ∏ k ≠ j, d k`. Over `𝕜 = ℝ`
   or `ℂ`, this identifies both the characteristic polynomial of the `(m × m)` top-left principal
   minor of `Uᴴ * diagonal lam * U` and the `(m, m)` cofactor of `Uᴴ * diagonal (lam - z) * U`.
2. **Haar-to-Dirichlet column law (`O(n)` and `U(n)`)**:
   a Fubini uniqueness theorem for compact-group transitive actions on second-countable compact
   Hausdorff spaces identifies the pushforward of `TauCeti.haarProb` on `Matrix.orthogonalGroup`
   and `Matrix.unitaryGroup` along any column vector with the uniform sphere measure, yielding
   `TauCeti.Probability.dirichletMeasure (fun _ ↦ 1 / 2)` (for `O(n)`, `β = 1`) and
   `TauCeti.Probability.dirichletMeasure (fun _ ↦ 1)` (for `U(n)`, `β = 2`) for the squared entry
   moduli `(‖U i j₀‖ ^ 2)_i`.

## Main declarations

* `Matrix.adjugate_conjTranspose_mul_diagonal_mul`,
  `Matrix.det_submatrix_conjTranspose_mul_diagonal_mul`: adjugate and top-left `m × m` principal
  minor determinant of `Uᴴ * diagonal d * U`.
* `Matrix.charpoly_submatrix_conjTranspose_mul_diagonal_mul`,
  `Matrix.det_submatrix_conjTranspose_mul_diagonal_sub`: characteristic polynomial and pointwise
  shifted determinant of the `(m × m)` top-left principal minor of `Uᴴ * diagonal lam * U`.
* `ProbabilityTheory.map_haarProb_eq_of_transitive`: uniqueness of invariant Borel probability
  measures under transitive continuous compact-group actions.
* `ProbabilityTheory.map_sq_col_haarProb_orthogonalGroup`,
  `ProbabilityTheory.map_sq_col_haarProb_unitaryGroup`: squared moduli of any column of a
  Haar-distributed matrix in `O(n)` or `U(n)` follow `dirichletMeasure (fun _ ↦ 1 / 2)` and
  `dirichletMeasure (fun _ ↦ 1)` respectively.
* `Matrix.witness_charpoly_submatrix_finTwo`,
  `ProbabilityTheory.witness_map_sq_col_haarProb_unitaryGroup_two`: concrete `Fin 2`
  algebraic and distributional non-vacuity witnesses.

## References

* André Galligo, Joseph Najnudel, Truong Vu, *Anti-concentration applied to roots of randomized
  derivatives of polynomials*, arXiv:2404.12472 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Polynomial

namespace Matrix

/-! ### 1. Algebraic Principal-Minor Determinant and Characteristic Polynomial Identities -/

section MinorAlgebra

private lemma unitary_mul_conjTranspose_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [StarRing R] (U : unitaryGroup n R) :
    (U : Matrix n n R) * (U : Matrix n n R)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U

private lemma unitary_conjTranspose_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [StarRing R] (U : unitaryGroup n R) :
    (U : Matrix n n R)ᴴ * (U : Matrix n n R) = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U

private lemma adjugate_mul_diagonal_mul_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] {U V : Matrix n n R} (hUV : U * V = 1) (d : n → R) :
    adjugate (V * diagonal d * U) = V * adjugate (diagonal d) * U := by
  have hadjU : adjugate U = U.det • V := by
    calc adjugate U = adjugate U * (U * V) := by rw [hUV, Matrix.mul_one]
      _ = (adjugate U * U) * V := (Matrix.mul_assoc _ _ _).symm
      _ = (U.det • (1 : Matrix n n R)) * V := by rw [adjugate_mul]
      _ = U.det • V := by rw [smul_mul_assoc, Matrix.one_mul]
  have hadjV : adjugate V = V.det • U := by
    calc adjugate V = (U * V) * adjugate V := by rw [hUV, Matrix.one_mul]
      _ = U * (V * adjugate V) := Matrix.mul_assoc _ _ _
      _ = U * (V.det • (1 : Matrix n n R)) := by rw [mul_adjugate]
      _ = V.det • U := by rw [mul_smul_comm, Matrix.mul_one]
  have hdet : U.det * V.det = 1 := by
    rw [← det_mul, hUV, det_one]
  calc adjugate (V * diagonal d * U)
      = adjugate U * adjugate (V * diagonal d) := adjugate_mul_distrib _ _
    _ = adjugate U * (adjugate (diagonal d) * adjugate V) := by rw [adjugate_mul_distrib]
    _ = (U.det • V) * (adjugate (diagonal d) * (V.det • U)) := by rw [hadjU, hadjV]
    _ = (U.det * V.det) • (V * adjugate (diagonal d) * U) := by
          rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, Matrix.mul_assoc]
    _ = V * adjugate (diagonal d) * U := by rw [hdet, one_smul]

private lemma det_submatrix_mul_diagonal_mul_of_mul_eq_one {m : ℕ}
    {R : Type*} [CommRing R] {U V : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (hUV : U * V = 1) (d : Fin (m + 1) → R) :
    det ((V * diagonal d * U).submatrix Fin.castSucc Fin.castSucc) =
      ∑ j : Fin (m + 1),
        (V (Fin.last m) j * U j (Fin.last m)) * ∏ k ∈ Finset.univ.erase j, d k := by
  have hadj := adjugate_fin_succ_eq_det_submatrix (V * diagonal d * U) (Fin.last m) (Fin.last m)
  have hsign : (-1 : R) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [Fin.succAbove_last, hsign, one_mul] at hadj
  rw [← hadj, adjugate_mul_diagonal_mul_of_mul_eq_one hUV, adjugate_diagonal, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal]
  ring

/-- For a unitary matrix `U` over a commutative star ring `R` and any vector `d`,
`adjugate (Uᴴ * diagonal d * U) = Uᴴ * adjugate (diagonal d) * U`. -/
theorem adjugate_conjTranspose_mul_diagonal_mul {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [StarRing R] (U : unitaryGroup n R) (d : n → R) :
    adjugate ((U : Matrix n n R)ᴴ * diagonal d * (U : Matrix n n R)) =
      (U : Matrix n n R)ᴴ * adjugate (diagonal d) * (U : Matrix n n R) :=
  adjugate_mul_diagonal_mul_of_mul_eq_one (unitary_mul_conjTranspose_eq_one U) d

/-- **Top-left principal minor determinant of a unitary diagonal conjugate**: for
`U ∈ unitaryGroup (Fin (m + 1)) R`, the top-left `m × m` minor of `Uᴴ * diagonal d * U` has
determinant `∑ j, (star (U j (Fin.last m)) * U j (Fin.last m)) * ∏ k ∈ univ.erase j, d k`. -/
theorem det_submatrix_conjTranspose_mul_diagonal_mul {m : ℕ}
    {R : Type*} [CommRing R] [StarRing R] (U : unitaryGroup (Fin (m + 1)) R)
    (d : Fin (m + 1) → R) :
    det (((U : Matrix (Fin (m + 1)) (Fin (m + 1)) R)ᴴ * diagonal d *
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) R)).submatrix Fin.castSucc Fin.castSucc) =
      ∑ j : Fin (m + 1),
        (star ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) R) j (Fin.last m)) *
          (U : Matrix (Fin (m + 1)) (Fin (m + 1)) R) j (Fin.last m)) *
          ∏ k ∈ Finset.univ.erase j, d k := by
  simpa only [conjTranspose_apply] using
    det_submatrix_mul_diagonal_mul_of_mul_eq_one (unitary_mul_conjTranspose_eq_one U) d

/-- **Characteristic polynomial of the `(m × m)` top-left minor of `Uᴴ diag(lam) U`**: over
`𝕜 = ℝ` or `ℂ`, the characteristic polynomial of the `(m × m)` top-left principal minor of
`Uᴴ diagonal lam U` equals
`∑ j, C (‖U j (Fin.last m)‖ ^ 2 : 𝕜) * ∏ k ∈ univ.erase j, (X - C (lam k))`. -/
theorem charpoly_submatrix_conjTranspose_mul_diagonal_mul {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (U : unitaryGroup (Fin (m + 1)) 𝕜) (lam : Fin (m + 1) → 𝕜) :
    (((U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)ᴴ * diagonal lam *
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)).submatrix Fin.castSucc Fin.castSucc).charpoly =
      ∑ j : Fin (m + 1),
        Polynomial.C (‖(U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) j (Fin.last m)‖ ^ 2 : 𝕜) *
          ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (lam k)) := by
  let UC : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜[X] :=
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜).map Polynomial.C
  let VC : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜[X] :=
    ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)ᴴ).map Polynomial.C
  have hUV : UC * VC = 1 := by
    rw [← Matrix.map_mul, unitary_mul_conjTranspose_eq_one U]
    simp
  have hVU : VC * UC = 1 := by
    rw [← Matrix.map_mul, unitary_conjTranspose_mul_eq_one U]
    simp
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)ᴴ * diagonal lam *
      (U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)
  have hchar : (M.submatrix Fin.castSucc Fin.castSucc).charpoly =
      det ((VC * diagonal (fun j ↦ Polynomial.X - Polynomial.C (lam j)) * UC).submatrix
        Fin.castSucc Fin.castSucc) := by
    rw [charpoly, charmatrix]
    congr 1
    have hdiag : diagonal (fun j : Fin (m + 1) ↦ Polynomial.X - Polynomial.C (lam j)) =
        diagonal (fun _ ↦ Polynomial.X) - (diagonal lam).map Polynomial.C := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hmul_X : VC * diagonal (fun _ ↦ Polynomial.X) * UC = diagonal (fun _ ↦ Polynomial.X) := by
      have hcomm : diagonal (fun _ : Fin (m + 1) ↦ (Polynomial.X : 𝕜[X])) =
          (Polynomial.X : 𝕜[X]) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜[X]) := by
        refine Matrix.ext fun i j ↦ ?_
        simp [diagonal_apply, Matrix.one_apply]
      rw [hcomm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVU, smul_one_eq_diagonal]
    have hmul_M : VC * (diagonal lam).map Polynomial.C * UC = M.map Polynomial.C := by
      calc VC * (diagonal lam).map Polynomial.C * UC
          = ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)ᴴ * diagonal lam).map Polynomial.C * UC := by
              rw [Matrix.map_mul]
        _ = M.map Polynomial.C := by
              rw [← Matrix.map_mul]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, hmul_X, hmul_M]
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.submatrix_apply, diagonal_apply, Fin.castSucc_inj]
  rw [hchar]
  have hdet := det_submatrix_mul_diagonal_mul_of_mul_eq_one hUV
    (fun j ↦ Polynomial.X - Polynomial.C (lam j))
  refine hdet.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1
  have hvc : VC (Fin.last m) j =
      Polynomial.C (star ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) j (Fin.last m))) := rfl
  have huc : UC j (Fin.last m) =
      Polynomial.C ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) j (Fin.last m)) := rfl
  rw [hvc, huc, ← map_mul, RCLike.star_def, RCLike.conj_mul]

/-- **Shifted `(m × m)` minor determinant formula**: for any `z : 𝕜`,
`det ((Uᴴ * diagonal (fun j ↦ lam j - z) * U)_{[0..m-1]})` equals
`∑ j, ‖U j (Fin.last m)‖^2 * ∏ k ≠ j, (lam k - z)`. -/
theorem det_submatrix_conjTranspose_mul_diagonal_sub {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (U : unitaryGroup (Fin (m + 1)) 𝕜) (lam : Fin (m + 1) → 𝕜) (z : 𝕜) :
    det (((U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)ᴴ * diagonal (fun j ↦ lam j - z) *
        (U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)).submatrix Fin.castSucc Fin.castSucc) =
      ∑ j : Fin (m + 1),
        (‖(U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) j (Fin.last m)‖ ^ 2 : 𝕜) *
          ∏ k ∈ Finset.univ.erase j, (lam k - z) := by
  have h := det_submatrix_conjTranspose_mul_diagonal_mul U (fun j ↦ lam j - z)
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [RCLike.star_def, RCLike.conj_mul]

end MinorAlgebra

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness for the top-left minor characteristic polynomial under
the swap unitary matrix `Matrix.of fun i j ↦ if i = j then 0 else 1` and eigenvalues `![2, 5]`:
the top-left `1 × 1` entry is `5` with characteristic polynomial `X - 5`. -/
theorem witness_charpoly_submatrix_finTwo :
    let U : unitaryGroup (Fin 2) ℂ :=
      ⟨Matrix.of (fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1), by
        rw [mem_unitaryGroup_iff']
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose]⟩
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * diagonal ![2, 5] * (U : Matrix (Fin 2) (Fin 2) ℂ)
    (M.submatrix Fin.castSucc Fin.castSucc).charpoly = Polynomial.X - Polynomial.C 5 := by
  intro U M
  rw [charpoly_submatrix_conjTranspose_mul_diagonal_mul U ![2, 5], Fin.sum_univ_two]
  have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp [U, h0, h1]

end Witnesses

end Matrix

namespace ProbabilityTheory

open TauCeti (haarProb isProbabilityMeasure_haarProb euclideanFiberSum euclideanFiberSum_apply
  measurable_euclideanFiberSum)
open TauCeti.Probability (dirichletMeasure isProbabilityMeasure_dirichletMeasure
  map_euclideanFiberSum_dirichletMeasure map_sq_uniformSphereMeasure uniformSphereMeasure
  uniformSphereMeasure_def)

/-! ### 2. Haar Measure Pushforward on Homogeneous Spheres and Column Dirichlet Laws -/

section HaarHomogeneous

/-- **Uniqueness of invariant probability measures under transitive compact-group actions**:
if a compact topological group `G` acts continuously and transitively on a compact second-countable
Hausdorff space `S` preserving a Borel probability measure `ν`, then for every `e : S`, the
pushforward of `TauCeti.haarProb G` under `g ↦ act g e` equals `ν`. -/
theorem map_haarProb_eq_of_transitive
    {G S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S]
    (act : G → S → S) (hact_cont : Continuous (fun p : G × S ↦ act p.1 p.2))
    (hact_mul : ∀ g h x, act (g * h) x = act g (act h x))
    (hact_trans : ∀ x y : S, ∃ g : G, act g x = y)
    (ν : Measure S) [IsProbabilityMeasure ν] (hν : ∀ g : G, ν.map (act g) = ν)
    (e : S) :
    (haarProb G).map (fun g ↦ act g e) = ν := by
  have _ : IsProbabilityMeasure (haarProb G) := isProbabilityMeasure_haarProb G
  have hcont_g : Continuous (fun g : G ↦ act g e) :=
    hact_cont.comp (continuous_id.prodMk continuous_const)
  let μe : Measure S := (haarProb G).map (fun g ↦ act g e)
  have _ : IsProbabilityMeasure μe :=
    (Measure.isProbabilityMeasure_map_iff hcont_g.aemeasurable).2 inferInstance
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hf_prod_int : Integrable (fun p : G × S ↦ f (act p.1 p.2)) ((haarProb G).prod ν) := by
    obtain ⟨C, hC⟩ := (isCompact_univ.image f.continuous.norm).bddAbove
    refine Integrable.of_bound (f.continuous.comp hact_cont).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hC ⟨act p.1 p.2, mem_univ _, rfl⟩)
  have hlhs : ∫ p : G × S, f (act p.1 p.2) ∂((haarProb G).prod ν) = ∫ x, f x ∂ν := by
    rw [integral_prod _ hf_prod_int]
    have hinner (g : G) : ∫ x, f (act g x) ∂ν = ∫ y, f y ∂ν := by
      have hg : Continuous (act g) := hact_cont.comp (continuous_const.prodMk continuous_id)
      calc ∫ x, f (act g x) ∂ν
          = ∫ y, f y ∂(ν.map (act g)) :=
            (integral_map hg.measurable.aemeasurable
              f.continuous.aestronglyMeasurable).symm
        _ = ∫ y, f y ∂ν := by rw [hν g]
    simp_rw [hinner, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hrhs : ∫ p : G × S, f (act p.1 p.2) ∂((haarProb G).prod ν) = ∫ y, f y ∂μe := by
    rw [integral_prod_symm _ hf_prod_int]
    have hinner (x : S) : ∫ g, f (act g x) ∂haarProb G = ∫ y, f y ∂μe := by
      obtain ⟨h, hh⟩ := hact_trans e x
      calc ∫ g, f (act g x) ∂haarProb G
          = ∫ g, f (act (g * h) e) ∂haarProb G := by
            refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
            dsimp only
            rw [hact_mul, hh]
        _ = ∫ g, f (act g e) ∂haarProb G :=
            integral_mul_right_eq_self (fun g ↦ f (act g e)) h
        _ = ∫ y, f y ∂μe :=
            (integral_map hcont_g.measurable.aemeasurable
              f.continuous.aestronglyMeasurable).symm
    simp_rw [hinner, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  exact hrhs.symm.trans hlhs

end HaarHomogeneous

section ColumnDirichlet

private lemma map_lastCol_haarProb_orthogonalGroup (m : ℕ) :
    (haarProb (Matrix.orthogonalGroup (Fin (m + 1)) ℝ)).map
        (TauCeti.orthogonalGroupLastColumn m) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) := by
  have _ : IsProbabilityMeasure (haarProb (Matrix.orthogonalGroup (Fin (m + 1)) ℝ)) :=
    isProbabilityMeasure_haarProb _
  have _ : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨⟨EuclideanSpace.single (Fin.last m) 1, 0, by simp⟩⟩
  have hO_univ_ne : TauCeti.orthogonalGroupMeasure (m + 1) univ ≠ 0 :=
    NeZero.ne _
  have _ : (((TauCeti.orthogonalGroupMeasure (m + 1) univ)⁻¹) •
      TauCeti.orthogonalGroupMeasure (m + 1)).IsHaarMeasure :=
    Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr hO_univ_ne)
  have huniq : haarProb (Matrix.orthogonalGroup (Fin (m + 1)) ℝ) =
      ((TauCeti.orthogonalGroupMeasure (m + 1) univ)⁻¹) •
        TauCeti.orthogonalGroupMeasure (m + 1) := by
    symm
    refine Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ (haarProb _)
  have _ : IsProbabilityMeasure
      (((TauCeti.orthogonalGroupMeasure (m + 1) univ)⁻¹) •
        TauCeti.orthogonalGroupMeasure (m + 1)) := by
    rw [← huniq]; infer_instance
  have hmeas_col : AEMeasurable (TauCeti.orthogonalGroupLastColumn m)
      (TauCeti.orthogonalGroupMeasure (m + 1)) :=
    (TauCeti.continuous_orthogonalGroupLastColumn m).measurable.aemeasurable
  rw [huniq, Measure.map_smul _ hmeas_col,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure m,
    smul_smul, uniformSphereMeasure_def (EuclideanSpace ℝ (Fin (m + 1)))]
  have huniv : TauCeti.orthogonalGroupMeasure (m + 1) univ =
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ *
        TauCeti.orthogonalGroupMeasure m univ :=
    TauCeti.orthogonalGroupMeasure_univ_succ m
  have hO : TauCeti.orthogonalGroupMeasure m univ ≠ 0 := by
    have hpos := TauCeti.orthogonalGroupVolume_pos m
    rw [TauCeti.orthogonalGroupVolume_def, measureReal_def] at hpos
    intro h0
    simp [h0] at hpos
  have hO_top : TauCeti.orthogonalGroupMeasure m univ ≠ ⊤ := measure_ne_top _ _
  have hS0 : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hS_top : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ ≠ ⊤ :=
    measure_ne_top _ _
  congr 1
  rw [huniv, ENNReal.mul_inv (Or.inl hS0) (Or.inl hS_top), mul_assoc,
    ENNReal.inv_mul_cancel hO hO_top, mul_one]

/-- For any `n ≥ 1` and any column index `j₀ : Fin n`, the squared entries of the `j₀`-th column
of a Haar-distributed real orthogonal matrix in `O(n)` follow `dirichletMeasure (fun _ ↦ 1 / 2)`. -/
theorem map_sq_col_haarProb_orthogonalGroup {n : ℕ} (hn : 1 ≤ n) (j₀ : Fin n) :
    (haarProb (Matrix.orthogonalGroup (Fin n) ℝ)).map
        (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
          WithLp.toLp 2 fun i : Fin n ↦ ((U : Matrix (Fin n) (Fin n) ℝ) i j₀) ^ 2) =
      dirichletMeasure (fun _ : Fin n ↦ 1 / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j₀ (Fin.last m)
  let Pσ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
    ⟨σ.permMatrix ℝ, by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix,
        ← Matrix.permMatrix_mul (R := ℝ) σ⁻¹ σ, inv_mul_cancel, Matrix.permMatrix_one]⟩
  have hperm_pres :
      (haarProb (Matrix.orthogonalGroup (Fin (m + 1)) ℝ)).map (fun U ↦ U * Pσ) =
        haarProb (Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :=
    MeasureTheory.map_mul_right_eq_self _ Pσ
  have hcomp_col :
      (fun U : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
        WithLp.toLp 2 fun i : Fin (m + 1) ↦ ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j₀) ^ 2) =
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        WithLp.toLp 2 fun i ↦ (u.val i) ^ 2) ∘
        (TauCeti.orthogonalGroupLastColumn m ∘ (fun U ↦ U * Pσ)) := by
    funext U
    ext i
    simp only [Function.comp_apply, TauCeti.coe_orthogonalGroupLastColumn,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Submonoid.coe_mul, Pσ,
      WithLp.ofLp_toLp]
    have hmul :
        (((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * σ.permMatrix ℝ) *ᵥ
            (EuclideanSpace.single (Fin.last m) (1 : ℝ)).ofLp) i =
          (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j₀ := by
      rw [← Matrix.mulVec_mulVec]
      have hvec : σ.permMatrix ℝ *ᵥ
          (EuclideanSpace.single (Fin.last m) (1 : ℝ)).ofLp = Pi.single j₀ 1 := by
        rw [Matrix.permMatrix_mulVec]
        ext k
        have heq : σ k = Fin.last m ↔ k = j₀ := by
          rw [← Equiv.eq_symm_apply]
          simp [σ]
        simp only [Function.comp_apply, EuclideanSpace.single, PiLp.ofLp_single,
          Pi.single_apply, heq]
      rw [hvec, Matrix.mulVec_single_one]
      rfl
    rw [hmul]
  rw [hcomp_col, ← Measure.map_map (by fun_prop)
      ((TauCeti.continuous_orthogonalGroupLastColumn m).comp (continuous_mul_const Pσ)).measurable,
    ← Measure.map_map (TauCeti.continuous_orthogonalGroupLastColumn m).measurable
      (continuous_mul_const Pσ).measurable,
    hperm_pres, map_lastCol_haarProb_orthogonalGroup m, map_sq_uniformSphereMeasure]

private noncomputable def unitaryRealifyOrthogonal {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ :=
  ⟨(U : Matrix (Fin n) (Fin n) ℂ).realify,
    Matrix.realify_mem_orthogonalGroup_iff.2 U.property⟩

private noncomputable def actUnitaryRealSphere {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 :=
  ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv (unitaryRealifyOrthogonal U) x.val, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
      ← mem_sphere_zero_iff_norm]
    exact x.property⟩

private lemma norm_complexToRealEuclidean_symm {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖WithLp.toLp 2 ((TauCeti.complexToRealEuclidean (Fin n)).symm x)‖ = ‖x‖ := by
  have hsq : ‖WithLp.toLp 2 ((TauCeti.complexToRealEuclidean (Fin n)).symm x)‖ ^ 2 =
      ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      TauCeti.complexToRealEuclidean_symm_apply_re,
      TauCeti.complexToRealEuclidean_symm_apply_im, sq, sq]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private lemma exists_unitary_mulVec_single_eq_basis {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (j₀ : Fin n) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single j₀ 1 = (b j₀).ofLp := by
  obtain ⟨U, hU⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv.surjective
    ((EuclideanSpace.basisFun (Fin n) ℂ).equiv b (Equiv.refl (Fin n)))
  refine ⟨U, ?_⟩
  have hL : Matrix.UnitaryGroup.toLinearIsometryEquiv U (EuclideanSpace.single j₀ 1) = b j₀ := by
    rw [hU, OrthonormalBasis.equiv_apply_euclideanSpace]
    calc (∑ i : Fin n, (EuclideanSpace.single j₀ (1 : ℂ)) i • b i)
        = (EuclideanSpace.single j₀ (1 : ℂ)) j₀ • b j₀ := by
            refine Finset.sum_eq_single j₀ (fun i _ hi ↦ ?_)
              (fun h ↦ absurd (Finset.mem_univ j₀) h)
            rw [EuclideanSpace.single, PiLp.single_eq_of_ne (p := 2) hi, zero_smul]
      _ = b j₀ := by rw [EuclideanSpace.single, PiLp.single_eq_same 2, one_smul]
  have hcoe := congrArg WithLp.ofLp hL
  simpa only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, EuclideanSpace.single,
    PiLp.ofLp_single] using hcoe

private lemma exists_unitary_act_eq {n : ℕ} (j₀ : Fin n)
    (v : sphere (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      actUnitaryRealSphere U ⟨EuclideanSpace.single (Sum.inl j₀) 1, by simp⟩ = v := by
  let w : Fin n → ℂ := (TauCeti.complexToRealEuclidean (Fin n)).symm v.val
  let wE : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 w
  have hw_norm : ‖wE‖ = 1 := by
    rw [norm_complexToRealEuclidean_symm, mem_sphere_zero_iff_norm.mp v.property]
  have horth : Orthonormal ℂ (({j₀} : Set (Fin n)).domRestrict (fun _ ↦ wE)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [inner_self_eq_norm_sq_to_K, hw_norm]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    ((finrank_euclideanSpace_fin (𝕜 := ℂ)).trans (Fintype.card_fin n).symm)
  obtain ⟨U, hU⟩ := exists_unitary_mulVec_single_eq_basis b j₀
  have hcol : (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single j₀ 1 = w :=
    hU.trans (congrArg WithLp.ofLp (hb j₀ (Set.mem_singleton j₀)))
  have hreal := TauCeti.complexToRealEuclidean_mulVec (U : Matrix (Fin n) (Fin n) ℂ)
    (Pi.single j₀ 1)
  have hpi : TauCeti.complexToRealEuclidean (Fin n) (Pi.single j₀ 1) =
      EuclideanSpace.single (Sum.inl j₀) 1 := by
    ext k
    rcases k with i | i
    · by_cases hi : i = j₀ <;> simp [hi, Pi.single_apply]
    · by_cases hi : i = j₀ <;> simp [hi, Pi.single_apply]
  rw [hcol, ContinuousLinearEquiv.apply_symm_apply, hpi, Matrix.toLpLin_apply] at hreal
  refine ⟨U, Subtype.ext ?_⟩
  change Matrix.UnitaryGroup.toLinearIsometryEquiv (unitaryRealifyOrthogonal U)
    (EuclideanSpace.single (Sum.inl j₀) 1) = v.val
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact hreal.symm

/-- For any `n ≥ 1` and any column index `j₀ : Fin n`, the squared entry norms of the `j₀`-th
column of a Haar-distributed complex unitary matrix in `U(n)` follow
`dirichletMeasure (fun _ ↦ 1)`. -/
theorem map_sq_col_haarProb_unitaryGroup {n : ℕ} (hn : 1 ≤ n) (j₀ : Fin n) :
    (haarProb (Matrix.unitaryGroup (Fin n) ℂ)).map
        (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
          WithLp.toLp 2 fun i : Fin n ↦ ‖(U : Matrix (Fin n) (Fin n) ℂ) i j₀‖ ^ 2) =
      dirichletMeasure (fun _ : Fin n ↦ 1) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nontrivial (Fin n ⊕ Fin n) := ⟨⟨Sum.inl j₀, Sum.inr j₀, Sum.inl_ne_inr⟩⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    ⟨⟨EuclideanSpace.single (Sum.inl j₀) 1, 0, by simp⟩⟩
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 :=
    ⟨EuclideanSpace.single (Sum.inl j₀) 1, by simp⟩
  have hcont : Continuous fun p : Matrix.unitaryGroup (Fin n) ℂ ×
      sphere (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 ↦ actUnitaryRealSphere p.1 p.2 := by
    refine Continuous.subtype_mk ?_ _
    simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, unitaryRealifyOrthogonal]
    refine (PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec ?_ ?_)
    · refine continuous_matrix fun p q ↦ ?_
      have hfst : Continuous fun x : Matrix.unitaryGroup (Fin n) ℂ ×
          sphere (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 ↦
          (x.1 : Matrix (Fin n) (Fin n) ℂ) :=
        (continuous_subtypeVal (X := Matrix (Fin n) (Fin n) ℂ)).comp continuous_fst
      rcases p with i | i <;> rcases q with j | j <;>
        simp only [Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
          Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr, RCLike.re_to_complex,
          RCLike.im_to_complex]
      · exact Complex.continuous_re.comp (hfst.matrix_elem i j)
      · exact (Complex.continuous_im.comp (hfst.matrix_elem i j)).neg
      · exact Complex.continuous_im.comp (hfst.matrix_elem i j)
      · exact Complex.continuous_re.comp (hfst.matrix_elem i j)
    · exact (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin n ⊕ Fin n ↦ ℝ)).comp
        (continuous_subtypeVal.comp continuous_snd)
  have hmul : ∀ (U V : Matrix.unitaryGroup (Fin n) ℂ) (x),
      actUnitaryRealSphere (U * V) x = actUnitaryRealSphere U (actUnitaryRealSphere V x) := by
    intro U V x
    apply Subtype.ext
    have hUV : unitaryRealifyOrthogonal (U * V) =
        unitaryRealifyOrthogonal U * unitaryRealifyOrthogonal V := by
      apply Subtype.ext
      exact Matrix.realify_mul _ _
    simp only [actUnitaryRealSphere, hUV, Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
  have htrans : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1,
      ∃ U : Matrix.unitaryGroup (Fin n) ℂ, actUnitaryRealSphere U x = y := by
    intro x y
    obtain ⟨Ux, hUx⟩ := exists_unitary_act_eq j₀ x
    obtain ⟨Uy, hUy⟩ := exists_unitary_act_eq j₀ y
    refine ⟨Uy * Ux⁻¹, ?_⟩
    rw [← hUx, ← hmul, mul_assoc, inv_mul_cancel, mul_one, hUy]
  have hinv : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n))).map (actUnitaryRealSphere U) =
        uniformSphereMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n)) := fun U ↦ by
    exact (Matrix.UnitaryGroup.toLinearIsometryEquiv
      (unitaryRealifyOrthogonal U)).map_uniformSphereMeasure
  have hsphere : (haarProb (Matrix.unitaryGroup (Fin n) ℂ)).map
      (fun U ↦ actUnitaryRealSphere U e₀) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    map_haarProb_eq_of_transitive actUnitaryRealSphere hcont hmul htrans
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) hinv e₀
  have hcomp_col :
      (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
        WithLp.toLp 2 fun i : Fin n ↦ ‖(U : Matrix (Fin n) (Fin n) ℂ) i j₀‖ ^ 2) =
      euclideanFiberSum (Sum.elim id id) ∘
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 ↦
          WithLp.toLp 2 fun k ↦ (u.val k) ^ 2) ∘
        (fun U ↦ actUnitaryRealSphere U e₀) := by
    funext U
    ext i
    have hact : (actUnitaryRealSphere U e₀).val =
        TauCeti.complexToRealEuclidean (Fin n)
          (fun r ↦ (U : Matrix (Fin n) (Fin n) ℂ) r j₀) := by
      have hvec : (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single j₀ 1 =
          fun r ↦ (U : Matrix (Fin n) (Fin n) ℂ) r j₀ := by
        ext r; simp
      have hreal := TauCeti.complexToRealEuclidean_mulVec (U : Matrix (Fin n) (Fin n) ℂ)
        (Pi.single j₀ 1)
      have hpi : TauCeti.complexToRealEuclidean (Fin n) (Pi.single j₀ 1) = e₀.val := by
        ext k
        rcases k with r | r
        · by_cases hr : r = j₀ <;> simp [hr, e₀, Pi.single_apply]
        · by_cases hr : r = j₀ <;> simp [hr, e₀, Pi.single_apply]
      rw [hvec, hpi] at hreal
      change Matrix.UnitaryGroup.toLinearIsometryEquiv (unitaryRealifyOrthogonal U) e₀.val = _
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      exact hreal.symm
    simp only [Function.comp_apply, euclideanFiberSum_apply, hact]
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have hsl : ∀ f : Fin n → Fin n, f = id →
        ∑ x : Fin n, (if Sum.elim f id (Sum.inl x) = i then
          ((TauCeti.complexToRealEuclidean (Fin n)
            (fun r ↦ (U : Matrix (Fin n) (Fin n) ℂ) r j₀)).ofLp (Sum.inl x)) ^ 2 else 0) =
        ((U : Matrix (Fin n) (Fin n) ℂ) i j₀).re ^ 2 := by
      rintro f rfl
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsr : ∀ f : Fin n → Fin n, f = id →
        ∑ x : Fin n, (if Sum.elim id f (Sum.inr x) = i then
          ((TauCeti.complexToRealEuclidean (Fin n)
            (fun r ↦ (U : Matrix (Fin n) (Fin n) ℂ) r j₀)).ofLp (Sum.inr x)) ^ 2 else 0) =
        ((U : Matrix (Fin n) (Fin n) ℂ) i j₀).im ^ 2 := by
      rintro f rfl
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsl id rfl, hsr id rfl, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hsurj : Function.Surjective (Sum.elim (id : Fin n → Fin n) id) :=
    fun j ↦ ⟨Sum.inl j, rfl⟩
  have hfib : (fun j : Fin n ↦
      ∑ _k : Fin n ⊕ Fin n with Sum.elim id id _k = j, (1 / 2 : ℝ)) = fun _ ↦ 1 := by
    funext j
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have hs1 : (∑ x : Fin n, if Sum.elim (id : Fin n → Fin n) id (Sum.inl x) = j then
        (1 / 2 : ℝ) else 0) = 1 / 2 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hs2 : (∑ x : Fin n, if Sum.elim (id : Fin n → Fin n) id (Sum.inr x) = j then
        (1 / 2 : ℝ) else 0) = 1 / 2 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hs1, hs2]
    norm_num
  have hcont_act : Continuous (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
      actUnitaryRealSphere U e₀) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  rw [hcomp_col, ← Measure.map_map (measurable_euclideanFiberSum _) (by fun_prop),
    ← Measure.map_map (by fun_prop) hcont_act.measurable, hsphere,
    map_sq_uniformSphereMeasure,
    map_euclideanFiberSum_dirichletMeasure hsurj (fun _ ↦ by norm_num), hfib]

end ColumnDirichlet

section Witnesses

/-- Concrete `Fin 2` non-vacuity and separation witness for `U(2)` vs `O(2)`: the squared moduli
of column `0` under `haarProb (unitaryGroup (Fin 2) ℂ)` equal `dirichletMeasure (fun _ ↦ 1)`, a
valid probability measure distinct from the orthogonal law parameter `1 / 2`. -/
theorem witness_map_sq_col_haarProb_unitaryGroup_two :
    (haarProb (Matrix.unitaryGroup (Fin 2) ℂ)).map
        (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
          WithLp.toLp 2 fun i : Fin 2 ↦ ‖(U : Matrix (Fin 2) (Fin 2) ℂ) i 0‖ ^ 2) =
      dirichletMeasure (fun _ : Fin 2 ↦ 1) ∧
      IsProbabilityMeasure (dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))) :=
  ⟨map_sq_col_haarProb_unitaryGroup (n := 2) (by decide) 0,
    isProbabilityMeasure_dirichletMeasure fun _ ↦ one_pos⟩

end Witnesses

end ProbabilityTheory
