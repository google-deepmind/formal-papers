module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Probability.Distributions.Chi.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# GOE Orthogonal Invariance and Dumitriu--Edelman Householder Tridiagonalization

This module develops the real symmetric Gaussian Orthogonal Ensemble (`goeRealMatrix`), its exact
`O(N)` conjugation invariance via `ProbabilityTheory.stdGaussian_map`, explicit measurable
Householder reflections (`householderMatrix`), symmetric tridiagonal matrices (`symmTridiag`), and
the Dumitriu--Edelman (`β = 1`) tridiagonalization theorem equating the ordered eigenvalue law of
`goeRealMatrix N` with that of `symmTridiag` under `goeDumitriuMeasure N`.

## Main declarations

* `ProbabilityTheory.goeRealMatrix`: real symmetric rescaling
  `√(N / 2) * Re(gaussianEnsemble 1 N)`.
* `ProbabilityTheory.eigenvalues₀_goeRealMatrix_eq`: exact eigenvalue rescaling between
  `goeRealMatrix N` and `TauCeti.Probability.gaussianEnsemble 1 N`.
* `ProbabilityTheory.map_conj_goeRealMatrix`: orthogonal invariance of `goeRealMatrix N` under
  `A ↦ Q * A * Qᵀ` for every `Q ∈ Matrix.orthogonalGroup (Fin N) ℝ`.
* `ProbabilityTheory.symmTridiag`: symmetric tridiagonal real matrix from `(a, b)`.
* `ProbabilityTheory.goeDumitriuMeasure`: independent product of `N(0, 1)` diagonals and
  `χ_{N - 1 - i}(1 / √2)` subdiagonals.
* `ProbabilityTheory.householderMatrix`: measurable orthogonal Householder reflection sending `v`
  to `‖v‖ • e₀`.
* `ProbabilityTheory.law_eigenvalues₀_goeRealMatrix_eq_symmTridiag`: Dumitriu--Edelman (`β = 1`)
  eigenvalue-law equivalence between `goeRealMatrix N` and `symmTridiag`.
-/

public section
noncomputable section

open Function Matrix MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Hermitian eigenvalue bridges for real symmetric matrices -/

/-- Embedding a real symmetric matrix into `ℂ` preserves `Matrix.IsHermitian`. -/
theorem isHermitian_ofReal_map {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (A.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  have hij : A j i = A i j := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using congr_fun (congr_fun hA i) j
  exact congrArg Complex.ofReal hij

/-- A real symmetric matrix and its complexification share the exact same `eigenvalues₀`. -/
theorem eigenvalues₀_map_ofReal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (isHermitian_ofReal_map hA).eigenvalues₀ = hA.eigenvalues₀ := by
  have hchar : (A.map Complex.ofReal).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
    simpa only [Complex.coe_algebraMap] using Matrix.charpoly_map A (algebraMap ℝ ℂ)
  have hroots : (A.map Complex.ofReal).charpoly.roots =
      Multiset.map (Complex.ofReal ∘ hA.eigenvalues₀) Finset.univ.val := by
    rw [hchar, hA.charpoly_eq, Polynomial.map_prod]
    simp_rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Complex.coe_algebraMap,
      RCLike.ofReal_real_eq_id, id_eq]
    let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    have hmap : Multiset.map (fun i : Fin N ↦ (hA.eigenvalues i : ℂ)) Finset.univ.val =
        Multiset.map (Complex.ofReal ∘ hA.eigenvalues₀) (Multiset.map e Finset.univ.val) := by
      rw [Multiset.map_map]; rfl
    rw [hmap]
    exact congrArg _ (congrArg Finset.val (Finset.map_univ_equiv e))
  rw [← List.ofFn_inj, ← (isHermitian_ofReal_map hA).sort_roots_charpoly_eq_eigenvalues₀,
    hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort]
  simp only [Function.comp_def, RCLike.re_to_complex, Complex.ofReal_re]
  exact List.mergeSort_of_pairwise (by
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hA.eigenvalues₀_antitone.sortedGE_ofFn)

/-- Orthogonal conjugation preserves symmetry (`IsHermitian`) of real matrices. -/
theorem isHermitian_conj_orthogonal {N : ℕ} {A Q : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) : (Q * A * Qᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA ⊢
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]

/-- Orthogonal conjugation preserves `eigenvalues₀` of real symmetric matrices. -/
theorem eigenvalues₀_conj_orthogonal {N : ℕ} {A Q : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    (isHermitian_conj_orthogonal (Q := Q) hA).eigenvalues₀ = hA.eigenvalues₀ := by
  have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
  have hchar : (Q * A * Qᵀ).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
  rw [← List.ofFn_inj, ← (isHermitian_conj_orthogonal hA).sort_roots_charpoly_eq_eigenvalues₀,
    ← hA.sort_roots_charpoly_eq_eigenvalues₀, hchar]

/-! ### Standard real symmetric GOE matrix -/

/-- Standard real symmetric GOE matrix `A = √(N / 2) * Re(gaussianEnsemble 1 N g)` with diagonal
entries `g (i, i) ~ N(0, 1)` and off-diagonal entries `g (i, j) / √2 ~ N(0, 1/2)`. -/
def goeRealMatrix (N : ℕ) (g : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ Real.sqrt ((N : ℝ) / 2) * (gaussianEnsemble 1 N g i j).re

/-- Definitional expansion of `goeRealMatrix`. -/
theorem goeRealMatrix_def (N : ℕ) (g : Fin N × Fin N → ℝ) :
    goeRealMatrix N g =
      Matrix.of fun i j ↦ Real.sqrt ((N : ℝ) / 2) * (gaussianEnsemble 1 N g i j).re := (rfl)

private lemma sqrt_div_two_mul_inv_sqrt (N : ℕ) (hN : 0 < N) :
    Real.sqrt ((N : ℝ) / 2) * (Real.sqrt N)⁻¹ = (Real.sqrt 2)⁻¹ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.sqrt_div hN0.le, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hN0).ne', one_mul]

/-- Diagonal entries of `goeRealMatrix N g` are `g (i, i)`. -/
@[simp]
theorem goeRealMatrix_apply_self {N : ℕ} (g : Fin N × Fin N → ℝ) (i : Fin N) :
    goeRealMatrix N g i i = g (i, i) := by
  have hN : 0 < N := Fin.pos i
  rw [goeRealMatrix_def, Matrix.of_apply, gaussianEnsemble_apply_self_of_eq_one g rfl i]
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← mul_assoc, ← mul_assoc, sqrt_div_two_mul_inv_sqrt N hN,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul]

/-- Strictly upper-triangular entries of `goeRealMatrix N g` are `g (i, j) / √2`. -/
@[simp]
theorem goeRealMatrix_apply_of_lt {N : ℕ} (g : Fin N × Fin N → ℝ) {i j : Fin N}
    (hij : i < j) : goeRealMatrix N g i j = g (i, j) / Real.sqrt 2 := by
  have hN : 0 < N := Fin.pos i
  rw [goeRealMatrix_def, Matrix.of_apply, gaussianEnsemble_apply_of_lt_of_eq_one g rfl hij]
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← mul_assoc, sqrt_div_two_mul_inv_sqrt N hN, inv_mul_eq_div]

/-- Strictly lower-triangular entries of `goeRealMatrix N g` are `g (j, i) / √2`. -/
@[simp]
theorem goeRealMatrix_apply_of_gt {N : ℕ} (g : Fin N × Fin N → ℝ) {i j : Fin N}
    (hji : j < i) : goeRealMatrix N g i j = g (j, i) / Real.sqrt 2 := by
  have hN : 0 < N := Fin.pos i
  rw [goeRealMatrix_def, Matrix.of_apply, gaussianEnsemble_apply_of_gt_of_eq_one g rfl hji]
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← mul_assoc, sqrt_div_two_mul_inv_sqrt N hN, inv_mul_eq_div]

/-- `goeRealMatrix N g` is symmetric. -/
theorem goeRealMatrix_transpose (N : ℕ) (g : Fin N × Fin N → ℝ) :
    (goeRealMatrix N g)ᵀ = goeRealMatrix N g := by
  ext i j
  rw [Matrix.transpose_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [goeRealMatrix_apply_of_gt g hij, goeRealMatrix_apply_of_lt g hij]
  · rfl
  · rw [goeRealMatrix_apply_of_lt g hji, goeRealMatrix_apply_of_gt g hji]

/-- `goeRealMatrix N g` is real Hermitian (`Aᴴ = A`). -/
theorem isHermitian_goeRealMatrix (N : ℕ) (g : Fin N × Fin N → ℝ) :
    (goeRealMatrix N g).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact goeRealMatrix_transpose N g

/-- `goeRealMatrix N` is measurable. -/
@[fun_prop]
theorem measurable_goeRealMatrix (N : ℕ) : Measurable (goeRealMatrix N) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [goeRealMatrix_apply_of_lt _ hij]; fun_prop
  · simp_rw [goeRealMatrix_apply_self _ i]; fun_prop
  · simp_rw [goeRealMatrix_apply_of_gt _ hji]; fun_prop

/-- Exact complexification rescaling connecting `gaussianEnsemble 1 N` and `goeRealMatrix N`. -/
theorem gaussianEnsemble_one_eq_smul_map_goeRealMatrix (N : ℕ) (g : Fin N × Fin N → ℝ) :
    gaussianEnsemble 1 N g =
      ((Real.sqrt (2 / (N : ℝ)) : ℝ) : ℂ) • (goeRealMatrix N g).map Complex.ofReal := by
  ext i j
  have hN : 0 < N := Fin.pos i
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hscale : Real.sqrt (2 / (N : ℝ)) * Real.sqrt ((N : ℝ) / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show (2 / (N : ℝ)) * ((N : ℝ) / 2) = 1 by
      field_simp [hN0.ne'], Real.sqrt_one]
  have him : (gaussianEnsemble 1 N g i j).im = 0 :=
    (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_gaussianEnsemble_one N) g i j
  rw [Matrix.smul_apply, Matrix.map_apply, goeRealMatrix_def, Matrix.of_apply, smul_eq_mul,
    Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, hscale, Complex.ofReal_one, one_mul]
  exact Complex.ext rfl (by simp [him])

/-- Ordered eigenvalues of `goeRealMatrix N g` equal `√(N / 2)` times those of
`gaussianEnsemble 1 N g`. -/
theorem eigenvalues₀_goeRealMatrix_eq (N : ℕ) (g : Fin N × Fin N → ℝ)
    (k : Fin (Fintype.card (Fin N))) :
    (isHermitian_goeRealMatrix N g).eigenvalues₀ k =
      Real.sqrt ((N : ℝ) / 2) * (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ k := by
  have hN : 0 < N := by rw [Fintype.card_fin] at k; exact Fin.pos k
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpos : 0 < Real.sqrt (2 / (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hmap := isHermitian_ofReal_map (isHermitian_goeRealMatrix N g)
  have hsmul := hmap.eigenvalues₀_smul_of_pos hpos k
  have hmat := gaussianEnsemble_one_eq_smul_map_goeRealMatrix N g
  have hsc : (((Real.sqrt (2 / (N : ℝ)) : ℝ) : ℂ) •
      (goeRealMatrix N g).map Complex.ofReal).IsHermitian :=
    hmap.smul (Complex.conj_ofReal (Real.sqrt (2 / (N : ℝ))))
  have heq : (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ k = hsc.eigenvalues₀ k := by
    have h1 : (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ = hsc.eigenvalues₀ := by
      rw [← List.ofFn_inj,
        ← (isHermitian_gaussianEnsemble 1 N g).sort_roots_charpoly_eq_eigenvalues₀,
        ← hsc.sort_roots_charpoly_eq_eigenvalues₀, hmat]
    exact congr_fun h1 k
  rw [heq, hsmul, eigenvalues₀_map_ofReal, ← mul_assoc, ← Real.sqrt_mul (by positivity),
    show ((N : ℝ) / 2) * (2 / (N : ℝ)) = 1 by field_simp [hN0.ne'], Real.sqrt_one, one_mul]

/-! ### Orthogonal invariance of `goeRealMatrix` -/

private abbrev GoeUpTri (N : ℕ) := {p : Fin N × Fin N // p.1 ≤ p.2}

private def upperToSymm (N : ℕ) :
    EuclideanSpace ℝ (GoeUpTri N) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ where
  toFun x := Matrix.of fun i j ↦
    if h : i = j then x ⟨(i, i), le_rfl⟩
    else if hlt : i < j then x ⟨(i, j), hlt.le⟩ / Real.sqrt 2
    else x ⟨(j, i), (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)).le⟩ / Real.sqrt 2
  map_add' x y := by
    ext i j; simp only [Matrix.of_apply, Matrix.add_apply, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

private def symmToUpper (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (GoeUpTri N) where
  toFun A := WithLp.toLp 2 fun p : GoeUpTri N ↦
    if p.val.1 = p.val.2 then A p.val.1 p.val.1 else Real.sqrt 2 * A p.val.1 p.val.2
  map_add' A B := by
    ext p; simp only [PiLp.add_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' c A := by
    ext p; simp only [PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma upperToSymm_transpose (N : ℕ) (x : EuclideanSpace ℝ (GoeUpTri N)) :
    (upperToSymm N x)ᵀ = upperToSymm N x := by
  ext i j
  simp only [Matrix.transpose_apply, upperToSymm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.ne, hij.ne', hij.not_gt]
  · simp
  · simp [hji, hji.ne, hji.ne', hji.not_gt]

private lemma symmToUpper_upperToSymm (N : ℕ) (x : EuclideanSpace ℝ (GoeUpTri N)) :
    symmToUpper N (upperToSymm N x) = x := by
  ext ⟨⟨i, j⟩, hij⟩
  simp only [symmToUpper, upperToSymm, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
    Matrix.of_apply]
  rcases eq_or_lt_of_le (show i ≤ j from hij) with h | hlt
  · subst h; simp
  · simp only [hlt.ne, ↓reduceIte, ↓reduceDIte, hlt]
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne'

private lemma upperToSymm_symmToUpper {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : Aᵀ = A) :
    upperToSymm N (symmToUpper N A) = A := by
  ext i j
  simp only [upperToSymm, symmToUpper, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, ↓reduceDIte, hij, ↓reduceIte]
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne'
  · simp
  · simp only [hji.ne', ↓reduceDIte, hji.not_gt, hji.ne, ↓reduceIte]
    rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA i) j

private lemma norm_sq_symmToUpper {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : Aᵀ = A) :
    ‖symmToUpper N A‖ ^ 2 = (A * A).trace := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have htr : (A * A).trace = ∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : A j i = A i j := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA i) j
    rw [hji, sq]
  rw [htr, ← Fintype.sum_prod_type']
  let f : Fin N × Fin N → ℝ := fun p ↦ (A p.1 p.2) ^ 2
  have hdisj1 : Disjoint (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2)
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2) :=
    Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ h2.ne h1
  have hdisj2 : Disjoint (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2) ∪
      Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2))
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun p _ h1 h3 ↦ h3.ne' h1,
      Finset.disjoint_filter.mpr fun p _ h2 h3 ↦ (h2.trans h3).false⟩
  have hsplit : ∑ p : Fin N × Fin N, f p =
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2), f p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), f p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), f p) := by
    rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hswap : (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), f p) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), f p := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by simpa using hp)
      (fun p _ q _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun p hp ↦ ⟨(p.2, p.1), by simpa using hp, rfl⟩) (fun p _ ↦ ?_)
    have hji : A p.2 p.1 = A p.1 p.2 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA p.1) p.2
    simp only [f, hji]
  change _ = ∑ p : Fin N × Fin N, f p
  rw [hsplit, hswap, add_assoc, ← two_mul]
  have hlhs : ∑ p : GoeUpTri N, (symmToUpper N A p) ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≤ p.2),
        (if p.1 = p.2 then f p else 2 * f p) := by
    refine Finset.sum_bij (fun p _ ↦ p.val)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun p _ ↦ ?_)
    simp only [symmToUpper, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, f]
    split_ifs with h
    · rw [h]
    · rw [mul_pow, Real.sq_sqrt zero_le_two]
  rw [hlhs]
  have hle_union : Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≤ p.2) =
      Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2) ∪
      Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2) := by
    ext p; simp [le_iff_eq_or_lt]
  rw [hle_union, Finset.sum_union hdisj1]
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [hp]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [hp.ne]

private def conjUpperLinearMap {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (GoeUpTri N) →ₗ[ℝ] EuclideanSpace ℝ (GoeUpTri N) where
  toFun x := symmToUpper N (Q * upperToSymm N x * Qᵀ)
  map_add' x y := by
    rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c x := by
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul]; rfl

private lemma norm_conjUpperLinearMap {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ) (x : EuclideanSpace ℝ (GoeUpTri N)) :
    ‖conjUpperLinearMap Q x‖ = ‖x‖ := by
  have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
  have hA : (upperToSymm N x)ᵀ = upperToSymm N x := upperToSymm_transpose N x
  have hQAQ : (Q * upperToSymm N x * Qᵀ)ᵀ = Q * upperToSymm N x * Qᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
      Matrix.mul_assoc]
  have hsq : ‖conjUpperLinearMap Q x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hlhs : ‖conjUpperLinearMap Q x‖ ^ 2 = ((Q * upperToSymm N x * Qᵀ) *
        (Q * upperToSymm N x * Qᵀ)).trace := norm_sq_symmToUpper hQAQ
    have hrhs : ‖x‖ ^ 2 = (upperToSymm N x * upperToSymm N x).trace := by
      conv_lhs => rw [← symmToUpper_upperToSymm N x]
      exact norm_sq_symmToUpper hA
    rw [hlhs, hrhs]
    have hmul : (Q * upperToSymm N x * Qᵀ) * (Q * upperToSymm N x * Qᵀ) =
        Q * (upperToSymm N x * upperToSymm N x) * Qᵀ := by
      calc (Q * upperToSymm N x * Qᵀ) * (Q * upperToSymm N x * Qᵀ)
          = Q * upperToSymm N x * (Qᵀ * Q) * upperToSymm N x * Qᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Q * (upperToSymm N x * upperToSymm N x) * Qᵀ := by
            rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
  nlinarith [norm_nonneg (conjUpperLinearMap Q x), norm_nonneg x]

private def conjUpperLinearIsometryEquiv {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    EuclideanSpace ℝ (GoeUpTri N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (GoeUpTri N) :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (conjUpperLinearMap Q) (conjUpperLinearMap Qᵀ)
      (by
        ext x p
        have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
        have hA := upperToSymm_transpose N x
        have hQtAQ : (Qᵀ * upperToSymm N x * Q)ᵀ = Qᵀ * upperToSymm N x * Q := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
            Matrix.mul_assoc]
        simp only [LinearMap.comp_apply, LinearMap.id_apply, conjUpperLinearMap, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.transpose_transpose, upperToSymm_symmToUpper hQtAQ]
        have hid : Q * (Qᵀ * upperToSymm N x * Q) * Qᵀ = upperToSymm N x := by
          calc Q * (Qᵀ * upperToSymm N x * Q) * Qᵀ
              = (Q * Qᵀ) * upperToSymm N x * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
            _ = upperToSymm N x := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]
        rw [hid, symmToUpper_upperToSymm])
      (by
        ext x p
        have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
        have hA := upperToSymm_transpose N x
        have hQAQ : (Q * upperToSymm N x * Qᵀ)ᵀ = Q * upperToSymm N x * Qᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
            Matrix.mul_assoc]
        simp only [LinearMap.comp_apply, LinearMap.id_apply, conjUpperLinearMap, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.transpose_transpose, upperToSymm_symmToUpper hQAQ]
        have hid : Qᵀ * (Q * upperToSymm N x * Qᵀ) * Q = upperToSymm N x := by
          calc Qᵀ * (Q * upperToSymm N x * Qᵀ) * Q
              = (Qᵀ * Q) * upperToSymm N x * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
            _ = upperToSymm N x := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
        rw [hid, symmToUpper_upperToSymm])
    norm_map' := norm_conjUpperLinearMap hQ }

private lemma map_projUpper_gaussianMatrixMeasure (N : ℕ) :
    (gaussianMatrixMeasure N).map
        (fun g : Fin N × Fin N → ℝ ↦ WithLp.toLp 2 (fun p : GoeUpTri N ↦ g p.val)) =
      stdGaussian (EuclideanSpace ℝ (GoeUpTri N)) := by
  have hpi : HasLaw (fun g : Fin N × Fin N → ℝ ↦ fun p : GoeUpTri N ↦ g p.val)
      (Measure.pi fun _ : GoeUpTri N ↦ gaussianReal 0 1) (gaussianMatrixMeasure N) :=
    ((iIndepFun_eval_gaussianMatrixMeasure N).precomp Subtype.val_injective).hasLaw_pi
      fun p ↦ hasLaw_eval_gaussianMatrixMeasure N p.val
  rw [← map_pi_eq_stdGaussian, ← hpi.map_eq,
    Measure.map_map (PiLp.continuous_toLp 2 _).measurable (by fun_prop)]
  rfl

private lemma goeRealMatrix_eq_upperToSymm (N : ℕ) (g : Fin N × Fin N → ℝ) :
    goeRealMatrix N g = upperToSymm N (WithLp.toLp 2 fun p : GoeUpTri N ↦ g p.val) := by
  ext i j
  simp only [upperToSymm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.ne]
  · simp
  · simp [hji, hji.ne', hji.not_gt]

/-- **Orthogonal invariance of the GOE.** For every orthogonal matrix `Q ∈ O(N)`, the conjugated
random matrix `Q * goeRealMatrix N g * Qᵀ` has the same distribution as `goeRealMatrix N g`. -/
theorem map_conj_goeRealMatrix (N : ℕ) {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    (gaussianMatrixMeasure N).map (fun g ↦ Q * goeRealMatrix N g * Qᵀ) =
      (gaussianMatrixMeasure N).map (goeRealMatrix N) := by
  let U := conjUpperLinearIsometryEquiv hQ
  have hU_apply (x : EuclideanSpace ℝ (GoeUpTri N)) :
      upperToSymm N (U x) = Q * upperToSymm N x * Qᵀ := by
    have hQAQ : (Q * upperToSymm N x * Qᵀ)ᵀ = Q * upperToSymm N x * Qᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        upperToSymm_transpose, Matrix.mul_assoc]
    exact upperToSymm_symmToUpper hQAQ
  have hfun1 : (fun g : Fin N × Fin N → ℝ ↦ Q * goeRealMatrix N g * Qᵀ) =
      (upperToSymm N) ∘ (⇑U) ∘ (fun g ↦ WithLp.toLp 2 fun p : GoeUpTri N ↦ g p.val) := by
    funext g
    simp only [Function.comp_apply, hU_apply, ← goeRealMatrix_eq_upperToSymm]
  have hfun2 : goeRealMatrix N =
      (upperToSymm N) ∘ (fun g ↦ WithLp.toLp 2 fun p : GoeUpTri N ↦ g p.val) := by
    funext g; exact goeRealMatrix_eq_upperToSymm N g
  have hmeas_upper : Measurable (upperToSymm N) :=
    (upperToSymm N).continuous_of_finiteDimensional.measurable
  have hmeas_proj : Measurable (fun g : Fin N × Fin N → ℝ ↦
      WithLp.toLp 2 (fun p : GoeUpTri N ↦ g p.val)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun p ↦ measurable_pi_apply p.val)
  rw [hfun1, hfun2, ← Measure.map_map hmeas_upper (U.continuous.measurable.comp hmeas_proj),
    ← Measure.map_map U.continuous.measurable hmeas_proj,
    map_projUpper_gaussianMatrixMeasure, stdGaussian_map U,
    ← map_projUpper_gaussianMatrixMeasure, Measure.map_map hmeas_upper hmeas_proj]

/-! ### Symmetric tridiagonal matrices and Dumitriu--Edelman measure -/

/-- Symmetric tridiagonal `N × N` real matrix with diagonal `a` and sub/superdiagonal `b`. -/
def symmTridiag {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then a i
    else if h : i.val + 1 = j.val then b ⟨i.val, by omega⟩
    else if h : j.val + 1 = i.val then b ⟨j.val, by omega⟩
    else 0

/-- Definitional expansion of `symmTridiag`. -/
theorem symmTridiag_def {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    symmTridiag a b = Matrix.of (fun i j ↦
      if i = j then a i
      else if h : i.val + 1 = j.val then b ⟨i.val, by omega⟩
      else if h : j.val + 1 = i.val then b ⟨j.val, by omega⟩
      else 0) := (rfl)

/-- Diagonal entries of `symmTridiag a b` are `a i`. -/
@[simp]
theorem symmTridiag_apply_self {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) (i : Fin N) :
    symmTridiag a b i i = a i := by
  simp [symmTridiag_def]

/-- Superdiagonal entries of `symmTridiag a b` are `b i`. -/
@[simp]
theorem symmTridiag_apply_succ_right {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    {i j : Fin N} (h : i.val + 1 = j.val) :
    symmTridiag a b i j = b ⟨i.val, by omega⟩ := by
  have hne : i ≠ j := fun hij ↦ by subst hij; omega
  simp [symmTridiag_def, hne, h]

/-- Subdiagonal entries of `symmTridiag a b` are `b j`. -/
@[simp]
theorem symmTridiag_apply_succ_left {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    {i j : Fin N} (h : j.val + 1 = i.val) :
    symmTridiag a b i j = b ⟨j.val, by omega⟩ := by
  have hne : i ≠ j := fun hij ↦ by subst hij; omega
  have hne' : i.val + 1 ≠ j.val := by omega
  simp [symmTridiag_def, hne, hne', h]

/-- Entries of `symmTridiag a b` outside the tridiagonal band vanish. -/
theorem symmTridiag_apply_of_ne {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    {i j : Fin N} (h0 : i ≠ j) (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) :
    symmTridiag a b i j = 0 := by
  simp [symmTridiag_def, h0, h1, h2]

/-- `symmTridiag a b` is symmetric. -/
theorem symmTridiag_transpose {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    (symmTridiag a b)ᵀ = symmTridiag a b := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases h0 : i = j
  · subst h0; simp
  · by_cases h1 : i.val + 1 = j.val
    · rw [symmTridiag_apply_succ_left a b h1, symmTridiag_apply_succ_right a b h1]
    · by_cases h2 : j.val + 1 = i.val
      · rw [symmTridiag_apply_succ_right a b h2, symmTridiag_apply_succ_left a b h2]
      · rw [symmTridiag_apply_of_ne a b (Ne.symm h0) h2 h1, symmTridiag_apply_of_ne a b h0 h1 h2]

/-- `symmTridiag a b` is real Hermitian (`Tᴴ = T`). -/
theorem isHermitian_symmTridiag {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    (symmTridiag a b).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact symmTridiag_transpose a b

/-- `symmTridiag` is jointly measurable in `(a, b)`. -/
@[fun_prop]
theorem measurable_symmTridiag (N : ℕ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦ symmTridiag p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  by_cases h0 : i = j
  · subst h0; simp_rw [symmTridiag_apply_self]; fun_prop
  · by_cases h1 : i.val + 1 = j.val
    · simp_rw [symmTridiag_apply_succ_right _ _ h1]; fun_prop
    · by_cases h2 : j.val + 1 = i.val
      · simp_rw [symmTridiag_apply_succ_left _ _ h2]; fun_prop
      · simp_rw [symmTridiag_apply_of_ne _ _ h0 h1 h2]; exact measurable_const

/-- The Dumitriu--Edelman (`β = 1`) product probability measure on `(a, b)`:
independent `a_i ~ N(0, 1)` and `b_i ~ χ_{N - 1 - i}(1 / √2)`. -/
def goeDumitriuMeasure (N : ℕ) : Measure ((Fin N → ℝ) × (Fin (N - 1) → ℝ)) :=
  (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).prod
    (Measure.pi fun i : Fin (N - 1) ↦
      chiMeasure ((N - 1 - i.val : ℕ) : ℝ) ((Real.sqrt 2)⁻¹))

/-- Definitional expansion of `goeDumitriuMeasure`. -/
theorem goeDumitriuMeasure_def (N : ℕ) :
    goeDumitriuMeasure N =
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).prod
        (Measure.pi fun i : Fin (N - 1) ↦
          chiMeasure ((N - 1 - i.val : ℕ) : ℝ) ((Real.sqrt 2)⁻¹)) := (rfl)

/-- `goeDumitriuMeasure N` is a probability measure for every `N`. -/
instance isProbabilityMeasure_goeDumitriuMeasure (N : ℕ) :
    IsProbabilityMeasure (goeDumitriuMeasure N) := by
  rw [goeDumitriuMeasure_def]
  have hchi : ∀ i : Fin (N - 1),
      IsProbabilityMeasure (chiMeasure ((N - 1 - i.val : ℕ) : ℝ) ((Real.sqrt 2)⁻¹)) :=
    fun i ↦ isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _)
      (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
  exact Measure.prod.instIsProbabilityMeasure _ _

/-! ### Explicit measurable Householder reflection -/

/-- Explicit measurable Householder reflection matrix on `ℝ^{n + 1}` mapping `v` to
`‖v‖ • e₀`. -/
def householderMatrix {n : ℕ} (v : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let r : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖
  let u : Fin (n + 1) → ℝ := v - r • Pi.single 0 1
  let s : ℝ := ∑ i : Fin (n + 1), u i ^ 2
  if s = 0 then 1 else 1 - (2 / s) • Matrix.vecMulVec u u

/-- Definitional expansion of `householderMatrix`. -/
theorem householderMatrix_def {n : ℕ} (v : Fin (n + 1) → ℝ) :
    householderMatrix v =
      let r : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖
      let u : Fin (n + 1) → ℝ := v - r • Pi.single 0 1
      let s : ℝ := ∑ i : Fin (n + 1), u i ^ 2
      if s = 0 then 1 else 1 - (2 / s) • Matrix.vecMulVec u u := (rfl)

/-- Every `householderMatrix v` is symmetric. -/
theorem householderMatrix_transpose {n : ℕ} (v : Fin (n + 1) → ℝ) :
    (householderMatrix v)ᵀ = householderMatrix v := by
  rw [householderMatrix_def]
  dsimp only
  split_ifs with hs
  · exact Matrix.transpose_one
  · ext i j
    simp [Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]

/-- Every `householderMatrix v` is an involution: `Q * Q = 1`. -/
theorem householderMatrix_mul_self {n : ℕ} (v : Fin (n + 1) → ℝ) :
    householderMatrix v * householderMatrix v = 1 := by
  rw [householderMatrix_def]
  dsimp only
  set r : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖
  set u : Fin (n + 1) → ℝ := v - r • Pi.single 0 1
  set s : ℝ := ∑ i : Fin (n + 1), u i ^ 2
  split_ifs with hs
  · exact Matrix.mul_one 1
  · ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    have hsum : ∑ k : Fin (n + 1), ((if i = k then (1 : ℝ) else 0) - 2 / s * (u i * u k)) *
        ((if k = j then (1 : ℝ) else 0) - 2 / s * (u k * u j)) =
        (if i = j then 1 else 0) - 4 / s * (u i * u j) +
          (4 / s ^ 2) * (u i * u j) * ∑ k : Fin (n + 1), u k ^ 2 := by
      have hexp (k : Fin (n + 1)) :
          ((if i = k then (1 : ℝ) else 0) - 2 / s * (u i * u k)) *
            ((if k = j then (1 : ℝ) else 0) - 2 / s * (u k * u j)) =
          (if i = k then (if k = j then (1 : ℝ) else 0) else 0) -
            (if i = k then 2 / s * (u k * u j) else 0) -
            (if k = j then 2 / s * (u i * u k) else 0) +
            (4 / s ^ 2) * (u i * u j) * u k ^ 2 := by
        split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ k : Fin (n + 1), (if i = k then (if k = j then (1 : ℝ) else 0) else 0) =
          if i = j then 1 else 0 := by simp
      have h2 : ∑ k : Fin (n + 1), (if i = k then 2 / s * (u k * u j) else 0) =
          2 / s * (u i * u j) := by simp
      have h3 : ∑ k : Fin (n + 1), (if k = j then 2 / s * (u i * u k) else 0) =
          2 / s * (u i * u j) := by simp
      rw [h1, h2, h3]; ring
    rw [hsum]
    change (if i = j then (1 : ℝ) else 0) - 4 / s * (u i * u j) + 4 / s ^ 2 * (u i * u j) * s =
      if i = j then 1 else 0
    field_simp [hs]
    ring

/-- Every `householderMatrix v` belongs to `Matrix.orthogonalGroup (Fin (n + 1)) ℝ`. -/
theorem householderMatrix_mem_orthogonalGroup {n : ℕ} (v : Fin (n + 1) → ℝ) :
    householderMatrix v ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, householderMatrix_transpose, householderMatrix_mul_self]

/-- `householderMatrix v` sends `v` to `‖v‖ • e₀`. -/
theorem householderMatrix_mulVec_self {n : ℕ} (v : Fin (n + 1) → ℝ) :
    householderMatrix v *ᵥ v =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖ • Pi.single 0 1 := by
  rw [householderMatrix_def]
  dsimp only
  set r : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖
  set u : Fin (n + 1) → ℝ := v - r • Pi.single 0 1
  set s : ℝ := ∑ i : Fin (n + 1), u i ^ 2
  have hvsq : ∑ i : Fin (n + 1), v i ^ 2 = r ^ 2 := by
    simpa [r] using (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)).symm
  split_ifs with hs
  · rw [Matrix.one_mulVec]
    have hu0 : ∀ i : Fin (n + 1), u i = 0 := fun i ↦ by
      have hsq0 : u i ^ 2 = 0 :=
        le_antisymm ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)).trans
          hs.le) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    ext i
    have hi := hu0 i
    simp only [u, Pi.sub_apply, sub_eq_zero] at hi
    exact hi
  · have hdot : ∑ j : Fin (n + 1), u j * v j = s / 2 := by
      have hs_eq : s = 2 * (r ^ 2 - r * v 0) := by
        have hexp (j : Fin (n + 1)) :
            u j ^ 2 = v j ^ 2 - 2 * r * (if j = 0 then v 0 else 0) +
              (if j = 0 then r ^ 2 else 0) := by
          simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs with hj
          · subst hj; ring
          · ring
        simp only [s]
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hvsq]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hdot_eq : ∑ j : Fin (n + 1), u j * v j = r ^ 2 - r * v 0 := by
        have hexp (j : Fin (n + 1)) :
            u j * v j = v j ^ 2 - (if j = 0 then r * v 0 else 0) := by
          simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs with hj
          · subst hj; ring
          · ring
        simp_rw [hexp, Finset.sum_sub_distrib]
        rw [hvsq]
        simp
      rw [hdot_eq, hs_eq]; ring
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    have hsplit : ∑ j : Fin (n + 1),
        ((if i = j then (1 : ℝ) else 0) - 2 / s * (u i * u j)) * v j =
        v i - (2 / s) * u i * ∑ j : Fin (n + 1), u j * v j := by
      have hexp (j : Fin (n + 1)) :
          ((if i = j then (1 : ℝ) else 0) - 2 / s * (u i * u j)) * v j =
          (if i = j then v j else 0) - (2 / s * u i) * (u j * v j) := by
        split_ifs <;> ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [hsplit, hdot]
    have hcancel : 2 / s * u i * (s / 2) = u i := by field_simp [hs]
    rw [hcancel]
    simp [u]

/-- `householderMatrix` is measurable. -/
@[fun_prop]
theorem measurable_householderMatrix (n : ℕ) :
    Measurable (householderMatrix (n := n)) := by
  let r : (Fin (n + 1) → ℝ) → ℝ := fun v ↦
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖
  let u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun v ↦ v - r v • Pi.single 0 1
  let s : (Fin (n + 1) → ℝ) → ℝ := fun v ↦ ∑ i : Fin (n + 1), (u v i) ^ 2
  have hr : Measurable r := continuous_norm.measurable.comp (PiLp.continuous_toLp 2 _).measurable
  have hu : Measurable u := Measurable.of_eval fun i ↦ by
    change Measurable (fun v : Fin (n + 1) → ℝ ↦
      v i - r v * ((Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) i))
    fun_prop
  have hs : Measurable s :=
    Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hu).pow_const 2
  have hmat : Measurable (fun v : Fin (n + 1) → ℝ ↦
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
        (2 / s v) • Matrix.vecMulVec (u v) (u v)) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hui : Measurable (fun v ↦ u v i) := (measurable_pi_apply i).comp hu
    have huj : Measurable (fun v ↦ u v j) := (measurable_pi_apply j).comp hu
    fun_prop
  exact Measurable.ite (measurableSet_eq_fun hs measurable_const) measurable_const hmat

/-! ### Dumitriu--Edelman Householder tridiagonalization (`β = 1`) -/

private lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α] {m : ℕ}
    {f g : α → Matrix (Fin m) (Fin m) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x * g x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      (((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg)))

private lemma measurable_matrix_transpose {α : Type*} [MeasurableSpace α] {m : ℕ}
    {f : α → Matrix (Fin m) (Fin m) ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ (f x)ᵀ) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hf)

private def blockSymm {n : ℕ} (a0 : ℝ) (v : Fin (n + 1) → ℝ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases a0 v j) (fun i' ↦ Fin.cases (v i') (fun j' ↦ M i' j') j) i

private def blockDiag1 {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ Q i' j') j) i

private lemma blockSymm_decomp {n : ℕ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hA : Aᵀ = A) :
    blockSymm (A 0 0) (fun i ↦ A i.succ 0) (Matrix.of fun i j ↦ A i.succ j.succ) = A := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rfl
  · simp only [blockSymm, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA 0) j'.succ
  · simp [blockSymm]
  · simp [blockSymm]

private lemma blockDiag1_transpose {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (blockDiag1 Q)ᵀ = blockDiag1 Qᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiag1]

private lemma blockDiag1_mul {n : ℕ} (P Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    blockDiag1 P * blockDiag1 Q = blockDiag1 (P * Q) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiag1, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma blockDiag1_one (n : ℕ) :
    blockDiag1 (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiag1, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

private lemma blockDiag1_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    blockDiag1 Q ∈ Matrix.orthogonalGroup (Fin (n + 2)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hQ ⊢
  rw [blockDiag1_transpose, blockDiag1_mul, hQ, blockDiag1_one]

private lemma blockDiag1_conj_blockSymm {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a0 : ℝ) (v : Fin (n + 1) → ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    blockDiag1 Q * blockSymm a0 v M * (blockDiag1 Q)ᵀ =
      blockSymm a0 (Q *ᵥ v) (Q * M * Qᵀ) := by
  ext i j
  rw [blockDiag1_transpose]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [blockDiag1, blockSymm, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [blockDiag1, blockSymm, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mulVec, dotProduct,
      mul_comm]
  · simp [blockDiag1, blockSymm, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mulVec, dotProduct]
  · simp only [blockDiag1, blockSymm, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add]

private lemma blockSymm_symmTridiag {n : ℕ} (a0 b0 : ℝ)
    (a' : Fin (n + 1) → ℝ) (b' : Fin n → ℝ) :
    blockSymm a0 (b0 • Pi.single 0 1) (symmTridiag a' b') =
      symmTridiag (Fin.cons a0 a') (Fin.cons b0 b') := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [blockSymm, symmTridiag_apply_self]
  · refine Fin.cases ?_ (fun j'' ↦ ?_) j'
    · simp only [blockSymm, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one]
      have h01 : (0 : Fin (n + 2)).val + 1 = (Fin.succ (0 : Fin (n + 1))).val := by simp
      rw [symmTridiag_apply_succ_right _ _ h01]
      rfl
    · simp only [blockSymm, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.smul_apply,
        Pi.single_eq_of_ne (Fin.succ_ne_zero j''), smul_eq_mul, mul_zero]
      rw [symmTridiag_apply_of_ne] <;> simp [Fin.ext_iff]
  · refine Fin.cases ?_ (fun i'' ↦ ?_) i'
    · simp only [blockSymm, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one]
      have h01 : (0 : Fin (n + 2)).val + 1 = (Fin.succ (0 : Fin (n + 1))).val := by simp
      rw [symmTridiag_apply_succ_left _ _ h01]
      rfl
    · simp only [blockSymm, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.smul_apply,
        Pi.single_eq_of_ne (Fin.succ_ne_zero i''), smul_eq_mul, mul_zero]
      rw [symmTridiag_apply_of_ne] <;> simp [Fin.ext_iff]
  · simp only [blockSymm, Matrix.of_apply, Fin.cases_succ]
    by_cases h0 : i' = j'
    · subst h0; simp [symmTridiag_apply_self]
    · by_cases h1 : i'.val + 1 = j'.val
      · rw [symmTridiag_apply_succ_right a' b' h1,
          symmTridiag_apply_succ_right (Fin.cons a0 a') (Fin.cons b0 b') (by simp [h1])]
        have hidx : (⟨i'.succ.val, by simp [Fin.val_succ]; omega⟩ : Fin (n + 1)) =
            Fin.succ ⟨i'.val, by omega⟩ := Fin.ext rfl
        rw [hidx, Fin.cons_succ]
      · by_cases h2 : j'.val + 1 = i'.val
        · rw [symmTridiag_apply_succ_left a' b' h2,
            symmTridiag_apply_succ_left (Fin.cons a0 a') (Fin.cons b0 b') (by simp [h2])]
          have hidx : (⟨j'.succ.val, by simp [Fin.val_succ]; omega⟩ : Fin (n + 1)) =
              Fin.succ ⟨j'.val, by omega⟩ := Fin.ext rfl
          rw [hidx, Fin.cons_succ]
        · rw [symmTridiag_apply_of_ne a' b' h0 h1 h2,
            symmTridiag_apply_of_ne (Fin.cons a0 a') (Fin.cons b0 b')
              (fun h ↦ h0 (Fin.succ_injective _ h)) (by simp [h1]) (by simp [h2])]

private def householderTridiag :
    (N : ℕ) → Matrix (Fin N) (Fin N) ℝ →
      Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ) × (Fin (N - 1) → ℝ)
  | 0, _ => (1, Fin.elim0, Fin.elim0)
  | 1, A => (1, fun _ ↦ A 0 0, Fin.elim0)
  | n + 2, A =>
      let v : Fin (n + 1) → ℝ := fun i ↦ A i.succ 0
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦ A i.succ j.succ
      let Q1 := householderMatrix v
      let M1 := Q1 * M * Q1ᵀ
      let recRes := householderTridiag (n + 1) M1
      let Q2 := recRes.1
      let a' := recRes.2.1
      let b' := recRes.2.2
      (blockDiag1 (Q2 * Q1),
        Fin.cons (A 0 0) a',
        Fin.cons ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖ b')

private lemma householderTridiag_orth (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (householderTridiag N A).1 ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  induction N with
  | zero => exact one_mem _
  | succ m ih =>
    cases m with
    | zero => exact one_mem _
    | succ n =>
      dsimp only [householderTridiag]
      exact blockDiag1_mem_orthogonalGroup
        (mul_mem (ih _) (householderMatrix_mem_orthogonalGroup _))

private lemma householderTridiag_mulVec_single_zero (n : ℕ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (householderTridiag (n + 1) A).1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  cases n with
  | zero =>
    ext i; rw [Fin.eq_zero i]; simp [householderTridiag]
  | succ k =>
    ext i
    dsimp only [householderTridiag]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
      simp [blockDiag1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma householderTridiag_conj (N : ℕ) {A : Matrix (Fin N) (Fin N) ℝ} (hA : Aᵀ = A) :
    (householderTridiag N A).1 * A * (householderTridiag N A).1ᵀ =
      symmTridiag (householderTridiag N A).2.1 (householderTridiag N A).2.2 := by
  induction N with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    cases m with
    | zero =>
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [householderTridiag, symmTridiag_apply_self]
    | succ n =>
      dsimp only [householderTridiag]
      set v : Fin (n + 1) → ℝ := fun i ↦ A i.succ 0
      set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦ A i.succ j.succ
      set Q1 := householderMatrix v
      set M1 := Q1 * M * Q1ᵀ
      set recRes := householderTridiag (n + 1) M1
      have hM : Mᵀ = M := by
        ext i j; simp only [M, Matrix.transpose_apply, Matrix.of_apply]
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA i.succ) j.succ
      have hM1 : M1ᵀ = M1 := by
        simp only [M1, Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]
      have hrec := ih hM1
      have hstep1 : blockDiag1 Q1 * A * (blockDiag1 Q1)ᵀ =
          blockSymm (A 0 0)
            (‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖ • Pi.single 0 1) M1 := by
        conv_lhs => rw [← blockSymm_decomp hA]
        rw [blockDiag1_conj_blockSymm, householderMatrix_mulVec_self]
      have hQ2e0 : recRes.1 *ᵥ
          (‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖ • Pi.single 0 1) =
          ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖ • Pi.single 0 1 := by
        rw [Matrix.mulVec_smul, householderTridiag_mulVec_single_zero]
      calc blockDiag1 (recRes.1 * Q1) * A * (blockDiag1 (recRes.1 * Q1))ᵀ
          = blockDiag1 recRes.1 * (blockDiag1 Q1 * A * (blockDiag1 Q1)ᵀ) *
              (blockDiag1 recRes.1)ᵀ := by
            rw [← blockDiag1_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = blockDiag1 recRes.1 *
              blockSymm (A 0 0)
                (‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖ • Pi.single 0 1) M1 *
              (blockDiag1 recRes.1)ᵀ := by rw [hstep1]
        _ = blockSymm (A 0 0)
              (‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖ • Pi.single 0 1)
              (symmTridiag recRes.2.1 recRes.2.2) := by
            rw [blockDiag1_conj_blockSymm, hQ2e0, hrec]
        _ = symmTridiag (Fin.cons (A 0 0) recRes.2.1)
              (Fin.cons ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖ recRes.2.2) :=
            blockSymm_symmTridiag _ _ _ _

private lemma measurable_householderTridiag_snd (N : ℕ) :
    Measurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦ (householderTridiag N A).2) := by
  induction N with
  | zero => exact measurable_const
  | succ m ih =>
    cases m with
    | zero =>
      refine Measurable.prodMk (Measurable.of_eval fun _ ↦ ?_) measurable_const
      exact (measurable_pi_apply 0).comp (measurable_pi_apply 0)
    | succ n =>
      have hv : Measurable (fun A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ ↦
          fun i : Fin (n + 1) ↦ A i.succ 0) :=
        Measurable.of_eval fun i ↦ (measurable_pi_apply 0).comp (measurable_pi_apply i.succ)
      have hM : Measurable (fun A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ ↦
          Matrix.of fun i j : Fin (n + 1) ↦ A i.succ j.succ) :=
        Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
          (measurable_pi_apply j.succ).comp (measurable_pi_apply i.succ)
      have hQ1 : Measurable (fun A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ ↦
          householderMatrix (fun i : Fin (n + 1) ↦ A i.succ 0)) :=
        (measurable_householderMatrix n).comp hv
      have hM1 : Measurable (fun A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ ↦
          householderMatrix (fun i : Fin (n + 1) ↦ A i.succ 0) *
            (Matrix.of fun i j : Fin (n + 1) ↦ A i.succ j.succ) *
            (householderMatrix (fun i : Fin (n + 1) ↦ A i.succ 0))ᵀ) :=
        measurable_matrix_mul (measurable_matrix_mul hQ1 hM) (measurable_matrix_transpose hQ1)
      have hrec := ih.comp hM1
      have ha0 : Measurable (fun A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ ↦ A 0 0) :=
        (measurable_pi_apply 0).comp (measurable_pi_apply 0)
      have hb0 : Measurable (fun A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ ↦
          ‖(WithLp.toLp 2 (fun i : Fin (n + 1) ↦ A i.succ 0) :
            EuclideanSpace ℝ (Fin (n + 1)))‖) :=
        continuous_norm.measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp hv)
      refine Measurable.prodMk ?_ ?_
      · refine Measurable.of_eval fun i ↦ Fin.cases ?_ (fun i' ↦ ?_) i
        · exact ha0
        · exact (measurable_pi_apply i').comp (measurable_fst.comp hrec)
      · refine Measurable.of_eval fun i ↦ Fin.cases ?_ (fun i' ↦ ?_) i
        · exact hb0
        · exact (measurable_pi_apply i').comp (measurable_snd.comp hrec)

private lemma map_prod_of_const_fiber {X Y Z₁ Z₂ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {f : X → Z₁} {g : X × Y → Z₂} {ρ : Measure Z₂} [SFinite ρ]
    (hf : Measurable f) (hg : Measurable g)
    (hfib : ∀ x : X, ν.map (fun y ↦ g (x, y)) = ρ) :
    (μ.prod ν).map (fun p : X × Y ↦ (f p.1, g p)) = (μ.map f).prod ρ := by
  have hfg : Measurable (fun p : X × Y ↦ (f p.1, g p)) := (hf.comp measurable_fst).prodMk hg
  ext S hS
  rw [Measure.map_apply hfg hS, Measure.prod_apply (hfg hS), Measure.prod_apply hS,
    lintegral_map (measurable_measure_prodMk_left hS) hf]
  refine lintegral_congr fun x ↦ ?_
  have hS_x : MeasurableSet (Prod.mk (f x) ⁻¹' S) := measurable_prodMk_left hS
  have hgx : Measurable (fun y : Y ↦ g (x, y)) := hg.comp (measurable_const.prodMk measurable_id)
  rw [← hfib x, Measure.map_apply hgx hS_x]
  rfl

private lemma map_sumElim_prod_pi {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → Measure ℝ) (ν : β → Measure ℝ)
    [∀ a, SigmaFinite (μ a)] [∀ b, SigmaFinite (ν b)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map
        (fun p : (α → ℝ) × (β → ℝ) ↦ Sum.elim p.1 p.2) =
      Measure.pi (Sum.elim μ ν) := by
  have hsf : ∀ x : α ⊕ β, SigmaFinite (Sum.elim μ ν x) := fun x ↦ by
    cases x with
    | inl a => simpa using (‹∀ a, SigmaFinite (μ a)› a)
    | inr b => simpa using (‹∀ b, SigmaFinite (ν b)› b)
  have hm : Measurable (fun p : (α → ℝ) × (β → ℝ) ↦ Sum.elim p.1 p.2) :=
    Measurable.of_eval fun x ↦ by
      cases x with
      | inl a => exact (measurable_pi_apply a).comp measurable_fst
      | inr b => exact (measurable_pi_apply b).comp measurable_snd
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (α → ℝ) × (β → ℝ) ↦ Sum.elim p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun a ↦ s (Sum.inl a))) ×ˢ (Set.univ.pi (fun b ↦ s (Sum.inr b))) := by
    ext ⟨f, g⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
  rfl

private lemma map_sumArrow_pi {α β : Type*} [Fintype α] [Fintype β]
    (μ : α → Measure ℝ) (ν : β → Measure ℝ)
    [∀ a, SigmaFinite (μ a)] [∀ b, SigmaFinite (ν b)] :
    (Measure.pi (Sum.elim μ ν)).map
        (fun f : α ⊕ β → ℝ ↦ (f ∘ Sum.inl, f ∘ Sum.inr)) =
      (Measure.pi μ).prod (Measure.pi ν) := by
  have hm1 : Measurable (fun p : (α → ℝ) × (β → ℝ) ↦ Sum.elim p.1 p.2) :=
    Measurable.of_eval fun x ↦ by
      cases x with
      | inl a => exact (measurable_pi_apply a).comp measurable_fst
      | inr b => exact (measurable_pi_apply b).comp measurable_snd
  have hm2 : Measurable (fun f : α ⊕ β → ℝ ↦ (f ∘ Sum.inl, f ∘ Sum.inr)) :=
    (Measurable.of_eval fun a ↦ measurable_pi_apply (Sum.inl a)).prodMk
      (Measurable.of_eval fun b ↦ measurable_pi_apply (Sum.inr b))
  rw [← map_sumElim_prod_pi μ ν, Measure.map_map hm2 hm1]
  have hid : (fun f : α ⊕ β → ℝ ↦ (f ∘ Sum.inl, f ∘ Sum.inr)) ∘
      (fun p : (α → ℝ) × (β → ℝ) ↦ Sum.elim p.1 p.2) = id := by
    funext ⟨f, g⟩; rfl
  rw [hid, Measure.map_id]

private lemma map_block_coords_gaussianMatrixMeasure (n : ℕ) :
    (gaussianMatrixMeasure (n + 2)).map
        (fun g : Fin (n + 2) × Fin (n + 2) → ℝ ↦
          ((g (0, 0), fun i : Fin (n + 1) ↦ g (0, i.succ)),
            fun p : Fin (n + 1) × Fin (n + 1) ↦ g (p.1.succ, p.2.succ))) =
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1)).prod
        (gaussianMatrixMeasure (n + 1)) := by
  let ι := (Unit ⊕ Fin (n + 1)) ⊕ (Fin (n + 1) × Fin (n + 1))
  let emb : ι → Fin (n + 2) × Fin (n + 2) :=
    Sum.elim (Sum.elim (fun _ ↦ (0, 0)) (fun i ↦ (0, i.succ))) (fun p ↦ (p.1.succ, p.2.succ))
  have hemb : Function.Injective emb := by
    rintro ((⟨⟩ | i) | ⟨i, j⟩) ((⟨⟩ | i') | ⟨i', j'⟩) h <;>
      simp only [emb, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · rfl
    · exact (Fin.succ_ne_zero i' h.2.symm).elim
    · exact (Fin.succ_ne_zero i' h.1.symm).elim
    · exact (Fin.succ_ne_zero i h.2).elim
    · exact congrArg (Sum.inl ∘ Sum.inr) (Fin.succ_injective _ h.2)
    · exact (Fin.succ_ne_zero i' h.1.symm).elim
    · exact (Fin.succ_ne_zero i h.1).elim
    · exact (Fin.succ_ne_zero i h.1).elim
    · exact congrArg Sum.inr (Prod.ext (Fin.succ_injective _ h.1) (Fin.succ_injective _ h.2))
  have hpi : (gaussianMatrixMeasure (n + 2)).map (fun g k ↦ g (emb k)) =
      Measure.pi fun _ : ι ↦ gaussianReal 0 1 :=
    (((iIndepFun_eval_gaussianMatrixMeasure (n + 2)).precomp hemb).hasLaw_pi
      fun k ↦ hasLaw_eval_gaussianMatrixMeasure (n + 2) (emb k)).map_eq
  let split1 : (ι → ℝ) →
      (Unit ⊕ Fin (n + 1) → ℝ) × (Fin (n + 1) × Fin (n + 1) → ℝ) :=
    fun f ↦ (f ∘ Sum.inl, f ∘ Sum.inr)
  let split2 : (Unit ⊕ Fin (n + 1) → ℝ) → (Unit → ℝ) × (Fin (n + 1) → ℝ) :=
    fun f ↦ (f ∘ Sum.inl, f ∘ Sum.inr)
  let evalUnit : (Unit → ℝ) → ℝ := fun f ↦ f ()
  have hm_emb : Measurable
      (fun g : Fin (n + 2) × Fin (n + 2) → ℝ ↦ fun k : ι ↦ g (emb k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (emb k)
  have hm_s1 : Measurable split1 :=
    (Measurable.of_eval fun a ↦ measurable_pi_apply (Sum.inl a)).prodMk
      (Measurable.of_eval fun b ↦ measurable_pi_apply (Sum.inr b))
  have hm_s2 : Measurable split2 :=
    (Measurable.of_eval fun a ↦ measurable_pi_apply (Sum.inl a)).prodMk
      (Measurable.of_eval fun b ↦ measurable_pi_apply (Sum.inr b))
  have hm_u : Measurable evalUnit := measurable_pi_apply ()
  have hfun : (fun g : Fin (n + 2) × Fin (n + 2) → ℝ ↦
        ((g (0, 0), fun i : Fin (n + 1) ↦ g (0, i.succ)),
          fun p : Fin (n + 1) × Fin (n + 1) ↦ g (p.1.succ, p.2.succ))) =
      (Prod.map (Prod.map evalUnit id ∘ split2) id) ∘ split1 ∘ (fun g k ↦ g (emb k)) := rfl
  rw [hfun, ← Measure.map_map ((hm_u.prodMap measurable_id |>.comp hm_s2).prodMap measurable_id)
      (hm_s1.comp hm_emb),
    ← Measure.map_map hm_s1 hm_emb, hpi]
  have hpi_eq : (Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      Measure.pi (Sum.elim (fun _ : Unit ⊕ Fin (n + 1) ↦ gaussianReal 0 1)
        (fun _ : Fin (n + 1) × Fin (n + 1) ↦ gaussianReal 0 1)) := by
    congr 1; funext x; cases x <;> rfl
  rw [hpi_eq, map_sumArrow_pi, ← Measure.map_prod_map _ _
      (hm_u.prodMap measurable_id |>.comp hm_s2) measurable_id, Measure.map_id,
    ← Measure.map_map (hm_u.prodMap measurable_id) hm_s2]
  have hpi_eq2 : (Measure.pi fun _ : Unit ⊕ Fin (n + 1) ↦ gaussianReal 0 1) =
      Measure.pi (Sum.elim (fun _ : Unit ↦ gaussianReal 0 1)
        (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)) := by
    congr 1; funext x; cases x <;> rfl
  rw [hpi_eq2, map_sumArrow_pi, ← Measure.map_prod_map _ _ hm_u measurable_id, Measure.map_id]
  have hu : (Measure.pi fun _ : Unit ↦ gaussianReal 0 1).map evalUnit = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ()).map_eq
  rw [hu, gaussianMatrixMeasure_def]

private lemma map_cons_pi {n : ℕ} {μ0 : Measure ℝ} {μ' : Fin n → Measure ℝ}
    [SigmaFinite μ0] [∀ i, SigmaFinite (μ' i)] :
    (μ0.prod (Measure.pi μ')).map (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons p.1 p.2) =
      Measure.pi (Fin.cons (α := fun _ ↦ Measure ℝ) μ0 μ') := by
  have hsf : ∀ i : Fin (n + 1), SigmaFinite (Fin.cons (α := fun _ ↦ Measure ℝ) μ0 μ' i) :=
    fun i ↦ Fin.cases (by simpa using ‹SigmaFinite μ0›)
      (fun j ↦ by simpa using ‹∀ i, SigmaFinite (μ' i)› j) i
  have hmp := (measurePreserving_piFinSuccAbove
    (Fin.cons (α := fun _ ↦ Measure ℝ) μ0 μ') 0).symm
  have hfun : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm =
      fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 := by
    ext p i
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]
  rw [← hfun]
  simpa using hmp.map_eq

private lemma pi_fin_zero_eq_dirac (μ : Fin 0 → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    Measure.pi μ = Measure.dirac Fin.elim0 := by
  ext s hs
  by_cases hmem : Fin.elim0 ∈ s
  · have hs' : s = Set.univ := by
      ext f; simp only [mem_univ, iff_true]
      rwa [show f = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
    rw [hs', measure_univ, measure_univ]
  · have hs' : s = ∅ := by
      ext f; simp only [mem_empty_iff_false, iff_false]
      rwa [show f = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
    rw [hs', measure_empty, measure_empty]

private def step1NormDiv (n : ℕ) (w : Fin (n + 1) → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (fun i : Fin (n + 1) ↦ w i / Real.sqrt 2) :
    EuclideanSpace ℝ (Fin (n + 1)))‖

private def step1ConjM (n : ℕ)
    (p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (n + 1) × Fin (n + 1) → ℝ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let Q1 := householderMatrix (fun i : Fin (n + 1) ↦ p.1.2 i / Real.sqrt 2)
  Q1 * goeRealMatrix (n + 1) p.2 * Q1ᵀ

private lemma measurable_step1NormDiv (n : ℕ) : Measurable (step1NormDiv n) :=
  continuous_norm.measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun i ↦ (measurable_pi_apply i).div_const _))

private lemma measurable_step1ConjM (n : ℕ) : Measurable (step1ConjM n) := by
  have hv : Measurable
      (fun p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (n + 1) × Fin (n + 1) → ℝ) ↦
        fun i : Fin (n + 1) ↦ p.1.2 i / Real.sqrt 2) :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).div_const _
  have hQ1 := (measurable_householderMatrix n).comp hv
  have hgoe : Measurable
      (fun p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (n + 1) × Fin (n + 1) → ℝ) ↦
        goeRealMatrix (n + 1) p.2) :=
    (measurable_goeRealMatrix (n + 1)).comp measurable_snd
  exact measurable_matrix_mul (measurable_matrix_mul hQ1 hgoe) (measurable_matrix_transpose hQ1)

private lemma map_step1_succ_succ (n : ℕ) :
    (((gaussianReal 0 1).prod (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1)).prod
      (gaussianMatrixMeasure (n + 1))).map
        (fun p ↦ (Prod.map id (step1NormDiv n) p.1, step1ConjM n p)) =
    ((gaussianReal 0 1).prod (chiMeasure ((n + 1 : ℕ) : ℝ) ((Real.sqrt 2)⁻¹))).prod
      ((gaussianMatrixMeasure (n + 1)).map (goeRealMatrix (n + 1))) := by
  have hprob_goe : IsProbabilityMeasure
      ((gaussianMatrixMeasure (n + 1)).map (goeRealMatrix (n + 1))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_goeRealMatrix (n + 1)).aemeasurable).mpr inferInstance
  have hnorm_law :
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1).map (step1NormDiv n) =
        chiMeasure ((n + 1 : ℕ) : ℝ) ((Real.sqrt 2)⁻¹) := by
    have hs : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
    have heq : step1NormDiv n =
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (Real.sqrt 2)⁻¹ * ‖x‖) ∘
          (WithLp.toLp 2) := by
      funext w
      simp only [Function.comp_apply, step1NormDiv]
      have hsmul : (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ w i / Real.sqrt 2) :
          EuclideanSpace ℝ (Fin (n + 1))) = (Real.sqrt 2)⁻¹ • WithLp.toLp 2 w := by
        ext i; simp [div_eq_inv_mul]
      rw [hsmul, norm_smul, Real.norm_of_nonneg hs.le]
    have hm_sc : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (Real.sqrt 2)⁻¹ * ‖x‖) :=
      (continuous_const.mul continuous_norm).measurable
    rw [heq, ← Measure.map_map hm_sc (PiLp.continuous_toLp 2 _).measurable,
      map_pi_eq_stdGaussian, stdGaussian_map_const_mul_norm _ hs, finrank_euclideanSpace_fin]
  have hf_map :
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1)).map
        (Prod.map id (step1NormDiv n)) =
        (gaussianReal 0 1).prod (chiMeasure ((n + 1 : ℕ) : ℝ) ((Real.sqrt 2)⁻¹)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_step1NormDiv n), Measure.map_id,
      hnorm_law]
  rw [← hf_map]
  exact map_prod_of_const_fiber (measurable_id.prodMap (measurable_step1NormDiv n))
    (measurable_step1ConjM n)
    fun x ↦ map_conj_goeRealMatrix (n + 1)
      (Q := householderMatrix (fun i : Fin (n + 1) ↦ x.2 i / Real.sqrt 2))
      (householderMatrix_mem_orthogonalGroup _)

private lemma map_prodProdProdComm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (ν₁ : Measure γ) (ν₂ : Measure δ)
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
        (fun r : (α × β) × (γ × δ) ↦ ((r.1.1, r.2.1), (r.1.2, r.2.2))) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  have h1 := measurePreserving_prodAssoc μ₁ μ₂ (ν₁.prod ν₂)
  have h2 := (MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc μ₂ ν₁ ν₂).symm
  have h3 := (MeasurePreserving.id μ₁).prod
    ((Measure.measurePreserving_swap (μ := μ₂) (ν := ν₁)).prod (MeasurePreserving.id ν₂))
  have h4 := (MeasurePreserving.id μ₁).prod (measurePreserving_prodAssoc ν₁ μ₂ ν₂)
  have h5 := (measurePreserving_prodAssoc μ₁ ν₁ (μ₂.prod ν₂)).symm
  have hall := (((h5.comp h4).comp h3).comp h2).comp h1
  convert hall.map_eq using 2
  funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rfl

private lemma map_cons_dumitriuEdelman (n : ℕ) :
    let μa0 : Measure ℝ := gaussianReal 0 1
    let μb0 : Measure ℝ := chiMeasure ((n + 1 : ℕ) : ℝ) ((Real.sqrt 2)⁻¹)
    ((μa0.prod μb0).prod (goeDumitriuMeasure (n + 1))).map
        (fun r : (ℝ × ℝ) × ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) ↦
          (Fin.cons (α := fun _ ↦ ℝ) r.1.1 r.2.1,
           Fin.cons (α := fun _ ↦ ℝ) r.1.2 r.2.2)) =
      goeDumitriuMeasure (n + 2) := by
  intro μa0 μb0
  have hchi_prob : IsProbabilityMeasure μb0 :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _)
      (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
  let μa' : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1
  let μb' : Measure (Fin n → ℝ) :=
    Measure.pi fun i : Fin n ↦ chiMeasure ((n - i.val : ℕ) : ℝ) ((Real.sqrt 2)⁻¹)
  have hchi' : ∀ i : Fin n,
      IsProbabilityMeasure (chiMeasure ((n - i.val : ℕ) : ℝ) ((Real.sqrt 2)⁻¹)) :=
    fun i ↦ isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _)
      (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
  have hm1 : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
      Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
    Measurable.of_eval fun i ↦ Fin.cases (by exact measurable_fst)
      (fun i' ↦ by exact (measurable_pi_apply i').comp measurable_snd) i
  have hm2 : Measurable (fun q : ℝ × (Fin n → ℝ) ↦
      Fin.cons (α := fun _ ↦ ℝ) q.1 q.2) :=
    Measurable.of_eval fun i ↦ Fin.cases (by exact measurable_fst)
      (fun i' ↦ by exact (measurable_pi_apply i').comp measurable_snd) i
  have hmeas_swap : Measurable
      (fun r : (ℝ × ℝ) × ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) ↦
        ((r.1.1, r.2.1), (r.1.2, r.2.2))) :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hcons_eq :
      (fun r : (ℝ × ℝ) × ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) ↦
        (Fin.cons (α := fun _ ↦ ℝ) r.1.1 r.2.1,
         Fin.cons (α := fun _ ↦ ℝ) r.1.2 r.2.2)) =
      (Prod.map (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)
        (fun q : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) q.1 q.2)) ∘
      (fun r : (ℝ × ℝ) × ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) ↦
        ((r.1.1, r.2.1), (r.1.2, r.2.2))) := rfl
  rw [goeDumitriuMeasure_def (n + 1), goeDumitriuMeasure_def (n + 2)]
  change ((μa0.prod μb0).prod (μa'.prod μb')).map
      (fun r : (ℝ × ℝ) × ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) ↦
        (Fin.cons (α := fun _ ↦ ℝ) r.1.1 r.2.1,
         Fin.cons (α := fun _ ↦ ℝ) r.1.2 r.2.2)) = _
  rw [hcons_eq, ← Measure.map_map (hm1.prodMap hm2) hmeas_swap,
    map_prodProdProdComm μa0 μb0 μa' μb', ← Measure.map_prod_map _ _ hm1 hm2]
  have hcons_a : (μa0.prod μa').map
        (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) =
      Measure.pi fun _ : Fin (n + 2) ↦ gaussianReal 0 1 := by
    rw [map_cons_pi]
    congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  have hcons_b : (μb0.prod μb').map
        (fun q : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) q.1 q.2) =
      Measure.pi fun i : Fin (n + 1) ↦
        chiMeasure ((n + 1 - i.val : ℕ) : ℝ) ((Real.sqrt 2)⁻¹) := by
    rw [map_cons_pi]
    congr 1; funext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp [μb0]
    · simp [Nat.succ_sub_succ]
  rw [hcons_a, hcons_b]
  rfl

private lemma map_householderTridiag_snd_succ_succ (n : ℕ)
    (ih : (gaussianMatrixMeasure (n + 1)).map
        (fun g ↦ (householderTridiag (n + 1) (goeRealMatrix (n + 1) g)).2) =
      goeDumitriuMeasure (n + 1)) :
    (gaussianMatrixMeasure (n + 2)).map
        (fun g ↦ (householderTridiag (n + 2) (goeRealMatrix (n + 2) g)).2) =
      goeDumitriuMeasure (n + 2) := by
  let P1 := (ℝ × (Fin (n + 1) → ℝ)) × (Fin (n + 1) × Fin (n + 1) → ℝ)
  let extract : (Fin (n + 2) × Fin (n + 2) → ℝ) → P1 :=
    fun g ↦ ((g (0, 0), fun i : Fin (n + 1) ↦ g (0, i.succ)),
      fun p : Fin (n + 1) × Fin (n + 1) ↦ g (p.1.succ, p.2.succ))
  let step1 : P1 → (ℝ × ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun p ↦ (Prod.map id (step1NormDiv n) p.1, step1ConjM n p)
  let consAB : (ℝ × ℝ) × ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) →
      (Fin (n + 2) → ℝ) × (Fin (n + 1) → ℝ) :=
    fun r ↦ (Fin.cons (α := fun _ ↦ ℝ) r.1.1 r.2.1,
      Fin.cons (α := fun _ ↦ ℝ) r.1.2 r.2.2)
  let step2 : (ℝ × ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →
      (Fin (n + 2) → ℝ) × (Fin (n + 1) → ℝ) :=
    consAB ∘ Prod.map id (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦
      (householderTridiag (n + 1) M).2)
  have hcomp : (fun g : Fin (n + 2) × Fin (n + 2) → ℝ ↦
        (householderTridiag (n + 2) (goeRealMatrix (n + 2) g)).2) =
      step2 ∘ step1 ∘ extract := by
    funext g
    simp only [Function.comp_apply, step2, consAB, Prod.map_apply, id_eq, step1, step1NormDiv,
      step1ConjM, extract, householderTridiag]
    have hv_eq : (fun i : Fin (n + 1) ↦ goeRealMatrix (n + 2) g i.succ 0) =
        fun i : Fin (n + 1) ↦ g (0, i.succ) / Real.sqrt 2 := by
      funext i; exact goeRealMatrix_apply_of_gt g (Fin.succ_pos i)
    have hM_eq : (Matrix.of fun i j : Fin (n + 1) ↦ goeRealMatrix (n + 2) g i.succ j.succ) =
        goeRealMatrix (n + 1) (fun p ↦ g (p.1.succ, p.2.succ)) := by
      ext i j
      simp only [Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [goeRealMatrix_apply_of_lt _ (Fin.succ_lt_succ_iff.mpr hij),
          goeRealMatrix_apply_of_lt _ hij]
      · rw [goeRealMatrix_apply_self, goeRealMatrix_apply_self]
      · rw [goeRealMatrix_apply_of_gt _ (Fin.succ_lt_succ_iff.mpr hji),
          goeRealMatrix_apply_of_gt _ hji]
    rw [goeRealMatrix_apply_self, hv_eq, hM_eq]
  have hmeas_ext : Measurable extract :=
    ((measurable_pi_apply (0, 0)).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply (0, i.succ))).prodMk
      (Measurable.of_eval fun p ↦ measurable_pi_apply (p.1.succ, p.2.succ))
  have hmeas_step1 : Measurable step1 :=
    ((measurable_id.prodMap (measurable_step1NormDiv n)).comp measurable_fst).prodMk
      (measurable_step1ConjM n)
  have hmeas_cons : Measurable consAB := by
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.of_eval fun i ↦ Fin.cases ?_ (fun i' ↦ ?_) i
      · exact measurable_fst.comp measurable_fst
      · exact (measurable_pi_apply i').comp (measurable_fst.comp measurable_snd)
    · refine Measurable.of_eval fun i ↦ Fin.cases ?_ (fun i' ↦ ?_) i
      · exact measurable_snd.comp measurable_fst
      · exact (measurable_pi_apply i').comp (measurable_snd.comp measurable_snd)
  have hmeas_step2 : Measurable step2 :=
    hmeas_cons.comp (measurable_id.prodMap (measurable_householderTridiag_snd (n + 1)))
  have hprob_goe : IsProbabilityMeasure
      ((gaussianMatrixMeasure (n + 1)).map (goeRealMatrix (n + 1))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_goeRealMatrix (n + 1)).aemeasurable).mpr inferInstance
  have hchi_prob : IsProbabilityMeasure
      (chiMeasure ((n + 1 : ℕ) : ℝ) ((Real.sqrt 2)⁻¹)) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _)
      (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
  have hrec_map :
      ((gaussianMatrixMeasure (n + 1)).map (goeRealMatrix (n + 1))).map
        (fun M ↦ (householderTridiag (n + 1) M).2) = goeDumitriuMeasure (n + 1) := by
    rw [Measure.map_map (measurable_householderTridiag_snd (n + 1))
      (measurable_goeRealMatrix (n + 1))]
    exact ih
  rw [hcomp, ← Measure.map_map hmeas_step2 (hmeas_step1.comp hmeas_ext),
    ← Measure.map_map hmeas_step1 hmeas_ext, map_block_coords_gaussianMatrixMeasure,
    map_step1_succ_succ n]
  dsimp only [step2]
  rw [← Measure.map_map hmeas_cons
      (measurable_id.prodMap (measurable_householderTridiag_snd (n + 1))),
    ← Measure.map_prod_map _ _ measurable_id (measurable_householderTridiag_snd (n + 1)),
    Measure.map_id, hrec_map]
  exact map_cons_dumitriuEdelman n

private lemma map_householderTridiag_snd_goeRealMatrix (N : ℕ) :
    (gaussianMatrixMeasure N).map (fun g ↦ (householderTridiag N (goeRealMatrix N g)).2) =
      goeDumitriuMeasure N := by
  induction N with
  | zero =>
    have hm0 : Measurable (fun g : Fin 0 × Fin 0 → ℝ ↦
        (householderTridiag 0 (goeRealMatrix 0 g)).2) :=
      (measurable_householderTridiag_snd 0).comp (measurable_goeRealMatrix 0)
    ext s hs
    by_cases hmem : (Fin.elim0, Fin.elim0) ∈ s
    · have hs' : s = Set.univ := by
        ext ⟨f, h⟩; simp only [mem_univ, iff_true]
        rwa [show (f, h) = (Fin.elim0, Fin.elim0) from
          Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)]
      rw [hs', Measure.map_apply hm0 MeasurableSet.univ, preimage_univ,
        measure_univ, measure_univ]
    · have hs' : s = ∅ := by
        ext ⟨f, h⟩; simp only [mem_empty_iff_false, iff_false]
        rwa [show (f, h) = (Fin.elim0, Fin.elim0) from
          Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)]
      rw [hs', measure_empty, measure_empty]
  | succ m ih =>
    cases m with
    | zero =>
      have hfun : (fun g : Fin 1 × Fin 1 → ℝ ↦
            (householderTridiag 1 (goeRealMatrix 1 g)).2) =
          (fun x : ℝ ↦ ((fun _ : Fin 1 ↦ x), (Fin.elim0 : Fin 0 → ℝ))) ∘
            (fun g ↦ g (0, 0)) := by
        funext g; simp [householderTridiag]
      have hlaw0 := (hasLaw_eval_gaussianMatrixMeasure 1 (0, 0)).map_eq
      have hm_const1 : Measurable
          (fun x : ℝ ↦ ((fun _ : Fin 1 ↦ x), (Fin.elim0 : Fin 0 → ℝ))) :=
        (Measurable.of_eval fun _ ↦ measurable_id).prodMk measurable_const
      rw [hfun, ← Measure.map_map hm_const1 (measurable_pi_apply (0, 0)), hlaw0,
        goeDumitriuMeasure_def]
      have hprob0 : ∀ i : Fin 0, IsProbabilityMeasure ((Fin.elim0 : Fin 0 → Measure ℝ) i) :=
        fun i ↦ Fin.elim0 i
      have hpi1 : (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) =
          (gaussianReal 0 1).map (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) := by
        have h := map_cons_pi (n := 0) (μ0 := gaussianReal 0 1) (μ' := Fin.elim0)
        have hdir : Measure.pi (Fin.elim0 : Fin 0 → Measure ℝ) = Measure.dirac Fin.elim0 :=
          pi_fin_zero_eq_dirac _
        have hm_c : Measurable (fun p : ℝ × (Fin 0 → ℝ) ↦
            Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
          Measurable.of_eval fun i ↦ Fin.cases (by exact measurable_fst)
            (fun i' ↦ Fin.elim0 i') i
        have hm_p : Measurable (fun x : ℝ ↦ (x, (Fin.elim0 : Fin 0 → ℝ))) :=
          measurable_id.prodMk measurable_const
        rw [hdir, Measure.prod_dirac, Measure.map_map hm_c hm_p] at h
        have heq1 : Fin.cons (α := fun _ ↦ Measure ℝ) (gaussianReal 0 1) Fin.elim0 =
            fun _ : Fin 1 ↦ gaussianReal 0 1 := by
          funext i; rw [Fin.eq_zero i]; rfl
        rw [heq1] at h
        rw [← h]
        congr 1; funext x; funext i; rw [Fin.eq_zero i]; rfl
      have hchi0 : ∀ i : Fin 0,
          IsProbabilityMeasure (chiMeasure ((0 - i.val : ℕ) : ℝ) (Real.sqrt 2)⁻¹) :=
        fun i ↦ Fin.elim0 i
      have hdir0 : (Measure.pi fun i : Fin 0 ↦
            chiMeasure ((0 - i.val : ℕ) : ℝ) (Real.sqrt 2)⁻¹) = Measure.dirac Fin.elim0 :=
        pi_fin_zero_eq_dirac _
      have hm_p1 : Measurable (fun f : Fin 1 → ℝ ↦ (f, (Fin.elim0 : Fin 0 → ℝ))) :=
        measurable_id.prodMk measurable_const
      have hm_c1 : Measurable (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) :=
        Measurable.of_eval fun _ ↦ measurable_id
      rw [hpi1, hdir0, Measure.prod_dirac, Measure.map_map hm_p1 hm_c1]
      rfl
    | succ n => exact map_householderTridiag_snd_succ_succ n ih

private lemma continuous_symmTridiag (N : ℕ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦ symmTridiag p.1 p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases h0 : i = j
  · subst h0; simp_rw [symmTridiag_apply_self]; fun_prop
  · by_cases h1 : i.val + 1 = j.val
    · simp_rw [symmTridiag_apply_succ_right _ _ h1]; fun_prop
    · by_cases h2 : j.val + 1 = i.val
      · simp_rw [symmTridiag_apply_succ_left _ _ h2]; fun_prop
      · simp_rw [symmTridiag_apply_of_ne _ _ h0 h1 h2]; exact continuous_const

private lemma measurable_eigenvalues₀_symmTridiag (N : ℕ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦
      (isHermitian_symmTridiag p.1 p.2).eigenvalues₀) :=
  ((Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℝ)).comp
    ((continuous_symmTridiag N).subtype_mk fun p ↦ isHermitian_symmTridiag p.1 p.2)).measurable

/-- **Dumitriu--Edelman tridiagonalization (`β = 1`).** The ordered eigenvalues `eigenvalues₀` of
`goeRealMatrix N` under `gaussianMatrixMeasure N` have the exact same distribution as the ordered
eigenvalues of `symmTridiag a b` under `goeDumitriuMeasure N`. -/
theorem law_eigenvalues₀_goeRealMatrix_eq_symmTridiag (N : ℕ) :
    (gaussianMatrixMeasure N).map (fun g ↦ (isHermitian_goeRealMatrix N g).eigenvalues₀) =
      (goeDumitriuMeasure N).map
        (fun p ↦ (isHermitian_symmTridiag p.1 p.2).eigenvalues₀) := by
  have hm : Measurable (fun g : Fin N × Fin N → ℝ ↦
      (householderTridiag N (goeRealMatrix N g)).2) :=
    (measurable_householderTridiag_snd N).comp (measurable_goeRealMatrix N)
  have hcomp : (fun g ↦ (isHermitian_goeRealMatrix N g).eigenvalues₀) =
      (fun p : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦
          (isHermitian_symmTridiag p.1 p.2).eigenvalues₀) ∘
        (fun g ↦ (householderTridiag N (goeRealMatrix N g)).2) := by
    funext g
    simp only [Function.comp_apply]
    have hconj := householderTridiag_conj N (goeRealMatrix_transpose N g)
    have horth := householderTridiag_orth N (goeRealMatrix N g)
    have h1 := eigenvalues₀_conj_orthogonal (isHermitian_goeRealMatrix N g) horth
    have h2 : (isHermitian_conj_orthogonal (Q := (householderTridiag N (goeRealMatrix N g)).1)
          (isHermitian_goeRealMatrix N g)).eigenvalues₀ =
        (isHermitian_symmTridiag (householderTridiag N (goeRealMatrix N g)).2.1
          (householderTridiag N (goeRealMatrix N g)).2.2).eigenvalues₀ := by
      rw [← List.ofFn_inj,
        ← (isHermitian_conj_orthogonal (Q := (householderTridiag N (goeRealMatrix N g)).1)
            (isHermitian_goeRealMatrix N g)).sort_roots_charpoly_eq_eigenvalues₀,
        ← (isHermitian_symmTridiag (householderTridiag N (goeRealMatrix N g)).2.1
            (householderTridiag N (goeRealMatrix N g)).2.2).sort_roots_charpoly_eq_eigenvalues₀,
        hconj]
    exact h1.symm.trans h2
  rw [hcomp, ← Measure.map_map (measurable_eigenvalues₀_symmTridiag N) hm,
    map_householderTridiag_snd_goeRealMatrix N]

end ProbabilityTheory
