module

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Real Matrix Spectral Radius, Spectral Projector Splitting, and Lyapunov Quadratic Norms

Spectral-radius characterizations, real primary invariant-subspace projector decompositions, and
Stein positive-definite weighted quadratic norms for finite real square matrices `Matrix n n ℝ`
(following A. M. Ostrowski, *Solution of Equations and Systems of Equations*, 2nd ed., Academic
Press, 1966, and W. C. Rheinboldt, *Methods for Solving Systems of Nonlinear Equations*, 2nd ed.,
SIAM, 1998):

1. **Real matrix spectral radius (`namespace Matrix`)**: complex finiteness, complex-spectrum
   bounds, scalar homogeneity, unit normalization, Schur-stability equivalence, peripheral
   eigenvalue attainment, and Euclidean (`ℓ²`) operator-norm identity for symmetric matrices.
2. **Real peripheral / interior spectral projector splitting (`namespace Matrix`)**: Bézout
   polynomial construction of commuting real idempotent projectors `πEq + πLt = 1` separating
   `{|μ| = ρ(J)}` from `{|μ| < ρ(J)}` whenever `0 < J.realSpectralRadius`, with reduced inverse `M`
   on `πEq` (`Matrix.exists_realSpectralProjectors`, `Matrix.exists_realSpectralRadius_splitting`).
3. **Stein Lyapunov weighted norms (`namespace Matrix`)**: Euclidean norm equivalence and Stein
   contraction/expansion bounds for `Matrix.weightedNorm`.
4. **Non-symmetric `Fin 2` benchmark**: upper-triangular `2 × 2` `example` witness with
   `¬ A.IsSymm`, `A.realSpectralRadius = 1 / 2 < 1 < ‖A‖`, `A.IsSchurStable`, `πEq ≠ 0`, `πLt ≠ 0`.

## Main declarations

- `Matrix.spectralRadius_map_ofReal_ne_top`, `Matrix.norm_le_realSpectralRadius_of_mem_spectrum`,
  `Matrix.realSpectralRadius_le_of_forall_mem_spectrum`, `Matrix.realSpectralRadius_smul`,
  `Matrix.realSpectralRadius_one`, `Matrix.isSchurStable_iff_realSpectralRadius_lt_one`,
  `Matrix.exists_mem_spectrum_norm_eq_realSpectralRadius`,
  `Matrix.IsSymm.realSpectralRadius_eq_l2_opNorm`.
- `Matrix.exists_realSpectralProjectors`, `Matrix.exists_realSpectralRadius_splitting`.
- `Matrix.weightedNorm_pos_of_posDef`, `Matrix.weightedNorm_le_add_sub_of_posSemidef`,
  `Matrix.PosDef.exists_weightedNorm_bounds`, `Matrix.PosDef.exists_weightedNorm_toEuclideanLin_le`,
  `Matrix.exists_posDef_weightedNorm_contraction`,
  `Matrix.exists_posDef_weightedNorm_expansion_on_proj`.

## References

* Tommi Muller, Elina Robeva, Konstantin Usevich, *Robust Eigenvectors of Symmetric Tensors*,
  arXiv:2111.06880 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Real Matrix Spectral Radius, Schur Stability, and Symmetric Operator Norm -/

/-- For any finite real square matrix `A`, the complex spectral radius of `A.map Complex.ofRealHom`
is finite (`≠ ⊤`). -/
theorem spectralRadius_map_ofReal_ne_top {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    spectralRadius ℂ (A.map Complex.ofRealHom) ≠ ⊤ := by
  classical
  open scoped Matrix.Norms.L2Operator in
  exact ne_top_of_le_ne_top eNorm_ne_top (spectralRadius_le_eNorm ℂ (A.map Complex.ofRealHom))

/-- Every complex eigenvalue `μ ∈ spectrum ℂ (A.map Complex.ofRealHom)` of a finite real square
matrix `A` satisfies `‖μ‖ ≤ A.realSpectralRadius`. -/
theorem norm_le_realSpectralRadius_of_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofRealHom)) :
    ‖μ‖ ≤ A.realSpectralRadius := by
  have hle : (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofRealHom) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (A.map Complex.ofRealHom)) ↦ (‖k‖₊ : ENNReal))
      μ hμ
  have htr := ENNReal.toReal_mono (spectralRadius_map_ofReal_ne_top A) hle
  rwa [ENNReal.coe_toReal, coe_nnNorm, ← realSpectralRadius_def] at htr

/-- If `0 ≤ r` bounds the modulus of every complex eigenvalue of `A.map Complex.ofRealHom`, then
`A.realSpectralRadius ≤ r`. -/
theorem realSpectralRadius_le_of_forall_mem_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ ≤ r) :
    A.realSpectralRadius ≤ r := by
  rw [realSpectralRadius_def]
  refine ENNReal.toReal_le_of_le_ofReal hr ?_
  rw [spectralRadius_eq_of_unital]
  exact iSup₂_le fun μ hμ ↦ by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h μ hμ)

private lemma realSpectralRadius_smul_le {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℝ) :
    (c • A).realSpectralRadius ≤ |c| * A.realSpectralRadius := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
    have hmap : (c • A).map Complex.ofRealHom = (c : ℂ) • Aℂ := by ext i j; simp [Aℂ]
    let u : ℂˣ := Units.mk0 (c : ℂ) (Complex.ofReal_ne_zero.mpr hc)
    refine realSpectralRadius_le_of_forall_mem_spectrum
      (mul_nonneg (abs_nonneg c) A.realSpectralRadius_nonneg) fun μ hμ ↦ ?_
    rw [hmap, show (c : ℂ) • Aℂ = u • Aℂ from rfl, spectrum.unit_smul_eq_smul] at hμ
    rcases hμ with ⟨w, hw, rfl⟩
    have hnorm : ‖(u : ℂ) • w‖ = |c| * ‖w‖ := by
      change ‖(c : ℂ) * w‖ = |c| * ‖w‖; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    dsimp only; rw [hnorm]
    exact mul_le_mul_of_nonneg_left (norm_le_realSpectralRadius_of_mem_spectrum hw) (abs_nonneg c)

/-- Scalar homogeneity of `Matrix.realSpectralRadius`:
`(c • A).realSpectralRadius = |c| * A.realSpectralRadius`. -/
@[simp, grind =]
theorem realSpectralRadius_smul {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℝ) :
    (c • A).realSpectralRadius = |c| * A.realSpectralRadius := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm (realSpectralRadius_smul_le c A) ?_
    have hinv := realSpectralRadius_smul_le c⁻¹ (c • A)
    rw [inv_smul_smul₀ hc, abs_inv] at hinv
    have hpos : 0 < |c| := abs_pos.mpr hc
    have hmul := mul_le_mul_of_nonneg_left hinv hpos.le
    rwa [mul_inv_cancel_left₀ hpos.ne'] at hmul

/-- On any nonempty finite index type, the identity matrix has real spectral radius `1`. -/
@[simp, grind =]
theorem realSpectralRadius_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    (1 : Matrix n n ℝ).realSpectralRadius = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  refine le_antisymm (realSpectralRadius_le_of_forall_mem_spectrum zero_le_one fun μ hμ ↦ ?_) ?_
  · have hmap : (1 : Matrix n n ℝ).map Complex.ofRealHom = (1 : Matrix n n ℂ) := by
      ext i j; simp [Matrix.one_apply]
    rw [hmap, spectrum.one_eq, Set.mem_singleton_iff] at hμ; rw [hμ, norm_one]
  · let v : n → ℝ := Pi.single i₀ 1
    have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨i₀, by simp [v]⟩
    have h1v : (1 : Matrix n n ℝ) *ᵥ v = (1 : ℝ) • v := by rw [one_mulVec, one_smul]
    simpa using abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne h1v

/-- Equivalence between Schur stability (`A ^ k → 0` as `k → ∞`) and `A.realSpectralRadius < 1`
across all finite index types `n` (including empty index types). -/
theorem isSchurStable_iff_realSpectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} :
    A.IsSchurStable ↔ A.realSpectralRadius < 1 := by
  rcases isEmpty_or_nonempty n with hEmpty | hNe
  · exact ⟨fun _ ↦ by rw [realSpectralRadius_isEmpty]; norm_num,
      fun _ ↦ isSchurStable_of_isEmpty A⟩
  · rw [isSchurStable_iff_spectralRadius_lt_one, realSpectralRadius_def,
      ← ENNReal.ofReal_lt_ofReal_iff zero_lt_one, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (spectralRadius_map_ofReal_ne_top A)]

/-- Whenever `0 < A.realSpectralRadius`, there exists a complex eigenvalue of
`A.map Complex.ofRealHom` whose modulus attains `A.realSpectralRadius`. -/
theorem exists_mem_spectrum_norm_eq_realSpectralRadius {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hpos : 0 < A.realSpectralRadius) :
    ∃ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ = A.realSpectralRadius := by
  open scoped Matrix.Norms.L2Operator in
  have hne : (spectrum ℂ (A.map Complex.ofRealHom)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : A.realSpectralRadius = 0 := by
      rw [realSpectralRadius_def, spectralRadius_eq_of_unital, hempty]; simp
    linarith
  obtain ⟨μ, hμ, heq⟩ := exists_eNorm_spectrum_eq_spectralRadius_of_nonempty hne
  exact ⟨μ, hμ, by rw [realSpectralRadius_def, ← heq, toReal_eNorm]⟩

open scoped Matrix.Norms.L2Operator in
/-- For any real symmetric matrix `A : Matrix n n ℝ` on a finite index type, its real spectral
radius equals its Euclidean (`ℓ²`) operator norm `‖A‖`. -/
theorem IsSymm.realSpectralRadius_eq_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) : A.realSpectralRadius = ‖A‖ := by
  rcases isEmpty_or_nonempty n with hEmpty | hNe
  · rw [realSpectralRadius_isEmpty, Subsingleton.elim A 0, norm_zero]
  · have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    rw [hA.realSpectralRadius_eq_max_abs_eigenvalues,
      hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    obtain ⟨iMin, hiMin⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨iMax, hiMax⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
    · rw [abs_le]
      exact ⟨by linarith [hH.isLeast_range_eigenvalues_minEigenvalue.2 ⟨i, rfl⟩,
          neg_abs_le hH.minEigenvalue, le_max_left |hH.minEigenvalue| |hH.maxEigenvalue|],
        by linarith [hH.isGreatest_range_eigenvalues_maxEigenvalue.2 ⟨i, rfl⟩,
          le_abs_self hH.maxEigenvalue, le_max_right |hH.minEigenvalue| |hH.maxEigenvalue|]⟩
    · exact hiMin ▸ Finset.le_sup' (fun i : n ↦ |hH.eigenvalues i|) (Finset.mem_univ iMin)
    · exact hiMax ▸ Finset.le_sup' (fun i : n ↦ |hH.eigenvalues i|) (Finset.mem_univ iMax)

/-! ### 2. Real Spectral Projector Splitting Between Peripheral and Interior Eigenvalues -/

private noncomputable def quadPoly (z : ℂ) : Polynomial ℝ :=
  Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X + Polynomial.C (‖z‖ ^ 2)

private lemma map_quadPoly_eq (z : ℂ) :
    (quadPoly z).map (algebraMap ℝ ℂ) =
      (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) := by
  dsimp [quadPoly]
  calc Polynomial.map (algebraMap ℝ ℂ)
        (Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X + Polynomial.C (‖z‖ ^ 2))
      = Polynomial.X ^ 2 - Polynomial.C (↑(2 * z.re) : ℂ) * Polynomial.X +
          Polynomial.C (‖z‖ ^ 2 : ℂ) := by simp
    _ = (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) * (Polynomial.X - Polynomial.C z) := by
          rw [← Complex.add_conj, map_add, ← Complex.mul_conj', map_mul]; ring
    _ = (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) :=
          mul_comm _ _

private lemma norm_eq_of_eval_map_quadPoly_eq_zero {z w : ℂ}
    (h : ((quadPoly z).map (algebraMap ℝ ℂ)).eval w = 0) : ‖w‖ = ‖z‖ := by
  rw [map_quadPoly_eq] at h
  rcases (by simpa [sub_eq_zero] using h : w = z ∨ w = starRingEnd ℂ z) with rfl | rfl
  · rfl
  · exact RCLike.norm_conj z

private lemma monic_quadPoly (z : ℂ) : (quadPoly z).Monic := by
  rw [← Polynomial.monic_map_iff (f := algebraMap ℝ ℂ), map_quadPoly_eq]
  exact (Polynomial.monic_X_sub_C z).mul (Polynomial.monic_X_sub_C _)

private lemma map_aeval_matrix_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (p : Polynomial ℝ) :
    (Polynomial.aeval A p).map Complex.ofRealHom =
      Polynomial.aeval (A.map Complex.ofRealHom) p := by
  change Complex.ofRealHom.mapMatrix (Polynomial.aeval A p) =
    Polynomial.aeval (Complex.ofRealHom.mapMatrix A) p
  let f : Matrix n n ℝ →ₐ[ℝ] Matrix n n ℂ :=
    { Complex.ofRealHom.mapMatrix with
      commutes' r := by
        ext i j
        change Complex.ofRealHom ((algebraMap ℝ (Matrix n n ℝ) r) i j) =
          (algebraMap ℝ (Matrix n n ℂ) r) i j
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Complex.real_smul]
        split_ifs <;> simp }
  exact (Polynomial.aeval_algHom_apply f A p).symm

private lemma aeval_matrix_mulVec_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (p : Polynomial ℝ) {μ : ℂ} {v : n → ℂ} (hAv : A *ᵥ v = μ • v) :
    (Polynomial.aeval A p) *ᵥ v = (Polynomial.aeval μ p) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, map_add, add_smul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    have hpow : (A ^ k) *ᵥ v = (μ ^ k) • v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, pow_succ]
    have halg : algebraMap ℝ (Matrix n n ℂ) a * (A ^ k) = (a : ℂ) • (A ^ k) := by
      ext i j; simp [Algebra.algebraMap_eq_smul_one]
    rw [halg, Matrix.smul_mulVec, hpow, smul_smul, Complex.coe_algebraMap]

private lemma exists_coprime_charpoly_factors {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℝ) :
    let ρ := J.realSpectralRadius
    ∃ P₁ P₂ : Polynomial ℝ, IsCoprime P₁ P₂ ∧ J.charpoly ∣ P₁ * P₂ ∧
      (∀ w : ℂ, Polynomial.aeval w P₁ = 0 → ‖w‖ = ρ) ∧
      (∀ w : ℂ, Polynomial.aeval w P₂ = 0 → ‖w‖ < ρ) := by
  classical
  dsimp only
  let ρ := J.realSpectralRadius
  let d := Fintype.card n
  let Jℂ : Matrix n n ℂ := J.map Complex.ofRealHom
  let S : Finset ℂ := Jℂ.charpoly.roots.toFinset
  let Seq : Finset ℂ := S.filter (fun z ↦ ‖z‖ = ρ)
  let Slt : Finset ℂ := S.filter (fun z ↦ ‖z‖ < ρ)
  let P₁ : Polynomial ℝ := (∏ z ∈ Seq, quadPoly z) ^ d
  let P₂ : Polynomial ℝ := (∏ z ∈ Slt, quadPoly z) ^ d
  have hP₁_monic : P₁.Monic := (Polynomial.monic_prod_of_monic _ _ fun z _ ↦ monic_quadPoly z).pow d
  have hP₂_monic : P₂.Monic := (Polynomial.monic_prod_of_monic _ _ fun z _ ↦ monic_quadPoly z).pow d
  have hP₁_roots : ∀ w : ℂ, Polynomial.aeval w P₁ = 0 → ‖w‖ = ρ := fun w hw ↦ by
    rw [← Polynomial.eval_map_algebraMap] at hw; dsimp [P₁] at hw
    rw [Polynomial.map_pow, Polynomial.eval_pow, pow_eq_zero_iff', Polynomial.map_prod,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hw
    rcases hw with ⟨⟨z, hz_mem, hzw⟩, _⟩
    exact (norm_eq_of_eval_map_quadPoly_eq_zero hzw).trans (Finset.mem_filter.mp hz_mem).2
  have hP₂_roots : ∀ w : ℂ, Polynomial.aeval w P₂ = 0 → ‖w‖ < ρ := fun w hw ↦ by
    rw [← Polynomial.eval_map_algebraMap] at hw; dsimp [P₂] at hw
    rw [Polynomial.map_pow, Polynomial.eval_pow, pow_eq_zero_iff', Polynomial.map_prod,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hw
    rcases hw with ⟨⟨z, hz_mem, hzw⟩, _⟩
    exact (norm_eq_of_eval_map_quadPoly_eq_zero hzw).trans_lt (Finset.mem_filter.mp hz_mem).2
  have hcoprime : IsCoprime P₁ P₂ := by
    rw [← Polynomial.isCoprime_map (algebraMap ℝ ℂ), ← EuclideanDomain.gcd_isUnit_iff]
    by_contra hnotu
    let g := EuclideanDomain.gcd (P₁.map (algebraMap ℝ ℂ)) (P₂.map (algebraMap ℝ ℂ))
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root g fun hdeg0 ↦
      hnotu (Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg0)
    rw [Polynomial.IsRoot.def] at hw
    have hw1 : Polynomial.aeval w P₁ = 0 := by
      rw [← Polynomial.eval_map_algebraMap]
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left (P₁.map (algebraMap ℝ ℂ))
        (P₂.map (algebraMap ℝ ℂ))
      rw [hq, Polynomial.eval_mul, hw, zero_mul]
    have hw2 : Polynomial.aeval w P₂ = 0 := by
      rw [← Polynomial.eval_map_algebraMap]
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right (P₁.map (algebraMap ℝ ℂ))
        (P₂.map (algebraMap ℝ ℂ))
      rw [hq, Polynomial.eval_mul, hw, zero_mul]
    exact (hP₂_roots w hw2).ne (hP₁_roots w hw1)
  have hchar_dvd : J.charpoly ∣ P₁ * P₂ := by
    rw [← Polynomial.map_dvd_map' Complex.ofRealHom, ← Matrix.charpoly_map]
    change Jℂ.charpoly ∣ (P₁ * P₂).map (algebraMap ℝ ℂ)
    have hP12_ne : ((P₁ * P₂).map (algebraMap ℝ ℂ)) ≠ 0 :=
      ((hP₁_monic.mul hP₂_monic).map (algebraMap ℝ ℂ)).ne_zero
    rw [IsAlgClosed.dvd_iff_roots_le_roots Jℂ.charpoly_monic.ne_zero hP12_ne, Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ Jℂ.charpoly.roots
    · have hzS : z ∈ S := Multiset.mem_toFinset.mpr hz
      have hz_le : ‖z‖ ≤ ρ := norm_le_realSpectralRadius_of_mem_spectrum
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
          ((Polynomial.mem_roots Jℂ.charpoly_monic.ne_zero).mp hz))
      have hcnt_le : Multiset.count z Jℂ.charpoly.roots ≤ d :=
        (Multiset.count_le_card z _).trans_eq
          (IsAlgClosed.card_roots_eq_natDegree.trans (Matrix.charpoly_natDegree_eq_dim Jℂ))
      have hX_dvd_quad : Polynomial.X - Polynomial.C z ∣ (quadPoly z).map (algebraMap ℝ ℂ) := by
        rw [map_quadPoly_eq]; exact dvd_mul_right _ _
      have hdvd_pow : (Polynomial.X - Polynomial.C z) ^ d ∣ (P₁ * P₂).map (algebraMap ℝ ℂ) := by
        rw [Polynomial.map_mul]
        rcases hz_le.eq_or_lt with heq | hlt
        · have hz_eq : z ∈ Seq := Finset.mem_filter.mpr ⟨hzS, heq⟩
          have hdvd1 := Finset.dvd_prod_of_mem (fun w ↦ (quadPoly w).map (algebraMap ℝ ℂ)) hz_eq
          refine dvd_mul_of_dvd_left ?_ _
          dsimp [P₁]; rw [Polynomial.map_pow, Polynomial.map_prod]
          exact pow_dvd_pow_of_dvd (dvd_trans hX_dvd_quad hdvd1) d
        · have hz_lt : z ∈ Slt := Finset.mem_filter.mpr ⟨hzS, hlt⟩
          have hdvd2 := Finset.dvd_prod_of_mem (fun w ↦ (quadPoly w).map (algebraMap ℝ ℂ)) hz_lt
          refine dvd_mul_of_dvd_right ?_ _
          dsimp [P₂]; rw [Polynomial.map_pow, Polynomial.map_prod]
          exact pow_dvd_pow_of_dvd (dvd_trans hX_dvd_quad hdvd2) d
      rw [Polynomial.count_roots ((P₁ * P₂).map (algebraMap ℝ ℂ))]
      exact hcnt_le.trans ((Polynomial.le_rootMultiplicity_iff hP12_ne).mpr hdvd_pow)
    · rw [Multiset.count_eq_zero_of_notMem hz]; exact Nat.zero_le _
  exact ⟨P₁, P₂, hcoprime, hchar_dvd, hP₁_roots, hP₂_roots⟩

/-- Real primary invariant-subspace projectors separating peripheral eigenvalues
(`‖μ‖ = J.realSpectralRadius`) from interior eigenvalues (`‖μ‖ < J.realSpectralRadius`) whenever
`0 < J.realSpectralRadius`. -/
theorem exists_realSpectralProjectors {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℝ) (hρ_pos : 0 < J.realSpectralRadius) :
    ∃ (πEq πLt : Matrix n n ℝ) (P₁ : Polynomial ℝ),
      πEq + πLt = 1 ∧ πEq * πEq = πEq ∧ πLt * πLt = πLt ∧ πEq * πLt = 0 ∧ πLt * πEq = 0 ∧
      J * πEq = πEq * J ∧ J * πLt = πLt * J ∧ Polynomial.aeval J P₁ * πEq = 0 ∧
      (∀ w : ℂ, Polynomial.aeval w P₁ = 0 → ‖w‖ = J.realSpectralRadius) ∧
      (J * πLt).realSpectralRadius < J.realSpectralRadius := by
  let ρ := J.realSpectralRadius
  let Jℂ : Matrix n n ℂ := J.map Complex.ofRealHom
  obtain ⟨P₁, P₂, hcoprime, hchar_dvd, hP₁_roots, hP₂_roots⟩ := exists_coprime_charpoly_factors J
  have haeval_prod : Polynomial.aeval J (P₁ * P₂) = 0 := by
    obtain ⟨Q, hQ⟩ := hchar_dvd; rw [hQ, map_mul, Matrix.aeval_self_charpoly, zero_mul]
  obtain ⟨A, B, hAB⟩ := hcoprime
  let πEq : Matrix n n ℝ := Polynomial.aeval J (B * P₂)
  let πLt : Matrix n n ℝ := Polynomial.aeval J (A * P₁)
  have hsum : πEq + πLt = 1 := by dsimp [πEq, πLt]; rw [← map_add, add_comm, hAB, map_one]
  have hmul_eq_lt : πEq * πLt = 0 := by
    dsimp [πEq, πLt]
    rw [← map_mul, show (B * P₂) * (A * P₁) = (B * A) * (P₁ * P₂) by ring, map_mul,
      haeval_prod, mul_zero]
  have hmul_lt_eq : πLt * πEq = 0 := by
    dsimp [πEq, πLt]
    rw [← map_mul, show (A * P₁) * (B * P₂) = (A * B) * (P₁ * P₂) by ring, map_mul,
      haeval_prod, mul_zero]
  have hidem_eq : πEq * πEq = πEq := by
    calc πEq * πEq = πEq * (πEq + πLt) := by rw [mul_add, hmul_eq_lt, add_zero]
      _ = πEq := by rw [hsum, Matrix.mul_one]
  have hidem_lt : πLt * πLt = πLt := by
    calc πLt * πLt = (πEq + πLt) * πLt := by rw [add_mul, hmul_eq_lt, zero_add]
      _ = πLt := by rw [hsum, Matrix.one_mul]
  have hcomm_poly : ∀ q : Polynomial ℝ, J * Polynomial.aeval J q = Polynomial.aeval J q * J :=
    fun q ↦ by
      calc J * Polynomial.aeval J q
          = Polynomial.aeval J Polynomial.X * Polynomial.aeval J q := by simp
        _ = Polynomial.aeval J (q * Polynomial.X) := by rw [← map_mul, mul_comm]
        _ = Polynomial.aeval J q * J := by rw [map_mul]; simp
  have hcomm_eq : J * πEq = πEq * J := hcomm_poly (B * P₂)
  have hcomm_lt : J * πLt = πLt * J := hcomm_poly (A * P₁)
  have hann_eq : Polynomial.aeval J P₁ * πEq = 0 := by
    dsimp [πEq]
    rw [← map_mul, show P₁ * (B * P₂) = B * (P₁ * P₂) by ring, map_mul, haeval_prod, mul_zero]
  have hann_lt : Polynomial.aeval J P₂ * πLt = 0 := by
    dsimp [πLt]
    rw [← map_mul, show P₂ * (A * P₁) = A * (P₁ * P₂) by ring, map_mul, haeval_prod, mul_zero]
  let πLtℂ : Matrix n n ℂ := πLt.map Complex.ofRealHom
  have hann_ltℂ : Polynomial.aeval Jℂ P₂ * πLtℂ = 0 := by
    rw [← map_aeval_matrix_ofReal]
    change Complex.ofRealHom.mapMatrix (Polynomial.aeval J P₂) * Complex.ofRealHom.mapMatrix πLt = 0
    rw [← map_mul, hann_lt, map_zero]
  have hspec_Jlt : ∀ μ ∈ spectrum ℂ ((J * πLt).map Complex.ofRealHom), ‖μ‖ < ρ := by
    intro μ hμ
    rcases eq_or_ne μ 0 with rfl | hμ0
    · simpa using hρ_pos
    · rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
      obtain ⟨v, hv_ne, hv_eq⟩ := hμ
      have hmap_mul : (J * πLt).map Complex.ofRealHom = Jℂ * πLtℂ := by
        change Complex.ofRealHom.mapMatrix (J * πLt) = _; rw [map_mul]; rfl
      rw [hmap_mul] at hv_eq
      have hv_proj : πLtℂ *ᵥ v = v := by
        have hcommℂ : πLtℂ * (Jℂ * πLtℂ) = Jℂ * πLtℂ := by
          have hr : πLt * (J * πLt) = J * πLt := by
            rw [← Matrix.mul_assoc, ← hcomm_lt, Matrix.mul_assoc, hidem_lt]
          simpa [πLtℂ, Jℂ] using congrArg Complex.ofRealHom.mapMatrix hr
        have h1 : πLtℂ *ᵥ ((Jℂ * πLtℂ) *ᵥ v) = (Jℂ * πLtℂ) *ᵥ v := by
          rw [Matrix.mulVec_mulVec, hcommℂ]
        rw [hv_eq, Matrix.mulVec_smul] at h1
        exact smul_right_injective _ hμ0 h1
      have hJv : Jℂ *ᵥ v = μ • v := by rwa [← Matrix.mulVec_mulVec, hv_proj] at hv_eq
      have hann_v : (Polynomial.aeval Jℂ P₂) *ᵥ v = 0 := by
        rw [← hv_proj, Matrix.mulVec_mulVec, hann_ltℂ, Matrix.zero_mulVec]
      rw [aeval_matrix_mulVec_eigenvector Jℂ P₂ hJv] at hann_v
      exact hP₂_roots μ ((smul_eq_zero.mp hann_v).resolve_right hv_ne)
  have hJlt_radius : (J * πLt).realSpectralRadius < ρ := by
    open scoped Matrix.Norms.L2Operator in
    rcases ((spectrum ℂ ((J * πLt).map Complex.ofRealHom)).eq_empty_or_nonempty) with hemp | hne
    · have h0 : (J * πLt).realSpectralRadius = 0 := by
        rw [Matrix.realSpectralRadius_def, spectralRadius_eq_of_unital, hemp]; simp
      rwa [h0]
    · obtain ⟨μ, hμ, heq⟩ := exists_eNorm_spectrum_eq_spectralRadius_of_nonempty hne
      have hrad : (J * πLt).realSpectralRadius = ‖μ‖ := by
        rw [Matrix.realSpectralRadius_def, ← heq, toReal_eNorm]
      exact hrad ▸ hspec_Jlt μ hμ
  exact ⟨πEq, πLt, P₁, hsum, hidem_eq, hidem_lt, hmul_eq_lt, hmul_lt_eq, hcomm_eq, hcomm_lt,
    hann_eq, hP₁_roots, hJlt_radius⟩

/-- **Real spectral projector splitting**: for any real square matrix `J : Matrix n n ℝ` with
`0 < J.realSpectralRadius`, there exist complementary commuting real idempotent projectors
`πEq, πLt : Matrix n n ℝ` (`πEq + πLt = 1`), a reduced inverse `M : Matrix n n ℝ` on the peripheral
invariant subspace, and a nonzero real vector `u₀ : n → ℝ` in `range(πEq)` such that
`(J * πLt).realSpectralRadius < J.realSpectralRadius`, `M * (J * πEq) = πEq`, and
`M.realSpectralRadius ≤ J.realSpectralRadius⁻¹`. -/
theorem exists_realSpectralRadius_splitting {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℝ) (hρ_pos : 0 < J.realSpectralRadius) :
    ∃ (πEq πLt M : Matrix n n ℝ) (u₀ : n → ℝ),
      πEq + πLt = 1 ∧ πEq * πEq = πEq ∧ πLt * πLt = πLt ∧
      πEq * πLt = 0 ∧ πLt * πEq = 0 ∧
      J * πEq = πEq * J ∧ J * πLt = πLt * J ∧
      (J * πLt).realSpectralRadius < J.realSpectralRadius ∧
      M * (J * πEq) = πEq ∧ M.realSpectralRadius ≤ J.realSpectralRadius⁻¹ ∧
      u₀ ≠ 0 ∧ πEq *ᵥ u₀ = u₀ := by
  let ρ := J.realSpectralRadius
  let Jℂ : Matrix n n ℂ := J.map Complex.ofRealHom
  obtain ⟨πEq, πLt, P₁, hsum, hidem_eq, hidem_lt, hmul_eq_lt, hmul_lt_eq, hcomm_eq, hcomm_lt,
    hann_eq, hP₁_roots, hJlt_radius⟩ := exists_realSpectralProjectors J hρ_pos
  let πEqℂ : Matrix n n ℂ := πEq.map Complex.ofRealHom
  let πLtℂ : Matrix n n ℂ := πLt.map Complex.ofRealHom
  have hsumℂ : πEqℂ + πLtℂ = 1 := by
    change Complex.ofRealHom.mapMatrix πEq + Complex.ofRealHom.mapMatrix πLt = 1
    rw [← map_add, hsum, map_one]
  have hann_eqℂ : Polynomial.aeval Jℂ P₁ * πEqℂ = 0 := by
    rw [← map_aeval_matrix_ofReal]
    change Complex.ofRealHom.mapMatrix (Polynomial.aeval J P₁) * Complex.ofRealHom.mapMatrix πEq = 0
    rw [← map_mul, hann_eq, map_zero]
  let K : Matrix n n ℝ := J * πEq + πLt
  let Kℂ : Matrix n n ℂ := K.map Complex.ofRealHom
  have hKℂ_eq : Kℂ = Jℂ * πEqℂ + πLtℂ := by
    change Complex.ofRealHom.mapMatrix (J * πEq + πLt) = _; rw [map_add, map_mul]; rfl
  have hK_det_ne : K.det ≠ 0 := fun hdet0 ↦ by
    have hdetℂ : Kℂ.det = 0 := by
      simpa [Kℂ, hdet0] using (RingHom.map_det Complex.ofRealHom K).symm
    obtain ⟨v, hv_ne, hKv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetℂ
    have hv_lt0 : πLtℂ *ᵥ v = 0 := by
      have h := congrArg (πLtℂ *ᵥ ·) hKv
      have hlhs : πLtℂ * Kℂ = πLtℂ := by
        have hr : πLt * K = πLt := by
          dsimp [K]
          rw [mul_add, ← Matrix.mul_assoc, ← hcomm_lt, Matrix.mul_assoc, hmul_lt_eq, mul_zero,
            zero_add, hidem_lt]
        simpa [πLtℂ, Kℂ] using congrArg Complex.ofRealHom.mapMatrix hr
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hlhs] at h
    have hv_eq_self : πEqℂ *ᵥ v = v := by
      have hsum_v : (πEqℂ + πLtℂ) *ᵥ v = (1 : Matrix n n ℂ) *ᵥ v := by rw [hsumℂ]
      rwa [Matrix.add_mulVec, hv_lt0, add_zero, Matrix.one_mulVec] at hsum_v
    have hJv0 : Jℂ *ᵥ v = (0 : ℂ) • v := by
      rw [zero_smul]
      rwa [hKℂ_eq, Matrix.add_mulVec, hv_lt0, add_zero, ← Matrix.mulVec_mulVec, hv_eq_self] at hKv
    have hann_v : (Polynomial.aeval Jℂ P₁) *ᵥ v = 0 := by
      rw [← hv_eq_self, Matrix.mulVec_mulVec, hann_eqℂ, Matrix.zero_mulVec]
    rw [aeval_matrix_mulVec_eigenvector Jℂ P₁ hJv0] at hann_v
    have h0_eq_ρ := hP₁_roots 0 ((smul_eq_zero.mp hann_v).resolve_right hv_ne)
    rw [norm_zero] at h0_eq_ρ; linarith
  have hK_unit : IsUnit K.det := Ne.isUnit hK_det_ne
  let M : Matrix n n ℝ := K⁻¹ * πEq
  have hK_comm_eq : K * πEq = J * πEq := by
    dsimp [K]; rw [add_mul, Matrix.mul_assoc, hidem_eq, hmul_lt_eq, add_zero]
  have hπEq_J_πEq : πEq * (J * πEq) = J * πEq := by
    rw [← Matrix.mul_assoc, ← hcomm_eq, Matrix.mul_assoc, hidem_eq]
  have hMJ_eq : M * (J * πEq) = πEq := by
    dsimp [M]
    rw [Matrix.mul_assoc, hπEq_J_πEq, ← hK_comm_eq, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul K hK_unit, Matrix.one_mul]
  have hπEq_K : πEq * K = K * πEq := by
    rw [hK_comm_eq]; dsimp [K]; rw [mul_add, hπEq_J_πEq, hmul_eq_lt, add_zero]
  have hM_eq_right : M = πEq * K⁻¹ := by
    dsimp [M]
    have h1 : K * (πEq * K⁻¹) = πEq := by
      rw [← Matrix.mul_assoc, ← hπEq_K, Matrix.mul_assoc, Matrix.mul_nonsing_inv K hK_unit,
        Matrix.mul_one]
    conv_lhs => rw [← h1]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul K hK_unit, Matrix.one_mul]
  have hspec_M : ∀ μ ∈ spectrum ℂ (M.map Complex.ofRealHom), ‖μ‖ ≤ ρ⁻¹ := by
    intro μ hμ
    rcases eq_or_ne μ 0 with rfl | hμ0
    · rw [norm_zero]; exact inv_nonneg.mpr hρ_pos.le
    · rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
      obtain ⟨v, hv_ne, hMv⟩ := hμ
      let Mℂ : Matrix n n ℂ := M.map Complex.ofRealHom
      have hπEq_M : πEq * M = M := by rw [hM_eq_right, ← Matrix.mul_assoc, hidem_eq]
      have hπEq_Mℂ : πEqℂ * Mℂ = Mℂ := by
        simpa [πEqℂ, Mℂ] using congrArg Complex.ofRealHom.mapMatrix hπEq_M
      have hv_proj : πEqℂ *ᵥ v = v := by
        have h1 : πEqℂ *ᵥ (Mℂ *ᵥ v) = Mℂ *ᵥ v := by rw [Matrix.mulVec_mulVec, hπEq_Mℂ]
        rw [hMv, Matrix.mulVec_smul] at h1
        exact smul_right_injective _ hμ0 h1
      have hJM : J * M = πEq := by
        calc J * M = J * (πEq * M) := by rw [hπEq_M]
          _ = (K * πEq) * (πEq * K⁻¹) := by rw [← Matrix.mul_assoc, ← hK_comm_eq, ← hM_eq_right]
          _ = K * (πEq * πEq) * K⁻¹ := by simp [Matrix.mul_assoc]
          _ = πEq := by
              rw [hidem_eq, ← hπEq_K, Matrix.mul_assoc, Matrix.mul_nonsing_inv K hK_unit,
                Matrix.mul_one]
      have hJMℂ : Jℂ * Mℂ = πEqℂ := by
        simpa [Jℂ, Mℂ, πEqℂ] using congrArg Complex.ofRealHom.mapMatrix hJM
      have hJv : Jℂ *ᵥ v = μ⁻¹ • v := by
        have h1 : Jℂ *ᵥ (Mℂ *ᵥ v) = πEqℂ *ᵥ v := by rw [Matrix.mulVec_mulVec, hJMℂ]
        rw [hMv, Matrix.mulVec_smul, hv_proj] at h1
        simpa [inv_smul_smul₀ hμ0] using congrArg (μ⁻¹ • ·) h1
      have hann_v : (Polynomial.aeval Jℂ P₁) *ᵥ v = 0 := by
        rw [← hv_proj, Matrix.mulVec_mulVec, hann_eqℂ, Matrix.zero_mulVec]
      rw [aeval_matrix_mulVec_eigenvector Jℂ P₁ hJv] at hann_v
      have hnorm_inv : ‖μ⁻¹‖ = ρ := hP₁_roots μ⁻¹ ((smul_eq_zero.mp hann_v).resolve_right hv_ne)
      rw [norm_inv] at hnorm_inv
      exact (by rw [← hnorm_inv, inv_inv] : ‖μ‖ = ρ⁻¹).le
  have hM_rad : M.realSpectralRadius ≤ ρ⁻¹ :=
    realSpectralRadius_le_of_forall_mem_spectrum (inv_nonneg.mpr hρ_pos.le) hspec_M
  have hex_u0 : ∃ u₀ : n → ℝ, u₀ ≠ 0 ∧ πEq *ᵥ u₀ = u₀ := by
    by_contra! hall
    have hπEq_zero : πEq = 0 := by
      ext i j
      have hj := hall (πEq *ᵥ Pi.single j 1)
      have hidem_v : πEq *ᵥ (πEq *ᵥ Pi.single j 1) = πEq *ᵥ Pi.single j 1 := by
        rw [Matrix.mulVec_mulVec, hidem_eq]
      by_cases h0 : πEq *ᵥ Pi.single j 1 = 0
      · simpa [Matrix.mulVec_single] using congrFun h0 i
      · exact absurd hidem_v (hj h0)
    have hπLt_one : πLt = 1 := by simpa [hπEq_zero] using hsum
    simp [hπLt_one] at hJlt_radius
  obtain ⟨u₀, hu₀_ne, hu₀_eq⟩ := hex_u0
  exact ⟨πEq, πLt, M, u₀, hsum, hidem_eq, hidem_lt, hmul_eq_lt, hmul_lt_eq, hcomm_eq, hcomm_lt,
    hJlt_radius, hMJ_eq, hM_rad, hu₀_ne, hu₀_eq⟩

/-! ### 3. Stein Lyapunov Weighted Quadratic Norms for Contraction and Projector Expansion -/

section SteinWeightedNorms

open scoped InnerProductSpace RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Strict positivity of `Matrix.weightedNorm` on nonzero vectors when `P.PosDef`. -/
theorem weightedNorm_pos_of_posDef {P : Matrix n n ℝ} (hP : P.PosDef)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    0 < P.weightedNorm x :=
  (P.weightedNorm_nonneg x).lt_of_ne' ((weightedNorm_eq_zero_iff_of_posDef hP).not.mpr hx)

/-- Reverse triangle inequality for `Matrix.weightedNorm` under `P.PosSemidef`. -/
theorem weightedNorm_le_add_sub_of_posSemidef {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (x y : EuclideanSpace ℝ n) :
    P.weightedNorm y - P.weightedNorm (x - y) ≤ P.weightedNorm x := by
  have h := weightedNorm_add_le_of_posSemidef hP x (y - x)
  rw [add_sub_cancel, ← neg_sub x y, weightedNorm_neg] at h; linarith

/-- Uniform equivalence of `P.weightedNorm` with the Euclidean norm when `P.PosDef`. -/
theorem PosDef.exists_weightedNorm_bounds {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x : EuclideanSpace ℝ n,
      m * ‖x‖ ≤ P.weightedNorm x ∧ P.weightedNorm x ≤ M * ‖x‖ := by
  obtain ⟨a, b, ha, hb, hbounds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  refine ⟨Real.sqrt a, max (Real.sqrt b) (Real.sqrt a), Real.sqrt_pos.mpr ha, le_max_right _ _,
    fun x ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbounds () x
  have hquad : P.toQuadraticForm' x = P.weightedNorm x ^ 2 := by
    rw [weightedNorm_sq_of_posSemidef hP.posSemidef, Matrix.toQuadraticForm'_apply]
    simpa only [toEuclideanCLM_apply] using (inner_toEuclideanCLM P x x).symm
  rw [hquad] at hlo hhi
  refine ⟨?_, ?_⟩
  · have h1 := Real.sqrt_le_sqrt hlo
    rwa [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg x),
      Real.sqrt_sq (P.weightedNorm_nonneg x)] at h1
  · have h2 := Real.sqrt_le_sqrt hhi
    rw [Real.sqrt_mul hb.le, Real.sqrt_sq (norm_nonneg x),
      Real.sqrt_sq (P.weightedNorm_nonneg x)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))

/-- Operator bound for `A.toEuclideanLin` from the Euclidean norm into `P.weightedNorm` when
`P.PosDef`. -/
theorem PosDef.exists_weightedNorm_toEuclideanLin_le {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) :
    ∃ L > 0, ∀ x : EuclideanSpace ℝ n, P.weightedNorm (A.toEuclideanLin x) ≤ L * ‖x‖ := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨m, M, hm_pos, hmM, hP_bds⟩ := hP.exists_weightedNorm_bounds
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hmM
  refine ⟨M * ‖A‖ + 1, by positivity, fun x ↦ ?_⟩
  have hop : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
    have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x
    rwa [Matrix.l2_opNorm_toEuclideanCLM, Matrix.toEuclideanCLM_apply] at h
  exact (hP_bds (A.toEuclideanLin x)).2.trans
    ((mul_le_mul_of_nonneg_left hop hM_pos.le).trans
      ((by ring : M * (‖A‖ * ‖x‖) = (M * ‖A‖) * ‖x‖).trans_le
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))))

/-- **Stein Lyapunov weighted-norm contraction**: for every `r > A.realSpectralRadius` (`r > 0`),
there exists a positive-definite matrix `P` such that `P.weightedNorm (A.toEuclideanLin x) ≤
r * P.weightedNorm x` for all `x : EuclideanSpace ℝ n`. -/
theorem exists_posDef_weightedNorm_contraction (A : Matrix n n ℝ) {r : ℝ}
    (hr_gt : A.realSpectralRadius < r) (hr_pos : 0 < r) :
    ∃ P : Matrix n n ℝ, P.PosDef ∧
      ∀ x : EuclideanSpace ℝ n, P.weightedNorm (A.toEuclideanLin x) ≤ r * P.weightedNorm x := by
  have hschur : (r⁻¹ • A).IsSchurStable := by
    rw [isSchurStable_iff_realSpectralRadius_lt_one, realSpectralRadius_smul,
      abs_inv, abs_of_pos hr_pos]
    exact (inv_mul_lt_iff₀ hr_pos).mpr (by linarith)
  let P := Matrix.steinSeries (r⁻¹ • A) 1
  refine ⟨P, hschur.posDef_steinSeries Matrix.PosDef.one, fun x ↦ ?_⟩
  have hdot := Matrix.dotProduct_steinLinearMap_mulVec (r⁻¹ • A) P x.ofLp
  rw [hschur.steinLinearMap_steinSeries 1, Matrix.one_mulVec] at hdot
  have hx_nn : 0 ≤ x.ofLp ⬝ᵥ x.ofLp := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x.ofLp i)
  have hinner_eq : ∀ y : EuclideanSpace ℝ n,
      P.weightedNorm y = Real.sqrt (y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)) := fun y ↦ by
    rw [weightedNorm_def]; congr 1
    simpa only [toEuclideanCLM_apply] using inner_toEuclideanCLM P y y
  have hlin_smul : (r⁻¹ • A).toEuclideanLin x = r⁻¹ • A.toEuclideanLin x :=
    WithLp.ofLp_injective 2 (Matrix.smul_mulVec r⁻¹ A x.ofLp)
  have hsqrt : P.weightedNorm ((r⁻¹ • A).toEuclideanLin x) ≤ P.weightedNorm x := by
    rw [hinner_eq, hinner_eq, show ((r⁻¹ • A).toEuclideanLin x).ofLp = (r⁻¹ • A) *ᵥ x.ofLp from rfl]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [hlin_smul, weightedNorm_smul, abs_inv, abs_of_pos hr_pos] at hsqrt
  have hmul := mul_le_mul_of_nonneg_left hsqrt hr_pos.le
  rwa [mul_inv_cancel_left₀ hr_pos.ne'] at hmul

/-- **Stein Lyapunov weighted-norm expansion on a peripheral spectral projector**: if
`M * (J * πEq) = πEq`, `J * πEq = πEq * J`, `M.realSpectralRadius ≤ ρ⁻¹`, and `0 < r₁ < ρ`, then
there exists `Qeq.PosDef` such that
`r₁ * Qeq.weightedNorm (πEq.toEuclideanLin x) ≤
  Qeq.weightedNorm (πEq.toEuclideanLin (J.toEuclideanLin x))` for all `x`. -/
theorem exists_posDef_weightedNorm_expansion_on_proj {J πEq M : Matrix n n ℝ}
    (hMJ : M * (J * πEq) = πEq) (hcomm : J * πEq = πEq * J)
    {ρ r₁ : ℝ} (hρ_pos : 0 < ρ) (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < ρ)
    (hM_rad : M.realSpectralRadius ≤ ρ⁻¹) :
    ∃ Qeq : Matrix n n ℝ, Qeq.PosDef ∧
      ∀ x : EuclideanSpace ℝ n,
        r₁ * Qeq.weightedNorm (πEq.toEuclideanLin x) ≤
          Qeq.weightedNorm (πEq.toEuclideanLin (J.toEuclideanLin x)) := by
  have hr₁_inv_gt : M.realSpectralRadius < r₁⁻¹ :=
    hM_rad.trans_lt ((inv_lt_inv₀ hρ_pos hr₁_pos).mpr hr₁_lt)
  obtain ⟨Qeq, hQeq, hM_contract⟩ :=
    exists_posDef_weightedNorm_contraction M hr₁_inv_gt (inv_pos.mpr hr₁_pos)
  refine ⟨Qeq, hQeq, fun x ↦ ?_⟩
  have h1 := hM_contract (πEq.toEuclideanLin (J.toEuclideanLin x))
  have hm : M * (πEq * J) = πEq := by rwa [← hcomm]
  have h2 : M.toEuclideanLin (πEq.toEuclideanLin (J.toEuclideanLin x)) =
      πEq.toEuclideanLin x := by
    apply WithLp.ofLp_injective 2
    change M *ᵥ (πEq *ᵥ (J *ᵥ x.ofLp)) = πEq *ᵥ x.ofLp
    rw [Matrix.mulVec_mulVec x.ofLp πEq J, Matrix.mulVec_mulVec x.ofLp M (πEq * J), hm]
  rw [h2] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 hr₁_pos.le
  rwa [mul_inv_cancel_left₀ hr₁_pos.ne'] at hmul

end SteinWeightedNorms

/-! ### 4. Non-Symmetric `Fin 2` Spectral Splitting and Norm-Sharpness Benchmark -/

section FinTwoBenchmark

open scoped Matrix.Norms.L2Operator

/-- Concrete non-symmetric `2 × 2` benchmark `A = [[1/2, 1], [0, 1/4]]` on `Fin 2`:
`A` is not symmetric, has real spectral radius `1 / 2` (hence is Schur stable), satisfies
`1 < ‖A‖` (witnessing that symmetry in `Matrix.IsSymm.realSpectralRadius_eq_l2_opNorm` cannot be
dropped), and admits a nontrivial spectral projector splitting with `πEq ≠ 0` and `πLt ≠ 0`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then (1 / 2 : ℝ)
      else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then 1 / 4
      else 0
    ¬ A.IsSymm ∧ A.realSpectralRadius = 1 / 2 ∧ A.IsSchurStable ∧ 1 < ‖A‖ ∧
      ∃ (πEq πLt M : Matrix (Fin 2) (Fin 2) ℝ) (u₀ : Fin 2 → ℝ),
        πEq ≠ 0 ∧ πLt ≠ 0 ∧ πEq + πLt = 1 ∧
        (A * πLt).realSpectralRadius < A.realSpectralRadius ∧
        M * (A * πEq) = πEq ∧ M.realSpectralRadius ≤ A.realSpectralRadius⁻¹ ∧
        u₀ ≠ 0 ∧ πEq *ᵥ u₀ = u₀ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (1 / 2 : ℝ)
    else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then 1 / 4
    else 0
  have hnot_symm : ¬ A.IsSymm := fun hs ↦ by
    have h01 := congrFun (congrFun hs.eq 0) 1; norm_num [A] at h01
  have hspec : ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), μ = 1 / 2 ∨ μ = 1 / 4 := by
    intro μ hμ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Matrix.det_fin_two] at hμ
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [A, Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, Matrix.of_apply, Fin.isValue, h01, h10, and_self,
      and_false, false_and, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, map_div₀, map_one,
      map_ofNat, map_zero, sub_zero] at hμ
    rcases mul_eq_zero.mp hμ with h1 | h2
    · exact Or.inl (eq_of_sub_eq_zero h1)
    · exact Or.inr (eq_of_sub_eq_zero h2)
  have hrad_le : A.realSpectralRadius ≤ 1 / 2 := by
    refine realSpectralRadius_le_of_forall_mem_spectrum (by norm_num) fun μ hμ ↦ ?_
    rcases hspec μ hμ with rfl | rfl <;> norm_num
  have hrad_ge : (1 / 2 : ℝ) ≤ A.realSpectralRadius := by
    let e₀ : Fin 2 → ℝ := ![1, 0]
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [e₀] at this
    have hAe₀ : A *ᵥ e₀ = (1 / 2 : ℝ) • e₀ := by
      ext i; fin_cases i <;> simp [A, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simpa using abs_le_realSpectralRadius_of_mulVec_eq_smul he₀_ne hAe₀
  have hrad : A.realSpectralRadius = 1 / 2 := le_antisymm hrad_le hrad_ge
  have hschur : A.IsSchurStable := by
    rw [isSchurStable_iff_realSpectralRadius_lt_one, hrad]; norm_num
  have hnorm_gt : 1 < ‖A‖ := by
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    have hAe₁ : (Matrix.toEuclideanCLM (𝕜 := ℝ) A e₁).ofLp = ![1, 1 / 4] := by
      ext i; fin_cases i <;> simp [A, e₁, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.single]
    have hAe₁_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A e₁‖ ^ 2 = 17 / 16 := by
      rw [EuclideanSpace.norm_sq_eq, hAe₁, Fin.sum_univ_two]; norm_num
    have hop := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) e₁
    rw [Matrix.l2_opNorm_toEuclideanCLM, he₁_norm, mul_one] at hop
    have hgt1 : 1 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A e₁‖ := by
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A e₁)]
    exact hgt1.trans_le hop
  have hpos : 0 < A.realSpectralRadius := by rw [hrad]; norm_num
  obtain ⟨πEq, πLt, M, u₀, hsum, _, _, _, _, _, _, hAlt, hMA, hMrad, hu₀_ne, hu₀_eq⟩ :=
    exists_realSpectralRadius_splitting A hpos
  have hπEq_ne : πEq ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.zero_mulVec] at hu₀_eq; exact hu₀_ne hu₀_eq.symm
  have hπLt_ne : πLt ≠ 0 := fun h0 ↦ by
    have hMA_one : M * A = 1 := by simpa [show πEq = 1 by simpa [h0] using hsum] using hMA
    let w : Fin 2 → ℝ := ![-4, 1]
    have hw_ne : w ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [w] at this
    have hAw : A *ᵥ w = (1 / 4 : ℝ) • w := by
      ext i; fin_cases i <;>
        (simp only [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Fin.isValue, Pi.smul_apply, smul_eq_mul]; norm_num)
    have hMw : M *ᵥ w = (4 : ℝ) • w := by
      have h1 : M *ᵥ (A *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hMA_one, Matrix.one_mulVec]
      rw [hAw, Matrix.mulVec_smul] at h1
      simpa [smul_smul] using congrArg ((4 : ℝ) • ·) h1
    have h4_le := abs_le_realSpectralRadius_of_mulVec_eq_smul hw_ne hMw
    rw [hrad] at hMrad; norm_num at h4_le hMrad; linarith
  exact ⟨hnot_symm, hrad, hschur, hnorm_gt, πEq, πLt, M, u₀, hπEq_ne, hπLt_ne, hsum, hAlt,
    hMA, hMrad, hu₀_ne, hu₀_eq⟩

end FinTwoBenchmark

end Matrix
