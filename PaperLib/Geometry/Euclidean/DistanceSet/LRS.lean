/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.DistanceSet.Basic
public import PaperLib.Geometry.Euclidean.DistanceSet.PolynomialSpace
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Characteristic-Polynomial Integrality, Evaluation Matrices, and Polynomial Distance Bounds

Layer 3 infrastructure for the Larman–Rogers–Seidel / Nozaki algebraic-integer degree theorem and
the Delsarte–Bannai–Bannai–Stanton absolute bound for general $s$-distance sets in
finite-dimensional real inner product spaces:

1. **Characteristic-polynomial multiplicity bounds** (`Matrix` namespace): Relating the nullity of
   shifted matrix operators `(M + r • 1).mulVecLin` over any field `L` to divisibility by powers of
   `X - C (-r)` in `M.charpoly` via `LinearMap.finrank_eigenspace_le`, then deducing integrality
   over `ℤ` and degree bounds on `minpoly ℚ r` for integral matrices `A : Matrix ι ι ℤ` over any
   characteristic-zero field `L` without Galois theory (using `q^e * g` factorization and
   separability over `ℚ`).
2. **Evaluation matrices** (`EuclideanGeometry` namespace): Factoring `evalMatrix K pt g` through a
   finite-dimensional polynomial subspace `W ≤ MvPolynomial (Fin d) K` to bound `Fintype.card ι` by
   `Module.finrank K W + Module.finrank K (LinearMap.ker M.mulVecLin)`.
3. **General $s$-distance set bounds** (`Set` namespace): Proving finiteness and the
   Delsarte–Bannai–Bannai–Stanton cardinality bound
   $|X| \le \binom{d + s}{s} + \binom{d + s - 1}{s - 1}$ for sets with finitely many pairwise
   squared distances in any finite-dimensional real inner product space, together with a concrete
   planar equilateral witness.

## Main declarations

* `Matrix.pow_X_sub_C_finrank_ker_dvd_charpoly`,
  `Matrix.pow_X_sub_C_neg_finrank_ker_dvd_charpoly`: eigenvalue multiplicity divides the
  characteristic polynomial.
* `Matrix.isIntegral_and_natDegree_minpoly_mul_le_of_pow_dvd_charpoly`,
  `Matrix.isIntegral_and_natDegree_minpoly_le_of_pow_dvd_charpoly_real`: Galois-free integrality
  and minimal-polynomial degree bounds from repeated characteristic-polynomial roots.
* `EuclideanGeometry.evalMatrix`, `EuclideanGeometry.evalMatrix_card_le_finrank_ker_add_finrank`:
  point-evaluation matrix rank bound through a subspace `W`.
* `Set.finite_of_sqDistances_subset`, `Set.ncard_le_of_sqDistances_subset`,
  `Set.IsDistanceSet.ncard_le`: general finite-dimensional Euclidean $s$-distance set bounds.
* `EuclideanSpace.exists_isDistanceSet_equilateral`: nontrivial witness in
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Hiroshi Nozaki, *Bounds for sets with few distances distinct modulo a prime ideal*,
  arXiv:2203.04492 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

section MatrixCharpoly

namespace Matrix

section EigenspaceDiv

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L]

/-- The geometric multiplicity `(LinearMap.ker (M.mulVecLin - μ • id)).finrank` divides
`M.charpoly` as `(X - C μ) ^ dim ∣ M.charpoly` over any field `L`. -/
theorem pow_X_sub_C_finrank_ker_dvd_charpoly (M : Matrix ι ι L) (μ : L) :
    (Polynomial.X - Polynomial.C μ) ^
        Module.finrank L (LinearMap.ker (M.mulVecLin - μ • LinearMap.id)) ∣
      M.charpoly := by
  have hle : LinearMap.ker (M.mulVecLin - μ • LinearMap.id) ≤
      Module.End.eigenspace M.mulVecLin μ := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hv
    exact hv
  have hrank :
      Module.finrank L (LinearMap.ker (M.mulVecLin - μ • LinearMap.id)) ≤
        M.charpoly.rootMultiplicity μ := by
    calc
      Module.finrank L (LinearMap.ker (M.mulVecLin - μ • LinearMap.id))
        ≤ Module.finrank L (Module.End.eigenspace M.mulVecLin μ) := Submodule.finrank_mono hle
      _ ≤ M.mulVecLin.charpoly.rootMultiplicity μ := LinearMap.finrank_eigenspace_le M.mulVecLin μ
      _ = M.charpoly.rootMultiplicity μ := by rw [Matrix.charpoly_mulVecLin]
  exact dvd_trans (pow_dvd_pow _ hrank) (Polynomial.pow_rootMultiplicity_dvd M.charpoly μ)

/-- If a subspace `W` lies in the kernel of `(M + r • 1).mulVecLin`, then
`(X - C (-r)) ^ finrank L W ∣ M.charpoly`. -/
theorem pow_X_sub_C_neg_finrank_ker_dvd_charpoly {M : Matrix ι ι L} (r : L)
    {W : Submodule L (ι → L)} (hW : W ≤ LinearMap.ker (M + r • (1 : Matrix ι ι L)).mulVecLin) :
    (Polynomial.X - Polynomial.C (-r)) ^ Module.finrank L W ∣ M.charpoly := by
  have hle : W ≤ LinearMap.ker (M.mulVecLin - (-r) • LinearMap.id) := by
    intro v hv
    have hv0 := hW hv
    rw [LinearMap.mem_ker] at hv0 ⊢
    ext i
    have hvi := congrFun hv0 i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Pi.zero_apply] at hvi
    have hdiag : ∑ j : ι, (r * if i = j then (1 : L) else 0) * v j = r * v i := by
      simp [Finset.sum_ite_eq]
    rw [hdiag] at hvi
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, neg_mul,
      sub_neg_eq_add]
    exact hvi
  exact dvd_trans (pow_dvd_pow _ (Submodule.finrank_mono hle))
    (pow_X_sub_C_finrank_ker_dvd_charpoly M (-r))

end EigenspaceDiv

end Matrix

namespace Matrix

section Integrality

private lemma exists_pow_mul_not_dvd_field {K : Type*} [Field K] {q : Polynomial K}
    (hq : Irreducible q) :
    ∀ (n : ℕ) (p : Polynomial K), p ≠ 0 → p.natDegree ≤ n →
      ∃ (e : ℕ) (g : Polynomial K), p = q ^ e * g ∧ ¬ q ∣ g := by
  intro n
  induction n with
  | zero =>
    intro p hp hdeg
    refine ⟨0, p, by simp, fun hdvd ↦ ?_⟩
    have hq_pos : 0 < q.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hq)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hp
    omega
  | succ n ih =>
    intro p hp hdeg
    by_cases hdvd : q ∣ p
    · rcases hdvd with ⟨g, rfl⟩
      have hg0 : g ≠ 0 := right_ne_zero_of_mul hp
      have hq_pos : 0 < q.natDegree :=
        Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hq)
      have hg_deg : g.natDegree ≤ n := by
        have hmul := Polynomial.natDegree_mul hq.ne_zero hg0
        omega
      obtain ⟨e, r, hgr, hndvd⟩ := ih g hg0 hg_deg
      exact ⟨e + 1, r, by rw [hgr, pow_succ']; ring, hndvd⟩
    · exact ⟨0, p, by simp, hdvd⟩

private lemma algebraMap_rat_comp_int {L : Type*} [Field L] [CharZero L] :
    (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L :=
  RingHom.ext_int _ _

private lemma minpoly_rat_neg_natDegree {L : Type*} [Field L] [CharZero L] (r : L) :
    (minpoly ℚ (-r)).natDegree = (minpoly ℚ r).natDegree := by
  rw [minpoly.neg]
  rcases neg_one_pow_eq_or (Polynomial ℚ) (minpoly ℚ r).natDegree with h | h
  · rw [h, one_mul, Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X,
      mul_one]
  · rw [h, neg_mul, one_mul, Polynomial.natDegree_neg, Polynomial.natDegree_comp,
      Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]

/-- Galois-free integrality and degree-product bound: if `(X - C μ) ^ m` with `m > 0` divides
the characteristic polynomial of an integer matrix `A` over a characteristic-zero field `L`,
then `μ` is an algebraic integer (`IsIntegral ℤ μ`) and
`m * (minpoly ℚ μ).natDegree ≤ Fintype.card ι`. -/
theorem isIntegral_and_natDegree_minpoly_mul_le_of_pow_dvd_charpoly
    {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L] [CharZero L]
    (A : Matrix ι ι ℤ) {μ : L} {m : ℕ} (hm : 0 < m)
    (hdvd : (Polynomial.X - Polynomial.C μ) ^ m ∣ (A.map (Int.castRingHom L)).charpoly) :
    IsIntegral ℤ μ ∧ m * (minpoly ℚ μ).natDegree ≤ Fintype.card ι := by
  let pℤ : Polynomial ℤ := A.charpoly
  have hpℤ_monic : pℤ.Monic := Matrix.charpoly_monic A
  have hpℤ_map_L : pℤ.map (Int.castRingHom L) = (A.map (Int.castRingHom L)).charpoly :=
    (Matrix.charpoly_map A (Int.castRingHom L)).symm
  have hroot_L : (pℤ.map (Int.castRingHom L)).IsRoot μ := by
    rw [hpℤ_map_L, ← Polynomial.dvd_iff_isRoot]
    exact dvd_trans (dvd_pow_self _ hm.ne') hdvd
  have h_intℤ : IsIntegral ℤ μ :=
    ⟨pℤ, hpℤ_monic, by rw [Polynomial.eval₂_eq_eval_map]; exact hroot_L⟩
  let pℚ : Polynomial ℚ := pℤ.map (Int.castRingHom ℚ)
  have hpℚ_monic : pℚ.Monic := hpℤ_monic.map _
  have hpℚ_ne : pℚ ≠ 0 := hpℚ_monic.ne_zero
  have hpℚ_deg : pℚ.natDegree = Fintype.card ι := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Matrix.charpoly_natDegree_eq_dim]
  have hpℚ_map_L : pℚ.map (algebraMap ℚ L) = (A.map (Int.castRingHom L)).charpoly := by
    rw [← hpℤ_map_L, Polynomial.map_map, algebraMap_rat_comp_int]
  have h_intℚ : IsIntegral ℚ μ := by
    refine ⟨pℚ, hpℚ_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hpℚ_map_L, ← hpℤ_map_L]
    exact hroot_L
  let q : Polynomial ℚ := minpoly ℚ μ
  have hq_irred : Irreducible q := minpoly.irreducible h_intℚ
  obtain ⟨e, g, hpℚ_eq, hg_not_dvd⟩ :=
    exists_pow_mul_not_dvd_field hq_irred pℚ.natDegree pℚ hpℚ_ne le_rfl
  let qL : Polynomial L := q.map (algebraMap ℚ L)
  let gL : Polynomial L := g.map (algebraMap ℚ L)
  have hXsub_dvd_qL : Polynomial.X - Polynomial.C μ ∣ qL := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    have haev := minpoly.aeval ℚ μ
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at haev
  have hcop_qL_gL : IsCoprime qL gL :=
    (hq_irred.coprime_iff_not_dvd.mpr hg_not_dvd).map (Polynomial.mapRingHom (algebraMap ℚ L))
  have hcop_Xsub_gL : IsCoprime (Polynomial.X - Polynomial.C μ) gL := by
    obtain ⟨u₁, v₁, huv⟩ := hcop_qL_gL
    obtain ⟨w₁, hw₁⟩ := hXsub_dvd_qL
    exact ⟨u₁ * w₁, v₁, by rw [← huv, hw₁]; ring⟩
  have hpow_dvd_qLe : (Polynomial.X - Polynomial.C μ) ^ m ∣ qL ^ e := by
    have hA_fac : (A.map (Int.castRingHom L)).charpoly = qL ^ e * gL := by
      rw [← hpℚ_map_L, hpℚ_eq, Polynomial.map_mul, Polynomial.map_pow]
    rw [hA_fac] at hdvd
    exact (hcop_Xsub_gL.pow_left (m := m)).dvd_of_dvd_mul_right hdvd
  have hqL_sep : qL.Separable := (hq_irred.separable).map
  obtain ⟨s, hqL_eq⟩ := hXsub_dvd_qL
  have hXsub_not_dvd_s : ¬ (Polynomial.X - Polynomial.C μ) ∣ s := by
    rintro ⟨t, rfl⟩
    have hunit : IsUnit (Polynomial.X - Polynomial.C μ) :=
      Polynomial.isUnit_of_self_mul_dvd_separable hqL_sep ⟨t, by rw [hqL_eq]; ring⟩
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    simp at hdeg0
  have hcop_Xsub_s : IsCoprime (Polynomial.X - Polynomial.C μ) s :=
    (Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr hXsub_not_dvd_s
  have hpow_dvd_pow : (Polynomial.X - Polynomial.C μ) ^ m ∣
      (Polynomial.X - Polynomial.C μ) ^ e := by
    rw [hqL_eq, mul_pow] at hpow_dvd_qLe
    exact ((hcop_Xsub_s.pow_left (m := m)).pow_right (n := e)).dvd_of_dvd_mul_right hpow_dvd_qLe
  have hm_le_e : m ≤ e := by
    have hdeg := Polynomial.natDegree_le_of_dvd hpow_dvd_pow
      (pow_ne_zero e (Polynomial.X_sub_C_ne_zero μ))
    simpa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] using hdeg
  have he_deg : e * q.natDegree ≤ Fintype.card ι := by
    have hle := Polynomial.natDegree_le_of_dvd ⟨g, hpℚ_eq⟩ hpℚ_ne
    rwa [hpℚ_deg, Polynomial.natDegree_pow] at hle
  exact ⟨h_intℤ, (Nat.mul_le_mul_right _ hm_le_e).trans he_deg⟩

/-- Negated-eigenvalue corollary of
`Matrix.isIntegral_and_natDegree_minpoly_mul_le_of_pow_dvd_charpoly`: if
`(X - C (-r)) ^ m ∣ (A.map (Int.castRingHom L)).charpoly` with `m > 0`, then `r` is an algebraic
integer and `m * (minpoly ℚ r).natDegree ≤ Fintype.card ι`. -/
theorem isIntegral_and_natDegree_minpoly_mul_le_of_pow_dvd_charpoly_neg
    {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L] [CharZero L]
    (A : Matrix ι ι ℤ) {r : L} {m : ℕ} (hm : 0 < m)
    (hdvd : (Polynomial.X - Polynomial.C (-r)) ^ m ∣ (A.map (Int.castRingHom L)).charpoly) :
    IsIntegral ℤ r ∧ m * (minpoly ℚ r).natDegree ≤ Fintype.card ι := by
  obtain ⟨h_int, hdeg⟩ :=
    isIntegral_and_natDegree_minpoly_mul_le_of_pow_dvd_charpoly A hm hdvd
  refine ⟨?_, ?_⟩
  · simpa using h_int.neg
  · rwa [minpoly_rat_neg_natDegree] at hdeg

/-- Nozaki / Larman–Rogers–Seidel arithmetic integrality theorem: for `t > 0`, if an integer
matrix `A` has `-r` as a root of `(A.map (Int.castRingHom L)).charpoly` of multiplicity at least
`Fintype.card ι - N`, and `(N : ℝ) + ((N : ℝ) + 1) / (t : ℝ) ≤ (Fintype.card ι : ℝ)`, then `r`
is an algebraic integer of rational degree at most `t`. -/
theorem isIntegral_and_natDegree_minpoly_le_of_pow_dvd_charpoly_real
    {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L] [CharZero L]
    (A : Matrix ι ι ℤ) {r : L} {N t : ℕ} (ht : 0 < t)
    (hcard : (N : ℝ) + ((N : ℝ) + 1) / (t : ℝ) ≤ (Fintype.card ι : ℝ))
    (hdvd : (Polynomial.X - Polynomial.C (-r)) ^ (Fintype.card ι - N) ∣
      (A.map (Int.castRingHom L)).charpoly) :
    IsIntegral ℤ r ∧ (minpoly ℚ r).natDegree ≤ t := by
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hdiv_pos : (0 : ℝ) < ((N : ℝ) + 1) / (t : ℝ) := div_pos (by positivity) htR
  have hN_ltR : (N : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hN_lt : N < Fintype.card ι := Nat.cast_lt.mp hN_ltR
  have hm_pos : 0 < Fintype.card ι - N := Nat.sub_pos_of_lt hN_lt
  obtain ⟨hr_int, hm_deg⟩ :=
    isIntegral_and_natDegree_minpoly_mul_le_of_pow_dvd_charpoly_neg A hm_pos hdvd
  refine ⟨hr_int, ?_⟩
  have hmulR : ((N : ℝ) + 1) ≤ ((Fintype.card ι : ℝ) - (N : ℝ)) * (t : ℝ) := by
    rw [← div_le_iff₀ htR]
    linarith
  have hcast : ((Fintype.card ι - N : ℕ) : ℝ) = (Fintype.card ι : ℝ) - (N : ℝ) :=
    Nat.cast_sub hN_lt.le
  rw [← hcast] at hmulR
  have hmulN : N + 1 ≤ (Fintype.card ι - N) * t := by
    exact_mod_cast hmulR
  by_contra hgt
  push Not at hgt
  have h1 : (Fintype.card ι - N) * (t + 1) ≤ (Fintype.card ι - N) * (minpoly ℚ r).natDegree :=
    Nat.mul_le_mul_left _ hgt
  have h2 : (Fintype.card ι - N) * (t + 1) = (Fintype.card ι - N) * t + (Fintype.card ι - N) := by
    ring
  omega

end Integrality

end Matrix

end MatrixCharpoly

section EvaluationMatrix

namespace EuclideanGeometry

open MvPolynomial

/-- Point-evaluation matrix `(M_{i,j} = (g_j)(pt_i))` of a family of polynomials `g` at a family
of points `pt` in `K^d`. -/
noncomputable def evalMatrix (K : Type*) [CommSemiring K] {d : ℕ} {ι : Type*}
    (pt : ι → Fin d → K) (g : ι → MvPolynomial (Fin d) K) : Matrix ι ι K :=
  Matrix.of fun i j ↦ eval (pt i) (g j)

theorem evalMatrix_def (K : Type*) [CommSemiring K] {d : ℕ} {ι : Type*}
    (pt : ι → Fin d → K) (g : ι → MvPolynomial (Fin d) K) :
    evalMatrix K pt g = Matrix.of fun i j ↦ eval (pt i) (g j) := rfl

@[simp, grind =]
theorem evalMatrix_apply (K : Type*) [CommSemiring K] {d : ℕ} {ι : Type*}
    (pt : ι → Fin d → K) (g : ι → MvPolynomial (Fin d) K) (i j : ι) :
    evalMatrix K pt g i j = eval (pt i) (g j) := rfl

private noncomputable def evalPointsLin (K : Type*) [CommSemiring K] {d : ℕ} {ι : Type*}
    (pt : ι → Fin d → K) (W : Submodule K (MvPolynomial (Fin d) K)) : W →ₗ[K] (ι → K) where
  toFun p i := eval (pt i) p.val
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp [smul_eq_C_mul]

private noncomputable def coeffToSubmoduleLin {K : Type*} [CommSemiring K] {d : ℕ} {ι : Type*}
    [Fintype ι] {W : Submodule K (MvPolynomial (Fin d) K)} (g : ι → W) : (ι → K) →ₗ[K] W where
  toFun v := ∑ j : ι, v j • g j
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum, mul_smul]

/-- Rank-nullity bound for polynomial evaluation matrices: if all `g j` belong to a
finite-dimensional subspace `W ≤ MvPolynomial (Fin d) K`, then
`Fintype.card ι ≤ finrank K W + finrank K (ker (evalMatrix K pt g).mulVecLin)`. -/
theorem evalMatrix_card_le_finrank_ker_add_finrank {K : Type*} [Field K] {d : ℕ} {ι : Type*}
    [Fintype ι] (pt : ι → Fin d → K) (g : ι → MvPolynomial (Fin d) K)
    (W : Submodule K (MvPolynomial (Fin d) K)) [Module.Finite K W]
    (hg : ∀ j : ι, g j ∈ W) :
    Fintype.card ι ≤ Module.finrank K W +
      Module.finrank K (LinearMap.ker (evalMatrix K pt g).mulVecLin) := by
  classical
  let g' : ι → W := fun j ↦ ⟨g j, hg j⟩
  let Φ : (ι → K) →ₗ[K] (ι → K) := (evalPointsLin K pt W).comp (coeffToSubmoduleLin g')
  have hM : (evalMatrix K pt g).mulVecLin = Φ := by
    ext v i
    simp only [Φ, Matrix.mulVecLin_apply, Matrix.mulVec, LinearMap.comp_apply,
      evalPointsLin, coeffToSubmoduleLin, LinearMap.coe_mk, AddHom.coe_mk, g',
      evalMatrix_apply, map_sum, map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hrange : Module.finrank K (LinearMap.range Φ) ≤ Module.finrank K W := by
    have hsub : LinearMap.range Φ ≤ LinearMap.range (evalPointsLin K pt W) :=
      LinearMap.range_comp_le_range _ _
    exact (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le _)
  have hker : Module.finrank K (LinearMap.ker Φ) =
      Module.finrank K (LinearMap.ker (evalMatrix K pt g).mulVecLin) := by
    rw [hM]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_pi, hker] at hrn
  omega

end EuclideanGeometry

end EvaluationMatrix

section GeneralDistanceBound

namespace Set

open EuclideanGeometry MvPolynomial Module

private lemma card_le_bbs_of_finset_euclidean {d : ℕ} {F : Finset (EuclideanSpace ℝ (Fin d))}
    {S : Finset ℝ} (hS0 : ∀ a ∈ S, a ≠ 0)
    (hdist : (F : Set (EuclideanSpace ℝ (Fin d))).sqDistances ⊆ (S : Set ℝ)) :
    F.card ≤ (d + S.card).choose S.card + (d + S.card - 1).choose (S.card - 1) := by
  classical
  let f : F → distancePolySpace ℝ d S.card := fun x ↦
    ⟨∏ a ∈ S, (∑ i : Fin d, (X i - C (x.val i)) ^ 2 - C a),
      prod_sqDiff_sub_C_mem_distancePolySpace d (fun i ↦ x.val i) (fun a ↦ a) S⟩
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc y
    have hpoly : ∑ x : F, c x • (f x).val = 0 := by
      have h0 := congrArg Subtype.val hc
      simpa using h0
    have hev := congrArg (eval (fun i ↦ y.val i)) hpoly
    simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, map_zero] at hev
    have heval_xy : ∀ x : F, eval (fun i ↦ y.val i) (f x).val =
        ∏ a ∈ S, (‖y.val - x.val‖ ^ 2 - a) := fun x ↦ by
      simp only [f, map_prod, map_sub, eval_C]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have hevs : eval (fun i ↦ y.val i) (∑ i : Fin d, (X i - C (x.val i)) ^ 2) =
          ‖y.val - x.val‖ ^ 2 := by
        simpa [RingHom.id_apply] using
          eval_sqDiff_of_euclideanSpace ℝ (RingHom.id ℝ) x.val y.val
      rw [hevs]
    simp_rw [heval_xy] at hev
    rw [Finset.sum_eq_single y] at hev
    · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_sub] at hev
      have hprod_ne : (∏ a ∈ S, -a) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun a ha ↦ neg_ne_zero.mpr (hS0 a ha)
      exact (mul_eq_zero.mp hev).resolve_right hprod_ne
    · intro x _ hxy
      have hmem : ‖y.val - x.val‖ ^ 2 ∈ (S : Set ℝ) := by
        refine hdist ⟨y.val, y.property, x.val, x.property, fun h ↦ hxy (Subtype.ext h.symm), ?_⟩
        rw [dist_eq_norm]
      have hprod0 : ∏ a ∈ S, (‖y.val - x.val‖ ^ 2 - a) = 0 :=
        Finset.prod_eq_zero (Finset.mem_coe.mp hmem) (sub_self _)
      rw [hprod0, mul_zero]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  have hpos_fin : 0 < finrank ℝ (distancePolySpace ℝ d S.card) := by
    rw [finrank_distancePolySpace ℝ d S.card]
    split_ifs
    · exact Nat.one_pos
    · exact Nat.add_pos_left (Nat.choose_pos (Nat.le_add_left _ _)) _
  have : Module.Finite ℝ (distancePolySpace ℝ d S.card) :=
    Module.finite_of_finrank_pos hpos_fin
  have hle_fin : F.card ≤ finrank ℝ (distancePolySpace ℝ d S.card) := by
    simpa [Fintype.card_coe] using hli.fintype_card_le_finrank
  exact hle_fin.trans (finrank_distancePolySpace_le ℝ d S.card)

private lemma card_le_bbs_of_finset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Finset E} {S : Finset ℝ} (hS0 : ∀ a ∈ S, a ≠ 0)
    (hdist : (F : Set E).sqDistances ⊆ (S : Set ℝ)) :
    F.card ≤ (finrank ℝ E + S.card).choose S.card +
      (finrank ℝ E + S.card - 1).choose (S.card - 1) := by
  classical
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  rw [← Finset.card_image_of_injective F e.injective]
  refine card_le_bbs_of_finset_euclidean hS0 ?_
  rw [Finset.coe_image, sqDistances_image_isometry e.isometry]
  exact hdist

/-- Any subset `X` of a finite-dimensional real inner product space whose pairwise squared
distances lie in a finite set `S` is finite. -/
theorem finite_of_sqDistances_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {S : Finset ℝ} (hS : X.sqDistances ⊆ (S : Set ℝ)) :
    X.Finite := by
  classical
  let S' : Finset ℝ := S.filter (· ≠ 0)
  have hS'0 : ∀ a ∈ S', a ≠ 0 := fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hSX : X.sqDistances ⊆ (S' : Set ℝ) := by
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_coe.mp (hS ⟨x, hx, y, hy, hxy, rfl⟩), ?_⟩
    exact pow_ne_zero 2 (dist_ne_zero.mpr hxy)
  by_contra hinf
  set B : ℕ := (finrank ℝ E + S'.card).choose S'.card +
    (finrank ℝ E + S'.card - 1).choose (S'.card - 1)
  obtain ⟨F, hFX, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
  have hle := card_le_bbs_of_finset hS'0 ((sqDistances_mono hFX).trans hSX)
  omega

/-- **Delsarte–Bannai–Bannai–Stanton bound** for any subset `X` of a finite-dimensional real inner
product space whose pairwise squared distances lie in a finite set `S`:
`|X| ≤ (d + |S| choose |S|) + (d + |S| - 1 choose |S| - 1)`. -/
theorem ncard_le_of_sqDistances_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {S : Finset ℝ} (hS : X.sqDistances ⊆ (S : Set ℝ)) :
    X.ncard ≤ (finrank ℝ E + S.card).choose S.card +
      (finrank ℝ E + S.card - 1).choose (S.card - 1) := by
  classical
  let S' : Finset ℝ := S.filter (· ≠ 0)
  have hS'0 : ∀ a ∈ S', a ≠ 0 := fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hSX : X.sqDistances ⊆ (S' : Set ℝ) := by
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_coe.mp (hS ⟨x, hx, y, hy, hxy, rfl⟩), ?_⟩
    exact pow_ne_zero 2 (dist_ne_zero.mpr hxy)
  have hXfin := finite_of_sqDistances_subset hS
  rw [Set.ncard_eq_toFinset_card X hXfin]
  have hF : (hXfin.toFinset : Set E).sqDistances ⊆ (S' : Set ℝ) := by
    simpa [Set.Finite.coe_toFinset] using hSX
  refine (card_le_bbs_of_finset hS'0 hF).trans ?_
  have hcard_le : S'.card ≤ S.card := Finset.card_filter_le _ _
  have h1 : (finrank ℝ E + S'.card).choose S'.card ≤ (finrank ℝ E + S.card).choose S.card := by
    rw [Nat.add_comm (finrank ℝ E) S'.card, Nat.choose_symm_add,
      Nat.add_comm (finrank ℝ E) S.card, Nat.choose_symm_add]
    exact Nat.choose_le_choose _ (by omega)
  have h2 : (finrank ℝ E + S'.card - 1).choose (S'.card - 1) ≤
      (finrank ℝ E + S.card - 1).choose (S.card - 1) := by
    by_cases hS' : S'.card = 0
    · simp only [hS', Nat.zero_sub, Nat.choose_zero_right]
      by_cases hS0 : S.card = 0
      · simp [hS0]
      · exact Nat.choose_pos (by omega)
    · rw [Nat.add_sub_assoc (Nat.pos_of_ne_zero hS'), Nat.add_comm (finrank ℝ E),
        Nat.choose_symm_add, Nat.add_sub_assoc (by omega : 0 < S.card),
        Nat.add_comm (finrank ℝ E), Nat.choose_symm_add]
      exact Nat.choose_le_choose _ (by omega)
  exact Nat.add_le_add h1 h2

/-- **Delsarte–Bannai–Bannai–Stanton bound** for an $s$-distance set `X` in any
finite-dimensional real inner product space:
`|X| ≤ (d + s choose s) + (d + s - 1 choose s - 1)`. -/
theorem IsDistanceSet.ncard_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {s : ℕ} (hX : X.IsDistanceSet s) :
    X.ncard ≤ (finrank ℝ E + s).choose s + (finrank ℝ E + s - 1).choose (s - 1) := by
  classical
  have hsq_fin : X.sqDistances.Finite := hX.1.sqDistances_finite
  have hsub : X.sqDistances ⊆ (hsq_fin.toFinset : Set ℝ) := by
    simp [Set.Finite.coe_toFinset]
  have hcard : hsq_fin.toFinset.card = s := by
    rw [← Set.ncard_eq_toFinset_card X.sqDistances hsq_fin]
    exact hX.2
  simpa [hcard] using ncard_le_of_sqDistances_subset hsub

end Set

end GeneralDistanceBound

section Witness

namespace EuclideanSpace

private noncomputable def equilateralPt (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  match k with
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[1 / 2, Real.sqrt 3 / 2]

/-- Nontrivial witness in `EuclideanSpace ℝ (Fin 2)`: the vertices
`{(0, 0), (1, 0), (1 / 2, √3 / 2)}` of the unit equilateral triangle form a genuine finite
`1`-distance set (`D(X) = {1}`) of cardinality `3`, satisfying the Delsarte–Bannai–Bannai–Stanton
bound `3 ≤ (2 + 1 choose 1) + (2 choose 0)`. -/
theorem exists_isDistanceSet_equilateral :
    ∃ X : Set (EuclideanSpace ℝ (Fin 2)),
      X = {!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]} ∧
        X.IsDistanceSet 1 ∧ X.sqDistances = {1} ∧ X.ncard = 3 ∧
        X.ncard ≤ (2 + 1).choose 1 + (2 + 1 - 1).choose (1 - 1) := by
  classical
  have hinj : Function.Injective equilateralPt := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
      simp [equilateralPt] at h0 h1
  have hdist : ∀ a b : Fin 3, a ≠ b →
      dist (equilateralPt a) (equilateralPt b) ^ 2 = 1 := by
    intro a b hab
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (simp [equilateralPt]; done)
      | (simp [equilateralPt]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.range equilateralPt
  have hrange : X = {!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]} := by
    ext x
    simp only [X, Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, equilateralPt]
    tauto
  have hsq : X.sqDistances = {1} := by
    ext r
    simp only [Set.mem_sqDistances_iff, Set.mem_singleton_iff, X, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab, rfl⟩
      exact hdist a b (fun h ↦ hab (congrArg equilateralPt h))
    · rintro rfl
      exact ⟨equilateralPt 0, ⟨0, rfl⟩, equilateralPt 1, ⟨1, rfl⟩,
        fun h ↦ absurd (hinj h) (by decide), hdist 0 1 (by decide)⟩
  have hcard : X.ncard = 3 := by
    simpa [X, Fintype.card_fin] using Set.ncard_range_of_injective hinj
  have hle : X.ncard ≤ (2 + 1).choose 1 + (2 + 1 - 1).choose (1 - 1) := by
    rw [hcard]
    decide
  exact ⟨X, hrange, ⟨Set.finite_range _, by rw [hsq, Set.ncard_singleton]⟩, hsq, hcard, hle⟩

end EuclideanSpace

end Witness
