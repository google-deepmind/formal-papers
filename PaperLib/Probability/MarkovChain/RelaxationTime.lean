module

public import PaperLib.Probability.MarkovChain.FiniteMixing

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Relaxation Time, Spectral Decomposition, and Mixing-Time Bounds

Spectral decomposition of reversible finite-state Markov chains on $\mathbf{1}^{\perp_\pi}$,
second eigenvalue and lazy-chain spectral gap formulas, $\ell^2(\pi)$ contraction, and sharp
relaxation-time mixing bounds ($\tau_{\mathrm{rel}} = 1 / \gamma_*$).

## Main declarations

* `ProbabilityTheory`: `log_one_add_ge_sub_half_sq`, `half_le_log_two`, `IsProbDist.inf'_le_one`,
  `IsProbDist.inf'_le_half`, `IsProbDist.pos_of_isIrreducible_of_isStationaryMeasure`.
* `Matrix`: `sqrtVec`, `meanZeroSubmodule`, `symmetrizedMarkovRestrict`, `meanZeroEigenvalues`,
  `meanZeroEigenvectorBasis`, `secondEigenvalue`, `pointwiseTestFun`,
  `secondEigenvalueAbs_eq_sup'_abs_meanZeroEigenvalues`, `absSpectralGap_lazyChain`,
  `l2Inner_pow_mulVec_le`, `tvDistVec_pow_row_le_sqrt_sub`, `maxTvDist_le_half_sqrt_sub_div_inf'`,
  `relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime`,
  `mixingTime_le_relaxationTime_mul_log_inv_mul`, `sq_mixingTime_half_div_le_log_add_log_sq_div`.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset

namespace ProbabilityTheory

/-! ### 1. Analytic and probability helpers -/

/-- Second-order lower bound on the logarithm: $x - x^2 / 2 \le \log(1 + x)$ for all $x \ge 0$. -/
theorem log_one_add_ge_sub_half_sq {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hg (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g (t ^ 2 / (1 + t)) t := by
    have h1 : 0 < 1 + t := by linarith
    convert (((hasDerivAt_id' t).const_add (1 : ℝ)).log h1.ne').sub
      ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)) using 1
    simp only [Nat.reduceSub, pow_one]; field_simp [h1.ne']; ring
  have h0x := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht0 : (0 : ℝ) ≤ t := interior_subset ht
      rw [(hg t ht0).deriv]; positivity) Set.self_mem_Ici hx hx
  dsimp only [g] at h0x; norm_num at h0x; linarith

/-- Elementary numerical bound $1 / 2 \le \log 2$. -/
lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]

/-- Every entry minimum of a finite probability distribution is at most $1$. -/
lemma IsProbDist.inf'_le_one {S : Type*} [Fintype S] [Nonempty S] {π : S → ℝ}
    (hπ : IsProbDist π) : univ.inf' univ_nonempty π ≤ 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  exact (inf'_le π (mem_univ x₀)).trans
    ((single_le_sum (fun x _ ↦ hπ.nonneg x) (mem_univ x₀)).trans_eq hπ.sum_eq_one)

/-- On a nontrivial finite space, any probability distribution has minimum entry $\le 1 / 2$. -/
theorem IsProbDist.inf'_le_half {S : Type*} [Fintype S] [Nontrivial S] {π : S → ℝ}
    (hπ : IsProbDist π) : univ.inf' univ_nonempty π ≤ 1 / 2 := by
  have hcard : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.one_lt_card
  have hsum : ∑ _x : S, univ.inf' univ_nonempty π ≤ ∑ x : S, π x :=
    sum_le_sum fun x _ ↦ inf'_le π (mem_univ x)
  rw [sum_const, card_univ, nsmul_eq_mul, hπ.sum_eq_one] at hsum
  nlinarith [le_inf' univ_nonempty π fun x _ ↦ hπ.nonneg x]

/-- A stationary probability distribution of an irreducible matrix is strictly positive. -/
theorem IsProbDist.pos_of_isIrreducible_of_isStationaryMeasure {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hIrr : P.IsIrreducible)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) : ∀ x : S, 0 < π x :=
  have : Nonempty S := hπ.nonempty
  hIrr.transpose.pos_of_mulVec_eq_smul hπ.nonneg
    (fun h0 ↦ by have := hπ.sum_eq_one; simp [h0] at this)
    (by rw [Matrix.mulVec_transpose, one_smul]; exact hstat)

end ProbabilityTheory

namespace Matrix
open scoped RealInnerProductSpace
open ProbabilityTheory

/-! ### 2. Mean-zero orthogonal complement and spectral decomposition -/

section SqrtVecBase
variable {S : Type*}
/-- Coordinatewise square-root vector $\sqrt{\pi} \in \mathrm{EuclideanSpace}\ \mathbb{R}\ S$. -/
noncomputable def sqrtVec (π : S → ℝ) : EuclideanSpace ℝ S := WithLp.toLp 2 (fun x : S ↦ √(π x))

lemma sqrtVec_def (π : S → ℝ) : sqrtVec π = WithLp.toLp 2 (fun x : S ↦ √(π x)) := rfl

@[simp, grind =] lemma sqrtVec_apply (π : S → ℝ) (x : S) : sqrtVec π x = √(π x) := rfl
end SqrtVecBase
section MeanZeroSubmodule
variable {S : Type*} [Fintype S]
lemma inner_sqrtVec_self {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) :
    ⟪sqrtVec π, sqrtVec π⟫ = ∑ x : S, π x := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, sqrtVec_apply]
  exact sum_congr rfl fun x _ ↦ Real.mul_self_sqrt (hπ x)

lemma norm_sqrtVec_eq_one {π : S → ℝ} (hπ : IsProbDist π) : ‖sqrtVec π‖ = 1 := by
  have hsq : ‖sqrtVec π‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_sqrtVec_self hπ.nonneg, hπ.sum_eq_one]
  nlinarith [norm_nonneg (sqrtVec π)]

lemma sqrtVec_ne_zero {π : S → ℝ} (hπ : IsProbDist π) : sqrtVec π ≠ 0 :=
  fun h ↦ by have := norm_sqrtVec_eq_one hπ; simp [h] at this

/-- Orthogonal complement of $\mathbb{R} \cdot \sqrt{\pi}$ in `EuclideanSpace ℝ S`. -/
noncomputable def meanZeroSubmodule (π : S → ℝ) : Submodule ℝ (EuclideanSpace ℝ S) :=
  (ℝ ∙ sqrtVec π)ᗮ

lemma meanZeroSubmodule_def (π : S → ℝ) : meanZeroSubmodule π = (ℝ ∙ sqrtVec π)ᗮ := rfl

@[simp, grind =] lemma mem_meanZeroSubmodule_iff {π : S → ℝ} {v : EuclideanSpace ℝ S} :
    v ∈ meanZeroSubmodule π ↔ ⟪sqrtVec π, v⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

lemma mem_meanZeroSubmodule_iff_sum {π : S → ℝ} {v : EuclideanSpace ℝ S} :
    v ∈ meanZeroSubmodule π ↔ ∑ x : S, √(π x) * v x = 0 := by
  rw [mem_meanZeroSubmodule_iff, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, sqrtVec_apply, mul_comm]

lemma l2Inner_eq_inner_mul_sqrt {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f g : S → ℝ) :
    l2Inner π f g = ⟪(WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ S),
      (WithLp.toLp 2 (fun x ↦ √(π x) * g x) : EuclideanSpace ℝ S)⟫ := by
  rw [l2Inner_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact sum_congr rfl fun x _ ↦ by
    simp only [star_trivial]; conv_lhs => rw [← Real.mul_self_sqrt (hπ x)]
    ring

lemma mem_meanZeroSubmodule_mul_sqrt_iff {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) :
    (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ S) ∈ meanZeroSubmodule π ↔
      l2Inner π f (fun _ ↦ 1) = 0 := by
  rw [mem_meanZeroSubmodule_iff_sum, l2Inner_def]
  suffices (∑ x : S, √(π x) * (√(π x) * f x)) = ∑ x : S, π x * (f x * 1) by simp [this]
  exact sum_congr rfl fun x _ ↦ by rw [mul_one, ← mul_assoc, Real.mul_self_sqrt (hπ x)]

/-- Codimension-1 dimension identity for `meanZeroSubmodule π` when $\pi$ is a probability law. -/
theorem finrank_meanZeroSubmodule {π : S → ℝ} (hπ : IsProbDist π) :
    Module.finrank ℝ (meanZeroSubmodule π) + 1 = Fintype.card S := by
  have hsum := (ℝ ∙ sqrtVec π).finrank_add_finrank_orthogonal
  rwa [finrank_span_singleton (sqrtVec_ne_zero hπ), finrank_euclideanSpace, add_comm] at hsum

/-- On a nontrivial finite state space, `meanZeroSubmodule π` has positive dimension. -/
theorem finrank_meanZeroSubmodule_pos [Nontrivial S] {π : S → ℝ} (hπ : IsProbDist π) :
    0 < Module.finrank ℝ (meanZeroSubmodule π) := by
  have := Fintype.one_lt_card (α := S); have := finrank_meanZeroSubmodule hπ; omega

lemma meanZeroFin_nonempty [Nontrivial S] {π : S → ℝ} (hπ : IsProbDist π) :
    (univ : Finset (Fin (Module.finrank ℝ (meanZeroSubmodule π)))).Nonempty :=
  univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (finrank_meanZeroSubmodule_pos hπ))
end MeanZeroSubmodule

section SpectralDecomp
variable {S : Type*} [Fintype S]
lemma symmetrizedMarkov_mulVec_sqrt {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : ∀ x, 0 < π x) :
    symmetrizedMarkov P π *ᵥ (fun x ↦ √(π x)) = fun x ↦ √(π x) := by
  have h1 : P *ᵥ (fun _ : S ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : S ↦ (1 : ℝ)) := by
    ext x; simp [mulVec, dotProduct, hP.row_sum x]
  simpa using (mulVec_eq_smul_iff_symmetrizedMarkov hπ (fun _ ↦ 1) 1).mp h1
variable [DecidableEq S]
private lemma charpoly_toEuclideanLin (A : Matrix S S ℝ) :
    A.toEuclideanLin.charpoly = A.charpoly := by
  rw [← LinearMap.charpoly_toMatrix A.toEuclideanLin (EuclideanSpace.basisFun S ℝ).toBasis]
  congr 1; ext i j
  simp [LinearMap.toMatrix_apply, toLpLin_apply, EuclideanSpace.basisFun_apply, mulVec_single]

private lemma isRoot_mul_prod_of_mem {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (f : ι → K) (j : ι) : ((Polynomial.X - Polynomial.C 1) *
      ∏ i : ι, (Polynomial.X - Polynomial.C (f i))).IsRoot (f j) := by
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, prod_eq_zero_iff, sub_eq_zero]
  exact Or.inr ⟨j, mem_univ j, rfl⟩

private lemma isRoot_or_mult_iff_exists_eq {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {q : Polynomial K} (f : ι → K) (μ : K)
    (hq : q = (Polynomial.X - Polynomial.C 1) * ∏ j : ι, (Polynomial.X - Polynomial.C (f j))) :
    ((μ ≠ 1 ∧ q.IsRoot μ) ∨ (μ = 1 ∧ 2 ≤ q.rootMultiplicity 1)) ↔ ∃ j : ι, f j = μ := by
  classical
  subst hq; let p : Polynomial K := ∏ j : ι, (Polynomial.X - Polynomial.C (f j))
  have hp0 : p ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hq0 : (Polynomial.X - Polynomial.C 1) * p ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hp0
  have hp_root (x : K) : p.IsRoot x ↔ ∃ j : ι, f j = x := by
    simp only [p, Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, prod_eq_zero_iff, sub_eq_zero, mem_univ, true_and]
    exact exists_congr fun _ ↦ eq_comm
  have hrm : ((Polynomial.X - Polynomial.C 1) * p).rootMultiplicity 1 = 1 + p.rootMultiplicity 1 :=
    by rw [Polynomial.rootMultiplicity_mul hq0, Polynomial.rootMultiplicity_X_sub_C]; simp
  refine ⟨?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · rintro (⟨hne, hr⟩ | ⟨rfl, hm⟩)
    · rw [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
      exact (hp_root μ).mp (hr.resolve_left hne)
    · rw [hrm] at hm; exact (hp_root 1).mp ((Polynomial.rootMultiplicity_pos hp0).mp (by omega))
  · subst hj; by_cases h1 : f j = 1
    · refine Or.inr ⟨h1, ?_⟩; rw [hrm]
      have := (Polynomial.rootMultiplicity_pos hp0).mpr ((hp_root 1).mpr ⟨j, h1⟩); omega
    · exact Or.inl ⟨h1, isRoot_mul_prod_of_mem f j⟩
section SymmRestrict
variable {P : Matrix S S ℝ} {π : S → ℝ}
lemma toEuclideanLin_symmetrizedMarkov_sqrtVec (hP : IsStochasticMatrix P) (hπ : ∀ x, 0 < π x) :
    (symmetrizedMarkov P π).toEuclideanLin (sqrtVec π) = sqrtVec π := by
  ext x; simpa [toLpLin_apply, sqrtVec_def] using congrFun (symmetrizedMarkov_mulVec_sqrt hP hπ) x

lemma symmetrizedMarkov_mapsTo_meanZeroSubmodule (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) :
    ∀ v ∈ meanZeroSubmodule π,
      (symmetrizedMarkov P π).toEuclideanLin v ∈ meanZeroSubmodule π := fun v hv ↦ by
  have hsymm : (symmetrizedMarkov P π).toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_iff_isSymm.mpr (isSymm_symmetrizedMarkov hrev hπ))
  rw [mem_meanZeroSubmodule_iff, ← hsymm (sqrtVec π) v,
    toEuclideanLin_symmetrizedMarkov_sqrtVec hP hπ]
  exact mem_meanZeroSubmodule_iff.mp hv

/-- Restriction of `(symmetrizedMarkov P π).toEuclideanLin` to `meanZeroSubmodule π`. -/
noncomputable def symmetrizedMarkovRestrict (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) :
    meanZeroSubmodule π →ₗ[ℝ] meanZeroSubmodule π :=
  (symmetrizedMarkov P π).toEuclideanLin.restrict
    (symmetrizedMarkov_mapsTo_meanZeroSubmodule hP hrev hπ)

@[simp, grind =] lemma coe_symmetrizedMarkovRestrict_apply (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (v : meanZeroSubmodule π) :
    ((symmetrizedMarkovRestrict hP hrev hπ v : meanZeroSubmodule π) : EuclideanSpace ℝ S) =
      (symmetrizedMarkov P π).toEuclideanLin (v : EuclideanSpace ℝ S) := rfl

/-- The restriction of `symmetrizedMarkov P π` to `meanZeroSubmodule π` is symmetric. -/
theorem isSymmetric_symmetrizedMarkovRestrict (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) :
    (symmetrizedMarkovRestrict hP hrev hπ).IsSymmetric :=
  (isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_iff_isSymm.mpr (isSymm_symmetrizedMarkov hrev hπ))).restrict_invariant
    (symmetrizedMarkov_mapsTo_meanZeroSubmodule hP hrev hπ)

/-- Real eigenvalues of `symmetrizedMarkov P π` restricted to `meanZeroSubmodule π`. -/
noncomputable def meanZeroEigenvalues (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) :
    Fin (Module.finrank ℝ (meanZeroSubmodule π)) → ℝ :=
  (isSymmetric_symmetrizedMarkovRestrict hP hrev hπ).eigenvalues rfl

/-- Orthonormal eigenbasis of `symmetrizedMarkov P π` restricted to `meanZeroSubmodule π`. -/
noncomputable def meanZeroEigenvectorBasis (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) :
    OrthonormalBasis (Fin (Module.finrank ℝ (meanZeroSubmodule π))) ℝ (meanZeroSubmodule π) :=
  (isSymmetric_symmetrizedMarkovRestrict hP hrev hπ).eigenvectorBasis rfl

lemma apply_meanZeroEigenvectorBasis (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    symmetrizedMarkovRestrict hP hrev hπ (meanZeroEigenvectorBasis hP hrev hπ j) =
      meanZeroEigenvalues hP hrev hπ j • meanZeroEigenvectorBasis hP hrev hπ j :=
  (isSymmetric_symmetrizedMarkovRestrict hP hrev hπ).apply_eigenvectorBasis rfl j

lemma mulVec_meanZeroEigenvectorBasis (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    symmetrizedMarkov P π *ᵥ ⇑(meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) =
      meanZeroEigenvalues hP hrev hπ j •
        ⇑(meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) := by
  have h := congrArg (fun u : meanZeroSubmodule π ↦ (u : EuclideanSpace ℝ S))
    (apply_meanZeroEigenvectorBasis hP hrev hπ j)
  ext x; simpa [coe_symmetrizedMarkovRestrict_apply, toLpLin_apply] using
    congrArg (fun v : EuclideanSpace ℝ S ↦ v x) h

private lemma charpoly_eq_X_sub_one_mul_charpoly_restrict (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    P.charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (symmetrizedMarkovRestrict hP hrev hπ).charpoly := by
  rw [← charpoly_symmetrizedMarkov hπ, ← charpoly_toEuclideanLin]
  set V : Submodule ℝ (EuclideanSpace ℝ S) := ℝ ∙ sqrtVec π
  have hcompl : IsCompl V (meanZeroSubmodule π) := meanZeroSubmodule_def π ▸ V.isCompl_orthogonal
  let e : (V × meanZeroSubmodule π) ≃ₗ[ℝ] EuclideanSpace ℝ S :=
    Submodule.prodEquivOfIsCompl V (meanZeroSubmodule π) hcompl
  have hconj : e.conj (LinearMap.id.prodMap (symmetrizedMarkovRestrict hP hrev hπ)) =
      (symmetrizedMarkov P π).toEuclideanLin := by
    apply LinearMap.ext; intro x; obtain ⟨⟨v, w⟩, rfl⟩ := e.surjective x
    have hv : (symmetrizedMarkov P π).toEuclideanLin (v : EuclideanSpace ℝ S) = v := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.property
      rw [← hc, map_smul, toEuclideanLin_symmetrizedMarkov_sqrtVec hP hπ]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_apply]
    dsimp only [e]
    rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl', map_add, hv,
      coe_symmetrizedMarkovRestrict_apply]
  rw [← hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]; congr 1
  let bV : Module.Basis (Fin 1) ℝ V := (Module.Basis.singleton (Fin 1) ℝ).map
    (LinearEquiv.ofFinrankEq ℝ V
      (by rw [Module.finrank_self, finrank_span_singleton (sqrtVec_ne_zero hπ_prob)]))
  rw [← LinearMap.charpoly_toMatrix LinearMap.id bV, LinearMap.toMatrix_id,
    ← Matrix.diagonal_one, charpoly_diagonal]; simp

/-- Characteristic polynomial factorization $p_P(X) = (X - 1) \prod_j (X - \lambda_j)$. -/
theorem charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    P.charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) *
      ∏ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        (Polynomial.X - Polynomial.C (meanZeroEigenvalues hP hrev hπ j)) := by
  rw [charpoly_eq_X_sub_one_mul_charpoly_restrict hP hrev hπ_prob hπ,
    (isSymmetric_symmetrizedMarkovRestrict hP hrev hπ).charpoly_eq rfl]; rfl

private lemma charpoly_map_complex_eq_prod (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    (P.map Complex.ofReal).charpoly = (Polynomial.X - Polynomial.C (1 : ℂ)) *
      ∏ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        (Polynomial.X - Polynomial.C (meanZeroEigenvalues hP hrev hπ j : ℂ)) := by
  rw [show (P.map Complex.ofReal).charpoly = P.charpoly.map Complex.ofRealHom from
      Matrix.charpoly_map P Complex.ofRealHom,
    charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hP hrev hπ_prob hπ]
  simp [Polynomial.map_mul, Polynomial.map_prod]

lemma meanZeroEigenvalues_mem_spectrum_real (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    meanZeroEigenvalues hP hrev hπ j ∈ spectrum ℝ P := by
  rw [mem_spectrum_iff_isRoot_charpoly,
    charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hP hrev hπ_prob hπ]
  exact isRoot_mul_prod_of_mem _ j

lemma abs_meanZeroEigenvalues_le_one (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    |meanZeroEigenvalues hP hrev hπ j| ≤ 1 := by
  have hmem : (meanZeroEigenvalues hP hrev hπ j : ℂ) ∈ spectrum ℂ (P.map Complex.ofReal) := by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map_complex_eq_prod hP hrev hπ_prob hπ]
    exact isRoot_mul_prod_of_mem (fun i ↦ (meanZeroEigenvalues hP hrev hπ i : ℂ)) j
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    norm_le_one_of_mem_spectrum_of_isStochasticMatrix hP hmem

lemma abs_meanZeroEigenvalues_le_secondEigenvalueAbs (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    |meanZeroEigenvalues hP hrev hπ j| ≤ P.secondEigenvalueAbs := by
  have hcond := (isRoot_or_mult_iff_exists_eq (fun i ↦ (meanZeroEigenvalues hP hrev hπ i : ℂ))
    (meanZeroEigenvalues hP hrev hπ j : ℂ)
    (charpoly_map_complex_eq_prod hP hrev hπ_prob hπ)).mpr ⟨j, rfl⟩
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    (secondEigenvalueAbs_le_iff (secondEigenvalueAbs_nonneg P)).mp le_rfl _ hcond

lemma secondEigenvalueAbs_eq_zero_of_subsingleton [Subsingleton S] (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    P.secondEigenvalueAbs = 0 := by
  have hcard : Fintype.card S ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ‹_›
  have hdim : Module.finrank ℝ (meanZeroSubmodule π) = 0 := by
    have := finrank_meanZeroSubmodule hπ_prob; omega
  refine le_antisymm ((secondEigenvalueAbs_le_iff le_rfl).mpr fun μ hcond ↦ ?_)
    (secondEigenvalueAbs_nonneg P)
  obtain ⟨j, _⟩ := (isRoot_or_mult_iff_exists_eq
    (fun i ↦ (meanZeroEigenvalues hP hrev hπ i : ℂ)) μ
    (charpoly_map_complex_eq_prod hP hrev hπ_prob hπ)).mp hcond
  exact absurd j.isLt (by omega)

/-- On a nontrivial finite space, $\lambda_*(P) = \max_j |\lambda_j|$ on `meanZeroSubmodule π`. -/
theorem secondEigenvalueAbs_eq_sup'_abs_meanZeroEigenvalues [Nontrivial S]
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) : P.secondEigenvalueAbs = univ.sup' (meanZeroFin_nonempty hπ_prob)
      (fun j ↦ |meanZeroEigenvalues hP hrev hπ j|) := by
  refine le_antisymm ?_ (sup'_le _ _ fun j _ ↦
    abs_meanZeroEigenvalues_le_secondEigenvalueAbs hP hrev hπ_prob hπ j)
  obtain ⟨j₀, hj₀⟩ := meanZeroFin_nonempty hπ_prob
  refine (secondEigenvalueAbs_le_iff ((abs_nonneg _).trans
    (le_sup' (fun i ↦ |meanZeroEigenvalues hP hrev hπ i|) hj₀))).mpr fun μ hcond ↦ ?_
  obtain ⟨j, rfl⟩ := (isRoot_or_mult_iff_exists_eq
    (fun i ↦ (meanZeroEigenvalues hP hrev hπ i : ℂ)) μ
    (charpoly_map_complex_eq_prod hP hrev hπ_prob hπ)).mp hcond
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact le_sup' (fun i ↦ |meanZeroEigenvalues hP hrev hπ i|) (mem_univ j)

/-- Existence of a nonzero $\pi$-mean-zero eigenvector $f$ of $P$ with $|r| = \lambda_*(P)$. -/
theorem exists_meanZero_eigenvector_abs_eq_secondEigenvalueAbs [Nontrivial S]
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) : ∃ (f : S → ℝ) (r : ℝ), f ≠ 0 ∧ l2Inner π f (fun _ ↦ 1) = 0 ∧
      P *ᵥ f = r • f ∧ |r| = P.secondEigenvalueAbs := by
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' (meanZeroFin_nonempty hπ_prob)
    (fun i ↦ |meanZeroEigenvalues hP hrev hπ i|)
  set u : EuclideanSpace ℝ S := (meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S)
  have hmul (x : S) : √(π x) * (u x / √(π x)) = u x :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne'
  refine ⟨fun x ↦ u x / √(π x), meanZeroEigenvalues hP hrev hπ j, fun hf ↦ ?_, ?_, ?_, ?_⟩
  · have hu0 : u = 0 := by
      ext x; rw [← hmul x, congrFun hf x, Pi.zero_apply, mul_zero]; rfl
    have : ‖u‖ = 1 := (meanZeroEigenvectorBasis hP hrev hπ).orthonormal.norm_eq_one j
    simp [hu0] at this
  · refine (mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg _).mp ?_
    rw [show (WithLp.toLp 2 (fun x ↦ √(π x) * (u x / √(π x))) : EuclideanSpace ℝ S) = u by
      ext x; exact hmul x]
    exact (meanZeroEigenvectorBasis hP hrev hπ j).property
  · rw [mulVec_eq_smul_iff_symmetrizedMarkov hπ, funext hmul]
    exact mulVec_meanZeroEigenvectorBasis hP hrev hπ j
  · rw [secondEigenvalueAbs_eq_sup'_abs_meanZeroEigenvalues hP hrev hπ_prob hπ, hj]
end SymmRestrict
end SpectralDecomp

/-! ### 3. Second real eigenvalue and lazy-chain spectral formulas -/

section LazySymm
variable {S : Type*} [DecidableEq S]
lemma symmetrizedMarkov_lazyChain {P : Matrix S S ℝ} {π : S → ℝ} (hπ : ∀ x, 0 < π x) :
    symmetrizedMarkov P.lazyChain π = (1 / 2 : ℝ) • (1 + symmetrizedMarkov P π) := by
  ext x y
  simp only [symmetrizedMarkov_apply, lazyChain_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; have hs : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
    simp only [↓reduceIte]; field_simp [hs]
  · simp only [hxy, ↓reduceIte, zero_add]; ring
end LazySymm
section SecondEigenvalue
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Largest non-trivial real eigenvalue of $P$: supremum of real roots $r \ne 1$ of `P.charpoly`,
including $1$ whenever $1$ has algebraic multiplicity at least $2$. -/
noncomputable def secondEigenvalue (P : Matrix S S ℝ) : ℝ :=
  sSup {r : ℝ | (r ≠ 1 ∧ P.charpoly.IsRoot r) ∨ (r = 1 ∧ 2 ≤ P.charpoly.rootMultiplicity 1)}

lemma secondEigenvalue_def (P : Matrix S S ℝ) :
    P.secondEigenvalue = sSup {r : ℝ | (r ≠ 1 ∧ P.charpoly.IsRoot r) ∨
      (r = 1 ∧ 2 ≤ P.charpoly.rootMultiplicity 1)} := rfl

/-- The second real eigenvalue is always bounded above by `secondEigenvalueAbs`. -/
theorem secondEigenvalue_le_secondEigenvalueAbs (P : Matrix S S ℝ) :
    P.secondEigenvalue ≤ P.secondEigenvalueAbs := by
  refine Real.sSup_le ?_ (secondEigenvalueAbs_nonneg P)
  have hcpC : (P.map Complex.ofReal).charpoly = P.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map P Complex.ofRealHom
  rintro r (⟨hne, hr⟩ | ⟨rfl, hm⟩)
  · have hrC : (P.map Complex.ofReal).charpoly.IsRoot (r : ℂ) := hcpC ▸ hr.map Complex.ofRealHom
    have hle := norm_le_secondEigenvalueAbs_of_mem_spectrum
      (mem_spectrum_iff_isRoot_charpoly.mpr hrC) (by exact_mod_cast hne)
    rw [Complex.norm_real, Real.norm_eq_abs] at hle; exact (le_abs_self r).trans hle
  · have hrm : (P.map Complex.ofReal).charpoly.rootMultiplicity (1 : ℂ) =
        P.charpoly.rootMultiplicity (1 : ℝ) := by
      rw [hcpC, ← map_one Complex.ofRealHom]
      exact (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective 1).symm
    simpa using (secondEigenvalueAbs_le_iff (secondEigenvalueAbs_nonneg P)).mp le_rfl (1 : ℂ)
      (Or.inr ⟨rfl, hrm ▸ hm⟩)

/-- For every row-stochastic matrix $P$, `P.secondEigenvalue ≤ 1`. -/
theorem secondEigenvalue_le_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    P.secondEigenvalue ≤ 1 :=
  (secondEigenvalue_le_secondEigenvalueAbs P).trans (secondEigenvalueAbs_le_one hP)

/-- For every primitive row-stochastic matrix $P$, `P.secondEigenvalue < 1`. -/
theorem secondEigenvalue_lt_one_of_isPrimitive {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : P.secondEigenvalue < 1 :=
  (secondEigenvalue_le_secondEigenvalueAbs P).trans_lt
    (secondEigenvalueAbs_lt_one_of_isPrimitive hP hPrim)
section SecondEigenvalueRev
variable {P : Matrix S S ℝ} {π : S → ℝ}
/-- Exact characterization of `secondEigenvalue` on `meanZeroSubmodule π` when $S$ is nontrivial. -/
theorem secondEigenvalue_eq_sup'_meanZeroEigenvalues [Nontrivial S] (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    P.secondEigenvalue =
      univ.sup' (meanZeroFin_nonempty hπ_prob) (meanZeroEigenvalues hP hrev hπ) := by
  have hset : {r : ℝ | (r ≠ 1 ∧ P.charpoly.IsRoot r) ∨
      (r = 1 ∧ 2 ≤ P.charpoly.rootMultiplicity 1)} =
      Set.range (meanZeroEigenvalues hP hrev hπ) := by
    ext r; rw [Set.mem_ofPred_eq]
    exact isRoot_or_mult_iff_exists_eq (meanZeroEigenvalues hP hrev hπ) r
      (charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hP hrev hπ_prob hπ)
  rw [secondEigenvalue_def, hset]; obtain ⟨j₀, _⟩ := meanZeroFin_nonempty hπ_prob
  exact le_antisymm (csSup_le ⟨_, ⟨j₀, rfl⟩⟩ fun _ ⟨j, hj⟩ ↦ hj ▸ le_sup' _ (mem_univ j))
    (sup'_le _ _ fun j _ ↦ le_csSup (Set.finite_range _).bddAbove ⟨j, rfl⟩)

private lemma charpoly_lazyChain_eq_prod (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    P.lazyChain.charpoly = (Polynomial.X - Polynomial.C (1 : ℝ)) *
      ∏ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        (Polynomial.X - Polynomial.C ((1 + meanZeroEigenvalues hP hrev hπ j) / 2)) := by
  have hPl : IsStochasticMatrix P.lazyChain := isStochasticMatrix_lazyChain hP
  have hrevl : IsReversibleMeasure P.lazyChain π := isReversibleMeasure_lazyChain hrev
  rw [charpoly_eq_X_sub_one_mul_charpoly_restrict hPl hrevl hπ_prob hπ]; congr 1
  let b := (meanZeroEigenvectorBasis hP hrev hπ).toBasis
  rw [← LinearMap.charpoly_toMatrix (symmetrizedMarkovRestrict hPl hrevl hπ) b]
  have hdiag : LinearMap.toMatrix b b (symmetrizedMarkovRestrict hPl hrevl hπ) =
      diagonal (fun j ↦ (1 + meanZeroEigenvalues hP hrev hπ j) / 2) := by
    ext i j; rw [LinearMap.toMatrix_apply]
    have hact : symmetrizedMarkovRestrict hPl hrevl hπ (b j) =
        ((1 + meanZeroEigenvalues hP hrev hπ j) / 2) • b j := by
      apply Subtype.ext
      rw [coe_symmetrizedMarkovRestrict_apply, symmetrizedMarkov_lazyChain hπ, map_smul, map_add,
        Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
        show (symmetrizedMarkov P π).toEuclideanLin (b j : EuclideanSpace ℝ S) =
          meanZeroEigenvalues hP hrev hπ j • (b j : EuclideanSpace ℝ S) by
          simpa [b, coe_symmetrizedMarkovRestrict_apply] using
            congrArg (fun u : meanZeroSubmodule π ↦ (u : EuclideanSpace ℝ S))
              (apply_meanZeroEigenvectorBasis hP hrev hπ j), Submodule.coe_smul]
      ext x; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    rw [hact, map_smul, smul_apply, b.repr_self, smul_eq_mul, Finsupp.single_apply,
      diagonal_apply]
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [Ne.symm hji]
  rw [hdiag, charpoly_diagonal]

/-- Every real eigenvalue of `P.lazyChain` for reversible stochastic $P$ ($\pi > 0$) is $\ge 0$. -/
theorem nonneg_of_mem_spectrum_lazyChain (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) {r : ℝ}
    (hr : r ∈ spectrum ℝ P.lazyChain) : 0 ≤ r := by
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_lazyChain_eq_prod hP hrev hπ_prob hπ] at hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, prod_eq_zero_iff, sub_eq_zero] at hr
  rcases hr with rfl | ⟨j, _, rfl⟩
  · exact zero_le_one
  · linarith [(abs_le.mp (abs_meanZeroEigenvalues_le_one hP hrev hπ_prob hπ j)).1]

/-- When the real spectrum of reversible $P$ is nonnegative, $\lambda_*(P) = \lambda_2(P)$. -/
theorem secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg [Nontrivial S]
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r) :
    P.secondEigenvalueAbs = P.secondEigenvalue := by
  rw [secondEigenvalueAbs_eq_sup'_abs_meanZeroEigenvalues hP hrev hπ_prob hπ,
    secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
  exact congrArg (univ.sup' (meanZeroFin_nonempty hπ_prob)) (funext fun j ↦
    abs_of_nonneg (hspec _ (meanZeroEigenvalues_mem_spectrum_real hP hrev hπ_prob hπ j)))

/-- Lazy-chain second eigenvalue: $\lambda_2(P_{\mathrm{lazy}}) = (1 + \lambda_2(P)) / 2$. -/
theorem secondEigenvalue_lazyChain [Nontrivial S] (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    P.lazyChain.secondEigenvalue = (1 + P.secondEigenvalue) / 2 := by
  have hset : {r : ℝ | (r ≠ 1 ∧ P.lazyChain.charpoly.IsRoot r) ∨
      (r = 1 ∧ 2 ≤ P.lazyChain.charpoly.rootMultiplicity 1)} =
      Set.range (fun j ↦ (1 + meanZeroEigenvalues hP hrev hπ j) / 2) := by
    ext r; rw [Set.mem_ofPred_eq]
    exact isRoot_or_mult_iff_exists_eq (fun j ↦ (1 + meanZeroEigenvalues hP hrev hπ j) / 2) r
      (charpoly_lazyChain_eq_prod hP hrev hπ_prob hπ)
  rw [secondEigenvalue_def, hset, secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
  obtain ⟨j₀, _⟩ := meanZeroFin_nonempty hπ_prob
  refine le_antisymm (csSup_le ⟨_, ⟨j₀, rfl⟩⟩ fun _ ⟨j, hj⟩ ↦ hj ▸ ?_) ?_
  · linarith [le_sup' (meanZeroEigenvalues hP hrev hπ) (mem_univ j)]
  · obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' (meanZeroFin_nonempty hπ_prob)
      (meanZeroEigenvalues hP hrev hπ)
    rw [hj]; exact le_csSup (Set.finite_range _).bddAbove ⟨j, rfl⟩

/-- Lazy-chain second modulus: $\lambda_*(P_{\mathrm{lazy}}) = (1 + \lambda_2(P)) / 2$. -/
theorem secondEigenvalueAbs_lazyChain [Nontrivial S] (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    P.lazyChain.secondEigenvalueAbs = (1 + P.secondEigenvalue) / 2 := by
  rw [secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg
      (isStochasticMatrix_lazyChain hP) (isReversibleMeasure_lazyChain hrev) hπ_prob hπ
      (fun r hr ↦ nonneg_of_mem_spectrum_lazyChain hP hrev hπ_prob hπ hr),
    secondEigenvalue_lazyChain hP hrev hπ_prob hπ]

/-- Lazy-chain spectral gap formula: $\gamma_*(P_{\mathrm{lazy}}) = (1 - \lambda_2(P)) / 2$. -/
theorem absSpectralGap_lazyChain [Nontrivial S] (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    P.lazyChain.absSpectralGap = (1 - P.secondEigenvalue) / 2 := by
  rw [absSpectralGap_def, secondEigenvalueAbs_lazyChain hP hrev hπ_prob hπ]; ring
end SecondEigenvalueRev
end SecondEigenvalue

/-! ### 4. $\ell^2(\pi)$ contraction and pointwise total-variation bounds -/

section PointwiseTestFunBase
variable {S : Type*} [DecidableEq S]
/-- Centered normalized point-mass test function $f_x(y) = \mathbf{1}_{y = x}/\pi(x) - 1$. -/
noncomputable def pointwiseTestFun (π : S → ℝ) (x : S) : S → ℝ :=
  fun y ↦ (if y = x then (π x)⁻¹ else 0) - 1

lemma pointwiseTestFun_def (π : S → ℝ) (x : S) :
    pointwiseTestFun π x = fun y ↦ (if y = x then (π x)⁻¹ else 0) - 1 := rfl

@[simp, grind =] lemma pointwiseTestFun_apply (π : S → ℝ) (x y : S) :
    pointwiseTestFun π x y = (if y = x then (π x)⁻¹ else 0) - 1 := rfl
end PointwiseTestFunBase
section ContractionAndTvBound
variable {S : Type*} [Fintype S] [DecidableEq S]
lemma l2Inner_pointwiseTestFun_one {π : S → ℝ} (hπ_prob : IsProbDist π) {x : S} (hx : 0 < π x) :
    l2Inner π (pointwiseTestFun π x) (fun _ ↦ 1) = 0 := by
  simp only [l2Inner_def, pointwiseTestFun_apply, mul_one, mul_sub, sum_sub_distrib,
    hπ_prob.sum_eq_one, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
    mul_inv_cancel₀ hx.ne', sub_self]

lemma l2Inner_pointwiseTestFun_self {π : S → ℝ} (hπ_prob : IsProbDist π) {x : S} (hx : 0 < π x) :
    l2Inner π (pointwiseTestFun π x) (pointwiseTestFun π x) = (1 - π x) / π x := by
  have hsub : l2Inner π (pointwiseTestFun π x) (pointwiseTestFun π x) =
      ∑ y : S, (if y = x then π x * pointwiseTestFun π x x * (π x)⁻¹ else 0) -
        l2Inner π (pointwiseTestFun π x) (fun _ ↦ 1) := by
    simp only [l2Inner_def, ← sum_sub_distrib]; refine sum_congr rfl fun y _ ↦ ?_
    rcases eq_or_ne y x with rfl | hy
    · simp only [↓reduceIte, pointwiseTestFun_apply]; ring
    · simp only [hy, ↓reduceIte, pointwiseTestFun_apply]; ring
  rw [hsub, l2Inner_pointwiseTestFun_one hπ_prob hx, sub_zero]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, pointwiseTestFun_apply]
  have hxne : π x ≠ 0 := hx.ne'; field_simp [hxne]

private lemma secondEigenvalueAbs_pow_le_exp (P : Matrix S S ℝ) (t : ℕ) :
    P.secondEigenvalueAbs ^ t ≤ Real.exp (-((t : ℝ) * P.absSpectralGap)) := by
  have h1 : P.secondEigenvalueAbs ≤ Real.exp (-P.absSpectralGap) := by
    have := Real.add_one_le_exp (-P.absSpectralGap); rw [absSpectralGap_def] at this ⊢; linarith
  exact (pow_le_pow_left₀ (secondEigenvalueAbs_nonneg P) h1 t).trans_eq
    (by rw [← Real.exp_natCast_mul]; ring_nf)
section ContractionProps
variable {P : Matrix S S ℝ} {π : S → ℝ}
private lemma symmetrizedMarkovRestrict_pow_apply (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (t : ℕ) (v : meanZeroSubmodule π) :
    (((symmetrizedMarkovRestrict hP hrev hπ ^ t) v : meanZeroSubmodule π) : EuclideanSpace ℝ S) =
      (symmetrizedMarkov P π ^ t).toEuclideanLin (v : EuclideanSpace ℝ S) := by
  induction t with
  | zero => simp [Matrix.toLpLin_one]
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_symmetrizedMarkovRestrict_apply, ih, pow_succ',
      Matrix.toLpLin_mul]; rfl

/-- Euclidean $\ell^2$ contraction of `symmetrizedMarkov P π ^ t` on `meanZeroSubmodule π`. -/
theorem norm_sq_symmetrizedMarkov_pow_le (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (t : ℕ)
    {v : EuclideanSpace ℝ S} (hv : v ∈ meanZeroSubmodule π) :
    ‖(symmetrizedMarkov P π ^ t).toEuclideanLin v‖ ^ 2 ≤
      P.secondEigenvalueAbs ^ (2 * t) * ‖v‖ ^ 2 := by
  let b := meanZeroEigenvectorBasis hP hrev hπ
  let T := symmetrizedMarkovRestrict hP hrev hπ
  let w : meanZeroSubmodule π := ⟨v, hv⟩
  rw [← show ‖(T ^ t) w‖ = ‖(symmetrizedMarkov P π ^ t).toEuclideanLin v‖ by
      simpa [T, w] using congrArg norm (symmetrizedMarkovRestrict_pow_apply hP hrev hπ t w),
    show ‖v‖ = ‖w‖ from rfl, ← b.sum_sq_norm_inner_right ((T ^ t) w),
    ← b.sum_sq_norm_inner_right w, mul_sum]
  have hinner (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) (k : ℕ) :
      ⟪b j, (T ^ k) w⟫ = meanZeroEigenvalues hP hrev hπ j ^ k * ⟪b j, w⟫ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp,
        ← (isSymmetric_symmetrizedMarkovRestrict hP hrev hπ) (b j) ((T ^ k) w),
        apply_meanZeroEigenvectorBasis hP hrev hπ j, inner_smul_left, conj_trivial, ih]; ring
  refine sum_le_sum fun j _ ↦ ?_
  rw [hinner j t, Real.norm_eq_abs, abs_mul, mul_pow, abs_pow, ← pow_mul, mul_comm t 2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (abs_meanZeroEigenvalues_le_secondEigenvalueAbs hP hrev hπ_prob hπ j) (2 * t)) (sq_nonneg _)

/-- Multi-step $\ell^2(\pi)$ contraction for mean-zero functions:
$\langle P^t f, P^t f \rangle_\pi \le \lambda_*(P)^{2 t} \langle f, f \rangle_\pi$. -/
theorem l2Inner_pow_mulVec_le (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (t : ℕ) {f : S → ℝ}
    (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    l2Inner π (P ^ t *ᵥ f) (P ^ t *ᵥ f) ≤ P.secondEigenvalueAbs ^ (2 * t) * l2Inner π f f := by
  set v : EuclideanSpace ℝ S := WithLp.toLp 2 (fun x ↦ √(π x) * f x)
  have hPt : (symmetrizedMarkov P π ^ t).toEuclideanLin v =
      WithLp.toLp 2 (fun x ↦ √(π x) * (P ^ t *ᵥ f) x) := by
    rw [symmetrizedMarkov_pow hπ t]; ext x
    simp only [toLpLin_apply, mulVec, dotProduct, symmetrizedMarkov_apply, PiLp.toLp_apply,
      mul_sum, v]
    exact sum_congr rfl fun y _ ↦ by
      have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'; field_simp [hsy]
  rw [l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg f f, real_inner_self_eq_norm_sq,
    l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg (P ^ t *ᵥ f), ← hPt, real_inner_self_eq_norm_sq]
  exact norm_sq_symmetrizedMarkov_pow_le hP hrev hπ_prob hπ t
    ((mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg f).mpr hf)

lemma pow_mulVec_pointwiseTestFun (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : ∀ y, 0 < π y) (t : ℕ) (x y : S) :
    (P ^ t *ᵥ pointwiseTestFun π x) y = ((P ^ t) x y - π y) / π y := by
  have hsum : ∑ z : S, (P ^ t) y z * (if z = x then (π x)⁻¹ else 0) = (P ^ t) y x * (π x)⁻¹ := by
    simp [mul_ite]
  simp only [mulVec, dotProduct, pointwiseTestFun_apply, mul_sub, mul_one, sum_sub_distrib,
    (hP.pow t).row_sum y, hsum]
  have hdb : π x * (P ^ t) x y = π y * (P ^ t) y x := hrev.pow t x y
  have hxne : π x ≠ 0 := (hπ x).ne'; have hyne : π y ≠ 0 := (hπ y).ne'
  field_simp [hxne, hyne]; linarith

/-- Sharp pointwise TV bound
$d_{\mathrm{TV}}((P^t)_x, \pi) \le \frac{1}{2}\sqrt{(1 - \pi(x)) / \pi(x)}\,\lambda_*^t$. -/
theorem tvDistVec_pow_row_le_sqrt_sub (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ y, 0 < π y) (t : ℕ) (x : S) :
    tvDistVec ((P ^ t) x) π ≤ (1 / 2 : ℝ) * √((1 - π x) / π x) * P.secondEigenvalueAbs ^ t := by
  set f : S → ℝ := pointwiseTestFun π x
  have hcs : (∑ y : S, |(P ^ t) x y - π y|) ^ 2 ≤ l2Inner π (P ^ t *ᵥ f) (P ^ t *ᵥ f) := by
    rw [show ∑ y : S, |(P ^ t) x y - π y| = ∑ y : S, √(π y) * (√(π y) * |(P ^ t *ᵥ f) y|) from
      sum_congr rfl fun y _ ↦ by
        rw [pow_mulVec_pointwiseTestFun hP hrev hπ t x y, abs_div, abs_of_pos (hπ y),
          ← mul_assoc, Real.mul_self_sqrt (hπ y).le, mul_div_cancel₀ _ (hπ y).ne']]
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset S) (fun y ↦ √(π y))
      (fun y ↦ √(π y) * |(P ^ t *ᵥ f) y|)
    have hleft : ∑ y : S, √(π y) ^ 2 = 1 := by simp_rw [Real.sq_sqrt (hπ _).le]; exact hπ_prob.2
    have hright : ∑ y : S, (√(π y) * |(P ^ t *ᵥ f) y|) ^ 2 =
        l2Inner π (P ^ t *ᵥ f) (P ^ t *ᵥ f) := by
      rw [l2Inner_def]; exact sum_congr rfl fun y _ ↦ by
        rw [mul_pow, Real.sq_sqrt (hπ y).le, sq_abs, sq]
    rwa [hleft, one_mul, hright] at h
  have hcontr : l2Inner π (P ^ t *ᵥ f) (P ^ t *ᵥ f) ≤
      P.secondEigenvalueAbs ^ (2 * t) * ((1 - π x) / π x) :=
    l2Inner_pointwiseTestFun_self hπ_prob (hπ x) ▸
      l2Inner_pow_mulVec_le hP hrev hπ_prob hπ t (l2Inner_pointwiseTestFun_one hπ_prob (hπ x))
  have h1sub : 0 ≤ (1 - π x) / π x := div_nonneg (sub_nonneg.mpr
    ((single_le_sum (fun y _ ↦ hπ_prob.nonneg y) (mem_univ x)).trans_eq hπ_prob.2)) (hπ x).le
  rw [tvDistVec_apply, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _)
    (pow_nonneg (secondEigenvalueAbs_nonneg P) t))) (by norm_num)
  exact (hcs.trans hcontr).trans_eq
    (by rw [mul_pow, Real.sq_sqrt h1sub, ← pow_mul, mul_comm t 2, mul_comm])

/-- Relaxed pointwise TV bound:
$d_{\mathrm{TV}}((P^t)_x, \pi) \le \frac{1}{2}\sqrt{1 / \pi(x)}\,\lambda_*(P)^t$. -/
theorem tvDistVec_pow_row_le_sqrt_inv (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ y, 0 < π y) (t : ℕ) (x : S) :
    tvDistVec ((P ^ t) x) π ≤ (1 / 2 : ℝ) * √(1 / π x) * P.secondEigenvalueAbs ^ t :=
  (tvDistVec_pow_row_le_sqrt_sub hP hrev hπ_prob hπ t x).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith [hπ x]) (hπ x).le))
      (by norm_num)) (pow_nonneg (secondEigenvalueAbs_nonneg P) t)

/-- Uniform sharp spectral TV bound in terms of $\pi_{\min} = \min_{x \in S} \pi(x)$. -/
theorem maxTvDist_le_half_sqrt_sub_div_inf' [Nonempty S] (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ y, 0 < π y) (t : ℕ) :
    P.maxTvDist π t ≤ (1 / 2 : ℝ) *
      √((1 - univ.inf' univ_nonempty π) / univ.inf' univ_nonempty π) *
        P.secondEigenvalueAbs ^ t := by
  rw [maxTvDist_eq_sup']
  refine sup'_le _ _ fun x _ ↦ (tvDistVec_pow_row_le_sqrt_sub hP hrev hπ_prob hπ t x).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (by norm_num)) (pow_nonneg (secondEigenvalueAbs_nonneg P) t)
  have hm_pos : 0 < univ.inf' univ_nonempty π := (lt_inf'_iff univ_nonempty).mpr fun y _ ↦ hπ y
  rw [sub_div, div_self (hπ x).ne', sub_div, div_self hm_pos.ne']
  exact sub_le_sub_right (one_div_le_one_div_of_le hm_pos (inf'_le π (mem_univ x))) 1

/-- Uniform spectral TV bound: $d(t) \le \frac{1}{2}\sqrt{1 / \pi_{\min}}\,\lambda_*(P)^t$. -/
theorem maxTvDist_le_half_sqrt_inv_inf' [Nonempty S] (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ y, 0 < π y) (t : ℕ) :
    P.maxTvDist π t ≤
      (1 / 2 : ℝ) * √(1 / univ.inf' univ_nonempty π) * P.secondEigenvalueAbs ^ t := by
  have hm_pos : 0 < univ.inf' univ_nonempty π := (lt_inf'_iff univ_nonempty).mpr fun y _ ↦ hπ y
  refine (maxTvDist_le_half_sqrt_sub_div_inf' hP hrev hπ_prob hπ t).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hm_pos.le)) (by norm_num))
    (pow_nonneg (secondEigenvalueAbs_nonneg P) t)

/-- Exponential TV bound: $d(t) \le \frac{1}{2}\sqrt{1 / \pi_{\min}}\,\exp(-t\,\gamma_*)$. -/
theorem maxTvDist_le_half_sqrt_inv_inf'_mul_exp [Nonempty S] (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ y, 0 < π y) (t : ℕ) :
    P.maxTvDist π t ≤ (1 / 2 : ℝ) * √(1 / univ.inf' univ_nonempty π) *
      Real.exp (-((t : ℝ) * P.absSpectralGap)) :=
  (maxTvDist_le_half_sqrt_inv_inf' hP hrev hπ_prob hπ t).trans <|
    mul_le_mul_of_nonneg_left (secondEigenvalueAbs_pow_le_exp P t)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
end ContractionProps
end ContractionAndTvBound

/-! ### 5. Relaxation-time mixing-time bounds and $\varepsilon / 2$ corollaries -/

section RelaxationBounds
variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
/-- Spectral lower bound $\lambda_*(P)^t \le 2\,d(t)$ on a nontrivial finite space. -/
theorem pow_secondEigenvalueAbs_le_two_mul_maxTvDist [Nontrivial S] (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (t : ℕ) :
    P.secondEigenvalueAbs ^ t ≤ 2 * P.maxTvDist π t := by
  obtain ⟨f, r, hfne, hmean, heig, hreq⟩ :=
    exists_meanZero_eigenvector_abs_eq_secondEigenvalueAbs hP hrev hπ_prob hπ
  have hpow : P ^ t *ᵥ f = (r ^ t) • f := Nat.rec (by simp)
    (fun t ih ↦ by rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, heig, smul_smul, ← pow_succ]) t
  obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup' univ_nonempty (fun x : S ↦ |f x|)
  set M : ℝ := |f x₀|
  have hM_ge (y : S) : |f y| ≤ M := hx₀.symm ▸ le_sup' (fun x : S ↦ |f x|) (mem_univ y)
  have hM_pos : 0 < M := by
    by_contra hM0; push Not at hM0; apply hfne; ext y
    exact abs_eq_zero.mp (le_antisymm ((hM_ge y).trans hM0) (abs_nonneg _))
  have hmean_sum : ∑ y : S, π y * f y = 0 := by simpa [l2Inner_def] using hmean
  have hdiff : |(P ^ t *ᵥ f) x₀| ≤ M * (2 * tvDistVec ((P ^ t) x₀) π) := calc
    |(P ^ t *ᵥ f) x₀| = |∑ y : S, ((P ^ t) x₀ y - π y) * f y| := by
      simp only [mulVec, dotProduct, sub_mul, sum_sub_distrib, hmean_sum, sub_zero]
    _ ≤ ∑ y : S, |(P ^ t) x₀ y - π y| * |f y| :=
      (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ y : S, |(P ^ t) x₀ y - π y| * M :=
      sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hM_ge y) (abs_nonneg _)
    _ = M * (2 * tvDistVec ((P ^ t) x₀) π) := by rw [← sum_mul, tvDistVec_apply]; ring
  have hlhs : |(P ^ t *ᵥ f) x₀| = M * P.secondEigenvalueAbs ^ t := by
    rw [hpow, Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow, hreq, mul_comm]
  have htv : tvDistVec ((P ^ t) x₀) π ≤ P.maxTvDist π t := by
    rw [maxTvDist_eq_sup']; exact le_sup' (fun x : S ↦ tvDistVec ((P ^ t) x) π) (mem_univ x₀)
  exact le_of_mul_le_mul_left (hlhs ▸ hdiff.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left htv (by norm_num)) hM_pos.le)) hM_pos

/-- Lower bound
$(\tau_{\mathrm{rel}} - 1) \log((2\varepsilon)^{-1}) \le t_{\mathrm{mix}}$ ($\varepsilon > 0$). -/
theorem relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime (hP : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) {ε : ℝ}
    (hε : 0 < ε) : (P.relaxationTime - 1) * Real.log (2 * ε)⁻¹ ≤ (P.mixingTime π ε : ℝ) := by
  have hstat : IsStationaryMeasure P π := hrev.isStationaryMeasure hP
  have hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hPrim.isIrreducible hstat
  have hτ_ge : 1 ≤ P.relaxationTime := one_le_relaxationTime_of_isPrimitive hP hPrim
  by_cases h2ε : 1 ≤ 2 * ε
  · have hlog : Real.log (2 * ε)⁻¹ ≤ 0 := by rw [Real.log_inv]; linarith [Real.log_nonneg h2ε]
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hτ_ge) hlog).trans (Nat.cast_nonneg _)
  · by_cases hlam0 : P.secondEigenvalueAbs = 0
    · rw [relaxationTime_def, absSpectralGap_def, hlam0, sub_zero, div_one, sub_self, zero_mul]
      exact Nat.cast_nonneg _
    · have hlam_pos : 0 < P.secondEigenvalueAbs :=
        lt_of_le_of_ne (secondEigenvalueAbs_nonneg P) (Ne.symm hlam0)
      have : Nontrivial S := by
        by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
        exact hlam0 (secondEigenvalueAbs_eq_zero_of_subsingleton hP hrev hπ_prob hπ)
      have hgap_pos : 0 < P.absSpectralGap := absSpectralGap_pos_of_isPrimitive hP hPrim
      set t : ℕ := P.mixingTime π ε
      have hlog_pow := Real.log_le_log (pow_pos hlam_pos t)
        ((pow_secondEigenvalueAbs_le_two_mul_maxTvDist hP hrev hπ_prob hπ t).trans
          (mul_le_mul_of_nonneg_left (hPrim.maxTvDist_mixingTime_le hP hstat hπ_prob hε)
            (by norm_num)))
      rw [Real.log_pow] at hlog_pow
      have hstep : Real.log (2 * ε)⁻¹ ≤ (t : ℝ) * (P.secondEigenvalueAbs⁻¹ - 1) :=
        (show Real.log (2 * ε)⁻¹ ≤ (t : ℝ) * Real.log P.secondEigenvalueAbs⁻¹ by
          rw [Real.log_inv, Real.log_inv]; linarith).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hlam_pos))
            (Nat.cast_nonneg t))
      have hprod : (P.relaxationTime - 1) * (P.secondEigenvalueAbs⁻¹ - 1) = 1 := by
        have hgap_ne : 1 - P.secondEigenvalueAbs ≠ 0 := by
          rw [absSpectralGap_def] at hgap_pos; exact hgap_pos.ne'
        rw [relaxationTime_def, absSpectralGap_def]; field_simp [hgap_ne, hlam_pos.ne']; ring
      exact (mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr hτ_ge)).trans_eq
        (by linear_combination (t : ℝ) * hprod)

/-- Upper bound
$t_{\mathrm{mix}} \le \tau_{\mathrm{rel}} \log((\varepsilon \pi_{\min})^{-1})$ for
$\varepsilon \pi_{\min} \le 1$. -/
theorem mixingTime_le_relaxationTime_mul_log_inv_mul [Nonempty S] (hP : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) {ε : ℝ}
    (hε : 0 < ε) (hεπ : ε * univ.inf' univ_nonempty π ≤ 1) :
    (P.mixingTime π ε : ℝ) ≤ P.relaxationTime * Real.log (ε * univ.inf' univ_nonempty π)⁻¹ := by
  have hstat : IsStationaryMeasure P π := hrev.isStationaryMeasure hP
  have hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hPrim.isIrreducible hstat
  set m : ℝ := univ.inf' univ_nonempty π
  have hm_pos : 0 < m := (lt_inf'_iff univ_nonempty).mpr fun y _ ↦ hπ y
  have hgap_pos : 0 < P.absSpectralGap := absSpectralGap_pos_of_isPrimitive hP hPrim
  have hgap_le : P.absSpectralGap ≤ 1 := absSpectralGap_le_one P
  have hτ_pos : 0 < P.relaxationTime := relaxationTime_pos_of_isPrimitive hP hPrim
  by_cases ht0 : P.mixingTime π ε = 0
  · rw [ht0, Nat.cast_zero]
    exact mul_nonneg hτ_pos.le (Real.log_nonneg ((one_le_inv₀ (mul_pos hε hm_pos)).mpr hεπ))
  · set t : ℕ := P.mixingTime π ε - 1
    have ht_succ : P.mixingTime π ε = t + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)).symm
    have hgt : ε < P.maxTvDist π t := by
      by_contra hle; push Not at hle; have := mixingTime_le_of_le hle; omega
    have hε_lt := hgt.trans_le (maxTvDist_le_half_sqrt_sub_div_inf' hP hrev hπ_prob hπ t)
    have hmul_sqrt : m * √((1 - m) / m) ≤ 1 / 2 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hπ_prob.inf'_le_one) hm_pos.le),
        mul_div_assoc', show m ^ 2 * (1 - m) / m = m * (1 - m) by field_simp [hm_pos.ne']]
      nlinarith [sq_nonneg (m - 1 / 2)]
    have hq_exp : (1 / 4 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 4) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    have hεm_lt : ε * m < Real.exp (-((P.mixingTime π ε : ℝ) * P.absSpectralGap)) := calc
      ε * m < (1 / 2 : ℝ) * √((1 - m) / m) * P.secondEigenvalueAbs ^ t * m :=
        mul_lt_mul_of_pos_right hε_lt hm_pos
      _ ≤ (1 / 4 : ℝ) * P.secondEigenvalueAbs ^ t := by
        nlinarith [pow_nonneg (secondEigenvalueAbs_nonneg P) t]
      _ ≤ (1 / 4 : ℝ) * Real.exp (-((t : ℝ) * P.absSpectralGap)) :=
        mul_le_mul_of_nonneg_left (secondEigenvalueAbs_pow_le_exp P t) (by norm_num)
      _ < Real.exp (-1) * Real.exp (-((t : ℝ) * P.absSpectralGap)) :=
        mul_lt_mul_of_pos_right hq_exp (Real.exp_pos _)
      _ ≤ Real.exp (-((P.mixingTime π ε : ℝ) * P.absSpectralGap)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        rw [ht_succ, Nat.cast_add, Nat.cast_one]; linarith
    have hlog := Real.log_lt_log (mul_pos hε hm_pos) hεm_lt
    rw [Real.log_exp] at hlog
    rw [relaxationTime_def, one_div_mul_eq_div, le_div_iff₀ hgap_pos, Real.log_inv]; linarith

/-- Specialization of `mixingTime_le_relaxationTime_mul_log_inv_mul` for $0 < \varepsilon \le 1$. -/
theorem mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one [Nonempty S]
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (P.mixingTime π ε : ℝ) ≤ P.relaxationTime * Real.log (ε * univ.inf' univ_nonempty π)⁻¹ :=
  mixingTime_le_relaxationTime_mul_log_inv_mul hP hPrim hrev hπ_prob hε
    (by nlinarith [le_inf' univ_nonempty π fun y _ ↦ hπ_prob.nonneg y, hπ_prob.inf'_le_one])

/-- Sharpness of $\varepsilon \pi_{\min} \le 1$: fails whenever $1 < \varepsilon \pi_{\min}$. -/
theorem not_mixingTime_le_relaxationTime_mul_log_inv_mul_of_gt [Nonempty S]
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) {ε : ℝ}
    (hgt : 1 < ε * univ.inf' univ_nonempty π) :
    ¬ ((P.mixingTime π ε : ℝ) ≤ P.relaxationTime * Real.log (ε * univ.inf' univ_nonempty π)⁻¹) := by
  have hlog_neg : Real.log (ε * univ.inf' univ_nonempty π)⁻¹ < 0 := by
    rw [Real.log_inv]; linarith [Real.log_pos hgt]
  linarith [mul_neg_of_pos_of_neg (relaxationTime_pos_of_isPrimitive hP hPrim) hlog_neg,
    Nat.cast_nonneg (α := ℝ) (P.mixingTime π ε)]

/-- Half-tolerance mixing-time bound for $0 < \varepsilon \le 2$. -/
theorem mixingTime_half_le_log_add_log_div_absSpectralGap [Nonempty S]
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    (P.mixingTime π (ε / 2) : ℝ) ≤
      (Real.log (2 / ε) + Real.log (univ.inf' univ_nonempty π)⁻¹) / P.absSpectralGap := by
  have hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hPrim.isIrreducible
    (hrev.isStationaryMeasure hP)
  have hm_pos : 0 < univ.inf' univ_nonempty π := (lt_inf'_iff univ_nonempty).mpr fun y _ ↦ hπ y
  have hbd := mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one hP hPrim hrev hπ_prob
    (half_pos hε) (by linarith)
  rwa [mul_inv, inv_div, Real.log_mul (by positivity) (inv_pos.mpr hm_pos).ne',
    relaxationTime_def, one_div_mul_eq_div] at hbd

/-- Quadratic half-tolerance bound for $t_{\mathrm{mix}}(\varepsilon / 2)^2 / \varepsilon$. -/
theorem sq_mixingTime_half_div_le_log_add_log_sq_div [Nonempty S]
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    (P.mixingTime π (ε / 2) : ℝ) ^ 2 / ε ≤
      (Real.log (2 / ε) + Real.log (univ.inf' univ_nonempty π)⁻¹) ^ 2 /
        (ε * P.absSpectralGap ^ 2) := by
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (mixingTime_half_le_log_add_log_div_absSpectralGap hP hPrim hrev hπ_prob hε hε2) 2
  rw [div_pow] at hsq
  exact (div_le_div_of_nonneg_right hsq hε.le).trans_eq (by rw [div_div, mul_comm])
end RelaxationBounds

/-! ### 6. Concrete nontrivial witnesses on `Fin 2` -/

section Witnesses
private lemma isProbDist_unifFinTwo : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩

private lemma mixingTime_succ_eq_of_lt_of_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) {ε : ℝ} {k : ℕ}
    (hgt : ε < P.maxTvDist π k) (hle : P.maxTvDist π (k + 1) ≤ ε) :
    P.mixingTime π ε = k + 1 := by
  refine le_antisymm (mixingTime_le_of_le hle) (not_lt.mp fun hlt ↦ hgt.not_ge ?_)
  exact (maxTvDist_antitone hP hstat (Nat.lt_succ_iff.mp hlt)).trans
    (maxTvDist_mixingTime_le ⟨k + 1, hle⟩)

private lemma flipChainFinTwo_pow_apply (t : ℕ) (i j : Fin 2) : (flipChainFinTwo ^ t) i j =
    if i = j then (1 + (1 / 2 : ℝ) ^ t) / 2 else (1 - (1 / 2 : ℝ) ^ t) / 2 := by
  induction t generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> norm_num [pow_zero, one_apply]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [ih, flipChainFinTwo_apply, pow_succ] <;> ring

/-- `Matrix.flipChainFinTwo` is primitive (all entries are strictly positive at $k = 1$). -/
lemma isPrimitive_flipChainFinTwo : flipChainFinTwo.IsPrimitive :=
  ⟨isStochasticMatrix_flipChainFinTwo.nonneg, 1, Nat.one_pos, fun i j ↦ by
    rw [pow_one, flipChainFinTwo_apply]; split_ifs <;> norm_num⟩

/-- Worst-case TV distance for `flipChainFinTwo` at step $t$: $d(t) = (1 / 2)^{t + 1}$. -/
theorem maxTvDist_flipChainFinTwo (t : ℕ) :
    flipChainFinTwo.maxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t = (1 / 2 : ℝ) ^ (t + 1) := by
  rw [maxTvDist_eq_sup']
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ t / 2 := by positivity
  have hrow (i : Fin 2) : tvDistVec ((flipChainFinTwo ^ t) i) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
      (1 / 2 : ℝ) ^ (t + 1) := by
    fin_cases i <;> simp only [tvDistVec_apply, Fin.sum_univ_two, flipChainFinTwo_pow_apply,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      show (1 + (1 / 2 : ℝ) ^ t) / 2 - 1 / 2 = (1 / 2 : ℝ) ^ t / 2 by ring,
      show (1 - (1 / 2 : ℝ) ^ t) / 2 - 1 / 2 = -((1 / 2 : ℝ) ^ t / 2) by ring,
      abs_neg, abs_of_nonneg hpos, pow_succ] <;> ring
  simp_rw [hrow]; exact sup'_const univ_nonempty _

/-- Exact mixing time of `flipChainFinTwo` at $\varepsilon = 1 / 4$: $t_{\mathrm{mix}}(1/4) = 1$. -/
theorem mixingTime_flipChainFinTwo_quarter :
    flipChainFinTwo.mixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) = 1 :=
  mixingTime_succ_eq_of_lt_of_le isStochasticMatrix_flipChainFinTwo
    (isReversibleMeasure_flipChainFinTwo.isStationaryMeasure isStochasticMatrix_flipChainFinTwo)
    (by rw [maxTvDist_flipChainFinTwo]; norm_num) (by rw [maxTvDist_flipChainFinTwo]; norm_num)

/-- Exact mixing time of `flipChainFinTwo` at $\varepsilon = 1 / 8$: $t_{\mathrm{mix}}(1/8) = 2$. -/
theorem mixingTime_flipChainFinTwo_eighth :
    flipChainFinTwo.mixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 8) = 2 :=
  mixingTime_succ_eq_of_lt_of_le isStochasticMatrix_flipChainFinTwo
    (isReversibleMeasure_flipChainFinTwo.isStationaryMeasure isStochasticMatrix_flipChainFinTwo)
    (by rw [maxTvDist_flipChainFinTwo]; norm_num) (by rw [maxTvDist_flipChainFinTwo]; norm_num)

/-- Exact mixing time of `swapMatrixFinTwo.lazyChain` at $\varepsilon = 1 / 4$ is $1$. -/
theorem mixingTime_lazyChain_swapMatrixFinTwo_quarter :
    swapMatrixFinTwo.lazyChain.mixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) = 1 := by
  refine le_antisymm (mixingTime_lazyChain_swapMatrixFinTwo_le_one (by norm_num)) (not_lt.mp ?_)
  intro hlt
  have hmem := isPrimitive_lazyChain_swapMatrixFinTwo.maxTvDist_mixingTime_le
    (isStochasticMatrix_lazyChain isStochasticMatrix_swapMatrixFinTwo)
    ((isReversibleMeasure_lazyChain isReversibleMeasure_swapMatrixFinTwo).isStationaryMeasure
      (isStochasticMatrix_lazyChain isStochasticMatrix_swapMatrixFinTwo))
    isProbDist_unifFinTwo (by norm_num : (0 : ℝ) < 1 / 4)
  rw [Nat.lt_one_iff.mp hlt, maxTvDist_eq_sup'] at hmem
  have h0 := (le_sup' (f := fun x : Fin 2 ↦
    tvDistVec ((swapMatrixFinTwo.lazyChain ^ 0) x) (fun _ ↦ 1 / 2)) (mem_univ 0)).trans hmem
  norm_num [pow_zero, tvDistVec_apply, Fin.sum_univ_two, one_apply] at h0

lemma flipChainFinTwo_lower_bound_eighth :
    (flipChainFinTwo.relaxationTime - 1) * Real.log (2 * (1 / 8 : ℝ))⁻¹ ≤
      (flipChainFinTwo.mixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 8) : ℝ) :=
  relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime isStochasticMatrix_flipChainFinTwo
    isPrimitive_flipChainFinTwo isReversibleMeasure_flipChainFinTwo isProbDist_unifFinTwo
    (by norm_num)

lemma flipChainFinTwo_upper_bound_eighth :
    (flipChainFinTwo.mixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 8) : ℝ) ≤
      flipChainFinTwo.relaxationTime *
        Real.log ((1 / 8 : ℝ) * univ.inf' univ_nonempty (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))⁻¹ :=
  mixingTime_le_relaxationTime_mul_log_inv_mul_of_le_one isStochasticMatrix_flipChainFinTwo
    isPrimitive_flipChainFinTwo isReversibleMeasure_flipChainFinTwo isProbDist_unifFinTwo
    (by norm_num) (by norm_num)

/-- Sharpness counterexample on `Fin 2`: at $\varepsilon = 3$, $\varepsilon \pi_{\min} = 3/2$. -/
lemma not_flipChainFinTwo_upper_bound_three :
    ¬ ((flipChainFinTwo.mixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 3 : ℝ) ≤
      flipChainFinTwo.relaxationTime *
        Real.log ((3 : ℝ) * univ.inf' univ_nonempty (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))⁻¹) :=
  not_mixingTime_le_relaxationTime_mul_log_inv_mul_of_gt isStochasticMatrix_flipChainFinTwo
    isPrimitive_flipChainFinTwo (by rw [inf'_const]; norm_num)

private lemma secondEigenvalue_symm_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (h00 : M 0 0 = a) (h11 : M 1 1 = a) (h01 : M 0 1 = b) (h10 : M 1 0 = b)
    (hsum : a + b = 1) (hne : a - b ≠ 1) : M.secondEigenvalue = a - b := by
  open Polynomial in
  have hcp : M.charpoly = (X - C (a - b)) * (X - C (1 : ℝ)) := by
    rw [charpoly, det_fin_two]
    simp only [charmatrix_apply, h00, h11, h01, h10, diagonal_apply_eq,
      diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_sub]
    rw [show C (a - b) = C a - C b from map_sub _ _ _,
      show C (1 : ℝ) = C a + C b by rw [← hsum, map_add]]; ring
  have hset : {r : ℝ | (r ≠ 1 ∧ M.charpoly.IsRoot r) ∨
      (r = 1 ∧ 2 ≤ M.charpoly.rootMultiplicity 1)} = {a - b} := by
    ext r; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ hr ▸ Or.inl ⟨hne, by rw [hcp]; simp⟩⟩
    rintro (⟨hr1, hroot⟩ | ⟨rfl, hm⟩)
    · rw [hcp, Polynomial.IsRoot.def] at hroot
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero] at hroot
      exact hroot.resolve_right hr1
    · rw [hcp, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
          (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C,
        Polynomial.rootMultiplicity_X_sub_C] at hm
      simp only [hne.symm, ↓reduceIte, zero_add] at hm; omega
  rw [secondEigenvalue_def, hset, csSup_singleton]

/-- `swapMatrixFinTwo` has `secondEigenvalue = -1`. -/
lemma secondEigenvalue_swapMatrixFinTwo : swapMatrixFinTwo.secondEigenvalue = -1 := by
  simpa using secondEigenvalue_symm_fin_two (M := swapMatrixFinTwo) (a := 0) (b := 1)
    (by simp) (by simp) (by simp) (by simp) (by norm_num) (by norm_num)

/-- `swapMatrixFinTwo.lazyChain` has `secondEigenvalue = 0`. -/
lemma secondEigenvalue_lazyChain_swapMatrixFinTwo :
    swapMatrixFinTwo.lazyChain.secondEigenvalue = 0 := by
  have h := secondEigenvalue_lazyChain isStochasticMatrix_swapMatrixFinTwo
    isReversibleMeasure_swapMatrixFinTwo isProbDist_unifFinTwo (fun _ ↦ by norm_num)
  rw [secondEigenvalue_swapMatrixFinTwo] at h; norm_num at h; exact h

/-- `flipChainFinTwo` has `secondEigenvalue = 1 / 2`. -/
lemma secondEigenvalue_flipChainFinTwo : flipChainFinTwo.secondEigenvalue = 1 / 2 := by
  have h := secondEigenvalue_symm_fin_two (M := flipChainFinTwo) (a := 3 / 4) (b := 1 / 4)
    (by simp) (by simp) (by simp) (by simp) (by norm_num) (by norm_num)
  norm_num at h; exact h
end Witnesses

end Matrix
