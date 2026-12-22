module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.HarmonicRitz
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Harmonic Ritz Values, GMRES Minimizing Polynomials, and Eigenpair Conditioning

Develops the algebraic and spectral foundations of harmonic Ritz values, canonical GMRES minimizing
polynomials, and rank-one eigenpair condition decompositions:

1. **Unit-normalized nodal residual polynomials (`Polynomial.nodalResidualPoly`)**: multiset nodal
   product $\pi_S(X) = \prod_{\nu \in S} (1 - \nu^{-1} X)$ over fields, evaluation and root
   recovery when $0 \notin S$, membership in $\mathcal{P}_k^{(1)}(K)$, and canonical factorization
   $p = \pi_{\mathrm{roots}(p)}$ with $|\mathrm{roots}(p)| = \deg_{\mathrm{nat}}(p)$ and submultiset
   splitting over algebraically closed fields.
2. **GMRES minimizing polynomial, uniqueness, and harmonic Ritz values (`Matrix.gmresPoly`,
   `Matrix.gmresHarmonicRitzValues`)**: GMRES residual monotonicity, equivalence between prior
   non-termination and full Krylov dimension, canonical residual polynomial realization, uniqueness
   prior to breakdown by Krylov injectivity and Hilbert-space strict convexity, exact degree
   characterization under strict residual decrease, explicit step-1 steepest-descent formula,
   complex nodal factorization, bridges to `Matrix.IsGmresResidualPoly` and
   `Matrix.harmonicRitzValues`, and Cao's singular-value lower bound $\sigma_{\min}(A) \le |\nu|$
   (Cao 1997).
3. **Eigenpair condition numbers and rank-one spectral decompositions (`Matrix.eigenvectorRight`,
   `Matrix.eigenvectorLeft`, `Matrix.eigenpairCondNumber`, `Matrix.rankOneMatrix`)**: exact
   spectral norm $\|u w^*\|_{2 \to 2} = \|u\|_2 \|w\|_2$, left-right biorthogonality, condition
   bounds $1 \le \kappa_i(V) \le \kappa_2(V)$, bridge to `Matrix.eigenvectorCond`, unitary
   normality collapse, exact rank-one expansion of $V \mathrm{diag}(g) V^{-1}$ and $p(A)$,
   localized support operator-norm bounds (Trefethen and Embree, Section 52), and concrete `Fin 2`
   sharpness and non-normality witnesses.

## Main declarations

- `Polynomial.nodalResidualPoly`, `Polynomial.eval_nodalResidualPoly`,
  `Polynomial.eval_nodalResidualPoly_eq_zero_of_mem`, `Polynomial.nodalResidualPoly_ne_zero`,
  `Polynomial.natDegree_nodalResidualPoly`, `Polynomial.mem_residualPolySet_nodalResidualPoly`,
  `Polynomial.roots_nodalResidualPoly`, `Polynomial.zero_notMem_roots_of_eval_zero_eq_one`,
  `Polynomial.eq_nodalResidualPoly_roots`, `Polynomial.eq_nodalResidualPoly_mul_sdiff_of_le_roots`.
- `Matrix.norm_sub_gmresIterate_le_of_le`,
  `Matrix.sub_gmresIterate_pred_ne_zero_iff_finrank_krylovSubspace_eq`, `Matrix.gmresPoly`,
  `Matrix.gmresPoly_mem_residualPolySet`, `Matrix.aeval_gmresPoly_eq_sub_gmresIterate`,
  `Matrix.isGmresResidualPoly_gmresPoly`, `Matrix.eq_gmresPoly_iff_aeval_eq`,
  `Matrix.eq_gmresPoly_iff_norm_le`, `Matrix.natDegree_gmresPoly_eq_iff`, `Matrix.gmresPoly_one`.
- `Matrix.gmresHarmonicRitzValues`, `Matrix.zero_notMem_gmresHarmonicRitzValues`,
  `Matrix.gmresHarmonicRitzValues_eq_harmonicRitzValues`,
  `Matrix.gmresPoly_eq_nodalResidualPoly_gmresHarmonicRitzValues`,
  `Matrix.card_gmresHarmonicRitzValues_eq_of_norm_lt`,
  `Matrix.minSingularValue_le_norm_of_mem_gmresHarmonicRitzValues`.
- `Matrix.eigenvectorRight`, `Matrix.eigenvectorLeft`, `Matrix.eigenpairCondNumber`,
  `Matrix.rankOneMatrix`, `Matrix.l2_opNorm_rankOneMatrix`,
  `Matrix.inner_eigenvectorLeft_eigenvectorRight`, `Matrix.one_le_eigenpairCondNumber`,
  `Matrix.eigenpairCondNumber_le_l2CondNumber`, `Matrix.eigenpairCondNumber_eq_eigenvectorCond`,
  `Matrix.eigenpairCondNumber_eq_one_of_conjTranspose_mul_self`,
  `Matrix.mul_diagonal_mul_inv_eq_sum_rankOneMatrix`,
  `Matrix.l2_opNorm_mul_diagonal_mul_inv_le_sum_of_support`,
  `Matrix.aeval_eq_sum_rankOneMatrix`, `Matrix.l2_opNorm_aeval_le_sum_of_support`,
  `Matrix.exists_gmresHarmonicRitzValues_norm_eq_minSingularValue_fin_two`,
  `Matrix.exists_nonnormal_eigenpairCondNumber_gt_one_fin_two`.

## References

* Victorita Dolean, Pierre Marchand, Axel Modave, Timothée Raynaud, *Convergence analysis of
  GMRES applied to Helmholtz problems near resonances*, arXiv:2505.16345 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Polynomial

/-! ### 1. Unit-normalized nodal residual polynomials -/

namespace Polynomial

section Field
variable {K : Type*} [Field K]

/-- The unit-normalized nodal residual polynomial $\pi_S(X) = \prod_{\nu \in S} (1 - \nu^{-1} X)$
associated with a multiset $S$ over a field $K$. -/
noncomputable def nodalResidualPoly (S : Multiset K) : K[X] :=
  (S.map fun ν : K ↦ 1 - C ν⁻¹ * X).prod

/-- Definitional expansion of `Polynomial.nodalResidualPoly`. -/
theorem nodalResidualPoly_def (S : Multiset K) :
    nodalResidualPoly S = (S.map fun ν : K ↦ 1 - C ν⁻¹ * X).prod := by rfl

/-- The nodal residual polynomial of the empty multiset `0` is `1`. -/
@[simp, grind =] theorem nodalResidualPoly_zero : nodalResidualPoly (0 : Multiset K) = 1 := by
  simp [nodalResidualPoly_def]

/-- Adjoining `ν` multiplies `Polynomial.nodalResidualPoly` by `1 - C ν⁻¹ * X`. -/
@[simp, grind =] theorem nodalResidualPoly_cons (ν : K) (S : Multiset K) :
    nodalResidualPoly (ν ::ₘ S) = (1 - C ν⁻¹ * X) * nodalResidualPoly S := by
  simp [nodalResidualPoly_def]

/-- Multiplicativity of `Polynomial.nodalResidualPoly` with respect to multiset sum. -/
theorem nodalResidualPoly_add (S T : Multiset K) :
    nodalResidualPoly (S + T) = nodalResidualPoly S * nodalResidualPoly T := by
  simp [nodalResidualPoly_def]

/-- Every unit-normalized nodal residual polynomial evaluates to `1` at `0`. -/
@[simp, grind =] theorem eval_zero_nodalResidualPoly (S : Multiset K) :
    (nodalResidualPoly S).eval 0 = 1 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons ν S ih => simp [ih]

/-- Pointwise evaluation formula `(nodalResidualPoly S).eval z = ∏_{ν ∈ S} (1 - ν⁻¹ * z)`. -/
theorem eval_nodalResidualPoly (S : Multiset K) (z : K) :
    (nodalResidualPoly S).eval z = (S.map fun ν : K ↦ 1 - ν⁻¹ * z).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons ν S ih => simp [ih]

/-- Every nonzero node `ν ∈ S` is a root of `nodalResidualPoly S`. -/
theorem eval_nodalResidualPoly_eq_zero_of_mem {S : Multiset K} {ν : K} (hν : ν ∈ S)
    (hne : ν ≠ 0) : (nodalResidualPoly S).eval ν = 0 := by
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hν
  simp [inv_mul_cancel₀ hne]

/-- Over a field, `nodalResidualPoly S` is never the zero polynomial. -/
theorem nodalResidualPoly_ne_zero (S : Multiset K) : nodalResidualPoly S ≠ 0 := fun h ↦ by
  have h0 := congr_arg (eval 0) h
  simp at h0

private lemma one_sub_C_inv_mul_X_eq {ν : K} (hν : ν ≠ 0) :
    (1 : K[X]) - C ν⁻¹ * X = C (-ν⁻¹) * (X - C ν) := by
  calc (1 : K[X]) - C ν⁻¹ * X = C (ν⁻¹ * ν) - C ν⁻¹ * X := by rw [inv_mul_cancel₀ hν, C_1]
    _ = C (-ν⁻¹) * (X - C ν) := by rw [C_mul, C_neg]; ring

private lemma natDegree_one_sub_C_mul_X_le (c : K) : ((1 : K[X]) - C c * X).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

private lemma natDegree_one_sub_C_inv_mul_X {ν : K} (hν : ν ≠ 0) :
    ((1 : K[X]) - C ν⁻¹ * X).natDegree = 1 := by
  rw [one_sub_C_inv_mul_X_eq hν, natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero hν)),
    natDegree_X_sub_C]

/-- Natural degree upper bound `(nodalResidualPoly S).natDegree ≤ S.card`. -/
theorem natDegree_nodalResidualPoly_le (S : Multiset K) :
    (nodalResidualPoly S).natDegree ≤ S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons ν S ih =>
    rw [nodalResidualPoly_cons, Multiset.card_cons]
    exact natDegree_mul_le.trans (by have := natDegree_one_sub_C_mul_X_le ν⁻¹; omega)

/-- When `0 ∉ S`, `(nodalResidualPoly S).natDegree = S.card`. -/
theorem natDegree_nodalResidualPoly {S : Multiset K} (h0 : (0 : K) ∉ S) :
    (nodalResidualPoly S).natDegree = S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons ν S ih =>
    rw [Multiset.mem_cons, not_or] at h0
    have hν : ν ≠ 0 := Ne.symm h0.1
    have hlin_ne : (1 : K[X]) - C ν⁻¹ * X ≠ 0 := by
      rw [one_sub_C_inv_mul_X_eq hν]
      exact mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hν))) (X_sub_C_ne_zero ν)
    rw [nodalResidualPoly_cons, natDegree_mul hlin_ne (nodalResidualPoly_ne_zero S),
      natDegree_one_sub_C_inv_mul_X hν, ih h0.2, Multiset.card_cons, add_comm]

/-- Whenever `S.card ≤ k`, `nodalResidualPoly S` belongs to `residualPolySet K k`. -/
theorem mem_residualPolySet_nodalResidualPoly {S : Multiset K} {k : ℕ} (hk : S.card ≤ k) :
    nodalResidualPoly S ∈ residualPolySet K k :=
  mem_residualPolySet_iff.mpr
    ⟨mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_nodalResidualPoly_le S).trans hk)),
      eval_zero_nodalResidualPoly S⟩

/-- When `0 ∉ S`, the root multiset of `nodalResidualPoly S` recovers `S` with multiplicity. -/
theorem roots_nodalResidualPoly {S : Multiset K} (h0 : (0 : K) ∉ S) :
    (nodalResidualPoly S).roots = S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons ν S ih =>
    rw [Multiset.mem_cons, not_or] at h0
    have hν : ν ≠ 0 := Ne.symm h0.1
    have hc_ne : -ν⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hν)
    have hlin_ne : (1 : K[X]) - C ν⁻¹ * X ≠ 0 := by
      rw [one_sub_C_inv_mul_X_eq hν]
      exact mul_ne_zero (C_ne_zero.mpr hc_ne) (X_sub_C_ne_zero ν)
    rw [nodalResidualPoly_cons, roots_mul (mul_ne_zero hlin_ne (nodalResidualPoly_ne_zero S)),
      one_sub_C_inv_mul_X_eq hν, roots_C_mul _ hc_ne, roots_X_sub_C, ih h0.2,
      Multiset.singleton_add]

/-- Any polynomial `p : K[X]` satisfying `p.eval 0 = 1` does not have `0` as a root. -/
theorem zero_notMem_roots_of_eval_zero_eq_one {p : K[X]} (hp : p.eval 0 = 1) :
    (0 : K) ∉ p.roots := fun hmem ↦ by
  have hroot : p.eval 0 = 0 := (mem_roots'.mp hmem).2
  rw [hp] at hroot
  exact one_ne_zero hroot

end Field

section IsAlgClosed
variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field `K`, every unit-normalized polynomial `p : K[X]` (`p(0) = 1`)
factors canonically as `nodalResidualPoly p.roots` and has `p.roots.card = p.natDegree`. -/
theorem eq_nodalResidualPoly_roots {p : K[X]} (hp : p.eval 0 = 1) :
    p = nodalResidualPoly p.roots ∧ p.roots.card = p.natDegree := by
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  have h0 : (0 : K) ∉ p.roots := zero_notMem_roots_of_eval_zero_eq_one hp
  set q := nodalResidualPoly p.roots
  have hq0 : q ≠ 0 := nodalResidualPoly_ne_zero p.roots
  have hroots : p.roots = q.roots := (roots_nodalResidualPoly h0).symm
  obtain ⟨u, hu⟩ := (IsAlgClosed.associated_iff_roots_eq_roots hp0 hq0).mpr hroots
  obtain ⟨c, -, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hqp : p * C c = q := by rw [hcu]; exact hu
  have hc1 : c = 1 := by
    have hev := congr_arg (eval 0) hqp
    simpa [q, hp] using hev
  refine ⟨?_, IsAlgClosed.card_roots_eq_natDegree⟩
  simpa [hc1] using hqp

/-- Over an algebraically closed field `K`, if `p.eval 0 = 1` and `N ≤ p.roots`, then `p` splits
multiplicatively as `nodalResidualPoly N * nodalResidualPoly (p.roots - N)`. -/
theorem eq_nodalResidualPoly_mul_sdiff_of_le_roots [DecidableEq K] {p : K[X]} (hp : p.eval 0 = 1)
    {N : Multiset K} (hN : N ≤ p.roots) :
    p = nodalResidualPoly N * nodalResidualPoly (p.roots - N) := by
  have hsum : N + (p.roots - N) = p.roots := by
    rw [add_comm, Multiset.sub_add_cancel hN]
  conv_lhs => rw [(eq_nodalResidualPoly_roots hp).1, ← hsum, nodalResidualPoly_add]

end IsAlgClosed

end Polynomial

/-! ### 2. GMRES minimizing polynomial, uniqueness, and harmonic Ritz values -/

namespace Matrix

open scoped InnerProductSpace Matrix.Norms.L2Operator

section KrylovHelpers
variable {I 𝕜 : Type*} [RCLike 𝕜]

private lemma aeval_one_sub_X_mul_apply (f : Module.End 𝕜 (EuclideanSpace 𝕜 I)) (q : 𝕜[X])
    (v : EuclideanSpace 𝕜 I) :
    (aeval f (1 - X * q)) v = v - f ((aeval f q) v) := by
  rw [show aeval f (1 - X * q) = 1 - f * aeval f q by rw [map_sub, map_one, map_mul, aeval_X],
    LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp]

private lemma krylovSubspace_succ_le_sup_map (f : Module.End 𝕜 (EuclideanSpace 𝕜 I))
    (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    f.krylovSubspace v (k + 1) ≤ (𝕜 ∙ v) ⊔ (f.krylovSubspace v k).map f := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨_ | j, hj, rfl⟩
  · exact Submodule.mem_sup_left (by simp [Submodule.mem_span_singleton_self])
  · refine Submodule.mem_sup_right ⟨(f ^ j) v,
      f.pow_apply_mem_krylovSubspace v (Nat.lt_of_succ_lt_succ hj), ?_⟩
    change f ((f ^ j) v) = (f ^ (j + 1)) v
    rw [pow_succ', mul_apply_eq_comp]

private lemma finrank_degreeLT_eq (k : ℕ) : Module.finrank 𝕜 (Polynomial.degreeLT 𝕜 k) = k :=
  (Polynomial.degreeLTEquiv 𝕜 k).finrank_eq.trans (Module.finrank_fin_fun 𝕜)

private lemma finiteDimensional_degreeLT (k : ℕ) :
    FiniteDimensional 𝕜 (Polynomial.degreeLT 𝕜 k) :=
  Module.Finite.equiv (Polynomial.degreeLTEquiv 𝕜 k).symm

private lemma finrank_krylovSubspace_le (f : Module.End 𝕜 (EuclideanSpace 𝕜 I))
    (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    Module.finrank 𝕜 (f.krylovSubspace v k) ≤ k := by
  have : FiniteDimensional 𝕜 (Polynomial.degreeLT 𝕜 k) := finiteDimensional_degreeLT k
  rw [f.krylovSubspace_eq_map_degreeLT v k]
  exact (Submodule.finrank_map_le (f.krylovEval v) (Polynomial.degreeLT 𝕜 k)).trans_eq
    (finrank_degreeLT_eq k)

end KrylovHelpers

section GMRESPoly
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma injective_toEuclideanLin_of_isUnit {A : Matrix I I 𝕜} (hA : IsUnit A) :
    Function.Injective A.toEuclideanLin := fun x y hxy ↦ by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hinv := congr_arg A⁻¹.toEuclideanLin hxy
  simpa only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, nonsing_inv_mul A hdet,
    toLpLin_one, LinearMap.id_apply] using hinv

private lemma exists_ne_zero_eval_zero_ne_zero_of_aeval_eq_zero {A : Matrix I I 𝕜} (hA : IsUnit A)
    {r₀ : EuclideanSpace 𝕜 I} :
    ∀ {d : ℕ} {p : 𝕜[X]}, p ≠ 0 → p.natDegree ≤ d →
      (aeval A.toEuclideanLin p) r₀ = 0 →
      ∃ g : 𝕜[X], g ≠ 0 ∧ g.natDegree ≤ d ∧ g.eval 0 ≠ 0 ∧ (aeval A.toEuclideanLin g) r₀ = 0
  | 0, p, hp0, hp_deg, hp_ev => by
    have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp_deg)
    refine ⟨p, hp0, hp_deg, ?_, hp_ev⟩
    rw [← coeff_zero_eq_eval_zero]
    exact fun hc0 ↦ hp0 (by rw [hpC, hc0, map_zero])
  | d + 1, p, hp0, hp_deg, hp_ev => by
    by_cases hev0 : p.eval 0 = 0
    · have hfac : X * p.divX = p := by
        have hdiv := X_mul_divX_add p
        rwa [coeff_zero_eq_eval_zero, hev0, map_zero, add_zero] at hdiv
      have hdiv_ne : p.divX ≠ 0 := fun h0 ↦ hp0 (by rw [← hfac, h0, mul_zero])
      have hdiv_deg : p.divX.natDegree ≤ d := by
        have hmul_deg := natDegree_mul X_ne_zero hdiv_ne
        rw [hfac, natDegree_X] at hmul_deg
        omega
      have hdiv_ev : (aeval A.toEuclideanLin p.divX) r₀ = 0 := by
        apply injective_toEuclideanLin_of_isUnit hA
        rw [map_zero]
        have h1 : A.toEuclideanLin ((aeval A.toEuclideanLin p.divX) r₀) =
            (aeval A.toEuclideanLin (X * p.divX)) r₀ := by
          rw [map_mul, aeval_X, mul_apply_eq_comp]
        rw [h1, hfac, hp_ev]
      obtain ⟨g, hg0, hg_deg, hg_ev0, hg_ev⟩ :=
        exists_ne_zero_eval_zero_ne_zero_of_aeval_eq_zero hA hdiv_ne hdiv_deg hdiv_ev
      exact ⟨g, hg0, hg_deg.trans (Nat.le_succ d), hg_ev0, hg_ev⟩
    · exact ⟨p, hp0, hp_deg, hev0, hp_ev⟩

/-- **GMRES residual monotonicity**: for nonsingular `A` and `l ≤ m`, the Euclidean residual norm
`‖b - A x_k‖` is nonincreasing in the step index `k`. -/
theorem norm_sub_gmresIterate_le_of_le {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) {l m : ℕ} (hlm : l ≤ m) :
    ‖b - A.toEuclideanLin (A.gmresIterate b x₀ m)‖ ≤
      ‖b - A.toEuclideanLin (A.gmresIterate b x₀ l)‖ := by
  simpa only [Matrix.gmresResidual_def] using A.gmresResidual_antitone hA b x₀ hlm

/-- **GMRES non-termination ↔ full Krylov dimension**: for nonsingular `A` and `0 < l`, the
`(l - 1)`-th GMRES residual is nonzero iff $\dim_{\mathbb{K}} \mathcal{K}_l(A, r_0) = l$. -/
theorem sub_gmresIterate_pred_ne_zero_iff_finrank_krylovSubspace_eq {A : Matrix I I 𝕜}
    (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I) {l : ℕ} (hl : 0 < l) :
    b - A.toEuclideanLin (A.gmresIterate b x₀ (l - 1)) ≠ 0 ↔
      Module.finrank 𝕜
        (Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) l) = l := by
  rcases l with _ | k
  · omega
  rw [Nat.add_sub_cancel]
  set f : Module.End 𝕜 (EuclideanSpace 𝕜 I) := A.toEuclideanLin
  set r₀ : EuclideanSpace 𝕜 I := b - f x₀
  constructor
  · intro hr
    have hle : Module.finrank 𝕜 (f.krylovSubspace r₀ (k + 1)) ≤ k + 1 :=
      finrank_krylovSubspace_le f r₀ (k + 1)
    by_contra hne
    have hlt : Module.finrank 𝕜 ((Polynomial.degreeLT 𝕜 (k + 1)).map (f.krylovEval r₀)) <
        Module.finrank 𝕜 (Polynomial.degreeLT 𝕜 (k + 1)) := by
      rw [← f.krylovSubspace_eq_map_degreeLT r₀ (k + 1), finrank_degreeLT_eq (k := k + 1)]
      omega
    have : FiniteDimensional 𝕜 (Polynomial.degreeLT 𝕜 (k + 1)) :=
      finiteDimensional_degreeLT (k + 1)
    have hnot_inj : ¬ Function.Injective
        ((f.krylovEval r₀).domRestrict (Polynomial.degreeLT 𝕜 (k + 1))) := fun hinj ↦ by
      have heq : Module.finrank 𝕜 ((Polynomial.degreeLT 𝕜 (k + 1)).map (f.krylovEval r₀)) =
          Module.finrank 𝕜 (Polynomial.degreeLT 𝕜 (k + 1)) := by
        rw [← LinearMap.range_domRestrict]
        exact LinearMap.finrank_range_of_inj hinj
      exact hlt.ne heq
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
    push Not at hnot_inj
    obtain ⟨⟨p, hp_mem⟩, hp_ker, hp_ne⟩ := hnot_inj
    have hp0 : p ≠ 0 := fun h0 ↦ hp_ne (Subtype.ext h0)
    have hp_deg : p.natDegree ≤ k := by
      have hdeg_lt : p.degree < ((k + 1 : ℕ) : WithBot ℕ) := Polynomial.mem_degreeLT.mp hp_mem
      rw [degree_eq_natDegree hp0] at hdeg_lt
      have hnat_lt : p.natDegree < k + 1 := WithBot.coe_lt_coe.mp hdeg_lt
      omega
    have hp_ev : (aeval f p) r₀ = 0 := by simpa [LinearMap.mem_ker] using hp_ker
    obtain ⟨g, -, hg_deg, hg0, hg_ev⟩ :=
      exists_ne_zero_eval_zero_ne_zero_of_aeval_eq_zero hA hp0 hp_deg hp_ev
    let q : 𝕜[X] := C (g.eval 0)⁻¹ * g
    have hq_mem : q ∈ Polynomial.residualPolySet 𝕜 k := by
      refine Polynomial.mem_residualPolySet_iff.mpr ⟨Polynomial.mem_degreeLE.mpr ?_, ?_⟩
      · exact degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hg_deg)
      · rw [eval_mul, eval_C, inv_mul_cancel₀ hg0]
    have hq_ev : (aeval f q) r₀ = 0 := by
      rw [show aeval f q = (g.eval 0)⁻¹ • aeval f g by
        rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul],
        LinearMap.smul_apply, hg_ev, smul_zero]
    have hmin := (isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ k).2 ⟨q, hq_mem, rfl⟩
    dsimp only at hmin
    rw [hq_ev, norm_zero] at hmin
    exact hr (norm_eq_zero.mp (le_antisymm hmin (norm_nonneg _)))
  · intro hfin hr0
    let u : EuclideanSpace 𝕜 I := A.gmresIterate b x₀ k - x₀
    have hu_mem : u ∈ f.krylovSubspace r₀ k := gmresIterate_sub_mem_krylovSubspace hA b x₀ k
    have hfu : f u = r₀ := by
      rw [show u = A.gmresIterate b x₀ k - x₀ from rfl, map_sub]
      have hbx : f (A.gmresIterate b x₀ k) = b := (sub_eq_zero.mp hr0).symm
      rw [hbx]
    have hr₀_map : r₀ ∈ (f.krylovSubspace r₀ k).map f := ⟨u, hu_mem, hfu⟩
    have hsub : f.krylovSubspace r₀ (k + 1) ≤ (f.krylovSubspace r₀ k).map f :=
      (krylovSubspace_succ_le_sup_map f r₀ k).trans
        (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hr₀_map) le_rfl)
    have hle : Module.finrank 𝕜 (f.krylovSubspace r₀ (k + 1)) ≤ k :=
      (Submodule.finrank_mono hsub).trans
        ((Submodule.finrank_map_le f (f.krylovSubspace r₀ k)).trans
          (finrank_krylovSubspace_le f r₀ k))
    omega

/-- The canonical $l$-th GMRES minimizing residual polynomial
$p_l \in \mathcal{P}_l^{(1)}(\mathbb{K})$ satisfying $p_l(A) (b - A x_0) = b - A x_l$ for
nonsingular $A$ (with $p_0 = 1$). -/
noncomputable def gmresPoly (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) : ℕ → 𝕜[X]
  | 0 => 1
  | l + 1 =>
    let r₀ := b - A.toEuclideanLin x₀
    Classical.epsilon fun p : 𝕜[X] ↦
      p ∈ Polynomial.residualPolySet 𝕜 (l + 1) ∧
        (aeval A.toEuclideanLin p) r₀ = b - A.toEuclideanLin (A.gmresIterate b x₀ (l + 1))

/-- Definitional expansion of `Matrix.gmresPoly`. -/
theorem gmresPoly_def (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (l : ℕ) :
    A.gmresPoly b x₀ l =
      match l with
      | 0 => 1
      | k + 1 =>
        Classical.epsilon fun p : 𝕜[X] ↦
          p ∈ Polynomial.residualPolySet 𝕜 (k + 1) ∧
            (aeval A.toEuclideanLin p) (b - A.toEuclideanLin x₀) =
              b - A.toEuclideanLin (A.gmresIterate b x₀ (k + 1)) := by
  cases l <;> rfl

/-- At step `0`, `A.gmresPoly b x₀ 0 = 1` unconditionally. -/
@[simp, grind =] theorem gmresPoly_zero (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) :
    A.gmresPoly b x₀ 0 = 1 := by rfl

private lemma gmresPoly_spec {A : Matrix I I 𝕜} (hA : IsUnit A) (b x₀ : EuclideanSpace 𝕜 I)
    (l : ℕ) :
    A.gmresPoly b x₀ l ∈ Polynomial.residualPolySet 𝕜 l ∧
      (aeval A.toEuclideanLin (A.gmresPoly b x₀ l)) (b - A.toEuclideanLin x₀) =
        b - A.toEuclideanLin (A.gmresIterate b x₀ l) := by
  cases l with
  | zero =>
    exact ⟨Polynomial.one_mem_residualPolySet 0, by simp⟩
  | succ k =>
    have hex : ∃ p : 𝕜[X], p ∈ Polynomial.residualPolySet 𝕜 (k + 1) ∧
        (aeval A.toEuclideanLin p) (b - A.toEuclideanLin x₀) =
          b - A.toEuclideanLin (A.gmresIterate b x₀ (k + 1)) := by
      obtain ⟨p, hp⟩ := A.exists_isGmresResidualPoly hA b x₀ (k + 1)
      rw [Matrix.isGmresResidualPoly_iff, Matrix.gmresResidual_def] at hp
      exact ⟨p, hp⟩
    exact Classical.epsilon_spec hex

/-- For nonsingular `A`, `A.gmresPoly b x₀ l` belongs to `Polynomial.residualPolySet 𝕜 l`. -/
theorem gmresPoly_mem_residualPolySet {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (l : ℕ) :
    A.gmresPoly b x₀ l ∈ Polynomial.residualPolySet 𝕜 l :=
  (gmresPoly_spec hA b x₀ l).1

/-- For nonsingular `A`, evaluating `A.gmresPoly b x₀ l` at `A` on `b - A x₀` yields the $l$-th
GMRES residual `b - A (A.gmresIterate b x₀ l)`. -/
theorem aeval_gmresPoly_eq_sub_gmresIterate {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (l : ℕ) :
    (aeval A.toEuclideanLin (A.gmresPoly b x₀ l)) (b - A.toEuclideanLin x₀) =
      b - A.toEuclideanLin (A.gmresIterate b x₀ l) :=
  (gmresPoly_spec hA b x₀ l).2

/-- For nonsingular `A`, `A.gmresPoly b x₀ l` satisfies `Matrix.IsGmresResidualPoly`. -/
theorem isGmresResidualPoly_gmresPoly {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (l : ℕ) :
    A.IsGmresResidualPoly b x₀ l (A.gmresPoly b x₀ l) :=
  Matrix.isGmresResidualPoly_iff.mpr
    ⟨gmresPoly_mem_residualPolySet hA b x₀ l,
      (aeval_gmresPoly_eq_sub_gmresIterate hA b x₀ l).trans
        (A.gmresResidual_def b x₀ l).symm⟩

/-- **Uniqueness of `gmresPoly` by residual equality**: for nonsingular `A`, `0 < l`, and
`b - A x_{l-1} ≠ 0`, a polynomial `p ∈ residualPolySet 𝕜 l` satisfies `p(A) r₀ = b - A x_l` if and
only if `p = A.gmresPoly b x₀ l`. -/
theorem eq_gmresPoly_iff_aeval_eq {A : Matrix I I 𝕜} (hA : IsUnit A)
    {b x₀ : EuclideanSpace 𝕜 I} {l : ℕ} (hl : 0 < l)
    (hr : b - A.toEuclideanLin (A.gmresIterate b x₀ (l - 1)) ≠ 0) {p : 𝕜[X]}
    (hp : p ∈ Polynomial.residualPolySet 𝕜 l) :
    (aeval A.toEuclideanLin p) (b - A.toEuclideanLin x₀) =
      b - A.toEuclideanLin (A.gmresIterate b x₀ l) ↔ p = A.gmresPoly b x₀ l := by
  refine ⟨fun hp_ev ↦ ?_, fun h ↦ h ▸ aeval_gmresPoly_eq_sub_gmresIterate hA b x₀ l⟩
  set f : Module.End 𝕜 (EuclideanSpace 𝕜 I) := A.toEuclideanLin
  set r₀ : EuclideanSpace 𝕜 I := b - f x₀
  set p₀ : 𝕜[X] := A.gmresPoly b x₀ l
  rcases Polynomial.mem_residualPolySet_iff.mp hp with ⟨hp_deg, hp0⟩
  rcases Polynomial.mem_residualPolySet_iff.mp (gmresPoly_mem_residualPolySet hA b x₀ l) with
    ⟨hp₀_deg, hp₀0⟩
  have hfin : Module.finrank 𝕜 (f.krylovSubspace r₀ l) = l :=
    (sub_gmresIterate_pred_ne_zero_iff_finrank_krylovSubspace_eq hA b x₀ hl).mp hr
  have : FiniteDimensional 𝕜 (Polynomial.degreeLT 𝕜 l) := finiteDimensional_degreeLT l
  let φ : Polynomial.degreeLT 𝕜 l →ₗ[𝕜] f.krylovSubspace r₀ l :=
    (f.krylovEval r₀).restrict (p := Polynomial.degreeLT 𝕜 l) (q := f.krylovSubspace r₀ l)
      fun q hq ↦ by
        rw [f.krylovSubspace_eq_map_degreeLT r₀ l]
        exact Submodule.mem_map_of_mem hq
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rw [f.krylovSubspace_eq_map_degreeLT r₀ l] at hy
    rcases Submodule.mem_map.mp hy with ⟨q, hq, rfl⟩
    refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
    simp [φ]
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_degreeLT_eq (𝕜 := 𝕜) l).trans hfin.symm)).mpr hsurj
  have hdiff0 : (p - p₀).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, hp0, hp₀0, sub_self]
  have hfac : X * (p - p₀).divX = p - p₀ := by
    have hdiv := X_mul_divX_add (p - p₀)
    rwa [hdiff0, map_zero, add_zero] at hdiv
  have hdiv_lt : (p - p₀).divX ∈ Polynomial.degreeLT 𝕜 l := by
    rw [Polynomial.mem_degreeLT]
    rcases eq_or_ne (p - p₀) 0 with h0 | hne
    · simp [h0]
    · exact (degree_divX_lt hne).trans_le ((degree_sub_le p p₀).trans
        (max_le (Polynomial.mem_degreeLE.mp hp_deg) (Polynomial.mem_degreeLE.mp hp₀_deg)))
  have hfq0 : f ((aeval f (p - p₀).divX) r₀) = 0 := by
    have h1 : f ((aeval f (p - p₀).divX) r₀) = (aeval f (X * (p - p₀).divX)) r₀ := by
      rw [map_mul, aeval_X, mul_apply_eq_comp]
    have h2 : (aeval f (p - p₀)) r₀ = (aeval f p) r₀ - (aeval f p₀) r₀ := by
      rw [show aeval f (p - p₀) = aeval f p - aeval f p₀ from map_sub _ _ _, LinearMap.sub_apply]
    rw [h1, hfac, h2, hp_ev, aeval_gmresPoly_eq_sub_gmresIterate hA b x₀ l, sub_self]
  have hq0_ev : (aeval f (p - p₀).divX) r₀ = 0 :=
    injective_toEuclideanLin_of_isUnit hA (hfq0.trans (map_zero f).symm)
  have hdiv_zero : (p - p₀).divX = 0 := by
    have hφ : φ ⟨(p - p₀).divX, hdiv_lt⟩ = 0 := by
      apply Subtype.ext
      simpa [φ] using hq0_ev
    exact congr_arg Subtype.val (hinj (hφ.trans (map_zero φ).symm))
  exact sub_eq_zero.mp (by rw [← hfac, hdiv_zero, mul_zero])

/-- **Uniqueness of `gmresPoly` by residual norm minimization**: for nonsingular `A`, `0 < l`, and
`b - A x_{l-1} ≠ 0`, a polynomial `p ∈ residualPolySet 𝕜 l` satisfies
`‖p(A) r₀‖ ≤ ‖b - A x_l‖` if and only if `p = A.gmresPoly b x₀ l`. -/
theorem eq_gmresPoly_iff_norm_le {A : Matrix I I 𝕜} (hA : IsUnit A)
    {b x₀ : EuclideanSpace 𝕜 I} {l : ℕ} (hl : 0 < l)
    (hr : b - A.toEuclideanLin (A.gmresIterate b x₀ (l - 1)) ≠ 0) {p : 𝕜[X]}
    (hp : p ∈ Polynomial.residualPolySet 𝕜 l) :
    ‖(aeval A.toEuclideanLin p) (b - A.toEuclideanLin x₀)‖ ≤
      ‖b - A.toEuclideanLin (A.gmresIterate b x₀ l)‖ ↔ p = A.gmresPoly b x₀ l := by
  refine ⟨fun hle ↦ ?_, fun h ↦ by rw [h, aeval_gmresPoly_eq_sub_gmresIterate hA b x₀ l]⟩
  set f : Module.End 𝕜 (EuclideanSpace 𝕜 I) := A.toEuclideanLin
  set r₀ : EuclideanSpace 𝕜 I := b - f x₀
  set p₀ : 𝕜[X] := A.gmresPoly b x₀ l
  rcases Polynomial.mem_residualPolySet_iff.mp hp with ⟨hp_deg, hp0⟩
  rcases Polynomial.mem_residualPolySet_iff.mp (gmresPoly_mem_residualPolySet hA b x₀ l) with
    ⟨hp₀_deg, hp₀0⟩
  set u : EuclideanSpace 𝕜 I := (aeval f p) r₀
  set v : EuclideanSpace 𝕜 I := b - f (A.gmresIterate b x₀ l)
  have hv_eq : (aeval f p₀) r₀ = v := aeval_gmresPoly_eq_sub_gmresIterate hA b x₀ l
  let m : 𝕜[X] := C (2 : 𝕜)⁻¹ * (p + p₀)
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hm_mem : m ∈ Polynomial.residualPolySet 𝕜 l := by
    refine Polynomial.mem_residualPolySet_iff.mpr ⟨Polynomial.mem_degreeLE.mpr ?_, ?_⟩
    · exact degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
        ((natDegree_add_le p p₀).trans
          (max_le (natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp_deg))
            (natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp₀_deg)))))
    · rw [eval_mul, eval_C, eval_add, hp0, hp₀0, ← two_mul, mul_one, inv_mul_cancel₀ htwo]
  have hm_ev : (aeval f m) r₀ = (2 : 𝕜)⁻¹ • (u + v) := by
    have hmap : aeval f m = (2 : 𝕜)⁻¹ • (aeval f p + aeval f p₀) := by
      rw [map_mul, aeval_C, map_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hmap, LinearMap.smul_apply, LinearMap.add_apply, hv_eq]
  have hmin : ‖v‖ ≤ ‖(aeval f m) r₀‖ :=
    (isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ l).2 ⟨m, hm_mem, rfl⟩
  rw [hm_ev, norm_smul, norm_inv, RCLike.norm_ofNat, inv_mul_eq_div, le_div_iff₀ two_pos] at hmin
  have hsum_sq : (‖v‖ * 2) ^ 2 ≤ ‖u + v‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmin 2
  have hu_sq : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg u) hle 2
  have hpar := parallelogram_law_with_norm 𝕜 u v
  have hsub_sq : ‖u - v‖ ^ 2 ≤ 0 := by nlinarith
  have huv : u = v :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsub_sq (sq_nonneg _))))
  exact (eq_gmresPoly_iff_aeval_eq hA hl hr hp).mp huv

/-- **Exact degree characterization of `gmresPoly`**: for nonsingular `A`, `0 < l`, and
`b - A x_{l-1} ≠ 0`, strict residual norm decrease `‖b - A x_l‖ < ‖b - A x_{l-1}‖` holds if and
only if `(A.gmresPoly b x₀ l).natDegree = l`. -/
theorem natDegree_gmresPoly_eq_iff {A : Matrix I I 𝕜} (hA : IsUnit A)
    {b x₀ : EuclideanSpace 𝕜 I} {l : ℕ} (hl : 0 < l)
    (hr : b - A.toEuclideanLin (A.gmresIterate b x₀ (l - 1)) ≠ 0) :
    ‖b - A.toEuclideanLin (A.gmresIterate b x₀ l)‖ <
      ‖b - A.toEuclideanLin (A.gmresIterate b x₀ (l - 1))‖ ↔
      (A.gmresPoly b x₀ l).natDegree = l := by
  rcases Polynomial.mem_residualPolySet_iff.mp (gmresPoly_mem_residualPolySet hA b x₀ l) with
    ⟨hp_deg_le, hp0⟩
  have hp_deg : (A.gmresPoly b x₀ l).natDegree ≤ l :=
    natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp_deg_le)
  constructor
  · intro hlt
    by_contra hne
    have hdeg_pred : (A.gmresPoly b x₀ l).natDegree ≤ l - 1 := by omega
    have hmem_pred : A.gmresPoly b x₀ l ∈ Polynomial.residualPolySet 𝕜 (l - 1) :=
      Polynomial.mem_residualPolySet_iff.mpr
        ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le hdeg_pred), hp0⟩
    have hmin := (isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ (l - 1)).2
      ⟨A.gmresPoly b x₀ l, hmem_pred, rfl⟩
    dsimp only at hmin
    rw [aeval_gmresPoly_eq_sub_gmresIterate hA b x₀ l] at hmin
    exact hlt.not_ge hmin
  · intro hdeg
    have hle : ‖b - A.toEuclideanLin (A.gmresIterate b x₀ l)‖ ≤
        ‖b - A.toEuclideanLin (A.gmresIterate b x₀ (l - 1))‖ :=
      norm_sub_gmresIterate_le_of_le hA b x₀ (Nat.sub_le l 1)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    let q := A.gmresPoly b x₀ (l - 1)
    rcases Polynomial.mem_residualPolySet_iff.mp (gmresPoly_mem_residualPolySet hA b x₀ (l - 1))
      with ⟨hq_deg_le, hq0⟩
    have hq_mem : q ∈ Polynomial.residualPolySet 𝕜 l :=
      Polynomial.mem_residualPolySet_iff.mpr
        ⟨Polynomial.mem_degreeLE.mpr ((Polynomial.mem_degreeLE.mp hq_deg_le).trans
          (WithBot.coe_le_coe.mpr (Nat.sub_le l 1))), hq0⟩
    have hq_norm : ‖(aeval A.toEuclideanLin q) (b - A.toEuclideanLin x₀)‖ ≤
        ‖b - A.toEuclideanLin (A.gmresIterate b x₀ l)‖ := by
      rw [aeval_gmresPoly_eq_sub_gmresIterate hA b x₀ (l - 1), heq]
    have hqp : q = A.gmresPoly b x₀ l := (eq_gmresPoly_iff_norm_le hA hl hr hq_mem).mp hq_norm
    have hq_deg : q.natDegree ≤ l - 1 :=
      natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hq_deg_le)
    rw [hqp, hdeg] at hq_deg
    omega

/-- **Explicit step-1 GMRES minimizing polynomial**: for nonsingular `A` and nonzero initial
residual `r₀ = b - A x₀ ≠ 0`, `A.gmresPoly b x₀ 1 = 1 - C (⟪A r₀, r₀⟫_𝕜 / (‖A r₀‖ ^ 2 : 𝕜)) * X`. -/
theorem gmresPoly_one {A : Matrix I I 𝕜} (hA : IsUnit A) {b x₀ : EuclideanSpace 𝕜 I}
    (hr₀ : b - A.toEuclideanLin x₀ ≠ 0) :
    let r₀ := b - A.toEuclideanLin x₀
    A.gmresPoly b x₀ 1 =
      1 - C (⟪A.toEuclideanLin r₀, r₀⟫_𝕜 / (‖A.toEuclideanLin r₀‖ ^ 2 : 𝕜)) * X := by
  intro r₀
  set t : EuclideanSpace 𝕜 I := A.toEuclideanLin r₀
  have ht : t ≠ 0 := fun ht0 ↦
    hr₀ (injective_toEuclideanLin_of_isUnit hA (ht0.trans (map_zero _).symm))
  set ω₀ : 𝕜 := ⟪t, r₀⟫_𝕜 / ((‖t‖ ^ 2 : ℝ) : 𝕜)
  have hω₀_eq : ⟪t, r₀⟫_𝕜 / (‖t‖ ^ 2 : 𝕜) = ω₀ := by
    rw [← RCLike.ofReal_pow]
  rw [hω₀_eq]
  let p₁ : 𝕜[X] := 1 - C ω₀ * X
  have hp₁_mem : p₁ ∈ Polynomial.residualPolySet 𝕜 1 :=
    Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le
        (Polynomial.natDegree_one_sub_C_mul_X_le ω₀)), by simp [p₁]⟩
  have hp₁_ev : (aeval A.toEuclideanLin p₁) r₀ = r₀ - ω₀ • t := by
    have hmap : aeval A.toEuclideanLin p₁ = 1 - ω₀ • A.toEuclideanLin := by
      simp only [p₁]
      rw [map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
    rw [hmap, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply]
  obtain ⟨q, hq_lt, hgmres_eq⟩ := Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp
    (gmresPoly_mem_residualPolySet hA b x₀ 1)
  have hqC : q = C (q.coeff 0) := by
    rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE] at hq_lt
    exact eq_C_of_degree_le_zero (by simpa using hq_lt)
  have hgmres_ev : b - A.toEuclideanLin (A.gmresIterate b x₀ 1) = r₀ - (q.coeff 0) • t := by
    rw [← aeval_gmresPoly_eq_sub_gmresIterate hA b x₀ 1, hgmres_eq,
      aeval_one_sub_X_mul_apply]
    have hq_ev : (aeval A.toEuclideanLin q) r₀ = (q.coeff 0) • r₀ := by
      conv_lhs => rw [hqC]
      rw [aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    rw [hq_ev, map_smul]
  have hle : ‖(aeval A.toEuclideanLin p₁) r₀‖ ≤ ‖b - A.toEuclideanLin (A.gmresIterate b x₀ 1)‖ := by
    rw [hp₁_ev, hgmres_ev]
    exact norm_sub_bicgstab_smul_le r₀ ht (q.coeff 0)
  have hr_pred : b - A.toEuclideanLin (A.gmresIterate b x₀ (1 - 1)) ≠ 0 := by
    simpa using hr₀
  exact ((eq_gmresPoly_iff_norm_le hA Nat.one_pos hr_pred hp₁_mem).mp hle).symm

/-- The multiset of $l$-th *harmonic Ritz values* `(A.gmresPoly b x₀ l).roots` of `A` with respect
to `(b, x₀)`. -/
noncomputable def gmresHarmonicRitzValues (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I)
    (l : ℕ) : Multiset 𝕜 :=
  (A.gmresPoly b x₀ l).roots

/-- Definitional expansion of `Matrix.gmresHarmonicRitzValues`. -/
theorem gmresHarmonicRitzValues_def (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (l : ℕ) :
    A.gmresHarmonicRitzValues b x₀ l = (A.gmresPoly b x₀ l).roots := by rfl

/-- At step `0`, the harmonic Ritz multiset is empty (`0`). -/
@[simp, grind =] theorem gmresHarmonicRitzValues_zero (A : Matrix I I 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) :
    A.gmresHarmonicRitzValues b x₀ 0 = 0 := by
  simp [gmresHarmonicRitzValues_def]

/-- For nonsingular `A`, `0` is never a harmonic Ritz value. -/
theorem zero_notMem_gmresHarmonicRitzValues {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (l : ℕ) :
    (0 : 𝕜) ∉ A.gmresHarmonicRitzValues b x₀ l :=
  Polynomial.zero_notMem_roots_of_eval_zero_eq_one
    (Polynomial.mem_residualPolySet_iff.mp (gmresPoly_mem_residualPolySet hA b x₀ l)).2

/-- **Cao's singular-value lower bound for harmonic Ritz values** (Cao 1997): for nonsingular `A`,
`0 < l`, and `b - A x_{l-1} ≠ 0`, every harmonic Ritz value
`ν ∈ A.gmresHarmonicRitzValues b x₀ l` satisfies `ν ≠ 0` and `A.minSingularValue ≤ ‖ν‖`. -/
theorem minSingularValue_le_norm_of_mem_gmresHarmonicRitzValues {A : Matrix I I 𝕜}
    (hA : IsUnit A) {b x₀ : EuclideanSpace 𝕜 I} {l : ℕ} (hl : 0 < l)
    (hr : b - A.toEuclideanLin (A.gmresIterate b x₀ (l - 1)) ≠ 0) {ν : 𝕜}
    (hν : ν ∈ A.gmresHarmonicRitzValues b x₀ l) :
    ν ≠ 0 ∧ A.minSingularValue ≤ ‖ν‖ := by
  have hν0 : ν ≠ 0 := fun h0 ↦ zero_notMem_gmresHarmonicRitzValues hA b x₀ l (h0 ▸ hν)
  refine ⟨hν0, ?_⟩
  set p : 𝕜[X] := A.gmresPoly b x₀ l
  rcases Polynomial.mem_residualPolySet_iff.mp (gmresPoly_mem_residualPolySet hA b x₀ l) with
    ⟨hp_deg_le, hp0⟩
  have hp_root : IsRoot p ν := (mem_roots'.mp hν).2
  obtain ⟨g₀, hg₀⟩ := dvd_iff_isRoot.mpr hp_root
  let q : 𝕜[X] := C (-ν) * g₀
  have hp_fac : p = (1 - C ν⁻¹ * X) * q := by
    calc p = (1 : 𝕜[X]) * (X - C ν) * g₀ := by rw [hg₀, one_mul]
      _ = (C (-ν⁻¹) * C (-ν)) * (X - C ν) * g₀ := by
          rw [← C_mul, neg_mul_neg, inv_mul_cancel₀ hν0, map_one]
      _ = (C (-ν⁻¹) * (X - C ν)) * (C (-ν) * g₀) := by ring
      _ = (1 - C ν⁻¹ * X) * q := by rw [← Polynomial.one_sub_C_inv_mul_X_eq hν0]
  have hq_ev0 : q.eval 0 = 1 := by
    have hev : p.eval 0 = 1 := hp0
    rwa [hp_fac, eval_mul, eval_sub, eval_one, eval_mul, eval_X, mul_zero, sub_zero,
      one_mul] at hev
  have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_ev0
  have hlin_ne : (1 : 𝕜[X]) - C ν⁻¹ * X ≠ 0 := by
    rw [Polynomial.one_sub_C_inv_mul_X_eq hν0]
    exact mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hν0))) (X_sub_C_ne_zero ν)
  have hq_deg : q.natDegree ≤ l - 1 := by
    have hp_deg : p.natDegree ≤ l :=
      natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp_deg_le)
    rw [hp_fac, natDegree_mul hlin_ne hq_ne, Polynomial.natDegree_one_sub_C_inv_mul_X hν0] at hp_deg
    omega
  have hq_mem : q ∈ Polynomial.residualPolySet 𝕜 (l - 1) :=
    Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le hq_deg), hq_ev0⟩
  set f : Module.End 𝕜 (EuclideanSpace 𝕜 I) := A.toEuclideanLin
  set r₀ : EuclideanSpace 𝕜 I := b - f x₀
  set w : EuclideanSpace 𝕜 I := (aeval f q) r₀
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hmin := (isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ (l - 1)).2 ⟨q, hq_mem, rfl⟩
    dsimp only at hmin
    rw [show (aeval A.toEuclideanLin q) (b - A.toEuclideanLin x₀) = 0 from hw0, norm_zero] at hmin
    exact hr (norm_eq_zero.mp (le_antisymm hmin (norm_nonneg _)))
  have hfw_ne : f w ≠ 0 := fun hfw0 ↦
    hw_ne (injective_toEuclideanLin_of_isUnit hA (hfw0.trans (map_zero f).symm))
  have hpc_ev (c : 𝕜) : (aeval f ((1 - C c * X) * q)) r₀ = w - c • f w := by
    have hlin : aeval f (1 - C c * X) = 1 - c • f := by
      rw [map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
    rw [map_mul, mul_apply_eq_comp, show (aeval f q) r₀ = w from rfl, hlin,
      LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply]
  have hmin_c (c : 𝕜) : ‖w - ν⁻¹ • f w‖ ≤ ‖w - c • f w‖ := by
    have hlin_mem : (1 : 𝕜[X]) - C c * X ∈ Polynomial.residualPolySet 𝕜 1 :=
      Polynomial.mem_residualPolySet_iff.mpr
        ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le
          (Polynomial.natDegree_one_sub_C_mul_X_le c)), by simp⟩
    have hprod_mem : (1 - C c * X) * q ∈ Polynomial.residualPolySet 𝕜 l := by
      rw [show l = 1 + (l - 1) by omega]
      exact Polynomial.residualPolySet_mul hlin_mem hq_mem
    have hle := (isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ l).2
      ⟨(1 - C c * X) * q, hprod_mem, rfl⟩
    dsimp only at hle
    rw [← aeval_gmresPoly_eq_sub_gmresIterate hA b x₀ l,
      show A.gmresPoly b x₀ l = p from rfl, hp_fac] at hle
    change ‖(aeval f ((1 - C ν⁻¹ * X) * q)) r₀‖ ≤ ‖(aeval f ((1 - C c * X) * q)) r₀‖ at hle
    rwa [hpc_ev ν⁻¹, hpc_ev c] at hle
  let ω₀ : 𝕜 := ⟪f w, w⟫_𝕜 / ((‖f w‖ ^ 2 : ℝ) : 𝕜)
  have hnorm_eq : ‖w - ν⁻¹ • f w‖ = ‖w - ω₀ • f w‖ :=
    le_antisymm (hmin_c ω₀) (norm_sub_bicgstab_smul_le w hfw_ne ν⁻¹)
  have hν_inv_eq : ν⁻¹ = ω₀ := (norm_sub_smul_eq_bicgstab_iff w hfw_ne ν⁻¹).mp hnorm_eq
  have hfw_pos : 0 < ‖f w‖ := norm_pos_iff.mpr hfw_ne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν0
  have hnorm_inv : ‖ν‖⁻¹ ≤ ‖w‖ / ‖f w‖ := by
    have hn := congr_arg norm hν_inv_eq
    rw [norm_inv] at hn
    dsimp only [ω₀] at hn
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos (sq_pos_of_pos hfw_pos)] at hn
    calc ‖ν‖⁻¹ = ‖⟪f w, w⟫_𝕜‖ / ‖f w‖ ^ 2 := hn
      _ ≤ (‖f w‖ * ‖w‖) / ‖f w‖ ^ 2 :=
          div_le_div_of_nonneg_right (norm_inner_le_norm (f w) w) (sq_nonneg _)
      _ = ‖w‖ / ‖f w‖ := by
          have hne : ‖f w‖ ≠ 0 := hfw_pos.ne'
          field_simp
  have hfw_le : ‖f w‖ ≤ ‖ν‖ * ‖w‖ := by
    have hν_ne : ‖ν‖ ≠ 0 := hν_pos.ne'
    have hfw_ne' : ‖f w‖ ≠ 0 := hfw_pos.ne'
    calc ‖f w‖ = ‖ν‖ * (‖ν‖⁻¹ * ‖f w‖) := by field_simp
      _ ≤ ‖ν‖ * ((‖w‖ / ‖f w‖) * ‖f w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm_inv hfw_pos.le) hν_pos.le
      _ = ‖ν‖ * ‖w‖ := by field_simp
  have hcoerc : A.minSingularValue * ‖w‖ ≤ ‖ν‖ * ‖w‖ :=
    (A.minSingularValue_mul_norm_le w).trans hfw_le
  exact le_of_mul_le_mul_right hcoerc hw_pos

end GMRESPoly

section ComplexHarmonicRitz
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Over `ℂ`, `A.gmresHarmonicRitzValues b x₀ l` coincides with the canonical
`Matrix.harmonicRitzValues (A.gmresPoly b x₀ l)`. -/
theorem gmresHarmonicRitzValues_eq_harmonicRitzValues (A : Matrix I I ℂ)
    (b x₀ : EuclideanSpace ℂ I) (l : ℕ) :
    A.gmresHarmonicRitzValues b x₀ l = Matrix.harmonicRitzValues (A.gmresPoly b x₀ l) := by
  rw [gmresHarmonicRitzValues_def, Matrix.harmonicRitzValues_def]

/-- Over `ℂ`, for nonsingular `A`, `A.gmresPoly b x₀ l` factors canonically as the nodal residual
polynomial of its harmonic Ritz values `A.gmresHarmonicRitzValues b x₀ l`. -/
theorem gmresPoly_eq_nodalResidualPoly_gmresHarmonicRitzValues {A : Matrix I I ℂ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℂ I) (l : ℕ) :
    A.gmresPoly b x₀ l = Polynomial.nodalResidualPoly (A.gmresHarmonicRitzValues b x₀ l) :=
  (Polynomial.eq_nodalResidualPoly_roots
    (Polynomial.mem_residualPolySet_iff.mp (gmresPoly_mem_residualPolySet hA b x₀ l)).2).1

/-- Over `ℂ`, for nonsingular `A` and `0 < l`, strict residual decrease
`‖b - A x_l‖ < ‖b - A x_{l-1}‖` implies `(A.gmresHarmonicRitzValues b x₀ l).card = l`. -/
theorem card_gmresHarmonicRitzValues_eq_of_norm_lt {A : Matrix I I ℂ} (hA : IsUnit A)
    {b x₀ : EuclideanSpace ℂ I} {l : ℕ} (hl : 0 < l)
    (hlt : ‖b - A.toEuclideanLin (A.gmresIterate b x₀ l)‖ <
      ‖b - A.toEuclideanLin (A.gmresIterate b x₀ (l - 1))‖) :
    (A.gmresHarmonicRitzValues b x₀ l).card = l := by
  have hr : b - A.toEuclideanLin (A.gmresIterate b x₀ (l - 1)) ≠ 0 :=
    norm_ne_zero_iff.mp (((norm_nonneg _).trans_lt hlt).ne')
  have hcard := (Polynomial.eq_nodalResidualPoly_roots
    (Polynomial.mem_residualPolySet_iff.mp (gmresPoly_mem_residualPolySet hA b x₀ l)).2).2
  rw [gmresHarmonicRitzValues_def, hcard]
  exact (natDegree_gmresPoly_eq_iff hA hl hr).mp hlt

end ComplexHarmonicRitz

/-! ### 3. Eigenvalue condition numbers and rank-one spectral decomposition -/

section EigenvectorRightAndRankOneDefs
variable {I 𝕜 : Type*}

/-- The $i$-th right eigenvector column `v_i = V e_i` of `V : Matrix I I 𝕜` in
`EuclideanSpace 𝕜 I`. -/
def eigenvectorRight (V : Matrix I I 𝕜) (i : I) : EuclideanSpace 𝕜 I :=
  WithLp.toLp 2 (fun r ↦ V r i)

/-- Definitional expansion of `Matrix.eigenvectorRight`. -/
theorem eigenvectorRight_def (V : Matrix I I 𝕜) (i : I) :
    V.eigenvectorRight i = WithLp.toLp 2 (fun r ↦ V r i) := by rfl

@[simp, grind =] theorem ofLp_eigenvectorRight (V : Matrix I I 𝕜) (i : I) :
    (V.eigenvectorRight i).ofLp = fun r ↦ V r i := by rfl

section RCLikeDefs
variable [RCLike 𝕜]

@[simp, grind =] theorem eigenvectorRight_zero (i : I) :
    (0 : Matrix I I 𝕜).eigenvectorRight i = 0 := by
  apply WithLp.ofLp_injective 2; rfl

/-- The rank-one outer-product matrix $u w^* \in M_{I \times I}(\mathbb{K})$ with entries
`u_r * star(w_c)`. -/
def rankOneMatrix (u w : EuclideanSpace 𝕜 I) : Matrix I I 𝕜 :=
  Matrix.of fun r c ↦ u.ofLp r * star (w.ofLp c)

/-- Definitional expansion of `Matrix.rankOneMatrix`. -/
theorem rankOneMatrix_def (u w : EuclideanSpace 𝕜 I) :
    rankOneMatrix u w = Matrix.of fun r c ↦ u.ofLp r * star (w.ofLp c) := by rfl

@[simp, grind =] theorem rankOneMatrix_apply (u w : EuclideanSpace 𝕜 I) (r c : I) :
    rankOneMatrix u w r c = u.ofLp r * star (w.ofLp c) := by rfl

@[simp, grind =] theorem rankOneMatrix_zero_left (w : EuclideanSpace 𝕜 I) :
    rankOneMatrix (0 : EuclideanSpace 𝕜 I) w = 0 := by
  ext r c; simp

@[simp, grind =] theorem rankOneMatrix_zero_right (u : EuclideanSpace 𝕜 I) :
    rankOneMatrix u (0 : EuclideanSpace 𝕜 I) = 0 := by
  ext r c; simp

end RCLikeDefs
end EigenvectorRightAndRankOneDefs

section EigenpairConditioning
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- The $i$-th left eigenvector column `w_i = (V⁻¹)ᴴ e_i` of `V : Matrix I I 𝕜` in
`EuclideanSpace 𝕜 I`. -/
noncomputable def eigenvectorLeft (V : Matrix I I 𝕜) (i : I) : EuclideanSpace 𝕜 I :=
  WithLp.toLp 2 (fun r ↦ (V⁻¹)ᴴ r i)

/-- Definitional expansion of `Matrix.eigenvectorLeft`. -/
theorem eigenvectorLeft_def (V : Matrix I I 𝕜) (i : I) :
    V.eigenvectorLeft i = WithLp.toLp 2 (fun r ↦ (V⁻¹)ᴴ r i) := by rfl

@[simp, grind =] theorem ofLp_eigenvectorLeft (V : Matrix I I 𝕜) (i : I) :
    (V.eigenvectorLeft i).ofLp = fun r ↦ (V⁻¹)ᴴ r i := by rfl

@[simp, grind =] theorem eigenvectorLeft_zero (i : I) :
    (0 : Matrix I I 𝕜).eigenvectorLeft i = 0 := by
  apply WithLp.ofLp_injective 2
  ext r
  simp [eigenvectorLeft_def]

/-- The $i$-th individual eigenpair condition number
$\kappa_i(V) = \|w_i(V)\|_2 \|v_i(V)\|_2$ of `V : Matrix I I 𝕜`. -/
noncomputable def eigenpairCondNumber (V : Matrix I I 𝕜) (i : I) : ℝ :=
  ‖eigenvectorLeft V i‖ * ‖eigenvectorRight V i‖

/-- Definitional expansion of `Matrix.eigenpairCondNumber`. -/
theorem eigenpairCondNumber_def (V : Matrix I I 𝕜) (i : I) :
    V.eigenpairCondNumber i = ‖eigenvectorLeft V i‖ * ‖eigenvectorRight V i‖ := by rfl

@[simp, grind =] theorem eigenpairCondNumber_zero (i : I) :
    (0 : Matrix I I 𝕜).eigenpairCondNumber i = 0 := by
  simp [eigenpairCondNumber_def]

/-- Every eigenpair condition number is nonnegative. -/
theorem eigenpairCondNumber_nonneg (V : Matrix I I 𝕜) (i : I) :
    0 ≤ V.eigenpairCondNumber i :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Euclidean action of a rank-one matrix: `(rankOneMatrix u w).toEuclideanLin v = ⟪w, v⟫_𝕜 • u`. -/
@[simp, grind =] theorem toEuclideanLin_rankOneMatrix (u w v : EuclideanSpace 𝕜 I) :
    (rankOneMatrix u w).toEuclideanLin v = ⟪w, v⟫_𝕜 • u := by
  apply WithLp.ofLp_injective 2
  ext r
  simp only [toLpLin_apply, mulVec, dotProduct, rankOneMatrix_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Exact spectral operator norm of a rank-one matrix**: `‖rankOneMatrix u w‖ = ‖u‖ * ‖w‖`. -/
theorem l2_opNorm_rankOneMatrix (u w : EuclideanSpace 𝕜 I) :
    ‖rankOneMatrix u w‖ = ‖u‖ * ‖w‖ := by
  refine le_antisymm ?_ ?_
  · let T := (toEuclideanLin (𝕜 := 𝕜) (m := I) (n := I)).trans LinearMap.toContinuousLinearMap
      (rankOneMatrix u w)
    refine T.opNorm_le_bound (mul_nonneg (norm_nonneg u) (norm_nonneg w)) fun v ↦ ?_
    have hTv : T v = (rankOneMatrix u w).toEuclideanLin v := rfl
    rw [hTv, toEuclideanLin_rankOneMatrix, norm_smul]
    calc ‖⟪w, v⟫_𝕜‖ * ‖u‖ ≤ (‖w‖ * ‖v‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm w v) (norm_nonneg u)
      _ = ‖u‖ * ‖w‖ * ‖v‖ := by ring
  · rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let x : EuclideanSpace 𝕜 I := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
      have hx_norm : ‖x‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hw_pos),
          inv_mul_cancel₀ hw_pos.ne']
      have hact : ‖(rankOneMatrix u w).toEuclideanLin x‖ = ‖u‖ * ‖w‖ := by
        rw [toEuclideanLin_rankOneMatrix, inner_smul_right, inner_self_eq_norm_sq_to_K,
          ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, norm_smul, RCLike.norm_ofReal]
        have hw_ne : ‖w‖ ≠ 0 := hw_pos.ne'
        rw [show ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ by field_simp, abs_of_pos hw_pos, mul_comm]
      have hbound := (rankOneMatrix u w).l2_opNorm_mulVec x.ofLp
      change ‖(rankOneMatrix u w).toEuclideanLin x‖ ≤ ‖rankOneMatrix u w‖ * ‖x‖ at hbound
      rwa [hact, hx_norm, mul_one] at hbound

/-- Every eigenpair condition number is bounded above by the matrix spectral condition number:
`V.eigenpairCondNumber i ≤ V.l2CondNumber`. -/
theorem eigenpairCondNumber_le_l2CondNumber (V : Matrix I I 𝕜) (i : I) :
    V.eigenpairCondNumber i ≤ V.l2CondNumber := by
  let e : EuclideanSpace 𝕜 I := EuclideanSpace.single i 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hright_eq : V.eigenvectorRight i = V.toEuclideanLin e := by
    apply WithLp.ofLp_injective 2; ext r
    simp [e, eigenvectorRight_def, toLpLin_apply, EuclideanSpace.single]
  have hleft_eq : V.eigenvectorLeft i = (V⁻¹)ᴴ.toEuclideanLin e := by
    apply WithLp.ofLp_injective 2; ext r
    simp [e, eigenvectorLeft_def, toLpLin_apply, EuclideanSpace.single]
  have hright_le : ‖V.eigenvectorRight i‖ ≤ ‖V‖ := by
    have hb := V.l2_opNorm_mulVec e.ofLp
    change ‖V.toEuclideanLin e‖ ≤ ‖V‖ * ‖e‖ at hb
    rwa [← hright_eq, he_norm, mul_one] at hb
  have hleft_le : ‖V.eigenvectorLeft i‖ ≤ ‖V⁻¹‖ := by
    have hb := (V⁻¹)ᴴ.l2_opNorm_mulVec e.ofLp
    change ‖(V⁻¹)ᴴ.toEuclideanLin e‖ ≤ ‖(V⁻¹)ᴴ‖ * ‖e‖ at hb
    rwa [← hleft_eq, he_norm, mul_one, l2_opNorm_conjTranspose] at hb
  rw [eigenpairCondNumber_def, l2CondNumber_def, mul_comm ‖V‖ ‖V⁻¹‖]
  exact mul_le_mul hleft_le hright_le (norm_nonneg _) (norm_nonneg _)

/-- **Left-right eigenvector biorthogonality**: for nonsingular `V`,
`⟪V.eigenvectorLeft i, V.eigenvectorRight j⟫_𝕜 = if i = j then 1 else 0`. -/
theorem inner_eigenvectorLeft_eigenvectorRight {V : Matrix I I 𝕜} (hV : IsUnit V) (i j : I) :
    ⟪V.eigenvectorLeft i, V.eigenvectorRight j⟫_𝕜 = if i = j then 1 else 0 := by
  have hdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  have hmul : (V⁻¹ * V) i j = if i = j then (1 : 𝕜) else 0 := by
    rw [nonsing_inv_mul V hdet, Matrix.one_apply]
  rw [← hmul, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [ofLp_eigenvectorLeft, ofLp_eigenvectorRight, conjTranspose_apply, RCLike.inner_apply,
    ← RCLike.star_def, star_star]
  ring

/-- For nonsingular `V`, every eigenpair condition number satisfies
`1 ≤ V.eigenpairCondNumber i`. -/
theorem one_le_eigenpairCondNumber {V : Matrix I I 𝕜} (hV : IsUnit V) (i : I) :
    1 ≤ V.eigenpairCondNumber i := by
  have h1 : ‖⟪V.eigenvectorLeft i, V.eigenvectorRight i⟫_𝕜‖ = 1 := by
    rw [inner_eigenvectorLeft_eigenvectorRight hV i i]
    simp
  rw [eigenpairCondNumber_def, ← h1]
  exact norm_inner_le_norm _ _

/-- When `V` has orthonormal columns (`Vᴴ * V = 1`), every eigenpair condition number equals `1`. -/
theorem eigenpairCondNumber_eq_one_of_conjTranspose_mul_self {V : Matrix I I 𝕜}
    (hV : Vᴴ * V = 1) (i : I) :
    V.eigenpairCondNumber i = 1 := by
  have hVinv : V⁻¹ = Vᴴ := Matrix.inv_eq_left_inv hV
  have hleft_eq : V.eigenvectorLeft i = V.eigenvectorRight i := by
    apply WithLp.ofLp_injective 2
    ext r
    simp [hVinv]
  have hre := congr_arg RCLike.re (congr_fun (congr_fun hV i) i)
  have hnorm_sq : ‖V.eigenvectorRight i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [ofLp_eigenvectorRight, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq,
      map_sum, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      RCLike.one_re] using hre
  have hnorm : ‖V.eigenvectorRight i‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnorm_sq)
  rw [eigenpairCondNumber_def, hleft_eq, hnorm, mul_one]

/-- **Rank-one spectral decomposition**: `V * diagonal g * V⁻¹` expands as the sum of rank-one
projectors `g i • rankOneMatrix (V.eigenvectorRight i) (V.eigenvectorLeft i)`. -/
theorem mul_diagonal_mul_inv_eq_sum_rankOneMatrix (V : Matrix I I 𝕜) (g : I → 𝕜) :
    V * diagonal g * V⁻¹ =
      ∑ i : I, g i • rankOneMatrix (V.eigenvectorRight i) (V.eigenvectorLeft i) := by
  ext r c
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : (V * diagonal g) r i = V r i * g i := by simp [Matrix.mul_apply, diagonal_apply]
  rw [hdiag, Matrix.smul_apply, rankOneMatrix_apply, ofLp_eigenvectorRight,
    ofLp_eigenvectorLeft]
  dsimp only
  rw [conjTranspose_apply, star_star, smul_eq_mul]
  ring

/-- **Localized support spectral norm bound**: if `g i = 0` outside `S : Finset I`, then
`‖V * diagonal g * V⁻¹‖ ≤ ∑ i ∈ S, ‖g i‖ * V.eigenpairCondNumber i`. -/
theorem l2_opNorm_mul_diagonal_mul_inv_le_sum_of_support (V : Matrix I I 𝕜) (g : I → 𝕜)
    {S : Finset I} (hS : ∀ i ∉ S, g i = 0) :
    ‖V * diagonal g * V⁻¹‖ ≤ ∑ i ∈ S, ‖g i‖ * V.eigenpairCondNumber i := by
  have hsum_eq : (∑ i : I, g i • rankOneMatrix (V.eigenvectorRight i) (V.eigenvectorLeft i)) =
      ∑ i ∈ S, g i • rankOneMatrix (V.eigenvectorRight i) (V.eigenvectorLeft i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
    rw [hS i hiS, zero_smul]
  rw [mul_diagonal_mul_inv_eq_sum_rankOneMatrix V g, hsum_eq]
  calc ‖∑ i ∈ S, g i • rankOneMatrix (V.eigenvectorRight i) (V.eigenvectorLeft i)‖
      ≤ ∑ i ∈ S, ‖g i • rankOneMatrix (V.eigenvectorRight i) (V.eigenvectorLeft i)‖ :=
        norm_sum_le S _
    _ = ∑ i ∈ S, ‖g i‖ * V.eigenpairCondNumber i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, l2_opNorm_rankOneMatrix, eigenpairCondNumber_def,
          mul_comm ‖V.eigenvectorRight i‖ ‖V.eigenvectorLeft i‖]

/-- Global sum bound `‖V * diagonal g * V⁻¹‖ ≤ ∑ i : I, ‖g i‖ * V.eigenpairCondNumber i`. -/
theorem l2_opNorm_mul_diagonal_mul_inv_le_sum (V : Matrix I I 𝕜) (g : I → 𝕜) :
    ‖V * diagonal g * V⁻¹‖ ≤ ∑ i : I, ‖g i‖ * V.eigenpairCondNumber i :=
  l2_opNorm_mul_diagonal_mul_inv_le_sum_of_support V g fun _ hi ↦
    False.elim (hi (Finset.mem_univ _))

/-- Polynomial functional-calculus rank-one spectral expansion of a diagonalizable matrix
`A = V * diagonal d * V⁻¹`. -/
theorem aeval_eq_sum_rankOneMatrix {A V : Matrix I I 𝕜} {d : I → 𝕜} (hV : IsUnit V)
    (hAdiag : A = V * diagonal d * V⁻¹) (p : 𝕜[X]) :
    aeval A p =
      ∑ i : I, p.eval (d i) • rankOneMatrix (V.eigenvectorRight i) (V.eigenvectorLeft i) := by
  obtain ⟨k, rfl⟩ := hV
  rw [hAdiag, ← Matrix.coe_units_inv, aeval_conj_diagonal k p, Matrix.coe_units_inv,
    mul_diagonal_mul_inv_eq_sum_rankOneMatrix]

/-- Localized polynomial functional-calculus spectral norm bound: when `A = V * diagonal d * V⁻¹`
with `IsUnit V` and `p.eval (d i) = 0` for `i ∉ S`,
`‖aeval A p‖ ≤ ∑ i ∈ S, ‖p.eval (d i)‖ * V.eigenpairCondNumber i`. -/
theorem l2_opNorm_aeval_le_sum_of_support {A V : Matrix I I 𝕜} {d : I → 𝕜} (hV : IsUnit V)
    (hAdiag : A = V * diagonal d * V⁻¹) (p : 𝕜[X]) {S : Finset I}
    (hS : ∀ i ∉ S, p.eval (d i) = 0) :
    ‖aeval A p‖ ≤ ∑ i ∈ S, ‖p.eval (d i)‖ * V.eigenpairCondNumber i := by
  rw [aeval_eq_sum_rankOneMatrix hV hAdiag p, ← mul_diagonal_mul_inv_eq_sum_rankOneMatrix V]
  exact l2_opNorm_mul_diagonal_mul_inv_le_sum_of_support V (fun i ↦ p.eval (d i)) hS

end EigenpairConditioning

section ComplexEigenpair
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Over `ℂ`, `V.eigenpairCondNumber i` equals `Matrix.eigenvectorCond` applied to the left and
right eigenvector columns `(V⁻¹)ᴴ e_i` and `V e_i`. -/
theorem eigenpairCondNumber_eq_eigenvectorCond (V : Matrix I I ℂ) (i : I) :
    V.eigenpairCondNumber i =
      Matrix.eigenvectorCond ((V⁻¹)ᴴ.toEuclideanLin (EuclideanSpace.single i 1))
        (V.toEuclideanLin (EuclideanSpace.single i 1)) := by
  have hright : V.eigenvectorRight i = V.toEuclideanLin (EuclideanSpace.single i 1) := by
    apply WithLp.ofLp_injective 2; ext r
    simp [eigenvectorRight_def, toLpLin_apply, EuclideanSpace.single]
  have hleft : V.eigenvectorLeft i = (V⁻¹)ᴴ.toEuclideanLin (EuclideanSpace.single i 1) := by
    apply WithLp.ofLp_injective 2; ext r
    simp [eigenvectorLeft_def, toLpLin_apply, EuclideanSpace.single]
  rw [eigenpairCondNumber_def, Matrix.eigenvectorCond_def, hleft, hright]

end ComplexEigenpair

/-! ### 4. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section FinTwoWitnesses
variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Sharpness of Cao's singular-value bound on `Fin 2`**: for `A = diagonal ![1, 2]` and
`b = e_0`, `A` is nonsingular with `A.minSingularValue = 1 < 2 = ‖A‖`, `b - A 0 ≠ 0`, and
`1 ∈ A.gmresHarmonicRitzValues b 0 1` attains `‖(1 : 𝕜)‖ = A.minSingularValue`. -/
theorem exists_gmresHarmonicRitzValues_norm_eq_minSingularValue_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(1 : 𝕜), 2]
    let b : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
    IsUnit A ∧ A.minSingularValue = 1 ∧ ‖A‖ = 2 ∧
      b - A.toEuclideanLin (A.gmresIterate b 0 0) ≠ 0 ∧
      (1 : 𝕜) ∈ A.gmresHarmonicRitzValues b 0 1 ∧ ‖(1 : 𝕜)‖ = A.minSingularValue := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(1 : 𝕜), 2]
  set b : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hdet : A.det = 2 := by simp [A, det_diagonal, Fin.prod_univ_two]
  have hA : IsUnit A := A.isUnit_iff_isUnit_det.mpr (hdet ▸ htwo.isUnit)
  have hAinv : A⁻¹ = diagonal ![(1 : 𝕜), (2 : 𝕜)⁻¹] := Matrix.inv_eq_right_inv <| by
    rw [show A = diagonal ![(1 : 𝕜), 2] from rfl, diagonal_mul_diagonal]
    have hmul : (fun i : Fin 2 ↦ (![(1 : 𝕜), 2] i) * (![(1 : 𝕜), (2 : 𝕜)⁻¹] i)) = 1 := by
      funext i; fin_cases i <;> simp
    rw [hmul]; rfl
  have hnormA : ‖A‖ = 2 := by
    rw [show A = diagonal ![(1 : 𝕜), 2] from rfl, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(1 : 𝕜), 2] 1
  have hnormAinv : ‖A⁻¹‖ = 1 := by
    rw [hAinv, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm ![(1 : 𝕜), (2 : 𝕜)⁻¹] 0
  have hmin : A.minSingularValue = 1 := by
    have hinv := l2_opNorm_inv_eq_inv_singularValues_pred hA
    rw [hnormAinv] at hinv
    rw [minSingularValue_def, Fintype.card_fin]
    exact inv_eq_one.mp hinv.symm
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 := congr_fun (congr_arg WithLp.ofLp hb0) 0
    simp [b, EuclideanSpace.single] at h0
  have hr0 : b - A.toEuclideanLin (A.gmresIterate b 0 0) ≠ 0 := by simpa using hb_ne
  have hAb : A.toEuclideanLin b = b := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, b, toLpLin_apply, EuclideanSpace.single]
  have hb_norm : ‖b‖ = 1 := by simp [b]
  have hp1 : A.gmresPoly b 0 1 = 1 - X := by
    have h1 := gmresPoly_one hA (x₀ := 0) (by simpa using hb_ne)
    dsimp only at h1
    rw [map_zero, sub_zero, hAb, inner_self_eq_norm_sq_to_K, hb_norm] at h1
    simpa using h1
  have hmem : (1 : 𝕜) ∈ A.gmresHarmonicRitzValues b 0 1 := by
    rw [gmresHarmonicRitzValues_def, hp1, mem_roots']
    refine ⟨?_, by simp⟩
    intro h0
    have hev := congr_arg (eval 0) h0
    simp at hev
  exact ⟨hA, hmin, hnormA, hr0, hmem, by rw [norm_one, hmin]⟩

/-- **Strict eigenpair condition amplification on a non-normal `Fin 2` matrix**: for
`V = [[1, 1], [0, 1]]` and `A = V * diagonal ![1, 2] * V⁻¹ = [[1, 1], [0, 2]]`, `A` is non-normal
(`Aᴴ * A ≠ A * Aᴴ`) and `V.eigenpairCondNumber i = Real.sqrt 2 > 1` for every `i : Fin 2`. -/
theorem exists_nonnormal_eigenpairCondNumber_gt_one_fin_two :
    let V : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := V * diagonal ![(1 : 𝕜), 2] * V⁻¹
    IsUnit V ∧ Aᴴ * A ≠ A * Aᴴ ∧
      ∀ i : Fin 2, V.eigenpairCondNumber i = Real.sqrt 2 ∧ 1 < V.eigenpairCondNumber i := by
  dsimp only
  set V : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0
  set A : Matrix (Fin 2) (Fin 2) 𝕜 := V * diagonal ![(1 : 𝕜), 2] * V⁻¹
  have hdetV : V.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [V]
  have hV : IsUnit V := V.isUnit_iff_isUnit_det.mpr (hdetV ▸ isUnit_one)
  let W : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
  have hVinv : V⁻¹ = W := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, W, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_eq : A = Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 2 else 0 := by
    dsimp only [A]
    rw [hVinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, W, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]; ring
  have hnonnorm : Aᴴ * A ≠ A * Aᴴ := fun h ↦ by
    have h1 : (Aᴴ * A) 0 0 = 1 := by
      rw [hA_eq, Matrix.mul_apply, Fin.sum_univ_two]
      simp
    have h2 : (A * Aᴴ) 0 0 = 2 := by
      rw [hA_eq, Matrix.mul_apply, Fin.sum_univ_two]
      simp; ring
    have heq : (1 : 𝕜) = 2 := h1.symm.trans ((congr_fun (congr_fun h 0) 0).trans h2)
    exact one_ne_zero (by linear_combination -heq : (1 : 𝕜) = 0)
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  refine ⟨hV, hnonnorm, fun i ↦ ?_⟩
  have hcond : V.eigenpairCondNumber i = Real.sqrt 2 := by
    fin_cases i
    · change V.eigenpairCondNumber 0 = Real.sqrt 2
      have hr0 : ‖V.eigenvectorRight 0‖ = 1 := by
        have hsq : ‖V.eigenvectorRight 0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [V]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
      have hl0 : ‖V.eigenvectorLeft 0‖ = Real.sqrt 2 := by
        have hsq : ‖V.eigenvectorLeft 0‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [V, W, hVinv]; norm_num
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [eigenpairCondNumber_def, hl0, hr0, mul_one]
    · change V.eigenpairCondNumber 1 = Real.sqrt 2
      have hr1 : ‖V.eigenvectorRight 1‖ = Real.sqrt 2 := by
        have hsq : ‖V.eigenvectorRight 1‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [V]; norm_num
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hl1 : ‖V.eigenvectorLeft 1‖ = 1 := by
        have hsq : ‖V.eigenvectorLeft 1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [V, W, hVinv]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
      rw [eigenpairCondNumber_def, hl1, hr1, one_mul]
  exact ⟨hcond, hcond ▸ hsqrt_gt⟩

end FinTwoWitnesses

end Matrix
