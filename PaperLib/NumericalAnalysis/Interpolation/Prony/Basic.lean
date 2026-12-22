module

public import PaperLib.LinearAlgebra.Matrix.CompanionRegular
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Prony Exponential-Sum and Moment-Hankel Recovery

Algebraic and matrix-analytic theory of finite exponential-sum (power-sum) moment sequences
$h_m = \sum_{j=0}^{M-1} c_j z_j^m$, the annihilating Prony polynomial
$P_z(X) = \prod_{j=0}^{M-1} (X - z_j)$, Vieta elementary symmetric parameterizations, the
Frobenius–Prony companion matrix spectral bridge, symmetric Vandermonde congruence factorizations of
square Hankel matrices, Moore–Penrose pseudoinverse solvability in both full-rank and rank-deficient
over-parameterized ($M_0 \le M$) regimes, conversive $2M$-moment exact reconstruction theorems, and
rational hypothesis-sharpness witnesses (Prony 1795; Plonka, Potts, Steidl, and Tasche,
*Numerical Fourier Analysis*, Birkhäuser 2018, Chapter 10).

## Main declarations

* Moment sequences (`PaperLib.NumericalAnalysis`): `pronyMoment`, `pronyMoment_zero_modes`,
  `pronyMoment_zero_index`, `pronyMoment_add_weights`, `pronyMoment_smul_weights`,
  `pronyMoment_neg_nodes`.
* Prony polynomials and Vieta symmetric vectors (`PaperLib.NumericalAnalysis`): `pronyPoly`,
  `monic_pronyPoly`, `degree_pronyPoly`, `eval_pronyPoly`, `eval_pronyPoly_node`,
  `isRoot_pronyPoly_iff`, `coeff_pronyPoly_sub`, `pronyCoeffVec`, `revEsymmVec`,
  `pronyCoeffVec_neg`, `esymmCharPoly`, `esymmCharPoly_revEsymmVec`,
  `esymmCharPoly_eq_pronyPoly_iff`.
* Companion matrix spectral bridge (`PaperLib.NumericalAnalysis`): `pronyCompanion`,
  `charpoly_pronyCompanion`, `charpoly_pronyCompanion_pronyCoeffVec`,
  `charpoly_pronyCompanion_revEsymmVec`, `isRoot_charpoly_pronyCompanion_iff`.
* Annihilating linear recurrence and Hankel–Vandermonde factorization
  (`PaperLib.NumericalAnalysis`):
  `sum_pronyPoly_coeff_mul_pronyMoment`, `sum_pronyCoeffVec_mul_pronyMoment`, `hankelMatrix`,
  `hankelInitVec`, `hankelTailVec`, `isSymm_hankelMatrix`, `vandermonde_transpose_mulVec_weights`,
  `hankelMatrix_pronyMoment`, `det_hankelMatrix_pronyMoment`,
  `isUnit_hankelMatrix_pronyMoment_iff`, `isUnit_hankelMatrix_pronyMoment_neg_iff`.
* Hankel linear systems and Moore–Penrose solvability (`PaperLib.NumericalAnalysis`):
  `hankelMatrix_mulVec_pronyCoeffVec`, `hankelMatrix_neg_mulVec_revEsymmVec`,
  `neg_inv_hankelMatrix_mulVec_pronyMoment`, `neg_inv_hankelMatrix_neg_mulVec_pronyMoment`,
  `neg_pinv_hankelMatrix_mulVec_eq_neg_inv`, `neg_pinv_hankelMatrix_mulVec_pronyMoment`,
  `neg_pinv_hankelMatrix_neg_mulVec_pronyMoment`, `neg_hankelTailVec_pronyMoment_mem_range_mulVec`,
  `neg_hankelTailVec_pronyMoment_neg_mem_range_mulVec`,
  `hankelMatrix_mulVec_neg_pinv_pronyMoment`, `hankelMatrix_neg_mulVec_neg_pinv_pronyMoment`.
* Conversive $2M$-moment exact reconstruction (`PaperLib.NumericalAnalysis`):
  `pronyMoment_eq_of_hankel_mulVec`, `pronyMoment_neg_eq_of_hankel_mulVec`.
* Rational benchmarks and sharpness counterexamples (`PaperLib.NumericalAnalysis`):
  `isUnit_hankelMatrix_two_three_rat`, `neg_inv_hankelMatrix_two_three_rat`,
  `neg_pinv_hankelMatrix_two_three_rat`, `not_isUnit_hankelMatrix_coalescing_rat`,
  `not_isUnit_hankelMatrix_zero_weight_rat`, `hankelMatrix_mulVec_neg_pinv_zero_weight_rat`.

## References

* Narsimha Reddy Rapaka, Mohamed Kamel Riahi, *Generalized Fourier Series: An N log2(N)
  extension for aperiodic functions that eliminates Gibbs oscillations*, arXiv:2510.14731 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace PaperLib.NumericalAnalysis

/-! ### 1. Prony exponential-sum moments -/

section PronyMomentSemiring

variable {R : Type*} [CommSemiring R] {M : ℕ}

/-- The $m$-th **Prony moment** $h_m(z, c) = \sum_{j=0}^{M-1} c_j z_j^m$ associated with nodes
`z : Fin M → R` and weights `c : Fin M → R` over a commutative semiring `R`. -/
def pronyMoment (z c : Fin M → R) (m : ℕ) : R :=
  ∑ j, c j * z j ^ m

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.pronyMoment`. -/
theorem pronyMoment_def (z c : Fin M → R) (m : ℕ) :
    pronyMoment z c m = ∑ j, c j * z j ^ m := by rfl

/-- When there are zero modes (`M = 0`), every Prony moment vanishes. -/
@[simp, grind =] theorem pronyMoment_zero_modes (z c : Fin 0 → R) (m : ℕ) :
    pronyMoment z c m = 0 := by
  simp [pronyMoment]

/-- The zero-order Prony moment equals the sum of the weights $\sum_j c_j$. -/
@[simp, grind =] theorem pronyMoment_zero_index (z c : Fin M → R) :
    pronyMoment z c 0 = ∑ j, c j := by
  simp [pronyMoment]

/-- When all weights vanish, every Prony moment vanishes. -/
@[simp, grind =] theorem pronyMoment_zero_weights (z : Fin M → R) (m : ℕ) :
    pronyMoment z 0 m = 0 := by
  simp [pronyMoment]

/-- Additivity of `pronyMoment` in the weight vector `c`. -/
theorem pronyMoment_add_weights (z c₁ c₂ : Fin M → R) (m : ℕ) :
    pronyMoment z (c₁ + c₂) m = pronyMoment z c₁ m + pronyMoment z c₂ m := by
  simp [pronyMoment, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `pronyMoment` in the weight vector `c`. -/
theorem pronyMoment_smul_weights (a : R) (z c : Fin M → R) (m : ℕ) :
    pronyMoment z (a • c) m = a * pronyMoment z c m := by
  simp [pronyMoment, mul_assoc, Finset.mul_sum]

/-- Permutation invariance of `pronyMoment` under simultaneous reindexing of nodes and weights. -/
theorem pronyMoment_reindex (e : Fin M ≃ Fin M) (z c : Fin M → R) (m : ℕ) :
    pronyMoment (z ∘ e) (c ∘ e) m = pronyMoment z c m :=
  Equiv.sum_comp e fun j ↦ c j * z j ^ m

end PronyMomentSemiring

section PronyMomentRing

variable {R : Type*} [CommRing R] {M : ℕ}

/-- Negating all nodes multiplies the $m$-th Prony moment by $(-1)^m$. -/
theorem pronyMoment_neg_nodes (z c : Fin M → R) (m : ℕ) :
    pronyMoment (-z) c m = (-1 : R) ^ m * pronyMoment z c m := by
  rw [pronyMoment_def, pronyMoment_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.neg_apply, neg_eq_neg_one_mul (z j), mul_pow]
  ring

end PronyMomentRing

/-! ### 2. Prony polynomial, Vieta symmetric expansion, and companion matrix -/

section RevEsymmSemiring

variable {R : Type*} [CommSemiring R] {M : ℕ}

/-- The **reversed elementary symmetric vector** $e^{\mathrm{rev}}(\lambda) \in R^M$ with entries
`revEsymmVec lam k = (List.ofFn lam : Multiset R).esymm (M - k.val)` for `k : Fin M`, placing $e_M$
at index `0` and $e_1$ at index `M - 1`. -/
def revEsymmVec (lam : Fin M → R) : Fin M → R :=
  fun k ↦ (List.ofFn lam : Multiset R).esymm (M - k.val)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.revEsymmVec`. -/
theorem revEsymmVec_def (lam : Fin M → R) :
    revEsymmVec lam = fun k ↦ (List.ofFn lam : Multiset R).esymm (M - k.val) := by rfl

@[simp, grind =] theorem revEsymmVec_apply (lam : Fin M → R) (k : Fin M) :
    revEsymmVec lam k = (List.ofFn lam : Multiset R).esymm (M - k.val) := by rfl

/-- Explicit subset-product sum representation of `revEsymmVec lam k` over `powersetCard`. -/
theorem revEsymmVec_apply_eq_sum_powersetCard (lam : Fin M → R) (k : Fin M) :
    revEsymmVec lam k =
      ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard (M - k.val), ∏ j ∈ s, lam j := by
  rw [revEsymmVec_apply, List.ofFn_eq_map, ← Multiset.map_coe, ← Finset.val_univ_fin,
    Finset.esymm_map_val]

end RevEsymmSemiring

section PronyPoly

variable {R : Type*} [CommRing R] {M : ℕ}

/-- The monic **Prony polynomial** $P_z(X) = \prod_{j=0}^{M-1} (X - z_j) \in R[X]$ whose roots are
the nodes `z j`. -/
noncomputable def pronyPoly (z : Fin M → R) : R[X] :=
  ∏ j, (Polynomial.X - Polynomial.C (z j))

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.pronyPoly`. -/
theorem pronyPoly_def (z : Fin M → R) :
    pronyPoly z = ∏ j, (Polynomial.X - Polynomial.C (z j)) := by rfl

@[simp, grind =] theorem pronyPoly_zero_modes (z : Fin 0 → R) :
    pronyPoly z = 1 := by
  simp [pronyPoly]

private lemma multiset_map_ofFn_X_sub_C_prod (z : Fin M → R) :
    ((List.ofFn z : Multiset R).map fun t ↦ Polynomial.X - Polynomial.C t).prod = pronyPoly z := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe, ← Finset.val_univ_fin, Multiset.map_map, pronyPoly_def,
    Finset.prod_eq_multiset_prod]
  rfl

private lemma natDegree_pronyPoly [Nontrivial R] (z : Fin M → R) :
    (pronyPoly z).natDegree = M := by
  rw [← multiset_map_ofFn_X_sub_C_prod, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
  simp

private lemma natDegree_pronyPoly_le (z : Fin M → R) :
    (pronyPoly z).natDegree ≤ M := by
  nontriviality R
  exact (natDegree_pronyPoly z).le

/-- The Prony polynomial `pronyPoly z` is monic over any commutative ring `R`. -/
theorem monic_pronyPoly (z : Fin M → R) : (pronyPoly z).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (z j)

/-- Over any nontrivial commutative ring `R`, `pronyPoly z` has degree `M`. -/
theorem degree_pronyPoly [Nontrivial R] (z : Fin M → R) :
    (pronyPoly z).degree = M := by
  rw [Polynomial.degree_eq_natDegree (monic_pronyPoly z).ne_zero, natDegree_pronyPoly]

/-- The leading degree-`M` coefficient of `pronyPoly z` is `1`. -/
@[simp, grind =] theorem coeff_pronyPoly_self (z : Fin M → R) :
    (pronyPoly z).coeff M = 1 := by
  nontriviality R
  have hm : (pronyPoly z).coeff (pronyPoly z).natDegree = 1 := (monic_pronyPoly z).leadingCoeff
  rwa [natDegree_pronyPoly z] at hm

/-- Every coefficient of `pronyPoly z` strictly above degree `M` vanishes. -/
theorem coeff_pronyPoly_of_gt (z : Fin M → R) {k : ℕ} (hk : M < k) :
    (pronyPoly z).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_pronyPoly_le z).trans_lt hk)

/-- Evaluating `pronyPoly z` at `w : R` yields the product $\prod_j (w - z_j)$. -/
theorem eval_pronyPoly (z : Fin M → R) (w : R) :
    (pronyPoly z).eval w = ∏ j, (w - z j) := by
  simp [pronyPoly_def, Polynomial.eval_prod]

/-- Every node `z j` is a root of `pronyPoly z`. -/
@[simp] theorem eval_pronyPoly_node (z : Fin M → R) (j : Fin M) :
    (pronyPoly z).eval (z j) = 0 := by
  rw [eval_pronyPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (z j))

/-- Over an integral domain `R`, the roots of `pronyPoly z` are precisely the nodes `z j`. -/
theorem isRoot_pronyPoly_iff [IsDomain R] (z : Fin M → R) (w : R) :
    (pronyPoly z).IsRoot w ↔ ∃ j, w = z j := by
  rw [Polynomial.IsRoot.def, eval_pronyPoly, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- **Vieta's coefficient formula** for `pronyPoly z`: for `k ≤ M`, the `(M - k)`-th coefficient is
`(-1) ^ k * (List.ofFn z : Multiset R).esymm k`. -/
theorem coeff_pronyPoly_sub (z : Fin M → R) {k : ℕ} (hk : k ≤ M) :
    (pronyPoly z).coeff (M - k) = (-1 : R) ^ k * (List.ofFn z : Multiset R).esymm k := by
  have hcard_eq : (List.ofFn z : Multiset R).card = M := by simp
  have hcard : M - k ≤ (List.ofFn z : Multiset R).card := by
    rw [hcard_eq]
    exact Nat.sub_le M k
  rw [← multiset_map_ofFn_X_sub_C_prod,
    Multiset.prod_X_sub_C_coeff (List.ofFn z : Multiset R) hcard, hcard_eq, Nat.sub_sub_self hk]

/-- Complementary-index Vieta formula for `pronyPoly z`: for `k ≤ M`, the `k`-th coefficient is
`(-1) ^ (M - k) * (List.ofFn z : Multiset R).esymm (M - k)`. -/
theorem coeff_pronyPoly_of_le (z : Fin M → R) {k : ℕ} (hk : k ≤ M) :
    (pronyPoly z).coeff k = (-1 : R) ^ (M - k) * (List.ofFn z : Multiset R).esymm (M - k) := by
  simpa only [Nat.sub_sub_self hk] using coeff_pronyPoly_sub z (Nat.sub_le M k)

/-- The **Prony subleading coefficient vector** `pronyCoeffVec z : Fin M → R` collecting the
coefficients `(pronyPoly z).coeff k.val` for `0 ≤ k < M`. -/
noncomputable def pronyCoeffVec (z : Fin M → R) : Fin M → R :=
  fun k ↦ (pronyPoly z).coeff k.val

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.pronyCoeffVec`. -/
theorem pronyCoeffVec_def (z : Fin M → R) :
    pronyCoeffVec z = fun k ↦ (pronyPoly z).coeff k.val := by rfl

@[simp, grind =] theorem pronyCoeffVec_apply (z : Fin M → R) (k : Fin M) :
    pronyCoeffVec z k = (pronyPoly z).coeff k.val := by rfl

private lemma coeff_X_pow_add_sum_C_mul_X_pow_lt (p : Fin M → R) (k : Fin M) :
    (Polynomial.X ^ M + ∑ j : Fin M, Polynomial.C (p j) * Polynomial.X ^ j.val).coeff k.val =
      p k := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [k.isLt.ne, ↓reduceIte, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single k]
  · simp
  · intro j hj
    have hne : k.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    simp [hne]

/-- Monomial decomposition of `pronyPoly z` into `X ^ M` plus its subleading coefficient sum
`∑ k : Fin M, C (pronyCoeffVec z k) * X ^ k.val`. -/
theorem pronyPoly_eq_X_pow_add_sum (z : Fin M → R) :
    pronyPoly z =
      Polynomial.X ^ M + ∑ k : Fin M, Polynomial.C (pronyCoeffVec z k) * Polynomial.X ^ k.val := by
  ext n
  rcases lt_trichotomy n M with hn | heq | hn
  · rw [coeff_X_pow_add_sum_C_mul_X_pow_lt (pronyCoeffVec z) ⟨n, hn⟩, pronyCoeffVec_apply]
  · subst n
    rw [coeff_pronyPoly_self, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
      Polynomial.finsetSum_coeff]
    suffices ∑ k : Fin M, (Polynomial.C (pronyCoeffVec z k) * Polynomial.X ^ k.val).coeff M = 0 by
      rw [this, add_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : ¬ M = k.val := k.isLt.ne'
    simp [hne]
  · rw [coeff_pronyPoly_of_gt z hn, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.finsetSum_coeff]
    have hne : ¬ n = M := hn.ne'
    simp only [hne, ↓reduceIte, zero_add]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hkn : ¬ n = k.val := (k.isLt.trans hn).ne'
    simp [hkn]

/-- Relation between `pronyCoeffVec` and `revEsymmVec`:
`pronyCoeffVec lam k = (-1) ^ (M - k.val) * revEsymmVec lam k`. -/
theorem pronyCoeffVec_eq_sign_mul_revEsymmVec (lam : Fin M → R) (k : Fin M) :
    pronyCoeffVec lam k = (-1 : R) ^ (M - k.val) * revEsymmVec lam k := by
  rw [pronyCoeffVec_apply, coeff_pronyPoly_of_le lam k.isLt.le, revEsymmVec_apply]

/-- Negating the nodes removes the alternating Vieta signs:
`pronyCoeffVec (-lam) = revEsymmVec lam`. -/
@[simp, grind =] theorem pronyCoeffVec_neg (lam : Fin M → R) :
    pronyCoeffVec (-lam) = revEsymmVec lam := by
  ext k
  have hlist : List.ofFn (-lam) = (List.ofFn lam).map Neg.neg := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
    rfl
  have hofFn : (List.ofFn (-lam) : Multiset R) = (List.ofFn lam : Multiset R).map Neg.neg := by
    rw [hlist, Multiset.map_coe]
  rw [pronyCoeffVec_eq_sign_mul_revEsymmVec, revEsymmVec_apply, hofFn, Multiset.esymm_neg,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, revEsymmVec_apply]

/-- The **elementary symmetric characteristic polynomial**
`X ^ M + ∑ k : Fin M, (-1) ^ (M - k.val) * C (eRev k) * X ^ k.val` associated with a candidate
reversed elementary symmetric vector `eRev : Fin M → R`. -/
noncomputable def esymmCharPoly (eRev : Fin M → R) : R[X] :=
  Polynomial.X ^ M +
    ∑ k : Fin M, (-1 : R[X]) ^ (M - k.val) * Polynomial.C (eRev k) * Polynomial.X ^ k.val

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.esymmCharPoly`. -/
theorem esymmCharPoly_def (eRev : Fin M → R) :
    esymmCharPoly eRev =
      Polynomial.X ^ M +
        ∑ k : Fin M, (-1 : R[X]) ^ (M - k.val) * Polynomial.C (eRev k) * Polynomial.X ^ k.val := by
  rfl

private lemma esymmCharPoly_eq_X_pow_add_sum_C (eRev : Fin M → R) :
    esymmCharPoly eRev =
      Polynomial.X ^ M +
        ∑ k : Fin M, Polynomial.C ((-1 : R) ^ (M - k.val) * eRev k) * Polynomial.X ^ k.val := by
  rw [esymmCharPoly_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one]

/-- Evaluating `esymmCharPoly` on `revEsymmVec lam` recovers `pronyPoly lam`. -/
@[simp, grind =] theorem esymmCharPoly_revEsymmVec (lam : Fin M → R) :
    esymmCharPoly (revEsymmVec lam) = pronyPoly lam := by
  rw [esymmCharPoly_eq_X_pow_add_sum_C, pronyPoly_eq_X_pow_add_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← pronyCoeffVec_eq_sign_mul_revEsymmVec]

/-- Equivalence between `esymmCharPoly eRev = pronyPoly lam` and the negated-node Prony polynomial
identity `X ^ M + ∑ k : Fin M, C (eRev k) * X ^ k.val = pronyPoly (-lam)`. -/
theorem esymmCharPoly_eq_pronyPoly_iff {eRev lam : Fin M → R} :
    esymmCharPoly eRev = pronyPoly lam ↔
      Polynomial.X ^ M + ∑ k : Fin M, Polynomial.C (eRev k) * Polynomial.X ^ k.val =
        pronyPoly (-lam) := by
  rw [esymmCharPoly_eq_X_pow_add_sum_C]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [pronyPoly_eq_X_pow_add_sum (-lam)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrArg (fun q : R[X] ↦ q.coeff k.val) h
    rw [coeff_X_pow_add_sum_C_mul_X_pow_lt _ k, ← pronyCoeffVec_apply,
      pronyCoeffVec_eq_sign_mul_revEsymmVec] at hk
    have hsign : eRev k = revEsymmVec lam k := by
      calc
        eRev k = ((-1 : R) ^ (M - k.val) * (-1 : R) ^ (M - k.val)) * eRev k := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
        _ = (-1 : R) ^ (M - k.val) * ((-1 : R) ^ (M - k.val) * eRev k) := by ring
        _ = (-1 : R) ^ (M - k.val) * ((-1 : R) ^ (M - k.val) * revEsymmVec lam k) := by rw [hk]
        _ = ((-1 : R) ^ (M - k.val) * (-1 : R) ^ (M - k.val)) * revEsymmVec lam k := by ring
        _ = revEsymmVec lam k := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [hsign, pronyCoeffVec_neg]
  · rw [pronyPoly_eq_X_pow_add_sum lam]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrArg (fun q : R[X] ↦ q.coeff k.val) h
    rw [coeff_X_pow_add_sum_C_mul_X_pow_lt _ k, ← pronyCoeffVec_apply, pronyCoeffVec_neg] at hk
    rw [hk, ← pronyCoeffVec_eq_sign_mul_revEsymmVec]

end PronyPoly

section PronyCompanion

/-- The **Frobenius–Prony companion matrix** `pronyCompanion p` associated with subleading
coefficients `p : Fin M → R`, defined as `Matrix.kostantCompanion (p ∘ Fin.rev)` so that its
superdiagonal is `1` and its bottom row is `(-p 0, ..., -p (M - 1))`. -/
def pronyCompanion {R : Type*} [Zero R] [One R] [Neg R] {M : ℕ}
    (p : Fin M → R) : Matrix (Fin M) (Fin M) R :=
  Matrix.kostantCompanion (p ∘ Fin.rev)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.pronyCompanion`. -/
theorem pronyCompanion_def {R : Type*} [Zero R] [One R] [Neg R] {M : ℕ}
    (p : Fin M → R) :
    pronyCompanion p = Matrix.kostantCompanion (p ∘ Fin.rev) := by rfl

/-- Entry formula for `PaperLib.NumericalAnalysis.pronyCompanion`. -/
theorem pronyCompanion_apply {R : Type*} [Zero R] [One R] [Neg R] {M : ℕ}
    (p : Fin M → R) (i j : Fin M) :
    pronyCompanion p i j =
      if i.val + 1 = j.val then 1 else if i.val + 1 = M then -p j else 0 := by
  simp [pronyCompanion_def, Matrix.kostantCompanion_apply]

/-- The characteristic polynomial of `pronyCompanion p` is
`X ^ M + ∑ k : Fin M, C (p k) * X ^ k.val`. -/
theorem charpoly_pronyCompanion {R : Type*} [CommRing R] {M : ℕ} (p : Fin M → R) :
    (pronyCompanion p).charpoly =
      Polynomial.X ^ M + ∑ k : Fin M, Polynomial.C (p k) * Polynomial.X ^ k.val := by
  rw [pronyCompanion_def, Matrix.charpoly_kostantCompanion]
  simp [Function.comp_apply]

/-- The characteristic polynomial of `pronyCompanion (pronyCoeffVec z)` equals `pronyPoly z`. -/
@[simp, grind =] theorem charpoly_pronyCompanion_pronyCoeffVec {R : Type*} [CommRing R] {M : ℕ}
    (z : Fin M → R) :
    (pronyCompanion (pronyCoeffVec z)).charpoly = pronyPoly z := by
  rw [charpoly_pronyCompanion, ← pronyPoly_eq_X_pow_add_sum]

/-- The characteristic polynomial of `pronyCompanion (revEsymmVec lam)` equals
`pronyPoly (-lam)`. -/
@[simp, grind =] theorem charpoly_pronyCompanion_revEsymmVec {R : Type*} [CommRing R] {M : ℕ}
    (lam : Fin M → R) :
    (pronyCompanion (revEsymmVec lam)).charpoly = pronyPoly (-lam) := by
  rw [← pronyCoeffVec_neg, charpoly_pronyCompanion_pronyCoeffVec]

/-- Over an integral domain `R`, the roots of `(pronyCompanion (pronyCoeffVec z)).charpoly` are
precisely the nodes `z j`. -/
theorem isRoot_charpoly_pronyCompanion_iff {R : Type*} [CommRing R] [IsDomain R] {M : ℕ}
    (z : Fin M → R) (w : R) :
    ((pronyCompanion (pronyCoeffVec z)).charpoly).IsRoot w ↔ ∃ j, w = z j := by
  rw [charpoly_pronyCompanion_pronyCoeffVec, isRoot_pronyPoly_iff]

end PronyCompanion

/-! ### 3. Annihilating linear recurrence and Hankel–Vandermonde factorization -/

section AnnihilatingRecurrence

variable {R : Type*} [CommRing R] {M : ℕ}

/-- **Prony's annihilating linear difference recurrence**: the coefficients of `pronyPoly z`
annihilate every shifted window of `pronyMoment z c`. -/
theorem sum_pronyPoly_coeff_mul_pronyMoment (z c : Fin M → R) (m : ℕ) :
    ∑ k ∈ Finset.range (M + 1), (pronyPoly z).coeff k * pronyMoment z c (k + m) = 0 := by
  simp_rw [pronyMoment_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have heval :
      ∑ k ∈ Finset.range (M + 1), (pronyPoly z).coeff k * (c j * z j ^ (k + m)) =
        c j * z j ^ m * ∑ k ∈ Finset.range (M + 1), (pronyPoly z).coeff k * z j ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]
    ring
  rw [heval, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_pronyPoly_le z)) (z j),
    eval_pronyPoly_node, mul_zero]

/-- Inhomogeneous form of Prony's difference recurrence isolating the monic leading term:
`∑ k : Fin M, pronyCoeffVec z k * pronyMoment z c (k.val + m) = -pronyMoment z c (M + m)`. -/
theorem sum_pronyCoeffVec_mul_pronyMoment (z c : Fin M → R) (m : ℕ) :
    ∑ k : Fin M, pronyCoeffVec z k * pronyMoment z c (k.val + m) = -pronyMoment z c (M + m) := by
  have hsum := sum_pronyPoly_coeff_mul_pronyMoment z c m
  rw [Finset.sum_range_succ, coeff_pronyPoly_self, one_mul, ← Fin.sum_univ_eq_sum_range] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

end AnnihilatingRecurrence

section HankelDefs

/-- The order-`M` square **Hankel matrix** `hankelMatrix M h` with `(r, s)`-entry
`h (r.val + s.val)`. -/
def hankelMatrix {R : Type*} (M : ℕ) (h : ℕ → R) : Matrix (Fin M) (Fin M) R :=
  Matrix.of fun r s ↦ h (r.val + s.val)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.hankelMatrix`. -/
theorem hankelMatrix_def {R : Type*} (M : ℕ) (h : ℕ → R) :
    hankelMatrix M h = Matrix.of fun r s ↦ h (r.val + s.val) := by rfl

@[simp, grind =] theorem hankelMatrix_apply {R : Type*} (M : ℕ) (h : ℕ → R) (r s : Fin M) :
    hankelMatrix M h r s = h (r.val + s.val) := by rfl

/-- Every Hankel matrix `hankelMatrix M h` is symmetric. -/
theorem isSymm_hankelMatrix {R : Type*} (M : ℕ) (h : ℕ → R) :
    (hankelMatrix M h).IsSymm := by
  ext r s
  simp [Nat.add_comm]

@[simp, grind =] theorem transpose_hankelMatrix {R : Type*} (M : ℕ) (h : ℕ → R) :
    (hankelMatrix M h)ᵀ = hankelMatrix M h :=
  (isSymm_hankelMatrix M h).eq

/-- The **initial moment vector** `(h 0, ..., h (M - 1))` of length `M`. -/
def hankelInitVec {R : Type*} (M : ℕ) (h : ℕ → R) : Fin M → R :=
  fun r ↦ h r.val

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.hankelInitVec`. -/
theorem hankelInitVec_def {R : Type*} (M : ℕ) (h : ℕ → R) :
    hankelInitVec M h = fun r ↦ h r.val := by rfl

@[simp, grind =] theorem hankelInitVec_apply {R : Type*} (M : ℕ) (h : ℕ → R) (r : Fin M) :
    hankelInitVec M h r = h r.val := by rfl

/-- The **shifted tail moment vector** `(h M, ..., h (2 * M - 1))` of length `M`. -/
def hankelTailVec {R : Type*} (M : ℕ) (h : ℕ → R) : Fin M → R :=
  fun r ↦ h (M + r.val)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.hankelTailVec`. -/
theorem hankelTailVec_def {R : Type*} (M : ℕ) (h : ℕ → R) :
    hankelTailVec M h = fun r ↦ h (M + r.val) := by rfl

@[simp, grind =] theorem hankelTailVec_apply {R : Type*} (M : ℕ) (h : ℕ → R) (r : Fin M) :
    hankelTailVec M h r = h (M + r.val) := by rfl

end HankelDefs

section VandermondeCongruence

variable {R : Type*} [CommRing R] {M : ℕ}

/-- Multiplying the transposed Vandermonde matrix `(Matrix.vandermonde z)ᵀ` by the weight vector `c`
produces the initial moment vector `hankelInitVec M (pronyMoment z c)`. -/
theorem vandermonde_transpose_mulVec_weights (z c : Fin M → R) :
    (Matrix.vandermonde z).transpose *ᵥ c = hankelInitVec M (pronyMoment z c) := by
  ext r
  simp [Matrix.mulVec, dotProduct, pronyMoment_def, mul_comm]

/-- **Vandermonde congruence factorization** of the Prony moment Hankel matrix:
`hankelMatrix M (pronyMoment z c)` factors as
`(Matrix.vandermonde z)ᵀ * Matrix.diagonal c * Matrix.vandermonde z`. -/
theorem hankelMatrix_pronyMoment (z c : Fin M → R) :
    hankelMatrix M (pronyMoment z c) =
      (Matrix.vandermonde z).transpose * Matrix.diagonal c * Matrix.vandermonde z := by
  ext r s
  rw [hankelMatrix_apply, pronyMoment_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply,
    Matrix.vandermonde_apply, pow_add]
  ring

/-- **Determinant identity** for the Prony moment Hankel matrix:
`(hankelMatrix M (pronyMoment z c)).det = (Matrix.vandermonde z).det ^ 2 * ∏ j, c j`. -/
theorem det_hankelMatrix_pronyMoment (z c : Fin M → R) :
    (hankelMatrix M (pronyMoment z c)).det = (Matrix.vandermonde z).det ^ 2 * ∏ j, c j := by
  rw [hankelMatrix_pronyMoment, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  ring

end VandermondeCongruence

section HankelInvertibilityField

variable {K : Type*} [Field K] {M : ℕ}

/-- Over a field `K`, `hankelMatrix M (pronyMoment z c)` is invertible if and only if the nodes `z`
are pairwise distinct (`Function.Injective z`) and all weights `c j` are nonzero. -/
theorem isUnit_hankelMatrix_pronyMoment_iff (z c : Fin M → K) :
    IsUnit (hankelMatrix M (pronyMoment z c)) ↔ Function.Injective z ∧ ∀ j, c j ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_hankelMatrix_pronyMoment,
    mul_ne_zero_iff, ne_eq, sq_eq_zero_iff, ← ne_eq, Matrix.det_vandermonde_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  simp

/-- Over a field `K`, `hankelMatrix M (pronyMoment (-lam) w)` is invertible if and only if the
parameters `lam` are pairwise distinct and all weights `w j` are nonzero. -/
theorem isUnit_hankelMatrix_pronyMoment_neg_iff (lam w : Fin M → K) :
    IsUnit (hankelMatrix M (pronyMoment (-lam) w)) ↔ Function.Injective lam ∧ ∀ j, w j ≠ 0 := by
  rw [isUnit_hankelMatrix_pronyMoment_iff]
  refine and_congr_left' ⟨fun h i j hij ↦ h (by simp [hij]), fun h i j hij ↦ h (neg_inj.mp hij)⟩

end HankelInvertibilityField

/-! ### 4. Hankel linear systems and Moore–Penrose pseudoinverse solvability -/

section HankelLinearSystem

variable {R : Type*} [CommRing R] {M : ℕ}

/-- **Direct Prony–Hankel linear system**: the subleading Prony coefficient vector `pronyCoeffVec z`
solves
`hankelMatrix M (pronyMoment z c) *ᵥ pronyCoeffVec z = -hankelTailVec M (pronyMoment z c)`. -/
theorem hankelMatrix_mulVec_pronyCoeffVec (z c : Fin M → R) :
    hankelMatrix M (pronyMoment z c) *ᵥ pronyCoeffVec z =
      -hankelTailVec M (pronyMoment z c) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply, Pi.neg_apply, hankelTailVec_apply]
  calc
    ∑ s : Fin M, pronyMoment z c (r.val + s.val) * pronyCoeffVec z s
        = ∑ s : Fin M, pronyCoeffVec z s * pronyMoment z c (s.val + r.val) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Nat.add_comm r.val s.val, mul_comm]
    _ = -pronyMoment z c (M + r.val) := sum_pronyCoeffVec_mul_pronyMoment z c r.val

/-- **Negated-node Prony–Hankel linear system**: the reversed elementary symmetric vector
`revEsymmVec lam` solves the Hankel system for `pronyMoment (-lam) w`. -/
theorem hankelMatrix_neg_mulVec_revEsymmVec (lam w : Fin M → R) :
    hankelMatrix M (pronyMoment (-lam) w) *ᵥ revEsymmVec lam =
      -hankelTailVec M (pronyMoment (-lam) w) := by
  rw [← pronyCoeffVec_neg, hankelMatrix_mulVec_pronyCoeffVec]

private lemma pronyMoment_padZero {M₀ : ℕ} (hM : M₀ ≤ M) (z₀ c₀ : Fin M₀ → R) :
    pronyMoment (fun i : Fin M ↦ if hi : i.val < M₀ then z₀ ⟨i.val, hi⟩ else 0)
      (fun i : Fin M ↦ if hi : i.val < M₀ then c₀ ⟨i.val, hi⟩ else 0) =
      pronyMoment z₀ c₀ := by
  ext m
  rw [pronyMoment_def, pronyMoment_def]
  let f : Fin M → R := fun i ↦
    (if hi : i.val < M₀ then c₀ ⟨i.val, hi⟩ else 0) *
      (if hi : i.val < M₀ then z₀ ⟨i.val, hi⟩ else 0) ^ m
  change ∑ i : Fin M, f i = ∑ j : Fin M₀, c₀ j * z₀ j ^ m
  have hsub : ∑ i ∈ Finset.univ.map (Fin.castLEEmb hM), f i = ∑ i : Fin M, f i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hge : ¬ i.val < M₀ := fun hlt ↦
      hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [f, hge]
  rw [← hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [f, j.isLt]

/-- **Over-parameterized Hankel range membership** (`M₀ ≤ M`): over any commutative ring `R`, for
any true mode count `M₀ ≤ M` and any `z₀ c₀ : Fin M₀ → R`, the negated order-`M` tail vector lies
in the column space of `hankelMatrix M (pronyMoment z₀ c₀)`. -/
theorem neg_hankelTailVec_pronyMoment_mem_range_mulVec {M₀ : ℕ} (hM : M₀ ≤ M)
    (z₀ c₀ : Fin M₀ → R) :
    -hankelTailVec M (pronyMoment z₀ c₀) ∈
      Set.range (hankelMatrix M (pronyMoment z₀ c₀)).mulVec := by
  let z : Fin M → R := fun i ↦ if hi : i.val < M₀ then z₀ ⟨i.val, hi⟩ else 0
  let c : Fin M → R := fun i ↦ if hi : i.val < M₀ then c₀ ⟨i.val, hi⟩ else 0
  have hpad : pronyMoment z c = pronyMoment z₀ c₀ := pronyMoment_padZero hM z₀ c₀
  exact ⟨pronyCoeffVec z, by rw [← hpad, hankelMatrix_mulVec_pronyCoeffVec]⟩

/-- **Over-parameterized negated-node Hankel range membership** (`M₀ ≤ M`): over any commutative
ring `R`, for any `M₀ ≤ M` and any `lam₀ w₀ : Fin M₀ → R`,
`-hankelTailVec M (pronyMoment (-lam₀) w₀)` lies in
`Set.range (hankelMatrix M (pronyMoment (-lam₀) w₀)).mulVec`. -/
theorem neg_hankelTailVec_pronyMoment_neg_mem_range_mulVec {M₀ : ℕ} (hM : M₀ ≤ M)
    (lam₀ w₀ : Fin M₀ → R) :
    -hankelTailVec M (pronyMoment (-lam₀) w₀) ∈
      Set.range (hankelMatrix M (pronyMoment (-lam₀) w₀)).mulVec :=
  neg_hankelTailVec_pronyMoment_mem_range_mulVec hM (-lam₀) w₀

end HankelLinearSystem

section FullRankRecoveryField

variable {K : Type*} [Field K] {M : ℕ}

/-- **Full-rank inverse recovery of `pronyCoeffVec`**: over a field `K`, when the nodes `z` are
pairwise distinct and all weights `c j` are nonzero, solving the Hankel system via matrix inversion
uniquely recovers `pronyCoeffVec z`. -/
theorem neg_inv_hankelMatrix_mulVec_pronyMoment {z c : Fin M → K}
    (hz : Function.Injective z) (hc : ∀ j, c j ≠ 0) :
    -(hankelMatrix M (pronyMoment z c))⁻¹ *ᵥ hankelTailVec M (pronyMoment z c) =
      pronyCoeffVec z := by
  set H := hankelMatrix M (pronyMoment z c)
  have hdet : IsUnit H.det :=
    (Matrix.isUnit_iff_isUnit_det H).mp ((isUnit_hankelMatrix_pronyMoment_iff z c).mpr ⟨hz, hc⟩)
  calc
    -H⁻¹ *ᵥ hankelTailVec M (pronyMoment z c)
        = H⁻¹ *ᵥ (-hankelTailVec M (pronyMoment z c)) := by
          rw [Matrix.neg_mulVec, Matrix.mulVec_neg]
    _ = H⁻¹ *ᵥ (H *ᵥ pronyCoeffVec z) := by rw [← hankelMatrix_mulVec_pronyCoeffVec]
    _ = (H⁻¹ * H) *ᵥ pronyCoeffVec z := by rw [Matrix.mulVec_mulVec]
    _ = pronyCoeffVec z := by rw [H.nonsing_inv_mul hdet, Matrix.one_mulVec]

/-- **Full-rank inverse recovery of `revEsymmVec`**: over a field `K`, when `lam` is injective and
all weights `w j` are nonzero, solving the negated-node Hankel system via matrix inversion uniquely
recovers `revEsymmVec lam`. -/
theorem neg_inv_hankelMatrix_neg_mulVec_pronyMoment {lam w : Fin M → K}
    (hlam : Function.Injective lam) (hw : ∀ j, w j ≠ 0) :
    -(hankelMatrix M (pronyMoment (-lam) w))⁻¹ *ᵥ hankelTailVec M (pronyMoment (-lam) w) =
      revEsymmVec lam := by
  have hinj : Function.Injective (-lam) := fun i j hij ↦ hlam (neg_inj.mp hij)
  rw [← pronyCoeffVec_neg]
  exact neg_inv_hankelMatrix_mulVec_pronyMoment hinj hw

end FullRankRecoveryField

section MoorePenroseRecovery

variable {K : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K] {M : ℕ}

/-- When `hankelMatrix M h` is invertible over a star-ordered field `K`, the Moore–Penrose
estimator `-(hankelMatrix M h).pinv *ᵥ hankelTailVec M h` coincides with the nonsingular inverse
solution `-(hankelMatrix M h)⁻¹ *ᵥ hankelTailVec M h`. -/
theorem neg_pinv_hankelMatrix_mulVec_eq_neg_inv {h : ℕ → K}
    (hH : IsUnit (hankelMatrix M h)) :
    -(hankelMatrix M h).pinv *ᵥ hankelTailVec M h =
      -(hankelMatrix M h)⁻¹ *ᵥ hankelTailVec M h := by
  rw [Matrix.IsUnit.pinv_eq_inv hH]

/-- Over a star-ordered field `K`, under pairwise distinct nodes `z` and nonzero weights `c`, the
Moore–Penrose Hankel estimator uniquely recovers `pronyCoeffVec z`. -/
theorem neg_pinv_hankelMatrix_mulVec_pronyMoment {z c : Fin M → K}
    (hz : Function.Injective z) (hc : ∀ j, c j ≠ 0) :
    -(hankelMatrix M (pronyMoment z c)).pinv *ᵥ hankelTailVec M (pronyMoment z c) =
      pronyCoeffVec z := by
  rw [neg_pinv_hankelMatrix_mulVec_eq_neg_inv
      ((isUnit_hankelMatrix_pronyMoment_iff z c).mpr ⟨hz, hc⟩),
    neg_inv_hankelMatrix_mulVec_pronyMoment hz hc]

/-- Over a star-ordered field `K`, under pairwise distinct `lam` and nonzero weights `w`, the
Moore–Penrose negated-node Hankel estimator uniquely recovers `revEsymmVec lam`. -/
theorem neg_pinv_hankelMatrix_neg_mulVec_pronyMoment {lam w : Fin M → K}
    (hlam : Function.Injective lam) (hw : ∀ j, w j ≠ 0) :
    -(hankelMatrix M (pronyMoment (-lam) w)).pinv *ᵥ hankelTailVec M (pronyMoment (-lam) w) =
      revEsymmVec lam := by
  rw [neg_pinv_hankelMatrix_mulVec_eq_neg_inv
      ((isUnit_hankelMatrix_pronyMoment_neg_iff lam w).mpr ⟨hlam, hw⟩),
    neg_inv_hankelMatrix_neg_mulVec_pronyMoment hlam hw]

/-- **Rank-deficient / over-parameterized Moore–Penrose consistency (`M₀ ≤ M`)**: over a
star-ordered field `K`, for any `z₀ c₀ : Fin M₀ → K` with `M₀ ≤ M`, the vector
`-(hankelMatrix M (pronyMoment z₀ c₀)).pinv *ᵥ hankelTailVec M (pronyMoment z₀ c₀)` solves the
order-`M` Hankel system exactly. -/
theorem hankelMatrix_mulVec_neg_pinv_pronyMoment {M₀ : ℕ} (hM : M₀ ≤ M)
    (z₀ c₀ : Fin M₀ → K) :
    hankelMatrix M (pronyMoment z₀ c₀) *ᵥ
        (-(hankelMatrix M (pronyMoment z₀ c₀)).pinv *ᵥ hankelTailVec M (pronyMoment z₀ c₀)) =
      -hankelTailVec M (pronyMoment z₀ c₀) := by
  set H := hankelMatrix M (pronyMoment z₀ c₀)
  have hIn : H.IsInnerInverse H.pinv := (Matrix.isMoorePenroseInverse_pinv H).isInnerInverse
  have hsol : ∃ x : Fin M → K, H *ᵥ x = -hankelTailVec M (pronyMoment z₀ c₀) :=
    neg_hankelTailVec_pronyMoment_mem_range_mulVec hM z₀ c₀
  have hpinv := hIn.exists_mulVec_eq_iff.mp hsol
  simpa only [Matrix.neg_mulVec, Matrix.mulVec_neg] using hpinv

/-- **Rank-deficient / over-parameterized negated-node Moore–Penrose consistency (`M₀ ≤ M`)**: over
a star-ordered field `K`, for any `lam₀ w₀ : Fin M₀ → K` with `M₀ ≤ M`, the vector
`-(hankelMatrix M (pronyMoment (-lam₀) w₀)).pinv *ᵥ hankelTailVec M (pronyMoment (-lam₀) w₀)` solves
the order-`M` negated-node Hankel system exactly. -/
theorem hankelMatrix_neg_mulVec_neg_pinv_pronyMoment {M₀ : ℕ} (hM : M₀ ≤ M)
    (lam₀ w₀ : Fin M₀ → K) :
    hankelMatrix M (pronyMoment (-lam₀) w₀) *ᵥ
        (-(hankelMatrix M (pronyMoment (-lam₀) w₀)).pinv *ᵥ
          hankelTailVec M (pronyMoment (-lam₀) w₀)) =
      -hankelTailVec M (pronyMoment (-lam₀) w₀) :=
  hankelMatrix_mulVec_neg_pinv_pronyMoment hM (-lam₀) w₀

end MoorePenroseRecovery

/-! ### 5. Conversive `2M`-moment exact reconstruction -/

section ConversiveReconstruction

variable {K : Type*} [Field K] {M : ℕ}

/-- **Conversive `2M`-moment Prony reconstruction theorem**: given an arbitrary sequence
`h : ℕ → K`, a candidate coefficient vector `p : Fin M → K` solving
`hankelMatrix M h *ᵥ p = -hankelTailVec M h`, and pairwise distinct roots `z : Fin M → K` satisfying
`X ^ M + ∑ k : Fin M, C (p k) * X ^ k.val = pronyPoly z`, the Vandermonde-reconstructed weights
`c = ((Matrix.vandermonde z)ᵀ)⁻¹ *ᵥ hankelInitVec M h` reproduce `h m` for all `m < 2 * M`. -/
theorem pronyMoment_eq_of_hankel_mulVec {h : ℕ → K} {p z : Fin M → K}
    (hh : hankelMatrix M h *ᵥ p = -hankelTailVec M h)
    (hp : Polynomial.X ^ M + ∑ k : Fin M, Polynomial.C (p k) * Polynomial.X ^ k.val = pronyPoly z)
    (hz : Function.Injective z) {m : ℕ} (hm : m < 2 * M) :
    pronyMoment z (((Matrix.vandermonde z).transpose)⁻¹ *ᵥ hankelInitVec M h) m = h m := by
  set c : Fin M → K := ((Matrix.vandermonde z).transpose)⁻¹ *ᵥ hankelInitVec M h
  have hp_eq : p = pronyCoeffVec z := by
    ext k
    have hk := congrArg (fun q : K[X] ↦ q.coeff k.val) hp
    rwa [coeff_X_pow_add_sum_C_mul_X_pow_lt p k, ← pronyCoeffVec_apply] at hk
  have hVT_det : IsUnit ((Matrix.vandermonde z).transpose).det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hinit : hankelInitVec M (pronyMoment z c) = hankelInitVec M h := by
    rw [← vandermonde_transpose_mulVec_weights, Matrix.mulVec_mulVec,
      ((Matrix.vandermonde z).transpose).mul_nonsing_inv hVT_det, Matrix.one_mulVec]
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnM : n < M
    · exact congrFun hinit ⟨n, hnM⟩
    · let r : Fin M := ⟨n - M, by omega⟩
      have hnr : M + r.val = n := by
        dsimp [r]
        omega
      have hrec_model := congrFun (hankelMatrix_mulVec_pronyCoeffVec z c) r
      have hrec_data := congrFun hh r
      simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply, Pi.neg_apply, hankelTailVec_apply,
        hnr, ← hp_eq] at hrec_model hrec_data
      have hmodel_eq :
          pronyMoment z c n = -∑ s : Fin M, pronyMoment z c (r.val + s.val) * p s := by
        rw [← neg_neg (pronyMoment z c n), ← hrec_model]
      have hdata_eq : h n = -∑ s : Fin M, h (r.val + s.val) * p s := by
        rw [← neg_neg (h n), ← hrec_data]
      rw [hmodel_eq, hdata_eq]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hslt : r.val + s.val < n := by
        have := s.isLt
        omega
      rw [ih (r.val + s.val) hslt (hslt.trans hm)]

/-- **Conversive `2M`-moment Prony reconstruction for negated nodes**: given an arbitrary sequence
`h : ℕ → K`, a vector `eRev : Fin M → K` solving `hankelMatrix M h *ᵥ eRev = -hankelTailVec M h`,
and pairwise distinct `lam : Fin M → K` satisfying `esymmCharPoly eRev = pronyPoly lam`, the
reconstructed weights `w = ((Matrix.vandermonde (-lam))ᵀ)⁻¹ *ᵥ hankelInitVec M h` satisfy
`pronyMoment (-lam) w m = h m` for all `m < 2 * M`. -/
theorem pronyMoment_neg_eq_of_hankel_mulVec {h : ℕ → K} {eRev lam : Fin M → K}
    (hh : hankelMatrix M h *ᵥ eRev = -hankelTailVec M h)
    (he : esymmCharPoly eRev = pronyPoly lam)
    (hlam : Function.Injective lam) {m : ℕ} (hm : m < 2 * M) :
    pronyMoment (-lam) (((Matrix.vandermonde (-lam)).transpose)⁻¹ *ᵥ hankelInitVec M h) m =
      h m := by
  have hp : Polynomial.X ^ M + ∑ k : Fin M, Polynomial.C (eRev k) * Polynomial.X ^ k.val =
      pronyPoly (-lam) := esymmCharPoly_eq_pronyPoly_iff.mp he
  have hinj : Function.Injective (-lam) := fun i j hij ↦ hlam (neg_inj.mp hij)
  exact pronyMoment_eq_of_hankel_mulVec hh hp hinj hm

end ConversiveReconstruction

/-! ### 6. Concrete rational benchmarks and hypothesis-sharpness witnesses -/

section RationalBenchmarks

private lemma injective_two_three_rat : Function.Injective ![(2 : ℚ), 3] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma weights_one_neg_one_ne_zero : ∀ j : Fin 2, (![(1 : ℚ), -1] : Fin 2 → ℚ) j ≠ 0 := by
  intro j
  fin_cases j <;> norm_num

private lemma pronyCoeffVec_two_three_rat :
    pronyCoeffVec ![(2 : ℚ), 3] = ![(6 : ℚ), -5] := by
  have hpoly : pronyPoly ![(2 : ℚ), 3] = Polynomial.X ^ 2 - 5 * Polynomial.X + 6 := by
    rw [pronyPoly_def, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat]
    ring
  ext k
  fin_cases k <;> simp [pronyCoeffVec_apply, hpoly]

/-- Two-mode benchmark over `ℚ` with distinct nodes `![2, 3]` and nonzero weights `![1, -1]`: the
order-`2` Prony Hankel matrix is invertible. -/
theorem isUnit_hankelMatrix_two_three_rat :
    IsUnit (hankelMatrix 2 (pronyMoment ![(2 : ℚ), 3] ![(1 : ℚ), -1])) :=
  (isUnit_hankelMatrix_pronyMoment_iff ![(2 : ℚ), 3] ![(1 : ℚ), -1]).mpr
    ⟨injective_two_three_rat, weights_one_neg_one_ne_zero⟩

/-- Exact inverse recovery of the Prony polynomial coefficients `![6, -5]` of `(X - 2)(X - 3)` from
the two-mode rational moment sequence `h_m = 2^m - 3^m`. -/
theorem neg_inv_hankelMatrix_two_three_rat :
    -(hankelMatrix 2 (pronyMoment ![(2 : ℚ), 3] ![(1 : ℚ), -1]))⁻¹ *ᵥ
        hankelTailVec 2 (pronyMoment ![(2 : ℚ), 3] ![(1 : ℚ), -1]) =
      ![(6 : ℚ), -5] := by
  rw [neg_inv_hankelMatrix_mulVec_pronyMoment injective_two_three_rat weights_one_neg_one_ne_zero,
    pronyCoeffVec_two_three_rat]

/-- Exact Moore–Penrose recovery of `![6, -5]` on the two-mode rational benchmark `z = ![2, 3]`,
`c = ![1, -1]`. -/
theorem neg_pinv_hankelMatrix_two_three_rat :
    -(hankelMatrix 2 (pronyMoment ![(2 : ℚ), 3] ![(1 : ℚ), -1])).pinv *ᵥ
        hankelTailVec 2 (pronyMoment ![(2 : ℚ), 3] ![(1 : ℚ), -1]) =
      ![(6 : ℚ), -5] := by
  rw [neg_pinv_hankelMatrix_mulVec_pronyMoment injective_two_three_rat weights_one_neg_one_ne_zero,
    pronyCoeffVec_two_three_rat]

/-- **Sharpness of distinct nodes**: for coalescing nodes `z = ![2, 2]` over `ℚ`, even though every
weight in `c = ![1, 1]` is nonzero, `hankelMatrix 2 (pronyMoment ![2, 2] ![1, 1])` is singular. -/
theorem not_isUnit_hankelMatrix_coalescing_rat :
    ¬ IsUnit (hankelMatrix 2 (pronyMoment ![(2 : ℚ), 2] ![(1 : ℚ), 1])) := by
  rw [isUnit_hankelMatrix_pronyMoment_iff]
  rintro ⟨hinj, -⟩
  have h01 : (0 : Fin 2) = 1 := hinj (by simp)
  exact Fin.zero_ne_one h01

/-- **Sharpness of nonzero weights**: for distinct nodes `z = ![2, 3]` over `ℚ` with a vanishing
weight `c = ![1, 0]`, `Function.Injective ![2, 3]` holds yet
`hankelMatrix 2 (pronyMoment ![2, 3] ![1, 0])` is singular. -/
theorem not_isUnit_hankelMatrix_zero_weight_rat :
    Function.Injective ![(2 : ℚ), 3] ∧
      ¬ IsUnit (hankelMatrix 2 (pronyMoment ![(2 : ℚ), 3] ![(1 : ℚ), 0])) := by
  refine ⟨injective_two_three_rat, ?_⟩
  rw [isUnit_hankelMatrix_pronyMoment_iff]
  rintro ⟨-, hc⟩
  exact hc 1 rfl

/-- On the rank-deficient single-active-mode benchmark `z = ![2, 3]`, `c = ![1, 0]` (`M₀ = 1 ≤ 2`),
even though `hankelMatrix 2 (pronyMoment ![2, 3] ![1, 0])` is not a unit, its Moore–Penrose
estimator solves the `2 × 2` Hankel system without residual error. -/
theorem hankelMatrix_mulVec_neg_pinv_zero_weight_rat :
    hankelMatrix 2 (pronyMoment ![(2 : ℚ), 3] ![(1 : ℚ), 0]) *ᵥ
        (-(hankelMatrix 2 (pronyMoment ![(2 : ℚ), 3] ![(1 : ℚ), 0])).pinv *ᵥ
          hankelTailVec 2 (pronyMoment ![(2 : ℚ), 3] ![(1 : ℚ), 0])) =
      -hankelTailVec 2 (pronyMoment ![(2 : ℚ), 3] ![(1 : ℚ), 0]) := by
  have heq : pronyMoment ![(2 : ℚ), 3] ![(1 : ℚ), 0] = pronyMoment ![(2 : ℚ)] ![(1 : ℚ)] := by
    ext m
    simp [pronyMoment_def, Fin.sum_univ_two]
  rw [heq]
  exact hankelMatrix_mulVec_neg_pinv_pronyMoment (by decide : 1 ≤ 2) ![(2 : ℚ)] ![(1 : ℚ)]

end RationalBenchmarks

end PaperLib.NumericalAnalysis
