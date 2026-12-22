module

public import PaperLib.Combinatorics.SymmetricFunction.SeventhVariation.Alternant

import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Subspace Polynomials, Internal Quotients, and Nonzero Vector Products

Over a finite field $F = \mathbb{F}_q$ of cardinality $q = |F|$ and a commutative $F$-algebra $A$,
every finite-dimensional $F$-vector subspace $U \subseteq A$ has finite cardinality
$|U| = q^{\dim_F U}$ and defines a monic univariate *subspace polynomial*
\[
  f_U(t) := \prod_{u \in U} (t + u) \in A[t].
\]
Comparing the recursive Moore factorization of the universal staircase $q$-alternant
$A_{\delta_{n+1}}$ with Laplace expansion along its top row yields Macdonald's elementary
expansion
\[
  f_U(t) = \sum_{i=0}^{\dim_F U} (-1)^i E_i(U)\, t^{q^{\dim_F U - i}},
\]
showing that $f_U$ is an $F$-linear $q$-polynomial over every commutative $F$-algebra $A$. In
particular, evaluation defines an $F$-linear endomorphism $\widetilde{f}_U : A \to A$,
$a \mapsto f_U(a)$, whose kernel contains $U$ and equals $U$ whenever $A$ is an integral domain.

For any $F$-subspace $V \subseteq A$ and finite-dimensional $U \subseteq A$, the *internal
quotient*
\[
  V \sslash U := \widetilde{f}_U(V) \subseteq A
\]
provides an internal $F$-linear copy of $V / U$ inside $A$ when $A$ is an integral domain and
$U \subseteq V$, satisfying the First Isomorphism Theorem $V / U \cong V \sslash U$, the lattice
correspondence between subspaces in $[U, V]$ and subspaces of $V \sslash U$, injective $F$-algebra
functoriality $\psi(W \sslash U) = \psi(W) \sslash \psi(U)$, the polynomial composition law
$f_V(t) = f_{V \sslash U}(f_U(t))$, and the tower identity
$V \sslash U = (V \sslash T) \sslash (U \sslash T)$ for $T \subseteq U \subseteq V$.

Finally, the *nonzero vector product* $\pi(U) := \prod_{u \in U \setminus \{0\}} u \in A$ satisfies
$\pi(\mathrm{span}_F(v)) = -v^{q-1}$ for every $v \ne 0$, the top-elementary relation
$\pi(U) = (-1)^{\dim_F U} E_{\dim_F U}(U)$, the coset-complement product formula
$\pi(V \sslash U) = \prod_{v \in V \setminus U} v$ over an integral domain, and the descending
flag product $\pi(V) = \prod_{i=0}^{n-1} \pi(V_i \sslash V_{i+1})$.

## Main declarations

- `SeventhVariation.subspacePoly`, `SeventhVariation.subspacePoly_def`,
  `SeventhVariation.eval_subspacePoly`, `SeventhVariation.monic_subspacePoly`,
  `SeventhVariation.natDegree_subspacePoly`, `SeventhVariation.subspacePoly_bot`,
  `SeventhVariation.map_subspacePoly`, `SeventhVariation.map_eval_subspacePoly`:
  the subspace polynomial $f_U(t) \in A[t]$, its evaluation, monicity, degree, and injective
  $F$-algebra functoriality.
- `SeventhVariation.subspacePoly_eq_sum_seventhE`, `SeventhVariation.eval₂_subspacePoly_smul_add`,
  `SeventhVariation.subspacePoly_comp_smul_add`, `SeventhVariation.subspaceEvalLinearMap`,
  `SeventhVariation.le_ker_subspaceEvalLinearMap`, `SeventhVariation.ker_subspaceEvalLinearMap_eq`,
  `SeventhVariation.eval_subspacePoly_eq_zero_iff`:
  elementary expansion in terms of `seventhE`, $F$-linearity in any $A$-algebra, the bundled
  $F$-linear evaluation endomorphism $\widetilde{f}_U : A \toₗ[F] A$, and its kernel.
- `SeventhVariation.internalQuotient`, `SeventhVariation.quotEquivInternalQuotient`,
  `SeventhVariation.finrank_internalQuotient`, `SeventhVariation.internalQuotientSubmoduleOrderIso`,
  `SeventhVariation.map_internalQuotient`, `SeventhVariation.internalQuotientMapEquiv`,
  `SeventhVariation.subspacePoly_comp_internalQuotient`, `SeventhVariation.internalQuotient_tower`:
  the internal quotient $V \sslash U$, First Isomorphism Theorem, dimension formula, submodule
  lattice isomorphism above $U$, injective functoriality, composition law, and tower law.
- `SeventhVariation.nonzeroProd`, `SeventhVariation.map_nonzeroProd`,
  `SeventhVariation.nonzeroProd_span_singleton`,
  `SeventhVariation.nonzeroProd_eq_neg_one_pow_mul_seventhE`,
  `SeventhVariation.nonzeroProd_internalQuotient`,
  `SeventhVariation.nonzeroProd_of_antitone_chain`:
  the nonzero vector product $\pi(U)$, line formula, top-elementary formula, complement product for
  $\pi(V \sslash U)$, and descending-chain product decomposition, together with concrete witnesses
  over $\mathbb{F}_2$.

## References

* Darij Grinberg, *The V/L recursion for Macdonald's 7th Variation Schur polynomials*,
  arXiv:2605.26775 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SeventhVariation

open Finset MvPolynomial
open scoped Polynomial

/-! ### 1. Subspace Polynomials -/

section SubspacePoly

variable (F : Type*) [Field F] {A : Type*} [CommRing A] [Algebra F A]

/-- The subspace polynomial $f_U(t) = \prod_{u \in U} (t + u) \in A[t]$ of a finite-dimensional
$F$-subspace $U \subseteq A$ over a field $F$. -/
noncomputable def subspacePoly (U : Submodule F A) : A[X] :=
  ∏ᶠ u : U, (Polynomial.X + Polynomial.C (u : A))

/-- Definitional expansion of `SeventhVariation.subspacePoly` as a `finprod`. -/
theorem subspacePoly_def (U : Submodule F A) :
    subspacePoly F U = ∏ᶠ u : U, (Polynomial.X + Polynomial.C (u : A)) := rfl

private lemma subspacePoly_congr {U₁ U₂ : Submodule F A}
    (h : U₁ = U₂) : subspacePoly F U₁ = subspacePoly F U₂ := by
  subst h; rfl

/-- Rewriting `SeventhVariation.subspacePoly` as a finite product when `[Fintype U]` is
available. -/
theorem subspacePoly_eq_prod (U : Submodule F A) [Fintype U] :
    subspacePoly F U = ∏ u : U, (Polynomial.X + Polynomial.C (u : A)) := by
  rw [subspacePoly_def, finprod_eq_prod_of_fintype]

/-- The subspace polynomial of the zero subspace `⊥` is `Polynomial.X`. -/
@[simp, grind =]
theorem subspacePoly_bot : subspacePoly F (⊥ : Submodule F A) = Polynomial.X := by
  rw [subspacePoly_eq_prod, Finset.univ_unique, Finset.prod_singleton,
    Subsingleton.elim (default : (⊥ : Submodule F A)) 0]
  simp

variable [Finite F]

private lemma finite_submodule (U : Submodule F A) [Module.Finite F U] : Finite U :=
  Module.finite_of_finite F

private lemma natCard_submodule (U : Submodule F A) [Module.Finite F U] :
    Nat.card U = Nat.card F ^ Module.finrank F U := by
  let _ := Fintype.ofFinite F
  have hU : Finite U := finite_submodule F U
  let _ := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simpa [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_congr (Module.finBasis F U).equivFun.toEquiv

/-- Evaluating `SeventhVariation.subspacePoly` via a ring homomorphism `f : A →+* B` at `b : B`
expands as $\prod_{u \in U} (b + f(u))$. -/
@[grind =]
theorem eval₂_subspacePoly {B : Type*} [CommRing B] (U : Submodule F A) [Module.Finite F U]
    (f : A →+* B) (b : B) :
    (subspacePoly F U).eval₂ f b = ∏ᶠ u : U, (b + f u) := by
  have hU : Finite U := finite_submodule F U
  let _ := Fintype.ofFinite U
  rw [subspacePoly_eq_prod, finprod_eq_prod_of_fintype]
  change (Polynomial.eval₂RingHom f b) _ = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  simp

/-- Evaluating `SeventhVariation.subspacePoly F U` at `a : A` gives $\prod_{u \in U} (a + u)$. -/
@[grind =]
theorem eval_subspacePoly (U : Submodule F A) [Module.Finite F U] (a : A) :
    (subspacePoly F U).eval a = ∏ᶠ u : U, (a + (u : A)) := by
  simpa only [Polynomial.eval, RingHom.id_apply] using eval₂_subspacePoly F U (RingHom.id A) a

/-- Finite-product form of `(subspacePoly F U).eval a` when `[Fintype U]` is available. -/
theorem eval_subspacePoly_eq_prod (U : Submodule F A) [Module.Finite F U] [Fintype U] (a : A) :
    (subspacePoly F U).eval a = ∏ u : U, (a + (u : A)) := by
  rw [eval_subspacePoly, finprod_eq_prod_of_fintype]

/-- The subspace polynomial `SeventhVariation.subspacePoly F U` is monic. -/
theorem monic_subspacePoly (U : Submodule F A) [Module.Finite F U] :
    (subspacePoly F U).Monic := by
  have hU : Finite U := finite_submodule F U
  let _ := Fintype.ofFinite U
  rw [subspacePoly_eq_prod]
  exact Polynomial.monic_prod_of_monic _ _ fun u _ ↦ Polynomial.monic_X_add_C _

/-- Over a nontrivial commutative $F$-algebra $A$, `subspacePoly F U` has `natDegree` equal to
$|F|^{\dim_F U}$. -/
@[simp]
theorem natDegree_subspacePoly [Nontrivial A] (U : Submodule F A) [Module.Finite F U] :
    (subspacePoly F U).natDegree = Nat.card F ^ Module.finrank F U := by
  have hU : Finite U := finite_submodule F U
  let _ := Fintype.ofFinite U
  rw [subspacePoly_eq_prod,
    Polynomial.natDegree_prod_of_monic _ _ fun u _ ↦ Polynomial.monic_X_add_C _]
  simp_rw [Polynomial.natDegree_X_add_C]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
    natCard_submodule]

/-- Over a nontrivial commutative $F$-algebra $A$, `subspacePoly F U` has `degree` equal to
$|F|^{\dim_F U}$. -/
@[simp]
theorem degree_subspacePoly [Nontrivial A] (U : Submodule F A) [Module.Finite F U] :
    (subspacePoly F U).degree = (Nat.card F ^ Module.finrank F U : ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_subspacePoly F U).ne_zero, natDegree_subspacePoly]

/-- Every element `a ∈ U` is a root of `subspacePoly F U`. -/
theorem eval_subspacePoly_mem (U : Submodule F A) [Module.Finite F U] {a : A} (ha : a ∈ U) :
    (subspacePoly F U).eval a = 0 := by
  have hU : Finite U := finite_submodule F U
  let _ := Fintype.ofFinite U
  rw [eval_subspacePoly_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨-a, U.neg_mem ha⟩) (by simp)

/-- The subspace polynomial vanishes at `0`. -/
@[simp, grind =]
theorem eval_subspacePoly_zero (U : Submodule F A) [Module.Finite F U] :
    (subspacePoly F U).eval 0 = 0 :=
  eval_subspacePoly_mem F U U.zero_mem

/-- Functoriality of `SeventhVariation.subspacePoly` under an $F$-algebra homomorphism
`ψ : A →ₐ[F] B` that is injective on `U`. -/
theorem map_subspacePoly {B : Type*} [CommRing B] [Algebra F B] (ψ : A →ₐ[F] B)
    {U : Submodule F A} [Module.Finite F U] (hψ : Set.InjOn ψ U) :
    Polynomial.map ψ.toRingHom (subspacePoly F U) = subspacePoly F (U.map ψ.toLinearMap) := by
  have hU : Finite U := finite_submodule F U
  have hU' : Finite (U.map ψ.toLinearMap) := finite_submodule F (U.map ψ.toLinearMap)
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite (U.map ψ.toLinearMap)
  let e : U ≃ₗ[F] U.map ψ.toLinearMap :=
    LinearEquiv.ofBijective (ψ.toLinearMap.submoduleMap U)
      ⟨LinearMap.submoduleMap_injective_of_injOn hψ, LinearMap.submoduleMap_surjective _ _⟩
  rw [subspacePoly_eq_prod, subspacePoly_eq_prod, Polynomial.map_prod]
  refine Fintype.prod_equiv e.toEquiv _ _ fun u ↦ ?_
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  exact congrArg (Polynomial.X + Polynomial.C ·)
    (LinearMap.submoduleMap_coe_apply ψ.toLinearMap u).symm

/-- Functoriality of subspace-polynomial evaluation under an $F$-algebra homomorphism
`ψ : A →ₐ[F] B` that is injective on `U`. -/
theorem map_eval_subspacePoly {B : Type*} [CommRing B] [Algebra F B] (ψ : A →ₐ[F] B)
    {U : Submodule F A} [Module.Finite F U] (hψ : Set.InjOn ψ U) (a : A) :
    ψ ((subspacePoly F U).eval a) = (subspacePoly F (U.map ψ.toLinearMap)).eval (ψ a) := by
  rw [← map_subspacePoly F ψ hψ, Polynomial.eval_map]
  exact Polynomial.hom_eval₂ (subspacePoly F U) (RingHom.id A) ψ.toRingHom a

end SubspacePoly

/-! ### 2. Elementary Expansion, $q$-Linearity, and Evaluation Endomorphism -/

section ExpansionHelpers

private lemma staircase_succ_succAbove (n : ℕ) (i : Fin (n + 1)) (s : Fin n) :
    staircase (n + 1) (i.succAbove s) =
      (YoungDiagram.rect i.val 1).rowLen s.val + staircase n s := by
  rw [YoungDiagram.rowLen_rect, staircase_def, staircase_def]
  have hs : s.val < n := s.isLt
  by_cases hsi : s.castSucc < i
  · have hlt : s.val < i.val := Fin.lt_def.mp hsi
    rw [Fin.succAbove_of_castSucc_lt i s hsi, Fin.val_castSucc, ite_eq_left hlt]; omega
  · have hge : ¬ s.val < i.val := hsi
    rw [Fin.succAbove_of_le_castSucc i s (not_lt.mp hsi), Fin.val_succ, ite_eq_right hge]; omega

private noncomputable def universalVarSubspace (F : Type*) [Field F] (n : ℕ) :
    Submodule F (MvPolynomial (Fin n) F) :=
  Submodule.span F (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F))

private noncomputable def universalVarBasis (F : Type*) [Field F] (n : ℕ) :
    Module.Basis (Fin n) F (universalVarSubspace F n) :=
  let xW : Fin n → universalVarSubspace F n :=
    fun j ↦ ⟨MvPolynomial.X j, Submodule.subset_span (Set.mem_range_self j)⟩
  have hli : LinearIndependent F xW := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval : ∑ k : Fin n, MvPolynomial.C (c k) * MvPolynomial.X k = 0 := by
      simpa [xW, MvPolynomial.smul_eq_C_mul] using congrArg Subtype.val hc
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) F ↦ p.coeff (Finsupp.single j 1)) hval
    simpa [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero] using hcoeff
  have hsp : ⊤ ≤ Submodule.span F (Set.range xW) := by
    rintro ⟨p, hp⟩ _
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hp
    have heq : (⟨∑ j : Fin n, c j • MvPolynomial.X j, hp⟩ : universalVarSubspace F n) =
        ∑ j : Fin n, c j • xW j := by ext; simp [xW]
    rw [heq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  Module.Basis.mk hli hsp

@[simp]
private lemma universalVarBasis_coe (F : Type*) [Field F] (n : ℕ) (j : Fin n) :
    (universalVarBasis F n j : MvPolynomial (Fin n) F) = MvPolynomial.X j := by
  simp [universalVarBasis]

private lemma subspacePoly_universalVarSubspace_eq_sum (F : Type*) [Field F] [Finite F] (n : ℕ) :
    let W := universalVarSubspace F n
    have : Module.Finite F W := Module.Finite.of_basis (universalVarBasis F n)
    subspacePoly F W =
      ∑ i ∈ Finset.range (n + 1),
        (-1 : (MvPolynomial (Fin n) F)[X]) ^ i * Polynomial.C (seventhE F W i) *
          Polynomial.X ^ (Nat.card F ^ (n - i)) := by
  let _ := Fintype.ofFinite F
  let S := MvPolynomial (Fin n) F
  let W := universalVarSubspace F n
  let bW := universalVarBasis F n
  have hfinW : Module.Finite F W := Module.Finite.of_basis bW
  have hU : Finite W := finite_submodule F W
  let _ := Fintype.ofFinite W
  have hsubW : subspacePoly F W =
      ∏ v : Fin n → F,
        (Polynomial.X + Polynomial.C (∑ j : Fin n, MvPolynomial.C (v j) * MvPolynomial.X j)) := by
    rw [subspacePoly_eq_prod]
    refine Fintype.prod_equiv bW.equivFun.toEquiv _ _ fun w ↦ ?_
    congr 2
    have hw : ∑ j : Fin n, bW.equivFun w j • bW j = w := bW.sum_equivFun w
    have hval : W.subtype (∑ j : Fin n, bW.equivFun w j • bW j) = (w : S) :=
      congrArg W.subtype hw
    rw [← hval, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Submodule.coe_subtype, MvPolynomial.smul_eq_C_mul]
    congr 1
    exact universalVarBasis_coe F n j
  set e := MvPolynomial.finSuccEquiv F n
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) F) :=
    Matrix.of fun r s ↦ MvPolynomial.X r ^ (Nat.card F ^ staircase (n + 1) s)
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) S[X] := e.toRingHom.mapMatrix M
  have he_det : e (mvQAlternant F (n + 1) (staircase (n + 1))) = N.det := by
    rw [mvQAlternant_def, qAlternant_def]; exact AlgEquiv.map_det e M
  have hN_row0 : ∀ i : Fin (n + 1),
      N 0 i = Polynomial.X ^ (Nat.card F ^ (n - i.val)) := fun i ↦ by
    simp [N, M, e, finSuccEquiv_X_zero, staircase_def]
  have hN_minor : ∀ i : Fin (n + 1),
      (N.submatrix Fin.succ i.succAbove).det =
        Polynomial.C (seventhE F W i.val * mvQAlternant F n (staircase n)) := by
    intro i
    have hmat : N.submatrix Fin.succ i.succAbove =
        Polynomial.C.mapMatrix (Matrix.of fun r s : Fin n ↦
          MvPolynomial.X r ^ (Nat.card F ^ ((YoungDiagram.rect i.val 1).rowLen s.val +
            staircase n s))) := by
      ext r s; simp [N, M, e, finSuccEquiv_X_succ, staircase_succ_succAbove]
    rw [hmat, ← RingHom.map_det, ← qAlternant_def, ← mvQAlternant_def]
    have hcol : (YoungDiagram.rect i.val 1).colLen 0 ≤ n :=
      (YoungDiagram.le_rect_iff.mp le_rfl).1.trans (Nat.le_of_lt_succ i.isLt)
    rw [← mvSeventhSchur_mul_staircase F n hcol]
    have hEW : seventhE F W i.val = mvSeventhSchur F n (YoungDiagram.rect i.val 1) := by
      rw [seventhE_def, ite_eq_left (Int.natCast_nonneg i.val), Int.toNat_natCast,
        seventhSchur_eq_aeval_basis F bW]
      have haeval : MvPolynomial.aeval (fun j : Fin n ↦ (bW j : S)) = AlgHom.id F S := by
        apply MvPolynomial.algHom_ext
        intro j
        rw [aeval_X, AlgHom.id_apply]
        exact universalVarBasis_coe F n j
      rw [haeval, AlgHom.id_apply]
    rw [hEW]
  have hlaplace : e (mvQAlternant F (n + 1) (staircase (n + 1))) =
      Polynomial.C (mvQAlternant F n (staircase n)) *
        ∑ i ∈ Finset.range (n + 1),
          (-1 : S[X]) ^ i * Polynomial.C (seventhE F W i) *
            Polynomial.X ^ (Nat.card F ^ (n - i)) := by
    rw [he_det, Matrix.det_succ_row_zero N]
    have hsum_fin : (∑ i : Fin (n + 1),
        (-1 : S[X]) ^ i.val * N 0 i * (N.submatrix Fin.succ i.succAbove).det) =
        ∑ i : Fin (n + 1), Polynomial.C (mvQAlternant F n (staircase n)) *
          ((-1 : S[X]) ^ i.val * Polynomial.C (seventhE F W i.val) *
            Polynomial.X ^ (Nat.card F ^ (n - i.val))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hN_row0 i, hN_minor i, map_mul]; ring
    rw [hsum_fin, Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ Polynomial.C (mvQAlternant F n (staircase n)) *
        ((-1 : S[X]) ^ k * Polynomial.C (seventhE F W k) *
          Polynomial.X ^ (Nat.card F ^ (n - k)))),
      ← Finset.mul_sum]
  have hmoore : e (mvQAlternant F (n + 1) (staircase (n + 1))) =
      Polynomial.C (mvQAlternant F n (staircase n)) * subspacePoly F W := by
    rw [finSuccEquiv_mvQAlternant_staircase, hsubW]
  have hC_ne : (Polynomial.C (mvQAlternant F n (staircase n)) : S[X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (mvQAlternant_staircase_ne_zero F n)
  exact mul_left_cancel₀ hC_ne (hmoore.symm.trans hlaplace)

end ExpansionHelpers

section ExpansionAndLinearity

variable (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A] [Algebra F A]

private lemma seventhE_congr {U₁ U₂ : Submodule F A} [Module.Finite F U₁] [Module.Finite F U₂]
    (h : U₁ = U₂) (r : ℤ) : seventhE F U₁ r = seventhE F U₂ r := by
  subst h; rfl

/-- Elementary expansion of the subspace polynomial:
$f_U(t) = \sum_{i=0}^{\dim_F U} (-1)^i E_i(U)\, t^{q^{\dim_F U - i}}$ in $A[t]$. -/
theorem subspacePoly_eq_sum_seventhE (U : Submodule F A) [Module.Finite F U] :
    subspacePoly F U =
      ∑ i ∈ Finset.range (Module.finrank F U + 1),
        (-1 : A[X]) ^ i * Polynomial.C (seventhE F U i) *
          Polynomial.X ^ (Nat.card F ^ (Module.finrank F U - i)) := by
  set n := Module.finrank F U
  let b : Module.Basis (Fin n) F U := Module.finBasis F U
  let W := universalVarSubspace F n
  let bW := universalVarBasis F n
  have hfinW : Module.Finite F W := Module.Finite.of_basis bW
  let ψ : MvPolynomial (Fin n) F →ₐ[F] A := MvPolynomial.aeval (fun j ↦ (b j : A))
  have hW_map : W.map ψ.toLinearMap = U := by
    dsimp only [W, universalVarSubspace]
    rw [Submodule.map_span, ← Set.range_comp]
    have hcomp : (ψ.toLinearMap ∘ (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)) =
        fun j : Fin n ↦ (b j : A) := by ext j; simp [ψ]
    rw [hcomp]
    have hmap := congrArg (Submodule.map U.subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at hmap
    exact hmap
  have hψ_inj : Set.InjOn ψ W := by
    intro p hp q hq hpq
    have hsub : p - q ∈ W := W.sub_mem hp hq
    let rW : W := ⟨p - q, hsub⟩
    have hr_val : U.subtype (∑ j : Fin n, bW.repr rW j • b j) = 0 := by
      have hw : W.subtype (∑ j : Fin n, bW.repr rW j • bW j) = p - q :=
        congrArg W.subtype (bW.sum_repr rW)
      have hψw : ψ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      rw [← hw, map_sum, map_sum] at hψw
      rw [map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hψw
      rw [map_smul, map_smul, map_smul, Submodule.coe_subtype, Submodule.coe_subtype,
        universalVarBasis_coe]
      simp [ψ]
    have hr_sum : ∑ j : Fin n, bW.repr rW j • b j = 0 := Subtype.ext hr_val
    have hrepr : bW.repr rW = 0 := by
      ext j
      have hbj := congrArg (fun f : Fin n →₀ F ↦ f j) (congrArg b.repr hr_sum)
      simpa [map_sum, map_smul, Finsupp.single_apply, eq_comm] using hbj
    have hr0 : rW = 0 := bW.repr.map_eq_zero_iff.mp hrepr
    exact sub_eq_zero.mp (congrArg Subtype.val hr0)
  have huniv := congrArg (Polynomial.map ψ.toRingHom) (subspacePoly_universalVarSubspace_eq_sum F n)
  rw [map_subspacePoly F ψ hψ_inj, subspacePoly_congr F hW_map, Polynomial.map_sum] at huniv
  refine huniv.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_C, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [map_seventhE F ψ W hψ_inj, seventhE_congr F hW_map]

/-- $F$-linearity of `SeventhVariation.subspacePoly F U` upon evaluation in any commutative
$A$-algebra $B$ carrying a compatible $F$-algebra structure:
$f_U(c x + d y) = c f_U(x) + d f_U(y)$. -/
theorem eval₂_subspacePoly_smul_add {B : Type*} [CommRing B] [Algebra F B] [Algebra A B]
    (U : Submodule F A) [Module.Finite F U] (c d : F) (x y : B) :
    (subspacePoly F U).eval₂ (algebraMap A B) (c • x + d • y) =
      c • (subspacePoly F U).eval₂ (algebraMap A B) x +
        d • (subspacePoly F U).eval₂ (algebraMap A B) y := by
  let _ := Fintype.ofFinite F
  have hfrob : ∀ k : ℕ, (c • x + d • y) ^ (Nat.card F ^ k) =
      c • x ^ (Nat.card F ^ k) + d • y ^ (Nat.card F ^ k) := fun k ↦ by
    let φ : B →ₐ[F] B := FiniteField.frobeniusAlgHom F B ^ k
    calc
      (c • x + d • y) ^ (Nat.card F ^ k)
          = φ (c • x + d • y) := (TauCeti.FiniteField.frobeniusAlgHom_pow_apply F B k _).symm
      _ = c • φ x + d • φ y := by simp only [map_add, map_smul]
      _ = c • x ^ (Nat.card F ^ k) + d • y ^ (Nat.card F ^ k) := by
            rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply F B k x,
              TauCeti.FiniteField.frobeniusAlgHom_pow_apply F B k y]
  change (Polynomial.eval₂RingHom (algebraMap A B) (c • x + d • y)) (subspacePoly F U) =
    c • (Polynomial.eval₂RingHom (algebraMap A B) x) (subspacePoly F U) +
      d • (Polynomial.eval₂RingHom (algebraMap A B) y) (subspacePoly F U)
  rw [subspacePoly_eq_sum_seventhE F U, map_sum, map_sum, map_sum,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_neg, Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X, hfrob]
  rw [mul_add, mul_smul_comm, mul_smul_comm]

/-- Additivity of `SeventhVariation.subspacePoly F U` upon evaluation in any commutative
$A$-algebra $B$. -/
theorem eval₂_subspacePoly_add {B : Type*} [CommRing B] [Algebra F B] [Algebra A B]
    (U : Submodule F A) [Module.Finite F U] (x y : B) :
    (subspacePoly F U).eval₂ (algebraMap A B) (x + y) =
      (subspacePoly F U).eval₂ (algebraMap A B) x +
        (subspacePoly F U).eval₂ (algebraMap A B) y := by
  simpa using eval₂_subspacePoly_smul_add F U (1 : F) (1 : F) x y

/-- $F$-homogeneity of `SeventhVariation.subspacePoly F U` upon evaluation in any commutative
$A$-algebra $B$. -/
theorem eval₂_subspacePoly_smul {B : Type*} [CommRing B] [Algebra F B] [Algebra A B]
    (U : Submodule F A) [Module.Finite F U] (c : F) (x : B) :
    (subspacePoly F U).eval₂ (algebraMap A B) (c • x) =
      c • (subspacePoly F U).eval₂ (algebraMap A B) x := by
  simpa using eval₂_subspacePoly_smul_add F U c (0 : F) x 0

/-- $F$-linearity of polynomial composition with `SeventhVariation.subspacePoly F U` in $A[t]$. -/
theorem subspacePoly_comp_smul_add (U : Submodule F A) [Module.Finite F U] (c d : F)
    (p q : A[X]) :
    (subspacePoly F U).comp (c • p + d • q) =
      c • (subspacePoly F U).comp p + d • (subspacePoly F U).comp q := by
  simpa only [Polynomial.comp, Polynomial.algebraMap_eq] using
    eval₂_subspacePoly_smul_add F U c d p q

/-- Additivity of polynomial composition with `SeventhVariation.subspacePoly F U` in $A[t]$. -/
theorem subspacePoly_comp_add (U : Submodule F A) [Module.Finite F U] (p q : A[X]) :
    (subspacePoly F U).comp (p + q) =
      (subspacePoly F U).comp p + (subspacePoly F U).comp q := by
  simpa using subspacePoly_comp_smul_add F U (1 : F) (1 : F) p q

/-- $F$-linearity of `(subspacePoly F U).eval` on $A$. -/
theorem eval_subspacePoly_smul_add (U : Submodule F A) [Module.Finite F U] (c d : F) (x y : A) :
    (subspacePoly F U).eval (c • x + d • y) =
      c • (subspacePoly F U).eval x + d • (subspacePoly F U).eval y := by
  simpa only [Polynomial.eval, Algebra.algebraMap_self] using
    eval₂_subspacePoly_smul_add (B := A) F U c d x y

/-- Additivity of `(subspacePoly F U).eval` on $A$. -/
theorem eval_subspacePoly_add (U : Submodule F A) [Module.Finite F U] (x y : A) :
    (subspacePoly F U).eval (x + y) = (subspacePoly F U).eval x + (subspacePoly F U).eval y := by
  simpa using eval_subspacePoly_smul_add F U (1 : F) (1 : F) x y

/-- $F$-homogeneity of `(subspacePoly F U).eval` on $A$. -/
theorem eval_subspacePoly_smul (U : Submodule F A) [Module.Finite F U] (c : F) (x : A) :
    (subspacePoly F U).eval (c • x) = c • (subspacePoly F U).eval x := by
  simpa using eval_subspacePoly_smul_add F U c (0 : F) x 0

/-- Bundled $F$-linear evaluation endomorphism $\widetilde{f}_U : A \toₗ[F] A$ sending
$a \mapsto f_U(a)$. -/
noncomputable def subspaceEvalLinearMap (U : Submodule F A) [Module.Finite F U] : A →ₗ[F] A where
  toFun a := (subspacePoly F U).eval a
  map_add' := eval_subspacePoly_add F U
  map_smul' := eval_subspacePoly_smul F U

@[simp, grind =]
theorem subspaceEvalLinearMap_apply (U : Submodule F A) [Module.Finite F U] (a : A) :
    subspaceEvalLinearMap F U a = (subspacePoly F U).eval a := rfl

/-- The subspace `U` is always contained in the kernel of `subspaceEvalLinearMap F U`. -/
theorem le_ker_subspaceEvalLinearMap (U : Submodule F A) [Module.Finite F U] :
    U ≤ LinearMap.ker (subspaceEvalLinearMap F U) := fun _ ha ↦
  eval_subspacePoly_mem F U ha

/-- Over an integral domain `A`, `(subspacePoly F U).eval a = 0` holds if and only if `a ∈ U`. -/
@[simp, grind =]
theorem eval_subspacePoly_eq_zero_iff [IsDomain A] (U : Submodule F A) [Module.Finite F U]
    {a : A} :
    (subspacePoly F U).eval a = 0 ↔ a ∈ U := by
  refine ⟨fun h ↦ ?_, eval_subspacePoly_mem F U⟩
  have hU : Finite U := finite_submodule F U
  let _ := Fintype.ofFinite U
  rw [eval_subspacePoly_eq_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨u, -, hu⟩ := h
  rw [eq_neg_of_add_eq_zero_left hu]
  exact U.neg_mem u.property

/-- Over an integral domain `A`, the kernel of `subspaceEvalLinearMap F U` is equal to `U`. -/
@[simp, grind =]
theorem ker_subspaceEvalLinearMap_eq [IsDomain A] (U : Submodule F A) [Module.Finite F U] :
    LinearMap.ker (subspaceEvalLinearMap F U) = U := by
  ext a; simp

end ExpansionAndLinearity

/-! ### 3. Internal Quotients, Lattice Correspondence, Functoriality, and Tower Laws -/

section InternalQuotientBasic

variable (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A] [Algebra F A]

/-- The internal quotient $V \sslash U := \widetilde{f}_U(V) \subseteq A$ of an $F$-subspace $V$
by a finite-dimensional $F$-subspace $U$ in a commutative $F$-algebra $A$. -/
noncomputable def internalQuotient (V U : Submodule F A) [Module.Finite F U] : Submodule F A :=
  V.map (subspaceEvalLinearMap F U)

/-- Definitional expansion of `SeventhVariation.internalQuotient`. -/
theorem internalQuotient_def (V U : Submodule F A) [Module.Finite F U] :
    internalQuotient F V U = V.map (subspaceEvalLinearMap F U) := rfl

@[simp, grind =]
theorem mem_internalQuotient_iff (V U : Submodule F A) [Module.Finite F U] {x : A} :
    x ∈ internalQuotient F V U ↔ ∃ v ∈ V, (subspacePoly F U).eval v = x := by
  simp [internalQuotient_def]

/-- When `V` and `U` are finite-dimensional over `F`, `internalQuotient F V U` is
finite-dimensional over `F`. -/
instance instModuleFiniteInternalQuotient (V U : Submodule F A) [Module.Finite F V]
    [Module.Finite F U] : Module.Finite F (internalQuotient F V U) :=
  Module.Finite.map V (subspaceEvalLinearMap F U)

/-- Monotonicity of `SeventhVariation.internalQuotient` in its left argument. -/
theorem internalQuotient_mono_left {V₁ V₂ U : Submodule F A} [Module.Finite F U] (h : V₁ ≤ V₂) :
    internalQuotient F V₁ U ≤ internalQuotient F V₂ U :=
  Submodule.map_mono h

/-- Whenever `V ≤ U`, the internal quotient `internalQuotient F V U` vanishes (`= ⊥`). -/
theorem internalQuotient_eq_bot_of_le {V U : Submodule F A} [Module.Finite F U] (h : V ≤ U) :
    internalQuotient F V U = ⊥ := by
  rw [internalQuotient_def, eq_bot_iff]
  rintro _ ⟨v, hv, rfl⟩
  exact eval_subspacePoly_mem F U (h hv)

@[simp, grind =]
theorem internalQuotient_self (U : Submodule F A) [Module.Finite F U] :
    internalQuotient F U U = ⊥ :=
  internalQuotient_eq_bot_of_le F le_rfl

@[simp, grind =]
theorem internalQuotient_bot_left (U : Submodule F A) [Module.Finite F U] :
    internalQuotient F ⊥ U = ⊥ :=
  internalQuotient_eq_bot_of_le F bot_le

@[simp, grind =]
theorem internalQuotient_bot (V : Submodule F A) :
    internalQuotient F V ⊥ = V := by
  have hid : subspaceEvalLinearMap F (⊥ : Submodule F A) = LinearMap.id := by ext a; simp
  rw [internalQuotient_def, hid, Submodule.map_id]

/-- Image of an internal quotient under an $F$-algebra homomorphism `ψ : A →ₐ[F] B` that is
injective on `U`: $\psi(W \sslash U) = \psi(W) \sslash \psi(U)$. -/
theorem map_internalQuotient {B : Type*} [CommRing B] [Algebra F B] (ψ : A →ₐ[F] B)
    (W : Submodule F A) {U : Submodule F A} [Module.Finite F U] (hψ : Set.InjOn ψ U) :
    (internalQuotient F W U).map ψ.toLinearMap =
      internalQuotient F (W.map ψ.toLinearMap) (U.map ψ.toLinearMap) := by
  ext y
  simp only [Submodule.mem_map, mem_internalQuotient_iff, AlgHom.toLinearMap_apply]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨ψ w, ⟨w, hw, rfl⟩, (map_eval_subspacePoly F ψ hψ w).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨(subspacePoly F U).eval w, ⟨w, hw, rfl⟩, map_eval_subspacePoly F ψ hψ w⟩

/-- If `ψ : A →ₐ[F] B` into an integral domain `B` is injective on `W` and `U ≤ W`, then `ψ` is
injective on `internalQuotient F W U`. -/
theorem injOn_internalQuotient {B : Type*} [CommRing B] [IsDomain B] [Algebra F B]
    (ψ : A →ₐ[F] B) {U W : Submodule F A} [Module.Finite F U] (hUW : U ≤ W)
    (hψ : Set.InjOn ψ W) :
    Set.InjOn ψ (internalQuotient F W U) := by
  intro r₁ hr₁ r₂ hr₂ heq
  obtain ⟨w, hw, hw_eval⟩ := (mem_internalQuotient_iff F W U).mp (sub_mem hr₁ hr₂)
  have hψ_eval : (subspacePoly F (U.map ψ.toLinearMap)).eval (ψ w) = 0 := by
    rw [← map_eval_subspacePoly F ψ (hψ.mono hUW), hw_eval, map_sub, heq, sub_self]
  obtain ⟨u, hu, hψu⟩ :=
    Submodule.mem_map.mp ((eval_subspacePoly_eq_zero_iff F (U.map ψ.toLinearMap)).mp hψ_eval)
  have huw : u = w := hψ (hUW hu) hw hψu
  exact sub_eq_zero.mp (by rw [← hw_eval, ← huw]; exact eval_subspacePoly_mem F U hu)

/-- Bundled $F$-linear isomorphism $W \sslash U \simeqₗ[F] \psi(W) \sslash \psi(U)$ induced by an
$F$-algebra homomorphism `ψ : A →ₐ[F] B` into an integral domain `B` that is injective on `W`
(`U ≤ W`). -/
noncomputable def internalQuotientMapEquiv {B : Type*} [CommRing B] [IsDomain B] [Algebra F B]
    (ψ : A →ₐ[F] B) {U W : Submodule F A} [Module.Finite F U] (hUW : U ≤ W)
    (hψ : Set.InjOn ψ W) :
    internalQuotient F W U ≃ₗ[F]
      internalQuotient F (W.map ψ.toLinearMap) (U.map ψ.toLinearMap) :=
  (LinearEquiv.ofBijective (ψ.toLinearMap.submoduleMap (internalQuotient F W U))
    ⟨LinearMap.submoduleMap_injective_of_injOn (injOn_internalQuotient F ψ hUW hψ),
      LinearMap.submoduleMap_surjective _ _⟩).trans
    (LinearEquiv.ofEq _ _ (map_internalQuotient F ψ W (hψ.mono hUW)))

@[simp, grind =]
theorem internalQuotientMapEquiv_apply {B : Type*} [CommRing B] [IsDomain B] [Algebra F B]
    (ψ : A →ₐ[F] B) {U W : Submodule F A} [Module.Finite F U] (hUW : U ≤ W)
    (hψ : Set.InjOn ψ W) (x : internalQuotient F W U) :
    (internalQuotientMapEquiv F ψ hUW hψ x : B) = ψ x := rfl

@[simp, grind =]
theorem map_internalQuotientMapEquiv_symm_apply {B : Type*} [CommRing B] [IsDomain B]
    [Algebra F B] (ψ : A →ₐ[F] B) {U W : Submodule F A} [Module.Finite F U] (hUW : U ≤ W)
    (hψ : Set.InjOn ψ W)
    (y : internalQuotient F (W.map ψ.toLinearMap) (U.map ψ.toLinearMap)) :
    ψ ((internalQuotientMapEquiv F ψ hUW hψ).symm y : A) = (y : B) := by
  have h := (internalQuotientMapEquiv F ψ hUW hψ).apply_symm_apply y
  exact congrArg Subtype.val h

end InternalQuotientBasic

section InternalQuotientDomain

private lemma prod_coset_fiber_eq {F A M : Type*} [Field F] [CommRing A] [Algebra F A]
    [CommMonoid M] {U V : Submodule F A} [Fintype U] [Fintype V]
    [DecidableEq (V ⧸ U.submoduleOf V)] (hUV : U ≤ V) (f : A → M) (v₀ : V) :
    (∏ v ∈ Finset.univ.filter (fun v : V ↦
        Submodule.Quotient.mk (p := U.submoduleOf V) v = Submodule.Quotient.mk v₀), f (v : A)) =
      ∏ u : U, f ((v₀ : A) + (u : A)) := by
  classical
  symm
  refine Finset.prod_nbij'
    (fun u : U ↦ (⟨(v₀ : A) + (u : A), add_mem v₀.property (hUV u.property)⟩ : V))
    (fun v : V ↦ if hv : (v : A) - (v₀ : A) ∈ U then ⟨(v : A) - (v₀ : A), hv⟩ else 0)
    (fun u _ ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) (fun u _ ↦ ?_) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
  · simp [Submodule.Quotient.eq, Submodule.submoduleOf]
  · ext; simp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.Quotient.eq,
      Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub] at hv
    ext; simp [hv]

variable (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A] [IsDomain A] [Algebra F A]

/-- First Isomorphism Theorem for internal quotients over an integral domain `A`: the evaluation
map $\widetilde{f}_U$ induces an $F$-linear isomorphism from $V / (U \cap V)$
(`V ⧸ U.submoduleOf V`) onto $V \sslash U$. -/
noncomputable def quotEquivInternalQuotient (V U : Submodule F A) [Module.Finite F U] :
    (V ⧸ U.submoduleOf V) ≃ₗ[F] internalQuotient F V U :=
  let g : V →ₗ[F] A := (subspaceEvalLinearMap F U).comp V.subtype
  have hker : U.submoduleOf V = LinearMap.ker g := by ext v; simp [g, Submodule.submoduleOf]
  have hrange : LinearMap.range g = internalQuotient F V U := by
    rw [internalQuotient_def, LinearMap.range_comp, Submodule.range_subtype]
  (Submodule.quotEquivOfEq _ _ hker).trans
    (g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))

@[simp, grind =]
theorem quotEquivInternalQuotient_mk (V U : Submodule F A) [Module.Finite F U] (v : V) :
    (quotEquivInternalQuotient F V U (Submodule.Quotient.mk v) : A) =
      subspaceEvalLinearMap F U v := rfl

@[simp, grind =]
theorem quotEquivInternalQuotient_symm_apply (V U : Submodule F A) [Module.Finite F U] (v : V)
    (hv : (subspacePoly F U).eval (v : A) ∈ internalQuotient F V U) :
    (quotEquivInternalQuotient F V U).symm ⟨(subspacePoly F U).eval (v : A), hv⟩ =
      Submodule.Quotient.mk v := by
  apply (quotEquivInternalQuotient F V U).injective
  rw [LinearEquiv.apply_symm_apply]
  ext
  exact (quotEquivInternalQuotient_mk F V U v).symm

/-- Additive dimension identity $\dim_F(V \sslash U) + \dim_F U = \dim_F V$ over an integral domain
when $U \subseteq V$. -/
theorem finrank_internalQuotient_add {U V : Submodule F A} [Module.Finite F U] [Module.Finite F V]
    (hUV : U ≤ V) :
    Module.finrank F (internalQuotient F V U) + Module.finrank F U = Module.finrank F V := by
  rw [← (quotEquivInternalQuotient F V U).finrank_eq,
    ← (Submodule.submoduleOfEquivOfLe hUV).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank (U.submoduleOf V)

/-- Dimension formula $\dim_F(V \sslash U) = \dim_F V - \dim_F U$ over an integral domain when
$U \subseteq V$. -/
theorem finrank_internalQuotient {U V : Submodule F A} [Module.Finite F U] [Module.Finite F V]
    (hUV : U ≤ V) :
    Module.finrank F (internalQuotient F V U) = Module.finrank F V - Module.finrank F U := by
  have h := finrank_internalQuotient_add F hUV
  omega

/-- Over an integral domain `A`, the preimage of `internalQuotient F W U` under
`subspaceEvalLinearMap F U` recovers `W` whenever `U ≤ W`. -/
theorem comap_subspaceEvalLinearMap_internalQuotient {U W : Submodule F A} [Module.Finite F U]
    (hUW : U ≤ W) :
    (internalQuotient F W U).comap (subspaceEvalLinearMap F U) = W := by
  rw [internalQuotient_def, Submodule.comap_map_eq, ker_subspaceEvalLinearMap_eq,
    sup_eq_left.mpr hUW]

/-- Over an integral domain `A`, `W ↦ internalQuotient F W U` reflects and preserves inclusion on
subspaces containing `U`. -/
theorem internalQuotient_le_internalQuotient_iff {U W₁ W₂ : Submodule F A} [Module.Finite F U]
    (h₁ : U ≤ W₁) (h₂ : U ≤ W₂) :
    internalQuotient F W₁ U ≤ internalQuotient F W₂ U ↔ W₁ ≤ W₂ := by
  refine ⟨fun h ↦ ?_, internalQuotient_mono_left F⟩
  rw [← comap_subspaceEvalLinearMap_internalQuotient F h₁,
    ← comap_subspaceEvalLinearMap_internalQuotient F h₂]
  exact Submodule.comap_mono h

/-- Over an integral domain `A`, `W ↦ internalQuotient F W U` is injective on subspaces containing
`U`. -/
theorem internalQuotient_eq_internalQuotient_iff {U W₁ W₂ : Submodule F A} [Module.Finite F U]
    (h₁ : U ≤ W₁) (h₂ : U ≤ W₂) :
    internalQuotient F W₁ U = internalQuotient F W₂ U ↔ W₁ = W₂ := by
  rw [le_antisymm_iff, le_antisymm_iff, internalQuotient_le_internalQuotient_iff F h₁ h₂,
    internalQuotient_le_internalQuotient_iff F h₂ h₁]

/-- Lattice order isomorphism between $F$-subspaces $W$ satisfying $U \subseteq W \subseteq V$ and
$F$-subspaces $Q \subseteq V \sslash U$, given by $W \mapsto W \sslash U$ with inverse
$Q \mapsto \widetilde{f}_U^{-1}(Q)$. -/
noncomputable def internalQuotientSubmoduleOrderIso {U V : Submodule F A} [Module.Finite F U]
    (hUV : U ≤ V) :
    {W : Submodule F A // U ≤ W ∧ W ≤ V} ≃o
      {Q : Submodule F A // Q ≤ internalQuotient F V U} :=
  { toFun := fun W ↦ ⟨internalQuotient F W.val U, internalQuotient_mono_left F W.property.2⟩
    invFun := fun Q ↦
      ⟨Q.val.comap (subspaceEvalLinearMap F U),
        ⟨fun u hu ↦ by simp [eval_subspacePoly_mem F U hu, Q.val.zero_mem],
         calc
           Q.val.comap (subspaceEvalLinearMap F U)
               ≤ (internalQuotient F V U).comap (subspaceEvalLinearMap F U) :=
                 Submodule.comap_mono Q.property
           _ = V := comap_subspaceEvalLinearMap_internalQuotient F hUV⟩⟩
    left_inv := fun W ↦ Subtype.ext (comap_subspaceEvalLinearMap_internalQuotient F W.property.1)
    right_inv := fun Q ↦ Subtype.ext <| by
      change internalQuotient F (Q.val.comap (subspaceEvalLinearMap F U)) U = Q.val
      rw [internalQuotient_def, Submodule.map_comap_eq, inf_eq_right]
      rintro x hx
      obtain ⟨v, _, rfl⟩ := Q.property hx
      exact ⟨v, rfl⟩
    map_rel_iff' := @fun W₁ W₂ ↦
      internalQuotient_le_internalQuotient_iff F W₁.property.1 W₂.property.1 }

@[simp, grind =]
theorem coe_internalQuotientSubmoduleOrderIso_apply {U V : Submodule F A} [Module.Finite F U]
    (hUV : U ≤ V) (W : {W : Submodule F A // U ≤ W ∧ W ≤ V}) :
    ((internalQuotientSubmoduleOrderIso F hUV W) : Submodule F A) =
      internalQuotient F W.val U := rfl

@[simp, grind =]
theorem coe_internalQuotientSubmoduleOrderIso_symm_apply {U V : Submodule F A} [Module.Finite F U]
    (hUV : U ≤ V) (Q : {Q : Submodule F A // Q ≤ internalQuotient F V U}) :
    (((internalQuotientSubmoduleOrderIso F hUV).symm Q) : Submodule F A) =
      Q.val.comap (subspaceEvalLinearMap F U) := rfl

/-- Any submodule `W ≤ V` of a finite-dimensional $F$-subspace `V` is finite-dimensional over `F`,
and under `internalQuotientSubmoduleOrderIso` its `finrank` decreases by `Module.finrank F U`. -/
theorem finrank_internalQuotientSubmoduleOrderIso {U V : Submodule F A} [Module.Finite F U]
    [Module.Finite F V] (hUV : U ≤ V) (W : {W : Submodule F A // U ≤ W ∧ W ≤ V}) :
    Module.finrank F ((internalQuotientSubmoduleOrderIso F hUV W) : Submodule F A) =
      Module.finrank F W.val - Module.finrank F U := by
  have hfinW : Module.Finite F W.val :=
    Module.Finite.of_injective (Submodule.inclusion W.property.2)
      (Submodule.inclusion_injective W.property.2)
  rw [coe_internalQuotientSubmoduleOrderIso_apply]
  exact finrank_internalQuotient F W.property.1

/-- Composition law for subspace polynomials over an integral domain `A`: when `U ≤ V`,
$f_V(t) = f_{V \sslash U}(f_U(t))$ in $A[t]$. -/
theorem subspacePoly_comp_internalQuotient {U V : Submodule F A} [Module.Finite F U]
    [Module.Finite F V] (hUV : U ≤ V) :
    subspacePoly F V = (subspacePoly F (internalQuotient F V U)).comp (subspacePoly F U) := by
  classical
  have hU : Finite U := finite_submodule F U
  have hV : Finite V := finite_submodule F V
  have hQ : Finite (internalQuotient F V U) := finite_submodule F (internalQuotient F V U)
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (internalQuotient F V U)
  let _ := Fintype.ofFinite (V ⧸ U.submoduleOf V)
  rw [subspacePoly_eq_prod F V, subspacePoly_eq_prod F (internalQuotient F V U),
    Polynomial.prod_comp, ← Finset.prod_fiberwise_of_maps_to
      (g := fun v : V ↦ Submodule.Quotient.mk (p := U.submoduleOf V) v)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hcoset : ∀ q : V ⧸ U.submoduleOf V,
      (∏ v ∈ Finset.univ.filter (fun v : V ↦ Submodule.Quotient.mk v = q),
        (Polynomial.X + Polynomial.C (v : A))) =
      subspacePoly F U + Polynomial.C (quotEquivInternalQuotient F V U q : A) := by
    intro q
    obtain ⟨v₀, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [prod_coset_fiber_eq hUV (fun a ↦ Polynomial.X + Polynomial.C a) v₀,
      quotEquivInternalQuotient_mk, subspaceEvalLinearMap_apply]
    have hcomp : ∏ u : U, (Polynomial.X + Polynomial.C ((v₀ : A) + (u : A))) =
        (subspacePoly F U).comp (Polynomial.X + Polynomial.C (v₀ : A)) := by
      rw [subspacePoly_eq_prod, Polynomial.prod_comp]
      exact Finset.prod_congr rfl fun u _ ↦ by simp [add_assoc]
    rw [hcomp, subspacePoly_comp_add, Polynomial.comp_X, Polynomial.comp_C]
  refine (Finset.prod_congr rfl fun q _ ↦ hcoset q).trans ?_
  refine (Fintype.prod_equiv (quotEquivInternalQuotient F V U).toEquiv
    (fun q ↦ subspacePoly F U + Polynomial.C (quotEquivInternalQuotient F V U q : A))
    (fun w ↦ subspacePoly F U + Polynomial.C (w : A)) fun _ ↦ rfl).trans ?_
  refine Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Pointwise evaluation form of `SeventhVariation.subspacePoly_comp_internalQuotient`:
$f_V(a) = f_{V \sslash U}(f_U(a))$ for every $a \in A$ when $U \subseteq V$ in an integral
domain. -/
theorem eval_subspacePoly_eq_eval_internalQuotient {U V : Submodule F A} [Module.Finite F U]
    [Module.Finite F V] (hUV : U ≤ V) (a : A) :
    (subspacePoly F V).eval a =
      (subspacePoly F (internalQuotient F V U)).eval ((subspacePoly F U).eval a) := by
  rw [subspacePoly_comp_internalQuotient F hUV, Polynomial.eval_comp]

/-- Endomorphism composition form of `SeventhVariation.subspacePoly_comp_internalQuotient`:
$\widetilde{f}_V = \widetilde{f}_{V \sslash U} \circ \widetilde{f}_U$ when $U \subseteq V$ in an
integral domain. -/
theorem subspaceEvalLinearMap_eq_comp_internalQuotient {U V : Submodule F A} [Module.Finite F U]
    [Module.Finite F V] (hUV : U ≤ V) :
    subspaceEvalLinearMap F V =
      (subspaceEvalLinearMap F (internalQuotient F V U)).comp (subspaceEvalLinearMap F U) := by
  ext a
  exact eval_subspacePoly_eq_eval_internalQuotient F hUV a

/-- Tower law for internal quotients over an integral domain `A`: whenever `T ≤ U` are
finite-dimensional $F$-subspaces and `V` is any $F$-subspace of `A`,
$V \sslash U = (V \sslash T) \sslash (U \sslash T)$. -/
theorem internalQuotient_tower (V : Submodule F A) {T U : Submodule F A} [Module.Finite F T]
    [Module.Finite F U] (hTU : T ≤ U) :
    internalQuotient F V U =
      internalQuotient F (internalQuotient F V T) (internalQuotient F U T) := by
  ext x
  simp only [mem_internalQuotient_iff, eval_subspacePoly_eq_eval_internalQuotient F hTU]
  exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨(subspacePoly F T).eval v, ⟨v, hv, rfl⟩, h⟩,
    fun ⟨_, ⟨v, hv, rfl⟩, h⟩ ↦ ⟨v, hv, h⟩⟩

end InternalQuotientDomain

/-! ### 4. Nonzero Vector Product $\pi(U)$ and Flag Identities -/

section NonzeroProdBasic

private lemma finprod_mem_submodule_filter {F A M : Type*} [Field F] [CommRing A] [Algebra F A]
    [CommMonoid M] (V : Submodule F A) [Fintype V] (P : A → Prop) [DecidablePred P] (f : A → M) :
    (∏ᶠ x ∈ ({x : A | x ∈ V ∧ P x} : Set A), f x) =
      ∏ v ∈ Finset.univ.filter (fun v : V ↦ P (v : A)), f (v : A) := by
  classical
  let T : Finset V := Finset.univ.filter (fun v : V ↦ P (v : A))
  let T' : Finset A := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hset : ({x : A | x ∈ V ∧ P x} : Set A) = (T' : Set A) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.mem_coe, T', T, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨hxV, hPx⟩ ↦ ⟨x, hxV, hPx, rfl⟩, fun ⟨_, hvV, hPv, hvx⟩ ↦ hvx ▸ ⟨hvV, hPv⟩⟩
  rw [hset, finprod_mem_coe_finset, Finset.prod_map]
  rfl

variable (F : Type*) [Field F] {A : Type*} [CommRing A] [Algebra F A]

/-- The product $\pi(U) = \prod_{u \in U \setminus \{0\}} u \in A$ of all nonzero vectors in a
finite-dimensional $F$-subspace $U \subseteq A$. -/
noncomputable def nonzeroProd (U : Submodule F A) : A :=
  ∏ᶠ u : {u : U // u ≠ 0}, (u.val : A)

/-- Definitional expansion of `SeventhVariation.nonzeroProd`. -/
theorem nonzeroProd_def (U : Submodule F A) :
    nonzeroProd F U = ∏ᶠ u : {u : U // u ≠ 0}, (u.val : A) := rfl

private lemma nonzeroProd_congr {U₁ U₂ : Submodule F A}
    (h : U₁ = U₂) : nonzeroProd F U₁ = nonzeroProd F U₂ := by
  subst h; rfl

/-- Rewriting `SeventhVariation.nonzeroProd` as a `Finset` product over `univ.erase 0` when
`[Fintype U]` and `[DecidableEq U]` are available. -/
theorem nonzeroProd_eq_prod_erase (U : Submodule F A) [Fintype U] [DecidableEq U] :
    nonzeroProd F U = ∏ u ∈ (Finset.univ : Finset U).erase 0, (u : A) := by
  rw [nonzeroProd_def, finprod_eq_prod_of_fintype,
    ← Finset.prod_subtype ((Finset.univ : Finset U).erase 0) (by simp) fun u : U ↦ (u : A)]

/-- On the zero subspace `⊥`, `nonzeroProd F ⊥ = 1`. -/
@[simp, grind =]
theorem nonzeroProd_bot : nonzeroProd F (⊥ : Submodule F A) = 1 := by
  rw [nonzeroProd_def]
  have hEmpty : IsEmpty {u : (⊥ : Submodule F A) // u ≠ 0} :=
    ⟨fun ⟨u, hu⟩ ↦ hu (Subsingleton.elim u 0)⟩
  exact finprod_of_isEmpty _

variable [Finite F]

/-- Set-indexed `finprod` characterization of `SeventhVariation.nonzeroProd`:
$\pi(U) = \prod_{u \in U \setminus \{0\}} u$. -/
theorem nonzeroProd_eq_finprod_mem (U : Submodule F A) [Module.Finite F U] :
    nonzeroProd F U = ∏ᶠ u ∈ ({x : A | x ∈ U ∧ x ≠ 0} : Set A), u := by
  classical
  have hU : Finite U := finite_submodule F U
  let _ := Fintype.ofFinite U
  rw [nonzeroProd_eq_prod_erase, finprod_mem_submodule_filter U (· ≠ 0) (fun x ↦ x)]
  congr 1; ext u; simp [Finset.mem_erase, and_comm]

/-- Functoriality of `SeventhVariation.nonzeroProd` under an $F$-algebra homomorphism
`ψ : A →ₐ[F] B` that is injective on `U`. -/
theorem map_nonzeroProd {B : Type*} [CommRing B] [Algebra F B] (ψ : A →ₐ[F] B)
    {U : Submodule F A} [Module.Finite F U] (hψ : Set.InjOn ψ U) :
    ψ (nonzeroProd F U) = nonzeroProd F (U.map ψ.toLinearMap) := by
  have hU : Finite U := finite_submodule F U
  have hU' : Finite (U.map ψ.toLinearMap) := finite_submodule F (U.map ψ.toLinearMap)
  let _ := Fintype.ofFinite {u : U // u ≠ 0}
  let _ := Fintype.ofFinite {w : U.map ψ.toLinearMap // w ≠ 0}
  let e : U ≃ₗ[F] U.map ψ.toLinearMap :=
    LinearEquiv.ofBijective (ψ.toLinearMap.submoduleMap U)
      ⟨LinearMap.submoduleMap_injective_of_injOn hψ, LinearMap.submoduleMap_surjective _ _⟩
  let eNe : {u : U // u ≠ 0} ≃ {w : U.map ψ.toLinearMap // w ≠ 0} :=
    { toFun := fun u ↦ ⟨e u.val, e.map_ne_zero_iff.mpr u.property⟩
      invFun := fun w ↦ ⟨e.symm w.val, e.symm.map_ne_zero_iff.mpr w.property⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.val)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val) }
  rw [nonzeroProd_def, nonzeroProd_def, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    map_prod]
  exact Fintype.prod_equiv eNe _ _ fun u ↦
    (LinearMap.submoduleMap_coe_apply ψ.toLinearMap u.val).symm

/-- For every nonzero element $v \in A$, the product of nonzero vectors in the line
$\mathrm{span}_F(v)$ equals $-v^{|F| - 1}$. -/
theorem nonzeroProd_span_singleton {v : A} (hv : v ≠ 0) :
    nonzeroProd F (Submodule.span F {v}) = - v ^ (Nat.card F - 1) := by
  classical
  let _ := Fintype.ofFinite F
  let L := Submodule.span F {v}
  have hL : Finite L := finite_submodule F L
  let _ := Fintype.ofFinite {u : L // u ≠ 0}
  have hsmul_ne : ∀ c : F, c ≠ 0 → c • v ≠ 0 := fun c hc hcv ↦ hv <| by
    have h := congrArg (c⁻¹ • ·) hcv
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] at h
  have hbij : Function.Bijective
      (fun u : Fˣ ↦ (⟨⟨(u : F) • v, Submodule.smul_mem L _ (Submodule.mem_span_singleton_self v)⟩,
        fun h0 ↦ hsmul_ne u u.ne_zero (congrArg Subtype.val h0)⟩ : {u : L // u ≠ 0})) := by
    refine ⟨fun u₁ u₂ h ↦ ?_, fun ⟨⟨x, hxL⟩, hx0⟩ ↦ ?_⟩
    · have hsub : ((u₁ : F) - (u₂ : F)) • v = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact congrArg (fun z : {u : L // u ≠ 0} ↦ (z.val : A)) h
      by_contra hne
      exact hsmul_ne _ (sub_ne_zero.mpr (Units.ext_iff.not.mp hne)) hsub
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxL
      exact ⟨Units.mk0 c (fun hc0 ↦ hx0 (Subtype.ext (by simp [hc0]))), rfl⟩
  rw [nonzeroProd_def, finprod_eq_prod_of_fintype, ← Equiv.prod_comp (Equiv.ofBijective _ hbij)]
  simp only [Equiv.ofBijective_apply, Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_units, Nat.card_eq_fintype_card, ← map_prod]
  have hwilson : (∏ u : Fˣ, (u : F)) = -1 := by
    rw [← Units.coe_prod, FiniteField.prod_univ_units_id_eq_neg_one, Units.val_neg, Units.val_one]
  rw [hwilson, map_neg, map_one, neg_one_mul]

/-- Relation between `SeventhVariation.nonzeroProd` and the top elementary invariant:
$\pi(U) = (-1)^{\dim_F U} E_{\dim_F U}(U)$ in every commutative $F$-algebra $A$. -/
theorem nonzeroProd_eq_neg_one_pow_mul_seventhE (U : Submodule F A) [Module.Finite F U] :
    nonzeroProd F U = (-1 : A) ^ Module.finrank F U * seventhE F U (Module.finrank F U) := by
  classical
  have hU : Finite U := finite_submodule F U
  let _ := Fintype.ofFinite U
  set n := Module.finrank F U
  have hcoeff_prod : (subspacePoly F U).coeff 1 = nonzeroProd F U := by
    rw [subspacePoly_eq_prod, ← Finset.insert_erase (Finset.mem_univ (0 : U)),
      Finset.prod_insert (Finset.notMem_erase 0 _)]
    simp only [Submodule.coe_zero, map_zero, add_zero]
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
      nonzeroProd_eq_prod_erase]
    exact Finset.prod_congr rfl fun u _ ↦ by simp
  have hcoeff_sum : (subspacePoly F U).coeff 1 = (-1 : A) ^ n * seventhE F U n := by
    rw [subspacePoly_eq_sum_seventhE F U, ← Polynomial.lcoeff_apply, map_sum,
      Finset.sum_eq_single n]
    · rw [Polynomial.lcoeff_apply]
      have hterm : (-1 : A[X]) ^ n * Polynomial.C (seventhE F U n) *
          Polynomial.X ^ (Nat.card F ^ (n - n)) =
          Polynomial.C ((-1 : A) ^ n * seventhE F U n) * Polynomial.X := by
        rw [Nat.sub_self, pow_zero, pow_one, map_mul, map_pow, map_neg, map_one]
      rw [hterm, Polynomial.coeff_C_mul_X, ite_eq_left rfl]
    · intro i hi hin
      rw [Polynomial.lcoeff_apply]
      have hi_lt : i < n := by have := Finset.mem_range.mp hi; omega
      have hpow_ne : Nat.card F ^ (n - i) ≠ 1 :=
        (Nat.one_lt_pow (by omega : n - i ≠ 0) Finite.one_lt_card).ne'
      have hterm : (-1 : A[X]) ^ i * Polynomial.C (seventhE F U i) *
          Polynomial.X ^ (Nat.card F ^ (n - i)) =
          Polynomial.C ((-1 : A) ^ i * seventhE F U i) *
            Polynomial.X ^ (Nat.card F ^ (n - i)) := by
        rw [map_mul, map_pow, map_neg, map_one]
      rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hpow_ne.symm,
        mul_zero]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  exact hcoeff_prod.symm.trans hcoeff_sum

/-- For a $1$-dimensional $F$-subspace $U \subseteq A$, $E_1(U) = -\pi(U)$. -/
theorem seventhE_one_of_finrank_eq_one {U : Submodule F A} [Module.Finite F U]
    (hU : Module.finrank F U = 1) :
    seventhE F U 1 = - nonzeroProd F U := by
  have h := nonzeroProd_eq_neg_one_pow_mul_seventhE F U
  rw [hU] at h
  simp only [Nat.cast_one, pow_one, neg_one_mul] at h
  rw [h, neg_neg]

end NonzeroProdBasic

section NonzeroProdDomain

variable (F : Type*) [Field F] [Finite F] {A : Type*} [CommRing A] [IsDomain A] [Algebra F A]

/-- Complement product formula for internal quotients over an integral domain `A`: when `U ≤ V`,
$\pi(V \sslash U) = \prod_{v \in V \setminus U} v$. -/
theorem nonzeroProd_internalQuotient {U V : Submodule F A} [Module.Finite F U] [Module.Finite F V]
    (hUV : U ≤ V) :
    nonzeroProd F (internalQuotient F V U) =
      ∏ᶠ v ∈ ({x : A | x ∈ V ∧ x ∉ U} : Set A), v := by
  classical
  have hU : Finite U := finite_submodule F U
  have hV : Finite V := finite_submodule F V
  have hQ : Finite (internalQuotient F V U) := finite_submodule F (internalQuotient F V U)
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (internalQuotient F V U)
  let _ := Fintype.ofFinite (V ⧸ U.submoduleOf V)
  rw [finprod_mem_submodule_filter V (· ∉ U) (fun x ↦ x), nonzeroProd_eq_prod_erase]
  let S : Finset V := Finset.univ.filter (fun v : V ↦ (v : A) ∉ U)
  let Q0 : Finset (V ⧸ U.submoduleOf V) := Finset.univ.erase 0
  have hmaps : ∀ v ∈ S, Submodule.Quotient.mk (p := U.submoduleOf V) v ∈ Q0 := by
    intro v hv
    have hvU : (v : A) ∉ U := (Finset.mem_filter.mp hv).2
    refine Finset.mem_erase.mpr ⟨fun h0 ↦ hvU ?_, Finset.mem_univ _⟩
    exact (Submodule.Quotient.mk_eq_zero (U.submoduleOf V)).mp h0
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ q ∈ Q0,
      (∏ v ∈ S.filter (fun v : V ↦ Submodule.Quotient.mk v = q), (v : A)) =
        (quotEquivInternalQuotient F V U q : A) := by
    intro q hq
    have hq_ne : q ≠ 0 := (Finset.mem_erase.mp hq).1
    obtain ⟨v₀, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hfilter_eq :
        S.filter (fun v : V ↦
            Submodule.Quotient.mk (p := U.submoduleOf V) v = Submodule.Quotient.mk v₀) =
          Finset.univ.filter (fun v : V ↦
            Submodule.Quotient.mk (p := U.submoduleOf V) v = Submodule.Quotient.mk v₀) := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hmk hvU
      exact hq_ne (by rw [← hmk, Submodule.Quotient.mk_eq_zero]; exact hvU)
    rw [hfilter_eq, prod_coset_fiber_eq hUV (fun x ↦ x) v₀, quotEquivInternalQuotient_mk,
      subspaceEvalLinearMap_apply, eval_subspacePoly_eq_prod]
  calc
    (∏ w ∈ (Finset.univ : Finset (internalQuotient F V U)).erase 0, (w : A))
        = ∏ q ∈ Q0, (quotEquivInternalQuotient F V U q : A) := by
          symm
          refine Finset.prod_nbij' (quotEquivInternalQuotient F V U)
            (quotEquivInternalQuotient F V U).symm
            (fun q hq ↦ by simp only [Q0, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
              LinearEquiv.map_eq_zero_iff] at hq ⊢; exact hq)
            (fun w hw ↦ by simp only [Q0, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
              LinearEquiv.map_eq_zero_iff] at hw ⊢; exact hw)
            (fun q _ ↦ (quotEquivInternalQuotient F V U).symm_apply_apply q)
            (fun w _ ↦ (quotEquivInternalQuotient F V U).apply_symm_apply w)
            (fun _ _ ↦ rfl)
    _ = ∏ q ∈ Q0, ∏ v ∈ S.filter (fun v : V ↦ Submodule.Quotient.mk v = q), (v : A) :=
          Finset.prod_congr rfl fun q hq ↦ (hfiber q hq).symm

/-- Multiplicativity of `SeventhVariation.nonzeroProd` along a subspace inclusion `U ≤ V` in an
integral domain `A`: $\pi(V) = \pi(V \sslash U)\, \pi(U)$. -/
theorem nonzeroProd_eq_nonzeroProd_internalQuotient_mul {U V : Submodule F A} [Module.Finite F U]
    [Module.Finite F V] (hUV : U ≤ V) :
    nonzeroProd F V = nonzeroProd F (internalQuotient F V U) * nonzeroProd F U := by
  classical
  have hU : Finite U := finite_submodule F U
  have hV : Finite V := finite_submodule F V
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  rw [nonzeroProd_internalQuotient F hUV, finprod_mem_submodule_filter V (· ∉ U) (fun x ↦ x),
    nonzeroProd_eq_prod_erase F V, nonzeroProd_eq_prod_erase F U]
  let S₁ : Finset V := Finset.univ.filter (fun v : V ↦ (v : A) ∉ U)
  let S₂ : Finset V := Finset.univ.filter (fun v : V ↦ (v : A) ∈ U ∧ v ≠ 0)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ hv₁ hv₂ ↦ hv₁ hv₂.1
  have hunion : (Finset.univ : Finset V).erase 0 = S₁ ∪ S₂ := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union, S₁, S₂,
      Finset.mem_filter]
    by_cases hvU : (v : A) ∈ U
    · simp only [hvU, not_true_eq_false, false_or, true_and]
    · refine ⟨fun _ ↦ Or.inl hvU, ?_⟩
      rintro (h | h)
      · exact fun hv0 ↦ h (by rw [hv0]; exact U.zero_mem)
      · exact h.2
  have hprod₂ : (∏ v ∈ S₂, (v : A)) = ∏ u ∈ (Finset.univ : Finset U).erase 0, (u : A) := by
    symm
    refine Finset.prod_nbij' (fun u : U ↦ (⟨(u : A), hUV u.property⟩ : V))
      (fun v : V ↦ if hv : (v : A) ∈ U then ⟨(v : A), hv⟩ else 0)
      (fun u hu ↦ ?_) (fun v hv ↦ ?_) (fun u _ ↦ by ext; simp) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, S₂,
        Finset.mem_filter] at hu ⊢
      exact ⟨u.property, fun h0 ↦ hu (Subtype.ext (congrArg (fun x : V ↦ (x : A)) h0))⟩
    · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true] at hv ⊢
      rw [dite_eq_left hv.1]
      exact fun h0 ↦ hv.2 (Subtype.ext (congrArg (fun x : U ↦ (x : A)) h0))
    · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      ext; simp [hv.1]
  rw [hunion, Finset.prod_union hdisj, hprod₂]

/-- Descending-chain product decomposition of `SeventhVariation.nonzeroProd`: over an integral
domain `A`, for any antitone chain `chain : Fin (n + 1) → Submodule F A` of finite-dimensional
$F$-subspaces starting at `chain 0 = V` and ending at `chain (Fin.last n) = ⊥`,
$\pi(V) = \prod_{i=0}^{n-1} \pi(\mathrm{chain}(i) \sslash \mathrm{chain}(i + 1))$. -/
theorem nonzeroProd_of_antitone_chain {n : ℕ} {V : Submodule F A} [Module.Finite F V]
    (chain : Fin (n + 1) → Submodule F A) [∀ i, Module.Finite F (chain i)]
    (h0 : chain 0 = V) (hlast : chain (Fin.last n) = ⊥) (hanti : Antitone chain) :
    nonzeroProd F V =
      ∏ i : Fin n, nonzeroProd F (internalQuotient F (chain i.castSucc) (chain i.succ)) := by
  induction n generalizing V with
  | zero =>
    have hV : V = ⊥ := h0.symm.trans hlast
    subst hV; simp
  | succ n ih =>
    subst h0
    have h10 : chain 1 ≤ chain 0 := hanti (Fin.zero_le 1)
    rw [nonzeroProd_eq_nonzeroProd_internalQuotient_mul F h10, Fin.prod_univ_succ]
    congr 1
    exact ih (fun j : Fin (n + 1) ↦ chain j.succ) rfl
      (by simpa only [Fin.succ_last] using hlast)
      (hanti.comp_monotone Fin.strictMono_succ.monotone)

end NonzeroProdDomain

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma mvPoly_X_ne_zero {F : Type*} [Field F] {m : ℕ} (i : Fin m) :
    (MvPolynomial.X i : MvPolynomial (Fin m) F) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : MvPolynomial (Fin m) F ↦ p.coeff (Finsupp.single i 1)) h
  simp [coeff_X] at hc

/-- Concrete witness over $\mathbb{F}_2 = \mathrm{ZMod}\,2$ in $\mathbb{F}_2[X_0, X_1]$:
for $L = \mathrm{span}_{\mathbb{F}_2}\{X_0\}$ and
$V = \mathrm{span}_{\mathbb{F}_2}\{X_0\} \sqcup \mathrm{span}_{\mathbb{F}_2}\{X_1\}$,
$f_L(t) = t^2 + X_0 t$, $V \sslash L = \mathrm{span}_{\mathbb{F}_2}\{X_1^2 + X_0 X_1\}$,
$\dim_{\mathbb{F}_2}(V \sslash L) = 1$, and $V \sslash L$ is distinct from both $\bot$ and $L$. -/
theorem subspacePoly_and_internalQuotient_mvPolynomial_zmod_two_witness :
    let L : Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) :=
      Submodule.span (ZMod 2) {MvPolynomial.X 0}
    let V : Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) :=
      L ⊔ Submodule.span (ZMod 2) {MvPolynomial.X 1}
    subspacePoly (ZMod 2) L =
        Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0) * Polynomial.X ∧
      internalQuotient (ZMod 2) V L =
        Submodule.span (ZMod 2) {MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1} ∧
      Module.finrank (ZMod 2) (internalQuotient (ZMod 2) V L) = 1 ∧
      internalQuotient (ZMod 2) V L ≠ ⊥ ∧
      internalQuotient (ZMod 2) V L ≠ L := by
  let S := MvPolynomial (Fin 2) (ZMod 2)
  let L : Submodule (ZMod 2) S := Submodule.span (ZMod 2) {MvPolynomial.X 0}
  let V : Submodule (ZMod 2) S := L ⊔ Submodule.span (ZMod 2) {MvPolynomial.X 1}
  have hX0 : (MvPolynomial.X (0 : Fin 2) : S) ≠ 0 := mvPoly_X_ne_zero (0 : Fin 2)
  have hdimL : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hX0
  have hE1 : seventhE (ZMod 2) L 1 = MvPolynomial.X 0 := by
    rw [seventhE_one_of_finrank_eq_one (ZMod 2) hdimL, nonzeroProd_span_singleton (ZMod 2) hX0,
      neg_neg, Nat.card_zmod, pow_one]
  have hfL : subspacePoly (ZMod 2) L =
      Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0) * Polynomial.X := by
    rw [subspacePoly_eq_sum_seventhE (ZMod 2) L, hdimL, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.card_zmod, Nat.sub_zero, pow_zero, Nat.cast_zero, seventhE_zero, map_one,
      one_mul, Nat.cast_one, hE1, Nat.sub_self, pow_one]
    have hneg : (-1 : S[X]) = 1 := by
      rw [← map_one Polynomial.C, ← map_neg, ← MvPolynomial.C_1, ← map_neg]
      change Polynomial.C (MvPolynomial.C (1 : ZMod 2)) = 1
      rw [MvPolynomial.C_1, map_one]
    rw [hneg, one_mul]
  let q : S :=
    MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)
  have hq_eval : MvPolynomial.eval ![(0 : ZMod 2), 1] q = 1 := by simp [q]
  have hq_ne : q ≠ 0 := fun hq0 ↦ (zero_ne_one (α := ZMod 2)) (by simpa [hq0] using hq_eval.symm)
  have hquot : internalQuotient (ZMod 2) V L = Submodule.span (ZMod 2) {q} := by
    rw [internalQuotient_def, Submodule.map_sup, ← internalQuotient_def, internalQuotient_self,
      bot_sup_eq, Submodule.map_span, Set.image_singleton, subspaceEvalLinearMap_apply, hfL]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C]
    rfl
  have hdimQ : Module.finrank (ZMod 2) (internalQuotient (ZMod 2) V L) = 1 := by
    rw [hquot]; exact finrank_span_singleton hq_ne
  have hQ_ne_bot : internalQuotient (ZMod 2) V L ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdimQ; exact one_ne_zero hdimQ.symm
  have hQ_ne_L : internalQuotient (ZMod 2) V L ≠ L := fun hQL ↦ by
    have hqL : q ∈ L := by rw [← hQL, hquot]; exact Submodule.mem_span_singleton_self q
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hqL
    rw [MvPolynomial.smul_eq_C_mul] at hc
    have hev := congrArg (MvPolynomial.eval ![(0 : ZMod 2), 1]) hc
    simp [hq_eval] at hev
  exact ⟨hfL, hquot, hdimQ, hQ_ne_bot, hQ_ne_L⟩

/-- Concrete witness for `SeventhVariation.nonzeroProd` over $\mathbb{F}_2 = \mathrm{ZMod}\,2$ in
$\mathbb{F}_2[X_0, X_1]$: for $L = \mathrm{span}\{X_0\}$ and
$V = L \sqcup \mathrm{span}\{X_1\}$, $\pi(L) = X_0$, $\pi(V \sslash L) = X_1^2 + X_0 X_1$, and
$\pi(V) = X_0 X_1 (X_0 + X_1) \ne \pi(L)$. -/
theorem nonzeroProd_mvPolynomial_zmod_two_witness :
    let L : Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) :=
      Submodule.span (ZMod 2) {MvPolynomial.X 0}
    let V : Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) :=
      L ⊔ Submodule.span (ZMod 2) {MvPolynomial.X 1}
    nonzeroProd (ZMod 2) L = MvPolynomial.X 0 ∧
      nonzeroProd (ZMod 2) (internalQuotient (ZMod 2) V L) =
        MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      nonzeroProd (ZMod 2) V =
        MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1) ∧
      nonzeroProd (ZMod 2) V ≠ nonzeroProd (ZMod 2) L := by
  let S := MvPolynomial (Fin 2) (ZMod 2)
  let L : Submodule (ZMod 2) S := Submodule.span (ZMod 2) {MvPolynomial.X 0}
  let V : Submodule (ZMod 2) S := L ⊔ Submodule.span (ZMod 2) {MvPolynomial.X 1}
  have hneg_id : ∀ p : S, -p = p := fun p ↦ by
    calc
      -p = (-1 : ZMod 2) • p := (neg_one_smul (ZMod 2) p).symm
      _ = (1 : ZMod 2) • p := rfl
      _ = p := one_smul _ p
  have hpiL : nonzeroProd (ZMod 2) L = MvPolynomial.X 0 := by
    rw [nonzeroProd_span_singleton (ZMod 2) (mvPoly_X_ne_zero (0 : Fin 2)), Nat.card_zmod,
      hneg_id, pow_one]
  obtain ⟨_, hquot, _, _, _⟩ := subspacePoly_and_internalQuotient_mvPolynomial_zmod_two_witness
  let q : S :=
    MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)
  have hq_ne : q ≠ 0 := fun hq0 ↦ (zero_ne_one (α := ZMod 2)) <| by
    have h1 : MvPolynomial.eval ![(0 : ZMod 2), 1] q = 1 := by simp [q]
    simpa [hq0] using h1.symm
  have hpiQ : nonzeroProd (ZMod 2) (internalQuotient (ZMod 2) V L) = q := by
    rw [nonzeroProd_congr (ZMod 2) hquot, nonzeroProd_span_singleton (ZMod 2) hq_ne,
      Nat.card_zmod, hneg_id, pow_one]
  have hpiV : nonzeroProd (ZMod 2) V =
      MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
    rw [nonzeroProd_eq_nonzeroProd_internalQuotient_mul (ZMod 2) le_sup_left, hpiQ, hpiL]
    dsimp only [q]; ring
  have hne : nonzeroProd (ZMod 2) V ≠ nonzeroProd (ZMod 2) L := by
    rw [hpiV, hpiL]
    intro heq
    have hev := congrArg (MvPolynomial.eval ![(1 : ZMod 2), 0]) heq
    simp at hev
  exact ⟨hpiL, hpiQ, hpiV, hne⟩

/-- Concrete 3-step tower and complete-flag witness in $\mathbb{F}_2[X_0, X_1, X_2]$ for
$T = \mathrm{span}\{X_0\} \subsetneq U = T \sqcup \mathrm{span}\{X_1\} \subsetneq
V = U \sqcup \mathrm{span}\{X_2\}$: both intermediate internal quotients are nonzero, the tower
identity $(V \sslash T) \sslash (U \sslash T) = V \sslash U$ holds on nontrivial subspaces, and
the 4-term flag product recovers $\pi(V)$. -/
theorem internalQuotient_tower_and_flag_zmod_two_witness :
    let T : Submodule (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2)) :=
      Submodule.span (ZMod 2) {MvPolynomial.X 0}
    let U : Submodule (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2)) :=
      T ⊔ Submodule.span (ZMod 2) {MvPolynomial.X 1}
    let V : Submodule (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2)) :=
      U ⊔ Submodule.span (ZMod 2) {MvPolynomial.X 2}
    internalQuotient (ZMod 2) U T ≠ ⊥ ∧
      internalQuotient (ZMod 2) V U ≠ ⊥ ∧
      internalQuotient (ZMod 2) V U =
        internalQuotient (ZMod 2)
          (internalQuotient (ZMod 2) V T) (internalQuotient (ZMod 2) U T) ∧
      nonzeroProd (ZMod 2) V =
        nonzeroProd (ZMod 2) (internalQuotient (ZMod 2) V U) *
          nonzeroProd (ZMod 2) (internalQuotient (ZMod 2) U T) *
          nonzeroProd (ZMod 2) (internalQuotient (ZMod 2) T ⊥) := by
  let S := MvPolynomial (Fin 3) (ZMod 2)
  let T : Submodule (ZMod 2) S := Submodule.span (ZMod 2) {MvPolynomial.X 0}
  let U : Submodule (ZMod 2) S := T ⊔ Submodule.span (ZMod 2) {MvPolynomial.X 1}
  let V : Submodule (ZMod 2) S := U ⊔ Submodule.span (ZMod 2) {MvPolynomial.X 2}
  have hTU : T ≤ U := le_sup_left
  have hUV : U ≤ V := le_sup_left
  have hX1_not_T : (MvPolynomial.X 1 : S) ∉ T := fun hmem ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hev := congrArg (MvPolynomial.eval ![(0 : ZMod 2), 1, 0]) hc
    simp [MvPolynomial.smul_eq_C_mul] at hev
  have hX2_not_U : (MvPolynomial.X 2 : S) ∉ U := fun hmem ↦ by
    obtain ⟨t, ht, s, hs, hts⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ht
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hs
    have hev := congrArg (MvPolynomial.eval ![(0 : ZMod 2), 0, 1]) hts
    simp [MvPolynomial.smul_eq_C_mul] at hev
  have hUT_ne : internalQuotient (ZMod 2) U T ≠ ⊥ := fun hbot ↦ by
    have hmem : (subspacePoly (ZMod 2) T).eval (MvPolynomial.X 1 : S) ∈
        internalQuotient (ZMod 2) U T :=
      (mem_internalQuotient_iff (ZMod 2) U T).mpr
        ⟨MvPolynomial.X 1, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), rfl⟩
    rw [hbot, Submodule.mem_bot, eval_subspacePoly_eq_zero_iff] at hmem
    exact hX1_not_T hmem
  have hVU_ne : internalQuotient (ZMod 2) V U ≠ ⊥ := fun hbot ↦ by
    have hmem : (subspacePoly (ZMod 2) U).eval (MvPolynomial.X 2 : S) ∈
        internalQuotient (ZMod 2) V U :=
      (mem_internalQuotient_iff (ZMod 2) V U).mpr
        ⟨MvPolynomial.X 2, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), rfl⟩
    rw [hbot, Submodule.mem_bot, eval_subspacePoly_eq_zero_iff] at hmem
    exact hX2_not_U hmem
  let chain : Fin 4 → Submodule (ZMod 2) S :=
    fun i ↦ if i.val = 0 then V else if i.val = 1 then U else if i.val = 2 then T else ⊥
  have : ∀ i : Fin 4, Module.Finite (ZMod 2) (chain i) := by
    intro i
    fin_cases i
    · change Module.Finite (ZMod 2) V; infer_instance
    · change Module.Finite (ZMod 2) U; infer_instance
    · change Module.Finite (ZMod 2) T; infer_instance
    · change Module.Finite (ZMod 2) (⊥ : Submodule (ZMod 2) S); infer_instance
  have hanti : Antitone chain := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_le_mk, chain] at hij ⊢
    all_goals first
      | exact le_rfl
      | exact hUV
      | exact hTU
      | exact hTU.trans hUV
      | exact bot_le
      | omega
  have hflag := nonzeroProd_of_antitone_chain (ZMod 2) chain (V := V) rfl rfl hanti
  rw [Fin.prod_univ_three] at hflag
  exact ⟨hUT_ne, hVU_ne, internalQuotient_tower (ZMod 2) V hTU, hflag⟩

end Witnesses

end SeventhVariation
