module

public import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.ZeroLocus

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Nullstellensatz

/-!
# Partial Degrees, Multihomogeneity, Diagonal Formula, and Composition Law

Develops the structural algebra of the Macaulay multivariate resultant built in
`PaperLib.RingTheory.MvPolynomial.MacaulayResultant.Basic` and `ZeroLocus`:

1. Simultaneous equation and variable permutation invariance (`multivariateResultant_perm`).
2. Exact partial degrees $\prod_{j \ne i} d_j$, row-wise weighted homogeneity of `univResultant`,
   (`multivariateResultant_smul_single`, `multivariateResultant_smul`), zero-form annihilation
   (`multivariateResultant_eq_zero_of_eq_zero`), and the diagonal resultant formulas
   (`multivariateResultant_diagonal`, `multivariateResultant_diagonal_const`).
3. Projective surjectivity of non-degenerate homogeneous maps over algebraically closed fields
   (`exists_eval_eq_of_multivariateResultant_ne_zero`) and the Macaulay–Jouanolou composition
   formula (`multivariateResultant_comp`):
   $$\mathrm{Res}_{d_1 d_2}(F \circ G)
     = \mathrm{Res}_{d_1}(F)^{d_2^{n - 1}} \mathrm{Res}_{d_2}(G)^{d_1^n}.$$
4. Binary quadratic resultant identity over any commutative ring `R` matching
   `det (macaulayMatrix hd F)` (`multivariateResultant_quadric_fin_two_eq_det`), with concrete
   `ℤ` `example`s (including a degree-`2` composition `example`).

## Main definitions

* `PaperLib.MvPolynomial.resultantRowWeight`: row-wise coefficient weight on `ResultantVar n d`.

## Main results

* `PaperLib.MvPolynomial.resultantRowWeight_def`, `PaperLib.MvPolynomial.resultantRowWeight_eq_one`,
  `PaperLib.MvPolynomial.resultantRowWeight_of_ne`,
  `PaperLib.MvPolynomial.multivariateResultant_perm`.
* `PaperLib.MvPolynomial.isWeightedHomogeneous_row_univResultant`,
  `PaperLib.MvPolynomial.multivariateResultant_smul_single`,
  `PaperLib.MvPolynomial.multivariateResultant_smul`,
  `PaperLib.MvPolynomial.multivariateResultant_eq_zero_of_eq_zero`,
  `PaperLib.MvPolynomial.multivariateResultant_diagonal`,
  `PaperLib.MvPolynomial.multivariateResultant_diagonal_const`.
* `PaperLib.MvPolynomial.isHomogeneous_aeval_of_isHomogeneous`,
  `PaperLib.MvPolynomial.exists_eval_eq_of_multivariateResultant_ne_zero`,
  `PaperLib.MvPolynomial.multivariateResultant_comp`.
* `PaperLib.MvPolynomial.multivariateResultant_quadric_fin_two_eq_det`.

## References

* F. S. Macaulay, *The Algebraic Theory of Modular Systems*, 1916, `doi:10.3792/chmm/1263317740`.
* J.-P. Jouanolou, *Le formalisme du résultant*, Adv. Math. 90 (1991),
  `doi:10.1016/0001-8708(91)90031-2`.
* I. M. Gelfand, M. M. Kapranov, A. V. Zelevinsky, *Discriminants, Resultants, and Multidimensional
  Determinants*, 1994, `doi:10.1007/978-0-8176-4771-1`.
* D. A. Cox, J. Little, D. O'Shea, *Using Algebraic Geometry*, 2005, `doi:10.1007/b138611`.
* Projesh Nath Choudhury, Krushnachandra Panigrahy, *Positivity of GCD tensors and their
  determinants*, arXiv:2506.24053 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Shared helpers and simultaneous permutation invariance -/

section HelpersAndPermutation

private lemma map_evalResultantCoeffs_intCast_univHomogPoly {n : ℕ} {d : Fin n → ℕ}
    {R : Type*} [CommRing R] {F : Fin n → MvPolynomial (Fin n) R}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) (i : Fin n) :
    MvPolynomial.map ((evalResultantCoeffs (d := d) F).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom R))) (univHomogPoly n d ℤ i) = F i := by
  rw [show MvPolynomial.map ((evalResultantCoeffs (d := d) F).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom R))) (univHomogPoly n d ℤ i) =
      MvPolynomial.map (evalResultantCoeffs (d := d) F) (univHomogPoly n d R i) by
    ext α; rw [coeff_map, coeff_map, coeff_univHomogPoly, coeff_univHomogPoly]; split_ifs <;> simp,
    map_evalResultantCoeffs_univHomogPoly F (hF i)]

private lemma evalResultantCoeffs_X_pow_det_macaulayMatrix {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) :
    evalResultantCoeffs (d := d) (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ d i)
      (macaulayMatrix hd (univHomogPoly n d ℤ)).det = 1 := by
  change (evalResultantCoeffs (d := d) _).toRingHom _ = 1
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_macaulayMatrix, show
    (fun i : Fin n ↦ MvPolynomial.map (evalResultantCoeffs (d := d)
      (fun j : Fin n ↦ (X j : MvPolynomial (Fin n) ℤ) ^ d j)).toRingHom (univHomogPoly n d ℤ i)) =
      fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ) ^ d i from
    funext fun i ↦ by rw [AlgHom.toRingHom_eq_coe]
                      exact map_evalResultantCoeffs_univHomogPoly _ (isHomogeneous_X_pow i (d i)),
    det_macaulayMatrix_X_pow]

private lemma isUnit_mvPoly_iff_exists_C {σ K : Type*} [Field K] {u : MvPolynomial σ K} :
    IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = C c := by
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  exact ⟨fun ⟨r, hr, heq⟩ ↦ ⟨r, isUnit_iff_ne_zero.mp hr, heq⟩,
    fun ⟨c, hc, heq⟩ ↦ ⟨c, isUnit_iff_ne_zero.mpr hc, heq⟩⟩

private lemma irreducible_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {a : A} (ha : Irreducible a) : Irreducible (e a) := by
  refine ⟨fun hu ↦ ha.not_isUnit (by simpa using hu.map e.symm.toRingHom), fun x y hxy ↦ ?_⟩
  rcases ha.isUnit_or_isUnit (by simpa [map_mul] using congrArg e.symm hxy) with hx | hy
  · exact Or.inl (by simpa using hx.map e.toRingHom)
  · exact Or.inr (by simpa using hy.map e.toRingHom)

private lemma eval_smul_of_isHomogeneous {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {m : ℕ} (hp : p.IsHomogeneous m) (c : R) (x : σ → R) :
    eval (c • x) p = c ^ m * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_deg : (∑ i ∈ s.support, s i) = m := by
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact hp (mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hs_deg]; ring

private lemma weight_equivMapDomain {σ τ : Type*} (e : σ ≃ τ) (w : τ → ℕ) (α : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.equivMapDomain e α) = Finsupp.weight (w ∘ e) α := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Function.comp_apply]
  have hsup : (Finsupp.equivMapDomain e α).support = α.support.map e.toEmbedding := by
    ext y; simp [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply]
  rw [hsup, Finset.sum_map]; exact Finset.sum_congr rfl fun x _ ↦ by simp

private lemma coeff_rename_equiv {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ)
    (p : MvPolynomial σ R) (α : τ →₀ ℕ) :
    (rename e p).coeff α = p.coeff (Finsupp.equivMapDomain e.symm α) := by
  have hα : α = Finsupp.mapDomain e (Finsupp.equivMapDomain e.symm α) := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]; ext y; simp
  conv_lhs => rw [hα]
  exact coeff_rename_mapDomain e e.injective p _

private lemma degree_equivMapDomain {σ τ : Type*} (e : σ ≃ τ) (α : σ →₀ ℕ) :
    (Finsupp.equivMapDomain e α).degree = α.degree := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.degree_eq_weight_one]; exact weight_equivMapDomain e 1 α

private def homogMonomialPermEquiv {n m : ℕ} (σ : Equiv.Perm (Fin n)) :
    HomogMonomial n m ≃ HomogMonomial n m where
  toFun β := ⟨Finsupp.equivMapDomain σ.symm β.val,
      (degree_equivMapDomain σ.symm β.val).trans β.property⟩
  invFun β := ⟨Finsupp.equivMapDomain σ β.val, (degree_equivMapDomain σ β.val).trans β.property⟩
  left_inv β := Subtype.ext (by ext k; simp)
  right_inv β := Subtype.ext (by ext k; simp)

private def resultantVarPermEquiv {n : ℕ} {d : Fin n → ℕ} (σ : Equiv.Perm (Fin n)) :
    ResultantVar n (fun i ↦ d (σ i)) ≃ ResultantVar n d where
  toFun v := ⟨σ v.1, (homogMonomialPermEquiv σ).symm v.2⟩
  invFun v := ⟨σ.symm v.1, ⟨Finsupp.equivMapDomain σ.symm v.2.val, by
    simpa [degree_equivMapDomain] using v.2.property⟩⟩
  left_inv := fun ⟨i, β⟩ ↦ by
    refine Sigma.ext (σ.symm_apply_apply i) ?_
    have hval : ∀ {a b : ℕ}, a = b → ∀ (x : HomogMonomial n a) (y : HomogMonomial n b),
        x.val = y.val → HEq x y := by rintro a _ rfl ⟨_, _⟩ ⟨_, _⟩ hxy; subst hxy; rfl
    exact hval (congrArg (fun k ↦ d (σ k)) (σ.symm_apply_apply i)) _ β
      (by ext k; simp [homogMonomialPermEquiv])
  right_inv := fun ⟨i, β⟩ ↦ by
    refine Sigma.ext (σ.apply_symm_apply i) ?_
    have hval : ∀ {a b : ℕ}, a = b → ∀ (x : HomogMonomial n a) (y : HomogMonomial n b),
        x.val = y.val → HEq x y := by rintro a _ rfl ⟨_, _⟩ ⟨_, _⟩ hxy; subst hxy; rfl
    exact hval (congrArg d (σ.apply_symm_apply i)) _ β (by ext k; simp [homogMonomialPermEquiv])

private lemma evalResultantCoeffs_perm_eq {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (F : Fin n → MvPolynomial (Fin n) R)
    (P : MvPolynomial (ResultantVar n (fun i ↦ d (σ i))) R) :
    evalResultantCoeffs (d := fun i ↦ d (σ i)) (fun i ↦ rename σ.symm (F (σ i))) P =
      evalResultantCoeffs (d := d) F (rename (resultantVarPermEquiv σ) P) := by
  change (evalResultantCoeffs (d := fun i ↦ d (σ i)) (fun i ↦ rename σ.symm (F (σ i)))) P =
    ((evalResultantCoeffs (d := d) F).comp (rename (resultantVarPermEquiv σ))) P
  congr 1; apply MvPolynomial.algHom_ext; rintro ⟨i, β⟩
  simp [resultantVarPermEquiv, homogMonomialPermEquiv, coeff_rename_equiv]

private lemma associated_of_same_zeroLocus_irred {σ K : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] {p q : MvPolynomial σ K} (hp : Irreducible p) (hq : Irreducible q)
    (hzl : ∀ u : σ → K, eval u p = 0 ↔ eval u q = 0) : Associated p q := by
  have hrad : ∀ {a b : MvPolynomial σ K}, (∀ u : σ → K, eval u a = 0 → eval u b = 0) →
      ∃ N : ℕ, a ∣ b ^ N := fun {a b} himp ↦ by
    have hb : b ∈ (Ideal.span {a}).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]; intro u hu
      exact himp u ((mem_zeroLocus_iff.mp hu) a (Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨N, hN⟩ := hb; exact ⟨N, Ideal.mem_span_singleton.mp hN⟩
  obtain ⟨_, h1⟩ := hrad (fun u h ↦ (hzl u).mp h)
  obtain ⟨_, h2⟩ := hrad (fun u h ↦ (hzl u).mpr h)
  exact associated_of_dvd_dvd
    ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_of_dvd_pow h1)
    ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hq).dvd_of_dvd_pow h2)

private lemma rename_univResultant_perm {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    (σ : Equiv.Perm (Fin n)) :
    rename (resultantVarPermEquiv (d := d) σ) (univResultant hn (fun i ↦ hd (σ i))) =
      univResultant hn hd := by
  let K := AlgebraicClosure ℚ
  apply MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective
  let P_K := MvPolynomial.map (Int.castRingHom K)
    (rename (resultantVarPermEquiv (d := d) σ) (univResultant hn (fun i ↦ hd (σ i))))
  let R_K := MvPolynomial.map (Int.castRingHom K) (univResultant hn hd)
  have hPK_eq : P_K = rename (resultantVarPermEquiv (d := d) σ)
      (MvPolynomial.map (Int.castRingHom K) (univResultant hn (fun i ↦ hd (σ i)))) := by
    dsimp only [P_K]; rw [map_rename]
  have hPK_irred : Irreducible P_K := hPK_eq ▸ irreducible_of_ringEquiv
    (renameEquiv K (resultantVarPermEquiv (d := d) σ)).toRingEquiv
    (irreducible_map_univResultant hn (fun i ↦ hd (σ i)) K)
  have hzl : ∀ u : ResultantVar n d → K, eval u R_K = 0 ↔ eval u P_K = 0 := fun u ↦ by
    let F_u : Fin n → MvPolynomial (Fin n) K :=
      fun i ↦ MvPolynomial.map (eval u) (univHomogPoly n d K i)
    have hFu_hom : ∀ i : Fin n, (F_u i).IsHomogeneous (d i) :=
      fun i ↦ (isHomogeneous_univHomogPoly n d K i).map _
    have hev_eq : ∀ Q : MvPolynomial (ResultantVar n d) K,
        eval u Q = evalResultantCoeffs (d := d) F_u Q := fun Q ↦ by
      change (aeval u) Q = (evalResultantCoeffs (d := d) F_u) Q
      congr 1; apply MvPolynomial.algHom_ext; rintro ⟨i, β⟩
      simp [F_u, coeff_map, coeff_univHomogPoly, β.property]
    have hperm_hom : ∀ i : Fin n, (rename σ.symm (F_u (σ i))).IsHomogeneous (d (σ i)) := fun i ↦
      (IsHomogeneous.rename_isHomogeneous_iff σ.symm.injective).mpr (hFu_hom (σ i))
    rw [hev_eq R_K, hev_eq P_K, hPK_eq, ← evalResultantCoeffs_perm_eq,
      show evalResultantCoeffs (d := d) F_u R_K = multivariateResultant hn hd F_u from rfl,
      show evalResultantCoeffs (d := fun i ↦ d (σ i)) (fun i ↦ rename σ.symm (F_u (σ i))) _ =
        multivariateResultant hn (fun i ↦ hd (σ i)) (fun i ↦ rename σ.symm (F_u (σ i))) from rfl,
      multivariateResultant_eq_zero_iff hn hd hFu_hom,
      multivariateResultant_eq_zero_iff hn (fun i ↦ hd (σ i)) hperm_hom]
    constructor
    · rintro ⟨y, hy_ne, hy_root⟩
      refine ⟨y ∘ σ, fun h0 ↦ hy_ne (funext fun k ↦ by simpa using congrFun h0 (σ.symm k)),
        fun i ↦ ?_⟩
      rw [eval_rename, show (y ∘ σ) ∘ σ.symm = y from funext fun _ ↦ by simp]; exact hy_root (σ i)
    · rintro ⟨x, hx_ne, hx_root⟩
      refine ⟨x ∘ σ.symm, fun h0 ↦ hx_ne (funext fun k ↦ by simpa using congrFun h0 (σ k)),
        fun i ↦ ?_⟩
      have h0 := hx_root (σ.symm i); rw [eval_rename] at h0; simpa using h0
  obtain ⟨u_unit, hu_eq⟩ := associated_of_same_zeroLocus_irred
    (irreducible_map_univResultant hn hd K) hPK_irred hzl
  obtain ⟨c, _, hc_eq⟩ := isUnit_mvPoly_iff_exists_C.mp u_unit.isUnit
  have hc1 : c = 1 := by
    let X_pow : Fin n → MvPolynomial (Fin n) K := fun i ↦ X i ^ d i
    have h1 := congrArg (evalResultantCoeffs (d := d) X_pow) hu_eq
    rw [map_mul, hc_eq, evalResultantCoeffs_def, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, ← evalResultantCoeffs_def,
      show evalResultantCoeffs (d := d) X_pow R_K = 1 from multivariateResultant_X_pow hn hd K,
      one_mul, hPK_eq, ← evalResultantCoeffs_perm_eq, show (fun i ↦ rename σ.symm (X_pow (σ i))) =
        fun i ↦ (X i : MvPolynomial (Fin n) K) ^ d (σ i) from funext fun _ ↦ by simp [X_pow]] at h1
    exact h1.trans (multivariateResultant_X_pow hn (fun i ↦ hd (σ i)) K)
  change P_K = R_K; rw [← hu_eq, hc_eq, hc1, map_one, mul_one]

/-- **Simultaneous equation and variable permutation invariance**: permuting both the forms
`F i ↦ F (σ i)` and the variables `X_j ↦ X_{σ⁻¹ j}` leaves `multivariateResultant` unchanged
over any commutative ring `R`. -/
theorem multivariateResultant_perm {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n)) (F : Fin n → MvPolynomial (Fin n) R) :
    multivariateResultant hn (fun i ↦ hd (σ i)) (fun i ↦ rename σ.symm (F (σ i))) =
      multivariateResultant hn hd F := by
  rw [multivariateResultant_def, multivariateResultant_def, evalResultantCoeffs_perm_eq,
    ← map_rename, rename_univResultant_perm hn hd σ]

end HelpersAndPermutation

/-! ### 2. Exact partial degrees, multihomogeneity, and diagonal resultant formula -/

section PartialDegreeAndDiagonal

/-- Indicator weight on `ResultantVar n d` assigning weight `1` to the coefficient variables of
equation `i` and weight `0` to all other equations. -/
@[expose] def resultantRowWeight {n : ℕ} {d : Fin n → ℕ} (i : Fin n) (v : ResultantVar n d) :
    ℕ := if v.1 = i then 1 else 0

/-- Definitional unfolding of `resultantRowWeight`. -/
theorem resultantRowWeight_def {n : ℕ} {d : Fin n → ℕ} (i : Fin n) (v : ResultantVar n d) :
    resultantRowWeight i v = if v.1 = i then 1 else 0 := rfl

/-- `resultantRowWeight i` evaluates to `1` on coefficient variables of equation `i`. -/
@[simp, grind =] theorem resultantRowWeight_eq_one {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    (β : HomogMonomial n (d i)) : resultantRowWeight i ⟨i, β⟩ = 1 := by simp [resultantRowWeight]

/-- `resultantRowWeight i` evaluates to `0` on coefficient variables of equations `j ≠ i`. -/
@[simp, grind =] theorem resultantRowWeight_of_ne {n : ℕ} {d : Fin n → ℕ} {i j : Fin n}
    (hij : j ≠ i) (β : HomogMonomial n (d j)) : resultantRowWeight i ⟨j, β⟩ = 0 := by
  simp [resultantRowWeight, hij]

private def incRowWeight {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} (i : Fin n) :
    ResultantIncVar hn d → ℕ
  | Sum.inl _ => 0
  | Sum.inr w => if w.val.1 = i then 1 else 0

private lemma isWeightedHomogeneous_prod {σ ι R : Type*} [CommSemiring R] {w : σ → ℕ}
    (s : Finset ι) (f : ι → MvPolynomial σ R) (deg : ι → ℕ)
    (hf : ∀ x ∈ s, (f x).IsWeightedHomogeneous w (deg x)) :
    (∏ x ∈ s, f x).IsWeightedHomogeneous w (∑ x ∈ s, deg x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isWeightedHomogeneous_one R w
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma isWeightedHomogeneous_chartCornerFormula {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (i k : Fin n) :
    (chartCornerFormula hn d ℤ k).IsWeightedHomogeneous (incRowWeight hn i)
      (if k = i then 1 else 0) := by
  have hcf := aeval_chartCornerFormula (hn := hn) (d := d) (R := ℤ)
    (X : ResultantIncVar hn d → MvPolynomial (ResultantIncVar hn d) ℤ) k
  rw [MvPolynomial.aeval_X_left_apply] at hcf
  rw [hcf]
  refine IsWeightedHomogeneous.neg (IsWeightedHomogeneous.sum _ _ _ fun β _ ↦ ?_)
  have h1 : (X (Sum.inr ⟨⟨k, β.val⟩, β.property⟩) :
      MvPolynomial (ResultantIncVar hn d) ℤ).IsWeightedHomogeneous
      (incRowWeight hn i) (if k = i then 1 else 0) :=
    isWeightedHomogeneous_X ℤ (incRowWeight hn i) _
  have h2 := isWeightedHomogeneous_prod (w := incRowWeight hn i) Finset.univ
    (fun j : Fin (n - 1) ↦ (X (Sum.inl j) : MvPolynomial (ResultantIncVar hn d) ℤ) ^
      (β.val.val ⟨j.val, by omega⟩))
    (fun _ ↦ 0) (fun j _ ↦ by
      have hX : (X (Sum.inl j) : MvPolynomial (ResultantIncVar hn d) ℤ).IsWeightedHomogeneous
          (incRowWeight hn i) 0 := isWeightedHomogeneous_X ℤ (incRowWeight hn i) (Sum.inl j)
      simpa [smul_eq_mul] using hX.pow (β.val.val ⟨j.val, by omega⟩))
  simpa using h1.mul h2

private lemma isWeightedHomogeneous_resultantIncHom {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (i : Fin n) {m : ℕ} {P : MvPolynomial (ResultantVar n d) ℤ}
    (hP : P.IsWeightedHomogeneous (resultantRowWeight i) m) :
    (resultantIncHom hn d ℤ P).IsWeightedHomogeneous (incRowWeight hn i) m := by
  rw [P.as_sum, map_sum]; refine IsWeightedHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hs_w : Finsupp.weight (resultantRowWeight i) s = m := hP (mem_support_iff.mp hs)
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : (resultantIncHom hn d ℤ (C (P.coeff s))).IsWeightedHomogeneous
      (incRowWeight hn i) 0 := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  have hprod := isWeightedHomogeneous_prod (w := incRowWeight hn i) s.support
    (fun v ↦ (resultantIncHom hn d ℤ (X v)) ^ s v) (fun v ↦ s v * resultantRowWeight i v)
    fun v _ ↦ by
      have hX : (resultantIncHom hn d ℤ (X v)).IsWeightedHomogeneous (incRowWeight hn i)
          (resultantRowWeight i v) := by
        by_cases hv : v.2 = cornerMonomial hn d v.1
        · rcases v with ⟨k, β⟩; dsimp at hv ⊢; subst hv
          rw [resultantIncHom_X_corner]; exact isWeightedHomogeneous_chartCornerFormula hn i k
        · rw [resultantIncHom_X_of_ne hn d ℤ hv]
          exact isWeightedHomogeneous_X ℤ (incRowWeight hn i) (Sum.inr ⟨v, hv⟩)
      simpa [smul_eq_mul] using hX.pow (s v)
  rw [show (∑ v ∈ s.support, s v * resultantRowWeight i v) = m by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hs_w] at hprod
  simpa using hC.mul hprod

private lemma weightedTotalDegree_le_mul {σ R : Type*} [CommRing R] [IsDomain R] (w : σ → ℕ)
    {p q : MvPolynomial σ R} (hp : p ≠ 0) (hq : q ≠ 0) :
    p.weightedTotalDegree w ≤ (p * q).weightedTotalDegree w := by
  classical
  let φ : MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) :=
    eval₂Hom (Polynomial.C.comp C) fun v ↦ Polynomial.C (X v) * Polynomial.X ^ w v
  have hφ_coeff : ∀ (f : MvPolynomial σ R) (k : ℕ),
      (φ f).coeff k = weightedHomogeneousComponent w k f := fun f k ↦ by
    conv_lhs => rw [f.as_sum, map_sum]
    rw [weightedHomogeneousComponent_apply, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ s : σ →₀ ℕ, (φ (monomial s (f.coeff s))).coeff k =
        if Finsupp.weight w s = k then monomial s (f.coeff s) else 0 := fun s ↦ by
      rw [eval₂Hom_monomial, RingHom.comp_apply, Finsupp.prod]
      have hprod : (∏ v ∈ s.support, (Polynomial.C (X v) * Polynomial.X ^ w v) ^ s v) =
          Polynomial.C (∏ v ∈ s.support, (X v : MvPolynomial σ R) ^ s v) *
            Polynomial.X ^ (Finsupp.weight w s) := by
        rw [Finset.prod_congr rfl fun _ _ ↦ by rw [mul_pow, ← map_pow, ← pow_mul],
          Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
        congr 2; rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hprod, ← mul_assoc, ← map_mul, show C (f.coeff s) * ∏ v ∈ s.support, X v ^ s v =
        monomial s (f.coeff s) by rw [monomial_eq, Finsupp.prod], Polynomial.coeff_C_mul_X_pow]
      simp only [eq_comm]
    simp_rw [hterm]; rw [Finset.sum_filter]
  have hφ_deg : ∀ f : MvPolynomial σ R, (φ f).natDegree = f.weightedTotalDegree w := fun f ↦ by
    by_cases hf : f = 0
    · subst hf; simp [weightedTotalDegree_zero]
    · apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk; rw [hφ_coeff]; exact weightedHomogeneousComponent_eq_zero k f hk
      · obtain ⟨s, hs, hs_max⟩ := Finset.exists_mem_eq_sup f.support
          (support_nonempty.mpr hf) (fun s ↦ Finsupp.weight w s)
        refine Polynomial.le_natDegree_of_ne_zero fun h0 ↦ ?_
        rw [hφ_coeff] at h0; have hc := congrArg (fun g ↦ g.coeff s) h0
        have hsw : Finsupp.weight w s = f.weightedTotalDegree w := hs_max.symm
        rw [coeff_weightedHomogeneousComponent, ite_eq_left hsw] at hc
        exact mem_support_iff.mp hs hc
  have hφ_ne : ∀ f : MvPolynomial σ R, f ≠ 0 → φ f ≠ 0 := fun f hf h0 ↦ by
    obtain ⟨s, hs⟩ := support_nonempty.mpr hf
    have hc := congrArg (fun g ↦ (g.coeff (Finsupp.weight w s)).coeff s) h0
    rw [hφ_coeff, coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hc
    exact mem_support_iff.mp hs hc
  rw [← hφ_deg p, ← hφ_deg (p * q), map_mul, Polynomial.natDegree_mul (hφ_ne p hp) (hφ_ne q hq)]
  exact Nat.le_add_right _ _

private lemma isWeightedHomogeneous_row_univResultant_self {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (i : Fin n) :
    (univResultant hn hd).IsWeightedHomogeneous (resultantRowWeight i)
      ((univResultant hn hd).weightedTotalDegree (resultantRowWeight i)) := by
  set R := univResultant hn hd; set w := resultantRowWeight (d := d) i
  set N := R.weightedTotalDegree w
  have hR_ne : R ≠ 0 := (irreducible_univResultant hn hd).ne_zero
  have hcomp_dvd : ∀ m : ℕ, R ∣ weightedHomogeneousComponent w m R := fun m ↦ by
    rw [← Ideal.mem_span_singleton, ← ker_resultantIncHom_int hn hd, RingHom.mem_ker]
    have h0 : resultantIncHom hn d ℤ R = 0 := by
      change (resultantIncHom hn d ℤ).toRingHom R = 0
      rw [← RingHom.mem_ker, ker_resultantIncHom_int hn hd]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hfin := weightedHomogeneousComponent_finsupp (w := w) R
    have hsum := congrArg (resultantIncHom hn d ℤ) (sum_weightedHomogeneousComponent w R)
    rw [h0, finsum_eq_sum _ hfin, map_sum] at hsum
    have hhom : ∀ k : ℕ, (resultantIncHom hn d ℤ
        (weightedHomogeneousComponent w k R)).IsWeightedHomogeneous (incRowWeight hn i) k :=
      fun k ↦ isWeightedHomogeneous_resultantIncHom hn i
        (weightedHomogeneousComponent_isWeightedHomogeneous k R)
    have hcomp_eq : weightedHomogeneousComponent (incRowWeight hn i) m
        (∑ k ∈ hfin.toFinset, resultantIncHom hn d ℤ (weightedHomogeneousComponent w k R)) =
        resultantIncHom hn d ℤ (weightedHomogeneousComponent w m R) := by
      rw [map_sum]; by_cases hm : m ∈ hfin.toFinset
      · rw [Finset.sum_eq_single m]
        · exact (hhom m).weightedHomogeneousComponent_same
        · intro k _ hkm; exact (hhom k).weightedHomogeneousComponent_ne m hkm.symm
        · exact fun habs ↦ absurd hm habs
      · rw [show weightedHomogeneousComponent w m R = 0 by
          by_contra hne; exact hm ((Set.Finite.mem_toFinset hfin).mpr hne), map_zero]
        exact Finset.sum_eq_zero fun k hk ↦ (hhom k).weightedHomogeneousComponent_ne m
          (fun heq ↦ hm (heq ▸ hk))
    rw [hsum, map_zero] at hcomp_eq; exact hcomp_eq.symm
  intro s hs
  have hle : Finsupp.weight w s ≤ N := le_weightedTotalDegree w (mem_support_iff.mpr hs)
  by_contra hne
  have hcomp_ne : weightedHomogeneousComponent w (Finsupp.weight w s) R ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun g ↦ g.coeff s) h0
    rw [coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hc; exact hs hc
  obtain ⟨Q, hQ⟩ := hcomp_dvd (Finsupp.weight w s)
  have hN_le := hQ ▸ weightedTotalDegree_le_mul w hR_ne
    (fun h0 ↦ hcomp_ne (by rw [hQ, h0, mul_zero]))
  have hcomp_deg_le : (weightedHomogeneousComponent w (Finsupp.weight w s) R).weightedTotalDegree w
      ≤ Finsupp.weight w s := by
    rw [weightedTotalDegree, Finset.sup_le_iff]; intro t ht
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ht; exact ht.2.le
  omega

private lemma card_macaulayPivot_eq_lastIdx {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) :
    (Finset.univ.filter fun α : HomogMonomial n (macaulayCritDeg d) ↦
      macaulayPivot hd α = lastIdx hn).card =
      ∏ j ∈ Finset.univ.erase (lastIdx hn), d j := by
  let S_last := Finset.univ.filter fun α : HomogMonomial n (macaulayCritDeg d) ↦
    macaulayPivot hd α = lastIdx hn
  let e : {α : HomogMonomial n (macaulayCritDeg d) // α ∈ S_last} ≃
      ∀ j : {k : Fin n // k ∈ Finset.univ.erase (lastIdx hn)}, Fin (d j.val) :=
    { toFun := fun α j ↦ ⟨α.val.val j.val, by
        have hpiv : macaulayPivot hd α.val = lastIdx hn := (Finset.mem_filter.mp α.property).2
        exact lt_of_lt_macaulayPivot hd α.val j.val (hpiv.symm ▸
          lt_of_le_of_ne (Fin.le_def.mpr (by rw [val_lastIdx]; omega))
              (Finset.mem_erase.mp j.property).1)⟩
      invFun := fun f ↦ by
        let sum_head := ∑ j : {k : Fin n // k ∈ Finset.univ.erase (lastIdx hn)}, (f j).val
        have hsum_le : sum_head + d (lastIdx hn) ≤ macaulayCritDeg d := by
          have h2 : sum_head ≤ ∑ j : {k : Fin n // k ∈ Finset.univ.erase (lastIdx hn)},
              (d j.val - 1) := Finset.sum_le_sum fun j _ ↦ by have := (f j).isLt; omega
          have h3 : (∑ j : {k : Fin n // k ∈ Finset.univ.erase (lastIdx hn)}, (d j.val - 1)) +
              (d (lastIdx hn) - 1) = ∑ k : Fin n, (d k - 1) := by
            rw [Finset.sum_coe_sort (Finset.univ.erase (lastIdx hn)) (fun k ↦ d k - 1), add_comm,
              Finset.add_sum_erase Finset.univ (fun k ↦ d k - 1) (Finset.mem_univ (lastIdx hn))]
          have hlast := hd (lastIdx hn); rw [macaulayCritDeg_def]; omega
        let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k ↦
          if hk : k = lastIdx hn then macaulayCritDeg d - sum_head
          else (f ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩).val
        have hm_last : m (lastIdx hn) = macaulayCritDeg d - sum_head := by simp [m]
        have hm_deg : m.degree = macaulayCritDeg d := by
          rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)
            (fun _ _ h ↦ Finsupp.notMem_support_iff.mp h),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (lastIdx hn)), hm_last,
            show ∑ k ∈ Finset.univ.erase (lastIdx hn), m k = sum_head by
              rw [← Finset.sum_coe_sort (Finset.univ.erase (lastIdx hn))]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hjne : j.val ≠ lastIdx hn := (Finset.mem_erase.mp j.property).1; simp [m, hjne]]
          omega
        refine ⟨⟨m, hm_deg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (macaulayPivot_eq_iff _ _ _).mpr ⟨by rw [hm_last]; omega, fun j hj ↦ ?_⟩⟩⟩
        have hjne : j ≠ lastIdx hn := ne_of_lt hj; simp [m, hjne]
      left_inv := fun α ↦ by
        apply Subtype.ext; apply Subtype.ext; ext k; by_cases hk : k = lastIdx hn
        · subst hk; have hsum := α.val.sum_apply
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (lastIdx hn)),
            ← Finset.sum_coe_sort (Finset.univ.erase (lastIdx hn))] at hsum
          change (if h : lastIdx hn = lastIdx hn then _ else _) = α.val.val (lastIdx hn)
          rw [dite_eq_left rfl]; dsimp only; omega
        · simp [hk]
      right_inv := fun f ↦ funext fun j ↦ Fin.ext (by
        have hjne : j.val ≠ lastIdx hn := (Finset.mem_erase.mp j.property).1; simp [hjne]) }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] at hcard
  rw [hcard, Finset.prod_coe_sort]

private lemma weightedTotalDegree_det_le {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : σ → ℕ) (M : Matrix ι ι (MvPolynomial σ ℤ)) (r : ι → ℕ)
    (hM : ∀ i j, (M i j).weightedTotalDegree w ≤ r i) :
    M.det.weightedTotalDegree w ≤ ∑ i : ι, r i := by
  classical
  have hwt_add : ∀ a b : MvPolynomial σ ℤ,
      (a + b).weightedTotalDegree w ≤ max (a.weightedTotalDegree w) (b.weightedTotalDegree w) :=
    fun a b ↦ by
      rw [weightedTotalDegree, Finset.sup_le_iff]; intro s hs
      rcases Finset.mem_union.mp (support_add hs) with h | h
      · exact le_max_of_le_left (le_weightedTotalDegree w h)
      · exact le_max_of_le_right (le_weightedTotalDegree w h)
  have hwt_sum : ∀ (s : Finset (Equiv.Perm ι)) (f : Equiv.Perm ι → MvPolynomial σ ℤ) (B : ℕ),
      (∀ x ∈ s, (f x).weightedTotalDegree w ≤ B) → (∑ x ∈ s, f x).weightedTotalDegree w ≤ B := by
    intro s f B hf; induction s using Finset.induction_on with
    | empty => simp [weightedTotalDegree_zero]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hwt_add _ _).trans (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))
  have hwt_mul : ∀ a b : MvPolynomial σ ℤ,
      (a * b).weightedTotalDegree w ≤ a.weightedTotalDegree w + b.weightedTotalDegree w :=
    fun a b ↦ by
      rw [weightedTotalDegree, Finset.sup_le_iff]; intro s hs
      obtain ⟨t, ht, u, hu, rfl⟩ := Finset.mem_add.mp (support_mul a b hs)
      rw [map_add]; exact Nat.add_le_add (le_weightedTotalDegree w ht) (le_weightedTotalDegree w hu)
  have hwt_prod : ∀ (s : Finset ι) (f : ι → MvPolynomial σ ℤ),
      (∏ x ∈ s, f x).weightedTotalDegree w ≤ ∑ x ∈ s, (f x).weightedTotalDegree w := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp [weightedTotalDegree, support_one]
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (hwt_mul _ _).trans (Nat.add_le_add_left ih _)
  rw [Matrix.det_apply']; refine hwt_sum Finset.univ _ _ fun π _ ↦ ?_
  have hsign : ∀ p : MvPolynomial σ ℤ,
      (((Equiv.Perm.sign π : ℤ) : MvPolynomial σ ℤ) * p).weightedTotalDegree w ≤
        p.weightedTotalDegree w := fun p ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · simp [hs]
    · simp only [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      simp [weightedTotalDegree, support_neg]
  refine (hsign _).trans ((hwt_prod Finset.univ _).trans
    ((Finset.sum_le_sum fun γ _ ↦ hM (π γ) γ).trans ?_))
  rw [Equiv.Perm.sum_comp π Finset.univ r (by simp)]

private lemma weightedTotalDegree_lastIdx_univResultant_le {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) :
    (univResultant hn hd).weightedTotalDegree (resultantRowWeight (lastIdx hn)) ≤
      ∏ j ∈ Finset.univ.erase (lastIdx hn), d j := by
  set w := resultantRowWeight (d := d) (lastIdx hn)
  set M := macaulayMatrix hd (univHomogPoly n d ℤ)
  have hM_deg := weightedTotalDegree_det_le w M
    (fun α ↦ if macaulayPivot hd α = lastIdx hn then 1 else 0) fun α γ ↦ by
      dsimp only [M]; rw [macaulayMatrix_apply]
      split_ifs with hle hpiv hpiv
      · rw [coeff_univHomogPoly]; split_ifs
        · rw [weightedTotalDegree, support_X, Finset.sup_singleton, Finsupp.weight_single,
            one_smul]; simp [w, resultantRowWeight, hpiv]
        · simp [weightedTotalDegree_zero]
      · rw [coeff_univHomogPoly]; split_ifs
        · rw [weightedTotalDegree, support_X, Finset.sup_singleton, Finsupp.weight_single,
            one_smul]; simp [w, hpiv]
        · simp [weightedTotalDegree_zero]
      · simp [weightedTotalDegree_zero]
      · simp [weightedTotalDegree_zero]
  have hsum_card : (∑ α : HomogMonomial n (macaulayCritDeg d),
      if macaulayPivot hd α = lastIdx hn then 1 else 0) =
      ∏ j ∈ Finset.univ.erase (lastIdx hn), d j := by
    rw [Finset.sum_boole, Nat.cast_id]; exact card_macaulayPivot_eq_lastIdx hn hd
  obtain ⟨Q, hQ⟩ := univResultant_dvd_det_macaulayMatrix hn hd
  have hM_ne : M.det ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h1 := evalResultantCoeffs_X_pow_det_macaulayMatrix hd
    rw [h0, map_zero] at h1; exact h1.symm)
  exact (hQ ▸ weightedTotalDegree_le_mul w (irreducible_univResultant hn hd).ne_zero
    (right_ne_zero_of_mul (hQ ▸ hM_ne))).trans (hsum_card ▸ hM_deg)

private lemma mixedRadix_injective {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} {B : ℕ}
    (hB : ∀ j : Fin n, d j < B) :
    Function.Injective (fun r : ∀ j : Fin (n - 1), Fin (d ⟨j.val, by omega⟩) ↦
      ∑ j : Fin (n - 1), B ^ j.val * ((r j).val + 1)) := by
  intro r₁ r₂ heq
  suffices ∀ m : ℕ, ∀ j : Fin (n - 1), j.val < m →
      r₁ j = r₂ j from funext fun j ↦ this (n - 1) j j.isLt
  intro m; induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj; by_cases hjm : j.val < m
    · exact ih j hjm
    · have hj_eq : j.val = m := by omega
      have htail : ∀ r : ∀ k : Fin (n - 1), Fin (d ⟨k.val, by omega⟩),
          ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ m ≤ k.val), B ^ k.val * ((r k).val + 1) =
          B ^ m * (((r j).val + 1) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ m + 1 ≤ k.val),
              B ^ (k.val - (m + 1)) * B * ((r k).val + 1)) := fun r ↦ by
        have hj_mem : j ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ m ≤ k.val) := by simp [hj_eq]
        have herase : (Finset.univ.filter (fun k : Fin (n - 1) ↦ m ≤ k.val)).erase j =
            Finset.univ.filter (fun k : Fin (n - 1) ↦ m + 1 ≤ k.val) := by
          ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hne, _hle⟩ ↦ by
              have : k.val ≠ m := fun h ↦ hne (Fin.ext (h.trans hj_eq.symm)); omega,
            fun hle ↦ ⟨fun h ↦ by subst h; omega, by omega⟩⟩
        rw [← Finset.add_sum_erase _ _ hj_mem, herase, show B ^ j.val = B ^ m by rw [hj_eq],
          mul_add (B ^ m) ((r j).val + 1)]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkle : m + 1 ≤ k.val := (Finset.mem_filter.mp hk).2
        rw [show B ^ k.val = B ^ m * (B ^ (k.val - (m + 1)) * B) by
          rw [mul_left_comm, ← pow_succ, ← pow_add]; congr 1; omega, mul_assoc]
      have hhead_eq : ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < m),
          B ^ k.val * ((r₁ k).val + 1) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < m), B ^ k.val * ((r₂ k).val +
              1) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_filter.mp hk).2]
      have hsplit : ∀ r : ∀ k : Fin (n - 1), Fin (d ⟨k.val, by omega⟩),
          (∑ k : Fin (n - 1), B ^ k.val * ((r k).val + 1)) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin (n -
                1) ↦ k.val < m), B ^ k.val * ((r k).val + 1)) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ m ≤
                k.val), B ^ k.val * ((r k).val + 1)) :=
        fun r ↦ by
          simpa only [not_lt] using (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : Fin (n - 1) ↦ k.val < m) (fun k : Fin (n - 1) ↦ B ^ k.val * ((r k).val +
                1))).symm
      dsimp only at heq
      rw [hsplit r₁, hsplit r₂, hhead_eq, add_right_inj, htail r₁, htail r₂] at heq
      have hquot := Nat.eq_of_mul_eq_mul_left
        (pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (hB ⟨j.val, by omega⟩)) m) heq
      have hdivB : ∀ r : ∀ k : Fin (n - 1), Fin (d ⟨k.val, by omega⟩),
          B ∣ ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ m + 1 ≤ k.val),
            B ^ (k.val - (m + 1)) * B * ((r k).val + 1) := fun r ↦
        Finset.dvd_sum fun k _ ↦ ⟨B ^ (k.val - (m + 1)) * ((r k).val + 1), by ring⟩
      obtain ⟨q₁, hq₁⟩ := hdivB r₁; obtain ⟨q₂, hq₂⟩ := hdivB r₂
      have hmod := congrArg (· % B) hquot
      rw [hq₁, hq₂, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (r₁ j).isLt)
            (hB ⟨j.val, by omega⟩)),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (r₂ j).isLt)
            (hB ⟨j.val, by omega⟩))]
        at hmod
      exact Fin.ext (by omega)

private lemma prod_erase_le_weightedTotalDegree_lastIdx {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) :
    ∏ j ∈ Finset.univ.erase (lastIdx hn), d j ≤
      (univResultant hn hd).weightedTotalDegree (resultantRowWeight (lastIdx hn)) := by
  classical
  set w := resultantRowWeight (d := d) (lastIdx hn); let K := AlgebraicClosure ℚ
  by_cases hn1 : n = 1
  · subst hn1
    have hemp : Finset.univ.erase (lastIdx hn) = ∅ := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_not]; exact Fin.eq_zero j ▸ (Fin.eq_zero (lastIdx hn)).symm
    rw [hemp, Finset.prod_empty]; by_contra hlt
    have hdeg0 : (univResultant hn hd).weightedTotalDegree w = 0 := by omega
    have hhom0 := hdeg0 ▸ isWeightedHomogeneous_row_univResultant_self hn hd (lastIdx hn)
    have h0 : multivariateResultant hn hd (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 1) K)) = 0 :=
      (multivariateResultant_eq_zero_iff hn hd (fun _ ↦ isHomogeneous_zero _ _ _)).mpr
        ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), fun _ ↦ by simp⟩
    have hC : univResultant hn hd = C ((univResultant hn hd).coeff 0) := by
      ext s; by_cases hs : s = 0
      · subst hs; rw [coeff_C, ite_eq_left rfl]
      · rw [coeff_C, ite_eq_right hs]; by_contra hc
        have hw0 : Finsupp.weight w s = 0 := hhom0 hc
        obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs
        have hv1 : v.1 = lastIdx hn := Fin.ext (by omega)
        have hsv : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hle := Finset.single_le_sum (f := fun v ↦ s v * w v) (fun _ _ ↦ Nat.zero_le _) hv
        rw [Finsupp.weight_apply, Finsupp.sum] at hw0
        simp only [smul_eq_mul, w, resultantRowWeight, hv1, ↓reduceIte, mul_one] at hle hw0; omega
    have hval1 : (univResultant hn hd).coeff 0 = 1 := by
      have hx := evalResultantCoeffs_X_pow_univResultant hn hd
      rw [hC, evalResultantCoeffs_def, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hx
      exact hx
    rw [multivariateResultant_def, hC, hval1, map_one, map_one, map_one] at h0; exact one_ne_zero h0
  · let B : ℕ := (Finset.univ.sup d) + 2
    have hd_lt_B : ∀ j : Fin n, d j < B := fun j ↦
      Nat.lt_of_le_of_lt (Finset.le_sup (f := d) (Finset.mem_univ j)) (by omega)
    let G_T : Fin n → MvPolynomial (Fin n) (Polynomial K) := fun k ↦
      if k = lastIdx hn then
        ((∑ j : Fin (n -
            1), C (Polynomial.C ((B ^ j.val : ℕ) : K)) * X (⟨j.val, by omega⟩ : Fin n)) -
          C Polynomial.X * X (lastIdx hn)) * X (lastIdx hn) ^ (d (lastIdx hn) - 1)
      else ∏ r ∈ Finset.range (d k), (X k - C (Polynomial.C (((r + 1 : ℕ) : K))) * X (lastIdx hn))
    have hGT_hom : ∀ k : Fin n, (G_T k).IsHomogeneous (d k) := fun k ↦ by
      dsimp only [G_T]; split_ifs with hk
      · subst hk
        have hlin : ((∑ j : Fin (n - 1),
            C (Polynomial.C ((B ^ j.val : ℕ) : K)) * X (⟨j.val, by omega⟩ : Fin n)) -
            C Polynomial.X * X (lastIdx hn)).IsHomogeneous 1 :=
          (IsHomogeneous.sum _ _ _ fun j _ ↦ (isHomogeneous_X _ _).C_mul _).sub
            ((isHomogeneous_X _ (lastIdx hn)).C_mul _)
        simpa [Nat.add_sub_of_le (hd (lastIdx hn))] using
          hlin.mul (isHomogeneous_X_pow (lastIdx hn) (d (lastIdx hn) - 1))
      · simpa using IsHomogeneous.prod (Finset.range (d k))
          (fun r ↦ X k - C (Polynomial.C (((r + 1 : ℕ) : K))) * X (lastIdx hn))
          (fun _ ↦ 1) (fun _ _ ↦ (isHomogeneous_X _ k).sub ((isHomogeneous_X _ _).C_mul _))
    let h_poly : Polynomial K := multivariateResultant hn hd G_T
    have h_deg_le : h_poly.natDegree ≤ (univResultant hn hd).weightedTotalDegree w := by
      have hcoeff_deg : ∀ v : ResultantVar n d,
          ((G_T v.1).coeff v.2.val).natDegree ≤ w v := fun ⟨k, β⟩ ↦ by
        dsimp only [G_T, w, resultantRowWeight]; split_ifs with hk
        · subst hk; rw [X_pow_eq_monomial, coeff_mul_monomial']; split_ifs
          · rw [mul_one, AddMonoidAlgebra.coeff_sub_apply]
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
            · rw [coeff_sum]
              refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
              change ((C (Polynomial.C ((B ^ j.val : ℕ) : K)) *
                X (⟨j.val, by omega⟩ : Fin n)).coeff _).natDegree ≤ 1
              rw [coeff_C_mul, coeff_X]; split_ifs <;> simp
            · rw [coeff_C_mul, coeff_X]; split_ifs <;> simp
          · simp
        · rw [show (∏ r ∈ Finset.range (d k),
              (X k - C (Polynomial.C (((r + 1 : ℕ) : K))) * X (lastIdx hn))) =
              MvPolynomial.map Polynomial.C
                (∏ r ∈ Finset.range (d k), (X k - C ((r + 1 : ℕ) : K) * X (lastIdx hn))) by simp,
            coeff_map, Polynomial.natDegree_C]
      dsimp only [h_poly]; rw [multivariateResultant_def]
      let P_poly := MvPolynomial.map (Int.castRingHom (Polynomial K)) (univResultant hn hd)
      change (evalResultantCoeffs (d := d) G_T P_poly).natDegree ≤ _
      rw [P_poly.as_sum, map_sum]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
      have hs_Z : s ∈ (univResultant hn hd).support := by
        have hc := mem_support_iff.mp hs; rw [coeff_map] at hc
        exact mem_support_iff.mpr fun h0 ↦ hc (by rw [h0, map_zero])
      change (evalResultantCoeffs (d := d) G_T (monomial s (P_poly.coeff s))).natDegree ≤ _
      rw [evalResultantCoeffs_def, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
        Finsupp.prod]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [show (P_poly.coeff s).natDegree = 0 by
        dsimp only [P_poly]; rw [coeff_map, show Int.castRingHom (Polynomial K) =
          Polynomial.C.comp (Int.castRingHom K) from RingHom.ext fun _ ↦ by simp,
          RingHom.comp_apply, Polynomial.natDegree_C], zero_add]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ v ∈ s.support, (((G_T v.1).coeff v.2.val) ^ s v).natDegree
          ≤ ∑ v ∈ s.support, s v * w v := Finset.sum_le_sum fun v _ ↦
            Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hcoeff_deg v))
        _ = Finsupp.weight w s := by simp [Finsupp.weight_apply, Finsupp.sum]
        _ ≤ (univResultant hn hd).weightedTotalDegree w := le_weightedTotalDegree w hs_Z
    have h_eval : ∀ τ : K, h_poly.eval τ =
        multivariateResultant hn hd (fun k ↦ MvPolynomial.map (Polynomial.evalRingHom τ) (G_T k)) :=
      fun τ ↦ map_multivariateResultant hn hd (Polynomial.evalRingHom τ) G_T
    let valGrid : (∀ j : Fin (n - 1), Fin (d ⟨j.val, by omega⟩)) → ℕ := fun r ↦
      ∑ j : Fin (n - 1), B ^ j.val * ((r j).val + 1)
    have hval_pos : ∀ r : ∀ j : Fin (n - 1), Fin (d ⟨j.val, by omega⟩), 0 < valGrid r := fun r ↦
      Nat.lt_of_lt_of_le (Nat.mul_pos (pow_pos (by omega) _) (Nat.succ_pos _))
        (Finset.single_le_sum (f := fun j : Fin (n - 1) ↦ B ^ j.val * ((r j).val + 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin (n - 1))))
    have hh0_ne : h_poly.eval 0 ≠ 0 := by
      rw [h_eval 0]; intro hres0
      have hhom0 : ∀ k : Fin n,
          (MvPolynomial.map (Polynomial.evalRingHom (0 : K)) (G_T k)).IsHomogeneous (d k) :=
        fun k ↦ (hGT_hom k).map _
      obtain ⟨x, hx_ne, hx_root⟩ := (multivariateResultant_eq_zero_iff hn hd hhom0).mp hres0
      have hx_last_ne : x (lastIdx hn) ≠ 0 := fun hlast0 ↦ hx_ne (funext fun k ↦ by
        by_cases hk : k = lastIdx hn
        · exact hk ▸ hlast0
        · have hk0 := hx_root k
          simp only [G_T, hk, ↓reduceIte, map_prod, map_sub, map_mul, map_X, map_C,
            Polynomial.coe_evalRingHom, Polynomial.eval_C, eval_X, hlast0, mul_zero, sub_zero,
            Finset.prod_const, Finset.card_range] at hk0
          exact eq_zero_of_pow_eq_zero hk0)
      let y : Fin n → K := (x (lastIdx hn))⁻¹ • x
      have hy_last : y (lastIdx hn) = 1 := by simp [y, inv_mul_cancel₀ hx_last_ne]
      have hy_root : ∀ k : Fin n,
          eval y (MvPolynomial.map (Polynomial.evalRingHom 0) (G_T k)) = 0 :=
        fun k ↦ by rw [eval_smul_of_isHomogeneous (hhom0 k), hx_root k, mul_zero]
      have hy_grid : ∀ j : Fin (n - 1), ∃ r : Fin (d ⟨j.val, by omega⟩),
          y ⟨j.val, by omega⟩ = ((r.val + 1 : ℕ) : K) := fun j ↦ by
        have hjne : (⟨j.val, by omega⟩ : Fin n) ≠ lastIdx hn :=
          Fin.ne_of_val_ne (by rw [val_lastIdx]; dsimp only; have := j.isLt; omega)
        have h0 := hy_root ⟨j.val, by omega⟩
        simp only [G_T, hjne, ↓reduceIte, map_prod, map_sub, map_mul, map_X, map_C,
          Polynomial.coe_evalRingHom, Polynomial.eval_C, eval_C, eval_X, hy_last, mul_one,
          Finset.prod_eq_zero_iff, Finset.mem_range, sub_eq_zero] at h0
        obtain ⟨r, hr, heq⟩ := h0; exact ⟨⟨r, hr⟩, heq⟩
      choose r hr using hy_grid; have hlast_0 := hy_root (lastIdx hn)
      simp only [G_T, ↓reduceIte, map_mul, map_sub, map_sum, map_pow, map_C, map_X,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, eval_C, eval_X, hy_last,
        mul_one, sub_zero, one_pow] at hlast_0
      exact (Nat.cast_ne_zero (R := K).mpr (hval_pos r).ne')
        (by dsimp only [valGrid]; rw [Nat.cast_sum]; simpa [hr] using hlast_0)
    have hh_ne : h_poly ≠ 0 := fun h0 ↦ hh0_ne (by rw [h0, Polynomial.eval_zero])
    have hval_root : ∀ r : ∀ j : Fin (n - 1), Fin (d ⟨j.val, by omega⟩),
        h_poly.IsRoot ((valGrid r : ℕ) : K) := fun r ↦ by
      rw [Polynomial.IsRoot.def, h_eval]
      refine (multivariateResultant_eq_zero_iff hn hd (fun k ↦ (hGT_hom k).map _)).mpr ?_
      let y : Fin n → K := fun k ↦
        if hk : k.val < n - 1 then (((r ⟨k.val, hk⟩).val + 1 : ℕ) : K) else 1
      have hlast_not_lt : ¬ (lastIdx hn).val < n - 1 := by rw [val_lastIdx]; exact lt_irrefl _
      have hy_ne : y ≠ 0 := fun h0 ↦ one_ne_zero (by
        have h1 := congrFun h0 (lastIdx hn)
        simp only [y, hlast_not_lt, ↓reduceDIte, Pi.zero_apply] at h1; exact h1)
      refine ⟨y, hy_ne, fun k ↦ ?_⟩
      by_cases hk : k = lastIdx hn
      · subst hk
        simp only [G_T, ↓reduceIte, map_mul, map_sub, map_sum, map_pow, map_C, map_X,
          Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, eval_C, eval_X,
          y, hlast_not_lt, ↓reduceDIte, one_pow, mul_one]
        rw [show (∑ j : Fin (n - 1), ((B ^ j.val : ℕ) : K) *
            if h : j.val < n - 1 then (((r ⟨j.val, h⟩).val + 1 : ℕ) : K) else 1) =
            ((valGrid r : ℕ) : K) by
          dsimp only [valGrid]; rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt], sub_self]
      · have hk_lt : k.val < n - 1 := by
          have hne : k.val ≠ n - 1 := fun h ↦ hk (Fin.ext (h.trans (val_lastIdx hn).symm)); omega
        dsimp only [G_T]; rw [ite_eq_right hk]
        simp only [map_prod, map_sub, map_mul, map_X, map_C, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, eval_C, eval_X, y, hlast_not_lt, ↓reduceDIte, hk_lt, mul_one]
        have hlt_dk : (r ⟨k.val, hk_lt⟩).val < d k :=
          Nat.lt_of_lt_of_eq (r ⟨k.val, hk_lt⟩).isLt (congrArg d (Fin.ext rfl))
        exact Finset.prod_eq_zero (Finset.mem_range.mpr hlt_dk) (sub_self _)
    let S_roots : Finset K := Finset.univ.image (Nat.cast ∘ valGrid)
    have hcard_roots : S_roots.card = ∏ j ∈ Finset.univ.erase (lastIdx hn), d j := by
      dsimp only [S_roots]
      rw [Finset.card_image_of_injective _
        (Nat.cast_injective.comp (mixedRadix_injective hn hd_lt_B)),
        Finset.card_univ, Fintype.card_pi]
      simp only [Fintype.card_fin]
      rw [← Finset.prod_coe_sort (Finset.univ.erase (lastIdx hn))]
      exact Fintype.prod_equiv
        { toFun := fun j ↦ ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by rw [val_lastIdx]; dsimp only; have := j.isLt; omega),
              Finset.mem_univ _⟩⟩
          invFun := fun k ↦ ⟨k.val.val, by
            have hne : k.val.val ≠ n - 1 :=
              fun h ↦ (Finset.mem_erase.mp k.property).1 (Fin.ext (h.trans (val_lastIdx hn).symm))
            omega⟩
          left_inv := fun _ ↦ Fin.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) } _ _ fun _ ↦ rfl
    have hsub : S_roots ⊆ h_poly.roots.toFinset := fun a ha ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hh_ne).mpr (hval_root r))
    calc ∏ j ∈ Finset.univ.erase (lastIdx hn), d j
        = S_roots.card := hcard_roots.symm
      _ ≤ h_poly.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ h_poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ h_poly.natDegree := Polynomial.card_roots' h_poly
      _ ≤ (univResultant hn hd).weightedTotalDegree w := h_deg_le

/-- **Exact multihomogeneity of `univResultant`**: for every `i : Fin n`, `univResultant hn hd`
is weighted homogeneous in the coefficient variables of equation `i` of exact degree
`∏ j ∈ Finset.univ.erase i, d j`. -/
theorem isWeightedHomogeneous_row_univResultant {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (i : Fin n) :
    (univResultant hn hd).IsWeightedHomogeneous (resultantRowWeight i)
      (∏ j ∈ Finset.univ.erase i, d j) := by
  have hlast : ∀ {d' : Fin n → ℕ} (hd' : ∀ k, 1 ≤ d' k),
      (univResultant hn hd').IsWeightedHomogeneous (resultantRowWeight (lastIdx hn))
        (∏ j ∈ Finset.univ.erase (lastIdx hn), d' j) := fun hd' ↦
    (le_antisymm (weightedTotalDegree_lastIdx_univResultant_le hn hd')
      (prod_erase_le_weightedTotalDegree_lastIdx hn hd')) ▸
      isWeightedHomogeneous_row_univResultant_self hn hd' (lastIdx hn)
  let σ : Equiv.Perm (Fin n) := Equiv.swap i (lastIdx hn)
  have hperm := hlast (fun k ↦ hd (σ k))
  rw [← rename_univResultant_perm hn hd σ]
  have hprod_eq : (∏ j ∈ Finset.univ.erase (lastIdx hn), d (σ j)) =
      ∏ j ∈ Finset.univ.erase i, d j :=
    Finset.prod_bij (fun j _ ↦ σ j)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1
        (by simpa [σ] using congrArg σ.symm h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun k hk ↦ ⟨σ.symm k, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1
        (by simpa [σ] using congrArg σ h), Finset.mem_univ _⟩, by simp⟩)
      (fun _ _ ↦ rfl)
  rw [← hprod_eq]; intro s hs; rw [coeff_rename_equiv] at hs
  have hw := hperm hs; rw [weight_equivMapDomain] at hw
  have hcomp : resultantRowWeight (lastIdx hn) ∘ (resultantVarPermEquiv (d := d) σ).symm =
      resultantRowWeight i := by
    funext ⟨k, β⟩
    simp only [Function.comp_apply, resultantRowWeight, resultantVarPermEquiv, Equiv.coe_fn_symm_mk]
    have hiff : σ.symm k = lastIdx hn ↔ k = i :=
      ⟨fun h ↦ by simpa [σ] using congrArg σ h, fun h ↦ by subst h; simp [σ]⟩
    simp [hiff]
  rwa [hcomp] at hw

/-- Scaling a single polynomial `F i` by `c : R` scales `multivariateResultant` by
`c ^ (∏ j ∈ Finset.univ.erase i, d j)`. -/
theorem multivariateResultant_smul_single {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {R : Type*} [CommRing R] (F : Fin n → MvPolynomial (Fin n) R)
    (i : Fin n) (c : R) :
    multivariateResultant hn hd (Function.update F i (C c * F i)) =
      c ^ (∏ j ∈ Finset.univ.erase i, d j) * multivariateResultant hn hd F := by
  rw [multivariateResultant_def, multivariateResultant_def]
  let P_R := MvPolynomial.map (Int.castRingHom R) (univResultant hn hd)
  change evalResultantCoeffs (d := d) _ P_R = _ * evalResultantCoeffs (d := d) _ P_R
  have hP_hom : P_R.IsWeightedHomogeneous (resultantRowWeight i)
      (∏ j ∈ Finset.univ.erase i, d j) := fun s hs ↦ by
    rw [coeff_map] at hs
    exact isWeightedHomogeneous_row_univResultant hn hd i (fun h0 ↦ hs (by rw [h0, map_zero]))
  rw [P_R.as_sum, map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_w := hP_hom (mem_support_iff.mp hs)
  rw [evalResultantCoeffs_def, evalResultantCoeffs_def, aeval_monomial, aeval_monomial,
    Finsupp.prod, Finsupp.prod]
  have hfactor : ∀ v ∈ s.support,
      ((Function.update F i (C c * F i) v.1).coeff v.2.val) ^ s v =
        c ^ (s v * resultantRowWeight i v) * ((F v.1).coeff v.2.val) ^ s v := fun ⟨k, β⟩ _ ↦ by
    by_cases hk : k = i
    · subst hk; simp [Function.update_self, coeff_C_mul, mul_pow]
    · simp [resultantRowWeight, hk]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    show (∑ v ∈ s.support, s v * resultantRowWeight i v) = ∏ j ∈ Finset.univ.erase i, d j by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hs_w]
  ring

/-- **Multihomogeneity of `multivariateResultant`**: scaling each form `F i` by `c i : R`
multiplies `multivariateResultant hn hd F` by
`∏ i : Fin n, c i ^ (∏ j ∈ Finset.univ.erase i, d j)`. -/
theorem multivariateResultant_smul {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommRing R] (c : Fin n → R) (F : Fin n → MvPolynomial (Fin n) R) :
    multivariateResultant hn hd (fun i ↦ C (c i) * F i) =
      (∏ i : Fin n, c i ^ (∏ j ∈ Finset.univ.erase i, d j)) * multivariateResultant hn hd F := by
  have haux : ∀ s : Finset (Fin n),
      multivariateResultant hn hd (fun i ↦ if i ∈ s then C (c i) * F i else F i) =
        (∏ i ∈ s, c i ^ (∏ j ∈ Finset.univ.erase i, d j)) * multivariateResultant hn hd F := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have hupd : (fun i ↦ if i ∈ insert a t then C (c i) * F i else F i) =
          Function.update (fun i ↦ if i ∈ t then C (c i) * F i else F i) a
            (C (c a) * (if a ∈ t then C (c a) * F a else F a)) := funext fun i ↦ by
        by_cases hia : i = a
        · subst hia; simp [ha]
        · simp [hia]
      rw [hupd, multivariateResultant_smul_single, ih, Finset.prod_insert ha, mul_assoc]
  simpa using haux Finset.univ

/-- If any form `F i` vanishes identically, then `multivariateResultant hn hd F = 0`. -/
theorem multivariateResultant_eq_zero_of_eq_zero {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {R : Type*} [CommRing R] {F : Fin n → MvPolynomial (Fin n) R}
    {i : Fin n} (hi : F i = 0) : multivariateResultant hn hd F = 0 := by
  have hpos : ∏ j ∈ Finset.univ.erase i, d j ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ Nat.pos_of_ne_zero (by have := hd j; omega)).ne'
  have hupd : Function.update F i (C (0 : R) * F i) = F := funext fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp [hi]
    · simp [hk]
  rw [← hupd, multivariateResultant_smul_single, zero_pow hpos, zero_mul]

/-- **Diagonal resultant formula**: for any commutative ring `R` and scalars `c : Fin n → R`,
`multivariateResultant hn hd (fun i ↦ C (c i) * X i ^ d i) = ∏ i, c i ^ (∏ j ≠ i, d j)`. -/
theorem multivariateResultant_diagonal {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommRing R] (c : Fin n → R) :
    multivariateResultant hn hd (fun i : Fin n ↦ C (c i) * (X i : MvPolynomial (Fin n) R) ^ d i) =
      ∏ i : Fin n, c i ^ (∏ j ∈ Finset.univ.erase i, d j) := by
  rw [multivariateResultant_smul hn hd c (fun i ↦ X i ^ d i), multivariateResultant_X_pow, mul_one]

/-- Uniform-degree diagonal resultant formula: when every degree equals `d₀ ≥ 1`,
`multivariateResultant` of `i ↦ C (c i) * X i ^ d₀` equals `∏ i, c i ^ (d₀ ^ (n - 1))`. -/
theorem multivariateResultant_diagonal_const {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    {R : Type*} [CommRing R] (c : Fin n → R) :
    multivariateResultant hn (d := fun _ ↦ d₀) (fun _ ↦ hd₀)
        (fun i : Fin n ↦ C (c i) * (X i : MvPolynomial (Fin n) R) ^ d₀) =
      ∏ i : Fin n, c i ^ (d₀ ^ (n - 1)) := by
  rw [multivariateResultant_diagonal]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

end PartialDegreeAndDiagonal

/-! ### 3. Projective surjectivity and Macaulay–Jouanolou composition formula -/

section CompositionLaw

/-- Substituting homogeneous polynomials `G j` of common degree `d₂` into a homogeneous polynomial
`f` of degree `d₁` produces a homogeneous polynomial of degree `d₁ * d₂`. -/
theorem isHomogeneous_aeval_of_isHomogeneous {n d₁ d₂ : ℕ} {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous d₁)
    {G : Fin n → MvPolynomial (Fin n) R} (hG : ∀ j, (G j).IsHomogeneous d₂) :
    (aeval G f).IsHomogeneous (d₁ * d₂) :=
  mul_comm d₂ d₁ ▸ hf.aeval G hG

/-- **Projective surjectivity of non-degenerate homogeneous maps**: over any algebraically closed
field `K`, if `G : Fin n → MvPolynomial (Fin n) K` consists of homogeneous forms of degree `d₂ ≥ 1`
with `multivariateResultant hn (fun _ ↦ hd₂) G ≠ 0`, then for every nonzero `y : Fin n → K`, there
exists a nonzero `x : Fin n → K` such that `∀ i, eval x (G i) = y i`. -/
theorem exists_eval_eq_of_multivariateResultant_ne_zero {n d₂ : ℕ} (hn : 1 ≤ n) (hd₂ : 1 ≤ d₂)
    {K : Type*} [Field K] [IsAlgClosed K] {G : Fin n → MvPolynomial (Fin n) K}
    (hG : ∀ i, (G i).IsHomogeneous d₂)
    (hG_res : multivariateResultant hn (d := fun _ ↦ d₂) (fun _ ↦ hd₂) G ≠ 0)
    {y : Fin n → K} (hy_ne : y ≠ 0) :
    ∃ x : Fin n → K, x ≠ 0 ∧ ∀ i : Fin n, eval x (G i) = y i := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, y i₀ ≠ 0 := by by_contra! hall; exact hy_ne (funext hall)
  let d' : Fin n → ℕ := fun i ↦ if i = i₀ then 1 else d₂
  have hd' : ∀ i : Fin n, 1 ≤ d' i := fun i ↦ by dsimp only [d']; split_ifs; exacts [le_rfl, hd₂]
  let H : Fin n → MvPolynomial (Fin n) K := fun i ↦
    if i = i₀ then 0 else C (y i₀) * G i - C (y i) * G i₀
  have hH_hom : ∀ i : Fin n, (H i).IsHomogeneous (d' i) := fun i ↦ by
    dsimp only [H, d']; split_ifs
    · exact isHomogeneous_zero _ _ _
    · exact ((hG i).C_mul _).sub ((hG i₀).C_mul _)
  obtain ⟨z, hz_ne, hz_root⟩ := (multivariateResultant_eq_zero_iff hn hd' hH_hom).mp
    (multivariateResultant_eq_zero_of_eq_zero hn hd' (i := i₀) (by simp [H]))
  have hGz_ne : eval z (G i₀) ≠ 0 := fun h0 ↦ hG_res (by
    refine (multivariateResultant_eq_zero_iff hn (fun _ ↦ hd₂) hG).mpr ⟨z, hz_ne, fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · exact hi ▸ h0
    · have hHi := hz_root i
      simp only [H, hi, ↓reduceIte, map_sub, map_mul, eval_C, h0, mul_zero, sub_zero] at hHi
      exact (mul_eq_zero.mp hHi).resolve_left hi₀)
  have hd₂_pos : 0 < d₂ := by omega
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (y i₀ * (eval z (G i₀))⁻¹) hd₂_pos
  have hμ_ne : μ ≠ 0 := fun h0 ↦ mul_ne_zero hi₀ (inv_ne_zero hGz_ne)
    (by rw [← hμ, h0, zero_pow hd₂_pos.ne'])
  refine ⟨μ • z, fun h0 ↦ hz_ne (funext fun k ↦ (mul_eq_zero.mp (by
    simpa using congrFun h0 k)).resolve_left hμ_ne), fun i ↦ ?_⟩
  rw [eval_smul_of_isHomogeneous (hG i), hμ]
  by_cases hi : i = i₀
  · subst hi; rw [mul_assoc, inv_mul_cancel₀ hGz_ne, mul_one]
  · have hHi := hz_root i
    simp only [H, hi, ↓reduceIte, map_sub, map_mul, eval_C, sub_eq_zero] at hHi
    calc y i₀ * (eval z (G i₀))⁻¹ * eval z (G i)
        = (eval z (G i₀))⁻¹ * (y i₀ * eval z (G i)) := by ring
      _ = (eval z (G i₀))⁻¹ * (y i * eval z (G i₀)) := by rw [hHi]
      _ = y i := by rw [mul_left_comm, inv_mul_cancel₀ hGz_ne, mul_one]

private lemma irreducible_rename_inl {σ₁ σ₂ K : Type*} [Field K] {p : MvPolynomial σ₁ K}
    (hp : Irreducible p) : Irreducible (rename (Sum.inl : σ₁ → σ₁ ⊕ σ₂) p) := by
  let e2 : MvPolynomial (σ₁ ⊕ σ₂) K ≃ₐ[K] MvPolynomial σ₂ (MvPolynomial σ₁ K) :=
    (renameEquiv K (Equiv.sumComm σ₁ σ₂)).trans (sumAlgEquiv K σ₂ σ₁)
  have he2_inl : ∀ q : MvPolynomial σ₁ K, e2 (rename Sum.inl q) = C q := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c => simp [e2, sumAlgEquiv_C_inl]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | mul_X x v hx => rw [map_mul, map_mul, map_mul, hx, rename_X]; simp [e2, sumAlgEquiv_X_inr]
  refine ⟨fun hu ↦ ?_, fun f g hfg ↦ ?_⟩
  · obtain ⟨c, hc, hpc⟩ := isUnit_mvPoly_iff_exists_C.mp hu
    exact hp.not_isUnit (isUnit_mvPoly_iff_exists_C.mpr ⟨c, hc,
      rename_injective Sum.inl Sum.inl_injective (by rw [hpc, rename_C])⟩)
  · have hfg_ne : rename (Sum.inl : σ₁ → σ₁ ⊕ σ₂) p ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).mpr hp.ne_zero
    have hf_ne : f ≠ 0 := left_ne_zero_of_mul (hfg.symm ▸ hfg_ne)
    have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hfg.symm ▸ hfg_ne)
    have htd0 : (e2 f).totalDegree + (e2 g).totalDegree = 0 := by
      rw [← totalDegree_mul_of_isDomain ((map_ne_zero_iff _ e2.injective).mpr hf_ne)
        ((map_ne_zero_iff _ e2.injective).mpr hg_ne), ← map_mul, ← hfg, he2_inl, totalDegree_C]
    have hlift : ∀ h : MvPolynomial (σ₁ ⊕ σ₂) K, (e2 h).totalDegree = 0 →
        ∃ q : MvPolynomial σ₁ K, h = rename Sum.inl q := fun h hh ↦
      ⟨(e2 h).coeff 0, e2.injective (by rw [he2_inl, ← totalDegree_eq_zero_iff_eq_C.mp hh])⟩
    obtain ⟨f₀, rfl⟩ := hlift f (by omega); obtain ⟨g₀, rfl⟩ := hlift g (by omega)
    have hpab : p = f₀ * g₀ := rename_injective Sum.inl Sum.inl_injective (by rw [map_mul, hfg])
    rcases hp.isUnit_or_isUnit hpab with huf | hug
    · exact Or.inl (huf.map (rename Sum.inl).toRingHom)
    · exact Or.inr (hug.map (rename Sum.inl).toRingHom)

private lemma exists_unit_mul_pow_mul_pow_of_dvd_pow {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {p₁ p₂ f : A} (hp₁ : Irreducible p₁) (hp₂ : Irreducible p₂)
    (hf_ne : f ≠ 0) :
    ∀ {N : ℕ}, f ∣ (p₁ * p₂) ^ N → ∃ (a b : ℕ) (u : Aˣ), f = ↑u * p₁ ^ a * p₂ ^ b := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hf_ne
  | unit u hu => intro N _; obtain ⟨u', rfl⟩ := hu; exact ⟨0, 0, u', by simp⟩
  | mul g q hg_ne hq_irred ih =>
    intro N hdvd
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irred
    have hq_dvd_prod : q ∣ p₁ * p₂ := hq_prime.dvd_of_dvd_pow ((dvd_mul_right q g).trans hdvd)
    obtain ⟨a, b, u, hg_eq⟩ := ih hg_ne ((dvd_mul_left g q).trans hdvd)
    rcases hq_prime.dvd_or_dvd hq_dvd_prod with hq1 | hq2
    · obtain ⟨v, hv⟩ := associated_of_dvd_dvd (hq_irred.dvd_symm hp₁ hq1) hq1
      refine ⟨a + 1, b, u * v, ?_⟩; rw [hg_eq, ← hv, pow_succ]; push_cast; ring
    · obtain ⟨v, hv⟩ := associated_of_dvd_dvd (hq_irred.dvd_symm hp₂ hq2) hq2
      refine ⟨a, b + 1, u * v, ?_⟩; rw [hg_eq, ← hv, pow_succ]; push_cast; ring

private noncomputable def univCompPoly {n d₁ d₂ : ℕ} (hn : 1 ≤ n) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    MvPolynomial (ResultantVar n (fun _ ↦ d₁) ⊕ ResultantVar n (fun _ ↦ d₂)) ℤ :=
  let V₁ := ResultantVar n (fun _ ↦ d₁); let V₂ := ResultantVar n (fun _ ↦ d₂)
  let F_u : Fin n → MvPolynomial (Fin n) (MvPolynomial (V₁ ⊕ V₂) ℤ) :=
    fun i ↦ MvPolynomial.map (rename (Sum.inl : V₁ → V₁ ⊕ V₂)).toRingHom
      (univHomogPoly n (fun _ ↦ d₁) ℤ i)
  let G_u : Fin n → MvPolynomial (Fin n) (MvPolynomial (V₁ ⊕ V₂) ℤ) :=
    fun j ↦ MvPolynomial.map (rename (Sum.inr : V₂ → V₁ ⊕ V₂)).toRingHom
      (univHomogPoly n (fun _ ↦ d₂) ℤ j)
  multivariateResultant hn (d := fun _ ↦ d₁ * d₂) (fun _ ↦ Nat.mul_le_mul hd₁ hd₂)
    (fun i ↦ aeval G_u (F_u i))

private lemma eval_univComp_spec {n d₁ d₂ : ℕ} (hn : 1 ≤ n) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {S : Type*} [CommRing S] (F' G' : Fin n → MvPolynomial (Fin n) S)
    (hF' : ∀ i, (F' i).IsHomogeneous d₁) (hG' : ∀ i, (G' i).IsHomogeneous d₂) :
    let V₁ := ResultantVar n (fun _ ↦ d₁); let V₂ := ResultantVar n (fun _ ↦ d₂)
    let evZ : MvPolynomial (V₁ ⊕ V₂) ℤ →+* S := eval₂Hom (Int.castRingHom S)
      (Sum.elim (fun v : V₁ ↦ (F' v.1).coeff v.2.val) (fun v : V₂ ↦ (G' v.1).coeff v.2.val))
    evZ (univCompPoly hn hd₁ hd₂) = multivariateResultant hn (d := fun _ ↦ d₁ * d₂)
        (fun _ ↦ Nat.mul_le_mul hd₁ hd₂) (fun i ↦ aeval G' (F' i)) ∧
    evZ (rename Sum.inl (univResultant hn (d := fun _ ↦ d₁) (fun _ ↦ hd₁))) =
        multivariateResultant hn (d := fun _ ↦ d₁) (fun _ ↦ hd₁) F' ∧
    evZ (rename Sum.inr (univResultant hn (d := fun _ ↦ d₂) (fun _ ↦ hd₂))) =
        multivariateResultant hn (d := fun _ ↦ d₂) (fun _ ↦ hd₂) G' := by
  let V₁ := ResultantVar n (fun _ ↦ d₁); let V₂ := ResultantVar n (fun _ ↦ d₂)
  let F_univ : Fin n → MvPolynomial (Fin n) (MvPolynomial (V₁ ⊕ V₂) ℤ) :=
    fun i ↦ MvPolynomial.map (rename Sum.inl).toRingHom (univHomogPoly n (fun _ ↦ d₁) ℤ i)
  let G_univ : Fin n → MvPolynomial (Fin n) (MvPolynomial (V₁ ⊕ V₂) ℤ) :=
    fun i ↦ MvPolynomial.map (rename Sum.inr).toRingHom (univHomogPoly n (fun _ ↦ d₂) ℤ i)
  let evZ : MvPolynomial (V₁ ⊕ V₂) ℤ →+* S := eval₂Hom (Int.castRingHom S)
    (Sum.elim (fun v : V₁ ↦ (F' v.1).coeff v.2.val) (fun v : V₂ ↦ (G' v.1).coeff v.2.val))
  have hcomp1 : evZ.comp (rename Sum.inl).toRingHom =
      (evalResultantCoeffs (d := fun _ ↦ d₁) F').toRingHom.comp
        (MvPolynomial.map (Int.castRingHom S)) := by
    apply MvPolynomial.ringHom_ext <;> intro _ <;> simp [evZ]
  have hcomp2 : evZ.comp (rename Sum.inr).toRingHom =
      (evalResultantCoeffs (d := fun _ ↦ d₂) G').toRingHom.comp
        (MvPolynomial.map (Int.castRingHom S)) := by
    apply MvPolynomial.ringHom_ext <;> intro _ <;> simp [evZ]
  have hF'eq : ∀ i : Fin n, MvPolynomial.map evZ (F_univ i) = F' i := fun i ↦ by
    dsimp only [F_univ]; rw [MvPolynomial.map_map, hcomp1]
    exact map_evalResultantCoeffs_intCast_univHomogPoly hF' i
  have hG'eq : ∀ i : Fin n, MvPolynomial.map evZ (G_univ i) = G' i := fun i ↦ by
    dsimp only [G_univ]; rw [MvPolynomial.map_map, hcomp2]
    exact map_evalResultantCoeffs_intCast_univHomogPoly hG' i
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [univCompPoly]; rw [map_multivariateResultant]; congr 1; funext i
    change MvPolynomial.map evZ (aeval G_univ (F_univ i)) = aeval G' (F' i)
    rw [← hF'eq i]
    let lhs := (MvPolynomial.map evZ).comp (aeval (R := MvPolynomial (V₁ ⊕ V₂) ℤ) G_univ).toRingHom
    let rhs := (aeval (R := S) G').toRingHom.comp (MvPolynomial.map evZ)
    suffices lhs = rhs from RingHom.congr_fun this (F_univ i)
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lhs, rhs]
    · intro j; simp [lhs, rhs, hG'eq j]
  · rw [multivariateResultant_def]; exact RingHom.congr_fun hcomp1 _
  · rw [multivariateResultant_def]; exact RingHom.congr_fun hcomp2 _

private lemma eval_univComp_K {n d₁ d₂ : ℕ} (hn : 1 ≤ n) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {S : Type*} [CommRing S] [Algebra (AlgebraicClosure ℚ) S]
    (F' G' : Fin n → MvPolynomial (Fin n) S)
    (hF' : ∀ i, (F' i).IsHomogeneous d₁) (hG' : ∀ i, (G' i).IsHomogeneous d₂) :
    let K := AlgebraicClosure ℚ
    let V₁ := ResultantVar n (fun _ ↦ d₁); let V₂ := ResultantVar n (fun _ ↦ d₂)
    let ev : MvPolynomial (V₁ ⊕ V₂) K →ₐ[K] S :=
      aeval (Sum.elim (fun v : V₁ ↦ (F' v.1).coeff v.2.val) (fun v : V₂ ↦ (G' v.1).coeff v.2.val))
    ev (MvPolynomial.map (Int.castRingHom K) (univCompPoly hn hd₁ hd₂)) =
        multivariateResultant hn (d := fun _ ↦ d₁ * d₂) (fun _ ↦ Nat.mul_le_mul hd₁ hd₂)
          (fun i ↦ aeval G' (F' i)) ∧
    ev (MvPolynomial.map (Int.castRingHom K)
        (rename Sum.inl (univResultant hn (d := fun _ ↦ d₁) (fun _ ↦ hd₁)))) =
        multivariateResultant hn (d := fun _ ↦ d₁) (fun _ ↦ hd₁) F' ∧
    ev (MvPolynomial.map (Int.castRingHom K)
        (rename Sum.inr (univResultant hn (d := fun _ ↦ d₂) (fun _ ↦ hd₂)))) =
        multivariateResultant hn (d := fun _ ↦ d₂) (fun _ ↦ hd₂) G' := by
  let K := AlgebraicClosure ℚ
  let V₁ := ResultantVar n (fun _ ↦ d₁); let V₂ := ResultantVar n (fun _ ↦ d₂)
  let ev : MvPolynomial (V₁ ⊕ V₂) K →ₐ[K] S :=
    aeval (Sum.elim (fun v : V₁ ↦ (F' v.1).coeff v.2.val) (fun v : V₂ ↦ (G' v.1).coeff v.2.val))
  have hcomp : ev.toRingHom.comp (MvPolynomial.map (Int.castRingHom K)) =
      eval₂Hom (Int.castRingHom S) (Sum.elim (fun v : V₁ ↦ (F' v.1).coeff v.2.val)
        (fun v : V₂ ↦ (G' v.1).coeff v.2.val)) := by
    apply MvPolynomial.ringHom_ext <;> intro _ <;> simp [ev]
  obtain ⟨h1, h2, h3⟩ := eval_univComp_spec hn hd₁ hd₂ F' G' hF' hG'
  exact ⟨(RingHom.congr_fun hcomp _).trans h1, (RingHom.congr_fun hcomp _).trans h2,
    (RingHom.congr_fun hcomp _).trans h3⟩

/-- **Macaulay–Jouanolou Composition Formula**: for any commutative ring `R`, `1 ≤ n`, `1 ≤ d₁`,
`1 ≤ d₂`, and homogeneous tuples `F` (of degree `d₁`) and `G` (of degree `d₂`) in
`MvPolynomial (Fin n) R`, `multivariateResultant` of `i ↦ aeval G (F i)` equals
`(multivariateResultant F) ^ (d₂ ^ (n - 1)) * (multivariateResultant G) ^ (d₁ ^ n)`. -/
theorem multivariateResultant_comp {n d₁ d₂ : ℕ} (hn : 1 ≤ n) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {R : Type*} [CommRing R] {F G : Fin n → MvPolynomial (Fin n) R}
    (hF : ∀ i, (F i).IsHomogeneous d₁) (hG : ∀ i, (G i).IsHomogeneous d₂) :
    multivariateResultant hn (d := fun _ ↦ d₁ * d₂) (fun _ ↦ Nat.mul_le_mul hd₁ hd₂)
        (fun i ↦ aeval G (F i)) =
      (multivariateResultant hn (d := fun _ ↦ d₁) (fun _ ↦ hd₁) F) ^ (d₂ ^ (n - 1)) *
        (multivariateResultant hn (d := fun _ ↦ d₂) (fun _ ↦ hd₂) G) ^ (d₁ ^ n) := by
  let V₁ := ResultantVar n (fun _ ↦ d₁); let V₂ := ResultantVar n (fun _ ↦ d₂); let V := V₁ ⊕ V₂
  let Φ_Z : MvPolynomial V ℤ := univCompPoly hn hd₁ hd₂
  let P₁_Z : MvPolynomial V ℤ := rename Sum.inl (univResultant hn (d := fun _ ↦ d₁) (fun _ ↦ hd₁))
  let P₂_Z : MvPolynomial V ℤ := rename Sum.inr (univResultant hn (d := fun _ ↦ d₂) (fun _ ↦ hd₂))
  suffices huniv : Φ_Z = P₁_Z ^ (d₂ ^ (n - 1)) * P₂_Z ^ (d₁ ^ n) by
    obtain ⟨hΦ, h1, h2⟩ := eval_univComp_spec hn hd₁ hd₂ F G hF hG
    have h := congrArg (eval₂Hom (Int.castRingHom R)
      (Sum.elim (fun v : V₁ ↦ (F v.1).coeff v.2.val) (fun v : V₂ ↦ (G v.1).coeff v.2.val))) huniv
    rwa [map_mul, map_pow, map_pow, hΦ, h1, h2] at h
  let K := AlgebraicClosure ℚ
  apply MvPolynomial.map_injective (Int.castRingHom K) Int.cast_injective
  let Φ_K := MvPolynomial.map (Int.castRingHom K) Φ_Z
  let P₁_K := MvPolynomial.map (Int.castRingHom K) P₁_Z
  let P₂_K := MvPolynomial.map (Int.castRingHom K) P₂_Z
  rw [map_mul, map_pow, map_pow]; change Φ_K = P₁_K ^ (d₂ ^ (n - 1)) * P₂_K ^ (d₁ ^ n)
  have hP₁_irred : Irreducible P₁_K := by
    dsimp only [P₁_K, P₁_Z]; rw [map_rename]
    exact irreducible_rename_inl (irreducible_map_univResultant hn (fun _ ↦ hd₁) K)
  have hP₂_irred : Irreducible P₂_K := by
    dsimp only [P₂_K, P₂_Z]; rw [map_rename]
    have hcomm : (rename Sum.inr : MvPolynomial V₂ K →ₐ[K] MvPolynomial V K) =
        (renameEquiv K (Equiv.sumComm V₂ V₁)).toAlgHom.comp (rename Sum.inl) := by
      apply MvPolynomial.algHom_ext; intro v; simp
    rw [hcomm, AlgHom.comp_apply]
    exact irreducible_of_ringEquiv (renameEquiv K (Equiv.sumComm V₂ V₁)).toRingEquiv
      (irreducible_rename_inl (irreducible_map_univResultant hn (fun _ ↦ hd₂) K))
  have hΦ_ne : Φ_K ≠ 0 := fun h0 ↦ by
    obtain ⟨hΦ1, _, _⟩ := eval_univComp_K hn hd₁ hd₂ (S := K) (fun i ↦ X i ^ d₁) (fun i ↦ X i ^ d₂)
      (fun i ↦ isHomogeneous_X_pow i d₁) (fun i ↦ isHomogeneous_X_pow i d₂)
    change aeval _ Φ_K = _ at hΦ1
    rw [h0, map_zero, show (fun i ↦ aeval (fun j : Fin n ↦ (X j : MvPolynomial (Fin n) K) ^ d₂)
      ((X i : MvPolynomial (Fin n) K) ^ d₁)) = fun i ↦ X i ^ (d₁ * d₂) from
        funext fun _ ↦ by simp [← pow_mul, mul_comm], multivariateResultant_X_pow] at hΦ1
    exact zero_ne_one hΦ1
  have hprod_rad : P₁_K * P₂_K ∈ (Ideal.span {Φ_K}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]; intro u hu
    have hu0 : aeval u Φ_K = 0 :=
      (mem_zeroLocus_iff.mp hu) Φ_K (Ideal.subset_span (Set.mem_singleton _))
    let F_u : Fin n → MvPolynomial (Fin n) K :=
      fun i ↦ MvPolynomial.map (eval (u ∘ Sum.inl)) (univHomogPoly n (fun _ ↦ d₁) K i)
    let G_u : Fin n → MvPolynomial (Fin n) K :=
      fun i ↦ MvPolynomial.map (eval (u ∘ Sum.inr)) (univHomogPoly n (fun _ ↦ d₂) K i)
    have hFu_hom : ∀ i, (F_u i).IsHomogeneous d₁ :=
      fun i ↦ (isHomogeneous_univHomogPoly n (fun _ ↦ d₁) K i).map _
    have hGu_hom : ∀ i, (G_u i).IsHomogeneous d₂ :=
      fun i ↦ (isHomogeneous_univHomogPoly n (fun _ ↦ d₂) K i).map _
    have hcoeff_u : Sum.elim (fun v : V₁ ↦ (F_u v.1).coeff v.2.val)
        (fun v : V₂ ↦ (G_u v.1).coeff v.2.val) = u := by
      funext v; rcases v with ⟨i, β⟩ | ⟨i, β⟩
      · dsimp only [Sum.elim_inl, F_u]; rw [coeff_map, coeff_univHomogPoly, dite_eq_left β.property,
          eval_X, Function.comp_apply]
      · dsimp only [Sum.elim_inr, G_u]; rw [coeff_map, coeff_univHomogPoly, dite_eq_left β.property,
          eval_X, Function.comp_apply]
    obtain ⟨hΦu, hP₁u, hP₂u⟩ := eval_univComp_K hn hd₁ hd₂ (S := K) F_u G_u hFu_hom hGu_hom
    change aeval _ Φ_K = _ at hΦu; change aeval _ P₁_K = _ at hP₁u; change aeval _ P₂_K = _ at hP₂u
    rw [hcoeff_u] at hΦu hP₁u hP₂u; rw [hΦu] at hu0
    obtain ⟨x, hx_ne, hx_root⟩ := (multivariateResultant_eq_zero_iff hn
      (fun _ ↦ Nat.mul_le_mul hd₁ hd₂)
      (fun i ↦ mul_comm d₂ d₁ ▸ (hFu_hom i).aeval G_u hGu_hom)).mp hu0
    rw [map_mul, hP₁u, hP₂u, mul_eq_zero]
    by_cases hGx : (fun j ↦ eval x (G_u j)) = 0
    · exact Or.inr ((multivariateResultant_eq_zero_iff hn (fun _ ↦ hd₂) hGu_hom).mpr
        ⟨x, hx_ne, fun j ↦ congrFun hGx j⟩)
    · refine Or.inl ((multivariateResultant_eq_zero_iff hn (fun _ ↦ hd₁) hFu_hom).mpr
        ⟨fun j ↦ eval x (G_u j), hGx, fun i ↦ ?_⟩)
      have h0 := hx_root i
      rw [aeval_def, eval_eval₂] at h0
      rwa [show ((eval x).comp (algebraMap K (MvPolynomial (Fin n) K))) = RingHom.id K from
        RingHom.ext fun _ ↦ by simp] at h0
  obtain ⟨M, hM_dvd⟩ := hprod_rad; rw [Ideal.mem_span_singleton] at hM_dvd
  obtain ⟨a, b, u_unit, hΦ_fac⟩ :=
    exists_unit_mul_pow_mul_pow_of_dvd_pow hP₁_irred hP₂_irred hΦ_ne hM_dvd
  obtain ⟨c, _, hc_eq⟩ := isUnit_mvPoly_iff_exists_C.mp u_unit.isUnit
  rw [hc_eq] at hΦ_fac
  have hc_one : c = 1 := by
    obtain ⟨hΦ1, hP₁1, hP₂1⟩ := eval_univComp_K hn hd₁ hd₂ (S := K) (fun i ↦ X i ^ d₁)
      (fun i ↦ X i ^ d₂) (fun i ↦ isHomogeneous_X_pow i d₁) (fun i ↦ isHomogeneous_X_pow i d₂)
    change aeval _ Φ_K = _ at hΦ1; change aeval _ P₁_K = _ at hP₁1; change aeval _ P₂_K = _ at hP₂1
    have h1 := congrArg (aeval (Sum.elim
      (fun v : V₁ ↦ ((X v.1 : MvPolynomial (Fin n) K) ^ d₁).coeff v.2.val)
      (fun v : V₂ ↦ ((X v.1 : MvPolynomial (Fin n) K) ^ d₂).coeff v.2.val))) hΦ_fac
    simp only [map_mul, map_pow, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [hΦ1, hP₁1, hP₂1, show (fun i ↦ aeval (fun j : Fin n ↦ (X j : MvPolynomial (Fin n) K) ^ d₂)
      ((X i : MvPolynomial (Fin n) K) ^ d₁)) = fun i ↦ X i ^ (d₁ * d₂) from
        funext fun _ ↦ by simp [← pow_mul, mul_comm],
      multivariateResultant_X_pow, multivariateResultant_X_pow, multivariateResultant_X_pow,
      one_pow, one_pow, mul_one, mul_one] at h1
    exact h1.symm
  have ha_eq : a = d₂ ^ (n - 1) := by
    let F_T : Fin n → MvPolynomial (Fin n) (Polynomial K) := fun i ↦ C Polynomial.X * X i ^ d₁
    let G_1 : Fin n → MvPolynomial (Fin n) (Polynomial K) := fun i ↦ X i ^ d₂
    obtain ⟨hΦT, hP₁T, hP₂T⟩ := eval_univComp_K hn hd₁ hd₂ (S := Polynomial K) F_T G_1
      (fun i ↦ (isHomogeneous_X_pow i d₁).C_mul _) (fun i ↦ isHomogeneous_X_pow i d₂)
    change aeval _ Φ_K = _ at hΦT; change aeval _ P₁_K = _ at hP₁T; change aeval _ P₂_K = _ at hP₂T
    have h1 := congrArg (aeval (R := K) (S₁ := Polynomial K) (Sum.elim
      (fun v : V₁ ↦ (F_T v.1).coeff v.2.val) (fun v : V₂ ↦ (G_1 v.1).coeff v.2.val))) hΦ_fac
    simp only [map_mul, map_pow, hc_one, map_one, one_mul] at h1
    rw [hΦT, hP₁T, hP₂T, show (fun i ↦ aeval G_1 (F_T i)) = fun i ↦ C Polynomial.X * X i ^ (d₁ * d₂)
      from funext fun _ ↦ by simp [F_T, G_1, ← pow_mul, mul_comm],
      multivariateResultant_diagonal_const, multivariateResultant_diagonal_const,
      multivariateResultant_X_pow, one_pow, mul_one, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_mul] at h1
    have hdeg := congrArg Polynomial.natDegree h1; simp only [Polynomial.natDegree_X_pow] at hdeg
    exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      (pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hd₁) _)) (by
      calc (n * d₁ ^ (n - 1)) * d₂ ^ (n - 1) = (d₁ * d₂) ^ (n - 1) * n := by rw [mul_pow]; ring
        _ = d₁ ^ (n - 1) * (n * a) := hdeg
        _ = (n * d₁ ^ (n - 1)) * a := by ring)).symm
  have hb_eq : b = d₁ ^ n := by
    let F_1 : Fin n → MvPolynomial (Fin n) (Polynomial K) := fun i ↦ X i ^ d₁
    let G_T : Fin n → MvPolynomial (Fin n) (Polynomial K) := fun i ↦ C Polynomial.X * X i ^ d₂
    obtain ⟨hΦT, hP₁T, hP₂T⟩ := eval_univComp_K hn hd₁ hd₂ (S := Polynomial K) F_1 G_T
      (fun i ↦ isHomogeneous_X_pow i d₁) (fun i ↦ (isHomogeneous_X_pow i d₂).C_mul _)
    change aeval _ Φ_K = _ at hΦT; change aeval _ P₁_K = _ at hP₁T; change aeval _ P₂_K = _ at hP₂T
    have h1 := congrArg (aeval (R := K) (S₁ := Polynomial K) (Sum.elim
      (fun v : V₁ ↦ (F_1 v.1).coeff v.2.val) (fun v : V₂ ↦ (G_T v.1).coeff v.2.val))) hΦ_fac
    simp only [map_mul, map_pow, hc_one, map_one, one_mul] at h1
    rw [hΦT, hP₁T, hP₂T, show (fun i ↦ aeval G_T (F_1 i)) =
      fun i ↦ C (Polynomial.X ^ d₁) * X i ^ (d₁ * d₂) from
        funext fun _ ↦ by simp [F_1, G_T, mul_pow, ← pow_mul, mul_comm],
      multivariateResultant_diagonal_const, multivariateResultant_diagonal_const,
      multivariateResultant_X_pow, one_pow, one_mul, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h1
    have hdeg := congrArg Polynomial.natDegree h1; simp only [Polynomial.natDegree_X_pow] at hdeg
    have hd1_split : d₁ ^ n = d₁ * d₁ ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    exact (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      (pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hd₂) _)) (by
      calc (n * d₂ ^ (n - 1)) * d₁ ^ n = d₁ * ((d₁ * d₂) ^ (n - 1) * n) := by
            rw [hd1_split, mul_pow]; ring
        _ = d₂ ^ (n - 1) * (n * b) := hdeg
        _ = (n * d₂ ^ (n - 1)) * b := by ring)).symm
  rw [hΦ_fac, hc_one, ha_eq, hb_eq, map_one, one_mul]

end CompositionLaw

/-! ### 4. Concrete binary quadratic and composition witnesses -/

section ResultantWitnesses

private lemma univResultant_quadric_fin_two_eq_det :
    univResultant (n := 2) (by decide) (d := fun _ ↦ 2) (fun _ ↦ by decide) =
      (macaulayMatrix (d := fun _ ↦ 2) (fun _ ↦ by decide)
        (univHomogPoly 2 (fun _ ↦ 2) ℤ)).det := by
  let hd2 : ∀ _ : Fin 2, 1 ≤ (2 : ℕ) := fun _ ↦ by decide
  let d2 : Fin 2 → ℕ := fun _ ↦ 2
  let R₂ := univResultant (n := 2) (by decide) hd2
  let M₂ := (macaulayMatrix (d := d2) hd2 (univHomogPoly 2 d2 ℤ)).det
  obtain ⟨Q, hQ⟩ : R₂ ∣ M₂ := univResultant_dvd_det_macaulayMatrix (by decide) hd2
  have hM_eval1 := evalResultantCoeffs_X_pow_det_macaulayMatrix hd2
  have hM_ne : M₂ ≠ 0 := fun h0 ↦ one_ne_zero
    (by rw [show (macaulayMatrix hd2 (univHomogPoly 2 d2 ℤ)).det = M₂ from rfl, h0, map_zero]
      at hM_eval1; exact hM_eval1.symm)
  have hR₂_ne : R₂ ≠ 0 := left_ne_zero_of_mul (hQ ▸ hM_ne)
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hM_ne)
  have hM_deg : M₂.totalDegree ≤ 4 := by
    have hcard4 : Fintype.card (HomogMonomial 2 (macaulayCritDeg d2)) = 4 := by
      have hD : macaulayCritDeg d2 = 3 := by rw [macaulayCritDeg_def]; decide
      rw [hD]
      let e4 : Fin 4 ≃ HomogMonomial 2 3 :=
        { toFun := fun r ↦ ⟨Finsupp.single 0 (3 - r.val) + Finsupp.single 1 r.val, by
            have := r.isLt; simp only [map_add, Finsupp.degree_single]; omega⟩
          invFun := fun α ↦ ⟨α.val 1, Nat.lt_succ_of_le (α.apply_le 1)⟩
          left_inv := fun r ↦ Fin.ext (by
            simp [add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)])
          right_inv := fun α ↦ by
            have hsum : α.val 0 + α.val 1 = 3 := by simpa [Fin.sum_univ_two] using α.sum_apply
            apply Subtype.ext; ext ⟨k, hk⟩; rcases k with _ | _ | k
            · simp [add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]; omega
            · simp [add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            · omega }
      rw [← Fintype.card_congr e4, Fintype.card_fin]
    have hwt := weightedTotalDegree_det_le (1 : ResultantVar 2 d2 → ℕ)
      (macaulayMatrix hd2 (univHomogPoly 2 d2 ℤ)) (fun _ ↦ 1) fun α γ ↦ by
        rw [macaulayMatrix_apply]; split_ifs
        · rw [coeff_univHomogPoly]; split_ifs
          · simp [weightedTotalDegree, support_X, Finsupp.weight_single]
          · simp [weightedTotalDegree_zero]
        · simp [weightedTotalDegree_zero]
    rw [weightedTotalDegree_one, Finset.sum_const, Finset.card_univ, hcard4] at hwt; exact hwt
  have hR₂_deg : 4 ≤ R₂.totalDegree := by
    obtain ⟨s, hs⟩ := support_nonempty.mpr hR₂_ne
    have hw0 := isWeightedHomogeneous_row_univResultant (n := 2) (by decide) hd2 0
      (mem_support_iff.mp hs)
    have hw1 := isWeightedHomogeneous_row_univResultant (n := 2) (by decide) hd2 1
      (mem_support_iff.mp hs)
    rw [show ∏ j ∈ Finset.univ.erase (0 : Fin 2), d2 j = 2 by decide] at hw0
    rw [show ∏ j ∈ Finset.univ.erase (1 : Fin 2), d2 j = 2 by decide] at hw1
    have hsum : (s.sum fun _ k ↦ k) =
        Finsupp.weight (resultantRowWeight (d := d2) 0) s +
          Finsupp.weight (resultantRowWeight (d := d2) 1) s := by
      simp only [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hv : v.1 = 0 ∨ v.1 = 1 := by omega
      rcases hv with h | h <;> simp [resultantRowWeight, h]
    calc 4 = 2 + 2 := by norm_num
      _ = s.sum fun _ k ↦ k := by rw [hsum, hw0, hw1]
      _ ≤ R₂.totalDegree := le_totalDegree hs
  have hQ_C : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by
    have h := totalDegree_mul_of_isDomain hR₂_ne hQ_ne; rw [← hQ] at h; omega)
  have hev := congrArg (evalResultantCoeffs (d := d2)
    (fun i : Fin 2 ↦ (X i : MvPolynomial (Fin 2) ℤ) ^ 2)) hQ
  rw [hM_eval1, map_mul, evalResultantCoeffs_X_pow_univResultant, one_mul, hQ_C,
    evalResultantCoeffs_def, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hev
  change R₂ = M₂; rw [hQ, hQ_C, ← hev, map_one, mul_one]

/-- For `n = 2` and `d = (2, 2)`, `multivariateResultant` coincides with `(macaulayMatrix hd F).det`
for all binary quadratic forms over any commutative ring `R`. -/
theorem multivariateResultant_quadric_fin_two_eq_det {R : Type*} [CommRing R]
    {F : Fin 2 → MvPolynomial (Fin 2) R} (hF : ∀ i, (F i).IsHomogeneous 2) :
    multivariateResultant (n := 2) (by decide) (d := fun _ ↦ 2) (fun _ ↦ by decide) F =
      (macaulayMatrix (d := fun _ ↦ 2) (fun _ ↦ by decide) F).det := by
  let hd2 : ∀ _ : Fin 2, 1 ≤ (2 : ℕ) := fun _ ↦ by decide
  let d2 : Fin 2 → ℕ := fun _ ↦ 2
  rw [multivariateResultant_def, univResultant_quadric_fin_two_eq_det]
  let ev := (evalResultantCoeffs (d := d2) F).toRingHom.comp (MvPolynomial.map (Int.castRingHom R))
  change ev (macaulayMatrix hd2 (univHomogPoly 2 d2 ℤ)).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_macaulayMatrix,
    funext (map_evalResultantCoeffs_intCast_univHomogPoly hF)]

private lemma quadric_fin_two_res_eq (f1 : MvPolynomial (Fin 2) ℤ) (hf1 : f1.IsHomogeneous 2)
    (g : Polynomial ℤ) (hg_deg : g.natDegree ≤ 2)
    (hg : eval₂ Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X) f1 = g) :
    multivariateResultant (n := 2) (by decide) (d := fun _ ↦ 2) (fun _ ↦ by decide)
      (fun i ↦ if i = 0 then X 0 ^ 2 - X 1 ^ 2 else f1) = g.eval 1 * g.eval (-1) := by
  let F : Fin 2 → MvPolynomial (Fin 2) ℤ := fun i ↦ if i = 0 then X 0 ^ 2 - X 1 ^ 2 else f1
  have hF : ∀ i : Fin 2, (F i).IsHomogeneous 2 := fun i ↦ by
    fin_cases i
    · exact (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).sub
        (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 2)
    · exact hf1
  rw [multivariateResultant_quadric_fin_two_eq_det hF, det_macaulayMatrix_fin_two_eq_resultant _ hF]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hf : eval₂ Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X) (F 0) =
      (1 - Polynomial.X) * (1 + Polynomial.X) := by
    simp only [F, ↓reduceIte, eval₂_sub, eval₂_X_pow, h10]; ring
  have hd1 : (1 - Polynomial.X : Polynomial ℤ).natDegree = 1 := by compute_degree!
  have hd2 : (1 + Polynomial.X : Polynomial ℤ).natDegree = 1 := by compute_degree!
  have hmul := Polynomial.resultant_mul_right g (1 - Polynomial.X) (1 + Polynomial.X) 2 hg_deg
  rw [hd1, hd2] at hmul
  have hr1 : Polynomial.resultant g (1 - Polynomial.X) 2 1 = g.eval 1 := by
    rw [show (1 - Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1)
      by ext; simp, Polynomial.resultant_C_mul_right,
      Polynomial.resultant_X_sub_C_right _ 2 1 hg_deg]; simp
  have hr2 : Polynomial.resultant g (1 + Polynomial.X) 2 1 = g.eval (-1) := by
    rw [show (1 + Polynomial.X : Polynomial ℤ) = Polynomial.X - Polynomial.C (-1) by
      ext; simp [sub_neg_eq_add, add_comm],
      Polynomial.resultant_X_sub_C_right _ 2 (-1) hg_deg]; simp
  rw [hf, show F 1 = f1 from rfl, hg, hmul, hr1, hr2]

private lemma quadric_fin_two_eq_four :
    multivariateResultant (n := 2) (by decide) (d := fun _ ↦ 2) (fun _ ↦ by decide)
      (fun i : Fin 2 ↦ if i = 0 then (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℤ)
        else X 0 ^ 2 + X 1 ^ 2) = 4 := by
  have hf1 : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 2 :=
    (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).add (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 2)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [quadric_fin_two_res_eq _ hf1 (Polynomial.X ^ 2 + 1) (by compute_degree!)
    (by simp only [eval₂_add, eval₂_X_pow, h10, ↓reduceIte, one_pow, add_comm])]
  norm_num

-- Concrete binary quadratic vanishing example over `ℤ`:
-- `multivariateResultant (X 0 ^ 2 - X 1 ^ 2, (X 0 - X 1) * (X 0 - 2 * X 1)) = 0`.
example :
    multivariateResultant (n := 2) (by decide) (d := fun _ ↦ 2) (fun _ ↦ by decide)
      (fun i : Fin 2 ↦ if i = 0 then (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℤ)
        else (X 0 - X 1) * (X 0 - C 2 * X 1)) = 0 := by
  let F : Fin 2 → MvPolynomial (Fin 2) ℤ := fun i ↦
    if i = 0 then X 0 ^ 2 - X 1 ^ 2 else (X 0 - X 1) * (X 0 - C 2 * X 1)
  have hF : ∀ i : Fin 2, (F i).IsHomogeneous 2 := fun i ↦ by
    fin_cases i
    · exact (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).sub
        (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 2)
    · exact ((isHomogeneous_X ℤ (0 : Fin 2)).sub (isHomogeneous_X ℤ (1 : Fin 2))).mul
        ((isHomogeneous_X ℤ (0 : Fin 2)).sub ((isHomogeneous_X ℤ (1 : Fin 2)).C_mul 2))
  let K := AlgebraicClosure ℚ
  apply Int.cast_injective (α := K); rw [Int.cast_zero]
  change (Int.castRingHom K) (multivariateResultant (n := 2) (by decide)
    (d := fun _ ↦ 2) (fun _ ↦ by decide) F) = 0
  rw [map_multivariateResultant]
  refine (multivariateResultant_eq_zero_iff (by decide) (fun _ ↦ by decide)
    (fun i ↦ (hF i).map _)).mpr ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), fun i ↦ ?_⟩
  fin_cases i <;> simp [F]

-- Concrete binary quadratic example over `ℤ`:
-- `multivariateResultant (X 0 ^ 2 - X 1 ^ 2, (X 0 - 2 * X 1) * (X 0 - 3 * X 1)) = 24`.
example :
    multivariateResultant (n := 2) (by decide) (d := fun _ ↦ 2) (fun _ ↦ by decide)
      (fun i : Fin 2 ↦ if i = 0 then (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℤ)
        else (X 0 - C 2 * X 1) * (X 0 - C 3 * X 1)) = 24 := by
  have hf1 : ((X 0 - C 2 * X 1) * (X 0 - C 3 * X 1) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 2 :=
    ((isHomogeneous_X ℤ (0 : Fin 2)).sub ((isHomogeneous_X ℤ (1 : Fin 2)).C_mul 2)).mul
      ((isHomogeneous_X ℤ (0 : Fin 2)).sub ((isHomogeneous_X ℤ (1 : Fin 2)).C_mul 3))
  let g : Polynomial ℤ := (1 - Polynomial.C 2 * Polynomial.X) * (1 - Polynomial.C 3 * Polynomial.X)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [quadric_fin_two_res_eq _ hf1 g (by dsimp only [g]; compute_degree!)
    (by simp only [eval₂_mul, eval₂_sub, eval₂_C, eval₂_X, h10, ↓reduceIte, g])]
  dsimp only [g]; norm_num

-- Concrete `Fin 2`, `(d₁, d₂) = (2, 2)` composition witness over `ℤ`: composing
-- `F = (X 0 ^ 2 - X 1 ^ 2, X 0 ^ 2 + X 1 ^ 2)` with itself gives resultant `4 ^ 2 * 4 ^ 4 = 4096`.
example :
    let F : Fin 2 → MvPolynomial (Fin 2) ℤ :=
      fun i ↦ if i = 0 then X 0 ^ 2 - X 1 ^ 2 else X 0 ^ 2 + X 1 ^ 2
    multivariateResultant (n := 2) (by decide) (d := fun _ ↦ 2 * 2) (fun _ ↦ by decide)
      (fun i ↦ aeval F (F i)) = 4096 := by
  let F : Fin 2 → MvPolynomial (Fin 2) ℤ :=
    fun i ↦ if i = 0 then X 0 ^ 2 - X 1 ^ 2 else X 0 ^ 2 + X 1 ^ 2
  have hF : ∀ i : Fin 2, (F i).IsHomogeneous 2 := fun i ↦ by
    fin_cases i
    · exact (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).sub
        (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 2)
    · exact (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).add
        (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 2)
  change multivariateResultant (n := 2) (by decide) (d := fun _ ↦ 2 * 2) (fun _ ↦ by decide)
    (fun i ↦ aeval F (F i)) = 4096
  rw [multivariateResultant_comp (by decide) (by decide) (by decide) hF hF,
    quadric_fin_two_eq_four]; norm_num

end ResultantWitnesses

end PaperLib.MvPolynomial
