module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import TauCeti.RingTheory.Polynomial.Resultant.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.RatFunc.Basic
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.Algebra.Polynomial.Bivariate.PowerGraphs
import TauCeti.Algebra.Polynomial.Bivariate.SchwartzZippel
import TauCeti.Algebra.Polynomial.Bivariate.Specialization
import TauCeti.Algebra.Polynomial.Bivariate.Vanishing
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.FieldTheory.Perfect
import TauCeti.RingTheory.Polynomial.Localization
import TauCeti.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.RingTheory.Polynomial.Subresultant.GCD

/-!
# Bézout's Plane Curve Intersection Inequality and Weighted Sylvester Resultants

This module establishes the plane-curve intersection foundations over arbitrary fields and field
extensions `L / k`: persistence of bivariate relative primality across `L / k`, weighted Sylvester
resultant degree bounds `deg_X R ≤ m n`, affine and projective Bézout intersection inequalities,
the irreducible projective plane-curve dichotomy (`F ∣ G` or `|V_ℙ(F)(L) ∩ V_ℙ(G)(L)| ≤ d₁ d₂`),
and the `d(d - 1)` singular-point bound for irreducible affine plane curves.

## Main declarations

- `Polynomial.degree_resultant_le_mul`, `Polynomial.natDegree_resultant_le_mul`: weighted Sylvester
  resultant degree bounds.
- `MvPolynomial.isRelPrime_map_iff`, `MvPolynomial.IsRelPrime.map_algebraMap`: field-extension
  invariance of bivariate relative primality.
- `MvPolynomial.IsRelPrime.finite_commonAffineZeros`,
  `MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le`,
  `MvPolynomial.IsHomogeneous.finite_inter_projectiveZeroSet`,
  `MvPolynomial.IsHomogeneous.natCard_inter_projectiveZeroSet_le`,
  `MvPolynomial.IsHomogeneous.projectiveZeroSet_subset_of_dvd`,
  `MvPolynomial.IsHomogeneous.dvd_or_natCard_inter_projectiveZeroSet_le`,
  `MvPolynomial.Irreducible.finite_singularAffineZeros`,
  `MvPolynomial.Irreducible.natCard_singularAffineZeros_le`: affine/projective Bézout bounds,
  irreducible dichotomy, and `d(d - 1)` singular-point bound.

## References

* Adriano De Santana, Rene Baltazar, Robson Vinciguerra, Wilian De Araujo, *On Isotropy Groups
  of Quantum Plane*, arXiv:2505.19295 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial.Bivariate nonZeroDivisors

/-! ### 1. Weighted Sylvester resultant degree and persistence of bivariate coprimality -/

namespace Polynomial
section WeightedResultant
variable {K : Type*} [CommRing K]

private lemma sum_sylvester_weight_eq_mul {m n : ℕ} (σ : Equiv.Perm (Fin (m + n)))
    (h_left : ∀ j : Fin m, (σ (Fin.castAdd n j) : ℕ) ≤ (j : ℕ) + n)
    (h_right : ∀ k : Fin n, (σ (Fin.natAdd m k) : ℕ) ≤ m + (k : ℕ)) :
    (∑ j : Fin m, (n + (j : ℕ) - (σ (Fin.castAdd n j) : ℕ))) +
      (∑ k : Fin n, (m + (k : ℕ) - (σ (Fin.natAdd m k) : ℕ))) = m * n := by
  have hperm := Equiv.sum_comp σ (fun x : Fin (m + n) ↦ (x : ℕ))
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at hperm
  have hsum_left : ∑ j : Fin m,
      ((n + (j : ℕ) - (σ (Fin.castAdd n j) : ℕ)) + (σ (Fin.castAdd n j) : ℕ)) =
      ∑ j : Fin m, (n + (j : ℕ)) :=
    Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (by have := h_left j; omega)
  have hsum_right : ∑ k : Fin n,
      ((m + (k : ℕ) - (σ (Fin.natAdd m k) : ℕ)) + (σ (Fin.natAdd m k) : ℕ)) =
      ∑ k : Fin n, (m + (k : ℕ)) :=
    Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (h_right k)
  simp only [Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hperm hsum_left hsum_right
  have := Nat.mul_comm n m; omega

/-- **Weighted Sylvester resultant degree bound (`degree` form).** Over a commutative ring `K`, if
`P, Q ∈ K[X][Y]` satisfy `(P.coeff r).natDegree ≤ m - r` for all `r ≤ m` and
`(Q.coeff s).natDegree ≤ n - s` for all `s ≤ n`, then
`(P.resultant Q m n).degree ≤ (m * n : ℕ)`. -/
theorem degree_resultant_le_mul {m n : ℕ} {P Q : K[X][Y]}
    (hP : ∀ r ≤ m, (P.coeff r).natDegree ≤ m - r)
    (hQ : ∀ s ≤ n, (Q.coeff s).natDegree ≤ n - s) :
    (P.resultant Q m n).degree ≤ (m * n : ℕ) := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  by_cases hprod : (∏ j : Fin (m + n), sylvester P Q m n (σ j) j) = 0
  · simp [hprod]
  have hne (j : Fin (m + n)) : sylvester P Q m n (σ j) j ≠ 0 :=
    fun hj ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have h_left (j : Fin m) : (σ (Fin.castAdd n j) : ℕ) ≤ (j : ℕ) + n ∧
      (sylvester P Q m n (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree ≤
        n + (j : ℕ) - (σ (Fin.castAdd n j) : ℕ) := by
    have hj := hne (Fin.castAdd n j)
    rw [sylvester_apply_of_lt P Q _ _ (by simp)] at hj ⊢
    split_ifs at hj ⊢ with hcond
    · rw [Fin.val_castAdd] at hcond ⊢; exact ⟨hcond.2, (hQ _ (by omega)).trans (by omega)⟩
    · exact (hj rfl).elim
  have h_right (k : Fin n) : (σ (Fin.natAdd m k) : ℕ) ≤ m + (k : ℕ) ∧
      (sylvester P Q m n (σ (Fin.natAdd m k)) (Fin.natAdd m k)).natDegree ≤
        m + (k : ℕ) - (σ (Fin.natAdd m k) : ℕ) := by
    have hk := hne (Fin.natAdd m k)
    rw [sylvester_apply_of_le P Q _ _ (by simp)] at hk ⊢
    split_ifs at hk ⊢ with hcond
    · rw [Fin.val_natAdd] at hcond ⊢
      refine ⟨hcond.2, ?_⟩
      rw [show (σ (Fin.natAdd m k) : ℕ) + m - (m + (k : ℕ)) =
          (σ (Fin.natAdd m k) : ℕ) - (k : ℕ) by omega]
      exact (hP _ (by omega)).trans (by omega)
    · exact (hk rfl).elim
  refine (Polynomial.degree_smul_le (Equiv.Perm.sign σ : ℤ) _).trans
    (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr ?_))
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Fin.sum_univ_add]
  exact (Nat.add_le_add (Finset.sum_le_sum fun j _ ↦ (h_left j).2)
    (Finset.sum_le_sum fun k _ ↦ (h_right k).2)).trans_eq
    (sum_sylvester_weight_eq_mul σ (fun j ↦ (h_left j).1) (fun k ↦ (h_right k).1))

/-- **Weighted Sylvester resultant degree bound (`natDegree` form).** Over a commutative ring `K`,
if `P, Q ∈ K[X][Y]` satisfy `(P.coeff r).natDegree ≤ m - r` for all `r ≤ m` and
`(Q.coeff s).natDegree ≤ n - s` for all `s ≤ n`, then
`(P.resultant Q m n).natDegree ≤ m * n`. -/
theorem natDegree_resultant_le_mul {m n : ℕ} {P Q : K[X][Y]}
    (hP : ∀ r ≤ m, (P.coeff r).natDegree ≤ m - r)
    (hQ : ∀ s ≤ n, (Q.coeff s).natDegree ≤ n - s) :
    (P.resultant Q m n).natDegree ≤ m * n :=
  Polynomial.natDegree_le_of_degree_le (degree_resultant_le_mul hP hQ)

end WeightedResultant
end Polynomial

namespace MvPolynomial
section BivariateRelPrime

private lemma isRelPrime_map_mapRingHom {k L : Type*} [Field k] [Field L] [Algebra k L]
    {P Q : k[X][Y]} (hPQ : _root_.IsRelPrime P Q) :
    _root_.IsRelPrime (P.map (Polynomial.mapRingHom (algebraMap k L)))
      (Q.map (Polynomial.mapRingHom (algebraMap k L))) := by
  classical
  let φ : Polynomial k →+* Polynomial L := Polynomial.mapRingHom (algebraMap k L)
  have hφ_inj : Function.Injective φ := Polynomial.map_injective _ (algebraMap k L).injective
  rcases eq_or_ne P 0 with rfl | hP0
  · simpa [Polynomial.map_zero, isRelPrime_zero_left] using
      (isRelPrime_zero_left.mp hPQ).map (Polynomial.mapRingHom φ)
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simpa [Polynomial.map_zero, isRelPrime_zero_right] using
      (isRelPrime_zero_right.mp hPQ).map (Polynomial.mapRingHom φ)
  let _ : NormalizedGCDMonoid (Polynomial k) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (Polynomial k)
  obtain ⟨u₁, v₁, huv₁⟩ := (show _root_.IsRelPrime P.content Q.content from fun d hdP hdQ ↦
    Polynomial.isUnit_C.mp (hPQ (Polynomial.dvd_content_iff_C_dvd.mp hdP)
      (Polynomial.dvd_content_iff_C_dvd.mp hdQ))).isCoprime
  obtain ⟨A₀, B₀, hAB₀⟩ := (hPQ.map_localization_map (S := RatFunc k) (Polynomial k)⁰).isCoprime
  obtain ⟨dA, hdA, hA_lift⟩ := IsLocalization.integerNormalization_spec (Polynomial k)⁰ A₀
  obtain ⟨dB, hdB, hB_lift⟩ := IsLocalization.integerNormalization_spec (Polynomial k)⁰ B₀
  set A₁ : k[X][Y] := IsLocalization.integerNormalization (Polynomial k)⁰ A₀
  set B₁ : k[X][Y] := IsLocalization.integerNormalization (Polynomial k)⁰ B₀
  set h : Polynomial k := (dA : Polynomial k) * (dB : Polynomial k)
  have hh0 : h ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hdA) (nonZeroDivisors.ne_zero hdB)
  have hbez : (Polynomial.C (dB : Polynomial k) * A₁) * P +
      (Polynomial.C (dA : Polynomial k) * B₁) * Q = Polynomial.C h := by
    apply Polynomial.map_injective _ (RatFunc.algebraMap_injective k)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, hA_lift, hB_lift,
      Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
    simp only [h, map_mul]
    linear_combination Polynomial.C (algebraMap (Polynomial k) (RatFunc k) dA) *
      Polynomial.C (algebraMap (Polynomial k) (RatFunc k) dB) * hAB₀
  intro w hwP hwQ
  have hw_bez : w ∣ Polynomial.C (φ h) := by
    have hmap := congrArg (Polynomial.map φ) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hmap
    exact hmap ▸ dvd_add (dvd_mul_of_dvd_right hwP _) (dvd_mul_of_dvd_right hwQ _)
  have hφh0 : φ h ≠ 0 := fun h0 ↦ hh0 (hφ_inj (h0.trans (map_zero φ).symm))
  have hw_eq : w = Polynomial.C (w.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero <|
    Nat.le_zero.mp (Polynomial.natDegree_C (φ h) ▸
      Polynomial.natDegree_le_of_dvd hw_bez (Polynomial.C_ne_zero.mpr hφh0))
  have hdvd_content (R : k[X][Y]) (hdvd : w ∣ R.map φ) : w.coeff 0 ∣ φ R.content := by
    obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul R.primPart.support R.primPart.coeff
    rw [← Polynomial.content, R.isPrimitive_primPart.content_eq_one] at hg
    rw [hw_eq, Polynomial.C_dvd_iff_dvd_coeff] at hdvd
    have hR_decomp : R.map φ = Polynomial.C (φ R.content) * R.primPart.map φ := by
      conv_lhs => rw [R.eq_C_content_mul_primPart]
      rw [Polynomial.map_mul, Polynomial.map_C]
    have hcomb : φ R.content = ∑ i ∈ R.primPart.support, (R.map φ).coeff i * φ (g i) := by
      rw [← mul_one (φ R.content), ← map_one φ, hg, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hR_decomp, Polynomial.coeff_C_mul, map_mul, ← mul_assoc, Polynomial.coeff_map]
    exact hcomb ▸ Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (hdvd i) _
  have hmap_uv := congrArg φ huv₁
  rw [map_one, map_add, map_mul, map_mul] at hmap_uv
  exact hw_eq ▸ Polynomial.isUnit_C.mpr (isUnit_of_dvd_one <| hmap_uv ▸
    dvd_add (dvd_mul_of_dvd_right (hdvd_content P hwP) _)
      (dvd_mul_of_dvd_right (hdvd_content Q hwQ) _))

private lemma isRelPrime_algEquiv {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {f g : A}
    (hfg : _root_.IsRelPrime f g) : _root_.IsRelPrime (e f) (e g) := fun d hdf hdg ↦ by
  have hunit := (hfg (by simpa using map_dvd e.symm.toRingHom hdf)
    (by simpa using map_dvd e.symm.toRingHom hdg)).map e.toAlgHom
  simpa using hunit

/-- **Field-extension invariance of bivariate relative primality.** Over a field extension `L / k`,
two bivariate polynomials `f, g ∈ k[X_0, X_1]` are relatively prime in `L[X_0, X_1]` if and only
if they are relatively prime in `k[X_0, X_1]`. -/
theorem isRelPrime_map_iff {k L : Type*} [Field k] [Field L] [Algebra k L]
    {f g : MvPolynomial (Fin 2) k} :
    _root_.IsRelPrime (f.map (algebraMap k L)) (g.map (algebraMap k L)) ↔
      _root_.IsRelPrime f g := by
  refine ⟨fun hL d hdf hdg ↦ isUnit_of_map_unit (MvPolynomial.map (algebraMap k L)) d <|
    hL (map_dvd (MvPolynomial.map (algebraMap k L)) hdf)
      (map_dvd (MvPolynomial.map (algebraMap k L)) hdg), fun hk ↦ ?_⟩
  have hL_biv := isRelPrime_map_mapRingHom (L := L)
    (isRelPrime_algEquiv (Polynomial.Bivariate.equivMvPolynomial k).symm hk)
  rw [← Polynomial.Bivariate.equivMvPolynomial_symm_map,
    ← Polynomial.Bivariate.equivMvPolynomial_symm_map] at hL_biv
  have hres := isRelPrime_algEquiv (Polynomial.Bivariate.equivMvPolynomial L) hL_biv
  rwa [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at hres

/-- Scalar extension along a field extension `L / k` preserves relative primality of bivariate
polynomials `f, g ∈ k[X_0, X_1]`. -/
theorem IsRelPrime.map_algebraMap {k L : Type*} [Field k] [Field L] [Algebra k L]
    {f g : MvPolynomial (Fin 2) k} (hfg : _root_.IsRelPrime f g) :
    _root_.IsRelPrime (f.map (algebraMap k L)) (g.map (algebraMap k L)) :=
  isRelPrime_map_iff.mpr hfg

end BivariateRelPrime

/-! ### 2. Bézout's affine and projective plane curve intersection bounds -/

section BezoutBounds

private lemma totalDegree_map_le {A B σ : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (p : MvPolynomial σ A) : (p.map φ).totalDegree ≤ p.totalDegree := by
  classical exact Finset.sup_mono (support_map_subset φ p)

private lemma finite_and_natCard_le_of_finset_bound {α : Type*} {Z : Set α} {N : ℕ}
    (hbound : ∀ S : Finset α, (S : Set α) ⊆ Z → S.card ≤ N) :
    Z.Finite ∧ Nat.card Z ≤ N := by
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨S, hSZ, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have := hbound S hSZ; omega
  classical
  let _ : Fintype Z := hfin.fintype
  refine ⟨hfin, ?_⟩
  rw [← @Fintype.card_eq_nat_card Z hfin.fintype, ← Set.toFinset_card]
  exact hbound hfin.toFinset (by simp)

private lemma exists_irreducible_common_factor_of_not_isRelPrime {α : Type*}
    [CommRing α] [WfDvdMonoid α] {a b : α} (ha : a ≠ 0)
    (hnot : ¬ _root_.IsRelPrime a b) : ∃ w : α, _root_.Irreducible w ∧ w ∣ a ∧ w ∣ b := by
  by_contra! hall
  refine hnot fun d hda hdb ↦ ?_
  by_contra hd_nu
  obtain ⟨w, hw_irr, hwd⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu
    (ne_zero_of_dvd_ne_zero ha hda)
  exact hall w hw_irr (dvd_trans hwd hda) (dvd_trans hwd hdb)

private lemma bivariate_coeff_natDegree_le {R : Type*} [CommSemiring R]
    (Q : MvPolynomial (Fin 2) R) {D r : ℕ} (hQ : Q.totalDegree ≤ D) :
    (((Polynomial.Bivariate.equivMvPolynomial R).symm Q).coeff r).natDegree ≤ D - r := by
  classical
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hs_tot : s 0 + s 1 ≤ D := by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using (le_totalDegree hs).trans hQ
  have hmon : (Polynomial.Bivariate.equivMvPolynomial R).symm (monomial s (Q.coeff s)) =
      Polynomial.C (Polynomial.C (Q.coeff s) * Polynomial.X ^ s 0) * Polynomial.X ^ s 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul, map_mul,
      map_pow, map_pow, Polynomial.Bivariate.equivMvPolynomial_symm_C,
      Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
      Polynomial.Bivariate.equivMvPolynomial_symm_X_1, ← mul_assoc, ← Polynomial.C_pow,
      ← Polynomial.C_mul]
  dsimp only [Function.comp_apply]
  rw [hmon, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hrs
  · subst hrs
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le _).trans (by omega))
  · simp

private lemma shear_bivariate_coeff_deg {K : Type*} [Field K] (t : K)
    (P : MvPolynomial (Fin 2) K) :
    let e := (Polynomial.Bivariate.equivMvPolynomial K).symm
    let M : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, -t], ![0, 1]]
    let P_tilde : K[X][Y] := e (linearSubst M P)
    (∀ r ≤ P.totalDegree, (P_tilde.coeff r).natDegree ≤ P.totalDegree - r) ∧
      P_tilde.coeff P.totalDegree =
        Polynomial.C (eval ![-t, 1] (homogeneousComponent P.totalDegree P)) ∧
      P_tilde.natDegree ≤ P.totalDegree := by
  intro e M P_tilde
  have hP_eq : P_tilde = eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun i ↦ Polynomial.C (![Polynomial.X, (0 : Polynomial K)] i) +
        Polynomial.C (![Polynomial.C (-t), (1 : Polynomial K)] i) * Polynomial.X) P := by
    have hφ : e.toAlgHom.comp (linearSubst M) =
        aeval fun i ↦ Polynomial.C (![Polynomial.X, (0 : Polynomial K)] i) +
          Polynomial.C (![Polynomial.C (-t), (1 : Polynomial K)] i) * Polynomial.X :=
      algHom_ext fun i ↦ by
        fin_cases i <;> simp [e, M, linearSubst_X, Fin.sum_univ_two, neg_mul]
    exact (AlgHom.congr_fun hφ P).trans (by rw [aeval_def, ← coe_eval₂Hom]; congr 2)
  refine ⟨fun r _ ↦ bivariate_coeff_natDegree_le _ (totalDegree_linearSubst_le M P), ?_,
    hP_eq ▸ natDegree_eval₂_C_add_C_mul_X_le P Polynomial.C _ _⟩
  rw [hP_eq, coeff_eval₂_C_add_C_mul_X_of_totalDegree_le P Polynomial.C _ _ le_rfl]
  simpa only [RingHom.comp_id, eval₂_id,
    show (fun i : Fin 2 ↦ Polynomial.C (![-t, (1 : K)] i)) =
      ![Polynomial.C (-t), (1 : Polynomial K)] from _root_.funext fun i ↦ by
        fin_cases i <;> simp] using
    (hom_eval₂ (homogeneousComponent P.totalDegree P) (RingHom.id K) Polynomial.C ![-t, 1]).symm

private lemma aeval_neg_X_one_ne_zero_of_isHomogeneous {K : Type*} [Field K] {d : ℕ}
    {H : MvPolynomial (Fin 2) K} (hH : H.IsHomogeneous d) (hH0 : H ≠ 0) :
    aeval ![-Polynomial.X, (1 : Polynomial K)] H ≠ 0 := fun hp0 ↦ by
  have hcomp : (Polynomial.aeval (-Polynomial.X)).comp
      (aeval ![-Polynomial.X, (1 : Polynomial K)] : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K) =
      (uniqueAlgEquiv K (Fin 1)).toAlgHom.comp (TauCeti.dehomogenize 1) := by
    ext i; fin_cases i <;> simp [TauCeti.dehomogenize_X]
  have hdehom : TauCeti.dehomogenize 1 H = 0 := (uniqueAlgEquiv K (Fin 1)).injective <| by
    simpa [hp0] using (AlgHom.congr_fun hcomp H).symm
  exact hH0 (TauCeti.dehomogenize_injOn 1 d hH (isHomogeneous_zero _ _ d) (by simp [hdehom]))

private lemma finset_card_commonAffineZeros_le_algClosed {K : Type*} [Field K] [IsAlgClosed K]
    {f g : MvPolynomial (Fin 2) K} (hfg : _root_.IsRelPrime f g)
    (S : Finset (Fin 2 → K)) (hS : ∀ x ∈ S, eval x f = 0 ∧ eval x g = 0) :
    S.card ≤ f.totalDegree * g.totalDegree := by
  classical
  set m := f.totalDegree
  set n := g.totalDegree
  have hempty {p : MvPolynomial (Fin 2) K} (hu : IsUnit p) (hpS : ∀ x ∈ S, eval x p = 0) :
      S.card ≤ m * n := by
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    rw [show S = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      zero_ne_one (α := K) (by simpa [hpS x hx] using congrArg (eval x) hv)]
    simp
  rcases eq_or_ne f 0 with rfl | hf0
  · exact hempty (isRelPrime_zero_left.mp hfg) fun x hx ↦ (hS x hx).2
  rcases eq_or_ne g 0 with rfl | hg0
  · exact hempty (isRelPrime_zero_right.mp hfg) fun x hx ↦ (hS x hx).1
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · exact hempty ((isUnit_iff_totalDegree_eq_zero hf0).mpr hm0) fun x hx ↦ (hS x hx).1
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · exact hempty ((isUnit_iff_totalDegree_eq_zero hg0).mpr hn0) fun x hx ↦ (hS x hx).2
  let p_f : Polynomial K := aeval ![-Polynomial.X, (1 : Polynomial K)] (homogeneousComponent m f)
  let p_g : Polynomial K := aeval ![-Polynomial.X, (1 : Polynomial K)] (homogeneousComponent n g)
  have hp_f_ne : p_f ≠ 0 := aeval_neg_X_one_ne_zero_of_isHomogeneous
    (homogeneousComponent_isHomogeneous m f) (homogeneousComponent_totalDegree_ne_zero f hf0)
  have hp_g_ne : p_g ≠ 0 := aeval_neg_X_one_ne_zero_of_isHomogeneous
    (homogeneousComponent_isHomogeneous n g) (homogeneousComponent_totalDegree_ne_zero g hg0)
  let bad_pairs : Finset K :=
    ((S ×ˢ S).filter (fun xy ↦ xy.1 1 ≠ xy.2 1)).image
      (fun xy ↦ (xy.2 0 - xy.1 0) / (xy.1 1 - xy.2 1))
  obtain ⟨t, _, ht_bad⟩ :=
    Set.infinite_univ.exists_notMem_finset (p_f.roots.toFinset ∪ p_g.roots.toFinset ∪ bad_pairs)
  simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hp_f_ne,
    Polynomial.mem_roots hp_g_ne, Polynomial.IsRoot.def, not_or] at ht_bad
  obtain ⟨⟨ht_f, ht_g⟩, ht_pairs⟩ := ht_bad
  have heval_top (H : MvPolynomial (Fin 2) K) :
      (aeval ![-Polynomial.X, (1 : Polynomial K)] H).eval t = eval ![-t, 1] H := by
    have hcomp : (Polynomial.aeval t).comp
        (aeval ![-Polynomial.X, (1 : Polynomial K)] : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K) =
        aeval ![-t, 1] := by ext i; fin_cases i <;> simp
    simpa using AlgHom.congr_fun hcomp H
  have hfm_eval : eval ![-t, 1] (homogeneousComponent m f) ≠ 0 := heval_top _ ▸ ht_f
  have hgn_eval : eval ![-t, 1] (homogeneousComponent n g) ≠ 0 := heval_top _ ▸ ht_g
  have hinj_S : Set.InjOn (fun x : Fin 2 → K ↦ x 0 + t * x 1) S := by
    intro x hx y hy (hxy : x 0 + t * x 1 = y 0 + t * y 1)
    by_cases h1 : x 1 = y 1
    · have h0 : x 0 = y 0 := add_right_cancel (h1 ▸ hxy)
      exact _root_.funext fun i ↦ by fin_cases i <;> assumption
    · exfalso; apply ht_pairs
      refine Finset.mem_image.mpr ⟨(x, y),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h1⟩, ?_⟩
      exact (eq_div_of_mul_eq (sub_ne_zero.mpr h1) (by linear_combination hxy)).symm
  let M : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, -t], ![0, 1]]
  let Minv : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, t], ![0, 1]]
  have hM_inv : M * Minv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
  have hMinv_M : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
  let e := (Polynomial.Bivariate.equivMvPolynomial K).symm
  let P : K[X][Y] := e (linearSubst M f)
  let Q : K[X][Y] := e (linearSubst M g)
  have hPQ_rel : _root_.IsRelPrime P Q := by
    simpa only [AlgEquiv.trans_apply, linearSubstAlgEquiv_apply] using
      isRelPrime_algEquiv ((linearSubstAlgEquiv ⟨M, Minv, hM_inv, hMinv_M⟩).trans e) hfg
  obtain ⟨hP_wdeg, hP_lead, hP_deg_le⟩ := shear_bivariate_coeff_deg t f
  obtain ⟨hQ_wdeg, hQ_lead, hQ_deg_le⟩ := shear_bivariate_coeff_deg t g
  have hP_deg : P.natDegree = m := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hP_deg_le
    (by rw [hP_lead]; exact Polynomial.C_ne_zero.mpr hfm_eval)
  have hQ_deg : Q.natDegree = n := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hQ_deg_le
    (by rw [hQ_lead]; exact Polynomial.C_ne_zero.mpr hgn_eval)
  let R_res : Polynomial K := P.resultant Q m n
  have hR_deg : R_res.natDegree ≤ m * n := Polynomial.natDegree_resultant_le_mul hP_wdeg hQ_wdeg
  have hR_ne : R_res ≠ 0 := by
    let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
    have hPQ_rat : IsCoprime (P.map ι) (Q.map ι) :=
      (hPQ_rel.map_localization_map (S := RatFunc K) (Polynomial K)⁰).isCoprime
    have hgcd_deg : (EuclideanDomain.gcd (P.map ι) (Q.map ι)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit (EuclideanDomain.gcd_isUnit_iff.mpr hPQ_rat)
    have hP_rat_deg : (P.map ι).natDegree = m := by
      rw [Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K), hP_deg]
    have hP_rat_ne : P.map ι ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hP_rat_deg; omega
    have hQ_rat_deg : (Q.map ι).natDegree ≤ n := Polynomial.natDegree_map_le.trans hQ_deg.le
    have hpsc_ne := Polynomial.psc_natDegree_gcd_ne_zero hP_rat_ne hP_rat_deg hQ_rat_deg
    rw [hgcd_deg, Polynomial.psc_zero, Polynomial.resultant_map_map] at hpsc_ne
    exact fun h0 ↦ hpsc_ne (by change ι R_res = 0; rw [h0, map_zero])
  have hR_roots (x : Fin 2 → K) (hx : x ∈ S) : R_res.IsRoot (x 0 + t * x 1) := by
    set u₀ : K := x 0 + t * x 1
    let ev_u : Polynomial K →+* K := Polynomial.evalRingHom u₀
    rw [Polynomial.IsRoot.def, ← Polynomial.coe_evalRingHom]
    change ev_u (P.resultant Q m n) = 0
    rw [← Polynomial.resultant_map_map, ← Polynomial.psc_zero]
    have hPu_deg : (P.map ev_u).natDegree = m :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (Polynomial.natDegree_map_le.trans hP_deg.le)
        (by
          rw [Polynomial.coeff_map, hP_lead, Polynomial.coe_evalRingHom, Polynomial.eval_C]
          exact hfm_eval)
    have hMx : M.mulVec ![u₀, x 1] = x := _root_.funext fun i ↦ by
      fin_cases i <;> simp [M, u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hroot_shear {q : MvPolynomial (Fin 2) K} (hqx : eval x q = 0) :
        ((e (linearSubst M q)).map ev_u).IsRoot (x 1) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_evalRingHom,
        ← Polynomial.coe_aevalAeval_eq_evalEval]
      have h1 : (Polynomial.aevalAeval u₀ (x 1)) (e (linearSubst M q)) =
          aeval ![u₀, x 1] (linearSubst M q) :=
        AlgHom.congr_fun (Polynomial.Bivariate.aevalAeval_comp_equivMvPolynomial_symm (R := K)
          u₀ (x 1)) (linearSubst M q)
      rw [h1, aeval_eq_eval, eval_linearSubst, hMx, hqx]
    have hdvd_gcd : (Polynomial.X - Polynomial.C (x 1)) ∣
        EuclideanDomain.gcd (P.map ev_u) (Q.map ev_u) :=
      EuclideanDomain.dvd_gcd (Polynomial.dvd_iff_isRoot.mpr (hroot_shear (hS x hx).1))
        (Polynomial.dvd_iff_isRoot.mpr (hroot_shear (hS x hx).2))
    have hgcd_ne : EuclideanDomain.gcd (P.map ev_u) (Q.map ev_u) ≠ 0 := fun h0 ↦ by
      rw [(EuclideanDomain.gcd_eq_zero_iff.mp h0).1, Polynomial.natDegree_zero] at hPu_deg; omega
    have hpos_gcd : 0 < (EuclideanDomain.gcd (P.map ev_u) (Q.map ev_u)).natDegree := by
      have hle := Polynomial.natDegree_le_of_dvd hdvd_gcd hgcd_ne
      rw [Polynomial.natDegree_X_sub_C] at hle; omega
    exact Polynomial.psc_eq_zero_of_lt_natDegree_gcd hPu_deg.le
      (Polynomial.natDegree_map_le.trans hQ_deg.le) hpos_gcd
  have himg_sub : S.image (fun x ↦ x 0 + t * x 1) ⊆ R_res.roots.toFinset := fun u hu ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr (hR_roots x hx))
  calc
    S.card = (S.image (fun x ↦ x 0 + t * x 1)).card := (Finset.card_image_of_injOn hinj_S).symm
    _ ≤ R_res.roots.toFinset.card := Finset.card_le_card himg_sub
    _ ≤ R_res.roots.card := Multiset.toFinset_card_le _
    _ ≤ R_res.natDegree := Polynomial.card_roots' R_res
    _ ≤ m * n := hR_deg

private lemma finite_and_natCard_commonAffineZeros_le {k : Type*} [Field k] (L : Type*) [Field L]
    [Algebra k L] {f g : MvPolynomial (Fin 2) k} (hfg : _root_.IsRelPrime f g) :
    {x : Fin 2 → L | aeval x f = 0 ∧ aeval x g = 0}.Finite ∧
      Nat.card {x : Fin 2 → L // aeval x f = 0 ∧ aeval x g = 0} ≤
        f.totalDegree * g.totalDegree := by
  let K := AlgebraicClosure L
  have hfgK : _root_.IsRelPrime (f.map (algebraMap k K)) (g.map (algebraMap k K)) :=
    IsRelPrime.map_algebraMap hfg
  refine finite_and_natCard_le_of_finset_bound fun S hS ↦ ?_
  classical
  let ι : (Fin 2 → L) → (Fin 2 → K) := fun x i ↦ algebraMap L K (x i)
  rw [← Finset.card_image_of_injective S fun _ _ hxy ↦ _root_.funext fun i ↦
    (algebraMap L K).injective (congrFun hxy i)]
  refine (finset_card_commonAffineZeros_le_algClosed hfgK (S.image ι) fun y hy ↦ ?_).trans
    (Nat.mul_le_mul (totalDegree_map_le _ _) (totalDegree_map_le _ _))
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hev {p : MvPolynomial (Fin 2) k} (hxp : aeval x p = 0) :
      eval (ι x) (p.map (algebraMap k K)) = 0 := by
    rw [eval_map, IsScalarTower.algebraMap_eq k L K]
    simpa [ι, aeval_def, hom_eval₂] using congrArg (algebraMap L K) hxp
  exact ⟨hev (hS hx).1, hev (hS hx).2⟩

/-- **Affine Bézout finiteness.** Over any field extension `L / k`, two relatively prime bivariate
polynomials `f, g ∈ k[X_0, X_1]` have finitely many common affine zeros in `L^2`. -/
theorem IsRelPrime.finite_commonAffineZeros {k : Type*} [Field k] (L : Type*) [Field L]
    [Algebra k L] {f g : MvPolynomial (Fin 2) k} (hfg : _root_.IsRelPrime f g) :
    {x : Fin 2 → L | aeval x f = 0 ∧ aeval x g = 0}.Finite :=
  (finite_and_natCard_commonAffineZeros_le L hfg).1

/-- **Affine Bézout intersection inequality.** Over any field extension `L / k`, the common affine
zero locus in `L^2` of relatively prime bivariate polynomials `f, g ∈ k[X_0, X_1]` has cardinality
at most `f.totalDegree * g.totalDegree`. -/
theorem IsRelPrime.natCard_commonAffineZeros_le {k : Type*} [Field k] (L : Type*) [Field L]
    [Algebra k L] {f g : MvPolynomial (Fin 2) k} (hfg : _root_.IsRelPrime f g) :
    Nat.card {x : Fin 2 → L // aeval x f = 0 ∧ aeval x g = 0} ≤
      f.totalDegree * g.totalDegree :=
  (finite_and_natCard_commonAffineZeros_le L hfg).2

private lemma dvd_of_dehomogenize_dvd_isHomogeneous {k : Type*} [Field k] {n dH dP : ℕ}
    (i : Fin (n + 1)) {H P : MvPolynomial (Fin (n + 1)) k}
    (hH : H.IsHomogeneous dH) (hP : P.IsHomogeneous dP) (hHi : ¬ X i ∣ H)
    (hdvd : TauCeti.dehomogenize i H ∣ TauCeti.dehomogenize i P) : H ∣ P := by
  rcases eq_or_ne P 0 with rfl | hP0
  · exact dvd_zero H
  have hdehom_P0 : TauCeti.dehomogenize i P ≠ 0 := fun h0 ↦
    hP0 (TauCeti.dehomogenize_injOn i dP hP (isHomogeneous_zero _ _ dP) (by simpa using h0))
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hdehom_P0)
  have hdehom_H0 : TauCeti.dehomogenize i H ≠ 0 := left_ne_zero_of_mul (hq ▸ hdehom_P0)
  obtain ⟨H', hH'_hom, hH'_dehom⟩ :=
    TauCeti.exists_isHomogeneous_dehomogenize_eq i le_rfl (p := TauCeti.dehomogenize i H)
  have hdeg_le_H : (TauCeti.dehomogenize i H).totalDegree ≤ dH :=
    (TauCeti.totalDegree_dehomogenize_le i H).trans hH.totalDegree_le
  set rH := dH - (TauCeti.dehomogenize i H).totalDegree
  have hH_eq : H = H' * X i ^ rH := by
    have hhom_rhs := hH'_hom.mul (isHomogeneous_X_pow (R := k) i rH)
    rw [Nat.add_sub_cancel' hdeg_le_H] at hhom_rhs
    exact TauCeti.dehomogenize_injOn i dH hH hhom_rhs (by simp [hH'_dehom])
  have hdeg_H : (TauCeti.dehomogenize i H).totalDegree = dH := by
    by_contra hne
    have hpos : 1 ≤ rH := by omega
    refine hHi ⟨H' * X i ^ (rH - 1), ?_⟩
    conv_lhs => rw [hH_eq, ← Nat.sub_add_cancel hpos, pow_succ]
    ring
  obtain ⟨Q, hQ_hom, hQ_dehom⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i le_rfl (p := q)
  have hdeg_le : dH + q.totalDegree ≤ dP := by
    rw [← hdeg_H, ← totalDegree_mul_of_isDomain hdehom_H0 hq0, ← hq]
    exact (TauCeti.totalDegree_dehomogenize_le i P).trans hP.totalDegree_le
  set e := dP - (dH + q.totalDegree)
  have hprod_hom : (H * (Q * X i ^ e)).IsHomogeneous dP := by
    have h := hH.mul (hQ_hom.mul (isHomogeneous_X_pow (R := k) i e))
    rwa [← add_assoc, Nat.add_sub_cancel' hdeg_le] at h
  exact ⟨Q * X i ^ e, TauCeti.dehomogenize_injOn i dP hP hprod_hom (by simp [hQ_dehom, hq])⟩

private lemma not_X_dvd_homogenization_of_irreducible {k : Type*} [Field k] {n : ℕ}
    (i : Fin (n + 1)) {w : MvPolynomial (Fin n) k} (hw_irr : _root_.Irreducible w)
    {W : MvPolynomial (Fin (n + 1)) k} (hW_hom : W.IsHomogeneous w.totalDegree)
    (hW_dehom : TauCeti.dehomogenize i W = w) : ¬ X i ∣ W := by
  rintro ⟨U, hU⟩
  have hW0 : W ≠ 0 := fun h0 ↦ hw_irr.ne_zero (by rw [← hW_dehom, h0, map_zero])
  have hU0 : U ≠ 0 := right_ne_zero_of_mul (hU ▸ hW0)
  have htotW := hW_hom.totalDegree hW0
  rw [hU, totalDegree_mul_of_isDomain (X_ne_zero i) hU0, totalDegree_X] at htotW
  have hdehom_U : TauCeti.dehomogenize i U = w := by
    rw [← hW_dehom, hU, map_mul, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_mul]
  have hdeg_le := hdehom_U ▸ TauCeti.totalDegree_dehomogenize_le i U
  omega

private lemma isRelPrime_dehomogenize_of_isHomogeneous {k : Type*} [Field k] {n d₁ d₂ : ℕ}
    (i : Fin (n + 1)) {F G : MvPolynomial (Fin (n + 1)) k}
    (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) (hFG : _root_.IsRelPrime F G) :
    _root_.IsRelPrime (TauCeti.dehomogenize i F) (TauCeti.dehomogenize i G) := by
  by_contra hnot_rel
  rcases eq_or_ne (TauCeti.dehomogenize i F) 0 with hf0 | hf_ne
  · have hF0 : F = 0 := TauCeti.dehomogenize_injOn i d₁ hF (isHomogeneous_zero _ _ d₁)
      (hf0.trans (map_zero _).symm)
    have huG : IsUnit G := isRelPrime_zero_left.mp (hF0 ▸ hFG)
    exact hnot_rel (hf0 ▸ (huG.map (TauCeti.dehomogenize i).toRingHom).isRelPrime_right)
  · obtain ⟨w, hw_irr, hwf, hwg⟩ :=
      exists_irreducible_common_factor_of_not_isRelPrime hf_ne hnot_rel
    obtain ⟨W, hW_hom, hW_dehom⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i le_rfl (p := w)
    have hWXi := not_X_dvd_homogenization_of_irreducible i hw_irr hW_hom hW_dehom
    have hWF := dvd_of_dehomogenize_dvd_isHomogeneous i hW_hom hF hWXi (hW_dehom.symm ▸ hwf)
    have hWG := dvd_of_dehomogenize_dvd_isHomogeneous i hW_hom hG hWXi (hW_dehom.symm ▸ hwg)
    exact hw_irr.not_isUnit (hW_dehom ▸ (hFG hWF hWG).map (TauCeti.dehomogenize i).toRingHom)

private lemma isRelPrime_map_isHomogeneous_fin_three {k L : Type*} [Field k] [Field L] [Algebra k L]
    {d₁ d₂ : ℕ} {F G : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) (hFG : _root_.IsRelPrime F G) :
    _root_.IsRelPrime (F.map (algebraMap k L)) (G.map (algebraMap k L)) := by
  let K := AlgebraicClosure L
  suffices hK : _root_.IsRelPrime (F.map (algebraMap k K)) (G.map (algebraMap k K)) from
    fun d hdF hdG ↦ isUnit_of_map_unit (MvPolynomial.map (algebraMap L K)) d <| hK
      (by rw [IsScalarTower.algebraMap_eq k L K, ← map_map]; exact map_dvd _ hdF)
      (by rw [IsScalarTower.algebraMap_eq k L K, ← map_map]; exact map_dvd _ hdG)
  rcases eq_or_ne F 0 with rfl | hF0
  · simpa using
      ((isRelPrime_zero_left.mp hFG).map (MvPolynomial.map (algebraMap k K))).isRelPrime_right
  have hFK0 : F.map (algebraMap k K) ≠ 0 := fun h0 ↦
    hF0 (map_injective _ (algebraMap k K).injective (by simpa using h0))
  intro d hdFK hdGK; by_contra hd_nu
  obtain ⟨H, hHirr, hHd⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu
    (ne_zero_of_dvd_ne_zero hFK0 hdFK)
  obtain ⟨Q₁, hQ₁⟩ := dvd_trans hHd hdFK
  have hHG : H ∣ G.map (algebraMap k K) := dvd_trans hHd hdGK
  have hHK_hom : H.IsHomogeneous H.totalDegree :=
    (hQ₁ ▸ hF.map (algebraMap k K)).of_mul_left (right_ne_zero_of_mul (hQ₁ ▸ hFK0))
  by_cases hX2 : X (2 : Fin 3) ∣ H
  · have hpull {P : MvPolynomial (Fin 3) k} (hd : X (2 : Fin 3) ∣ P.map (algebraMap k K)) :
        X (2 : Fin 3) ∣ P := by
      rw [← TauCeti.restrictCoordZero_eq_zero_iff_X_dvd] at hd ⊢
      exact map_injective _ (algebraMap k K).injective
        (by rw [TauCeti.map_restrictCoordZero, hd, map_zero])
    have htot := (isUnit_iff_totalDegree_eq_zero (X_ne_zero (2 : Fin 3))).mp
      (hFG (hpull (dvd_trans hX2 ⟨Q₁, hQ₁⟩)) (hpull (dvd_trans hX2 hHG)))
    rw [totalDegree_X] at htot; omega
  · exact ((irreducible_dehomogenize_iff hHK_hom hX2).mpr hHirr).not_isUnit <|
      (IsRelPrime.map_algebraMap (isRelPrime_dehomogenize_of_isHomogeneous 2 hF hG hFG))
        (by
          rw [TauCeti.map_dehomogenize]
          exact map_dvd (TauCeti.dehomogenize 2).toRingHom ⟨Q₁, hQ₁⟩)
        (by rw [TauCeti.map_dehomogenize]; exact map_dvd (TauCeti.dehomogenize 2).toRingHom hHG)

private lemma finset_card_inter_projectiveZeroSet_le_algClosed {K : Type*} [Field K]
    [IsAlgClosed K] {d₁ d₂ : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) (hFG : _root_.IsRelPrime F G)
    (S : Finset (Projectivization K (Fin 3 → K)))
    (hS : (S : Set (Projectivization K (Fin 3 → K))) ⊆
      F.projectiveZeroSet K ∩ G.projectiveZeroSet K) :
    S.card ≤ d₁ * d₂ := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 → K, ∀ p ∈ S, a 0 * p.rep 0 + a 1 * p.rep 1 + p.rep 2 ≠ 0 := by
    let H_prod : MvPolynomial (Fin 2) K :=
      ∏ p ∈ S, (C (p.rep 0) * X 0 + C (p.rep 1) * X 1 + C (p.rep 2))
    have hH_ne : H_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ h0 ↦ p.rep_ne_zero <| by
      have hc2 : p.rep 2 = 0 := by simpa using congrArg (eval ![0, 0]) h0
      have hc0 : p.rep 0 = 0 := by simpa [hc2] using congrArg (eval ![1, 0]) h0
      have hc1 : p.rep 1 = 0 := by simpa [hc2] using congrArg (eval ![0, 1]) h0
      exact _root_.funext fun i ↦ by fin_cases i <;> assumption
    have hex : ∃ a : Fin 2 → K, eval a H_prod ≠ 0 := by
      by_contra! hall; exact hH_ne (funext_iff.mpr fun a ↦ by simp [hall a])
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, fun p hp hp0 ↦ ha (map_prod (eval a) _ _ ▸
      Finset.prod_eq_zero hp (by simpa [mul_comm] using hp0))⟩
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-a 0, -a 1, 1]]
  let Minv : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![a 0, a 1, 1]]
  have hM_Minv : M * Minv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]
  have hMinv_M : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]
  let F' : MvPolynomial (Fin 3) K := linearSubst M F
  let G' : MvPolynomial (Fin 3) K := linearSubst M G
  have hF'_hom : F'.IsHomogeneous d₁ := hF.linearSubst M
  have hG'_hom : G'.IsHomogeneous d₂ := hG.linearSubst M
  have hFG' : _root_.IsRelPrime F' G' := by
    simpa only [linearSubstAlgEquiv_apply] using
      isRelPrime_algEquiv (linearSubstAlgEquiv ⟨M, Minv, hM_Minv, hMinv_M⟩) hFG
  let f2 : MvPolynomial (Fin 2) K := TauCeti.dehomogenize 2 F'
  let g2 : MvPolynomial (Fin 2) K := TauCeti.dehomogenize 2 G'
  have hf2g2_rel : _root_.IsRelPrime f2 g2 :=
    isRelPrime_dehomogenize_of_isHomogeneous 2 hF'_hom hG'_hom hFG'
  let chartMap : Projectivization K (Fin 3 → K) → (Fin 2 → K) := fun p ↦
    let u := a 0 * p.rep 0 + a 1 * p.rep 1 + p.rep 2
    ![p.rep 0 / u, p.rep 1 / u]
  have hvec_chart (p : Projectivization K (Fin 3 → K)) (hp : p ∈ S) :
      M.mulVec (Fin.insertNth 2 1 (chartMap p)) =
        (a 0 * p.rep 0 + a 1 * p.rep 1 + p.rep 2)⁻¹ • p.rep := by
    set up := a 0 * p.rep 0 + a 1 * p.rep 1 + p.rep 2
    have hup : up ≠ 0 := ha p hp
    have hins : Fin.insertNth (α := fun _ ↦ K) 2 1 (chartMap p) =
        ![p.rep 0 / up, p.rep 1 / up, 1] := _root_.funext fun i ↦ by fin_cases i <;> rfl
    have hp2 : p.rep 2 = up - a 0 * p.rep 0 - a 1 * p.rep 1 := by simp [up]; ring
    rw [hins]; apply _root_.funext; intro i; fin_cases i
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, div_eq_inv_mul]
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, div_eq_inv_mul]
    · simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul]
      change (-a 0) * (p.rep 0 / up) + (-a 1) * (p.rep 1 / up) + 1 * 1 = up⁻¹ * p.rep 2
      rw [hp2]; field_simp [hup]; ring
  have hchart_inj : Set.InjOn chartMap S := fun p hp q hq hpq ↦ by
    have hvp := hvec_chart p hp
    have hvq := hvec_chart q hq
    rw [hpq] at hvp
    set up := a 0 * p.rep 0 + a 1 * p.rep 1 + p.rep 2
    set uq := a 0 * q.rep 0 + a 1 * q.rep 1 + q.rep 2
    have hrel : p.rep = (up * uq⁻¹) • q.rep := by
      calc
        p.rep = up • (up⁻¹ • p.rep) := (smul_inv_smul₀ (ha p hp) p.rep).symm
        _ = (up * uq⁻¹) • q.rep := by rw [← hvp, hvq, smul_smul]
    rw [← p.mk_rep, ← q.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' K _ _ p.rep_ne_zero q.rep_ne_zero).mpr ⟨_, hrel.symm⟩
  rw [← Finset.card_image_of_injOn hchart_inj]
  refine (finset_card_commonAffineZeros_le_algClosed hf2g2_rel
    (S.image chartMap) fun y hy ↦ ?_).trans
    (Nat.mul_le_mul ((TauCeti.totalDegree_dehomogenize_le 2 F').trans hF'_hom.totalDegree_le)
      ((TauCeti.totalDegree_dehomogenize_le 2 G').trans hG'_hom.totalDegree_le))
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hpF, hpG⟩ := hS hp
  have hrepF : eval p.rep F = 0 := by simpa using (hF.mem_projectiveZeroSet_iff_aeval_rep p).mp hpF
  have hrepG : eval p.rep G = 0 := by simpa using (hG.mem_projectiveZeroSet_iff_aeval_rep p).mp hpG
  exact ⟨by rw [TauCeti.eval_dehomogenize, eval_linearSubst, hvec_chart p hp, hF.eval_smul, hrepF,
      mul_zero],
    by rw [TauCeti.eval_dehomogenize, eval_linearSubst, hvec_chart p hp, hG.eval_smul, hrepG,
      mul_zero]⟩

private lemma finite_and_natCard_inter_projectiveZeroSet_le {k : Type*} [Field k] (L : Type*)
    [Field L] [Algebra k L] {d₁ d₂ : ℕ} {F G : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) (hFG : _root_.IsRelPrime F G) :
    (F.projectiveZeroSet L ∩ G.projectiveZeroSet L).Finite ∧
      Nat.card ↥(F.projectiveZeroSet L ∩ G.projectiveZeroSet L) ≤ d₁ * d₂ := by
  let K := AlgebraicClosure L
  have hFK : (F.map (algebraMap k K)).IsHomogeneous d₁ := hF.map _
  have hGK : (G.map (algebraMap k K)).IsHomogeneous d₂ := hG.map _
  have hFGK := isRelPrime_map_isHomogeneous_fin_three (L := K) hF hG hFG
  refine finite_and_natCard_le_of_finset_bound fun S hS ↦ ?_
  classical
  let ι_lin : (Fin 3 → L) →ₛₗ[algebraMap L K] (Fin 3 → K) :=
    { toFun := fun v i ↦ algebraMap L K (v i)
      map_add' := fun _ _ ↦ _root_.funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ _root_.funext fun _ ↦ map_mul _ _ _ }
  let ιP := Projectivization.map ι_lin fun _ _ hvw ↦ _root_.funext fun i ↦
    (algebraMap L K).injective (congrFun hvw i)
  have hι_ne {v : Fin 3 → L} (hv : v ≠ 0) : ι_lin v ≠ 0 := fun h0 ↦
    hv (_root_.funext fun i ↦ (algebraMap L K).injective (by simpa [ι_lin] using congrFun h0 i))
  have hιP_mk {v : Fin 3 → L} (hv : v ≠ 0) :
      ιP (Projectivization.mk L v hv) = Projectivization.mk K (ι_lin v) (hι_ne hv) := rfl
  have hιP_inj : Function.Injective ιP := fun p q hpq ↦ by
    induction p using Projectivization.ind with | h v hv =>
    induction q using Projectivization.ind with | h w hw =>
    rw [hιP_mk hv, hιP_mk hw] at hpq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hpq
    obtain ⟨j, hwj⟩ := Function.ne_iff.mp hw
    have hc_eq : c = algebraMap L K (v j / w j) := (map_div₀ (algebraMap L K) _ _).symm ▸
      eq_div_of_mul_eq ((map_ne_zero (algebraMap L K)).mpr hwj) (congrFun hc j)
    exact (Projectivization.mk_eq_mk_iff' L v w hv hw).mpr ⟨v j / w j, _root_.funext fun i ↦
      (algebraMap L K).injective (by simpa [ι_lin, hc_eq, map_mul, map_div₀] using congrFun hc i)⟩
  rw [← Finset.card_image_of_injective S hιP_inj]
  refine finset_card_inter_projectiveZeroSet_le_algClosed hFK hGK hFGK (S.image ιP) fun q hq ↦ ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
  induction p using Projectivization.ind with | h v hv =>
  have hmap_eval {P : MvPolynomial (Fin 3) k} (hP0 : aeval v P = 0) :
      aeval (ι_lin v) (P.map (algebraMap k K)) = 0 := by
    have hcomp : aeval (ι_lin v) (P.map (algebraMap k K)) = algebraMap L K (aeval v P) := by
      rw [aeval_eq_eval, eval_map, IsScalarTower.algebraMap_eq k L K]
      change eval₂ ((algebraMap L K).comp (algebraMap k L)) (fun i ↦ algebraMap L K (v i)) P =
        algebraMap L K (eval₂ (algebraMap k L) v P)
      exact (hom_eval₂ P (algebraMap k L) (algebraMap L K) v).symm
    rw [hcomp, hP0, map_zero]
  rw [Set.mem_inter_iff, hιP_mk hv, hFK.mem_projectiveZeroSet_mk_iff (hι_ne hv),
    hGK.mem_projectiveZeroSet_mk_iff (hι_ne hv)]
  exact ⟨hmap_eval ((hF.mem_projectiveZeroSet_mk_iff hv).mp (hS hp).1),
    hmap_eval ((hG.mem_projectiveZeroSet_mk_iff hv).mp (hS hp).2)⟩

/-- **Projective Bézout finiteness.** Over any field extension `L / k`, two relatively prime
homogeneous polynomials `F, G ∈ k[X_0, X_1, X_2]` of degrees `d₁, d₂` meet in a finite subset of
`ℙ²(L)`. -/
theorem IsHomogeneous.finite_inter_projectiveZeroSet {k : Type*} [Field k] (L : Type*) [Field L]
    [Algebra k L] {d₁ d₂ : ℕ} {F G : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) (hFG : _root_.IsRelPrime F G) :
    (F.projectiveZeroSet L ∩ G.projectiveZeroSet L).Finite :=
  (finite_and_natCard_inter_projectiveZeroSet_le L hF hG hFG).1

/-- **Projective Bézout intersection inequality.** Over any field extension `L / k`, two relatively
prime homogeneous polynomials `F, G ∈ k[X_0, X_1, X_2]` of degrees `d₁, d₂` satisfy
`Nat.card ↥(F.projectiveZeroSet L ∩ G.projectiveZeroSet L) ≤ d₁ * d₂`. -/
theorem IsHomogeneous.natCard_inter_projectiveZeroSet_le {k : Type*} [Field k] (L : Type*) [Field L]
    [Algebra k L] {d₁ d₂ : ℕ} {F G : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) (hFG : _root_.IsRelPrime F G) :
    Nat.card ↥(F.projectiveZeroSet L ∩ G.projectiveZeroSet L) ≤ d₁ * d₂ :=
  (finite_and_natCard_inter_projectiveZeroSet_le L hF hG hFG).2

/-- If `F ∣ G` for homogeneous `F, G ∈ R[X_σ]`, then
`F.projectiveZeroSet L ⊆ G.projectiveZeroSet L`. -/
theorem IsHomogeneous.projectiveZeroSet_subset_of_dvd {R σ : Type*} [CommSemiring R] (L : Type*)
    [Field L] [Algebra R L] {d₁ d₂ : ℕ} {F G : MvPolynomial σ R}
    (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) (hdvd : F ∣ G) :
    F.projectiveZeroSet L ⊆ G.projectiveZeroSet L := by
  obtain ⟨H, rfl⟩ := hdvd
  exact fun x hx ↦ (hG.mem_projectiveZeroSet_iff_aeval_rep x).mpr
    (by rw [map_mul, (hF.mem_projectiveZeroSet_iff_aeval_rep x).mp hx, zero_mul])

/-- **Irreducible projective plane curve dichotomy.** If `F ∈ k[X_0, X_1, X_2]` is irreducible and
homogeneous of degree `d₁` and `G ∈ k[X_0, X_1, X_2]` is homogeneous of degree `d₂`, then either
`F ∣ G` (in which case `F.projectiveZeroSet L ⊆ G.projectiveZeroSet L`) or
`Nat.card ↥(F.projectiveZeroSet L ∩ G.projectiveZeroSet L) ≤ d₁ * d₂`. -/
theorem IsHomogeneous.dvd_or_natCard_inter_projectiveZeroSet_le {k : Type*} [Field k] (L : Type*)
    [Field L] [Algebra k L] {d₁ d₂ : ℕ} {F G : MvPolynomial (Fin 3) k}
    (hF_irr : _root_.Irreducible F) (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂) :
    F ∣ G ∨ Nat.card ↥(F.projectiveZeroSet L ∩ G.projectiveZeroSet L) ≤ d₁ * d₂ :=
  hF_irr.dvd_or_isRelPrime.imp_right (hF.natCard_inter_projectiveZeroSet_le L hG)

private lemma isRelPrime_pderiv_of_irreducible {k : Type*} [Field k] {f : MvPolynomial (Fin 2) k}
    (hf : _root_.Irreducible f) (hd : 1 ≤ f.totalDegree) {i : Fin 2} (hi : pderiv i f ≠ 0) :
    _root_.IsRelPrime f (pderiv i f) := by
  refine hf.dvd_or_isRelPrime.resolve_left ?_
  rintro ⟨q, hq⟩
  have hdeg_le := totalDegree_pderiv_le i f
  have htot := totalDegree_mul_of_isDomain hf.ne_zero (right_ne_zero_of_mul (hq ▸ hi))
  rw [← hq] at htot; omega

/-- **Singular-point finiteness on an irreducible affine plane curve.** If `f ∈ k[X_0, X_1]` is
irreducible of total degree `d ≥ 1` and `pderiv i f ≠ 0` for some `i : Fin 2`, then the set of
singular points `{x : Fin 2 → L | aeval x f = 0 ∧ ∀ j : Fin 2, aeval x (pderiv j f) = 0}` is
finite for every field extension `L / k`. -/
theorem Irreducible.finite_singularAffineZeros {k : Type*} [Field k] (L : Type*) [Field L]
    [Algebra k L] {f : MvPolynomial (Fin 2) k} (hf : _root_.Irreducible f)
    (hd : 1 ≤ f.totalDegree) {i : Fin 2} (hi : pderiv i f ≠ 0) :
    {x : Fin 2 → L | aeval x f = 0 ∧ ∀ j : Fin 2, aeval x (pderiv j f) = 0}.Finite :=
  (IsRelPrime.finite_commonAffineZeros L (isRelPrime_pderiv_of_irreducible hf hd hi)).subset
    fun _ hx ↦ ⟨hx.1, hx.2 i⟩

/-- **Singular-point Bézout bound on an irreducible affine plane curve.** If `f ∈ k[X_0, X_1]` is
irreducible of total degree `d ≥ 1` and `pderiv i f ≠ 0` for some `i : Fin 2`, then `f` has at most
`d * (d - 1)` singular points in `L^2` for every field extension `L / k`. -/
theorem Irreducible.natCard_singularAffineZeros_le {k : Type*} [Field k] (L : Type*)
    [Field L] [Algebra k L] {f : MvPolynomial (Fin 2) k} (hf : _root_.Irreducible f)
    (hd : 1 ≤ f.totalDegree) {i : Fin 2} (hi : pderiv i f ≠ 0) :
    Nat.card {x : Fin 2 → L // aeval x f = 0 ∧ ∀ j : Fin 2, aeval x (pderiv j f) = 0} ≤
      f.totalDegree * (f.totalDegree - 1) := by
  have hrel := isRelPrime_pderiv_of_irreducible hf hd hi
  have : Finite {x : Fin 2 → L // aeval x f = 0 ∧ aeval x (pderiv i f) = 0} :=
    (IsRelPrime.finite_commonAffineZeros L hrel).to_subtype
  let incl : {x : Fin 2 → L // aeval x f = 0 ∧ ∀ j : Fin 2, aeval x (pderiv j f) = 0} →
      {x : Fin 2 → L // aeval x f = 0 ∧ aeval x (pderiv i f) = 0} :=
    fun x ↦ ⟨x.val, x.property.1, x.property.2 i⟩
  have hincl : Function.Injective incl := fun _ _ hxy ↦ Subtype.ext (congrArg (fun z ↦ z.val) hxy)
  exact (Nat.card_le_card_of_injective incl hincl).trans
    ((IsRelPrime.natCard_commonAffineZeros_le L hrel).trans
      (Nat.mul_le_mul_left _ (totalDegree_pderiv_le i f)))

end BezoutBounds

end MvPolynomial
end
