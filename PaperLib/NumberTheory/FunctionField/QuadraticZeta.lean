/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
public import PaperLib.NumberTheory.FunctionField.PolyDirichletL
public import PaperLib.NumberTheory.FunctionField.QuadraticField
public import PaperLib.NumberTheory.FunctionField.ZetaSeries

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Quadratic Function Field Zeta Polynomials and Kronecker $L$-Functions

Zeta-polynomial and $L$-function factorization theory for quadratic function fields
$K = \mathbb{F}_q(X)(\sqrt{D})$ over finite fields $\mathbb{F}_q$ ($2 \nmid q$, $D \in
\mathbb{F}_q[X]$ squarefree of positive degree):

1. **Finite-place splitting in $K = k(X, y)$ (`y ^ 2 = D`)**: ramification ($p \mid D$), complete
   splitting ($D \bmod p$ nonzero square), and inertia ($D \bmod p$ nonsquare), plus Euler's
   criterion bridge over $\mathbb{F}_q$.
2. **Kronecker evaluation, infinity symbol, and reciprocity sign**: `Polynomial.quadKroneckerEval`,
   `Polynomial.quadInftyChar`, `Polynomial.quadRecipSign`, `Polynomial.quadKroneckerLCoeff`,
   `Polynomial.quadKroneckerLPoly`, and `Polynomial.quadKroneckerL`, proving
   $\left(\frac{D}{B}\right)_2^{\mathbb{C}} = \epsilon(D)^{\deg B} \chi_D(B)$ for monic $B$.
3. **Point-count decomposition and zeta polynomial identity**: proves
   $N_r(K/\mathbb{F}_q) = q^r + 1 + \chi_D(\infty)^r + \sum_{d \mid r} d \sum_{\deg p = d}
   \left(\frac{D}{p}\right)_2^{r/d}$, rational point count at $r = 1$, and
   $(1 - \chi_D(\infty) T)\,L_{K/\mathbb{F}_q}(T) = L_{\mathrm{Kr}}(T, D)
   = L_{\mathrm{poly}}(\epsilon(D) T, \chi_D)$, plus exact degrees and three-regime forms.

## References

* Allysa Lumley, *Complex Moments and the distribution of Values of $L(1,\chi_D)$ over Function
  Fields with Applications to Class Numbers*, arXiv:1804.09847 (2018) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open IsDedekindDomain Polynomial UniqueFactorizationMonoid
open scoped BigOperators IntermediateField

private lemma two_dvd_card_sub_one_of_odd {k : Type*} [Field k] [Finite k]
    (hq : ¬ 2 ∣ Nat.card k) : 2 ∣ Nat.card k - 1 := by
  have := Finite.one_lt_card (α := k)
  have := Nat.mod_two_ne_zero.mp (mt Nat.dvd_of_mod_eq_zero hq); omega

private lemma two_ne_zero_of_odd_card_loc {k : Type*} [Field k] [Finite k]
    (hq : ¬ 2 ∣ Nat.card k) : (2 : k) ≠ 0 := by
  intro h2; let _ := Fintype.ofFinite k
  have hord : addOrderOf (1 : k) = 2 := (addOrderOf_eq_iff (by norm_num)).mpr
    ⟨by simpa [two_nsmul] using h2, fun m _ hm2 ↦ by interval_cases m; simp⟩
  exact hq (hord ▸ addOrderOf_dvd_natCard (1 : k))

/-! ### 1. Finite-place splitting in $K = k(X, y)$ (`y ^ 2 = D`) -/

namespace FunctionField

open TauCeti

section FiniteSplitting

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

private theorem irreducible_X_sq_sub_C_local {L : Type*} [Field L] {c : L}
    (hc : ¬ IsSquare c) : Irreducible (X ^ 2 - C c : L[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [Polynomial.natDegree_X_pow_sub_C]; decide) fun r hr ↦ hc ⟨r, ?_⟩
  rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
  simpa only [sq] using hr.symm

omit [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
private lemma two_ne_zero_residueField {k₀ F : Type*} [Field k₀] [Field F] [Algebra k₀ F]
    (h2 : (2 : k₀) ≠ 0) (P : Place k₀ F) : (2 : P.ResidueField) ≠ 0 := fun h ↦
  h2 ((algebraMap k₀ P.ResidueField).injective (by rw [map_ofNat, h, map_zero]))

private lemma isSquare_residue_ofPrime_iff {p D : k[X]} (hp : Irreducible p)
    (hmem : algebraMap k[X] (RatFunc k) D ∈
      (Place.ofPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hp)).integers) :
    (IsSquare (IsLocalRing.residue
        (Place.ofPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hp)).integers
        ⟨algebraMap k[X] (RatFunc k) D, hmem⟩) ↔
      IsSquare (Ideal.Quotient.mk (Ideal.span {p}) D)) ∧
    (IsLocalRing.residue
        (Place.ofPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hp)).integers
        ⟨algebraMap k[X] (RatFunc k) D, hmem⟩ = 0 ↔ p ∣ D) := by
  let Q := Place.ofPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hp)
  let eQ := (Ideal.quotientEquivAlgOfEq k (HeightOneSpectrum.ofIrreducible_asIdeal hp).symm).trans
    (Place.quotientAlgEquivResidueFieldOfPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hp))
  have he_eq : IsLocalRing.residue Q.integers ⟨algebraMap k[X] (RatFunc k) D, hmem⟩ =
      eQ (Ideal.Quotient.mk (Ideal.span {p}) D) := by
    rw [show (⟨algebraMap k[X] (RatFunc k) D, hmem⟩ : Q.integers) = algebraMap k[X] Q.integers D
      from Subtype.ext rfl, ← Place.algebraMap_residueField (P := Q)]
    simp only [Q, eQ, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
      Place.quotientAlgEquivResidueFieldOfPrime_mk]
  refine ⟨⟨fun h ↦ by rw [he_eq] at h; simpa using h.map eQ.symm.toRingHom,
    fun h ↦ by rw [he_eq]; exact h.map eQ.toRingHom⟩, ?_⟩
  rw [he_eq, map_eq_zero_iff eQ eQ.injective, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

omit [Algebra k K] [IsScalarTower k (RatFunc k) K] in
private lemma minpoly_ofPrime_eq {p D : k[X]} (hp : Irreducible p)
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) D)) :
    let P := Place.ofPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hp)
    ∃ hmem : algebraMap k[X] (RatFunc k) D ∈ P.integers,
      (X ^ 2 - C ⟨algebraMap k[X] (RatFunc k) D, hmem⟩ : P.integers[X]).map
        (algebraMap P.integers (RatFunc k)) = minpoly (RatFunc k) y := by
  intro P
  have hmem := Place.algebraMap_mem_integers_ofPrime k (RatFunc k)
    (HeightOneSpectrum.ofIrreducible hp) D
  have hrank := finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy
  have _ : FiniteDimensional (RatFunc k) K := Module.finite_of_finrank_pos (by omega)
  have hmin_y : minpoly (RatFunc k) y = X ^ 2 - C (algebraMap k[X] (RatFunc k) D) :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite _ y))
      (Polynomial.monic_X_pow_sub_C _ two_ne_zero) (minpoly.dvd (RatFunc k) y (by simp [hy]))
      (by rw [Polynomial.natDegree_X_pow_sub_C,
        ← IntermediateField.adjoin.finrank (IsIntegral.of_finite (RatFunc k) y), hgen,
        IntermediateField.finrank_top', hrank])).symm
  exact ⟨hmem, by rw [hmin_y]; simp [ValuationSubring.algebraMap_apply]⟩

/-- **Finite-place ramification in $K = k(X, y)$ (`y ^ 2 = D`)**: when `p` is irreducible and
`p ∣ D`, there is a unique place `Q` of `K` above `Place.adicOfIrreducible hp`, with
`Q.degree = p.natDegree` and `ramificationIdx (RatFunc k) Q = 2`. -/
theorem existsUnique_restrict_eq_adicOfIrreducible_of_dvd_sq_eq
    [Algebra.IsIntegral (RatFunc k) K] (h2 : (2 : k) ≠ 0) {D p : k[X]} (hD : Squarefree D)
    (hdeg : 0 < D.natDegree) (hp : Irreducible p) (hpd : p ∣ D) {y : K}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) D)) :
    ∃ Q : Place k K, Q.restrict k (RatFunc k) = Place.adicOfIrreducible hp ∧
      Q.degree = p.natDegree ∧ Place.ramificationIdx (RatFunc k) Q = 2 ∧
      ∀ Q' : Place k K, Q'.restrict k (RatFunc k) = Place.adicOfIrreducible hp → Q' = Q := by
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  have hK : IsFunctionField k K := isFunctionField_iff_functionField.mpr inferInstance
  have hrank := finrank_ratFunc_eq_two_of_sq_eq hD hdeg hgen hy
  obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional
    (IsFunctionField.ratFunc k) hK (Place.adicOfIrreducible hp)
  change Q.restrict k (RatFunc k) = Place.adicOfIrreducible hp at hQ
  have hram : Place.ramificationIdx (RatFunc k) Q = 2 := by
    have h1 : 1 < Place.ramificationIdx (RatFunc k) Q := by
      rw [Place.one_lt_ramificationIdx_iff_of_sq_eq h2 hD hgen hy Q, hQ]
      exact Or.inr ⟨p, hp, hpd, rfl⟩
    have := hrank ▸ Place.ramificationIdx_le_finrank (RatFunc k) Q; omega
  have htot : Q.IsTotallyRamified (RatFunc k) := by rw [Place.isTotallyRamified_iff, hram, hrank]
  refine ⟨Q, hQ, ?_, hram, fun Q' hQ' ↦ Place.eq_of_isTotallyRamified k (RatFunc k) htot
    (hQ'.trans hQ.symm)⟩
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k), hQ,
    Place.degree_adicOfIrreducible hp,
    Place.relativeDegree_eq_one_of_isTotallyRamified k (RatFunc k) htot, mul_one]

/-- **Finite-place splitting in $K = k(X, y)$ (`y ^ 2 = D`)**: when `p` is irreducible,
`¬ p ∣ D`, and `D mod p` is a square in `k[X] / (p)`, `Place.adicOfIrreducible hp` splits into
two distinct places `Q₁ ≠ Q₂` of `K`, each of degree `p.natDegree`. -/
theorem exists_two_restrict_eq_adicOfIrreducible_of_isSquare_sq_eq
    [Algebra.IsIntegral (RatFunc k) K] (h2 : (2 : k) ≠ 0) {D p : k[X]} (hD : Squarefree D)
    (hdeg : 0 < D.natDegree) (hp : Irreducible p) (hpnd : ¬ p ∣ D)
    (hsq : IsSquare (Ideal.Quotient.mk (Ideal.span {p}) D)) {y : K}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) D)) :
    ∃ Q₁ Q₂ : Place k K, Q₁ ≠ Q₂ ∧ Q₁.degree = p.natDegree ∧ Q₂.degree = p.natDegree ∧
      {Q : Place k K | Q.restrict k (RatFunc k) = Place.adicOfIrreducible hp} = {Q₁, Q₂} := by
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  set P := Place.ofPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hp)
  obtain ⟨hmem, hφ_min⟩ := minpoly_ofPrime_eq hp hD hdeg hgen hy
  obtain ⟨hsq_iff, h0_iff⟩ := isSquare_residue_ofPrime_iff hp hmem
  obtain ⟨r, hr_sq⟩ := hsq_iff.mpr hsq
  have hr_ne : r ≠ -r := fun h ↦ two_ne_zero_residueField h2 P ((mul_eq_zero.mp (show
    (2 : P.ResidueField) * r = 0 by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h)).resolve_right
      (fun hr0 ↦ mt h0_iff.mp hpnd (by rw [hr_sq, hr0, mul_zero])))
  let γ : Bool → P.ResidueField[X] := fun b ↦ if b then X - C r else X - C (-r)
  have hinj : Function.Injective γ := fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂ <;> first | rfl |
      exact False.elim (hr_ne (by simpa [γ] using congrArg (fun q ↦ q.coeff 0) h)) |
      exact False.elim (hr_ne (by simpa [γ] using (congrArg (fun q ↦ q.coeff 0) h).symm))
  have hprod : ∏ b : Bool, γ b =
      (X ^ 2 - C ⟨_, hmem⟩ : P.integers[X]).map (IsLocalRing.residue P.integers) := by
    rw [Fintype.prod_bool]; simp only [γ, ite_true, Bool.false_eq_true, ite_false,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [hr_sq]; simp only [map_mul, map_neg]; ring
  obtain ⟨f, hf⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := k)
    (IsFunctionField.ratFunc k) P hgen hφ_min
    (fun b ↦ by cases b <;> exact Polynomial.monic_X_sub_C _)
    (fun b ↦ by cases b <;> exact Polynomial.irreducible_X_sub_C _) hinj hprod
  have hP_eq : Place.adicOfIrreducible hp = P := Place.adicOfIrreducible_def hp
  have hP_deg : P.degree = p.natDegree := by rw [← hP_eq, Place.degree_adicOfIrreducible hp]
  refine ⟨(f true).val, (f false).val, fun h ↦ Bool.noConfusion (f.injective (Subtype.ext h)),
    by rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k),
        (f true).property, hP_deg,
      hf true]; simp [γ],
    by rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k),
        (f false).property, hP_deg,
      hf false]; simp [γ], ?_⟩
  ext Q; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hP_eq]
  refine ⟨fun hQ ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ (f true).property) (fun h ↦ h ▸
      (f false).property)⟩
  have hmem' := f.apply_symm_apply ⟨Q, hQ⟩
  cases hb : f.symm ⟨Q, hQ⟩ <;> [right; left] <;>
    · rw [hb] at hmem'; exact (congrArg Subtype.val hmem').symm

/-- **Finite-place inertia in $K = k(X, y)$ (`y ^ 2 = D`)**: when `p` is irreducible and
`D mod p` is not a square in `k[X] / (p)`, there is a unique place `Q` of `K` above
`Place.adicOfIrreducible hp`, of degree `2 * p.natDegree`. -/
theorem existsUnique_restrict_eq_adicOfIrreducible_of_not_isSquare_sq_eq
    [Algebra.IsIntegral (RatFunc k) K] (h2 : (2 : k) ≠ 0) {D p : k[X]} (hD : Squarefree D)
    (hdeg : 0 < D.natDegree) (hp : Irreducible p)
    (hnsq : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {p}) D)) {y : K}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) D)) :
    ∃ Q : Place k K, Q.restrict k (RatFunc k) = Place.adicOfIrreducible hp ∧
      Q.degree = 2 * p.natDegree ∧
      ∀ Q' : Place k K, Q'.restrict k (RatFunc k) = Place.adicOfIrreducible hp → Q' = Q := by
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  set P := Place.ofPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hp)
  obtain ⟨hmem, hφ_min⟩ := minpoly_ofPrime_eq hp hD hdeg hgen hy
  obtain ⟨hsq_iff, _⟩ := isSquare_residue_ofPrime_iff hp hmem
  set c' := IsLocalRing.residue P.integers ⟨_, hmem⟩
  let γ : Unit → P.ResidueField[X] := fun _ ↦ X ^ 2 - C c'
  have hprod : ∏ i : Unit, γ i =
      (X ^ 2 - C ⟨_, hmem⟩ : P.integers[X]).map (IsLocalRing.residue P.integers) := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton, γ,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, c']
  obtain ⟨f, hf⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := k)
    (IsFunctionField.ratFunc k) P hgen hφ_min
    (fun _ ↦ Polynomial.monic_X_pow_sub_C c' two_ne_zero)
    (fun _ ↦ irreducible_X_sq_sub_C_local (mt hsq_iff.mp hnsq)) (fun _ _ _ ↦ rfl) hprod
  have hP_eq : Place.adicOfIrreducible hp = P := Place.adicOfIrreducible_def hp
  have hP_deg : P.degree = p.natDegree := by rw [← hP_eq, Place.degree_adicOfIrreducible hp]
  refine ⟨(f ()).val, by rw [hP_eq]; exact (f ()).property, ?_, fun Q hQ ↦ ?_⟩
  · rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k), (f
      ()).property, hP_deg, hf ()]
    simp [mul_comm]
  · rw [hP_eq] at hQ; have hmem' := f.apply_symm_apply ⟨Q, hQ⟩
    rw [show f.symm ⟨Q, hQ⟩ = () from rfl] at hmem'; exact (congrArg Subtype.val hmem').symm

section FiniteEulerCriterion

variable [Finite k]

/-- Euler's criterion bridge: `D mod p` is a square in `k[X] / (p)` iff
`powerResidueSym 2 D p = 1`. -/
theorem isSquare_quotient_mk_iff_powerResidueSym_eq_one (hq : ¬ 2 ∣ Nat.card k)
    {D p : k[X]} (hpm : p.Monic) (hpi : Irreducible p) (hpnd : ¬ p ∣ D) :
    IsSquare (Ideal.Quotient.mk (Ideal.span {p}) D) ↔ powerResidueSym 2 D p = 1 := by
  rw [powerResidueSym_of_irreducible 2 D hpm hpi,
    primePowerResidueSym_eq_one_iff (two_dvd_card_sub_one_of_odd hq) hpm hpi hpnd]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, by simpa [sq] using hu.symm⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, by simpa [sq] using hu.symm⟩⟩

/-- **Finite-place splitting via `powerResidueSym` (split case)**. -/
theorem exists_two_restrict_eq_adicOfIrreducible_of_powerResidueSym_eq_one
    [Algebra.IsIntegral (RatFunc k) K] (hq : ¬ 2 ∣ Nat.card k) {D p : k[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) (hpm : p.Monic) (hpi : Irreducible p)
    (hsym : powerResidueSym 2 D p = 1) {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) D)) :
    ∃ Q₁ Q₂ : Place k K, Q₁ ≠ Q₂ ∧ Q₁.degree = p.natDegree ∧ Q₂.degree = p.natDegree ∧
      {Q : Place k K | Q.restrict k (RatFunc k) = Place.adicOfIrreducible hpi} = {Q₁, Q₂} := by
  have hpnd : ¬ p ∣ D := fun hdvd ↦ by
    rw [powerResidueSym_of_irreducible 2 D hpm hpi, primePowerResidueSym_of_dvd 2
      (two_dvd_card_sub_one_of_odd hq) hpm hpi hdvd] at hsym; exact zero_ne_one hsym
  exact exists_two_restrict_eq_adicOfIrreducible_of_isSquare_sq_eq
    (two_ne_zero_of_odd_card_loc hq) hD hdeg hpi hpnd
    ((isSquare_quotient_mk_iff_powerResidueSym_eq_one hq hpm hpi hpnd).mpr hsym) hgen hy

/-- **Finite-place inertia via `powerResidueSym` (inert case)**. -/
theorem existsUnique_restrict_eq_adicOfIrreducible_of_powerResidueSym_ne_one
    [Algebra.IsIntegral (RatFunc k) K] (hq : ¬ 2 ∣ Nat.card k) {D p : k[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) (hpm : p.Monic) (hpi : Irreducible p)
    (hpnd : ¬ p ∣ D) (hsym : powerResidueSym 2 D p ≠ 1) {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) K (algebraMap k[X] (RatFunc k) D)) :
    ∃ Q : Place k K, Q.restrict k (RatFunc k) = Place.adicOfIrreducible hpi ∧
      Q.degree = 2 * p.natDegree ∧
      ∀ Q' : Place k K, Q'.restrict k (RatFunc k) = Place.adicOfIrreducible hpi → Q' = Q :=
  existsUnique_restrict_eq_adicOfIrreducible_of_not_isSquare_sq_eq
    (two_ne_zero_of_odd_card_loc hq) hD hdeg hpi
    (mt (isSquare_quotient_mk_iff_powerResidueSym_eq_one hq hpm hpi hpnd).mp hsym) hgen hy

end FiniteEulerCriterion

end FiniteSplitting

end FunctionField

/-! ### 2. Quadratic Kronecker Character, Infinity Symbol, and Reciprocity Sign -/

namespace Polynomial

section KroneckerDefs

variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma quad_ite_mul (hq : ¬ 2 ∣ Nat.card Fq) {x y : Fq}
    (hx : x = 0 ∨ x ^ 2 = 1) (hy : y = 0 ∨ y ^ 2 = 1) :
    let _ := Classical.decEq Fq
    (if x * y = 0 then (0 : ℂ) else if x * y = 1 then 1 else -1) =
      (if x = 0 then (0 : ℂ) else if x = 1 then 1 else -1) *
        (if y = 0 then (0 : ℂ) else if y = 1 then 1 else -1) := by
  classical
  have h1ne : (1 : Fq) ≠ -1 := fun h ↦ two_ne_zero_of_odd_card_loc hq (by
    rw [← one_add_one_eq_two]; nth_rw 2 [h]; exact add_neg_cancel 1)
  rcases hx with rfl | hx1; · simp
  rcases hy with rfl | hy1; · simp
  rcases sq_eq_one_iff.mp hx1 with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hy1 with rfl | rfl <;> simp [h1ne.symm]

/-- The quadratic Kronecker symbol $\left(\frac{D}{B}\right)_2^{\mathbb{C}} \in \{0, 1, -1\}$. -/
noncomputable def quadKroneckerEval (D B : Fq[X]) : ℂ := by
  classical exact if ¬ 2 ∣ Nat.card Fq ∧ B ≠ 0 then
    if powerResidueSym 2 D (C B.leadingCoeff⁻¹ * B) = 0 then 0
    else if powerResidueSym 2 D (C B.leadingCoeff⁻¹ * B) = 1 then 1 else -1 else 0

lemma quadKroneckerEval_def (D B : Fq[X]) :
    quadKroneckerEval D B = let _ := Classical.decEq Fq
      if ¬ 2 ∣ Nat.card Fq ∧ B ≠ 0 then
        if powerResidueSym 2 D (C B.leadingCoeff⁻¹ * B) = 0 then 0
        else if powerResidueSym 2 D (C B.leadingCoeff⁻¹ * B) = 1 then 1 else -1 else 0 := by
  classical rfl

private lemma quadKroneckerEval_of_ne_zero (hq : ¬ 2 ∣ Nat.card Fq) (D : Fq[X]) {B : Fq[X]}
    (hB : B ≠ 0) : quadKroneckerEval D B = let _ := Classical.decEq Fq
      if powerResidueSym 2 D (C B.leadingCoeff⁻¹ * B) = 0 then 0
      else if powerResidueSym 2 D (C B.leadingCoeff⁻¹ * B) = 1 then 1 else -1 := by
  classical simp [quadKroneckerEval, hq, hB]

@[simp, grind =] lemma quadKroneckerEval_zero_right (D : Fq[X]) : quadKroneckerEval D 0 = 0 := by
  classical simp [quadKroneckerEval]

theorem quadKroneckerEval_of_monic (hq : ¬ 2 ∣ Nat.card Fq) (D : Fq[X]) {B : Fq[X]}
    (hBm : B.Monic) : quadKroneckerEval D B = let _ := Classical.decEq Fq
      if powerResidueSym 2 D B = 0 then 0 else if powerResidueSym 2 D B = 1 then 1 else -1 := by
  classical
  rw [quadKroneckerEval_of_ne_zero hq D hBm.ne_zero, hBm.leadingCoeff, inv_one, map_one, one_mul]

@[simp, grind =] theorem quadKroneckerEval_one_right (hq : ¬ 2 ∣ Nat.card Fq) (D : Fq[X]) :
    quadKroneckerEval D 1 = 1 := by
  classical rw [quadKroneckerEval_of_monic hq D monic_one, powerResidueSym_one_right]; simp

theorem quadKroneckerEval_mul_right (hq : ¬ 2 ∣ Nat.card Fq) (D B₁ B₂ : Fq[X]) :
    quadKroneckerEval D (B₁ * B₂) = quadKroneckerEval D B₁ * quadKroneckerEval D B₂ := by
  classical
  by_cases h1 : B₁ = 0; · subst h1; simp
  by_cases h2 : B₂ = 0; · subst h2; simp
  have hm1 : (C B₁.leadingCoeff⁻¹ * B₁).Monic := by
    rw [mul_comm]; exact monic_mul_leadingCoeff_inv h1
  have hm2 : (C B₂.leadingCoeff⁻¹ * B₂).Monic := by
    rw [mul_comm]; exact monic_mul_leadingCoeff_inv h2
  have hB12 : C (B₁ * B₂).leadingCoeff⁻¹ * (B₁ * B₂) =
      (C B₁.leadingCoeff⁻¹ * B₁) * (C B₂.leadingCoeff⁻¹ * B₂) := by
    rw [leadingCoeff_mul, mul_inv, map_mul]; ring
  rw [quadKroneckerEval_of_ne_zero hq D (mul_ne_zero h1 h2), quadKroneckerEval_of_ne_zero hq D h1,
    quadKroneckerEval_of_ne_zero hq D h2, hB12, powerResidueSym_mul_right 2 hm1 hm2]
  have hsq : ∀ {B : Fq[X]}, B.Monic →
      powerResidueSym 2 D B = 0 ∨ powerResidueSym 2 D B ^ 2 = 1 := fun {B} hB ↦ by
    by_cases hcop : IsCoprime D B
    · exact Or.inr (powerResidueSym_pow_eq_one (two_dvd_card_sub_one_of_odd hq) hB hcop)
    · exact Or.inl ((powerResidueSym_eq_zero_iff (two_dvd_card_sub_one_of_odd hq) hB D).mpr hcop)
  exact quad_ite_mul hq (hsq hm1) (hsq hm2)

theorem quadKroneckerEval_pow_right (hq : ¬ 2 ∣ Nat.card Fq) (D B : Fq[X]) (n : ℕ) :
    quadKroneckerEval D (B ^ n) = quadKroneckerEval D B ^ n := by
  induction n with
  | zero => simp [quadKroneckerEval_one_right hq]
  | succ n ih => rw [pow_succ, quadKroneckerEval_mul_right hq, ih, pow_succ]

theorem quadKroneckerEval_eq_zero_iff (hq : ¬ 2 ∣ Nat.card Fq) (D : Fq[X]) {B : Fq[X]}
    (hB : B ≠ 0) : quadKroneckerEval D B = 0 ↔ ¬ IsCoprime D B := by
  classical
  have hBm : (C B.leadingCoeff⁻¹ * B).Monic := by
    rw [mul_comm]; exact monic_mul_leadingCoeff_inv hB
  have hcop_iff : IsCoprime D (C B.leadingCoeff⁻¹ * B) ↔ IsCoprime D B :=
    ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b * C B.leadingCoeff⁻¹, by linear_combination hab⟩,
      fun ⟨a, b, hab⟩ ↦ ⟨a, b * C B.leadingCoeff, by
        calc a * D + b * C B.leadingCoeff * (C B.leadingCoeff⁻¹ * B)
            = a * D + b * ((C B.leadingCoeff * C B.leadingCoeff⁻¹) * B) := by ring
          _ = 1 := by
            rw [← C.map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hB), C_1, one_mul, hab]⟩⟩
  rw [quadKroneckerEval_of_ne_zero hq D hB, ← hcop_iff,
    ← powerResidueSym_eq_zero_iff (two_dvd_card_sub_one_of_odd hq) hBm D]
  split_ifs with h0 h1 <;> simp [h0]

theorem quadKroneckerEval_of_irreducible_dvd (hq : ¬ 2 ∣ Nat.card Fq) (D : Fq[X]) {P : Fq[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hPD : P ∣ D) : quadKroneckerEval D P = 0 := by
  rw [quadKroneckerEval_eq_zero_iff hq D hPm.ne_zero]
  exact fun hcop ↦ hPi.not_isUnit (hcop.symm.isUnit_of_dvd' (dvd_refl P) hPD)

theorem quadKroneckerEval_of_irreducible_isSquare (hq : ¬ 2 ∣ Nat.card Fq) (D : Fq[X])
    {P : Fq[X]} (hPm : P.Monic) (hPi : Irreducible P) (hPnd : ¬ P ∣ D)
    (hsq : IsSquare (Ideal.Quotient.mk (Ideal.span {P}) D)) : quadKroneckerEval D P = 1 := by
  classical
  have hsym := (FunctionField.isSquare_quotient_mk_iff_powerResidueSym_eq_one hq hPm hPi hPnd).mp
    hsq
  rw [quadKroneckerEval_of_monic hq D hPm, hsym, ite_eq_right one_ne_zero, ite_eq_left rfl]

theorem quadKroneckerEval_of_irreducible_not_isSquare (hq : ¬ 2 ∣ Nat.card Fq) (D : Fq[X])
    {P : Fq[X]} (hPm : P.Monic) (hPi : Irreducible P) (hPnd : ¬ P ∣ D)
    (hnsq : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {P}) D)) : quadKroneckerEval D P = -1 := by
  classical
  have hne0 := (powerResidueSym_ne_zero_iff (two_dvd_card_sub_one_of_odd hq) hPm D).mpr
    (hPi.coprime_iff_not_dvd.mpr hPnd).symm
  have hne1 : powerResidueSym 2 D P ≠ 1 :=
    mt (FunctionField.isSquare_quotient_mk_iff_powerResidueSym_eq_one hq hPm hPi hPnd).mpr hnsq
  rw [quadKroneckerEval_of_monic hq D hPm, ite_eq_right hne0, ite_eq_right hne1]

/-- Evaluation of `quadKroneckerEval D (X - C a)` at linear factors. -/
theorem quadKroneckerEval_X_sub_C (hq : ¬ 2 ∣ Nat.card Fq) (D : Fq[X]) (a : Fq) :
    quadKroneckerEval D (X - C a) = let _ := Classical.decEq Fq
      if D.eval a = 0 then 0 else if (D.eval a) ^ ((Nat.card Fq - 1) / 2) = 1 then 1 else -1 := by
  classical
  have hd2 := two_dvd_card_sub_one_of_odd hq
  have hpos : 0 < (Nat.card Fq - 1) / 2 := div_pos_of_dvd_card_sub_one hd2
  rw [quadKroneckerEval_of_monic hq D (monic_X_sub_C a), powerResidueSym_X_sub_C_right hd2 D a]
  by_cases ha : D.eval a = 0 <;> simp [ha, hpos.ne']

/-- The quadratic character at infinity $\chi_D(\infty) \in \{1, -1, 0\} \subset \mathbb{C}$. -/
noncomputable def quadInftyChar (D : Fq[X]) : ℂ := by
  classical exact if Even D.natDegree then if IsSquare D.leadingCoeff then 1 else -1 else 0

omit [Finite Fq] in
lemma quadInftyChar_def (D : Fq[X]) :
    quadInftyChar D = let _ := Classical.propDecidable (IsSquare D.leadingCoeff)
      if Even D.natDegree then if IsSquare D.leadingCoeff then 1 else -1 else 0 := by
  classical unfold quadInftyChar; congr 1

omit [Finite Fq] in
@[simp] theorem quadInftyChar_of_real {D : Fq[X]} (heven : Even D.natDegree)
    (hsq : IsSquare D.leadingCoeff) : quadInftyChar D = 1 := by
  classical simp [quadInftyChar, heven, hsq]

omit [Finite Fq] in
@[simp] theorem quadInftyChar_of_inert {D : Fq[X]} (heven : Even D.natDegree)
    (hnsq : ¬ IsSquare D.leadingCoeff) : quadInftyChar D = -1 := by
  classical simp [quadInftyChar, heven, hnsq]

omit [Finite Fq] in
@[simp] theorem quadInftyChar_of_odd {D : Fq[X]} (hodd : Odd D.natDegree) :
    quadInftyChar D = 0 := by
  classical simp [quadInftyChar, Nat.not_even_iff_odd.mpr hodd]

/-- The quadratic reciprocity sign $\epsilon(D) = (-1)^{\frac{q-1}{2}\deg D}
\mathrm{lc}(D)^{\frac{q-1}{2}} \in \{1, -1\} \subset \mathbb{C}$. -/
noncomputable def quadRecipSign (D : Fq[X]) : ℂ := by
  classical exact if ¬ 2 ∣ Nat.card Fq ∧ D ≠ 0 then
    if (-1 : Fq) ^ (((Nat.card Fq - 1) / 2) * D.natDegree) *
        D.leadingCoeff ^ ((Nat.card Fq - 1) / 2) = 1 then 1 else -1 else 1

omit [Finite Fq] in
lemma quadRecipSign_def (D : Fq[X]) :
    quadRecipSign D = let _ := Classical.decEq Fq
      if ¬ 2 ∣ Nat.card Fq ∧ D ≠ 0 then
        if (-1 : Fq) ^ (((Nat.card Fq - 1) / 2) * D.natDegree) *
            D.leadingCoeff ^ ((Nat.card Fq - 1) / 2) = 1 then 1 else -1 else 1 := by
  classical rfl

omit [Finite Fq] in
theorem quadRecipSign_eq_one_or_neg_one (D : Fq[X]) :
    quadRecipSign D = 1 ∨ quadRecipSign D = -1 := by
  classical rw [quadRecipSign_def]; split_ifs <;> simp

omit [Finite Fq] in
@[simp] theorem quadRecipSign_sq (D : Fq[X]) : quadRecipSign D ^ 2 = 1 := by
  rcases quadRecipSign_eq_one_or_neg_one D with h | h <;> rw [h] <;> norm_num

omit [Finite Fq] in
private lemma neg_one_pow_mul_even {R : Type*} [Ring R] (a : ℕ) {n : ℕ} (hn : Even n) :
    (-1 : R) ^ (a * n) = 1 := by
  obtain ⟨m, hm⟩ := hn
  rw [show a * n = 2 * (a * m) by rw [hm]; ring, pow_mul, neg_one_sq, one_pow]

@[simp] theorem quadRecipSign_of_real (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : D ≠ 0)
    (heven : Even D.natDegree) (hsq : IsSquare D.leadingCoeff) : quadRecipSign D = 1 := by
  classical
  have h2 := (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one
    (two_dvd_card_sub_one_of_odd hq) (leadingCoeff_ne_zero.mpr hD)).mp
      (let ⟨r, hr⟩ := hsq; ⟨r, by simpa [sq] using hr.symm⟩)
  rw [quadRecipSign_def, ite_eq_left ⟨hq, hD⟩, neg_one_pow_mul_even _ heven, h2, mul_one,
    ite_eq_left rfl]

@[simp] theorem quadRecipSign_of_inert (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : D ≠ 0)
    (heven : Even D.natDegree) (hnsq : ¬ IsSquare D.leadingCoeff) : quadRecipSign D = -1 := by
  classical
  have h2 : D.leadingCoeff ^ ((Nat.card Fq - 1) / 2) ≠ 1 := fun h ↦ by
    obtain ⟨r, hr⟩ := (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one
      (two_dvd_card_sub_one_of_odd hq) (leadingCoeff_ne_zero.mpr hD)).mpr h
    exact hnsq ⟨r, by simpa [sq] using hr.symm⟩
  rw [quadRecipSign_def, ite_eq_left ⟨hq, hD⟩, neg_one_pow_mul_even _ heven, one_mul,
    ite_eq_right h2]

/-- **Master quadratic reciprocity bridge**: for odd-characteristic `Fq`, `D ≠ 0`, and monic
`B : Fq[X]`, $\left(\frac{D}{B}\right)_2^{\mathbb{C}} = \epsilon(D)^{\deg B} \chi_D(B)$. -/
theorem quadKroneckerEval_eq_pow_mul_dirichletEval (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]}
    (hD : D ≠ 0) {B : Fq[X]} (hBm : B.Monic) :
    quadKroneckerEval D B =
      quadRecipSign D ^ B.natDegree * dirichletEval (quadDirichletChar D) B := by
  classical
  have hd2 := two_dvd_card_sub_one_of_odd hq
  let D₀ := C D.leadingCoeff⁻¹ * D
  have hD₀ : D₀.Monic := by dsimp only [D₀]; rw [mul_comm]; exact monic_mul_leadingCoeff_inv hD
  have hD_eq : D = C D.leadingCoeff * D₀ := by
    dsimp only [D₀]
    rw [← mul_assoc, ← C.map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hD), C_1, one_mul]
  let s : Fq := (-1 : Fq) ^ (((Nat.card Fq - 1) / 2) * D.natDegree) *
    D.leadingCoeff ^ ((Nat.card Fq - 1) / 2)
  have hs_sq : s ^ 2 = 1 := by
    have h1 : ((-1 : Fq) ^ (((Nat.card Fq - 1) / 2) * D.natDegree)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
    have h2 : (D.leadingCoeff ^ ((Nat.card Fq - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hd2]
      let _ := Fintype.ofFinite Fq; rw [Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one _ (leadingCoeff_ne_zero.mpr hD)
    dsimp only [s]; rw [mul_pow, h1, h2, one_mul]
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hs_sq; exact zero_ne_one hs_sq
  have hsym : powerResidueSym 2 D B = s ^ B.natDegree * powerResidueSym 2 B D₀ := by
    nth_rw 1 [hD_eq]; rw [powerResidueSym_mul_left hd2 hBm,
      powerResidueSym_C_left hd2 hBm (leadingCoeff_ne_zero.mpr hD),
      powerResidueSym_quadratic_reciprocity hq hD₀ hBm,
      natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hD))]
    have h1pow : (-1 : Fq) ^ (((Nat.card Fq - 1) / 2) * D.natDegree * B.natDegree) =
        (-1 : Fq) ^ (((Nat.card Fq - 1) / 2) * B.natDegree * D.natDegree) := by congr 1; ring
    dsimp only [s]; rw [mul_pow, ← pow_mul, ← pow_mul, h1pow]; ring
  have h1ne : (1 : Fq) ≠ -1 := fun h ↦ two_ne_zero_of_odd_card_loc hq (by
    rw [← one_add_one_eq_two]; nth_rw 2 [h]; exact add_neg_cancel 1)
  have hsign_eq : quadRecipSign D ^ B.natDegree = if s ^ B.natDegree = 1 then (1 : ℂ) else -1 := by
    rw [quadRecipSign_def, ite_eq_left ⟨hq, hD⟩]
    change (if s = 1 then (1 : ℂ) else -1) ^ B.natDegree = _
    rcases sq_eq_one_iff.mp hs_sq with hs1 | hs1; · simp [hs1]
    simp only [hs1]; rcases Nat.even_or_odd B.natDegree with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show B.natDegree = 2 * m by omega]; simp [pow_mul]
    · simp [hm, pow_add, pow_mul, h1ne.symm]
  rw [quadKroneckerEval_of_monic hq D hBm, quadDirichletChar_eval hq hD B, hsym]
  change (if s ^ B.natDegree * powerResidueSym 2 B D₀ = 0 then (0 : ℂ)
    else if s ^ B.natDegree * powerResidueSym 2 B D₀ = 1 then 1 else -1) =
    quadRecipSign D ^ B.natDegree * (if powerResidueSym 2 B D₀ = 0 then (0 : ℂ)
      else if powerResidueSym 2 B D₀ = 1 then 1 else -1)
  rw [hsign_eq]
  by_cases hcop : IsCoprime B D₀
  · have hb_sq := powerResidueSym_pow_eq_one hd2 hD₀ hcop
    have hb_ne := (powerResidueSym_ne_zero_iff hd2 hD₀ B).mpr hcop
    rw [ite_eq_right (mul_ne_zero (pow_ne_zero _ hs_ne) hb_ne), ite_eq_right hb_ne]
    rcases sq_eq_one_iff.mp (show (s ^ B.natDegree) ^ 2 = 1 by
        rw [← pow_mul, mul_comm, pow_mul, hs_sq, one_pow]) with hsp1 | hsp1 <;>
      rcases sq_eq_one_iff.mp hb_sq with hb1 | hb1 <;> simp [hsp1, hb1, h1ne.symm]
  · simp [(powerResidueSym_eq_zero_iff hd2 hD₀ B).mpr hcop]

theorem quadKroneckerEval_eq_dirichletEval_of_real (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]}
    (hD : D ≠ 0) (heven : Even D.natDegree) (hsq : IsSquare D.leadingCoeff) {B : Fq[X]}
    (hBm : B.Monic) : quadKroneckerEval D B = dirichletEval (quadDirichletChar D) B := by
  rw [quadKroneckerEval_eq_pow_mul_dirichletEval hq hD hBm,
    quadRecipSign_of_real hq hD heven hsq, one_pow, one_mul]

/-- Degree-`k` Kronecker $L$-series coefficient. -/
noncomputable def quadKroneckerLCoeff (D : Fq[X]) (k : ℕ) : ℂ :=
  ∑ f ∈ monicPolysOfNatDegree Fq k, quadKroneckerEval D f

lemma quadKroneckerLCoeff_def (D : Fq[X]) (k : ℕ) :
    quadKroneckerLCoeff D k = ∑ f ∈ monicPolysOfNatDegree Fq k, quadKroneckerEval D f := rfl

theorem quadKroneckerLCoeff_eq_pow_mul_dirichletLCoeff (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]}
    (hD : D ≠ 0) (k : ℕ) :
    quadKroneckerLCoeff D k = quadRecipSign D ^ k * dirichletLCoeff (quadDirichletChar D) k := by
  rw [quadKroneckerLCoeff_def, dirichletLCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  obtain ⟨hfm, hfd⟩ := (mem_monicPolysOfNatDegree k).mp hf
  rw [quadKroneckerEval_eq_pow_mul_dirichletEval hq hD hfm, hfd]

theorem quadKroneckerLCoeff_eq_zero_of_le (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]}
    (hD : Squarefree D) (hdeg : 1 ≤ D.natDegree) {k : ℕ} (hk : D.natDegree ≤ k) :
    quadKroneckerLCoeff D k = 0 := by
  rw [quadKroneckerLCoeff_eq_pow_mul_dirichletLCoeff hq hD.ne_zero k,
    dirichletLCoeff_eq_zero_of_ne_one hD.ne_zero (quadDirichletChar_ne_one_of_squarefree hq hD hdeg)
      hk, mul_zero]

/-- Quadratic Kronecker $L$-polynomial $\sum_{k = 0}^{\deg D - 1} c_k(D) u^k \in \mathbb{C}[u]$. -/
noncomputable def quadKroneckerLPoly (D : Fq[X]) : Polynomial ℂ :=
  ∑ k ∈ Finset.range D.natDegree, monomial k (quadKroneckerLCoeff D k)

lemma quadKroneckerLPoly_def (D : Fq[X]) :
    quadKroneckerLPoly D = ∑ k ∈ Finset.range D.natDegree, monomial k (quadKroneckerLCoeff D k) :=
  rfl

@[simp, grind =] lemma coeff_quadKroneckerLPoly (D : Fq[X]) (k : ℕ) :
    (quadKroneckerLPoly D).coeff k = if k < D.natDegree then quadKroneckerLCoeff D k else 0 := by
  rw [quadKroneckerLPoly_def, finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]

private lemma comp_C_mul_X_coeff_local {R : Type*} [CommRing R] (P : Polynomial R) (α : R)
    (k : ℕ) : (P.comp (C α * X)).coeff k = α ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with hnk; · subst hnk; ring
    · simp

theorem quadKroneckerLPoly_eq_comp_dirichletCharLPoly (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]}
    (hD : D ≠ 0) :
    quadKroneckerLPoly D =
      (dirichletCharLPoly (quadDirichletChar D)).comp (C (quadRecipSign D) * X) := by
  ext k; rw [coeff_quadKroneckerLPoly, comp_C_mul_X_coeff_local, coeff_dirichletCharLPoly]
  split_ifs with hk; · exact quadKroneckerLCoeff_eq_pow_mul_dirichletLCoeff hq hD k
  · simp

theorem quadKroneckerLPoly_eq_dirichletCharLPoly_of_real (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]}
    (hD : D ≠ 0) (heven : Even D.natDegree) (hsq : IsSquare D.leadingCoeff) :
    quadKroneckerLPoly D = dirichletCharLPoly (quadDirichletChar D) := by
  rw [quadKroneckerLPoly_eq_comp_dirichletCharLPoly hq hD,
    quadRecipSign_of_real hq hD heven hsq, map_one, one_mul, comp_X]

/-- Analytic Kronecker $L$-function $L_{\mathrm{Kr}}(s, D) = \sum_{k=0}^\infty c_k(D) q^{-ks}$. -/
noncomputable def quadKroneckerL (D : Fq[X]) (s : ℂ) : ℂ :=
  ∑' k : ℕ, quadKroneckerLCoeff D k * (Nat.card Fq : ℂ) ^ (-(k : ℂ) * s)

theorem quadKroneckerL_def (D : Fq[X]) (s : ℂ) :
    quadKroneckerL D s = ∑' k : ℕ, quadKroneckerLCoeff D k * (Nat.card Fq : ℂ) ^ (-(k : ℂ) * s) :=
  rfl

theorem quadKroneckerL_eq_eval (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D)
    (hdeg : 1 ≤ D.natDegree) (s : ℂ) :
    quadKroneckerL D s = (quadKroneckerLPoly D).eval ((Nat.card Fq : ℂ) ^ (-s)) := by
  have hq0 : (Nat.card Fq : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [quadKroneckerL_def, tsum_eq_sum (s := Finset.range D.natDegree) fun k hk ↦ by
    rw [quadKroneckerLCoeff_eq_zero_of_le hq hD hdeg (not_lt.mp (Finset.mem_range.not.mp hk)),
      zero_mul], quadKroneckerLPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, eval_monomial, Complex.cpow_def_of_ne_zero hq0,
    Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_natCast_mul]; congr 2; ring

theorem quadKroneckerL_eq_dirichletL_of_real (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]}
    (hD : Squarefree D) (hdeg : 1 ≤ D.natDegree) (heven : Even D.natDegree)
    (hsq : IsSquare D.leadingCoeff) (s : ℂ) :
    quadKroneckerL D s = dirichletL (quadDirichletChar D) s := by
  rw [quadKroneckerL_eq_eval hq hD hdeg s,
    quadKroneckerLPoly_eq_dirichletCharLPoly_of_real hq hD.ne_zero heven hsq,
    ← dirichletL_eq_eval hD.ne_zero (quadDirichletChar_ne_one_of_squarefree hq hD hdeg) s]

end KroneckerDefs

end Polynomial

/-! ### 3. Point-Count Decomposition and Zeta Polynomial Identity -/

namespace FunctionField

open TauCeti

section ZetaIdentity

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq (RatFunc Fq) K]

omit [Finite Fq] in
private lemma filter_restrict_eq_singleton [Algebra.IsIntegral (RatFunc Fq) K]
    [DecidableEq (Place Fq (RatFunc Fq))] (S_K : Finset (Place Fq K)) {r : ℕ}
    (hSK : ∀ Q : Place Fq K, Q ∈ S_K ↔ Q.degree ∣ r) {P : Place Fq (RatFunc Fq)}
    {Q₀ : Place Fq K} (hres : Q₀.restrict Fq (RatFunc Fq) = P)
    (huniq : ∀ Q : Place Fq K, Q.restrict Fq (RatFunc Fq) = P → Q = Q₀) (hdvd : Q₀.degree ∣ r) :
    S_K.filter (fun Q ↦ Q.restrict Fq (RatFunc Fq) = P) = {Q₀} := by
  ext Q; rw [Finset.mem_filter, hSK, Finset.mem_singleton]
  exact ⟨fun h ↦ huniq Q h.2, fun h ↦ by subst h; exact ⟨hdvd, hres⟩⟩

omit [Finite Fq] in
private lemma filter_restrict_eq_empty [Algebra.IsIntegral (RatFunc Fq) K]
    [DecidableEq (Place Fq (RatFunc Fq))] (S_K : Finset (Place Fq K)) {r : ℕ}
    (hSK : ∀ Q : Place Fq K, Q ∈ S_K ↔ Q.degree ∣ r) {P : Place Fq (RatFunc Fq)}
    {Q₀ : Place Fq K} (huniq : ∀ Q : Place Fq K, Q.restrict Fq (RatFunc Fq) = P → Q = Q₀)
    (hndvd : ¬ Q₀.degree ∣ r) :
    S_K.filter (fun Q ↦ Q.restrict Fq (RatFunc Fq) = P) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro Q hQ; rw [Finset.mem_filter, hSK] at hQ; exact hndvd (huniq Q hQ.2 ▸ hQ.1)

omit [Finite Fq] in
private lemma filter_restrict_sum_pair [Algebra.IsIntegral (RatFunc Fq) K]
    [DecidableEq (Place Fq (RatFunc Fq))] (S_K : Finset (Place Fq K)) {r : ℕ}
    (hSK : ∀ Q : Place Fq K, Q ∈ S_K ↔ Q.degree ∣ r) {P : Place Fq (RatFunc Fq)}
    {Q₁ Q₂ : Place Fq K} (hne : Q₁ ≠ Q₂)
    (hset : {Q : Place Fq K | Q.restrict Fq (RatFunc Fq) = P} = {Q₁, Q₂})
    (hd1 : Q₁.degree ∣ r) (hd2 : Q₂.degree ∣ r) :
    ∑ Q ∈ S_K.filter (fun Q ↦ Q.restrict Fq (RatFunc Fq) = P), (Q.degree : ℂ) =
      Q₁.degree + Q₂.degree := by
  classical
  have hfilt : S_K.filter (fun Q ↦ Q.restrict Fq (RatFunc Fq) = P) = {Q₁, Q₂} := by
    ext Q; rw [Finset.mem_filter, hSK, Finset.mem_insert, Finset.mem_singleton]
    have hmem := Set.ext_iff.mp hset Q
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact ⟨fun ⟨_, hr⟩ ↦ hmem.mp hr, fun h ↦ h.elim
      (fun h ↦ by subst h; exact ⟨hd1, hmem.mpr (Or.inl rfl)⟩)
      (fun h ↦ by subst h; exact ⟨hd2, hmem.mpr (Or.inr rfl)⟩)⟩
  rw [hfilt, Finset.sum_pair hne]

private lemma neg_one_pow_odd_loc {n : ℕ} (hn : ¬ 2 ∣ n) : (-1 : ℂ) ^ n = -1 := by
  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn)
  rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]

private lemma neg_one_pow_even_loc {n : ℕ} (hn : 2 ∣ n) : (-1 : ℂ) ^ n = 1 := by
  obtain ⟨m, hm⟩ := hn; rw [hm, pow_mul, neg_one_sq, one_pow]

private lemma fiber_sum_infty_eq (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D)
    (hdeg : 0 < D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    {r : ℕ} (hr : 1 ≤ r) (S_K : Finset (Place Fq K))
    (hSK : ∀ Q : Place Fq K, Q ∈ S_K ↔ Q.degree ∣ r) [DecidableEq (Place Fq (RatFunc Fq))] :
    let _ := (finiteDimensional_and_isSeparable_of_sq_eq (two_ne_zero_of_odd_card_loc hq) hD
      hdeg hgen hy).1
    let _ : Algebra.IsIntegral (RatFunc Fq) K := Algebra.IsIntegral.of_finite (RatFunc Fq) K
    ∑ Q ∈ S_K.filter (fun Q ↦ Q.restrict Fq (RatFunc Fq) = Place.infty Fq), (Q.degree : ℂ) =
      1 + Polynomial.quadInftyChar D ^ r := by
  dsimp only; have h2 := two_ne_zero_of_odd_card_loc hq
  have _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy).1
  have _ : Algebra.IsIntegral (RatFunc Fq) K := Algebra.IsIntegral.of_finite (RatFunc Fq) K
  rcases Nat.even_or_odd D.natDegree with heven | hodd
  · by_cases hsq : IsSquare D.leadingCoeff
    · obtain ⟨Q₁, Q₂, hne, hd1, hd2, hset⟩ :=
        Place.exists_two_restrict_eq_infty_of_real_sq_eq h2 hD hdeg heven hsq hgen hy
      rw [Polynomial.quadInftyChar_of_real heven hsq, one_pow,
        filter_restrict_sum_pair S_K hSK hne hset (hd1 ▸ one_dvd r) (hd2 ▸ one_dvd r), hd1, hd2]
      norm_num
    · rw [Polynomial.quadInftyChar_of_inert heven hsq]
      obtain ⟨Q₀, hres₀, hd₀, huniq⟩ :=
        Place.existsUnique_restrict_eq_infty_of_inert_sq_eq h2 hD hdeg heven hsq hgen hy
      by_cases h2r : 2 ∣ r
      · rw [filter_restrict_eq_singleton S_K hSK hres₀ huniq (hd₀ ▸ h2r),
          Finset.sum_singleton, hd₀, neg_one_pow_even_loc h2r]; norm_num
      · rw [filter_restrict_eq_empty S_K hSK huniq (hd₀ ▸ h2r), Finset.sum_empty,
          neg_one_pow_odd_loc h2r, add_neg_cancel]
  · obtain ⟨Q₀, hres₀, hd₀, huniq⟩ :=
      Place.existsUnique_restrict_eq_infty_of_ramified_sq_eq hodd hgen hy
    rw [Polynomial.quadInftyChar_of_odd hodd, zero_pow (by omega : r ≠ 0), add_zero,
      filter_restrict_eq_singleton S_K hSK hres₀ huniq (hd₀ ▸ one_dvd r),
      Finset.sum_singleton, hd₀, Nat.cast_one]

private lemma fiber_sum_adic_eq (hq : ¬ 2 ∣ Nat.card Fq) {D p : Fq[X]} (hD : Squarefree D)
    (hdeg : 0 < D.natDegree) (hpm : p.Monic) (hpi : Irreducible p) {y : K}
    (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    {r : ℕ} (hr : 1 ≤ r) (hdvd : p.natDegree ∣ r) (S_K : Finset (Place Fq K))
    (hSK : ∀ Q : Place Fq K, Q ∈ S_K ↔ Q.degree ∣ r) [DecidableEq (Place Fq (RatFunc Fq))] :
    let _ := (finiteDimensional_and_isSeparable_of_sq_eq (two_ne_zero_of_odd_card_loc hq) hD
      hdeg hgen hy).1
    let _ : Algebra.IsIntegral (RatFunc Fq) K := Algebra.IsIntegral.of_finite (RatFunc Fq) K
    ∑ Q ∈ S_K.filter (fun Q ↦ Q.restrict Fq (RatFunc Fq) = Place.adicOfIrreducible hpi),
        (Q.degree : ℂ) =
      (p.natDegree : ℂ) * (1 + Polynomial.quadKroneckerEval D p ^ (r / p.natDegree)) := by
  dsimp only; have h2 := two_ne_zero_of_odd_card_loc hq
  have _ := (finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy).1
  have _ : Algebra.IsIntegral (RatFunc Fq) K := Algebra.IsIntegral.of_finite (RatFunc Fq) K
  have hp_pos : 0 < p.natDegree := hpi.natDegree_pos
  have hq_pos : 0 < r / p.natDegree := Nat.div_pos (Nat.le_of_dvd hr hdvd) hp_pos
  by_cases hpd : p ∣ D
  · obtain ⟨Q₀, hres₀, hd₀, _, huniq⟩ :=
      existsUnique_restrict_eq_adicOfIrreducible_of_dvd_sq_eq h2 hD hdeg hpi hpd hgen hy
    rw [Polynomial.quadKroneckerEval_of_irreducible_dvd hq D hpm hpi hpd, zero_pow hq_pos.ne',
      add_zero, mul_one, filter_restrict_eq_singleton S_K hSK hres₀ huniq (hd₀ ▸ hdvd),
      Finset.sum_singleton, hd₀]
  · by_cases hsym : powerResidueSym 2 D p = 1
    · have hsq := (isSquare_quotient_mk_iff_powerResidueSym_eq_one hq hpm hpi hpd).mpr hsym
      obtain ⟨Q₁, Q₂, hne, hd1, hd2, hset⟩ :=
        exists_two_restrict_eq_adicOfIrreducible_of_powerResidueSym_eq_one hq hD hdeg hpm hpi
          hsym hgen hy
      rw [Polynomial.quadKroneckerEval_of_irreducible_isSquare hq D hpm hpi hpd hsq, one_pow,
        filter_restrict_sum_pair S_K hSK hne hset (hd1 ▸ hdvd) (hd2 ▸ hdvd), hd1, hd2]; ring
    · have hnsq := mt (isSquare_quotient_mk_iff_powerResidueSym_eq_one hq hpm hpi hpd).mp hsym
      rw [Polynomial.quadKroneckerEval_of_irreducible_not_isSquare hq D hpm hpi hpd hnsq]
      obtain ⟨Q₀, hres₀, hd₀, huniq⟩ :=
        existsUnique_restrict_eq_adicOfIrreducible_of_powerResidueSym_ne_one hq hD hdeg hpm
          hpi hpd hsym hgen hy
      have h2_iff : 2 * p.natDegree ∣ r ↔ 2 ∣ r / p.natDegree := by
        obtain ⟨k, hk⟩ := hdvd; rw [hk, mul_comm p.natDegree k, Nat.mul_div_cancel _ hp_pos]
        exact Nat.mul_dvd_mul_iff_right hp_pos
      by_cases h2q : 2 ∣ r / p.natDegree
      · rw [filter_restrict_eq_singleton S_K hSK hres₀ huniq (hd₀ ▸ h2_iff.mpr h2q),
          Finset.sum_singleton, hd₀, neg_one_pow_even_loc h2q, Nat.cast_mul, Nat.cast_ofNat]; ring
      · rw [filter_restrict_eq_empty S_K hSK huniq (hd₀ ▸ mt h2_iff.mp h2q), Finset.sum_empty,
          neg_one_pow_odd_loc h2q, add_neg_cancel, mul_zero]

/-- **Quadratic point-count decomposition**: for `K = Fq(X, y)` (`y ^ 2 = D`) and `r ≥ 1`,
$$N_r(K/\mathbb{F}_q) = q^r + 1 + \chi_D(\infty)^r + \sum_{d \mid r} d
  \sum_{\substack{p\text{ monic irred} \\ \deg p = d}} \left(\frac{D}{p}\right)_2^{r / d}.$$ -/
theorem placeDegreeDivSum_eq_of_sq_eq (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D)
    (hdeg : 0 < D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    {r : ℕ} (hr : 1 ≤ r) :
    (placeDegreeDivSum Fq K r : ℂ) =
      (Nat.card Fq : ℂ) ^ r + 1 + Polynomial.quadInftyChar D ^ r +
        ∑ d ∈ r.divisors, (d : ℂ) *
          ∑ p ∈ Polynomial.monicIrredPolysOfNatDegree Fq d,
            Polynomial.quadKroneckerEval D p ^ (r / d) := by
  classical
  have h2 := two_ne_zero_of_odd_card_loc hq
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  have _ : Algebra.IsIntegral (RatFunc Fq) K := Algebra.IsIntegral.of_finite (RatFunc Fq) K
  have hK : IsFunctionField Fq K := isFunctionField_of_sq_eq h2 hD hdeg hgen hy
  set S_K := ((Place.finite_setOf_degree_le hK r).subset
    (t := {Q : Place Fq K | Q.degree ∣ r}) fun _ hQ ↦ Nat.le_of_dvd hr hQ).toFinset
  set S_RF := ((Place.finite_setOf_degree_le (IsFunctionField.ratFunc Fq) r).subset
    (t := {P : Place Fq (RatFunc Fq) | P.degree ∣ r}) fun _ hP ↦ Nat.le_of_dvd hr hP).toFinset
  have hSK : ∀ Q : Place Fq K, Q ∈ S_K ↔ Q.degree ∣ r := fun Q ↦ Set.Finite.mem_toFinset _
  have hSRF : ∀ P : Place Fq (RatFunc Fq), P ∈ S_RF ↔ P.degree ∣ r :=
    fun P ↦ Set.Finite.mem_toFinset _
  have hN_sum : (placeDegreeDivSum Fq K r : ℂ) = ∑ Q ∈ S_K, (Q.degree : ℂ) := by
    rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ fun Q hQ ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      exact (hSK Q).mpr hQ.1]
    rw [Finset.sum_congr rfl fun Q hQ ↦ ite_eq_left ((hSK Q).mp hQ), Nat.cast_sum]
  have hmaps : ∀ Q ∈ S_K, Q.restrict Fq (RatFunc Fq) ∈ S_RF := fun Q hQ ↦ (hSRF _).mpr
    (dvd_trans (by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree Fq (RatFunc Fq) Q]
      exact dvd_mul_right _ _) ((hSK Q).mp hQ))
  have hinf_mem : Place.infty Fq ∈ S_RF :=
    (hSRF _).mpr (by rw [Place.degree_infty]; exact one_dvd r)
  rw [hN_sum, ← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.add_sum_erase _ _ hinf_mem,
    fiber_sum_infty_eq hq hD hdeg hgen hy hr S_K hSK]
  have hfin_bij :
      ∑ P ∈ S_RF.erase (Place.infty Fq),
          ∑ Q ∈ S_K.filter (fun Q ↦ Q.restrict Fq (RatFunc Fq) = P), (Q.degree : ℂ) =
        ∑ d ∈ r.divisors, ∑ p ∈ Polynomial.monicIrredPolysOfNatDegree Fq d,
            (d : ℂ) * (1 + Polynomial.quadKroneckerEval D p ^ (r / d)) := by
    have hbi_eq :
        ∑ d ∈ r.divisors, ∑ p ∈ Polynomial.monicIrredPolysOfNatDegree Fq d,
            (d : ℂ) * (1 + Polynomial.quadKroneckerEval D p ^ (r / d)) =
          ∑ p ∈ r.divisors.biUnion (Polynomial.monicIrredPolysOfNatDegree Fq),
            (p.natDegree : ℂ) * (1 + Polynomial.quadKroneckerEval D p ^ (r / p.natDegree)) := by
      rw [Finset.sum_biUnion fun d₁ _ d₂ _ hne ↦
        Polynomial.pairwiseDisjoint_monicIrredPolysOfNatDegree trivial trivial hne]
      exact Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun p hp ↦ by
        rw [((Polynomial.mem_monicIrredPolysOfNatDegree d).mp hp).2.2]
    rw [hbi_eq]
    let ι : Fq[X] → Place Fq (RatFunc Fq) :=
      fun p ↦ if hp : Irreducible p then Place.adicOfIrreducible hp else Place.infty Fq
    have hι : ∀ {p} (hp : Irreducible p), ι p = Place.adicOfIrreducible hp :=
      fun hp ↦ by simp only [ι, hp, ↓reduceDIte]
    refine (Finset.sum_bij (fun p _ ↦ ι p) ?_ ?_ ?_ ?_).symm
    · intro p hp; obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨_, hpi, hdeg_p⟩ := (Polynomial.mem_monicIrredPolysOfNatDegree d).mp hpd
      rw [hι hpi]; exact Finset.mem_erase.mpr ⟨Place.adicOfIrreducible_ne_infty hpi, (hSRF _).mpr
        (by rw [Place.degree_adicOfIrreducible hpi, hdeg_p]; exact (Nat.mem_divisors.mp hd).1)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨d₁, _, hp1⟩ := Finset.mem_biUnion.mp hp₁
      obtain ⟨d₂, _, hp2⟩ := Finset.mem_biUnion.mp hp₂
      obtain ⟨hm1, hi1, _⟩ := (Polynomial.mem_monicIrredPolysOfNatDegree d₁).mp hp1
      obtain ⟨hm2, hi2, _⟩ := (Polynomial.mem_monicIrredPolysOfNatDegree d₂).mp hp2
      rw [hι hi1, hι hi2, Place.adicOfIrreducible_eq_adicOfIrreducible_iff hi1 hi2] at heq
      exact Polynomial.eq_of_monic_of_associated hm1 hm2 heq
    · intro P hP; obtain ⟨hPne, hPmem⟩ := Finset.mem_erase.mp hP
      cases hq_opt : (Place.ratFuncEquivMonicIrreducible Fq).symm P with
      | none =>
        have hPinf : P = Place.infty Fq := by
          simpa using congrArg (Place.ratFuncEquivMonicIrreducible Fq) hq_opt
        exact absurd hPinf hPne
      | some q =>
        have hqP : Place.adicOfIrreducible q.property.2 = P := by
          rw [← Place.ratFuncEquivMonicIrreducible_some Fq q, ← hq_opt, Equiv.apply_symm_apply]
        have hqd : q.val.natDegree ∈ r.divisors := Nat.mem_divisors.mpr
          ⟨by rw [← Place.degree_adicOfIrreducible q.property.2, hqP]; exact
              (hSRF P).mp hPmem, by omega⟩
        exact ⟨q.val, Finset.mem_biUnion.mpr ⟨q.val.natDegree, hqd,
          (Polynomial.mem_monicIrredPolysOfNatDegree _).mpr ⟨q.property.1, q.property.2, rfl⟩⟩,
          by rw [hι q.property.2, hqP]⟩
    · intro p hp; obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hpm, hpi, hdeg_p⟩ := (Polynomial.mem_monicIrredPolysOfNatDegree d).mp hpd
      rw [hι hpi]; exact (fiber_sum_adic_eq hq hD hdeg hpm hpi hgen hy hr
        (hdeg_p ▸ (Nat.mem_divisors.mp hd).1) S_K hSK).symm
  have hsplit :
      (∑ d ∈ r.divisors, ∑ p ∈ Polynomial.monicIrredPolysOfNatDegree Fq d,
          (d : ℂ) * (1 + Polynomial.quadKroneckerEval D p ^ (r / d))) =
        (∑ d ∈ r.divisors, (d : ℂ) * (Polynomial.piPoly Fq d : ℂ)) +
          ∑ d ∈ r.divisors, (d : ℂ) *
            ∑ p ∈ Polynomial.monicIrredPolysOfNatDegree Fq d,
              Polynomial.quadKroneckerEval D p ^ (r / d) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Polynomial.piPoly_def, Finset.mul_sum]; ring
  have hwitt : (∑ d ∈ r.divisors, (d : ℂ) * (Polynomial.piPoly Fq d : ℂ)) =
      (Nat.card Fq : ℂ) ^ r := by
    exact_mod_cast Polynomial.sum_divisors_mul_piPoly (F := Fq) (m := r) (by omega)
  rw [hfin_bij, hsplit, hwitt]; ring

/-- **Dirichlet weighted prime-sum form of `placeDegreeDivSum`**: for every `r ≥ 1`,
$N_r(K/\mathbb{F}_q) = q^r + 1 + \chi_D(\infty)^r + \epsilon(D)^r S_r(\chi_D)$. -/
theorem placeDegreeDivSum_eq_dirichletWeightedPrimeSum_of_sq_eq (hq : ¬ 2 ∣ Nat.card Fq)
    {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree) {y : K}
    (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D))
    {r : ℕ} (hr : 1 ≤ r) :
    (placeDegreeDivSum Fq K r : ℂ) =
      (Nat.card Fq : ℂ) ^ r + 1 + Polynomial.quadInftyChar D ^ r +
        Polynomial.quadRecipSign D ^ r *
          Polynomial.dirichletWeightedPrimeSum (Polynomial.quadDirichletChar D) r := by
  rw [placeDegreeDivSum_eq_of_sq_eq hq hD hdeg hgen hy hr,
    Polynomial.dirichletWeightedPrimeSum_def, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hpm, _, hpd⟩ := (Polynomial.mem_monicIrredPolysOfNatDegree d).mp hp
  rw [Polynomial.quadKroneckerEval_eq_pow_mul_dirichletEval hq hD.ne_zero hpm, hpd, mul_pow,
    ← pow_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]; ring

/-- **Hyperelliptic rational point count formula (`r = 1`)**:
$a_1(K / \mathbb{F}_q) = q + 1 + \chi_D(\infty) +
\sum_{a \in \mathbb{F}_q} \left(\frac{D(a)}{q}\right)$. -/
theorem closedPointCount_one_eq_of_sq_eq (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D)
    (hdeg : 0 < D.natDegree) {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    let _ := Fintype.ofFinite Fq
    (closedPointCount Fq K 1 : ℂ) =
      (Nat.card Fq : ℂ) + 1 + Polynomial.quadInftyChar D +
        ∑ a : Fq, Polynomial.quadKroneckerEval D (X - C a) := by
  classical
  have h2 := two_ne_zero_of_odd_card_loc hq
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  have hK : IsFunctionField Fq K := isFunctionField_of_sq_eq h2 hD hdeg hgen hy
  rw [(placeDegreeDivSum_one hK).symm, placeDegreeDivSum_eq_of_sq_eq hq hD hdeg hgen hy le_rfl]
  simp only [pow_one, Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, one_mul, Nat.div_one]
  congr 1; let _ := Fintype.ofFinite Fq
  refine (Finset.sum_bij (fun a _ ↦ X - C a)
    (fun a _ ↦ (Polynomial.mem_monicIrredPolysOfNatDegree 1).mpr
      ⟨Polynomial.monic_X_sub_C a, Polynomial.irreducible_X_sub_C a,
        Polynomial.natDegree_X_sub_C a⟩)
    (fun a₁ _ a₂ _ heq ↦ by simpa only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub,
      neg_inj] using congrArg (fun p : Fq[X] ↦ p.coeff 0) heq)
    (fun p hp ↦ ?_) (fun _ _ ↦ rfl)).symm
  obtain ⟨hpm, _, hpd⟩ := (Polynomial.mem_monicIrredPolysOfNatDegree 1).mp hp
  refine ⟨-(p.coeff 0), Finset.mem_univ _, ?_⟩
  have hp1 := Polynomial.eq_X_add_C_of_natDegree_le_one hpd.le
  rw [show p.coeff 1 = 1 from by rw [← hpd]; exact hpm.leadingCoeff, C_1, one_mul] at hp1
  simp [← hp1]

private lemma map_seqZeta_rat_complex (c : ℕ → ℚ) :
    PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c) =
      PowerSeries.seqZeta (fun n ↦ (c n : ℂ)) := by
  have h1 : PowerSeries.constantCoeff
      (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_seqZeta, map_one]
  rw [← PowerSeries.logOf_inj h1 (PowerSeries.constantCoeff_seqZeta _),
    PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff h1]
  have hode := congrArg (PowerSeries.map (Rat.castHom ℂ)) (PowerSeries.mk_succ_mul_seqZeta c)
  have hderiv : PowerSeries.map (Rat.castHom ℂ) (PowerSeries.derivative (PowerSeries.seqZeta c)) =
      PowerSeries.derivative (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) := by
    ext m; simp [PowerSeries.coeff_derivative]
  rw [map_mul, hderiv] at hode; convert hode using 2; ext m; simp

private lemma coe_dirichletCharLPoly_eq_seqZeta {F : Fq[X]} (hF : F ≠ 0)
    {χ : DirichletChar ℂ F} (hχ : χ ≠ 1) :
    ((Polynomial.dirichletCharLPoly χ : Polynomial ℂ) : PowerSeries ℂ) =
      PowerSeries.seqZeta (Polynomial.dirichletWeightedPrimeSum χ) := by
  have hF_pos : 0 < F.natDegree := Nat.pos_of_ne_zero fun h0 ↦ hχ (by
    have hFu : IsUnit F := Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hF, h0]; rfl)
    have _ : Subsingleton (Fq[X] ⧸ Ideal.span {F}) := by
      rw [Ideal.span_singleton_eq_top.mpr hFu]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
    ext u; exact by simp [show u = 1 from Units.ext (Subsingleton.elim _ _)])
  have h1 : PowerSeries.constantCoeff
      ((Polynomial.dirichletCharLPoly χ : Polynomial ℂ) : PowerSeries ℂ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_dirichletCharLPoly, ite_eq_left hF_pos, Polynomial.dirichletLCoeff_zero]
  rw [← PowerSeries.logOf_inj h1 (PowerSeries.constantCoeff_seqZeta _),
    PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff h1]
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    PowerSeries.coeff i (PowerSeries.mk fun n ↦ Polynomial.dirichletWeightedPrimeSum χ (n + 1)) *
      PowerSeries.coeff j ((Polynomial.dirichletCharLPoly χ : Polynomial ℂ) : PowerSeries ℂ)) n,
    PowerSeries.coeff_derivative]
  have hcoeff : ∀ k, ((Polynomial.dirichletCharLPoly χ : Polynomial ℂ) : PowerSeries ℂ).coeff k =
      Polynomial.dirichletLCoeff χ k := fun k ↦ by
    rw [Polynomial.coe_dirichletCharLPoly hF hχ, Polynomial.coeff_dirichletLSeries]
  simp_rw [hcoeff]
  have hmul := Polynomial.mul_dirichletLCoeff_eq_sum χ (Nat.succ_pos n)
  rw [show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 from Nat.cast_succ n] at hmul; rw [mul_comm, hmul]
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
      by rw [Finset.mem_Icc] at hm; omega⟩)
    (fun j _ ↦ by rw [PowerSeries.coeff_mk]; congr 2; omega)

private lemma coe_comp_C_mul_X {R : Type*} [CommRing R] (P : Polynomial R) (α : R) :
    ((P.comp (Polynomial.C α * Polynomial.X) : Polynomial R) : PowerSeries R) =
      PowerSeries.rescale α (P : PowerSeries R) := by
  ext k; rw [Polynomial.coeff_coe, Polynomial.comp_C_mul_X_coeff_local, PowerSeries.coeff_rescale,
    Polynomial.coeff_coe]

/-- **Master quadratic zeta-polynomial identity**: for any odd-characteristic finite field `Fq`,
squarefree nonconstant `D : Fq[X]`, and quadratic extension `K = Fq(X, y)` (`y ^ 2 = D`),
$$(1 - \chi_D(\infty) T)\,L_{K/\mathbb{F}_q}(T) = L_{\mathrm{Kr}}(T, D)
  = L_{\mathrm{poly}}(\epsilon(D) T, \chi_D).$$ -/
theorem one_sub_quadInftyChar_mul_zetaPolynomial_eq_quadKroneckerLPoly
    (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    (1 - Polynomial.C (Polynomial.quadInftyChar D) * Polynomial.X) *
        (TauCeti.zetaPolynomial Fq K).map (Int.castRingHom ℂ) =
      Polynomial.quadKroneckerLPoly D := by
  have h2 := two_ne_zero_of_odd_card_loc hq
  obtain ⟨_, _⟩ := finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg hgen hy
  have hK : IsFunctionField Fq K := isFunctionField_of_sq_eq h2 hD hdeg hgen hy
  have hD₁ := exists_divisor_degree_eq_one hK (isIntegrallyClosedIn_of_sq_eq h2 hD hdeg hgen hy)
  set q : ℂ := (Nat.card Fq : ℂ)
  set Lℂ : Polynomial ℂ := (TauCeti.zetaPolynomial Fq K).map (Int.castRingHom ℂ)
  set Zℂ : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries Fq K)
  have hcleared : (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * Zℂ =
      (Lℂ : PowerSeries ℂ) := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (TauCeti.coe_zetaPolynomial hK hD₁)
    rw [TauCeti.clearedZetaSeries_def, map_mul, map_mul, map_sub, map_sub, map_one, map_mul,
      PowerSeries.map_X, PowerSeries.map_C] at h
    have hLcoe : PowerSeries.map (Int.castRingHom ℂ)
        ((TauCeti.zetaPolynomial Fq K : Polynomial ℤ) : PowerSeries ℤ) =
        (Lℂ : PowerSeries ℂ) := by ext m; simp [Lℂ]
    rw [show Int.castRingHom ℂ (Nat.card Fq : ℤ) = q by simp [q], hLcoe] at h; exact h.symm
  have hZ_seq : Zℂ = PowerSeries.seqZeta (fun r ↦ (placeDegreeDivSum Fq K r : ℂ)) := by
    have hmap_comp : Zℂ = PowerSeries.map (Rat.castHom ℂ)
        (PowerSeries.map (Int.castRingHom ℚ) (TauCeti.zetaSeries Fq K)) := by ext m; simp [Zℂ]
    rw [hmap_comp, map_zetaSeries_eq_seqZeta hK, map_seqZeta_rat_complex]
    exact PowerSeries.seqZeta_congr fun _ _ ↦ by simp
  have hZ_split : Zℂ = PowerSeries.seqZeta (fun r ↦ q ^ r + 1) *
      PowerSeries.seqZeta (fun r ↦ Polynomial.quadInftyChar D ^ r) *
      PowerSeries.seqZeta (fun r ↦ Polynomial.quadRecipSign D ^ r *
        Polynomial.dirichletWeightedPrimeSum (Polynomial.quadDirichletChar D) r) := by
    rw [hZ_seq, ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply]
    refine PowerSeries.seqZeta_congr fun r hr ↦ ?_
    rw [placeDegreeDivSum_eq_dirichletWeightedPrimeSum_of_sq_eq hq hD hdeg hgen hy
      (Nat.pos_of_ne_zero hr)]
  have hq1_inv : (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) *
      PowerSeries.seqZeta (fun r ↦ q ^ r + 1) = 1 := by
    rw [PowerSeries.seqZeta_add_apply (fun r ↦ q ^ r) (fun _ ↦ (1 : ℂ))]
    have h1 : (1 - PowerSeries.X) * PowerSeries.seqZeta (fun _ ↦ (1 : ℂ)) = 1 := by
      simpa [mul_comm] using PowerSeries.seqZeta_geom_mul_one_sub (1 : ℂ)
    have hq' : (1 - PowerSeries.C q * PowerSeries.X) * PowerSeries.seqZeta (fun r ↦ q ^ r) = 1 := by
      rw [mul_comm]; exact PowerSeries.seqZeta_geom_mul_one_sub q
    linear_combination
      (PowerSeries.seqZeta (fun r ↦ q ^ r) * (1 - PowerSeries.C q * PowerSeries.X)) *
      h1 + hq'
  have hinf_inv : (1 - PowerSeries.C (Polynomial.quadInftyChar D) * PowerSeries.X) *
      PowerSeries.seqZeta (fun r ↦ Polynomial.quadInftyChar D ^ r) = 1 := by
    rw [mul_comm]; exact PowerSeries.seqZeta_geom_mul_one_sub _
  have hL_seq : (1 - PowerSeries.C (Polynomial.quadInftyChar D) * PowerSeries.X) *
      (Lℂ : PowerSeries ℂ) =
      PowerSeries.seqZeta (fun r ↦ Polynomial.quadRecipSign D ^ r *
        Polynomial.dirichletWeightedPrimeSum (Polynomial.quadDirichletChar D) r) := by
    rw [← hcleared, hZ_split]
    linear_combination (PowerSeries.seqZeta (fun r ↦ Polynomial.quadRecipSign D ^ r *
        Polynomial.dirichletWeightedPrimeSum (Polynomial.quadDirichletChar D) r)) *
      (((1 - PowerSeries.C (Polynomial.quadInftyChar D) * PowerSeries.X) *
        PowerSeries.seqZeta (fun r ↦ Polynomial.quadInftyChar D ^ r)) * hq1_inv + hinf_inv)
  have hR_seq : (Polynomial.quadKroneckerLPoly D : PowerSeries ℂ) =
      PowerSeries.seqZeta (fun r ↦ Polynomial.quadRecipSign D ^ r *
        Polynomial.dirichletWeightedPrimeSum (Polynomial.quadDirichletChar D) r) := by
    rw [Polynomial.quadKroneckerLPoly_eq_comp_dirichletCharLPoly hq hD.ne_zero, coe_comp_C_mul_X,
      coe_dirichletCharLPoly_eq_seqZeta hD.ne_zero
        (Polynomial.quadDirichletChar_ne_one_of_squarefree hq hD hdeg),
      PowerSeries.rescale_seqZeta]
  refine Polynomial.coe_injective ℂ ?_
  rw [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, hL_seq, hR_seq]

theorem one_sub_quadInftyChar_mul_zetaPolynomial_eq_dirichletCharLPoly_comp
    (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    {y : K} (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    (1 - Polynomial.C (Polynomial.quadInftyChar D) * Polynomial.X) *
        (TauCeti.zetaPolynomial Fq K).map (Int.castRingHom ℂ) =
      (Polynomial.dirichletCharLPoly (Polynomial.quadDirichletChar D)).comp
        (Polynomial.C (Polynomial.quadRecipSign D) * Polynomial.X) := by
  rw [one_sub_quadInftyChar_mul_zetaPolynomial_eq_quadKroneckerLPoly hq hD hdeg hgen hy,
    Polynomial.quadKroneckerLPoly_eq_comp_dirichletCharLPoly hq hD.ne_zero]

/-- **Real quadratic zeta-polynomial identity**: $(1 - T) L_{K/\mathbb{F}_q}(T) =
L_{\mathrm{poly}}(T, \chi_D)$. -/
theorem one_sub_X_mul_zetaPolynomial_eq_dirichletCharLPoly_of_real_sq_eq
    (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    (heven : Even D.natDegree) (hsq : IsSquare D.leadingCoeff) {y : K}
    (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    (1 - Polynomial.X) * (TauCeti.zetaPolynomial Fq K).map (Int.castRingHom ℂ) =
      Polynomial.dirichletCharLPoly (Polynomial.quadDirichletChar D) := by
  have h := one_sub_quadInftyChar_mul_zetaPolynomial_eq_quadKroneckerLPoly hq hD hdeg hgen hy
  rwa [Polynomial.quadInftyChar_of_real heven hsq, map_one, one_mul,
    Polynomial.quadKroneckerLPoly_eq_dirichletCharLPoly_of_real hq hD.ne_zero heven hsq] at h

/-- **Inert quadratic zeta-polynomial identity**: $(1 + T) L_{K/\mathbb{F}_q}(T) =
L_{\mathrm{poly}}(-T, \chi_D)$. -/
theorem one_add_X_mul_zetaPolynomial_eq_of_inert_sq_eq
    (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D) (hdeg : 0 < D.natDegree)
    (heven : Even D.natDegree) (hnsq : ¬ IsSquare D.leadingCoeff) {y : K}
    (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    (1 + Polynomial.X) * (TauCeti.zetaPolynomial Fq K).map (Int.castRingHom ℂ) =
      (Polynomial.dirichletCharLPoly (Polynomial.quadDirichletChar D)).comp (-Polynomial.X) := by
  have h := one_sub_quadInftyChar_mul_zetaPolynomial_eq_dirichletCharLPoly_comp hq hD hdeg hgen hy
  rw [Polynomial.quadInftyChar_of_inert heven hnsq, map_neg, map_one, neg_mul, sub_neg_eq_add,
    Polynomial.quadRecipSign_of_inert hq hD.ne_zero heven hnsq, map_neg, map_one, neg_mul,
    one_mul] at h; exact h

/-- **Ramified quadratic zeta-polynomial identity**: $L_{K/\mathbb{F}_q}(T) =
L_{\mathrm{Kr}}(T, D)$. -/
theorem zetaPolynomial_eq_of_ramified_sq_eq
    (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D) (hodd : Odd D.natDegree) {y : K}
    (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    (TauCeti.zetaPolynomial Fq K).map (Int.castRingHom ℂ) = Polynomial.quadKroneckerLPoly D := by
  have hdeg : 0 < D.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
  have h := one_sub_quadInftyChar_mul_zetaPolynomial_eq_quadKroneckerLPoly hq hD hdeg hgen hy
  rwa [Polynomial.quadInftyChar_of_odd hodd, map_zero, zero_mul, sub_zero, one_mul] at h

end ZetaIdentity

end FunctionField

namespace Polynomial

section ExactDegree

universe u in
/-- Existence of a quadratic extension `K = Fq(X)(√D)` for any squarefree nonconstant `D`. -/
theorem exists_sq_ext_of_squarefree {Fq : Type u} [Field Fq] {D : Fq[X]}
    (hD : Squarefree D) (hdeg : 0 < D.natDegree) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra Fq K) (_ : Algebra (RatFunc Fq) K)
      (_ : IsScalarTower Fq (RatFunc Fq) K) (y : K),
      (RatFunc Fq)⟮y⟯ = ⊤ ∧
      y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D) := by
  let f : (RatFunc Fq)[X] := X ^ 2 - C (algebraMap Fq[X] (RatFunc Fq) D)
  have _ : Fact (Irreducible f) :=
    ⟨TauCeti.irreducible_X_sq_sub_C_algebraMap_of_squarefree hD hdeg⟩
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, inferInstance,
    AdjoinRoot.root f, eq_top_iff.mpr fun z _ ↦ ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z; rw [← AdjoinRoot.aeval_eq]
    exact IntermediateField.algebra_adjoin_le_adjoin (RatFunc Fq) {AdjoinRoot.root f}
      (Polynomial.aeval_mem_adjoin_singleton (RatFunc Fq) (AdjoinRoot.root f))
  · have hroot := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hroot; exact hroot

private lemma comp_C_mul_X_natDegree {R : Type*} [CommRing R] [IsDomain R] (P : Polynomial R)
    {α : R} (hα : α ≠ 0) : (P.comp (C α * X)).natDegree = P.natDegree := by
  by_cases hP : P = 0; · subst hP; simp
  refine le_antisymm ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]; intro k hk
    rw [comp_C_mul_X_coeff_local, coeff_eq_zero_of_natDegree_lt hk, mul_zero]
  · refine le_natDegree_of_ne_zero ?_; rw [comp_C_mul_X_coeff_local]
    exact mul_ne_zero (pow_ne_zero _ hα) (leadingCoeff_ne_zero.mpr hP)

/-- **Exact degree of the quadratic Kronecker $L$-polynomial**: `(quadKroneckerLPoly D).natDegree =
D.natDegree - 1`. -/
theorem natDegree_quadKroneckerLPoly {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D) (hdeg : 1 ≤ D.natDegree) :
    (quadKroneckerLPoly D).natDegree = D.natDegree - 1 := by
  have hdeg0 : 0 < D.natDegree := by omega
  obtain ⟨K, _, _, _, _, y, hgen, hy⟩ := exists_sq_ext_of_squarefree hD hdeg0
  have h2 := two_ne_zero_of_odd_card_loc (k := Fq) hq
  obtain ⟨_, _⟩ := TauCeti.finiteDimensional_and_isSeparable_of_sq_eq h2 hD hdeg0 hgen hy
  have hK : TauCeti.IsFunctionField Fq K :=
    TauCeti.isFunctionField_iff_functionField.mpr inferInstance
  have hD₁ := TauCeti.exists_divisor_degree_eq_one hK
    (TauCeti.isIntegrallyClosedIn_of_sq_eq h2 hD hdeg0 hgen hy)
  have hid := FunctionField.one_sub_quadInftyChar_mul_zetaPolynomial_eq_quadKroneckerLPoly
    hq hD hdeg0 hgen hy
  have hL_ne : (TauCeti.zetaPolynomial Fq K).map (Int.castRingHom ℂ) ≠ 0 := fun h0 ↦ by
    have hz := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) h0
    rw [coeff_map, TauCeti.coeff_zero_zetaPolynomial hK] at hz; simp at hz
  have hL_deg : ((TauCeti.zetaPolynomial Fq K).map (Int.castRingHom ℂ)).natDegree =
      2 * TauCeti.genus Fq K := by
    rw [natDegree_map_eq_of_injective Int.cast_injective, TauCeti.natDegree_zetaPolynomial hK hD₁]
  rw [← hid]
  rcases Nat.even_or_odd D.natDegree with heven | hodd
  · have hlin_deg : (1 - C (quadInftyChar D) * X).natDegree = 1 := by
      rcases (show quadInftyChar D = 1 ∨ quadInftyChar D = -1 by
        by_cases hsq : IsSquare D.leadingCoeff
        · left; exact quadInftyChar_of_real heven hsq
        · right; exact quadInftyChar_of_inert heven hsq) with hc | hc <;>
        · rw [hc]; compute_degree!
    have hlin_ne : (1 - C (quadInftyChar D) * X) ≠ 0 := fun h0 ↦ by
      rw [h0, natDegree_zero] at hlin_deg; omega
    rw [natDegree_mul hlin_ne hL_ne, hlin_deg, hL_deg,
      TauCeti.genus_eq_of_sq_eq h2 hD hdeg0 hgen hy]
    obtain ⟨m, hm⟩ := heven; omega
  · rw [quadInftyChar_of_odd hodd, map_zero, zero_mul, sub_zero, one_mul, hL_deg,
      TauCeti.genus_eq_of_sq_eq h2 hD hdeg0 hgen hy]
    obtain ⟨m, hm⟩ := hodd; omega

/-- **Exact degree of `dirichletCharLPoly (quadDirichletChar D)`**:
`(dirichletCharLPoly (quadDirichletChar D)).natDegree = D.natDegree - 1`. -/
theorem natDegree_dirichletCharLPoly_quadDirichletChar {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D) (hdeg : 1 ≤ D.natDegree) :
    (dirichletCharLPoly (quadDirichletChar D)).natDegree = D.natDegree - 1 := by
  have hsign_ne : quadRecipSign D ≠ 0 := by
    rcases quadRecipSign_eq_one_or_neg_one D with h | h <;> rw [h] <;> norm_num
  rw [← natDegree_quadKroneckerLPoly hq hD hdeg,
    quadKroneckerLPoly_eq_comp_dirichletCharLPoly hq hD.ne_zero, comp_C_mul_X_natDegree _ hsign_ne]

end ExactDegree

end Polynomial
