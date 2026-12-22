/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Freeness

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Multiarrangements, Affine Saito Criterion, and Ziegler–Saito Multi-Exponents

Develops central and indexed affine multiarrangements over an arbitrary field `K`:
- **Central multiarrangements**: `multiDefiningPoly`, `logDerMultiSubmodule`, graded homogeneous
  decomposition, and `GL`-equivariance.
- **Affine logarithmic derivations & affine Saito's criterion**: `affinePoly`,
  `PairwiseNonAssocAffine`, `affineMultiDefiningPoly`, `logDerAffineMultiSubmodule`,
  `logDerAffineSubmodule`, `affine_saito_criterion_span`, and the highest-degree leading-term
  criterion.
- **Ziegler–Saito criterion & multi-exponents**: `multiDefiningPoly_dvd_det_saitoMatrix`,
  `multiSaitoBasis`, `multi_saito_criterion_span`, `multi_saito_criterion`,
  `multiset_degrees_eq_of_homogeneous_multi_basis`, `IsFreeMultiCoord`, `coordMultiExponents`,
  `IsFreeMultiCentral`, `multiExponents`, coordinate and dimension-`2` freeness, and witnesses.

## Main declarations

* `multiDefiningPoly`, `isHomogeneous_multiDefiningPoly`, `totalDegree_multiDefiningPoly`,
  `associated_multiDefiningPoly_mapCentral`, `logDerMultiSubmodule`,
  `dvd_deriv_linearPoly_pow_iff_of_mk_eq`, `homogComponentDeriv_mem_logDerMultiSubmodule`,
  `mem_logDerMultiSubmodule_transportDeriv_iff_mapCentral`.
* `affinePoly`, `PairwiseNonAssocAffine`, `affineMultiDefiningPoly`, `logDerAffineMultiSubmodule`,
  `logDerAffineSubmodule`, `affineMultiDefiningPoly_dvd_det_saitoMatrix`,
  `affine_saito_criterion_span`, `affineMultiSaitoBasis`,
  `span_eq_logDerAffineMultiSubmodule_of_leading_det`, `affineMultiSaitoBasisOfLeading`.
* `multiDefiningPoly_dvd_det_saitoMatrix`, `multiSaitoBasis`, `multi_saito_criterion_span`,
  `associated_det_saitoMatrix_iff_of_homogeneous_multi`, `multi_saito_criterion`.
* `multiset_degrees_eq_of_homogeneous_multi_basis`, `IsFreeMultiCoord`, `coordMultiExponents`,
  `isFreeMultiCoord_of_forall_exists_proj`, `IsFreeMultiCentral`, `multiExponents`,
  `isFreeMultiCentral_mapCentral_iff`, `multiExponents_mapCentral`,
  `IsFreeMultiCentral.card_multiExponents`, `IsFreeMultiCentral.sum_multiExponents`,
  `isFreeMultiCentral_one_iff_isFreeCentral`, `multiExponents_one_eq_exponents`,
  `isFreeMultiCentral_of_finrank_eq_two_of_card_le_two`, `isFreeMultiCentral_coordPlanesCentral`,
  `exists_isFreeMultiCentral_nontrivial`, `not_isFreeMultiCentral_genericFourPlanesCentral_one`,
  `not_pairwiseNonAssocAffine_const`.

## References

* Takuro Abe, Naoya Enomoto, Misha Feigin, Masahiko Yoshinaga, *Free reflection
  multiarrangements and quasi-invariants*, arXiv:2112.06738 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open MvPolynomial (C X pderiv homogeneousComponent)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep)

section Helpers
private lemma eq_C_of_isUnit {K σ : Type*} [Field K] {u : MvPolynomial σ K} (hu : IsUnit u) :
    ∃ c : Kˣ, u = C (c : K) := by
  have heq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hu.ne_zero).mp hu)
  exact ⟨Units.mk0 (u.coeff 0) fun h ↦ hu.ne_zero (by rw [heq, h, map_zero]), heq⟩

private lemma homogeneousComponent_C_eq {K σ : Type*} [CommSemiring K] (c : K) (m : ℕ) :
    homogeneousComponent m (C c : MvPolynomial σ K) = if m = 0 then C c else 0 :=
  MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C σ c)

private lemma homogeneousComponent_mul_of_isHomogeneous_deg {K σ : Type*} [CommSemiring K]
    {p q : MvPolynomial σ K} {m : ℕ} (hp : p.IsHomogeneous m) (d : ℕ) :
    p ∣ homogeneousComponent d (p * q) := by
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := q)]
  rw [Finset.mul_sum, map_sum]; refine Finset.dvd_sum fun k _ ↦ ?_
  rw [MvPolynomial.homogeneousComponent_of_mem
    (hp.mul (MvPolynomial.homogeneousComponent_isHomogeneous k q))]
  split_ifs
  · exact dvd_mul_right p _
  · exact dvd_zero p

private lemma prime_dvd_finset_prod_iff {R ι : Type*} [CommSemiring R] {p : R} (hp : Prime p)
    (s : Finset ι) (f : ι → R) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)
  | cons a s _ ih => rw [Finset.prod_cons, hp.dvd_mul, ih]; simp

private lemma prime_pow_dvd_of_dvd_mul_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    {p a b : R} (hp : Prime p) (hnb : ¬ p ∣ b) : ∀ {m : ℕ}, p ^ m ∣ a * b → p ^ m ∣ a
  | 0, _ => by simp
  | m + 1, hdvd => by
    obtain ⟨a', rfl⟩ := (hp.dvd_or_dvd (dvd_trans ⟨p ^ m, pow_succ' p m⟩ hdvd)).resolve_right hnb
    obtain ⟨c, hc⟩ := hdvd
    obtain ⟨d, rfl⟩ := prime_pow_dvd_of_dvd_mul_not_dvd hp hnb (m := m)
      ⟨c, mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, hc, pow_succ']; ring)⟩
    exact ⟨d, by rw [pow_succ']; ring⟩

private lemma prod_pow_dvd_of_forall_pow_dvd {R ι : Type*} [CommRing R] [IsDomain R]
    {s : Finset ι} {f : ι → R} {k : ι → ℕ} {q : R}
    (hp : ∀ i ∈ s, Prime (f i)) (hnd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ f i ∣ f j)
    (hdvd : ∀ i ∈ s, f i ^ k i ∣ q) : (∏ i ∈ s, f i ^ k i) ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨r, rfl⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦ hnd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have hap := hp a (Finset.mem_insert_self a s)
    have hna : ¬ f a ∣ ∏ i ∈ s, f i ^ k i := by
      rw [prime_dvd_finset_prod_iff hap]; rintro ⟨j, hj, hdiv⟩
      exact hnd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h ↦ ha (h ▸ hj)) (hap.dvd_of_dvd_pow hdiv)
    obtain ⟨t, rfl⟩ := prime_pow_dvd_of_dvd_mul_not_dvd hap hna
      (mul_comm (∏ i ∈ s, f i ^ k i) r ▸ hdvd a (Finset.mem_insert_self a s))
    exact ⟨t, by ring⟩

private lemma det_dvd_prod_of_span_diagonal {K σ : Type*} [CommRing K] [Fintype σ] [DecidableEq σ]
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {dcol : σ → MvPolynomial σ K}
    (hmem : ∀ k : σ, dcol k • pderiv k ∈ Submodule.span (MvPolynomial σ K) (Set.range θ)) :
    (saitoMatrix θ).det ∣ ∏ k : σ, dcol k := by
  choose B hB using fun k : σ ↦
    (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp (hmem k)
  refine ⟨(Matrix.of fun j k ↦ B k j).det, ?_⟩
  rw [← Matrix.det_mul, ← Matrix.det_diagonal]; congr 1
  exact Matrix.ext fun i k ↦ by
    have hBk := congrArg (fun D ↦ D (X i)) (hB k); rw [deriv_sum_apply] at hBk
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    exact (calc ∑ j : σ, saitoMatrix θ i j * B k j = ∑ j : σ, B k j * θ j (X i) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [saitoMatrix_apply, mul_comm]
      _ = (dcol k • pderiv k) (X i) := by simpa using hBk
      _ = if i = k then dcol i else 0 := by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, MvPolynomial.pderiv_X]
          by_cases hik : i = k <;> simp [hik]).symm

private lemma mk_comp_symm_eq_mapDual {K σ τ : Type*} [Field K] (e : (σ → K) ≃ₗ[K] (τ → K))
    {H : ℙ K (Dual K (σ → K))} (hne : H.rep.comp e.symm.toLinearMap ≠ 0) :
    Projectivization.mk K (H.rep.comp e.symm.toLinearMap) hne = mapDual e H := by
  apply hyperplane_injective; ext v
  rw [hyperplane_mk, hyperplane_mapDual, Submodule.mem_map_equiv]
  conv_rhs => rw [← H.mk_rep, hyperplane_mk]
  rw [LinearMap.mem_ker, LinearMap.mem_ker]; rfl

private lemma eq_sum_range_homogeneousComponent {K σ : Type*} [CommSemiring K]
    (f : MvPolynomial σ K) (d : ℕ) (hf : f.totalDegree ≤ d) :
    f = ∑ r ∈ Finset.range (d + 1), homogeneousComponent r f := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hf 1))]
  · exact (MvPolynomial.sum_homogeneousComponent (φ := f)).symm
  · intro r _ hr; rw [Finset.mem_range] at hr
    exact MvPolynomial.homogeneousComponent_eq_zero r f (by omega)

private lemma homogeneousComponent_mul_of_totalDegree_le {K σ : Type*} [CommSemiring K]
    {a b : MvPolynomial σ K} {m n : ℕ} (ha : a.totalDegree ≤ m) (hb : b.totalDegree ≤ n) :
    (a * b).totalDegree ≤ m + n ∧
      homogeneousComponent (m + n) (a * b) =
        homogeneousComponent m a * homogeneousComponent n b := by
  classical
  refine ⟨(MvPolynomial.totalDegree_mul a b).trans (Nat.add_le_add ha hb), ?_⟩
  conv_lhs => rw [eq_sum_range_homogeneousComponent a m ha,
    eq_sum_range_homogeneousComponent b n hb, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]; rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single n]
    · exact (MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous m a).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous n b))).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    · intro s hs hsn; rw [Finset.mem_range] at hs
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous m a).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous s b))]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : s = n) hsn
    · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
  · intro r hr hrm; rw [Finset.mem_range] at hr
    refine Finset.sum_eq_zero fun s hs ↦ ?_; rw [Finset.mem_range] at hs
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.homogeneousComponent_isHomogeneous r a).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous s b))]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : r = m) hrm
  · intro hm; exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim

private lemma homogeneousComponent_finset_prod_of_totalDegree_le {K σ α : Type*} [CommSemiring K]
    (s : Finset α) (f : α → MvPolynomial σ K) (d : α → ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, d i ∧
      homogeneousComponent (∑ i ∈ s, d i) (∏ i ∈ s, f i) =
        ∏ i ∈ s, homogeneousComponent (d i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Finset.prod_empty, MvPolynomial.totalDegree_one,
      show (1 : MvPolynomial σ K) = C 1 from rfl, homogeneousComponent_C_eq]; simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hm1, hm2⟩ := homogeneousComponent_mul_of_totalDegree_le
      (hf a (Finset.mem_insert_self a s)) h1
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ← h2]
    exact ⟨hm1, hm2⟩

private noncomputable def mkSubmoduleBasis {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    {N : Submodule (MvPolynomial σ K) (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ N) (hdet_ne : (saitoMatrix θ).det ≠ 0)
    (hspan : Submodule.span (MvPolynomial σ K) (Set.range θ) = N) :
    Module.Basis σ (MvPolynomial σ K) N :=
  Module.Basis.mk (v := fun j ↦ ⟨θ j, hθ j⟩)
    ((linearIndependent_of_det_saitoMatrix_ne_zero hdet_ne).of_comp N.subtype)
    (fun ⟨η, hη⟩ _ ↦ by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp
        (hspan.symm ▸ hη)
      exact (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mpr
        ⟨c, Subtype.ext (by simpa [Submodule.coe_sum] using hc)⟩)

end Helpers

/-! ### 1. Central multiarrangements and defining polynomial -/

section MultiDefiningPoly
variable {K σ τ : Type*} [Field K] [Fintype σ]

/-- The defining polynomial `Q(A, k) = ∏ H ∈ A, linearPoly H.rep ^ k H` of a central
multiarrangement `(A, k)` on `σ → K`. -/
noncomputable def multiDefiningPoly (A : Finset (ℙ K (Dual K (σ → K))))
    (k : ℙ K (Dual K (σ → K)) → ℕ) : MvPolynomial σ K :=
  ∏ H ∈ A, linearPoly H.rep ^ k H

lemma multiDefiningPoly_def (A : Finset (ℙ K (Dual K (σ → K)))) (k : ℙ K (Dual K (σ → K)) → ℕ) :
    multiDefiningPoly A k = ∏ H ∈ A, linearPoly H.rep ^ k H := by rfl

@[simp, grind =] theorem multiDefiningPoly_empty (k : ℙ K (Dual K (σ → K)) → ℕ) :
    multiDefiningPoly (∅ : Finset (ℙ K (Dual K (σ → K)))) k = 1 := Finset.prod_empty

@[simp] theorem multiDefiningPoly_insert [DecidableEq (ℙ K (Dual K (σ → K)))]
    {A : Finset (ℙ K (Dual K (σ → K)))} {H : ℙ K (Dual K (σ → K))} (hH : H ∉ A)
    (k : ℙ K (Dual K (σ → K)) → ℕ) :
    multiDefiningPoly (insert H A) k = linearPoly H.rep ^ k H * multiDefiningPoly A k :=
  Finset.prod_insert hH

@[simp, grind =] theorem multiDefiningPoly_zero (A : Finset (ℙ K (Dual K (σ → K)))) :
    multiDefiningPoly A (0 : ℙ K (Dual K (σ → K)) → ℕ) = 1 := by simp [multiDefiningPoly_def]

/-- The defining polynomial of any central multiarrangement is nonzero. -/
theorem multiDefiningPoly_ne_zero (A : Finset (ℙ K (Dual K (σ → K))))
    (k : ℙ K (Dual K (σ → K)) → ℕ) : multiDefiningPoly A k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun H _ ↦
    pow_ne_zero _ (mt linearPoly_eq_zero_iff.mp H.rep_ne_zero)

/-- `multiDefiningPoly A k` is homogeneous of degree `∑ H ∈ A, k H`. -/
theorem isHomogeneous_multiDefiningPoly (A : Finset (ℙ K (Dual K (σ → K))))
    (k : ℙ K (Dual K (σ → K)) → ℕ) :
    (multiDefiningPoly A k).IsHomogeneous (∑ H ∈ A, k H) := by
  rw [multiDefiningPoly_def]
  exact MvPolynomial.IsHomogeneous.prod A (fun H ↦ linearPoly H.rep ^ k H) k fun H _ ↦ by
    simpa [one_mul] using (isHomogeneous_linearPoly H.rep).pow (k H)

@[simp, grind =] theorem totalDegree_multiDefiningPoly (A : Finset (ℙ K (Dual K (σ → K))))
    (k : ℙ K (Dual K (σ → K)) → ℕ) :
    (multiDefiningPoly A k).totalDegree = ∑ H ∈ A, k H :=
  (isHomogeneous_multiDefiningPoly A k).totalDegree (multiDefiningPoly_ne_zero A k)

/-- With constant multiplicity `1`, `multiDefiningPoly A 1` recovers `definingPoly A`. -/
theorem multiDefiningPoly_one_eq_definingPoly (A : Finset (ℙ K (Dual K (σ → K)))) :
    multiDefiningPoly A 1 = definingPoly A := by simp [multiDefiningPoly_def, definingPoly_def]

/-- Transporting `multiDefiningPoly A k` along `e : (σ → K) ≃ₗ[K] (τ → K)` yields a polynomial
associated to `multiDefiningPoly (mapCentral e A) (k ∘ mapDual e.symm)`. -/
theorem associated_multiDefiningPoly_mapCentral [Fintype τ] (e : (σ → K) ≃ₗ[K] (τ → K))
    (A : Finset (ℙ K (Dual K (σ → K)))) (k : ℙ K (Dual K (σ → K)) → ℕ) :
    Associated (coordAlgEquiv e (multiDefiningPoly A k))
      (multiDefiningPoly (mapCentral e A) (k ∘ mapDual e.symm)) := by
  rw [multiDefiningPoly_def, multiDefiningPoly_def, mapCentral_def, Finset.prod_map, map_prod]
  refine associated_finset_prod A fun H _ ↦ ?_
  rw [map_pow, coordAlgEquiv_linearPoly]
  have hne : H.rep.comp e.symm.toLinearMap ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff e.symm.dualMap).mpr H.rep_ne_zero
  obtain ⟨u, hu⟩ : Associated (linearPoly (H.rep.comp e.symm.toLinearMap))
      (linearPoly (mapDual e H).rep) := by
    rw [associated_linearPoly_iff hne (mapDual e H).rep_ne_zero, Projectivization.mk_rep,
      mk_comp_symm_eq_mapDual e hne]
  have hp := congrArg (· ^ k H) hu
  have hk : (k ∘ mapDual e.symm) (mapDual e H) = k H := by simp [← mapDual_symm]
  rw [Equiv.coe_toEmbedding, hk]
  exact ⟨u ^ k H, by simpa [← mul_pow] using hp⟩

end MultiDefiningPoly

/-! ### 2. Multiarrangement logarithmic derivations -/

section LogDerMulti
variable {K σ τ : Type*} [Field K] [Fintype σ]

/-- The `MvPolynomial σ K`-submodule `D(A, k)` of logarithmic derivations of a central
multiarrangement `(A, k)`. -/
noncomputable def logDerMultiSubmodule (A : Finset (ℙ K (Dual K (σ → K))))
    (k : ℙ K (Dual K (σ → K)) → ℕ) :
    Submodule (MvPolynomial σ K) (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) where
  carrier := {θ | ∀ H ∈ A, linearPoly H.rep ^ k H ∣ θ (linearPoly H.rep)}
  add_mem' {θ₁ θ₂} h₁ h₂ H hH := by
    rw [FunLike.coe_add, Pi.add_apply]; exact dvd_add (h₁ H hH) (h₂ H hH)
  zero_mem' H _ := by simp
  smul_mem' p {θ} hθ H hH := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (hθ H hH) p

lemma logDerMultiSubmodule_def (A : Finset (ℙ K (Dual K (σ → K))))
    (k : ℙ K (Dual K (σ → K)) → ℕ) :
    (logDerMultiSubmodule A k : Set (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))) =
      {θ | ∀ H ∈ A, linearPoly H.rep ^ k H ∣ θ (linearPoly H.rep)} := by rfl

@[simp, grind =] theorem mem_logDerMultiSubmodule_iff {A : Finset (ℙ K (Dual K (σ → K)))}
    {k : ℙ K (Dual K (σ → K)) → ℕ} {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    θ ∈ logDerMultiSubmodule A k ↔ ∀ H ∈ A, linearPoly H.rep ^ k H ∣ θ (linearPoly H.rep) :=
  Iff.rfl

/-- Multiarrangement tangency divisibility along `H` is independent of the choice of nonzero
representative `α`. -/
theorem dvd_deriv_linearPoly_pow_iff_of_mk_eq {H : ℙ K (Dual K (σ → K))}
    {α : Dual K (σ → K)} (hα : α ≠ 0) (hH : Projectivization.mk K α hα = H) (m : ℕ)
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    linearPoly α ^ m ∣ θ (linearPoly α) ↔ linearPoly H.rep ^ m ∣ θ (linearPoly H.rep) := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K α H.rep hα H.rep_ne_zero).mp
    (by rw [hH, H.mk_rep])
  rw [← hc, Units.smul_def, linearPoly_smul, Derivation.leibniz, MvPolynomial.derivation_C,
    smul_zero, add_zero, smul_eq_mul, mul_pow, mul_comm (C (c : K) ^ m), mul_comm (C (c : K))]
  have hcu : IsUnit (C (c : K) : MvPolynomial σ K) := c.isUnit.map (C : K →+* MvPolynomial σ K)
  exact ((associated_mul_unit_left _ _ (hcu.pow m)).dvd_iff_dvd_left).trans
    ((associated_mul_unit_left _ _ hcu).dvd_iff_dvd_right)

/-- At constant multiplicity `1`, `logDerMultiSubmodule A 1` recovers `logDerSubmodule A`. -/
@[simp] theorem logDerMultiSubmodule_one_eq_logDerSubmodule
    (A : Finset (ℙ K (Dual K (σ → K)))) :
    logDerMultiSubmodule A 1 = logDerSubmodule A := by ext θ; simp

@[simp, grind =] theorem logDerMultiSubmodule_empty (k : ℙ K (Dual K (σ → K)) → ℕ) :
    logDerMultiSubmodule (∅ : Finset (ℙ K (Dual K (σ → K)))) k = ⊤ := by ext θ; simp

/-- At constant multiplicity `0`, `logDerMultiSubmodule A 0` is the full derivation module `⊤`. -/
@[simp, grind =] theorem logDerMultiSubmodule_zero_eq_top (A : Finset (ℙ K (Dual K (σ → K)))) :
    logDerMultiSubmodule A (0 : ℙ K (Dual K (σ → K)) → ℕ) = ⊤ := by ext θ; simp

/-- `logDerMultiSubmodule` is antitone in both `A` and pointwise in `k`. -/
theorem logDerMultiSubmodule_antitone {A₁ A₂ : Finset (ℙ K (Dual K (σ → K)))}
    {k₁ k₂ : ℙ K (Dual K (σ → K)) → ℕ} (hA : A₁ ⊆ A₂) (hk : k₁ ≤ k₂) :
    logDerMultiSubmodule A₂ k₂ ≤ logDerMultiSubmodule A₁ k₁ := fun _ hθ H hH ↦
  (pow_dvd_pow (linearPoly H.rep) (hk H)).trans (hθ H (hA hH))

/-- Every homogeneous component of a multiarrangement logarithmic derivation remains in
`logDerMultiSubmodule A k`. -/
theorem homogComponentDeriv_mem_logDerMultiSubmodule {A : Finset (ℙ K (Dual K (σ → K)))}
    {k : ℙ K (Dual K (σ → K)) → ℕ} {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : θ ∈ logDerMultiSubmodule A k) (d : ℕ) :
    homogComponentDeriv d θ ∈ logDerMultiSubmodule A k := by
  rw [mem_logDerMultiSubmodule_iff] at hθ ⊢; intro H hH
  obtain ⟨q, hq⟩ := hθ H hH; rw [homogComponentDeriv_apply_linearPoly, hq]
  exact homogeneousComponent_mul_of_isHomogeneous_deg
    ((isHomogeneous_linearPoly H.rep).pow (k H)) d

/-- Transport of derivations along `e : (σ → K) ≃ₗ[K] (τ → K)` preserves `logDerMultiSubmodule`
with transported multiplicity `k ∘ mapDual e.symm`. -/
theorem mem_logDerMultiSubmodule_transportDeriv_iff_mapCentral [Fintype τ]
    (e : (σ → K) ≃ₗ[K] (τ → K)) {A : Finset (ℙ K (Dual K (σ → K)))}
    {k : ℙ K (Dual K (σ → K)) → ℕ} {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    transportDeriv e θ ∈ logDerMultiSubmodule (mapCentral e A) (k ∘ mapDual e.symm) ↔
      θ ∈ logDerMultiSubmodule A k := by
  rw [mem_logDerMultiSubmodule_iff, mem_logDerMultiSubmodule_iff]
  refine ⟨fun h H hH ↦ ?_, fun h H' hH' ↦ ?_⟩
  · have hne : H.rep.comp e.symm.toLinearMap ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff e.symm.dualMap).mpr H.rep_ne_zero
    have h1 := h (mapDual e H) ((mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩)
    rw [show (k ∘ mapDual e.symm) (mapDual e H) = k H by simp [← mapDual_symm]] at h1
    have h2 := (dvd_deriv_linearPoly_pow_iff_of_mk_eq hne (mk_comp_symm_eq_mapDual e hne)
      (k H) (transportDeriv e θ)).mpr h1
    rw [← coordAlgEquiv_linearPoly e H.rep, transportDeriv_apply_coordAlgEquiv, ← map_pow] at h2
    exact (map_dvd_iff (coordAlgEquiv e)).mp h2
  · obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
    have hne : H.rep.comp e.symm.toLinearMap ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff e.symm.dualMap).mpr H.rep_ne_zero
    rw [show (k ∘ mapDual e.symm) (mapDual e H) = k H by simp [← mapDual_symm],
      ← dvd_deriv_linearPoly_pow_iff_of_mk_eq hne (mk_comp_symm_eq_mapDual e hne) (k H) _,
      ← coordAlgEquiv_linearPoly e H.rep, transportDeriv_apply_coordAlgEquiv, ← map_pow]
    exact map_dvd (coordAlgEquiv e) (h H hH)

end LogDerMulti

/-! ### 3. Affine logarithmic derivations and affine Saito's criterion -/

section AffineLogDer
variable {K σ ι : Type*} [Field K] [Fintype σ]

/-- The affine polynomial `linearPoly h.1 - C h.2` for `(h.1, h.2) : Dual K (σ → K) × K`. -/
noncomputable def affinePoly (h : Dual K (σ → K) × K) : MvPolynomial σ K := linearPoly h.1 - C h.2

lemma affinePoly_def (h : Dual K (σ → K) × K) : affinePoly h = linearPoly h.1 - C h.2 := by rfl

@[simp, grind =] theorem eval_affinePoly (v : σ → K) (h : Dual K (σ → K) × K) :
    MvPolynomial.eval v (affinePoly h) = h.1 v - h.2 := by simp [affinePoly_def]

theorem pderiv_affinePoly [DecidableEq σ] (i : σ) (h : Dual K (σ → K) × K) :
    pderiv i (affinePoly h) = C (h.1 (Pi.single i 1)) := by simp [affinePoly_def]

@[simp, grind =] theorem deriv_apply_affinePoly
    (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (h : Dual K (σ → K) × K) :
    θ (affinePoly h) = θ (linearPoly h.1) := by simp [affinePoly_def]

/-- For a nonzero linear part `h.1 ≠ 0`, `affinePoly h` has total degree `1`. -/
theorem totalDegree_affinePoly_of_ne_zero {h : Dual K (σ → K) × K} (hh : h.1 ≠ 0) :
    (affinePoly h).totalDegree = 1 := by
  have hle : (affinePoly h).totalDegree ≤ 1 := by
    rw [affinePoly_def]; exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (totalDegree_linearPoly_of_ne_zero hh).le (by simp))
  have hge : 1 ≤ (affinePoly h).totalDegree := by
    by_contra hlt; have h0 : (affinePoly h).totalDegree = 0 := by omega
    have hc := congrArg (homogeneousComponent 1) (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0)
    rw [affinePoly_def, map_sub,
      MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_linearPoly h.1),
      homogeneousComponent_C_eq, homogeneousComponent_C_eq] at hc
    simp only [↓reduceIte, one_ne_zero, sub_zero] at hc
    exact hh (linearPoly_eq_zero_iff.mp hc)
  omega

/-- For a nonzero linear part `h.1 ≠ 0`, `affinePoly h` is nonzero. -/
theorem affinePoly_ne_zero_of_ne_zero {h : Dual K (σ → K) × K} (hh : h.1 ≠ 0) :
    affinePoly h ≠ 0 := fun h0 ↦ by
  have ht := totalDegree_affinePoly_of_ne_zero hh
  rw [h0, MvPolynomial.totalDegree_zero] at ht; omega

/-- Over any field `K`, `affinePoly h` is irreducible whenever `h.1 ≠ 0`. -/
theorem irreducible_affinePoly {h : Dual K (σ → K) × K} (hh : h.1 ≠ 0) :
    Irreducible (affinePoly h) := by
  have hp := affinePoly_ne_zero_of_ne_zero hh
  have hdeg := totalDegree_affinePoly_of_ne_zero hh
  refine ⟨by rw [MvPolynomial.isUnit_iff_totalDegree_eq_zero hp, hdeg]; exact one_ne_zero, ?_⟩
  intro a b hab
  have ha : a ≠ 0 := fun h0 ↦ hp (by simp [hab, h0])
  have hb : b ≠ 0 := fun h0 ↦ hp (by simp [hab, h0])
  have hsum : a.totalDegree + b.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain ha hb, ← hab, hdeg]
  rw [MvPolynomial.isUnit_iff_totalDegree_eq_zero ha,
    MvPolynomial.isUnit_iff_totalDegree_eq_zero hb]; omega

/-- Over any field `K`, `affinePoly h` is prime whenever `h.1 ≠ 0`. -/
theorem prime_affinePoly {h : Dual K (σ → K) × K} (hh : h.1 ≠ 0) : Prime (affinePoly h) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_affinePoly hh)

/-- Two affine hyperplanes have associated `affinePoly` iff their pairs differ by a unit. -/
theorem associated_affinePoly_iff {h₁ h₂ : Dual K (σ → K) × K} :
    Associated (affinePoly h₁) (affinePoly h₂) ↔ ∃ c : Kˣ, h₂ = (c • h₁.1, (c : K) * h₁.2) := by
  constructor
  · rintro ⟨u, hu⟩; obtain ⟨c, hc⟩ := eq_C_of_isUnit u.isUnit; rw [hc] at hu
    have heq : affinePoly h₂ = C (c : K) * linearPoly h₁.1 - C ((c : K) * h₁.2) := by
      rw [← hu, affinePoly_def, sub_mul, map_mul, mul_comm (linearPoly h₁.1), mul_comm (C h₁.2)]
    have h1 := congrArg (homogeneousComponent 1) heq
    rw [affinePoly_def, map_sub, map_sub,
      MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_linearPoly h₂.1),
      homogeneousComponent_C_eq,
      MvPolynomial.homogeneousComponent_of_mem ((isHomogeneous_linearPoly h₁.1).C_mul (c : K)),
      homogeneousComponent_C_eq] at h1
    simp only [↓reduceIte, one_ne_zero, sub_zero] at h1
    have hlin : h₂.1 = c • h₁.1 :=
      linearPoly_injective (by rw [h1, Units.smul_def, linearPoly_smul])
    have hev := congrArg (MvPolynomial.eval (0 : σ → K)) heq
    simp only [eval_affinePoly, map_zero, zero_sub, map_sub, map_mul, eval_linearPoly,
      MvPolynomial.eval_C, mul_zero] at hev
    exact ⟨c, Prod.ext hlin (neg_inj.mp hev)⟩
  · rintro ⟨c, h2⟩
    refine ⟨Units.map (C : K →+* MvPolynomial σ K).toMonoidHom c, ?_⟩
    change affinePoly h₁ * C (c : K) = affinePoly h₂
    rw [h2, affinePoly_def, affinePoly_def, Units.smul_def, linearPoly_smul, map_mul,
      sub_mul, mul_comm (linearPoly h₁.1), mul_comm (C h₁.2)]

private lemma coordAlgEquiv_affinePoly {τ : Type*} [Fintype τ]
    (e : (σ → K) ≃ₗ[K] (τ → K)) (h : Dual K (σ → K) × K) :
    coordAlgEquiv e (affinePoly h) = affinePoly (h.1.comp e.symm.toLinearMap, h.2) := by
  rw [affinePoly_def, affinePoly_def, map_sub, coordAlgEquiv_linearPoly,
    ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]

/-- Predicate that distinct indices in `A` define pairwise non-associated affine polynomials. -/
def PairwiseNonAssocAffine (A : ι → Dual K (σ → K) × K) : Prop :=
  Pairwise fun i j ↦ ¬ Associated (affinePoly (A i)) (affinePoly (A j))

lemma pairwiseNonAssocAffine_def (A : ι → Dual K (σ → K) × K) :
    PairwiseNonAssocAffine A ↔
      Pairwise fun i j ↦ ¬ Associated (affinePoly (A i)) (affinePoly (A j)) := Iff.rfl

/-- The defining polynomial `∏ i, affinePoly (A i) ^ k i` of an indexed affine multiarrangement. -/
noncomputable def affineMultiDefiningPoly (A : ι → Dual K (σ → K) × K) (k : ι → ℕ) [Fintype ι] :
    MvPolynomial σ K := ∏ i : ι, affinePoly (A i) ^ k i

lemma affineMultiDefiningPoly_def (A : ι → Dual K (σ → K) × K) (k : ι → ℕ) [Fintype ι] :
    affineMultiDefiningPoly A k = ∏ i : ι, affinePoly (A i) ^ k i := by rfl

@[simp, grind =] theorem affineMultiDefiningPoly_zero (A : ι → Dual K (σ → K) × K) [Fintype ι] :
    affineMultiDefiningPoly A (0 : ι → ℕ) = 1 := by simp [affineMultiDefiningPoly_def]

/-- When `IsNonzeroAffine A`, `affineMultiDefiningPoly A k` is nonzero. -/
theorem affineMultiDefiningPoly_ne_zero [Fintype ι] {A : ι → Dual K (σ → K) × K}
    (hA : IsNonzeroAffine A) (k : ι → ℕ) : affineMultiDefiningPoly A k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦
    pow_ne_zero _ (affinePoly_ne_zero_of_ne_zero ((isNonzeroAffine_def _).mp hA i))

/-- When `IsNonzeroAffine A`, `affineMultiDefiningPoly A k` has total degree `∑ i, k i`. -/
theorem totalDegree_affineMultiDefiningPoly [Fintype ι]
    {A : ι → Dual K (σ → K) × K} (hA : IsNonzeroAffine A) (k : ι → ℕ) :
    (affineMultiDefiningPoly A k).totalDegree = ∑ i : ι, k i := by
  classical
  have hprod : ∀ s : Finset ι, (∏ i ∈ s, affinePoly (A i) ^ k i).totalDegree = ∑ i ∈ s, k i ∧
      ∏ i ∈ s, affinePoly (A i) ^ k i ≠ 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha1 := affinePoly_ne_zero_of_ne_zero ((isNonzeroAffine_def _).mp hA a)
      have ha_pow : (affinePoly (A a) ^ k a).totalDegree = k a ∧ affinePoly (A a) ^ k a ≠ 0 := by
        induction k a with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain ihn.2 ha1, ihn.1,
            totalDegree_affinePoly_of_ne_zero ((isNonzeroAffine_def _).mp hA a)]
          exact ⟨rfl, mul_ne_zero ihn.2 ha1⟩
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        MvPolynomial.totalDegree_mul_of_isDomain ha_pow.2 ih.2, ha_pow.1, ih.1]
      exact ⟨rfl, mul_ne_zero ha_pow.2 ih.2⟩
  exact (hprod Finset.univ).1

/-- The `MvPolynomial σ K`-submodule `D(A, k)` of logarithmic derivations of an indexed affine
multiarrangement `(A, k)`. -/
noncomputable def logDerAffineMultiSubmodule (A : ι → Dual K (σ → K) × K) (k : ι → ℕ) :
    Submodule (MvPolynomial σ K) (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) where
  carrier := {θ | ∀ i : ι, affinePoly (A i) ^ k i ∣ θ (affinePoly (A i))}
  add_mem' {θ₁ θ₂} h₁ h₂ i := by
    rw [FunLike.coe_add, Pi.add_apply]; exact dvd_add (h₁ i) (h₂ i)
  zero_mem' i := by simp
  smul_mem' p {θ} hθ i := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (hθ i) p

lemma logDerAffineMultiSubmodule_def (A : ι → Dual K (σ → K) × K) (k : ι → ℕ) :
    (logDerAffineMultiSubmodule A k : Set (Derivation K (MvPolynomial σ K) (MvPolynomial σ K))) =
      {θ | ∀ i : ι, affinePoly (A i) ^ k i ∣ θ (affinePoly (A i))} := by rfl

@[simp, grind =] theorem mem_logDerAffineMultiSubmodule_iff {A : ι → Dual K (σ → K) × K}
    {k : ι → ℕ} {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    θ ∈ logDerAffineMultiSubmodule A k ↔ ∀ i : ι, affinePoly (A i) ^ k i ∣ θ (affinePoly (A i)) :=
  Iff.rfl

/-- The `MvPolynomial σ K`-submodule `D(A)` of logarithmic derivations of an indexed affine
arrangement `A` (`k = 1`). -/
noncomputable def logDerAffineSubmodule (A : ι → Dual K (σ → K) × K) :
    Submodule (MvPolynomial σ K) (Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :=
  logDerAffineMultiSubmodule A 1

lemma logDerAffineSubmodule_def (A : ι → Dual K (σ → K) × K) :
    logDerAffineSubmodule A = logDerAffineMultiSubmodule A 1 := by rfl

@[simp, grind =] theorem mem_logDerAffineSubmodule_iff {A : ι → Dual K (σ → K) × K}
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    θ ∈ logDerAffineSubmodule A ↔ ∀ i : ι, affinePoly (A i) ∣ θ (affinePoly (A i)) := by
  simp [logDerAffineSubmodule_def]

section AffineSaito
variable [DecidableEq σ]

private lemma affinePoly_pow_dvd_det_of_forall {h : Dual K (σ → K) × K} (hh : h.1 ≠ 0) (m : ℕ)
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j : σ, affinePoly h ^ m ∣ θ j (affinePoly h)) :
    affinePoly h ^ m ∣ (saitoMatrix θ).det := by
  obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hh
  let e := shearToCoordEquiv h.1 i₀ hi₀
  let h' : Dual K (σ → K) × K := (LinearMap.proj (R := K) i₀, h.2)
  have hmap : coordAlgEquiv e (affinePoly h) = affinePoly h' := by
    rw [coordAlgEquiv_affinePoly, shearToCoordEquiv_dual h.1 i₀ hi₀]
  have hdvd_row : ∀ j : σ, affinePoly h' ^ m ∣
      saitoMatrix (fun l ↦ transportDeriv e (θ l)) i₀ j := fun j ↦ by
    rw [saitoMatrix_apply, ← linearPoly_proj (K := K) i₀,
      show LinearMap.proj (R := K) i₀ = h'.1 from rfl, ← deriv_apply_affinePoly,
      ← hmap, transportDeriv_apply_coordAlgEquiv, ← map_pow]
    exact map_dvd (coordAlgEquiv e) (hθ j)
  have hdvd_det : affinePoly h' ^ m ∣ (saitoMatrix fun l ↦ transportDeriv e (θ l)).det := by
    rw [Matrix.det_apply]; refine Finset.dvd_sum fun π _ ↦ ?_
    have hp0 : affinePoly h' ^ m ∣
        saitoMatrix (fun l ↦ transportDeriv e (θ l)) (π (π.symm i₀)) (π.symm i₀) := by
      rw [π.apply_symm_apply]; exact hdvd_row (π.symm i₀)
    have hp : affinePoly h' ^ m ∣
        ∏ j : σ, saitoMatrix (fun l ↦ transportDeriv e (θ l)) (π j) j :=
      hp0.trans (Finset.dvd_prod_of_mem
        (fun j ↦ saitoMatrix (fun l ↦ transportDeriv e (θ l)) (π j) j)
        (Finset.mem_univ (π.symm i₀)))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> rw [hs]
    · simpa using hp
    · simpa using dvd_neg.mpr hp
  rw [← hmap, ← map_pow] at hdvd_det
  exact (map_dvd_iff (coordAlgEquiv e)).mp
    (hdvd_det.trans (associated_det_saitoMatrix_transportDeriv e θ).dvd)

/-- **Affine Saito divisibility**: if `A` has nonzero linear parts and pairwise non-associated
affine polynomials, then `affineMultiDefiningPoly A k ∣ (saitoMatrix θ).det`. -/
theorem affineMultiDefiningPoly_dvd_det_saitoMatrix [Fintype ι] {A : ι → Dual K (σ → K) × K}
    (hA : IsNonzeroAffine A) (hpair : PairwiseNonAssocAffine A) {k : ι → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j : σ, θ j ∈ logDerAffineMultiSubmodule A k) :
    affineMultiDefiningPoly A k ∣ (saitoMatrix θ).det := by
  have hA' := (isNonzeroAffine_def _).mp hA
  rw [affineMultiDefiningPoly_def]
  refine prod_pow_dvd_of_forall_pow_dvd (fun i _ ↦ prime_affinePoly (hA' i))
    (fun i _ j _ hij hdiv ↦ hpair hij ((irreducible_affinePoly (hA' i)).associated_of_dvd
      (irreducible_affinePoly (hA' j)) hdiv))
    (fun i _ ↦ affinePoly_pow_dvd_det_of_forall (hA' i) (k i)
      fun j ↦ mem_logDerAffineMultiSubmodule_iff.mp (hθ j) i)

private lemma cramer_smul_mem_span_affineMulti [Fintype ι] {A : ι → Dual K (σ → K) × K}
    (hA : IsNonzeroAffine A) (hpair : PairwiseNonAssocAffine A) {k : ι → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerAffineMultiSubmodule A k) {u : MvPolynomial σ K}
    (hdet : Associated (saitoMatrix θ).det (affineMultiDefiningPoly A k * u))
    {ξ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hξ : ξ ∈ logDerAffineMultiSubmodule A k) :
    ∃ b : σ → MvPolynomial σ K, ∑ j : σ, b j • θ j = u • ξ := by
  obtain ⟨w, hw⟩ := hdet.symm
  let M := saitoMatrix θ; let rhs : σ → MvPolynomial σ K := fun i ↦ ξ (X i)
  have hdvd : ∀ j : σ, affineMultiDefiningPoly A k ∣ M.cramer rhs j := fun j ↦ by
    rw [Matrix.cramer_apply, show M.updateCol j rhs = saitoMatrix (Function.update θ j ξ) from
      Matrix.ext fun i l ↦ by by_cases hl : l = j <;> simp [M, rhs, hl, saitoMatrix_apply]]
    exact affineMultiDefiningPoly_dvd_det_saitoMatrix hA hpair fun l ↦ by
      by_cases hl : l = j <;> simp [hl, hξ, hθ]
  choose a ha using hdvd
  refine ⟨fun j ↦ (w⁻¹ : (MvPolynomial σ K)ˣ) * a j, deriv_ext_X fun i ↦
    mul_left_cancel₀ (affineMultiDefiningPoly_ne_zero hA k) (mul_left_cancel₀ w.ne_zero ?_)⟩
  have hcram := congrFun (Matrix.mulVec_cramer M rhs) i
  rw [Matrix.mulVec, dotProduct] at hcram; simp only [Pi.smul_apply, smul_eq_mul] at hcram
  rw [deriv_sum_apply, Finset.mul_sum, Finset.mul_sum]
  calc ∑ j : σ, (w : MvPolynomial σ K) * (affineMultiDefiningPoly A k *
          (((w⁻¹ : (MvPolynomial σ K)ˣ) * a j) • θ j) (X i)) =
        ∑ j : σ, M i j * (affineMultiDefiningPoly A k * a j) :=
          Finset.sum_congr rfl fun j _ ↦ by
            simp only [M, saitoMatrix_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
            rw [show (w : MvPolynomial σ K) * (affineMultiDefiningPoly A k *
              (((w⁻¹ : (MvPolynomial σ K)ˣ) * a j) * θ j (X i))) =
              ((w : MvPolynomial σ K) * (w⁻¹ : (MvPolynomial σ K)ˣ)) *
                (θ j (X i) * (affineMultiDefiningPoly A k * a j)) by ring, Units.mul_inv, one_mul]
    _ = ∑ j : σ, M i j * M.cramer rhs j := Finset.sum_congr rfl fun j _ ↦ by rw [← ha j]
    _ = M.det * ξ (X i) := hcram
    _ = (w : MvPolynomial σ K) * (affineMultiDefiningPoly A k * (u • ξ) (X i)) := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; rw [← hw]; ring

/-- **Affine Saito sufficiency**: if `θ j ∈ logDerAffineMultiSubmodule A k` and
`Associated (saitoMatrix θ).det (affineMultiDefiningPoly A k)`, then `θ` spans
`logDerAffineMultiSubmodule A k`. -/
theorem span_eq_logDerAffineMultiSubmodule_of_associated_det [Fintype ι]
    {A : ι → Dual K (σ → K) × K} (hA : IsNonzeroAffine A) (hpair : PairwiseNonAssocAffine A)
    {k : ι → ℕ} {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerAffineMultiSubmodule A k)
    (hdet : Associated (saitoMatrix θ).det (affineMultiDefiningPoly A k)) :
    Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerAffineMultiSubmodule A k :=
  le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hθ j)) fun η hη ↦
    (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mpr <| by
      simpa [one_smul] using cramer_smul_mem_span_affineMulti hA hpair
        (u := (1 : MvPolynomial σ K)) hθ (by simpa [mul_one] using hdet) hη

/-- The `MvPolynomial σ K`-basis of `logDerAffineMultiSubmodule A k` provided by the affine
Saito criterion. -/
noncomputable def affineMultiSaitoBasis [Fintype ι] {A : ι → Dual K (σ → K) × K}
    (hA : IsNonzeroAffine A) (hpair : PairwiseNonAssocAffine A) {k : ι → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerAffineMultiSubmodule A k)
    (hdet : Associated (saitoMatrix θ).det (affineMultiDefiningPoly A k)) :
    Module.Basis σ (MvPolynomial σ K) (logDerAffineMultiSubmodule A k) :=
  mkSubmoduleBasis hθ (fun h0 ↦ affineMultiDefiningPoly_ne_zero hA k (by
    obtain ⟨u, hu⟩ := hdet; rw [h0, zero_mul] at hu; exact hu.symm))
    (span_eq_logDerAffineMultiSubmodule_of_associated_det hA hpair hθ hdet)

@[simp] theorem affineMultiSaitoBasis_apply [Fintype ι] {A : ι → Dual K (σ → K) × K}
    (hA : IsNonzeroAffine A) (hpair : PairwiseNonAssocAffine A) {k : ι → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerAffineMultiSubmodule A k)
    (hdet : Associated (saitoMatrix θ).det (affineMultiDefiningPoly A k)) (j : σ) :
    (affineMultiSaitoBasis hA hpair hθ hdet j :
      Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) = θ j := by
  simp [affineMultiSaitoBasis, mkSubmoduleBasis]

private lemma not_pow_succ_dvd_det_of_span_coord_affine [Finite ι] {A : ι → Dual K (σ → K) × K}
    (hA : IsNonzeroAffine A) (hpair : PairwiseNonAssocAffine A) {k : ι → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hspan : Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerAffineMultiSubmodule A k)
    (i₀ : ι) {j₀ : σ} (hproj : (A i₀).1 = LinearMap.proj (R := K) j₀) :
    ¬ (affinePoly (A i₀) ^ (k i₀ + 1) ∣ (saitoMatrix θ).det) := by
  classical
  let _ := Fintype.ofFinite ι
  have hA' := (isNonzeroAffine_def _).mp hA
  set Q := affineMultiDefiningPoly A k
  set Q' := ∏ i ∈ Finset.univ.erase i₀, affinePoly (A i) ^ k i
  have hQQ' : Q = affinePoly (A i₀) ^ k i₀ * Q' := by
    change affineMultiDefiningPoly A k = _
    rw [affineMultiDefiningPoly_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  let dcol : σ → MvPolynomial σ K := fun j ↦ if j = j₀ then Q else Q'
  have hdvd : (saitoMatrix θ).det ∣ ∏ j : σ, dcol j :=
    det_dvd_prod_of_span_diagonal fun j ↦ hspan.symm ▸
      mem_logDerAffineMultiSubmodule_iff.mpr fun i ↦ by
        by_cases hj : j = j₀
        · subst hj
          simpa [dcol, Q, affineMultiDefiningPoly_def] using
            dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
        · simp only [dcol, hj, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          by_cases hi : i = i₀
          · subst hi; rw [pderiv_affinePoly, hproj, LinearMap.proj_apply,
              Pi.single_eq_of_ne (Ne.symm hj), map_zero, mul_zero]; exact dvd_zero _
          · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _
              (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)) _
  have hprod : ∏ j : σ, dcol j =
      affinePoly (A i₀) ^ k i₀ * (Q' * ∏ _j ∈ Finset.univ.erase j₀, Q') := by
    rw [← Finset.mul_prod_erase Finset.univ dcol (Finset.mem_univ j₀)]
    simp only [dcol, ↓reduceIte, hQQ', mul_assoc]; congr 2
    exact Finset.prod_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)
  intro hpow
  have hp_dvd : affinePoly (A i₀) ∣ Q' * ∏ _j ∈ Finset.univ.erase j₀, Q' := by
    have h1 := hpow.trans hdvd; rw [pow_succ, hprod] at h1
    exact (mul_dvd_mul_iff_left
      (pow_ne_zero (k i₀) (affinePoly_ne_zero_of_ne_zero (hA' i₀)))).mp h1
  have hprime := prime_affinePoly (hA' i₀)
  have hnot_Q' : ¬ (affinePoly (A i₀) ∣ Q') := by
    rw [prime_dvd_finset_prod_iff hprime]; rintro ⟨i, hi, hdiv⟩
    exact hpair (Finset.ne_of_mem_erase hi).symm
      ((irreducible_affinePoly (hA' i₀)).associated_of_dvd (irreducible_affinePoly (hA' i))
        (hprime.dvd_of_dvd_pow hdiv))
  rcases hprime.dvd_or_dvd hp_dvd with h1 | h2
  · exact hnot_Q' h1
  · rw [prime_dvd_finset_prod_iff hprime] at h2; obtain ⟨_, _, h1⟩ := h2; exact hnot_Q' h1

/-- **Affine Saito necessity**: if `θ` spans `logDerAffineMultiSubmodule A k`, then
`(saitoMatrix θ).det` is associated to `affineMultiDefiningPoly A k`. -/
theorem associated_det_saitoMatrix_of_span_affineMulti [Fintype ι] {A : ι → Dual K (σ → K) × K}
    (hA : IsNonzeroAffine A) (hpair : PairwiseNonAssocAffine A) {k : ι → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hspan : Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerAffineMultiSubmodule A k) :
    Associated (saitoMatrix θ).det (affineMultiDefiningPoly A k) := by
  have hA' := (isNonzeroAffine_def _).mp hA
  have hθ : ∀ j, θ j ∈ logDerAffineMultiSubmodule A k :=
    fun j ↦ hspan ▸ Submodule.subset_span ⟨j, rfl⟩
  have hdvd_pow : (saitoMatrix θ).det ∣ affineMultiDefiningPoly A k ^ Fintype.card σ := by
    simpa using det_dvd_prod_of_span_diagonal (θ := θ) (dcol := fun _ ↦ affineMultiDefiningPoly A k)
      fun m ↦ hspan.symm ▸ mem_logDerAffineMultiSubmodule_iff.mpr fun i ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, affineMultiDefiningPoly_def]
        exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have hdet_ne : (saitoMatrix θ).det ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd_pow
    exact pow_ne_zero _ (affineMultiDefiningPoly_ne_zero hA k) hdvd_pow
  obtain ⟨q, hq⟩ := affineMultiDefiningPoly_dvd_det_saitoMatrix hA hpair hθ
  have hq_ne : q ≠ 0 := fun h0 ↦ hdet_ne (by simp [hq, h0])
  have hunit : IsUnit q := by
    by_contra hnu
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq_ne
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    have hp_Q : p ∣ affineMultiDefiningPoly A k := hp_prime.dvd_of_dvd_pow
      ((hp_dvd.trans (dvd_mul_left q (affineMultiDefiningPoly A k))).trans (hq ▸ hdvd_pow))
    rw [affineMultiDefiningPoly_def, prime_dvd_finset_prod_iff hp_prime] at hp_Q
    obtain ⟨i₀, _, hp_i⟩ := hp_Q
    have hi_pow : affinePoly (A i₀) ^ (k i₀ + 1) ∣ (saitoMatrix θ).det := by
      classical
      rw [hq, affineMultiDefiningPoly_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), pow_succ, mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right ((hp_irr.associated_of_dvd
        (irreducible_affinePoly (hA' i₀)) (hp_prime.dvd_of_dvd_pow hp_i)).symm.dvd.trans hp_dvd) _)
    obtain ⟨j₀, hj₀⟩ := exists_coord_ne_zero (hA' i₀)
    let e := shearToCoordEquiv (A i₀).1 j₀ hj₀
    let A' : ι → Dual K (σ → K) × K := fun i ↦ ((A i).1.comp e.symm.toLinearMap, (A i).2)
    have hA'' : IsNonzeroAffine A' := (isNonzeroAffine_def _).mpr fun i ↦
      (LinearEquiv.map_ne_zero_iff e.symm.dualMap).mpr (hA' i)
    have hpair' : PairwiseNonAssocAffine A' := fun i j hij ⟨u, hu⟩ ↦ hpair hij <| by
      simp only [A', ← coordAlgEquiv_affinePoly] at hu
      have hu' := congrArg (coordAlgEquiv e).symm hu
      rw [map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hu'
      exact ⟨u.map (coordAlgEquiv e).symm.toMonoidHom, hu'⟩
    have hmem_e : ∀ η : Derivation K (MvPolynomial σ K) (MvPolynomial σ K),
        transportDeriv e η ∈ logDerAffineMultiSubmodule A' k ↔ η ∈ logDerAffineMultiSubmodule A k :=
      fun η ↦ by simp only [mem_logDerAffineMultiSubmodule_iff, A', ← coordAlgEquiv_affinePoly,
        ← map_pow, transportDeriv_apply_coordAlgEquiv, map_dvd_iff (coordAlgEquiv e)]
    have hspan' : Submodule.span (MvPolynomial σ K)
        (Set.range fun j ↦ transportDeriv e (θ j)) = logDerAffineMultiSubmodule A' k := by
      refine le_antisymm (Submodule.span_le.mpr (by
        rintro _ ⟨j, rfl⟩; exact (hmem_e (θ j)).mpr (hθ j))) fun ξ hξ ↦ ?_
      have hback : transportDeriv e.symm ξ ∈ logDerAffineMultiSubmodule A k := by
        rw [← hmem_e, ← transportDeriv_trans, LinearEquiv.symm_trans_self, transportDeriv_refl]
        exact hξ
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp
        (hspan.symm ▸ hback)
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun j ↦ coordAlgEquiv e (c j), ?_⟩
      have hsum : ∀ s : Finset σ, transportDeriv e (∑ j ∈ s, c j • θ j) =
          ∑ j ∈ s, coordAlgEquiv e (c j) • transportDeriv e (θ j) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            transportDeriv_add, transportDeriv_smul, ih]
      rw [← hsum Finset.univ, hc, ← transportDeriv_trans, LinearEquiv.symm_trans_self,
        transportDeriv_refl]
    refine not_pow_succ_dvd_det_of_span_coord_affine hA'' hpair' hspan' i₀
      (shearToCoordEquiv_dual (A i₀).1 j₀ hj₀) ?_
    rw [show affinePoly (A' i₀) ^ (k i₀ + 1) = coordAlgEquiv e (affinePoly (A i₀) ^ (k i₀ + 1))
      by simp [A', coordAlgEquiv_affinePoly, map_pow]]
    exact (map_dvd (coordAlgEquiv e) hi_pow).trans
      (associated_det_saitoMatrix_transportDeriv e θ).symm.dvd
  obtain ⟨u, rfl⟩ := hunit; exact ⟨u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩

/-- **Affine Saito's criterion** (span form). -/
theorem affine_saito_criterion_span [Fintype ι] {A : ι → Dual K (σ → K) × K}
    (hA : IsNonzeroAffine A) (hpair : PairwiseNonAssocAffine A) {k : ι → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerAffineMultiSubmodule A k ↔
      (∀ j, θ j ∈ logDerAffineMultiSubmodule A k) ∧
        Associated (saitoMatrix θ).det (affineMultiDefiningPoly A k) :=
  ⟨fun hspan ↦ ⟨fun j ↦ hspan ▸ Submodule.subset_span ⟨j, rfl⟩,
      associated_det_saitoMatrix_of_span_affineMulti hA hpair hspan⟩,
    fun ⟨hθ, hdet⟩ ↦ span_eq_logDerAffineMultiSubmodule_of_associated_det hA hpair hθ hdet⟩

private lemma homogeneousComponent_det_saitoMatrix_eq
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hdeg : ∀ i j : σ, (θ j (X i)).totalDegree ≤ d j) :
    (saitoMatrix θ).det.totalDegree ≤ ∑ j : σ, d j ∧
      homogeneousComponent (∑ j : σ, d j) (saitoMatrix θ).det =
        (saitoMatrix fun j ↦ homogComponentDeriv (d j) (θ j)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, map_sum]
  refine ⟨MvPolynomial.totalDegree_finsetSum_le fun π _ ↦ ?_, Finset.sum_congr rfl fun π _ ↦ ?_⟩
  · have h1 := (homogeneousComponent_finset_prod_of_totalDegree_le Finset.univ
      (fun j ↦ saitoMatrix θ (π j) j) d fun j _ ↦ by rw [saitoMatrix_apply]; exact hdeg (π j) j).1
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
    · simpa using h1
    · simpa using (MvPolynomial.totalDegree_neg _).le.trans h1
  · have h2 := (homogeneousComponent_finset_prod_of_totalDegree_le Finset.univ
      (fun j ↦ saitoMatrix θ (π j) j) d fun j _ ↦ by rw [saitoMatrix_apply]; exact hdeg (π j) j).2
    have hprod : ∏ j : σ, homogeneousComponent (d j) (saitoMatrix θ (π j) j) =
        ∏ j : σ, saitoMatrix (fun k ↦ homogComponentDeriv (d k) (θ k)) (π j) j :=
      Finset.prod_congr rfl fun j _ ↦ by simp [saitoMatrix_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
    · simpa [hprod] using h2
    · simpa [hprod, map_neg] using congrArg Neg.neg h2

/-- **Highest-degree-part affine Saito criterion** (span form): if `θ j` is in
`logDerAffineMultiSubmodule A k` with coordinate degrees bounded by `d j`,
`∑ j, d j = ∑ i, k i`, and nonzero leading Saito determinant, then `θ` spans
`logDerAffineMultiSubmodule A k`. -/
theorem span_eq_logDerAffineMultiSubmodule_of_leading_det [Fintype ι] {A : ι → Dual K (σ → K) × K}
    (hA : IsNonzeroAffine A) (hpair : PairwiseNonAssocAffine A) {k : ι → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθ : ∀ j, θ j ∈ logDerAffineMultiSubmodule A k)
    (hdeg : ∀ i j : σ, (θ j (X i)).totalDegree ≤ d j)
    (hlead : (saitoMatrix fun j ↦ homogComponentDeriv (d j) (θ j)).det ≠ 0)
    (hsum : ∑ j : σ, d j = ∑ i : ι, k i) :
    Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerAffineMultiSubmodule A k := by
  obtain ⟨hd_le, hhom⟩ := homogeneousComponent_det_saitoMatrix_eq hdeg
  have hdet_ne : (saitoMatrix θ).det ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hhom; exact hlead hhom.symm
  have hd_ge : ∑ j : σ, d j ≤ (saitoMatrix θ).det.totalDegree := by
    by_contra hlt
    have h0 := MvPolynomial.homogeneousComponent_eq_zero (∑ j, d j) (saitoMatrix θ).det (by omega)
    rw [hhom] at h0; exact hlead h0
  obtain ⟨q, hq⟩ := affineMultiDefiningPoly_dvd_det_saitoMatrix hA hpair hθ
  have hq0 : q ≠ 0 := fun h0 ↦ hdet_ne (by simp [hq, h0])
  have htd := congrArg MvPolynomial.totalDegree hq
  rw [le_antisymm hd_le hd_ge, hsum, MvPolynomial.totalDegree_mul_of_isDomain
    (affineMultiDefiningPoly_ne_zero hA k) hq0, totalDegree_affineMultiDefiningPoly hA k] at htd
  obtain ⟨u, rfl⟩ := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hq0).mpr (by omega)
  exact span_eq_logDerAffineMultiSubmodule_of_associated_det hA hpair hθ
    ⟨u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩

/-- The `MvPolynomial σ K`-basis of `logDerAffineMultiSubmodule A k` provided by the highest-degree
leading-term affine Saito criterion. -/
noncomputable def affineMultiSaitoBasisOfLeading [Fintype ι] {A : ι → Dual K (σ → K) × K}
    (hA : IsNonzeroAffine A) (hpair : PairwiseNonAssocAffine A) {k : ι → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθ : ∀ j, θ j ∈ logDerAffineMultiSubmodule A k)
    (hdeg : ∀ i j : σ, (θ j (X i)).totalDegree ≤ d j)
    (hlead : (saitoMatrix fun j ↦ homogComponentDeriv (d j) (θ j)).det ≠ 0)
    (hsum : ∑ j : σ, d j = ∑ i : ι, k i) :
    Module.Basis σ (MvPolynomial σ K) (logDerAffineMultiSubmodule A k) :=
  mkSubmoduleBasis hθ (fun h0 ↦ by
    have hhom := (homogeneousComponent_det_saitoMatrix_eq hdeg).2
    rw [h0, map_zero] at hhom; exact hlead hhom.symm)
    (span_eq_logDerAffineMultiSubmodule_of_leading_det hA hpair hθ hdeg hlead hsum)

@[simp] theorem affineMultiSaitoBasisOfLeading_apply [Fintype ι] {A : ι → Dual K (σ → K) × K}
    (hA : IsNonzeroAffine A) (hpair : PairwiseNonAssocAffine A) {k : ι → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθ : ∀ j, θ j ∈ logDerAffineMultiSubmodule A k)
    (hdeg : ∀ i j : σ, (θ j (X i)).totalDegree ≤ d j)
    (hlead : (saitoMatrix fun j ↦ homogComponentDeriv (d j) (θ j)).det ≠ 0)
    (hsum : ∑ j : σ, d j = ∑ i : ι, k i) (j : σ) :
    (affineMultiSaitoBasisOfLeading hA hpair hθ hdeg hlead hsum j :
      Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) = θ j := by
  simp [affineMultiSaitoBasisOfLeading, mkSubmoduleBasis]

end AffineSaito
end AffineLogDer

/-! ### 4. Ziegler–Saito criterion for central multiarrangements -/

section ZieglerSaito
variable {K σ : Type*} [Field K]
private noncomputable def centralAsAffine (A : Finset (ℙ K (Dual K (σ → K)))) :
    ↥A → Dual K (σ → K) × K := fun H ↦ (H.val.rep, 0)

private lemma isNonzeroAffine_centralAsAffine (A : Finset (ℙ K (Dual K (σ → K)))) :
    IsNonzeroAffine (centralAsAffine A) := (isNonzeroAffine_def _).mpr fun H ↦ H.val.rep_ne_zero

private lemma pairwiseNonAssocAffine_centralAsAffine [Fintype σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) : PairwiseNonAssocAffine (centralAsAffine A) :=
  fun H₁ H₂ hne hassoc ↦ hne <| Subtype.ext <| by
    have h1 : Associated (linearPoly H₁.val.rep) (linearPoly H₂.val.rep) := by
      simpa [centralAsAffine, affinePoly_def] using hassoc
    rwa [associated_linearPoly_iff H₁.val.rep_ne_zero H₂.val.rep_ne_zero,
      H₁.val.mk_rep, H₂.val.mk_rep] at h1

private lemma affineMultiDefiningPoly_centralAsAffine [Fintype σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) (k : ℙ K (Dual K (σ → K)) → ℕ) :
    affineMultiDefiningPoly (centralAsAffine A) (k ∘ Subtype.val) = multiDefiningPoly A k := by
  rw [affineMultiDefiningPoly_def, multiDefiningPoly_def, ← Finset.prod_coe_sort A]
  exact Finset.prod_congr rfl fun H _ ↦ by simp [centralAsAffine, affinePoly_def]

private lemma logDerAffineMultiSubmodule_centralAsAffine [Fintype σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) (k : ℙ K (Dual K (σ → K)) → ℕ) :
    logDerAffineMultiSubmodule (centralAsAffine A) (k ∘ Subtype.val) =
      logDerMultiSubmodule A k := by ext θ; simp [centralAsAffine, affinePoly_def, Subtype.forall]

variable [Fintype σ] [DecidableEq σ]
/-- **Ziegler–Saito divisibility**: if `θ j ∈ logDerMultiSubmodule A k` for every `j`, then
`multiDefiningPoly A k ∣ (saitoMatrix θ).det`. -/
theorem multiDefiningPoly_dvd_det_saitoMatrix {A : Finset (ℙ K (Dual K (σ → K)))}
    {k : ℙ K (Dual K (σ → K)) → ℕ} {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j : σ, θ j ∈ logDerMultiSubmodule A k) :
    multiDefiningPoly A k ∣ (saitoMatrix θ).det := by
  rw [← affineMultiDefiningPoly_centralAsAffine A k]
  exact affineMultiDefiningPoly_dvd_det_saitoMatrix (isNonzeroAffine_centralAsAffine A)
    (pairwiseNonAssocAffine_centralAsAffine A)
    (fun j ↦ (logDerAffineMultiSubmodule_centralAsAffine A k).symm ▸ hθ j)

/-- **Ziegler–Saito sufficiency**: if `θ j ∈ logDerMultiSubmodule A k` and `(saitoMatrix θ).det` is
associated to `multiDefiningPoly A k`, then `θ` spans `logDerMultiSubmodule A k`. -/
theorem span_eq_logDerMultiSubmodule_of_associated_det {A : Finset (ℙ K (Dual K (σ → K)))}
    {k : ℙ K (Dual K (σ → K)) → ℕ} {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerMultiSubmodule A k)
    (hdet : Associated (saitoMatrix θ).det (multiDefiningPoly A k)) :
    Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerMultiSubmodule A k := by
  rw [← logDerAffineMultiSubmodule_centralAsAffine A k]
  exact span_eq_logDerAffineMultiSubmodule_of_associated_det (isNonzeroAffine_centralAsAffine A)
    (pairwiseNonAssocAffine_centralAsAffine A)
    (fun j ↦ (logDerAffineMultiSubmodule_centralAsAffine A k).symm ▸ hθ j)
    (by rwa [affineMultiDefiningPoly_centralAsAffine])

/-- The `MvPolynomial σ K`-basis of `logDerMultiSubmodule A k` provided by the Ziegler–Saito
criterion. -/
noncomputable def multiSaitoBasis {A : Finset (ℙ K (Dual K (σ → K)))}
    {k : ℙ K (Dual K (σ → K)) → ℕ} {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerMultiSubmodule A k)
    (hdet : Associated (saitoMatrix θ).det (multiDefiningPoly A k)) :
    Module.Basis σ (MvPolynomial σ K) (logDerMultiSubmodule A k) :=
  mkSubmoduleBasis hθ (fun h0 ↦ multiDefiningPoly_ne_zero A k (by
    obtain ⟨u, hu⟩ := hdet; rw [h0, zero_mul] at hu; exact hu.symm))
    (span_eq_logDerMultiSubmodule_of_associated_det hθ hdet)

@[simp] theorem multiSaitoBasis_apply {A : Finset (ℙ K (Dual K (σ → K)))}
    {k : ℙ K (Dual K (σ → K)) → ℕ} {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerMultiSubmodule A k)
    (hdet : Associated (saitoMatrix θ).det (multiDefiningPoly A k)) (j : σ) :
    (multiSaitoBasis hθ hdet j : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) = θ j := by
  simp [multiSaitoBasis, mkSubmoduleBasis]

/-- **Ziegler–Saito necessity**: if `θ` spans `logDerMultiSubmodule A k`, then
`(saitoMatrix θ).det` is associated to `multiDefiningPoly A k`. -/
theorem associated_det_saitoMatrix_of_span_multi {A : Finset (ℙ K (Dual K (σ → K)))}
    {k : ℙ K (Dual K (σ → K)) → ℕ} {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hspan : Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerMultiSubmodule A k) :
    Associated (saitoMatrix θ).det (multiDefiningPoly A k) := by
  rw [← affineMultiDefiningPoly_centralAsAffine A k]
  exact associated_det_saitoMatrix_of_span_affineMulti (isNonzeroAffine_centralAsAffine A)
    (pairwiseNonAssocAffine_centralAsAffine A)
    (hspan.trans (logDerAffineMultiSubmodule_centralAsAffine A k).symm)

/-- **Ziegler–Saito criterion** (span form) for central multiarrangements. -/
theorem multi_saito_criterion_span {A : Finset (ℙ K (Dual K (σ → K)))}
    {k : ℙ K (Dual K (σ → K)) → ℕ} {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerMultiSubmodule A k ↔
      (∀ j, θ j ∈ logDerMultiSubmodule A k) ∧
        Associated (saitoMatrix θ).det (multiDefiningPoly A k) :=
  ⟨fun hspan ↦ ⟨fun j ↦ hspan ▸ Submodule.subset_span ⟨j, rfl⟩,
      associated_det_saitoMatrix_of_span_multi hspan⟩,
    fun ⟨hθ, hdet⟩ ↦ span_eq_logDerMultiSubmodule_of_associated_det hθ hdet⟩

/-- **Homogeneous multiarrangement determinant criterion**: for homogeneous `θ j ∈ D(A, k)` of
degrees `d j`, `det (saitoMatrix θ)` is associated to `multiDefiningPoly A k` iff it is nonzero
and `∑ j, d j = ∑ H ∈ A, k H`. -/
theorem associated_det_saitoMatrix_iff_of_homogeneous_multi {A : Finset (ℙ K (Dual K (σ → K)))}
    {k : ℙ K (Dual K (σ → K)) → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθ : ∀ j, θ j ∈ logDerMultiSubmodule A k) (hhom : ∀ j, IsHomogeneousDeriv (θ j) (d j)) :
    Associated (saitoMatrix θ).det (multiDefiningPoly A k) ↔
      (saitoMatrix θ).det ≠ 0 ∧ ∑ j, d j = ∑ H ∈ A, k H := by
  have hhom_det := isHomogeneous_det_saitoMatrix hhom; constructor
  · rintro ⟨u, hu⟩
    have hne : (saitoMatrix θ).det ≠ 0 := fun h0 ↦
      multiDefiningPoly_ne_zero A k (by rw [← hu, h0, zero_mul])
    have hdeg := congrArg MvPolynomial.totalDegree hu
    rw [MvPolynomial.totalDegree_mul_of_isDomain hne u.ne_zero,
      (MvPolynomial.isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit, add_zero,
      hhom_det.totalDegree hne, totalDegree_multiDefiningPoly] at hdeg
    exact ⟨hne, hdeg⟩
  · rintro ⟨hne, hsum⟩
    obtain ⟨q, hq⟩ := multiDefiningPoly_dvd_det_saitoMatrix hθ
    have hq0 : q ≠ 0 := fun h0 ↦ hne (by simp [hq, h0])
    have hdeg := congrArg MvPolynomial.totalDegree hq
    rw [hhom_det.totalDegree hne, MvPolynomial.totalDegree_mul_of_isDomain
      (multiDefiningPoly_ne_zero A k) hq0, totalDegree_multiDefiningPoly, hsum] at hdeg
    obtain ⟨u, rfl⟩ := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hq0).mpr (by omega)
    exact ⟨u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩

/-- **Ziegler–Saito homogeneous degree criterion** for central multiarrangements. -/
theorem multi_saito_criterion {A : Finset (ℙ K (Dual K (σ → K)))} {k : ℙ K (Dual K (σ → K)) → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθ : ∀ j, θ j ∈ logDerMultiSubmodule A k) (hhom : ∀ j, IsHomogeneousDeriv (θ j) (d j)) :
    Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerMultiSubmodule A k ↔
      (saitoMatrix θ).det ≠ 0 ∧ ∑ j : σ, d j = ∑ H ∈ A, k H := by
  rw [multi_saito_criterion_span, and_iff_right hθ,
    associated_det_saitoMatrix_iff_of_homogeneous_multi hθ hhom]
end ZieglerSaito

/-! ### 5. Multi-exponents, coordinate-free freeness, and witnesses -/

section FreeMultiCoord
variable {K σ τ : Type*} [Field K] [Fintype σ]
/-- **Uniqueness of multi-exponents**: any two homogeneous bases of `logDerMultiSubmodule A k`
have the same multiset of derivation degrees. -/
theorem multiset_degrees_eq_of_homogeneous_multi_basis {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {A : Finset (ℙ K (Dual K (σ → K)))} {k : ℙ K (Dual K (σ → K)) → ℕ}
    {θ₁ : ι₁ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d₁ : ι₁ → ℕ}
    {θ₂ : ι₂ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d₂ : ι₂ → ℕ}
    (h₁_hom : ∀ i, IsHomogeneousDeriv (θ₁ i) (d₁ i))
    (h₂_hom : ∀ j, IsHomogeneousDeriv (θ₂ j) (d₂ j))
    (h₁_li : LinearIndependent (MvPolynomial σ K) θ₁)
    (h₂_li : LinearIndependent (MvPolynomial σ K) θ₂)
    (hspan₁ : Submodule.span (MvPolynomial σ K) (Set.range θ₁) = logDerMultiSubmodule A k)
    (hspan₂ : Submodule.span (MvPolynomial σ K) (Set.range θ₂) = logDerMultiSubmodule A k) :
    Finset.univ.val.map d₁ = Finset.univ.val.map d₂ :=
  multiset_degrees_eq_of_homogeneous_basis h₁_hom h₂_hom h₁_li h₂_li (hspan₁.trans hspan₂.symm)
variable [DecidableEq σ]
/-- Coordinate freeness of a central multiarrangement `(A, k)` in `σ → K`. -/
def IsFreeMultiCoord (A : Finset (ℙ K (Dual K (σ → K)))) (k : ℙ K (Dual K (σ → K)) → ℕ) : Prop :=
  ∃ (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (d : σ → ℕ),
    (∀ j, θ j ∈ logDerMultiSubmodule A k ∧ IsHomogeneousDeriv (θ j) (d j)) ∧
      Associated (saitoMatrix θ).det (multiDefiningPoly A k)

lemma isFreeMultiCoord_def (A : Finset (ℙ K (Dual K (σ → K)))) (k : ℙ K (Dual K (σ → K)) → ℕ) :
    IsFreeMultiCoord A k ↔
      ∃ (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (d : σ → ℕ),
        (∀ j, θ j ∈ logDerMultiSubmodule A k ∧ IsHomogeneousDeriv (θ j) (d j)) ∧
          Associated (saitoMatrix θ).det (multiDefiningPoly A k) := Iff.rfl

private lemma isFreeMultiCoord_mapCentral_of {σ' τ' : Type*} [Fintype σ'] [DecidableEq σ']
    [Fintype τ'] [DecidableEq τ'] (f : (σ' → K) ≃ₗ[K] (τ' → K)) (eqv : σ' ≃ τ')
    {B : Finset (ℙ K (Dual K (σ' → K)))} {k : ℙ K (Dual K (σ' → K)) → ℕ}
    (hB : IsFreeMultiCoord B k) : IsFreeMultiCoord (mapCentral f B) (k ∘ mapDual f.symm) := by
  obtain ⟨θ, d, hθd, hdet⟩ := hB
  exact ⟨fun j ↦ transportDeriv f (θ (eqv.symm j)), fun j ↦ d (eqv.symm j), fun j ↦
    ⟨(mem_logDerMultiSubmodule_transportDeriv_iff_mapCentral f).mpr (hθd (eqv.symm j)).1,
      (isHomogeneousDeriv_transportDeriv f).mpr (hθd (eqv.symm j)).2⟩,
    ((associated_det_saitoMatrix_transportDeriv_equiv f eqv θ).trans
      (hdet.map (coordAlgEquiv f).toMonoidHom)).trans
      (associated_multiDefiningPoly_mapCentral f B k)⟩

/-- `IsFreeMultiCoord` is invariant under coordinate change `e : (σ → K) ≃ₗ[K] (τ → K)`. -/
theorem isFreeMultiCoord_mapCentral_iff [Fintype τ] [DecidableEq τ]
    (e : (σ → K) ≃ₗ[K] (τ → K)) (A : Finset (ℙ K (Dual K (σ → K))))
    (k : ℙ K (Dual K (σ → K)) → ℕ) :
    IsFreeMultiCoord (mapCentral e A) (k ∘ mapDual e.symm) ↔ IsFreeMultiCoord A k := by
  have hcard : Fintype.card σ = Fintype.card τ := by
    simpa [Module.finrank_fintype_fun_eq_card] using e.finrank_eq
  refine ⟨fun h ↦ ?_, isFreeMultiCoord_mapCentral_of e (Fintype.equivOfCardEq hcard)⟩
  have h1 := isFreeMultiCoord_mapCentral_of e.symm (Fintype.equivOfCardEq hcard.symm) h
  have hcomp : (k ∘ mapDual e.symm) ∘ mapDual e.symm.symm = k := by ext H; simp [← mapDual_symm]
  rwa [mapCentral_symm_mapCentral, hcomp] at h1

/-- At multiplicity `1`, `IsFreeMultiCoord A 1` is equivalent to `IsFreeCoord A`. -/
theorem isFreeMultiCoord_one_iff_isFreeCoord (A : Finset (ℙ K (Dual K (σ → K)))) :
    IsFreeMultiCoord A 1 ↔ IsFreeCoord A := by
  simp only [isFreeMultiCoord_def, isFreeCoord_def, logDerMultiSubmodule_one_eq_logDerSubmodule,
    multiDefiningPoly_one_eq_definingPoly]

/-- The unique multiset of homogeneous basis degrees of a free coordinate multiarrangement
(or `0` when not free). -/
noncomputable def coordMultiExponents (A : Finset (ℙ K (Dual K (σ → K))))
    (k : ℙ K (Dual K (σ → K)) → ℕ) : Multiset ℕ := by
  classical exact if h : IsFreeMultiCoord A k then Finset.univ.val.map h.choose_spec.choose else 0

/-- When `¬ IsFreeMultiCoord A k`, `coordMultiExponents A k` takes the default value `0`. -/
theorem coordMultiExponents_of_not_isFreeMultiCoord {A : Finset (ℙ K (Dual K (σ → K)))}
    {k : ℙ K (Dual K (σ → K)) → ℕ} (h : ¬ IsFreeMultiCoord A k) :
    coordMultiExponents A k = 0 := by classical simp [coordMultiExponents, h]

/-- Any homogeneous multiarrangement Saito basis `(θ, d)` determines `coordMultiExponents A k`. -/
theorem coordMultiExponents_eq_of_saito {A : Finset (ℙ K (Dual K (σ → K)))}
    {k : ℙ K (Dual K (σ → K)) → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθd : ∀ j, θ j ∈ logDerMultiSubmodule A k ∧ IsHomogeneousDeriv (θ j) (d j))
    (hdet : Associated (saitoMatrix θ).det (multiDefiningPoly A k)) :
    coordMultiExponents A k = Finset.univ.val.map d := by
  have hfree : IsFreeMultiCoord A k := ⟨θ, d, hθd, hdet⟩
  classical simp only [coordMultiExponents, hfree, ↓reduceDIte]
  obtain ⟨h1, hdet1⟩ := hfree.choose_spec.choose_spec
  refine multiset_degrees_eq_of_homogeneous_multi_basis (fun j ↦ (h1 j).2) (fun j ↦ (hθd j).2)
    (linearIndependent_of_det_saitoMatrix_ne_zero fun h0 ↦ multiDefiningPoly_ne_zero A k
      (by obtain ⟨u, hu⟩ := hdet1; rw [h0, zero_mul] at hu; exact hu.symm))
    (linearIndependent_of_det_saitoMatrix_ne_zero fun h0 ↦ multiDefiningPoly_ne_zero A k
      (by obtain ⟨u, hu⟩ := hdet; rw [h0, zero_mul] at hu; exact hu.symm))
    (multi_saito_criterion_span.mpr ⟨fun j ↦ (h1 j).1, hdet1⟩)
    (multi_saito_criterion_span.mpr ⟨fun j ↦ (hθd j).1, hdet⟩)

/-- `coordMultiExponents` is invariant under `mapCentral e`. -/
theorem coordMultiExponents_mapCentral [Fintype τ] [DecidableEq τ]
    (e : (σ → K) ≃ₗ[K] (τ → K)) (A : Finset (ℙ K (Dual K (σ → K))))
    (k : ℙ K (Dual K (σ → K)) → ℕ) :
    coordMultiExponents (mapCentral e A) (k ∘ mapDual e.symm) = coordMultiExponents A k := by
  by_cases hA : IsFreeMultiCoord A k
  · obtain ⟨θ, d, hθd, hdet⟩ := hA
    let eqv : σ ≃ τ := Fintype.equivOfCardEq (by
      simpa [Module.finrank_fintype_fun_eq_card] using e.finrank_eq)
    rw [coordMultiExponents_eq_of_saito hθd hdet, coordMultiExponents_eq_of_saito
      (θ := fun j : τ ↦ transportDeriv e (θ (eqv.symm j))) (d := fun j ↦ d (eqv.symm j))
      (fun j ↦ ⟨(mem_logDerMultiSubmodule_transportDeriv_iff_mapCentral e).mpr (hθd (eqv.symm j)).1,
        (isHomogeneousDeriv_transportDeriv e).mpr (hθd (eqv.symm j)).2⟩)
      (((associated_det_saitoMatrix_transportDeriv_equiv e eqv θ).trans
        (hdet.map (coordAlgEquiv e).toMonoidHom)).trans
        (associated_multiDefiningPoly_mapCentral e A k))]
    change (Finset.univ : Finset τ).val.map (d ∘ eqv.symm) = _; rw [← Multiset.map_map]; simp
  · rw [coordMultiExponents_of_not_isFreeMultiCoord hA,
      coordMultiExponents_of_not_isFreeMultiCoord
        (mt (isFreeMultiCoord_mapCentral_iff e A k).mp hA)]

/-- At multiplicity `1`, `coordMultiExponents A 1` recovers `coordExponents A`. -/
theorem coordMultiExponents_one_eq_coordExponents (A : Finset (ℙ K (Dual K (σ → K)))) :
    coordMultiExponents A 1 = coordExponents A := by
  by_cases h : IsFreeCoord A
  · obtain ⟨θ, d, hθd, hdet⟩ := (isFreeCoord_def _).mp h
    rw [coordMultiExponents_eq_of_saito
      (by simpa [logDerMultiSubmodule_one_eq_logDerSubmodule] using hθd)
      (by simpa [multiDefiningPoly_one_eq_definingPoly] using hdet),
      coordExponents_eq_of_saito hθd hdet]
  · rw [coordMultiExponents_of_not_isFreeMultiCoord
        (mt (isFreeMultiCoord_one_iff_isFreeCoord A).mp h),
      coordExponents_of_not_isFreeCoord h]

private lemma det_saitoMatrix_pderiv' : (saitoMatrix fun j : σ ↦ pderiv (R := K) j).det = 1 := by
  rw [show saitoMatrix (fun j : σ ↦ pderiv (R := K) j) = 1 from Matrix.ext fun i j ↦ by
    simp [saitoMatrix_apply, MvPolynomial.pderiv_X, Matrix.one_apply, Pi.single_apply],
    Matrix.det_one]

/-- Every empty multiarrangement is free with `|σ|` exponents equal to `0`. -/
theorem isFreeMultiCoord_empty (k : ℙ K (Dual K (σ → K)) → ℕ) :
    IsFreeMultiCoord (∅ : Finset (ℙ K (Dual K (σ → K)))) k :=
  ⟨fun j ↦ pderiv j, fun _ ↦ 0, fun j ↦ ⟨by simp, isHomogeneousDeriv_pderiv j⟩,
    by rw [det_saitoMatrix_pderiv', multiDefiningPoly_empty]⟩

/-- Every coordinate multiarrangement on `σ → K` (every hyperplane in `A` is the kernel of a
coordinate projection `LinearMap.proj i`) is free for arbitrary multiplicities `k`. -/
theorem isFreeMultiCoord_of_forall_exists_proj {A : Finset (ℙ K (Dual K (σ → K)))}
    (hcoord : ∀ H ∈ A, ∃ i : σ, hyperplane H = LinearMap.ker (LinearMap.proj (R := K) i))
    (k : ℙ K (Dual K (σ → K)) → ℕ) : IsFreeMultiCoord A k := by
  classical
  have hproj_ne : ∀ i : σ, (LinearMap.proj (R := K) i : Dual K (σ → K)) ≠ 0 := fun i h ↦ by
    have := LinearMap.congr_fun h (Pi.single i (1 : K)); simp at this
  let P : σ → ℙ K (Dual K (σ → K)) :=
    fun i ↦ Projectivization.mk K (LinearMap.proj (R := K) i) (hproj_ne i)
  have hP_hyp : ∀ i : σ, hyperplane (P i) = LinearMap.ker (LinearMap.proj (R := K) i) :=
    fun i ↦ hyperplane_mk (hproj_ne i)
  have hP_inj : Function.Injective P := fun i j hij ↦ by
    by_contra hne
    have hmem : (Pi.single j (1 : K) : σ → K) ∈ hyperplane (P i) := by
      rw [hP_hyp, LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_of_ne hne]
    rw [hij, hP_hyp, LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_same] at hmem
    exact one_ne_zero hmem
  let d : σ → ℕ := fun j ↦ if P j ∈ A then k (P j) else 0
  let θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
    fun j ↦ ((X j : MvPolynomial σ K) ^ d j) • pderiv (R := K) j
  have hθd : ∀ j : σ, θ j ∈ logDerMultiSubmodule A k ∧ IsHomogeneousDeriv (θ j) (d j) := fun j ↦ by
    refine ⟨mem_logDerMultiSubmodule_iff.mpr fun H hH ↦ ?_, isHomogeneousDeriv_iff.mpr fun i ↦ ?_⟩
    · obtain ⟨i, hi⟩ := hcoord H hH
      have hPH : P i = H := hyperplane_injective ((hP_hyp i).trans hi.symm)
      rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq (hproj_ne i) hPH, linearPoly_proj]
      simp only [θ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, MvPolynomial.pderiv_X,
        Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp [d, hPH, hH]
      · simp [hij]
    · simp only [θ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, MvPolynomial.pderiv_X,
        Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simpa [one_mul] using (MvPolynomial.isHomogeneous_X K i).pow (d i)
      · simpa [hij] using MvPolynomial.isHomogeneous_zero σ K (d j)
  have hdiag : saitoMatrix θ = Matrix.diagonal fun j : σ ↦ (X j : MvPolynomial σ K) ^ d j :=
    Matrix.ext fun i j ↦ by
      simp only [saitoMatrix_apply, θ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        MvPolynomial.pderiv_X, Pi.single_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  have hdet_ne : (saitoMatrix θ).det ≠ 0 := by
    rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (MvPolynomial.X_ne_zero j)
  have hsum : ∑ j : σ, d j = ∑ H ∈ A, k H := by
    simp only [d, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ P j) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ hP_inj h) (fun H hH ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨i, hi⟩ := hcoord H hH
    have hPH : P i = H := hyperplane_injective ((hP_hyp i).trans hi.symm)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hPH ▸ hH⟩, hPH⟩
  exact ⟨θ, d, hθd, (associated_det_saitoMatrix_iff_of_homogeneous_multi
    (fun j ↦ (hθd j).1) (fun j ↦ (hθd j).2)).mpr ⟨hdet_ne, hsum⟩⟩

end FreeMultiCoord

section FreeMultiCentral
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
/-- Coordinate-free freeness of a finite central multiarrangement `(A, k)` in `V`. -/
def IsFreeMultiCentral (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) : Prop :=
  ∃ e : V ≃ₗ[K] (Fin (finrank K V) → K),
    IsFreeMultiCoord (mapCentral e A) (k ∘ mapDual e.symm)

lemma isFreeMultiCentral_def (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsFreeMultiCentral A k ↔
      ∃ e : V ≃ₗ[K] (Fin (finrank K V) → K),
        IsFreeMultiCoord (mapCentral e A) (k ∘ mapDual e.symm) := Iff.rfl

private lemma mapCentral_change_frame_multi {σ τ : Type*} (e₁ : V ≃ₗ[K] (σ → K))
    (e₂ : V ≃ₗ[K] (τ → K)) (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    mapCentral e₂ A = mapCentral (e₁.symm.trans e₂) (mapCentral e₁ A) ∧
      k ∘ mapDual e₂.symm = (k ∘ mapDual e₁.symm) ∘ mapDual (e₁.symm.trans e₂).symm := by
  refine ⟨by rw [← mapCentral_trans]; congr 1; ext v; simp, ?_⟩
  ext H; simp only [Function.comp_apply, LinearEquiv.trans_symm, mapDual_trans,
    Equiv.trans_apply, ← mapDual_symm, Equiv.apply_symm_apply]

variable [Module.Finite K V]
/-- `IsFreeMultiCentral A k` holds iff `mapCentral e A` is free for ANY coordinate frame `e`. -/
theorem isFreeMultiCentral_iff_of_equiv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : V ≃ₗ[K] (σ → K)) (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsFreeMultiCentral A k ↔ IsFreeMultiCoord (mapCentral e A) (k ∘ mapDual e.symm) := by
  constructor
  · rintro ⟨e₀, h₀⟩
    obtain ⟨hA, hk⟩ := mapCentral_change_frame_multi e₀ e A k
    rw [hA, hk, isFreeMultiCoord_mapCentral_iff]; exact h₀
  · intro h
    let e₀ := (Module.finBasis K V).equivFun
    obtain ⟨hA, hk⟩ := mapCentral_change_frame_multi e e₀ A k
    exact ⟨e₀, by rw [hA, hk, isFreeMultiCoord_mapCentral_iff]; exact h⟩

/-- `IsFreeMultiCentral A k` holds iff `mapCentral e A` is free for EVERY coordinate frame `e`. -/
theorem isFreeMultiCentral_iff_forall_equiv (A : Finset (ℙ K (Dual K V)))
    (k : ℙ K (Dual K V) → ℕ) :
    IsFreeMultiCentral A k ↔
      ∀ e : V ≃ₗ[K] (Fin (finrank K V) → K),
        IsFreeMultiCoord (mapCentral e A) (k ∘ mapDual e.symm) :=
  ⟨fun h e ↦ (isFreeMultiCentral_iff_of_equiv e A k).mp h,
    fun h ↦ ⟨(Module.finBasis K V).equivFun, h _⟩⟩

/-- Coordinate-free multi-exponents multiset of a finite central multiarrangement `(A, k)`
(`0` if not free). -/
noncomputable def multiExponents (A : Finset (ℙ K (Dual K V)))
    (k : ℙ K (Dual K V) → ℕ) : Multiset ℕ :=
  coordMultiExponents (mapCentral (Module.finBasis K V).equivFun A)
    (k ∘ mapDual (Module.finBasis K V).equivFun.symm)

lemma multiExponents_def (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    multiExponents A k = coordMultiExponents (mapCentral (Module.finBasis K V).equivFun A)
      (k ∘ mapDual (Module.finBasis K V).equivFun.symm) := by rfl

/-- `multiExponents A k` equals `coordMultiExponents` in ANY coordinate frame `e`. -/
theorem multiExponents_eq_coordMultiExponents {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : V ≃ₗ[K] (σ → K)) (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    multiExponents A k = coordMultiExponents (mapCentral e A) (k ∘ mapDual e.symm) := by
  obtain ⟨hA, hk⟩ := mapCentral_change_frame_multi (Module.finBasis K V).equivFun e A k
  rw [multiExponents_def]; conv_rhs => rw [hA, hk, coordMultiExponents_mapCentral]

/-- When `¬ IsFreeMultiCentral A k`, `multiExponents A k` takes the default value `0`. -/
theorem multiExponents_of_not_isFreeMultiCentral {A : Finset (ℙ K (Dual K V))}
    {k : ℙ K (Dual K V) → ℕ} (h : ¬ IsFreeMultiCentral A k) : multiExponents A k = 0 :=
  coordMultiExponents_of_not_isFreeMultiCoord
    (mt (isFreeMultiCentral_iff_of_equiv (Module.finBasis K V).equivFun A k).mpr h)

/-- Linear equivalences preserve `IsFreeMultiCentral`. -/
theorem isFreeMultiCentral_mapCentral_iff [Module.Finite K W] (e : V ≃ₗ[K] W)
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsFreeMultiCentral (mapCentral e A) (k ∘ mapDual e.symm) ↔ IsFreeMultiCentral A k := by
  let eW := (Module.finBasis K W).equivFun
  rw [isFreeMultiCentral_iff_of_equiv eW, isFreeMultiCentral_iff_of_equiv (e.trans eW),
    mapCentral_trans, show (k ∘ mapDual e.symm) ∘ mapDual eW.symm =
      k ∘ mapDual (e.trans eW).symm by ext; simp [mapDual_trans]]

/-- Linear equivalences preserve `multiExponents`. -/
theorem multiExponents_mapCentral [Module.Finite K W] (e : V ≃ₗ[K] W)
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    multiExponents (mapCentral e A) (k ∘ mapDual e.symm) = multiExponents A k := by
  let eW := (Module.finBasis K W).equivFun
  rw [multiExponents_eq_coordMultiExponents eW, multiExponents_eq_coordMultiExponents (e.trans eW),
    mapCentral_trans, show (k ∘ mapDual e.symm) ∘ mapDual eW.symm =
      k ∘ mapDual (e.trans eW).symm by ext; simp [mapDual_trans]]

/-- Computing `multiExponents A k` from any homogeneous Saito basis in any coordinate frame `e`. -/
theorem multiExponents_eq_of_saitoBasis {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : V ≃ₗ[K] (σ → K)) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθd : ∀ j, θ j ∈ logDerMultiSubmodule (mapCentral e A) (k ∘ mapDual e.symm) ∧
      IsHomogeneousDeriv (θ j) (d j))
    (hdet : Associated (saitoMatrix θ).det
      (multiDefiningPoly (mapCentral e A) (k ∘ mapDual e.symm))) :
    multiExponents A k = Finset.univ.val.map d := by
  rw [multiExponents_eq_coordMultiExponents e, coordMultiExponents_eq_of_saito hθd hdet]

/-- For a free central multiarrangement `(A, k)` in `V`, `(multiExponents A k).card` equals
`finrank K V`. -/
theorem IsFreeMultiCentral.card_multiExponents {A : Finset (ℙ K (Dual K V))}
    {k : ℙ K (Dual K V) → ℕ} (hA : IsFreeMultiCentral A k) :
    (multiExponents A k).card = finrank K V := by
  let e := (Module.finBasis K V).equivFun
  obtain ⟨_, _, hθd, hdet⟩ := (isFreeMultiCentral_iff_of_equiv e A k).mp hA
  rw [multiExponents_eq_of_saitoBasis e hθd hdet, Multiset.card_map]; simp

/-- For a free central multiarrangement `(A, k)` in `V`, `(multiExponents A k).sum` equals
`∑ H ∈ A, k H`. -/
theorem IsFreeMultiCentral.sum_multiExponents {A : Finset (ℙ K (Dual K V))}
    {k : ℙ K (Dual K V) → ℕ} (hA : IsFreeMultiCentral A k) :
    (multiExponents A k).sum = ∑ H ∈ A, k H := by
  let e := (Module.finBasis K V).equivFun
  obtain ⟨_, d, hθd, hdet⟩ := (isFreeMultiCentral_iff_of_equiv e A k).mp hA
  rw [multiExponents_eq_of_saitoBasis e hθd hdet]
  have hsum := ((associated_det_saitoMatrix_iff_of_homogeneous_multi (fun j ↦ (hθd j).1)
    (fun j ↦ (hθd j).2)).mp hdet).2
  have hmap : ∑ H' ∈ mapCentral e A, (k ∘ mapDual e.symm) H' = ∑ H ∈ A, k H := by
    rw [mapCentral_def, Finset.sum_map]
    exact Finset.sum_congr rfl fun H _ ↦ by
      change k ((mapDual e.symm) ((mapDual e) H)) = k H; rw [← mapDual_symm, Equiv.symm_apply_apply]
  change (Finset.univ.val.map d).sum = _; rw [← Finset.sum_eq_multiset_sum, hsum, hmap]

/-- At multiplicity `1`, `IsFreeMultiCentral A 1` is equivalent to `IsFreeCentral A`. -/
theorem isFreeMultiCentral_one_iff_isFreeCentral (A : Finset (ℙ K (Dual K V))) :
    IsFreeMultiCentral A 1 ↔ IsFreeCentral A := by
  let e := (Module.finBasis K V).equivFun
  rw [isFreeMultiCentral_iff_of_equiv e, isFreeCentral_iff_of_equiv e]
  exact isFreeMultiCoord_one_iff_isFreeCoord (mapCentral e A)

/-- At multiplicity `1`, `multiExponents A 1` recovers `exponents A`. -/
theorem multiExponents_one_eq_exponents (A : Finset (ℙ K (Dual K V))) :
    multiExponents A 1 = exponents A := by
  let e := (Module.finBasis K V).equivFun
  rw [multiExponents_eq_coordMultiExponents e, exponents_eq_coordExponents e]
  exact coordMultiExponents_one_eq_coordExponents (mapCentral e A)

/-- The empty multiarrangement in `V` is free for arbitrary multiplicities `k`. -/
theorem isFreeMultiCentral_empty (k : ℙ K (Dual K V) → ℕ) :
    IsFreeMultiCentral (∅ : Finset (ℙ K (Dual K V))) k := by
  rw [isFreeMultiCentral_iff_of_equiv (Module.finBasis K V).equivFun, mapCentral_empty]
  exact isFreeMultiCoord_empty _

/-- The empty multiarrangement in `V` has `finrank K V` multi-exponents equal to `0`. -/
theorem multiExponents_empty (k : ℙ K (Dual K V) → ℕ) :
    multiExponents (∅ : Finset (ℙ K (Dual K V))) k = Multiset.replicate (finrank K V) 0 := by
  let e := (Module.finBasis K V).equivFun
  rw [multiExponents_eq_of_saitoBasis e (θ := fun j ↦ pderiv j) (d := fun _ ↦ 0)
    (fun j ↦ ⟨by simp, isHomogeneousDeriv_pderiv j⟩) (by simp [det_saitoMatrix_pderiv']),
    Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- Every central multiarrangement `(A, k)` with `A.card ≤ 2` in a `2`-dimensional vector space
over an arbitrary field `K` is free. -/
theorem isFreeMultiCentral_of_finrank_eq_two_of_card_le_two (hdim : finrank K V = 2)
    {A : Finset (ℙ K (Dual K V))} (hcard : A.card ≤ 2) (k : ℙ K (Dual K V) → ℕ) :
    IsFreeMultiCentral A k := by
  classical
  rcases eq_or_lt_of_le hcard with h2 | hlt
  · obtain ⟨H₀, H₁, hne, rfl⟩ := Finset.card_eq_two.mp h2
    let Hp : Fin 2 → ℙ K (Dual K V) := fun i ↦ if i = 0 then H₀ else H₁
    let f : V →ₗ[K] (Fin 2 → K) := LinearMap.pi fun i ↦ (Hp i).rep
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; by_contra hv0
      have hspan : ∀ i : Fin 2, (K ∙ v) = hyperplane (Hp i) := fun i ↦ by
        have hvH : v ∈ hyperplane (Hp i) := mem_hyperplane_iff_rep.mpr
          (by simpa [f] using congrFun (LinearMap.mem_ker.mp hv) i)
        have hdimH : finrank K (hyperplane (Hp i)) = 1 := by
          have h := rank_add_finrank_center (A := ({Hp i} : Finset (ℙ K (Dual K V))))
          rw [rank_singleton, center_singleton, hdim] at h; omega
        exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hvH)
          (by rw [finrank_span_singleton hv0, hdimH])
      exact hne (hyperplane_injective ((hspan 0).symm.trans (hspan 1)))
    let e : V ≃ₗ[K] (Fin 2 → K) := LinearEquiv.ofBijective f ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])).mp hinj⟩
    rw [isFreeMultiCentral_iff_of_equiv e]
    refine isFreeMultiCoord_of_forall_exists_proj (fun H' hH' ↦ ?_) _
    obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
    have hidx : ∃ i : Fin 2, H = Hp i := by
      rcases (by simpa using hH : H = H₀ ∨ H = H₁) with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    obtain ⟨i, rfl⟩ := hidx; refine ⟨i, ?_⟩; ext w
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, mem_hyperplane_iff_rep,
      LinearMap.mem_ker, LinearMap.proj_apply]
    have hew : f (e.symm w) = w := e.apply_symm_apply w
    have hi : (Hp i).rep (e.symm w) = w i := congrFun hew i
    rw [hi]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
    · rw [Finset.card_eq_zero.mp (by omega : A.card = 0)]; exact isFreeMultiCentral_empty k
    · obtain ⟨H₀, rfl⟩ := Finset.card_eq_one.mp h1
      let e₀ : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
      set H₁ := mapDual e₀ H₀
      obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero H₁.rep_ne_zero
      let e₁ := shearToCoordEquiv H₁.rep i₀ hi₀
      let e : V ≃ₗ[K] (Fin 2 → K) := e₀.trans e₁
      rw [isFreeMultiCentral_iff_of_equiv e]
      refine isFreeMultiCoord_of_forall_exists_proj (fun H' hH' ↦ ?_) _
      obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
      rw [Finset.mem_singleton.mp hH]; refine ⟨i₀, ?_⟩; ext w
      rw [show mapDual e H₀ = mapDual e₁ H₁ by simp [e, H₁, mapDual_trans],
        hyperplane_mapDual, Submodule.mem_map_equiv, mem_hyperplane_iff_rep,
        LinearMap.mem_ker, LinearMap.proj_apply]
      exact (congrArg (· = 0)
        (by simpa using LinearMap.congr_fun (shearToCoordEquiv_dual H₁.rep i₀ hi₀) w)).to_iff
end FreeMultiCentral

section Witnesses
variable (K : Type*) [Field K]
/-- Every multiarrangement supported on `coordPlanesCentral K` in `Fin 2 → K` is free for
arbitrary multiplicities `k`. -/
theorem isFreeMultiCentral_coordPlanesCentral (k : ℙ K (Dual K (Fin 2 → K)) → ℕ) :
    IsFreeMultiCentral (coordPlanesCentral K) k :=
  isFreeMultiCentral_of_finrank_eq_two_of_card_le_two (Module.finrank_fin_fun K)
    (coordPlanesCentral_card K).le k

/-- Positive nontrivial witness: `coordPlanesCentral K` with constant multiplicity `2` is free
with sum of multi-exponents equal to `4`. -/
theorem exists_isFreeMultiCentral_nontrivial :
    ∃ (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ),
      A.card = 2 ∧ IsFreeMultiCentral A k ∧ (multiExponents A k).sum = 4 := by
  refine ⟨coordPlanesCentral K, fun _ ↦ 2, coordPlanesCentral_card K,
    isFreeMultiCentral_coordPlanesCentral K _, ?_⟩
  rw [(isFreeMultiCentral_coordPlanesCentral K (fun _ ↦ 2)).sum_multiExponents, Finset.sum_const,
    coordPlanesCentral_card, smul_eq_mul]

/-- Negative witness: `genericFourPlanesCentral K` with constant multiplicity `1` is not free as a
multiarrangement over any field `K`. -/
theorem not_isFreeMultiCentral_genericFourPlanesCentral_one :
    ¬ IsFreeMultiCentral (genericFourPlanesCentral K) 1 := by
  rw [isFreeMultiCentral_one_iff_isFreeCentral]
  exact not_isFreeCentral_genericFourPlanesCentral K

/-- Negative witness for `PairwiseNonAssocAffine`: two identical affine hyperplanes in `Fin 2 → K`
are not pairwise non-associated. -/
theorem not_pairwiseNonAssocAffine_const :
    ¬ PairwiseNonAssocAffine
      (fun _ : Fin 2 ↦ (LinearMap.proj (R := K) (0 : Fin 2), (0 : K))) := fun h ↦
  h (by decide : (0 : Fin 2) ≠ 1) Associated.rfl
end Witnesses

end HyperplaneArrangement
