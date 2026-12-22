/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Basic
public import PaperLib.Geometry.HyperplaneArrangement.LogDerivation

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# K. Saito's Freeness Criterion, Exponents, and Coordinate-Free Freeness

Over an arbitrary field `K`, develops K. Saito's criterion for `logDerSubmodule A` of a finite
central hyperplane arrangement `A`, uniqueness of the exponent multiset, and coordinate-free
`IsFreeCentral` and `exponents`. Product invariance, essentialization, localization over infinite
fields, and low-rank freeness live in `PaperLib.Geometry.HyperplaneArrangement.Freeness`.

## Main declarations

* **Bridge (`LogDerivation` ↔ `Basic`)**: `mem_logDerSubmodule_transportDeriv_iff_mapCentral`,
  `associated_definingPoly_mapCentral`, `associated_det_saitoMatrix_transportDeriv_equiv`.
* **Saito's criterion**: `linearIndependent_of_det_saitoMatrix_ne_zero`,
  `span_eq_logDerSubmodule_of_associated_det`, `saitoBasis`, `saitoBasis_apply`,
  `associated_det_saitoMatrix_iff_of_homogeneous`, `associated_det_saitoMatrix_of_span`,
  `saito_criterion_span`, `saito_criterion`.
* **Uniqueness of exponents**: `homogComponentDeriv_smul_of_isHomogeneousDeriv`,
  `homogComponentDeriv_smul_self`, `multiset_degrees_eq_of_homogeneous_basis`.
* **Coordinate-free freeness & exponents**: `IsFreeCoord`, `isFreeCoord_mapCentral_iff`,
  `coordExponents`, `IsFreeCentral`, `isFreeCentral_iff_of_equiv`,
  `isFreeCentral_iff_forall_equiv`, `exponents`, `isFreeCentral_mapCentral_iff`,
  `exponents_mapCentral`, `exponents_eq_of_saitoBasis`, `IsFreeCentral.card_exponents`,
  `IsFreeCentral.sum_exponents`, `isFreeCentral_empty`, `exponents_empty`,
  `IsFreeCentral.one_mem_exponents_of_nonempty`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open MvPolynomial (C X pderiv homogeneousComponent)
open PaperLib.Projectivization (hyperplane mem_hyperplane_iff_rep)

/-! ### 1. Private helpers and `LogDerivation` ↔ `Basic` bridge -/

section Helpers

lemma deriv_sum_apply {R A M ι : Type*} [CommSemiring R] [CommSemiring A]
    [AddCommMonoid M] [Algebra R A] [Module A M] [Module R M]
    (s : Finset ι) (f : ι → Derivation R A M) (a : A) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]

lemma associated_finset_prod {R ι : Type*} [CommMonoid R] (s : Finset ι)
    {f g : ι → R} (h : ∀ i ∈ s, Associated (f i) (g i)) :
    Associated (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma eval_zero_of_isHomogeneous_pos {K σ : Type*} [CommSemiring K]
    {p : MvPolynomial σ K} {m : ℕ} (hp : p.IsHomogeneous m) (hm : m ≠ 0) :
    MvPolynomial.eval (0 : σ → K) p = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  by_contra hc; have hdeg := hp hc; simp at hdeg; exact hm hdeg.symm

private lemma homogeneousComponent_mul_of_isHomogeneous {K σ : Type*} [CommSemiring K]
    {p q : MvPolynomial σ K} {d : ℕ} (hq : q.IsHomogeneous d) (k : ℕ) :
    homogeneousComponent k (p * q) =
      if d ≤ k then homogeneousComponent (k - d) p * q else 0 := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := p)]
  rw [Finset.sum_mul, map_sum]
  have hterm : ∀ r : ℕ, homogeneousComponent k (homogeneousComponent r p * q) =
      if r + d = k then homogeneousComponent r p * q else 0 := fun r ↦ by
    have hmem : homogeneousComponent r p * q ∈ MvPolynomial.homogeneousSubmodule σ K (r + d) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous r p).mul hq
    rw [MvPolynomial.homogeneousComponent_of_mem hmem]
    by_cases h : r + d = k
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm]; split_ifs with hdk
  · by_cases hlt : k - d < p.totalDegree + 1
    · rw [Finset.sum_eq_single (k - d)]
      · simp [Nat.sub_add_cancel hdk]
      · intro r _ hr; exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : r = k - d) hr
      · intro hm; exact absurd (Finset.mem_range.mpr hlt) hm
    · rw [MvPolynomial.homogeneousComponent_eq_zero (k - d) p (by omega), zero_mul]
      exact Finset.sum_eq_zero fun r hr ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (by rw [Finset.mem_range] at hr; omega) hlt
  · exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by omega : d ≤ k) hdk

private lemma prime_dvd_finset_prod_iff' {R ι : Type*} [CommSemiring R] {p : R} (hp : Prime p)
    (s : Finset ι) (f : ι → R) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)
  | cons a s _ ih => rw [Finset.prod_cons, hp.dvd_mul, ih]; simp

private lemma linearPoly_not_dvd_definingPoly_of_notMem' {K σ : Type*} [Field K] [Fintype σ]
    {A : Finset (ℙ K (Dual K (σ → K)))} {H : ℙ K (Dual K (σ → K))} (hH : H ∉ A) :
    ¬ (linearPoly H.rep ∣ definingPoly A) := fun hdvd ↦ by
  rw [definingPoly_def, prime_dvd_finset_prod_iff' (prime_linearPoly H.rep_ne_zero)] at hdvd
  obtain ⟨H', hH'A, hdvd'⟩ := hdvd
  have hmk := (dvd_linearPoly_iff_eq H.rep_ne_zero H'.rep_ne_zero).mp hdvd'
  rw [H.mk_rep, H'.mk_rep] at hmk; exact hH (hmk ▸ hH'A)

lemma exists_coord_ne_zero {K σ : Type*} [Field K] [Finite σ] [DecidableEq σ]
    {α : Dual K (σ → K)} (hα : α ≠ 0) : ∃ i₀ : σ, α (Pi.single i₀ 1) ≠ 0 := by
  let _ := Fintype.ofFinite σ
  by_contra hall; push Not at hall
  exact hα (LinearMap.ext fun v ↦ by rw [← eval_linearPoly v α, linearPoly_def]; simp [hall])

/-- Coordinate-shear linear equivalence replacing coordinate `i₀` by the linear form `α`
when `α (Pi.single i₀ 1) ≠ 0`. -/
noncomputable def shearToCoordEquiv {K σ : Type*} [Field K] [DecidableEq σ]
    (α : Dual K (σ → K)) (i₀ : σ) (hi₀ : α (Pi.single i₀ 1) ≠ 0) : (σ → K) ≃ₗ[K] (σ → K) where
  toFun v i := if i = i₀ then α v else v i
  invFun w i :=
    if i = i₀ then (α (Pi.single i₀ 1))⁻¹ * (w i₀ - α (Function.update w i₀ 0)) else w i
  map_add' u v := funext fun i ↦ by by_cases h : i = i₀ <;> simp [h]
  map_smul' c v := funext fun i ↦ by by_cases h : i = i₀ <;> simp [h]
  left_inv v := funext fun i ↦ by
    dsimp only; by_cases h : i = i₀
    · subst h
      have hupd : Function.update (fun j ↦ if j = i then α v else v j) i 0 =
          Function.update v i 0 := funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
      have hval : α v = α (Function.update v i 0) + v i * α (Pi.single i 1) := by
        have hdec : v = Function.update v i 0 + v i • Pi.single i (1 : K) := funext fun j ↦ by
          by_cases hj : j = i <;> simp [hj]
        conv_lhs => rw [hdec]
        simp [map_add, map_smul, smul_eq_mul]
      rw [hupd, hval]
      simp only [↓reduceIte, add_sub_cancel_left]
      rw [mul_comm (v i), inv_mul_cancel_left₀ hi₀]
    · simp [h]
  right_inv w := funext fun i ↦ by
    dsimp only; by_cases h : i = i₀
    · subst h
      set g : σ → K := fun j ↦
        if j = i then (α (Pi.single i 1))⁻¹ * (w i - α (Function.update w i 0)) else w j
      have hdec : g = Function.update w i 0 + g i • Pi.single i (1 : K) := funext fun j ↦ by
        by_cases hj : j = i <;> simp [g, hj]
      have hgi : g i = (α (Pi.single i 1))⁻¹ * (w i - α (Function.update w i 0)) := by simp [g]
      simp only [↓reduceIte]; rw [hdec, map_add, map_smul, smul_eq_mul, hgi]
      rw [mul_comm _ (α (Pi.single i 1)), ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul, add_sub_cancel]
    · simp [h]

lemma shearToCoordEquiv_dual {K σ : Type*} [Field K] [DecidableEq σ]
    (α : Dual K (σ → K)) (i₀ : σ) (hi₀ : α (Pi.single i₀ 1) ≠ 0) :
    α.comp (shearToCoordEquiv α i₀ hi₀).symm.toLinearMap =
      (LinearMap.proj (R := K) i₀ : Dual K (σ → K)) := by
  ext w; simpa [shearToCoordEquiv] using
    congrFun ((shearToCoordEquiv α i₀ hi₀).apply_symm_apply w) i₀

lemma ringHom_map_det_eq {R S σ : Type*} [CommRing R] [CommRing S] [Fintype σ]
    [DecidableEq σ] (f : R →+* S) (M : Matrix σ σ R) : (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

end Helpers

section Bridge
variable {K σ τ : Type*} [Field K]

private lemma mapDual_eq_projMap (e : (σ → K) ≃ₗ[K] (τ → K)) (H : ℙ K (Dual K (σ → K))) :
    mapDual e H = Projectivization.map e.symm.dualMap.toLinearMap e.symm.dualMap.injective H := by
  induction H using Projectivization.ind with | h α hα =>
    rw [mapDual_mk, Projectivization.map_mk]; rfl

variable [Fintype σ] [Fintype τ]

/-- Transport of logarithmic derivations along `e : (σ → K) ≃ₗ[K] (τ → K)` matches `mapCentral`. -/
theorem mem_logDerSubmodule_transportDeriv_iff_mapCentral (e : (σ → K) ≃ₗ[K] (τ → K))
    {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} :
    transportDeriv e θ ∈ logDerSubmodule (mapCentral e A) ↔ θ ∈ logDerSubmodule A :=
  mem_logDerSubmodule_transportDeriv_iff_of_mem_iff e fun _ ↦ by
    rw [mem_mapCentral_iff_exists]
    exact exists_congr fun H ↦ and_congr_right fun _ ↦ by rw [mapDual_eq_projMap]

/-- Transporting `definingPoly A` by `coordAlgEquiv e` is associated to
`definingPoly (mapCentral e A)`. -/
theorem associated_definingPoly_mapCentral (e : (σ → K) ≃ₗ[K] (τ → K))
    (A : Finset (ℙ K (Dual K (σ → K)))) :
    Associated (coordAlgEquiv e (definingPoly A)) (definingPoly (mapCentral e A)) := by
  rw [definingPoly_def, definingPoly_def, mapCentral_def, Finset.prod_map, map_prod]
  refine associated_finset_prod A fun H _ ↦ ?_
  rw [coordAlgEquiv_linearPoly]
  have hne : H.rep.comp e.symm.toLinearMap ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff e.symm.dualMap).mpr H.rep_ne_zero
  change Associated (linearPoly (H.rep.comp e.symm.toLinearMap)) (linearPoly (mapDual e H).rep)
  rw [associated_linearPoly_iff hne (mapDual e H).rep_ne_zero, Projectivization.mk_rep]
  conv_rhs => rw [← H.mk_rep, mapDual_mk]
  rfl

/-- Transport of Saito determinant across arbitrary equivalent finite index types `σ ≃ τ`. -/
theorem associated_det_saitoMatrix_transportDeriv_equiv [DecidableEq σ] [DecidableEq τ]
    (e : (σ → K) ≃ₗ[K] (τ → K)) (eqv : σ ≃ τ)
    (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    Associated (saitoMatrix (fun j ↦ transportDeriv e (θ (eqv.symm j)))).det
      (coordAlgEquiv e (saitoMatrix θ).det) := by
  let e₀ : (σ → K) ≃ₗ[K] (τ → K) := LinearEquiv.funCongrLeft K K eqv.symm
  let e₁ : (τ → K) ≃ₗ[K] (τ → K) := e₀.symm.trans e
  have he : e = e₀.trans e₁ := by ext v i; simp [e₁]
  have hreidx : ∀ j, transportDeriv e (θ (eqv.symm j)) =
      transportDeriv e₁ (transportDeriv e₀ (θ (eqv.symm j))) := fun j ↦ by
    rw [he, transportDeriv_trans]
  have hX₀ : ∀ i : τ, coordAlgEquiv e₀.symm (X i) = X (eqv.symm i) := fun i ↦ by
    rw [coordAlgEquiv_X, ← linearPoly_proj (K := K) (eqv.symm i)]; congr 1
  have hdet₀ : (saitoMatrix (fun j ↦ transportDeriv e₀ (θ (eqv.symm j)))).det =
      coordAlgEquiv e₀ (saitoMatrix θ).det := by
    have hmat : saitoMatrix (fun j ↦ transportDeriv e₀ (θ (eqv.symm j))) =
        ((saitoMatrix θ).submatrix eqv.symm eqv.symm).map (coordAlgEquiv e₀).toRingHom :=
      Matrix.ext fun i j ↦ by simp [saitoMatrix_apply, transportDeriv_apply, hX₀]
    rw [hmat, ringHom_map_det_eq, Matrix.det_submatrix_equiv_self]; rfl
  have h1 := associated_det_saitoMatrix_transportDeriv e₁
    (fun j ↦ transportDeriv e₀ (θ (eqv.symm j)))
  simp_rw [← hreidx] at h1
  rw [hdet₀, ← AlgEquiv.trans_apply, ← coordAlgEquiv_trans, ← he] at h1; exact h1

private lemma span_transportDeriv_eq_of_span {e : (σ → K) ≃ₗ[K] (τ → K)} (eqv : σ ≃ τ)
    {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hspan : Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerSubmodule A) :
    Submodule.span (MvPolynomial τ K) (Set.range fun j ↦ transportDeriv e (θ (eqv.symm j))) =
      logDerSubmodule (mapCentral e A) := by
  refine le_antisymm (Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact (mem_logDerSubmodule_transportDeriv_iff_mapCentral e).mpr
      (hspan ▸ Submodule.subset_span ⟨eqv.symm j, rfl⟩))) fun ξ hξ ↦ ?_
  have hback : transportDeriv e.symm ξ ∈ logDerSubmodule A := by
    have h1 := (mem_logDerSubmodule_transportDeriv_iff_mapCentral e.symm).mpr hξ
    rwa [mapCentral_symm_mapCentral] at h1
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp
    (hspan.symm ▸ hback)
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun j ↦ coordAlgEquiv e (c (eqv.symm j)), ?_⟩
  have hsum : ∀ s : Finset σ, transportDeriv e (∑ i ∈ s, c i • θ i) =
      ∑ i ∈ s, coordAlgEquiv e (c i) • transportDeriv e (θ i) := fun s ↦ by
    classical induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, transportDeriv_add, transportDeriv_smul, ih]
  calc ∑ j : τ, coordAlgEquiv e (c (eqv.symm j)) • transportDeriv e (θ (eqv.symm j)) =
        ∑ i : σ, coordAlgEquiv e (c i) • transportDeriv e (θ i) :=
          Fintype.sum_equiv eqv.symm _ _ fun _ ↦ rfl
    _ = transportDeriv e (∑ i : σ, c i • θ i) := (hsum Finset.univ).symm
    _ = ξ := by rw [hc, ← transportDeriv_trans, LinearEquiv.symm_trans_self, transportDeriv_refl]

end Bridge

/-! ### 2. K. Saito's Criterion -/

section SaitoCriterion
variable {K σ : Type*} [Field K] [Fintype σ]

private lemma sum_smul_apply_X (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (c : σ → MvPolynomial σ K) (i : σ) :
    (∑ j : σ, c j • θ j) (X i) = (saitoMatrix θ).mulVec c i := by
  rw [deriv_sum_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [saitoMatrix_apply, mul_comm]

lemma definingPoly_smul_pderiv_mem (A : Finset (ℙ K (Dual K (σ → K)))) (k : σ) :
    definingPoly A • pderiv k ∈ logDerSubmodule A := mem_logDerSubmodule_iff.mpr fun H hH ↦ by
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, definingPoly_def]
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun J : ℙ K (Dual K (σ → K)) ↦
    linearPoly J.rep) hH) _

variable [DecidableEq σ]

lemma cramer_smul_mem_span {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerSubmodule A) {u : MvPolynomial σ K}
    (hdet : Associated (saitoMatrix θ).det (definingPoly A * u))
    {ξ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} (hξ : ξ ∈ logDerSubmodule A) :
    ∃ b : σ → MvPolynomial σ K, ∑ j : σ, b j • θ j = u • ξ := by
  obtain ⟨w, hw⟩ := hdet.symm
  let M := saitoMatrix θ; let rhs : σ → MvPolynomial σ K := fun i ↦ ξ (X i)
  have hdvd : ∀ j : σ, definingPoly A ∣ M.cramer rhs j := fun j ↦ by
    rw [Matrix.cramer_apply, show M.updateCol j rhs = saitoMatrix (Function.update θ j ξ) from
      Matrix.ext fun i k ↦ by by_cases hk : k = j <;> simp [M, rhs, hk, saitoMatrix_apply]]
    exact definingPoly_dvd_det_saitoMatrix fun k ↦ by
      by_cases hk : k = j
      · simpa [hk] using hξ
      · simpa [hk] using hθ k
  choose a ha using hdvd
  refine ⟨fun j ↦ (w⁻¹ : (MvPolynomial σ K)ˣ) * a j, deriv_ext_X fun i ↦
    mul_left_cancel₀ (definingPoly_ne_zero A) (mul_left_cancel₀ w.ne_zero ?_)⟩
  have hcram := congrFun (Matrix.mulVec_cramer M rhs) i
  rw [Matrix.mulVec, dotProduct] at hcram; simp only [Pi.smul_apply, smul_eq_mul] at hcram
  rw [deriv_sum_apply, Finset.mul_sum, Finset.mul_sum]
  calc ∑ j : σ, (w : MvPolynomial σ K) * (definingPoly A * (((w⁻¹ : (MvPolynomial σ K)ˣ) *
          a j) • θ j) (X i)) = ∑ j : σ, M i j * (definingPoly A * a j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [M, saitoMatrix_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [show (w : MvPolynomial σ K) * (definingPoly A * (((w⁻¹ : (MvPolynomial σ K)ˣ) *
            a j) * θ j (X i))) = ((w : MvPolynomial σ K) * (w⁻¹ : (MvPolynomial σ K)ˣ)) *
            (θ j (X i) * (definingPoly A * a j)) by ring, Units.mul_inv, one_mul]
    _ = ∑ j : σ, M i j * M.cramer rhs j := Finset.sum_congr rfl fun j _ ↦ by rw [← ha j]
    _ = M.det * ξ (X i) := hcram
    _ = (w : MvPolynomial σ K) * (definingPoly A * (u • ξ) (X i)) := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; rw [← hw]; ring

private lemma det_dvd_prod_of_span_diagonal
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {dcol : σ → MvPolynomial σ K}
    (hmem : ∀ k : σ, dcol k • pderiv k ∈ Submodule.span (MvPolynomial σ K) (Set.range θ)) :
    (saitoMatrix θ).det ∣ ∏ k : σ, dcol k := by
  choose B hB using fun k : σ ↦
    (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp (hmem k)
  let Bmat : Matrix σ σ (MvPolynomial σ K) := Matrix.of fun j k ↦ B k j
  refine ⟨Bmat.det, ?_⟩
  rw [← Matrix.det_mul, ← Matrix.det_diagonal]; congr 1
  exact Matrix.ext fun i k ↦ by
    have hBk := congrArg (fun D ↦ D (X i)) (hB k); rw [deriv_sum_apply] at hBk
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    exact (calc ∑ j : σ, saitoMatrix θ i j * Bmat j k = ∑ j : σ, B k j * θ j (X i) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [Bmat, saitoMatrix_apply, mul_comm]
      _ = (dcol k • pderiv k) (X i) := by simpa using hBk
      _ = if i = k then dcol i else 0 := by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, MvPolynomial.pderiv_X]
          by_cases hik : i = k <;> simp [hik]).symm

/-- A family `θ` of derivations with nonzero Saito determinant is linearly independent over `S`. -/
theorem linearIndependent_of_det_saitoMatrix_ne_zero
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hdet : (saitoMatrix θ).det ≠ 0) : LinearIndependent (MvPolynomial σ K) θ := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hmul : (saitoMatrix θ).mulVec c = 0 := funext fun i ↦ by rw [← sum_smul_apply_X, hc]; simp
  have hadj : (saitoMatrix θ).det • c = 0 := by
    have h1 := congrArg (fun M : Matrix σ σ (MvPolynomial σ K) ↦ M.mulVec c)
      (Matrix.adjugate_mul (saitoMatrix θ))
    rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h1
    exact h1.symm
  have hj := congrFun hadj j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hj
  exact hj.resolve_left hdet

/-- **Saito sufficiency**: if `θ j ∈ logDerSubmodule A` and `det (saitoMatrix θ)` is associated to
`definingPoly A`, then `θ` spans `logDerSubmodule A`. -/
theorem span_eq_logDerSubmodule_of_associated_det {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerSubmodule A)
    (hdet : Associated (saitoMatrix θ).det (definingPoly A)) :
    Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerSubmodule A :=
  le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hθ j)) fun η hη ↦
    (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mpr <| by
      simpa [one_smul] using cramer_smul_mem_span (u := (1 : MvPolynomial σ K)) hθ
        (by simpa [mul_one] using hdet) hη

/-- The `MvPolynomial σ K`-basis of `logDerSubmodule A` provided by Saito's criterion. -/
noncomputable def saitoBasis {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerSubmodule A)
    (hdet : Associated (saitoMatrix θ).det (definingPoly A)) :
    Module.Basis σ (MvPolynomial σ K) (logDerSubmodule A) :=
  Module.Basis.mk (v := fun j ↦ ⟨θ j, hθ j⟩)
    ((linearIndependent_of_det_saitoMatrix_ne_zero (θ := θ) fun h0 ↦ definingPoly_ne_zero A (by
        obtain ⟨u, hu⟩ := hdet; rw [h0, zero_mul] at hu; exact hu.symm)).of_comp
      (logDerSubmodule A).subtype)
    (fun ⟨η, hη⟩ _ ↦ by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp
        ((span_eq_logDerSubmodule_of_associated_det hθ hdet).symm ▸ hη)
      exact (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mpr
        ⟨c, Subtype.ext (by simpa [Submodule.coe_sum] using hc)⟩)

@[simp] theorem saitoBasis_apply {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerSubmodule A)
    (hdet : Associated (saitoMatrix θ).det (definingPoly A)) (j : σ) :
    (saitoBasis hθ hdet j : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) = θ j := by
  simp [saitoBasis]

/-- **Homogeneous degree criterion**: for homogeneous `θ j ∈ logDerSubmodule A` of degrees `d j`,
`det (saitoMatrix θ)` is associated to `definingPoly A` iff it is nonzero and
`∑ j, d j = A.card`. -/
theorem associated_det_saitoMatrix_iff_of_homogeneous {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθ : ∀ j, θ j ∈ logDerSubmodule A) (hhom : ∀ j, IsHomogeneousDeriv (θ j) (d j)) :
    Associated (saitoMatrix θ).det (definingPoly A) ↔
      (saitoMatrix θ).det ≠ 0 ∧ ∑ j, d j = A.card := by
  have hhom_det := isHomogeneous_det_saitoMatrix hhom; constructor
  · rintro ⟨u, hu⟩
    have hne : (saitoMatrix θ).det ≠ 0 := fun h0 ↦
      definingPoly_ne_zero A (by rw [← hu, h0, zero_mul])
    have hdeg := congrArg MvPolynomial.totalDegree hu
    rw [MvPolynomial.totalDegree_mul_of_isDomain hne u.ne_zero,
      (MvPolynomial.isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit, add_zero,
      hhom_det.totalDegree hne, totalDegree_definingPoly] at hdeg
    exact ⟨hne, hdeg⟩
  · rintro ⟨hne, hsum⟩
    obtain ⟨q, hq⟩ := definingPoly_dvd_det_saitoMatrix hθ
    have hq0 : q ≠ 0 := fun h0 ↦ hne (by simp [hq, h0])
    have hdeg := congrArg MvPolynomial.totalDegree hq
    rw [hhom_det.totalDegree hne, MvPolynomial.totalDegree_mul_of_isDomain
      (definingPoly_ne_zero A) hq0, totalDegree_definingPoly, hsum] at hdeg
    obtain ⟨u, rfl⟩ := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hq0).mpr (by omega)
    exact ⟨u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩

private lemma not_sq_dvd_det_of_span_coord {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hspan : Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerSubmodule A)
    {H : ℙ K (Dual K (σ → K))} (hH : H ∈ A) {i₀ : σ}
    (hHproj : hyperplane H = LinearMap.ker (LinearMap.proj (R := K) i₀)) :
    ¬ (linearPoly H.rep ^ 2 ∣ (saitoMatrix θ).det) := by
  classical
  set Q := definingPoly A; set Q' := definingPoly (A.erase H)
  have hQQ' : Q = linearPoly H.rep * Q' := by
    rw [show Q = definingPoly (insert H (A.erase H)) by rw [Finset.insert_erase hH],
      definingPoly_insert (Finset.notMem_erase H A)]
  let dcol : σ → MvPolynomial σ K := fun k ↦ if k = i₀ then Q else Q'
  have hdvd : (saitoMatrix θ).det ∣ ∏ k : σ, dcol k :=
    det_dvd_prod_of_span_diagonal fun k ↦ hspan.symm ▸ by
      by_cases hk : k = i₀
      · simpa [dcol, hk] using definingPoly_smul_pderiv_mem A i₀
      · simp only [dcol, hk, ↓reduceIte]; refine mem_logDerSubmodule_iff.mpr fun J hJ ↦ ?_
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hJH : J = H
        · subst hJH
          have hv : Pi.single k (1 : K) ∈ hyperplane J := by
            rw [hHproj, LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_of_ne (Ne.symm hk)]
          rw [pderiv_linearPoly, mem_hyperplane_iff_rep.mp hv, map_zero, mul_zero]
          exact dvd_zero _
        · rw [show Q' = ∏ L ∈ A.erase H, linearPoly L.rep from definingPoly_def _]
          exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hJH, hJ⟩)) _
  have hprod : ∏ k : σ, dcol k = linearPoly H.rep * (Q' * ∏ k ∈ Finset.univ.erase i₀, Q') := by
    rw [← Finset.mul_prod_erase Finset.univ dcol (Finset.mem_univ i₀)]
    simp only [dcol, ↓reduceIte, hQQ', mul_assoc]; congr 2
    exact Finset.prod_congr rfl fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk)
  intro hsq
  have hp_dvd : linearPoly H.rep ∣ Q' * ∏ k ∈ Finset.univ.erase i₀, Q' :=
    (mul_dvd_mul_iff_left (mt linearPoly_eq_zero_iff.mp H.rep_ne_zero)).mp (by
      have h1 := hsq.trans hdvd
      rw [sq, hprod] at h1; exact h1)
  have hprime := prime_linearPoly H.rep_ne_zero
  rcases hprime.dvd_or_dvd hp_dvd with h1 | h2
  · exact linearPoly_not_dvd_definingPoly_of_notMem' (Finset.notMem_erase H A) h1
  · rw [prime_dvd_finset_prod_iff' hprime] at h2; obtain ⟨_, _, h1⟩ := h2
    exact linearPoly_not_dvd_definingPoly_of_notMem' (Finset.notMem_erase H A) h1

/-- **Saito necessity** (over ANY field `K`): if `θ` spans `logDerSubmodule A`, then
`det (saitoMatrix θ)` is associated to `definingPoly A`. -/
theorem associated_det_saitoMatrix_of_span {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hspan : Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerSubmodule A) :
    Associated (saitoMatrix θ).det (definingPoly A) := by
  have hθ : ∀ j, θ j ∈ logDerSubmodule A := fun j ↦ hspan ▸ Submodule.subset_span ⟨j, rfl⟩
  have hdvd_pow : (saitoMatrix θ).det ∣ definingPoly A ^ Fintype.card σ := by
    simpa using det_dvd_prod_of_span_diagonal (θ := θ) (dcol := fun _ ↦ definingPoly A)
      fun k ↦ hspan.symm ▸ definingPoly_smul_pderiv_mem A k
  have hdet_ne : (saitoMatrix θ).det ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hdvd_pow; exact pow_ne_zero _ (definingPoly_ne_zero A) hdvd_pow
  obtain ⟨q, hq⟩ := definingPoly_dvd_det_saitoMatrix hθ
  have hq_ne : q ≠ 0 := fun h0 ↦ hdet_ne (by simp [hq, h0])
  have hunit : IsUnit q := by
    by_contra hnu
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq_ne
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    have hp_Q : p ∣ definingPoly A := hp_prime.dvd_of_dvd_pow
      ((hp_dvd.trans (dvd_mul_left q (definingPoly A))).trans (hq ▸ hdvd_pow))
    rw [definingPoly_def, prime_dvd_finset_prod_iff' hp_prime] at hp_Q
    obtain ⟨H, hH, hp_H⟩ := hp_Q
    have hH_sq : linearPoly H.rep ^ 2 ∣ (saitoMatrix θ).det := by
      rw [hq, sq, definingPoly_def]
      exact mul_dvd_mul (Finset.dvd_prod_of_mem _ hH)
        ((hp_irr.associated_of_dvd (irreducible_linearPoly H.rep_ne_zero) hp_H).symm.dvd.trans
          hp_dvd)
    obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero H.rep_ne_zero
    let e := shearToCoordEquiv H.rep i₀ hi₀
    have hH'_plane : hyperplane (mapDual e H) = LinearMap.ker (LinearMap.proj (R := K) i₀) := by
      ext w; rw [hyperplane_mapDual, Submodule.mem_map_equiv,
        mem_hyperplane_iff_rep, LinearMap.mem_ker]
      exact iff_of_eq (congrArg (· = 0)
        (LinearMap.congr_fun (shearToCoordEquiv_dual H.rep i₀ hi₀) w))
    have hnsq := not_sq_dvd_det_of_span_coord
      (span_transportDeriv_eq_of_span (e := e) (Equiv.refl σ) hspan)
      ((mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩) hH'_plane
    have hlin_assoc : Associated (coordAlgEquiv e (linearPoly H.rep))
        (linearPoly (mapDual e H).rep) := by
      rw [coordAlgEquiv_linearPoly]
      have hne : H.rep.comp e.symm.toLinearMap ≠ 0 :=
        (LinearEquiv.map_ne_zero_iff e.symm.dualMap).mpr H.rep_ne_zero
      change Associated (linearPoly (H.rep.comp e.symm.toLinearMap)) (linearPoly (mapDual e H).rep)
      rw [associated_linearPoly_iff hne (mapDual e H).rep_ne_zero, Projectivization.mk_rep]
      conv_rhs => rw [← H.mk_rep, mapDual_mk]
      rfl
    have hlin_sq : Associated (linearPoly (mapDual e H).rep ^ 2)
        (coordAlgEquiv e (linearPoly H.rep) ^ 2) := by
      rw [sq, sq]; exact hlin_assoc.symm.mul_mul hlin_assoc.symm
    exact hnsq ((hlin_sq.dvd.trans (by rw [← map_pow]; exact map_dvd (coordAlgEquiv e) hH_sq)).trans
      (associated_det_saitoMatrix_transportDeriv e θ).symm.dvd)
  obtain ⟨u, rfl⟩ := hunit; exact ⟨u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩

/-- **K. Saito's criterion** (span form). -/
theorem saito_criterion_span {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerSubmodule A) :
    Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerSubmodule A ↔
      Associated (saitoMatrix θ).det (definingPoly A) :=
  ⟨associated_det_saitoMatrix_of_span, span_eq_logDerSubmodule_of_associated_det hθ⟩

/-- **K. Saito's criterion** (full basis equivalence). -/
theorem saito_criterion {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerSubmodule A) :
    (Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerSubmodule A ∧
        LinearIndependent (MvPolynomial σ K) θ) ↔
      Associated (saitoMatrix θ).det (definingPoly A) :=
  ⟨fun h ↦ associated_det_saitoMatrix_of_span h.1, fun hdet ↦
    ⟨span_eq_logDerSubmodule_of_associated_det hθ hdet,
      linearIndependent_of_det_saitoMatrix_ne_zero fun h0 ↦ definingPoly_ne_zero A (by
        obtain ⟨u, hu⟩ := hdet; rw [h0, zero_mul] at hu; exact hu.symm)⟩⟩

end SaitoCriterion

/-! ### 3. Homogeneous component scaling and uniqueness of exponents -/

section ExponentUniqueness
variable {K σ : Type*} [CommSemiring K] [Fintype σ]

/-- The degree-`k` homogeneous component of `p • η` for a degree-`d` homogeneous derivation `η`. -/
theorem homogComponentDeriv_smul_of_isHomogeneousDeriv (k : ℕ) (p : MvPolynomial σ K)
    {η : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : ℕ}
    (hη : IsHomogeneousDeriv η d) :
    homogComponentDeriv k (p • η) =
      if d ≤ k then homogeneousComponent (k - d) p • η else 0 :=
  deriv_ext_X fun i ↦ by
    rw [homogComponentDeriv_X, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      homogeneousComponent_mul_of_isHomogeneous (isHomogeneousDeriv_iff.mp hη i) k]
    split_ifs <;> simp

/-- For `k = d`, `homogComponentDeriv d (p • η) = C (eval 0 p) • η`. -/
theorem homogComponentDeriv_smul_self (p : MvPolynomial σ K)
    {η : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : ℕ}
    (hη : IsHomogeneousDeriv η d) :
    homogComponentDeriv d (p • η) =
      (C (MvPolynomial.eval (0 : σ → K) p) : MvPolynomial σ K) • η := by
  rw [homogComponentDeriv_smul_of_isHomogeneousDeriv d p hη]
  simp [MvPolynomial.homogeneousComponent_zero, MvPolynomial.eval_zero,
    MvPolynomial.constantCoeff_eq]

lemma homogComponentDeriv_of_isHomogeneousDeriv
    {η : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : ℕ}
    (hη : IsHomogeneousDeriv η d) : homogComponentDeriv d η = η :=
  deriv_ext_X fun i ↦ by
    rw [homogComponentDeriv_X, MvPolynomial.homogeneousComponent_of_mem
      (isHomogeneousDeriv_iff.mp hη i)]; simp

lemma homogComponentDeriv_sum {ι : Type*} (s : Finset ι) (k : ℕ)
    (f : ι → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    homogComponentDeriv k (∑ i ∈ s, f i) = ∑ i ∈ s, homogComponentDeriv k (f i) :=
  deriv_ext_X fun x ↦ by
    rw [homogComponentDeriv_X, deriv_sum_apply, map_sum, deriv_sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (homogComponentDeriv_X k (f i) x).symm

private lemma homog_coeff_matrix_exists {K' σ' ι₁ ι₂ : Type*} [Field K'] [Finite σ']
    [Fintype ι₂] {θ₁ : ι₁ → Derivation K' (MvPolynomial σ' K') (MvPolynomial σ' K')} {d₁ : ι₁ → ℕ}
    {θ₂ : ι₂ → Derivation K' (MvPolynomial σ' K') (MvPolynomial σ' K')} {d₂ : ι₂ → ℕ}
    (h₁ : ∀ i, IsHomogeneousDeriv (θ₁ i) (d₁ i)) (h₂ : ∀ j, IsHomogeneousDeriv (θ₂ j) (d₂ j))
    (hle : ∀ i, θ₁ i ∈ Submodule.span (MvPolynomial σ' K') (Set.range θ₂)) :
    ∃ P : ι₂ → ι₁ → MvPolynomial σ' K', (∀ i, ∑ j : ι₂, P j i • θ₂ j = θ₁ i) ∧
      (∀ j i, d₂ j ≠ d₁ i → MvPolynomial.eval (0 : σ' → K') (P j i) = 0) := by
  classical
  let _ := Fintype.ofFinite σ'
  choose R hR using fun i : ι₁ ↦
    (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ' K')).mp (hle i)
  refine ⟨fun j i ↦ if d₂ j ≤ d₁ i then homogeneousComponent (d₁ i - d₂ j) (R i j) else 0,
    fun i ↦ ?_, fun j i hne ↦ ?_⟩
  · have h := congrArg (homogComponentDeriv (d₁ i)) (hR i)
    rw [homogComponentDeriv_of_isHomogeneousDeriv (h₁ i), homogComponentDeriv_sum] at h
    rw [← h]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [homogComponentDeriv_smul_of_isHomogeneousDeriv (d₁ i) (R i j) (h₂ j)]
    by_cases hd : d₂ j ≤ d₁ i <;> simp [hd]
  · dsimp only; by_cases hle' : d₂ j ≤ d₁ i
    · simp only [hle', ↓reduceIte]
      exact eval_zero_of_isHomogeneous_pos (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
        (by omega)
    · simp [hle']

private lemma coeff_matrix_mul_eq_one {R M ι₁ ι₂ : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    {θ₁ : ι₁ → M} {θ₂ : ι₂ → M} (hli : LinearIndependent R θ₁)
    {P : ι₂ → ι₁ → R} {Q : ι₁ → ι₂ → R}
    (hP : ∀ i, ∑ j : ι₂, P j i • θ₂ j = θ₁ i) (hQ : ∀ j, ∑ i : ι₁, Q i j • θ₁ i = θ₂ j)
    (i₁ i₂ : ι₁) : ∑ j : ι₂, Q i₁ j * P j i₂ = if i₁ = i₂ then 1 else 0 := by
  have h1 : ∑ i : ι₁, (∑ j : ι₂, Q i j * P j i₂) • θ₁ i = θ₁ i₂ := calc
    ∑ i : ι₁, (∑ j : ι₂, Q i j * P j i₂) • θ₁ i =
        ∑ j : ι₂, P j i₂ • ∑ i : ι₁, Q i j • θ₁ i := by
      simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (P j i₂)]
    _ = ∑ j : ι₂, P j i₂ • θ₂ j := Finset.sum_congr rfl fun j _ ↦ by rw [hQ j]
    _ = θ₁ i₂ := hP i₂
  have heq : ∑ i : ι₁, (∑ j : ι₂, Q i j * P j i₂ - if i = i₂ then 1 else 0) • θ₁ i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ heq i₁)

private lemma block_matrix_mul_eq_one {K' α β : Type*} [CommSemiring K'] [Fintype β]
    [DecidableEq α] (k : ℕ) (f : α → ℕ) (g : β → ℕ)
    (M₁ : α → β → K') (M₂ : β → α → K')
    (h0 : ∀ b a, g b ≠ f a → M₂ b a = 0)
    (hmul : ∀ a₁ a₂, ∑ b : β, M₁ a₁ b * M₂ b a₂ = if a₁ = a₂ then 1 else 0) :
    (Matrix.of fun (a : {x // f x = k}) (b : {y // g y = k}) ↦ M₁ a.val b.val) *
      (Matrix.of fun (b : {y // g y = k}) (a : {x // f x = k}) ↦ M₂ b.val a.val) = 1 := by
  refine Matrix.ext fun a₁ a₂ ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ b : {b : β // g b = k}, M₁ a₁.val b.val * M₂ b.val a₂.val =
      ∑ b ∈ Finset.univ.filter (fun b ↦ g b = k), M₁ a₁.val b * M₂ b a₂.val :=
    (Finset.sum_subtype (Finset.univ.filter fun b ↦ g b = k)
      (fun _ ↦ by simp) (fun b ↦ M₁ a₁.val b * M₂ b a₂.val)).symm
  have hsub : ∑ b ∈ Finset.univ.filter (fun b ↦ g b = k), M₁ a₁.val b * M₂ b a₂.val =
      ∑ b : β, M₁ a₁.val b * M₂ b a₂.val :=
    Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb ↦ by
      rw [h0 b a₂.val (by rw [a₂.property]; simpa using hb), mul_zero]
  change ∑ b : {b : β // g b = k}, M₁ a₁.val b.val * M₂ b.val a₂.val = _
  rw [hsum, hsub, hmul a₁.val a₂.val]; simp [Subtype.ext_iff]

/-- **Uniqueness of homogeneous basis degrees**: any two homogeneous `MvPolynomial σ K`-bases of
the same submodule of `Derivation K (MvPolynomial σ K) (MvPolynomial σ K)` share the same degree
multiset. -/
theorem multiset_degrees_eq_of_homogeneous_basis {K' σ' ι₁ ι₂ : Type*} [Field K']
    [Finite σ'] [Fintype ι₁] [Fintype ι₂]
    {θ₁ : ι₁ → Derivation K' (MvPolynomial σ' K') (MvPolynomial σ' K')} {d₁ : ι₁ → ℕ}
    {θ₂ : ι₂ → Derivation K' (MvPolynomial σ' K') (MvPolynomial σ' K')} {d₂ : ι₂ → ℕ}
    (h₁_hom : ∀ i, IsHomogeneousDeriv (θ₁ i) (d₁ i))
    (h₂_hom : ∀ j, IsHomogeneousDeriv (θ₂ j) (d₂ j))
    (h₁_li : LinearIndependent (MvPolynomial σ' K') θ₁)
    (h₂_li : LinearIndependent (MvPolynomial σ' K') θ₂)
    (hspan : Submodule.span (MvPolynomial σ' K') (Set.range θ₁) =
      Submodule.span (MvPolynomial σ' K') (Set.range θ₂)) :
    Finset.univ.val.map d₁ = Finset.univ.val.map d₂ := by
  classical
  obtain ⟨P, hP, hP0⟩ := homog_coeff_matrix_exists h₁_hom h₂_hom
    fun i ↦ hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨Q, hQ, hQ0⟩ := homog_coeff_matrix_exists h₂_hom h₁_hom
    fun j ↦ hspan.symm ▸ Submodule.subset_span ⟨j, rfl⟩
  let A : ι₁ → ι₂ → K' := fun i j ↦ MvPolynomial.eval 0 (Q i j)
  let B : ι₂ → ι₁ → K' := fun j i ↦ MvPolynomial.eval 0 (P j i)
  refine Multiset.ext.mpr fun k ↦ ?_
  let S₁ := {i : ι₁ // d₁ i = k}; let S₂ := {j : ι₂ // d₂ j = k}
  have hAB : (Matrix.of fun (i : S₁) (j : S₂) ↦ A i.val j.val) *
      (Matrix.of fun (j : S₂) (i : S₁) ↦ B j.val i.val) = 1 :=
    block_matrix_mul_eq_one k d₁ d₂ A B hP0 fun i₁ i₂ ↦ by
      have := congrArg (MvPolynomial.eval (0 : σ' → K')) (coeff_matrix_mul_eq_one h₁_li hP hQ i₁ i₂)
      simpa [A, B, map_sum, map_mul, apply_ite] using this
  have hBA : (Matrix.of fun (j : S₂) (i : S₁) ↦ B j.val i.val) *
      (Matrix.of fun (i : S₁) (j : S₂) ↦ A i.val j.val) = 1 :=
    block_matrix_mul_eq_one k d₂ d₁ B A hQ0 fun j₁ j₂ ↦ by
      have := congrArg (MvPolynomial.eval (0 : σ' → K')) (coeff_matrix_mul_eq_one h₂_li hQ hP j₁ j₂)
      simpa [A, B, map_sum, map_mul, apply_ite] using this
  let Amat : Matrix S₁ S₂ K' := Matrix.of fun i j ↦ A i.val j.val
  let Bmat : Matrix S₂ S₁ K' := Matrix.of fun j i ↦ B j.val i.val
  have heqv : (S₁ → K') ≃ₗ[K'] (S₂ → K') := LinearEquiv.ofLinearMap Bmat.mulVecLin Amat.mulVecLin
    (LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, Bmat, Amat, hBA, Matrix.one_mulVec])
    (LinearMap.ext fun u ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, Bmat, Amat, hAB, Matrix.one_mulVec])
  have hcard : Fintype.card S₁ = Fintype.card S₂ := by
    simpa [Module.finrank_fintype_fun_eq_card] using heqv.finrank_eq
  rw [Multiset.count_map, Multiset.count_map]
  have h1 : Multiset.card (Finset.univ.val.filter fun i : ι₁ ↦ k = d₁ i) = Fintype.card S₁ := by
    rw [Fintype.card_subtype, ← Finset.card_val, Finset.filter_val]
    congr 2; ext i; exact eq_comm
  have h2 : Multiset.card (Finset.univ.val.filter fun j : ι₂ ↦ k = d₂ j) = Fintype.card S₂ := by
    rw [Fintype.card_subtype, ← Finset.card_val, Finset.filter_val]
    congr 2; ext j; exact eq_comm
  rw [h1, h2, hcard]

end ExponentUniqueness

/-! ### 4. Coordinate-free `IsFreeCentral` and `exponents` -/

section FreeCoord
variable {K σ τ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

/-- Coordinate freeness: `logDerSubmodule A` admits a homogeneous `σ`-indexed Saito basis. -/
def IsFreeCoord (A : Finset (ℙ K (Dual K (σ → K)))) : Prop :=
  ∃ (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (d : σ → ℕ),
    (∀ j, θ j ∈ logDerSubmodule A ∧ IsHomogeneousDeriv (θ j) (d j)) ∧
      Associated (saitoMatrix θ).det (definingPoly A)

lemma isFreeCoord_def (A : Finset (ℙ K (Dual K (σ → K)))) : IsFreeCoord A ↔
    ∃ (θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (d : σ → ℕ),
      (∀ j, θ j ∈ logDerSubmodule A ∧ IsHomogeneousDeriv (θ j) (d j)) ∧
        Associated (saitoMatrix θ).det (definingPoly A) := Iff.rfl

private lemma isFreeCoord_mapCentral_of {σ' τ' : Type*} [Fintype σ'] [DecidableEq σ']
    [Fintype τ'] [DecidableEq τ'] (f : (σ' → K) ≃ₗ[K] (τ' → K)) (eqv : σ' ≃ τ')
    {B : Finset (ℙ K (Dual K (σ' → K)))} (hB : IsFreeCoord B) : IsFreeCoord (mapCentral f B) := by
  obtain ⟨θ, d, hθd, hdet⟩ := hB
  exact ⟨fun j ↦ transportDeriv f (θ (eqv.symm j)), fun j ↦ d (eqv.symm j), fun j ↦
    ⟨(mem_logDerSubmodule_transportDeriv_iff_mapCentral f).mpr (hθd (eqv.symm j)).1,
      (isHomogeneousDeriv_transportDeriv f).mpr (hθd (eqv.symm j)).2⟩,
    ((associated_det_saitoMatrix_transportDeriv_equiv f eqv θ).trans
      (hdet.map (coordAlgEquiv f).toMonoidHom)).trans (associated_definingPoly_mapCentral f B)⟩

/-- `IsFreeCoord` is invariant under coordinate change `e : (σ → K) ≃ₗ[K] (τ → K)`. -/
theorem isFreeCoord_mapCentral_iff [Fintype τ] [DecidableEq τ]
    (e : (σ → K) ≃ₗ[K] (τ → K)) (A : Finset (ℙ K (Dual K (σ → K)))) :
    IsFreeCoord (mapCentral e A) ↔ IsFreeCoord A := by
  have hcard : Fintype.card σ = Fintype.card τ := by
    simpa [Module.finrank_fintype_fun_eq_card] using e.finrank_eq
  exact ⟨fun h ↦ by
      have := isFreeCoord_mapCentral_of e.symm (Fintype.equivOfCardEq hcard.symm) h
      rwa [mapCentral_symm_mapCentral] at this,
    isFreeCoord_mapCentral_of e (Fintype.equivOfCardEq hcard)⟩

/-- The unique multiset of homogeneous basis degrees of a free coordinate arrangement (or `0`). -/
noncomputable def coordExponents (A : Finset (ℙ K (Dual K (σ → K)))) : Multiset ℕ := by
  classical exact if h : IsFreeCoord A then Finset.univ.val.map h.choose_spec.choose else 0

theorem coordExponents_of_not_isFreeCoord {A : Finset (ℙ K (Dual K (σ → K)))}
    (h : ¬ IsFreeCoord A) : coordExponents A = 0 := by classical simp [coordExponents, h]

/-- Any homogeneous Saito basis `(θ, d)` determines `coordExponents A`. -/
theorem coordExponents_eq_of_saito {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθd : ∀ j, θ j ∈ logDerSubmodule A ∧ IsHomogeneousDeriv (θ j) (d j))
    (hdet : Associated (saitoMatrix θ).det (definingPoly A)) :
    coordExponents A = Finset.univ.val.map d := by
  have hfree : IsFreeCoord A := ⟨θ, d, hθd, hdet⟩
  classical simp only [coordExponents, hfree, ↓reduceDIte]
  obtain ⟨h1, hdet1⟩ := hfree.choose_spec.choose_spec
  have hs1 := (saito_criterion fun j ↦ (h1 j).1).mpr hdet1
  have hs2 := (saito_criterion fun j ↦ (hθd j).1).mpr hdet
  exact multiset_degrees_eq_of_homogeneous_basis (fun j ↦ (h1 j).2) (fun j ↦ (hθd j).2)
    hs1.2 hs2.2 (hs1.1.trans hs2.1.symm)

/-- `coordExponents` is invariant under `mapCentral e`. -/
theorem coordExponents_mapCentral [Fintype τ] [DecidableEq τ]
    (e : (σ → K) ≃ₗ[K] (τ → K)) (A : Finset (ℙ K (Dual K (σ → K)))) :
    coordExponents (mapCentral e A) = coordExponents A := by
  by_cases hA : IsFreeCoord A
  · obtain ⟨θ, d, hθd, hdet⟩ := hA
    have hcard : Fintype.card σ = Fintype.card τ := by
      simpa [Module.finrank_fintype_fun_eq_card] using e.finrank_eq
    let eqv : σ ≃ τ := Fintype.equivOfCardEq hcard
    rw [coordExponents_eq_of_saito hθd hdet, coordExponents_eq_of_saito
      (θ := fun j : τ ↦ transportDeriv e (θ (eqv.symm j))) (d := fun j ↦ d (eqv.symm j))
      (fun j ↦ ⟨(mem_logDerSubmodule_transportDeriv_iff_mapCentral e).mpr (hθd (eqv.symm j)).1,
        (isHomogeneousDeriv_transportDeriv e).mpr (hθd (eqv.symm j)).2⟩)
      (((associated_det_saitoMatrix_transportDeriv_equiv e eqv θ).trans
        (hdet.map (coordAlgEquiv e).toMonoidHom)).trans (associated_definingPoly_mapCentral e A))]
    have hmap : (Finset.univ : Finset τ).val.map eqv.symm = (Finset.univ : Finset σ).val := by
      simp
    change (Finset.univ : Finset τ).val.map (d ∘ eqv.symm) = _
    rw [← Multiset.map_map, hmap]
  · rw [coordExponents_of_not_isFreeCoord hA,
      coordExponents_of_not_isFreeCoord (mt (isFreeCoord_mapCentral_iff e A).mp hA)]

lemma isHomogeneousDeriv_pderiv {σ' : Type*} (j : σ') :
    IsHomogeneousDeriv (pderiv (R := K) j) 0 := by
  classical
  exact isHomogeneousDeriv_iff.mpr fun i ↦ by
    rw [MvPolynomial.pderiv_X]; simp only [Pi.single_apply]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one σ' K
    · exact MvPolynomial.isHomogeneous_zero σ' K 0

private lemma det_saitoMatrix_pderiv : (saitoMatrix fun j : σ ↦ pderiv (R := K) j).det = 1 := by
  have hmat : saitoMatrix (fun j : σ ↦ pderiv (R := K) j) = 1 := Matrix.ext fun i j ↦ by
    simp [saitoMatrix_apply, MvPolynomial.pderiv_X, Matrix.one_apply, Pi.single_apply]
  rw [hmat, Matrix.det_one]

/-- The empty coordinate arrangement is free with `|σ|` exponents equal to `0`. -/
theorem isFreeCoord_empty : IsFreeCoord (∅ : Finset (ℙ K (Dual K (σ → K)))) :=
  ⟨fun j ↦ pderiv j, fun _ ↦ 0, fun j ↦ ⟨by simp, isHomogeneousDeriv_pderiv j⟩,
    by rw [det_saitoMatrix_pderiv, definingPoly_empty]⟩

theorem coordExponents_empty :
    coordExponents (∅ : Finset (ℙ K (Dual K (σ → K)))) = Multiset.replicate (Fintype.card σ) 0 := by
  rw [coordExponents_eq_of_saito (θ := fun j : σ ↦ pderiv j) (d := fun _ ↦ 0)
    (fun j ↦ ⟨by simp, isHomogeneousDeriv_pderiv j⟩)
    (by rw [det_saitoMatrix_pderiv, definingPoly_empty]),
    Multiset.map_const', Finset.card_val, Finset.card_univ]

end FreeCoord

section FreeCentral
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Coordinate-free freeness of a finite central hyperplane arrangement `A` in `V`. -/
def IsFreeCentral (A : Finset (ℙ K (Dual K V))) : Prop :=
  ∃ e : V ≃ₗ[K] (Fin (finrank K V) → K), IsFreeCoord (mapCentral e A)

lemma isFreeCentral_def (A : Finset (ℙ K (Dual K V))) :
    IsFreeCentral A ↔ ∃ e : V ≃ₗ[K] (Fin (finrank K V) → K), IsFreeCoord (mapCentral e A) := Iff.rfl

private lemma mapCentral_change_frame {σ τ : Type*} (e₁ : V ≃ₗ[K] (σ → K)) (e₂ : V ≃ₗ[K] (τ → K))
    (A : Finset (ℙ K (Dual K V))) :
    mapCentral e₂ A = mapCentral (e₁.symm.trans e₂) (mapCentral e₁ A) := by
  rw [← mapCentral_trans]; congr 1; ext v; simp

variable [Module.Finite K V]

/-- `IsFreeCentral A` holds iff `mapCentral e A` is coordinate-free for ANY frame `e`. -/
theorem isFreeCentral_iff_of_equiv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : V ≃ₗ[K] (σ → K)) (A : Finset (ℙ K (Dual K V))) :
    IsFreeCentral A ↔ IsFreeCoord (mapCentral e A) :=
  ⟨fun ⟨e₀, h₀⟩ ↦ by rw [mapCentral_change_frame e₀ e A, isFreeCoord_mapCentral_iff]; exact h₀,
    fun h ↦ ⟨(Module.finBasis K V).equivFun, by
      rw [mapCentral_change_frame e _ A, isFreeCoord_mapCentral_iff]; exact h⟩⟩

/-- `IsFreeCentral A` holds iff `mapCentral e A` is coordinate-free for EVERY coordinate frame. -/
theorem isFreeCentral_iff_forall_equiv (A : Finset (ℙ K (Dual K V))) :
    IsFreeCentral A ↔ ∀ e : V ≃ₗ[K] (Fin (finrank K V) → K), IsFreeCoord (mapCentral e A) :=
  ⟨fun h e ↦ (isFreeCentral_iff_of_equiv e A).mp h, fun h ↦ ⟨(Module.finBasis K V).equivFun, h _⟩⟩

/-- Coordinate-free exponents multiset of a finite central arrangement `A` (`0` if not free). -/
noncomputable def exponents (A : Finset (ℙ K (Dual K V))) : Multiset ℕ :=
  coordExponents (mapCentral (Module.finBasis K V).equivFun A)

lemma exponents_def (A : Finset (ℙ K (Dual K V))) :
    exponents A = coordExponents (mapCentral (Module.finBasis K V).equivFun A) := by rfl

/-- `exponents A` equals `coordExponents (mapCentral e A)` for ANY coordinate frame `e`. -/
theorem exponents_eq_coordExponents {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : V ≃ₗ[K] (σ → K)) (A : Finset (ℙ K (Dual K V))) :
    exponents A = coordExponents (mapCentral e A) := by
  rw [exponents_def, mapCentral_change_frame (Module.finBasis K V).equivFun e A,
    coordExponents_mapCentral]

/-- On coordinate space `σ → K`, `exponents A = coordExponents A` and
`IsFreeCentral A ↔ IsFreeCoord A`. -/
theorem exponents_coord {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) : exponents A = coordExponents A := by
  simpa using exponents_eq_coordExponents (LinearEquiv.refl K (σ → K)) A

theorem isFreeCentral_coord_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) : IsFreeCentral A ↔ IsFreeCoord A := by
  simpa using isFreeCentral_iff_of_equiv (LinearEquiv.refl K (σ → K)) A

/-- Freeness and exponents are invariant under linear equivalence `e : V ≃ₗ[K] W`. -/
theorem isFreeCentral_mapCentral_iff [Module.Finite K W] (e : V ≃ₗ[K] W)
    (A : Finset (ℙ K (Dual K V))) : IsFreeCentral (mapCentral e A) ↔ IsFreeCentral A := by
  let eW := (Module.finBasis K W).equivFun
  rw [isFreeCentral_iff_of_equiv eW, isFreeCentral_iff_of_equiv (e.trans eW), mapCentral_trans]

theorem exponents_mapCentral [Module.Finite K W] (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    exponents (mapCentral e A) = exponents A := by
  let eW := (Module.finBasis K W).equivFun
  rw [exponents_eq_coordExponents eW, ← mapCentral_trans,
    ← exponents_eq_coordExponents (e.trans eW)]

/-- Computing `exponents A` from any homogeneous Saito basis in any coordinate frame `e`. -/
theorem exponents_eq_of_saitoBasis {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : V ≃ₗ[K] (σ → K)) {A : Finset (ℙ K (Dual K V))}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθd : ∀ j, θ j ∈ logDerSubmodule (mapCentral e A) ∧ IsHomogeneousDeriv (θ j) (d j))
    (hdet : Associated (saitoMatrix θ).det (definingPoly (mapCentral e A))) :
    exponents A = Finset.univ.val.map d := by
  rw [exponents_eq_coordExponents e, coordExponents_eq_of_saito hθd hdet]

/-- Cardinality and sum of `exponents A` for a free arrangement `A`. -/
theorem IsFreeCentral.card_exponents {A : Finset (ℙ K (Dual K V))} (hA : IsFreeCentral A) :
    (exponents A).card = finrank K V := by
  let e := (Module.finBasis K V).equivFun
  obtain ⟨_, _, hθd, hdet⟩ := (isFreeCentral_iff_of_equiv e A).mp hA
  rw [exponents_eq_of_saitoBasis e hθd hdet, Multiset.card_map]; simp

theorem IsFreeCentral.sum_exponents {A : Finset (ℙ K (Dual K V))} (hA : IsFreeCentral A) :
    (exponents A).sum = A.card := by
  let e := (Module.finBasis K V).equivFun
  obtain ⟨_, _, hθd, hdet⟩ := (isFreeCentral_iff_of_equiv e A).mp hA
  rw [exponents_eq_of_saitoBasis e hθd hdet]
  simpa [card_mapCentral, Finset.sum_eq_multiset_sum] using
    ((associated_det_saitoMatrix_iff_of_homogeneous (fun j ↦ (hθd j).1)
      (fun j ↦ (hθd j).2)).mp hdet).2

/-- The empty arrangement is free with `finrank K V` exponents equal to `0`. -/
theorem isFreeCentral_empty : IsFreeCentral (∅ : Finset (ℙ K (Dual K V))) := by
  rw [isFreeCentral_iff_of_equiv (Module.finBasis K V).equivFun, mapCentral_empty]
  exact isFreeCoord_empty

theorem exponents_empty :
    exponents (∅ : Finset (ℙ K (Dual K V))) = Multiset.replicate (finrank K V) 0 := by
  rw [exponents_def, mapCentral_empty, coordExponents_empty, Fintype.card_fin]

/-- Every nonempty free central arrangement has `1` among its exponents (via `eulerDeriv`). -/
theorem IsFreeCentral.one_mem_exponents_of_nonempty {A : Finset (ℙ K (Dual K V))}
    (hA : IsFreeCentral A) (hne : A.Nonempty) : 1 ∈ exponents A := by
  let e := (Module.finBasis K V).equivFun; set B := mapCentral e A
  obtain ⟨θ, d, hθd, hdet⟩ := (isFreeCentral_iff_of_equiv e A).mp hA
  rw [exponents_eq_of_saitoBasis e hθd hdet]
  have hE : eulerDeriv K (Fin (finrank K V)) ∈
      Submodule.span (MvPolynomial (Fin (finrank K V)) K) (Set.range θ) := by
    rw [span_eq_logDerSubmodule_of_associated_det (fun j ↦ (hθd j).1) hdet]
    exact eulerDeriv_mem_logDerSubmodule B
  obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun
    (MvPolynomial (Fin (finrank K V)) K)).mp hE
  have hp1 := congrArg (homogComponentDeriv 1) hp
  rw [homogComponentDeriv_of_isHomogeneousDeriv isHomogeneousDeriv_eulerDeriv,
    homogComponentDeriv_sum] at hp1
  obtain ⟨H, hH⟩ := hne
  have hHB : mapDual e H ∈ B := (mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩
  by_contra h1
  have hne1 : ∀ j, d j ≠ 1 := fun j hj ↦ h1 (Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, hj⟩)
  have hzero : eulerDeriv K (Fin (finrank K V)) (linearPoly (mapDual e H).rep) = 0 := by
    rw [← hp1, deriv_sum_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [homogComponentDeriv_smul_of_isHomogeneousDeriv 1 (p j) (hθd j).2]; split_ifs with hd
    · have hd0 : d j = 0 := by have := hne1 j; omega
      have hdeg0 := isHomogeneousDeriv_apply_linearPoly (hd0 ▸ (hθd j).2) (mapDual e H).rep
      have hθ0 : θ j (linearPoly (mapDual e H).rep) = 0 := by
        by_contra hnz; obtain ⟨q, hq⟩ := (mem_logDerSubmodule_iff.mp (hθd j).1) _ hHB
        have hq0 : q ≠ 0 := fun h ↦ hnz (by simp [hq, h])
        have htd := congrArg MvPolynomial.totalDegree hq
        rw [hdeg0.totalDegree hnz, MvPolynomial.totalDegree_mul_of_isDomain
          (mt linearPoly_eq_zero_iff.mp (mapDual e H).rep_ne_zero) hq0,
          totalDegree_linearPoly_of_ne_zero (mapDual e H).rep_ne_zero] at htd; omega
      simp [smul_eq_mul, hθ0]
    · simp
  rw [eulerDeriv_linearPoly] at hzero
  exact (mapDual e H).rep_ne_zero (linearPoly_eq_zero_iff.mp hzero)

end FreeCentral


end HyperplaneArrangement
