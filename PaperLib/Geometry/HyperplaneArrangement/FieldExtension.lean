/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.AdditiveFreeness
public import PaperLib.Geometry.HyperplaneArrangement.Factorization

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Field Extension Ascent and Descent for Free Hyperplane Arrangements

Establishes scalar extension and descent of logarithmic derivation modules along an arbitrary field
extension `K ↪ L`, and applies extension to `L = FractionRing (Polynomial K)` to remove
infinite-field hypotheses from localization freeness and Terao's Factorization Theorem:

- `HyperplaneArrangement.IsFreeCentral.localize_of_arbitrary`: every localization `localize A U` of
  a free central arrangement `A` over an **arbitrary** field `K` (including finite fields) is free.
- `HyperplaneArrangement.IsFreeCentral.charPolyCentral_eq_of_arbitrary`: Terao's Factorization
  Theorem holds over **every** field `K`: if `A` is free, then
  `charPolyCentral A = ∏_{d ∈ exponents A} (X - d)`.
- `HyperplaneArrangement.exponents_essentialize_eq_of_flatOrderIso_of_isFreeCentral`: any two free
  central arrangements (over possibly different arbitrary fields and ambient dimensions) with
  order-isomorphic intersection lattices have identical multisets of essentialized exponents.

## Source correspondence

- Orlik, P., Terao, H. (1992), *Arrangements of Hyperplanes*, Grundlehren der mathematischen
  Wissenschaften, Vol. 300, Springer-Verlag, Theorem 4.37 and Theorem 4.137.

## References

* Torsten Hoge, Gerhard Roehrle, *MAT-Freeness is not combinatorial*, arXiv:2512.04613 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep)

section FieldExtension

open MvPolynomial (C X)

private lemma infinite_fractionRing_polynomial (K : Type*) [Field K] :
    Infinite (FractionRing (Polynomial K)) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.X ^ n))
    fun m n h ↦ ?_
  have hX := IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K)) h
  simpa [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree hX

section PolyProj
variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]

private noncomputable def projPoly (φ : L →ₗ[K] K) (p : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (φ (p.coeff m))

private lemma coeff_projPoly (φ : L →ₗ[K] K) (p : MvPolynomial σ L) (m : σ →₀ ℕ) :
    (projPoly φ p).coeff m = φ (p.coeff m) := by
  classical
  rw [projPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq p.support m]
  by_cases hm : m ∈ p.support
  · simp [hm]
  · simp [hm, MvPolynomial.notMem_support_iff.mp hm]

private lemma projPoly_sum {ι : Type*} (φ : L →ₗ[K] K) (s : Finset ι)
    (f : ι → MvPolynomial σ L) :
    projPoly φ (∑ i ∈ s, f i) = ∑ i ∈ s, projPoly φ (f i) := by
  ext m
  simp [coeff_projPoly, map_sum]

private lemma projPoly_map_mul (φ : L →ₗ[K] K) (f : MvPolynomial σ K) (q : MvPolynomial σ L) :
    projPoly φ (MvPolynomial.map (algebraMap K L) f * q) = f * projPoly φ q := by
  classical
  ext m
  rw [coeff_projPoly, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MvPolynomial.coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul, coeff_projPoly]

private lemma isHomogeneous_projPoly (φ : L →ₗ[K] K) {q : MvPolynomial σ L} {d : ℕ}
    (hq : q.IsHomogeneous d) : (projPoly φ q).IsHomogeneous d := by
  intro m hm
  rw [coeff_projPoly] at hm
  exact hq fun h0 ↦ hm (by rw [h0, map_zero])

private lemma poly_eq_sum_basis_projPoly {ι : Type*} (b : Module.Basis ι K L)
    (p : MvPolynomial σ L) (S : Finset ι)
    (hS : ∀ m ∈ p.support, (b.repr (p.coeff m)).support ⊆ S) :
    p = ∑ μ ∈ S, C (b μ) * MvPolynomial.map (algebraMap K L) (projPoly (b.coord μ) p) := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, coeff_projPoly,
    Module.Basis.coord_apply]
  have hterm : ∀ μ : ι, b μ * algebraMap K L ((b.repr (p.coeff m)) μ) =
      (b.repr (p.coeff m)) μ • b μ := fun μ ↦ by rw [Algebra.smul_def, mul_comm]
  simp_rw [hterm]
  by_cases hm : m ∈ p.support
  · have hsub := Finset.sum_subset (f := fun μ ↦ (b.repr (p.coeff m)) μ • b μ) (hS m hm)
      fun μ _ hμ ↦ by
        rw [Finsupp.notMem_support_iff.mp hμ, zero_smul]
    have hlin : (b.repr (p.coeff m)).sum (fun μ c ↦ c • b μ) = p.coeff m := by
      simpa [Finsupp.linearCombination_apply] using b.linearCombination_repr (p.coeff m)
    exact (hsub.symm.trans hlin).symm
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
    simp

end PolyProj

section BaseChangeCoord
variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L] {σ : Type*} [Fintype σ]

private noncomputable def extDual (α : Dual K (σ → K)) : Dual L (σ → L) where
  toFun w := by classical exact ∑ i : σ, algebraMap K L (α (Pi.single i 1)) * w i
  map_add' w₁ w₂ := by classical simp [mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    classical
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma extDual_apply_single [DecidableEq σ] (α : Dual K (σ → K)) (j : σ) :
    extDual L α (Pi.single j 1) = algebraMap K L (α (Pi.single j 1)) := by
  classical
  have hsingle : ∀ i : σ, (@Pi.single σ (fun _ ↦ L) _ _ j 1 i) = if i = j then 1 else 0 :=
    fun i ↦ by by_cases hij : i = j <;> simp [hij]
  change (∑ i : σ, algebraMap K L _ * (@Pi.single σ (fun _ ↦ L) _ _ j 1 i)) = _
  simp_rw [hsingle, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ, ite_true]
  congr 2
  ext k
  by_cases hkj : k = j <;> simp [hkj]

private lemma linearPoly_extDual (α : Dual K (σ → K)) :
    linearPoly (extDual L α) = MvPolynomial.map (algebraMap K L) (linearPoly α) := by
  classical
  rw [linearPoly_def, linearPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.map_mul, MvPolynomial.map_C, MvPolynomial.map_X, extDual_apply_single]

private lemma extDual_ne_zero {α : Dual K (σ → K)} (hα : α ≠ 0) : extDual L α ≠ 0 := fun h0 ↦ by
  have h1 : MvPolynomial.map (algebraMap K L) (linearPoly α) = 0 := by
    rw [← linearPoly_extDual L α, h0, linearPoly_zero]
  exact hα (linearPoly_eq_zero_iff.mp
    (MvPolynomial.map_injective _ (algebraMap K L).injective (by simpa using h1)))

private noncomputable def extHyperplane : ℙ K (Dual K (σ → K)) ↪ ℙ L (Dual L (σ → L)) where
  toFun H := Projectivization.mk L (extDual L H.rep) (extDual_ne_zero L H.rep_ne_zero)
  inj' H₁ H₂ h := by
    classical
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' L _ _
      (extDual_ne_zero L H₁.rep_ne_zero) (extDual_ne_zero L H₂.rep_ne_zero)).mp h
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, H₂.rep (Pi.single i₀ 1) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply H₂.rep_ne_zero
      apply linearPoly_eq_zero_iff.mp
      rw [linearPoly_def]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    let cK : K := H₁.rep (Pi.single i₀ 1) / H₂.rep (Pi.single i₀ 1)
    have hcL : c = algebraMap K L cK := by
      have h0 := LinearMap.congr_fun hc (Pi.single i₀ 1)
      simp only [LinearMap.smul_apply, smul_eq_mul, extDual_apply_single] at h0
      have hneL : algebraMap K L (H₂.rep (Pi.single i₀ 1)) ≠ 0 :=
        (map_ne_zero (algebraMap K L)).mpr hi₀
      rw [map_div₀, eq_div_iff hneL, h0]
    have hK : cK • H₂.rep = H₁.rep := by
      apply linearPoly_injective
      rw [linearPoly_smul, linearPoly_def, linearPoly_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := LinearMap.congr_fun hc (Pi.single i 1)
      simp only [LinearMap.smul_apply, smul_eq_mul, extDual_apply_single, hcL, ← map_mul] at hi
      rw [← mul_assoc, ← MvPolynomial.C_mul, (algebraMap K L).injective hi]
    simpa [H₁.mk_rep, H₂.mk_rep] using
      (Projectivization.mk_eq_mk_iff' K H₁.rep H₂.rep H₁.rep_ne_zero H₂.rep_ne_zero).mpr ⟨cK, hK⟩

private lemma extHyperplane_apply (H : ℙ K (Dual K (σ → K))) :
    extHyperplane L H =
      Projectivization.mk L (extDual L H.rep) (extDual_ne_zero L H.rep_ne_zero) := rfl

private lemma associated_linearPoly_extHyperplane (H : ℙ K (Dual K (σ → K))) :
    Associated (linearPoly (extHyperplane L H).rep)
      (MvPolynomial.map (algebraMap K L) (linearPoly H.rep)) := by
  rw [← linearPoly_extDual L H.rep,
    associated_linearPoly_iff (extHyperplane L H).rep_ne_zero (extDual_ne_zero L H.rep_ne_zero)]
  exact (extHyperplane L H).mk_rep

private noncomputable def baseChangeCoord
    (A : Finset (ℙ K (Dual K (σ → K)))) : Finset (ℙ L (Dual L (σ → L))) :=
  A.map (extHyperplane L)

private lemma card_baseChangeCoord (A : Finset (ℙ K (Dual K (σ → K)))) :
    (baseChangeCoord L A).card = A.card := Finset.card_map _

private lemma associated_definingPoly_baseChangeCoord (A : Finset (ℙ K (Dual K (σ → K)))) :
    Associated (definingPoly (baseChangeCoord L A))
      (MvPolynomial.map (algebraMap K L) (definingPoly A)) := by
  rw [definingPoly_def, definingPoly_def, baseChangeCoord, Finset.prod_map, map_prod]
  exact associated_finset_prod A fun H _ ↦ associated_linearPoly_extHyperplane L H

variable {L}

private noncomputable def projDeriv (φ : L →ₗ[K] K)
    (η : Derivation L (MvPolynomial σ L) (MvPolynomial σ L)) :
    Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
  coordDeriv fun i : σ ↦ projPoly φ (η (X i))

private lemma projDeriv_mem_logDerSubmodule (φ : L →ₗ[K] K)
    {A : Finset (ℙ K (Dual K (σ → K)))}
    {η : Derivation L (MvPolynomial σ L) (MvPolynomial σ L)}
    (hη : η ∈ logDerSubmodule (baseChangeCoord L A)) :
    projDeriv φ η ∈ logDerSubmodule A := by
  classical
  refine mem_logDerSubmodule_iff.mpr fun H hH ↦ ?_
  have hHL : extHyperplane L H ∈ baseChangeCoord L A := Finset.mem_map_of_mem _ hH
  obtain ⟨q, hq⟩ : MvPolynomial.map (algebraMap K L) (linearPoly H.rep) ∣
      η (MvPolynomial.map (algebraMap K L) (linearPoly H.rep)) := by
    rw [← linearPoly_extDual L H.rep]
    exact (dvd_deriv_linearPoly_iff_of_mk_eq (extDual_ne_zero L H.rep_ne_zero)
      (extHyperplane_apply L H).symm η).mpr ((mem_logDerSubmodule_iff.mp hη) _ hHL)
  have happly : projDeriv φ η (linearPoly H.rep) =
      projPoly φ (η (MvPolynomial.map (algebraMap K L) (linearPoly H.rep))) := by
    rw [projDeriv, coordDeriv_linearPoly, linearPoly_def, map_sum, map_sum, projPoly_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.map_mul, MvPolynomial.map_C, MvPolynomial.map_X, Derivation.leibniz,
      MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul,
      ← MvPolynomial.map_C (algebraMap K L), projPoly_map_mul]
  rw [happly, hq, projPoly_map_mul]
  exact dvd_mul_right _ _

private lemma isHomogeneousDeriv_projDeriv (φ : L →ₗ[K] K)
    {η : Derivation L (MvPolynomial σ L) (MvPolynomial σ L)} {d : ℕ}
    (hη : IsHomogeneousDeriv η d) : IsHomogeneousDeriv (projDeriv φ η) d :=
  isHomogeneousDeriv_iff.mpr fun i ↦ by
    rw [projDeriv, coordDeriv_X]
    exact isHomogeneous_projPoly φ (isHomogeneousDeriv_iff.mp hη i)

variable (L)

private noncomputable def extDeriv (θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    Derivation L (MvPolynomial σ L) (MvPolynomial σ L) :=
  coordDeriv fun i : σ ↦ MvPolynomial.map (algebraMap K L) (θ (X i))

private lemma extDeriv_mem_logDerSubmodule {A : Finset (ℙ K (Dual K (σ → K)))}
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} (hθ : θ ∈ logDerSubmodule A) :
    extDeriv L θ ∈ logDerSubmodule (baseChangeCoord L A) := by
  classical
  refine mem_logDerSubmodule_iff.mpr fun H' hH' ↦ ?_
  obtain ⟨H, hHA, rfl⟩ := Finset.mem_map.mp hH'
  rw [← dvd_deriv_linearPoly_iff_of_mk_eq (extDual_ne_zero L H.rep_ne_zero)
    (extHyperplane_apply L H).symm, linearPoly_extDual]
  have happly : extDeriv L θ (MvPolynomial.map (algebraMap K L) (linearPoly H.rep)) =
      MvPolynomial.map (algebraMap K L) (θ (linearPoly H.rep)) := by
    conv_rhs => rw [deriv_apply_linearPoly, map_sum]
    conv_lhs => rw [extDeriv, linearPoly_def, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.map_mul, MvPolynomial.map_C, MvPolynomial.map_X, Derivation.leibniz,
      MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul, coordDeriv_X,
      _root_.map_mul, MvPolynomial.map_C]
  rw [happly]
  exact map_dvd (MvPolynomial.map (algebraMap K L)) ((mem_logDerSubmodule_iff.mp hθ) H hHA)

private lemma isHomogeneousDeriv_extDeriv
    {θ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : ℕ}
    (hθ : IsHomogeneousDeriv θ d) : IsHomogeneousDeriv (extDeriv L θ) d :=
  isHomogeneousDeriv_iff.mpr fun i ↦ by
    rw [extDeriv, coordDeriv_X]
    intro m hm
    rw [MvPolynomial.coeff_map] at hm
    exact isHomogeneousDeriv_iff.mp hθ i fun h0 ↦ hm (by rw [h0, map_zero])

private lemma isFreeCoord_baseChangeCoord_of_isFreeCoord [DecidableEq σ]
    {A : Finset (ℙ K (Dual K (σ → K)))} (hA : IsFreeCoord A) :
    IsFreeCoord (baseChangeCoord L A) ∧
      coordExponents (baseChangeCoord L A) = coordExponents A := by
  obtain ⟨θ, d, hθd, hdet⟩ := (isFreeCoord_def A).mp hA
  let θL : σ → Derivation L (MvPolynomial σ L) (MvPolynomial σ L) := fun j ↦ extDeriv L (θ j)
  have hθLd : ∀ j, θL j ∈ logDerSubmodule (baseChangeCoord L A) ∧ IsHomogeneousDeriv (θL j) (d j) :=
    fun j ↦ ⟨extDeriv_mem_logDerSubmodule L (hθd j).1, isHomogeneousDeriv_extDeriv L (hθd j).2⟩
  have hmat : saitoMatrix θL = (saitoMatrix θ).map (MvPolynomial.map (algebraMap K L)) :=
    Matrix.ext fun i j ↦ by simp [θL, extDeriv, saitoMatrix_apply]
  have hdetL : Associated (saitoMatrix θL).det (definingPoly (baseChangeCoord L A)) := by
    rw [hmat, ringHom_map_det_eq]
    exact (hdet.map (MvPolynomial.map (algebraMap K L)).toMonoidHom).trans
      (associated_definingPoly_baseChangeCoord L A).symm
  refine ⟨(isFreeCoord_def _).mpr ⟨θL, d, hθLd, hdetL⟩, ?_⟩
  rw [coordExponents_eq_of_saito hθLd hdetL, coordExponents_eq_of_saito hθd hdet]

private lemma isFreeCoord_of_baseChangeCoord [DecidableEq σ]
    {A : Finset (ℙ K (Dual K (σ → K)))} (hL : IsFreeCoord (baseChangeCoord L A)) :
    IsFreeCoord A := by
  classical
  obtain ⟨η, d, hηd, hdetL⟩ := (isFreeCoord_def _).mp hL
  obtain ⟨hdet_ne, hsum⟩ :=
    (associated_det_saitoMatrix_iff_of_homogeneous (fun j ↦ (hηd j).1) (fun j ↦ (hηd j).2)).mp hdetL
  rw [card_baseChangeCoord] at hsum
  let b := Module.Basis.ofVectorSpace K L
  let φ (μ : Module.Basis.ofVectorSpaceIndex K L) : L →ₗ[K] K := b.coord μ
  let S : Finset (Module.Basis.ofVectorSpaceIndex K L) :=
    (Finset.univ : Finset (σ × σ)).biUnion fun p ↦
      (η p.2 (X p.1)).support.biUnion fun m ↦ (b.repr ((η p.2 (X p.1)).coeff m)).support
  have hexp : ∀ i j : σ, η j (X i) =
      ∑ μ ∈ S, C (b μ) * MvPolynomial.map (algebraMap K L) (projDeriv (φ μ) (η j) (X i)) := by
    intro i j
    have hpoly := poly_eq_sum_basis_projPoly b (η j (X i)) S fun m hm μ hμ ↦
      Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, hm, hμ⟩⟩
    simpa [projDeriv] using hpoly
  have hcol_step : ∀ (U : Finset σ) (f : σ → Module.Basis.ofVectorSpaceIndex K L),
      (Matrix.of fun i j : σ ↦ if j ∈ U then η j (X i)
        else MvPolynomial.map (algebraMap K L) (projDeriv (φ (f j)) (η j) (X i))).det ≠ 0 →
      ∃ g : σ → Module.Basis.ofVectorSpaceIndex K L,
        (saitoMatrix fun j ↦ projDeriv (φ (g j)) (η j)).det ≠ 0 := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro f hne
      refine ⟨f, fun h0 ↦ hne ?_⟩
      have hmat : (Matrix.of fun i j : σ ↦ if j ∈ (∅ : Finset σ) then η j (X i)
          else MvPolynomial.map (algebraMap K L) (projDeriv (φ (f j)) (η j) (X i))) =
          (saitoMatrix fun j ↦ projDeriv (φ (f j)) (η j)).map (MvPolynomial.map (algebraMap K L)) :=
        Matrix.ext fun i j ↦ by simp [saitoMatrix_apply]
      rw [hmat, ringHom_map_det_eq, h0, map_zero]
    | @insert j₀ U hj₀ ih =>
      intro f hne
      let M₀ : Matrix σ σ (MvPolynomial σ L) := Matrix.of fun i j ↦
        if j ∈ insert j₀ U then η j (X i)
        else MvPolynomial.map (algebraMap K L) (projDeriv (φ (f j)) (η j) (X i))
      have hdet_col_finset :
          ∀ (T : Finset (Module.Basis.ofVectorSpaceIndex K L))
            (ccol : Module.Basis.ofVectorSpaceIndex K L → σ → MvPolynomial σ L),
            (M₀.updateCol j₀ (∑ μ ∈ T, ccol μ)).det =
              ∑ μ ∈ T, (M₀.updateCol j₀ (ccol μ)).det := by
        intro T ccol
        induction T using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty, Finset.sum_empty]
          exact Matrix.det_eq_zero_of_column_eq_zero j₀ fun i ↦ by simp
        | @insert μ₁ T hμ₁ ihT =>
          rw [Finset.sum_insert hμ₁, Finset.sum_insert hμ₁,
            Matrix.det_updateCol_add M₀ j₀ (ccol μ₁) (∑ μ ∈ T, ccol μ), ihT]
      let colS (μ : Module.Basis.ofVectorSpaceIndex K L) (i : σ) : MvPolynomial σ L :=
        C (b μ) * MvPolynomial.map (algebraMap K L) (projDeriv (φ μ) (η j₀) (X i))
      have hM₀_col : M₀ = M₀.updateCol j₀ (∑ μ ∈ S, colS μ) := by
        ext i j
        by_cases hj : j = j₀
        · subst hj
          simp [M₀, colS, Finset.sum_apply, hexp i j]
        · simp [M₀, hj]
      have hdet_sum : M₀.det = ∑ μ ∈ S, (M₀.updateCol j₀ (colS μ)).det := by
        conv_lhs => rw [hM₀_col]
        exact hdet_col_finset S colS
      obtain ⟨μ₀, _, hμ₀_raw⟩ : ∃ μ₀ ∈ S, (M₀.updateCol j₀ (colS μ₀)).det ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (hdet_sum.trans (Finset.sum_eq_zero hall))
      have hμ₀_ne : (M₀.updateCol j₀ fun i ↦
          MvPolynomial.map (algebraMap K L) (projDeriv (φ μ₀) (η j₀) (X i))).det ≠ 0 := by
        intro h0
        apply hμ₀_raw
        have hsmul_col : colS μ₀ = (C (b μ₀) : MvPolynomial σ L) • fun i : σ ↦
            MvPolynomial.map (algebraMap K L) (projDeriv (φ μ₀) (η j₀) (X i)) := rfl
        rw [hsmul_col, Matrix.det_updateCol_smul, h0, mul_zero]
      refine ih (Function.update f j₀ μ₀) ?_
      have heqM : (Matrix.of fun i j : σ ↦ if j ∈ U then η j (X i)
          else MvPolynomial.map (algebraMap K L)
            (projDeriv (φ (Function.update f j₀ μ₀ j)) (η j) (X i))) =
          M₀.updateCol j₀ fun i ↦
            MvPolynomial.map (algebraMap K L) (projDeriv (φ μ₀) (η j₀) (X i)) := by
        ext i j
        by_cases hj : j = j₀
        · subst hj
          simp [hj₀]
        · simp [M₀, hj]
      rwa [heqM]
  have hnonempty : Nonempty (Module.Basis.ofVectorSpaceIndex K L) := by
    by_contra hem
    rw [not_nonempty_iff] at hem
    have hr0 : b.repr (1 : L) = 0 := Finsupp.ext fun μ ↦ hem.elim μ
    exact one_ne_zero (b.repr.injective (hr0.trans (map_zero b.repr).symm))
  obtain ⟨g, hg_ne⟩ := hcol_step Finset.univ (fun _ ↦ Classical.arbitrary _) (by
    convert hdet_ne using 2
    ext i j
    simp [saitoMatrix_apply])
  let θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
    fun j ↦ projDeriv (φ (g j)) (η j)
  have hθ_mem : ∀ j, θ j ∈ logDerSubmodule A :=
    fun j ↦ projDeriv_mem_logDerSubmodule (φ (g j)) (hηd j).1
  have hθ_hom : ∀ j, IsHomogeneousDeriv (θ j) (d j) :=
    fun j ↦ isHomogeneousDeriv_projDeriv (φ (g j)) (hηd j).2
  exact (isFreeCoord_def A).mpr ⟨θ, d, fun j ↦ ⟨hθ_mem j, hθ_hom j⟩,
    (associated_det_saitoMatrix_iff_of_homogeneous hθ_mem hθ_hom).mpr ⟨hg_ne, hsum⟩⟩

private lemma center_baseChangeCoord_le_iff (S : Finset (ℙ K (Dual K (σ → K))))
    (H : ℙ K (Dual K (σ → K))) :
    center (baseChangeCoord L S) ≤ hyperplane (extHyperplane L H) ↔ center S ≤ hyperplane H := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  have hhyp_ext : ∀ J : ℙ K (Dual K (σ → K)),
      hyperplane (extHyperplane L J) = LinearMap.ker (extDual L J.rep) :=
    fun J ↦ by
      rw [extHyperplane_apply]
      exact hyperplane_mk (extDual_ne_zero L J.rep_ne_zero)
  have hmem_ext : ∀ (J : ℙ K (Dual K (σ → K))) (w : σ → L),
      w ∈ hyperplane (extHyperplane L J) ↔
        ∀ μ : Module.Basis.ofVectorSpaceIndex K L,
          (fun i : σ ↦ b.repr (w i) μ) ∈ hyperplane J := by
    intro J w
    rw [hhyp_ext J, LinearMap.mem_ker]
    have hrepr : ∀ μ, b.repr (extDual L J.rep w) μ = J.rep (fun i ↦ b.repr (w i) μ) := fun μ ↦ by
      let φμ : L →ₗ[K] K := b.coord μ
      change φμ (∑ i : σ, algebraMap K L (J.rep (Pi.single i 1)) * w i) = _
      have hsmul : ∀ i : σ, algebraMap K L (J.rep (Pi.single i 1)) * w i =
          (J.rep (Pi.single i 1)) • w i := fun i ↦ (Algebra.smul_def _ _).symm
      simp_rw [hsmul, map_sum, map_smul]
      rw [← eval_linearPoly, linearPoly_def, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [φμ, Module.Basis.coord_apply, smul_eq_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X]
    refine ⟨fun hw μ ↦ mem_hyperplane_iff_rep.mpr (by rw [← hrepr μ, hw, map_zero]; rfl),
      fun hall ↦ b.repr.injective (Finsupp.ext fun μ ↦ ?_)⟩
    rw [map_zero, zero_apply, hrepr μ, mem_hyperplane_iff_rep.mp (hall μ)]
  refine ⟨fun hleL v hv ↦ ?_, fun hle w hw ↦ ?_⟩
  · let w : σ → L := fun i ↦ algebraMap K L (v i)
    have hw_eval : ∀ J : ℙ K (Dual K (σ → K)), extDual L J.rep w = algebraMap K L (J.rep v) := by
      intro J
      change (∑ i : σ, algebraMap K L (J.rep (Pi.single i 1)) * algebraMap K L (v i)) = _
      rw [← eval_linearPoly v J.rep, linearPoly_def, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hw_cent : w ∈ center (baseChangeCoord L S) := mem_center_iff.mpr fun J' hJ' ↦ by
      obtain ⟨J, hJS, rfl⟩ := Finset.mem_map.mp hJ'
      rw [hhyp_ext J, LinearMap.mem_ker, hw_eval J,
        mem_hyperplane_iff_rep.mp (mem_center_iff.mp hv J hJS), map_zero]
    have hwH := hleL hw_cent
    rw [hhyp_ext H, LinearMap.mem_ker, hw_eval H] at hwH
    exact mem_hyperplane_iff_rep.mpr ((algebraMap K L).injective (by simpa using hwH))
  · rw [hmem_ext H w]
    intro μ
    refine hle (mem_center_iff.mpr fun J hJS ↦ ?_)
    exact (hmem_ext J w).mp (mem_center_iff.mp hw _ (Finset.mem_map_of_mem _ hJS)) μ

private lemma localize_baseChangeCoord_center (A S : Finset (ℙ K (Dual K (σ → K)))) :
    localize (baseChangeCoord L A) (center (baseChangeCoord L S)) =
      baseChangeCoord L (localize A (center S)) := by
  ext H'
  simp only [mem_localize_iff, baseChangeCoord, Finset.mem_map]
  constructor
  · rintro ⟨⟨H, hHA, rfl⟩, hle⟩
    exact ⟨H, ⟨hHA, (center_baseChangeCoord_le_iff L S H).mp hle⟩, rfl⟩
  · rintro ⟨H, ⟨hHA, hle⟩, rfl⟩
    exact ⟨⟨H, hHA, rfl⟩, (center_baseChangeCoord_le_iff L S H).mpr hle⟩

private noncomputable def flatOrderIsoBaseChange (A : Finset (ℙ K (Dual K (σ → K)))) :
    Flat A ≃o Flat (baseChangeCoord L A) := by
  classical
  have hle_iff : ∀ S₁ S₂ : Finset (ℙ K (Dual K (σ → K))),
      center (baseChangeCoord L S₁) ≤ center (baseChangeCoord L S₂) ↔ center S₁ ≤ center S₂ := by
    intro S₁ S₂
    constructor
    · intro h v hv
      refine mem_center_iff.mpr fun H hH ↦ ?_
      have h1 : center (baseChangeCoord L S₁) ≤ hyperplane (extHyperplane L H) :=
        h.trans (center_le_hyperplane (Finset.mem_map_of_mem _ hH))
      exact (center_baseChangeCoord_le_iff L S₁ H).mp h1 hv
    · intro h w hw
      refine mem_center_iff.mpr fun H' hH' ↦ ?_
      obtain ⟨H, hH, rfl⟩ := Finset.mem_map.mp hH'
      exact (center_baseChangeCoord_le_iff L S₁ H).mpr (h.trans (center_le_hyperplane hH)) hw
  have hmono : ∀ {S T : Finset (ℙ K (Dual K (σ → K)))}, S ⊆ T →
      baseChangeCoord L S ⊆ baseChangeCoord L T :=
    fun h ↦ Finset.map_subset_map.mpr h
  let toF (X : Flat A) : Flat (baseChangeCoord L A) :=
    Flat.ofSubspace (center (baseChangeCoord L (localize A X.subspace)))
      (mem_flatFinset_iff.mpr ⟨baseChangeCoord L (localize A X.subspace),
        hmono (localize_subset A X.subspace), rfl⟩)
  let invF (Y : Flat (baseChangeCoord L A)) : Flat A :=
    let SY := A.filter fun H ↦ extHyperplane L H ∈ localize (baseChangeCoord L A) Y.subspace
    Flat.ofSubspace (center SY) (mem_flatFinset_iff.mpr ⟨SY, Finset.filter_subset _ A, rfl⟩)
  have hSY_map : ∀ Y : Flat (baseChangeCoord L A),
      baseChangeCoord L
        (A.filter fun H ↦ extHyperplane L H ∈ localize (baseChangeCoord L A) Y.subspace) =
        localize (baseChangeCoord L A) Y.subspace := fun Y ↦ by
    ext H'
    simp only [baseChangeCoord, Finset.mem_map, Finset.mem_filter, mem_localize_iff]
    constructor
    · rintro ⟨H, ⟨hHA, _, hle⟩, rfl⟩
      exact ⟨⟨H, hHA, rfl⟩, hle⟩
    · rintro ⟨⟨H, hHA, rfl⟩, hle⟩
      exact ⟨H, ⟨hHA, ⟨H, hHA, rfl⟩, hle⟩, rfl⟩
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun X ↦ Flat.ext <| by
        dsimp only [toF, invF]
        rw [Flat.subspace_ofSubspace, Flat.subspace_ofSubspace]
        have heq : (A.filter fun H ↦ extHyperplane L H ∈
            localize (baseChangeCoord L A) (center (baseChangeCoord L (localize A X.subspace)))) =
            localize A X.subspace := by
          ext H
          rw [Finset.mem_filter, localize_baseChangeCoord_center, baseChangeCoord,
            Finset.mem_map' (extHyperplane L)]
          simp only [mem_localize_iff, center_localize_flat]
          tauto
        rw [heq, center_localize_flat]
      right_inv := fun Y ↦ Flat.ext <| by
        dsimp only [toF, invF]
        rw [Flat.subspace_ofSubspace, Flat.subspace_ofSubspace]
        set SY := A.filter fun H ↦ extHyperplane L H ∈ localize (baseChangeCoord L A) Y.subspace
        have hloc : baseChangeCoord L (localize A (center SY)) =
            localize (baseChangeCoord L A) Y.subspace := by
          rw [← localize_baseChangeCoord_center, hSY_map Y]
          ext H'
          simp only [mem_localize_iff, center_localize_flat]
        rw [hloc, center_localize_flat]
      map_rel_iff' := fun {X₁ X₂} ↦ by
        rw [Flat.le_iff, Equiv.coe_fn_mk]
        dsimp only [toF]
        rw [Flat.subspace_ofSubspace, Flat.subspace_ofSubspace, hle_iff,
          center_localize_flat, center_localize_flat, ← Flat.le_iff] }

end BaseChangeCoord

/-- **Localization preserves freeness over arbitrary fields**: if `A` is a free central hyperplane
arrangement in a finite-dimensional vector space `V` over an **arbitrary** field `K` (including
finite fields), then `localize A U` is free for every subspace `U ≤ V`. -/
theorem IsFreeCentral.localize_of_arbitrary {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {A : Finset (ℙ K (Dual K V))} (hA : IsFreeCentral A) (U : Submodule K V) :
    IsFreeCentral (HyperplaneArrangement.localize A U) := by
  classical
  set AU := HyperplaneArrangement.localize A U
  have hloc_cent : AU = HyperplaneArrangement.localize A (center AU) := by
    ext H
    simp only [AU, mem_localize_iff]
    refine ⟨fun ⟨hHA, hUH⟩ ↦ ⟨hHA, center_le_hyperplane (mem_localize_iff.mpr ⟨hHA, hUH⟩)⟩,
      fun ⟨hHA, hle⟩ ↦ ⟨hHA, fun u hu ↦ hle (mem_center_iff.mpr fun J hJ ↦
        (mem_localize_iff.mp hJ).2 hu)⟩⟩
  rw [hloc_cent]
  let e := (Module.finBasis K V).equivFun
  let A₀ := mapCentral e A
  let S₀ := mapCentral e AU
  have hmap_loc :
      mapCentral e (HyperplaneArrangement.localize A (center AU)) =
        HyperplaneArrangement.localize A₀ (center S₀) := by
    ext H'
    simp only [A₀, S₀, mem_mapCentral_iff_exists, mem_localize_iff, center_mapCentral]
    constructor
    · rintro ⟨H, ⟨hHA, hle⟩, rfl⟩
      refine ⟨⟨H, hHA, rfl⟩, ?_⟩
      rw [hyperplane_mapDual]
      exact Submodule.map_mono hle
    · rintro ⟨⟨H, hHA, rfl⟩, hle⟩
      refine ⟨H, ⟨hHA, fun v hv ↦ ?_⟩, rfl⟩
      have hev : e v ∈ hyperplane (mapDual e H) := hle ⟨v, hv, rfl⟩
      simpa [hyperplane_mapDual] using hev
  rw [isFreeCentral_iff_of_equiv e, hmap_loc]
  let L := FractionRing (Polynomial K)
  have : Infinite L := infinite_fractionRing_polynomial K
  have hAL : IsFreeCoord (baseChangeCoord L A₀) :=
    (isFreeCoord_baseChangeCoord_of_isFreeCoord L ((isFreeCentral_iff_of_equiv e A).mp hA)).1
  have hlocL : IsFreeCoord
      (HyperplaneArrangement.localize (baseChangeCoord L A₀) (center (baseChangeCoord L S₀))) :=
    hAL.localize (center (baseChangeCoord L S₀))
  rw [localize_baseChangeCoord_center] at hlocL
  exact isFreeCoord_of_baseChangeCoord L hlocL

/-- **Terao's Factorization Theorem over arbitrary fields**: if `A` is a free central hyperplane
arrangement in a finite-dimensional vector space `V` over an **arbitrary** field `K` (including
finite fields), then its characteristic polynomial factors over `ℤ` as
`∏_{d ∈ exponents A} (X - d)`. -/
theorem IsFreeCentral.charPolyCentral_eq_of_arbitrary {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {A : Finset (ℙ K (Dual K V))} (hA : IsFreeCentral A) :
    charPolyCentral A =
      ((exponents A).map fun d : ℕ ↦ Polynomial.X - Polynomial.C (d : ℤ)).prod := by
  let e := (Module.finBasis K V).equivFun
  let A₀ := mapCentral e A
  let L := FractionRing (Polynomial K)
  have : Infinite L := infinite_fractionRing_polynomial K
  obtain ⟨hAL, hexpL⟩ :=
    isFreeCoord_baseChangeCoord_of_isFreeCoord L ((isFreeCentral_iff_of_equiv e A).mp hA)
  have hch1 : charPolyCentral A = charPolyCentral A₀ :=
    flatOrderIso_charPolyCentral_eq_of_finrank_eq (flatOrderIsoMapCentral e A) (by simp)
  have hch2 : charPolyCentral A₀ = charPolyCentral (baseChangeCoord L A₀) :=
    flatOrderIso_charPolyCentral_eq_of_finrank_eq (flatOrderIsoBaseChange L A₀) (by simp)
  rw [hch1, hch2, hAL.charPolyCentral_eq, hexpL, ← exponents_eq_coordExponents e A]

/-- Any two free central hyperplane arrangements (over possibly different arbitrary fields and
ambient dimensions) with order-isomorphic intersection lattices have identical multisets of
essentialized exponents. -/
theorem exponents_essentialize_eq_of_flatOrderIso_of_isFreeCentral
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (φ : Flat A ≃o Flat B) (hA : IsFreeCentral A) (hB : IsFreeCentral B) :
    exponents (essentialize A) = exponents (essentialize B) := by
  have hAe : IsFreeCentral (essentialize A) := (isFreeCentral_essentialize_iff A).mpr hA
  have hBe : IsFreeCentral (essentialize B) := (isFreeCentral_essentialize_iff B).mpr hB
  have hch := flatOrderIso_charPolyCentral_essentialize_eq φ
  rw [hAe.charPolyCentral_eq_of_arbitrary, hBe.charPolyCentral_eq_of_arbitrary] at hch
  have hroots : ∀ M : Multiset ℕ,
      ((M.map fun d : ℕ ↦ Polynomial.X - Polynomial.C (d : ℤ)).prod).roots =
        M.map (Nat.cast : ℕ → ℤ) := fun M ↦ by
    have hm : (M.map fun d : ℕ ↦ Polynomial.X - Polynomial.C (d : ℤ)) =
        (M.map (Nat.cast : ℕ → ℤ)).map fun a : ℤ ↦ Polynomial.X - Polynomial.C a := by
      rw [Multiset.map_map]
      rfl
    rw [hm, Polynomial.roots_multiset_prod_X_sub_C]
  have hmap_eq : (exponents (essentialize A)).map (Nat.cast : ℕ → ℤ) =
      (exponents (essentialize B)).map (Nat.cast : ℕ → ℤ) := by
    rw [← hroots, ← hroots, hch]
  exact Multiset.map_injective Nat.cast_injective hmap_eq

end FieldExtension

end HyperplaneArrangement
