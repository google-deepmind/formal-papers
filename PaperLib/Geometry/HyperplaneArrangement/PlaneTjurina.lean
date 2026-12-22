/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldBMY
public import PaperLib.Geometry.HyperplaneArrangement.CharacteristicPolynomial
public import PaperLib.Geometry.HyperplaneArrangement.Factorization
public import PaperLib.Geometry.HyperplaneArrangement.Freeness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane Line Arrangements: Central Bridge, Characteristic Polynomial, Tjurina & Chern Numbers

Canonical bridge from projective plane line arrangements `𝒜 : Finset (Subspace K (Fin 3 → K))` in
`ℙ K (Fin 3 → K)` to central hyperplane arrangements `centralOfLineArrangement 𝒜` in `K³` over an
arbitrary field `K`, together with the intersection-lattice Möbius evaluation, characteristic
polynomial coefficients, total Tjurina / Milnor number `totalTjurinaNumber 𝒜`, Terao's
factorization identity for free line arrangements, and the exact weight-`1` log-surface Chern
number formulas for `blownUpC1Sq 𝒜 1` and `orbifoldEulerNumber 𝒜 1`.

All results are proved under standard Lean axioms.

## Main declarations

* **Projective-to-central bridge**: `Projectivization.dualPointOfLine`,
  `Projectivization.hyperplane_dualPointOfLine`, `Projectivization.centralOfLineArrangement`,
  `Projectivization.mem_centralOfLineArrangement_iff`,
  `Projectivization.card_centralOfLineArrangement`, `Projectivization.IsFreeLineArrangement`,
  `Projectivization.isProjectiveLineArrangement_baseChangeArrangement`,
  `Projectivization.card_baseChangeArrangement`,
  `Projectivization.isFreeLineArrangement_baseChangeArrangement`,
  `Projectivization.exponents_centralOfLineArrangement_baseChangeArrangement`.
* **Intersection lattice & characteristic polynomial**:
  `Projectivization.mobius_bot_centralOfLineArrangement_eq_of_finrank_one`,
  `Projectivization.coeff_two_charPolyCentral_centralOfLineArrangement`,
  `Projectivization.coeff_one_charPolyCentral_centralOfLineArrangement`,
  `Projectivization.charPolyCentral_centralOfLineArrangement_baseChangeArrangement`.
* **Total Tjurina number & Terao identity**: `Projectivization.totalTjurinaNumber`,
  `Projectivization.totalTjurinaNumber_eq_sum_concurrencyCount`,
  `Projectivization.totalTjurinaNumber_baseChangeArrangement`,
  `Projectivization.card_mul_pred_eq_totalTjurinaNumber_add_sum`,
  `Projectivization.totalTjurinaNumber_eq_of_exponents`,
  `Projectivization.totalTjurinaNumber_eq_of_exponents_nat`,
  `Projectivization.exists_exponent_totalTjurinaNumber_eq_of_isFreeLineArrangement`.
* **Weight-`1` log-surface Chern numbers**: `Projectivization.blownUpC1Sq_one_eq`,
  `Projectivization.orbifoldEulerNumber_one_eq`,
  `Projectivization.orbifoldEulerNumber_one_eq_sub_totalTjurinaNumber`.
* **Positive and negative witnesses**: `Projectivization.exists_free_triangle_planeTjurina_witness`,
  `Projectivization.exists_nonfree_quadrangle_planeTjurina_witness`.

## References

* Marek Janasz, Izabela Leśniak, *On free line arrangements with double, triple and quadruple
  points*, arXiv:2504.05872 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization
open Module (Dual finrank)
open HyperplaneArrangement

namespace Projectivization

open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  hyperplane_eq_iff finrank_quotient_hyperplane)

/-! ### Part 1: Canonical bridge from projective plane lines to central hyperplanes in `K³` -/

section Bridge

variable {K L : Type*} [Field K] [Field L]

private def dotDual (u : Fin 3 → K) : Dual K (Fin 3 → K) :=
  { toFun := (· ⬝ᵥ u), map_add' := fun v w ↦ add_dotProduct v w u,
    map_smul' := fun _ _ ↦ by simp [smul_dotProduct] }

private lemma dotDual_ne_zero {u : Fin 3 → K} (hu : u ≠ 0) : dotDual u ≠ 0 := fun h ↦ by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have h0 := LinearMap.congr_fun h (Pi.single i (1 : K))
  exact hi ((show Pi.single i (1 : K) ⬝ᵥ u = u i by simp [dotProduct, Pi.single_apply]) ▸ h0)

private lemma ker_dotDual_eq_submodule_dualLine {u : Fin 3 → K} (hu : u ≠ 0) :
    LinearMap.ker (dotDual u) = (dualLine (mk K u hu)).submodule := by
  ext v; by_cases hv : v = 0
  · subst hv; simp
  · rw [LinearMap.mem_ker, Subspace.mem_submodule_iff _ hv, mem_dualLine_iff, orthogonal_mk hv hu]
    rfl

private lemma exists_hyperplane_eq_submodule {M : Subspace K (Fin 3 → K)}
    (hM : finrank K M.submodule = 2) :
    ∃ H : ℙ K (Dual K (Fin 3 → K)), hyperplane H = M.submodule := by
  obtain ⟨a, rfl⟩ := exists_dualLine_eq_of_finrank_two hM
  exact ⟨mk K (dotDual a.rep) (dotDual_ne_zero a.rep_ne_zero), by
    rw [hyperplane_mk, ker_dotDual_eq_submodule_dualLine a.rep_ne_zero, a.mk_rep]⟩

/-- Canonical dual projective point `H ∈ ℙ K (Dual K (Fin 3 → K))` associated to a projective line
`M`, satisfying `H.hyperplane = M.submodule` whenever `finrank K M.submodule = 2`. -/
noncomputable def dualPointOfLine (M : Subspace K (Fin 3 → K)) : ℙ K (Dual K (Fin 3 → K)) := by
  classical
  exact if h : finrank K M.submodule = 2 then (exists_hyperplane_eq_submodule h).choose
    else mk K (dotDual ![1, 0, 0]) (dotDual_ne_zero (by intro h0; simpa using congr_fun h0 0))

/-- For any projective line `M` (`finrank K M.submodule = 2`), `(dualPointOfLine M).hyperplane`
coincides with `M.submodule`. -/
@[simp, grind =]
theorem hyperplane_dualPointOfLine {M : Subspace K (Fin 3 → K)} (hM : finrank K M.submodule = 2) :
    hyperplane (dualPointOfLine M) = M.submodule := by
  classical
  simp only [dualPointOfLine, hM, ↓reduceDIte]
  exact (exists_hyperplane_eq_submodule hM).choose_spec

/-- On a dual line `dualLine a`, `dualPointOfLine` has hyperplane `(dualLine a).submodule`. -/
theorem hyperplane_dualPointOfLine_dualLine (a : ℙ K (Fin 3 → K)) :
    hyperplane (dualPointOfLine (dualLine a)) = (dualLine a).submodule :=
  hyperplane_dualPointOfLine (finrank_submodule_dualLine a)

private lemma dualPointOfLine_dualLine_eq_mk (a : ℙ K (Fin 3 → K)) :
    dualPointOfLine (dualLine a) = mk K (dotDual a.rep) (dotDual_ne_zero a.rep_ne_zero) :=
  hyperplane_injective <| by
    rw [hyperplane_dualPointOfLine_dualLine, hyperplane_mk,
      ker_dotDual_eq_submodule_dualLine a.rep_ne_zero, a.mk_rep]

/-- `dualPointOfLine` is injective on any projective line arrangement `𝒜`. -/
theorem dualPointOfLine_injOn {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) : Set.InjOn (dualPointOfLine (K := K)) 𝒜 := by
  intro M₁ hM₁ M₂ hM₂ hEq; apply Subspace.submodule.injective
  rw [← hyperplane_dualPointOfLine ((isProjectiveLineArrangement_iff 𝒜).mp h𝒜 M₁ hM₁),
    ← hyperplane_dualPointOfLine ((isProjectiveLineArrangement_iff 𝒜).mp h𝒜 M₂ hM₂), hEq]

/-- The central hyperplane arrangement in `K³` corresponding to `𝒜`. -/
noncomputable def centralOfLineArrangement (𝒜 : Finset (Subspace K (Fin 3 → K))) :
    Finset (ℙ K (Dual K (Fin 3 → K))) := by classical exact 𝒜.image dualPointOfLine

/-- Definitional unfolding of `centralOfLineArrangement` with an explicit `DecidableEq` instance. -/
theorem centralOfLineArrangement_def (𝒜 : Finset (Subspace K (Fin 3 → K)))
    [DecidableEq (ℙ K (Dual K (Fin 3 → K)))] :
    centralOfLineArrangement 𝒜 = 𝒜.image dualPointOfLine := by
  classical ext H; simp [centralOfLineArrangement]

/-- Membership characterization: when `𝒜` is a projective line arrangement,
`H ∈ centralOfLineArrangement 𝒜` iff `H.hyperplane = M.submodule` for some `M ∈ 𝒜`. -/
theorem mem_centralOfLineArrangement_iff {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) {H : ℙ K (Dual K (Fin 3 → K))} :
    H ∈ centralOfLineArrangement 𝒜 ↔ ∃ M ∈ 𝒜, hyperplane H = M.submodule := by
  classical
  have h𝒜' := (isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  rw [centralOfLineArrangement_def, Finset.mem_image]
  exact ⟨fun ⟨M, hM, hHM⟩ ↦ ⟨M, hM, hHM ▸ hyperplane_dualPointOfLine (h𝒜' M hM)⟩,
    fun ⟨M, hM, hEq⟩ ↦ ⟨M, hM, hyperplane_injective
      ((hyperplane_dualPointOfLine (h𝒜' M hM)).trans hEq.symm)⟩⟩

/-- A projective line arrangement and its associated central arrangement in `K³` have equal size. -/
theorem card_centralOfLineArrangement {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) : (centralOfLineArrangement 𝒜).card = 𝒜.card := by
  classical
  rw [centralOfLineArrangement_def]; exact Finset.card_image_of_injOn (dualPointOfLine_injOn h𝒜)

/-- A projective plane line arrangement `𝒜` in `ℙ K (Fin 3 → K)` is *free* if its associated
central hyperplane arrangement in `K³` is free (`HyperplaneArrangement.IsFreeCentral`). -/
def IsFreeLineArrangement (𝒜 : Finset (Subspace K (Fin 3 → K))) : Prop :=
  IsFreeCentral (centralOfLineArrangement 𝒜)

/-- Definitional unfolding of `IsFreeLineArrangement`. -/
theorem isFreeLineArrangement_def (𝒜 : Finset (Subspace K (Fin 3 → K))) :
    IsFreeLineArrangement 𝒜 ↔ IsFreeCentral (centralOfLineArrangement 𝒜) := by rfl

/-- Characterization of `IsFreeLineArrangement`. -/
@[simp, grind =]
theorem isFreeLineArrangement_iff (𝒜 : Finset (Subspace K (Fin 3 → K))) :
    IsFreeLineArrangement 𝒜 ↔ IsFreeCentral (centralOfLineArrangement 𝒜) := by rfl

/-- Base change along a field homomorphism preserves `IsProjectiveLineArrangement`. -/
theorem isProjectiveLineArrangement_baseChangeArrangement (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    IsProjectiveLineArrangement (baseChangeArrangement σ 𝒜) := by
  classical
  rw [isProjectiveLineArrangement_iff]; intro M' hM'
  rw [baseChangeArrangement_def, Finset.mem_image] at hM'; rcases hM' with ⟨M, hM, rfl⟩
  obtain ⟨a, rfl⟩ := exists_dualLine_eq_of_finrank_two
    ((isProjectiveLineArrangement_iff 𝒜).mp h𝒜 M hM)
  rw [mapProjLine_dualLine]; exact finrank_submodule_dualLine _

private lemma injOn_mapProjLine_of_arr (σ : K →+* L) {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) : Set.InjOn (mapProjLine σ) 𝒜 := by
  have h𝒜' := (isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  intro M₁ hM₁ M₂ hM₂ hEq
  obtain ⟨a₁, rfl⟩ := exists_dualLine_eq_of_finrank_two (h𝒜' M₁ hM₁)
  obtain ⟨a₂, rfl⟩ := exists_dualLine_eq_of_finrank_two (h𝒜' M₂ hM₂)
  rw [mapProjLine_dualLine, mapProjLine_dualLine] at hEq
  exact congrArg dualLine (mapProjPoint_injective σ (dualLine_injective hEq))

/-- Base change along a field homomorphism preserves the cardinality of a line arrangement. -/
theorem card_baseChangeArrangement (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    (baseChangeArrangement σ 𝒜).card = 𝒜.card := by
  classical
  rw [baseChangeArrangement_def]; exact Finset.card_image_of_injOn (injOn_mapProjLine_of_arr σ h𝒜)

private noncomputable def mapCoordDeriv (σ : K →+* L)
    (θ : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K)) :
    Derivation L (MvPolynomial (Fin 3) L) (MvPolynomial (Fin 3) L) :=
  coordDeriv (fun i ↦ MvPolynomial.map σ (θ (MvPolynomial.X i)))

private lemma mapCoordDeriv_apply_map (σ : K →+* L)
    (θ : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K))
    (p : MvPolynomial (Fin 3) K) :
    mapCoordDeriv σ θ (MvPolynomial.map σ p) = MvPolynomial.map σ (θ p) := by
  rw [mapCoordDeriv, coordDeriv_apply]
  conv_rhs => rw [deriv_eq_coordDeriv θ, coordDeriv_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul]; congr 1
  induction p using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihp ihq => simp [map_add, ihp, ihq]
  | mul_X _ j ih =>
    simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul,
      ih]
    by_cases hij : j = i <;> [simp [hij, Pi.single_eq_same]; simp [Pi.single_eq_of_ne hij]]

private lemma associated_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {a b : R} (h : Associated a b) : Associated (f a) (f b) := by
  rcases h with ⟨u, rfl⟩; exact ⟨Units.map f.toMonoidHom u, by simp [Units.map]⟩

private lemma definingPoly_baseChange_associated (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    Associated (MvPolynomial.map σ (definingPoly (centralOfLineArrangement 𝒜)))
      (definingPoly (centralOfLineArrangement (baseChangeArrangement σ 𝒜))) := by
  classical
  have h𝒜' := (isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  have h𝒜L := isProjectiveLineArrangement_baseChangeArrangement σ h𝒜
  rw [definingPoly_def, definingPoly_def, map_prod,
    centralOfLineArrangement_def, Finset.prod_image (dualPointOfLine_injOn h𝒜),
    centralOfLineArrangement_def, Finset.prod_image (dualPointOfLine_injOn h𝒜L),
    baseChangeArrangement_def, Finset.prod_image (injOn_mapProjLine_of_arr σ h𝒜)]
  refine associated_finset_prod 𝒜 fun M hM ↦ ?_
  obtain ⟨a, hMa⟩ := exists_dualLine_eq_of_finrank_two (h𝒜' M hM)
  have hK : Associated (linearPoly (dualPointOfLine M).rep) (linearPoly (dotDual a.rep)) := by
    rw [associated_linearPoly_iff (dualPointOfLine M).rep_ne_zero (dotDual_ne_zero a.rep_ne_zero),
      Projectivization.mk_rep, hMa, dualPointOfLine_dualLine_eq_mk]
  have hKmap := associated_map_ringHom (MvPolynomial.map σ) hK
  have hlin : MvPolynomial.map σ (linearPoly (dotDual a.rep)) = linearPoly (dotDual (σ ∘ a.rep)) :=
    by rw [linearPoly_def, linearPoly_def, map_sum]
       refine Finset.sum_congr rfl fun i _ ↦ ?_
       rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
       simp [dotDual, dotProduct, Pi.single_apply]
  rw [hlin] at hKmap
  have hneσ : σ ∘ a.rep ≠ 0 := fun h0 ↦ a.rep_ne_zero
    (funext fun i ↦ σ.injective (by simpa using congr_fun h0 i))
  have hrep : mapProjPoint σ a = mk L (σ ∘ a.rep) hneσ := by
    conv_lhs => rw [← a.mk_rep]; exact mapProjPoint_mk σ a.rep_ne_zero
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff L _ _ (mapProjPoint σ a).rep_ne_zero hneσ).mp
    ((mapProjPoint σ a).mk_rep.trans hrep)
  have hpt : dualPointOfLine (mapProjLine σ M) =
      mk L (dotDual (σ ∘ a.rep)) (dotDual_ne_zero hneσ) := by
    rw [hMa, mapProjLine_dualLine, dualPointOfLine_dualLine_eq_mk]
    exact (mk_eq_mk_iff L _ _ _ _).mpr ⟨c, LinearMap.ext fun v ↦ by
      change (c : L) * (v ⬝ᵥ (σ ∘ a.rep)) = v ⬝ᵥ (mapProjPoint σ a).rep
      rw [← hc, Units.smul_def, dotProduct_smul, smul_eq_mul]⟩
  have hL : Associated (linearPoly (dotDual (σ ∘ a.rep)))
      (linearPoly (dualPointOfLine (mapProjLine σ M)).rep) := by
    rw [associated_linearPoly_iff (dotDual_ne_zero hneσ)
      (dualPointOfLine (mapProjLine σ M)).rep_ne_zero, Projectivization.mk_rep, hpt]
  exact hKmap.trans hL

private lemma mapCoordDeriv_saito_baseChange (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    {θ : Fin 3 → Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K)} {d : Fin 3 → ℕ}
    (hθd : ∀ j, θ j ∈ logDerSubmodule (centralOfLineArrangement 𝒜) ∧
      IsHomogeneousDeriv (θ j) (d j))
    (hdet : Associated (saitoMatrix θ).det (definingPoly (centralOfLineArrangement 𝒜))) :
    (∀ j, mapCoordDeriv σ (θ j) ∈
      logDerSubmodule (centralOfLineArrangement (baseChangeArrangement σ 𝒜)) ∧
      IsHomogeneousDeriv (mapCoordDeriv σ (θ j)) (d j)) ∧
    Associated (saitoMatrix (fun j ↦ mapCoordDeriv σ (θ j))).det
      (definingPoly (centralOfLineArrangement (baseChangeArrangement σ 𝒜))) := by
  have hassoc := definingPoly_baseChange_associated σ h𝒜
  have hdvd : definingPoly (centralOfLineArrangement (baseChangeArrangement σ 𝒜)) ∣
      MvPolynomial.map σ (definingPoly (centralOfLineArrangement 𝒜)) := hassoc.symm.dvd
  refine ⟨fun j ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [mem_logDerSubmodule_iff_dvd_definingPoly]
    obtain ⟨q, hq⟩ := mem_logDerSubmodule_iff_dvd_definingPoly.mp (hθd j).1
    obtain ⟨u, hu⟩ := hassoc
    have hmul : mapCoordDeriv σ (θ j)
        (definingPoly (centralOfLineArrangement (baseChangeArrangement σ 𝒜))) =
        (u : MvPolynomial (Fin 3) L) *
          mapCoordDeriv σ (θ j) (MvPolynomial.map σ (definingPoly (centralOfLineArrangement 𝒜))) +
        MvPolynomial.map σ (definingPoly (centralOfLineArrangement 𝒜)) *
          mapCoordDeriv σ (θ j) (u : MvPolynomial (Fin 3) L) := by
      rw [← hu, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [hmul, mapCoordDeriv_apply_map, hq, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdvd _) _) (dvd_mul_of_dvd_left hdvd _)
  · have hhom := isHomogeneousDeriv_iff.mp (hθd j).2
    rw [isHomogeneousDeriv_iff]; intro i m hm
    rw [mapCoordDeriv, coordDeriv_X, MvPolynomial.coeff_map] at hm
    exact hhom i (fun h0 ↦ hm (by rw [h0, map_zero]))
  · have hmat : saitoMatrix (fun j ↦ mapCoordDeriv σ (θ j)) =
        (saitoMatrix θ).map (MvPolynomial.map σ) := by
      ext i j; simp [saitoMatrix_apply, mapCoordDeriv, coordDeriv_X]
    rw [hmat, ringHom_map_det_eq]
    exact (associated_map_ringHom (MvPolynomial.map σ) hdet).trans hassoc

/-- Field base change along any field homomorphism `σ : K →+* L` preserves freeness of a projective
line arrangement. -/
theorem isFreeLineArrangement_baseChangeArrangement (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hfree : IsFreeLineArrangement 𝒜) : IsFreeLineArrangement (baseChangeArrangement σ 𝒜) := by
  rw [isFreeLineArrangement_iff, isFreeCentral_coord_iff] at hfree ⊢
  obtain ⟨θ, d, hθd, hdet⟩ := (isFreeCoord_def _).mp hfree
  obtain ⟨hmem, hdet'⟩ := mapCoordDeriv_saito_baseChange σ h𝒜 hθd hdet
  exact (isFreeCoord_def _).mpr ⟨fun j ↦ mapCoordDeriv σ (θ j), d, hmem, hdet'⟩

/-- Field base change preserves the exponents of a free projective line arrangement. -/
theorem exponents_centralOfLineArrangement_baseChangeArrangement (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hfree : IsFreeLineArrangement 𝒜) :
    exponents (centralOfLineArrangement (baseChangeArrangement σ 𝒜)) =
      exponents (centralOfLineArrangement 𝒜) := by
  rw [isFreeLineArrangement_iff, isFreeCentral_coord_iff] at hfree
  obtain ⟨θ, d, hθd, hdet⟩ := (isFreeCoord_def _).mp hfree
  obtain ⟨hmem, hdet'⟩ := mapCoordDeriv_saito_baseChange σ h𝒜 hθd hdet
  rw [exponents_coord, exponents_coord, coordExponents_eq_of_saito hmem hdet',
    coordExponents_eq_of_saito hθd hdet]

end Bridge

/-! ### Part 2: Intersection lattice, Möbius function, and characteristic polynomial coefficients -/

section CharPoly

variable {K L : Type*} [Field K] [Field L]

private lemma coeff_sum_C_mul_X_pow {F : Type*} [Field F] (A : Finset (ℙ F (Dual F (Fin 3 → F))))
    (k : ℕ) : (charPolyCentral A).coeff k =
      ∑ X ∈ Finset.univ.filter (fun X : Flat A ↦ finrank F X.subspace = k), mobius A ⊥ X := by
  classical
  have hsum : ∀ (s : Finset (Flat A)) (g : Flat A → Polynomial ℤ),
      (∑ X ∈ s, g X).coeff k = ∑ X ∈ s, (g X).coeff k := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  rw [charPolyCentral_def, hsum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : finrank F X.subspace = k
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h.symm hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  · rw [ite_eq_right_iff.mpr (fun he ↦ absurd he.symm h),
      ite_eq_right_iff.mpr (fun he ↦ absurd he h)]

private lemma mem_line_iff_submodule_le {p : ℙ K (Fin 3 → K)} {M : Subspace K (Fin 3 → K)} :
    p ∈ M ↔ p.submodule ≤ M.submodule := by
  have hpsub : p.submodule = K ∙ p.rep := by
    conv_lhs => rw [← p.mk_rep]; exact Projectivization.submodule_mk p.rep p.rep_ne_zero
  refine ⟨fun hp v hv ↦ ?_, fun hle ↦ ?_⟩
  · by_cases hv0 : v = 0
    · exact hv0 ▸ Submodule.zero_mem _
    · rw [Subspace.mem_submodule_iff M hv0]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hpsub ▸ hv)
      rwa [show mk K v hv0 = p by
        rw [← p.mk_rep]; exact (mk_eq_mk_iff' K v p.rep hv0 p.rep_ne_zero).mpr ⟨c, hc⟩]
  · rw [← p.mk_rep]
    exact (Subspace.mem_submodule_iff M p.rep_ne_zero).mp
      (hle (hpsub ▸ Submodule.mem_span_singleton_self p.rep))

private lemma card_localize_submodule_eq_pointMultiplicity
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (p : ℙ K (Fin 3 → K)) :
    (localize (centralOfLineArrangement 𝒜) p.submodule).card = pointMultiplicity 𝒜 p := by
  classical
  have h𝒜' := (isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  rw [pointMultiplicity_def, localize_def]
  have hEq : (centralOfLineArrangement 𝒜).filter (fun H ↦ p.submodule ≤ hyperplane H) =
      (𝒜.filter fun M ↦ p ∈ M).image dualPointOfLine := by
    ext H; simp only [Finset.mem_filter, mem_centralOfLineArrangement_iff h𝒜, Finset.mem_image]
    exact ⟨fun ⟨⟨M, hM, hHM⟩, hle⟩ ↦ ⟨M, ⟨hM, mem_line_iff_submodule_le.mpr (hHM ▸ hle)⟩,
        hyperplane_injective ((hyperplane_dualPointOfLine (h𝒜' M hM)).trans hHM.symm)⟩,
      fun ⟨M, ⟨hM, hpM⟩, hHM⟩ ↦ ⟨⟨M, hM, hHM ▸ hyperplane_dualPointOfLine (h𝒜' M hM)⟩,
        hHM ▸ (hyperplane_dualPointOfLine (h𝒜' M hM)).symm ▸ mem_line_iff_submodule_le.mp hpM⟩⟩
  rw [hEq]
  exact Finset.card_image_of_injOn ((dualPointOfLine_injOn h𝒜).mono (Finset.filter_subset _ _))

private lemma submodule_mem_flatFinset_iff {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (p : ℙ K (Fin 3 → K)) :
    p.submodule ∈ flatFinset (centralOfLineArrangement 𝒜) ↔ p ∈ singularPoints 𝒜 := by
  have h𝒜' := (isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  rw [mem_flatFinset_iff_center_localize, mem_singularPoints_iff h𝒜]
  refine ⟨fun hctr ↦ ?_, fun h2 ↦ ?_⟩
  · by_contra hlt
    have hcard : (localize (centralOfLineArrangement 𝒜) p.submodule).card ≤ 1 := by
      rw [card_localize_submodule_eq_pointMultiplicity h𝒜 p]; omega
    have hrank := (HyperplaneArrangement.rank_le_card _).trans hcard
    have hadd := rank_add_finrank_center (localize (centralOfLineArrangement 𝒜) p.submodule)
    rw [hctr, finrank_submodule, Module.finrank_fin_fun] at hadd; omega
  · obtain ⟨M₁, hM₁, M₂, hM₂, hne, hp₁, hp₂⟩ := (two_le_pointMultiplicity_iff 𝒜 p).mp h2
    have h1 := h𝒜' M₁ hM₁; have h2' := h𝒜' M₂ hM₂
    have hle := le_center_localize (centralOfLineArrangement 𝒜) p.submodule
    have hH₁ : dualPointOfLine M₁ ∈ localize (centralOfLineArrangement 𝒜) p.submodule := by
      rw [mem_localize_iff, mem_centralOfLineArrangement_iff h𝒜, hyperplane_dualPointOfLine h1]
      exact ⟨⟨M₁, hM₁, rfl⟩, mem_line_iff_submodule_le.mp hp₁⟩
    have hH₂ : dualPointOfLine M₂ ∈ localize (centralOfLineArrangement 𝒜) p.submodule := by
      rw [mem_localize_iff, mem_centralOfLineArrangement_iff h𝒜, hyperplane_dualPointOfLine h2']
      exact ⟨⟨M₂, hM₂, rfl⟩, mem_line_iff_submodule_le.mp hp₂⟩
    have hinf_le : center (localize (centralOfLineArrangement 𝒜) p.submodule) ≤
        M₁.submodule ⊓ M₂.submodule :=
      le_inf (by rw [← hyperplane_dualPointOfLine h1]; exact center_le_hyperplane hH₁)
        (by rw [← hyperplane_dualPointOfLine h2']; exact center_le_hyperplane hH₂)
    have hlt : M₁.submodule < M₁.submodule ⊔ M₂.submodule :=
      lt_of_le_of_ne le_sup_left fun heq ↦ hne <| Subspace.submodule.injective <|
        (Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (h2'.trans h1.symm)).symm
    have hsup_gt : 2 < finrank K (M₁.submodule ⊔ M₂.submodule : Submodule K (Fin 3 → K)) :=
      h1 ▸ Submodule.finrank_lt_finrank_of_lt hlt
    have hsup_le : finrank K (M₁.submodule ⊔ M₂.submodule : Submodule K (Fin 3 → K)) ≤ 3 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (M₁.submodule ⊔ M₂.submodule)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq M₁.submodule M₂.submodule
    rw [h1, h2'] at hadd
    have hge1 : 1 ≤ finrank K (center (localize (centralOfLineArrangement 𝒜) p.submodule)) :=
      finrank_submodule p ▸ Submodule.finrank_mono hle
    have hle1 := Submodule.finrank_mono hinf_le
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_submodule]; omega)).symm

private lemma finrank_hyperplane_three (H : ℙ K (Dual K (Fin 3 → K))) :
    finrank K (hyperplane H) = 2 := by
  have := Submodule.finrank_quotient_add_finrank (hyperplane H)
  rw [finrank_quotient_hyperplane H, Module.finrank_fin_fun] at this; omega

private lemma mobius_bot_eq_neg_one_of_finrank_two {A : Finset (ℙ K (Dual K (Fin 3 → K)))}
    {X : Flat A} (hX : finrank K X.subspace = 2) : mobius A ⊥ X = -1 := by
  have hlt : (⊥ : Flat A) < X := by
    rw [Flat.lt_iff, Flat.subspace_bot]
    exact lt_of_le_of_ne le_top fun heq ↦ by
      rw [heq, finrank_top, Module.finrank_fin_fun] at hX; omega
  rw [mobius_eq_neg_sum_Ico hlt]
  have hIco : Finset.Ico (⊥ : Flat A) X = {⊥} := by
    ext Z; simp only [Finset.mem_Ico, Finset.mem_singleton, bot_le, true_and]
    refine ⟨fun hZX ↦ Flat.ext ?_, fun hZ ↦ hZ ▸ hlt⟩
    have hgt : 2 < finrank K Z.subspace :=
      hX ▸ Submodule.finrank_lt_finrank_of_lt (Flat.lt_iff.mp hZX)
    have hle : finrank K Z.subspace ≤ 3 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le Z.subspace
    rw [Flat.subspace_bot]
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  rw [hIco, Finset.sum_singleton, mobius_self]

private lemma exists_hyperplane_eq_of_finrank_two {A : Finset (ℙ K (Dual K (Fin 3 → K)))}
    {Z : Flat A} (h2 : finrank K Z.subspace = 2) : ∃ H ∈ A, Z.subspace = hyperplane H := by
  have hctr := center_localize_flat Z
  have hne_loc : (localize A Z.subspace).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, center_empty] at hctr; rw [← hctr, finrank_top, Module.finrank_fin_fun] at h2; omega
  obtain ⟨H, hH⟩ := hne_loc; obtain ⟨hHA, hZH⟩ := mem_localize_iff.mp hH
  exact ⟨H, hHA, Submodule.eq_of_le_of_finrank_eq hZH (h2.trans (finrank_hyperplane_three H).symm)⟩

/-- **Möbius value at a rank-2 flat of a plane line arrangement**: for any projective line
arrangement `𝒜` and any 1-dimensional flat `X` of `centralOfLineArrangement 𝒜` with
`X.subspace = p.submodule`, the Möbius value `mobius _ ⊥ X` equals `pointMultiplicity 𝒜 p - 1`. -/
theorem mobius_bot_centralOfLineArrangement_eq_of_finrank_one
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    {p : ℙ K (Fin 3 → K)} {X : Flat (centralOfLineArrangement 𝒜)}
    (hXp : X.subspace = p.submodule) :
    mobius (centralOfLineArrangement 𝒜) ⊥ X = (pointMultiplicity 𝒜 p : ℤ) - 1 := by
  classical
  have hfinX : finrank K X.subspace = 1 := by rw [hXp, finrank_submodule]
  have hlt : (⊥ : Flat (centralOfLineArrangement 𝒜)) < X := by
    rw [Flat.lt_iff, Flat.subspace_bot]
    exact lt_of_le_of_ne le_top fun heq ↦ by
      rw [heq, finrank_top, Module.finrank_fin_fun] at hfinX; omega
  rw [mobius_eq_neg_sum_Ico hlt]
  let fH : {x // x ∈ localize (centralOfLineArrangement 𝒜) p.submodule} →
      Flat (centralOfLineArrangement 𝒜) :=
    fun H ↦ Flat.ofHyperplane _ (localize_subset _ p.submodule H.property)
  have hIco_eq : Finset.Ico (⊥ : Flat (centralOfLineArrangement 𝒜)) X =
      insert ⊥ ((localize (centralOfLineArrangement 𝒜) p.submodule).attach.image fH) := by
    ext Z; simp only [Finset.mem_Ico, bot_le, true_and, Finset.mem_insert, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, fH]
    refine ⟨fun hZX ↦ ?_, ?_⟩
    · have hsub_lt := Flat.lt_iff.mp hZX
      have hgt : 1 < finrank K Z.subspace := hfinX ▸ Submodule.finrank_lt_finrank_of_lt hsub_lt
      have hle : finrank K Z.subspace ≤ 3 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le Z.subspace
      by_cases h3 : finrank K Z.subspace = 3
      · exact Or.inl <| Flat.ext <| by
          rw [Flat.subspace_bot]
          exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact h3)
      · have h2Z : finrank K Z.subspace = 2 := by omega
        obtain ⟨H, hHA, hZH⟩ := exists_hyperplane_eq_of_finrank_two h2Z
        exact Or.inr ⟨H, mem_localize_iff.mpr ⟨hHA, hXp ▸ hZH ▸ hsub_lt.le⟩,
          Flat.ext (by rw [Flat.subspace_ofHyperplane, hZH])⟩
    · rintro (rfl | ⟨H, hH, rfl⟩)
      · exact hlt
      · rw [Flat.lt_iff, Flat.subspace_ofHyperplane]
        refine lt_of_le_of_ne (hXp ▸ (mem_localize_iff.mp hH).2) fun heq ↦ ?_
        have h2 := finrank_hyperplane_three H; rw [← heq, hfinX] at h2; omega
  have hbot : (⊥ : Flat (centralOfLineArrangement 𝒜)) ∉
      (localize (centralOfLineArrangement 𝒜) p.submodule).attach.image fH := by
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, not_exists, fH]
    intro H _ heq; have h2 := finrank_hyperplane_three H
    have hsub := congrArg Flat.subspace heq
    rw [Flat.subspace_ofHyperplane, Flat.subspace_bot] at hsub
    rw [hsub, finrank_top, Module.finrank_fin_fun] at h2; omega
  have hinj : Set.InjOn fH (localize (centralOfLineArrangement 𝒜) p.submodule).attach :=
    fun _ _ _ _ hEq ↦ Subtype.ext <| hyperplane_injective <| by
      simpa [fH, Flat.subspace_ofHyperplane] using congrArg Flat.subspace hEq
  rw [hIco_eq, Finset.sum_insert hbot, mobius_self, Finset.sum_image hinj,
    Finset.sum_congr rfl fun H _ ↦ mobius_bot_eq_neg_one_of_finrank_two
      (by rw [Flat.subspace_ofHyperplane]; exact finrank_hyperplane_three H.val),
    Finset.sum_const, Finset.card_attach, card_localize_submodule_eq_pointMultiplicity h𝒜 p,
    nsmul_eq_mul]
  ring

/-- The degree-`2` coefficient of `charPolyCentral (centralOfLineArrangement 𝒜)` is `-|𝒜|`. -/
theorem coeff_two_charPolyCentral_centralOfLineArrangement
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    (charPolyCentral (centralOfLineArrangement 𝒜)).coeff 2 = -(𝒜.card : ℤ) := by
  classical
  rw [coeff_sum_C_mul_X_pow]
  have hset : Finset.univ.filter
        (fun X : Flat (centralOfLineArrangement 𝒜) ↦ finrank K X.subspace = 2) =
      (centralOfLineArrangement 𝒜).attach.image
        fun H ↦ Flat.ofHyperplane (centralOfLineArrangement 𝒜) H.property := by
    ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists]
    refine ⟨fun h2 ↦ ?_, ?_⟩
    · obtain ⟨H, hHA, hZH⟩ := exists_hyperplane_eq_of_finrank_two h2
      exact ⟨H, hHA, Flat.ext (by rw [Flat.subspace_ofHyperplane, hZH])⟩
    · rintro ⟨H, _, rfl⟩; rw [Flat.subspace_ofHyperplane]; exact finrank_hyperplane_three H
  have hinj : Set.InjOn
      (fun H : {x // x ∈ centralOfLineArrangement 𝒜} ↦
        Flat.ofHyperplane (centralOfLineArrangement 𝒜) H.property)
      (centralOfLineArrangement 𝒜).attach := fun _ _ _ _ hEq ↦
    Subtype.ext (hyperplane_injective (by
      simpa [Flat.subspace_ofHyperplane] using congrArg Flat.subspace hEq))
  rw [hset, Finset.sum_image hinj,
    Finset.sum_congr rfl fun H _ ↦ mobius_bot_eq_neg_one_of_finrank_two
      (by rw [Flat.subspace_ofHyperplane]; exact finrank_hyperplane_three H.val),
    Finset.sum_const, Finset.card_attach, card_centralOfLineArrangement h𝒜, nsmul_eq_mul]
  ring

/-- **Degree-1 characteristic polynomial coefficient**: for any projective line arrangement `𝒜`
in `ℙ K (Fin 3 → K)` (whether essential or a pencil),
`coeff (charPolyCentral (centralOfLineArrangement 𝒜)) 1 = ∑_{k=2}^{|𝒜|} (k - 1) t_k(𝒜)`. -/
theorem coeff_one_charPolyCentral_centralOfLineArrangement
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    (charPolyCentral (centralOfLineArrangement 𝒜)).coeff 1 =
      ∑ k ∈ Finset.Icc 2 𝒜.card, ((k : ℤ) - 1) * (concurrencyCount 𝒜 k : ℤ) := by
  classical
  rw [coeff_sum_C_mul_X_pow]
  have hset : Finset.univ.filter
        (fun X : Flat (centralOfLineArrangement 𝒜) ↦ finrank K X.subspace = 1) =
      (singularPoints 𝒜).attach.image fun p ↦
        Flat.ofSubspace p.val.submodule
            ((submodule_mem_flatFinset_iff h𝒜 p.val).mpr p.property) := by
    ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists]
    refine ⟨fun h1 ↦ ?_, ?_⟩
    · let p := Projectivization.mk'' X.subspace h1
      have hp : p.submodule = X.subspace := Projectivization.submodule_mk'' X.subspace h1
      exact ⟨p, (submodule_mem_flatFinset_iff h𝒜 p).mp (hp ▸ X.subspace_mem_flatFinset),
        Flat.ext (by rw [Flat.subspace_ofSubspace, hp])⟩
    · rintro ⟨p, _, rfl⟩; rw [Flat.subspace_ofSubspace, finrank_submodule]
  have hinj : Set.InjOn
      (fun p : {x // x ∈ singularPoints 𝒜} ↦
        Flat.ofSubspace p.val.submodule ((submodule_mem_flatFinset_iff h𝒜 p.val).mpr p.property))
      (singularPoints 𝒜).attach := fun _ _ _ _ hEq ↦
    Subtype.ext (submodule_injective (by
      simpa [Flat.subspace_ofSubspace] using congrArg Flat.subspace hEq))
  rw [hset, Finset.sum_image hinj,
    Finset.sum_congr rfl fun p _ ↦
      mobius_bot_centralOfLineArrangement_eq_of_finrank_one h𝒜 (Flat.subspace_ofSubspace _ _),
    Finset.sum_attach (singularPoints 𝒜) (fun p ↦ (pointMultiplicity 𝒜 p : ℤ) - 1),
    sum_singularPoints_eq_sum_concurrencyCount (fun k ↦ (k : ℤ) - 1)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [nsmul_eq_mul, mul_comm]

private lemma coeff_zero_charPolyCentral_three {F : Type*} [Field F]
    {ℬ : Finset (Subspace F (Fin 3 → F))} (hBne : (centralOfLineArrangement ℬ).Nonempty) :
    (charPolyCentral (centralOfLineArrangement ℬ)).coeff 0 =
      -((charPolyCentral (centralOfLineArrangement ℬ)).coeff 1 +
        (charPolyCentral (centralOfLineArrangement ℬ)).coeff 2 + 1) := by
  have hev := eval_one_charPolyCentral_of_nonempty hBne
  have hdeg : (charPolyCentral (centralOfLineArrangement ℬ)).natDegree = 3 := by
    rw [natDegree_charPolyCentral, Module.finrank_fin_fun]
  have hc3 : (charPolyCentral (centralOfLineArrangement ℬ)).coeff 3 = 1 := by
    simpa [Module.finrank_fin_fun] using coeff_charPolyCentral_finrank (centralOfLineArrangement ℬ)
  rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hev
  simp only [one_pow, mul_one] at hev; linarith

/-- Field base change along `σ : K →+* L` preserves the characteristic polynomial of a nonempty
projective plane line arrangement. -/
theorem charPolyCentral_centralOfLineArrangement_baseChangeArrangement (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hne : 𝒜.Nonempty) :
    charPolyCentral (centralOfLineArrangement (baseChangeArrangement σ 𝒜)) =
      charPolyCentral (centralOfLineArrangement 𝒜) := by
  have h𝒜' := isProjectiveLineArrangement_baseChangeArrangement σ h𝒜
  have hcard' := card_baseChangeArrangement σ h𝒜
  have hneA : (centralOfLineArrangement 𝒜).Nonempty :=
    Finset.card_pos.mp (by rw [card_centralOfLineArrangement h𝒜]; exact hne.card_pos)
  have hneA' : (centralOfLineArrangement (baseChangeArrangement σ 𝒜)).Nonempty :=
    Finset.card_pos.mp (by rw [card_centralOfLineArrangement h𝒜', hcard']; exact hne.card_pos)
  ext n; match n with
  | 0 =>
    rw [coeff_zero_charPolyCentral_three hneA', coeff_zero_charPolyCentral_three hneA,
      coeff_two_charPolyCentral_centralOfLineArrangement h𝒜',
      coeff_two_charPolyCentral_centralOfLineArrangement h𝒜,
      coeff_one_charPolyCentral_centralOfLineArrangement h𝒜',
      coeff_one_charPolyCentral_centralOfLineArrangement h𝒜, hcard']
    simp only [concurrencyCount_baseChangeArrangement σ h𝒜]
  | 1 =>
    rw [coeff_one_charPolyCentral_centralOfLineArrangement h𝒜',
      coeff_one_charPolyCentral_centralOfLineArrangement h𝒜, hcard']
    simp only [concurrencyCount_baseChangeArrangement σ h𝒜]
  | 2 =>
    rw [coeff_two_charPolyCentral_centralOfLineArrangement h𝒜',
      coeff_two_charPolyCentral_centralOfLineArrangement h𝒜, hcard']
  | 3 =>
    have h1 :
        (charPolyCentral (centralOfLineArrangement (baseChangeArrangement σ 𝒜))).coeff 3 = 1 := by
      simpa [Module.finrank_fin_fun] using
        coeff_charPolyCentral_finrank (centralOfLineArrangement (baseChangeArrangement σ 𝒜))
    have h2 : (charPolyCentral (centralOfLineArrangement 𝒜)).coeff 3 = 1 := by
      simpa [Module.finrank_fin_fun] using
        coeff_charPolyCentral_finrank (centralOfLineArrangement 𝒜)
    rw [h1, h2]
  | m + 4 =>
    rw [coeff_charPolyCentral_of_gt _ (by rw [Module.finrank_fin_fun]; omega),
      coeff_charPolyCentral_of_gt _ (by rw [Module.finrank_fin_fun]; omega)]

end CharPoly

/-! ### Part 3: Total Tjurina number and Terao factorization identity -/

section Tjurina

variable {K L : Type*} [Field K] [Field L]

/-- The total Tjurina (equivalently Milnor) number `τ(𝒜) = ∑_{p ∈ Sing(𝒜)} (m_𝒜(p) - 1)²` of a
projective plane line arrangement `𝒜 ⊂ ℙ K (Fin 3 → K)`. -/
noncomputable def totalTjurinaNumber (𝒜 : Finset (Subspace K (Fin 3 → K))) : ℕ :=
  ∑ p ∈ singularPoints 𝒜, (pointMultiplicity 𝒜 p - 1) ^ 2

/-- Definitional unfolding of `totalTjurinaNumber`. -/
theorem totalTjurinaNumber_def (𝒜 : Finset (Subspace K (Fin 3 → K))) :
    totalTjurinaNumber 𝒜 = ∑ p ∈ singularPoints 𝒜, (pointMultiplicity 𝒜 p - 1) ^ 2 := by rfl

/-- Grouping the total Tjurina number by point multiplicities:
`τ(𝒜) = ∑_{k=2}^{|𝒜|} (k - 1)² t_k(𝒜)`. -/
theorem totalTjurinaNumber_eq_sum_concurrencyCount (𝒜 : Finset (Subspace K (Fin 3 → K))) :
    totalTjurinaNumber 𝒜 =
      ∑ k ∈ Finset.Icc 2 𝒜.card, (k - 1) ^ 2 * concurrencyCount 𝒜 k := by
  rw [totalTjurinaNumber_def, sum_singularPoints_eq_sum_concurrencyCount (fun k ↦ (k - 1) ^ 2)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Field base change along any field homomorphism `σ : K →+* L` preserves `totalTjurinaNumber`. -/
theorem totalTjurinaNumber_baseChangeArrangement (σ : K →+* L)
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    totalTjurinaNumber (baseChangeArrangement σ 𝒜) = totalTjurinaNumber 𝒜 := by
  rw [totalTjurinaNumber_eq_sum_concurrencyCount, totalTjurinaNumber_eq_sum_concurrencyCount,
    card_baseChangeArrangement σ h𝒜]
  simp only [concurrencyCount_baseChangeArrangement σ h𝒜]

/-- Combinatorial identity `d(d - 1) = τ(𝒜) + ∑_{k=2}^d (k - 1) t_k(𝒜)` for every projective line
arrangement `𝒜` of cardinality `d = |𝒜|`. -/
theorem card_mul_pred_eq_totalTjurinaNumber_add_sum
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    𝒜.card * (𝒜.card - 1) =
      totalTjurinaNumber 𝒜 + ∑ k ∈ Finset.Icc 2 𝒜.card, (k - 1) * concurrencyCount 𝒜 k := by
  have hq := sum_sq_sub_mul_concurrencyCount h𝒜
  rw [totalTjurinaNumber_eq_sum_concurrencyCount]
  apply Nat.cast_injective (R := ℚ); push_cast
  have hcast_lhs : ((𝒜.card * (𝒜.card - 1) : ℕ) : ℚ) = (𝒜.card : ℚ) ^ 2 - (𝒜.card : ℚ) := by
    cases 𝒜.card <;> [simp; (push_cast; ring)]
  have hcast_rhs :
      (∑ k ∈ Finset.Icc 2 𝒜.card, ((k - 1 : ℕ) : ℚ) ^ 2 * (concurrencyCount 𝒜 k : ℚ)) +
        (∑ k ∈ Finset.Icc 2 𝒜.card, ((k - 1 : ℕ) : ℚ) * (concurrencyCount 𝒜 k : ℚ)) =
      ∑ k ∈ Finset.Icc 2 𝒜.card, ((k : ℚ) ^ 2 - (k : ℚ)) * (concurrencyCount 𝒜 k : ℚ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.cast_sub (le_trans (by decide) (Finset.mem_Icc.mp hk).1), Nat.cast_one]; ring
  rw [← hcast_rhs] at hq; push_cast at hcast_lhs ⊢; linarith

private lemma totalTjurinaNumber_int_eq {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    (totalTjurinaNumber 𝒜 : ℤ) =
      (𝒜.card : ℤ) * ((𝒜.card : ℤ) - 1) -
        ∑ k ∈ Finset.Icc 2 𝒜.card, ((k : ℤ) - 1) * (concurrencyCount 𝒜 k : ℤ) := by
  have hcast := congrArg (Nat.cast (R := ℤ)) (card_mul_pred_eq_totalTjurinaNumber_add_sum h𝒜)
  push_cast at hcast
  have hcard : ((𝒜.card * (𝒜.card - 1) : ℕ) : ℤ) = (𝒜.card : ℤ) * ((𝒜.card : ℤ) - 1) := by
    cases 𝒜.card <;> [simp; (push_cast; ring)]
  have hsum : ∑ k ∈ Finset.Icc 2 𝒜.card, (((k - 1 : ℕ) : ℤ) * (concurrencyCount 𝒜 k : ℤ)) =
      ∑ k ∈ Finset.Icc 2 𝒜.card, ((k : ℤ) - 1) * (concurrencyCount 𝒜 k : ℤ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Nat.cast_sub (le_trans (by decide) (Finset.mem_Icc.mp hk).1), Nat.cast_one]
  push_cast at hcard; linarith

/-- **Terao factorization of the characteristic polynomial** for a free projective line arrangement
over an **arbitrary** field `K` (including finite fields, via `FractionRing K[X]`). -/
theorem charPolyCentral_centralOfLineArrangement_eq_of_isFree
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hne : 𝒜.Nonempty) (hfree : IsFreeLineArrangement 𝒜) :
    charPolyCentral (centralOfLineArrangement 𝒜) =
      ((exponents (centralOfLineArrangement 𝒜)).map
        fun d : ℕ ↦ Polynomial.X - Polynomial.C (d : ℤ)).prod := by
  let L := FractionRing (Polynomial K)
  have : Infinite L :=
    Infinite.of_injective (algebraMap (Polynomial K) L) (IsFractionRing.injective (Polynomial K) L)
  let σ : K →+* L := (algebraMap (Polynomial K) L).comp Polynomial.C
  have hfac := ((isFreeLineArrangement_iff _).mp
    (isFreeLineArrangement_baseChangeArrangement σ h𝒜 hfree)).charPolyCentral_eq
  rwa [charPolyCentral_centralOfLineArrangement_baseChangeArrangement σ h𝒜 hne,
    exponents_centralOfLineArrangement_baseChangeArrangement σ h𝒜 hfree] at hfac

/-- **Free line arrangement Tjurina formula (integer form)**: if `𝒜` is a free projective line
arrangement over any field `K` with exponents `{1, r, |𝒜| - 1 - r}` (`r ≤ |𝒜| - 1`), then
`τ(𝒜) = r² - r(|𝒜| - 1) + (|𝒜| - 1)²`. -/
theorem totalTjurinaNumber_eq_of_exponents
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hfree : IsFreeLineArrangement 𝒜) {r : ℕ} (hr : r ≤ 𝒜.card - 1)
    (hexp : exponents (centralOfLineArrangement 𝒜) = {1, r, 𝒜.card - 1 - r}) :
    (totalTjurinaNumber 𝒜 : ℤ) =
      (r : ℤ) ^ 2 - (r : ℤ) * ((𝒜.card : ℤ) - 1) + ((𝒜.card : ℤ) - 1) ^ 2 := by
  have hne : 𝒜.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; subst hempty
    have hsum := ((isFreeLineArrangement_iff _).mp hfree).sum_exponents
    rw [hexp, card_centralOfLineArrangement h𝒜] at hsum; simp at hsum
  have hc1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1)
    (hexp ▸ charPolyCentral_centralOfLineArrangement_eq_of_isFree h𝒜 hne hfree)
  rw [coeff_one_charPolyCentral_centralOfLineArrangement h𝒜] at hc1
  change (∑ k ∈ Finset.Icc 2 𝒜.card, ((k : ℤ) - 1) * (concurrencyCount 𝒜 k : ℤ)) =
    ((Multiset.map (fun d : ℕ ↦ Polynomial.X - Polynomial.C (d : ℤ))
      (1 ::ₘ r ::ₘ {𝒜.card - 1 - r})).prod).coeff 1 at hc1
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, Nat.cast_one, map_one] at hc1
  set s : ℕ := 𝒜.card - 1 - r
  have hexpand :
      (Polynomial.X - 1) *
        ((Polynomial.X - Polynomial.C (r : ℤ)) * (Polynomial.X - Polynomial.C (s : ℤ))) =
      Polynomial.X ^ 3 - Polynomial.C (1 + (r : ℤ) + (s : ℤ)) * Polynomial.X ^ 2 +
        Polynomial.C ((r : ℤ) + (s : ℤ) + (r : ℤ) * (s : ℤ)) * Polynomial.X -
        Polynomial.C ((r : ℤ) * (s : ℤ)) := by simp only [map_add, map_mul, map_one]; ring
  have hcoeff_prod :
      ((Polynomial.X - 1) *
        ((Polynomial.X - Polynomial.C (r : ℤ)) * (Polynomial.X - Polynomial.C (s : ℤ)))).coeff 1 =
      (r : ℤ) + (s : ℤ) + (r : ℤ) * (s : ℤ) := by
    rw [hexpand, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]
    simp
  rw [hcoeff_prod, Nat.cast_sub hr, Nat.cast_sub hne.card_pos, Nat.cast_one] at hc1
  rw [totalTjurinaNumber_int_eq h𝒜, hc1]; ring

/-- **Free line arrangement Tjurina formula (`ℕ` form)**: if `𝒜` is a free projective line
arrangement over any field `K` with exponents `{1, r, |𝒜| - 1 - r}` (`r ≤ |𝒜| - 1`), then
`τ(𝒜) = (|𝒜| - 1) * (|𝒜| - 1 - r) + r ^ 2`. -/
theorem totalTjurinaNumber_eq_of_exponents_nat
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hfree : IsFreeLineArrangement 𝒜) {r : ℕ} (hr : r ≤ 𝒜.card - 1)
    (hexp : exponents (centralOfLineArrangement 𝒜) = {1, r, 𝒜.card - 1 - r}) :
    totalTjurinaNumber 𝒜 = (𝒜.card - 1) * (𝒜.card - 1 - r) + r ^ 2 := by
  have hint := totalTjurinaNumber_eq_of_exponents h𝒜 hfree hr hexp
  have hne : 1 ≤ 𝒜.card := by
    by_contra h0; have hemp : 𝒜 = ∅ := Finset.card_eq_zero.mp (by omega); subst hemp
    have hsum := ((isFreeLineArrangement_iff _).mp hfree).sum_exponents
    rw [hexp, card_centralOfLineArrangement h𝒜] at hsum; simp at hsum
  apply Nat.cast_injective (R := ℤ); push_cast
  rw [hint, Nat.cast_sub hr, Nat.cast_sub hne, Nat.cast_one]; ring

/-- **Existence of balanced exponent for every nonempty free plane line arrangement**: over any
field `K`, if `𝒜` is a nonempty free projective line arrangement, then there exists `r : ℕ` with
`2 * r ≤ 𝒜.card - 1`, `exponents (centralOfLineArrangement 𝒜) = {1, r, 𝒜.card - 1 - r}`, and
`totalTjurinaNumber 𝒜 = (𝒜.card - 1) * (𝒜.card - 1 - r) + r ^ 2`. -/
theorem exists_exponent_totalTjurinaNumber_eq_of_isFreeLineArrangement
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hne : 𝒜.Nonempty) (hfree : IsFreeLineArrangement 𝒜) :
    ∃ r : ℕ, 2 * r ≤ 𝒜.card - 1 ∧
      exponents (centralOfLineArrangement 𝒜) = {1, r, 𝒜.card - 1 - r} ∧
      totalTjurinaNumber 𝒜 = (𝒜.card - 1) * (𝒜.card - 1 - r) + r ^ 2 := by
  have hfreeC := (isFreeLineArrangement_iff _).mp hfree
  have hneC : (centralOfLineArrangement 𝒜).Nonempty :=
    Finset.card_pos.mp (by rw [card_centralOfLineArrangement h𝒜]; exact hne.card_pos)
  have hcard : (exponents (centralOfLineArrangement 𝒜)).card = 3 := by
    rw [hfreeC.card_exponents, Module.finrank_fin_fun]
  have hsum : (exponents (centralOfLineArrangement 𝒜)).sum = 𝒜.card := by
    rw [hfreeC.sum_exponents, card_centralOfLineArrangement h𝒜]
  obtain ⟨E, hE⟩ := Multiset.exists_cons_of_mem (hfreeC.one_mem_exponents_of_nonempty hneC)
  have hcardE : E.card = 2 := by rw [hE, Multiset.card_cons] at hcard; omega
  obtain ⟨a, E₁, hE₁, hcardE₁⟩ := Multiset.card_eq_succ_iff.mp hcardE
  obtain ⟨b, E₂, hE₂, hcardE₂⟩ := Multiset.card_eq_succ_iff.mp hcardE₁
  have hexp_ab : exponents (centralOfLineArrangement 𝒜) = {1, a, b} := by
    rw [hE, ← hE₁, ← hE₂, Multiset.card_eq_zero.mp hcardE₂]; rfl
  have hab : a + b = 𝒜.card - 1 := by
    rw [hexp_ab] at hsum; change 1 + (a + (b + 0)) = 𝒜.card at hsum; omega
  have hexp_min : exponents (centralOfLineArrangement 𝒜) = {1, min a b, 𝒜.card - 1 - min a b} := by
    by_cases hle : a ≤ b
    · rw [min_eq_left hle, show 𝒜.card - 1 - a = b by omega, hexp_ab]
    · rw [min_eq_right (le_of_not_ge hle), show 𝒜.card - 1 - b = a by omega, hexp_ab]
      change (1 ::ₘ a ::ₘ b ::ₘ 0 : Multiset ℕ) = 1 ::ₘ b ::ₘ a ::ₘ 0
      rw [Multiset.cons_swap a b 0]
  exact ⟨min a b, by omega, hexp_min,
    totalTjurinaNumber_eq_of_exponents_nat h𝒜 hfree (by omega) hexp_min⟩

end Tjurina

/-! ### Part 4: Exact weight-`1` log-surface Chern number identities -/

section ChernWeightOne

variable {K : Type*} [Field K]

/-- Exact formula for the log-surface self-intersection `c₁²(U_𝒜) = blownUpC1Sq 𝒜 1`:
`blownUpC1Sq 𝒜 1 = 9 - 5 |𝒜| + ∑_{k=2}^{|𝒜|} (3k - 4) t_k(𝒜)`. -/
theorem blownUpC1Sq_one_eq {𝒜 : Finset (Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    blownUpC1Sq 𝒜 1 =
      9 - 5 * (𝒜.card : ℚ) +
        ∑ k ∈ Finset.Icc 2 𝒜.card, (3 * (k : ℚ) - 4) * (concurrencyCount 𝒜 k : ℚ) := by
  rw [blownUpC1Sq_eq_sum]
  have hpair := sum_sq_sub_mul_concurrencyCount h𝒜
  have hdrop : ∀ k ∈ Finset.Icc 2 𝒜.card, localChernDrop k 1 = ((k : ℚ) - 2) ^ 2 := fun k hk ↦ by
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [localChernDrop_def, mul_one]; split_ifs with hle
    · rw [show (k : ℚ) = 2 from le_antisymm hle (by exact_mod_cast hk2)]; ring
    · rfl
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [hdrop k hk]]
  have hdiff :
      ∑ k ∈ Finset.Icc 2 𝒜.card, ((k : ℚ) ^ 2 - (k : ℚ)) * (concurrencyCount 𝒜 k : ℚ) -
        ∑ k ∈ Finset.Icc 2 𝒜.card, ((k : ℚ) - 2) ^ 2 * (concurrencyCount 𝒜 k : ℚ) =
      ∑ k ∈ Finset.Icc 2 𝒜.card, (3 * (k : ℚ) - 4) * (concurrencyCount 𝒜 k : ℚ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpair] at hdiff; linarith

/-- Exact formula for the log-surface Euler number `c₂(U_𝒜) = orbifoldEulerNumber 𝒜 1`:
`orbifoldEulerNumber 𝒜 1 = 3 - 2 |𝒜| + ∑_{k=2}^{|𝒜|} (k - 1) t_k(𝒜)`. -/
theorem orbifoldEulerNumber_one_eq (𝒜 : Finset (Subspace K (Fin 3 → K))) :
    orbifoldEulerNumber 𝒜 1 =
      3 - 2 * (𝒜.card : ℚ) +
        ∑ k ∈ Finset.Icc 2 𝒜.card, ((k : ℚ) - 1) * (concurrencyCount 𝒜 k : ℚ) := by
  rw [orbifoldEulerNumber_def, mul_one]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [one_mul, localOrbifoldEuler_def, mul_one]; split_ifs with hle
  · rw [show (k : ℚ) = 2 from le_antisymm hle (by exact_mod_cast hk2)]; ring
  · ring

/-- Bridge relating `orbifoldEulerNumber 𝒜 1` directly to `totalTjurinaNumber 𝒜`:
`orbifoldEulerNumber 𝒜 1 = |𝒜|² - 3|𝒜| + 3 - τ(𝒜)`. -/
theorem orbifoldEulerNumber_one_eq_sub_totalTjurinaNumber
    {𝒜 : Finset (Subspace K (Fin 3 → K))} (h𝒜 : IsProjectiveLineArrangement 𝒜) :
    orbifoldEulerNumber 𝒜 1 =
      (𝒜.card : ℚ) ^ 2 - 3 * (𝒜.card : ℚ) + 3 - (totalTjurinaNumber 𝒜 : ℚ) := by
  rw [orbifoldEulerNumber_one_eq]
  have hcast := congrArg (Nat.cast (R := ℚ)) (card_mul_pred_eq_totalTjurinaNumber_add_sum h𝒜)
  push_cast at hcast
  have hcard : ((𝒜.card * (𝒜.card - 1) : ℕ) : ℚ) = (𝒜.card : ℚ) ^ 2 - (𝒜.card : ℚ) := by
    cases 𝒜.card <;> [simp; (push_cast; ring)]
  have hsum : ∑ k ∈ Finset.Icc 2 𝒜.card, (((k - 1 : ℕ) : ℚ) * (concurrencyCount 𝒜 k : ℚ)) =
      ∑ k ∈ Finset.Icc 2 𝒜.card, ((k : ℚ) - 1) * (concurrencyCount 𝒜 k : ℚ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Nat.cast_sub (le_trans (by decide) (Finset.mem_Icc.mp hk).1), Nat.cast_one]
  push_cast at hcard; linarith

end ChernWeightOne

/-! ### Part 5: Positive and negative witnesses over `ℚ` -/

section Witnesses

private noncomputable def qPt100 : ℙ ℚ (Fin 3 → ℚ) :=
  mk ℚ ![1, 0, 0] (by intro h; simpa using congr_fun h 0)

private noncomputable def qPt010 : ℙ ℚ (Fin 3 → ℚ) :=
  mk ℚ ![0, 1, 0] (by intro h; simpa using congr_fun h 1)

private noncomputable def qPt001 : ℙ ℚ (Fin 3 → ℚ) :=
  mk ℚ ![0, 0, 1] (by intro h; simpa using congr_fun h 2)

private noncomputable def qPt111 : ℙ ℚ (Fin 3 → ℚ) :=
  mk ℚ ![1, 1, 1] (by intro h; simpa using congr_fun h 0)

private lemma qPt_ne_of_det2 {u v : Fin 3 → ℚ} {hu : u ≠ 0} {hv : v ≠ 0} (i j : Fin 3)
    (hd : u i * v j ≠ u j * v i) : mk ℚ u hu ≠ mk ℚ v hv := fun h ↦ by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℚ u v hu hv).mp h
  have hi := congr_fun hc i; have hj := congr_fun hc j
  simp only [Pi.smul_apply, smul_eq_mul] at hi hj
  exact hd (by linear_combination -v j * hi + v i * hj)

private lemma qPt_pairwise_ne :
    qPt100 ≠ qPt010 ∧ qPt100 ≠ qPt001 ∧ qPt100 ≠ qPt111 ∧
      qPt010 ≠ qPt001 ∧ qPt010 ≠ qPt111 ∧ qPt001 ≠ qPt111 :=
  ⟨qPt_ne_of_det2 0 1 (by norm_num), qPt_ne_of_det2 0 2 (by norm_num),
   qPt_ne_of_det2 0 1 (by norm_num), qPt_ne_of_det2 1 2 (by norm_num),
   qPt_ne_of_det2 0 1 (by norm_num), qPt_ne_of_det2 0 2 (by norm_num)⟩

private lemma mem_dualLine_qPt_iff {v : Fin 3 → ℚ} (hv : v ≠ 0) :
    (qPt100 ∈ dualLine (mk ℚ v hv) ↔ v 0 = 0) ∧ (qPt010 ∈ dualLine (mk ℚ v hv) ↔ v 1 = 0) ∧
    (qPt001 ∈ dualLine (mk ℚ v hv) ↔ v 2 = 0) ∧
    (qPt111 ∈ dualLine (mk ℚ v hv) ↔ v 0 + v 1 + v 2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [qPt100, qPt010, qPt001, qPt111, mem_dualLine_iff, orthogonal_mk, dotProduct,
      Fin.sum_univ_three]

private lemma totalTjurinaNumber_of_le_two {𝒜 : Finset (Subspace ℚ (Fin 3 → ℚ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜)
    (hle2 : ∀ p : ℙ ℚ (Fin 3 → ℚ), pointMultiplicity 𝒜 p ≤ 2) :
    totalTjurinaNumber 𝒜 = 𝒜.card.choose 2 := by
  have h1 := card_mul_pred_eq_totalTjurinaNumber_add_sum h𝒜
  have h2 : totalTjurinaNumber 𝒜 = ∑ k ∈ Finset.Icc 2 𝒜.card, (k - 1) * concurrencyCount 𝒜 k := by
    rw [totalTjurinaNumber_eq_sum_concurrencyCount]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    by_cases heq2 : k = 2
    · subst heq2; simp
    · have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hzero : concurrencyCount 𝒜 k = 0 := by
        rw [concurrencyCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ _; have := hle2 p; omega
      simp [hzero]
  rw [Nat.choose_two_right]; omega

/-- **Positive witness** (under standard Lean axioms): the coordinate triangle in `ℙ ℚ (Fin 3 → ℚ)`
is a free projective line arrangement of `3` lines with exponents `{1, 1, 1}`, total Tjurina number
`3`, and vanishing weight-`1` Chern numbers `blownUpC1Sq 𝒜 1 = 0` and
`orbifoldEulerNumber 𝒜 1 = 0`. -/
theorem exists_free_triangle_planeTjurina_witness :
    ∃ 𝒜 : Finset (Subspace ℚ (Fin 3 → ℚ)),
      IsProjectiveLineArrangement 𝒜 ∧ 𝒜.card = 3 ∧ IsFreeLineArrangement 𝒜 ∧
        exponents (centralOfLineArrangement 𝒜) = {1, 1, 1} ∧ totalTjurinaNumber 𝒜 = 3 ∧
        blownUpC1Sq 𝒜 1 = 0 ∧ orbifoldEulerNumber 𝒜 1 = 0 := by
  classical
  obtain ⟨h01, h02, _, h12, _, _⟩ := qPt_pairwise_ne
  let S : Finset (ℙ ℚ (Fin 3 → ℚ)) := {qPt100, qPt010, qPt001}
  let 𝒜 := dualLineArrangement S
  have h𝒜 := isProjectiveLineArrangement_dualLineArrangement S
  have hcard : 𝒜.card = 3 := by
    rw [card_dualLineArrangement]; simp [S, Finset.card_insert_of_notMem, h01, h02, h12]
  have hle2 : ∀ p : ℙ ℚ (Fin 3 → ℚ), pointMultiplicity 𝒜 p ≤ 2 := fun p ↦ by
    induction p using ind with | h v hv =>
    rw [pointMultiplicity_dualLineArrangement, projPointCount_def, Finset.card_eq_sum_ones,
      Finset.sum_filter, Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp only [mem_dualLine_qPt_iff hv]; split_ifs with h0 h1 h2
    all_goals first | omega | (exfalso; apply hv; funext i; fin_cases i <;> simp_all)
  have hproj_ne : ∀ i : Fin 3,
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) i : Dual ℚ (Fin 3 → ℚ)) ≠ 0 :=
    fun i h ↦ by simpa using LinearMap.congr_fun h (Pi.single i (1 : ℚ))
  let H : Fin 3 → ℙ ℚ (Dual ℚ (Fin 3 → ℚ)) :=
    fun i ↦ mk ℚ (LinearMap.proj (R := ℚ) i) (hproj_ne i)
  have hAeq : centralOfLineArrangement 𝒜 = {H 0, H 1, H 2} := by
    ext P; rw [mem_centralOfLineArrangement_iff h𝒜]
    simp only [dualLineArrangement_def, Finset.mem_image, S, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    have hker : ∀ (i : Fin 3) (v : Fin 3 → ℚ) (hv : v ≠ 0), (∀ x : Fin 3 → ℚ, x ⬝ᵥ v = x i) →
        (hyperplane P = (dualLine (mk ℚ v hv)).submodule ↔ P = H i) := fun i v hv hdot ↦ by
      rw [← hyperplane_eq_iff, hyperplane_mk, ← ker_dotDual_eq_submodule_dualLine hv,
        show dotDual v = LinearMap.proj (R := ℚ) i from LinearMap.ext hdot]
    have h0 : hyperplane P = (dualLine qPt100).submodule ↔ P = H 0 :=
      hker 0 ![1, 0, 0] _ (fun x ↦ by simp [dotProduct, Fin.sum_univ_three])
    have h1 : hyperplane P = (dualLine qPt010).submodule ↔ P = H 1 :=
      hker 1 ![0, 1, 0] _ (fun x ↦ by simp [dotProduct, Fin.sum_univ_three])
    have h2 : hyperplane P = (dualLine qPt001).submodule ↔ P = H 2 :=
      hker 2 ![0, 0, 1] _ (fun x ↦ by simp [dotProduct, Fin.sum_univ_three])
    exact ⟨by rintro ⟨_, rfl | rfl | rfl, hPM⟩; exacts [Or.inl (h0.mp hPM),
        Or.inr (Or.inl (h1.mp hPM)), Or.inr (Or.inr (h2.mp hPM))],
      by rintro (hP0 | hP1 | hP2); exacts [⟨_, Or.inl rfl, h0.mpr hP0⟩,
        ⟨_, Or.inr (Or.inl rfl), h1.mpr hP1⟩, ⟨_, Or.inr (Or.inr rfl), h2.mpr hP2⟩]⟩
  have hfree : IsFreeLineArrangement 𝒜 ∧ exponents (centralOfLineArrangement 𝒜) = {1, 1, 1} := by
    rw [isFreeLineArrangement_iff, isFreeCentral_coord_iff, exponents_coord]
    let θ : Fin 3 → Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) :=
      fun j ↦ coordDeriv (fun i ↦ if i = j then MvPolynomial.X j else 0)
    have hθ_apply : ∀ j i : Fin 3, θ j (MvPolynomial.X i) =
        if i = j then MvPolynomial.X j else 0 := fun j i ↦ coordDeriv_X _ i
    have hθd : ∀ j : Fin 3, θ j ∈ logDerSubmodule (centralOfLineArrangement 𝒜) ∧
        IsHomogeneousDeriv (θ j) 1 := fun j ↦ by
      refine ⟨?_, ?_⟩
      · rw [mem_logDerSubmodule_iff]; intro P hP
        rw [hAeq] at hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl | rfl <;>
          (rw [← dvd_deriv_linearPoly_iff_of_mk_eq (hproj_ne _) rfl, linearPoly_proj,
            hθ_apply]; split_ifs with h <;> simp [h])
      · rw [isHomogeneousDeriv_iff]; intro i; rw [hθ_apply]; split_ifs
        · exact MvPolynomial.isHomogeneous_X ℚ j
        · exact MvPolynomial.isHomogeneous_zero (Fin 3) ℚ 1
    have hdet_eq : (saitoMatrix θ).det =
        MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2 := by
      rw [Matrix.det_fin_three]; simp [saitoMatrix_apply, hθ_apply]
    have hneH : ∀ i j : Fin 3, i ≠ j → H i ≠ H j := fun i j hij heq ↦ by
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℚ _ _ (hproj_ne i) (hproj_ne j)).mp heq
      have h0 := LinearMap.congr_fun hc (Pi.single i (1 : ℚ))
      have h1 := LinearMap.congr_fun hc (Pi.single j (1 : ℚ)); simp [hij.symm] at h0 h1
    have hQ_assoc : Associated (definingPoly (centralOfLineArrangement 𝒜))
        (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2) := by
      rw [hAeq, definingPoly_insert (by simp [hneH 0 1 (by decide), hneH 0 2 (by decide)]),
        definingPoly_insert (by simp [hneH 1 2 (by decide)]), definingPoly_def,
        Finset.prod_singleton]
      have ha : ∀ i : Fin 3, Associated (linearPoly (H i).rep) (MvPolynomial.X i) := fun i ↦ by
        rw [← linearPoly_proj (K := ℚ) i,
          associated_linearPoly_iff (H i).rep_ne_zero (hproj_ne i), Projectivization.mk_rep]
      rw [mul_assoc]; exact (ha 0).mul_mul ((ha 1).mul_mul (ha 2))
    have hdet : Associated (saitoMatrix θ).det (definingPoly (centralOfLineArrangement 𝒜)) :=
      hdet_eq.symm ▸ hQ_assoc.symm
    exact ⟨(isFreeCoord_def _).mpr ⟨θ, fun _ ↦ 1, hθd, hdet⟩,
      by rw [coordExponents_eq_of_saito hθd hdet]; decide⟩
  have htau : totalTjurinaNumber 𝒜 = 3 := by
    rw [totalTjurinaNumber_of_le_two h𝒜 hle2, hcard]; decide
  have hc2 : orbifoldEulerNumber 𝒜 1 = 0 := by
    rw [orbifoldEulerNumber_one_eq_sub_totalTjurinaNumber h𝒜, hcard, htau]; norm_num
  have hc1 : blownUpC1Sq 𝒜 1 = 0 := by
    have hsub := three_mul_orbifoldEulerNumber_sub_blownUpC1Sq_of_le_two h𝒜 hle2 (le_refl 1)
    rw [hcard, hc2] at hsub; norm_num at hsub; linarith
  exact ⟨𝒜, h𝒜, hcard, hfree.1, hfree.2, htau, hc1, hc2⟩

/-- **Negative witness** (under standard Lean axioms): the four generic lines
`{x₀ = 0, x₁ = 0, x₂ = 0, x₀ + x₁ + x₂ = 0}` in `ℙ ℚ (Fin 3 → ℚ)` form a projective line
arrangement of cardinality `4` that is **not** free (`¬ IsFreeLineArrangement 𝒜`) and has total
Tjurina number `6`. -/
theorem exists_nonfree_quadrangle_planeTjurina_witness :
    ∃ 𝒜 : Finset (Subspace ℚ (Fin 3 → ℚ)),
      IsProjectiveLineArrangement 𝒜 ∧ 𝒜.card = 4 ∧ ¬ IsFreeLineArrangement 𝒜 ∧
        totalTjurinaNumber 𝒜 = 6 := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := qPt_pairwise_ne
  let S : Finset (ℙ ℚ (Fin 3 → ℚ)) := {qPt100, qPt010, qPt001, qPt111}
  let 𝒜 := dualLineArrangement S
  have h𝒜 := isProjectiveLineArrangement_dualLineArrangement S
  have hcard : 𝒜.card = 4 := by
    rw [card_dualLineArrangement]
    simp [S, Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
  have hle2 : ∀ p : ℙ ℚ (Fin 3 → ℚ), pointMultiplicity 𝒜 p ≤ 2 := fun p ↦ by
    induction p using ind with | h v hv =>
    rw [pointMultiplicity_dualLineArrangement, projPointCount_def, Finset.card_eq_sum_ones,
      Finset.sum_filter, Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp only [mem_dualLine_qPt_iff hv]; split_ifs with h0 h1 h2 h3
    all_goals first | omega | (exfalso; apply hv; funext i; fin_cases i <;> simp_all)
  have htau : totalTjurinaNumber 𝒜 = 6 := by
    rw [totalTjurinaNumber_of_le_two h𝒜 hle2, hcard]; decide
  have hnotfree : ¬ IsFreeLineArrangement 𝒜 := fun hfree ↦ by
    have hne : 𝒜.Nonempty := Finset.card_pos.mp (by rw [hcard]; decide)
    obtain ⟨r, h2r, _, htau_eq⟩ :=
      exists_exponent_totalTjurinaNumber_eq_of_isFreeLineArrangement h𝒜 hne hfree
    rw [hcard] at h2r; rw [hcard, htau] at htau_eq
    have hr1 : r ≤ 1 := by omega
    interval_cases r <;> omega
  exact ⟨𝒜, h𝒜, hcard, hnotfree, htau⟩

end Witnesses

end Projectivization
