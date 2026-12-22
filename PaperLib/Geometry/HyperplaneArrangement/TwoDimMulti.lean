/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Multiarrangement

import PaperLib.Geometry.HyperplaneArrangement.DimensionTwo

/-!
# Two-Dimensional Multiarrangements: Ziegler Freeness, Step Laws, and Half-Degree Criterion

Develops the structure theory of central multiarrangements `(A, k)` in two-dimensional vector
spaces `V` over an arbitrary field `K`, building on the canonical Ziegler freeness and
single-hyperplane step results in `PaperLib.Geometry.HyperplaneArrangement.DimensionTwo`:

1. **Ziegler's freeness theorem and homogeneous bases**: coordinate and coordinate-free freeness
   (`isFreeMultiCoord_fin2`, `isFreeMultiCentral_of_dim_two`, delegating to `DimensionTwo`) and
   explicit homogeneous Saito bases `(θ₀, θ₁)` of degrees `(d₀, d₁)` summing to `∑ H ∈ A, k H`.
2. **Exponent difference & single-hyperplane step law**: `multiExponentDiff A k`, invariance
   under linear equivalences (`multiExponentDiff_mapCentral`), parity modulo `2`, the step law
   `abs_multiExponentDiff_sub_add_single_eq_one` under adding or subtracting `δ_H`, and the
   minimal-degree derivation characterization (`min_deg_le_iff_exists_deriv_fin2`,
   `two_le_multiExponentDiff_iff_exists_deriv`, `multiExponentDiff_eq_zero_iff_not_exists_deriv`).

## Main declarations

* `isFreeMultiCoord_fin2`, `isFreeMultiCentral_of_dim_two`,
  `exists_homogeneous_basis_fin2`, `exists_homogeneous_basis_of_finrank_eq_two`.
* `multiExponentDiff`, `multiExponentDiff_def`, `multiExponentDiff_eq_of_degrees`,
  `multiExponentDiff_mapCentral`, `multiExponentDiff_add_mod_two_eq_sum`, `singleMulti`,
  `singleMulti_def`, `abs_multiExponentDiff_sub_add_single_eq_one`,
  `multiExponentDiff_add_single_eq_one_of_eq_zero`,
  `multiExponentDiff_sub_single_eq_one_of_eq_zero`, `min_deg_le_iff_exists_deriv_fin2`,
  `two_le_multiExponentDiff_iff_exists_deriv`, `multiExponentDiff_eq_zero_iff_not_exists_deriv`.

## References

* Shota Maehara, *Exponents of $2$-multiarrangements and Wakefield--Yuzvinsky matrices*,
  arXiv:2509.16569 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open MvPolynomial (X)
open Module (Dual finrank)

/-! ### 1. Ziegler's Freeness Theorem and Exponent Difference in Dimension Two -/

section TwoDimFreeness

variable {K V : Type*} [Field K]

/-- Every central multiarrangement `(A, k)` in `Fin 2 → K` is free, with homogeneous basis
degrees summing to `∑ H ∈ A, k H`. -/
theorem isFreeMultiCoord_fin2 (A : Finset (ℙ K (Dual K (Fin 2 → K))))
    (k : ℙ K (Dual K (Fin 2 → K)) → ℕ) : IsFreeMultiCoord A k :=
  isFreeMultiCoord_fin_two A k

/-- **Ziegler's theorem** (coordinate-free): every central multiarrangement `(A, k)` in a
`2`-dimensional vector space over an arbitrary field `K` is free. -/
theorem isFreeMultiCentral_of_dim_two [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsFreeMultiCentral A k :=
  isFreeMultiCentral_of_finrank_eq_two hdim A k

/-- Any central multiarrangement `(A, k)` in a `2`-dimensional space admits a homogeneous basis
`(θ₀, θ₁)` of `logDerMultiSubmodule` in `Fin 2 → K` of degrees `(d₀, d₁)` with
`d₀ + d₁ = ∑ H ∈ A, k H`. -/
theorem exists_homogeneous_basis_fin2 (A : Finset (ℙ K (Dual K (Fin 2 → K))))
    (k : ℙ K (Dual K (Fin 2 → K)) → ℕ) :
    ∃ (θ : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      (d : Fin 2 → ℕ),
      (∀ j, θ j ∈ logDerMultiSubmodule A k ∧ IsHomogeneousDeriv (θ j) (d j)) ∧
      Associated (saitoMatrix θ).det (multiDefiningPoly A k) ∧
      d 0 + d 1 = ∑ H ∈ A, k H := by
  obtain ⟨θ, d, hθd, hdet⟩ := (isFreeMultiCoord_def A k).mp (isFreeMultiCoord_fin2 A k)
  have hsum := ((associated_det_saitoMatrix_iff_of_homogeneous_multi
    (fun j ↦ (hθd j).1) (fun j ↦ (hθd j).2)).mp hdet).2
  rw [Fin.sum_univ_two] at hsum
  exact ⟨θ, d, hθd, hdet, hsum⟩

/-- Coordinate-free existence of a homogeneous basis `(θ₀, θ₁)` of `logDerMultiSubmodule` along
any linear equivalence `e : V ≃ₗ[K] (Fin 2 → K)`. -/
theorem exists_homogeneous_basis_of_finrank_eq_two [AddCommGroup V] [Module K V]
    [Module.Finite K V] (e : V ≃ₗ[K] (Fin 2 → K))
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    ∃ (θ : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      (d : Fin 2 → ℕ),
      (∀ j, θ j ∈ logDerMultiSubmodule (mapCentral e A) (k ∘ mapDual e.symm) ∧
        IsHomogeneousDeriv (θ j) (d j)) ∧
      Associated (saitoMatrix θ).det
        (multiDefiningPoly (mapCentral e A) (k ∘ mapDual e.symm)) ∧
      multiExponents A k = Finset.univ.val.map d ∧
      d 0 + d 1 = ∑ H ∈ A, k H := by
  obtain ⟨θ, d, hθd, hdet, hsum⟩ :=
    exists_homogeneous_basis_fin2 (mapCentral e A) (k ∘ mapDual e.symm)
  have hexp := multiExponents_eq_of_saitoBasis e hθd hdet
  have hsumA : ∑ H' ∈ mapCentral e A, (k ∘ mapDual e.symm) H' = ∑ H ∈ A, k H := by
    rw [mapCentral_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    change k ((mapDual e.symm) ((mapDual e) H)) = k H
    rw [← mapDual_symm, Equiv.symm_apply_apply]
  exact ⟨θ, d, hθd, hdet, hexp, hsum.trans hsumA⟩

end TwoDimFreeness

/-! ### 2. Exponent Difference and Single-Hyperplane Step Law -/

section ExponentDiff

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The exponent difference `Δ(A, k) = |d₀ - d₁|` of a central multiarrangement `(A, k)` in a
`2`-dimensional vector space (defined canonically via `√((sum)^2 - 4 * prod)` on `multiExponents`,
and `0` outside dimension `2`). -/
@[expose] noncomputable def multiExponentDiff [Module.Finite K V] (A : Finset (ℙ K (Dual K V)))
    (k : ℙ K (Dual K V) → ℕ) : ℕ :=
  Nat.sqrt ((multiExponents A k).sum ^ 2 - 4 * (multiExponents A k).prod)

theorem multiExponentDiff_def [Module.Finite K V] (A : Finset (ℙ K (Dual K V)))
    (k : ℙ K (Dual K V) → ℕ) :
    multiExponentDiff A k =
      Nat.sqrt ((multiExponents A k).sum ^ 2 - 4 * (multiExponents A k).prod) :=
  rfl

/-- If `multiExponents A k = {d₀, d₁}`, then `multiExponentDiff A k = |d₀ - d₁|`. -/
theorem multiExponentDiff_eq_of_degrees [Module.Finite K V] {A : Finset (ℙ K (Dual K V))}
    {k : ℙ K (Dual K V) → ℕ} {d : Fin 2 → ℕ} (hexp : multiExponents A k = Finset.univ.val.map d) :
    multiExponentDiff A k = if d 0 ≤ d 1 then d 1 - d 0 else d 0 - d 1 := by
  have hsum : (multiExponents A k).sum = d 0 + d 1 := by
    rw [hexp, ← Finset.sum_eq_multiset_sum, Fin.sum_univ_two]
  have hprod : (multiExponents A k).prod = d 0 * d 1 := by
    rw [hexp, ← Finset.prod_eq_multiset_prod, Fin.prod_univ_two]
  rw [multiExponentDiff_def, hsum, hprod]
  split_ifs with h
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    rw [ht]
    have heq : (d 0 + (d 0 + t)) ^ 2 - 4 * (d 0 * (d 0 + t)) = t * t := by
      have h1 : (d 0 + (d 0 + t)) ^ 2 = 4 * (d 0 * (d 0 + t)) + t * t := by ring
      omega
    rw [heq, Nat.sqrt_eq]; omega
  · have h' : d 1 ≤ d 0 := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h'
    rw [ht]
    have heq : (d 1 + t + d 1) ^ 2 - 4 * ((d 1 + t) * d 1) = t * t := by
      have h1 : (d 1 + t + d 1) ^ 2 = 4 * ((d 1 + t) * d 1) + t * t := by ring
      omega
    rw [heq, Nat.sqrt_eq]; omega

/-- `multiExponentDiff` is invariant under linear equivalences. -/
theorem multiExponentDiff_mapCentral [Module.Finite K V] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
    (k : ℙ K (Dual K V) → ℕ) :
    multiExponentDiff (mapCentral e A) (k ∘ mapDual e.symm) = multiExponentDiff A k := by
  simp only [multiExponentDiff_def, multiExponents_mapCentral]

/-- Over a `2`-dimensional space, `multiExponentDiff A k ≡ ∑ H ∈ A, k H (mod 2)`. -/
theorem multiExponentDiff_add_mod_two_eq_sum [Module.Finite K V] (hdim : finrank K V = 2)
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    multiExponentDiff A k % 2 = (∑ H ∈ A, k H) % 2 := by
  let e : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  obtain ⟨_, d, _, _, hexp, hsum⟩ := exists_homogeneous_basis_of_finrank_eq_two e A k
  rw [multiExponentDiff_eq_of_degrees hexp, ← hsum]
  split_ifs with h <;> omega

/-- Dirac multiplicity `δ_H` assigning `1` to `H` and `0` elsewhere. -/
@[expose] def singleMulti (H : ℙ K (Dual K V)) [DecidableEq (ℙ K (Dual K V))]
    (H' : ℙ K (Dual K V)) : ℕ :=
  if H' = H then 1 else 0

theorem singleMulti_def (H H' : ℙ K (Dual K V)) [DecidableEq (ℙ K (Dual K V))] :
    singleMulti H H' = if H' = H then 1 else 0 :=
  rfl

private lemma exists_add_single_step_coord
    [DecidableEq (ℙ K (Dual K (Fin 2 → K)))]
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    {H : ℙ K (Dual K (Fin 2 → K))} (hH : H ∈ A) :
    ∃ (d d' : Fin 2 → ℕ),
      multiExponents A k = Finset.univ.val.map d ∧
      multiExponents A (k + singleMulti H) = Finset.univ.val.map d' ∧
      ((d' 0 = d 0 + 1 ∧ d' 1 = d 1) ∨ (d' 0 = d 0 ∧ d' 1 = d 1 + 1)) := by
  obtain ⟨θ, d, hθd, hdet, _⟩ := exists_homogeneous_basis_fin2 A k
  obtain ⟨θ', d', hθ'd, hdet', hdeg'⟩ :=
    exists_saitoBasis_update_succ_fin_two A k hH hθd hdet
  have hupd : Function.update k H (k H + 1) = k + singleMulti H := by
    ext J
    by_cases hJH : J = H
    · subst hJH; simp [singleMulti]
    · simp [singleMulti, hJH]
  have hθ'd_upd : ∀ j, θ' j ∈ logDerMultiSubmodule A (k + singleMulti H) ∧
      IsHomogeneousDeriv (θ' j) (d' j) := fun j ↦ by
    rw [← hupd]; exact hθ'd j
  have hdet'_upd : Associated (saitoMatrix θ').det (multiDefiningPoly A (k + singleMulti H)) := by
    rw [← hupd]; exact hdet'
  have h1 : multiExponents A k = Finset.univ.val.map d :=
    multiExponents_eq_of_saitoBasis (LinearEquiv.refl K (Fin 2 → K))
      (θ := θ) (d := d)
      (fun j ↦ by simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hθd j)
      (by simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hdet)
  have h2 : multiExponents A (k + singleMulti H) = Finset.univ.val.map d' :=
    multiExponents_eq_of_saitoBasis (LinearEquiv.refl K (Fin 2 → K))
      (θ := θ') (d := d')
      (fun j ↦ by
        simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hθ'd_upd j)
      (by simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hdet'_upd)
  exact ⟨d, d', h1, h2, hdeg'⟩

/-- **Single-hyperplane step law**: adding `δ_H` for `H ∈ A` changes `multiExponentDiff A k` by
exactly `1`. -/
theorem abs_multiExponentDiff_sub_add_single_eq_one [Module.Finite K V]
    (hdim : finrank K V = 2) (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ)
    [DecidableEq (ℙ K (Dual K V))] {H : ℙ K (Dual K V)} (hH : H ∈ A) :
    ((multiExponentDiff A (k + singleMulti H) : ℤ) - (multiExponentDiff A k : ℤ) = 1) ∨
      ((multiExponentDiff A k : ℤ) - (multiExponentDiff A (k + singleMulti H) : ℤ) = 1) := by
  classical
  let e : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  have hH' : mapDual e H ∈ mapCentral e A := (mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩
  obtain ⟨d, d', hd, hd', hstep⟩ :=
    exists_add_single_step_coord (mapCentral e A) (k ∘ mapDual e.symm) hH'
  have hcomp : (k + singleMulti H) ∘ mapDual e.symm =
      (k ∘ mapDual e.symm) + singleMulti (mapDual e H) := by
    ext J
    simp only [Function.comp_apply, Pi.add_apply, singleMulti]
    by_cases hJ : J = mapDual e H
    · subst hJ; have : mapDual e.symm (mapDual e H) = H := by simp [← mapDual_symm]
      simp [this]
    · have hne : mapDual e.symm J ≠ H := fun h ↦ hJ (by
        rw [← h, ← mapDual_symm, Equiv.apply_symm_apply])
      simp [hJ, hne]
  have hdiff1 : multiExponentDiff A k =
      if d 0 ≤ d 1 then d 1 - d 0 else d 0 - d 1 := by
    rw [← multiExponentDiff_mapCentral e A k]
    exact multiExponentDiff_eq_of_degrees hd
  have hdiff2 : multiExponentDiff A (k + singleMulti H) =
      if d' 0 ≤ d' 1 then d' 1 - d' 0 else d' 0 - d' 1 := by
    rw [← multiExponentDiff_mapCentral e A (k + singleMulti H), hcomp]
    exact multiExponentDiff_eq_of_degrees hd'
  rw [hdiff1, hdiff2]
  rcases hstep with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
    split_ifs with ha hb <;> omega
  · rw [h0, h1]
    split_ifs with ha hb <;> omega

/-- When `multiExponentDiff A k = 0`, adding `δ_H` yields `multiExponentDiff A (k + δ_H) = 1`. -/
theorem multiExponentDiff_add_single_eq_one_of_eq_zero [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    {H : ℙ K (Dual K V)} [DecidableEq (ℙ K (Dual K V))] (hH : H ∈ A)
    (h0 : multiExponentDiff A k = 0) :
    multiExponentDiff A (k + singleMulti H) = 1 := by
  rcases abs_multiExponentDiff_sub_add_single_eq_one hdim A k hH with h | h <;> omega

/-- When `multiExponentDiff A k = 0` and `1 ≤ k H` with `H ∈ A`, subtracting `δ_H` yields
`multiExponentDiff A (fun J ↦ if J = H then k J - 1 else k J) = 1`. -/
theorem multiExponentDiff_sub_single_eq_one_of_eq_zero [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    {H : ℙ K (Dual K V)} [DecidableEq (ℙ K (Dual K V))] (hH : H ∈ A) (hkH : 1 ≤ k H)
    (h0 : multiExponentDiff A k = 0) :
    multiExponentDiff A (fun J ↦ if J = H then k J - 1 else k J) = 1 := by
  let k' : ℙ K (Dual K V) → ℕ := fun J ↦ if J = H then k J - 1 else k J
  have hk_eq : k' + singleMulti H = k := by
    ext J
    by_cases hJ : J = H
    · subst hJ
      change k' J + singleMulti J J = k J
      simp only [k', singleMulti, ↓reduceIte]
      exact Nat.sub_add_cancel hkH
    · change k' J + singleMulti H J = k J
      simp only [k', singleMulti, hJ, ↓reduceIte, add_zero]
  have hstep := abs_multiExponentDiff_sub_add_single_eq_one hdim A k' hH
  rw [hk_eq, h0] at hstep
  rcases hstep with h | h
  · exfalso; omega
  · exact Nat.cast_injective (show (multiExponentDiff A k' : ℤ) = (1 : ℤ) by omega)

/-- For any homogeneous Saito basis `(θ, d)` of `D(A, k)` on `Fin 2 → K`, `min (d 0) (d 1) ≤ e`
holds if and only if `D(A, k)` contains a nonzero homogeneous derivation of degree `e`. -/
theorem min_deg_le_iff_exists_deriv_fin2
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    {θ : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)} {d : Fin 2 → ℕ}
    (hθ : ∀ j, θ j ∈ logDerMultiSubmodule A k ∧ IsHomogeneousDeriv (θ j) (d j))
    (hdet : Associated (saitoMatrix θ).det (multiDefiningPoly A k))
    (e : ℕ) :
    min (d 0) (d 1) ≤ e ↔
      ∃ η ∈ logDerMultiSubmodule A k, η ≠ 0 ∧ IsHomogeneousDeriv η e := by
  have hspan : Submodule.span (MvPolynomial (Fin 2) K) (Set.range θ) =
      logDerMultiSubmodule A k :=
    multi_saito_criterion_span.mpr ⟨fun j ↦ (hθ j).1, hdet⟩
  have hli : LinearIndependent (MvPolynomial (Fin 2) K) θ :=
    linearIndependent_of_det_saitoMatrix_ne_zero fun h0 ↦ multiDefiningPoly_ne_zero A k (by
      obtain ⟨u, hu⟩ := hdet; rw [h0, zero_mul] at hu; exact hu.symm)
  have hθ_ne : ∀ j, θ j ≠ 0 := fun j h0 ↦ hli.ne_zero j h0
  constructor
  · intro hmin
    have hex : ∃ j : Fin 2, d j ≤ e := by
      rcases le_or_gt (d 0) (d 1) with h01 | h10
      · exact ⟨0, by rw [min_eq_left h01] at hmin; exact hmin⟩
      · exact ⟨1, by rw [min_eq_right h10.le] at hmin; exact hmin⟩
    obtain ⟨j, hj⟩ := hex
    refine ⟨(X 0 ^ (e - d j) : MvPolynomial (Fin 2) K) • θ j,
      (logDerMultiSubmodule A k).smul_mem _ (hθ j).1, ?_, ?_⟩
    · intro h0
      have hX0 := congrArg (fun D ↦ D (X 0)) h0
      have hX1 := congrArg (fun D ↦ D (X 1)) h0
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply,
        mul_eq_zero, pow_eq_zero_iff', MvPolynomial.X_ne_zero, false_and, false_or] at hX0 hX1
      exact hθ_ne j (deriv_ext_X fun i ↦ by fin_cases i <;> assumption)
    · have hhomX : (X 0 ^ (e - d j) : MvPolynomial (Fin 2) K).IsHomogeneous (e - d j) := by
        simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow (e - d j)
      simpa [Nat.sub_add_cancel hj] using isHomogeneousDeriv_smul hhomX (hθ j).2
  · rintro ⟨η, hη_mem, hη_ne, hη_hom⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin 2) K)).mp
      (hspan.symm ▸ hη_mem)
    rw [Fin.sum_univ_two] at hc
    by_contra hlt
    have he0 : e < d 0 := by omega
    have he1 : e < d 1 := by omega
    have hcomp_zero : ∀ (j i : Fin 2), e < d j →
        MvPolynomial.homogeneousComponent e (c j * θ j (X i)) = 0 := by
      intro j i hj
      have hsum_c : c j * θ j (X i) =
          ∑ r ∈ Finset.range ((c j).totalDegree + 1),
            MvPolynomial.homogeneousComponent r (c j) * θ j (X i) := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := c j)]
        rw [Finset.sum_mul]
      rw [hsum_c, map_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous r (c j)).mul
          ((isHomogeneousDeriv_iff.mp (hθ j).2) i))]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hzero : ∀ i : Fin 2, η (X i) = 0 := by
      intro i
      have hid := congrArg (MvPolynomial.homogeneousComponent e)
        (congrArg (fun D ↦ D (X i)) hc)
      rw [MvPolynomial.homogeneousComponent_of_mem ((isHomogeneousDeriv_iff.mp hη_hom) i),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, map_add, hcomp_zero 0 i he0, hcomp_zero 1 i he1, add_zero] at hid
      exact hid.symm
    exact hη_ne (deriv_ext_X hzero)

/-- In a `2`-dimensional vector space with `2 ≤ ∑ H ∈ A, k H`, `2 ≤ Δ(A, k)` holds if and only
if there exists a nonzero homogeneous derivation `θ ∈ D(A, k)` of degree `|k| / 2 - 1`. -/
theorem two_le_multiExponentDiff_iff_exists_deriv [Module.Finite K V]
    (e : V ≃ₗ[K] (Fin 2 → K)) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    (hsum2 : 2 ≤ ∑ H ∈ A, k H) :
    2 ≤ multiExponentDiff A k ↔
      ∃ θ ∈ logDerMultiSubmodule (mapCentral e A) (k ∘ mapDual e.symm),
        θ ≠ 0 ∧ IsHomogeneousDeriv θ ((∑ H ∈ A, k H) / 2 - 1) := by
  obtain ⟨θ, d, hθd, hdet, hexp, hsum⟩ := exists_homogeneous_basis_of_finrank_eq_two e A k
  rw [multiExponentDiff_eq_of_degrees hexp,
    ← min_deg_le_iff_exists_deriv_fin2 (mapCentral e A) (k ∘ mapDual e.symm) hθd hdet
      ((∑ H ∈ A, k H) / 2 - 1)]
  rw [← hsum] at hsum2
  rw [← hsum]
  split_ifs with h <;> omega

/-- When `∑ H ∈ A, k H = 2 * e + 2` is even, `Δ(A, k) = 0` holds if and only if there is no
nonzero homogeneous derivation `θ ∈ D(A, k)` of degree `e`. -/
theorem multiExponentDiff_eq_zero_iff_not_exists_deriv [Module.Finite K V]
    (e_lin : V ≃ₗ[K] (Fin 2 → K)) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    {e : ℕ} (hsum : ∑ H ∈ A, k H = 2 * e + 2) :
    multiExponentDiff A k = 0 ↔
      ¬ ∃ θ ∈ logDerMultiSubmodule (mapCentral e_lin A) (k ∘ mapDual e_lin.symm),
        θ ≠ 0 ∧ IsHomogeneousDeriv θ e := by
  have hmod := multiExponentDiff_add_mod_two_eq_sum (by simpa using e_lin.finrank_eq) A k
  rw [hsum] at hmod
  have htwo := two_le_multiExponentDiff_iff_exists_deriv e_lin (A := A) (k := k) (by omega)
  have heq : (∑ H ∈ A, k H) / 2 - 1 = e := by omega
  rw [heq] at htwo
  rw [← htwo]
  constructor
  · intro h0 hge; omega
  · intro hnot
    have hlt : multiExponentDiff A k < 2 := Nat.lt_of_not_le hnot
    omega

end ExponentDiff

end HyperplaneArrangement
