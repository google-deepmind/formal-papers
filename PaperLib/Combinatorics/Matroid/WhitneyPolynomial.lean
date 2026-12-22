/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.TutteEval
public import PaperLib.Combinatorics.Matroid.TuttePolynomial

/-!
# Whitney Rank Generating Function on Matroids

This module develops Whitney's bivariate rank generating function `Matroid.whitneyPoly` on
matroids, its powerset expansion, isomorphism invariance, dual-corank symmetry, coordinate
translations with `Matroid.tuttePoly`, duality $R_{M^*}(u, v) = R_M(v, u)$, and multiplicativity
across both `Matroid.disjointSum` and `Matroid.sum`.

## Main declarations

* `Matroid.whitneyPoly`, `Matroid.whitneyPoly_def`, `Matroid.whitneyPoly_eq_finsum_powerset`,
  `Matroid.Iso.whitneyPoly_eq`, `Matroid.emptyOn_whitneyPoly`: Whitney rank generating function,
  powerset expansion, isomorphism invariance, and empty-matroid evaluation.
* `Matroid.whitneyPoly_eq_finsum_dual_corank`, `Matroid.tuttePoly_eq_aeval_whitneyPoly`,
  `Matroid.whitneyPoly_eq_aeval_tuttePoly`, `Matroid.dual_whitneyPoly`,
  `Matroid.disjointSum_whitneyPoly`, `Matroid.sum_whitneyPoly`: dual-corank expansion,
  Tutte--Whitney coordinate translations, matroid duality, and direct-sum multiplicativity.

## References

* Graham Farr, Kerri Morgan, *Graph polynomials: some questions on the edge*, arXiv:2406.15746
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Matroid

namespace Matroid

section WhitneyPoly

variable {α β : Type*} {M N : Matroid α}

/-- The bivariate Whitney rank generating function (corank-nullity polynomial)
$R_M(u, v) \in \mathbb{Z}[u, v]$ of a matroid `M`, summing
$u^{\mathrm{corank}_M(A)} v^{\mathrm{nullity}_M(A)}$ over all subsets `A ⊆ M.E`. -/
noncomputable def whitneyPoly (M : Matroid α) : MvPolynomial (Fin 2) ℤ :=
  ∑ᶠ A : {A : Set α // A ⊆ M.E},
    MvPolynomial.X 0 ^ M.corank (A : Set α) * MvPolynomial.X 1 ^ M.nullity (A : Set α)

/-- Unfolded definition of `Matroid.whitneyPoly`. -/
theorem whitneyPoly_def (M : Matroid α) :
    M.whitneyPoly = ∑ᶠ A : {A : Set α // A ⊆ M.E},
      MvPolynomial.X 0 ^ M.corank (A : Set α) * MvPolynomial.X 1 ^ M.nullity (A : Set α) := by rfl

/-- Powerset-finsum expansion of `Matroid.whitneyPoly` over `𝒫 M.E`. -/
theorem whitneyPoly_eq_finsum_powerset (M : Matroid α) :
    M.whitneyPoly =
      ∑ᶠ A ∈ 𝒫 M.E, MvPolynomial.X 0 ^ M.corank A * MvPolynomial.X 1 ^ M.nullity A :=
  M.whitneyPoly_def.trans <| finsum_subtype_eq_finsum_cond
    (f := fun A ↦ MvPolynomial.X 0 ^ M.corank A * MvPolynomial.X 1 ^ M.nullity A) (· ⊆ M.E)

private lemma tuttePoly_eq_finsum_powerset' (M : Matroid α) :
    M.tuttePoly = ∑ᶠ A ∈ 𝒫 M.E,
      (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A :=
  M.tuttePoly_def.trans <| finsum_subtype_eq_finsum_cond
    (f := fun A ↦ (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A)
    (· ⊆ M.E)

private lemma map_finsum_mem_of_finite {γ R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (g : F) {s : Set γ} (hs : s.Finite) (f : γ → R) :
    g (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, g (f x) :=
  (AddMonoidHom.ofClass g).map_finsum_mem f hs

private lemma iso_bijOn_powerset {N : Matroid β} (f : M.Iso N) :
    BijOn f.image (𝒫 M.E) (𝒫 N.E) :=
  ⟨fun _ _ ↦ f.image_subset_ground _,
    fun _ hA _ hB h ↦ by rw [← f.symm_image_image hA, h, f.symm_image_image hB],
    fun B hB ↦ ⟨f.symm.image B, f.symm.image_subset_ground B, f.image_symm_image hB⟩⟩

/-- Isomorphic matroids have identical Whitney rank generating functions. -/
theorem Iso.whitneyPoly_eq {N : Matroid β} (f : M.Iso N) : M.whitneyPoly = N.whitneyPoly := by
  rw [whitneyPoly_eq_finsum_powerset, whitneyPoly_eq_finsum_powerset]
  exact finsum_mem_eq_of_bijOn f.image (iso_bijOn_powerset f) fun A hA ↦ by
    rw [f.corank_image hA, f.nullity_image hA]

/-- The Whitney rank generating function of the empty matroid is `1`. -/
@[simp, grind =]
theorem emptyOn_whitneyPoly : (emptyOn α).whitneyPoly = 1 := by
  rw [whitneyPoly_eq_finsum_powerset, emptyOn_ground, powerset_empty, finsum_mem_singleton,
    ← emptyOn_ground (α := α), corank_ground, emptyOn_ground, nullity_empty, pow_zero, pow_zero,
    mul_one]

/-- Dual-corank expansion of `Matroid.whitneyPoly`: on a finite matroid `M`,
`M.nullity A = M✶.corank (M.E \ A)` for every `A ⊆ M.E`, expressing $R_M(u, v)$ symmetrically in
primal and dual coranks. -/
theorem whitneyPoly_eq_finsum_dual_corank [M.Finite] :
    M.whitneyPoly = ∑ᶠ A ∈ 𝒫 M.E,
      MvPolynomial.X 0 ^ M.corank A * MvPolynomial.X 1 ^ M✶.corank (M.E \ A) := by
  rw [whitneyPoly_eq_finsum_powerset]
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  have hdual := M.dual_corank_eq_nullity_compl (X := M.E \ A) sdiff_subset
  rw [sdiff_sdiff_cancel_left hA] at hdual
  rw [hdual]

/-- Coordinate translation $T_M(x, y) = R_M(x - 1, y - 1)$ on any finite matroid `M`. -/
theorem tuttePoly_eq_aeval_whitneyPoly [M.Finite] :
    M.tuttePoly =
      MvPolynomial.aeval ![MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1] M.whitneyPoly := by
  rw [tuttePoly_eq_finsum_powerset', whitneyPoly_eq_finsum_powerset, map_finsum_mem_of_finite
    (MvPolynomial.aeval ![MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1]) M.ground_finite.powerset]
  exact finsum_mem_congr rfl fun _ _ ↦ by simp

/-- Coordinate translation $R_M(u, v) = T_M(u + 1, v + 1)$ on any finite matroid `M`. -/
theorem whitneyPoly_eq_aeval_tuttePoly [M.Finite] :
    M.whitneyPoly =
      MvPolynomial.aeval ![MvPolynomial.X 0 + 1, MvPolynomial.X 1 + 1] M.tuttePoly := by
  rw [whitneyPoly_eq_finsum_powerset, tuttePoly_eq_finsum_powerset', map_finsum_mem_of_finite
    (MvPolynomial.aeval ![MvPolynomial.X 0 + 1, MvPolynomial.X 1 + 1]) M.ground_finite.powerset]
  exact finsum_mem_congr rfl fun _ _ ↦ by simp

/-- Whitney duality for the rank generating function: $R_{M^*}(u, v) = R_M(v, u)$. -/
theorem dual_whitneyPoly [M.Finite] :
    M✶.whitneyPoly = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) M.whitneyPoly := by
  rw [whitneyPoly_eq_finsum_powerset, whitneyPoly_eq_finsum_powerset, dual_ground,
    map_finsum_mem_of_finite (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1))
      M.ground_finite.powerset]
  refine finsum_mem_eq_of_bijOn (fun A ↦ M.E \ A)
    ⟨fun _ _ ↦ sdiff_subset, fun A hA B hB (h : M.E \ A = M.E \ B) ↦ by
      rw [← sdiff_sdiff_cancel_left hA, h, sdiff_sdiff_cancel_left hB],
      fun B hB ↦ ⟨M.E \ B, sdiff_subset, sdiff_sdiff_cancel_left hB⟩⟩ fun A hA ↦ ?_
  rw [M.dual_corank_eq_nullity_compl hA, M.dual_nullity_eq_corank_compl hA]
  simp only [map_mul, map_pow, MvPolynomial.rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right, mul_comm]

/-- Direct-sum multiplicativity of `Matroid.whitneyPoly` across disjoint ground sets on `α`. -/
@[simp, grind =]
theorem disjointSum_whitneyPoly [M.Finite] [N.Finite] (h : Disjoint M.E N.E) :
    (M.disjointSum N h).whitneyPoly = M.whitneyPoly * N.whitneyPoly := by
  have : (M.disjointSum N h).Finite :=
    ⟨M.disjointSum_ground_eq (N := N) (h := h) ▸ M.ground_finite.union N.ground_finite⟩
  rw [whitneyPoly_eq_aeval_tuttePoly, disjointSum_tuttePoly h, map_mul,
    ← whitneyPoly_eq_aeval_tuttePoly, ← whitneyPoly_eq_aeval_tuttePoly]

/-- Direct-sum multiplicativity of the Whitney rank generating function across `Matroid.sum` on
`α ⊕ β`. -/
@[simp, grind =]
theorem sum_whitneyPoly {M₁ : Matroid α} {M₂ : Matroid β} [M₁.Finite] [M₂.Finite] :
    (M₁.sum M₂).whitneyPoly = M₁.whitneyPoly * M₂.whitneyPoly := by
  rw [whitneyPoly_eq_aeval_tuttePoly, sum_tuttePoly, map_mul,
    ← whitneyPoly_eq_aeval_tuttePoly, ← whitneyPoly_eq_aeval_tuttePoly]

end WhitneyPoly

end Matroid
