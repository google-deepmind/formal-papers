/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.BoxCover
public import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.CompactlySupportedMayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.DisjointUnion
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.MayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.StarConvex
public import TauCeti.Geometry.Manifold.DeRham.Euclidean
public import TauCeti.Geometry.Manifold.DeRham.NormedSpace
public import TauCeti.Geometry.Manifold.DeRham.Integration.Localization

/-!
# Poincaré Duality and Finite-Dimensionality for Finite Unions of Open Boxes

This module proves finite-dimensionality of ordinary and compactly supported de Rham cohomology
and Poincaré duality for arbitrary finite unions of axis-aligned open boxes in `ℝ^N`.

## Main declarations

* `TauCeti.finiteDimensional_deRhamCohomology_listBoxUnion` and
  `TauCeti.finiteDimensional_compactlySupportedDeRhamCohomology_listBoxUnion`: finite-dimensionality
  of `H^k_dR(U)` and `H^k_c(U)` for every finite union of open boxes `U`.
* `TauCeti.orientation_reindex_finCongr_refl`, `TauCeti.orientation_reindex_finCongr_comp`, and
  `TauCeti.integralTopForm_reindex_cast`: orientation reindexing lemmas for degree casts.
* `TauCeti.bijective_poincarePairing_listBoxUnion`: Poincaré duality
  `H^k_dR(U) ≃ (H^l_c(U))^*` (`k + l = N`) for every finite union of open boxes `U`
  (specialized from `TauCeti.bijective_poincarePairing`).
-/

public section

noncomputable section

open CategoryTheory Limits Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Finite-dimensionality of `H^k_dR` and `H^k_c` on finite unions of open boxes -/

section FiniteDimensional

private theorem finiteDimensional_deRhamCohomology_openBox {N : ℕ} (B : OpenBox N) (k : ℕ) :
    FiniteDimensional ℝ (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) B.toOpens k) := by
  let Φ := B.diffeomorphEuclidean
  have heq := deRhamCohomology.equivOfDiffeomorph Φ k
  cases k with
  | zero =>
    have hfin : Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (EuclideanSpace ℝ (Fin N)) 0) = 1 :=
      finrank_deRhamCohomology_zero
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))
    have : FiniteDimensional ℝ (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (EuclideanSpace ℝ (Fin N)) 0) :=
      Module.finite_of_finrank_eq_succ hfin
    exact Module.Finite.equiv heq.symm
  | succ k =>
    have : Subsingleton (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (EuclideanSpace ℝ (Fin N)) (k + 1)) :=
      subsingleton_deRhamCohomology_normedSpace (EuclideanSpace ℝ (Fin N)) k
    have : Subsingleton (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        B.toOpens (k + 1)) :=
      heq.toEquiv.subsingleton
    exact inferInstance

private theorem finiteDimensional_compactlySupportedDeRhamCohomology_openBox
    {N : ℕ} (B : OpenBox N) (k : ℕ) :
    FiniteDimensional ℝ
      (compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) B.toOpens k) := by
  let Φ := B.diffeomorphEuclidean
  have heq := compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ k
  by_cases hk : k = N
  · subst hk
    have hfin : Module.finrank ℝ (compactlySupportedDeRhamCohomology
        𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)) k) = 1 :=
      finrank_compactlySupportedDeRhamCohomology_normedSpace (EuclideanSpace ℝ (Fin k))
        (finrank_euclideanSpace_fin)
    have : FiniteDimensional ℝ (compactlySupportedDeRhamCohomology
        𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)) k) :=
      Module.finite_of_finrank_eq_succ hfin
    exact Module.Finite.equiv heq.symm
  · have : Subsingleton (compactlySupportedDeRhamCohomology
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)) k) :=
      subsingleton_compactlySupportedDeRhamCohomology_normedSpace (EuclideanSpace ℝ (Fin N))
        (by rwa [finrank_euclideanSpace_fin])
    have : Subsingleton (compactlySupportedDeRhamCohomology
        𝓘(ℝ, EuclideanSpace ℝ (Fin N)) B.toOpens k) :=
      heq.toEquiv.subsingleton
    exact inferInstance

/-- Every finite union of open boxes in `ℝ^N` has finite-dimensional de Rham cohomology in every
degree. -/
theorem finiteDimensional_deRhamCohomology_listBoxUnion {N : ℕ} (L : List (OpenBox N)) (k : ℕ) :
    FiniteDimensional ℝ
      (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (listBoxUnion L) k) := by
  revert k
  refine listBoxUnion_induction
    (fun U ↦ ∀ k, FiniteDimensional ℝ
      (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) U k))
    (fun k ↦ by
      have : IsEmpty (⊥ : Opens (EuclideanSpace ℝ (Fin N))) := ⟨fun x ↦ x.property⟩
      have : Subsingleton (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
          (⊥ : Opens (EuclideanSpace ℝ (Fin N))) k) :=
        subsingleton_deRhamCohomology_of_isEmpty _ k
      exact inferInstance)
    (fun B k ↦ finiteDimensional_deRhamCohomology_openBox B k)
    (fun U V hU hV hUV k ↦ ?_) L
  cases k with
  | zero =>
    have hinj :=
      deRhamCohomology.mayerVietorisToProd_zero_injective
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) U V
    have : FiniteDimensional ℝ
        (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) U 0 ×
          deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) V 0) :=
      have := hU 0
      have := hV 0
      inferInstance
    exact Module.Finite.of_injective _ hinj
  | succ k =>
    have hex :=
      deRhamCohomology.exact_mayerVietorisδ_toProd
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) U V k
    have := hUV k
    have : FiniteDimensional ℝ
        (deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) U (k + 1) ×
          deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) V (k + 1)) :=
      have := hU (k + 1)
      have := hV (k + 1)
      inferInstance
    exact abFiniteDim_of_exact hex

/-- Every finite union of open boxes in `ℝ^N` has finite-dimensional compactly supported de Rham
cohomology in every degree. -/
theorem finiteDimensional_compactlySupportedDeRhamCohomology_listBoxUnion
    {N : ℕ} (L : List (OpenBox N)) (k : ℕ) :
    FiniteDimensional ℝ
      (compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (listBoxUnion L) k) := by
  revert k
  refine listBoxUnion_induction
    (fun U ↦ ∀ k, FiniteDimensional ℝ
      (compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) U k))
    (fun k ↦ by
      have : IsEmpty (⊥ : Opens (EuclideanSpace ℝ (Fin N))) := ⟨fun x ↦ x.property⟩
      have : Subsingleton (compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
          (⊥ : Opens (EuclideanSpace ℝ (Fin N))) k) :=
        subsingleton_compactlySupportedDeRhamCohomology_of_isEmpty _ k
      exact inferInstance)
    (fun B k ↦ finiteDimensional_compactlySupportedDeRhamCohomology_openBox B k)
    (fun U V hU hV hUV k ↦ ?_) L
  have hex := compactlySupportedDeRhamCohomology.exact_mayerVietorisFromProd_δ
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) U V k
  have : FiniteDimensional ℝ
      (compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) U k ×
        compactlySupportedDeRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) V k) :=
    have := hU k
    have := hV k
    inferInstance
  have := hUV (k + 1)
  exact abFiniteDim_of_exact hex

end FiniteDimensional

/-! ### Orientation reindexing helpers -/

section OrientationReindex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Reindexing an orientation along `finCongr rfl` is the identity. -/
theorem orientation_reindex_finCongr_refl {a : ℕ} (o : Manifold.Orientation I M (Fin a)) :
    o.reindex (finCongr rfl) = o := by
  apply Manifold.Orientation.ext
  intro x
  simp only [Manifold.Orientation.orientationAt_reindex, finCongr_refl,
    _root_.Orientation.reindex_refl, Equiv.refl_apply]

/-- Composition of `finCongr` orientation reindexings. -/
theorem orientation_reindex_finCongr_comp {a b c : ℕ} (hab : a = b) (hbc : b = c)
    (o : Manifold.Orientation I M (Fin a)) :
    (o.reindex (finCongr hab)).reindex (finCongr hbc) = o.reindex (finCongr (hab.trans hbc)) := by
  subst hab
  subst hbc
  rw [orientation_reindex_finCongr_refl, orientation_reindex_finCongr_refl]

/-- Reindexing an orientation along `finCongr h` preserves `integralTopForm` under degree cast. -/
theorem integralTopForm_reindex_cast {a b : ℕ} (h : a = b)
    (o : Manifold.Orientation I M (Fin a)) (φ : SmoothForm I M ℝ a) :
    integralTopForm (o.reindex (finCongr h))
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h φ).val =
      integralTopForm o φ.val := by
  subst h
  rw [orientation_reindex_finCongr_refl]
  rfl

end OrientationReindex

/-! ### Poincaré duality for finite unions of open boxes -/

section BoxPoincareDuality

/-- **Poincaré duality for finite unions of open boxes in `ℝ^N`.** For any `k + l = N` and any
finite union of open boxes `U = listBoxUnion L`, the Poincaré pairing
`H^k_dR(U) → (H^l_c(U))^*` is bijective. -/
theorem bijective_poincarePairing_listBoxUnion {N : ℕ} (L : List (OpenBox N))
    {k l : ℕ} (hkl : k + l = N) :
    Function.Bijective
      (poincarePairing 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (listBoxUnion L)
        (((euclideanOrientation N).reindex (finCongr hkl.symm)).restrict (listBoxUnion L))) :=
  TauCeti.bijective_poincarePairing _

end BoxPoincareDuality

end TauCeti
