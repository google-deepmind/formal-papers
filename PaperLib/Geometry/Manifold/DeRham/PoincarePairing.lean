/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Geometry.Manifold.DeRham.CompactlySupportedMayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.DisjointUnion
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.MayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.StarConvex
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Orientation.Preserving
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.DeRham.Euclidean
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.OpenSubset
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Poincaré Pairing Naturality, Euclidean Base Case, and Mayer–Vietoris Compatibility

This module develops the structural prerequisites for the Mayer–Vietoris bootstrap of noncompact
Poincaré duality on oriented boundaryless `C^∞` manifolds under standard Lean axioms:

* adjointness of cohomology restriction and compactly supported extension by zero with respect to
  the Poincaré pairing;
* invariance (resp. sign reversal) of compactly supported integration and the Poincaré pairing under
  orientation-preserving (resp. orientation-reversing) diffeomorphisms, yielding diffeomorphism
  invariance of bijectivity of the Poincaré pairing;
* the empty-manifold and finite-dimensional normed-space (Euclidean) base cases;
* the compactly supported Mayer–Vietoris connecting homomorphism `csMayerVietorisδ`, its cocycle
  and smooth-cutoff characterizations, exactness of the ordinary and compactly supported
  Mayer–Vietoris long exact sequences, and the signed connecting square
  `⟨δ_dR [φ], [ψ]⟩_{U ⊔ V} = (-1)^(k+1) ⟨[φ], δ_c [ψ]⟩_{U ⊓ V}`.

## Main declarations

* `Manifold.DeRham.poincarePairing_map_eq_extendByZero`,
  `Manifold.DeRham.poincarePairing_comp_map_inclusion`,
  `Manifold.DeRham.poincarePairing_map_subtypeVal_eq_extendByZeroTop`,
  `Manifold.DeRham.poincarePairing_comp_map_subtypeVal`,
  `Manifold.DeRham.poincarePairing_const`: adjointness of restriction and extension by zero and
  degree-`0` constant evaluation.
* `Manifold.DeRham.integral_equivOfDiffeomorph_of_isOrientationPreserving`,
  `Manifold.DeRham.integral_equivOfDiffeomorph_of_isOrientationReversing`,
  `Manifold.DeRham.poincarePairing_equivOfDiffeomorph_of_isOrientationPreserving`,
  `Manifold.DeRham.poincarePairing_equivOfDiffeomorph_of_isOrientationReversing`,
  `Manifold.DeRham.poincarePairing_bijective_iff_of_isOrientationPreserving`,
  `Manifold.DeRham.poincarePairing_bijective_of_isEmpty`,
  `Manifold.DeRham.poincarePairing_bijective_of_diffeomorph`: diffeomorphism naturality and
  empty-manifold base case.
* `Manifold.DeRham.poincarePairing_bijective_normedSpace`: Euclidean base case.
* `Manifold.DeRham.csMayerVietorisδ`, `Manifold.DeRham.csMayerVietorisδ_mk`,
  `Manifold.DeRham.csMayerVietorisδ_mk_cutoff`,
  `Manifold.DeRham.exact_mayerVietoris_cohomology`,
  `Manifold.DeRham.exact_csMayerVietoris_cohomology`,
  `Manifold.DeRham.poincarePairing_mayerVietorisδ`: compactly supported Mayer–Vietoris connecting
  map, long exact sequences, and the signed connecting square.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open CategoryTheory Limits Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Manifold.DeRham

open TauCeti

/-! ### Orientation reindexing, adjointness, and diffeomorphism naturality -/

section Naturality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem orientation_reindex_finCongr_refl {a : ℕ}
    (o : Manifold.Orientation I M (Fin a)) : o.reindex (finCongr rfl) = o := by
  apply Manifold.Orientation.ext
  intro x
  simp only [Manifold.Orientation.orientationAt_reindex, finCongr_refl,
    _root_.Orientation.reindex_refl, Equiv.refl_apply]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem orientation_reindex_finCongr_comp {a b c : ℕ} (hab : a = b) (hbc : b = c)
    (o : Manifold.Orientation I M (Fin a)) :
    (o.reindex (finCongr hab)).reindex (finCongr hbc) = o.reindex (finCongr (hab.trans hbc)) := by
  subst hab
  subst hbc
  rw [orientation_reindex_finCongr_refl, orientation_reindex_finCongr_refl]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem integralTopForm_reindex_cast {a b : ℕ} (h : a = b)
    (o : Manifold.Orientation I M (Fin a)) (φ : SmoothForm I M ℝ a) :
    integralTopForm (o.reindex (finCongr h))
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h φ).val =
      integralTopForm o φ.val := by
  subst h
  rw [orientation_reindex_finCongr_refl]
  rfl

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem roughForm_wedge_extendByZero {U W : Opens M} (h : U ≤ W) {k l : ℕ}
    (α : SmoothForm I W ℝ k) (η : compactlySupportedForms I U l) :
    RoughForm.wedge α.val (RoughForm.extendByZero W η.val.val) =
      RoughForm.extendByZero W
        (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α).val
          η.val.val) := by
  funext x
  by_cases hx : (x : M) ∈ U
  · rw [RoughForm.extendByZero_apply_of_mem _ hx]
    have hα :
        (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α).val ⟨x.val, hx⟩ =
          α.val x := by
      rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply]
      rfl
    have hη : RoughForm.extendByZero W η.val.val x = η.val.val ⟨x.val, hx⟩ :=
      RoughForm.extendByZero_apply_of_mem _ hx
    ext v
    have h1 := RoughForm.wedge_apply α.val (RoughForm.extendByZero W η.val.val) x v
    have h2 := RoughForm.wedge_apply
      (SmoothForm.mpullback (Opens.inclusion h)
          (contMDiff_inclusion h) α).val η.val.val ⟨x.val, hx⟩ v
    exact h1.trans (by rw [← hα, hη]; exact h2.symm)
  · rw [RoughForm.extendByZero_apply_of_notMem _ hx]
    ext v
    rw [RoughForm.wedge_apply, RoughForm.extendByZero_apply_of_notMem _ hx]
    simp

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem integralTopForm_wedge_extendByZero {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) {U W : Opens M} (h : U ≤ W)
    (α : SmoothForm I W ℝ k) (η : compactlySupportedForms I U l) :
    integralTopForm (o.restrict W) (RoughForm.wedge α.val (RoughForm.extendByZero W η.val.val)) =
      integralTopForm (o.restrict U)
        (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α).val
          η.val.val) := by
  rw [roughForm_wedge_extendByZero h α η]
  have hcomp : IsCompact (_root_.tsupport (α := E [⋀^Fin (k + l)]→L[ℝ] ℝ)
      (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α).val
        η.val.val)) := by
    have hmem := SmoothForm.wedge_mem_compactlySupportedForms
      (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α) η.property
    simpa only [mem_compactlySupportedForms, SmoothForm.coe_wedge] using hmem
  exact integralTopForm_extendByZero o h hcomp

omit [SigmaCompactSpace M] in
/-- **Adjointness of restriction and extension by zero.** For open subsets `U ≤ W` of an oriented
boundaryless Hausdorff manifold `M`, `⟨r_{W,U}(c), d⟩_U = ⟨c, e_{U,W}(d)⟩_W`. -/
theorem poincarePairing_map_eq_extendByZero {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) {U W : Opens M}
    [SigmaCompactSpace U] [SigmaCompactSpace W] (h : U ≤ W)
    (c : deRhamCohomology I W k) (d : compactlySupportedDeRhamCohomology I U l) :
    poincarePairing I U (o.restrict U)
        (deRhamCohomology.map (Opens.inclusion h) (contMDiff_inclusion h) k c) d =
      poincarePairing I W (o.restrict W) c
        (compactlySupportedDeRhamCohomology.extendByZero h l d) := by
  obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective I k c
  obtain ⟨η, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I l d
  rw [deRhamCohomology.map_mk, compactlySupportedDeRhamCohomology.extendByZero_mk,
    poincarePairing_mk, poincarePairing_mk, closedForms.coe_mpullback,
    compactlySupportedClosedForms.coe_extendByZero]
  exact (integralTopForm_wedge_extendByZero o h α.val
    ⟨η.val, compactlySupportedClosedForms_le_compactlySupportedForms I l η.property⟩).symm

omit [SigmaCompactSpace M] in
/-- Operator form of adjointness between restriction and extension by zero:
`PD_U ∘ r_{W,U} = e_{U,W}^* ∘ PD_W`. -/
theorem poincarePairing_comp_map_inclusion {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) {U W : Opens M}
    [SigmaCompactSpace U] [SigmaCompactSpace W] (h : U ≤ W) :
    (poincarePairing I U (o.restrict U)).comp
        (deRhamCohomology.map (Opens.inclusion h) (contMDiff_inclusion h) k) =
      (compactlySupportedDeRhamCohomology.extendByZero h l).dualMap.comp
        (poincarePairing I W (o.restrict W)) := by
  ext c d
  exact poincarePairing_map_eq_extendByZero o h c d

/-- Adjointness of restriction to an open subset `U : Opens M` and extension by zero into `M`. -/
theorem poincarePairing_map_subtypeVal_eq_extendByZeroTop {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) (U : Opens M) [SigmaCompactSpace U]
    (c : deRhamCohomology I M k) (d : compactlySupportedDeRhamCohomology I U l) :
    poincarePairing I U (o.restrict U)
        (deRhamCohomology.map (Subtype.val : U → M) contMDiff_subtypeVal k c) d =
      poincarePairing I M o c
        (compactlySupportedDeRhamCohomology.extendByZeroTop U l d) := by
  let Φ : (⊤ : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop ⊤ rfl
  have : SigmaCompactSpace (⊤ : Opens M) := TauCeti.Manifold.sigmaCompactSpace_opens I ⊤
  have hmap : deRhamCohomology.map (Subtype.val : U → M) contMDiff_subtypeVal k c =
      deRhamCohomology.map (Opens.inclusion (le_top : U ≤ ⊤)) (contMDiff_inclusion _) k
        (deRhamCohomology.equivOfDiffeomorph Φ k c) := by
    rw [deRhamCohomology.equivOfDiffeomorph_apply, ← LinearMap.comp_apply,
      ← deRhamCohomology.map_comp]
    have hfn : ⇑Φ ∘ Opens.inclusion (le_top : U ≤ ⊤) = (Subtype.val : U → M) := by
      funext x
      exact Diffeomorph.ofTop_apply _
    generalize_proofs h₁ h₂
    obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k c
    rw [deRhamCohomology.map_mk, deRhamCohomology.map_mk]
    congr 1
    apply Subtype.ext; apply Subtype.ext
    rw [closedForms.coe_mpullback, closedForms.coe_mpullback,
      SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, hfn]
  rw [hmap, poincarePairing_map_eq_extendByZero o (le_top : U ≤ ⊤),
    ← compactlySupportedDeRhamCohomology.equivOfDiffeomorph_extendByZeroTop U l d]
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k c
  obtain ⟨ψ, hψ⟩ := compactlySupportedDeRhamCohomology.mk_surjective I l
    (compactlySupportedDeRhamCohomology.extendByZeroTop U l d)
  rw [← hψ, deRhamCohomology.equivOfDiffeomorph_apply, deRhamCohomology.map_mk,
    compactlySupportedDeRhamCohomology.equivOfDiffeomorph_mk,
    poincarePairing_mk, poincarePairing_mk, closedForms.coe_mpullback,
    compactlySupportedClosedForms.coe_coe_mpullback (f := Φ) Φ.contMDiff
      Φ.toHomeomorph.isProperMap l ψ,
    SmoothForm.coe_mpullback, ← mpullback_wedge]
  have hΦpres : ∀ x : (⊤ : Opens M), (o.restrict ⊤).IsOrientationPreservingAt o Φ x := fun x ↦ by
    rw [Diffeomorph.coe_ofTop]
    exact Manifold.Orientation.isOrientationPreservingAt_restrict o ⊤ x
  exact Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    hΦpres (fun y _ ↦ ⟨Φ.symm y, Φ.apply_symm_apply y⟩)

/-- Operator form of adjointness between restriction to `U` and extension by zero into `M`. -/
theorem poincarePairing_comp_map_subtypeVal {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) (U : Opens M) [SigmaCompactSpace U] :
    (poincarePairing I U (o.restrict U)).comp
        (deRhamCohomology.map (Subtype.val : U → M) contMDiff_subtypeVal k) =
      (compactlySupportedDeRhamCohomology.extendByZeroTop U l).dualMap.comp
        (poincarePairing I M o) := by
  ext c d
  exact poincarePairing_map_subtypeVal_eq_extendByZeroTop o U c d

/-- Pairing a constant degree-`0` class `[r]` with a top-degree compactly supported class `y`
equals `r * ∫_M y`. -/
theorem poincarePairing_const {l : ℕ} (o : Manifold.Orientation I M (Fin (0 + l))) (r : ℝ)
    (y : compactlySupportedDeRhamCohomology I M l) :
    poincarePairing I M o (deRhamCohomology.const I M r) y =
      r * compactlySupportedDeRhamCohomology.integral (o.reindex (finCongr (zero_add l))) y := by
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I l y
  rw [deRhamCohomology.const_eq_mk, poincarePairing_mk,
    compactlySupportedDeRhamCohomology.integral_mk]
  have hwedge : RoughForm.wedge
      ((closedFormsZeroEquiv I M).symm (LocallyConstant.const M r)).val.val ψ.val.val =
      r • (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q)
        (zero_add l).symm ψ.val).val := by
    ext x v
    rw [coe_closedFormsZeroEquiv_symm_apply, RoughForm.ofFunction_wedge_apply]
    simp only [LocallyConstant.coe_const, Function.const_apply, Pi.smul_apply,
      smul_apply, smul_eq_mul, SmoothForm.cast_apply]
    rfl
  rw [hwedge, integralTopForm_smul]
  congr 1
  have hcast := integralTopForm_reindex_cast (zero_add l).symm
    (o.reindex (finCongr (zero_add l))) ψ.val
  rw [orientation_reindex_finCongr_comp, orientation_reindex_finCongr_refl] at hcast
  exact hcast

section DiffeomorphNaturality

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N]

/-- An orientation-preserving diffeomorphism between oriented boundaryless manifolds (possibly
modelled on different finite-dimensional normed spaces) preserves integration on compactly
supported cohomology. -/
theorem integral_equivOfDiffeomorph_of_isOrientationPreserving {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : ∀ x, o.IsOrientationPreservingAt o' Φ x)
    (c : compactlySupportedDeRhamCohomology J N n) :
    compactlySupportedDeRhamCohomology.integral o
        (compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ n c) =
      compactlySupportedDeRhamCohomology.integral o' c := by
  obtain ⟨φ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective J n c
  rw [compactlySupportedDeRhamCohomology.equivOfDiffeomorph_mk,
    compactlySupportedDeRhamCohomology.integral_mk,
    compactlySupportedDeRhamCohomology.integral_mk,
    compactlySupportedClosedForms.coe_coe_mpullback (f := Φ) Φ.contMDiff
      Φ.toHomeomorph.isProperMap n φ]
  exact Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    hΦ (fun y _ ↦ ⟨Φ.symm y, Φ.apply_symm_apply y⟩)

/-- An orientation-reversing diffeomorphism negates integration on compactly supported
cohomology. -/
theorem integral_equivOfDiffeomorph_of_isOrientationReversing {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : ∀ x, o.IsOrientationReversingAt o' Φ x)
    (c : compactlySupportedDeRhamCohomology J N n) :
    compactlySupportedDeRhamCohomology.integral o
        (compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ n c) =
      -compactlySupportedDeRhamCohomology.integral o' c := by
  have h := integral_equivOfDiffeomorph_of_isOrientationPreserving o (-o') Φ
    (fun x ↦ (Manifold.Orientation.isOrientationPreservingAt_neg_right o o' Φ x).mpr (hΦ x)) c
  simpa only [compactlySupportedDeRhamCohomology.integral_neg, LinearMap.neg_apply] using h

/-- An orientation-preserving diffeomorphism preserves the Poincaré pairing. -/
theorem poincarePairing_equivOfDiffeomorph_of_isOrientationPreserving {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) (o' : Manifold.Orientation J N (Fin (k + l)))
    (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : ∀ x, o.IsOrientationPreservingAt o' Φ x)
    (c : deRhamCohomology J N k) (d : compactlySupportedDeRhamCohomology J N l) :
    poincarePairing I M o (deRhamCohomology.equivOfDiffeomorph Φ k c)
        (compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ l d) =
      poincarePairing J N o' c d := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective J k c
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective J l d
  rw [deRhamCohomology.equivOfDiffeomorph_apply, deRhamCohomology.map_mk,
    compactlySupportedDeRhamCohomology.equivOfDiffeomorph_mk,
    poincarePairing_mk, poincarePairing_mk, closedForms.coe_mpullback,
    compactlySupportedClosedForms.coe_coe_mpullback (f := Φ) Φ.contMDiff
      Φ.toHomeomorph.isProperMap l ψ,
    SmoothForm.coe_mpullback, ← mpullback_wedge]
  exact Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    hΦ (fun y _ ↦ ⟨Φ.symm y, Φ.apply_symm_apply y⟩)

/-- An orientation-reversing diffeomorphism negates the Poincaré pairing. -/
theorem poincarePairing_equivOfDiffeomorph_of_isOrientationReversing {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) (o' : Manifold.Orientation J N (Fin (k + l)))
    (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : ∀ x, o.IsOrientationReversingAt o' Φ x)
    (c : deRhamCohomology J N k) (d : compactlySupportedDeRhamCohomology J N l) :
    poincarePairing I M o (deRhamCohomology.equivOfDiffeomorph Φ k c)
        (compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ l d) =
      -poincarePairing J N o' c d := by
  have h := poincarePairing_equivOfDiffeomorph_of_isOrientationPreserving o (-o') Φ
    (fun x ↦ (Manifold.Orientation.isOrientationPreservingAt_neg_right o o' Φ x).mpr (hΦ x)) c d
  simpa only [poincarePairing_apply, compactlySupportedDeRhamCohomology.integral_neg,
    LinearMap.neg_apply] using h

/-- Bijectivity of the Poincaré pairing is invariant under orientation-preserving
diffeomorphisms. -/
theorem poincarePairing_bijective_iff_of_isOrientationPreserving {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) (o' : Manifold.Orientation J N (Fin (k + l)))
    (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : ∀ x, o.IsOrientationPreservingAt o' Φ x) :
    Function.Bijective (poincarePairing I M o) ↔ Function.Bijective (poincarePairing J N o') := by
  let e₁ := deRhamCohomology.equivOfDiffeomorph Φ k
  let e₂ := compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ l
  have hcomp :
      ((e₂.dualMap : Module.Dual ℝ _ → Module.Dual ℝ _) ∘ (poincarePairing I M o) ∘ e₁) =
        poincarePairing J N o' := by
    funext c
    ext d
    exact poincarePairing_equivOfDiffeomorph_of_isOrientationPreserving o o' Φ hΦ c d
  rw [← hcomp, EquivLike.comp_bijective, EquivLike.bijective_comp]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N] in
private def diffeomorphMfderivEquiv (Φ : M ≃ₘ⟮I, J⟯ N) (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace J (Φ x) :=
  Φ.mfderivToContinuousLinearEquiv (by simp) x

/-- On an empty manifold, the Poincaré pairing is vacuously bijective. -/
theorem poincarePairing_bijective_of_isEmpty [IsEmpty M] {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l))) :
    Function.Bijective (poincarePairing I M o) :=
  TauCeti.bijective_poincarePairing o

/-- **Diffeomorphism invariance of Poincaré duality.** If the Poincaré pairing is bijective on `N`
for every orientation, then it is bijective on every manifold `M` diffeomorphic to `N`. -/
theorem poincarePairing_bijective_of_diffeomorph {k l : ℕ} (Φ : M ≃ₘ⟮I, J⟯ N)
    (hN : ∀ o' : Manifold.Orientation J N (Fin (k + l)),
      Function.Bijective (poincarePairing J N o'))
    (o : Manifold.Orientation I M (Fin (k + l))) :
    Function.Bijective (poincarePairing I M o) := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hdim : Module.finrank ℝ E = Module.finrank ℝ E' :=
      (diffeomorphMfderivEquiv Φ x₀).toLinearEquiv.finrank_eq
    have hdf : ∀ y : N, (mfderiv J I Φ.symm y).IsInvertible := fun y ↦
      ⟨diffeomorphMfderivEquiv Φ.symm y, Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)⟩
    let o' : Manifold.Orientation J N (Fin (k + l)) :=
      o.pullback (Φ.symm.contMDiff.of_le (by simp)) hdf (o.card_eq.trans hdim)
    have hΦ : ∀ x : M, o.IsOrientationPreservingAt o' Φ x := fun x ↦ by
      have hsymm : o'.IsOrientationPreservingAt o Φ.symm (Φ x) :=
        Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ (Φ x)
      exact hsymm.diffeomorph_symm (e := Φ.symm) (by simp)
    exact (poincarePairing_bijective_iff_of_isOrientationPreserving o o' Φ hΦ).mpr (hN o')
  · have : IsEmpty M := not_nonempty_iff.mp hM
    exact poincarePairing_bijective_of_isEmpty o

end DiffeomorphNaturality

end Naturality

/-! ### Euclidean base case -/

section EuclideanBaseCase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Euclidean base case for Poincaré duality.** On an oriented finite-dimensional real normed
space `E`, the Poincaré pairing `H^k_dR(E) → Module.Dual ℝ (H^l_c(E))` (`k + l = dim E`) is
bijective. -/
theorem poincarePairing_bijective_normedSpace {k l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) E (Fin (k + l))) :
    Function.Bijective (poincarePairing 𝓘(ℝ, E) E o) := by
  cases k with
  | zero =>
    let o' : Manifold.Orientation 𝓘(ℝ, E) E (Fin l) := o.reindex (finCongr (zero_add l))
    have hconst : Function.Bijective (deRhamCohomology.const 𝓘(ℝ, E) E) :=
      ⟨deRhamCohomology.const_injective,
        fun c ↦ (deRhamCohomology.exists_eq_const c).imp fun _ h ↦ h.symm⟩
    have hfin : Module.finrank ℝ (compactlySupportedDeRhamCohomology 𝓘(ℝ, E) E l) = 1 :=
      finrank_compactlySupportedDeRhamCohomology_normedSpace E (by simpa using o'.card_eq.symm)
    have : Module.Finite ℝ (compactlySupportedDeRhamCohomology 𝓘(ℝ, E) E l) :=
      Module.finite_of_finrank_eq_succ hfin
    have hsurj : Function.Surjective (compactlySupportedDeRhamCohomology.integral o') :=
      compactlySupportedDeRhamCohomology.surjective_integral o'
    have hinj : Function.Injective (compactlySupportedDeRhamCohomology.integral o') :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hfin.trans (Module.finrank_self ℝ).symm)).mpr hsurj
    obtain ⟨y₁, hy₁⟩ := hsurj 1
    constructor
    · intro c₁ c₂ hc
      obtain ⟨r₁, rfl⟩ := hconst.2 c₁
      obtain ⟨r₂, rfl⟩ := hconst.2 c₂
      have h12 := DFunLike.congr_fun hc y₁
      rw [poincarePairing_const, poincarePairing_const, hy₁, mul_one, mul_one] at h12
      rw [h12]
    · intro φ
      refine ⟨deRhamCohomology.const 𝓘(ℝ, E) E (φ y₁), LinearMap.ext fun y ↦ ?_⟩
      have hy : y = compactlySupportedDeRhamCohomology.integral o' y • y₁ :=
        hinj (by rw [map_smul, hy₁, smul_eq_mul, mul_one])
      rw [poincarePairing_const]
      conv_rhs => rw [hy, map_smul, smul_eq_mul]
      ring
  | succ k' =>
    have h1 : Subsingleton (deRhamCohomology 𝓘(ℝ, E) E (k' + 1)) :=
      subsingleton_deRhamCohomology_normedSpace E k'
    have h2 : Subsingleton (compactlySupportedDeRhamCohomology 𝓘(ℝ, E) E l) :=
      subsingleton_compactlySupportedDeRhamCohomology_normedSpace E (k := l) (by
        have hcard := o.card_eq
        simp only [Fintype.card_fin] at hcard
        omega)
    have h3 : Subsingleton (Module.Dual ℝ (compactlySupportedDeRhamCohomology 𝓘(ℝ, E) E l)) :=
      subsingleton_of_forall_eq 0 fun f ↦ LinearMap.ext fun y ↦ by
        rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply]
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

end EuclideanBaseCase

/-! ### Compactly supported Mayer–Vietoris connecting map and signed compatibility -/

section MayerVietoris

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

variable (I) in
/-- The **compactly supported Mayer–Vietoris connecting map**
`H^k_c(U ⊔ V) → H^{k+1}_c(U ⊓ V)` extracted from
`TauCeti.compactlySupportedMayerVietorisShortComplex_shortExact`. -/
def csMayerVietorisδ (U V : Opens M) (k : ℕ) :
    compactlySupportedDeRhamCohomology I (U ⊔ V : Opens M) k →ₗ[ℝ]
      compactlySupportedDeRhamCohomology I (U ⊓ V : Opens M) (k + 1) :=
  ((compactlySupportedMayerVietorisShortComplex_shortExact (I := I) U V).δ k (k + 1) rfl).hom

/-- Description of `csMayerVietorisδ` on cohomology classes: if a compactly supported closed form
`ψ` on `U ⊔ V` splits as `ext η₁ + ext η₂` with `η₁ ∈ Ω_c^k(U)` and `η₂ ∈ Ω_c^k(V)`, and
`τ ∈ Ω_c^{k+1}(U ⊓ V)` is closed with `ext τ = dη₁` on `U` and `-ext τ = dη₂` on `V`, then
`δ_c([ψ]) = [τ]`. -/
theorem csMayerVietorisδ_mk (U V : Opens M) {k : ℕ}
    (ψ : compactlySupportedClosedForms I (U ⊔ V : Opens M) k)
    (η₁ : compactlySupportedForms I U k) (η₂ : compactlySupportedForms I V k)
    (hψ : compactlySupportedForms.extendByZero (le_sup_left : U ≤ U ⊔ V) k η₁ +
      compactlySupportedForms.extendByZero (le_sup_right : V ≤ U ⊔ V) k η₂ =
      ⟨ψ.val, compactlySupportedClosedForms_le_compactlySupportedForms I k ψ.property⟩)
    (τ : compactlySupportedClosedForms I (U ⊓ V : Opens M) (k + 1))
    (hτU : compactlySupportedForms.extendByZero (inf_le_left : U ⊓ V ≤ U) (k + 1)
      ⟨τ.val, compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) τ.property⟩ =
      compactlySupportedForms.mextDerivₗ I U k η₁)
    (hτV : -compactlySupportedForms.extendByZero (inf_le_right : U ⊓ V ≤ V) (k + 1)
      ⟨τ.val, compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) τ.property⟩ =
      compactlySupportedForms.mextDerivₗ I V k η₂) :
    csMayerVietorisδ I U V k (compactlySupportedDeRhamCohomology.mk I k ψ) =
      compactlySupportedDeRhamCohomology.mk I (k + 1) τ := by
  let x₂ : (compactlySupportedDeRhamComplex I U ⊞ compactlySupportedDeRhamComplex I V).X k :=
    (biprod.inl : compactlySupportedDeRhamComplex I U ⟶
      compactlySupportedDeRhamComplex I U ⊞ compactlySupportedDeRhamComplex I V).f k
        ((compactlySupportedDeRhamComplexXIso I k).inv η₁) +
      (biprod.inr : compactlySupportedDeRhamComplex I V ⟶
        compactlySupportedDeRhamComplex I U ⊞ compactlySupportedDeRhamComplex I V).f k
          ((compactlySupportedDeRhamComplexXIso I k).inv η₂)
  have hext_inv {A B : Opens M} (hAB : A ≤ B) (j : ℕ) (η : compactlySupportedForms I A j) :
      (compactlySupportedDeRhamComplex.extendByZero (I := I) hAB).f j
        ((compactlySupportedDeRhamComplexXIso I j).inv η) =
      (compactlySupportedDeRhamComplexXIso I j).inv
        (compactlySupportedForms.extendByZero hAB j η) := by
    rw [(Iso.eq_comp_inv _).mpr (compactlySupportedDeRhamComplex.extendByZero_f hAB j)]
    simp
  have hx₂ : (biprod.desc
      (compactlySupportedDeRhamComplex.extendByZero (I := I) (le_sup_left : U ≤ U ⊔ V))
      (compactlySupportedDeRhamComplex.extendByZero (I := I)
        (le_sup_right : V ≤ U ⊔ V))).f k x₂ =
      (compactlySupportedDeRhamComplexXIso I k).inv
        ⟨ψ.val, compactlySupportedClosedForms_le_compactlySupportedForms I k ψ.property⟩ := by
    conv_rhs =>
      rw [← hψ, map_add, ← hext_inv (le_sup_left : U ≤ U ⊔ V) k η₁,
        ← hext_inv (le_sup_right : V ≤ U ⊔ V) k η₂]
    simp [x₂, ← ModuleCat.comp_apply]
  have hτ : (biprod.lift
      (compactlySupportedDeRhamComplex.extendByZero (I := I) (inf_le_left : U ⊓ V ≤ U))
      (-compactlySupportedDeRhamComplex.extendByZero (I := I) (inf_le_right : U ⊓ V ≤ V))).f
        (k + 1)
        ((compactlySupportedDeRhamComplexXIso I (k + 1)).inv
          ⟨τ.val, compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) τ.property⟩) =
      (compactlySupportedDeRhamComplex I U ⊞
        compactlySupportedDeRhamComplex I V).d k (k + 1) x₂ := by
    have hτV' : -((compactlySupportedDeRhamComplex.extendByZero (I := I)
          (inf_le_right : U ⊓ V ≤ V)).f (k + 1)
        ((compactlySupportedDeRhamComplexXIso I (k + 1)).inv
          ⟨τ.val, compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) τ.property⟩)) =
        (compactlySupportedDeRhamComplexXIso I (k + 1)).inv
          (compactlySupportedForms.mextDerivₗ I V k η₂) := by
      rw [hext_inv, ← map_neg, hτV]
    simp only [x₂, biprod.lift_eq, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
      HomologicalComplex.neg_f_apply, Preadditive.neg_comp, ModuleCat.hom_add, ModuleCat.hom_neg,
      ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      map_add, HomologicalComplex.Hom.comm_apply, compactlySupportedDeRhamComplex_d_apply,
      Iso.inv_hom_id_apply]
    have h1 : ((compactlySupportedDeRhamComplex.extendByZero (I := I)
          (inf_le_left : U ⊓ V ≤ U)).f (k + 1))
        ((compactlySupportedDeRhamComplexXIso I (k + 1)).inv
          ⟨τ.val, compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) τ.property⟩) =
        (compactlySupportedDeRhamComplexXIso I (k + 1)).inv
          (compactlySupportedForms.mextDerivₗ I U k η₁) := by
      rw [hext_inv, hτU]
    rw [h1, ← map_neg ((biprod.inr : compactlySupportedDeRhamComplex I V ⟶
      compactlySupportedDeRhamComplex I U ⊞ compactlySupportedDeRhamComplex I V).f (k + 1)).hom,
      hτV']
  rw [csMayerVietorisδ,
    compactlySupportedDeRhamCohomology.mk_eq_moduleCatHomologyClass,
    compactlySupportedDeRhamCohomology.mk_eq_moduleCatHomologyClass,
    HomologicalComplex.moduleCatHomologyClass_apply,
    HomologicalComplex.moduleCatHomologyClass_apply]
  have hEx := compactlySupportedMayerVietorisShortComplex_shortExact (I := I) U V
  exact hEx.moduleCat_δ_homologyπ k (k + 1) rfl _ x₂
    (hx₂.trans (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _).symm) _
    ((congrArg _ (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)).trans hτ)

/-- **Cutoff formula for the compactly supported Mayer–Vietoris connecting map.** Let `ρ` be a
smooth function on `U ⊔ V` with `tsupport ρ ⊆ V` and `tsupport (1 - ρ) ⊆ U`, and let `ψ` be a
compactly supported closed `k`-form on `U ⊔ V`. If `τ` is a compactly supported closed
`(k + 1)`-form on `U ⊓ V` whose extension by zero to `U ⊔ V` equals `d((1 - ρ) ψ)`, then
`csMayerVietorisδ I U V k [ψ] = [τ]`. -/
theorem csMayerVietorisδ_mk_cutoff {U V : Opens M} {ρ : (U ⊔ V : Opens M) → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρV : _root_.tsupport ρ ⊆ {x | (x : M) ∈ V})
    (hρU : _root_.tsupport (fun x ↦ 1 - ρ x) ⊆ {x | (x : M) ∈ U}) {k : ℕ}
    (ψ : compactlySupportedClosedForms I (U ⊔ V : Opens M) k)
    (τ : compactlySupportedClosedForms I (U ⊓ V : Opens M) (k + 1))
    (hτ : RoughForm.extendByZero (U ⊔ V) τ.val.val =
      mextDeriv (fun x : (U ⊔ V : Opens M) ↦ (1 - ρ x) • ψ.val.val x)) :
    csMayerVietorisδ I U V k (compactlySupportedDeRhamCohomology.mk I k ψ) =
      compactlySupportedDeRhamCohomology.mk I (k + 1) τ := by
  have hψc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ψ.val.val) :=
    (mem_compactlySupportedForms I).mp
      (compactlySupportedClosedForms_le_compactlySupportedForms I k ψ.property)
  have hsmul_sub {f : (U ⊔ V : Opens M) → ℝ} :
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (fun x ↦ f x • ψ.val.val x) ⊆
        _root_.tsupport f ∩ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ψ.val.val := by
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra hfx
      exact notMem_tsupport_iff_eventuallyEq.mpr
        ((notMem_tsupport_iff_eventuallyEq.mp hfx).mono fun y hy ↦ by
          ext v
          have hy' : f y = 0 := hy
          change (f y • ψ.val.val y) v = 0
          rw [smul_apply, hy', zero_smul]) hx
    · by_contra hψx
      exact notMem_tsupport_iff_eventuallyEq.mpr
        ((notMem_tsupport_iff_eventuallyEq.mp hψx).mono fun y hy ↦ by
          ext v
          have hy' : ψ.val.val y v = 0 := DFunLike.congr_fun hy v
          change (f y • ψ.val.val y) v = 0
          rw [smul_apply, hy', smul_zero]) hx
  let f₁ : SmoothForm I (U ⊔ V : Opens M) ℝ k :=
    ⟨fun x ↦ (1 - ρ x) • ψ.val.val x,
      (ψ.val.isSmoothForm.fun_smul (contMDiff_const.sub hρ)).mem_smoothBundleForms⟩
  let f₂ : SmoothForm I (U ⊔ V : Opens M) ℝ k :=
    ⟨fun x ↦ ρ x • ψ.val.val x, (ψ.val.isSmoothForm.fun_smul hρ).mem_smoothBundleForms⟩
  have hf₁c : f₁ ∈ compactlySupportedForms I (U ⊔ V : Opens M) k :=
    (mem_compactlySupportedForms I).mpr
      (hψc.of_isClosed_subset (_root_.isClosed_tsupport _)
        (hsmul_sub.trans Set.inter_subset_right))
  have hf₂c : f₂ ∈ compactlySupportedForms I (U ⊔ V : Opens M) k :=
    (mem_compactlySupportedForms I).mpr
      (hψc.of_isClosed_subset (_root_.isClosed_tsupport _)
        (hsmul_sub.trans Set.inter_subset_right))
  obtain ⟨η₁, hη₁⟩ :=
    (compactlySupportedForms.mem_range_extendByZero_iff (le_sup_left : U ≤ U ⊔ V)
      (φ := ⟨f₁, hf₁c⟩)).mpr fun x hx ↦ hρU (hsmul_sub hx).1
  obtain ⟨η₂, hη₂⟩ :=
    (compactlySupportedForms.mem_range_extendByZero_iff (le_sup_right : V ≤ U ⊔ V)
      (φ := ⟨f₂, hf₂c⟩)).mpr fun x hx ↦ hρV (hsmul_sub hx).1
  have hsum : compactlySupportedForms.extendByZero (le_sup_left : U ≤ U ⊔ V) k η₁ +
      compactlySupportedForms.extendByZero (le_sup_right : V ≤ U ⊔ V) k η₂ =
      ⟨ψ.val, compactlySupportedClosedForms_le_compactlySupportedForms I k ψ.property⟩ := by
    rw [hη₁, hη₂]
    apply Subtype.ext; apply Subtype.ext; funext x
    change (1 - ρ x) • ψ.val.val x + ρ x • ψ.val.val x = ψ.val.val x
    rw [← add_smul, sub_add_cancel, one_smul]
  have hd_add : mextDerivₗ I k f₁ + mextDerivₗ I k f₂ = 0 := by
    rw [← map_add]
    have hadd : f₁ + f₂ = ψ.val := by
      apply Subtype.ext; funext x
      change (1 - ρ x) • ψ.val.val x + ρ x • ψ.val.val x = ψ.val.val x
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [hadd]
    exact (mem_closedForms_iff_mextDerivₗ_eq_zero I ψ.val).mp
      (compactlySupportedClosedForms_le_closedForms I k ψ.property)
  have hτU : compactlySupportedForms.extendByZero (inf_le_left : U ⊓ V ≤ U) (k + 1)
      ⟨τ.val, compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) τ.property⟩ =
      compactlySupportedForms.mextDerivₗ I U k η₁ := by
    apply compactlySupportedForms.extendByZero_injective (le_sup_left : U ≤ U ⊔ V) (k + 1)
    rw [compactlySupportedForms.extendByZero_extendByZero,
      ← compactlySupportedForms.mextDerivₗ_extendByZero, hη₁]
    apply Subtype.ext; apply Subtype.ext
    rw [compactlySupportedForms.coe_extendByZero, compactlySupportedForms.coe_mextDerivₗ,
      mextDerivₗ_apply]
    exact hτ
  have hτV : -compactlySupportedForms.extendByZero (inf_le_right : U ⊓ V ≤ V) (k + 1)
      ⟨τ.val, compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) τ.property⟩ =
      compactlySupportedForms.mextDerivₗ I V k η₂ := by
    apply compactlySupportedForms.extendByZero_injective (le_sup_right : V ≤ U ⊔ V) (k + 1)
    rw [map_neg, compactlySupportedForms.extendByZero_extendByZero,
      ← compactlySupportedForms.mextDerivₗ_extendByZero, hη₂]
    apply Subtype.ext; apply Subtype.ext
    rw [Submodule.coe_neg, Submodule.coe_neg, compactlySupportedForms.coe_extendByZero,
      compactlySupportedForms.coe_mextDerivₗ, hτ, ← mextDerivₗ_apply (φ := f₁),
      eq_neg_of_add_eq_zero_right hd_add, Submodule.coe_neg]
  exact csMayerVietorisδ_mk U V ψ η₁ η₂ hsum τ hτU hτV

/-- Exactness of the ordinary Mayer–Vietoris long exact sequence on de Rham cohomology. -/
theorem exact_mayerVietoris_cohomology (U V : Opens M) (k : ℕ) :
    let F (j : ℕ) :=
      (deRhamCohomology.map (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
          (contMDiff_inclusion _) j).prod
        (deRhamCohomology.map (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
          (contMDiff_inclusion _) j)
    let G (j : ℕ) :=
      (deRhamCohomology.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion _) j).coprod
        (-deRhamCohomology.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion _) j)
    Function.Exact (deRhamCohomology.mayerVietorisδ I U V k) (F (k + 1)) ∧
      Function.Exact (F k) (G k) ∧
      Function.Exact (G k) (deRhamCohomology.mayerVietorisδ I U V k) ∧
      Function.Injective (F 0) := by
  have hF (j : ℕ) :
      (deRhamCohomology.map (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
          (contMDiff_inclusion _) j).prod
        (deRhamCohomology.map (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
          (contMDiff_inclusion _) j) =
        deRhamCohomology.mayerVietorisToProd I U V j :=
    LinearMap.ext fun x ↦ by simp
  have hG (j : ℕ) :
      (deRhamCohomology.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion _) j).coprod
        (-deRhamCohomology.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion _) j) =
        deRhamCohomology.mayerVietorisFromProd I U V j :=
    LinearMap.ext fun x ↦ by simp [sub_eq_add_neg]
  simpa only [hF, hG] using
    ⟨deRhamCohomology.exact_mayerVietorisδ_toProd U V k,
      deRhamCohomology.exact_mayerVietorisToProd_fromProd U V k,
      deRhamCohomology.exact_mayerVietorisFromProd_δ U V k,
      deRhamCohomology.mayerVietorisToProd_zero_injective U V⟩

/-- Exactness of the compactly supported Mayer–Vietoris long exact sequence. -/
theorem exact_csMayerVietoris_cohomology (U V : Opens M) (k : ℕ) :
    let Fc (j : ℕ) :=
      (compactlySupportedDeRhamCohomology.extendByZero (I := I)
          (inf_le_left : U ⊓ V ≤ U) j).prod
        (-compactlySupportedDeRhamCohomology.extendByZero (I := I)
          (inf_le_right : U ⊓ V ≤ V) j)
    let Gc (j : ℕ) :=
      (compactlySupportedDeRhamCohomology.extendByZero (I := I)
          (le_sup_left : U ≤ U ⊔ V) j).coprod
        (compactlySupportedDeRhamCohomology.extendByZero (I := I)
          (le_sup_right : V ≤ U ⊔ V) j)
    Function.Exact (csMayerVietorisδ I U V k) (Fc (k + 1)) ∧
      Function.Exact (Fc k) (Gc k) ∧
      Function.Exact (Gc k) (csMayerVietorisδ I U V k) ∧
      Function.Injective (Fc 0) := by
  have hFc (j : ℕ) :
      (compactlySupportedDeRhamCohomology.extendByZero (I := I)
          (inf_le_left : U ⊓ V ≤ U) j).prod
        (-compactlySupportedDeRhamCohomology.extendByZero (I := I)
          (inf_le_right : U ⊓ V ≤ V) j) =
        compactlySupportedDeRhamCohomology.mayerVietorisToProd I U V j :=
    LinearMap.ext fun x ↦ by simp
  have hGc (j : ℕ) :
      (compactlySupportedDeRhamCohomology.extendByZero (I := I)
          (le_sup_left : U ≤ U ⊔ V) j).coprod
        (compactlySupportedDeRhamCohomology.extendByZero (I := I)
          (le_sup_right : V ≤ U ⊔ V) j) =
        compactlySupportedDeRhamCohomology.mayerVietorisFromProd I U V j :=
    LinearMap.ext fun x ↦ by simp
  have hδ : csMayerVietorisδ I U V k =
      compactlySupportedDeRhamCohomology.mayerVietorisδ I U V k :=
    (congrArg ModuleCat.Hom.hom
      (compactlySupportedDeRhamCohomology.ofHom_mayerVietorisδ U V k)).symm
  have hinj : Function.Injective
      (compactlySupportedDeRhamCohomology.mayerVietorisToProd I U V 0) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨φ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I 0 x
    have h1 : compactlySupportedDeRhamCohomology.extendByZero (I := I)
        (inf_le_left : U ⊓ V ≤ U) 0 (compactlySupportedDeRhamCohomology.mk I 0 φ) = 0 := by
      simpa using congrArg Prod.fst hx
    rw [compactlySupportedDeRhamCohomology.extendByZero_mk,
      compactlySupportedDeRhamCohomology.mk_eq_zero_iff,
      exactCompactlySupportedForms_zero, Submodule.mem_bot] at h1
    rw [compactlySupportedDeRhamCohomology.mk_eq_zero_iff,
      exactCompactlySupportedForms_zero, Submodule.mem_bot]
    have h2 : compactlySupportedForms.extendByZero (inf_le_left : U ⊓ V ≤ U) 0
        ⟨φ.val, compactlySupportedClosedForms_le_compactlySupportedForms I 0 φ.property⟩ = 0 := by
      apply Subtype.ext; apply Subtype.ext
      rw [compactlySupportedForms.coe_extendByZero, Submodule.coe_zero, Submodule.coe_zero]
      simpa only [compactlySupportedClosedForms.coe_extendByZero, Submodule.coe_zero] using
        congrArg Subtype.val h1
    exact congrArg Subtype.val <|
      compactlySupportedForms.extendByZero_injective (inf_le_left : U ⊓ V ≤ U) 0
        (h2.trans (map_zero _).symm)
  simpa only [hFc, hGc, hδ] using
    ⟨compactlySupportedDeRhamCohomology.exact_mayerVietorisδ_toProd U V k,
      compactlySupportedDeRhamCohomology.exact_mayerVietorisToProd_fromProd U V k,
      compactlySupportedDeRhamCohomology.exact_mayerVietorisFromProd_δ U V k, hinj⟩

section SignedSquare

variable [BoundarylessManifold I M]

omit [SigmaCompactSpace M] in
private theorem integralTopForm_mextDeriv_wedge_eq {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l + 1))) {W : Opens M} [SigmaCompactSpace W]
    (α : SmoothForm I W ℝ k) (η : compactlySupportedForms I W l) :
    integralTopForm ((o.reindex (finCongr (by omega : k + l + 1 = k + 1 + l))).restrict W)
        (RoughForm.wedge (mextDerivₗ I k α).val η.val.val) =
      (-1 : ℝ) ^ (k + 1) *
        integralTopForm ((o.reindex (finCongr (by omega : k + l + 1 = k + (l + 1)))).restrict W)
          (RoughForm.wedge α.val (compactlySupportedForms.mextDerivₗ I W l η).val.val) := by
  have hreind (n : ℕ) (hn : k + l + 1 = n) :
      (o.reindex (finCongr hn)).restrict W = (o.restrict W).reindex (finCongr hn) := by
    subst hn
    rw [orientation_reindex_finCongr_refl, orientation_reindex_finCongr_refl]
  rw [hreind _ (by omega), hreind _ (by omega)]
  have hleib := SmoothForm.mextDerivₗ_wedge α η.val
  let φ₁ : SmoothForm I W ℝ (k + l + 1) :=
    LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I W ℝ q)
      (show k + 1 + l = k + l + 1 by omega) (SmoothForm.wedge (mextDerivₗ I k α) η.val)
  let φ₂ : SmoothForm I W ℝ (k + l + 1) :=
    LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I W ℝ q)
      (show k + (l + 1) = k + l + 1 by omega) (SmoothForm.wedge α (mextDerivₗ I l η.val))
  have hcs₁' : φ₁ ∈ compactlySupportedForms I W (k + l + 1) :=
    (cast_mem_compactlySupportedForms_iff I _).mpr
      (SmoothForm.wedge_mem_compactlySupportedForms _ η.property)
  have hcs₂' : φ₂ ∈ compactlySupportedForms I W (k + l + 1) :=
    (cast_mem_compactlySupportedForms_iff I _).mpr
      (SmoothForm.wedge_mem_compactlySupportedForms α
        (mextDerivₗ_mem_compactlySupportedForms I η.property))
  have hstokes : integralTopForm (o.restrict W)
      (mextDerivₗ I (k + l) (SmoothForm.wedge α η.val)).val = 0 := by
    rw [mextDerivₗ_apply]
    exact integralTopForm_mextDeriv_eq_zero (o.restrict W)
      ((SmoothForm.wedge α η.val).isSmoothForm.of_le (by simp))
      ((mem_compactlySupportedForms I).mp
          (SmoothForm.wedge_mem_compactlySupportedForms α η.property))
  have hadd : integralTopForm (o.restrict W)
      (mextDerivₗ I (k + l) (SmoothForm.wedge α η.val)).val =
      integralTopForm (o.restrict W) φ₁.val +
      (-1 : ℝ) ^ k * integralTopForm (o.restrict W) φ₂.val := by
    have hleib' : mextDerivₗ I (k + l) (SmoothForm.wedge α η.val) =
        φ₁ + (-1 : ℝ) ^ k • φ₂ := hleib
    rw [hleib', Submodule.coe_add,
      integralTopForm_add (o.restrict W)
        (φ₁.isSmoothForm.of_le (by simp))
        (((-1 : ℝ) ^ k • φ₂).isSmoothForm.of_le (by simp))
        ((mem_compactlySupportedForms I).mp hcs₁')
        ((mem_compactlySupportedForms I).mp (Submodule.smul_mem _ _ hcs₂')),
      Submodule.coe_smul, integralTopForm_smul]
  have hcast (n : ℕ) (hn : k + l + 1 = n) (φ : SmoothForm I W ℝ n) :
      integralTopForm ((o.restrict W).reindex (finCongr hn)) φ.val =
      integralTopForm (o.restrict W)
        (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I W ℝ q) hn.symm φ).val := by
    have h := integralTopForm_reindex_cast hn.symm ((o.restrict W).reindex (finCongr hn)) φ
    rw [orientation_reindex_finCongr_comp, orientation_reindex_finCongr_refl] at h
    exact h.symm
  have hcast₁ := hcast (k + 1 + l) (by omega) (SmoothForm.wedge (mextDerivₗ I k α) η.val)
  have hcast₂ := hcast (k + (l + 1)) (by omega) (SmoothForm.wedge α (mextDerivₗ I l η.val))
  simp only [SmoothForm.coe_wedge] at hcast₁ hcast₂
  rw [compactlySupportedForms.coe_mextDerivₗ, hcast₁, hcast₂]
  rw [hstokes] at hadd
  rw [pow_succ, mul_neg_one]
  linarith

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem integralTopForm_wedge_sub_left {k l : ℕ} {W : Opens M}
    (oW : Manifold.Orientation I W (Fin (k + l)))
    (α β : SmoothForm I W ℝ k) (τ : compactlySupportedForms I W l) :
    integralTopForm oW (RoughForm.wedge (α - β).val τ.val.val) =
      integralTopForm oW (RoughForm.wedge α.val τ.val.val) -
        integralTopForm oW (RoughForm.wedge β.val τ.val.val) := by
  have hcsA := SmoothForm.wedge_mem_compactlySupportedForms α τ.property
  have hcsB := SmoothForm.wedge_mem_compactlySupportedForms β τ.property
  have hsub : (α - β).val = α.val + -β.val := by
    rw [sub_eq_add_neg, Submodule.coe_add, Submodule.coe_neg]
  have hwnL : RoughForm.wedge (-β.val) τ.val.val = (-SmoothForm.wedge β τ.val).val := by
    funext x; ext v
    simp [SmoothForm.coe_wedge, RoughForm.wedge_apply]
  have hwA : RoughForm.wedge α.val τ.val.val = (SmoothForm.wedge α τ.val).val :=
    (SmoothForm.coe_wedge α τ.val).symm
  rw [hsub, RoughForm.wedge_add_left, hwA, hwnL,
    integralTopForm_add oW
      ((SmoothForm.wedge α τ.val).isSmoothForm.of_le (by simp))
      ((-SmoothForm.wedge β τ.val).isSmoothForm.of_le (by simp))
      ((mem_compactlySupportedForms I).mp hcsA)
      ((mem_compactlySupportedForms I).mp (Submodule.neg_mem _ hcsB)),
    Submodule.coe_neg, ← neg_one_smul ℝ (SmoothForm.wedge β τ.val).val, integralTopForm_smul,
    SmoothForm.coe_wedge, SmoothForm.coe_wedge]
  ring

omit [SigmaCompactSpace M] in
private theorem integralTopForm_mayerVietoris_identity {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l + 1))) (U V : Opens M)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (φ : SmoothForm I (U ⊓ V : Opens M) ℝ k)
    (α : SmoothForm I U ℝ k) (β : SmoothForm I V ℝ k)
    (hαβ : SmoothForm.mpullback (Opens.inclusion inf_le_left) (contMDiff_inclusion _) α -
      SmoothForm.mpullback (Opens.inclusion inf_le_right) (contMDiff_inclusion _) β = φ)
    (σ : SmoothForm I (U ⊔ V : Opens M) ℝ (k + 1))
    (hσU : SmoothForm.mpullback (Opens.inclusion le_sup_left) (contMDiff_inclusion _) σ =
      mextDerivₗ I k α)
    (hσV : SmoothForm.mpullback (Opens.inclusion le_sup_right) (contMDiff_inclusion _) σ =
      mextDerivₗ I k β)
    (ψ : compactlySupportedForms I (U ⊔ V : Opens M) l)
    (η₁ : compactlySupportedForms I U l) (η₂ : compactlySupportedForms I V l)
    (hη : compactlySupportedForms.extendByZero (le_sup_left : U ≤ U ⊔ V) l η₁ +
      compactlySupportedForms.extendByZero (le_sup_right : V ≤ U ⊔ V) l η₂ = ψ)
    (τ : compactlySupportedForms I (U ⊓ V : Opens M) (l + 1))
    (hτU : compactlySupportedForms.extendByZero (inf_le_left : U ⊓ V ≤ U) (l + 1) τ =
      compactlySupportedForms.mextDerivₗ I U l η₁)
    (hτV : -compactlySupportedForms.extendByZero (inf_le_right : U ⊓ V ≤ V) (l + 1) τ =
      compactlySupportedForms.mextDerivₗ I V l η₂) :
    integralTopForm
        ((o.reindex (finCongr (by omega : k + l + 1 = (k + 1) + l))).restrict (U ⊔ V))
        (RoughForm.wedge σ.val ψ.val.val) =
      (-1 : ℝ) ^ (k + 1) *
        integralTopForm
          ((o.reindex (finCongr (by omega : k + l + 1 = k + (l + 1)))).restrict (U ⊓ V))
          (RoughForm.wedge φ.val τ.val.val) := by
  let o₁ := o.reindex (finCongr (by omega : k + l + 1 = (k + 1) + l))
  let o₂ := o.reindex (finCongr (by omega : k + l + 1 = k + (l + 1)))
  let eη₁ := compactlySupportedForms.extendByZero (le_sup_left : U ≤ U ⊔ V) l η₁
  let eη₂ := compactlySupportedForms.extendByZero (le_sup_right : V ≤ U ⊔ V) l η₂
  have hψ_val : ψ.val.val = RoughForm.extendByZero (U ⊔ V) η₁.val.val +
      RoughForm.extendByZero (U ⊔ V) η₂.val.val := by
    have h := congrArg (fun x : compactlySupportedForms I (U ⊔ V : Opens M) l ↦ x.val.val) hη
    simpa only [Submodule.coe_add, compactlySupportedForms.coe_extendByZero] using h.symm
  have hsplit : integralTopForm (o₁.restrict (U ⊔ V)) (RoughForm.wedge σ.val ψ.val.val) =
      integralTopForm (o₁.restrict U) (RoughForm.wedge (mextDerivₗ I k α).val η₁.val.val) +
      integralTopForm (o₁.restrict V) (RoughForm.wedge (mextDerivₗ I k β).val η₂.val.val) := by
    have hcs₁ := SmoothForm.wedge_mem_compactlySupportedForms σ eη₁.property
    have hcs₂ := SmoothForm.wedge_mem_compactlySupportedForms σ eη₂.property
    have hw₁ : (SmoothForm.wedge σ eη₁.val).val =
        RoughForm.wedge σ.val (RoughForm.extendByZero (U ⊔ V) η₁.val.val) := by
      rw [SmoothForm.coe_wedge, compactlySupportedForms.coe_extendByZero]
    have hw₂ : (SmoothForm.wedge σ eη₂.val).val =
        RoughForm.wedge σ.val (RoughForm.extendByZero (U ⊔ V) η₂.val.val) := by
      rw [SmoothForm.coe_wedge, compactlySupportedForms.coe_extendByZero]
    rw [hψ_val, RoughForm.wedge_add_right, ← hw₁, ← hw₂,
      integralTopForm_add (o₁.restrict (U ⊔ V))
        ((SmoothForm.wedge σ eη₁.val).isSmoothForm.of_le (by simp))
        ((SmoothForm.wedge σ eη₂.val).isSmoothForm.of_le (by simp))
        ((mem_compactlySupportedForms I).mp hcs₁)
        ((mem_compactlySupportedForms I).mp hcs₂),
      hw₁, hw₂, integralTopForm_wedge_extendByZero o₁ le_sup_left σ η₁,
      integralTopForm_wedge_extendByZero o₁ le_sup_right σ η₂, hσU, hσV]
  have hU := integralTopForm_mextDeriv_wedge_eq o (W := U) α η₁
  have hV := integralTopForm_mextDeriv_wedge_eq o (W := V) β η₂
  have hU' : integralTopForm (o₂.restrict U)
      (RoughForm.wedge α.val (compactlySupportedForms.mextDerivₗ I U l η₁).val.val) =
      integralTopForm (o₂.restrict (U ⊓ V))
        (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion inf_le_left)
          (contMDiff_inclusion _) α).val τ.val.val) := by
    rw [← hτU, compactlySupportedForms.coe_extendByZero]
    exact integralTopForm_wedge_extendByZero o₂ inf_le_left α τ
  have hV' : integralTopForm (o₂.restrict V)
      (RoughForm.wedge β.val (compactlySupportedForms.mextDerivₗ I V l η₂).val.val) =
      -integralTopForm (o₂.restrict (U ⊓ V))
        (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion inf_le_right)
          (contMDiff_inclusion _) β).val τ.val.val) := by
    have hneg : (compactlySupportedForms.mextDerivₗ I V l η₂).val.val =
        -(RoughForm.extendByZero V τ.val.val) := by
      have h := congrArg (fun x : compactlySupportedForms I V (l + 1) ↦ x.val.val) hτV
      simpa only [Submodule.coe_neg, compactlySupportedForms.coe_extendByZero] using h.symm
    have hwn : RoughForm.wedge β.val (-(RoughForm.extendByZero V τ.val.val)) =
        (-1 : ℝ) • RoughForm.wedge β.val (RoughForm.extendByZero V τ.val.val) := by
      funext x; ext v
      simp [RoughForm.wedge_apply]
    rw [hneg, hwn, integralTopForm_smul, integralTopForm_wedge_extendByZero o₂ inf_le_right β τ]
    ring
  have hsub : integralTopForm (o₂.restrict (U ⊓ V)) (RoughForm.wedge φ.val τ.val.val) =
      integralTopForm (o₂.restrict (U ⊓ V))
        (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion inf_le_left)
          (contMDiff_inclusion _) α).val τ.val.val) -
      integralTopForm (o₂.restrict (U ⊓ V))
        (RoughForm.wedge (SmoothForm.mpullback (Opens.inclusion inf_le_right)
          (contMDiff_inclusion _) β).val τ.val.val) := by
    rw [← hαβ]
    exact integralTopForm_wedge_sub_left (o₂.restrict (U ⊓ V)) _ _ τ
  rw [hsplit, hU, hV, hU', hV', hsub]
  ring

/-- **Signed Mayer–Vietoris connecting square for Poincaré duality.** For `[φ] ∈ H^k_dR(U ⊓ V)`
and `[ψ] ∈ H^l_c(U ⊔ V)` with `k + l + 1 = dim M`,
`⟨δ_dR [φ], [ψ]⟩_{U ⊔ V} = (-1)^(k+1) ⟨[φ], δ_c [ψ]⟩_{U ⊓ V}`. -/
theorem poincarePairing_mayerVietorisδ {k l : ℕ}
    (o : Manifold.Orientation I M (Fin (k + l + 1))) (U V : Opens M)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    [SigmaCompactSpace ↥(U ⊔ V)] [SigmaCompactSpace ↥(U ⊓ V)]
    (c : deRhamCohomology I (U ⊓ V : Opens M) k)
    (d : compactlySupportedDeRhamCohomology I (U ⊔ V : Opens M) l) :
    poincarePairing I (U ⊔ V : Opens M)
        ((o.reindex (finCongr (by omega : k + l + 1 = (k + 1) + l))).restrict (U ⊔ V))
        (deRhamCohomology.mayerVietorisδ I U V k c) d =
      (-1 : ℝ) ^ (k + 1) *
        poincarePairing I (U ⊓ V : Opens M)
          ((o.reindex (finCongr (by omega : k + l + 1 = k + (l + 1)))).restrict (U ⊓ V))
          c (csMayerVietorisδ I U V l d) := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k c
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I l d
  obtain ⟨⟨α, β⟩, hαβ⟩ := SmoothForm.surjective_mayerVietoris U V φ.val
  rw [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg] at hαβ
  obtain ⟨σ, hσU, hσV⟩ := exists_closedForms_mpullback_eq_mextDerivₗ α β (hαβ ▸ φ.property)
  let ψ₀ : compactlySupportedForms I (U ⊔ V : Opens M) l :=
    ⟨ψ.val, compactlySupportedClosedForms_le_compactlySupportedForms I l ψ.property⟩
  obtain ⟨⟨η₁, η₂⟩, hη⟩ :=
    compactlySupportedForms.surjective_coprod_extendByZero U V ψ₀
  rw [LinearMap.coprod_apply] at hη
  have hdη : compactlySupportedForms.extendByZero (le_sup_left : U ≤ U ⊔ V) (l + 1)
        (compactlySupportedForms.mextDerivₗ I U l η₁) +
      compactlySupportedForms.extendByZero (le_sup_right : V ≤ U ⊔ V) (l + 1)
        (compactlySupportedForms.mextDerivₗ I V l η₂) = 0 := by
    rw [← compactlySupportedForms.mextDerivₗ_extendByZero,
      ← compactlySupportedForms.mextDerivₗ_extendByZero, ← map_add, hη]
    apply Subtype.ext
    rw [compactlySupportedForms.coe_mextDerivₗ, Submodule.coe_zero]
    exact (mem_closedForms_iff_mextDerivₗ_eq_zero I ψ.val).mp
      (compactlySupportedClosedForms_le_closedForms I l ψ.property)
  obtain ⟨τ₀, hτ₀U, hτ₀V⟩ :=
    compactlySupportedForms.extendByZero_add_extendByZero_eq_zero_iff.mp hdη
  have hdτ₀ : compactlySupportedForms.mextDerivₗ I (U ⊓ V : Opens M) (l + 1) τ₀ = 0 :=
    compactlySupportedForms.extendByZero_injective (inf_le_left : U ⊓ V ≤ U) (l + 2) <| by
      rw [map_zero, ← compactlySupportedForms.mextDerivₗ_extendByZero, hτ₀U]
      exact LinearMap.congr_fun (compactlySupportedForms.mextDerivₗ_comp_mextDerivₗ I l) η₁
  let τ : compactlySupportedClosedForms I (U ⊓ V : Opens M) (l + 1) :=
    ⟨τ₀.val, (mem_compactlySupportedClosedForms I).mpr
      ⟨τ₀.property, (mem_closedForms_iff_mextDerivₗ_eq_zero I τ₀.val).mpr
        (by simpa only [compactlySupportedForms.coe_mextDerivₗ, Submodule.coe_zero] using
          congrArg Subtype.val hdτ₀)⟩⟩
  have hτU : compactlySupportedForms.extendByZero (inf_le_left : U ⊓ V ≤ U) (l + 1)
      ⟨τ.val, compactlySupportedClosedForms_le_compactlySupportedForms I (l + 1) τ.property⟩ =
      compactlySupportedForms.mextDerivₗ I U l η₁ := hτ₀U
  have hτV : -compactlySupportedForms.extendByZero (inf_le_right : U ⊓ V ≤ V) (l + 1)
      ⟨τ.val, compactlySupportedClosedForms_le_compactlySupportedForms I (l + 1) τ.property⟩ =
      compactlySupportedForms.mextDerivₗ I V l η₂ := by
    rw [hτ₀V, neg_neg]
  rw [deRhamCohomology.mayerVietorisδ_mk U V φ α β hαβ σ hσU hσV,
    csMayerVietorisδ_mk U V ψ η₁ η₂ hη τ hτU hτV,
    poincarePairing_mk, poincarePairing_mk]
  exact integralTopForm_mayerVietoris_identity o U V φ.val α β hαβ σ.val hσU hσV ψ₀
    η₁ η₂ hη τ₀ hτU hτV

end SignedSquare

end MayerVietoris

end Manifold.DeRham
