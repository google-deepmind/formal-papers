/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hodge.Harmonic
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.HodgeProof
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.DeRham.Sphere

/-!
# Hodge Decomposition, Hodge Isomorphism, Fredholm Alternative, and Sharpness Witnesses

On a compact Hausdorff boundaryless oriented smooth Riemannian manifold $(M, g, o)$ of dimension
$m = k + l$, `TauCeti.Geometry.Manifold.DeRham.Harmonic` proves the formal-adjointness and
orthogonality half of Hodge theory, while `PaperLib.Geometry.Hodge.Harmonic` supplies Hodge
star duality on forms, harmonic spaces, exact/coexact subspaces, and extreme degrees.

This module proves the canonical elliptic-PDE theorem
`TauCeti.hodge_decomposition_and_finite_harmonicForms` under standard Lean axioms (via
`PaperLib.Geometry.Riemannian.HodgeProof`), derives its consequences (unique three-way Hodge
decomposition, the Hodge isomorphism $\mathcal{H}^k(M) \simeq H^k_{\mathrm{dR}}(M)$,
finite-dimensionality and Poincaré duality of de Rham cohomology, Betti-number symmetry, and the
Fredholm alternative $\Omega^k(M) = \ker \Delta \oplus \mathrm{im}\,\Delta$), and provides base-case
verifications on round spheres $S^n$ ($n \ge 1$) and the circle $S^1$ together with non-compact
sharpness counterexamples on $\mathbb{R}$ and $\mathbb{C} \cong \mathbb{R}^2$.

## Main declarations

- `TauCeti.hodge_decomposition_and_finite_harmonicForms`: Hodge decomposition theorem asserting
  $\mathcal{H}^k(M) \sqcup B^k(M) \sqcup B^*_k(M) = \Omega^k(M)$ and
  $\dim_{\mathbb{R}} \mathcal{H}^k(M) < \infty$.
- `TauCeti.hodgeDecomposition_sup_eq_top`, `TauCeti.finite_harmonicForms`,
  `TauCeti.isCompl_harmonicForms_sup_exactForms_coexactForms`,
  `TauCeti.closedForms_eq_harmonicForms_sup_exactForms`,
  `TauCeti.isCompl_closedForms_coexactForms`, `TauCeti.existsUnique_hodge_decomposition`,
  `TauCeti.hodgeDecompositionEquiv`: three-way direct-sum decomposition.
- `TauCeti.harmonicForms.toDeRhamCohomology_surjective`,
  `TauCeti.harmonicForms.toDeRhamCohomology_bijective`,
  `TauCeti.harmonicForms.toDeRhamCohomologyEquiv`, `TauCeti.finite_deRhamCohomology`,
  `TauCeti.finite_deRhamCohomology_of_orientation`, `TauCeti.deRhamCohomology.hodgeStarEquiv`,
  `TauCeti.finrank_deRhamCohomology_eq_of_add_eq`: Hodge isomorphism, finite-dimensionality, and
  Poincaré duality / Betti-number symmetry.
- `TauCeti.range_hodgeLaplacian_eq_exactForms_sup_coexactForms`,
  `TauCeti.isCompl_harmonicForms_range_hodgeLaplacian`, `TauCeti.exists_hodgeLaplacian_eq_iff`,
  `TauCeti.exists_hodgeLaplacian_eq_iff_forall_integralTopForm_inner_eq_zero`:
  Fredholm alternative $\Omega^k(M) = \ker \Delta \oplus \mathrm{im}\,\Delta$ and $L^2$
  orthogonality solvability.
- `TauCeti.hodgeDecomposition_sphere_top`, `TauCeti.hodgeDecomposition_sphere_zero`,
  `TauCeti.harmonicForms_sphere_eq_bot`,
  `TauCeti.harmonicForms.toDeRhamCohomology_bijective_sphere_top`,
  `TauCeti.harmonicForms.toDeRhamCohomology_bijective_sphere_intermediate`,
  `TauCeti.hodgeDecomposition_circle_one`, `TauCeti.hodgeDecomposition_circle_zero`,
  `TauCeti.harmonicForms.toDeRhamCohomology_bijective_circle_one`,
  `TauCeti.finrank_harmonicForms_circle_one`: proved under standard Lean axioms, sphere and circle
  base cases.
- `TauCeti.not_harmonicForms_le_closedForms_real`,
  `TauCeti.not_disjoint_harmonicForms_exactForms_real`,
  `TauCeti.not_nonempty_linearEquiv_harmonicForms_deRhamCohomology_real`,
  `TauCeti.not_finite_harmonicForms_complex_zero`: proved under standard Lean axioms, non-compact
  sharpness counterexamples.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti

/-! ### 1. Canonical Hodge decomposition theorem -/

section MainTheorem

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

/-- **Hodge decomposition and finite-dimensionality of harmonic forms**: on a compact Hausdorff
boundaryless oriented smooth Riemannian manifold `(M, g, o)` of dimension `m = k + l`, every smooth
`k`-form decomposes into a sum of a harmonic `k`-form, an exact `k`-form, and a coexact `k`-form
(`ℋ^k(M) ⊔ B^k(M) ⊔ B*_k(M) = Ω^k(M)`), and the space `ℋ^k(M)` of harmonic `k`-forms is
finite-dimensional over `ℝ`. -/
theorem hodge_decomposition_and_finite_harmonicForms
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤ ∧
      Module.Finite ℝ (harmonicForms o hkl) :=
  hodge_decomposition_and_finite_harmonicForms_proof o hkl

end MainTheorem

/-! ### 2. Corollaries: Hodge isomorphism, Poincaré duality, and Fredholm alternative -/

section Corollaries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {m k l : ℕ}

/-- On a compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension
`m = k + l`, the harmonic, exact, and coexact subspaces span `Ω^k(M)`. -/
theorem hodgeDecomposition_sup_eq_top
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤ :=
  (hodge_decomposition_and_finite_harmonicForms o hkl).1

/-- On a compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension
`m = k + l`, the space `ℋ^k(M)` of harmonic `k`-forms is finite-dimensional over `ℝ`. -/
theorem finite_harmonicForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Module.Finite ℝ (harmonicForms o hkl) :=
  (hodge_decomposition_and_finite_harmonicForms o hkl).2

/-- On a compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension
`m = k + l`, `ℋ^k(M) ⊔ B^k(M)` and `B*_k(M)` are complementary subspaces of `Ω^k(M)`. -/
theorem isCompl_harmonicForms_sup_exactForms_coexactForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    IsCompl (harmonicForms o hkl ⊔ exactForms I M k) (coexactForms o hkl) :=
  ⟨disjoint_harmonicForms_sup_exactForms_coexactForms o hkl,
    codisjoint_iff.2 (hodgeDecomposition_sup_eq_top o hkl)⟩

/-- On a compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension
`m = k + l`, every closed `k`-form splits uniquely as a harmonic `k`-form plus an exact `k`-form:
`Z^k(M) = ℋ^k(M) ⊔ B^k(M)`. -/
theorem closedForms_eq_harmonicForms_sup_exactForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    closedForms I M k = harmonicForms o hkl ⊔ exactForms I M k := by
  have h := closedForms_inf_sup_coexactForms o hkl
  rwa [hodgeDecomposition_sup_eq_top o hkl, inf_top_eq] at h

/-- On a compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension
`m = k + l`, closed forms and coexact forms are complementary subspaces of `Ω^k(M)`. -/
theorem isCompl_closedForms_coexactForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    IsCompl (closedForms I M k) (coexactForms o hkl) := by
  rw [closedForms_eq_harmonicForms_sup_exactForms o hkl]
  exact isCompl_harmonicForms_sup_exactForms_coexactForms o hkl

/-- Under standard Lean axioms, linear addition map `(α, β, γ) ↦ α + β + γ` from `ℋ^k × B^k ×
B*_k` to `Ω^k`. -/
private def hodgeSumMap (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    harmonicForms o hkl × exactForms I M k × coexactForms o hkl →ₗ[ℝ] SmoothForm I M ℝ k where
  toFun p := p.1.val + p.2.1.val + p.2.2.val
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply, smul_add]

private theorem hodgeSumMap_injective (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Function.Injective (hodgeSumMap o hkl) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨α, hα⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩⟩ hsum
  change α + β + γ = 0 at hsum
  have hγ_mem : γ ∈ harmonicForms o hkl ⊔ exactForms I M k := by
    rw [eq_neg_of_add_eq_zero_right hsum]
    exact Submodule.neg_mem _ (Submodule.add_mem_sup hα hβ)
  have hγ0 : γ = 0 :=
    Submodule.disjoint_def.1 (disjoint_harmonicForms_sup_exactForms_coexactForms o hkl) γ hγ_mem hγ
  rw [hγ0, add_zero] at hsum
  have hα_mem : α ∈ exactForms I M k := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact Submodule.neg_mem _ hβ
  have hα0 : α = 0 :=
    Submodule.disjoint_def.1 (disjoint_harmonicForms_exactForms o hkl) α hα hα_mem
  rw [hα0, zero_add] at hsum
  exact Prod.ext (Subtype.ext hα0) (Prod.ext (Subtype.ext hsum) (Subtype.ext hγ0))

private theorem hodgeSumMap_bijective_of_sup_eq_top (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m)
    (hsup : (harmonicForms o hkl ⊔ exactForms I M k) ⊔ coexactForms o hkl = ⊤) :
    Function.Bijective (hodgeSumMap o hkl) :=
  ⟨hodgeSumMap_injective o hkl, fun η ↦ by
    have hη : η ∈ (harmonicForms o hkl ⊔ exactForms I M k) ⊔ coexactForms o hkl := by
      rw [hsup]
      trivial
    rcases Submodule.mem_sup.1 hη with ⟨u, hu, γ, hγ, rfl⟩
    rcases Submodule.mem_sup.1 hu with ⟨α, hα, β, hβ, rfl⟩
    exact ⟨(⟨α, hα⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩), rfl⟩⟩

/-- Bundled `ℝ`-linear Hodge decomposition isomorphism
`ℋ^k(M) × B^k(M) × B*_k(M) ≃ₗ[ℝ] Ω^k(M)` sending `(α, β, γ)` to `α + β + γ`. -/
def hodgeDecompositionEquiv (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    (harmonicForms o hkl × exactForms I M k × coexactForms o hkl) ≃ₗ[ℝ] SmoothForm I M ℝ k :=
  LinearEquiv.ofBijective (hodgeSumMap o hkl)
    (hodgeSumMap_bijective_of_sup_eq_top o hkl (hodgeDecomposition_sup_eq_top o hkl))

/-- Evaluating `hodgeDecompositionEquiv` on `(α, β, γ)` returns the sum `α + β + γ`. -/
@[simp]
theorem hodgeDecompositionEquiv_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (p : harmonicForms o hkl × exactForms I M k × coexactForms o hkl) :
    hodgeDecompositionEquiv o hkl p = p.1.val + p.2.1.val + p.2.2.val := by rfl

/-- **Unique three-way Hodge decomposition**: on a compact Hausdorff boundaryless oriented smooth
Riemannian manifold of dimension `m = k + l`, every smooth `k`-form `η` splits uniquely as
`η = α + β + γ` with `α ∈ ℋ^k(M)`, `β ∈ B^k(M)`, and `γ ∈ B*_k(M)`. -/
theorem existsUnique_hodge_decomposition (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (η : SmoothForm I M ℝ k) :
    ∃! p : harmonicForms o hkl × exactForms I M k × coexactForms o hkl,
      η = p.1.val + p.2.1.val + p.2.2.val := by
  refine ⟨(hodgeDecompositionEquiv o hkl).symm η, ?_, fun p hp ↦ ?_⟩
  · have h := ((hodgeDecompositionEquiv o hkl).apply_symm_apply η).symm
    rwa [hodgeDecompositionEquiv_apply] at h
  · apply (hodgeDecompositionEquiv o hkl).injective
    rw [hodgeDecompositionEquiv_apply, (hodgeDecompositionEquiv o hkl).apply_symm_apply]
    exact hp.symm

/-- **Existence of harmonic representatives**: on a compact Hausdorff boundaryless oriented smooth
Riemannian manifold of dimension `m = k + l`, every de Rham class in `H^k_dR(M)` is represented by
a harmonic `k`-form. -/
theorem harmonicForms.toDeRhamCohomology_surjective
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Function.Surjective (harmonicForms.toDeRhamCohomology o hkl) := fun c ↦ by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k c
  have hφ : φ.val ∈ harmonicForms o hkl ⊔ exactForms I M k :=
    (closedForms_eq_harmonicForms_sup_exactForms o hkl) ▸ φ.property
  rcases Submodule.mem_sup.1 hφ with ⟨α, hα, β, hβ, hsum⟩
  refine ⟨⟨α, hα⟩, ?_⟩
  rw [harmonicForms.toDeRhamCohomology_apply, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff]
  have hsub : α - φ.val = -β := by rw [← hsum]; abel
  simpa only [Submodule.coe_sub, hsub] using Submodule.neg_mem _ hβ

/-- **Hodge isomorphism (bijectivity)**: on a compact Hausdorff boundaryless oriented smooth
Riemannian manifold of dimension `m = k + l`, `ℋ^k(M) → H^k_dR(M)` is bijective. -/
theorem harmonicForms.toDeRhamCohomology_bijective
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Function.Bijective (harmonicForms.toDeRhamCohomology o hkl) :=
  ⟨harmonicForms.toDeRhamCohomology_injective o hkl,
    harmonicForms.toDeRhamCohomology_surjective o hkl⟩

/-- **Hodge isomorphism**: on a compact Hausdorff boundaryless oriented smooth Riemannian manifold
of dimension `m = k + l`, every de Rham cohomology class has a unique harmonic representative,
yielding a canonical `ℝ`-linear equivalence `ℋ^k(M) ≃ₗ[ℝ] H^k_dR(M)`. -/
def harmonicForms.toDeRhamCohomologyEquiv
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    harmonicForms o hkl ≃ₗ[ℝ] deRhamCohomology I M k :=
  LinearEquiv.ofBijective (harmonicForms.toDeRhamCohomology o hkl)
    (harmonicForms.toDeRhamCohomology_bijective o hkl)

/-- The underlying map of `harmonicForms.toDeRhamCohomologyEquiv` is
`harmonicForms.toDeRhamCohomology`. -/
@[simp]
theorem harmonicForms.toDeRhamCohomologyEquiv_apply
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α : harmonicForms o hkl) :
    harmonicForms.toDeRhamCohomologyEquiv o hkl α =
      harmonicForms.toDeRhamCohomology o hkl α := by rfl

/-- On a compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension
`m = k + l`, the de Rham cohomology group `H^k_dR(M)` is finite-dimensional over `ℝ`. -/
theorem finite_deRhamCohomology
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Module.Finite ℝ (deRhamCohomology I M k) :=
  have _ := finite_harmonicForms o hkl
  Module.Finite.equiv (harmonicForms.toDeRhamCohomologyEquiv o hkl)

/-- On a compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension `m`, the
de Rham cohomology group `H^k_dR(M)` is finite-dimensional over `ℝ` in every degree `k : ℕ`. -/
theorem finite_deRhamCohomology_of_orientation
    (o : Manifold.Orientation I M (Fin m)) (k : ℕ) :
    Module.Finite ℝ (deRhamCohomology I M k) := by
  rcases le_or_gt k m with hkm | hmk
  · exact finite_deRhamCohomology o (Nat.add_sub_of_le hkm)
  · have : Subsingleton (deRhamCohomology I M k) :=
      subsingleton_deRhamCohomology_of_finrank_lt I M (by simpa [o.card_eq.symm] using hmk)
    infer_instance

/-- **Poincaré duality via the Hodge star**: on a compact Hausdorff boundaryless oriented smooth
Riemannian manifold of dimension `m = k + l`, conjugating the harmonic Hodge star isomorphism by
the Hodge isomorphism yields an `ℝ`-linear equivalence `H^k_dR(M) ≃ₗ[ℝ] H^l_dR(M)`. -/
def deRhamCohomology.hodgeStarEquiv
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    deRhamCohomology I M k ≃ₗ[ℝ] deRhamCohomology I M l :=
  (harmonicForms.toDeRhamCohomologyEquiv o hkl).symm ≪≫ₗ
    harmonicForms.hodgeStarEquiv o hkl (by omega : l + k = m) ≪≫ₗ
    harmonicForms.toDeRhamCohomologyEquiv o (by omega : l + k = m)

/-- On the cohomology class of a harmonic `k`-form `α`, `deRhamCohomology.hodgeStarEquiv` acts by
the harmonic Hodge star `⋆α`. -/
theorem deRhamCohomology.hodgeStarEquiv_toDeRhamCohomology
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (α : harmonicForms o hkl) :
    deRhamCohomology.hodgeStarEquiv o hkl (harmonicForms.toDeRhamCohomology o hkl α) =
      harmonicForms.toDeRhamCohomology o hlk (harmonicForms.hodgeStarEquiv o hkl hlk α) := by
  have hproof : (by omega : l + k = m) = hlk := Subsingleton.elim _ _
  change harmonicForms.toDeRhamCohomologyEquiv o (by omega : l + k = m)
      (harmonicForms.hodgeStarEquiv o hkl (by omega : l + k = m)
        ((harmonicForms.toDeRhamCohomologyEquiv o hkl).symm
          (harmonicForms.toDeRhamCohomologyEquiv o hkl α))) = _
  rw [hproof, LinearEquiv.symm_apply_apply, harmonicForms.toDeRhamCohomologyEquiv_apply]

/-- **Betti-number symmetry**: on a compact Hausdorff boundaryless oriented smooth Riemannian
manifold of dimension `m = k + l`, complementary de Rham cohomology groups have equal
`ℝ`-dimension: `b_k(M) = b_l(M)`. -/
theorem finrank_deRhamCohomology_eq_of_add_eq
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Module.finrank ℝ (deRhamCohomology I M k) = Module.finrank ℝ (deRhamCohomology I M l) :=
  (deRhamCohomology.hodgeStarEquiv o hkl).finrank_eq

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- Under standard Lean axioms, inclusion `im Δ ≤ B^k ⊔ B*_k` across all four degree regimes. -/
private theorem range_hodgeLaplacian_le_exactForms_sup_coexactForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    LinearMap.range (SmoothForm.hodgeLaplacian o hkl) ≤ exactForms I M k ⊔ coexactForms o hkl := by
  rintro _ ⟨α, rfl⟩
  rcases k with _ | k' <;> rcases l with _ | l'
  · rw [SmoothForm.hodgeLaplacian_zero_zero]; exact zero_mem _
  · rw [SmoothForm.hodgeLaplacian_zero_add_one o hkl (by omega)]
    exact Submodule.mem_sup_right ((mem_coexactForms_add_one o hkl _).2 ⟨mextDerivₗ I 0 α, rfl⟩)
  · rw [SmoothForm.hodgeLaplacian_add_one_zero]
    exact Submodule.mem_sup_left (by rw [exactForms_succ]; exact ⟨_, rfl⟩)
  · rw [SmoothForm.hodgeLaplacian_add_one_add_one o hkl (by omega)]
    exact add_mem
      (Submodule.mem_sup_right ((mem_coexactForms_add_one o hkl _).2 ⟨_, rfl⟩))
      (Submodule.mem_sup_left (by rw [exactForms_succ]; exact ⟨_, rfl⟩))

/-- **Image of the Hodge Laplacian**: on a compact Hausdorff boundaryless oriented smooth Riemannian
manifold of dimension `m = k + l`, `im Δ = B^k(M) ⊔ B*_k(M)`. -/
theorem range_hodgeLaplacian_eq_exactForms_sup_coexactForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    LinearMap.range (SmoothForm.hodgeLaplacian o hkl) = exactForms I M k ⊔ coexactForms o hkl := by
  have hexact : ∀ {p q : ℕ} (hpq : p + q = m),
      exactForms I M p ≤ LinearMap.range (SmoothForm.hodgeLaplacian o hpq) := by
    intro p q hpq
    rcases p with _ | p'
    · rw [exactForms_zero]; exact bot_le
    · intro η hη
      rw [exactForms_succ, LinearMap.mem_range] at hη
      obtain ⟨α, rfl⟩ := hη
      obtain ⟨⟨⟨h, hh⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩⟩, hαeq⟩ :=
        (hodgeDecompositionEquiv o (by omega : p' + (q + 1) = m)).surjective α
      rw [hodgeDecompositionEquiv_apply] at hαeq
      subst hαeq
      have hdh : mextDerivₗ I p' h = 0 :=
        (mem_closedForms_iff_mextDerivₗ_eq_zero I h).1
          (harmonicForms_le_closedForms o (by omega : p' + (q + 1) = m) hh)
      have hdβ : mextDerivₗ I p' β = 0 :=
        (mem_closedForms_iff_mextDerivₗ_eq_zero I β).1 (exactForms_le_closedForms I p' hβ)
      obtain ⟨ψ, rfl⟩ := (mem_coexactForms_add_one o (by omega : p' + (q + 1) = m) γ).1 hγ
      obtain ⟨⟨⟨h', hh'⟩, ⟨β', hβ'⟩, ⟨γ', hγ'⟩⟩, hψeq⟩ :=
        (hodgeDecompositionEquiv o hpq).surjective ψ
      rw [hodgeDecompositionEquiv_apply] at hψeq
      subst hψeq
      have hdstar_h' := codifferential_eq_zero_of_mem_harmonicForms o hpq hh'
      have hdstar_γ' := codifferential_eq_zero_of_mem_coexactForms o hpq hγ'
      have hdβ' : mextDerivₗ I (p' + 1) β' = 0 :=
        (mem_closedForms_iff_mextDerivₗ_eq_zero I β').1
          (exactForms_le_closedForms I (p' + 1) hβ')
      refine ⟨β', ?_⟩
      have htarget :
          mextDerivₗ I p' (h + β + SmoothForm.codifferential o hpq (h' + β' + γ')) =
            mextDerivₗ I p' (SmoothForm.codifferential o hpq β') := by
        simp only [map_add, hdh, hdβ, hdstar_h', hdstar_γ', zero_add, add_zero]
      rw [htarget]
      rcases q with _ | q'
      · rw [SmoothForm.hodgeLaplacian_add_one_zero]
      · rw [SmoothForm.hodgeLaplacian_add_one_add_one o hpq (by omega), hdβ', map_zero, zero_add]
  refine le_antisymm (range_hodgeLaplacian_le_exactForms_sup_coexactForms o hkl)
    (sup_le (hexact hkl) fun η hη ↦ ?_)
  have hlk : l + k = m := by omega
  rw [← SmoothForm.map_hodgeStar_exactForms o hlk hkl, Submodule.mem_map] at hη
  rcases hη with ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, rfl⟩ := hexact hlk hφ
  exact ⟨SmoothForm.hodgeStar o hlk ψ, (SmoothForm.hodgeStar_hodgeLaplacian o hlk hkl ψ).symm⟩

/-- Under standard Lean axioms, disjointness of `ℋ^k` from `B^k ⊔ B*_k`. -/
private theorem disjoint_harmonicForms_exactForms_sup_coexactForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Disjoint (harmonicForms o hkl) (exactForms I M k ⊔ coexactForms o hkl) := by
  rw [Submodule.disjoint_def]
  intro α hα hα'
  rcases Submodule.mem_sup.1 hα' with ⟨β, hβ, γ, hγ, hsum⟩
  have hγ_mem : γ ∈ harmonicForms o hkl ⊔ exactForms I M k := by
    have hsub : α - β = γ := by rw [← hsum]; abel
    rw [← hsub]
    exact sub_mem (Submodule.mem_sup_left hα) (Submodule.mem_sup_right hβ)
  have hγ0 := Submodule.disjoint_def.1
    (disjoint_harmonicForms_sup_exactForms_coexactForms o hkl) γ hγ_mem hγ
  rw [hγ0, add_zero] at hsum
  exact Submodule.disjoint_def.1 (disjoint_harmonicForms_exactForms o hkl) α hα (hsum ▸ hβ)

/-- **Fredholm alternative for the Hodge Laplacian**: on a compact Hausdorff boundaryless oriented
smooth Riemannian manifold of dimension `m = k + l`, `Ω^k(M) = ker Δ ⊕ im Δ`. -/
theorem isCompl_harmonicForms_range_hodgeLaplacian
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    IsCompl (harmonicForms o hkl) (LinearMap.range (SmoothForm.hodgeLaplacian o hkl)) := by
  rw [range_hodgeLaplacian_eq_exactForms_sup_coexactForms o hkl]
  exact ⟨disjoint_harmonicForms_exactForms_sup_coexactForms o hkl,
    codisjoint_iff.2 (by rw [← sup_assoc]; exact hodgeDecomposition_sup_eq_top o hkl)⟩

/-- **Solvability of the Poisson equation `Δα = η`**: on a compact Hausdorff boundaryless oriented
smooth Riemannian manifold of dimension `m = k + l`, a smooth `k`-form `η` lies in the range of
`Δ` if and only if `η ∈ B^k(M) ⊔ B*_k(M)`. -/
theorem exists_hodgeLaplacian_eq_iff
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (η : SmoothForm I M ℝ k) :
    (∃ α, SmoothForm.hodgeLaplacian o hkl α = η) ↔ η ∈ exactForms I M k ⊔ coexactForms o hkl := by
  rw [← LinearMap.mem_range, range_hodgeLaplacian_eq_exactForms_sup_coexactForms o hkl]

/-- standard Lean axioms `L²`-orthogonality of `B^k(M) ⊔ B*_k(M)` against every harmonic
`k`-form. -/
private theorem integralTopForm_inner_eq_zero_of_mem_exactForms_sup_coexactForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    {φ h : SmoothForm I M ℝ k}
    (hφ : φ ∈ exactForms I M k ⊔ coexactForms o hkl) (hh : h ∈ harmonicForms o hkl) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (φ.val x) (h.val x) •
      riemannianVolumeForm o x) = 0 := by
  rcases Submodule.mem_sup.1 hφ with ⟨β, hβ, γ, hγ, rfl⟩
  rw [SmoothForm.integralTopForm_inner_add_left o hkl β γ h
    (.inr (by simp [compactlySupportedForms_eq_top]))]
  have hβ0 : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (β.val x)
      (h.val x) •
      riemannianVolumeForm o x) = 0 := by
    rcases k with _ | k'
    · rw [exactForms_zero, Submodule.mem_bot] at hβ
      subst hβ
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, LinearMap.map_zero₂, zero_smul]
      exact integralTopForm_zero o
    · rw [exactForms_succ, LinearMap.mem_range] at hβ
      obtain ⟨ψ, rfl⟩ := hβ
      exact SmoothForm.integralTopForm_inner_mextDeriv_eq_zero_of_codifferential_eq_zero o hkl ψ
        (codifferential_eq_zero_of_mem_harmonicForms o hkl hh)
        (.inl (by simp [compactlySupportedForms_eq_top]))
  have hγ0 : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (γ.val x)
      (h.val x) •
      riemannianVolumeForm o x) = 0 := by
    rcases l with _ | l'
    · rw [coexactForms_zero, Submodule.mem_bot] at hγ
      subst hγ
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, LinearMap.map_zero₂, zero_smul]
      exact integralTopForm_zero o
    · obtain ⟨ψ, rfl⟩ := (mem_coexactForms_add_one o hkl γ).1 hγ
      rw [RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o]
      exact SmoothForm.integralTopForm_inner_codifferential_eq_zero_of_mextDeriv_eq_zero o
        (by omega : k + 1 + l' = m)
        ((mem_closedForms_iff_mextDerivₗ_eq_zero I h).1 (harmonicForms_le_closedForms o hkl hh)) ψ
        (.inr (by simp [compactlySupportedForms_eq_top]))
  rw [hβ0, hγ0, add_zero]

/-- **Fredholm alternative solvability (`L²`-orthogonality criterion)**: on a compact Hausdorff
boundaryless oriented smooth Riemannian manifold of positive dimension `m = k + l`, the Poisson
equation `Δα = η` admits a smooth solution `α` if and only if `η` is `L²`-orthogonal to every
harmonic `k`-form (`∫_M ⟨η, h⟩ vol = 0` for all `h ∈ ℋ^k(M)`). -/
theorem exists_hodgeLaplacian_eq_iff_forall_integralTopForm_inner_eq_zero [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (η : SmoothForm I M ℝ k) :
    (∃ α, SmoothForm.hodgeLaplacian o hkl α = η) ↔
      ∀ h ∈ harmonicForms o hkl,
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (η.val x) (h.val x) •
          riemannianVolumeForm o x) = 0 := by
  rw [exists_hodgeLaplacian_eq_iff o hkl η]
  refine ⟨fun hη h hh ↦
    integralTopForm_inner_eq_zero_of_mem_exactForms_sup_coexactForms o hkl hη hh, fun horth ↦ ?_⟩
  obtain ⟨⟨⟨h₀, hh₀⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩⟩, hηeq⟩ := (hodgeDecompositionEquiv o hkl).surjective η
  rw [hodgeDecompositionEquiv_apply] at hηeq
  have hsum : η = h₀ + (β + γ) := by rw [← hηeq, add_assoc]
  have hβγ : β + γ ∈ exactForms I M k ⊔ coexactForms o hkl := Submodule.add_mem_sup hβ hγ
  have hself : integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
      (h₀.val x) (h₀.val x) • riemannianVolumeForm o x) = 0 := by
    have h0 := horth h₀ hh₀
    rw [hsum, SmoothForm.integralTopForm_inner_add_left o hkl h₀ (β + γ) h₀
      (.inr (by simp [compactlySupportedForms_eq_top])),
      integralTopForm_inner_eq_zero_of_mem_exactForms_sup_coexactForms o hkl hβγ hh₀,
      add_zero] at h0
    exact h0
  have hh₀0 : h₀ = 0 :=
    (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl
      (by simp [compactlySupportedForms_eq_top])).1 hself
  rw [hsum, hh₀0, zero_add]
  exact hβγ

end Corollaries

/-! ### 3. Base-case (under standard Lean axioms) witnesses: round spheres `Sⁿ` and the circle `S¹`
-/

section StandardAxiomsBaseCases

section TopAndZeroFromOneDim

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {m : ℕ}

/-- Under standard Lean axioms, top-degree Hodge isomorphism whenever `m ≥ 1`, `M` is nonempty,
and
`dim H^m_dR(M) = 1`. -/
private theorem toDeRhamCohomology_bijective_top_of_finrank_eq_one
    [NeZero m] [Nonempty M] (o : Manifold.Orientation I M (Fin m))
    (hfin : Module.finrank ℝ (deRhamCohomology I M m) = 1) :
    Function.Bijective (harmonicForms.toDeRhamCohomology o (Nat.add_zero m)) := by
  refine ⟨harmonicForms.toDeRhamCohomology_injective o (Nat.add_zero m), ?_⟩
  have _ : Module.Finite ℝ (deRhamCohomology I M m) := Module.finite_of_finrank_eq_succ hfin
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have hle : Module.finrank ℝ (LinearMap.range
      (harmonicForms.toDeRhamCohomology o (Nat.add_zero m))) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq hfin
  have hne : LinearMap.range (harmonicForms.toDeRhamCohomology o (Nat.add_zero m)) ≠ ⊥ := by
    intro hbot
    have hmem : deRhamCohomology.mk I m
        ⟨SmoothForm.riemannianVolumeForm o, SmoothForm.riemannianVolumeForm_mem_closedForms o⟩ ∈
        LinearMap.range (harmonicForms.toDeRhamCohomology o (Nat.add_zero m)) :=
      ⟨⟨SmoothForm.riemannianVolumeForm o,
        SmoothForm.riemannianVolumeForm_mem_harmonicForms o (Nat.add_zero m)⟩,
        harmonicForms.toDeRhamCohomology_apply o (Nat.add_zero m) _⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact SmoothForm.deRhamCohomology_mk_riemannianVolumeForm_ne_zero o hmem
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have _ : Module.Finite ℝ
      (LinearMap.range (harmonicForms.toDeRhamCohomology o (Nat.add_zero m))) :=
    FiniteDimensional.finiteDimensional_submodule _
  have hpos : 0 < Module.finrank ℝ (LinearMap.range
      (harmonicForms.toDeRhamCohomology o (Nat.add_zero m))) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨b, hb⟩, fun h ↦ hb0 (congrArg Subtype.val h)⟩
  omega

/-- Under standard Lean axioms, top-degree Hodge decomposition deduced from surjectivity of
`ℋ^m(M) → H^m_dR(M)`. -/
private theorem hodgeDecomposition_top_of_surjective
    (o : Manifold.Orientation I M (Fin m))
    (hsurj : Function.Surjective (harmonicForms.toDeRhamCohomology o (Nat.add_zero m))) :
    harmonicForms o (Nat.add_zero m) ⊔ exactForms I M m ⊔ coexactForms o (Nat.add_zero m) = ⊤ := by
  rw [coexactForms_zero, sup_bot_eq, eq_top_iff]
  intro η _
  have hcl : η ∈ closedForms I M m :=
    mem_closedForms_of_finrank_le I (by simpa using o.card_eq.symm.le) η
  obtain ⟨α, hα⟩ := hsurj (deRhamCohomology.mk I m ⟨η, hcl⟩)
  rw [harmonicForms.toDeRhamCohomology_apply, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff] at hα
  have hη : η = α.val + -(α.val - η) := by abel
  rw [hη]
  exact Submodule.add_mem_sup α.property (Submodule.neg_mem _ hα)

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- Under standard Lean axioms, degree-`0` Hodge decomposition obtained from top-degree Hodge
decomposition by
applying the smooth Hodge star isomorphism. -/
private theorem hodgeDecomposition_zero_of_top
    (o : Manifold.Orientation I M (Fin m))
    (htop : harmonicForms o (Nat.add_zero m) ⊔ exactForms I M m ⊔
      coexactForms o (Nat.add_zero m) = ⊤) :
    harmonicForms o (Nat.zero_add m) ⊔ exactForms I M 0 ⊔ coexactForms o (Nat.zero_add m) = ⊤ := by
  have hmap := congrArg (Submodule.map (SmoothForm.hodgeStar o (Nat.add_zero m))) htop
  rw [Submodule.map_sup, Submodule.map_sup, SmoothForm.map_hodgeStar_harmonicForms,
    SmoothForm.map_hodgeStar_exactForms, SmoothForm.map_hodgeStar_coexactForms,
    Submodule.map_top, LinearMap.range_eq_top.2
      (SmoothForm.hodgeStar_surjective o (Nat.add_zero m))] at hmap
  simpa only [exactForms_zero, sup_bot_eq] using hmap

end TopAndZeroFromOneDim

section SphereBaseCases

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- **Top-degree Hodge isomorphism on the round sphere `Sⁿ` (`n ≥ 1`, in Lean with standard
axioms)**: the harmonic
top-degree forms map bijectively onto `H^n_dR(Sⁿ)`. -/
theorem harmonicForms.toDeRhamCohomology_bijective_sphere_top [FiniteDimensional ℝ E]
    (o : Orientation ℝ E (Fin (n + 1))) (hn : 0 < n) :
    Function.Bijective
      (harmonicForms.toDeRhamCohomology o.sphereOrientation (Nat.add_zero n)) := by
  have _ : NeZero n := ⟨hn.ne'⟩
  have _ : Nontrivial E :=
    Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = n + 1)
  have _ : Nonempty (Metric.sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact toDeRhamCohomology_bijective_top_of_finrank_eq_one o.sphereOrientation
    (finrank_deRhamCohomology_sphere_self hn)

/-- **Top-degree Hodge decomposition on the round sphere `Sⁿ` (`n ≥ 1`, in Lean with standard
axioms)**:
`ℋ^n(Sⁿ) ⊔ B^n(Sⁿ) ⊔ B*_n(Sⁿ) = Ω^n(Sⁿ)`. -/
theorem hodgeDecomposition_sphere_top
    (o : Orientation ℝ E (Fin (n + 1))) (hn : 0 < n) :
    harmonicForms o.sphereOrientation (Nat.add_zero n) ⊔
      exactForms (𝓡 n) (Metric.sphere (0 : E) 1) n ⊔
      coexactForms o.sphereOrientation (Nat.add_zero n) = ⊤ := by
  have _ : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  exact hodgeDecomposition_top_of_surjective o.sphereOrientation
    (harmonicForms.toDeRhamCohomology_bijective_sphere_top o hn).2

/-- **Degree-`0` Hodge decomposition on the round sphere `Sⁿ` (`n ≥ 1`, in Lean with standard
axioms)**:
`ℋ^0(Sⁿ) ⊔ B^0(Sⁿ) ⊔ B*_0(Sⁿ) = Ω^0(Sⁿ)`, proved by applying the smooth Hodge star to the
top-degree decomposition. -/
theorem hodgeDecomposition_sphere_zero
    (o : Orientation ℝ E (Fin (n + 1))) (hn : 0 < n) :
    harmonicForms o.sphereOrientation (Nat.zero_add n) ⊔
      exactForms (𝓡 n) (Metric.sphere (0 : E) 1) 0 ⊔
      coexactForms o.sphereOrientation (Nat.zero_add n) = ⊤ :=
  hodgeDecomposition_zero_of_top o.sphereOrientation (hodgeDecomposition_sphere_top o hn)

/-- **Vanishing of intermediate harmonic forms on the round sphere `Sⁿ` (in Lean with standard
axioms)**: for
`0 < k < n`, `ℋ^k(Sⁿ) = ⊥`. -/
theorem harmonicForms_sphere_eq_bot
    (o : Orientation ℝ E (Fin (n + 1))) {k l : ℕ} (hkl : k + l = n) (hk : 0 < k) (hkn : k < n) :
    harmonicForms o.sphereOrientation hkl = ⊥ := by
  have _ : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have _ : Subsingleton (deRhamCohomology (𝓡 n) (Metric.sphere (0 : E) 1) k) :=
    subsingleton_deRhamCohomology_sphere hk hkn
  rw [eq_bot_iff]
  intro α hα
  have h0 : (⟨α, hα⟩ : harmonicForms o.sphereOrientation hkl) = 0 :=
    harmonicForms.toDeRhamCohomology_injective o.sphereOrientation hkl (Subsingleton.elim _ _)
  exact congrArg Subtype.val h0

/-- **Intermediate-degree Hodge isomorphism on the round sphere `Sⁿ` (in Lean with standard
axioms)**: for `0 < k < n`,
`ℋ^k(Sⁿ) → H^k_dR(Sⁿ)` is bijective (both spaces vanish). -/
theorem harmonicForms.toDeRhamCohomology_bijective_sphere_intermediate [FiniteDimensional ℝ E]
    (o : Orientation ℝ E (Fin (n + 1))) {k l : ℕ} (hkl : k + l = n) (hk : 0 < k) (hkn : k < n) :
    Function.Bijective (harmonicForms.toDeRhamCohomology o.sphereOrientation hkl) := by
  have _ : Subsingleton (deRhamCohomology (𝓡 n) (Metric.sphere (0 : E) 1) k) :=
    subsingleton_deRhamCohomology_sphere hk hkn
  exact ⟨harmonicForms.toDeRhamCohomology_injective o.sphereOrientation hkl,
    Function.surjective_to_subsingleton _⟩

end SphereBaseCases

section CircleBaseCases

attribute [local instance] finrank_real_complex_fact'

/-- Local round Riemannian bundle instance on `Circle` for circle Hodge theory. -/
local instance instRiemannianBundleCircleHodge :
    RiemannianBundle (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  instRiemannianBundleSphere (E := ℂ) (n := 1)

/-- Local smooth Riemannian bundle instance on `Circle` for circle Hodge theory. -/
local instance instIsContMDiffRiemannianBundleCircleHodge :
    IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
  instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)

/-- Under standard Lean axioms, identification `dim H¹_dR(S¹) = 1` via
`TauCeti.finrank_deRhamCohomology_sphere_self`. -/
private theorem finrank_deRhamCohomology_circle_one :
    Module.finrank ℝ (deRhamCohomology (𝓡 1) Circle 1) = 1 :=
  finrank_deRhamCohomology_sphere_self (E := ℂ) (n := 1) one_pos

/-- **Degree-`1` Hodge isomorphism on the round circle `S¹ = Circle` (in Lean with standard
axioms)**:
`ℋ¹(S¹) → H¹_dR(S¹)` is bijective. -/
theorem harmonicForms.toDeRhamCohomology_bijective_circle_one :
    Function.Bijective (harmonicForms.toDeRhamCohomology circleOrientation (Nat.add_zero 1)) :=
  toDeRhamCohomology_bijective_top_of_finrank_eq_one circleOrientation
    finrank_deRhamCohomology_circle_one

/-- **Degree-`1` Hodge decomposition on the round circle `S¹ = Circle` (in Lean with standard
axioms)**:
`ℋ¹(S¹) ⊔ B¹(S¹) ⊔ B*_1(S¹) = Ω¹(S¹)`. -/
theorem hodgeDecomposition_circle_one :
    harmonicForms circleOrientation (Nat.add_zero 1) ⊔ exactForms (𝓡 1) Circle 1 ⊔
      coexactForms circleOrientation (Nat.add_zero 1) = ⊤ :=
  hodgeDecomposition_top_of_surjective circleOrientation
    harmonicForms.toDeRhamCohomology_bijective_circle_one.2

/-- **Degree-`0` Hodge decomposition on the round circle `S¹ = Circle` (in Lean with standard
axioms)**:
`ℋ⁰(S¹) ⊔ B⁰(S¹) ⊔ B*_0(S¹) = Ω⁰(S¹)`. -/
theorem hodgeDecomposition_circle_zero :
    harmonicForms circleOrientation (Nat.zero_add 1) ⊔ exactForms (𝓡 1) Circle 0 ⊔
      coexactForms circleOrientation (Nat.zero_add 1) = ⊤ :=
  hodgeDecomposition_zero_of_top circleOrientation hodgeDecomposition_circle_one

/-- **Dimension of harmonic `1`-forms on the round circle `S¹ = Circle` (in Lean with standard
axioms)**:
`dim_ℝ ℋ¹(S¹) = 1`. -/
theorem finrank_harmonicForms_circle_one :
    Module.finrank ℝ (harmonicForms circleOrientation (Nat.add_zero 1)) = 1 :=
  finrank_harmonicForms_top_harmonic circleOrientation (Nat.add_zero 1)

end CircleBaseCases

end StandardAxiomsBaseCases

/-! ### 4. Under standard Lean axioms, non-compact sharpness counterexamples on `ℝ` and `ℂ` -/

section NonCompactCounterexamples

section RealLineCounterexamples

/-- The linear coordinate function `x ↦ x` on `ℝ` packaged as a smooth `0`-form. -/
def realLinearZeroForm : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 0 :=
  SmoothForm.ofFunction (ContMDiffMap.id)

/-- Definitional formula for `realLinearZeroForm` as the smooth `0`-form of `ContMDiffMap.id`. -/
theorem realLinearZeroForm_def :
    realLinearZeroForm = SmoothForm.ofFunction (ContMDiffMap.id) := by
  rfl

/-- Pointwise evaluation of the linear coordinate `0`-form `realLinearZeroForm` at `x : ℝ`. -/
@[simp]
theorem realLinearZeroForm_apply (x : ℝ) (v : Fin 0 → TangentSpace 𝓘(ℝ, ℝ) x) :
    realLinearZeroForm.val x v = x := by
  rw [realLinearZeroForm_def, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  rfl

/-- On non-compact `ℝ`, the coordinate `0`-form `x` is harmonic (`Δx = -x'' = 0`). -/
theorem realLinearZeroForm_mem_harmonicForms :
    realLinearZeroForm ∈ harmonicForms Manifold.Orientation.real (Nat.zero_add 1) := by
  rw [mem_harmonicForms]
  apply Subtype.ext
  rw [SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami]
  funext x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hfun : (fun y : ℝ ↦ realLinearZeroForm.val y 0) = id :=
    funext fun y ↦ realLinearZeroForm_apply y 0
  have hid : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := deriv_id''
  rw [hfun, RoughForm.ofFunction_apply, Pi.neg_apply,
    Manifold.laplaceBeltrami_eq_laplacian (contDiff_id : ContDiff ℝ 2 (id : ℝ → ℝ)) x,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    iteratedDeriv_succ, iteratedDeriv_one, hid, deriv_const, neg_zero]
  rfl

/-- On `ℝ`, the coordinate `0`-form `x` is not closed (`dx ≠ 0`). -/
theorem realLinearZeroForm_notMem_closedForms :
    realLinearZeroForm ∉ closedForms 𝓘(ℝ, ℝ) ℝ 0 := by
  intro hcl
  have hloc := (mem_closedForms_zero_iff 𝓘(ℝ, ℝ) realLinearZeroForm).1 hcl
  have h01 := hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (0 : ℝ)) (mem_univ 1)
  simp only [realLinearZeroForm_apply] at h01
  exact zero_ne_one h01

/-- **Sharpness of compactness (degree `0`)**: on non-compact `ℝ`, harmonic `0`-forms are not
contained in closed `0`-forms (`ℋ⁰(ℝ) ⊈ Z⁰(ℝ)`). -/
theorem not_harmonicForms_le_closedForms_real :
    ¬ harmonicForms Manifold.Orientation.real (Nat.zero_add 1) ≤ closedForms 𝓘(ℝ, ℝ) ℝ 0 :=
  fun h ↦ realLinearZeroForm_notMem_closedForms (h realLinearZeroForm_mem_harmonicForms)

/-- The exterior derivative `dx` of the coordinate function `x` on `ℝ`. -/
def realDxOneForm : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, ℝ) 0 realLinearZeroForm

/-- Definitional formula for `realDxOneForm` as `d(realLinearZeroForm)`. -/
theorem realDxOneForm_def : realDxOneForm = mextDerivₗ 𝓘(ℝ, ℝ) 0 realLinearZeroForm := by rfl

/-- The `1`-form `dx` on `ℝ` is exact. -/
theorem realDxOneForm_mem_exactForms : realDxOneForm ∈ exactForms 𝓘(ℝ, ℝ) ℝ 1 := by
  rw [exactForms_succ]; exact ⟨realLinearZeroForm, rfl⟩

/-- The `1`-form `dx` on `ℝ` is harmonic (`Δ₁(dx) = d(d* dx) = d(Δ₀ x) = 0`). -/
theorem realDxOneForm_mem_harmonicForms :
    realDxOneForm ∈ harmonicForms Manifold.Orientation.real (Nat.add_zero 1) := by
  rw [mem_harmonicForms, realDxOneForm_def, SmoothForm.hodgeLaplacian_add_one_zero]
  have h0 : SmoothForm.codifferential Manifold.Orientation.real (Nat.add_zero 1)
      (mextDerivₗ 𝓘(ℝ, ℝ) 0 realLinearZeroForm) = 0 := by
    rw [← SmoothForm.hodgeLaplacian_zero_add_one Manifold.Orientation.real (Nat.zero_add 1)
      (Nat.add_zero 1) realLinearZeroForm]
    exact (mem_harmonicForms Manifold.Orientation.real (Nat.zero_add 1) realLinearZeroForm).1
      realLinearZeroForm_mem_harmonicForms
  rw [h0, map_zero]

/-- The `1`-form `dx` on `ℝ` is nonzero. -/
theorem realDxOneForm_ne_zero : realDxOneForm ≠ 0 := fun h0 ↦
  realLinearZeroForm_notMem_closedForms
    ((mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, ℝ) realLinearZeroForm).2
      (realDxOneForm_def ▸ h0))

/-- **Sharpness of compactness (degree `1`, disjointness)**: on non-compact `ℝ`, harmonic and exact
`1`-forms are not disjoint (`0 ≠ dx ∈ ℋ¹(ℝ) ∩ B¹(ℝ)`). -/
theorem not_disjoint_harmonicForms_exactForms_real :
    ¬ Disjoint (harmonicForms Manifold.Orientation.real (Nat.add_zero 1))
      (exactForms 𝓘(ℝ, ℝ) ℝ 1) := fun hdisj ↦
  realDxOneForm_ne_zero (Submodule.disjoint_def.1 hdisj realDxOneForm
    realDxOneForm_mem_harmonicForms realDxOneForm_mem_exactForms)

/-- **Sharpness of compactness (degree `1`, Hodge isomorphism)**: on non-compact `ℝ`, there is no
`ℝ`-linear isomorphism between `ℋ¹(ℝ)` (nontrivial) and `H¹_dR(ℝ)` (trivial). -/
theorem not_nonempty_linearEquiv_harmonicForms_deRhamCohomology_real :
    ¬ Nonempty (harmonicForms Manifold.Orientation.real (Nat.add_zero 1) ≃ₗ[ℝ]
      deRhamCohomology 𝓘(ℝ, ℝ) ℝ 1) := by
  rintro ⟨e⟩
  have _ : Subsingleton (deRhamCohomology 𝓘(ℝ, ℝ) ℝ 1) :=
    subsingleton_deRhamCohomology_normedSpace ℝ 0
  have h0 : (⟨realDxOneForm, realDxOneForm_mem_harmonicForms⟩ :
      harmonicForms Manifold.Orientation.real (Nat.add_zero 1)) = 0 :=
    e.injective (Subsingleton.elim _ _)
  exact realDxOneForm_ne_zero (congrArg Subtype.val h0)

end RealLineCounterexamples

section ComplexPlaneCounterexample

private theorem contMDiff_re_pow (n : ℕ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z : ℂ ↦ (z ^ n).re) :=
  (Complex.reCLM.contDiff.comp
    (((contDiff_id (𝕜 := ℂ) (E := ℂ)).pow n).restrict_scalars ℝ)).contMDiff

private def complexHarmonicPolyFun (n : ℕ) : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z : ℂ ↦ (z ^ n).re, contMDiff_re_pow n⟩

/-- The harmonic polynomial `z ↦ Re(zⁿ)` on `ℂ ≅ ℝ²` packaged as a smooth `0`-form. -/
def complexHarmonicPolyZeroForm (n : ℕ) : SmoothForm 𝓘(ℝ, ℂ) ℂ ℝ 0 :=
  SmoothForm.ofFunction (complexHarmonicPolyFun n)

/-- Pointwise evaluation of the harmonic polynomial `0`-form `z ↦ Re(zⁿ)` at `z : ℂ`. -/
@[simp]
theorem complexHarmonicPolyZeroForm_apply (n : ℕ) (z : ℂ)
    (v : Fin 0 → TangentSpace 𝓘(ℝ, ℂ) z) :
    (complexHarmonicPolyZeroForm n).val z v = (z ^ n).re := by
  have h : complexHarmonicPolyZeroForm n = SmoothForm.ofFunction (complexHarmonicPolyFun n) := rfl
  rw [h, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  rfl

/-- For every `n : ℕ` and every orientation `o` of `ℂ`, the polynomial `0`-form `z ↦ Re(zⁿ)` is
harmonic on `ℂ ≅ ℝ²`. -/
theorem complexHarmonicPolyZeroForm_mem_harmonicForms
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ (Fin 2)) (n : ℕ) :
    complexHarmonicPolyZeroForm n ∈ harmonicForms o (Nat.zero_add 2) := by
  rw [mem_harmonicForms]
  apply Subtype.ext
  rw [SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami]
  funext z
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hfun : (fun w : ℂ ↦ (complexHarmonicPolyZeroForm n).val w 0) = fun w : ℂ ↦ (w ^ n).re :=
    funext fun w ↦ complexHarmonicPolyZeroForm_apply n w 0
  have hsmooth : ContDiff ℝ 2 (fun w : ℂ ↦ (w ^ n).re) :=
    Complex.reCLM.contDiff.comp (((contDiff_id (𝕜 := ℂ) (E := ℂ)).pow n).restrict_scalars ℝ)
  have hlap := ((analyticAt_id (𝕜 := ℂ) (z := z)).pow n).harmonicAt_re.2.self_of_nhds
  simp only [Pi.zero_apply, Pi.pow_apply, id_eq] at hlap
  rw [hfun, RoughForm.ofFunction_apply, Pi.neg_apply,
    Manifold.laplaceBeltrami_eq_laplacian hsmooth z, hlap, neg_zero]
  rfl

/-- The family `{z ↦ Re(zⁿ)}_{n ∈ ℕ}` of smooth `0`-forms on `ℂ` is `ℝ`-linearly independent. -/
theorem linearIndependent_complexHarmonicPolyZeroForm :
    LinearIndependent ℝ complexHarmonicPolyZeroForm := by
  rw [linearIndependent_iff']
  intro s c hsum i hi
  let p : Polynomial ℝ := ∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ j
  have hpeval : ∀ t : ℝ, Polynomial.eval t p = 0 := fun t ↦ by
    have ht := congrArg (fun φ : SmoothForm 𝓘(ℝ, ℂ) ℂ ℝ 0 ↦ φ.val (t : ℂ) 0) hsum
    have hval : (∑ j ∈ s, c j • complexHarmonicPolyZeroForm j).val (t : ℂ) 0 =
        ∑ j ∈ s, c j * t ^ j := by
      simp only [Submodule.coe_sum, Finset.sum_apply, sum_apply,
        Submodule.coe_smul, Pi.smul_apply, smul_apply,
        complexHarmonicPolyZeroForm_apply, smul_eq_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hval, ZeroMemClass.coe_zero, Pi.zero_apply, FunLike.coe_zero,
      Pi.zero_apply] at ht
    change Polynomial.evalRingHom t p = 0
    simp only [p, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    exact ht
  have hp0 : p = 0 := Polynomial.funext fun t ↦ by rw [hpeval t, Polynomial.eval_zero]
  have hcoeff : p.coeff i = c i := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (fun hi' ↦ (hi' hi).elim)]
    simp
  rw [← hcoeff, hp0, Polynomial.coeff_zero]

/-- **Sharpness of compactness (finite-dimensionality)**: on non-compact `ℂ ≅ ℝ²`, the space
`ℋ⁰(ℂ)` of harmonic `0`-forms is infinite-dimensional over `ℝ`. -/
theorem not_finite_harmonicForms_complex_zero
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ (Fin 2)) :
    ¬ Module.Finite ℝ (harmonicForms o (Nat.zero_add 2)) := by
  intro hfin
  let f : ℕ → harmonicForms o (Nat.zero_add 2) :=
    fun n ↦ ⟨complexHarmonicPolyZeroForm n, complexHarmonicPolyZeroForm_mem_harmonicForms o n⟩
  have hf : LinearIndependent ℝ f :=
    LinearIndependent.of_comp (harmonicForms o (Nat.zero_add 2)).subtype
      linearIndependent_complexHarmonicPolyZeroForm
  have _ : Finite ℕ := hf.finite
  exact _root_.not_finite ℕ

end ComplexPlaneCounterexample

end NonCompactCounterexamples

end TauCeti
