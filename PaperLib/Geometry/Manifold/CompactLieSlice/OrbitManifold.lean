/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.CompactLieSlice.SliceTheorem
public import Mathlib.Geometry.Manifold.Instances.Sphere

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PaperLib.Topology.Algebra.OrbitSpaceCompact.Separation
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Topological Manifold Criterion for Compact Lie Orbit Spaces and `Circle` Witnesses

This module deduces topological manifold criteria for orbit spaces
`MulAction.orbitRel.Quotient G X` of smooth compact Lie group actions from the slice open embedding
(`Manifold.exists_isOpenEmbedding_orbitRelQuotient_orbitNormalSpace`), together with concrete
intended-domain witnesses for the standard counterclockwise rotation action of `Circle` on `ℂ` and
on `ℂ \ {0}`, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Topological manifold criterion**: second-countability transfers along the open orbit quotient
   map (`Manifold.secondCountableTopology_orbitRelQuotient`), and whenever every pointwise linear
   isotropy quotient `MulAction.orbitRel.Quotient (MulAction.stabilizer G x) (OrbitNormalSpace ...)`
   is homeomorphic to `EuclideanSpace ℝ (Fin d)`, the ambient orbit space
   `MulAction.orbitRel.Quotient G X` admits a `ChartedSpace (EuclideanSpace ℝ (Fin d))` topological
   manifold structure and is Hausdorff and second-countable
   (`Manifold.exists_chartedSpace_orbitRelQuotient_of_normalQuotient_homeomorph`).
2. **Free compact Lie actions**: when `∀ x, MulAction.stabilizer G x = ⊥`, every normal isotropy
   quotient is canonically homeomorphic to `EuclideanSpace ℝ (Fin (finrank ℝ EX - finrank ℝ EG))`
   (`Manifold.exists_chartedSpace_orbitRelQuotient_of_stabilizer_eq_bot`).
3. **Concrete `Circle` witnesses**: on `ℂ`, the standard rotation action exhibits both a
   positive-dimensional stabilizer (`⊤`) with 2-dimensional normal space at `0 : ℂ`
   (`Manifold.finrank_orbitNormalSpace_circle_complex_zero`,
   `Manifold.exists_isOpenEmbedding_orbitNormalSpace_circle_complex_zero`) and trivial stabilizer
   (`⊥`) with 1-dimensional normal space at `1 : ℂ`
   (`Manifold.finrank_orbitNormalSpace_circle_complex_one`), while on `ℂ \ {0}` the free rotation
   action produces a nontrivial 1-dimensional Hausdorff second-countable topological manifold
   quotient (`Manifold.exists_chartedSpace_orbitRelQuotient_circle_nonzeroComplexOpens`).

## Main definitions

- `Manifold.nonzeroComplexOpens`: open punctured complex plane `ℂ \ {0}` used in the free
  `Circle`-action witness.

## Main results

- `Manifold.secondCountableTopology_orbitRelQuotient`,
  `Manifold.exists_chartedSpace_orbitRelQuotient_of_normalQuotient_homeomorph`,
  `Manifold.exists_chartedSpace_orbitRelQuotient_of_stabilizer_eq_bot`.
- `Manifold.finrank_orbitNormalSpace_circle_complex_zero`,
  `Manifold.finrank_orbitNormalSpace_circle_complex_one`,
  `Manifold.exists_isOpenEmbedding_orbitNormalSpace_circle_complex_zero`,
  `Manifold.exists_chartedSpace_orbitRelQuotient_circle_nonzeroComplexOpens`.

## References

- G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics 46,
  Academic Press, New York–London, 1972, Ch. VI, §2.
- J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer-Verlag, Berlin, 2000,
  Ch. 2, Theorem 2.4.1.
- J.-L. Koszul, *Sur certains groupes de transformations de Lie*, Colloq. Internat. CNRS 52,
  Strasbourg, 1953, 137–141.
- R. S. Palais, *On the existence of slices for actions of non-compact Lie groups*, Ann. of Math.
  (2) **73** (1961), 295–323.
* Anton Ayzenberg, Dmitry Gugnin, *On actions of tori and quaternionic tori on products of
  spheres*, arXiv:2309.05611 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Manifold Module Set Topology
open scoped ContDiff Manifold

namespace Manifold

open TauCeti TauCeti.Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Topological Manifold Criterion for Compact Lie Orbit Spaces -/

section OrbitSpaceManifold

/-- Second-countability transfers from `X` to `MulAction.orbitRel.Quotient G X` whenever `G` acts
by homeomorphisms on `X`. -/
theorem secondCountableTopology_orbitRelQuotient {G X : Type*} [Group G] [TopologicalSpace X]
    [SecondCountableTopology X] [MulAction G X] [ContinuousConstSMul G X] :
    SecondCountableTopology (MulAction.orbitRel.Quotient G X) :=
  MulAction.isOpenQuotientMap_quotientMk.secondCountableTopology

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX]

/-- **Topological Manifold Criterion for Compact Lie Orbit Spaces.** If `d : ℕ` and at every point
`x : X` the linear isotropy quotient
`MulAction.orbitRel.Quotient (MulAction.stabilizer G x) (OrbitNormalSpace IG IX G x)` is
homeomorphic to `EuclideanSpace ℝ (Fin d)`, then the orbit space `MulAction.orbitRel.Quotient G X`
admits a `ChartedSpace (EuclideanSpace ℝ (Fin d))` topological manifold structure and is Hausdorff
and second-countable. -/
theorem exists_chartedSpace_orbitRelQuotient_of_normalQuotient_homeomorph
    (IG : ModelWithCorners ℝ EG HG) (IX : ModelWithCorners ℝ EX HX) [IX.Boundaryless]
    (G : Type*) [Group G]
    [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [CompactSpace G]
    (X : Type*) [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    [T2Space X] [SecondCountableTopology X] [MulAction G X] [ContMDiffSMul IG IX ∞ G X]
    {d : ℕ}
    (h : ∀ x : X, Nonempty
      (MulAction.orbitRel.Quotient (MulAction.stabilizer G x) (OrbitNormalSpace IG IX G x) ≃ₜ
        EuclideanSpace ℝ (Fin d))) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) (MulAction.orbitRel.Quotient G X)) ∧
      T2Space (MulAction.orbitRel.Quotient G X) ∧
      SecondCountableTopology (MulAction.orbitRel.Quotient G X) := by
  let _ : ContinuousSMul G X := ContMDiffSMul.continuousSMul (I := IG) (I' := IX) ∞
  refine ⟨?_, PaperLib.MulAction.t2Space_orbitRelQuotient,
    secondCountableTopology_orbitRelQuotient⟩
  let Q := MulAction.orbitRel.Quotient G X
  have hchart : ∀ q : Q, ∃ e : OpenPartialHomeomorph Q (EuclideanSpace ℝ (Fin d)),
      q ∈ e.source := by
    intro q
    let x : X := Quotient.out q
    obtain ⟨ψ, hψ_emb, hψ_zero⟩ :=
      exists_isOpenEmbedding_orbitRelQuotient_orbitNormalSpace IG IX G x
    obtain ⟨φ⟩ := h x
    let f : EuclideanSpace ℝ (Fin d) → Q := ψ ∘ φ.symm
    have hf : IsOpenEmbedding f := hψ_emb.comp φ.symm.isOpenEmbedding
    let e : OpenPartialHomeomorph Q (EuclideanSpace ℝ (Fin d)) :=
      (hf.toOpenPartialHomeomorph f).symm
    refine ⟨e, ?_⟩
    change q ∈ (hf.toOpenPartialHomeomorph f).target
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨φ (Quotient.mk _ 0), ?_⟩
    simp only [f, Function.comp_apply, Homeomorph.symm_apply_apply, hψ_zero, x, Quotient.out_eq]
  choose c hc using hchart
  exact ⟨{
    atlas := Set.range c
    chartAt := c
    mem_chart_source := hc
    chart_mem_atlas := fun q ↦ ⟨q, rfl⟩
  }⟩

/-- **Topological Manifold Structure for Free Compact Lie Orbit Spaces.** When a compact
finite-dimensional Lie group `G` acts smoothly and freely (`∀ x, MulAction.stabilizer G x = ⊥`) on
`X`, every `OrbitNormalSpace IG IX G x` has trivial stabilizer action and dimension
`finrank ℝ EX - finrank ℝ EG`, so `MulAction.orbitRel.Quotient G X` is a Hausdorff second-countable
topological manifold modeled on `EuclideanSpace ℝ (Fin (finrank ℝ EX - finrank ℝ EG))`. -/
theorem exists_chartedSpace_orbitRelQuotient_of_stabilizer_eq_bot
    (IG : ModelWithCorners ℝ EG HG) (IX : ModelWithCorners ℝ EX HX) [IX.Boundaryless]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [CompactSpace G]
    (X : Type*) [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    [T2Space X] [SecondCountableTopology X] [MulAction G X] [ContMDiffSMul IG IX ∞ G X]
    (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ EX - Module.finrank ℝ EG)))
        (MulAction.orbitRel.Quotient G X)) ∧
      T2Space (MulAction.orbitRel.Quotient G X) ∧
      SecondCountableTopology (MulAction.orbitRel.Quotient G X) := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  apply exists_chartedSpace_orbitRelQuotient_of_normalQuotient_homeomorph IG IX G X
  intro x
  have hsub : Subsingleton (MulAction.stabilizer G x) := hfree x ▸ inferInstance
  have hiso : (InfinitesimalAction.fundamental IG G IX X).isotropy x = ⊥ :=
    (TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot
      (I := IG) (I' := IX) (G := G) (M := X)).mp inferInstance
  have hdim_orb : Module.finrank ℝ (orbitTangentSubspace IG IX G x) = Module.finrank ℝ EG := by
    have hrn := finrank_orbitTangentSubspace_add_finrank_isotropy IG IX G x
    rw [hiso] at hrn
    have hbot : Module.finrank ℝ ↥(⊥ : LieSubalgebra ℝ (GroupLieAlgebra IG G)) = 0 :=
      finrank_bot ℝ (GroupLieAlgebra IG G)
    rwa [hbot, add_zero] at hrn
  have hdim_norm : Module.finrank ℝ (OrbitNormalSpace IG IX G x) =
      Module.finrank ℝ EX - Module.finrank ℝ EG := by
    have hsum := finrank_orbitTangentSubspace_add_finrank_orbitNormalSpace IG IX G x
    omega
  let e_lin : OrbitNormalSpace IG IX G x ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ EX - Module.finrank ℝ EG)) :=
    (LinearEquiv.ofFinrankEq (OrbitNormalSpace IG IX G x)
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ EX - Module.finrank ℝ EG)))
      (hdim_norm.trans finrank_euclideanSpace_fin.symm)).toContinuousLinearEquiv
  exact ⟨(orbitRelQuotientHomeomorphOfStabilizerEqBot IG IX (hfree x)).trans e_lin.toHomeomorph⟩

end OrbitSpaceManifold

/-! ### Concrete Intended-Domain Witnesses (`Circle` on `ℂ` and `ℂ \ {0}`) -/

section Witnesses

private theorem contMDiff_circle_smul_complex :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : Circle × ℂ ↦ p.1 • p.2) := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
    (((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst).prodMk_space contMDiff_snd)

local instance instContMDiffSMulCircleComplex : ContMDiffSMul (𝓡 1) 𝓘(ℝ, ℂ) ∞ Circle ℂ :=
  ⟨contMDiff_circle_smul_complex⟩

/-- At the fixed origin `0 : ℂ` of the `Circle` rotation action, the stabilizer is `⊤` (positive
dimension `1`) and `OrbitNormalSpace (𝓡 1) 𝓘(ℝ, ℂ) Circle (0 : ℂ)` has real dimension `2`. -/
theorem finrank_orbitNormalSpace_circle_complex_zero :
    MulAction.stabilizer Circle (0 : ℂ) = ⊤ ∧
      Module.finrank ℝ (OrbitNormalSpace (𝓡 1) 𝓘(ℝ, ℂ) Circle (0 : ℂ)) = 2 := by
  have hstab : MulAction.stabilizer Circle (0 : ℂ) = ⊤ := by
    ext u
    simp
  refine ⟨hstab, ?_⟩
  have hiso : (InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, ℂ) ℂ).isotropy (0 : ℂ) = ⊤ := by
    ext ξ
    rw [TauCeti.Lie.mem_isotropy_fundamental_iff]
    simp [hstab]
  have hrn := finrank_orbitTangentSubspace_add_finrank_isotropy (𝓡 1) 𝓘(ℝ, ℂ) Circle (0 : ℂ)
  have htop_dim :
      Module.finrank ℝ
        ↥((InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, ℂ) ℂ).isotropy (0 : ℂ)) = 1 := by
    rw [hiso]
    change Module.finrank ℝ ↥(⊤ : Submodule ℝ (GroupLieAlgebra (𝓡 1) Circle)) = 1
    rw [finrank_top,
      LinearEquiv.finrank_eq ((groupLieAlgebraEquivModelVectorSpace (I := 𝓡 1) (G := Circle)) :
        GroupLieAlgebra (𝓡 1) Circle ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)),
      finrank_euclideanSpace_fin]
  have horb_dim : Module.finrank ℝ (orbitTangentSubspace (𝓡 1) 𝓘(ℝ, ℂ) Circle (0 : ℂ)) = 0 := by
    rw [htop_dim, finrank_euclideanSpace_fin] at hrn
    omega
  have hsum := finrank_orbitTangentSubspace_add_finrank_orbitNormalSpace
    (𝓡 1) 𝓘(ℝ, ℂ) Circle (0 : ℂ)
  rw [horb_dim, Complex.finrank_real_complex] at hsum
  omega

/-- At `1 : ℂ`, the `Circle` rotation action has trivial stabilizer `⊥` and 1-dimensional
`OrbitNormalSpace (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)`, witnessing non-constant normal dimension across
`0 : ℂ` and `1 : ℂ` on a single smooth manifold. -/
theorem finrank_orbitNormalSpace_circle_complex_one :
    MulAction.stabilizer Circle (1 : ℂ) = ⊥ ∧
      Module.finrank ℝ (OrbitNormalSpace (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)) = 1 := by
  have hstab : MulAction.stabilizer Circle (1 : ℂ) = ⊥ := by
    ext u
    simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot, Circle.smul_def, smul_eq_mul,
      mul_one]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  refine ⟨hstab, ?_⟩
  have hsub : Subsingleton (MulAction.stabilizer Circle (1 : ℂ)) := hstab ▸ inferInstance
  have hiso : (InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, ℂ) ℂ).isotropy (1 : ℂ) = ⊥ :=
    (TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot
      (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ)) (G := Circle) (M := ℂ)).mp inferInstance
  have hrn := finrank_orbitTangentSubspace_add_finrank_isotropy (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)
  rw [hiso] at hrn
  have hbot_dim :
      Module.finrank ℝ ↥(⊥ : LieSubalgebra ℝ (GroupLieAlgebra (𝓡 1) Circle)) = 0 :=
    finrank_bot ℝ (GroupLieAlgebra (𝓡 1) Circle)
  rw [hbot_dim, add_zero, finrank_euclideanSpace_fin] at hrn
  have hsum := finrank_orbitTangentSubspace_add_finrank_orbitNormalSpace
    (𝓡 1) 𝓘(ℝ, ℂ) Circle (1 : ℂ)
  rw [hrn, Complex.finrank_real_complex] at hsum
  omega

/-- Concrete non-vacuity witness of the Orbit-Space Slice Theorem at a point with
positive-dimensional Lie stabilizer (`Circle` fixing `0 : ℂ`). -/
theorem exists_isOpenEmbedding_orbitNormalSpace_circle_complex_zero :
    ∃ ψ : MulAction.orbitRel.Quotient (MulAction.stabilizer Circle (0 : ℂ))
        (OrbitNormalSpace (𝓡 1) 𝓘(ℝ, ℂ) Circle (0 : ℂ)) →
        MulAction.orbitRel.Quotient Circle ℂ,
      IsOpenEmbedding ψ ∧
        ψ (Quotient.mk _ 0) = Quotient.mk (MulAction.orbitRel Circle ℂ) 0 :=
  exists_isOpenEmbedding_orbitRelQuotient_orbitNormalSpace (𝓡 1) 𝓘(ℝ, ℂ) Circle (0 : ℂ)

/-- The open punctured complex plane `ℂ \ {0}` used in the free `Circle`-action witness. -/
abbrev nonzeroComplexOpens : TopologicalSpace.Opens ℂ :=
  ⟨{(0 : ℂ)}ᶜ, isOpen_compl_singleton⟩

/-- Smooth left rotation action of `Circle` on the punctured complex plane `ℂ \ {0}`. -/
local instance instMulActionCircleNonzeroComplexOpens : MulAction Circle nonzeroComplexOpens where
  smul u z := ⟨u • (z : ℂ), mul_ne_zero (Circle.coe_ne_zero u) z.property⟩
  one_smul z := Subtype.ext (one_smul Circle (z : ℂ))
  mul_smul u₁ u₂ z := Subtype.ext (mul_smul u₁ u₂ (z : ℂ))

/-- Smoothness (`ContMDiffSMul`) of the `Circle` rotation action on `ℂ \ {0}`. -/
local instance instContMDiffSMulCircleNonzeroComplexOpens :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, ℂ) ∞ Circle nonzeroComplexOpens where
  contMDiff_smul := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff nonzeroComplexOpens]
    exact contMDiff_circle_smul_complex.comp
      (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd))

/-- Concrete positive-dimensional compact Lie group witness for the Orbit-Space Manifold Criterion:
`Circle` acts smoothly and freely on `ℂ \ {0}`, and its nontrivial orbit space
`MulAction.orbitRel.Quotient Circle {(0 : ℂ)}ᶜ` carries a 1-dimensional Euclidean `ChartedSpace`
structure, is Hausdorff, and is second-countable. -/
theorem exists_chartedSpace_orbitRelQuotient_circle_nonzeroComplexOpens :
    ∃ (instAct : MulAction Circle nonzeroComplexOpens),
      @Nontrivial (@MulAction.orbitRel.Quotient Circle nonzeroComplexOpens _ instAct) ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 1))
        (@MulAction.orbitRel.Quotient Circle nonzeroComplexOpens _ instAct)) ∧
      T2Space (@MulAction.orbitRel.Quotient Circle nonzeroComplexOpens _ instAct) ∧
      SecondCountableTopology
        (@MulAction.orbitRel.Quotient Circle nonzeroComplexOpens _ instAct) := by
  refine ⟨instMulActionCircleNonzeroComplexOpens, ?_, ?_⟩
  · refine ⟨Quotient.mk _ ⟨1, one_ne_zero⟩, Quotient.mk _ ⟨2, two_ne_zero⟩, fun h ↦ ?_⟩
    obtain ⟨u, hu⟩ := Quotient.exact h
    have hnorm : ‖(u : ℂ) * 2‖ = ‖(1 : ℂ)‖ := congrArg (fun z : nonzeroComplexOpens ↦ ‖(z : ℂ)‖) hu
    simp at hnorm
  · have hfree : ∀ z : nonzeroComplexOpens, MulAction.stabilizer Circle z = ⊥ := by
      intro z
      ext u
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot, Subtype.ext_iff]
      change (u : ℂ) * (z : ℂ) = (z : ℂ) ↔ u = 1
      rw [Circle.ext_iff]
      exact ⟨fun h ↦ mul_right_cancel₀ z.property (h.trans (one_mul (z : ℂ)).symm),
        fun h ↦ by rw [h, Circle.coe_one, one_mul]⟩
    have hman := exists_chartedSpace_orbitRelQuotient_of_stabilizer_eq_bot
      (𝓡 1) 𝓘(ℝ, ℂ) Circle nonzeroComplexOpens hfree
    rwa [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at hman

end Witnesses

end Manifold
