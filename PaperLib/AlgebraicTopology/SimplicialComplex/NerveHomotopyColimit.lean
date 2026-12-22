/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.PartitionOfUnity

/-!
# Hatcher's Homotopy Colimit Space for Open Covers

This module constructs Hatcher's homotopy colimit space $\Delta X$ associated with a family
`U : ι → Set X` of nonempty subsets of a topological space `X`, establishes its weak-topology
universal properties and canonical projections to `X` and `(nerve U hU).Realization`, and proves
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the first half of
Hatcher's Proposition 4G.2: when `U` is an open cover of a paracompact normal space `X`, the space
projection $\Delta X \to X$ is a homotopy equivalence.

The homotopy equivalence $\Delta X \simeq_h X$ is constructed via a partition of unity subordinate
to `U`, which defines a continuous section $s \colon X \to \Delta X$ of the projection
$\pi_X \colon \Delta X \to X$, while straight-line barycentric interpolation in the fibers yields
a homotopy $s \circ \pi_X \simeq \mathrm{id}_{\Delta X}$.

## Main definitions

- `AbstractSimplicialComplex.NerveHomotopyColimit`: Hatcher's homotopy colimit $\Delta X$ equipped
  with its weak topology coinduced by the face charts $U_\sigma \times \Delta^\sigma \to \Delta X$.
- `AbstractSimplicialComplex.NerveHomotopyColimit.faceMap`: canonical face chart
  $U_\sigma \times \Delta^\sigma \to \Delta X$.
- `AbstractSimplicialComplex.NerveHomotopyColimit.instTopologicalSpace`: weak topology on
  `NerveHomotopyColimit U hU` coinduced by the face charts.
- `AbstractSimplicialComplex.NerveHomotopyColimit.projSpace`,
  `AbstractSimplicialComplex.NerveHomotopyColimit.projRealization`: canonical continuous
  projections to `X` and `(nerve U hU).Realization`.
- `AbstractSimplicialComplex.NerveHomotopyColimit.partitionSection`: continuous section
  $X \to \Delta X$ induced by a subordinate partition of unity.

## Main results

- `AbstractSimplicialComplex.NerveHomotopyColimit.continuous_faceMap`,
  `AbstractSimplicialComplex.NerveHomotopyColimit.isClosed_iff_faceMap`,
  `AbstractSimplicialComplex.NerveHomotopyColimit.continuous_iff_faceMap`,
  `AbstractSimplicialComplex.NerveHomotopyColimit.isQuotientMap_sigmaFaceMap`,
  `AbstractSimplicialComplex.NerveHomotopyColimit.continuous_prod_iff`: weak-topology, quotient,
  and locally compact product continuity criteria for $\Delta X$.
- `AbstractSimplicialComplex.NerveHomotopyColimit.projSpace_comp_partitionSection`,
  `AbstractSimplicialComplex.NerveHomotopyColimit.partitionSection_comp_projSpace_homotopic`,
  `AbstractSimplicialComplex.NerveHomotopyColimit.partitionSection_homotopic`: section, fiberwise
  deformation retraction, and uniqueness up to homotopy for partition-of-unity sections.
- `AbstractSimplicialComplex.exists_nerveHomotopyColimit_homotopyEquiv_projSpace`,
  `AbstractSimplicialComplex.nerveHomotopyColimit_homotopyEquiv_space`: homotopy equivalence
  `NerveHomotopyColimit U hU ≃ₕ X` realized by `projSpace` for any open cover of a paracompact
  normal space.

## References

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`,
  Section 4G, Proposition 4G.2.
- Graeme Segal, *Classifying spaces and spectral sequences*, Publications Mathématiques de
  l'IHÉS **34** (1968), 105–112, `doi:10.1007/bf02684591`.
- Dmitry N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics
  **21**, Springer, Berlin, 2008, ISBN `978-3-540-71961-8`, `doi:10.1007/978-3-540-71962-5`.
* Bishal Deb, Ankita Sarkar, Nupur Kumari, Akash Rupela, Piyush Gupta, et al., *Multimapper:
  Data Density Sensitive Topological Visualization*, arXiv:1903.02755 (2019) (source licensed
  under CC BY 4.0).

## Tags

simplicial complex, nerve, homotopy colimit, weak topology, partition of unity, homotopy equivalence
-/

noncomputable section

open Set Metric Topology TauCeti.SetLike
open scoped ContinuousMap

universe u v

namespace AbstractSimplicialComplex

public section

/-! ### 1. Hatcher's homotopy colimit $\Delta X$ and its weak topology -/

/-- Hatcher's homotopy colimit $\Delta X$ associated with a family `U : ι → Set X` of nonempty
subsets of `X`: pairs `(x, t)` in `X × (nerve U hU).Realization` such that `x ∈ U i` for every
vertex `i` in the barycentric support of `t`. -/
@[ext]
structure NerveHomotopyColimit {X : Type u} {ι : Type v}
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) : Type (max u v) where
  /-- The underlying point of the ambient space `X`. -/
  point : X
  /-- The underlying barycentric point in the geometric realization of `nerve U hU`. -/
  coord : (nerve U hU).Realization
  /-- Compatibility condition: `point` lies in `U i` for every vertex `i` supporting `coord`. -/
  mem_of_mem_support : ∀ i ∈ coord.val.support, point ∈ U i

namespace NerveHomotopyColimit

section WeakTopology

variable {X : Type u} {ι : Type v} (U : ι → Set X) (hU : ∀ i, (U i).Nonempty)

/-- The canonical face chart `U_σ × Δ^σ → NerveHomotopyColimit U hU` associated with a face `σ` of
`nerve U hU`. -/
@[expose]
def faceMap (σ : Face (nerve U hU)) :
    ↥(⋂ i ∈ σ.val, U i) × StandardSimplex σ.val → NerveHomotopyColimit U hU :=
  fun p ↦
    ⟨p.1.val, faceInclusion (nerve U hU) σ p.2, fun i hi ↦ by
      rw [faceInclusion_val] at hi
      exact Set.mem_iInter₂.mp p.1.property i (StandardSimplex.support_subset p.2 hi)⟩

@[simp, grind =]
theorem faceMap_point (σ : Face (nerve U hU))
    (p : ↥(⋂ i ∈ σ.val, U i) × StandardSimplex σ.val) :
    (faceMap U hU σ p).point = p.1.val := rfl

@[simp, grind =]
theorem faceMap_coord (σ : Face (nerve U hU))
    (p : ↥(⋂ i ∈ σ.val, U i) × StandardSimplex σ.val) :
    (faceMap U hU σ p).coord = faceInclusion (nerve U hU) σ p.2 := rfl

variable [TopologicalSpace X]

/-- The weak topology on `NerveHomotopyColimit U hU`, final with respect to all face charts
`faceMap U hU σ : U_σ × Δ^σ → NerveHomotopyColimit U hU`. -/
instance instTopologicalSpace : TopologicalSpace (NerveHomotopyColimit U hU) :=
  ⨆ σ : Face (nerve U hU), TopologicalSpace.coinduced (faceMap U hU σ) inferInstance

/-- Every face chart `faceMap U hU σ` is continuous for the weak topology. -/
@[fun_prop]
theorem continuous_faceMap (σ : Face (nerve U hU)) : Continuous (faceMap U hU σ) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun τ : Face (nerve U hU) ↦
    TopologicalSpace.coinduced (faceMap U hU τ) inferInstance) σ)

/-- A subset of `NerveHomotopyColimit U hU` is closed if and only if its preimage under every face
chart is closed. -/
theorem isClosed_iff_faceMap {s : Set (NerveHomotopyColimit U hU)} :
    IsClosed s ↔ ∀ σ : Face (nerve U hU), IsClosed (faceMap U hU σ ⁻¹' s) := by
  simp only [isClosed_iSup_iff, isClosed_coinduced]

/-- A map out of `NerveHomotopyColimit U hU` is continuous if and only if its composition with
every face chart is continuous. -/
theorem continuous_iff_faceMap {Y : Type*} [TopologicalSpace Y]
    {f : NerveHomotopyColimit U hU → Y} :
    Continuous f ↔ ∀ σ : Face (nerve U hU), Continuous (f ∘ faceMap U hU σ) := by
  rw [continuous_iSup_dom]
  exact forall_congr' fun _ ↦ continuous_coinduced_dom

/-- The coproduct of all face charts is a quotient map onto `NerveHomotopyColimit U hU`. -/
theorem isQuotientMap_sigmaFaceMap :
    IsQuotientMap (fun p : Σ σ : Face (nerve U hU), ↥(⋂ i ∈ σ.val, U i) × StandardSimplex σ.val ↦
      faceMap U hU p.1 p.2) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨fun z ↦ ?_, fun s ↦ ?_⟩
  · refine ⟨⟨carrier (nerve U hU) z.coord,
      ⟨z.point, Set.mem_iInter₂.mpr fun i hi ↦
        z.mem_of_mem_support i (carrier_val (nerve U hU) z.coord ▸ hi)⟩,
      ⟨z.coord.val, mem_convexHull_carrier (nerve U hU) z.coord⟩⟩, ?_⟩
    exact NerveHomotopyColimit.ext rfl (Subtype.ext (faceInclusion_val _ _ _))
  · rw [isClosed_iff_faceMap U hU, isClosed_sigma_iff]
    rfl

/-- Continuity criterion for maps out of `Z × NerveHomotopyColimit U hU` when `Z` is locally
compact: a map is continuous if and only if it is continuous on `Z × (U_σ × Δ^σ)` for every face
`σ`. -/
theorem continuous_prod_iff {Z Y : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z]
    [TopologicalSpace Y] {g : Z × NerveHomotopyColimit U hU → Y} :
    Continuous g ↔ ∀ σ : Face (nerve U hU),
      Continuous fun p : Z × (↥(⋂ i ∈ σ.val, U i) × StandardSimplex σ.val) ↦
        g (p.1, faceMap U hU σ p.2) := by
  refine ⟨fun hg σ ↦ by fun_prop, fun h ↦
    (isQuotientMap_sigmaFaceMap U hU).continuous_lift_prod_right ?_⟩
  rw [← ((Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib).symm.comp_continuous_iff',
    continuous_sigma_iff]
  exact fun σ ↦ (h σ).comp continuous_swap

/-- The canonical continuous projection `NerveHomotopyColimit U hU → X`. -/
@[expose]
def projSpace : C(NerveHomotopyColimit U hU, X) where
  toFun := NerveHomotopyColimit.point
  continuous_toFun := (continuous_iff_faceMap U hU).2 fun _ ↦
    continuous_subtypeVal.comp continuous_fst

/-- The canonical continuous projection `NerveHomotopyColimit U hU → (nerve U hU).Realization`. -/
@[expose]
def projRealization : C(NerveHomotopyColimit U hU, (nerve U hU).Realization) where
  toFun := NerveHomotopyColimit.coord
  continuous_toFun := (continuous_iff_faceMap U hU).2 fun σ ↦
    (continuous_faceInclusion (nerve U hU) σ).comp continuous_snd

@[simp, grind =]
theorem projSpace_apply (z : NerveHomotopyColimit U hU) : projSpace U hU z = z.point := rfl

@[simp, grind =]
theorem projRealization_apply (z : NerveHomotopyColimit U hU) :
    projRealization U hU z = z.coord := rfl

theorem projSpace_faceMap (σ : Face (nerve U hU))
    (p : ↥(⋂ i ∈ σ.val, U i) × StandardSimplex σ.val) :
    projSpace U hU (faceMap U hU σ p) = p.1.val := rfl

theorem projRealization_faceMap (σ : Face (nerve U hU))
    (p : ↥(⋂ i ∈ σ.val, U i) × StandardSimplex σ.val) :
    projRealization U hU (faceMap U hU σ p) = faceInclusion (nerve U hU) σ p.2 := rfl

end WeakTopology

end NerveHomotopyColimit

end

/-! ### 2. Homotopy equivalence with the ambient space via partitions of unity -/

private def mkStandardSimplex {ι : Type*} {σ : Finset ι} (v : ι →₀ ℝ)
    (h0 : ∀ i, 0 ≤ v i) (h1 : v.sum (fun _ r ↦ r) = 1) (hsupp : v.support ⊆ σ) :
    StandardSimplex σ :=
  ⟨v, by
    simpa only [Finset.coe_image] using (mem_standardSimplex_iff (σ := σ) (x := v)).2
      ⟨h0, h1, hsupp⟩⟩

section SpaceProjection

variable {X : Type u} [TopologicalSpace X] {ι : Type v}
  {U : ι → Set X} {hU : ∀ i, (U i).Nonempty}

private def baryFinsupp (ρ : PartitionOfUnity ι X Set.univ) (x : X) : ι →₀ ℝ :=
  Finsupp.onFinset (ρ.finsupport x) (fun i ↦ ρ i x) fun _ hi ↦ (ρ.mem_finsupport x).mpr hi

@[simp]
private lemma baryFinsupp_apply (ρ : PartitionOfUnity ι X Set.univ) (x : X) (i : ι) :
    baryFinsupp ρ x i = ρ i x := rfl

private lemma mem_support_baryFinsupp (ρ : PartitionOfUnity ι X Set.univ) (x : X) (i : ι) :
    i ∈ (baryFinsupp ρ x).support ↔ ρ i x ≠ 0 := by
  rw [Finsupp.mem_support_iff, baryFinsupp_apply]

private lemma baryFinsupp_sum_eq_one (ρ : PartitionOfUnity ι X Set.univ) (x : X) :
    (baryFinsupp ρ x).sum (fun _ r ↦ r) = 1 := by
  have hsupp : (baryFinsupp ρ x).support = ρ.finsupport x := by
    ext i; rw [mem_support_baryFinsupp, ρ.mem_finsupport]; rfl
  rw [Finsupp.sum, hsupp]
  exact ρ.sum_finsupport (Set.mem_univ x)

private lemma mem_of_mem_support_baryFinsupp {ρ : PartitionOfUnity ι X Set.univ}
    (hρ : ρ.IsSubordinate U) {x : X} {i : ι} (hi : i ∈ (baryFinsupp ρ x).support) :
    x ∈ U i :=
  hρ i (subset_closure ((mem_support_baryFinsupp ρ x i).1 hi))

private def mkNerveHomotopyColimit (v : ι →₀ ℝ) (x : X)
    (h0 : ∀ i, 0 ≤ v i) (h1 : v.sum (fun _ r ↦ r) = 1) (hmem : ∀ i ∈ v.support, x ∈ U i) :
    NerveHomotopyColimit U hU :=
  have hne : v.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    rw [Finsupp.sum, hemp, Finset.sum_empty] at h1
    exact zero_ne_one h1
  ⟨x, ⟨v, mem_realization_iff.2 ⟨v.support, ⟨hne, x, Set.mem_iInter₂.mpr hmem⟩,
    (mkStandardSimplex v h0 h1 Finset.Subset.rfl).property⟩⟩, hmem⟩

private def partitionSectionFun (ρ : PartitionOfUnity ι X Set.univ) (hρ : ρ.IsSubordinate U)
    (x : X) : NerveHomotopyColimit U hU :=
  mkNerveHomotopyColimit (baryFinsupp ρ x) x (fun i ↦ ρ.nonneg i x)
    (baryFinsupp_sum_eq_one ρ x) fun _ hi ↦ mem_of_mem_support_baryFinsupp hρ hi

private lemma continuous_partitionSectionFun (hopen : ∀ i, IsOpen (U i))
    (ρ : PartitionOfUnity ι X Set.univ) (hρ : ρ.IsSubordinate U) :
    Continuous (partitionSectionFun (hU := hU) ρ hρ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨τ, W, hW, hWU, hWsupp⟩ := ρ.exists_finset_nhds_support_subset hρ hopen x₀
  obtain ⟨V, hVW, hVopen, hx₀V⟩ := mem_nhds_iff.1 hW
  have hτ_face : τ ∈ nerve U hU :=
    ⟨let ⟨i, hi⟩ := ρ.exists_pos (Set.mem_univ x₀); ⟨i, hWsupp x₀ (hVW hx₀V) hi.ne'⟩,
      x₀, hWU (hVW hx₀V)⟩
  let τFace : Face (nerve U hU) := ⟨τ, hτ_face⟩
  let g : V → ↥(⋂ i ∈ τFace.val, U i) × StandardSimplex τFace.val := fun z ↦
    (⟨z.val, hWU (hVW z.property)⟩, mkStandardSimplex (baryFinsupp ρ z.val)
      (fun i ↦ ρ.nonneg i z.val) (baryFinsupp_sum_eq_one ρ z.val)
      fun i hi ↦ hWsupp z.val (hVW z.property) ((mem_support_baryFinsupp ρ z.val i).1 hi))
  have hg : Continuous g :=
    (continuous_subtypeVal.subtype_mk _).prodMk
      (continuous_induced_rng.2
        (continuous_pi fun i ↦ (ρ i).continuous.comp continuous_subtypeVal))
  have hcomp : ContinuousOn (partitionSectionFun (hU := hU) ρ hρ) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((NerveHomotopyColimit.continuous_faceMap U hU τFace).comp hg).congr fun z ↦
      NerveHomotopyColimit.ext rfl (Subtype.ext (faceInclusion_val _ _ _))
  exact hcomp.continuousAt (hVopen.mem_nhds hx₀V)

private def spaceInterpVec (ρ : PartitionOfUnity ι X Set.univ) (u : unitInterval)
    (z : NerveHomotopyColimit U hU) : ι →₀ ℝ :=
  (1 - (u : ℝ)) • z.coord.val + (u : ℝ) • baryFinsupp ρ z.point

private lemma spaceInterpVec_nonneg (ρ : PartitionOfUnity ι X Set.univ) (u : unitInterval)
    (z : NerveHomotopyColimit U hU) (i : ι) : 0 ≤ spaceInterpVec ρ u z i := by
  simp only [spaceInterpVec, add_apply, smul_apply, smul_eq_mul, baryFinsupp_apply]
  exact add_nonneg (mul_nonneg (sub_nonneg.2 u.property.2) (Realization.nonneg _ z.coord i))
    (mul_nonneg u.property.1 (ρ.nonneg i z.point))

private lemma spaceInterpVec_sum_eq_one (ρ : PartitionOfUnity ι X Set.univ) (u : unitInterval)
    (z : NerveHomotopyColimit U hU) : (spaceInterpVec ρ u z).sum (fun _ r ↦ r) = 1 := by
  have h1 : ((1 - (u : ℝ)) • z.coord.val).sum (fun _ r ↦ r) = 1 - (u : ℝ) := by
    rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum, Realization.sum_eq_one, mul_one]
  have h2 : ((u : ℝ) • baryFinsupp ρ z.point).sum (fun _ r ↦ r) = (u : ℝ) := by
    rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum, baryFinsupp_sum_eq_one, mul_one]
  rw [spaceInterpVec, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1, h2]
  ring

private lemma spaceInterpVec_support_subset [DecidableEq ι] (ρ : PartitionOfUnity ι X Set.univ)
    (u : unitInterval) (z : NerveHomotopyColimit U hU) :
    (spaceInterpVec ρ u z).support ⊆ z.coord.val.support ∪ (baryFinsupp ρ z.point).support :=
  Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)

private def spaceHomotopyFun (ρ : PartitionOfUnity ι X Set.univ) (hρ : ρ.IsSubordinate U)
    (p : unitInterval × NerveHomotopyColimit U hU) : NerveHomotopyColimit U hU :=
  mkNerveHomotopyColimit (spaceInterpVec ρ p.1 p.2) p.2.point
    (spaceInterpVec_nonneg ρ p.1 p.2) (spaceInterpVec_sum_eq_one ρ p.1 p.2) fun i hi ↦ by
      classical
      rcases Finset.mem_union.1 (spaceInterpVec_support_subset ρ p.1 p.2 hi) with h1 | h2
      · exact p.2.mem_of_mem_support i h1
      · exact mem_of_mem_support_baryFinsupp hρ h2

private lemma continuous_spaceHomotopyFun (hopen : ∀ i, IsOpen (U i))
    (ρ : PartitionOfUnity ι X Set.univ) (hρ : ρ.IsSubordinate U) :
    Continuous (spaceHomotopyFun (hU := hU) ρ hρ) := by
  rw [NerveHomotopyColimit.continuous_prod_iff U hU]
  intro σ
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, x₀, y₀⟩
  classical
  -- Step: enlarge `σ` by the local finite support `τ` of `ρ` near `x₀` to form `ωFace`.
  obtain ⟨τ, W, hW, hWU, hWsupp⟩ := ρ.exists_finset_nhds_support_subset hρ hopen x₀.val
  obtain ⟨V, hVW, hVopen, hx₀V⟩ := mem_nhds_iff.1 hW
  let ω : Finset ι := σ.val ∪ τ
  have hω_mem : ∀ x : ↥(⋂ i ∈ σ.val, U i), x.val ∈ V → x.val ∈ ⋂ i ∈ ω, U i := fun x hxV ↦
    Set.mem_iInter₂.mpr fun i hi ↦ (Finset.mem_union.1 hi).elim
      (Set.mem_iInter₂.mp x.property i) (Set.mem_iInter₂.mp (hWU (hVW hxV)) i)
  let ωFace : Face (nerve U hU) :=
      ⟨ω, σ.property.1.mono Finset.subset_union_left, x₀.val, hω_mem x₀ hx₀V⟩
  -- Step: factor `spaceHomotopyFun` on `[0, 1] × ((U_σ ∩ V) × Δ^σ)` through `faceMap ωFace`.
  let N : Set (unitInterval × (↥(⋂ i ∈ σ.val, U i) × StandardSimplex σ.val)) :=
    Set.univ ×ˢ ((Subtype.val ⁻¹' V) ×ˢ Set.univ)
  let g : N → ↥(⋂ i ∈ ωFace.val, U i) × StandardSimplex ωFace.val := fun q ↦
    (⟨q.val.2.1.val, hω_mem q.val.2.1 q.property.2.1⟩,
      mkStandardSimplex (spaceInterpVec ρ q.val.1 (NerveHomotopyColimit.faceMap U hU σ q.val.2))
        (spaceInterpVec_nonneg ρ _ _) (spaceInterpVec_sum_eq_one ρ _ _) <|
        (spaceInterpVec_support_subset ρ q.val.1 _).trans <| Finset.union_subset_union
          (by simpa [faceInclusion_val] using StandardSimplex.support_subset q.val.2.2)
          fun i hi ↦ hWsupp q.val.2.1.val (hVW q.property.2.1)
            ((mem_support_baryFinsupp ρ q.val.2.1.val i).1 hi))
  have hg : Continuous g := by
    refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      (continuous_induced_rng.2 (continuous_pi fun i ↦ ?_))
    have hu : Continuous fun q : N ↦ (q.val.1 : ℝ) := by fun_prop
    have hy : Continuous fun q : N ↦ q.val.2.2.val i :=
      (continuous_apply i).comp
        ((continuous_induced_dom (f := fun y : StandardSimplex σ.val ↦ (y.val : ι → ℝ))).comp
          (by fun_prop))
    have hρi : Continuous fun q : N ↦ ρ i q.val.2.1.val := by fun_prop
    exact (((continuous_const (y := (1 : ℝ))).sub hu).mul hy).add (hu.mul hρi) |>.congr fun q ↦ by
      simp [mkStandardSimplex, spaceInterpVec, faceInclusion_val]
  have hcontOn : ContinuousOn
      (fun p : unitInterval × (↥(⋂ i ∈ σ.val, U i) × StandardSimplex σ.val) ↦
        spaceHomotopyFun (hU := hU) ρ hρ (p.1, NerveHomotopyColimit.faceMap U hU σ p.2)) N := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((NerveHomotopyColimit.continuous_faceMap U hU ωFace).comp hg).congr fun q ↦
      NerveHomotopyColimit.ext rfl (Subtype.ext (faceInclusion_val _ _ _))
  exact hcontOn.continuousAt
    ((isOpen_univ.prod ((hVopen.preimage continuous_subtypeVal).prod isOpen_univ)).mem_nhds
      ⟨Set.mem_univ _, hx₀V, Set.mem_univ _⟩)

end SpaceProjection

public section

namespace NerveHomotopyColimit

/-- The canonical continuous section `X → NerveHomotopyColimit U hU` associated with a partition of
unity `ρ` subordinate to an open family `U` of nonempty open sets. -/
def partitionSection {X : Type u} [TopologicalSpace X] {ι : Type v}
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) (hopen : ∀ i, IsOpen (U i))
    (ρ : PartitionOfUnity ι X Set.univ) (hρ : ρ.IsSubordinate U) :
    C(X, NerveHomotopyColimit U hU) :=
  ⟨partitionSectionFun (hU := hU) ρ hρ, continuous_partitionSectionFun hopen ρ hρ⟩

@[simp, grind =]
theorem partitionSection_point {X : Type u} [TopologicalSpace X] {ι : Type v}
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) (hopen : ∀ i, IsOpen (U i))
    (ρ : PartitionOfUnity ι X Set.univ) (hρ : ρ.IsSubordinate U) (x : X) :
    (partitionSection U hU hopen ρ hρ x).point = x := by rfl

@[simp, grind =]
theorem partitionSection_coord_apply {X : Type u} [TopologicalSpace X] {ι : Type v}
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) (hopen : ∀ i, IsOpen (U i))
    (ρ : PartitionOfUnity ι X Set.univ) (hρ : ρ.IsSubordinate U) (x : X) (i : ι) :
    (partitionSection U hU hopen ρ hρ x).coord.val i = ρ i x := by rfl

/-- The partition-of-unity map `partitionSection` is a strict right inverse to `projSpace`. -/
theorem projSpace_comp_partitionSection {X : Type u} [TopologicalSpace X] {ι : Type v}
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) (hopen : ∀ i, IsOpen (U i))
    (ρ : PartitionOfUnity ι X Set.univ) (hρ : ρ.IsSubordinate U) :
    (projSpace U hU).comp (partitionSection U hU hopen ρ hρ) = ContinuousMap.id X := by
  exact ContinuousMap.ext fun _ ↦ rfl

/-- Straight-line fiberwise homotopy `partitionSection ∘ projSpace ≃ id` on
`NerveHomotopyColimit U hU`. -/
theorem partitionSection_comp_projSpace_homotopic {X : Type u} [TopologicalSpace X] {ι : Type v}
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) (hopen : ∀ i, IsOpen (U i))
    (ρ : PartitionOfUnity ι X Set.univ) (hρ : ρ.IsSubordinate U) :
    ((partitionSection U hU hopen ρ hρ).comp (projSpace U hU)).Homotopic
      (ContinuousMap.id (NerveHomotopyColimit U hU)) :=
  ContinuousMap.Homotopic.symm ⟨{
    toFun := spaceHomotopyFun (hU := hU) ρ hρ
    continuous_toFun := continuous_spaceHomotopyFun hopen ρ hρ
    map_zero_left := fun _ ↦ NerveHomotopyColimit.ext rfl (Subtype.ext (by
      simp [mkNerveHomotopyColimit, spaceHomotopyFun, spaceInterpVec]))
    map_one_left := fun _ ↦ NerveHomotopyColimit.ext rfl (Subtype.ext (by
      simp [mkNerveHomotopyColimit, spaceHomotopyFun, spaceInterpVec, partitionSection,
        partitionSectionFun])) }⟩

/-- Any two partitions of unity subordinate to the same open cover `U` induce homotopic sections
into `NerveHomotopyColimit U hU`. -/
theorem partitionSection_homotopic {X : Type u} [TopologicalSpace X] {ι : Type v}
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) (hopen : ∀ i, IsOpen (U i))
    (ρ₀ ρ₁ : PartitionOfUnity ι X Set.univ)
    (hρ₀ : ρ₀.IsSubordinate U) (hρ₁ : ρ₁.IsSubordinate U) :
    (partitionSection U hU hopen ρ₀ hρ₀).Homotopic (partitionSection U hU hopen ρ₁ hρ₁) := by
  have h0 : ((partitionSection U hU hopen ρ₀ hρ₀).comp (projSpace U hU)).comp
      (partitionSection U hU hopen ρ₁ hρ₁) = partitionSection U hU hopen ρ₀ hρ₀ := by
    rw [ContinuousMap.comp_assoc, projSpace_comp_partitionSection, ContinuousMap.comp_id]
  simpa only [h0, ContinuousMap.id_comp] using
    (partitionSection_comp_projSpace_homotopic U hU hopen ρ₀ hρ₀).comp
      (ContinuousMap.Homotopic.refl (partitionSection U hU hopen ρ₁ hρ₁))

end NerveHomotopyColimit

/-- **Space projection homotopy equivalence (projection-preserving form):** For any open cover `U`
of a paracompact normal space `X` by nonempty open sets, the canonical projection
`NerveHomotopyColimit.projSpace U hU` is the forward map of a homotopy equivalence
`NerveHomotopyColimit U hU ≃ₕ X`. -/
theorem exists_nerveHomotopyColimit_homotopyEquiv_projSpace
    {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X]
    {ι : Type v} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hU : ∀ i, (U i).Nonempty) (hcover : ⋃ i, U i = Set.univ) :
    ∃ e : NerveHomotopyColimit U hU ≃ₕ X, e.toFun = NerveHomotopyColimit.projSpace U hU := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hopen hcover.symm.subset
  refine ⟨{
    toFun := NerveHomotopyColimit.projSpace U hU
    invFun := NerveHomotopyColimit.partitionSection U hU hopen ρ hρ
    left_inv := NerveHomotopyColimit.partitionSection_comp_projSpace_homotopic U hU hopen ρ hρ
    right_inv := by rw [NerveHomotopyColimit.projSpace_comp_partitionSection] }, rfl⟩

/-- **Space projection homotopy equivalence (Hatcher, Prop. 4G.2, first half):** For any open cover
`U` of a paracompact normal space `X` by nonempty open sets, Hatcher's homotopy colimit
`NerveHomotopyColimit U hU` is homotopy equivalent to `X` via `NerveHomotopyColimit.projSpace`. -/
theorem nerveHomotopyColimit_homotopyEquiv_space
    {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X]
    {ι : Type v} (U : ι → Set X) (hopen : ∀ i, IsOpen (U i))
    (hU : ∀ i, (U i).Nonempty) (hcover : ⋃ i, U i = Set.univ) :
    Nonempty (NerveHomotopyColimit U hU ≃ₕ X) :=
  let ⟨e, _⟩ := exists_nerveHomotopyColimit_homotopyEquiv_projSpace U hopen hU hcover
  ⟨e⟩

end

end AbstractSimplicialComplex

end
