module

public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Irreducible

import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Nowhere Locally Compact Spaces and Obstructions to Semi-Hausdorffness

This module develops nowhere locally compact topological spaces
(`TopologicalSpace.IsNowhereLocallyCompactSpace`), characterizes them via empty interiors and dense
complements of compact subsets, establishes inheritance along open embeddings and homeomorphism
invariance as well as incompatibility with weak local compactness and compactness on nonempty
carriers, and derives two independent obstructions to the semi-Hausdorff separation axiom
(`TopologicalSpace.IsSemiHausdorffSpace`):

1. **One-point compactifications of nowhere locally compact spaces**: $\mathbb{Q}$ is nowhere
   locally compact (`TopologicalSpace.instIsNowhereLocallyCompactSpaceRat`), and for any nowhere
   locally compact space $X$, every open neighborhood of $\infty$ in `OnePoint X` has
   $\mathrm{int}(\overline{U}) = \mathrm{univ}$
   (`OnePoint.interior_closure_eq_univ_of_isNowhereLocallyCompactSpace`). Consequently, when $X$ is
   nonempty, `OnePoint X` fails to be semi-Hausdorff without any separation assumption on $X$
   (`OnePoint.not_isSemiHausdorffSpace_of_isNowhereLocallyCompactSpace`), giving on `OnePoint ℚ`
   a compact $T_1$ non-preirreducible space that is not semi-Hausdorff.
2. **Preirreducible (hyperconnected) obstruction**: every nonempty regular open subset of a
   preirreducible space equals `Set.univ` (`PreirreducibleSpace.isRegularOpen_eq_univ`), so every
   preirreducible semi-Hausdorff space is a subsingleton
   (`PreirreducibleSpace.subsingleton_of_isSemiHausdorffSpace`).

## Main declarations

- `TopologicalSpace.IsNowhereLocallyCompactSpace`,
  `TopologicalSpace.isNowhereLocallyCompactSpace_iff`,
  `TopologicalSpace.isNowhereLocallyCompactSpace_iff_interior_eq_empty`,
  `TopologicalSpace.IsNowhereLocallyCompactSpace.interior_eq_empty`,
  `TopologicalSpace.isNowhereLocallyCompactSpace_iff_dense_compl`,
  `Topology.IsOpenEmbedding.isNowhereLocallyCompactSpace`,
  `Homeomorph.isNowhereLocallyCompactSpace_iff`,
  `TopologicalSpace.IsNowhereLocallyCompactSpace.not_weaklyLocallyCompactSpace`,
  `TopologicalSpace.IsNowhereLocallyCompactSpace.not_compactSpace`:
  definition, characterizations, open-embedding and homeomorphism permanence, and incompatibility
  with weak local compactness and compactness on nonempty spaces.
- `TopologicalSpace.instIsNowhereLocallyCompactSpaceRat`,
  `OnePoint.interior_closure_eq_univ_of_isNowhereLocallyCompactSpace`,
  `OnePoint.not_isSemiHausdorffSpace_of_isNowhereLocallyCompactSpace`,
  `OnePoint.not_isNowhereLocallyCompactSpace`:
  rational witness and the one-point compactification obstruction to semi-Hausdorffness.
- `PreirreducibleSpace.isRegularOpen_eq_univ`,
  `PreirreducibleSpace.subsingleton_of_isSemiHausdorffSpace`,
  `PreirreducibleSpace.not_isSemiHausdorffSpace`:
  preirreducible obstruction to regular open separation and semi-Hausdorffness.
- `TopologicalSpace.not_isSemiHausdorffSpace_onePoint_rat`,
  `TopologicalSpace.not_preirreducibleSpace_onePoint_rat`,
  `TopologicalSpace.exists_compact_t1Space_not_isSemiHausdorffSpace`,
  `TopologicalSpace.not_isNowhereLocallyCompactSpace_real`,
  `TopologicalSpace.exists_nontrivial_isNowhereLocallyCompactSpace`,
  `TopologicalSpace.exists_nontrivial_not_isNowhereLocallyCompactSpace`:
  compact $T_1$ non-semi-Hausdorff witness on `OnePoint ℚ` and positive/negative nontrivial
  witnesses on $\mathbb{Q}$ and $\mathbb{R}$.

## References

* Steven Clontz, *Non-Hausdorff $T_1$ Properties*, arXiv:2312.08328 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped OnePoint

namespace TopologicalSpace

section NowhereLocallyCompact

/-- A topological space $X$ is *nowhere locally compact* if no point $x \in X$ admits a compact
neighborhood. -/
class IsNowhereLocallyCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- No neighborhood of any point $x \in X$ is compact. -/
  not_isCompact_nhds : ∀ (x : X) (s : Set X), s ∈ 𝓝 x → ¬ IsCompact s

/-- Unfolding characterization of `TopologicalSpace.IsNowhereLocallyCompactSpace`. -/
@[simp, grind =]
theorem isNowhereLocallyCompactSpace_iff (X : Type*) [TopologicalSpace X] :
    IsNowhereLocallyCompactSpace X ↔ ∀ (x : X) (s : Set X), s ∈ 𝓝 x → ¬ IsCompact s :=
  ⟨fun h ↦ h.not_isCompact_nhds, fun h ↦ ⟨h⟩⟩

variable {X : Type*} [TopologicalSpace X]

/-- A topological space $X$ is nowhere locally compact if and only if every compact subset of $X$
has empty interior. -/
theorem isNowhereLocallyCompactSpace_iff_interior_eq_empty :
    IsNowhereLocallyCompactSpace X ↔ ∀ (K : Set X), IsCompact K → interior K = ∅ := by
  rw [isNowhereLocallyCompactSpace_iff]
  refine ⟨fun h K hK ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, fun h x s hs hs_c ↦ ?_⟩
  · exact h x K (mem_interior_iff_mem_nhds.mp hx) hK
  · have hx : x ∈ interior s := mem_interior_iff_mem_nhds.mpr hs
    rw [h s hs_c] at hx
    exact hx

/-- In a nowhere locally compact space, every compact subset has empty interior. -/
theorem IsNowhereLocallyCompactSpace.interior_eq_empty [hX : IsNowhereLocallyCompactSpace X]
    {K : Set X} (hK : IsCompact K) : interior K = ∅ :=
  isNowhereLocallyCompactSpace_iff_interior_eq_empty.mp hX K hK

/-- A topological space $X$ is nowhere locally compact if and only if every compact subset of $X$
has dense complement. -/
theorem isNowhereLocallyCompactSpace_iff_dense_compl :
    IsNowhereLocallyCompactSpace X ↔ ∀ (K : Set X), IsCompact K → Dense Kᶜ := by
  simp only [isNowhereLocallyCompactSpace_iff_interior_eq_empty, interior_eq_empty_iff_dense_compl]

/-- A nonempty nowhere locally compact space is not weakly locally compact. -/
theorem IsNowhereLocallyCompactSpace.not_weaklyLocallyCompactSpace [Nonempty X]
    [IsNowhereLocallyCompactSpace X] : ¬ WeaklyLocallyCompactSpace X := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  rcases h.exists_compact_mem_nhds x with ⟨s, hs_c, hs⟩
  exact IsNowhereLocallyCompactSpace.not_isCompact_nhds x s hs hs_c

/-- A nonempty nowhere locally compact space is not compact. -/
theorem IsNowhereLocallyCompactSpace.not_compactSpace [Nonempty X]
    [IsNowhereLocallyCompactSpace X] : ¬ CompactSpace X :=
  fun _ ↦ IsNowhereLocallyCompactSpace.not_weaklyLocallyCompactSpace (X := X) inferInstance

end NowhereLocallyCompact

end TopologicalSpace

section Permanence

/-- Nowhere local compactness is inherited along any open embedding $j : X \hookrightarrow Y$. -/
theorem Topology.IsOpenEmbedding.isNowhereLocallyCompactSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [hY : TopologicalSpace.IsNowhereLocallyCompactSpace Y] {j : X → Y}
    (hj : IsOpenEmbedding j) : TopologicalSpace.IsNowhereLocallyCompactSpace X := by
  refine ⟨fun x s hs hs_c ↦ ?_⟩
  exact hY.not_isCompact_nhds (j x) (j '' s) (hj.isOpenMap.image_mem_nhds hs)
    (hs_c.image hj.continuous)

/-- Nowhere local compactness is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.isNowhereLocallyCompactSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsNowhereLocallyCompactSpace X ↔
      TopologicalSpace.IsNowhereLocallyCompactSpace Y :=
  ⟨fun hX ↦ @Topology.IsOpenEmbedding.isNowhereLocallyCompactSpace Y X _ _ hX _
      e.symm.isOpenEmbedding,
    fun hY ↦ @Topology.IsOpenEmbedding.isNowhereLocallyCompactSpace X Y _ _ hY _
      e.isOpenEmbedding⟩

end Permanence

namespace TopologicalSpace

/-- The rational line $\mathbb{Q}$ with its Euclidean subspace topology is nowhere locally
compact. -/
instance instIsNowhereLocallyCompactSpaceRat : IsNowhereLocallyCompactSpace ℚ :=
  isNowhereLocallyCompactSpace_iff_interior_eq_empty.mpr fun _ hK ↦
    Rat.interior_compact_eq_empty hK

end TopologicalSpace

section OnePointObstruction

/-- In the one-point compactification `OnePoint X` of a nowhere locally compact space $X$, every
open neighborhood $U$ of $\infty$ has dense closure and satisfies
$\mathrm{int}(\overline{U}) = \mathrm{univ}$. -/
theorem OnePoint.interior_closure_eq_univ_of_isNowhereLocallyCompactSpace {X : Type*}
    [TopologicalSpace X] [hX : TopologicalSpace.IsNowhereLocallyCompactSpace X]
    {U : Set (OnePoint X)} (hU_open : IsOpen U) (hinf : ∞ ∈ U) :
    interior (closure U) = Set.univ := by
  have hK : IsCompact ((((↑) : X → OnePoint X) ⁻¹' U)ᶜ) :=
    ((OnePoint.isOpen_iff_of_mem hinf).mp hU_open).2
  have hcl : closure U = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro z
    induction z using OnePoint.rec with
    | infty => exact subset_closure hinf
    | coe x =>
      rw [mem_closure_iff]
      intro o ho hxo
      have hV_nhds : ((↑) : X → OnePoint X) ⁻¹' o ∈ 𝓝 x :=
        (OnePoint.continuous_coe.isOpen_preimage o ho).mem_nhds hxo
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      have hsub : ((↑) : X → OnePoint X) ⁻¹' o ⊆ (((↑) : X → OnePoint X) ⁻¹' U)ᶜ := by
        intro y hy hyU
        exact Set.eq_empty_iff_forall_notMem.mp hdisj (y : OnePoint X) ⟨hy, hyU⟩
      exact hX.not_isCompact_nhds x _ (mem_of_superset hV_nhds hsub) hK
  rw [hcl, interior_univ]

/-- The one-point compactification `OnePoint X` of a nonempty nowhere locally compact space $X$
is not semi-Hausdorff, without assuming any separation axiom on $X$. -/
theorem OnePoint.not_isSemiHausdorffSpace_of_isNowhereLocallyCompactSpace {X : Type*}
    [TopologicalSpace X] [Nonempty X] [TopologicalSpace.IsNowhereLocallyCompactSpace X] :
    ¬ TopologicalSpace.IsSemiHausdorffSpace (OnePoint X) := by
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases TopologicalSpace.isSemiHausdorffSpace_iff_exists_isRegularOpen.mp h
      (OnePoint.infty_ne_coe x₀) with ⟨U, hU, hinf, hx₀⟩
  have huniv : U = Set.univ := by
    rw [← hU.interior_closure,
      OnePoint.interior_closure_eq_univ_of_isNowhereLocallyCompactSpace hU.isOpen hinf]
  exact hx₀ (huniv ▸ Set.mem_univ _)

/-- No one-point compactification `OnePoint X` is nowhere locally compact. -/
theorem OnePoint.not_isNowhereLocallyCompactSpace (X : Type*) [TopologicalSpace X] :
    ¬ TopologicalSpace.IsNowhereLocallyCompactSpace (OnePoint X) :=
  fun h ↦ @TopologicalSpace.IsNowhereLocallyCompactSpace.not_compactSpace
    (OnePoint X) _ inferInstance h inferInstance

end OnePointObstruction

section PreirreducibleObstruction

/-- Every nonempty regular open subset of a preirreducible space equals `Set.univ`. -/
theorem PreirreducibleSpace.isRegularOpen_eq_univ {X : Type*} [TopologicalSpace X]
    [PreirreducibleSpace X] {U : Set X} (hU : TopologicalSpace.IsRegularOpen U)
    (hne : U.Nonempty) : U = Set.univ := by
  rw [← hU.interior_closure, (hU.isOpen.dense hne).closure_eq, interior_univ]

/-- Every preirreducible semi-Hausdorff space has at most one point (`Subsingleton X`). -/
theorem PreirreducibleSpace.subsingleton_of_isSemiHausdorffSpace {X : Type*} [TopologicalSpace X]
    [PreirreducibleSpace X] [hX : TopologicalSpace.IsSemiHausdorffSpace X] : Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  by_contra hxy
  rcases TopologicalSpace.isSemiHausdorffSpace_iff_exists_isRegularOpen.mp hX hxy with
    ⟨U, hU, hxU, hyU⟩
  exact hyU (PreirreducibleSpace.isRegularOpen_eq_univ hU ⟨x, hxU⟩ ▸ Set.mem_univ y)

/-- No nontrivial preirreducible topological space is semi-Hausdorff. -/
theorem PreirreducibleSpace.not_isSemiHausdorffSpace {X : Type*} [TopologicalSpace X]
    [PreirreducibleSpace X] [Nontrivial X] : ¬ TopologicalSpace.IsSemiHausdorffSpace X :=
  fun _ ↦ not_subsingleton X PreirreducibleSpace.subsingleton_of_isSemiHausdorffSpace

end PreirreducibleObstruction

namespace TopologicalSpace

section Witnesses

/-- The one-point compactification `OnePoint ℚ` of $\mathbb{Q}$ is not semi-Hausdorff. -/
theorem not_isSemiHausdorffSpace_onePoint_rat : ¬ IsSemiHausdorffSpace (OnePoint ℚ) :=
  OnePoint.not_isSemiHausdorffSpace_of_isNowhereLocallyCompactSpace

/-- The one-point compactification `OnePoint ℚ` is not preirreducible, showing that its failure of
semi-Hausdorffness is independent of the preirreducible obstruction. -/
theorem not_preirreducibleSpace_onePoint_rat : ¬ PreirreducibleSpace (OnePoint ℚ) := by
  intro h
  let U : Set (OnePoint ℚ) := (↑) '' Set.Iio (0 : ℚ)
  let V : Set (OnePoint ℚ) := (↑) '' Set.Ioi (0 : ℚ)
  have hU_open : IsOpen U := OnePoint.isOpen_image_coe.mpr isOpen_Iio
  have hV_open : IsOpen V := OnePoint.isOpen_image_coe.mpr isOpen_Ioi
  have hU_ne : U.Nonempty := ⟨((-1 : ℚ) : OnePoint ℚ), -1, by norm_num, rfl⟩
  have hV_ne : V.Nonempty := ⟨((1 : ℚ) : OnePoint ℚ), 1, by norm_num, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩ :=
    nonempty_preirreducible_inter hU_open hV_open hU_ne hV_ne
  have hxy : y = x := OnePoint.coe_injective hyx
  linarith [Set.mem_Iio.mp hx, Set.mem_Ioi.mp (hxy ▸ hy)]

/-- Separating witness: there exists a nontrivial compact $T_1$ topological space (`OnePoint ℚ`)
that is not semi-Hausdorff. -/
theorem exists_compact_t1Space_not_isSemiHausdorffSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      @CompactSpace X t ∧ @T1Space X t ∧ Nontrivial X ∧ ¬ @IsSemiHausdorffSpace X t :=
  ⟨OnePoint ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    not_isSemiHausdorffSpace_onePoint_rat⟩

/-- The Euclidean real line $\mathbb{R}$ is not nowhere locally compact. -/
theorem not_isNowhereLocallyCompactSpace_real : ¬ IsNowhereLocallyCompactSpace ℝ := by
  intro h
  exact h.not_weaklyLocallyCompactSpace inferInstance

/-- Positive witness: $\mathbb{Q}$ is a nontrivial nowhere locally compact space. -/
theorem exists_nontrivial_isNowhereLocallyCompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X), Nontrivial X ∧ @IsNowhereLocallyCompactSpace X t :=
  ⟨ℚ, inferInstance, inferInstance, instIsNowhereLocallyCompactSpaceRat⟩

/-- Negative witness: $\mathbb{R}$ is a nontrivial topological space that is not nowhere locally
compact. -/
theorem exists_nontrivial_not_isNowhereLocallyCompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X), Nontrivial X ∧ ¬ @IsNowhereLocallyCompactSpace X t :=
  ⟨ℝ, inferInstance, inferInstance, not_isNowhereLocallyCompactSpace_real⟩

end Witnesses

end TopologicalSpace
