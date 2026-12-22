/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import PaperLib.Topology.UniformSpace.Premetric

/-!
# Weil Completeness, Continuous Invariant Pseudometrics, and Complete Subsets

A topological group `G` is **Weil-complete** (`TopologicalGroup.IsWeilComplete`) if it is complete
with respect to its left uniformity `IsTopologicalGroup.leftUniformSpace G` (equivalently, its right
uniformity `IsTopologicalGroup.rightUniformSpace G`). Since the bilateral uniformity
`IsTopologicalGroup.twoSidedUniformSpace G` refines the left uniformity, every Weil-complete
topological group is Raïkov-complete; conversely, on SIN groups (and in particular abelian
topological groups) the two uniformities coincide, so Weil completeness and Raïkov completeness are
equivalent.

This module develops Weil completeness, the Hewitt–Ross theorem constructing continuous right- and
left-invariant pseudometrics subordinate to any identity neighborhood without metrizability or first
countability, Arhangel'skii–Tkachenko's dichotomy for Cauchy filters relative to complete subsets of
abelian topological groups, and concrete examples on `ℝ`, `ℤ`, `ℚ`, `Circle`, and `GL (Fin 2) ℝ`.

## Main definitions

* `TopologicalGroup.IsWeilComplete`, `TopologicalAddGroup.IsWeilComplete`: typeclasses recording
  completeness with respect to `IsTopologicalGroup.leftUniformSpace` /
  `IsTopologicalAddGroup.leftUniformSpace`.
* `ContinuousMulEquiv.leftUniformEquiv`, `ContinuousAddEquiv.leftUniformEquiv`: the canonical
  left-uniform equivalence induced by a topological group isomorphism.

## Main results

* `TopologicalGroup.isWeilComplete_iff_completeSpace_right`,
  `TopologicalGroup.IsWeilComplete.isRaikovComplete`,
  `TopologicalGroup.isWeilComplete_iff_isRaikovComplete_of_isSINGroup`,
  `TopologicalGroup.isWeilComplete_iff_isRaikovComplete`: equivalence of left and right
  completeness, implication to Raïkov completeness, and equivalence on SIN and abelian groups.
* `TopologicalGroup.cauchy_left_iff`, `TopologicalAddGroup.cauchy_left_sub_iff`,
  `TopologicalGroup.cauchy_left_le_nhds_iff_mem_iInter_closure`: neighborhood and adherence-point
  criteria for left-uniformity Cauchy filters.
* `TopologicalGroup.IsWeilComplete.of_compactSpace`,
  `TopologicalGroup.IsWeilComplete.of_discreteTopology`,
  `TopologicalGroup.IsWeilComplete.of_weaklyLocallyCompactSpace`,
  `TopologicalGroup.IsWeilComplete.subgroup_of_isClosed`,
  `TopologicalGroup.IsWeilComplete.prod`, `TopologicalGroup.IsWeilComplete.pi`,
  `ContinuousMulEquiv.isWeilComplete_iff`: permanence of Weil completeness.
* `TopologicalGroup.exists_continuous_rightInvariant_pseudometric_ball_subset`,
  `TopologicalGroup.exists_continuous_leftInvariant_pseudometric_ball_subset`,
  `TopologicalGroup.mem_uniformity_left_of_isLeftInvariant_continuous_pseudometric` (and additive
  counterparts): Hewitt–Ross continuous invariant pseudometrics subordinate to arbitrary identity
  neighborhoods.
* `TopologicalAddGroup.cauchy_tendsto_or_exists_disjoint_add_nhds`: Arhangel'skii–Tkachenko's
  complete-subset Cauchy filter dichotomy for abelian topological groups.
* Concrete examples: `TopologicalAddGroup.isWeilComplete_real`,
  `TopologicalAddGroup.isWeilComplete_int`, `TopologicalAddGroup.not_isWeilComplete_rat`,
  `TopologicalGroup.isWeilComplete_circle`, and `TopologicalGroup.isWeilComplete_GL_fin_two_real`.

## References

* [E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis, Vol. I*][hewitt-ross-1963] (1963),
  Springer, Grundlehren der mathematischen Wissenschaften 115, Theorem 8.2.
* [A. V. Arhangel'skii and M. Tkachenko,
  *Topological Groups and Related Structures*][arhangelskii-tkachenko-2008]
  (2008), Atlantis Press, Lemma 7.9.3, `doi:10.2991/978-94-91216-35-0`.
* [W. Roelcke and S. Dierolf,
  *Uniform Structures on Topological Groups and Their Quotients*][roelcke-dierolf-1981]
  (1981), McGraw-Hill, `Zbl 0489.22001`.
* [D. A. Raïkov, *On the completion of topological groups*][raikov-1946] (1946), Izv. Akad. Nauk
  SSSR Ser. Mat. 10, 513–528, `Zbl 0061.04206`.
* [N. Bourbaki, *Elements of Mathematics. General Topology, Part 1*][bourbaki1966] (1966),
  Hermann / Addison-Wesley, `MR205210`, `Zbl 0301.54001`.
* Ol'ga V. Sipacheva, Mikhail G. Tkachenko, *The completeness of free Boolean topological
  groups*, arXiv:2507.12289 (2025) (source licensed under CC BY 4.0).

## Tags

topological group, Weil completeness, Raïkov completeness, Hewitt–Ross theorem,
invariant pseudometric, Cauchy filter
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal Pointwise SetRel Uniformity

/-! ### Weil Completeness, Raïkov Comparison, and Cauchy Criteria -/

/-- A topological additive group `G` is **Weil-complete** if it is complete with respect to its
left uniformity `IsTopologicalAddGroup.leftUniformSpace G`. -/
@[mk_iff]
class TopologicalAddGroup.IsWeilComplete (G : Type*) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : Prop where
  /-- Completeness with respect to the left uniformity. -/
  completeSpace_left : @CompleteSpace G (IsTopologicalAddGroup.leftUniformSpace G)

/-- A topological group `G` is **Weil-complete** if it is complete with respect to its left
uniformity `IsTopologicalGroup.leftUniformSpace G`. -/
@[to_additive TopologicalAddGroup.IsWeilComplete, mk_iff]
class TopologicalGroup.IsWeilComplete (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop where
  /-- Completeness with respect to the left uniformity. -/
  completeSpace_left : @CompleteSpace G (IsTopologicalGroup.leftUniformSpace G)

attribute [to_additive existing TopologicalAddGroup.isWeilComplete_iff]
  TopologicalGroup.isWeilComplete_iff

namespace TopologicalGroup

section ComparisonAndCriteria

/-- A topological group is Weil-complete if and only if its right uniformity is complete. -/
@[to_additive TopologicalAddGroup.isWeilComplete_iff_completeSpace_right
  /-- A topological additive group is Weil-complete iff its right uniformity is complete. -/]
theorem isWeilComplete_iff_completeSpace_right (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsWeilComplete G ↔ @CompleteSpace G (IsTopologicalGroup.rightUniformSpace G) := by
  rw [isWeilComplete_iff, IsTopologicalGroup.completeSpace_rightUniformSpace_iff_leftUniformSpace]

/-- Every Weil-complete topological group is Raïkov-complete. -/
@[to_additive /-- Every Weil-complete topological additive group is Raïkov-complete. -/]
theorem IsWeilComplete.isRaikovComplete {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalGroup.IsWeilComplete G] :
    TopologicalGroup.IsRaikovComplete G := by
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  refine ⟨⟨fun {ℱ} hℱ ↦ ?_⟩⟩
  have hℱL : @Cauchy G (IsTopologicalGroup.leftUniformSpace G) ℱ :=
    hℱ.mono_uniformSpace (IsTopologicalGroup.twoSidedUniformSpace_le_leftUniformSpace G)
  exact @CompleteSpace.complete G (IsTopologicalGroup.leftUniformSpace G)
    IsWeilComplete.completeSpace_left ℱ hℱL

/-- On a SIN group `G`, Weil completeness and Raïkov completeness coincide. -/
@[to_additive TopologicalAddGroup.isWeilComplete_iff_isRaikovComplete_of_isSINAddGroup
  /-- On a SIN additive group `G`, Weil completeness and Raïkov completeness coincide. -/]
theorem isWeilComplete_iff_isRaikovComplete_of_isSINGroup (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalGroup.IsSINGroup G] :
    TopologicalGroup.IsWeilComplete G ↔ TopologicalGroup.IsRaikovComplete G := by
  rw [isWeilComplete_iff, isRaikovComplete_iff,
    twoSidedUniformSpace_eq_rightUniformSpace G, leftUniformSpace_eq_rightUniformSpace G]

/-- On a commutative topological group `G`, Weil completeness and Raïkov completeness coincide. -/
@[to_additive TopologicalAddGroup.isWeilComplete_iff_isRaikovComplete
  /-- On an abelian topological group `G`, Weil completeness and Raïkov completeness coincide. -/]
theorem isWeilComplete_iff_isRaikovComplete (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    TopologicalGroup.IsWeilComplete G ↔ TopologicalGroup.IsRaikovComplete G :=
  isWeilComplete_iff_isRaikovComplete_of_isSINGroup G

/-- Left-uniformity Cauchy filter criterion in terms of identity neighborhoods `U ∈ 𝓝 1`. -/
@[to_additive TopologicalAddGroup.cauchy_left_iff
  /-- Left-uniformity Cauchy filter criterion in terms of zero neighborhoods `U ∈ 𝓝 0`. -/]
theorem cauchy_left_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ℱ : Filter G} :
    @Cauchy G (IsTopologicalGroup.leftUniformSpace G) ℱ ↔
      ℱ.NeBot ∧ ∀ U ∈ 𝓝 (1 : G), ∃ F ∈ ℱ, ∀ x ∈ F, ∀ y ∈ F, x⁻¹ * y ∈ U := by
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  have hbas : (𝓤 G).HasBasis (fun U : Set G ↦ U ∈ 𝓝 1)
      (fun U ↦ { p : G × G | p.1⁻¹ * p.2 ∈ U }) :=
    (𝓝 (1 : G)).basis_sets.comap (fun p : G × G ↦ p.1⁻¹ * p.2)
  exact hbas.cauchy_iff

/-- A Cauchy filter for `leftUniformSpace G` converges to `x` iff `x` belongs to the closure of
every set in the filter. -/
@[to_additive TopologicalAddGroup.cauchy_left_le_nhds_iff_mem_iInter_closure
  /-- A Cauchy filter for `leftUniformSpace G` converges to `x` iff `x` belongs to the closure of
  every set in the filter. -/]
theorem cauchy_left_le_nhds_iff_mem_iInter_closure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {ℱ : Filter G}
    (hℱ : @Cauchy G (IsTopologicalGroup.leftUniformSpace G) ℱ) {x : G} :
    ℱ ≤ 𝓝 x ↔ x ∈ ⋂ F ∈ ℱ, closure F := by
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  rw [le_nhds_iff_adhp_of_cauchy hℱ, clusterPt_iff_forall_mem_closure, Set.mem_iInter₂]

end ComparisonAndCriteria

end TopologicalGroup

namespace TopologicalAddGroup

/-- On an abelian topological group `G`, a filter `ℱ` is Cauchy in the group uniformity iff it is
proper and every `U ∈ 𝓝 0` contains `F - F` for some `F ∈ ℱ`. -/
theorem cauchy_left_sub_iff {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {ℱ : Filter G} :
    @Cauchy G (IsTopologicalAddGroup.leftUniformSpace G) ℱ ↔
      ℱ.NeBot ∧ ∀ U ∈ 𝓝 (0 : G), ∃ F ∈ ℱ, F - F ⊆ U := by
  rw [cauchy_left_iff]
  refine and_congr Iff.rfl (forall₂_congr fun U _ ↦ exists_congr fun F ↦ and_congr_right fun _ ↦ ?_)
  constructor
  · rintro h _ ⟨a, ha, b, hb, rfl⟩
    change a - b ∈ U
    rw [sub_eq_neg_add]
    exact h b hb a ha
  · intro h x hx y hy
    rw [← sub_eq_neg_add]
    exact h (Set.sub_mem_sub hy hx)

end TopologicalAddGroup

/-! ### Permanence of Weil Completeness -/

namespace TopologicalGroup

section Permanence

/-- Every compact topological group is Weil-complete. -/
@[to_additive /-- Every compact topological additive group is Weil-complete. -/]
instance (priority := 100) IsWeilComplete.of_compactSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] : IsWeilComplete G :=
  ⟨by let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G; exact inferInstance⟩

/-- Every discrete topological group is Weil-complete. -/
@[to_additive /-- Every discrete topological additive group is Weil-complete. -/]
instance (priority := 100) IsWeilComplete.of_discreteTopology (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] : IsWeilComplete G := by
  refine ⟨?_⟩
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  have hdisc : DiscreteUniformity G := discreteUniformity_iff_setRelId_mem_uniformity.mpr <|
    mem_comap.mpr ⟨{1}, (isOpen_discrete _).mem_nhds rfl, fun ⟨x, y⟩ hxy ↦ by
      simpa [SetRel.id, inv_mul_eq_one] using hxy⟩
  exact inferInstance

/-- Every weakly locally compact (in particular, locally compact) topological group is
Weil-complete. -/
@[to_additive /-- Every weakly locally compact (in particular, locally compact) topological
additive group is Weil-complete. -/]
theorem IsWeilComplete.of_weaklyLocallyCompactSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] : IsWeilComplete G := by
  refine ⟨?_⟩
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  have hL : IsLeftUniformGroup G := ⟨rfl⟩
  exact IsLeftUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G

/-- Every closed subgroup of a Weil-complete topological group is Weil-complete. -/
@[to_additive
  /-- Every closed additive subgroup of a Weil-complete topological additive group is
  Weil-complete. -/]
theorem IsWeilComplete.subgroup_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsWeilComplete G) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) : IsWeilComplete H := by
  rw [isWeilComplete_iff]
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  have instG : CompleteSpace G := hG.completeSpace_left
  have hcomp : IsComplete (H : Set G) := hH.isComplete
  have hind : @IsUniformInducing H G (IsTopologicalGroup.leftUniformSpace H)
      (IsTopologicalGroup.leftUniformSpace G) H.subtype :=
    IsTopologicalGroup.isUniformInducing_left_of_isInducing IsInducing.subtypeVal
  rw [@completeSpace_iff_isComplete_range H G (IsTopologicalGroup.leftUniformSpace H)
    (IsTopologicalGroup.leftUniformSpace G) H.subtype hind]
  have hrange : Set.range (H.subtype : H → G) = (H : Set G) := by ext x; simp
  rwa [hrange]

/-- Instance version of closed-subgroup permanence for Weil completeness. -/
@[to_additive TopologicalAddGroup.instIsWeilCompleteAddSubgroup]
instance instIsWeilCompleteSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [IsWeilComplete G] (H : Subgroup G)
    [hH : Fact (IsClosed (H : Set G))] : IsWeilComplete H :=
  ‹IsWeilComplete G›.subgroup_of_isClosed H hH.out

/-- The binary product of two Weil-complete topological groups is Weil-complete. -/
@[to_additive /-- The binary product of two Weil-complete topological additive groups is
Weil-complete. -/]
theorem IsWeilComplete.prod {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (hG : IsWeilComplete G) (hH : IsWeilComplete H) : IsWeilComplete (G × H) := by
  rw [isWeilComplete_iff, IsTopologicalGroup.leftUniformSpace_prod]
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  let _ : UniformSpace H := IsTopologicalGroup.leftUniformSpace H
  have instG : CompleteSpace G := hG.completeSpace_left
  have instH : CompleteSpace H := hH.completeSpace_left
  exact inferInstance

/-- Instance version of `IsWeilComplete.prod`. -/
@[to_additive TopologicalAddGroup.instIsWeilCompleteProd]
instance instIsWeilCompleteProd {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [IsWeilComplete G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [IsWeilComplete H] :
    IsWeilComplete (G × H) :=
  ‹IsWeilComplete G›.prod ‹IsWeilComplete H›

/-- An arbitrary Cartesian product of Weil-complete topological groups is Weil-complete. -/
@[to_additive /-- An arbitrary Cartesian product of Weil-complete topological additive groups is
Weil-complete. -/]
theorem IsWeilComplete.pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (hG : ∀ i, IsWeilComplete (G i)) : IsWeilComplete (∀ i, G i) := by
  rw [isWeilComplete_iff, IsTopologicalGroup.leftUniformSpace_pi]
  let _ : ∀ i, UniformSpace (G i) := fun i ↦ IsTopologicalGroup.leftUniformSpace (G i)
  have instGi : ∀ i, CompleteSpace (G i) := fun i ↦ (hG i).completeSpace_left
  exact inferInstance

/-- Instance version of `IsWeilComplete.pi`. -/
@[to_additive TopologicalAddGroup.instIsWeilCompletePi]
instance instIsWeilCompletePi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, IsWeilComplete (G i)] : IsWeilComplete (∀ i, G i) :=
  IsWeilComplete.pi fun _ ↦ inferInstance

end Permanence

end TopologicalGroup

namespace ContinuousMulEquiv

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A topological group isomorphism `e : G ≃ₜ* H` as a left-uniform equivalence. -/
@[expose, to_additive /-- Additive topological group isomorphism as a left-uniform equivalence. -/]
def leftUniformEquiv (e : G ≃ₜ* H) :
    @UniformEquiv G H (IsTopologicalGroup.leftUniformSpace G)
      (IsTopologicalGroup.leftUniformSpace H) :=
  @UniformEquiv.mk G H (IsTopologicalGroup.leftUniformSpace G)
    (IsTopologicalGroup.leftUniformSpace H) e.toEquiv
    (IsTopologicalGroup.uniformContinuous_left_of_continuous (f := e) e.continuous_toFun)
    (IsTopologicalGroup.uniformContinuous_left_of_continuous (f := e.symm) e.continuous_invFun)

@[to_additive (attr := simp, grind =) /-- Evaluation of `e.leftUniformEquiv` at `x`. -/]
theorem leftUniformEquiv_apply (e : G ≃ₜ* H) (x : G) :
    (let _ := IsTopologicalGroup.leftUniformSpace G
     let _ := IsTopologicalGroup.leftUniformSpace H; e.leftUniformEquiv x) = e x := rfl

@[to_additive (attr := simp, grind =) /-- Evaluation of `e.leftUniformEquiv.symm` at `y`. -/]
theorem leftUniformEquiv_symm_apply (e : G ≃ₜ* H) (y : H) :
    (let _ := IsTopologicalGroup.leftUniformSpace G
     let _ := IsTopologicalGroup.leftUniformSpace H; e.leftUniformEquiv.symm y) = e.symm y := rfl

/-- Invariance of `TopologicalGroup.IsWeilComplete` across a topological group isomorphism. -/
@[to_additive
  /-- Invariance of `TopologicalAddGroup.IsWeilComplete` across an additive topological group
  isomorphism. -/]
theorem isWeilComplete_iff (e : G ≃ₜ* H) :
    TopologicalGroup.IsWeilComplete G ↔ TopologicalGroup.IsWeilComplete H := by
  rw [TopologicalGroup.isWeilComplete_iff, TopologicalGroup.isWeilComplete_iff]
  exact @UniformEquiv.completeSpace_iff G H (IsTopologicalGroup.leftUniformSpace G)
    (IsTopologicalGroup.leftUniformSpace H) e.leftUniformEquiv

end ContinuousMulEquiv

/-! ### Hewitt–Ross Continuous Invariant Pseudometrics (Theorem 8.2) -/

section HewittRoss

private lemma exists_symm_nhds_one_cube_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), V⁻¹ = V ∧ V * V * V ⊆ W := by
  rcases exists_nhds_one_split hW with ⟨A, hA, hAA⟩
  rcases exists_nhds_one_split hA with ⟨B, hB, hBB⟩
  have hB_sub_A : B ⊆ A := fun x hx ↦ by simpa using hBB x hx 1 (mem_of_mem_nhds hB)
  refine ⟨B ∩ B⁻¹, inter_mem hB (inv_mem_nhds_one G hB), by ext x; simp [and_comm], ?_⟩
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
  exact hAA _ (hBB x hx.1 y hy.1) _ (hB_sub_A hz.1)

private lemma exists_symm_antitone_nhds_one_cube_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V : ℕ → Set G,
      V 0 ⊆ U ∧ (∀ n, V n ∈ 𝓝 (1 : G)) ∧ (∀ n, (V n)⁻¹ = V n) ∧
        Antitone V ∧ ∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n := by
  let S₀ : { S : Set G // S ∈ 𝓝 (1 : G) ∧ S⁻¹ = S } :=
    ⟨U ∩ U⁻¹, inter_mem hU (inv_mem_nhds_one G hU), by ext x; simp [and_comm]⟩
  let step : { S : Set G // S ∈ 𝓝 (1 : G) ∧ S⁻¹ = S } →
      { S : Set G // S ∈ 𝓝 (1 : G) ∧ S⁻¹ = S } := fun S ↦
    let h := exists_symm_nhds_one_cube_subset S.property.1
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
  let seq : ℕ → { S : Set G // S ∈ 𝓝 (1 : G) ∧ S⁻¹ = S } := Nat.rec S₀ (fun _ ↦ step)
  let V : ℕ → Set G := fun n ↦ (seq n).val
  have hV_nhds : ∀ n, V n ∈ 𝓝 (1 : G) := fun n ↦ (seq n).property.1
  have hV_symm : ∀ n, (V n)⁻¹ = V n := fun n ↦ (seq n).property.2
  have hV_cube : ∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n := fun n ↦
    (exists_symm_nhds_one_cube_subset (seq n).property.1).choose_spec.2.2
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun n x hx ↦ by
    have h1 : (1 : G) ∈ V (n + 1) := mem_of_mem_nhds (hV_nhds (n + 1))
    simpa only [mul_one] using hV_cube n (Set.mul_mem_mul (Set.mul_mem_mul hx h1) h1)
  exact ⟨V, Set.inter_subset_left, hV_nhds, hV_symm, hV_anti, hV_cube⟩

private lemma birkhoffKakutaniPreNNDist_lt_of_mem {G : Type*} [Group G] {V : ℕ → Set G}
    (hanti : Antitone V) {x y : G} {n : ℕ} (hmem : y * x⁻¹ ∈ V n) :
    (TopologicalGroup.birkhoffKakutaniPreNNDist V x y : ℝ) < (1 / 2 : ℝ) ^ n := by
  classical
  rw [TopologicalGroup.birkhoffKakutaniPreNNDist_def]
  split_ifs with h
  · have hlt : n < Nat.find h := by
      by_contra hle
      exact Nat.find_spec h (hanti (not_lt.mp hle) hmem)
    push_cast
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
  · positivity

private lemma mem_zero_of_birkhoffKakutaniPreNNDist_lt_one {G : Type*} [Group G] {V : ℕ → Set G}
    {g : G} (hlt : (TopologicalGroup.birkhoffKakutaniPreNNDist V 1 g : ℝ) < 1) :
    g ∈ V 0 := by
  classical
  by_contra hnot
  rw [TopologicalGroup.birkhoffKakutaniPreNNDist_def] at hlt
  split_ifs at hlt with hex
  · have h0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex (by simpa using hnot))
    rw [h0] at hlt
    norm_num at hlt
  · exact hex ⟨0, by simpa using hnot⟩

/-- **Hewitt–Ross continuous invariant pseudometric theorem (right-invariant form)**: for any
topological group `G` and identity neighborhood `U ∈ 𝓝 1`, there exists a jointly continuous,
right-invariant pseudometric `d` on `G` such that `{g : G | d g 1 < 1} ⊆ U`. -/
theorem TopologicalGroup.exists_continuous_rightInvariant_pseudometric_ball_subset {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ d : G → G → ℝ,
      QuasiUniformity.IsPseudometric d ∧
      QuasiUniformity.IsContinuousPremetric d ∧
      IsRightInvariantDist d ∧
      {g : G | d g 1 < 1} ⊆ U := by
  -- Step 1: Build a symmetric cubed-shrinking sequence `V` of identity neighborhoods in `U`.
  obtain ⟨V, hV₀, hV_nhds, hV_symm, hV_anti, hV_cube⟩ :=
    exists_symm_antitone_nhds_one_cube_subset hU
  let pre := birkhoffKakutaniPreNNDist V
  have h1 : ∀ n, (1 : G) ∈ V n := fun n ↦ mem_of_mem_nhds (hV_nhds n)
  have hself : ∀ x, pre x x = 0 := birkhoffKakutaniPreNNDist_self h1
  have hsymm : ∀ x y, pre x y = pre y x := birkhoffKakutaniPreNNDist_comm hV_symm
  let m : PseudoMetricSpace G := PseudoMetricSpace.ofPreNNDist pre hself hsymm
  let d : G → G → ℝ := fun x y ↦ 2 * @dist G m.toDist x y
  -- Step 2: Verify that `d := 2 * dist_m` is a right-invariant pseudometric.
  have hd_pseudo : QuasiUniformity.IsPseudometric d := by
    rw [QuasiUniformity.isPseudometric_iff]
    refine ⟨⟨⟨fun x y ↦ mul_nonneg zero_le_two (@dist_nonneg G m x y),
        fun x ↦ by simp [d]⟩,
      fun x y z ↦ by
        simp only [d, ← mul_add]
        exact mul_le_mul_of_nonneg_left (@dist_triangle G m x y z) zero_le_two⟩,
      fun x y ↦ by simp only [d, @dist_comm G m x y]⟩
  have hd_right : IsRightInvariantDist d :=
    (isRightInvariantDist_ofPreNNDist pre hself hsymm
      (birkhoffKakutaniPreNNDist_mul_right V)).const_mul 2
  -- Step 3: Prove right continuity (hence joint continuity) from `d y₀ y ≤ 2 * pre y₀ y`.
  have hd_rc : QuasiUniformity.IsRightContinuousPremetric d := by
    rw [QuasiUniformity.isRightContinuousPremetric_iff]
    intro x₀
    rw [continuous_iff_continuousAt]
    intro y₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    have hcont : ContinuousAt (fun y : G ↦ y * y₀⁻¹) y₀ :=
      (continuous_id.mul continuous_const).continuousAt
    have hnhds : (fun y : G ↦ y * y₀⁻¹) ⁻¹' V n ∈ 𝓝 y₀ :=
      hcont.preimage_mem_nhds (by simpa only [mul_inv_cancel] using hV_nhds n)
    refine Filter.mem_of_superset hnhds fun y hy ↦ ?_
    have hdyy₀ : d y₀ y < ε := by
      have hdist_le : @dist G m.toDist y₀ y ≤ (pre y₀ y : ℝ) :=
        PseudoMetricSpace.dist_ofPreNNDist_le pre hself hsymm y₀ y
      have hpre_lt : (pre y₀ y : ℝ) < (1 / 2 : ℝ) ^ n :=
        birkhoffKakutaniPreNNDist_lt_of_mem hV_anti hy
      have h2_le : 2 * (pre y₀ y : ℝ) < ε := by linarith
      exact (mul_le_mul_of_nonneg_left hdist_le zero_le_two).trans_lt h2_le
    have htri₁ : d x₀ y ≤ d x₀ y₀ + d y₀ y := hd_pseudo.isQuasiPseudometric.triangle x₀ y₀ y
    have htri₂ : d x₀ y₀ ≤ d x₀ y + d y y₀ := hd_pseudo.isQuasiPseudometric.triangle x₀ y y₀
    rw [hd_pseudo.symm y y₀] at htri₂
    change dist (d x₀ y) (d x₀ y₀) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hd_cont : QuasiUniformity.IsContinuousPremetric d :=
    hd_pseudo.isContinuousPremetric_iff_isRightContinuousPremetric.mpr hd_rc
  -- Step 4: Show the unit open ball `{g | d g 1 < 1}` lies inside `V 0 ⊆ U`.
  refine ⟨d, hd_pseudo, hd_cont, hd_right, fun g hg ↦ hV₀ ?_⟩
  have hpre_le : (pre g 1 : ℝ) ≤ d g 1 :=
    PseudoMetricSpace.le_two_mul_dist_ofPreNNDist pre hself hsymm
      (birkhoffKakutaniPreNNDist_four_point_le hV_anti hV_cube) g 1
  rw [hsymm g 1] at hpre_le
  exact mem_zero_of_birkhoffKakutaniPreNNDist_lt_one (hpre_le.trans_lt hg)

/-- **Hewitt–Ross continuous invariant pseudometric theorem (additive right-invariant form)**:
for any topological additive group `G` and zero neighborhood `U ∈ 𝓝 0`, there exists a jointly
continuous, right-invariant pseudometric `d` on `G` such that `{g : G | d g 0 < 1} ⊆ U`. -/
theorem TopologicalAddGroup.exists_continuous_rightInvariant_pseudometric_ball_subset {G : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] {U : Set G} (hU : U ∈ 𝓝 (0 : G)) :
    ∃ d : G → G → ℝ,
      QuasiUniformity.IsPseudometric d ∧
      QuasiUniformity.IsContinuousPremetric d ∧
      IsRightInvariantDist d ∧
      {g : G | d g 0 < 1} ⊆ U := by
  obtain ⟨d, hd_pseudo, hd_cont, hd_right, hd_ball⟩ :=
    TopologicalGroup.exists_continuous_rightInvariant_pseudometric_ball_subset
      (G := Multiplicative G) hU
  exact ⟨d, hd_pseudo, hd_cont,
    fun x y g ↦ hd_right (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
      (Multiplicative.ofAdd g),
    hd_ball⟩

attribute
  [to_additive existing
    TopologicalAddGroup.exists_continuous_rightInvariant_pseudometric_ball_subset]
  TopologicalGroup.exists_continuous_rightInvariant_pseudometric_ball_subset

/-- **Hewitt–Ross continuous invariant pseudometric theorem (left-invariant form)**: for any
topological group `G` and identity neighborhood `U ∈ 𝓝 1`, there exists a jointly continuous,
left-invariant pseudometric `d` on `G` such that `{g : G | d g 1 < 1} ⊆ U`. -/
@[to_additive TopologicalAddGroup.exists_continuous_leftInvariant_pseudometric_ball_subset
  /-- **Hewitt–Ross continuous invariant pseudometric theorem (additive left-invariant form)**: for
  any topological additive group `G` and zero neighborhood `U ∈ 𝓝 0`, there exists a jointly
  continuous, left-invariant pseudometric `d` on `G` such that `{g : G | d g 0 < 1} ⊆ U`. -/]
theorem TopologicalGroup.exists_continuous_leftInvariant_pseudometric_ball_subset {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ d : G → G → ℝ,
      QuasiUniformity.IsPseudometric d ∧
      QuasiUniformity.IsContinuousPremetric d ∧
      IsLeftInvariantDist d ∧
      {g : G | d g 1 < 1} ⊆ U := by
  obtain ⟨d₀, hd₀_pseudo, hd₀_cont, hd₀_right, hd₀_ball⟩ :=
    exists_continuous_rightInvariant_pseudometric_ball_subset (inv_mem_nhds_one G hU)
  refine ⟨fun x y ↦ d₀ x⁻¹ y⁻¹, ?_, ?_, isLeftInvariantDist_inv_iff.mpr hd₀_right, ?_⟩
  · rw [QuasiUniformity.isPseudometric_iff]
    exact ⟨⟨⟨fun x y ↦ hd₀_pseudo.isQuasiPseudometric.isPremetric.nonneg x⁻¹ y⁻¹,
        fun x ↦ hd₀_pseudo.isQuasiPseudometric.isPremetric.self x⁻¹⟩,
      fun x y z ↦ hd₀_pseudo.isQuasiPseudometric.triangle x⁻¹ y⁻¹ z⁻¹⟩,
      fun x y ↦ hd₀_pseudo.symm x⁻¹ y⁻¹⟩
  · exact (QuasiUniformity.isContinuousPremetric_iff.mp hd₀_cont).comp
      (continuous_inv.prodMap continuous_inv)
  · intro g hg
    have hg_inv : g⁻¹ ∈ U⁻¹ := hd₀_ball (by simpa using hg)
    simpa using Set.mem_inv.mp hg_inv

/-- Openness, identity-neighborhood membership, and left-uniformity entourage membership for open
balls of a continuous left-invariant pseudometric. -/
@[to_additive TopologicalAddGroup.mem_uniformity_left_of_isLeftInvariant_continuous_pseudometric
  /-- Openness, zero-neighborhood membership, and left-uniformity entourage membership for open
  balls of a continuous left-invariant pseudometric. -/]
theorem TopologicalGroup.mem_uniformity_left_of_isLeftInvariant_continuous_pseudometric
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : G → G → ℝ}
    (hd_pseudo : QuasiUniformity.IsPseudometric d)
    (hd_cont : QuasiUniformity.IsContinuousPremetric d)
    (hd_left : IsLeftInvariantDist d) {ε : ℝ} (hε : 0 < ε) :
    IsOpen {g : G | d g 1 < ε} ∧ {g : G | d g 1 < ε} ∈ 𝓝 (1 : G) ∧
      {p : G × G | d p.1 p.2 < ε} ∈ 𝓤[IsTopologicalGroup.leftUniformSpace G] := by
  have hopen : IsOpen {g : G | d g 1 < ε} :=
    isOpen_Iio.preimage ((QuasiUniformity.isContinuousPremetric_iff.mp hd_cont).comp
      (continuous_id.prodMk continuous_const))
  have hnhds : {g : G | d g 1 < ε} ∈ 𝓝 (1 : G) :=
    hopen.mem_nhds (by simpa [hd_pseudo.isQuasiPseudometric.isPremetric.self 1] using hε)
  have hunif : {p : G × G | d p.1 p.2 < ε} ∈ 𝓤[IsTopologicalGroup.leftUniformSpace G] := by
    have hpre : {p : G × G | d p.1 p.2 < ε} =
        (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' {g : G | d g 1 < ε} := by
      ext ⟨x, y⟩
      have hdist : d x y = d (x⁻¹ * y) 1 := by
        calc d x y = d (x * 1) (x * (x⁻¹ * y)) := by simp
          _ = d 1 (x⁻¹ * y) := hd_left 1 (x⁻¹ * y) x
          _ = d (x⁻¹ * y) 1 := hd_pseudo.symm 1 (x⁻¹ * y)
      simp [hdist]
    rw [hpre]
    exact preimage_mem_comap hnhds
  exact ⟨hopen, hnhds, hunif⟩

end HewittRoss

/-! ### Arhangel'skii–Tkachenko's Complete-Subset Cauchy Dichotomy (Lemma 7.9.3) -/

namespace TopologicalAddGroup

/-- **Arhangel'skii–Tkachenko complete-subset Cauchy dichotomy**: if `K` is a subset of an abelian
topological group `G` that is complete in the subspace uniformity induced by
`IsTopologicalAddGroup.leftUniformSpace G`, then every Cauchy filter `ℱ` on `G` either converges to
some point `x ∈ K`, or satisfies `K ∩ (F + V) = ∅` for some `F ∈ ℱ` and open `V ∈ 𝓝 0`. -/
theorem cauchy_tendsto_or_exists_disjoint_add_nhds {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {K : Set G}
    (hK : @CompleteSpace K ((IsTopologicalAddGroup.leftUniformSpace G).comap Subtype.val))
    {ℱ : Filter G} (hℱ : @Cauchy G (IsTopologicalAddGroup.leftUniformSpace G) ℱ) :
    (∃ x ∈ K, ℱ ≤ 𝓝 x) ∨ (∃ F ∈ ℱ, ∃ V ∈ 𝓝 (0 : G), IsOpen V ∧ K ∩ (F + V) = ∅) := by
  rw [or_iff_not_imp_right]
  intro hnot
  push Not at hnot
  let _ : UniformSpace G := IsTopologicalAddGroup.leftUniformSpace G
  have hcomm_unif : IsTopologicalAddGroup.leftUniformSpace G =
      IsTopologicalAddGroup.rightUniformSpace G :=
    leftUniformSpace_eq_rightUniformSpace G
  have hUnifGrp : @IsUniformAddGroup G (IsTopologicalAddGroup.leftUniformSpace G) _ :=
    hcomm_unif ▸ isUniformAddGroup_of_addCommGroup (G := G)
  -- Step 1: Thicken `ℱ` by `𝓝 0` into a coarser Cauchy filter `𝒢`.
  let 𝒢 : Filter G := Filter.map (fun p : G × G ↦ p.1 + p.2) (ℱ ×ˢ 𝓝 (0 : G))
  have hℱ_le_𝒢 : ℱ ≤ 𝒢 := by
    intro S hS
    rcases mem_prod_iff.mp (mem_map.mp hS) with ⟨F, hF, W, hW, hsub⟩
    exact mem_of_superset hF fun y hy ↦ by
      simpa using hsub (⟨hy, mem_of_mem_nhds hW⟩ : (y, 0) ∈ F ×ˢ W)
  have h𝒢_cauchy : Cauchy 𝒢 := (hℱ.prod cauchy_nhds).map uniformContinuous_add
  -- Step 2: Pull `𝒢` back to `K` as a proper Cauchy filter using the failure of disjointness.
  have hne : (Filter.comap (Subtype.val : K → G) 𝒢).NeBot := by
    rw [Filter.comap_neBot_iff]
    intro S hS
    rcases mem_prod_iff.mp (mem_map.mp hS) with ⟨F, hF, W, hW, hsub⟩
    obtain ⟨k, hkK, f, hf, v, hv, hfv⟩ :=
      hnot F hF (interior W) (interior_mem_nhds.mpr hW) isOpen_interior
    refine ⟨⟨k, hkK⟩, ?_⟩
    change k ∈ S
    rw [← hfv]
    exact hsub (⟨hf, interior_subset hv⟩ : (f, v) ∈ F ×ˢ W)
  have h𝒢K : @Cauchy K ((IsTopologicalAddGroup.leftUniformSpace G).comap Subtype.val)
      (Filter.comap Subtype.val 𝒢) :=
    h𝒢_cauchy.comap' le_rfl hne
  -- Step 3: Completeness of `K` yields a cluster point `x ∈ K` of `𝒢`, hence `ℱ ≤ 𝒢 ≤ 𝓝 x`.
  obtain ⟨x, hx⟩ := @CompleteSpace.complete K
    ((IsTopologicalAddGroup.leftUniformSpace G).comap Subtype.val) hK _ h𝒢K
  have hcluster : ClusterPt (x : G) 𝒢 := by
    have hmap_ne : (Filter.map (Subtype.val : K → G) (Filter.comap Subtype.val 𝒢)).NeBot :=
      hne.map _
    have hmap_le_𝒢 : Filter.map (Subtype.val : K → G) (Filter.comap Subtype.val 𝒢) ≤ 𝒢 :=
      Filter.map_comap_le
    have hx_nhds : Filter.comap (Subtype.val : K → G) 𝒢 ≤
        Filter.comap Subtype.val (𝓝 (x : G)) := by
      simpa only [nhds_induced] using hx
    have hmap_le_nhds : Filter.map (Subtype.val : K → G) (Filter.comap Subtype.val 𝒢) ≤
        𝓝 (x : G) :=
      (Filter.map_mono hx_nhds).trans Filter.map_comap_le
    exact hmap_ne.mono (le_inf hmap_le_nhds hmap_le_𝒢)
  exact ⟨x, x.property, hℱ_le_𝒢.trans (le_nhds_of_cauchy_adhp h𝒢_cauchy hcluster)⟩

end TopologicalAddGroup

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

namespace TopologicalAddGroup

/-- Positive `[Nontrivial]` witness: `(ℝ, +)` with the Euclidean topology is Weil-complete. -/
theorem isWeilComplete_real : IsWeilComplete ℝ :=
  IsWeilComplete.of_weaklyLocallyCompactSpace ℝ

/-- Positive `[Nontrivial]` witness: `(ℤ, +)` with the discrete topology is Weil-complete. -/
theorem isWeilComplete_int : IsWeilComplete ℤ :=
  IsWeilComplete.of_discreteTopology ℤ

/-- Negative `[Nontrivial]` witness: `(ℚ, +)` with the subspace topology from `ℝ` is not
Weil-complete. -/
theorem not_isWeilComplete_rat : ¬ IsWeilComplete ℚ := by
  rw [isWeilComplete_iff_isRaikovComplete]
  exact not_isRaikovComplete_rat

end TopologicalAddGroup

namespace TopologicalGroup

/-- Positive `[Nontrivial]` witness: the compact circle group `Circle` is Weil-complete. -/
theorem isWeilComplete_circle : IsWeilComplete Circle :=
  IsWeilComplete.of_compactSpace Circle

/-- Positive non-abelian non-SIN witness: `GL (Fin 2) ℝ` is Weil-complete. -/
theorem isWeilComplete_GL_fin_two_real :
    IsWeilComplete (Matrix.GeneralLinearGroup (Fin 2) ℝ) := by
  let _ : LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin 2) ℝ) :=
    locallyCompactSpace_GL_fin_two_real
  exact IsWeilComplete.of_weaklyLocallyCompactSpace _

end TopologicalGroup

end Witnesses

end
