module

public import PaperLib.Topology.Algebra.RoelckeUniformity
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.NumberTheory.Real.Irrational

/-!
# Precompact Topological Groups and Two-Sided Raïkov Completions

Every topological group `G` carries its bilateral (two-sided) uniformity
`IsTopologicalGroup.twoSidedUniformSpace G = leftUniformSpace G ⊓ rightUniformSpace G`
(from `PaperLib.Topology.Algebra.RoelckeUniformity`). Unlike the one-sided Weil uniformities,
the bilateral uniformity always admits a topological group structure on its separated uniform
completion, even when `G` is non-SIN and multiplication is not uniformly continuous: the product
of two bilateral Cauchy filters is again bilateral Cauchy (Raïkov's theorem).

## Main declarations

- `IsTopologicalGroup.isUniformInducing_twoSided_of_isInducing`,
  `IsTopologicalGroup.twoSidedUniformSpace_prod`, `IsTopologicalGroup.twoSidedUniformSpace_pi`,
  `IsTopologicalGroup.cauchy_mul_twoSided`: bilateral uniformity compatibility with inducing
  homomorphisms, products, and multiplication of bilateral Cauchy filters.
- `TopologicalGroup.IsPrecompact` (`TopologicalAddGroup.IsPrecompact`) and
  `TopologicalGroup.IsRaikovComplete` (`TopologicalAddGroup.IsRaikovComplete`): precompact and
  Raïkov-complete topological groups, total-boundedness equivalences, permanence, and Hausdorff
  compact-embedding characterization.
- `RaikovCompletion` (`AddRaikovCompletion`): the two-sided Raïkov completion of `G`, with
  `UniformSpace`, `CompleteSpace`, `T0Space`, `Group`, `CommGroup`, `IsTopologicalGroup`,
  `twoSidedUniformSpace_eq`, `IsRaikovComplete`, `coeHom`, `extend`, `map`,
  `ContinuousMulEquiv.raikovCompletion`, `equivOfDenseInducing`, `prodEquiv`, `piEquiv`,
  `compactSpace_iff_isPrecompact`, and `pow_eq_one_of_forall_pow_eq_one`.
- Concrete witnesses: `TopologicalAddGroup.isPrecompact_unitAddCircle`,
  `TopologicalGroup.isPrecompact_circle`, `TopologicalAddGroup.not_isPrecompact_real`,
  `TopologicalAddGroup.eq_bot_of_isPrecompact_addSubgroup_real`,
  `TopologicalGroup.eq_bot_of_isPrecompact_subgroup_multiplicative_real`, and
  `TopologicalAddGroup.not_isPrecompact_int`.
-/

@[expose] public section

noncomputable section

universe u

open Filter Set Topology
open scoped Pointwise Uniformity SetRel

/-! ### Bilateral Uniformity Compatibility and Cauchy Filter Multiplication -/

namespace IsTopologicalGroup

section UniformCompatibility

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- An inducing group homomorphism is uniform-inducing for `leftUniformSpace`. -/
@[to_additive]
theorem isUniformInducing_left_of_isInducing {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    {f : F} (hf : IsInducing f) :
    @IsUniformInducing G H (leftUniformSpace G) (leftUniformSpace H) f := by
  refine @IsUniformInducing.mk G H (leftUniformSpace G) (leftUniformSpace H) f ?_
  change comap (Prod.map f f) (comap (fun p : H × H ↦ p.1⁻¹ * p.2) (𝓝 1)) =
    comap (fun p : G × G ↦ p.1⁻¹ * p.2) (𝓝 1)
  have hc : (fun p : H × H ↦ p.1⁻¹ * p.2) ∘ Prod.map f f = f ∘ (fun p : G × G ↦ p.1⁻¹ * p.2) :=
    funext fun p ↦ by simp
  rw [comap_comap, hc, ← comap_comap, ← map_one f, ← hf.nhds_eq_comap]

/-- An inducing group homomorphism is uniform-inducing for `rightUniformSpace`. -/
@[to_additive]
theorem isUniformInducing_right_of_isInducing {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    {f : F} (hf : IsInducing f) :
    @IsUniformInducing G H (rightUniformSpace G) (rightUniformSpace H) f := by
  refine @IsUniformInducing.mk G H (rightUniformSpace G) (rightUniformSpace H) f ?_
  change comap (Prod.map f f) (comap (fun p : H × H ↦ p.2 * p.1⁻¹) (𝓝 1)) =
    comap (fun p : G × G ↦ p.2 * p.1⁻¹) (𝓝 1)
  have hc : (fun p : H × H ↦ p.2 * p.1⁻¹) ∘ Prod.map f f = f ∘ (fun p : G × G ↦ p.2 * p.1⁻¹) :=
    funext fun p ↦ by simp
  rw [comap_comap, hc, ← comap_comap, ← map_one f, ← hf.nhds_eq_comap]

/-- An inducing group homomorphism is uniform-inducing for `twoSidedUniformSpace`. -/
@[to_additive]
theorem isUniformInducing_twoSided_of_isInducing {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    {f : F} (hf : IsInducing f) :
    @IsUniformInducing G H (twoSidedUniformSpace G) (twoSidedUniformSpace H) f := by
  refine @IsUniformInducing.mk G H (twoSidedUniformSpace G) (twoSidedUniformSpace H) f ?_
  change comap (fun x : G × G ↦ (f x.1, f x.2)) (𝓤[leftUniformSpace H] ⊓ 𝓤[rightUniformSpace H]) =
    𝓤[leftUniformSpace G] ⊓ 𝓤[rightUniformSpace G]
  rw [comap_inf,
    @IsUniformInducing.comap_uniformity G H (leftUniformSpace G) (leftUniformSpace H) f
      (isUniformInducing_left_of_isInducing hf),
    @IsUniformInducing.comap_uniformity G H (rightUniformSpace G) (rightUniformSpace H) f
      (isUniformInducing_right_of_isInducing hf)]

/-- Every continuous group homomorphism is uniformly continuous for `leftUniformSpace`. -/
@[to_additive]
theorem uniformContinuous_left_of_continuous {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    {f : F} (hf : Continuous f) :
    @UniformContinuous G H (leftUniformSpace G) (leftUniformSpace H) f := by
  change Tendsto (Prod.map f f) (comap (fun p : G × G ↦ p.1⁻¹ * p.2) (𝓝 1))
    (comap (fun p : H × H ↦ p.1⁻¹ * p.2) (𝓝 1))
  have hc : (fun p : H × H ↦ p.1⁻¹ * p.2) ∘ Prod.map f f = f ∘ (fun p : G × G ↦ p.1⁻¹ * p.2) :=
    funext fun p ↦ by simp
  rw [tendsto_comap_iff, hc]
  exact (hf.continuousAt.tendsto.mono_right (by rw [map_one])).comp tendsto_comap

variable (G H)

/-- The left uniformity on `G × H` is the product of the left uniformities on `G` and `H`. -/
@[to_additive]
theorem leftUniformSpace_prod :
    leftUniformSpace (G × H) =
      @instUniformSpaceProd G H (leftUniformSpace G) (leftUniformSpace H) := by
  apply UniformSpace.ext
  change comap (fun p : (G × H) × (G × H) ↦ p.1⁻¹ * p.2) (𝓝 (1, 1)) =
    comap (Prod.map Prod.fst Prod.fst) (comap (fun p : G × G ↦ p.1⁻¹ * p.2) (𝓝 1)) ⊓
    comap (Prod.map Prod.snd Prod.snd) (comap (fun p : H × H ↦ p.1⁻¹ * p.2) (𝓝 1))
  rw [nhds_prod_eq, Filter.prod_eq_inf, comap_inf, comap_comap, comap_comap, comap_comap,
    comap_comap]; rfl

/-- The right uniformity on `G × H` is the product of the right uniformities on `G` and `H`. -/
@[to_additive]
theorem rightUniformSpace_prod :
    rightUniformSpace (G × H) =
      @instUniformSpaceProd G H (rightUniformSpace G) (rightUniformSpace H) := by
  apply UniformSpace.ext
  change comap (fun p : (G × H) × (G × H) ↦ p.2 * p.1⁻¹) (𝓝 (1, 1)) =
    comap (Prod.map Prod.fst Prod.fst) (comap (fun p : G × G ↦ p.2 * p.1⁻¹) (𝓝 1)) ⊓
    comap (Prod.map Prod.snd Prod.snd) (comap (fun p : H × H ↦ p.2 * p.1⁻¹) (𝓝 1))
  rw [nhds_prod_eq, Filter.prod_eq_inf, comap_inf, comap_comap, comap_comap, comap_comap,
    comap_comap]; rfl

/-- The bilateral uniformity on `G × H` is the product of the bilateral uniformities. -/
@[to_additive]
theorem twoSidedUniformSpace_prod :
    twoSidedUniformSpace (G × H) =
      @instUniformSpaceProd G H (twoSidedUniformSpace G) (twoSidedUniformSpace H) := by
  apply UniformSpace.ext
  change 𝓤[leftUniformSpace (G × H)] ⊓ 𝓤[rightUniformSpace (G × H)] =
    comap (Prod.map Prod.fst Prod.fst) (𝓤[leftUniformSpace G] ⊓ 𝓤[rightUniformSpace G]) ⊓
    comap (Prod.map Prod.snd Prod.snd) (𝓤[leftUniformSpace H] ⊓ 𝓤[rightUniformSpace H])
  rw [leftUniformSpace_prod, rightUniformSpace_prod, comap_inf, comap_inf]
  exact inf_inf_inf_comm _ _ _ _

end UniformCompatibility

/-- The left uniformity on `∀ i, G i` is the product of the left uniformities on `G i`. -/
@[to_additive]
theorem leftUniformSpace_pi {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] :
    leftUniformSpace (∀ i, G i) = @Pi.uniformSpace ι G (fun i ↦ leftUniformSpace (G i)) := by
  apply UniformSpace.ext
  let _ : ∀ i, UniformSpace (G i) := fun i ↦ leftUniformSpace (G i)
  rw [Pi.uniformity]
  change comap (fun p : (∀ i, G i) × (∀ i, G i) ↦ p.1⁻¹ * p.2) (𝓝 1) =
    ⨅ i, comap (fun a : (∀ i, G i) × (∀ i, G i) ↦ (a.1 i, a.2 i))
      (comap (fun p : G i × G i ↦ p.1⁻¹ * p.2) (𝓝 1))
  rw [nhds_pi, Filter.pi, comap_iInf]; congr 1; funext i; rw [comap_comap, comap_comap]; rfl

/-- The right uniformity on `∀ i, G i` is the product of the right uniformities on `G i`. -/
@[to_additive]
theorem rightUniformSpace_pi {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] :
    rightUniformSpace (∀ i, G i) = @Pi.uniformSpace ι G (fun i ↦ rightUniformSpace (G i)) := by
  apply UniformSpace.ext
  let _ : ∀ i, UniformSpace (G i) := fun i ↦ rightUniformSpace (G i)
  rw [Pi.uniformity]
  change comap (fun p : (∀ i, G i) × (∀ i, G i) ↦ p.2 * p.1⁻¹) (𝓝 1) =
    ⨅ i, comap (fun a : (∀ i, G i) × (∀ i, G i) ↦ (a.1 i, a.2 i))
      (comap (fun p : G i × G i ↦ p.2 * p.1⁻¹) (𝓝 1))
  rw [nhds_pi, Filter.pi, comap_iInf]; congr 1; funext i; rw [comap_comap, comap_comap]; rfl

/-- The bilateral uniformity on `∀ i, G i` is the product of the bilateral uniformities. -/
@[to_additive]
theorem twoSidedUniformSpace_pi {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] :
    twoSidedUniformSpace (∀ i, G i) =
      @Pi.uniformSpace ι G (fun i ↦ twoSidedUniformSpace (G i)) := by
  apply UniformSpace.ext
  let _ : ∀ i, UniformSpace (G i) := fun i ↦ twoSidedUniformSpace (G i)
  rw [Pi.uniformity]
  change 𝓤[leftUniformSpace (∀ i, G i)] ⊓ 𝓤[rightUniformSpace (∀ i, G i)] =
    ⨅ i, comap (fun a : (∀ i, G i) × (∀ i, G i) ↦ (a.1 i, a.2 i))
      (𝓤[leftUniformSpace (G i)] ⊓ 𝓤[rightUniformSpace (G i)])
  rw [leftUniformSpace_pi, rightUniformSpace_pi,
    @Pi.uniformity ι G (fun i ↦ leftUniformSpace (G i)),
    @Pi.uniformity ι G (fun i ↦ rightUniformSpace (G i))]
  simp_rw [comap_inf, iInf_inf_eq]

/-- **Raïkov's Cauchy-filter multiplication lemma**: the product filter of two bilateral Cauchy
filters on a topological group `G` is again bilateral Cauchy. -/
@[to_additive
  /-- **Raïkov's Cauchy-filter addition lemma**: the sum filter of two bilateral Cauchy filters on
  a topological additive group `G` is again bilateral Cauchy. -/]
theorem cauchy_mul_twoSided {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ℱ 𝒢 : Filter G} (hℱ : @Cauchy G (twoSidedUniformSpace G) ℱ)
    (h𝒢 : @Cauchy G (twoSidedUniformSpace G) 𝒢) :
    @Cauchy G (twoSidedUniformSpace G) (map (fun p : G × G ↦ p.1 * p.2) (ℱ ×ˢ 𝒢)) := by
  let _ : UniformSpace G := twoSidedUniformSpace G
  rw [(hasBasis_uniformity_twoSided G).cauchy_iff] at hℱ h𝒢 ⊢
  refine ⟨(Filter.prod_neBot.mpr ⟨hℱ.1, h𝒢.1⟩).map _, fun U hU ↦ ?_⟩
  rcases exists_nhds_one_split hU with ⟨V, hV, hVV⟩
  rcases exists_nhds_one_split hV with ⟨W, hW, hWW⟩
  have hWV : ∀ w ∈ W, w ∈ V := fun w hw ↦ by simpa using hWW _ hw _ (mem_of_mem_nhds hW)
  have hW_symm : W ∩ W⁻¹ ∈ 𝓝 (1 : G) := inter_mem hW (inv_mem_nhds_one G hW)
  rcases h𝒢.2 (W ∩ W⁻¹) hW_symm with ⟨B₁, hB₁, hB₁W⟩
  rcases h𝒢.1.nonempty_of_mem hB₁ with ⟨b₀, hb₀⟩
  have hW₁ : (fun x : G ↦ b₀⁻¹ * x * b₀) ⁻¹' W ∈ 𝓝 (1 : G) :=
    (show ContinuousAt (fun x : G ↦ b₀⁻¹ * x * b₀) 1 by fun_prop).preimage_mem_nhds
      (by simpa using hW)
  rcases hℱ.2 _ hW₁ with ⟨A₁, hA₁, hA₁W⟩
  rcases hℱ.2 (W ∩ W⁻¹) hW_symm with ⟨A₂, hA₂, hA₂W⟩
  rcases hℱ.1.nonempty_of_mem hA₂ with ⟨a₀, ha₀⟩
  have hW₂ : (fun y : G ↦ a₀ * y * a₀⁻¹) ⁻¹' W ∈ 𝓝 (1 : G) :=
    (show ContinuousAt (fun y : G ↦ a₀ * y * a₀⁻¹) 1 by fun_prop).preimage_mem_nhds
      (by simpa using hW)
  rcases h𝒢.2 _ hW₂ with ⟨B₂, hB₂, hB₂W⟩
  refine ⟨(fun p : G × G ↦ p.1 * p.2) '' ((A₁ ∩ A₂) ×ˢ (B₁ ∩ B₂)),
    image_mem_map (prod_mem_prod (inter_mem hA₁ hA₂) (inter_mem hB₁ hB₂)), ?_⟩
  rintro _ ⟨⟨x₁, y₁⟩, ⟨⟨hx₁₁, hx₁₂⟩, ⟨hy₁₁, hy₁₂⟩⟩, rfl⟩
    _ ⟨⟨x₂, y₂⟩, ⟨⟨hx₂₁, hx₂₂⟩, ⟨hy₂₁, hy₂₂⟩⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · have heq : (x₁ * y₁)⁻¹ * (x₂ * y₂) =
        ((y₁⁻¹ * b₀) * (b₀⁻¹ * (x₁⁻¹ * x₂) * b₀)) * (b₀⁻¹ * y₂) := by
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    rw [heq]
    exact hVV _ (hWW _ (hB₁W y₁ hy₁₁ b₀ hb₀).1.1 _ (hA₁W x₁ hx₁₁ x₂ hx₂₁).1) _
      (hWV _ (hB₁W b₀ hb₀ y₂ hy₂₁).1.1)
  · have heq : (x₂ * y₂) * (x₁ * y₁)⁻¹ =
        ((x₂ * a₀⁻¹) * (a₀ * (y₂ * y₁⁻¹) * a₀⁻¹)) * (a₀ * x₁⁻¹) := by
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [heq]
    exact hVV _ (hWW _ (hA₂W a₀ ha₀ x₂ hx₂₂).2.1 _ (hB₂W y₁ hy₁₂ y₂ hy₂₂).2) _
      (hWV _ (hA₂W x₁ hx₁₂ a₀ ha₀).2.1)

end IsTopologicalGroup

/-! ### Precompact and Raïkov-Complete Topological Groups -/

/-- A topological additive group `G` is **precompact** if every neighborhood of `0` covers `G` by
finitely many translates. -/
@[mk_iff]
class TopologicalAddGroup.IsPrecompact (G : Type*) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : Prop where
  /-- Every zero neighborhood covers `G` by finitely many translates. -/
  exists_finset_cover : ∀ U ∈ 𝓝 (0 : G), ∃ F : Finset G, (⋃ g ∈ F, g +ᵥ U) = Set.univ

/-- A topological group `G` is **precompact** if every neighborhood of `1` covers `G` by finitely
many left translates. -/
@[to_additive TopologicalAddGroup.IsPrecompact, mk_iff]
class TopologicalGroup.IsPrecompact (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop where
  /-- Every identity neighborhood covers `G` by finitely many left translates. -/
  exists_finset_cover : ∀ U ∈ 𝓝 (1 : G), ∃ F : Finset G, (⋃ g ∈ F, g • U) = Set.univ

attribute [to_additive existing TopologicalAddGroup.isPrecompact_iff]
  TopologicalGroup.isPrecompact_iff

/-- A topological additive group `G` is **Raïkov-complete** if it is complete in its bilateral
uniformity `IsTopologicalAddGroup.twoSidedUniformSpace G`. -/
@[mk_iff]
class TopologicalAddGroup.IsRaikovComplete (G : Type*) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : Prop where
  /-- Completeness with respect to the bilateral uniformity. -/
  completeSpace_twoSided : @CompleteSpace G (IsTopologicalAddGroup.twoSidedUniformSpace G)

/-- A topological group `G` is **Raïkov-complete** if it is complete in its bilateral uniformity
`IsTopologicalGroup.twoSidedUniformSpace G`. -/
@[to_additive TopologicalAddGroup.IsRaikovComplete, mk_iff]
class TopologicalGroup.IsRaikovComplete (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop where
  /-- Completeness with respect to the bilateral uniformity. -/
  completeSpace_twoSided : @CompleteSpace G (IsTopologicalGroup.twoSidedUniformSpace G)

attribute [to_additive existing TopologicalAddGroup.isRaikovComplete_iff]
  TopologicalGroup.isRaikovComplete_iff

namespace TopologicalGroup

section PrecompactEquivalences

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `G` is precompact iff `Set.univ` is totally bounded in `leftUniformSpace G`. -/
@[to_additive TopologicalAddGroup.isPrecompact_iff_totallyBounded_left]
theorem isPrecompact_iff_totallyBounded_left :
    IsPrecompact G ↔ @TotallyBounded G (IsTopologicalGroup.leftUniformSpace G) Set.univ := by
  rw [isPrecompact_iff]
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  have hbas : (𝓤 G).HasBasis (fun U : Set G ↦ U ∈ 𝓝 1)
      (fun U ↦ { p : G × G | p.1⁻¹ * p.2 ∈ U }) :=
    (𝓝 (1 : G)).basis_sets.comap (fun p : G × G ↦ p.1⁻¹ * p.2)
  rw [hbas.totallyBounded_iff]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · rcases h U⁻¹ (inv_mem_nhds_one G hU) with ⟨F, hF⟩
    refine ⟨(F : Set G), F.finite_toSet, fun y _ ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hF.symm ▸ Set.mem_univ y) with ⟨g, hg, hy⟩
    rcases Set.mem_smul_set.mp hy with ⟨u, hu, rfl⟩
    refine Set.mem_biUnion hg ?_
    change (g * u)⁻¹ * g ∈ U; simpa [mul_assoc] using Set.mem_inv.mp hu
  · rcases h U⁻¹ (inv_mem_nhds_one G hU) with ⟨t, ht, hcov⟩
    refine ⟨ht.toFinset, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hcov (Set.mem_univ y)) with ⟨g, hg, hy⟩
    have hgy : y⁻¹ * g ∈ U⁻¹ := hy
    exact Set.mem_biUnion (ht.mem_toFinset.mpr hg) (Set.mem_smul_set.mpr
      ⟨g⁻¹ * y, by simpa [mul_inv_rev] using Set.mem_inv.mp hgy, mul_inv_cancel_left g y⟩)

/-- `G` is precompact iff `Set.univ` is totally bounded in `rightUniformSpace G`. -/
@[to_additive TopologicalAddGroup.isPrecompact_iff_totallyBounded_right]
theorem isPrecompact_iff_totallyBounded_right :
    IsPrecompact G ↔ @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ := by
  rw [isPrecompact_iff_totallyBounded_left]
  let e := UniformEquiv.inv G
  have hinv : @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ ↔
      @TotallyBounded G (IsTopologicalGroup.leftUniformSpace G) (e '' Set.univ) :=
    (@totallyBounded_image_iff G G (IsTopologicalGroup.rightUniformSpace G)
      (IsTopologicalGroup.leftUniformSpace G) e Set.univ
      (@UniformEquiv.isUniformInducing G G (IsTopologicalGroup.rightUniformSpace G)
        (IsTopologicalGroup.leftUniformSpace G) e)).symm
  have himg : e '' Set.univ = Set.univ := by
    rw [Set.image_univ]
    exact (@UniformEquiv.surjective G G (IsTopologicalGroup.rightUniformSpace G)
      (IsTopologicalGroup.leftUniformSpace G) e).range_eq
  rw [hinv, himg]

/-- `G` is precompact iff `Set.univ` is totally bounded in `twoSidedUniformSpace G`. -/
@[to_additive TopologicalAddGroup.isPrecompact_iff_totallyBounded_twoSided]
theorem isPrecompact_iff_totallyBounded_twoSided :
    IsPrecompact G ↔ @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) Set.univ := by
  have hiff : @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) Set.univ ↔
      @TotallyBounded G (IsTopologicalGroup.leftUniformSpace G) Set.univ ∧
      @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) Set.univ := by
    simp_rw [@totallyBounded_iff_ultrafilter G]
    refine ⟨fun h ↦ ⟨fun f hf ↦ ⟨(h f hf).1, (h f hf).2.trans
        (IsTopologicalGroup.twoSidedUniformSpace_le_leftUniformSpace G)⟩,
      fun f hf ↦ ⟨(h f hf).1, (h f hf).2.trans
        (IsTopologicalGroup.twoSidedUniformSpace_le_rightUniformSpace G)⟩⟩,
      fun ⟨hL, hR⟩ f hf ↦ ⟨(hL f hf).1, ?_⟩⟩
    rw [IsTopologicalGroup.twoSidedUniformSpace_eq_inf]
    exact le_inf (hL f hf).2 (hR f hf).2
  rw [hiff, ← isPrecompact_iff_totallyBounded_left, ← isPrecompact_iff_totallyBounded_right,
    and_self]

/-- Every precompact topological group is Roelcke precompact. -/
@[to_additive]
theorem IsPrecompact.isRoelckePrecompact (h : IsPrecompact G) : IsRoelckePrecompact G :=
  IsRoelckePrecompact.of_totallyBounded_left ((isPrecompact_iff_totallyBounded_left G).mp h)

/-- Every compact topological group is precompact. -/
@[to_additive]
instance (priority := 100) IsPrecompact.of_compactSpace [CompactSpace G] : IsPrecompact G := by
  rw [isPrecompact_iff_totallyBounded_left]
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  exact isCompact_univ.totallyBounded

/-- Every finite topological group is precompact. -/
@[to_additive]
instance (priority := 100) IsPrecompact.of_finite [Finite G] : IsPrecompact G := by
  rw [isPrecompact_iff_totallyBounded_left]
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  exact Set.finite_univ.totallyBounded

end PrecompactEquivalences

section PrecompactPermanence

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Precompactness pulls back along an inducing group homomorphism. -/
@[to_additive]
theorem IsPrecompact.of_isInducing {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) (hf : IsInducing f) (hH : IsPrecompact H) : IsPrecompact G := by
  rw [isPrecompact_iff_totallyBounded_left] at hH ⊢
  let _ : UniformSpace H := IsTopologicalGroup.leftUniformSpace H
  exact (@totallyBounded_image_iff G H (IsTopologicalGroup.leftUniformSpace G)
    (IsTopologicalGroup.leftUniformSpace H) f Set.univ
    (IsTopologicalGroup.isUniformInducing_left_of_isInducing hf)).mp (hH.subset (subset_univ _))

/-- Every subgroup of a precompact topological group is precompact. -/
@[to_additive]
theorem IsPrecompact.subgroup (hG : IsPrecompact G) (S : Subgroup G) : IsPrecompact S :=
  IsPrecompact.of_isInducing S.subtype IsInducing.subtypeVal hG

/-- Instance version of `IsPrecompact.subgroup`. -/
@[to_additive TopologicalAddGroup.instIsPrecompactAddSubgroup]
instance instIsPrecompactSubgroup [IsPrecompact G] (S : Subgroup G) : IsPrecompact S :=
  ‹IsPrecompact G›.subgroup S

/-- Continuous surjective group homomorphisms preserve precompactness. -/
@[to_additive]
theorem IsPrecompact.of_surjective {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (hG : IsPrecompact G) {f : F} (hf : Continuous f) (hsurj : Function.Surjective f) :
    IsPrecompact H := by
  rw [isPrecompact_iff_totallyBounded_left] at hG ⊢
  have himg := @TotallyBounded.image G H (IsTopologicalGroup.leftUniformSpace G)
    (IsTopologicalGroup.leftUniformSpace H) f Set.univ hG
    (IsTopologicalGroup.uniformContinuous_left_of_continuous hf)
  rwa [Set.image_univ, hsurj.range_eq] at himg

/-- The range of a continuous homomorphism from a precompact group is precompact. -/
@[to_additive]
theorem IsPrecompact.range (hG : IsPrecompact G) (f : G →* H) (hf : Continuous f) :
    IsPrecompact f.range :=
  hG.of_surjective (f := f.rangeRestrict) (hf.subtype_mk _) f.rangeRestrict_surjective

/-- Quotients of precompact topological groups by normal subgroups are precompact. -/
@[to_additive]
theorem IsPrecompact.quotient (hG : IsPrecompact G) (N : Subgroup G) [N.Normal] :
    IsPrecompact (G ⧸ N) :=
  hG.of_surjective (f := QuotientGroup.mk' N) QuotientGroup.continuous_mk
    QuotientGroup.mk_surjective

/-- Instance version of `IsPrecompact.quotient`. -/
@[to_additive TopologicalAddGroup.instIsPrecompactQuotient]
instance instIsPrecompactQuotient [IsPrecompact G] (N : Subgroup G) [N.Normal] :
    IsPrecompact (G ⧸ N) :=
  ‹IsPrecompact G›.quotient N

/-- Binary product of precompact topological groups is precompact. -/
@[to_additive]
theorem IsPrecompact.prod (hG : IsPrecompact G) (hH : IsPrecompact H) : IsPrecompact (G × H) := by
  rw [isPrecompact_iff_totallyBounded_left, IsTopologicalGroup.leftUniformSpace_prod]
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  let _ : UniformSpace H := IsTopologicalGroup.leftUniformSpace H
  rw [totallyBounded_iff_ultrafilter]; intro f _
  refine ⟨f.neBot, ?_⟩
  rw [uniformity_prod, le_inf_iff]
  have h1 := ((totallyBounded_iff_ultrafilter.mp
    ((isPrecompact_iff_totallyBounded_left G).mp hG)) (f.map Prod.fst) (by simp)).2
  have h2 := ((totallyBounded_iff_ultrafilter.mp
    ((isPrecompact_iff_totallyBounded_left H).mp hH)) (f.map Prod.snd) (by simp)).2
  simp only [Ultrafilter.coe_map] at h1 h2
  rw [← map_le_iff_le_comap, ← map_le_iff_le_comap]
  exact ⟨Filter.prod_map_map_eq.symm.trans_le h1, Filter.prod_map_map_eq.symm.trans_le h2⟩

/-- Instance version of `IsPrecompact.prod`. -/
@[to_additive TopologicalAddGroup.instIsPrecompactProd]
instance instIsPrecompactProd [IsPrecompact G] [IsPrecompact H] : IsPrecompact (G × H) :=
  ‹IsPrecompact G›.prod ‹IsPrecompact H›

/-- Arbitrary product of precompact topological groups is precompact. -/
@[to_additive]
theorem IsPrecompact.pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (hG : ∀ i, IsPrecompact (G i)) : IsPrecompact (∀ i, G i) := by
  rw [isPrecompact_iff_totallyBounded_left, IsTopologicalGroup.leftUniformSpace_pi]
  let _ : ∀ i, UniformSpace (G i) := fun i ↦ IsTopologicalGroup.leftUniformSpace (G i)
  rw [totallyBounded_iff_ultrafilter]; intro f _
  refine ⟨f.neBot, ?_⟩
  rw [Pi.uniformity, le_iInf_iff]; intro i
  have hi := ((totallyBounded_iff_ultrafilter.mp
    ((isPrecompact_iff_totallyBounded_left (G i)).mp (hG i))) (f.map (Function.eval i))
    (by simp)).2
  simp only [Ultrafilter.coe_map] at hi
  rw [← map_le_iff_le_comap]
  exact Filter.prod_map_map_eq.symm.trans_le hi

/-- Instance version of `IsPrecompact.pi`. -/
@[to_additive TopologicalAddGroup.instIsPrecompactPi]
instance instIsPrecompactPi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, IsPrecompact (G i)] :
    IsPrecompact (∀ i, G i) :=
  IsPrecompact.pi fun _ ↦ inferInstance

end PrecompactPermanence

section RaikovCompletePermanence

/-- Every compact topological group is Raïkov-complete. -/
@[to_additive]
instance (priority := 100) IsRaikovComplete.of_compactSpace (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] : IsRaikovComplete G :=
  ⟨by let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G; exact inferInstance⟩

/-- Binary product of Raïkov-complete topological groups is Raïkov-complete. -/
@[to_additive TopologicalAddGroup.instIsRaikovCompleteProd]
instance instIsRaikovCompleteProd {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [IsRaikovComplete G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [IsRaikovComplete H] : IsRaikovComplete (G × H) :=
  ⟨by
    rw [IsTopologicalGroup.twoSidedUniformSpace_prod]
    let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
    let _ : UniformSpace H := IsTopologicalGroup.twoSidedUniformSpace H
    have _ : CompleteSpace G := IsRaikovComplete.completeSpace_twoSided
    have _ : CompleteSpace H := IsRaikovComplete.completeSpace_twoSided
    exact inferInstance⟩

/-- Arbitrary product of Raïkov-complete topological groups is Raïkov-complete. -/
@[to_additive TopologicalAddGroup.instIsRaikovCompletePi]
instance instIsRaikovCompletePi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, IsRaikovComplete (G i)] : IsRaikovComplete (∀ i, G i) :=
  ⟨by
    rw [IsTopologicalGroup.twoSidedUniformSpace_pi]
    let _ : ∀ i, UniformSpace (G i) := fun i ↦ IsTopologicalGroup.twoSidedUniformSpace (G i)
    have _ : ∀ i, CompleteSpace (G i) := fun i ↦ IsRaikovComplete.completeSpace_twoSided
    exact inferInstance⟩

end RaikovCompletePermanence

end TopologicalGroup

namespace ContinuousMulEquiv

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Invariance of `TopologicalGroup.IsPrecompact` across a topological group isomorphism. -/
@[to_additive]
theorem isPrecompact_iff (e : G ≃ₜ* H) :
    TopologicalGroup.IsPrecompact G ↔ TopologicalGroup.IsPrecompact H :=
  ⟨fun h ↦ h.of_surjective (f := e) e.continuous_toFun e.surjective,
   fun h ↦ h.of_surjective (f := e.symm) e.continuous_invFun e.symm.surjective⟩

/-- Invariance of `TopologicalGroup.IsRaikovComplete` across a topological group isomorphism. -/
@[to_additive]
theorem isRaikovComplete_iff (e : G ≃ₜ* H) :
    TopologicalGroup.IsRaikovComplete G ↔ TopologicalGroup.IsRaikovComplete H := by
  rw [TopologicalGroup.isRaikovComplete_iff, TopologicalGroup.isRaikovComplete_iff]
  exact @UniformEquiv.completeSpace_iff G H (IsTopologicalGroup.twoSidedUniformSpace G)
    (IsTopologicalGroup.twoSidedUniformSpace H) e.twoSidedUniformEquiv

end ContinuousMulEquiv

/-! ### Two-Sided Raïkov Completion -/

/-- The **two-sided Raïkov completion** of a topological group `G`, constructed as the separated
uniform completion of `(G, IsTopologicalGroup.twoSidedUniformSpace G)`. -/
@[to_additive AddRaikovCompletion
  /-- The **two-sided Raïkov completion** of a topological additive group `G`, constructed as the
  separated uniform completion of `(G, IsTopologicalAddGroup.twoSidedUniformSpace G)`. -/]
def RaikovCompletion (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Type _ :=
  @UniformSpace.Completion G (IsTopologicalGroup.twoSidedUniformSpace G)

namespace RaikovCompletion

section CoreInstances

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The canonical uniform structure on `RaikovCompletion G`. -/
@[to_additive]
instance instUniformSpace : UniformSpace (RaikovCompletion G) :=
  @UniformSpace.Completion.uniformSpace G (IsTopologicalGroup.twoSidedUniformSpace G)

/-- `RaikovCompletion G` is complete in its canonical uniform structure. -/
@[to_additive]
instance instCompleteSpace : CompleteSpace (RaikovCompletion G) :=
  @UniformSpace.Completion.completeSpace G (IsTopologicalGroup.twoSidedUniformSpace G)

/-- `RaikovCompletion G` is a `T0Space` (hence Hausdorff, since it is a `UniformSpace`). -/
@[to_additive]
instance instT0Space : T0Space (RaikovCompletion G) :=
  @UniformSpace.Completion.t0Space G (IsTopologicalGroup.twoSidedUniformSpace G)

/-- Continuity of the extended binary multiplication on `RaikovCompletion G`. -/
@[to_additive]
theorem continuous_mulFun :
    Continuous (((@UniformSpace.Completion.isDenseInducing_coe G
      (IsTopologicalGroup.twoSidedUniformSpace G)).prodMap
      (@UniformSpace.Completion.isDenseInducing_coe G
        (IsTopologicalGroup.twoSidedUniformSpace G))).extend
      (fun p : G × G ↦ @UniformSpace.Completion.coe' G
        (IsTopologicalGroup.twoSidedUniformSpace G) (p.1 * p.2))) := by
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  refine (UniformSpace.Completion.isDenseInducing_coe.prodMap
    UniformSpace.Completion.isDenseInducing_coe).continuous_extend fun ⟨x, y⟩ ↦ ?_
  have hFx : Cauchy (comap ((↑) : G → UniformSpace.Completion G) (𝓝 x)) :=
    have : (comap ((↑) : G → UniformSpace.Completion G) (𝓝 x)).NeBot :=
      UniformSpace.Completion.isDenseInducing_coe.comap_nhds_neBot x
    cauchy_nhds.comap' (le_of_eq (UniformSpace.Completion.isUniformInducing_coe G).comap_uniformity)
      inferInstance
  have hFy : Cauchy (comap ((↑) : G → UniformSpace.Completion G) (𝓝 y)) :=
    have : (comap ((↑) : G → UniformSpace.Completion G) (𝓝 y)).NeBot :=
      UniformSpace.Completion.isDenseInducing_coe.comap_nhds_neBot y
    cauchy_nhds.comap' (le_of_eq (UniformSpace.Completion.isUniformInducing_coe G).comap_uniformity)
      inferInstance
  have hprod : comap (Prod.map ((↑) : G → UniformSpace.Completion G) (↑)) (𝓝 (x, y)) =
      comap ((↑) : G → UniformSpace.Completion G) (𝓝 x) ×ˢ
        comap ((↑) : G → UniformSpace.Completion G) (𝓝 y) := by
    rw [nhds_prod_eq, Filter.prod_comap_comap_eq]; rfl
  have hpush : Cauchy (map (fun p : G × G ↦ ((p.1 * p.2 : G) : UniformSpace.Completion G))
      (comap (Prod.map ((↑) : G → UniformSpace.Completion G) (↑)) (𝓝 (x, y)))) := by
    rw [hprod, show (fun p : G × G ↦ ((p.1 * p.2 : G) : UniformSpace.Completion G)) =
      ((↑) : G → UniformSpace.Completion G) ∘ (fun p : G × G ↦ p.1 * p.2) from rfl,
      ← Filter.map_map]
    exact (IsTopologicalGroup.cauchy_mul_twoSided hFx hFy).map
      (UniformSpace.Completion.uniformContinuous_coe G)
  exact CompleteSpace.complete hpush

/-- The canonical group structure on `RaikovCompletion G`. -/
@[to_additive]
instance instGroup : Group (RaikovCompletion G) :=
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  let mulU : UniformSpace.Completion G × UniformSpace.Completion G → UniformSpace.Completion G :=
    (UniformSpace.Completion.isDenseInducing_coe.prodMap
      UniformSpace.Completion.isDenseInducing_coe).extend
      (fun p : G × G ↦ ((p.1 * p.2 : G) : UniformSpace.Completion G))
  let invU : UniformSpace.Completion G → UniformSpace.Completion G :=
    UniformSpace.Completion.map Inv.inv
  have hmulC : Continuous mulU := continuous_mulFun
  have hinvC : Continuous invU := UniformSpace.Completion.continuous_map
  have hmulCoe : ∀ a b : G, mulU ((a : UniformSpace.Completion G), b) = ↑(a * b) := fun a b ↦
    (UniformSpace.Completion.isDenseInducing_coe.prodMap
      UniformSpace.Completion.isDenseInducing_coe).extend_eq
      ((UniformSpace.Completion.continuous_coe G).comp continuous_mul) (a, b)
  have hinvCoe : ∀ a : G, invU (a : UniformSpace.Completion G) = ↑a⁻¹ := fun a ↦
    UniformSpace.Completion.map_coe (IsTopologicalGroup.uniformContinuous_inv_twoSided G) a
  { mul := fun x y ↦ mulU (x, y)
    one := ((1 : G) : UniformSpace.Completion G)
    inv := invU
    mul_assoc := fun x y z ↦ UniformSpace.Completion.induction_on₃ x y z
      (isClosed_eq
        (hmulC.comp ((hmulC.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)))
        (hmulC.comp (continuous_fst.prodMk (hmulC.comp continuous_snd))))
      fun a b c ↦ by
        change mulU (mulU (↑a, ↑b), ↑c) = mulU (↑a, mulU (↑b, ↑c))
        rw [hmulCoe, hmulCoe, hmulCoe, hmulCoe, mul_assoc]
    one_mul := fun x ↦ UniformSpace.Completion.induction_on x
      (isClosed_eq (hmulC.comp (continuous_const.prodMk continuous_id)) continuous_id)
      fun a ↦ by change mulU (↑(1 : G), ↑a) = ↑a; rw [hmulCoe, one_mul]
    mul_one := fun x ↦ UniformSpace.Completion.induction_on x
      (isClosed_eq (hmulC.comp (continuous_id.prodMk continuous_const)) continuous_id)
      fun a ↦ by change mulU (↑a, ↑(1 : G)) = ↑a; rw [hmulCoe, mul_one]
    inv_mul_cancel := fun x ↦ UniformSpace.Completion.induction_on x
      (isClosed_eq (hmulC.comp (hinvC.prodMk continuous_id)) continuous_const)
      fun a ↦ by change mulU (invU ↑a, ↑a) = ↑(1 : G); rw [hinvCoe, hmulCoe, inv_mul_cancel] }

/-- `RaikovCompletion G` is a topological group. -/
@[to_additive]
instance instIsTopologicalGroup : IsTopologicalGroup (RaikovCompletion G) where
  continuous_mul := continuous_mulFun
  continuous_inv := @UniformSpace.Completion.continuous_map G
    (IsTopologicalGroup.twoSidedUniformSpace G) G (IsTopologicalGroup.twoSidedUniformSpace G)
    Inv.inv

end CoreInstances

section CanonicalMap

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The canonical continuous homomorphism `G →ₜ* RaikovCompletion G`. -/
@[to_additive /-- The canonical continuous homomorphism `G →ₜ+ AddRaikovCompletion G`. -/]
def coeHom : G →ₜ* RaikovCompletion G where
  toFun := @UniformSpace.Completion.coe' G (IsTopologicalGroup.twoSidedUniformSpace G)
  map_one' := rfl
  map_mul' a b := by
    let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
    exact ((UniformSpace.Completion.isDenseInducing_coe.prodMap
      UniformSpace.Completion.isDenseInducing_coe).extend_eq
      ((UniformSpace.Completion.continuous_coe G).comp continuous_mul) (a, b)).symm
  continuous_toFun :=
    @UniformSpace.Completion.continuous_coe G (IsTopologicalGroup.twoSidedUniformSpace G)

/-- The canonical map `coeHom G` has dense range. -/
@[to_additive]
theorem denseRange_coeHom : DenseRange (coeHom G) :=
  @UniformSpace.Completion.denseRange_coe G (IsTopologicalGroup.twoSidedUniformSpace G)

/-- The canonical map `coeHom G` is uniform-inducing from `(G, twoSidedUniformSpace G)`. -/
@[to_additive]
theorem isUniformInducing_coeHom :
    @IsUniformInducing G (RaikovCompletion G) (IsTopologicalGroup.twoSidedUniformSpace G) _
      (coeHom G) :=
  @UniformSpace.Completion.isUniformInducing_coe G (IsTopologicalGroup.twoSidedUniformSpace G)

/-- The canonical map `coeHom G` is dense-inducing. -/
@[to_additive]
theorem isDenseInducing_coeHom : IsDenseInducing (coeHom G) :=
  @UniformSpace.Completion.isDenseInducing_coe G (IsTopologicalGroup.twoSidedUniformSpace G)

/-- For a `T0Space` (in particular Hausdorff) group `G`, `coeHom G` is a uniform embedding. -/
@[to_additive]
theorem isUniformEmbedding_coeHom [T0Space G] :
    @IsUniformEmbedding G (RaikovCompletion G) (IsTopologicalGroup.twoSidedUniformSpace G) _
      (coeHom G) :=
  @UniformSpace.Completion.isUniformEmbedding_coe G (IsTopologicalGroup.twoSidedUniformSpace G) _

/-- For a `T0Space` (in particular Hausdorff) group `G`, `coeHom G` is injective. -/
@[to_additive]
theorem coeHom_injective [T0Space G] : Function.Injective (coeHom G) :=
  @IsUniformEmbedding.injective G (RaikovCompletion G) (IsTopologicalGroup.twoSidedUniformSpace G)
    _ (coeHom G) (isUniformEmbedding_coeHom G)

/-- For a `T0Space` (in particular Hausdorff) group `G`, `coeHom G` is a topological embedding. -/
@[to_additive]
theorem isEmbedding_coeHom [T0Space G] : IsEmbedding (coeHom G) :=
  @IsUniformEmbedding.isEmbedding G (RaikovCompletion G) (IsTopologicalGroup.twoSidedUniformSpace G)
    _ (coeHom G) (isUniformEmbedding_coeHom G)

/-- **Raïkov's uniformity identification theorem**: the bilateral uniformity of `RaikovCompletion G`
coincides with its canonical completion uniformity. -/
@[to_additive]
theorem twoSidedUniformSpace_eq :
    IsTopologicalGroup.twoSidedUniformSpace (RaikovCompletion G) =
      (inferInstance : UniformSpace (RaikovCompletion G)) := by
  have hcomap : comap (Prod.map (coeHom G) (coeHom G)) (𝓤 (RaikovCompletion G)) =
      𝓤[IsTopologicalGroup.twoSidedUniformSpace G] :=
    @IsUniformInducing.comap_uniformity G (RaikovCompletion G)
      (IsTopologicalGroup.twoSidedUniformSpace G) _ (coeHom G) (isUniformInducing_coeHom G)
  have hdense : DenseRange (Prod.map (coeHom G) (coeHom G)) :=
    (denseRange_coeHom G).prodMap (denseRange_coeHom G)
  apply UniformSpace.ext; apply le_antisymm
  · intro S hS
    rcases comp_mem_uniformity_sets hS with ⟨S₂, hS₂, hcomp₂⟩
    rcases comp_mem_uniformity_sets hS₂ with ⟨S₁', hS₁', hcomp₁⟩
    let S₁ : Set (RaikovCompletion G × RaikovCompletion G) := S₁' ∩ Prod.swap ⁻¹' S₁'
    have hS₁ : S₁ ∈ 𝓤 (RaikovCompletion G) := inter_mem hS₁' (symm_le_uniformity hS₁')
    have hpre : (Prod.map (coeHom G) (coeHom G)) ⁻¹' S₁ ∈
        𝓤[IsTopologicalGroup.twoSidedUniformSpace G] := by
      rw [← hcomap]; exact preimage_mem_comap hS₁
    rcases (IsTopologicalGroup.mem_uniformity_twoSided_iff G).mp hpre with ⟨U, hU, hUsub⟩
    have hU_comap : U ∈ comap (coeHom G) (𝓝 (1 : RaikovCompletion G)) := by
      rw [← map_one (coeHom G), ← (isDenseInducing_coeHom G).isInducing.nhds_eq_comap]; exact hU
    rcases mem_comap.mp hU_comap with ⟨V₀, hV₀, hV₀U⟩
    let V : Set (RaikovCompletion G) := interior V₀
    have hVU : coeHom G ⁻¹' V ⊆ U := (preimage_mono interior_subset).trans hV₀U
    refine (IsTopologicalGroup.mem_uniformity_twoSided_iff (RaikovCompletion G)).mpr
      ⟨V, interior_mem_nhds.mpr hV₀, fun ⟨x, y⟩ ⟨hL, hR⟩ ↦ ?_⟩
    have hW : { p : RaikovCompletion G × RaikovCompletion G |
        p.1⁻¹ * p.2 ∈ V ∧ p.2 * p.1⁻¹ ∈ V } ∈ 𝓝 (x, y) :=
      ((isOpen_interior.preimage (continuous_fst.inv.mul continuous_snd)).inter
        (isOpen_interior.preimage (continuous_snd.mul continuous_fst.inv))).mem_nhds ⟨hL, hR⟩
    have hAB : ({ x' | (x, x') ∈ S₁ } ×ˢ { y' | (y, y') ∈ S₁ }) ∈ 𝓝 (x, y) := by
      rw [nhds_prod_eq]; exact prod_mem_prod (mem_nhds_left x hS₁) (mem_nhds_left y hS₁)
    rcases mem_closure_iff_nhds.mp (hdense (x, y)) _ (inter_mem hAB hW) with
      ⟨_, ⟨⟨hx', hy'⟩, ⟨hL', hR'⟩⟩, ⟨a, b⟩, rfl⟩
    have habL : a⁻¹ * b ∈ U := hVU <| by
      change coeHom G (a⁻¹ * b) ∈ V; rw [map_mul, map_inv]; exact hL'
    have habR : b * a⁻¹ ∈ U := hVU <| by
      change coeHom G (b * a⁻¹) ∈ V; rw [map_mul, map_inv]; exact hR'
    have hab : (coeHom G a, coeHom G b) ∈ S₁ :=
      hUsub (show (a, b) ∈ { p : G × G | p.1⁻¹ * p.2 ∈ U ∧ p.2 * p.1⁻¹ ∈ U } from ⟨habL, habR⟩)
    have hby : (coeHom G b, y) ∈ S₂ :=
      hcomp₁ ⟨coeHom G b, refl_mem_uniformity hS₁', hy'.2⟩
    exact hcomp₂ ⟨coeHom G b, hcomp₁ ⟨coeHom G a, hx'.1, hab.1⟩, hby⟩
  · intro S hS
    rcases (IsTopologicalGroup.mem_uniformity_twoSided_iff (RaikovCompletion G)).mp hS with
      ⟨V, hV, hVsub⟩
    rcases exists_mem_nhds_isClosed_subset hV with ⟨W, hW_nhds, hW_closed, hWV⟩
    let U : Set G := coeHom G ⁻¹' W
    have hU : U ∈ 𝓝 (1 : G) :=
      (map_continuous (coeHom G)).continuousAt.preimage_mem_nhds (by rwa [map_one])
    have hD : { p : G × G | p.1⁻¹ * p.2 ∈ U ∧ p.2 * p.1⁻¹ ∈ U } ∈
        comap (Prod.map (coeHom G) (coeHom G)) (𝓤 (RaikovCompletion G)) := by
      rw [hcomap]; exact (IsTopologicalGroup.mem_uniformity_twoSided_iff G).mpr ⟨U, hU, Subset.rfl⟩
    rcases mem_comap.mp hD with ⟨T, hT, hTD⟩
    refine mem_of_superset (interior_mem_uniformity hT) fun ⟨x, y⟩ hxy ↦ hVsub ?_
    have hEW_closed : IsClosed { p : RaikovCompletion G × RaikovCompletion G |
        p.1⁻¹ * p.2 ∈ W ∧ p.2 * p.1⁻¹ ∈ W } :=
      (hW_closed.preimage (continuous_fst.inv.mul continuous_snd)).inter
        (hW_closed.preimage (continuous_snd.mul continuous_fst.inv))
    have hcl : (x, y) ∈ closure (interior T ∩ range (Prod.map (coeHom G) (coeHom G))) := by
      rw [mem_closure_iff_nhds]; intro M hM
      rcases mem_closure_iff_nhds.mp (hdense (x, y)) (M ∩ interior T)
          (inter_mem hM (isOpen_interior.mem_nhds hxy)) with ⟨q, ⟨hqM, hqT⟩, hqR⟩
      exact ⟨q, hqM, hqT, hqR⟩
    have hsub : interior T ∩ range (Prod.map (coeHom G) (coeHom G)) ⊆
        { p : RaikovCompletion G × RaikovCompletion G | p.1⁻¹ * p.2 ∈ W ∧ p.2 * p.1⁻¹ ∈ W } := by
      rintro _ ⟨hmemT, ⟨a, b⟩, rfl⟩
      have hab := hTD (show (a, b) ∈ Prod.map (coeHom G) (coeHom G) ⁻¹' T from
        interior_subset (s := T) hmemT)
      refine ⟨?_, ?_⟩
      · change (coeHom G a)⁻¹ * coeHom G b ∈ W; rw [← map_inv, ← map_mul]; exact hab.1
      · change coeHom G b * (coeHom G a)⁻¹ ∈ W; rw [← map_inv, ← map_mul]; exact hab.2
    have hmemW := closure_minimal hsub hEW_closed hcl
    exact ⟨hWV hmemW.1, hWV hmemW.2⟩

/-- `RaikovCompletion G` is complete in its bilateral uniformity. -/
@[to_additive]
theorem completeSpace_twoSided :
    @CompleteSpace (RaikovCompletion G) (IsTopologicalGroup.twoSidedUniformSpace _) := by
  rw [twoSidedUniformSpace_eq]; infer_instance

/-- `RaikovCompletion G` is Raïkov-complete. -/
@[to_additive]
instance instIsRaikovComplete : TopologicalGroup.IsRaikovComplete (RaikovCompletion G) :=
  ⟨completeSpace_twoSided G⟩

variable {G}

/-- Closed-predicate induction principle on `RaikovCompletion G`. -/
@[to_additive, elab_as_elim]
theorem induction_on {p : RaikovCompletion G → Prop} (x : RaikovCompletion G)
    (hp : IsClosed { a | p a }) (ih : ∀ a : G, p (coeHom G a)) : p x :=
  isClosed_property (denseRange_coeHom G) hp ih x

/-- Binary closed-predicate induction principle on `RaikovCompletion G`. -/
@[to_additive, elab_as_elim]
theorem induction_on₂ {p : RaikovCompletion G → RaikovCompletion G → Prop}
    (x y : RaikovCompletion G)
    (hp : IsClosed { q : RaikovCompletion G × RaikovCompletion G | p q.1 q.2 })
    (ih : ∀ a b : G, p (coeHom G a) (coeHom G b)) : p x y :=
  isClosed_property ((denseRange_coeHom G).prodMap (denseRange_coeHom G)) hp
    (fun ⟨a, b⟩ ↦ ih a b) (x, y)

/-- Two continuous maps from `RaikovCompletion G` into a Hausdorff space agreeing on `coeHom G`
are equal. -/
@[to_additive]
theorem ext {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : RaikovCompletion G → Y}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a : G, f (coeHom G a) = g (coeHom G a)) :
    f = g :=
  funext fun x ↦ induction_on x (isClosed_eq hf hg) h

end CanonicalMap

/-- The canonical commutative group structure on `RaikovCompletion G` when `G` is commutative. -/
@[to_additive]
instance instCommGroup {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] :
    CommGroup (RaikovCompletion G) :=
  { (instGroup (G := G)) with
    mul_comm := fun x y ↦ induction_on₂ x y
      (isClosed_eq continuous_mul (continuous_mul.comp continuous_swap))
      fun a b ↦ by rw [← map_mul, ← map_mul, mul_comm] }

/-! ### Universal Extension, Functoriality, and Uniqueness -/

section UniversalProperty

variable {G H K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- Universal extension of a continuous group homomorphism `f : G →ₜ* H` into a Hausdorff
Raïkov-complete topological group `H`. -/
@[to_additive /-- Universal extension of a continuous additive group homomorphism `f : G →ₜ+ H`
into a Hausdorff Raïkov-complete topological additive group `H`. -/]
def extend [T2Space H] [TopologicalGroup.IsRaikovComplete H] (f : G →ₜ* H) :
    RaikovCompletion G →ₜ* H :=
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  let _ : UniformSpace H := IsTopologicalGroup.twoSidedUniformSpace H
  have _ : CompleteSpace H := TopologicalGroup.IsRaikovComplete.completeSpace_twoSided
  have hf_uc : UniformContinuous f :=
    IsTopologicalGroup.uniformContinuous_twoSided_of_continuous (map_continuous f)
  let extFun : RaikovCompletion G → H := @UniformSpace.Completion.extension G _ H _ f
  have hcont : Continuous extFun := @UniformSpace.Completion.continuous_extension G _ H _ f _
  have hcoe : ∀ a : G, extFun (coeHom G a) = f a := fun a ↦
    @UniformSpace.Completion.extension_coe G _ H _ f _ hf_uc a
  { toFun := extFun
    map_one' := by rw [← map_one (coeHom G), hcoe 1, map_one]
    map_mul' := fun x y ↦ induction_on₂ x y
      (isClosed_eq (hcont.comp continuous_mul)
        ((hcont.comp continuous_fst).mul (hcont.comp continuous_snd)))
      fun a b ↦ by rw [← map_mul (coeHom G), hcoe, hcoe, hcoe, map_mul]
    continuous_toFun := hcont }

@[to_additive (attr := simp, grind =)]
theorem extend_coeHom [T2Space H] [TopologicalGroup.IsRaikovComplete H] (f : G →ₜ* H) (a : G) :
    extend f (coeHom G a) = f a := by
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  let _ : UniformSpace H := IsTopologicalGroup.twoSidedUniformSpace H
  exact @UniformSpace.Completion.extension_coe G _ H _ f _
    (IsTopologicalGroup.uniformContinuous_twoSided_of_continuous (map_continuous f)) a

@[to_additive (attr := simp)]
theorem extend_comp_coeHom [T2Space H] [TopologicalGroup.IsRaikovComplete H] (f : G →ₜ* H) :
    (extend f).comp (coeHom G) = f :=
  ContinuousMonoidHom.ext fun a ↦ extend_coeHom f a

/-- Uniqueness of the continuous homomorphism extending `f` to `RaikovCompletion G`. -/
@[to_additive]
theorem extend_unique [T2Space H] [TopologicalGroup.IsRaikovComplete H] {f : G →ₜ* H}
    {g : RaikovCompletion G →ₜ* H} (hg : ∀ a : G, g (coeHom G a) = f a) :
    g = extend f :=
  ContinuousMonoidHom.ext <| congr_fun <| ext (map_continuous g) (map_continuous (extend f))
    fun a ↦ (hg a).trans (extend_coeHom f a).symm

/-- Functorial action of `RaikovCompletion` on continuous group homomorphisms. -/
@[to_additive /-- Functorial action of `AddRaikovCompletion` on continuous additive group
homomorphisms. -/]
def map (f : G →ₜ* H) : RaikovCompletion G →ₜ* RaikovCompletion H :=
  extend ((coeHom H).comp f)

@[to_additive (attr := simp, grind =)]
theorem map_coeHom (f : G →ₜ* H) (a : G) : map f (coeHom G a) = coeHom H (f a) :=
  extend_coeHom ((coeHom H).comp f) a

variable (G) in
@[to_additive (attr := simp)]
theorem map_id :
    map (ContinuousMonoidHom.id G) = ContinuousMonoidHom.id (RaikovCompletion G) :=
  (extend_unique fun _ ↦ rfl).symm

/-- `map` preserves composition of continuous homomorphisms. -/
@[to_additive]
theorem map_comp (g : H →ₜ* K) (f : G →ₜ* H) : map (g.comp f) = (map g).comp (map f) :=
  (extend_unique fun a ↦ by simp [map_coeHom]).symm

/-- **Uniqueness of the Raïkov completion**: any Hausdorff Raïkov-complete topological group `H`
containing `G` via a dense inducing homomorphism `ι : G →ₜ* H` is canonically isomorphic to
`RaikovCompletion G` extending `ι`. -/
@[to_additive /-- **Uniqueness of the additive Raïkov completion**: any Hausdorff Raïkov-complete
topological additive group `H` containing `G` via a dense inducing homomorphism `ι : G →ₜ+ H` is
canonically isomorphic to `AddRaikovCompletion G` extending `ι`. -/]
def equivOfDenseInducing [T2Space H] [TopologicalGroup.IsRaikovComplete H] (ι : G →ₜ* H)
    (hind : IsInducing ι) (hdense : DenseRange ι) : RaikovCompletion G ≃ₜ* H :=
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  let pkgG : AbstractCompletion G :=
    { space := RaikovCompletion G
      coe := coeHom G
      uniformStruct := inferInstance
      complete := inferInstance
      separation := inferInstance
      isUniformInducing := isUniformInducing_coeHom G
      dense := denseRange_coeHom G }
  let pkgH : AbstractCompletion G :=
    { space := H
      coe := ι
      uniformStruct := IsTopologicalGroup.twoSidedUniformSpace H
      complete := TopologicalGroup.IsRaikovComplete.completeSpace_twoSided
      separation := inferInstance
      isUniformInducing := IsTopologicalGroup.isUniformInducing_twoSided_of_isInducing hind
      dense := hdense }
  let invMap : H → RaikovCompletion G := pkgH.compare pkgG
  have hinv_cont : Continuous invMap :=
    let _ : UniformSpace pkgH.space := pkgH.uniformStruct
    let _ : UniformSpace pkgG.space := pkgG.uniformStruct
    (AbstractCompletion.uniformContinuous_compare pkgH pkgG).continuous
  have hto_cont : Continuous (pkgG.compare pkgH) :=
    let _ : UniformSpace pkgH.space := pkgH.uniformStruct
    let _ : UniformSpace pkgG.space := pkgG.uniformStruct
    (AbstractCompletion.uniformContinuous_compare pkgG pkgH).continuous
  have hto : ∀ x : RaikovCompletion G, extend ι x = pkgG.compare pkgH x :=
    congr_fun <| ext (map_continuous (extend ι)) hto_cont
      fun a ↦ (extend_coeHom ι a).trans (AbstractCompletion.compare_coe pkgG pkgH a).symm
  { toFun := extend ι
    invFun := invMap
    left_inv := fun x ↦ by rw [hto x]; exact congr_fun (pkgH.inverse_compare pkgG) x
    right_inv := fun y ↦ by rw [hto (invMap y)]; exact congr_fun (pkgG.inverse_compare pkgH) y
    map_mul' := map_mul (extend ι)
    continuous_toFun := map_continuous (extend ι)
    continuous_invFun := hinv_cont }

@[to_additive (attr := simp, grind =)]
theorem equivOfDenseInducing_coeHom [T2Space H] [TopologicalGroup.IsRaikovComplete H]
    (ι : G →ₜ* H) (hind : IsInducing ι) (hdense : DenseRange ι) (a : G) :
    equivOfDenseInducing ι hind hdense (coeHom G a) = ι a :=
  extend_coeHom ι a

@[to_additive (attr := simp, grind =)]
theorem equivOfDenseInducing_symm_apply [T2Space H] [TopologicalGroup.IsRaikovComplete H]
    (ι : G →ₜ* H) (hind : IsInducing ι) (hdense : DenseRange ι) (a : G) :
    (equivOfDenseInducing ι hind hdense).symm (ι a) = coeHom G a :=
  (equivOfDenseInducing ι hind hdense).symm_apply_eq.mpr
    (equivOfDenseInducing_coeHom ι hind hdense a).symm

variable (G) in
/-- A Hausdorff Raïkov-complete topological group is canonically isomorphic to its Raïkov
completion. -/
@[to_additive /-- A Hausdorff Raïkov-complete topological additive group is canonically isomorphic
to its additive Raïkov completion. -/]
def equivSelf [T2Space G] [TopologicalGroup.IsRaikovComplete G] : RaikovCompletion G ≃ₜ* G :=
  equivOfDenseInducing (ContinuousMonoidHom.id G) IsInducing.id denseRange_id

@[to_additive (attr := simp, grind =)]
theorem equivSelf_coeHom [T2Space G] [TopologicalGroup.IsRaikovComplete G] (a : G) :
    equivSelf G (coeHom G a) = a :=
  equivOfDenseInducing_coeHom (ContinuousMonoidHom.id G) IsInducing.id denseRange_id a

end UniversalProperty

end RaikovCompletion

namespace ContinuousMulEquiv

variable {G H K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- Functorial lift of a topological group isomorphism `e : G ≃ₜ* H` to Raïkov completions. -/
@[to_additive ContinuousAddEquiv.addRaikovCompletion /-- Functorial lift of a topological additive
group isomorphism `e : G ≃ₜ+ H` to additive Raïkov completions. -/]
def raikovCompletion (e : G ≃ₜ* H) : RaikovCompletion G ≃ₜ* RaikovCompletion H where
  toFun := RaikovCompletion.map e.toContinuousMonoidHom
  invFun := RaikovCompletion.map e.symm.toContinuousMonoidHom
  left_inv x := RaikovCompletion.induction_on x
    (isClosed_eq ((map_continuous (RaikovCompletion.map e.symm.toContinuousMonoidHom)).comp
      (map_continuous (RaikovCompletion.map e.toContinuousMonoidHom))) continuous_id)
    fun a ↦ by simp [RaikovCompletion.map_coeHom]
  right_inv y := RaikovCompletion.induction_on y
    (isClosed_eq ((map_continuous (RaikovCompletion.map e.toContinuousMonoidHom)).comp
      (map_continuous (RaikovCompletion.map e.symm.toContinuousMonoidHom))) continuous_id)
    fun b ↦ by simp [RaikovCompletion.map_coeHom]
  map_mul' := map_mul (RaikovCompletion.map e.toContinuousMonoidHom)
  continuous_toFun := map_continuous (RaikovCompletion.map e.toContinuousMonoidHom)
  continuous_invFun := map_continuous (RaikovCompletion.map e.symm.toContinuousMonoidHom)

@[to_additive (attr := simp, grind =) ContinuousAddEquiv.addRaikovCompletion_coeHom]
theorem raikovCompletion_coeHom (e : G ≃ₜ* H) (a : G) :
    e.raikovCompletion (RaikovCompletion.coeHom G a) = RaikovCompletion.coeHom H (e a) :=
  RaikovCompletion.map_coeHom e.toContinuousMonoidHom a

@[to_additive (attr := simp) ContinuousAddEquiv.addRaikovCompletion_symm]
theorem raikovCompletion_symm (e : G ≃ₜ* H) :
    e.raikovCompletion.symm = e.symm.raikovCompletion := rfl

variable (G) in
@[to_additive (attr := simp) ContinuousAddEquiv.addRaikovCompletion_refl]
theorem raikovCompletion_refl :
    (ContinuousMulEquiv.refl G).raikovCompletion =
      ContinuousMulEquiv.refl (RaikovCompletion G) := by
  ext x; exact DFunLike.congr_fun (RaikovCompletion.map_id G) x

/-- `raikovCompletion` preserves composition of topological group isomorphisms. -/
@[to_additive ContinuousAddEquiv.addRaikovCompletion_trans]
theorem raikovCompletion_trans (e₁ : G ≃ₜ* H) (e₂ : H ≃ₜ* K) :
    (e₁.trans e₂).raikovCompletion = e₁.raikovCompletion.trans e₂.raikovCompletion := by
  ext x
  exact DFunLike.congr_fun
    (RaikovCompletion.map_comp e₂.toContinuousMonoidHom e₁.toContinuousMonoidHom) x

end ContinuousMulEquiv

/-! ### Products, Compactness, and Extension of Equations -/

namespace RaikovCompletion

section Products

/-- Canonical isomorphism `RaikovCompletion (G × H) ≃ₜ* RaikovCompletion G × RaikovCompletion H`. -/
@[to_additive /-- Canonical isomorphism
`AddRaikovCompletion (G × H) ≃ₜ+ AddRaikovCompletion G × AddRaikovCompletion H`. -/]
def prodEquiv (G H : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] :
    RaikovCompletion (G × H) ≃ₜ* RaikovCompletion G × RaikovCompletion H :=
  equivOfDenseInducing ((coeHom G).prodMap (coeHom H))
    ((isDenseInducing_coeHom G).isInducing.prodMap (isDenseInducing_coeHom H).isInducing)
    ((denseRange_coeHom G).prodMap (denseRange_coeHom H))

@[to_additive (attr := simp, grind =)]
theorem prodEquiv_coeHom {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (a : G) (b : H) :
    prodEquiv G H (coeHom (G × H) (a, b)) = (coeHom G a, coeHom H b) :=
  equivOfDenseInducing_coeHom _ _ _ (a, b)

/-- Coordinatewise canonical homomorphism `(∀ i, G i) →ₜ* ∀ i, RaikovCompletion (G i)`. -/
@[to_additive /-- Coordinatewise canonical additive homomorphism
`(∀ i, G i) →ₜ+ ∀ i, AddRaikovCompletion (G i)`. -/]
def piCoeHom {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] :
    (∀ i, G i) →ₜ* (∀ i, RaikovCompletion (G i)) where
  toFun f i := coeHom (G i) (f i)
  map_one' := funext fun i ↦ map_one (coeHom (G i))
  map_mul' f g := funext fun i ↦ map_mul (coeHom (G i)) (f i) (g i)
  continuous_toFun := continuous_pi fun i ↦
    (map_continuous (coeHom (G i))).comp (continuous_apply i)

/-- Canonical isomorphism `RaikovCompletion (∀ i, G i) ≃ₜ* ∀ i, RaikovCompletion (G i)`. -/
@[to_additive /-- Canonical isomorphism
`AddRaikovCompletion (∀ i, G i) ≃ₜ+ ∀ i, AddRaikovCompletion (G i)`. -/]
def piEquiv {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] :
    RaikovCompletion (∀ i, G i) ≃ₜ* ∀ i, RaikovCompletion (G i) :=
  equivOfDenseInducing (piCoeHom G)
    (Topology.IsInducing.piMap fun i ↦ (isDenseInducing_coeHom (G i)).isInducing)
    (DenseRange.piMap fun i ↦ denseRange_coeHom (G i))

@[to_additive (attr := simp, grind =)]
theorem piEquiv_coeHom {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] (f : ∀ i, G i) (i : ι) :
    piEquiv G (coeHom (∀ j, G j) f) i = coeHom (G i) (f i) :=
  congr_fun (equivOfDenseInducing_coeHom (piCoeHom G) _ _ f) i

end Products

section CompactnessAndEquations

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The Raïkov completion of a precompact topological group is compact. -/
@[to_additive]
instance instCompactSpace [hG : TopologicalGroup.IsPrecompact G] :
    CompactSpace (RaikovCompletion G) := by
  have htbG : @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) Set.univ :=
    (TopologicalGroup.isPrecompact_iff_totallyBounded_twoSided G).mp hG
  have huc : @UniformContinuous G (RaikovCompletion G)
      (IsTopologicalGroup.twoSidedUniformSpace G) _ (coeHom G) :=
    @IsUniformInducing.uniformContinuous G (RaikovCompletion G)
      (IsTopologicalGroup.twoSidedUniformSpace G) _ (coeHom G) (isUniformInducing_coeHom G)
  have htbRange : TotallyBounded (range (coeHom G)) := by
    rw [← Set.image_univ]
    exact @TotallyBounded.image G (RaikovCompletion G) (IsTopologicalGroup.twoSidedUniformSpace G)
      _ (coeHom G) Set.univ htbG huc
  have htbUniv : TotallyBounded (Set.univ : Set (RaikovCompletion G)) := by
    rw [← (denseRange_coeHom G).closure_range]
    exact htbRange.closure
  exact ⟨htbUniv.isCompact_of_isClosed isClosed_univ⟩

variable (G) in
/-- `RaikovCompletion G` is compact if and only if `G` is precompact. -/
@[to_additive]
theorem compactSpace_iff_isPrecompact :
    CompactSpace (RaikovCompletion G) ↔ TopologicalGroup.IsPrecompact G := by
  refine ⟨fun hK ↦ ?_, fun _ ↦ inferInstance⟩
  rw [TopologicalGroup.isPrecompact_iff_totallyBounded_twoSided]
  exact (@totallyBounded_image_iff G (RaikovCompletion G)
    (IsTopologicalGroup.twoSidedUniformSpace G) _ (coeHom G) Set.univ
    (isUniformInducing_coeHom G)).mp (isCompact_univ.totallyBounded.subset (subset_univ _))

/-- **Principle of extending exponent equations**: if `g ^ n = 1` for all `g : G`, then
`x ^ n = 1` for all `x : RaikovCompletion G`. -/
@[to_additive]
theorem pow_eq_one_of_forall_pow_eq_one {n : ℕ} (h : ∀ g : G, g ^ n = 1)
    (x : RaikovCompletion G) : x ^ n = 1 :=
  induction_on x (isClosed_eq (continuous_pow n) continuous_const)
    fun g ↦ by rw [← map_pow, h g, map_one]

/-- Integer-exponent form of equation extension to `RaikovCompletion G`. -/
@[to_additive]
theorem zpow_eq_one_of_forall_zpow_eq_one {n : ℤ} (h : ∀ g : G, g ^ n = 1)
    (x : RaikovCompletion G) : x ^ n = 1 :=
  induction_on x (isClosed_eq (continuous_zpow n) continuous_const)
    fun g ↦ by rw [← map_zpow, h g, map_one]

end CompactnessAndEquations

end RaikovCompletion

namespace TopologicalGroup

/-- **Weil–Raïkov embedding characterization of precompact Hausdorff groups**: a Hausdorff
topological group `G` is precompact iff it embeds as a topological subgroup of a compact Hausdorff
topological group. -/
@[to_additive TopologicalAddGroup.isPrecompact_iff_exists_compact_embedding]
theorem isPrecompact_iff_exists_compact_embedding (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] :
    IsPrecompact G ↔
      ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
        (_ : CompactSpace K) (_ : T2Space K) (ι : G →ₜ* K), IsEmbedding ι := by
  constructor
  · intro hG
    exact ⟨RaikovCompletion G, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, RaikovCompletion.coeHom G, RaikovCompletion.isEmbedding_coeHom G⟩
  · rintro ⟨K, _, _, _, _, _, ι, hι⟩
    exact IsPrecompact.of_isInducing ι hι.isInducing (IsPrecompact.of_compactSpace K)

end TopologicalGroup

/-! ### Concrete Witnesses and Non-Examples -/

namespace TopologicalAddGroup

/-- Positive witness: the compact additive circle `UnitAddCircle = ℝ ⧸ ℤ` is precompact. -/
theorem isPrecompact_unitAddCircle : IsPrecompact UnitAddCircle :=
  IsPrecompact.of_compactSpace UnitAddCircle

/-- Every precompact additive subgroup of `ℝ` is trivial. -/
theorem eq_bot_of_isPrecompact_addSubgroup_real (H : AddSubgroup ℝ) (hH : IsPrecompact H) :
    H = ⊥ := by
  rw [eq_bot_iff]; intro x hx; by_contra hx0
  have hU : (Subtype.val : H → ℝ) ⁻¹' Metric.ball (0 : ℝ) (|x| / 2) ∈ 𝓝 (0 : H) := by
    rw [nhds_induced]
    exact preimage_mem_comap (Metric.ball_mem_nhds 0 (half_pos (abs_pos.mpr hx0)))
  rcases (isPrecompact_iff H).mp hH _ hU with ⟨F, hF⟩
  have hcov : ∀ n : ℕ, ∃ g : F, ((n : ℤ) • (⟨x, hx⟩ : H)) ∈ (g : H) +ᵥ
      ((Subtype.val : H → ℝ) ⁻¹' Metric.ball (0 : ℝ) (|x| / 2)) := fun n ↦ by
    rcases Set.mem_iUnion₂.mp (hF.symm ▸ Set.mem_univ ((n : ℤ) • (⟨x, hx⟩ : H))) with ⟨g, hg, hmem⟩
    exact ⟨⟨g, hg⟩, hmem⟩
  choose φ hφ using hcov
  rcases Finite.exists_ne_map_eq_of_infinite φ with ⟨m, n, hmn, hφeq⟩
  rcases Set.mem_vadd_set.mp (hφ m) with ⟨u, hu, hmu⟩
  rcases Set.mem_vadd_set.mp (hφ n) with ⟨v, hv, hnv⟩
  have hmu' : (φ m : ℝ) + (u : ℝ) = (m : ℝ) * x := by
    have := congr_arg Subtype.val hmu; simpa [zsmul_eq_mul] using this
  have hnv' : (φ m : ℝ) + (v : ℝ) = (n : ℝ) * x := by
    have := congr_arg Subtype.val hnv; rw [← hφeq] at this; simpa [zsmul_eq_mul] using this
  have hu' : |(u : ℝ)| < |x| / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
  have hv' : |(v : ℝ)| < |x| / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hv
  have hdiff : |(m : ℝ) * x - (n : ℝ) * x| < |x| := by
    have heq : (m : ℝ) * x - (n : ℝ) * x = (u : ℝ) - (v : ℝ) := by linarith
    rw [heq]
    calc |(u : ℝ) - (v : ℝ)| ≤ |(u : ℝ)| + |(v : ℝ)| := abs_sub _ _
      _ < |x| / 2 + |x| / 2 := add_lt_add hu' hv'
      _ = |x| := add_halves _
  have hge : |x| ≤ |(m : ℝ) * x - (n : ℝ) * x| := by
    rw [← sub_mul, abs_mul]
    have hmn1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |(m : ℤ) - (n : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr (Int.ofNat_injective.ne hmn))
      exact_mod_cast h1
    nlinarith [abs_nonneg x]
  exact not_lt_of_ge hge hdiff

/-- Negative witness: `(ℝ, +)` with the standard topology is not precompact. -/
theorem not_isPrecompact_real : ¬ IsPrecompact ℝ := by
  intro hR
  have hbot := eq_bot_of_isPrecompact_addSubgroup_real ⊤ (hR.addSubgroup ⊤)
  have h1 : (1 : ℝ) ∈ (⊤ : AddSubgroup ℝ) := trivial
  rw [hbot] at h1
  exact one_ne_zero (AddSubgroup.mem_bot.mp h1)

/-- Negative witness: discrete `(ℤ, +)` is not precompact. -/
theorem not_isPrecompact_int : ¬ IsPrecompact ℤ := by
  intro hZ
  rcases (isPrecompact_iff ℤ).mp hZ {0} ((isOpen_discrete _).mem_nhds rfl) with ⟨F, hF⟩
  have hsub : (⋃ g ∈ F, g +ᵥ ({0} : Set ℤ)) ⊆ (F : Set ℤ) := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨g, hg, hy'⟩
    rcases Set.mem_vadd_set.mp hy' with ⟨u, hu, rfl⟩
    rw [Set.mem_singleton_iff.mp hu, vadd_eq_add, add_zero]; exact hg
  exact Set.infinite_univ (Subset.antisymm (subset_univ _) (hF ▸ hsub) ▸ F.finite_toSet)

/-- Positive witness: compact `UnitAddCircle` is Raïkov-complete. -/
theorem isRaikovComplete_unitAddCircle : IsRaikovComplete UnitAddCircle :=
  IsRaikovComplete.of_compactSpace UnitAddCircle

/-- Negative witness: `(ℚ, +)` with the subspace topology from `ℝ` is not Raïkov-complete. -/
theorem not_isRaikovComplete_rat : ¬ IsRaikovComplete ℚ := by
  intro hQ
  have hts : IsTopologicalAddGroup.twoSidedUniformSpace ℚ = (inferInstance : UniformSpace ℚ) := by
    rw [TopologicalAddGroup.twoSidedUniformSpace_eq_rightUniformSpace ℚ]
    exact UniformSpace.ext (IsRightUniformAddGroup.uniformity_eq (G := ℚ)).symm
  have hcomp : CompleteSpace ℚ := by
    have h := hQ.completeSpace_twoSided
    rwa [hts] at h
  have hclosed : IsClosed (Set.range ((↑) : ℚ → ℝ)) :=
    Rat.isUniformEmbedding_coe_real.isUniformInducing.isComplete_range.isClosed
  have hsurj : Set.range ((↑) : ℚ → ℝ) = Set.univ := by
    rw [← Rat.isDenseEmbedding_coe_real.dense.closure_eq, hclosed.closure_eq]
  rcases hsurj.symm ▸ Set.mem_univ (Real.sqrt 2) with ⟨q, hq⟩
  exact irrational_sqrt_two ⟨q, hq⟩

end TopologicalAddGroup

namespace TopologicalGroup

/-- Positive witness: the compact circle group `Circle` is precompact. -/
theorem isPrecompact_circle : IsPrecompact Circle :=
  IsPrecompact.of_compactSpace Circle

/-- Positive witness: the compact circle group `Circle` is Raïkov-complete. -/
theorem isRaikovComplete_circle : IsRaikovComplete Circle :=
  IsRaikovComplete.of_compactSpace Circle

/-- Every precompact subgroup of `Multiplicative ℝ` is trivial. -/
theorem eq_bot_of_isPrecompact_subgroup_multiplicative_real (H : Subgroup (Multiplicative ℝ))
    (hH : IsPrecompact H) : H = ⊥ := by
  let H' : AddSubgroup ℝ := Subgroup.toAddSubgroup H
  have hH' : TopologicalAddGroup.IsPrecompact H' := by
    rw [TopologicalAddGroup.isPrecompact_iff]
    intro U hU; rcases (isPrecompact_iff H).mp hH U hU with ⟨F, hF⟩; exact ⟨F, hF⟩
  have hbot := TopologicalAddGroup.eq_bot_of_isPrecompact_addSubgroup_real H' hH'
  ext x; exact SetLike.ext_iff.mp hbot (Multiplicative.toAdd x)

/-- Negative witness: discrete `Multiplicative ℤ` is not precompact. -/
theorem not_isPrecompact_multiplicative_int : ¬ IsPrecompact (Multiplicative ℤ) :=
  fun h ↦ not_isRoelckePrecompact_multiplicative_int h.isRoelckePrecompact

end TopologicalGroup

end
