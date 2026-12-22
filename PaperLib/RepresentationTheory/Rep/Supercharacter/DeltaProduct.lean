module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.CentralSubalgebra
public import PaperLib.RepresentationTheory.Rep.Supercharacter.Product

/-!
# Hendrickson's Delta Product, Star Product, and Cyclic Classification Predicates

Let `G` be a finite group with normal subgroups `N ≤ M`. Given a `G`-conjugation-invariant
supercharacter theory `𝒮` of `M` and a supercharacter theory `𝒬` of `G ⧸ N` such that
`N.subgroupOf M` is `𝒮`-supernormal, `M.map (QuotientGroup.mk' N)` is `𝒬`-supernormal, and the
deflation `𝒮.deflate (N.subgroupOf M)` agrees with the restriction
`𝒬.restrict (M.map (QuotientGroup.mk' N))` along `quotientSubgroupOfMulEquiv N M`, taking
the superclasses of `𝒮` inside `M` together with the quotient preimages of the superclasses of `𝒬`
outside `M.map (QuotientGroup.mk' N)` produces Hendrickson's **$\Delta$-product**
`SupercharacterTheory.deltaProduct`. When `M = N`, the compatibility conditions hold
automatically for every `G`-conjugation-invariant `𝒮` on `N` and every `𝒬` on `G ⧸ N`, yielding the
**$\ast$-product** `SupercharacterTheory.starProduct`.

Conversely, a supercharacter theory `𝒯` of `G` arises as a $\Delta$-product over `N ≤ M` if and
only if both `N` and `M` are `𝒯`-supernormal and every superclass of `𝒯` not contained in `M` is a
union of `N`-cosets (`SupercharacterTheory.exists_eq_deltaProduct_iff`).

Finally, this module defines the three structural families entering the Leung--Man and Hendrickson
classification of supercharacter theories of finite cyclic groups:
* automorphism-orbit theories (`SupercharacterTheory.IsAutomorphismOrbit`),
* nontrivial direct-product theories (`SupercharacterTheory.IsNontrivialDirectProduct`), and
* nontrivial $\Delta$-product theories (`SupercharacterTheory.IsNontrivialDeltaProduct`),

establishes their invariance under group isomorphisms `e : G₁ ≃* G₂`, and provides concrete
non-vacuity witnesses on `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` and
`Multiplicative (ZMod 4)`.

## Main declarations

All declarations below reside in `PaperLib.RepresentationTheory.Rep.Supercharacter`:

* `quotientSubgroupOfMulEquiv`: canonical multiplicative equivalence
  `(M ⧸ N.subgroupOf M) ≃* M.map (QuotientGroup.mk' N)` for a normal subgroup `N ◁ G`.
* `SupercharacterTheory.deltaProduct`,
  `SupercharacterTheory.deltaProduct_superclasses`,
  `SupercharacterTheory.isSupernormal_left_deltaProduct`,
  `SupercharacterTheory.isSupernormal_right_deltaProduct`,
  `SupercharacterTheory.restrict_deltaProduct`,
  `SupercharacterTheory.deflate_deltaProduct`: Hendrickson's $\Delta$-product and its
  supernormality, restriction, and deflation properties.
* `SupercharacterTheory.starProduct`,
  `SupercharacterTheory.starProduct_superclasses`,
  `SupercharacterTheory.deltaProduct_self_eq_starProduct`,
  `SupercharacterTheory.isSupernormal_starProduct`,
  `SupercharacterTheory.restrict_starProduct`,
  `SupercharacterTheory.deflate_starProduct`: Hendrickson's $\ast$-product as the `M = N`
  specialization of `deltaProduct`.
* `SupercharacterTheory.exists_eq_deltaProduct_iff`,
  `SupercharacterTheory.exists_eq_deltaProduct_iff_preimage_image`: superclass-coset
  characterization of $\Delta$-products over normal subgroups `N ≤ M`.
* `SupercharacterTheory.IsAutomorphismOrbit`,
  `SupercharacterTheory.IsNontrivialDirectProduct`,
  `SupercharacterTheory.IsNontrivialDeltaProduct`,
  `SupercharacterTheory.isNontrivialDeltaProduct_iff_supernormal`: structural predicates for
  cyclic supercharacter classification.
* `SupercharacterTheory.map_prodCongr_prod`,
  `SupercharacterTheory.isAutomorphismOrbit_map_iff`,
  `SupercharacterTheory.isNontrivialDirectProduct_map_iff`,
  `SupercharacterTheory.isNontrivialDeltaProduct_map_iff`: transport of direct products and
  the three classification predicates along group isomorphisms.
* `SupercharacterTheory.exists_isNontrivialDirectProduct_prod_zmod2`,
  `SupercharacterTheory.exists_isNontrivialDeltaProduct_zmod4`: concrete non-vacuity
  witnesses.
-/

public section

open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

section QuotientSubgroupEquiv

variable {G : Type*} [Group G]

/-- The canonical multiplicative equivalence `(M ⧸ N.subgroupOf M) ≃* M.map (QuotientGroup.mk' N)`
identifying the quotient of `M ≤ G` by `N ∩ M` with the image of `M` in `G ⧸ N`. -/
noncomputable def quotientSubgroupOfMulEquiv (N M : Subgroup G) [N.Normal] :
    (M ⧸ N.subgroupOf M) ≃* M.map (QuotientGroup.mk' N) :=
  MulEquiv.ofBijective
    (QuotientGroup.lift (N.subgroupOf M)
      ({ toFun := fun m : M ↦ ⟨QuotientGroup.mk' N (m : G), ⟨m, m.property, rfl⟩⟩
         map_one' := Subtype.ext (map_one _)
         map_mul' := fun x y ↦ Subtype.ext (map_mul (QuotientGroup.mk' N) x.val y.val) } :
        M →* M.map (QuotientGroup.mk' N))
      fun m hm ↦ by
        ext
        exact (QuotientGroup.eq_one_iff (m : G)).mpr hm)
    ⟨fun x y h ↦ by
      obtain ⟨m₁, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf M) x
      obtain ⟨m₂, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf M) y
      have hq : QuotientGroup.mk' N (m₁ : G) = QuotientGroup.mk' N (m₂ : G) :=
        congrArg Subtype.val h
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hq ⊢
      exact hq,
     fun ⟨_, ⟨m, hm, rfl⟩⟩ ↦ ⟨QuotientGroup.mk' (N.subgroupOf M) ⟨m, hm⟩, rfl⟩⟩

/-- Evaluating `quotientSubgroupOfMulEquiv N M` on the class of `m : M` yields the class of
`(m : G)` in `G ⧸ N`. -/
@[simp]
theorem coe_quotientSubgroupOfMulEquiv_mk (N M : Subgroup G) [N.Normal] (m : M) :
    (quotientSubgroupOfMulEquiv N M (m : M ⧸ N.subgroupOf M) : G ⧸ N) = ((m : G) : G ⧸ N) :=
  (rfl)

/-- Evaluating `(quotientSubgroupOfMulEquiv N M).symm` on the image of `(m : G)` in
`M.map (QuotientGroup.mk' N)` yields the class of `m` in `M ⧸ N.subgroupOf M`. -/
@[simp]
theorem quotientSubgroupOfMulEquiv_symm_mk (N M : Subgroup G) [N.Normal] (m : M) :
    (quotientSubgroupOfMulEquiv N M).symm ⟨((m : G) : G ⧸ N), ⟨m, m.property, rfl⟩⟩ =
      (m : M ⧸ N.subgroupOf M) :=
  (quotientSubgroupOfMulEquiv N M).symm_apply_apply (m : M ⧸ N.subgroupOf M)

end QuotientSubgroupEquiv

section PrivatePartitionAndAlgebraHelpers

private theorem eq_of_mem_partition_of_mem {α : Type*} {P : Set (Set α)}
    (hP : Setoid.IsPartition P) {A B : Set α} (hA : A ∈ P) (hB : B ∈ P) {x : α}
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B :=
  Setoid.eq_of_mem_eqv_class hP.2 hA hxA hB hxB

private theorem isPartition_union_of_compl {α : Type*} {U : Set α} {P₁ P₂ : Set (Set α)}
    (h₁_empty : ∅ ∉ P₁) (h₁_sub : ∀ A ∈ P₁, A ⊆ U)
    (h₁_cov : ∀ x ∈ U, ∃! A, A ∈ P₁ ∧ x ∈ A)
    (h₂_empty : ∅ ∉ P₂) (h₂_sub : ∀ B ∈ P₂, B ⊆ Uᶜ)
    (h₂_cov : ∀ x ∉ U, ∃! B, B ∈ P₂ ∧ x ∈ B) :
    Setoid.IsPartition (P₁ ∪ P₂) := by
  refine ⟨fun h ↦ h.elim h₁_empty h₂_empty, fun x ↦ ?_⟩
  by_cases hx : x ∈ U
  · obtain ⟨A, ⟨hA₁, hxA⟩, hA_uniq⟩ := h₁_cov x hx
    refine ⟨A, ⟨Or.inl hA₁, hxA⟩, ?_⟩
    rintro B ⟨hB | hB, hxB⟩
    · exact hA_uniq B ⟨hB, hxB⟩
    · exact False.elim (h₂_sub B hB hxB hx)
  · obtain ⟨B, ⟨hB₂, hxB⟩, hB_uniq⟩ := h₂_cov x hx
    refine ⟨B, ⟨Or.inr hB₂, hxB⟩, ?_⟩
    rintro A ⟨hA | hA, hxA⟩
    · exact False.elim (hx (h₁_sub A hA hxA))
    · exact hB_uniq A ⟨hA, hxA⟩

private theorem preimage_mk'_map_of_le {G : Type*} [Group G] {N M : Subgroup G} [N.Normal]
    (hNM : N ≤ M) :
    (QuotientGroup.mk' N) ⁻¹' (M.map (QuotientGroup.mk' N) : Set (G ⧸ N)) = (M : Set G) := by
  ext g
  simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_map, QuotientGroup.mk'_apply,
    QuotientGroup.eq]
  refine ⟨fun ⟨m, hm, hmg⟩ ↦ ?_, fun hg ↦ ⟨g, hg, by simp⟩⟩
  exact (show g = m * (m⁻¹ * g) by group) ▸ M.mul_mem hm (hNM hmg)

private theorem image_quotientSubgroupOfMulEquiv_image_mk' {G : Type*} [Group G]
    (N M : Subgroup G) [N.Normal] (K : Set M) :
    (Subtype.val : M.map (QuotientGroup.mk' N) → G ⧸ N) ''
      (quotientSubgroupOfMulEquiv N M ''
        ((QuotientGroup.mk' (N.subgroupOf M)) '' K)) =
      (QuotientGroup.mk' N) '' ((Subtype.val : M → G) '' K) := by
  ext q
  simp only [Set.mem_image, QuotientGroup.mk'_apply]
  constructor
  · rintro ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(m : G), ⟨m, hm, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨quotientSubgroupOfMulEquiv N M (m : M ⧸ N.subgroupOf M),
      ⟨(m : M ⧸ N.subgroupOf M), ⟨m, hm, rfl⟩, rfl⟩, rfl⟩

private theorem setSum_mem_span_of_isSupernormal {H : Type*} [Group H] [Finite H]
    {𝒯 : SupercharacterTheory H} {N : Subgroup H} (hN : 𝒯.IsSupernormal N) :
    setSum ℂ (N : Set H) ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) := by
  rw [mem_span_setSum_iff 𝒯.isPartition_superclasses]
  intro C hC g hg h hh
  classical
  rw [coeff_setSum, coeff_setSum]
  rcases 𝒯.subset_or_disjoint_of_isSupernormal hN hC with hsub | hdisj
  · rw [ite_eq_left (hsub hg), ite_eq_left (hsub hh)]
  · rw [ite_eq_right (Set.disjoint_left.mp hdisj hg),
      ite_eq_right (Set.disjoint_left.mp hdisj hh)]

private theorem mapDomainAlgHom_subtype_setSum {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) (K : Set M) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ M.subtype (setSum ℂ K) =
      setSum ℂ ((Subtype.val : M → G) '' K) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype ((Subtype.val : M → G) '' K) := Fintype.ofFinite _
  rw [setSum_def, setSum_def, map_sum]
  refine Finset.sum_bij (fun m _ ↦ (m : G)) ?_ ?_ ?_ ?_
  · intro m hm
    exact Set.mem_toFinset.mpr ⟨m, Set.mem_toFinset.mp hm, rfl⟩
  · intro m₁ _ m₂ _ h
    exact Subtype.ext h
  · intro g hg
    obtain ⟨m, hm, rfl⟩ := Set.mem_toFinset.mp hg
    exact ⟨m, Set.mem_toFinset.mpr hm, rfl⟩
  · intro m _
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply]

private theorem mapDomainAlgHom_mk'_setSum_preimage {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (L : Set (G ⧸ N)) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' N)
        (setSum ℂ ((QuotientGroup.mk' N) ⁻¹' L)) =
      (Nat.card N : ℂ) • setSum ℂ L := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype N := Fintype.ofFinite N
  let _ : Fintype ((QuotientGroup.mk' N) ⁻¹' L) := Fintype.ofFinite _
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_setSum, setSum_def, map_sum,
    MonoidAlgebra.coeff_sum, sum_apply]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hq : QuotientGroup.mk' N g ∈ L
  · rw [ite_eq_left hq, mul_one, Finset.sum_boole]
    refine congrArg (Nat.cast (R := ℂ)) ?_
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := N)]
    refine (Finset.card_bij (fun (n : N) _ ↦ g * (n : G)) ?_ ?_ ?_).symm
    · intro n _
      have hmk : QuotientGroup.mk' N (g * (n : G)) = QuotientGroup.mk' N g := by
        simp only [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff
            (n : G)).mpr n.property,
          mul_one]
      exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (by simpa [hmk] using hq), hmk.symm⟩
    · intro n₁ _ n₂ _ h
      exact Subtype.ext (mul_left_cancel h)
    · intro x hx
      obtain ⟨_, hmk⟩ := Finset.mem_filter.mp hx
      have hn : g⁻¹ * x ∈ N := by
        rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hmk
        exact hmk
      exact ⟨⟨g⁻¹ * x, hn⟩, Finset.mem_univ _, mul_inv_cancel_left g x⟩
  · rw [ite_eq_right hq, mul_zero]
    refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right fun hmk ↦ hq ?_
    exact hmk ▸ Set.mem_preimage.mp (Set.mem_toFinset.mp hx)

private noncomputable def pullbackLinear {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    MonoidAlgebra ℂ (G ⧸ N) →ₗ[ℂ] MonoidAlgebra ℂ G :=
  let _ : Fintype G := Fintype.ofFinite G
  { toFun := fun y ↦ ∑ g : G, MonoidAlgebra.single g (y.coeff (QuotientGroup.mk' N g))
    map_add' := fun _ _ ↦ by
      simp only [MonoidAlgebra.coeff_add, add_apply, MonoidAlgebra.single_add,
        Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by
      simp only [MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [MonoidAlgebra.smul_single, smul_eq_mul] }

private theorem coeff_pullbackLinear {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (y : MonoidAlgebra ℂ (G ⧸ N)) (g : G) :
    (pullbackLinear N y).coeff g = y.coeff (QuotientGroup.mk' N g) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  change (∑ x : G, MonoidAlgebra.single x (y.coeff (QuotientGroup.mk' N x))).coeff g = _
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, sum_apply,
    Finsupp.single_apply]

private theorem pullbackLinear_setSum {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (L : Set (G ⧸ N)) :
    pullbackLinear N (setSum ℂ L) = setSum ℂ ((QuotientGroup.mk' N) ⁻¹' L) := by
  classical
  ext g
  rw [coeff_pullbackLinear, coeff_setSum, coeff_setSum]
  by_cases hg : QuotientGroup.mk' N g ∈ L
  · rw [ite_eq_left hg, ite_eq_left (Set.mem_preimage.mpr hg)]
  · rw [ite_eq_right hg, ite_eq_right (mt Set.mem_preimage.mp hg)]

private theorem mul_pullbackLinear {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (u : MonoidAlgebra ℂ G) (y : MonoidAlgebra ℂ (G ⧸ N)) :
    u * pullbackLinear N y =
      pullbackLinear N (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' N) u * y) := by
  induction u using MonoidAlgebra.induction_on with
  | of h =>
    ext g
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul,
      coeff_pullbackLinear, coeff_pullbackLinear, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single_mul_apply, one_mul,
      ← map_inv, ← map_mul]
  | add _ _ hu₁ hu₂ =>
    rw [add_mul, hu₁, hu₂, map_add, add_mul, map_add]
  | smul _ _ hu =>
    rw [Algebra.smul_mul_assoc, hu, map_smul, Algebra.smul_mul_assoc, map_smul]

end PrivatePartitionAndAlgebraHelpers

namespace SupercharacterTheory

section DeltaAndStarProduct

variable {G : Type*} [Group G] [Finite G]

private def deltaSuperclassesAux (N M : Subgroup G) [N.Normal]
    (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N)) : Set (Set G) :=
  ((fun K : Set M ↦ (Subtype.val : M → G) '' K) '' 𝒮.superclasses) ∪
    ((fun L : Set (G ⧸ N) ↦ (QuotientGroup.mk' N) ⁻¹' L) ''
      {L ∈ 𝒬.superclasses | ¬ L ⊆ (M.map (QuotientGroup.mk' N) : Set (G ⧸ N))})

private theorem isPartition_deltaSuperclassesAux {N M : Subgroup G} [N.Normal] (hNM : N ≤ M)
    (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N))
    (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N))) :
    Setoid.IsPartition (deltaSuperclassesAux N M 𝒮 𝒬) := by
  refine isPartition_union_of_compl (U := (M : Set G)) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨K, hK, hempty⟩
    exact 𝒮.isPartition_superclasses.1 (Set.image_eq_empty.mp hempty ▸ hK)
  · rintro _ ⟨K, _, rfl⟩ _ ⟨m, _, rfl⟩
    exact m.property
  · intro g hgM
    obtain ⟨K, ⟨hK, hgK⟩, hK_uniq⟩ := 𝒮.isPartition_superclasses.2 ⟨g, hgM⟩
    refine ⟨Subtype.val '' K, ⟨⟨K, hK, rfl⟩, ⟨⟨g, hgM⟩, hgK, rfl⟩⟩, ?_⟩
    rintro _ ⟨⟨K', hK', rfl⟩, ⟨m, hmK', hmg⟩⟩
    rw [hK_uniq K' ⟨hK', (Subtype.ext hmg : m = ⟨g, hgM⟩) ▸ hmK'⟩]
  · rintro ⟨L, ⟨hL, _⟩, hempty⟩
    have hL_empty : L = ∅ := Set.preimage_injective.mpr (QuotientGroup.mk'_surjective N)
      (hempty.trans Set.preimage_empty.symm)
    exact 𝒬.isPartition_superclasses.1 (hL_empty ▸ hL)
  · rintro _ ⟨L, ⟨hL, hnot⟩, rfl⟩ g hgL hgM
    have hdisj := (𝒬.subset_or_disjoint_of_isSupernormal hM𝒬 hL).resolve_left hnot
    exact Set.disjoint_left.mp hdisj hgL ⟨g, hgM, rfl⟩
  · intro g hgM
    obtain ⟨L, ⟨hL, hgL⟩, hL_uniq⟩ := 𝒬.isPartition_superclasses.2 (QuotientGroup.mk' N g)
    have hnot : ¬ L ⊆ (M.map (QuotientGroup.mk' N) : Set (G ⧸ N)) := fun hsub ↦
      hgM (preimage_mk'_map_of_le hNM ▸ hsub hgL)
    refine ⟨(QuotientGroup.mk' N) ⁻¹' L, ⟨⟨L, ⟨hL, hnot⟩, rfl⟩, hgL⟩, ?_⟩
    rintro _ ⟨⟨L', ⟨hL', _⟩, rfl⟩, hgL'⟩
    rw [hL_uniq L' ⟨hL', hgL'⟩]

private theorem compat_superclasses_eq {N M : Subgroup G} [N.Normal]
    {𝒮 : SupercharacterTheory M} {𝒬 : SupercharacterTheory (G ⧸ N)}
    (hNS : 𝒮.IsSupernormal (N.subgroupOf M))
    (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)))
    (hcompat : (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
      𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬) :
    (fun K : Set M ↦ (QuotientGroup.mk' N) '' ((Subtype.val : M → G) '' K)) '' 𝒮.superclasses =
      {L ∈ 𝒬.superclasses | L ⊆ (M.map (QuotientGroup.mk' N) : Set (G ⧸ N))} := by
  have hsup := congrArg SupercharacterTheory.superclasses hcompat
  rw [map_superclasses, deflate_superclasses, restrict_superclasses] at hsup
  ext L
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨K, hK, rfl⟩
    have hmem : quotientSubgroupOfMulEquiv N M ''
        ((QuotientGroup.mk' (N.subgroupOf M)) '' K) ∈
        {C : Set (M.map (QuotientGroup.mk' N)) |
          ((Subtype.val : M.map (QuotientGroup.mk' N) → G ⧸ N) '' C) ∈ 𝒬.superclasses} :=
      hsup ▸ ⟨_, ⟨K, hK, rfl⟩, rfl⟩
    rw [Set.mem_ofPred_eq, image_quotientSubgroupOfMulEquiv_image_mk' N M K] at hmem
    refine ⟨hmem, ?_⟩
    rintro _ ⟨_, ⟨m, _, rfl⟩, rfl⟩
    exact ⟨(m : G), m.property, rfl⟩
  · rintro ⟨hL, hLM⟩
    have hpre : ((Subtype.val : M.map (QuotientGroup.mk' N) → G ⧸ N) ⁻¹' L) ∈
        {C : Set (M.map (QuotientGroup.mk' N)) |
          ((Subtype.val : M.map (QuotientGroup.mk' N) → G ⧸ N) '' C) ∈ 𝒬.superclasses} := by
      rw [Set.mem_ofPred_eq, Set.image_preimage_eq_iff.mpr fun q hq ↦ ⟨⟨q, hLM hq⟩, rfl⟩]
      exact hL
    rw [← hsup] at hpre
    obtain ⟨_, ⟨K, hK, rfl⟩, hEq⟩ := hpre
    dsimp only at hEq
    refine ⟨K, hK, ?_⟩
    rw [← image_quotientSubgroupOfMulEquiv_image_mk' N M K, hEq]
    exact Set.image_preimage_eq_iff.mpr fun q hq ↦ ⟨⟨q, hLM hq⟩, rfl⟩

private theorem coeff_mapDomainAlgHom_mk'_setSum_image {N M : Subgroup G} [N.Normal]
    (K : Set M) (c : M) :
    (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (QuotientGroup.mk' N)
        (setSum ℂ ((Subtype.val : M → G) '' K))).coeff (QuotientGroup.mk' N (c : G)) =
      (setSum ℂ K * setSum ℂ (N.subgroupOf M : Set M)).coeff c := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  rw [← mapDomainAlgHom_subtype_setSum M K, setSum_def ℂ K, Finset.sum_mul, map_sum, map_sum,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum, sum_apply,
    sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    MonoidAlgebra.coeff_single_mul_apply, Subgroup.coe_subtype, one_mul]
  rw [coeff_setSum]
  have hiff : QuotientGroup.mk' N (c : G) = QuotientGroup.mk' N (x : G) ↔
      x⁻¹ * c ∈ (N.subgroupOf M : Set M) := by
    rw [eq_comm, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    rfl
  by_cases hm : x⁻¹ * c ∈ (N.subgroupOf M : Set M)
  · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
  · rw [ite_eq_right (mt hiff.mp hm), ite_eq_right hm]

private theorem exists_deltaProduct_supercharacterTheory {N M : Subgroup G} [N.Normal] [M.Normal]
    (hNM : N ≤ M) (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant)
    (hNS : 𝒮.IsSupernormal (N.subgroupOf M))
    (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)))
    (hcompat : (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
      𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬) :
    ∃ 𝒯 : SupercharacterTheory G, 𝒯.superclasses = deltaSuperclassesAux N M 𝒮 𝒬 := by
  let π := QuotientGroup.mk' N
  let 𝒦_Δ := deltaSuperclassesAux N M 𝒮 𝒬
  have hP : Setoid.IsPartition 𝒦_Δ := isPartition_deltaSuperclassesAux hNM 𝒮 𝒬 hM𝒬
  rw [exists_supercharacterTheory_iff_isCentralSubalgebra hP, isCentralSubalgebra_iff]
  have hS_alg := isCentralSubalgebra_iff.mp 𝒮.isCentralSubalgebra_span_setSum
  have hQ_alg := isCentralSubalgebra_iff.mp 𝒬.isCentralSubalgebra_span_setSum
  have hcompat_eq := compat_superclasses_eq hNS hM𝒬 hcompat
  have hpull_mem : ∀ y ∈ Submodule.span ℂ (setSum ℂ '' 𝒬.superclasses),
      pullbackLinear N y ∈ Submodule.span ℂ (setSum ℂ '' 𝒦_Δ) := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨E, hE, rfl⟩ := hz
      rw [pullbackLinear_setSum]
      by_cases hEM : E ⊆ (M.map π : Set (G ⧸ N))
      · have hE_img : E ∈ (fun K : Set M ↦ π '' ((Subtype.val : M → G) '' K)) '' 𝒮.superclasses :=
          hcompat_eq.symm ▸ ⟨hE, hEM⟩
        obtain ⟨K, hK, rfl⟩ := hE_img
        obtain ⟨S, hS, hU⟩ :=
          𝒮.exists_sUnion_preimage_image_mk'_of_isSupernormal (N.subgroupOf M) hNS hK
        rw [mem_span_setSum_iff hP]
        intro D hD g₁ hg₁ g₂ hg₂
        classical
        rw [coeff_setSum, coeff_setSum]
        rcases hD with ⟨C, hC, rfl⟩ | ⟨L, ⟨hL, hnot⟩, rfl⟩
        · obtain ⟨m₁, hm₁, rfl⟩ := hg₁
          obtain ⟨m₂, hm₂, rfl⟩ := hg₂
          have hmem_m : ∀ m : M, (m : G) ∈ π ⁻¹' (π '' ((Subtype.val : M → G) '' K)) ↔
              m ∈ ⋃₀ S := fun m ↦ by
            rw [← hU]
            simp only [π, Set.mem_preimage, Set.mem_image, QuotientGroup.mk'_apply,
              QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
            exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, hkm⟩ ↦ ⟨k, hk, hkm⟩,
              fun ⟨k, hk, hkm⟩ ↦ ⟨(k : G), ⟨k, hk, rfl⟩, hkm⟩⟩
          by_cases hm₁S : m₁ ∈ ⋃₀ S
          · obtain ⟨C', hC'S, hm₁C'⟩ := Set.mem_sUnion.mp hm₁S
            have hEq := eq_of_mem_partition_of_mem 𝒮.isPartition_superclasses hC (hS hC'S) hm₁ hm₁C'
            have hm₂S : m₂ ∈ ⋃₀ S := Set.subset_sUnion_of_mem hC'S (hEq ▸ hm₂)
            rw [ite_eq_left ((hmem_m m₁).mpr hm₁S), ite_eq_left ((hmem_m m₂).mpr hm₂S)]
          · have hm₂S : m₂ ∉ ⋃₀ S := fun hm₂S ↦ hm₁S <| by
              obtain ⟨C', hC'S, hm₂C'⟩ := Set.mem_sUnion.mp hm₂S
              have hEq :=
                eq_of_mem_partition_of_mem 𝒮.isPartition_superclasses hC (hS hC'S) hm₂ hm₂C'
              exact Set.subset_sUnion_of_mem hC'S (hEq ▸ hm₁)
            rw [ite_eq_right (mt (hmem_m m₁).mp hm₁S), ite_eq_right (mt (hmem_m m₂).mp hm₂S)]
        · have hdisj := (𝒬.subset_or_disjoint_of_isSupernormal hM𝒬 hL).resolve_left hnot
          have hnot_mem : ∀ g : G, g ∈ π ⁻¹' L →
              g ∉ π ⁻¹' (π '' ((Subtype.val : M → G) '' K)) := fun g hgL hgE ↦
            Set.disjoint_left.mp hdisj hgL (hEM hgE)
          rw [ite_eq_right (hnot_mem g₁ hg₁), ite_eq_right (hnot_mem g₂ hg₂)]
      · exact Submodule.subset_span ⟨π ⁻¹' E, Or.inr ⟨E, ⟨hE, hEM⟩, rfl⟩, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx₁ hx₂ => rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂
    | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hpush_mem : ∀ K ∈ 𝒮.superclasses,
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ π (setSum ℂ ((Subtype.val : M → G) '' K)) ∈
        Submodule.span ℂ (setSum ℂ '' 𝒬.superclasses) := fun K hK ↦ by
    rw [mem_span_setSum_iff 𝒬.isPartition_superclasses]
    intro L hL q₁ hq₁ q₂ hq₂
    by_cases hLM : L ⊆ (M.map π : Set (G ⧸ N))
    · have hL_img : L ∈ (fun C : Set M ↦ π '' ((Subtype.val : M → G) '' C)) '' 𝒮.superclasses :=
        hcompat_eq.symm ▸ ⟨hL, hLM⟩
      obtain ⟨C, hC, rfl⟩ := hL_img
      obtain ⟨_, ⟨c₁, hc₁, rfl⟩, rfl⟩ := hq₁
      obtain ⟨_, ⟨c₂, hc₂, rfl⟩, rfl⟩ := hq₂
      rw [coeff_mapDomainAlgHom_mk'_setSum_image K c₁,
        coeff_mapDomainAlgHom_mk'_setSum_image K c₂]
      have hz_M : setSum ℂ K * setSum ℂ (N.subgroupOf M : Set M) ∈
          Submodule.span ℂ (setSum ℂ '' 𝒮.superclasses) :=
        hS_alg.2.2 _ (Submodule.subset_span ⟨K, hK, rfl⟩) _
          (setSum_mem_span_of_isSupernormal hNS)
      exact (mem_span_setSum_iff 𝒮.isPartition_superclasses).mp hz_M C hC c₁ hc₁ c₂ hc₂
    · have hdisj := (𝒬.subset_or_disjoint_of_isSupernormal hM𝒬 hL).resolve_left hLM
      have hzero : ∀ q ∈ L,
          (MonoidAlgebra.mapDomainAlgHom ℂ ℂ π (setSum ℂ ((Subtype.val : M → G) '' K))).coeff q =
            0 := fun q hq ↦ by
        classical
        let _ : Fintype K := Fintype.ofFinite K
        rw [← mapDomainAlgHom_subtype_setSum M K, setSum_def ℂ K, map_sum, map_sum,
          MonoidAlgebra.coeff_sum, sum_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
          MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          Subgroup.coe_subtype]
        exact ite_eq_right fun hqm ↦
          Set.disjoint_left.mp hdisj hq ⟨(m : G), m.property, hqm.symm⟩
      rw [hzero q₁ hq₁, hzero q₂ hq₂]
  have hcenter : Submodule.span ℂ (setSum ℂ '' 𝒦_Δ) ≤
      (Subalgebra.center ℂ (MonoidAlgebra ℂ G)).toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨C, ⟨K, hK, rfl⟩ | ⟨L, ⟨hL, _⟩, rfl⟩, rfl⟩
    · exact isConjInvariant_iff_setSum_mem_center.mp h𝒮 K hK
    · change setSum ℂ (π ⁻¹' L) ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G)
      rw [setSum_mem_center_iff]
      have hLc := setSum_mem_center_iff.mp (hQ_alg.1 (Submodule.subset_span ⟨L, hL, rfl⟩))
      intro g hg h
      change π (h * g * h⁻¹) ∈ L
      rw [map_mul, map_mul, map_inv]
      exact hLc (π g) hg (π h)
  have hone : (1 : MonoidAlgebra ℂ G) ∈ Submodule.span ℂ (setSum ℂ '' 𝒦_Δ) := by
    have h1_mem : ({1} : Set G) ∈ 𝒦_Δ :=
      Or.inl ⟨{1}, 𝒮.singleton_one_mem_superclasses, by
        dsimp only
        rw [Set.image_singleton, OneMemClass.coe_one]⟩
    rw [← map_one (MonoidAlgebra.of ℂ G), ← setSum_singleton ℂ (1 : G)]
    exact Submodule.subset_span ⟨{1}, h1_mem, rfl⟩
  have hmap_M : ∀ w ∈ Submodule.span ℂ (setSum ℂ '' 𝒮.superclasses),
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ M.subtype w ∈
        Submodule.span ℂ (setSum ℂ '' 𝒦_Δ) := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨K, hK, rfl⟩ := hz
      rw [mapDomainAlgHom_subtype_setSum]
      exact Submodule.subset_span ⟨Subtype.val '' K, Or.inl ⟨K, hK, rfl⟩, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx₁ hx₂ => rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂
    | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hmul_gen : ∀ C₁ ∈ 𝒦_Δ, ∀ C₂ ∈ 𝒦_Δ,
      setSum ℂ C₁ * setSum ℂ C₂ ∈ Submodule.span ℂ (setSum ℂ '' 𝒦_Δ) := by
    intro C₁ hC₁ C₂ hC₂
    rcases hC₁ with ⟨K₁, hK₁, rfl⟩ | ⟨L₁, ⟨hL₁, _⟩, rfl⟩ <;>
      rcases hC₂ with ⟨K₂, hK₂, rfl⟩ | ⟨L₂, ⟨hL₂, _⟩, rfl⟩
    · rw [← mapDomainAlgHom_subtype_setSum M K₁, ← mapDomainAlgHom_subtype_setSum M K₂, ← map_mul]
      exact hmap_M _ (hS_alg.2.2 _
        (Submodule.subset_span ⟨K₁, hK₁, rfl⟩) _ (Submodule.subset_span ⟨K₂, hK₂, rfl⟩))
    · rw [← pullbackLinear_setSum N L₂, mul_pullbackLinear]
      exact hpull_mem _ (hQ_alg.2.2 _
        (hpush_mem K₁ hK₁) _ (Submodule.subset_span ⟨L₂, hL₂, rfl⟩))
    · have hc := (Subalgebra.mem_center_iff (R := ℂ)).mp
        (hcenter (Submodule.subset_span ⟨Subtype.val '' K₂, Or.inl ⟨K₂, hK₂, rfl⟩, rfl⟩))
        (setSum ℂ (π ⁻¹' L₁))
      rw [hc, ← pullbackLinear_setSum N L₁, mul_pullbackLinear]
      exact hpull_mem _ (hQ_alg.2.2 _
        (hpush_mem K₂ hK₂) _ (Submodule.subset_span ⟨L₁, hL₁, rfl⟩))
    · rw [← pullbackLinear_setSum N L₂, mul_pullbackLinear, mapDomainAlgHom_mk'_setSum_preimage,
        Algebra.smul_mul_assoc]
      exact hpull_mem _ (Submodule.smul_mem _ (Nat.card N : ℂ)
        (hQ_alg.2.2 _
          (Submodule.subset_span ⟨L₁, hL₁, rfl⟩) _ (Submodule.subset_span ⟨L₂, hL₂, rfl⟩)))
  refine ⟨hcenter, hone, fun x hx y hy ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨C₁, hC₁, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem _ hv =>
      obtain ⟨C₂, hC₂, rfl⟩ := hv
      exact hmul_gen C₁ hC₁ C₂ hC₂
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hy₁ hy₂ => rw [mul_add]; exact Submodule.add_mem _ hy₁ hy₂
    | smul c _ _ hy₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy₁
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hx₁ hx₂ => rw [add_mul]; exact Submodule.add_mem _ hx₁ hx₂
  | smul c _ _ hx₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx₁

/-- **Hendrickson's $\Delta$-product** `𝒮 Δ 𝒬` of a `G`-conjugation-invariant supercharacter
theory `𝒮` of `M` and a supercharacter theory `𝒬` of `G ⧸ N` over normal subgroups `N ≤ M` of `G`
satisfying `𝒮`-supernormality of `N.subgroupOf M`, `𝒬`-supernormality of
`M.map (QuotientGroup.mk' N)`, and agreement of `𝒮.deflate` with `𝒬.restrict` on `M / N`. -/
noncomputable def deltaProduct {N M : Subgroup G} [N.Normal] [M.Normal] (hNM : N ≤ M)
    (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant)
    (hNS : 𝒮.IsSupernormal (N.subgroupOf M))
    (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)))
    (hcompat : (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
      𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬) :
    SupercharacterTheory G :=
  (exists_deltaProduct_supercharacterTheory hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat).choose

/-- Superclass partition of `deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat`. -/
@[simp, grind =]
theorem deltaProduct_superclasses {N M : Subgroup G} [N.Normal] [M.Normal] (hNM : N ≤ M)
    (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant)
    (hNS : 𝒮.IsSupernormal (N.subgroupOf M))
    (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)))
    (hcompat : (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
      𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬) :
    (deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat).superclasses =
      ((fun K : Set M ↦ (Subtype.val : M → G) '' K) '' 𝒮.superclasses) ∪
        ((fun L : Set (G ⧸ N) ↦ (QuotientGroup.mk' N) ⁻¹' L) ''
          {L ∈ 𝒬.superclasses | ¬ L ⊆ (M.map (QuotientGroup.mk' N) : Set (G ⧸ N))}) :=
  (exists_deltaProduct_supercharacterTheory hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat).choose_spec

/-- Membership characterization for the superclasses of `deltaProduct`. -/
theorem mem_deltaProduct_superclasses_iff {N M : Subgroup G} [N.Normal] [M.Normal] (hNM : N ≤ M)
    {𝒮 : SupercharacterTheory M} {𝒬 : SupercharacterTheory (G ⧸ N)}
    {h𝒮 : 𝒮.IsConjInvariant}
    {hNS : 𝒮.IsSupernormal (N.subgroupOf M)}
    {hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N))}
    {hcompat : (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
      𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬}
    {C : Set G} :
    C ∈ (deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat).superclasses ↔
      (∃ K ∈ 𝒮.superclasses, (Subtype.val : M → G) '' K = C) ∨
        (∃ L ∈ 𝒬.superclasses, ¬ L ⊆ (M.map (QuotientGroup.mk' N) : Set (G ⧸ N)) ∧
          (QuotientGroup.mk' N) ⁻¹' L = C) := by
  rw [deltaProduct_superclasses]
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, and_assoc]

/-- The upper normal subgroup `M` is supernormal for `deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat`. -/
theorem isSupernormal_right_deltaProduct {N M : Subgroup G} [N.Normal] [M.Normal] (hNM : N ≤ M)
    (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant)
    (hNS : 𝒮.IsSupernormal (N.subgroupOf M))
    (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)))
    (hcompat : (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
      𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬) :
    (deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat).IsSupernormal M := by
  rw [isSupernormal_iff_forall_inter_nonempty_subset]
  intro C hC ⟨g, hgC, hgM⟩
  rcases (mem_deltaProduct_superclasses_iff hNM).mp hC with ⟨K, _, rfl⟩ | ⟨L, hL, hnot, rfl⟩
  · rintro _ ⟨m, _, rfl⟩
    exact m.property
  · have hdisj := (𝒬.subset_or_disjoint_of_isSupernormal hM𝒬 hL).resolve_left hnot
    exact False.elim (Set.disjoint_left.mp hdisj hgC ⟨g, hgM, rfl⟩)

/-- The lower normal subgroup `N` is supernormal for `deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat`. -/
theorem isSupernormal_left_deltaProduct {N M : Subgroup G} [N.Normal] [M.Normal] (hNM : N ≤ M)
    (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant)
    (hNS : 𝒮.IsSupernormal (N.subgroupOf M))
    (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)))
    (hcompat : (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
      𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬) :
    (deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat).IsSupernormal N := by
  rw [isSupernormal_iff_forall_inter_nonempty_subset]
  intro C hC ⟨g, hgC, hgN⟩
  rcases (mem_deltaProduct_superclasses_iff hNM).mp hC with ⟨K, hK, rfl⟩ | ⟨L, hL, hnot, rfl⟩
  · obtain ⟨m, hmK, hmg⟩ := hgC
    have hmN : m ∈ (N.subgroupOf M : Set M) := by
      change (m : G) ∈ N
      rwa [hmg]
    have hK_sub := isSupernormal_iff_forall_inter_nonempty_subset.mp hNS K hK ⟨m, hmK, hmN⟩
    rintro _ ⟨m', hm'K, rfl⟩
    exact hK_sub hm'K
  · have hdisj := (𝒬.subset_or_disjoint_of_isSupernormal hM𝒬 hL).resolve_left hnot
    exact False.elim (Set.disjoint_left.mp hdisj hgC ⟨g, hNM hgN, rfl⟩)

/-- Restricting `deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat` to `M` recovers `𝒮`. -/
@[simp]
theorem restrict_deltaProduct {N M : Subgroup G} [N.Normal] [M.Normal] (hNM : N ≤ M)
    (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant)
    (hNS : 𝒮.IsSupernormal (N.subgroupOf M))
    (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)))
    (hcompat : (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
      𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬)
    (hM : (deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat).IsSupernormal M) :
    (deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat).restrict M hM = 𝒮 := by
  apply ext_superclasses
  rw [restrict_superclasses]
  ext K
  rw [Set.mem_ofPred_eq, mem_deltaProduct_superclasses_iff]
  constructor
  · rintro (⟨K', hK', hEq⟩ | ⟨L, hL, hnot, hEq⟩)
    · exact Set.image_injective.mpr Subtype.val_injective hEq ▸ hK'
    · obtain ⟨q, hq⟩ := 𝒬.nonempty_of_mem_superclasses hL
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      have hg_img : g ∈ (Subtype.val : M → G) '' K := hEq ▸ hq
      obtain ⟨m, _, rfl⟩ := hg_img
      have hdisj := (𝒬.subset_or_disjoint_of_isSupernormal hM𝒬 hL).resolve_left hnot
      exact False.elim (Set.disjoint_left.mp hdisj hq ⟨(m : G), m.property, rfl⟩)
  · intro hK
    exact Or.inl ⟨K, hK, rfl⟩

/-- Deflating `deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat` modulo `N` recovers `𝒬`. -/
@[simp]
theorem deflate_deltaProduct {N M : Subgroup G} [N.Normal] [M.Normal] (hNM : N ≤ M)
    (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant)
    (hNS : 𝒮.IsSupernormal (N.subgroupOf M))
    (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)))
    (hcompat : (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
      𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬)
    (hN : (deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat).IsSupernormal N) :
    (deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat).deflate N hN = 𝒬 := by
  have hcompat_eq := compat_superclasses_eq hNS hM𝒬 hcompat
  apply ext_superclasses
  rw [deflate_superclasses, deltaProduct_superclasses, Set.image_union, ← Set.image_comp,
    ← Set.image_comp]
  have hfirst : ((fun x : Set G ↦ (QuotientGroup.mk' N) '' x) ∘
        fun K : Set M ↦ (Subtype.val : M → G) '' K) '' 𝒮.superclasses =
      {L ∈ 𝒬.superclasses | L ⊆ (M.map (QuotientGroup.mk' N) : Set (G ⧸ N))} :=
    hcompat_eq
  have hsecond : ((fun x : Set G ↦ (QuotientGroup.mk' N) '' x) ∘
        fun L : Set (G ⧸ N) ↦ (QuotientGroup.mk' N) ⁻¹' L) ''
        {L ∈ 𝒬.superclasses | ¬ L ⊆ (M.map (QuotientGroup.mk' N) : Set (G ⧸ N))} =
      {L ∈ 𝒬.superclasses | ¬ L ⊆ (M.map (QuotientGroup.mk' N) : Set (G ⧸ N))} := by
    ext L
    simp only [Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq,
      Set.image_preimage_eq _ (QuotientGroup.mk'_surjective N)]
    exact ⟨fun ⟨_, hL', hEq⟩ ↦ hEq ▸ hL', fun hL ↦ ⟨L, hL, rfl⟩⟩
  rw [hfirst, hsecond]
  ext L
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

/-! ### Star product as the `M = N` specialization -/

private theorem eq_of_subsingleton_group {H : Type*} [Group H] [Subsingleton H]
    (𝒯₁ 𝒯₂ : SupercharacterTheory H) : 𝒯₁ = 𝒯₂ := by
  have hsup : ∀ 𝒯 : SupercharacterTheory H, 𝒯.superclasses = {{1}} := fun 𝒯 ↦ by
    ext C
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hC ↦ ?_, fun hEq ↦ hEq ▸ 𝒯.singleton_one_mem_superclasses⟩
    obtain ⟨x, hx⟩ := 𝒯.nonempty_of_mem_superclasses hC
    exact eq_of_mem_partition_of_mem 𝒯.isPartition_superclasses hC
      𝒯.singleton_one_mem_superclasses (Subsingleton.elim x 1 ▸ hx) (Set.mem_singleton 1)
  exact ext_superclasses ((hsup 𝒯₁).trans (hsup 𝒯₂).symm)

omit [Finite G] in
private theorem map_mk'_self_eq_bot (N : Subgroup G) [N.Normal] :
    N.map (QuotientGroup.mk' N) = ⊥ := by
  ext q
  simp only [Subgroup.mem_map, QuotientGroup.mk'_apply, Subgroup.mem_bot]
  exact ⟨fun ⟨n, hn, hnq⟩ ↦ hnq ▸ (QuotientGroup.eq_one_iff n).mpr hn,
    fun hq ↦ ⟨1, N.one_mem, by rw [hq, QuotientGroup.mk_one]⟩⟩

private theorem starProduct_compat (N : Subgroup G) [N.Normal]
    (𝒮 : SupercharacterTheory N) (𝒬 : SupercharacterTheory (G ⧸ N))
    (hNS : 𝒮.IsSupernormal (N.subgroupOf N))
    (hN𝒬 : 𝒬.IsSupernormal (N.map (QuotientGroup.mk' N))) :
    (𝒮.deflate (N.subgroupOf N) hNS).map (quotientSubgroupOfMulEquiv N N) =
      𝒬.restrict (N.map (QuotientGroup.mk' N)) hN𝒬 := by
  have hsub : Subsingleton (N.map (QuotientGroup.mk' N)) :=
    ⟨fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ by
      have h1 : q₁ = 1 := Subgroup.mem_bot.mp (map_mk'_self_eq_bot N ▸ hq₁)
      have h2 : q₂ = 1 := Subgroup.mem_bot.mp (map_mk'_self_eq_bot N ▸ hq₂)
      exact Subtype.ext (h1.trans h2.symm)⟩
  exact eq_of_subsingleton_group _ _

/-- **Hendrickson's $\ast$-product** `𝒮 ∗_N 𝒬` of a `G`-conjugation-invariant supercharacter
theory `𝒮` of `N ◁ G` and a supercharacter theory `𝒬` of `G ⧸ N`, defined as the `M = N`
specialization of `deltaProduct`. -/
noncomputable def starProduct (N : Subgroup G) [N.Normal]
    (𝒮 : SupercharacterTheory N) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant) : SupercharacterTheory G :=
  deltaProduct (le_refl N) 𝒮 𝒬 h𝒮
    ((Subgroup.subgroupOf_self N).symm ▸ 𝒮.isSupernormal_top)
    ((map_mk'_self_eq_bot N).symm ▸ 𝒬.isSupernormal_bot)
    (starProduct_compat N 𝒮 𝒬 _ _)

private theorem starProduct_eq_deltaProduct (N : Subgroup G) [N.Normal]
    (𝒮 : SupercharacterTheory N) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant) :
    starProduct N 𝒮 𝒬 h𝒮 =
      deltaProduct (le_refl N) 𝒮 𝒬 h𝒮
        ((Subgroup.subgroupOf_self N).symm ▸ 𝒮.isSupernormal_top)
        ((map_mk'_self_eq_bot N).symm ▸ 𝒬.isSupernormal_bot)
        (starProduct_compat N 𝒮 𝒬 _ _) :=
  (rfl)

/-- When `M = N`, `deltaProduct` coincides with `starProduct`. -/
theorem deltaProduct_self_eq_starProduct {N : Subgroup G} [N.Normal] (hNN : N ≤ N)
    (𝒮 : SupercharacterTheory N) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant)
    (hNS : 𝒮.IsSupernormal (N.subgroupOf N))
    (hN𝒬 : 𝒬.IsSupernormal (N.map (QuotientGroup.mk' N)))
    (hcompat : (𝒮.deflate (N.subgroupOf N) hNS).map (quotientSubgroupOfMulEquiv N N) =
      𝒬.restrict (N.map (QuotientGroup.mk' N)) hN𝒬) :
    deltaProduct hNN 𝒮 𝒬 h𝒮 hNS hN𝒬 hcompat = starProduct N 𝒮 𝒬 h𝒮 :=
  (rfl)

/-- Superclass partition of `starProduct N 𝒮 𝒬 h𝒮`. -/
@[simp, grind =]
theorem starProduct_superclasses (N : Subgroup G) [N.Normal]
    (𝒮 : SupercharacterTheory N) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant) :
    (starProduct N 𝒮 𝒬 h𝒮).superclasses =
      ((fun K : Set N ↦ (Subtype.val : N → G) '' K) '' 𝒮.superclasses) ∪
        ((fun L : Set (G ⧸ N) ↦ (QuotientGroup.mk' N) ⁻¹' L) '' (𝒬.superclasses \ {{1}})) := by
  rw [starProduct_eq_deltaProduct, deltaProduct_superclasses]
  congr 2
  have hcoe_bot : (N.map (QuotientGroup.mk' N) : Set (G ⧸ N)) = {1} := by
    rw [map_mk'_self_eq_bot]
    rfl
  rw [hcoe_bot]
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  refine and_congr_right fun hL ↦ not_iff_not.mpr ⟨fun hsub ↦ ?_, fun hEq ↦ hEq ▸ Set.Subset.rfl⟩
  obtain ⟨q, hq⟩ := 𝒬.nonempty_of_mem_superclasses hL
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hsub hq ▸ hq))

/-- Membership characterization for the superclasses of `starProduct`. -/
theorem mem_starProduct_superclasses_iff {N : Subgroup G} [N.Normal]
    {𝒮 : SupercharacterTheory N} {𝒬 : SupercharacterTheory (G ⧸ N)}
    {h𝒮 : 𝒮.IsConjInvariant} {C : Set G} :
    C ∈ (starProduct N 𝒮 𝒬 h𝒮).superclasses ↔
      (∃ K ∈ 𝒮.superclasses, (Subtype.val : N → G) '' K = C) ∨
        (∃ L ∈ 𝒬.superclasses, L ≠ {1} ∧ (QuotientGroup.mk' N) ⁻¹' L = C) := by
  rw [starProduct_superclasses]
  simp only [Set.mem_union, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, and_assoc]

/-- `N` is supernormal for `starProduct N 𝒮 𝒬 h𝒮`. -/
theorem isSupernormal_starProduct (N : Subgroup G) [N.Normal]
    (𝒮 : SupercharacterTheory N) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant) :
    (starProduct N 𝒮 𝒬 h𝒮).IsSupernormal N :=
  isSupernormal_right_deltaProduct (le_refl N) 𝒮 𝒬 h𝒮 _ _ _

/-- Restricting `starProduct N 𝒮 𝒬 h𝒮` to `N` recovers `𝒮`. -/
@[simp]
theorem restrict_starProduct (N : Subgroup G) [N.Normal]
    (𝒮 : SupercharacterTheory N) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant)
    (hN : (starProduct N 𝒮 𝒬 h𝒮).IsSupernormal N) :
    (starProduct N 𝒮 𝒬 h𝒮).restrict N hN = 𝒮 :=
  restrict_deltaProduct (le_refl N) 𝒮 𝒬 h𝒮 _ _ _ hN

/-- Deflating `starProduct N 𝒮 𝒬 h𝒮` modulo `N` recovers `𝒬`. -/
@[simp]
theorem deflate_starProduct (N : Subgroup G) [N.Normal]
    (𝒮 : SupercharacterTheory N) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant)
    (hN : (starProduct N 𝒮 𝒬 h𝒮).IsSupernormal N) :
    (starProduct N 𝒮 𝒬 h𝒮).deflate N hN = 𝒬 :=
  deflate_deltaProduct (le_refl N) 𝒮 𝒬 h𝒮 _ _ _ hN

end DeltaAndStarProduct

section DeltaProductCharacterization

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
private theorem preimage_image_mk'_eq_self_iff {N : Subgroup G} [N.Normal] {K : Set G} :
    (QuotientGroup.mk' N) ⁻¹' ((QuotientGroup.mk' N) '' K) = K ↔
      ∀ x ∈ K, ∀ n ∈ N, x * n ∈ K := by
  constructor
  · intro hEq x hx n hn
    rw [← hEq]
    refine ⟨x, hx, ?_⟩
    simp only [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).mpr hn, mul_one]
  · intro hmul
    refine Set.Subset.antisymm (fun y ⟨x, hx, hxy⟩ ↦ ?_) (Set.subset_preimage_image _ _)
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hxy
    simpa only [mul_inv_cancel_left] using hmul x hx (x⁻¹ * y) hxy

/-- **Superclass-coset characterization of $\Delta$-products**: for a supercharacter theory `𝒯`
of `G` and normal subgroups `N ≤ M` of `G`, `𝒯` arises as `deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat`
for some compatible pair `(𝒮, 𝒬)` if and only if both `N` and `M` are `𝒯`-supernormal and every
superclass `K ∈ 𝒯.superclasses` not contained in `M` is right-invariant under `N` (`K N = K`). -/
theorem exists_eq_deltaProduct_iff (𝒯 : SupercharacterTheory G)
    {N M : Subgroup G} [N.Normal] [M.Normal] (hNM : N ≤ M) :
    (∃ (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N))
        (h𝒮 : 𝒮.IsConjInvariant) (hNS : 𝒮.IsSupernormal (N.subgroupOf M))
        (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)))
        (hcompat :
          (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
            𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬),
        𝒯 = deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat) ↔
      𝒯.IsSupernormal N ∧ 𝒯.IsSupernormal M ∧
        ∀ K ∈ 𝒯.superclasses, ¬ K ⊆ (M : Set G) → ∀ x ∈ K, ∀ n ∈ N, x * n ∈ K := by
  constructor
  · rintro ⟨𝒮, 𝒬, h𝒮, hNS, hM𝒬, hcompat, rfl⟩
    refine ⟨isSupernormal_left_deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat,
      isSupernormal_right_deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat, ?_⟩
    intro C hC hnot x hx n hn
    rcases (mem_deltaProduct_superclasses_iff hNM).mp hC with ⟨K, _, rfl⟩ | ⟨L, _, _, rfl⟩
    · refine False.elim (hnot ?_)
      rintro _ ⟨m, _, rfl⟩
      exact m.property
    · change QuotientGroup.mk' N (x * n) ∈ L
      have hx' : (x : G ⧸ N) ∈ L := hx
      simpa only [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).mpr hn,
        mul_one] using hx'
  · rintro ⟨hNT, hMT, hcoset⟩
    let 𝒮 := 𝒯.restrict M hMT
    let 𝒬 := 𝒯.deflate N hNT
    have h𝒮 : 𝒮.IsConjInvariant := 𝒯.isConjInvariant_restrict M hMT
    have hNS : 𝒮.IsSupernormal (N.subgroupOf M) := by
      rw [isSupernormal_iff_forall_inter_nonempty_subset]
      intro K hK ⟨m, hmK, hmN⟩ m' hm'K
      rw [restrict_superclasses, Set.mem_ofPred_eq] at hK
      exact isSupernormal_iff_forall_inter_nonempty_subset.mp hNT _ hK
        ⟨(m : G), ⟨m, hmK, rfl⟩, hmN⟩ ⟨m', hm'K, rfl⟩
    have hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)) := by
      rw [isSupernormal_iff_forall_inter_nonempty_subset, deflate_superclasses]
      rintro _ ⟨K, hK, rfl⟩ ⟨_, ⟨x, hxK, rfl⟩, hxM_map⟩ _ ⟨y, hyK, rfl⟩
      have hxM : x ∈ (M : Set G) :=
        preimage_mk'_map_of_le hNM ▸ Set.mem_preimage.mpr hxM_map
      have hKM := isSupernormal_iff_forall_inter_nonempty_subset.mp hMT K hK ⟨x, hxK, hxM⟩
      exact ⟨y, hKM hyK, rfl⟩
    have hcompat : (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
        𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬 := by
      apply ext_superclasses
      apply Set.image_injective.mpr (Set.image_injective.mpr
        (Subtype.val_injective (p := (· ∈ M.map (QuotientGroup.mk' N)))))
      ext L
      simp only [Set.mem_image]
      constructor
      · rintro ⟨C_map, hC_map, rfl⟩
        rw [map_superclasses, deflate_superclasses] at hC_map
        obtain ⟨_, ⟨K, hK_res, rfl⟩, rfl⟩ := hC_map
        rw [restrict_superclasses, Set.mem_ofPred_eq] at hK_res
        rw [image_quotientSubgroupOfMulEquiv_image_mk' N M K]
        have hsub : (QuotientGroup.mk' N) '' ((Subtype.val : M → G) '' K) ⊆
            (M.map (QuotientGroup.mk' N) : Set (G ⧸ N)) := by
          rintro _ ⟨_, ⟨m, _, rfl⟩, rfl⟩
          exact ⟨(m : G), m.property, rfl⟩
        refine ⟨(Subtype.val : M.map (QuotientGroup.mk' N) → G ⧸ N) ⁻¹'
          ((QuotientGroup.mk' N) '' ((Subtype.val : M → G) '' K)), ?_,
          Set.image_preimage_eq_iff.mpr fun q hq ↦ ⟨⟨q, hsub hq⟩, rfl⟩⟩
        rw [restrict_superclasses, Set.mem_ofPred_eq,
          Set.image_preimage_eq_iff.mpr fun q hq ↦ ⟨⟨q, hsub hq⟩, rfl⟩, deflate_superclasses]
        exact ⟨Subtype.val '' K, hK_res, rfl⟩
      · rintro ⟨C, hC_res, rfl⟩
        rw [restrict_superclasses, Set.mem_ofPred_eq, deflate_superclasses] at hC_res
        obtain ⟨K₀, hK₀, hK₀_eq⟩ := hC_res
        have hK₀M : K₀ ⊆ (M : Set G) := by
          intro x hx
          have hqx : QuotientGroup.mk' N x ∈
              (Subtype.val : M.map (QuotientGroup.mk' N) → G ⧸ N) '' C :=
            hK₀_eq ▸ ⟨x, hx, rfl⟩
          obtain ⟨q, _, hq⟩ := hqx
          exact preimage_mk'_map_of_le hNM ▸ Set.mem_preimage.mpr (hq ▸ q.property)
        let K : Set M := (Subtype.val : M → G) ⁻¹' K₀
        have hK_img : (Subtype.val : M → G) '' K = K₀ :=
          Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hK₀M hx⟩, rfl⟩
        have hK_mem : K ∈ 𝒮.superclasses := by
          rw [restrict_superclasses, Set.mem_ofPred_eq, hK_img]
          exact hK₀
        refine ⟨quotientSubgroupOfMulEquiv N M ''
          ((QuotientGroup.mk' (N.subgroupOf M)) '' K), ?_, ?_⟩
        · rw [map_superclasses, deflate_superclasses]
          exact ⟨_, ⟨K, hK_mem, rfl⟩, rfl⟩
        · rw [image_quotientSubgroupOfMulEquiv_image_mk' N M K, hK_img]
          exact hK₀_eq
    refine ⟨𝒮, 𝒬, h𝒮, hNS, hM𝒬, hcompat, ?_⟩
    apply ext_superclasses
    rw [deltaProduct_superclasses]
    ext C
    simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hC
      by_cases hCM : C ⊆ (M : Set G)
      · left
        refine ⟨(Subtype.val : M → G) ⁻¹' C, ?_,
          Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hCM hx⟩, rfl⟩⟩
        rw [restrict_superclasses, Set.mem_ofPred_eq,
          Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hCM hx⟩, rfl⟩]
        exact hC
      · right
        refine ⟨(QuotientGroup.mk' N) '' C, ⟨?_, ?_⟩,
          preimage_image_mk'_eq_self_iff.mpr (hcoset C hC hCM)⟩
        · rw [deflate_superclasses]
          exact ⟨C, hC, rfl⟩
        · intro hsub
          exact hCM fun x hx ↦ preimage_mk'_map_of_le hNM ▸ hsub ⟨x, hx, rfl⟩
    · rintro (⟨K, hK, rfl⟩ | ⟨L, ⟨hL, hnot⟩, rfl⟩)
      · rw [restrict_superclasses, Set.mem_ofPred_eq] at hK
        exact hK
      · rw [deflate_superclasses] at hL
        obtain ⟨K, hK, rfl⟩ := hL
        have hKM : ¬ K ⊆ (M : Set G) := fun hsub ↦
          hnot <| by
            rintro _ ⟨x, hx, rfl⟩
            exact ⟨x, hsub hx, rfl⟩
        rw [preimage_image_mk'_eq_self_iff.mpr (hcoset K hK hKM)]
        exact hK

/-- Equivalent quotient preimage-image formulation of
`SupercharacterTheory.exists_eq_deltaProduct_iff`. -/
theorem exists_eq_deltaProduct_iff_preimage_image (𝒯 : SupercharacterTheory G)
    {N M : Subgroup G} [N.Normal] [M.Normal] (hNM : N ≤ M) :
    (∃ (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N))
        (h𝒮 : 𝒮.IsConjInvariant) (hNS : 𝒮.IsSupernormal (N.subgroupOf M))
        (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)))
        (hcompat :
          (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
            𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬),
        𝒯 = deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat) ↔
      𝒯.IsSupernormal N ∧ 𝒯.IsSupernormal M ∧
        ∀ K ∈ 𝒯.superclasses, ¬ K ⊆ (M : Set G) →
          (QuotientGroup.mk' N) ⁻¹' ((QuotientGroup.mk' N) '' K) = K := by
  rw [exists_eq_deltaProduct_iff 𝒯 hNM]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun K _ ↦
    imp_congr_right fun _ ↦ preimage_image_mk'_eq_self_iff.symm

end DeltaProductCharacterization

section CyclicClassificationPredicates

variable {G : Type*} [Group G] [Finite G]

/-- A supercharacter theory `𝒯` of `G` is an **automorphism-orbit theory** if `𝒯 = ofSubgroupAut H`
for some subgroup `H : Subgroup (MulAut G)`. -/
def IsAutomorphismOrbit (𝒯 : SupercharacterTheory G) : Prop :=
  ∃ H : Subgroup (MulAut G), 𝒯 = ofSubgroupAut H

/-- Unfolded characterization of `SupercharacterTheory.IsAutomorphismOrbit`. -/
@[grind =]
theorem isAutomorphismOrbit_iff {𝒯 : SupercharacterTheory G} :
    𝒯.IsAutomorphismOrbit ↔ ∃ H : Subgroup (MulAut G), 𝒯 = ofSubgroupAut H :=
  Iff.rfl

/-- Every `ofSubgroupAut H` is an automorphism-orbit supercharacter theory. -/
@[simp]
theorem isAutomorphismOrbit_ofSubgroupAut (H : Subgroup (MulAut G)) :
    (ofSubgroupAut H).IsAutomorphismOrbit :=
  ⟨H, rfl⟩

/-- The minimal supercharacter theory `minimal G` is an automorphism-orbit theory. -/
@[simp]
theorem isAutomorphismOrbit_minimal :
    (minimal G).IsAutomorphismOrbit :=
  ⟨⊥, ofSubgroupAut_bot.symm⟩

/-- A supercharacter theory `𝒯` of `G` is a **nontrivial direct-product theory** if there exist
nontrivial subgroups `H₁, H₂ : Subgroup G`, a group isomorphism `e : H₁ × H₂ ≃* G`, and
supercharacter theories `𝒯₁ : SupercharacterTheory H₁` and `𝒯₂ : SupercharacterTheory H₂` such that
`𝒯 = (𝒯₁.prod 𝒯₂).map e`. -/
def IsNontrivialDirectProduct (𝒯 : SupercharacterTheory G) : Prop :=
  ∃ (H₁ H₂ : Subgroup G) (_ : Nontrivial H₁) (_ : Nontrivial H₂)
    (e : H₁ × H₂ ≃* G) (𝒯₁ : SupercharacterTheory H₁) (𝒯₂ : SupercharacterTheory H₂),
    𝒯 = (𝒯₁.prod 𝒯₂).map e

/-- Unfolded characterization of `SupercharacterTheory.IsNontrivialDirectProduct`. -/
@[grind =]
theorem isNontrivialDirectProduct_iff {𝒯 : SupercharacterTheory G} :
    𝒯.IsNontrivialDirectProduct ↔
      ∃ (H₁ H₂ : Subgroup G) (_ : Nontrivial H₁) (_ : Nontrivial H₂)
        (e : H₁ × H₂ ≃* G) (𝒯₁ : SupercharacterTheory H₁) (𝒯₂ : SupercharacterTheory H₂),
        𝒯 = (𝒯₁.prod 𝒯₂).map e :=
  Iff.rfl

/-- Any group admitting a nontrivial direct-product supercharacter theory has cardinality `≥ 4`. -/
theorem card_ge_four_of_isNontrivialDirectProduct {𝒯 : SupercharacterTheory G}
    (h𝒯 : 𝒯.IsNontrivialDirectProduct) : 4 ≤ Nat.card G := by
  obtain ⟨H₁, H₂, _, _, e, _, _, _⟩ := h𝒯
  have h1 : 1 < Nat.card H₁ := Finite.one_lt_card
  have h2 : 1 < Nat.card H₂ := Finite.one_lt_card
  have hcard : Nat.card G = Nat.card H₁ * Nat.card H₂ := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_prod]
  nlinarith

/-- A supercharacter theory `𝒯` of `G` is a **nontrivial $\Delta$-product** if there exist normal
subgroups `N ≤ M` of `G` with `N ≠ ⊥` and `M ≠ ⊤` and compatible supercharacter theories `𝒮` of
`M` and `𝒬` of `G ⧸ N` such that `𝒯 = deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat`. -/
def IsNontrivialDeltaProduct (𝒯 : SupercharacterTheory G) : Prop :=
  ∃ (N M : Subgroup G) (_ : N.Normal) (_ : M.Normal) (hNM : N ≤ M) (_ : N ≠ ⊥) (_ : M ≠ ⊤)
    (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N))
    (h𝒮 : 𝒮.IsConjInvariant) (hNS : 𝒮.IsSupernormal (N.subgroupOf M))
    (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)))
    (hcompat :
      (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
        𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬),
    𝒯 = deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat

/-- Unfolded characterization of `SupercharacterTheory.IsNontrivialDeltaProduct`. -/
@[grind =]
theorem isNontrivialDeltaProduct_iff {𝒯 : SupercharacterTheory G} :
    𝒯.IsNontrivialDeltaProduct ↔
      ∃ (N M : Subgroup G) (_ : N.Normal) (_ : M.Normal) (hNM : N ≤ M) (_ : N ≠ ⊥) (_ : M ≠ ⊤)
        (𝒮 : SupercharacterTheory M) (𝒬 : SupercharacterTheory (G ⧸ N))
        (h𝒮 : 𝒮.IsConjInvariant) (hNS : 𝒮.IsSupernormal (N.subgroupOf M))
        (hM𝒬 : 𝒬.IsSupernormal (M.map (QuotientGroup.mk' N)))
        (hcompat :
          (𝒮.deflate (N.subgroupOf M) hNS).map (quotientSubgroupOfMulEquiv N M) =
            𝒬.restrict (M.map (QuotientGroup.mk' N)) hM𝒬),
        𝒯 = deltaProduct hNM 𝒮 𝒬 h𝒮 hNS hM𝒬 hcompat :=
  Iff.rfl

/-- Supernormality characterization of `IsNontrivialDeltaProduct`, eliminating explicit normality
and factor-theory data via `normal_of_isSupernormal` and `exists_eq_deltaProduct_iff`. -/
theorem isNontrivialDeltaProduct_iff_supernormal {𝒯 : SupercharacterTheory G} :
    𝒯.IsNontrivialDeltaProduct ↔
      ∃ (N M : Subgroup G), N ≤ M ∧ N ≠ ⊥ ∧ M ≠ ⊤ ∧
        𝒯.IsSupernormal N ∧ 𝒯.IsSupernormal M ∧
        ∀ K ∈ 𝒯.superclasses, ¬ K ⊆ (M : Set G) → ∀ x ∈ K, ∀ n ∈ N, x * n ∈ K := by
  constructor
  · rintro ⟨N, M, _, _, hNM, hN_bot, hM_top, 𝒮, 𝒬, h𝒮, hNS, hM𝒬, hcompat, h𝒯⟩
    obtain ⟨hNT, hMT, hcoset⟩ :=
      (exists_eq_deltaProduct_iff 𝒯 hNM).mp ⟨𝒮, 𝒬, h𝒮, hNS, hM𝒬, hcompat, h𝒯⟩
    exact ⟨N, M, hNM, hN_bot, hM_top, hNT, hMT, hcoset⟩
  · rintro ⟨N, M, hNM, hN_bot, hM_top, hNT, hMT, hcoset⟩
    have hN_norm : N.Normal := normal_of_isSupernormal hNT
    have hM_norm : M.Normal := normal_of_isSupernormal hMT
    obtain ⟨𝒮, 𝒬, h𝒮, hNS, hM𝒬, hcompat, h𝒯⟩ :=
      (exists_eq_deltaProduct_iff 𝒯 hNM).mpr ⟨hNT, hMT, hcoset⟩
    exact ⟨N, M, hN_norm, hM_norm, hNM, hN_bot, hM_top, 𝒮, 𝒬, h𝒮, hNS, hM𝒬, hcompat, h𝒯⟩

end CyclicClassificationPredicates

section IsomorphismInvarianceAndWitnesses

variable {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
  [Group H₁] [Finite H₁] [Group H₂] [Finite H₂]

/-- Transporting `𝒯₁.prod 𝒯₂` along a product isomorphism `MulEquiv.prodCongr e₁ e₂` agrees with
`(𝒯₁.map e₁).prod (𝒯₂.map e₂)`. -/
@[simp]
theorem map_prodCongr_prod (e₁ : G₁ ≃* H₁) (e₂ : G₂ ≃* H₂)
    (𝒯₁ : SupercharacterTheory G₁) (𝒯₂ : SupercharacterTheory G₂) :
    (𝒯₁.prod 𝒯₂).map (MulEquiv.prodCongr e₁ e₂) = (𝒯₁.map e₁).prod (𝒯₂.map e₂) := by
  apply ext_superclasses
  ext L
  rw [map_superclasses, Set.mem_image, mem_prod_superclasses_iff]
  simp_rw [mem_prod_superclasses_iff, map_superclasses, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨K₁, hK₁, K₂, hK₂, rfl⟩, rfl⟩
    refine ⟨e₁ '' K₁, ⟨K₁, hK₁, rfl⟩, e₂ '' K₂, ⟨K₂, hK₂, rfl⟩, ?_⟩
    ext ⟨y₁, y₂⟩
    simp only [Set.mem_image, Set.mem_prod, Prod.exists, Prod.ext_iff]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h₁, h₂⟩ ↦ ⟨⟨a, ha, h₁⟩, ⟨b, hb, h₂⟩⟩,
      fun ⟨⟨a, ha, h₁⟩, ⟨b, hb, h₂⟩⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h₁, h₂⟩⟩
  · rintro ⟨_, ⟨K₁, hK₁, rfl⟩, _, ⟨K₂, hK₂, rfl⟩, rfl⟩
    refine ⟨K₁ ×ˢ K₂, ⟨K₁, hK₁, K₂, hK₂, rfl⟩, ?_⟩
    ext ⟨y₁, y₂⟩
    simp only [Set.mem_image, Set.mem_prod, Prod.exists, Prod.ext_iff]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h₁, h₂⟩ ↦ ⟨⟨a, ha, h₁⟩, ⟨b, hb, h₂⟩⟩,
      fun ⟨⟨a, ha, h₁⟩, ⟨b, hb, h₂⟩⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h₁, h₂⟩⟩

private theorem isAutomorphismOrbit_map (e : G₁ ≃* G₂) {𝒯 : SupercharacterTheory G₁}
    (h : 𝒯.IsAutomorphismOrbit) : (𝒯.map e).IsAutomorphismOrbit := by
  obtain ⟨H, rfl⟩ := h
  exact ⟨H.map (MulAut.congr e : MulAut G₁ →* MulAut G₂), (ofSubgroupAut_map e H).symm⟩

/-- `IsAutomorphismOrbit` is invariant under transport along a group isomorphism. -/
@[simp]
theorem isAutomorphismOrbit_map_iff (e : G₁ ≃* G₂) (𝒯 : SupercharacterTheory G₁) :
    (𝒯.map e).IsAutomorphismOrbit ↔ 𝒯.IsAutomorphismOrbit :=
  ⟨fun h ↦ by simpa using isAutomorphismOrbit_map e.symm h, isAutomorphismOrbit_map e⟩

private theorem isNontrivialDirectProduct_map (e : G₁ ≃* G₂) {𝒯 : SupercharacterTheory G₁}
    (h : 𝒯.IsNontrivialDirectProduct) : (𝒯.map e).IsNontrivialDirectProduct := by
  obtain ⟨K₁, K₂, hK₁, hK₂, f, 𝒯₁, 𝒯₂, rfl⟩ := h
  let e₁ : K₁ ≃* K₁.map (e : G₁ →* G₂) := e.subgroupMap K₁
  let e₂ : K₂ ≃* K₂.map (e : G₁ →* G₂) := e.subgroupMap K₂
  have hnt₁ : Nontrivial (K₁.map (e : G₁ →* G₂)) := e₁.injective.nontrivial
  have hnt₂ : Nontrivial (K₂.map (e : G₁ →* G₂)) := e₂.injective.nontrivial
  refine ⟨K₁.map (e : G₁ →* G₂), K₂.map (e : G₁ →* G₂), hnt₁, hnt₂,
    (MulEquiv.prodCongr e₁.symm e₂.symm).trans (f.trans e), 𝒯₁.map e₁, 𝒯₂.map e₂, ?_⟩
  rw [← map_prodCongr_prod, ← map_trans, ← map_trans]
  congr 1
  ext ⟨x₁, x₂⟩
  exact (f.trans e).congr_arg
    (Prod.ext (e₁.symm_apply_apply x₁).symm (e₂.symm_apply_apply x₂).symm)

/-- `IsNontrivialDirectProduct` is invariant under transport along a group isomorphism. -/
@[simp]
theorem isNontrivialDirectProduct_map_iff (e : G₁ ≃* G₂) (𝒯 : SupercharacterTheory G₁) :
    (𝒯.map e).IsNontrivialDirectProduct ↔ 𝒯.IsNontrivialDirectProduct :=
  ⟨fun h ↦ by simpa using isNontrivialDirectProduct_map e.symm h,
    isNontrivialDirectProduct_map e⟩

private theorem isNontrivialDeltaProduct_map (e : G₁ ≃* G₂) {𝒯 : SupercharacterTheory G₁}
    (h : 𝒯.IsNontrivialDeltaProduct) : (𝒯.map e).IsNontrivialDeltaProduct := by
  obtain ⟨N, M, hNM, hN_bot, hM_top, hNT, hMT, hcoset⟩ :=
    isNontrivialDeltaProduct_iff_supernormal.mp h
  refine isNontrivialDeltaProduct_iff_supernormal.mpr
    ⟨N.map (e : G₁ →* G₂), M.map (e : G₁ →* G₂), Subgroup.map_mono hNM, ?_, ?_,
      (isSupernormal_map_iff e 𝒯 N).mpr hNT, (isSupernormal_map_iff e 𝒯 M).mpr hMT, ?_⟩
  · intro hbot
    apply hN_bot
    ext x
    simp only [Subgroup.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ N.one_mem⟩
    have hex : e x ∈ (⊥ : Subgroup G₂) := hbot ▸ ⟨x, hx, rfl⟩
    exact e.injective ((Subgroup.mem_bot.mp hex).trans (map_one e).symm)
  · intro htop
    apply hM_top
    ext x
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨y, hyM, hye⟩ := htop.symm ▸ Subgroup.mem_top (e x)
    exact e.injective hye ▸ hyM
  · rw [map_superclasses]
    rintro _ ⟨K, hK, rfl⟩ hnot _ ⟨x, hxK, rfl⟩ _ ⟨n, hnN, rfl⟩
    have hKM : ¬ K ⊆ (M : Set G₁) := fun hsub ↦
      hnot <| by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z, hsub hz, rfl⟩
    exact ⟨x * n, hcoset K hK hKM x hxK n hnN, map_mul e x n⟩

/-- `IsNontrivialDeltaProduct` is invariant under transport along a group isomorphism. -/
@[simp]
theorem isNontrivialDeltaProduct_map_iff (e : G₁ ≃* G₂) (𝒯 : SupercharacterTheory G₁) :
    (𝒯.map e).IsNontrivialDeltaProduct ↔ 𝒯.IsNontrivialDeltaProduct :=
  ⟨fun h ↦ by simpa using isNontrivialDeltaProduct_map e.symm h,
    isNontrivialDeltaProduct_map e⟩

/-- Concrete non-vacuity witness for `IsNontrivialDirectProduct` on the Klein four-group
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
theorem exists_isNontrivialDirectProduct_prod_zmod2 :
    ∃ 𝒯 : SupercharacterTheory (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
      𝒯.IsNontrivialDirectProduct := by
  let A := Multiplicative (ZMod 2)
  have hA_nt : Nontrivial A :=
    ⟨⟨Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2), by decide⟩⟩
  let K₁ : Subgroup (A × A) := MonoidHom.range (MonoidHom.inl A A)
  let K₂ : Subgroup (A × A) := MonoidHom.range (MonoidHom.inr A A)
  let e₁ : A ≃* K₁ := MulEquiv.ofBijective (MonoidHom.inl A A).rangeRestrict
    ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).1,
     fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  let e₂ : A ≃* K₂ := MulEquiv.ofBijective (MonoidHom.inr A A).rangeRestrict
    ⟨fun _ _ h ↦ (Prod.ext_iff.mp (congrArg Subtype.val h)).2,
     fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩
  have hK₁_nt : Nontrivial K₁ := e₁.injective.nontrivial
  have hK₂_nt : Nontrivial K₂ := e₂.injective.nontrivial
  let e : K₁ × K₂ ≃* A × A := MulEquiv.prodCongr e₁.symm e₂.symm
  exact ⟨((minimal K₁).prod (minimal K₂)).map e, K₁, K₂, hK₁_nt, hK₂_nt, e,
    minimal K₁, minimal K₂, rfl⟩

/-- Concrete non-vacuity witness for `IsNontrivialDeltaProduct` on the cyclic group of order `4`
`Multiplicative (ZMod 4)`. -/
theorem exists_isNontrivialDeltaProduct_zmod4 :
    ∃ 𝒯 : SupercharacterTheory (Multiplicative (ZMod 4)),
      𝒯.IsNontrivialDeltaProduct := by
  let C₄ := Multiplicative (ZMod 4)
  let N : Subgroup C₄ := MonoidHom.ker (powMonoidHom 2 : C₄ →* C₄)
  have hN_bot : N ≠ ⊥ := by
    intro h
    have hmem : Multiplicative.ofAdd (2 : ZMod 4) ∈ N := by decide
    rw [h, Subgroup.mem_bot] at hmem
    exact (by decide : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1) hmem
  have hN_top : N ≠ ⊤ := by
    intro h
    have hmem : Multiplicative.ofAdd (1 : ZMod 4) ∈ (⊤ : Subgroup C₄) := Subgroup.mem_top _
    rw [← h] at hmem
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 4) ∉
      MonoidHom.ker (powMonoidHom 2 : C₄ →* C₄)) hmem
  let h𝒮 : (minimal N).IsConjInvariant := isConjInvariant_of_commGroup (minimal N)
  refine ⟨starProduct N (minimal N) (minimal (C₄ ⧸ N)) h𝒮,
    N, N, inferInstance, inferInstance, le_rfl, hN_bot, hN_top,
    minimal N, minimal (C₄ ⧸ N), h𝒮,
    (Subgroup.subgroupOf_self N).symm ▸ (minimal N).isSupernormal_top,
    (map_mk'_self_eq_bot N).symm ▸ (minimal (C₄ ⧸ N)).isSupernormal_bot,
    starProduct_compat N (minimal N) (minimal (C₄ ⧸ N)) _ _, rfl⟩

end IsomorphismInvarianceAndWitnesses

end SupercharacterTheory

end PaperLib.RepresentationTheory.Rep.Supercharacter
