module

public import PaperLib.Topology.DomainTopology.CoSober
public import PaperLib.Topology.DomainTopology.WeaklyHausdorff

/-!
# Stably Compact Spaces, $k_1$-Hausdorff Separation, and Co-Sobriety

This module defines stably compact spaces (`TopologicalSpace.IsStablyCompactSpace`: compact,
locally compact, coherent, and sober $T_0$-spaces) and $k_1$-Hausdorff spaces
(`TopologicalSpace.IsK1HausdorffSpace`: spaces in which every compact subspace is Hausdorff),
together with:
- weak Hausdorffness (`WeaklyHausdorffSpace`) of locally compact coherent sober spaces;
- co-sobriety (`CoSoberSpace`) of every locally compact coherent $T_0$-space
  (Zhao–He–Wang, Proposition 4.7) and hence of every stably compact space;
- the separation hierarchy $T_2 \Longrightarrow k_1\text{-}T_2 \Longrightarrow \mathrm{KC}
  \Longrightarrow T_1$ (Clontz–Williams); and
- nontrivial positive and negative benchmark witnesses on `Set.Icc (0 : ℝ) 1`, `ℝ`,
  `CocountableSetNat`, and `CofiniteTopology ℕ`.

## Main declarations

- `TopologicalSpace.IsStablyCompactSpace`, `TopologicalSpace.isStablyCompactSpace_iff`,
  `TopologicalSpace.IsStablyCompactSpace.of_compactSpace_t2Space`,
  `Homeomorph.isStablyCompactSpace`, `Homeomorph.isStablyCompactSpace_iff`:
  stably compact spaces and invariance under homeomorphism.
- `TopologicalSpace.WeaklyHausdorffSpace.of_locallyCompact_coherent_sober`,
  `TopologicalSpace.IsStablyCompactSpace.instWeaklyHausdorffSpace`:
  weak Hausdorff separation for locally compact coherent sober spaces.
- `TopologicalSpace.CoSoberSpace.of_locallyCompactSpace_isCoherentSpace`,
  `TopologicalSpace.IsStablyCompactSpace.instCoSoberSpace`:
  co-sobriety of locally compact coherent $T_0$-spaces and stably compact spaces.
- `TopologicalSpace.IsK1HausdorffSpace`, `TopologicalSpace.isK1HausdorffSpace_iff`,
  `TopologicalSpace.IsK1HausdorffSpace.of_t2Space`,
  `TopologicalSpace.IsK1HausdorffSpace.kcSpace`, `Homeomorph.isK1HausdorffSpace`,
  `Homeomorph.isK1HausdorffSpace_iff`: $k_1$-Hausdorff separation and its implications.
- `TopologicalSpace.isStablyCompactSpace_unit_interval`,
  `TopologicalSpace.not_isStablyCompactSpace_real`,
  `TopologicalSpace.isK1HausdorffSpace_cocountableSetNat`,
  `TopologicalSpace.not_isK1HausdorffSpace_cofinite_nat`: nontrivial separating witnesses.

## References

* Wei Ji, Xiaoquan Xu, *Compact localization and co-sobriety of Smyth power spaces*,
  arXiv:2610.14446 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

namespace TopologicalSpace

/-! ### 1. Stably Compact Spaces -/

section StablyCompact

/-- A topological space $X$ is *stably compact* if it is $T_0$, compact, locally compact,
coherent, and sober (`QuasiSober`). -/
class IsStablyCompactSpace (X : Type*) [TopologicalSpace X] : Prop extends
    T0Space X, CompactSpace X, LocallyCompactSpace X, IsCoherentSpace X, QuasiSober X

/-- Unfolding equivalence for `TopologicalSpace.IsStablyCompactSpace`. -/
@[simp, grind =]
theorem isStablyCompactSpace_iff (X : Type*) [TopologicalSpace X] :
    IsStablyCompactSpace X ↔
      T0Space X ∧ CompactSpace X ∧ LocallyCompactSpace X ∧ IsCoherentSpace X ∧ QuasiSober X :=
  ⟨fun h ↦ ⟨h.toT0Space, h.toCompactSpace, h.toLocallyCompactSpace,
    h.toIsCoherentSpace, h.toQuasiSober⟩,
   fun ⟨_, _, _, _, _⟩ ↦ ⟨⟩⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every compact Hausdorff space is stably compact. -/
theorem IsStablyCompactSpace.of_compactSpace_t2Space [CompactSpace X] [T2Space X] :
    IsStablyCompactSpace X where
  toIsCoherentSpace := IsCoherentSpace.of_t2Space

/-- Homeomorphisms transport `TopologicalSpace.IsStablyCompactSpace`. -/
theorem _root_.Homeomorph.isStablyCompactSpace [IsStablyCompactSpace X] (e : X ≃ₜ Y) :
    IsStablyCompactSpace Y where
  toT0Space := e.t0Space
  toCompactSpace := e.compactSpace
  toLocallyCompactSpace := e.symm.isClosedEmbedding.locallyCompactSpace
  toIsCoherentSpace := IsCoherentSpace.homeomorph e
  toQuasiSober := e.symm.isClosedEmbedding.quasiSober

/-- Homeomorphic spaces simultaneously satisfy or fail `TopologicalSpace.IsStablyCompactSpace`. -/
theorem _root_.Homeomorph.isStablyCompactSpace_iff (e : X ≃ₜ Y) :
    IsStablyCompactSpace X ↔ IsStablyCompactSpace Y :=
  ⟨fun _ ↦ e.isStablyCompactSpace, fun _ ↦ e.symm.isStablyCompactSpace⟩

private lemma exists_isCompactSaturated_open_superset_of_isCompact
    [LocallyCompactSpace X] {Q : Set X} (hQ : IsCompact Q) {W : Set X} (hW : IsOpen W)
    (hQW : Q ⊆ W) :
    ∃ K U : Set X, IsCompactSaturated K ∧ IsOpen U ∧ Q ⊆ U ∧ U ⊆ K ∧ K ⊆ W := by
  classical
  have hex : ∀ x ∈ Q, ∃ V N : Set X, IsOpen V ∧ x ∈ V ∧ IsCompact N ∧ V ⊆ N ∧ N ⊆ W := by
    intro x hx
    obtain ⟨N, hN_mem, hNW, hNc⟩ := local_compact_nhds (hW.mem_nhds (hQW hx))
    obtain ⟨V, hVN, hVo, hxV⟩ := mem_nhds_iff.mp hN_mem
    exact ⟨V, N, hVo, hxV, hNc, hVN, hNW⟩
  choose V N hVo hxV hNc hVN hNW using hex
  have hQcov : Q ⊆ ⋃ x : Q, V x.val x.property := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV x hx⟩
  obtain ⟨s, hs⟩ := hQ.elim_finite_subcover (fun x : Q ↦ V x.val x.property)
    (fun x ↦ hVo x.val x.property) hQcov
  refine ⟨nhdsKer (⋃ x ∈ s, N x.val x.property), ⋃ x ∈ s, V x.val x.property, ?_, ?_, hs, ?_, ?_⟩
  · exact (s.isCompact_biUnion fun x _ ↦ hNc x.val x.property).isCompactSaturated_nhdsKer
  · exact isOpen_biUnion fun x _ ↦ hVo x.val x.property
  · exact (iUnion₂_mono fun (x : Q) _ ↦ hVN x.val x.property).trans subset_nhdsKer
  · exact hW.nhdsKer_subset.mpr (iUnion₂_subset fun (x : Q) _ ↦ hNW x.val x.property)

private lemma isCompactSaturated_subset_compl_closure_singleton
    {Q : Set X} (hQ : IsCompactSaturated Q) {x : X} (hxQ : x ∉ Q) :
    Q ⊆ (closure ({x} : Set X))ᶜ := by
  intro y hy hycl
  exact hxQ (hQ.stableUnderGeneralization (specializes_iff_mem_closure.mpr hycl) hy)

/-- Every locally compact, coherent, sober space is weakly Hausdorff (`WeaklyHausdorffSpace`):
any two compact saturated subsets whose intersection lies in an open set $W$ admit open
supersets $U, V$ with $U \cap V \subseteq W$. -/
theorem WeaklyHausdorffSpace.of_locallyCompact_coherent_sober
    [LocallyCompactSpace X] [IsCoherentSpace X] [QuasiSober X] :
    WeaklyHausdorffSpace X := by
  have hwf : IsWellFilteredSpace X := IsWellFilteredSpace.of_quasiSober
  refine ⟨fun Q₁ Q₂ W hQ₁ hQ₂ hW hsub ↦ ?_⟩
  let 𝒩₁ : Set (Set X) := {K : Set X | IsCompactSaturated K ∧ ∃ U, IsOpen U ∧ Q₁ ⊆ U ∧ U ⊆ K}
  let 𝒩₂ : Set (Set X) := {K : Set X | IsCompactSaturated K ∧ ∃ V, IsOpen V ∧ Q₂ ⊆ V ∧ V ⊆ K}
  let ℱ : Set (Set X) := {K : Set X | ∃ K₁ ∈ 𝒩₁, ∃ K₂ ∈ 𝒩₂, K = K₁ ∩ K₂}
  obtain ⟨K₁₀, U₀, hK₁₀, hU₀, hQ₁U₀, hU₀K₁₀, _⟩ :=
    exists_isCompactSaturated_open_superset_of_isCompact hQ₁.isCompact isOpen_univ (subset_univ _)
  obtain ⟨K₂₀, V₀, hK₂₀, hV₀, hQ₂V₀, hV₀K₂₀, _⟩ :=
    exists_isCompactSaturated_open_superset_of_isCompact hQ₂.isCompact isOpen_univ (subset_univ _)
  have hℱne : ℱ.Nonempty := ⟨K₁₀ ∩ K₂₀, K₁₀, ⟨hK₁₀, U₀, hU₀, hQ₁U₀, hU₀K₁₀⟩,
    K₂₀, ⟨hK₂₀, V₀, hV₀, hQ₂V₀, hV₀K₂₀⟩, rfl⟩
  have hℱdir : DirectedOn (· ⊇ ·) ℱ := by
    rintro _ ⟨A₁, ⟨hA₁, UA, hUA, hQ₁UA, hUAA₁⟩, A₂, ⟨hA₂, VA, hVA, hQ₂VA, hVAA₂⟩, rfl⟩
      _ ⟨B₁, ⟨hB₁, UB, hUB, hQ₁UB, hUBB₁⟩, B₂, ⟨hB₂, VB, hVB, hQ₂VB, hVBB₂⟩, rfl⟩
    refine ⟨(A₁ ∩ B₁) ∩ (A₂ ∩ B₂), ⟨A₁ ∩ B₁, ⟨hA₁.inter hB₁, UA ∩ UB, hUA.inter hUB,
      subset_inter hQ₁UA hQ₁UB, inter_subset_inter hUAA₁ hUBB₁⟩, A₂ ∩ B₂,
      ⟨hA₂.inter hB₂, VA ∩ VB, hVA.inter hVB, subset_inter hQ₂VA hQ₂VB,
        inter_subset_inter hVAA₂ hVBB₂⟩, rfl⟩, ?_, ?_⟩
    · intro x hx
      exact ⟨hx.1.1, hx.2.1⟩
    · intro x hx
      exact ⟨hx.1.2, hx.2.2⟩
  have hℱcs : ∀ K ∈ ℱ, IsCompactSaturated K := by
    rintro _ ⟨K₁, hK₁, K₂, hK₂, rfl⟩
    exact hK₁.1.inter hK₂.1
  have hsInter_sub : ⋂₀ ℱ ⊆ Q₁ ∩ Q₂ := by
    intro x hx
    rw [mem_sInter] at hx
    refine ⟨?_, ?_⟩
    · by_contra hxQ₁
      obtain ⟨K₁, U₁, hK₁, hU₁, hQ₁U₁, hU₁K₁, hK₁_compl⟩ :=
        exists_isCompactSaturated_open_superset_of_isCompact hQ₁.isCompact
          isClosed_closure.isOpen_compl
          (isCompactSaturated_subset_compl_closure_singleton hQ₁ hxQ₁)
      have hx_mem := hx (K₁ ∩ K₂₀) ⟨K₁, ⟨hK₁, U₁, hU₁, hQ₁U₁, hU₁K₁⟩,
        K₂₀, ⟨hK₂₀, V₀, hV₀, hQ₂V₀, hV₀K₂₀⟩, rfl⟩
      exact hK₁_compl hx_mem.1 (subset_closure (mem_singleton x))
    · by_contra hxQ₂
      obtain ⟨K₂, V₂, hK₂, hV₂, hQ₂V₂, hV₂K₂, hK₂_compl⟩ :=
        exists_isCompactSaturated_open_superset_of_isCompact hQ₂.isCompact
          isClosed_closure.isOpen_compl
          (isCompactSaturated_subset_compl_closure_singleton hQ₂ hxQ₂)
      have hx_mem := hx (K₁₀ ∩ K₂) ⟨K₁₀, ⟨hK₁₀, U₀, hU₀, hQ₁U₀, hU₀K₁₀⟩,
        K₂, ⟨hK₂, V₂, hV₂, hQ₂V₂, hV₂K₂⟩, rfl⟩
      exact hK₂_compl hx_mem.2 (subset_closure (mem_singleton x))
  obtain ⟨_, ⟨K₁, ⟨_, U, hU, hQ₁U, hUK₁⟩, K₂, ⟨_, V, hV, hQ₂V, hVK₂⟩, rfl⟩, hKsub⟩ :=
    (isWellFilteredSpace_iff X).mp hwf ⟨hℱne, hℱdir⟩ hℱcs hW (hsInter_sub.trans hsub)
  exact ⟨U, V, hU, hV, hQ₁U, hQ₂V, (inter_subset_inter hUK₁ hVK₂).trans hKsub⟩

/-- Every stably compact space is weakly Hausdorff (`WeaklyHausdorffSpace`). -/
instance (priority := 100) IsStablyCompactSpace.instWeaklyHausdorffSpace [IsStablyCompactSpace X] :
    WeaklyHausdorffSpace X :=
  WeaklyHausdorffSpace.of_locallyCompact_coherent_sober

private lemma eq_or_mem_of_isKIrreducible_biUnion_finset {ι : Type*}
    {G : Set X} (hG : IsKIrreducible G) {s : Finset ι} {F : ι → Set X}
    (hF : ∀ i ∈ s, F i ∈ nonemptyCompactSaturateds X) (heq : G = ⋃ i ∈ s, F i) :
    ∃ i ∈ s, G = F i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at heq
    exact absurd heq hG.nonempty.ne_empty
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert] at heq
    by_cases hs : s.Nonempty
    · have hrest : (⋃ i ∈ s, F i) ∈ nonemptyCompactSaturateds X := by
        obtain ⟨b, hb⟩ := hs
        refine ⟨(hF b (Finset.mem_insert_of_mem hb)).1.mono (subset_biUnion_of_mem hb), ?_⟩
        refine ⟨s.isCompact_biUnion fun i hi ↦
          (hF i (Finset.mem_insert_of_mem hi)).2.isCompact, ?_⟩
        exact stableUnderGeneralization_iUnion _ fun i ↦
          stableUnderGeneralization_iUnion _ fun hi ↦
            (hF i (Finset.mem_insert_of_mem hi)).2.stableUnderGeneralization
      rcases hG.2 (hF a (Finset.mem_insert_self a s)) hrest heq with hGa | hGs
      · exact ⟨a, Finset.mem_insert_self a s, hGa⟩
      · obtain ⟨i, his, hGi⟩ := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) hGs
        exact ⟨i, Finset.mem_insert_of_mem his, hGi⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at heq
      exact ⟨a, Finset.mem_insert_self a ∅, heq⟩

/-- Every locally compact coherent $T_0$-space is co-sober (Zhao–He–Wang, Proposition 4.7). -/
theorem CoSoberSpace.of_locallyCompactSpace_isCoherentSpace
    [T0Space X] [LocallyCompactSpace X] [IsCoherentSpace X] :
    CoSoberSpace X := by
  classical
  refine ⟨fun G hG ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hhex : ∀ x : G, ∃ K V : Set X,
      IsCompactSaturated K ∧ IsOpen V ∧ x.val ∈ V ∧ V ⊆ K ∧ ∃ y ∈ G, y ∉ K := by
    intro x
    have hneq : G ≠ nhdsKer ({x.val} : Set X) := hno x.val
    have hsub_ker : nhdsKer ({x.val} : Set X) ⊆ G :=
      PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_singleton_subset
        hG.isCompactSaturated.stableUnderGeneralization x.property
    obtain ⟨y, hyG, hy_not_ker⟩ : ∃ y ∈ G, y ∉ nhdsKer ({x.val} : Set X) := by
      by_contra hall
      push Not at hall
      exact hneq (Subset.antisymm hall hsub_ker)
    have hsub_compl : nhdsKer ({x.val} : Set X) ⊆ (closure ({y} : Set X))ᶜ := by
      intro z hz hzcl
      have hyz : y ⤳ z := specializes_iff_mem_closure.mpr hzcl
      exact hy_not_ker (mem_nhdsKer_iff_specializes.mpr
        ⟨x.val, mem_singleton x.val, hyz.trans (mem_nhdsKer_singleton.mp hz)⟩)
    obtain ⟨K, V, hK, hV, hkerV, hVK, hK_compl⟩ :=
      exists_isCompactSaturated_open_superset_of_isCompact
        (isCompactSaturated_nhdsKer_singleton x.val).isCompact
        isClosed_closure.isOpen_compl hsub_compl
    have hxV : x.val ∈ V := hkerV (subset_nhdsKer (mem_singleton x.val))
    have hy_not_K : y ∉ K := fun hyK ↦ hK_compl hyK (subset_closure (mem_singleton y))
    exact ⟨K, V, hK, hV, hxV, hVK, y, hyG, hy_not_K⟩
  choose K V hK hV hxV hVK y hyG hy_not_K using hhex
  have hGcov : G ⊆ ⋃ x : G, V x := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hG.isCompact.elim_finite_subcover V hV hGcov
  have hGeq : G = ⋃ x ∈ s, (G ∩ K x) := by
    refine Subset.antisymm (fun z hz ↦ ?_) (iUnion₂_subset fun x _ ↦ inter_subset_left)
    obtain ⟨x, hxs, hzV⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_biUnion hxs ⟨hz, hVK x hzV⟩
  have hmem : ∀ x ∈ s, (G ∩ K x) ∈ nonemptyCompactSaturateds X := by
    intro x _
    exact ⟨⟨x.val, x.property, hVK x (hxV x)⟩, hG.isCompactSaturated.inter (hK x)⟩
  obtain ⟨x, _, hGx⟩ := eq_or_mem_of_isKIrreducible_biUnion_finset hG hmem hGeq
  have hy_in : y x ∈ G ∩ K x := hGx ▸ hyG x
  exact hy_not_K x hy_in.2

/-- Every stably compact space is co-sober. -/
instance (priority := 100) IsStablyCompactSpace.instCoSoberSpace [IsStablyCompactSpace X] :
    CoSoberSpace X :=
  CoSoberSpace.of_locallyCompactSpace_isCoherentSpace

end StablyCompact

/-! ### 2. $k_1$-Hausdorff Separation -/

section K1Hausdorff

/-- A topological space $X$ is *$k_1$-Hausdorff* ($k_1\text{-}T_2$) if every compact subspace of
$X$ is Hausdorff. -/
class IsK1HausdorffSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every compact subspace of $X$ is a $T_2$ space. -/
  t2Space_of_isCompact : ∀ ⦃K : Set X⦄, IsCompact K → T2Space K

/-- Unfolding equivalence for `TopologicalSpace.IsK1HausdorffSpace`. -/
@[simp, grind =]
theorem isK1HausdorffSpace_iff (X : Type*) [TopologicalSpace X] :
    IsK1HausdorffSpace X ↔ ∀ ⦃K : Set X⦄, IsCompact K → T2Space K :=
  ⟨fun h ↦ h.t2Space_of_isCompact, fun h ↦ ⟨h⟩⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every Hausdorff ($T_2$) space is $k_1$-Hausdorff. -/
instance (priority := 100) IsK1HausdorffSpace.of_t2Space [T2Space X] : IsK1HausdorffSpace X where
  t2Space_of_isCompact _ := inferInstance

/-- Every $k_1$-Hausdorff space is a $\mathrm{KC}$-space (every compact subset is closed;
Clontz–Williams), and hence also a $\mathrm{US}$-space and a $T_1$-space. -/
instance (priority := 100) IsK1HausdorffSpace.kcSpace [IsK1HausdorffSpace X] : KCSpace X where
  isClosed_of_isCompact {K} hK := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hS : IsCompact (K ∪ {x}) := hK.union isCompact_singleton
    have ht2 : T2Space (K ∪ {x} : Set X) := IsK1HausdorffSpace.t2Space_of_isCompact hS
    let KS : Set (K ∪ {x} : Set X) := (↑) ⁻¹' K
    have hKS_comp : IsCompact KS := by
      rw [IsInducing.subtypeVal.isCompact_iff]
      have himg : ((↑) '' KS : Set X) = K := by
        ext y
        simp only [KS, mem_image, mem_preimage, Subtype.exists, mem_union, mem_singleton_iff,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hyK⟩ ↦ hyK, fun hyK ↦ ⟨Or.inl hyK, hyK⟩⟩
      rw [himg]
      exact hK
    have hKS_closed : IsClosed KS := @IsCompact.isClosed _ _ ht2 _ hKS_comp
    have hopenS : IsOpen KSᶜ := hKS_closed.isOpen_compl
    rw [isOpen_induced_iff] at hopenS
    obtain ⟨U, hUo, hUeq⟩ := hopenS
    have hxU : x ∈ U := by
      have hx_mem : (⟨x, Or.inr rfl⟩ : (K ∪ {x} : Set X)) ∈ KSᶜ := hx
      rw [← hUeq] at hx_mem
      exact hx_mem
    refine Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hyU hyK ↦ ?_
    have hy_pre : (⟨y, Or.inl hyK⟩ : (K ∪ {x} : Set X)) ∈ (↑) ⁻¹' U := hyU
    rw [hUeq] at hy_pre
    exact hy_pre hyK

/-- Homeomorphisms transport `TopologicalSpace.IsK1HausdorffSpace`. -/
theorem _root_.Homeomorph.isK1HausdorffSpace [IsK1HausdorffSpace X] (e : X ≃ₜ Y) :
    IsK1HausdorffSpace Y where
  t2Space_of_isCompact {K} hK := by
    have hpre : IsCompact (e ⁻¹' K) := e.isCompact_preimage.mpr hK
    have ht2 : T2Space (e ⁻¹' K : Set X) := IsK1HausdorffSpace.t2Space_of_isCompact hpre
    let eK : (e ⁻¹' K : Set X) ≃ₜ K :=
      { toFun := fun x ↦ ⟨e x.val, x.property⟩
        invFun := fun y ↦ ⟨e.symm y.val, by simp⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
        continuous_toFun :=
            (e.continuous.comp continuous_subtypeVal).subtype_mk (fun x ↦ x.property)
        continuous_invFun :=
          (e.symm.continuous.comp continuous_subtypeVal).subtype_mk (fun y ↦ by simp) }
    exact @Homeomorph.t2Space _ _ _ _ ht2 eK

/-- Homeomorphic spaces simultaneously satisfy or fail `TopologicalSpace.IsK1HausdorffSpace`. -/
theorem _root_.Homeomorph.isK1HausdorffSpace_iff (e : X ≃ₜ Y) :
    IsK1HausdorffSpace X ↔ IsK1HausdorffSpace Y :=
  ⟨fun _ ↦ e.isK1HausdorffSpace, fun _ ↦ e.symm.isK1HausdorffSpace⟩

end K1Hausdorff

/-! ### 3. Nontrivial Separating Witnesses -/

section Examples

/-- The compact unit interval `[0, 1] ⊆ ℝ` is stably compact. -/
theorem isStablyCompactSpace_unit_interval : IsStablyCompactSpace (Set.Icc (0 : ℝ) 1) :=
  IsStablyCompactSpace.of_compactSpace_t2Space

/-- `ℝ` is not stably compact because it is not compact. -/
theorem not_isStablyCompactSpace_real : ¬ IsStablyCompactSpace ℝ := by
  intro h
  have : CompactSpace ℝ := h.toCompactSpace
  have hcov : (Set.univ : Set ℝ) ⊆ ⋃ n : ℕ, Set.Ioo (-(n : ℝ)) n := by
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n, abs_lt.mp hn⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℕ ↦ Set.Ioo (-(n : ℝ)) n) (fun _ ↦ isOpen_Ioo) hcov
  let M : ℕ := t.sup id
  obtain ⟨n, hnt, hmem⟩ := mem_iUnion₂.mp (ht (mem_univ ((M : ℝ) + 1)))
  have hle : (n : ℝ) ≤ M := Nat.cast_le.mpr (Finset.le_sup (f := id) hnt)
  exact not_lt_of_ge (hle.trans (le_add_of_nonneg_right zero_le_one)) hmem.2

/-- The uncountable co-countable space `CocountableSetNat` is $k_1$-Hausdorff (every compact subset
is finite and discrete). -/
theorem isK1HausdorffSpace_cocountableSetNat : IsK1HausdorffSpace CocountableSetNat where
  t2Space_of_isCompact {K} hK := by
    have hfin : K.Finite := isCompact_cocountableSetNat_iff_finite.mp hK
    have : Finite K := hfin.to_subtype
    have : DiscreteTopology K :=
      DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton
    exact inferInstance

/-- `CofiniteTopology ℕ` is not $k_1$-Hausdorff because it is compact and not Hausdorff. -/
theorem not_isK1HausdorffSpace_cofinite_nat : ¬ IsK1HausdorffSpace (CofiniteTopology ℕ) := by
  intro h
  have : CompactSpace (CofiniteTopology ℕ) := compactSpace_cofinite_nat
  have ht2 : T2Space (Set.univ : Set (CofiniteTopology ℕ)) :=
    h.t2Space_of_isCompact isCompact_univ
  have hfull : T2Space (CofiniteTopology ℕ) :=
    @Homeomorph.t2Space _ _ _ _ ht2 (Homeomorph.Set.univ (CofiniteTopology ℕ))
  exact not_kcSpace_cofinite_nat (@instKCSpaceOfT2Space _ _ hfull)

end Examples

end TopologicalSpace
