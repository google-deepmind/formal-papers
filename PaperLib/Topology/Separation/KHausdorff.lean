module

public import PaperLib.SetTheory.Ordinal.Compactification
public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Convenient.WeakHausdorff
public import PaperLib.Topology.DomainTopology.CoSober
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace

import Mathlib.Topology.WithTopology

/-!
# $k_1$-Hausdorff, $k_2$-Hausdorff, Anticompact, and Hyperconnected Spaces

This module develops compactly tested separation properties lying between Hausdorff ($T_2$) and the
$\mathrm{KC}$ and $\mathrm{US}$ separation axioms:

1. **$k_1$-closed subsets and $k_1$-Hausdorff spaces (`TopologicalSpace.IsK1Closed`,
   `TopologicalSpace.K1HausdorffSpace`)**: subsets whose trace on every compact subset is closed,
   spaces whose compact subsets are Hausdorff, Lawson--Madison's diagonal characterization
   (`TopologicalSpace.k1HausdorffSpace_iff_isK1Closed_diagonal`), the implication
   `K1HausdorffSpace → KCSpace`, pullback along continuous injections and embeddings, and
   homeomorphism invariance (`Homeomorph.k1HausdorffSpace_iff`).
2. **Anticompact and hyperconnected spaces (`TopologicalSpace.IsAnticompactSpace`,
   `TopologicalSpace.IsHyperconnectedSpace`)**: spaces whose compact subsets are finite, $T_1$
   anticompact sufficiency for $k_1$-Hausdorffness, equivalence between hyperconnectedness,
   preirreducibility, and anti-Hausdorffness, failure of $T_2$ on nontrivial hyperconnected spaces,
   and cocountable topology instances on `WithTopology α (cocountableTopology α)`.
3. **$k_2$-Hausdorff spaces (`TopologicalSpace.UK2HausdorffSpace`,
   `TopologicalSpace.K2HausdorffSpace`)**: spaces whose diagonal is $k$-closed relative to
   `CompHaus.{u}`, Rezk's open-image separation equivalence
   (`TopologicalSpace.uK2HausdorffSpace_iff_rezk`), hierarchy implications
   `UWeakHausdorffSpace → UK2HausdorffSpace → USSpace` and `K1HausdorffSpace → UK2HausdorffSpace`,
   and permanence under embeddings and homeomorphisms.
4. **Alexandroff one-point compactification separation theorems for $\mathrm{KC}$-spaces**:
   Wilansky's theorem (`TopologicalSpace.KCSpace.onePoint_usSpace`), Clontz's lemma
   (`TopologicalSpace.KCSpace.onePoint_uK2HausdorffSpace`), compactly coherent $\mathrm{KC}$
   preservation (`TopologicalSpace.KCSpace.onePoint_kcSpace_of_compactlyCoherentSpace`), and
   Wilansky's non-Hausdorff $\mathrm{KC}$ compactification criterion
   (`TopologicalSpace.KCSpace.onePoint_kcSpace_and_not_t2Space`).
5. **Ordinal smallness and separating `[Nontrivial]` witnesses**: smallness of
   `Set.Iic (Ordinal.omega.{0} 1)` (`Ordinal.small_Iic_omega_one`) and positive/negative witnesses
   on `ℝ`, `WithTopology ℝ (cocountableTopology ℝ)`, `OnePoint ℚ`,
   `OnePoint (WithTopology ℝ (cocountableTopology ℝ))`, and `Set.Iic (Ordinal.omega.{0} 1)`.

## Main declarations

- `TopologicalSpace.IsK1Closed`, `TopologicalSpace.isK1Closed_def`,
  `TopologicalSpace.isK1Closed_iff`, `IsClosed.isK1Closed`, `TopologicalSpace.IsK1Closed.preimage`,
  `TopologicalSpace.K1HausdorffSpace`, `TopologicalSpace.k1HausdorffSpace_iff`,
  `TopologicalSpace.instK1HausdorffSpaceOfT2Space`,
  `TopologicalSpace.k1HausdorffSpace_iff_isK1Closed_diagonal`,
  `TopologicalSpace.instKCSpaceOfK1HausdorffSpace`,
  `TopologicalSpace.K1HausdorffSpace.of_continuous_injective`,
  `TopologicalSpace.K1HausdorffSpace.of_isEmbedding`, `Homeomorph.k1HausdorffSpace_iff`.
- `TopologicalSpace.IsAnticompactSpace`, `TopologicalSpace.isAnticompactSpace_iff`,
  `TopologicalSpace.K1HausdorffSpace.of_t1Space_isAnticompactSpace`,
  `TopologicalSpace.IsHyperconnectedSpace`, `TopologicalSpace.isHyperconnectedSpace_iff`,
  `TopologicalSpace.isHyperconnectedSpace_iff_preirreducibleSpace`,
  `TopologicalSpace.isHyperconnectedSpace_iff_antiHausdorffSpace`,
  `TopologicalSpace.IsHyperconnectedSpace.not_t2Space`,
  `TopologicalSpace.instT1SpaceWithTopologyCocountableTopology`,
  `TopologicalSpace.instIsAnticompactSpaceWithTopologyCocountableTopology`,
  `TopologicalSpace.instK1HausdorffSpaceWithTopologyCocountableTopology`,
  `TopologicalSpace.instIsHyperconnectedSpaceWithTopologyCocountableTopology`,
  `TopologicalSpace.not_t2Space_withTopology_cocountableTopology`.
- `TopologicalSpace.UK2HausdorffSpace`, `TopologicalSpace.K2HausdorffSpace`,
  `TopologicalSpace.uK2HausdorffSpace_iff`, `TopologicalSpace.k2HausdorffSpace_iff`,
  `TopologicalSpace.uK2HausdorffSpace_iff_rezk`,
  `TopologicalSpace.instUK2HausdorffSpaceOfUWeakHausdorffSpace`,
  `TopologicalSpace.UK2HausdorffSpace.of_k1HausdorffSpace`,
  `TopologicalSpace.instUSSpaceOfUK2HausdorffSpace`,
  `TopologicalSpace.UK2HausdorffSpace.of_continuous_injective`,
  `TopologicalSpace.UK2HausdorffSpace.of_isEmbedding`, `Homeomorph.uK2HausdorffSpace_iff`.
- `TopologicalSpace.KCSpace.onePoint_usSpace`,
  `TopologicalSpace.KCSpace.onePoint_uK2HausdorffSpace`,
  `TopologicalSpace.KCSpace.onePoint_kcSpace_of_compactlyCoherentSpace`,
  `TopologicalSpace.not_t2Space_onePoint_of_not_weaklyLocallyCompactSpace`,
  `TopologicalSpace.KCSpace.onePoint_kcSpace_and_not_t2Space`.
- `Ordinal.small_Iic_omega_one`, `TopologicalSpace.k1HausdorffSpace_real`,
  `TopologicalSpace.k1HausdorffSpace_withTopology_cocountableTopology_real`,
  `TopologicalSpace.not_k1HausdorffSpace_onePoint_rat`,
  `TopologicalSpace.not_t2Space_withTopology_cocountableTopology_real`,
  `TopologicalSpace.exists_nontrivial_k1Hausdorff_not_t2`,
  `TopologicalSpace.exists_nontrivial_weakHausdorff_kc_not_k1Hausdorff`,
  `TopologicalSpace.exists_nontrivial_uK2Hausdorff_not_kc`,
  `TopologicalSpace.compact_t2_Iic_omega_one`.

## References

* Steven Clontz, *Non-Hausdorff $T_1$ Properties*, arXiv:2312.08328 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped OnePoint

universe u v w

namespace TopologicalSpace

/-! ### 1. $k_1$-Closed Subsets and $k_1$-Hausdorff Spaces -/

section K1Hausdorff

/-- A subset $S \subseteq X$ is *$k_1$-closed* if for every compact subset $K \subseteq X$, the
preimage of $S$ along the subtype inclusion $K \hookrightarrow X$ is closed in $K$. -/
@[expose] def IsK1Closed {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∀ ⦃K : Set X⦄, IsCompact K → IsClosed ((Subtype.val : K → X) ⁻¹' S)

/-- Definitional unfolding of `TopologicalSpace.IsK1Closed`. -/
theorem isK1Closed_def {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsK1Closed S = ∀ ⦃K : Set X⦄, IsCompact K → IsClosed ((Subtype.val : K → X) ⁻¹' S) :=
  rfl

/-- Characterization of `TopologicalSpace.IsK1Closed` via closed traces on compact subsets. -/
@[grind =]
theorem isK1Closed_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    IsK1Closed S ↔ ∀ ⦃K : Set X⦄, IsCompact K → IsClosed ((Subtype.val : K → X) ⁻¹' S) :=
  Iff.rfl

end K1Hausdorff

end TopologicalSpace

/-- Every closed subset of $X$ is $k_1$-closed. -/
theorem IsClosed.isK1Closed {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsClosed S) :
    TopologicalSpace.IsK1Closed S :=
  fun _ _ ↦ hS.preimage continuous_subtypeVal

namespace TopologicalSpace

section K1HausdorffMore

/-- Preimages of $k_1$-closed subsets along continuous maps are $k_1$-closed. -/
theorem IsK1Closed.preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y}
    (hS : IsK1Closed S) {f : X → Y} (hf : Continuous f) : IsK1Closed (f ⁻¹' S) := by
  intro K hK
  have hcl : IsClosed ((Subtype.val : (f '' K : Set Y) → Y) ⁻¹' S) := hS (hK.image hf)
  let g : K → (f '' K : Set Y) := fun x ↦ ⟨f x.val, x.val, x.property, rfl⟩
  have hg : Continuous g := (hf.comp continuous_subtypeVal).subtype_mk _
  exact hcl.preimage hg

/-- A topological space $X$ is *$k_1$-Hausdorff* if every compact subset of $X$ is Hausdorff in
the subspace topology. -/
class K1HausdorffSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every compact subset of $X$ is Hausdorff in the subspace topology. -/
  t2Space_of_isCompact : ∀ ⦃K : Set X⦄, IsCompact K → T2Space K

/-- Unfolding characterization of `TopologicalSpace.K1HausdorffSpace`. -/
@[grind =]
theorem k1HausdorffSpace_iff (X : Type*) [TopologicalSpace X] :
    K1HausdorffSpace X ↔ ∀ ⦃K : Set X⦄, IsCompact K → T2Space K :=
  ⟨fun h ↦ h.t2Space_of_isCompact, fun h ↦ ⟨h⟩⟩

variable {X : Type*} [TopologicalSpace X]

/-- Every Hausdorff (`T2Space`) space is $k_1$-Hausdorff. -/
instance (priority := 100) instK1HausdorffSpaceOfT2Space [T2Space X] : K1HausdorffSpace X where
  t2Space_of_isCompact _ _ := inferInstance

/-- **Lawson--Madison diagonal criterion**: a topological space $X$ is $k_1$-Hausdorff if and only
if `Set.diagonal X` is $k_1$-closed in $X \times X$. -/
theorem k1HausdorffSpace_iff_isK1Closed_diagonal :
    K1HausdorffSpace X ↔ IsK1Closed (Set.diagonal X) := by
  constructor
  · intro hX M hM
    let K : Set X := (Prod.fst '' M) ∪ (Prod.snd '' M)
    have hK : IsCompact K := (hM.image continuous_fst).union (hM.image continuous_snd)
    have hKT2 : T2Space K := hX.t2Space_of_isCompact hK
    let p₁ : M → K := fun z ↦ ⟨z.val.1, Or.inl ⟨z.val, z.property, rfl⟩⟩
    let p₂ : M → K := fun z ↦ ⟨z.val.2, Or.inr ⟨z.val, z.property, rfl⟩⟩
    have hp₁ : Continuous p₁ := (continuous_fst.comp continuous_subtypeVal).subtype_mk _
    have hp₂ : Continuous p₂ := (continuous_snd.comp continuous_subtypeVal).subtype_mk _
    have heq : (Subtype.val : M → X × X) ⁻¹' Set.diagonal X = {z : M | p₁ z = p₂ z} := by
      ext z
      simp [p₁, p₂, Set.mem_diagonal_iff, Subtype.ext_iff]
    exact heq ▸ isClosed_eq hp₁ hp₂
  · intro hdiag
    refine ⟨fun K hK ↦ ?_⟩
    have hsub : IsClosed ((Subtype.val : (K ×ˢ K : Set (X × X)) → X × X) ⁻¹' Set.diagonal X) :=
      hdiag (hK.prod hK)
    let e : K × K ≃ₜ (K ×ˢ K : Set (X × X)) := (Homeomorph.Set.prod K K).symm
    have hcl : IsClosed (Set.diagonal K) := by
      have heq : Set.diagonal K =
          e ⁻¹' ((Subtype.val : (K ×ˢ K : Set (X × X)) → X × X) ⁻¹' Set.diagonal X) := by
        ext ⟨a, b⟩
        simp [e, Set.mem_diagonal_iff, Subtype.ext_iff]
      exact heq ▸ hsub.preimage e.continuous
    exact t2_iff_isClosed_diagonal.mpr hcl

/-- Every $k_1$-Hausdorff space is a $\mathrm{KC}$-space. -/
instance (priority := 100) instKCSpaceOfK1HausdorffSpace [K1HausdorffSpace X] : KCSpace X where
  isClosed_of_isCompact K hK := by
    rw [← closure_subset_iff_isClosed]
    intro x hxcl
    have hL : IsCompact (insert x K) := hK.insert x
    have hLT2 : T2Space (insert x K : Set X) := K1HausdorffSpace.t2Space_of_isCompact hL
    let K' : Set (insert x K : Set X) := Subtype.val ⁻¹' K
    have hK'comp : IsCompact K' := by
      rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
      rwa [Set.inter_eq_right.mpr (Set.subset_insert x K)]
    have hK'cl : IsClosed K' := hK'comp.isClosed
    by_contra hxK
    have hxnot : (⟨x, Set.mem_insert x K⟩ : (insert x K : Set X)) ∉ K' := hxK
    obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp hK'cl.isOpen_compl
    have hxV : x ∈ V := by
      have : (⟨x, Set.mem_insert x K⟩ : (insert x K : Set X)) ∈ (K')ᶜ := hxnot
      rwa [← hVeq] at this
    obtain ⟨y, hyV, hyK⟩ := mem_closure_iff.mp hxcl V hVo hxV
    have hyK' : (⟨y, Set.mem_insert_of_mem x hyK⟩ : (insert x K : Set X)) ∈ K' := hyK
    have hyc : (⟨y, Set.mem_insert_of_mem x hyK⟩ : (insert x K : Set X)) ∈ (K')ᶜ :=
      hVeq ▸ hyV
    exact hyc hyK'

/-- $k_1$-Hausdorffness pulls back along any continuous injection. -/
theorem K1HausdorffSpace.of_continuous_injective {Y : Type*} [TopologicalSpace Y]
    [K1HausdorffSpace Y] {f : X → Y} (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    K1HausdorffSpace X where
  t2Space_of_isCompact K hK := by
    have hT2img : T2Space (f '' K : Set Y) :=
      K1HausdorffSpace.t2Space_of_isCompact (hK.image hf_cont)
    let g : K → (f '' K : Set Y) := fun x ↦ ⟨f x.val, x.val, x.property, rfl⟩
    have hg_cont : Continuous g := (hf_cont.comp continuous_subtypeVal).subtype_mk _
    have hg_inj : Function.Injective g := fun x₁ x₂ h ↦
      Subtype.ext (hf_inj (congrArg Subtype.val h))
    exact T2Space.of_injective_continuous hg_inj hg_cont

/-- $k_1$-Hausdorffness pulls back along any topological embedding. -/
theorem K1HausdorffSpace.of_isEmbedding {Y : Type*} [TopologicalSpace Y] [K1HausdorffSpace Y]
    {f : X → Y} (hf : IsEmbedding f) : K1HausdorffSpace X :=
  K1HausdorffSpace.of_continuous_injective hf.continuous hf.injective

end K1HausdorffMore

end TopologicalSpace

/-- Homeomorphisms preserve and reflect `TopologicalSpace.K1HausdorffSpace`. -/
theorem Homeomorph.k1HausdorffSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopologicalSpace.K1HausdorffSpace X ↔ TopologicalSpace.K1HausdorffSpace Y :=
  ⟨fun _ ↦ TopologicalSpace.K1HausdorffSpace.of_isEmbedding e.symm.isEmbedding,
   fun _ ↦ TopologicalSpace.K1HausdorffSpace.of_isEmbedding e.isEmbedding⟩

namespace TopologicalSpace

/-! ### 2. Anticompact Spaces, Hyperconnected Spaces, and the Cocountable Topology -/

section AnticompactAndHyperconnected

/-- A topological space $X$ is *anticompact* if every compact subset of $X$ is finite. -/
class IsAnticompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every compact subset of $X$ is finite. -/
  finite_of_isCompact : ∀ ⦃K : Set X⦄, IsCompact K → K.Finite

/-- Unfolding characterization of `TopologicalSpace.IsAnticompactSpace`. -/
@[grind =]
theorem isAnticompactSpace_iff (X : Type*) [TopologicalSpace X] :
    IsAnticompactSpace X ↔ ∀ ⦃K : Set X⦄, IsCompact K → K.Finite :=
  ⟨fun h ↦ h.finite_of_isCompact, fun h ↦ ⟨h⟩⟩

/-- Every $T_1$ anticompact topological space is $k_1$-Hausdorff. -/
theorem K1HausdorffSpace.of_t1Space_isAnticompactSpace {X : Type*} [TopologicalSpace X]
    [T1Space X] [IsAnticompactSpace X] : K1HausdorffSpace X where
  t2Space_of_isCompact K hK := by
    have : Finite K := (IsAnticompactSpace.finite_of_isCompact hK).to_subtype
    infer_instance

/-- A topological space $X$ is *hyperconnected* if every nonempty open subset of $X$ is dense in
$X$. -/
class IsHyperconnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every nonempty open subset of $X$ is dense in $X$. -/
  dense_of_isOpen_nonempty : ∀ ⦃U : Set X⦄, IsOpen U → U.Nonempty → Dense U

/-- Unfolding characterization of `TopologicalSpace.IsHyperconnectedSpace`. -/
@[grind =]
theorem isHyperconnectedSpace_iff (X : Type*) [TopologicalSpace X] :
    IsHyperconnectedSpace X ↔ ∀ ⦃U : Set X⦄, IsOpen U → U.Nonempty → Dense U :=
  ⟨fun h ↦ h.dense_of_isOpen_nonempty, fun h ↦ ⟨h⟩⟩

/-- Hyperconnectedness is equivalent to `PreirreducibleSpace`. -/
theorem isHyperconnectedSpace_iff_preirreducibleSpace (X : Type*) [TopologicalSpace X] :
    IsHyperconnectedSpace X ↔ PreirreducibleSpace X := by
  refine ⟨fun h ↦ PreirreducibleSpace.of_forall_nonempty_inter fun U V hU hV hUne hVne ↦ ?_,
    fun _ ↦ ⟨fun U hU hUne ↦ dense_iff_inter_open.mpr fun V hV hVne ↦ ?_⟩⟩
  · rw [Set.inter_comm]
    exact (h.dense_of_isOpen_nonempty hU hUne).inter_open_nonempty V hV hVne
  · exact nonempty_preirreducible_inter hV hU hVne hUne

/-- Hyperconnectedness is equivalent to `TopologicalSpace.AntiHausdorffSpace`. -/
theorem isHyperconnectedSpace_iff_antiHausdorffSpace (X : Type*) [TopologicalSpace X] :
    IsHyperconnectedSpace X ↔ AntiHausdorffSpace X :=
  (isHyperconnectedSpace_iff_preirreducibleSpace X).trans
    (antiHausdorffSpace_iff_preirreducibleSpace X).symm

/-- No nontrivial hyperconnected space is Hausdorff (`T2Space`). -/
theorem IsHyperconnectedSpace.not_t2Space {X : Type*} [TopologicalSpace X]
    [IsHyperconnectedSpace X] [Nontrivial X] : ¬ T2Space X := by
  intro _
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation hxy
  obtain ⟨z, hzV, hzU⟩ :=
    (IsHyperconnectedSpace.dense_of_isOpen_nonempty hUo ⟨x, hxU⟩).inter_open_nonempty V hVo
      ⟨y, hyV⟩
  exact Set.disjoint_left.mp hdisj hzU hzV

/-- For any type $\alpha$, `WithTopology α (cocountableTopology α)` is $T_1$. -/
instance instT1SpaceWithTopologyCocountableTopology (α : Type*) :
    T1Space (WithTopology α (cocountableTopology α)) where
  t1 x := by
    rw [WithTopology.isClosed_iff, isClosed_cocountableTopology_iff]
    exact Or.inr ((Set.countable_singleton x).preimage (WithTopology.toTopology_injective _))

/-- For any type $\alpha$, `WithTopology α (cocountableTopology α)` is anticompact. -/
instance instIsAnticompactSpaceWithTopologyCocountableTopology (α : Type*) :
    IsAnticompactSpace (WithTopology α (cocountableTopology α)) where
  finite_of_isCompact K hK := by
    by_contra hKinf
    have hK_inf : K.Infinite := hKinf
    let f : ℕ ↪ K := hK_inf.natEmbedding
    let C : Set (WithTopology α (cocountableTopology α)) := Set.range fun n : ℕ ↦ (f n).val
    have hC_count : C.Countable := Set.countable_range _
    let U : ℕ → Set (WithTopology α (cocountableTopology α)) := fun n ↦ (C \ {(f n).val})ᶜ
    have hUo : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
      rw [WithTopology.isOpen_iff, isOpen_cocountableTopology_iff]
      refine Or.inr ?_
      rw [← Set.preimage_compl, compl_compl]
      exact (hC_count.mono Set.sdiff_subset).preimage (WithTopology.toTopology_injective _)
    have hcov : K ⊆ ⋃ n : ℕ, U n := fun x _ ↦ by
      by_cases hxC : x ∈ C
      · obtain ⟨n, rfl⟩ := hxC
        exact Set.mem_iUnion.mpr ⟨n, fun hmem ↦ hmem.2 rfl⟩
      · exact Set.mem_iUnion.mpr ⟨0, fun hmem ↦ hxC hmem.1⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcov
    let m : ℕ := t.sup id + 1
    have hm_not : m ∉ t := fun hm ↦
      (Nat.lt_succ_self (t.sup id)).not_ge (Finset.le_sup (f := id) hm)
    obtain ⟨n, hnt, hmn⟩ := Set.mem_iUnion₂.mp (ht (f m).property)
    have hne : (f m).val ≠ (f n).val := fun heq ↦
      hm_not ((f.injective (Subtype.ext heq)) ▸ hnt)
    exact hmn ⟨⟨m, rfl⟩, hne⟩

/-- For any type $\alpha$, `WithTopology α (cocountableTopology α)` is $k_1$-Hausdorff. -/
instance instK1HausdorffSpaceWithTopologyCocountableTopology (α : Type*) :
    K1HausdorffSpace (WithTopology α (cocountableTopology α)) :=
  K1HausdorffSpace.of_t1Space_isAnticompactSpace

/-- For any uncountable type $\alpha$, `WithTopology α (cocountableTopology α)` is
hyperconnected. -/
instance instIsHyperconnectedSpaceWithTopologyCocountableTopology (α : Type*) [Uncountable α] :
    IsHyperconnectedSpace (WithTopology α (cocountableTopology α)) where
  dense_of_isOpen_nonempty U hUo hUne := by
    rw [dense_iff_inter_open]
    intro V hVo hVne
    rw [WithTopology.isOpen_iff, isOpen_cocountableTopology_iff] at hUo hVo
    have hUc : (WithTopology.toTopology (cocountableTopology α) ⁻¹' U)ᶜ.Countable := by
      rcases hUo with hUemp | hUcnt
      · obtain ⟨x, hx⟩ := hUne
        have : x.ofTopology ∈ WithTopology.toTopology (cocountableTopology α) ⁻¹' U := hx
        rw [hUemp] at this
        exact False.elim this
      · exact hUcnt
    have hVc : (WithTopology.toTopology (cocountableTopology α) ⁻¹' V)ᶜ.Countable := by
      rcases hVo with hVemp | hVcnt
      · obtain ⟨x, hx⟩ := hVne
        have : x.ofTopology ∈ WithTopology.toTopology (cocountableTopology α) ⁻¹' V := hx
        rw [hVemp] at this
        exact False.elim this
      · exact hVcnt
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hcov : (Set.univ : Set α) ⊆
        (WithTopology.toTopology (cocountableTopology α) ⁻¹' U)ᶜ ∪
        (WithTopology.toTopology (cocountableTopology α) ⁻¹' V)ᶜ := fun a _ ↦ by
      by_contra hnot
      rw [Set.mem_union, not_or, Set.mem_compl_iff, Set.mem_compl_iff, not_not, not_not] at hnot
      have ha : WithTopology.toTopology (cocountableTopology α) a ∈ V ∩ U := ⟨hnot.2, hnot.1⟩
      rw [hdisj] at ha
      exact ha
    exact not_countable_univ ((hUc.union hVc).mono hcov)

/-- For any uncountable type $\alpha$, `WithTopology α (cocountableTopology α)` is not Hausdorff
(`¬ T2Space`). -/
theorem not_t2Space_withTopology_cocountableTopology (α : Type*) [Uncountable α] :
    ¬ T2Space (WithTopology α (cocountableTopology α)) := by
  have : Nontrivial (WithTopology α (cocountableTopology α)) :=
    (WithTopology.equiv α (cocountableTopology α)).symm.injective.nontrivial
  exact IsHyperconnectedSpace.not_t2Space

end AnticompactAndHyperconnected

/-! ### 3. $k_2$-Hausdorff Spaces and Rezk's Separation Criterion -/

section K2Hausdorff

/-- A topological space $X$ is *$u$-$k_2$-Hausdorff* if `Set.diagonal X` is $k$-closed in
$X \times X$ with respect to `CompHaus.{u}` (`IsKClosed.{u} (Set.diagonal X)`). -/
@[univ_out_params]
class UK2HausdorffSpace (X : Type v) [TopologicalSpace X] : Prop where
  /-- The diagonal `Set.diagonal X` is $k$-closed in $X \times X$ relative to `CompHaus.{u}`. -/
  isKClosed_diagonal : IsKClosed.{u} (Set.diagonal X)

/-- Same-universe specialization: `X : Type u` is *$k_2$-Hausdorff* relative to `CompHaus.{u}`. -/
abbrev K2HausdorffSpace (X : Type u) [TopologicalSpace X] : Prop := UK2HausdorffSpace.{u} X

/-- Unfolding characterization of `TopologicalSpace.UK2HausdorffSpace`. -/
@[grind =]
theorem uK2HausdorffSpace_iff {X : Type v} [TopologicalSpace X] :
    UK2HausdorffSpace.{u} X ↔ IsKClosed.{u} (Set.diagonal X) :=
  ⟨fun h ↦ h.isKClosed_diagonal, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `TopologicalSpace.K2HausdorffSpace`. -/
theorem k2HausdorffSpace_iff {X : Type u} [TopologicalSpace X] :
    K2HausdorffSpace X ↔ IsKClosed.{u} (Set.diagonal X) :=
  uK2HausdorffSpace_iff

/-- **Rezk's separation criterion for $k_2$-Hausdorff spaces**: `UK2HausdorffSpace.{u} X` holds
if and only if whenever a continuous map $f \colon K \to X$ from $K : \mathrm{CompHaus}.\{u\}$
distinguishes $k_0, k_1 \in K$, there exist open neighborhoods $U_0 \ni k_0$ and $U_1 \ni k_1$ in
$K$ whose images $f(U_0)$ and $f(U_1)$ are disjoint. -/
theorem uK2HausdorffSpace_iff_rezk {X : Type v} [TopologicalSpace X] :
    UK2HausdorffSpace.{u} X ↔
      ∀ (K : CompHaus.{u}) (f : C(K, X)) (k₀ k₁ : K), f k₀ ≠ f k₁ →
        ∃ U₀ U₁ : Set K,
          IsOpen U₀ ∧ IsOpen U₁ ∧ k₀ ∈ U₀ ∧ k₁ ∈ U₁ ∧ Disjoint (f '' U₀) (f '' U₁) := by
  rw [uK2HausdorffSpace_iff, isKClosed_iff]
  constructor
  · intro hdiag K f k₀ k₁ hne
    let φ : C(CompHaus.of (K × K), X × X) :=
      (f.comp ContinuousMap.fst).prodMk (f.comp ContinuousMap.snd)
    have hE : IsClosed (φ ⁻¹' Set.diagonal X) := hdiag (CompHaus.of (K × K)) φ
    have hk : (k₀, k₁) ∈ (φ ⁻¹' Set.diagonal X)ᶜ := by simpa [φ, Set.mem_diagonal_iff] using hne
    obtain ⟨U₀, U₁, hU₀, hU₁, hk₀, hk₁, hsub⟩ :=
      isOpen_prod_iff.mp hE.isOpen_compl k₀ k₁ hk
    refine ⟨U₀, U₁, hU₀, hU₁, hk₀, hk₁, Set.disjoint_left.mpr fun y hy₀ hy₁ ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := hy₀
    obtain ⟨b, hb, hab⟩ := hy₁
    exact hsub (Set.mk_mem_prod ha hb) (by simp [φ, Set.mem_diagonal_iff, hab])
  · intro hrezk L φ
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    let g₀ : C(L, X) := ContinuousMap.fst.comp φ
    let g₁ : C(L, X) := ContinuousMap.snd.comp φ
    have hne : g₀ x ≠ g₁ x := by simpa [g₀, g₁, Set.mem_diagonal_iff] using hx
    let K : CompHaus.{u} := CompHaus.of (L ⊕ L)
    let f : C(K, X) := ⟨Sum.elim g₀ g₁, g₀.continuous.sumElim g₁.continuous⟩
    obtain ⟨U₀, U₁, hU₀, hU₁, hxk₀, hxk₁, hdisj⟩ := hrezk K f (Sum.inl x) (Sum.inr x) hne
    refine ⟨(Sum.inl ⁻¹' U₀) ∩ (Sum.inr ⁻¹' U₁), fun y hy ↦ ?_,
      (hU₀.preimage continuous_inl).inter (hU₁.preimage continuous_inr), ⟨hxk₀, hxk₁⟩⟩
    intro hdiag_mem
    have hy₀ : g₀ y ∈ f '' U₀ := ⟨Sum.inl y, hy.1, rfl⟩
    have hy₁ : g₁ y ∈ f '' U₁ := ⟨Sum.inr y, hy.2, rfl⟩
    have heq : g₀ y = g₁ y := Set.mem_diagonal_iff.mp hdiag_mem
    exact Set.disjoint_left.mp hdisj hy₀ (heq ▸ hy₁)

/-- Every `u`-weak Hausdorff space is `u`-$k_2$-Hausdorff. -/
instance (priority := 100) instUK2HausdorffSpaceOfUWeakHausdorffSpace {X : Type v}
    [TopologicalSpace X] [UWeakHausdorffSpace.{u} X] : UK2HausdorffSpace.{u} X where
  isKClosed_diagonal :=
    uWeakHausdorffSpace_withGeneratedByTopology_iff_isKClosed_diagonal.mp inferInstance

/-- Every $k_1$-Hausdorff space is `u`-$k_2$-Hausdorff for every probe universe `u`. -/
theorem UK2HausdorffSpace.of_k1HausdorffSpace {X : Type v} [TopologicalSpace X]
    [K1HausdorffSpace X] : UK2HausdorffSpace.{u} X where
  isKClosed_diagonal := by
    rw [isKClosed_iff]
    intro K φ
    let C : Set X := ((Prod.fst ∘ φ) '' Set.univ) ∪ ((Prod.snd ∘ φ) '' Set.univ)
    have hC : IsCompact C :=
      (isCompact_univ.image (continuous_fst.comp φ.continuous)).union
        (isCompact_univ.image (continuous_snd.comp φ.continuous))
    have hCT2 : T2Space C := K1HausdorffSpace.t2Space_of_isCompact hC
    let p₁ : K → C := fun k ↦ ⟨(φ k).1, Or.inl ⟨k, Set.mem_univ k, rfl⟩⟩
    let p₂ : K → C := fun k ↦ ⟨(φ k).2, Or.inr ⟨k, Set.mem_univ k, rfl⟩⟩
    have hp₁ : Continuous p₁ := (continuous_fst.comp φ.continuous).subtype_mk _
    have hp₂ : Continuous p₂ := (continuous_snd.comp φ.continuous).subtype_mk _
    have heq : φ ⁻¹' Set.diagonal X = {k : K | p₁ k = p₂ k} := by
      ext k
      simp [p₁, p₂, Set.mem_diagonal_iff, Subtype.ext_iff]
    exact heq ▸ isClosed_eq hp₁ hp₂

/-- Every `u`-$k_2$-Hausdorff space is a $\mathrm{US}$-space. -/
instance (priority := 100) instUSSpaceOfUK2HausdorffSpace {X : Type v} [TopologicalSpace X]
    [UK2HausdorffSpace.{u} X] : USSpace X where
  eq_of_tendsto s x y hx hy := by
    let K : CompHaus.{u} := CompHaus.of (ULift.{u} (OnePoint ℕ))
    let fx : C(OnePoint ℕ, X) :=
      ⟨fun p ↦ p.elim x s, (OnePoint.continuous_iff_from_nat _).mpr hx⟩
    let fy : C(OnePoint ℕ, X) :=
      ⟨fun p ↦ p.elim y s, (OnePoint.continuous_iff_from_nat _).mpr hy⟩
    let gx : C(K, X) := fx.comp ⟨ULift.down, continuous_uliftDown⟩
    let gy : C(K, X) := fy.comp ⟨ULift.down, continuous_uliftDown⟩
    have hdiag : IsClosed ((gx.prodMk gy) ⁻¹' Set.diagonal X) :=
      isKClosed_iff.mp (UK2HausdorffSpace.isKClosed_diagonal (X := X)) K (gx.prodMk gy)
    have hmem : ∀ n : ℕ, ULift.up (n : OnePoint ℕ) ∈ (gx.prodMk gy) ⁻¹' Set.diagonal X :=
      fun _ ↦ rfl
    have htend : Tendsto (fun n : ℕ ↦ ULift.up (n : OnePoint ℕ)) atTop (𝓝 (ULift.up ∞)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 (∞ : OnePoint ℕ)) :=
        (OnePoint.continuous_iff_from_nat id).mp continuous_id
      exact (continuous_uliftUp.tendsto (∞ : OnePoint ℕ)).comp h0
    have hinf : ULift.up (∞ : OnePoint ℕ) ∈ (gx.prodMk gy) ⁻¹' Set.diagonal X :=
      hdiag.mem_of_tendsto htend (Eventually.of_forall hmem)
    exact Set.mem_diagonal_iff.mp hinf

/-- `u`-$k_2$-Hausdorffness pulls back along any continuous injection. -/
theorem UK2HausdorffSpace.of_continuous_injective {X : Type v} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [UK2HausdorffSpace.{u} Y] {f : X → Y} (hf_cont : Continuous f)
    (hf_inj : Function.Injective f) : UK2HausdorffSpace.{u} X where
  isKClosed_diagonal := by
    have hpre : (Prod.map f f) ⁻¹' Set.diagonal Y = Set.diagonal X := by
      ext ⟨x₁, x₂⟩
      simp [Set.mem_diagonal_iff, hf_inj.eq_iff]
    exact hpre ▸ (UK2HausdorffSpace.isKClosed_diagonal (X := Y)).preimage
      (hf_cont.prodMap hf_cont)

/-- `u`-$k_2$-Hausdorffness pulls back along any topological embedding. -/
theorem UK2HausdorffSpace.of_isEmbedding {X : Type v} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [UK2HausdorffSpace.{u} Y] {f : X → Y} (hf : IsEmbedding f) :
    UK2HausdorffSpace.{u} X :=
  UK2HausdorffSpace.of_continuous_injective hf.continuous hf.injective

end K2Hausdorff

end TopologicalSpace

/-- Homeomorphisms preserve and reflect `TopologicalSpace.UK2HausdorffSpace.{u}`. -/
theorem Homeomorph.uK2HausdorffSpace_iff {X : Type v} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.UK2HausdorffSpace.{u} X ↔ TopologicalSpace.UK2HausdorffSpace.{u} Y :=
  ⟨fun _ ↦ TopologicalSpace.UK2HausdorffSpace.of_isEmbedding e.symm.isEmbedding,
   fun _ ↦ TopologicalSpace.UK2HausdorffSpace.of_isEmbedding e.isEmbedding⟩

namespace TopologicalSpace

/-! ### 4. One-Point Compactification Separation Theorems for $\mathrm{KC}$-Spaces -/

section OnePointKCSeparation

variable {X : Type*} [TopologicalSpace X]

/-- **Wilansky's theorem**: the Alexandroff one-point compactification `OnePoint X` of any
$\mathrm{KC}$-space $X$ is a $\mathrm{US}$-space. -/
theorem KCSpace.onePoint_usSpace [KCSpace X] : USSpace (OnePoint X) where
  eq_of_tendsto u a b ha hb := by
    have h_coe_infty : ∀ ⦃v : ℕ → OnePoint X⦄ ⦃x : X⦄,
        Tendsto v atTop (𝓝 (x : OnePoint X)) → Tendsto v atTop (𝓝 ∞) → False := by
      intro v x hvx hvinf
      have hev : ∀ᶠ n in atTop, v n ∈ Set.range ((↑) : X → OnePoint X) :=
        hvx (OnePoint.isOpen_range_coe.mem_nhds ⟨x, rfl⟩)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      have hex : ∀ k : ℕ, ∃ z : X, (z : OnePoint X) = v (k + N) :=
        fun k ↦ hN (k + N) (Nat.le_add_left N k)
      choose w hw using hex
      have hwx : Tendsto w atTop (𝓝 x) := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
        have hshift : Tendsto (fun k ↦ v (k + N)) atTop (𝓝 (x : OnePoint X)) :=
          hvx.comp (tendsto_add_atTop_nat N)
        simpa only [Function.comp_def, hw] using hshift
      let K : Set X := insert x (Set.range w)
      have hKcomp : IsCompact K := hwx.isCompact_insert_range
      have hKcl : IsClosed K := KCSpace.isClosed_of_isCompact hKcomp
      have hVopen : IsOpen (((↑) '' K : Set (OnePoint X))ᶜ) :=
        OnePoint.isOpen_compl_image_coe.mpr ⟨hKcl, hKcomp⟩
      have hev_out : ∀ᶠ n in atTop, v n ∈ ((↑) '' K : Set (OnePoint X))ᶜ :=
        hvinf (hVopen.mem_nhds OnePoint.infty_notMem_image_coe)
      obtain ⟨M, hM⟩ := eventually_atTop.mp hev_out
      have hnotin : v (M + N) ∈ ((↑) '' K : Set (OnePoint X))ᶜ :=
        hM (M + N) (Nat.le_add_right M N)
      rw [← hw M] at hnotin
      exact hnotin ⟨w M, Set.mem_insert_of_mem x ⟨M, rfl⟩, rfl⟩
    induction a using OnePoint.rec with
    | infty =>
      induction b using OnePoint.rec with
      | infty => rfl
      | coe y => exact False.elim (h_coe_infty hb ha)
    | coe x =>
      induction b using OnePoint.rec with
      | infty => exact False.elim (h_coe_infty ha hb)
      | coe y =>
        have hev : ∀ᶠ n in atTop, u n ∈ Set.range ((↑) : X → OnePoint X) :=
          ha (OnePoint.isOpen_range_coe.mem_nhds ⟨x, rfl⟩)
        obtain ⟨N, hN⟩ := eventually_atTop.mp hev
        choose w hw using fun k : ℕ ↦ hN (k + N) (Nat.le_add_left N k)
        have hwx : Tendsto w atTop (𝓝 x) := by
          rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
          simpa only [Function.comp_def, hw] using ha.comp (tendsto_add_atTop_nat N)
        have hwy : Tendsto w atTop (𝓝 y) := by
          rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
          simpa only [Function.comp_def, hw] using hb.comp (tendsto_add_atTop_nat N)
        exact congrArg ((↑) : X → OnePoint X) (USSpace.eq_of_tendsto hwx hwy)

/-- **Clontz's lemma**: the Alexandroff one-point compactification `OnePoint X` of any
$\mathrm{KC}$-space $X$ is `u`-$k_2$-Hausdorff for every probe universe `u`. -/
theorem KCSpace.onePoint_uK2HausdorffSpace [KCSpace X] :
    UK2HausdorffSpace.{u} (OnePoint X) := by
  rw [uK2HausdorffSpace_iff_rezk]
  have hsep : ∀ (K : CompHaus.{u}) (f : C(K, OnePoint X)) (k₀ k₁ : K),
      f k₀ ≠ ∞ → f k₀ ≠ f k₁ →
        ∃ U₀ U₁ : Set K,
          IsOpen U₀ ∧ IsOpen U₁ ∧ k₀ ∈ U₀ ∧ k₁ ∈ U₁ ∧ Disjoint (f '' U₀) (f '' U₁) := by
    intro K f k₀ k₁ hk₀_ne hne
    have hk₀_range : f k₀ ∈ Set.range ((↑) : X → OnePoint X) :=
      OnePoint.ne_infty_iff_exists.mp hk₀_ne |>.imp fun x hx ↦ hx
    let W : Set K := f ⁻¹' (Set.range ((↑) : X → OnePoint X) ∩ ({f k₁}ᶜ))
    have hWo : IsOpen W :=
      (OnePoint.isOpen_range_coe.inter isClosed_singleton.isOpen_compl).preimage f.continuous
    have hk₀W : k₀ ∈ W := ⟨hk₀_range, hne⟩
    obtain ⟨U₀, ⟨hk₀U₀, hU₀o⟩, hU₀cl⟩ := (hasBasis_opens_closure k₀).mem_iff.mp (hWo.mem_nhds hk₀W)
    let C : Set (OnePoint X) := f '' closure U₀
    have hCcomp : IsCompact C := isClosed_closure.isCompact.image f.continuous
    have hCsub : C ⊆ Set.range ((↑) : X → OnePoint X) := by
      rintro _ ⟨k, hk, rfl⟩
      exact (hU₀cl hk).1
    let A : Set X := ((↑) : X → OnePoint X) ⁻¹' C
    have hAcomp : IsCompact A :=
      OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hCcomp hCsub
    have hAcl : IsClosed A := KCSpace.isClosed_of_isCompact hAcomp
    have hCcl : IsClosed C := by
      rw [← Set.image_preimage_eq_of_subset hCsub]
      exact OnePoint.isClosed_image_coe.mpr ⟨hAcl, hAcomp⟩
    have hk₁C : f k₁ ∉ C := by
      rintro ⟨k, hk, hfk⟩
      exact (hU₀cl hk).2 hfk
    refine ⟨U₀, f ⁻¹' Cᶜ, hU₀o, hCcl.isOpen_compl.preimage f.continuous, hk₀U₀, hk₁C, ?_⟩
    exact Set.disjoint_left.mpr fun _ hy₀ hy₁ ↦
      Set.image_preimage_subset f Cᶜ hy₁ (Set.image_mono subset_closure hy₀)
  intro K f k₀ k₁ hne
  by_cases hk₀ : f k₀ = ∞
  · have hk₁ : f k₁ ≠ ∞ := fun h ↦ hne (hk₀.trans h.symm)
    obtain ⟨U₁, U₀, hU₁o, hU₀o, hk₁U₁, hk₀U₀, hdisj⟩ := hsep K f k₁ k₀ hk₁ hne.symm
    exact ⟨U₀, U₁, hU₀o, hU₁o, hk₀U₀, hk₁U₁, hdisj.symm⟩
  · exact hsep K f k₀ k₁ hk₀ hne

/-- The Alexandroff one-point compactification `OnePoint X` of a compactly coherent
$\mathrm{KC}$-space $X$ is again a $\mathrm{KC}$-space. -/
theorem KCSpace.onePoint_kcSpace_of_compactlyCoherentSpace [CompactlyCoherentSpace X]
    [KCSpace X] : KCSpace (OnePoint X) where
  isClosed_of_isCompact C hC := by
    by_cases hinf : (∞ : OnePoint X) ∈ C
    · rw [OnePoint.isClosed_iff_of_mem hinf, CompactlyCoherentSpace.isClosed_iff]
      intro K hK
      have hKcl : IsClosed (((↑) : X → OnePoint X) '' K) :=
        OnePoint.isClosed_image_coe.mpr ⟨KCSpace.isClosed_of_isCompact hK, hK⟩
      have hCKcomp : IsCompact (C ∩ ((↑) '' K)) := hC.inter_right hKcl
      have hpre_comp : IsCompact (((↑) : X → OnePoint X) ⁻¹' (C ∩ ((↑) '' K))) :=
        OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hCKcomp
          (Set.inter_subset_right.trans (Set.image_subset_range _ _))
      have hpre_eq : ((↑) : X → OnePoint X) ⁻¹' (C ∩ ((↑) '' K)) = ((↑) ⁻¹' C) ∩ K := by
        ext x
        simp [OnePoint.coe_injective.mem_set_image]
      have hcl_inter : IsClosed (((↑) ⁻¹' C) ∩ K) :=
        KCSpace.isClosed_of_isCompact (hpre_eq ▸ hpre_comp)
      have htrace : (Subtype.val : K → X) ⁻¹' (((↑) : X → OnePoint X) ⁻¹' C) =
          (Subtype.val : K → X) ⁻¹' ((((↑) : X → OnePoint X) ⁻¹' C) ∩ K) := by
        ext x
        simp
      change IsClosed ((Subtype.val : K → X) ⁻¹' (((↑) : X → OnePoint X) ⁻¹' C))
      exact htrace ▸ hcl_inter.preimage continuous_subtypeVal
    · rw [OnePoint.isClosed_iff_of_notMem hinf]
      have hCsub : C ⊆ Set.range ((↑) : X → OnePoint X) := fun z hz ↦ by
        by_contra hznot
        exact hinf ((OnePoint.notMem_range_coe_iff.mp hznot) ▸ hz)
      have hpre_comp : IsCompact (((↑) : X → OnePoint X) ⁻¹' C) :=
        OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hC hCsub
      exact ⟨KCSpace.isClosed_of_isCompact hpre_comp, hpre_comp⟩

/-- If $X$ is not weakly locally compact, then `OnePoint X` is not Hausdorff (`¬ T2Space`). -/
theorem not_t2Space_onePoint_of_not_weaklyLocallyCompactSpace
    (h : ¬ WeaklyLocallyCompactSpace X) : ¬ T2Space (OnePoint X) := by
  intro _
  apply h
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, V, hUo, hVo, hxU, hinfV, hdisj⟩ := t2_separation (OnePoint.coe_ne_infty x)
  have hKc : IsCompact (((↑) : X → OnePoint X) ⁻¹' V)ᶜ :=
    ((OnePoint.isOpen_iff_of_mem hinfV).mp hVo).2
  refine ⟨(((↑) : X → OnePoint X) ⁻¹' V)ᶜ, hKc, ?_⟩
  exact Filter.mem_of_superset ((hUo.preimage OnePoint.continuous_coe).mem_nhds hxU)
    fun _ hzU hzV ↦ Set.disjoint_left.mp hdisj hzU hzV

/-- **Wilansky's non-Hausdorff $\mathrm{KC}$ compactification criterion**: if $X$ is a compactly
coherent $\mathrm{KC}$-space that is not weakly locally compact, then `OnePoint X` is a
non-Hausdorff $\mathrm{KC}$-space. -/
theorem KCSpace.onePoint_kcSpace_and_not_t2Space [CompactlyCoherentSpace X] [KCSpace X]
    (h : ¬ WeaklyLocallyCompactSpace X) :
    KCSpace (OnePoint X) ∧ ¬ T2Space (OnePoint X) :=
  ⟨KCSpace.onePoint_kcSpace_of_compactlyCoherentSpace,
   not_t2Space_onePoint_of_not_weaklyLocallyCompactSpace h⟩

end OnePointKCSeparation

end TopologicalSpace

/-! ### 5. Ordinal Smallness and Separating `[Nontrivial]` Witnesses -/

/-- The closed ordinal interval `[0, ω₁]` is `0`-small (`Small.{0}`). -/
theorem Ordinal.small_Iic_omega_one : Small.{0} (Set.Iic (Ordinal.omega.{0} 1)) := by
  refine Cardinal.small_of_lift_mk_le_lift (c := Cardinal.aleph.{0} 1) ?_
  have hsub : Cardinal.mk (Set.Iic (Ordinal.omega.{0} 1)) ≤
      Cardinal.mk (Set.Iio (Ordinal.omega.{0} 1 + 1)) :=
    Cardinal.mk_le_mk_of_subset fun _ hx ↦ Set.mem_Iio.mpr (Order.lt_add_one_iff.mpr hx)
  have hcard : (Ordinal.omega.{0} 1 + 1).card = Cardinal.aleph.{0} 1 := by
    rw [Ordinal.card_add_one, Ordinal.card_omega]
    exact Cardinal.add_one_of_aleph0_le (Cardinal.aleph0_le_aleph 1)
  have hIio : Cardinal.mk (Set.Iio (Ordinal.omega.{0} 1 + 1)) =
      Cardinal.lift.{1} (Cardinal.aleph.{0} 1) := by
    rw [Ordinal.cardinalMk_Iio, hcard]
  simpa only [Cardinal.lift_uzero, hIio] using Cardinal.lift_le.{0}.mpr hsub

namespace TopologicalSpace

section Witnesses

/-- Positive `[Nontrivial]` witness: Euclidean $\mathbb{R}$ is $k_1$-Hausdorff. -/
theorem k1HausdorffSpace_real : K1HausdorffSpace ℝ := inferInstance

/-- Positive `[Nontrivial]` witness: `ℝ` with the cocountable topology is $k_1$-Hausdorff. -/
theorem k1HausdorffSpace_withTopology_cocountableTopology_real :
    K1HausdorffSpace (WithTopology ℝ (cocountableTopology ℝ)) := inferInstance

/-- Negative `[Nontrivial]` witness: `OnePoint ℚ` is not $k_1$-Hausdorff. -/
theorem not_k1HausdorffSpace_onePoint_rat : ¬ K1HausdorffSpace (OnePoint ℚ) := by
  intro h
  have hT2univ : T2Space (Set.univ : Set (OnePoint ℚ)) :=
    h.t2Space_of_isCompact isCompact_univ
  have hT2 : T2Space (OnePoint ℚ) :=
    (Homeomorph.Set.univ (OnePoint ℚ)).symm.isEmbedding.t2Space
  exact OnePoint.not_t2Space_rat hT2

/-- Negative `[Nontrivial]` witness: `ℝ` with the cocountable topology is not Hausdorff. -/
theorem not_t2Space_withTopology_cocountableTopology_real :
    ¬ T2Space (WithTopology ℝ (cocountableTopology ℝ)) :=
  not_t2Space_withTopology_cocountableTopology ℝ

/-- Strictness between $T_2$ and $k_1$-Hausdorff: `ℝ` with the cocountable topology is a
nontrivial $k_1$-Hausdorff space that is not Hausdorff (`¬ T2Space`). -/
theorem exists_nontrivial_k1Hausdorff_not_t2 :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @K1HausdorffSpace X t ∧ ¬ @T2Space X t := by
  have : Nontrivial (WithTopology ℝ (cocountableTopology ℝ)) :=
    (WithTopology.equiv ℝ (cocountableTopology ℝ)).symm.injective.nontrivial
  exact ⟨WithTopology ℝ (cocountableTopology ℝ), inferInstance, this,
    k1HausdorffSpace_withTopology_cocountableTopology_real,
    not_t2Space_withTopology_cocountableTopology_real⟩

/-- Strictness between $k_1$-Hausdorff and weak Hausdorff / $\mathrm{KC}$: `OnePoint ℚ` is a
nontrivial weak Hausdorff $\mathrm{KC}$-space that is not $k_1$-Hausdorff. -/
theorem exists_nontrivial_weakHausdorff_kc_not_k1Hausdorff :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @WeakHausdorffSpace X t ∧ @KCSpace X t ∧ ¬ @K1HausdorffSpace X t := by
  have hkc : KCSpace (OnePoint ℚ) := ⟨fun _ hC ↦ OnePoint.isClosed_of_isCompact hC⟩
  exact ⟨OnePoint ℚ, inferInstance, inferInstance, inferInstance, hkc,
    not_k1HausdorffSpace_onePoint_rat⟩

/-- Strictness between $\mathrm{KC}$ and $k_2$-Hausdorff / $\mathrm{US}$: the one-point
compactification of `ℝ` with the cocountable topology is nontrivial, $k_2$-Hausdorff, and
$\mathrm{US}$, yet not $\mathrm{KC}$. -/
theorem exists_nontrivial_uK2Hausdorff_not_kc :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @K2HausdorffSpace X t ∧ @USSpace X t ∧ ¬ @KCSpace X t := by
  let R := WithTopology ℝ (cocountableTopology ℝ)
  have hRnt : Nontrivial R :=
    (WithTopology.equiv ℝ (cocountableTopology ℝ)).symm.injective.nontrivial
  have hOnt : Nontrivial (OnePoint R) := by
    obtain ⟨r⟩ := hRnt.to_nonempty
    exact ⟨⟨(r : OnePoint R), ∞, OnePoint.coe_ne_infty r⟩⟩
  have hK2 : K2HausdorffSpace (OnePoint R) := KCSpace.onePoint_uK2HausdorffSpace
  have hUS : USSpace (OnePoint R) := KCSpace.onePoint_usSpace
  refine ⟨OnePoint R, inferInstance, hOnt, hK2, hUS, fun hkc ↦ ?_⟩
  let x₀ : R := WithTopology.toTopology (cocountableTopology ℝ) (0 : ℝ)
  let C : Set (OnePoint R) := {(x₀ : OnePoint R)}ᶜ
  have hCcomp : IsCompact C := isCompact_iff_finite_subcover.mpr fun U hUo hcov ↦ by
    classical
    have hinfC : (∞ : OnePoint R) ∈ C := fun h ↦ OnePoint.infty_ne_coe x₀ h
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov hinfC)
    have hK₀comp : IsCompact (((↑) : R → OnePoint R) ⁻¹' U i₀)ᶜ :=
      ((OnePoint.isOpen_iff_of_mem hi₀).mp (hUo i₀)).2
    have hK₀fin : (((↑) : R → OnePoint R) ⁻¹' U i₀)ᶜ.Finite :=
      IsAnticompactSpace.finite_of_isCompact hK₀comp
    have hdiff_fin : (C \ U i₀).Finite := by
      refine (hK₀fin.image ((↑) : R → OnePoint R)).subset fun z hz ↦ ?_
      rcases z with _ | r
      · exact False.elim (hz.2 hi₀)
      · exact ⟨r, fun hr ↦ hz.2 hr, rfl⟩
    obtain ⟨t, ht⟩ := hdiff_fin.isCompact.elim_finite_subcover U hUo fun z hz ↦
      hcov hz.1
    refine ⟨insert i₀ t, fun z hz ↦ ?_⟩
    by_cases hz₀ : z ∈ U i₀
    · exact Set.mem_biUnion (Finset.mem_insert_self i₀ t) hz₀
    · obtain ⟨i, hit, hzi⟩ := Set.mem_iUnion₂.mp (ht ⟨hz, hz₀⟩)
      exact Set.mem_biUnion (Finset.mem_insert_of_mem hit) hzi
  have hCcl : IsClosed C := hkc.isClosed_of_isCompact hCcomp
  have hopen_pt : IsOpen ({x₀} : Set R) := by
    have h1 : IsOpen ({(x₀ : OnePoint R)} : Set (OnePoint R)) := by
      simpa [C] using hCcl.isOpen_compl
    have h2 : IsOpen (((↑) : R → OnePoint R) ⁻¹' {(x₀ : OnePoint R)}) :=
      (OnePoint.isOpen_iff_of_notMem (OnePoint.infty_ne_coe x₀)).mp h1
    have hpre : (((↑) : R → OnePoint R) ⁻¹' {(x₀ : OnePoint R)}) = {x₀} := by
      ext y
      simp
    exact hpre ▸ h2
  rw [WithTopology.isOpen_iff, isOpen_cocountableTopology_iff] at hopen_pt
  rcases hopen_pt with hemp | hcnt
  · have hmem : (0 : ℝ) ∈ WithTopology.toTopology (cocountableTopology ℝ) ⁻¹' {x₀} := rfl
    rw [hemp] at hmem
    exact hmem
  · have huniv : (Set.univ : Set ℝ) ⊆
        {0} ∪ (WithTopology.toTopology (cocountableTopology ℝ) ⁻¹' {x₀})ᶜ := fun r _ ↦ by
      by_cases hr : r = 0
      · exact Or.inl hr
      · exact Or.inr fun hmem ↦ hr (WithTopology.toTopology_injective _ hmem)
    exact not_countable_univ (((Set.countable_singleton 0).union hcnt).mono huniv)

/-- Positive `[Nontrivial]` ordinal witness: `Set.Iic (Ordinal.omega.{0} 1)` is nontrivial,
uncountable, compact, Hausdorff, $k_1$-Hausdorff, and `Small.{0}`. -/
theorem compact_t2_Iic_omega_one :
    Nontrivial (Set.Iic (Ordinal.omega.{0} 1)) ∧
      Uncountable (Set.Iic (Ordinal.omega.{0} 1)) ∧
      CompactSpace (Set.Iic (Ordinal.omega.{0} 1)) ∧
      T2Space (Set.Iic (Ordinal.omega.{0} 1)) ∧
      K1HausdorffSpace (Set.Iic (Ordinal.omega.{0} 1)) ∧
      Small.{0} (Set.Iic (Ordinal.omega.{0} 1)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
   Ordinal.small_Iic_omega_one⟩

end Witnesses

end TopologicalSpace
