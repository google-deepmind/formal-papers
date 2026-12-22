module

public import PaperLib.Topology.Metrizable.Submetrizable
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.WithTopology

import TauCeti.Topology.Separation.Sigma

/-!
# Regular Open Subsets and Semiregular Separation Axioms

This module develops regular open subsets (`TopologicalSpace.IsRegularOpen`) of a topological space
together with their interior-closure calculus, introduces semi-Hausdorff
(`TopologicalSpace.IsSemiHausdorffSpace`), semiregular (`TopologicalSpace.IsSemiregularSpace`), and
$T_{\frac{1}{2} 3}$ (`TopologicalSpace.IsSemiregularT1Space`) spaces as `Prop` mixin classes,
establishes regular open basis characterizations (`TopologicalSpace.isSemiregularSpace_tfae`) and
permanence under homeomorphisms, open embeddings, binary products, arbitrary `Pi` products, and
indexed disjoint unions, proves the separation hierarchy implications connecting $T_1$,
semi-Hausdorff, $T_2$, functionally Hausdorff, semiregular, regular, completely regular,
$T_{\frac{1}{2} 3}$, $T_3$, and Tychonoff ($T_{3\frac{1}{2}}$) spaces, and exhibits positive and
negative witnesses on Euclidean $\mathbb{R}$, Sierpiński space `Prop`, the cofinite topology on
$\mathbb{N}$, and the indiscrete topology on $\mathbb{N}$.

## Main declarations

- `TopologicalSpace.IsRegularOpen`, `TopologicalSpace.isRegularOpen_def`,
  `TopologicalSpace.isRegularOpen_iff`:
  regular open subsets $U \subseteq X$ satisfying $\mathrm{int}(\overline{U}) = U$, together with
  openness, clopen inclusion, interior-closure idempotence, exterior regular openness, finite
  intersection closure, continuous open map preimages, homeomorphism transport, product closure, and
  interval witnesses (`TopologicalSpace.isRegularOpen_Ioo`,
  `TopologicalSpace.isRegularOpen_Ioo_zero_one`,
  `TopologicalSpace.not_isRegularOpen_Ioo_union_Ioo`).
- `TopologicalSpace.IsSemiHausdorffSpace`, `TopologicalSpace.isSemiHausdorffSpace_iff`,
  `TopologicalSpace.IsSemiregularSpace`, `TopologicalSpace.isSemiregularSpace_iff`,
  `TopologicalSpace.IsSemiregularT1Space`, `TopologicalSpace.isSemiregularT1Space_iff`:
  mixin classes for semi-Hausdorff ($T_{\frac{1}{2} 2}$), semiregular ($\frac{1}{2}R$), and
  $T_{\frac{1}{2} 3}$ topological spaces.
- `TopologicalSpace.isSemiHausdorffSpace_iff_exists_isRegularOpen`,
  `TopologicalSpace.t2Space_iff_exists_disjoint_isRegularOpen`,
  `TopologicalSpace.isFunctionallyHausdorff_iff_exists_continuous_Icc`,
  `TopologicalSpace.isSemiregularSpace_iff_exists_isRegularOpen`,
  `TopologicalSpace.isSemiregularSpace_iff_hasBasis_isRegularOpen`,
  `TopologicalSpace.isSemiregularSpace_iff_isTopologicalBasis_isRegularOpen`,
  `TopologicalSpace.isSemiregularSpace_tfae`:
  regular open separation, $[0, 1]$-valued functional Hausdorffness, and the four-way equivalence
  between semiregularity and regular open neighborhood/topological bases.
- `Homeomorph.isSemiHausdorffSpace_iff`, `Homeomorph.isSemiregularSpace_iff`,
  `Homeomorph.isSemiregularT1Space_iff`, `Topology.IsOpenEmbedding.isSemiHausdorffSpace`,
  `Topology.IsOpenEmbedding.isSemiregularSpace`, `Topology.IsOpenEmbedding.isSemiregularT1Space`,
  `TopologicalSpace.instIsSemiHausdorffSpaceProd`, `TopologicalSpace.instIsSemiregularSpaceProd`,
  `TopologicalSpace.instIsSemiregularT1SpaceProd`, `TopologicalSpace.instIsSemiHausdorffSpacePi`,
  `TopologicalSpace.instIsSemiregularSpacePi`, `TopologicalSpace.instIsSemiregularT1SpacePi`,
  `TopologicalSpace.instIsSemiHausdorffSpaceSigma`, `TopologicalSpace.instIsSemiregularSpaceSigma`,
  `TopologicalSpace.instIsSemiregularT1SpaceSigma`:
  permanence under homeomorphisms, open embeddings, binary and arbitrary products, and disjoint
  unions.
- `TopologicalSpace.IsSemiHausdorffSpace.t1Space`,
  `TopologicalSpace.instIsSemiHausdorffSpaceOfT2Space`,
  `TopologicalSpace.isSemiHausdorffSpace_of_t2Space`,
  `TopologicalSpace.IsFunctionallyHausdorff.isSemiHausdorffSpace`,
  `TopologicalSpace.isFunctionallyHausdorff_of_t35Space`,
  `TopologicalSpace.instIsSemiregularSpaceOfRegularSpace`,
  `TopologicalSpace.isSemiregularSpace_of_regularSpace`,
  `TopologicalSpace.instIsSemiHausdorffSpaceOfIsSemiregularT1Space`,
  `TopologicalSpace.IsSemiregularT1Space.isSemiHausdorffSpace`,
  `TopologicalSpace.instIsSemiregularT1SpaceOfT3Space`,
  `TopologicalSpace.isSemiregularT1Space_of_t3Space`:
  implications in the semiregular separation hierarchy.
- `TopologicalSpace.isSemiHausdorffSpace_real`, `TopologicalSpace.isSemiregularSpace_real`,
  `TopologicalSpace.isSemiregularT1Space_real`, `TopologicalSpace.not_isSemiHausdorffSpace_prop`,
  `TopologicalSpace.not_isSemiregularSpace_prop`, `TopologicalSpace.not_isSemiregularT1Space_prop`,
  `TopologicalSpace.interior_closure_eq_univ_of_mem_nhds_cofiniteTopology`,
  `TopologicalSpace.not_isSemiHausdorffSpace_cofiniteTopology_nat`,
  `TopologicalSpace.not_isSemiregularSpace_cofiniteTopology_nat`,
  `TopologicalSpace.not_isSemiregularT1Space_cofiniteTopology_nat`,
  `TopologicalSpace.completelyRegularSpace_of_indiscreteTopology`,
  `TopologicalSpace.isSemiregularSpace_withTopology_top_nat`,
  `TopologicalSpace.not_isSemiregularT1Space_withTopology_top_nat`:
  Euclidean, Sierpiński, cofinite, and indiscrete separation witnesses.
-/

public section

namespace TopologicalSpace

open Filter Set Topology

section RegularOpen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $U$ of a topological space $X$ is *regular open* if it equals the interior of its
closure, i.e., $\mathrm{int}(\overline{U}) = U$. -/
def IsRegularOpen (U : Set X) : Prop :=
  interior (closure U) = U

/-- Explicit equational unfolding of `TopologicalSpace.IsRegularOpen`. -/
lemma isRegularOpen_def (U : Set X) :
    IsRegularOpen U = (interior (closure U) = U) := by
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsRegularOpen`. -/
@[simp, grind =]
lemma isRegularOpen_iff {U : Set X} :
    IsRegularOpen U ↔ interior (closure U) = U := by
  rfl

/-- For a regular open subset $U \subseteq X$, the interior of $\overline{U}$ equals $U$. -/
lemma IsRegularOpen.interior_closure {U : Set X} (hU : IsRegularOpen U) :
    interior (closure U) = U :=
  hU

/-- Every regular open subset of a topological space is open. -/
theorem IsRegularOpen.isOpen {U : Set X} (hU : IsRegularOpen U) : IsOpen U :=
  hU.interior_closure ▸ isOpen_interior

end RegularOpen

end TopologicalSpace

/-- Every clopen subset of a topological space is regular open. -/
theorem IsClopen.isRegularOpen {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsClopen U) :
    TopologicalSpace.IsRegularOpen U := by
  rw [TopologicalSpace.isRegularOpen_iff, hU.isClosed.closure_eq, hU.isOpen.interior_eq]

namespace TopologicalSpace

open Filter Set Topology

section RegularOpenCalculus

variable {X : Type*} [TopologicalSpace X]

/-- The empty subset of a topological space is regular open. -/
theorem isRegularOpen_empty : IsRegularOpen (∅ : Set X) := by
  simp

/-- The whole space is a regular open subset. -/
theorem isRegularOpen_univ : IsRegularOpen (Set.univ : Set X) := by
  simp

/-- A subset $U \subseteq X$ is regular open if and only if $U$ is open and
$\mathrm{int}(\overline{U}) \subseteq U$. -/
theorem isRegularOpen_iff_isOpen_and_interior_closure_subset {U : Set X} :
    IsRegularOpen U ↔ IsOpen U ∧ interior (closure U) ⊆ U :=
  ⟨fun hU ↦ ⟨hU.isOpen, hU.interior_closure.subset⟩,
    fun ⟨hUo, hsub⟩ ↦ Subset.antisymm hsub hUo.subset_interior_closure⟩

/-- For every subset $A \subseteq X$, the set $\mathrm{int}(\overline{A})$ is regular open. -/
theorem isRegularOpen_interior_closure (A : Set X) :
    IsRegularOpen (interior (closure A)) := by
  rw [isRegularOpen_iff]
  exact interior_closure_idem

private lemma closure_interior_closure_of_isOpen {U : Set X} (hU : IsOpen U) :
    closure (interior (closure U)) = closure U :=
  Subset.antisymm isClosed_closure.closure_interior_subset
    (closure_mono hU.subset_interior_closure)

/-- For every open subset $U \subseteq X$, the exterior $(\overline{U})^c$ is regular open. -/
theorem isRegularOpen_compl_closure_of_isOpen {U : Set X} (hU : IsOpen U) :
    IsRegularOpen (closure U)ᶜ := by
  rw [isRegularOpen_iff, closure_compl, interior_compl, closure_interior_closure_of_isOpen hU]

/-- The intersection of two regular open subsets is regular open. -/
theorem IsRegularOpen.inter {U V : Set X} (hU : IsRegularOpen U) (hV : IsRegularOpen V) :
    IsRegularOpen (U ∩ V) := by
  rw [isRegularOpen_iff_isOpen_and_interior_closure_subset]
  refine ⟨hU.isOpen.inter hV.isOpen, ?_⟩
  calc interior (closure (U ∩ V))
      ⊆ interior (closure U ∩ closure V) := interior_mono (closure_inter_subset_inter_closure U V)
    _ = interior (closure U) ∩ interior (closure V) := interior_inter
    _ = U ∩ V := by rw [hU.interior_closure, hV.interior_closure]

/-- A finite intersection of regular open subsets indexed by a finite set is regular open. -/
theorem isRegularOpen_biInter_finset {ι : Type*} (s : Finset ι) {U : ι → Set X}
    (hU : ∀ i ∈ s, IsRegularOpen (U i)) :
    IsRegularOpen (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hU a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

end RegularOpenCalculus

section RegularOpenPreimage

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Preimages of regular open sets under continuous open maps are regular open. -/
theorem IsRegularOpen.preimage {f : X → Y} (hf_open : IsOpenMap f) (hf_cont : Continuous f)
    {U : Set Y} (hU : IsRegularOpen U) :
    IsRegularOpen (f ⁻¹' U) := by
  rw [isRegularOpen_iff, ← hf_open.preimage_closure_eq_closure_preimage hf_cont,
    ← hf_open.preimage_interior_eq_interior_preimage hf_cont, hU.interior_closure]

private lemma isRegularOpen_image_of_isOpenEmbedding_of_isClosedEmbedding {f : X → Y}
    (hopen : IsOpenEmbedding f) (hclosed : IsClosedEmbedding f) {U : Set X}
    (hU : IsRegularOpen U) : IsRegularOpen (f '' U) := by
  rw [isRegularOpen_iff, hclosed.closure_image_eq]
  refine Subset.antisymm ?_
    (by
      simpa [hclosed.closure_image_eq] using
        (hopen.isOpenMap U hU.isOpen).subset_interior_closure)
  intro y hy
  rcases interior_subset hy with ⟨x, _, rfl⟩
  have hx : x ∈ f ⁻¹' interior (f '' closure U) := hy
  rw [hopen.isOpenMap.preimage_interior_eq_interior_preimage hopen.continuous,
    Set.preimage_image_eq _ hopen.injective, hU.interior_closure] at hx
  exact Set.mem_image_of_mem f hx

end RegularOpenPreimage

end TopologicalSpace

/-- Homeomorphisms preserve and reflect regular open subsets under preimage. -/
theorem Homeomorph.isRegularOpen_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {U : Set Y} :
    TopologicalSpace.IsRegularOpen (e ⁻¹' U) ↔ TopologicalSpace.IsRegularOpen U := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage e.isOpenMap e.continuous⟩
  have h' : TopologicalSpace.IsRegularOpen (e.symm ⁻¹' (e ⁻¹' U)) :=
    h.preimage e.symm.isOpenMap e.symm.continuous
  have heq : e.symm ⁻¹' (e ⁻¹' U) = U := by
    ext y
    simp
  rwa [heq] at h'

/-- Homeomorphisms preserve and reflect regular open subsets under direct image. -/
theorem Homeomorph.isRegularOpen_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {U : Set X} :
    TopologicalSpace.IsRegularOpen (e '' U) ↔ TopologicalSpace.IsRegularOpen U := by
  rw [e.image_eq_preimage_symm, e.symm.isRegularOpen_preimage]

namespace TopologicalSpace

open Filter Set Topology

section RegularOpenProdAndIntervals

/-- The product of two regular open subsets is regular open in the product topology. -/
theorem IsRegularOpen.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} {V : Set Y} (hU : IsRegularOpen U) (hV : IsRegularOpen V) :
    IsRegularOpen (U ×ˢ V) := by
  rw [isRegularOpen_iff, closure_prod_eq, interior_prod_eq, hU.interior_closure,
    hV.interior_closure]

/-- Every nonempty bounded open interval $(a, b) \subseteq \mathbb{R}$ ($a < b$) is regular open. -/
theorem isRegularOpen_Ioo {a b : ℝ} (hab : a < b) :
    IsRegularOpen (Set.Ioo a b) := by
  rw [isRegularOpen_iff, closure_Ioo hab.ne, interior_Icc]

/-- The unit open interval $(0, 1) \subseteq \mathbb{R}$ is regular open. -/
theorem isRegularOpen_Ioo_zero_one :
    IsRegularOpen (Set.Ioo (0 : ℝ) 1) :=
  isRegularOpen_Ioo zero_lt_one

/-- The punctured open interval $(0, 1) \cup (1, 2) \subseteq \mathbb{R}$ is open, nonempty, and
proper, yet is not regular open because $1$ belongs to the interior of its closure $[0, 2]$. -/
theorem not_isRegularOpen_Ioo_union_Ioo :
    ¬ IsRegularOpen (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2) := by
  intro h
  have hcl : closure (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2) = Set.Icc 0 2 := by
    rw [closure_union, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
    exact Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have hmem : (1 : ℝ) ∈ interior (closure (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2)) := by
    rw [hcl, interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  rw [h.interior_closure] at hmem
  rcases hmem with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith

end RegularOpenProdAndIntervals

section SemiregularAxiomsAndBases

/-- A topological space $X$ is *semi-Hausdorff* (or a *$T_{\frac{1}{2} 2}$-space*) if for any two
distinct points $x \neq y$ in $X$, there exists a neighborhood $U \in \mathcal{N}(x)$ such that
$y \notin \mathrm{int}(\overline{U})$. -/
class IsSemiHausdorffSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Any two distinct points $x \neq y$ admit $U \in \mathcal{N}(x)$ with
  $y \notin \mathrm{int}(\overline{U})$. -/
  exists_nhds_notMem_interior_closure :
    ∀ ⦃x y : X⦄, x ≠ y → ∃ U ∈ 𝓝 x, y ∉ interior (closure U)

/-- Unfolding characterization of `TopologicalSpace.IsSemiHausdorffSpace`. -/
@[grind =]
lemma isSemiHausdorffSpace_iff {X : Type*} [TopologicalSpace X] :
    IsSemiHausdorffSpace X ↔ ∀ ⦃x y : X⦄, x ≠ y → ∃ U ∈ 𝓝 x, y ∉ interior (closure U) :=
  ⟨fun h ↦ h.exists_nhds_notMem_interior_closure, fun h ↦ ⟨h⟩⟩

/-- A topological space $X$ is *semiregular* (or a *$\frac{1}{2}R$-space*) if for every point
$x \in X$ and every neighborhood $O \in \mathcal{N}(x)$, there exists a neighborhood
$U \in \mathcal{N}(x)$ such that $\mathrm{int}(\overline{U}) \subseteq O$. -/
class IsSemiregularSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every neighborhood $O \in \mathcal{N}(x)$ contains a neighborhood $U \in \mathcal{N}(x)$ with
  $\mathrm{int}(\overline{U}) \subseteq O$. -/
  exists_nhds_interior_closure_subset :
    ∀ (x : X) (O : Set X), O ∈ 𝓝 x → ∃ U ∈ 𝓝 x, interior (closure U) ⊆ O

/-- Unfolding characterization of `TopologicalSpace.IsSemiregularSpace`. -/
@[grind =]
lemma isSemiregularSpace_iff {X : Type*} [TopologicalSpace X] :
    IsSemiregularSpace X ↔
      ∀ (x : X) (O : Set X), O ∈ 𝓝 x → ∃ U ∈ 𝓝 x, interior (closure U) ⊆ O :=
  ⟨fun h ↦ h.exists_nhds_interior_closure_subset, fun h ↦ ⟨h⟩⟩

/-- A topological space $X$ is a *$T_{\frac{1}{2} 3}$-space* if $X$ is both semiregular and a
$T_1$-space. -/
class IsSemiregularT1Space (X : Type*) [TopologicalSpace X] : Prop extends
    IsSemiregularSpace X, T1Space X

/-- Unfolding characterization of `TopologicalSpace.IsSemiregularT1Space`. -/
@[grind =]
lemma isSemiregularT1Space_iff {X : Type*} [TopologicalSpace X] :
    IsSemiregularT1Space X ↔ IsSemiregularSpace X ∧ T1Space X :=
  ⟨fun h ↦ ⟨h.toIsSemiregularSpace, h.toT1Space⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsSemiregularT1Space.mk X _ h₁ h₂⟩

variable {X : Type*} [TopologicalSpace X]

/-- A topological space $X$ is semi-Hausdorff if and only if for any two distinct points $x \neq y$
in $X$, there exists a regular open subset $U \subseteq X$ with $x \in U$ and $y \notin U$. -/
theorem isSemiHausdorffSpace_iff_exists_isRegularOpen :
    IsSemiHausdorffSpace X ↔
      ∀ ⦃x y : X⦄, x ≠ y → ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ y ∉ U := by
  rw [isSemiHausdorffSpace_iff]
  refine ⟨fun hX x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · rcases hX hxy with ⟨V, hV, hy⟩
    rcases mem_nhds_iff.mp hV with ⟨V₀, hV₀V, hV₀_open, hxV₀⟩
    refine ⟨interior (closure V₀), isRegularOpen_interior_closure V₀,
      hV₀_open.subset_interior_closure hxV₀, ?_⟩
    exact fun hyU ↦ hy (interior_mono (closure_mono hV₀V) hyU)
  · rcases h hxy with ⟨U, hU, hxU, hyU⟩
    refine ⟨U, hU.isOpen.mem_nhds hxU, ?_⟩
    rwa [hU.interior_closure]

/-- A topological space $X$ is Hausdorff (`T2Space`) if and only if any two distinct points
$x \neq y$ in $X$ admit disjoint regular open neighborhoods. -/
theorem t2Space_iff_exists_disjoint_isRegularOpen :
    T2Space X ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        ∃ U V : Set X, IsRegularOpen U ∧ IsRegularOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  refine ⟨fun _ x y hxy ↦ ?_, fun h ↦ (t2Space_iff X).mpr fun x y hxy ↦ ?_⟩
  · rcases t2_separation hxy with ⟨U₀, V₀, hU₀, hV₀, hxU₀, hyV₀, hdisj⟩
    refine ⟨interior (closure U₀), interior (closure V₀), isRegularOpen_interior_closure U₀,
      isRegularOpen_interior_closure V₀, hU₀.subset_interior_closure hxU₀,
      hV₀.subset_interior_closure hyV₀, ?_⟩
    have hd₁ : Disjoint (interior (closure U₀)) V₀ :=
      (hdisj.closure_left hV₀).mono_left interior_subset
    exact (hd₁.closure_right isOpen_interior).mono_right interior_subset
  · rcases h hxy with ⟨U, V, hU, hV, hxU, hyV, hdisj⟩
    exact ⟨U, V, hU.isOpen, hV.isOpen, hxU, hyV, hdisj⟩

/-- A topological space $X$ is functionally Hausdorff if and only if any two distinct points
$x \neq y$ in $X$ can be separated by a continuous map $f : X \to [0, 1]$ into the unit closed
interval. -/
theorem isFunctionallyHausdorff_iff_exists_continuous_Icc :
    IsFunctionallyHausdorff X ↔
      ∀ ⦃x y : X⦄, x ≠ y → ∃ f : C(X, Set.Icc (0 : ℝ) 1), f x ≠ f y := by
  rw [isFunctionallyHausdorff_iff]
  refine ⟨fun hX x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · rcases hX hxy with ⟨g, hgy⟩
    have hdiff : g y - g x ≠ 0 := sub_ne_zero.mpr hgy.symm
    let φ : X → ℝ := fun z ↦ max 0 (min 1 ((g z - g x) / (g y - g x)))
    have hφ_cont : Continuous φ :=
      continuous_const.max (continuous_const.min ((g.continuous.sub continuous_const).div_const _))
    have hφ_mem : ∀ z, φ z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    refine ⟨⟨fun z ↦ ⟨φ z, hφ_mem z⟩, hφ_cont.subtype_mk hφ_mem⟩, ?_⟩
    intro heq
    have hval : φ x = φ y := congrArg Subtype.val heq
    have hx0 : φ x = 0 := by simp [φ]
    have hy1 : φ y = 1 := by simp [φ, div_self hdiff]
    linarith
  · rcases h hxy with ⟨f, hfy⟩
    exact ⟨⟨fun z ↦ (f z : ℝ), continuous_subtypeVal.comp f.continuous⟩,
      fun heq ↦ hfy (Subtype.ext heq)⟩

/-- A topological space $X$ is semiregular if and only if every neighborhood of every point $x$
contains a regular open neighborhood of $x$. -/
theorem isSemiregularSpace_iff_exists_isRegularOpen :
    IsSemiregularSpace X ↔
      ∀ (x : X) (O : Set X), O ∈ 𝓝 x → ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ U ⊆ O := by
  rw [isSemiregularSpace_iff]
  refine ⟨fun hX x O hO ↦ ?_, fun h x O hO ↦ ?_⟩
  · rcases hX x O hO with ⟨V, hV, hVO⟩
    rcases mem_nhds_iff.mp hV with ⟨V₀, hV₀V, hV₀_open, hxV₀⟩
    exact ⟨interior (closure V₀), isRegularOpen_interior_closure V₀,
      hV₀_open.subset_interior_closure hxV₀, (interior_mono (closure_mono hV₀V)).trans hVO⟩
  · rcases h x O hO with ⟨U, hU, hxU, hUO⟩
    refine ⟨U, hU.isOpen.mem_nhds hxU, ?_⟩
    rwa [hU.interior_closure]

/-- A topological space $X$ is semiregular if and only if at every point $x \in X$, the regular
open sets containing $x$ form a basis of the neighborhood filter $\mathcal{N}(x)$. -/
theorem isSemiregularSpace_iff_hasBasis_isRegularOpen :
    IsSemiregularSpace X ↔
      ∀ x : X, (𝓝 x).HasBasis (fun U : Set X ↦ x ∈ U ∧ IsRegularOpen U) id := by
  rw [isSemiregularSpace_iff_exists_isRegularOpen]
  refine ⟨fun h x ↦ Filter.hasBasis_iff.mpr fun O ↦ ⟨fun hO ↦ ?_, ?_⟩, fun h x O hO ↦ ?_⟩
  · rcases h x O hO with ⟨U, hU, hxU, hUO⟩
    exact ⟨U, ⟨hxU, hU⟩, hUO⟩
  · rintro ⟨U, ⟨hxU, hU⟩, hUO⟩
    exact mem_of_superset (hU.isOpen.mem_nhds hxU) hUO
  · rcases (Filter.hasBasis_iff.mp (h x) O).mp hO with ⟨U, ⟨hxU, hU⟩, hUO⟩
    exact ⟨U, hU, hxU, hUO⟩

/-- A topological space $X$ is semiregular if and only if the family of regular open subsets of $X$
forms a topological basis of $X$. -/
theorem isSemiregularSpace_iff_isTopologicalBasis_isRegularOpen :
    IsSemiregularSpace X ↔ IsTopologicalBasis {U : Set X | IsRegularOpen U} := by
  rw [isSemiregularSpace_iff_exists_isRegularOpen]
  refine ⟨fun h ↦ isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ hU.isOpen)
    fun x O hxO hO ↦ ?_, fun hb x O hO ↦ ?_⟩
  · rcases h x O (hO.mem_nhds hxO) with ⟨U, hU, hxU, hUO⟩
    exact ⟨U, hU, hxU, hUO⟩
  · rcases mem_nhds_iff.mp hO with ⟨O₀, hO₀O, hO₀_open, hxO₀⟩
    rcases hb.exists_subset_of_mem_open hxO₀ hO₀_open with ⟨U, hU, hxU, hUO₀⟩
    exact ⟨U, hU, hxU, hUO₀.trans hO₀O⟩

variable (X) in
/-- For a topological space $X$, semiregularity is equivalent to refinement of every neighborhood
by a regular open neighborhood, existence of a regular open neighborhood basis at every point, and
the collection of regular open subsets forming a topological basis of $X$. -/
theorem isSemiregularSpace_tfae :
    List.TFAE [IsSemiregularSpace X,
      ∀ (x : X) (O : Set X), O ∈ 𝓝 x → ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ U ⊆ O,
      ∀ x : X, (𝓝 x).HasBasis (fun U : Set X ↦ x ∈ U ∧ IsRegularOpen U) id,
      IsTopologicalBasis {U : Set X | IsRegularOpen U}] := by
  tfae_have 1 ↔ 2 := isSemiregularSpace_iff_exists_isRegularOpen
  tfae_have 1 ↔ 3 := isSemiregularSpace_iff_hasBasis_isRegularOpen
  tfae_have 1 ↔ 4 := isSemiregularSpace_iff_isTopologicalBasis_isRegularOpen
  tfae_finish

end SemiregularAxiomsAndBases

end TopologicalSpace

section PermanenceHomeomorphAndOpenEmbedding

open Filter Set Topology

/-- Semi-Hausdorffness is inherited along any open embedding $j : X \hookrightarrow Y$. -/
theorem Topology.IsOpenEmbedding.isSemiHausdorffSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [hY : TopologicalSpace.IsSemiHausdorffSpace Y] {j : X → Y}
    (hj : IsOpenEmbedding j) : TopologicalSpace.IsSemiHausdorffSpace X := by
  rw [TopologicalSpace.isSemiHausdorffSpace_iff_exists_isRegularOpen] at hY ⊢
  intro x y hxy
  rcases hY (hj.injective.ne hxy) with ⟨U, hU, hjx, hjy⟩
  exact ⟨j ⁻¹' U, hU.preimage hj.isOpenMap hj.continuous, hjx, hjy⟩

/-- Semiregularity is inherited along any open embedding $j : X \hookrightarrow Y$. -/
theorem Topology.IsOpenEmbedding.isSemiregularSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [hY : TopologicalSpace.IsSemiregularSpace Y] {j : X → Y}
    (hj : IsOpenEmbedding j) : TopologicalSpace.IsSemiregularSpace X := by
  rw [TopologicalSpace.isSemiregularSpace_iff_exists_isRegularOpen] at hY ⊢
  intro x O hO
  rcases mem_nhds_iff.mp hO with ⟨O₀, hO₀O, hO₀o, hxO₀⟩
  rcases hY (j x) (j '' O₀) ((hj.isOpenMap O₀ hO₀o).mem_nhds (Set.mem_image_of_mem j hxO₀)) with
    ⟨U, hU, hjxU, hUO₀⟩
  refine ⟨j ⁻¹' U, hU.preimage hj.isOpenMap hj.continuous, hjxU, fun z hz ↦ ?_⟩
  rcases hUO₀ hz with ⟨w, hwO₀, hwz⟩
  exact hO₀O (hj.injective hwz ▸ hwO₀)

/-- The $T_{\frac{1}{2} 3}$ separation property is inherited along any open embedding
$j : X \hookrightarrow Y$. -/
theorem Topology.IsOpenEmbedding.isSemiregularT1Space {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace.IsSemiregularT1Space Y] {j : X → Y}
    (hj : IsOpenEmbedding j) : TopologicalSpace.IsSemiregularT1Space X :=
  have := hj.isSemiregularSpace
  have := hj.isEmbedding.t1Space
  ⟨⟩

/-- Semi-Hausdorffness is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.isSemiHausdorffSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsSemiHausdorffSpace X ↔ TopologicalSpace.IsSemiHausdorffSpace Y :=
  ⟨fun hX ↦ @Topology.IsOpenEmbedding.isSemiHausdorffSpace Y X _ _ hX _ e.symm.isOpenEmbedding,
    fun hY ↦ @Topology.IsOpenEmbedding.isSemiHausdorffSpace X Y _ _ hY _ e.isOpenEmbedding⟩

/-- Semiregularity is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.isSemiregularSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsSemiregularSpace X ↔ TopologicalSpace.IsSemiregularSpace Y :=
  ⟨fun hX ↦ @Topology.IsOpenEmbedding.isSemiregularSpace Y X _ _ hX _ e.symm.isOpenEmbedding,
    fun hY ↦ @Topology.IsOpenEmbedding.isSemiregularSpace X Y _ _ hY _ e.isOpenEmbedding⟩

/-- The $T_{\frac{1}{2} 3}$ separation property is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.isSemiregularT1Space_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsSemiregularT1Space X ↔ TopologicalSpace.IsSemiregularT1Space Y :=
  ⟨fun hX ↦ @Topology.IsOpenEmbedding.isSemiregularT1Space Y X _ _ hX _ e.symm.isOpenEmbedding,
    fun hY ↦ @Topology.IsOpenEmbedding.isSemiregularT1Space X Y _ _ hY _ e.isOpenEmbedding⟩

end PermanenceHomeomorphAndOpenEmbedding

namespace TopologicalSpace

open Filter Set Topology

section PermanenceProductsAndSigma

/-- The binary product of two semi-Hausdorff spaces is semi-Hausdorff. -/
instance instIsSemiHausdorffSpaceProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [hX : IsSemiHausdorffSpace X] [hY : IsSemiHausdorffSpace Y] :
    IsSemiHausdorffSpace (X × Y) := by
  rw [isSemiHausdorffSpace_iff_exists_isRegularOpen] at hX hY ⊢
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
    rcases hY h2 with ⟨V, hV, hpV, hqV⟩
    exact ⟨Set.univ ×ˢ V, isRegularOpen_univ.prod hV, ⟨trivial, hpV⟩, fun h ↦ hqV h.2⟩
  · rcases hX h1 with ⟨U, hU, hpU, hqU⟩
    exact ⟨U ×ˢ Set.univ, hU.prod isRegularOpen_univ, ⟨hpU, trivial⟩, fun h ↦ hqU h.1⟩

/-- The binary product of two semiregular spaces is semiregular. -/
instance instIsSemiregularSpaceProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [hX : IsSemiregularSpace X] [hY : IsSemiregularSpace Y] :
    IsSemiregularSpace (X × Y) := by
  rw [isSemiregularSpace_iff_exists_isRegularOpen] at hX hY ⊢
  intro p O hO
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hO
  rcases hO with ⟨O₁, hO₁, O₂, hO₂, hsub⟩
  rcases hX p.1 O₁ hO₁ with ⟨U₁, hU₁, hp₁, hU₁O₁⟩
  rcases hY p.2 O₂ hO₂ with ⟨U₂, hU₂, hp₂, hU₂O₂⟩
  exact ⟨U₁ ×ˢ U₂, hU₁.prod hU₂, ⟨hp₁, hp₂⟩, (Set.prod_mono hU₁O₁ hU₂O₂).trans hsub⟩

/-- The binary product of two $T_{\frac{1}{2} 3}$-spaces is a $T_{\frac{1}{2} 3}$-space. -/
instance instIsSemiregularT1SpaceProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsSemiregularT1Space X] [IsSemiregularT1Space Y] :
    IsSemiregularT1Space (X × Y) :=
  ⟨⟩

/-- An arbitrary product $\prod_i Z_i$ of semi-Hausdorff spaces is semi-Hausdorff. -/
instance instIsSemiHausdorffSpacePi {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [hZ : ∀ i, IsSemiHausdorffSpace (Z i)] :
    IsSemiHausdorffSpace (∀ i, Z i) := by
  rw [isSemiHausdorffSpace_iff_exists_isRegularOpen]
  intro f g hfg
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := Function.ne_iff.mp hfg
  rcases (isSemiHausdorffSpace_iff_exists_isRegularOpen.mp (hZ i)) hi with ⟨U, hU, hfU, hgU⟩
  exact ⟨Function.eval i ⁻¹' U, hU.preimage (isOpenMap_eval i) (continuous_apply i), hfU, hgU⟩

/-- An arbitrary product $\prod_i Z_i$ of semiregular spaces is semiregular. -/
instance instIsSemiregularSpacePi {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [hZ : ∀ i, IsSemiregularSpace (Z i)] :
    IsSemiregularSpace (∀ i, Z i) := by
  rw [isSemiregularSpace_iff_exists_isRegularOpen]
  intro f O hO
  rw [nhds_pi, Filter.mem_pi'] at hO
  rcases hO with ⟨I, t, ht, hsub⟩
  have hex : ∀ i : ι, ∃ U : Set (Z i), IsRegularOpen U ∧ f i ∈ U ∧ U ⊆ t i :=
    fun i ↦ (isSemiregularSpace_iff_exists_isRegularOpen.mp (hZ i)) (f i) (t i) (ht i)
  choose U hU_reg hfU hUt using hex
  refine ⟨⋂ i ∈ I, Function.eval i ⁻¹' U i,
    isRegularOpen_biInter_finset I fun i _ ↦
      (hU_reg i).preimage (isOpenMap_eval i) (continuous_apply i),
    Set.mem_iInter₂.mpr fun i _ ↦ hfU i, ?_⟩
  refine Subset.trans ?_ hsub
  intro g hg i hi
  exact hUt i (Set.mem_iInter₂.mp hg i hi)

/-- An arbitrary product $\prod_i Z_i$ of $T_{\frac{1}{2} 3}$-spaces is a
$T_{\frac{1}{2} 3}$-space. -/
instance instIsSemiregularT1SpacePi {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [∀ i, IsSemiregularT1Space (Z i)] :
    IsSemiregularT1Space (∀ i, Z i) :=
  ⟨⟩

/-- An arbitrary disjoint union $\bigsqcup_i Z_i$ of semi-Hausdorff spaces is semi-Hausdorff. -/
instance instIsSemiHausdorffSpaceSigma {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [hZ : ∀ i, IsSemiHausdorffSpace (Z i)] :
    IsSemiHausdorffSpace (Σ i, Z i) := by
  rw [isSemiHausdorffSpace_iff_exists_isRegularOpen]
  rintro ⟨i, x⟩ ⟨j, y⟩ hne
  by_cases hij : i = j
  · subst hij
    have hxy : x ≠ y := fun h ↦ hne (congrArg (Sigma.mk i) h)
    rcases (isSemiHausdorffSpace_iff_exists_isRegularOpen.mp (hZ i)) hxy with ⟨U, hU, hxU, hyU⟩
    refine ⟨Sigma.mk i '' U,
      isRegularOpen_image_of_isOpenEmbedding_of_isClosedEmbedding
        IsOpenEmbedding.sigmaMk IsClosedEmbedding.sigmaMk hU,
      Set.mem_image_of_mem _ hxU, ?_⟩
    rintro ⟨w, hwU, hwy⟩
    exact hyU (sigma_mk_injective hwy ▸ hwU)
  · have hclopen : IsClopen (Set.range (Sigma.mk i : Z i → Σ k, Z k)) :=
      ⟨isClosed_range_sigmaMk, isOpen_range_sigmaMk⟩
    refine ⟨Set.range (Sigma.mk i), hclopen.isRegularOpen, ⟨x, rfl⟩, ?_⟩
    rintro ⟨w, hw⟩
    exact hij (congrArg Sigma.fst hw)

/-- An arbitrary disjoint union $\bigsqcup_i Z_i$ of semiregular spaces is semiregular. -/
instance instIsSemiregularSpaceSigma {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [hZ : ∀ i, IsSemiregularSpace (Z i)] :
    IsSemiregularSpace (Σ i, Z i) := by
  rw [isSemiregularSpace_iff_exists_isRegularOpen]
  rintro ⟨i, x⟩ O hO
  have hO' : Sigma.mk i ⁻¹' O ∈ 𝓝 x := continuous_sigmaMk.continuousAt.preimage_mem_nhds hO
  rcases (isSemiregularSpace_iff_exists_isRegularOpen.mp (hZ i)) x _ hO' with ⟨U, hU, hxU, hUO⟩
  refine ⟨Sigma.mk i '' U,
    isRegularOpen_image_of_isOpenEmbedding_of_isClosedEmbedding
      IsOpenEmbedding.sigmaMk IsClosedEmbedding.sigmaMk hU,
    Set.mem_image_of_mem _ hxU, ?_⟩
  rintro _ ⟨w, hwU, rfl⟩
  exact hUO hwU

/-- An arbitrary disjoint union $\bigsqcup_i Z_i$ of $T_{\frac{1}{2} 3}$-spaces is a
$T_{\frac{1}{2} 3}$-space. -/
instance instIsSemiregularT1SpaceSigma {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    [∀ i, IsSemiregularT1Space (Z i)] :
    IsSemiregularT1Space (Σ i, Z i) :=
  ⟨⟩

end PermanenceProductsAndSigma

section Hierarchy

/-- Every semi-Hausdorff space is a $T_1$-space. -/
theorem IsSemiHausdorffSpace.t1Space {X : Type*} [TopologicalSpace X]
    [hX : IsSemiHausdorffSpace X] : T1Space X where
  t1 x := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    rcases (isSemiHausdorffSpace_iff_exists_isRegularOpen.mp hX)
      (Set.mem_compl_singleton_iff.mp hy) with ⟨U, hU, hyU, hxU⟩
    exact mem_of_superset (hU.isOpen.mem_nhds hyU) fun z hz hzx ↦ hxU (hzx ▸ hz)

/-- Every Hausdorff (`T2Space`) space is semi-Hausdorff. -/
instance instIsSemiHausdorffSpaceOfT2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    IsSemiHausdorffSpace X := by
  rw [isSemiHausdorffSpace_iff_exists_isRegularOpen]
  intro x y hxy
  rcases t2Space_iff_exists_disjoint_isRegularOpen.mp ‹_› hxy with
    ⟨U, V, hU, _, hxU, hyV, hdisj⟩
  exact ⟨U, hU, hxU, fun hyU ↦ Set.disjoint_left.mp hdisj hyU hyV⟩

/-- Every Hausdorff (`T2Space`) space is semi-Hausdorff. -/
theorem isSemiHausdorffSpace_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    IsSemiHausdorffSpace X :=
  inferInstance

/-- Every functionally Hausdorff space is semi-Hausdorff. -/
theorem IsFunctionallyHausdorff.isSemiHausdorffSpace {X : Type*} [TopologicalSpace X]
    (hX : IsFunctionallyHausdorff X) : IsSemiHausdorffSpace X :=
  have := hX.t2Space
  isSemiHausdorffSpace_of_t2Space X

/-- Every Tychonoff (`T35Space`) space is functionally Hausdorff. -/
theorem isFunctionallyHausdorff_of_t35Space (X : Type*) [TopologicalSpace X] [T35Space X] :
    IsFunctionallyHausdorff X := by
  rw [isFunctionallyHausdorff_iff]
  intro x y hxy
  rcases separatesPoints_continuous_of_t35Space hxy with ⟨f, hf, hne⟩
  exact ⟨⟨f, hf⟩, hne⟩

/-- Every regular space is semiregular. -/
instance instIsSemiregularSpaceOfRegularSpace (X : Type*) [TopologicalSpace X] [RegularSpace X] :
    IsSemiregularSpace X where
  exists_nhds_interior_closure_subset x O hO := by
    rcases exists_mem_nhds_isClosed_subset hO with ⟨F, hF, hF_closed, hFO⟩
    refine ⟨F, hF, ?_⟩
    rw [hF_closed.closure_eq]
    exact interior_subset.trans hFO

/-- Every regular space is semiregular. -/
theorem isSemiregularSpace_of_regularSpace (X : Type*) [TopologicalSpace X] [RegularSpace X] :
    IsSemiregularSpace X :=
  inferInstance

/-- Every $T_{\frac{1}{2} 3}$-space is semi-Hausdorff. -/
instance instIsSemiHausdorffSpaceOfIsSemiregularT1Space (X : Type*) [TopologicalSpace X]
    [hX : IsSemiregularT1Space X] : IsSemiHausdorffSpace X where
  exists_nhds_notMem_interior_closure x y hxy := by
    rcases hX.exists_nhds_interior_closure_subset x {y}ᶜ
      (isOpen_compl_singleton.mem_nhds hxy) with ⟨U, hU, hUy⟩
    exact ⟨U, hU, fun hy ↦ hUy hy rfl⟩

/-- Every $T_{\frac{1}{2} 3}$-space is semi-Hausdorff. -/
theorem IsSemiregularT1Space.isSemiHausdorffSpace (X : Type*) [TopologicalSpace X]
    [IsSemiregularT1Space X] : IsSemiHausdorffSpace X :=
  inferInstance

/-- Every $T_3$-space is a $T_{\frac{1}{2} 3}$-space. -/
instance instIsSemiregularT1SpaceOfT3Space (X : Type*) [TopologicalSpace X] [T3Space X] :
    IsSemiregularT1Space X :=
  ⟨⟩

/-- Every $T_3$-space is a $T_{\frac{1}{2} 3}$-space. -/
theorem isSemiregularT1Space_of_t3Space (X : Type*) [TopologicalSpace X] [T3Space X] :
    IsSemiregularT1Space X :=
  inferInstance

end Hierarchy

section Witnesses

/-- The Euclidean line $\mathbb{R}$ is semi-Hausdorff. -/
theorem isSemiHausdorffSpace_real : IsSemiHausdorffSpace ℝ :=
  inferInstance

/-- The Euclidean line $\mathbb{R}$ is semiregular. -/
theorem isSemiregularSpace_real : IsSemiregularSpace ℝ :=
  inferInstance

/-- The Euclidean line $\mathbb{R}$ is a $T_{\frac{1}{2} 3}$-space. -/
theorem isSemiregularT1Space_real : IsSemiregularT1Space ℝ :=
  inferInstance

private lemma not_t1Space_prop : ¬ T1Space Prop := by
  intro h
  have ho : IsOpen ({True}ᶜ : Set Prop) := @isOpen_compl_singleton Prop _ h True
  have hmem : ({True}ᶜ : Set Prop) ∈ 𝓝 False := ho.mem_nhds (by simp)
  rw [nhds_false, Filter.mem_top] at hmem
  have htrue : True ∈ ({True}ᶜ : Set Prop) := hmem.symm ▸ trivial
  simp at htrue

/-- Sierpiński space (`Prop`) is not semi-Hausdorff. -/
theorem not_isSemiHausdorffSpace_prop : ¬ IsSemiHausdorffSpace Prop :=
  fun h ↦ not_t1Space_prop (@IsSemiHausdorffSpace.t1Space Prop _ h)

/-- Sierpiński space (`Prop`) is not semiregular. -/
theorem not_isSemiregularSpace_prop : ¬ IsSemiregularSpace Prop := by
  intro h
  rcases h.exists_nhds_interior_closure_subset True {True}
    (isOpen_singleton_true.mem_nhds rfl) with ⟨U, hU, hsub⟩
  have hT : True ∈ U := mem_of_mem_nhds hU
  have hcl : closure U = Set.univ := by
    ext q
    simp only [Set.mem_univ, iff_true]
    by_cases hq : q
    · exact subset_closure (eq_true hq ▸ hT)
    · rw [mem_closure_iff_nhds]
      intro V hV
      rw [eq_false hq, nhds_false, Filter.mem_top] at hV
      exact ⟨True, hV.symm ▸ trivial, hT⟩
  have hF : False ∈ interior (closure U) := by simp [hcl]
  exact False.elim (by simpa using hsub hF)

/-- Sierpiński space (`Prop`) is not a $T_{\frac{1}{2} 3}$-space. -/
theorem not_isSemiregularT1Space_prop : ¬ IsSemiregularT1Space Prop :=
  fun h ↦ not_isSemiregularSpace_prop h.toIsSemiregularSpace

/-- In the cofinite topology on an infinite type, every neighborhood of any point has dense
closure and therefore satisfies $\mathrm{int}(\overline{U}) = \mathrm{univ}$. -/
theorem interior_closure_eq_univ_of_mem_nhds_cofiniteTopology {α : Type*} [Infinite α]
    {x : CofiniteTopology α} {U : Set (CofiniteTopology α)} (hU : U ∈ 𝓝 x) :
    interior (closure U) = Set.univ := by
  have hfin_compl : (closure U)ᶜ.Finite :=
    (CofiniteTopology.mem_nhds_iff.mp hU).2.subset (compl_subset_compl.mpr subset_closure)
  have hcl : closure U = Set.univ := by
    rcases CofiniteTopology.isClosed_iff.mp isClosed_closure with h | hfin
    · exact h
    · exact False.elim (Set.infinite_univ (by simpa using hfin.union hfin_compl))
  simp [hcl]

/-- The cofinite topology on $\mathbb{N}$ is not semi-Hausdorff, refuting
$T_1 \Rightarrow T_{\frac{1}{2} 2}$. -/
theorem not_isSemiHausdorffSpace_cofiniteTopology_nat :
    ¬ IsSemiHausdorffSpace (CofiniteTopology ℕ) := by
  intro h
  have hne : CofiniteTopology.of (0 : ℕ) ≠ CofiniteTopology.of 1 :=
    CofiniteTopology.of.injective.ne (by decide)
  rcases h.exists_nhds_notMem_interior_closure hne with ⟨U, hU, hnot⟩
  rw [interior_closure_eq_univ_of_mem_nhds_cofiniteTopology hU] at hnot
  exact hnot trivial

/-- The cofinite topology on $\mathbb{N}$ is not semiregular. -/
theorem not_isSemiregularSpace_cofiniteTopology_nat :
    ¬ IsSemiregularSpace (CofiniteTopology ℕ) := by
  intro h
  have hne : CofiniteTopology.of (0 : ℕ) ≠ CofiniteTopology.of 1 :=
    CofiniteTopology.of.injective.ne (by decide)
  have hO : ({CofiniteTopology.of 1}ᶜ : Set (CofiniteTopology ℕ)) ∈ 𝓝 (CofiniteTopology.of 0) :=
    isOpen_compl_singleton.mem_nhds hne
  rcases h.exists_nhds_interior_closure_subset (CofiniteTopology.of 0) _ hO with ⟨U, hU, hsub⟩
  rw [interior_closure_eq_univ_of_mem_nhds_cofiniteTopology hU] at hsub
  exact hsub trivial rfl

/-- The cofinite topology on $\mathbb{N}$ is not a $T_{\frac{1}{2} 3}$-space. -/
theorem not_isSemiregularT1Space_cofiniteTopology_nat :
    ¬ IsSemiregularT1Space (CofiniteTopology ℕ) :=
  fun h ↦ not_isSemiregularSpace_cofiniteTopology_nat h.toIsSemiregularSpace

/-- Every indiscrete topological space is completely regular. -/
theorem completelyRegularSpace_of_indiscreteTopology {X : Type*} [TopologicalSpace X]
    [IndiscreteTopology X] : CompletelyRegularSpace X := by
  rw [completelyRegularSpace_iff]
  intro x K hK hxK
  have hK_open : IsOpen Kᶜ := hK.isOpen_compl
  rcases (IndiscreteTopology.isOpen_iff Kᶜ).mp hK_open with hempty | huniv
  · exact False.elim (hxK (compl_empty_iff.mp hempty ▸ trivial))
  · have hK_eq : K = ∅ := compl_univ_iff.mp huniv
    exact ⟨fun _ ↦ 0, continuous_const, rfl, by simp [hK_eq]⟩

/-- Endowing $\mathbb{N}$ with the indiscrete topology `⊤` via `WithTopology` yields a semiregular
space. -/
theorem isSemiregularSpace_withTopology_top_nat : IsSemiregularSpace (WithTopology ℕ ⊤) := by
  have : CompletelyRegularSpace (WithTopology ℕ ⊤) := completelyRegularSpace_of_indiscreteTopology
  exact isSemiregularSpace_of_regularSpace (WithTopology ℕ ⊤)

private lemma not_t0Space_withTopology_top_nat : ¬ T0Space (WithTopology ℕ ⊤) := by
  intro h
  have hsub : Subsingleton (WithTopology ℕ ⊤) :=
    (@subsingleton_iff_indiscreteTopology (WithTopology ℕ ⊤) _ h).mpr inferInstance
  exact not_subsingleton (WithTopology ℕ ⊤) hsub

/-- Endowing $\mathbb{N}$ with the indiscrete topology `⊤` via `WithTopology` yields a space that
is not a $T_{\frac{1}{2} 3}$-space, refuting $\frac{1}{2}R \Rightarrow T_{\frac{1}{2} 3}$. -/
theorem not_isSemiregularT1Space_withTopology_top_nat :
    ¬ IsSemiregularT1Space (WithTopology ℕ ⊤) :=
  fun h ↦ not_t0Space_withTopology_top_nat h.toT1Space.t0Space

/-- Non-vacuity witness: there exists a nontrivial topological space admitting a nonempty proper
regular open subset. -/
theorem exists_nontrivial_isRegularOpen :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ ∃ U : Set X, U.Nonempty ∧ U ≠ Set.univ ∧ @IsRegularOpen X t U :=
  ⟨ℝ, inferInstance, inferInstance, Set.Ioo 0 1, ⟨1 / 2, by norm_num, by norm_num⟩,
    fun h ↦ by
      have hmem : (2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := h.symm ▸ Set.mem_univ 2
      linarith [hmem.2],
    isRegularOpen_Ioo_zero_one⟩

/-- Non-tautology witness: there exists a nontrivial topological space admitting a nonempty proper
open subset that is not regular open. -/
theorem exists_nontrivial_not_isRegularOpen :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ≠ Set.univ ∧ ¬ @IsRegularOpen X t U :=
  ⟨ℝ, inferInstance, inferInstance, Set.Ioo 0 1 ∪ Set.Ioo 1 2, isOpen_Ioo.union isOpen_Ioo,
    ⟨1 / 2, Or.inl ⟨by norm_num, by norm_num⟩⟩,
    fun h ↦ by
      have hmem : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2 := h.symm ▸ Set.mem_univ 1
      rcases hmem with ⟨_, hlt⟩ | ⟨hgt, _⟩ <;> linarith,
    not_isRegularOpen_Ioo_union_Ioo⟩

end Witnesses

end TopologicalSpace
