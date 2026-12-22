module

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Compactness.LimitPointCompact

/-!
# Cover Stars, Cover-Separated Sets, and Strongly Star-Compact Spaces

This module develops the cover star operator $\mathrm{St}(S, \mathcal{U})$
(`TopologicalSpace.coverStar`), $\mathcal{U}$-separated subsets
(`TopologicalSpace.IsCoverSeparated`), and strongly star-compact topological spaces
(`TopologicalSpace.StronglyStarCompactSpace`, also called strongly $1$-starcompact spaces) following
Fleischman (1970) and van Douwen, Reed, Roscoe, and Tree (1991, *Topology Appl.* 39, 71--103).

We establish the algebraic, functorial, and openness properties of cover stars, prove via Zorn's
lemma that every family $\mathcal{U}$ admits a $\subseteq$-maximal $\mathcal{U}$-separated set $A$
and that $\mathrm{St}(A, \mathcal{U}) = X$ whenever $\bigcup \mathcal{U} = X$, deduce the
separated-set finiteness criterion for strong star-compactness, prove unconditionally (with zero
separation axioms) that every countably compact space has only finite $\mathcal{U}$-separated sets
for every open cover $\mathcal{U}$ and is therefore strongly star-compact, establish permanence
under continuous surjections, homeomorphisms, and discrete topologies, and construct the canonical
strictness and incomparability witnesses on `WithTopology α (cocountableTopology α)`,
`WithTopology ℝ (cocountableTopology ℝ)`, `ℕ`, and `ℕ × WithTopology Bool ⊤`.

## Main declarations

- `TopologicalSpace.coverStar`, `TopologicalSpace.mem_coverStar_iff`,
  `TopologicalSpace.coverStar_singleton`, `TopologicalSpace.preimage_coverStar_image`,
  `TopologicalSpace.subset_coverStar_of_sUnion_eq_univ`, `TopologicalSpace.isOpen_coverStar`:
  cover star operator $\mathrm{St}(S, \mathcal{U})$ and its algebraic, pullback, inflation, and
  openness API.
- `TopologicalSpace.IsCoverSeparated`,
  `TopologicalSpace.IsCoverSeparated.insert_of_notMem_coverStar`,
  `TopologicalSpace.exists_maximal_isCoverSeparated`,
  `TopologicalSpace.coverStar_eq_univ_of_maximal_isCoverSeparated`,
  `TopologicalSpace.exists_isCoverSeparated_and_coverStar_eq_univ`: $\mathcal{U}$-separated subsets
  and Zorn existence of maximal star-generating separated subsets.
- `TopologicalSpace.StronglyStarCompactSpace`, `TopologicalSpace.stronglyStarCompactSpace_iff`,
  `TopologicalSpace.stronglyStarCompactSpace_iff_finset`,
  `TopologicalSpace.stronglyStarCompactSpace_of_forall_isCoverSeparated_finite`,
  `TopologicalSpace.IsCoverSeparated.finite_of_countablyCompactSpace`,
  `TopologicalSpace.instStronglyStarCompactSpaceOfCountablyCompactSpace`,
  `TopologicalSpace.stronglyStarCompactSpace_of_compactSpace`,
  `TopologicalSpace.stronglyStarCompactSpace_of_seqCompactSpace`,
  `TopologicalSpace.stronglyStarCompactSpace_of_limitPointCompactSpace`,
  `TopologicalSpace.StronglyStarCompactSpace.of_surjective`,
  `TopologicalSpace.stronglyStarCompactSpace_congr`,
  `TopologicalSpace.stronglyStarCompactSpace_iff_finite_of_discreteTopology`: strongly star-compact
  spaces, the separation-free countable compactness bridge, and permanence properties.
- `TopologicalSpace.t1Space_cocountableTopology`,
  `TopologicalSpace.exists_singleton_coverStar_eq_univ_cocountableTopology`,
  `TopologicalSpace.stronglyStarCompactSpace_cocountableTopology`,
  `TopologicalSpace.not_limitPointCompactSpace_cocountableTopology`,
  `TopologicalSpace.not_countablyCompactSpace_cocountableTopology`,
  `TopologicalSpace.t1Space_cocountable_real`,
  `TopologicalSpace.stronglyStarCompactSpace_cocountable_real`,
  `TopologicalSpace.not_limitPointCompactSpace_cocountable_real`,
  `TopologicalSpace.not_countablyCompactSpace_cocountable_real`,
  `TopologicalSpace.not_stronglyStarCompactSpace_nat`,
  `TopologicalSpace.not_stronglyStarCompactSpace_nat_prod_indiscreteBool`,
  `TopologicalSpace.exists_nontrivial_t1Space_stronglyStarCompactSpace_not_limitPointCompactSpace`,
  `TopologicalSpace.exists_nontrivial_limitPointCompactSpace_not_stronglyStarCompactSpace`:
  cocountable strictness and separation counterexamples.

## References

* David V. Feldman, Alexander Wilce, *A Note on Compactness and Clique Size*, arXiv:2608.13320
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

/-! ### 1. Cover star operator -/

namespace TopologicalSpace

section CoverStar

variable {X Y : Type*} {x y : X} {s t : Set X} {𝒰 𝒱 : Set (Set X)}

/-- The *cover star* $\mathrm{St}(s, \mathcal{U})$ of a subset $s \subseteq X$ with respect to a
collection $\mathcal{U}$ of subsets of $X$ is the union of all $U \in \mathcal{U}$ that intersect
$s$ nontrivially. -/
def coverStar (s : Set X) (𝒰 : Set (Set X)) : Set X :=
  ⋃ U ∈ 𝒰, ⋃ (_ : (s ∩ U).Nonempty), U

/-- Explicit equational unfolding of `TopologicalSpace.coverStar`. -/
lemma coverStar_def (s : Set X) (𝒰 : Set (Set X)) :
    coverStar s 𝒰 = ⋃ U ∈ 𝒰, ⋃ (_ : (s ∩ U).Nonempty), U := by
  rfl

/-- A point $x$ belongs to $\mathrm{St}(s, \mathcal{U})$ if and only if some $U \in \mathcal{U}$
meets $s$ and contains $x$. -/
@[simp, grind =]
theorem mem_coverStar_iff :
    x ∈ coverStar s 𝒰 ↔ ∃ U ∈ 𝒰, (s ∩ U).Nonempty ∧ x ∈ U := by
  simp only [coverStar_def, mem_iUnion, exists_prop]

/-- The cover star of the empty set with respect to any family is empty. -/
@[simp]
theorem coverStar_empty_left (𝒰 : Set (Set X)) : coverStar (∅ : Set X) 𝒰 = ∅ := by
  ext x
  simp

/-- The cover star of any subset with respect to the empty family is empty. -/
@[simp]
theorem coverStar_empty_right (s : Set X) : coverStar s ∅ = ∅ := by
  ext x
  simp

/-- Monotonicity of `TopologicalSpace.coverStar` in the subset argument. -/
theorem coverStar_mono_left (hst : s ⊆ t) : coverStar s 𝒰 ⊆ coverStar t 𝒰 := by
  intro z hz
  rcases mem_coverStar_iff.mp hz with ⟨U, hU, hne, hzU⟩
  exact mem_coverStar_iff.mpr ⟨U, hU, hne.mono (inter_subset_inter_left U hst), hzU⟩

/-- Monotonicity of `TopologicalSpace.coverStar` in the cover argument. -/
theorem coverStar_mono_right (h𝒰𝒱 : 𝒰 ⊆ 𝒱) : coverStar s 𝒰 ⊆ coverStar s 𝒱 := by
  intro z hz
  rcases mem_coverStar_iff.mp hz with ⟨U, hU, hne, hzU⟩
  exact mem_coverStar_iff.mpr ⟨U, h𝒰𝒱 hU, hne, hzU⟩

/-- Binary union additivity of `TopologicalSpace.coverStar` in the subset argument. -/
theorem coverStar_union_left (s t : Set X) (𝒰 : Set (Set X)) :
    coverStar (s ∪ t) 𝒰 = coverStar s 𝒰 ∪ coverStar t 𝒰 := by
  ext z
  simp only [mem_coverStar_iff, mem_union, union_inter_distrib_right, union_nonempty]
  constructor
  · rintro ⟨U, hU, hne | hne, hzU⟩
    · exact Or.inl ⟨U, hU, hne, hzU⟩
    · exact Or.inr ⟨U, hU, hne, hzU⟩
  · rintro (⟨U, hU, hne, hzU⟩ | ⟨U, hU, hne, hzU⟩)
    · exact ⟨U, hU, Or.inl hne, hzU⟩
    · exact ⟨U, hU, Or.inr hne, hzU⟩

/-- Membership characterization for singleton stars $\mathrm{St}(\{x\}, \mathcal{U})$. -/
@[grind =]
theorem mem_coverStar_singleton_iff :
    y ∈ coverStar {x} 𝒰 ↔ ∃ U ∈ 𝒰, x ∈ U ∧ y ∈ U := by
  simp

/-- The cover star of a singleton $\{x\}$ equals $\bigcup \{U \in \mathcal{U} \mid x \in U\}$. -/
theorem coverStar_singleton (x : X) (𝒰 : Set (Set X)) :
    coverStar {x} 𝒰 = ⋃₀ {U ∈ 𝒰 | x ∈ U} := by
  ext z
  simp [and_assoc]

/-- Decomposition of $\mathrm{St}(s, \mathcal{U})$ into singleton cover stars. -/
theorem coverStar_eq_biUnion_singleton (s : Set X) (𝒰 : Set (Set X)) :
    coverStar s 𝒰 = ⋃ x ∈ s, coverStar {x} 𝒰 := by
  ext z
  simp only [mem_coverStar_iff, mem_iUnion, singleton_inter_nonempty]
  constructor
  · rintro ⟨U, hU, ⟨x, hxs, hxU⟩, hzU⟩
    exact ⟨x, hxs, U, hU, hxU, hzU⟩
  · rintro ⟨x, hxs, U, hU, hxU, hzU⟩
    exact ⟨U, hU, ⟨x, hxs, hxU⟩, hzU⟩

/-- The cover star of $s$ with respect to the partition into singletons equals $s$. -/
@[simp]
theorem coverStar_range_singleton (s : Set X) :
    coverStar s (range fun x : X ↦ ({x} : Set X)) = s := by
  ext y
  simp only [mem_coverStar_iff, mem_range, exists_exists_eq_and, inter_singleton_nonempty,
    mem_singleton_iff]
  exact ⟨fun ⟨z, hzs, hyz⟩ ↦ hyz ▸ hzs, fun hys ↦ ⟨y, hys, rfl⟩⟩

/-- Pullback functoriality of `TopologicalSpace.coverStar` along an arbitrary map
$f \colon X \to Y$. -/
theorem preimage_coverStar_image (f : X → Y) (s : Set X) (𝒱 : Set (Set Y)) :
    f ⁻¹' coverStar (f '' s) 𝒱 = coverStar s ((fun V ↦ f ⁻¹' V) '' 𝒱) := by
  ext z
  simp only [mem_preimage, mem_coverStar_iff, mem_image]
  constructor
  · rintro ⟨V, hV, ⟨_, ⟨w, hws, rfl⟩, hfwV⟩, hfzV⟩
    exact ⟨f ⁻¹' V, ⟨V, hV, rfl⟩, ⟨w, hws, hfwV⟩, hfzV⟩
  · rintro ⟨_, ⟨V, hV, rfl⟩, ⟨w, hws, hfwV⟩, hfzV⟩
    exact ⟨V, hV, ⟨f w, mem_image_of_mem f hws, hfwV⟩, hfzV⟩

/-- If $\mathcal{U}$ covers $X$, then every subset $s \subseteq X$ is contained in
$\mathrm{St}(s, \mathcal{U})$. -/
theorem subset_coverStar_of_sUnion_eq_univ (hcov : ⋃₀ 𝒰 = univ) : s ⊆ coverStar s 𝒰 := by
  intro z hzs
  rcases mem_sUnion.mp (hcov.symm ▸ mem_univ z) with ⟨U, hU, hzU⟩
  exact mem_coverStar_iff.mpr ⟨U, hU, ⟨z, hzs, hzU⟩, hzU⟩

end CoverStar

/-- If every member of $\mathcal{U}$ is open in $X$, then $\mathrm{St}(s, \mathcal{U})$ is open in
$X$. -/
theorem isOpen_coverStar {X : Type*} [TopologicalSpace X] {s : Set X} {𝒰 : Set (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) : IsOpen (coverStar s 𝒰) :=
  isOpen_biUnion fun U hU ↦ isOpen_iUnion fun _ ↦ h𝒰 U hU

/-! ### 2. Cover-separated subsets and Zorn maximal separated sets -/

section CoverSeparated

variable {X : Type*} {𝒰 : Set (Set X)} {A B : Set X}

/-- A subset $A \subseteq X$ is *$\mathcal{U}$-separated* if no member $U \in \mathcal{U}$ contains
two distinct points of $A$. -/
def IsCoverSeparated (𝒰 : Set (Set X)) (A : Set X) : Prop :=
  A.Pairwise fun x y ↦ ∀ U ∈ 𝒰, ¬ (x ∈ U ∧ y ∈ U)

/-- Explicit equational unfolding of `TopologicalSpace.IsCoverSeparated`. -/
lemma isCoverSeparated_def (𝒰 : Set (Set X)) (A : Set X) :
    IsCoverSeparated 𝒰 A = A.Pairwise fun x y ↦ ∀ U ∈ 𝒰, ¬ (x ∈ U ∧ y ∈ U) := by
  rfl

/-- Pointwise characterization of `TopologicalSpace.IsCoverSeparated`. -/
theorem isCoverSeparated_iff :
    IsCoverSeparated 𝒰 A ↔ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → x ≠ y → ∀ U ∈ 𝒰, ¬ (x ∈ U ∧ y ∈ U) := by
  rfl

/-- The empty set is $\mathcal{U}$-separated for every family $\mathcal{U}$. -/
theorem isCoverSeparated_empty (𝒰 : Set (Set X)) : IsCoverSeparated 𝒰 (∅ : Set X) :=
  pairwise_empty _

/-- Every singleton subset is $\mathcal{U}$-separated. -/
theorem isCoverSeparated_singleton (𝒰 : Set (Set X)) (x : X) : IsCoverSeparated 𝒰 {x} :=
  pairwise_singleton x _

/-- Every subset of a $\mathcal{U}$-separated set is $\mathcal{U}$-separated. -/
theorem IsCoverSeparated.subset (hB : IsCoverSeparated 𝒰 B) (hAB : A ⊆ B) :
    IsCoverSeparated 𝒰 A :=
  hB.mono hAB

/-- Adjoining a point $y \notin \mathrm{St}(A, \mathcal{U})$ to a $\mathcal{U}$-separated set $A$
preserves $\mathcal{U}$-separation. -/
theorem IsCoverSeparated.insert_of_notMem_coverStar {y : X} (hA : IsCoverSeparated 𝒰 A)
    (hy : y ∉ coverStar A 𝒰) : IsCoverSeparated 𝒰 (insert y A) := by
  intro a ha b hb hab U hU ⟨haU, hbU⟩
  rcases mem_insert_iff.mp ha with rfl | haA <;> rcases mem_insert_iff.mp hb with rfl | hbA
  · exact hab rfl
  · exact hy (mem_coverStar_iff.mpr ⟨U, hU, ⟨b, hbA, hbU⟩, haU⟩)
  · exact hy (mem_coverStar_iff.mpr ⟨U, hU, ⟨a, haA, haU⟩, hbU⟩)
  · exact hA haA hbA hab U hU ⟨haU, hbU⟩

/-- The union of any $\subseteq$-chain of $\mathcal{U}$-separated subsets is
$\mathcal{U}$-separated. -/
theorem isCoverSeparated_sUnion_of_isChain {c : Set (Set X)}
    (hc : ∀ A ∈ c, IsCoverSeparated 𝒰 A) (hchain : IsChain (· ⊆ ·) c) :
    IsCoverSeparated 𝒰 (⋃₀ c) := by
  intro x hx y hy hxy U hU hUxy
  rcases mem_sUnion.mp hx with ⟨A₁, hA₁, hxA₁⟩
  rcases mem_sUnion.mp hy with ⟨A₂, hA₂, hyA₂⟩
  rcases hchain.total hA₁ hA₂ with hle | hge
  · exact hc A₂ hA₂ (hle hxA₁) hyA₂ hxy U hU hUxy
  · exact hc A₁ hA₁ hxA₁ (hge hyA₂) hxy U hU hUxy

/-- **Zorn's maximal separated set theorem**: for any family $\mathcal{U}$ of subsets of $X$, there
exists a $\subseteq$-maximal $\mathcal{U}$-separated subset $A \subseteq X$. -/
theorem exists_maximal_isCoverSeparated (𝒰 : Set (Set X)) :
    ∃ A : Set X, Maximal (IsCoverSeparated 𝒰) A :=
  zorn_subset {A : Set X | IsCoverSeparated 𝒰 A} fun c hc hchain ↦
    ⟨⋃₀ c, isCoverSeparated_sUnion_of_isChain hc hchain, fun _ ↦ subset_sUnion_of_mem⟩

/-- Every $\subseteq$-maximal $\mathcal{U}$-separated subset $A$ of a cover $\mathcal{U}$ of $X$
satisfies $\mathrm{St}(A, \mathcal{U}) = X$. -/
theorem coverStar_eq_univ_of_maximal_isCoverSeparated (hcov : ⋃₀ 𝒰 = univ)
    (hmax : Maximal (IsCoverSeparated 𝒰) A) : coverStar A 𝒰 = univ := by
  refine eq_univ_iff_forall.mpr fun y ↦ ?_
  by_contra hy
  have hins : IsCoverSeparated 𝒰 (insert y A) := hmax.prop.insert_of_notMem_coverStar hy
  have hyA : y ∈ A := hmax.le_of_ge hins (subset_insert y A) (mem_insert y A)
  exact hy (subset_coverStar_of_sUnion_eq_univ hcov hyA)

/-- Every cover $\mathcal{U}$ of $X$ admits a $\mathcal{U}$-separated subset $A \subseteq X$ whose
cover star $\mathrm{St}(A, \mathcal{U})$ equals $X$. -/
theorem exists_isCoverSeparated_and_coverStar_eq_univ (hcov : ⋃₀ 𝒰 = univ) :
    ∃ A : Set X, IsCoverSeparated 𝒰 A ∧ coverStar A 𝒰 = univ := by
  obtain ⟨A, hA⟩ := exists_maximal_isCoverSeparated 𝒰
  exact ⟨A, hA.prop, coverStar_eq_univ_of_maximal_isCoverSeparated hcov hA⟩

/-- In a countably compact topological space $X$ (with no separation axiom assumed), every
$\mathcal{U}$-separated subset $A \subseteq X$ with respect to any open cover $\mathcal{U}$ of $X$
is finite. -/
theorem IsCoverSeparated.finite_of_countablyCompactSpace [TopologicalSpace X]
    [CountablyCompactSpace X] (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰cov : ⋃₀ 𝒰 = univ)
    (hA : IsCoverSeparated 𝒰 A) : A.Finite := by
  by_contra hAinf
  let f : ℕ ↪ A := Set.Infinite.natEmbedding A hAinf
  let x : ℕ → X := Subtype.val ∘ f
  have hx_inj : Injective x := Subtype.val_injective.comp f.injective
  have hxA : ∀ n, x n ∈ A := fun n ↦ (f n).property
  obtain ⟨z, -, hz⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt x
    (Eventually.of_forall fun n ↦ mem_univ (x n))
  rcases mem_sUnion.mp (h𝒰cov.symm ▸ mem_univ z) with ⟨U, hU, hzU⟩
  have hfreq : ∃ᶠ n in atTop, x n ∈ U :=
    mapClusterPt_iff_frequently.mp hz U ((h𝒰o U hU).mem_nhds hzU)
  obtain ⟨m, -, hxmU⟩ := frequently_atTop.mp hfreq 0
  obtain ⟨n, hmn, hxnU⟩ := frequently_atTop.mp hfreq (m + 1)
  have hne : x m ≠ x n := hx_inj.ne (by omega)
  exact hA (hxA m) (hxA n) hne U hU ⟨hxmU, hxnU⟩

end CoverSeparated

/-! ### 3. Strongly star-compact spaces -/

/-- A topological space $X$ is *strongly star-compact* (or *strongly $1$-starcompact*) if for every
open cover $\mathcal{U}$ of $X$ there exists a finite subset $F \subseteq X$ whose cover star
$\mathrm{St}(F, \mathcal{U})$ equals $X$. -/
class StronglyStarCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every open cover of `X` admits a finite subset whose cover star is `Set.univ`. -/
  exists_finite_coverStar_eq_univ :
    ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
      ∃ F : Set X, F.Finite ∧ coverStar F 𝒰 = Set.univ

section StronglyStarCompactSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unfolding characterization of `TopologicalSpace.StronglyStarCompactSpace`. -/
theorem stronglyStarCompactSpace_iff :
    StronglyStarCompactSpace X ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∃ F : Set X, F.Finite ∧ coverStar F 𝒰 = Set.univ :=
  ⟨fun h ↦ h.exists_finite_coverStar_eq_univ, fun h ↦ ⟨h⟩⟩

/-- Characterization of `TopologicalSpace.StronglyStarCompactSpace` in terms of `Finset X`
witnesses. -/
theorem stronglyStarCompactSpace_iff_finset :
    StronglyStarCompactSpace X ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∃ F : Finset X, coverStar (F : Set X) 𝒰 = Set.univ := by
  rw [stronglyStarCompactSpace_iff]
  refine forall₃_congr fun 𝒰 _ _ ↦ ⟨?_, ?_⟩
  · rintro ⟨F, hFfin, hFcov⟩
    exact ⟨hFfin.toFinset, by simpa using hFcov⟩
  · rintro ⟨F, hFcov⟩
    exact ⟨(F : Set X), F.finite_toSet, hFcov⟩

/-- **Separated-set finiteness criterion**: if for every open cover $\mathcal{U}$ of $X$, every
$\mathcal{U}$-separated subset of $X$ is finite, then $X$ is strongly star-compact. -/
theorem stronglyStarCompactSpace_of_forall_isCoverSeparated_finite
    (h : ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
      ∀ A : Set X, IsCoverSeparated 𝒰 A → A.Finite) :
    StronglyStarCompactSpace X := by
  refine ⟨fun 𝒰 h𝒰o h𝒰cov ↦ ?_⟩
  obtain ⟨A, hAsep, hAstar⟩ := exists_isCoverSeparated_and_coverStar_eq_univ h𝒰cov
  exact ⟨A, h 𝒰 h𝒰o h𝒰cov A hAsep, hAstar⟩

/-- Every countably compact space is strongly star-compact (with no separation axiom required). -/
instance (priority := 100) instStronglyStarCompactSpaceOfCountablyCompactSpace
    [CountablyCompactSpace X] : StronglyStarCompactSpace X :=
  stronglyStarCompactSpace_of_forall_isCoverSeparated_finite fun _ h𝒰o h𝒰cov _ hA ↦
    hA.finite_of_countablyCompactSpace h𝒰o h𝒰cov

/-- Every compact space is strongly star-compact. -/
theorem stronglyStarCompactSpace_of_compactSpace [CompactSpace X] : StronglyStarCompactSpace X :=
  inferInstance

/-- Every sequentially compact space is strongly star-compact. -/
theorem stronglyStarCompactSpace_of_seqCompactSpace [SeqCompactSpace X] :
    StronglyStarCompactSpace X :=
  inferInstance

/-- Every $T_1$ limit point compact space is strongly star-compact. -/
theorem stronglyStarCompactSpace_of_limitPointCompactSpace [T1Space X] [LimitPointCompactSpace X] :
    StronglyStarCompactSpace X :=
  have := limitPointCompactSpace_iff_countablyCompactSpace.mp ‹LimitPointCompactSpace X›
  inferInstance

/-- Continuous surjections preserve strong star-compactness. -/
theorem StronglyStarCompactSpace.of_surjective [StronglyStarCompactSpace X] {f : X → Y}
    (hf : Surjective f) (hc : Continuous f) : StronglyStarCompactSpace Y := by
  refine ⟨fun 𝒱 h𝒱o h𝒱cov ↦ ?_⟩
  let 𝒰 : Set (Set X) := (fun V ↦ f ⁻¹' V) '' 𝒱
  have h𝒰o : ∀ U ∈ 𝒰, IsOpen U := by
    rintro _ ⟨V, hV, rfl⟩
    exact (h𝒱o V hV).preimage hc
  have h𝒰cov : ⋃₀ 𝒰 = univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    rcases mem_sUnion.mp (h𝒱cov.symm ▸ mem_univ (f x)) with ⟨V, hV, hfxV⟩
    exact mem_sUnion.mpr ⟨f ⁻¹' V, mem_image_of_mem _ hV, hfxV⟩
  obtain ⟨F, hFfin, hFstar⟩ :=
    StronglyStarCompactSpace.exists_finite_coverStar_eq_univ 𝒰 h𝒰o h𝒰cov
  refine ⟨f '' F, hFfin.image f, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ f ⁻¹' coverStar (f '' F) 𝒱 := by
    rw [preimage_coverStar_image]
    exact hFstar.symm ▸ mem_univ x
  exact hx

/-- Strong star-compactness is invariant under homeomorphisms. -/
theorem stronglyStarCompactSpace_congr (e : X ≃ₜ Y) :
    StronglyStarCompactSpace X ↔ StronglyStarCompactSpace Y :=
  ⟨fun _ ↦ StronglyStarCompactSpace.of_surjective e.surjective e.continuous,
    fun _ ↦ StronglyStarCompactSpace.of_surjective e.symm.surjective e.symm.continuous⟩

/-- A discrete topological space is strongly star-compact if and only if it is finite. -/
theorem stronglyStarCompactSpace_iff_finite_of_discreteTopology [DiscreteTopology X] :
    StronglyStarCompactSpace X ↔ Finite X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  let 𝒰 : Set (Set X) := range fun x : X ↦ ({x} : Set X)
  have h𝒰o : ∀ U ∈ 𝒰, IsOpen U := fun U _ ↦ isOpen_discrete U
  have h𝒰cov : ⋃₀ 𝒰 = univ :=
    eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr ⟨{x}, mem_range_self x, mem_singleton x⟩
  obtain ⟨F, hFfin, hFstar⟩ := h.exists_finite_coverStar_eq_univ 𝒰 h𝒰o h𝒰cov
  rw [coverStar_range_singleton] at hFstar
  exact finite_univ_iff.mp (hFstar ▸ hFfin)

end StronglyStarCompactSpace

/-! ### 4. Cocountable strictness and separation counterexamples -/

section CocountableWitnesses

/-- Open-set characterization on `WithTopology α (cocountableTopology α)`: $U$ is open if and only
if $U = \emptyset$ or $U^{\mathrm{c}}$ is countable. -/
@[simp, grind =]
theorem isOpen_withTopology_cocountableTopology_iff {α : Type*}
    {U : Set (WithTopology α (cocountableTopology α))} :
    IsOpen U ↔ U = ∅ ∨ Uᶜ.Countable := by
  let t := cocountableTopology α
  rw [WithTopology.isOpen_iff, isOpen_cocountableTopology_iff]
  refine or_congr ?_ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [WithTopology.preimage_toTopology t U, image_eq_empty]
  · have himg : WithTopology.toTopology t '' (WithTopology.toTopology t ⁻¹' Uᶜ) = Uᶜ :=
      (WithTopology.toTopology_surjective t).image_preimage Uᶜ
    exact himg ▸ h.image (WithTopology.toTopology t)
  · rw [← preimage_compl, WithTopology.preimage_toTopology t Uᶜ]
    exact h.image WithTopology.ofTopology

/-- Closed-set characterization on `WithTopology α (cocountableTopology α)`: $F$ is closed if and
only if $F = \mathrm{univ}$ or $F$ is countable. -/
@[simp, grind =]
theorem isClosed_withTopology_cocountableTopology_iff {α : Type*}
    {F : Set (WithTopology α (cocountableTopology α))} :
    IsClosed F ↔ F = univ ∨ F.Countable := by
  rw [← isOpen_compl_iff, isOpen_withTopology_cocountableTopology_iff, compl_compl, compl_empty_iff]

/-- For every type $\alpha$, `WithTopology α (cocountableTopology α)` is a $T_1$ topological
space. -/
theorem t1Space_cocountableTopology (α : Type*) :
    T1Space (WithTopology α (cocountableTopology α)) :=
  ⟨fun x ↦ isClosed_withTopology_cocountableTopology_iff.mpr (Or.inr (countable_singleton x))⟩

/-- On an uncountable type $\alpha$, every open cover $\mathcal{U}$ of
`WithTopology α (cocountableTopology α)` admits a single point $x$ whose singleton star
$\mathrm{St}(\{x\}, \mathcal{U})$ covers the entire space. -/
theorem exists_singleton_coverStar_eq_univ_cocountableTopology {α : Type*} [Uncountable α]
    {𝒰 : Set (Set (WithTopology α (cocountableTopology α)))} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰cov : ⋃₀ 𝒰 = univ) :
    ∃ x : WithTopology α (cocountableTopology α), coverStar {x} 𝒰 = univ := by
  let X := WithTopology α (cocountableTopology α)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  rcases mem_sUnion.mp (h𝒰cov.symm ▸ mem_univ x₀) with ⟨U₀, hU₀_mem, hx₀U₀⟩
  have hU₀c : U₀ᶜ.Countable := by
    rcases isOpen_withTopology_cocountableTopology_iff.mp (h𝒰o U₀ hU₀_mem) with rfl | hc
    · exact False.elim hx₀U₀
    · exact hc
  have hcov_compl : ∀ y : ↥(U₀ᶜ), ∃ V ∈ 𝒰, (y : X) ∈ V := fun y ↦
    mem_sUnion.mp (h𝒰cov.symm ▸ mem_univ (y : X))
  choose V hV_mem hyV using hcov_compl
  have hVc : ∀ y : ↥(U₀ᶜ), (V y)ᶜ.Countable := fun y ↦ by
    rcases isOpen_withTopology_cocountableTopology_iff.mp (h𝒰o (V y) (hV_mem y)) with h_emp | hc
    · have hy_mem := hyV y
      rw [h_emp] at hy_mem
      exact False.elim hy_mem
    · exact hc
  have : Countable ↥(U₀ᶜ) := hU₀c.to_subtype
  let B : Set X := U₀ᶜ ∪ ⋃ y : ↥(U₀ᶜ), (V y)ᶜ
  have hB_count : B.Countable := hU₀c.union (countable_iUnion hVc)
  have hB_ne_univ : B ≠ univ := by
    intro hB_univ
    have huniv_α : (univ : Set α).Countable := by
      have himg : WithTopology.ofTopology '' B = (univ : Set α) := by
        rw [hB_univ, image_univ,
          (WithTopology.ofTopology_surjective (cocountableTopology α)).range_eq]
      exact himg ▸ hB_count.image WithTopology.ofTopology
    exact not_countable_univ huniv_α
  obtain ⟨x, hxB⟩ := nonempty_compl.mpr hB_ne_univ
  have hxU₀ : x ∈ U₀ := by
    by_contra hx_not
    exact hxB (Or.inl hx_not)
  have hxV : ∀ y : ↥(U₀ᶜ), x ∈ V y := fun y ↦ by
    by_contra hx_not
    exact hxB (Or.inr (mem_iUnion.mpr ⟨y, hx_not⟩))
  refine ⟨x, eq_univ_iff_forall.mpr fun z ↦ ?_⟩
  by_cases hz : z ∈ U₀
  · exact mem_coverStar_singleton_iff.mpr ⟨U₀, hU₀_mem, hxU₀, hz⟩
  · exact mem_coverStar_singleton_iff.mpr ⟨V ⟨z, hz⟩, hV_mem ⟨z, hz⟩, hxV ⟨z, hz⟩, hyV ⟨z, hz⟩⟩

/-- For every uncountable type $\alpha$, `WithTopology α (cocountableTopology α)` is strongly
star-compact. -/
theorem stronglyStarCompactSpace_cocountableTopology (α : Type*) [Uncountable α] :
    StronglyStarCompactSpace (WithTopology α (cocountableTopology α)) :=
  ⟨fun _ h𝒰o h𝒰cov ↦
    let ⟨x, hx⟩ := exists_singleton_coverStar_eq_univ_cocountableTopology h𝒰o h𝒰cov
    ⟨{x}, finite_singleton x, hx⟩⟩

/-- For every infinite type $\alpha$, `WithTopology α (cocountableTopology α)` is not limit point
compact. -/
theorem not_limitPointCompactSpace_cocountableTopology (α : Type*) [Infinite α] :
    ¬ LimitPointCompactSpace (WithTopology α (cocountableTopology α)) := by
  let X := WithTopology α (cocountableTopology α)
  intro hlpc
  let s : Set X := range (Infinite.natEmbedding X)
  have hs_inf : s.Infinite := infinite_range_of_injective (Infinite.natEmbedding X).injective
  have hs_count : s.Countable := countable_range (Infinite.natEmbedding X)
  obtain ⟨a, ha⟩ := limitPointCompactSpace_iff.mp hlpc s hs_inf
  have ht_closed : IsClosed (s \ {a}) :=
    isClosed_withTopology_cocountableTopology_iff.mpr (Or.inr (hs_count.mono sdiff_subset))
  have ha_compl : a ∈ (s \ {a})ᶜ := fun h ↦ h.2 rfl
  obtain ⟨y, ⟨hy_compl, hys⟩, hya⟩ := accPt_iff_nhds.mp ha (s \ {a})ᶜ
    (ht_closed.isOpen_compl.mem_nhds ha_compl)
  exact hy_compl ⟨hys, hya⟩

/-- For every infinite type $\alpha$, `WithTopology α (cocountableTopology α)` is not countably
compact. -/
theorem not_countablyCompactSpace_cocountableTopology (α : Type*) [Infinite α] :
    ¬ CountablyCompactSpace (WithTopology α (cocountableTopology α)) :=
  fun h ↦ not_limitPointCompactSpace_cocountableTopology α
    (@CountablyCompactSpace.toLimitPointCompactSpace _ _ h)

/-- `WithTopology ℝ (cocountableTopology ℝ)` is a $T_1$ topological space. -/
theorem t1Space_cocountable_real : T1Space (WithTopology ℝ (cocountableTopology ℝ)) :=
  t1Space_cocountableTopology ℝ

/-- `WithTopology ℝ (cocountableTopology ℝ)` is strongly star-compact. -/
theorem stronglyStarCompactSpace_cocountable_real :
    StronglyStarCompactSpace (WithTopology ℝ (cocountableTopology ℝ)) :=
  stronglyStarCompactSpace_cocountableTopology ℝ

/-- `WithTopology ℝ (cocountableTopology ℝ)` is not limit point compact. -/
theorem not_limitPointCompactSpace_cocountable_real :
    ¬ LimitPointCompactSpace (WithTopology ℝ (cocountableTopology ℝ)) :=
  not_limitPointCompactSpace_cocountableTopology ℝ

/-- `WithTopology ℝ (cocountableTopology ℝ)` is not countably compact. -/
theorem not_countablyCompactSpace_cocountable_real :
    ¬ CountablyCompactSpace (WithTopology ℝ (cocountableTopology ℝ)) :=
  not_countablyCompactSpace_cocountableTopology ℝ

/-- Discrete `ℕ` is not strongly star-compact. -/
theorem not_stronglyStarCompactSpace_nat : ¬ StronglyStarCompactSpace ℕ :=
  fun h ↦ Infinite.not_finite (stronglyStarCompactSpace_iff_finite_of_discreteTopology.mp h)

/-- The non-$T_1$ limit point compact space `ℕ × WithTopology Bool ⊤` is not strongly
star-compact. -/
theorem not_stronglyStarCompactSpace_nat_prod_indiscreteBool :
    ¬ StronglyStarCompactSpace (ℕ × WithTopology Bool ⊤) :=
  fun h ↦ not_stronglyStarCompactSpace_nat
    (@StronglyStarCompactSpace.of_surjective _ _ _ _ h Prod.fst Prod.fst_surjective
      continuous_fst)

/-- There exists a nontrivial $T_1$ strongly star-compact topological space that is neither limit
point compact nor countably compact, witnessed by `WithTopology ℝ (cocountableTopology ℝ)`. -/
theorem exists_nontrivial_t1Space_stronglyStarCompactSpace_not_limitPointCompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @T1Space X t ∧ @StronglyStarCompactSpace X t ∧
        ¬ @LimitPointCompactSpace X t ∧ ¬ @CountablyCompactSpace X t :=
  ⟨WithTopology ℝ (cocountableTopology ℝ), inferInstance,
    ⟨WithTopology.toTopology _ 0, WithTopology.toTopology _ 1,
      (WithTopology.toTopology_injective _).ne zero_ne_one⟩,
    t1Space_cocountable_real, stronglyStarCompactSpace_cocountable_real,
    not_limitPointCompactSpace_cocountable_real, not_countablyCompactSpace_cocountable_real⟩

/-- Without the $T_1$ separation axiom, limit point compactness does not imply strong
star-compactness, witnessed by `ℕ × WithTopology Bool ⊤`. -/
theorem exists_nontrivial_limitPointCompactSpace_not_stronglyStarCompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @LimitPointCompactSpace X t ∧ ¬ @T1Space X t ∧
        ¬ @StronglyStarCompactSpace X t :=
  ⟨ℕ × WithTopology Bool ⊤, inferInstance,
    ⟨(0, WithTopology.toTopology ⊤ false), (1, WithTopology.toTopology ⊤ false),
      fun h ↦ Nat.zero_ne_one (congrArg Prod.fst h)⟩,
    limitPointCompactSpace_nat_prod_indiscreteBool, not_t1Space_nat_prod_indiscreteBool,
    not_stronglyStarCompactSpace_nat_prod_indiscreteBool⟩

end CocountableWitnesses

end TopologicalSpace

end
