module

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Compactness.Metacompact
public import PaperLib.Topology.UniformSpace.CoveringUniformity.Defs
public import PaperLib.Topology.SelectionPrinciples.Covers

import TauCeti.Topology.Compactness.Paracompact

/-!
# Iterated Cover Stars, Star Refinements, and Star-Covering Spaces

Set-theoretic stars $\mathrm{St}(A, \mathcal{U})$ and iterated stars
$\mathrm{St}^n(A, \mathcal{U})$, point-countable and locally countable indexed families
(`PointCountable`, `LocallyCountable`), metaLindelöf and paraLindelöf spaces (`MetaLindelofSpace`,
`ParaLindelofSpace`), Stone's open barycentric and star refinement theorems
(for canonical `PaperLib.CoveringUniformity.IsBarycentricRefinement` and
`PaperLib.CoveringUniformity.IsStarRefinement`) on paracompact $\mathrm{R}_1$
spaces (with `[R1Space X]` sharpness on `Fin 3`), and the hierarchy of iterated star-compact,
star-Lindelöf, and absolutely strongly star-Lindelöf spaces under standard Lean axioms.

## Main declarations
- `Topology.coverStar`, `Topology.iteratedCoverStar`: stars and iterated stars with union,
  monotonicity, refinement, subspace-preimage, and pairwise-disjoint stability APIs.
- `PointCountable`, `LocallyCountable`, `MetaLindelofSpace`, `ParaLindelofSpace`: point-countable
  and locally countable families, metaLindelöf and paraLindelöf spaces, and precise refinements.
- `Topology.exists_open_isBarycentricRefinement`, `Topology.exists_open_isStarRefinement`,
  `Topology.exists_open_iteratedCoverStar_refinement`,
  `Topology.exists_paracompactSpace_not_exists_open_isStarRefinement`: Stone's open star refinement
  theorem on paracompact $\mathrm{R}_1$ spaces and `Fin 3` counterexample without `[R1Space X]`.
- `Topology.IsNStarCompactSpace`, `Topology.IsStronglyNStarCompactSpace`,
  `Topology.IsStarCompactSpace`, `Topology.IsStronglyStarCompactSpace`,
  `Topology.IsNStarLindelofSpace`, `Topology.IsStronglyNStarLindelofSpace`,
  `Topology.IsStarLindelofSpace`, `Topology.IsStronglyStarLindelofSpace`,
  `Topology.IsAbsStronglyStarLindelofSpace`: star-compact and star-Lindelöf classes.
- `CountablyCompactSpace.isStronglyStarCompactSpace`,
  `Topology.countablyCompactSpace_iff_isStronglyStarCompactSpace`,
  `Topology.isStronglyStarCompactSpace_firstUncountableOrdinal`: Fleischman's theorem on Hausdorff
  spaces and strictness on $\Omega_0$.

## References

* Javier Casas-de la Rosa, William Chen-Mertens, Sergio Garcia-Balan, *Iterations and unions of
  star selection properties on topological spaces*, arXiv:2210.16638 (2022) (source licensed
  under CC BY 4.0).
-/
public section
open Filter Function Set Topology
universe u v
/-! ### Set-theoretic stars and iterated stars -/
namespace Topology
section CoverStar
variable {X : Type*}
/-- The **star** $\mathrm{St}(A, \mathcal{U})$ of $A \subseteq X$ with respect to
$\mathcal{U} \subseteq \mathcal{P}(X)$, specializing canonical
`PaperLib.CoveringUniformity.coverSetStar` in `(set, cover)` argument order. -/
@[expose] def coverStar (A : Set X) (𝒰 : Set (Set X)) : Set X :=
  PaperLib.CoveringUniformity.coverSetStar 𝒰 A

/-- Exact identification of `Topology.coverStar A 𝒰` with
`PaperLib.CoveringUniformity.coverSetStar 𝒰 A`. -/
theorem coverStar_eq_coverSetStar (A : Set X) (𝒰 : Set (Set X)) :
    coverStar A 𝒰 = PaperLib.CoveringUniformity.coverSetStar 𝒰 A := rfl

theorem coverStar_def (A : Set X) (𝒰 : Set (Set X)) :
    coverStar A 𝒰 = ⋃₀ {U ∈ 𝒰 | (U ∩ A).Nonempty} := by
  simp only [coverStar, PaperLib.CoveringUniformity.coverSetStar_def, inter_comm]

@[simp, grind =] theorem mem_coverStar_iff {x : X} {A : Set X} {𝒰 : Set (Set X)} :
    x ∈ coverStar A 𝒰 ↔ ∃ U ∈ 𝒰, x ∈ U ∧ (U ∩ A).Nonempty := by
  simp only [coverStar, PaperLib.CoveringUniformity.mem_coverSetStar_iff, inter_comm]
  exact ⟨fun ⟨U, hU, hne, hxU⟩ ↦ ⟨U, hU, hxU, hne⟩, fun ⟨U, hU, hxU, hne⟩ ↦ ⟨U, hU, hne, hxU⟩⟩

@[simp, grind =] theorem coverStar_empty_left (𝒰 : Set (Set X)) :
    coverStar (∅ : Set X) 𝒰 = ∅ := PaperLib.CoveringUniformity.coverSetStar_empty_right 𝒰

@[simp, grind =] theorem coverStar_empty_right (A : Set X) :
    coverStar A (∅ : Set (Set X)) = ∅ := PaperLib.CoveringUniformity.coverSetStar_empty_left A

/-- `Topology.coverStar` distributes over binary unions in its left argument. -/
@[simp, grind =] theorem coverStar_union_left (A B : Set X) (𝒰 : Set (Set X)) :
    coverStar (A ∪ B) 𝒰 = coverStar A 𝒰 ∪ coverStar B 𝒰 :=
  PaperLib.CoveringUniformity.coverSetStar_union 𝒰 A B

/-- `Topology.coverStar` distributes over indexed unions in its left argument. -/
theorem coverStar_iUnion_left {ι : Sort*} (f : ι → Set X) (𝒰 : Set (Set X)) :
    coverStar (⋃ i, f i) 𝒰 = ⋃ i, coverStar (f i) 𝒰 := by
  ext x; simp only [mem_coverStar_iff, mem_iUnion]
  exact ⟨fun ⟨U, hU, hxU, y, hyU, hy⟩ ↦
      let ⟨i, hyi⟩ := mem_iUnion.mp hy; ⟨i, U, hU, hxU, y, hyU, hyi⟩,
    fun ⟨i, U, hU, hxU, y, hyU, hyi⟩ ↦ ⟨U, hU, hxU, y, hyU, mem_iUnion.mpr ⟨i, hyi⟩⟩⟩

/-- `Topology.coverStar` distributes over `sUnion` in its left argument. -/
theorem coverStar_sUnion_left (𝒜 𝒰 : Set (Set X)) :
    coverStar (⋃₀ 𝒜) 𝒰 = ⋃ A ∈ 𝒜, coverStar A 𝒰 :=
  (congrArg (coverStar · 𝒰) sUnion_eq_biUnion).trans <|
    (coverStar_iUnion_left _ 𝒰).trans (iUnion_congr fun _ ↦ coverStar_iUnion_left _ 𝒰)

/-- `Topology.coverStar` is monotone in its set argument. -/
theorem coverStar_mono_left {A B : Set X} {𝒰 : Set (Set X)} (hAB : A ⊆ B) :
    coverStar A 𝒰 ⊆ coverStar B 𝒰 := fun _ hx ↦
  let ⟨U, hU, hxU, hne⟩ := mem_coverStar_iff.mp hx
  mem_coverStar_iff.mpr ⟨U, hU, hxU, hne.mono (inter_subset_inter_right U hAB)⟩

/-- `Topology.coverStar` is monotone in its cover argument. -/
theorem coverStar_mono_right {A : Set X} {𝒰 𝒱 : Set (Set X)} (h𝒰𝒱 : 𝒰 ⊆ 𝒱) :
    coverStar A 𝒰 ⊆ coverStar A 𝒱 := fun _ hx ↦
  let ⟨U, hU, hxU, hne⟩ := mem_coverStar_iff.mp hx; mem_coverStar_iff.mpr ⟨U, h𝒰𝒱 hU, hxU, hne⟩

/-- Joint monotonicity of `Topology.coverStar` in both arguments. -/
theorem coverStar_mono {A B : Set X} {𝒰 𝒱 : Set (Set X)} (hAB : A ⊆ B) (h𝒰𝒱 : 𝒰 ⊆ 𝒱) :
    coverStar A 𝒰 ⊆ coverStar B 𝒱 := (coverStar_mono_left hAB).trans (coverStar_mono_right h𝒰𝒱)

/-- If $\bigcup \mathcal{U} = X$, then $A \subseteq \mathrm{St}(A, \mathcal{U})$. -/
theorem subset_coverStar_of_sUnion_eq_univ {A : Set X} {𝒰 : Set (Set X)}
    (h𝒰 : ⋃₀ 𝒰 = Set.univ) : A ⊆ coverStar A 𝒰 := fun x hxA ↦
  let ⟨U, hU, hxU⟩ := mem_sUnion.mp (h𝒰.symm ▸ mem_univ x)
  mem_coverStar_iff.mpr ⟨U, hU, hxU, x, hxU, hxA⟩

/-- If every member of $\mathcal{U}$ is open, then $\mathrm{St}(A, \mathcal{U})$ is open. -/
theorem isOpen_coverStar [TopologicalSpace X] {A : Set X} {𝒰 : Set (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) : IsOpen (coverStar A 𝒰) :=
  coverStar_def A 𝒰 ▸ isOpen_sUnion fun U hU ↦ h𝒰 U hU.1

/-- Refinement monotonicity of `coverStar`. -/
theorem IsRefinement.coverStar_subset {𝒱 𝒰 : Set (Set X)} (href : IsRefinement 𝒱 𝒰)
    {A B : Set X} (hAB : A ⊆ B) : coverStar A 𝒱 ⊆ coverStar B 𝒰 := fun x hx ↦ by
  obtain ⟨V, hV, hxV, y, hyV, hyA⟩ := mem_coverStar_iff.mp hx
  obtain ⟨U, hU, hVU⟩ := isRefinement_iff.mp href V hV
  exact mem_coverStar_iff.mpr ⟨U, hU, hVU hxV, y, hVU hyV, hAB hyA⟩

/-- The **$n$-th iterated star** $\mathrm{St}^n(A, \mathcal{U})$, with $\mathrm{St}^0 = A$ and
$\mathrm{St}^{n+1}(A, \mathcal{U}) = \mathrm{St}(\mathrm{St}^n(A, \mathcal{U}), \mathcal{U})$. -/
@[expose] def iteratedCoverStar : ℕ → Set X → Set (Set X) → Set X
  | 0, A, _ => A
  | n + 1, A, 𝒰 => coverStar (iteratedCoverStar n A 𝒰) 𝒰

@[simp, grind =] theorem iteratedCoverStar_zero (A : Set X) (𝒰 : Set (Set X)) :
    iteratedCoverStar 0 A 𝒰 = A := rfl

@[simp, grind =] theorem iteratedCoverStar_succ (n : ℕ) (A : Set X) (𝒰 : Set (Set X)) :
    iteratedCoverStar (n + 1) A 𝒰 = coverStar (iteratedCoverStar n A 𝒰) 𝒰 := rfl

/-- The first iterated star coincides with `Topology.coverStar`. -/
theorem iteratedCoverStar_one (A : Set X) (𝒰 : Set (Set X)) :
    iteratedCoverStar 1 A 𝒰 = coverStar A 𝒰 := rfl

/-- Pre-applying `coverStar` shifts `iteratedCoverStar` by one step. -/
theorem iteratedCoverStar_succ_right (n : ℕ) (A : Set X) (𝒰 : Set (Set X)) :
    iteratedCoverStar n (coverStar A 𝒰) 𝒰 = iteratedCoverStar (n + 1) A 𝒰 := by
  induction n <;> simp_all

/-- Addition law $\mathrm{St}^{m+n}(A, \mathcal{U}) =
\mathrm{St}^m(\mathrm{St}^n(A, \mathcal{U}), \mathcal{U})$. -/
theorem iteratedCoverStar_add (m n : ℕ) (A : Set X) (𝒰 : Set (Set X)) :
    iteratedCoverStar (m + n) A 𝒰 = iteratedCoverStar m (iteratedCoverStar n A 𝒰) 𝒰 :=
  Nat.rec (by simp) (fun _ ih ↦ by rw [Nat.succ_add, iteratedCoverStar_succ, iteratedCoverStar_succ,
    ih]) m

@[simp, grind =] theorem iteratedCoverStar_empty_left (n : ℕ) (𝒰 : Set (Set X)) :
    iteratedCoverStar n (∅ : Set X) 𝒰 = ∅ := by induction n <;> simp_all

/-- `Topology.iteratedCoverStar` distributes over binary unions in its set argument. -/
theorem iteratedCoverStar_union_left (n : ℕ) (A B : Set X) (𝒰 : Set (Set X)) :
    iteratedCoverStar n (A ∪ B) 𝒰 = iteratedCoverStar n A 𝒰 ∪ iteratedCoverStar n B 𝒰 :=
  Nat.rec rfl (fun _ ih ↦ by simp [ih]) n

/-- `Topology.iteratedCoverStar` distributes over indexed unions in its set argument. -/
theorem iteratedCoverStar_iUnion_left {ι : Sort*} (n : ℕ) (f : ι → Set X) (𝒰 : Set (Set X)) :
    iteratedCoverStar n (⋃ i, f i) 𝒰 = ⋃ i, iteratedCoverStar n (f i) 𝒰 :=
  Nat.rec rfl (fun _ ih ↦ by rw [iteratedCoverStar_succ, ih, coverStar_iUnion_left]; rfl) n

/-- `Topology.iteratedCoverStar` distributes over `sUnion` in its set argument. -/
theorem iteratedCoverStar_sUnion_left (n : ℕ) (𝒜 𝒰 : Set (Set X)) :
    iteratedCoverStar n (⋃₀ 𝒜) 𝒰 = ⋃ A ∈ 𝒜, iteratedCoverStar n A 𝒰 := by
  rw [sUnion_eq_biUnion, iteratedCoverStar_iUnion_left]
  exact iUnion_congr fun _ ↦ iteratedCoverStar_iUnion_left n _ 𝒰

/-- `Topology.iteratedCoverStar` is monotone in its set argument. -/
theorem iteratedCoverStar_mono_left {n : ℕ} {A B : Set X} {𝒰 : Set (Set X)} (hAB : A ⊆ B) :
    iteratedCoverStar n A 𝒰 ⊆ iteratedCoverStar n B 𝒰 :=
  Nat.rec hAB (fun _ ih ↦ coverStar_mono_left ih) n

/-- `Topology.iteratedCoverStar` is monotone in its cover argument. -/
theorem iteratedCoverStar_mono_right {n : ℕ} {A : Set X} {𝒰 𝒱 : Set (Set X)} (h𝒰𝒱 : 𝒰 ⊆ 𝒱) :
    iteratedCoverStar n A 𝒰 ⊆ iteratedCoverStar n A 𝒱 :=
  Nat.rec Subset.rfl (fun _ ih ↦ coverStar_mono ih h𝒰𝒱) n

/-- Joint monotonicity of `Topology.iteratedCoverStar` in its set and cover arguments. -/
theorem iteratedCoverStar_mono {n : ℕ} {A B : Set X} {𝒰 𝒱 : Set (Set X)} (hAB : A ⊆ B)
    (h𝒰𝒱 : 𝒰 ⊆ 𝒱) : iteratedCoverStar n A 𝒰 ⊆ iteratedCoverStar n B 𝒱 :=
  (iteratedCoverStar_mono_left hAB).trans (iteratedCoverStar_mono_right h𝒰𝒱)

/-- Monotonicity of `iteratedCoverStar` in the iteration count when $\bigcup \mathcal{U} = X$. -/
theorem iteratedCoverStar_mono_nat_of_sUnion_eq_univ {m n : ℕ} (hmn : m ≤ n) {A : Set X}
    {𝒰 : Set (Set X)} (h𝒰 : ⋃₀ 𝒰 = Set.univ) :
    iteratedCoverStar m A 𝒰 ⊆ iteratedCoverStar n A 𝒰 :=
  Nat.leRec Subset.rfl (fun _ _ ih ↦ ih.trans (subset_coverStar_of_sUnion_eq_univ h𝒰)) hmn

/-- For $1 \le n$, `iteratedCoverStar n A 𝒰` is open whenever every member of $\mathcal{U}$ is. -/
theorem isOpen_iteratedCoverStar [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n) {A : Set X}
    {𝒰 : Set (Set X)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) : IsOpen (iteratedCoverStar n A 𝒰) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact isOpen_coverStar h𝒰

/-- Refinement monotonicity of `iteratedCoverStar` for all $n \in \mathbb{N}$. -/
theorem IsRefinement.iteratedCoverStar_subset {𝒱 𝒰 : Set (Set X)} (href : IsRefinement 𝒱 𝒰)
    {A B : Set X} (hAB : A ⊆ B) (n : ℕ) : iteratedCoverStar n A 𝒱 ⊆ iteratedCoverStar n B 𝒰 :=
  Nat.rec hAB (fun _ ih ↦ href.coverStar_subset ih) n

/-- Subspace star inclusion under the trace family $\{U \cap Y : U \in \mathcal{U}\}$. -/
theorem coverStar_subtype_subset {Y : Set X} (A : Set Y) (𝒰 : Set (Set X)) :
    Subtype.val '' coverStar A ((fun U : Set X ↦ (Subtype.val ⁻¹' U : Set Y)) '' 𝒰) ⊆
      coverStar (Subtype.val '' A) 𝒰 := by
  rintro _ ⟨y, hy, rfl⟩; obtain ⟨_, ⟨U, hU, rfl⟩, hyU, z, hzU, hzA⟩ := mem_coverStar_iff.mp hy
  exact mem_coverStar_iff.mpr ⟨U, hU, hyU, z.val, hzU, mem_image_of_mem Subtype.val hzA⟩

/-- Subspace iterated-star inclusion for $A \subseteq Y$ under $\{U \cap Y : U \in \mathcal{U}\}$.
-/
theorem iteratedCoverStar_subtype_subset {Y : Set X} (n : ℕ) (A : Set Y) (𝒰 : Set (Set X)) :
    Subtype.val '' iteratedCoverStar n A ((fun U : Set X ↦ (Subtype.val ⁻¹' U : Set Y)) '' 𝒰) ⊆
      iteratedCoverStar n (Subtype.val '' A) 𝒰 :=
  Nat.rec Subset.rfl (fun _ ih ↦ (coverStar_subtype_subset _ 𝒰).trans (coverStar_mono_left ih)) n

/-- Subspace preimage iterated-star inclusion for $B \subseteq X$ restricted to $Y \subseteq X$. -/
theorem iteratedCoverStar_subtype_preimage_subset (Y : Set X) (n : ℕ) (B : Set X)
    (𝒰 : Set (Set X)) :
    Subtype.val '' iteratedCoverStar n (Subtype.val ⁻¹' B : Set Y)
        ((fun U : Set X ↦ (Subtype.val ⁻¹' U : Set Y)) '' 𝒰) ⊆ iteratedCoverStar n B 𝒰 :=
  (iteratedCoverStar_subtype_subset n (Subtype.val ⁻¹' B : Set Y) 𝒰).trans
    (iteratedCoverStar_mono_left (image_preimage_subset Subtype.val B))

/-- Pairwise-disjoint stability of `coverStar` on subfamilies $\mathcal{V} \subseteq \mathcal{U}$.
-/
theorem coverStar_sUnion_eq_of_pairwiseDisjoint {𝒰 𝒱 : Set (Set X)}
    (hdisj : 𝒰.PairwiseDisjoint id) (h𝒱 : 𝒱 ⊆ 𝒰) : coverStar (⋃₀ 𝒱) 𝒰 = ⋃₀ 𝒱 := by
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨U, hU, hxU, y, hyU, hy𝒱⟩ := mem_coverStar_iff.mp hx
    obtain ⟨V, hV, hyV⟩ := mem_sUnion.mp hy𝒱
    exact mem_sUnion.mpr ⟨V, hV,
      (by_contra fun hne ↦ disjoint_left.mp (hdisj hU (h𝒱 hV) hne) hyU hyV : U = V) ▸ hxU⟩
  · obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
    exact mem_coverStar_iff.mpr ⟨V, h𝒱 hV, hxV, x, hxV, hx⟩

/-- Pairwise-disjoint stability of `iteratedCoverStar` on $\mathcal{V} \subseteq \mathcal{U}$. -/
theorem iteratedCoverStar_sUnion_eq_of_pairwiseDisjoint {𝒰 𝒱 : Set (Set X)}
    (hdisj : 𝒰.PairwiseDisjoint id) (h𝒱 : 𝒱 ⊆ 𝒰) (n : ℕ) :
    iteratedCoverStar n (⋃₀ 𝒱) 𝒰 = ⋃₀ 𝒱 :=
  Nat.rec rfl (fun _ ih ↦ by rw [iteratedCoverStar_succ, ih,
    coverStar_sUnion_eq_of_pairwiseDisjoint hdisj h𝒱]) n

/-- Pairwise-disjoint stability for $U \in \mathcal{U}$: $\mathrm{St}^n(U, \mathcal{U}) = U$. -/
theorem iteratedCoverStar_eq_of_pairwiseDisjoint {𝒰 : Set (Set X)} (hdisj : 𝒰.PairwiseDisjoint id)
    {U : Set X} (hU : U ∈ 𝒰) (n : ℕ) : iteratedCoverStar n U 𝒰 = U := by
  simpa using iteratedCoverStar_sUnion_eq_of_pairwiseDisjoint hdisj (singleton_subset_iff.mpr hU) n
end CoverStar
end Topology
/-! ### Point-countable, locally countable, metaLindelöf, and paraLindelöf spaces -/
section PointAndLocallyCountable
variable {X ι : Type*} {f : ι → Set X}
/-- An indexed family $(f_i)_{i \in \iota}$ is *point-countable* if every $x \in X$ belongs to
$f_i$ for at most countably many $i \in \iota$. -/
@[expose] def PointCountable (f : ι → Set X) : Prop := ∀ x : X, {i : ι | x ∈ f i}.Countable

lemma pointCountable_def (f : ι → Set X) :
    PointCountable f = ∀ x : X, {i : ι | x ∈ f i}.Countable := rfl

@[simp, grind =] theorem pointCountable_iff :
    PointCountable f ↔ ∀ x : X, {i : ι | x ∈ f i}.Countable := Iff.rfl

/-- Every point-finite family of subsets is point-countable. -/
theorem PointFinite.pointCountable (hf : PointFinite f) : PointCountable f :=
  fun x ↦ (hf x).countable

/-- Every family of subsets indexed by a countable type is point-countable. -/
theorem pointCountable_of_countable [Countable ι] (f : ι → Set X) : PointCountable f :=
  fun _ ↦ to_countable _

section Topological
variable [TopologicalSpace X]
/-- An indexed family $(f_i)_{i \in \iota}$ is *locally countable* if every $x \in X$ has a
neighborhood meeting $f_i$ for at most countably many $i \in \iota$. -/
@[expose] def LocallyCountable (f : ι → Set X) : Prop :=
  ∀ x : X, ∃ t ∈ 𝓝 x, {i : ι | (f i ∩ t).Nonempty}.Countable

lemma locallyCountable_def (f : ι → Set X) :
    LocallyCountable f = ∀ x : X, ∃ t ∈ 𝓝 x, {i : ι | (f i ∩ t).Nonempty}.Countable := rfl

@[simp, grind =] theorem locallyCountable_iff :
    LocallyCountable f ↔ ∀ x : X, ∃ t ∈ 𝓝 x, {i : ι | (f i ∩ t).Nonempty}.Countable := Iff.rfl

/-- Every locally finite family of subsets is locally countable. -/
theorem LocallyFinite.locallyCountable (hf : LocallyFinite f) : LocallyCountable f :=
  fun x ↦ let ⟨t, ht, hfin⟩ := hf x; ⟨t, ht, hfin.countable⟩

/-- Every locally countable family of subsets is point-countable. -/
theorem LocallyCountable.pointCountable (hf : LocallyCountable f) : PointCountable f := fun x ↦
  let ⟨t, ht, hcnt⟩ := hf x
  Set.Countable.mono (fun i (hi : x ∈ f i) ↦ (⟨x, hi, mem_of_mem_nhds ht⟩ : (f i ∩ t).Nonempty))
    hcnt

/-- Every family of subsets indexed by a countable type is locally countable. -/
theorem locallyCountable_of_countable [Countable ι] (f : ι → Set X) : LocallyCountable f :=
  fun _ ↦ ⟨univ, univ_mem, to_countable _⟩
end Topological
end PointAndLocallyCountable

/-- A space $X$ is *metaLindelöf* if every open cover admits a point-countable open refinement. -/
class MetaLindelofSpace (X : Type v) [TopologicalSpace X] : Prop where
  /-- Existence of a point-countable open refinement. -/
  pointCountable_refinement : ∀ (α : Type v) (s : α → Set X), (∀ a, IsOpen (s a)) →
    ⋃ a, s a = Set.univ → ∃ (β : Type v) (t : β → Set X),
      (∀ b, IsOpen (t b)) ∧ ⋃ b, t b = Set.univ ∧ PointCountable t ∧ ∀ b, ∃ a, t b ⊆ s a

@[simp, grind =] theorem metaLindelofSpace_iff {X : Type v} [TopologicalSpace X] :
    MetaLindelofSpace X ↔ ∀ (α : Type v) (s : α → Set X), (∀ a, IsOpen (s a)) →
      ⋃ a, s a = Set.univ → ∃ (β : Type v) (t : β → Set X),
        (∀ b, IsOpen (t b)) ∧ ⋃ b, t b = Set.univ ∧ PointCountable t ∧ ∀ b, ∃ a, t b ⊆ s a :=
  ⟨fun h ↦ h.pointCountable_refinement, fun h ↦ ⟨h⟩⟩

/-- A space $X$ is *paraLindelöf* if every open cover admits a locally countable open refinement.
-/
class ParaLindelofSpace (X : Type v) [TopologicalSpace X] : Prop where
  /-- Existence of a locally countable open refinement. -/
  locallyCountable_refinement : ∀ (α : Type v) (s : α → Set X), (∀ a, IsOpen (s a)) →
    ⋃ a, s a = Set.univ → ∃ (β : Type v) (t : β → Set X),
      (∀ b, IsOpen (t b)) ∧ ⋃ b, t b = Set.univ ∧ LocallyCountable t ∧ ∀ b, ∃ a, t b ⊆ s a

@[simp, grind =] theorem paraLindelofSpace_iff {X : Type v} [TopologicalSpace X] :
    ParaLindelofSpace X ↔ ∀ (α : Type v) (s : α → Set X), (∀ a, IsOpen (s a)) →
      ⋃ a, s a = Set.univ → ∃ (β : Type v) (t : β → Set X),
        (∀ b, IsOpen (t b)) ∧ ⋃ b, t b = Set.univ ∧ LocallyCountable t ∧ ∀ b, ∃ a, t b ⊆ s a :=
  ⟨fun h ↦ h.locallyCountable_refinement, fun h ↦ ⟨h⟩⟩

section MetaParaRefinements
variable {ι : Type u} {X : Type v} [TopologicalSpace X]
/-- Every open cover $(u_i)_{i \in \iota}$ of a metaLindelöf space $X$ admits a *precise*
point-countable open refinement $(v_i)_{i \in \iota}$ with $v_i \subseteq u_i$. -/
theorem MetaLindelofSpace.precise_refinement [MetaLindelofSpace X] (u : ι → Set X)
    (uo : ∀ i, IsOpen (u i)) (uc : ⋃ i, u i = Set.univ) : ∃ v : ι → Set X,
      (∀ i, IsOpen (v i)) ∧ ⋃ i, v i = Set.univ ∧ PointCountable v ∧ ∀ i, v i ⊆ u i := by
  have h := MetaLindelofSpace.pointCountable_refinement (range u) (fun r ↦ (r : Set X))
    (forall_subtype_range_iff.mpr uo) (by rwa [← sUnion_range, Subtype.range_coe])
  simp only [exists_subtype_range_iff, iUnion_eq_univ_iff] at h
  choose β t hto hXt htc ind hind using h; choose t_inv ht_inv using hXt
  refine ⟨fun i ↦ ⋃ (b : β) (_ : ind b = i), t b,
    fun _ ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ hto b,
    eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨ind (t_inv x), mem_iUnion₂.mpr ⟨t_inv x, rfl,
      ht_inv x⟩⟩, fun x ↦ ((htc x).image ind).mono fun i hi ↦ ?_, fun i x hx ↦ ?_⟩
  · obtain ⟨b, rfl, hxb⟩ := mem_iUnion₂.mp hi; exact mem_image_of_mem ind hxb
  · obtain ⟨b, rfl, hxb⟩ := mem_iUnion₂.mp hx; exact hind b hxb

/-- Every set-family open cover $\mathcal{U}$ of a metaLindelöf space $X$ admits a point-countable
open cover $\mathcal{V}$ refining $\mathcal{U}$. -/
theorem MetaLindelofSpace.exists_open_pointCountable_refinement [MetaLindelofSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : Set.IsOpenCover 𝒰) : ∃ 𝒱 : Set (Set X),
      Set.IsOpenCover 𝒱 ∧ (∀ x : X, {V ∈ 𝒱 | x ∈ V}.Countable) ∧ Topology.IsRefinement 𝒱 𝒰 := by
  obtain ⟨β, t, hto, htc, htpc, href⟩ := MetaLindelofSpace.pointCountable_refinement 𝒰 Subtype.val
    (fun a ↦ h𝒰.isOpen a.property) (by rw [← sUnion_eq_iUnion, h𝒰.sUnion_eq_univ])
  refine ⟨range t, ⟨by rintro _ ⟨b, rfl⟩; exact hto b, by rw [sUnion_range, htc]⟩,
    fun x ↦ ((htpc x).image t).mono (by rintro _ ⟨⟨b, rfl⟩, hxb⟩; exact ⟨b, hxb, rfl⟩),
    isRefinement_iff.mpr ?_⟩
  rintro _ ⟨b, rfl⟩; obtain ⟨a, ha⟩ := href b; exact ⟨a.val, a.property, ha⟩

/-- Every open cover $(u_i)_{i \in \iota}$ of a paraLindelöf space $X$ admits a *precise* locally
countable open refinement $(v_i)_{i \in \iota}$ with $v_i \subseteq u_i$. -/
theorem ParaLindelofSpace.precise_refinement [ParaLindelofSpace X] (u : ι → Set X)
    (uo : ∀ i, IsOpen (u i)) (uc : ⋃ i, u i = Set.univ) : ∃ v : ι → Set X,
      (∀ i, IsOpen (v i)) ∧ ⋃ i, v i = Set.univ ∧ LocallyCountable v ∧ ∀ i, v i ⊆ u i := by
  have h := ParaLindelofSpace.locallyCountable_refinement (range u) (fun r ↦ (r : Set X))
    (forall_subtype_range_iff.mpr uo) (by rwa [← sUnion_range, Subtype.range_coe])
  simp only [exists_subtype_range_iff, iUnion_eq_univ_iff] at h
  choose β t hto hXt htlc ind hind using h
  choose t_inv ht_inv using hXt; choose W hxW hW using htlc
  refine ⟨fun i ↦ ⋃ (b : β) (_ : ind b = i), t b,
    fun _ ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ hto b,
    eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨ind (t_inv x), mem_iUnion₂.mpr ⟨t_inv x, rfl,
      ht_inv x⟩⟩, fun x ↦ ⟨W x, hxW x, ((hW x).image ind).mono ?_⟩, fun i x hx ↦ ?_⟩
  · rintro i ⟨y, hy, hyW⟩; obtain ⟨b, rfl, hyb⟩ := mem_iUnion₂.mp hy
    exact mem_image_of_mem ind ⟨y, hyb, hyW⟩
  · obtain ⟨b, rfl, hxb⟩ := mem_iUnion₂.mp hx; exact hind b hxb

/-- Every set-family open cover $\mathcal{U}$ of a paraLindelöf space $X$ admits a locally
countable open cover $\mathcal{V}$ refining $\mathcal{U}$. -/
theorem ParaLindelofSpace.exists_open_locallyCountable_refinement [ParaLindelofSpace X]
    {𝒰 : Set (Set X)} (h𝒰 : Set.IsOpenCover 𝒰) : ∃ 𝒱 : Set (Set X), Set.IsOpenCover 𝒱 ∧
      (∀ x : X, ∃ W, IsOpen W ∧ x ∈ W ∧ {V ∈ 𝒱 | (V ∩ W).Nonempty}.Countable) ∧
      Topology.IsRefinement 𝒱 𝒰 := by
  obtain ⟨β, t, hto, htc, htlc, href⟩ := ParaLindelofSpace.locallyCountable_refinement 𝒰 Subtype.val
    (fun a ↦ h𝒰.isOpen a.property) (by rw [← sUnion_eq_iUnion, h𝒰.sUnion_eq_univ])
  refine ⟨range t, ⟨by rintro _ ⟨b, rfl⟩; exact hto b, by rw [sUnion_range, htc]⟩, fun x ↦ ?_,
    isRefinement_iff.mpr ?_⟩
  · obtain ⟨W₀, hW₀, hcnt⟩ := htlc x; obtain ⟨W, hWW₀, hWo, hxW⟩ := mem_nhds_iff.mp hW₀
    refine ⟨W, hWo, hxW, (hcnt.image t).mono ?_⟩
    rintro _ ⟨⟨b, rfl⟩, hne⟩; exact ⟨b, hne.mono (inter_subset_inter_right _ hWW₀), rfl⟩
  · rintro _ ⟨b, rfl⟩; obtain ⟨a, ha⟩ := href b; exact ⟨a.val, a.property, ha⟩

/-- Every paracompact space is paraLindelöf. -/
instance (priority := 100) ParacompactSpace.toParaLindelofSpace [ParacompactSpace X] :
    ParaLindelofSpace X where
  locallyCountable_refinement α s ho hu :=
    let ⟨β, t, hto, htc, htlf, hts⟩ := ParacompactSpace.locallyFinite_refinement α s ho hu
    ⟨β, t, hto, htc, htlf.locallyCountable, hts⟩

/-- Every paraLindelöf space is metaLindelöf. -/
instance (priority := 100) ParaLindelofSpace.toMetaLindelofSpace [ParaLindelofSpace X] :
    MetaLindelofSpace X where
  pointCountable_refinement α s ho hu :=
    let ⟨β, t, hto, htc, htlc, hts⟩ := ParaLindelofSpace.locallyCountable_refinement α s ho hu
    ⟨β, t, hto, htc, htlc.pointCountable, hts⟩

/-- Every metacompact space is metaLindelöf. -/
instance (priority := 100) MetacompactSpace.toMetaLindelofSpace [MetacompactSpace X] :
    MetaLindelofSpace X where
  pointCountable_refinement α s ho hu :=
    let ⟨β, t, hto, htc, htpf, hts⟩ := MetacompactSpace.pointFinite_refinement α s ho hu
    ⟨β, t, hto, htc, htpf.pointCountable, hts⟩

/-- Every Lindelöf space is paraLindelöf, witnessed by countable open subcovers. -/
instance (priority := 100) LindelofSpace.toParaLindelofSpace [LindelofSpace X] :
    ParaLindelofSpace X where
  locallyCountable_refinement _ s ho hu := by
    obtain ⟨r, hrcnt, hrcov⟩ := isLindelof_univ.elim_countable_subcover s ho hu.ge
    have : Countable r := hrcnt.to_subtype
    exact ⟨r, fun b ↦ s b.val, fun b ↦ ho b.val,
      univ_subset_iff.mp (hrcov.trans (by rw [biUnion_eq_iUnion])),
      locallyCountable_of_countable _, fun b ↦ ⟨b.val, Subset.rfl⟩⟩
end MetaParaRefinements
/-! ### Barycentric refinements, star refinements, and Stone's theorem -/
namespace Topology


section StoneStarRefinement
variable {X : Type*} [TopologicalSpace X] [R1Space X] [ParacompactSpace X]
/-- **Stone's open barycentric refinement theorem** on paracompact $\mathrm{R}_1$ spaces. -/
theorem exists_open_isBarycentricRefinement {𝒰 : Set (Set X)} (h𝒰 : Set.IsOpenCover 𝒰) :
    ∃ 𝒱 : Set (Set X),
      Set.IsOpenCover 𝒱 ∧ PaperLib.CoveringUniformity.IsBarycentricRefinement 𝒱 𝒰 := by
  obtain ⟨v, hvo, hvc, hvlf, hvu⟩ :=
      precise_refinement (fun i : 𝒰 ↦ i.val) (fun i ↦ h𝒰.isOpen i.property)
    (by rw [← sUnion_eq_iUnion, h𝒰.sUnion_eq_univ])
  obtain ⟨w, hwc, _, hwcl⟩ := exists_iUnion_eq_closure_subset hvo hvlf.point_finite hvc
  let F : 𝒰 → Set X := fun i ↦ closure (w i)
  have hFlf : LocallyFinite F := hvlf.subset hwcl
  have hFcov : ⋃ i, F i = Set.univ :=
    univ_subset_iff.mp (hwc.symm.trans_subset (iUnion_mono fun _ ↦ subset_closure))
  let V : X → Set X := fun y ↦
    (⋂ (i : 𝒰) (_ : y ∈ F i), v i) ∩ (⋂ (i : 𝒰) (_ : y ∉ F i), (F i)ᶜ)
  have hVo : ∀ y : X, IsOpen (V y) := fun y ↦ by
    refine IsOpen.inter ((hFlf.point_finite y).isOpen_biInter fun i _ ↦ hvo i) ?_
    have hcl : IsClosed (⋃ i : {i : 𝒰 // y ∉ F i}, F i.val) :=
      (hFlf.comp_injective Subtype.val_injective).isClosed_iUnion fun _ ↦ isClosed_closure
    simpa only [compl_iUnion, iInter_subtype] using hcl.isOpen_compl
  have hyV : ∀ y : X, y ∈ V y := fun y ↦
    ⟨mem_iInter₂.mpr fun i hyF ↦ hwcl i hyF, mem_iInter₂.mpr fun _ hyF ↦ hyF⟩
  refine ⟨range V, ⟨by rintro _ ⟨y, rfl⟩; exact hVo y,
    eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr ⟨V x, ⟨x, rfl⟩, hyV x⟩⟩, fun x ↦ ?_⟩
  obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hFcov ▸ mem_univ x)
  refine ⟨i₀.val, i₀.property, fun z hz ↦ hvu i₀ ?_⟩
  obtain ⟨_, ⟨y, rfl⟩, hxVy, hzVy⟩ := PaperLib.CoveringUniformity.mem_coverPointStar_iff.mp hz
  exact mem_iInter₂.mp hzVy.1 i₀ (by_contra fun hnyF ↦ mem_iInter₂.mp hxVy.2 i₀ hnyF hxi₀)

/-- **Stone's open star refinement theorem** on paracompact $\mathrm{R}_1$ spaces. -/
theorem exists_open_isStarRefinement {𝒰 : Set (Set X)} (h𝒰 : Set.IsOpenCover 𝒰) :
    ∃ ℬ : Set (Set X), Set.IsOpenCover ℬ ∧ PaperLib.CoveringUniformity.IsStarRefinement ℬ 𝒰 := by
  obtain ⟨𝒱, h𝒱, hb₁⟩ := exists_open_isBarycentricRefinement h𝒰
  obtain ⟨𝒲, h𝒲, hb₂⟩ := exists_open_isBarycentricRefinement h𝒱
  let ℬ : Set (Set X) := {W ∈ 𝒲 | W.Nonempty}
  have hℬ_cov : Set.IsOpenCover ℬ := ⟨fun W hW ↦ h𝒲.isOpen hW.1,
    eq_univ_iff_forall.mpr fun x ↦
      let ⟨W, hW, hxW⟩ := h𝒲.exists_mem x; mem_sUnion.mpr ⟨W, ⟨hW, x, hxW⟩, hxW⟩⟩
  have hb₂' : PaperLib.CoveringUniformity.IsBarycentricRefinement ℬ 𝒱 := fun x ↦
    let ⟨V, hV, hsub⟩ := hb₂ x
    ⟨V, hV, (PaperLib.CoveringUniformity.coverPointStar_mono (sep_subset _ _) x).trans hsub⟩
  exact ⟨ℬ, hℬ_cov, hb₂'.isStarRefinement_of_forall_nonempty hb₁ fun _ hW ↦ hW.2⟩

/-- **Iterated open star refinement theorem** on paracompact $\mathrm{R}_1$ spaces. -/
theorem exists_open_iteratedCoverStar_refinement (m : ℕ) {𝒰 : Set (Set X)}
    (h𝒰 : Set.IsOpenCover 𝒰) :
    ∃ ℬ : Set (Set X), Set.IsOpenCover ℬ ∧ ∀ W ∈ ℬ, ∃ U ∈ 𝒰, iteratedCoverStar m W ℬ ⊆ U := by
  induction m with
  | zero => exact ⟨𝒰, h𝒰, fun W hW ↦ ⟨W, hW, Subset.rfl⟩⟩
  | succ k ih =>
    obtain ⟨ℬ₀, hℬ₀, h₀⟩ := ih; obtain ⟨ℬ, hℬ, hstar⟩ := exists_open_isStarRefinement hℬ₀
    refine ⟨ℬ, hℬ, fun W' hW' ↦ ?_⟩
    obtain ⟨W, hW, hWW'⟩ := hstar W' hW'; obtain ⟨U, hU, hWU⟩ := h₀ W hW
    exact ⟨U, hU, iteratedCoverStar_succ_right k W' ℬ ▸
      (hstar.isRefinement.iteratedCoverStar_subset hWW' k).trans hWU⟩
end StoneStarRefinement

/-- On a regular Lindelöf space $X$, every open cover admits an open $m$-th iterated star
refinement. -/
theorem exists_open_iteratedCoverStar_refinement_of_lindelofSpace {X : Type*} [TopologicalSpace X]
    [RegularSpace X] [LindelofSpace X] (m : ℕ) {𝒰 : Set (Set X)} (h𝒰 : Set.IsOpenCover 𝒰) :
    ∃ ℬ : Set (Set X), Set.IsOpenCover ℬ ∧ ∀ W ∈ ℬ, ∃ U ∈ 𝒰, iteratedCoverStar m W ℬ ⊆ U :=
  let _ : ParacompactSpace X := TauCeti.paracompactSpace_of_regularSpace_lindelofSpace
  exists_open_iteratedCoverStar_refinement m h𝒰

section R1Sharpness
private lemma mem_one_of_generateOpen_fin3 {W : Set (Fin 3)}
    (hW : TopologicalSpace.GenerateOpen {{(0 : Fin 3), 1}, {1, 2}} W) :
    W = ∅ ∨ (1 : Fin 3) ∈ W := by
  induction hW with
  | basic U hU =>
    rcases hU with rfl | hU
    · exact Or.inr (by simp)
    · rw [mem_singleton_iff] at hU; subst hU; exact Or.inr (by simp)
  | univ => exact Or.inr (mem_univ 1)
  | inter s t _ _ ihs iht =>
    exact ihs.elim (fun h ↦ Or.inl (h ▸ empty_inter t)) fun hs ↦
      iht.elim (fun h ↦ Or.inl (h ▸ inter_empty s)) fun ht ↦ Or.inr ⟨hs, ht⟩
  | sUnion S _ ih =>
    by_cases hemp : ⋃₀ S = ∅
    · exact Or.inl hemp
    · obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp hemp; obtain ⟨U, hUS, hxU⟩ := mem_sUnion.mp hx
      rcases ih U hUS with rfl | h1U
      · exact False.elim hxU
      · exact Or.inr (mem_sUnion.mpr ⟨U, hUS, h1U⟩)

/-- Sharpness of `[R1Space X]` in Stone's theorem on `Fin 3` with `generateFrom {{0, 1}, {1, 2}}`.
-/
theorem exists_paracompactSpace_not_exists_open_isStarRefinement :
    ∃ (τ : TopologicalSpace (Fin 3)) (𝒰 : Set (Set (Fin 3))),
      τ = TopologicalSpace.generateFrom {{0, 1}, {1, 2}} ∧
      @ParacompactSpace (Fin 3) τ ∧ ¬ @R1Space (Fin 3) τ ∧ @Set.IsOpenCover (Fin 3) τ 𝒰 ∧
      (¬ ∃ 𝒱 : Set (Set (Fin 3)),
        @Set.IsOpenCover (Fin 3) τ 𝒱 ∧ PaperLib.CoveringUniformity.IsBarycentricRefinement 𝒱 𝒰) ∧
      (¬ ∃ ℬ : Set (Set (Fin 3)),
        @Set.IsOpenCover (Fin 3) τ ℬ ∧ PaperLib.CoveringUniformity.IsStarRefinement ℬ 𝒰) := by
  let 𝒰 : Set (Set (Fin 3)) := {{0, 1}, {1, 2}}
  let τ : TopologicalSpace (Fin 3) := TopologicalSpace.generateFrom 𝒰
  let : TopologicalSpace (Fin 3) := τ
  have hpar : ParacompactSpace (Fin 3) := inferInstance
  have h𝒰_cov : Set.IsOpenCover 𝒰 := ⟨fun U hU ↦ TopologicalSpace.isOpen_generateFrom_of_mem hU,
    eq_univ_iff_forall.mpr fun x ↦ by
      fin_cases x <;> [exact mem_sUnion.mpr ⟨{0, 1}, Or.inl rfl, by simp⟩;
        exact mem_sUnion.mpr ⟨{0, 1}, Or.inl rfl, by simp⟩;
        exact mem_sUnion.mpr ⟨{1, 2}, Or.inr rfl, by simp⟩]⟩
  have hno_bary :
      ¬ ∃ 𝒱 : Set (Set (Fin 3)),
        Set.IsOpenCover 𝒱 ∧ PaperLib.CoveringUniformity.IsBarycentricRefinement 𝒱 𝒰 := by
    rintro ⟨𝒱, h𝒱, hbary⟩
    obtain ⟨V₀, hV₀, h0V₀⟩ := h𝒱.exists_mem (0 : Fin 3)
    obtain ⟨V₂, hV₂, h2V₂⟩ := h𝒱.exists_mem (2 : Fin 3)
    have h1V₀ := (mem_one_of_generateOpen_fin3 (h𝒱.isOpen hV₀)).resolve_left
      (ne_empty_iff_nonempty.mpr ⟨0, h0V₀⟩)
    have h1V₂ := (mem_one_of_generateOpen_fin3 (h𝒱.isOpen hV₂)).resolve_left
      (ne_empty_iff_nonempty.mpr ⟨2, h2V₂⟩)
    obtain ⟨U, hU, hsub⟩ := hbary 1
    have h0U := hsub (PaperLib.CoveringUniformity.mem_coverPointStar_iff.mpr ⟨V₀, hV₀, h1V₀, h0V₀⟩)
    have h2U := hsub (PaperLib.CoveringUniformity.mem_coverPointStar_iff.mpr ⟨V₂, hV₂, h1V₂, h2V₂⟩)
    rcases hU with rfl | hU
    · simp at h2U
    · rw [mem_singleton_iff] at hU; subst hU; simp at h0U
  have hno_star :
      ¬ ∃ ℬ : Set (Set (Fin 3)),
        Set.IsOpenCover ℬ ∧ PaperLib.CoveringUniformity.IsStarRefinement ℬ 𝒰 :=
    fun ⟨ℬ, hℬ, hstar⟩ ↦ hno_bary
      ⟨ℬ, hℬ, hstar.isBarycentricRefinement (isUnrestrictedCover_iff.mpr hℬ.sUnion_eq_univ)⟩
  exact ⟨τ, 𝒰, rfl, hpar, fun hr1 ↦ hno_star (@exists_open_isStarRefinement (Fin 3) τ hr1 hpar 𝒰
    h𝒰_cov), h𝒰_cov, hno_bary, hno_star⟩
end R1Sharpness
/-! ### Iterated star-compact, star-Lindelöf, and absolutely strongly star-Lindelöf spaces -/
section StarCoveringClasses
/-- **$n$-star-compact** space: every open cover $\mathcal{U}$ has finite $\mathcal{V} \subseteq
\mathcal{U}$ with $\mathrm{St}^n(\bigcup \mathcal{V}, \mathcal{U}) = X$. -/
class IsNStarCompactSpace (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a finite subfamily whose $n$-th iterated star covers $X$. -/
  exists_finite_subset_iteratedCoverStar : ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ iteratedCoverStar n (⋃₀ 𝒱) 𝒰 = Set.univ

theorem isNStarCompactSpace_iff {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsNStarCompactSpace n X ↔ ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
      ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ iteratedCoverStar n (⋃₀ 𝒱) 𝒰 = Set.univ :=
  ⟨fun h ↦ h.exists_finite_subset_iteratedCoverStar, fun h ↦ ⟨h⟩⟩

/-- **Strongly $n$-star-compact** space: every open cover $\mathcal{U}$ has finite $F \subseteq X$
with $\mathrm{St}^n(F, \mathcal{U}) = X$. -/
class IsStronglyNStarCompactSpace (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a finite subset whose $n$-th iterated star covers $X$. -/
  exists_finite_set_iteratedCoverStar : ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
    ∃ F : Set X, F.Finite ∧ iteratedCoverStar n F 𝒰 = Set.univ

theorem isStronglyNStarCompactSpace_iff {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsStronglyNStarCompactSpace n X ↔ ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
      ∃ F : Set X, F.Finite ∧ iteratedCoverStar n F 𝒰 = Set.univ :=
  ⟨fun h ↦ h.exists_finite_set_iteratedCoverStar, fun h ↦ ⟨h⟩⟩

/-- **Star-compact** ($1$-star-compact) topological space. -/
class IsStarCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a finite subfamily whose star covers $X$. -/
  exists_finite_subset_coverStar : ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ coverStar (⋃₀ 𝒱) 𝒰 = Set.univ

theorem isStarCompactSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStarCompactSpace X ↔ ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
      ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ coverStar (⋃₀ 𝒱) 𝒰 = Set.univ :=
  ⟨fun h ↦ h.exists_finite_subset_coverStar, fun h ↦ ⟨h⟩⟩

/-- **Strongly star-compact** (strongly $1$-star-compact) topological space. -/
class IsStronglyStarCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a finite subset whose star covers $X$. -/
  exists_finite_set_coverStar : ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
    ∃ F : Set X, F.Finite ∧ coverStar F 𝒰 = Set.univ

theorem isStronglyStarCompactSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStronglyStarCompactSpace X ↔ ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
      ∃ F : Set X, F.Finite ∧ coverStar F 𝒰 = Set.univ :=
  ⟨fun h ↦ h.exists_finite_set_coverStar, fun h ↦ ⟨h⟩⟩

@[simp, grind =] theorem isNStarCompactSpace_one_iff {X : Type*} [TopologicalSpace X] :
    IsNStarCompactSpace 1 X ↔ IsStarCompactSpace X := ⟨fun ⟨h⟩ ↦ ⟨h⟩, fun ⟨h⟩ ↦ ⟨h⟩⟩

@[simp, grind =] theorem isStronglyNStarCompactSpace_one_iff {X : Type*} [TopologicalSpace X] :
    IsStronglyNStarCompactSpace 1 X ↔ IsStronglyStarCompactSpace X :=
  ⟨fun ⟨h⟩ ↦ ⟨h⟩, fun ⟨h⟩ ↦ ⟨h⟩⟩

@[simp, grind =] theorem isNStarCompactSpace_zero_iff_compactSpace {X : Type*}
    [TopologicalSpace X] : IsNStarCompactSpace 0 X ↔ CompactSpace X := by
  refine ⟨fun h ↦ isCompact_univ_iff.mp (isCompact_of_finite_subcover fun {ι} U hUo hUcov ↦ ?_),
    fun _ ↦ ⟨fun 𝒰 h𝒰 ↦ ?_⟩⟩
  · obtain ⟨𝒱, h𝒱sub, h𝒱fin, h𝒱univ⟩ := h.exists_finite_subset_iteratedCoverStar (range U)
      ⟨by rintro _ ⟨i, rfl⟩; exact hUo i, by rw [sUnion_range, univ_subset_iff.mp hUcov]⟩
    simp only [iteratedCoverStar_zero] at h𝒱univ; choose g hg using fun V : 𝒱 ↦ h𝒱sub V.property
    classical
    refine ⟨h𝒱fin.toFinset.attach.image fun V ↦ g ⟨V.val, h𝒱fin.mem_toFinset.mp V.property⟩, fun x
        _ ↦ ?_⟩
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp (h𝒱univ.symm ▸ mem_univ x)
    exact mem_iUnion₂.mpr ⟨g ⟨V, hV⟩,
      Finset.mem_image.mpr ⟨⟨V, h𝒱fin.mem_toFinset.mpr hV⟩, Finset.mem_attach _ _, rfl⟩,
      (hg ⟨V, hV⟩).symm ▸ hxV⟩
  · obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun V : 𝒰 ↦ V.val)
      (fun V ↦ h𝒰.isOpen V.property) (by rw [← sUnion_eq_iUnion, h𝒰.sUnion_eq_univ])
    refine ⟨Subtype.val '' (t : Set 𝒰), by rintro _ ⟨V, _, rfl⟩; exact V.property,
      t.finite_toSet.image Subtype.val, ?_⟩
    rw [iteratedCoverStar_zero, sUnion_image]; exact univ_subset_iff.mp ht

/-- A space $X$ is **$n$-star-Lindelöf** if every open cover $\mathcal{U}$ of $X$ admits a countable
$\mathcal{V} \subseteq \mathcal{U}$ with $\mathrm{St}^n(\bigcup \mathcal{V}, \mathcal{U}) = X$. -/
class IsNStarLindelofSpace (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a countable subfamily whose $n$-th iterated star covers $X$. -/
  exists_countable_subset_iteratedCoverStar : ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ iteratedCoverStar n (⋃₀ 𝒱) 𝒰 = Set.univ

theorem isNStarLindelofSpace_iff {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsNStarLindelofSpace n X ↔ ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
      ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ iteratedCoverStar n (⋃₀ 𝒱) 𝒰 = Set.univ :=
  ⟨fun h ↦ h.exists_countable_subset_iteratedCoverStar, fun h ↦ ⟨h⟩⟩

/-- A space $X$ is **strongly $n$-star-Lindelöf** if every open cover $\mathcal{U}$ of $X$ admits a
countable $C \subseteq X$ with $\mathrm{St}^n(C, \mathcal{U}) = X$. -/
class IsStronglyNStarLindelofSpace (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a countable subset whose $n$-th iterated star covers $X$. -/
  exists_countable_set_iteratedCoverStar : ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
    ∃ C : Set X, C.Countable ∧ iteratedCoverStar n C 𝒰 = Set.univ

theorem isStronglyNStarLindelofSpace_iff {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsStronglyNStarLindelofSpace n X ↔ ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
      ∃ C : Set X, C.Countable ∧ iteratedCoverStar n C 𝒰 = Set.univ :=
  ⟨fun h ↦ h.exists_countable_set_iteratedCoverStar, fun h ↦ ⟨h⟩⟩

/-- A space $X$ is **star-Lindelöf** if every open cover $\mathcal{U}$ of $X$ admits a countable
$\mathcal{V} \subseteq \mathcal{U}$ with $\mathrm{St}(\bigcup \mathcal{V}, \mathcal{U}) = X$. -/
class IsStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a countable subfamily whose star covers $X$. -/
  exists_countable_subset_coverStar : ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ coverStar (⋃₀ 𝒱) 𝒰 = Set.univ

theorem isStarLindelofSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStarLindelofSpace X ↔ ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
      ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ coverStar (⋃₀ 𝒱) 𝒰 = Set.univ :=
  ⟨fun h ↦ h.exists_countable_subset_coverStar, fun h ↦ ⟨h⟩⟩

/-- A space $X$ is **strongly star-Lindelöf** if every open cover $\mathcal{U}$ of $X$ admits a
countable $C \subseteq X$ with $\mathrm{St}(C, \mathcal{U}) = X$. -/
class IsStronglyStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a countable subset whose star covers $X$. -/
  exists_countable_set_coverStar : ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
    ∃ C : Set X, C.Countable ∧ coverStar C 𝒰 = Set.univ

theorem isStronglyStarLindelofSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStronglyStarLindelofSpace X ↔ ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
      ∃ C : Set X, C.Countable ∧ coverStar C 𝒰 = Set.univ :=
  ⟨fun h ↦ h.exists_countable_set_coverStar, fun h ↦ ⟨h⟩⟩

@[simp, grind =] theorem isNStarLindelofSpace_one_iff {X : Type*} [TopologicalSpace X] :
    IsNStarLindelofSpace 1 X ↔ IsStarLindelofSpace X := ⟨fun ⟨h⟩ ↦ ⟨h⟩, fun ⟨h⟩ ↦ ⟨h⟩⟩

@[simp, grind =] theorem isStronglyNStarLindelofSpace_one_iff {X : Type*} [TopologicalSpace X] :
    IsStronglyNStarLindelofSpace 1 X ↔ IsStronglyStarLindelofSpace X :=
  ⟨fun ⟨h⟩ ↦ ⟨h⟩, fun ⟨h⟩ ↦ ⟨h⟩⟩

@[simp, grind =] theorem isNStarLindelofSpace_zero_iff_lindelofSpace {X : Type*}
    [TopologicalSpace X] : IsNStarLindelofSpace 0 X ↔ LindelofSpace X := by
  refine ⟨fun h ↦ isLindelof_univ_iff.mp
      (isLindelof_of_countable_subcover fun {ι} U hUo hUcov ↦ ?_), fun _ ↦ ⟨fun 𝒰 h𝒰 ↦ ?_⟩⟩
  · obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱univ⟩ := h.exists_countable_subset_iteratedCoverStar (range U)
      ⟨by rintro _ ⟨i, rfl⟩; exact hUo i, by rw [sUnion_range, univ_subset_iff.mp hUcov]⟩
    simp only [iteratedCoverStar_zero] at h𝒱univ
    have : Countable 𝒱 := h𝒱cnt.to_subtype; choose g hg using fun V : 𝒱 ↦ h𝒱sub V.property
    exact ⟨range g, countable_range g, fun x _ ↦
      let ⟨V, hV, hxV⟩ := mem_sUnion.mp (h𝒱univ.symm ▸ mem_univ x)
      mem_iUnion₂.mpr ⟨g ⟨V, hV⟩, ⟨⟨V, hV⟩, rfl⟩, (hg ⟨V, hV⟩).symm ▸ hxV⟩⟩
  · obtain ⟨r, hrcnt, hrcov⟩ := isLindelof_univ.elim_countable_subcover (fun V : 𝒰 ↦ V.val)
      (fun V ↦ h𝒰.isOpen V.property) (by rw [← sUnion_eq_iUnion, h𝒰.sUnion_eq_univ])
    refine ⟨Subtype.val '' r, by rintro _ ⟨V, _, rfl⟩; exact V.property, hrcnt.image Subtype.val,
        ?_⟩
    rw [iteratedCoverStar_zero, sUnion_image]; exact univ_subset_iff.mp hrcov

/-- A space $X$ is **absolutely strongly star-Lindelöf** if for every open cover $\mathcal{U}$ of
$X$ and dense $D \subseteq X$ there exists a countable $C \subseteq D$ with
$\mathrm{St}(C, \mathcal{U}) = X$. -/
class IsAbsStronglyStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Existence of a countable subset of any dense set whose star covers $X$. -/
  exists_countable_subset_dense_coverStar : ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
    ∀ D : Set X, Dense D → ∃ C ⊆ D, C.Countable ∧ coverStar C 𝒰 = Set.univ

theorem isAbsStronglyStarLindelofSpace_iff {X : Type*} [TopologicalSpace X] :
    IsAbsStronglyStarLindelofSpace X ↔ ∀ 𝒰 : Set (Set X), Set.IsOpenCover 𝒰 →
      ∀ D : Set X, Dense D → ∃ C ⊆ D, C.Countable ∧ coverStar C 𝒰 = Set.univ :=
  ⟨fun h ↦ h.exists_countable_subset_dense_coverStar, fun h ↦ ⟨h⟩⟩
end StarCoveringClasses
/-! ### Hierarchy and bridges among star-covering classes -/
section StarCoveringHierarchy
variable {X : Type*} [TopologicalSpace X]
/-- Every strongly $n$-star-compact space is $n$-star-compact. -/
instance (priority := 100) IsStronglyNStarCompactSpace.isNStarCompactSpace {n : ℕ}
    [IsStronglyNStarCompactSpace n X] : IsNStarCompactSpace n X where
  exists_finite_subset_iteratedCoverStar 𝒰 h𝒰 := by
    obtain ⟨F, hFfin, hFuniv⟩ :=
      IsStronglyNStarCompactSpace.exists_finite_set_iteratedCoverStar (n := n) 𝒰 h𝒰
    have : Finite F := hFfin.to_subtype; choose U hU𝒰 hxU using fun x : F ↦ h𝒰.exists_mem x.val
    exact ⟨range U, by rintro _ ⟨x, rfl⟩; exact hU𝒰 x, finite_range U, univ_subset_iff.mp
      (hFuniv ▸ iteratedCoverStar_mono_left fun x hx ↦ mem_sUnion.mpr ⟨U ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩,
        hxU _⟩)⟩

/-- Every $n$-star-compact space is strongly $(n+1)$-star-compact. -/
theorem IsNStarCompactSpace.isStronglyNStarCompactSpace_succ {n : ℕ} [IsNStarCompactSpace n X] :
    IsStronglyNStarCompactSpace (n + 1) X where
  exists_finite_set_iteratedCoverStar 𝒰 h𝒰 := by
    obtain ⟨𝒱, h𝒱sub, h𝒱fin, h𝒱univ⟩ :=
      IsNStarCompactSpace.exists_finite_subset_iteratedCoverStar (n := n) 𝒰 h𝒰
    let 𝒱' : Set (Set X) := {V ∈ 𝒱 | V.Nonempty}
    have : Finite 𝒱' := (h𝒱fin.subset (sep_subset _ _)).to_subtype
    choose f hf using fun V : 𝒱' ↦ V.property.2
    refine ⟨range f, finite_range f, univ_subset_iff.mp ?_⟩
    rw [← iteratedCoverStar_succ_right, ← h𝒱univ]
    exact iteratedCoverStar_mono_left fun x hx ↦ let ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
      mem_coverStar_iff.mpr
        ⟨V, h𝒱sub hV, hxV, f ⟨V, hV, x, hxV⟩, hf ⟨V, hV, x, hxV⟩, mem_range_self _⟩

/-- Monotonicity of `Topology.IsNStarCompactSpace` in $n$. -/
theorem IsNStarCompactSpace.mono {m n : ℕ} (hmn : m ≤ n) [IsNStarCompactSpace m X] :
    IsNStarCompactSpace n X where
  exists_finite_subset_iteratedCoverStar 𝒰 h𝒰 :=
    let ⟨𝒱, h𝒱sub, h𝒱fin, h𝒱univ⟩ :=
      IsNStarCompactSpace.exists_finite_subset_iteratedCoverStar (n := m) 𝒰 h𝒰
    ⟨𝒱, h𝒱sub, h𝒱fin, univ_subset_iff.mp
      (h𝒱univ ▸ iteratedCoverStar_mono_nat_of_sUnion_eq_univ hmn h𝒰.sUnion_eq_univ)⟩

/-- Monotonicity of `Topology.IsStronglyNStarCompactSpace` in $n$. -/
theorem IsStronglyNStarCompactSpace.mono {m n : ℕ} (hmn : m ≤ n)
    [IsStronglyNStarCompactSpace m X] : IsStronglyNStarCompactSpace n X where
  exists_finite_set_iteratedCoverStar 𝒰 h𝒰 :=
    let ⟨F, hFfin, hFuniv⟩ :=
      IsStronglyNStarCompactSpace.exists_finite_set_iteratedCoverStar (n := m) 𝒰 h𝒰
    ⟨F, hFfin, univ_subset_iff.mp
      (hFuniv ▸ iteratedCoverStar_mono_nat_of_sUnion_eq_univ hmn h𝒰.sUnion_eq_univ)⟩

/-- Every strongly $n$-star-Lindelöf space is $n$-star-Lindelöf. -/
instance (priority := 100) IsStronglyNStarLindelofSpace.isNStarLindelofSpace {n : ℕ}
    [IsStronglyNStarLindelofSpace n X] : IsNStarLindelofSpace n X where
  exists_countable_subset_iteratedCoverStar 𝒰 h𝒰 := by
    obtain ⟨C, hCcnt, hCuniv⟩ :=
      IsStronglyNStarLindelofSpace.exists_countable_set_iteratedCoverStar (n := n) 𝒰 h𝒰
    have : Countable C := hCcnt.to_subtype; choose U hU𝒰 hxU using fun x : C ↦ h𝒰.exists_mem x.val
    exact ⟨range U, by rintro _ ⟨x, rfl⟩; exact hU𝒰 x, countable_range U, univ_subset_iff.mp
      (hCuniv ▸ iteratedCoverStar_mono_left fun x hx ↦ mem_sUnion.mpr ⟨U ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩,
        hxU _⟩)⟩

/-- Every $n$-star-Lindelöf space is strongly $(n+1)$-star-Lindelöf. -/
theorem IsNStarLindelofSpace.isStronglyNStarLindelofSpace_succ {n : ℕ}
    [IsNStarLindelofSpace n X] : IsStronglyNStarLindelofSpace (n + 1) X where
  exists_countable_set_iteratedCoverStar 𝒰 h𝒰 := by
    obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱univ⟩ :=
      IsNStarLindelofSpace.exists_countable_subset_iteratedCoverStar (n := n) 𝒰 h𝒰
    let 𝒱' : Set (Set X) := {V ∈ 𝒱 | V.Nonempty}
    have : Countable 𝒱' := (h𝒱cnt.mono (sep_subset _ _)).to_subtype
    choose f hf using fun V : 𝒱' ↦ V.property.2
    refine ⟨range f, countable_range f, univ_subset_iff.mp ?_⟩
    rw [← iteratedCoverStar_succ_right, ← h𝒱univ]
    exact iteratedCoverStar_mono_left fun x hx ↦ let ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
      mem_coverStar_iff.mpr
        ⟨V, h𝒱sub hV, hxV, f ⟨V, hV, x, hxV⟩, hf ⟨V, hV, x, hxV⟩, mem_range_self _⟩

/-- Monotonicity of `Topology.IsNStarLindelofSpace` in $n$. -/
theorem IsNStarLindelofSpace.mono {m n : ℕ} (hmn : m ≤ n) [IsNStarLindelofSpace m X] :
    IsNStarLindelofSpace n X where
  exists_countable_subset_iteratedCoverStar 𝒰 h𝒰 :=
    let ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱univ⟩ :=
      IsNStarLindelofSpace.exists_countable_subset_iteratedCoverStar (n := m) 𝒰 h𝒰
    ⟨𝒱, h𝒱sub, h𝒱cnt, univ_subset_iff.mp
      (h𝒱univ ▸ iteratedCoverStar_mono_nat_of_sUnion_eq_univ hmn h𝒰.sUnion_eq_univ)⟩

/-- Monotonicity of `Topology.IsStronglyNStarLindelofSpace` in $n$. -/
theorem IsStronglyNStarLindelofSpace.mono {m n : ℕ} (hmn : m ≤ n)
    [IsStronglyNStarLindelofSpace m X] : IsStronglyNStarLindelofSpace n X where
  exists_countable_set_iteratedCoverStar 𝒰 h𝒰 :=
    let ⟨C, hCcnt, hCuniv⟩ :=
      IsStronglyNStarLindelofSpace.exists_countable_set_iteratedCoverStar (n := m) 𝒰 h𝒰
    ⟨C, hCcnt, univ_subset_iff.mp
      (hCuniv ▸ iteratedCoverStar_mono_nat_of_sUnion_eq_univ hmn h𝒰.sUnion_eq_univ)⟩

/-- Every $n$-star-compact space is $n$-star-Lindelöf. -/
instance (priority := 100) IsNStarCompactSpace.isNStarLindelofSpace {n : ℕ}
    [IsNStarCompactSpace n X] : IsNStarLindelofSpace n X where
  exists_countable_subset_iteratedCoverStar 𝒰 h𝒰 :=
    let ⟨𝒱, h𝒱sub, h𝒱fin, h𝒱univ⟩ :=
      IsNStarCompactSpace.exists_finite_subset_iteratedCoverStar (n := n) 𝒰 h𝒰
    ⟨𝒱, h𝒱sub, h𝒱fin.countable, h𝒱univ⟩

/-- Every strongly $n$-star-compact space is strongly $n$-star-Lindelöf. -/
instance (priority := 100) IsStronglyNStarCompactSpace.isStronglyNStarLindelofSpace {n : ℕ}
    [IsStronglyNStarCompactSpace n X] : IsStronglyNStarLindelofSpace n X where
  exists_countable_set_iteratedCoverStar 𝒰 h𝒰 :=
    let ⟨F, hFfin, hFuniv⟩ :=
      IsStronglyNStarCompactSpace.exists_finite_set_iteratedCoverStar (n := n) 𝒰 h𝒰
    ⟨F, hFfin.countable, hFuniv⟩

/-- Every Lindelöf space is absolutely strongly star-Lindelöf. -/
instance (priority := 100) _root_.LindelofSpace.toIsAbsStronglyStarLindelofSpace
    [LindelofSpace X] : IsAbsStronglyStarLindelofSpace X where
  exists_countable_subset_dense_coverStar 𝒰 h𝒰 D hD := by
    have h0 : IsNStarLindelofSpace 0 X := isNStarLindelofSpace_zero_iff_lindelofSpace.mpr ‹_›
    obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱univ⟩ := h0.exists_countable_subset_iteratedCoverStar 𝒰 h𝒰
    simp only [iteratedCoverStar_zero] at h𝒱univ
    let 𝒱' : Set (Set X) := {V ∈ 𝒱 | V.Nonempty}
    have : Countable 𝒱' := (h𝒱cnt.mono (sep_subset _ _)).to_subtype
    choose f hfV hfD using fun V : 𝒱' ↦ hD.inter_open_nonempty V.val (h𝒰.isOpen
        (h𝒱sub V.property.1)) V.property.2
    refine ⟨range f, by rintro _ ⟨V, rfl⟩; exact hfD V, countable_range f,
      eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp (h𝒱univ.symm ▸ mem_univ x)
    exact mem_coverStar_iff.mpr
      ⟨V, h𝒱sub hV, hxV, f ⟨V, hV, x, hxV⟩, hfV ⟨V, hV, x, hxV⟩, mem_range_self _⟩

/-- Every absolutely strongly star-Lindelöf space is strongly star-Lindelöf. -/
instance (priority := 100) IsAbsStronglyStarLindelofSpace.toIsStronglyStarLindelofSpace
    [IsAbsStronglyStarLindelofSpace X] : IsStronglyStarLindelofSpace X where
  exists_countable_set_coverStar 𝒰 h𝒰 :=
    let ⟨C, _, hCcnt, hCuniv⟩ :=
      IsAbsStronglyStarLindelofSpace.exists_countable_subset_dense_coverStar 𝒰 h𝒰 univ dense_univ
    ⟨C, hCcnt, hCuniv⟩

/-- Every strongly star-Lindelöf space is star-Lindelöf. -/
instance (priority := 100) IsStronglyStarLindelofSpace.toIsStarLindelofSpace
    [IsStronglyStarLindelofSpace X] : IsStarLindelofSpace X :=
  have : IsStronglyNStarLindelofSpace 1 X := isStronglyNStarLindelofSpace_one_iff.mpr ‹_›
  isNStarLindelofSpace_one_iff.mp inferInstance

/-- Every separable topological space is strongly star-Lindelöf. -/
instance (priority := 100) _root_.TopologicalSpace.SeparableSpace.toIsStronglyStarLindelofSpace
    [TopologicalSpace.SeparableSpace X] : IsStronglyStarLindelofSpace X where
  exists_countable_set_coverStar 𝒰 h𝒰 := by
    obtain ⟨D, hDcnt, hDdense⟩ := TopologicalSpace.exists_countable_dense X
    exact ⟨D, hDcnt, eq_univ_iff_forall.mpr fun x ↦ let ⟨U, hU, hxU⟩ := h𝒰.exists_mem x
      mem_coverStar_iff.mpr ⟨U, hU, hxU, hDdense.inter_open_nonempty U (h𝒰.isOpen hU) ⟨x, hxU⟩⟩⟩

/-- Every compact topological space is strongly star-compact. -/
instance (priority := 100) _root_.CompactSpace.toIsStronglyStarCompactSpace
    [CompactSpace X] : IsStronglyStarCompactSpace X :=
  have h0 : IsNStarCompactSpace 0 X := isNStarCompactSpace_zero_iff_compactSpace.mpr ‹_›
  isStronglyNStarCompactSpace_one_iff.mp h0.isStronglyNStarCompactSpace_succ

/-- Every strongly star-compact space is star-compact. -/
instance (priority := 100) IsStronglyStarCompactSpace.toIsStarCompactSpace
    [IsStronglyStarCompactSpace X] : IsStarCompactSpace X :=
  have : IsStronglyNStarCompactSpace 1 X := isStronglyNStarCompactSpace_one_iff.mpr ‹_›
  isNStarCompactSpace_one_iff.mp inferInstance

/-- Every strongly star-compact space is strongly star-Lindelöf. -/
instance (priority := 100) IsStronglyStarCompactSpace.toIsStronglyStarLindelofSpace
    [IsStronglyStarCompactSpace X] : IsStronglyStarLindelofSpace X :=
  have : IsStronglyNStarCompactSpace 1 X := isStronglyNStarCompactSpace_one_iff.mpr ‹_›
  isStronglyNStarLindelofSpace_one_iff.mp inferInstance

/-- Every star-compact space is star-Lindelöf. -/
instance (priority := 100) IsStarCompactSpace.toIsStarLindelofSpace
    [IsStarCompactSpace X] : IsStarLindelofSpace X :=
  have : IsNStarCompactSpace 1 X := isNStarCompactSpace_one_iff.mpr ‹_›
  isNStarLindelofSpace_one_iff.mp inferInstance

/-- Every countably compact $\mathrm{T}_1$ space is strongly star-compact. -/
instance (priority := 100) _root_.CountablyCompactSpace.isStronglyStarCompactSpace
    [T1Space X] [CountablyCompactSpace X] : IsStronglyStarCompactSpace X where
  exists_finite_set_coverStar 𝒰 h𝒰 := by
    classical
    by_contra hno
    have hmiss : ∀ A : Finset X, ∃ y : X, y ∉ coverStar (A : Set X) 𝒰 := fun A ↦ by
      by_contra hall; push Not at hall; exact hno ⟨A, A.finite_toSet, eq_univ_iff_forall.mpr hall⟩
    choose next hnext using hmiss
    let A : ℕ → Finset X := Nat.rec ∅ fun _ s ↦ insert (next s) s
    let x : ℕ → X := fun n ↦ next (A n)
    have hA_mono : ∀ ⦃m n : ℕ⦄, m ≤ n → A m ⊆ A n := fun m n hmn ↦
      Nat.leRec Subset.rfl (fun _ _ ih ↦ ih.trans (Finset.subset_insert _ _)) hmn
    have hsep : ∀ ⦃i j : ℕ⦄, i < j → x j ∉ coverStar {x i} 𝒰 := fun i j hij hmem ↦
      hnext (A j) (coverStar_mono_left (singleton_subset_iff.mpr
        (Finset.mem_coe.mpr (hA_mono (Nat.succ_le_of_lt hij) (Finset.mem_insert_self _ _)))) hmem)
    have hsub : ∀ U ∈ 𝒰, ∀ i j : ℕ, x i ∈ U → x j ∈ U → i = j := fun U hU i j hxi hxj ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact False.elim (hsep hij (mem_coverStar_iff.mpr ⟨U, hU, hxj, x i, hxi, rfl⟩))
      · rfl
      · exact False.elim (hsep hji (mem_coverStar_iff.mpr ⟨U, hU, hxi, x j, hxj, rfl⟩))
    have hx_inj : Injective x := fun i j hij ↦
      let ⟨U, hU, hxi⟩ := h𝒰.exists_mem (x i); hsub U hU i j hxi (hij ▸ hxi)
    obtain ⟨a, -, hacc⟩ := CountablyCompactSpace.isCountablyCompact_univ.exists_accPt_of_infinite
      (subset_univ (range x)) (infinite_range_of_injective hx_inj)
    have ha_cl : a ∈ closure (range x \ {a}) := mem_closure_iff_clusterPt.mpr <|
      (accPt_iff_clusterPt.mp hacc).mono <| inf_principal.trans_le <|
        principal_mono.mpr fun _ hy ↦ ⟨hy.2, hy.1⟩
    obtain ⟨U, hU, haU⟩ := h𝒰.exists_mem a
    obtain ⟨_, hx₁U, ⟨i, rfl⟩, hx₁a⟩ :=
      nonempty_def.mp (mem_closure_iff.mp ha_cl U (h𝒰.isOpen hU) haU)
    obtain ⟨_, ⟨hx₂U, hx₂i⟩, ⟨j, rfl⟩, -⟩ := nonempty_def.mp <|
      mem_closure_iff.mp ha_cl (U \ {x i}) ((h𝒰.isOpen hU).sdiff isClosed_singleton)
        ⟨haU, fun h ↦ hx₁a (mem_singleton_iff.mp h).symm⟩
    exact hx₂i (congrArg x (hsub U hU j i hx₂U hx₁U))

/-- **Fleischman's theorem**: a Hausdorff ($\mathrm{T}_2$) topological space is countably compact
if and only if it is strongly star-compact. -/
theorem countablyCompactSpace_iff_isStronglyStarCompactSpace [T2Space X] :
    CountablyCompactSpace X ↔ IsStronglyStarCompactSpace X := by
  refine ⟨fun _ ↦ inferInstance, fun hSSC ↦ ?_⟩
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_infinite_subset_has_accPt]
  intro B _ hB; by_contra hno_acc; push Not at hno_acc
  let e : ℕ ↪ B := hB.natEmbedding
  let x : ℕ → X := Subtype.val ∘ e
  have hx_inj : Injective x := Subtype.val_injective.comp e.injective
  let S : Set X := range x
  have hS_sub : S ⊆ B := by rintro _ ⟨n, rfl⟩; exact (e n).property
  have hS_no_acc : ∀ z : X, z ∉ closure (S \ {z}) := fun z hz ↦
    hno_acc z (mem_univ z) (accPt_iff_clusterPt.mpr <| (mem_closure_iff_clusterPt.mp hz).mono <|
      le_inf (principal_mono.mpr fun _ h ↦ h.2) (principal_mono.mpr fun _ h ↦ hS_sub h.1))
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]; intro z hz
    rw [← sdiff_union_inter S {z}, closure_union] at hz
    exact hz.elim (fun h ↦ False.elim (hS_no_acc z h)) fun h ↦
      ((((finite_singleton z).subset inter_subset_right).isClosed.closure_eq) ▸ h).1
  let G : ℕ → Set X := fun n ↦ (closure (S \ {x n}))ᶜ
  have hGS : ∀ n, G n ∩ S ⊆ {x n} := fun n z ⟨hzG, hzS⟩ ↦
    by_contra fun hzne ↦ hzG (subset_closure ⟨hzS, hzne⟩)
  choose A_set B_set hAo hBo hxA hxB hAB_disj using fun (p : {p : ℕ × ℕ // p.1 < p.2}) ↦
    t2_separation (hx_inj.ne p.property.ne)
  let W : ℕ → Set X := fun n ↦ G n ∩
    (⋂ (m : ℕ) (_ : m ≤ 2 * n) (h : n < m), A_set ⟨(n, m), h⟩) ∩
    (⋂ (m : ℕ) (_ : m ≤ n) (h : m < n), B_set ⟨(m, n), h⟩)
  have hWo : ∀ n, IsOpen (W n) := fun n ↦ (isClosed_closure.isOpen_compl.inter <|
    (finite_le_nat (2 * n)).isOpen_biInter fun m _ ↦
      isOpen_iInter_of_finite fun h ↦ hAo ⟨(n, m), h⟩).inter <|
    (finite_le_nat n).isOpen_biInter fun m _ ↦ isOpen_iInter_of_finite fun h ↦ hBo ⟨(m, n), h⟩
  have hxW : ∀ n, x n ∈ W n := fun n ↦ ⟨⟨hS_no_acc (x n),
    mem_iInter₂.mpr fun m _ ↦ mem_iInter.mpr fun h ↦ hxA ⟨(n, m), h⟩⟩,
    mem_iInter₂.mpr fun m _ ↦ mem_iInter.mpr fun h ↦ hxB ⟨(m, n), h⟩⟩
  have hW_sep : ∀ {r n m : ℕ}, r ≤ n → m ≤ 2 * r → n < m → Disjoint (W n) (W m) :=
    fun _ _ hnm ↦ (hAB_disj ⟨(_, _), hnm⟩).mono
      (inter_subset_left.trans <| inter_subset_right.trans fun _ hz ↦
        mem_iInter.mp (mem_iInter₂.mp hz _ (by omega)) hnm)
      (inter_subset_right.trans fun _ hz ↦
        mem_iInter.mp (mem_iInter₂.mp hz _ (le_of_lt hnm)) hnm)
  let 𝒰 : Set (Set X) := insert Sᶜ (range W)
  have h𝒰_cov : Set.IsOpenCover 𝒰 := ⟨by
      rintro U (rfl | ⟨n, rfl⟩); exacts [hS_closed.isOpen_compl, hWo n],
    eq_univ_iff_forall.mpr fun z ↦ by
      by_cases hzS : z ∈ S
      · obtain ⟨n, rfl⟩ := hzS; exact mem_sUnion.mpr ⟨W n, Or.inr ⟨n, rfl⟩, hxW n⟩
      · exact mem_sUnion.mpr ⟨Sᶜ, Or.inl rfl, hzS⟩⟩
  obtain ⟨F, hFfin, hFuniv⟩ := hSSC.exists_finite_set_coverStar 𝒰 h𝒰_cov
  classical
  let F₀ : Finset X := hFfin.toFinset
  let r : ℕ := F₀.card
  let I : Finset ℕ := Finset.Icc r (2 * r)
  have hhit : ∀ j : I, ∃ p : F₀, p.val ∈ W j.val := fun ⟨j, _⟩ ↦ by
    obtain ⟨U, hU, hxjU, y, hyU, hyF⟩ := mem_coverStar_iff.mp (hFuniv.symm ▸ mem_univ (x j))
    rcases hU with rfl | ⟨k, rfl⟩
    · exact False.elim (hxjU ⟨j, rfl⟩)
    · obtain rfl : j = k := hx_inj (mem_singleton_iff.mp (hGS k ⟨hxjU.1.1, j, rfl⟩))
      exact ⟨⟨y, hFfin.mem_toFinset.mpr hyF⟩, hyU⟩
  choose p hp using hhit
  have hp_inj : Injective p := fun j₁ j₂ hpeq ↦ by
    by_contra hjne
    obtain ⟨hj₁l, hj₁u⟩ := Finset.mem_Icc.mp j₁.property; obtain ⟨hj₂l, hj₂u⟩ :=
        Finset.mem_Icc.mp j₂.property
    rcases lt_or_gt_of_ne (fun h ↦ hjne (Subtype.ext h) : j₁.val ≠ j₂.val) with hlt | hgt
    · exact disjoint_left.mp (hW_sep hj₁l hj₂u hlt) (hp j₁) (congrArg Subtype.val hpeq ▸ hp j₂)
    · exact disjoint_left.mp (hW_sep hj₂l hj₁u hgt) (congrArg Subtype.val hpeq ▸ hp j₂) (hp j₁)
  have hcard : I.card ≤ F₀.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective p hp_inj
  have hI_card : I.card = r + 1 := by rw [Nat.card_Icc]; omega
  omega

/-- On a paracompact $\mathrm{R}_1$ space $X$, compactness is equivalent to $m$-star-compactness. -/
theorem compactSpace_iff_isNStarCompactSpace [R1Space X] [ParacompactSpace X] (m : ℕ) :
    CompactSpace X ↔ IsNStarCompactSpace m X := by
  refine ⟨fun _ ↦ (isNStarCompactSpace_zero_iff_compactSpace.mpr ‹_›).mono (Nat.zero_le m),
    fun hSC ↦ isNStarCompactSpace_zero_iff_compactSpace.mp ⟨fun 𝒰 h𝒰 ↦ ?_⟩⟩
  obtain ⟨ℬ, hℬ, href⟩ := exists_open_iteratedCoverStar_refinement m h𝒰
  obtain ⟨𝒲, h𝒲sub, h𝒲fin, h𝒲univ⟩ := hSC.exists_finite_subset_iteratedCoverStar ℬ hℬ
  have : Finite 𝒲 := h𝒲fin.to_subtype
  choose U hU𝒰 hWU using fun W : 𝒲 ↦ href W.val (h𝒲sub W.property)
  exact ⟨range U, by rintro _ ⟨W, rfl⟩; exact hU𝒰 W, finite_range U, univ_subset_iff.mp <| by
    rw [iteratedCoverStar_zero, ← h𝒲univ, iteratedCoverStar_sUnion_left]
    exact iUnion₂_subset fun W hW _ hx ↦ mem_sUnion.mpr ⟨U ⟨W, hW⟩, ⟨⟨W, hW⟩, rfl⟩, hWU ⟨W, hW⟩ hx⟩⟩

/-- On a paracompact $\mathrm{R}_1$ space $X$, `LindelofSpace X` is equivalent to
`IsNStarLindelofSpace m X`. -/
theorem lindelofSpace_iff_isNStarLindelofSpace [R1Space X] [ParacompactSpace X] (m : ℕ) :
    LindelofSpace X ↔ IsNStarLindelofSpace m X := by
  refine ⟨fun _ ↦ (isNStarLindelofSpace_zero_iff_lindelofSpace.mpr ‹_›).mono (Nat.zero_le m),
    fun hSL ↦ isNStarLindelofSpace_zero_iff_lindelofSpace.mp ⟨fun 𝒰 h𝒰 ↦ ?_⟩⟩
  obtain ⟨ℬ, hℬ, href⟩ := exists_open_iteratedCoverStar_refinement m h𝒰
  obtain ⟨𝒲, h𝒲sub, h𝒲cnt, h𝒲univ⟩ := hSL.exists_countable_subset_iteratedCoverStar ℬ hℬ
  have : Countable 𝒲 := h𝒲cnt.to_subtype
  choose U hU𝒰 hWU using fun W : 𝒲 ↦ href W.val (h𝒲sub W.property)
  exact ⟨range U, by rintro _ ⟨W, rfl⟩; exact hU𝒰 W, countable_range U, univ_subset_iff.mp <| by
    rw [iteratedCoverStar_zero, ← h𝒲univ, iteratedCoverStar_sUnion_left]
    exact iUnion₂_subset fun W hW _ hx ↦ mem_sUnion.mpr ⟨U ⟨W, hW⟩, ⟨⟨W, hW⟩, rfl⟩, hWU ⟨W, hW⟩ hx⟩⟩

/-- `TopologicalSpace.FirstUncountableOrdinal` ($\Omega_0 = [0, \omega_1)$) is strongly
star-compact yet neither compact nor Lindelöf. -/
theorem isStronglyStarCompactSpace_firstUncountableOrdinal :
    IsStronglyStarCompactSpace TopologicalSpace.FirstUncountableOrdinal ∧
      ¬ CompactSpace TopologicalSpace.FirstUncountableOrdinal ∧
      ¬ LindelofSpace TopologicalSpace.FirstUncountableOrdinal := by
  have : CountablyCompactSpace TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.countablyCompactSpace_firstUncountableOrdinal
  exact ⟨inferInstance, TopologicalSpace.not_compactSpace_firstUncountableOrdinal,
    TopologicalSpace.not_lindelofSpace_firstUncountableOrdinal⟩
end StarCoveringHierarchy
end Topology
