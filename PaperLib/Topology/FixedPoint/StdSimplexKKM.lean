module

public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Geometry.Convex.ConvexSpace.Topology

import PaperLib.Topology.FixedPoint.ColorfulKKM
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Coordinate Simplex Faces, KKM Covers, and Gale's Colorful KKM on `StdSimplex`

This module develops coordinate faces of TauCeti's canonical probability simplex
`Convexity.StdSimplex`, open and closed Knaster–Kuratowski–Mazurkiewicz (KKM) covers on
`Convexity.StdSimplex ℝ ι`, active-support characterizations and index-equivalence transport along
`Equiv.stdSimplexHomeomorph`, closed-cover shrinking of open KKM covers via metric
distance-to-complement gauges, Gale's (1984) colorful KKM theorem and the closed and open KKM
intersection theorems on `Convexity.StdSimplex ℝ ι`, and concrete examples and sharpness
constructions.

## Main declarations

- `Convexity.StdSimplex.face`: coordinate face `{x | ∀ j ∉ s, x.weights j = 0}` of
  `Convexity.StdSimplex 𝕜 ι` spanned by `s : Finset ι`, with `face_empty`, `face_univ`,
  `face_mono`, `face_inter`, `mem_of_mem_face_of_pos`, `single_mem_face_iff`, `face_nonempty_iff`,
  `range_map_subtype_eq_face`, `isClosed_face`, and `isCompact_face`.
- `Convexity.StdSimplex.IsOpenKKMCover`, `Convexity.StdSimplex.IsClosedKKMCover`: open and closed
  KKM covers of `Convexity.StdSimplex ℝ ι`, active-support characterizations, boundary-exclusion
  constructors, reindexing invariance under `Equiv.stdSimplexHomeomorph`, and closed-cover
  shrinking `Convexity.StdSimplex.IsOpenKKMCover.exists_isClosedKKMCover_subset`.
- `Convexity.StdSimplex.exists_perm_nonempty_iInter_of_fintype_isClosedKKMCover`,
  `Convexity.StdSimplex.exists_perm_nonempty_iInter_of_fintype_isOpenKKMCover`,
  `Convexity.StdSimplex.exists_perm_nonempty_iInter_of_isClosedKKMCover`,
  `Convexity.StdSimplex.exists_perm_nonempty_iInter_of_isOpenKKMCover`,
  `Convexity.StdSimplex.IsClosedKKMCover.nonempty_iInter`,
  `Convexity.StdSimplex.nonempty_iInter_of_isClosedKKMCover`,
  `Convexity.StdSimplex.IsOpenKKMCover.nonempty_iInter`,
  `Convexity.StdSimplex.nonempty_iInter_of_isOpenKKMCover`: Gale's colorful KKM theorem and the
  closed and open KKM intersection theorems on `Convexity.StdSimplex ℝ ι`.
- `Convexity.StdSimplex.openPosWeightCover`, `Convexity.StdSimplex.closedBarycentricCover`,
  `Convexity.StdSimplex.openStrictMajorityFamily`, `Convexity.StdSimplex.colorfulSharpnessFamily`:
  canonical positive, singleton-intersection, non-KKM, and single-color sharpness witnesses.

## References

* Shira Zerbib, *Bounds on piercing and line-piercing numbers in families of convex sets in the
  plane*, arXiv:2303.16240 (2023) (source licensed under CC0 1.0).
-/

public section

namespace Convexity.StdSimplex

section SimplexFaces

/-- The coordinate face $\sigma_s(K) = \{x \in \Delta_\iota(K) \mid \forall j \notin s,\,
x_j = 0\}$ of `Convexity.StdSimplex 𝕜 ι` spanned by `s : Finset ι`. -/
def face (𝕜 : Type*) [Semiring 𝕜] [PartialOrder 𝕜] {ι : Type*} (s : Finset ι) :
    Set (StdSimplex 𝕜 ι) :=
  {x | ∀ j ∉ s, x.weights j = 0}

theorem face_def (𝕜 : Type*) [Semiring 𝕜] [PartialOrder 𝕜] {ι : Type*} (s : Finset ι) :
    face 𝕜 s = {x | ∀ j ∉ s, x.weights j = 0} := by rfl

@[simp, grind =]
theorem mem_face_iff {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] {ι : Type*} {s : Finset ι}
    {x : StdSimplex 𝕜 ι} : x ∈ face 𝕜 s ↔ ∀ j ∉ s, x.weights j = 0 := Iff.rfl

/-- Over a nontrivial partially ordered semiring `𝕜`, the empty coordinate face `face 𝕜 ∅` is
empty because simplex weights sum to `1 ≠ 0`. -/
@[simp]
theorem face_empty {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [Nontrivial 𝕜] {ι : Type*} :
    face 𝕜 (∅ : Finset ι) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ x.weights_ne_zero ?_
  ext j
  exact hx j (Finset.notMem_empty j)

/-- On a finite index type `ι`, `face 𝕜 Finset.univ` is all of `StdSimplex 𝕜 ι`. -/
@[simp]
theorem face_univ {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] {ι : Type*} [Fintype ι] :
    face 𝕜 (Finset.univ : Finset ι) = Set.univ := by
  ext x; simp

/-- Monotonicity of coordinate faces: if `s ⊆ t`, then `face 𝕜 s ⊆ face 𝕜 t`. -/
theorem face_mono {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] {ι : Type*} {s t : Finset ι}
    (hst : s ⊆ t) : face 𝕜 s ⊆ face 𝕜 t :=
  fun _ hx j hjt ↦ hx j fun hjs ↦ hjt (hst hjs)

/-- The coordinate face of `s ∩ t` equals `face 𝕜 s ∩ face 𝕜 t`. -/
@[simp]
theorem face_inter {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) : face 𝕜 (s ∩ t) = face 𝕜 s ∩ face 𝕜 t := by
  refine Set.Subset.antisymm
    (Set.subset_inter (face_mono Finset.inter_subset_left) (face_mono Finset.inter_subset_right))
    fun x ⟨hxs, hxt⟩ j hj ↦ ?_
  by_cases hjs : j ∈ s
  · exact hxt j fun hjt ↦ hj (Finset.mem_inter.mpr ⟨hjs, hjt⟩)
  · exact hxs j hjs

/-- If `x ∈ face 𝕜 s` and `0 < x.weights i`, then `i ∈ s`. -/
theorem mem_of_mem_face_of_pos {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] {ι : Type*}
    {s : Finset ι} {x : StdSimplex 𝕜 ι} {i : ι} (hx : x ∈ face 𝕜 s) (hi : 0 < x.weights i) :
    i ∈ s :=
  by_contra fun his ↦ hi.ne' (hx i his)

/-- Over a strictly ordered semiring `𝕜`, `single i ∈ face 𝕜 s` if and only if `i ∈ s`. -/
@[grind =]
theorem single_mem_face_iff {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {ι : Type*} {s : Finset ι} {i : ι} : single i ∈ face 𝕜 s ↔ i ∈ s := by
  simp only [mem_face_iff, weights_single]
  refine ⟨fun h ↦ by_contra fun his ↦ (one_ne_zero (α := 𝕜)) (by simpa using h i his),
    fun his j hjs ↦ Finsupp.single_eq_of_ne' (fun hji ↦ hjs (hji ▸ his))⟩

/-- Over a strictly ordered semiring `𝕜`, `face 𝕜 s` is nonempty iff `s` is nonempty. -/
@[simp]
theorem face_nonempty_iff {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {ι : Type*} {s : Finset ι} : (face 𝕜 s).Nonempty ↔ s.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨single i, single_mem_face_iff.mpr hi⟩⟩
  by_contra hs
  rw [Finset.not_nonempty_iff_eq_empty] at hs
  subst hs
  exact Set.notMem_empty x (face_empty (𝕜 := 𝕜) (ι := ι) ▸ hx)

/-- Over a strictly ordered semiring `𝕜`, `face 𝕜 s` is the range of `map ((↑) : s → ι)`. -/
theorem range_map_subtype_eq_face {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {ι : Type*} (s : Finset ι) :
    Set.range (map (R := 𝕜) ((↑) : s → ι)) = face 𝕜 s := by
  ext x; rw [mem_range_map_iff, mem_face_iff]; simp

/-- Every coordinate face `face ℝ s` is closed in `StdSimplex ℝ ι`. -/
theorem isClosed_face {ι : Type*} (s : Finset ι) : IsClosed (face ℝ s) := by
  have heq : face ℝ s =
      ⋂ j ∈ ({j : ι | j ∉ s} : Set ι), {x : StdSimplex ℝ ι | x.weights j = 0} := by ext x; simp
  rw [heq]
  exact isClosed_biInter fun j _ ↦ isClosed_eq (continuous_weights_apply ℝ j) continuous_const

/-- Every coordinate face `face ℝ s` is compact in `StdSimplex ℝ ι`. -/
theorem isCompact_face {ι : Type*} (s : Finset ι) : IsCompact (face ℝ s) := by
  rw [← range_map_subtype_eq_face s]
  exact isCompact_range (continuous_map ℝ ((↑) : s → ι))

end SimplexFaces

section KKMCovers

/-- A family `A : ι → Set (StdSimplex ℝ ι)` is an open Knaster–Kuratowski–Mazurkiewicz (KKM) cover
if every `A i` is open and every nonempty finite coordinate face `face ℝ s` is covered by
`⋃ i ∈ s, A i`. -/
def IsOpenKKMCover {ι : Type*} (A : ι → Set (StdSimplex ℝ ι)) : Prop :=
  (∀ i, IsOpen (A i)) ∧ ∀ s : Finset ι, s.Nonempty → face ℝ s ⊆ ⋃ i ∈ s, A i

theorem isOpenKKMCover_def {ι : Type*} (A : ι → Set (StdSimplex ℝ ι)) :
    IsOpenKKMCover A ↔
      (∀ i, IsOpen (A i)) ∧ ∀ s : Finset ι, s.Nonempty → face ℝ s ⊆ ⋃ i ∈ s, A i := Iff.rfl

theorem isOpenKKMCover_iff {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)} :
    IsOpenKKMCover A ↔
      (∀ i, IsOpen (A i)) ∧ ∀ s : Finset ι, s.Nonempty → face ℝ s ⊆ ⋃ i ∈ s, A i := Iff.rfl

theorem IsOpenKKMCover.isOpen {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)}
    (hA : IsOpenKKMCover A) (i : ι) : IsOpen (A i) := hA.1 i

theorem IsOpenKKMCover.face_subset {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)}
    (hA : IsOpenKKMCover A) {s : Finset ι} (hs : s.Nonempty) : face ℝ s ⊆ ⋃ i ∈ s, A i :=
  hA.2 s hs

theorem IsOpenKKMCover.face_subset_of_finset {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)}
    (hA : IsOpenKKMCover A) (s : Finset ι) : face ℝ s ⊆ ⋃ i ∈ s, A i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact hA.2 s hs

/-- Characterization of `IsOpenKKMCover A` quantifying over all finite subsets `s : Finset ι`. -/
theorem isOpenKKMCover_iff_forall_face {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)} :
    IsOpenKKMCover A ↔ (∀ i, IsOpen (A i)) ∧ ∀ s : Finset ι, face ℝ s ⊆ ⋃ i ∈ s, A i :=
  ⟨fun hA ↦ ⟨hA.1, hA.face_subset_of_finset⟩, fun ⟨ho, hf⟩ ↦ ⟨ho, fun s _ ↦ hf s⟩⟩

/-- Active-coordinate characterization of open KKM covers: `A` is an open KKM cover iff each `A i`
is open and every `x ∈ StdSimplex ℝ ι` lies in `A i` for some `i` with `0 < x.weights i`. -/
theorem isOpenKKMCover_iff_exists_pos {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)} :
    IsOpenKKMCover A ↔
      (∀ i, IsOpen (A i)) ∧ ∀ x : StdSimplex ℝ ι, ∃ i : ι, 0 < x.weights i ∧ x ∈ A i := by
  refine and_congr_right fun _ ↦ ⟨fun hcov x ↦ ?_, fun hpos s _ x hx ↦ ?_⟩
  · have hs : x.weights.support.Nonempty := x.support_weights_nonempty
    have hxf : x ∈ face ℝ x.weights.support := fun j hj ↦ Finsupp.notMem_support_iff.mp hj
    obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp (hcov x.weights.support hs hxf)
    exact ⟨i, (x.weights_nonneg i).lt_of_ne' (Finsupp.mem_support_iff.mp his), hxi⟩
  · obtain ⟨i, hipos, hxi⟩ := hpos x
    exact Set.mem_iUnion₂.mpr ⟨i, mem_of_mem_face_of_pos hx hipos, hxi⟩

/-- Boundary-exclusion constructor for `IsOpenKKMCover`. -/
theorem isOpenKKMCover_of_iUnion_eq_univ {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)}
    (hopen : ∀ i, IsOpen (A i)) (hcov : ⋃ i, A i = Set.univ)
    (hbdy : ∀ (i : ι) (x : StdSimplex ℝ ι), x.weights i = 0 → x ∉ A i) :
    IsOpenKKMCover A := by
  refine isOpenKKMCover_iff_exists_pos.mpr ⟨hopen, fun x ↦ ?_⟩
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
  exact ⟨i, (x.weights_nonneg i).lt_of_ne' fun h0 ↦ hbdy i x h0 hxi, hxi⟩

/-- Pointwise open enlargement preserves `IsOpenKKMCover`. -/
theorem IsOpenKKMCover.mono {ι : Type*} {A B : ι → Set (StdSimplex ℝ ι)}
    (hA : IsOpenKKMCover A) (hB : ∀ i, IsOpen (B i)) (hsub : ∀ i, A i ⊆ B i) :
    IsOpenKKMCover B :=
  ⟨hB, fun s hs ↦ (hA.2 s hs).trans (Set.iUnion₂_mono fun i _ ↦ hsub i)⟩

/-- A family `A : ι → Set (StdSimplex ℝ ι)` is a closed KKM cover if every `A i` is closed and
every nonempty finite coordinate face `face ℝ s` is covered by `⋃ i ∈ s, A i`. -/
def IsClosedKKMCover {ι : Type*} (A : ι → Set (StdSimplex ℝ ι)) : Prop :=
  (∀ i, IsClosed (A i)) ∧ ∀ s : Finset ι, s.Nonempty → face ℝ s ⊆ ⋃ i ∈ s, A i

theorem isClosedKKMCover_def {ι : Type*} (A : ι → Set (StdSimplex ℝ ι)) :
    IsClosedKKMCover A ↔
      (∀ i, IsClosed (A i)) ∧ ∀ s : Finset ι, s.Nonempty → face ℝ s ⊆ ⋃ i ∈ s, A i := Iff.rfl

theorem isClosedKKMCover_iff {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)} :
    IsClosedKKMCover A ↔
      (∀ i, IsClosed (A i)) ∧ ∀ s : Finset ι, s.Nonempty → face ℝ s ⊆ ⋃ i ∈ s, A i := Iff.rfl

theorem IsClosedKKMCover.isClosed {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)}
    (hA : IsClosedKKMCover A) (i : ι) : IsClosed (A i) := hA.1 i

theorem IsClosedKKMCover.face_subset {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)}
    (hA : IsClosedKKMCover A) {s : Finset ι} (hs : s.Nonempty) : face ℝ s ⊆ ⋃ i ∈ s, A i :=
  hA.2 s hs

theorem IsClosedKKMCover.face_subset_of_finset {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)}
    (hA : IsClosedKKMCover A) (s : Finset ι) : face ℝ s ⊆ ⋃ i ∈ s, A i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact hA.2 s hs

/-- Characterization of `IsClosedKKMCover A` over all finite subsets `s : Finset ι`. -/
theorem isClosedKKMCover_iff_forall_face {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)} :
    IsClosedKKMCover A ↔ (∀ i, IsClosed (A i)) ∧ ∀ s : Finset ι, face ℝ s ⊆ ⋃ i ∈ s, A i :=
  ⟨fun hA ↦ ⟨hA.1, hA.face_subset_of_finset⟩, fun ⟨hc, hf⟩ ↦ ⟨hc, fun s _ ↦ hf s⟩⟩

/-- Active-coordinate characterization of closed KKM covers: `A` is a closed KKM cover iff each
`A i` is closed and every `x` lies in `A i` for some `i` with `0 < x.weights i`. -/
theorem isClosedKKMCover_iff_exists_pos {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)} :
    IsClosedKKMCover A ↔
      (∀ i, IsClosed (A i)) ∧ ∀ x : StdSimplex ℝ ι, ∃ i : ι, 0 < x.weights i ∧ x ∈ A i := by
  refine and_congr_right fun _ ↦ ⟨fun hcov x ↦ ?_, fun hpos s _ x hx ↦ ?_⟩
  · have hs : x.weights.support.Nonempty := x.support_weights_nonempty
    have hxf : x ∈ face ℝ x.weights.support := fun j hj ↦ Finsupp.notMem_support_iff.mp hj
    obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp (hcov x.weights.support hs hxf)
    exact ⟨i, (x.weights_nonneg i).lt_of_ne' (Finsupp.mem_support_iff.mp his), hxi⟩
  · obtain ⟨i, hipos, hxi⟩ := hpos x
    exact Set.mem_iUnion₂.mpr ⟨i, mem_of_mem_face_of_pos hx hipos, hxi⟩

/-- Boundary-exclusion constructor for `IsClosedKKMCover`. -/
theorem isClosedKKMCover_of_iUnion_eq_univ {ι : Type*} {A : ι → Set (StdSimplex ℝ ι)}
    (hclosed : ∀ i, IsClosed (A i)) (hcov : ⋃ i, A i = Set.univ)
    (hbdy : ∀ (i : ι) (x : StdSimplex ℝ ι), x.weights i = 0 → x ∉ A i) :
    IsClosedKKMCover A := by
  refine isClosedKKMCover_iff_exists_pos.mpr ⟨hclosed, fun x ↦ ?_⟩
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
  exact ⟨i, (x.weights_nonneg i).lt_of_ne' fun h0 ↦ hbdy i x h0 hxi, hxi⟩

/-- Pointwise closed enlargement preserves `IsClosedKKMCover`. -/
theorem IsClosedKKMCover.mono {ι : Type*} {A B : ι → Set (StdSimplex ℝ ι)}
    (hA : IsClosedKKMCover A) (hB : ∀ i, IsClosed (B i)) (hsub : ∀ i, A i ⊆ B i) :
    IsClosedKKMCover B :=
  ⟨hB, fun s hs ↦ (hA.2 s hs).trans (Set.iUnion₂_mono fun i _ ↦ hsub i)⟩

private lemma weights_map_equiv_apply {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (x : StdSimplex ℝ ι₁)
    (i : ι₁) : (map e x).weights (e i) = x.weights i := by
  rw [weights_map, Finsupp.mapDomain_equiv_apply, Equiv.symm_apply_apply]

private lemma forall_exists_pos_preimage_stdSimplexHomeomorph_iff {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {A : ι₂ → Set (StdSimplex ℝ ι₂)} :
    (∀ x : StdSimplex ℝ ι₁,
      ∃ i : ι₁, 0 < x.weights i ∧ x ∈ e.stdSimplexHomeomorph ⁻¹' A (e i)) ↔
        ∀ y : StdSimplex ℝ ι₂, ∃ j : ι₂, 0 < y.weights j ∧ y ∈ A j := by
  let h : StdSimplex ℝ ι₁ ≃ₜ StdSimplex ℝ ι₂ := e.stdSimplexHomeomorph
  refine ⟨fun hpos y ↦ ?_, fun hpos x ↦ ?_⟩
  · obtain ⟨i, hipos, hyA⟩ := hpos (h.symm y)
    have hmem : y ∈ A (e i) := by
      have h1 : h (h.symm y) ∈ A (e i) := hyA
      rwa [h.apply_symm_apply] at h1
    refine ⟨e i, ?_, hmem⟩
    have hsymm : h.symm y = map e.symm y := by simp [h]
    rw [hsymm] at hipos
    have hw := weights_map_equiv_apply e.symm y (e i)
    rw [e.symm_apply_apply] at hw
    rwa [← hw]
  · obtain ⟨j, hjpos, hxA⟩ := hpos (h x)
    refine ⟨e.symm j, ?_, by simpa [h, e.apply_symm_apply] using hxA⟩
    have hx_eq : h x = map e x := by simp [h]
    rw [hx_eq] at hjpos
    have hw := weights_map_equiv_apply e x (e.symm j)
    rw [e.apply_symm_apply] at hw
    rwa [← hw]

/-- Equivalence invariance of `IsOpenKKMCover` under `Equiv.stdSimplexHomeomorph`. -/
theorem isOpenKKMCover_preimage_stdSimplexHomeomorph_iff {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {A : ι₂ → Set (StdSimplex ℝ ι₂)} :
    IsOpenKKMCover (fun i ↦ e.stdSimplexHomeomorph ⁻¹' A (e i)) ↔ IsOpenKKMCover A := by
  rw [isOpenKKMCover_iff_exists_pos, isOpenKKMCover_iff_exists_pos,
    forall_exists_pos_preimage_stdSimplexHomeomorph_iff e]
  refine and_congr_left' ⟨fun ho j ↦ ?_,
    fun ho i ↦ (ho (e i)).preimage e.stdSimplexHomeomorph.continuous⟩
  have hj := e.stdSimplexHomeomorph.isOpen_preimage.mp (ho (e.symm j))
  rwa [e.apply_symm_apply] at hj

/-- Equivalence invariance of `IsOpenKKMCover` under `StdSimplex.map e` for `e : ι₁ ≃ ι₂`. -/
@[simp]
theorem isOpenKKMCover_preimage_map_iff {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {A : ι₂ → Set (StdSimplex ℝ ι₂)} :
    IsOpenKKMCover (fun i ↦ map e ⁻¹' A (e i)) ↔ IsOpenKKMCover A := by
  simpa only [Equiv.coe_stdSimplexHomeomorph] using
    isOpenKKMCover_preimage_stdSimplexHomeomorph_iff e

/-- Equivalence invariance of `IsClosedKKMCover` under `Equiv.stdSimplexHomeomorph`. -/
theorem isClosedKKMCover_preimage_stdSimplexHomeomorph_iff {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {A : ι₂ → Set (StdSimplex ℝ ι₂)} :
    IsClosedKKMCover (fun i ↦ e.stdSimplexHomeomorph ⁻¹' A (e i)) ↔ IsClosedKKMCover A := by
  rw [isClosedKKMCover_iff_exists_pos, isClosedKKMCover_iff_exists_pos,
    forall_exists_pos_preimage_stdSimplexHomeomorph_iff e]
  refine and_congr_left' ⟨fun hc j ↦ ?_,
    fun hc i ↦ (hc (e i)).preimage e.stdSimplexHomeomorph.continuous⟩
  have hj := e.stdSimplexHomeomorph.isClosed_preimage.mp (hc (e.symm j))
  rwa [e.apply_symm_apply] at hj

/-- Equivalence invariance of `IsClosedKKMCover` under `StdSimplex.map e` for `e : ι₁ ≃ ι₂`. -/
@[simp]
theorem isClosedKKMCover_preimage_map_iff {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    {A : ι₂ → Set (StdSimplex ℝ ι₂)} :
    IsClosedKKMCover (fun i ↦ map e ⁻¹' A (e i)) ↔ IsClosedKKMCover A := by
  simpa only [Equiv.coe_stdSimplexHomeomorph] using
    isClosedKKMCover_preimage_stdSimplexHomeomorph_iff e

end KKMCovers

section ShrinkingLemma

/-- **Closed-cover shrinking lemma for open KKM covers**: on any finite nonempty index type `ι`,
every open KKM cover `A` of `StdSimplex ℝ ι` admits a closed KKM cover `C` with `C i ⊆ A i` and
`∀ x ∈ C i, 0 < x.weights i` for every `i : ι`. -/
theorem IsOpenKKMCover.exists_isClosedKKMCover_subset {ι : Type*} [Finite ι] [Nonempty ι]
    {A : ι → Set (StdSimplex ℝ ι)} (hA : IsOpenKKMCover A) :
    ∃ C : ι → Set (StdSimplex ℝ ι),
      IsClosedKKMCover C ∧ (∀ i, C i ⊆ A i) ∧ ∀ i, ∀ x ∈ C i, 0 < x.weights i := by
  classical
  have := Fintype.ofFinite ι
  let emb : StdSimplex ℝ ι → (ι → ℝ) := fun t ↦ ⇑t.weights
  have hemb : Topology.IsEmbedding emb := isEmbedding_toFun_comp_weights ℝ ι
  let B : ι → Set (StdSimplex ℝ ι) := fun i ↦ A i ∩ {x | 0 < x.weights i}
  have hB_open : ∀ i, IsOpen (B i) := fun i ↦
    (hA.isOpen i).inter (isOpen_lt continuous_const (continuous_weights_apply ℝ i))
  have hB_cov : ∀ x : StdSimplex ℝ ι, ∃ i : ι, x ∈ B i := fun x ↦ by
    obtain ⟨i, hipos, hxi⟩ := (isOpenKKMCover_iff_exists_pos.mp hA).2 x
    exact ⟨i, hxi, hipos⟩
  let d : ι → StdSimplex ℝ ι → ℝ := fun i x ↦
    if ((B i)ᶜ).Nonempty then Metric.infDist (emb x) (emb '' (B i)ᶜ) else 1
  have hd_cont : ∀ i, Continuous (d i) := fun i ↦ by
    dsimp only [d]; split_ifs
    · exact (Metric.continuous_infDist_pt (emb '' (B i)ᶜ)).comp hemb.continuous
    · exact continuous_const
  have hd_nonneg : ∀ i x, 0 ≤ d i x := fun i x ↦ by
    dsimp only [d]; split_ifs
    · exact Metric.infDist_nonneg
    · exact zero_le_one
  have hd_pos_iff : ∀ i x, 0 < d i x ↔ x ∈ B i := fun i x ↦ by
    dsimp only [d]; split_ifs with hne
    · have hK_closed : IsClosed (emb '' (B i)ᶜ) :=
        ((hB_open i).isClosed_compl.isCompact.image hemb.continuous).isClosed
      rw [← hK_closed.notMem_iff_infDist_pos (hne.image emb)]
      exact ⟨fun hnot ↦ by_contra fun hxB ↦ hnot ⟨x, hxB, rfl⟩,
        fun hxB ⟨y, hyc, hyx⟩ ↦ hyc (hemb.injective hyx ▸ hxB)⟩
    · have hBu : B i = Set.univ := Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hne)
      simp [hBu]
  let g : StdSimplex ℝ ι → ℝ := fun x ↦ ∑ i : ι, d i x
  have hg_cont : Continuous g := continuous_finsetSum Finset.univ fun i _ ↦ hd_cont i
  have hg_pos : ∀ x, 0 < g x := fun x ↦ by
    obtain ⟨i₀, hi₀⟩ := hB_cov x
    exact ((hd_pos_iff i₀ x).mpr hi₀).trans_le
      (Finset.single_le_sum (fun i _ ↦ hd_nonneg i x) (Finset.mem_univ i₀))
  obtain ⟨x₀, -, hx₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg_cont.continuousOn
  let m : ℝ := g x₀
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let ε : ℝ := m / (Fintype.card ι : ℝ)
  have hε_pos : 0 < ε := div_pos (hg_pos x₀) hcard_pos
  let C : ι → Set (StdSimplex ℝ ι) := fun i ↦ {x | ε ≤ d i x}
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦ isClosed_le continuous_const (hd_cont i)
  have hCB : ∀ i, C i ⊆ B i := fun i x hxC ↦ (hd_pos_iff i x).mp (hε_pos.trans_le hxC)
  have hC_cov : ∀ x : StdSimplex ℝ ι, ∃ i : ι, x ∈ C i := fun x ↦ by
    by_contra hall; push Not at hall
    have hlt : ∑ i : ι, d i x < ∑ _i : ι, ε :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ lt_of_not_ge (hall i)
    have hsum_ε : (∑ _i : ι, ε) = m := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ε]
      exact mul_div_cancel₀ m hcard_pos.ne'
    have hle : m ≤ ∑ i : ι, d i x := hx₀_min (Set.mem_univ x)
    linarith
  refine ⟨C, isClosedKKMCover_iff_exists_pos.mpr ⟨hC_closed, fun x ↦ ?_⟩,
    fun i x hx ↦ (hCB i hx).1, fun i x hx ↦ (hCB i hx).2⟩
  obtain ⟨i, hxi⟩ := hC_cov x
  exact ⟨i, (hCB i hxi).2, hxi⟩

end ShrinkingLemma

section OpenAndColorfulKKM

private noncomputable def stdSimplexHomeomorphKkmSimplex (ι : Type*) [Fintype ι] :
    StdSimplex ℝ ι ≃ₜ kkmSimplex ι where
  toFun x := ⟨⇑x.weights, mem_kkmSimplex_iff.mpr ⟨x.weights_nonneg, x.total_of_fintype⟩⟩
  invFun y :=
    { weights := Finsupp.equivFunOnFinite.symm y.val
      nonneg := fun i ↦ by simpa using (mem_kkmSimplex_iff.mp y.property).1 i
      total := by simpa [Finsupp.sum_fintype] using (mem_kkmSimplex_iff.mp y.property).2 }
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp
  continuous_toFun := (isEmbedding_toFun_comp_weights ℝ ι).continuous.subtype_mk _
  continuous_invFun := by
    rw [(isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
    have heq :
        ((fun t : StdSimplex ℝ ι ↦ ⇑t.weights) ∘ fun y : kkmSimplex ι ↦
          ({ weights := Finsupp.equivFunOnFinite.symm y.val
             nonneg := fun i ↦ by simpa using (mem_kkmSimplex_iff.mp y.property).1 i
             total := by
               simpa [Finsupp.sum_fintype] using (mem_kkmSimplex_iff.mp y.property).2 } :
            StdSimplex ℝ ι)) = Subtype.val := by ext y i; simp
    rw [heq]
    exact continuous_subtypeVal

private lemma weights_stdSimplexHomeomorphKkmSimplex_symm_apply {ι : Type*} [Fintype ι]
    (y : kkmSimplex ι) (i : ι) :
    ((stdSimplexHomeomorphKkmSimplex ι).symm y).weights i = y.val i := by
  simp [stdSimplexHomeomorphKkmSimplex]

private lemma kkmSimplex_face_subset_preimage {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ι → Set (StdSimplex ℝ ι)}
    (hpos : ∀ x : StdSimplex ℝ ι, ∃ j : ι, 0 < x.weights j ∧ x ∈ B j) (I : Set ι) :
    ((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' simplicialFace ι I ⊆
      ⋃ j ∈ I, (stdSimplexHomeomorphKkmSimplex ι).symm ⁻¹' B j := by
  intro y hy
  have hy_supp : ∀ j ∉ I, y.val j = 0 := (mem_simplicialFace_iff.mp hy).2.2
  obtain ⟨j, hj_pos, hj_mem⟩ := hpos ((stdSimplexHomeomorphKkmSimplex ι).symm y)
  rw [weights_stdSimplexHomeomorphKkmSimplex_symm_apply] at hj_pos
  exact Set.mem_iUnion₂.mpr ⟨j, by_contra fun hjI ↦ hj_pos.ne' (hy_supp j hjI), hj_mem⟩

/-- **Gale's colorful KKM theorem for closed KKM covers on finite nonempty index types**:
if `A c` is a closed KKM cover of `StdSimplex ℝ ι` (`[Finite ι] [Nonempty ι]`) for every `c : ι`,
then there exists `π : Equiv.Perm ι` such that `⋂ i : ι, A (π i) i` is nonempty. -/
theorem exists_perm_nonempty_iInter_of_fintype_isClosedKKMCover {ι : Type*} [Finite ι]
    [Nonempty ι] {A : ι → ι → Set (StdSimplex ℝ ι)} (hA : ∀ c, IsClosedKKMCover (A c)) :
    ∃ π : Equiv.Perm ι, (⋂ i : ι, A (π i) i).Nonempty := by
  classical
  have := Fintype.ofFinite ι
  let φ := stdSimplexHomeomorphKkmSimplex ι
  obtain ⟨π, y, hy⟩ := gale_colorful_kkm_closed_subtype
    (A := fun c j ↦ φ.symm ⁻¹' A c j)
    (fun c j ↦ ((hA c).isClosed j).preimage φ.symm.continuous)
    (fun c I ↦ kkmSimplex_face_subset_preimage (isClosedKKMCover_iff_exists_pos.mp (hA c)).2 I)
  exact ⟨π, φ.symm y, Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mp hy j⟩

/-- **Gale's colorful KKM theorem for open KKM covers on arbitrary finite nonempty index types**:
if `A c` is an open KKM cover of `StdSimplex ℝ ι` (`[Finite ι] [Nonempty ι]`) for every `c : ι`,
then there exists `π : Equiv.Perm ι` such that `⋂ i : ι, A (π i) i` is nonempty. -/
theorem exists_perm_nonempty_iInter_of_fintype_isOpenKKMCover {ι : Type*} [Finite ι] [Nonempty ι]
    {A : ι → ι → Set (StdSimplex ℝ ι)} (hA : ∀ c, IsOpenKKMCover (A c)) :
    ∃ π : Equiv.Perm ι, (⋂ i : ι, A (π i) i).Nonempty := by
  classical
  have := Fintype.ofFinite ι
  let φ := stdSimplexHomeomorphKkmSimplex ι
  obtain ⟨π, y, hy⟩ := gale_colorful_kkm_open_subtype
    (A := fun c j ↦ φ.symm ⁻¹' A c j)
    (fun c j ↦ ((hA c).isOpen j).preimage φ.symm.continuous)
    (fun c I ↦ kkmSimplex_face_subset_preimage (isOpenKKMCover_iff_exists_pos.mp (hA c)).2 I)
  exact ⟨π, φ.symm y, Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mp hy j⟩

/-- **Gale's colorful KKM theorem for closed KKM covers on `Fin (k + 1)`**: if `A c` is a closed
KKM cover of `StdSimplex ℝ (Fin (k + 1))` for every color class `c : Fin (k + 1)`, then there
exists `π : Equiv.Perm (Fin (k + 1))` such that `⋂ i : Fin (k + 1), A (π i) i` is nonempty. -/
theorem exists_perm_nonempty_iInter_of_isClosedKKMCover {k : ℕ}
    {A : Fin (k + 1) → Fin (k + 1) → Set (StdSimplex ℝ (Fin (k + 1)))}
    (hA : ∀ c, IsClosedKKMCover (A c)) :
    ∃ π : Equiv.Perm (Fin (k + 1)), (⋂ i : Fin (k + 1), A (π i) i).Nonempty :=
  exists_perm_nonempty_iInter_of_fintype_isClosedKKMCover hA

/-- **Gale's colorful KKM theorem for open KKM covers on `Fin (k + 1)`**: if `A c` is an open KKM
cover of `StdSimplex ℝ (Fin (k + 1))` for every color class `c : Fin (k + 1)`, then there exists
`π : Equiv.Perm (Fin (k + 1))` such that `⋂ i : Fin (k + 1), A (π i) i` is nonempty. -/
theorem exists_perm_nonempty_iInter_of_isOpenKKMCover {k : ℕ}
    {A : Fin (k + 1) → Fin (k + 1) → Set (StdSimplex ℝ (Fin (k + 1)))}
    (hA : ∀ c, IsOpenKKMCover (A c)) :
    ∃ π : Equiv.Perm (Fin (k + 1)), (⋂ i : Fin (k + 1), A (π i) i).Nonempty :=
  exists_perm_nonempty_iInter_of_fintype_isOpenKKMCover hA

/-- **Closed KKM theorem on arbitrary finite nonempty index types**: if `C` is a closed KKM cover
of `StdSimplex ℝ ι` (`[Finite ι] [Nonempty ι]`), then `⋂ i, C i` is nonempty. -/
theorem IsClosedKKMCover.nonempty_iInter {ι : Type*} [Finite ι] [Nonempty ι]
    {C : ι → Set (StdSimplex ℝ ι)} (hC : IsClosedKKMCover C) :
    (⋂ i : ι, C i).Nonempty := by
  obtain ⟨_, hne⟩ :=
    exists_perm_nonempty_iInter_of_fintype_isClosedKKMCover (A := fun _ i ↦ C i) fun _ ↦ hC
  exact hne

/-- **Closed KKM theorem on `Fin (k + 1)`**: every closed KKM cover of
`StdSimplex ℝ (Fin (k + 1))` has nonempty total intersection. -/
theorem nonempty_iInter_of_isClosedKKMCover {k : ℕ}
    {C : Fin (k + 1) → Set (StdSimplex ℝ (Fin (k + 1)))} (hC : IsClosedKKMCover C) :
    (⋂ i : Fin (k + 1), C i).Nonempty :=
  hC.nonempty_iInter

/-- **Open KKM theorem on arbitrary finite nonempty index types**: if `A` is an open KKM cover of
`StdSimplex ℝ ι` (`[Finite ι] [Nonempty ι]`), then `⋂ i, A i` is nonempty. -/
theorem IsOpenKKMCover.nonempty_iInter {ι : Type*} [Finite ι] [Nonempty ι]
    {A : ι → Set (StdSimplex ℝ ι)} (hA : IsOpenKKMCover A) :
    (⋂ i : ι, A i).Nonempty := by
  obtain ⟨C, hC_kkm, hCA, -⟩ := hA.exists_isClosedKKMCover_subset
  exact hC_kkm.nonempty_iInter.mono (Set.iInter_mono hCA)

/-- **Open KKM theorem on `Fin (k + 1)`**: every open KKM cover of `StdSimplex ℝ (Fin (k + 1))`
has nonempty total intersection. -/
theorem nonempty_iInter_of_isOpenKKMCover {k : ℕ}
    {A : Fin (k + 1) → Set (StdSimplex ℝ (Fin (k + 1)))} (hA : IsOpenKKMCover A) :
    (⋂ i : Fin (k + 1), A i).Nonempty :=
  hA.nonempty_iInter

end OpenAndColorfulKKM

section Witnesses

/-- Canonical positive-weight open cover `U i = {x ∈ StdSimplex ℝ ι | 0 < x.weights i}`. -/
def openPosWeightCover (ι : Type*) (i : ι) : Set (StdSimplex ℝ ι) :=
  {x | 0 < x.weights i}

theorem openPosWeightCover_def (ι : Type*) (i : ι) :
    openPosWeightCover ι i = {x | 0 < x.weights i} := by rfl

@[simp, grind =]
theorem mem_openPosWeightCover_iff {ι : Type*} {i : ι} {x : StdSimplex ℝ ι} :
    x ∈ openPosWeightCover ι i ↔ 0 < x.weights i := Iff.rfl

/-- For every index type `ι`, `openPosWeightCover ι` is an open KKM cover of `StdSimplex ℝ ι`. -/
theorem isOpenKKMCover_openPosWeightCover (ι : Type*) :
    IsOpenKKMCover (openPosWeightCover ι) := by
  refine isOpenKKMCover_iff_exists_pos.mpr
    ⟨fun i ↦ isOpen_lt continuous_const (continuous_weights_apply ℝ i), fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := x.support_weights_nonempty
  have hpos : 0 < x.weights i := (x.weights_nonneg i).lt_of_ne' (Finsupp.mem_support_iff.mp hi)
  exact ⟨i, hpos, hpos⟩

/-- On any finite nonempty index type `ι`, `barycenter` lies in `⋂ i, openPosWeightCover ι i`. -/
theorem barycenter_mem_iInter_openPosWeightCover (ι : Type*) [Fintype ι] [Nonempty ι] :
    (barycenter : StdSimplex ℝ ι) ∈ ⋂ i : ι, openPosWeightCover ι i := by
  refine Set.mem_iInter.mpr fun i ↦ ?_
  rw [mem_openPosWeightCover_iff, weights_barycenter_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- Canonical closed barycentric threshold cover
`B i = {x ∈ StdSimplex ℝ ι | (Fintype.card ι : ℝ)⁻¹ ≤ x.weights i}`. -/
noncomputable def closedBarycentricCover (ι : Type*) [Fintype ι] (i : ι) : Set (StdSimplex ℝ ι) :=
  {x | (Fintype.card ι : ℝ)⁻¹ ≤ x.weights i}

theorem closedBarycentricCover_def (ι : Type*) [Fintype ι] (i : ι) :
    closedBarycentricCover ι i = {x | (Fintype.card ι : ℝ)⁻¹ ≤ x.weights i} := by rfl

@[simp, grind =]
theorem mem_closedBarycentricCover_iff {ι : Type*} [Fintype ι] {i : ι} {x : StdSimplex ℝ ι} :
    x ∈ closedBarycentricCover ι i ↔ (Fintype.card ι : ℝ)⁻¹ ≤ x.weights i := Iff.rfl

/-- On any finite nonempty index type `ι`, `closedBarycentricCover ι` is a closed KKM cover. -/
theorem isClosedKKMCover_closedBarycentricCover (ι : Type*) [Fintype ι] [Nonempty ι] :
    IsClosedKKMCover (closedBarycentricCover ι) := by
  have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_pos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr hc_pos
  refine isClosedKKMCover_iff_exists_pos.mpr
    ⟨fun i ↦ isClosed_le continuous_const (continuous_weights_apply ℝ i), fun x ↦ ?_⟩
  by_contra hall; push Not at hall
  have hlt : ∀ i : ι, x.weights i < (Fintype.card ι : ℝ)⁻¹ := fun i ↦
    lt_of_not_ge fun hge ↦ hall i (hinv_pos.trans_le hge) hge
  have hsum_lt : ∑ i : ι, x.weights i < ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
  simp only [total_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hc_pos.ne'] at hsum_lt
  exact lt_irrefl (1 : ℝ) hsum_lt

/-- On any finite nonempty index type `ι`, `⋂ i, closedBarycentricCover ι i = {barycenter}`. -/
theorem iInter_closedBarycentricCover_eq_singleton (ι : Type*) [Fintype ι] [Nonempty ι] :
    (⋂ i : ι, closedBarycentricCover ι i) = {barycenter} := by
  have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  ext x
  simp only [Set.mem_iInter, mem_closedBarycentricCover_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h i ↦ h ▸ by rw [weights_barycenter_apply]⟩
  have hsub_nn : ∀ i ∈ Finset.univ, 0 ≤ x.weights i - (Fintype.card ι : ℝ)⁻¹ :=
    fun i _ ↦ sub_nonneg.mpr (hx i)
  have hsum_zero : ∑ i : ι, (x.weights i - (Fintype.card ι : ℝ)⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib, total_of_fintype]; simp [hc_pos.ne']
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hsub_nn).mp hsum_zero
  ext i; rw [weights_barycenter_apply]; linarith [hall_zero i (Finset.mem_univ i)]

/-- Non-KKM open family `M i = {x ∈ StdSimplex ℝ (Fin (k + 2)) | 1 / 2 < x.weights i}` whose sets
are open and contain `single i` yet fail the edge KKM condition. -/
def openStrictMajorityFamily (k : ℕ) (i : Fin (k + 2)) : Set (StdSimplex ℝ (Fin (k + 2))) :=
  {x | (1 / 2 : ℝ) < x.weights i}

theorem openStrictMajorityFamily_def (k : ℕ) (i : Fin (k + 2)) :
    openStrictMajorityFamily k i = {x | (1 / 2 : ℝ) < x.weights i} := by rfl

@[simp, grind =]
theorem mem_openStrictMajorityFamily_iff {k : ℕ} {i : Fin (k + 2)}
    {x : StdSimplex ℝ (Fin (k + 2))} :
    x ∈ openStrictMajorityFamily k i ↔ (1 / 2 : ℝ) < x.weights i := Iff.rfl

/-- Every set in `openStrictMajorityFamily k` is open in `StdSimplex ℝ (Fin (k + 2))`. -/
theorem isOpen_openStrictMajorityFamily (k : ℕ) (i : Fin (k + 2)) :
    IsOpen (openStrictMajorityFamily k i) :=
  isOpen_lt continuous_const (continuous_weights_apply ℝ i)

/-- Every set `openStrictMajorityFamily k i` contains the vertex `single i`. -/
theorem single_mem_openStrictMajorityFamily (k : ℕ) (i : Fin (k + 2)) :
    single i ∈ openStrictMajorityFamily k i := by
  rw [mem_openStrictMajorityFamily_iff, weights_single, Finsupp.single_eq_same]; norm_num

/-- `openStrictMajorityFamily k` is not an open KKM cover of `StdSimplex ℝ (Fin (k + 2))`. -/
theorem not_isOpenKKMCover_openStrictMajorityFamily (k : ℕ) :
    ¬ IsOpenKKMCover (openStrictMajorityFamily k) := by
  intro hA
  let w : StdSimplex ℝ (Fin (k + 2)) :=
    duple 0 1 (s := (1 / 2 : ℝ)) (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨i, -, hwi⟩ := (isOpenKKMCover_iff_exists_pos.mp hA).2 w
  rw [mem_openStrictMajorityFamily_iff] at hwi
  have hle : w.weights i ≤ 1 / 2 := by
    simp only [w, weights_duple, add_apply, Finsupp.single_apply]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · by_cases hi1 : i = 1
      · subst hi1; simp
      · simp [hi0, hi1]
  linarith

/-- The total intersection of `openStrictMajorityFamily k` on `Fin (k + 2)` is empty. -/
theorem iInter_openStrictMajorityFamily_eq_empty (k : ℕ) :
    (⋂ i : Fin (k + 2), openStrictMajorityFamily k i) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hx0 : (1 / 2 : ℝ) < x.weights 0 := Set.mem_iInter.mp hx 0
  have hx1 : (1 / 2 : ℝ) < x.weights 1 := Set.mem_iInter.mp hx 1
  have h01 : (0 : Fin (k + 2)) ≠ 1 := fun h ↦ by simpa using congrArg Fin.val h
  have hle : x.weights 0 + x.weights 1 ≤ 1 := by
    rw [← x.total_of_fintype, ← Finset.sum_pair h01]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ ↦ x.weights_nonneg j
  linarith

/-- Two-color family on `StdSimplex ℝ (Fin 2)` witnessing single-color sharpness of Gale's
colorful KKM theorem: color `0` is `{x | 2 / 3 < x.weights i}` and color `1` is
`{x | 1 / 3 < x.weights i}`. -/
def colorfulSharpnessFamily (c i : Fin 2) : Set (StdSimplex ℝ (Fin 2)) :=
  if c = 0 then {x | (2 / 3 : ℝ) < x.weights i} else {x | (1 / 3 : ℝ) < x.weights i}

theorem colorfulSharpnessFamily_def (c i : Fin 2) :
    colorfulSharpnessFamily c i =
      if c = 0 then {x | (2 / 3 : ℝ) < x.weights i} else {x | (1 / 3 : ℝ) < x.weights i} := by
  rfl

@[simp, grind =]
theorem colorfulSharpnessFamily_zero (i : Fin 2) :
    colorfulSharpnessFamily 0 i = {x | (2 / 3 : ℝ) < x.weights i} := by rfl

@[simp, grind =]
theorem colorfulSharpnessFamily_one (i : Fin 2) :
    colorfulSharpnessFamily 1 i = {x | (1 / 3 : ℝ) < x.weights i} := by rfl

/-- Every set `colorfulSharpnessFamily c i` is open and contains the vertex `single i`. -/
theorem isOpen_and_single_mem_colorfulSharpnessFamily (c i : Fin 2) :
    IsOpen (colorfulSharpnessFamily c i) ∧ single i ∈ colorfulSharpnessFamily c i := by
  rw [colorfulSharpnessFamily_def]
  split_ifs <;> refine ⟨isOpen_lt continuous_const (continuous_weights_apply ℝ i), ?_⟩ <;>
    simp only [Set.mem_ofPred_eq, weights_single, Finsupp.single_eq_same] <;> norm_num

/-- Color `1` of `colorfulSharpnessFamily` is an open KKM cover of `StdSimplex ℝ (Fin 2)`. -/
theorem isOpenKKMCover_colorfulSharpnessFamily_one :
    IsOpenKKMCover (colorfulSharpnessFamily 1) := by
  refine isOpenKKMCover_iff_exists_pos.mpr
    ⟨fun i ↦ (isOpen_and_single_mem_colorfulSharpnessFamily 1 i).1, fun x ↦ ?_⟩
  have hsum : x.weights 0 + x.weights 1 = 1 := x.total_fin_two
  by_cases hx0 : (1 / 3 : ℝ) < x.weights 0
  · exact ⟨0, by linarith, hx0⟩
  · have hx1 : (1 / 3 : ℝ) < x.weights 1 := by linarith
    exact ⟨1, by linarith, hx1⟩

/-- Color `0` of `colorfulSharpnessFamily` is not an open KKM cover of `StdSimplex ℝ (Fin 2)`. -/
theorem not_isOpenKKMCover_colorfulSharpnessFamily_zero :
    ¬ IsOpenKKMCover (colorfulSharpnessFamily 0) := by
  intro hA
  obtain ⟨i, -, hbi⟩ := (isOpenKKMCover_iff_exists_pos.mp hA).2 barycenter
  rw [colorfulSharpnessFamily_zero, Set.mem_ofPred_eq, weights_barycenter_apply] at hbi
  norm_num at hbi

private lemma fin_two_eq_zero_or_one (u : Fin 2) : u = 0 ∨ u = 1 := by
  rcases (by omega : (u : ℕ) = 0 ∨ (u : ℕ) = 1) with h0 | h1
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext h1)

/-- Single-color sharpness of Gale's colorful KKM theorem: dropping the KKM condition on color `0`
makes `⋂ i : Fin 2, colorfulSharpnessFamily (π i) i = ∅` for every `π : Equiv.Perm (Fin 2)`. -/
theorem iInter_colorfulSharpnessFamily_eq_empty (π : Equiv.Perm (Fin 2)) :
    (⋂ i : Fin 2, colorfulSharpnessFamily (π i) i) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hx0 := Set.mem_iInter.mp hx 0
  have hx1 := Set.mem_iInter.mp hx 1
  have hsum : x.weights 0 + x.weights 1 = 1 := x.total_fin_two
  rcases fin_two_eq_zero_or_one (π 0) with hπ0 | hπ0 <;>
    rcases fin_two_eq_zero_or_one (π 1) with hπ1 | hπ1
  · exact absurd (π.injective (hπ0.trans hπ1.symm)) (by decide)
  · rw [hπ0, colorfulSharpnessFamily_zero, Set.mem_ofPred_eq] at hx0
    rw [hπ1, colorfulSharpnessFamily_one, Set.mem_ofPred_eq] at hx1; linarith
  · rw [hπ0, colorfulSharpnessFamily_one, Set.mem_ofPred_eq] at hx0
    rw [hπ1, colorfulSharpnessFamily_zero, Set.mem_ofPred_eq] at hx1; linarith
  · exact absurd (π.injective (hπ0.trans hπ1.symm)) (by decide)

/-- There exists an open KKM cover of `StdSimplex ℝ (Fin (k + 2))`. -/
theorem exists_isOpenKKMCover (k : ℕ) :
    ∃ A : Fin (k + 2) → Set (StdSimplex ℝ (Fin (k + 2))), IsOpenKKMCover A :=
  ⟨openPosWeightCover (Fin (k + 2)), isOpenKKMCover_openPosWeightCover (Fin (k + 2))⟩

/-- Not every family of subsets of `StdSimplex ℝ (Fin (k + 2))` is an open KKM cover. -/
theorem exists_not_isOpenKKMCover (k : ℕ) :
    ∃ A : Fin (k + 2) → Set (StdSimplex ℝ (Fin (k + 2))), ¬ IsOpenKKMCover A :=
  ⟨openStrictMajorityFamily k, not_isOpenKKMCover_openStrictMajorityFamily k⟩

/-- There exists a closed KKM cover of `StdSimplex ℝ (Fin (k + 2))`. -/
theorem exists_isClosedKKMCover (k : ℕ) :
    ∃ C : Fin (k + 2) → Set (StdSimplex ℝ (Fin (k + 2))), IsClosedKKMCover C :=
  ⟨closedBarycentricCover (Fin (k + 2)), isClosedKKMCover_closedBarycentricCover (Fin (k + 2))⟩

/-- Not every family of subsets of `StdSimplex ℝ (Fin (k + 2))` is a closed KKM cover. -/
theorem exists_not_isClosedKKMCover (k : ℕ) :
    ∃ C : Fin (k + 2) → Set (StdSimplex ℝ (Fin (k + 2))), ¬ IsClosedKKMCover C :=
  ⟨fun _ ↦ ∅, fun hC ↦ by
    obtain ⟨_, -, hmem⟩ := (isClosedKKMCover_iff_exists_pos.mp hC).2 barycenter
    exact hmem⟩

end Witnesses

end Convexity.StdSimplex
