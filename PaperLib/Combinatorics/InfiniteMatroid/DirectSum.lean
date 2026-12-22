module

public import PaperLib.Combinatorics.InfiniteMatroid.CountableIntersection
public import PaperLib.Combinatorics.Matroid.Connectivity

/-!
# Direct Sums of Finite-Rank and Finite Matroids and Direct-Sum Matroid Intersection

This module develops direct sums of finite-rank matroids (`Matroid.IsDirectSumOfFiniteRank`) and
direct sums of finite matroids (`Matroid.IsDirectSumOfFinite`) on arbitrary ground sets, proves
their equivalence with indexed `Matroid.disjointSigma` decompositions, establishes finitariness,
cofinitariness, invariance under embeddings/equivalences and disjoint sums, and deduces both the
Aharoni–Ziv countable direct-sum matroid intersection theorem and the Bowler–Carmesin
arbitrary-cardinality finite-summand matroid intersection theorem.

## Main declarations

- `Matroid.disjointSigma_restrict_eq`, `Matroid.disjointSigma_isSeparator`: restriction to any
  summand ground set of `Matroid.disjointSigma` recovers that summand as a separator.
- `Matroid.IsDirectSumOfFiniteRank`, `Matroid.isDirectSumOfFiniteRank_def`,
  `Matroid.isDirectSumOfFiniteRank_iff_exists_disjointSigma`,
  `Matroid.IsDirectSumOfFiniteRank.of_rankFinite`,
  `Matroid.isDirectSumOfFiniteRank_disjointSigma`,
  `Matroid.IsDirectSumOfFiniteRank.mapEmbedding`, `Matroid.IsDirectSumOfFiniteRank.mapEquiv`,
  `Matroid.IsDirectSumOfFiniteRank.disjointSum`, `Matroid.IsDirectSumOfFiniteRank.sum`,
  `Matroid.isDirectSumOfFiniteRank_sum'`, `Matroid.IsDirectSumOfFiniteRank.finitary`,
  `Matroid.Connected.rankFinite_of_isDirectSumOfFiniteRank`: direct sums of finite-rank matroids,
  structural closure, finitariness, and collapse to finite rank under connectedness.
- `Matroid.IsDirectSumOfFinite`, `Matroid.isDirectSumOfFinite_def`,
  `Matroid.isDirectSumOfFinite_iff_exists_disjointSigma`,
  `Matroid.IsDirectSumOfFinite.isDirectSumOfFiniteRank`,
  `Matroid.IsDirectSumOfFinite.finitary`, `Matroid.IsDirectSumOfFinite.cofinitary`,
  `Matroid.isDirectSumOfFinite_freeOn`, `Matroid.isDirectSumOfFiniteRank_freeOn`: direct sums of
  finite matroids and simultaneous finitariness and cofinitariness.
- `Matroid.IsDirectSumOfFiniteRank.hasIntersectionProperty_of_countable_finitary`,
  `Matroid.disjointSigma_hasIntersectionProperty_of_countable_finitary`: the Aharoni–Ziv
  intersection theorem for countable direct sums of finite-rank matroids against finitary matroids.
- `Matroid.IsDirectSumOfFinite.hasIntersectionProperty_of_nearlyFinitary`,
  `Matroid.IsDirectSumOfFinite.hasIntersectionProperty_of_nearlyCofinitary`,
  `Matroid.disjointSigma_hasIntersectionProperty_of_finite_nearlyFinitary`: the Bowler–Carmesin
  intersection theorem for direct sums of finite matroids against nearly (co)finitary matroids on
  arbitrary ground sets, together with non-vacuity and strict separation witnesses.

## References

* Attila Joó, *Proof of Nash-Williams' Intersection Conjecture for countable matroids*,
  arXiv:1912.13253 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function
open scoped Function

namespace Matroid

universe u v

/-! ### 1. Summand Restrictions and Separators of `Matroid.disjointSigma` -/

section DisjointSigma

variable {α : Type u} {β : Type v}

/-- Restricting `Matroid.disjointSigma F hdj` to the ground set `(F i).E` of the `i`-th summand
recovers `F i`. -/
@[simp]
theorem disjointSigma_restrict_eq {ι : Type*} (F : ι → Matroid α)
    (hdj : Pairwise (Disjoint on fun i ↦ (F i).E)) (i : ι) :
    (Matroid.disjointSigma F hdj) ↾ (F i).E = F i := by
  refine ext_indep rfl fun I (hIE : I ⊆ (F i).E) ↦ ?_
  rw [restrict_indep_iff, disjointSigma_indep_iff, and_iff_left hIE,
    and_iff_left (hIE.trans (subset_iUnion (fun j ↦ (F j).E) i))]
  refine ⟨fun h ↦ by simpa [inter_eq_self_of_subset_left hIE] using h i, fun h j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · rwa [inter_eq_self_of_subset_left hIE]
  · rw [((hdj hji.symm).mono_left hIE).inter_eq]
    exact (F j).empty_indep

/-- In `Matroid.disjointSigma F hdj`, every summand ground set `(F i).E` is a separator. -/
theorem disjointSigma_isSeparator {ι : Type*} (F : ι → Matroid α)
    (hdj : Pairwise (Disjoint on fun i ↦ (F i).E)) (i : ι) :
    (Matroid.disjointSigma F hdj).IsSeparator (F i).E := by
  rw [isSeparator_def]
  refine ⟨disjointSigma_ground_eq.symm ▸ subset_iUnion (fun j ↦ (F j).E) i, fun I hIE ↦ ?_⟩
  refine ⟨fun hI ↦ ⟨hI.subset inter_subset_left, hI.subset sdiff_subset⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [disjointSigma_ground_eq] at hIE
  rw [disjointSigma_indep_iff, and_iff_left hIE]
  obtain ⟨h1i, -⟩ := disjointSigma_indep_iff.mp h1
  obtain ⟨h2j, -⟩ := disjointSigma_indep_iff.mp h2
  intro j
  rcases eq_or_ne j i with rfl | hji
  · simpa only [inter_assoc, inter_self] using h1i j
  · have hsdiff : (I \ (F i).E) ∩ (F j).E = I ∩ (F j).E := by
      ext x
      simp only [mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨⟨hxI, _⟩, hxFj⟩ ↦ ⟨hxI, hxFj⟩,
        fun ⟨hxI, hxFj⟩ ↦ ⟨⟨hxI, (hdj hji).notMem_of_mem_left hxFj⟩, hxFj⟩⟩
    simpa only [hsdiff] using h2j j

private lemma comap_mapEmbedding_eq (M : Matroid α) (f : α ↪ β) :
    (M.mapEmbedding f).comap f = M := by
  refine ext_indep (by simp [preimage_image_eq _ f.injective]) fun I _ ↦ ?_
  rw [comap_indep_iff, mapEmbedding_indep_iff, preimage_image_eq _ f.injective,
    and_iff_left (image_subset_range _ _), and_iff_left f.injective.injOn]

private lemma sum_eq_disjointSum_mapEmbedding (M : Matroid α) (P : Matroid β) :
    M.sum P = (M.mapEmbedding Embedding.inl).disjointSum (P.mapEmbedding Embedding.inr)
      (by simp) := by
  refine ext_indep (by simp) fun I hIE ↦ ?_
  rw [sum_ground] at hIE
  rw [sum_indep_iff, disjointSum_indep_iff, mapEmbedding_indep_iff, mapEmbedding_indep_iff,
    mapEmbedding_ground_eq, mapEmbedding_ground_eq]
  have hcoe1 : (Embedding.inl : α → α ⊕ β) = Sum.inl := rfl
  have hcoe2 : (Embedding.inr : β → α ⊕ β) = Sum.inr := rfl
  rw [hcoe1, hcoe2, and_iff_left hIE,
    and_iff_left (inter_subset_right.trans (image_subset_range Sum.inl M.E)),
    and_iff_left (inter_subset_right.trans (image_subset_range Sum.inr P.E))]
  have hp1 : Sum.inl ⁻¹' (I ∩ Sum.inl '' M.E) = Sum.inl ⁻¹' I := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_image, Sum.inl.injEq, exists_eq_right]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by
      rcases hIE hx with ⟨y, hy, hyx⟩ | ⟨_, _, hyx⟩
      · exact Sum.inl.inj hyx ▸ hy
      · cases hyx⟩⟩
  have hp2 : Sum.inr ⁻¹' (I ∩ Sum.inr '' P.E) = Sum.inr ⁻¹' I := by
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_image, Sum.inr.injEq, exists_eq_right]
    exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, by
      rcases hIE hy with ⟨_, _, hxy⟩ | ⟨x, hx, hxy⟩
      · cases hxy
      · exact Sum.inr.inj hxy ▸ hx⟩⟩
  rw [hp1, hp2]

end DisjointSigma

/-! ### 2. Direct Sums of Finite-Rank Matroids -/

section DirectSumOfFiniteRank

variable {α : Type u} {β : Type v} {M : Matroid α}

/-- A matroid `M` is a *direct sum of finite-rank matroids* if its ground set `M.E` partitions into
pairwise disjoint separators on each of which `M ↾ S` has finite rank, and a subset `I` is
independent in `M` if and only if `I ⊆ M.E` and `I ∩ S` is independent in `M ↾ S` for every
summand `S`. -/
def IsDirectSumOfFiniteRank (M : Matroid α) : Prop :=
  ∃ 𝒮 : Set (Set α), 𝒮.PairwiseDisjoint id ∧ ⋃₀ 𝒮 = M.E ∧
    (∀ S ∈ 𝒮, M.IsSeparator S ∧ (M ↾ S).RankFinite) ∧
    ∀ I, M.Indep I ↔ I ⊆ M.E ∧ ∀ S ∈ 𝒮, (M ↾ S).Indep (I ∩ S)

/-- Definitional characterization of `Matroid.IsDirectSumOfFiniteRank`. -/
theorem isDirectSumOfFiniteRank_def (M : Matroid α) :
    M.IsDirectSumOfFiniteRank ↔
      ∃ 𝒮 : Set (Set α), 𝒮.PairwiseDisjoint id ∧ ⋃₀ 𝒮 = M.E ∧
        (∀ S ∈ 𝒮, M.IsSeparator S ∧ (M ↾ S).RankFinite) ∧
        ∀ I, M.Indep I ↔ I ⊆ M.E ∧ ∀ S ∈ 𝒮, (M ↾ S).Indep (I ∩ S) :=
  Iff.rfl

/-- Any `Matroid.disjointSigma` of an indexed family of finite-rank matroids with pairwise disjoint
ground sets satisfies `Matroid.IsDirectSumOfFiniteRank`. -/
theorem isDirectSumOfFiniteRank_disjointSigma {ι : Type*} (F : ι → Matroid α)
    [∀ i, (F i).RankFinite] (hdj : Pairwise (Disjoint on fun i ↦ (F i).E)) :
    (Matroid.disjointSigma F hdj).IsDirectSumOfFiniteRank := by
  refine ⟨range fun i ↦ (F i).E, ?_, by simp, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdj fun hij ↦ hne (hij ▸ rfl)
  · rintro _ ⟨i, rfl⟩
    rw [disjointSigma_restrict_eq]
    exact ⟨disjointSigma_isSeparator F hdj i, inferInstance⟩
  · intro I
    rw [disjointSigma_indep_iff, disjointSigma_ground_eq, forall_mem_range]
    simp_rw [disjointSigma_restrict_eq]
    exact and_comm

/-- `M : Matroid α` (`α : Type u`) is a direct sum of finite-rank matroids if and only if it equals
`Matroid.disjointSigma F hdj` for a family `F : ι → Matroid α` (`ι : Type u`) of finite-rank
matroids with pairwise disjoint ground sets. -/
theorem isDirectSumOfFiniteRank_iff_exists_disjointSigma :
    M.IsDirectSumOfFiniteRank ↔
      ∃ (ι : Type u) (F : ι → Matroid α) (hdj : Pairwise (Disjoint on fun i ↦ (F i).E)),
        (∀ i, (F i).RankFinite) ∧ M = Matroid.disjointSigma F hdj := by
  refine ⟨fun ⟨𝒮, hpd, hU, hsep, hind⟩ ↦ ?_, ?_⟩
  · let F : ↥𝒮 → Matroid α := fun S ↦ M ↾ S.val
    have hdj : Pairwise (Disjoint on fun S : ↥𝒮 ↦ (F S).E) := by
      intro S T hST
      rw [Function.onFun]
      simpa only [F, restrict_ground_eq, Function.onFun, id_eq] using
        hpd S.property T.property (Subtype.coe_ne_coe.mpr hST)
    have hU' : ⋃ S : ↥𝒮, (F S).E = M.E := by
      simpa only [F, restrict_ground_eq, ← sUnion_eq_iUnion] using hU
    have hE : M.E = (Matroid.disjointSigma F hdj).E := by rw [disjointSigma_ground_eq, hU']
    refine ⟨↥𝒮, F, hdj, fun S ↦ (hsep S.val S.property).2, ext_indep hE fun I hIE ↦ ?_⟩
    rw [hind I, disjointSigma_indep_iff, hU', and_iff_right hIE, and_iff_left hIE]
    simp only [F, restrict_ground_eq, Subtype.forall]
  · rintro ⟨ι, F, hdj, hrf, rfl⟩
    exact isDirectSumOfFiniteRank_disjointSigma F hdj

/-- Every finite-rank matroid is a direct sum of finite-rank matroids. -/
theorem IsDirectSumOfFiniteRank.of_rankFinite [M.RankFinite] : M.IsDirectSumOfFiniteRank := by
  refine ⟨{M.E}, pairwiseDisjoint_singleton M.E id, sUnion_singleton M.E, ?_, ?_⟩
  · rintro _ rfl
    rw [restrict_ground_eq_self]
    exact ⟨M.ground_isSeparator, inferInstance⟩
  · intro I
    simp only [mem_singleton_iff, forall_eq, restrict_ground_eq_self]
    exact ⟨fun hI ↦ ⟨hI.subset_ground, by rwa [inter_eq_self_of_subset_left hI.subset_ground]⟩,
      fun ⟨hIE, hI⟩ ↦ by rwa [inter_eq_self_of_subset_left hIE] at hI⟩

/-- Pushing forward along an embedding preserves `Matroid.IsDirectSumOfFiniteRank`. -/
theorem IsDirectSumOfFiniteRank.mapEmbedding (hM : M.IsDirectSumOfFiniteRank) (f : α ↪ β) :
    (M.mapEmbedding f).IsDirectSumOfFiniteRank := by
  obtain ⟨ι, F, hdj, hrf, rfl⟩ := isDirectSumOfFiniteRank_iff_exists_disjointSigma.mp hM
  let G : ι → Matroid β := fun i ↦ (F i).mapEmbedding f
  have hdjG : Pairwise (Disjoint on fun i ↦ (G i).E) := by
    intro i j hij
    rw [Function.onFun]
    simpa only [G, mapEmbedding_ground_eq] using Set.disjoint_image_of_injective f.injective
      (hdj hij)
  have hE : ((Matroid.disjointSigma F hdj).mapEmbedding f).E =
      (Matroid.disjointSigma G hdjG).E := by
    simp [G, image_iUnion]
  have hEq : (Matroid.disjointSigma F hdj).mapEmbedding f = Matroid.disjointSigma G hdjG := by
    refine ext_indep hE fun J hJE ↦ ?_
    rw [hE, disjointSigma_ground_eq] at hJE
    have hJrange : J ⊆ range f :=
      hJE.trans (iUnion_subset fun i ↦ by simp [G])
    have hpreE : f ⁻¹' J ⊆ ⋃ i, (F i).E := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hJE hx)
      obtain ⟨y, hyE, hyx⟩ : ∃ y ∈ (F i).E, f y = f x := by simpa [G] using hi
      exact mem_iUnion.mpr ⟨i, f.injective hyx ▸ hyE⟩
    rw [mapEmbedding_indep_iff, disjointSigma_indep_iff, disjointSigma_indep_iff,
      and_iff_left hJrange, and_iff_left hpreE, and_iff_left hJE]
    refine forall_congr' fun i ↦ ?_
    simp only [G, mapEmbedding_indep_iff, mapEmbedding_ground_eq, preimage_inter,
      preimage_image_eq _ f.injective, and_iff_left (inter_subset_left.trans hJrange)]
  rw [hEq]
  exact isDirectSumOfFiniteRank_disjointSigma G hdjG

/-- Embedding invariance of `Matroid.IsDirectSumOfFiniteRank`: `(M.mapEmbedding f)` is a direct sum
of finite-rank matroids if and only if `M` is. -/
@[simp, grind =]
theorem mapEmbedding_isDirectSumOfFiniteRank_iff (f : α ↪ β) :
    (M.mapEmbedding f).IsDirectSumOfFiniteRank ↔ M.IsDirectSumOfFiniteRank := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEmbedding f⟩
  obtain ⟨ι, G, hdj, hrf, hEq⟩ := isDirectSumOfFiniteRank_iff_exists_disjointSigma.mp h
  let F : ι → Matroid α := fun i ↦ (G i).comap f
  have hdjF : Pairwise (Disjoint on fun i ↦ (F i).E) := by
    intro i j hij
    rw [Function.onFun]
    simpa only [F, comap_ground_eq] using (hdj hij).preimage f
  have hcomap := congr_arg (fun K ↦ K.comap f) hEq
  rw [comap_mapEmbedding_eq] at hcomap
  have hEqF : (Matroid.disjointSigma G hdj).comap f = Matroid.disjointSigma F hdjF := by
    have hEF : ((Matroid.disjointSigma G hdj).comap f).E = (Matroid.disjointSigma F hdjF).E := by
      simp [F, preimage_iUnion]
    refine ext_indep hEF fun I hIE ↦ ?_
    rw [hEF, disjointSigma_ground_eq] at hIE
    have himgE : f '' I ⊆ ⋃ i, (G i).E := by
      rintro _ ⟨x, hxI, rfl⟩
      simpa [F] using hIE hxI
    rw [comap_indep_iff, disjointSigma_indep_iff, disjointSigma_indep_iff,
      and_iff_left f.injective.injOn, and_iff_left himgE, and_iff_left hIE]
    refine forall_congr' fun i ↦ ?_
    simp only [F, comap_indep_iff, comap_ground_eq, image_inter_preimage,
      and_iff_left (f.injective.injOn.mono inter_subset_left)]
  rw [hcomap, hEqF]
  exact isDirectSumOfFiniteRank_disjointSigma F hdjF

/-- Pushing forward along an equivalence preserves `Matroid.IsDirectSumOfFiniteRank`. -/
theorem IsDirectSumOfFiniteRank.mapEquiv (hM : M.IsDirectSumOfFiniteRank) (e : α ≃ β) :
    (M.mapEquiv e).IsDirectSumOfFiniteRank :=
  hM.mapEmbedding e.toEmbedding

/-- Equivalence invariance of `Matroid.IsDirectSumOfFiniteRank`. -/
@[simp, grind =]
theorem mapEquiv_isDirectSumOfFiniteRank_iff (e : α ≃ β) :
    (M.mapEquiv e).IsDirectSumOfFiniteRank ↔ M.IsDirectSumOfFiniteRank :=
  mapEmbedding_isDirectSumOfFiniteRank_iff e.toEmbedding

end DirectSumOfFiniteRank

section DirectSumOfFiniteRankClosure

variable {α : Type u} {β : Type v} {M N : Matroid α} {P : Matroid β}

/-- The disjoint sum of two direct sums of finite-rank matroids is a direct sum of finite-rank
matroids. -/
theorem IsDirectSumOfFiniteRank.disjointSum (hM : M.IsDirectSumOfFiniteRank)
    (hN : N.IsDirectSumOfFiniteRank) (hdj : Disjoint M.E N.E) :
    (M.disjointSum N hdj).IsDirectSumOfFiniteRank := by
  obtain ⟨ι₁, F₁, hdj₁, hrf₁, rfl⟩ := isDirectSumOfFiniteRank_iff_exists_disjointSigma.mp hM
  obtain ⟨ι₂, F₂, hdj₂, hrf₂, rfl⟩ := isDirectSumOfFiniteRank_iff_exists_disjointSigma.mp hN
  have hdjU : Disjoint (⋃ i, (F₁ i).E) (⋃ j, (F₂ j).E) := by simpa using hdj
  let F : ι₁ ⊕ ι₂ → Matroid α := Sum.elim F₁ F₂
  have hdjF : Pairwise (Disjoint on fun k ↦ (F k).E) := by
    rintro (i₁ | j₁) (i₂ | j₂) hne <;> rw [Function.onFun]
    · exact hdj₁ fun h ↦ hne (h ▸ rfl)
    · exact hdjU.mono (subset_iUnion (fun i ↦ (F₁ i).E) i₁)
        (subset_iUnion (fun j ↦ (F₂ j).E) j₂)
    · exact hdjU.symm.mono (subset_iUnion (fun j ↦ (F₂ j).E) j₁)
        (subset_iUnion (fun i ↦ (F₁ i).E) i₂)
    · exact hdj₂ fun h ↦ hne (h ▸ rfl)
  have hrf : ∀ k : ι₁ ⊕ ι₂, (F k).RankFinite := by
    rintro (i | j)
    · exact hrf₁ i
    · exact hrf₂ j
  have hE : ((Matroid.disjointSigma F₁ hdj₁).disjointSum (Matroid.disjointSigma F₂ hdj₂) hdj).E =
      (Matroid.disjointSigma F hdjF).E := by
    ext x
    simp [F, Sum.exists]
  have hEq : (Matroid.disjointSigma F₁ hdj₁).disjointSum (Matroid.disjointSigma F₂ hdj₂) hdj =
      Matroid.disjointSigma F hdjF := by
    refine ext_indep hE fun I hIE ↦ ?_
    have hIE_union : I ⊆ (Matroid.disjointSigma F₁ hdj₁).E ∪ (Matroid.disjointSigma F₂ hdj₂).E := by
      rwa [disjointSum_ground_eq] at hIE
    have hIE_iUnion : I ⊆ ⋃ k, (F k).E := by rwa [hE, disjointSigma_ground_eq] at hIE
    rw [disjointSum_indep_iff, and_iff_left hIE_union, disjointSigma_indep_iff,
      disjointSigma_indep_iff, disjointSigma_indep_iff, and_iff_left hIE_iUnion, Sum.forall]
    simp only [disjointSigma_ground_eq, F, Sum.elim_inl, Sum.elim_inr, inter_subset_right, and_true]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · simpa only [inter_assoc, inter_eq_self_of_subset_right
        (subset_iUnion (fun i' ↦ (F₁ i').E) i)] using h1 i
    · simpa only [inter_assoc, inter_eq_self_of_subset_right
        (subset_iUnion (fun j' ↦ (F₂ j').E) j)] using h2 j
    · simpa only [inter_assoc, inter_eq_self_of_subset_right
        (subset_iUnion (fun i' ↦ (F₁ i').E) i)] using h1 i
    · simpa only [inter_assoc, inter_eq_self_of_subset_right
        (subset_iUnion (fun j' ↦ (F₂ j').E) j)] using h2 j
  rw [hEq]
  exact isDirectSumOfFiniteRank_disjointSigma F hdjF

/-- The sum `M.sum P` on `α ⊕ β` of two direct sums of finite-rank matroids is a direct sum of
finite-rank matroids. -/
theorem IsDirectSumOfFiniteRank.sum (hM : M.IsDirectSumOfFiniteRank)
    (hP : P.IsDirectSumOfFiniteRank) : (M.sum P).IsDirectSumOfFiniteRank := by
  rw [sum_eq_disjointSum_mapEmbedding]
  exact (hM.mapEmbedding Embedding.inl).disjointSum (hP.mapEmbedding Embedding.inr) _

/-- For any indexed family `F : ι → Matroid α` of finite-rank matroids, `Matroid.sum' F` on `ι × α`
is a direct sum of finite-rank matroids. -/
theorem isDirectSumOfFiniteRank_sum' {ι : Type*} (F : ι → Matroid α) [∀ i, (F i).RankFinite] :
    (Matroid.sum' F).IsDirectSumOfFiniteRank := by
  let G : ι → Matroid (ι × α) :=
    fun i ↦ (F i).mapEmbedding ⟨Prod.mk i, Prod.mk_right_injective i⟩
  have hdjG : Pairwise (Disjoint on fun i ↦ (G i).E) := by
    intro i j hij
    rw [Function.onFun]
    simp only [G, mapEmbedding_ground_eq, Embedding.coeFn_mk]
    refine disjoint_left.mpr ?_
    rintro _ ⟨_, -, rfl⟩ ⟨_, -, hxy⟩
    exact hij (congr_arg Prod.fst hxy).symm
  have hE : (Matroid.sum' F).E = (Matroid.disjointSigma G hdjG).E := by simp [G]
  have hEq : Matroid.sum' F = Matroid.disjointSigma G hdjG := by
    refine ext_indep hE fun I hIE ↦ ?_
    have hIE' : I ⊆ ⋃ i, (G i).E := by rwa [hE, disjointSigma_ground_eq] at hIE
    rw [sum'_ground_eq] at hIE
    rw [sum'_indep_iff, disjointSigma_indep_iff, and_iff_left hIE']
    refine forall_congr' fun i ↦ ?_
    simp only [G, mapEmbedding_indep_iff, mapEmbedding_ground_eq, Embedding.coeFn_mk]
    have hr : I ∩ Prod.mk i '' (F i).E ⊆ range (Prod.mk i) :=
      inter_subset_right.trans (image_subset_range _ _)
    rw [and_iff_left hr]
    have hp : Prod.mk i ⁻¹' (I ∩ Prod.mk i '' (F i).E) = Prod.mk i ⁻¹' I := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_image]
      refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
      obtain ⟨j, y, hy, hxy⟩ := mem_iUnion.mp (hIE hx)
      obtain rfl : j = i := congr_arg Prod.fst hxy
      exact ⟨y, hy, hxy⟩
    rw [hp]
  rw [hEq]
  exact isDirectSumOfFiniteRank_disjointSigma G hdjG

/-- Every direct sum of finite-rank matroids is finitary. -/
theorem IsDirectSumOfFiniteRank.finitary (h : M.IsDirectSumOfFiniteRank) : M.Finitary := by
  obtain ⟨𝒮, -, -, hsep, hind⟩ := h
  refine ⟨fun I hIfin ↦ (hind I).mpr ⟨fun x hxI ↦ ?_, fun S hS ↦ ?_⟩⟩
  · exact (hIfin {x} (singleton_subset_iff.mpr hxI) (finite_singleton x)).subset_ground
      (mem_singleton x)
  · have hrf : (M ↾ S).RankFinite := (hsep S hS).2
    refine indep_of_forall_finite_subset_indep _ fun J hJI hJfin ↦ ?_
    exact restrict_indep_iff.mpr
      ⟨hIfin J (hJI.trans inter_subset_left) hJfin, hJI.trans inter_subset_right⟩

/-- Any connected matroid that is a direct sum of finite-rank matroids has finite rank. -/
theorem Connected.rankFinite_of_isDirectSumOfFiniteRank [M.Connected]
    (hM : M.IsDirectSumOfFiniteRank) : M.RankFinite := by
  by_cases hne : M.E.Nonempty
  · obtain ⟨e, heE⟩ := hne
    obtain ⟨𝒮, -, hU, hsep, -⟩ := hM
    obtain ⟨S, hS, heS⟩ := mem_sUnion.mp (hU ▸ heE)
    rcases (hsep S hS).1.eq_empty_or_eq_ground with rfl | rfl
    · exact False.elim (notMem_empty e heS)
    · have hrf : (M ↾ M.E).RankFinite := (hsep M.E hS).2
      rwa [restrict_ground_eq_self] at hrf
  · rw [ground_eq_empty_iff.mp (not_nonempty_iff_eq_empty.mp hne)]
    infer_instance

end DirectSumOfFiniteRankClosure

/-! ### 3. Direct Sums of Finite Matroids -/

section DirectSumOfFinite

variable {α : Type u} {M : Matroid α}

/-- A matroid `M` is a *direct sum of finite matroids* if its ground set `M.E` partitions into
pairwise disjoint finite separators and a subset `I` is independent in `M` if and only if `I ⊆ M.E`
and `I ∩ S` is independent in `M ↾ S` for every summand `S`. -/
def IsDirectSumOfFinite (M : Matroid α) : Prop :=
  ∃ 𝒮 : Set (Set α), 𝒮.PairwiseDisjoint id ∧ ⋃₀ 𝒮 = M.E ∧
    (∀ S ∈ 𝒮, M.IsSeparator S ∧ S.Finite) ∧
    ∀ I, M.Indep I ↔ I ⊆ M.E ∧ ∀ S ∈ 𝒮, (M ↾ S).Indep (I ∩ S)

/-- Definitional characterization of `Matroid.IsDirectSumOfFinite`. -/
theorem isDirectSumOfFinite_def (M : Matroid α) :
    M.IsDirectSumOfFinite ↔
      ∃ 𝒮 : Set (Set α), 𝒮.PairwiseDisjoint id ∧ ⋃₀ 𝒮 = M.E ∧
        (∀ S ∈ 𝒮, M.IsSeparator S ∧ S.Finite) ∧
        ∀ I, M.Indep I ↔ I ⊆ M.E ∧ ∀ S ∈ 𝒮, (M ↾ S).Indep (I ∩ S) :=
  Iff.rfl

/-- Any `Matroid.disjointSigma` of an indexed family of finite matroids with pairwise disjoint
ground sets satisfies `Matroid.IsDirectSumOfFinite`. -/
theorem isDirectSumOfFinite_disjointSigma {ι : Type*} (F : ι → Matroid α)
    [∀ i, (F i).Finite] (hdj : Pairwise (Disjoint on fun i ↦ (F i).E)) :
    (Matroid.disjointSigma F hdj).IsDirectSumOfFinite := by
  refine ⟨range fun i ↦ (F i).E, ?_, by simp, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdj fun hij ↦ hne (hij ▸ rfl)
  · rintro _ ⟨i, rfl⟩
    exact ⟨disjointSigma_isSeparator F hdj i, (F i).ground_finite⟩
  · intro I
    rw [disjointSigma_indep_iff, disjointSigma_ground_eq, forall_mem_range]
    simp_rw [disjointSigma_restrict_eq]
    exact and_comm

/-- `M : Matroid α` (`α : Type u`) is a direct sum of finite matroids if and only if it equals
`Matroid.disjointSigma F hdj` for a family `F : ι → Matroid α` (`ι : Type u`) of finite matroids
with pairwise disjoint ground sets. -/
theorem isDirectSumOfFinite_iff_exists_disjointSigma :
    M.IsDirectSumOfFinite ↔
      ∃ (ι : Type u) (F : ι → Matroid α) (hdj : Pairwise (Disjoint on fun i ↦ (F i).E)),
        (∀ i, (F i).Finite) ∧ M = Matroid.disjointSigma F hdj := by
  refine ⟨fun ⟨𝒮, hpd, hU, hsep, hind⟩ ↦ ?_, ?_⟩
  · let F : ↥𝒮 → Matroid α := fun S ↦ M ↾ S.val
    have hdj : Pairwise (Disjoint on fun S : ↥𝒮 ↦ (F S).E) := by
      intro S T hST
      rw [Function.onFun]
      simpa only [F, restrict_ground_eq, Function.onFun, id_eq] using
        hpd S.property T.property (Subtype.coe_ne_coe.mpr hST)
    have hU' : ⋃ S : ↥𝒮, (F S).E = M.E := by
      simpa only [F, restrict_ground_eq, ← sUnion_eq_iUnion] using hU
    have hE : M.E = (Matroid.disjointSigma F hdj).E := by rw [disjointSigma_ground_eq, hU']
    refine ⟨↥𝒮, F, hdj, fun S ↦ ⟨by simpa [F] using (hsep S.val S.property).2⟩,
      ext_indep hE fun I hIE ↦ ?_⟩
    rw [hind I, disjointSigma_indep_iff, hU', and_iff_right hIE, and_iff_left hIE]
    simp only [F, restrict_ground_eq, Subtype.forall]
  · rintro ⟨ι, F, hdj, hfin, rfl⟩
    exact isDirectSumOfFinite_disjointSigma F hdj

/-- Every finite matroid is a direct sum of finite matroids. -/
theorem IsDirectSumOfFinite.of_finite [M.Finite] : M.IsDirectSumOfFinite := by
  refine ⟨{M.E}, pairwiseDisjoint_singleton M.E id, sUnion_singleton M.E, ?_, ?_⟩
  · rintro _ rfl
    exact ⟨M.ground_isSeparator, M.ground_finite⟩
  · intro I
    simp only [mem_singleton_iff, forall_eq, restrict_ground_eq_self]
    exact ⟨fun hI ↦ ⟨hI.subset_ground, by rwa [inter_eq_self_of_subset_left hI.subset_ground]⟩,
      fun ⟨hIE, hI⟩ ↦ by rwa [inter_eq_self_of_subset_left hIE] at hI⟩

/-- Every direct sum of finite matroids is a direct sum of finite-rank matroids. -/
theorem IsDirectSumOfFinite.isDirectSumOfFiniteRank (h : M.IsDirectSumOfFinite) :
    M.IsDirectSumOfFiniteRank := by
  obtain ⟨𝒮, hpd, hU, hsep, hind⟩ := h
  refine ⟨𝒮, hpd, hU, fun S hS ↦ ⟨(hsep S hS).1, ?_⟩, hind⟩
  have hfin : (M ↾ S).Finite := ⟨by simpa using (hsep S hS).2⟩
  infer_instance

/-- Every direct sum of finite matroids is finitary. -/
theorem IsDirectSumOfFinite.finitary (h : M.IsDirectSumOfFinite) : M.Finitary :=
  h.isDirectSumOfFiniteRank.finitary

/-- Every direct sum of finite matroids is cofinitary: each cocircuit is a circuit of `M✶`, hence
contained in a single finite separator summand of `M`. -/
theorem IsDirectSumOfFinite.cofinitary (h : M.IsDirectSumOfFinite) : M.Cofinitary := by
  obtain ⟨𝒮, -, hU, hsep, -⟩ := h
  refine cofinitary_iff_forall_isCocircuit_finite.mpr fun K hK ↦ ?_
  obtain ⟨e, heK⟩ := hK.nonempty
  have heE : e ∈ M.E := by simpa using hK.subset_ground heK
  obtain ⟨S, hS, heS⟩ := mem_sUnion.mp (hU ▸ heE)
  rcases (hsep S hS).1.dual.subset_or_disjoint_of_isCircuit hK with hKS | hdj
  · exact (hsep S hS).2.subset hKS
  · exact False.elim (hdj.notMem_of_mem_left heK heS)

/-- Every free matroid `freeOn E` is a direct sum of single-element finite matroids. -/
theorem isDirectSumOfFinite_freeOn (E : Set α) : (freeOn E).IsDirectSumOfFinite := by
  let F : ↥E → Matroid α := fun x ↦ freeOn {x.val}
  have hdj : Pairwise (Disjoint on fun x : ↥E ↦ (F x).E) := by
    intro x y hxy
    rw [Function.onFun]
    simpa only [F, freeOn_ground] using disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy)
  have hfin : ∀ x : ↥E, (F x).Finite := fun x ↦ ⟨by simp [F]⟩
  have hU' : ⋃ x : ↥E, (F x).E = E := by
    ext x
    simp [F]
  have hE : (freeOn E).E = (Matroid.disjointSigma F hdj).E := by
    rw [freeOn_ground, disjointSigma_ground_eq, hU']
  have hEq : freeOn E = Matroid.disjointSigma F hdj := by
    refine ext_indep hE fun I hIE ↦ ?_
    rw [freeOn_ground] at hIE
    rw [freeOn_indep_iff, disjointSigma_indep_iff, hU', and_iff_left hIE]
    exact ⟨fun _ x ↦ freeOn_indep_iff.mpr inter_subset_right, fun _ ↦ hIE⟩
  rw [hEq]
  exact isDirectSumOfFinite_disjointSigma F hdj

/-- Every free matroid `freeOn E` is a direct sum of finite-rank matroids. -/
theorem isDirectSumOfFiniteRank_freeOn (E : Set α) : (freeOn E).IsDirectSumOfFiniteRank :=
  (isDirectSumOfFinite_freeOn E).isDirectSumOfFiniteRank

end DirectSumOfFinite

/-! ### 4. Direct-Sum Matroid Intersection Theorems and Separation Witnesses -/

section Intersection

variable {α : Type*} {M N : Matroid α}

/-- **Aharoni–Ziv countable direct-sum matroid intersection**: if `M` is a direct sum of
finite-rank matroids and `N` is a finitary matroid on the same countable ground set `M.E = N.E`,
then `M.HasIntersectionProperty N` holds. -/
theorem IsDirectSumOfFiniteRank.hasIntersectionProperty_of_countable_finitary
    (hM : M.IsDirectSumOfFiniteRank) [N.Finitary] (hE : M.E = N.E) (hcnt : M.E.Countable) :
    M.HasIntersectionProperty N := by
  have hMF : M.Finitary := hM.finitary
  exact HasIntersectionProperty.of_countable_finitary hE hcnt

/-- Indexed `Matroid.disjointSigma` formulation of the Aharoni–Ziv countable direct-sum matroid
intersection theorem. -/
theorem disjointSigma_hasIntersectionProperty_of_countable_finitary {ι : Type*}
    (F : ι → Matroid α) [∀ i, (F i).RankFinite] (hdj : Pairwise (Disjoint on fun i ↦ (F i).E))
    {N : Matroid α} [N.Finitary] (hE : (Matroid.disjointSigma F hdj).E = N.E)
    (hcnt : N.E.Countable) :
    (Matroid.disjointSigma F hdj).HasIntersectionProperty N :=
  (isDirectSumOfFiniteRank_disjointSigma F hdj).hasIntersectionProperty_of_countable_finitary
    hE (hE.symm ▸ hcnt)

/-- **Bowler–Carmesin uncountable finite-summand intersection**: if `M` is a direct sum of finite
matroids and `N` is a nearly finitary matroid on the same (arbitrarily large) ground set
`M.E = N.E`, then `M.HasIntersectionProperty N` holds unconditionally without countability
assumptions. -/
theorem IsDirectSumOfFinite.hasIntersectionProperty_of_nearlyFinitary
    (hM : M.IsDirectSumOfFinite) [N.NearlyFinitary] (hE : M.E = N.E) :
    M.HasIntersectionProperty N := by
  have hMC : M.Cofinitary := hM.cofinitary
  exact HasIntersectionProperty.of_nearlyCofinitary_nearlyFinitary hE

/-- Dual counterpart on arbitrary ground sets: every direct sum of finite matroids `M` has the
intersection property with every nearly cofinitary matroid `N` sharing `M.E = N.E`. -/
theorem IsDirectSumOfFinite.hasIntersectionProperty_of_nearlyCofinitary
    (hM : M.IsDirectSumOfFinite) [N.NearlyCofinitary] (hE : M.E = N.E) :
    M.HasIntersectionProperty N := by
  have hMF : M.Finitary := hM.finitary
  exact HasIntersectionProperty.of_nearlyFinitary_nearlyCofinitary hE

/-- Indexed `Matroid.disjointSigma` formulation of the Bowler–Carmesin finite-summand intersection
theorem against any nearly finitary matroid on an arbitrary ground set. -/
theorem disjointSigma_hasIntersectionProperty_of_finite_nearlyFinitary {ι : Type*}
    (F : ι → Matroid α) [∀ i, (F i).Finite] (hdj : Pairwise (Disjoint on fun i ↦ (F i).E))
    {N : Matroid α} [N.NearlyFinitary] (hE : (Matroid.disjointSigma F hdj).E = N.E) :
    (Matroid.disjointSigma F hdj).HasIntersectionProperty N :=
  (isDirectSumOfFinite_disjointSigma F hdj).hasIntersectionProperty_of_nearlyFinitary hE

/-- On any nontrivial carrier `α`, there exists a nonempty matroid satisfying
`Matroid.IsDirectSumOfFinite`. -/
theorem exists_isDirectSumOfFinite_nonempty (α : Type*) [Nontrivial α] :
    ∃ M : Matroid α, M.Nonempty ∧ M.E.Nontrivial ∧ M.IsDirectSumOfFinite := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact ⟨freeOn univ, ⟨⟨a, mem_univ a⟩⟩, ⟨a, mem_univ a, b, mem_univ b, hab⟩,
    isDirectSumOfFinite_freeOn univ⟩

/-- On any nontrivial carrier `α`, there exists a nonempty matroid satisfying
`Matroid.IsDirectSumOfFiniteRank`. -/
theorem exists_isDirectSumOfFiniteRank_nonempty (α : Type*) [Nontrivial α] :
    ∃ M : Matroid α, M.Nonempty ∧ M.E.Nontrivial ∧ M.IsDirectSumOfFiniteRank := by
  obtain ⟨M, hne, hnt, hfin⟩ := exists_isDirectSumOfFinite_nonempty α
  exact ⟨M, hne, hnt, hfin.isDirectSumOfFiniteRank⟩

/-- Strict separation between `Matroid.IsDirectSumOfFinite` and `Matroid.IsDirectSumOfFiniteRank` on
`ℕ`: `unifOn Set.univ 1` has rank `1` (hence is a direct sum of finite-rank matroids), yet is not
cofinitary and therefore not a direct sum of finite matroids. -/
theorem exists_isDirectSumOfFiniteRank_not_isDirectSumOfFinite :
    ∃ M : Matroid ℕ, M.IsDirectSumOfFiniteRank ∧ ¬ M.IsDirectSumOfFinite :=
  ⟨unifOn univ 1, IsDirectSumOfFiniteRank.of_rankFinite,
    fun h ↦ not_cofinitary_unifOn_univ_nat_one h.cofinitary⟩

end Intersection

end Matroid
