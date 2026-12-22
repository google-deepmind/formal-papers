module

public import PaperLib.Geometry.Convex.HyperplaneTransversal

import PaperLib.Topology.BorsukUlam.OctahedralTucker
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Finset.Sort

/-!
# The Goodman–Pollack–Wenger Hyperplane Transversal Theorem and Hadwiger's Theorem

This module proves the finite-dimensional hyperplane transversal criterion of Goodman, Pollack,
and Wenger and deduces Hadwiger's planar line transversal theorem for pairwise disjoint convex sets
under standard Lean axioms:

1. **Polytope reduction for consistent separation**: every finite family `𝓕` of convex subsets of
   a real vector space `E` that separates consistently with a target set `P ⊆ F` admits nonempty
   finite subsets `S A ⊆ A` whose convex hulls `convexHull ℝ (S A)` remain pairwise distinct and
   still separate consistently with `P` (`Convex.exists_finite_subset_separatesConsistently`).
2. **Goodman–Pollack–Wenger hyperplane transversal theorem**: for `1 ≤ d`, a finite family `𝓕` of
   convex sets in `EuclideanSpace ℝ (Fin d)` admits a `(d - 1)`-dimensional affine transversal if
   and only if `𝓕` separates consistently with some subset of `EuclideanSpace ℝ (Fin (d - 1))`
   (`Convex.hasTransversal_iff_exists_separatesConsistently`), proved via the polytope reduction,
   `Convex.lineProjScalar`, and `exists_zero_of_continuous_odd_sphere_finrank`.
3. **Hadwiger's planar line transversal theorem**: a finite family `𝓕` of pairwise disjoint
   nonempty convex sets in `EuclideanSpace ℝ (Fin 2)` admits a `1`-dimensional affine line
   transversal if and only if there exists a linear ordering of `𝓕` such that every strictly
   ordered triple admits an ordered line transversal (`Convex.hadwiger_line_transversal`).
4. **Concrete two-dimensional disk witnesses**: explicit three-disk families in
   `EuclideanSpace ℝ (Fin 2)` demonstrating both existence of a line transversal for collinear
   centers (`Convex.threeDisksCollinear`) and non-existence for non-collinear triangular centers
   (`Convex.threeDisksTriangle`).

## Main declarations

- `Convex.exists_finite_subset_separatesConsistently`,
  `Convex.hasTransversal_iff_exists_separatesConsistently`, `Convex.hadwiger_line_transversal`
- `Convex.threeDisksCollinear`, `Convex.threeDisksCollinear_def`,
  `Convex.mem_threeDisksCollinear`, `Convex.threeDisksCollinear_nonempty`,
  `Convex.threeDisksCollinear_convex`, `Convex.threeDisksCollinear_pairwise_disjoint`,
  `Convex.threeDisksCollinear_hasTransversal`
- `Convex.threeDisksTriangle`, `Convex.threeDisksTriangle_def`, `Convex.mem_threeDisksTriangle`,
  `Convex.threeDisksTriangle_nonempty`, `Convex.threeDisksTriangle_convex`,
  `Convex.threeDisksTriangle_pairwise_disjoint`, `Convex.threeDisksTriangle_not_hasTransversal`

## References

* Daniel McGinnis, *A complex analogue of the Goodman-Pollack-Wenger theorem*, arXiv:2303.16467
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace Convex

section PolytopeReduction

private lemma exists_finset_mem_convexHull_biUnion {E : Type*} [AddCommGroup E] [Module ℝ E]
    {𝓕 : Finset (Set E)} {𝓖 : Finset ↥𝓕} {x : E}
    (hx : x ∈ convexHull ℝ (⋃ A ∈ 𝓖, (A : Set E))) :
    ∃ T : ↥𝓕 → Finset E, (∀ A, (T A : Set E) ⊆ A.val) ∧
      x ∈ convexHull ℝ (⋃ A ∈ 𝓖, (T A : Set E)) := by
  classical
  let C : Set E := {z | ∃ T : ↥𝓕 → Finset E,
    (∀ A, (T A : Set E) ⊆ A.val) ∧ z ∈ convexHull ℝ (⋃ A ∈ 𝓖, (T A : Set E))}
  suffices hsub : convexHull ℝ (⋃ A ∈ 𝓖, (A : Set E)) ⊆ C from hsub hx
  refine convexHull_min (fun z hz ↦ ?_)
    (fun z₁ ⟨T₁, hT₁, hz₁⟩ z₂ ⟨T₂, hT₂, hz₂⟩ a b ha hb hab ↦ ?_)
  · obtain ⟨A₀, hA₀, hzA₀⟩ := mem_iUnion₂.mp hz
    refine ⟨fun A ↦ if A = A₀ then {z} else ∅, fun A ↦ ?_,
      subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨A₀, hA₀, by simp⟩)⟩
    dsimp only; split_ifs with h <;> simp [h, hzA₀]
  · refine ⟨fun A ↦ T₁ A ∪ T₂ A, fun A ↦ ?_, (convex_convexHull ℝ _)
      (convexHull_mono (biUnion_mono Subset.rfl fun A _ ↦ by
        simp only [Finset.coe_union]; exact subset_union_left) hz₁)
      (convexHull_mono (biUnion_mono Subset.rfl fun A _ ↦ by
        simp only [Finset.coe_union]; exact subset_union_right) hz₂) ha hb hab⟩
    simp only [Finset.coe_union]; exact union_subset (hT₁ A) (hT₂ A)

/-- **Polytope Reduction for Consistent Separation**: if a finite family `𝓕` of convex subsets of
`E` separates consistently with `P ⊆ F`, then one can choose nonempty finite subsets `S A ⊆ A`
such that the polytopes `convexHull ℝ (S A : Set E)` are pairwise distinct (`A ↦ convexHull ℝ`
is injective on `S`) and their family still separates consistently with `P`. -/
theorem exists_finite_subset_separatesConsistently
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {𝓕 : Finset (Set E)} {P : Set F} (h𝓕_conv : ∀ A ∈ 𝓕, Convex ℝ A)
    (hsep : SeparatesConsistently 𝓕 P) :
    ∃ S : ↥𝓕 → Finset E,
      (∀ A, (S A : Set E) ⊆ A.val ∧ (S A).Nonempty) ∧
      Function.Injective (fun A ↦ convexHull ℝ (S A : Set E)) ∧
      SeparatesConsistently (Finset.univ.image fun A ↦ convexHull ℝ (S A : Set E)) P := by
  classical
  obtain ⟨φ, hφP, hφ_inter⟩ := separatesConsistently_iff_nonempty_inter.mp hsep
  have h𝓕_ne : ∀ A : ↥𝓕, A.val.Nonempty := fun A ↦ hsep.nonempty_of_mem A.property
  let basePt : ↥𝓕 → E := fun A ↦ (h𝓕_ne A).some
  let diffFinset : ↥𝓕 → Finset E := fun A ↦
    Finset.univ.biUnion fun B : ↥𝓕 ↦ if h : (A.val \ B.val).Nonempty then {h.some} else ∅
  let allPairs : Finset (Finset ↥𝓕 × Finset ↥𝓕) :=
    (Finset.univ.powerset ×ˢ Finset.univ.powerset).filter fun p ↦
      (convexHull ℝ (φ '' (p.1 : Set ↥𝓕)) ∩ convexHull ℝ (φ '' (p.2 : Set ↥𝓕))).Nonempty
  have hpair_witness : ∀ p : Finset ↥𝓕 × Finset ↥𝓕,
      ∃ (T₁ T₂ : ↥𝓕 → Finset E),
        (∀ A, (T₁ A : Set E) ⊆ A.val) ∧ (∀ B, (T₂ B : Set E) ⊆ B.val) ∧
        (p ∈ allPairs →
          (convexHull ℝ (⋃ A ∈ p.1, (T₁ A : Set E)) ∩
            convexHull ℝ (⋃ B ∈ p.2, (T₂ B : Set E))).Nonempty) := by
    intro p
    by_cases hp : p ∈ allPairs
    · have hp_ne : (convexHull ℝ (φ '' (p.1 : Set ↥𝓕)) ∩
          convexHull ℝ (φ '' (p.2 : Set ↥𝓕))).Nonempty := (Finset.mem_filter.mp hp).2
      obtain ⟨x, hx₁, hx₂⟩ := hφ_inter p.1 p.2 hp_ne
      obtain ⟨T₁, hT₁_sub, hxT₁⟩ := exists_finset_mem_convexHull_biUnion hx₁
      obtain ⟨T₂, hT₂_sub, hxT₂⟩ := exists_finset_mem_convexHull_biUnion hx₂
      exact ⟨T₁, T₂, hT₁_sub, hT₂_sub, fun _ ↦ ⟨x, hxT₁, hxT₂⟩⟩
    · exact ⟨fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ by simp, fun _ ↦ by simp, fun h ↦ absurd h hp⟩
  choose T₁ T₂ hT₁_sub hT₂_sub hT_inter using hpair_witness
  let S : ↥𝓕 → Finset E := fun A ↦
    {basePt A} ∪ diffFinset A ∪
      (allPairs.biUnion fun p ↦ T₁ p A) ∪ (allPairs.biUnion fun p ↦ T₂ p A)
  have hS_sub : ∀ A, (S A : Set E) ⊆ A.val := by
    intro A x hx
    simp only [S, Finset.coe_union, Finset.coe_singleton, Finset.coe_biUnion,
      Finset.mem_coe, mem_union, mem_singleton_iff, mem_iUnion, exists_prop] at hx
    rcases hx with ((rfl | hxD) | ⟨p, -, hxp⟩) | ⟨p, -, hxp⟩
    · exact (h𝓕_ne A).some_mem
    · simp only [diffFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hxD
      obtain ⟨B, hB⟩ := hxD
      by_cases hAB : (A.val \ B.val).Nonempty
      · simp only [hAB, ↓reduceDIte, Finset.mem_singleton] at hB; exact hB ▸ hAB.some_mem.1
      · simp only [hAB, ↓reduceDIte, Finset.notMem_empty] at hB
    · exact hT₁_sub p A hxp
    · exact hT₂_sub p A hxp
  have hS_ne : ∀ A, (S A).Nonempty := fun A ↦
    ⟨basePt A, by simp only [S, Finset.mem_union, Finset.mem_singleton, true_or]⟩
  let K : ↥𝓕 → Set E := fun A ↦ convexHull ℝ (S A : Set E)
  have hK_sub : ∀ A, K A ⊆ A.val := fun A ↦ convexHull_min (hS_sub A) (h𝓕_conv A.val A.property)
  have hnot_diff : ∀ {A B : ↥𝓕}, K A = K B → (A.val \ B.val).Nonempty → False := by
    intro A B hAB hAB_ne
    have hmemA : hAB_ne.some ∈ S A := by
      simp only [S, Finset.mem_union, diffFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Or.inl <| Or.inl <| Or.inr ⟨B, by simp [hAB_ne]⟩
    exact hAB_ne.some_mem.2 (hK_sub B (hAB ▸ subset_convexHull ℝ _ hmemA))
  have hK_inj : Function.Injective K := by
    intro A B hAB
    by_contra hne
    have hdiff : (A.val \ B.val).Nonempty ∨ (B.val \ A.val).Nonempty := by
      by_contra hnone
      rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty,
        sdiff_eq_empty, sdiff_eq_empty] at hnone
      exact hne (Subtype.ext (Subset.antisymm hnone.1 hnone.2))
    rcases hdiff with h | h
    · exact hnot_diff hAB h
    · exact hnot_diff hAB.symm h
  refine ⟨S, fun A ↦ ⟨hS_sub A, hS_ne A⟩, hK_inj, ?_⟩
  let 𝓕' : Finset (Set E) := Finset.univ.image K
  let e : ↥𝓕 ≃ ↥𝓕' :=
    Equiv.ofBijective (fun A ↦ ⟨K A, Finset.mem_image_of_mem K (Finset.mem_univ A)⟩)
      ⟨fun _ _ h ↦ hK_inj (congrArg Subtype.val h),
        fun ⟨_, h⟩ ↦ by obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp h; exact ⟨A, rfl⟩⟩
  let φ' : ↥𝓕' → F := fun C ↦ φ (e.symm C)
  rw [separatesConsistently_iff_nonempty_inter]
  refine ⟨φ', fun C ↦ hφP (e.symm C), fun 𝓖₁ 𝓖₂ h𝓖_ne ↦ ?_⟩
  have himg : ∀ 𝓖 : Finset ↥𝓕',
      φ' '' (𝓖 : Set ↥𝓕') = φ '' ((𝓖.image e.symm : Finset ↥𝓕) : Set ↥𝓕) := by
    intro 𝓖; ext y; constructor
    · rintro ⟨C, hC, rfl⟩
      exact ⟨e.symm C, Finset.mem_coe.mpr (Finset.mem_image_of_mem e.symm (Finset.mem_coe.mp hC)),
        rfl⟩
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨C, hC, hCA⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      exact ⟨C, Finset.mem_coe.mpr hC, hCA ▸ rfl⟩
  let 𝓕₁ : Finset ↥𝓕 := 𝓖₁.image e.symm
  let 𝓕₂ : Finset ↥𝓕 := 𝓖₂.image e.symm
  have hp_mem : (𝓕₁, 𝓕₂) ∈ allPairs := by
    simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
      Finset.subset_univ, and_self, true_and]
    rwa [← himg 𝓖₁, ← himg 𝓖₂]
  obtain ⟨x, hx₁, hx₂⟩ := hT_inter (𝓕₁, 𝓕₂) hp_mem
  have hsub_gen : ∀ (𝓖 : Finset ↥𝓕') (T : ↥𝓕 → Finset E),
      (∀ A ∈ 𝓖.image e.symm, T A ⊆ S A) →
      (⋃ A ∈ 𝓖.image e.symm, (T A : Set E)) ⊆ ⋃ C ∈ 𝓖, (C : Set E) := by
    intro 𝓖 T hTS z hz
    obtain ⟨A, hA, hzA⟩ := mem_iUnion₂.mp hz
    obtain ⟨C, hC, hCA⟩ := Finset.mem_image.mp hA
    have heA : e A = C := by rw [← hCA, e.apply_symm_apply]
    exact mem_iUnion₂.mpr ⟨C, hC, heA ▸ subset_convexHull ℝ _ (hTS A hA hzA)⟩
  have hsub₁ := hsub_gen 𝓖₁ (T₁ (𝓕₁, 𝓕₂)) fun A _ z hz ↦ by
    simp only [S, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl <| Or.inr ⟨(𝓕₁, 𝓕₂), hp_mem, hz⟩
  have hsub₂ := hsub_gen 𝓖₂ (T₂ (𝓕₁, 𝓕₂)) fun B _ z hz ↦ by
    simp only [S, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inr ⟨(𝓕₁, 𝓕₂), hp_mem, hz⟩
  exact ⟨x, convexHull_mono hsub₁ hx₁, convexHull_mono hsub₂ hx₂⟩

end PolytopeReduction

section GoodmanPollackWenger

private noncomputable def liftToSphereSpace (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  { toFun := fun y ↦ WithLp.toLp 2 (Fin.snoc (fun i ↦ y i) 1)
    linear :=
      { toFun := fun y ↦ WithLp.toLp 2 (Fin.snoc (fun i ↦ y i) 0)
        map_add' := fun y₁ y₂ ↦ by ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
        map_smul' := fun r y ↦ by ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp }
    map_vadd' := fun p v ↦ by ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp }

private lemma liftToSphereSpace_castSucc {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    liftToSphereSpace d y (Fin.castSucc i) = y i := by
  simp [liftToSphereSpace]

private lemma liftToSphereSpace_last {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    liftToSphereSpace d y (Fin.last d) = 1 := by
  simp [liftToSphereSpace]

private lemma continuous_liftToSphereSpace (d : ℕ) : Continuous (liftToSphereSpace d) := by
  rw [← (EuclideanSpace.equiv (Fin (d + 1)) ℝ).comp_continuous_iff, continuous_pi_iff]
  intro k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simpa [Function.comp_def, liftToSphereSpace_last] using
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
  · simpa [Function.comp_def, liftToSphereSpace_castSucc] using (EuclideanSpace.proj i).continuous

private lemma inner_liftToSphereSpace {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1)))
    (y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x (liftToSphereSpace d y) =
      inner ℝ (WithLp.toLp 2 (fun i : Fin d ↦ x (Fin.castSucc i))) y + x (Fin.last d) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_castSucc, liftToSphereSpace_last, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [liftToSphereSpace_castSucc]

private lemma zero_mem_not_disjoint_subfamilies_of_sum_zero {F : Type*}
    [AddCommGroup F] [Module ℝ F] {ι : Type*} [Fintype ι] {a : ι → ℝ} {φ : ι → F}
    (ha_sum : ∑ i : ι, a i = 0) (hφ_sum : ∑ i : ι, a i • φ i = 0)
    (hne : ∃ i₀ : ι, a i₀ ≠ 0) :
    let 𝓕₁ : Finset ι := Finset.univ.filter fun i ↦ 0 < a i
    let 𝓕₂ : Finset ι := Finset.univ.filter fun i ↦ a i < 0
    (convexHull ℝ (φ '' (𝓕₁ : Set ι)) ∩ convexHull ℝ (φ '' (𝓕₂ : Set ι))).Nonempty := by
  classical
  intro 𝓕₁ 𝓕₂
  have h₁_ne : 𝓕₁.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hne
    rcases lt_or_gt_of_ne hi₀ with hneg | hpos
    · by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at h_empty
      have hle : ∀ i : ι, a i ≤ 0 := fun i ↦ not_lt.mp fun h ↦
        h_empty i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hneg_pos : 0 < ∑ i : ι, -a i := Finset.sum_pos' (fun i _ ↦ neg_nonneg.mpr (hle i))
        ⟨i₀, Finset.mem_univ i₀, neg_pos.mpr hneg⟩
      rw [Finset.sum_neg_distrib] at hneg_pos
      linarith
    · exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hpos⟩⟩
  have hS₁_pos : 0 < ∑ i ∈ 𝓕₁, a i :=
    Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.mp hi).2) h₁_ne
  have hdisj : Disjoint 𝓕₁ 𝓕₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have ha_off : ∀ i ∈ (Finset.univ : Finset ι), i ∉ 𝓕₁ ∪ 𝓕₂ → a i = 0 := fun i _ hi ↦ by
    rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hi
    exact le_antisymm (not_lt.mp fun h ↦ hi.1 ⟨Finset.mem_univ i, h⟩)
      (not_lt.mp fun h ↦ hi.2 ⟨Finset.mem_univ i, h⟩)
  have hsum_pm : (∑ i ∈ 𝓕₁, a i) + ∑ j ∈ 𝓕₂, a j = 0 := by
    rw [← Finset.sum_union hdisj, Finset.sum_subset (Finset.subset_univ _) ha_off, ha_sum]
  have hφ_pm : (∑ i ∈ 𝓕₁, a i • φ i) + ∑ j ∈ 𝓕₂, a j • φ j = 0 := by
    rw [← Finset.sum_union hdisj,
      Finset.sum_subset (Finset.subset_univ _) fun i hi hin ↦ by simp [ha_off i hi hin], hφ_sum]
  have hS₂_pos : 0 < ∑ j ∈ 𝓕₂, -a j := by rw [Finset.sum_neg_distrib]; linarith
  have hcm_eq : 𝓕₁.centerMass a φ = 𝓕₂.centerMass (-a) φ := by
    rw [Finset.centerMass_neg_left]; exact Finset.centerMass_of_sum_add_sum_eq_zero hsum_pm hφ_pm
  refine ⟨𝓕₁.centerMass a φ,
    𝓕₁.centerMass_mem_convexHull (fun i hi ↦ (Finset.mem_filter.mp hi).2.le) hS₁_pos
      fun i hi ↦ ⟨i, hi, rfl⟩, ?_⟩
  rw [hcm_eq]
  exact 𝓕₂.centerMass_mem_convexHull (fun j hj ↦ neg_nonneg.mpr (Finset.mem_filter.mp hj).2.le)
    hS₂_pos fun j hj ↦ ⟨j, hj, rfl⟩

/-- **Goodman–Pollack–Wenger Hyperplane Transversal Theorem**: for `d ≥ 1`, a finite family `𝓕` of
convex sets in `EuclideanSpace ℝ (Fin d)` admits a `(d - 1)`-dimensional affine transversal if and
only if `𝓕` separates consistently with some subset of `EuclideanSpace ℝ (Fin (d - 1))`. -/
theorem hasTransversal_iff_exists_separatesConsistently {d : ℕ} (hd : 1 ≤ d)
    {𝓕 : Finset (Set (EuclideanSpace ℝ (Fin d)))} (h𝓕_conv : ∀ A ∈ 𝓕, Convex ℝ A) :
    AffineSubspace.HasTransversal ℝ (d - 1) (𝓕 : Set (Set (EuclideanSpace ℝ (Fin d)))) ↔
      ∃ P : Set (EuclideanSpace ℝ (Fin (d - 1))), SeparatesConsistently 𝓕 P := by
  classical
  constructor
  · intro hT_ex
    obtain ⟨T, hT⟩ := AffineSubspace.hasTransversal_iff.mp hT_ex
    obtain ⟨x₀, hx₀⟩ := hT.nonempty
    let e : T.direction ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
      LinearEquiv.ofFinrankEq T.direction (EuclideanSpace ℝ (Fin (d - 1)))
        (by rw [hT.finrank, finrank_euclideanSpace_fin])
    choose p hp using fun A : ↥𝓕 ↦ hT.inter_nonempty A.property
    let φ : ↥𝓕 → EuclideanSpace ℝ (Fin (d - 1)) := fun A ↦
      e ⟨p A -ᵥ x₀, T.vsub_mem_direction (hp A).1 hx₀⟩
    let g : EuclideanSpace ℝ (Fin (d - 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (AffineEquiv.vaddConst ℝ x₀).toAffineMap.comp
        (T.direction.subtype.toAffineMap.comp e.symm.toAffineMap)
    refine ⟨Set.range φ, separatesConsistently_iff_nonempty_inter.mpr
      ⟨φ, fun A ↦ Set.mem_range_self A, fun 𝓕₁ 𝓕₂ ⟨y, hy₁, hy₂⟩ ↦ ?_⟩⟩
    have hmem_g : ∀ {𝓖 : Finset ↥𝓕}, y ∈ convexHull ℝ (φ '' (𝓖 : Set ↥𝓕)) →
        g y ∈ convexHull ℝ (⋃ A ∈ 𝓖, (A : Set (EuclideanSpace ℝ (Fin d)))) := fun {𝓖} hy𝓖 ↦ by
      have hy' : g y ∈ g '' convexHull ℝ (φ '' (𝓖 : Set ↥𝓕)) := ⟨y, hy𝓖, rfl⟩
      rw [AffineMap.image_convexHull] at hy'
      refine convexHull_mono ?_ hy'
      rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact mem_iUnion₂.mpr ⟨A, hA, by simpa [g, φ] using (hp A).2⟩
    exact ⟨g y, hmem_g hy₁, hmem_g hy₂⟩
  · intro hsep_ex
    by_cases h𝓕_empty : 𝓕 = ∅
    · subst h𝓕_empty; simpa using AffineSubspace.hasTransversal_empty_hyperplane (𝕜 := ℝ) hd
    have h𝓕_ne : 𝓕.Nonempty := Finset.ne_empty_iff_nonempty.mp h𝓕_empty
    obtain ⟨S, hS_prop, _, hsep'⟩ := exists_finite_subset_separatesConsistently h𝓕_conv
      (exists_separatesConsistently_iff.mp hsep_ex)
    let K : ↥𝓕 → Set (EuclideanSpace ℝ (Fin d)) := fun A ↦ convexHull ℝ (S A : Set _)
    have hK_sub : ∀ A, K A ⊆ A.val := fun A ↦
      convexHull_min (hS_prop A).1 (h𝓕_conv A.val A.property)
    have hK_ne : ∀ A, (K A).Nonempty := fun A ↦
      let ⟨z, hz⟩ := (hS_prop A).2; ⟨z, subset_convexHull ℝ _ hz⟩
    have hK_comp : ∀ A, IsCompact (K A) := fun A ↦ (S A).finite_toSet.isCompact_convexHull ℝ
    have hK_conv : ∀ A, Convex ℝ (K A) := fun _ ↦ convex_convexHull ℝ _
    let 𝓕' : Finset (Set (EuclideanSpace ℝ (Fin d))) := Finset.univ.image K
    obtain ⟨φ', -, hφ'_inter⟩ := separatesConsistently_iff_nonempty_inter.mp hsep'
    let to𝓕' : ↥𝓕 → ↥𝓕' := fun A ↦ ⟨K A, Finset.mem_image_of_mem K (Finset.mem_univ A)⟩
    let φ : ↥𝓕 → EuclideanSpace ℝ (Fin (d - 1)) := fun A ↦ φ' (to𝓕' A)
    have hφ_inter : ∀ 𝓕₁ 𝓕₂ : Finset ↥𝓕,
        (convexHull ℝ (φ '' (𝓕₁ : Set ↥𝓕)) ∩ convexHull ℝ (φ '' (𝓕₂ : Set ↥𝓕))).Nonempty →
        (convexHull ℝ (⋃ A ∈ 𝓕₁, K A) ∩ convexHull ℝ (⋃ B ∈ 𝓕₂, K B)).Nonempty := by
      intro 𝓕₁ 𝓕₂ hne
      have himg : ∀ 𝓖 : Finset ↥𝓕,
          φ '' (𝓖 : Set ↥𝓕) = φ' '' ((𝓖.image to𝓕' : Finset ↥𝓕') : Set ↥𝓕') := fun 𝓖 ↦ by
        ext z; simp only [mem_image, Finset.mem_coe, Finset.mem_image, φ]
        exact ⟨fun ⟨A, hA, h⟩ ↦ ⟨to𝓕' A, ⟨A, hA, rfl⟩, h⟩,
          by rintro ⟨_, ⟨A, hA, rfl⟩, h⟩; exact ⟨A, hA, h⟩⟩
      have hU : ∀ 𝓖 : Finset ↥𝓕,
          (⋃ C ∈ 𝓖.image to𝓕', (C : Set (EuclideanSpace ℝ (Fin d)))) = ⋃ A ∈ 𝓖, K A :=
        fun 𝓖 ↦ by
          ext z; simp only [mem_iUnion, exists_prop, Finset.mem_image]
          exact ⟨by rintro ⟨C, ⟨A, hA, rfl⟩, hz⟩; exact ⟨A, hA, hz⟩,
            fun ⟨A, hA, hz⟩ ↦ ⟨to𝓕' A, ⟨A, hA, rfl⟩, hz⟩⟩
      rw [himg 𝓕₁, himg 𝓕₂] at hne
      obtain ⟨x, hx₁, hx₂⟩ := hφ'_inter (𝓕₁.image to𝓕') (𝓕₂.image to𝓕') hne
      rw [hU 𝓕₁] at hx₁; rw [hU 𝓕₂] at hx₂
      exact ⟨x, hx₁, hx₂⟩
    let K' : ↥𝓕 → Set (EuclideanSpace ℝ (Fin (d + 1))) := fun A ↦ liftToSphereSpace d '' K A
    have hK'_ne : ∀ A, (K' A).Nonempty := fun A ↦ (hK_ne A).image _
    have hK'_comp : ∀ A, IsCompact (K' A) :=
      fun A ↦ (hK_comp A).image (continuous_liftToSphereSpace d)
    have hK'_conv : ∀ A, Convex ℝ (K' A) := fun A ↦ (hK_conv A).affine_image _
    let p : ↥𝓕 → Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ := fun A x ↦
      lineProjScalar (𝕜 := ℝ) (K' A) (hK'_ne A) (hK'_comp A) (hK'_conv A) x.val
    let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
        ℝ × EuclideanSpace ℝ (Fin (d - 1)) :=
      fun x ↦ (∑ A : ↥𝓕, p A x, ∑ A : ↥𝓕, p A x • φ A)
    have hp_cont : ∀ A : ↥𝓕, Continuous (p A) := fun A ↦
      (continuous_lineProjScalar (𝕜 := ℝ) (hK'_ne A) (hK'_comp A) (hK'_conv A)).comp
        continuous_subtypeVal
    have hψ_cont : Continuous ψ :=
      Continuous.prodMk (continuous_finsetSum _ fun A _ ↦ hp_cont A)
        (continuous_finsetSum _ fun A _ ↦ (hp_cont A).smul continuous_const)
    have hψ_odd : ∀ x, ψ (-x) = -ψ x := fun x ↦ by
      have hp_neg : ∀ A : ↥𝓕, p A (-x) = -p A x := fun A ↦ by
        change lineProjScalar (𝕜 := ℝ) (K' A) (hK'_ne A) (hK'_comp A) (hK'_conv A) (-x.val) = _
        exact lineProjScalar_neg (𝕜 := ℝ) (hK'_ne A) (hK'_comp A) (hK'_conv A) x.val
      ext <;> simp [ψ, hp_neg, Finset.sum_neg_distrib, neg_smul]
    have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ≤ d := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; omega
    obtain ⟨x₀, hx₀⟩ := exists_zero_of_continuous_odd_sphere_finrank hdim hψ_cont hψ_odd
    have hsum_scalar : ∑ A : ↥𝓕, p A x₀ = 0 := congrArg Prod.fst hx₀
    have hsum_vec : ∑ A : ↥𝓕, p A x₀ • φ A = 0 := congrArg Prod.snd hx₀
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ x₀.val (Fin.castSucc i))
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hx₀_cast : ∀ i : Fin d, x₀.val (Fin.castSucc i) = 0 := fun i ↦ by
        simpa [u] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hu0
      have hx₀_last : x₀.val (Fin.last d) ≠ 0 := fun hlast ↦ by
        have hx₀_zero : x₀.val = 0 := by ext k; exact Fin.lastCases hlast hx₀_cast k
        have hnorm : ‖x₀.val‖ = 1 := mem_sphere_zero_iff_norm.mp x₀.property
        simp [hx₀_zero] at hnorm
      have hp_const : ∀ A : ↥𝓕, p A x₀ = x₀.val (Fin.last d) := fun A ↦ by
        refine lineProjScalar_eq_of_forall_inner_eq ?_
        rintro _ ⟨y, _, rfl⟩
        rw [inner_liftToSphereSpace]
        change inner ℝ u y + x₀.val (Fin.last d) = x₀.val (Fin.last d)
        simp [hu0]
      have : Nonempty ↥𝓕 := h𝓕_ne.coe_sort
      have hprod0 : (Fintype.card ↥𝓕 : ℝ) * x₀.val (Fin.last d) = 0 := by
        simpa [hp_const] using hsum_scalar
      exact hx₀_last
        ((mul_eq_zero.mp hprod0).resolve_left (Nat.cast_pos.mpr Fintype.card_pos).ne')
    have hp_zero : ∀ A : ↥𝓕, p A x₀ = 0 := by
      by_contra! hne
      let 𝓕₁ : Finset ↥𝓕 := Finset.univ.filter fun A ↦ 0 < p A x₀
      let 𝓕₂ : Finset ↥𝓕 := Finset.univ.filter fun A ↦ p A x₀ < 0
      obtain ⟨y, hy₁, hy₂⟩ := hφ_inter 𝓕₁ 𝓕₂
        (zero_mem_not_disjoint_subfamilies_of_sum_zero hsum_scalar hsum_vec hne)
      let f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
        (innerSL ℝ x₀.val).toLinearMap.toAffineMap.comp (liftToSphereSpace d)
      have hvar_ineq : ∀ A : ↥𝓕, ∀ z ∈ K A, p A x₀ ^ 2 ≤ p A x₀ * f z := fun A z hzK ↦ by
        have hvar := norm_sq_lineProjScalar_le_re (𝕜 := ℝ)
          (hK'_ne A) (hK'_comp A) (hK'_conv A) (x := x₀.val) ⟨z, hzK, rfl⟩
        change ‖p A x₀‖ ^ 2 ≤ RCLike.re (star (p A x₀) * f z) at hvar
        simpa [RCLike.re_to_real, star_trivial, Real.norm_eq_abs, sq_abs] using hvar
      have hsub₁ : (⋃ A ∈ 𝓕₁, K A) ⊆ f ⁻¹' Set.Ioi (0 : ℝ) := fun z hz ↦ by
        obtain ⟨A, hA, hzK⟩ := mem_iUnion₂.mp hz
        have hp_pos : 0 < p A x₀ := (Finset.mem_filter.mp hA).2
        have hvar' : p A x₀ * p A x₀ ≤ p A x₀ * f z := by simpa [sq] using hvar_ineq A z hzK
        exact lt_of_lt_of_le hp_pos (le_of_mul_le_mul_left hvar' hp_pos)
      have hsub₂ : (⋃ B ∈ 𝓕₂, K B) ⊆ f ⁻¹' Set.Iio (0 : ℝ) := fun z hz ↦ by
        obtain ⟨B, hB, hzK⟩ := mem_iUnion₂.mp hz
        have hp_neg : p B x₀ < 0 := (Finset.mem_filter.mp hB).2
        have hvar' := hvar_ineq B z hzK
        exact lt_of_le_of_lt (by nlinarith : f z ≤ p B x₀) hp_neg
      have hy_pos : 0 < f y := convexHull_min hsub₁ ((convex_Ioi (0 : ℝ)).affine_preimage f) hy₁
      have hy_neg : f y < 0 := convexHull_min hsub₂ ((convex_Iio (0 : ℝ)).affine_preimage f) hy₂
      linarith
    let T := AffineSubspace.hyperplaneOfInner u (-x₀.val (Fin.last d))
    rw [AffineSubspace.hasTransversal_iff]
    refine ⟨T, AffineSubspace.isTransversal_iff_of_finite.mpr
      ⟨AffineSubspace.hyperplaneOfInner_nonempty u _,
        AffineSubspace.finrank_direction_hyperplaneOfInner hu_ne _, fun A hA ↦ ?_⟩⟩
    obtain ⟨z, ⟨y, hyK, rfl⟩, hz⟩ := (lineProjScalar_eq_zero_iff (𝕜 := ℝ)).mp (hp_zero ⟨A, hA⟩)
    rw [inner_liftToSphereSpace] at hz
    exact ⟨y, (AffineSubspace.mem_hyperplaneOfInner_iff hu_ne).mpr
      (by change inner ℝ u y = -x₀.val (Fin.last d); linarith), hK_sub ⟨A, hA⟩ hyK⟩

end GoodmanPollackWenger

section Hadwiger

private lemma not_inter_of_ordered_pair_singleton
    {𝓕 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (h𝓕_disj : (𝓕 : Set (Set (EuclideanSpace ℝ (Fin 2)))).Pairwise Disjoint)
    {t : ↥𝓕 → ℝ} (ht_inj : Function.Injective t)
    {ord : LinearOrder ↥𝓕} (ht_ord : ∀ A B : ↥𝓕, t A < t B → ord.lt A B)
    (hord : ∀ A B C : ↥𝓕, ord.lt A B → ord.lt B C →
      AffineSubspace.HasOrderedLineTransversal A.val B.val C.val)
    {A B C : ↥𝓕} (hAC : A ≠ C) (hBA : B ≠ A) (hBC : B ≠ C)
    (hu : t B ∈ convexHull ℝ ({t A, t C} : Set ℝ)) :
    (convexHull ℝ B.val ∩ convexHull ℝ (A.val ∪ C.val)).Nonempty := by
  have hordered : ∀ {X Y : ↥𝓕}, X ≠ Y → B ≠ X → B ≠ Y → t X < t Y →
      t B ∈ segment ℝ (t X) (t Y) →
      (convexHull ℝ B.val ∩ convexHull ℝ (X.val ∪ Y.val)).Nonempty := by
    intro X Y hXY hBX hBY hlt hseg
    rw [segment_eq_Icc hlt.le] at hseg
    have hXB : t X < t B := lt_of_le_of_ne hseg.1 fun h ↦ hBX (ht_inj h.symm)
    have hBY' : t B < t Y := lt_of_le_of_ne hseg.2 fun h ↦ hBY (ht_inj h)
    obtain ⟨_, _, p₁, ⟨-, hp₁⟩, p₂, ⟨-, hp₂⟩, p₃, ⟨-, hp₃⟩, hp₂_seg⟩ :=
      (AffineSubspace.hasOrderedLineTransversal_iff_segment
        (h𝓕_disj X.property Y.property (Subtype.coe_ne_coe.mpr hXY))).mp
        (hord X B Y (ht_ord X B hXB) (ht_ord B Y hBY'))
    rw [← convexHull_pair] at hp₂_seg
    exact ⟨p₂, subset_convexHull ℝ _ hp₂,
      convexHull_mono (pair_subset (mem_union_left _ hp₁) (mem_union_right _ hp₃)) hp₂_seg⟩
  rw [convexHull_pair] at hu
  rcases lt_or_gt_of_ne (fun h ↦ hAC (ht_inj h)) with hlt | hgt
  · exact hordered hAC hBA hBC hlt hu
  · simpa only [Set.union_comm C.val A.val] using
      hordered hAC.symm hBC hBA hgt (segment_symm ℝ (t A) (t C) ▸ hu)

/-- **Hadwiger's Line Transversal Theorem**: a finite family `𝓕` of pairwise disjoint nonempty
convex sets in `EuclideanSpace ℝ (Fin 2)` admits a `1`-dimensional affine line transversal if and
only if there exists a linear order `ord : LinearOrder ↥𝓕` such that every strictly ordered
triple `A < B < C` admits an ordered line transversal
`AffineSubspace.HasOrderedLineTransversal A B C`. -/
theorem hadwiger_line_transversal
    {𝓕 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (h𝓕_ne : ∀ A ∈ 𝓕, A.Nonempty)
    (h𝓕_conv : ∀ A ∈ 𝓕, Convex ℝ A)
    (h𝓕_disj : (𝓕 : Set (Set (EuclideanSpace ℝ (Fin 2)))).Pairwise Disjoint) :
    AffineSubspace.HasTransversal ℝ 1 (𝓕 : Set (Set (EuclideanSpace ℝ (Fin 2)))) ↔
      ∃ ord : LinearOrder ↥𝓕,
        ∀ A B C : ↥𝓕, ord.lt A B → ord.lt B C →
          AffineSubspace.HasOrderedLineTransversal A.val B.val C.val := by
  classical
  constructor
  · intro hT_ex
    obtain ⟨T, hT⟩ := AffineSubspace.hasTransversal_iff.mp hT_ex
    obtain ⟨x₀, hx₀⟩ := hT.nonempty
    have hnt : Nontrivial T.direction := Module.finrank_pos_iff.mp (by rw [hT.finrank]; norm_num)
    obtain ⟨v, hv0⟩ := exists_ne (0 : T.direction)
    let γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      AffineMap.lineMap x₀ (x₀ + (v : EuclideanSpace ℝ (Fin 2)))
    have hγ_inj : Function.Injective γ := AffineMap.lineMap_injective ℝ
      (fun h ↦ hv0 (Subtype.ext (by simpa using h.symm)))
    have hγ_le : γ.range ≤ T := by
      rintro _ ⟨r, rfl⟩
      exact AffineMap.lineMap_mem r hx₀
        (by simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction v.property hx₀)
    have hγ_dir : Module.finrank ℝ γ.range.direction = 1 := by
      rw [γ.direction_range_eq_range_linear,
        LinearMap.finrank_range_of_inj (γ.linear_injective_iff.mpr hγ_inj), Module.finrank_self]
    have hT_fin : FiniteDimensional ℝ T.direction :=
      FiniteDimensional.of_finrank_pos (by rw [hT.finrank]; norm_num)
    have hrange_eq : γ.range = T := AffineSubspace.ext_of_direction_eq
      (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hγ_le)
        (hγ_dir.trans hT.finrank.symm)) ⟨x₀, ⟨0, AffineMap.lineMap_apply_zero _ _⟩, hx₀⟩
    have hmem_t : ∀ A : ↥𝓕, ∃ r : ℝ, γ r ∈ A.val := fun A ↦ by
      obtain ⟨y, hyT, hyA⟩ := hT.inter_nonempty A.property
      rw [← hrange_eq] at hyT; obtain ⟨r, rfl⟩ := hyT; exact ⟨r, hyA⟩
    choose t ht_mem using hmem_t
    have ht_inj : Function.Injective t := fun A B hAB ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (h𝓕_disj A.property B.property (Subtype.coe_ne_coe.mpr hne))
        (ht_mem A) (hAB ▸ ht_mem B)
    refine ⟨LinearOrder.lift' t ht_inj, fun A B C hAB hBC ↦
      AffineSubspace.hasOrderedLineTransversal_iff.mpr
        ⟨T, AffineSubspace.isOrderedLineTransversal_iff.mpr
          ⟨γ, hγ_inj, hrange_eq, t A, t B, t C, ?_, ?_, ht_mem A, ht_mem B, ht_mem C⟩⟩⟩
    · change t A < t B at hAB; exact le_of_lt hAB
    · change t B < t C at hBC; exact le_of_lt hBC
  · rintro ⟨ord, hord⟩
    have ht_ex : ∃ t : ↥𝓕 → ℝ, Function.Injective t ∧ ∀ A B : ↥𝓕, t A < t B → ord.lt A B := by
      let iso := @Finset.orderIsoOfFin ↥𝓕 ord Finset.univ (Finset.univ : Finset ↥𝓕).card rfl
      let e := iso.toEquiv
      let t : ↥𝓕 → ℝ :=
        fun A ↦ ((e.symm ⟨A, Finset.mem_univ A⟩ : Fin (Finset.univ : Finset ↥𝓕).card) : ℝ)
      refine ⟨t, fun A B hAB ↦ congrArg Subtype.val
        (e.symm.injective (Fin.ext (Nat.cast_injective hAB))), fun A B hAB ↦ ?_⟩
      have hnot_le := (iso.map_rel_iff (a := e.symm ⟨B, Finset.mem_univ B⟩)
        (b := e.symm ⟨A, Finset.mem_univ A⟩)).not.mpr
        (not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.cast_lt.mp hAB)))
      refine @lt_of_not_ge ↥𝓕 ord A B fun hle ↦ hnot_le ?_
      change ord.le (e (e.symm ⟨B, Finset.mem_univ B⟩)).val
        (e (e.symm ⟨A, Finset.mem_univ A⟩)).val
      rwa [e.apply_symm_apply, e.apply_symm_apply]
    obtain ⟨t, ht_inj, ht_ord⟩ := ht_ex
    rw [show (1 : ℕ) = 2 - 1 by rfl,
      hasTransversal_iff_exists_separatesConsistently (d := 2) (by omega) h𝓕_conv,
      exists_separatesConsistently_iff,
      separatesConsistently_euclidean_iff_card_add_le (k := 1)]
    let φ : ↥𝓕 → EuclideanSpace ℝ (Fin 1) := fun A ↦ WithLp.toLp 2 (fun _ ↦ t A)
    refine ⟨φ, fun _ ↦ Set.mem_univ _, fun 𝓕₁ 𝓕₂ hcard ↦ ?_⟩
    rw [← not_imp_not, not_disjoint_iff_nonempty_inter, not_disjoint_iff_nonempty_inter]
    rintro ⟨w, hw₁, hw₂⟩
    let π : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hproj_mem : ∀ 𝓖 : Finset ↥𝓕, w ∈ convexHull ℝ (φ '' (𝓖 : Set ↥𝓕)) →
        π w ∈ convexHull ℝ (t '' (𝓖 : Set ↥𝓕)) := fun 𝓖 hw𝓖 ↦ by
      have hw' : π w ∈ (π.toAffineMap : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] ℝ) ''
          convexHull ℝ (φ '' (𝓖 : Set ↥𝓕)) := ⟨w, hw𝓖, rfl⟩
      have himg : (π.toAffineMap : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] ℝ) ''
          (φ '' (𝓖 : Set ↥𝓕)) = t '' (𝓖 : Set ↥𝓕) := by
        ext s; exact ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
          by rintro ⟨A, hA, rfl⟩; exact ⟨φ A, ⟨A, hA, rfl⟩, rfl⟩⟩
      rwa [AffineMap.image_convexHull, himg] at hw'
    have hu₁ := hproj_mem 𝓕₁ hw₁
    have hu₂ := hproj_mem 𝓕₂ hw₂
    by_cases hinter : (𝓕₁ ∩ 𝓕₂).Nonempty
    · obtain ⟨A₀, hA₀⟩ := hinter
      obtain ⟨hA₀₁, hA₀₂⟩ := Finset.mem_inter.mp hA₀
      obtain ⟨x, hx⟩ := h𝓕_ne A₀.val A₀.property
      exact ⟨x, subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨A₀, hA₀₁, hx⟩),
        subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨A₀, hA₀₂, hx⟩)⟩
    have hdisj : Disjoint 𝓕₁ 𝓕₂ :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
    have h₁_ne : 𝓕₁.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h] at hu₁; simp at hu₁
    have h₂_ne : 𝓕₂.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h] at hu₂; simp at hu₂
    have hc₁ : 1 ≤ 𝓕₁.card := Finset.card_pos.mpr h₁_ne
    have hc₂ : 1 ≤ 𝓕₂.card := Finset.card_pos.mpr h₂_ne
    have hpair_single : ∀ {P Q : Finset ↥𝓕}, P.card = 1 → Q.card = 2 → Disjoint P Q →
        π w ∈ convexHull ℝ (t '' (P : Set ↥𝓕)) → π w ∈ convexHull ℝ (t '' (Q : Set ↥𝓕)) →
        (convexHull ℝ (⋃ A ∈ P, A.val) ∩ convexHull ℝ (⋃ B ∈ Q, B.val)).Nonempty := by
      intro P Q hP hQ hPQ hPw hQw
      obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp hP
      obtain ⟨A, C, hAC, rfl⟩ := Finset.card_eq_two.mp hQ
      have hBA : B ≠ A :=
        fun h ↦ Finset.disjoint_left.mp hPQ (Finset.mem_singleton_self B) (by simp [h])
      have hBC : B ≠ C :=
        fun h ↦ Finset.disjoint_left.mp hPQ (Finset.mem_singleton_self B) (by simp [h])
      have hPw_eq : π w = t B := by simpa using hPw
      have hQw' : t B ∈ convexHull ℝ ({t A, t C} : Set ℝ) := by
        simpa [hPw_eq, Set.image_pair] using hQw
      obtain ⟨x, hx₁, hx₂⟩ :=
        not_inter_of_ordered_pair_singleton h𝓕_disj ht_inj ht_ord hord hAC hBA hBC hQw'
      exact ⟨x, by simpa using hx₁, by
        simpa [Finset.coe_insert, Finset.coe_singleton, biUnion_insert, biUnion_singleton]
          using hx₂⟩
    rcases le_or_gt 𝓕₁.card 1 with hc₁_le | hc₁_gt
    · have hc₁_eq : 𝓕₁.card = 1 := le_antisymm hc₁_le hc₁
      rcases le_or_gt 𝓕₂.card 1 with hc₂_le | hc₂_gt
      · obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp hc₁_eq
        obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hc₂_le hc₂)
        exact absurd (ht_inj ((by simpa using hu₁ : π w = t B).symm.trans (by simpa using hu₂)))
          (Finset.disjoint_singleton.mp hdisj)
      · exact hpair_single hc₁_eq (by omega) hdisj hu₁ hu₂
    · obtain ⟨x, hx₂, hx₁⟩ := hpair_single (by omega) (by omega) hdisj.symm hu₂ hu₁
      exact ⟨x, hx₁, hx₂⟩

end Hadwiger

section DiskWitnesses

private noncomputable def collinearCenter (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  match i with
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![2, 0]

private noncomputable def triangleCenter (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  match i with
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![4, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![2, 4]

private lemma disjoint_closedBall_of_coord_dist {x y : EuclideanSpace ℝ (Fin 2)} {i : Fin 2}
    (hxy : 1 / 2 < |x i - y i|) :
    Disjoint (Metric.closedBall x (1 / 4 : ℝ)) (Metric.closedBall y (1 / 4 : ℝ)) := by
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
  have hx : |z i - x i| ≤ 1 / 4 := by
    have hle := PiLp.norm_apply_le (z - x) i
    rw [← dist_eq_norm] at hle; exact hle.trans (Metric.mem_closedBall.mp hzx)
  have hy : |z i - y i| ≤ 1 / 4 := by
    have hle := PiLp.norm_apply_le (z - y) i
    rw [← dist_eq_norm] at hle; exact hle.trans (Metric.mem_closedBall.mp hzy)
  have htri : |x i - y i| ≤ |z i - x i| + |z i - y i| := by
    calc |x i - y i| = |(z i - y i) - (z i - x i)| := by ring_nf
      _ ≤ |z i - y i| + |z i - x i| := abs_sub _ _
      _ = |z i - x i| + |z i - y i| := add_comm _ _
  linarith

private lemma collinearCenter_disjoint (i j : Fin 3) (hij : i ≠ j) :
    Disjoint (Metric.closedBall (collinearCenter i) (1 / 4 : ℝ))
      (Metric.closedBall (collinearCenter j) (1 / 4 : ℝ)) := by
  fin_cases i <;> fin_cases j
  all_goals try exact absurd rfl hij
  all_goals exact disjoint_closedBall_of_coord_dist (i := 0) (by norm_num [collinearCenter])

private lemma triangleCenter_disjoint (i j : Fin 3) (hij : i ≠ j) :
    Disjoint (Metric.closedBall (triangleCenter i) (1 / 4 : ℝ))
      (Metric.closedBall (triangleCenter j) (1 / 4 : ℝ)) := by
  fin_cases i <;> fin_cases j
  all_goals try exact absurd rfl hij
  all_goals exact disjoint_closedBall_of_coord_dist (i := 0) (by norm_num [triangleCenter])

private noncomputable def diskEmb (c : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hc : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (c i) (1 / 4 : ℝ))
      (Metric.closedBall (c j) (1 / 4 : ℝ))) :
    Fin 3 ↪ Set (EuclideanSpace ℝ (Fin 2)) where
  toFun i := Metric.closedBall (c i) (1 / 4 : ℝ)
  inj' i j heq := by
    by_contra hij
    dsimp only at heq
    have hmem : c i ∈ Metric.closedBall (c i) (1 / 4 : ℝ) :=
      Metric.mem_closedBall_self (by norm_num)
    exact Set.disjoint_left.mp (hc i j hij) hmem (heq ▸ hmem)

private noncomputable def diskFam (c : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hc : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (c i) (1 / 4 : ℝ))
      (Metric.closedBall (c j) (1 / 4 : ℝ))) :
    Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
  (Finset.univ : Finset (Fin 3)).map (diskEmb c hc)

private lemma mem_diskFam {c : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {hc : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (c i) (1 / 4 : ℝ))
      (Metric.closedBall (c j) (1 / 4 : ℝ))}
    {A : Set (EuclideanSpace ℝ (Fin 2))} :
    A ∈ diskFam c hc ↔ A = Metric.closedBall (c 0) (1 / 4) ∨
      A = Metric.closedBall (c 1) (1 / 4) ∨ A = Metric.closedBall (c 2) (1 / 4) := by
  simp only [diskFam, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp [diskEmb],
    by rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩

private lemma diskFam_nonempty {c : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (c i) (1 / 4 : ℝ))
      (Metric.closedBall (c j) (1 / 4 : ℝ))) :
    ∀ A ∈ diskFam c hc, A.Nonempty := fun A hA ↦ by
  rw [mem_diskFam] at hA
  rcases hA with rfl | rfl | rfl <;> exact ⟨_, Metric.mem_closedBall_self (by norm_num)⟩

private lemma diskFam_convex {c : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (c i) (1 / 4 : ℝ))
      (Metric.closedBall (c j) (1 / 4 : ℝ))) :
    ∀ A ∈ diskFam c hc, Convex ℝ A := fun A hA ↦ by
  rw [mem_diskFam] at hA
  rcases hA with rfl | rfl | rfl <;> exact convex_closedBall _ _

private lemma diskFam_pairwise_disjoint {c : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hc : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (c i) (1 / 4 : ℝ))
      (Metric.closedBall (c j) (1 / 4 : ℝ))) :
    (diskFam c hc : Set (Set (EuclideanSpace ℝ (Fin 2)))).Pairwise Disjoint := by
  intro A hA B hB hAB
  simp only [Finset.mem_coe, diskFam, Finset.mem_map, Finset.mem_univ, true_and] at hA hB
  obtain ⟨i, rfl⟩ := hA; obtain ⟨j, rfl⟩ := hB
  exact hc i j fun h ↦ hAB (congrArg (diskEmb c hc) h)

/-- Concrete positive witness for Hadwiger's theorem: three closed disks of radius `1 / 4`
centered at `(0, 0)`, `(1, 0)`, and `(2, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def threeDisksCollinear : Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
  diskFam collinearCenter collinearCenter_disjoint

/-- Membership criterion for `Convex.threeDisksCollinear`. -/
@[simp, grind =]
theorem mem_threeDisksCollinear {A : Set (EuclideanSpace ℝ (Fin 2))} :
    A ∈ threeDisksCollinear ↔
      A = Metric.closedBall (WithLp.toLp 2 ![0, 0]) (1 / 4) ∨
        A = Metric.closedBall (WithLp.toLp 2 ![1, 0]) (1 / 4) ∨
        A = Metric.closedBall (WithLp.toLp 2 ![2, 0]) (1 / 4) :=
  mem_diskFam

/-- Explicit set characterization of `Convex.threeDisksCollinear`. -/
theorem threeDisksCollinear_def :
    (threeDisksCollinear : Set (Set (EuclideanSpace ℝ (Fin 2)))) =
      { Metric.closedBall (WithLp.toLp 2 ![0, 0]) (1 / 4),
        Metric.closedBall (WithLp.toLp 2 ![1, 0]) (1 / 4),
        Metric.closedBall (WithLp.toLp 2 ![2, 0]) (1 / 4) } := by
  ext A; rw [Finset.mem_coe, mem_threeDisksCollinear]; simp

/-- Every disk in `Convex.threeDisksCollinear` is nonempty. -/
theorem threeDisksCollinear_nonempty : ∀ A ∈ threeDisksCollinear, A.Nonempty :=
  diskFam_nonempty collinearCenter_disjoint

/-- Every disk in `Convex.threeDisksCollinear` is convex. -/
theorem threeDisksCollinear_convex : ∀ A ∈ threeDisksCollinear, Convex ℝ A :=
  diskFam_convex collinearCenter_disjoint

/-- The disks in `Convex.threeDisksCollinear` are pairwise disjoint. -/
theorem threeDisksCollinear_pairwise_disjoint :
    (threeDisksCollinear : Set (Set (EuclideanSpace ℝ (Fin 2)))).Pairwise Disjoint :=
  diskFam_pairwise_disjoint collinearCenter_disjoint

/-- `Convex.threeDisksCollinear` admits a `1`-dimensional affine line transversal (the horizontal
axis through `(0, 0)` and `(1, 0)`). -/
theorem threeDisksCollinear_hasTransversal :
    AffineSubspace.HasTransversal ℝ 1
      (threeDisksCollinear : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap c₀ c₁
  have hc₀₁ : c₀ ≠ c₁ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [c₀, c₁] at h0
  have hγ_inj : Function.Injective γ := AffineMap.lineMap_injective ℝ hc₀₁
  have hdir : Module.finrank ℝ γ.range.direction = 1 := by
    rw [γ.direction_range_eq_range_linear,
      LinearMap.finrank_range_of_inj (γ.linear_injective_iff.mpr hγ_inj), Module.finrank_self]
  rw [AffineSubspace.hasTransversal_iff]
  refine ⟨γ.range, AffineSubspace.isTransversal_iff_of_finite.mpr
    ⟨⟨γ 0, γ.mem_range_self 0⟩, hdir, fun A hA ↦ ?_⟩⟩
  rw [Finset.mem_coe, mem_threeDisksCollinear] at hA
  rcases hA with rfl | rfl | rfl
  · exact ⟨γ 0, γ.mem_range_self 0, by simp [γ, c₀]⟩
  · exact ⟨γ 1, γ.mem_range_self 1, by simp [γ, c₁]⟩
  · refine ⟨γ 2, γ.mem_range_self 2, ?_⟩
    have hγ2 : γ 2 = WithLp.toLp 2 ![2, 0] := by
      ext i; fin_cases i <;> norm_num [γ, AffineMap.lineMap_apply_module, c₀, c₁]
    rw [hγ2]; exact Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4)

/-- Concrete negative witness for Hadwiger's theorem: three closed disks of radius `1 / 4`
centered at the triangle vertices `(0, 0)`, `(4, 0)`, and `(2, 4)` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def threeDisksTriangle : Finset (Set (EuclideanSpace ℝ (Fin 2))) :=
  diskFam triangleCenter triangleCenter_disjoint

/-- Membership criterion for `Convex.threeDisksTriangle`. -/
@[simp, grind =]
theorem mem_threeDisksTriangle {A : Set (EuclideanSpace ℝ (Fin 2))} :
    A ∈ threeDisksTriangle ↔
      A = Metric.closedBall (WithLp.toLp 2 ![0, 0]) (1 / 4) ∨
        A = Metric.closedBall (WithLp.toLp 2 ![4, 0]) (1 / 4) ∨
        A = Metric.closedBall (WithLp.toLp 2 ![2, 4]) (1 / 4) :=
  mem_diskFam

/-- Explicit set characterization of `Convex.threeDisksTriangle`. -/
theorem threeDisksTriangle_def :
    (threeDisksTriangle : Set (Set (EuclideanSpace ℝ (Fin 2)))) =
      { Metric.closedBall (WithLp.toLp 2 ![0, 0]) (1 / 4),
        Metric.closedBall (WithLp.toLp 2 ![4, 0]) (1 / 4),
        Metric.closedBall (WithLp.toLp 2 ![2, 4]) (1 / 4) } := by
  ext A; rw [Finset.mem_coe, mem_threeDisksTriangle]; simp

/-- Every disk in `Convex.threeDisksTriangle` is nonempty. -/
theorem threeDisksTriangle_nonempty : ∀ A ∈ threeDisksTriangle, A.Nonempty :=
  diskFam_nonempty triangleCenter_disjoint

/-- Every disk in `Convex.threeDisksTriangle` is convex. -/
theorem threeDisksTriangle_convex : ∀ A ∈ threeDisksTriangle, Convex ℝ A :=
  diskFam_convex triangleCenter_disjoint

/-- The disks in `Convex.threeDisksTriangle` are pairwise disjoint. -/
theorem threeDisksTriangle_pairwise_disjoint :
    (threeDisksTriangle : Set (Set (EuclideanSpace ℝ (Fin 2)))).Pairwise Disjoint :=
  diskFam_pairwise_disjoint triangleCenter_disjoint

private lemma coord_bound_of_mem_closedBall {x c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hx : x ∈ Metric.closedBall c r) (i : Fin 2) : c i - r ≤ x i ∧ x i ≤ c i + r := by
  have hle := PiLp.norm_apply_le (x - c) i
  rw [← dist_eq_norm] at hle
  have hbounds := abs_le.mp (hle.trans (Metric.mem_closedBall.mp hx))
  rw [PiLp.sub_apply] at hbounds; constructor <;> linarith

private lemma not_mem_segment_triangle_case {x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ Metric.closedBall (triangleCenter 0) (1 / 4 : ℝ))
    (hx₁ : x₁ ∈ Metric.closedBall (triangleCenter 1) (1 / 4 : ℝ))
    (hx₂ : x₂ ∈ Metric.closedBall (triangleCenter 2) (1 / 4 : ℝ)) :
    x₀ ∉ segment ℝ x₁ x₂ ∧ x₁ ∉ segment ℝ x₀ x₂ ∧ x₂ ∉ segment ℝ x₀ x₁ := by
  have hx₀0 := coord_bound_of_mem_closedBall hx₀ 0
  have hx₁0 := coord_bound_of_mem_closedBall hx₁ 0
  have hx₂0 := coord_bound_of_mem_closedBall hx₂ 0
  have hx₀1 := coord_bound_of_mem_closedBall hx₀ 1
  have hx₁1 := coord_bound_of_mem_closedBall hx₁ 1
  have hx₂1 := coord_bound_of_mem_closedBall hx₂ 1
  norm_num [triangleCenter] at hx₀0 hx₁0 hx₂0 hx₀1 hx₁1 hx₂1
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨a, b, ha, hb, hab, heq⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0; nlinarith
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0; nlinarith
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1; nlinarith

private lemma not_hasOrderedLineTransversal_triangle {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ AffineSubspace.HasOrderedLineTransversal
      (diskEmb triangleCenter triangleCenter_disjoint i)
      (diskEmb triangleCenter triangleCenter_disjoint j)
      (diskEmb triangleCenter triangleCenter_disjoint k) := by
  intro htrans
  obtain ⟨_, _, p₁, ⟨-, hp₁⟩, p₂, ⟨-, hp₂⟩, p₃, ⟨-, hp₃⟩, hp₂_seg⟩ :=
    (AffineSubspace.hasOrderedLineTransversal_iff_segment
      (triangleCenter_disjoint i k hik)).mp htrans
  dsimp only [diskEmb] at hp₁ hp₂ hp₃
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals try exact absurd rfl hij
  all_goals try exact absurd rfl hjk
  all_goals try exact absurd rfl hik
  · exact (not_mem_segment_triangle_case hp₁ hp₂ hp₃).2.1 hp₂_seg
  · exact (not_mem_segment_triangle_case hp₁ hp₃ hp₂).2.2 hp₂_seg
  · exact (not_mem_segment_triangle_case hp₂ hp₁ hp₃).1 hp₂_seg
  · exact (not_mem_segment_triangle_case hp₃ hp₁ hp₂).2.2 (segment_symm ℝ p₁ p₃ ▸ hp₂_seg)
  · exact (not_mem_segment_triangle_case hp₂ hp₃ hp₁).1 (segment_symm ℝ p₁ p₃ ▸ hp₂_seg)
  · exact (not_mem_segment_triangle_case hp₃ hp₂ hp₁).2.1 (segment_symm ℝ p₁ p₃ ▸ hp₂_seg)

/-- `Convex.threeDisksTriangle` admits no `1`-dimensional affine line transversal. -/
theorem threeDisksTriangle_not_hasTransversal :
    ¬ AffineSubspace.HasTransversal ℝ 1
      (threeDisksTriangle : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro htrans
  obtain ⟨ord, hord⟩ := (hadwiger_line_transversal threeDisksTriangle_nonempty
    threeDisksTriangle_convex threeDisksTriangle_pairwise_disjoint).mp htrans
  let d : Fin 3 → ↥threeDisksTriangle := fun i ↦
    ⟨diskEmb triangleCenter triangleCenter_disjoint i, by simp [threeDisksTriangle, diskFam]⟩
  have hd_inj : Function.Injective d := fun i j h ↦
    (diskEmb triangleCenter triangleCenter_disjoint).inj' (congrArg Subtype.val h)
  have hbad : ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
      ord.lt (d i) (d j) → ord.lt (d j) (d k) → False :=
    fun i j k hij hjk hik h₁ h₂ ↦
      not_hasOrderedLineTransversal_triangle hij hjk hik (hord _ _ _ h₁ h₂)
  rcases @lt_or_gt_of_ne _ ord _ _ (hd_inj.ne (by decide : (0 : Fin 3) ≠ 1)) with h01 | h10 <;>
    rcases @lt_or_gt_of_ne _ ord _ _ (hd_inj.ne (by decide : (1 : Fin 3) ≠ 2)) with h12 | h21 <;>
    rcases @lt_or_gt_of_ne _ ord _ _ (hd_inj.ne (by decide : (0 : Fin 3) ≠ 2)) with h02 | h20
  · exact hbad 0 1 2 (by decide) (by decide) (by decide) h01 h12
  · exact hbad 0 1 2 (by decide) (by decide) (by decide) h01 h12
  · exact hbad 0 2 1 (by decide) (by decide) (by decide) h02 h21
  · exact hbad 2 0 1 (by decide) (by decide) (by decide) h20 h01
  · exact hbad 1 0 2 (by decide) (by decide) (by decide) h10 h02
  · exact hbad 1 2 0 (by decide) (by decide) (by decide) h12 h20
  · exact hbad 2 1 0 (by decide) (by decide) (by decide) h21 h10
  · exact hbad 2 1 0 (by decide) (by decide) (by decide) h21 h10

end DiskWitnesses

end Convex
