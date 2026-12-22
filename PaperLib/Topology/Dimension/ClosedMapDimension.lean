module

public import PaperLib.Topology.Dimension.InfiniteDimension

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.LocalDimension
import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.Hyperspace.ExactFiniteSubset
import Mathlib.Topology.UrysohnsLemma

/-!
# Closed Mappings, Ostrand Decomposition, and Product Dimension

Foundational dimension theory for metrizable and completely normal spaces (Engelking, *Theory of
Dimensions*, Theorems 3.1.15, 3.3.10, 4.1.17, and 4.1.21):
1. **Ultraparacompactness and the zero-dimensional Hurewicz theorem**: every open cover of a
   zero-dimensional metrizable space admits a pairwise disjoint clopen refinement, and any
   continuous closed map $f : X \to Y$ with finite fibers from a normal space $X$ to a
   zero-dimensional metrizable space $Y$ forces $\dim X \le 0$.
2. **Finite zero-dimensional union and Ostrand decomposition**: in a completely normal space, a
   finite union of $n + 1$ zero-dimensional subspaces has covering dimension at most $n$;
   conversely, every metrizable space $Y$ with $\dim Y \le n$ decomposes into $n + 1$
   zero-dimensional subspaces (via Dowker's locally finite order-$\le n$ open refinement theorem
   on metrizable spaces).
3. **Hurewicz dimension-lowering mapping theorem**: if $f : X \to Y$ is a continuous closed map
   with finite fibers from a completely normal space $X$ to a metrizable space $Y$, then
   $\dim X \le \dim Y$.
4. **Metrizable finite product dimension and strong countable-dimensionality**: on metrizable
   spaces, $\dim(X \times Y) \le \dim X + \dim Y$ and $\dim(X^k) \le k \cdot \dim X$;
   furthermore, strong countable-dimensionality is preserved by locally finite closed covers and
   by finite powers of metrizable spaces.

## Main declarations

- `exists_pairwiseDisjoint_isClopen_refinement_of_metrizable`: every open cover of a
  zero-dimensional metrizable space admits a pairwise disjoint clopen refinement.
- `HasCoveringDimLE.of_isClosedMap_finite_fibers_zero`: zero-dimensional Hurewicz theorem for
  closed maps with finite fibers.
- `HasCoveringDimLE.of_fin_iUnion_zero_of_completelyNormal`: finite union of $n + 1$
  zero-dimensional subspaces in a completely normal space has covering dimension $\le n$.
- `HasCoveringDimLE.exists_iUnion_hasCoveringDimLE_zero_of_metrizable`: Ostrand's decomposition of
  a metrizable space of covering dimension $\le n$ into $n + 1$ zero-dimensional subspaces.
- `HasCoveringDimLE.of_isClosedMap_finite_fibers`, `coveringDim_le_of_isClosedMap_finite_fibers`:
  Hurewicz's dimension-lowering mapping theorem for closed maps with finite fibers.
- `HasCoveringDimLE.prod_of_metrizable`, `HasCoveringDimLE.pi_of_metrizable`,
  `coveringDim_fun_le_of_metrizable`: finite product and finite power dimension bounds on
  metrizable spaces.
- `LocallyFinite.isStronglyCountableDim_of_isClosed_cover`,
  `IsStronglyCountableDim.pi_of_metrizable`: locally finite closed sum theorem and finite power
  preservation for strong countable-dimensionality.

## References

* Arkady Leiderman, Vesko Valov, *On densely defined linear continuous operators between
  function spaces*, arXiv:2609.37271 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology TopologicalSpace

universe u v

/-! ### Part 1: Ultraparacompactness and the Zero-Dimensional Hurewicz Theorem -/

section ZeroDimHurewicz

/-- Every open cover of a zero-dimensional metrizable space admits a pairwise disjoint clopen
refinement covering the space. -/
theorem exists_pairwiseDisjoint_isClopen_refinement_of_metrizable
    {Y : Type u} {ι : Type v} [TopologicalSpace Y] [MetrizableSpace Y]
    (hY : HasCoveringDimLE Y 0) {U : ι → Set Y} (hU_open : ∀ i, IsOpen (U i))
    (hU_cov : (⋃ i, U i) = Set.univ) :
    ∃ (κ : Type v) (V : κ → Set Y),
      (∀ a, IsClopen (V a)) ∧
      Pairwise (Disjoint on V) ∧
      (∀ a, ∃ i, V a ⊆ U i) ∧
      (⋃ a, V a) = Set.univ := by
  obtain ⟨W, hWo, hWc, hWlf, hWU⟩ := _root_.precise_refinement U hU_open hU_cov
  obtain ⟨G, -, -, hGc, -, hGcl⟩ :=
    exists_pointFinite_open_closure_subset hWo hWlf.pointFinite hWc
  have hUltra : UltranormalSpace Y := hasCoveringDimLE_zero_iff_ultranormalSpace.mp hY
  have hC_ex : ∀ i : ι, ∃ C : Set Y, IsClopen C ∧ closure (G i) ⊆ C ∧ C ⊆ W i := fun i ↦ by
    obtain ⟨C, hC_clopen, hGC, hCW⟩ := ultranormalSpace_iff.mp hUltra isClosed_closure
      (hWo i).isClosed_compl (disjoint_compl_right.mono_left (hGcl i))
    exact ⟨C, hC_clopen, hGC, fun y hyC ↦ by
      by_contra hyW
      exact Set.disjoint_left.mp hCW hyC hyW⟩
  choose C hC_clopen hGC hCW using hC_ex
  have hClf : LocallyFinite C := hWlf.subset hCW
  have hwo : IsWellOrder ι WellOrderingRel := WellOrderingRel.isWellOrder
  let P : ι → Set Y := fun i ↦ ⋃ (j : ι) (_ : WellOrderingRel j i), C j
  have hP_clopen : ∀ i : ι, IsClopen (P i) := fun i ↦ by
    refine ⟨?_, isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (hC_clopen j).isOpen⟩
    have hP_eq : P i = ⋃ p : {j : ι // WellOrderingRel j i}, C p.val := by
      ext y
      simp [P]
    rw [hP_eq]
    exact (hClf.comp_injective Subtype.val_injective).isClosed_iUnion
      fun p ↦ (hC_clopen p.val).isClosed
  let V : ι → Set Y := fun i ↦ C i \ P i
  refine ⟨ι, V, fun i ↦ (hC_clopen i).diff (hP_clopen i), ?_,
    fun i ↦ ⟨i, sdiff_subset.trans ((hCW i).trans (hWU i))⟩, ?_⟩
  · intro i j hij
    rcases trichotomous_of WellOrderingRel i j with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun y hyi hyj ↦
        hyj.2 (mem_iUnion₂.mpr ⟨i, hlt, hyi.1⟩)
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun y hyi hyj ↦
        hyi.2 (mem_iUnion₂.mpr ⟨j, hgt, hyj.1⟩)
  · refine eq_univ_of_forall fun y ↦ ?_
    let S : Set ι := {i : ι | y ∈ C i}
    have hS_ne : S.Nonempty := by
      obtain ⟨i, hyG⟩ := mem_iUnion.mp (hGc ▸ mem_univ y)
      exact ⟨i, hGC i (subset_closure hyG)⟩
    let i₀ : ι := WellFounded.min hwo.wf S hS_ne
    have hyi₀ : y ∈ C i₀ := WellFounded.min_mem hwo.wf S hS_ne
    refine mem_iUnion.mpr ⟨i₀, hyi₀, fun hyP ↦ ?_⟩
    obtain ⟨j, hjlt, hyj⟩ := mem_iUnion₂.mp hyP
    exact WellFounded.not_lt_min hwo.wf S hyj hjlt

private lemma exists_closed_nhd_stable_of_finite
    {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {F K U₀ : Set X} (hF_closed : IsClosed F) (hF_fin : F.Finite)
    (hK_closed : IsClosed K) (hKF : K ⊆ F) (hKU : K ⊆ U₀) (hU₀ : IsOpen U₀) :
    ∃ O₁ : Set X, IsOpen O₁ ∧ K ⊆ O₁ ∧ closure O₁ ⊆ U₀ ∧ F \ O₁ ⊆ (closure O₁)ᶜ := by
  suffices h : ∀ m : ℕ, ∀ K' : Set X, IsClosed K' → K' ⊆ F → K' ⊆ U₀ →
      F.ncard - K'.ncard ≤ m →
      ∃ O₁ : Set X, IsOpen O₁ ∧ K' ⊆ O₁ ∧ closure O₁ ⊆ U₀ ∧ F \ O₁ ⊆ (closure O₁)ᶜ from
    h (F.ncard - K.ncard) K hK_closed hKF hKU le_rfl
  intro m
  induction m with
  | zero =>
    intro K' hK'_closed hK'F hK'U hm
    obtain ⟨O₁, hO₁, hK'O₁, hclO₁⟩ := normal_exists_closure_subset hK'_closed hU₀ hK'U
    have hK'eq : K' = F := Set.eq_of_subset_of_ncard_le hK'F (by omega) hF_fin
    exact ⟨O₁, hO₁, hK'O₁, hclO₁, fun _ hx _ ↦ hx.2 (hK'O₁ (hK'eq.symm ▸ hx.1))⟩
  | succ m ih =>
    intro K' hK'_closed hK'F hK'U hm
    obtain ⟨O₁, hO₁, hK'O₁, hclO₁⟩ := normal_exists_closure_subset hK'_closed hU₀ hK'U
    by_cases hstab : F ∩ closure O₁ ⊆ O₁
    · exact ⟨O₁, hO₁, hK'O₁, hclO₁, fun _ hx hxcl ↦ hx.2 (hstab ⟨hx.1, hxcl⟩)⟩
    · rw [not_subset] at hstab
      obtain ⟨y, ⟨hyF, hycl⟩, hyO₁⟩ := hstab
      let K'' : Set X := F ∩ closure O₁
      have hK''F : K'' ⊆ F := inter_subset_left
      have hK'K'' : K' ⊆ K'' := subset_inter hK'F (hK'O₁.trans subset_closure)
      have hlt : K'.ncard < K''.ncard := Set.ncard_lt_ncard
        ⟨hK'K'', fun hsub ↦ hyO₁ (hK'O₁ (hsub ⟨hyF, hycl⟩))⟩ (hF_fin.subset hK''F)
      obtain ⟨O₂, hO₂, hK''O₂, hclO₂, hF'O₂⟩ :=
        ih K'' (hF_closed.inter isClosed_closure) hK''F (inter_subset_right.trans hclO₁) (by omega)
      exact ⟨O₂, hO₂, hK'K''.trans hK''O₂, hclO₂, hF'O₂⟩

private lemma exists_pairwiseDisjoint_isOpen_cover_of_finite_isClosed
    {X : Type*} [TopologicalSpace X] [NormalSpace X] {k : ℕ}
    {F : Set X} (hF_closed : IsClosed F) (hF_fin : F.Finite)
    {U : Fin k → Set X} (hU_open : ∀ i, IsOpen (U i)) (hFU : F ⊆ ⋃ i, U i) :
    ∃ G : Fin k → Set X,
      (∀ i, IsOpen (G i)) ∧
      Pairwise (Disjoint on G) ∧
      (∀ i, G i ⊆ U i) ∧
      F ⊆ ⋃ i, G i := by
  induction k generalizing F with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ hxF ↦ by
      obtain ⟨i, _⟩ := mem_iUnion.mp (hFU hxF); exact i.elim0⟩
  | succ k ih =>
    let K : Set X := F ∩ (⋃ j : Fin k, U j.succ)ᶜ
    have hK_closed : IsClosed K :=
      hF_closed.inter (isOpen_iUnion fun j : Fin k ↦ hU_open j.succ).isClosed_compl
    have hKU₀ : K ⊆ U 0 := fun x hxK ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hFU hxK.1)
      exact Fin.cases id (fun j hxj ↦ False.elim (hxK.2 (mem_iUnion.mpr ⟨j, hxj⟩))) i hxi
    obtain ⟨O₁, hO₁, hKO₁, hclO₁, hF'O₂⟩ := exists_closed_nhd_stable_of_finite
      hF_closed hF_fin hK_closed inter_subset_left hKU₀ (hU_open 0)
    let O₂ : Set X := (closure O₁)ᶜ
    have hO₁O₂ : Disjoint O₁ O₂ :=
      Set.disjoint_left.mpr fun _ hxO₁ hxO₂ ↦ hxO₂ (subset_closure hxO₁)
    let F' : Set X := F \ O₁
    have hF'U : F' ⊆ ⋃ j : Fin k, U j.succ := fun _ hxF' ↦
      by_contra fun hnot ↦ hxF'.2 (hKO₁ ⟨hxF'.1, hnot⟩)
    obtain ⟨G_tail, hG_open, hG_disj, hG_sub, hF'G⟩ :=
      ih (hF_closed.sdiff hO₁) hF_fin.sdiff (fun j ↦ hU_open j.succ) hF'U
    refine ⟨Fin.cases O₁ (fun j ↦ O₂ ∩ G_tail j),
      fun i ↦ Fin.cases hO₁ (fun j ↦ isClosed_closure.isOpen_compl.inter (hG_open j)) i,
      ?_, ?_, fun x hxF ↦ ?_⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact Fin.cases (fun h ↦ absurd rfl h) (fun _ _ ↦ hO₁O₂.mono_right inter_subset_left) j
      · refine Fin.cases (fun _ ↦ hO₁O₂.symm.mono_left inter_subset_left) (fun j' hij' ↦ ?_) j
        exact (hG_disj fun h ↦ hij' (congrArg Fin.succ h)).mono
          inter_subset_right inter_subset_right
    · exact fun i ↦ Fin.cases (subset_closure.trans hclO₁)
        (fun j ↦ inter_subset_right.trans (hG_sub j)) i
    · by_cases hxO₁ : x ∈ O₁
      · exact mem_iUnion.mpr ⟨0, hxO₁⟩
      · obtain ⟨j, hxj⟩ := mem_iUnion.mp (hF'G ⟨hxF, hxO₁⟩)
        exact mem_iUnion.mpr ⟨j.succ, hF'O₂ ⟨hxF, hxO₁⟩, hxj⟩

/-- **Zero-dimensional Hurewicz mapping theorem** (Engelking, *Theory of Dimensions*,
Theorem 3.3.10 for $n = 0$): if $f : X \to Y$ is a continuous closed map with finite fibers
from a normal space $X$ to a zero-dimensional metrizable space $Y$, then $\dim X \le 0$. -/
theorem HasCoveringDimLE.of_isClosedMap_finite_fibers_zero
    {X Y : Type*} [TopologicalSpace X] [NormalSpace X] [TopologicalSpace Y] [MetrizableSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_closed : IsClosedMap f)
    (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite) (hY : HasCoveringDimLE Y 0) :
    HasCoveringDimLE X 0 := by
  change HasCoveringDimLT X 1
  rw [hasCoveringDimLT_iff]
  intro k U hU_open hU_cov
  choose G hG_open hG_disj hG_sub hFG using fun y : Y ↦
    exists_pairwiseDisjoint_isOpen_cover_of_finite_isClosed
      (isClosed_singleton.preimage hf_cont) (hf_fin y) hU_open (hU_cov ▸ subset_univ _)
  let O : Y → Set X := fun y ↦ ⋃ i, G y i
  let N : Y → Set Y := fun y ↦ (f '' (O y)ᶜ)ᶜ
  obtain ⟨κ, V, hV_clopen, hV_disj, hV_ref, hV_cov⟩ :=
    exists_pairwiseDisjoint_isClopen_refinement_of_metrizable hY
      (fun y ↦ (hf_closed (O y)ᶜ (isOpen_iUnion (hG_open y)).isClosed_compl).isOpen_compl)
      (eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨y, fun ⟨_, hxO, hxy⟩ ↦ hxO (hFG y hxy)⟩)
  choose y_of hy_of using hV_ref
  refine ⟨fun i ↦ ⋃ a : κ, f ⁻¹' (V a) ∩ G (y_of a) i,
    fun i ↦ isOpen_iUnion fun a ↦
      ((hV_clopen a).isOpen.preimage hf_cont).inter (hG_open (y_of a) i),
    fun i ↦ iUnion_subset fun a ↦ inter_subset_right.trans (hG_sub (y_of a) i),
    eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.mp (hV_cov ▸ mem_univ (f x))
    have hxO : x ∈ O (y_of a) := by_contra fun hxO ↦ hy_of a ha ⟨x, hxO, rfl⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxO
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨a, ha, hxi⟩⟩
  · refine (Set.ncard_le_one (toFinite _)).mpr fun i hi j hj ↦ ?_
    obtain ⟨a, ha, hxi⟩ := mem_iUnion.mp hi
    obtain ⟨b, hb, hxj⟩ := mem_iUnion.mp hj
    obtain rfl : a = b := by_contra fun hab ↦ Set.disjoint_left.mp (hV_disj hab) ha hb
    exact by_contra fun hij ↦ Set.disjoint_left.mp (hG_disj (y_of a) hij) hxi hxj

end ZeroDimHurewicz

/-! ### Part 2: Finite Zero-Dimensional Union and Ostrand Decomposition -/

section OstrandDecomposition

private lemma exists_pairwiseDisjoint_isOpen_superset_in_completelyNormal
    {X : Type*} [TopologicalSpace X] [CompletelyNormalSpace X] {B : Set X} {k : ℕ}
    {R : Fin k → Set B} (hR_open : ∀ i, IsOpen (R i)) (hR_disj : Pairwise (Disjoint on R)) :
    ∃ S : Fin k → Set X, (∀ i, IsOpen (S i)) ∧ Pairwise (Disjoint on S) ∧
      ∀ i, R i ⊆ Subtype.val ⁻¹' (S i) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨S_tail, hS_open, hS_disj, hRS_tail⟩ :=
      ih (fun j ↦ hR_open j.succ) (fun i j hij ↦ hR_disj (Fin.succ_inj.ne.mpr hij))
    let A₀ : Set X := (Subtype.val : B → X) '' R 0
    let B₀ : Set X := (Subtype.val : B → X) '' (⋃ j : Fin k, R j.succ)
    have hsep1 : Disjoint (closure A₀) B₀ := Set.disjoint_left.mpr fun _ hxA hxB ↦ by
      rcases hxB with ⟨b, hbU, rfl⟩
      have hb_cl : b ∈ closure (R 0) :=
        IsInducing.subtypeVal.closure_eq_preimage_closure_image (R 0) ▸ hxA
      obtain ⟨j, hbj⟩ := mem_iUnion.mp hbU
      exact ((hR_open j.succ).isClosed_compl.closure_subset_iff.mpr
        (hR_disj (Fin.succ_ne_zero j).symm).subset_compl_right hb_cl) hbj
    have hsep2 : Disjoint A₀ (closure B₀) := Set.disjoint_left.mpr fun _ hxA hxB ↦ by
      rcases hxA with ⟨b, hb0, rfl⟩
      have hb_cl : b ∈ closure (⋃ j : Fin k, R j.succ) :=
        IsInducing.subtypeVal.closure_eq_preimage_closure_image (⋃ j : Fin k, R j.succ) ▸ hxB
      exact ((hR_open 0).isClosed_compl.closure_subset_iff.mpr
        (disjoint_iUnion_left.mpr fun j ↦ hR_disj (Fin.succ_ne_zero j)).subset_compl_right
        hb_cl) hb0
    obtain ⟨P₀_nhds, hP₀_nhds, Q₀_nhds, hQ₀_nhds, hPQ_disj⟩ :=
      Filter.disjoint_iff.mp (completely_normal hsep1 hsep2)
    obtain ⟨P₀, hP₀o, hA₀P₀, hPP₀⟩ := mem_nhdsSet_iff_exists.mp hP₀_nhds
    obtain ⟨Q₀, hQ₀o, hB₀Q₀, hQQ₀⟩ := mem_nhdsSet_iff_exists.mp hQ₀_nhds
    have hPQ₀ : Disjoint P₀ Q₀ := hPQ_disj.mono hPP₀ hQQ₀
    refine ⟨Fin.cases P₀ (fun j ↦ Q₀ ∩ S_tail j),
      fun i ↦ Fin.cases hP₀o (fun j ↦ hQ₀o.inter (hS_open j)) i, ?_, ?_⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact Fin.cases (fun h ↦ absurd rfl h) (fun _ _ ↦ hPQ₀.mono_right inter_subset_left) j
      · refine Fin.cases (fun _ ↦ hPQ₀.symm.mono_left inter_subset_left) (fun j' hij' ↦ ?_) j
        exact (hS_disj fun h ↦ hij' (congrArg Fin.succ h)).mono
          inter_subset_right inter_subset_right
    · exact fun i ↦ Fin.cases (fun b hb ↦ hA₀P₀ ⟨b, hb, rfl⟩)
        (fun j b hb ↦ ⟨hB₀Q₀ ⟨b, mem_iUnion.mpr ⟨j, hb⟩, rfl⟩, hRS_tail j hb⟩) i

private lemma hasCoveringDimLE_union_zero_of_completelyNormal
    {X : Type*} [TopologicalSpace X] [CompletelyNormalSpace X]
    {A B : Set X} (hAB_cov : A ∪ B = Set.univ) {n : ℕ}
    (hA_dim : HasCoveringDimLE A n) (hB_dim : HasCoveringDimLE B 0) :
    HasCoveringDimLE X (n + 1) := by
  change HasCoveringDimLT X (n + 2)
  rw [hasCoveringDimLT_iff]
  intro k U hU_open hU_cov
  obtain ⟨R, hR_open, hR_sub, hR_cov, hR_card⟩ := (hB_dim : HasCoveringDimLT B 1) k
    (fun i ↦ Subtype.val ⁻¹' U i) (fun i ↦ (hU_open i).preimage continuous_subtypeVal)
    (eq_univ_of_forall fun b ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hU_cov ▸ mem_univ b.val); exact mem_iUnion.mpr ⟨i, hi⟩)
  have hR_disj : Pairwise (Disjoint on R) := fun i j hij ↦
    Set.disjoint_left.mpr fun b hbi hbj ↦ by
      have hsub : ({i, j} : Set (Fin k)) ⊆ {r : Fin k | b ∈ R r} := fun r hr ↦ by
        rcases hr with rfl | rfl <;> assumption
      have h2 : (2 : ℕ) ≤ {r : Fin k | b ∈ R r}.ncard := by
        simpa [hij] using Set.ncard_le_ncard hsub (toFinite _)
      have h1 := hR_card b; omega
  obtain ⟨S₀, hS₀_open, hS₀_disj, hRS₀⟩ :=
    exists_pairwiseDisjoint_isOpen_superset_in_completelyNormal hR_open hR_disj
  let S : Fin k → Set X := fun i ↦ S₀ i ∩ U i
  have hS_open : ∀ i, IsOpen (S i) := fun i ↦ (hS₀_open i).inter (hU_open i)
  have hS_disj : Pairwise (Disjoint on S) := fun _ _ hij ↦
    (hS₀_disj hij).mono inter_subset_left inter_subset_left
  have hBS : B ⊆ ⋃ i, S i := fun x hxB ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hR_cov ▸ mem_univ (⟨x, hxB⟩ : B))
    exact mem_iUnion.mpr ⟨i, hRS₀ i hxi, hR_sub i hxi⟩
  let F : Set X := (⋃ i, S i)ᶜ
  have hF_closed : IsClosed F := (isOpen_iUnion hS_open).isClosed_compl
  have hFA : F ⊆ A := fun x hxF ↦
    ((mem_union x A B).mp (hAB_cov ▸ mem_univ x)).resolve_right fun hxB ↦ hxF (hBS hxB)
  let F_A : Set A := (Subtype.val : A → X) ⁻¹' F
  have hFA_closed : IsClosed F_A := hF_closed.preimage continuous_subtypeVal
  obtain ⟨V_A, hVA_open, hVA_sub, hVA_cov, hVA_card, -⟩ :=
    hFA_closed.exists_open_shrinking_on_subset
      (hFA_closed.hasCoveringDimLT (hA_dim : HasCoveringDimLT A (n + 1)))
      (fun i ↦ Subtype.val ⁻¹' U i) (fun i ↦ (hU_open i).preimage continuous_subtypeVal)
      (eq_univ_of_forall fun a ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hU_cov ▸ mem_univ a.val); exact mem_iUnion.mpr ⟨i, hi⟩)
  have hW₀_ex : ∀ i : Fin k, ∃ W₀ : Set X,
      IsOpen W₀ ∧ W₀ ⊆ U i ∧ (Subtype.val : A → X) ⁻¹' W₀ = V_A i := fun i ↦ by
    obtain ⟨O, hOo, hOV⟩ := isOpen_induced_iff.mp (hVA_open i)
    refine ⟨O ∩ U i, hOo.inter (hU_open i), inter_subset_right, ?_⟩
    ext a; simp only [mem_preimage, mem_inter_iff]
    exact ⟨fun h ↦ (Set.ext_iff.mp hOV a).mp h.1,
      fun ha ↦ ⟨(Set.ext_iff.mp hOV a).mpr ha, hVA_sub i ha⟩⟩
  choose W₀ hW₀_open hW₀_U hW₀_A using hW₀_ex
  have hFW₀ : F ⊆ ⋃ i, W₀ i := fun x hxF ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVA_cov ▸ mem_univ (⟨x, hFA hxF⟩ : A))
    exact mem_iUnion.mpr ⟨i, (Set.ext_iff.mp (hW₀_A i) ⟨x, hFA hxF⟩).mpr hxi⟩
  obtain ⟨G_F, -, -, hGF_cov, -, hGF_cl⟩ := exists_pointFinite_open_closure_subset
    (fun i : Fin k ↦ (hW₀_open i).preimage continuous_subtypeVal) (pointFinite_of_finite _)
    (eq_univ_of_forall fun z ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hFW₀ z.property); exact mem_iUnion.mpr ⟨i, hi⟩)
  let C : Fin k → Set X := fun i ↦ (Subtype.val : F → X) '' closure (G_F i)
  have hC_card : ∀ x : X, {i : Fin k | x ∈ C i}.ncard ≤ n + 1 := fun x ↦ by
    by_cases hxF : x ∈ F
    · have hsub : {i : Fin k | x ∈ C i} ⊆ {i : Fin k | (⟨x, hFA hxF⟩ : A) ∈ V_A i} := by
        rintro i ⟨z, hz, hzx⟩; obtain rfl : z = ⟨x, hxF⟩ := Subtype.ext hzx
        exact (Set.ext_iff.mp (hW₀_A i) ⟨x, hFA hxF⟩).mp (hGF_cl i hz)
      exact (Set.ncard_le_ncard hsub (toFinite _)).trans
        (hVA_card ⟨x, hFA hxF⟩ (show (⟨x, hFA hxF⟩ : A) ∈ F_A from hxF))
    · have hempty : {i : Fin k | x ∈ C i} = ∅ := eq_empty_of_forall_notMem fun i ⟨z, _, hzx⟩ ↦
        hxF (hzx ▸ z.property)
      simp [hempty]
  obtain ⟨H, hH_open, hCH, hHU, -, hH_card⟩ := exists_open_swelling_of_isClosed
    (fun i ↦ hF_closed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure)
    hU_open (fun i _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hW₀_U i (hGF_cl i hz)) hC_card
  let Z : Fin k → Set X := fun i ↦ H i ∪ S i
  refine ⟨Z, fun i ↦ (hH_open i).union (hS_open i),
    fun i ↦ union_subset (subset_closure.trans (hHU i)) inter_subset_right,
    eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxF : x ∈ F
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hGF_cov ▸ mem_univ (⟨x, hxF⟩ : F))
      exact mem_iUnion.mpr ⟨i, Or.inl (hCH i ⟨⟨x, hxF⟩, subset_closure hxi, rfl⟩)⟩
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (not_not.mp hxF : x ∈ ⋃ i, S i)
      exact mem_iUnion.mpr ⟨i, Or.inr hxi⟩
  · have hS_card : {i : Fin k | x ∈ S i}.ncard ≤ 1 :=
      (Set.ncard_le_one (toFinite _)).mpr fun i hi j hj ↦ by
        by_contra hij; exact Set.disjoint_left.mp (hS_disj hij) hi hj
    calc {i : Fin k | x ∈ Z i}.ncard
      _ ≤ ({i : Fin k | x ∈ H i} ∪ {i : Fin k | x ∈ S i}).ncard :=
          Set.ncard_le_ncard (fun _ hi ↦ hi) (toFinite _)
      _ ≤ {i : Fin k | x ∈ H i}.ncard + {i : Fin k | x ∈ S i}.ncard := Set.ncard_union_le _ _
      _ ≤ (n + 1) + 1 := Nat.add_le_add (hH_card x) hS_card
      _ = n + 2 := rfl

/-- **Finite zero-dimensional union theorem on completely normal spaces** (Engelking,
*Theory of Dimensions*, Theorem 3.1.15): if a completely normal space $X$ is covered by
$n + 1$ subspaces of covering dimension at most $0$, then $\dim X \le n$. -/
theorem HasCoveringDimLE.of_fin_iUnion_zero_of_completelyNormal
    {X : Type*} [TopologicalSpace X] [CompletelyNormalSpace X] :
    ∀ {n : ℕ} {E : Fin (n + 1) → Set X},
      (⋃ r : Fin (n + 1), E r) = Set.univ →
      (∀ r : Fin (n + 1), HasCoveringDimLE (E r) 0) →
      HasCoveringDimLE X n
  | 0, E, hE_cov, hE_dim => by
    have h0 : E 0 = Set.univ := by rw [← hE_cov]; ext x; simp
    exact (((Homeomorph.Set.univ X).symm.trans
      (Homeomorph.setCongr h0.symm)).hasCoveringDimLE 0).mpr (hE_dim 0)
  | n + 1, E, hE_cov, hE_dim => by
    let A : Set X := ⋃ r : Fin (n + 1), E r.castSucc
    let B : Set X := E (Fin.last (n + 1))
    have hAB_cov : A ∪ B = Set.univ := by
      rw [← hE_cov]; ext x; simp only [A, B, mem_union, mem_iUnion]
      exact ⟨fun h ↦ h.elim (fun ⟨r, hxr⟩ ↦ ⟨r.castSucc, hxr⟩) (fun hx ↦ ⟨Fin.last (n + 1), hx⟩),
        fun ⟨r, hxr⟩ ↦ Fin.lastCases Or.inr (fun j hxj ↦ Or.inl ⟨j, hxj⟩) r hxr⟩
    have hA_dim : HasCoveringDimLE A n := by
      let EA : Fin (n + 1) → Set A := fun r ↦ (Subtype.val : A → X) ⁻¹' E r.castSucc
      have hEA_cov : (⋃ r : Fin (n + 1), EA r) = Set.univ := by
        ext a; obtain ⟨r, har⟩ := mem_iUnion.mp a.property
        simp only [EA, mem_iUnion, mem_preimage, mem_univ, iff_true]; exact ⟨r, har⟩
      refine HasCoveringDimLE.of_fin_iUnion_zero_of_completelyNormal hEA_cov fun r ↦ ?_
      have hsub : E r.castSucc ⊆ A := subset_iUnion (fun j : Fin (n + 1) ↦ E j.castSucc) r
      exact ((Set.subtypePreimageHomeomorph hsub).hasCoveringDimLE 0).mpr (hE_dim r.castSucc)
    exact hasCoveringDimLE_union_zero_of_completelyNormal hAB_cov hA_dim
      (hE_dim (Fin.last (n + 1)))

private lemma exists_sigmaDiscrete_isOpen_basis (Y : Type u) [MetricSpace Y] :
    ∃ (ι : Type u) (D : ℕ → ι → Set Y),
      (∀ m i, IsOpen (D m i)) ∧ (∀ m, LocallyFinite (D m)) ∧
      (∀ m, Pairwise (Disjoint on D m)) ∧
      ∀ U : Set Y, IsOpen U → ∀ y ∈ U, ∃ m i, y ∈ D m i ∧ D m i ⊆ U := by
  classical
  choose ℬ hℬo hℬc hℬlf hℬsub using fun n : ℕ ↦
    _root_.precise_refinement (fun x : Y ↦ Metric.ball x (1 / ((n : ℝ) + 1)))
      (fun _ ↦ Metric.isOpen_ball)
      (iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, Metric.mem_ball_self (by positivity)⟩)
  obtain ⟨r_lt, hwf⟩ := exists_wellFoundedLT Y
  let _ : LinearOrder Y := r_lt
  have h_ex_ind (n : ℕ) (y : Y) : {i : Y | y ∈ ℬ n i}.Nonempty :=
    let ⟨i, hyi⟩ := mem_iUnion.mp (hℬc n ▸ mem_univ y); ⟨i, hyi⟩
  let ind (n : ℕ) (y : Y) : Y := WellFounded.min hwf {i : Y | y ∈ ℬ n i} (h_ex_ind n y)
  have hmem_ind (n : ℕ) (y : Y) : y ∈ ℬ n (ind n y) :=
    WellFounded.min_mem hwf {i : Y | y ∈ ℬ n i} (h_ex_ind n y)
  have hnotMem_lt_ind (n : ℕ) (y : Y) {j : Y} (hlt : j < ind n y) (hyj : y ∈ ℬ n j) : False :=
    WellFounded.not_lt_min hwf {i : Y | y ∈ ℬ n i} hyj hlt
  let D₀ (n : ℕ) : ℕ → Y → Set Y :=
    Nat.strongRec fun m D' i ↦
      ⋃ (x : Y) (_ : ind n x = i) (_ : Metric.ball x (3 * (1 / 2 : ℝ) ^ m) ⊆ ℬ n i)
        (_ : ∀ (k : ℕ) (hk : k < m), ∀ j : Y, x ∉ D' k hk j), Metric.ball x ((1 / 2 : ℝ) ^ m)
  have hDn (n m : ℕ) (i : Y) :
      D₀ n m i = ⋃ (x : Y) (_ : ind n x = i) (_ : Metric.ball x (3 * (1 / 2 : ℝ) ^ m) ⊆ ℬ n i)
        (_ : ∀ k < m, ∀ j : Y, x ∉ D₀ n k j), Metric.ball x ((1 / 2 : ℝ) ^ m) := by
    dsimp only [D₀]; rw [Nat.strongRec_eq]
  have hmemD {n m : ℕ} {i y : Y} :
      y ∈ D₀ n m i ↔ ∃ x : Y, ind n x = i ∧ Metric.ball x (3 * (1 / 2 : ℝ) ^ m) ⊆ ℬ n i ∧
        (∀ k < m, ∀ j : Y, x ∉ D₀ n k j) ∧ dist y x < (1 / 2 : ℝ) ^ m := by
    rw [hDn n m i]; simp only [mem_iUnion, Metric.mem_ball, exists_prop]
  have hDopen (n m : ℕ) (i : Y) : IsOpen (D₀ n m i) := by
    rw [hDn]
    exact isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hDU (n m : ℕ) (i : Y) : D₀ n m i ⊆ ℬ n i := fun y hy ↦ by
    obtain ⟨x, _, hsub, -, hyx⟩ := hmemD.mp hy
    refine hsub (Metric.mem_ball.mpr (hyx.trans_le ?_))
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith
  have hDcov (n : ℕ) (y : Y) : ∃ m i, y ∈ D₀ n m i := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hℬo n (ind n y)) y (hmem_ind n y)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)
    by_contra! h
    exact h m (ind n y) (hmemD.mpr ⟨y, rfl, (Metric.ball_subset_ball (by linarith)).trans hball,
      fun _ _ _ ↦ h _ _, by rw [dist_self]; positivity⟩)
  have hD_disj (n m : ℕ) : Pairwise (Disjoint on D₀ n m) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this (i := j) (j := i) (Ne.symm hij) ((Ne.lt_or_gt hij).resolve_left hlt)).symm
    rw [Function.onFun, Set.disjoint_left]; intro y hyi hyj
    obtain ⟨x₁, rfl, hsub₁, -, hd₁⟩ := hmemD.mp hyi
    obtain ⟨x₂, rfl, -, -, hd₂⟩ := hmemD.mp hyj
    refine hnotMem_lt_ind n x₂ hlt (hsub₁ (Metric.mem_ball.mpr ?_))
    calc dist x₂ x₁ ≤ dist y x₂ + dist y x₁ := dist_triangle_left x₂ x₁ y
      _ < (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m := add_lt_add hd₂ hd₁
      _ < 3 * (1 / 2 : ℝ) ^ m := by
        have : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
        linarith
  refine ⟨Y, fun r i ↦ D₀ (Nat.unpair r).1 (Nat.unpair r).2 i,
    fun r i ↦ hDopen _ _ i, fun r ↦ (hℬlf _).subset (hDU _ _), fun r ↦ hD_disj _ _,
    fun U hUo y hyU ↦ ?_⟩
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hUo y hyU
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨m, i, hyD⟩ := hDcov n y
  refine ⟨Nat.pair n m, i, by simpa [Nat.unpair_pair] using hyD, fun z hzD ↦ hballU ?_⟩
  dsimp only at hzD; rw [Nat.unpair_pair] at hzD
  have hyB : dist y i < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp (hℬsub n i (hDU n m i hyD))
  have hzB : dist z i < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp (hℬsub n i (hDU n m i hzD))
  have hzy : dist z y ≤ dist z i + dist y i := dist_triangle_right z y i
  exact Metric.mem_ball.mpr (by linarith)

private lemma exists_sigmaDiscrete_isOpen_isClosed_basis
    (Y : Type u) [TopologicalSpace Y] [MetrizableSpace Y] :
    ∃ (ι : Type u) (D : ℕ → ι → Set Y) (K : ℕ → ℕ → ι → Set Y),
      (∀ k i, IsOpen (D k i)) ∧ (∀ k, LocallyFinite (D k)) ∧
      (∀ k, Pairwise (Disjoint on D k)) ∧
      (∀ U : Set Y, IsOpen U → ∀ y ∈ U, ∃ k i, y ∈ D k i ∧ D k i ⊆ U) ∧
      (∀ k m i, IsClosed (K k m i)) ∧ (∀ k m i, K k m i ⊆ D k i) ∧
      (∀ k i, D k i ⊆ ⋃ m, K k m i) := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨ι, D, hDo, hDlf, hD_disj, hD_basis⟩ := exists_sigmaDiscrete_isOpen_basis Y
  let K (k m : ℕ) (i : ι) : Set Y := {y : Y | ∀ z ∉ D k i, 1 / ((m : ℝ) + 1) ≤ dist y z}
  refine ⟨ι, D, K, hDo, hDlf, hD_disj, hD_basis,
    fun k m i ↦ ?_, fun k m i y hy ↦ ?_, fun k i y hy ↦ ?_⟩
  · have heq : K k m i = ⋂ (z : Y) (_ : z ∉ D k i), {y : Y | 1 / ((m : ℝ) + 1) ≤ dist y z} := by
      ext y; simp [K]
    rw [heq]; exact isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  · by_contra hyD; have hle := hy y hyD; rw [dist_self] at hle
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hDo k i) y hy
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.mpr ⟨m, fun z hzD ↦ hm.le.trans (not_lt.mp fun hlt ↦ hzD (hball ?_))⟩
    rw [Metric.mem_ball, dist_comm]; exact hlt

private lemma exists_isOpen_seq_of_hasCoveringDimLE
    {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    {d : ℕ} (hY : HasCoveringDimLE Y d)
    (A B : ℕ → Set Y) (hAB : ∀ r, IsClosed (A r) ∧ IsClosed (B r) ∧ Disjoint (A r) (B r)) :
    ∃ P Q : ℕ → Set Y,
      (∀ r, IsOpen (P r)) ∧
      (∀ r, IsOpen (Q r)) ∧
      (∀ r, A r ⊆ P r) ∧
      (∀ r, B r ⊆ Q r) ∧
      (∀ r, Disjoint (P r) (Q r)) ∧
      ∀ y : Y, {r : ℕ | y ∉ P r ∪ Q r}.Finite ∧ {r : ℕ | y ∉ P r ∪ Q r}.ncard ≤ d := by
  classical
  have huniv_dim : HasCoveringDimLE (Set.univ : Set Y) d :=
    ((Homeomorph.Set.univ Y).hasCoveringDimLE d).mpr hY
  have hstep_tuple : ∀ (C D : Fin (d + 1) → Set Y),
      (∀ j, IsClosed (C j) ∧ IsClosed (D j) ∧ Disjoint (C j) (D j)) →
      ∃ U V : Fin (d + 1) → Set Y,
        (∀ j, IsOpen (U j) ∧ IsOpen (V j) ∧ C j ⊆ U j ∧ D j ⊆ V j ∧
          Disjoint (closure (U j)) (closure (V j))) ∧
        (⋃ j : Fin (d + 1), U j ∪ V j) = Set.univ := by
    intro C D hCD
    obtain ⟨U', V', hUV', huniv⟩ :=
      huniv_dim.exists_isOpen_partition_iUnion_superset_of_isClosed isClosed_univ C D hCD
    let G₀ : Fin (d + 1) × Bool → Set Y := fun p ↦ cond p.2 (U' p.1) (V' p.1)
    have hG₀c : (⋃ p, G₀ p) = Set.univ := eq_univ_of_forall fun y ↦ by
      rcases mem_iUnion.mp (huniv (mem_univ y)) with ⟨j, hy | hy⟩
      · exact mem_iUnion.mpr ⟨(j, true), hy⟩
      · exact mem_iUnion.mpr ⟨(j, false), hy⟩
    obtain ⟨G, hGo, -, hGc, -, hGcl⟩ := exists_pointFinite_open_closure_subset
      (fun ⟨j, b⟩ ↦ by cases b <;> simp [G₀, (hUV' j).1, (hUV' j).2.1])
      (pointFinite_of_finite G₀) hG₀c
    choose WU hWUo hCWU hWUcl using fun j : Fin (d + 1) ↦
      normal_exists_closure_subset (hCD j).1 (hUV' j).1 (hUV' j).2.2.1
    choose WV hWVo hDWV hWVcl using fun j : Fin (d + 1) ↦
      normal_exists_closure_subset (hCD j).2.1 (hUV' j).2.1 (hUV' j).2.2.2.1
    refine ⟨fun j ↦ G (j, true) ∪ WU j, fun j ↦ G (j, false) ∪ WV j, fun j ↦ ?_, ?_⟩
    · refine ⟨(hGo (j, true)).union (hWUo j), (hGo (j, false)).union (hWVo j),
        subset_union_of_subset_right (hCWU j) _, subset_union_of_subset_right (hDWV j) _, ?_⟩
      rw [closure_union, closure_union]
      exact (hUV' j).2.2.2.2.mono (union_subset (hGcl (j, true)) (hWUcl j))
        (union_subset (hGcl (j, false)) (hWVcl j))
    · refine eq_univ_of_forall fun y ↦ ?_
      rcases mem_iUnion.mp (hGc ▸ mem_univ y) with ⟨⟨j, b⟩, hyG⟩
      cases b
      · exact mem_iUnion.mpr ⟨j, Or.inr (Or.inl hyG)⟩
      · exact mem_iUnion.mpr ⟨j, Or.inl (Or.inl hyG)⟩
  let Inv (k : ℕ) (p : (Fin (k + 1) → Set Y) × (Fin (k + 1) → Set Y)) : Prop :=
    (∀ r, IsOpen (p.1 r) ∧ IsOpen (p.2 r) ∧ A r.val ⊆ p.1 r ∧ B r.val ⊆ p.2 r ∧
      Disjoint (closure (p.1 r)) (closure (p.2 r))) ∧
    ∀ y : Y, {r : Fin (k + 1) | y ∉ p.1 r ∪ p.2 r}.ncard ≤ d
  have hbase : ∃ p, Inv 0 p := by
    obtain ⟨U', V', hUV', huniv⟩ := hstep_tuple (fun _ ↦ A 0) (fun _ ↦ B 0) (fun _ ↦ hAB 0)
    refine ⟨(fun _ ↦ U' 0, fun _ ↦ V' 0), fun r ↦ Fin.eq_zero r ▸ hUV' 0, fun y ↦ ?_⟩
    by_cases hy : y ∈ U' 0 ∪ V' 0
    · have hempty : {r : Fin 1 | y ∉ U' 0 ∪ V' 0} = ∅ :=
        eq_empty_of_forall_notMem fun _ hr ↦ hr hy
      rw [hempty]; simp
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (huniv ▸ mem_univ y)
        exact False.elim (hy (Fin.eq_zero j ▸ hj))
      · exact ((Set.ncard_le_ncard (subset_univ _) (toFinite _)).trans (by simp)).trans hd
  have hstep : ∀ (k : ℕ) (p : (Fin (k + 1) → Set Y) × (Fin (k + 1) → Set Y)), Inv k p →
      ∃ q : (Fin (k + 2) → Set Y) × (Fin (k + 2) → Set Y),
        Inv (k + 1) q ∧
        ∀ j : Fin (k + 1), closure (p.1 j) ⊆ q.1 j.castSucc ∧ closure (p.2 j) ⊆ q.2 j.castSucc := by
    intro k ⟨Uk, Vk⟩ ⟨hUVk, hcardk⟩
    let 𝒮 : Finset (Finset (Fin (k + 1))) :=
      (Finset.univ : Finset (Fin (k + 1))).powersetCard d
    suffices hloop : ∀ 𝒯 : Finset (Finset (Fin (k + 1))), 𝒯 ⊆ 𝒮 →
        ∃ U V : Fin (k + 2) → Set Y,
          (∀ r, IsOpen (U r) ∧ IsOpen (V r) ∧ A r.val ⊆ U r ∧ B r.val ⊆ V r ∧
            Disjoint (closure (U r)) (closure (V r))) ∧
          (∀ j : Fin (k + 1), closure (Uk j) ⊆ U j.castSucc ∧ closure (Vk j) ⊆ V j.castSucc) ∧
          ∀ S ∈ 𝒯, (⋃ j ∈ S, U j.castSucc ∪ V j.castSucc) ∪
            (U (Fin.last (k + 1)) ∪ V (Fin.last (k + 1))) = Set.univ by
      obtain ⟨U, V, hUV, hmono, hcovS⟩ := hloop 𝒮 (Finset.Subset.refl _)
      refine ⟨(U, V), ⟨hUV, fun y ↦ ?_⟩, hmono⟩
      by_contra hgt; push Not at hgt
      let T : Finset (Fin (k + 2)) := Finset.univ.filter fun r ↦ y ∉ U r ∪ V r
      have hT_card : d + 1 ≤ T.card := by
        have heq : (T : Set (Fin (k + 2))) = {r : Fin (k + 2) | y ∉ U r ∪ V r} := by ext r; simp [T]
        rw [← Set.ncard_coe_finset, heq]; exact hgt
      let T₀ : Finset (Fin (k + 1)) := Finset.univ.filter fun j ↦ j.castSucc ∈ T
      have hT₀_le : T₀.card ≤ d := by
        rw [← Set.ncard_coe_finset]
        refine (Set.ncard_le_ncard (fun j hj ↦ ?_) (toFinite _)).trans (hcardk y)
        simp only [Finset.mem_coe, T₀, T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact fun hyj ↦ hj (hyj.elim (fun h ↦ Or.inl ((hmono j).1 (subset_closure h)))
          (fun h ↦ Or.inr ((hmono j).2 (subset_closure h))))
      have hT_sub : T ⊆ insert (Fin.last (k + 1)) (T₀.image Fin.castSucc) := fun r hr ↦
        Fin.lastCases (fun _ ↦ Finset.mem_insert_self _ _)
          (fun j hj ↦ Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)) r hr
      have hT_ub : T.card ≤ T₀.card + 1 :=
        (Finset.card_le_card hT_sub).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
      have hT₀_eq : T₀.card = d := by omega
      have hlast : Fin.last (k + 1) ∈ T := by
        by_contra hnl
        have hT_sub' : T ⊆ T₀.image Fin.castSucc := fun r hr ↦
          (Finset.mem_insert.mp (hT_sub hr)).resolve_left (fun h ↦ hnl (h ▸ hr))
        have := (Finset.card_le_card hT_sub').trans Finset.card_image_le
        omega
      rcases hcovS T₀ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT₀_eq⟩) ▸ mem_univ y with
        hyS | hylast
      · obtain ⟨j, hjT₀, hyj⟩ := mem_iUnion₂.mp hyS
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hjT₀).2).2 hyj
      · exact (Finset.mem_filter.mp hlast).2 hylast
    intro 𝒯
    induction 𝒯 using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨Ulast, hUlasto, hAlast, hUlastcl⟩ :=
        normal_exists_closure_subset (hAB (k + 1)).1 (hAB (k + 1)).2.1.isOpen_compl
          (hAB (k + 1)).2.2.subset_compl_right
      obtain ⟨Vlast, hVlasto, hBlast, hVlastcl⟩ :=
        normal_exists_closure_subset (hAB (k + 1)).2.1 isClosed_closure.isOpen_compl
          (Set.disjoint_left.mpr fun y hyB hycl ↦ hUlastcl hycl hyB).subset_compl_right
      choose U_j hU_jo hclU_j hU_jcl using fun j : Fin (k + 1) ↦
        normal_exists_closure_subset isClosed_closure isClosed_closure.isOpen_compl
          (hUVk j).2.2.2.2.subset_compl_right
      choose V_j hV_jo hclV_j hV_jcl using fun j : Fin (k + 1) ↦
        normal_exists_closure_subset isClosed_closure isClosed_closure.isOpen_compl
          (Set.disjoint_left.mpr fun y hyV hyU ↦ hU_jcl j hyU hyV).subset_compl_right
      let U₀ : Fin (k + 2) → Set Y := Fin.lastCases Ulast U_j
      let V₀ : Fin (k + 2) → Set Y := Fin.lastCases Vlast V_j
      refine ⟨U₀, V₀, fun r ↦ ?_,
        fun j ↦ ⟨by dsimp only [U₀]; rw [Fin.lastCases_castSucc]; exact hclU_j j,
          by dsimp only [V₀]; rw [Fin.lastCases_castSucc]; exact hclV_j j⟩,
        fun _ hS ↦ absurd hS (Finset.notMem_empty _)⟩
      refine Fin.lastCases (motive := fun r ↦ IsOpen (U₀ r) ∧ IsOpen (V₀ r) ∧
        A r.val ⊆ U₀ r ∧ B r.val ⊆ V₀ r ∧ Disjoint (closure (U₀ r)) (closure (V₀ r))) ?_ ?_ r
      · simp only [U₀, V₀, Fin.lastCases_last]
        exact ⟨hUlasto, hVlasto, hAlast, hBlast,
          Set.disjoint_left.mpr fun y hyU hyV ↦ hVlastcl hyV hyU⟩
      · intro j; simp only [U₀, V₀, Fin.lastCases_castSucc]
        exact ⟨hU_jo j, hV_jo j, (hUVk j).2.2.1.trans (subset_closure.trans (hclU_j j)),
          (hUVk j).2.2.2.1.trans (subset_closure.trans (hclV_j j)),
          Set.disjoint_left.mpr fun y hyU hyV ↦ hV_jcl j hyV hyU⟩
    | @insert S 𝒯 _ ih𝒯 =>
      intro hsub
      obtain ⟨U, V, hUV, hmono, hcov𝒯⟩ := ih𝒯 ((Finset.subset_insert S 𝒯).trans hsub)
      have hScard : S.card = d := (Finset.mem_powersetCard.mp (hsub (Finset.mem_insert_self S 𝒯))).2
      let e : Fin d ≃ S := (S.equivFinOfCardEq hScard).symm
      let C : Fin (d + 1) → Set Y :=
        Fin.lastCases (closure (U (Fin.last (k + 1)))) (fun j ↦ closure (U (e j).val.castSucc))
      let D : Fin (d + 1) → Set Y :=
        Fin.lastCases (closure (V (Fin.last (k + 1)))) (fun j ↦ closure (V (e j).val.castSucc))
      have hCD : ∀ i, IsClosed (C i) ∧ IsClosed (D i) ∧ Disjoint (C i) (D i) := fun i ↦
        Fin.lastCases (motive := fun i ↦ IsClosed (C i) ∧ IsClosed (D i) ∧ Disjoint (C i) (D i))
          (by simp only [C, D, Fin.lastCases_last]
              exact ⟨isClosed_closure, isClosed_closure, (hUV (Fin.last (k + 1))).2.2.2.2⟩)
          (fun j ↦ by simp only [C, D, Fin.lastCases_castSucc]
                      exact ⟨isClosed_closure, isClosed_closure, (hUV
                          (e j).val.castSucc).2.2.2.2⟩) i
      obtain ⟨U'', V'', hUV'', huniv''⟩ := hstep_tuple C D hCD
      let U' : Fin (k + 2) → Set Y := Fin.lastCases (U'' (Fin.last d)) fun j ↦
        if hj : j ∈ S then U'' (e.symm ⟨j, hj⟩).castSucc else U j.castSucc
      let V' : Fin (k + 2) → Set Y := Fin.lastCases (V'' (Fin.last d)) fun j ↦
        if hj : j ∈ S then V'' (e.symm ⟨j, hj⟩).castSucc else V j.castSucc
      have hgrowU : ∀ r, U r ⊆ U' r := fun r ↦
        Fin.lastCases (motive := fun r ↦ U r ⊆ U' r)
          (by simp only [U', Fin.lastCases_last]
              exact subset_closure.trans (by simpa [C] using (hUV'' (Fin.last d)).2.2.1))
          (fun j ↦ by
            simp only [U', Fin.lastCases_castSucc]
            split_ifs with hj
            · refine subset_closure.trans ?_
              convert (hUV'' (e.symm ⟨j, hj⟩).castSucc).2.2.1 using 2; simp [C]
            · exact Subset.rfl) r
      have hgrowV : ∀ r, V r ⊆ V' r := fun r ↦
        Fin.lastCases (motive := fun r ↦ V r ⊆ V' r)
          (by simp only [V', Fin.lastCases_last]
              exact subset_closure.trans (by simpa [D] using (hUV'' (Fin.last d)).2.2.2.1))
          (fun j ↦ by
            simp only [V', Fin.lastCases_castSucc]
            split_ifs with hj
            · refine subset_closure.trans ?_
              convert (hUV'' (e.symm ⟨j, hj⟩).castSucc).2.2.2.1 using 2; simp [D]
            · exact Subset.rfl) r
      refine ⟨U', V', fun r ↦ ?_, fun j ↦ ⟨(hmono j).1.trans (hgrowU j.castSucc),
        (hmono j).2.trans (hgrowV j.castSucc)⟩, fun S' hS' ↦ ?_⟩
      · refine Fin.lastCases (motive := fun r ↦ IsOpen (U' r) ∧ IsOpen (V' r) ∧
          A r.val ⊆ U' r ∧ B r.val ⊆ V' r ∧ Disjoint (closure (U' r)) (closure (V' r)))
          ?_ (fun j ↦ ?_) r
        · simp only [U', V', Fin.lastCases_last]
          exact ⟨(hUV'' (Fin.last d)).1, (hUV'' (Fin.last d)).2.1,
            (hUV (Fin.last (k + 1))).2.2.1.trans (by simpa [U'] using hgrowU (Fin.last (k + 1))),
            (hUV (Fin.last (k + 1))).2.2.2.1.trans (by simpa [V'] using hgrowV (Fin.last (k + 1))),
            (hUV'' (Fin.last d)).2.2.2.2⟩
        · simp only [U', V', Fin.lastCases_castSucc]
          split_ifs with hj
          · exact ⟨(hUV'' _).1, (hUV'' _).2.1,
              (hUV j.castSucc).2.2.1.trans (by simpa [U', hj] using hgrowU j.castSucc),
              (hUV j.castSucc).2.2.2.1.trans (by simpa [V', hj] using hgrowV j.castSucc),
              (hUV'' _).2.2.2.2⟩
          · exact hUV j.castSucc
      · rcases Finset.mem_insert.mp hS' with rfl | hS'𝒯
        · refine eq_univ_of_forall fun y ↦ ?_
          rcases mem_iUnion.mp (huniv'' ▸ mem_univ y) with ⟨i, hyi⟩
          refine Fin.lastCases (motive := fun i ↦ y ∈ U'' i ∪ V'' i →
            y ∈ (⋃ j ∈ S', U' j.castSucc ∪ V' j.castSucc) ∪
              (U' (Fin.last (k + 1)) ∪ V' (Fin.last (k + 1))))
            (fun hy ↦ Or.inr (by simpa [U', V'] using hy)) (fun j hy ↦ Or.inl ?_) i hyi
          refine mem_iUnion₂.mpr ⟨(e j).val, (e j).property, ?_⟩
          simp only [U', V', Fin.lastCases_castSucc, (e j).property, ↓reduceDIte, Subtype.coe_eta,
            Equiv.symm_apply_apply]
          exact hy
        · refine eq_univ_of_forall fun y ↦ ?_
          rcases hcov𝒯 S' hS'𝒯 ▸ mem_univ y with hyS' | hylast
          · obtain ⟨j, hjS', hyj⟩ := mem_iUnion₂.mp hyS'
            exact Or.inl (mem_iUnion₂.mpr ⟨j, hjS',
              hyj.elim (fun h ↦ Or.inl (hgrowU _ h)) (fun h ↦ Or.inr (hgrowV _ h))⟩)
          · exact Or.inr (hylast.elim (fun h ↦ Or.inl (hgrowU _ h)) (fun h ↦ Or.inr (hgrowV _ h)))
  let seq : ∀ k : ℕ, {p : (Fin (k + 1) → Set Y) × (Fin (k + 1) → Set Y) // Inv k p} :=
    Nat.rec ⟨Classical.choose hbase, Classical.choose_spec hbase⟩ fun k s ↦
      ⟨Classical.choose (hstep k s.val s.property), (Classical.choose_spec
          (hstep k s.val s.property)).1⟩
  have hseq_mono : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (r : ℕ) (hr : r ≤ k₁),
      (seq k₁).val.1 ⟨r, Nat.lt_succ_of_le hr⟩ ⊆ (seq k₂).val.1 ⟨r, Nat.lt_succ_of_le
          (hr.trans hk)⟩ ∧
      (seq k₁).val.2 ⟨r, Nat.lt_succ_of_le hr⟩ ⊆
        (seq k₂).val.2 ⟨r, Nat.lt_succ_of_le (hr.trans hk)⟩ := by
    intro k₁ k₂ hk r hr
    induction k₂, hk using Nat.le_induction with
    | base => exact ⟨Subset.rfl, Subset.rfl⟩
    | succ m hm ih =>
      have h2 := (Classical.choose_spec (hstep m (seq m).val (seq m).property)).2
        ⟨r, Nat.lt_succ_of_le (hr.trans hm)⟩
      exact ⟨ih.1.trans (subset_closure.trans h2.1), ih.2.trans (subset_closure.trans h2.2)⟩
  let P : ℕ → Set Y := fun r ↦ ⋃ (k : ℕ) (hk : r ≤ k), (seq k).val.1 ⟨r, Nat.lt_succ_of_le hk⟩
  let Q : ℕ → Set Y := fun r ↦ ⋃ (k : ℕ) (hk : r ≤ k), (seq k).val.2 ⟨r, Nat.lt_succ_of_le hk⟩
  refine ⟨P, Q,
    fun r ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun hk ↦ ((seq k).property.1 ⟨r, _⟩).1,
    fun r ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun hk ↦ ((seq k).property.1 ⟨r, _⟩).2.1,
    fun r ↦ subset_iUnion_of_subset r (subset_iUnion_of_subset le_rfl
        ((seq r).property.1 ⟨r, _⟩).2.2.1),
    fun r ↦ subset_iUnion_of_subset r (subset_iUnion_of_subset le_rfl
        ((seq r).property.1 ⟨r, _⟩).2.2.2.1),
    fun r ↦ Set.disjoint_left.mpr fun y hyP hyQ ↦ ?_,
    fun y ↦ ?_⟩
  · obtain ⟨k₁, hk₁, hy₁⟩ := mem_iUnion₂.mp hyP
    obtain ⟨k₂, hk₂, hy₂⟩ := mem_iUnion₂.mp hyQ
    exact Set.disjoint_left.mp
      ((seq (max k₁ k₂)).property.1 ⟨r, Nat.lt_succ_of_le (hk₁.trans (le_max_left _ _))⟩).2.2.2.2
      (subset_closure ((hseq_mono (le_max_left k₁ k₂) r hk₁).1 hy₁))
      (subset_closure ((hseq_mono (le_max_right k₁ k₂) r hk₂).2 hy₂))
  · have hfin_bound : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ {r : ℕ | y ∉ P r ∪ Q r} → F.card ≤ d := by
      intro F hF_sub
      let k : ℕ := F.sup id
      have hk_le : ∀ r ∈ F, r ≤ k := fun r hr ↦ Finset.le_sup (f := id) hr
      let F' : Finset (Fin (k + 1)) :=
        F.attach.image fun r ↦ ⟨r.val, Nat.lt_succ_of_le (hk_le r.val r.property)⟩
      have hF'_card : F'.card = F.card := by
        rw [Finset.card_image_of_injective _ fun a b h ↦ Subtype.ext (congrArg Fin.val h),
          Finset.card_attach]
      have hF'_sub : (F' : Set (Fin (k + 1))) ⊆
          {j : Fin (k + 1) | y ∉ (seq k).val.1 j ∪ (seq k).val.2 j} := by
        intro j hj
        obtain ⟨r, hr_mem⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj)
        rw [← hr_mem.2]
        intro hyj
        exact hF_sub r.property (hyj.elim (fun h ↦ Or.inl
            (mem_iUnion₂.mpr ⟨k, hk_le r.val r.property, h⟩))
          (fun h ↦ Or.inr (mem_iUnion₂.mpr ⟨k, hk_le r.val r.property, h⟩)))
      have hle := (Set.ncard_le_ncard hF'_sub (toFinite _)).trans ((seq k).property.2 y)
      rwa [Set.ncard_coe_finset, hF'_card] at hle
    have hfin : {r : ℕ | y ∉ P r ∪ Q r}.Finite := by
      by_contra hinf
      obtain ⟨T, hT_sub, hT⟩ := Set.Infinite.exists_subset_card_eq hinf (d + 1)
      have := hfin_bound T hT_sub; omega
    refine ⟨hfin, ?_⟩
    by_contra hgt; push Not at hgt
    obtain ⟨T, hT_sub, hT⟩ := Set.exists_subset_card_eq hgt
    have hT_fin : T.Finite := Set.finite_of_ncard_ne_zero (by omega)
    have := hfin_bound hT_fin.toFinset (by simpa using hT_sub)
    have : hT_fin.toFinset.card = d + 1 := by rw [← Set.ncard_coe_finset]; simpa using hT
    omega

private lemma hasCoveringDimLE_of_sigmaDiscrete_basis_separators
    {L : Type u} [TopologicalSpace L] {n : ℕ}
    {ι : Type u} (D : ℕ → ι → Set L) (K : ℕ → ℕ → ι → Set L)
    (hDo : ∀ k i, IsOpen (D k i))
    (hD_disj : ∀ k, Pairwise (Disjoint on D k))
    (hD_basis : ∀ U : Set L, IsOpen U → ∀ x ∈ U, ∃ k i, x ∈ D k i ∧ D k i ⊆ U)
    (hK_cov : ∀ k i, D k i ⊆ ⋃ m, K k m i)
    (P Q : ℕ → ℕ → Set L)
    (hPQ : ∀ k m, IsOpen (P k m) ∧ IsOpen (Q k m) ∧ Disjoint (P k m) (Q k m))
    (hKP : ∀ k m i, K k m i ⊆ P k m)
    (hBQ : ∀ k m, (⋃ i, D k i)ᶜ ⊆ Q k m)
    (hS_card : ∀ x : L, {q : ℕ × ℕ | x ∉ P q.1 q.2 ∪ Q q.1 q.2}.Finite ∧
      {q : ℕ × ℕ | x ∉ P q.1 q.2 ∪ Q q.1 q.2}.ncard ≤ n) :
    HasCoveringDimLE L n := by
  classical
  change HasCoveringDimLT L (n + 1)
  rw [hasCoveringDimLT_iff]
  intro p 𝒪 h𝒪o h𝒪c
  let J (k : ℕ) (c : Fin p) : Set ι :=
    {i : ι | D k i ⊆ 𝒪 c ∧ ∀ c' : Fin p, c' < c → ¬ (D k i ⊆ 𝒪 c')}
  have hJ_disj (k : ℕ) {c₁ c₂ : Fin p} (hne : c₁ ≠ c₂) : Disjoint (J k c₁) (J k c₂) :=
    Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
      · exact hi₂.2 c₁ hlt hi₁.1
      · exact hne rfl
      · exact hi₁.2 c₂ hgt hi₂.1
  let U (k m : ℕ) (c : Fin p) : Set L := P k m ∩ ⋃ i ∈ J k c, D k i
  let V (k m : ℕ) : Set L := Q k m ∪ ⋃ (i : ι) (_ : ∀ c : Fin p, i ∉ J k c), D k i
  have hUo (k m : ℕ) (c : Fin p) : IsOpen (U k m c) :=
    (hPQ k m).1.inter (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hDo k i)
  have hVo (k m : ℕ) : IsOpen (V k m) :=
    (hPQ k m).2.1.union (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hDo k i)
  have hU_sub (k m : ℕ) (c : Fin p) : U k m c ⊆ 𝒪 c := fun x hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx.2; exact hi.1 hxi
  have hU_disj (k m : ℕ) {c₁ c₂ : Fin p} (hne : c₁ ≠ c₂) : Disjoint (U k m c₁) (U k m c₂) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨i₁, hi₁, hxi₁⟩ := mem_iUnion₂.mp hx₁.2
      obtain ⟨i₂, hi₂, hxi₂⟩ := mem_iUnion₂.mp hx₂.2
      have hi12 : i₁ ≠ i₂ := fun heq ↦ Set.disjoint_left.mp (hJ_disj k hne) hi₁ (heq ▸ hi₂)
      exact Set.disjoint_left.mp (hD_disj k hi12) hxi₁ hxi₂
  have hUV_disj (k m : ℕ) (c : Fin p) : Disjoint (U k m c) (V k m) :=
    Set.disjoint_left.mpr fun x hxU hxV ↦ by
      rcases hxV with hxQ | hxD
      · exact Set.disjoint_left.mp (hPQ k m).2.2 hxU.1 hxQ
      · obtain ⟨i₁, hi₁, hxi₁⟩ := mem_iUnion₂.mp hxU.2
        obtain ⟨i₂, hi₂, hxi₂⟩ := mem_iUnion₂.mp hxD
        have hi12 : i₁ ≠ i₂ := by rintro rfl; exact hi₂ c hi₁
        exact Set.disjoint_left.mp (hD_disj k hi12) hxi₁ hxi₂
  have hU_cov (x : L) : ∃ r : ℕ, ∃ c : Fin p, x ∈ U (Nat.unpair r).1 (Nat.unpair r).2 c := by
    obtain ⟨c₀, hxc₀⟩ := mem_iUnion.mp (h𝒪c ▸ mem_univ x)
    obtain ⟨k, i, hxD, hsub⟩ := hD_basis (𝒪 c₀) (h𝒪o c₀) x hxc₀
    let S_c : Finset (Fin p) := Finset.univ.filter fun c ↦ D k i ⊆ 𝒪 c
    have hSc_ne : S_c.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hsub⟩⟩
    let c₁ := S_c.min' hSc_ne
    have hiJ : i ∈ J k c₁ := ⟨(Finset.mem_filter.mp (S_c.min'_mem hSc_ne)).2,
      fun c' hlt hsub' ↦
        not_lt_of_ge (S_c.min'_le c' (Finset.mem_filter.mpr ⟨Finset.mem_univ c', hsub'⟩)) hlt⟩
    obtain ⟨m, hxK⟩ := mem_iUnion.mp (hK_cov k i hxD)
    refine ⟨Nat.pair k m, c₁, ?_⟩
    rw [Nat.unpair_pair]; exact ⟨hKP k m i hxK, mem_iUnion₂.mpr ⟨i, hiJ, hxD⟩⟩
  let G (r : ℕ) (c : Fin p) : Set L :=
    U (Nat.unpair r).1 (Nat.unpair r).2 c ∩
      ⋂ (F : Finset ℕ) (_ : F ⊆ Finset.range r ∧ F.card = n + 1),
        ⋃ j ∈ F, V (Nat.unpair j).1 (Nat.unpair j).2
  have hGo (r : ℕ) (c : Fin p) : IsOpen (G r c) := by
    refine (hUo _ _ c).inter ?_
    have hfin : {F : Finset ℕ | F ⊆ Finset.range r ∧ F.card = n + 1}.Finite :=
      ((Finset.range r).powerset.finite_toSet).subset
        fun _ ⟨hFr, _⟩ ↦ Finset.mem_coe.mpr (Finset.mem_powerset.mpr hFr)
    exact hfin.isOpen_biInter fun F _ ↦ isOpen_biUnion fun j _ ↦ hVo _ _
  let 𝒲 (c : Fin p) : Set L := ⋃ r : ℕ, G r c
  refine ⟨𝒲, fun c ↦ isOpen_iUnion fun r ↦ hGo r c,
    fun c ↦ iUnion_subset fun r ↦ inter_subset_left.trans (hU_sub _ _ c),
    eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_⟩
  · let r₀ := Nat.find (hU_cov x)
    obtain ⟨c₀, hxc₀⟩ := Nat.find_spec (hU_cov x)
    refine mem_iUnion.mpr ⟨c₀, mem_iUnion.mpr ⟨r₀, hxc₀, mem_iInter₂.mpr fun F ⟨hFr₀, hFcard⟩ ↦ ?_⟩⟩
    by_contra hnotV
    have hF_sub : (F : Set ℕ) ⊆ (fun q : ℕ × ℕ ↦ Nat.pair q.1 q.2) ''
        {q : ℕ × ℕ | x ∉ P q.1 q.2 ∪ Q q.1 q.2} := by
      intro j hjF
      have hnotU : ∀ c : Fin p, x ∉ U (Nat.unpair j).1 (Nat.unpair j).2 c := fun c hxj ↦
        Nat.find_min (hU_cov x) (Finset.mem_range.mp (hFr₀ hjF)) ⟨c, hxj⟩
      have hnotVj : x ∉ V (Nat.unpair j).1 (Nat.unpair j).2 := fun hxj ↦
        hnotV (mem_iUnion₂.mpr ⟨j, hjF, hxj⟩)
      refine ⟨Nat.unpair j, fun hxPQ ↦ ?_, Nat.pair_unpair j⟩
      rcases hxPQ with hxP | hxQ
      · by_cases hmemD : x ∈ ⋃ i, D (Nat.unpair j).1 i
        · obtain ⟨i, hxi⟩ := mem_iUnion.mp hmemD
          by_cases hexJ : ∃ c : Fin p, i ∈ J (Nat.unpair j).1 c
          · obtain ⟨c, hic⟩ := hexJ; exact hnotU c ⟨hxP, mem_iUnion₂.mpr ⟨i, hic, hxi⟩⟩
          · push Not at hexJ; exact hnotVj (Or.inr (mem_iUnion₂.mpr ⟨i, hexJ, hxi⟩))
        · exact hnotVj (Or.inl (hBQ _ _ hmemD))
      · exact hnotVj (Or.inl hxQ)
    have hle : (F : Set ℕ).ncard ≤ ((fun q : ℕ × ℕ ↦ Nat.pair q.1 q.2) ''
        {q : ℕ × ℕ | x ∉ P q.1 q.2 ∪ Q q.1 q.2}).ncard :=
      Set.ncard_le_ncard hF_sub ((hS_card x).1.image _)
    have himg_le := Set.ncard_image_le (hS_card x).1 (f := fun q : ℕ × ℕ ↦ Nat.pair q.1 q.2)
    rw [Set.ncard_coe_finset, hFcard] at hle
    have hcard_le := (hS_card x).2
    omega
  · let R : Set ℕ := {r : ℕ | ∃ c : Fin p, x ∈ G r c}
    have hR_bound : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ R → F.card ≤ n + 1 := by
      intro F hF_sub
      by_contra hgt; push Not at hgt
      let r_max : ℕ := F.max' (Finset.card_pos.mp (by omega))
      have hr_max_mem : r_max ∈ F := Finset.max'_mem F _
      obtain ⟨c_max, hxc_max⟩ := hF_sub hr_max_mem
      let F₀ : Finset ℕ := F.erase r_max
      have hF₀_card : n + 1 ≤ F₀.card := by rw [Finset.card_erase_of_mem hr_max_mem]; omega
      obtain ⟨T, hT_sub, hT⟩ := Set.exists_subset_card_eq
        (s := (F₀ : Set ℕ)) (n := n + 1) (by rw [Set.ncard_coe_finset]; exact hF₀_card)
      have hT_fin : T.Finite := F₀.finite_toSet.subset hT_sub
      let F₁ : Finset ℕ := hT_fin.toFinset
      have hF₁_sub : (F₁ : Set ℕ) ⊆ F₀ := by simpa [F₁] using hT_sub
      have hF₁_card : F₁.card = n + 1 := by rw [← Set.ncard_coe_finset]; simpa [F₁] using hT
      have hF₁_range : F₁ ⊆ Finset.range r_max := fun j hj ↦ by
        have hj₀ : j ∈ F₀ := hF₁_sub hj
        exact Finset.mem_range.mpr (lt_of_le_of_ne (F.le_max' j (Finset.mem_of_mem_erase hj₀))
          (Finset.ne_of_mem_erase hj₀))
      obtain ⟨j, hjF₁, hxVj⟩ := mem_iUnion₂.mp
        (mem_iInter₂.mp hxc_max.2 F₁ ⟨hF₁_range, hF₁_card⟩)
      obtain ⟨c_j, hxc_j⟩ := hF_sub (Finset.mem_of_mem_erase (hF₁_sub hjF₁))
      exact Set.disjoint_left.mp (hUV_disj (Nat.unpair j).1 (Nat.unpair j).2 c_j) hxc_j.1 hxVj
    have hR_fin : R.Finite := by
      by_contra hinf
      obtain ⟨T, hT_sub, hT⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
      have := hR_bound T hT_sub; omega
    have hR_card : R.ncard ≤ n + 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨T, hT_sub, hT⟩ := Set.exists_subset_card_eq hgt
      have hT_fin : T.Finite := Set.finite_of_ncard_ne_zero (by omega)
      have := hR_bound hT_fin.toFinset (by simpa using hT_sub)
      have : hT_fin.toFinset.card = n + 2 := by rw [← Set.ncard_coe_finset]; simpa using hT
      omega
    let C_set : Set (Fin p) := {c : Fin p | x ∈ 𝒲 c}
    choose r_of hr_of using fun c : C_set ↦ mem_iUnion.mp c.property
    let φ : C_set → R := fun c ↦ ⟨r_of c, c.val, hr_of c⟩
    have hφ_inj : Function.Injective φ := fun c₁ c₂ h ↦ by
      have hreq : r_of c₁ = r_of c₂ := congrArg Subtype.val h
      apply Subtype.ext; by_contra hne
      exact Set.disjoint_left.mp (hU_disj _ _ hne) (hr_of c₁).1 (hreq ▸ (hr_of c₂).1)
    have hC_card : C_set.ncard ≤ R.ncard := by
      let _ : Finite R := hR_fin.to_subtype
      have h1 : (Set.univ : Set C_set).ncard ≤ (Set.univ : Set R).ncard := by
        rw [← Set.ncard_image_of_injective _ hφ_inj]
        exact Set.ncard_le_ncard (subset_univ _)
      rwa [Set.ncard_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_coe_set_eq] at h1
    exact hC_card.trans hR_card

private lemma hasCoveringDimLE_zero_of_sigmaDiscrete_isClopen_basis
    {Z : Type u} [TopologicalSpace Z] {ι : Type u} (D_Z : ℕ → ι → Set Z)
    (hDZ_clopen : ∀ r i, IsClopen (D_Z r i))
    (hDZ_lf : ∀ r, LocallyFinite (D_Z r))
    (hDZ_disj : ∀ r, Pairwise (Disjoint on D_Z r))
    (hDZ_basis : ∀ U : Set Z, IsOpen U → ∀ x ∈ U, ∃ r i, x ∈ D_Z r i ∧ D_Z r i ⊆ U) :
    HasCoveringDimLE Z 0 := by
  have hPZ_clopen (r : ℕ) : IsClopen (⋃ i : ι, D_Z r i) :=
    ⟨(hDZ_lf r).isClosed_iUnion fun i ↦ (hDZ_clopen r i).1,
      isOpen_iUnion fun i ↦ (hDZ_clopen r i).2⟩
  refine hasCoveringDimLE_of_sigmaDiscrete_basis_separators D_Z (fun r _ i ↦ D_Z r i)
    (fun r i ↦ (hDZ_clopen r i).2) hDZ_disj hDZ_basis
    (fun r i _ hz ↦ mem_iUnion.mpr ⟨0, hz⟩)
    (fun r _ ↦ ⋃ i : ι, D_Z r i) (fun r _ ↦ (⋃ i : ι, D_Z r i)ᶜ)
    (fun r _ ↦ ⟨(hPZ_clopen r).2, (hPZ_clopen r).1.isOpen_compl, disjoint_compl_right⟩)
    (fun r _ i _ hz ↦ mem_iUnion.mpr ⟨i, hz⟩) (fun _ _ _ hz ↦ hz) fun x ↦ ?_
  have hempty : {q : ℕ × ℕ | x ∉ (⋃ i, D_Z q.1 i) ∪ (⋃ i, D_Z q.1 i)ᶜ} = ∅ :=
    eq_empty_of_forall_notMem fun q hq ↦ hq (em _)
  rw [hempty]; simp

private lemma exists_isOpen_between_of_hasCoveringDimLE_succ
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    {n : ℕ} (hY : HasCoveringDimLE Y (n + 1))
    {A U : Set Y} (hAc : IsClosed A) (hUo : IsOpen U) (hAU : A ⊆ U) :
    ∃ V : Set Y, IsOpen V ∧ A ⊆ V ∧ closure V ⊆ U ∧
      HasCoveringDimLE (frontier V) n := by
  obtain ⟨ι, D, K, hDo, hDlf, hD_disj, hD_basis, hKc, hKD, hK_cov⟩ :=
    exists_sigmaDiscrete_isOpen_isClosed_basis Y
  let A_seq : ℕ → Set Y :=
    Nat.rec A fun s _ ↦ ⋃ i, K (Nat.unpair s).1 (Nat.unpair s).2 i
  let B_seq : ℕ → Set Y :=
    Nat.rec Uᶜ fun s _ ↦ (⋃ i, D (Nat.unpair s).1 i)ᶜ
  have hAB_seq : ∀ r : ℕ,
      IsClosed (A_seq r) ∧ IsClosed (B_seq r) ∧ Disjoint (A_seq r) (B_seq r) := fun r ↦ by
    cases r with
    | zero => exact ⟨hAc, hUo.isClosed_compl, disjoint_compl_right_iff_subset.mpr hAU⟩
    | succ s =>
      exact ⟨((hDlf _).subset (hKD _ _)).isClosed_iUnion (hKc _ _),
        (isOpen_iUnion (hDo _)).isClosed_compl,
        disjoint_compl_right_iff_subset.mpr (iUnion_mono (hKD _ _))⟩
  obtain ⟨P', Q', hP'o, hQ'o, hAP', hBQ', hPQ'_disj, hPQ'_card⟩ :=
    exists_isOpen_seq_of_hasCoveringDimLE hY A_seq B_seq hAB_seq
  have hclP : closure (P' 0) ⊆ (Q' 0)ᶜ :=
    (hQ'o 0).isClosed_compl.closure_subset_iff.mpr (hPQ'_disj 0).subset_compl_right
  refine ⟨P' 0, hP'o 0, hAP' 0, hclP.trans (compl_subset_comm.mp (hBQ' 0)), ?_⟩
  let L := frontier (P' 0)
  refine hasCoveringDimLE_of_sigmaDiscrete_basis_separators
    (fun k i ↦ (Subtype.val : L → Y) ⁻¹' D k i)
    (fun k m i ↦ (Subtype.val : L → Y) ⁻¹' K k m i)
    (fun k i ↦ (hDo k i).preimage continuous_subtypeVal)
    (fun k i j hij ↦ (hD_disj k hij).preimage _)
    (fun U_sub hUo_sub x hxU ↦ ?_)
    (fun k i z hz ↦ ?_)
    (fun k m ↦ (Subtype.val : L → Y) ⁻¹' P' (Nat.pair k m + 1))
    (fun k m ↦ (Subtype.val : L → Y) ⁻¹' Q' (Nat.pair k m + 1))
    (fun k m ↦ ⟨(hP'o _).preimage continuous_subtypeVal,
      (hQ'o _).preimage continuous_subtypeVal, (hPQ'_disj _).preimage _⟩)
    (fun k m i z hzK ↦ hAP' (Nat.pair k m + 1) (by
      dsimp only [A_seq]; rw [Nat.unpair_pair]; exact mem_iUnion.mpr ⟨i, hzK⟩))
    (fun k m z hz ↦ hBQ' (Nat.pair k m + 1) (by
      dsimp only [B_seq]; rw [Nat.unpair_pair]
      exact fun hyD ↦ hz (let ⟨i, hyi⟩ := mem_iUnion.mp hyD; mem_iUnion.mpr ⟨i, hyi⟩)))
    (fun x ↦ ?_)
  · obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo_sub
    obtain ⟨k, i, hxD, hDW⟩ := hD_basis W hWo x.val hxU
    exact ⟨k, i, hxD, fun z hz ↦ hDW hz⟩
  · obtain ⟨m, hzK⟩ := mem_iUnion.mp (hK_cov k i hz)
    exact mem_iUnion.mpr ⟨m, hzK⟩
  · have hx_fr : x.val ∈ closure (P' 0) \ P' 0 := (hP'o 0).frontier_eq ▸ x.property
    have h0_mem : (0 : ℕ) ∈ {r : ℕ | x.val ∉ P' r ∪ Q' r} := by
      rw [mem_ofPred_eq, mem_union, not_or]
      exact ⟨hx_fr.2, fun hxQ ↦ hclP hx_fr.1 hxQ⟩
    let S_L : Set (ℕ × ℕ) :=
      {q : ℕ × ℕ | x.val ∉ P' (Nat.pair q.1 q.2 + 1) ∪ Q' (Nat.pair q.1 q.2 + 1)}
    let S_Y : Set ℕ := {r : ℕ | x.val ∉ P' r ∪ Q' r}
    let f : ℕ × ℕ → ℕ := fun q ↦ Nat.pair q.1 q.2 + 1
    have hf_inj : Function.Injective f := fun a b h ↦ by
      have hp := Nat.pair_eq_pair.mp (Nat.succ_inj.mp h)
      exact Prod.ext hp.1 hp.2
    have hf_sub : f '' S_L ⊆ S_Y \ {0} := by
      rintro _ ⟨q, hq, rfl⟩; exact ⟨hq, Nat.succ_ne_zero _⟩
    have hSL_fin : S_L.Finite :=
      (((hPQ'_card x.val).1.subset Set.sdiff_subset).subset hf_sub).of_finite_image hf_inj.injOn
    have hle : S_L.ncard ≤ (S_Y \ {0}).ncard := by
      rw [← Set.ncard_image_of_injective S_L hf_inj]
      exact Set.ncard_le_ncard hf_sub ((hPQ'_card x.val).1.subset Set.sdiff_subset)
    have hdiff : (S_Y \ {0}).ncard = S_Y.ncard - 1 := Set.ncard_sdiff_singleton_of_mem h0_mem
    have hSY_le : S_Y.ncard ≤ n + 1 := (hPQ'_card x.val).2
    refine ⟨hSL_fin, ?_⟩
    change S_L.ncard ≤ n
    omega

/-- **Ostrand decomposition theorem** (Engelking, *Theory of Dimensions*, Theorem 4.1.17):
every metrizable space $Y$ with $\dim Y \le n$ can be written as a union of $n + 1$
zero-dimensional subspaces $E_0, \dots, E_n$. -/
theorem HasCoveringDimLE.exists_iUnion_hasCoveringDimLE_zero_of_metrizable
    {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y] :
    ∀ {n : ℕ}, HasCoveringDimLE Y n →
      ∃ E : Fin (n + 1) → Set Y,
        (⋃ r : Fin (n + 1), E r) = Set.univ ∧
        ∀ r : Fin (n + 1), HasCoveringDimLE (E r) 0
  | 0, hY =>
    ⟨fun _ ↦ Set.univ, iUnion_const Set.univ, fun _ ↦
      ((Homeomorph.Set.univ Y).hasCoveringDimLE 0).mpr hY⟩
  | n + 1, hY => by
    obtain ⟨ι, D, K, hDo, hDlf, hD_disj, hD_basis, hKc, hKD, hK_cov⟩ :=
      exists_sigmaDiscrete_isOpen_isClosed_basis Y
    choose V hVo hKV hVcl hVfr using fun (k m : ℕ) ↦
      exists_isOpen_between_of_hasCoveringDimLE_succ hY
        (((hDlf k).subset (hKD k m)).isClosed_iUnion (hKc k m))
        (isOpen_iUnion (hDo k))
        (iUnion_mono (hKD k m))
    let F : Set Y := ⋃ (k : ℕ) (m : ℕ), frontier (V k m)
    have hF_dim : HasCoveringDimLE F n := by
      refine hasCoveringDimLE_of_countable_isClosed_cover (ι := ℕ × ℕ)
        (F := fun p ↦ (Subtype.val : F → Y) ⁻¹' frontier (V p.1 p.2))
        (fun _ ↦ isClosed_frontier.preimage continuous_subtypeVal) ?_ fun p ↦ ?_
      · ext x; simp only [mem_iUnion, Prod.exists, mem_preimage, mem_univ, iff_true]
        exact mem_iUnion₂.mp x.property
      · have hsub : frontier (V p.1 p.2) ⊆ F :=
          subset_iUnion_of_subset p.1 (subset_iUnion (fun m ↦ frontier (V p.1 m)) p.2)
        exact ((Set.subtypePreimageHomeomorph hsub).hasCoveringDimLE n).mpr (hVfr p.1 p.2)
    let Z : Set Y := Fᶜ
    have hZ_dim : HasCoveringDimLE Z 0 := by
      let D_Z (r : ℕ) (i : ι) : Set Z :=
        (Subtype.val : Z → Y) ⁻¹' (D (Nat.unpair r).1 i ∩ V (Nat.unpair r).1 (Nat.unpair r).2)
      refine hasCoveringDimLE_zero_of_sigmaDiscrete_isClopen_basis D_Z (fun r i ↦ ?_)
        (fun r z ↦ ?_)
        (fun r i j hij ↦
          ((hD_disj (Nat.unpair r).1 hij).mono inter_subset_left inter_subset_left).preimage _)
        (fun U_sub hUo_sub x hxU ↦ ?_)
      · let k := (Nat.unpair r).1; let m := (Nat.unpair r).2
        refine ⟨?_, ((hDo k i).inter (hVo k m)).preimage continuous_subtypeVal⟩
        have hcl_eq : (Subtype.val : Z → Y) ⁻¹' (closure (D k i) ∩ closure (V k m)) = D_Z r i := by
          ext ⟨y, hyZ⟩
          simp only [D_Z, k, m, mem_preimage, mem_inter_iff]
          refine ⟨fun ⟨hyclD, hyclV⟩ ↦ ⟨?_, ?_⟩, fun ⟨hyD, hyV⟩ ↦
            ⟨subset_closure hyD, subset_closure hyV⟩⟩
          · obtain ⟨j, hyDj⟩ := mem_iUnion.mp (hVcl k m hyclV)
            by_cases hji : j = i
            · exact hji ▸ hyDj
            · exact False.elim (Set.disjoint_left.mp
                (subset_compl_iff_disjoint_right.mp
                  ((hDo k j).isClosed_compl.closure_subset_iff.mpr
                    (hD_disj k (Ne.symm hji)).subset_compl_right)) hyclD hyDj)
          · by_contra hyV
            exact hyZ (mem_iUnion₂.mpr ⟨k, m, hyclV, (hVo k m).interior_eq.symm ▸ hyV⟩)
        rw [← hcl_eq]
        exact (isClosed_closure.inter isClosed_closure).preimage continuous_subtypeVal
      · obtain ⟨U_nhd, hU_nhd, hU_fin⟩ := hDlf (Nat.unpair r).1 z.val
        exact ⟨(Subtype.val : Z → Y) ⁻¹' U_nhd,
          continuous_subtypeVal.continuousAt.preimage_mem_nhds hU_nhd,
          hU_fin.subset fun i ⟨w, hwD, hwU⟩ ↦ ⟨w.val, hwD.1, hwU⟩⟩
      · obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo_sub
        obtain ⟨k, i, hxD, hDW⟩ := hD_basis W hWo x.val hxU
        obtain ⟨m, hxK⟩ := mem_iUnion.mp (hK_cov k i hxD)
        refine ⟨Nat.pair k m, i, ?_, fun z hz ↦ ?_⟩
        · dsimp only [D_Z]; rw [Nat.unpair_pair]
          exact ⟨hxD, hKV k m (mem_iUnion.mpr ⟨i, hxK⟩)⟩
        · dsimp only [D_Z] at hz; rw [Nat.unpair_pair] at hz; exact hDW hz.1
    obtain ⟨E_F, hEF_cov, hEF_dim⟩ :=
      HasCoveringDimLE.exists_iUnion_hasCoveringDimLE_zero_of_metrizable hF_dim
    let E : Fin (n + 2) → Set Y :=
      Fin.lastCases Z fun r ↦ (Subtype.val : F → Y) '' E_F r
    refine ⟨E, eq_univ_of_forall fun y ↦ ?_, fun r ↦ ?_⟩
    · by_cases hyF : y ∈ F
      · obtain ⟨r, hyr⟩ := mem_iUnion.mp (hEF_cov ▸ mem_univ (⟨y, hyF⟩ : F))
        refine mem_iUnion.mpr ⟨r.castSucc, ?_⟩
        dsimp only [E]; rw [Fin.lastCases_castSucc]; exact ⟨⟨y, hyF⟩, hyr, rfl⟩
      · refine mem_iUnion.mpr ⟨Fin.last (n + 1), ?_⟩
        dsimp only [E]; rw [Fin.lastCases_last]; exact hyF
    · refine Fin.lastCases (motive := fun r ↦ HasCoveringDimLE (E r) 0) ?_ (fun r ↦ ?_) r
      · have heq : E (Fin.last (n + 1)) = Z := Fin.lastCases_last
        exact ((Homeomorph.setCongr heq).hasCoveringDimLE 0).mpr hZ_dim
      · have heq : E r.castSucc = (Subtype.val : F → Y) '' E_F r := Fin.lastCases_castSucc r
        exact ((Homeomorph.setCongr heq).hasCoveringDimLE 0).mpr
          (((Set.subtypeImageHomeomorph (E_F r)).hasCoveringDimLE 0).mp (hEF_dim r))

end OstrandDecomposition

/-! ### Part 3: Hurewicz Dimension-Lowering Mapping Theorem -/

section HurewiczMapping

/-- **Hurewicz dimension-lowering mapping theorem** (Engelking, *Theory of Dimensions*,
Theorem 3.3.10): if $f : X \to Y$ is a continuous closed map with finite fibers from a
completely normal space $X$ to a metrizable space $Y$, and $\dim Y \le n$, then $\dim X \le n$. -/
theorem HasCoveringDimLE.of_isClosedMap_finite_fibers
    {X Y : Type*} [TopologicalSpace X] [CompletelyNormalSpace X]
    [TopologicalSpace Y] [MetrizableSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_closed : IsClosedMap f)
    (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite) {n : ℕ} (hY : HasCoveringDimLE Y n) :
    HasCoveringDimLE X n := by
  obtain ⟨E, hE_cov, hE_dim⟩ := hY.exists_iUnion_hasCoveringDimLE_zero_of_metrizable
  let F : Fin (n + 1) → Set X := fun r ↦ f ⁻¹' (E r)
  have hF_cov : (⋃ r : Fin (n + 1), F r) = Set.univ := by
    rw [← preimage_iUnion, hE_cov, preimage_univ]
  refine HasCoveringDimLE.of_fin_iUnion_zero_of_completelyNormal hF_cov fun r ↦ ?_
  let fr : F r → E r := fun x ↦ ⟨f x.val, x.property⟩
  have hfr_closed : IsClosedMap fr := fun C hC ↦ by
    obtain ⟨K, hK_closed, rfl⟩ := isClosed_induced_iff.mp hC
    rw [isClosed_induced_iff]
    refine ⟨f '' K, hf_closed K hK_closed, ?_⟩
    ext z; simp only [mem_preimage, mem_image]
    exact ⟨fun ⟨x, hxK, hxy⟩ ↦ ⟨⟨x, show x ∈ F r by change f x ∈ E r; rw [hxy]; exact z.property⟩,
      hxK, Subtype.ext hxy⟩, fun ⟨⟨x, _⟩, hxK, hxy⟩ ↦ ⟨x, hxK, congrArg Subtype.val hxy⟩⟩
  exact HasCoveringDimLE.of_isClosedMap_finite_fibers_zero
    ((hf_cont.comp continuous_subtypeVal).subtype_mk fun x ↦ x.property) hfr_closed
    (fun z ↦ ((hf_fin z.val).preimage Subtype.val_injective.injOn).subset fun _ hx ↦
      congrArg Subtype.val (mem_singleton_iff.mp hx)) (hE_dim r)

/-- Corollary of Hurewicz's dimension-lowering mapping theorem in `WithBot ℕ∞`:
for any continuous closed map $f : X \to Y$ with finite fibers from a completely normal space
$X$ to a metrizable space $Y$, $\dim X \le \dim Y$. -/
theorem coveringDim_le_of_isClosedMap_finite_fibers
    {X Y : Type*} [TopologicalSpace X] [CompletelyNormalSpace X]
    [TopologicalSpace Y] [MetrizableSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_closed : IsClosedMap f)
    (hf_fin : ∀ y : Y, (f ⁻¹' {y}).Finite) :
    coveringDim X ≤ coveringDim Y :=
  coveringDim_le_of_isEmpty_of_forall_nat
    (fun hbot ↦ by have : IsEmpty Y := coveringDim_eq_bot_iff.mp hbot; exact Function.isEmpty f)
    (fun _ hn ↦ (coveringDim_le_iff.mp hn.le).of_isClosedMap_finite_fibers hf_cont hf_closed hf_fin)

end HurewiczMapping

/-! ### Part 4: Metrizable Product Dimension and Strong Countable-Dimensionality -/

section MetrizableProduct

private lemma exists_isOpen_between_of_hasCoveringDimLE
    {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    {m : ℕ} (hY : HasCoveringDimLE Y m)
    {A U : Set Y} (hAc : IsClosed A) (hUo : IsOpen U) (hAU : A ⊆ U) :
    ∃ V : Set Y, IsOpen V ∧ A ⊆ V ∧ closure V ⊆ U ∧
      (m = 0 → frontier V = ∅) ∧
      (∀ d : ℕ, m = d + 1 → HasCoveringDimLE (frontier V) d) := by
  rcases m with _ | d
  · obtain ⟨C, hCc, hAC, hCU⟩ := ultranormalSpace_iff.mp
      (hasCoveringDimLE_zero_iff_ultranormalSpace.mp hY) hAc hUo.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hAU)
    exact ⟨C, hCc.2, hAC, hCc.1.closure_eq.symm ▸ disjoint_compl_right_iff_subset.mp hCU,
      fun _ ↦ hCc.frontier_eq, fun _ h ↦ absurd h.symm (Nat.succ_ne_zero _)⟩
  · obtain ⟨V, hVo, hAV, hVcl, hfr⟩ := exists_isOpen_between_of_hasCoveringDimLE_succ hY hAc hUo hAU
    exact ⟨V, hVo, hAV, hVcl, fun h ↦ absurd h (Nat.succ_ne_zero _),
      fun d' hd' ↦ Nat.succ.inj hd' ▸ hfr⟩

private lemma hasCoveringDimLE_prod_zero_of_metrizable
    {X Y : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [TopologicalSpace Y] [MetrizableSpace Y]
    (hX : HasCoveringDimLE X 0) (hY : HasCoveringDimLE Y 0) :
    HasCoveringDimLE (X × Y) 0 := by
  obtain ⟨ιX, DX, KX, hDXo, hDXlf, hDX_disj, hDX_basis, hKXc, hKXD, hKX_cov⟩ :=
    exists_sigmaDiscrete_isOpen_isClosed_basis X
  obtain ⟨ιY, DY, KY, hDYo, hDYlf, hDY_disj, hDY_basis, hKYc, hKYD, hKY_cov⟩ :=
    exists_sigmaDiscrete_isOpen_isClosed_basis Y
  choose CX hCXc hBCX hCDX using fun (k m : ℕ) ↦
    ultranormalSpace_iff.mp (hasCoveringDimLE_zero_iff_ultranormalSpace.mp hX)
      (((hDXlf k).subset (hKXD k m)).isClosed_iUnion (hKXc k m))
      (isOpen_iUnion (hDXo k)).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (iUnion_mono (hKXD k m)))
  choose CY hCYc hBCY hCDY using fun (k m : ℕ) ↦
    ultranormalSpace_iff.mp (hasCoveringDimLE_zero_iff_ultranormalSpace.mp hY)
      (((hDYlf k).subset (hKYD k m)).isClosed_iUnion (hKYc k m))
      (isOpen_iUnion (hDYo k)).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (iUnion_mono (hKYD k m)))
  let D (r : ℕ) (p : ιX × ιY) : Set (X × Y) := DX (Nat.unpair r).1 p.1 ×ˢ DY (Nat.unpair r).2 p.2
  let K (r s : ℕ) (p : ιX × ιY) : Set (X × Y) :=
    KX (Nat.unpair r).1 (Nat.unpair s).1 p.1 ×ˢ KY (Nat.unpair r).2 (Nat.unpair s).2 p.2
  let P (r s : ℕ) : Set (X × Y) :=
    CX (Nat.unpair r).1 (Nat.unpair s).1 ×ˢ CY (Nat.unpair r).2 (Nat.unpair s).2
  refine hasCoveringDimLE_of_sigmaDiscrete_basis_separators D K
    (fun r p ↦ (hDXo _ p.1).prod (hDYo _ p.2))
    (fun r p₁ p₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      by_cases h1 : p₁.1 = p₂.1
      · exact Set.disjoint_left.mp (hDY_disj _ fun h2 ↦ hne (Prod.ext h1 h2)) hz₁.2 hz₂.2
      · exact Set.disjoint_left.mp (hDX_disj _ h1) hz₁.1 hz₂.1)
    (fun U hUo z hzU ↦ ?_) (fun r p z hz ↦ ?_) P (fun r s ↦ (P r s)ᶜ)
    (fun r s ↦ ⟨((hCXc _ _).prod (hCYc _ _)).2, ((hCXc _ _).prod (hCYc _ _)).1.isOpen_compl,
      disjoint_compl_right⟩)
    (fun r s p z hzK ↦ ⟨hBCX _ _ (mem_iUnion.mpr ⟨p.1, hzK.1⟩),
      hBCY _ _ (mem_iUnion.mpr ⟨p.2, hzK.2⟩)⟩)
    (fun r s z hzD hzP ↦ hzD (by
      obtain ⟨α, hxα⟩ := mem_iUnion.mp (disjoint_compl_right_iff_subset.mp (hCDX _ _) hzP.1)
      obtain ⟨β, hyβ⟩ := mem_iUnion.mp (disjoint_compl_right_iff_subset.mp (hCDY _ _) hzP.2)
      exact mem_iUnion.mpr ⟨(α, β), hxα, hyβ⟩))
    (fun z ↦ ?_)
  · obtain ⟨U₁, U₂, hU₁o, hU₂o, hz₁, hz₂, hprod⟩ := isOpen_prod_iff.mp hUo z.1 z.2 hzU
    obtain ⟨k₁, α, hxα, hαU⟩ := hDX_basis U₁ hU₁o z.1 hz₁
    obtain ⟨k₂, β, hyβ, hβU⟩ := hDY_basis U₂ hU₂o z.2 hz₂
    refine ⟨Nat.pair k₁ k₂, (α, β), ?_, fun w hw ↦ hprod ?_⟩
    · dsimp only [D]; rw [Nat.unpair_pair]; exact ⟨hxα, hyβ⟩
    · dsimp only [D] at hw; rw [Nat.unpair_pair] at hw; exact ⟨hαU hw.1, hβU hw.2⟩
  · obtain ⟨m₁, hxm⟩ := mem_iUnion.mp (hKX_cov _ p.1 hz.1)
    obtain ⟨m₂, hym⟩ := mem_iUnion.mp (hKY_cov _ p.2 hz.2)
    refine mem_iUnion.mpr ⟨Nat.pair m₁ m₂, ?_⟩
    dsimp only [K]; rw [Nat.unpair_pair]; exact ⟨hxm, hym⟩
  · have hempty : {q : ℕ × ℕ | z ∉ P q.1 q.2 ∪ (P q.1 q.2)ᶜ} = ∅ :=
      eq_empty_of_forall_notMem fun q hq ↦ hq (em _)
    rw [hempty]; simp

private lemma hasCoveringDimLE_prod_of_metrizable_aux :
    ∀ (N : ℕ) {X : Type u} {Y : Type v} [TopologicalSpace X] [MetrizableSpace X]
      [TopologicalSpace Y] [MetrizableSpace Y] {m n : ℕ}, m + n = N →
      HasCoveringDimLE X m → HasCoveringDimLE Y n → HasCoveringDimLE (X × Y) (m + n)
  | 0, X, Y, _, _, _, _, m, n, hmn, hX, hY => by
    obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    exact hasCoveringDimLE_prod_zero_of_metrizable hX hY
  | d + 1, X, Y, _, _, _, _, m, n, hmn, hX, hY => by
    obtain ⟨ιX, DX, KX, hDXo, hDXlf, hDX_disj, hDX_basis, hKXc, hKXD, hKX_cov⟩ :=
      exists_sigmaDiscrete_isOpen_isClosed_basis X
    obtain ⟨ιY, DY, KY, hDYo, hDYlf, hDY_disj, hDY_basis, hKYc, hKYD, hKY_cov⟩ :=
      exists_sigmaDiscrete_isOpen_isClosed_basis Y
    choose VX hVXo hKXV hVXcl hVX_zero hVX_succ using fun (k r : ℕ) ↦
      exists_isOpen_between_of_hasCoveringDimLE hX
        (((hDXlf k).subset (hKXD k r)).isClosed_iUnion (hKXc k r))
        (isOpen_iUnion (hDXo k)) (iUnion_mono (hKXD k r))
    choose VY hVYo hKYV hVYcl hVY_zero hVY_succ using fun (l s : ℕ) ↦
      exists_isOpen_between_of_hasCoveringDimLE hY
        (((hDYlf l).subset (hKYD l s)).isClosed_iUnion (hKYc l s))
        (isOpen_iUnion (hDYo l)) (iUnion_mono (hKYD l s))
    have hVXfr (k r : ℕ) : HasCoveringDimLE (frontier (VX k r) × Y) d := by
      rcases m with _ | m'
      · have : IsEmpty (frontier (VX k r) × Y) :=
          ⟨fun p ↦ by simpa [hVX_zero k r rfl] using p.1.property⟩
        exact hasCoveringDimLT_of_isEmpty _ (d + 1)
      · have hm'n : m' + n = d := by omega
        rw [← hm'n]; exact hasCoveringDimLE_prod_of_metrizable_aux d hm'n (hVX_succ k r m' rfl) hY
    have hVYfr (l s : ℕ) : HasCoveringDimLE (X × frontier (VY l s)) d := by
      rcases n with _ | n'
      · have : IsEmpty (X × frontier (VY l s)) :=
          ⟨fun p ↦ by simpa [hVY_zero l s rfl] using p.2.property⟩
        exact hasCoveringDimLT_of_isEmpty _ (d + 1)
      · have hmn' : m + n' = d := by omega
        rw [← hmn']; exact hasCoveringDimLE_prod_of_metrizable_aux d hmn' hX (hVY_succ l s n' rfl)
    let G : (ℕ × ℕ) ⊕ (ℕ × ℕ) → Set (X × Y) :=
      Sum.elim (fun p ↦ frontier (VX p.1 p.2) ×ˢ Set.univ)
        (fun q ↦ Set.univ ×ˢ frontier (VY q.1 q.2))
    let F : Set (X × Y) := ⋃ i, G i
    have hF_dim : HasCoveringDimLE F d := by
      refine hasCoveringDimLE_of_countable_isClosed_cover
        (ι := (ℕ × ℕ) ⊕ (ℕ × ℕ)) (F := fun i ↦ (Subtype.val : F → X × Y) ⁻¹' G i)
        (fun i ↦ (by
          cases i with
          | inl _ => exact isClosed_frontier.prod isClosed_univ
          | inr _ => exact isClosed_univ.prod isClosed_frontier : IsClosed (G i)).preimage
          continuous_subtypeVal)
        (ext fun z ↦ by
          simp only [F, mem_iUnion, mem_preimage, mem_univ, iff_true]; exact mem_iUnion.mp
              z.property)
        fun i ↦ ((Set.subtypePreimageHomeomorph (subset_iUnion G i)).hasCoveringDimLE d).mpr ?_
      cases i with
      | inl p =>
        dsimp only [G]
        exact (((Homeomorph.Set.prod (frontier (VX p.1 p.2)) (Set.univ : Set Y)).trans
          (Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.Set.univ Y))).hasCoveringDimLE
          d).mpr (hVXfr p.1 p.2)
      | inr q =>
        dsimp only [G]
        exact (((Homeomorph.Set.prod (Set.univ : Set X) (frontier (VY q.1 q.2))).trans
          (Homeomorph.prodCongr (Homeomorph.Set.univ X) (Homeomorph.refl _))).hasCoveringDimLE
          d).mpr (hVYfr q.1 q.2)
    let Z : Set (X × Y) := Fᶜ
    have hZ_dim : HasCoveringDimLE Z 0 := by
      let quad (a : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
        (Nat.unpair (Nat.unpair a).1, Nat.unpair (Nat.unpair a).2)
      let unquad (k r l s : ℕ) : ℕ := Nat.pair (Nat.pair k r) (Nat.pair l s)
      have hquad_unquad (k r l s : ℕ) : quad (unquad k r l s) = ((k, r), (l, s)) := by
        simp [quad, unquad]
      let D_Z (a : ℕ) (p : ιX × ιY) : Set Z := (Subtype.val : Z → X × Y) ⁻¹'
        ((DX (quad a).1.1 p.1 ∩ VX (quad a).1.1 (quad a).1.2) ×ˢ
          (DY (quad a).2.1 p.2 ∩ VY (quad a).2.1 (quad a).2.2))
      refine hasCoveringDimLE_zero_of_sigmaDiscrete_isClopen_basis D_Z (fun a p ↦ ?_) (fun a z ↦ ?_)
        (fun a p₁ p₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
          by_cases h1 : p₁.1 = p₂.1
          · exact Set.disjoint_left.mp (hDY_disj _ fun h2 ↦ hne (Prod.ext h1 h2)) hz₁.2.1 hz₂.2.1
          · exact Set.disjoint_left.mp (hDX_disj _ h1) hz₁.1.1 hz₂.1.1)
        (fun U_sub hUo_sub z hzU ↦ ?_)
      · let k := (quad a).1.1; let r := (quad a).1.2
        let l := (quad a).2.1; let s := (quad a).2.2
        refine ⟨?_, (((hDXo k p.1).inter (hVXo k r)).prod
          ((hDYo l p.2).inter (hVYo l s))).preimage continuous_subtypeVal⟩
        have hcl_eq : (Subtype.val : Z → X × Y) ⁻¹'
            ((closure (DX k p.1) ∩ closure (VX k r)) ×ˢ
              (closure (DY l p.2) ∩ closure (VY l s))) = D_Z a p := by
          ext ⟨⟨x, y⟩, hzZ⟩; simp only [D_Z, k, r, l, s, mem_preimage, mem_prod, mem_inter_iff]
          refine ⟨fun ⟨⟨hxclD, hxclV⟩, ⟨hyclD, hyclV⟩⟩ ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
            fun ⟨⟨hxD, hxV⟩, ⟨hyD, hyV⟩⟩ ↦ ⟨⟨subset_closure hxD, subset_closure hxV⟩,
              ⟨subset_closure hyD, subset_closure hyV⟩⟩⟩
          · obtain ⟨α, hxα⟩ := mem_iUnion.mp (hVXcl k r hxclV)
            by_cases hα : α = p.1
            · exact hα ▸ hxα
            · exact False.elim (Set.disjoint_left.mp (subset_compl_iff_disjoint_right.mp
                ((hDXo k α).isClosed_compl.closure_subset_iff.mpr
                  (hDX_disj k (Ne.symm hα)).subset_compl_right)) hxclD hxα)
          · by_contra hxV; exact hzZ (mem_iUnion.mpr ⟨Sum.inl (k, r),
              ⟨hxclV, (hVXo k r).interior_eq.symm ▸ hxV⟩, mem_univ y⟩)
          · obtain ⟨β, hyβ⟩ := mem_iUnion.mp (hVYcl l s hyclV)
            by_cases hβ : β = p.2
            · exact hβ ▸ hyβ
            · exact False.elim (Set.disjoint_left.mp (subset_compl_iff_disjoint_right.mp
                ((hDYo l β).isClosed_compl.closure_subset_iff.mpr
                  (hDY_disj l (Ne.symm hβ)).subset_compl_right)) hyclD hyβ)
          · by_contra hyV; exact hzZ (mem_iUnion.mpr ⟨Sum.inr (l, s), mem_univ x,
              ⟨hyclV, (hVYo l s).interior_eq.symm ▸ hyV⟩⟩)
        rw [← hcl_eq]; exact ((isClosed_closure.inter isClosed_closure).prod
          (isClosed_closure.inter isClosed_closure)).preimage continuous_subtypeVal
      · obtain ⟨UX, hUX_nhds, hUX_fin⟩ := hDXlf (quad a).1.1 z.val.1
        obtain ⟨UY, hUY_nhds, hUY_fin⟩ := hDYlf (quad a).2.1 z.val.2
        refine ⟨(Subtype.val : Z → X × Y) ⁻¹' (UX ×ˢ UY),
          continuous_subtypeVal.continuousAt.preimage_mem_nhds
            (Filter.mem_of_superset ((isOpen_interior.prod isOpen_interior).mem_nhds
              ⟨mem_interior_iff_mem_nhds.mpr hUX_nhds, mem_interior_iff_mem_nhds.mpr hUY_nhds⟩)
              (Set.prod_mono interior_subset interior_subset)),
          (hUX_fin.prod hUY_fin).subset
            fun p ⟨w, hwD, hwU⟩ ↦ ⟨⟨w.val.1, hwD.1.1, hwU.1⟩, ⟨w.val.2, hwD.2.1, hwU.2⟩⟩⟩
      · obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo_sub
        obtain ⟨W₁, W₂, hW₁o, hW₂o, hz₁, hz₂, hprod⟩ := isOpen_prod_iff.mp hWo z.val.1 z.val.2 hzU
        obtain ⟨k, α, hxα, hαW⟩ := hDX_basis W₁ hW₁o z.val.1 hz₁
        obtain ⟨l, β, hyβ, hβW⟩ := hDY_basis W₂ hW₂o z.val.2 hz₂
        obtain ⟨r, hxr⟩ := mem_iUnion.mp (hKX_cov k α hxα)
        obtain ⟨s, hys⟩ := mem_iUnion.mp (hKY_cov l β hyβ)
        refine ⟨unquad k r l s, (α, β), ?_, fun w hw ↦ hprod ?_⟩
        · dsimp only [D_Z]; rw [hquad_unquad]
          exact ⟨⟨hxα, hKXV k r (mem_iUnion.mpr ⟨α, hxr⟩)⟩,
            ⟨hyβ, hKYV l s (mem_iUnion.mpr ⟨β, hys⟩)⟩⟩
        · dsimp only [D_Z] at hw; rw [hquad_unquad] at hw; exact ⟨hαW hw.1.1, hβW hw.2.1⟩
    rw [hmn]
    exact hasCoveringDimLE_union_zero_of_completelyNormal (union_compl_self F) hF_dim hZ_dim

/-- **Finite product dimension theorem** on metrizable spaces (Engelking, *Theory of Dimensions*,
Theorem 4.1.21): if $X$ and $Y$ are metrizable spaces with $\dim X \le m$ and $\dim Y \le n$,
then $\dim(X \times Y) \le m + n$. -/
theorem HasCoveringDimLE.prod_of_metrizable
    {X Y : Type*} [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Y] [MetrizableSpace Y]
    {m n : ℕ} (hX : HasCoveringDimLE X m) (hY : HasCoveringDimLE Y n) :
    HasCoveringDimLE (X × Y) (m + n) :=
  hasCoveringDimLE_prod_of_metrizable_aux (m + n) rfl hX hY

private def finSuccArrowHomeomorph (X : Type*) [TopologicalSpace X] (k : ℕ) :
    (Fin (k + 1) → X) ≃ₜ X × (Fin k → X) :=
  ((Homeomorph.piCongrLeft (finCongr (Nat.add_comm 1 k))).symm.trans
    (Fin.appendHomeomorph 1 k).symm).trans
      (Homeomorph.prodCongr (Homeomorph.funUnique (Fin 1) X) (Homeomorph.refl (Fin k → X)))

/-- **Finite power dimension bound** on metrizable spaces: if $\dim X \le d$, then
$\dim(X^k) \le k \cdot d$. -/
theorem HasCoveringDimLE.pi_of_metrizable
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] {d : ℕ} (hX : HasCoveringDimLE X d)
    (k : ℕ) : HasCoveringDimLE (Fin k → X) (k * d) := by
  induction k with
  | zero => simpa using (hasCoveringDimLE_zero_of_subsingleton (X := Fin 0 → X))
  | succ k ih =>
    have hmul : (k + 1) * d = d + k * d := by ring
    rw [hmul]; exact ((finSuccArrowHomeomorph X k).hasCoveringDimLE (d + k * d)).mpr
      (hX.prod_of_metrizable ih)

/-- Corollary of the finite power dimension bound in `WithBot ℕ∞`: for any metrizable space $X$
and $k \in \mathbb{N}$, $\dim(X^k) \le k \cdot \dim X$. -/
theorem coveringDim_fun_le_of_metrizable
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] (k : ℕ) :
    coveringDim (Fin k → X) ≤ k • coveringDim X := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [zero_smul]
    exact coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_subsingleton (X := Fin 0 → X))
  · cases hdim : coveringDim X using WithBot.recBotCoe with
    | bot =>
      have hX_emp : IsEmpty X := coveringDim_eq_bot_iff.mp hdim
      have : IsEmpty (Fin k → X) := ⟨fun f ↦ hX_emp.elim (f ⟨0, Nat.pos_of_ne_zero hk⟩)⟩
      rw [coveringDim_of_isEmpty (X := Fin k → X)]; exact bot_le
    | coe d =>
      cases d with
      | top =>
        rw [← WithBot.coe_nsmul, nsmul_eq_mul, ENat.mul_top (Nat.cast_ne_zero.mpr hk)]
        cases coveringDim (Fin k → X) using WithBot.recBotCoe with
        | bot => exact bot_le
        | coe _ => exact WithBot.coe_le_coe.mpr le_top
      | coe m =>
        have hX_le : HasCoveringDimLE X m := coveringDim_le_iff.mp hdim.le
        refine (coveringDim_le_iff.mpr (hX_le.pi_of_metrizable k)).trans_eq ?_
        rw [nsmul_eq_mul]; norm_cast

/-- **Locally finite closed sum theorem** for strong countable-dimensionality: if a topological
space $X$ is covered by a locally finite family of closed strongly countable-dimensional subspaces,
then $X$ is strongly countable-dimensional. -/
theorem LocallyFinite.isStronglyCountableDim_of_isClosed_cover
    {X ι : Type*} [TopologicalSpace X] {F : ι → Set X}
    (hLF : LocallyFinite F) (hF_closed : ∀ a, IsClosed (F a))
    (hF_cov : (⋃ a, F a) = Set.univ) (hF_scd : ∀ a, IsStronglyCountableDim (F a)) :
    IsStronglyCountableDim X := by
  classical
  choose G hG_prop hG_cov using hF_scd
  let C : ι → ℕ → Set X := fun a m ↦ (Subtype.val : F a → X) '' G a m
  have hC_closed (a : ι) (m : ℕ) : IsClosed (C a m) :=
    (hF_closed a).isClosedEmbedding_subtypeVal.isClosedMap _ (hG_prop a m).1
  have hC_fdim (a : ι) (m : ℕ) : HasFiniteCoveringDim (C a m) := by
    rcases (hG_prop a m).2 with ⟨d, hd⟩
    exact ⟨d, ((Set.subtypeImageHomeomorph (G a m)).hasCoveringDimLE d).mp hd⟩
  let Z : ℕ × ℕ → Set X := fun p ↦ ⋃ (a : ι) (_ : HasCoveringDimLE (C a p.1) p.2), C a p.1
  have hZ_lf (p : ℕ × ℕ) :
      LocallyFinite (fun a : {a : ι // HasCoveringDimLE (C a p.1) p.2} ↦ C a.val p.1) :=
    (hLF.comp_injective Subtype.val_injective).subset fun a ↦ Subtype.coe_image_subset (F a.val) _
  have hZ_eq (p : ℕ × ℕ) :
      Z p = ⋃ a : {a : ι // HasCoveringDimLE (C a p.1) p.2}, C a.val p.1 := by ext x; simp [Z]
  have hZ_scd (p : ℕ × ℕ) : IsStronglyCountableDim (Z p) := by
    refine isStronglyCountableDim_of_hasFiniteCoveringDim ⟨p.2, ?_⟩
    refine LocallyFinite.hasCoveringDimLE_of_isClosed_cover
      (F := fun a : {a : ι // HasCoveringDimLE (C a p.1) p.2} ↦
        (Subtype.val : Z p → X) ⁻¹' C a.val p.1)
      (fun z ↦ let ⟨U, hU, hfin⟩ := hZ_lf p z.val; ⟨(Subtype.val : Z p → X) ⁻¹' U,
        continuous_subtypeVal.continuousAt.preimage_mem_nhds hU,
        hfin.subset fun a ⟨w, hwF, hwU⟩ ↦ ⟨w.val, hwF, hwU⟩⟩)
      (fun a ↦ (hC_closed a.val p.1).preimage continuous_subtypeVal)
      (eq_univ_of_forall fun z ↦
        let ⟨a, ha, hza⟩ := mem_iUnion₂.mp z.property; mem_iUnion.mpr ⟨⟨a, ha⟩, hza⟩)
      fun a ↦ ((Set.subtypePreimageHomeomorph
          (subset_iUnion₂ a.val a.property)).hasCoveringDimLE p.2).mpr
        a.property
  refine isStronglyCountableDim_of_countable_isClosed_cover
    (fun p ↦ hZ_eq p ▸ (hZ_lf p).isClosed_iUnion fun a ↦ hC_closed a.val p.1) ?_ hZ_scd
  ext x; simp only [mem_iUnion, Prod.exists, mem_univ, iff_true]
  obtain ⟨a, hxa⟩ := mem_iUnion.mp (hF_cov ▸ mem_univ x)
  obtain ⟨m, hxm⟩ := mem_iUnion.mp (hG_cov a ▸ mem_univ (⟨x, hxa⟩ : F a))
  obtain ⟨d, hd⟩ := hC_fdim a m
  exact ⟨m, d, mem_iUnion₂.mpr ⟨a, hd, ⟨x, hxa⟩, hxm, rfl⟩⟩

private lemma IsStronglyCountableDim.prod_of_metrizable
    {X Y : Type*} [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Y] [MetrizableSpace Y]
    (hX : IsStronglyCountableDim X) (hY : IsStronglyCountableDim Y) :
    IsStronglyCountableDim (X × Y) := by
  rcases hX with ⟨F, hF, hF_cov⟩; rcases hY with ⟨G, hG, hG_cov⟩
  refine isStronglyCountableDim_of_countable_isClosed_cover
    (fun p : ℕ × ℕ ↦ (hF p.1).1.prod (hG p.2).1)
    (ext fun ⟨x, y⟩ ↦ by
      obtain ⟨m, hxm⟩ := mem_iUnion.mp (hF_cov ▸ mem_univ x)
      obtain ⟨n, hyn⟩ := mem_iUnion.mp (hG_cov ▸ mem_univ y)
      simp only [mem_iUnion, Prod.exists, mem_prod, mem_univ, iff_true]; exact ⟨m, n, hxm, hyn⟩)
    fun p : ℕ × ℕ ↦ let ⟨d₁, hd₁⟩ := (hF p.1).2; let ⟨d₂, hd₂⟩ := (hG p.2).2
      isStronglyCountableDim_of_hasFiniteCoveringDim ⟨d₁ + d₂,
        ((Homeomorph.Set.prod (F p.1) (G p.2)).hasCoveringDimLE (d₁ + d₂)).mpr
          (hd₁.prod_of_metrizable hd₂)⟩

/-- **Finite power preservation** of strong countable-dimensionality on metrizable spaces: if
$X$ is strongly countable-dimensional and metrizable, then $X^k$ is strongly
countable-dimensional for every $k \in \mathbb{N}$. -/
theorem IsStronglyCountableDim.pi_of_metrizable
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] (hX : IsStronglyCountableDim X) (k : ℕ) :
    IsStronglyCountableDim (Fin k → X) :=
  Nat.rec (isStronglyCountableDim_of_hasCoveringDimLE
      (hasCoveringDimLE_zero_of_subsingleton (X := Fin 0 → X)))
    (fun k ih ↦ ((finSuccArrowHomeomorph X k).isStronglyCountableDim_iff).mpr
      (hX.prod_of_metrizable ih)) k

end MetrizableProduct
