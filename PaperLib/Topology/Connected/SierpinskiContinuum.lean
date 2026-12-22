module

public import PaperLib.Topology.Connected.Continuum
public import PaperLib.Topology.Homeomorph.Homogeneous
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.ConnectedComponents

/-!
# Boundary Bumping, Sierpiński's Continuum Theorem, and Component Decompositions

This module develops continuum theory and point-set connectedness results under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), together with positive witnesses and
sharpness counterexamples:

1. **Janiszewski–Kuratowski Boundary Bumping Theorem**:
   On a compact Hausdorff connected space `X`, for any proper open subset `U ⊆ X` and `x ∈ U`,
   the connected component of `x` in `closure U` meets `frontier U`
   (`TopologicalSpace.boundary_bumping_connectedComponentIn`), as does the closure of the
   connected component of `x` in `U`
   (`TopologicalSpace.closure_connectedComponentIn_inter_frontier_nonempty`), together with the
   intrinsic subcontinuum forms (`TopologicalSpace.IsContinuum.boundary_bumping`,
   `TopologicalSpace.IsContinuum.boundary_bumping_inter_closure`).

2. **Sierpiński's Continuum Theorem (1918) and Countable-Target Constancy**:
   A compact Hausdorff connected space `X` cannot be partitioned into countably many ($> 1$)
   nonempty pairwise disjoint closed subsets
   (`TopologicalSpace.sierpinski_continuum_partition`,
   `TopologicalSpace.existsUnique_eq_univ_of_sierpinski_continuum_partition`,
   `TopologicalSpace.exists_eq_univ_of_sierpinski_continuum_partition`), and any continuum `K ⊆ X`
   in a Hausdorff space covered by countably many pairwise `K`-disjoint (or globally pairwise
   disjoint) closed sets indexed by `ℕ` or any countable type `ι` is contained in a single member
   (`TopologicalSpace.IsContinuum.sierpinski_partition`,
   `TopologicalSpace.IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint`,
   `TopologicalSpace.exists_eq_univ_of_iUnion_isClosed_pairwise_disjoint`,
   `TopologicalSpace.exists_subset_Icc_of_iUnion_isClosed_pairwise_disjoint`,
   `TopologicalSpace.exists_eq_univ_unitInterval_of_iUnion_isClosed_pairwise_disjoint`).
   Consequently, maps from continua with closed point fibers or continuous maps into countable
   $T_1$ spaces are constant
   (`TopologicalSpace.IsContinuum.exists_eqOn_const_of_isClosed_preimage_singleton`,
   `TopologicalSpace.IsContinuum.exists_eqOn_const_of_continuousOn`,
   `TopologicalSpace.exists_eq_const_of_continuous`,
   `TopologicalSpace.exists_eqOn_Icc_const_of_continuousOn`).

3. **Connected Unions, Dugundji's Complement Theorem, and Subcontinuum Enlargement**:
   Unions of connected sets meeting a connected core (`IsConnected.sUnion_of_forall_inter_nonempty`,
   `IsConnected.iUnion_of_forall_inter_nonempty`), Dugundji's complement-of-component
   connectedness theorem (`IsConnected.isConnected_compl_connectedComponentIn_compl`), and proper
   enlargement of a subcontinuum avoiding a closed set
   (`IsContinuum.exists_strict_superset_subcontinuum_disjoint`).

4. **Component Decomposition Spaces and Countably Infinite Continuum Partitions**:
   For a compact Hausdorff space `Y`, the component quotient `ConnectedComponents Y` is Hausdorff
   (`TopologicalSpace.t2Space_connectedComponents_of_compact_t2`), singletons
   `{ConnectedComponents.mk y}` are open iff `connectedComponent y` is clopen
   (`TopologicalSpace.isOpen_singleton_connectedComponents_mk_iff_isClopen`), and every countable
   infinite $T_1$ Baire space has infinitely many isolated points
   (`TopologicalSpace.infinite_isolatedPoints_of_countable_infinite_baire`). Consequently, in any
   partition of a compact Hausdorff space `Y` into countably many continua `C : ℕ → Set Y`, each
   `C n` is a connected component of `Y`
   (`TopologicalSpace.connectedComponent_eq_of_continuum_partition`) and infinitely many `C n` are
   clopen (`TopologicalSpace.infinite_isClopen_of_continuum_partition`), which rules out any such
   continuum partition on a compact Hausdorff topologically homogeneous space
   (`TopologicalSpace.not_exists_continuum_partition_of_compact_homogeneous`).

## Main declarations

- `TopologicalSpace.boundary_bumping_connectedComponentIn`,
  `TopologicalSpace.closure_connectedComponentIn_inter_frontier_nonempty`,
  `TopologicalSpace.IsContinuum.boundary_bumping`,
  `TopologicalSpace.IsContinuum.boundary_bumping_inter_closure`.
- `TopologicalSpace.sierpinski_continuum_partition`,
  `TopologicalSpace.existsUnique_eq_univ_of_sierpinski_continuum_partition`,
  `TopologicalSpace.exists_eq_univ_of_sierpinski_continuum_partition`,
  `TopologicalSpace.IsContinuum.sierpinski_partition`,
  `TopologicalSpace.IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint`,
  `TopologicalSpace.exists_eq_univ_of_iUnion_isClosed_pairwise_disjoint`,
  `TopologicalSpace.exists_subset_Icc_of_iUnion_isClosed_pairwise_disjoint`,
  `TopologicalSpace.exists_eq_univ_unitInterval_of_iUnion_isClosed_pairwise_disjoint`,
  `TopologicalSpace.IsContinuum.exists_eqOn_const_of_isClosed_preimage_singleton`,
  `TopologicalSpace.IsContinuum.exists_eqOn_const_of_continuousOn`,
  `TopologicalSpace.exists_eq_const_of_continuous`,
  `TopologicalSpace.exists_eqOn_Icc_const_of_continuousOn`.
- `TopologicalSpace.IsConnected.sUnion_of_forall_inter_nonempty`,
  `TopologicalSpace.IsConnected.iUnion_of_forall_inter_nonempty`,
  `TopologicalSpace.IsConnected.isConnected_compl_connectedComponentIn_compl`,
  `TopologicalSpace.IsContinuum.exists_strict_superset_subcontinuum_disjoint`.
- `TopologicalSpace.t2Space_connectedComponents_of_compact_t2`,
  `TopologicalSpace.isOpen_singleton_connectedComponents_mk_iff_isClopen`,
  `TopologicalSpace.infinite_isolatedPoints_of_countable_infinite_baire`,
  `TopologicalSpace.connectedComponent_eq_of_continuum_partition`,
  `TopologicalSpace.infinite_isClopen_of_continuum_partition`,
  `TopologicalSpace.not_exists_continuum_partition_of_compact_homogeneous`.
- Positive witnesses and sharpness counterexamples on `unitInterval`, `ℝ`, `Bool`,
  `CofiniteTopology ℕ`, `OnePoint ℕ × unitInterval`, `ℤ × UnitAddCircle`, `ℚ`, and `ℕ+`.

## References

* István Juhász, Jan van Mill, Lajos Soukup, *Condensations with extra properties*,
  arXiv:2511.13850 (2025) (source licensed under CC0 1.0).
-/

public section

namespace TopologicalSpace

open Function Set
open scoped Topology

section BoundaryBumping

variable {X : Type*} [TopologicalSpace X]

/-- **Janiszewski–Kuratowski Boundary Bumping Theorem**: in a compact Hausdorff connected space `X`,
if `U ⊆ X` is a proper open subset and `x ∈ U`, then the connected component of `x` in
`closure U` meets `frontier U`. -/
theorem boundary_bumping_connectedComponentIn [CompactSpace X] [T2Space X] [ConnectedSpace X]
    {U : Set X} (hU : IsOpen U) (hUne : U ≠ Set.univ) {x : X} (hx : x ∈ U) :
    (connectedComponentIn (closure U) x ∩ frontier U).Nonempty := by
  by_contra hdisj_ne
  have hdisj : Disjoint (connectedComponentIn (closure U) x) (frontier U) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hdisj_ne)
  let K : Set X := closure U
  have hxK : x ∈ K := subset_closure hx
  have : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let A₀ : Set K := connectedComponent (⟨x, hxK⟩ : K)
  let B₀ : Set K := (Subtype.val : K → X) ⁻¹' frontier U
  have hA₀_closed : IsClosed A₀ := isClosed_connectedComponent
  have hB₀_closed : IsClosed B₀ := isClosed_frontier.preimage continuous_subtypeVal
  have hAB_disj : Disjoint A₀ B₀ := by
    refine disjoint_left.mpr fun z hzA hzB ↦ ?_
    have hz_comp : (z : X) ∈ connectedComponentIn K x := by
      rw [connectedComponentIn_eq_image hxK]
      exact ⟨z, hzA, rfl⟩
    exact disjoint_left.mp hdisj hz_comp hzB
  have hA₀_sat : ∀ z ∈ A₀, connectedComponent z ⊆ A₀ := fun z hz ↦ by
    rw [← connectedComponent_eq hz]
  obtain ⟨K_A, K_B, hKA, _, hKAB_disj, _, hA_sub, hB_sub⟩ :=
    exists_isClopen_bipartition_of_saturated_isClosed hA₀_closed hB₀_closed hAB_disj hA₀_sat
  let M : Set X := Subtype.val '' K_A
  have hxM : x ∈ M := ⟨⟨x, hxK⟩, hA_sub mem_connectedComponent, rfl⟩
  have hM_closed : IsClosed M :=
    isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap K_A hKA.isClosed
  have hM_sub_U : M ⊆ U := by
    rintro _ ⟨z, hzKA, rfl⟩
    by_contra hzU
    have hz_fr : (z : X) ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨z.property, hzU⟩
    exact disjoint_left.mp hKAB_disj hzKA (hB_sub hz_fr)
  have hM_open : IsOpen M := by
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hKA.isOpen
    have hMW : M = W ∩ U := by
      ext y
      constructor
      · rintro ⟨z, hzKA, rfl⟩
        have hyW : (z : X) ∈ W := by rw [← hW_eq] at hzKA; exact hzKA
        exact ⟨hyW, hM_sub_U ⟨z, hzKA, rfl⟩⟩
      · rintro ⟨hyW, hyU⟩
        refine ⟨⟨y, subset_closure hyU⟩, ?_, rfl⟩
        rw [← hW_eq]
        exact hyW
    rw [hMW]
    exact hW_open.inter hU
  have hM_univ : M = Set.univ := IsClopen.eq_univ ⟨hM_closed, hM_open⟩ ⟨x, hxM⟩
  exact hUne (eq_univ_iff_forall.mpr fun y ↦ hM_sub_U (hM_univ ▸ mem_univ y))

/-- **Boundary Bumping Theorem (Open Component Closure Form)**: in a compact Hausdorff connected
space `X`, if `U ⊆ X` is a proper open subset and `x ∈ U`, then the closure of the connected
component of `x` in `U` meets `frontier U`. -/
theorem closure_connectedComponentIn_inter_frontier_nonempty [CompactSpace X] [T2Space X]
    [ConnectedSpace X] {U : Set X} (hU : IsOpen U) (hUne : U ≠ Set.univ) {x : X} (hx : x ∈ U) :
    (closure (connectedComponentIn U x) ∩ frontier U).Nonempty := by
  by_contra hdisj_ne
  have hdisj : Disjoint (closure (connectedComponentIn U x)) (frontier U) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hdisj_ne)
  let C : Set X := closure (connectedComponentIn U x)
  have hC_sub_U : C ⊆ U := by
    intro y hyC
    have hy_cl : y ∈ closure U := closure_mono (connectedComponentIn_subset U x) hyC
    by_contra hyU
    exact disjoint_left.mp hdisj hyC (hU.frontier_eq.symm ▸ ⟨hy_cl, hyU⟩)
  obtain ⟨y₀, hy₀⟩ := nonempty_compl.mpr hUne
  obtain ⟨V, W, hV_open, hW_open, hCV, hUcW, hVW_disj⟩ :=
    normal_separation isClosed_closure hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hC_sub_U)
  have hV_cl_sub : closure V ⊆ U := by
    have hdisj_cl : Disjoint (closure V) W := hVW_disj.closure_left hW_open
    exact fun y hy ↦ by_contra fun hyU ↦ disjoint_left.mp hdisj_cl hy (hUcW hyU)
  have hV_ne : V ≠ Set.univ := by
    intro hV_univ
    exact hy₀ (hV_cl_sub (subset_closure (hV_univ ▸ mem_univ y₀)))
  have hxV : x ∈ V := hCV (subset_closure (mem_connectedComponentIn hx))
  obtain ⟨z, hz_comp, hz_frV⟩ := boundary_bumping_connectedComponentIn hV_open hV_ne hxV
  have hcomp_sub : connectedComponentIn (closure V) x ⊆ connectedComponentIn U x :=
    connectedComponentIn_mono x hV_cl_sub
  have hz_C : z ∈ C := subset_closure (hcomp_sub hz_comp)
  have hz_C_eq : C = connectedComponentIn U x := by
    refine Subset.antisymm ?_ subset_closure
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) hC_sub_U
  have hz_U : z ∈ connectedComponentIn U x := hz_C_eq ▸ hz_C
  have hz_V : z ∈ V := hCV (subset_closure hz_U)
  exact (hV_open.frontier_eq.symm ▸ hz_frV).2 hz_V

/-- **Subcontinuum Boundary Bumping Theorem**: if `K ⊆ X` is a continuum in a Hausdorff space `X`,
`U ⊆ X` is open, `x ∈ K ∩ U`, and `¬ K ⊆ U`, then the connected component of `x` in
`closure (K ∩ U)` meets `frontier U`. -/
theorem IsContinuum.boundary_bumping [T2Space X] {K : Set X} (hK : IsContinuum K) {U : Set X}
    (hU : IsOpen U) {x : X} (hxK : x ∈ K) (hxU : x ∈ U) (hKU : ¬ K ⊆ U) :
    (connectedComponentIn (closure (K ∩ U)) x ∩ frontier U).Nonempty := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK.isConnected
  let U_K : Set K := (Subtype.val : K → X) ⁻¹' U
  have hU_K_open : IsOpen U_K := hU.preimage continuous_subtypeVal
  have hU_K_ne : U_K ≠ Set.univ := by
    intro heq
    apply hKU
    intro y hyK
    have hy : (⟨y, hyK⟩ : K) ∈ U_K := heq ▸ mem_univ _
    exact hy
  obtain ⟨z, hz_comp, hz_fr⟩ :=
    boundary_bumping_connectedComponentIn hU_K_open hU_K_ne (x := ⟨x, hxK⟩) hxU
  have himg_cl : Subtype.val '' closure U_K ⊆ closure (K ∩ U) := by
    refine (image_closure_subset_closure_image continuous_subtypeVal).trans ?_
    rw [Subtype.image_preimage_coe, inter_comm]
  have hz_comp_X : (z : X) ∈ connectedComponentIn (closure (K ∩ U)) x := by
    have hz_img : (z : X) ∈ Subtype.val '' connectedComponentIn (closure U_K) ⟨x, hxK⟩ :=
      ⟨z, hz_comp, rfl⟩
    have hsub := (continuous_subtypeVal.continuousOn.image_connectedComponentIn_subset
      (s := closure U_K) (a := ⟨x, hxK⟩) (subset_closure hxU))
    exact (hsub.trans (connectedComponentIn_mono x himg_cl)) hz_img
  have hz_fr_X : (z : X) ∈ frontier U := by
    rw [hU_K_open.frontier_eq] at hz_fr
    rw [hU.frontier_eq]
    exact ⟨(himg_cl.trans (closure_mono inter_subset_right)) ⟨z, hz_fr.1, rfl⟩, hz_fr.2⟩
  exact ⟨z.val, hz_comp_X, hz_fr_X⟩

/-- Corollary of `TopologicalSpace.IsContinuum.boundary_bumping` using `K ∩ closure U`. -/
theorem IsContinuum.boundary_bumping_inter_closure [T2Space X] {K : Set X} (hK : IsContinuum K)
    {U : Set X} (hU : IsOpen U) {x : X} (hxK : x ∈ K) (hxU : x ∈ U) (hKU : ¬ K ⊆ U) :
    (connectedComponentIn (K ∩ closure U) x ∩ frontier U).Nonempty := by
  obtain ⟨z, hz_comp, hz_fr⟩ := hK.boundary_bumping hU hxK hxU hKU
  have hcl_sub : closure (K ∩ U) ⊆ K ∩ closure U :=
    subset_inter (hK.isClosed.closure_subset_iff.mpr inter_subset_left)
      (closure_mono inter_subset_right)
  exact ⟨z, connectedComponentIn_mono x hcl_sub hz_comp, hz_fr⟩

end BoundaryBumping

section SierpinskiContinuum

variable {X : Type*} [TopologicalSpace X]

private lemma exists_subcontinuum_disjoint_and_two_pieces [CompactSpace X] [T2Space X]
    {F : ℕ → Set X} (hF_closed : ∀ n, IsClosed (F n)) (hF_disj : Pairwise (Disjoint on F))
    (hF_cov : (⋃ n, F n) = Set.univ) {K : Set X} (hK : IsContinuum K)
    (hK_two : ∃ a b : ℕ, a ≠ b ∧ (K ∩ F a).Nonempty ∧ (K ∩ F b).Nonempty) (k : ℕ) :
    ∃ K' : Set X, K' ⊆ K ∧ IsContinuum K' ∧ Disjoint K' (F k) ∧
      ∃ a b : ℕ, a ≠ b ∧ (K' ∩ F a).Nonempty ∧ (K' ∩ F b).Nonempty := by
  by_cases hdisj_k : Disjoint K (F k)
  · exact ⟨K, Subset.rfl, hK, hdisj_k, hK_two⟩
  · rw [not_disjoint_iff] at hdisj_k
    obtain ⟨w, hwK, hwFk⟩ := hdisj_k
    obtain ⟨a, b, hab, ⟨xa, hxaK, hxaFa⟩, ⟨xb, hxbK, hxbFb⟩⟩ := hK_two
    have hjk : ∃ j : ℕ, j ≠ k ∧ (K ∩ F j).Nonempty := by
      by_cases hak : a = k
      · exact ⟨b, hak ▸ hab.symm, ⟨xb, hxbK, hxbFb⟩⟩
      · exact ⟨a, hak, ⟨xa, hxaK, hxaFa⟩⟩
    obtain ⟨j, hjk, x, hxK, hxFj⟩ := hjk
    obtain ⟨U, V, hU_open, hV_open, hFjU, hFkV, hUV_disj⟩ :=
      normal_separation (hF_closed j) (hF_closed k) (hF_disj hjk)
    have hK_not_U : ¬ K ⊆ U := fun hKU ↦
      disjoint_left.mp hUV_disj (hKU hwK) (hFkV hwFk)
    obtain ⟨z, hz_comp, hz_fr⟩ := hK.boundary_bumping hU_open hxK (hFjU hxFj) hK_not_U
    let S : Set X := closure (K ∩ U)
    let K' : Set X := connectedComponentIn S x
    have hxS : x ∈ S := subset_closure ⟨hxK, hFjU hxFj⟩
    have hK'_sub_S : K' ⊆ S := connectedComponentIn_subset S x
    have hS_sub_K : S ⊆ K := hK.isClosed.closure_subset_iff.mpr inter_subset_left
    have hK'_sub_K : K' ⊆ K := hK'_sub_S.trans hS_sub_K
    have hK'_closed : IsClosed K' := isClosed_closure.connectedComponentIn
    have hK'_cont : IsContinuum K' :=
      ⟨⟨x, mem_connectedComponentIn hxS⟩, hK'_closed.isCompact,
        isConnected_connectedComponentIn_iff.mpr hxS⟩
    have hK'_disj : Disjoint K' (F k) := by
      have hS_sub_clU : S ⊆ closure U := closure_mono inter_subset_right
      have hclU_disj : Disjoint (closure U) (F k) :=
        (hUV_disj.closure_left hV_open).mono_right hFkV
      exact hclU_disj.mono_left (hK'_sub_S.trans hS_sub_clU)
    have hz_mem_cov : z ∈ ⋃ n, F n := hF_cov ▸ mem_univ z
    obtain ⟨ℓ, hzFℓ⟩ := mem_iUnion.mp hz_mem_cov
    have hℓj : ℓ ≠ j := by
      rintro rfl
      rw [hU_open.frontier_eq] at hz_fr
      exact hz_fr.2 (hFjU hzFℓ)
    refine ⟨K', hK'_sub_K, hK'_cont, hK'_disj, j, ℓ, hℓj.symm, ⟨x, mem_connectedComponentIn hxS,
      hxFj⟩, ⟨z, hz_comp, hzFℓ⟩⟩

/-- **Sierpiński's Continuum Theorem (1918)**: a compact Hausdorff connected space `X` cannot be
partitioned into countably many ($> 1$) nonempty pairwise disjoint closed subsets. Equivalently,
if `F : ℕ → Set X` is a pairwise disjoint countable closed cover of `X`, at most one `F n` is
nonempty. -/
theorem sierpinski_continuum_partition [CompactSpace X] [T2Space X] [ConnectedSpace X]
    {F : ℕ → Set X} (hF_closed : ∀ n, IsClosed (F n)) (hF_disj : Pairwise (Disjoint on F))
    (hF_cov : (⋃ n, F n) = Set.univ) :
    ∀ m n : ℕ, (F m).Nonempty → (F n).Nonempty → m = n := by
  intro m n hm hn
  by_contra hmn
  let P : Set X → Prop := fun K ↦
    IsContinuum K ∧ ∃ a b : ℕ, a ≠ b ∧ (K ∩ F a).Nonempty ∧ (K ∩ F b).Nonempty
  have hP_univ : P Set.univ := by
    refine ⟨isContinuum_univ, m, n, hmn, ?_, ?_⟩
    · simpa using hm
    · simpa using hn
  have hstep : ∀ (k : ℕ) (s : { K : Set X // P K }),
      ∃ s' : { K : Set X // P K }, s'.val ⊆ s.val ∧ Disjoint s'.val (F k) := by
    intro k s
    obtain ⟨K', hK'_sub, hK'_cont, hK'_disj, hK'_two⟩ :=
      exists_subcontinuum_disjoint_and_two_pieces hF_closed hF_disj hF_cov s.property.1
          s.property.2 k
    exact ⟨⟨K', hK'_cont, hK'_two⟩, hK'_sub, hK'_disj⟩
  choose next hnext_sub hnext_disj using hstep
  let seq : ℕ → { K : Set X // P K } := Nat.rec (next 0 ⟨Set.univ, hP_univ⟩) fun k s ↦
    next (k + 1) s
  have hseq_anti : Antitone fun k ↦ (seq k).val :=
    antitone_nat_of_succ_le fun k ↦ hnext_sub (k + 1) (seq k)
  have hseq_cont : ∀ k, IsContinuum (seq k).val := fun k ↦ (seq k).property.1
  have hseq_disj : ∀ k, Disjoint (seq k).val (F k) := fun k ↦ by
    cases k with
    | zero => exact hnext_disj 0 ⟨Set.univ, hP_univ⟩
    | succ k => exact hnext_disj (k + 1) (seq k)
  obtain ⟨y, hy⟩ := (isContinuum_iInter_of_directed hseq_cont hseq_anti.directed_ge).nonempty
  have hy_cov : y ∈ ⋃ k, F k := hF_cov ▸ mem_univ y
  obtain ⟨k, hyFk⟩ := mem_iUnion.mp hy_cov
  exact disjoint_left.mp (hseq_disj k) (mem_iInter.mp hy k) hyFk

/-- Unique-piece form of Sierpiński's continuum theorem: in any countable pairwise disjoint closed
cover `F : ℕ → Set X` of a compact Hausdorff connected space `X`, there exists a unique index
`n : ℕ` with `F n = Set.univ`. -/
theorem existsUnique_eq_univ_of_sierpinski_continuum_partition [CompactSpace X] [T2Space X]
    [ConnectedSpace X] {F : ℕ → Set X} (hF_closed : ∀ n, IsClosed (F n))
    (hF_disj : Pairwise (Disjoint on F)) (hF_cov : (⋃ n, F n) = Set.univ) :
    ∃! n : ℕ, F n = Set.univ := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hx₀ : x₀ ∈ ⋃ n, F n := hF_cov ▸ mem_univ x₀
  obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hx₀
  refine ⟨n₀, eq_univ_iff_forall.mpr fun x ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.mp (hF_cov ▸ mem_univ x)
    have heq := sierpinski_continuum_partition hF_closed hF_disj hF_cov n n₀ ⟨x, hn⟩ ⟨x₀, hn₀⟩
    exact heq ▸ hn
  · exact sierpinski_continuum_partition hF_closed hF_disj hF_cov m n₀
      (hm ▸ univ_nonempty) ⟨x₀, hn₀⟩

/-- Existential form of Sierpiński's continuum theorem: in any countable pairwise disjoint closed
cover `F : ℕ → Set X` of a compact Hausdorff connected space `X`, some `F n` equals `Set.univ`. -/
theorem exists_eq_univ_of_sierpinski_continuum_partition [CompactSpace X] [T2Space X]
    [ConnectedSpace X] {F : ℕ → Set X} (hF_closed : ∀ n, IsClosed (F n))
    (hF_disj : Pairwise (Disjoint on F)) (hF_cov : (⋃ n, F n) = Set.univ) :
    ∃ n : ℕ, F n = Set.univ :=
  (existsUnique_eq_univ_of_sierpinski_continuum_partition hF_closed hF_disj hF_cov).exists

/-- **Subcontinuum Sierpiński Theorem**: if a continuum `K ⊆ X` in a Hausdorff space `X` is
covered by countably many closed sets `F : ℕ → Set X` that are pairwise disjoint on `K`, then `K`
is contained in a single `F n`. -/
theorem IsContinuum.sierpinski_partition [T2Space X] {K : Set X} (hK : IsContinuum K)
    {F : ℕ → Set X} (hF_closed : ∀ n, IsClosed (F n))
    (hF_disj : Pairwise fun m n ↦ Disjoint (K ∩ F m) (K ∩ F n)) (hF_cov : K ⊆ ⋃ n, F n) :
    ∃ n : ℕ, K ⊆ F n := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK.isConnected
  let G : ℕ → Set K := fun n ↦ (Subtype.val : K → X) ⁻¹' F n
  have hG_closed : ∀ n, IsClosed (G n) := fun n ↦ (hF_closed n).preimage continuous_subtypeVal
  have hG_disj : Pairwise (Disjoint on G) := fun m n hmn ↦ by
    refine disjoint_left.mpr fun z hzGm hzGn ↦ ?_
    exact disjoint_left.mp (hF_disj hmn) ⟨z.property, hzGm⟩ ⟨z.property, hzGn⟩
  have hG_cov : (⋃ n, G n) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun z ↦ ?_
    obtain ⟨n, hzn⟩ := mem_iUnion.mp (hF_cov z.property)
    exact mem_iUnion.mpr ⟨n, hzn⟩
  obtain ⟨n, hn⟩ := exists_eq_univ_of_sierpinski_continuum_partition hG_closed hG_disj hG_cov
  refine ⟨n, fun y hyK ↦ ?_⟩
  have hyG : (⟨y, hyK⟩ : K) ∈ G n := hn ▸ mem_univ _
  exact hyG

/-- **Sierpiński's continuum partition theorem** (countable-index form): if a continuum `K` in a
Hausdorff space `X` is covered by a countable pairwise disjoint family `(F i)` of closed sets, then
`K ⊆ F i` for some index `i`. -/
theorem IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint [T2Space X]
    {ι : Type*} [Countable ι] {K : Set X} (hK : IsContinuum K) {F : ι → Set X}
    (hclosed : ∀ i, IsClosed (F i)) (hdisj : Pairwise (Disjoint on F))
    (hcov : K ⊆ ⋃ i, F i) : ∃ i, K ⊆ F i := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let G : ℕ → Set X := fun n ↦ if h : ∃ i, e i = n then F h.choose else ∅
  have hG_eq : ∀ i : ι, G (e i) = F i := fun i ↦ by
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [G, dite_eq_left h]
    rw [he h.choose_spec]
  have hG_closed : ∀ n, IsClosed (G n) := fun n ↦ by
    by_cases h : ∃ i, e i = n
    · simp only [G, dite_eq_left h]; exact hclosed h.choose
    · simp only [G, dite_eq_right h]; exact isClosed_empty
  have hG_disj : Pairwise fun m n ↦ Disjoint (K ∩ G m) (K ∩ G n) := fun m n hmn ↦ by
    by_cases hm : ∃ i, e i = m
    · by_cases hn : ∃ j, e j = n
      · simp only [G, dite_eq_left hm, dite_eq_left hn]
        exact (hdisj fun hij ↦
          hmn (hm.choose_spec.symm.trans ((congr_arg e hij).trans hn.choose_spec))).mono
          inter_subset_right inter_subset_right
      · simp only [G, dite_eq_right hn, inter_empty]; exact disjoint_empty _
    · simp only [G, dite_eq_right hm, inter_empty]; exact empty_disjoint _
  have hG_cov : K ⊆ ⋃ n, G n := fun x hxK ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov hxK)
    exact mem_iUnion.mpr ⟨e i, hG_eq i ▸ hxi⟩
  obtain ⟨n, hKGn⟩ := hK.sierpinski_partition hG_closed hG_disj hG_cov
  by_cases hn : ∃ i, e i = n
  · refine ⟨hn.choose, ?_⟩
    simpa only [G, dite_eq_left hn] using hKGn
  · exfalso
    obtain ⟨x, hxK⟩ := hK.nonempty
    exact (by simpa only [G, dite_eq_right hn] using hKGn hxK : x ∈ (∅ : Set X))

/-- **Sierpiński's continuum partition theorem** (countable-index space form): any countable
pairwise disjoint closed cover `(F i)` of a compact connected Hausdorff space `X` has some member
equal to `Set.univ`. -/
theorem exists_eq_univ_of_iUnion_isClosed_pairwise_disjoint
    [CompactSpace X] [ConnectedSpace X] [T2Space X] {ι : Type*} [Countable ι]
    {F : ι → Set X} (hclosed : ∀ i, IsClosed (F i))
    (hdisj : Pairwise (Disjoint on F)) (hcov : ⋃ i, F i = Set.univ) :
    ∃ i, F i = Set.univ := by
  obtain ⟨i, hi⟩ :=
    IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint isContinuum_univ
      hclosed hdisj hcov.symm.subset
  exact ⟨i, univ_subset_iff.mp hi⟩

/-- Specialization of Sierpiński's continuum partition theorem to a closed real interval
`Set.Icc a b` (`a ≤ b`). -/
theorem exists_subset_Icc_of_iUnion_isClosed_pairwise_disjoint {ι : Type*} [Countable ι]
    {a b : ℝ} (hab : a ≤ b) {F : ι → Set ℝ} (hclosed : ∀ i, IsClosed (F i))
    (hdisj : Pairwise (Disjoint on F)) (hcov : Icc a b ⊆ ⋃ i, F i) :
    ∃ i, Icc a b ⊆ F i :=
  IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint (isContinuum_Icc_real hab)
    hclosed hdisj hcov

/-- Specialization of Sierpiński's continuum partition theorem to `unitInterval`. -/
theorem exists_eq_univ_unitInterval_of_iUnion_isClosed_pairwise_disjoint
    {ι : Type*} [Countable ι] {F : ι → Set unitInterval}
    (hclosed : ∀ i, IsClosed (F i)) (hdisj : Pairwise (Disjoint on F))
    (hcov : ⋃ i, F i = Set.univ) : ∃ i, F i = Set.univ :=
  exists_eq_univ_of_iUnion_isClosed_pairwise_disjoint hclosed hdisj hcov

/-- Any function from a continuum `K` in a Hausdorff space to a countable type `Y` whose point
preimages are closed is constant on `K`. -/
theorem IsContinuum.exists_eqOn_const_of_isClosed_preimage_singleton [T2Space X]
    {Y : Type*} [Countable Y] {K : Set X} (hK : IsContinuum K) {f : X → Y}
    (hclosed : ∀ y, IsClosed (f ⁻¹' {y})) : ∃ c : Y, ∀ x ∈ K, f x = c := by
  have hdisj : Pairwise (Disjoint on fun y : Y ↦ f ⁻¹' {y}) := fun y₁ y₂ hne ↦
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  have hcov : K ⊆ ⋃ y : Y, f ⁻¹' {y} := fun x _ ↦ mem_iUnion.mpr ⟨f x, rfl⟩
  obtain ⟨c, hc⟩ :=
    IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint hK hclosed hdisj hcov
  exact ⟨c, fun x hxK ↦ hc hxK⟩

/-- Every map continuous on a continuum `K` in a Hausdorff space into a countable `T₁` space is
constant on `K`. -/
theorem IsContinuum.exists_eqOn_const_of_continuousOn [T2Space X]
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [Countable Y]
    {K : Set X} (hK : IsContinuum K) {f : X → Y} (hf : ContinuousOn f K) :
    ∃ c : Y, ∀ x ∈ K, f x = c := by
  have hclosed : ∀ y : Y, IsClosed (K ∩ f ⁻¹' {y}) := fun y ↦
    hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  have hdisj : Pairwise (Disjoint on fun y : Y ↦ K ∩ f ⁻¹' {y}) := fun y₁ y₂ hne ↦
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.2.symm.trans hx₂.2)
  have hcov : K ⊆ ⋃ y : Y, K ∩ f ⁻¹' {y} := fun x hxK ↦ mem_iUnion.mpr ⟨f x, hxK, rfl⟩
  obtain ⟨c, hc⟩ :=
    IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint hK hclosed hdisj hcov
  exact ⟨c, fun x hxK ↦ (hc hxK).2⟩

/-- Every continuous map from a compact connected Hausdorff space to a countable `T₁` space is
constant. -/
theorem exists_eq_const_of_continuous [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [Countable Y]
    {f : X → Y} (hf : Continuous f) : ∃ c : Y, ∀ x : X, f x = c := by
  obtain ⟨c, hc⟩ :=
    IsContinuum.exists_eqOn_const_of_continuousOn isContinuum_univ hf.continuousOn
  exact ⟨c, fun x ↦ hc x trivial⟩

/-- Every map continuous on a closed real interval `[a, b]` (`a ≤ b`) into a countable `T₁` space
is constant on `[a, b]`. -/
theorem exists_eqOn_Icc_const_of_continuousOn
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [Countable Y]
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → Y} (hf : ContinuousOn f (Icc a b)) :
    ∃ c : Y, ∀ x ∈ Icc a b, f x = c :=
  IsContinuum.exists_eqOn_const_of_continuousOn (isContinuum_Icc_real hab) hf

end SierpinskiContinuum

section DugundjiAndEnlargement

variable {X : Type*} [TopologicalSpace X]

/-- If `B` is connected and every set `S ∈ ℱ` is connected and meets `B`, then `B ∪ ⋃₀ ℱ` is
connected. -/
theorem IsConnected.sUnion_of_forall_inter_nonempty {B : Set X} {ℱ : Set (Set X)}
    (hB : IsConnected B) (hℱ : ∀ S ∈ ℱ, IsConnected S)
    (hinter : ∀ S ∈ ℱ, (B ∩ S).Nonempty) :
    IsConnected (B ∪ ⋃₀ ℱ) := by
  obtain ⟨x₀, hx₀B⟩ := hB.nonempty
  have heq : B ∪ ⋃₀ ℱ = ⋃₀ (insert B ((fun S ↦ B ∪ S) '' ℱ)) := by
    ext x
    simp only [mem_union, mem_sUnion, mem_insert_iff, mem_image, exists_eq_or_imp,
      exists_exists_and_eq_and]
    exact ⟨Or.imp_right fun ⟨S, hS, hxS⟩ ↦ ⟨S, hS, Or.inr hxS⟩,
      fun h ↦ h.elim Or.inl fun ⟨S, hS, hxBS⟩ ↦ hxBS.elim Or.inl fun hxS ↦ Or.inr ⟨S, hS, hxS⟩⟩
  rw [heq]
  refine ⟨⟨x₀, mem_sUnion_of_mem hx₀B (mem_insert B _)⟩,
    isPreconnected_sUnion x₀ (insert B ((fun S ↦ B ∪ S) '' ℱ)) ?_ ?_⟩
  · rintro _ (rfl | ⟨S, _, rfl⟩)
    · exact hx₀B
    · exact Or.inl hx₀B
  · rintro _ (rfl | ⟨S, hS, rfl⟩)
    · exact hB.isPreconnected
    · obtain ⟨y, hyB, hyS⟩ := hinter S hS
      exact hB.isPreconnected.union y hyB hyS (hℱ S hS).isPreconnected

/-- Indexed union form of `TopologicalSpace.IsConnected.sUnion_of_forall_inter_nonempty`: if `B` is
connected and every `S i` is connected and meets `B`, then `B ∪ ⋃ i, S i` is connected. -/
theorem IsConnected.iUnion_of_forall_inter_nonempty {ι : Type*} {B : Set X} {S : ι → Set X}
    (hB : IsConnected B) (hS : ∀ i, IsConnected (S i))
    (hinter : ∀ i, (B ∩ S i).Nonempty) :
    IsConnected (B ∪ ⋃ i, S i) := by
  rw [← sUnion_range]
  exact IsConnected.sUnion_of_forall_inter_nonempty hB (forall_mem_range.mpr hS)
    (forall_mem_range.mpr hinter)

/-- **Dugundji's complement-of-component connectedness theorem** (Dugundji, *Topology*, Ch. V,
§3.3, p. 118): in a connected Hausdorff space `X`, if `Q ⊆ X` is open and connected with compact
complement `Qᶜ`, then for every `x ∈ Qᶜ` the complement `(connectedComponentIn Qᶜ x)ᶜ` is
connected. -/
theorem IsConnected.isConnected_compl_connectedComponentIn_compl
    [ConnectedSpace X] [T2Space X] {Q : Set X}
    (hQo : IsOpen Q) (hQc : IsConnected Q) (hQcomp : IsCompact Qᶜ)
    {x : X} (hx : x ∈ Qᶜ) :
    IsConnected (connectedComponentIn Qᶜ x)ᶜ := by
  let K : Set X := Qᶜ
  let C : Set X := connectedComponentIn K x
  have hKc : IsClosed K := hQo.isClosed_compl
  have hC_sub_K : C ⊆ K := connectedComponentIn_subset K x
  have hQ_sub_Cc : Q ⊆ Cᶜ := fun y hyQ hyC ↦ hC_sub_K hyC hyQ
  have hCc_ne : Cᶜ.Nonempty := hQc.nonempty.mono hQ_sub_Cc
  have hC_closed : IsClosed C := hKc.connectedComponentIn
  have hK_compact : CompactSpace K := isCompact_iff_compactSpace.mp hQcomp
  have hsymm : ∀ {U V : Set X}, IsOpen U → IsOpen V → Cᶜ ⊆ U ∪ V →
      (Cᶜ ∩ V).Nonempty → Cᶜ ∩ (U ∩ V) = ∅ → Q ⊆ U → False := by
    intro U V hU hV hsub hCV hdisj hQU
    let W : Set X := Cᶜ ∩ V
    have hWo : IsOpen W := hC_closed.isOpen_compl.inter hV
    have hW_sub_Ucompl : W ⊆ Uᶜ := fun y ⟨hyCc, hyV⟩ hyU ↦ by
      have : y ∈ Cᶜ ∩ (U ∩ V) := ⟨hyCc, hyU, hyV⟩
      rw [hdisj] at this
      exact this
    have hW_sub_K : W ⊆ K := hW_sub_Ucompl.trans (compl_subset_compl.mpr hQU)
    have hclW_sub_Ucompl : closure W ⊆ Uᶜ :=
      hU.isClosed_compl.closure_subset_iff.mpr hW_sub_Ucompl
    have hfrW_sub_C : closure W \ W ⊆ C := by
      intro y ⟨hy_clW, hy_nW⟩
      by_contra hy_nC
      have hy_U : y ∈ U := (hsub hy_nC).resolve_right fun hyV ↦ hy_nW ⟨hy_nC, hyV⟩
      exact hclW_sub_Ucompl hy_clW hy_U
    obtain ⟨w, hwW⟩ := hCV
    have hwK : w ∈ K := hW_sub_K hwW
    let D : Set X := connectedComponentIn K w
    have hwD : w ∈ D := mem_connectedComponentIn hwK
    have hD_conn : IsConnected D := isConnected_connectedComponentIn_iff.mpr hwK
    have hD_closed : IsClosed D := hKc.connectedComponentIn
    have hD_disj_C : Disjoint D C := by
      rw [disjoint_left]
      intro z hzD hzC
      have hDC : D = C :=
        (connectedComponentIn_eq hzD).trans (connectedComponentIn_eq hzC).symm
      exact hwW.1 (hDC ▸ hwD)
    by_cases hDW : D ⊆ W
    · let D' : Set K := Subtype.val ⁻¹' D
      let W' : Set K := Subtype.val ⁻¹' W
      have hD'_closed : IsClosed D' := hD_closed.preimage continuous_subtypeVal
      have hW'_open : IsOpen W' := hWo.preimage continuous_subtypeVal
      have hD'_disj : Disjoint D' W'ᶜ := disjoint_compl_right.mono_left fun _ hp ↦ hDW hp
      have hD'_sat : ∀ p ∈ D', connectedComponent p ⊆ D' := by
        intro p hp q hq
        have hpD : (p : X) ∈ D := hp
        have hq_pre : IsPreconnected (Subtype.val '' connectedComponent p) :=
          isPreconnected_connectedComponent.image _ continuous_subtypeVal.continuousOn
        have hq_sub_K : Subtype.val '' connectedComponent p ⊆ K := Subtype.coe_image_subset K _
        have hp_mem : (p : X) ∈ Subtype.val '' connectedComponent p :=
          ⟨p, mem_connectedComponent, rfl⟩
        have hsub_D : Subtype.val '' connectedComponent p ⊆ D :=
          (hq_pre.subset_connectedComponentIn hp_mem hq_sub_K).trans
            (le_of_eq (connectedComponentIn_eq hpD).symm)
        exact hsub_D ⟨q, hq, rfl⟩
      obtain ⟨A, _, hA_clopen, _, hAB_disj, _, hD'A, hW'cB⟩ :=
        exists_isClopen_bipartition_of_saturated_isClosed hD'_closed hW'_open.isClosed_compl
          hD'_disj hD'_sat
      have hAW' : A ⊆ W' := fun p hpA ↦ by_contra fun hpW' ↦
        disjoint_left.mp hAB_disj hpA (hW'cB hpW')
      let A_X : Set X := Subtype.val '' A
      have hAX_closed : IsClosed A_X := hKc.isClosedMap_subtypeVal A hA_clopen.isClosed
      obtain ⟨O, hOo, hOA⟩ := isOpen_induced_iff.mp hA_clopen.isOpen
      have hAX_eq_OW : A_X = O ∩ W := by
        ext y
        refine ⟨fun ⟨k, hkA, hkx⟩ ↦ ⟨?_, hkx ▸ hAW' hkA⟩, fun ⟨hyO, hyW⟩ ↦ ?_⟩
        · exact hkx ▸ (hOA ▸ hkA : k ∈ Subtype.val ⁻¹' O)
        · exact ⟨⟨y, hW_sub_K hyW⟩, (hOA ▸ hyO : (⟨y, hW_sub_K hyW⟩ : K) ∈ A), rfl⟩
      have hAX_clopen : IsClopen A_X := ⟨hAX_closed, hAX_eq_OW ▸ hOo.inter hWo⟩
      have hAX_univ : A_X = Set.univ := hAX_clopen.eq_univ ⟨w, ⟨w, hwK⟩, hD'A hwD, rfl⟩
      obtain ⟨k, hkA, hkx⟩ := hAX_univ ▸ mem_univ x
      have hxW : (k : X) ∈ W := hAW' hkA
      rw [hkx] at hxW
      exact hxW.1 (mem_connectedComponentIn (F := K) hx)
    · have hcov : D ⊆ W ∪ (closure W)ᶜ := fun y hy ↦ by_contra fun hy' ↦ by
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hy'
        exact disjoint_left.mp hD_disj_C hy (hfrW_sub_C ⟨hy'.2, hy'.1⟩)
      have hdisj_W : D ∩ (W ∩ (closure W)ᶜ) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hyW, hyc⟩ ↦ hyc (subset_closure hyW)
      rcases isPreconnected_iff_subset_of_disjoint.mp hD_conn.isPreconnected W (closure W)ᶜ
        hWo isClosed_closure.isOpen_compl hcov hdisj_W with hsub1 | hsub2
      · exact hDW hsub1
      · exact hsub2 hwD (subset_closure hwW)
  refine ⟨hCc_ne, fun U V hU hV hsub hCU hCV ↦ ?_⟩
  by_contra hdisj_ne
  have hdisj : Cᶜ ∩ (U ∩ V) = ∅ := not_nonempty_iff_eq_empty.mp hdisj_ne
  have hQ_cov : Q ⊆ U ∪ V := hQ_sub_Cc.trans hsub
  have hQ_disj : Q ∩ (U ∩ V) = ∅ :=
    eq_empty_of_subset (inter_subset_inter_left (U ∩ V) hQ_sub_Cc) hdisj
  rcases isPreconnected_iff_subset_of_disjoint.mp hQc.isPreconnected U V hU hV hQ_cov hQ_disj with
    hQU | hQV
  · exact False.elim (hsymm hU hV hsub hCV hdisj hQU)
  · have hdisj' : Cᶜ ∩ (V ∩ U) = ∅ := by rwa [inter_comm V U]
    exact False.elim (hsymm hV hU (union_comm U V ▸ hsub) hCU hdisj' hQV)

/-- **Proper subcontinuum enlargement avoiding a closed set**: in a Hausdorff space `X`, if
`A₀ ⊆ E` are continua and `F ⊆ X` is a closed set disjoint from `A₀` that meets `E`, then there
exists a continuum `B ⊆ E` strictly containing `A₀` and disjoint from `F`. -/
theorem IsContinuum.exists_strict_superset_subcontinuum_disjoint [T2Space X]
    {E A₀ F : Set X} (hE : IsContinuum E) (hA₀ : IsContinuum A₀) (hsub : A₀ ⊆ E)
    (hFc : IsClosed F) (hdisj : Disjoint A₀ F) (hEF : (E ∩ F).Nonempty) :
    ∃ B : Set X, IsContinuum B ∧ A₀ ⊂ B ∧ B ⊆ E ∧ Disjoint B F := by
  have hE_compact : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
  have hE_connected : ConnectedSpace E := isConnected_iff_connectedSpace.mp hE.isConnected
  let A₀' : Set E := Subtype.val ⁻¹' A₀
  let F' : Set E := Subtype.val ⁻¹' F
  have hA₀'_closed : IsClosed A₀' := hA₀.isClosed.preimage continuous_subtypeVal
  have hF'_closed : IsClosed F' := hFc.preimage continuous_subtypeVal
  have hdisj' : Disjoint A₀' F' := hdisj.preimage Subtype.val
  obtain ⟨y_F, hy_FE, hy_FF⟩ := hEF
  have hF'_ne : F'.Nonempty := ⟨⟨y_F, hy_FE⟩, hy_FF⟩
  obtain ⟨x₀, hx₀A₀⟩ := hA₀.nonempty
  let p₀ : E := ⟨x₀, hsub hx₀A₀⟩
  have hp₀A₀' : p₀ ∈ A₀' := hx₀A₀
  have hA₀'_conn : IsConnected A₀' := by
    refine ⟨⟨p₀, hp₀A₀'⟩, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    have himg : Subtype.val '' A₀' = A₀ :=
      (Subtype.image_preimage_val E A₀).trans (inter_eq_right.mpr hsub)
    rw [himg]
    exact hA₀.isPreconnected
  obtain ⟨W, U, hWo, hUo, hA₀'W, hF'U, hWU⟩ :=
    normal_separation hA₀'_closed hF'_closed hdisj'
  have hclW_sub_Ucompl : closure W ⊆ Uᶜ :=
    hUo.isClosed_compl.closure_subset_iff.mpr hWU.subset_compl_right
  have hF'_sub_Wc : F' ⊆ Wᶜ := fun p hpF hpW ↦ disjoint_left.mp hWU hpW (hF'U hpF)
  have hW_ne : W ≠ Set.univ := by
    obtain ⟨p_F, hp_F⟩ := hF'_ne
    intro hW_univ
    exact hF'_sub_Wc hp_F (hW_univ ▸ mem_univ p_F)
  have hp₀W : p₀ ∈ W := hA₀'W hp₀A₀'
  let V : Set E := connectedComponentIn W p₀
  obtain ⟨q, hq_clV, hq_frW⟩ :=
    closure_connectedComponentIn_inter_frontier_nonempty hWo hW_ne hp₀W
  have hq_nW : q ∉ W := (hWo.frontier_eq.symm ▸ hq_frW).2
  have hA₀'_sub_V : A₀' ⊆ V := hA₀'_conn.isPreconnected.subset_connectedComponentIn hp₀A₀' hA₀'W
  have hA₀'_sub_clV : A₀' ⊆ closure V := hA₀'_sub_V.trans subset_closure
  have hV_conn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hp₀W
  have hclV_cont : IsContinuum (closure V) := IsContinuum.of_closure hV_conn
  let B : Set X := Subtype.val '' closure V
  refine ⟨B, hclV_cont.image continuous_subtypeVal.continuousOn, ?_,
    Subtype.coe_image_subset E (closure V), ?_⟩
  · rw [ssubset_iff_subset_ne]
    refine ⟨?_, fun h_eq ↦ ?_⟩
    · calc
        A₀ = Subtype.val '' A₀' :=
          ((Subtype.image_preimage_val E A₀).trans (inter_eq_right.mpr hsub)).symm
        _ ⊆ Subtype.val '' closure V := image_mono hA₀'_sub_clV
    · have hqB : (q : X) ∈ B := mem_image_of_mem Subtype.val hq_clV
      have hqA₀ : (q : X) ∈ A₀ := h_eq ▸ hqB
      exact hq_nW (hA₀'W hqA₀)
  · rw [disjoint_left]
    rintro _ ⟨p, hp_clV, rfl⟩ hpF
    exact hclW_sub_Ucompl (closure_mono (connectedComponentIn_subset W p₀) hp_clV) (hF'U hpF)

end DugundjiAndEnlargement

section ComponentDecomposition

/-- Šura–Bura proof that the connected-component quotient `ConnectedComponents Y` of a compact
Hausdorff space `Y` is Hausdorff (`T2Space`). Note that Mathlib already provides the typeclass
instance `ConnectedComponents.t2`. -/
theorem t2Space_connectedComponents_of_compact_t2 {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] : T2Space (ConnectedComponents Y) := by
  refine ⟨ConnectedComponents.surjective_coe.forall₂.2 fun x₁ x₂ hne ↦ ?_⟩
  rw [ConnectedComponents.coe_ne_coe] at hne
  obtain ⟨A, B, hA, hB, hAB_disj, _, hx₁A, hx₂B⟩ :=
    exists_isClopen_bipartition_of_connectedComponent_ne hne
  let U : Set (ConnectedComponents Y) := ConnectedComponents.mk '' A
  let V : Set (ConnectedComponents Y) := ConnectedComponents.mk '' B
  have hpreU : ConnectedComponents.mk ⁻¹' U = A := by
    rw [connectedComponents_preimage_image, hA.biUnion_connectedComponent_eq]
  have hpreV : ConnectedComponents.mk ⁻¹' V = B := by
    rw [connectedComponents_preimage_image, hB.biUnion_connectedComponent_eq]
  have hU_open : IsOpen U := by
    rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage, hpreU]
    exact hA.isOpen
  have hV_open : IsOpen V := by
    rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage, hpreV]
    exact hB.isOpen
  have hUV_disj : Disjoint U V := by
    refine disjoint_left.mpr fun c hcU hcV ↦ ?_
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    have hyA : y ∈ A := hpreU ▸ hcU
    have hyB : y ∈ B := hpreV ▸ hcV
    exact disjoint_left.mp hAB_disj hyA hyB
  exact ⟨U, V, hU_open, hV_open, mem_image_of_mem _ (hx₁A mem_connectedComponent),
    mem_image_of_mem _ (hx₂B mem_connectedComponent), hUV_disj⟩

/-- A singleton `{ConnectedComponents.mk y}` in `ConnectedComponents Y` is open if and only if
`connectedComponent y` is clopen in `Y`. -/
theorem isOpen_singleton_connectedComponents_mk_iff_isClopen {Y : Type*} [TopologicalSpace Y]
    (y : Y) :
    IsOpen ({ConnectedComponents.mk y} : Set (ConnectedComponents Y)) ↔
      IsClopen (connectedComponent y) := by
  rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
    connectedComponents_preimage_singleton]
  exact ⟨fun ho ↦ ⟨isClosed_connectedComponent, ho⟩, fun hcl ↦ hcl.isOpen⟩

/-- Every countably infinite $T_1$ Baire space `Q` has infinitely many isolated points. -/
theorem infinite_isolatedPoints_of_countable_infinite_baire {Q : Type*} [TopologicalSpace Q]
    [BaireSpace Q] [T1Space Q] [Countable Q] [Infinite Q] :
    {q : Q | IsOpen ({q} : Set Q)}.Infinite := by
  let I : Set Q := {q : Q | IsOpen ({q} : Set Q)}
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hIc_inf : Iᶜ.Infinite := hfin.infinite_compl
  have hIc_open : IsOpen Iᶜ := hfin.isClosed.isOpen_compl
  have hIc_meagre : IsMeagre Iᶜ := by
    have hnd : ∀ q ∈ Iᶜ, IsNowhereDense ({q} : Set Q) := fun q hq ↦ by
      rw [isClosed_singleton.isNowhereDense_iff, eq_empty_iff_forall_notMem]
      intro x hx
      have hxq : x = q := mem_singleton_iff.mp (interior_subset hx)
      have hint_eq : interior ({q} : Set Q) = {q} :=
        Subset.antisymm interior_subset (singleton_subset_iff.mpr (hxq ▸ hx))
      exact hq (by change IsOpen ({q} : Set Q); rw [← hint_eq]; exact isOpen_interior)
    have hunion : Iᶜ = ⋃ q ∈ Iᶜ, ({q} : Set Q) := by ext; simp
    rw [hunion]
    exact isMeagre_biUnion (Set.to_countable Iᶜ) fun q hq ↦ (hnd q hq).isMeagre
  exact not_isMeagre_of_isOpen hIc_open hIc_inf.nonempty hIc_meagre

/-- In any countable partition of a compact Hausdorff space `Y` into continua `C : ℕ → Set Y`,
every piece `C n` is equal to the connected component of each of its points. -/
theorem connectedComponent_eq_of_continuum_partition {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {C : ℕ → Set Y} (hC_cont : ∀ n, IsContinuum (C n))
    (hC_disj : Pairwise (Disjoint on C)) (hC_cov : (⋃ n, C n) = Set.univ)
    (n : ℕ) {y : Y} (hy : y ∈ C n) : connectedComponent y = C n := by
  refine Subset.antisymm ?_ ((hC_cont n).isConnected.subset_connectedComponent hy)
  have hcomp_cont : IsContinuum (connectedComponent y) :=
    ⟨⟨y, mem_connectedComponent⟩, isClosed_connectedComponent.isCompact,
      isConnected_connectedComponent⟩
  have hm_closed : ∀ m, IsClosed (C m) := fun m ↦ (hC_cont m).isClosed
  have hm_disj : Pairwise fun a b ↦ Disjoint (connectedComponent y ∩ C a)
      (connectedComponent y ∩ C b) := fun a b hab ↦
    (hC_disj hab).mono inter_subset_right inter_subset_right
  have hm_cov : connectedComponent y ⊆ ⋃ m, C m := hC_cov ▸ subset_univ _
  obtain ⟨m, hm⟩ := hcomp_cont.sierpinski_partition hm_closed hm_disj hm_cov
  have hmn : m = n := by
    by_contra hne
    exact disjoint_left.mp (hC_disj hne) (hm mem_connectedComponent) hy
  exact hmn ▸ hm

/-- **Countably Infinite Continuum Partition Theorem**: if a compact Hausdorff space `Y` is
partitioned into countably many continua `C : ℕ → Set Y`, then infinitely many `C n` are clopen
in `Y`. -/
theorem infinite_isClopen_of_continuum_partition {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {C : ℕ → Set Y} (hC_cont : ∀ n, IsContinuum (C n))
    (hC_disj : Pairwise (Disjoint on C)) (hC_cov : (⋃ n, C n) = Set.univ) :
    {n : ℕ | IsClopen (C n)}.Infinite := by
  let y : ∀ n : ℕ, Y := fun n ↦ (hC_cont n).nonempty.some
  have hy_mem : ∀ n : ℕ, y n ∈ C n := fun n ↦ (hC_cont n).nonempty.some_mem
  let φ : ℕ → ConnectedComponents Y := fun n ↦ ConnectedComponents.mk (y n)
  have hφ_inj : Function.Injective φ := fun m n hmn ↦ by
    have heq_comp : connectedComponent (y m) = connectedComponent (y n) :=
      ConnectedComponents.coe_eq_coe.mp hmn
    rw [connectedComponent_eq_of_continuum_partition hC_cont hC_disj hC_cov m (hy_mem m),
      connectedComponent_eq_of_continuum_partition hC_cont hC_disj hC_cov n (hy_mem n)] at heq_comp
    by_contra hne
    exact disjoint_left.mp (hC_disj hne) (hy_mem m) (heq_comp ▸ hy_mem m)
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨n, hzn⟩ := mem_iUnion.mp (hC_cov ▸ mem_univ z)
    refine ⟨n, ConnectedComponents.coe_eq_coe.mpr ?_⟩
    rw [connectedComponent_eq_of_continuum_partition hC_cont hC_disj hC_cov n hzn,
      connectedComponent_eq_of_continuum_partition hC_cont hC_disj hC_cov n (hy_mem n)]
  have hQ_baire : BaireSpace (ConnectedComponents Y) :=
    BaireSpace.of_t2Space_locallyCompactSpace
  have hQ_count : Countable (ConnectedComponents Y) := hφ_surj.countable
  have hQ_inf : Infinite (ConnectedComponents Y) := Infinite.of_injective φ hφ_inj
  have hQ_iso : {q : ConnectedComponents Y | IsOpen ({q} : Set (ConnectedComponents Y))}.Infinite :=
    infinite_isolatedPoints_of_countable_infinite_baire
  have hpre_eq : φ ⁻¹' {q : ConnectedComponents Y | IsOpen ({q} : Set (ConnectedComponents Y))} =
      {n : ℕ | IsClopen (C n)} := by
    ext n
    simp only [mem_preimage, mem_ofPred_eq, φ]
    rw [isOpen_singleton_connectedComponents_mk_iff_isClopen,
      connectedComponent_eq_of_continuum_partition hC_cont hC_disj hC_cov n (hy_mem n)]
  rw [← hpre_eq]
  by_contra hfin
  rw [Set.not_infinite] at hfin
  exact hQ_iso (by simpa only [Set.image_preimage_eq _ hφ_surj] using hfin.image φ)

/-- **Homogeneous Compact Obstruction**: a compact Hausdorff topologically homogeneous space `Y`
cannot be partitioned into countably many pairwise disjoint continua. -/
theorem not_exists_continuum_partition_of_compact_homogeneous {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [IsTopologicallyHomogeneous Y] :
    ¬ ∃ C : ℕ → Set Y,
      (∀ n, IsContinuum (C n)) ∧ Pairwise (Disjoint on C) ∧ (⋃ n, C n) = Set.univ := by
  rintro ⟨C, hC_cont, hC_disj, hC_cov⟩
  obtain ⟨n₀, hn₀_clopen⟩ :=
    (infinite_isClopen_of_continuum_partition hC_cont hC_disj hC_cov).nonempty
  obtain ⟨y₀, hy₀⟩ := (hC_cont n₀).nonempty
  have hcomp_y₀_open : IsOpen (connectedComponent y₀) := by
    rw [connectedComponent_eq_of_continuum_partition hC_cont hC_disj hC_cov n₀ hy₀]
    exact hn₀_clopen.isOpen
  have hcomp_all_open : ∀ y : Y, IsOpen (connectedComponent y) := fun y ↦ by
    obtain ⟨h, hh⟩ := IsTopologicallyHomogeneous.exists_homeomorph_apply_eq y₀ y
    have himg : h '' connectedComponent y₀ = connectedComponent y := by
      refine Subset.antisymm ?_ ?_
      · rw [← hh]
        exact h.continuous.image_connectedComponent_subset y₀
      · intro z hz
        refine ⟨h.symm z, ?_, h.apply_symm_apply z⟩
        have hmem := h.symm.continuous.mapsTo_connectedComponent y hz
        rwa [← hh, h.symm_apply_apply] at hmem
    rw [← himg]
    exact h.isOpenMap _ hcomp_y₀_open
  have hC_open : ∀ n : ℕ, IsOpen (C n) := fun n ↦ by
    obtain ⟨y, hy⟩ := (hC_cont n).nonempty
    rw [← connectedComponent_eq_of_continuum_partition hC_cont hC_disj hC_cov n hy]
    exact hcomp_all_open y
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover C hC_open (fun y _ ↦ hC_cov ▸ mem_univ y)
  let m : ℕ := s.sup id + 1
  have hm_notMem : m ∉ s := fun hms ↦ by
    have hle : m ≤ s.sup id := Finset.le_sup (f := id) hms
    exact Nat.not_succ_le_self (s.sup id) hle
  obtain ⟨z, hz⟩ := (hC_cont m).nonempty
  have hz_cov : z ∈ ⋃ n ∈ s, C n := hs (mem_univ z)
  obtain ⟨n, hns, hzn⟩ := mem_iUnion₂.mp hz_cov
  have hmn : m ≠ n := fun heq ↦ hm_notMem (heq ▸ hns)
  exact disjoint_left.mp (hC_disj hmn) hz hzn

end ComponentDecomposition

section WitnessesAndSharpness

/-- Positive witness for boundary bumping on `unitInterval`: for `U = Set.Iio (1 / 2)`, the
connected component of `0` in `closure U` meets `frontier U` at `1 / 2`. -/
theorem exists_boundary_bumping_unitInterval :
    ∃ (U : Set unitInterval) (x : unitInterval),
      IsOpen U ∧ U ≠ Set.univ ∧ x ∈ U ∧
        (connectedComponentIn (closure U) x ∩ frontier U).Nonempty := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  exact ⟨Iio half, 0, isOpen_Iio, fun heq ↦ by
    have h1 : (1 : unitInterval) ∈ Iio half := heq ▸ mem_univ 1
    change (1 : ℝ) < 1 / 2 at h1
    norm_num at h1,
    Subtype.coe_lt_coe.mp (by norm_num [half] : (0 : ℝ) < 1 / 2),
    boundary_bumping_connectedComponentIn isOpen_Iio (fun heq ↦ by
      have h1 : (1 : unitInterval) ∈ Iio half := heq ▸ mem_univ 1
      change (1 : ℝ) < 1 / 2 at h1
      norm_num at h1)
      (Subtype.coe_lt_coe.mp (by norm_num [half] : (0 : ℝ) < 1 / 2))⟩

/-- Canonical countable continuum partition of `OnePoint ℕ × unitInterval` sending `0` to
`{∞} ×ˢ Set.univ` and `n + 1` to `{(n : OnePoint ℕ)} ×ˢ Set.univ`. -/
theorem exists_continuum_partition_onePoint_nat_prod_unitInterval :
    ∃ C : ℕ → Set (OnePoint ℕ × unitInterval),
      (∀ n, IsContinuum (C n)) ∧ Pairwise (Disjoint on C) ∧ (⋃ n, C n) = Set.univ := by
  let C : ℕ → Set (OnePoint ℕ × unitInterval) := fun
    | 0 => ({(OnePoint.infty : OnePoint ℕ)} ×ˢ Set.univ)
    | n + 1 => ({(n : OnePoint ℕ)} ×ˢ Set.univ)
  refine ⟨C, fun n ↦ ?_, fun m n hmn ↦ ?_, eq_univ_iff_forall.mpr fun ⟨p, t⟩ ↦ ?_⟩
  · cases n with
    | zero =>
      have himg :
          C 0 = (fun t : unitInterval ↦ ((OnePoint.infty : OnePoint ℕ), t)) '' Set.univ := by
        ext ⟨p, t⟩; simp [C, eq_comm]
      rw [himg]
      exact isContinuum_univ.image (continuous_const.prodMk continuous_id).continuousOn
    | succ n =>
      have himg : C (n + 1) = (fun t : unitInterval ↦ ((n : OnePoint ℕ), t)) '' Set.univ := by
        ext ⟨p, t⟩; simp [C, eq_comm]
      rw [himg]
      exact isContinuum_univ.image (continuous_const.prodMk continuous_id).continuousOn
  · cases m <;> cases n
    · exact (hmn rfl).elim
    · refine disjoint_left.mpr fun ⟨p, _⟩ h1 h2 ↦ ?_
      exact OnePoint.infty_ne_coe _ (h1.1.symm.trans h2.1)
    · refine disjoint_left.mpr fun ⟨p, _⟩ h1 h2 ↦ ?_
      exact OnePoint.coe_ne_infty _ (h1.1.symm.trans h2.1)
    · refine disjoint_left.mpr fun ⟨p, _⟩ h1 h2 ↦ ?_
      have heq : (_ : ℕ) = _ := OnePoint.coe_eq_coe.mp (h1.1.symm.trans h2.1)
      exact hmn (congrArg Nat.succ heq)
  · induction p using OnePoint.rec with
    | infty => exact mem_iUnion.mpr ⟨0, rfl, mem_univ t⟩
    | coe k => exact mem_iUnion.mpr ⟨k + 1, rfl, mem_univ t⟩

/-- Positive witness for `TopologicalSpace.infinite_isClopen_of_continuum_partition` on the
compact Hausdorff space `OnePoint ℕ × unitInterval`. -/
theorem infinite_isClopen_onePoint_nat_prod_unitInterval :
    ∃ C : ℕ → Set (OnePoint ℕ × unitInterval),
      (∀ n, IsContinuum (C n)) ∧ Pairwise (Disjoint on C) ∧ (⋃ n, C n) = Set.univ ∧
        {n : ℕ | IsClopen (C n)}.Infinite := by
  obtain ⟨C, hC_cont, hC_disj, hC_cov⟩ := exists_continuum_partition_onePoint_nat_prod_unitInterval
  exact ⟨C, hC_cont, hC_disj, hC_cov,
    infinite_isClopen_of_continuum_partition hC_cont hC_disj hC_cov⟩

/-- The compact Hausdorff space `OnePoint ℕ × unitInterval` is not topologically homogeneous, as an
immediate consequence of
`TopologicalSpace.not_exists_continuum_partition_of_compact_homogeneous`. -/
theorem not_isTopologicallyHomogeneous_onePoint_nat_prod_unitInterval :
    ¬ IsTopologicallyHomogeneous (OnePoint ℕ × unitInterval) := fun _ ↦
  not_exists_continuum_partition_of_compact_homogeneous
    exists_continuum_partition_onePoint_nat_prod_unitInterval

/-- Sharpness of `ConnectedSpace` in `boundary_bumping_connectedComponentIn`: on the disconnected
compact Hausdorff space `Bool`, `{true}` is a proper nonempty open set with empty frontier. -/
theorem exists_not_connected_boundary_bumping_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (U : Set X) (x : X), IsOpen U ∧ U ≠ Set.univ ∧ x ∈ U ∧
        connectedComponentIn (closure U) x ∩ frontier U = ∅ :=
  ⟨Bool, inferInstance, inferInstance, inferInstance, {true}, true, isOpen_discrete _,
    fun h ↦ by have : false ∈ ({true} : Set Bool) := h ▸ mem_univ false; simp at this,
    rfl, by simp⟩

/-- Sharpness of `U ≠ Set.univ` in `boundary_bumping_connectedComponentIn`: on `unitInterval`,
`U = Set.univ` has empty frontier. -/
theorem exists_univ_boundary_bumping_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : ConnectedSpace X) (U : Set X) (x : X), IsOpen U ∧ x ∈ U ∧
        connectedComponentIn (closure U) x ∩ frontier U = ∅ :=
  ⟨unitInterval, inferInstance, inferInstance, inferInstance, inferInstance, Set.univ, 0,
    isOpen_univ, mem_univ 0, by simp [frontier_univ]⟩

/-- Sharpness of `CompactSpace` in `boundary_bumping_connectedComponentIn`: in the punctured
harmonic comb `S = {(0,0)} ∪ ([0,1] × {1}) ∪ ⋃ n, {1/(n+1)} × [0,1] ⊆ ℝ × ℝ` (connected,
Hausdorff, non-compact), the open half-space `U = {p | p.2 < 1/2}` containing `(0,0)` has
`connectedComponentIn (closure U) (0,0) = {(0,0)}`, disjoint from `frontier U`. -/
theorem exists_not_compact_boundary_bumping_empty :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (U : Set X) (x : X), IsOpen U ∧ U ≠ Set.univ ∧ x ∈ U ∧
        connectedComponentIn (closure U) x ∩ frontier U = ∅ := by
  let spine : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)}
  let tooth : ℕ → Set (ℝ × ℝ) := fun n ↦ {(1 / ((n : ℝ) + 1) : ℝ)} ×ˢ Icc (0 : ℝ) 1
  let B : Set (ℝ × ℝ) := ⋃ n : ℕ, (spine ∪ tooth n)
  let S : Set (ℝ × ℝ) := insert ((0 : ℝ), (0 : ℝ)) B
  have hspine_conn : IsConnected spine :=
    (isConnected_Icc zero_le_one).prod isConnected_singleton
  have htooth_conn : ∀ n, IsConnected (tooth n) := fun n ↦
    isConnected_singleton.prod (isConnected_Icc zero_le_one)
  have hB_conn : IsConnected B := by
    refine ⟨⟨((0 : ℝ), (1 : ℝ)), mem_iUnion.mpr ⟨0, Or.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩⟩⟩, ?_⟩
    refine isPreconnected_iUnion ⟨((0 : ℝ), (1 : ℝ)), mem_iInter.mpr fun n ↦
      Or.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩⟩ fun n ↦ ?_
    have hinter : (spine ∩ tooth n).Nonempty := by
      refine ⟨(1 / ((n : ℝ) + 1), 1), ⟨⟨by positivity, ?_⟩, rfl⟩, rfl, ⟨zero_le_one, le_rfl⟩⟩
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    exact hspine_conn.isPreconnected.union' hinter (htooth_conn n).isPreconnected
  have hS_sub_cl : S ⊆ closure B := by
    rintro p (rfl | hpB)
    · refine mem_closure_iff_nhds.mpr fun V hV ↦ ?_
      have htend : Filter.Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ), (0 : ℝ)))
          Filter.atTop (𝓝 ((0 : ℝ), (0 : ℝ))) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
      obtain ⟨N, hN⟩ := (Filter.tendsto_atTop'.mp htend) V hV
      exact ⟨_, hN N le_rfl, mem_iUnion.mpr ⟨N, Or.inr ⟨rfl, ⟨le_rfl, zero_le_one⟩⟩⟩⟩
    · exact subset_closure hpB
  have hS_conn : IsConnected S :=
    hB_conn.subset_closure (subset_insert ((0 : ℝ), (0 : ℝ)) B) hS_sub_cl
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS_conn
  let U : Set S := {p : S | p.val.2 < 1 / 2}
  let x₀ : S := ⟨((0 : ℝ), (0 : ℝ)), mem_insert _ _⟩
  let x₁ : S := ⟨((0 : ℝ), (1 : ℝ)), mem_insert_of_mem _
    (mem_iUnion.mpr ⟨0, Or.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩⟩)⟩
  have hU_open : IsOpen U := isOpen_Iio.preimage (continuous_snd.comp continuous_subtypeVal)
  have hU_ne : U ≠ Set.univ := fun heq ↦ by
    have h1 : x₁ ∈ U := heq ▸ mem_univ x₁
    exact absurd h1 (by norm_num [x₁, U])
  have hx₀U : x₀ ∈ U := by norm_num [x₀, U]
  have hcl_sub : closure U ⊆ {p : S | p.val.2 ≤ 1 / 2} :=
    (isClosed_Iic.preimage (continuous_snd.comp continuous_subtypeVal)).closure_subset_iff.mpr
      fun p hp ↦ le_of_lt hp
  have hcomp_eq : connectedComponentIn (closure U) x₀ = {x₀} := by
    refine Subset.antisymm (fun p hp ↦ ?_)
      (singleton_subset_iff.mpr (mem_connectedComponentIn (subset_closure hx₀U)))
    have hp_le : p.val.2 ≤ 1 / 2 := hcl_sub (connectedComponentIn_subset (closure U) x₀ hp)
    rcases p.property with hp0 | hpB
    · exact mem_singleton_iff.mpr (Subtype.ext hp0)
    · obtain ⟨n, hn_spine | hn_tooth⟩ := mem_iUnion.mp hpB
      · exfalso; have hp2 : p.val.2 = 1 := mem_singleton_iff.mp hn_spine.2; linarith
      · exfalso
        let c : ℝ := (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 2)) / 2
        have hpos₁ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hpos₂ : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt_frac : (1 / ((n : ℝ) + 2) : ℝ) < 1 / ((n : ℝ) + 1) :=
          one_div_lt_one_div_of_lt hpos₁ (by linarith)
        have hc_gt : (1 / ((n : ℝ) + 2) : ℝ) < c := by dsimp [c]; linarith
        have hc_lt : c < 1 / ((n : ℝ) + 1) := by dsimp [c]; linarith
        have hcov : closure U ⊆ {q : S | q.val.1 < c} ∪ {q : S | c < q.val.1} := by
          intro q hq
          have hq_le : q.val.2 ≤ 1 / 2 := hcl_sub hq
          rcases q.property with hq0 | hqB
          · left
            change q.val.1 < c
            rw [hq0]
            dsimp [c]
            positivity
          · obtain ⟨m, hm_sp | hm_th⟩ := mem_iUnion.mp hqB
            · exfalso; have hq2 : q.val.2 = 1 := mem_singleton_iff.mp hm_sp.2; linarith
            · have hq1 : q.val.1 = 1 / ((m : ℝ) + 1) := mem_singleton_iff.mp hm_th.1
              by_cases hmn : m ≤ n
              · right
                change c < q.val.1
                rw [hq1]
                have hle : (1 / ((n : ℝ) + 1) : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
                  refine one_div_le_one_div_of_le (by positivity) ?_
                  exact_mod_cast Nat.succ_le_succ hmn
                exact lt_of_lt_of_le hc_lt hle
              · left
                change q.val.1 < c
                rw [hq1]
                have hlt : n + 1 ≤ m := Nat.lt_of_not_ge hmn
                have hle : (1 / ((m : ℝ) + 1) : ℝ) ≤ 1 / ((n : ℝ) + 2) := by
                  refine one_div_le_one_div_of_le hpos₂ ?_
                  have : (n + 2 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hlt
                  linarith
                exact lt_of_le_of_lt hle hc_gt
        have hleft : connectedComponentIn (closure U) x₀ ⊆ {q : S | q.val.1 < c} :=
          isPreconnected_connectedComponentIn.subset_left_of_subset_union
            (isOpen_Iio.preimage (continuous_fst.comp continuous_subtypeVal))
            (isOpen_Ioi.preimage (continuous_fst.comp continuous_subtypeVal))
            (disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)
            ((connectedComponentIn_subset _ _).trans hcov)
            ⟨x₀, mem_connectedComponentIn (subset_closure hx₀U), by dsimp [x₀, c]; positivity⟩
        have hp_lt : p.val.1 < c := hleft hp
        rw [hn_tooth.1] at hp_lt
        exact lt_asymm hp_lt hc_lt
  refine ⟨S, inferInstance, inferInstance, inferInstance, U, x₀, hU_open, hU_ne, hx₀U, ?_⟩
  rw [hcomp_eq, eq_empty_iff_forall_notMem]
  rintro y ⟨hy0, hy_fr⟩
  rw [mem_singleton_iff.mp hy0, hU_open.frontier_eq] at hy_fr
  exact hy_fr.2 hx₀U

private lemma golomb_isTopologicalBasis_and_t2_and_connected :
    ∃ t : TopologicalSpace ℕ+,
      @T2Space ℕ+ t ∧ @ConnectedSpace ℕ+ t := by
  let arithProg : ℕ → ℕ → Set ℕ+ := fun a b ↦ {n : ℕ+ | ∃ k : ℕ, (n : ℕ) = a + b * k}
  let B : Set (Set ℕ+) :=
    {s | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ s = arithProg a b}
  let t : TopologicalSpace ℕ+ := TopologicalSpace.generateFrom B
  have hB : @TopologicalSpace.IsTopologicalBasis ℕ+ t B := by
    refine ⟨?_, ?_, rfl⟩
    · rintro _ ⟨a₁, b₁, ha₁, hb₁, hc₁, rfl⟩ _ ⟨a₂, b₂, ha₂, hb₂, hc₂, rfl⟩ x
        ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      have hcx₁ : Nat.Coprime (x : ℕ) b₁ := by
        rw [hk₁]; exact (Nat.coprime_add_mul_left_left a₁ b₁ k₁).mpr hc₁
      have hcx₂ : Nat.Coprime (x : ℕ) b₂ := by
        rw [hk₂]; exact (Nat.coprime_add_mul_left_left a₂ b₂ k₂).mpr hc₂
      refine ⟨arithProg x (b₁ * b₂), ⟨x, b₁ * b₂, x.pos, Nat.mul_pos hb₁ hb₂,
        hcx₁.mul_right hcx₂, rfl⟩, ⟨0, by simp⟩, ?_⟩
      rintro n ⟨k, hk⟩
      refine ⟨⟨k₁ + b₂ * k, ?_⟩, ⟨k₂ + b₁ * k, ?_⟩⟩
      · rw [hk, hk₁]; ring
      · rw [hk, hk₂]; ring
    · refine sUnion_eq_univ_iff.mpr fun x ↦
        ⟨arithProg x 1, ⟨x, 1, x.pos, Nat.one_pos, Nat.coprime_one_right _, rfl⟩, ⟨0, by simp⟩⟩
  have ht2 : @T2Space ℕ+ t := by
    refine @T2Space.mk ℕ+ t fun x y hne ↦ ?_
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes ((x : ℕ) + (y : ℕ) + 1)
    have hxp : (x : ℕ) < p := by omega
    have hyp : (y : ℕ) < p := by omega
    have hcxp : Nat.Coprime (x : ℕ) p :=
      (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
        Nat.not_le_of_gt hxp (Nat.le_of_dvd x.pos hdvd)).symm
    have hcyp : Nat.Coprime (y : ℕ) p :=
      (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
        Nat.not_le_of_gt hyp (Nat.le_of_dvd y.pos hdvd)).symm
    refine ⟨arithProg x p, arithProg y p,
      hB.isOpen ⟨x, p, x.pos, hp.pos, hcxp, rfl⟩,
      hB.isOpen ⟨y, p, y.pos, hp.pos, hcyp, rfl⟩,
      ⟨0, by simp⟩, ⟨0, by simp⟩, disjoint_left.mpr fun z ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ?_⟩
    have hmod : (x : ℕ) % p = (y : ℕ) % p := by
      have h1 : ((x : ℕ) + p * k₁) % p = ((y : ℕ) + p * k₂) % p := by rw [← hk₁, hk₂]
      simpa [Nat.add_mul_mod_self_left] using h1
    rw [Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt hyp] at hmod
    exact hne (PNat.coe_injective hmod)
  have hconn : @ConnectedSpace ℕ+ t := by
    rw [@connectedSpace_iff_clopen ℕ+ t]
    refine ⟨inferInstance, fun U hU_clopen ↦ ?_⟩
    by_contra hneither
    rw [not_or] at hneither
    obtain ⟨x, hxU⟩ := ne_empty_iff_nonempty.mp hneither.1
    obtain ⟨y, hyUc⟩ := nonempty_compl.mpr hneither.2
    obtain ⟨_, ⟨a₁, b₁, ha₁, hb₁, hc₁, rfl⟩, _, hsub₁⟩ :=
      hB.isOpen_iff.mp hU_clopen.isOpen x hxU
    obtain ⟨_, ⟨a₂, b₂, ha₂, hb₂, hc₂, rfl⟩, _, hsub₂⟩ :=
      hB.isOpen_iff.mp hU_clopen.isClosed.isOpen_compl y hyUc
    let z_nat : ℕ := b₁ * b₂ * (a₁ + a₂ + 1)
    have hz_pos : 0 < z_nat := Nat.mul_pos (Nat.mul_pos hb₁ hb₂) (Nat.succ_pos _)
    let z : ℕ+ := ⟨z_nat, hz_pos⟩
    have hcl_mem : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → b ∣ z_nat →
        ∀ W : Set ℕ+, @IsOpen _ t W → z ∈ W → (W ∩ arithProg a b).Nonempty := by
      intro a b ha hb hcab hbz W hWo hzW
      obtain ⟨_, ⟨a₃, b₃, ha₃, hb₃, hc₃, rfl⟩, ⟨k₃, hk₃⟩, hW_sub⟩ := hB.isOpen_iff.mp hWo z hzW
      have hcz₃ : Nat.Coprime z_nat b₃ := by
        change Nat.Coprime (z : ℕ) b₃
        rw [hk₃]
        exact (Nat.coprime_add_mul_left_left a₃ b₃ k₃).mpr hc₃
      have hcb₃ : Nat.Coprime b b₃ := hcz₃.coprime_dvd_left hbz
      obtain ⟨r, hr₁, hr₃⟩ := Nat.chineseRemainder hcb₃ a z_nat
      let M : ℕ := r + b * b₃ * (a + z_nat + 1)
      have haM : a ≤ M := by
        have h1 : a ≤ a + z_nat + 1 := by omega
        have h2 : a + z_nat + 1 ≤ b * b₃ * (a + z_nat + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos hb hb₃)
        omega
      have hzM : z_nat ≤ M := by
        have h1 : z_nat ≤ a + z_nat + 1 := by omega
        have h2 : a + z_nat + 1 ≤ b * b₃ * (a + z_nat + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos hb hb₃)
        omega
      have hM_pos : 0 < M := lt_of_lt_of_le ha haM
      have hmod₁ : a ≡ M [MOD b] := by
        refine hr₁.symm.trans ?_
        change r % b = (r + b * b₃ * (a + z_nat + 1)) % b
        rw [mul_assoc, Nat.add_mul_mod_self_left]
      have hmod₃ : z_nat ≡ M [MOD b₃] := by
        refine hr₃.symm.trans ?_
        change r % b₃ = (r + b * b₃ * (a + z_nat + 1)) % b₃
        rw [mul_comm b b₃, mul_assoc, Nat.add_mul_mod_self_left]
      obtain ⟨k₁, hk₁⟩ := (Nat.modEq_iff_dvd' haM).mp hmod₁
      obtain ⟨k₃', hk₃'⟩ := (Nat.modEq_iff_dvd' hzM).mp hmod₃
      have hM₁ : M = a + b * k₁ := by
        have := Nat.add_sub_of_le haM
        rw [hk₁] at this
        exact this.symm
      have hM₃ : M = z_nat + b₃ * k₃' := by
        have := Nat.add_sub_of_le hzM
        rw [hk₃'] at this
        exact this.symm
      refine ⟨⟨M, hM_pos⟩, hW_sub ⟨k₃ + k₃', ?_⟩, ⟨k₁, hM₁⟩⟩
      change M = a₃ + b₃ * (k₃ + k₃')
      have hk₃_nat : z_nat = a₃ + b₃ * k₃ := hk₃
      rw [Nat.mul_add, ← add_assoc, ← hk₃_nat, hM₃]
    have hzU : z ∈ U := by
      have hz_cl : z ∈ @closure ℕ+ t U :=
        (@mem_closure_iff ℕ+ t z U).mpr fun W hWo hzW ↦
          let ⟨m, hmW, hm_prog⟩ := hcl_mem a₁ b₁ ha₁ hb₁ hc₁ ⟨b₂ * (a₁ + a₂ + 1), by ring⟩
            W hWo hzW
          ⟨m, hmW, hsub₁ hm_prog⟩
      rwa [(@IsClosed.closure_eq ℕ+ t U hU_clopen.isClosed)] at hz_cl
    have hzUc : z ∈ Uᶜ := by
      have hz_cl : z ∈ @closure ℕ+ t Uᶜ :=
        (@mem_closure_iff ℕ+ t z Uᶜ).mpr fun W hWo hzW ↦
          let ⟨m, hmW, hm_prog⟩ := hcl_mem a₂ b₂ ha₂ hb₂ hc₂ ⟨b₁ * (a₁ + a₂ + 1), by ring⟩
            W hWo hzW
          ⟨m, hmW, hsub₂ hm_prog⟩
      rwa [(@IsClosed.closure_eq ℕ+ t Uᶜ (@IsOpen.isClosed_compl ℕ+ t _ hU_clopen.isOpen))]
        at hz_cl
    exact hzUc hzU
  exact ⟨t, ht2, hconn⟩

/-- Sharpness of `CompactSpace` in `sierpinski_continuum_partition`: Golomb's topology on `ℕ+` is a
countable connected Hausdorff space partitioned into infinitely many pairwise disjoint closed
singletons. -/
theorem exists_not_compact_sierpinski_partition :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (F : ℕ → Set X), (∀ n, IsClosed (F n)) ∧ Pairwise (Disjoint on F) ∧
        (⋃ n, F n) = Set.univ ∧ (F 0).Nonempty ∧ (F 1).Nonempty := by
  obtain ⟨t, ht2, hconn⟩ := golomb_isTopologicalBasis_and_t2_and_connected
  let F : ℕ → Set ℕ+ := fun n ↦ {⟨n + 1, Nat.succ_pos n⟩}
  refine ⟨ℕ+, t, ht2, hconn, F, fun n ↦ @isClosed_singleton ℕ+ t _ _, fun m n hmn ↦ ?_, ?_,
    ⟨⟨1, Nat.succ_pos 0⟩, rfl⟩, ⟨⟨2, Nat.succ_pos 1⟩, rfl⟩⟩
  · refine disjoint_singleton.mpr fun h ↦ hmn ?_
    have := congrArg PNat.val h
    exact Nat.succ_injective this
  · refine eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨(x : ℕ) - 1, ?_⟩
    simp only [F]
    exact PNat.coe_injective (Nat.sub_add_cancel x.pos).symm

/-- Sharpness of `ConnectedSpace` in `sierpinski_continuum_partition`: the disconnected compact
Hausdorff space `Bool` can be partitioned into `{false}` and `{true}`. -/
theorem exists_not_connected_sierpinski_partition :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (F : ℕ → Set X), (∀ n, IsClosed (F n)) ∧ Pairwise (Disjoint on F) ∧
        (⋃ n, F n) = Set.univ ∧ (F 0).Nonempty ∧ (F 1).Nonempty := by
  let F : ℕ → Set Bool := fun
    | 0 => {false}
    | 1 => {true}
    | _ + 2 => ∅
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, F, fun n ↦ isClosed_discrete _,
    fun m n hmn ↦ ?_, eq_univ_iff_forall.mpr fun b ↦ ?_, ⟨false, rfl⟩, ⟨true, rfl⟩⟩
  · rcases m with _ | _ | m <;> rcases n with _ | _ | n <;>
      first | exact (hmn rfl).elim | simp [F]
  · cases b
    · exact mem_iUnion.mpr ⟨0, rfl⟩
    · exact mem_iUnion.mpr ⟨1, rfl⟩

/-- Sharpness of `IsClosed` in `sierpinski_continuum_partition`: `[0, 1]` can be partitioned into
`{0}` and `(0, 1]`. -/
theorem exists_not_closed_sierpinski_partition :
    ∃ (F : ℕ → Set unitInterval),
      Pairwise (Disjoint on F) ∧ (⋃ n, F n) = Set.univ ∧ (F 0).Nonempty ∧ (F 1).Nonempty := by
  let F : ℕ → Set unitInterval := fun
    | 0 => {0}
    | 1 => Ioc 0 1
    | _ + 2 => ∅
  refine ⟨F, fun m n hmn ↦ ?_, eq_univ_iff_forall.mpr fun t ↦ ?_, ⟨0, rfl⟩,
    ⟨1, zero_lt_one, le_rfl⟩⟩
  · rcases m with _ | _ | m <;> rcases n with _ | _ | n <;>
      first | exact (hmn rfl).elim | simp [F]
  · rcases eq_or_ne t 0 with rfl | ht0
    · exact mem_iUnion.mpr ⟨0, rfl⟩
    · exact mem_iUnion.mpr ⟨1, lt_of_le_of_ne unitInterval.nonneg' ht0.symm, unitInterval.le_one'⟩

/-- Sharpness of `Pairwise (Disjoint on F)` in `sierpinski_continuum_partition`: `[0, 1]` is
covered by the two closed sets `[0, 1/2]` and `[1/2, 1]`. -/
theorem exists_not_disjoint_sierpinski_partition :
    ∃ (F : ℕ → Set unitInterval),
      (∀ n, IsClosed (F n)) ∧ (⋃ n, F n) = Set.univ ∧ (F 0).Nonempty ∧ (F 1).Nonempty := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let F : ℕ → Set unitInterval := fun
    | 0 => Iic half
    | 1 => Ici half
    | _ + 2 => ∅
  refine ⟨F, fun n ↦ ?_, eq_univ_iff_forall.mpr fun t ↦ ?_, ⟨0, Subtype.coe_le_coe.mp
    (by norm_num [half])⟩, ⟨1, Subtype.coe_le_coe.mp (by norm_num [half])⟩⟩
  · rcases n with _ | _ | n
    · exact isClosed_Iic
    · exact isClosed_Ici
    · exact isClosed_empty
  · rcases le_total t half with ht | ht
    · exact mem_iUnion.mpr ⟨0, ht⟩
    · exact mem_iUnion.mpr ⟨1, ht⟩

/-- Sharpness of `CompactSpace` in `infinite_isClopen_of_continuum_partition`: Golomb's countable
connected Hausdorff space is partitioned into singleton continua `C n`, none of which is clopen. -/
theorem exists_not_compact_continuum_partition_not_isClopen :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : ℕ → Set Y),
      (∀ n, IsContinuum (C n)) ∧ Pairwise (Disjoint on C) ∧ (⋃ n, C n) = Set.univ ∧
        ∀ n, ¬ IsClopen (C n) := by
  obtain ⟨t, ht2, hconn⟩ := golomb_isTopologicalBasis_and_t2_and_connected
  let C : ℕ → Set ℕ+ := fun n ↦ {⟨n + 1, Nat.succ_pos n⟩}
  refine ⟨ℕ+, t, ht2, C, fun n ↦ ⟨⟨⟨n + 1, Nat.succ_pos n⟩, rfl⟩,
    @isCompact_singleton ℕ+ t _, @isConnected_singleton ℕ+ t _⟩, fun m n hmn ↦ ?_, ?_,
    fun n hcl ↦ ?_⟩
  · refine disjoint_singleton.mpr fun h ↦ hmn ?_
    exact Nat.succ_injective (congrArg PNat.val h)
  · refine eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨(x : ℕ) - 1, ?_⟩
    simp only [C]
    exact PNat.coe_injective (Nat.sub_add_cancel x.pos).symm
  · have huniv : C n = Set.univ := @IsClopen.eq_univ ℕ+ t hconn.toPreconnectedSpace _ hcl
      ⟨⟨n + 1, Nat.succ_pos n⟩, rfl⟩
    have hmem : (⟨n + 2, Nat.succ_pos (n + 1)⟩ : ℕ+) ∈ C n := huniv ▸ mem_univ _
    have hval := congrArg PNat.val hmem
    change n + 2 = n + 1 at hval
    omega

/-- Sharpness of `CompactSpace` in `not_exists_continuum_partition_of_compact_homogeneous`:
`ℤ × UnitAddCircle` (with discrete `ℤ`) is Hausdorff, topologically homogeneous, and partitioned
into countably many nontrivial continua `{Equiv.intEquivNat.symm n} ×ˢ Set.univ`. -/
theorem exists_homogeneous_t2_not_compact_continuum_partition :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : IsTopologicallyHomogeneous Y)
      (C : ℕ → Set Y),
      (∀ n, IsContinuum (C n)) ∧ (∀ n, (C n).Nontrivial) ∧
        Pairwise (Disjoint on C) ∧ (⋃ n, C n) = Set.univ := by
  let e := Equiv.intEquivNat.symm
  let C : ℕ → Set (ℤ × UnitAddCircle) := fun n ↦ {e n} ×ˢ Set.univ
  refine ⟨ℤ × UnitAddCircle, inferInstance, inferInstance, inferInstance, C, fun n ↦ ?_,
    fun n ↦ ?_, fun m n hmn ↦ ?_, eq_univ_iff_forall.mpr fun ⟨k, θ⟩ ↦ ?_⟩
  · have himg : C n = (fun θ : UnitAddCircle ↦ (e n, θ)) '' Set.univ := by
      ext ⟨k, θ⟩; simp [C, eq_comm]
    rw [himg]
    exact isContinuum_univ.image (continuous_const.prodMk continuous_id).continuousOn
  · refine ⟨(e n, (0 : UnitAddCircle)), ⟨rfl, mem_univ _⟩,
      (e n, ((1 / 2 : ℝ) : UnitAddCircle)), ⟨rfl, mem_univ _⟩, fun h ↦ ?_⟩
    have h01 : (0 : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := congrArg Prod.snd h
    rw [show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) from rfl,
      AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by simp) (by norm_num)] at h01
    norm_num at h01
  · refine disjoint_left.mpr fun ⟨k, _⟩ h1 h2 ↦ hmn ?_
    exact e.injective (h1.1.symm.trans h2.1)
  · exact mem_iUnion.mpr ⟨Equiv.intEquivNat k, by simp [C, e]⟩

/-- Sharpness of `BaireSpace` in `infinite_isolatedPoints_of_countable_infinite_baire`: the
rational space `ℚ` is countable, infinite, and `T₁`, yet has no isolated points. -/
theorem not_infinite_isolatedPoints_rat :
    ¬ {q : ℚ | IsOpen ({q} : Set ℚ)}.Infinite := by
  have heq : {q : ℚ | IsOpen ({q} : Set ℚ)} = ∅ := by
    ext q
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro ho
    have hne : (𝓝[≠] q).NeBot := inferInstance
    exact hne.ne ((isOpen_singleton_iff_punctured_nhds q).mp ho)
  rw [heq]
  exact Set.finite_empty.not_infinite

/-- Sharpness of `Countable` in `infinite_isolatedPoints_of_countable_infinite_baire`: the real
line `ℝ` is an infinite $T_1$ Baire space with no isolated points. -/
theorem not_infinite_isolatedPoints_real :
    ¬ {x : ℝ | IsOpen ({x} : Set ℝ)}.Infinite := by
  have heq : {x : ℝ | IsOpen ({x} : Set ℝ)} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro ho
    have hne : (𝓝[≠] x).NeBot := inferInstance
    exact hne.ne ((isOpen_singleton_iff_punctured_nhds x).mp ho)
  rw [heq]
  exact Set.finite_empty.not_infinite

/-- Sharpness of `T1Space` in `infinite_isolatedPoints_of_countable_infinite_baire`: `ℕ` with
the indiscrete topology `⊤` is countable, infinite, and Baire, yet has no isolated points. -/
theorem exists_not_t1_countable_infinite_baire_no_isolated :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : BaireSpace Q) (_ : Countable Q) (_ : Infinite Q),
      ¬ {q : Q | IsOpen ({q} : Set Q)}.Infinite := by
  let t : TopologicalSpace ℕ := ⊤
  have hB : @BaireSpace ℕ t := by
    refine ⟨fun f ho hd ↦ ?_⟩
    have hne : ∀ n, (f n).Nonempty := fun n ↦ (hd n).nonempty
    have huniv : ∀ n, f n = Set.univ := fun n ↦ by
      rcases (@TopologicalSpace.isOpen_top_iff ℕ (f n)).mp (ho n) with h | h
      · exact ((hne n).ne_empty h).elim
      · exact h
    simp [huniv]
  refine ⟨ℕ, t, hB, inferInstance, inferInstance, ?_⟩
  have heq : {q : ℕ | @IsOpen ℕ t ({q} : Set ℕ)} = ∅ := by
    ext q
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro ho
    rcases (@TopologicalSpace.isOpen_top_iff ℕ ({q} : Set ℕ)).mp ho with h | h
    · exact (singleton_nonempty q).ne_empty h
    · have hmem : q + 1 ∈ ({q} : Set ℕ) := h ▸ mem_univ (q + 1)
      simp at hmem
  rw [heq]
  exact Set.finite_empty.not_infinite

/-- Sharpness of `T2Space` in `exists_eq_univ_of_iUnion_isClosed_pairwise_disjoint`:
`CofiniteTopology ℕ` is compact, connected, and `T₁`, yet admits a countable pairwise disjoint
partition into proper nonempty closed singletons. -/
theorem exists_isClosed_partition_cofiniteTopology_nat_not_univ :
    CompactSpace (CofiniteTopology ℕ) ∧
    ConnectedSpace (CofiniteTopology ℕ) ∧
    T1Space (CofiniteTopology ℕ) ∧
    ∃ F : ℕ → Set (CofiniteTopology ℕ),
      (∀ n, IsClosed (F n)) ∧ Pairwise (Disjoint on F) ∧
      (⋃ n, F n) = Set.univ ∧ (∀ n, F n ≠ Set.univ) := by
  have hcomp : CompactSpace (CofiniteTopology ℕ) := by
    refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hUcov (mem_univ (CofiniteTopology.of 0)))
    have hfin : (U i₀)ᶜ.Finite := (CofiniteTopology.isOpen_iff.mp (hUo i₀)) ⟨_, hi₀⟩
    choose g hg using fun x (_ : x ∈ (U i₀)ᶜ) ↦ mem_iUnion.mp (hUcov (mem_univ x))
    classical
    refine ⟨insert i₀ (hfin.toFinset.attach.image fun x ↦ g x.val
        (hfin.mem_toFinset.mp x.property)),
      fun x _ ↦ ?_⟩
    by_cases hx : x ∈ U i₀
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hx⟩
    · exact mem_iUnion₂.mpr ⟨g x hx, Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨x, hfin.mem_toFinset.mpr hx⟩, Finset.mem_attach _ _, rfl⟩),
        hg x hx⟩
  have hconn : ConnectedSpace (CofiniteTopology ℕ) := by
    refine connectedSpace_iff_univ.mpr ⟨⟨CofiniteTopology.of 0, trivial⟩, ?_⟩
    intro U V hUo hVo _ ⟨u, _, hu⟩ ⟨v, _, hv⟩
    have hfin : (U ∩ V)ᶜ.Finite := compl_inter U V ▸
      ((CofiniteTopology.isOpen_iff.mp hUo) ⟨u, hu⟩).union
        ((CofiniteTopology.isOpen_iff.mp hVo) ⟨v, hv⟩)
    have hinf : (Set.univ : Set (CofiniteTopology ℕ)).Infinite :=
      Set.infinite_univ_iff.mpr ((Equiv.infinite_iff CofiniteTopology.of).mp inferInstance)
    obtain ⟨w, _, hw⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨w, trivial, by_contra fun h ↦ hw h⟩
  refine ⟨hcomp, hconn, ⟨fun x ↦ CofiniteTopology.isClosed_iff.mpr (Or.inr (finite_singleton x))⟩,
    fun n ↦ {CofiniteTopology.of n},
    fun _ ↦ CofiniteTopology.isClosed_iff.mpr (Or.inr (finite_singleton _)),
    fun _ _ hmn ↦ disjoint_singleton.mpr (fun h ↦ hmn (CofiniteTopology.of.injective h)),
    by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨CofiniteTopology.of.symm x, by simp⟩⟩,
    fun n hn ↦ by
      have hmem : CofiniteTopology.of (n + 1) ∈ ({CofiniteTopology.of n} : Set _) := by
        dsimp only at hn; rw [hn]; trivial
      have hne := CofiniteTopology.of.injective (mem_singleton_iff.mp hmem)
      omega⟩

/-- Positive witness on `ℝ` for `IsConnected.sUnion_of_forall_inter_nonempty`. -/
theorem isConnected_Icc_union_Icc_real :
    IsConnected (Icc (0 : ℝ) 1 ∪ ⋃₀ {Icc (1 : ℝ) 2, Icc (0 : ℝ) 3}) := by
  refine IsConnected.sUnion_of_forall_inter_nonempty (isConnected_Icc zero_le_one) ?_ ?_
  · rintro S (rfl | rfl) <;> exact isConnected_Icc (by norm_num)
  · rintro S (rfl | rfl)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩

/-- Negative witness on `ℝ` for `IsConnected.sUnion_of_forall_inter_nonempty`. -/
theorem not_isConnected_Icc_union_Icc_disjoint_real :
    ¬ IsConnected (Icc (0 : ℝ) 1 ∪ ⋃₀ {Icc (2 : ℝ) 3}) := by
  intro h
  obtain ⟨_, _, hx_lt, hx_gt⟩ := h.isPreconnected (Iio (3 / 2 : ℝ)) (Ioi (3 / 2 : ℝ))
    isOpen_Iio isOpen_Ioi
    (by rintro y (⟨_, hy1⟩ | ⟨S, rfl, hy2, _⟩)
        · exact Or.inl (lt_of_le_of_lt hy1 (by norm_num))
        · exact Or.inr (lt_of_lt_of_le (by norm_num) hy2))
    ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩, by norm_num⟩
    ⟨2, Or.inr ⟨Icc 2 3, rfl, ⟨le_rfl, by norm_num⟩⟩, by norm_num⟩
  exact lt_asymm hx_lt hx_gt

/-- Positive witness on `unitInterval` for
`IsConnected.isConnected_compl_connectedComponentIn_compl`. -/
theorem isConnected_compl_connectedComponentIn_Ioo_compl_unitInterval :
    IsConnected (connectedComponentIn (Ioo (0 : unitInterval) 1)ᶜ (0 : unitInterval))ᶜ :=
  IsConnected.isConnected_compl_connectedComponentIn_compl (Q := Ioo (0 : unitInterval) 1)
    isOpen_Ioo (isConnected_Ioo zero_lt_one) isOpen_Ioo.isClosed_compl.isCompact
    fun h0 ↦ lt_irrefl (0 : unitInterval) h0.1

/-- Negative witness on `ℝ` showing connectedness of `Q` cannot be dropped in
`IsConnected.isConnected_compl_connectedComponentIn_compl`. -/
theorem not_isConnected_compl_connectedComponentIn_union_Ioo_compl_real :
    ¬ IsConnected (connectedComponentIn (Ioo (0 : ℝ) 1 ∪ Ioo 1 2)ᶜ (1 : ℝ))ᶜ := by
  have h1_mem : (1 : ℝ) ∈ (Ioo (0 : ℝ) 1 ∪ Ioo 1 2)ᶜ := by simp
  have hcomp_eq : connectedComponentIn (Ioo (0 : ℝ) 1 ∪ Ioo 1 2)ᶜ (1 : ℝ) = {1} := by
    refine Subset.antisymm (fun x hx ↦ by_contra fun hx1 ↦ ?_)
      (singleton_subset_iff.mpr (mem_connectedComponentIn h1_mem))
    have hconn := (isConnected_connectedComponentIn_iff.mpr h1_mem).isPreconnected
    have hsub := connectedComponentIn_subset (Ioo (0 : ℝ) 1 ∪ Ioo 1 2)ᶜ (1 : ℝ)
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · obtain ⟨_, _, h1, h2⟩ := hconn (Ioi (1 / 2 : ℝ)) (Iio (1 / 2 : ℝ)) isOpen_Ioi isOpen_Iio
        (fun y hy ↦ if hyh : y = 1 / 2 then
          ((hsub hy) (Or.inl ⟨by norm_num [hyh], by norm_num [hyh]⟩)).elim
          else (lt_or_gt_of_ne hyh).symm)
        ⟨1, mem_connectedComponentIn h1_mem, by norm_num⟩
        ⟨x, hx, by_contra fun hge ↦
          (hsub hx) (Or.inl ⟨lt_of_lt_of_le (by norm_num) (not_lt.mp hge), hlt⟩)⟩
      exact lt_asymm h1 h2
    · obtain ⟨_, _, h1, h2⟩ := hconn (Iio (3 / 2 : ℝ)) (Ioi (3 / 2 : ℝ)) isOpen_Iio isOpen_Ioi
        (fun y hy ↦ if hyh : y = 3 / 2 then
          ((hsub hy) (Or.inr ⟨by norm_num [hyh], by norm_num [hyh]⟩)).elim
          else lt_or_gt_of_ne hyh)
        ⟨1, mem_connectedComponentIn h1_mem, by norm_num⟩
        ⟨x, hx, by_contra fun hle ↦
          (hsub hx) (Or.inr ⟨hgt, lt_of_le_of_lt (not_lt.mp hle) (by norm_num)⟩)⟩
      exact lt_asymm h1 h2
  rw [hcomp_eq]
  intro h
  obtain ⟨_, _, hlt, hgt⟩ := h.isPreconnected (Iio (1 : ℝ)) (Ioi (1 : ℝ)) isOpen_Iio isOpen_Ioi
    (fun _ hy ↦ lt_or_gt_of_ne hy) ⟨0, zero_ne_one, zero_lt_one⟩ ⟨2, by norm_num, one_lt_two⟩
  exact lt_asymm hlt hgt

/-- Positive witness on `ℝ` for `IsContinuum.exists_strict_superset_subcontinuum_disjoint`. -/
theorem exists_strict_superset_subcontinuum_disjoint_Icc_real :
    ∃ B : Set ℝ, IsContinuum B ∧ Icc (0 : ℝ) 1 ⊂ B ∧ B ⊆ Icc 0 2 ∧ Disjoint B {2} :=
  (isContinuum_Icc_real (by norm_num)).exists_strict_superset_subcontinuum_disjoint
    (isContinuum_Icc_real zero_le_one) (Icc_subset_Icc_right (by norm_num))
    isClosed_singleton (disjoint_singleton_right.mpr (by norm_num)) ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩

/-- Negative witness on `ℝ` showing closedness of `F` cannot be dropped in
`IsContinuum.exists_strict_superset_subcontinuum_disjoint`. -/
theorem not_exists_strict_superset_subcontinuum_disjoint_Ioi_real :
    ¬ ∃ B : Set ℝ, IsContinuum B ∧ Icc (0 : ℝ) 1 ⊂ B ∧ B ⊆ Icc 0 2 ∧ Disjoint B (Ioi 1) := by
  rintro ⟨B, _, hsub_strict, hB_E, hB_disj⟩
  obtain ⟨b, hbB, hb_not⟩ := exists_of_ssubset hsub_strict
  have hb_gt1 : 1 < b := by_contra fun hb_le1 ↦
    hb_not ⟨(hB_E hbB).1, not_lt.mp hb_le1⟩
  exact disjoint_left.mp hB_disj hbB hb_gt1

end WitnessesAndSharpness

end TopologicalSpace
