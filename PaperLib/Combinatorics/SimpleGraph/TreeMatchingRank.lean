module

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Matching Rank of Forests, Longest-Path Degrees, and Alternating-Path Exchange in PM-Trees

This module develops structural and linear-algebraic matching theory for finite acyclic graphs and
trees on canonical `SimpleGraph` carriers:

1. **Forest and tree adjacency rank (`2 * maxMatchingSize`)**: using rank-one pivot deflation
   (`Matrix.pivotDeflate`) twice on a pendant edge, the adjacency matrix `F.adjMatrix D` over any
   division ring `D` satisfies `(F.adjMatrix D).divRingRank = 2 * F.maxMatchingSize` for every
   finite forest `F` (`SimpleGraph.IsAcyclic.divRingRank_adjMatrix_eq_two_mul_maxMatchingSize`).
   Over a commutative field `K`, this yields `(F.adjMatrix K).rank = 2 * F.maxMatchingSize`, and
   for any finite tree `T`, the existence of a perfect matching is equivalent both to
   `2 * T.maxMatchingSize = Fintype.card V` and to full adjacency rank
   `(T.adjMatrix K).rank = Fintype.card V`.
2. **PM-tree longest-path degree lemma**: on any finite tree `T` admitting a perfect matching `M`,
   every longest simple path `p` of length at least `2` has endpoint degrees `1` and penultimate
   vertex degrees `2` (`SimpleGraph.IsTree.degree_longest_path_of_isPerfectMatching`).
3. **Dual pendant existence and alternating-path exchange in PM-trees**: starting from any pendant
   vertex `x` of a finite tree `T` with perfect matching `M`, greedy alternating extension produces
   a distinct dual pendant `xStar` (`T.degree xStar = 1`, `xStar ≠ x`) whose unique path
   `p := hT.uniquePath x xStar` is `M`-alternating, starts and ends with edges of `M`, has odd
   length, and yields by symmetric difference a perfect matching on `T.induce ({x, xStar} : Set V)ᶜ`
   (`SimpleGraph.IsTree.exists_dual_pendant_of_isPerfectMatching`). Attaching a new vertex `u`
   uniquely to `x` and deleting `xStar` in any ambient graph preserves both the tree property and
   existence of a perfect matching.
4. **Concrete non-vacuity and sharpness witnesses** on `pathGraph 4`, `pathGraph 3`, and
   `pathGraph 2`.

## References

* Yong Lu, Qi Shen, *The row left rank of a quaternion unit gain graph in terms of maximum
  degree*, arXiv:2504.06674 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped symmDiff

namespace SimpleGraph

/-! ### 1. Forest & Tree Adjacency Rank (`2 * maxMatchingSize`) -/

section ForestRank

private lemma divRingRank_eq_divRingRank_submatrix_of_eq_zero {V D : Type*} [Fintype V]
    [DivisionRing D] (S : Set V) [Fintype S] (M : Matrix V V D)
    (hrow : ∀ i, i ∉ S → ∀ j, M i j = 0) (hcol : ∀ j, j ∉ S → ∀ i, M i j = 0) :
    M.divRingRank = (M.submatrix (Subtype.val : S → V) (Subtype.val : S → V)).divRingRank := by
  classical
  let M' : Matrix S S D := M.submatrix (Subtype.val : S → V) (Subtype.val : S → V)
  let extendZero : (S → D) →ₗ[Dᵐᵒᵖ] (V → D) :=
    { toFun := fun v i ↦ if hi : i ∈ S then v ⟨i, hi⟩ else 0
      map_add' := fun v w ↦ funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
      map_smul' := fun c v ↦ funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi] }
  have hinj : Function.Injective extendZero := by
    intro v w hvw
    ext i
    have hi := congrFun hvw i.val
    simpa [extendZero, i.property] using hi
  have hcol_eq : ∀ j : S, extendZero (M'.col j) = M.col j.val := by
    intro j
    ext i
    by_cases hi : i ∈ S
    · simp [extendZero, hi, M']
    · simp [extendZero, hi, hrow i hi j.val]
  have hmap : M'.rightColSpace.map extendZero = M.rightColSpace := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Matrix.rightColSpace_eq_span_cols, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      change extendZero (M'.col j) ∈ M.rightColSpace
      rw [hcol_eq j]
      exact M.col_mem_rightColSpace j.val
    · rw [Matrix.rightColSpace_eq_span_cols, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j ∈ S
      · rw [← hcol_eq ⟨j, hj⟩]
        exact Submodule.mem_map_of_mem (M'.col_mem_rightColSpace ⟨j, hj⟩)
      · have hzero : M.col j = 0 := funext fun i ↦ hcol j hj i
        rw [hzero]
        exact Submodule.zero_mem _
  have heq : Module.finrank Dᵐᵒᵖ M'.rightColSpace =
      Module.finrank Dᵐᵒᵖ (M'.rightColSpace.map extendZero) :=
    (M'.rightColSpace.equivMapOfInjective extendZero hinj).finrank_eq
  rw [Matrix.divRingRank_def, Matrix.divRingRank_def, ← hmap, heq]

/-- Deleting an isolated vertex (`degree = 0`) preserves the division-ring rank of the adjacency
matrix. -/
theorem divRingRank_adjMatrix_eq_induce_compl_singleton_of_degree_eq_zero
    {V D : Type*} [Fintype V] [DivisionRing D]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} (hx : G.degree x = 0)
    [Fintype ({x}ᶜ : Set V)] [DecidableRel (G.induce ({x}ᶜ : Set V)).Adj] :
    (G.adjMatrix D).divRingRank = ((G.induce ({x}ᶜ : Set V)).adjMatrix D).divRingRank := by
  have hno : ∀ v, ¬G.Adj x v := by
    intro v hv
    have : 0 < G.degree x := by
      rw [← card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨v, (mem_neighborFinset G x v).mpr hv⟩
    omega
  have hsub :
      (G.adjMatrix D).submatrix (Subtype.val : ({x}ᶜ : Set V) → V) Subtype.val =
        (G.induce ({x}ᶜ : Set V)).adjMatrix D := by
    ext a b
    simp [adjMatrix_apply]
  rw [← hsub]
  refine divRingRank_eq_divRingRank_submatrix_of_eq_zero ({x}ᶜ : Set V) (G.adjMatrix D) ?_ ?_
  · intro i hi j
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hi
    rw [hi]
    simp [adjMatrix_apply, hno j]
  · intro j hj i
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hj
    rw [hj]
    have hnix : ¬G.Adj i x := fun h ↦ hno i h.symm
    simp [adjMatrix_apply, hnix]

/-- Deleting a pendant vertex `x` (`G.degree x = 1`) together with its unique neighbor `y` drops
the division-ring rank of the adjacency matrix by exactly `2` via two `Matrix.pivotDeflate`
steps. -/
theorem divRingRank_adjMatrix_eq_induce_compl_add_two_of_isPendant
    {V D : Type*} [Fintype V] [DivisionRing D]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (hx : G.IsPendant x) (hxy : G.Adj x y)
    [Fintype ({x, y}ᶜ : Set V)] [DecidableRel (G.induce ({x, y}ᶜ : Set V)).Adj] :
    (G.adjMatrix D).divRingRank = ((G.induce ({x, y}ᶜ : Set V)).adjMatrix D).divRingRank + 2 := by
  let A : Matrix V V D := G.adjMatrix D
  let B : Matrix V V D := A.pivotDeflate x y
  let C : Matrix V V D := B.pivotDeflate y x
  have huniq : ∀ {z}, G.Adj x z → z = y := fun hz ↦ hx.existsUnique_adj.unique hz hxy
  have hxy_A : A x y ≠ 0 := by simp [A, adjMatrix_apply, hxy]
  have hBA : B.divRingRank + 1 = A.divRingRank := Matrix.divRingRank_pivotDeflate_add_one hxy_A
  have hByx : B y x ≠ 0 := by
    have hxx : A x x = 0 := by simp [A, adjMatrix_apply]
    have hyx : A y x = 1 := by simp [A, adjMatrix_apply, hxy.symm]
    simp [B, Matrix.pivotDeflate_apply, hxx, hyx]
  have hCB : C.divRingRank + 1 = B.divRingRank := Matrix.divRingRank_pivotDeflate_add_one hByx
  have hrow_x : ∀ b, B x b = 0 := fun b ↦ Matrix.pivotDeflate_apply_row_eq_zero hxy_A b
  have hcol_y : ∀ a, B a y = 0 := fun a ↦ Matrix.pivotDeflate_apply_col_eq_zero hxy_A a
  have hC_row : ∀ i, i ∉ ({x, y}ᶜ : Set V) → ∀ j, C i j = 0 := by
    intro i hi j
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hi
    rcases hi with hix | hiy
    · rw [hix]
      simp [C, Matrix.pivotDeflate_apply, hrow_x j, hrow_x x]
    · rw [hiy]
      exact Matrix.pivotDeflate_apply_row_eq_zero hByx j
  have hC_col : ∀ j, j ∉ ({x, y}ᶜ : Set V) → ∀ i, C i j = 0 := by
    intro j hj i
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hj
    rcases hj with hjx | hjy
    · rw [hjx]
      exact Matrix.pivotDeflate_apply_col_eq_zero hByx i
    · rw [hjy]
      simp [C, Matrix.pivotDeflate_apply, hcol_y i, hcol_y y]
  have hC_sub :
      C.submatrix (Subtype.val : ({x, y}ᶜ : Set V) → V) Subtype.val =
        (G.induce ({x, y}ᶜ : Set V)).adjMatrix D := by
    ext a b
    have hay : a.val ≠ y := fun h ↦ a.property (Or.inr h)
    have hby : b.val ≠ y := fun h ↦ b.property (Or.inr h)
    have hax_zero : A a.val x = 0 := by
      simp only [A, adjMatrix_apply, ite_eq_right_iff, one_ne_zero]
      intro hadj
      exact hay (huniq hadj.symm)
    have hxb_zero : A x b.val = 0 := by
      simp only [A, adjMatrix_apply, ite_eq_right_iff, one_ne_zero]
      intro hadj
      exact hby (huniq hadj)
    have hxx_zero : A x x = 0 := by simp [A, adjMatrix_apply]
    have hBax : B a.val x = 0 := by simp [B, Matrix.pivotDeflate_apply, hax_zero, hxx_zero]
    have hBab : B a.val b.val = A a.val b.val := by simp [B, Matrix.pivotDeflate_apply, hxb_zero]
    simp only [Matrix.submatrix_apply, C, Matrix.pivotDeflate_apply, hBax, zero_mul, sub_zero,
      hBab, A, adjMatrix_apply, induce_adj]
  have hC_rank : C.divRingRank = ((G.induce ({x, y}ᶜ : Set V)).adjMatrix D).divRingRank := by
    rw [divRingRank_eq_divRingRank_submatrix_of_eq_zero ({x, y}ᶜ : Set V) C hC_row hC_col, hC_sub]
  calc
    (G.adjMatrix D).divRingRank = A.divRingRank := rfl
    _ = B.divRingRank + 1 := hBA.symm
    _ = C.divRingRank + 2 := by rw [← hCB]
    _ = ((G.induce ({x, y}ᶜ : Set V)).adjMatrix D).divRingRank + 2 := by rw [hC_rank]

/-- Deleting an isolated vertex preserves `SimpleGraph.maxMatchingSize`. -/
theorem maxMatchingSize_eq_induce_compl_singleton_of_degree_eq_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {x : V}
    (hx : G.degree x = 0) [Fintype ({x}ᶜ : Set V)] :
    G.maxMatchingSize = (G.induce ({x}ᶜ : Set V)).maxMatchingSize := by
  classical
  have hno : ∀ v, ¬G.Adj x v := by
    intro v hv
    have : 0 < G.degree x := by
      rw [← card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨v, (mem_neighborFinset G x v).mpr hv⟩
    omega
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    have hx_not : ∀ e ∈ M, x ∉ e := by
      intro e he hxe
      induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := hM.1 he
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact hno b hadj
      · exact hno a hadj.symm
    let f : Sym2 ({x}ᶜ : Set V) ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    let Mpre : Finset (Sym2 ({x}ᶜ : Set V)) :=
      Finset.univ.filter fun e : Sym2 ({x}ᶜ : Set V) ↦ f e ∈ M
    have hMpre_match :
        (G.induce ({x}ᶜ : Set V)).IsMatchingSet (Mpre : Set (Sym2 ({x}ᶜ : Set V))) := by
      refine ⟨?_, ?_⟩
      · intro e he
        induction e using Sym2.ind with | _ a b =>
        exact hM.1 (Finset.mem_filter.mp he).2
      · intro e₁ he₁ e₂ he₂ hne
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        have hdisj := hM.2 (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2
          (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2 (f.injective.ne hne)
        exact Set.disjoint_left.mp hdisj
          (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)
    have hcard_eq : Mpre.card = M.card := by
      refine Finset.card_bij (fun e _ ↦ f e) (fun e he ↦ (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ f.injective h) (fun e he ↦ ?_)
      induction e using Sym2.ind with | _ a b =>
      have ha : a ∈ ({x}ᶜ : Set V) := fun h ↦ hx_not s(a, b) he (h ▸ Sym2.mem_mk_left _ _)
      have hb : b ∈ ({x}ᶜ : Set V) := fun h ↦ hx_not s(a, b) he (h ▸ Sym2.mem_mk_right _ _)
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    rw [← hcard, ← hcard_eq]
    exact hMpre_match.card_le_maxMatchingSize
  · obtain ⟨M', hM', hcard'⟩ :=
      (G.induce ({x}ᶜ : Set V)).exists_isMatchingSet_card_eq_maxMatchingSize
    let f : Sym2 ({x}ᶜ : Set V) ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    have hf_match : G.IsMatchingSet ((M'.map f : Finset (Sym2 V)) : Set (Sym2 V)) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rw [Finset.coe_map, Set.mem_image] at he
        obtain ⟨e', he', rfl⟩ := he
        induction e' using Sym2.ind with | _ a b =>
        exact hM'.1 he'
      · intro e₁ he₁ e₂ he₂ hne
        rw [Finset.coe_map, Set.mem_image] at he₁ he₂
        obtain ⟨e₁', he₁', rfl⟩ := he₁
        obtain ⟨e₂', he₂', rfl⟩ := he₂
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        rcases Sym2.mem_map.mp hv₁ with ⟨v₁, hv₁', rfl⟩
        rcases Sym2.mem_map.mp hv₂ with ⟨v₂, hv₂', hv_eq⟩
        obtain rfl : v₁ = v₂ := Subtype.val_injective hv_eq.symm
        exact Set.disjoint_left.mp (hM'.2 he₁' he₂' (fun h ↦ hne (congrArg f h))) hv₁' hv₂'
    have hle := hf_match.card_le_maxMatchingSize
    rwa [Finset.card_map, hcard'] at hle

/-- Deleting a pendant vertex `x` together with its unique neighbor `y` drops
`SimpleGraph.maxMatchingSize` by exactly `1`. -/
theorem maxMatchingSize_eq_induce_compl_add_one_of_isPendant
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (hx : G.IsPendant x) (hxy : G.Adj x y) [Fintype ({x, y}ᶜ : Set V)] :
    G.maxMatchingSize = (G.induce ({x, y}ᶜ : Set V)).maxMatchingSize + 1 := by
  classical
  have huniq : ∀ {z}, G.Adj x z → z = y := fun hz ↦ hx.existsUnique_adj.unique hz hxy
  let S : Set V := {x, y}ᶜ
  let f : Sym2 S ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    let M_in : Finset (Sym2 V) := M.filter fun e ↦ x ∉ e ∧ y ∉ e
    let M_out : Finset (Sym2 V) := M.filter fun e ↦ x ∈ e ∨ y ∈ e
    have hsplit : M_in.card + M_out.card = M.card := by
      have hnot : M_out = M.filter fun e ↦ ¬(x ∉ e ∧ y ∉ e) := by
        ext e; simp only [M_out, Finset.mem_filter]; exact and_congr_right fun _ ↦ by tauto
      rw [hnot]
      exact Finset.card_filter_add_card_filter_not _
    have hM_out_le : M_out.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      have he₁M : e₁ ∈ M := (Finset.mem_filter.mp he₁).1
      have he₂M : e₂ ∈ M := (Finset.mem_filter.mp he₂).1
      have hmem_y : ∀ {e : Sym2 V}, e ∈ M → (x ∈ e ∨ y ∈ e) → y ∈ e := by
        intro e he hxy_e
        rcases hxy_e with hxe | hye
        · induction e using Sym2.ind with | _ a b =>
          have hadj : G.Adj a b := hM.1 he
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · rw [huniq hadj]; exact Sym2.mem_mk_right _ _
          · rw [huniq hadj.symm]; exact Sym2.mem_mk_left _ _
        · exact hye
      exact hM.eq_of_mem he₁M he₂M
        (hmem_y he₁M (Finset.mem_filter.mp he₁).2)
        (hmem_y he₂M (Finset.mem_filter.mp he₂).2)
    let M' : Finset (Sym2 S) := Finset.univ.filter fun e ↦ f e ∈ M_in
    have hM'_match : (G.induce S).IsMatchingSet (M' : Set (Sym2 S)) := by
      refine ⟨?_, ?_⟩
      · intro e he
        induction e using Sym2.ind with | _ a b =>
        exact hM.1 (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).1
      · intro e₁ he₁ e₂ he₂ hne
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        have hdisj := hM.2
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2).1
          (f.injective.ne hne)
        exact Set.disjoint_left.mp hdisj
          (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)
    have hM'_card : M'.card = M_in.card := by
      refine Finset.card_bij (fun e _ ↦ f e) (fun e he ↦ (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ f.injective h) (fun e he ↦ ?_)
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨-, hax, hay⟩ := Finset.mem_filter.mp he
      have haS : a ∈ S := by
        rintro (rfl | rfl)
        · exact hax (Sym2.mem_mk_left _ _)
        · exact hay (Sym2.mem_mk_left _ _)
      have hbS : b ∈ S := by
        rintro (rfl | rfl)
        · exact hax (Sym2.mem_mk_right _ _)
        · exact hay (Sym2.mem_mk_right _ _)
      exact ⟨s(⟨a, haS⟩, ⟨b, hbS⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    have hle : M'.card ≤ (G.induce {x, y}ᶜ).maxMatchingSize := hM'_match.card_le_maxMatchingSize
    omega
  · obtain ⟨M', hM', hcard'⟩ := (G.induce S).exists_isMatchingSet_card_eq_maxMatchingSize
    let N : Finset (Sym2 V) := insert s(x, y) (M'.map f)
    have hnotmem : s(x, y) ∉ M'.map f := by
      intro hmem
      rw [Finset.mem_map] at hmem
      obtain ⟨e, -, he⟩ := hmem
      have hx_in : x ∈ f e := he ▸ Sym2.mem_mk_left x y
      obtain ⟨v, -, hv⟩ := Sym2.mem_map.mp hx_in
      exact v.property (Or.inl hv)
    have hN_match : G.IsMatchingSet (N : Set (Sym2 V)) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he'
        · exact hxy
        · rw [Finset.mem_map] at he'
          obtain ⟨e', he'', rfl⟩ := he'
          induction e' using Sym2.ind with | _ a b =>
          exact hM'.1 he''
      · intro e₁ he₁ e₂ he₂ hne
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₁) with rfl | he₁' <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₂) with rfl | he₂'
        · exact hne rfl
        · rw [Finset.mem_map] at he₂'
          obtain ⟨e', -, rfl⟩ := he₂'
          obtain ⟨w, -, rfl⟩ := Sym2.mem_map.mp hv₂
          exact w.property (Sym2.mem_iff.mp hv₁)
        · rw [Finset.mem_map] at he₁'
          obtain ⟨e', -, rfl⟩ := he₁'
          obtain ⟨w, -, rfl⟩ := Sym2.mem_map.mp hv₁
          exact w.property (Sym2.mem_iff.mp hv₂)
        · rw [Finset.mem_map] at he₁' he₂'
          obtain ⟨e₁', he₁'', rfl⟩ := he₁'
          obtain ⟨e₂', he₂'', rfl⟩ := he₂'
          obtain ⟨v₁, hv₁', rfl⟩ := Sym2.mem_map.mp hv₁
          obtain ⟨v₂, hv₂', hv_eq⟩ := Sym2.mem_map.mp hv₂
          obtain rfl : v₁ = v₂ := Subtype.val_injective hv_eq.symm
          exact Set.disjoint_left.mp (hM'.2 he₁'' he₂'' (fun h ↦ hne (congrArg f h))) hv₁' hv₂'
    have hle := hN_match.card_le_maxMatchingSize
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map, hcard'] at hle
    exact hle

/-- **Forest adjacency rank theorem (division ring)**: for every finite acyclic graph `F` and
every division ring `D`, the division-ring rank of `F.adjMatrix D` equals `2 * F.maxMatchingSize`.
-/
theorem IsAcyclic.divRingRank_adjMatrix_eq_two_mul_maxMatchingSize
    {V : Type*} {D : Type*} [Fintype V] [DivisionRing D]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    (F.adjMatrix D).divRingRank = 2 * F.maxMatchingSize := by
  classical
  suffices h : ∀ n : ℕ, ∀ (W : Type _) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = n → G.IsAcyclic →
      (G.adjMatrix D).divRingRank = 2 * G.maxMatchingSize from
    h (Fintype.card V) V F rfl hF
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro W _ G _ hcard hG
  by_cases hEmpty : IsEmpty W
  · have hzero : G.adjMatrix D = 0 := Matrix.ext fun i _ ↦ isEmptyElim i
    have hle := G.two_mul_maxMatchingSize_le_card
    have hcard0 : Fintype.card W = 0 := Fintype.card_eq_zero
    rw [hzero, Matrix.divRingRank_zero]
    omega
  · rw [not_isEmpty_iff] at hEmpty
    obtain ⟨x, hx⟩ := hG.exists_degree_le_one
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with hx0 | hx1
    · have hcard_lt : Fintype.card ({x}ᶜ : Set W) < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (fun h : x ∈ ({x}ᶜ : Set W) ↦ h rfl)
      have hrank := divRingRank_adjMatrix_eq_induce_compl_singleton_of_degree_eq_zero (D := D) hx0
      have hmatch := maxMatchingSize_eq_induce_compl_singleton_of_degree_eq_zero hx0
      have hih := ih (Fintype.card ({x}ᶜ : Set W)) hcard_lt _ (G.induce {x}ᶜ) rfl
        (hG.induce {x}ᶜ)
      omega
    · have hpend : G.IsPendant x := hx1
      obtain ⟨y, hxy, -⟩ := hpend.existsUnique_adj
      have hcard_lt : Fintype.card ({x, y}ᶜ : Set W) < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (fun h : x ∈ ({x, y}ᶜ : Set W) ↦ h (Or.inl rfl))
      have hrank :=
        divRingRank_adjMatrix_eq_induce_compl_add_two_of_isPendant (D := D) hpend hxy
      have hmatch := maxMatchingSize_eq_induce_compl_add_one_of_isPendant hpend hxy
      have hih := ih (Fintype.card ({x, y}ᶜ : Set W)) hcard_lt _ (G.induce {x, y}ᶜ) rfl
        (hG.induce {x, y}ᶜ)
      omega

/-- **Forest adjacency rank theorem (field)**: for every finite acyclic graph `F` and every field
`K`, `(F.adjMatrix K).rank = 2 * F.maxMatchingSize`. -/
theorem IsAcyclic.rank_adjMatrix_eq_two_mul_maxMatchingSize
    {V K : Type*} [Fintype V] [Field K]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    (F.adjMatrix K).rank = 2 * F.maxMatchingSize :=
  (F.adjMatrix K).divRingRank_eq_rank_of_field.symm.trans
    (hF.divRingRank_adjMatrix_eq_two_mul_maxMatchingSize)

/-- **Tree adjacency rank theorem (division ring)**: for every finite tree `T` and every division
ring `D`, `(T.adjMatrix D).divRingRank = 2 * T.maxMatchingSize`. -/
theorem IsTree.divRingRank_adjMatrix_eq_two_mul_maxMatchingSize
    {V D : Type*} [Fintype V] [DivisionRing D]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    (T.adjMatrix D).divRingRank = 2 * T.maxMatchingSize :=
  hT.isAcyclic.divRingRank_adjMatrix_eq_two_mul_maxMatchingSize

/-- **Tree adjacency rank theorem (field)**: for every finite tree `T` and every field `K`,
`(T.adjMatrix K).rank = 2 * T.maxMatchingSize`. -/
theorem IsTree.rank_adjMatrix_eq_two_mul_maxMatchingSize
    {V K : Type*} [Fintype V] [Field K]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    (T.adjMatrix K).rank = 2 * T.maxMatchingSize :=
  hT.isAcyclic.rank_adjMatrix_eq_two_mul_maxMatchingSize

/-- A finite simple graph `G` admits a perfect matching if and only if
`2 * G.maxMatchingSize = Fintype.card V`. -/
theorem exists_isPerfectMatching_iff_two_mul_maxMatchingSize_eq_card
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ 2 * G.maxMatchingSize = Fintype.card V := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    refine le_antisymm G.two_mul_maxMatchingSize_le_card ?_
    let Mset : Finset (Sym2 V) := M.edgeSet.toFinset
    have hMset : G.IsMatchingSet (Mset : Set (Sym2 V)) := by
      simpa [Mset] using hM.1.isMatchingSet_edgeSet
    have huniv : edgeMatchingVerts Mset = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun v ↦ ?_
      obtain ⟨w, hw, -⟩ := hM.1 (hM.2 v)
      exact mem_edgeMatchingVerts_iff.mpr
        ⟨s(v, w), Set.mem_toFinset.mpr (M.mem_edgeSet.mpr hw), Sym2.mem_mk_left v w⟩
    have hcard_edges : 2 * Mset.card = Fintype.card V := by
      rw [← hMset.card_edgeMatchingVerts, huniv, Finset.card_univ]
    have hle := hMset.card_le_maxMatchingSize
    omega
  · intro hcard
    obtain ⟨M, hM, hMcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    obtain ⟨S, hS_match, hS_edges⟩ := hM.exists_subgraph_isMatching
    refine ⟨S, hS_match, fun v ↦ ?_⟩
    have huniv : edgeMatchingVerts M = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hM.card_edgeMatchingVerts, hMcard, hcard]
    have hv : v ∈ edgeMatchingVerts M := huniv ▸ Finset.mem_univ v
    obtain ⟨e, heM, hve⟩ := mem_edgeMatchingVerts_iff.mp hv
    exact S.mem_verts_of_mem_edge (hS_edges ▸ Finset.mem_coe.mpr heM) hve

/-- A finite tree `T` admits a perfect matching if and only if
`2 * T.maxMatchingSize = Fintype.card V`. -/
theorem IsTree.exists_isPerfectMatching_iff_two_mul_maxMatchingSize_eq_card
    {V : Type*} [Fintype V] {T : SimpleGraph V} (_hT : T.IsTree) :
    (∃ M : T.Subgraph, M.IsPerfectMatching) ↔ 2 * T.maxMatchingSize = Fintype.card V :=
  SimpleGraph.exists_isPerfectMatching_iff_two_mul_maxMatchingSize_eq_card T

/-- A finite acyclic graph `F` admits a perfect matching if and only if its adjacency matrix over
a division ring `D` has full rank `Fintype.card V`. -/
theorem IsAcyclic.exists_isPerfectMatching_iff_divRingRank_adjMatrix_eq_card
    {V D : Type*} [Fintype V] [DivisionRing D]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    (∃ M : F.Subgraph, M.IsPerfectMatching) ↔ (F.adjMatrix D).divRingRank = Fintype.card V := by
  rw [hF.divRingRank_adjMatrix_eq_two_mul_maxMatchingSize,
    exists_isPerfectMatching_iff_two_mul_maxMatchingSize_eq_card]

/-- A finite acyclic graph `F` admits a perfect matching if and only if its adjacency matrix over
a field `K` has full rank `Fintype.card V`. -/
theorem IsAcyclic.exists_isPerfectMatching_iff_rank_adjMatrix_eq_card
    {V K : Type*} [Fintype V] [Field K]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    (∃ M : F.Subgraph, M.IsPerfectMatching) ↔ (F.adjMatrix K).rank = Fintype.card V := by
  rw [hF.rank_adjMatrix_eq_two_mul_maxMatchingSize,
    exists_isPerfectMatching_iff_two_mul_maxMatchingSize_eq_card]

/-- A finite tree `T` admits a perfect matching if and only if its adjacency matrix over a field
`K` has full rank `Fintype.card V`. -/
theorem IsTree.exists_isPerfectMatching_iff_rank_adjMatrix_eq_card
    {V K : Type*} [Fintype V] [Field K]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    (∃ M : T.Subgraph, M.IsPerfectMatching) ↔ (T.adjMatrix K).rank = Fintype.card V :=
  hT.isAcyclic.exists_isPerfectMatching_iff_rank_adjMatrix_eq_card

/-- A finite tree `T` admits a perfect matching if and only if its adjacency matrix over a division
ring `D` has full division-ring rank `Fintype.card V`. -/
theorem IsTree.exists_isPerfectMatching_iff_divRingRank_adjMatrix_eq_card
    {V D : Type*} [Fintype V] [DivisionRing D]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    (∃ M : T.Subgraph, M.IsPerfectMatching) ↔ (T.adjMatrix D).divRingRank = Fintype.card V :=
  hT.isAcyclic.exists_isPerfectMatching_iff_divRingRank_adjMatrix_eq_card

end ForestRank

/-! ### 2. PM-Tree Longest-Path Degree Lemma -/

section LongestPathDegrees

private lemma IsTree.degree_start_eq_one_of_longest_path
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath)
    (hmax : ∀ a b (q : T.Walk a b), q.IsPath → q.length ≤ p.length)
    (hlen : 1 ≤ p.length) :
    T.degree u = 1 := by
  have hnil : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨p.snd, p.adj_snd hnil, fun w hw ↦ ?_⟩
  by_cases hwmem : w ∈ p.support
  · exact hT.isAcyclic.eq_snd_of_adj_start hp hw hwmem
  · have hq := hp.cons hwmem (h := hw.symm)
    have hle := hmax w v _ hq
    rw [Walk.length_cons] at hle
    omega

private lemma IsTree.degree_getVert_one_eq_two_of_isPerfectMatching_of_longest_path
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {M : T.Subgraph} (hM : M.IsPerfectMatching)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath)
    (hmax : ∀ a b (q : T.Walk a b), q.IsPath → q.length ≤ p.length)
    (hlen : 2 ≤ p.length) :
    T.degree (p.getVert 1) = 2 := by
  classical
  let v₀ := p.getVert 0
  let v₁ := p.getVert 1
  let v₂ := p.getVert 2
  have hv₀₁ : T.Adj v₀ v₁ := p.adj_getVert_succ (by omega : 0 < p.length)
  have hv₁₂ : T.Adj v₁ v₂ := p.adj_getVert_succ (by omega : 1 < p.length)
  have hv₀₂ : v₀ ≠ v₂ := fun h ↦ by
    have := hp.getVert_injOn (by simp) (by simpa using hlen) h
    omega
  have hv₀_deg : T.degree v₀ = 1 := by
    change T.degree (p.getVert 0) = 1
    rw [Walk.getVert_zero]
    exact hT.degree_start_eq_one_of_longest_path hp hmax (by omega)
  have hnf : T.neighborFinset v₁ = {v₀, v₂} := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hv₁w ↦ ?_, ?_⟩
    · by_contra hne
      push Not at hne
      rcases hne with ⟨hwv₀, hwv₂⟩
      have hw_not_mem : w ∉ p.support := by
        intro hw_mem
        obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw_mem
        have hj0 : j ≠ 0 := by rintro rfl; exact hwv₀ hj_eq.symm
        have hj1 : j ≠ 1 := by rintro rfl; exact hv₁w.ne hj_eq
        have hj2 : j ≠ 2 := by rintro rfl; exact hwv₂ hj_eq.symm
        have hj_gt : 1 + 1 < j := by omega
        exact hT.isAcyclic.not_adj_getVert_of_add_one_lt hp hj_gt hj_le (hj_eq ▸ hv₁w)
      have hw_deg : T.degree w = 1 := by
        rw [degree_eq_one_iff_existsUnique_adj]
        refine ⟨v₁, hv₁w.symm, fun z hwz ↦ ?_⟩
        by_contra hzv₁
        by_cases hz_mem : z ∈ p.support
        · obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz_mem
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · have hz_eq : z = v₀ := hj_eq.symm
            rw [hz_eq] at hwz
            have huniq : ∀ {a}, T.Adj v₀ a → a = v₁ := fun ha ↦
              (degree_eq_one_iff_existsUnique_adj.mp hv₀_deg).unique ha hv₀₁
            exact hv₁w.ne' (huniq hwz.symm)
          · have hj_ne1 : j ≠ 1 := by rintro rfl; exact hzv₁ hj_eq.symm
            have hzw_ne : z ≠ w := hwz.ne'
            let q₂ : T.Walk v₁ z := Walk.cons hv₁w (Walk.cons hwz Walk.nil)
            have hq₂_path : q₂.IsPath := by
              simp only [q₂, Walk.cons_isPath_iff, Walk.support_cons, Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false, not_or]
              refine ⟨⟨Walk.IsPath.nil, hzw_ne.symm⟩, hv₁w.ne, ?_⟩
              rintro rfl
              exact hzv₁ rfl
            let r : T.Walk v₁ z :=
              ((p.drop 1).take (j - 1)).copy rfl
                (by rw [Walk.drop_getVert, show 1 + (j - 1) = j by omega, hj_eq])
            have hr_path : r.IsPath := by
              rw [Walk.isPath_copy]
              exact (hp.drop 1).take (j - 1)
            have hr_eq : r = q₂ :=
              Subtype.mk.inj
                (hT.isAcyclic.subsingleton_path v₁ z |>.elim ⟨r, hr_path⟩ ⟨q₂, hq₂_path⟩)
            have hw_in_q₂ : w ∈ q₂.support := by simp [q₂]
            rw [← hr_eq, Walk.support_copy] at hw_in_q₂
            have hw_in_p : w ∈ p.support :=
              (p.isSubwalk_drop 1).support_subset
                (((p.drop 1).isSubwalk_take (j - 1)).support_subset hw_in_q₂)
            exact hw_not_mem hw_in_p
        · have hzw : z ≠ w := hwz.ne'
          let q : T.Walk z v := Walk.cons hwz.symm (Walk.cons hv₁w.symm (p.drop 1))
          have hw_drop : w ∉ (p.drop 1).support := fun h ↦
            hw_not_mem ((p.isSubwalk_drop 1).support_subset h)
          have hz_drop : z ∉ (p.drop 1).support := fun h ↦
            hz_mem ((p.isSubwalk_drop 1).support_subset h)
          have hq_path : q.IsPath := by
            rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
            refine ⟨⟨hp.drop 1, hw_drop⟩, ?_⟩
            simp only [Walk.support_cons, List.mem_cons, not_or]
            exact ⟨hzw, hz_drop⟩
          have hle := hmax z v q hq_path
          have hq_len : q.length = p.length + 1 := by
            simp only [q, Walk.length_cons, Walk.drop_length]
            omega
          omega
      obtain ⟨u₀, hu₀, -⟩ := hM.1 (hM.2 v₀)
      obtain ⟨u₁, hu₁, -⟩ := hM.1 (hM.2 w)
      have hv₀_match : M.Adj v₀ v₁ := by
        have huniq : ∀ {a}, T.Adj v₀ a → a = v₁ := fun ha ↦
          (degree_eq_one_iff_existsUnique_adj.mp hv₀_deg).unique ha hv₀₁
        rwa [← huniq (M.adj_sub hu₀)]
      have hw_match : M.Adj w v₁ := by
        have huniq : ∀ {a}, T.Adj w a → a = v₁ := fun ha ↦
          (degree_eq_one_iff_existsUnique_adj.mp hw_deg).unique ha hv₁w.symm
        rwa [← huniq (M.adj_sub hu₁)]
      exact hwv₀ (hM.1.eq_of_adj_right hw_match hv₀_match)
    · rintro (rfl | rfl)
      · exact hv₀₁.symm
      · exact hv₁₂
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_pair hv₀₂]

/-- **PM-tree longest-path degree lemma**: on a finite tree `T` with a perfect matching `M`,
every longest simple path `p` of length at least `2` has endpoint degrees `1` (`p.getVert 0`,
`p.getVert p.length`) and penultimate vertex degrees `2` (`p.getVert 1`,
`p.getVert (p.length - 1)`). -/
theorem IsTree.degree_longest_path_of_isPerfectMatching
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {M : T.Subgraph} (hM : M.IsPerfectMatching)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath)
    (hmax : ∀ a b (q : T.Walk a b), q.IsPath → q.length ≤ p.length)
    (hlen : 2 ≤ p.length) :
    T.degree (p.getVert 0) = 1 ∧ T.degree (p.getVert p.length) = 1 ∧
      T.degree (p.getVert 1) = 2 ∧ T.degree (p.getVert (p.length - 1)) = 2 := by
  have hmax_rev : ∀ a b (q : T.Walk a b), q.IsPath → q.length ≤ p.reverse.length := by
    intro a b q hq
    rw [Walk.length_reverse]
    exact hmax a b q hq
  have hlen_rev : 2 ≤ p.reverse.length := by simpa using hlen
  have h0 : T.degree (p.getVert 0) = 1 := by
    rw [Walk.getVert_zero]
    exact hT.degree_start_eq_one_of_longest_path hp hmax (by omega)
  have hL : T.degree (p.getVert p.length) = 1 := by
    rw [Walk.getVert_length]
    exact hT.degree_start_eq_one_of_longest_path hp.reverse hmax_rev (by omega)
  have h1 := hT.degree_getVert_one_eq_two_of_isPerfectMatching_of_longest_path hM hp hmax hlen
  have hLm1 : T.degree (p.getVert (p.length - 1)) = 2 := by
    have hrev := hT.degree_getVert_one_eq_two_of_isPerfectMatching_of_longest_path
      hM hp.reverse hmax_rev hlen_rev
    rw [Walk.getVert_reverse] at hrev
    exact hrev
  exact ⟨h0, hL, h1, hLm1⟩

end LongestPathDegrees

/-! ### 3. Dual Pendant Existence & Alternating-Path Exchange in PM-Trees -/

section DualPendantExchange

/-- Along a non-nil alternating path `p` starting with an edge of `M`, the `i`-th edge lies in `M`
if and only if `Even i`. -/
theorem Walk.IsPath.alternating_getVert_adj_iff_even
    {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (halt : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe)
    (hfirst : M.Adj u p.snd) {i : ℕ} (hi : i < p.length) :
    M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ Even i := by
  induction i with
  | zero =>
    simpa using hfirst
  | succ k ih =>
    have hk : k < p.length := Nat.lt_of_succ_lt hi
    have hih := ih hk
    have hne : p.getVert k ≠ p.getVert (k + 2) := by
      intro heq
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq
      omega
    have hadj₁ : p.toSubgraph.spanningCoe.Adj (p.getVert (k + 1)) (p.getVert k) :=
      (p.toSubgraph_adj_getVert hk).symm
    have hadj₂ : p.toSubgraph.spanningCoe.Adj (p.getVert (k + 1)) (p.getVert (k + 2)) :=
      p.toSubgraph_adj_getVert hi
    have halt_step := halt hne hadj₁ hadj₂
    simp only [Subgraph.spanningCoe_adj] at halt_step
    rw [M.adj_comm (p.getVert (k + 1)) (p.getVert k)] at halt_step
    have hadd : k + 1 + 1 = k + 2 := by omega
    rw [hadd, Nat.even_add_one]
    constructor
    · intro h hev
      exact (halt_step.mp (hih.mpr hev)) h
    · intro hne_ev
      by_contra hnot
      exact hne_ev (hih.mp (halt_step.mpr hnot))

/-- Characterization of `p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe` along consecutive
vertices of a simple path `p`. -/
theorem Walk.IsPath.isAlternating_toSubgraph_iff
    {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe ↔
      ∀ i, i + 1 < p.length →
        (M.Adj (p.getVert i) (p.getVert (i + 1)) ↔
          ¬M.Adj (p.getVert (i + 1)) (p.getVert (i + 2))) := by
  constructor
  · intro halt i hi
    have hne : p.getVert i ≠ p.getVert (i + 2) := by
      intro heq
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq
      omega
    have hadj₁ : p.toSubgraph.spanningCoe.Adj (p.getVert (i + 1)) (p.getVert i) :=
      (p.toSubgraph_adj_getVert (by omega)).symm
    have hadj₂ : p.toSubgraph.spanningCoe.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) :=
      p.toSubgraph_adj_getVert hi
    have hstep := halt hne hadj₁ hadj₂
    simp only [Subgraph.spanningCoe_adj] at hstep
    rwa [M.adj_comm] at hstep
  · intro hstep a w w' hww' haw haw'
    simp only [Subgraph.spanningCoe_adj] at haw haw' ⊢
    have ha_mem : a ∈ p.support := Walk.mem_support_of_adj_toSubgraph haw
    obtain ⟨k, rfl, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha_mem
    have hnp : ¬p.Nil := Walk.not_nil_of_adj_toSubgraph haw
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [Walk.getVert_zero] at haw haw'
      have hw1 := hp.neighborSet_toSubgraph_startpoint hnp
      have hw_mem : w ∈ p.toSubgraph.neighborSet u := haw
      have hw'_mem : w' ∈ p.toSubgraph.neighborSet u := haw'
      rw [hw1, Set.mem_singleton_iff] at hw_mem hw'_mem
      exact hww' (hw_mem.trans hw'_mem.symm)
    have hk_lt : k < p.length := by
      by_contra hge
      have hkeq : k = p.length := by omega
      subst hkeq
      rw [Walk.getVert_length] at haw haw'
      have hw1 := hp.neighborSet_toSubgraph_endpoint hnp
      have hw_mem : w ∈ p.toSubgraph.neighborSet v := haw
      have hw'_mem : w' ∈ p.toSubgraph.neighborSet v := haw'
      rw [hw1, Set.mem_singleton_iff] at hw_mem hw'_mem
      exact hww' (hw_mem.trans hw'_mem.symm)
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hnb := hp.neighborSet_toSubgraph_internal (by omega) hk_lt
    have hw_mem : w ∈ p.toSubgraph.neighborSet (p.getVert (i + 1)) := haw
    have hw'_mem : w' ∈ p.toSubgraph.neighborSet (p.getVert (i + 1)) := haw'
    rw [hnb, Set.mem_insert_iff, Set.mem_singleton_iff, Nat.add_sub_cancel] at hw_mem hw'_mem
    have hst := hstep i hk_lt
    rcases hw_mem with rfl | rfl <;> rcases hw'_mem with rfl | rfl
    · exact (hww' rfl).elim
    · rwa [M.adj_comm (p.getVert (i + 1)) (p.getVert i)]
    · rw [M.adj_comm (p.getVert (i + 1)) (p.getVert i), hst, not_not]
    · exact (hww' rfl).elim

private lemma IsTree.exists_dual_pendant_path_aux
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {M : T.Subgraph} (hM : M.IsPerfectMatching) (x : V) :
    ∀ n : ℕ, ∀ (y : V) (q : T.Walk x y),
      Fintype.card V - q.length = n →
      q.IsPath →
      ¬q.Nil →
      q.toSubgraph.spanningCoe.IsAlternating M.spanningCoe →
      M.Adj x q.snd →
      M.Adj q.penultimate y →
      ∃ xStar : V, T.degree xStar = 1 ∧ xStar ≠ x ∧
        let p := hT.uniquePath x xStar
        p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe ∧
        M.Adj x p.snd ∧ M.Adj p.penultimate xStar ∧ Odd p.length := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro y q hcard hq hq_ne hq_alt hq_first hq_last
  have hyx : y ≠ x := Ne.symm (hq.nil_iff_eq.not.mp hq_ne)
  by_cases hy_deg : T.degree y = 1
  · refine ⟨y, hy_deg, hyx, ?_⟩
    have hp_eq : hT.uniquePath x y = q := (hT.uniquePath_eq_of_isPath hq).symm
    have hodd : Odd q.length := by
      have hlen_pos : 0 < q.length := Walk.not_nil_iff_lt_length.mp hq_ne
      have hlast' : M.Adj (q.getVert (q.length - 1)) (q.getVert ((q.length - 1) + 1)) := by
        have heq : q.length - 1 + 1 = q.length := by omega
        rw [heq, Walk.getVert_length]
        exact hq_last
      obtain ⟨k, hk⟩ := (hq.alternating_getVert_adj_iff_even hq_alt hq_first
        (by omega : q.length - 1 < q.length)).mp hlast'
      exact ⟨k, by omega⟩
    rw [hp_eq]
    exact ⟨hq_alt, hq_first, hq_last, hodd⟩
  · classical
    have h2V : 2 ≤ Fintype.card V := by
      have hne : Nontrivial V := ⟨⟨x, y, hyx.symm⟩⟩
      exact Fintype.one_lt_card
    have hy_ge2 : 2 ≤ T.degree y := by
      have h1 : 1 ≤ T.degree y := by
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h2V
        exact Nat.succ_le_of_lt
          (lt_of_lt_of_le hT.connected.preconnected.minDegree_pos_of_nontrivial
            (T.minDegree_le_degree y))
      omega
    have hy_card : 1 < (T.neighborFinset y).card := by
      rw [card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hw_mem, hw_ne⟩ := Finset.exists_mem_ne hy_card q.penultimate
    have hyw : T.Adj y w := (mem_neighborFinset T y w).mp hw_mem
    have hw_not_mem : w ∉ q.support := fun hw_mem_q ↦
      hw_ne (hT.isAcyclic.eq_penultimate_of_adj_end hq hyw hw_mem_q)
    have hnyw_M : ¬M.Adj y w := fun hMyw ↦
      hw_ne (hM.1.eq_of_adj_left hMyw hq_last.symm)
    obtain ⟨y', hy'_M, -⟩ := hM.1 (hM.2 w)
    have hwy' : T.Adj w y' := M.adj_sub hy'_M
    have hy'y : y' ≠ y := fun h ↦ hnyw_M (h ▸ hy'_M.symm)
    have hy'_not_mem : y' ∉ q.support := by
      intro hy'_mem_q
      let r : T.Walk y' y := q.dropUntil y' hy'_mem_q
      have hr_path : r.IsPath := hq.dropUntil hy'_mem_q
      have hw_not_r : w ∉ r.support := fun hw_r ↦
        hw_not_mem (q.support_dropUntil_subset_support hy'_mem_q hw_r)
      let r₂ : T.Walk y' y := Walk.cons hwy'.symm (Walk.cons hyw.symm Walk.nil)
      have hr₂_path : r₂.IsPath := by
        simp only [r₂, Walk.cons_isPath_iff, Walk.support_cons, Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨Walk.IsPath.nil, hyw.ne'⟩, hwy'.ne', hy'y⟩
      have heq := Subtype.mk.inj
        (hT.isAcyclic.subsingleton_path y' y |>.elim ⟨r, hr_path⟩ ⟨r₂, hr₂_path⟩)
      have hw_in_r₂ : w ∈ r₂.support := by simp [r₂]
      rw [← heq] at hw_in_r₂
      exact hw_not_r hw_in_r₂
    let q' : T.Walk x y' := (q.concat hyw).concat hwy'
    have hq'_path : q'.IsPath := by
      refine (hq.concat hw_not_mem hyw).concat ?_ hwy'
      rw [Walk.support_concat]
      simp [hy'_not_mem, hwy'.ne']
    have hq'_ne : ¬q'.Nil := by
      intro hnil
      have h0 := hnil.length_eq_zero
      simp only [q', Walk.length_concat] at h0
      omega
    have hq'_len : q'.length = q.length + 2 := by simp [q']
    have hq'_lt : Fintype.card V - q'.length < n := by
      have hq_lt : q.length < Fintype.card V := hq.length_lt
      have hq'_lt' : q'.length < Fintype.card V := hq'_path.length_lt
      omega
    have hq'_first : M.Adj x q'.snd := by
      have hsnd_concat : ∀ {a b c : V} (r : T.Walk a b) (hr : ¬r.Nil) (hadj : T.Adj b c),
          (r.concat hadj).snd = r.snd := by
        intro a b c r hr hadj
        cases r with
        | nil => exact (hr Walk.Nil.nil).elim
        | cons _ q₁ =>
          cases q₁ <;> rfl
      have h1 : ¬(q.concat hyw).Nil := by
        intro hnil
        have h0 := hnil.length_eq_zero
        simp only [Walk.length_concat] at h0
        omega
      rw [hsnd_concat (q.concat hyw) h1 hwy', hsnd_concat q hq_ne hyw]
      exact hq_first
    have hq'_last : M.Adj q'.penultimate y' := by simpa [q'] using hy'_M
    have hq'_alt : q'.toSubgraph.spanningCoe.IsAlternating M.spanningCoe := by
      rw [hq'_path.isAlternating_toSubgraph_iff]
      intro i hi
      have hi' : i + 1 < q.length + 2 := by simpa [hq'_len] using hi
      have hget : ∀ k ≤ q.length, q'.getVert k = q.getVert k := by
        intro k hk
        calc
          q'.getVert k = (q.concat hyw).getVert k := by
            dsimp [q']
            rw [Walk.concat_eq_append, Walk.getVert_append',
              ite_eq_left_iff.mpr fun h ↦ (h (by simp; omega)).elim]
          _ = q.getVert k := by
            rw [Walk.concat_eq_append, Walk.getVert_append',
              ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
      by_cases hk : i + 1 < q.length
      · rw [hget i (by omega), hget (i + 1) (by omega), hget (i + 2) (by omega)]
        exact (hq.isAlternating_toSubgraph_iff.mp hq_alt) i hk
      · have hq_len_pos : 0 < q.length := Walk.not_nil_iff_lt_length.mp hq_ne
        rcases (by omega : i + 1 = q.length ∨ i = q.length) with hlast_i | hnew_i
        · have h0 : q'.getVert i = q.penultimate := by
            rw [hget i (by omega)]
            have hieq : i = q.length - 1 := by omega
            rw [hieq]
          have h1 : q'.getVert (i + 1) = y := by
            rw [hget (i + 1) (by omega), hlast_i, Walk.getVert_length]
          have h2 : q'.getVert (i + 2) = w := by
            have heq : i + 2 = (q.concat hyw).length := by simp; omega
            calc
              q'.getVert (i + 2) = (q.concat hyw).getVert (i + 2) := by
                dsimp [q']
                rw [Walk.concat_eq_append, Walk.getVert_append',
                  ite_eq_left_iff.mpr fun h ↦ (h heq.le).elim]
              _ = w := by rw [heq, Walk.getVert_length]
          rw [h0, h1, h2]
          simp [hq_last, hnyw_M]
        · have h0 : q'.getVert i = y := by
            rw [hget i (by omega), hnew_i, Walk.getVert_length]
          have h1 : q'.getVert (i + 1) = w := by
            have heq : i + 1 = (q.concat hyw).length := by simp [hnew_i]
            calc
              q'.getVert (i + 1) = (q.concat hyw).getVert (i + 1) := by
                dsimp [q']
                rw [Walk.concat_eq_append, Walk.getVert_append',
                  ite_eq_left_iff.mpr fun h ↦ (h heq.le).elim]
              _ = w := by rw [heq, Walk.getVert_length]
          have h2 : q'.getVert (i + 2) = y' := by
            have heq : i + 2 = q'.length := by simp [hq'_len, hnew_i]
            rw [heq, Walk.getVert_length]
          rw [h0, h1, h2]
          simp [hnyw_M, hy'_M]
    exact ih (Fintype.card V - q'.length) hq'_lt y' q' rfl hq'_path hq'_ne hq'_alt hq'_first
      hq'_last

/-- Exchanging a perfect matching `M` along a path `p : G.Walk x xStar` that is `M`-alternating
with both endpoint edges in `M` yields a perfect matching on `G.induce ({x, xStar} : Set V)ᶜ`. -/
theorem exists_isPerfectMatching_induce_compl_pair_of_alternating_path
    {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {x xStar : V} {p : G.Walk x xStar} (hp : p.IsPath) (hne : x ≠ xStar)
    (halt : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe)
    (hfirst : M.Adj x p.snd) (hlast : M.Adj p.penultimate xStar) :
    ∃ M' : (G.induce ({x, xStar} : Set V)ᶜ).Subgraph, M'.IsPerfectMatching := by
  classical
  have hnp : ¬p.Nil := Walk.not_nil_of_ne hne
  have hlen_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hnp
  have hadj_even : ∀ {i : ℕ}, i < p.length →
      (M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ Even i) :=
    fun hi ↦ hp.alternating_getVert_adj_iff_even halt hfirst hi
  have hodd_len : Odd p.length := by
    have hpen : M.Adj (p.getVert (p.length - 1)) (p.getVert ((p.length - 1) + 1)) := by
      have heq : p.length - 1 + 1 = p.length := by omega
      rw [heq, Walk.getVert_length]
      exact hlast
    obtain ⟨k, hk⟩ := (hadj_even (by omega : p.length - 1 < p.length)).mp hpen
    exact ⟨k, by omega⟩
  let S : Set V := ({x, xStar} : Set V)ᶜ
  let M' : (G.induce S).Subgraph :=
    { verts := Set.univ
      Adj := fun a b ↦ (M.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj a.val b.val
      adj_sub := by
        intro a b hab
        rcases hab with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact M.adj_sub ha
        · exact p.toSubgraph.adj_sub ha
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ hab ↦ hab.symm⟩ }
  refine ⟨M', Subgraph.isPerfectMatching_iff.mpr fun a ↦ ?_⟩
  have hax : a.val ≠ x := fun h ↦ a.property (Or.inl h)
  have haxStar : a.val ≠ xStar := fun h ↦ a.property (Or.inr h)
  have hM'_adj_iff : ∀ b : S,
      M'.Adj a b ↔
        (M.Adj a.val b.val ∧ ¬p.toSubgraph.Adj a.val b.val) ∨
          (p.toSubgraph.Adj a.val b.val ∧ ¬M.Adj a.val b.val) := by
    intro b
    simp [M', symmDiff_def]
  by_cases ha_mem : a.val ∈ p.support
  · obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha_mem
    have hi0 : i ≠ 0 := by rintro rfl; rw [Walk.getVert_zero] at hi_eq; exact hax hi_eq.symm
    have hiL : i ≠ p.length := by
      rintro rfl; rw [Walk.getVert_length] at hi_eq; exact haxStar hi_eq.symm
    have hi_lt : i < p.length := by omega
    have hnb : p.toSubgraph.neighborSet a.val = {p.getVert (i - 1), p.getVert (i + 1)} := by
      rw [← hi_eq]
      exact hp.neighborSet_toSubgraph_internal hi0 hi_lt
    have hadj_prev : p.toSubgraph.Adj a.val (p.getVert (i - 1)) := by
      rw [← hi_eq]
      have heq : i - 1 + 1 = i := by omega
      exact ((heq ▸ p.toSubgraph_adj_getVert (by omega : i - 1 < p.length))).symm
    have hadj_next : p.toSubgraph.Adj a.val (p.getVert (i + 1)) := by
      rw [← hi_eq]
      exact p.toSubgraph_adj_getVert hi_lt
    rcases Nat.even_or_odd i with hi_even | hi_odd
    · have him1_ge : 1 ≤ i - 1 := by obtain ⟨k, hk⟩ := hi_even; omega
      have hprev_S : p.getVert (i - 1) ∈ S := by
        rintro (h1 | h2)
        · have := hp.getVert_injOn (by simp; omega) (by simp) (h1.trans (Walk.getVert_zero p).symm)
          omega
        · have := hp.getVert_injOn (by simp; omega) (by simp)
            (h2.trans (Walk.getVert_length p).symm)
          omega
      have hM_next : M.Adj a.val (p.getVert (i + 1)) := by
        rw [← hi_eq]; exact (hadj_even hi_lt).mpr hi_even
      have hM_not_prev : ¬M.Adj a.val (p.getVert (i - 1)) := by
        rw [← hi_eq, M.adj_comm]
        have heq : i - 1 + 1 = i := by omega
        have hev : ¬Even (i - 1) := by obtain ⟨k, hk⟩ := hi_even; intro ⟨m, hm⟩; omega
        simpa [heq] using (hadj_even (by omega : i - 1 < p.length)).not.mpr hev
      refine ⟨⟨p.getVert (i - 1), hprev_S⟩, (hM'_adj_iff _).mpr (Or.inr ⟨hadj_prev, hM_not_prev⟩),
        fun b hb ↦ ?_⟩
      rcases (hM'_adj_iff b).mp hb with ⟨hMb, hnpb⟩ | ⟨hpb, hnMb⟩
      · exact (hnpb (hM.1.eq_of_adj_left hMb hM_next ▸ hadj_next)).elim
      · have hb_mem : b.val ∈ p.toSubgraph.neighborSet a.val := hpb
        rw [hnb, Set.mem_insert_iff, Set.mem_singleton_iff] at hb_mem
        rcases hb_mem with hb_prev | hb_next
        · exact Subtype.ext hb_prev
        · exact (hnMb (hb_next ▸ hM_next)).elim
    · have hi1_lt : i + 1 < p.length := by
        obtain ⟨k, hk⟩ := hi_odd
        obtain ⟨m, hm⟩ := hodd_len
        omega
      have hnext_S : p.getVert (i + 1) ∈ S := by
        rintro (h1 | h2)
        · have := hp.getVert_injOn (by simp; omega) (by simp) (h1.trans (Walk.getVert_zero p).symm)
          omega
        · have := hp.getVert_injOn (by simp; omega) (by simp)
            (h2.trans (Walk.getVert_length p).symm)
          omega
      have hM_prev : M.Adj a.val (p.getVert (i - 1)) := by
        rw [← hi_eq, M.adj_comm]
        have heq : i - 1 + 1 = i := by omega
        have hev : Even (i - 1) := by obtain ⟨k, hk⟩ := hi_odd; exact ⟨k, by omega⟩
        simpa [heq] using (hadj_even (by omega : i - 1 < p.length)).mpr hev
      have hM_not_next : ¬M.Adj a.val (p.getVert (i + 1)) := by
        rw [← hi_eq]
        exact (hadj_even hi_lt).not.mpr (Nat.not_even_iff_odd.mpr hi_odd)
      refine ⟨⟨p.getVert (i + 1), hnext_S⟩, (hM'_adj_iff _).mpr (Or.inr ⟨hadj_next, hM_not_next⟩),
        fun b hb ↦ ?_⟩
      rcases (hM'_adj_iff b).mp hb with ⟨hMb, hnpb⟩ | ⟨hpb, hnMb⟩
      · exact (hnpb (hM.1.eq_of_adj_left hMb hM_prev ▸ hadj_prev)).elim
      · have hb_mem : b.val ∈ p.toSubgraph.neighborSet a.val := hpb
        rw [hnb, Set.mem_insert_iff, Set.mem_singleton_iff] at hb_mem
        rcases hb_mem with hb_prev | hb_next
        · exact (hnMb (hb_prev ▸ hM_prev)).elim
        · exact Subtype.ext hb_next
  · obtain ⟨b₀, hb₀, hb₀_uniq⟩ := hM.1 (hM.2 a.val)
    have hb₀_not_mem : b₀ ∉ p.support := by
      intro hb₀_mem
      obtain ⟨j, hj_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hb₀_mem
      rcases Nat.even_or_odd j with hj_even | hj_odd
      · have hj_lt : j < p.length := by
          obtain ⟨k, hk⟩ := hj_even
          obtain ⟨m, hm⟩ := hodd_len
          omega
        have hM_next : M.Adj b₀ (p.getVert (j + 1)) := by
          rw [← hj_eq]; exact (hadj_even hj_lt).mpr hj_even
        have ha_eq : a.val = p.getVert (j + 1) := hM.1.eq_of_adj_left hb₀.symm hM_next
        exact ha_mem (ha_eq ▸ p.getVert_mem_support (j + 1))
      · have hj_pos : 0 < j := by obtain ⟨k, hk⟩ := hj_odd; omega
        have hM_prev : M.Adj (p.getVert (j - 1)) b₀ := by
          rw [← hj_eq]
          have heq : j - 1 + 1 = j := by omega
          have hev : Even (j - 1) := by obtain ⟨k, hk⟩ := hj_odd; exact ⟨k, by omega⟩
          simpa [heq] using (hadj_even (by omega : j - 1 < p.length)).mpr hev
        have ha_eq : a.val = p.getVert (j - 1) := hM.1.eq_of_adj_left hb₀.symm hM_prev.symm
        exact ha_mem (ha_eq ▸ p.getVert_mem_support (j - 1))
    have hb₀_S : b₀ ∈ S := by
      rintro (rfl | rfl)
      · exact hb₀_not_mem p.start_mem_support
      · exact hb₀_not_mem p.end_mem_support
    have hnp_a : ∀ c : V, ¬p.toSubgraph.Adj a.val c := fun c hac ↦
      ha_mem (Walk.mem_support_of_adj_toSubgraph hac)
    refine ⟨⟨b₀, hb₀_S⟩, (hM'_adj_iff _).mpr (Or.inl ⟨hb₀, hnp_a b₀⟩), fun c hc ↦ ?_⟩
    rcases (hM'_adj_iff c).mp hc with ⟨hMc, _⟩ | ⟨hpc, _⟩
    · exact Subtype.ext (hb₀_uniq c.val hMc)
    · exact (hnp_a c.val hpc).elim

/-- **Dual pendant existence and alternating-path exchange in PM-trees**: given a finite tree `T`
with perfect matching `M` and a pendant vertex `x` (`T.degree x = 1`), there exists a distinct
pendant vertex `xStar` (`T.degree xStar = 1`, `xStar ≠ x`) such that the unique path
`p := hT.uniquePath x xStar` is `M`-alternating, starts and ends with edges of `M`, has odd length
(with endpoints `x` and `xStar` in `p.support`), and exchanging `M` with `p` yields a perfect
matching on `T.induce ({x, xStar} : Set V)ᶜ`. -/
theorem IsTree.exists_dual_pendant_of_isPerfectMatching
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {M : T.Subgraph} (hM : M.IsPerfectMatching)
    {x : V} (hx : T.degree x = 1) :
    ∃ xStar : V, T.degree xStar = 1 ∧ xStar ≠ x ∧
      let p := hT.uniquePath x xStar
      p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe ∧
      M.Adj x p.snd ∧ M.Adj p.penultimate xStar ∧ Odd p.length ∧
      p.support.head (Walk.support_ne_nil p) = x ∧
      p.support.getLast (Walk.support_ne_nil p) = xStar ∧
      (∃ M' : (T.induce ({x, xStar} : Set V)ᶜ).Subgraph, M'.IsPerfectMatching) := by
  have hx_pend : T.IsPendant x := hx
  obtain ⟨y, hxy, hy_uniq⟩ := hx_pend.existsUnique_adj
  obtain ⟨y_M, hxy_M, -⟩ := hM.1 (hM.2 x)
  have hy_eq : y_M = y := hy_uniq y_M (M.adj_sub hxy_M)
  subst hy_eq
  let q₀ : T.Walk x y_M := Walk.cons hxy Walk.nil
  have hq₀_path : q₀.IsPath := hxy.isPath_toWalk
  have hq₀_ne : ¬q₀.Nil := Walk.not_nil_cons
  have hq₀_alt : q₀.toSubgraph.spanningCoe.IsAlternating M.spanningCoe := by
    rw [hq₀_path.isAlternating_toSubgraph_iff]
    intro i hi
    simp only [q₀, Walk.length_cons, Walk.length_nil] at hi
    omega
  have hq₀_first : M.Adj x q₀.snd := hxy_M
  have hq₀_last : M.Adj q₀.penultimate y_M := by simpa [q₀] using hxy_M
  obtain ⟨xStar, hxStar, hne, halt, hfirst, hlast, hodd⟩ :=
    hT.exists_dual_pendant_path_aux hM x (Fintype.card V - q₀.length) y_M q₀ rfl
      hq₀_path hq₀_ne hq₀_alt hq₀_first hq₀_last
  let p := hT.uniquePath x xStar
  have hp_path : p.IsPath := hT.uniquePath_isPath x xStar
  have hM' := exists_isPerfectMatching_induce_compl_pair_of_alternating_path
    hM hp_path hne.symm halt hfirst hlast
  exact ⟨xStar, hxStar, hne, halt, hfirst, hlast, hodd,
    Walk.head_support p, Walk.getLast_support p, hM'⟩

/-- Attaching a new vertex `u ∉ S` adjacent in `G` exclusively to a single vertex `x₀ ∈ S` of an
induced tree `G.induce S` yields an induced tree `G.induce (insert u S)`. -/
theorem IsTree.induce_insert_of_unique_adj
    {W : Type*} {G : SimpleGraph W} {S : Set W}
    (hS : (G.induce S).IsTree) {x₀ u : W} (hx₀ : x₀ ∈ S) (_hu : u ∉ S)
    (hadj : ∀ w ∈ S, G.Adj u w ↔ w = x₀) :
    (G.induce (insert u S)).IsTree := by
  classical
  have hux₀ : G.Adj u x₀ := (hadj x₀ hx₀).mpr rfl
  let f : G.induce S →g G.induce (insert u S) := G.induceHomOfLE (Set.subset_insert u S)
  let x₀' : (insert u S : Set W) := ⟨x₀, Set.mem_insert_of_mem u hx₀⟩
  let u' : (insert u S : Set W) := ⟨u, Set.mem_insert u S⟩
  have hu'x₀' : (G.induce (insert u S)).Adj u' x₀' := hux₀
  refine ⟨⟨fun a b ↦ ?_⟩, fun v c hc ↦ ?_⟩
  · have hreach_x₀ : ∀ z : (insert u S : Set W), (G.induce (insert u S)).Reachable z x₀' := by
      rintro ⟨z, rfl | hzS⟩
      · exact hu'x₀'.reachable
      · exact (hS.connected ⟨z, hzS⟩ ⟨x₀, hx₀⟩).map f
    exact (hreach_x₀ a).trans (hreach_x₀ b).symm
  · have hu'_not : u' ∉ c.support := by
      intro hu'_mem
      let c' := c.rotate u' hu'_mem
      have hc' : c'.IsCycle := hc.rotate hu'_mem
      have hne_sp : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
      have hadj1 : (G.induce (insert u S)).Adj u' c'.snd := c'.adj_snd hc'.not_nil
      have hadj2 : (G.induce (insert u S)).Adj u' c'.penultimate :=
        (c'.adj_penultimate hc'.not_nil).symm
      have hEq : ∀ z : (insert u S : Set W), (G.induce (insert u S)).Adj u' z → z = x₀' := by
        rintro ⟨z, rfl | hzS⟩ hz_adj
        · exact (hz_adj.ne rfl).elim
        · exact Subtype.ext ((hadj z hzS).mp hz_adj)
      exact hne_sp ((hEq c'.snd hadj1).trans (hEq c'.penultimate hadj2).symm)
    have hc_in_S : ∀ z ∈ c.support, z.val ∈ S := by
      intro z hz
      rcases z.property with hzu | hzS
      · exact (hu'_not (by rwa [show u' = z from Subtype.ext hzu.symm])).elim
      · exact hzS
    let e : ((G.induce (insert u S)).induce {z : (insert u S : Set W) | z.val ∈ S}) →g
        G.induce S :=
      { toFun := fun z ↦ ⟨z.val.val, z.property⟩
        map_rel' := fun hadj ↦ hadj }
    have he_inj : Function.Injective e :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : S ↦ z.val) h))
    let S' : Set (insert u S : Set W) := {z : (insert u S : Set W) | z.val ∈ S}
    let c₀ := (c.induce S' hc_in_S).map e
    have hcind : (c.induce S' hc_in_S).IsCycle := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hmap : ((c.induce S' hc_in_S).map (Embedding.induce S').toHom).IsTrail := by
          rw [Walk.map_induce]; exact hc.isTrail
        exact hmap.of_map
      · intro hnil
        have hlen_map : ((c.induce S' hc_in_S).map (Embedding.induce S').toHom).length = 0 := by
          simp [hnil]
        rw [Walk.map_induce] at hlen_map
        exact hc.not_nil (Walk.length_eq_zero_iff.mp hlen_map)
      · have hnodup :
            ((c.induce S' hc_in_S).map (Embedding.induce S').toHom).support.tail.Nodup := by
          rw [Walk.map_induce]; exact hc.support_nodup
        rw [Walk.support_map] at hnodup
        exact (List.Nodup.of_map _ (by simpa [List.map_tail] using hnodup))
    have hc₀ : c₀.IsCycle := hcind.map he_inj
    exact hS.isAcyclic c₀ hc₀

private def isoInduceComplSingleton {V W : Type*} {G : SimpleGraph W} {S : Set W}
    {T : SimpleGraph V} (e : T ≃g G.induce S) (xStar : V) :
    T.induce ({xStar}ᶜ : Set V) ≃g G.induce (S \ {(e xStar).val}) where
  toFun := fun v ↦ ⟨(e v.val).val, (e v.val).property, fun h ↦ v.property (e.injective
      (Subtype.ext h))⟩
  invFun := fun w ↦ ⟨e.symm ⟨w.val, w.property.1⟩, fun h ↦ w.property.2 (by
    have h1 : e.symm ⟨w.val, w.property.1⟩ = xStar := Set.mem_singleton_iff.mp h
    have h2 : (⟨w.val, w.property.1⟩ : S) = e xStar := (e.symm_apply_eq).mp h1
    exact congrArg (fun z : S ↦ z.val) h2)⟩
  left_inv := fun v ↦ Subtype.ext (by simp)
  right_inv := fun w ↦ Subtype.ext (by simp)
  map_rel_iff' := by
    intro v₁ v₂
    change (G.induce S).Adj (e v₁.val) (e v₂.val) ↔ T.Adj v₁.val v₂.val
    exact e.map_adj_iff (v := v₁.val) (w := v₂.val)

private def isoInduceComplPair {V W : Type*} {G : SimpleGraph W} {S : Set W}
    {T : SimpleGraph V} (e : T ≃g G.induce S) (x xStar : V) :
    T.induce ({x, xStar}ᶜ : Set V) ≃g G.induce (S \ {(e x).val, (e xStar).val}) where
  toFun := fun v ↦ ⟨(e v.val).val, (e v.val).property, by
    rintro (h | h)
    · exact v.property (Or.inl (e.injective (Subtype.ext h)))
    · exact v.property (Or.inr (e.injective (Subtype.ext h)))⟩
  invFun := fun w ↦ ⟨e.symm ⟨w.val, w.property.1⟩, by
    rintro (h | h)
    · have h2 : (⟨w.val, w.property.1⟩ : S) = e x := (e.symm_apply_eq).mp h
      exact w.property.2 (Or.inl (congrArg (fun z : S ↦ z.val) h2))
    · have h2 : (⟨w.val, w.property.1⟩ : S) = e xStar := (e.symm_apply_eq).mp h
      exact w.property.2 (Or.inr (congrArg (fun z : S ↦ z.val) h2))⟩
  left_inv := fun v ↦ Subtype.ext (by simp)
  right_inv := fun w ↦ Subtype.ext (by simp)
  map_rel_iff' := by
    intro v₁ v₂
    change (G.induce S).Adj (e v₁.val) (e v₂.val) ↔ T.Adj v₁.val v₂.val
    exact e.map_adj_iff (v := v₁.val) (w := v₂.val)

/-- Given `e : T ≃g G.induce S` where `T` is a tree, `xStar ≠ x`, `T.degree xStar = 1`, and
`u ∉ S` is adjacent in `G` among `S` exclusively to `(e x).1`, deleting `(e xStar).1` and
inserting `u` yields an induced tree `G.induce (insert u (S \ {(e xStar).1}))`. -/
theorem IsTree.isTree_insert_sdiff_of_iso_induce
    {V W : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {G : SimpleGraph W} {S : Set W} (e : T ≃g G.induce S)
    {x xStar : V} (hne : xStar ≠ x) (hxStar : T.degree xStar = 1)
    {u : W} (hu : u ∉ S) (hadj : ∀ w ∈ S, G.Adj u w ↔ w = (e x).val) :
    (G.induce (insert u (S \ {(e xStar).val}))).IsTree := by
  have hconn_compl : (T.induce ({xStar}ᶜ : Set V)).Connected :=
    hT.connected.induce_compl_singleton_of_degree_eq_one hxStar
  have htree_compl : (T.induce ({xStar}ᶜ : Set V)).IsTree :=
    ⟨hconn_compl, hT.isAcyclic.induce _⟩
  have htree_sdiff : (G.induce (S \ {(e xStar).val})).IsTree :=
    (isoInduceComplSingleton e xStar).isTree_iff.mp htree_compl
  have hx_mem : (e x).val ∈ S \ {(e xStar).val} :=
    ⟨(e x).property, fun h ↦ hne (e.injective (Subtype.ext h)).symm⟩
  have hu_not : u ∉ S \ {(e xStar).val} := fun h ↦ hu h.1
  exact IsTree.induce_insert_of_unique_adj htree_sdiff hx_mem hu_not
    fun w hw ↦ hadj w hw.1

/-- Given `e : T ≃g G.induce S`, a perfect matching on `T.induce ({x, xStar}ᶜ)`, and a fresh
vertex `u ∉ S` adjacent in `G` to `(e x).1`, the graph `G.induce (insert u (S \ {(e xStar).1}))`
admits a perfect matching. -/
theorem exists_isPerfectMatching_insert_sdiff_of_iso_induce
    {V W : Type*} {T : SimpleGraph V} {G : SimpleGraph W} {S : Set W}
    (e : T ≃g G.induce S) {x xStar : V} (hne : xStar ≠ x)
    {M' : (T.induce ({x, xStar}ᶜ : Set V)).Subgraph} (hM' : M'.IsPerfectMatching)
    {u : W} (hu : u ∉ S) (hadj : ∀ w ∈ S, G.Adj u w ↔ w = (e x).val) :
    ∃ M'' : (G.induce (insert u (S \ {(e xStar).val}))).Subgraph, M''.IsPerfectMatching := by
  let iso := isoInduceComplPair e x xStar
  let S₀ : Set W := S \ {(e x).val, (e xStar).val}
  let M₀ : (G.induce S₀).Subgraph := M'.map iso.toHom
  have hM₀_match : M₀.IsMatching := hM'.1.map iso.toHom iso.injective
  have hM₀_span : M₀.IsSpanning := fun w ↦
    ⟨iso.symm w, hM'.2 (iso.symm w), iso.apply_symm_apply w⟩
  have hM₀ : M₀.IsPerfectMatching := ⟨hM₀_match, hM₀_span⟩
  let S' : Set W := insert u (S \ {(e xStar).val})
  have hux : G.Adj u (e x).val := (hadj (e x).val (e x).property).mpr rfl
  have hex_S : (e x).val ≠ (e xStar).val := fun h ↦ hne (e.injective (Subtype.ext h)).symm
  have hu_ex : u ≠ (e x).val := fun h ↦ hu (h ▸ (e x).property)
  let M'' : (G.induce S').Subgraph :=
    { verts := Set.univ
      Adj := fun a b ↦
        (a.val = u ∧ b.val = (e x).val) ∨ (a.val = (e x).val ∧ b.val = u) ∨
          (∃ ha : a.val ∈ S₀, ∃ hb : b.val ∈ S₀, M₀.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩)
      adj_sub := by
        rintro a b (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hab⟩)
        · exact induce_adj.mpr (by rw [ha, hb]; exact hux)
        · exact induce_adj.mpr (by rw [ha, hb]; exact hux.symm)
        · exact M₀.adj_sub hab
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨by
        rintro a b (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨ha, hb, hab⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr ⟨hb, ha, hab.symm⟩)⟩ }
  refine ⟨M'', Subgraph.isPerfectMatching_iff.mpr fun a ↦ ?_⟩
  by_cases hau : a.val = u
  · have hex_mem : (e x).val ∈ S' := Or.inr ⟨(e x).property, hex_S⟩
    refine ⟨⟨(e x).val, hex_mem⟩, Or.inl ⟨hau, rfl⟩, ?_⟩
    rintro b (⟨_, hb⟩ | ⟨hax, _⟩ | ⟨haS₀, _, _⟩)
    · exact Subtype.ext hb
    · exact (hu_ex (hau.symm.trans hax)).elim
    · exact (hu (hau ▸ haS₀.1)).elim
  · by_cases hax : a.val = (e x).val
    · refine ⟨⟨u, Or.inl rfl⟩, Or.inr (Or.inl ⟨hax, rfl⟩), ?_⟩
      rintro b (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨haS₀, _, _⟩)
      · exact (hu_ex (h1.symm.trans hax)).elim
      · exact Subtype.ext h2
      · exact (haS₀.2 (Or.inl hax)).elim
    · have haS : a.val ∈ S \ {(e xStar).val} := a.property.resolve_left hau
      have haS₀ : a.val ∈ S₀ := ⟨haS.1, fun h ↦ by
        rcases h with h1 | h2
        · exact hax h1
        · exact haS.2 h2⟩
      obtain ⟨b₀, hb₀, hb₀_uniq⟩ := hM₀.1 (hM₀.2 ⟨a.val, haS₀⟩)
      have hb₀_mem : b₀.val ∈ S' := Or.inr ⟨b₀.property.1, fun h ↦ b₀.property.2 (Or.inr h)⟩
      refine ⟨⟨b₀.val, hb₀_mem⟩, Or.inr (Or.inr ⟨haS₀, b₀.property, hb₀⟩), ?_⟩
      rintro b (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨ha', hb', hab⟩)
      · exact (hau h1).elim
      · exact (hax h1).elim
      · have heq : (⟨b.val, hb'⟩ : S₀) = b₀ := hb₀_uniq ⟨b.val, hb'⟩ hab
        exact Subtype.ext (congrArg (Subtype.val : S₀ → W) heq)

/-- Ambient-graph dual-pendant replacement via an isomorphism `e : T ≃g G.induce S`: given a
pendant `x` of a finite PM-tree `T`, there exists a dual pendant `xStar` (`T.degree xStar = 1`,
`xStar ≠ x`) such that attaching a fresh vertex `u ∉ S` uniquely to `(e x).1` and removing
`(e xStar).1` yields an induced tree `G.induce (insert u (S \ {(e xStar).1}))` admitting a
perfect matching. -/
theorem IsTree.exists_dual_pendant_replace_of_iso_induce
    {V W : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {M : T.Subgraph} (hM : M.IsPerfectMatching)
    {x : V} (hx : T.degree x = 1) {G : SimpleGraph W} {S : Set W}
    (e : T ≃g G.induce S) {u : W} (hu : u ∉ S)
    (hadj : ∀ w ∈ S, G.Adj u w ↔ w = (e x).val) :
    ∃ xStar : V, T.degree xStar = 1 ∧ xStar ≠ x ∧
      (G.induce (insert u (S \ {(e xStar).val}))).IsTree ∧
      (∃ M'' : (G.induce (insert u (S \ {(e xStar).val}))).Subgraph, M''.IsPerfectMatching) := by
  obtain ⟨xStar, hxStar, hne, _, _, _, _, _, _, ⟨M', hM'⟩⟩ :=
    hT.exists_dual_pendant_of_isPerfectMatching hM hx
  exact ⟨xStar, hxStar, hne,
    hT.isTree_insert_sdiff_of_iso_induce e hne hxStar hu hadj,
    exists_isPerfectMatching_insert_sdiff_of_iso_induce e hne hM' hu hadj⟩

/-- Ambient-graph dual-pendant replacement directly on an induced subtree `G.induce S`: given a
pendant `x : S` of `G.induce S` and a perfect matching on `G.induce S`, there exists a dual
pendant `xStar : S` (`xStar ≠ x`) such that deleting `xStar.1` and inserting a fresh vertex
`u ∉ S` adjacent in `G` among `S` exclusively to `x.1` yields an induced tree
`G.induce (insert u (S \ {xStar.1}))` admitting a perfect matching. -/
theorem IsTree.exists_dual_pendant_replace_induce
    {W : Type*} {G : SimpleGraph W} {S : Set W} [Fintype S]
    [DecidableRel (G.induce S).Adj]
    (hS : (G.induce S).IsTree) {M : (G.induce S).Subgraph} (hM : M.IsPerfectMatching)
    {x : S} (hx : (G.induce S).degree x = 1) {u : W} (hu : u ∉ S)
    (hadj : ∀ w ∈ S, G.Adj u w ↔ w = x.val) :
    ∃ xStar : S, (G.induce S).degree xStar = 1 ∧ xStar ≠ x ∧
      (G.induce (insert u (S \ {xStar.val}))).IsTree ∧
      (∃ M'' : (G.induce (insert u (S \ {xStar.val}))).Subgraph, M''.IsPerfectMatching) :=
  hS.exists_dual_pendant_replace_of_iso_induce hM hx Iso.refl hu hadj

end DualPendantExchange

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def pathGraphFourPM : (pathGraph 4).Subgraph where
  verts := Set.univ
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  adj_sub := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj]
  edge_vert := fun _ ↦ Set.mem_univ _
  symm := ⟨by intro a b h; tauto⟩

private lemma pathGraphFourPM_isPerfectMatching : pathGraphFourPM.IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro a; fin_cases a
  · refine ⟨1, Or.inl ⟨rfl, rfl⟩, fun b hb ↦ ?_⟩; fin_cases b <;> simp_all [pathGraphFourPM]
  · refine ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩), fun b hb ↦ ?_⟩
    fin_cases b <;> simp_all [pathGraphFourPM]
  · refine ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun b hb ↦ ?_⟩
    fin_cases b <;> simp_all [pathGraphFourPM]
  · refine ⟨2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun b hb ↦ ?_⟩
    fin_cases b <;> simp_all [pathGraphFourPM]

private def pathGraphFourLongestWalk : (pathGraph 4).Walk 0 3 :=
  Walk.cons (by simp [pathGraph_adj] : (pathGraph 4).Adj 0 1)
    (Walk.cons (by simp [pathGraph_adj] : (pathGraph 4).Adj 1 2)
      (Walk.cons (by simp [pathGraph_adj] : (pathGraph 4).Adj 2 3) Walk.nil))

/-- Non-vacuity witness on `pathGraph 4`: it is a tree admitting a perfect matching, its longest
path of length `3` has degrees `1, 2, 2, 1`, its `maxMatchingSize` is `2`, its adjacency matrix
has rank `4 = 2 * 2`, and `0` and `3` form a dual pendant pair. -/
theorem pathGraph_four_matching_rank_witness {K : Type*} [Field K] :
    (pathGraph 4).IsTree ∧
      (∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching) ∧
      (pathGraph 4).maxMatchingSize = 2 ∧ ((pathGraph 4).adjMatrix K).rank = 4 ∧
      (pathGraph 4).degree 0 = 1 ∧ (pathGraph 4).degree 3 = 1 ∧
      (pathGraph 4).degree 1 = 2 ∧ (pathGraph 4).degree 2 = 2 ∧
      (∃ M' : ((pathGraph 4).induce ({(0 : Fin 4), 3}ᶜ : Set (Fin 4))).Subgraph,
        M'.IsPerfectMatching) := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3
  have hPM := pathGraphFourPM_isPerfectMatching
  have hp : pathGraphFourLongestWalk.IsPath := by simp [pathGraphFourLongestWalk, Walk.isPath_def]
  have hmax : ∀ a b (q : (pathGraph 4).Walk a b),
      q.IsPath → q.length ≤ pathGraphFourLongestWalk.length := by
    intro a b q hq; have hlt : q.length < Fintype.card (Fin 4) := hq.length_lt
    simp only [Fintype.card_fin] at hlt
    simp only [pathGraphFourLongestWalk, Walk.length_cons, Walk.length_nil]; omega
  have hdeg := hT.degree_longest_path_of_isPerfectMatching hPM hp hmax (by decide)
  have hmatch : (pathGraph 4).maxMatchingSize = 2 := by
    have h := (hT.exists_isPerfectMatching_iff_two_mul_maxMatchingSize_eq_card).mp
      ⟨pathGraphFourPM, hPM⟩
    simp only [Fintype.card_fin] at h; omega
  have hrank : ((pathGraph 4).adjMatrix K).rank = 4 := by
    rw [hT.rank_adjMatrix_eq_two_mul_maxMatchingSize, hmatch]
  have halt : pathGraphFourLongestWalk.toSubgraph.spanningCoe.IsAlternating
      pathGraphFourPM.spanningCoe := by
    rw [hp.isAlternating_toSubgraph_iff]; intro i hi
    have hi' : i + 1 < 3 := by simpa [pathGraphFourLongestWalk] using hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [pathGraphFourLongestWalk, pathGraphFourPM]
  have hM' := exists_isPerfectMatching_induce_compl_pair_of_alternating_path
    hPM hp (by decide : (0 : Fin 4) ≠ 3) halt
    (by simp [pathGraphFourLongestWalk, pathGraphFourPM])
    (by simp [pathGraphFourLongestWalk, pathGraphFourPM])
  exact ⟨hT, ⟨pathGraphFourPM, hPM⟩, hmatch, hrank, hdeg.1, hdeg.2.1, hdeg.2.2.1, hdeg.2.2.2, hM'⟩

/-- Non-vacuity witness on `pathGraph 3`: it is a tree with `maxMatchingSize = 1`, adjacency
rank `2 = 2 * 1`, and no perfect matching (`2 ≠ 3`). -/
theorem pathGraph_three_no_pm_witness {K : Type*} [Field K] :
    (pathGraph 3).IsTree ∧ (pathGraph 3).maxMatchingSize = 1 ∧
      ((pathGraph 3).adjMatrix K).rank = 2 ∧
      ¬∃ M : (pathGraph 3).Subgraph, M.IsPerfectMatching := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have hmatch : (pathGraph 3).maxMatchingSize = 1 := by
    apply le_antisymm
    · have hle := (pathGraph 3).two_mul_maxMatchingSize_le_card
      simp only [Fintype.card_fin] at hle; omega
    · refine le_maxMatchingSize_of_hasMatchingOfSize ⟨{s((0 : Fin 3), 1)}, ⟨?_, ?_⟩, by decide⟩
      · intro e he; rw [Finset.coe_singleton, Set.mem_singleton_iff] at he; subst he; decide
      · intro e₁ he₁ e₂ he₂ hne
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at he₁ he₂
        exact (hne (he₁.trans he₂.symm)).elim
  have hrank : ((pathGraph 3).adjMatrix K).rank = 2 := by
    rw [hT.rank_adjMatrix_eq_two_mul_maxMatchingSize, hmatch]
  have hno : ¬∃ M : (pathGraph 3).Subgraph, M.IsPerfectMatching := by
    rw [hT.exists_isPerfectMatching_iff_rank_adjMatrix_eq_card (K := K), hrank]; simp
  exact ⟨hT, hmatch, hrank, hno⟩

private def pathGraphTwoPM : (pathGraph 2).Subgraph where
  verts := Set.univ
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  adj_sub := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj]
  edge_vert := fun _ ↦ Set.mem_univ _
  symm := ⟨by intro a b h; tauto⟩

private def pathGraphTwoLongestWalk : (pathGraph 2).Walk 0 1 :=
  Walk.cons (by simp [pathGraph_adj] : (pathGraph 2).Adj 0 1) Walk.nil

/-- Sharpness witness for `2 ≤ p.length` in `IsTree.degree_longest_path_of_isPerfectMatching`:
on `pathGraph 2`, `M` is a perfect matching and `p : Walk 0 1` is a longest path of length `1 < 2`,
yet `(pathGraph 2).degree (p.getVert 1) = 1 ≠ 2` and
`(pathGraph 2).degree (p.getVert (p.length - 1)) = 1 ≠ 2`. -/
theorem pathGraph_two_longest_path_sharpness :
    (pathGraph 2).IsTree ∧
      ∃ (M : (pathGraph 2).Subgraph) (p : (pathGraph 2).Walk 0 1),
        M.IsPerfectMatching ∧ p.IsPath ∧
        (∀ a b (q : (pathGraph 2).Walk a b), q.IsPath → q.length ≤ p.length) ∧
        p.length = 1 ∧ (pathGraph 2).degree (p.getVert 1) = 1 ∧
        (pathGraph 2).degree (p.getVert (p.length - 1)) = 1 := by
  have hT : (pathGraph 2).IsTree := isTree_pathGraph_add_one 1
  have hPM : pathGraphTwoPM.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]; intro a; fin_cases a
    · refine ⟨1, Or.inl ⟨rfl, rfl⟩, fun b hb ↦ ?_⟩; fin_cases b <;> simp_all [pathGraphTwoPM]
    · refine ⟨0, Or.inr ⟨rfl, rfl⟩, fun b hb ↦ ?_⟩; fin_cases b <;> simp_all [pathGraphTwoPM]
  have hp : pathGraphTwoLongestWalk.IsPath := by simp [pathGraphTwoLongestWalk, Walk.isPath_def]
  have hmax : ∀ a b (q : (pathGraph 2).Walk a b),
      q.IsPath → q.length ≤ pathGraphTwoLongestWalk.length := by
    intro a b q hq; have hlt : q.length < Fintype.card (Fin 2) := hq.length_lt
    simp only [Fintype.card_fin] at hlt
    simp only [pathGraphTwoLongestWalk, Walk.length_cons, Walk.length_nil]; omega
  exact ⟨hT, pathGraphTwoPM, pathGraphTwoLongestWalk, hPM, hp, hmax, rfl, by decide, by decide⟩

end Witnesses

end SimpleGraph
