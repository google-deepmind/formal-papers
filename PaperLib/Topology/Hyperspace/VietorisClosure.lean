module

public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Closures, Interiors, and Boundaries of Vietoris Sets

This module develops closedness, closure, interior, and frontier characterizations for upper, lower,
and basic Vietoris families on `TopologicalSpace.Compacts X` and
`TopologicalSpace.NonemptyCompacts X` for an arbitrary topological space $X$ (with no separation,
compactness, or metric assumptions), extending `PaperLib.Topology.Hyperspace.Vietoris`.

## Main declarations

- `TopologicalSpace.Compacts.isClosed_vietorisBasicOpen`,
  `TopologicalSpace.Compacts.closure_vietorisUpper`,
  `TopologicalSpace.Compacts.closure_vietorisLower`,
  `TopologicalSpace.Compacts.closure_vietorisBasicOpen`,
  `TopologicalSpace.Compacts.closure_vietorisBasicOpen_of_subset`,
  `TopologicalSpace.Compacts.interior_vietorisUpper`,
  `TopologicalSpace.Compacts.interior_vietorisLower`,
  `TopologicalSpace.Compacts.interior_vietorisBasicOpen`,
  `TopologicalSpace.Compacts.frontier_vietorisUpper`,
  `TopologicalSpace.Compacts.frontier_vietorisLower`,
  `TopologicalSpace.Compacts.frontier_vietorisBasicOpen`:
  closedness, closure, interior, and frontier formulas for upper, lower, and split basic
  Vietoris sets on `Compacts X`.
- `TopologicalSpace.NonemptyCompacts.vietorisBasic_eq_inter`,
  `TopologicalSpace.NonemptyCompacts.vietorisBasic_zero`,
  `TopologicalSpace.NonemptyCompacts.vietorisBasic_mono`,
  `TopologicalSpace.NonemptyCompacts.isClosed_vietorisBasic`,
  `TopologicalSpace.NonemptyCompacts.closure_vietorisBasic`,
  `TopologicalSpace.NonemptyCompacts.closure_vietorisUpper`,
  `TopologicalSpace.NonemptyCompacts.closure_vietorisLower`,
  `TopologicalSpace.NonemptyCompacts.interior_vietorisUpper`,
  `TopologicalSpace.NonemptyCompacts.interior_vietorisLower`,
  `TopologicalSpace.NonemptyCompacts.interior_vietorisBasic`,
  `TopologicalSpace.NonemptyCompacts.frontier_vietorisUpper`,
  `TopologicalSpace.NonemptyCompacts.frontier_vietorisLower`,
  `TopologicalSpace.NonemptyCompacts.frontier_vietorisBasic`,
  `TopologicalSpace.NonemptyCompacts.frontier_vietorisBasic_of_isOpen`:
  closedness, closure, interior, and frontier identities for upper, lower, and basic Vietoris sets
  on `NonemptyCompacts X`.
- `TopologicalSpace.NonemptyCompacts.exists_mem_closure_sdiff_of_mem_closure_sdiff_vietorisBasic`,
  `TopologicalSpace.NonemptyCompacts.exists_mem_frontier_of_mem_frontier_vietorisBasic`:
  boundary-element extraction theorems showing that any compactum in
  `closure (vietorisBasic U) \ vietorisBasic U` (respectively, `frontier (vietorisBasic U)`)
  contains a point lying in `closure (U j) \ U j` (respectively, `frontier (U j)`) for some index
  $j$.
- `TopologicalSpace.NonemptyCompacts.closure_vietorisBasic_Ioo_real`,
  `TopologicalSpace.NonemptyCompacts.mem_frontier_vietorisBasic_Ioo_real`,
  `TopologicalSpace.NonemptyCompacts.not_interior_vietorisBasic_eq_interior_real`,
  `TopologicalSpace.NonemptyCompacts.exists_mem_frontier_and_notMem_frontier_vietorisBasic_real`,
  `TopologicalSpace.Compacts.closure_vietorisBasicOpen_ne_real`:
  concrete non-vacuity and sharpness witnesses on `ℝ`.

## References

* Jorge M. Martínez-Montejano, Héctor Méndez, Yajaida N. Velázquez-Inzunza, *The hyperspace ω(f)
  when f is a transitive dendrite mapping*, arXiv:2502.02778 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Set Topology TopologicalSpace

namespace TopologicalSpace

/-! ### Part 1: Closures and Interiors on `Compacts X` -/

namespace Compacts

section VietorisClosure

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- A split basic Vietoris set `Compacts.vietorisBasicOpen F₀ F` is closed whenever $F_0$ and each
$F_i$ are closed in $X$. -/
theorem isClosed_vietorisBasicOpen {F₀ : Set X} {F : Fin n → Set X}
    (hF₀ : IsClosed F₀) (hF : ∀ i, IsClosed (F i)) :
    IsClosed (vietorisBasicOpen F₀ F) :=
  (isClosed_vietorisUpper hF₀).inter
    (isClosed_iInter fun i ↦ isClosed_vietorisLower (hF i))

/-- The closure of `Compacts.vietorisUpper U` is `Compacts.vietorisUpper (closure U)`. -/
theorem closure_vietorisUpper (U : Set X) :
    closure (vietorisUpper U) = vietorisUpper (closure U) := by
  refine subset_antisymm
    ((isClosed_vietorisUpper isClosed_closure).closure_subset_iff.mpr
      (vietorisUpper_mono subset_closure)) ?_
  have h_eq : vietorisUpper (closure U) = {K : Compacts X | (K : Set X) ⊆ closure U} := rfl
  rw [h_eq, ← Compacts.closure_finite_subsets U]
  exact closure_mono fun _ hK ↦ hK.2

/-- The closure of `Compacts.vietorisLower U` is `Compacts.vietorisLower (closure U)`. -/
theorem closure_vietorisLower (U : Set X) :
    closure (vietorisLower U) = vietorisLower (closure U) := by
  refine subset_antisymm
    ((isClosed_vietorisLower isClosed_closure).closure_subset_iff.mpr
      (vietorisLower_mono subset_closure)) ?_
  intro K hK
  obtain ⟨y, hyK, hyU⟩ := mem_vietorisLower_iff.mp hK
  rw [isTopologicalBasis_vietorisSplitBasis.mem_closure_iff]
  rintro B ⟨m, V₀, V, hV₀, hV, rfl⟩ hKB
  rw [mem_vietorisBasicOpen_iff] at hKB
  obtain ⟨x, hxV₀, hxU⟩ := _root_.mem_closure_iff.mp hyU V₀ hV₀ (hKB.1 hyK)
  refine ⟨K ⊔ {x}, ⟨mem_vietorisBasicOpen_iff.mpr ⟨?_, fun i ↦ ?_⟩, ?_⟩⟩
  · rw [coe_sup, coe_singleton, union_subset_iff, singleton_subset_iff]
    exact ⟨hKB.1, hxV₀⟩
  · obtain ⟨z, hzK, hzV⟩ := hKB.2 i
    exact ⟨z, mem_union_left _ hzK, hzV⟩
  · exact mem_vietorisLower_iff.mpr ⟨x, mem_union_right _ rfl, hxU⟩

/-- The closure of `Compacts.vietorisBasicOpen U₀ U` equals
`Compacts.vietorisBasicOpen (closure U₀) (fun i ↦ closure (U₀ ∩ U i))`. -/
theorem closure_vietorisBasicOpen (U₀ : Set X) (U : Fin n → Set X) :
    closure (vietorisBasicOpen U₀ U) =
      vietorisBasicOpen (closure U₀) (fun i ↦ closure (U₀ ∩ U i)) := by
  have h_eq : vietorisBasicOpen U₀ U = vietorisBasicOpen U₀ (fun i ↦ U₀ ∩ U i) := by
    ext K
    simp only [mem_vietorisBasicOpen_iff]
    refine ⟨fun ⟨h₀, h⟩ ↦ ⟨h₀, fun i ↦ ?_⟩, fun ⟨h₀, h⟩ ↦ ⟨h₀, fun i ↦ ?_⟩⟩
    · obtain ⟨x, hxK, hxU⟩ := h i
      exact ⟨x, hxK, h₀ hxK, hxU⟩
    · obtain ⟨x, hxK, -, hxU⟩ := h i
      exact ⟨x, hxK, hxU⟩
  refine subset_antisymm ?_ ?_
  · rw [h_eq]
    refine (isClosed_vietorisBasicOpen isClosed_closure fun _ ↦
      isClosed_closure).closure_subset_iff.mpr ?_
    intro K hK
    rw [mem_vietorisBasicOpen_iff] at hK ⊢
    exact ⟨hK.1.trans subset_closure,
      fun i ↦ (hK.2 i).mono (inter_subset_inter_right _ subset_closure)⟩
  · intro K hK
    rw [mem_vietorisBasicOpen_iff] at hK
    rw [isTopologicalBasis_vietorisSplitBasis.mem_closure_iff]
    rintro B ⟨m, V₀, V, hV₀, hV, rfl⟩ hKB
    rw [mem_vietorisBasicOpen_iff] at hKB
    have hx_ex : ∀ j : Fin m, ∃ x : X, x ∈ V₀ ∩ V j ∧ x ∈ U₀ := fun j ↦ by
      obtain ⟨y, hyK, hyV⟩ := hKB.2 j
      exact _root_.mem_closure_iff.mp (hK.1 hyK) (V₀ ∩ V j) (hV₀.inter (hV j)) ⟨hKB.1 hyK, hyV⟩
    have hw_ex : ∀ i : Fin n, ∃ w : X, w ∈ V₀ ∧ w ∈ U₀ ∩ U i := fun i ↦ by
      obtain ⟨z, hzK, hzU⟩ := hK.2 i
      exact _root_.mem_closure_iff.mp hzU V₀ hV₀ (hKB.1 hzK)
    choose x hxV hxU₀ using hx_ex
    choose w hwV₀ hwU₀ hwU using hw_ex
    let L : Compacts X := ⟨Set.range x ∪ Set.range w,
      ((Set.finite_range x).union (Set.finite_range w)).isCompact⟩
    refine ⟨L, mem_vietorisBasicOpen_iff.mpr ⟨?_, fun j ↦ ?_⟩,
      mem_vietorisBasicOpen_iff.mpr ⟨?_, fun i ↦ ?_⟩⟩
    · rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · exact (hxV j).1
      · exact hwV₀ i
    · exact ⟨x j, Or.inl (mem_range_self j), (hxV j).2⟩
    · rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · exact hxU₀ j
      · exact hwU₀ i
    · exact ⟨w i, Or.inr (mem_range_self i), hwU i⟩

/-- When `∀ i, U i ⊆ U₀`, the closure of `Compacts.vietorisBasicOpen U₀ U` equals
`Compacts.vietorisBasicOpen (closure U₀) (fun i ↦ closure (U i))`. -/
theorem closure_vietorisBasicOpen_of_subset {U₀ : Set X} {U : Fin n → Set X}
    (hU : ∀ i, U i ⊆ U₀) :
    closure (vietorisBasicOpen U₀ U) =
      vietorisBasicOpen (closure U₀) (fun i ↦ closure (U i)) := by
  rw [closure_vietorisBasicOpen]
  simp only [inter_eq_right.mpr (hU _)]

/-- The interior of `Compacts.vietorisUpper U` is `Compacts.vietorisUpper (interior U)`. -/
theorem interior_vietorisUpper (U : Set X) :
    interior (vietorisUpper U) = vietorisUpper (interior U) := by
  rw [interior_eq_compl_closure_compl, compl_vietorisUpper, closure_vietorisLower,
    compl_vietorisLower, ← interior_eq_compl_closure_compl]

/-- The interior of `Compacts.vietorisLower U` is `Compacts.vietorisLower (interior U)`. -/
theorem interior_vietorisLower (U : Set X) :
    interior (vietorisLower U) = vietorisLower (interior U) := by
  rw [interior_eq_compl_closure_compl, compl_vietorisLower, closure_vietorisUpper,
    compl_vietorisUpper, ← interior_eq_compl_closure_compl]

/-- The interior of `Compacts.vietorisBasicOpen U₀ U` is
`Compacts.vietorisBasicOpen (interior U₀) (fun i ↦ interior (U i))`. -/
theorem interior_vietorisBasicOpen (U₀ : Set X) (U : Fin n → Set X) :
    interior (vietorisBasicOpen U₀ U) =
      vietorisBasicOpen (interior U₀) (fun i ↦ interior (U i)) := by
  refine subset_antisymm ?_ ?_
  · intro K hK
    obtain ⟨B, ⟨m, V₀, V, hV₀, hV, rfl⟩, hKB, hBsub⟩ :=
      isTopologicalBasis_vietorisSplitBasis.exists_subset_of_mem_open hK isOpen_interior
    have hK_mem : K ∈ vietorisBasicOpen U₀ U := interior_subset (hBsub hKB)
    rw [mem_vietorisBasicOpen_iff] at hKB hK_mem ⊢
    refine ⟨fun x hxK ↦ mem_interior.mpr ⟨V₀, fun y hyV₀ ↦ ?_, hV₀, hKB.1 hxK⟩, fun i ↦ ?_⟩
    · have hLy : K ⊔ {y} ∈ vietorisBasicOpen V₀ V := by
        refine mem_vietorisBasicOpen_iff.mpr ⟨?_, fun j ↦ ?_⟩
        · rw [coe_sup, coe_singleton, union_subset_iff, singleton_subset_iff]
          exact ⟨hKB.1, hyV₀⟩
        · obtain ⟨z, hzK, hzV⟩ := hKB.2 j
          exact ⟨z, mem_union_left _ hzK, hzV⟩
      have hLy_mem : K ⊔ {y} ∈ vietorisBasicOpen U₀ U := interior_subset (hBsub hLy)
      exact (mem_vietorisBasicOpen_iff.mp hLy_mem).1 (show y ∈ ((K ⊔ {y} : Compacts X) : Set X)
        from mem_union_right _ rfl)
    · by_contra h_empty
      rw [not_nonempty_iff_eq_empty] at h_empty
      rcases m with _ | m
      · obtain ⟨x, hxK, -⟩ := hK_mem.2 i
        have hx_not : x ∉ interior (U i) := by
          intro hxin
          have : x ∈ (K : Set X) ∩ interior (U i) := ⟨hxK, hxin⟩
          rw [h_empty] at this
          exact this
        have hV₀_not : ¬ V₀ ⊆ U i :=
          fun hsub ↦ hx_not (mem_interior.mpr ⟨V₀, hsub, hV₀, hKB.1 hxK⟩)
        obtain ⟨y, hyV₀, hyUi⟩ := not_subset.mp hV₀_not
        have hLy : ({y} : Compacts X) ∈ vietorisBasicOpen V₀ V :=
          mem_vietorisBasicOpen_iff.mpr ⟨by simpa using hyV₀, fun j ↦ Fin.elim0 j⟩
        obtain ⟨z, hz, hzUi⟩ := (mem_vietorisBasicOpen_iff.mp (interior_subset (hBsub hLy))).2 i
        rw [coe_singleton, mem_singleton_iff] at hz
        exact hyUi (hz ▸ hzUi)
      · have hy_ex : ∀ j : Fin (m + 1), ∃ y : X, y ∈ V₀ ∩ V j ∧ y ∉ U i := fun j ↦ by
          obtain ⟨x, hxK, hxV⟩ := hKB.2 j
          have hx_not : x ∉ interior (U i) := by
            intro hxin
            have : x ∈ (K : Set X) ∩ interior (U i) := ⟨hxK, hxin⟩
            rw [h_empty] at this
            exact this
          have hnot : ¬ (V₀ ∩ V j) ⊆ U i := fun hsub ↦
            hx_not (mem_interior.mpr ⟨V₀ ∩ V j, hsub, hV₀.inter (hV j), hKB.1 hxK, hxV⟩)
          exact not_subset.mp hnot
        choose y hyV hyUi using hy_ex
        let L : Compacts X := ⟨Set.range y, (Set.finite_range y).isCompact⟩
        have hLB : L ∈ vietorisBasicOpen V₀ V := mem_vietorisBasicOpen_iff.mpr
          ⟨by rintro _ ⟨j, rfl⟩; exact (hyV j).1, fun j ↦ ⟨y j, mem_range_self j, (hyV j).2⟩⟩
        obtain ⟨_, ⟨j, rfl⟩, hjUi⟩ :=
          (mem_vietorisBasicOpen_iff.mp (interior_subset (hBsub hLB))).2 i
        exact hyUi j hjUi
  · refine interior_maximal (fun K hK ↦ ?_)
      (isOpen_vietorisBasicOpen isOpen_interior fun _ ↦ isOpen_interior)
    rw [mem_vietorisBasicOpen_iff] at hK ⊢
    exact ⟨hK.1.trans interior_subset,
      fun i ↦ (hK.2 i).mono (inter_subset_inter_right _ interior_subset)⟩

/-- Frontier formula for `Compacts.vietorisUpper U`. -/
theorem frontier_vietorisUpper (U : Set X) :
    frontier (vietorisUpper U) = vietorisUpper (closure U) \ vietorisUpper (interior U) := by
  rw [frontier, closure_vietorisUpper, interior_vietorisUpper]

/-- Frontier formula for `Compacts.vietorisLower U`. -/
theorem frontier_vietorisLower (U : Set X) :
    frontier (vietorisLower U) = vietorisLower (closure U) \ vietorisLower (interior U) := by
  rw [frontier, closure_vietorisLower, interior_vietorisLower]

/-- Frontier formula for `Compacts.vietorisBasicOpen U₀ U`. -/
theorem frontier_vietorisBasicOpen (U₀ : Set X) (U : Fin n → Set X) :
    frontier (vietorisBasicOpen U₀ U) =
      vietorisBasicOpen (closure U₀) (fun i ↦ closure (U₀ ∩ U i)) \
        vietorisBasicOpen (interior U₀) (fun i ↦ interior (U i)) := by
  rw [frontier, closure_vietorisBasicOpen, interior_vietorisBasicOpen]

end VietorisClosure

end Compacts

/-! ### Part 2: Closures, Interiors, and Frontiers on `NonemptyCompacts X` -/

namespace NonemptyCompacts

section VietorisClosure

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- Representation of `NonemptyCompacts.vietorisBasic U` as an intersection of upper and lower
Vietoris sets on `NonemptyCompacts X`. -/
lemma vietorisBasic_eq_inter (U : Fin k → Set X) :
    vietorisBasic U = vietorisUpper (⋃ j, U j) ∩ ⋂ j, vietorisLower (U j) := by
  ext K
  simp

/-- The empty-tuple basic Vietoris family (`k = 0`) on `NonemptyCompacts X` is empty. -/
@[simp, grind =] lemma vietorisBasic_zero (U : Fin 0 → Set X) : vietorisBasic U = ∅ := by
  ext K
  simp only [mem_vietorisBasic_iff, iUnion_of_empty, subset_empty_iff, mem_empty_iff_false,
    iff_false, not_and]
  intro hK
  exact absurd hK K.nonempty.ne_empty

/-- Pointwise monotonicity of `NonemptyCompacts.vietorisBasic`. -/
lemma vietorisBasic_mono {U V : Fin k → Set X} (hUV : ∀ j, U j ⊆ V j) :
    vietorisBasic U ⊆ vietorisBasic V := fun _ hK ↦ by
  rw [mem_vietorisBasic_iff] at hK ⊢
  exact ⟨hK.1.trans (iUnion_mono hUV), fun j ↦ (hK.2 j).mono (inter_subset_inter_right _ (hUV j))⟩

/-- A basic Vietoris set `NonemptyCompacts.vietorisBasic F` is closed in `NonemptyCompacts X`
whenever each $F_j$ is closed in $X$. -/
theorem isClosed_vietorisBasic {F : Fin k → Set X} (hF : ∀ j, IsClosed (F j)) :
    IsClosed (vietorisBasic F) := by
  rw [vietorisBasic_eq_inter]
  exact (isClosed_vietorisUpper (isClosed_iUnion_of_finite hF)).inter
    (isClosed_iInter fun j ↦ isClosed_vietorisLower (hF j))

/-- The closure of `NonemptyCompacts.vietorisBasic U` in `NonemptyCompacts X` equals
`NonemptyCompacts.vietorisBasic (fun j ↦ closure (U j))`. -/
theorem closure_vietorisBasic (U : Fin k → Set X) :
    closure (vietorisBasic U) = vietorisBasic (fun j ↦ closure (U j)) := by
  refine subset_antisymm
    ((isClosed_vietorisBasic fun _ ↦ isClosed_closure).closure_subset_iff.mpr
      (vietorisBasic_mono fun _ ↦ subset_closure)) ?_
  intro K hK
  rw [mem_vietorisBasic_iff] at hK
  rw [isTopologicalBasis_vietorisBasicBasis.mem_closure_iff]
  rintro B ⟨m, hm, V, hV, rfl⟩ hKB
  rw [mem_vietorisBasic_iff] at hKB
  have hx_ex : ∀ i : Fin m, ∃ j : Fin k, ∃ x : X, x ∈ V i ∧ x ∈ U j := fun i ↦ by
    obtain ⟨y, hyK, hyV⟩ := hKB.2 i
    obtain ⟨j, hyUj⟩ := mem_iUnion.mp (hK.1 hyK)
    obtain ⟨x, hxV, hxU⟩ := _root_.mem_closure_iff.mp hyUj (V i) (hV i) hyV
    exact ⟨j, x, hxV, hxU⟩
  have hw_ex : ∀ j : Fin k, ∃ i : Fin m, ∃ w : X, w ∈ V i ∧ w ∈ U j := fun j ↦ by
    obtain ⟨z, hzK, hzU⟩ := hK.2 j
    obtain ⟨i, hzVi⟩ := mem_iUnion.mp (hKB.1 hzK)
    obtain ⟨w, hwV, hwU⟩ := _root_.mem_closure_iff.mp hzU (V i) (hV i) hzVi
    exact ⟨i, w, hwV, hwU⟩
  choose j₁ x hxV hxU using hx_ex
  choose i₂ w hwV hwU using hw_ex
  let S : Set X := Set.range x ∪ Set.range w
  have hS_ne : S.Nonempty := ⟨x ⟨0, hm⟩, Or.inl (mem_range_self _)⟩
  have hS_cpt : IsCompact S := ((Set.finite_range x).union (Set.finite_range w)).isCompact
  let L : NonemptyCompacts X := ⟨⟨S, hS_cpt⟩, hS_ne⟩
  refine ⟨L, mem_vietorisBasic_iff.mpr ⟨?_, fun i ↦ ?_⟩,
    mem_vietorisBasic_iff.mpr ⟨?_, fun j ↦ ?_⟩⟩
  · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact mem_iUnion.mpr ⟨i, hxV i⟩
    · exact mem_iUnion.mpr ⟨i₂ j, hwV j⟩
  · exact ⟨x i, Or.inl (mem_range_self i), hxV i⟩
  · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact mem_iUnion.mpr ⟨j₁ i, hxU i⟩
    · exact mem_iUnion.mpr ⟨j, hwU j⟩
  · exact ⟨w j, Or.inr (mem_range_self j), hwU j⟩

/-- The closure of `NonemptyCompacts.vietorisUpper U` is
`NonemptyCompacts.vietorisUpper (closure U)`. -/
theorem closure_vietorisUpper (U : Set X) :
    closure (vietorisUpper U) = vietorisUpper (closure U) := by
  rw [vietorisUpper_eq_vietorisBasic, closure_vietorisBasic, vietorisUpper_eq_vietorisBasic]
  congr 1
  ext j
  fin_cases j
  rfl

/-- The closure of `NonemptyCompacts.vietorisLower U` is
`NonemptyCompacts.vietorisLower (closure U)`. -/
theorem closure_vietorisLower (U : Set X) :
    closure (vietorisLower U) = vietorisLower (closure U) := by
  rw [vietorisLower_eq_vietorisBasic, closure_vietorisBasic, vietorisLower_eq_vietorisBasic]
  congr 1
  ext j
  fin_cases j <;> simp

/-- The interior of `NonemptyCompacts.vietorisUpper U` is
`NonemptyCompacts.vietorisUpper (interior U)`. -/
theorem interior_vietorisUpper (U : Set X) :
    interior (vietorisUpper U) = vietorisUpper (interior U) := by
  rw [interior_eq_compl_closure_compl, compl_vietorisUpper, closure_vietorisLower,
    compl_vietorisLower, ← interior_eq_compl_closure_compl]

/-- The interior of `NonemptyCompacts.vietorisLower U` is
`NonemptyCompacts.vietorisLower (interior U)`. -/
theorem interior_vietorisLower (U : Set X) :
    interior (vietorisLower U) = vietorisLower (interior U) := by
  rw [interior_eq_compl_closure_compl, compl_vietorisLower, closure_vietorisUpper,
    compl_vietorisUpper, ← interior_eq_compl_closure_compl]

/-- The interior of `NonemptyCompacts.vietorisBasic U` in `NonemptyCompacts X` equals
`vietorisUpper (interior (⋃ j, U j)) ∩ ⋂ j, vietorisLower (interior (U j))`. -/
theorem interior_vietorisBasic (U : Fin k → Set X) :
    interior (vietorisBasic U) =
      vietorisUpper (interior (⋃ j, U j)) ∩ ⋂ j, vietorisLower (interior (U j)) := by
  refine subset_antisymm ?_ ?_
  · intro K hK
    obtain ⟨B, ⟨m, hm, V, hV, rfl⟩, hKB, hBsub⟩ :=
      isTopologicalBasis_vietorisBasicBasis.exists_subset_of_mem_open hK isOpen_interior
    rw [mem_vietorisBasic_iff] at hKB
    refine ⟨fun x hxK ↦ ?_, mem_iInter.mpr fun j ↦ ?_⟩
    · obtain ⟨i₀, hxVi₀⟩ := mem_iUnion.mp (hKB.1 hxK)
      refine mem_interior.mpr ⟨V i₀, fun y hyVi₀ ↦ ?_, hV i₀, hxVi₀⟩
      have hLy : K ⊔ {y} ∈ vietorisBasic V := by
        refine mem_vietorisBasic_iff.mpr ⟨?_, fun i ↦ ?_⟩
        · rw [coe_sup, coe_singleton, union_subset_iff, singleton_subset_iff]
          exact ⟨hKB.1, mem_iUnion.mpr ⟨i₀, hyVi₀⟩⟩
        · obtain ⟨z, hzK, hzV⟩ := hKB.2 i
          exact ⟨z, mem_union_left _ hzK, hzV⟩
      have hLy_mem : K ⊔ {y} ∈ vietorisBasic U := interior_subset (hBsub hLy)
      exact (mem_vietorisBasic_iff.mp hLy_mem).1 (show y ∈ ((K ⊔ {y} : NonemptyCompacts X) :
        Set X) from mem_union_right _ rfl)
    · by_contra h_empty
      rw [mem_vietorisLower_iff, not_nonempty_iff_eq_empty] at h_empty
      have hy_ex : ∀ i : Fin m, ∃ y : X, y ∈ V i ∧ y ∉ U j := fun i ↦ by
        obtain ⟨x, hxK, hxV⟩ := hKB.2 i
        have hx_not : x ∉ interior (U j) := by
          intro hxin
          have : x ∈ (K : Set X) ∩ interior (U j) := ⟨hxK, hxin⟩
          rw [h_empty] at this
          exact this
        exact not_subset.mp fun hsub ↦ hx_not (mem_interior.mpr ⟨V i, hsub, hV i, hxV⟩)
      choose y hyV hyUj using hy_ex
      let L : NonemptyCompacts X := ⟨⟨Set.range y, (Set.finite_range y).isCompact⟩,
        ⟨y ⟨0, hm⟩, mem_range_self _⟩⟩
      have hLB : L ∈ vietorisBasic V := mem_vietorisBasic_iff.mpr
        ⟨by rintro _ ⟨i, rfl⟩; exact mem_iUnion.mpr ⟨i, hyV i⟩,
          fun i ↦ ⟨y i, mem_range_self i, hyV i⟩⟩
      obtain ⟨_, ⟨i, rfl⟩, hiUj⟩ := (mem_vietorisBasic_iff.mp (interior_subset (hBsub hLB))).2 j
      exact hyUj i hiUj
  · refine interior_maximal (fun K hK ↦ ?_)
      ((isOpen_vietorisUpper isOpen_interior).inter
        (isOpen_iInter_of_finite fun _ ↦ isOpen_vietorisLower isOpen_interior))
    simp only [mem_inter_iff, mem_vietorisUpper_iff, mem_iInter, mem_vietorisLower_iff] at hK
    exact mem_vietorisBasic_iff.mpr ⟨hK.1.trans interior_subset,
      fun j ↦ (hK.2 j).mono (inter_subset_inter_right _ interior_subset)⟩

/-- Frontier formula for `NonemptyCompacts.vietorisUpper U`. -/
theorem frontier_vietorisUpper (U : Set X) :
    frontier (vietorisUpper U) = vietorisUpper (closure U) \ vietorisUpper (interior U) := by
  rw [frontier, closure_vietorisUpper, interior_vietorisUpper]

/-- Frontier formula for `NonemptyCompacts.vietorisLower U`. -/
theorem frontier_vietorisLower (U : Set X) :
    frontier (vietorisLower U) = vietorisLower (closure U) \ vietorisLower (interior U) := by
  rw [frontier, closure_vietorisLower, interior_vietorisLower]

/-- Frontier formula for `NonemptyCompacts.vietorisBasic U`. -/
theorem frontier_vietorisBasic (U : Fin k → Set X) :
    frontier (vietorisBasic U) =
      vietorisBasic (fun j ↦ closure (U j)) \
        (vietorisUpper (interior (⋃ j, U j)) ∩ ⋂ j, vietorisLower (interior (U j))) := by
  rw [frontier, closure_vietorisBasic, interior_vietorisBasic]

/-- When each $U_j$ is open in $X$, the frontier of `NonemptyCompacts.vietorisBasic U` is
`vietorisBasic (fun j ↦ closure (U j)) \ vietorisBasic U`. -/
theorem frontier_vietorisBasic_of_isOpen {U : Fin k → Set X} (hU : ∀ j, IsOpen (U j)) :
    frontier (vietorisBasic U) = vietorisBasic (fun j ↦ closure (U j)) \ vietorisBasic U := by
  rw [(isOpen_vietorisBasic hU).frontier_eq, closure_vietorisBasic]

/-- If $A \in \overline{\mathcal{B}^*(U_1, \dots, U_k)} \setminus \mathcal{B}^*(U_1, \dots, U_k)$,
then $A$ contains a point $a \in \overline{U_j} \setminus U_j$ for some index $j$. -/
theorem exists_mem_closure_sdiff_of_mem_closure_sdiff_vietorisBasic
    {U : Fin k → Set X} {A : NonemptyCompacts X}
    (hA : A ∈ closure (vietorisBasic U) \ vietorisBasic U) :
    ∃ a ∈ (A : Set X), ∃ j : Fin k, a ∈ closure (U j) \ U j := by
  rcases hA with ⟨h_cl, h_nmem⟩
  rw [closure_vietorisBasic, mem_vietorisBasic_iff] at h_cl
  rw [mem_vietorisBasic_iff, not_and_or] at h_nmem
  rcases h_nmem with h_nsub | h_miss
  · obtain ⟨a, haA, haU⟩ := not_subset.mp h_nsub
    obtain ⟨j, haj⟩ := mem_iUnion.mp (h_cl.1 haA)
    exact ⟨a, haA, j, haj, fun hmem ↦ haU (mem_iUnion.mpr ⟨j, hmem⟩)⟩
  · push Not at h_miss
    obtain ⟨j, hj⟩ := h_miss
    obtain ⟨a, haA, haj⟩ := h_cl.2 j
    refine ⟨a, haA, j, haj, fun hmem ↦ ?_⟩
    have : a ∈ (A : Set X) ∩ U j := ⟨haA, hmem⟩
    rw [hj] at this
    exact this

/-- If $A \in \partial \mathcal{B}^*(U_1, \dots, U_k)$, then $A$ contains a boundary point
$a \in \partial U_j$ for some index $j$. -/
theorem exists_mem_frontier_of_mem_frontier_vietorisBasic
    {U : Fin k → Set X} {A : NonemptyCompacts X}
    (hA : A ∈ frontier (vietorisBasic U)) :
    ∃ a ∈ (A : Set X), ∃ j : Fin k, a ∈ frontier (U j) := by
  rcases hA with ⟨h_cl, h_nint⟩
  rw [closure_vietorisBasic, mem_vietorisBasic_iff] at h_cl
  rw [interior_vietorisBasic, mem_inter_iff, mem_vietorisUpper_iff, mem_iInter,
    not_and_or] at h_nint
  rcases h_nint with h_nsub | h_miss
  · obtain ⟨a, haA, ha_nint⟩ := not_subset.mp h_nsub
    obtain ⟨j, haj⟩ := mem_iUnion.mp (h_cl.1 haA)
    exact ⟨a, haA, j, haj, fun hmem ↦ ha_nint (interior_mono (subset_iUnion U j) hmem)⟩
  · push Not at h_miss
    obtain ⟨j, hj⟩ := h_miss
    rw [mem_vietorisLower_iff, not_nonempty_iff_eq_empty] at hj
    obtain ⟨a, haA, haj⟩ := h_cl.2 j
    refine ⟨a, haA, j, haj, fun hmem ↦ ?_⟩
    have : a ∈ (A : Set X) ∩ interior (U j) := ⟨haA, hmem⟩
    rw [hj] at this
    exact this

end VietorisClosure

/-! ### Part 3: Concrete Positive and Negative Sharpness Witnesses on `ℝ` -/

section RealWitnesses

/-- Positive witness on `ℝ`: the closure of the basic Vietoris open set of `((0, 1), (1, 2))` is
the basic Vietoris set of `([0, 1], [1, 2])`. -/
theorem closure_vietorisBasic_Ioo_real :
    closure (vietorisBasic ![Set.Ioo (0 : ℝ) 1, Set.Ioo 1 2]) =
      vietorisBasic ![Set.Icc (0 : ℝ) 1, Set.Icc 1 2] := by
  rw [closure_vietorisBasic]
  congr 1
  ext j x
  fin_cases j
  · simp [closure_Ioo (zero_ne_one' ℝ)]
  · simp [closure_Ioo (show (1 : ℝ) ≠ 2 by norm_num)]

/-- Positive boundary witness on `ℝ`: `[0, 1]` lies in the frontier of the basic Vietoris open
set of `((0, 1), (1, 2))` and witnesses `0 ∈ frontier (Set.Ioo (0 : ℝ) 1)`. -/
theorem mem_frontier_vietorisBasic_Ioo_real :
    let K : NonemptyCompacts ℝ :=
      ⟨⟨Set.Icc 0 1, isCompact_Icc⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
    K ∈ frontier (vietorisBasic ![Set.Ioo (0 : ℝ) 1, Set.Ioo 1 2]) ∧
      (0 : ℝ) ∈ (K : Set ℝ) ∧ (0 : ℝ) ∈ frontier (Set.Ioo (0 : ℝ) 1) := by
  let K : NonemptyCompacts ℝ :=
    ⟨⟨Set.Icc 0 1, isCompact_Icc⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  refine ⟨⟨?_, ?_⟩, left_mem_Icc.mpr zero_le_one, ?_⟩
  · rw [closure_vietorisBasic_Ioo_real, mem_vietorisBasic_iff]
    refine ⟨fun x hx ↦ mem_iUnion.mpr ⟨0, hx⟩, fun j ↦ ?_⟩
    fin_cases j
    · exact ⟨0, left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
    · exact ⟨1, right_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr one_le_two⟩
  · intro h_int
    have h_open : IsOpen (vietorisBasic ![Set.Ioo (0 : ℝ) 1, Set.Ioo 1 2]) :=
      isOpen_vietorisBasic (Fin.forall_fin_two.mpr ⟨isOpen_Ioo, isOpen_Ioo⟩)
    rw [h_open.interior_eq] at h_int
    obtain ⟨x, hxK, hx⟩ := (mem_vietorisBasic_iff.mp h_int).2 1
    change x ∈ Set.Icc (0 : ℝ) 1 at hxK
    change x ∈ Set.Ioo (1 : ℝ) 2 at hx
    linarith [hxK.2, hx.1]
  · rw [frontier_Ioo (zero_lt_one' ℝ)]
    exact Or.inl rfl

/-- Negative sharpness witness on `ℝ`: `interior (vietorisBasic U)` is strictly larger than
`vietorisBasic (fun j ↦ interior (U j))` for `U = ![[0, 1], [1, 2]]`. -/
theorem not_interior_vietorisBasic_eq_interior_real :
    interior (vietorisBasic ![Set.Icc (0 : ℝ) 1, Set.Icc 1 2]) ≠
      vietorisBasic (fun j ↦ interior (![Set.Icc (0 : ℝ) 1, Set.Icc 1 2] j)) := by
  let K : NonemptyCompacts ℝ :=
    ⟨⟨{(1 / 2 : ℝ), 1, 3 / 2}, by simp⟩, ⟨1 / 2, by simp⟩⟩
  intro h_eq
  have h_in : K ∈ interior (vietorisBasic ![Set.Icc (0 : ℝ) 1, Set.Icc 1 2]) := by
    rw [interior_vietorisBasic, mem_inter_iff, mem_vietorisUpper_iff, mem_iInter]
    refine ⟨?_, fun j ↦ ?_⟩
    · have hsub : Set.Ioo (0 : ℝ) 2 ⊆
          ⋃ j : Fin 2, ![Set.Icc (0 : ℝ) 1, Set.Icc 1 2] j := by
        intro x hx
        rcases le_total x 1 with hx1 | hx1
        · exact mem_iUnion.mpr ⟨0, hx.1.le, hx1⟩
        · exact mem_iUnion.mpr ⟨1, hx1, hx.2.le⟩
      rintro x (rfl | rfl | rfl) <;> exact interior_mono hsub
        (mem_interior.mpr ⟨Set.Ioo 0 2, Subset.rfl, isOpen_Ioo, by norm_num⟩)
    · fin_cases j
      · exact ⟨1 / 2, by simp [K], by simp [interior_Icc]; norm_num⟩
      · exact ⟨3 / 2, by simp [K], by simp [interior_Icc]; norm_num⟩
  rw [h_eq, mem_vietorisBasic_iff] at h_in
  obtain ⟨j, hj⟩ := mem_iUnion.mp (h_in.1 (by simp [K] : (1 : ℝ) ∈ (K : Set ℝ)))
  fin_cases j <;> simp [interior_Icc] at hj

/-- Negative converse witness on `ℝ`: a compactum `K` can belong to an open basic Vietoris set
`vietorisBasic U` (hence lie outside `frontier (vietorisBasic U)`) while containing a boundary
point of some `U j`. -/
theorem exists_mem_frontier_and_notMem_frontier_vietorisBasic_real :
    ∃ K : NonemptyCompacts ℝ,
      K ∉ frontier (vietorisBasic ![Set.Ioo (0 : ℝ) 2, Set.Ioo 0 1]) ∧
        ∃ a ∈ (K : Set ℝ), ∃ j : Fin 2,
          a ∈ frontier (![Set.Ioo (0 : ℝ) 2, Set.Ioo 0 1] j) := by
  let K : NonemptyCompacts ℝ := ⟨⟨{(1 / 2 : ℝ), 1}, by simp⟩, ⟨1 / 2, by simp⟩⟩
  refine ⟨K, ?_, 1, by simp [K], 1, ?_⟩
  · have hK_in : K ∈ vietorisBasic ![Set.Ioo (0 : ℝ) 2, Set.Ioo 0 1] := by
      refine mem_vietorisBasic_iff.mpr ⟨?_, fun j ↦ ?_⟩
      · rintro x (rfl | rfl)
        · exact mem_iUnion.mpr ⟨0, by norm_num⟩
        · exact mem_iUnion.mpr ⟨0, by norm_num⟩
      · fin_cases j
        · exact ⟨1 / 2, by simp [K], by norm_num⟩
        · exact ⟨1 / 2, by simp [K], by norm_num⟩
    have h_open : IsOpen (vietorisBasic ![Set.Ioo (0 : ℝ) 2, Set.Ioo 0 1]) :=
      isOpen_vietorisBasic (Fin.forall_fin_two.mpr ⟨isOpen_Ioo, isOpen_Ioo⟩)
    rw [h_open.frontier_eq]
    exact fun h ↦ h.2 hK_in
  · simp [frontier_Ioo (zero_lt_one' ℝ)]

end RealWitnesses

end NonemptyCompacts

/-- Negative witness on `Compacts ℝ`: without the containment `U i ⊆ U₀`, the naive split closure
formula `closure (Compacts.vietorisBasicOpen U₀ U) = Compacts.vietorisBasicOpen (closure U₀) ...`
fails. -/
theorem Compacts.closure_vietorisBasicOpen_ne_real :
    closure (Compacts.vietorisBasicOpen (Set.Ioo (0 : ℝ) 1) ![Set.Ioo 1 2]) ≠
      Compacts.vietorisBasicOpen (closure (Set.Ioo (0 : ℝ) 1))
        (fun j ↦ closure (![Set.Ioo (1 : ℝ) 2] j)) := by
  have h_empty : Compacts.vietorisBasicOpen (Set.Ioo (0 : ℝ) 1) ![Set.Ioo 1 2] = ∅ := by
    ext K
    simp only [Compacts.mem_vietorisBasicOpen_iff, mem_empty_iff_false, iff_false, not_and]
    intro hsub h_hit
    obtain ⟨x, hxK, hx12⟩ := h_hit 0
    have hx01 := hsub hxK
    linarith [hx01.2, hx12.1]
  rw [h_empty, closure_empty]
  intro h_eq
  have h_mem : ({(1 : ℝ)} : Compacts ℝ) ∈
      Compacts.vietorisBasicOpen (closure (Set.Ioo (0 : ℝ) 1))
        (fun j ↦ closure (![Set.Ioo (1 : ℝ) 2] j)) := by
    rw [Compacts.mem_vietorisBasicOpen_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · simp [closure_Ioo (zero_ne_one' ℝ)]
    · fin_cases j
      exact ⟨1, rfl, by simp [closure_Ioo (show (1 : ℝ) ≠ 2 by norm_num)]⟩
  rw [← h_eq] at h_mem
  exact h_mem

end TopologicalSpace
