/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.MinimalAddComplement.Defs

/-!
# Symmetries, Affine Invariance, and Difference Criteria for Minimal Additive Complements

This module develops invariance under additive equivalences, singleton and ambient-group
characterizations, single-factor translation and negation invariance, and difference-membership
criteria for exact additive complements (`PaperLib.MinimalAddComplement.IsAddComplement`) and
minimal additive complements (`PaperLib.MinimalAddComplement.IsMinimalAddComplement`) across
additive magmas, additive groups, and additive commutative groups. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.MinimalAddComplement.isAddComplement_image_addEquiv`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_image_addEquiv`: invariance of exact and
  minimal additive complements under additive equivalences `G ≃+ H`.
* `PaperLib.MinimalAddComplement.isAddComplement_singleton_left`,
  `PaperLib.MinimalAddComplement.isAddComplement_singleton_right`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_singleton_left`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_singleton_right`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_univ_left_iff`,
  `PaperLib.MinimalAddComplement.not_isMinimalAddComplement_univ_of_nontrivial`: ambient-group
  and singleton characterizations in additive groups.
* `PaperLib.MinimalAddComplement.isAddComplement_vadd_left`,
  `PaperLib.MinimalAddComplement.isAddComplement_vadd_right`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_vadd_left`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_vadd_right`,
  `PaperLib.MinimalAddComplement.isAddComplement_neg`,
  `PaperLib.MinimalAddComplement.isMinimalAddComplement_neg`: translation and pointwise negation
  invariance in additive commutative groups.
* `PaperLib.MinimalAddComplement.isMinimalAddComplement_iff_forall_exists_sub_mem`,
  `PaperLib.MinimalAddComplement.IsMinimalAddComplement.of_sub_mem`: difference-membership form of
  the unique-sum criterion in additive commutative groups.

## References

* M. B. Nathanson, *Problems in Additive Number Theory, IV: Nets in Groups and Shortest Length
  $g$-Adic Representations*, Int. J. Number Theory **7** (2011), no. 8, 1999–2017,
  doi:10.1142/s1793042111004940.
* Y.-G. Chen and Q.-H. Yang, *On a Problem of Nathanson Related to Minimal Additive Complements*,
  SIAM J. Discrete Math. **26** (2012), no. 4, 1532–1536, doi:10.1137/12087339x.
* S. Z. Kiss, C. Sándor, and Q.-H. Yang, *On minimal additive complements of integers*,
  J. Combin. Theory Ser. A **162** (2019), 344–353, doi:10.1016/j.jcta.2018.11.011.
* M. B. Nathanson, *Additive Number Theory: Inverse Problems and the Geometry of Sumsets*,
  Springer, 1996, doi:10.1007/978-1-4757-3845-2.
* D. J. Grynkiewicz, *Structural Additive Theory*, Springer, 2013,
  doi:10.1007/978-3-319-00416-7.
* Min Tang, Wenjing He, *On a problem of minimal additive complements for not eventually
  periodic $S$-difference sets*, arXiv:2607.27059 (2026) (source licensed under CC BY 4.0).

## Tags

additive combinatorics, additive complement, minimal additive complement, affine invariance
-/

public section

open scoped Pointwise

namespace PaperLib.MinimalAddComplement

/-! ### 1. Additive-equivalence invariance -/

section AddEquiv

variable {G H : Type*} [Add G] [Add H]

/-- Additive equivalences preserve `IsAddComplement`. -/
@[simp]
theorem isAddComplement_image_addEquiv (e : G ≃+ H) (C W : Set G) :
    IsAddComplement (e '' C) (e '' W) ↔ IsAddComplement C W := by
  simp only [isAddComplement_iff]
  constructor
  · intro h g
    obtain ⟨_, ⟨c, hc, rfl⟩, _, ⟨w, hw, rfl⟩, hsum⟩ := h (e g)
    refine ⟨c, hc, w, hw, e.injective ?_⟩
    rwa [map_add]
  · intro h y
    obtain ⟨c, hc, w, hw, hsum⟩ := h (e.symm y)
    refine ⟨e c, Set.mem_image_of_mem e hc, e w, Set.mem_image_of_mem e hw, ?_⟩
    rw [← map_add, hsum, e.apply_symm_apply]

/-- Additive equivalences preserve `IsMinimalAddComplement`. -/
@[simp]
theorem isMinimalAddComplement_image_addEquiv (e : G ≃+ H) (C W : Set G) :
    IsMinimalAddComplement (e '' C) (e '' W) ↔ IsMinimalAddComplement C W := by
  simp only [isMinimalAddComplement_iff_forall_unique_sum, isAddComplement_image_addEquiv]
  refine and_congr_right' ?_
  constructor
  · intro h c hc
    obtain ⟨y, hy⟩ := h (e c) (Set.mem_image_of_mem e hc)
    refine ⟨e.symm y, fun c' hc' w hw hsum ↦ e.injective ?_⟩
    refine hy (e c') (Set.mem_image_of_mem e hc') (e w) (Set.mem_image_of_mem e hw) ?_
    rw [← map_add, hsum, e.apply_symm_apply]
  · rintro h _ ⟨c, hc, rfl⟩
    obtain ⟨g, hg⟩ := h c hc
    refine ⟨e g, ?_⟩
    rintro _ ⟨c', hc', rfl⟩ _ ⟨w, hw, rfl⟩ hsum
    congr 1
    apply hg c' hc' w hw
    apply e.injective
    rwa [map_add]

end AddEquiv

/-! ### 2. Singleton and ambient-group characterizations in additive groups -/

section AddGroup

variable {G : Type*} [AddGroup G]

/-- A singleton `{c}` is an additive complement to `W` in an additive group if and only if
`W = Set.univ`. -/
@[simp]
theorem isAddComplement_singleton_left (c : G) (W : Set G) :
    IsAddComplement ({c} : Set G) W ↔ W = Set.univ := by
  simp only [isAddComplement_iff, Set.eq_univ_iff_forall, Set.mem_singleton_iff]
  refine ⟨fun h g ↦ ?_, fun h g ↦ ⟨c, rfl, -c + g, h _, add_neg_cancel_left c g⟩⟩
  obtain ⟨c', rfl, w, hw, hsum⟩ := h (c + g)
  obtain rfl : w = g := add_left_cancel hsum
  exact hw

/-- A set `C` is an additive complement to a singleton `{w}` in an additive group if and only if
`C = Set.univ`. -/
@[simp]
theorem isAddComplement_singleton_right (C : Set G) (w : G) :
    IsAddComplement C {w} ↔ C = Set.univ := by
  simp only [isAddComplement_iff, Set.eq_univ_iff_forall, Set.mem_singleton_iff]
  refine ⟨fun h g ↦ ?_, fun h g ↦ ⟨g - w, h _, w, rfl, sub_add_cancel g w⟩⟩
  obtain ⟨c, hc, w', rfl, hsum⟩ := h (g + w)
  obtain rfl : c = g := add_right_cancel hsum
  exact hc

/-- A singleton `{c}` is a minimal additive complement to `W` in an additive group if and only if
`W = Set.univ`. -/
@[simp]
theorem isMinimalAddComplement_singleton_left (c : G) (W : Set G) :
    IsMinimalAddComplement ({c} : Set G) W ↔ W = Set.univ := by
  rw [isMinimalAddComplement_iff_forall_diff_singleton, isAddComplement_singleton_left]
  simp

/-- A set `C` is a minimal additive complement to a singleton `{w}` in an additive group if and only
if `C = Set.univ`. -/
@[simp]
theorem isMinimalAddComplement_singleton_right (C : Set G) (w : G) :
    IsMinimalAddComplement C {w} ↔ C = Set.univ := by
  rw [isMinimalAddComplement_iff, isAddComplement_singleton_right]
  refine ⟨fun h ↦ h.1, fun hC ↦ ⟨hC, ?_⟩⟩
  subst hC
  intro C' hC' hC'W
  rw [isAddComplement_singleton_right] at hC'W
  exact hC'.ne hC'W

/-- In an additive group, `Set.univ` is a minimal additive complement to `W` if and only if `W` is
a singleton. -/
theorem isMinimalAddComplement_univ_left_iff {W : Set G} :
    IsMinimalAddComplement (Set.univ : Set G) W ↔ ∃ w : G, W = {w} := by
  constructor
  · intro h
    obtain ⟨w₁, hw₁⟩ := h.nonempty_right
    refine ⟨w₁, Set.Subset.antisymm (fun w₂ hw₂ ↦ ?_) (Set.singleton_subset_iff.mpr hw₁)⟩
    by_contra hw₂_ne
    rw [Set.mem_singleton_iff] at hw₂_ne
    have hss : (Set.univ \ {0} : Set G) ⊂ Set.univ :=
      ⟨Set.sdiff_subset, fun hsub ↦ (hsub (Set.mem_univ 0)).2 rfl⟩
    refine h.not_isAddComplement_of_ssubset hss ?_
    rw [isAddComplement_iff]
    intro g
    by_cases hg : g = w₁
    · refine ⟨g - w₂, ⟨Set.mem_univ _, ?_⟩, w₂, hw₂, sub_add_cancel g w₂⟩
      rw [Set.mem_singleton_iff, sub_eq_zero, hg]
      exact Ne.symm hw₂_ne
    · refine ⟨g - w₁, ⟨Set.mem_univ _, ?_⟩, w₁, hw₁, sub_add_cancel g w₁⟩
      rwa [Set.mem_singleton_iff, sub_eq_zero]
  · rintro ⟨w, rfl⟩
    simp

/-- In an additive group, `Set.univ` is never a minimal additive complement to a nontrivial set `W`
(a set with at least two distinct elements). -/
theorem not_isMinimalAddComplement_univ_of_nontrivial {W : Set G} (hW : W.Nontrivial) :
    ¬ IsMinimalAddComplement (Set.univ : Set G) W := by
  rw [isMinimalAddComplement_univ_left_iff]
  rintro ⟨w, rfl⟩
  exact Set.not_nontrivial_singleton hW

end AddGroup

/-! ### 3. Translation, negation, and difference-membership criteria in abelian groups -/

section AddCommGroup

variable {G : Type*} [AddCommGroup G]

/-- Left translation invariance of `IsAddComplement` in an additive commutative group. -/
@[simp]
theorem isAddComplement_vadd_left (a : G) (C W : Set G) :
    IsAddComplement (a +ᵥ C) W ↔ IsAddComplement C W := by
  simpa only [zero_vadd] using isAddComplement_vadd_iff (a := a) (b := (0 : G)) (C := C) (W := W)

/-- Right translation invariance of `IsAddComplement` in an additive commutative group. -/
@[simp]
theorem isAddComplement_vadd_right (a : G) (C W : Set G) :
    IsAddComplement C (a +ᵥ W) ↔ IsAddComplement C W := by
  simpa only [zero_vadd] using isAddComplement_vadd_iff (a := (0 : G)) (b := a) (C := C) (W := W)

/-- Left translation invariance of `IsMinimalAddComplement` in an additive commutative group. -/
@[simp]
theorem isMinimalAddComplement_vadd_left (a : G) (C W : Set G) :
    IsMinimalAddComplement (a +ᵥ C) W ↔ IsMinimalAddComplement C W := by
  simpa only [zero_vadd] using
    isMinimalAddComplement_vadd_iff (a := a) (b := (0 : G)) (C := C) (W := W)

/-- Right translation invariance of `IsMinimalAddComplement` in an additive commutative group. -/
@[simp]
theorem isMinimalAddComplement_vadd_right (a : G) (C W : Set G) :
    IsMinimalAddComplement C (a +ᵥ W) ↔ IsMinimalAddComplement C W := by
  simpa only [zero_vadd] using
    isMinimalAddComplement_vadd_iff (a := (0 : G)) (b := a) (C := C) (W := W)

/-- Pointwise negation invariance of `IsAddComplement` in an additive commutative group. -/
@[simp]
theorem isAddComplement_neg (C W : Set G) :
    IsAddComplement (-C) (-W) ↔ IsAddComplement C W :=
  isAddComplement_neg_iff

/-- Pointwise negation invariance of `IsMinimalAddComplement` in an additive commutative group.
-/
@[simp]
theorem isMinimalAddComplement_neg (C W : Set G) :
    IsMinimalAddComplement (-C) (-W) ↔ IsMinimalAddComplement C W :=
  isMinimalAddComplement_neg_iff

/-- Difference-membership form of the unique-sum criterion in an additive commutative group. -/
theorem isMinimalAddComplement_iff_forall_exists_sub_mem {C W : Set G} :
    IsMinimalAddComplement C W ↔
      IsAddComplement C W ∧ ∀ c ∈ C, ∃ g : G, g - c ∈ W ∧ ∀ c' ∈ C, c' ≠ c → g - c' ∉ W := by
  rw [isMinimalAddComplement_iff_forall_unique_sum]
  refine and_congr_right fun hCW ↦ forall₂_congr fun c hc ↦ exists_congr fun g ↦ ?_
  constructor
  · intro huniq
    obtain ⟨c₀, hc₀, w₀, hw₀, hsum⟩ := hCW.exists_add_eq g
    obtain rfl : c₀ = c := huniq c₀ hc₀ w₀ hw₀ hsum
    refine ⟨by simpa [← hsum, add_sub_cancel_left] using hw₀, fun c' hc' hne hmem ↦ hne ?_⟩
    exact huniq c' hc' (g - c') hmem (add_sub_cancel c' g)
  · rintro ⟨_, hmiss⟩ c' hc' w hw rfl
    by_contra hne
    exact hmiss c' hc' hne (by simpa [add_sub_cancel_left] using hw)

/-- Sufficient condition for `IsMinimalAddComplement C W` in an additive commutative group from
difference-membership uniqueness. -/
theorem IsMinimalAddComplement.of_sub_mem {C W : Set G} (hCW : IsAddComplement C W)
    (huniq : ∀ c ∈ C, ∃ g : G, ∀ c' ∈ C, g - c' ∈ W → c' = c) :
    IsMinimalAddComplement C W :=
  IsMinimalAddComplement.of_unique_sum hCW fun c hc ↦ by
    obtain ⟨g, hg⟩ := huniq c hc
    exact ⟨g, fun c' hc' w hw hsum ↦ hg c' hc' (by simpa [← hsum, add_sub_cancel_left] using hw)⟩

end AddCommGroup

end PaperLib.MinimalAddComplement
