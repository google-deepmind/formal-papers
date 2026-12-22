module

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.Optimization.Combinatorial.Submodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Submodular Information Measures and Conditional Mutual Information

Submodular conditional mutual information, submodular mutual information, chain rules,
nonnegativity and monotonicity under submodularity, combinatorial data-processing inequalities,
weighted and unweighted set-cover representations, capped cardinality rank functions, and the
equivalence between `InformationTheory.IsPolymatroidRank` and `IsPolymatroidFn`.

## Main definitions

* `PaperLib.InformationTheory.submodCondMutualInfo`,
  `PaperLib.InformationTheory.submodMutualInfo`: submodular conditional and unconditional mutual
  information for set functions `Finset E → K`.
* `PaperLib.InformationTheory.setCoverFn`, `PaperLib.InformationTheory.cardSetCoverFn`,
  `PaperLib.InformationTheory.cappedCardFn`: weighted and unweighted set-cover rank functions and
  capped cardinality rank functions.

## Main results

* `PaperLib.InformationTheory.submodMutualInfo_union_right_sub`,
  `PaperLib.InformationTheory.submodCondMutualInfo_nonneg_of_disjoint`,
  `PaperLib.InformationTheory.submodCondMutualInfo_nonneg`,
  `PaperLib.InformationTheory.submodMutualInfo_le_of_cond_eq_zero`,
  `PaperLib.InformationTheory.submodMutualInfo_le_of_cond_eq_zero_of_disjoint`: chain rule,
  nonnegativity, monotonicity, and combinatorial data-processing inequalities.
* `PaperLib.InformationTheory.isPolymatroidFn_setCoverFn`,
  `PaperLib.InformationTheory.submodMutualInfo_setCoverFn`,
  `PaperLib.InformationTheory.submodCondMutualInfo_setCoverFn`,
  `PaperLib.InformationTheory.isPolymatroidFn_cardSetCoverFn`,
  `PaperLib.InformationTheory.isPolymatroidFn_cappedCardFn`: polymatroid properties and
  closed-form mutual information formulas for set-cover and capped-cardinality functions.
* `PaperLib.InformationTheory.IsPolymatroidRank.isPolymatroidFn`,
  `PaperLib.InformationTheory.isPolymatroidRank_iff_isPolymatroidFn`: equivalence between real
  polymatroid rank functions and general polymatroid functions.

## References

* S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Elsevier, 2005,
  doi:10.1016/s0167-5060(05)x8001-3.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* T. S. Han, *Nonnegative entropy measures of multivariate symmetric correlations*, Inform. and
  Control **36** (1978), 133–156, doi:10.1016/s0019-9958(78)90275-9.
* Himanshu Asnani, Jeff Bilmes, Rishabh Iyer, *Independence Properties of Generalized Submodular
  Information Measures*, arXiv:2108.03154 (2021) (source licensed under CC BY 4.0).
-/

public section

open _root_.InformationTheory

namespace PaperLib.InformationTheory

/-! ### Submodular conditional and unconditional mutual information -/

section MutualInfoGroup

variable {E K : Type*} [DecidableEq E] [AddCommGroup K]

/-- The *submodular conditional mutual information* of finite subsets `A` and `B` given `C`
with respect to a set function `f : Finset E → K`, defined via contraction as
`contractSetFn f C A + contractSetFn f C B - contractSetFn f C (A ∪ B)`. -/
@[expose] def submodCondMutualInfo (f : Finset E → K) (A B C : Finset E) : K :=
  contractSetFn f C A + contractSetFn f C B - contractSetFn f C (A ∪ B)

/-- Definitional formula for `submodCondMutualInfo`. -/
theorem submodCondMutualInfo_def (f : Finset E → K) (A B C : Finset E) :
    submodCondMutualInfo f A B C =
      contractSetFn f C A + contractSetFn f C B - contractSetFn f C (A ∪ B) := rfl

/-- Expanded expression for submodular conditional mutual information:
`submodCondMutualInfo f A B C = f (A ∪ C) + f (B ∪ C) - f (A ∪ B ∪ C) - f C`. -/
theorem submodCondMutualInfo_eq (f : Finset E → K) (A B C : Finset E) :
    submodCondMutualInfo f A B C = f (A ∪ C) + f (B ∪ C) - f (A ∪ B ∪ C) - f C := by
  rw [submodCondMutualInfo_def, contractSetFn_def, contractSetFn_def, contractSetFn_def]
  abel

/-- Symmetry of submodular conditional mutual information in its first two arguments:
`submodCondMutualInfo f A B C = submodCondMutualInfo f B A C`. -/
theorem submodCondMutualInfo_comm (f : Finset E → K) (A B C : Finset E) :
    submodCondMutualInfo f A B C = submodCondMutualInfo f B A C := by
  rw [submodCondMutualInfo_def, submodCondMutualInfo_def, Finset.union_comm A B,
    add_comm (contractSetFn f C A)]

/-- Conditioning a contracted set function `contractSetFn f C` by `D` coincides with conditioning
`f` by `D ∪ C`. -/
theorem submodCondMutualInfo_contractSetFn (f : Finset E → K) (C A B D : Finset E) :
    submodCondMutualInfo (contractSetFn f C) A B D = submodCondMutualInfo f A B (D ∪ C) := by
  simp only [submodCondMutualInfo_def, contractSetFn_contractSetFn]

/-- Submodular conditional mutual information with `∅` on the left vanishes. -/
@[simp, grind =] theorem submodCondMutualInfo_empty_left (f : Finset E → K) (B C : Finset E) :
    submodCondMutualInfo f ∅ B C = 0 := by
  rw [submodCondMutualInfo_def, contractSetFn_empty_right, Finset.empty_union, zero_add, sub_self]

/-- Submodular conditional mutual information with `∅` on the right vanishes. -/
@[simp, grind =] theorem submodCondMutualInfo_empty_right (f : Finset E → K) (A C : Finset E) :
    submodCondMutualInfo f A ∅ C = 0 := by
  rw [submodCondMutualInfo_def, contractSetFn_empty_right, Finset.union_empty, add_zero, sub_self]

/-- If `A ⊆ B`, then the conditional mutual information of `A` and `C` given `B` vanishes. -/
theorem submodCondMutualInfo_eq_zero_of_subset_left (f : Finset E → K) {A B C : Finset E}
    (hAB : A ⊆ B) : submodCondMutualInfo f A C B = 0 := by
  rw [submodCondMutualInfo_def, contractSetFn_of_subset f hAB, contractSetFn_def, contractSetFn_def,
    Finset.union_assoc, Finset.union_eq_right.mpr (hAB.trans Finset.subset_union_right),
    zero_add, sub_self]

/-- If `C ⊆ B`, then the conditional mutual information of `A` and `C` given `B` vanishes. -/
theorem submodCondMutualInfo_eq_zero_of_subset_right (f : Finset E → K) {A B C : Finset E}
    (hCB : C ⊆ B) : submodCondMutualInfo f A C B = 0 := by
  rw [submodCondMutualInfo_comm, submodCondMutualInfo_eq_zero_of_subset_left f hCB]

/-- The *submodular mutual information* of finite subsets `A` and `B` with respect to a set
function `f : Finset E → K`, defined as `submodCondMutualInfo f A B ∅`. -/
@[expose] def submodMutualInfo (f : Finset E → K) (A B : Finset E) : K :=
  submodCondMutualInfo f A B ∅

/-- Definitional formula for `submodMutualInfo`. -/
theorem submodMutualInfo_def (f : Finset E → K) (A B : Finset E) :
    submodMutualInfo f A B = submodCondMutualInfo f A B ∅ := rfl

/-- Symmetry of submodular mutual information:
`submodMutualInfo f A B = submodMutualInfo f B A`. -/
theorem submodMutualInfo_comm (f : Finset E → K) (A B : Finset E) :
    submodMutualInfo f A B = submodMutualInfo f B A :=
  submodCondMutualInfo_comm f A B ∅

/-- Submodular mutual information with `∅` on the left vanishes. -/
@[simp, grind =] theorem submodMutualInfo_empty_left (f : Finset E → K) (B : Finset E) :
    submodMutualInfo f ∅ B = 0 :=
  submodCondMutualInfo_empty_left f B ∅

/-- Submodular mutual information with `∅` on the right vanishes. -/
@[simp, grind =] theorem submodMutualInfo_empty_right (f : Finset E → K) (A : Finset E) :
    submodMutualInfo f A ∅ = 0 :=
  submodCondMutualInfo_empty_right f A ∅

/-- For any normalized set function (`f ∅ = 0`),
`submodMutualInfo f A B = f A + f B - f (A ∪ B)`. -/
theorem submodMutualInfo_eq_of_map_empty {f : Finset E → K} (hf : f ∅ = 0) (A B : Finset E) :
    submodMutualInfo f A B = f A + f B - f (A ∪ B) := by
  rw [submodMutualInfo_def, submodCondMutualInfo_eq, Finset.union_empty, Finset.union_empty,
    Finset.union_empty, hf, sub_zero]

/-- For any normalized set function (`f ∅ = 0`),
`submodMutualInfo f A B = f A - contractSetFn f B A`. -/
theorem submodMutualInfo_eq_sub_contractSetFn {f : Finset E → K} (hf : f ∅ = 0) (A B : Finset E) :
    submodMutualInfo f A B = f A - contractSetFn f B A := by
  rw [submodMutualInfo_eq_of_map_empty hf, contractSetFn_def]
  abel

/-- **Chain rule for submodular mutual information**:
`submodMutualInfo f A (B ∪ C) - submodMutualInfo f A B = submodCondMutualInfo f A C B`. -/
theorem submodMutualInfo_union_right_sub (f : Finset E → K) (A B C : Finset E) :
    submodMutualInfo f A (B ∪ C) - submodMutualInfo f A B = submodCondMutualInfo f A C B := by
  rw [submodMutualInfo_def, submodMutualInfo_def, submodCondMutualInfo_eq,
    submodCondMutualInfo_eq, submodCondMutualInfo_eq]
  simp only [Finset.union_empty]
  rw [Finset.union_comm B C, ← Finset.union_assoc A C B]
  abel

/-- If `submodCondMutualInfo f A C B = 0`, then adjoining `C` to `B` leaves mutual information
with `A` unchanged: `submodMutualInfo f A (B ∪ C) = submodMutualInfo f A B`. -/
theorem submodMutualInfo_union_right_eq_of_cond_eq_zero {f : Finset E → K} {A B C : Finset E}
    (h : submodCondMutualInfo f A C B = 0) :
    submodMutualInfo f A (B ∪ C) = submodMutualInfo f A B :=
  sub_eq_zero.mp ((submodMutualInfo_union_right_sub f A B C).trans h)

/-- Conditional mutual information vanishes if and only if adjoining the target set leaves
unconditional mutual information unchanged:
`submodCondMutualInfo f A C B = 0 ↔ submodMutualInfo f A (B ∪ C) = submodMutualInfo f A B`. -/
theorem submodCondMutualInfo_eq_zero_iff (f : Finset E → K) (A B C : Finset E) :
    submodCondMutualInfo f A C B = 0 ↔ submodMutualInfo f A (B ∪ C) = submodMutualInfo f A B := by
  rw [← submodMutualInfo_union_right_sub, sub_eq_zero, eq_comm]

end MutualInfoGroup

/-! ### Nonnegativity, monotonicity, and combinatorial data-processing inequalities -/

section MutualInfoOrder

variable {E K : Type*} [DecidableEq E] [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]

private lemma sub_le_submodCondMutualInfo {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (A B C : Finset E) :
    f ((A ∩ B) ∪ C) - f C ≤ submodCondMutualInfo f A B C := by
  have hsub := hf.apply (A ∪ C) (B ∪ C)
  change f ((A ∪ C) ∪ (B ∪ C)) + f ((A ∪ C) ∩ (B ∪ C)) ≤ f (A ∪ C) + f (B ∪ C) at hsub
  rw [← Finset.union_union_distrib_right A B C, ← Finset.inter_union_distrib_right A B C] at hsub
  rw [submodCondMutualInfo_eq]
  exact sub_le_sub_right (le_sub_iff_add_le.mpr ((add_comm _ _).trans_le hsub)) (f C)

/-- For any submodular function `f` and disjoint subsets `A` and `B`,
`0 ≤ submodCondMutualInfo f A B C`. -/
theorem submodCondMutualInfo_nonneg_of_disjoint {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    {A B : Finset E} (hAB : Disjoint A B) (C : Finset E) :
    0 ≤ submodCondMutualInfo f A B C := by
  have h := sub_le_submodCondMutualInfo hf A B C
  rwa [Finset.disjoint_iff_inter_eq_empty.mp hAB, Finset.empty_union, sub_self] at h

/-- For any monotone submodular function `f`, `0 ≤ submodCondMutualInfo f A B C` for all
finite subsets `A`, `B`, `C`. -/
theorem submodCondMutualInfo_nonneg {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (hmono : Monotone f) (A B C : Finset E) :
    0 ≤ submodCondMutualInfo f A B C :=
  (sub_nonneg.mpr (hmono Finset.subset_union_right)).trans
    (sub_le_submodCondMutualInfo hf A B C)

/-- For any submodular function `f` and disjoint subsets `A` and `B`,
`0 ≤ submodMutualInfo f A B`. -/
theorem submodMutualInfo_nonneg_of_disjoint {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    {A B : Finset E} (hAB : Disjoint A B) :
    0 ≤ submodMutualInfo f A B :=
  submodCondMutualInfo_nonneg_of_disjoint hf hAB ∅

/-- For any monotone submodular function `f`, `0 ≤ submodMutualInfo f A B` for all finite subsets
`A` and `B`. -/
theorem submodMutualInfo_nonneg {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (hmono : Monotone f) (A B : Finset E) :
    0 ≤ submodMutualInfo f A B :=
  submodCondMutualInfo_nonneg hf hmono A B ∅

/-- Disjoint target monotonicity of submodular mutual information: if `f` is submodular and
`Disjoint A B`, then `submodMutualInfo f A C ≤ submodMutualInfo f A (B ∪ C)`. -/
theorem submodMutualInfo_le_union_right_of_disjoint {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    {A B : Finset E} (hAB : Disjoint A B) (C : Finset E) :
    submodMutualInfo f A C ≤ submodMutualInfo f A (B ∪ C) := by
  rw [Finset.union_comm B C, ← sub_nonneg, submodMutualInfo_union_right_sub]
  exact submodCondMutualInfo_nonneg_of_disjoint hf hAB C

/-- Monotonicity of submodular mutual information under target enlargement: if `f` is monotone
and submodular, then `submodMutualInfo f A C ≤ submodMutualInfo f A (B ∪ C)`. -/
theorem submodMutualInfo_le_union_right {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (hmono : Monotone f) (A B C : Finset E) :
    submodMutualInfo f A C ≤ submodMutualInfo f A (B ∪ C) := by
  rw [Finset.union_comm B C, ← sub_nonneg, submodMutualInfo_union_right_sub]
  exact submodCondMutualInfo_nonneg hf hmono A B C

/-- **Combinatorial Data-Processing Inequality**: if `f` is monotone and submodular and
`submodCondMutualInfo f A C B = 0`, then `submodMutualInfo f A C ≤ submodMutualInfo f A B` and
`submodMutualInfo f A C ≤ submodMutualInfo f C B`. -/
theorem submodMutualInfo_le_of_cond_eq_zero {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    (hmono : Monotone f) {A B C : Finset E} (h : submodCondMutualInfo f A C B = 0) :
    submodMutualInfo f A C ≤ submodMutualInfo f A B ∧
      submodMutualInfo f A C ≤ submodMutualInfo f C B := by
  refine ⟨(submodMutualInfo_le_union_right hf hmono A B C).trans_eq
      (submodMutualInfo_union_right_eq_of_cond_eq_zero h), ?_⟩
  rw [submodMutualInfo_comm f A C]
  exact (submodMutualInfo_le_union_right hf hmono C B A).trans_eq
    (submodMutualInfo_union_right_eq_of_cond_eq_zero ((submodCondMutualInfo_comm f C A B).trans h))

/-- **Disjoint Combinatorial Data-Processing Inequality**: if `f` is submodular, `Disjoint A B`,
`Disjoint C B`, and `submodCondMutualInfo f A C B = 0`, then
`submodMutualInfo f A C ≤ submodMutualInfo f A B` and
`submodMutualInfo f A C ≤ submodMutualInfo f C B`. -/
theorem submodMutualInfo_le_of_cond_eq_zero_of_disjoint {f : Finset E → K}
    (hf : TauCeti.IsSubmodular f) {A B C : Finset E} (hAB : Disjoint A B) (hCB : Disjoint C B)
    (h : submodCondMutualInfo f A C B = 0) :
    submodMutualInfo f A C ≤ submodMutualInfo f A B ∧
      submodMutualInfo f A C ≤ submodMutualInfo f C B := by
  refine ⟨(submodMutualInfo_le_union_right_of_disjoint hf hAB C).trans_eq
      (submodMutualInfo_union_right_eq_of_cond_eq_zero h), ?_⟩
  rw [submodMutualInfo_comm f A C]
  exact (submodMutualInfo_le_union_right_of_disjoint hf hCB A).trans_eq
    (submodMutualInfo_union_right_eq_of_cond_eq_zero ((submodCondMutualInfo_comm f C A B).trans h))

end MutualInfoOrder

/-! ### Weighted and unweighted set-cover representations, capped cardinality, and bridge -/

section SetCoverAndExamples

/-- The *weighted set-cover function* `S ↦ ∑ u ∈ S.biUnion γ, w u` associated with a set family
`γ : E → Finset U` and weight function `w : U → K`. -/
@[expose] def setCoverFn {E U K : Type*} [DecidableEq U] [AddCommMonoid K] (γ : E → Finset U)
    (w : U → K) (S : Finset E) : K :=
  ∑ u ∈ S.biUnion γ, w u

/-- Definitional formula for `setCoverFn`. -/
theorem setCoverFn_def {E U K : Type*} [DecidableEq U] [AddCommMonoid K] (γ : E → Finset U)
    (w : U → K) (S : Finset E) :
    setCoverFn γ w S = ∑ u ∈ S.biUnion γ, w u := rfl

/-- Evaluating a weighted set-cover function on `∅` yields `0`. -/
@[simp, grind =] theorem setCoverFn_empty {E U K : Type*} [DecidableEq U] [AddCommMonoid K]
    (γ : E → Finset U) (w : U → K) :
    setCoverFn γ w ∅ = 0 := by
  rw [setCoverFn_def, Finset.biUnion_empty, Finset.sum_empty]

/-- Any weighted set-cover function with nonnegative weights `∀ u, 0 ≤ w u` is submodular. -/
theorem isSubmodular_setCoverFn {E U K : Type*} [DecidableEq E] [DecidableEq U] [AddCommMonoid K]
    [PartialOrder K] [IsOrderedAddMonoid K] (γ : E → Finset U) {w : U → K}
    (hw : ∀ u, 0 ≤ w u) :
    TauCeti.IsSubmodular (setCoverFn γ w) := by
  rw [TauCeti.isSubmodular_def]
  intro S T
  change setCoverFn γ w (S ∪ T) + setCoverFn γ w (S ∩ T) ≤ setCoverFn γ w S + setCoverFn γ w T
  rw [setCoverFn_def, setCoverFn_def, setCoverFn_def, setCoverFn_def, Finset.union_biUnion]
  have hinter : (S ∩ T).biUnion γ ⊆ S.biUnion γ ∩ T.biUnion γ := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨e, he, hue⟩
    rw [Finset.mem_inter] at he ⊢
    exact ⟨Finset.mem_biUnion.mpr ⟨e, he.1, hue⟩, Finset.mem_biUnion.mpr ⟨e, he.2, hue⟩⟩
  have hle : ∑ u ∈ (S ∩ T).biUnion γ, w u ≤ ∑ u ∈ S.biUnion γ ∩ T.biUnion γ, w u :=
    Finset.sum_le_sum_of_subset_of_nonneg hinter fun u _ _ ↦ hw u
  exact (add_le_add le_rfl hle).trans_eq Finset.sum_union_inter

/-- Any weighted set-cover function with nonnegative weights `∀ u, 0 ≤ w u` is monotone. -/
theorem monotone_setCoverFn {E U K : Type*} [DecidableEq U] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] (γ : E → Finset U) {w : U → K} (hw : ∀ u, 0 ≤ w u) :
    Monotone (setCoverFn γ w) := by
  intro S T hST
  rw [setCoverFn_def, setCoverFn_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_) fun u _ _ ↦ hw u
  rcases Finset.mem_biUnion.mp hu with ⟨e, he, hue⟩
  exact Finset.mem_biUnion.mpr ⟨e, hST he, hue⟩

/-- Any weighted set-cover function with nonnegative weights `∀ u, 0 ≤ w u` is a polymatroid
rank function. -/
theorem isPolymatroidFn_setCoverFn {E U K : Type*} [DecidableEq E] [DecidableEq U]
    [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K] (γ : E → Finset U) {w : U → K}
    (hw : ∀ u, 0 ≤ w u) :
    IsPolymatroidFn (setCoverFn γ w) :=
  ⟨setCoverFn_empty γ w, monotone_setCoverFn γ hw, isSubmodular_setCoverFn γ hw⟩

/-- Closed-form mutual information for weighted set-cover functions:
`submodMutualInfo (setCoverFn γ w) A B = ∑ u ∈ A.biUnion γ ∩ B.biUnion γ, w u`. -/
theorem submodMutualInfo_setCoverFn {E U K : Type*} [DecidableEq E] [DecidableEq U]
    [AddCommGroup K] (γ : E → Finset U) (w : U → K) (A B : Finset E) :
    submodMutualInfo (setCoverFn γ w) A B = ∑ u ∈ A.biUnion γ ∩ B.biUnion γ, w u := by
  rw [submodMutualInfo_eq_of_map_empty (setCoverFn_empty γ w), setCoverFn_def, setCoverFn_def,
    setCoverFn_def, Finset.union_biUnion, ← Finset.sum_union_inter]
  abel

/-- Closed-form conditional mutual information for weighted set-cover functions:
`submodCondMutualInfo (setCoverFn γ w) A C B =`
`∑ u ∈ (A.biUnion γ ∩ C.biUnion γ) \ B.biUnion γ, w u`. -/
theorem submodCondMutualInfo_setCoverFn {E U K : Type*} [DecidableEq E] [DecidableEq U]
    [AddCommGroup K] (γ : E → Finset U) (w : U → K) (A C B : Finset E) :
    submodCondMutualInfo (setCoverFn γ w) A C B =
      ∑ u ∈ (A.biUnion γ ∩ C.biUnion γ) \ B.biUnion γ, w u := by
  rw [← submodMutualInfo_union_right_sub, submodMutualInfo_setCoverFn, submodMutualInfo_setCoverFn,
    Finset.union_biUnion]
  set P := A.biUnion γ
  set Q := B.biUnion γ
  set R := C.biUnion γ
  have hdisj : Disjoint ((P ∩ R) \ Q) (P ∩ Q) :=
    Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      (Finset.mem_sdiff.mp hu1).2 (Finset.mem_inter.mp hu2).2
  have hunion : (P ∩ R) \ Q ∪ P ∩ Q = P ∩ (Q ∪ R) := by
    ext u; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_right]

/-- The *unweighted set-cover rank function* `S ↦ ((S.biUnion γ).card : ℝ)` associated with a set
family `γ : E → Finset U`. -/
@[expose] def cardSetCoverFn {E U : Type*} [DecidableEq U] (γ : E → Finset U) (S : Finset E) : ℝ :=
  ((S.biUnion γ).card : ℝ)

/-- Definitional formula for `cardSetCoverFn`. -/
theorem cardSetCoverFn_def {E U : Type*} [DecidableEq U] (γ : E → Finset U) (S : Finset E) :
    cardSetCoverFn γ S = ((S.biUnion γ).card : ℝ) := rfl

/-- Evaluating an unweighted set-cover rank function on `∅` yields `0`. -/
@[simp, grind =] theorem cardSetCoverFn_empty {E U : Type*} [DecidableEq U] (γ : E → Finset U) :
    cardSetCoverFn γ ∅ = 0 := by
  rw [cardSetCoverFn_def, Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero]

/-- `cardSetCoverFn γ S` coincides with the unit-weight set-cover function
`setCoverFn γ (fun _ ↦ (1 : ℝ)) S`. -/
theorem cardSetCoverFn_eq_setCoverFn {E U : Type*} [DecidableEq U] (γ : E → Finset U)
    (S : Finset E) :
    cardSetCoverFn γ S = setCoverFn γ (fun _ ↦ (1 : ℝ)) S := by
  rw [cardSetCoverFn_def, setCoverFn_def, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma cardSetCoverFn_eq_fun {E U : Type*} [DecidableEq U] (γ : E → Finset U) :
    cardSetCoverFn γ = setCoverFn γ (fun _ ↦ (1 : ℝ)) :=
  funext (cardSetCoverFn_eq_setCoverFn γ)

/-- Every unweighted set-cover rank function `cardSetCoverFn γ` is a real polymatroid rank
function. -/
theorem isPolymatroidFn_cardSetCoverFn {E U : Type*} [DecidableEq E] [DecidableEq U]
    (γ : E → Finset U) :
    IsPolymatroidFn (cardSetCoverFn γ) := by
  rw [cardSetCoverFn_eq_fun]
  exact isPolymatroidFn_setCoverFn γ fun _ ↦ zero_le_one

/-- Closed-form mutual information for unweighted set-cover rank functions:
`submodMutualInfo (cardSetCoverFn γ) A B = ((A.biUnion γ ∩ B.biUnion γ).card : ℝ)`. -/
theorem submodMutualInfo_cardSetCoverFn {E U : Type*} [DecidableEq E] [DecidableEq U]
    (γ : E → Finset U) (A B : Finset E) :
    submodMutualInfo (cardSetCoverFn γ) A B = ((A.biUnion γ ∩ B.biUnion γ).card : ℝ) := by
  rw [cardSetCoverFn_eq_fun, submodMutualInfo_setCoverFn, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Closed-form conditional mutual information for unweighted set-cover rank functions:
`submodCondMutualInfo (cardSetCoverFn γ) A C B =`
`(((A.biUnion γ ∩ C.biUnion γ) \ B.biUnion γ).card : ℝ)`. -/
theorem submodCondMutualInfo_cardSetCoverFn {E U : Type*} [DecidableEq E] [DecidableEq U]
    (γ : E → Finset U) (A C B : Finset E) :
    submodCondMutualInfo (cardSetCoverFn γ) A C B =
      (((A.biUnion γ ∩ C.biUnion γ) \ B.biUnion γ).card : ℝ) := by
  rw [cardSetCoverFn_eq_fun, submodCondMutualInfo_setCoverFn, Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-- The *capped cardinality rank function* `S ↦ (min S.card k : ℝ)` with threshold `k : ℕ`. -/
@[expose] def cappedCardFn {E : Type*} (k : ℕ) (S : Finset E) : ℝ :=
  (min S.card k : ℝ)

/-- Definitional formula for `cappedCardFn`. -/
theorem cappedCardFn_def {E : Type*} (k : ℕ) (S : Finset E) :
    cappedCardFn k S = (min S.card k : ℝ) := rfl

/-- The capped cardinality rank function vanishes on `∅`. -/
@[simp, grind =] theorem cappedCardFn_empty {E : Type*} (k : ℕ) :
    cappedCardFn k (∅ : Finset E) = 0 := by
  rw [cappedCardFn_def, Finset.card_empty, Nat.cast_zero, min_eq_left (Nat.cast_nonneg k)]

/-- For every `k : ℕ`, `cappedCardFn k` is a real polymatroid rank function. -/
theorem isPolymatroidFn_cappedCardFn {E : Type*} [DecidableEq E] (k : ℕ) :
    IsPolymatroidFn (cappedCardFn (E := E) k) := by
  refine ⟨cappedCardFn_empty (E := E) k, fun S T hST ↦ ?_, ?_⟩
  · rw [cappedCardFn_def, cappedCardFn_def]
    exact min_le_min_right (k : ℝ) (Nat.cast_le.mpr (Finset.card_le_card hST))
  · rw [TauCeti.isSubmodular_def]
    intro S T
    change cappedCardFn k (S ∪ T) + cappedCardFn k (S ∩ T) ≤ cappedCardFn k S + cappedCardFn k T
    simp only [cappedCardFn_def, ← Nat.cast_min, ← Nat.cast_add, Nat.cast_le]
    have hcard := Finset.card_union_add_card_inter S T
    have hia : (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    have hib : (S ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
    omega

/-- Any real-valued `IsPolymatroidRank` function is an `IsPolymatroidFn` in the sense of
combinatorial optimization. -/
theorem IsPolymatroidRank.isPolymatroidFn {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    (hf : IsPolymatroidRank f) : IsPolymatroidFn f :=
  ⟨hf.map_empty, hf.mono, (TauCeti.isSubmodular_def f).mpr hf.submodular⟩

/-- Equivalence between `InformationTheory.IsPolymatroidRank` and `IsPolymatroidFn` for real-valued
set functions. -/
theorem isPolymatroidRank_iff_isPolymatroidFn {E : Type*} [DecidableEq E] {f : Finset E → ℝ} :
    IsPolymatroidRank f ↔ IsPolymatroidFn f :=
  ⟨IsPolymatroidRank.isPolymatroidFn, fun hf ↦
    ⟨hf.map_empty, hf.monotone, fun S T ↦ hf.submodular.apply S T⟩⟩

end SetCoverAndExamples

end PaperLib.InformationTheory
