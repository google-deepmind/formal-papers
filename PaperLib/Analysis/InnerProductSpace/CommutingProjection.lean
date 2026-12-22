module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev

/-!
# Commuting Orthogonal Projections and the Artstein--Ball--Barthe--Naor Inequality

This module develops the Boolean atom-projection calculus for finite commuting families of
idempotent continuous linear operators and symmetric orthogonal projections on real or complex
inner product spaces, together with the Artstein--Ball--Barthe--Naor projection norm inequality
and its specialization to coordinate-expectation projections on weighted finite product spaces.

## Main declarations

* `ContinuousLinearMap.subsetProd`: finite product of a pairwise commuting family of continuous
  linear endomorphisms over a `Finset`.
* `ContinuousLinearMap.atomProj`: Boolean atom projection
  `∏ i ∈ s, (if i ∈ A then T i else 1 - T i)` associated with a pairwise commuting family `T`,
  ambient finite index set `s`, and active subset `A`.
* `ContinuousLinearMap.atomProj_eq_subsetProd_mul`,
  `ContinuousLinearMap.isIdempotentElem_atomProj`,
  `ContinuousLinearMap.mul_atomProj_of_mem`, `ContinuousLinearMap.mul_atomProj_of_notMem`,
  `ContinuousLinearMap.subsetProd_mul_atomProj_of_subset`,
  `ContinuousLinearMap.atomProj_mul_atomProj_of_ne`,
  `ContinuousLinearMap.sum_atomProj_powerset`, `ContinuousLinearMap.sum_atomProj_univ`:
  Boolean algebra, mutual annihilation, and partition-of-unity identities for commuting
  idempotents.
* `ContinuousLinearMap.isSymmetric_atomProj`,
  `ContinuousLinearMap.isSymmetricProjection_atomProj`,
  `ContinuousLinearMap.inner_atomProj_eq_zero_of_ne`,
  `ContinuousLinearMap.norm_sq_eq_sum_atomProj_norm_sq`,
  `ContinuousLinearMap.norm_sq_eq_sum_atomProj_univ_norm_sq`:
  symmetry, pairwise orthogonality, and Pythagorean norm-squared decomposition in an inner
  product space.
* `ContinuousLinearMap.norm_sum_sq_le_mul_sum_norm_sq_of_atomProj_eq_zero`,
  `ContinuousLinearMap.norm_sum_sq_le_mul_sum_norm_sq_of_subsetProd_eq_zero`:
  degree-truncated ANOVA / level-`m` norm-squared bounds for commuting symmetric projections.
* `ContinuousLinearMap.norm_sum_sq_le_card_sub_one_mul_sum_norm_sq`,
  `ContinuousLinearMap.norm_sum_apply_sq_le_card_sub_one_mul_sum_norm_apply_sq`,
  `ContinuousLinearMap.norm_sum_apply_sq_le_card_sub_one_mul_sum_norm_sq`,
  `ContinuousLinearMap.norm_sum_sq_le_fintype_card_sub_one_mul_sum_norm_sq`,
  `ContinuousLinearMap.norm_sum_sq_le_fintype_card_sub_one_mul_sum_norm_sq_of_erase`,
  `ContinuousLinearMap.norm_add_three_sq_le_two_mul`,
  `ContinuousLinearMap.norm_apply_add_three_sq_le_two_mul`:
  the Artstein--Ball--Barthe--Naor projection norm inequality and its `n = 3` specialization.
* `ContinuousLinearMap.coordAvgProj`, `ContinuousLinearMap.weightedEmbed`,
  `ContinuousLinearMap.isSymmetric_coordAvgProj`,
  `ContinuousLinearMap.isIdempotentElem_coordAvgProj`,
  `ContinuousLinearMap.commute_coordAvgProj`,
  `ContinuousLinearMap.sum_prod_weight_sq_sum_le_of_coordAvg`,
  `ContinuousLinearMap.sum_prod_weight_sq_sum_le`:
  conjugated coordinate-expectation projections on `EuclideanSpace ℝ (∀ i, α i)` and the
  weighted finite product-space Artstein--Ball--Barthe--Naor inequality.
* `ContinuousLinearMap.exists_commuting_proj_eq_sharp`,
  `ContinuousLinearMap.exists_commuting_proj_not_le_without_vanishing`,
  `ContinuousLinearMap.exists_commuting_proj_not_le_without_fixed`:
  nontrivial equality-sharpness and hypothesis-necessity witnesses on `EuclideanSpace ℝ (Fin n)`.

## References

* Keith M. Ball, Barnabás Gárgyán, *On the discrete Fisher information*, arXiv:2610.19076 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### Algebraic calculus for commuting idempotent endomorphisms -/

section MonoidAlgebra

variable {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- Finite product `∏ i ∈ s, T i` of a pairwise commuting family `T : ι → E →L[𝕜] E` of
continuous linear endomorphisms. -/
def subsetProd (T : ι → E →L[𝕜] E) (hcomm : ∀ i j, Commute (T i) (T j)) (s : Finset ι) :
    E →L[𝕜] E :=
  s.noncommProd T fun i _ j _ _ ↦ hcomm i j

theorem subsetProd_def (T : ι → E →L[𝕜] E) (hcomm : ∀ i j, Commute (T i) (T j)) (s : Finset ι) :
    subsetProd T hcomm s = s.noncommProd T fun i _ j _ _ ↦ hcomm i j :=
  rfl

@[simp]
theorem subsetProd_empty (T : ι → E →L[𝕜] E) (hcomm : ∀ i j, Commute (T i) (T j)) :
    subsetProd T hcomm ∅ = 1 :=
  rfl

@[simp]
theorem subsetProd_singleton (T : ι → E →L[𝕜] E) (hcomm : ∀ i j, Commute (T i) (T j)) (a : ι) :
    subsetProd T hcomm {a} = T a :=
  Finset.noncommProd_singleton a T

theorem subsetProd_cons (T : ι → E →L[𝕜] E) (hcomm : ∀ i j, Commute (T i) (T j))
    (s : Finset ι) (a : ι) (ha : a ∉ s) :
    subsetProd T hcomm (s.cons a ha) = T a * subsetProd T hcomm s :=
  Finset.noncommProd_cons s a T ha _

theorem subsetProd_insert [DecidableEq ι] (T : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Commute (T i) (T j)) (s : Finset ι) {a : ι} (ha : a ∉ s) :
    subsetProd T hcomm (insert a s) = T a * subsetProd T hcomm s :=
  Finset.noncommProd_insert_of_notMem s a T _ ha

theorem mul_subsetProd_erase [DecidableEq ι] (T : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Commute (T i) (T j)) (s : Finset ι) {a : ι} (ha : a ∈ s) :
    T a * subsetProd T hcomm (s.erase a) = subsetProd T hcomm s :=
  Finset.mul_noncommProd_erase s ha T _

theorem subsetProd_erase_mul [DecidableEq ι] (T : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Commute (T i) (T j)) (s : Finset ι) {a : ι} (ha : a ∈ s) :
    subsetProd T hcomm (s.erase a) * T a = subsetProd T hcomm s :=
  Finset.noncommProd_erase_mul s ha T _

theorem subsetProd_union_of_disjoint [DecidableEq ι] (T : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Commute (T i) (T j)) {s t : Finset ι} (h : Disjoint s t) :
    subsetProd T hcomm (s ∪ t) = subsetProd T hcomm s * subsetProd T hcomm t :=
  Finset.noncommProd_union_of_disjoint h T _

/-- Any endomorphism commuting with each `T i` (`i ∈ s`) commutes with `subsetProd T hcomm s`. -/
theorem commute_subsetProd {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s : Finset ι} {S : E →L[𝕜] E} (hS : ∀ i ∈ s, Commute S (T i)) :
    Commute S (subsetProd T hcomm s) :=
  Finset.noncommProd_commute s T _ S hS

/-- Each member `T k` commutes with every subset product `subsetProd T hcomm s`. -/
theorem commute_subsetProd_right {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    (s : Finset ι) (k : ι) :
    Commute (T k) (subsetProd T hcomm s) :=
  commute_subsetProd hcomm fun i _ ↦ hcomm k i

/-- Any two subset products of a pairwise commuting family commute. -/
theorem commute_subsetProd_subsetProd {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    (s t : Finset ι) :
    Commute (subsetProd T hcomm s) (subsetProd T hcomm t) :=
  commute_subsetProd hcomm fun i _ ↦ (commute_subsetProd_right hcomm s i).symm

/-- A finite product of pairwise commuting idempotent endomorphisms is idempotent. -/
theorem isIdempotentElem_subsetProd {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s : Finset ι} (hidem : ∀ i ∈ s, IsIdempotentElem (T i)) :
    IsIdempotentElem (subsetProd T hcomm s) := by
  induction s using Finset.cons_induction with
  | empty => exact IsIdempotentElem.one
  | cons a s ha ih =>
    rw [subsetProd_cons]
    refine (hidem a (Finset.mem_cons_self a s)).mul_of_commute
      (commute_subsetProd_right hcomm s a)
      (ih fun i hi ↦ hidem i (Finset.mem_cons_of_mem hi))

/-- Left-multiplying `subsetProd T hcomm s` by an idempotent factor `T a` with `a ∈ s` leaves
the product unchanged. -/
theorem mul_subsetProd_of_mem {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s : Finset ι} {a : ι} (ha : a ∈ s) (hidem : IsIdempotentElem (T a)) :
    T a * subsetProd T hcomm s = subsetProd T hcomm s := by
  classical
  rw [← mul_subsetProd_erase T hcomm s ha, ← mul_assoc, hidem.eq]

end MonoidAlgebra

section RingAlgebra

variable {𝕜 E ι : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

private lemma commute_one_sub_right {a b : E →L[𝕜] E} (h : Commute a b) :
    Commute a (1 - b) :=
  (Commute.one_right a).sub_right h

private lemma commute_one_sub_left {a b : E →L[𝕜] E} (h : Commute a b) :
    Commute (1 - a) b :=
  (Commute.one_left b).sub_left h

private lemma commute_one_sub_both {a b : E →L[𝕜] E} (h : Commute a b) :
    Commute (1 - a) (1 - b) :=
  commute_one_sub_left (commute_one_sub_right h)

private lemma commute_ite_one_sub [DecidableEq ι] (T : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Commute (T i) (T j)) (A : Finset ι) (i j : ι) :
    Commute (if i ∈ A then T i else 1 - T i) (if j ∈ A then T j else 1 - T j) := by
  split_ifs
  · exact hcomm i j
  · exact commute_one_sub_right (hcomm i j)
  · exact commute_one_sub_left (hcomm i j)
  · exact commute_one_sub_both (hcomm i j)

/-- Boolean atom projection `∏ i ∈ s, (if i ∈ A then T i else 1 - T i)` associated with a
pairwise commuting family `T : ι → E →L[𝕜] E`, ambient finite index set `s`, and active
subset `A`. -/
noncomputable def atomProj (T : ι → E →L[𝕜] E) (hcomm : ∀ i j, Commute (T i) (T j))
    (s A : Finset ι) : E →L[𝕜] E := by
  classical
  exact s.noncommProd (fun i ↦ if i ∈ A then T i else 1 - T i)
    fun i _ j _ _ ↦ by
      dsimp only [Function.onFun]
      split_ifs
      · exact hcomm i j
      · exact (Commute.one_right _).sub_right (hcomm i j)
      · exact (Commute.one_left _).sub_left (hcomm i j)
      · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hcomm i j))

theorem atomProj_def [DecidableEq ι] (T : ι → E →L[𝕜] E) (hcomm : ∀ i j, Commute (T i) (T j))
    (s A : Finset ι) :
    atomProj T hcomm s A =
      s.noncommProd (fun i ↦ if i ∈ A then T i else 1 - T i)
        fun i _ j _ _ ↦ by
          dsimp only [Function.onFun]
          split_ifs
          · exact hcomm i j
          · exact (Commute.one_right _).sub_right (hcomm i j)
          · exact (Commute.one_left _).sub_left (hcomm i j)
          · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hcomm i j)) := by
  unfold atomProj
  refine Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _
  by_cases hi : i ∈ A <;> simp [hi]

@[simp]
theorem atomProj_empty (T : ι → E →L[𝕜] E) (hcomm : ∀ i j, Commute (T i) (T j)) (A : Finset ι) :
    atomProj T hcomm ∅ A = 1 := by
  classical
  exact (atomProj_def T hcomm ∅ A).trans (Finset.noncommProd_empty _ _)

@[simp]
theorem atomProj_self (T : ι → E →L[𝕜] E) (hcomm : ∀ i j, Commute (T i) (T j)) (s : Finset ι) :
    atomProj T hcomm s s = subsetProd T hcomm s := by
  classical
  rw [atomProj_def, subsetProd_def]
  exact Finset.noncommProd_congr rfl (fun i hi ↦ by simp [hi]) _

/-- For `A ⊆ s`, the Boolean atom `atomProj T hcomm s A` factors as the product of `T i` over
`i ∈ A` times the product of `1 - T j` over `j ∈ s \ A`. -/
theorem atomProj_eq_subsetProd_mul [DecidableEq ι] (T : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Commute (T i) (T j)) {s A : Finset ι} (hAs : A ⊆ s) :
    atomProj T hcomm s A =
      subsetProd T hcomm A *
        subsetProd (fun i ↦ 1 - T i)
          (fun i j ↦ (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hcomm i j)))
          (s \ A) := by
  rw [atomProj_def]
  have hdisj : Disjoint A (s \ A) := Finset.disjoint_sdiff
  have hunion : A ∪ (s \ A) = s := Finset.union_sdiff_of_subset hAs
  calc
    s.noncommProd (fun i ↦ if i ∈ A then T i else 1 - T i) _
      = (A ∪ (s \ A)).noncommProd (fun i ↦ if i ∈ A then T i else 1 - T i)
          (fun i _ j _ _ ↦ commute_ite_one_sub T hcomm A i j) :=
          Finset.noncommProd_congr hunion.symm (fun _ _ ↦ rfl) _
    _ = A.noncommProd (fun i ↦ if i ∈ A then T i else 1 - T i) _ *
          (s \ A).noncommProd (fun i ↦ if i ∈ A then T i else 1 - T i) _ :=
          Finset.noncommProd_union_of_disjoint hdisj _ _
    _ = subsetProd T hcomm A * subsetProd (fun i ↦ 1 - T i) _ (s \ A) := by
          congr 1
          · exact Finset.noncommProd_congr rfl (fun i hi ↦ by simp [hi]) _
          · exact Finset.noncommProd_congr rfl
              (fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]) _

theorem atomProj_insert_of_notMem [DecidableEq ι] (T : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Commute (T i) (T j)) {s A : Finset ι} {a : ι} (has : a ∉ s) (haA : a ∉ A) :
    atomProj T hcomm (insert a s) A = (1 - T a) * atomProj T hcomm s A := by
  rw [atomProj_def, atomProj_def]
  simpa only [haA, ↓reduceIte] using
    Finset.noncommProd_insert_of_notMem s a (fun i ↦ if i ∈ A then T i else 1 - T i)
      (fun i _ j _ _ ↦ commute_ite_one_sub T hcomm A i j) has

theorem atomProj_insert_of_mem [DecidableEq ι] (T : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Commute (T i) (T j)) {s A : Finset ι} {a : ι} (has : a ∉ s) (haA : a ∈ A) :
    atomProj T hcomm (insert a s) A = T a * atomProj T hcomm s A := by
  rw [atomProj_def, atomProj_def]
  simpa only [haA, ↓reduceIte] using
    Finset.noncommProd_insert_of_notMem s a (fun i ↦ if i ∈ A then T i else 1 - T i)
      (fun i _ j _ _ ↦ commute_ite_one_sub T hcomm A i j) has

theorem atomProj_insert_insert [DecidableEq ι] (T : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Commute (T i) (T j)) {s A : Finset ι} {a : ι} (has : a ∉ s) :
    atomProj T hcomm (insert a s) (insert a A) = T a * atomProj T hcomm s A := by
  rw [atomProj_insert_of_mem T hcomm has (Finset.mem_insert_self a A), atomProj_def, atomProj_def]
  congr 1
  refine Finset.noncommProd_congr rfl (fun i hi ↦ ?_) _
  have hne : i ≠ a := fun h ↦ has (h ▸ hi)
  simp [hne]

/-- Any endomorphism commuting with each `T i` (`i ∈ s`) commutes with `atomProj T hcomm s A`. -/
theorem commute_atomProj {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s A : Finset ι} {S : E →L[𝕜] E} (hS : ∀ i ∈ s, Commute S (T i)) :
    Commute S (atomProj T hcomm s A) := by
  classical
  rw [atomProj_def]
  refine Finset.noncommProd_commute s _ _ S fun i hi ↦ ?_
  split_ifs
  · exact hS i hi
  · exact commute_one_sub_right (hS i hi)

/-- Every Boolean atom projection of a commuting idempotent family is idempotent. -/
theorem isIdempotentElem_atomProj {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s : Finset ι} (hidem : ∀ i ∈ s, IsIdempotentElem (T i)) (A : Finset ι) :
    IsIdempotentElem (atomProj T hcomm s A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [atomProj_empty]
    exact IsIdempotentElem.one
  | insert a s has ih =>
    have hcomm_a : Commute (T a) (atomProj T hcomm s A) :=
      commute_atomProj hcomm fun i _ ↦ hcomm a i
    have hidem_a : IsIdempotentElem (T a) := hidem a (Finset.mem_insert_self a s)
    have ih' : IsIdempotentElem (atomProj T hcomm s A) :=
      ih fun i hi ↦ hidem i (Finset.mem_insert_of_mem hi)
    by_cases haA : a ∈ A
    · rw [atomProj_insert_of_mem T hcomm has haA]
      exact hidem_a.mul_of_commute hcomm_a ih'
    · rw [atomProj_insert_of_notMem T hcomm has haA]
      exact hidem_a.one_sub.mul_of_commute (commute_one_sub_left hcomm_a) ih'

/-- If `k ∈ s` and `k ∈ A`, left multiplication by `T k` fixes `atomProj T hcomm s A`. -/
theorem mul_atomProj_of_mem {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s A : Finset ι} {k : ι} (hks : k ∈ s) (hkA : k ∈ A) (hidem : IsIdempotentElem (T k)) :
    T k * atomProj T hcomm s A = atomProj T hcomm s A := by
  classical
  have hsplit : atomProj T hcomm s A = T k * atomProj T hcomm (s.erase k) A := by
    conv_lhs => rw [← Finset.insert_erase hks]
    exact atomProj_insert_of_mem T hcomm (Finset.notMem_erase k s) hkA
  rw [hsplit, ← mul_assoc, hidem.eq]

/-- If `k ∈ s` and `k ∉ A`, left multiplication by `T k` annihilates `atomProj T hcomm s A`. -/
theorem mul_atomProj_of_notMem {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s A : Finset ι} {k : ι} (hks : k ∈ s) (hkA : k ∉ A) (hidem : IsIdempotentElem (T k)) :
    T k * atomProj T hcomm s A = 0 := by
  classical
  have hsplit : atomProj T hcomm s A = (1 - T k) * atomProj T hcomm (s.erase k) A := by
    conv_lhs => rw [← Finset.insert_erase hks]
    exact atomProj_insert_of_notMem T hcomm (Finset.notMem_erase k s) hkA
  have hzero : T k * (1 - T k) = 0 := by
    rw [mul_sub, mul_one, hidem.eq, sub_self]
  rw [hsplit, ← mul_assoc, hzero, zero_mul]

/-- If `k ∈ s` and `k ∈ A`, right multiplication by `T k` fixes `atomProj T hcomm s A`. -/
theorem atomProj_mul_of_mem {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s A : Finset ι} {k : ι} (hks : k ∈ s) (hkA : k ∈ A) (hidem : IsIdempotentElem (T k)) :
    atomProj T hcomm s A * T k = atomProj T hcomm s A := by
  rw [← (commute_atomProj hcomm fun i _ ↦ hcomm k i).eq,
    mul_atomProj_of_mem hcomm hks hkA hidem]

/-- If `k ∈ s` and `k ∉ A`, right multiplication by `T k` annihilates `atomProj T hcomm s A`. -/
theorem atomProj_mul_of_notMem {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s A : Finset ι} {k : ι} (hks : k ∈ s) (hkA : k ∉ A) (hidem : IsIdempotentElem (T k)) :
    atomProj T hcomm s A * T k = 0 := by
  rw [← (commute_atomProj hcomm fun i _ ↦ hcomm k i).eq,
    mul_atomProj_of_notMem hcomm hks hkA hidem]

/-- If `t ⊆ s` and `t ⊆ A`, then `subsetProd T hcomm t` fixes `atomProj T hcomm s A` on the
left. -/
theorem subsetProd_mul_atomProj_of_subset {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j)) {s t A : Finset ι}
    (hidem : ∀ i ∈ t, IsIdempotentElem (T i)) (hts : t ⊆ s) (htA : t ⊆ A) :
    subsetProd T hcomm t * atomProj T hcomm s A = atomProj T hcomm s A := by
  induction t using Finset.cons_induction with
  | empty => rw [subsetProd_empty, one_mul]
  | cons a t hat ih =>
    rw [subsetProd_cons, mul_assoc,
      ih (fun i hi ↦ hidem i (Finset.mem_cons_of_mem hi))
        (Finset.Subset.trans (Finset.subset_cons _) hts)
        (Finset.Subset.trans (Finset.subset_cons _) htA),
      mul_atomProj_of_mem hcomm (hts (Finset.mem_cons_self a t))
        (htA (Finset.mem_cons_self a t)) (hidem a (Finset.mem_cons_self a t))]

/-- If `t ⊆ s` and `t ⊆ A`, then `subsetProd T hcomm t` fixes `atomProj T hcomm s A` on the
right. -/
theorem atomProj_mul_subsetProd_of_subset {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j)) {s t A : Finset ι}
    (hidem : ∀ i ∈ t, IsIdempotentElem (T i)) (hts : t ⊆ s) (htA : t ⊆ A) :
    atomProj T hcomm s A * subsetProd T hcomm t = atomProj T hcomm s A := by
  have hct : Commute (subsetProd T hcomm t) (atomProj T hcomm s A) :=
    commute_atomProj hcomm fun i _ ↦ (commute_subsetProd_right hcomm t i).symm
  rw [← hct.eq, subsetProd_mul_atomProj_of_subset hcomm hidem hts htA]

/-- Distinct Boolean atom projections within `s.powerset` annihilate each other. -/
theorem atomProj_mul_atomProj_of_ne {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s A B : Finset ι} (hidem : ∀ i ∈ s, IsIdempotentElem (T i))
    (hAs : A ∈ s.powerset) (hBs : B ∈ s.powerset) (hAB : A ≠ B) :
    atomProj T hcomm s A * atomProj T hcomm s B = 0 := by
  rw [Finset.mem_powerset] at hAs hBs
  have hex : ∃ k ∈ s, (k ∈ A ∧ k ∉ B) ∨ (k ∉ A ∧ k ∈ B) := by
    by_contra h
    push Not at h
    apply hAB
    ext k
    by_cases hks : k ∈ s
    · exact ⟨fun hkA ↦ (h k hks).1 hkA, fun hkB ↦ by_contra fun hkA ↦ (h k hks).2 hkA hkB⟩
    · exact ⟨fun hkA ↦ (hks (hAs hkA)).elim, fun hkB ↦ (hks (hBs hkB)).elim⟩
  obtain ⟨k, hks, ⟨hkA, hkB⟩ | ⟨hkA, hkB⟩⟩ := hex
  · calc
      atomProj T hcomm s A * atomProj T hcomm s B
        = (atomProj T hcomm s A * T k) * atomProj T hcomm s B := by
            rw [atomProj_mul_of_mem hcomm hks hkA (hidem k hks)]
      _ = atomProj T hcomm s A * (T k * atomProj T hcomm s B) := mul_assoc _ _ _
      _ = 0 := by rw [mul_atomProj_of_notMem hcomm hks hkB (hidem k hks), mul_zero]
  · calc
      atomProj T hcomm s A * atomProj T hcomm s B
        = atomProj T hcomm s A * (T k * atomProj T hcomm s B) := by
            rw [mul_atomProj_of_mem hcomm hks hkB (hidem k hks)]
      _ = (atomProj T hcomm s A * T k) * atomProj T hcomm s B := (mul_assoc _ _ _).symm
      _ = 0 := by rw [atomProj_mul_of_notMem hcomm hks hkA (hidem k hks), zero_mul]

/-- Boolean partition of unity: the atom projections over all subsets `A ⊆ s` sum to `1`. -/
theorem sum_atomProj_powerset (T : ι → E →L[𝕜] E) (hcomm : ∀ i j, Commute (T i) (T j))
    (s : Finset ι) :
    ∑ A ∈ s.powerset, atomProj T hcomm s A = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 :
            ∑ A ∈ s.powerset, atomProj T hcomm (insert a s) A =
              (1 - T a) * ∑ A ∈ s.powerset, atomProj T hcomm s A := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          have haA : a ∉ A := fun h ↦ has (Finset.mem_powerset.mp hA h)
          exact atomProj_insert_of_notMem T hcomm has haA
        have h2 :
            ∑ A ∈ s.powerset, atomProj T hcomm (insert a s) (insert a A) =
              T a * ∑ A ∈ s.powerset, atomProj T hcomm s A := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun A _ ↦ atomProj_insert_insert T hcomm has
        rw [h1, h2, ih, mul_one, mul_one, sub_add_cancel]
      · intro A hA B hB hEq
        have haA : a ∉ A := fun h ↦ has (Finset.mem_powerset.mp hA h)
        have haB : a ∉ B := fun h ↦ has (Finset.mem_powerset.mp hB h)
        simpa [Finset.erase_insert haA, Finset.erase_insert haB] using
          congrArg (fun u ↦ u.erase a) hEq
    · rw [Finset.disjoint_left]
      intro A hA hImg
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hImg
      exact has (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))

/-- Boolean partition of unity over `Finset.univ` on a finite index type. -/
theorem sum_atomProj_univ [Fintype ι] (T : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Commute (T i) (T j)) :
    ∑ A : Finset ι, atomProj T hcomm Finset.univ A = 1 := by
  simpa [Finset.powerset_univ] using sum_atomProj_powerset T hcomm Finset.univ

/-- If `T k x = x` and `k ∈ s \ A`, then `atomProj T hcomm s A x = 0`. -/
theorem atomProj_apply_eq_zero_of_fix_of_notMem {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j)) {s A : Finset ι} {k : ι} {x : E}
    (hks : k ∈ s) (hkA : k ∉ A) (hidem : IsIdempotentElem (T k)) (hfix : T k x = x) :
    atomProj T hcomm s A x = 0 := by
  calc
    atomProj T hcomm s A x
      = atomProj T hcomm s A (T k x) := by rw [hfix]
    _ = (atomProj T hcomm s A * T k) x := rfl
    _ = 0 := by rw [atomProj_mul_of_notMem hcomm hks hkA hidem, zero_apply]

/-- If `subsetProd T hcomm t x = 0` for `t ⊆ A ⊆ s`, then `atomProj T hcomm s A x = 0`. -/
theorem atomProj_apply_eq_zero_of_subsetProd_eq_zero {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j)) {s t A : Finset ι} {x : E}
    (hidem : ∀ i ∈ t, IsIdempotentElem (T i)) (hts : t ⊆ s) (htA : t ⊆ A)
    (hzero : subsetProd T hcomm t x = 0) :
    atomProj T hcomm s A x = 0 := by
  calc
    atomProj T hcomm s A x
      = (atomProj T hcomm s A * subsetProd T hcomm t) x := by
          rw [atomProj_mul_subsetProd_of_subset hcomm hidem hts htA]
    _ = atomProj T hcomm s A (subsetProd T hcomm t x) := rfl
    _ = 0 := by rw [hzero, map_zero]

end RingAlgebra

/-! ### Symmetry, orthogonality, and Pythagorean decomposition -/

section InnerProduct

variable {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma isIdempotentElem_clm_of_toLinearMap {P : E →L[𝕜] E}
    (hP : IsIdempotentElem (P : E →ₗ[𝕜] E)) : IsIdempotentElem P := by
  ext x
  exact DFunLike.congr_fun hP x

private lemma isIdempotentElem_toLinearMap_of_clm {P : E →L[𝕜] E}
    (hP : IsIdempotentElem P) : IsIdempotentElem (P : E →ₗ[𝕜] E) := by
  ext x
  exact DFunLike.congr_fun hP x

private lemma norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero {α : Type*}
    (s : Finset α) (v : α → E)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ⟪v a, v b⟫_𝕜 = 0) :
    ‖∑ a ∈ s, v a‖ ^ 2 = ∑ a ∈ s, ‖v a‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hinner : ⟪v a, ∑ b ∈ s, v b⟫_𝕜 = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun b hb ↦
        horth a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          (fun h ↦ has (h ▸ hb))
    have hadd : ‖v a + ∑ b ∈ s, v b‖ ^ 2 = ‖v a‖ ^ 2 + ‖∑ b ∈ s, v b‖ ^ 2 := by
      simpa only [sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v a) (∑ b ∈ s, v b) hinner
    rw [hadd, ih fun x hx y hy hxy ↦
      horth x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy]

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {α : Type*} (s : Finset α) (v : α → E) :
    ‖∑ a ∈ s, v a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖v a‖ ^ 2 := by
  calc
    ‖∑ a ∈ s, v a‖ ^ 2
      ≤ (∑ a ∈ s, ‖v a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2
    _ ≤ (s.card : ℝ) * ∑ a ∈ s, ‖v a‖ ^ 2 := sq_sum_le_card_mul_sum_sq

/-- Every symmetric projection `P : E →L[𝕜] E` is a contraction: `‖P x‖ ≤ ‖x‖`. -/
theorem norm_apply_le_of_isSymmetricProjection {P : E →L[𝕜] E}
    (hP : (P : E →ₗ[𝕜] E).IsSymmetricProjection) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  have hinner : ⟪P x, (1 - P) x⟫_𝕜 = 0 := by
    rw [hP.isSymmetric.apply_clm]
    have hzero : P ((1 - P) x) = 0 := by
      rw [sub_apply, one_apply_eq_self, map_sub]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hP.isIdempotentElem x).symm
    rw [hzero, inner_zero_right]
  have hdecomp : P x + (1 - P) x = x := by
    simp [sub_apply]
  have hpyth : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 := by
    simpa only [hdecomp, sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) ((1 - P) x) hinner
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [sq_nonneg ‖(1 - P) x‖]
  nlinarith [norm_nonneg (P x), norm_nonneg x]

/-- A finite product of pairwise commuting symmetric endomorphisms is symmetric. -/
theorem isSymmetric_subsetProd {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s : Finset ι} (hsym : ∀ i ∈ s, (T i : E →ₗ[𝕜] E).IsSymmetric) :
    (subsetProd T hcomm s : E →ₗ[𝕜] E).IsSymmetric := by
  induction s using Finset.cons_induction with
  | empty => exact LinearMap.IsSymmetric.one
  | cons a s ha ih =>
    rw [subsetProd_cons]
    have hcomm_lm : Commute (T a : E →ₗ[𝕜] E) (subsetProd T hcomm s : E →ₗ[𝕜] E) := by
      ext x
      exact DFunLike.congr_fun (commute_subsetProd_right hcomm s a) x
    exact (hsym a (Finset.mem_cons_self a s)).mul_of_commute
      (ih fun i hi ↦ hsym i (Finset.mem_cons_of_mem hi)) hcomm_lm

/-- A finite product of pairwise commuting symmetric projections is a symmetric projection. -/
theorem isSymmetricProjection_subsetProd {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j)) {s : Finset ι}
    (hproj : ∀ i ∈ s, (T i : E →ₗ[𝕜] E).IsSymmetricProjection) :
    (subsetProd T hcomm s : E →ₗ[𝕜] E).IsSymmetricProjection :=
  ⟨isIdempotentElem_toLinearMap_of_clm <|
      isIdempotentElem_subsetProd hcomm fun i hi ↦
        isIdempotentElem_clm_of_toLinearMap (hproj i hi).isIdempotentElem,
    isSymmetric_subsetProd hcomm fun i hi ↦ (hproj i hi).isSymmetric⟩

/-- Every Boolean atom projection of a pairwise commuting family of symmetric endomorphisms is
symmetric. -/
theorem isSymmetric_atomProj {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s : Finset ι} (hsym : ∀ i ∈ s, (T i : E →ₗ[𝕜] E).IsSymmetric) (A : Finset ι) :
    (atomProj T hcomm s A : E →ₗ[𝕜] E).IsSymmetric := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [atomProj_empty]
    exact LinearMap.IsSymmetric.one
  | insert a s has ih =>
    have hcomm_a : Commute (T a) (atomProj T hcomm s A) :=
      commute_atomProj hcomm fun i _ ↦ hcomm a i
    have ih' : (atomProj T hcomm s A : E →ₗ[𝕜] E).IsSymmetric :=
      ih fun i hi ↦ hsym i (Finset.mem_insert_of_mem hi)
    have hsym_a : (T a : E →ₗ[𝕜] E).IsSymmetric := hsym a (Finset.mem_insert_self a s)
    by_cases haA : a ∈ A
    · rw [atomProj_insert_of_mem T hcomm has haA]
      have hcomm_lm : Commute (T a : E →ₗ[𝕜] E) (atomProj T hcomm s A : E →ₗ[𝕜] E) := by
        ext x
        exact DFunLike.congr_fun hcomm_a x
      exact hsym_a.mul_of_commute ih' hcomm_lm
    · rw [atomProj_insert_of_notMem T hcomm has haA]
      have hcomm_lm :
          Commute ((1 - T a : E →L[𝕜] E) : E →ₗ[𝕜] E) (atomProj T hcomm s A : E →ₗ[𝕜] E) := by
        ext x
        exact DFunLike.congr_fun (commute_one_sub_left hcomm_a) x
      have hsym_sub : ((1 - T a : E →L[𝕜] E) : E →ₗ[𝕜] E).IsSymmetric :=
        LinearMap.IsSymmetric.one.sub hsym_a
      exact hsym_sub.mul_of_commute ih' hcomm_lm

/-- Every Boolean atom projection of a pairwise commuting family of symmetric projections is a
symmetric projection. -/
theorem isSymmetricProjection_atomProj {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j)) {s : Finset ι}
    (hproj : ∀ i ∈ s, (T i : E →ₗ[𝕜] E).IsSymmetricProjection) (A : Finset ι) :
    (atomProj T hcomm s A : E →ₗ[𝕜] E).IsSymmetricProjection :=
  ⟨isIdempotentElem_toLinearMap_of_clm <|
      isIdempotentElem_atomProj hcomm (fun i hi ↦
        isIdempotentElem_clm_of_toLinearMap (hproj i hi).isIdempotentElem) A,
    isSymmetric_atomProj hcomm (fun i hi ↦ (hproj i hi).isSymmetric) A⟩

/-- Distinct Boolean atom projections of a commuting family of symmetric projections have
orthogonal ranges. -/
theorem inner_atomProj_eq_zero_of_ne {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    {s A B : Finset ι} (hproj : ∀ i ∈ s, (T i : E →ₗ[𝕜] E).IsSymmetricProjection)
    (hAs : A ∈ s.powerset) (hBs : B ∈ s.powerset) (hAB : A ≠ B) (x y : E) :
    ⟪atomProj T hcomm s A x, atomProj T hcomm s B y⟫_𝕜 = 0 := by
  have hsymA : (atomProj T hcomm s A : E →ₗ[𝕜] E).IsSymmetric :=
    isSymmetric_atomProj hcomm (fun i hi ↦ (hproj i hi).isSymmetric) A
  have hidem : ∀ i ∈ s, IsIdempotentElem (T i) := fun i hi ↦
    isIdempotentElem_clm_of_toLinearMap (hproj i hi).isIdempotentElem
  rw [hsymA.apply_clm]
  change ⟪x, (atomProj T hcomm s A * atomProj T hcomm s B) y⟫_𝕜 = 0
  rw [atomProj_mul_atomProj_of_ne hcomm hidem hAs hBs hAB, zero_apply, inner_zero_right]

/-- Pointwise Boolean atom decomposition `∑ A ∈ s.powerset, atomProj T hcomm s A x = x`. -/
theorem sum_atomProj_apply (T : ι → E →L[𝕜] E) (hcomm : ∀ i j, Commute (T i) (T j))
    (s : Finset ι) (x : E) :
    ∑ A ∈ s.powerset, atomProj T hcomm s A x = x := by
  have h := DFunLike.congr_fun (sum_atomProj_powerset T hcomm s) x
  simpa [Finset.sum_apply, one_apply] using h

/-- Pythagorean decomposition of `‖x‖ ^ 2` across all Boolean atom projections over `s`. -/
theorem norm_sq_eq_sum_atomProj_norm_sq {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j)) {s : Finset ι}
    (hproj : ∀ i ∈ s, (T i : E →ₗ[𝕜] E).IsSymmetricProjection) (x : E) :
    ‖x‖ ^ 2 = ∑ A ∈ s.powerset, ‖atomProj T hcomm s A x‖ ^ 2 := by
  conv_lhs => rw [← sum_atomProj_apply T hcomm s x]
  exact norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero s.powerset
    (fun A ↦ atomProj T hcomm s A x)
    fun A hA B hB hAB ↦ inner_atomProj_eq_zero_of_ne hcomm hproj hA hB hAB x x

/-- Pythagorean decomposition of `‖x‖ ^ 2` across all Boolean atom projections over
`Finset.univ`. -/
theorem norm_sq_eq_sum_atomProj_univ_norm_sq [Fintype ι] {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j))
    (hproj : ∀ i, (T i : E →ₗ[𝕜] E).IsSymmetricProjection) (x : E) :
    ‖x‖ ^ 2 = ∑ A : Finset ι, ‖atomProj T hcomm Finset.univ A x‖ ^ 2 := by
  simpa [Finset.powerset_univ] using
    norm_sq_eq_sum_atomProj_norm_sq hcomm (s := Finset.univ) (fun i _ ↦ hproj i) x

/-! ### Artstein--Ball--Barthe--Naor projection norm inequalities -/

/-- Degree-bounded commuting-projection inequality: if `T` is a pairwise commuting family of
symmetric projections on `E`, `T k (y k) = y k` for every `k ∈ s`, and every Boolean atom of
cardinality strictly greater than `m` annihilates each `y k`, then
`‖∑ k ∈ s, y k‖ ^ 2 ≤ m * ∑ k ∈ s, ‖y k‖ ^ 2`. -/
theorem norm_sum_sq_le_mul_sum_norm_sq_of_atomProj_eq_zero {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j)) {s : Finset ι}
    (hproj : ∀ i ∈ s, (T i : E →ₗ[𝕜] E).IsSymmetricProjection)
    {y : ι → E} {m : ℕ}
    (hfix : ∀ k ∈ s, T k (y k) = y k)
    (hdeg : ∀ k ∈ s, ∀ A ∈ s.powerset, m < A.card → atomProj T hcomm s A (y k) = 0) :
    ‖∑ k ∈ s, y k‖ ^ 2 ≤ (m : ℝ) * ∑ k ∈ s, ‖y k‖ ^ 2 := by
  have hidem : ∀ i ∈ s, IsIdempotentElem (T i) := fun i hi ↦
    isIdempotentElem_clm_of_toLinearMap (hproj i hi).isIdempotentElem
  rw [norm_sq_eq_sum_atomProj_norm_sq hcomm hproj (∑ k ∈ s, y k)]
  have hrhs :
      (m : ℝ) * ∑ k ∈ s, ‖y k‖ ^ 2 =
        ∑ A ∈ s.powerset, (m : ℝ) * ∑ k ∈ s, ‖atomProj T hcomm s A (y k)‖ ^ 2 := by
    calc
      (m : ℝ) * ∑ k ∈ s, ‖y k‖ ^ 2
        = (m : ℝ) * ∑ k ∈ s, ∑ A ∈ s.powerset, ‖atomProj T hcomm s A (y k)‖ ^ 2 := by
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦
              norm_sq_eq_sum_atomProj_norm_sq hcomm hproj (y k)
      _ = (m : ℝ) * ∑ A ∈ s.powerset, ∑ k ∈ s, ‖atomProj T hcomm s A (y k)‖ ^ 2 := by
            rw [Finset.sum_comm]
      _ = ∑ A ∈ s.powerset, (m : ℝ) * ∑ k ∈ s, ‖atomProj T hcomm s A (y k)‖ ^ 2 :=
            Finset.mul_sum _ _ _
  rw [hrhs]
  refine Finset.sum_le_sum fun A hA ↦ ?_
  rw [map_sum]
  by_cases hcard : m < A.card
  · have hzero : ∑ k ∈ s, atomProj T hcomm s A (y k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hdeg k hk A hA hcard
    rw [hzero, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hAs : A ⊆ s := Finset.mem_powerset.mp hA
    have hrestrict :
        ∑ k ∈ s, atomProj T hcomm s A (y k) = ∑ k ∈ A, atomProj T hcomm s A (y k) := by
      refine (Finset.sum_subset hAs fun k hks hkA ↦ ?_).symm
      exact atomProj_apply_eq_zero_of_fix_of_notMem hcomm hks hkA (hidem k hks) (hfix k hks)
    rw [hrestrict]
    have hcard_le : (A.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_not_gt hcard
    calc
      ‖∑ k ∈ A, atomProj T hcomm s A (y k)‖ ^ 2
        ≤ (A.card : ℝ) * ∑ k ∈ A, ‖atomProj T hcomm s A (y k)‖ ^ 2 :=
            norm_sum_sq_le_card_mul_sum_norm_sq A _
      _ ≤ (m : ℝ) * ∑ k ∈ A, ‖atomProj T hcomm s A (y k)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ (m : ℝ) * ∑ k ∈ s, ‖atomProj T hcomm s A (y k)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hAs fun _ _ _ ↦ sq_nonneg _)
              (Nat.cast_nonneg m)

/-- Level-`m` commuting-projection inequality under vanishing `(m + 1)`-fold subset products:
if `T k (y k) = y k` and every product of `m + 1` projections from `s` annihilates `y k`, then
`‖∑ k ∈ s, y k‖ ^ 2 ≤ m * ∑ k ∈ s, ‖y k‖ ^ 2`. -/
theorem norm_sum_sq_le_mul_sum_norm_sq_of_subsetProd_eq_zero {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j)) {s : Finset ι}
    (hproj : ∀ i ∈ s, (T i : E →ₗ[𝕜] E).IsSymmetricProjection)
    {y : ι → E} {m : ℕ}
    (hfix : ∀ k ∈ s, T k (y k) = y k)
    (hprod : ∀ k ∈ s, ∀ t ⊆ s, t.card = m + 1 → subsetProd T hcomm t (y k) = 0) :
    ‖∑ k ∈ s, y k‖ ^ 2 ≤ (m : ℝ) * ∑ k ∈ s, ‖y k‖ ^ 2 := by
  refine norm_sum_sq_le_mul_sum_norm_sq_of_atomProj_eq_zero hcomm hproj hfix fun k hk A hA hlt ↦ ?_
  obtain ⟨t, htA, htcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  have hts : t ⊆ s := Finset.Subset.trans htA (Finset.mem_powerset.mp hA)
  exact atomProj_apply_eq_zero_of_subsetProd_eq_zero hcomm
    (fun i hi ↦ isIdempotentElem_clm_of_toLinearMap (hproj i (hts hi)).isIdempotentElem)
    hts htA (hprod k hk t hts htcard)

/-- **Artstein--Ball--Barthe--Naor projection norm inequality** (fixed-vector form):
if `T` is a pairwise commuting family of symmetric projections on `E` and `y : ι → E` satisfies
`T k (y k) = y k` and `subsetProd T hcomm s (y k) = 0` for all `k ∈ s`, then
`‖∑ k ∈ s, y k‖ ^ 2 ≤ (s.card - 1) * ∑ k ∈ s, ‖y k‖ ^ 2`. -/
theorem norm_sum_sq_le_card_sub_one_mul_sum_norm_sq {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j)) {s : Finset ι}
    (hproj : ∀ i ∈ s, (T i : E →ₗ[𝕜] E).IsSymmetricProjection)
    {y : ι → E}
    (hfix : ∀ k ∈ s, T k (y k) = y k)
    (hzero : ∀ k ∈ s, subsetProd T hcomm s (y k) = 0) :
    ‖∑ k ∈ s, y k‖ ^ 2 ≤ ((s.card - 1 : ℕ) : ℝ) * ∑ k ∈ s, ‖y k‖ ^ 2 := by
  refine norm_sum_sq_le_mul_sum_norm_sq_of_atomProj_eq_zero hcomm hproj hfix fun k hk A hA hlt ↦ ?_
  have hAs : A ⊆ s := Finset.mem_powerset.mp hA
  have hEq : A = s := by
    refine Finset.eq_of_subset_of_card_le hAs ?_
    omega
  rw [hEq, atomProj_self]
  exact hzero k hk

/-- **Artstein--Ball--Barthe--Naor projection norm inequality** (projected-vector form):
if `subsetProd T hcomm s (y k) = 0` for all `k ∈ s`, then
`‖∑ k ∈ s, T k (y k)‖ ^ 2 ≤ (s.card - 1) * ∑ k ∈ s, ‖T k (y k)‖ ^ 2`. -/
theorem norm_sum_apply_sq_le_card_sub_one_mul_sum_norm_apply_sq {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j)) {s : Finset ι}
    (hproj : ∀ i ∈ s, (T i : E →ₗ[𝕜] E).IsSymmetricProjection)
    {y : ι → E}
    (hzero : ∀ k ∈ s, subsetProd T hcomm s (y k) = 0) :
    ‖∑ k ∈ s, T k (y k)‖ ^ 2 ≤ ((s.card - 1 : ℕ) : ℝ) * ∑ k ∈ s, ‖T k (y k)‖ ^ 2 := by
  refine norm_sum_sq_le_card_sub_one_mul_sum_norm_sq hcomm hproj (y := fun k ↦ T k (y k))
    (fun k hk ↦ DFunLike.congr_fun (hproj k hk).isIdempotentElem (y k))
    fun k hk ↦ ?_
  have hidem : IsIdempotentElem (T k) :=
    isIdempotentElem_clm_of_toLinearMap (hproj k hk).isIdempotentElem
  have hcomm_k : Commute (T k) (subsetProd T hcomm s) := commute_subsetProd_right hcomm s k
  change (subsetProd T hcomm s * T k) (y k) = 0
  rw [← hcomm_k.eq, mul_subsetProd_of_mem hcomm hk hidem]
  exact hzero k hk

/-- **Artstein--Ball--Barthe--Naor projection norm inequality** (contraction bound):
if `subsetProd T hcomm s (y k) = 0` for all `k ∈ s`, then
`‖∑ k ∈ s, T k (y k)‖ ^ 2 ≤ (s.card - 1) * ∑ k ∈ s, ‖y k‖ ^ 2`. -/
theorem norm_sum_apply_sq_le_card_sub_one_mul_sum_norm_sq {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j)) {s : Finset ι}
    (hproj : ∀ i ∈ s, (T i : E →ₗ[𝕜] E).IsSymmetricProjection)
    {y : ι → E}
    (hzero : ∀ k ∈ s, subsetProd T hcomm s (y k) = 0) :
    ‖∑ k ∈ s, T k (y k)‖ ^ 2 ≤ ((s.card - 1 : ℕ) : ℝ) * ∑ k ∈ s, ‖y k‖ ^ 2 := by
  refine (norm_sum_apply_sq_le_card_sub_one_mul_sum_norm_apply_sq hcomm hproj hzero).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_of_isSymmetricProjection (hproj k hk) _) 2

/-- Artstein--Ball--Barthe--Naor projection norm inequality over `Finset.univ` on a finite
index type `ι`. -/
theorem norm_sum_sq_le_fintype_card_sub_one_mul_sum_norm_sq [Fintype ι] {T : ι → E →L[𝕜] E}
    (hcomm : ∀ i j, Commute (T i) (T j))
    (hproj : ∀ i, (T i : E →ₗ[𝕜] E).IsSymmetricProjection)
    {y : ι → E}
    (hfix : ∀ k, T k (y k) = y k)
    (hzero : ∀ k, subsetProd T hcomm Finset.univ (y k) = 0) :
    ‖∑ k : ι, y k‖ ^ 2 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ k : ι, ‖y k‖ ^ 2 :=
  norm_sum_sq_le_card_sub_one_mul_sum_norm_sq hcomm (s := Finset.univ) (fun i _ ↦ hproj i)
    (fun k _ ↦ hfix k) (fun k _ ↦ hzero k)

/-- Artstein--Ball--Barthe--Naor projection norm inequality with complementary-product
vanishing `(∏ j ≠ k, T j) (y k) = 0`. -/
theorem norm_sum_sq_le_fintype_card_sub_one_mul_sum_norm_sq_of_erase [Fintype ι] [DecidableEq ι]
    {T : ι → E →L[𝕜] E} (hcomm : ∀ i j, Commute (T i) (T j))
    (hproj : ∀ i, (T i : E →ₗ[𝕜] E).IsSymmetricProjection)
    {y : ι → E}
    (hfix : ∀ k, T k (y k) = y k)
    (hzero : ∀ k, subsetProd T hcomm (Finset.univ.erase k) (y k) = 0) :
    ‖∑ k : ι, y k‖ ^ 2 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ k : ι, ‖y k‖ ^ 2 := by
  refine norm_sum_sq_le_fintype_card_sub_one_mul_sum_norm_sq hcomm hproj hfix fun k ↦ ?_
  rw [← mul_subsetProd_erase T hcomm Finset.univ (Finset.mem_univ k)]
  change T k (subsetProd T hcomm (Finset.univ.erase k) (y k)) = 0
  rw [hzero k, map_zero]

/-- Three-projection specialization of the Artstein--Ball--Barthe--Naor inequality (fixed-vector
form): for pairwise commuting symmetric projections `T₁, T₂, T₃` and vectors `y₁, y₂, y₃` with
`T₁ y₁ = y₁`, `T₂ y₂ = y₂`, `T₃ y₃ = y₃` and `T₂ (T₃ y₁) = 0`, `T₁ (T₃ y₂) = 0`,
`T₁ (T₂ y₃) = 0`, we have `‖y₁ + y₂ + y₃‖ ^ 2 ≤ 2 * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 + ‖y₃‖ ^ 2)`. -/
theorem norm_add_three_sq_le_two_mul {T₁ T₂ T₃ : E →L[𝕜] E}
    (h₁ : (T₁ : E →ₗ[𝕜] E).IsSymmetricProjection)
    (h₂ : (T₂ : E →ₗ[𝕜] E).IsSymmetricProjection)
    (h₃ : (T₃ : E →ₗ[𝕜] E).IsSymmetricProjection)
    (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    {y₁ y₂ y₃ : E}
    (hfix₁ : T₁ y₁ = y₁) (hfix₂ : T₂ y₂ = y₂) (hfix₃ : T₃ y₃ = y₃)
    (hz₁ : T₂ (T₃ y₁) = 0) (hz₂ : T₁ (T₃ y₂) = 0) (hz₃ : T₁ (T₂ y₃) = 0) :
    ‖y₁ + y₂ + y₃‖ ^ 2 ≤ 2 * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 + ‖y₃‖ ^ 2) := by
  let T : Fin 3 → E →L[𝕜] E := ![T₁, T₂, T₃]
  let y : Fin 3 → E := ![y₁, y₂, y₃]
  have hcomm : ∀ i j : Fin 3, Commute (T i) (T j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [T, Commute.refl, h₁₂, h₁₂.symm, h₁₃, h₁₃.symm, h₂₃, h₂₃.symm]
  have hproj : ∀ i : Fin 3, (T i : E →ₗ[𝕜] E).IsSymmetricProjection := by
    intro i
    fin_cases i <;> simp [T, h₁, h₂, h₃]
  have hprod_eq : subsetProd T hcomm Finset.univ = T₁ * (T₂ * T₃) := by
    have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by decide
    rw [huniv, subsetProd_insert _ _ _ (by decide), subsetProd_insert _ _ _ (by decide),
      subsetProd_singleton]
    rfl
  have hfix : ∀ k : Fin 3, T k (y k) = y k := by
    intro k
    fin_cases k <;> simp [T, y, hfix₁, hfix₂, hfix₃]
  have hzero : ∀ k : Fin 3, subsetProd T hcomm Finset.univ (y k) = 0 := by
    intro k
    rw [hprod_eq]
    fin_cases k
    · change T₁ (T₂ (T₃ y₁)) = 0
      rw [hz₁, map_zero]
    · have hreorder : T₁ * (T₂ * T₃) = T₂ * (T₁ * T₃) := by
        rw [← mul_assoc, h₁₂.eq, mul_assoc]
      rw [hreorder]
      change T₂ (T₁ (T₃ y₂)) = 0
      rw [hz₂, map_zero]
    · have hreorder : T₁ * (T₂ * T₃) = T₃ * (T₁ * T₂) := by
        rw [h₂₃.eq, ← mul_assoc, h₁₃.eq, mul_assoc]
      rw [hreorder]
      change T₃ (T₁ (T₂ y₃)) = 0
      rw [hz₃, map_zero]
  have hmain := norm_sum_sq_le_fintype_card_sub_one_mul_sum_norm_sq hcomm hproj hfix hzero
  simpa [y, Fin.sum_univ_three, add_assoc] using hmain

/-- Three-projection specialization of the Artstein--Ball--Barthe--Naor inequality
(projected-vector contraction form): if `T₁, T₂, T₃` are pairwise commuting symmetric projections
and `T₁ (T₂ (T₃ yᵢ)) = 0` for `i = 1, 2, 3`, then
`‖T₁ y₁ + T₂ y₂ + T₃ y₃‖ ^ 2 ≤ 2 * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 + ‖y₃‖ ^ 2)`. -/
theorem norm_apply_add_three_sq_le_two_mul {T₁ T₂ T₃ : E →L[𝕜] E}
    (h₁ : (T₁ : E →ₗ[𝕜] E).IsSymmetricProjection)
    (h₂ : (T₂ : E →ₗ[𝕜] E).IsSymmetricProjection)
    (h₃ : (T₃ : E →ₗ[𝕜] E).IsSymmetricProjection)
    (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    {y₁ y₂ y₃ : E}
    (hz₁ : T₁ (T₂ (T₃ y₁)) = 0) (hz₂ : T₁ (T₂ (T₃ y₂)) = 0) (hz₃ : T₁ (T₂ (T₃ y₃)) = 0) :
    ‖T₁ y₁ + T₂ y₂ + T₃ y₃‖ ^ 2 ≤ 2 * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 + ‖y₃‖ ^ 2) := by
  let T : Fin 3 → E →L[𝕜] E := ![T₁, T₂, T₃]
  let y : Fin 3 → E := ![y₁, y₂, y₃]
  have hcomm : ∀ i j : Fin 3, Commute (T i) (T j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [T, Commute.refl, h₁₂, h₁₂.symm, h₁₃, h₁₃.symm, h₂₃, h₂₃.symm]
  have hproj : ∀ i : Fin 3, (T i : E →ₗ[𝕜] E).IsSymmetricProjection := by
    intro i
    fin_cases i <;> simp [T, h₁, h₂, h₃]
  have hprod_eq : subsetProd T hcomm Finset.univ = T₁ * (T₂ * T₃) := by
    have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by decide
    rw [huniv, subsetProd_insert _ _ _ (by decide), subsetProd_insert _ _ _ (by decide),
      subsetProd_singleton]
    rfl
  have hzero : ∀ k ∈ (Finset.univ : Finset (Fin 3)), subsetProd T hcomm Finset.univ (y k) = 0 := by
    intro k _
    rw [hprod_eq]
    fin_cases k
    · exact hz₁
    · exact hz₂
    · exact hz₃
  have hmain := norm_sum_apply_sq_le_card_sub_one_mul_sum_norm_sq hcomm (s := Finset.univ)
    (fun i _ ↦ hproj i) hzero
  simpa [T, y, Fin.sum_univ_three, add_assoc] using hmain

end InnerProduct

/-! ### Weighted finite product spaces and coordinate-expectation projections -/

section FiniteProductEmbed

variable {ι : Type*} [Fintype ι] {α : ι → Type*}

/-- Weight-square-root embedding of a real function `φ : (∀ i, α i) → ℝ` into
`EuclideanSpace ℝ (∀ i, α i)` via `x ↦ √(∏ i, p i (x i)) * φ x`. -/
noncomputable def weightedEmbed (p : ∀ i, α i → ℝ) (φ : (∀ i, α i) → ℝ) :
    EuclideanSpace ℝ (∀ i, α i) :=
  WithLp.toLp 2 fun x ↦ √(∏ i : ι, p i (x i)) * φ x

/-- Definitional expansion of `weightedEmbed`. -/
theorem weightedEmbed_def (p : ∀ i, α i → ℝ) (φ : (∀ i, α i) → ℝ) :
    weightedEmbed p φ = WithLp.toLp 2 fun x ↦ √(∏ i : ι, p i (x i)) * φ x :=
  rfl

@[simp]
theorem weightedEmbed_apply (p : ∀ i, α i → ℝ) (φ : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    weightedEmbed p φ x = √(∏ i : ι, p i (x i)) * φ x :=
  rfl

end FiniteProductEmbed

section FiniteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)]

/-- The squared Euclidean norm of `weightedEmbed p φ` equals the product-weighted second moment
`∑ x, (∏ i, p i (x i)) * (φ x) ^ 2` for nonnegative weights `p`. -/
theorem norm_sq_weightedEmbed {p : ∀ i, α i → ℝ}
    (hp_nonneg : ∀ i a, 0 ≤ p i a) (φ : (∀ i, α i) → ℝ) :
    ‖weightedEmbed p φ‖ ^ 2 = ∑ x : ∀ i, α i, (∏ i : ι, p i (x i)) * (φ x) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [weightedEmbed_apply, mul_pow, Real.sq_sqrt (Finset.prod_nonneg fun i _ ↦ hp_nonneg i (x i))]

/-- Conjugated coordinate-expectation operator on `EuclideanSpace ℝ (∀ i, α i)` associated with
coordinate weights `p : ∀ i, α i → ℝ` and coordinate `k : ι`:
`(coordAvgProj p k u) x = √(p k (x k)) * ∑ a : α k, √(p k a) * u (Function.update x k a)`. -/
noncomputable def coordAvgProj (p : ∀ i, α i → ℝ) (k : ι) :
    EuclideanSpace ℝ (∀ i, α i) →L[ℝ] EuclideanSpace ℝ (∀ i, α i) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun x ↦
        √(p k (x k)) * ∑ a : α k, √(p k a) * u (Function.update x k a)
      map_add' := fun u v ↦ by
        ext x
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext x
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
        change √(p k (x k)) * ∑ a : α k, √(p k a) * (c * u (Function.update x k a)) =
          c * (√(p k (x k)) * ∑ a : α k, √(p k a) * u (Function.update x k a))
        calc
          √(p k (x k)) * ∑ a : α k, √(p k a) * (c * u (Function.update x k a))
            = √(p k (x k)) * ∑ a : α k, c * (√(p k a) * u (Function.update x k a)) := by
                congr 1
                exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ = √(p k (x k)) * (c * ∑ a : α k, √(p k a) * u (Function.update x k a)) := by
                rw [← Finset.mul_sum]
          _ = c * (√(p k (x k)) * ∑ a : α k, √(p k a) * u (Function.update x k a)) := by ring }

/-- Definitional expansion of `coordAvgProj`. -/
theorem coordAvgProj_def (p : ∀ i, α i → ℝ) (k : ι) (u : EuclideanSpace ℝ (∀ i, α i)) :
    coordAvgProj p k u =
      WithLp.toLp 2 fun x ↦
        √(p k (x k)) * ∑ a : α k, √(p k a) * u (Function.update x k a) :=
  rfl

@[simp]
theorem coordAvgProj_apply (p : ∀ i, α i → ℝ) (k : ι) (u : EuclideanSpace ℝ (∀ i, α i))
    (x : ∀ i, α i) :
    coordAvgProj p k u x =
      √(p k (x k)) * ∑ a : α k, √(p k a) * u (Function.update x k a) :=
  rfl

/-- `coordAvgProj p k` is symmetric on `EuclideanSpace ℝ (∀ i, α i)`. -/
theorem isSymmetric_coordAvgProj (p : ∀ i, α i → ℝ) (k : ι) :
    (coordAvgProj p k :
      EuclideanSpace ℝ (∀ i, α i) →ₗ[ℝ] EuclideanSpace ℝ (∀ i, α i)).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    coordAvgProj_apply]
  have hL :
      ∑ x : ∀ i, α i, v x * (√(p k (x k)) * ∑ a : α k, √(p k a) * u (Function.update x k a)) =
        ∑ q : (∀ i, α i) × α k,
          √(p k (q.1 k)) * √(p k q.2) * u (Function.update q.1 k q.2) * v q.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hR :
      ∑ x : ∀ i, α i, (√(p k (x k)) * ∑ a : α k, √(p k a) * v (Function.update x k a)) * u x =
        ∑ q : (∀ i, α i) × α k,
          √(p k (q.1 k)) * √(p k q.2) * u q.1 * v (Function.update q.1 k q.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hL, hR]
  let e : ((∀ i, α i) × α k) ≃ ((∀ i, α i) × α k) :=
    { toFun := fun q ↦ (Function.update q.1 k q.2, q.1 k)
      invFun := fun q ↦ (Function.update q.1 k q.2, q.1 k)
      left_inv := fun ⟨x, a⟩ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun ⟨x, a⟩ ↦ Prod.ext (by simp) (by simp) }
  refine Fintype.sum_equiv e _ _ fun ⟨x, a⟩ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Function.update_self, Function.update_idem,
    Function.update_eq_self]
  ring

/-- `coordAvgProj p k` is idempotent whenever `0 ≤ p k a` and `∑ a, p k a = 1`. -/
theorem isIdempotentElem_coordAvgProj {p : ∀ i, α i → ℝ} (k : ι)
    (hp_nonneg : ∀ a, 0 ≤ p k a) (hp_sum : ∑ a : α k, p k a = 1) :
    IsIdempotentElem (coordAvgProj p k) := by
  ext u x
  change coordAvgProj p k (coordAvgProj p k u) x = coordAvgProj p k u x
  simp only [coordAvgProj_apply, Function.update_self, Function.update_idem]
  have hstep :
      ∑ a : α k, √(p k a) * (√(p k a) * ∑ b : α k, √(p k b) * u (Function.update x k b)) =
        (∑ a : α k, p k a) * ∑ b : α k, √(p k b) * u (Function.update x k b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hp_nonneg a)]
  rw [hstep, hp_sum, one_mul]

/-- The conjugated coordinate-expectation operators commute pairwise across all coordinates. -/
theorem commute_coordAvgProj (p : ∀ i, α i → ℝ) (j k : ι) :
    Commute (coordAvgProj p j) (coordAvgProj p k) := by
  by_cases hjk : j = k
  · subst hjk
    exact Commute.refl _
  · ext u x
    change coordAvgProj p j (coordAvgProj p k u) x = coordAvgProj p k (coordAvgProj p j u) x
    simp only [coordAvgProj_apply, Function.update_of_ne (Ne.symm hjk),
      Function.update_of_ne hjk]
    have hL :
        √(p j (x j)) *
            ∑ a : α j,
              √(p j a) *
                (√(p k (x k)) *
                  ∑ b : α k, √(p k b) * u (Function.update (Function.update x j a) k b)) =
          ∑ a : α j, ∑ b : α k,
            √(p j (x j)) * √(p k (x k)) * √(p j a) * √(p k b) *
              u (Function.update (Function.update x j a) k b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hR :
        √(p k (x k)) *
            ∑ b : α k,
              √(p k b) *
                (√(p j (x j)) *
                  ∑ a : α j, √(p j a) * u (Function.update (Function.update x k b) j a)) =
          ∑ b : α k, ∑ a : α j,
            √(p j (x j)) * √(p k (x k)) * √(p j a) * √(p k b) *
              u (Function.update (Function.update x k b) j a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Function.update_comm hjk]

/-- Action of `coordAvgProj p k` on `weightedEmbed p φ`: it conjugates coordinate expectation
with respect to `p k`. -/
theorem coordAvgProj_weightedEmbed_apply {p : ∀ i, α i → ℝ} (hp_nonneg : ∀ i a, 0 ≤ p i a)
    (k : ι) (φ : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    coordAvgProj p k (weightedEmbed p φ) x =
      √(∏ i : ι, p i (x i)) * ∑ a : α k, p k a * φ (Function.update x k a) := by
  rw [coordAvgProj_apply]
  have hprod_x :
      ∏ i : ι, p i (x i) = p k (x k) * ∏ i ∈ Finset.univ.erase k, p i (x i) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ p i (x i)) (Finset.mem_univ k)).symm
  have hprod_upd : ∀ a : α k,
      ∏ i : ι, p i (Function.update x k a i) =
        p k a * ∏ i ∈ Finset.univ.erase k, p i (x i) := by
    intro a
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ p i (Function.update x k a i))
      (Finset.mem_univ k), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hsum :
      ∑ a : α k, √(p k a) * weightedEmbed p φ (Function.update x k a) =
        √(∏ i ∈ Finset.univ.erase k, p i (x i)) *
          ∑ a : α k, p k a * φ (Function.update x k a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [weightedEmbed_apply, hprod_upd a, Real.sqrt_mul (hp_nonneg k a)]
    calc
      √(p k a) * (√(p k a) * √(∏ i ∈ Finset.univ.erase k, p i (x i)) * φ (Function.update x k a))
        = (√(p k a) * √(p k a)) * √(∏ i ∈ Finset.univ.erase k, p i (x i)) *
            φ (Function.update x k a) := by ring
      _ = p k a * √(∏ i ∈ Finset.univ.erase k, p i (x i)) * φ (Function.update x k a) := by
            rw [Real.mul_self_sqrt (hp_nonneg k a)]
      _ = √(∏ i ∈ Finset.univ.erase k, p i (x i)) * (p k a * φ (Function.update x k a)) := by ring
  rw [hsum, hprod_x, Real.sqrt_mul (hp_nonneg k (x k))]
  ring

private lemma subsetProd_coordAvgProj_apply [∀ i, DecidableEq (α i)]
    (p : ∀ i, α i → ℝ) (s : Finset ι)
    (u : EuclideanSpace ℝ (∀ i, α i)) (x : ∀ i, α i) :
    subsetProd (coordAvgProj p) (commute_coordAvgProj p) s u x =
      (∏ i ∈ s, √(p i (x i))) *
        ∑ y : ∀ i, α i,
          if ∀ j ∉ s, y j = x j then (∏ i ∈ s, √(p i (y i))) * u y else 0 := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hcond : ∀ y : ∀ i, α i, (∀ j, y j = x j) ↔ y = x := fun y ↦ funext_iff.symm
    simp [hcond]
  | insert k s hks ih =>
    rw [subsetProd_insert _ _ _ hks]
    change coordAvgProj p k (subsetProd (coordAvgProj p) (commute_coordAvgProj p) s u) x = _
    rw [coordAvgProj_apply]
    simp_rw [ih]
    have hprod_upd : ∀ a : α k,
        ∏ i ∈ s, √(p i (Function.update x k a i)) = ∏ i ∈ s, √(p i (x i)) := fun a ↦
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (fun (h : i = k) ↦ hks (h ▸ hi))]
    simp_rw [hprod_upd]
    have hpull :
        ∑ a : α k,
            √(p k a) *
              ((∏ i ∈ s, √(p i (x i))) *
                ∑ y : ∀ i, α i,
                  if ∀ j ∉ s, y j = Function.update x k a j then
                    (∏ i ∈ s, √(p i (y i))) * u y
                  else 0) =
          (∏ i ∈ s, √(p i (x i))) *
            ∑ a : α k,
              ∑ y : ∀ i, α i,
                if ∀ j ∉ s, y j = Function.update x k a j then
                  √(p k a) * ((∏ i ∈ s, √(p i (y i))) * u y)
                else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    rw [hpull, Finset.sum_comm]
    have hinner : ∀ y : ∀ i, α i,
        (∑ a : α k,
            if ∀ j ∉ s, y j = Function.update x k a j then
              √(p k a) * ((∏ i ∈ s, √(p i (y i))) * u y)
            else 0) =
          if ∀ j ∉ insert k s, y j = x j then
            (∏ i ∈ insert k s, √(p i (y i))) * u y
          else 0 := by
      intro y
      have hiff : ∀ a : α k,
          (∀ j ∉ s, y j = Function.update x k a j) ↔
            (a = y k ∧ ∀ j ∉ insert k s, y j = x j) := by
        intro a
        constructor
        · intro h
          refine ⟨?_, fun j hj ↦ ?_⟩
          · have hk := h k hks
            simpa only [Function.update_self] using hk.symm
          · have hjk : j ≠ k := fun heq ↦ hj (heq ▸ Finset.mem_insert_self k s)
            have hjs : j ∉ s := fun hmem ↦ hj (Finset.mem_insert_of_mem hmem)
            simpa only [Function.update_of_ne hjk] using h j hjs
        · rintro ⟨rfl, h⟩ j hjs
          by_cases hjk : j = k
          · subst hjk
            simp
          · rw [Function.update_of_ne hjk]
            exact h j (by simp [hjk, hjs])
      simp_rw [hiff]
      by_cases hy : ∀ j ∉ insert k s, y j = x j
      · have hconst : ∀ a : α k,
            (if a = y k ∧ ∀ j ∉ insert k s, y j = x j then
              √(p k a) * ((∏ i ∈ s, √(p i (y i))) * u y)
            else 0) =
              if a = y k then √(p k a) * ((∏ i ∈ s, √(p i (y i))) * u y) else 0 := by
          intro a
          split_ifs with h₁ h₂ h₃
          · rfl
          · exact (h₂ h₁.1).elim
          · exact (h₁ ⟨h₃, hy⟩).elim
          · rfl
        simp_rw [hconst]
        rw [Finset.sum_ite_eq' Finset.univ (y k)]
        split_ifs with h₁
        · rw [Finset.prod_insert hks, mul_assoc]
        · exact (h₁ (Finset.mem_univ (y k))).elim
      · have hzero : ∀ a : α k,
            (if a = y k ∧ ∀ j ∉ insert k s, y j = x j then
              √(p k a) * ((∏ i ∈ s, √(p i (y i))) * u y)
            else 0) = 0 := by
          intro a
          split_ifs with h
          · exact (hy h.2).elim
          · rfl
        simp_rw [hzero]
        rw [Finset.sum_const_zero]
        split_ifs
        rfl
    simp_rw [hinner]
    rw [Finset.prod_insert hks, mul_assoc]

/-- The full product of all `coordAvgProj p k` maps `weightedEmbed p φ` to the constant product
expectation of `φ` scaled by `√(∏ i, p i (x i))`. -/
theorem subsetProd_univ_coordAvgProj_weightedEmbed_apply {p : ∀ i, α i → ℝ}
    (hp_nonneg : ∀ i a, 0 ≤ p i a) (φ : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    subsetProd (coordAvgProj p) (commute_coordAvgProj p) Finset.univ (weightedEmbed p φ) x =
      √(∏ i : ι, p i (x i)) * ∑ y : ∀ i, α i, (∏ i : ι, p i (y i)) * φ y := by
  classical
  rw [subsetProd_coordAvgProj_apply]
  have hsqrt_prod : ∀ z : ∀ i, α i,
      ∏ i : ι, √(p i (z i)) = √(∏ i : ι, p i (z i)) := by
    intro z
    have hsq : (∏ i : ι, √(p i (z i))) ^ 2 = ∏ i : ι, p i (z i) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ Real.sq_sqrt (hp_nonneg i (z i))
    have hnonneg : 0 ≤ ∏ i : ι, √(p i (z i)) :=
      Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    rw [← hsq, Real.sqrt_sq hnonneg]
  simp_rw [hsqrt_prod]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with h
  · rw [weightedEmbed_apply, ← mul_assoc,
      Real.mul_self_sqrt (Finset.prod_nonneg fun i _ ↦ hp_nonneg i (y i))]
  · exact (h fun j hj ↦ (hj (Finset.mem_univ j)).elim).elim

/-- Weighted finite product-space **Artstein--Ball--Barthe--Naor inequality** under
coordinate-expectation invariance: if `p` is a family of nonnegative probability distributions,
each `y k` equals its `k`-th coordinate expectation, and each `y k` has zero full product
expectation, then the product-weighted second moment of `∑ k, y k` is at most
`(Fintype.card ι - 1)` times the sum of the product-weighted second moments of `y k`. -/
theorem sum_prod_weight_sq_sum_le_of_coordAvg
    (p : ∀ i, α i → ℝ) (hp_nonneg : ∀ i a, 0 ≤ p i a)
    (hp_sum : ∀ i, ∑ a : α i, p i a = 1)
    (y : ι → (∀ i, α i) → ℝ)
    (hy_avg : ∀ k x, ∑ a : α k, p k a * y k (Function.update x k a) = y k x)
    (hy_mean : ∀ k, ∑ x : ∀ i, α i, (∏ i : ι, p i (x i)) * y k x = 0) :
    ∑ x : ∀ i, α i, (∏ i : ι, p i (x i)) * (∑ k : ι, y k x) ^ 2 ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) *
        ∑ k : ι, ∑ x : ∀ i, α i, (∏ i : ι, p i (x i)) * (y k x) ^ 2 := by
  have hproj : ∀ k : ι,
      (coordAvgProj p k : EuclideanSpace ℝ (∀ i, α i) →ₗ[ℝ] _).IsSymmetricProjection :=
    fun k ↦ ⟨isIdempotentElem_toLinearMap_of_clm
      (isIdempotentElem_coordAvgProj k (hp_nonneg k) (hp_sum k)),
      isSymmetric_coordAvgProj p k⟩
  have hfix : ∀ k : ι, coordAvgProj p k (weightedEmbed p (y k)) = weightedEmbed p (y k) := by
    intro k
    ext x
    rw [coordAvgProj_weightedEmbed_apply hp_nonneg k (y k) x, hy_avg k x, weightedEmbed_apply]
  have hzero : ∀ k : ι,
      subsetProd (coordAvgProj p) (commute_coordAvgProj p) Finset.univ
        (weightedEmbed p (y k)) = 0 := by
    intro k
    ext x
    rw [subsetProd_univ_coordAvgProj_weightedEmbed_apply hp_nonneg (y k) x, hy_mean k, mul_zero]
    rfl
  have hmain := norm_sum_sq_le_fintype_card_sub_one_mul_sum_norm_sq
    (commute_coordAvgProj p) hproj hfix hzero
  have hsum_embed :
      ∑ k : ι, weightedEmbed p (y k) = weightedEmbed p (fun x ↦ ∑ k : ι, y k x) := by
    ext x
    simp [weightedEmbed_apply, Finset.mul_sum]
  rw [hsum_embed, norm_sq_weightedEmbed hp_nonneg] at hmain
  simpa [norm_sq_weightedEmbed hp_nonneg] using hmain

/-- Weighted finite product-space **Artstein--Ball--Barthe--Naor inequality** for functions
independent of their own coordinate: if `p` is a family of nonnegative probability distributions,
each `y k` does not depend on coordinate `k`, and each `y k` has zero full product expectation,
then the product-weighted second moment of `∑ k, y k` is at most `(Fintype.card ι - 1)` times
the sum of the product-weighted second moments of `y k`. -/
theorem sum_prod_weight_sq_sum_le
    (p : ∀ i, α i → ℝ) (hp_nonneg : ∀ i a, 0 ≤ p i a)
    (hp_sum : ∀ i, ∑ a : α i, p i a = 1)
    (y : ι → (∀ i, α i) → ℝ)
    (hy_indep : ∀ k x a, y k (Function.update x k a) = y k x)
    (hy_mean : ∀ k, ∑ x : ∀ i, α i, (∏ i : ι, p i (x i)) * y k x = 0) :
    ∑ x : ∀ i, α i, (∏ i : ι, p i (x i)) * (∑ k : ι, y k x) ^ 2 ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) *
        ∑ k : ι, ∑ x : ∀ i, α i, (∏ i : ι, p i (x i)) * (y k x) ^ 2 := by
  refine sum_prod_weight_sq_sum_le_of_coordAvg p hp_nonneg hp_sum y (fun k x ↦ ?_) hy_mean
  simp_rw [hy_indep k x]
  rw [← Finset.sum_mul, hp_sum k, one_mul]

end FiniteProduct

/-! ### Non-vacuity, sharpness equality, and hypothesis-necessity witnesses -/

section Witnesses

private noncomputable def dropCoordProj (n : ℕ) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ if i = k then 0 else x i
      map_add' := fun x y ↦ by
        ext i
        by_cases hi : i = k <;> simp [hi]
      map_smul' := fun c x ↦ by
        ext i
        by_cases hi : i = k <;> simp [hi] }

private lemma dropCoordProj_apply (n : ℕ) (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dropCoordProj n k x i = if i = k then 0 else x i :=
  rfl

private lemma isSymmetricProjection_dropCoordProj (n : ℕ) (k : Fin n) :
    (dropCoordProj n k : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _).IsSymmetricProjection := by
  refine ⟨?_, ?_⟩
  · ext x i
    change dropCoordProj n k (dropCoordProj n k x) i = dropCoordProj n k x i
    by_cases hi : i = k <;> simp [dropCoordProj_apply, hi]
  · intro x y
    simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      dropCoordProj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = k <;> simp [hi, mul_comm]

private lemma commute_dropCoordProj (n : ℕ) (j k : Fin n) :
    Commute (dropCoordProj n j) (dropCoordProj n k) := by
  ext x i
  change dropCoordProj n j (dropCoordProj n k x) i = dropCoordProj n k (dropCoordProj n j x) i
  by_cases hj : i = j <;> by_cases hk : i = k <;> simp [dropCoordProj_apply, hj, hk]

private lemma subsetProd_univ_dropCoordProj_eq_zero (n : ℕ) :
    subsetProd (dropCoordProj n) (commute_dropCoordProj n) Finset.univ = 0 := by
  ext x i
  have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  rw [← mul_subsetProd_erase (dropCoordProj n) (commute_dropCoordProj n) Finset.univ hmem]
  change dropCoordProj n i _ i = 0
  simp [dropCoordProj_apply]

/-- Sharpness witness for the Artstein--Ball--Barthe--Naor inequality: for every `n ≥ 2`, there
exist pairwise commuting symmetric projections `T : Fin n → E →L[ℝ] E` and vectors `y : Fin n → E`
on `E = EuclideanSpace ℝ (Fin n)` satisfying all hypotheses of the inequality with strictly
positive norm squared and exact equality
`‖∑ k, y k‖ ^ 2 = (n - 1) * ∑ k, ‖y k‖ ^ 2`. -/
theorem exists_commuting_proj_eq_sharp {n : ℕ} (hn : 2 ≤ n) :
    ∃ (T : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (hcomm : ∀ i j, Commute (T i) (T j))
      (y : Fin n → EuclideanSpace ℝ (Fin n)),
      (∀ i, (T i : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _).IsSymmetricProjection) ∧
      (∀ k, T k (y k) = y k) ∧
      (∀ k, subsetProd T hcomm Finset.univ (y k) = 0) ∧
      0 < ‖∑ k : Fin n, y k‖ ^ 2 ∧
      ‖∑ k : Fin n, y k‖ ^ 2 =
        ((n - 1 : ℕ) : ℝ) * ∑ k : Fin n, ‖y k‖ ^ 2 := by
  let y : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ if i = k then (0 : ℝ) else 1
  have hsum_ind : ∀ i : Fin n,
      (∑ k : Fin n, if i = k then (0 : ℝ) else 1) = ((n - 1 : ℕ) : ℝ) := by
    intro i
    have hEq : (Finset.univ.filter fun k : Fin n ↦ i ≠ k) = Finset.univ.erase i := by
      ext k
      simp [ne_comm]
    calc
      ∑ k : Fin n, (if i = k then (0 : ℝ) else 1)
        = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≠ k), (1 : ℝ) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : i = k <;> simp [h]
      _ = ((n - 1 : ℕ) : ℝ) := by
            rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hsum_coord : ∀ i : Fin n, (∑ k : Fin n, y k) i = ((n - 1 : ℕ) : ℝ) := by
    intro i
    simpa [y] using hsum_ind i
  have hy_norm : ∀ k : Fin n, ‖y k‖ ^ 2 = ((n - 1 : ℕ) : ℝ) := by
    intro k
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsq : ∀ i : Fin n, (y k i) ^ 2 = if k = i then (0 : ℝ) else 1 := by
      intro i
      by_cases hi : i = k
      · subst hi
        simp [y]
      · simp [y, hi, Ne.symm hi]
    simp_rw [hsq]
    exact hsum_ind k
  refine ⟨dropCoordProj n, commute_dropCoordProj n, y, isSymmetricProjection_dropCoordProj n,
    ?_, ?_, ?_, ?_⟩
  · intro k
    ext i
    by_cases hi : i = k <;> simp [dropCoordProj_apply, y, hi]
  · intro k
    rw [subsetProd_univ_dropCoordProj_eq_zero n, zero_apply]
  · rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hsum_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact mul_pos hn0 (sq_pos_of_pos hn1)
  · rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hsum_coord, hy_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring

/-- Hypothesis-necessity witness (dropping the full-product vanishing condition): on
`EuclideanSpace ℝ (Fin 3)`, taking `T k = 1` and `y k = e₀` satisfies all commuting symmetric
projection and fixed-vector hypotheses, yet `‖∑ k, y k‖ ^ 2 > 2 * ∑ k, ‖y k‖ ^ 2`. -/
theorem exists_commuting_proj_not_le_without_vanishing :
    ∃ (T : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (_hcomm : ∀ i j, Commute (T i) (T j))
      (y : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      (∀ i, (T i : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _).IsSymmetricProjection) ∧
      (∀ k, T k (y k) = y k) ∧
      ¬ ‖∑ k : Fin 3, y k‖ ^ 2 ≤
          ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) * ∑ k : Fin 3, ‖y k‖ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  refine ⟨fun _ ↦ 1, fun _ _ ↦ Commute.refl _, fun _ ↦ e₀,
    fun _ ↦ ⟨IsIdempotentElem.one, LinearMap.IsSymmetric.one⟩, fun _ ↦ rfl, ?_⟩
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hsum : ∑ _ : Fin 3, e₀ = (3 : ℝ) • e₀ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), he₀,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, he₀]
  norm_num

/-- Hypothesis-necessity witness (dropping the fixed-vector condition `T k (y k) = y k`): on
`EuclideanSpace ℝ (Fin 3)`, taking the coordinate-hyperplane projections `dropCoordProj 3` and
`y k = e₀` satisfies pairwise commutativity, symmetric projection, and
`subsetProd T univ (y k) = 0`, yet `‖∑ k, y k‖ ^ 2 > 2 * ∑ k, ‖y k‖ ^ 2`. -/
theorem exists_commuting_proj_not_le_without_fixed :
    ∃ (T : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (hcomm : ∀ i j, Commute (T i) (T j))
      (y : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      (∀ i, (T i : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _).IsSymmetricProjection) ∧
      (∀ k, subsetProd T hcomm Finset.univ (y k) = 0) ∧
      ¬ ‖∑ k : Fin 3, y k‖ ^ 2 ≤
          ((Fintype.card (Fin 3) - 1 : ℕ) : ℝ) * ∑ k : Fin 3, ‖y k‖ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  refine ⟨dropCoordProj 3, commute_dropCoordProj 3, fun _ ↦ e₀,
    isSymmetricProjection_dropCoordProj 3,
    fun _ ↦ by rw [subsetProd_univ_dropCoordProj_eq_zero 3, zero_apply], ?_⟩
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hsum : ∑ _ : Fin 3, e₀ = (3 : ℝ) • e₀ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), he₀,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, he₀]
  norm_num

end Witnesses

end ContinuousLinearMap
