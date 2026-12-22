module

public import PaperLib.GroupTheory.Coxeter.TitsCone

import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Positive-Definiteness Finiteness Criterion and Tits' Greedy Chamber-Reduction Algorithm

Let `cs : CoxeterSystem M W` be a Coxeter system with Coxeter matrix `M : CoxeterMatrix B` and
canonical bilinear form `M.geometricForm` on `B →₀ ℝ`. This module proves two classical geometric
theorems of Bourbaki and Humphreys without any finiteness hypothesis on `B` unless needed:

1. **Positive-definiteness criterion for finiteness of Coxeter groups** (Bourbaki Ch. V §4.8,
   Humphreys §6.4):
   * `CoxeterMatrix.IsPosDefGeometricForm M` asserts that `M.geometricForm v v > 0` for every
     nonzero `v : B →₀ ℝ`.
   * For arbitrary `B` (not necessarily finite), if `Finite W`, then `M.IsPosDefGeometricForm`
     (`CoxeterSystem.isPosDefGeometricForm_of_finite`): averaging the coordinate inner product over
     `W` yields a `W`-invariant positive-definite symmetric bilinear form `Q`, which on each
     connected component of the relation `M.geometricForm e_i e_j ≠ 0` is a positive scalar
     multiple of `M.geometricForm`, while distinct components are orthogonal for both forms.
   * Conversely, when `Finite B`, positive definiteness of `M.geometricForm` implies `Finite W`
     (`CoxeterSystem.finite_of_isPosDefGeometricForm`): equipping `B →₀ ℝ` with the Euclidean norm
     from `M.geometricForm` and transporting the open fundamental chamber via the nondegenerate
     form `M.geometricForm.toDual` yields an open ball around a unit-scale interior vector whose
     `W`-translates are pairwise disjoint balls of uniform radius on a compact sphere.
   * Together with the Tits-cone finiteness theorem, this yields the three-way equivalence
     `Finite W ↔ cs.titsCone = Set.univ ↔ M.IsPosDefGeometricForm` for finite `B`
     (`CoxeterSystem.finite_tfae_posDef`, `CoxeterSystem.finite_iff_isPosDefGeometricForm`).
2. **Tits' greedy chamber-reduction algorithm** (Humphreys §5.13, Bourbaki Ch. V §4.6):
   * Whenever `cs.dualRepresentation w g ∈ cs.fundamentalChamber` and `g (Finsupp.single i 1) < 0`,
     one has `cs.length (w * cs.simple i) < cs.length w`
     (`CoxeterSystem.length_mul_simple_lt_of_apply_neg`).
   * Defining one greedy reduction step `cs.IsTitsReductionStep g₁ g₂` and finite greedy reduction
     sequences `cs.IsTitsReductionSeq g l`, every functional in `cs.titsCone` is accessible under
     greedy reduction (`CoxeterSystem.acc_isTitsReductionStep_of_mem_titsCone`), any infinite
     greedy reduction sequence witnesses non-membership in `cs.titsCone`
     (`CoxeterSystem.notMem_titsCone_of_infinite_titsReduction`), and `g ∈ cs.titsCone` holds if
     and only if some greedy reduction sequence carries `g` into `cs.fundamentalChamber`
     (`CoxeterSystem.mem_titsCone_iff_exists_titsReductionSeq`).
3. **Non-vacuity witnesses**: positive witness on `CoxeterMatrix.A 2`
   (`TauCeti.permCoxeterSystem 3`, including an explicit one-step greedy reduction into
   `fundamentalChamber`), and negative witness on `CoxeterMatrix.infiniteDihedral`.

## Main declarations

* `CoxeterMatrix.IsPosDefGeometricForm`: positive definiteness of `M.geometricForm`.
* `CoxeterSystem.isPosDefGeometricForm_of_finite`: finiteness of `W` implies positive definiteness
  of `M.geometricForm` (for arbitrary `B`).
* `CoxeterSystem.finite_of_isPosDefGeometricForm`: positive definiteness of `M.geometricForm`
  implies finiteness of `W` when `Finite B`.
* `CoxeterSystem.finite_tfae_posDef`, `CoxeterSystem.finite_iff_isPosDefGeometricForm`:
  equivalence of `Finite W`, `cs.titsCone = Set.univ`, and `M.IsPosDefGeometricForm` for finite `B`.
* `CoxeterSystem.length_mul_simple_lt_of_apply_neg`: strict Coxeter-length drop under a negative
  simple wall.
* `CoxeterSystem.IsTitsReductionStep`, `CoxeterSystem.acc_isTitsReductionStep_of_mem_titsCone`,
  `CoxeterSystem.notMem_titsCone_of_infinite_titsReduction`: termination of Tits' greedy algorithm
  on the Tits cone.
* `CoxeterSystem.IsTitsReductionSeq`, `CoxeterSystem.mem_titsCone_iff_exists_titsReductionSeq`:
  characterization of the Tits cone by finite greedy chamber-reduction sequences.
* `CoxeterMatrix.isPosDefGeometricForm_A_two`,
  `CoxeterSystem.isTitsReductionSeq_permCoxeterSystem_three`,
  `CoxeterMatrix.not_isPosDefGeometricForm_infiniteDihedral`: positive and negative non-vacuity
  witnesses.

## References

* Olivia Dumitrescu, Rick Miranda, *Coxeter theory for curves on blowups of $\mathbb{P}^r$*,
  arXiv:2205.13605 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace CoxeterMatrix

/-! ### Positive definiteness of the canonical geometric form -/

section PosDef

variable {B : Type*} (M : CoxeterMatrix B)

/-- Positive definiteness of the canonical bilinear form `M.geometricForm` on `B →₀ ℝ`: every
nonzero vector `v : B →₀ ℝ` satisfies `0 < M.geometricForm v v`. -/
def IsPosDefGeometricForm : Prop :=
  ∀ v : B →₀ ℝ, v ≠ 0 → 0 < M.geometricForm v v

theorem isPosDefGeometricForm_def :
    M.IsPosDefGeometricForm = ∀ v : B →₀ ℝ, v ≠ 0 → 0 < M.geometricForm v v := (rfl)

theorem isPosDefGeometricForm_iff :
    M.IsPosDefGeometricForm ↔ ∀ v : B →₀ ℝ, v ≠ 0 → 0 < M.geometricForm v v := Iff.rfl

end PosDef

end CoxeterMatrix

namespace CoxeterSystem

/-! ### Positive-definiteness criterion for finiteness -/

section PosDefOfFinite

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private def coordInner {B : Type*} (u v : B →₀ ℝ) : ℝ :=
  u.sum fun i a ↦ a * v i

private lemma coordInner_comm {B : Type*} (u v : B →₀ ℝ) :
    coordInner u v = coordInner v u := by
  classical
  have h1 : coordInner u v = ∑ i ∈ u.support ∪ v.support, u i * v i := by
    rw [coordInner, Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
  have h2 : coordInner v u = ∑ i ∈ u.support ∪ v.support, v i * u i := by
    rw [coordInner, Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma coordInner_add_left {B : Type*} (u₁ u₂ v : B →₀ ℝ) :
    coordInner (u₁ + u₂) v = coordInner u₁ v + coordInner u₂ v := by
  simp only [coordInner]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private lemma coordInner_smul_left {B : Type*} (c : ℝ) (u v : B →₀ ℝ) :
    coordInner (c • u) v = c * coordInner u v := by
  simp only [coordInner]
  rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma coordInner_self_pos {B : Type*} {v : B →₀ ℝ} (hv : v ≠ 0) :
    0 < coordInner v v := by
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hv
  rw [coordInner, Finsupp.sum]
  refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) ⟨i₀, hi₀, ?_⟩
  exact mul_self_pos.mpr (Finsupp.mem_support_iff.mp hi₀)

private noncomputable def avgForm [Fintype W] (u v : B →₀ ℝ) : ℝ :=
  ∑ w : W, coordInner (cs.geometricRepresentation w u) (cs.geometricRepresentation w v)

private lemma avgForm_comm [Fintype W] (u v : B →₀ ℝ) :
    avgForm cs u v = avgForm cs v u :=
  Finset.sum_congr rfl fun _ _ ↦ coordInner_comm _ _

private lemma avgForm_add_left [Fintype W] (u₁ u₂ v : B →₀ ℝ) :
    avgForm cs (u₁ + u₂) v = avgForm cs u₁ v + avgForm cs u₂ v := by
  simp only [avgForm, map_add, coordInner_add_left, Finset.sum_add_distrib]

private lemma avgForm_smul_left [Fintype W] (c : ℝ) (u v : B →₀ ℝ) :
    avgForm cs (c • u) v = c * avgForm cs u v := by
  simp only [avgForm, map_smul, coordInner_smul_left, Finset.mul_sum]

private lemma avgForm_sub_left [Fintype W] (u₁ u₂ v : B →₀ ℝ) :
    avgForm cs (u₁ - u₂) v = avgForm cs u₁ v - avgForm cs u₂ v := by
  rw [sub_eq_add_neg, avgForm_add_left, show -u₂ = (-1 : ℝ) • u₂ by simp,
    avgForm_smul_left, neg_one_mul, ← sub_eq_add_neg]

private lemma avgForm_zero_left [Fintype W] (v : B →₀ ℝ) : avgForm cs 0 v = 0 := by
  have h := avgForm_smul_left cs 0 0 v
  simpa using h

private lemma avgForm_self_pos [Fintype W] {v : B →₀ ℝ} (hv : v ≠ 0) :
    0 < avgForm cs v v := by
  rw [avgForm]
  refine Finset.sum_pos (fun w _ ↦ ?_) Finset.univ_nonempty
  exact coordInner_self_pos ((map_ne_zero_iff _
    (cs.geometricRepresentation.apply_bijective w).injective).mpr hv)

private lemma avgForm_geometricRepresentation [Fintype W] (g : W) (u v : B →₀ ℝ) :
    avgForm cs (cs.geometricRepresentation g u) (cs.geometricRepresentation g v) =
      avgForm cs u v := by
  simp only [avgForm, ← mul_apply_eq_comp, ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ ↦ rfl

private lemma avgForm_single_eq [Fintype W] (i : B) (v : B →₀ ℝ) :
    avgForm cs (Finsupp.single i 1) v =
      M.geometricForm (Finsupp.single i 1) v *
        avgForm cs (Finsupp.single i 1) (Finsupp.single i 1) := by
  have hinv := avgForm_geometricRepresentation cs (cs.simple i) (Finsupp.single i 1) v
  rw [cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self,
    M.geometricReflection_apply] at hinv
  have hneg : avgForm cs (-Finsupp.single i (1 : ℝ))
      (v - (2 * M.geometricForm (Finsupp.single i 1) v) • Finsupp.single i 1) =
      -(avgForm cs (Finsupp.single i 1) v -
        2 * M.geometricForm (Finsupp.single i 1) v *
          avgForm cs (Finsupp.single i 1) (Finsupp.single i 1)) := by
    rw [show (-Finsupp.single i (1 : ℝ)) = (-1 : ℝ) • Finsupp.single i 1 by simp,
      avgForm_smul_left, neg_one_mul, avgForm_comm, avgForm_sub_left, avgForm_smul_left,
      avgForm_comm cs v, avgForm_comm cs (Finsupp.single i 1)]
  rw [hneg] at hinv
  linarith

private lemma avgForm_single_self_eq_of_geometricForm_ne_zero [Fintype W] {i j : B}
    (h : M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) ≠ 0) :
    avgForm cs (Finsupp.single i 1) (Finsupp.single i 1) =
      avgForm cs (Finsupp.single j 1) (Finsupp.single j 1) := by
  have h1 := avgForm_single_eq cs i (Finsupp.single j 1)
  have h2 := avgForm_single_eq cs j (Finsupp.single i 1)
  rw [avgForm_comm, M.geometricForm_comm] at h2
  have heq : M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) *
      avgForm cs (Finsupp.single i 1) (Finsupp.single i 1) =
      M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) *
      avgForm cs (Finsupp.single j 1) (Finsupp.single j 1) := h1.symm.trans h2
  exact mul_left_cancel₀ h heq

private def formAdj (M : CoxeterMatrix B) (i j : B) : Prop :=
  M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) ≠ 0

private lemma avgForm_single_self_eq_of_eqvGen [Fintype W] {i j : B}
    (h : Relation.EqvGen (formAdj M) i j) :
    avgForm cs (Finsupp.single i 1) (Finsupp.single i 1) =
      avgForm cs (Finsupp.single j 1) (Finsupp.single j 1) := by
  induction h with
  | rel _ _ hrel => exact avgForm_single_self_eq_of_geometricForm_ne_zero cs hrel
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma avgForm_eq_sum_single [Fintype W] (u v : B →₀ ℝ) :
    avgForm cs u v =
      u.sum fun i a ↦ v.sum fun j b ↦
        a * b * avgForm cs (Finsupp.single i 1) (Finsupp.single j 1) := by
  have hu : u.sum (fun i a ↦ a • Finsupp.single i (1 : ℝ)) = u := by simp
  have hv : v.sum (fun j b ↦ b • Finsupp.single j (1 : ℝ)) = v := by simp
  conv_lhs => rw [← hu]
  rw [Finsupp.sum, Finsupp.sum]
  induction u.support using Finset.cons_induction with
  | empty => simp [avgForm_zero_left]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, avgForm_add_left, ih, avgForm_smul_left]
    congr 1
    rw [avgForm_comm]
    conv_lhs => rw [← hv]
    rw [Finsupp.sum, Finsupp.sum]
    induction v.support using Finset.cons_induction with
    | empty => simp [avgForm_zero_left]
    | cons j t hj ihv =>
      rw [Finset.sum_cons, Finset.sum_cons, avgForm_add_left, avgForm_smul_left,
        mul_add, ihv, avgForm_comm]
      ring

private lemma geometricForm_eq_sum_single (u v : B →₀ ℝ) :
    M.geometricForm u v =
      u.sum fun i a ↦ v.sum fun j b ↦
        a * b * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) := by
  have hu : u.sum (fun i a ↦ a • Finsupp.single i (1 : ℝ)) = u := by simp
  have hv : v.sum (fun j b ↦ b • Finsupp.single j (1 : ℝ)) = v := by simp
  conv_lhs => rw [← hu]
  rw [Finsupp.sum, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  conv_lhs => rw [← hv]
  rw [Finsupp.sum, Finsupp.sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  ring

private lemma avgForm_eq_scale_geometricForm_of_same_comp [Fintype W] (i₀ : B) (u v : B →₀ ℝ)
    (hu : ∀ i ∈ u.support, Relation.EqvGen (formAdj M) i i₀) :
    avgForm cs u v =
      avgForm cs (Finsupp.single i₀ 1) (Finsupp.single i₀ 1) * M.geometricForm u v := by
  rw [avgForm_eq_sum_single, geometricForm_eq_sum_single, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [avgForm_single_eq, avgForm_single_self_eq_of_eqvGen cs (hu i hi)]
  ring

private lemma geometricForm_eq_zero_of_disjoint_comp (u v : B →₀ ℝ)
    (h : ∀ i ∈ u.support, ∀ j ∈ v.support, ¬ Relation.EqvGen (formAdj M) i j) :
    M.geometricForm u v = 0 := by
  rw [geometricForm_eq_sum_single, Finsupp.sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hzero : M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) = 0 := by
    by_contra hne
    exact h i hi j hj (Relation.EqvGen.rel i j hne)
  rw [hzero, mul_zero]

include cs in
/-- If `W` is finite, then the canonical bilinear form `M.geometricForm` is positive definite
(without any finiteness assumption on the index set `B`). -/
theorem isPosDefGeometricForm_of_finite [Finite W] : M.IsPosDefGeometricForm := by
  classical
  cases nonempty_fintype W
  intro v hv
  -- Decompose `v` into connected components of `formAdj M` by strong induction on `v.support.card`.
  induction hn : v.support.card using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hv
    let P : B → Prop := fun i ↦ Relation.EqvGen (formAdj M) i i₀
    let v₁ : B →₀ ℝ := v.filter P
    let v₂ : B →₀ ℝ := v.filter (fun i ↦ ¬ P i)
    have hv_eq : v = v₁ + v₂ := (Finsupp.filter_add_filter_not v P).symm
    have hv₁_supp : ∀ i ∈ v₁.support, P i := fun i hi ↦ by
      rw [Finsupp.support_filter, Finset.mem_filter] at hi
      exact hi.2
    have hv₂_supp : ∀ i ∈ v₂.support, ¬ P i := fun i hi ↦ by
      rw [Finsupp.support_filter, Finset.mem_filter] at hi
      exact hi.2
    have hv₁_ne : v₁ ≠ 0 := by
      intro h0
      have hmem : i₀ ∈ v₁.support := by
        rw [Finsupp.support_filter, Finset.mem_filter]
        exact ⟨hi₀, Relation.EqvGen.refl i₀⟩
      rw [h0, Finsupp.support_zero] at hmem
      exact Finset.notMem_empty i₀ hmem
    have horth : M.geometricForm v₁ v₂ = 0 := by
      refine geometricForm_eq_zero_of_disjoint_comp v₁ v₂ fun i hi j hj hrel ↦ ?_
      exact hv₂_supp j hj (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrel)
        (hv₁_supp i hi))
    have hsplit : M.geometricForm v v = M.geometricForm v₁ v₁ + M.geometricForm v₂ v₂ := by
      rw [hv_eq, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        M.geometricForm_comm v₂ v₁, horth]
      ring
    have hpos₁ : 0 < M.geometricForm v₁ v₁ := by
      have hscale := avgForm_eq_scale_geometricForm_of_same_comp cs i₀ v₁ v₁ hv₁_supp
      have hc : 0 < avgForm cs (Finsupp.single i₀ 1) (Finsupp.single i₀ 1) :=
        avgForm_self_pos cs (Finsupp.single_ne_zero.mpr one_ne_zero)
      have hq : 0 < avgForm cs v₁ v₁ := avgForm_self_pos cs hv₁_ne
      rw [hscale] at hq
      exact pos_of_mul_pos_right hq hc.le
    rw [hsplit]
    by_cases hv₂ : v₂ = 0
    · rw [hv₂, map_zero, add_zero]
      exact hpos₁
    · have hcard : v₂.support.card < n := by
        rw [← hn]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨i₀, hi₀, fun hmem ↦ ?_⟩
          exact hv₂_supp i₀ hmem (Relation.EqvGen.refl i₀)
        · intro i hi
          rw [Finsupp.support_filter, Finset.mem_filter] at hi
          exact hi.1
      have hpos₂ : 0 < M.geometricForm v₂ v₂ := ih v₂.support.card hcard v₂ hv₂ rfl
      linarith

end PosDefOfFinite

section FiniteOfPosDef

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

@[instance_reducible]
private noncomputable def geometricInnerCore (hpos : M.IsPosDefGeometricForm) :
    InnerProductSpace.Core ℝ (B →₀ ℝ) where
  inner u v := M.geometricForm u v
  conj_inner_symm u v := by simp [M.geometricForm_comm]
  re_inner_nonneg v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hpos v hv).le
  definite v hv := by
    by_contra hne
    exact (hpos v hne).ne' hv
  add_left x y z := by simp
  smul_left x y r := by simp

private lemma geometricForm_nondegenerate (hpos : M.IsPosDefGeometricForm) :
    M.geometricForm.Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · by_contra hne
    exact (hpos u hne).ne' (hu u)
  · by_contra hne
    exact (hpos v hne).ne' (hv v)

include cs in
/-- If `B` is finite and `M.geometricForm` is positive definite, then `W` is finite. -/
theorem finite_of_isPosDefGeometricForm [Finite B] (hpos : M.IsPosDefGeometricForm) :
    Finite W := by
  classical
  let core : InnerProductSpace.Core ℝ (B →₀ ℝ) := geometricInnerCore hpos
  let _ : NormedAddCommGroup (B →₀ ℝ) := core.toNormedAddCommGroup
  let _ : NormedSpace ℝ (B →₀ ℝ) := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ) (F := B →₀ ℝ)
  have hnorm_sq : ∀ x : B →₀ ℝ, ‖x‖ ^ 2 = M.geometricForm x x := fun x ↦ by
    have hnn : 0 ≤ M.geometricForm x x := by
      by_cases hx : x = 0
      · simp [hx]
      · exact (hpos x hx).le
    change (Real.sqrt (M.geometricForm x x)) ^ 2 = M.geometricForm x x
    exact Real.sq_sqrt hnn
  have hnorm_ge : ∀ (w : W) (x : B →₀ ℝ), ‖cs.geometricRepresentation w x‖ = ‖x‖ := fun w x ↦ by
    have hsq : ‖cs.geometricRepresentation w x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hnorm_sq, hnorm_sq, cs.geometricForm_geometricRepresentation]
    nlinarith [norm_nonneg (cs.geometricRepresentation w x), norm_nonneg x]
  have hdist_w : ∀ (w : W) (x y : B →₀ ℝ),
      dist (cs.geometricRepresentation w x) (cs.geometricRepresentation w y) = dist x y := by
    intro w x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hnorm_ge]
  -- Identify `B →₀ ℝ` with `Module.Dual ℝ (B →₀ ℝ)` via `M.geometricForm.toDual`.
  have hnd : M.geometricForm.Nondegenerate := geometricForm_nondegenerate hpos
  let e : (B →₀ ℝ) ≃ₗ[ℝ] Module.Dual ℝ (B →₀ ℝ) := M.geometricForm.toDual hnd
  have he_equiv : ∀ (w : W) (x : B →₀ ℝ),
      e (cs.geometricRepresentation w x) = cs.dualRepresentation w (e x) := by
    intro w x
    refine LinearMap.ext fun y ↦ ?_
    rw [dualRepresentation_apply, LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def]
    have h := cs.geometricForm_geometricRepresentation w x (cs.geometricRepresentation w⁻¹ y)
    rwa [Representation.self_inv_apply] at h
  -- Construct an interior point `x₀` with `e x₀ ∈ cs.openFundamentalChamber`.
  let φ₀ : Module.Dual ℝ (B →₀ ℝ) := Finsupp.linearCombination ℝ (fun _ : B ↦ (1 : ℝ))
  let x₀ : B →₀ ℝ := e.symm φ₀
  have hx₀_eval : ∀ i : B, M.geometricForm x₀ (Finsupp.single i 1) = 1 := fun i ↦ by
    have h := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd) φ₀ (Finsupp.single i 1)
    rw [h]
    simp [φ₀]
  -- For any `y` within distance `1` of `x₀`, `e y` lies in `cs.openFundamentalChamber`.
  have hball_sub : ∀ y : B →₀ ℝ, dist y x₀ < 1 → e y ∈ cs.openFundamentalChamber := by
    intro y hy
    rw [cs.mem_openFundamentalChamber]
    intro i
    rw [LinearMap.BilinForm.toDual_def]
    have hcs : |M.geometricForm (y - x₀) (Finsupp.single i 1)| ≤
        ‖y - x₀‖ * ‖Finsupp.single i (1 : ℝ)‖ := by
      have hcauchy :=
        InnerProductSpace.Core.norm_inner_le_norm (𝕜 := ℝ) (y - x₀) (Finsupp.single i 1)
      rw [Real.norm_eq_abs] at hcauchy
      exact hcauchy
    have hsingle_norm : ‖Finsupp.single i (1 : ℝ)‖ = 1 := by
      have hsq := hnorm_sq (Finsupp.single i 1)
      rw [M.geometricForm_single_self] at hsq
      nlinarith [norm_nonneg (Finsupp.single i (1 : ℝ))]
    have hdiff_lt : |M.geometricForm (y - x₀) (Finsupp.single i 1)| < 1 := by
      rw [hsingle_norm, mul_one] at hcs
      rw [dist_eq_norm] at hy
      exact hcs.trans_lt hy
    have hsub : M.geometricForm (y - x₀) (Finsupp.single i 1) =
        M.geometricForm y (Finsupp.single i 1) - 1 := by
      rw [map_sub, LinearMap.sub_apply, hx₀_eval i]
    rw [hsub, abs_lt] at hdiff_lt
    linarith
  -- Orbit points `w · x₀` are 1-separated because their open chambers are disjoint.
  have hsep : ∀ w₁ w₂ : W, w₁ ≠ w₂ →
      1 ≤ dist (cs.geometricRepresentation w₁ x₀) (cs.geometricRepresentation w₂ x₀) := by
    intro w₁ w₂ hne
    by_contra! hlt
    have hlt' : dist (cs.geometricRepresentation (w₁⁻¹ * w₂) x₀) x₀ < 1 := by
      have h1 := hdist_w w₁⁻¹ (cs.geometricRepresentation w₁ x₀) (cs.geometricRepresentation w₂ x₀)
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
        inv_mul_cancel, map_one, one_apply_eq_self, dist_comm] at h1
      rwa [h1]
    have hmem₁ : e (cs.geometricRepresentation w₂ x₀) ∈ cs.openChamber w₁ := by
      rw [cs.openChamber_def]
      refine ⟨e (cs.geometricRepresentation (w₁⁻¹ * w₂) x₀), hball_sub _ hlt', ?_⟩
      rw [← he_equiv, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    have hmem₂ : e (cs.geometricRepresentation w₂ x₀) ∈ cs.openChamber w₂ := by
      rw [cs.openChamber_def]
      refine ⟨e x₀, hball_sub x₀ (by simp), (he_equiv w₂ x₀).symm⟩
    exact hne (cs.openChamber_inter_nonempty_iff.mp ⟨_, hmem₁, hmem₂⟩)
  -- The orbit lies in the compact closed ball of radius `‖x₀‖` around `0`.
  have hproper : ProperSpace (B →₀ ℝ) := FiniteDimensional.proper ℝ (B →₀ ℝ)
  have hcompact : IsCompact (Metric.closedBall (0 : B →₀ ℝ) ‖x₀‖) :=
    isCompact_closedBall 0 ‖x₀‖
  obtain ⟨t, -, ht_fin, hcover⟩ := hcompact.finite_cover_balls (e := (1 / 2 : ℝ)) (by norm_num)
  -- Map each `w : W` into the finite set `t` via a covering ball of radius `1 / 2`.
  have hmem_cover : ∀ w : W, ∃ z ∈ t, dist (cs.geometricRepresentation w x₀) z < 1 / 2 := by
    intro w
    have hball : cs.geometricRepresentation w x₀ ∈ Metric.closedBall (0 : B →₀ ℝ) ‖x₀‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm_ge]
    have hcov := hcover hball
    rw [Set.mem_iUnion₂] at hcov
    obtain ⟨z, hz, hdist⟩ := hcov
    exact ⟨z, hz, Metric.mem_ball.mp hdist⟩
  choose f hft hfd using hmem_cover
  have : Finite t := ht_fin.to_subtype
  refine Finite.of_injective (fun w : W ↦ (⟨f w, hft w⟩ : t)) fun w₁ w₂ heq ↦ ?_
  by_contra hne
  have hfz : f w₁ = f w₂ := congrArg Subtype.val heq
  have htri : dist (cs.geometricRepresentation w₁ x₀) (cs.geometricRepresentation w₂ x₀) ≤
      dist (cs.geometricRepresentation w₁ x₀) (f w₁) +
        dist (f w₁) (cs.geometricRepresentation w₂ x₀) := dist_triangle _ _ _
  have hlt1 : dist (cs.geometricRepresentation w₁ x₀) (cs.geometricRepresentation w₂ x₀) < 1 := by
    have h2 : dist (f w₁) (cs.geometricRepresentation w₂ x₀) < 1 / 2 := by
      rw [dist_comm, hfz]
      exact hfd w₂
    linarith [hfd w₁]
  linarith [hsep w₁ w₂ hne]

/-- For a Coxeter system with finite index set `B`, the following three conditions are equivalent:
1. `Finite W`;
2. `cs.titsCone = Set.univ`;
3. `M.IsPosDefGeometricForm`. -/
theorem finite_tfae_posDef [Finite B] :
    List.TFAE [Finite W, cs.titsCone = Set.univ, M.IsPosDefGeometricForm] := by
  tfae_have 1 ↔ 2 := cs.titsCone_eq_univ_iff_finite.symm
  tfae_have 1 → 3 := fun hW ↦ by
    have : Finite W := hW
    exact cs.isPosDefGeometricForm_of_finite
  tfae_have 3 → 1 := cs.finite_of_isPosDefGeometricForm
  tfae_finish

include cs in
/-- For a Coxeter system with finite index set `B`, `W` is finite if and only if the canonical
bilinear form `M.geometricForm` is positive definite. -/
theorem finite_iff_isPosDefGeometricForm [Finite B] :
    Finite W ↔ M.IsPosDefGeometricForm :=
  cs.finite_tfae_posDef.out 1 3

end FiniteOfPosDef

/-! ### Tits' greedy chamber-reduction algorithm -/

section TitsReduction

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- If `w` carries `g` into the closed fundamental chamber and `g (Finsupp.single i 1) < 0`, then
right-multiplying `w` by `cs.simple i` strictly decreases Coxeter length. -/
theorem length_mul_simple_lt_of_apply_neg {g : Module.Dual ℝ (B →₀ ℝ)} {w : W} {i : B}
    (hw : cs.dualRepresentation w g ∈ cs.fundamentalChamber)
    (hi : g (Finsupp.single i 1) < 0) :
    cs.length (w * cs.simple i) < cs.length w := by
  have hdesc : cs.IsRightDescent w i := by
    rw [← cs.geometricRepresentation_single_neg_iff]
    by_contra hnot_neg
    have hpos : 0 < cs.geometricRepresentation w (Finsupp.single i 1) := by
      rw [cs.geometricRepresentation_single_pos_iff]
      intro hd
      exact hnot_neg ((cs.geometricRepresentation_single_neg_iff w i).mpr hd)
    have hnn := cs.apply_nonneg_of_mem_fundamentalChamber_of_pos hw hpos
    rw [dualRepresentation_apply, Representation.inv_self_apply] at hnn
    linarith
  exact hdesc

/-- One step of Tits' greedy chamber-reduction algorithm: `g₂` is obtained from `g₁` by applying
a simple reflection `cs.simple i` across a wall on which `g₁` is strictly negative. -/
def IsTitsReductionStep (g₁ g₂ : Module.Dual ℝ (B →₀ ℝ)) : Prop :=
  ∃ i : B, g₁ (Finsupp.single i 1) < 0 ∧ g₂ = cs.dualRepresentation (cs.simple i) g₁

theorem isTitsReductionStep_def (g₁ g₂ : Module.Dual ℝ (B →₀ ℝ)) :
    cs.IsTitsReductionStep g₁ g₂ =
      ∃ i : B, g₁ (Finsupp.single i 1) < 0 ∧ g₂ = cs.dualRepresentation (cs.simple i) g₁ := (rfl)

theorem isTitsReductionStep_iff {g₁ g₂ : Module.Dual ℝ (B →₀ ℝ)} :
    cs.IsTitsReductionStep g₁ g₂ ↔
      ∃ i : B, g₁ (Finsupp.single i 1) < 0 ∧ g₂ = cs.dualRepresentation (cs.simple i) g₁ := Iff.rfl

/-- Termination of Tits' greedy chamber-reduction algorithm on the Tits cone: every functional
`g ∈ cs.titsCone` is accessible under the step relation `g₁ ↦ g₂`. -/
theorem acc_isTitsReductionStep_of_mem_titsCone {g : Module.Dual ℝ (B →₀ ℝ)}
    (hg : g ∈ cs.titsCone) :
    Acc (fun g₂ g₁ ↦ cs.IsTitsReductionStep g₁ g₂) g := by
  obtain ⟨u, hu⟩ := cs.mem_titsCone.mp hg
  have hw_fund : cs.dualRepresentation u⁻¹ g ∈ cs.fundamentalChamber := by
    rw [cs.chamber_def] at hu
    obtain ⟨ψ, hψ, rfl⟩ := hu
    simpa [← mul_apply_eq_comp, ← map_mul] using hψ
  clear hg hu
  generalize hn : cs.length u⁻¹ = n
  induction n using Nat.strong_induction_on generalizing g u with
  | _ n ih =>
    refine Acc.intro g fun g₂ hstep ↦ ?_
    obtain ⟨i, hi, rfl⟩ := hstep
    have hlt : cs.length (u⁻¹ * cs.simple i) < n :=
      hn ▸ cs.length_mul_simple_lt_of_apply_neg hw_fund hi
    refine ih (cs.length (u⁻¹ * cs.simple i)) hlt (cs.simple i * u) ?_ ?_
    · rw [mul_inv_rev, cs.inv_simple, ← mul_apply_eq_comp, ← map_mul, mul_assoc,
        cs.simple_mul_simple_self, mul_one]
      exact hw_fund
    · rw [mul_inv_rev, cs.inv_simple]

/-- Any functional admitting an infinite sequence of Tits greedy chamber-reduction steps lies
outside the Tits cone. -/
theorem notMem_titsCone_of_infinite_titsReduction {g : Module.Dual ℝ (B →₀ ℝ)}
    (f : ℕ → Module.Dual ℝ (B →₀ ℝ)) (h0 : f 0 = g)
    (hstep : ∀ n, cs.IsTitsReductionStep (f n) (f (n + 1))) :
    g ∉ cs.titsCone := by
  intro hg
  have hacc : ∀ n, Acc (fun g₂ g₁ ↦ cs.IsTitsReductionStep g₁ g₂) (f n) → False := by
    have key : ∀ x, Acc (fun g₂ g₁ ↦ cs.IsTitsReductionStep g₁ g₂) x →
        ∀ n, f n = x → False := by
      intro x hx
      induction hx with
      | intro x _ ih =>
        intro n hfn
        exact ih (f (n + 1)) (hfn ▸ hstep n) (n + 1) rfl
    intro n haccn
    exact key (f n) haccn n rfl
  exact hacc 0 (h0 ▸ cs.acc_isTitsReductionStep_of_mem_titsCone hg)

/-- A finite greedy Tits reduction sequence starting at `g`: each successive letter `i` in the list
is a simple index on which the current functional is strictly negative, followed by applying
`cs.dualRepresentation (cs.simple i)`. -/
inductive IsTitsReductionSeq : Module.Dual ℝ (B →₀ ℝ) → List B → Prop
  | nil (g : Module.Dual ℝ (B →₀ ℝ)) : IsTitsReductionSeq g []
  | cons {g : Module.Dual ℝ (B →₀ ℝ)} {i : B} {l : List B}
      (hi : g (Finsupp.single i 1) < 0)
      (hl : IsTitsReductionSeq (cs.dualRepresentation (cs.simple i) g) l) :
      IsTitsReductionSeq g (i :: l)

@[simp]
theorem isTitsReductionSeq_nil (g : Module.Dual ℝ (B →₀ ℝ)) :
    cs.IsTitsReductionSeq g [] :=
  IsTitsReductionSeq.nil g

@[simp]
theorem isTitsReductionSeq_cons {g : Module.Dual ℝ (B →₀ ℝ)} {i : B} {l : List B} :
    cs.IsTitsReductionSeq g (i :: l) ↔
      g (Finsupp.single i 1) < 0 ∧
        cs.IsTitsReductionSeq (cs.dualRepresentation (cs.simple i) g) l :=
  ⟨fun h ↦ by cases h with | cons hi hl => exact ⟨hi, hl⟩,
   fun ⟨hi, hl⟩ ↦ IsTitsReductionSeq.cons hi hl⟩

/-- A functional `g` belongs to `cs.titsCone` if and only if there exists a finite greedy Tits
reduction sequence `l` carrying `g` into the closed fundamental chamber `cs.fundamentalChamber`. -/
theorem mem_titsCone_iff_exists_titsReductionSeq {g : Module.Dual ℝ (B →₀ ℝ)} :
    g ∈ cs.titsCone ↔
      ∃ l : List B, cs.IsTitsReductionSeq g l ∧
        cs.dualRepresentation (cs.wordProd l.reverse) g ∈ cs.fundamentalChamber := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have hacc := cs.acc_isTitsReductionStep_of_mem_titsCone hg
    clear hg
    induction hacc with
    | intro x _ ih =>
      by_cases hfund : x ∈ cs.fundamentalChamber
      · exact ⟨[], IsTitsReductionSeq.nil x, by simpa using hfund⟩
      · rw [cs.mem_fundamentalChamber, not_forall] at hfund
        obtain ⟨i, hi⟩ := hfund
        have hlt : x (Finsupp.single i 1) < 0 := lt_of_not_ge hi
        obtain ⟨l, hl, hch⟩ := ih (cs.dualRepresentation (cs.simple i) x) ⟨i, hlt, rfl⟩
        refine ⟨i :: l, IsTitsReductionSeq.cons hlt hl, ?_⟩
        rw [List.reverse_cons, cs.wordProd_append, cs.wordProd_singleton,
          map_mul, mul_apply_eq_comp]
        exact hch
  · rintro ⟨l, -, hch⟩
    refine cs.mem_titsCone.mpr ⟨(cs.wordProd l.reverse)⁻¹, ?_⟩
    rw [cs.chamber_def]
    refine ⟨cs.dualRepresentation (cs.wordProd l.reverse) g, hch, ?_⟩
    simp [← mul_apply_eq_comp, ← map_mul]

end TitsReduction

end CoxeterSystem

/-! ### Non-vacuity witnesses: type `A₂` and infinite dihedral `I₂(∞)` -/

namespace CoxeterMatrix

/-- Positive witness: the canonical bilinear form of `CoxeterMatrix.A 2` is positive definite. -/
theorem isPosDefGeometricForm_A_two : (CoxeterMatrix.A 2).IsPosDefGeometricForm :=
  (TauCeti.permCoxeterSystem 3).isPosDefGeometricForm_of_finite

/-- Negative witness: the canonical bilinear form of `CoxeterMatrix.infiniteDihedral` is not
positive definite, witnessed explicitly by `v = α₀ + α₁ ≠ 0` with `B(v, v) = 0`. -/
theorem not_isPosDefGeometricForm_infiniteDihedral :
    ¬ CoxeterMatrix.infiniteDihedral.IsPosDefGeometricForm := by
  intro hpos
  let v : Fin 2 →₀ ℝ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval := DFunLike.congr_fun h0 0
    simp [v] at hval
  have hlt := hpos v hv_ne
  have hzero : CoxeterMatrix.infiniteDihedral.geometricForm v v = 0 := by
    simp only [v, map_add, LinearMap.add_apply, geometricForm_single_single,
      infiniteDihedral_apply]
    norm_num [Real.cos_pi, Real.cos_zero]
  linarith

end CoxeterMatrix

namespace CoxeterSystem

/-- Positive witness for Tits' greedy chamber-reduction algorithm on `TauCeti.permCoxeterSystem 3`:
for `g = cs.dualRepresentation (cs.simple 0) φ₀` (with `φ₀(αᵢ) = 1`), the one-step sequence `[0]`
is a valid greedy reduction carrying `g` into `cs.fundamentalChamber`. -/
theorem isTitsReductionSeq_permCoxeterSystem_three :
    let cs := TauCeti.permCoxeterSystem 3
    let φ₀ : Module.Dual ℝ (Fin 2 →₀ ℝ) := Finsupp.linearCombination ℝ (fun _ ↦ (1 : ℝ))
    let g := cs.dualRepresentation (cs.simple 0) φ₀
    cs.IsTitsReductionSeq g [0] ∧
      cs.dualRepresentation (cs.wordProd [0].reverse) g ∈ cs.fundamentalChamber := by
  let cs := TauCeti.permCoxeterSystem 3
  let φ₀ : Module.Dual ℝ (Fin 2 →₀ ℝ) := Finsupp.linearCombination ℝ (fun _ ↦ (1 : ℝ))
  let g := cs.dualRepresentation (cs.simple 0) φ₀
  have hneg : g (Finsupp.single 0 1) < 0 := by
    simp only [g, dualRepresentation_apply, cs.inv_simple, cs.geometricRepresentation_simple,
      CoxeterMatrix.geometricReflection_apply_single_self, map_neg, φ₀,
      Finsupp.linearCombination_single, smul_eq_mul, mul_one]
    norm_num
  have hback : cs.dualRepresentation (cs.simple 0) g = φ₀ := by
    simp [g, ← mul_apply_eq_comp, ← map_mul]
  refine ⟨IsTitsReductionSeq.cons hneg (IsTitsReductionSeq.nil _), ?_⟩
  rw [List.reverse_singleton, cs.wordProd_singleton, hback, cs.mem_fundamentalChamber]
  intro i
  simp [φ₀]

end CoxeterSystem

end
