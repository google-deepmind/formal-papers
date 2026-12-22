module

public import PaperLib.Analysis.SequenceSpace.JamesTreeAmbient

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Order-Convex Projections and Subtree `ℓ₂`-Sums on James's Dyadic Tree Space

This module develops contractive order-convex coordinate projections
(`PaperLib.SequenceSpace.jtProj`, `PaperLib.SequenceSpace.jtProjLt`,
`PaperLib.SequenceSpace.jtProjGe`, `PaperLib.SequenceSpace.jtSubtreeProj`), level-truncation norm
convergence (`PaperLib.SequenceSpace.tendsto_jtProjLt`), and the exact `ℓ₂`-sum identities for
pairwise prefix-incomparable subtrees in `PaperLib.SequenceSpace.TreeSpace Bool` and
`StrongDual ℝ (PaperLib.SequenceSpace.TreeSpace Bool)` under standard Lean axioms.

## Main definitions

- `PaperLib.SequenceSpace.IsOrderConvex`, `PaperLib.SequenceSpace.jtProj`,
  `PaperLib.SequenceSpace.jtProjLt`, `PaperLib.SequenceSpace.jtProjGe`,
  `PaperLib.SequenceSpace.jtSubtreeProj`: order-convex coordinate projections and level/subtree
  specializations.
- `PaperLib.SequenceSpace.jtLevel`, `PaperLib.SequenceSpace.jtNodesLt`,
  `PaperLib.SequenceSpace.PairwiseIncomparable`: finite level sets and prefix-incomparability.

## Main results

- `PaperLib.SequenceSpace.isDyadicSegment_filter_orderConvex`,
  `PaperLib.SequenceSpace.jtProj_apply`, `PaperLib.SequenceSpace.norm_jtProj_le`,
  `PaperLib.SequenceSpace.jtProjLt_add_jtProjGe`, `PaperLib.SequenceSpace.jtProjLt_eq_sum`,
  `PaperLib.SequenceSpace.jtProjGe_eq_sum_subtreeProj`, `PaperLib.SequenceSpace.tendsto_jtProjLt`,
  `PaperLib.SequenceSpace.exists_finSupp_norm_one_approx`: projection contractivity, level
  decompositions, and finitely supported norming approximations.
- `PaperLib.SequenceSpace.sum_sq_norm_jtSubtreeProj_le`,
  `PaperLib.SequenceSpace.norm_sum_of_support_subtree`,
  `PaperLib.SequenceSpace.norm_sum_jtBasisVec_of_incomparable`,
  `PaperLib.SequenceSpace.norm_sum_comp_jtSubtreeProj_sq`,
  `PaperLib.SequenceSpace.sum_sq_norm_comp_jtSubtreeProj_le`,
  `PaperLib.SequenceSpace.norm_comp_jtProjGe_sq`,
  `PaperLib.SequenceSpace.norm_comp_jtSubtreeProj_children_le`,
  `PaperLib.SequenceSpace.norm_comp_jtProjGe_antitone`: exact `ℓ₂`-sum identities on `JT` and
  `JT^*`.

## References

* R. C. James, *A separable somewhat reflexive Banach space with nonseparable dual*,
  Bull. Amer. Math. Soc. 80 (1974), 738–743.
* J. Lindenstrauss and C. Stegall, *Examples of separable spaces which do not contain `ℓ₁` and
  whose duals are non-separable*, Studia Math. 54 (1975), 81–105.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace PaperLib.SequenceSpace

/-! ### Section 1: Order-Convex Coordinate Projections and Level Truncations -/

/-- A subset `C ⊆ List Bool` is **order-convex** for the prefix order if every node between two
elements of `C` also belongs to `C`. -/
def IsOrderConvex (C : Set (List Bool)) : Prop :=
  ∀ s u t : List Bool, s ∈ C → t ∈ C → s <+: u → u <+: t → u ∈ C

/-- Unapplied definitional characterization of `SequenceSpace.IsOrderConvex`. -/
theorem isOrderConvex_def : IsOrderConvex = fun C : Set (List Bool) ↦
    ∀ s u t : List Bool, s ∈ C → t ∈ C → s <+: u → u <+: t → u ∈ C := by rfl

/-- Intersection of a dyadic segment with an order-convex set is a dyadic segment if nonempty. -/
theorem isDyadicSegment_filter_orderConvex {S : Finset (List Bool)} {C : Set (List Bool)}
    [DecidablePred (· ∈ C)] (hS : IsTreeSegment S) (hC : IsOrderConvex C)
    (hne : (S.filter (· ∈ C)).Nonempty) : IsTreeSegment (S.filter (· ∈ C)) := by
  obtain ⟨_, s, t, _, hSmem⟩ := isTreeSegment_iff.mp hS
  let T := S.filter (· ∈ C)
  obtain ⟨s', hs'_mem, hs'_min⟩ := Finset.exists_min_image T List.length hne
  obtain ⟨t', ht'_mem, ht'_max⟩ := Finset.exists_max_image T List.length hne
  have hs'_S : s' ∈ S := (Finset.mem_filter.mp hs'_mem).1
  have ht'_S : t' ∈ S := (Finset.mem_filter.mp ht'_mem).1
  have hs'_C : s' ∈ C := (Finset.mem_filter.mp hs'_mem).2
  have ht'_C : t' ∈ C := (Finset.mem_filter.mp ht'_mem).2
  have hs'_pre : s <+: s' ∧ s' <+: t := (hSmem s').mp hs'_S
  have ht'_pre : s <+: t' ∧ t' <+: t := (hSmem t').mp ht'_S
  have hs't' : s' <+: t' :=
    prefix_of_prefix_of_length_le hs'_pre.2 ht'_pre.2 (hs'_min t' ht'_mem)
  refine isTreeSegment_iff.mpr ⟨hne, s', t', hs't', fun u ↦ ⟨fun hu ↦ ?_, fun ⟨hu1, hu2⟩ ↦ ?_⟩⟩
  · have hu_S : u ∈ S := (Finset.mem_filter.mp hu).1
    have hu_pre : s <+: u ∧ u <+: t := (hSmem u).mp hu_S
    exact ⟨prefix_of_prefix_of_length_le hs'_pre.2 hu_pre.2 (hs'_min u hu),
      prefix_of_prefix_of_length_le hu_pre.2 ht'_pre.2 (ht'_max u hu)⟩
  · exact Finset.mem_filter.mpr
      ⟨(hSmem u).mpr ⟨hs'_pre.1.trans hu1, hu2.trans ht'_pre.2⟩, hC s' u t' hs'_C ht'_C hu1 hu2⟩

private lemma jtSegmentSqSum_restrict_orderConvex {C : Set (List Bool)} [DecidablePred (· ∈ C)]
    (hC : IsOrderConvex C) (x : List Bool → ℝ) (hx : MemTreeAmbient x)
    (F : Finset (Finset (List Bool))) (hseg : ∀ S ∈ F, IsTreeSegment S)
    (hdisj : (F : Set (Finset (List Bool))).PairwiseDisjoint id) :
    treeSegmentSqSum F (fun u ↦ if u ∈ C then x u else 0) ≤ treeAmbientNorm x := by
  classical
  let Fpos := F.filter fun S ↦ (S.filter (· ∈ C)).Nonempty
  let F' := Fpos.image fun S ↦ S.filter (· ∈ C)
  have hF'_seg : ∀ T ∈ F', IsTreeSegment T := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    exact isDyadicSegment_filter_orderConvex (hseg S (Finset.mem_filter.mp hS).1) hC
      (Finset.mem_filter.mp hS).2
  have hF'_inj : Set.InjOn (fun S : Finset (List Bool) ↦ S.filter (· ∈ C)) (Fpos : Set _) := by
    intro S₁ hS₁ S₂ hS₂ heq
    dsimp only at heq
    by_contra hne
    have hdisjS := hdisj (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 hne
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hS₁).2
    have hu1 : u ∈ S₁ := (Finset.mem_filter.mp hu).1
    have hu2 : u ∈ S₂ := (Finset.mem_filter.mp (heq ▸ hu)).1
    exact Finset.disjoint_left.mp hdisjS hu1 hu2
  have hF'_disj : (F' : Set (Finset (List Bool))).PairwiseDisjoint id := by
    intro T₁ hT₁ T₂ hT₂ hne
    obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hT₁
    obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hT₂
    have hSne : S₁ ≠ S₂ := fun h ↦ hne (congrArg _ h)
    have hdisjS := hdisj (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 hSne
    exact Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      Finset.disjoint_left.mp hdisjS (Finset.mem_filter.mp hu1).1 (Finset.mem_filter.mp hu2).1
  have hsum_eq : ∑ S ∈ F, (∑ u ∈ S, if u ∈ C then x u else 0) ^ 2 =
      ∑ T ∈ F', (∑ u ∈ T, x u) ^ 2 := by
    have h1 : ∑ S ∈ F, (∑ u ∈ S, if u ∈ C then x u else 0) ^ 2 =
        ∑ S ∈ Fpos, (∑ u ∈ S.filter (· ∈ C), x u) ^ 2 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun S ↦ (S.filter (· ∈ C)).Nonempty) F)]
      · refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hEq : (∑ u ∈ S, if u ∈ C then x u else 0) = ∑ u ∈ S.filter (· ∈ C), x u :=
          (Finset.sum_filter _ _).symm
        rw [hEq]
      · intro S hS hnot
        have hemp : S.filter (· ∈ C) = ∅ := by
          rw [Finset.mem_filter] at hnot
          exact Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ hnot ⟨hS, hne⟩
        have hzero : (∑ u ∈ S, if u ∈ C then x u else 0) = 0 := by
          have hEq : (∑ u ∈ S, if u ∈ C then x u else 0) = ∑ u ∈ S.filter (· ∈ C), x u :=
            (Finset.sum_filter _ _).symm
          rw [hEq, hemp]; simp
        rw [hzero, sq, mul_zero]
    rw [h1, Finset.sum_image (fun S₁ hS₁ S₂ hS₂ h ↦ hF'_inj hS₁ hS₂ h)]
  rw [treeSegmentSqSum_apply, hsum_eq, ← treeSegmentSqSum_apply]
  exact treeSegmentSqSum_le_treeAmbientNorm hx F' hF'_seg hF'_disj

private def jtAmbientProj (C : Set (List Bool)) (hC : IsOrderConvex C) :
    (TreeAmbient Bool) →L[ℝ] (TreeAmbient Bool) := by
  classical
  exact LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun u ↦ if u ∈ C then x u else 0,
        memTreeAmbient_of_bound (jtSegmentSqSum_restrict_orderConvex hC x.val x.property)⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun u ↦ by
        change (if u ∈ C then x u + y u else 0) =
          (if u ∈ C then x u else 0) + (if u ∈ C then y u else 0)
        split_ifs <;> simp)
      map_smul' := fun c x ↦ Subtype.ext (funext fun u ↦ by
        change (if u ∈ C then c * x u else 0) = c * (if u ∈ C then x u else 0)
        split_ifs <;> simp) }
    1 (fun x ↦ by
      have : Nonempty {F : Finset (Finset (List Bool)) //
          (∀ S ∈ F, IsTreeSegment S) ∧ (F : Set (Finset (List Bool))).PairwiseDisjoint id} :=
        ⟨⟨∅, by simp, by simp⟩⟩
      rw [one_mul, norm_treeAmbient_eq, norm_treeAmbient_eq, treeAmbientNorm_apply]
      exact ciSup_le fun F ↦ jtSegmentSqSum_restrict_orderConvex hC x.val x.property F.val
          F.property.1 F.property.2)

private lemma norm_jtAmbientProj_le (C : Set (List Bool)) (hC : IsOrderConvex C) :
    ‖jtAmbientProj C hC‖ ≤ 1 := by
  classical
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma jtAmbientProj_apply (C : Set (List Bool)) (hC : IsOrderConvex C)
    (x : (TreeAmbient Bool)) (u : List Bool) [Decidable (u ∈ C)] :
    jtAmbientProj C hC x u = if u ∈ C then x u else 0 := by
  change (@ite _ (u ∈ C) (Classical.propDecidable _) (x u) 0) = if u ∈ C then x u else 0
  by_cases h : u ∈ C <;> simp [h]

private lemma jtAmbientProj_mem_jt (C : Set (List Bool)) (hC : IsOrderConvex C)
    (x : (TreeSpace Bool)) :
    jtAmbientProj C hC x.val ∈
      (Submodule.span ℝ (Set.range fun s : List Bool ↦ treeSingle s 1)).topologicalClosure := by
  classical
  let Sspan : Submodule ℝ (TreeAmbient Bool) :=
    Submodule.span ℝ (Set.range fun s : List Bool ↦ treeSingle s 1)
  have hmaps : Set.MapsTo (jtAmbientProj C hC) (Sspan : Set (TreeAmbient Bool))
      (Sspan.topologicalClosure : Set (TreeAmbient Bool)) := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨s, rfl⟩
      by_cases hs : s ∈ C
      · have heq : jtAmbientProj C hC (treeSingle s 1) = treeSingle s 1 := by
          apply Subtype.ext; funext u
          change jtAmbientProj C hC (treeSingle s 1) u = treeSingle s 1 u
          rw [jtAmbientProj_apply]
          by_cases hus : u = s
          · subst hus; simp [hs]
          · simp [hus]
        rw [heq]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s, rfl⟩)
      · have heq : jtAmbientProj C hC (treeSingle s 1) = 0 := by
          apply Subtype.ext; funext u
          change jtAmbientProj C hC (treeSingle s 1) u = 0
          rw [jtAmbientProj_apply]
          by_cases hus : u = s
          · subst hus; simp [hs]
          · simp [hus]
        rw [heq]; exact Submodule.zero_mem _
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu
  have hcl := hmaps.closure (jtAmbientProj C hC).continuous
  have hxcl : x.val ∈ closure (Sspan : Set (TreeAmbient Bool)) := x.property
  have hmem : jtAmbientProj C hC x.val ∈ closure (Sspan.topologicalClosure : Set (TreeAmbient Bool))
    :=
    hcl hxcl
  rwa [(Submodule.isClosed_topologicalClosure Sspan).closure_eq] at hmem

/-- Contractive coordinate projection on `TreeSpace Bool` onto an order-convex subset `C`. -/
def jtProj (C : Set (List Bool)) (hC : IsOrderConvex C) :
    (TreeSpace Bool) →L[ℝ] (TreeSpace Bool) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨jtAmbientProj C hC x.val, jtAmbientProj_mem_jt C hC x⟩
      map_add' := fun x y ↦ Subtype.ext ((jtAmbientProj C hC).map_add x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext ((jtAmbientProj C hC).map_smul c x.val) }
    1 (fun x ↦ by
      rw [one_mul]
      change ‖jtAmbientProj C hC x.val‖ ≤ ‖x.val‖
      have hop : ‖jtAmbientProj C hC‖ ≤ 1 := norm_jtAmbientProj_le C hC
      exact (ContinuousLinearMap.le_opNorm (jtAmbientProj C hC) x.val).trans
        (mul_le_of_le_one_left (norm_nonneg x.val) hop))

/-- Coordinate evaluation of `SequenceSpace.jtProj`. -/
theorem jtProj_apply (C : Set (List Bool)) (hC : IsOrderConvex C) (x : (TreeSpace Bool))
    (u : List Bool) [Decidable (u ∈ C)] :
    jtProj C hC x u = if u ∈ C then x u else 0 :=
  jtAmbientProj_apply C hC x.val u

/-- Operator norm bound `‖jtProj C hC‖ ≤ 1`. -/
theorem norm_jtProj_le (C : Set (List Bool)) (hC : IsOrderConvex C) : ‖jtProj C hC‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Norm contraction `‖jtProj C hC x‖ ≤ ‖x‖`. -/
theorem norm_jtProj_apply_le (C : Set (List Bool)) (hC : IsOrderConvex C) (x : (TreeSpace Bool)) :
    ‖jtProj C hC x‖ ≤ ‖x‖ :=
  (ContinuousLinearMap.le_opNorm (jtProj C hC) x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (norm_jtProj_le C hC))

/-- Action of `jtProj C hC` on a node basis vector. -/
theorem jtProj_jtBasisVec (C : Set (List Bool)) (hC : IsOrderConvex C) (s : List Bool)
    [Decidable (s ∈ C)] :
    jtProj C hC (treeBasisVec s) = if s ∈ C then treeBasisVec s else 0 := by
  apply treeSpace_ext; intro u
  classical
  rw [jtProj_apply]
  by_cases hs : s ∈ C <;> by_cases hus : u = s <;> simp [hs, hus]

/-- Idempotence of `jtProj C hC`. -/
theorem jtProj_idem (C : Set (List Bool)) (hC : IsOrderConvex C) (x : (TreeSpace Bool)) :
    jtProj C hC (jtProj C hC x) = jtProj C hC x := by
  apply treeSpace_ext; intro u
  classical
  rw [jtProj_apply, jtProj_apply]; split_ifs <;> rfl

/-- Composition of nested order-convex projections. -/
theorem jtProj_comp_of_subset {C₁ C₂ : Set (List Bool)} (h₁ : IsOrderConvex C₁)
    (h₂ : IsOrderConvex C₂) (hsub : C₁ ⊆ C₂) (x : (TreeSpace Bool)) :
    jtProj C₁ h₁ (jtProj C₂ h₂ x) = jtProj C₁ h₁ x := by
  apply treeSpace_ext; intro u
  classical
  rw [jtProj_apply, jtProj_apply, jtProj_apply]
  by_cases hu : u ∈ C₁
  · simp [hu, hsub hu]
  · simp [hu]

/-- Order-convexity of `{u | u.length < n}`. -/
theorem isOrderConvex_length_lt (n : ℕ) : IsOrderConvex {u : List Bool | u.length < n} :=
  fun _ _ _ _ ht _ hut ↦ lt_of_le_of_lt hut.length_le ht

/-- Order-convexity of `{u | n ≤ u.length}`. -/
theorem isOrderConvex_length_ge (n : ℕ) : IsOrderConvex {u : List Bool | n ≤ u.length} :=
  fun _ _ _ hs _ hsu _ ↦ le_trans hs hsu.length_le

/-- Order-convexity of the subtree `{u | v <+: u}`. -/
theorem isOrderConvex_subtree (v : List Bool) : IsOrderConvex {u : List Bool | v <+: u} :=
  fun _ _ _ hs _ hsu _ ↦ hs.trans hsu

/-- Coordinate projection onto levels `< n`. -/
def jtProjLt (n : ℕ) : (TreeSpace Bool) →L[ℝ] (TreeSpace Bool) :=
  jtProj {u : List Bool | u.length < n} (isOrderConvex_length_lt n)

/-- Coordinate projection onto levels `≥ n`. -/
def jtProjGe (n : ℕ) : (TreeSpace Bool) →L[ℝ] (TreeSpace Bool) :=
  jtProj {u : List Bool | n ≤ u.length} (isOrderConvex_length_ge n)

/-- Coordinate projection onto the subtree rooted at `v : List Bool`. -/
def jtSubtreeProj (v : List Bool) : (TreeSpace Bool) →L[ℝ] (TreeSpace Bool) :=
  jtProj {u : List Bool | v <+: u} (isOrderConvex_subtree v)

/-- Coordinate formula for `SequenceSpace.jtProjLt`. -/
@[simp] theorem jtProjLt_apply (n : ℕ) (x : (TreeSpace Bool)) (u : List Bool) :
    jtProjLt n x u = if u.length < n then x u else 0 :=
  jtProj_apply _ _ x u

/-- Coordinate formula for `SequenceSpace.jtProjGe`. -/
@[simp] theorem jtProjGe_apply (n : ℕ) (x : (TreeSpace Bool)) (u : List Bool) :
    jtProjGe n x u = if n ≤ u.length then x u else 0 :=
  jtProj_apply _ _ x u

/-- Coordinate formula for `SequenceSpace.jtSubtreeProj`. -/
@[simp] theorem jtSubtreeProj_apply (v : List Bool) (x : (TreeSpace Bool)) (u : List Bool) :
    jtSubtreeProj v x u = if v <+: u then x u else 0 :=
  jtProj_apply _ _ x u

/-- Norm bound `‖jtProjLt n x‖ ≤ ‖x‖`. -/
theorem norm_jtProjLt_apply_le (n : ℕ) (x : (TreeSpace Bool)) : ‖jtProjLt n x‖ ≤ ‖x‖ :=
  norm_jtProj_apply_le _ _ x

/-- Norm bound `‖jtProjGe n x‖ ≤ ‖x‖`. -/
theorem norm_jtProjGe_apply_le (n : ℕ) (x : (TreeSpace Bool)) : ‖jtProjGe n x‖ ≤ ‖x‖ :=
  norm_jtProj_apply_le _ _ x

/-- Norm bound `‖jtSubtreeProj v x‖ ≤ ‖x‖`. -/
theorem norm_jtSubtreeProj_apply_le (v : List Bool) (x : (TreeSpace Bool)) :
    ‖jtSubtreeProj v x‖ ≤ ‖x‖ :=
  norm_jtProj_apply_le _ _ x

/-- Decomposition `jtProjLt n x + jtProjGe n x = x`. -/
theorem jtProjLt_add_jtProjGe (n : ℕ) (x : (TreeSpace Bool)) :
    jtProjLt n x + jtProjGe n x = x := by
  apply treeSpace_ext; intro u
  rw [treeSpace_add_apply, jtProjLt_apply, jtProjGe_apply]
  by_cases h : u.length < n
  · have hge : ¬ n ≤ u.length := not_le.mpr h
    simp [h, hge]
  · have hge : n ≤ u.length := not_lt.mp h
    simp [h, hge]

/-- The finite set of dyadic tree nodes at level `n` (words of length `n`). -/
def jtLevel (n : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).image List.ofFn

/-- Membership characterization for `SequenceSpace.jtLevel`. -/
@[simp] theorem mem_jtLevel {n : ℕ} {v : List Bool} : v ∈ jtLevel n ↔ v.length = n := by
  simp only [jtLevel, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨f, hf⟩ ↦ by rw [← hf, List.length_ofFn], fun hlen ↦ ?_⟩
  refine ⟨fun i : Fin n ↦ v[i.val]'(by omega), ?_⟩
  exact List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ by simp

/-- Cardinality of `jtLevel n` is `2 ^ n`. -/
theorem card_jtLevel (n : ℕ) : (jtLevel n).card = 2 ^ n := by
  rw [jtLevel, Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The finite set of dyadic tree nodes of length strictly less than `n`. -/
def jtNodesLt (n : ℕ) : Finset (List Bool) :=
  (Finset.range n).biUnion jtLevel

/-- Membership characterization for `SequenceSpace.jtNodesLt`. -/
@[simp] theorem mem_jtNodesLt {n : ℕ} {v : List Bool} : v ∈ jtNodesLt n ↔ v.length < n := by
  simp [jtNodesLt]

/-- Cardinality bound for `jtNodesLt n`. -/
theorem card_jtNodesLt_le (n : ℕ) : (jtNodesLt n).card ≤ 2 ^ n := by
  calc (jtNodesLt n).card
      ≤ ∑ k ∈ Finset.range n, (jtLevel k).card := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range n, 2 ^ k := Finset.sum_congr rfl fun k _ ↦ card_jtLevel k
    _ ≤ 2 ^ n := by
        induction n with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, pow_succ]
            omega

/-- Finite basis expansion of `jtProjLt n x`. -/
theorem jtProjLt_eq_sum (n : ℕ) (x : (TreeSpace Bool)) :
    jtProjLt n x = ∑ u ∈ jtNodesLt n, x u • treeBasisVec u := by
  apply treeSpace_ext; intro s
  rw [jtProjLt_apply, treeSpace_sum_apply]
  by_cases hs : s.length < n
  · simp only [hs, ↓reduceIte]
    rw [Finset.sum_eq_single s]
    · simp
    · intro u _ hus; simp [Ne.symm hus]
    · intro hnot; exact absurd (mem_jtNodesLt.mpr hs) hnot
  · simp only [hs, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hus : s ≠ u := fun h ↦ hs (h ▸ mem_jtNodesLt.mp hu)
    simp [hus]

/-- Level-`n` subtree decomposition of `jtProjGe n x`. -/
theorem jtProjGe_eq_sum_subtreeProj (n : ℕ) (x : (TreeSpace Bool)) :
    jtProjGe n x = ∑ v ∈ jtLevel n, jtSubtreeProj v x := by
  apply treeSpace_ext; intro s
  rw [jtProjGe_apply, treeSpace_sum_apply]
  by_cases hs : n ≤ s.length
  · simp only [hs, ↓reduceIte]
    rw [Finset.sum_eq_single (s.take n)]
    · have hpre : s.take n <+: s := List.take_prefix n s
      simp [hpre]
    · intro v hv hne
      have hnot : ¬ (v <+: s) := fun hpre ↦ by
        apply hne
        rw [prefix_iff_take_eq] at hpre
        rw [mem_jtLevel.mp hv] at hpre
        exact hpre.2.symm
      simp [hnot]
    · intro hnot
      exact absurd (mem_jtLevel.mpr (List.length_take_of_le hs)) hnot
  · simp only [hs, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hnot : ¬ (v <+: s) := fun hpre ↦ by
      have hle := hpre.length_le; rw [mem_jtLevel.mp hv] at hle; exact hs hle
    simp [hnot]

/-- Level truncations `jtProjLt n x` converge in norm to `x` for every `x : (TreeSpace Bool)`. -/
theorem tendsto_jtProjLt (x : (TreeSpace Bool)) :
    Tendsto (fun n : ℕ ↦ jtProjLt n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hspan_ev : ∀ y ∈ Submodule.span ℝ (Set.range fun s : List Bool ↦ treeSingle s 1),
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u : List Bool, n ≤ u.length → y u = 0 := fun y hy ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨s, rfl⟩
      refine ⟨s.length + 1, fun n hn u hu ↦ ?_⟩
      have hne : u ≠ s := fun h ↦ by subst h; omega
      simp [hne]
    · exact ⟨0, fun _ _ _ _ ↦ rfl⟩
    · rintro u v _ _ ⟨Nu, hNu⟩ ⟨Nv, hNv⟩
      refine ⟨max Nu Nv, fun n hn w hw ↦ ?_⟩
      rw [treeAmbient_add_apply, hNu n ((le_max_left _ _).trans hn) w hw,
        hNv n ((le_max_right _ _).trans hn) w hw, add_zero]
    · rintro c u _ ⟨Nu, hNu⟩
      refine ⟨Nu, fun n hn w hw ↦ ?_⟩
      rw [treeAmbient_smul_apply, hNu n hn w hw, mul_zero]
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp x.property (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hspan_ev y hy_span
  let yJT : (TreeSpace Bool) := ⟨y, Submodule.le_topologicalClosure _ hy_span⟩
  have hxy : ‖x - yJT‖ < ε / 3 := by change ‖x.val - y‖ < ε / 3; simpa [dist_eq_norm] using hy_dist
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hy_eq : jtProjLt n yJT = yJT := by
    apply treeSpace_ext; intro u
    rw [jtProjLt_apply]
    by_cases hu : u.length < n
    · simp only [hu, ↓reduceIte]
    · simp only [hu, ↓reduceIte]; exact (hN₀ n hn u (not_lt.mp hu)).symm
  rw [dist_eq_norm]
  have hsub : jtProjLt n x - x = jtProjLt n (x - yJT) - (x - yJT) := by
    rw [map_sub, hy_eq]; abel
  rw [hsub]
  calc ‖jtProjLt n (x - yJT) - (x - yJT)‖
      ≤ ‖jtProjLt n (x - yJT)‖ + ‖x - yJT‖ := norm_sub_le _ _
    _ ≤ ‖x - yJT‖ + ‖x - yJT‖ := add_le_add (norm_jtProjLt_apply_le n _) le_rfl
    _ < ε := by linarith

/-- Every unit functional on `TreeSpace Bool` almost attains its norm on a finitely supported unit
vector supported strictly below some level `n ≥ 1`. -/
theorem exists_finSupp_norm_one_approx (f : StrongDual ℝ (TreeSpace Bool)) (hf : ‖f‖ = 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ x : (TreeSpace Bool),
      ‖x‖ = 1 ∧ (∀ u : List Bool, n ≤ u.length → x u = 0) ∧ 1 - η ≤ f x := by
  let ε := min (η / 3) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_right _ _
  have hε_le_eta : ε ≤ η / 3 := min_le_left _ _
  have hnot_le : ¬ ‖f‖ ≤ 1 - ε := by linarith
  rw [ContinuousLinearMap.opNorm_le_iff (by linarith)] at hnot_le
  push Not at hnot_le
  obtain ⟨u, hu⟩ := hnot_le
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hu
  let u₁ : (TreeSpace Bool) := ‖u‖⁻¹ • u
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hfu₁_abs : 1 - ε < |f u₁| := by
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hu_pos), ← Real.norm_eq_abs]
    exact (lt_inv_mul_iff₀ hu_pos).mpr (by simpa [mul_comm] using hu)
  let σ : ℝ := if 0 ≤ f u₁ then 1 else -1
  let u₂ : (TreeSpace Bool) := σ • u₁
  have hσ_abs : |σ| = 1 := by
    by_cases h : 0 ≤ f u₁ <;> simp [σ, h]
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hσ_abs, hu₁_norm, one_mul]
  have hfu₂ : 1 - ε < f u₂ := by
    rw [map_smul, smul_eq_mul]
    by_cases h : 0 ≤ f u₁
    · simp only [σ, h, ↓reduceIte, one_mul]
      rwa [abs_of_nonneg h] at hfu₁_abs
    · simp only [σ, h, ↓reduceIte, neg_mul, one_mul]
      push Not at h
      rwa [abs_of_neg h] at hfu₁_abs
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_jtProjLt u₂) ε hε_pos
  let n := max N 1
  have hnN : N ≤ n := le_max_left N 1
  have hdist : ‖jtProjLt n u₂ - u₂‖ < ε := by simpa [dist_eq_norm] using hN n hnN
  have hproj_pos : 0 < ‖jtProjLt n u₂‖ := by
    have htri := norm_sub_norm_le u₂ (jtProjLt n u₂)
    rw [norm_sub_rev] at htri
    linarith
  have hproj_le : ‖jtProjLt n u₂‖ ≤ 1 := (norm_jtProjLt_apply_le n u₂).trans_eq hu₂_norm
  let x : (TreeSpace Bool) := ‖jtProjLt n u₂‖⁻¹ • jtProjLt n u₂
  refine ⟨n, le_max_right N 1, x, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hproj_pos.le),
      inv_mul_cancel₀ hproj_pos.ne']
  · intro w hw
    rw [treeSpace_smul_apply, jtProjLt_apply]
    have hnot : ¬ w.length < n := not_lt.mpr hw
    simp [hnot]
  · have hfp : 1 - 2 * ε ≤ f (jtProjLt n u₂) := by
      have hdiff : |f (jtProjLt n u₂) - f u₂| ≤ ε := by
        rw [← map_sub]
        calc |f (jtProjLt n u₂ - u₂)| = ‖f (jtProjLt n u₂ - u₂)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖f‖ * ‖jtProjLt n u₂ - u₂‖ := ContinuousLinearMap.le_opNorm f _
          _ ≤ 1 * ε := by rw [hf]; linarith
          _ = ε := one_mul ε
      linarith [(abs_le.mp hdiff).1]
    have hfp_nonneg : 0 ≤ f (jtProjLt n u₂) := by linarith
    have hge1 : 1 ≤ ‖jtProjLt n u₂‖⁻¹ := (one_le_inv₀ hproj_pos).mpr hproj_le
    have hfx : f (jtProjLt n u₂) ≤ f x := by
      have hsmul : f x = ‖jtProjLt n u₂‖⁻¹ * f (jtProjLt n u₂) := by
        simp [x, smul_eq_mul]
      rw [hsmul]
      exact le_mul_of_one_le_left hfp_nonneg hge1
    linarith

/-! ### Section 2: Subtree `ℓ₂`-Sum Identities on `TreeSpace Bool` and its Dual -/

/-- A finite set `V` of dyadic tree nodes is **pairwise incomparable** if no distinct nodes in `V`
stand in the prefix relation. -/
def PairwiseIncomparable (V : Finset (List Bool)) : Prop :=
  ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬ (v <+: w)

/-- Unapplied definitional characterization of `SequenceSpace.PairwiseIncomparable`. -/
theorem pairwiseIncomparable_def : PairwiseIncomparable = fun V : Finset (List Bool) ↦
    ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬ (v <+: w) := by rfl

/-- All nodes at the same level `n` are pairwise incomparable. -/
theorem pairwiseIncomparable_jtLevel (n : ℕ) : PairwiseIncomparable (jtLevel n) := by
  intro v hv w hw hne hpre
  have hv_len := mem_jtLevel.mp hv
  have hw_len := mem_jtLevel.mp hw
  obtain ⟨r, hr⟩ := hpre
  have hrl := congrArg List.length hr
  simp only [List.length_append, hv_len, hw_len] at hrl
  exact hne (by simpa [List.eq_nil_of_length_eq_zero (by omega : r.length = 0)] using hr)

/-- Any dyadic segment intersects at most one subtree rooted at a pairwise incomparable family. -/
theorem eq_of_mem_segment_of_prefix_incomparable {V : Finset (List Bool)}
    (hV : PairwiseIncomparable V) {S : Finset (List Bool)} (hS : IsTreeSegment S)
    {v₁ v₂ u₁ u₂ : List Bool} (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V)
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hp₁ : v₁ <+: u₁) (hp₂ : v₂ <+: u₂) : v₁ = v₂ := by
  obtain ⟨_, s, t, _, hSmem⟩ := isTreeSegment_iff.mp hS
  have hv₁t : v₁ <+: t := hp₁.trans ((hSmem u₁).mp hu₁).2
  have hv₂t : v₂ <+: t := hp₂.trans ((hSmem u₂).mp hu₂).2
  by_contra hne
  rcases prefix_total_of_prefix_same hv₁t hv₂t with h | h
  · exact hV v₁ hv₁ v₂ hv₂ hne h
  · exact hV v₂ hv₂ v₁ hv₁ (Ne.symm hne) h

/-- Sum of squared subtree norms is bounded by the squared norm for pairwise incomparable roots. -/
theorem sum_sq_norm_jtSubtreeProj_le {V : Finset (List Bool)} (hV : PairwiseIncomparable V)
    (x : (TreeSpace Bool)) :
    ∑ v ∈ V, ‖jtSubtreeProj v x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  have hε : ∀ ε : ℝ, 0 < ε → ∑ v ∈ V, ‖jtSubtreeProj v x‖ ^ 2 ≤ ‖x‖ ^ 2 + (V.card : ℝ) * ε := by
    intro ε hε
    have hex : ∀ v ∈ V, ∃ F : Finset (Finset (List Bool)),
        (∀ S ∈ F, IsTreeSegment S ∧ ∀ u ∈ S, v <+: u) ∧
        (F : Set (Finset (List Bool))).PairwiseDisjoint id ∧
        ‖jtSubtreeProj v x‖ ^ 2 - ε ≤ ∑ S ∈ F, (∑ u ∈ S, x u) ^ 2 := by
      intro v _
      by_cases h0 : ‖jtSubtreeProj v x‖ = 0
      · exact ⟨∅, by simp, by simp, by simp [h0]; linarith⟩
      · have hpos : 0 < ‖jtSubtreeProj v x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hlt : Real.sqrt (max 0 (‖jtSubtreeProj v x‖ ^ 2 - ε)) < ‖jtSubtreeProj v x‖ := by
          by_cases hsub : ‖jtSubtreeProj v x‖ ^ 2 - ε ≤ 0
          · rw [max_eq_left hsub, Real.sqrt_zero]; exact hpos
          · push Not at hsub
            rw [max_eq_right hsub.le, Real.sqrt_lt' hpos]; linarith
        have hnot_le : ¬ ‖jtSubtreeProj v x‖ ≤ Real.sqrt (max 0 (‖jtSubtreeProj v x‖ ^ 2 - ε)) :=
          not_le.mpr hlt
        rw [norm_treeSpace_le_iff] at hnot_le
        push Not at hnot_le
        obtain ⟨G, hG_seg, hG_disj, hG_gt⟩ := hnot_le
        let Gpos := G.filter fun S ↦ (S.filter (v <+: ·)).Nonempty
        let F := Gpos.image fun S ↦ S.filter (v <+: ·)
        have hF_inj :
            Set.InjOn (fun S : Finset (List Bool) ↦ S.filter (v <+: ·)) (Gpos : Set _) := by
          intro S₁ hS₁ S₂ hS₂ heq
          dsimp only at heq
          by_contra hne
          have hdisj := hG_disj (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 hne
          obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hS₁).2
          exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hu).1
            (Finset.mem_filter.mp (heq ▸ hu)).1
        refine ⟨F, ?_, ?_, ?_⟩
        · intro T hT
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
          exact ⟨isDyadicSegment_filter_orderConvex (hG_seg S (Finset.mem_filter.mp hS).1)
            (isOrderConvex_subtree v) (Finset.mem_filter.mp hS).2,
            fun u hu ↦ (Finset.mem_filter.mp hu).2⟩
        · intro T₁ hT₁ T₂ hT₂ hne
          obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hT₁
          obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hT₂
          have hSne : S₁ ≠ S₂ := fun h ↦ hne (congrArg _ h)
          have hdisj := hG_disj (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 hSne
          exact Finset.disjoint_left.mpr fun u hu1 hu2 ↦
            Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hu1).1 (Finset.mem_filter.mp hu2).1
        · have hsum_eq : ∑ S ∈ G, (∑ u ∈ S, jtSubtreeProj v x u) ^ 2 =
              ∑ T ∈ F, (∑ u ∈ T, x u) ^ 2 := by
            have h1 : ∑ S ∈ G, (∑ u ∈ S, jtSubtreeProj v x u) ^ 2 =
                ∑ S ∈ Gpos, (∑ u ∈ S.filter (v <+: ·), x u) ^ 2 := by
              rw [← Finset.sum_subset
                (Finset.filter_subset (fun S ↦ (S.filter (v <+: ·)).Nonempty) G)]
              · refine Finset.sum_congr rfl fun S _ ↦ ?_
                have hEq : (∑ u ∈ S, jtSubtreeProj v x u) = ∑ u ∈ S.filter (v <+: ·), x u := by
                  simp_rw [jtSubtreeProj_apply]
                  exact (Finset.sum_filter _ _).symm
                rw [hEq]
              · intro S hS hnot
                have hemp : S.filter (v <+: ·) = ∅ :=
                  Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
                    hnot (Finset.mem_filter.mpr ⟨hS, hne⟩)
                have hzero : (∑ u ∈ S, jtSubtreeProj v x u) = 0 := by
                  have hEq : (∑ u ∈ S, jtSubtreeProj v x u) = ∑ u ∈ S.filter (v <+: ·), x u := by
                    simp_rw [jtSubtreeProj_apply]
                    exact (Finset.sum_filter _ _).symm
                  rw [hEq, hemp]; simp
                rw [hzero, sq, mul_zero]
            rw [h1, Finset.sum_image (fun S₁ hS₁ S₂ hS₂ h ↦ hF_inj hS₁ hS₂ h)]
          rw [treeSegmentSqSum_apply, hsum_eq] at hG_gt
          have hsq : max 0 (‖jtSubtreeProj v x‖ ^ 2 - ε) < ∑ T ∈ F, (∑ u ∈ T, x u) ^ 2 := by
            by_contra hle; push Not at hle
            exact not_le.mpr hG_gt (Real.sqrt_le_sqrt hle)
          exact (le_max_right 0 _).trans hsq.le
    choose F hF_seg hF_disj hF_lb using hex
    let Ftot : Finset (Finset (List Bool)) := V.attach.biUnion fun v ↦ F v.val v.property
    have hdisj_v : ∀ v₁ : {v // v ∈ V}, ∀ v₂ : {v // v ∈ V}, v₁ ≠ v₂ →
        Disjoint (F v₁.val v₁.property) (F v₂.val v₂.property) := by
      intro v₁ v₂ hne
      refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_
      obtain ⟨hseg₁, hpre₁⟩ := hF_seg v₁.val v₁.property S hS₁
      obtain ⟨_, hpre₂⟩ := hF_seg v₂.val v₂.property S hS₂
      obtain ⟨u, hu⟩ := (isTreeSegment_iff.mp hseg₁).1
      have heq := eq_of_mem_segment_of_prefix_incomparable hV hseg₁ v₁.property v₂.property hu hu
        (hpre₁ u hu) (hpre₂ u hu)
      exact hne (Subtype.ext heq)
    have hFtot_seg : ∀ S ∈ Ftot, IsTreeSegment S := by
      intro S hS
      obtain ⟨v, _, hSv⟩ := Finset.mem_biUnion.mp hS
      exact (hF_seg v.val v.property S hSv).1
    have hFtot_disj : (Ftot : Set (Finset (List Bool))).PairwiseDisjoint id := by
      intro S₁ hS₁ S₂ hS₂ hne
      obtain ⟨v₁, _, hSv₁⟩ := Finset.mem_biUnion.mp hS₁
      obtain ⟨v₂, _, hSv₂⟩ := Finset.mem_biUnion.mp hS₂
      by_cases hv : v₁ = v₂
      · subst hv; exact hF_disj v₁.val v₁.property hSv₁ hSv₂ hne
      · refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
        have hp₁ := (hF_seg v₁.val v₁.property S₁ hSv₁).2 u hu₁
        have hp₂ := (hF_seg v₂.val v₂.property S₂ hSv₂).2 u hu₂
        rcases prefix_total_of_prefix_same hp₁ hp₂ with h | h
        · exact hV v₁.val v₁.property v₂.val v₂.property (fun heq ↦ hv (Subtype.ext heq)) h
        · exact hV v₂.val v₂.property v₁.val v₁.property (fun heq ↦ hv (Subtype.ext heq.symm)) h
    have hle_norm : treeSegmentSqSum Ftot x ≤ ‖x‖ :=
      treeSegmentSqSum_le_norm x Ftot hFtot_seg hFtot_disj
    have hsq_le : ∑ S ∈ Ftot, (∑ u ∈ S, x u) ^ 2 ≤ ‖x‖ ^ 2 := by
      have hnn : 0 ≤ ∑ S ∈ Ftot, (∑ u ∈ S, x u) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [treeSegmentSqSum_apply] at hle_norm
      have hsq_eq : (Real.sqrt (∑ S ∈ Ftot, (∑ u ∈ S, x u) ^ 2)) ^ 2 =
          ∑ S ∈ Ftot, (∑ u ∈ S, x u) ^ 2 := Real.sq_sqrt hnn
      nlinarith [Real.sqrt_nonneg (∑ S ∈ Ftot, (∑ u ∈ S, x u) ^ 2), norm_nonneg x]
    have hsum_biUnion : ∑ S ∈ Ftot, (∑ u ∈ S, x u) ^ 2 =
        ∑ v ∈ V.attach, ∑ S ∈ F v.val v.property, (∑ u ∈ S, x u) ^ 2 :=
      Finset.sum_biUnion fun v₁ _ v₂ _ hne ↦ hdisj_v v₁ v₂ hne
    have hlb : ∑ v ∈ V, ‖jtSubtreeProj v x‖ ^ 2 - (V.card : ℝ) * ε ≤
        ∑ v ∈ V.attach, ∑ S ∈ F v.val v.property, (∑ u ∈ S, x u) ^ 2 := by
      calc ∑ v ∈ V, ‖jtSubtreeProj v x‖ ^ 2 - (V.card : ℝ) * ε
          = ∑ v ∈ V.attach, (‖jtSubtreeProj v.val x‖ ^ 2 - ε) := by
              rw [Finset.sum_sub_distrib, Finset.sum_attach V (fun v ↦ ‖jtSubtreeProj v x‖ ^ 2)]
              simp [Finset.card_attach]
        _ ≤ ∑ v ∈ V.attach, ∑ S ∈ F v.val v.property, (∑ u ∈ S, x u) ^ 2 :=
              Finset.sum_le_sum fun v _ ↦ hF_lb v.val v.property
    linarith
  by_contra hgt; push Not at hgt
  set d := ∑ v ∈ V, ‖jtSubtreeProj v x‖ ^ 2 - ‖x‖ ^ 2
  have hd : 0 < d := sub_pos.mpr hgt
  have h1 := hε (d / ((V.card : ℝ) + 1)) (by positivity)
  have h2 : (V.card : ℝ) * (d / ((V.card : ℝ) + 1)) < d := by
    have hden : (0 : ℝ) < (V.card : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  linarith

/-- Exact `ℓ₂`-sum norm identity for vectors supported in pairwise incomparable subtrees. -/
theorem norm_sum_of_support_subtree {V : Finset (List Bool)} (hV : PairwiseIncomparable V)
    (x : List Bool → (TreeSpace Bool))
    (hx : ∀ v ∈ V, ∀ u : List Bool, ¬ (v <+: u) → x v u = 0) :
    ‖∑ v ∈ V, x v‖ ^ 2 = ∑ v ∈ V, ‖x v‖ ^ 2 := by
  classical
  have hproj (v : List Bool) (hv : v ∈ V) : jtSubtreeProj v (∑ w ∈ V, x w) = x v := by
    apply treeSpace_ext; intro u
    rw [jtSubtreeProj_apply, treeSpace_sum_apply]
    by_cases hp : v <+: u
    · simp only [hp, ↓reduceIte]
      rw [Finset.sum_eq_single v]
      · intro w hw hne
        have hnot : ¬ (w <+: u) := fun hwu ↦ by
          rcases prefix_total_of_prefix_same hp hwu with h | h
          · exact hV v hv w hw (Ne.symm hne) h
          · exact hV w hw v hv hne h
        exact hx w hw u hnot
      · exact fun h ↦ absurd hv h
    · simp only [hp, ↓reduceIte]
      exact (hx v hv u hp).symm
  have hge : ∑ v ∈ V, ‖x v‖ ^ 2 ≤ ‖∑ v ∈ V, x v‖ ^ 2 := by
    have h := sum_sq_norm_jtSubtreeProj_le hV (∑ w ∈ V, x w)
    exact (Finset.sum_congr rfl fun v hv ↦ by rw [hproj v hv]).symm.trans_le h
  have hle : ‖∑ v ∈ V, x v‖ ≤ Real.sqrt (∑ v ∈ V, ‖x v‖ ^ 2) := by
    rw [norm_treeSpace_le_iff]
    intro F hseg hdisj
    rw [treeSegmentSqSum_apply]
    refine Real.sqrt_le_sqrt ?_
    let bucket (v : List Bool) : Finset (Finset (List Bool)) :=
      F.filter fun S ↦ ∃ u ∈ S, v <+: u
    have hterm (S : Finset (List Bool)) (hS : S ∈ F) :
        (∑ u ∈ S, (∑ v ∈ V, x v) u) ^ 2 =
          ∑ v ∈ V, if S ∈ bucket v then (∑ u ∈ S, x v u) ^ 2 else 0 := by
      by_cases hex : ∃ v ∈ V, S ∈ bucket v
      · obtain ⟨v₀, hv₀, hSv₀⟩ := hex
        obtain ⟨u₀, hu₀S, hu₀p⟩ := (Finset.mem_filter.mp hSv₀).2
        have hsum_v₀ : ∑ u ∈ S, (∑ v ∈ V, x v) u = ∑ u ∈ S, x v₀ u := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [treeSpace_sum_apply, Finset.sum_eq_single v₀]
          · intro w hw hne
            by_cases hwu : w <+: u
            · exact absurd (eq_of_mem_segment_of_prefix_incomparable hV (hseg S hS) hv₀ hw
                hu₀S hu hu₀p hwu) (Ne.symm hne)
            · exact hx w hw u hwu
          · exact fun h ↦ absurd hv₀ h
        rw [hsum_v₀]
        symm
        rw [Finset.sum_eq_single v₀]
        · simp [hSv₀]
        · intro w hw hne
          have hnot : S ∉ bucket w := fun hSw ↦ by
            obtain ⟨u₁, hu₁S, hu₁p⟩ := (Finset.mem_filter.mp hSw).2
            exact hne (eq_of_mem_segment_of_prefix_incomparable hV (hseg S hS) hv₀ hw
              hu₀S hu₁S hu₀p hu₁p).symm
          simp [hnot]
        · exact fun h ↦ absurd hv₀ h
      · push Not at hex
        have hzero : ∑ u ∈ S, (∑ v ∈ V, x v) u = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          rw [treeSpace_sum_apply]
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          have hnot : ¬ (v <+: u) := fun hp ↦ hex v hv (Finset.mem_filter.mpr ⟨hS, u, hu, hp⟩)
          exact hx v hv u hnot
        rw [hzero, sq, mul_zero]
        symm
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        simp [hex v hv]
    calc ∑ S ∈ F, (∑ u ∈ S, (∑ v ∈ V, x v) u) ^ 2
        = ∑ S ∈ F, ∑ v ∈ V, if S ∈ bucket v then (∑ u ∈ S, x v u) ^ 2 else 0 :=
            Finset.sum_congr rfl hterm
      _ = ∑ v ∈ V, ∑ S ∈ F, if S ∈ bucket v then (∑ u ∈ S, x v u) ^ 2 else 0 :=
            Finset.sum_comm
      _ = ∑ v ∈ V, ∑ S ∈ bucket v, (∑ u ∈ S, x v u) ^ 2 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext S; simp [bucket]
      _ ≤ ∑ v ∈ V, ‖x v‖ ^ 2 := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hle_v : treeSegmentSqSum (bucket v) (x v) ≤ ‖x v‖ :=
              treeSegmentSqSum_le_norm (x v) (bucket v)
                (fun S hS ↦ hseg S (Finset.mem_filter.mp hS).1)
                (hdisj.subset (Finset.filter_subset _ F))
            rw [treeSegmentSqSum_apply] at hle_v
            have hnn : 0 ≤ ∑ S ∈ bucket v, (∑ u ∈ S, x v u) ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            have hsq_eq := Real.sq_sqrt hnn
            nlinarith [Real.sqrt_nonneg (∑ S ∈ bucket v, (∑ u ∈ S, x v u) ^ 2), norm_nonneg (x v)]
  have hsq_le : ‖∑ v ∈ V, x v‖ ^ 2 ≤ ∑ v ∈ V, ‖x v‖ ^ 2 := by
    have hnn : 0 ≤ ∑ v ∈ V, ‖x v‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq_eq := Real.sq_sqrt hnn
    nlinarith [Real.sqrt_nonneg (∑ v ∈ V, ‖x v‖ ^ 2), norm_nonneg (∑ v ∈ V, x v)]
  exact le_antisymm hsq_le hge

/-- Exact `ℓ₂`-sum norm for a linear combination of basis vectors at pairwise incomparable nodes. -/
theorem norm_sum_jtBasisVec_of_incomparable {V : Finset (List Bool)} (hV : PairwiseIncomparable V)
    (c : List Bool → ℝ) :
    ‖∑ v ∈ V, c v • treeBasisVec v‖ ^ 2 = ∑ v ∈ V, c v ^ 2 := by
  have h := norm_sum_of_support_subtree hV (fun v ↦ c v • treeBasisVec v) fun v _ u hnot ↦ by
    have hne : u ≠ v := fun heq ↦ hnot (heq ▸ List.prefix_refl v)
    simp [hne]
  rw [h]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [norm_smul, norm_treeBasisVec, mul_one, Real.norm_eq_abs, sq_abs]

/-- Exact `ℓ₂`-sum dual norm identity for subtree-restricted functionals on incomparable roots. -/
theorem norm_sum_comp_jtSubtreeProj_sq {V : Finset (List Bool)} (hV : PairwiseIncomparable V)
    (f : StrongDual ℝ (TreeSpace Bool)) :
    ‖∑ v ∈ V, f.comp (jtSubtreeProj v)‖ ^ 2 = ∑ v ∈ V, ‖f.comp (jtSubtreeProj v)‖ ^ 2 := by
  let R := Real.sqrt (∑ v ∈ V, ‖f.comp (jtSubtreeProj v)‖ ^ 2)
  have hsum_nn : 0 ≤ ∑ v ∈ V, ‖f.comp (jtSubtreeProj v)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖∑ v ∈ V, f.comp (jtSubtreeProj v)‖ ≤ R := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [sum_apply, Real.norm_eq_abs]
    have h1 : |∑ v ∈ V, (f.comp (jtSubtreeProj v)) x| ≤
        ∑ v ∈ V, ‖f.comp (jtSubtreeProj v)‖ * ‖jtSubtreeProj v x‖ := by
      calc |∑ v ∈ V, (f.comp (jtSubtreeProj v)) x|
          ≤ ∑ v ∈ V, |(f.comp (jtSubtreeProj v)) x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ v ∈ V, |(f.comp (jtSubtreeProj v)) (jtSubtreeProj v x)| := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              simp [jtSubtreeProj, jtProj_idem]
        _ ≤ ∑ v ∈ V, ‖f.comp (jtSubtreeProj v)‖ * ‖jtSubtreeProj v x‖ :=
              Finset.sum_le_sum fun v _ ↦ by
                simpa [Real.norm_eq_abs] using
                  ContinuousLinearMap.le_opNorm (f.comp (jtSubtreeProj v)) (jtSubtreeProj v x)
    have hcs : ∑ v ∈ V, ‖f.comp (jtSubtreeProj v)‖ * ‖jtSubtreeProj v x‖ ≤
        R * Real.sqrt (∑ v ∈ V, ‖jtSubtreeProj v x‖ ^ 2) := by
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq V
        (fun v ↦ ‖f.comp (jtSubtreeProj v)‖) (fun v ↦ ‖jtSubtreeProj v x‖)
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul hsum_nn] at h3
      exact h3
    have hproj_le : Real.sqrt (∑ v ∈ V, ‖jtSubtreeProj v x‖ ^ 2) ≤ ‖x‖ :=
      (Real.sqrt_le_sqrt (sum_sq_norm_jtSubtreeProj_le hV x)).trans_eq
        (Real.sqrt_sq (norm_nonneg x))
    exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left hproj_le (Real.sqrt_nonneg _)))
  have hge : R ≤ ‖∑ v ∈ V, f.comp (jtSubtreeProj v)‖ := by
    by_cases hR0 : R = 0
    · rw [hR0]; exact norm_nonneg _
    · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
      by_contra hlt; push Not at hlt
      let δ := R - ‖∑ v ∈ V, f.comp (jtSubtreeProj v)‖
      have hδ : 0 < δ := sub_pos.mpr hlt
      let S_sum := ∑ v ∈ V, ‖f.comp (jtSubtreeProj v)‖
      have hS_pos : 0 < S_sum + 1 :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
      let ε := (R * δ) / (2 * (S_sum + 1))
      have hε : 0 < ε := by positivity
      have hex : ∀ v ∈ V, ∃ x_v : (TreeSpace Bool),
          (∀ u : List Bool, ¬ (v <+: u) → x_v u = 0) ∧ ‖x_v‖ ≤ 1 ∧
          ‖f.comp (jtSubtreeProj v)‖ - ε ≤ f x_v := by
        intro v _
        by_cases h0 : ‖f.comp (jtSubtreeProj v)‖ ≤ ε
        · exact ⟨0, fun _ _ ↦ rfl, by simp, by simp; linarith⟩
        · push Not at h0
          have hnot_le : ¬ ‖f.comp (jtSubtreeProj v)‖ ≤ ‖f.comp (jtSubtreeProj v)‖ - ε := by
            linarith
          rw [ContinuousLinearMap.opNorm_le_iff (by linarith)] at hnot_le
          push Not at hnot_le
          obtain ⟨u, hu⟩ := hnot_le
          have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hu
          let u₁ : (TreeSpace Bool) := ‖u‖⁻¹ • u
          have hu₁_norm : ‖u₁‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
              inv_mul_cancel₀ hu_pos.ne']
          have hval : ‖f.comp (jtSubtreeProj v)‖ - ε < |(f.comp (jtSubtreeProj v)) u₁| := by
            rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hu_pos),
              ← Real.norm_eq_abs]
            exact (lt_inv_mul_iff₀ hu_pos).mpr (by simpa [mul_comm] using hu)
          let val : ℝ := f (jtSubtreeProj v u₁)
          let σ : ℝ := if 0 ≤ val then 1 else -1
          let x_v : (TreeSpace Bool) := jtSubtreeProj v (σ • u₁)
          have hσ : |σ| = 1 := by
            by_cases h : 0 ≤ val <;> simp [σ, h]
          refine ⟨x_v, fun w hw ↦ by simp [x_v, hw], ?_, ?_⟩
          · calc ‖x_v‖ ≤ ‖σ • u₁‖ := norm_jtSubtreeProj_apply_le v _
              _ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσ, hu₁_norm, one_mul]
          · change _ ≤ (f.comp (jtSubtreeProj v)) (σ • u₁)
            rw [map_smul, smul_eq_mul]
            change _ ≤ σ * val
            have hval' : ‖f.comp (jtSubtreeProj v)‖ - ε < |val| := hval
            by_cases h : 0 ≤ val
            · simp only [σ, h, ↓reduceIte, one_mul]
              rw [abs_of_nonneg h] at hval'; exact hval'.le
            · simp only [σ, h, ↓reduceIte, neg_mul, one_mul]
              push Not at h
              rw [abs_of_neg h] at hval'; exact hval'.le
      choose xv hxv_supp hxv_norm hxv_val using hex
      let x : (TreeSpace Bool) :=
          ∑ v ∈ V.attach, ‖f.comp (jtSubtreeProj v.val)‖ • xv v.val v.property
      have hx_eq : x =
          ∑ v ∈ V, (if h : v ∈ V then ‖f.comp (jtSubtreeProj v)‖ • xv v h else 0) := by
        rw [← Finset.sum_attach V
          (fun v ↦ if h : v ∈ V then ‖f.comp (jtSubtreeProj v)‖ • xv v h else 0)]
        refine Finset.sum_congr rfl fun v _ ↦ by simp [v.property]
      have hx_norm_sq : ‖x‖ ^ 2 ≤ R ^ 2 := by
        rw [hx_eq, norm_sum_of_support_subtree hV _ (fun v hv u hnot ↦ by
          simp [hv, hxv_supp v hv u hnot]), Real.sq_sqrt hsum_nn]
        refine Finset.sum_le_sum fun v hv ↦ ?_
        simp only [hv, ↓reduceDIte, norm_smul, norm_norm]
        have h1 : ‖f.comp (jtSubtreeProj v)‖ * ‖xv v hv‖ ≤ ‖f.comp (jtSubtreeProj v)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) (hxv_norm v hv)
        exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1 2
      have hx_norm : ‖x‖ ≤ R := by
        have := Real.sqrt_le_sqrt hx_norm_sq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)] at this
      have hproj_x (v : List Bool) (hv : v ∈ V) :
          jtSubtreeProj v x = ‖f.comp (jtSubtreeProj v)‖ • xv v hv := by
        apply treeSpace_ext; intro u
        rw [jtSubtreeProj_apply, hx_eq, treeSpace_sum_apply]
        by_cases hp : v <+: u
        · simp only [hp, ↓reduceIte]
          rw [Finset.sum_eq_single v]
          · simp [hv]
          · intro w hw hne
            have hnot : ¬ (w <+: u) := fun hwu ↦ by
              rcases prefix_total_of_prefix_same hp hwu with h | h
              · exact hV v hv w hw (Ne.symm hne) h
              · exact hV w hw v hv hne h
            simp [hw, hxv_supp w hw u hnot]
          · exact fun h ↦ absurd hv h
        · simp only [hp, ↓reduceIte]
          simp [hxv_supp v hv u hp]
      have heval : (∑ v ∈ V, f.comp (jtSubtreeProj v)) x ≥ R ^ 2 - ε * S_sum := by
        rw [sum_apply]
        have hstep : ∑ v ∈ V, (f.comp (jtSubtreeProj v)) x =
            ∑ v ∈ V.attach, ‖f.comp (jtSubtreeProj v.val)‖ * f (xv v.val v.property) := by
          rw [← Finset.sum_attach V (fun v ↦ (f.comp (jtSubtreeProj v)) x)]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp [hproj_x v.val v.property]
        rw [hstep]
        calc ∑ v ∈ V.attach, ‖f.comp (jtSubtreeProj v.val)‖ * f (xv v.val v.property)
            ≥ ∑ v ∈ V.attach, ‖f.comp (jtSubtreeProj v.val)‖ * (‖f.comp (jtSubtreeProj v.val)‖ -
                ε) :=
              Finset.sum_le_sum fun v _ ↦
                mul_le_mul_of_nonneg_left (hxv_val v.val v.property) (norm_nonneg _)
          _ = ∑ v ∈ V, (‖f.comp (jtSubtreeProj v)‖ ^ 2 - ε * ‖f.comp (jtSubtreeProj v)‖) := by
              rw [Finset.sum_attach V
                (fun v ↦ ‖f.comp (jtSubtreeProj v)‖ * (‖f.comp (jtSubtreeProj v)‖ - ε))]
              refine Finset.sum_congr rfl fun v _ ↦ by ring
          _ = R ^ 2 - ε * S_sum := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Real.sq_sqrt hsum_nn]
      have hup : (∑ v ∈ V, f.comp (jtSubtreeProj v)) x ≤
          ‖∑ v ∈ V, f.comp (jtSubtreeProj v)‖ * R := by
        let G : StrongDual ℝ (TreeSpace Bool) := ∑ v ∈ V, f.comp (jtSubtreeProj v)
        calc G x
            ≤ |G x| := le_abs_self _
          _ = ‖G x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖G‖ * ‖x‖ := ContinuousLinearMap.le_opNorm G x
          _ ≤ ‖G‖ * R := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
      have hεS : ε * S_sum < R * δ := by
        dsimp only [ε]
        have h1 : S_sum < S_sum + 1 := lt_add_one S_sum
        have h2 : R * δ / (2 * (S_sum + 1)) * S_sum < R * δ / (2 * (S_sum + 1)) * (S_sum + 1) :=
          mul_lt_mul_of_pos_left h1 hε
        have h3 : R * δ / (2 * (S_sum + 1)) * (S_sum + 1) = R * δ / 2 := by
          field_simp [hS_pos.ne']
        linarith [mul_pos hR_pos hδ]
      have : R ^ 2 - ‖∑ v ∈ V, f.comp (jtSubtreeProj v)‖ * R = R * δ := by dsimp [δ]; ring
      linarith
  have heq : ‖∑ v ∈ V, f.comp (jtSubtreeProj v)‖ = R := le_antisymm hle hge
  rw [heq, Real.sq_sqrt hsum_nn]

/-- Sum of squared subtree dual norms is bounded by `‖f‖ ^ 2` for pairwise incomparable roots. -/
theorem sum_sq_norm_comp_jtSubtreeProj_le {V : Finset (List Bool)} (hV : PairwiseIncomparable V)
    (f : StrongDual ℝ (TreeSpace Bool)) :
    ∑ v ∈ V, ‖f.comp (jtSubtreeProj v)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [← norm_sum_comp_jtSubtreeProj_sq hV f]
  have hle : ‖∑ v ∈ V, f.comp (jtSubtreeProj v)‖ ≤ ‖f‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
    rw [sum_apply]
    have heq : ∑ v ∈ V, (f.comp (jtSubtreeProj v)) x = f (∑ v ∈ V, jtSubtreeProj v x) := by
      simp [map_sum]
    rw [heq]
    have hx_le : ‖∑ v ∈ V, jtSubtreeProj v x‖ ≤ ‖x‖ := by
      have hsq : ‖∑ v ∈ V, jtSubtreeProj v x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_sum_of_support_subtree hV (fun v ↦ jtSubtreeProj v x)
          (fun v _ u hnot ↦ by simp [hnot])]
        exact sum_sq_norm_jtSubtreeProj_le hV x
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    exact (ContinuousLinearMap.le_opNorm f _).trans
      (mul_le_mul_of_nonneg_left hx_le (norm_nonneg f))
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Exact `ℓ₂`-sum formula for the level-`n` tail norm `‖f.comp (jtProjGe n)‖`. -/
theorem norm_comp_jtProjGe_sq (n : ℕ) (f : StrongDual ℝ (TreeSpace Bool)) :
    ‖f.comp (jtProjGe n)‖ ^ 2 = ∑ v ∈ jtLevel n, ‖f.comp (jtSubtreeProj v)‖ ^ 2 := by
  have heq : f.comp (jtProjGe n) = ∑ v ∈ jtLevel n, f.comp (jtSubtreeProj v) := by
    ext x
    simp [jtProjGe_eq_sum_subtreeProj n x, map_sum]
  rw [heq, norm_sum_comp_jtSubtreeProj_sq (pairwiseIncomparable_jtLevel n) f]

/-- Superadditivity of squared subtree dual norms along the two children of any node `v`. -/
theorem norm_comp_jtSubtreeProj_children_le (v : List Bool) (f : StrongDual ℝ (TreeSpace Bool)) :
    ‖f.comp (jtSubtreeProj (v ++ [false]))‖ ^ 2 +
      ‖f.comp (jtSubtreeProj (v ++ [true]))‖ ^ 2 ≤ ‖f.comp (jtSubtreeProj v)‖ ^ 2 := by
  let v0 := v ++ [false]
  let v1 := v ++ [true]
  have hne : v0 ≠ v1 := fun h ↦ by
    have := congrArg (fun l : List Bool ↦ l[v.length]?) h
    simp [v0, v1] at this
  have hinc : PairwiseIncomparable ({v0, v1} : Finset (List Bool)) := by
    intro a ha b hb hab hpre
    have ha' := Finset.mem_insert.mp ha
    have hb' := Finset.mem_insert.mp hb
    have hlen : a.length = b.length := by
      rcases ha' with rfl | ha' <;> rcases hb' with rfl | hb' <;>
        simp_all [v0, v1]
    obtain ⟨r, hr⟩ := hpre
    have hrl := congrArg List.length hr
    simp only [List.length_append, hlen] at hrl
    exact hab (by simpa [List.eq_nil_of_length_eq_zero (by omega : r.length = 0)] using hr)
  have hle := sum_sq_norm_comp_jtSubtreeProj_le hinc (f.comp (jtSubtreeProj v))
  rw [Finset.sum_pair hne] at hle
  have hsub0 : {u : List Bool | v0 <+: u} ⊆ {u : List Bool | v <+: u} :=
    fun u hu ↦ (List.prefix_append v [false]).trans hu
  have hsub1 : {u : List Bool | v1 <+: u} ⊆ {u : List Bool | v <+: u} :=
    fun u hu ↦ (List.prefix_append v [true]).trans hu
  have hc0 : (f.comp (jtSubtreeProj v)).comp (jtSubtreeProj v0) = f.comp (jtSubtreeProj v0) := by
    ext x
    change f (jtSubtreeProj v (jtSubtreeProj v0 x)) = f (jtSubtreeProj v0 x)
    congr 1; apply treeSpace_ext; intro u
    simp only [jtSubtreeProj_apply]
    by_cases hu : v0 <+: u
    · have hvu : v <+: u := hsub0 hu
      simp [hu, hvu]
    · simp [hu]
  have hc1 : (f.comp (jtSubtreeProj v)).comp (jtSubtreeProj v1) = f.comp (jtSubtreeProj v1) := by
    ext x
    change f (jtSubtreeProj v (jtSubtreeProj v1 x)) = f (jtSubtreeProj v1 x)
    congr 1; apply treeSpace_ext; intro u
    simp only [jtSubtreeProj_apply]
    by_cases hu : v1 <+: u
    · have hvu : v <+: u := hsub1 hu
      simp [hu, hvu]
    · simp [hu]
  rwa [hc0, hc1] at hle

/-- The level-tail dual norm `n ↦ ‖f.comp (jtProjGe n)‖` is antitone. -/
theorem norm_comp_jtProjGe_antitone (f : StrongDual ℝ (TreeSpace Bool)) :
    Antitone (fun n : ℕ ↦ ‖f.comp (jtProjGe n)‖) := by
  intro m n hmn
  have hcomp : f.comp (jtProjGe n) = (f.comp (jtProjGe m)).comp (jtProjGe n) := by
    ext x; change f (jtProjGe n x) = f (jtProjGe m (jtProjGe n x))
    congr 1; apply treeSpace_ext; intro u
    simp only [jtProjGe_apply]
    by_cases hu : n ≤ u.length
    · simp [hu, le_trans hmn hu]
    · simp [hu]
  dsimp only
  rw [hcomp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_jtProj_le _ _))

end PaperLib.SequenceSpace

end
