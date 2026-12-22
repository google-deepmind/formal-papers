module

public import PaperLib.Analysis.BanachLocalTheory.AsymptoticConvexity
public import PaperLib.Analysis.SequenceSpace.JamesTree.Basic
public import PaperLib.Analysis.SequenceSpace.JamesTreeAmbient
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PaperLib.Analysis.SequenceSpace.JamesTreeDual
import PaperLib.Analysis.SequenceSpace.JamesTreeGluing
import PaperLib.Analysis.SequenceSpace.JamesTreeProjections
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.Normed.Module.Dual.Separable

/-!
# James's Dyadic Tree Space and Asymptotic Uniform Convexity of its Dual

This module specializes `PaperLib.Analysis.SequenceSpace.JamesTreeAmbient` to the dyadic
alphabet `Bool` (`SequenceSpace.JamesTreeSpace`, `JT`), proves its separability, infinite
dimensionality, non-separable dual, and non-reflexivity, establishes the `ℓ₂` and `ℓ₁`
examples for dual asymptotic uniform convexity, proves Girardi's theorem
(`SequenceSpace.isAUC_strongDual_jamesTreeSpace`) together with its asymptotic midpoint uniform
convexity consequence (`SequenceSpace.isAMUC_strongDual_jamesTreeSpace`), and transports these
branch-functional, non-reflexivity, and dual convexity theorems onto the canonical carrier
`PaperLib.JamesTree` via `PaperLib.SequenceSpace.treeSpaceBoolEquivJamesTree`.

## Main definitions

- `SequenceSpace.IsDyadicSegment`, `SequenceSpace.jtSegmentSqSum`, `SequenceSpace.MemJTAmbient`,
  `SequenceSpace.jtAmbientNorm`, `SequenceSpace.JamesTreeAmbient`, `SequenceSpace.jtSingle`,
  `SequenceSpace.JamesTreeSpace`, `SequenceSpace.jtBasisVec`, `SequenceSpace.jtBranchFunctional`:
  dyadic specialization of the ambient tree space, James's dyadic tree space `JT`, node basis
  vectors, and branch functionals.
- `PaperLib.JamesTree.branchFunctional`: continuous branch functionals on the canonical carrier
  `PaperLib.JamesTree`.

## Main results

- `SequenceSpace.separableSpace_jamesTreeSpace`,
  `SequenceSpace.not_finiteDimensional_jamesTreeSpace`,
  `SequenceSpace.not_separableSpace_strongDual_jamesTreeSpace`,
  `SequenceSpace.not_surjective_inclusionInDoubleDual_jamesTreeSpace`: separability, infinite
  dimensionality, non-separable dual, and non-reflexivity of `JT`.
- `SequenceSpace.isAUC_strongDual_lp_two`, `SequenceSpace.not_isAUC_strongDual_lp_one`,
  `SequenceSpace.isAUC_strongDual_jamesTreeSpace`,
  `SequenceSpace.isAMUC_strongDual_jamesTreeSpace`: `ℓ₂` example, `ℓ₁` counterexample,
  Girardi's theorem, and its `AMUC` consequence.
- `PaperLib.JamesTree.tendsto_branchFunctional`, `PaperLib.JamesTree.branchFunctional_basisVec`,
  `PaperLib.JamesTree.norm_branchFunctional`, `PaperLib.JamesTree.one_le_norm_sub_branchFunctional`,
  `PaperLib.JamesTree.separableSpace`, `PaperLib.JamesTree.not_finiteDimensional`,
  `PaperLib.JamesTree.not_separableSpace_strongDual`,
  `PaperLib.JamesTree.not_surjective_inclusionInDoubleDual`,
  `PaperLib.JamesTree.isAUC_strongDual`, `PaperLib.JamesTree.isAMUC_strongDual`: canonical
  `PaperLib.JamesTree` counterparts transported via `treeSpaceBoolEquivJamesTree`.

## References

* R. C. James, *A separable somewhat reflexive Banach space with nonseparable dual*,
  Bull. Amer. Math. Soc. 80 (1974), 738–743.
* J. Lindenstrauss and C. Stegall, *Examples of separable spaces which do not contain `ℓ₁` and
  whose duals are non-separable*, Studia Math. 54 (1975), 81–105.
* M. Girardi, *The dual of the James tree space is asymptotically uniformly convex*,
  Studia Math. 147 (2001), no. 2, 119–130.
* Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual spaces*,
  arXiv:2104.10494 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace SequenceSpace

open PaperLib.SequenceSpace

/-! ### Section 0: Dyadic (`α = Bool`) Specialization -/

/-- A finite subset `S` of `List Bool` is a **dyadic segment** if it is a tree segment in
`List Bool`. -/
abbrev IsDyadicSegment (S : Finset (List Bool)) : Prop := IsTreeSegment S

/-- Unapplied definitional characterization of `SequenceSpace.IsDyadicSegment`. -/
theorem isDyadicSegment_def : IsDyadicSegment = fun S : Finset (List Bool) ↦
    S.Nonempty ∧ ∃ s t : List Bool, s <+: t ∧ ∀ u : List Bool, u ∈ S ↔ s <+: u ∧ u <+: t :=
  isTreeSegment_def

/-- Definitional characterization of `SequenceSpace.IsDyadicSegment`. -/
theorem isDyadicSegment_iff {S : Finset (List Bool)} : IsDyadicSegment S ↔
    S.Nonempty ∧ ∃ s t : List Bool, s <+: t ∧ ∀ u : List Bool, u ∈ S ↔ s <+: u ∧ u <+: t :=
  isTreeSegment_iff

/-- Every singleton `{s}` in `List Bool` is a dyadic segment. -/
theorem isDyadicSegment_singleton (s : List Bool) : IsDyadicSegment {s} :=
  isTreeSegment_singleton s

/-- The `ℓ₂` dyadic segment-sum functional `(∑ S ∈ F, (∑ u ∈ S, x u) ^ 2) ^ (1 / 2)`. -/
abbrev jtSegmentSqSum (F : Finset (Finset (List Bool))) (x : List Bool → ℝ) : ℝ :=
  treeSegmentSqSum F x

/-- Unapplied definitional formula for `SequenceSpace.jtSegmentSqSum`. -/
theorem jtSegmentSqSum_def : jtSegmentSqSum = fun (F : Finset (Finset (List Bool)))
    (x : List Bool → ℝ) ↦ Real.sqrt (∑ S ∈ F, (∑ u ∈ S, x u) ^ 2) :=
  treeSegmentSqSum_def

/-- Evaluation formula for `SequenceSpace.jtSegmentSqSum`. -/
theorem jtSegmentSqSum_apply (F : Finset (Finset (List Bool))) (x : List Bool → ℝ) :
    jtSegmentSqSum F x = Real.sqrt (∑ S ∈ F, (∑ u ∈ S, x u) ^ 2) :=
  treeSegmentSqSum_apply F x

/-- Membership predicate for the ambient dyadic James tree space. -/
abbrev MemJTAmbient (x : List Bool → ℝ) : Prop := MemTreeAmbient x

/-- Unapplied definitional characterization of `SequenceSpace.MemJTAmbient`. -/
theorem memJTAmbient_def : MemJTAmbient = fun x : List Bool → ℝ ↦
    BddAbove (Set.range fun F : {F : Finset (Finset (List Bool)) //
      (∀ S ∈ F, IsDyadicSegment S) ∧ (F : Set (Finset (List Bool))).PairwiseDisjoint id} ↦
      jtSegmentSqSum F.val x) :=
  memTreeAmbient_def

/-- Definitional characterization of `SequenceSpace.MemJTAmbient`. -/
theorem memJTAmbient_iff {x : List Bool → ℝ} : MemJTAmbient x ↔
    BddAbove (Set.range fun F : {F : Finset (Finset (List Bool)) //
      (∀ S ∈ F, IsDyadicSegment S) ∧ (F : Set (Finset (List Bool))).PairwiseDisjoint id} ↦
      jtSegmentSqSum F.val x) :=
  memTreeAmbient_iff

/-- Ambient dyadic James tree supremum norm over pairwise-disjoint families of dyadic segments. -/
abbrev jtAmbientNorm (x : List Bool → ℝ) : ℝ := treeAmbientNorm x

/-- Unapplied definitional formula for `SequenceSpace.jtAmbientNorm`. -/
theorem jtAmbientNorm_def : jtAmbientNorm = fun x : List Bool → ℝ ↦
    ⨆ F : {F : Finset (Finset (List Bool)) //
      (∀ S ∈ F, IsDyadicSegment S) ∧ (F : Set (Finset (List Bool))).PairwiseDisjoint id},
      jtSegmentSqSum F.val x :=
  treeAmbientNorm_def

/-- Evaluation formula for `SequenceSpace.jtAmbientNorm`. -/
theorem jtAmbientNorm_apply (x : List Bool → ℝ) : jtAmbientNorm x =
    ⨆ F : {F : Finset (Finset (List Bool)) //
      (∀ S ∈ F, IsDyadicSegment S) ∧ (F : Set (Finset (List Bool))).PairwiseDisjoint id},
      jtSegmentSqSum F.val x :=
  treeAmbientNorm_apply x

/-- Ambient Banach space of functions on `List Bool` with finite James tree supremum norm. -/
abbrev JamesTreeAmbient : Type := TreeAmbient Bool

/-- Pointwise evaluation on `JamesTreeAmbient` is bounded in modulus by the ambient norm. -/
theorem abs_apply_le_norm_jamesTreeAmbient (x : JamesTreeAmbient) (s : List Bool) :
    |x s| ≤ ‖x‖ :=
  abs_apply_le_norm_treeAmbient x s

/-- Point mass `u ↦ if u = s then c else 0` at node `s : List Bool` in `JamesTreeAmbient`. -/
abbrev jtSingle (s : List Bool) (c : ℝ) : JamesTreeAmbient := treeSingle s c

/-- Coordinate evaluation of `SequenceSpace.jtSingle`. -/
theorem jtSingle_apply (s u : List Bool) (c : ℝ) :
    jtSingle s c u = if u = s then c else 0 :=
  treeSingle_apply s u c

/-- Norm of a point mass `jtSingle s c` in `JamesTreeAmbient`. -/
theorem norm_jtSingle (s : List Bool) (c : ℝ) : ‖jtSingle s c‖ = |c| :=
  norm_treeSingle s c

/-- **James's dyadic tree space** `JT`, the `α = Bool` specialization of `TreeSpace`. -/
abbrev JamesTreeSpace : Type := TreeSpace Bool

/-- Canonical unit node basis vector in `JamesTreeSpace` at node `s : List Bool`. -/
abbrev jtBasisVec (s : List Bool) : JamesTreeSpace := treeBasisVec s

/-- Coordinate evaluation of `SequenceSpace.jtBasisVec`. -/
theorem jtBasisVec_apply (s u : List Bool) :
    jtBasisVec s u = if u = s then 1 else 0 :=
  treeBasisVec_apply s u

/-- Every node vector `jtBasisVec s` has unit norm in `JamesTreeSpace`. -/
theorem norm_jtBasisVec (s : List Bool) : ‖jtBasisVec s‖ = 1 :=
  norm_treeBasisVec s

/-- Continuous linear **branch functional** on `JamesTreeSpace` along `γ : ℕ → Bool`. -/
abbrev jtBranchFunctional (γ : ℕ → Bool) : StrongDual ℝ JamesTreeSpace :=
  treeBranchFunctional γ

/-- Partial sums along the branch `γ` converge to `jtBranchFunctional γ x`. -/
theorem tendsto_jtBranchFunctional (γ : ℕ → Bool) (x : JamesTreeSpace) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, x (List.ofFn fun i : Fin n ↦ γ i))
      atTop (𝓝 (jtBranchFunctional γ x)) :=
  tendsto_treeBranchFunctional γ x

/-- Action of `jtBranchFunctional γ` on a node basis vector `jtBasisVec s`. -/
theorem jtBranchFunctional_jtBasisVec (γ : ℕ → Bool) (s : List Bool) :
    jtBranchFunctional γ (jtBasisVec s) =
      if s = List.ofFn (fun i : Fin s.length ↦ γ i) then 1 else 0 :=
  treeBranchFunctional_treeBasisVec γ s

/-- Every branch functional `jtBranchFunctional γ` has operator norm `1`. -/
theorem norm_jtBranchFunctional (γ : ℕ → Bool) : ‖jtBranchFunctional γ‖ = 1 :=
  norm_treeBranchFunctional γ

/-- Distinct infinite branches induce branch functionals at norm distance at least `1`. -/
theorem one_le_norm_sub_jtBranchFunctional {γ₁ γ₂ : ℕ → Bool} (h : γ₁ ≠ γ₂) :
    1 ≤ ‖jtBranchFunctional γ₁ - jtBranchFunctional γ₂‖ :=
  one_le_norm_sub_treeBranchFunctional h

/-! ### Section 1: Separability and Infinite Dimensionality -/

/-- James's dyadic tree space `JamesTreeSpace` is separable. -/
theorem separableSpace_jamesTreeSpace : SeparableSpace JamesTreeSpace := by
  obtain ⟨d, hd_cnt, hd_sub⟩ :=
    (Set.countable_range (fun s : List Bool ↦ jtSingle s 1)).isSeparable.span (R := ℝ)
  exact IsSeparable.separableSpace ⟨d, hd_cnt, (closure_mono hd_sub).trans_eq closure_closure⟩

instance instSeparableSpaceJamesTreeSpace : SeparableSpace JamesTreeSpace :=
  separableSpace_jamesTreeSpace

/-- James's dyadic tree space `JamesTreeSpace` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_jamesTreeSpace : ¬ FiniteDimensional ℝ JamesTreeSpace := by
  intro _
  have hli : LinearIndependent ℝ jtBasisVec := by
    rw [linearIndependent_iff']; intro S g hg s hs
    have hsum : ∀ T : Finset (List Bool),
        (∑ t ∈ T, g t • jtBasisVec t) s = ∑ t ∈ T, g t * jtBasisVec t s := by
      intro T; classical
      induction T using Finset.induction_on with
      | empty => simp
      | insert a R ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, treeSpace_add_apply,
            treeSpace_smul_apply, ih]
    have heval : (∑ t ∈ S, g t • jtBasisVec t) s = 0 := by rw [hg, treeSpace_zero_apply]
    rw [hsum S, Finset.sum_eq_single s] at heval
    · simpa using heval
    · intro t _ hts; simp [hts.symm]
    · exact fun h ↦ absurd hs h
  have : Infinite (List Bool) := Infinite.of_injective (fun n : ℕ ↦ List.replicate n true)
    fun _ _ hmn ↦ by simpa using congrArg List.length hmn
  exact Module.Finite.not_linearIndependent_of_infinite jtBasisVec hli

/-! ### Section 2: Non-Separable Dual and Non-Reflexivity -/

/-- The continuous dual `StrongDual ℝ JamesTreeSpace` is non-separable. -/
theorem not_separableSpace_strongDual_jamesTreeSpace :
    ¬ SeparableSpace (StrongDual ℝ JamesTreeSpace) := by
  intro _
  have hnot_cnt : ¬ Countable (ℕ → Bool) := fun hcnt ↦ by
    obtain ⟨φ, hφ⟩ := countable_iff_exists_surjective.mp hcnt
    obtain ⟨k, hk⟩ := hφ (fun n ↦ !(φ n n))
    have hkk := congrFun hk k; cases hval : φ k k <;> simp [hval] at hkk
  obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense (StrongDual ℝ JamesTreeSpace)
  have hex : ∀ γ : ℕ → Bool, ∃ d : D, dist (d : StrongDual ℝ JamesTreeSpace)
      (jtBranchFunctional γ) < 1 / 2 := fun γ ↦ by
    obtain ⟨d, hd_ball, hd_mem⟩ :=
      hD_dense.inter_open_nonempty (Metric.ball (jtBranchFunctional γ) (1 / 2))
        Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
    exact ⟨⟨d, hd_mem⟩, Metric.mem_ball.mp hd_ball⟩
  choose pick hpick using hex
  have hinj : Function.Injective pick := fun γ₁ γ₂ heq ↦ by
    by_contra hne
    have h1 : 1 ≤ dist (jtBranchFunctional γ₁) (jtBranchFunctional γ₂) := by
      rw [dist_eq_norm]; exact one_le_norm_sub_jtBranchFunctional hne
    have htri : dist (jtBranchFunctional γ₁) (jtBranchFunctional γ₂) ≤
        dist (jtBranchFunctional γ₁) (pick γ₁ : StrongDual ℝ JamesTreeSpace) +
        dist (pick γ₂ : StrongDual ℝ JamesTreeSpace) (jtBranchFunctional γ₂) := by
      rw [heq]; exact dist_triangle _ _ _
    have hd1 : dist (jtBranchFunctional γ₁) (pick γ₁ : StrongDual ℝ JamesTreeSpace) < 1 / 2 := by
      rw [dist_comm]; exact hpick γ₁
    linarith [hpick γ₂]
  have : Countable D := hD_cnt.to_subtype
  exact hnot_cnt (Function.Injective.countable hinj)

/-- James's dyadic tree space `JamesTreeSpace` is non-reflexive. -/
theorem not_surjective_inclusionInDoubleDual_jamesTreeSpace :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ JamesTreeSpace) := fun hsurj ↦ by
  have : SeparableSpace (StrongDual ℝ (StrongDual ℝ JamesTreeSpace)) :=
    hsurj.denseRange.separableSpace (NormedSpace.inclusionInDoubleDual ℝ JamesTreeSpace).continuous
  exact not_separableSpace_strongDual_jamesTreeSpace
    (TauCeti.separableSpace_of_separableSpace_strongDual ℝ (StrongDual ℝ JamesTreeSpace))

/-! ### Section 3: `ℓ₂` and `ℓ₁` Examples for Dual Asymptotic Uniform Convexity -/

/-- The dual `ℓ₂(ℕ, ℝ)^*` satisfies `AsymptoticConvexity.IsAUC`. -/
theorem isAUC_strongDual_lp_two :
    AsymptoticConvexity.IsAUC ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  AsymptoticConvexity.isWeakStarAUC_to_isAUC_dual AsymptoticConvexity.isWeakStarAUC_lp_two

/-- The dual `ℓ₁(ℕ, ℝ)^*` fails `AsymptoticConvexity.IsAUC`. -/
theorem not_isAUC_strongDual_lp_one :
    ¬ AsymptoticConvexity.IsAUC ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  intro hauc; let E := lp (fun _ : ℕ ↦ ℝ) 1
  let eStar : ℕ → StrongDual ℝ E := fun n ↦ LinearMap.mkContinuous
    { toFun := fun x : E ↦ x n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun x ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x n)
  have heStar_apply (n : ℕ) (x : E) : eStar n x = x n := rfl
  have heStar_norm (n : ℕ) : ‖eStar n‖ = 1 := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x n)
    (by
      have h := ContinuousLinearMap.le_opNorm (eStar n) (lp.single 1 n (1 : ℝ))
      rw [heStar_apply, lp.single_apply_self, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1),
        norm_one, mul_one] at h
      exact h)
  obtain ⟨δ, hδ_pos, hx⟩ := AsymptoticConvexity.isAUC_iff.mp hauc 1 zero_lt_one
  obtain ⟨Y, hY, hy⟩ := hx (eStar 0) (heStar_norm 0)
  have : FiniteDimensional ℝ (StrongDual ℝ E ⧸ Y) :=
    ((AsymptoticConvexity.mem_cofSubspaces_iff ℝ (StrongDual ℝ E)).mp hY).2
  let d : ℕ := Module.finrank ℝ (StrongDual ℝ E ⧸ Y)
  let q : Fin (d + 1) → (StrongDual ℝ E ⧸ Y) :=
    fun k ↦ Submodule.Quotient.mk (eStar (k.val + 1))
  have hnot_li : ¬ LinearIndependent ℝ q := fun hli ↦ by
    have hcard := hli.fintype_card_le_finrank; simp only [Fintype.card_fin, d] at hcard; omega
  obtain ⟨g, hsum_q, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
  let z₀ : StrongDual ℝ E := ∑ k : Fin (d + 1), g k • eStar (k.val + 1)
  have hz₀_mem : z₀ ∈ Y := by
    dsimp only [z₀]; rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simp_rw [map_smul, Submodule.mkQ_apply]; exact hsum_q
  have hz₀_single (k : Fin (d + 1)) : z₀ (lp.single 1 (k.val + 1) 1) = g k := by
    dsimp only [z₀]; rw [sum_apply, Finset.sum_eq_single k]
    · rw [smul_apply, heStar_apply, lp.single_apply_self, smul_eq_mul, mul_one]
    · intro j _ hne; rw [smul_apply, heStar_apply, lp.single_apply_ne, smul_eq_mul, mul_zero]
      exact fun heq ↦ hne (Fin.ext (by omega))
    · exact fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem
  have hz₀_norm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr fun hzero ↦ hk₀ <| by
    have hval := congrArg (fun f : StrongDual ℝ E ↦ f (lp.single 1 (k₀.val + 1) 1)) hzero
    rwa [hz₀_single k₀, zero_apply] at hval
  let zStar : StrongDual ℝ E := ‖z₀‖⁻¹ • z₀
  have hzStar_norm : ‖zStar‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz₀_norm_pos.le),
      inv_mul_cancel₀ hz₀_norm_pos.ne']
  have hcoeff_le (k : Fin (d + 1)) : |‖z₀‖⁻¹ * g k| ≤ 1 := by
    have hle_op := ContinuousLinearMap.le_opNorm z₀ (lp.single 1 (k.val + 1) 1)
    rw [lp.norm_single (by norm_num), norm_one, mul_one, hz₀_single k, Real.norm_eq_abs] at hle_op
    rw [abs_mul, abs_of_pos (inv_pos.mpr hz₀_norm_pos)]
    exact (mul_le_mul_of_nonneg_left hle_op (inv_nonneg.mpr hz₀_norm_pos.le)).trans_eq
      (inv_mul_cancel₀ hz₀_norm_pos.ne')
  have hpos1 : ‖eStar 0 + zStar‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, add_apply, smul_apply, heStar_apply, Real.norm_eq_abs, smul_eq_mul]
    have hsum_z₀ : z₀ x = ∑ k : Fin (d + 1), g k * x (k.val + 1) := by
      dsimp only [z₀]; rw [sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_apply, heStar_apply, smul_eq_mul]
    rw [hsum_z₀]
    have hterm_le : |x 0 + ‖z₀‖⁻¹ * ∑ k : Fin (d + 1), g k * x (k.val + 1)| ≤
        |x 0| + ∑ k : Fin (d + 1), |x (k.val + 1)| := by
      calc |x 0 + ‖z₀‖⁻¹ * ∑ k : Fin (d + 1), g k * x (k.val + 1)|
          ≤ |x 0| + |‖z₀‖⁻¹ * ∑ k : Fin (d + 1), g k * x (k.val + 1)| := abs_add_le _ _
        _ = |x 0| + |∑ k : Fin (d + 1), (‖z₀‖⁻¹ * g k) * x (k.val + 1)| := by
            rw [Finset.mul_sum]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ |x 0| + ∑ k : Fin (d + 1), |(‖z₀‖⁻¹ * g k) * x (k.val + 1)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ |x 0| + ∑ k : Fin (d + 1), |x (k.val + 1)| := add_le_add le_rfl
            (Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hcoeff_le k))
    let S : Finset ℕ :=
      insert 0 ((Finset.univ : Finset (Fin (d + 1))).image fun k ↦ k.val + 1)
    have hS_sum : ∑ n ∈ S, ‖x n‖ = |x 0| + ∑ k : Fin (d + 1), |x (k.val + 1)| := by
      dsimp only [S]; rw [Finset.sum_insert (by simp), Finset.sum_image]
      · simp [Real.norm_eq_abs]
      · exact fun _ _ _ _ hab ↦ Fin.ext (by omega)
    have hsumm1 : Summable fun n : ℕ ↦ ‖x n‖ ^ (1 : ℝ≥0∞).toReal :=
      (memℓp_gen_iff (by norm_num)).mp (lp.memℓp x)
    simp only [ENNReal.toReal_one, Real.rpow_one] at hsumm1
    have hnorm_x : ∑' n : ℕ, ‖x n‖ = ‖x‖ := by
      simpa using (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) x).symm
    exact (hterm_le.trans_eq hS_sum.symm).trans
      ((hsumm1.sum_le_tsum S (fun _ _ ↦ norm_nonneg _)).trans_eq hnorm_x)
  have hge := hy ⟨zStar, Y.smul_mem _ hz₀_mem⟩ hzStar_norm
  simp only [RCLike.ofReal_one, one_smul] at hge; linarith

/-! ### Section 4: Girardi's Theorem and Asymptotic Midpoint Uniform Convexity -/

private lemma treeBranchNode_take_of_le (γ : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    (treeBranchNode γ b).take a = treeBranchNode γ a := by
  have hpref : treeBranchNode γ a <+: treeBranchNode γ b := (treeBranchNode_prefix_iff γ).mpr hab
  have htake := (prefix_iff_take_eq.mp hpref).2
  rwa [length_treeBranchNode] at htake

private lemma jtProjGe_eq_self_of_supp {n : ℕ} {z : JamesTreeSpace}
    (hz : ∀ u : List Bool, u.length < n → z u = 0) : jtProjGe n z = z := by
  apply treeSpace_ext; intro u
  rw [jtProjGe_apply]; split_ifs with h
  · rfl
  · exact (hz u (by omega)).symm

private lemma jtProjLt_eq_self_of_supp {n : ℕ} {z : JamesTreeSpace}
    (hz : ∀ u : List Bool, n ≤ u.length → z u = 0) : jtProjLt n z = z := by
  apply treeSpace_ext; intro u
  rw [jtProjLt_apply]; split_ifs with h
  · rfl
  · exact (hz u (by omega)).symm

private lemma exists_level_small_branch_eval (F : Finset (ℕ → Bool))
    (g : StrongDual ℝ JamesTreeSpace) (hzero : ∀ γ ∈ F, jtBranchEval γ g = 0)
    (m₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, m₀ ≤ m ∧ ∀ γ ∈ F, |g (jtBasisVec (treeBranchNode γ m))| ≤ ε := by
  classical
  have hex : ∀ γ ∈ F, ∃ M : ℕ, ∀ m ≥ M, |g (jtBasisVec (treeBranchNode γ m))| ≤ ε := by
    intro γ hγ
    have ht := tendsto_jtBranchEval γ g
    rw [hzero γ hγ, Metric.tendsto_atTop] at ht
    obtain ⟨M, hM⟩ := ht ε hε
    exact ⟨M, fun m hm ↦ by simpa [Real.dist_eq] using (hM m hm).le⟩
  choose M hM using hex
  let m : ℕ := max m₀ (F.attach.sup fun γ ↦ M γ.val γ.property)
  refine ⟨m, le_max_left _ _, fun γ hγ ↦ hM γ hγ m ?_⟩
  exact (Finset.le_sup (f := fun γ : {x // x ∈ F} ↦ M γ.val γ.property)
    (Finset.mem_attach F ⟨γ, hγ⟩)).trans (le_max_right _ _)

/-- **Girardi's Theorem** (M. Girardi, "The dual of the James tree space is asymptotically
uniformly convex", *Studia Math.* 147 (2001), no. 2, 119–130, Theorem 3): the continuous dual
`StrongDual ℝ JamesTreeSpace` of James's dyadic tree space is asymptotically uniformly convex
(`AsymptoticConvexity.IsAUC`). -/
theorem isAUC_strongDual_jamesTreeSpace :
    AsymptoticConvexity.IsAUC ℝ (StrongDual ℝ JamesTreeSpace) := by
  classical
  rw [AsymptoticConvexity.isAUC_iff]
  intro t ht
  by_cases ht2 : 2 < t
  · refine ⟨t - 2, by linarith, fun f hf ↦
      ⟨⊤, AsymptoticConvexity.top_mem_cofSubspaces ℝ (StrongDual ℝ JamesTreeSpace),
       fun g hg ↦ ?_⟩⟩
    have htri := norm_sub_norm_le (t • (g : StrongDual ℝ JamesTreeSpace)) (-f)
    simp only [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, hf, hg,
      mul_one] at htri
    rw [add_comm] at htri
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    linarith
  · push Not at ht2
    refine ⟨t ^ 2 / 256, by positivity, fun f hf ↦ ?_⟩
    let c : ℝ := t / 64
    let η : ℝ := t ^ 2 / 1000
    have hc_pos : 0 < c := by positivity
    have hη_pos : 0 < η := by positivity
    have hc_le : c ≤ 1 / 32 := by dsimp only [c]; linarith
    obtain ⟨F, N₁, hN₁_ge, hF_inj₁, htail₁⟩ := exists_finset_branch_tail_approx f hη_pos
    obtain ⟨N₂, hN₂_ge, x, hx_norm, hx_supp₂, hfx⟩ :=
      exists_finSupp_norm_one_approx f hf hη_pos
    let N : ℕ := max N₁ N₂
    have hN_ge : 1 ≤ N := hN₁_ge.trans (le_max_left _ _)
    have hF_inj : Set.InjOn (fun γ ↦ treeBranchNode γ N) (F : Set (ℕ → Bool)) := by
      intro γ₁ hγ₁ γ₂ hγ₂ heq
      apply hF_inj₁ hγ₁ hγ₂
      dsimp only at heq ⊢
      rw [← treeBranchNode_take_of_le γ₁ (le_max_left N₁ N₂),
        ← treeBranchNode_take_of_le γ₂ (le_max_left N₁ N₂), heq]
    have hx_supp : ∀ u : List Bool, N ≤ u.length → x u = 0 := fun u hu ↦
      hx_supp₂ u ((le_max_right N₁ N₂).trans hu)
    let f₀ : StrongDual ℝ JamesTreeSpace :=
      f - ∑ γ ∈ F, jtBranchEval γ f • jtBranchFunctional γ
    have htail : ‖f₀.comp (jtProjGe N)‖ ≤ η :=
      (norm_comp_jtProjGe_antitone f₀ (le_max_left N₁ N₂)).trans htail₁
    -- Construct the finite-codimensional closed subspace Y annihilating jtNodesLt (N + 1) and F.
    let eNodes : Fin (jtNodesLt (N + 1)).card ≃ {u : List Bool // u ∈ jtNodesLt (N + 1)} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (jtNodesLt (N + 1)))).symm
    let eBr : Fin F.card ≃ {γ : ℕ → Bool // γ ∈ F} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
    let Φ : Fin ((jtNodesLt (N + 1)).card + F.card) →
        StrongDual ℝ (StrongDual ℝ JamesTreeSpace) :=
      Fin.addCases
        (fun i ↦ NormedSpace.inclusionInDoubleDual ℝ JamesTreeSpace (jtBasisVec (eNodes i).val))
        (fun j ↦ jtBranchEval (eBr j).val)
    let Y : Submodule ℝ (StrongDual ℝ JamesTreeSpace) :=
      AsymptoticConvexity.kerInterSubspace ℝ (StrongDual ℝ JamesTreeSpace) Φ
    refine ⟨Y, AsymptoticConvexity.kerInterSubspace_mem_cofSubspaces ℝ _ Φ, fun ⟨g, hgY⟩ hg ↦ ?_⟩
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hg_ker : ∀ k, Φ k g = 0 :=
      (AsymptoticConvexity.mem_kerInterSubspace_iff ℝ _ Φ g).mp hgY
    have hg_node : ∀ u : List Bool, u.length < N + 1 → g (jtBasisVec u) = 0 := fun u hu ↦ by
      let i := eNodes.symm ⟨u, mem_jtNodesLt.mpr hu⟩
      have h0 := hg_ker (Fin.castAdd F.card i)
      simpa [Φ, Fin.addCases_left, i] using h0
    have hg_br : ∀ γ ∈ F, jtBranchEval γ g = 0 := fun γ hγ ↦ by
      let j := eBr.symm ⟨γ, hγ⟩
      have h0 := hg_ker (Fin.natAdd (jtNodesLt (N + 1)).card j)
      simpa [Φ, Fin.addCases_right, j] using h0
    have hg_lt_zero : ∀ z : JamesTreeSpace, g (jtProjLt (N + 1) z) = 0 := fun z ↦ by
      rw [jtProjLt_eq_sum, map_sum]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [map_smul, hg_node u (mem_jtNodesLt.mp hu), smul_zero]
    have hg_ge_eq : ∀ z : JamesTreeSpace, g (jtProjGe (N + 1) z) = g z := fun z ↦ by
      have hadd := jtProjLt_add_jtProjGe (N + 1) z
      have := congrArg g hadd
      rw [map_add, hg_lt_zero z, zero_add] at this
      exact this
    -- Pick finitely supported unit vector y in levels [N + 1, m₀) almost norming g.
    obtain ⟨m₀, _, u₀, hu₀_norm, hu₀_supp, hgu₀⟩ := exists_finSupp_norm_one_approx g hg hη_pos
    let y₁ : JamesTreeSpace := jtProjGe (N + 1) u₀
    have hgy₁ : 1 - η ≤ g y₁ := by rw [show g y₁ = g u₀ from hg_ge_eq u₀]; exact hgu₀
    have hy₁_le : ‖y₁‖ ≤ 1 := (norm_jtProjGe_apply_le (N + 1) u₀).trans_eq hu₀_norm
    have hη_le : η ≤ 4 / 1000 := by dsimp only [η]; nlinarith
    have hy₁_pos : 0 < ‖y₁‖ := by
      have hpos_rhs : 0 < 1 - η := by linarith
      have hle : g y₁ ≤ ‖g‖ * ‖y₁‖ :=
        (le_abs_self _).trans
          ((Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm g y₁))
      rw [hg, one_mul] at hle
      linarith
    let y : JamesTreeSpace := ‖y₁‖⁻¹ • y₁
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy₁_pos.le),
        inv_mul_cancel₀ hy₁_pos.ne']
    have hy_lo : ∀ u : List Bool, u.length < N + 1 → y u = 0 := fun u hu ↦ by
      rw [treeSpace_smul_apply, jtProjGe_apply]
      simp [show ¬ N + 1 ≤ u.length by omega]
    have hy_hi : ∀ u : List Bool, m₀ ≤ u.length → y u = 0 := fun u hu ↦ by
      rw [treeSpace_smul_apply, jtProjGe_apply, hu₀_supp u hu]; simp
    have hgy : 1 - η ≤ g y := by
      have hge1 : 1 ≤ ‖y₁‖⁻¹ := (one_le_inv₀ hy₁_pos).mpr hy₁_le
      have hgy₁_nn : 0 ≤ g y₁ := by linarith
      rw [show g y = ‖y₁‖⁻¹ * g y₁ by simp [y, smul_eq_mul]]
      exact hgy₁.trans (le_mul_of_one_le_left hgy₁_nn hge1)
    -- Pick m ≥ max (N + 1) m₀ so |g (e_{γ|_m})| ≤ η / (F.card + 1) for all γ ∈ F.
    obtain ⟨m, hm_ge, hgm_small⟩ := exists_level_small_branch_eval F g hg_br (max (N + 1) m₀)
      (by positivity : 0 < η / ((F.card : ℝ) + 1))
    have hNm : N + 1 ≤ m := (le_max_left (N + 1) m₀).trans hm_ge
    have hy_hi_m : ∀ u : List Bool, m ≤ u.length → y u = 0 := fun u hu ↦
      hy_hi u (((le_max_right (N + 1) m₀).trans hm_ge).trans hu)
    -- Apply buffer-level ℓ₂ gluing and finite branch cancellation.
    obtain ⟨w, hw_supp, hw_norm, ha_le, hcorr_norm, hz'_norm_sq, hbr_cancel⟩ :=
      exists_jt_buffer_gluing hN_ge hNm hF_inj hx_norm hx_supp hy_norm hy_lo hy_hi_m hc_pos
    let a : (ℕ → Bool) → ℝ := fun γ ↦ w (treeBranchNode γ N) + c * jtBranchFunctional γ y
    let corr : JamesTreeSpace := ∑ γ ∈ F, a γ • jtBasisVec (treeBranchNode γ m)
    let tailVec : JamesTreeSpace := w + c • y - corr
    let z' : JamesTreeSpace := x + w + c • y - corr
    have hz'_eq : z' = x + tailVec := by dsimp only [z', tailVec]; abel
    -- tailVec is supported on levels ≥ N and has norm ≤ 4 * c.
    have htailVec_supp : ∀ u : List Bool, u.length < N → tailVec u = 0 := fun u hu ↦ by
      have hwu : w u = 0 := hw_supp u (by omega)
      have hyu : y u = 0 := hy_lo u (by omega)
      have hcu : corr u = 0 := by
        dsimp only [corr]; rw [treeSpace_sum_apply]
        refine Finset.sum_eq_zero fun γ _ ↦ ?_
        have hne : u ≠ treeBranchNode γ m := fun heq ↦ by
          have := congrArg List.length heq; rw [length_treeBranchNode] at this; omega
        simp [hne]
      dsimp only [tailVec]
      rw [treeSpace_sub_apply, treeSpace_add_apply, treeSpace_smul_apply,
        hwu, hyu, hcu]; ring
    have htailVec_norm : ‖tailVec‖ ≤ 4 * c := by
      have h1 : ‖w + c • y‖ ≤ c + c :=
        (norm_add_le w (c • y)).trans (add_le_add hw_norm (by
          rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hy_norm, mul_one]))
      have h2 : ‖tailVec‖ ≤ ‖w + c • y‖ + ‖corr‖ := norm_sub_le _ _
      linarith
    -- Evaluate f on z' using f = f₀ + ∑ γ ∈ F, Φ_γ(f) • f_γ.
    have hf_decomp : f tailVec = f₀ tailVec := by
      have hsub : f = f₀ + ∑ γ ∈ F, jtBranchEval γ f • jtBranchFunctional γ := by
        dsimp only [f₀]; abel
      rw [hsub, add_apply, sum_apply]
      have hsum0 : (∑ γ ∈ F, (jtBranchEval γ f • jtBranchFunctional γ) tailVec) = 0 := by
        refine Finset.sum_eq_zero fun γ hγ ↦ ?_
        rw [smul_apply, hbr_cancel γ hγ, smul_zero]
      rw [hsum0, add_zero]
    have hf_tail_abs : |f tailVec| ≤ 4 * η * c := by
      rw [hf_decomp, ← jtProjGe_eq_self_of_supp htailVec_supp]
      change |(f₀.comp (jtProjGe N)) tailVec| ≤ 4 * η * c
      calc |(f₀.comp (jtProjGe N)) tailVec|
          = ‖(f₀.comp (jtProjGe N)) tailVec‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f₀.comp (jtProjGe N)‖ * ‖tailVec‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * (4 * c) := mul_le_mul htail htailVec_norm (norm_nonneg _) hη_pos.le
        _ = 4 * η * c := by ring
    have hfz' : 1 - η - 4 * η * c ≤ f z' := by
      rw [hz'_eq, map_add]; linarith [(abs_le.mp hf_tail_abs).1]
    -- Evaluate g on z'.
    have hgx : g x = 0 := by
      rw [← jtProjLt_eq_self_of_supp (n := N + 1) (fun u hu ↦ hx_supp u (by omega))]
      exact hg_lt_zero x
    have hgw : g w = 0 := by
      rw [← jtProjLt_eq_self_of_supp (n := N + 1) (fun u hu ↦ hw_supp u (by omega))]
      exact hg_lt_zero w
    have hg_corr_abs : |g corr| ≤ 2 * η * c := by
      dsimp only [corr]; rw [map_sum]
      calc |∑ γ ∈ F, g (a γ • jtBasisVec (treeBranchNode γ m))|
          ≤ ∑ γ ∈ F, |g (a γ • jtBasisVec (treeBranchNode γ m))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ γ ∈ F, |a γ| * |g (jtBasisVec (treeBranchNode γ m))| := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [map_smul, smul_eq_mul, abs_mul]
        _ ≤ ∑ γ ∈ F, (2 * c) * (η / ((F.card : ℝ) + 1)) :=
            Finset.sum_le_sum fun γ hγ ↦
              mul_le_mul (ha_le γ hγ) (hgm_small γ hγ) (abs_nonneg _) (by positivity)
        _ = (F.card : ℝ) * ((2 * c) * (η / ((F.card : ℝ) + 1))) := by simp
        _ ≤ ((F.card : ℝ) + 1) * ((2 * c) * (η / ((F.card : ℝ) + 1))) := by
            gcongr; linarith
        _ = 2 * η * c := by
            have hpos : (0 : ℝ) < (F.card : ℝ) + 1 := by positivity
            field_simp [hpos.ne']
    have hgz' : c * (1 - η) - 2 * η * c ≤ g z' := by
      have h1 : g z' = g x + g w + c * g y - g corr := by
        dsimp only [z']; rw [map_sub, map_add, map_add, map_smul, smul_eq_mul]
      rw [h1, hgx, hgw, zero_add, zero_add]
      have hcy : c * (1 - η) ≤ c * g y := mul_le_mul_of_nonneg_left hgy hc_pos.le
      linarith [(abs_le.mp hg_corr_abs).2]
    -- Combine lower bound on (f + t • g) z' and upper bound on ‖z'‖.
    have hval_lb : (1 + t ^ 2 / 256) * (1 + t ^ 2 / 256) ≤ (f + t • g) z' := by
      rw [add_apply, smul_apply, smul_eq_mul]
      have hcomb : (1 - η - 4 * η * c) + t * (c * (1 - η) - 2 * η * c) ≤ f z' + t * g z' :=
        add_le_add hfz' (mul_le_mul_of_nonneg_left hgz' ht.le)
      have harith : (1 + t ^ 2 / 256) * (1 + t ^ 2 / 256) ≤
          (1 - t ^ 2 / 1000 - 4 * (t ^ 2 / 1000) * (t / 64)) +
          t * ((t / 64) * (1 - t ^ 2 / 1000) - 2 * (t ^ 2 / 1000) * (t / 64)) := by
        have ht2_sq : t ^ 2 ≤ 4 := by nlinarith only [ht, ht2]
        have h1 : 0 ≤ (4 - t ^ 2) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
        have h2 : 0 ≤ (2 - t) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
        linarith only [h1, h2, sq_nonneg t]
      exact harith.trans hcomb
    have hz'_le : ‖z'‖ ≤ 1 + t ^ 2 / 256 := by
      have hsq : ‖z'‖ ^ 2 ≤ (1 + t ^ 2 / 256) ^ 2 := by
        have h1 : ‖z'‖ ^ 2 ≤ 1 + 32 * (t / 64) ^ 2 := hz'_norm_sq
        have h2 : 0 ≤ (t ^ 2 / 256) ^ 2 := sq_nonneg _
        linarith only [h1, h2]
      have hpos_r : 0 ≤ 1 + t ^ 2 / 256 := by positivity
      nlinarith only [hsq, norm_nonneg z', hpos_r]
    have hz'_pos : 0 < ‖z'‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hpos_lhs : (0 : ℝ) < (1 + t ^ 2 / 256) * (1 + t ^ 2 / 256) := by positivity
      rw [h0, map_zero] at hval_lb
      linarith only [hpos_lhs, hval_lb]
    have hprod : (1 + t ^ 2 / 256) * ‖z'‖ ≤ ‖f + t • g‖ * ‖z'‖ := by
      calc (1 + t ^ 2 / 256) * ‖z'‖
          ≤ (1 + t ^ 2 / 256) * (1 + t ^ 2 / 256) :=
            mul_le_mul_of_nonneg_left hz'_le (by positivity)
        _ ≤ (f + t • g) z' := hval_lb
        _ ≤ |(f + t • g) z'| := le_abs_self _
        _ = ‖(f + t • g) z'‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f + t • g‖ * ‖z'‖ := ContinuousLinearMap.le_opNorm (f + t • g) z'
    exact le_of_mul_le_mul_right hprod hz'_pos

/-- By Girardi's theorem and `AsymptoticConvexity.isAUC_to_isAMUC`, the continuous dual
`StrongDual ℝ JamesTreeSpace` is asymptotically midpoint uniformly convex
(`AsymptoticConvexity.IsAMUC`). -/
theorem isAMUC_strongDual_jamesTreeSpace :
    AsymptoticConvexity.IsAMUC ℝ (StrongDual ℝ JamesTreeSpace) :=
  AsymptoticConvexity.isAUC_to_isAMUC isAUC_strongDual_jamesTreeSpace

end SequenceSpace

/-! ### Section 5: Canonical `PaperLib.JamesTree` Counterparts -/

namespace PaperLib.JamesTree

open PaperLib.SequenceSpace

private def dualEquiv :
    StrongDual ℝ PaperLib.JamesTree ≃ₗᵢ[ℝ] StrongDual ℝ (TreeSpace Bool) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun φ ↦
        φ.comp treeSpaceBoolEquivJamesTree.toContinuousLinearEquiv.toContinuousLinearMap
      invFun := fun ψ ↦
        ψ.comp treeSpaceBoolEquivJamesTree.symm.toContinuousLinearEquiv.toContinuousLinearMap
      map_add' := fun φ₁ φ₂ ↦ by ext x; simp
      map_smul' := fun c φ ↦ by ext x; simp
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }
    (fun φ ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa using (ContinuousLinearMap.le_opNorm φ (treeSpaceBoolEquivJamesTree x)))
    (fun ψ ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa using (ContinuousLinearMap.le_opNorm ψ (treeSpaceBoolEquivJamesTree.symm x)))

private lemma dualEquiv_apply (φ : StrongDual ℝ PaperLib.JamesTree) (x : TreeSpace Bool) :
    dualEquiv φ x = φ (treeSpaceBoolEquivJamesTree x) := rfl

private lemma isAUC_of_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    (hF : AsymptoticConvexity.IsAUC ℝ F) : AsymptoticConvexity.IsAUC ℝ E := by
  rw [AsymptoticConvexity.isAUC_iff] at hF ⊢
  intro t ht
  obtain ⟨δ, hδ, h⟩ := hF t ht
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨Y, hY_cof, hY⟩ := h (e x) (by simpa using hx)
  have hY_pair := (AsymptoticConvexity.mem_cofSubspaces_iff ℝ F).mp hY_cof
  have : FiniteDimensional ℝ (F ⧸ Y) := hY_pair.2
  let Y' : Submodule ℝ E := Y.comap e.toLinearEquiv.toLinearMap
  have hY'_mem : Y' ∈ AsymptoticConvexity.cofSubspaces ℝ E := by
    refine (AsymptoticConvexity.mem_cofSubspaces_iff ℝ E).mpr
      ⟨hY_pair.1.preimage e.continuous, ?_⟩
    have hmap : Y'.map e.toLinearEquiv.toLinearMap = Y := by
      ext z
      simp only [Y', Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simpa using hz
    let q : (E ⧸ Y') ≃ₗ[ℝ] (F ⧸ Y) := Submodule.Quotient.equiv Y' Y e.toLinearEquiv hmap
    exact LinearEquiv.finiteDimensional q.symm
  refine ⟨Y', hY'_mem, fun y hy ↦ ?_⟩
  have he_y : e (y : E) ∈ Y := y.property
  have he_norm : ‖(⟨e (y : E), he_y⟩ : Y).val‖ = 1 := by simpa using hy
  have hbound := hY ⟨e (y : E), he_y⟩ he_norm
  simpa [← e.norm_map, map_add, map_smul] using hbound

/-- Continuous linear **branch functional** on `PaperLib.JamesTree` along `γ : ℕ → Bool`. -/
@[expose] def branchFunctional (γ : ℕ → Bool) : StrongDual ℝ PaperLib.JamesTree :=
  (treeBranchFunctional γ).comp
    treeSpaceBoolEquivJamesTree.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Evaluation formula for `PaperLib.JamesTree.branchFunctional`. -/
theorem branchFunctional_apply (γ : ℕ → Bool) (x : PaperLib.JamesTree) :
    branchFunctional γ x = treeBranchFunctional γ (treeSpaceBoolEquivJamesTree.symm x) :=
  rfl

/-- Partial sums along the branch `γ` converge to `PaperLib.JamesTree.branchFunctional γ x`. -/
theorem tendsto_branchFunctional (γ : ℕ → Bool) (x : PaperLib.JamesTree) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, x ⟨List.ofFn fun i : Fin n ↦ γ i⟩)
      atTop (𝓝 (branchFunctional γ x)) := by
  have h := tendsto_treeBranchFunctional γ (treeSpaceBoolEquivJamesTree.symm x)
  simpa [branchFunctional_apply] using h

/-- Action of `PaperLib.JamesTree.branchFunctional γ` on a node basis vector `basisVec u`. -/
@[simp] theorem branchFunctional_basisVec (γ : ℕ → Bool) (u : PaperLib.DyadicTree) :
    branchFunctional γ (basisVec u) =
      if u.toList = List.ofFn (fun i : Fin u.toList.length ↦ γ i) then 1 else 0 := by
  rw [branchFunctional_apply, treeSpaceBoolEquivJamesTree_symm_basisVec]
  exact treeBranchFunctional_treeBasisVec γ u.toList

/-- Every branch functional `PaperLib.JamesTree.branchFunctional γ` has operator norm `1`. -/
@[simp] theorem norm_branchFunctional (γ : ℕ → Bool) : ‖branchFunctional γ‖ = 1 := by
  have h : dualEquiv (branchFunctional γ) = treeBranchFunctional γ := by
    ext x; simp [dualEquiv_apply, branchFunctional_apply]
  calc ‖branchFunctional γ‖
      = ‖dualEquiv (branchFunctional γ)‖ := (dualEquiv.norm_map _).symm
    _ = ‖treeBranchFunctional γ‖ := by rw [h]
    _ = 1 := norm_treeBranchFunctional γ

/-- Distinct infinite branches induce branch functionals on `PaperLib.JamesTree` at norm
distance at least `1`. -/
theorem one_le_norm_sub_branchFunctional {γ₁ γ₂ : ℕ → Bool} (h : γ₁ ≠ γ₂) :
    1 ≤ ‖branchFunctional γ₁ - branchFunctional γ₂‖ := by
  have h1 : dualEquiv (branchFunctional γ₁ - branchFunctional γ₂) =
      treeBranchFunctional γ₁ - treeBranchFunctional γ₂ := by
    ext x; simp [dualEquiv_apply, branchFunctional_apply]
  calc (1 : ℝ) ≤ ‖treeBranchFunctional γ₁ - treeBranchFunctional γ₂‖ :=
        one_le_norm_sub_treeBranchFunctional h
    _ = ‖dualEquiv (branchFunctional γ₁ - branchFunctional γ₂)‖ := by rw [h1]
    _ = ‖branchFunctional γ₁ - branchFunctional γ₂‖ := dualEquiv.norm_map _

/-- The canonical James tree space `PaperLib.JamesTree` is separable. -/
theorem separableSpace : SeparableSpace PaperLib.JamesTree :=
  haveI : SeparableSpace (TreeSpace Bool) := SequenceSpace.separableSpace_jamesTreeSpace
  treeSpaceBoolEquivJamesTree.surjective.denseRange.separableSpace
    treeSpaceBoolEquivJamesTree.continuous

instance instSeparableSpace : SeparableSpace PaperLib.JamesTree := separableSpace

/-- The canonical James tree space `PaperLib.JamesTree` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional : ¬ FiniteDimensional ℝ PaperLib.JamesTree := fun _ ↦
  SequenceSpace.not_finiteDimensional_jamesTreeSpace
    (LinearEquiv.finiteDimensional treeSpaceBoolEquivJamesTree.toLinearEquiv.symm)

/-- The continuous dual `StrongDual ℝ PaperLib.JamesTree` is non-separable. -/
theorem not_separableSpace_strongDual : ¬ SeparableSpace (StrongDual ℝ PaperLib.JamesTree) :=
  fun _ ↦ SequenceSpace.not_separableSpace_strongDual_jamesTreeSpace
    (dualEquiv.surjective.denseRange.separableSpace dualEquiv.continuous)

/-- The canonical James tree space `PaperLib.JamesTree` is non-reflexive. -/
theorem not_surjective_inclusionInDoubleDual :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ PaperLib.JamesTree) :=
  fun hsurj ↦ by
    have : SeparableSpace (StrongDual ℝ (StrongDual ℝ PaperLib.JamesTree)) :=
      hsurj.denseRange.separableSpace
        (NormedSpace.inclusionInDoubleDual ℝ PaperLib.JamesTree).continuous
    exact not_separableSpace_strongDual
      (TauCeti.separableSpace_of_separableSpace_strongDual ℝ
        (StrongDual ℝ PaperLib.JamesTree))

/-- Girardi's theorem on `PaperLib.JamesTree`: `StrongDual ℝ PaperLib.JamesTree` is
asymptotically uniformly convex (`AsymptoticConvexity.IsAUC`). -/
theorem isAUC_strongDual : AsymptoticConvexity.IsAUC ℝ (StrongDual ℝ PaperLib.JamesTree) :=
  isAUC_of_linearIsometryEquiv dualEquiv SequenceSpace.isAUC_strongDual_jamesTreeSpace

/-- The continuous dual `StrongDual ℝ PaperLib.JamesTree` is asymptotically midpoint uniformly
convex (`AsymptoticConvexity.IsAMUC`). -/
theorem isAMUC_strongDual : AsymptoticConvexity.IsAMUC ℝ (StrongDual ℝ PaperLib.JamesTree) :=
  AsymptoticConvexity.isAUC_to_isAMUC isAUC_strongDual

end PaperLib.JamesTree

end
