module

public import PaperLib.Analysis.SchauderFrame.Basic
public import PaperLib.Analysis.SchauderFrame.KernelDecay
public import PaperLib.Analysis.InnerProductSpace.FeichtingerPartition.Basic
public import Mathlib.Data.PNat.Interval

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Approximate Schauder Frames, Localization, and Approximate Riesz Sequences

Banach-space theory of approximate Schauder frames (ASFs), bounded-below pairs, intrinsically
localized pairs, diagonally dominant partitions / approximate Riesz sequences (ARSs), the
Banach-space Feichtinger conjecture in diagonal-dominance form (which fails in general on
`lp (fun _ : ℕ ↦ 𝕜) 2` yet holds for localized ASFs), the localization-to-partition theorem, the
Hilbert-space Schur bridge to finite unions of Riesz sequences, and non-vacuity and sharpness
witnesses on `lp (fun _ : ℕ ↦ 𝕜) 2`.

## Main declarations

* Approximate Schauder frames (`NormedSpace`): `IsApproxSchauderFrame`,
  `IsUnconditionalApproxSchauderFrame`, `isApproxSchauderFrame_def`, `isApproxSchauderFrame_iff`,
  `isApproxSchauderFrame_iff_tendsto_sum`, `isUnconditionalApproxSchauderFrame_def`,
  `isUnconditionalApproxSchauderFrame_iff`, `IsSchauderFrame.isApproxSchauderFrame`,
  `IsUnconditionalSchauderFrame.isUnconditionalApproxSchauderFrame`,
  `IsUnconditionalApproxSchauderFrame.isApproxSchauderFrame`,
  `IsApproxSchauderFrame.isSchauderFrame_map_symm`,
  `IsUnconditionalApproxSchauderFrame.isUnconditionalSchauderFrame_map_symm`,
  `IsApproxSchauderFrame.topologicalClosure_span_eq_top`,
  `IsApproxSchauderFrame.separableSpace`, `IsApproxSchauderFrame.bddAbove_opNorm_partialSum`,
  `IsApproxSchauderFrame.map_equiv`, `IsUnconditionalApproxSchauderFrame.map_equiv`,
  `IsApproxSchauderFrame.splice_zero_left`, `IsUnconditionalApproxSchauderFrame.splice_zero_left`,
  `eq_of_tendsto_schauderFramePartialSum`, `eq_of_hasSum_dual_smul`,
  `IsApproxSchauderFrame.existsUnique_equiv`,
  `IsUnconditionalApproxSchauderFrame.existsUnique_equiv`,
  `isApproxSchauderFrame_iff_bijective_clm`, `isApproxSchauderFrame_iff_bijective_tendsto`,
  `isUnconditionalApproxSchauderFrame_iff_bijective_clm`,
  `isUnconditionalApproxSchauderFrame_iff_bijective_hasSum`, `sum_Icc_pnat_eq_sum_range`,
  `tendsto_Icc_pnat_iff_range`, `tendsto_Icc_one_iff_range`.
* Bounded-below and localized pairs (`NormedSpace`): `IsBoundedBelowPair`,
  `isBoundedBelowPair_def`, `isBoundedBelowPair_iff`, `isBoundedBelowPair_iff_pos_iInf`,
  `not_isBoundedBelowPair_of_subsingleton`, `IsBoundedBelowPair.map_equiv`,
  `IsLocalizedPairWith`, `isLocalizedPairWith_def`, `isLocalizedPairWith_iff`,
  `IsLocalizedPairWith.summable_norm_dual_apply`,
  `IsLocalizedPairWith.summable_norm_dual_apply_offDiag`, `IsLocalizedPairWith.map_equiv`,
  `IsLocalizedPair`, `isLocalizedPair_def`, `isLocalizedPair_iff`, `IsLocalizedPair.map_equiv`.
* Diagonally dominant pairs and approximate Riesz sequences (`NormedSpace`):
  `IsDiagDominantPairOn`, `isDiagDominantPairOn_def`, `isDiagDominantPairOn_iff`,
  `isDiagDominantPairOn_iff_pos_iInf`, `IsDiagDominantPairOn.map_equiv`,
  `IsFiniteUnionOfDiagDominantPairs`, `isFiniteUnionOfDiagDominantPairs_def`,
  `isFiniteUnionOfDiagDominantPairs_iff`, `IsFiniteUnionOfDiagDominantPairs.isBoundedBelowPair`,
  `IsFiniteUnionOfDiagDominantPairs.map_equiv`, `IsApproxRieszSequence`,
  `isApproxRieszSequence_def`, `isApproxRieszSequence_iff`, `IsApproxRieszSequence.map_equiv`.
* Banach-space Feichtinger conjecture (`NormedSpace`, diagonal-dominance form):
  `BanachFeichtingerConjectureFor`, `banachFeichtingerConjectureFor_def`,
  `banachFeichtingerConjectureFor_iff`, `BanachFeichtingerConjectureUniv`,
  `banachFeichtingerConjectureUniv_def`, `banachFeichtingerConjectureUniv_iff`,
  `BanachFeichtingerConjecture`, `banachFeichtingerConjecture_def`,
  `banachFeichtingerConjecture_iff`, `banachFeichtingerConjectureFor_congr`,
  `banachFeichtingerConjectureFor_of_subsingleton`.
* Localization-to-partition theorem (`NormedSpace`):
  `isDiagDominantPairOn_mod_of_isLocalizedPairWith`,
  `IsFiniteUnionOfDiagDominantPairs.of_isBoundedBelow_of_isLocalized`,
  `IsApproxRieszSequence.of_isBoundedBelow_of_isLocalized`.
* Hilbert-space Schur bridge (`InnerProductSpace`):
  `InnerProductSpace.isRieszSequence_of_isDiagDominantPairOn`,
  `InnerProductSpace.IsApproxSchauderFrame.norm_sq_le_two_mul_const`,
  `InnerProductSpace.IsApproxRieszSequence.isFiniteUnionOfRieszSequences`.
* Non-vacuity and sharpness witnesses (`NormedSpace`):
  `isUnconditionalApproxSchauderFrame_lp_two_dup`, `isApproxSchauderFrame_lp_two_dup`,
  `isBoundedBelowPair_lp_two_dup`, `isLocalizedPairWith_lp_two_dup`,
  `isLocalizedPair_lp_two_dup`, `not_isDiagDominantPairOn_univ_lp_two_dup`,
  `isFiniteUnionOfDiagDominantPairs_lp_two_dup`, `isApproxRieszSequence_lp_two_dup`,
  `not_isBoundedBelowPair_zero`, `not_isApproxSchauderFrame_zero`.

## References

* K. Mahesh Krishna, *Localized Bounded Below Approximate Schauder Frames are Finite Unions of
  Approximate Riesz Sequences*, arXiv:2301.03365 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace Function

namespace NormedSpace

/-! ### 1. Approximate Schauder frames -/

section ApproxDefs

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A pair `(a, bDual)` in `E × StrongDual 𝕜 E` is an *approximate Schauder frame* of `E` if
there exists a continuous linear equivalence `S : E ≃L[𝕜] E` such that the partial sums
`schauderFramePartialSum 𝕜 a bDual n x` converge to `S x` for every `x : E`. -/
def IsApproxSchauderFrame (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : Prop :=
  ∃ S : E ≃L[𝕜] E,
    ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x))

/-- A pair `(a, bDual)` in `E × StrongDual 𝕜 E` is an *unconditional approximate Schauder frame*
of `E` if there exists `S : E ≃L[𝕜] E` such that `bDual n x • a n` has unconditional sum `S x`
for every `x : E`. -/
def IsUnconditionalApproxSchauderFrame (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : Prop :=
  ∃ S : E ≃L[𝕜] E, ∀ x : E, HasSum (fun n ↦ bDual n x • a n) (S x)

variable {𝕜} {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

lemma isApproxSchauderFrame_def : IsApproxSchauderFrame 𝕜 a bDual ↔
    ∃ S : E ≃L[𝕜] E,
      ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x)) :=
  Iff.rfl

@[simp, grind =]
lemma isApproxSchauderFrame_iff : IsApproxSchauderFrame 𝕜 a bDual ↔
    ∃ S : E ≃L[𝕜] E,
      ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x)) :=
  Iff.rfl

/-- Summation formulation of `IsApproxSchauderFrame` expanding `schauderFramePartialSum`. -/
theorem isApproxSchauderFrame_iff_tendsto_sum : IsApproxSchauderFrame 𝕜 a bDual ↔
    ∃ S : E ≃L[𝕜] E,
      ∀ x : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, bDual k x • a k) atTop (𝓝 (S x)) := by
  simp only [isApproxSchauderFrame_def, schauderFramePartialSum_apply]

lemma isUnconditionalApproxSchauderFrame_def : IsUnconditionalApproxSchauderFrame 𝕜 a bDual ↔
    ∃ S : E ≃L[𝕜] E, ∀ x : E, HasSum (fun n ↦ bDual n x • a n) (S x) :=
  Iff.rfl

@[simp, grind =]
lemma isUnconditionalApproxSchauderFrame_iff : IsUnconditionalApproxSchauderFrame 𝕜 a bDual ↔
    ∃ S : E ≃L[𝕜] E, ∀ x : E, HasSum (fun n ↦ bDual n x • a n) (S x) :=
  Iff.rfl

/-- Every Schauder frame is an approximate Schauder frame (with `S = id`). -/
theorem IsSchauderFrame.isApproxSchauderFrame (hf : IsSchauderFrame 𝕜 a bDual) :
    IsApproxSchauderFrame 𝕜 a bDual :=
  ⟨ContinuousLinearEquiv.refl 𝕜 E, fun x ↦ hf.tendsto_partialSum x⟩

/-- Every unconditional Schauder frame is an unconditional approximate Schauder frame. -/
theorem IsUnconditionalSchauderFrame.isUnconditionalApproxSchauderFrame
    (hf : IsUnconditionalSchauderFrame 𝕜 a bDual) :
    IsUnconditionalApproxSchauderFrame 𝕜 a bDual :=
  ⟨ContinuousLinearEquiv.refl 𝕜 E, fun x ↦ hf.hasSum x⟩

/-- Every unconditional approximate Schauder frame is an approximate Schauder frame. -/
theorem IsUnconditionalApproxSchauderFrame.isApproxSchauderFrame
    (hf : IsUnconditionalApproxSchauderFrame 𝕜 a bDual) : IsApproxSchauderFrame 𝕜 a bDual := by
  obtain ⟨S, hS⟩ := hf
  exact isApproxSchauderFrame_iff_tendsto_sum.mpr ⟨S, fun x ↦ (hS x).tendsto_sum_nat⟩

/-- Rescaling either the primal or dual sequence of an approximate Schauder frame by the inverse
of its frame operator yields an exact Schauder frame. -/
theorem IsApproxSchauderFrame.isSchauderFrame_map_symm (hf : IsApproxSchauderFrame 𝕜 a bDual) :
    ∃ S : E ≃L[𝕜] E,
      IsSchauderFrame 𝕜 (fun n ↦ S.symm (a n)) bDual ∧
        IsSchauderFrame 𝕜 a (fun n ↦ (bDual n).comp S.symm.toContinuousLinearMap) := by
  obtain ⟨S, hS⟩ := isApproxSchauderFrame_iff_tendsto_sum.mp hf
  exact ⟨S, isSchauderFrame_map_symm_of_tendsto S hS⟩

/-- Rescaling either the primal or dual sequence of an unconditional approximate Schauder frame by
the inverse of its frame operator yields an exact unconditional Schauder frame. -/
theorem IsUnconditionalApproxSchauderFrame.isUnconditionalSchauderFrame_map_symm
    (hf : IsUnconditionalApproxSchauderFrame 𝕜 a bDual) :
    ∃ S : E ≃L[𝕜] E,
      IsUnconditionalSchauderFrame 𝕜 (fun n ↦ S.symm (a n)) bDual ∧
        IsUnconditionalSchauderFrame 𝕜 a
          (fun n ↦ (bDual n).comp S.symm.toContinuousLinearMap) := by
  obtain ⟨S, hS⟩ := hf
  exact ⟨S, isUnconditionalSchauderFrame_map_symm_of_hasSum S hS⟩

/-- The closed linear span of the primal vectors of an approximate Schauder frame is the whole
space. -/
theorem IsApproxSchauderFrame.topologicalClosure_span_eq_top
    (hf : IsApproxSchauderFrame 𝕜 a bDual) :
    (Submodule.span 𝕜 (Set.range a)).topologicalClosure = ⊤ := by
  obtain ⟨_, _, hsf⟩ := hf.isSchauderFrame_map_symm
  exact hsf.topologicalClosure_span_eq_top

/-- A seminormed space over a separable nontrivially normed field admitting an approximate Schauder
frame is separable. -/
theorem IsApproxSchauderFrame.separableSpace [SeparableSpace 𝕜]
    (hf : IsApproxSchauderFrame 𝕜 a bDual) : SeparableSpace E := by
  obtain ⟨_, _, hsf⟩ := hf.isSchauderFrame_map_symm
  exact hsf.separableSpace

/-- By Banach--Steinhaus, partial-sum operator norms of an approximate Schauder frame on a
complete seminormed space are uniformly bounded above. -/
theorem IsApproxSchauderFrame.bddAbove_opNorm_partialSum [CompleteSpace E]
    (hf : IsApproxSchauderFrame 𝕜 a bDual) :
    BddAbove (Set.range fun n ↦ ‖schauderFramePartialSum 𝕜 a bDual n‖) := by
  obtain ⟨S, _, hsf⟩ := hf.isSchauderFrame_map_symm
  obtain ⟨C, hC⟩ := hsf.bddAbove_opNorm_partialSum
  refine ⟨max C 0 * ‖S.toContinuousLinearMap‖, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  have hcomp : schauderFramePartialSum 𝕜 a bDual n =
      (schauderFramePartialSum 𝕜 a (fun k ↦ (bDual k).comp S.symm.toContinuousLinearMap) n).comp
        S.toContinuousLinearMap := by
    ext x
    simp [schauderFramePartialSum_apply]
  rw [hcomp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((hC (Set.mem_range_self n)).trans (le_max_left C 0)) (norm_nonneg _)

/-- Splicing zeros into the primal sequence and arbitrary functionals into the dual sequence on a
coinfinite set `I ⊆ ℕ` preserves `IsApproxSchauderFrame`. -/
theorem IsApproxSchauderFrame.splice_zero_left {I : Set ℕ} (hIc : Iᶜ.Infinite)
    (hf : IsApproxSchauderFrame 𝕜 a bDual) (dDual : ℕ → StrongDual 𝕜 E) :
    IsApproxSchauderFrame 𝕜 (spliceSeq I (fun _ ↦ (0 : E)) a) (spliceSeq I dDual bDual) := by
  classical
  obtain ⟨S, hS⟩ := isApproxSchauderFrame_iff_tendsto_sum.mp hf
  refine isApproxSchauderFrame_iff_tendsto_sum.mpr ⟨S, fun x ↦ ?_⟩
  have hterm (k : ℕ) :
      spliceSeq I dDual bDual k x • spliceSeq I (fun _ ↦ (0 : E)) a k =
        if k ∈ I then (0 : E)
        else bDual (Nat.count (· ∉ I) k) x • a (Nat.count (· ∉ I) k) := by
    by_cases hk : k ∈ I <;> simp [spliceSeq_of_mem, spliceSeq_of_notMem, hk]
  have hsum : (fun N ↦ ∑ k ∈ Finset.range N,
      spliceSeq I dDual bDual k x • spliceSeq I (fun _ ↦ (0 : E)) a k) =
      fun N ↦ ∑ j ∈ Finset.range (Nat.count (· ∉ I) N), bDual j x • a j := by
    ext N
    simp_rw [hterm]
    exact sum_range_spliceSeq I (fun j ↦ bDual j x • a j) N
  rw [hsum]
  exact (hS x).comp (by convert tendsto_count_atTop_of_infinite hIc using 1)

/-- Splicing zeros into the primal sequence and arbitrary functionals into the dual sequence on a
coinfinite set `I ⊆ ℕ` preserves `IsUnconditionalApproxSchauderFrame`. -/
theorem IsUnconditionalApproxSchauderFrame.splice_zero_left {I : Set ℕ} (hIc : Iᶜ.Infinite)
    (hf : IsUnconditionalApproxSchauderFrame 𝕜 a bDual) (dDual : ℕ → StrongDual 𝕜 E) :
    IsUnconditionalApproxSchauderFrame 𝕜 (spliceSeq I (fun _ ↦ (0 : E)) a)
      (spliceSeq I dDual bDual) := by
  classical
  obtain ⟨S, hS⟩ := hf
  refine ⟨S, fun x ↦ ?_⟩
  have hIc' : (Set.ofPred (· ∉ I)).Infinite := by simpa [Set.ofPred, Set.compl_def] using hIc
  have hzero : ∀ k ∉ Set.range (Nat.nth (· ∉ I)),
      spliceSeq I dDual bDual k x • spliceSeq I (fun _ ↦ (0 : E)) a k = 0 := fun k hk ↦ by
    rw [Nat.range_nth_of_infinite hIc'] at hk
    have hkI : k ∈ I := not_not.mp (by simpa [Set.mem_ofPred_eq] using hk)
    simp [spliceSeq_of_mem, hkI]
  rw [← (Nat.nth_strictMono hIc').injective.hasSum_iff hzero]
  have hcomp : ((fun k ↦ spliceSeq I dDual bDual k x • spliceSeq I (fun _ ↦ (0 : E)) a k) ∘
      Nat.nth (· ∉ I)) = fun j ↦ bDual j x • a j := by
    ext j
    simp [spliceSeq_nth_compl hIc]
  rw [hcomp]
  exact hS x

end ApproxDefs

section MapEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Transporting an approximate Schauder frame along a continuous linear equivalence
`T : E ≃L[𝕜] F`. -/
theorem IsApproxSchauderFrame.map_equiv {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (hf : IsApproxSchauderFrame 𝕜 a bDual) (T : E ≃L[𝕜] F) :
    IsApproxSchauderFrame 𝕜 (fun n ↦ T (a n))
      (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) := by
  obtain ⟨S, hS⟩ := isApproxSchauderFrame_iff_tendsto_sum.mp hf
  refine isApproxSchauderFrame_iff_tendsto_sum.mpr ⟨T.symm.trans (S.trans T), fun y ↦ ?_⟩
  have hfun : (fun n ↦ T (∑ k ∈ Finset.range n, bDual k (T.symm y) • a k)) =
      fun n ↦ ∑ k ∈ Finset.range n,
        ((bDual k).comp T.symm.toContinuousLinearMap) y • T (a k) := by
    ext n
    simp [map_sum, map_smul]
  simpa only [Function.comp_def, hfun, ContinuousLinearEquiv.trans_apply] using
    (T.continuous.tendsto (S (T.symm y))).comp (hS (T.symm y))

/-- Transporting an unconditional approximate Schauder frame along a continuous linear equivalence
`T : E ≃L[𝕜] F`. -/
theorem IsUnconditionalApproxSchauderFrame.map_equiv {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (hf : IsUnconditionalApproxSchauderFrame 𝕜 a bDual) (T : E ≃L[𝕜] F) :
    IsUnconditionalApproxSchauderFrame 𝕜 (fun n ↦ T (a n))
      (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) := by
  obtain ⟨S, hS⟩ := hf
  refine ⟨T.symm.trans (S.trans T), fun y ↦ ?_⟩
  simpa [Function.comp_def, map_smul] using (hS (T.symm y)).map T.toLinearMap T.continuous

end MapEquiv

section Uniqueness

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [T2Space E] {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- In a Hausdorff space, the frame operator witnessing `IsApproxSchauderFrame` is unique. -/
theorem eq_of_tendsto_schauderFramePartialSum {S₁ S₂ : E ≃L[𝕜] E}
    (h₁ : ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S₁ x)))
    (h₂ : ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S₂ x))) :
    S₁ = S₂ :=
  DFunLike.ext S₁ S₂ fun x ↦ tendsto_nhds_unique (h₁ x) (h₂ x)

/-- In a Hausdorff space, the frame operator witnessing `IsUnconditionalApproxSchauderFrame` is
unique. -/
theorem eq_of_hasSum_dual_smul {S₁ S₂ : E ≃L[𝕜] E}
    (h₁ : ∀ x : E, HasSum (fun n ↦ bDual n x • a n) (S₁ x))
    (h₂ : ∀ x : E, HasSum (fun n ↦ bDual n x • a n) (S₂ x)) :
    S₁ = S₂ :=
  DFunLike.ext S₁ S₂ fun x ↦ (h₁ x).unique (h₂ x)

/-- Existence and uniqueness of the frame operator of an approximate Schauder frame in a Hausdorff
space. -/
theorem IsApproxSchauderFrame.existsUnique_equiv (hf : IsApproxSchauderFrame 𝕜 a bDual) :
    ∃! S : E ≃L[𝕜] E,
      ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x)) :=
  let ⟨S, hS⟩ := hf
  ⟨S, hS, fun _ hS' ↦ eq_of_tendsto_schauderFramePartialSum hS' hS⟩

/-- Existence and uniqueness of the frame operator of an unconditional approximate Schauder frame
in a Hausdorff space. -/
theorem IsUnconditionalApproxSchauderFrame.existsUnique_equiv
    (hf : IsUnconditionalApproxSchauderFrame 𝕜 a bDual) :
    ∃! S : E ≃L[𝕜] E, ∀ x : E, HasSum (fun n ↦ bDual n x • a n) (S x) :=
  let ⟨S, hS⟩ := hf
  ⟨S, hS, fun _ hS' ↦ eq_of_hasSum_dual_smul hS' hS⟩

end Uniqueness

section BanachCharacterizations

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- Open-mapping characterization: on a Banach space, `(a, bDual)` is an approximate Schauder
frame iff its partial sums converge pointwise to a bijective continuous linear operator
`S : E →L[𝕜] E`. -/
theorem isApproxSchauderFrame_iff_bijective_clm :
    IsApproxSchauderFrame 𝕜 a bDual ↔
      ∃ S : E →L[𝕜] E, Function.Bijective S ∧
        ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x)) := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S.toContinuousLinearMap, S.bijective, hS⟩,
    fun ⟨S, hbij, hS⟩ ↦ ?_⟩
  refine ⟨ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2), fun x ↦ ?_⟩
  simpa using hS x

private noncomputable def linearMapOfTendstoPartialSum {S : E → E}
    (hS : ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x))) :
    E →ₗ[𝕜] E where
  toFun := S
  map_add' x y := by
    have h2 : Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n (x + y)) atTop
        (𝓝 (S x + S y)) := by
      simpa only [map_add] using (hS x).add (hS y)
    exact tendsto_nhds_unique (hS (x + y)) h2
  map_smul' c x := by
    have h2 : Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n (c • x)) atTop
        (𝓝 (c • S x)) := by
      simpa only [map_smul] using (hS x).const_smul c
    exact tendsto_nhds_unique (hS (c • x)) h2

private lemma exists_bound_linearMapOfTendstoPartialSum {S : E → E}
    (hS : ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x))) :
    ∃ C : ℝ, ∀ x : E, ‖linearMapOfTendstoPartialSum hS x‖ ≤ C * ‖x‖ := by
  have hpt : ∀ x : E, ∃ C : ℝ, ∀ n : ℕ, ‖schauderFramePartialSum 𝕜 a bDual n x‖ ≤ C := fun x ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hS x).norm) 1 zero_lt_one
    refine ⟨max (‖S x‖ + 1) ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun k ↦ ‖schauderFramePartialSum 𝕜 a bDual k x‖), fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have hdist := hN n hn
      rw [Real.dist_eq, abs_lt] at hdist
      exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right <| Finset.le_sup' (fun k ↦ ‖schauderFramePartialSum 𝕜 a bDual k x‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.lt_of_not_ge hn)))
  obtain ⟨C, hC⟩ := banach_steinhaus (g := schauderFramePartialSum 𝕜 a bDual) hpt
  refine ⟨max C 0, fun x ↦ ?_⟩
  refine le_of_tendsto (hS x).norm (Eventually.of_forall fun n ↦ ?_)
  exact (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0)) (norm_nonneg x))

private noncomputable def clmOfTendstoPartialSum {S : E → E}
    (hS : ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x))) :
    E →L[𝕜] E :=
  (linearMapOfTendstoPartialSum hS).mkContinuous
    (Classical.choose (exists_bound_linearMapOfTendstoPartialSum hS))
    (Classical.choose_spec (exists_bound_linearMapOfTendstoPartialSum hS))

private lemma clmOfTendstoPartialSum_apply {S : E → E}
    (hS : ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x)))
    (x : E) : clmOfTendstoPartialSum hS x = S x :=
  rfl

/-- Banach--Steinhaus + Open Mapping characterization: on a Banach space, `(a, bDual)` is an
approximate Schauder frame iff its partial sums converge pointwise to some bijective map
`S : E → E` (linearity, continuity, and continuous invertibility follow automatically). -/
theorem isApproxSchauderFrame_iff_bijective_tendsto :
    IsApproxSchauderFrame 𝕜 a bDual ↔
      ∃ S : E → E, Function.Bijective S ∧
        ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x)) := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S, S.bijective, hS⟩, fun ⟨S, hbij, hS⟩ ↦ ?_⟩
  have hfun : (clmOfTendstoPartialSum hS : E → E) = S :=
    funext (clmOfTendstoPartialSum_apply hS)
  refine isApproxSchauderFrame_iff_bijective_clm.mpr
    ⟨clmOfTendstoPartialSum hS, by rw [hfun]; exact hbij, fun x ↦ by
      simpa only [clmOfTendstoPartialSum_apply] using hS x⟩

/-- Open-mapping characterization for unconditional approximate Schauder frames on a Banach
space. -/
theorem isUnconditionalApproxSchauderFrame_iff_bijective_clm :
    IsUnconditionalApproxSchauderFrame 𝕜 a bDual ↔
      ∃ S : E →L[𝕜] E, Function.Bijective S ∧ ∀ x : E, HasSum (fun n ↦ bDual n x • a n) (S x) := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S.toContinuousLinearMap, S.bijective, hS⟩, fun ⟨S, hbij, hS⟩ ↦ ?_⟩
  refine ⟨ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2), fun x ↦ ?_⟩
  simpa using hS x

/-- Banach--Steinhaus + Open Mapping characterization for unconditional approximate Schauder
frames on a Banach space. -/
theorem isUnconditionalApproxSchauderFrame_iff_bijective_hasSum :
    IsUnconditionalApproxSchauderFrame 𝕜 a bDual ↔
      ∃ S : E → E, Function.Bijective S ∧ ∀ x : E, HasSum (fun n ↦ bDual n x • a n) (S x) := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S, S.bijective, hS⟩, fun ⟨S, hbij, hS⟩ ↦ ?_⟩
  have htend : ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x)) :=
    fun x ↦ by simpa only [schauderFramePartialSum_apply] using (hS x).tendsto_sum_nat
  have hfun : (clmOfTendstoPartialSum htend : E → E) = S :=
    funext (clmOfTendstoPartialSum_apply htend)
  refine isUnconditionalApproxSchauderFrame_iff_bijective_clm.mpr
    ⟨clmOfTendstoPartialSum htend, by rw [hfun]; exact hbij, fun x ↦ by
      simpa only [clmOfTendstoPartialSum_apply] using hS x⟩

end BanachCharacterizations

section OneIndexed

/-- Equivalence between `1`-indexed `Finset.Icc (1 : ℕ+) N` sums and `0`-indexed
`Finset.range (N : ℕ)` sums via `Nat.succPNat`. -/
theorem sum_Icc_pnat_eq_sum_range {M : Type*} [AddCommMonoid M] (u : ℕ+ → M) (N : ℕ+) :
    ∑ k ∈ Finset.Icc (1 : ℕ+) N, u k = ∑ k ∈ Finset.range (N : ℕ), u (Nat.succPNat k) := by
  refine Finset.sum_bij (fun k _ ↦ k.natPred) ?_ ?_ ?_ ?_
  · intro k hk
    have hle : (k : ℕ) ≤ N := (Finset.mem_Icc.mp hk).2
    have hpos : 0 < (k : ℕ) := k.pos
    exact Finset.mem_range.mpr (by change (k : ℕ) - 1 < (N : ℕ); omega)
  · intro k₁ _ k₂ _ heq
    exact PNat.natPred_injective heq
  · intro j hj
    refine ⟨Nat.succPNat j, Finset.mem_Icc.mpr ⟨Subtype.coe_le_coe.mp (Nat.succ_pos j), ?_⟩,
      Nat.natPred_succPNat j⟩
    exact Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  · intro k _
    rw [PNat.succPNat_natPred]

private lemma tendsto_pnat_coe_atTop : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 1, Nat.succ_le_iff.mp (le_max_right b 1)⟩,
    fun _ hN ↦ (le_max_left b 1).trans hN⟩

/-- Equivalence between convergence of `1`-indexed `ℕ+` partial sums `∑ k ∈ Finset.Icc 1 N, u k`
and `0`-indexed `Finset.range n` partial sums `∑ k ∈ Finset.range n, u (Nat.succPNat k)`. -/
theorem tendsto_Icc_pnat_iff_range {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (u : ℕ+ → M) (l : M) :
    Tendsto (fun N : ℕ+ ↦ ∑ k ∈ Finset.Icc (1 : ℕ+) N, u k) atTop (𝓝 l) ↔
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, u (Nat.succPNat k)) atTop (𝓝 l) := by
  simp_rw [sum_Icc_pnat_eq_sum_range]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp tendsto_pnat_coe_atTop⟩
  let toPNat : ℕ → ℕ+ := fun n ↦ ⟨max n 1, Nat.succ_le_iff.mp (le_max_right n 1)⟩
  have hto : Tendsto toPNat atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℕ), fun n hn ↦ by
      change (N : ℕ) ≤ max n 1
      exact hn.trans (le_max_left n 1)⟩
  refine (h.comp hto).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  change (∑ k ∈ Finset.range (max n 1), u (Nat.succPNat k)) =
    ∑ k ∈ Finset.range n, u (Nat.succPNat k)
  rw [max_eq_left hn]

/-- Equivalence between convergence of `1`-indexed `ℕ` partial sums `∑ k ∈ Finset.Icc 1 N, u k`
and `0`-indexed `Finset.range n` partial sums `∑ k ∈ Finset.range n, u (k + 1)`. -/
theorem tendsto_Icc_one_iff_range {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (u : ℕ → M) (l : M) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, u k) atTop (𝓝 l) ↔
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, u (k + 1)) atTop (𝓝 l) := by
  have hsum (N : ℕ) : ∑ k ∈ Finset.Icc 1 N, u k = ∑ k ∈ Finset.range N, u (k + 1) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      have h1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have h2 : k ≤ N := (Finset.mem_Icc.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
      have h2 : 1 ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
      omega
    · intro j hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩, by omega⟩
    · intro k hk
      rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]
  simp_rw [hsum]

end OneIndexed

/-! ### 2. Bounded-below and intrinsically localized pairs -/

section BoundedAndLocalized

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A pair `(a, bDual)` in `E × StrongDual 𝕜 E` is *bounded below* if there exists `C > 0` such
that `C ≤ ‖bDual n (a n)‖` for all `n : ℕ`. -/
def IsBoundedBelowPair (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : Prop :=
  ∃ C > 0, ∀ n : ℕ, C ≤ ‖bDual n (a n)‖

/-- A pair `(a, bDual)` in `E × StrongDual 𝕜 E` is *intrinsically `(s, A)`-localized* if `1 < s`,
`0 < A`, and `‖bDual n (a m)‖ ≤ A / (1 + |(n : ℝ) - m|) ^ s` for all `n, m : ℕ`. -/
def IsLocalizedPairWith (s A : ℝ) (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : Prop :=
  1 < s ∧ 0 < A ∧ ∀ n m : ℕ, ‖bDual n (a m)‖ ≤ A / (1 + |(n : ℝ) - m|) ^ s

/-- A pair `(a, bDual)` is *intrinsically localized* if it is `(s, A)`-localized for some
`s > 1` and `A > 0`. -/
def IsLocalizedPair (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : Prop :=
  ∃ s A : ℝ, IsLocalizedPairWith 𝕜 s A a bDual

variable {𝕜} {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

lemma isBoundedBelowPair_def : IsBoundedBelowPair 𝕜 a bDual ↔
    ∃ C > 0, ∀ n : ℕ, C ≤ ‖bDual n (a n)‖ := Iff.rfl

@[simp, grind =]
lemma isBoundedBelowPair_iff : IsBoundedBelowPair 𝕜 a bDual ↔
    ∃ C > 0, ∀ n : ℕ, C ≤ ‖bDual n (a n)‖ := Iff.rfl

/-- Infimum characterization of `IsBoundedBelowPair`: bounded below iff `0 < ⨅ n, ‖bDual n (a n)‖`.
-/
theorem isBoundedBelowPair_iff_pos_iInf :
    IsBoundedBelowPair 𝕜 a bDual ↔ 0 < ⨅ n : ℕ, ‖bDual n (a n)‖ := by
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ ‖bDual n (a n)‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  exact ⟨fun ⟨C, hC, hle⟩ ↦ hC.trans_le (le_ciInf hle),
    fun hpos ↦ ⟨⨅ n : ℕ, ‖bDual n (a n)‖, hpos, fun n ↦ ciInf_le hbdd n⟩⟩

/-- No pair in a subsingleton space can be bounded below. -/
theorem not_isBoundedBelowPair_of_subsingleton [Subsingleton E] (a : ℕ → E)
    (bDual : ℕ → StrongDual 𝕜 E) : ¬ IsBoundedBelowPair 𝕜 a bDual := by
  rintro ⟨C, hC, hle⟩
  have h0 := hle 0
  rw [Subsingleton.elim (a 0) 0, map_zero, norm_zero] at h0
  linarith

lemma isLocalizedPairWith_def {s A : ℝ} :
    IsLocalizedPairWith 𝕜 s A a bDual ↔
      1 < s ∧ 0 < A ∧ ∀ n m : ℕ, ‖bDual n (a m)‖ ≤ A / (1 + |(n : ℝ) - m|) ^ s := Iff.rfl

@[simp, grind =]
lemma isLocalizedPairWith_iff {s A : ℝ} :
    IsLocalizedPairWith 𝕜 s A a bDual ↔
      1 < s ∧ 0 < A ∧ ∀ n m : ℕ, ‖bDual n (a m)‖ ≤ A / (1 + |(n : ℝ) - m|) ^ s := Iff.rfl

/-- For any `(s, A)`-localized pair `(a, bDual)` and any `n : ℕ`, the row norms
`m ↦ ‖bDual n (a m)‖` are summable over `ℕ`. -/
theorem IsLocalizedPairWith.summable_norm_dual_apply {s A : ℝ}
    (hl : IsLocalizedPairWith 𝕜 s A a bDual) (n : ℕ) :
    Summable fun m : ℕ ↦ ‖bDual n (a m)‖ := by
  have hsum : Summable fun m : ℕ ↦ A * (1 / (1 + |(m : ℝ) - n|) ^ s) :=
    (Real.summable_one_add_abs_sub_nat_rpow hl.1 (n : ℝ)).mul_left A
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [mul_one_div, abs_sub_comm (m : ℝ) n]
  exact hl.2.2 n m

/-- For any `(s, A)`-localized pair `(a, bDual)`, any subset `Q : Set ℕ`, and any `n : ℕ`, the
off-diagonal row norms `m ↦ ‖bDual n (a m.1)‖` are summable over `{m : ℕ // m ∈ Q ∧ m ≠ n}`. -/
theorem IsLocalizedPairWith.summable_norm_dual_apply_offDiag {s A : ℝ}
    (hl : IsLocalizedPairWith 𝕜 s A a bDual) (Q : Set ℕ) (n : ℕ) :
    Summable fun m : {m : ℕ // m ∈ Q ∧ m ≠ n} ↦ ‖bDual n (a m.val)‖ :=
  (hl.summable_norm_dual_apply n).comp_injective Subtype.val_injective

lemma isLocalizedPair_def : IsLocalizedPair 𝕜 a bDual ↔
    ∃ s A : ℝ, IsLocalizedPairWith 𝕜 s A a bDual := Iff.rfl

@[simp, grind =]
lemma isLocalizedPair_iff : IsLocalizedPair 𝕜 a bDual ↔
    ∃ s A : ℝ, IsLocalizedPairWith 𝕜 s A a bDual := Iff.rfl

section Transport

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E ≃L[𝕜] F)

private lemma map_equiv_dual_apply (n m : ℕ) :
    ((bDual n).comp T.symm.toContinuousLinearMap) (T (a m)) = bDual n (a m) := by
  simp

/-- Continuous linear equivalences preserve `IsBoundedBelowPair`. -/
theorem IsBoundedBelowPair.map_equiv (hb : IsBoundedBelowPair 𝕜 a bDual) :
    IsBoundedBelowPair 𝕜 (fun n ↦ T (a n))
      (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) := by
  simpa [isBoundedBelowPair_iff, map_equiv_dual_apply] using hb

/-- Continuous linear equivalences preserve `IsLocalizedPairWith`. -/
theorem IsLocalizedPairWith.map_equiv {s A : ℝ} (hl : IsLocalizedPairWith 𝕜 s A a bDual) :
    IsLocalizedPairWith 𝕜 s A (fun n ↦ T (a n))
      (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) := by
  simpa [isLocalizedPairWith_iff, map_equiv_dual_apply] using hl

/-- Continuous linear equivalences preserve `IsLocalizedPair`. -/
theorem IsLocalizedPair.map_equiv (hl : IsLocalizedPair 𝕜 a bDual) :
    IsLocalizedPair 𝕜 (fun n ↦ T (a n))
      (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) := by
  obtain ⟨s, A, hs⟩ := hl
  exact ⟨s, A, hs.map_equiv T⟩

end Transport

end BoundedAndLocalized

/-! ### 3. Diagonally dominant pairs and approximate Riesz sequences -/

section DiagDominantAndARS

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A subfamily `((a n, bDual n))_{n ∈ Q}` (`Q : Set ℕ`) is *diagonally dominant* if every row
`m ↦ ‖bDual n (a m.1)‖` over `Q \ {n}` is summable and `‖bDual n (a n)‖ - ∑' m, ‖bDual n (a m.1)‖`
is bounded below by some uniform `c > 0` across `n ∈ Q`. -/
def IsDiagDominantPairOn (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) (Q : Set ℕ) : Prop :=
  (∀ n ∈ Q, Summable fun m : {m : ℕ // m ∈ Q ∧ m ≠ n} ↦ ‖bDual n (a m.val)‖) ∧
    ∃ c > 0, ∀ n ∈ Q,
      c ≤ ‖bDual n (a n)‖ - ∑' m : {m : ℕ // m ∈ Q ∧ m ≠ n}, ‖bDual n (a m.val)‖

/-- A pair `(a, bDual)` is a *finite union of diagonally dominant pairs* if `ℕ` admits a finite
partition into `N > 0` nonempty pairwise disjoint subsets `Q 0, ..., Q (N - 1)` on each of which
`(a, bDual)` satisfies `IsDiagDominantPairOn`. -/
def IsFiniteUnionOfDiagDominantPairs (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : Prop :=
  ∃ (N : ℕ) (Q : Fin N → Set ℕ), 0 < N ∧ Pairwise (Disjoint on Q) ∧
    (⋃ j, Q j) = Set.univ ∧ (∀ j, (Q j).Nonempty) ∧
    ∀ j, IsDiagDominantPairOn 𝕜 a bDual (Q j)

/-- A pair `(a, bDual)` is an *approximate Riesz sequence* (ARS) of `E` if it is an approximate
Schauder frame of `E` and is a finite union of diagonally dominant subfamilies
(`IsFiniteUnionOfDiagDominantPairs`). -/
def IsApproxRieszSequence (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : Prop :=
  IsApproxSchauderFrame 𝕜 a bDual ∧ IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual

variable {𝕜} {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E} {Q : Set ℕ}

lemma isDiagDominantPairOn_def : IsDiagDominantPairOn 𝕜 a bDual Q ↔
    (∀ n ∈ Q, Summable fun m : {m : ℕ // m ∈ Q ∧ m ≠ n} ↦ ‖bDual n (a m.val)‖) ∧
      ∃ c > 0, ∀ n ∈ Q,
        c ≤ ‖bDual n (a n)‖ - ∑' m : {m : ℕ // m ∈ Q ∧ m ≠ n}, ‖bDual n (a m.val)‖ :=
  Iff.rfl

@[simp, grind =]
lemma isDiagDominantPairOn_iff : IsDiagDominantPairOn 𝕜 a bDual Q ↔
    (∀ n ∈ Q, Summable fun m : {m : ℕ // m ∈ Q ∧ m ≠ n} ↦ ‖bDual n (a m.val)‖) ∧
      ∃ c > 0, ∀ n ∈ Q,
        c ≤ ‖bDual n (a n)‖ - ∑' m : {m : ℕ // m ∈ Q ∧ m ≠ n}, ‖bDual n (a m.val)‖ :=
  Iff.rfl

/-- Guarded `iInf` characterization of `IsDiagDominantPairOn` on a nonempty subset `Q : Set ℕ`. -/
theorem isDiagDominantPairOn_iff_pos_iInf (hQ : Q.Nonempty) :
    IsDiagDominantPairOn 𝕜 a bDual Q ↔
      (∀ n ∈ Q, Summable fun m : {m : ℕ // m ∈ Q ∧ m ≠ n} ↦ ‖bDual n (a m.val)‖) ∧
        0 < ⨅ n : Q,
          (‖bDual n.val (a n.val)‖ - ∑' m : {m : ℕ // m ∈ Q ∧
              m ≠ n.val}, ‖bDual n.val (a m.val)‖) := by
  let _ : Nonempty Q := hQ.to_subtype
  constructor
  · rintro ⟨hsum, c, hc, hle⟩
    refine ⟨hsum, hc.trans_le (le_ciInf fun n ↦ hle n.val n.property)⟩
  · rintro ⟨hsum, hpos⟩
    set f : Q → ℝ := fun n ↦
      ‖bDual n.val (a n.val)‖ - ∑' m : {m : ℕ // m ∈ Q ∧ m ≠ n.val}, ‖bDual n.val (a m.val)‖
    have hbdd : BddBelow (Set.range f) := by
      by_contra hnb
      rw [Real.iInf_of_not_bddBelow hnb] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨hsum, ⨅ n : Q, f n, hpos, fun n hn ↦ ciInf_le hbdd ⟨n, hn⟩⟩

/-- Unguarded `iInf` characterization combining `Q.Nonempty` and `IsDiagDominantPairOn`: positivity
of the real `iInf` automatically forces `Q.Nonempty`. -/
theorem isDiagDominantPairOn_nonempty_iff_pos_iInf :
    (Q.Nonempty ∧ IsDiagDominantPairOn 𝕜 a bDual Q) ↔
      (∀ n ∈ Q, Summable fun m : {m : ℕ // m ∈ Q ∧ m ≠ n} ↦ ‖bDual n (a m.val)‖) ∧
        0 < ⨅ n : Q,
          (‖bDual n.val (a n.val)‖ - ∑' m : {m : ℕ // m ∈ Q ∧
              m ≠ n.val}, ‖bDual n.val (a m.val)‖) := by
  constructor
  · rintro ⟨hQ, hd⟩
    exact (isDiagDominantPairOn_iff_pos_iInf hQ).mp hd
  · rintro ⟨hsum, hpos⟩
    have hQ : Q.Nonempty := by
      by_contra hne
      have : IsEmpty Q := ⟨fun ⟨n, hn⟩ ↦ hne ⟨n, hn⟩⟩
      rw [Real.iInf_of_isEmpty] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨hQ, (isDiagDominantPairOn_iff_pos_iInf hQ).mpr ⟨hsum, hpos⟩⟩

lemma isFiniteUnionOfDiagDominantPairs_def : IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual ↔
    ∃ (N : ℕ) (Q : Fin N → Set ℕ), 0 < N ∧ Pairwise (Disjoint on Q) ∧
      (⋃ j, Q j) = Set.univ ∧ (∀ j, (Q j).Nonempty) ∧
      ∀ j, IsDiagDominantPairOn 𝕜 a bDual (Q j) := Iff.rfl

@[simp, grind =]
lemma isFiniteUnionOfDiagDominantPairs_iff : IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual ↔
    ∃ (N : ℕ) (Q : Fin N → Set ℕ), 0 < N ∧ Pairwise (Disjoint on Q) ∧
      (⋃ j, Q j) = Set.univ ∧ (∀ j, (Q j).Nonempty) ∧
      ∀ j, IsDiagDominantPairOn 𝕜 a bDual (Q j) := Iff.rfl

/-- `iInf` characterization of `IsFiniteUnionOfDiagDominantPairs` matching the literal partition
inequality across parts `Q 0, ..., Q (N - 1)`. -/
theorem isFiniteUnionOfDiagDominantPairs_iff_pos_iInf :
    IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual ↔
      ∃ (N : ℕ) (Q : Fin N → Set ℕ), 0 < N ∧ Pairwise (Disjoint on Q) ∧
        (⋃ j, Q j) = Set.univ ∧
        (∀ j, ∀ n ∈ Q j, Summable fun m : {m : ℕ // m ∈ Q j ∧ m ≠ n} ↦ ‖bDual n (a m.val)‖) ∧
        ∀ j, 0 < ⨅ n : Q j,
          (‖bDual n.val (a n.val)‖ - ∑' m : {m : ℕ // m ∈ Q j ∧
              m ≠ n.val}, ‖bDual n.val (a m.val)‖) := by
  constructor
  · rintro ⟨N, Q, hN, hdisj, huniv, hne, hparts⟩
    refine ⟨N, Q, hN, hdisj, huniv, fun j ↦ (hparts j).1, fun j ↦ ?_⟩
    exact ((isDiagDominantPairOn_iff_pos_iInf (hne j)).mp (hparts j)).2
  · rintro ⟨N, Q, hN, hdisj, huniv, hsum, hpos⟩
    have hpack : ∀ j, (Q j).Nonempty ∧ IsDiagDominantPairOn 𝕜 a bDual (Q j) := fun j ↦
      isDiagDominantPairOn_nonempty_iff_pos_iInf.mpr ⟨hsum j, hpos j⟩
    exact ⟨N, Q, hN, hdisj, huniv, fun j ↦ (hpack j).1, fun j ↦ (hpack j).2⟩

/-- Every finite union of diagonally dominant pairs is bounded below. -/
theorem IsFiniteUnionOfDiagDominantPairs.isBoundedBelowPair
    (hf : IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual) : IsBoundedBelowPair 𝕜 a bDual := by
  obtain ⟨N, Q, hN, _, huniv, _, hparts⟩ := hf
  have hc : ∀ j : Fin N, ∃ c > 0, ∀ n ∈ Q j,
      c ≤ ‖bDual n (a n)‖ - ∑' m : {m : ℕ // m ∈ Q j ∧ m ≠ n}, ‖bDual n (a m.val)‖ :=
    fun j ↦ (hparts j).2
  choose c hc_pos hcle using hc
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  refine ⟨Finset.univ.inf' hne c, (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hc_pos j, fun n ↦ ?_⟩
  have hn : n ∈ ⋃ j, Q j := huniv ▸ Set.mem_univ n
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hn
  have htsum_nn : 0 ≤ ∑' m : {m : ℕ // m ∈ Q j ∧ m ≠ n}, ‖bDual n (a m.val)‖ :=
    tsum_nonneg fun _ ↦ norm_nonneg _
  exact (Finset.inf'_le c (Finset.mem_univ j)).trans ((hcle j n hj).trans (by linarith))

lemma isApproxRieszSequence_def : IsApproxRieszSequence 𝕜 a bDual ↔
    IsApproxSchauderFrame 𝕜 a bDual ∧ IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual := Iff.rfl

@[simp, grind =]
lemma isApproxRieszSequence_iff : IsApproxRieszSequence 𝕜 a bDual ↔
    IsApproxSchauderFrame 𝕜 a bDual ∧ IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual := Iff.rfl

section Transport

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E ≃L[𝕜] F)

/-- Continuous linear equivalences preserve `IsDiagDominantPairOn`. -/
theorem IsDiagDominantPairOn.map_equiv (hd : IsDiagDominantPairOn 𝕜 a bDual Q) :
    IsDiagDominantPairOn 𝕜 (fun n ↦ T (a n))
      (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) Q := by
  simpa [isDiagDominantPairOn_iff] using hd

/-- Continuous linear equivalences preserve `IsFiniteUnionOfDiagDominantPairs`. -/
theorem IsFiniteUnionOfDiagDominantPairs.map_equiv
    (hd : IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual) :
    IsFiniteUnionOfDiagDominantPairs 𝕜 (fun n ↦ T (a n))
      (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) := by
  obtain ⟨N, Q, hN, hdisj, huniv, hne, hparts⟩ := hd
  exact ⟨N, Q, hN, hdisj, huniv, hne, fun j ↦ (hparts j).map_equiv T⟩

/-- Continuous linear equivalences preserve `IsApproxRieszSequence`. -/
theorem IsApproxRieszSequence.map_equiv (hr : IsApproxRieszSequence 𝕜 a bDual) :
    IsApproxRieszSequence 𝕜 (fun n ↦ T (a n))
      (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) :=
  ⟨hr.1.map_equiv T, hr.2.map_equiv T⟩

end Transport

end DiagDominantAndARS

/-! ### 4. Banach-space Feichtinger conjecture (diagonal-dominance form) -/

section BanachFeichtingerConjecture

/-- Object-wise **Banach-space Feichtinger conjecture** (diagonal-dominance form) for a space `E`
over `𝕜`: every bounded-below approximate Schauder frame of `E` is a finite union of diagonally
dominant pairs (`IsFiniteUnionOfDiagDominantPairs`). This fails in general on `lp (fun _ : ℕ ↦ 𝕜) 2`
for Riesz bases lacking a finite diagonally dominant partition, but holds for intrinsically
localized ASFs. -/
def BanachFeichtingerConjectureFor (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∀ (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E),
    IsApproxSchauderFrame 𝕜 a bDual → IsBoundedBelowPair 𝕜 a bDual →
      IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual

/-- Universe-polymorphic global **Banach-space Feichtinger conjecture** (diagonal-dominance form):
`BanachFeichtingerConjectureFor 𝕜 E` holds for every separable Banach space `E : Type u` over
`𝕜` (false for `[RCLike 𝕜]` on `lp (fun _ : ℕ ↦ 𝕜) 2`). -/
def BanachFeichtingerConjectureUniv.{u} (𝕜 : Type*) [NontriviallyNormedField 𝕜] : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [SeparableSpace E],
    BanachFeichtingerConjectureFor 𝕜 E

/-- Canonical **Banach-space Feichtinger conjecture** over `𝕜` (diagonal-dominance form): every
bounded-below approximate Schauder frame of any separable Banach space `E : Type` over `𝕜` is a
finite union of diagonally dominant pairs (false for `[RCLike 𝕜]` on `lp (fun _ : ℕ ↦ 𝕜) 2`). -/
def BanachFeichtingerConjecture (𝕜 : Type*) [NontriviallyNormedField 𝕜] : Prop :=
  BanachFeichtingerConjectureUniv.{0} 𝕜

lemma banachFeichtingerConjectureFor_def (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    BanachFeichtingerConjectureFor 𝕜 E ↔
      ∀ (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E),
        IsApproxSchauderFrame 𝕜 a bDual → IsBoundedBelowPair 𝕜 a bDual →
          IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual := Iff.rfl

@[simp, grind =]
lemma banachFeichtingerConjectureFor_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    BanachFeichtingerConjectureFor 𝕜 E ↔
      ∀ (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E),
        IsApproxSchauderFrame 𝕜 a bDual → IsBoundedBelowPair 𝕜 a bDual →
          IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual := Iff.rfl

lemma banachFeichtingerConjectureUniv_def.{u} (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    BanachFeichtingerConjectureUniv.{u} 𝕜 ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
        [SeparableSpace E], BanachFeichtingerConjectureFor 𝕜 E := Iff.rfl

@[simp, grind =]
lemma banachFeichtingerConjectureUniv_iff.{u} {𝕜 : Type*} [NontriviallyNormedField 𝕜] :
    BanachFeichtingerConjectureUniv.{u} 𝕜 ↔
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
        [SeparableSpace E], BanachFeichtingerConjectureFor 𝕜 E := Iff.rfl

lemma banachFeichtingerConjecture_def (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    BanachFeichtingerConjecture 𝕜 ↔ BanachFeichtingerConjectureUniv.{0} 𝕜 := Iff.rfl

@[simp, grind =]
lemma banachFeichtingerConjecture_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜] :
    BanachFeichtingerConjecture 𝕜 ↔ BanachFeichtingerConjectureUniv.{0} 𝕜 := Iff.rfl

/-- Invariance of `BanachFeichtingerConjectureFor` under a continuous linear equivalence
`T : E ≃L[𝕜] F`. -/
theorem banachFeichtingerConjectureFor_congr {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E ≃L[𝕜] F) :
    BanachFeichtingerConjectureFor 𝕜 E ↔ BanachFeichtingerConjectureFor 𝕜 F := by
  constructor
  · intro hE a bDual hf hb
    have hpart := hE (fun n ↦ T.symm (a n))
      (fun n ↦ (bDual n).comp T.toContinuousLinearMap) (hf.map_equiv T.symm) (hb.map_equiv T.symm)
    simpa [ContinuousLinearMap.comp_assoc] using hpart.map_equiv T
  · intro hF a bDual hf hb
    have hpart := hF (fun n ↦ T (a n))
      (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) (hf.map_equiv T) (hb.map_equiv T)
    simpa [ContinuousLinearMap.comp_assoc] using hpart.map_equiv T.symm

/-- Unconditional base case: `BanachFeichtingerConjectureFor 𝕜 E` holds vacuously whenever `E` is
a subsingleton space. -/
theorem banachFeichtingerConjectureFor_of_subsingleton (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Subsingleton E] :
    BanachFeichtingerConjectureFor 𝕜 E := fun a bDual _ hb ↦
  absurd hb (not_isBoundedBelowPair_of_subsingleton a bDual)

end BanachFeichtingerConjecture

/-! ### 5. Localization-to-partition theorem -/

section LocalizedBanachFeichtinger

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Explicit quantitative localized Feichtinger partition**: if `(a, bDual)` satisfies
`C ≤ ‖bDual n (a n)‖` (`0 < C`), `IsLocalizedPairWith 𝕜 s A a bDual`, and `M > 0` is a modulus
with `A * (Real.grochenigKernelConst s / (M : ℝ) ^ s) ≤ C / 2`, then each residue class
`{n : ℕ | n % M = j.1}` (`j : Fin M`) satisfies `IsDiagDominantPairOn` with margin `C / 2 > 0`.
-/
theorem isDiagDominantPairOn_mod_of_isLocalizedPairWith {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    {s A C : ℝ} (hC : 0 < C) (hC_le : ∀ n : ℕ, C ≤ ‖bDual n (a n)‖)
    (hl : IsLocalizedPairWith 𝕜 s A a bDual) {M : ℕ} (hM_pos : 0 < M)
    (hM_bound : A * (Real.grochenigKernelConst s / (M : ℝ) ^ s) ≤ C / 2) (j : Fin M) :
    IsDiagDominantPairOn 𝕜 a bDual {n : ℕ | n % M = j.val} := by
  have hs : 1 < s := hl.1
  have hA : 0 < A := hl.2.1
  let Qj : Set ℕ := {n : ℕ | n % M = j.val}
  refine ⟨fun n _ ↦ hl.summable_norm_dual_apply_offDiag Qj n, C / 2, half_pos hC, fun n hn ↦ ?_⟩
  have hsep : ∀ x ∈ Qj, ∀ y ∈ Qj, x ≠ y → (M : ℝ) ≤ |(x : ℝ) - y| := by
    intro x hx y hy hxy
    have hx' : (x / M) * M + j.val = x := by
      rw [← hx, mul_comm (x / M) M, Nat.div_add_mod x M]
    have hy' : (y / M) * M + j.val = y := by
      rw [← hy, mul_comm (y / M) M, Nat.div_add_mod y M]
    have hdiv_ne : (x / M : ℤ) ≠ y / M := fun h ↦ by
      apply hxy
      have h' : x / M = y / M := Int.ofNat.inj h
      rw [← hx', ← hy', h']
    have h1 : (1 : ℤ) ≤ |(x / M : ℤ) - y / M| := Int.one_le_abs (sub_ne_zero.mpr hdiv_ne)
    have heq : (x : ℤ) - y = ((x / M : ℤ) - y / M) * M := by
      calc (x : ℤ) - y = (((x / M) * M + j.val : ℕ) : ℤ) - (((y / M) * M + j.val : ℕ) : ℤ) := by
            rw [hx', hy']
        _ = ((x / M : ℤ) - y / M) * M := by push_cast; ring
    have hle_int : (M : ℤ) ≤ |(x : ℤ) - y| := by
      rw [heq, abs_mul, abs_of_pos (Int.natCast_pos.mpr hM_pos)]
      exact le_mul_of_one_le_left (Int.natCast_nonneg M) h1
    exact_mod_cast hle_int
  have hsum_dom : Summable fun m : {m : ℕ // m ∈ Qj ∧ m ≠ n} ↦
      A * (1 / (1 + |(m.val : ℝ) - n|) ^ s) :=
    (Real.summable_one_add_abs_sub_nat_rpow_of_separated hs (by positivity) hsep n).mul_left A
  have htsum_le : (∑' m : {m : ℕ // m ∈ Qj ∧ m ≠ n}, ‖bDual n (a m.val)‖) ≤
      A * (Real.grochenigKernelConst s / (M : ℝ) ^ s) := by
    have hle_point : ∀ m : {m : ℕ // m ∈ Qj ∧ m ≠ n},
        ‖bDual n (a m.val)‖ ≤ A * (1 / (1 + |(m.val : ℝ) - n|) ^ s) := fun m ↦ by
      rw [mul_one_div, abs_sub_comm (m.val : ℝ) n]
      exact hl.2.2 n m.val
    calc (∑' m : {m : ℕ // m ∈ Qj ∧ m ≠ n}, ‖bDual n (a m.val)‖)
        ≤ ∑' m : {m : ℕ // m ∈ Qj ∧ m ≠ n}, A * (1 / (1 + |(m.val : ℝ) - n|) ^ s) :=
          (hl.summable_norm_dual_apply_offDiag Qj n).tsum_le_tsum hle_point hsum_dom
      _ = A * ∑' m : {m : ℕ // m ∈ Qj ∧ m ≠ n}, 1 / (1 + |(m.val : ℝ) - n|) ^ s := tsum_mul_left
      _ ≤ A * (Real.grochenigKernelConst s / (M : ℝ) ^ s) := mul_le_mul_of_nonneg_left
          (Real.tsum_one_add_abs_sub_nat_rpow_le_of_separated hs (by positivity) hsep hn) hA.le
  linarith [hC_le n]

/-- **Localized Banach–Feichtinger partition theorem (pair level)**: every bounded-below,
intrinsically localized pair `(a, bDual)` in `E × StrongDual 𝕜 E` is a finite union of diagonally
dominant subfamilies (`IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual`). -/
theorem IsFiniteUnionOfDiagDominantPairs.of_isBoundedBelow_of_isLocalized {a : ℕ → E}
    {bDual : ℕ → StrongDual 𝕜 E} (hb : IsBoundedBelowPair 𝕜 a bDual)
    (hl : IsLocalizedPair 𝕜 a bDual) : IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual := by
  obtain ⟨C, hC, hC_le⟩ := hb
  obtain ⟨s, A, hs, hA, hl_le⟩ := hl
  have hlWith : IsLocalizedPairWith 𝕜 s A a bDual := ⟨hs, hA, hl_le⟩
  let Cs : ℝ := Real.grochenigKernelConst s
  have hCs : 0 < Cs := Real.grochenigKernelConst_pos hs
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (1 : ℝ) (2 * A * Cs / C))
  have hM_one_lt : (1 : ℝ) < (M : ℝ) := (le_max_left _ _).trans_lt hM_gt
  have hM_pos : 0 < M := by exact_mod_cast zero_lt_one.trans hM_one_lt
  have hM_bound : 2 * A * Cs / C < (M : ℝ) := (le_max_right _ _).trans_lt hM_gt
  have hM_le_rpow : (M : ℝ) ≤ (M : ℝ) ^ s :=
    Real.self_le_rpow_of_one_le hM_one_lt.le hs.le
  have hM_rpow_pos : 0 < (M : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have htail_bound : A * (Cs / (M : ℝ) ^ s) ≤ C / 2 := by
    have h1 : A * Cs ≤ (C / 2) * (M : ℝ) := by
      have h2 := (div_lt_iff₀ hC).mp hM_bound
      linarith
    have h2 : A * Cs ≤ (C / 2) * (M : ℝ) ^ s :=
      h1.trans (mul_le_mul_of_nonneg_left hM_le_rpow (by positivity))
    calc A * (Cs / (M : ℝ) ^ s) = (A * Cs) / (M : ℝ) ^ s := by ring
      _ ≤ ((C / 2) * (M : ℝ) ^ s) / (M : ℝ) ^ s := div_le_div_of_nonneg_right h2 hM_rpow_pos.le
      _ = C / 2 := mul_div_cancel_right₀ (C / 2) hM_rpow_pos.ne'
  let Q : Fin M → Set ℕ := fun j ↦ {n : ℕ | n % M = j.val}
  refine ⟨M, Q, hM_pos, fun j₁ j₂ hne ↦ ?_, ?_, fun j ↦ ⟨j.val, Nat.mod_eq_of_lt j.isLt⟩, fun j ↦
      ?_⟩
  · exact Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne (Fin.ext (hn₁.symm.trans hn₂))
  · ext n
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⟨n % M, Nat.mod_lt n hM_pos⟩, rfl⟩
  · exact isDiagDominantPairOn_mod_of_isLocalizedPairWith hC hC_le hlWith hM_pos htail_bound j

/-- **Localized approximate Riesz sequence theorem**: every intrinsically localized bounded-below
approximate Schauder frame of `E` is an approximate Riesz sequence (`IsApproxRieszSequence`). -/
theorem IsApproxRieszSequence.of_isBoundedBelow_of_isLocalized {a : ℕ → E}
    {bDual : ℕ → StrongDual 𝕜 E} (hf : IsApproxSchauderFrame 𝕜 a bDual)
    (hb : IsBoundedBelowPair 𝕜 a bDual) (hl : IsLocalizedPair 𝕜 a bDual) :
    IsApproxRieszSequence 𝕜 a bDual :=
  ⟨hf, IsFiniteUnionOfDiagDominantPairs.of_isBoundedBelow_of_isLocalized hb hl⟩

end LocalizedBanachFeichtinger

end NormedSpace

/-! ### 6. Hilbert-space Schur bridge to finite unions of Riesz sequences -/

namespace InnerProductSpace

section HilbertBridge

open NormedSpace

/-- Every approximate Schauder frame `(a, ⟪a ·, -⟫)` on a Hilbert space `H` satisfies the automatic
uniform norm bound `‖a n‖ ^ 2 ≤ 2 * schauderFrameConst 𝕜 a (fun m ↦ innerSL 𝕜 (a m))`. -/
theorem IsApproxSchauderFrame.norm_sq_le_two_mul_const {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {a : ℕ → H}
    (hf : IsApproxSchauderFrame 𝕜 a (fun m ↦ innerSL 𝕜 (a m))) (n : ℕ) :
    ‖a n‖ ^ 2 ≤ 2 * schauderFrameConst 𝕜 a (fun m ↦ innerSL 𝕜 (a m)) := by
  by_cases ha : a n = 0
  · rw [ha, norm_zero, sq, zero_mul]
    exact mul_nonneg zero_le_two (schauderFrameConst_nonneg _ _)
  · have hpos : 0 < ‖a n‖ := norm_pos_iff.mpr ha
    have hle := norm_dual_apply_mul_norm_le_two_mul_schauderFrameConst hf.bddAbove_opNorm_partialSum
      n (a n)
    simp only [innerSL_apply_apply, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at hle
    exact le_of_mul_le_mul_right hle hpos

/-- **Schur–Gershgorin Riesz sequence criterion**: a norm-bounded subfamily `(a_n)_{n ∈ Q}` in an
inner product space `H` whose symmetric Gram matrix is diagonally dominant on `Q`
(`IsDiagDominantPairOn 𝕜 a (fun n ↦ innerSL 𝕜 (a n)) Q`) is a Riesz sequence in `H`. -/
theorem isRieszSequence_of_isDiagDominantPairOn {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {a : ℕ → H} {Q : Set ℕ} {B : ℝ}
    (hB : ∀ n ∈ Q, ‖a n‖ ≤ B)
    (hd : IsDiagDominantPairOn 𝕜 a (fun n ↦ innerSL 𝕜 (a n)) Q) :
    ∃ A' B' : ℝ, IsRieszSequence 𝕜 (fun n : Q ↦ a n) A' B' := by
  classical
  obtain ⟨hsum_hd, c, hc, hcle⟩ := hd
  set B₀ : ℝ := max B 0
  have hB₀ : ∀ n : Q, ‖a n.val‖ ≤ B₀ := fun n ↦ (hB n.val n.property).trans (le_max_left B 0)
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  refine ⟨c, max (2 * B₀ ^ 2) c,
    isRieszSequence_iff_finset.mpr ⟨hc, le_max_right _ _, fun s d ↦ ?_⟩⟩
  let r : Q → ℝ := fun n ↦
    ∑' m : {m : ℕ // m ∈ Q ∧ m ≠ n.val}, ‖⟪a n.val, a m.val⟫_𝕜‖
  have hr_nn : ∀ n : Q, 0 ≤ r n := fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _
  have hdiag_low : ∀ n : Q, c ≤ ‖a n.val‖ ^ 2 - r n := fun n ↦ by
    have h := hcle n.val n.property
    simpa only [innerSL_apply_apply, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] using h
  have hdiag_high : ∀ n : Q, ‖a n.val‖ ^ 2 + r n ≤ max (2 * B₀ ^ 2) c := fun n ↦ by
    have hlow := hdiag_low n
    have hsq : ‖a n.val‖ ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB₀ n) 2
    exact (by linarith : ‖a n.val‖ ^ 2 + r n ≤ 2 * B₀ ^ 2).trans (le_max_left _ _)
  let S : ℝ := ∑ n ∈ s, ‖d n‖ ^ 2
  let R : ℝ := ∑ n ∈ s, ∑ m ∈ s.erase n, RCLike.re (starRingEnd 𝕜
      (d n) * d m * ⟪a n.val, a m.val⟫_𝕜)
  have hexp : ‖∑ n ∈ s, d n • a n.val‖ ^ 2 = (∑ n ∈ s, ‖d n‖ ^ 2 * ‖a n.val‖ ^ 2) + R := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, ← mul_assoc]
    rw [map_sum]
    have hsplit : ∀ n ∈ s, RCLike.re (∑ m ∈ s, starRingEnd 𝕜 (d n) * d m * ⟪a n.val, a m.val⟫_𝕜) =
        ‖d n‖ ^ 2 * ‖a n.val‖ ^ 2 +
          ∑ m ∈ s.erase n, RCLike.re (starRingEnd 𝕜 (d n) * d m * ⟪a n.val, a m.val⟫_𝕜) :=
      fun n hn ↦ by
        rw [map_sum, ← Finset.add_sum_erase s _ hn]
        congr 1
        rw [RCLike.conj_mul, inner_self_eq_norm_sq_to_K]
        have hre : ((‖d n‖ : 𝕜) ^ 2) * ((‖a n.val‖ : 𝕜) ^ 2) =
            ((‖d n‖ ^ 2 * ‖a n.val‖ ^ 2 : ℝ) : 𝕜) := by
          push_cast
          ring
        change RCLike.re (((‖d n‖ : 𝕜) ^ 2) * ((‖a n.val‖ : 𝕜) ^ 2)) = ‖d n‖ ^ 2 * ‖a n.val‖ ^ 2
        rw [hre, RCLike.ofReal_re]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have habs : |R| ≤ ∑ n ∈ s, ‖d n‖ ^ 2 * r n := by
    have herase : ∀ x ∈ s, ∀ g : Q → ℝ,
        ∑ y ∈ s.erase x, g y = ∑ y ∈ s, if y = x then 0 else g y := fun x hx g ↦ by
      rw [← Finset.add_sum_erase s (fun y ↦ if y = x then 0 else g y) hx]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun y hy ↦ by simp [Finset.ne_of_mem_erase hy]
    have hswap : (∑ n ∈ s, ∑ m ∈ s.erase n, ‖d m‖ ^ 2 * ‖⟪a m.val, a n.val⟫_𝕜‖) =
        ∑ m ∈ s, ‖d m‖ ^ 2 * ∑ n ∈ s.erase m, ‖⟪a m.val, a n.val⟫_𝕜‖ := by
      calc _ = ∑ n ∈ s, ∑ m ∈ s, if m = n then 0 else ‖d m‖ ^ 2 * ‖⟪a m.val, a n.val⟫_𝕜‖ :=
            Finset.sum_congr rfl fun n hn ↦ herase n hn _
        _ = ∑ m ∈ s, ∑ n ∈ s, if n = m then 0 else ‖d m‖ ^ 2 * ‖⟪a m.val, a n.val⟫_𝕜‖ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [eq_comm]
        _ = ∑ m ∈ s, ‖d m‖ ^ 2 * ∑ n ∈ s.erase m, ‖⟪a m.val, a n.val⟫_𝕜‖ :=
            Finset.sum_congr rfl fun m hm ↦ by rw [← herase m hm, Finset.mul_sum]
    have hrow : ∀ n ∈ s, (∑ m ∈ s.erase n, ‖⟪a n.val, a m.val⟫_𝕜‖) ≤ r n := fun n _ ↦ by
      let emb : {m : Q // m ∈ s.erase n} ↪ {m : ℕ // m ∈ Q ∧ m ≠ n.val} :=
        ⟨fun x ↦ ⟨x.val.val, x.val.property, fun h ↦
          Finset.ne_of_mem_erase x.property (Subtype.ext h)⟩,
          fun x y h ↦ by injection h with h'; exact Subtype.ext (Subtype.ext h')⟩
      have hsub : ∑ m ∈ s.erase n, ‖⟪a n.val, a m.val⟫_𝕜‖ =
          ∑ m ∈ (s.erase n).attach.map emb, ‖⟪a n.val, a m.val⟫_𝕜‖ := by
        rw [Finset.sum_map, ← Finset.sum_attach (s.erase n)]
        rfl
      rw [hsub]
      exact ((hsum_hd n.val n.property).sum_le_tsum _ fun _ _ ↦ norm_nonneg _).trans (le_refl _)
    calc |R| ≤ ∑ n ∈ s, ∑ m ∈ s.erase n, ‖d n‖ * ‖d m‖ * ‖⟪a n.val, a m.val⟫_𝕜‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦
              (RCLike.abs_re_le_norm _).trans_eq (by simp [norm_mul])))
      _ ≤ ∑ n ∈ s, ∑ m ∈ s.erase n, ((1 / 2) * (‖d n‖ ^ 2 * ‖⟪a n.val, a m.val⟫_𝕜‖) +
          (1 / 2) * (‖d m‖ ^ 2 * ‖⟪a m.val, a n.val⟫_𝕜‖)) := Finset.sum_le_sum fun n _ ↦
            Finset.sum_le_sum fun m _ ↦ by
              nlinarith [two_mul_le_add_sq ‖d n‖ ‖d m‖,
                norm_inner_symm (𝕜 := 𝕜) (a n.val) (a m.val), norm_nonneg ⟪a n.val, a m.val⟫_𝕜]
      _ = ∑ n ∈ s, ‖d n‖ ^ 2 * ∑ m ∈ s.erase n, ‖⟪a n.val, a m.val⟫_𝕜‖ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hswap]
          ring
      _ ≤ ∑ n ∈ s, ‖d n‖ ^ 2 * r n := Finset.sum_le_sum fun n hn ↦
          mul_le_mul_of_nonneg_left (hrow n hn) (sq_nonneg _)
  obtain ⟨hR1, hR2⟩ := abs_le.mp habs
  refine ⟨?_, ?_⟩
  · calc c * S = ∑ n ∈ s, ‖d n‖ ^ 2 * c := by rw [Finset.mul_sum]; congr 1; ext n; rw [mul_comm]
      _ ≤ ∑ n ∈ s, ‖d n‖ ^ 2 * (‖a n.val‖ ^ 2 - r n) := Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_left (hdiag_low n) (sq_nonneg _)
      _ = (∑ n ∈ s, ‖d n‖ ^ 2 * ‖a n.val‖ ^ 2) - ∑ n ∈ s, ‖d n‖ ^ 2 * r n := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
      _ ≤ ‖∑ n ∈ s, d n • a n.val‖ ^ 2 := by linarith
  · calc ‖∑ n ∈ s, d n • a n.val‖ ^ 2
        ≤ (∑ n ∈ s, ‖d n‖ ^ 2 * ‖a n.val‖ ^ 2) + ∑ n ∈ s, ‖d n‖ ^ 2 * r n := by linarith
      _ = ∑ n ∈ s, ‖d n‖ ^ 2 * (‖a n.val‖ ^ 2 + r n) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ ∑ n ∈ s, ‖d n‖ ^ 2 * max (2 * B₀ ^ 2) c := Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_left (hdiag_high n) (sq_nonneg _)
      _ = max (2 * B₀ ^ 2) c * S := by rw [← Finset.sum_mul, mul_comm]

/-- In a Hilbert space `H`, every symmetric approximate Riesz sequence `(a, ⟪a ·, -⟫)`
(`IsApproxRieszSequence`) decomposes into finitely many Riesz sequences
(`PaperLib.InnerProductSpace.IsFiniteUnionOfRieszSequences`). -/
theorem IsApproxRieszSequence.isFiniteUnionOfRieszSequences {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {a : ℕ → H}
    (hr : IsApproxRieszSequence 𝕜 a (fun n ↦ innerSL 𝕜 (a n))) :
    PaperLib.InnerProductSpace.IsFiniteUnionOfRieszSequences 𝕜 a := by
  obtain ⟨hasf, N, Q, hN, hdisj, huniv, _, hparts⟩ := hr
  let B : ℝ := √(2 * schauderFrameConst 𝕜 a (fun m ↦ innerSL 𝕜 (a m)))
  have hB : ∀ n : ℕ, ‖a n‖ ≤ B := fun n ↦
    Real.le_sqrt_of_sq_le (IsApproxSchauderFrame.norm_sq_le_two_mul_const hasf n)
  exact PaperLib.InnerProductSpace.isFiniteUnionOfRieszSequences_iff.mpr
    ⟨N, Q, hN, hdisj, huniv, fun j ↦
      isRieszSequence_of_isDiagDominantPairOn (fun n _ ↦ hB n) (hparts j)⟩

end HilbertBridge

end InnerProductSpace

/-! ### 7. Non-vacuity and sharpness witnesses on `lp (fun _ : ℕ ↦ 𝕜) 2` -/

namespace NormedSpace

section Witnesses

private lemma lpTwoDupDual_apply (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) :
    lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2) (lp.single (2 : ℝ≥0∞) (m / 2) (1 : 𝕜)) =
      if n / 2 = m / 2 then (1 : 𝕜) else 0 := by
  rw [lp.evalCLM_apply, lp.single_apply, Pi.single_apply]

private def evenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k + 1)
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv s := by
    cases s with
    | inl k =>
      have hm : (2 * k) % 2 = 0 := by omega
      have hd : (2 * k) / 2 = k := by omega
      simp [hm, hd]
    | inr k =>
      have hm : (2 * k + 1) % 2 ≠ 0 := by omega
      have hd : (2 * k + 1) / 2 = k := by omega
      simp [hd]
  right_inv n := by
    by_cases hm : n % 2 = 0
    · simp only [hm, ↓reduceIte, Sum.elim_inl]
      omega
    · simp only [hm, ↓reduceIte, Sum.elim_inr]
      omega

/-- Positive witness: the duplicated coordinate pair `(lp.single 2 (n / 2) 1, evalCLM (n / 2))` on
`lp (fun _ : ℕ ↦ 𝕜) 2` is an unconditional approximate Schauder frame with frame operator
`2 • id`. -/
theorem isUnconditionalApproxSchauderFrame_lp_two_dup (𝕜 : Type*) [RCLike 𝕜] :
    IsUnconditionalApproxSchauderFrame 𝕜
      (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) := by
  let S : lp (fun _ : ℕ ↦ 𝕜) 2 ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : 𝕜) two_ne_zero)
  refine ⟨S, fun x ↦ ?_⟩
  have hS : S x = x + x := by
    change ((2 : 𝕜) • x) = x + x
    rw [two_smul]
  rw [hS, ← evenOddEquiv.hasSum_iff]
  have hsingle : HasSum (fun k : ℕ ↦ lp.single (2 : ℝ≥0∞) k (x k)) x :=
    lp.hasSum_single (p := 2) (by norm_num) x
  have hcomp : ((fun n ↦ (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2) x) •
        lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜)) ∘ evenOddEquiv) =
      Sum.elim (fun k : ℕ ↦ lp.single (2 : ℝ≥0∞) k (x k))
        (fun k : ℕ ↦ lp.single (2 : ℝ≥0∞) k (x k)) := by
    ext s
    cases s with
    | inl k =>
      have hd : (2 * k) / 2 = k := by omega
      simp [evenOddEquiv, hd, lp.evalCLM_apply, ← lp.single_smul]
    | inr k =>
      have hd : (2 * k + 1) / 2 = k := by omega
      simp [evenOddEquiv, hd, lp.evalCLM_apply, ← lp.single_smul]
  rw [hcomp]
  exact HasSum.sum hsingle hsingle

/-- Positive witness: the duplicated coordinate pair on `lp (fun _ : ℕ ↦ 𝕜) 2` is an approximate
Schauder frame. -/
theorem isApproxSchauderFrame_lp_two_dup (𝕜 : Type*) [RCLike 𝕜] :
    IsApproxSchauderFrame 𝕜
      (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) :=
  (isUnconditionalApproxSchauderFrame_lp_two_dup 𝕜).isApproxSchauderFrame

/-- Positive witness: the duplicated coordinate pair on `lp (fun _ : ℕ ↦ 𝕜) 2` is bounded below
with diagonal entries equal to `1`. -/
theorem isBoundedBelowPair_lp_two_dup (𝕜 : Type*) [RCLike 𝕜] :
    IsBoundedBelowPair 𝕜
      (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) :=
  ⟨1, zero_lt_one, fun n ↦ by simp [lp.evalCLM_apply]⟩

/-- Positive witness: the duplicated coordinate pair on `lp (fun _ : ℕ ↦ 𝕜) 2` is intrinsically
`(2, 4)`-localized. -/
theorem isLocalizedPairWith_lp_two_dup (𝕜 : Type*) [RCLike 𝕜] :
    IsLocalizedPairWith 𝕜 2 4
      (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) := by
  refine ⟨one_lt_two, by norm_num, fun n m ↦ ?_⟩
  rw [lpTwoDupDual_apply]
  by_cases hdiv : n / 2 = m / 2
  · simp only [hdiv, ↓reduceIte, norm_one]
    have hdiff : |(n : ℝ) - m| ≤ 1 := by
      have h1 : |(n : ℤ) - m| ≤ 1 := by
        rw [abs_le]
        constructor <;> omega
      exact_mod_cast h1
    have hpow : (1 + |(n : ℝ) - m|) ^ (2 : ℝ) ≤ 4 := by
      rw [Real.rpow_two]
      nlinarith [abs_nonneg ((n : ℝ) - m)]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) 2)).mpr (by linarith)
  · simp only [hdiv, ↓reduceIte, norm_zero]
    positivity

/-- Positive witness: the duplicated coordinate pair on `lp (fun _ : ℕ ↦ 𝕜) 2` is intrinsically
localized. -/
theorem isLocalizedPair_lp_two_dup (𝕜 : Type*) [RCLike 𝕜] :
    IsLocalizedPair 𝕜
      (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) :=
  ⟨2, 4, isLocalizedPairWith_lp_two_dup 𝕜⟩

/-- Separating witness: the duplicated coordinate pair on `lp (fun _ : ℕ ↦ 𝕜) 2` is not
globally diagonally dominant on `Set.univ` because index `0` and index `1` pair to `1`. -/
theorem not_isDiagDominantPairOn_univ_lp_two_dup (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsDiagDominantPairOn 𝕜
      (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) Set.univ := by
  rintro ⟨hsum, c, hc, hcle⟩
  have hle0 := hcle 0 (Set.mem_univ 0)
  have hdiag : ‖lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (0 / 2)
      (lp.single (2 : ℝ≥0∞) (0 / 2) (1 : 𝕜))‖ = 1 := by
    simp [lp.evalCLM_apply]
  let m₁ : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ 0} := ⟨1, Set.mem_univ 1, one_ne_zero⟩
  have h1_le : ‖lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (0 / 2)
        (lp.single (2 : ℝ≥0∞) (1 / 2) (1 : 𝕜))‖ ≤
      ∑' m : {m : ℕ // m ∈ (Set.univ : Set ℕ) ∧ m ≠ 0},
        ‖lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (0 / 2)
          (lp.single (2 : ℝ≥0∞) (m.val / 2) (1 : 𝕜))‖ :=
    (hsum 0 (Set.mem_univ 0)).le_tsum m₁ fun _ _ ↦ norm_nonneg _
  have hm₁ : ‖lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (0 / 2)
      (lp.single (2 : ℝ≥0∞) (1 / 2) (1 : 𝕜))‖ = 1 := by
    simp [lp.evalCLM_apply]
  linarith

/-- Positive witness: the duplicated coordinate pair on `lp (fun _ : ℕ ↦ 𝕜) 2` is a finite union
of diagonally dominant pairs (`IsFiniteUnionOfDiagDominantPairs`). -/
theorem isFiniteUnionOfDiagDominantPairs_lp_two_dup (𝕜 : Type*) [RCLike 𝕜] :
    IsFiniteUnionOfDiagDominantPairs 𝕜
      (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) :=
  IsFiniteUnionOfDiagDominantPairs.of_isBoundedBelow_of_isLocalized
    (isBoundedBelowPair_lp_two_dup 𝕜) (isLocalizedPair_lp_two_dup 𝕜)

/-- Positive witness: the duplicated coordinate pair on `lp (fun _ : ℕ ↦ 𝕜) 2` is an approximate
Riesz sequence (`IsApproxRieszSequence`). -/
theorem isApproxRieszSequence_lp_two_dup (𝕜 : Type*) [RCLike 𝕜] :
    IsApproxRieszSequence 𝕜
      (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) :=
  ⟨isApproxSchauderFrame_lp_two_dup 𝕜, isFiniteUnionOfDiagDominantPairs_lp_two_dup 𝕜⟩

/-- Negative witness: the zero pair is never bounded below. -/
theorem not_isBoundedBelowPair_zero (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ¬ IsBoundedBelowPair 𝕜 (0 : ℕ → E) (0 : ℕ → StrongDual 𝕜 E) := by
  rintro ⟨C, hC, hle⟩
  have h0 := hle 0
  simp at h0
  linarith

/-- Negative witness: the zero pair is never an approximate Schauder frame on a nontrivial normed
space. -/
theorem not_isApproxSchauderFrame_zero (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] :
    ¬ IsApproxSchauderFrame 𝕜 (0 : ℕ → E) (0 : ℕ → StrongDual 𝕜 E) := by
  rintro ⟨S, hS⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have ht := hS (S.symm x)
  simp only [schauderFramePartialSum_apply, Pi.zero_apply, zero_apply,
    zero_smul, Finset.sum_const_zero, ContinuousLinearEquiv.apply_symm_apply] at ht
  exact hx (tendsto_nhds_unique ht tendsto_const_nhds)

end Witnesses

end NormedSpace
