module

public import PaperLib.Analysis.Noncompactness.Basic
public import PaperLib.Analysis.Noncompactness.Operator
public import PaperLib.Analysis.Noncompactness.Separability
public import PaperLib.Analysis.Noncompactness.Weak
public import PaperLib.Analysis.SequenceSpace.BKSpace

import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Classical Matrix-Class Characterizations and Matrix-Operator Noncompactness

Classical $\beta$-duals $c_0^\beta = c^\beta = \ell_\infty^\beta = \ell_1$, classical
infinite-matrix class characterizations (bounded-target classes into $\ell_\infty$, Kojima–Schur
theorems, Schur's theorems via `TauCeti`'s Schur property of $\ell^1$ and the $\ell^1$ Scheffé
lemma, Stieglitz–Tietz theorems into $\ell_1$), and Hausdorff measure of noncompactness and
compactness criteria for matrix operators from Banach BK-spaces into $C_0(\mathbb{N}, \mathbb{K})$,
`ConvergentSeq 𝕜`, $\ell_\infty$, and triangular matrix domains `MatrixDomain T hT ι`.

## Main declarations

* `HasBoundedRowL1`, `hasBoundedRowL1_iff_finset`, `mem_betaDual_c0_iff`,
  `mem_betaDual_convergentSeq_iff`, `mem_betaDual_lInfty_iff`, `betaDualNorm_c0_eq_tsum`,
  `betaDualNorm_convergentSeq_eq_tsum`, `betaDualNorm_lp_infty_eq_tsum`.
* `memMatrixClass_c0_lInfty_iff`, `memMatrixClass_c_lInfty_iff`,
  `memMatrixClass_lInfty_lInfty_iff`, `memMatrixClass_c0_c_iff`, `memMatrixClass_c0_c0_iff`,
  `memMatrixClass_c_c_iff`, `memMatrixClass_c_c0_iff`, `tendsto_tsum_norm_sub_zero_iff`,
  `memMatrixClass_lInfty_c0_iff`, `memMatrixClass_lInfty_c_iff`,
  `memMatrixClass_lInfty_c_iff_uniform_tail`, `memMatrixClass_c0_l1_iff`,
  `memMatrixClass_c_l1_iff`, `memMatrixClass_lInfty_l1_iff`, `memMatrixClass_c0_l1_iff_tsum`.
* `opTailBetaDualNorm`, `norm_id_sub_c0PrefixProjCLM_comp_matrixTransformCLM`,
  `tendsto_opTailBetaDualNorm_hausdorffNoncompactness`,
  `hausdorffNoncompactness_matrixTransformCLM_c0`,
  `isCompactOperator_matrixTransformCLM_c0_iff`, `opTailConvRemainderNorm`,
  `norm_id_sub_cSchauderBasis_proj_comp_matrixTransformCLM`,
  `hausdorffNoncompactness_matrixTransformCLM_convergentSeq_bounds`,
  `isCompactOperator_matrixTransformCLM_convergentSeq_iff`,
  `opTailConvRemainderNorm_eq_betaDualNorm_sub_colLim_of_isAKSpace`,
  `hausdorffNoncompactness_matrixTransformCLM_lp_infty_le`,
  `hausdorffNoncompactness_matrixTransformCLM_lp_infty_le_limsup`,
  `isCompactOperator_matrixTransformCLM_lp_infty_of_tendsto_zero`,
  `hausdorffNoncompactness_matrixTransformCLM_matrixDomain`,
  `isCompactOperator_matrixTransformCLM_matrixDomain_iff`, `constUnitRowMatrix`.
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty ComplexConjugate

namespace SequenceSpace

/-! ### Section 1: Row $\ell^1$ boundedness and classical $\beta$-duals -/

section ClassicalBetaDuals

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Uniform row $\ell^1$-boundedness of an infinite matrix `A`: every row is absolutely summable
and the row $\ell^1$-norms `∑' k, ‖A n k‖` are uniformly bounded. -/
def HasBoundedRowL1 (A : ℕ → ℕ → 𝕜) : Prop :=
  (∀ n, Summable fun k ↦ ‖A n k‖) ∧ ∃ M : ℝ, ∀ n, ∑' k, ‖A n k‖ ≤ M

/-- Definitional unfolding of `HasBoundedRowL1`. -/
theorem hasBoundedRowL1_def (A : ℕ → ℕ → 𝕜) :
    HasBoundedRowL1 A ↔
      (∀ n, Summable fun k ↦ ‖A n k‖) ∧ ∃ M : ℝ, ∀ n, ∑' k, ‖A n k‖ ≤ M := Iff.rfl

/-- An infinite matrix has uniformly bounded row $\ell^1$-norms iff its finite partial
row $\ell^1$-sums are uniformly bounded. -/
theorem hasBoundedRowL1_iff_finset (A : ℕ → ℕ → 𝕜) :
    HasBoundedRowL1 A ↔ ∃ M : ℝ, ∀ n (s : Finset ℕ), ∑ k ∈ s, ‖A n k‖ ≤ M := by
  constructor
  · rintro ⟨hsum, M, hM⟩
    exact ⟨M, fun n s ↦ ((hsum n).sum_le_tsum s fun _ _ ↦ norm_nonneg _).trans (hM n)⟩
  · rintro ⟨M, hM⟩
    have hsum (n : ℕ) : Summable fun k ↦ ‖A n k‖ :=
      summable_of_sum_le (fun _ ↦ norm_nonneg _) (hM n)
    exact ⟨hsum, M, fun n ↦ le_of_tendsto (hsum n).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ hM n (Finset.range N))⟩

private lemma norm_seriesLim_mul_le {a x : ℕ → 𝕜} {C : ℝ} (ha : Summable fun k ↦ ‖a k‖)
    (hx : ∀ k, ‖x k‖ ≤ C) : ‖seriesLim fun k ↦ a k * x k‖ ≤ (∑' k, ‖a k‖) * C := by
  have hnorm : Summable fun k ↦ ‖a k * x k‖ :=
    (ha.mul_right C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _)
  rw [seriesLim_eq_tsum_of_summable hnorm.of_norm]
  calc ‖∑' k, a k * x k‖ ≤ ∑' k, ‖a k * x k‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, ‖a k‖ * C := hnorm.tsum_le_tsum (fun k ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _)) (ha.mul_right C)
    _ = (∑' k, ‖a k‖) * C := tsum_mul_right

private lemma c0_subset_c : ({x : ℕ → 𝕜 | MemC0Seq x}) ⊆ {x | MemConvergentSeq x} :=
  fun _ hx ↦ MemC0Seq.memConvergentSeq hx

private lemma c_subset_lInfty : ({x : ℕ → 𝕜 | MemConvergentSeq x}) ⊆ {x | MemLInftySeq x} :=
  fun _ hx ↦ MemConvergentSeq.memLInftySeq hx

private lemma c0_subset_lInfty : ({x : ℕ → 𝕜 | MemC0Seq x}) ⊆ {x | MemLInftySeq x} :=
  c0_subset_c.trans c_subset_lInfty

private lemma memMatrixClass_mono_left {A : ℕ → ℕ → 𝕜} {X₁ X₂ Y : Set (ℕ → 𝕜)} (hX : X₁ ⊆ X₂)
    (hA : MemMatrixClass A X₂ Y) : MemMatrixClass A X₁ Y := by
  have hA' := memMatrixClass_iff.1 hA
  exact memMatrixClass_iff.2 ⟨fun n ↦ betaDual_antitone hX (hA'.1 n), fun x hx ↦ hA'.2 x (hX hx)⟩

private lemma norm_phase_le_one (z : 𝕜) : ‖conj z / (‖z‖ : 𝕜)‖ ≤ 1 := by
  simpa using div_self_le_one ‖z‖

private lemma mul_phase_eq_norm (z : 𝕜) : z * (conj z / (‖z‖ : 𝕜)) = (‖z‖ : 𝕜) := by
  rw [mul_div_assoc', mul_comm z (conj z), RCLike.conj_mul]
  rcases eq_or_ne (‖z‖ : 𝕜) 0 with hz | hz
  · simp [hz]
  · field_simp

private lemma mem_betaDual_lInfty_of_summable {a : ℕ → 𝕜} (ha : Summable fun k ↦ ‖a k‖) :
    a ∈ betaDual {x | MemLInftySeq x} := by
  refine mem_betaDual_iff.2 fun x hx ↦ ?_
  obtain ⟨M, hM⟩ := (memLInftySeq_def x).1 hx
  exact ((memL1Seq_def _).2 <| (ha.mul_right M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM ⟨k, rfl⟩) (norm_nonneg _)).memCSSeq

private lemma betaDualCLM_c0_single {a : ℕ → 𝕜}
    (ha : a ∈ betaDual (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)))) (k : ℕ) :
    betaDualCLM (isBKSpace_c0 𝕜) ha (ZeroAtInftyContinuousMap.single k 1) = a k := by
  rw [betaDualCLM_apply]
  have hfn :
      (fun j ↦ a j * FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜) (ZeroAtInftyContinuousMap.single k 1) j) =
      fun j ↦ a j * unitSeq k j := by
    ext j; simp [ZeroAtInftyContinuousMap.single_apply, unitSeq_apply]
  rw [hfn]; exact seriesLim_mul_unitSeq a k

/-- The $\beta$-dual of $c_0$ is $\ell_1$: `a ∈ c₀^β ↔ Summable (fun k ↦ ‖a k‖)`. -/
theorem mem_betaDual_c0_iff (a : ℕ → 𝕜) :
    a ∈ betaDual {x | MemC0Seq x} ↔ Summable fun k ↦ ‖a k‖ := by
  constructor
  · intro ha
    rw [← range_coeLinearMap_c0 𝕜] at ha
    simpa only [betaDualCLM_c0_single ha] using
      ZeroAtInftyContinuousMap.summable_norm_apply_single_one (betaDualCLM (isBKSpace_c0 𝕜) ha)
  · exact fun ha ↦ betaDual_antitone c0_subset_lInfty (mem_betaDual_lInfty_of_summable ha)

/-- The $\beta$-dual of $\ell_\infty$ is $\ell_1$: `a ∈ ℓ_∞^β ↔ Summable (fun k ↦ ‖a k‖)`. -/
theorem mem_betaDual_lInfty_iff (a : ℕ → 𝕜) :
    a ∈ betaDual {x | MemLInftySeq x} ↔ Summable fun k ↦ ‖a k‖ :=
  ⟨fun ha ↦ (mem_betaDual_c0_iff a).1 (betaDual_antitone c0_subset_lInfty ha),
    mem_betaDual_lInfty_of_summable⟩

/-- The $\beta$-dual of $c$ is $\ell_1$: `a ∈ c^β ↔ Summable (fun k ↦ ‖a k‖)`. -/
theorem mem_betaDual_convergentSeq_iff (a : ℕ → 𝕜) :
    a ∈ betaDual {x | MemConvergentSeq x} ↔ Summable fun k ↦ ‖a k‖ :=
  ⟨fun ha ↦ (mem_betaDual_c0_iff a).1 (betaDual_antitone c0_subset_c ha),
    fun ha ↦ betaDual_antitone c_subset_lInfty (mem_betaDual_lInfty_of_summable ha)⟩

/-- On $C_0(\mathbb{N}, \mathbb{K})$, the $\beta$-dual norm of $a \in \ell_1$ equals
$\sum_{k=0}^\infty \|a_k\|$. -/
theorem betaDualNorm_c0_eq_tsum {a : ℕ → 𝕜} (ha : Summable fun k ↦ ‖a k‖) :
    betaDualNorm (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)) a = ∑' k, ‖a k‖ := by
  have ha' : a ∈ betaDual (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜))) := by
    rw [range_coeLinearMap_c0 𝕜]; exact (mem_betaDual_c0_iff a).2 ha
  rw [betaDualNorm_eq_norm_betaDualCLM (isBKSpace_c0 𝕜) ha',
    ZeroAtInftyContinuousMap.norm_eq_tsum_norm_apply_single_one]
  exact tsum_congr fun k ↦ congrArg norm (betaDualCLM_c0_single ha' k)

/-- On `ConvergentSeq 𝕜`, the $\beta$-dual norm of $a \in \ell_1$ equals
$\sum_{k=0}^\infty \|a_k\|$. -/
theorem betaDualNorm_convergentSeq_eq_tsum {a : ℕ → 𝕜} (ha : Summable fun k ↦ ‖a k‖) :
    betaDualNorm (cToSeqLM 𝕜) a = ∑' k, ‖a k‖ := by
  have ha' : a ∈ betaDual (Set.range (cToSeqLM 𝕜)) := by
    rw [range_cToSeqLM 𝕜]; exact (mem_betaDual_convergentSeq_iff a).2 ha
  rw [betaDualNorm_eq_norm_betaDualCLM (isBKSpace_convergentSeq 𝕜) ha',
    norm_convergentSeq_strongDual_eq]
  have hsingle (k : ℕ) : betaDualCLM (isBKSpace_convergentSeq 𝕜) ha' (cSingle 𝕜 k 1) = a k := by
    rw [betaDualCLM_apply]
    have hfn : (fun j ↦ a j * cToSeqLM 𝕜 (cSingle 𝕜 k 1) j) = fun j ↦ a j * unitSeq k j := by
      ext j; simp [unitSeq_apply]
    rw [hfn]; exact seriesLim_mul_unitSeq a k
  have hone : betaDualCLM (isBKSpace_convergentSeq 𝕜) ha' (cConstOne 𝕜) = ∑' k, a k := by
    rw [betaDualCLM_apply]
    have hfn : (fun j ↦ a j * cToSeqLM 𝕜 (cConstOne 𝕜) j) = a := by ext j; simp
    rw [hfn]; exact seriesLim_eq_tsum_of_summable ha.of_norm
  simp [hsingle, hone]

/-- On $\ell_\infty$, the $\beta$-dual norm of $a \in \ell_1$ equals
$\sum_{k=0}^\infty \|a_k\|$. -/
theorem betaDualNorm_lp_infty_eq_tsum {a : ℕ → 𝕜} (ha : Summable fun k ↦ ‖a k‖) :
    betaDualNorm (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) a = ∑' k, ‖a k‖ := by
  have ha' : a ∈ betaDual (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))) := by
    rw [range_coeLinearMap_lp_infty 𝕜]; exact (mem_betaDual_lInfty_iff a).2 ha
  have ha0 : a ∈ betaDual (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜))) := by
    rw [range_coeLinearMap_c0 𝕜]; exact (mem_betaDual_c0_iff a).2 ha
  rw [betaDualNorm_eq_norm_betaDualCLM (isBKSpace_lp_infty 𝕜) ha']
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun _ ↦ norm_nonneg _) fun x ↦ ?_
    rw [betaDualCLM_apply]
    exact norm_seriesLim_mul_le ha fun k ↦ by
      rw [FunLike.coeLinearMap_apply]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x k
  · rw [← betaDualNorm_c0_eq_tsum ha, betaDualNorm_eq_norm_betaDualCLM (isBKSpace_c0 𝕜) ha0]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    have heq : betaDualCLM (isBKSpace_c0 𝕜) ha0 f =
        betaDualCLM (isBKSpace_lp_infty 𝕜) ha' (ZeroAtInftyContinuousMap.toLpInfty 𝕜 f) := by
      simp [betaDualCLM_apply]
    rw [heq]
    simpa only [(ZeroAtInftyContinuousMap.toLpInfty 𝕜).norm_map] using
      (betaDualCLM (isBKSpace_lp_infty 𝕜) ha').le_opNorm (ZeroAtInftyContinuousMap.toLpInfty 𝕜 f)

end ClassicalBetaDuals

/-! ### Section 2: Classical matrix-class characterizations -/

section ClassicalMatrixClasses

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma memMatrixClass_lInfty_lInfty_of_hasBoundedRowL1 {A : ℕ → ℕ → 𝕜}
    (hA : HasBoundedRowL1 A) :
    MemMatrixClass A {x | MemLInftySeq x} {x | MemLInftySeq x} := by
  obtain ⟨hsum, M, hM⟩ := hA
  refine memMatrixClass_iff.2 ⟨fun n ↦ (mem_betaDual_lInfty_iff (A n)).2 (hsum n), fun x hx ↦ ?_⟩
  obtain ⟨C, hC⟩ := (memLInftySeq_def x).1 hx
  have hC0 : 0 ≤ C := (norm_nonneg (x 0)).trans (hC ⟨0, rfl⟩)
  refine (memLInftySeq_def _).2 ⟨M * C, Set.forall_mem_range.2 fun n ↦ ?_⟩
  rw [matrixTransform_apply]
  exact (norm_seriesLim_mul_le (hsum n) fun k ↦ hC ⟨k, rfl⟩).trans
    (mul_le_mul_of_nonneg_right (hM n) hC0)

/-- Characterization of the matrix class $(c_0, \ell_\infty)$:
`A ∈ (c₀, ℓ_∞) ↔ HasBoundedRowL1 A`. -/
theorem memMatrixClass_c0_lInfty_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemC0Seq x} {x | MemLInftySeq x} ↔ HasBoundedRowL1 A := by
  constructor
  · intro hA
    have hsum (n : ℕ) : Summable fun k ↦ ‖A n k‖ :=
      (mem_betaDual_c0_iff (A n)).1 ((memMatrixClass_iff.1 hA).1 n)
    have hA' : MemMatrixClass A (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)))
        (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))) := by
      rwa [range_coeLinearMap_c0 𝕜, range_coeLinearMap_lp_infty 𝕜]
    obtain ⟨M, hM⟩ := bddAbove_betaDualNorm_of_memMatrixClass_lp_infty (isBKSpace_c0 𝕜) hA'
    refine ⟨hsum, M, fun n ↦ ?_⟩
    rw [← betaDualNorm_c0_eq_tsum (hsum n)]
    exact hM ⟨n, rfl⟩
  · exact fun hA ↦ memMatrixClass_mono_left c0_subset_lInfty
      (memMatrixClass_lInfty_lInfty_of_hasBoundedRowL1 hA)

/-- Characterization of the matrix class $(\ell_\infty, \ell_\infty)$:
`A ∈ (ℓ_∞, ℓ_∞) ↔ HasBoundedRowL1 A`. -/
theorem memMatrixClass_lInfty_lInfty_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemLInftySeq x} {x | MemLInftySeq x} ↔ HasBoundedRowL1 A :=
  ⟨fun hA ↦ (memMatrixClass_c0_lInfty_iff A).1 (memMatrixClass_mono_left c0_subset_lInfty hA),
    memMatrixClass_lInfty_lInfty_of_hasBoundedRowL1⟩

/-- Characterization of the matrix class $(c, \ell_\infty)$:
`A ∈ (c, ℓ_∞) ↔ HasBoundedRowL1 A`. -/
theorem memMatrixClass_c_lInfty_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemConvergentSeq x} {x | MemLInftySeq x} ↔ HasBoundedRowL1 A :=
  ⟨fun hA ↦ (memMatrixClass_c0_lInfty_iff A).1 (memMatrixClass_mono_left c0_subset_c hA),
    fun hA ↦ memMatrixClass_mono_left c_subset_lInfty
      (memMatrixClass_lInfty_lInfty_of_hasBoundedRowL1 hA)⟩

private lemma c0SchauderBasis_toSeq (k : ℕ) :
    FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜) (c0SchauderBasis 𝕜 k) = unitSeq k := by
  ext j; simp [ZeroAtInftyContinuousMap.single_apply, unitSeq_apply]

/-- **Kojima–Schur theorem for $(c_0, c)$**: `A ∈ (c₀, c)` iff `A` has uniformly bounded row
$\ell^1$-norms and every column converges. -/
theorem memMatrixClass_c0_c_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemC0Seq x} {x | MemConvergentSeq x} ↔
      HasBoundedRowL1 A ∧ ∀ k, MemConvergentSeq fun n ↦ A n k := by
  have h := memMatrixClass_convergentSeq_iff_of_schauderBasis (isBKSpace_c0 𝕜)
    (c0SchauderBasis 𝕜) (A := A)
  rw [range_coeLinearMap_c0 𝕜, memMatrixClass_c0_lInfty_iff] at h
  rw [h]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [c0SchauderBasis_toSeq, matrixTransform_unitSeq]

/-- **Kojima–Schur theorem for $(c_0, c_0)$**: `A ∈ (c₀, c₀)` iff `A` has uniformly bounded row
$\ell^1$-norms and every column tends to `0`. -/
theorem memMatrixClass_c0_c0_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemC0Seq x} {x | MemC0Seq x} ↔
      HasBoundedRowL1 A ∧ ∀ k, MemC0Seq fun n ↦ A n k := by
  have h := memMatrixClass_c0_iff_of_schauderBasis (isBKSpace_c0 𝕜)
    (c0SchauderBasis 𝕜) (A := A)
  rw [range_coeLinearMap_c0 𝕜, memMatrixClass_c0_lInfty_iff] at h
  rw [h]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [c0SchauderBasis_toSeq, matrixTransform_unitSeq]

private lemma cSchauderBasis_matrixTransform_zero {A : ℕ → ℕ → 𝕜}
    (hrow : HasBoundedRowL1 A) :
    matrixTransform A (cToSeqLM 𝕜 (cSchauderBasis 𝕜 0)) = fun n ↦ ∑' k, A n k := by
  ext n
  rw [matrixTransform_apply]
  have hfn : (fun k ↦ A n k * cToSeqLM 𝕜 (cSchauderBasis 𝕜 0) k) = A n := by ext k; simp
  rw [hfn]
  exact seriesLim_eq_tsum_of_summable (hrow.1 n).of_norm

private lemma cSchauderBasis_matrixTransform_succ (A : ℕ → ℕ → 𝕜) (k : ℕ) :
    matrixTransform A (cToSeqLM 𝕜 (cSchauderBasis 𝕜 (k + 1))) = fun n ↦ A n k := by
  have hfn : cToSeqLM 𝕜 (cSchauderBasis 𝕜 (k + 1)) = unitSeq k := by
    ext j; simp [unitSeq_apply]
  rw [hfn, matrixTransform_unitSeq]

/-- **Kojima–Schur theorem for $(c, c)$**: `A ∈ (c, c)` iff `A` has uniformly bounded row
$\ell^1$-norms, every column converges, and the row-sum sequence `n ↦ ∑' k, A n k` converges. -/
theorem memMatrixClass_c_c_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemConvergentSeq x} {x | MemConvergentSeq x} ↔
      HasBoundedRowL1 A ∧ (∀ k, MemConvergentSeq fun n ↦ A n k) ∧
        MemConvergentSeq fun n ↦ ∑' k, A n k := by
  have h := memMatrixClass_convergentSeq_iff_of_schauderBasis (isBKSpace_convergentSeq 𝕜)
    (cSchauderBasis 𝕜) (A := A)
  rw [range_cToSeqLM 𝕜, memMatrixClass_c_lInfty_iff] at h
  rw [h]
  refine and_congr_right fun hrow ↦ ⟨fun hb ↦ ⟨fun k ↦ ?_, ?_⟩, fun ⟨hc, hr⟩ k ↦ ?_⟩
  · rw [← cSchauderBasis_matrixTransform_succ A k]; exact hb (k + 1)
  · rw [← cSchauderBasis_matrixTransform_zero hrow]; exact hb 0
  · cases k with
    | zero => rw [cSchauderBasis_matrixTransform_zero hrow]; exact hr
    | succ k => rw [cSchauderBasis_matrixTransform_succ A k]; exact hc k

/-- **Kojima–Schur theorem for $(c, c_0)$**: `A ∈ (c, c₀)` iff `A` has uniformly bounded row
$\ell^1$-norms, every column tends to `0`, and the row-sum sequence `n ↦ ∑' k, A n k` tends to
`0`. -/
theorem memMatrixClass_c_c0_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemConvergentSeq x} {x | MemC0Seq x} ↔
      HasBoundedRowL1 A ∧ (∀ k, MemC0Seq fun n ↦ A n k) ∧
        MemC0Seq fun n ↦ ∑' k, A n k := by
  have h := memMatrixClass_c0_iff_of_schauderBasis (isBKSpace_convergentSeq 𝕜)
    (cSchauderBasis 𝕜) (A := A)
  rw [range_cToSeqLM 𝕜, memMatrixClass_c_lInfty_iff] at h
  rw [h]
  refine and_congr_right fun hrow ↦ ⟨fun hb ↦ ⟨fun k ↦ ?_, ?_⟩, fun ⟨hc, hr⟩ k ↦ ?_⟩
  · rw [← cSchauderBasis_matrixTransform_succ A k]; exact hb (k + 1)
  · rw [← cSchauderBasis_matrixTransform_zero hrow]; exact hb 0
  · cases k with
    | zero => rw [cSchauderBasis_matrixTransform_zero hrow]; exact hr
    | succ k => rw [cSchauderBasis_matrixTransform_succ A k]; exact hc k

/-- **$\ell^1$ Scheffé lemma**: if $f_n \in \ell^1$ converges coordinatewise to $g \in \ell^1$,
then $f_n \to g$ in $\ell^1$-norm if and only if $\|f_n\|_1 \to \|g\|_1$. -/
theorem tendsto_tsum_norm_sub_zero_iff {f : ℕ → ℕ → 𝕜} {g : ℕ → 𝕜}
    (hf : ∀ n, Summable fun k ↦ ‖f n k‖) (hg : Summable fun k ↦ ‖g k‖)
    (hcoord : ∀ k, Tendsto (fun n ↦ f n k) atTop (𝓝 (g k))) :
    Tendsto (fun n ↦ ∑' k, ‖f n k - g k‖) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ ∑' k, ‖f n k‖) atTop (𝓝 (∑' k, ‖g k‖)) := by
  have hdiff (n : ℕ) : Summable fun k ↦ ‖f n k - g k‖ :=
    ((hf n).add hg).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ norm_sub_le _ _
  constructor
  · intro h0
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h0 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hle : |∑' k, ‖f n k‖ - ∑' k, ‖g k‖| ≤ ∑' k, ‖f n k - g k‖ := by
      have hsub_eq : (∑' k, ‖f n k‖) - ∑' k, ‖g k‖ = ∑' k, (‖f n k‖ - ‖g k‖) :=
        ((hf n).tsum_sub hg).symm
      rw [hsub_eq]
      have habs : Summable fun k ↦ ‖‖f n k‖ - ‖g k‖‖ :=
        (hdiff n).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
          rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _
      exact (norm_tsum_le_tsum_norm habs).trans
        (habs.tsum_le_tsum (fun k ↦ by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _)
          (hdiff n))
    have hlt : ∑' k, ‖f n k - g k‖ < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at h
    exact hle.trans_lt hlt
  · intro hnorm
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨N, hNg⟩ := ((tendsto_sum_nat_add fun k ↦ ‖g k‖).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
    have hpref_sub : Tendsto (fun n ↦ ∑ k ∈ Finset.range N, ‖f n k - g k‖) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _k ∈ Finset.range N, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finsetSum _ fun k _ ↦ by
        simpa only [sub_self, norm_zero] using ((hcoord k).sub (tendsto_const_nhds (x := g k))).norm
    have hpref_norm :
        Tendsto (fun n ↦ ∑ k ∈ Finset.range N, ‖f n k‖) atTop
          (𝓝 (∑ k ∈ Finset.range N, ‖g k‖)) :=
      tendsto_finsetSum _ fun k _ ↦ (hcoord k).norm
    have htail_f : Tendsto (fun n ↦ ∑' k, ‖f n (k + N)‖) atTop (𝓝 (∑' k, ‖g (k + N)‖)) := by
      have hlim := hnorm.sub hpref_norm
      have hg_split : (∑' k, ‖g k‖) - ∑ k ∈ Finset.range N, ‖g k‖ = ∑' k, ‖g (k + N)‖ :=
        sub_eq_of_eq_add' (hg.sum_add_tsum_nat_add N).symm
      rw [hg_split] at hlim
      exact hlim.congr fun n ↦ sub_eq_of_eq_add' ((hf n).sum_add_tsum_nat_add N).symm
    have h1 := hpref_sub.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
    have h2 := htail_f.eventually (gt_mem_nhds (by linarith : ∑' k, ‖g (k + N)‖ < ε / 2))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (h1.and h2)
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
    have hsplit := ((hdiff n).sum_add_tsum_nat_add N).symm
    have htail_le : ∑' k, ‖f n (k + N) - g (k + N)‖ ≤
        (∑' k, ‖f n (k + N)‖) + ∑' k, ‖g (k + N)‖ := by
      have hfN : Summable fun k ↦ ‖f n (k + N)‖ := (hf n).comp_injective (add_left_injective N)
      have hgN : Summable fun k ↦ ‖g (k + N)‖ := hg.comp_injective (add_left_injective N)
      rw [← hfN.tsum_add hgN]
      exact ((hdiff n).comp_injective (add_left_injective N)).tsum_le_tsum
        (fun k ↦ norm_sub_le _ _) (hfN.add hgN)
    obtain ⟨hM1, hM2⟩ := hM n hn
    linarith

private noncomputable def rowToLpOne (a : ℕ → 𝕜) (ha : Summable fun k ↦ ‖a k‖) :
    lp (fun _ : ℕ ↦ 𝕜) 1 :=
  ⟨a, memℓp_gen (by simpa using ha)⟩

private lemma norm_rowToLpOne (a : ℕ → 𝕜) (ha : Summable fun k ↦ ‖a k‖) :
    ‖rowToLpOne a ha‖ = ∑' k, ‖a k‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp [rowToLpOne]

private lemma dualEquiv_apply_rowToLpOne (f : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))
    (A : ℕ → ℕ → 𝕜) (n : ℕ) (ha : Summable fun k ↦ ‖A n k‖) :
    f (rowToLpOne (A n) ha) =
      matrixTransform A ((lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).symm f : ℕ → 𝕜) n := by
  let x := (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).symm f
  have hfx : f (rowToLpOne (A n) ha) = ∑' k, x k * A n k := by
    have h := congrArg (fun g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) ↦ g (rowToLpOne (A n) ha))
      ((lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).apply_symm_apply f)
    rw [← h, lp.dualEquiv_apply]
    rfl
  have hsum : Summable fun k ↦ A n k * x k :=
    (ha.mul_right ‖x‖).of_norm_bounded fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x k)
        (norm_nonneg _)
  rw [hfx, matrixTransform_apply, seriesLim_eq_tsum_of_summable hsum]
  exact tsum_congr fun k ↦ mul_comm _ _

/-- **Schur's theorem for $(\ell_\infty, c_0)$**: `A ∈ (ℓ_∞, c₀)` iff every row is absolutely
summable and `∑' k, ‖A n k‖ → 0`. -/
theorem memMatrixClass_lInfty_c0_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemLInftySeq x} {x | MemC0Seq x} ↔
      (∀ n, Summable fun k ↦ ‖A n k‖) ∧ Tendsto (fun n ↦ ∑' k, ‖A n k‖) atTop (𝓝 0) := by
  constructor
  · intro hA
    have hA' := memMatrixClass_iff.1 hA
    have hsum (n : ℕ) : Summable fun k ↦ ‖A n k‖ := (mem_betaDual_lInfty_iff (A n)).1 (hA'.1 n)
    refine ⟨hsum, ?_⟩
    let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun n ↦ rowToLpOne (A n) (hsum n)
    have hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 _ (u n)) atTop (𝓝 (toWeakSpace 𝕜 _ 0)) := by
      refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦ ?_
      rw [map_zero]
      let x := (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).symm f
      have hx : (x : ℕ → 𝕜) ∈ {y | MemLInftySeq y} :=
          (memLInftySeq_def _).2 (memℓp_infty_iff.1 (lp.memℓp x))
      have hconv : Tendsto (matrixTransform A (x : ℕ → 𝕜)) atTop (𝓝 0) :=
        (memC0Seq_def _).1 (hA'.2 (x : ℕ → 𝕜) hx)
      exact hconv.congr fun n ↦ (dualEquiv_apply_rowToLpOne f A n (hsum n)).symm
    have hnorm := (lp.tendsto_of_tendsto_toWeakSpace_one hweak).norm
    rw [norm_zero] at hnorm
    exact hnorm.congr fun n ↦ norm_rowToLpOne (A n) (hsum n)
  · rintro ⟨hsum, h0⟩
    refine memMatrixClass_iff.2 ⟨fun n ↦ (mem_betaDual_lInfty_iff (A n)).2 (hsum n), fun x hx ↦ ?_⟩
    obtain ⟨C, hC⟩ := (memLInftySeq_def x).1 hx
    rw [Set.mem_ofPred_eq, memC0Seq_def]
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using h0.mul_const C)
    rw [matrixTransform_apply]
    exact norm_seriesLim_mul_le (hsum n) fun k ↦ hC ⟨k, rfl⟩

/-- **Schur's theorem for $(\ell_\infty, c)$** (strong $\ell^1$-convergence form): `A ∈ (ℓ_∞, c)`
iff every row belongs to $\ell^1$ and the rows converge in $\ell^1$-norm to some $l \in \ell^1$. -/
theorem memMatrixClass_lInfty_c_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemLInftySeq x} {x | MemConvergentSeq x} ↔
      (∀ n, Summable fun k ↦ ‖A n k‖) ∧
        ∃ l : ℕ → 𝕜, Summable (fun k ↦ ‖l k‖) ∧
          Tendsto (fun n ↦ ∑' k, ‖A n k - l k‖) atTop (𝓝 0) := by
  constructor
  · intro hA
    have hA' := memMatrixClass_iff.1 hA
    have hsum (n : ℕ) : Summable fun k ↦ ‖A n k‖ := (mem_betaDual_lInfty_iff (A n)).1 (hA'.1 n)
    refine ⟨hsum, ?_⟩
    let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun n ↦ rowToLpOne (A n) (hsum n)
    have hcauchy : CauchySeq u := by
      by_contra hnot
      rw [Metric.cauchySeq_iff] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hstep⟩ := hnot
      choose p hp q hq hdist using hstep
      let w : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun N ↦ u (p N) - u (q N)
      have hweak : Tendsto (fun N ↦ toWeakSpace 𝕜 _ (w N)) atTop (𝓝 (toWeakSpace 𝕜 _ 0)) := by
        refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦ ?_
        rw [map_zero]
        let x := (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).symm f
        have hx : (x : ℕ → 𝕜) ∈ {y | MemLInftySeq y} :=
          (memLInftySeq_def _).2 (memℓp_infty_iff.1 (lp.memℓp x))
        obtain ⟨c, hc⟩ := (memConvergentSeq_def _).1 (hA'.2 (x : ℕ → 𝕜) hx)
        have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 c) :=
          hc.congr fun n ↦ (dualEquiv_apply_rowToLpOne f A n (hsum n)).symm
        have hdiff := (hfu.comp (tendsto_atTop_mono hp tendsto_id)).sub
          (hfu.comp (tendsto_atTop_mono hq tendsto_id))
        rw [sub_self] at hdiff
        exact hdiff.congr fun N ↦ by simp [w, map_sub]
      have hw0 := (lp.tendsto_of_tendsto_toWeakSpace_one hweak).norm
      rw [norm_zero] at hw0
      obtain ⟨N, hN⟩ := (hw0.eventually (gt_mem_nhds hε)).exists
      have hge : ε ≤ ‖w N‖ := by simpa [w, dist_eq_norm] using hdist N
      linarith
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hv_sum : Summable fun k ↦ ‖(v : ℕ → 𝕜) k‖ := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 (lp.memℓp v)
    refine ⟨(v : ℕ → 𝕜), hv_sum, ?_⟩
    have hsub := (tendsto_sub_nhds_zero_iff.2 hv).norm
    rw [norm_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [lp.norm_eq_tsum_rpow (by simp)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, FunLike.coe_sub, Pi.sub_apply]
    rfl
  · rintro ⟨hsum, l, hl, h0⟩
    refine memMatrixClass_iff.2 ⟨fun n ↦ (mem_betaDual_lInfty_iff (A n)).2 (hsum n), fun x hx ↦ ?_⟩
    obtain ⟨C, hC⟩ := (memLInftySeq_def x).1 hx
    have hlx : Summable fun k ↦ l k * x k :=
      (hl.mul_right C).of_norm_bounded fun k ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC ⟨k, rfl⟩) (norm_nonneg _)
    refine (memConvergentSeq_def _).2 ⟨∑' k, l k * x k, tendsto_sub_nhds_zero_iff.1 ?_⟩
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using h0.mul_const C)
    have hAx : Summable fun k ↦ A n k * x k :=
      ((hsum n).mul_right C).of_norm_bounded fun k ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC ⟨k, rfl⟩) (norm_nonneg _)
    have hdiff_sum : Summable fun k ↦ ‖A n k - l k‖ :=
      ((hsum n).add hl).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _
    have hsub_eq : matrixTransform A x n - ∑' k, l k * x k =
        seriesLim fun k ↦ (A n k - l k) * x k := by
      rw [matrixTransform_apply, seriesLim_eq_tsum_of_summable hAx, ← hAx.tsum_sub hlx,
        seriesLim_eq_tsum_of_summable ((hdiff_sum.mul_right C).of_norm_bounded fun k ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC ⟨k, rfl⟩) (norm_nonneg _))]
      exact tsum_congr fun k ↦ by ring
    rw [hsub_eq]
    exact norm_seriesLim_mul_le hdiff_sum fun k ↦ hC ⟨k, rfl⟩

/-- **Schur's theorem for $(\ell_\infty, c)$** (uniform tail summability form): `A ∈ (ℓ_∞, c)` iff
every row is in $\ell^1$, every column converges, and the row $\ell^1$-tails vanish uniformly in
the row index. -/
theorem memMatrixClass_lInfty_c_iff_uniform_tail (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemLInftySeq x} {x | MemConvergentSeq x} ↔
      (∀ n, Summable fun k ↦ ‖A n k‖) ∧ (∀ k, MemConvergentSeq fun n ↦ A n k) ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ n, ∑' k, ‖A n (k + N)‖ < ε := by
  rw [memMatrixClass_lInfty_c_iff]
  constructor
  · rintro ⟨hsum, l, hl, h0⟩
    refine ⟨hsum, fun k ↦ (memConvergentSeq_def _).2 ⟨l k, tendsto_sub_nhds_zero_iff.1 <|
      squeeze_zero_norm (fun n ↦ ?_) h0⟩, fun ε hε ↦ ?_⟩
    · have hdiff : Summable fun j ↦ ‖A n j - l j‖ :=
        ((hsum n).add hl).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _
      exact hdiff.le_tsum k fun _ _ ↦ norm_nonneg _
    · obtain ⟨N₀, hN₀⟩ := ((tendsto_sum_nat_add fun k ↦ ‖l k‖).eventually
        (gt_mem_nhds (half_pos hε))).exists
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (h0.eventually (gt_mem_nhds (half_pos hε)))
      have hfin (n : ℕ) : ∃ N, ∑' k, ‖A n (k + N)‖ < ε :=
        ((tendsto_sum_nat_add fun k ↦ ‖A n k‖).eventually (gt_mem_nhds hε)).exists
      choose Nfin hNfin using hfin
      let N : ℕ := max N₀ ((Finset.range M).sup Nfin)
      have htail_mono (n m₁ m₂ : ℕ) (hm : m₁ ≤ m₂) :
          ∑' k, ‖A n (k + m₂)‖ ≤ ∑' k, ‖A n (k + m₁)‖ := by
        have h1 := (hsum n).sum_add_tsum_nat_add m₂
        have h2 := (hsum n).sum_add_tsum_nat_add m₁
        have hpref : ∑ i ∈ Finset.range m₁, ‖A n i‖ ≤ ∑ i ∈ Finset.range m₂, ‖A n i‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
            fun i _ _ ↦ norm_nonneg (A n i)
        linarith
      refine ⟨N, fun n ↦ ?_⟩
      by_cases hn : n < M
      · exact (htail_mono n (Nfin n) N
          ((Finset.le_sup (f := Nfin) (Finset.mem_range.2 hn)).trans (le_max_right _ _))).trans_lt
          (hNfin n)
      · have hdiff : Summable fun k ↦ ‖A n k - l k‖ :=
          ((hsum n).add hl).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _
        have hdN : Summable fun k ↦ ‖A n (k + N₀) - l (k + N₀)‖ :=
          hdiff.comp_injective (add_left_injective N₀)
        have hlN : Summable fun k ↦ ‖l (k + N₀)‖ := hl.comp_injective (add_left_injective N₀)
        have hsplit : ∑' k, ‖A n (k + N₀)‖ ≤
            (∑' k, ‖A n (k + N₀) - l (k + N₀)‖) + ∑' k, ‖l (k + N₀)‖ := by
          rw [← hdN.tsum_add hlN]
          exact ((hsum n).comp_injective (add_left_injective N₀)).tsum_le_tsum (fun k ↦ by
            have := norm_add_le (A n (k + N₀) - l (k + N₀)) (l (k + N₀))
            rwa [sub_add_cancel] at this) (hdN.add hlN)
        have hd_le : ∑' k, ‖A n (k + N₀) - l (k + N₀)‖ ≤ ∑' k, ‖A n k - l k‖ := by
          have h1 := hdiff.sum_add_tsum_nat_add N₀
          have h2 : 0 ≤ ∑ k ∈ Finset.range N₀, ‖A n k - l k‖ :=
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          linarith
        linarith [htail_mono n N₀ N (le_max_left _ _), hM n (not_lt.1 hn)]
  · rintro ⟨hsum, hcol, htail⟩
    let l : ℕ → 𝕜 := fun k ↦ limUnder atTop (fun n ↦ A n k)
    have hl_lim (k : ℕ) : Tendsto (fun n ↦ A n k) atTop (𝓝 (l k)) :=
      tendsto_nhds_limUnder ((memConvergentSeq_def _).1 (hcol k))
    obtain ⟨N₁, hN₁⟩ := htail 1 zero_lt_one
    have hl : Summable fun k ↦ ‖l k‖ := (summable_nat_add_iff N₁).1 <|
      summable_of_sum_le (c := 1) (fun _ ↦ norm_nonneg _) fun s ↦
        le_of_tendsto (tendsto_finsetSum s fun k _ ↦ (hl_lim (k + N₁)).norm)
          (Eventually.of_forall fun n ↦
            (((hsum n).comp_injective (add_left_injective N₁)).sum_le_tsum s
              fun _ _ ↦ norm_nonneg _).trans (hN₁ n).le)
    refine ⟨hsum, l, hl, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := htail (ε / 3) (by positivity)
    have hl_tail_le : ∑' k, ‖l (k + N)‖ ≤ ε / 3 :=
      le_of_tendsto (hl.comp_injective (add_left_injective N)).hasSum.tendsto_sum_nat
        (Eventually.of_forall fun m ↦
          le_of_tendsto (tendsto_finsetSum _ fun k _ ↦ (hl_lim (k + N)).norm)
            (Eventually.of_forall fun n ↦
              (((hsum n).comp_injective (add_left_injective N)).sum_le_tsum (Finset.range m)
                fun _ _ ↦ norm_nonneg _).trans (hN n).le))
    have hpref : Tendsto (fun n ↦ ∑ k ∈ Finset.range N, ‖A n k - l k‖) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _k ∈ Finset.range N, (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finsetSum _ fun k _ ↦ by
        simpa only [sub_self, norm_zero] using ((hl_lim k).sub (tendsto_const_nhds (x := l k))).norm
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
      (hpref.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
    have hdiff : Summable fun k ↦ ‖A n k - l k‖ :=
      ((hsum n).add hl).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _
    have hsplit := (hdiff.sum_add_tsum_nat_add N).symm
    have haN : Summable fun k ↦ ‖A n (k + N)‖ := (hsum n).comp_injective (add_left_injective N)
    have hlN : Summable fun k ↦ ‖l (k + N)‖ := hl.comp_injective (add_left_injective N)
    have htail_le : ∑' k, ‖A n (k + N) - l (k + N)‖ ≤
        (∑' k, ‖A n (k + N)‖) + ∑' k, ‖l (k + N)‖ := by
      rw [← haN.tsum_add hlN]
      exact (hdiff.comp_injective (add_left_injective N)).tsum_le_tsum
        (fun k ↦ norm_sub_le _ _) (haN.add hlN)
    linarith [hM n hn, hN n]

private lemma sum_norm_sum_mul_nonneg_le {A : ℕ → ℕ → 𝕜} {M : ℝ}
    (hM : ∀ N K : Finset ℕ, ∑ n ∈ N, ‖∑ k ∈ K, A n k‖ ≤ M) (N K : Finset ℕ)
    {B : ℝ} (hB : 0 ≤ B) {f : ℕ → ℝ} (hf : ∀ k ∈ K, 0 ≤ f k ∧ f k ≤ B) :
    ∑ n ∈ N, ‖∑ k ∈ K, A n k * (f k : 𝕜)‖ ≤ B * M := by
  have hM0 : 0 ≤ M := by simpa using hM ∅ ∅
  suffices ∀ s : ℕ, ∀ B : ℝ, 0 ≤ B → ∀ f : ℕ → ℝ,
      (∀ k ∈ K, 0 ≤ f k ∧ f k ≤ B) → (K.filter fun k ↦ f k ≠ 0).card ≤ s →
      ∑ n ∈ N, ‖∑ k ∈ K, A n k * (f k : 𝕜)‖ ≤ B * M from
    this (K.filter fun k ↦ f k ≠ 0).card B hB f hf le_rfl
  intro s
  induction s with
  | zero =>
    intro B hB f _ hcard
    have hempty : K.filter (fun k ↦ f k ≠ 0) = ∅ :=
      Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    have hzero (k : ℕ) (hk : k ∈ K) : f k = 0 := by
      by_contra hne
      have : k ∈ K.filter (fun k ↦ f k ≠ 0) := Finset.mem_filter.2 ⟨hk, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty k this
    have hsum0 : ∑ n ∈ N, ‖∑ k ∈ K, A n k * (f k : 𝕜)‖ = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        rw [Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk]; simp, norm_zero]
    rw [hsum0]
    exact mul_nonneg hB hM0
  | succ s ih =>
    intro B hB f hf hcard
    let S := K.filter fun k ↦ f k ≠ 0
    by_cases hS : S.Nonempty
    · obtain ⟨k₀, hk₀S, hk₀⟩ := Finset.exists_mem_eq_inf' hS f
      let m : ℝ := S.inf' hS f
      have hm_eq : m = f k₀ := hk₀
      have hm_pos : 0 < m :=
        hm_eq.symm ▸ lt_of_le_of_ne (hf k₀ (Finset.mem_filter.1 hk₀S).1).1
          (Ne.symm (Finset.mem_filter.1 hk₀S).2)
      have hm_le_B : m ≤ B := hm_eq.symm ▸ (hf k₀ (Finset.mem_filter.1 hk₀S).1).2
      let f' : ℕ → ℝ := fun k ↦ if k ∈ S then f k - m else 0
      have hf' (k : ℕ) (hk : k ∈ K) : 0 ≤ f' k ∧ f' k ≤ B - m := by
        by_cases hkS : k ∈ S
        · rw [show f' k = f k - m from ite_eq_left hkS]
          exact ⟨sub_nonneg.2 (Finset.inf'_le f hkS), sub_le_sub_right (hf k hk).2 m⟩
        · rw [show f' k = 0 from ite_eq_right hkS]
          exact ⟨le_rfl, sub_nonneg.2 hm_le_B⟩
      have hS'_ssub : (K.filter fun k ↦ f' k ≠ 0) ⊂ S :=
        Finset.ssubset_iff_subset_ne.2 ⟨fun k hk ↦ by
          by_contra hkS; exact (Finset.mem_filter.1 hk).2 (ite_eq_right hkS), fun heq ↦ by
          have hne := (Finset.mem_filter.1 (heq ▸ hk₀S)).2
          have hfk₀ : f' k₀ = 0 := by
            change (if k₀ ∈ S then f k₀ - m else 0) = 0
            rw [ite_eq_left hk₀S, hm_eq, sub_self]
          exact hne hfk₀⟩
      have hrec := ih (B - m) (sub_nonneg.2 hm_le_B) f' hf'
        (Nat.lt_succ_iff.1 ((Finset.card_lt_card hS'_ssub).trans_le hcard))
      have hsplit (n : ℕ) :
          ∑ k ∈ K, A n k * (f k : 𝕜) =
            (m : 𝕜) * (∑ k ∈ S, A n k) + ∑ k ∈ K, A n k * (f' k : 𝕜) := by
        rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not K (fun k ↦ f k ≠ 0)
            (fun k ↦ A n k * (f k : 𝕜)),
          ← Finset.sum_filter_add_sum_filter_not K (fun k ↦ f k ≠ 0)
            (fun k ↦ A n k * (f' k : 𝕜))]
        have hnot1 : ∑ k ∈ K.filter (fun k ↦ ¬f k ≠ 0), A n k * (f k : 𝕜) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [not_not.1 (Finset.mem_filter.1 hk).2]
        have hnot2 : ∑ k ∈ K.filter (fun k ↦ ¬f k ≠ 0), A n k * (f' k : 𝕜) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hkS : k ∉ S := fun h ↦ (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 h).2
            simp [f', hkS]
        rw [hnot1, hnot2, add_zero, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [show f' k = f k - m from ite_eq_left hk, RCLike.ofReal_sub]; ring
      have htri : ∑ n ∈ N, ‖∑ k ∈ K, A n k * (f k : 𝕜)‖ ≤
          m * (∑ n ∈ N, ‖∑ k ∈ S, A n k‖) + ∑ n ∈ N, ‖∑ k ∈ K, A n k * (f' k : 𝕜)‖ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [hsplit n]
        exact (norm_add_le _ _).trans <| by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hm_pos]
      linarith [mul_le_mul_of_nonneg_left (hM N S) hm_pos.le]
    · exact ih B hB f hf (by simp [S, Finset.not_nonempty_iff_eq_empty.1 hS])

private lemma sum_norm_sum_mul_le_four_mul {A : ℕ → ℕ → 𝕜} {M : ℝ}
    (hM : ∀ N K : Finset ℕ, ∑ n ∈ N, ‖∑ k ∈ K, A n k‖ ≤ M) (N K : Finset ℕ)
    {c : ℕ → 𝕜} (hc : ∀ k ∈ K, ‖c k‖ ≤ 1) :
    ∑ n ∈ N, ‖∑ k ∈ K, A n k * c k‖ ≤ 4 * M := by
  let rp : ℕ → ℝ := fun k ↦ max (RCLike.re (c k)) 0
  let rn : ℕ → ℝ := fun k ↦ max (-RCLike.re (c k)) 0
  let ip : ℕ → ℝ := fun k ↦ max (RCLike.im (c k)) 0
  let ineg : ℕ → ℝ := fun k ↦ max (-RCLike.im (c k)) 0
  have h1 := sum_norm_sum_mul_nonneg_le hM N K zero_le_one (f := rp) fun k hk ↦
    ⟨le_max_right _ _, max_le ((le_abs_self _).trans ((RCLike.abs_re_le_norm _).trans (hc k hk)))
      zero_le_one⟩
  have h2 := sum_norm_sum_mul_nonneg_le hM N K zero_le_one (f := rn) fun k hk ↦
    ⟨le_max_right _ _, max_le ((neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans (hc k hk)))
      zero_le_one⟩
  have h3 := sum_norm_sum_mul_nonneg_le hM N K zero_le_one (f := ip) fun k hk ↦
    ⟨le_max_right _ _, max_le ((le_abs_self _).trans ((RCLike.abs_im_le_norm _).trans (hc k hk)))
      zero_le_one⟩
  have h4 := sum_norm_sum_mul_nonneg_le hM N K zero_le_one (f := ineg) fun k hk ↦
    ⟨le_max_right _ _, max_le ((neg_le_abs _).trans ((RCLike.abs_im_le_norm _).trans (hc k hk)))
      zero_le_one⟩
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  have hdecomp (n : ℕ) :
      ‖∑ k ∈ K, A n k * c k‖ ≤
        ‖∑ k ∈ K, A n k * (rp k : 𝕜)‖ + ‖∑ k ∈ K, A n k * (rn k : 𝕜)‖ +
        ‖∑ k ∈ K, A n k * (ip k : 𝕜)‖ + ‖∑ k ∈ K, A n k * (ineg k : 𝕜)‖ := by
    have heq : ∑ k ∈ K, A n k * c k =
        ((∑ k ∈ K, A n k * (rp k : 𝕜)) - (∑ k ∈ K, A n k * (rn k : 𝕜))) +
        ((∑ k ∈ K, A n k * (ip k : 𝕜)) - (∑ k ∈ K, A n k * (ineg k : 𝕜))) * RCLike.I := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrc : (rp k : 𝕜) - (rn k : 𝕜) = (RCLike.re (c k) : 𝕜) := by
        rw [← RCLike.ofReal_sub]; congr 1; simp [rp, rn, max_zero_sub_max_neg_zero_eq_self]
      have hic : (ip k : 𝕜) - (ineg k : 𝕜) = (RCLike.im (c k) : 𝕜) := by
        rw [← RCLike.ofReal_sub]; congr 1; simp [ip, ineg, max_zero_sub_max_neg_zero_eq_self]
      calc A n k * c k
          = A n k * ((RCLike.re (c k) : 𝕜) + (RCLike.im (c k) : 𝕜) * RCLike.I) := by
              rw [RCLike.re_add_im]
        _ = A n k * ((rp k : 𝕜) - (rn k : 𝕜)) +
              A n k * ((ip k : 𝕜) - (ineg k : 𝕜)) * RCLike.I := by
              rw [hrc, hic]; ring
        _ = _ := by ring
    rw [heq]
    have hstep1 := norm_add_le
      ((∑ k ∈ K, A n k * (rp k : 𝕜)) - ∑ k ∈ K, A n k * (rn k : 𝕜))
      (((∑ k ∈ K, A n k * (ip k : 𝕜)) - ∑ k ∈ K, A n k * (ineg k : 𝕜)) * RCLike.I)
    have hstep2 := norm_sub_le (∑ k ∈ K, A n k * (rp k : 𝕜)) (∑ k ∈ K, A n k * (rn k : 𝕜))
    have hstep3 :
        ‖((∑ k ∈ K, A n k * (ip k : 𝕜)) - ∑ k ∈ K, A n k * (ineg k : 𝕜)) * RCLike.I‖ ≤
        ‖∑ k ∈ K, A n k * (ip k : 𝕜)‖ + ‖∑ k ∈ K, A n k * (ineg k : 𝕜)‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hI).trans (norm_sub_le _ _)
    linarith
  have hsum_le : ∑ n ∈ N, ‖∑ k ∈ K, A n k * c k‖ ≤
      ∑ n ∈ N, (‖∑ k ∈ K, A n k * (rp k : 𝕜)‖ + ‖∑ k ∈ K, A n k * (rn k : 𝕜)‖ +
        ‖∑ k ∈ K, A n k * (ip k : 𝕜)‖ + ‖∑ k ∈ K, A n k * (ineg k : 𝕜)‖) :=
    Finset.sum_le_sum fun n _ ↦ hdecomp n
  simp only [Finset.sum_add_distrib] at hsum_le
  linarith

private lemma memMatrixClass_lInfty_l1_of_finset_bound {A : ℕ → ℕ → 𝕜} {M : ℝ}
    (hM : ∀ N K : Finset ℕ, ∑ n ∈ N, ‖∑ k ∈ K, A n k‖ ≤ M) :
    MemMatrixClass A {x | MemLInftySeq x} {x | MemL1Seq x} := by
  have hrow (n : ℕ) : Summable fun k ↦ ‖A n k‖ := by
    refine summable_of_sum_le (c := 4 * M) (fun _ ↦ norm_nonneg _) fun K ↦ ?_
    have h := sum_norm_sum_mul_le_four_mul hM {n} K (c := fun k ↦ conj (A n k) / (‖A n k‖ : 𝕜))
      fun k _ ↦ norm_phase_le_one (A n k)
    simp only [Finset.sum_singleton] at h
    have hval : ∑ k ∈ K, A n k * (conj (A n k) / (‖A n k‖ : 𝕜)) =
        ((∑ k ∈ K, ‖A n k‖ : ℝ) : 𝕜) := by
      push_cast
      exact Finset.sum_congr rfl fun k _ ↦ mul_phase_eq_norm (A n k)
    rwa [hval, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h
  refine memMatrixClass_iff.2 ⟨fun n ↦ (mem_betaDual_lInfty_iff (A n)).2 (hrow n), fun x hx ↦ ?_⟩
  obtain ⟨C, hC⟩ := (memLInftySeq_def x).1 hx
  have hC0 : 0 ≤ C := (norm_nonneg (x 0)).trans (hC ⟨0, rfl⟩)
  rw [Set.mem_ofPred_eq, memL1Seq_def]
  refine summable_of_sum_le (c := 4 * M * C) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  have hlim : Tendsto (fun r ↦ ∑ n ∈ N, ‖∑ k ∈ Finset.range (r + 1), A n k * x k‖) atTop
      (𝓝 (∑ n ∈ N, ‖matrixTransform A x n‖)) :=
    tendsto_finsetSum N fun n _ ↦ by
      rw [matrixTransform_apply]
      exact ((mem_betaDual_iff.1 ((mem_betaDual_lInfty_iff (A n)).2 (hrow n)) x
        hx).tendsto_sum_seriesLim).norm
  refine le_of_tendsto hlim (Eventually.of_forall fun r ↦ ?_)
  rcases hC0.eq_or_lt with rfl | hCpos
  · have hx0 (k : ℕ) : x k = 0 := norm_le_zero_iff.1 (hC ⟨k, rfl⟩); simp [hx0]
  · let c : ℕ → 𝕜 := fun k ↦ (C⁻¹ : ℝ) • x k
    have hc (k : ℕ) : ‖c k‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hCpos.le)]
      exact (inv_mul_le_iff₀ hCpos).2 (by simpa [mul_one] using hC ⟨k, rfl⟩)
    have hbound :=
      sum_norm_sum_mul_le_four_mul hM N (Finset.range (r + 1)) (c := c) fun k _ ↦ hc k
    have hscale : ∑ n ∈ N, ‖∑ k ∈ Finset.range (r + 1), A n k * x k‖ =
        C * ∑ n ∈ N, ‖∑ k ∈ Finset.range (r + 1), A n k * c k‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have heq : ∑ k ∈ Finset.range (r + 1), A n k * x k =
          (C : 𝕜) * ∑ k ∈ Finset.range (r + 1), A n k * c k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [c, RCLike.real_smul_eq_coe_mul]
        rw [← mul_assoc, mul_comm (C : 𝕜) (A n k), mul_assoc, ← mul_assoc (C : 𝕜),
          ← RCLike.ofReal_mul, mul_inv_cancel₀ hCpos.ne', RCLike.ofReal_one, one_mul]
      rw [heq, norm_mul, RCLike.norm_ofReal, abs_of_pos hCpos]
    rw [hscale]; linarith [mul_le_mul_of_nonneg_left hbound hCpos.le]

/-- **Stieglitz–Tietz theorem for $(c_0, \ell_1)$**: `A ∈ (c₀, ℓ₁)` iff the finite block sums
`∑ n ∈ N, ‖∑ k ∈ K, A n k‖` are uniformly bounded over all finite subsets `N, K ⊆ ℕ`. -/
theorem memMatrixClass_c0_l1_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemC0Seq x} {x | MemL1Seq x} ↔
      ∃ M : ℝ, ∀ N K : Finset ℕ, ∑ n ∈ N, ‖∑ k ∈ K, A n k‖ ≤ M := by
  constructor
  · intro hA
    have hA' : MemMatrixClass A (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)))
        (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1))) := by
      rwa [range_coeLinearMap_c0 𝕜, range_coeLinearMap_lp_one 𝕜]
    let L := matrixTransformCLM (isBKSpace_c0 𝕜) (isBKSpace_lp_one 𝕜) hA'
    refine ⟨‖L‖, fun N K ↦ ?_⟩
    let xK : C₀(ℕ, 𝕜) := ∑ k ∈ K, ZeroAtInftyContinuousMap.single k (1 : 𝕜)
    have hxK_apply (j : ℕ) : xK j = if j ∈ K then (1 : 𝕜) else 0 := by
      simp [xK, ZeroAtInftyContinuousMap.single_apply]
    have hxK_norm : ‖xK‖ ≤ 1 := (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun j ↦ by
      rw [hxK_apply]; split_ifs <;> simp
    have hLxK (n : ℕ) : (L xK : ℕ → 𝕜) n = ∑ k ∈ K, A n k := by
      have h1 :=
        congrFun (matrixTransformCLM_apply (isBKSpace_c0 𝕜) (isBKSpace_lp_one 𝕜) hA' xK) n
      rw [FunLike.coeLinearMap_apply, matrixTransform_apply] at h1; rw [h1]
      have hfn : (fun j ↦ A n j * FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜) xK j) =
          fun j ↦ if j ∈ K then A n j else 0 := by
        ext j; rw [FunLike.coeLinearMap_apply, hxK_apply]; split_ifs <;> simp
      rw [hfn, seriesLim_of_eventually_zero (N := K.sup id) fun j hj ↦ ite_eq_right fun h ↦ by
        have := Finset.le_sup (f := id) h; simp only [id] at this; omega, Finset.sum_ite_mem]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_inter, Finset.mem_range, and_iff_right_iff_imp]
      intro hk; have := Finset.le_sup (f := id) hk; simp only [id] at this; omega
    have hLsum : Summable fun n ↦ ‖(L xK : ℕ → 𝕜) n‖ := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 (lp.memℓp (L xK))
    have hLnorm : ‖L xK‖ = ∑' n, ‖(L xK : ℕ → 𝕜) n‖ := by
      rw [lp.norm_eq_tsum_rpow (by simp)]; simp
    calc ∑ n ∈ N, ‖∑ k ∈ K, A n k‖
        = ∑ n ∈ N, ‖(L xK : ℕ → 𝕜) n‖ := Finset.sum_congr rfl fun n _ ↦ by rw [hLxK n]
      _ ≤ ∑' n, ‖(L xK : ℕ → 𝕜) n‖ := hLsum.sum_le_tsum N fun _ _ ↦ norm_nonneg _
      _ = ‖L xK‖ := hLnorm.symm
      _ ≤ ‖L‖ * ‖xK‖ := L.le_opNorm xK
      _ ≤ ‖L‖ := mul_le_of_le_one_right (norm_nonneg L) hxK_norm
  · exact fun ⟨_, hM⟩ ↦ memMatrixClass_mono_left c0_subset_lInfty
      (memMatrixClass_lInfty_l1_of_finset_bound hM)

/-- **Stieglitz–Tietz theorem for $(\ell_\infty, \ell_1)$**: `A ∈ (ℓ_∞, ℓ₁)` iff the finite block
sums `∑ n ∈ N, ‖∑ k ∈ K, A n k‖` are uniformly bounded. -/
theorem memMatrixClass_lInfty_l1_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemLInftySeq x} {x | MemL1Seq x} ↔
      ∃ M : ℝ, ∀ N K : Finset ℕ, ∑ n ∈ N, ‖∑ k ∈ K, A n k‖ ≤ M :=
  ⟨fun hA ↦ (memMatrixClass_c0_l1_iff A).1 (memMatrixClass_mono_left c0_subset_lInfty hA),
    fun ⟨_, hM⟩ ↦ memMatrixClass_lInfty_l1_of_finset_bound hM⟩

/-- **Stieglitz–Tietz theorem for $(c, \ell_1)$**: `A ∈ (c, ℓ₁)` iff the finite block sums
`∑ n ∈ N, ‖∑ k ∈ K, A n k‖` are uniformly bounded. -/
theorem memMatrixClass_c_l1_iff (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemConvergentSeq x} {x | MemL1Seq x} ↔
      ∃ M : ℝ, ∀ N K : Finset ℕ, ∑ n ∈ N, ‖∑ k ∈ K, A n k‖ ≤ M :=
  ⟨fun hA ↦ (memMatrixClass_c0_l1_iff A).1 (memMatrixClass_mono_left c0_subset_c hA),
    fun ⟨_, hM⟩ ↦ memMatrixClass_mono_left c_subset_lInfty
      (memMatrixClass_lInfty_l1_of_finset_bound hM)⟩

/-- Infinite-sum form of the Stieglitz–Tietz theorem for $(c_0, \ell_1)$: `A ∈ (c₀, ℓ₁)` iff
every finite column sum is absolutely summable over `n` with uniformly bounded $\ell^1$-norm. -/
theorem memMatrixClass_c0_l1_iff_tsum (A : ℕ → ℕ → 𝕜) :
    MemMatrixClass A {x | MemC0Seq x} {x | MemL1Seq x} ↔
      (∀ K : Finset ℕ, Summable fun n ↦ ‖∑ k ∈ K, A n k‖) ∧
        ∃ M : ℝ, ∀ K : Finset ℕ, ∑' n, ‖∑ k ∈ K, A n k‖ ≤ M := by
  rw [memMatrixClass_c0_l1_iff]
  constructor
  · rintro ⟨M, hM⟩
    have hsum (K : Finset ℕ) : Summable fun n ↦ ‖∑ k ∈ K, A n k‖ :=
      summable_of_sum_le (fun _ ↦ norm_nonneg _) fun N ↦ hM N K
    exact ⟨hsum, M, fun K ↦ le_of_tendsto (hsum K).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun r ↦ hM (Finset.range r) K)⟩
  · rintro ⟨hsum, M, hM⟩
    exact ⟨M, fun N K ↦ ((hsum K).sum_le_tsum N fun _ _ ↦ norm_nonneg _).trans (hM K)⟩

end ClassicalMatrixClasses

/-! ### Section 3: Hausdorff measure of noncompactness of BK-space matrix operators -/

section MatrixOperatorNoncompactness

section TailBetaNorm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The tail supremum of row $\beta$-dual norms `⨆ (n > r), ‖A_n‖_E^*` for a matrix `A` on a
BK-space `(E, ι)`. -/
noncomputable def opTailBetaDualNorm (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (A : ℕ → ℕ → 𝕜) (r : ℕ) : ℝ :=
  ⨆ n : {n : ℕ // r < n}, betaDualNorm ι (A n)

/-- Definitional unfolding of `opTailBetaDualNorm`. -/
theorem opTailBetaDualNorm_def (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (A : ℕ → ℕ → 𝕜) (r : ℕ) :
    opTailBetaDualNorm ι A r = ⨆ n : {n : ℕ // r < n}, betaDualNorm ι (A n) := (rfl)

/-- `opTailBetaDualNorm` is always nonnegative. -/
theorem opTailBetaDualNorm_nonneg (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (A : ℕ → ℕ → 𝕜) (r : ℕ) :
    0 ≤ opTailBetaDualNorm ι A r :=
  Real.iSup_nonneg fun n ↦ betaDualNorm_nonneg ι (A n)

/-- When the row $\beta$-dual norms are bounded above, `opTailBetaDualNorm` is antitone in `r`. -/
theorem opTailBetaDualNorm_antitone {ι : E →ₗ[𝕜] (ℕ → 𝕜)} {A : ℕ → ℕ → 𝕜}
    (hbdd : BddAbove (Set.range fun n ↦ betaDualNorm ι (A n))) :
    Antitone (opTailBetaDualNorm ι A) := by
  intro r₁ r₂ hr
  obtain ⟨M, hM⟩ := hbdd
  have hbdd₁ : BddAbove (Set.range fun n : {n : ℕ // r₁ < n} ↦ betaDualNorm ι (A n)) :=
    ⟨M, by rintro _ ⟨n, rfl⟩; exact hM ⟨n.val, rfl⟩⟩
  exact ciSup_le fun n ↦ le_ciSup hbdd₁ ⟨n.val, hr.trans_lt n.property⟩

private lemma isCompactOperator_smulRight {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : StrongDual 𝕜 E) (v : F) : IsCompactOperator (f.smulRight v) := by
  refine LinearMap.HasFiniteRange.isCompactOperator ?_
  have hle : LinearMap.range (f.smulRight v : E →ₗ[𝕜] F) ≤ Submodule.span 𝕜 {v} := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ (f x) (Submodule.subset_span rfl)
  have hfin : Module.Finite 𝕜 (Submodule.span 𝕜 ({v} : Set F)) :=
    Module.Finite.iff_fg.2 (Submodule.fg_span_singleton v)
  exact Module.Finite.iff_fg.1
    (Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))

end TailBetaNorm

section BanachMatrixNoncompactness

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

private lemma c0PrefixProjCLM_eq_unconditional (n : ℕ) :
    c0PrefixProjCLM 𝕜 n =
      (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis.proj n := by
  ext x k
  rw [c0PrefixProjCLM_apply, UnconditionalSchauderBasis.toSchauderBasis_proj,
    ZeroAtInftyContinuousMap.unconditionalBasis_proj_apply]
  simp

/-- Exact operator norm of the `(r + 1)`-th tail projection composed with a matrix operator into
$C_0(\mathbb{N}, \mathbb{K})$: `‖(I - P_{r+1}) ∘ L_A‖ = opTailBetaDualNorm ι A r`. -/
theorem norm_id_sub_c0PrefixProjCLM_comp_matrixTransformCLM
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ι) (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)))) (r : ℕ) :
    ‖(ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) - c0PrefixProjCLM 𝕜 (r + 1)).comp
        (matrixTransformCLM hE (isBKSpace_c0 𝕜) hA)‖ =
      opTailBetaDualNorm ι A r := by
  set L := matrixTransformCLM hE (isBKSpace_c0 𝕜) hA
  set Q := (ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) - c0PrefixProjCLM 𝕜 (r + 1)).comp L
  have hA' := memMatrixClass_iff.1 hA
  have hQ_apply (x : E) (n : ℕ) :
      Q x n = if r < n then betaDualCLM hE (hA'.1 n) x else 0 := by
    simp only [Q, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      c0PrefixProjCLM_apply]
    have hL : L x n = betaDualCLM hE (hA'.1 n) x := by
      have h := congrFun (matrixTransformCLM_apply hE (isBKSpace_c0 𝕜) hA x) n
      simpa only [FunLike.coeLinearMap_apply, matrixTransform_apply, betaDualCLM_apply] using h
    rw [hL]
    split_ifs with h1 h2
    · omega
    · exact sub_self _
    · exact sub_zero _
    · omega
  have hrow_le (n : {n : ℕ // r < n}) : betaDualNorm ι (A n) ≤ ‖Q‖ := by
    rw [betaDualNorm_eq_norm_betaDualCLM hE (hA'.1 n)]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun x ↦ ?_
    have h1 : ‖betaDualCLM hE (hA'.1 n) x‖ = ‖Q x n.val‖ := by
      rw [hQ_apply, ite_eq_left n.property]
    rw [h1]
    exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (Q x) n.val).trans (Q.le_opNorm x)
  have hbdd : BddAbove (Set.range fun n : {n : ℕ // r < n} ↦ betaDualNorm ι (A n)) :=
    ⟨‖Q‖, Set.forall_mem_range.2 hrow_le⟩
  refine le_antisymm ?_ (ciSup_le hrow_le)
  refine ContinuousLinearMap.opNorm_le_bound Q (opTailBetaDualNorm_nonneg ι A r) fun x ↦ ?_
  refine (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (opTailBetaDualNorm_nonneg ι A r)
    (norm_nonneg x))).2 fun n ↦ ?_
  rw [hQ_apply]
  split_ifs with hn
  · rw [betaDualCLM_apply, opTailBetaDualNorm_def]
    exact (norm_seriesLim_le_betaDualNorm_mul_norm hE (hA'.1 n) x).trans
      (mul_le_mul_of_nonneg_right (le_ciSup hbdd ⟨n, hn⟩) (norm_nonneg x))
  · simp only [norm_zero]
    exact mul_nonneg (opTailBetaDualNorm_nonneg ι A r) (norm_nonneg x)

/-- For a matrix operator `L_A : E →L[𝕜] C₀(ℕ, 𝕜)`, the tail $\beta$-dual norms converge
monotonically to `L_A.hausdorffNoncompactness`. -/
theorem tendsto_opTailBetaDualNorm_hausdorffNoncompactness
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ι) (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)))) :
    Tendsto (opTailBetaDualNorm ι A) atTop
      (𝓝 (matrixTransformCLM hE (isBKSpace_c0 𝕜) hA).hausdorffNoncompactness) := by
  have hlim := (ZeroAtInftyContinuousMap.tendsto_opNorm_comp_hausdorffNoncompactness
    (matrixTransformCLM hE (isBKSpace_c0 𝕜) hA)).comp (tendsto_add_atTop_nat 1)
  refine hlim.congr fun r ↦ ?_
  simp only [Function.comp_apply, ← c0PrefixProjCLM_eq_unconditional]
  exact norm_id_sub_c0PrefixProjCLM_comp_matrixTransformCLM hE hA r

/-- **Exact Hausdorff measure of noncompactness for matrix operators into $c_0$**:
`χ(L_A) = limsup_r (⨆ (n > r), ‖A_n‖_E^*)`. -/
theorem hausdorffNoncompactness_matrixTransformCLM_c0
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ι) (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)))) :
    (matrixTransformCLM hE (isBKSpace_c0 𝕜) hA).hausdorffNoncompactness =
      limsup (opTailBetaDualNorm ι A) atTop :=
  (tendsto_opTailBetaDualNorm_hausdorffNoncompactness hE hA).limsup_eq.symm

/-- **Compactness characterization for matrix operators into $c_0$**:
`L_A : E →L[𝕜] C₀(ℕ, 𝕜)` is compact iff `opTailBetaDualNorm ι A r → 0` as `r → ∞`. -/
theorem isCompactOperator_matrixTransformCLM_c0_iff
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ι) (Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)))) :
    IsCompactOperator (matrixTransformCLM hE (isBKSpace_c0 𝕜) hA) ↔
      Tendsto (opTailBetaDualNorm ι A) atTop (𝓝 0) := by
  rw [← ContinuousLinearMap.hausdorffNoncompactness_eq_zero_iff]
  have hlim := tendsto_opTailBetaDualNorm_hausdorffNoncompactness hE hA
  exact ⟨fun h ↦ h ▸ hlim, fun h ↦ tendsto_nhds_unique hlim h⟩

/-- The tail remainder norm `⨆ (n > r), ‖f_n - lim ∘ L_A‖` for a matrix operator
`L_A : E →L[𝕜] ConvergentSeq 𝕜`. -/
noncomputable def opTailConvRemainderNorm {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    {A : ℕ → ℕ → 𝕜} (hA : MemMatrixClass A (Set.range ι) (Set.range (cToSeqLM 𝕜))) (r : ℕ) : ℝ :=
  ⨆ n : {n : ℕ // r < n},
    ‖betaDualCLM hE ((memMatrixClass_iff.1 hA).1 n) -
      (cLimCLM 𝕜).comp (matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜) hA)‖

/-- Definitional unfolding of `opTailConvRemainderNorm`. -/
theorem opTailConvRemainderNorm_def {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    {A : ℕ → ℕ → 𝕜} (hA : MemMatrixClass A (Set.range ι) (Set.range (cToSeqLM 𝕜))) (r : ℕ) :
    opTailConvRemainderNorm hE hA r =
      ⨆ n : {n : ℕ // r < n},
        ‖betaDualCLM hE ((memMatrixClass_iff.1 hA).1 n) -
          (cLimCLM 𝕜).comp (matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜) hA)‖ := (rfl)

/-- `opTailConvRemainderNorm` is always nonnegative. -/
theorem opTailConvRemainderNorm_nonneg {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    {A : ℕ → ℕ → 𝕜} (hA : MemMatrixClass A (Set.range ι) (Set.range (cToSeqLM 𝕜))) (r : ℕ) :
    0 ≤ opTailConvRemainderNorm hE hA r :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Exact operator norm of the `(r + 2)`-th complementary Schauder projection on
`ConvergentSeq 𝕜` composed with a matrix operator `L_A : E →L[𝕜] ConvergentSeq 𝕜`. -/
theorem norm_id_sub_cSchauderBasis_proj_comp_matrixTransformCLM
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ι) (Set.range (cToSeqLM 𝕜))) (r : ℕ) :
    ‖(ContinuousLinearMap.id 𝕜 (ConvergentSeq 𝕜) - (cSchauderBasis 𝕜).proj (r + 2)).comp
        (matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜) hA)‖ =
      opTailConvRemainderNorm hE hA r := by
  set L := matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜) hA
  set Q := (ContinuousLinearMap.id 𝕜 (ConvergentSeq 𝕜) - (cSchauderBasis 𝕜).proj (r + 2)).comp L
  have hA' := memMatrixClass_iff.1 hA
  have hQ_apply (x : E) (n : ℕ) :
      (Q x).val n =
        if r < n then (betaDualCLM hE (hA'.1 n) - (cLimCLM 𝕜).comp L) x else 0 := by
    have h1 : (Q x).val n =
        (L x).val n - if n < r + 1 then (L x).val n else cLimCLM 𝕜 (L x) := by
      simp only [Q, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
        Submodule.coe_sub, cSchauderBasis_proj_succ_apply]
    have hL : (L x).val n = betaDualCLM hE (hA'.1 n) x := by
      have h := congrFun (matrixTransformCLM_apply hE (isBKSpace_convergentSeq 𝕜) hA x) n
      simpa only [cToSeqLM_apply, matrixTransform_apply, betaDualCLM_apply] using h
    rw [h1]
    split_ifs with hlt hgt
    · omega
    · exact sub_self _
    · simp only [sub_apply, ContinuousLinearMap.comp_apply, hL]
    · omega
  have hrow_le (n : {n : ℕ // r < n}) :
      ‖betaDualCLM hE (hA'.1 n) - (cLimCLM 𝕜).comp L‖ ≤ ‖Q‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun x ↦ ?_
    have h1 : ‖(betaDualCLM hE (hA'.1 n) - (cLimCLM 𝕜).comp L) x‖ = ‖(Q x).val n.val‖ := by
      rw [hQ_apply, ite_eq_left n.property]
    rw [h1]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (Q x).val n.val).trans (Q.le_opNorm x)
  have hbdd : BddAbove (Set.range fun n : {n : ℕ // r < n} ↦
      ‖betaDualCLM hE (hA'.1 n) - (cLimCLM 𝕜).comp L‖) :=
    ⟨‖Q‖, Set.forall_mem_range.2 hrow_le⟩
  refine le_antisymm ?_ (ciSup_le hrow_le)
  refine ContinuousLinearMap.opNorm_le_bound Q (opTailConvRemainderNorm_nonneg hE hA r) fun x ↦ ?_
  change ‖(Q x).val‖ ≤ opTailConvRemainderNorm hE hA r * ‖x‖
  refine lp.norm_le_of_forall_le
    (mul_nonneg (opTailConvRemainderNorm_nonneg hE hA r) (norm_nonneg x)) fun n ↦ ?_
  rw [hQ_apply]
  split_ifs with hn
  · exact ((betaDualCLM hE (hA'.1 n) - (cLimCLM 𝕜).comp L).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_ciSup hbdd ⟨n, hn⟩) (norm_nonneg x))
  · simp only [norm_zero]
    exact mul_nonneg (opTailConvRemainderNorm_nonneg hE hA r) (norm_nonneg x)

/-- `opTailConvRemainderNorm` is antitone in `r`. -/
theorem opTailConvRemainderNorm_antitone {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    {A : ℕ → ℕ → 𝕜} (hA : MemMatrixClass A (Set.range ι) (Set.range (cToSeqLM 𝕜))) :
    Antitone (opTailConvRemainderNorm hE hA) := by
  set L := matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜) hA
  have hA' := memMatrixClass_iff.1 hA
  intro r₁ r₂ hr
  have hbdd₁ : BddAbove (Set.range fun n : {n : ℕ // r₁ < n} ↦
      ‖betaDualCLM hE (hA'.1 n) - (cLimCLM 𝕜).comp L‖) := by
    refine ⟨2 * ‖L‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hrow : ‖betaDualCLM hE (hA'.1 n)‖ ≤ ‖L‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x ↦ ?_
      have h := congrFun (matrixTransformCLM_apply hE (isBKSpace_convergentSeq 𝕜) hA x) n.val
      rw [cToSeqLM_apply, matrixTransform_apply] at h
      rw [betaDualCLM_apply, ← h]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (L x).val n.val).trans (L.le_opNorm x)
    have hlim : ‖(cLimCLM 𝕜).comp L‖ ≤ ‖L‖ :=
      ((cLimCLM 𝕜).opNorm_comp_le L).trans (by rw [norm_cLimCLM, one_mul])
    linarith [norm_sub_le (betaDualCLM hE (hA'.1 n)) ((cLimCLM 𝕜).comp L)]
  exact ciSup_le fun n ↦ le_ciSup hbdd₁ ⟨n.val, hr.trans_lt n.property⟩

/-- `opTailConvRemainderNorm` converges monotonically to its `limsup` (equivalently its infimum). -/
theorem tendsto_opTailConvRemainderNorm {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    {A : ℕ → ℕ → 𝕜} (hA : MemMatrixClass A (Set.range ι) (Set.range (cToSeqLM 𝕜))) :
    Tendsto (opTailConvRemainderNorm hE hA) atTop
      (𝓝 (limsup (opTailConvRemainderNorm hE hA) atTop)) := by
  have hlim := tendsto_atTop_ciInf (opTailConvRemainderNorm_antitone hE hA)
    ⟨0, by rintro _ ⟨r, rfl⟩; exact opTailConvRemainderNorm_nonneg hE hA r⟩
  rwa [hlim.limsup_eq]

private lemma limsup_comp_add (f : ℕ → ℝ) (k : ℕ) :
    limsup (fun r ↦ f (r + k)) atTop = limsup f atTop := by
  change limsup (f ∘ fun r : ℕ ↦ r + k) atTop = limsup f atTop
  rw [Filter.limsup_comp, Filter.map_add_atTop_eq_nat]

/-- **Two-sided Banaś–Goebel bounds for matrix operators into `ConvergentSeq 𝕜`**:
`(1 / 2) * limsup_r opTailConvRemainderNorm ≤ χ(L_A) ≤ limsup_r opTailConvRemainderNorm`. -/
theorem hausdorffNoncompactness_matrixTransformCLM_convergentSeq_bounds
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ι) (Set.range (cToSeqLM 𝕜))) :
    (1 / 2 : ℝ) * limsup (opTailConvRemainderNorm hE hA) atTop ≤
        (matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜) hA).hausdorffNoncompactness ∧
      (matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜) hA).hausdorffNoncompactness ≤
        limsup (opTailConvRemainderNorm hE hA) atTop := by
  set L := matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜) hA
  have hupper := (cSchauderBasis 𝕜).hausdorffNoncompactness_clm_le_limsup L
  have hlower := (cSchauderBasis 𝕜).limsup_opNorm_comp_le_mul_hausdorffNoncompactness L
  have hproj_norm :
      limsup (fun n ↦ ‖ContinuousLinearMap.id 𝕜 (ConvergentSeq 𝕜) -
        (cSchauderBasis 𝕜).proj n‖) atTop = 2 := by
    have htend : Tendsto (fun n ↦ ‖ContinuousLinearMap.id 𝕜 (ConvergentSeq 𝕜) -
        (cSchauderBasis 𝕜).proj n‖) atTop (𝓝 2) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (norm_id_sub_cSchauderBasis_proj_succ 𝕜 m).symm
    exact htend.limsup_eq
  have hshift :
      limsup (fun n ↦ ‖(ContinuousLinearMap.id 𝕜 (ConvergentSeq 𝕜) -
        (cSchauderBasis 𝕜).proj n).comp L‖) atTop =
      limsup (opTailConvRemainderNorm hE hA) atTop := by
    rw [← limsup_comp_add (fun n ↦ ‖(ContinuousLinearMap.id 𝕜 (ConvergentSeq 𝕜) -
      (cSchauderBasis 𝕜).proj n).comp L‖) 2]
    exact congrArg (limsup · atTop) (funext fun r ↦
      norm_id_sub_cSchauderBasis_proj_comp_matrixTransformCLM hE hA r)
  rw [hshift] at hupper hlower; rw [hproj_norm] at hlower
  exact ⟨by linarith, hupper⟩

/-- **Compactness characterization for matrix operators into `ConvergentSeq 𝕜`**:
`L_A : E →L[𝕜] ConvergentSeq 𝕜` is compact iff `opTailConvRemainderNorm hE hA r → 0`. -/
theorem isCompactOperator_matrixTransformCLM_convergentSeq_iff
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ι) (Set.range (cToSeqLM 𝕜))) :
    IsCompactOperator (matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜) hA) ↔
      Tendsto (opTailConvRemainderNorm hE hA) atTop (𝓝 0) := by
  set L := matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜) hA
  rw [← ContinuousLinearMap.hausdorffNoncompactness_eq_zero_iff]
  have ⟨hlo, hhi⟩ := hausdorffNoncompactness_matrixTransformCLM_convergentSeq_bounds hE hA
  have hlim := tendsto_opTailConvRemainderNorm hE hA
  have hnonneg : 0 ≤ limsup (opTailConvRemainderNorm hE hA) atTop :=
    ge_of_tendsto' hlim fun r ↦ opTailConvRemainderNorm_nonneg hE hA r
  constructor
  · intro h0; have hls : limsup (opTailConvRemainderNorm hE hA) atTop = 0 := by linarith
    rwa [hls] at hlim
  · intro h0; have hls : limsup (opTailConvRemainderNorm hE hA) atTop = 0 :=
      tendsto_nhds_unique hlim h0
    have hchi0 := L.hausdorffNoncompactness_nonneg; linarith

private lemma cLimCLM_comp_apply_unitVec {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hAK : IsAKSpace ι)
    {A : ℕ → ℕ → 𝕜} (hA : MemMatrixClass A (Set.range ι) (Set.range (cToSeqLM 𝕜))) (k : ℕ) :
    ((cLimCLM 𝕜).comp (matrixTransformCLM hAK.isBKSpace (isBKSpace_convergentSeq 𝕜) hA))
      (hAK.unitVec k) = limUnder atTop fun n ↦ A n k := by
  set L := matrixTransformCLM hAK.isBKSpace (isBKSpace_convergentSeq 𝕜) hA
  have hcol : ((L (hAK.unitVec k)).val : ℕ → 𝕜) = fun n ↦ A n k := by
    ext n
    have h := congrFun (matrixTransformCLM_apply hAK.isBKSpace
      (isBKSpace_convergentSeq 𝕜) hA (hAK.unitVec k)) n
    rw [cToSeqLM_apply, hAK.apply_unitVec, matrixTransform_unitSeq] at h; exact h
  have hlim := tendsto_cLimCLM 𝕜 (L (hAK.unitVec k))
  rw [hcol] at hlim
  exact hlim.limUnder_eq.symm

/-- On an AK-space `(E, ι)`, for any matrix `A ∈ (E, c)`, the sequence of column limits
`l k = lim_{n → ∞} A n k` belongs to `(range ι)^β`. -/
theorem colLim_mem_betaDual_of_isAKSpace {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hAK : IsAKSpace ι)
    {A : ℕ → ℕ → 𝕜} (hA : MemMatrixClass A (Set.range ι) (Set.range (cToSeqLM 𝕜))) :
    (fun k ↦ limUnder atTop fun n ↦ A n k) ∈ betaDual (Set.range ι) := by
  let Φ := (cLimCLM 𝕜).comp (matrixTransformCLM hAK.isBKSpace (isBKSpace_convergentSeq 𝕜) hA)
  refine mem_betaDual_iff.2 ?_
  rintro _ ⟨x, rfl⟩
  rw [memCSSeq_def]
  refine ⟨Φ x, ((Φ.continuous.tendsto x).comp (hAK.tendsto_sum_unitVec x)).comp
    (tendsto_add_atTop_nat 1) |>.congr fun N ↦ ?_⟩
  simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show Φ (hAK.unitVec k) = limUnder atTop fun n ↦ A n k from
      cLimCLM_comp_apply_unitVec hAK hA k, mul_comm]

/-- **AK-space specialization of `opTailConvRemainderNorm`**: when `(E, ι)` has the AK-property,
`opTailConvRemainderNorm hAK.isBKSpace hA r = ⨆ (n > r), ‖A_n - l‖_E^*` where `l` is the
sequence of column limits of `A`. -/
theorem opTailConvRemainderNorm_eq_betaDualNorm_sub_colLim_of_isAKSpace
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hAK : IsAKSpace ι) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ι) (Set.range (cToSeqLM 𝕜))) (r : ℕ) :
    opTailConvRemainderNorm hAK.isBKSpace hA r =
      ⨆ n : {n : ℕ // r < n},
        betaDualNorm ι fun k ↦ A n k - limUnder atTop fun m ↦ A m k := by
  set L := matrixTransformCLM hAK.isBKSpace (isBKSpace_convergentSeq 𝕜) hA
  let l : ℕ → 𝕜 := fun k ↦ limUnder atTop fun m ↦ A m k
  have hl : l ∈ betaDual (Set.range ι) := colLim_mem_betaDual_of_isAKSpace hAK hA
  have hA' := memMatrixClass_iff.1 hA
  have hΦ_eq : (cLimCLM 𝕜).comp L = betaDualCLM hAK.isBKSpace hl := by
    ext x
    let Φ : StrongDual 𝕜 E := (cLimCLM 𝕜).comp L
    have h2 : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1), l k * ι x k) atTop (𝓝 (Φ x)) :=
      (((Φ.continuous.tendsto x).comp (hAK.tendsto_sum_unitVec x)).comp
        (tendsto_add_atTop_nat 1)).congr fun N ↦ by
        simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show Φ (hAK.unitVec k) = l k from cLimCLM_comp_apply_unitVec hAK hA k, mul_comm]
    rw [betaDualCLM_apply]; exact (seriesLim_eq_of_tendsto h2).symm
  rw [opTailConvRemainderNorm_def]
  refine iSup_congr fun n ↦ ?_
  have hsub_mem : (fun k ↦ A n k - l k) ∈ betaDual (Set.range ι) := by
    have hadd := betaDual_add_mem (hA'.1 n) (betaDual_smul_mem (-1 : 𝕜) hl)
    have hfn : A n + (-1 : 𝕜) • l = fun k ↦ A n k - l k := by ext k; simp [sub_eq_add_neg]
    rwa [hfn] at hadd
  have hclm_eq : betaDualCLM hAK.isBKSpace (hA'.1 n) - (cLimCLM 𝕜).comp L =
      betaDualCLM hAK.isBKSpace hsub_mem := by
    rw [hΦ_eq]; ext x; simp only [sub_apply, betaDualCLM_apply]
    have h1 := mem_betaDual_iff.1 (hA'.1 n) (ι x) ⟨x, rfl⟩
    have h2 := mem_betaDual_iff.1 hl (ι x) ⟨x, rfl⟩
    have hfn : (fun k ↦ (A n k - l k) * ι x k) =
        (fun k ↦ A n k * ι x k) - (fun k ↦ l k * ι x k) := by ext k; simp [sub_mul]
    rw [hfn, seriesLim_sub h1 h2]
  rw [hclm_eq, norm_betaDualCLM_eq_betaDualNorm hAK.isBKSpace hsub_mem]

/-- **Upper bound for the Hausdorff measure of noncompactness of matrix operators into
$\ell_\infty$**: for every `r : ℕ`, `χ(L_A) ≤ opTailBetaDualNorm ι A r`. -/
theorem hausdorffNoncompactness_matrixTransformCLM_lp_infty_le
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ι)
      (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)))) (r : ℕ) :
    (matrixTransformCLM hE (isBKSpace_lp_infty 𝕜) hA).hausdorffNoncompactness ≤
      opTailBetaDualNorm ι A r := by
  set L := matrixTransformCLM hE (isBKSpace_lp_infty 𝕜) hA
  have hA' := memMatrixClass_iff.1 hA
  let P : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    ∑ k ∈ Finset.range (r + 1),
      (betaDualCLM hE (hA'.1 k)).smulRight (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ k (1 : 𝕜))
  have hP_compact : IsCompactOperator P := by
    classical
    have hgen : ∀ s : Finset ℕ, IsCompactOperator
        ((∑ k ∈ s, (betaDualCLM hE (hA'.1 k)).smulRight
          (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ k (1 : 𝕜)) :
            E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
      | insert a s has ih =>
        rw [Finset.sum_insert has]
        exact (isCompactOperator_smulRight (betaDualCLM hE (hA'.1 a))
          (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ a (1 : 𝕜))).add ih
    exact hgen (Finset.range (r + 1))
  have hbdd : BddAbove (Set.range fun n : {n : ℕ // r < n} ↦ betaDualNorm ι (A n)) := by
    obtain ⟨M, hM⟩ := bddAbove_betaDualNorm_of_memMatrixClass_lp_infty hE hA
    exact ⟨M, by rintro _ ⟨n, rfl⟩; exact hM ⟨n.val, rfl⟩⟩
  have hsub_apply (x : E) (n : ℕ) :
      ((L - P) x : ℕ → 𝕜) n = if r < n then betaDualCLM hE (hA'.1 n) x else 0 := by
    have hLn : (L x : ℕ → 𝕜) n = betaDualCLM hE (hA'.1 n) x := by
      have h := congrFun (matrixTransformCLM_apply hE (isBKSpace_lp_infty 𝕜) hA x) n
      simpa only [FunLike.coeLinearMap_apply, matrixTransform_apply, betaDualCLM_apply] using h
    have hPn : (P x : ℕ → 𝕜) n = if n < r + 1 then betaDualCLM hE (hA'.1 n) x else 0 := by
      simp only [P, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum,
        ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, lp.single_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hn : n < r + 1
      · rw [ite_eq_left hn, Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [hkn.symm]
        · intro hmem; exact (hmem (Finset.mem_range.2 hn)).elim
      · rw [ite_eq_right hn, Finset.sum_eq_zero]
        intro k hk; have hnk : n ≠ k := by have := Finset.mem_range.1 hk; omega
        simp [hnk]
    rw [sub_apply, FunLike.coe_sub, Pi.sub_apply, hLn, hPn]
    split_ifs with h1 h2
    · omega
    · exact sub_self _
    · exact sub_zero _
    · omega
  have hnorm_le : ‖L - P‖ ≤ opTailBetaDualNorm ι A r := by
    refine ContinuousLinearMap.opNorm_le_bound (L - P)
      (opTailBetaDualNorm_nonneg ι A r) fun x ↦ ?_
    refine lp.norm_le_of_forall_le
      (mul_nonneg (opTailBetaDualNorm_nonneg ι A r) (norm_nonneg x)) fun n ↦ ?_
    change ‖((L - P) x : ℕ → 𝕜) n‖ ≤ _
    rw [hsub_apply]
    split_ifs with hn
    · rw [betaDualCLM_apply, opTailBetaDualNorm_def]
      exact (norm_seriesLim_le_betaDualNorm_mul_norm hE (hA'.1 n) x).trans
        (mul_le_mul_of_nonneg_right (le_ciSup hbdd ⟨n, hn⟩) (norm_nonneg x))
    · simp only [norm_zero]
      exact mul_nonneg (opTailBetaDualNorm_nonneg ι A r) (norm_nonneg x)
  rw [← ContinuousLinearMap.hausdorffNoncompactness_sub_of_isCompactOperator L hP_compact]
  exact (ContinuousLinearMap.hausdorffNoncompactness_le_opNorm (L - P)).trans hnorm_le

/-- Asymptotic upper bound for matrix operators into $\ell_\infty$:
`χ(L_A) ≤ limsup_r (opTailBetaDualNorm ι A r)`. -/
theorem hausdorffNoncompactness_matrixTransformCLM_lp_infty_le_limsup
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ι)
      (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)))) :
    (matrixTransformCLM hE (isBKSpace_lp_infty 𝕜) hA).hausdorffNoncompactness ≤
      limsup (opTailBetaDualNorm ι A) atTop := by
  have hbdd := bddAbove_betaDualNorm_of_memMatrixClass_lp_infty hE hA
  have hlim := tendsto_atTop_ciInf (opTailBetaDualNorm_antitone hbdd)
    ⟨0, by rintro _ ⟨r, rfl⟩; exact opTailBetaDualNorm_nonneg ι A r⟩
  have heq : limsup (opTailBetaDualNorm ι A) atTop = ⨅ r, opTailBetaDualNorm ι A r :=
    hlim.limsup_eq
  rw [heq]
  exact le_ciInf fun r ↦ hausdorffNoncompactness_matrixTransformCLM_lp_infty_le hE hA r

/-- Sufficient compactness criterion for matrix operators into $\ell_\infty$:
if `opTailBetaDualNorm ι A r → 0`, then `L_A : E →L[𝕜] ℓ_∞` is compact. -/
theorem isCompactOperator_matrixTransformCLM_lp_infty_of_tendsto_zero
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι) {A : ℕ → ℕ → 𝕜}
    (hA : MemMatrixClass A (Set.range ι)
      (Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))))
    (h0 : Tendsto (opTailBetaDualNorm ι A) atTop (𝓝 0)) :
    IsCompactOperator (matrixTransformCLM hE (isBKSpace_lp_infty 𝕜) hA) := by
  rw [← ContinuousLinearMap.hausdorffNoncompactness_eq_zero_iff]
  have hle := hausdorffNoncompactness_matrixTransformCLM_lp_infty_le_limsup hE hA
  rw [h0.limsup_eq] at hle
  exact le_antisymm hle (ContinuousLinearMap.hausdorffNoncompactness_nonneg _)

/-- **Triangular matrix-domain transport of operator Hausdorff noncompactness**: for any triangle
matrix `T` and Banach BK-space `(F, ιF)`, `χ(L_A : E → F_T) = χ(L_{TA} : E → F)`. -/
theorem hausdorffNoncompactness_matrixTransformCLM_matrixDomain {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (hF : IsBKSpace ιF)
    {T A : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T)
    (hA : MemMatrixClass A (Set.range ιE) (Set.range (matrixDomainToSeqLM T hT ιF)))
    (hTA : MemMatrixClass (triMatrixMul T A) (Set.range ιE) (Set.range ιF)) :
    (matrixTransformCLM hE (isBKSpace_matrixDomain hT hF) hA).hausdorffNoncompactness =
      (matrixTransformCLM hE hF hTA).hausdorffNoncompactness := by
  rw [← matrixDomainLinearIsometryEquiv_comp_matrixTransformCLM hE hF hT hA hTA,
    ContinuousLinearMap.hausdorffNoncompactness_comp_linearIsometryEquiv_left]

/-- **Triangular matrix-domain transport of operator compactness**: `L_A : E → F_T` is compact if
and only if `L_{TA} : E → F` is compact. -/
theorem isCompactOperator_matrixTransformCLM_matrixDomain_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {ιE : E →ₗ[𝕜] (ℕ → 𝕜)} {ιF : F →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ιE) (hF : IsBKSpace ιF)
    {T A : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T)
    (hA : MemMatrixClass A (Set.range ιE) (Set.range (matrixDomainToSeqLM T hT ιF)))
    (hTA : MemMatrixClass (triMatrixMul T A) (Set.range ιE) (Set.range ιF)) :
    IsCompactOperator (matrixTransformCLM hE (isBKSpace_matrixDomain hT hF) hA) ↔
      IsCompactOperator (matrixTransformCLM hE hF hTA) := by
  rw [← ContinuousLinearMap.hausdorffNoncompactness_eq_zero_iff,
    ← ContinuousLinearMap.hausdorffNoncompactness_eq_zero_iff,
    hausdorffNoncompactness_matrixTransformCLM_matrixDomain hE hF hT hA hTA]

end BanachMatrixNoncompactness

end MatrixOperatorNoncompactness

/-! ### Section 4: Sharpness witness for $c$ and $\ell_\infty$ -/

section SharpnessWitness

/-- The rank-1 matrix whose every row is `unitSeq k₀`, mapping `x ↦ (x_{k₀}, x_{k₀}, …)`. -/
def constUnitRowMatrix {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (k₀ : ℕ) : ℕ → ℕ → 𝕜 :=
  fun _ k ↦ if k = k₀ then 1 else 0

@[simp]
theorem constUnitRowMatrix_apply {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (k₀ n k : ℕ) :
    (constUnitRowMatrix k₀ : ℕ → ℕ → 𝕜) n k = if k = k₀ then 1 else 0 := (rfl)

private lemma seriesLim_constUnitRowMatrix {𝕜 : Type*} [RCLike 𝕜] (k₀ n : ℕ) (x : ℕ → 𝕜) :
    seriesLim (fun k ↦ (constUnitRowMatrix (𝕜 := 𝕜) k₀) n k * x k) = x k₀ := by
  have hfn : (fun k ↦ (constUnitRowMatrix (𝕜 := 𝕜) k₀) n k * x k) =
      fun k ↦ unitSeq k₀ k * x k := by ext k; simp [unitSeq_apply]
  rw [hfn]; exact seriesLim_unitSeq_mul k₀ x

/-- `constUnitRowMatrix k₀` maps every BK-space `(E, ι)` into `ConvergentSeq 𝕜`. -/
theorem memMatrixClass_constUnitRowMatrix_convergentSeq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) (k₀ : ℕ) :
    MemMatrixClass (constUnitRowMatrix (𝕜 := 𝕜) k₀) (Set.range ι)
      (Set.range (cToSeqLM 𝕜)) := by
  refine memMatrixClass_iff.2 ⟨fun n ↦ mem_betaDual_iff.2 fun x _ ↦ ?_, ?_⟩
  · have hfn : (fun k ↦ (constUnitRowMatrix (𝕜 := 𝕜) k₀) n k * x k) =
        fun k ↦ if k = k₀ then x k₀ else 0 := by ext k; by_cases h : k = k₀ <;> simp [h]
    rw [hfn, memCSSeq_def]
    refine ⟨x k₀, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop k₀] with N hN
    rw [Finset.sum_ite_eq']
    exact (ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_of_le hN))).symm
  · rintro _ ⟨x, rfl⟩
    refine ⟨(ι x k₀) • cConstOne 𝕜, funext fun n ↦ ?_⟩
    rw [cToSeqLM_apply, Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, cConstOne_apply,
      smul_eq_mul, mul_one, matrixTransform_apply, seriesLim_constUnitRowMatrix]

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

/-- The rank-1 operator induced by `constUnitRowMatrix k₀` into `ConvergentSeq 𝕜` is compact. -/
theorem isCompactOperator_constUnitRowMatrix_convergentSeq {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hE : IsBKSpace ι) (k₀ : ℕ) :
    IsCompactOperator (matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜)
      (memMatrixClass_constUnitRowMatrix_convergentSeq ι k₀)) := by
  have heq : matrixTransformCLM hE (isBKSpace_convergentSeq 𝕜)
      (memMatrixClass_constUnitRowMatrix_convergentSeq ι k₀) =
      (hE.coordCLM k₀).smulRight (cConstOne 𝕜) := by
    ext x n
    have h := congrFun (matrixTransformCLM_apply hE (isBKSpace_convergentSeq 𝕜)
      (memMatrixClass_constUnitRowMatrix_convergentSeq ι k₀) x) n
    rw [cToSeqLM_apply, matrixTransform_apply, seriesLim_constUnitRowMatrix] at h
    rw [h, ContinuousLinearMap.smulRight_apply, Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply,
      cConstOne_apply, smul_eq_mul, mul_one, IsBKSpace.coordCLM_apply]
  rw [heq]; exact isCompactOperator_smulRight (hE.coordCLM k₀) (cConstOne 𝕜)

/-- Every tail $\beta$-dual norm of `constUnitRowMatrix k₀` equals `‖hE.coordCLM k₀‖`. -/
theorem opTailBetaDualNorm_constUnitRowMatrix {ι : E →ₗ[𝕜] (ℕ → 𝕜)} (hE : IsBKSpace ι)
    (k₀ r : ℕ) :
    opTailBetaDualNorm ι (constUnitRowMatrix (𝕜 := 𝕜) k₀) r = ‖hE.coordCLM k₀‖ := by
  have hrow (n : ℕ) :
      betaDualNorm ι ((constUnitRowMatrix (𝕜 := 𝕜) k₀) n) = ‖hE.coordCLM k₀‖ := by
    have hmem := (memMatrixClass_iff.1
      (memMatrixClass_constUnitRowMatrix_convergentSeq ι k₀)).1 n
    rw [betaDualNorm_eq_norm_betaDualCLM hE hmem]; congr 1; ext x
    rw [betaDualCLM_apply, IsBKSpace.coordCLM_apply, seriesLim_constUnitRowMatrix]
  rw [opTailBetaDualNorm_def]; simp only [hrow]; exact ciSup_const

/-- Concrete sharpness witness on $C_0(\mathbb{N}, \mathbb{R})$: `constUnitRowMatrix 0` defines
a compact operator into `ConvergentSeq ℝ` with `χ(L) = 0`, yet `opTailBetaDualNorm = 1` for
every `r : ℕ`. -/
theorem constUnitRowMatrix_witness_c0_real (r : ℕ) :
    (matrixTransformCLM (isBKSpace_c0 ℝ) (isBKSpace_convergentSeq ℝ)
      (memMatrixClass_constUnitRowMatrix_convergentSeq
        (FunLike.coeLinearMap ℝ C₀(ℕ, ℝ)) 0)).hausdorffNoncompactness = 0 ∧
    opTailBetaDualNorm (FunLike.coeLinearMap ℝ C₀(ℕ, ℝ))
      (constUnitRowMatrix (𝕜 := ℝ) 0) r = 1 := by
  refine ⟨ContinuousLinearMap.hausdorffNoncompactness_eq_zero_of_isCompactOperator
    (isCompactOperator_constUnitRowMatrix_convergentSeq (isBKSpace_c0 ℝ) 0), ?_⟩
  rw [opTailBetaDualNorm_constUnitRowMatrix (isBKSpace_c0 ℝ) 0 r]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, IsBKSpace.coordCLM_apply, FunLike.coeLinearMap_apply]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm x 0
  · have h := ((isBKSpace_c0 ℝ).coordCLM 0).le_opNorm
      (ZeroAtInftyContinuousMap.single 0 (1 : ℝ))
    simpa [IsBKSpace.coordCLM_apply] using h

end SharpnessWitness

end SequenceSpace
