module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Nat.Nth

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Schauder Frames in Normed and Banach Spaces

Foundational theory for countable Schauder frames and unconditional Schauder frames on seminormed,
normed, and Banach spaces over a nontrivially normed field `𝕜`.

## Main declarations

* `NormedSpace.schauderFramePartialSum`: finite-rank partial sum operator
  `∑ k ∈ Finset.range n, (bDual k).smulRight (a k)`, with `_def`, `_zero`, `_succ`, `_apply`,
  `_succ_sub`, `opNorm_smulRight_le_add_opNorm_partialSum`, `norm_smul_le_add_opNorm_partialSum`.
* `NormedSpace.IsSchauderFrame`, `NormedSpace.IsUnconditionalSchauderFrame`: conditional and
  unconditional Schauder frames, Banach–Steinhaus bound (`bddAbove_opNorm_partialSum`), dense span
  (`topologicalClosure_span_eq_top`), separability (`separableSpace`), and finite-dimensional
  reductions (`eq_sum_range_of_vanish`, `finiteDimensional_and_finrank_le_of_vanish`,
  `finiteDimensional_and_finrank_le_of_vec_eq_zero`,
  `finiteDimensional_and_finrank_le_of_dual_eq_zero`).
* `NormedSpace.schauderFrameConst`: frame constant `⨆ n, ‖schauderFramePartialSum 𝕜 a bDual n‖`,
  `2 K` rank-one bounds, `IsSchauderFrame.one_le_const`, and closed-unit-ball supremum equivalence
  over densely normed fields (`schauderFrameConst_eq_sSup_closedBall`, `const_eq_sSup_closedBall`).
* `NormedSpace.AreIsoEquivalentSeq`, `NormedSpace.AreIsoEquivalentDualSeq`: isomorphism equivalence
  on primal/dual sequences, `NormedSpace.dualPrecompCLE`, `NormedSpace.map_topologicalClosure_span`,
  `NormedSpace.closedSpanMapCLE`, `NormedSpace.closedSpanMapEqCLE`,
  `NormedSpace.closedSpanImageCLE`, `NormedSpace.closedSpanDualMapCLE`, and
  `NormedSpace.closedSpanDualImageCLE`.
* `NormedSpace.isSchauderFrame_map_symm_of_tendsto`,
  `NormedSpace.isUnconditionalSchauderFrame_map_symm_of_hasSum`,
  `NormedSpace.IsSchauderFrame.map_equiv`, `NormedSpace.IsUnconditionalSchauderFrame.map_equiv`.
* `NormedSpace.exists_seq_topologicalClosure_span_eq`,
  `NormedSpace.topologicalClosure_span_smul_image_eq`,
  `NormedSpace.topologicalClosure_span_smul_eq`.
* `NormedSpace.spliceSeq`, `NormedSpace.spliceSeq_nth_mem`, `NormedSpace.spliceSeq_nth_compl`,
  `NormedSpace.image_spliceSeq_eq_range`, `NormedSpace.image_spliceSeq_compl_eq_range`,
  `NormedSpace.sum_range_spliceSeq`, `NormedSpace.tendsto_count_atTop_of_infinite`,
  `NormedSpace.IsSchauderFrame.splice_zero_left`,
  `NormedSpace.IsUnconditionalSchauderFrame.splice_zero_left`.
* `NormedSpace.exists_ne_zero_norm_le`: nonzero scalars of arbitrarily small norm.
* Positive and negative `[Nontrivial]` witnesses on `lp (fun _ : ℕ ↦ 𝕜) 2`,
  `EuclideanSpace 𝕜 (Fin 2)`, zero pairs, shifted `ℓ²` frames, and sequence equivalence.

## References

* Samir Kabbaj, Rafik Karkri, Hicham Zoubeir, *Perturbation of Schauder frames and besselian
  Schauder frames in Banach spaces*, arXiv:2311.10758 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal

namespace NormedSpace

section PartialSum

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The `n`-th finite-rank partial sum operator `∑ k ∈ Finset.range n, (bDual k).smulRight (a k)`
associated to a sequence pair `(a, bDual)` in `E × StrongDual 𝕜 E`. -/
def schauderFramePartialSum (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) (n : ℕ) : E →L[𝕜] E :=
  ∑ k ∈ Finset.range n, (bDual k).smulRight (a k)

variable {𝕜} (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E)

lemma schauderFramePartialSum_def (n : ℕ) :
    schauderFramePartialSum 𝕜 a bDual n =
      ∑ k ∈ Finset.range n, (bDual k).smulRight (a k) := by rfl

@[simp, grind =]
lemma schauderFramePartialSum_zero : schauderFramePartialSum 𝕜 a bDual 0 = 0 := by
  simp [schauderFramePartialSum_def]

lemma schauderFramePartialSum_succ (n : ℕ) :
    schauderFramePartialSum 𝕜 a bDual (n + 1) =
      schauderFramePartialSum 𝕜 a bDual n + (bDual n).smulRight (a n) := by
  simp [schauderFramePartialSum_def, Finset.sum_range_succ]

@[simp, grind =]
lemma schauderFramePartialSum_apply (n : ℕ) (x : E) :
    schauderFramePartialSum 𝕜 a bDual n x = ∑ k ∈ Finset.range n, bDual k x • a k := by
  simp [schauderFramePartialSum_def]

lemma schauderFramePartialSum_succ_sub (n : ℕ) :
    schauderFramePartialSum 𝕜 a bDual (n + 1) - schauderFramePartialSum 𝕜 a bDual n =
      (bDual n).smulRight (a n) := by
  rw [schauderFramePartialSum_succ, add_sub_cancel_left]

/-- Each rank-one term has operator norm bounded by the sum of adjacent partial-sum norms. -/
theorem opNorm_smulRight_le_add_opNorm_partialSum (n : ℕ) :
    ‖(bDual n).smulRight (a n)‖ ≤
      ‖schauderFramePartialSum 𝕜 a bDual (n + 1)‖ + ‖schauderFramePartialSum 𝕜 a bDual n‖ := by
  rw [← schauderFramePartialSum_succ_sub a bDual n]; exact norm_sub_le _ _

/-- Each term `bDual n x • a n` satisfies `‖bDual n x • a n‖ ≤ (‖S (n + 1)‖ + ‖S n‖) * ‖x‖`. -/
theorem norm_smul_le_add_opNorm_partialSum (n : ℕ) (x : E) :
    ‖bDual n x • a n‖ ≤
      (‖schauderFramePartialSum 𝕜 a bDual (n + 1)‖ + ‖schauderFramePartialSum 𝕜 a bDual n‖) *
        ‖x‖ :=
  (ContinuousLinearMap.le_opNorm ((bDual n).smulRight (a n)) x).trans <|
    mul_le_mul_of_nonneg_right (opNorm_smulRight_le_add_opNorm_partialSum a bDual n) (norm_nonneg x)

end PartialSum

section Definitions

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A pair `(a, bDual)` is a *Schauder frame* of `E` if the partial sums
`∑ k ∈ Finset.range n, bDual k x • a k` converge to `x` for every `x : E`. -/
def IsSchauderFrame (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : Prop :=
  ∀ x : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, bDual k x • a k) atTop (𝓝 x)

/-- A pair `(a, bDual)` is an *unconditional Schauder frame* of `E` if `bDual n x • a n` has
unconditional sum `x` for every `x : E`. -/
def IsUnconditionalSchauderFrame (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : Prop :=
  ∀ x : E, HasSum (fun n ↦ bDual n x • a n) x

variable {𝕜} {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

lemma isSchauderFrame_def : IsSchauderFrame 𝕜 a bDual ↔
    ∀ x : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, bDual k x • a k) atTop (𝓝 x) := Iff.rfl

@[simp, grind =]
lemma isSchauderFrame_iff : IsSchauderFrame 𝕜 a bDual ↔
    ∀ x : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, bDual k x • a k) atTop (𝓝 x) := Iff.rfl

lemma isSchauderFrame_iff_tendsto_partialSum : IsSchauderFrame 𝕜 a bDual ↔
    ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 x) := by
  simp only [isSchauderFrame_def, schauderFramePartialSum_apply]

lemma isUnconditionalSchauderFrame_def : IsUnconditionalSchauderFrame 𝕜 a bDual ↔
    ∀ x : E, HasSum (fun n ↦ bDual n x • a n) x := Iff.rfl

@[simp, grind =]
lemma isUnconditionalSchauderFrame_iff : IsUnconditionalSchauderFrame 𝕜 a bDual ↔
    ∀ x : E, HasSum (fun n ↦ bDual n x • a n) x := Iff.rfl

lemma IsUnconditionalSchauderFrame.hasSum (hf : IsUnconditionalSchauderFrame 𝕜 a bDual) (x : E) :
    HasSum (fun n ↦ bDual n x • a n) x := hf x

lemma IsUnconditionalSchauderFrame.summable (hf : IsUnconditionalSchauderFrame 𝕜 a bDual) (x : E) :
    Summable (fun n ↦ bDual n x • a n) := ⟨x, hf x⟩

/-- Every unconditional Schauder frame is a Schauder frame. -/
theorem IsUnconditionalSchauderFrame.isSchauderFrame
    (hf : IsUnconditionalSchauderFrame 𝕜 a bDual) : IsSchauderFrame 𝕜 a bDual :=
  fun x ↦ (hf x).tendsto_sum_nat

lemma IsSchauderFrame.tendsto_partialSum (hf : IsSchauderFrame 𝕜 a bDual) (x : E) :
    Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 x) :=
  isSchauderFrame_iff_tendsto_partialSum.mp hf x

/-- By Banach–Steinhaus, partial-sum operator norms of a Schauder frame on a complete seminormed
space are uniformly bounded above. -/
theorem IsSchauderFrame.bddAbove_opNorm_partialSum [CompleteSpace E]
    (hf : IsSchauderFrame 𝕜 a bDual) :
    BddAbove (Set.range fun n ↦ ‖schauderFramePartialSum 𝕜 a bDual n‖) := by
  have hpt : ∀ x : E, ∃ C, ∀ n, ‖schauderFramePartialSum 𝕜 a bDual n x‖ ≤ C := fun x ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hf.tendsto_partialSum x).norm) 1 zero_lt_one
    refine ⟨max (‖x‖ + 1) ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun n ↦ ‖schauderFramePartialSum 𝕜 a bDual n x‖), fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have hdist := hN n hn
      rw [Real.dist_eq, abs_lt] at hdist
      exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right <| Finset.le_sup' (fun k ↦ ‖schauderFramePartialSum 𝕜 a bDual k x‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.lt_of_not_ge hn)))
  obtain ⟨C, hC⟩ := banach_steinhaus (g := schauderFramePartialSum 𝕜 a bDual) hpt
  exact ⟨C, Set.forall_mem_range.mpr hC⟩

/-- The closed linear span of the frame vectors of a Schauder frame is the whole space. -/
theorem IsSchauderFrame.topologicalClosure_span_eq_top (hf : IsSchauderFrame 𝕜 a bDual) :
    (Submodule.span 𝕜 (Set.range a)).topologicalClosure = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_closure_of_tendsto (hf x) (Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k)))

/-- A seminormed space over a separable nontrivially normed field admitting a Schauder frame is
separable. -/
theorem IsSchauderFrame.separableSpace [SeparableSpace 𝕜] (hf : IsSchauderFrame 𝕜 a bDual) :
    SeparableSpace E := by
  rw [← isSeparable_univ_iff]
  have htop : closure (Submodule.span 𝕜 (Set.range a) : Set E) = Set.univ := by
    simpa [Submodule.topologicalClosure_coe] using
      congrArg (fun M : Submodule 𝕜 E ↦ (M : Set E)) hf.topologicalClosure_span_eq_top
  rw [← htop]; exact (Set.countable_range a).isSeparable.span.closure

end Definitions

section Vanishing

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- If either `bDual n = 0` or `a n = 0` for all `n ≥ N`, every vector equals the `N`-th partial
sum of a Schauder frame. -/
theorem IsSchauderFrame.eq_sum_range_of_vanish (hf : IsSchauderFrame 𝕜 a bDual) {N : ℕ}
    (hvan : ∀ n ≥ N, bDual n = 0 ∨ a n = 0) (x : E) :
    x = ∑ k ∈ Finset.range N, bDual k x • a k := by
  have hev : ∀ n ≥ N, ∑ k ∈ Finset.range n, bDual k x • a k =
      ∑ k ∈ Finset.range N, bDual k x • a k := fun n hn ↦
    (Finset.sum_subset (Finset.range_mono hn) fun k _ hk ↦ by
      rcases hvan k (by simpa [Finset.mem_range] using hk) with hb | ha
      · simp [hb]
      · simp [ha]).symm
  exact tendsto_nhds_unique (hf x) <|
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hev n hn).symm⟩)

/-- If either `bDual n = 0` or `a n = 0` for all `n ≥ N` in a Schauder frame of a normed space,
then `E` is finite-dimensional with `Module.finrank 𝕜 E ≤ N`. -/
theorem IsSchauderFrame.finiteDimensional_and_finrank_le_of_vanish
    (hf : IsSchauderFrame 𝕜 a bDual) {N : ℕ} (hvan : ∀ n ≥ N, bDual n = 0 ∨ a n = 0) :
    FiniteDimensional 𝕜 E ∧ Module.finrank 𝕜 E ≤ N := by
  let L : (Fin N → 𝕜) →ₗ[𝕜] E := Fintype.linearCombination 𝕜 (fun i : Fin N ↦ a i)
  have hsurj : Function.Surjective L := fun x ↦ ⟨fun i : Fin N ↦ bDual i x, by
    rw [Fintype.linearCombination_apply, Fin.sum_univ_eq_sum_range (fun k ↦ bDual k x • a k) N]
    exact (hf.eq_sum_range_of_vanish hvan x).symm⟩
  have hfd : FiniteDimensional 𝕜 E := Module.Finite.of_surjective L hsurj
  exact ⟨hfd, by simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective hsurj⟩

/-- Corollary of `finiteDimensional_and_finrank_le_of_vanish` when `a n = 0` for all `n ≥ N`. -/
theorem IsSchauderFrame.finiteDimensional_and_finrank_le_of_vec_eq_zero
    (hf : IsSchauderFrame 𝕜 a bDual) {N : ℕ} (ha : ∀ n ≥ N, a n = 0) :
    FiniteDimensional 𝕜 E ∧ Module.finrank 𝕜 E ≤ N :=
  hf.finiteDimensional_and_finrank_le_of_vanish fun n hn ↦ Or.inr (ha n hn)

/-- Corollary of `finiteDimensional_and_finrank_le_of_vanish` when `bDual n = 0` for all `n ≥ N`. -/
theorem IsSchauderFrame.finiteDimensional_and_finrank_le_of_dual_eq_zero
    (hf : IsSchauderFrame 𝕜 a bDual) {N : ℕ} (hb : ∀ n ≥ N, bDual n = 0) :
    FiniteDimensional 𝕜 E ∧ Module.finrank 𝕜 E ≤ N :=
  hf.finiteDimensional_and_finrank_le_of_vanish fun n hn ↦ Or.inl (hb n hn)

end Vanishing

section FrameConst

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The Schauder frame constant `K = ⨆ n : ℕ, ‖schauderFramePartialSum 𝕜 a bDual n‖`. -/
noncomputable def schauderFrameConst (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : ℝ :=
  ⨆ n : ℕ, ‖schauderFramePartialSum 𝕜 a bDual n‖

variable {𝕜}

lemma schauderFrameConst_def (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) :
    schauderFrameConst 𝕜 a bDual = ⨆ n : ℕ, ‖schauderFramePartialSum 𝕜 a bDual n‖ := by rfl

/-- The Schauder frame constant is always nonnegative. -/
theorem schauderFrameConst_nonneg (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) :
    0 ≤ schauderFrameConst 𝕜 a bDual := Real.iSup_nonneg fun _ ↦ norm_nonneg _

variable {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- Under boundedness of partial-sum norms, each `‖S n‖` is at most `schauderFrameConst`. -/
theorem opNorm_schauderFramePartialSum_le_const
    (hb : BddAbove (Set.range fun n ↦ ‖schauderFramePartialSum 𝕜 a bDual n‖)) (n : ℕ) :
    ‖schauderFramePartialSum 𝕜 a bDual n‖ ≤ schauderFrameConst 𝕜 a bDual := le_ciSup hb n

/-- In a complete seminormed space, each partial-sum norm of a Schauder frame is at most `K`. -/
theorem IsSchauderFrame.opNorm_partialSum_le_const [CompleteSpace E]
    (hf : IsSchauderFrame 𝕜 a bDual) (n : ℕ) :
    ‖schauderFramePartialSum 𝕜 a bDual n‖ ≤ schauderFrameConst 𝕜 a bDual :=
  opNorm_schauderFramePartialSum_le_const hf.bddAbove_opNorm_partialSum n

/-- Under boundedness of partial-sum norms, `‖S n x‖ ≤ K * ‖x‖`. -/
theorem norm_schauderFramePartialSum_apply_le
    (hb : BddAbove (Set.range fun n ↦ ‖schauderFramePartialSum 𝕜 a bDual n‖)) (n : ℕ) (x : E) :
    ‖schauderFramePartialSum 𝕜 a bDual n x‖ ≤ schauderFrameConst 𝕜 a bDual * ‖x‖ :=
  (ContinuousLinearMap.le_opNorm _ x).trans <|
    mul_le_mul_of_nonneg_right (opNorm_schauderFramePartialSum_le_const hb n) (norm_nonneg x)

/-- Under boundedness of partial-sum norms, `‖(bDual n).smulRight (a n)‖ ≤ 2 * K`. -/
theorem opNorm_smulRight_le_two_mul_schauderFrameConst
    (hb : BddAbove (Set.range fun n ↦ ‖schauderFramePartialSum 𝕜 a bDual n‖)) (n : ℕ) :
    ‖(bDual n).smulRight (a n)‖ ≤ 2 * schauderFrameConst 𝕜 a bDual := by
  linarith [opNorm_schauderFramePartialSum_le_const hb (n + 1),
    opNorm_schauderFramePartialSum_le_const hb n,
    opNorm_smulRight_le_add_opNorm_partialSum a bDual n]

/-- Under boundedness of partial-sum norms, `‖bDual n x • a n‖ ≤ 2 * K * ‖x‖`. -/
theorem norm_smul_le_two_mul_schauderFrameConst
    (hb : BddAbove (Set.range fun n ↦ ‖schauderFramePartialSum 𝕜 a bDual n‖)) (n : ℕ) (x : E) :
    ‖bDual n x • a n‖ ≤ 2 * schauderFrameConst 𝕜 a bDual * ‖x‖ :=
  (ContinuousLinearMap.le_opNorm ((bDual n).smulRight (a n)) x).trans <|
    mul_le_mul_of_nonneg_right (opNorm_smulRight_le_two_mul_schauderFrameConst hb n) (norm_nonneg x)

/-- Under boundedness of partial-sum norms, `‖bDual n x‖ * ‖a n‖ ≤ 2 * K * ‖x‖`. -/
theorem norm_dual_apply_mul_norm_le_two_mul_schauderFrameConst
    (hb : BddAbove (Set.range fun n ↦ ‖schauderFramePartialSum 𝕜 a bDual n‖)) (n : ℕ) (x : E) :
    ‖bDual n x‖ * ‖a n‖ ≤ 2 * schauderFrameConst 𝕜 a bDual * ‖x‖ := by
  simpa only [norm_smul] using norm_smul_le_two_mul_schauderFrameConst hb n x

/-- In a complete seminormed space, `‖bDual n x • a n‖ ≤ 2 * K * ‖x‖`. -/
theorem IsSchauderFrame.norm_smul_le_two_mul_const [CompleteSpace E]
    (hf : IsSchauderFrame 𝕜 a bDual) (n : ℕ) (x : E) :
    ‖bDual n x • a n‖ ≤ 2 * schauderFrameConst 𝕜 a bDual * ‖x‖ :=
  norm_smul_le_two_mul_schauderFrameConst hf.bddAbove_opNorm_partialSum n x

end FrameConst

section FrameConstBanach

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- In a Banach space, for `a n ≠ 0`, `‖bDual n x‖ ≤ 2 * K * ‖x‖ / ‖a n‖`. -/
theorem IsSchauderFrame.norm_dual_apply_le_two_mul_const_div (hf : IsSchauderFrame 𝕜 a bDual)
    {n : ℕ} (ha : a n ≠ 0) (x : E) :
    ‖bDual n x‖ ≤ 2 * schauderFrameConst 𝕜 a bDual * ‖x‖ / ‖a n‖ :=
  (le_div_iff₀ (norm_pos_iff.mpr ha)).mpr
    (norm_dual_apply_mul_norm_le_two_mul_schauderFrameConst hf.bddAbove_opNorm_partialSum n x)

/-- On a nontrivial Banach space, the Schauder frame constant satisfies `1 ≤ K`. -/
theorem IsSchauderFrame.one_le_const [Nontrivial E] (hf : IsSchauderFrame 𝕜 a bDual) :
    1 ≤ schauderFrameConst 𝕜 a bDual := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hle : ‖x‖ ≤ schauderFrameConst 𝕜 a bDual * ‖x‖ :=
    le_of_tendsto (hf.tendsto_partialSum x).norm (Eventually.of_forall fun n ↦
      norm_schauderFramePartialSum_apply_le hf.bddAbove_opNorm_partialSum n x)
  exact le_of_mul_le_mul_right (by simpa [one_mul] using hle) (norm_pos_iff.mpr hx)

end FrameConstBanach

section FrameConstDenselyNormed

variable {𝕜 E : Type*} [DenselyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- Over a densely normed field (`ℝ`, `ℂ`, etc.), `schauderFrameConst` coincides with the literal
supremum over `1 ≤ n` and `x ∈ Metric.closedBall 0 1` when partial-sum norms are bounded above. -/
theorem schauderFrameConst_eq_sSup_closedBall
    (hb : BddAbove (Set.range fun n ↦ ‖schauderFramePartialSum 𝕜 a bDual n‖)) :
    schauderFrameConst 𝕜 a bDual =
      sSup {r : ℝ | ∃ (n : ℕ) (x : E), 1 ≤ n ∧ x ∈ Metric.closedBall (0 : E) 1 ∧
        r = ‖schauderFramePartialSum 𝕜 a bDual n x‖} := by
  set S : Set ℝ := {r : ℝ | ∃ (n : ℕ) (x : E), 1 ≤ n ∧ x ∈ Metric.closedBall (0 : E) 1 ∧
    r = ‖schauderFramePartialSum 𝕜 a bDual n x‖}
  have h0 : (0 : ℝ) ∈ S := ⟨1, 0, le_rfl, Metric.mem_closedBall_self zero_le_one, by simp⟩
  have hub : ∀ r ∈ S, r ≤ schauderFrameConst 𝕜 a bDual := by
    rintro r ⟨n, x, _, hx, rfl⟩
    exact (norm_schauderFramePartialSum_apply_le hb n x).trans <| by
      simpa [mul_one] using mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ 1)
        (schauderFrameConst_nonneg a bDual)
  have hbdd : BddAbove S := ⟨schauderFrameConst 𝕜 a bDual, hub⟩
  have hS0 : 0 ≤ sSup S := le_csSup hbdd h0
  refine le_antisymm (ciSup_le fun n ↦ ?_) (csSup_le ⟨0, h0⟩ hub)
  cases n with
  | zero => simpa [schauderFramePartialSum_zero] using hS0
  | succ m =>
    refine ContinuousLinearMap.opNorm_le_bound _ hS0 fun x ↦ ?_
    by_cases hx0 : ‖x‖ = 0
    · rw [hx0, mul_zero]; exact (ContinuousLinearMap.le_opNorm _ x).trans_eq (by rw [hx0, mul_zero])
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hbound : ∀ t : ℝ, ‖x‖ < t →
          ‖schauderFramePartialSum 𝕜 a bDual (m + 1) x‖ ≤ sSup S * t := fun t ht ↦ by
        have htpos : 0 < t := hxpos.trans ht
        obtain ⟨c, hc1, hc2⟩ := NormedField.exists_lt_norm_lt 𝕜 (inv_nonneg.mpr htpos.le)
          ((inv_lt_inv₀ htpos hxpos).mpr ht)
        have hcx : ‖c • x‖ ≤ 1 := by
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right hc2.le hxpos.le).trans_eq (inv_mul_cancel₀ hx0)
        have hleS : ‖c‖ * ‖schauderFramePartialSum 𝕜 a bDual (m + 1) x‖ ≤ sSup S := by
          simpa [map_smul, norm_smul] using le_csSup hbdd
            ⟨m + 1, c • x, Nat.succ_le_succ (Nat.zero_le m),
              by simpa [Metric.mem_closedBall, dist_zero_right] using hcx, rfl⟩
        have hstep := (mul_le_mul_of_nonneg_right hc1.le (norm_nonneg _)).trans hleS
        calc ‖schauderFramePartialSum 𝕜 a bDual (m + 1) x‖
            = t * (t⁻¹ * ‖schauderFramePartialSum 𝕜 a bDual (m + 1) x‖) := by
                rw [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
          _ ≤ t * sSup S := mul_le_mul_of_nonneg_left hstep htpos.le
          _ = sSup S * t := mul_comm _ _
      rcases eq_or_lt_of_le hS0 with hSz | hSpos
      · simpa [← hSz] using hbound (‖x‖ + 1) (lt_add_one _)
      · exact le_of_forall_pos_le_add fun ε hε ↦
          (hbound (‖x‖ + ε / sSup S) (lt_add_of_pos_right _ (div_pos hε hSpos))).trans_eq
            (by field_simp [hSpos.ne'])

/-- Banach-space corollary of `schauderFrameConst_eq_sSup_closedBall`. -/
theorem IsSchauderFrame.const_eq_sSup_closedBall [CompleteSpace E]
    (hf : IsSchauderFrame 𝕜 a bDual) :
    schauderFrameConst 𝕜 a bDual =
      sSup {r : ℝ | ∃ (n : ℕ) (x : E), 1 ≤ n ∧ x ∈ Metric.closedBall (0 : E) 1 ∧
        r = ‖schauderFramePartialSum 𝕜 a bDual n x‖} :=
  schauderFrameConst_eq_sSup_closedBall hf.bddAbove_opNorm_partialSum

end FrameConstDenselyNormed

section IsoEquiv

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- Two sequences `w, x : ℕ → E` are isomorphically equivalent (`w ≡_E x`) if `w n = T (x n)` for
some `T : E ≃L[𝕜] E`. -/
def AreIsoEquivalentSeq (w x : ℕ → E) : Prop := ∃ T : E ≃L[𝕜] E, ∀ n, w n = T (x n)

/-- Two dual sequences `zDual, yDual : ℕ → StrongDual 𝕜 E` are isomorphically equivalent
(`zDual ≡_{E^*} yDual`) if `zDual n = (yDual n).comp T.toContinuousLinearMap` for some
`T : E ≃L[𝕜] E`. -/
def AreIsoEquivalentDualSeq (zDual yDual : ℕ → StrongDual 𝕜 E) : Prop :=
  ∃ T : E ≃L[𝕜] E, ∀ n, zDual n = (yDual n).comp T.toContinuousLinearMap

variable {𝕜}

lemma areIsoEquivalentSeq_def {w x : ℕ → E} :
    AreIsoEquivalentSeq 𝕜 w x ↔ ∃ T : E ≃L[𝕜] E, ∀ n, w n = T (x n) := Iff.rfl

@[simp, grind =]
lemma areIsoEquivalentSeq_iff {w x : ℕ → E} :
    AreIsoEquivalentSeq 𝕜 w x ↔ ∃ T : E ≃L[𝕜] E, ∀ n, w n = T (x n) := Iff.rfl

/-- Reflexivity of `AreIsoEquivalentSeq`. -/
@[refl] theorem AreIsoEquivalentSeq.refl (x : ℕ → E) : AreIsoEquivalentSeq 𝕜 x x :=
  ⟨ContinuousLinearEquiv.refl 𝕜 E, fun _ ↦ rfl⟩

/-- Symmetry of `AreIsoEquivalentSeq`. -/
@[symm] theorem AreIsoEquivalentSeq.symm {w x : ℕ → E} (h : AreIsoEquivalentSeq 𝕜 w x) :
    AreIsoEquivalentSeq 𝕜 x w := by
  obtain ⟨T, hT⟩ := h; exact ⟨T.symm, fun n ↦ by simp [hT n]⟩

/-- Transitivity of `AreIsoEquivalentSeq`. -/
@[trans] theorem AreIsoEquivalentSeq.trans {u v w : ℕ → E}
    (h1 : AreIsoEquivalentSeq 𝕜 u v) (h2 : AreIsoEquivalentSeq 𝕜 v w) :
    AreIsoEquivalentSeq 𝕜 u w := by
  obtain ⟨T1, hT1⟩ := h1; obtain ⟨T2, hT2⟩ := h2
  exact ⟨T2.trans T1, fun n ↦ by simp [hT1 n, hT2 n]⟩

lemma areIsoEquivalentDualSeq_def {zDual yDual : ℕ → StrongDual 𝕜 E} :
    AreIsoEquivalentDualSeq 𝕜 zDual yDual ↔
      ∃ T : E ≃L[𝕜] E, ∀ n, zDual n = (yDual n).comp T.toContinuousLinearMap := Iff.rfl

@[simp, grind =]
lemma areIsoEquivalentDualSeq_iff {zDual yDual : ℕ → StrongDual 𝕜 E} :
    AreIsoEquivalentDualSeq 𝕜 zDual yDual ↔
      ∃ T : E ≃L[𝕜] E, ∀ n, zDual n = (yDual n).comp T.toContinuousLinearMap := Iff.rfl

/-- Reflexivity of `AreIsoEquivalentDualSeq`. -/
@[refl] theorem AreIsoEquivalentDualSeq.refl (yDual : ℕ → StrongDual 𝕜 E) :
    AreIsoEquivalentDualSeq 𝕜 yDual yDual :=
  ⟨ContinuousLinearEquiv.refl 𝕜 E, fun _ ↦ by ext u; rfl⟩

/-- Symmetry of `AreIsoEquivalentDualSeq`. -/
@[symm] theorem AreIsoEquivalentDualSeq.symm {zDual yDual : ℕ → StrongDual 𝕜 E}
    (h : AreIsoEquivalentDualSeq 𝕜 zDual yDual) : AreIsoEquivalentDualSeq 𝕜 yDual zDual := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T.symm, fun n ↦ ContinuousLinearMap.ext fun u ↦ by simp [hT n]⟩

/-- Transitivity of `AreIsoEquivalentDualSeq`. -/
@[trans] theorem AreIsoEquivalentDualSeq.trans {xDual yDual zDual : ℕ → StrongDual 𝕜 E}
    (h1 : AreIsoEquivalentDualSeq 𝕜 xDual yDual) (h2 : AreIsoEquivalentDualSeq 𝕜 yDual zDual) :
    AreIsoEquivalentDualSeq 𝕜 xDual zDual := by
  obtain ⟨T1, hT1⟩ := h1; obtain ⟨T2, hT2⟩ := h2
  exact ⟨T1.trans T2, fun n ↦ ContinuousLinearMap.ext fun u ↦ by simp [hT1 n, hT2 n]⟩

end IsoEquiv

section ClosedSpanTransport

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Precomposition by `T : E ≃L[𝕜] F` induces a continuous linear equivalence
`StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E`. -/
noncomputable def dualPrecompCLE (T : E ≃L[𝕜] F) : StrongDual 𝕜 F ≃L[𝕜] StrongDual 𝕜 E where
  toFun f := f.comp T.toContinuousLinearMap
  invFun g := g.comp T.symm.toContinuousLinearMap
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp
  left_inv _ := by ext x; simp
  right_inv _ := by ext x; simp
  continuous_toFun :=
    ((ContinuousLinearMap.compL 𝕜 E F 𝕜).flip T.toContinuousLinearMap).continuous
  continuous_invFun :=
    ((ContinuousLinearMap.compL 𝕜 F E 𝕜).flip T.symm.toContinuousLinearMap).continuous

lemma dualPrecompCLE_def (T : E ≃L[𝕜] F) (f : StrongDual 𝕜 F) :
    dualPrecompCLE T f = f.comp T.toContinuousLinearMap := by rfl

@[simp, grind =] lemma dualPrecompCLE_apply (T : E ≃L[𝕜] F) (f : StrongDual 𝕜 F) :
    dualPrecompCLE T f = f.comp T.toContinuousLinearMap := by rfl

@[simp, grind =] lemma dualPrecompCLE_symm_apply (T : E ≃L[𝕜] F) (g : StrongDual 𝕜 E) :
    (dualPrecompCLE T).symm g = g.comp T.symm.toContinuousLinearMap := by rfl

@[simp] lemma dualPrecompCLE_refl :
    dualPrecompCLE (ContinuousLinearEquiv.refl 𝕜 E) =
      ContinuousLinearEquiv.refl 𝕜 (StrongDual 𝕜 E) := by ext f x; rfl

lemma dualPrecompCLE_trans (T₁ : E ≃L[𝕜] F) (T₂ : F ≃L[𝕜] G) :
    dualPrecompCLE (T₁.trans T₂) = (dualPrecompCLE T₂).trans (dualPrecompCLE T₁) := by
  ext f x; rfl

/-- A continuous linear equivalence commutes with taking the closed linear span of a subset. -/
theorem map_topologicalClosure_span (T : E ≃L[𝕜] F) (s : Set E) :
    (Submodule.span 𝕜 (T '' s)).topologicalClosure =
      Submodule.map T.toLinearMap (Submodule.span 𝕜 s).topologicalClosure := by
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe, Submodule.map_coe, Submodule.topologicalClosure_coe]
  have hspan : (Submodule.span 𝕜 (T '' s) : Set F) = T '' (Submodule.span 𝕜 s : Set E) := by
    simpa [Submodule.map_coe] using
      congrArg (fun M : Submodule 𝕜 F ↦ (M : Set F)) (Submodule.map_span T.toLinearMap s).symm
  rw [hspan]; exact (T.toHomeomorph.image_closure _).symm

private lemma map_mem_closedSpan_image (T : E ≃L[𝕜] F) (s : Set E)
    {x : E} (hx : x ∈ (Submodule.span 𝕜 s).topologicalClosure) :
    T x ∈ (Submodule.span 𝕜 (T '' s)).topologicalClosure := by
  rw [map_topologicalClosure_span]; exact ⟨x, hx, rfl⟩

private lemma symm_mem_closedSpan_of_image (T : E ≃L[𝕜] F) (s : Set E)
    {y : F} (hy : y ∈ (Submodule.span 𝕜 (T '' s)).topologicalClosure) :
    T.symm y ∈ (Submodule.span 𝕜 s).topologicalClosure := by
  rw [map_topologicalClosure_span] at hy; obtain ⟨x, hx, hxy⟩ := hy
  rw [← hxy]; change T.symm (T x) ∈ (Submodule.span 𝕜 s).topologicalClosure
  rwa [T.symm_apply_apply]

/-- Transporting `(Submodule.span 𝕜 s).topologicalClosure` onto a target submodule `V` equal to
`(Submodule.span 𝕜 (T '' s)).topologicalClosure`. -/
def closedSpanMapEqCLE (T : E ≃L[𝕜] F) {s : Set E} {V : Submodule 𝕜 F}
    (hV : (Submodule.span 𝕜 (T '' s)).topologicalClosure = V) :
    (Submodule.span 𝕜 s).topologicalClosure ≃L[𝕜] V where
  toFun x := ⟨T x, hV ▸ map_mem_closedSpan_image T s x.property⟩
  invFun y := ⟨T.symm y, symm_mem_closedSpan_of_image T s (hV.symm ▸ y.property)⟩
  map_add' _ _ := Subtype.ext (T.map_add _ _)
  map_smul' _ _ := Subtype.ext (T.map_smul _ _)
  left_inv x := Subtype.ext (T.symm_apply_apply x.val)
  right_inv y := Subtype.ext (T.apply_symm_apply y.val)
  continuous_toFun := (T.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (T.symm.continuous.comp continuous_subtypeVal).subtype_mk _

@[simp, grind =] lemma closedSpanMapEqCLE_apply (T : E ≃L[𝕜] F) {s : Set E} {V : Submodule 𝕜 F}
    (hV : (Submodule.span 𝕜 (T '' s)).topologicalClosure = V)
    (x : (Submodule.span 𝕜 s).topologicalClosure) :
    (closedSpanMapEqCLE T hV x : F) = T x := by rfl

@[simp, grind =] lemma closedSpanMapEqCLE_symm_apply (T : E ≃L[𝕜] F) {s : Set E}
    {V : Submodule 𝕜 F} (hV : (Submodule.span 𝕜 (T '' s)).topologicalClosure = V) (y : V) :
    ((closedSpanMapEqCLE T hV).symm y : E) = T.symm y := by rfl

/-- Restricting `T : E ≃L[𝕜] F` to `(Submodule.span 𝕜 s).topologicalClosure`. -/
def closedSpanMapCLE (T : E ≃L[𝕜] F) (s : Set E) :
    (Submodule.span 𝕜 s).topologicalClosure ≃L[𝕜]
      (Submodule.span 𝕜 (T '' s)).topologicalClosure := closedSpanMapEqCLE T rfl

@[simp, grind =] lemma closedSpanMapCLE_apply (T : E ≃L[𝕜] F) (s : Set E)
    (x : (Submodule.span 𝕜 s).topologicalClosure) : (closedSpanMapCLE T s x : F) = T x := by rfl

@[simp, grind =] lemma closedSpanMapCLE_symm_apply (T : E ≃L[𝕜] F) (s : Set E)
    (y : (Submodule.span 𝕜 (T '' s)).topologicalClosure) :
    ((closedSpanMapCLE T s).symm y : E) = T.symm y := by rfl

/-- Continuous linear equivalence between closed spans of `x '' I` and `w '' I` when
`w n = T (x n)` on `I`. -/
def closedSpanImageCLE (T : E ≃L[𝕜] F) {ι : Type*} {I : Set ι} {x : ι → E} {w : ι → F}
    (h : ∀ n ∈ I, w n = T (x n)) :
    (Submodule.span 𝕜 (x '' I)).topologicalClosure ≃L[𝕜]
      (Submodule.span 𝕜 (w '' I)).topologicalClosure :=
  closedSpanMapEqCLE T (congrArg (fun s ↦ (Submodule.span 𝕜 s).topologicalClosure) <|
    (Set.image_image T x I).trans (Set.image_congr fun n hn ↦ (h n hn).symm))

@[simp, grind =] lemma closedSpanImageCLE_apply (T : E ≃L[𝕜] F) {ι : Type*} {I : Set ι}
    {x : ι → E} {w : ι → F} (h : ∀ n ∈ I, w n = T (x n))
    (u : (Submodule.span 𝕜 (x '' I)).topologicalClosure) :
    (closedSpanImageCLE T h u : F) = T u := by rfl

/-- Transporting a closed linear span in `StrongDual 𝕜 F` along `dualPrecompCLE T`. -/
noncomputable def closedSpanDualMapCLE (T : E ≃L[𝕜] F) (s : Set (StrongDual 𝕜 F)) :
    (Submodule.span 𝕜 s).topologicalClosure ≃L[𝕜]
      (Submodule.span 𝕜 (dualPrecompCLE T '' s)).topologicalClosure :=
  closedSpanMapCLE (dualPrecompCLE T) s

@[simp, grind =] lemma closedSpanDualMapCLE_apply (T : E ≃L[𝕜] F) (s : Set (StrongDual 𝕜 F))
    (f : (Submodule.span 𝕜 s).topologicalClosure) :
    (closedSpanDualMapCLE T s f : StrongDual 𝕜 E) =
      (f : StrongDual 𝕜 F).comp T.toContinuousLinearMap := by rfl

/-- Continuous linear equivalence between closed dual spans of `yDual '' I` and `zDual '' I` when
`zDual n = (yDual n).comp T.toContinuousLinearMap` on `I`. -/
noncomputable def closedSpanDualImageCLE (T : E ≃L[𝕜] F) {ι : Type*} {I : Set ι}
    {yDual : ι → StrongDual 𝕜 F} {zDual : ι → StrongDual 𝕜 E}
    (h : ∀ n ∈ I, zDual n = (yDual n).comp T.toContinuousLinearMap) :
    (Submodule.span 𝕜 (yDual '' I)).topologicalClosure ≃L[𝕜]
      (Submodule.span 𝕜 (zDual '' I)).topologicalClosure :=
  closedSpanImageCLE (dualPrecompCLE T) h

@[simp, grind =] lemma closedSpanDualImageCLE_apply (T : E ≃L[𝕜] F) {ι : Type*} {I : Set ι}
    {yDual : ι → StrongDual 𝕜 F} {zDual : ι → StrongDual 𝕜 E}
    (h : ∀ n ∈ I, zDual n = (yDual n).comp T.toContinuousLinearMap)
    (f : (Submodule.span 𝕜 (yDual '' I)).topologicalClosure) :
    (closedSpanDualImageCLE T h f : StrongDual 𝕜 E) =
      (f : StrongDual 𝕜 F).comp T.toContinuousLinearMap := by rfl

/-- Equivalent primal sequences have continuously linearly equivalent closed spans over any `I`. -/
theorem AreIsoEquivalentSeq.nonempty_closedSpanImageCLE {w x : ℕ → E}
    (h : AreIsoEquivalentSeq 𝕜 w x) (I : Set ℕ) :
    Nonempty ((Submodule.span 𝕜 (x '' I)).topologicalClosure ≃L[𝕜]
      (Submodule.span 𝕜 (w '' I)).topologicalClosure) := by
  obtain ⟨T, hT⟩ := h; exact ⟨closedSpanImageCLE T fun n _ ↦ hT n⟩

/-- Equivalent dual sequences have continuously linearly equivalent closed spans over any `I`. -/
theorem AreIsoEquivalentDualSeq.nonempty_closedSpanImageCLE {zDual yDual : ℕ → StrongDual 𝕜 E}
    (h : AreIsoEquivalentDualSeq 𝕜 zDual yDual) (I : Set ℕ) :
    Nonempty ((Submodule.span 𝕜 (yDual '' I)).topologicalClosure ≃L[𝕜]
      (Submodule.span 𝕜 (zDual '' I)).topologicalClosure) := by
  obtain ⟨T, hT⟩ := h; exact ⟨closedSpanDualImageCLE T fun n _ ↦ hT n⟩

end ClosedSpanTransport

section FrameTransport

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `∑ k < n, yDual k x • xSeq k → T x` for `T : E ≃L[𝕜] E`, then both `(T⁻¹ ∘ xSeq, yDual)`
and `(xSeq, yDual ∘ T⁻¹)` are Schauder frames of `E`. -/
theorem isSchauderFrame_map_symm_of_tendsto (T : E ≃L[𝕜] E) {xSeq : ℕ → E}
    {yDual : ℕ → StrongDual 𝕜 E}
    (hT : ∀ x : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, yDual k x • xSeq k) atTop (𝓝 (T x))) :
    IsSchauderFrame 𝕜 (fun n ↦ T.symm (xSeq n)) yDual ∧
      IsSchauderFrame 𝕜 xSeq (fun n ↦ (yDual n).comp T.symm.toContinuousLinearMap) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hfun : (fun n ↦ T.symm (∑ k ∈ Finset.range n, yDual k x • xSeq k)) =
        fun n ↦ ∑ k ∈ Finset.range n, yDual k x • T.symm (xSeq k) := by
      ext n; simp [map_sum, map_smul]
    simpa only [Function.comp_def, hfun, ContinuousLinearEquiv.symm_apply_apply] using
      (T.symm.continuous.tendsto (T x)).comp (hT x)
  · simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using hT (T.symm x)

/-- Unconditional analogue of `isSchauderFrame_map_symm_of_tendsto`. -/
theorem isUnconditionalSchauderFrame_map_symm_of_hasSum (T : E ≃L[𝕜] E) {xSeq : ℕ → E}
    {yDual : ℕ → StrongDual 𝕜 E}
    (hT : ∀ x : E, HasSum (fun n ↦ yDual n x • xSeq n) (T x)) :
    IsUnconditionalSchauderFrame 𝕜 (fun n ↦ T.symm (xSeq n)) yDual ∧
      IsUnconditionalSchauderFrame 𝕜 xSeq
        (fun n ↦ (yDual n).comp T.symm.toContinuousLinearMap) :=
  ⟨fun x ↦ by simpa [Function.comp_def, map_smul] using
      (hT x).map T.symm.toLinearMap T.symm.continuous,
    fun x ↦ by simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using hT (T.symm x)⟩

/-- Transporting a Schauder frame along a continuous linear equivalence `T : E ≃L[𝕜] F`. -/
theorem IsSchauderFrame.map_equiv {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (hf : IsSchauderFrame 𝕜 a bDual) (T : E ≃L[𝕜] F) :
    IsSchauderFrame 𝕜 (fun n ↦ T (a n)) (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) := by
  intro y
  have hfun : (fun n ↦ T (∑ k ∈ Finset.range n, bDual k (T.symm y) • a k)) =
      fun n ↦ ∑ k ∈ Finset.range n, ((bDual k).comp T.symm.toContinuousLinearMap) y • T (a k) := by
    ext n; simp [map_sum, map_smul]
  simpa only [Function.comp_def, hfun, ContinuousLinearEquiv.apply_symm_apply] using
    (T.continuous.tendsto (T.symm y)).comp (hf (T.symm y))

/-- Transporting an unconditional Schauder frame along a continuous linear equivalence. -/
theorem IsUnconditionalSchauderFrame.map_equiv {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}
    (hf : IsUnconditionalSchauderFrame 𝕜 a bDual) (T : E ≃L[𝕜] F) :
    IsUnconditionalSchauderFrame 𝕜 (fun n ↦ T (a n))
      (fun n ↦ (bDual n).comp T.symm.toContinuousLinearMap) := fun y ↦ by
  simpa [Function.comp_def, map_smul] using (hf (T.symm y)).map T.toLinearMap T.continuous

end FrameTransport

section SeparableSubspace

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every separable closed submodule `V` of `E` (including `V = ⊥`) admits a sequence in `V` whose
closed linear span equals `V`. -/
theorem exists_seq_topologicalClosure_span_eq (V : Submodule 𝕜 E) (hV : IsClosed (V : Set E))
    [SeparableSpace V] :
    ∃ c : ℕ → E, (∀ n, c n ∈ V) ∧ (Submodule.span 𝕜 (Set.range c)).topologicalClosure = V := by
  have : Nonempty V := ⟨⟨0, V.zero_mem⟩⟩
  refine ⟨fun n ↦ (denseSeq V n : E), fun n ↦ (denseSeq V n).property, le_antisymm
    (Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun n ↦ (denseSeq V n).property)) hV) ?_⟩
  intro x hx
  have hmem : (⟨x, hx⟩ : V) ∈ closure (Set.range (denseSeq V)) :=
    (denseRange_denseSeq V).closure_eq.symm ▸ Set.mem_univ _
  have hxcl := image_closure_subset_closure_image continuous_subtypeVal ⟨⟨x, hx⟩, hmem, rfl⟩
  rw [← Set.range_comp] at hxcl
  exact closure_mono Submodule.subset_span hxcl

/-- Scaling a family of vectors on an index subset `I` by nonzero scalars preserves its closed
linear span. -/
theorem topologicalClosure_span_smul_image_eq {ι : Type*} (I : Set ι) {t : ι → 𝕜}
    (ht : ∀ i ∈ I, t i ≠ 0) (c : ι → E) :
    (Submodule.span 𝕜 ((fun i ↦ t i • c i) '' I)).topologicalClosure =
      (Submodule.span 𝕜 (c '' I)).topologicalClosure := by
  refine congrArg Submodule.topologicalClosure (le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_le.mpr ?_))
  · rintro _ ⟨i, hi, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    have hsmul := Submodule.smul_mem _ (t i)⁻¹
      (Submodule.subset_span (R := 𝕜) ⟨i, hi, rfl⟩ :
        t i • c i ∈ Submodule.span 𝕜 ((fun j ↦ t j • c j) '' I))
    simpa [inv_smul_smul₀ (ht i hi)] using hsmul

/-- Scaling a sequence of vectors by nonzero scalars preserves its closed linear span. -/
theorem topologicalClosure_span_smul_eq {t : ℕ → 𝕜} (ht : ∀ n, t n ≠ 0) (c : ℕ → E) :
    (Submodule.span 𝕜 (Set.range fun n ↦ t n • c n)).topologicalClosure =
      (Submodule.span 𝕜 (Set.range c)).topologicalClosure := by
  simpa [Set.image_univ] using
    topologicalClosure_span_smul_image_eq (Set.univ : Set ℕ) (fun n _ ↦ ht n) c

end SeparableSubspace

section Splicing

/-- Splice two sequences `u v : ℕ → α` along a subset `I : Set ℕ` by placing `u` in order on `I`
and `v` in order on `Iᶜ`. -/
noncomputable def spliceSeq {α : Type*} (I : Set ℕ) (u v : ℕ → α) (n : ℕ) : α := by
  classical exact if n ∈ I then u (Nat.count (· ∈ I) n) else v (Nat.count (· ∉ I) n)

lemma spliceSeq_def {α : Type*} (I : Set ℕ) [DecidablePred (· ∈ I)] (u v : ℕ → α) (n : ℕ) :
    spliceSeq I u v n =
      if n ∈ I then u (Nat.count (· ∈ I) n) else v (Nat.count (· ∉ I) n) := by
  classical
  unfold spliceSeq
  split_ifs <;> congr 2

lemma spliceSeq_of_mem {α : Type*} {I : Set ℕ} [DecidablePred (· ∈ I)] (u v : ℕ → α)
    {n : ℕ} (hn : n ∈ I) : spliceSeq I u v n = u (Nat.count (· ∈ I) n) := by
  rw [spliceSeq_def, ite_eq_left hn]

lemma spliceSeq_of_notMem {α : Type*} {I : Set ℕ} [DecidablePred (· ∈ I)] (u v : ℕ → α)
    {n : ℕ} (hn : n ∉ I) : spliceSeq I u v n = v (Nat.count (· ∉ I) n) := by
  rw [spliceSeq_def, ite_eq_right hn]

/-- Evaluating `spliceSeq I u v` at the `j`-th element of an infinite set `I` yields `u j`. -/
theorem spliceSeq_nth_mem {α : Type*} {I : Set ℕ} (hI : I.Infinite) (u v : ℕ → α) (j : ℕ) :
    spliceSeq I u v (Nat.nth (· ∈ I) j) = u j := by
  classical
  have hI' : (Set.ofPred (· ∈ I)).Infinite := by simpa [Set.ofPred] using hI
  rw [spliceSeq_of_mem u v (Nat.nth_mem_of_infinite hI' j), Nat.count_nth_of_infinite hI' j]

/-- Evaluating `spliceSeq I u v` at the `j`-th element of an infinite complement `Iᶜ` gives
`v j`. -/
theorem spliceSeq_nth_compl {α : Type*} {I : Set ℕ} (hIc : Iᶜ.Infinite) (u v : ℕ → α) (j : ℕ) :
    spliceSeq I u v (Nat.nth (· ∉ I) j) = v j := by
  classical
  have hIc' : (Set.ofPred (· ∉ I)).Infinite := by simpa [Set.ofPred, Set.compl_def] using hIc
  rw [spliceSeq_of_notMem u v (Nat.nth_mem_of_infinite hIc' j), Nat.count_nth_of_infinite hIc' j]

/-- The image of an infinite set `I` under `spliceSeq I u v` is `Set.range u`. -/
theorem image_spliceSeq_eq_range {α : Type*} {I : Set ℕ} (hI : I.Infinite) (u v : ℕ → α) :
    spliceSeq I u v '' I = Set.range u := by
  classical
  have hI' : (Set.ofPred (· ∈ I)).Infinite := by simpa [Set.ofPred] using hI
  ext y; exact ⟨fun ⟨n, hn, hy⟩ ↦ ⟨Nat.count (· ∈ I) n, hy ▸ (spliceSeq_of_mem u v hn).symm⟩,
    fun ⟨j, hj⟩ ↦ ⟨Nat.nth (· ∈ I) j, Nat.nth_mem_of_infinite hI' j,
      hj ▸ spliceSeq_nth_mem hI u v j⟩⟩

/-- The image of an infinite complement `Iᶜ` under `spliceSeq I u v` is `Set.range v`. -/
theorem image_spliceSeq_compl_eq_range {α : Type*} {I : Set ℕ} (hIc : Iᶜ.Infinite) (u v : ℕ → α) :
    spliceSeq I u v '' Iᶜ = Set.range v := by
  classical
  have hIc' : (Set.ofPred (· ∉ I)).Infinite := by simpa [Set.ofPred, Set.compl_def] using hIc
  ext y; exact ⟨fun ⟨n, hn, hy⟩ ↦ ⟨Nat.count (· ∉ I) n, hy ▸ (spliceSeq_of_notMem u v hn).symm⟩,
    fun ⟨j, hj⟩ ↦ ⟨Nat.nth (· ∉ I) j, Nat.nth_mem_of_infinite hIc' j,
      hj ▸ spliceSeq_nth_compl hIc u v j⟩⟩

/-- Summing a zero-left spliced sequence over `Finset.range N` reduces to summing `f` over
`Finset.range (Nat.count (· ∉ I) N)`. -/
theorem sum_range_spliceSeq {M : Type*} [AddCommMonoid M] (I : Set ℕ) [DecidablePred (· ∈ I)]
    (f : ℕ → M) (N : ℕ) :
    ∑ k ∈ Finset.range N, (if k ∈ I then (0 : M) else f (Nat.count (· ∉ I) k)) =
      ∑ j ∈ Finset.range (Nat.count (· ∉ I) N), f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.count_succ]
    by_cases hN : N ∈ I <;> simp [hN, Finset.sum_range_succ]

/-- The counting function `Nat.count (· ∈ s)` of an infinite subset `s ⊆ ℕ` tends to `∞`. -/
theorem tendsto_count_atTop_of_infinite {s : Set ℕ} [DecidablePred (· ∈ s)] (hs : s.Infinite) :
    Tendsto (Nat.count (· ∈ s)) atTop atTop := by
  have hs' : (Set.ofPred (· ∈ s)).Infinite := by simpa [Set.ofPred] using hs
  exact tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.nth (· ∈ s) b, fun n hn ↦
    (Nat.count_nth_of_infinite hs' b).symm.trans_le (Nat.count_monotone (· ∈ s) hn)⟩

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Splicing zeros into the primal sequence and arbitrary functionals `dDual` into the dual
sequence on a coinfinite set `I ⊆ ℕ` preserves `IsSchauderFrame`. -/
theorem IsSchauderFrame.splice_zero_left {I : Set ℕ} (hIc : Iᶜ.Infinite) {a : ℕ → E}
    {bDual : ℕ → StrongDual 𝕜 E} (hf : IsSchauderFrame 𝕜 a bDual)
    (dDual : ℕ → StrongDual 𝕜 E) :
    IsSchauderFrame 𝕜 (spliceSeq I (fun _ ↦ (0 : E)) a) (spliceSeq I dDual bDual) := by
  classical
  intro x
  have hterm : ∀ k : ℕ, spliceSeq I dDual bDual k x • spliceSeq I (fun _ ↦ (0 : E)) a k =
      if k ∈ I then (0 : E) else bDual (Nat.count (· ∉ I) k) x • a (Nat.count (· ∉ I) k) :=
    fun k ↦ by by_cases hk : k ∈ I <;> simp [spliceSeq_of_mem, spliceSeq_of_notMem, hk]
  have hsum : (fun N ↦ ∑ k ∈ Finset.range N,
      spliceSeq I dDual bDual k x • spliceSeq I (fun _ ↦ (0 : E)) a k) =
      fun N ↦ ∑ j ∈ Finset.range (Nat.count (· ∉ I) N), bDual j x • a j := by
    ext N; simp_rw [hterm]; exact sum_range_spliceSeq I (fun j ↦ bDual j x • a j) N
  rw [hsum]; exact (hf x).comp (by convert tendsto_count_atTop_of_infinite hIc using 1)

/-- Splicing zeros into the primal sequence and arbitrary functionals `dDual` into the dual
sequence on a coinfinite set `I ⊆ ℕ` preserves `IsUnconditionalSchauderFrame`. -/
theorem IsUnconditionalSchauderFrame.splice_zero_left {I : Set ℕ} (hIc : Iᶜ.Infinite) {a : ℕ → E}
    {bDual : ℕ → StrongDual 𝕜 E} (hf : IsUnconditionalSchauderFrame 𝕜 a bDual)
    (dDual : ℕ → StrongDual 𝕜 E) :
    IsUnconditionalSchauderFrame 𝕜 (spliceSeq I (fun _ ↦ (0 : E)) a) (spliceSeq I dDual bDual) := by
  classical
  intro x
  have hIc' : (Set.ofPred (· ∉ I)).Infinite := by simpa [Set.ofPred, Set.compl_def] using hIc
  have hzero : ∀ k ∉ Set.range (Nat.nth (· ∉ I)),
      spliceSeq I dDual bDual k x • spliceSeq I (fun _ ↦ (0 : E)) a k = 0 := fun k hk ↦ by
    rw [Nat.range_nth_of_infinite hIc'] at hk
    have hkI : k ∈ I := not_not.mp (by simpa [Set.mem_ofPred_eq] using hk)
    simp [spliceSeq_of_mem, hkI]
  rw [← (Nat.nth_strictMono hIc').injective.hasSum_iff hzero]
  have hcomp : ((fun k ↦ spliceSeq I dDual bDual k x • spliceSeq I (fun _ ↦ (0 : E)) a k) ∘
      Nat.nth (· ∉ I)) = fun j ↦ bDual j x • a j := by ext j; simp [spliceSeq_nth_compl hIc]
  rw [hcomp]; exact hf x

end Splicing

section SmallScalar

/-- Over any nontrivially normed field `𝕜`, every `r > 0` admits a nonzero scalar with `‖t‖ ≤ r`. -/
theorem exists_ne_zero_norm_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] {r : ℝ} (hr : 0 < r) :
    ∃ t : 𝕜, t ≠ 0 ∧ ‖t‖ ≤ r := by
  obtain ⟨t, ht0, htr⟩ := NormedField.exists_norm_lt 𝕜 hr
  exact ⟨t, norm_pos_iff.mp ht0, htr.le⟩

end SmallScalar

section Witnesses

/-- Positive witness: canonical coordinate vectors and evaluation functionals form an unconditional
Schauder frame of `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem isUnconditionalSchauderFrame_lp_two (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    IsUnconditionalSchauderFrame 𝕜 (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n) := fun x ↦ by
  simpa only [lp.evalCLM_apply, ← lp.single_smul, smul_eq_mul, mul_one] using
    lp.hasSum_single (p := 2) (by norm_num) x

/-- Positive witness: canonical coordinate frame on `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem isSchauderFrame_lp_two (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    IsSchauderFrame 𝕜 (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n) :=
  (isUnconditionalSchauderFrame_lp_two 𝕜).isSchauderFrame

/-- The Schauder frame constant of the canonical coordinate frame on `lp (fun _ : ℕ ↦ 𝕜) 2` is
`1`. -/
theorem schauderFrameConst_lp_two (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    schauderFrameConst 𝕜 (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n) = 1 := by
  set a : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦ lp.single 2 n (1 : 𝕜)
  set bDual : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    fun n ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n
  have hle : ∀ n : ℕ, ‖schauderFramePartialSum 𝕜 a bDual n‖ ≤ 1 := fun n ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; refine lp.norm_mono (by norm_num) fun i ↦ ?_
      have hcoord : (schauderFramePartialSum 𝕜 a bDual n x) i = if i < n then x i else 0 := by
        rw [schauderFramePartialSum_apply, FunLike.coe_sum, Finset.sum_apply]
        by_cases hi : i < n
        · rw [Finset.sum_eq_single i]
          · simp [a, bDual, lp.evalCLM_apply, hi]
          · intro k _ hki; simp [a, bDual, hki]
          · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
        · simp only [ite_eq_right hi]
          exact Finset.sum_eq_zero fun k hk ↦ by
            have hki : i ≠ k := fun heq ↦ hi (heq ▸ Finset.mem_range.mp hk); simp [a, bDual, hki]
      rw [hcoord]; split_ifs <;> simp
  refine le_antisymm (ciSup_le hle) ?_
  have hev : schauderFramePartialSum 𝕜 a bDual 1 (a 0) = a 0 := by
    simp [schauderFramePartialSum_apply, a, bDual, lp.evalCLM_apply]
  have h1 : (1 : ℝ) ≤ ‖schauderFramePartialSum 𝕜 a bDual 1‖ := by
    simpa [hev, a, lp.norm_single] using
      ContinuousLinearMap.le_opNorm (schauderFramePartialSum 𝕜 a bDual 1) (a 0)
  exact h1.trans (opNorm_schauderFramePartialSum_le_const ⟨1, Set.forall_mem_range.mpr hle⟩ 1)

/-- Positive finite-dimensional witness on `EuclideanSpace 𝕜 (Fin 2)` (unconditional). -/
theorem isUnconditionalSchauderFrame_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    IsUnconditionalSchauderFrame 𝕜
      (fun n : ℕ ↦ if h : n < 2 then PiLp.single (2 : ℝ≥0∞) (⟨n, h⟩ : Fin 2) (1 : 𝕜) else 0)
      (fun n : ℕ ↦ if h : n < 2 then PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ 𝕜) ⟨n, h⟩ else
        (0 : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) := by
  let a : ℕ → EuclideanSpace 𝕜 (Fin 2) := fun n ↦
    if h : n < 2 then PiLp.single (2 : ℝ≥0∞) (⟨n, h⟩ : Fin 2) (1 : 𝕜) else 0
  let bDual : ℕ → StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := fun n ↦
    if h : n < 2 then PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ 𝕜) ⟨n, h⟩ else 0
  intro x
  have hsum : HasSum (fun n ↦ bDual n x • a n) (∑ k ∈ Finset.range 2, bDual k x • a k) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      have hge : ¬ n < 2 := by simpa [Finset.mem_range] using hn
      simp only [a, bDual, dite_eq_right hge, smul_zero]
  have heq : (∑ k ∈ Finset.range 2, bDual k x • a k) = x := by
    ext i; fin_cases i <;> simp [a, bDual, Finset.sum_range_succ]
  simpa only [heq] using hsum

/-- Positive finite-dimensional witness on `EuclideanSpace 𝕜 (Fin 2)`. -/
theorem isSchauderFrame_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    IsSchauderFrame 𝕜
      (fun n : ℕ ↦ if h : n < 2 then PiLp.single (2 : ℝ≥0∞) (⟨n, h⟩ : Fin 2) (1 : 𝕜) else 0)
      (fun n : ℕ ↦ if h : n < 2 then PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ 𝕜) ⟨n, h⟩ else
        (0 : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) :=
  (isUnconditionalSchauderFrame_euclideanSpace_fin_two 𝕜).isSchauderFrame

/-- Negative witness: the zero pair is never a Schauder frame on a nontrivial normed space. -/
theorem not_isSchauderFrame_zero (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] :
    ¬ IsSchauderFrame 𝕜 (0 : ℕ → E) (0 : ℕ → StrongDual 𝕜 E) := by
  intro hf; obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact hx (tendsto_nhds_unique (by simpa using hf x : Tendsto (fun _ : ℕ ↦ (0 : E)) atTop (𝓝 x))
    tendsto_const_nhds)

/-- Negative witness: shifting the canonical coordinate frame of `lp (fun _ : ℕ ↦ 𝕜) 2` by one
index omits `lp.single 2 0 1`. -/
theorem not_isSchauderFrame_lp_two_shift (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ¬ IsSchauderFrame 𝕜 (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n + 1) (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n + 1)) := by
  intro hf
  let x : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 0 (1 : 𝕜)
  have hzero : ∀ n : ℕ, ∑ k ∈ Finset.range n,
      (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (k + 1) x) •
        lp.single (E := fun _ : ℕ ↦ 𝕜) (2 : ℝ≥0∞) (k + 1) (1 : 𝕜) = 0 := fun n ↦
    Finset.sum_eq_zero fun k _ ↦ by
      have hxk : lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (k + 1) x = 0 := by simp [x, lp.evalCLM_apply]
      simp [hxk]
  have hx0 : x = 0 := tendsto_nhds_unique (by simpa only [hzero] using hf x) tendsto_const_nhds
  have h01 : (1 : 𝕜) = 0 := by
    simpa [x] using congrArg (fun v : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ v 0) hx0
  exact one_ne_zero h01

/-- Positive nontrivial witness for `AreIsoEquivalentSeq` on `ℝ`. -/
theorem areIsoEquivalentSeq_const_two_one_real :
    AreIsoEquivalentSeq ℝ (fun _ : ℕ ↦ (2 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) :=
  ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero), fun _ ↦ by
    simp [Units.smul_def]⟩

/-- Negative witness for `AreIsoEquivalentSeq` on `ℝ`. -/
theorem not_areIsoEquivalentSeq_zero_one_real :
    ¬ AreIsoEquivalentSeq ℝ (fun _ : ℕ ↦ (0 : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) := by
  rintro ⟨T, hT⟩; exact one_ne_zero (T.injective (by simp [(hT 0).symm]))

/-- Positive nontrivial witness for `AreIsoEquivalentDualSeq` on `ℝ`. -/
theorem areIsoEquivalentDualSeq_two_id_real :
    AreIsoEquivalentDualSeq ℝ (fun _ : ℕ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ) :=
  ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero), fun _ ↦
    ContinuousLinearMap.ext fun _ ↦ by simp [Units.smul_def]⟩

/-- Negative witness for `AreIsoEquivalentDualSeq` on `ℝ`. -/
theorem not_areIsoEquivalentDualSeq_zero_id_real :
    ¬ AreIsoEquivalentDualSeq ℝ (fun _ : ℕ ↦ (0 : StrongDual ℝ ℝ))
      (fun _ : ℕ ↦ ContinuousLinearMap.id ℝ ℝ) := by
  rintro ⟨T, hT⟩
  have h0 := congrArg (fun f : StrongDual ℝ ℝ ↦ f (T.symm 1)) (hT 0)
  simp at h0

end Witnesses

end NormedSpace
