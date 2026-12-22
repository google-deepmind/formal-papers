module

public import TauCeti.Analysis.Normed.Module.Bases.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Classical Sequence Spaces, Infinite Matrices, and the Banach Space `c`

This module develops classical sequence spaces, $\beta$-duals, infinite matrix transformations,
lower-triangular and triangle matrices with Wilansky's unique triangular inverse, and the Banach
space `ConvergentSeq 𝕜` ($c$) of convergent scalar sequences, reusing `TauCeti`'s canonical
`C₀(ℕ, 𝕜)` (`ZeroAtInftyContinuousMap ℕ 𝕜`), its unconditional Schauder basis
`ZeroAtInftyContinuousMap.unconditionalBasis`, its isometric dual
`ZeroAtInftyContinuousMap.dualEquiv`, and Mathlib's `lp` spaces (`ℓ^∞`, `ℓ^1`).

## Main declarations

* **Classical sequence predicates and primitives**: `SequenceSpace.constOneSeq`,
  `SequenceSpace.unitSeq`, `SequenceSpace.seqSection`, `SequenceSpace.supSeqNorm`,
  `SequenceSpace.MemFinSeq` ($\phi$), `SequenceSpace.MemC0Seq` ($c_0$),
  `SequenceSpace.MemConvergentSeq` ($c$), `SequenceSpace.MemLInftySeq` ($\ell_\infty$),
  `SequenceSpace.MemCSSeq` ($cs$), `SequenceSpace.MemL1Seq` ($\ell_1$), and
  `SequenceSpace.seriesLim`, with the inclusion chain
  $\phi \subset \ell_1 \subset cs \subset c_0 \subset c \subset \ell_\infty$ and separation
  witnesses.
* **$\beta$-duals and infinite matrices**: `SequenceSpace.betaDual`,
  `SequenceSpace.matrixTransform`, `SequenceSpace.MemMatrixClass`, and
  `SequenceSpace.matrixDomain`.
* **Lower-triangular and triangle matrices**: `SequenceSpace.IsLowerTriangularMatrix`,
  `SequenceSpace.IsTriangleMatrix`, `SequenceSpace.idMatrix`, `SequenceSpace.triMatrixMul`,
  `SequenceSpace.triMatrixInv`, `SequenceSpace.existsUnique_triangle_inverse` (Wilansky's unique
  triangular inverse), and `SequenceSpace.IsLowerTriangularMatrix.matrixDomain_triMatrixMul`.
* **Banach sequence spaces**: `SequenceSpace.range_coeLinearMap_c0`,
  `SequenceSpace.c0SchauderBasis`, `SequenceSpace.c0PrefixProjCLM`,
  `SequenceSpace.norm_id_sub_c0PrefixProjCLM`, `SequenceSpace.range_coeLinearMap_lp_infty`,
  `SequenceSpace.range_coeLinearMap_lp_one`, `SequenceSpace.ConvergentSeq`,
  `SequenceSpace.isClosed_convergentSeq`, `SequenceSpace.instCompleteSpaceConvergentSeq`,
  `SequenceSpace.cToSeqLM`, `SequenceSpace.cLimCLM`, `SequenceSpace.cConstOne`,
  `SequenceSpace.cSingle`, `SequenceSpace.c0ToConvergentSeqLI`, `SequenceSpace.cSchauderBasis`,
  `SequenceSpace.norm_id_sub_cSchauderBasis_proj_succ`,
  `SequenceSpace.norm_convergentSeq_strongDual_eq`, and `SequenceSpace.finSeqSubmodule`.
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty ComplexConjugate

namespace SequenceSpace

/-! ### Section 1: Sequence primitives and classical sequence sets -/

section Primitives

variable {𝕜 : Type*}

/-- The constant sequence `e = (1, 1, 1, …)`. -/
def constOneSeq [One 𝕜] : ℕ → 𝕜 := fun _ ↦ 1

theorem constOneSeq_def [One 𝕜] : (constOneSeq : ℕ → 𝕜) = fun _ ↦ 1 := (rfl)

@[simp]
theorem constOneSeq_apply [One 𝕜] (n : ℕ) : (constOneSeq : ℕ → 𝕜) n = 1 := (rfl)

/-- The `n`-th standard unit coordinate sequence `e⁽ⁿ⁾`. -/
def unitSeq [Zero 𝕜] [One 𝕜] (n : ℕ) : ℕ → 𝕜 := Pi.single n 1

theorem unitSeq_def [Zero 𝕜] [One 𝕜] (n : ℕ) : (unitSeq n : ℕ → 𝕜) = Pi.single n 1 := (rfl)

theorem unitSeq_apply [Zero 𝕜] [One 𝕜] (n k : ℕ) :
    (unitSeq n : ℕ → 𝕜) k = if k = n then 1 else 0 :=
  Pi.single_apply n (1 : 𝕜) k

@[simp]
theorem unitSeq_self [Zero 𝕜] [One 𝕜] (n : ℕ) : (unitSeq n : ℕ → 𝕜) n = 1 := by simp [unitSeq]

@[simp]
theorem unitSeq_ne [Zero 𝕜] [One 𝕜] {n k : ℕ} (h : k ≠ n) : (unitSeq n : ℕ → 𝕜) k = 0 := by
  simp [unitSeq, h]

/-- The `n`-th section of a sequence `x`, retaining coordinates `k ≤ n` and zeroing `k > n`. -/
def seqSection [Zero 𝕜] (x : ℕ → 𝕜) (n : ℕ) : ℕ → 𝕜 := fun k ↦ if k ≤ n then x k else 0

theorem seqSection_def [Zero 𝕜] (x : ℕ → 𝕜) (n : ℕ) :
    seqSection x n = fun k ↦ if k ≤ n then x k else 0 := (rfl)

theorem seqSection_apply [Zero 𝕜] (x : ℕ → 𝕜) (n k : ℕ) :
    seqSection x n k = if k ≤ n then x k else 0 := (rfl)

@[simp]
theorem seqSection_apply_of_le [Zero 𝕜] (x : ℕ → 𝕜) {n k : ℕ} (h : k ≤ n) :
    seqSection x n k = x k := by simp [seqSection, h]

@[simp]
theorem seqSection_apply_of_gt [Zero 𝕜] (x : ℕ → 𝕜) {n k : ℕ} (h : n < k) :
    seqSection x n k = 0 := by simp [seqSection, not_le.mpr h]

/-- The supremum norm `sup_k ‖x k‖` of a sequence (defaulting to `0` on unbounded sequences via
`Real.sSup`). -/
noncomputable def supSeqNorm [Norm 𝕜] (x : ℕ → 𝕜) : ℝ := sSup (Set.range fun k ↦ ‖x k‖)

theorem supSeqNorm_def [Norm 𝕜] (x : ℕ → 𝕜) :
    supSeqNorm x = sSup (Set.range fun k ↦ ‖x k‖) := (rfl)

/-- Membership in `φ`: sequences with finite support. -/
def MemFinSeq [Zero 𝕜] (x : ℕ → 𝕜) : Prop := (Function.support x).Finite

theorem memFinSeq_def [Zero 𝕜] (x : ℕ → 𝕜) : MemFinSeq x ↔ (Function.support x).Finite := Iff.rfl

/-- Membership in `c₀`: sequences converging to `0`. -/
def MemC0Seq [TopologicalSpace 𝕜] [Zero 𝕜] (x : ℕ → 𝕜) : Prop := Tendsto x atTop (𝓝 0)

theorem memC0Seq_def [TopologicalSpace 𝕜] [Zero 𝕜] (x : ℕ → 𝕜) :
    MemC0Seq x ↔ Tendsto x atTop (𝓝 0) := Iff.rfl

/-- Membership in `c`: convergent sequences. -/
def MemConvergentSeq [TopologicalSpace 𝕜] (x : ℕ → 𝕜) : Prop := ∃ l : 𝕜, Tendsto x atTop (𝓝 l)

theorem memConvergentSeq_def [TopologicalSpace 𝕜] (x : ℕ → 𝕜) :
    MemConvergentSeq x ↔ ∃ l : 𝕜, Tendsto x atTop (𝓝 l) := Iff.rfl

/-- Membership in `ℓ_∞`: sequences with bounded coordinate norms. -/
def MemLInftySeq [Norm 𝕜] (x : ℕ → 𝕜) : Prop := BddAbove (Set.range fun k ↦ ‖x k‖)

theorem memLInftySeq_def [Norm 𝕜] (x : ℕ → 𝕜) :
    MemLInftySeq x ↔ BddAbove (Set.range fun k ↦ ‖x k‖) := Iff.rfl

/-- Membership in `cs`: sequences whose partial sums converge (conditional series convergence). -/
def MemCSSeq [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] (x : ℕ → 𝕜) : Prop :=
  ∃ s : 𝕜, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), x k) atTop (𝓝 s)

theorem memCSSeq_def [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] (x : ℕ → 𝕜) :
    MemCSSeq x ↔ ∃ s : 𝕜, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), x k) atTop (𝓝 s) := Iff.rfl

/-- Membership in `ℓ_1`: absolutely summable sequences. -/
def MemL1Seq [Norm 𝕜] (x : ℕ → 𝕜) : Prop := Summable fun k ↦ ‖x k‖

theorem memL1Seq_def [Norm 𝕜] (x : ℕ → 𝕜) : MemL1Seq x ↔ Summable fun k ↦ ‖x k‖ := Iff.rfl

/-- The conditional series limit `lim_{n → ∞} ∑_{k = 0}^n x k`. -/
noncomputable def seriesLim [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] (x : ℕ → 𝕜) : 𝕜 :=
  limUnder atTop fun n ↦ ∑ k ∈ Finset.range (n + 1), x k

theorem seriesLim_def [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] (x : ℕ → 𝕜) :
    seriesLim x = limUnder atTop fun n ↦ ∑ k ∈ Finset.range (n + 1), x k := (rfl)

end Primitives

section SupSeqNorm

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]

/-- The supremum sequence norm is always nonnegative. -/
theorem supSeqNorm_nonneg (x : ℕ → 𝕜) : 0 ≤ supSeqNorm x :=
  Real.sSup_nonneg <| Set.forall_mem_range.2 fun k ↦ norm_nonneg (x k)

/-- Every coordinate norm of a bounded sequence is at most its supremum norm. -/
theorem norm_apply_le_supSeqNorm {x : ℕ → 𝕜} (hx : MemLInftySeq x) (k : ℕ) :
    ‖x k‖ ≤ supSeqNorm x :=
  le_csSup hx ⟨k, rfl⟩

/-- A uniform coordinate norm bound yields an upper bound on `supSeqNorm`. -/
theorem supSeqNorm_le {x : ℕ → 𝕜} {C : ℝ} (hx : ∀ k, ‖x k‖ ≤ C) : supSeqNorm x ≤ C :=
  csSup_le (Set.range_nonempty _) <| Set.forall_mem_range.2 hx

/-- On `C₀(ℕ, 𝕜)`, `supSeqNorm` agrees with the sup norm. -/
@[simp]
theorem supSeqNorm_coe_zeroAtInfty (x : C₀(ℕ, 𝕜)) : supSeqNorm (x : ℕ → 𝕜) = ‖x‖ := by
  rw [ZeroAtInftyContinuousMap.norm_eq_iSup_norm, supSeqNorm, iSup]

end SupSeqNorm

/-- On `lp (fun _ : ℕ ↦ 𝕜) ∞`, `supSeqNorm` agrees with the `ℓ^∞` norm. -/
@[simp]
theorem supSeqNorm_coe_lp {𝕜 : Type*} [NormedAddCommGroup 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    supSeqNorm (x : ℕ → 𝕜) = ‖x‖ := by
  rw [lp.norm_eq_ciSup, supSeqNorm, iSup]

section SeriesLim

variable {𝕜 : Type*}

/-- The partial sums of a `cs` sequence converge to its `seriesLim`. -/
theorem MemCSSeq.tendsto_sum_seriesLim [AddCommMonoid 𝕜] [TopologicalSpace 𝕜]
    {x : ℕ → 𝕜} (hx : MemCSSeq x) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), x k) atTop (𝓝 (seriesLim x)) :=
  tendsto_nhds_limUnder hx

/-- If the partial sums of `x` converge to `s`, then `seriesLim x = s`. -/
theorem seriesLim_eq_of_tendsto [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    {x : ℕ → 𝕜} {s : 𝕜}
    (h : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), x k) atTop (𝓝 s)) :
    seriesLim x = s :=
  h.limUnder_eq

/-- For a summable sequence, `seriesLim` agrees with the unconditional `tsum`. -/
theorem seriesLim_eq_tsum_of_summable [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    {x : ℕ → 𝕜} (hx : Summable x) : seriesLim x = ∑' k, x k :=
  seriesLim_eq_of_tendsto <| hx.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- `seriesLim` is additive on `cs`. -/
theorem seriesLim_add [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [T2Space 𝕜]
    {x y : ℕ → 𝕜} (hx : MemCSSeq x) (hy : MemCSSeq y) :
    seriesLim (x + y) = seriesLim x + seriesLim y :=
  seriesLim_eq_of_tendsto <| by
    simpa only [Finset.sum_add_distrib, Pi.add_apply] using
      hx.tendsto_sum_seriesLim.add hy.tendsto_sum_seriesLim

/-- `seriesLim` commutes with continuous distributive scalar multiplication on `cs`. -/
theorem seriesLim_smul {R : Type*} [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    [DistribSMul R 𝕜] [ContinuousConstSMul R 𝕜] (c : R) {x : ℕ → 𝕜} (hx : MemCSSeq x) :
    seriesLim (c • x) = c • seriesLim x :=
  seriesLim_eq_of_tendsto <| by
    simpa only [Finset.smul_sum, Pi.smul_apply] using hx.tendsto_sum_seriesLim.const_smul c

/-- `seriesLim` commutes with negation on `cs`. -/
theorem seriesLim_neg [AddCommGroup 𝕜] [TopologicalSpace 𝕜] [ContinuousNeg 𝕜] [T2Space 𝕜]
    {x : ℕ → 𝕜} (hx : MemCSSeq x) : seriesLim (-x) = -seriesLim x :=
  seriesLim_eq_of_tendsto <| by
    simpa only [Finset.sum_neg_distrib, Pi.neg_apply] using hx.tendsto_sum_seriesLim.neg

/-- `seriesLim` is subtractive on `cs`. -/
theorem seriesLim_sub [AddCommGroup 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜] [T2Space 𝕜]
    {x y : ℕ → 𝕜} (hx : MemCSSeq x) (hy : MemCSSeq y) :
    seriesLim (x - y) = seriesLim x - seriesLim y :=
  seriesLim_eq_of_tendsto <| by
    simpa only [Finset.sum_sub_distrib, Pi.sub_apply] using
      hx.tendsto_sum_seriesLim.sub hy.tendsto_sum_seriesLim

private theorem tendsto_sum_of_eventually_zero [AddCommMonoid 𝕜] [TopologicalSpace 𝕜]
    {x : ℕ → 𝕜} {N : ℕ} (hN : ∀ k > N, x k = 0) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), x k) atTop
      (𝓝 (∑ k ∈ Finset.range (N + 1), x k)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hn 1)) fun k _ hk ↦ ?_
  exact hN k (by simp only [Finset.mem_range, not_lt] at hk; omega)

/-- A sequence vanishing beyond index `N` belongs to `cs`. -/
theorem memCSSeq_of_eventually_zero [AddCommMonoid 𝕜] [TopologicalSpace 𝕜]
    {x : ℕ → 𝕜} {N : ℕ} (hN : ∀ k > N, x k = 0) : MemCSSeq x :=
  ⟨_, tendsto_sum_of_eventually_zero hN⟩

/-- For a sequence vanishing beyond `N`, `seriesLim` equals the finite sum up to `N`. -/
theorem seriesLim_of_eventually_zero [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    {x : ℕ → 𝕜} {N : ℕ} (hN : ∀ k > N, x k = 0) :
    seriesLim x = ∑ k ∈ Finset.range (N + 1), x k :=
  seriesLim_eq_of_tendsto (tendsto_sum_of_eventually_zero hN)

/-- Multiplying on the left by `unitSeq n` extracts the `n`-th coordinate under `seriesLim`. -/
@[simp]
theorem seriesLim_unitSeq_mul [Semiring 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    (n : ℕ) (x : ℕ → 𝕜) : seriesLim (fun k ↦ unitSeq n k * x k) = x n := by
  rw [seriesLim_of_eventually_zero (N := n) (fun k hk ↦ by simp [unitSeq_ne hk.ne']),
    Finset.sum_eq_single n]
  · simp
  · intro k _ hkn; simp [unitSeq_ne hkn]
  · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim

/-- Multiplying on the right by `unitSeq n` extracts the `n`-th coordinate under `seriesLim`. -/
@[simp]
theorem seriesLim_mul_unitSeq [Semiring 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    (x : ℕ → 𝕜) (n : ℕ) : seriesLim (fun k ↦ x k * unitSeq n k) = x n := by
  rw [seriesLim_of_eventually_zero (N := n) (fun k hk ↦ by simp [unitSeq_ne hk.ne']),
    Finset.sum_eq_single n]
  · simp
  · intro k _ hkn; simp [unitSeq_ne hkn]
  · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim

/-- `cs` is closed under pointwise addition. -/
theorem MemCSSeq.add [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    {x y : ℕ → 𝕜} (hx : MemCSSeq x) (hy : MemCSSeq y) : MemCSSeq (x + y) := by
  obtain ⟨sx, hsx⟩ := hx
  obtain ⟨sy, hsy⟩ := hy
  exact ⟨sx + sy, by simpa only [Finset.sum_add_distrib, Pi.add_apply] using hsx.add hsy⟩

/-- `cs` is closed under continuous distributive scalar multiplication. -/
theorem MemCSSeq.smul {R : Type*} [AddCommMonoid 𝕜] [TopologicalSpace 𝕜]
    [DistribSMul R 𝕜] [ContinuousConstSMul R 𝕜] (c : R) {x : ℕ → 𝕜} (hx : MemCSSeq x) :
    MemCSSeq (c • x) := by
  obtain ⟨s, hs⟩ := hx
  exact ⟨c • s, by simpa only [Finset.smul_sum, Pi.smul_apply] using hs.const_smul c⟩

end SeriesLim

section InclusionsAndWitnesses

variable {𝕜 : Type*}

/-- Every finitely supported sequence is absolutely summable (`φ ⊆ ℓ_1`). -/
theorem MemFinSeq.memL1Seq [SeminormedAddCommGroup 𝕜] {x : ℕ → 𝕜} (hx : MemFinSeq x) :
    MemL1Seq x := by
  refine summable_of_ne_finset_zero (s := hx.toFinset) fun k hk ↦ ?_
  have hkx : x k = 0 := by by_contra hne; exact hk (hx.mem_toFinset.2 hne)
  simp [hkx]

/-- Every absolutely summable sequence in a complete normed group is in `cs` (`ℓ_1 ⊆ cs`). -/
theorem MemL1Seq.memCSSeq [NormedAddCommGroup 𝕜] [CompleteSpace 𝕜] {x : ℕ → 𝕜} (hx : MemL1Seq x) :
    MemCSSeq x :=
  ⟨∑' k, x k, hx.of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)⟩

/-- The general term of a convergent series tends to zero (`cs ⊆ c_0`). -/
theorem MemCSSeq.memC0Seq [AddCommGroup 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
    {x : ℕ → 𝕜} (hx : MemCSSeq x) : MemC0Seq x := by
  obtain ⟨s, hs⟩ := hx
  rw [MemC0Seq, ← tendsto_add_atTop_iff_nat 1]
  have hsub := (hs.comp (tendsto_add_atTop_nat 1)).sub hs
  rw [sub_self] at hsub
  exact hsub.congr fun n ↦ by simp [Finset.sum_range_succ]

/-- Every null sequence is convergent (`c_0 ⊆ c`). -/
theorem MemC0Seq.memConvergentSeq [TopologicalSpace 𝕜] [Zero 𝕜] {x : ℕ → 𝕜} (hx : MemC0Seq x) :
    MemConvergentSeq x :=
  ⟨0, hx⟩

/-- Every convergent sequence is bounded (`c ⊆ ℓ_∞`). -/
theorem MemConvergentSeq.memLInftySeq [SeminormedAddCommGroup 𝕜] {x : ℕ → 𝕜}
    (hx : MemConvergentSeq x) : MemLInftySeq x := by
  obtain ⟨l, hl⟩ := hx
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto x hl)
  exact ⟨M, Set.forall_mem_range.2 fun k ↦ hM (x k) ⟨k, rfl⟩⟩

/-- Standard unit coordinate sequences belong to `φ`. -/
theorem memFinSeq_unitSeq [Zero 𝕜] [One 𝕜] (n : ℕ) : MemFinSeq (unitSeq n : ℕ → 𝕜) :=
  (Set.finite_singleton n).subset fun _ hk ↦ by by_contra hne; exact hk (unitSeq_ne hne)

/-- The constant-one sequence is convergent (`e ∈ c`). -/
theorem memConvergentSeq_constOneSeq [TopologicalSpace 𝕜] [One 𝕜] :
    MemConvergentSeq (constOneSeq : ℕ → 𝕜) :=
  ⟨1, tendsto_const_nhds⟩

/-- The constant-one sequence is bounded (`e ∈ ℓ_∞`). -/
theorem memLInftySeq_constOneSeq [Norm 𝕜] [One 𝕜] : MemLInftySeq (constOneSeq : ℕ → 𝕜) :=
  ⟨‖(1 : 𝕜)‖, Set.forall_mem_range.2 fun _ ↦ le_rfl⟩

/-- On any nontrivial Hausdorff topological semiring, `e ∉ c_0` (`c_0 ⊊ c`). -/
theorem not_memC0Seq_constOneSeq [TopologicalSpace 𝕜] [T2Space 𝕜] [Semiring 𝕜] [Nontrivial 𝕜] :
    ¬ MemC0Seq (constOneSeq : ℕ → 𝕜) := fun h ↦
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- On any nontrivial Hausdorff topological ring, `e ∉ cs`. -/
theorem not_memCSSeq_constOneSeq [Ring 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
    [T2Space 𝕜] [Nontrivial 𝕜] : ¬ MemCSSeq (constOneSeq : ℕ → 𝕜) :=
  fun h ↦ not_memC0Seq_constOneSeq h.memC0Seq

/-- On any nontrivial normed ring, `e ∉ ℓ_1`. -/
theorem not_memL1Seq_constOneSeq [NormedRing 𝕜] [Nontrivial 𝕜] :
    ¬ MemL1Seq (constOneSeq : ℕ → 𝕜) := fun h ↦
  norm_ne_zero_iff.2 (one_ne_zero (α := 𝕜)) <|
    tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero

/-- On any nontrivial semiring, `e ∉ φ`. -/
theorem not_memFinSeq_constOneSeq [Semiring 𝕜] [Nontrivial 𝕜] :
    ¬ MemFinSeq (constOneSeq : ℕ → 𝕜) := fun h ↦ by
  have hsup : Function.support (constOneSeq : ℕ → 𝕜) = Set.univ :=
    Set.eq_univ_iff_forall.2 fun _ ↦ one_ne_zero
  rw [MemFinSeq, hsup] at h
  exact Set.infinite_univ h

/-- Over `[RCLike 𝕜]`, the natural-number sequence `n ↦ (n : 𝕜)` is unbounded (`∉ ℓ_∞`). -/
theorem not_memLInftySeq_natCast [RCLike 𝕜] : ¬ MemLInftySeq (fun n : ℕ ↦ (n : 𝕜)) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle : ‖(n : 𝕜)‖ ≤ M := hM ⟨n, rfl⟩
  rw [RCLike.norm_natCast] at hle
  linarith

end InclusionsAndWitnesses

/-! ### Section 2: β-duals, matrix transforms, matrix classes, and matrix domains -/

section BetaAndMatrix

variable {𝕜 : Type*}

section SemiringTop

variable [Semiring 𝕜] [TopologicalSpace 𝕜]

/-- The `β`-dual (multiplier dual) of a sequence set `X`: all sequences `a` such that `∑ a_k x_k`
converges conditionally for every `x ∈ X`. -/
def betaDual (X : Set (ℕ → 𝕜)) : Set (ℕ → 𝕜) :=
  {a | ∀ x ∈ X, MemCSSeq fun k ↦ a k * x k}

theorem betaDual_def (X : Set (ℕ → 𝕜)) :
    betaDual X = {a | ∀ x ∈ X, MemCSSeq fun k ↦ a k * x k} := (rfl)

@[simp]
theorem mem_betaDual_iff {X : Set (ℕ → 𝕜)} {a : ℕ → 𝕜} :
    a ∈ betaDual X ↔ ∀ x ∈ X, MemCSSeq fun k ↦ a k * x k := Iff.rfl

/-- Taking the `β`-dual is order-reversing (`X ⊆ Y → Y^β ⊆ X^β`). -/
theorem betaDual_antitone : Antitone (betaDual (𝕜 := 𝕜)) :=
  fun _ _ hXY _ ha x hx ↦ ha x (hXY hx)

/-- The infinite matrix transform `(A x)_n = lim_{N → ∞} ∑_{k = 0}^N A_{n,k} x_k`. -/
noncomputable def matrixTransform (A : ℕ → ℕ → 𝕜) (x : ℕ → 𝕜) : ℕ → 𝕜 :=
  fun n ↦ seriesLim fun k ↦ A n k * x k

theorem matrixTransform_def (A : ℕ → ℕ → 𝕜) (x : ℕ → 𝕜) :
    matrixTransform A x = fun n ↦ seriesLim fun k ↦ A n k * x k := (rfl)

@[simp]
theorem matrixTransform_apply (A : ℕ → ℕ → 𝕜) (x : ℕ → 𝕜) (n : ℕ) :
    matrixTransform A x n = seriesLim fun k ↦ A n k * x k := (rfl)

/-- Membership in the matrix class `(X, Y)`: every row of `A` lies in `X^β` and `A` maps `X` into
`Y`. -/
def MemMatrixClass (A : ℕ → ℕ → 𝕜) (X Y : Set (ℕ → 𝕜)) : Prop :=
  (∀ n, A n ∈ betaDual X) ∧ ∀ x ∈ X, matrixTransform A x ∈ Y

theorem memMatrixClass_iff {A : ℕ → ℕ → 𝕜} {X Y : Set (ℕ → 𝕜)} :
    MemMatrixClass A X Y ↔ (∀ n, A n ∈ betaDual X) ∧ ∀ x ∈ X, matrixTransform A x ∈ Y := Iff.rfl

/-- The matrix domain `X_A = {x | A x exists and A x ∈ X}`. -/
def matrixDomain (A : ℕ → ℕ → 𝕜) (X : Set (ℕ → 𝕜)) : Set (ℕ → 𝕜) :=
  {x | (∀ n, MemCSSeq fun k ↦ A n k * x k) ∧ matrixTransform A x ∈ X}

theorem matrixDomain_def (A : ℕ → ℕ → 𝕜) (X : Set (ℕ → 𝕜)) :
    matrixDomain A X = {x | (∀ n, MemCSSeq fun k ↦ A n k * x k) ∧ matrixTransform A x ∈ X} :=
  (rfl)

@[simp]
theorem mem_matrixDomain_iff {A : ℕ → ℕ → 𝕜} {X : Set (ℕ → 𝕜)} {x : ℕ → 𝕜} :
    x ∈ matrixDomain A X ↔ (∀ n, MemCSSeq fun k ↦ A n k * x k) ∧ matrixTransform A x ∈ X :=
  Iff.rfl

/-- Applying a matrix `A` to `unitSeq k` extracts its `k`-th column. -/
@[simp]
theorem matrixTransform_unitSeq [T2Space 𝕜] (A : ℕ → ℕ → 𝕜) (k : ℕ) :
    matrixTransform A (unitSeq k) = fun n ↦ A n k :=
  funext fun n ↦ seriesLim_mul_unitSeq (A n) k

/-- `matrixTransform A` is additive on sequences where every row series converges. -/
theorem matrixTransform_add [ContinuousAdd 𝕜] [T2Space 𝕜] (A : ℕ → ℕ → 𝕜) {x y : ℕ → 𝕜}
    (hx : ∀ n, MemCSSeq fun k ↦ A n k * x k) (hy : ∀ n, MemCSSeq fun k ↦ A n k * y k) :
    matrixTransform A (x + y) = matrixTransform A x + matrixTransform A y := by
  ext n
  rw [matrixTransform_apply, Pi.add_apply, matrixTransform_apply, matrixTransform_apply,
    ← seriesLim_add (hx n) (hy n)]
  exact congrArg seriesLim (funext fun k ↦ mul_add (A n k) (x k) (y k))

end SemiringTop

/-- `matrixTransform A` is homogeneous on sequences where every row series converges. -/
theorem matrixTransform_smul [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜] [T2Space 𝕜]
    (A : ℕ → ℕ → 𝕜) (c : 𝕜) {x : ℕ → 𝕜} (hx : ∀ n, MemCSSeq fun k ↦ A n k * x k) :
    matrixTransform A (c • x) = c • matrixTransform A x := by
  ext n
  rw [matrixTransform_apply, Pi.smul_apply, matrixTransform_apply, ← seriesLim_smul c (hx n)]
  exact congrArg seriesLim (funext fun k ↦ by simp [mul_left_comm])

end BetaAndMatrix

/-! ### Section 3: Lower-triangular matrices, triangle matrices, and Wilansky's inverse -/

section TriangularMatrices

variable {𝕜 : Type*}

/-- A lower-triangular infinite matrix (`T n k = 0` for all `n < k`). -/
def IsLowerTriangularMatrix [Zero 𝕜] (T : ℕ → ℕ → 𝕜) : Prop := ∀ n k, n < k → T n k = 0

theorem isLowerTriangularMatrix_def [Zero 𝕜] (T : ℕ → ℕ → 𝕜) :
    IsLowerTriangularMatrix T ↔ ∀ n k, n < k → T n k = 0 := Iff.rfl

/-- A triangle matrix: lower-triangular with all diagonal entries nonzero. -/
def IsTriangleMatrix [Zero 𝕜] (T : ℕ → ℕ → 𝕜) : Prop :=
  IsLowerTriangularMatrix T ∧ ∀ n, T n n ≠ 0

theorem isTriangleMatrix_def [Zero 𝕜] (T : ℕ → ℕ → 𝕜) :
    IsTriangleMatrix T ↔ IsLowerTriangularMatrix T ∧ ∀ n, T n n ≠ 0 := Iff.rfl

/-- The identity infinite matrix `I_{n,k} = δ_{n,k}`. -/
def idMatrix [Zero 𝕜] [One 𝕜] : ℕ → ℕ → 𝕜 := fun n k ↦ if n = k then 1 else 0

theorem idMatrix_def [Zero 𝕜] [One 𝕜] :
    (idMatrix : ℕ → ℕ → 𝕜) = fun n k ↦ if n = k then 1 else 0 := (rfl)

@[simp]
theorem idMatrix_apply [Zero 𝕜] [One 𝕜] (n k : ℕ) :
    (idMatrix : ℕ → ℕ → 𝕜) n k = if n = k then 1 else 0 := (rfl)

/-- Positive witness: the identity matrix is a triangle matrix over any nontrivial semiring. -/
theorem isTriangleMatrix_id [Semiring 𝕜] [Nontrivial 𝕜] :
    IsTriangleMatrix (idMatrix : ℕ → ℕ → 𝕜) :=
  ⟨fun _ _ h ↦ by simp [h.ne], fun _ ↦ by simp⟩

/-- Negative witness: the zero matrix is not a triangle matrix. -/
theorem not_isTriangleMatrix_zero [Zero 𝕜] : ¬ IsTriangleMatrix (0 : ℕ → ℕ → 𝕜) :=
  fun h ↦ h.2 0 rfl

section TriSemiring

variable [Semiring 𝕜]

/-- The triangular matrix product `(T * U)_{n,k} = ∑_{j = 0}^n T_{n,j} U_{j,k}`. -/
def triMatrixMul (T U : ℕ → ℕ → 𝕜) : ℕ → ℕ → 𝕜 :=
  fun n k ↦ ∑ j ∈ Finset.range (n + 1), T n j * U j k

theorem triMatrixMul_def (T U : ℕ → ℕ → 𝕜) :
    triMatrixMul T U = fun n k ↦ ∑ j ∈ Finset.range (n + 1), T n j * U j k := (rfl)

@[simp]
theorem triMatrixMul_apply (T U : ℕ → ℕ → 𝕜) (n k : ℕ) :
    triMatrixMul T U n k = ∑ j ∈ Finset.range (n + 1), T n j * U j k := (rfl)

/-- The row series of a lower-triangular matrix applied to any sequence converges (it is finite). -/
theorem IsLowerTriangularMatrix.memCSSeq_mul [TopologicalSpace 𝕜]
    {T : ℕ → ℕ → 𝕜} (hT : IsLowerTriangularMatrix T) (x : ℕ → 𝕜) (n : ℕ) :
    MemCSSeq fun k ↦ T n k * x k :=
  memCSSeq_of_eventually_zero (N := n) fun k hk ↦ by rw [hT n k hk, zero_mul]

/-- The matrix transform of a lower-triangular matrix evaluates to a finite prefix sum. -/
theorem IsLowerTriangularMatrix.matrixTransform_apply [TopologicalSpace 𝕜] [T2Space 𝕜]
    {T : ℕ → ℕ → 𝕜} (hT : IsLowerTriangularMatrix T) (x : ℕ → 𝕜) (n : ℕ) :
    matrixTransform T x n = ∑ k ∈ Finset.range (n + 1), T n k * x k :=
  seriesLim_of_eventually_zero (N := n) fun k hk ↦ by rw [hT n k hk, zero_mul]

/-- The triangular product with a lower-triangular right factor is lower-triangular. -/
theorem IsLowerTriangularMatrix.triMatrixMul {U : ℕ → ℕ → 𝕜}
    (hU : IsLowerTriangularMatrix U) (T : ℕ → ℕ → 𝕜) :
    IsLowerTriangularMatrix (SequenceSpace.triMatrixMul T U) := by
  intro n k hnk
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjk : j < k := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hnk
  rw [hU j k hjk, mul_zero]

/-- On the diagonal, the triangular product with a lower-triangular right factor multiplies
diagonals. -/
theorem IsLowerTriangularMatrix.triMatrixMul_diag {U : ℕ → ℕ → 𝕜}
    (hU : IsLowerTriangularMatrix U) (T : ℕ → ℕ → 𝕜) (n : ℕ) :
    SequenceSpace.triMatrixMul T U n n = T n n * U n n := by
  rw [triMatrixMul_apply, Finset.sum_eq_single n]
  · intro j hj hjn
    have hlt : j < n := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hjn
    rw [hU j n hlt, mul_zero]
  · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim

/-- The triangular product of two triangle matrices is a triangle matrix over a domain. -/
theorem IsTriangleMatrix.triMatrixMul [NoZeroDivisors 𝕜] {T U : ℕ → ℕ → 𝕜}
    (hT : IsTriangleMatrix T) (hU : IsTriangleMatrix U) :
    IsTriangleMatrix (SequenceSpace.triMatrixMul T U) :=
  ⟨hU.1.triMatrixMul T, fun n ↦ by
    rw [hU.1.triMatrixMul_diag T n]
    exact mul_ne_zero (hT.2 n) (hU.2 n)⟩

/-- Left identity law for `triMatrixMul`. -/
@[simp]
theorem triMatrixMul_id_left (U : ℕ → ℕ → 𝕜) : triMatrixMul idMatrix U = U := by
  ext n k
  rw [triMatrixMul_apply, Finset.sum_eq_single n]
  · simp
  · intro j _ hjn; simp [hjn.symm]
  · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim

/-- Right identity law for `triMatrixMul` on lower-triangular matrices. -/
theorem IsLowerTriangularMatrix.triMatrixMul_id_right {T : ℕ → ℕ → 𝕜}
    (hT : IsLowerTriangularMatrix T) : SequenceSpace.triMatrixMul T idMatrix = T := by
  ext n k
  rw [triMatrixMul_apply]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hk; exact (hk (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))).elim
  · rw [hT n k (not_le.1 hkn)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : j ≠ k := by have := Finset.mem_range.1 hj; omega
    simp [hne]

/-- Associativity of `triMatrixMul` when the middle matrix is lower-triangular. -/
theorem triMatrixMul_assoc {T U V : ℕ → ℕ → 𝕜} (hU : IsLowerTriangularMatrix U) :
    triMatrixMul (triMatrixMul T U) V = triMatrixMul T (triMatrixMul U V) := by
  ext n k
  simp only [triMatrixMul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hin 1))]
  · refine Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  · intro j _ hj
    have hij : i < j := by simp only [Finset.mem_range, not_lt] at hj; omega
    rw [hU i j hij, mul_zero, zero_mul]

/-- The identity matrix acts as the identity transform on all sequences. -/
@[simp]
theorem matrixTransform_idMatrix [TopologicalSpace 𝕜] [T2Space 𝕜] (x : ℕ → 𝕜) :
    matrixTransform idMatrix x = x := by
  ext n
  have hI : IsLowerTriangularMatrix (idMatrix : ℕ → ℕ → 𝕜) := fun _ _ h ↦ by simp [h.ne]
  rw [hI.matrixTransform_apply, Finset.sum_eq_single n]
  · simp
  · intro k _ hkn; simp [hkn.symm]
  · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim

/-- Composition of transforms of lower-triangular matrices equals the transform of their product. -/
theorem IsLowerTriangularMatrix.matrixTransform_comp [TopologicalSpace 𝕜] [T2Space 𝕜]
    {T U : ℕ → ℕ → 𝕜} (hT : IsLowerTriangularMatrix T) (hU : IsLowerTriangularMatrix U)
    (x : ℕ → 𝕜) :
    matrixTransform T (matrixTransform U x) =
      matrixTransform (SequenceSpace.triMatrixMul T U) x := by
  ext n
  rw [hT.matrixTransform_apply, (hU.triMatrixMul T).matrixTransform_apply]
  simp only [hU.matrixTransform_apply, triMatrixMul_apply, Finset.mul_sum, Finset.sum_mul]
  have hpad : ∀ j ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (j + 1), T n j * (U j k * x k) =
        ∑ k ∈ Finset.range (n + 1), T n j * (U j k * x k) := fun j hj ↦ by
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hjn 1)) fun k _ hk ↦ ?_
    have hjk : j < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    rw [hU j k hjk, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- Iterated matrix domains of lower-triangular matrices collapse to the domain of their product:
`(X_T)_U = X_{T U}`. -/
theorem IsLowerTriangularMatrix.matrixDomain_triMatrixMul [TopologicalSpace 𝕜] [T2Space 𝕜]
    {T U : ℕ → ℕ → 𝕜} (hT : IsLowerTriangularMatrix T) (hU : IsLowerTriangularMatrix U)
    (X : Set (ℕ → 𝕜)) :
    matrixDomain U (matrixDomain T X) = matrixDomain (SequenceSpace.triMatrixMul T U) X := by
  ext x
  simp only [mem_matrixDomain_iff, hU.memCSSeq_mul, hT.memCSSeq_mul,
    (hU.triMatrixMul T).memCSSeq_mul, forall_const, true_and, hT.matrixTransform_comp hU]

end TriSemiring

section TriInverse

variable [DivisionRing 𝕜]

/-- Recursive triangular inverse of an infinite matrix over a division ring, defined by forward
substitution on the row index `n`. -/
noncomputable def triMatrixInv (T : ℕ → ℕ → 𝕜) (n k : ℕ) : 𝕜 :=
  if n < k then 0
  else if n = k then (T n n)⁻¹
  else -(T n n)⁻¹ * ∑ j : Fin n, T n j * triMatrixInv T j k

theorem triMatrixInv_of_lt (T : ℕ → ℕ → 𝕜) {n k : ℕ} (h : n < k) :
    triMatrixInv T n k = 0 := by rw [triMatrixInv]; simp [h]

@[simp]
theorem triMatrixInv_diag (T : ℕ → ℕ → 𝕜) (n : ℕ) :
    triMatrixInv T n n = (T n n)⁻¹ := by rw [triMatrixInv]; simp

theorem triMatrixInv_of_gt (T : ℕ → ℕ → 𝕜) {n k : ℕ} (h : k < n) :
    triMatrixInv T n k = -(T n n)⁻¹ * ∑ j ∈ Finset.range n, T n j * triMatrixInv T j k := by
  rw [triMatrixInv, ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne',
    Fin.sum_univ_eq_sum_range (fun j ↦ T n j * triMatrixInv T j k)]

/-- The recursive inverse of a triangle matrix is again a triangle matrix. -/
theorem IsTriangleMatrix.triMatrixInv_isTriangleMatrix {T : ℕ → ℕ → 𝕜}
    (hT : IsTriangleMatrix T) : IsTriangleMatrix (triMatrixInv T) :=
  ⟨fun _ _ h ↦ triMatrixInv_of_lt T h, fun n ↦ by
    rw [triMatrixInv_diag]; exact inv_ne_zero (hT.2 n)⟩

/-- Right-inverse identity `T * T⁻¹ = I` for any triangle matrix `T`. -/
theorem IsTriangleMatrix.triMatrixMul_triMatrixInv_right {T : ℕ → ℕ → 𝕜}
    (hT : IsTriangleMatrix T) :
    SequenceSpace.triMatrixMul T (triMatrixInv T) = idMatrix := by
  ext n k
  rw [triMatrixMul_apply, idMatrix_apply]
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hlt
    rw [triMatrixInv_of_lt T hjk, mul_zero]
  · rw [ite_eq_left rfl, Finset.sum_eq_single n]
    · rw [triMatrixInv_diag, mul_inv_cancel₀ (hT.2 n)]
    · intro j hj hjn
      have hlt : j < n := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) hjn
      rw [triMatrixInv_of_lt T hlt, mul_zero]
    · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim
  · rw [ite_eq_right hgt.ne', Finset.sum_range_succ, triMatrixInv_of_gt T hgt,
      neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (hT.2 n), one_mul, add_neg_cancel]

/-- Left-inverse identity `T⁻¹ * T = I` for any triangle matrix `T`. -/
theorem IsTriangleMatrix.triMatrixMul_triMatrixInv_left {T : ℕ → ℕ → 𝕜}
    (hT : IsTriangleMatrix T) :
    SequenceSpace.triMatrixMul (triMatrixInv T) T = idMatrix := by
  have hS : IsTriangleMatrix (triMatrixInv T) := hT.triMatrixInv_isTriangleMatrix
  have hR : triMatrixInv (triMatrixInv T) = T := by
    calc triMatrixInv (triMatrixInv T)
        = SequenceSpace.triMatrixMul idMatrix (triMatrixInv (triMatrixInv T)) :=
          (triMatrixMul_id_left _).symm
      _ = SequenceSpace.triMatrixMul (SequenceSpace.triMatrixMul T (triMatrixInv T))
            (triMatrixInv (triMatrixInv T)) := by rw [hT.triMatrixMul_triMatrixInv_right]
      _ = SequenceSpace.triMatrixMul T
            (SequenceSpace.triMatrixMul (triMatrixInv T) (triMatrixInv (triMatrixInv T))) :=
          triMatrixMul_assoc hS.1
      _ = SequenceSpace.triMatrixMul T idMatrix := by rw [hS.triMatrixMul_triMatrixInv_right]
      _ = T := hT.1.triMatrixMul_id_right
  simpa only [hR] using hS.triMatrixMul_triMatrixInv_right

/-- Left-inverse transform identity `T⁻¹(T x) = x` for a triangle matrix `T`. -/
theorem IsTriangleMatrix.matrixTransform_triMatrixInv_left [TopologicalSpace 𝕜] [T2Space 𝕜]
    {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T) (x : ℕ → 𝕜) :
    matrixTransform (triMatrixInv T) (matrixTransform T x) = x := by
  rw [hT.triMatrixInv_isTriangleMatrix.1.matrixTransform_comp hT.1,
    hT.triMatrixMul_triMatrixInv_left, matrixTransform_idMatrix]

/-- Right-inverse transform identity `T(T⁻¹ x) = x` for a triangle matrix `T`. -/
theorem IsTriangleMatrix.matrixTransform_triMatrixInv_right [TopologicalSpace 𝕜] [T2Space 𝕜]
    {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T) (x : ℕ → 𝕜) :
    matrixTransform T (matrixTransform (triMatrixInv T) x) = x := by
  rw [hT.1.matrixTransform_comp hT.triMatrixInv_isTriangleMatrix.1,
    hT.triMatrixMul_triMatrixInv_right, matrixTransform_idMatrix]

/-- Any infinite matrix `S` satisfying `T(S x) = x` for all sequences `x` equals `triMatrixInv T`.
-/
theorem IsTriangleMatrix.eq_triMatrixInv_of_matrixTransform_right [TopologicalSpace 𝕜] [T2Space 𝕜]
    {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T) {S : ℕ → ℕ → 𝕜}
    (hS : ∀ x : ℕ → 𝕜, matrixTransform T (matrixTransform S x) = x) :
    S = triMatrixInv T := by
  ext n k
  have hcol : matrixTransform T (fun j ↦ S j k) = unitSeq k := by
    simpa only [matrixTransform_unitSeq] using hS (unitSeq k)
  have hinv := congrArg (matrixTransform (triMatrixInv T)) hcol
  rw [hT.matrixTransform_triMatrixInv_left, matrixTransform_unitSeq] at hinv
  exact congrFun hinv n

/-- **Wilansky's unique triangular inverse**: every triangle matrix `T` over a Hausdorff topological
division ring has a unique two-sided inverse matrix `S` under `matrixTransform`, and this inverse
is itself a triangle matrix (`triMatrixInv T`). -/
theorem existsUnique_triangle_inverse [TopologicalSpace 𝕜] [T2Space 𝕜]
    {T : ℕ → ℕ → 𝕜} (hT : IsTriangleMatrix T) :
    ∃! S : ℕ → ℕ → 𝕜, IsTriangleMatrix S ∧
      (∀ x : ℕ → 𝕜, matrixTransform S (matrixTransform T x) = x) ∧
      (∀ x : ℕ → 𝕜, matrixTransform T (matrixTransform S x) = x) :=
  ⟨triMatrixInv T,
    ⟨hT.triMatrixInv_isTriangleMatrix,
      hT.matrixTransform_triMatrixInv_left,
      hT.matrixTransform_triMatrixInv_right⟩,
    fun _ hS ↦ hT.eq_triMatrixInv_of_matrixTransform_right hS.2.2⟩

end TriInverse

end TriangularMatrices

/-! ### Section 4: Canonical Banach sequence spaces (`c₀`, `ℓ^p`, `c`, `φ`) -/

section BanachSequenceSpaces

variable (𝕜 : Type*) [RCLike 𝕜]

/-! #### The space `C₀(ℕ, 𝕜)` (`c₀`) -/

/-- The range of `FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)` is precisely the set `{x | MemC0Seq x}`. -/
theorem range_coeLinearMap_c0 :
    Set.range (FunLike.coeLinearMap 𝕜 C₀(ℕ, 𝕜)) = {x | MemC0Seq x} := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    rw [Set.mem_ofPred_eq, MemC0Seq, FunLike.coeLinearMap_apply, ← Nat.cofinite_eq_atTop]
    exact f.tendsto_cofinite
  · intro hx
    refine ⟨ZeroAtInftyContinuousMap.mkOfDiscrete x (by rwa [Nat.cofinite_eq_atTop]), ?_⟩
    ext n
    simp [FunLike.coeLinearMap_apply]

/-- The canonical classical Schauder basis of `C₀(ℕ, 𝕜)`, obtained from `TauCeti`'s
unconditional basis `ZeroAtInftyContinuousMap.unconditionalBasis`. -/
noncomputable def c0SchauderBasis : SchauderBasis 𝕜 C₀(ℕ, 𝕜) :=
  ZeroAtInftyContinuousMap.unconditionalBasis.toSchauderBasis

@[simp]
theorem c0SchauderBasis_apply (n : ℕ) :
    c0SchauderBasis 𝕜 n = ZeroAtInftyContinuousMap.single n (1 : 𝕜) := by
  simp [c0SchauderBasis]

@[simp]
theorem c0SchauderBasis_coord (n : ℕ) :
    (c0SchauderBasis 𝕜).coord n = ZeroAtInftyContinuousMap.evalCLM 𝕜 n := by
  simp [c0SchauderBasis]

/-- The `n`-th canonical prefix projection on `C₀(ℕ, 𝕜)`. -/
noncomputable def c0PrefixProjCLM (n : ℕ) : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  (c0SchauderBasis 𝕜).proj n

/-- The `n`-th prefix projection retains coordinates `k < n` and zeros `k ≥ n`. -/
theorem c0PrefixProjCLM_apply (n : ℕ) (x : C₀(ℕ, 𝕜)) (k : ℕ) :
    c0PrefixProjCLM 𝕜 n x k = if k < n then x k else 0 := by
  rw [c0PrefixProjCLM, c0SchauderBasis, UnconditionalSchauderBasis.toSchauderBasis_proj,
    ZeroAtInftyContinuousMap.unconditionalBasis_proj_apply]
  simp

/-- Every tail projection `I - P_n` on `C₀(ℕ, 𝕜)` has operator norm equal to `1`. -/
theorem norm_id_sub_c0PrefixProjCLM (n : ℕ) :
    ‖ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) - c0PrefixProjCLM 𝕜 n‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).2 fun k ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.id_apply, c0PrefixProjCLM_apply]
    split_ifs
    · simp
    · simpa using ZeroAtInftyContinuousMap.norm_coe_le_norm x k
  · let e : C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.single n (1 : 𝕜)
    have hval : 1 ≤ ‖(ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) - c0PrefixProjCLM 𝕜 n) e‖ := by
      have hcoord := ZeroAtInftyContinuousMap.norm_coe_le_norm
        ((ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) - c0PrefixProjCLM 𝕜 n) e) n
      simpa [e, c0PrefixProjCLM_apply] using hcoord
    have hle := (ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) - c0PrefixProjCLM 𝕜 n).le_opNorm e
    simpa [e] using hval.trans hle

/-! #### The `lp` sequence space embeddings -/

/-- The range of `FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)` is precisely
`{x | MemLInftySeq x}`. -/
theorem range_coeLinearMap_lp_infty :
    Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) = {x | MemLInftySeq x} := by
  ext x
  change x ∈ Set.range (DFunLike.coe : lp (fun _ : ℕ ↦ 𝕜) ∞ → ℕ → 𝕜) ↔ MemLInftySeq x
  rw [lp.mem_range_coe, memℓp_infty_iff, memLInftySeq_def]

/-- The range of `FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)` is precisely
`{x | MemL1Seq x}`. -/
theorem range_coeLinearMap_lp_one :
    Set.range (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) = {x | MemL1Seq x} := by
  ext x
  change x ∈ Set.range (DFunLike.coe : lp (fun _ : ℕ ↦ 𝕜) 1 → ℕ → 𝕜) ↔ MemL1Seq x
  rw [lp.mem_range_coe, memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [MemL1Seq]

/-! #### The Banach space `ConvergentSeq 𝕜` (`c`) and `finSeqSubmodule 𝕜` (`φ`) -/

/-- The closed subspace `c ⊂ ℓ_∞` of convergent scalar sequences. -/
def ConvergentSeq : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) where
  carrier := {x | MemConvergentSeq (x : ℕ → 𝕜)}
  add_mem' := by rintro _ _ ⟨lx, hlx⟩ ⟨ly, hly⟩; exact ⟨lx + ly, hlx.add hly⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  smul_mem' := by rintro c _ ⟨l, hl⟩; exact ⟨c • l, hl.const_smul c⟩

@[simp]
theorem mem_convergentSeq_iff (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    x ∈ ConvergentSeq 𝕜 ↔ MemConvergentSeq (x : ℕ → 𝕜) := Iff.rfl

/-- `ConvergentSeq 𝕜` is closed in `lp (fun _ : ℕ ↦ 𝕜) ∞`. -/
theorem isClosed_convergentSeq :
    IsClosed (ConvergentSeq 𝕜 : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ ?_
  rw [SetLike.mem_coe, mem_convergentSeq_iff]
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) (by positivity)
  have hKx : dist (u K) x < ε / 3 := hK K le_rfl
  obtain ⟨l, hl⟩ := hu K
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hl.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 : dist (x m) (u K m) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u K - x) m).trans_lt
      (by rwa [← dist_eq_norm])
  have h3 : dist (u K n) (x n) < ε / 3 := by
    rw [dist_eq_norm]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (u K - x) n).trans_lt
      (by rwa [← dist_eq_norm])
  calc dist (x m) (x n)
      ≤ dist (x m) (u K m) + dist (u K m) (x n) := dist_triangle _ _ _
    _ ≤ dist (x m) (u K m) + (dist (u K m) (u K n) + dist (u K n) (x n)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add (hN m hm n hn) h3)
    _ = ε := by ring

/-- `ConvergentSeq 𝕜` is a Banach space (complete normed space). -/
instance instCompleteSpaceConvergentSeq : CompleteSpace (ConvergentSeq 𝕜) :=
  (isClosed_convergentSeq 𝕜).completeSpace_coe

/-- Canonical linear injection embedding `ConvergentSeq 𝕜` into `ℕ → 𝕜`. -/
noncomputable def cToSeqLM : ConvergentSeq 𝕜 →ₗ[𝕜] (ℕ → 𝕜) :=
  (FunLike.coeLinearMap 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)).comp (ConvergentSeq 𝕜).subtype

@[simp]
theorem cToSeqLM_apply (x : ConvergentSeq 𝕜) (n : ℕ) : cToSeqLM 𝕜 x n = x.val n := (rfl)

/-- `cToSeqLM 𝕜` is injective. -/
theorem cToSeqLM_injective : Function.Injective (cToSeqLM 𝕜) :=
  DFunLike.coe_injective.comp Subtype.val_injective

/-- The range of `cToSeqLM 𝕜` is precisely `{x | MemConvergentSeq x}`. -/
theorem range_cToSeqLM : Set.range (cToSeqLM 𝕜) = {x | MemConvergentSeq x} := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩; exact f.property
  · intro hx; exact ⟨⟨⟨x, memℓp_infty hx.memLInftySeq⟩, hx⟩, rfl⟩

/-- The constant-one sequence `e` as an element of `ConvergentSeq 𝕜`. -/
def cConstOne : ConvergentSeq 𝕜 :=
  ⟨⟨constOneSeq, memℓp_infty memLInftySeq_constOneSeq⟩, memConvergentSeq_constOneSeq⟩

@[simp]
theorem cConstOne_apply (n : ℕ) : (cConstOne 𝕜).val n = 1 := (rfl)

/-- The norm of `cConstOne 𝕜` is `1`. -/
theorem norm_cConstOne : ‖cConstOne 𝕜‖ = 1 := by
  change ‖(cConstOne 𝕜).val‖ = 1
  apply le_antisymm
  · exact lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp
  · simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (cConstOne 𝕜).val 0

@[simp]
theorem norm_coe_cConstOne : ‖(cConstOne 𝕜 : lp (fun _ : ℕ ↦ 𝕜) ∞)‖ = 1 :=
  norm_cConstOne 𝕜

/-- Witness separating `c` from `c₀`: `cConstOne 𝕜` does not belong to `c₀`. -/
theorem not_memC0Seq_cConstOne : ¬ MemC0Seq ((cConstOne 𝕜).val : ℕ → 𝕜) :=
  not_memC0Seq_constOneSeq

/-- The coordinate vector supported at index `k` with value `a`, as an element of
`ConvergentSeq 𝕜`. -/
noncomputable def cSingle (k : ℕ) (a : 𝕜) : ConvergentSeq 𝕜 :=
  ⟨lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ k a, ⟨0, tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [lp.single_apply, hn.ne']⟩⟩

@[simp]
theorem cSingle_apply (k : ℕ) (a : 𝕜) (n : ℕ) :
    (cSingle 𝕜 k a).val n = if n = k then a else 0 := by
  simp [cSingle, lp.single_apply, Pi.single_apply]

theorem norm_cSingle (k : ℕ) (a : 𝕜) : ‖cSingle 𝕜 k a‖ = ‖a‖ := by
  change ‖lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ k a‖ = ‖a‖
  exact lp.norm_single (E := fun _ : ℕ ↦ 𝕜) ENNReal.zero_lt_top k a

@[simp]
theorem norm_coe_cSingle (k : ℕ) (a : 𝕜) :
    ‖(cSingle 𝕜 k a : lp (fun _ : ℕ ↦ 𝕜) ∞)‖ = ‖a‖ :=
  norm_cSingle 𝕜 k a

/-- Scaling the `k`-th unit vector `cSingle 𝕜 k 1` by `a` gives `cSingle 𝕜 k a`. -/
theorem smul_cSingle_one (k : ℕ) (a : 𝕜) : a • cSingle 𝕜 k 1 = cSingle 𝕜 k a := by
  ext n; by_cases h : n = k <;> simp [h]

/-- The continuous limit functional `x ↦ lim_{n → ∞} x_n` on `ConvergentSeq 𝕜`. -/
noncomputable def cLimCLM : ConvergentSeq 𝕜 →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun x := limUnder atTop (x.val : ℕ → 𝕜)
      map_add' x y := by
        have hfn : ((x + y).val : ℕ → 𝕜) = fun n ↦ x.val n + y.val n := by
          ext n; simp
        rw [hfn]
        exact ((tendsto_nhds_limUnder x.property).add
          (tendsto_nhds_limUnder y.property)).limUnder_eq
      map_smul' c x := by
        have hfn : ((c • x).val : ℕ → 𝕜) = fun n ↦ c * x.val n := by
          ext n; simp
        rw [hfn, RingHom.id_apply, smul_eq_mul]
        exact ((tendsto_nhds_limUnder x.property).const_smul c).limUnder_eq }
    1
    fun x ↦ by
      rw [one_mul]
      exact le_of_tendsto (tendsto_nhds_limUnder x.property).norm
        (Eventually.of_forall fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x.val n)

/-- Every `x ∈ ConvergentSeq 𝕜` converges to `cLimCLM 𝕜 x`. -/
theorem tendsto_cLimCLM (x : ConvergentSeq 𝕜) :
    Tendsto (x.val : ℕ → 𝕜) atTop (𝓝 (cLimCLM 𝕜 x)) :=
  tendsto_nhds_limUnder x.property

/-- If `x ∈ ConvergentSeq 𝕜` converges to `l`, then `cLimCLM 𝕜 x = l`. -/
theorem cLimCLM_eq_of_tendsto {x : ConvergentSeq 𝕜} {l : 𝕜}
    (h : Tendsto (x.val : ℕ → 𝕜) atTop (𝓝 l)) : cLimCLM 𝕜 x = l :=
  tendsto_nhds_unique (tendsto_cLimCLM 𝕜 x) h

@[simp]
theorem cLimCLM_cConstOne : cLimCLM 𝕜 (cConstOne 𝕜) = 1 :=
  cLimCLM_eq_of_tendsto 𝕜 tendsto_const_nhds

@[simp]
theorem cLimCLM_cSingle (k : ℕ) (a : 𝕜) : cLimCLM 𝕜 (cSingle 𝕜 k a) = 0 := by
  refine cLimCLM_eq_of_tendsto 𝕜 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop k] with n hn
  simp [hn.ne']

/-- The limit functional on `ConvergentSeq 𝕜` has operator norm `1`. -/
@[simp]
theorem norm_cLimCLM : ‖cLimCLM 𝕜‖ = 1 := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · have h := (cLimCLM 𝕜).le_opNorm (cConstOne 𝕜)
    rw [cLimCLM_cConstOne, norm_cConstOne, mul_one, norm_one] at h
    exact h

/-- The canonical isometric inclusion `C₀(ℕ, 𝕜) →ₗᵢ[𝕜] ConvergentSeq 𝕜`. -/
def c0ToConvergentSeqLI : C₀(ℕ, 𝕜) →ₗᵢ[𝕜] ConvergentSeq 𝕜 where
  toFun f := ⟨ZeroAtInftyContinuousMap.toLpInfty 𝕜 f, ⟨0, by
    have hfun : (ZeroAtInftyContinuousMap.toLpInfty 𝕜 f : ℕ → 𝕜) = ⇑f :=
      funext (ZeroAtInftyContinuousMap.toLpInfty_apply f)
    rw [hfun, ← Nat.cofinite_eq_atTop]
    exact f.tendsto_cofinite⟩⟩
  map_add' f g := Subtype.ext ((ZeroAtInftyContinuousMap.toLpInfty 𝕜).map_add f g)
  map_smul' c f := Subtype.ext ((ZeroAtInftyContinuousMap.toLpInfty 𝕜).map_smul c f)
  norm_map' f := (ZeroAtInftyContinuousMap.toLpInfty 𝕜).norm_map f

@[simp]
theorem c0ToConvergentSeqLI_apply (f : C₀(ℕ, 𝕜)) (n : ℕ) :
    (c0ToConvergentSeqLI 𝕜 f).val n = f n :=
  ZeroAtInftyContinuousMap.toLpInfty_apply (𝕜 := 𝕜) f n

@[simp]
theorem cLimCLM_c0ToConvergentSeqLI (f : C₀(ℕ, 𝕜)) :
    cLimCLM 𝕜 (c0ToConvergentSeqLI 𝕜 f) = 0 := by
  refine cLimCLM_eq_of_tendsto 𝕜 ?_
  have hfun : ((c0ToConvergentSeqLI 𝕜 f).val : ℕ → 𝕜) = ⇑f :=
    funext (c0ToConvergentSeqLI_apply 𝕜 f)
  rw [hfun, ← Nat.cofinite_eq_atTop]
  exact f.tendsto_cofinite

@[simp]
theorem c0ToConvergentSeqLI_single (k : ℕ) (a : 𝕜) :
    c0ToConvergentSeqLI 𝕜 (ZeroAtInftyContinuousMap.single k a) = cSingle 𝕜 k a := by
  ext n; by_cases h : n = k <;> simp [h]

/-- The continuous projection `x ↦ (n ↦ x_n - lim x)` from `ConvergentSeq 𝕜` onto `C₀(ℕ, 𝕜)`. -/
noncomputable def cToC0CLM : ConvergentSeq 𝕜 →L[𝕜] C₀(ℕ, 𝕜) :=
  let L : ConvergentSeq 𝕜 →ₗ[𝕜] C₀(ℕ, 𝕜) :=
    { toFun x := ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ x.val n - cLimCLM 𝕜 x) <| by
        rw [Nat.cofinite_eq_atTop]
        simpa only [sub_self] using
          (tendsto_cLimCLM 𝕜 x).sub (tendsto_const_nhds (x := cLimCLM 𝕜 x))
      map_add' x y := by
        ext n
        have hl := (cLimCLM 𝕜).map_add x y
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, FunLike.coe_add,
          Pi.add_apply, Submodule.coe_add, FunLike.coe_add, hl]
        ring
      map_smul' c x := by
        ext n
        have hl := (cLimCLM 𝕜).map_smul c x
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, FunLike.coe_smul,
          Pi.smul_apply, Submodule.coe_smul, FunLike.coe_smul, hl, smul_eq_mul, RingHom.id_apply]
        ring }
  LinearMap.mkContinuous L 2 fun x ↦ by
    have hlim : ‖cLimCLM 𝕜 x‖ ≤ ‖x‖ := by
      simpa [norm_cLimCLM] using (cLimCLM 𝕜).le_opNorm x
    refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun n ↦ ?_
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
    have hx_n : ‖x.val n‖ ≤ ‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x.val n
    linarith [norm_sub_le (x.val n) (cLimCLM 𝕜 x)]

@[simp]
theorem cToC0CLM_apply (x : ConvergentSeq 𝕜) (n : ℕ) :
    cToC0CLM 𝕜 x n = x.val n - cLimCLM 𝕜 x := by
  simp [cToC0CLM]

/-- Canonical decomposition of every `x ∈ ConvergentSeq 𝕜` into its constant limit part and its
null part in `C₀(ℕ, 𝕜)`. -/
theorem eq_cLimCLM_smul_add_cToC0CLM (x : ConvergentSeq 𝕜) :
    x = cLimCLM 𝕜 x • cConstOne 𝕜 + c0ToConvergentSeqLI 𝕜 (cToC0CLM 𝕜 x) := by
  ext n
  simp only [Submodule.coe_add, Submodule.coe_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, cConstOne_apply, c0ToConvergentSeqLI_apply, cToC0CLM_apply, smul_eq_mul,
    mul_one, add_sub_cancel]

/-- The classical Schauder basis `(e, e⁽⁰⁾, e⁽¹⁾, …)` of `ConvergentSeq 𝕜` with coordinate
functionals `coord 0 = cLimCLM 𝕜` and `coord (k + 1) x = x_k - lim x`. -/
noncomputable def cSchauderBasis : SchauderBasis 𝕜 (ConvergentSeq 𝕜) where
  basis := fun
    | 0 => cConstOne 𝕜
    | k + 1 => cSingle 𝕜 k 1
  coord := fun
    | 0 => cLimCLM 𝕜
    | k + 1 => (ZeroAtInftyContinuousMap.evalCLM 𝕜 k).comp (cToC0CLM 𝕜)
  ortho i j := by
    cases i with
    | zero => cases j <;> simp
    | succ m =>
      cases j with
      | zero => simp
      | succ k =>
        by_cases h : m = k
        · subst h; simp
        · simp [h]
  expansion x := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff,
      ← tendsto_add_atTop_iff_nat 1]
    have h0 : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
        (cToC0CLM 𝕜 x k) • ZeroAtInftyContinuousMap.single k (1 : 𝕜))
        atTop (𝓝 (cToC0CLM 𝕜 x)) :=
      (ZeroAtInftyContinuousMap.hasSum_smul_single_one (cToC0CLM 𝕜 x)).tendsto_sum_nat
    have h1 := ((c0ToConvergentSeqLI 𝕜).continuous.tendsto _).comp h0
    have h2 := tendsto_const_nhds (x := cLimCLM 𝕜 x • cConstOne 𝕜).add h1
    rw [← eq_cLimCLM_smul_add_cToC0CLM 𝕜 x] at h2
    refine h2.congr fun n ↦ ?_
    simp only [Function.comp_apply, Finset.sum_range_succ', map_sum, map_smul,
      c0ToConvergentSeqLI_single, ContinuousLinearMap.comp_apply,
      ZeroAtInftyContinuousMap.evalCLM_apply]
    rw [add_comm]

@[simp]
theorem cSchauderBasis_zero : cSchauderBasis 𝕜 0 = cConstOne 𝕜 := (rfl)

@[simp]
theorem cSchauderBasis_succ (k : ℕ) : cSchauderBasis 𝕜 (k + 1) = cSingle 𝕜 k 1 := (rfl)

@[simp]
theorem cSchauderBasis_coord_zero : (cSchauderBasis 𝕜).coord 0 = cLimCLM 𝕜 := (rfl)

@[simp]
theorem cSchauderBasis_coord_succ (k : ℕ) (x : ConvergentSeq 𝕜) :
    (cSchauderBasis 𝕜).coord (k + 1) x = x.val k - cLimCLM 𝕜 x := by
  simp [cSchauderBasis]

private theorem cPrefixSum_apply (N : ℕ) (u₀ : 𝕜) (u : ℕ → 𝕜) (k : ℕ) :
    (u₀ • cConstOne 𝕜 + ∑ j ∈ Finset.range N, (u j - u₀) • cSingle 𝕜 j 1).val k =
      if k < N then u k else u₀ := by
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, FunLike.coe_add,
    FunLike.coe_smul, FunLike.coe_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    cConstOne_apply, cSingle_apply, smul_eq_mul, mul_one, mul_ite, mul_zero]
  by_cases hk : k < N
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hmem; exact (hmem (Finset.mem_range.2 hk)).elim
  · rw [ite_eq_right hk, Finset.sum_eq_zero, add_zero]
    intro j hj
    have hkj : k ≠ j := by have := Finset.mem_range.1 hj; omega
    simp [hkj]

/-- Explicit coordinate formula for the `(n + 1)`-th Schauder projection on `ConvergentSeq 𝕜`:
it preserves coordinates `k < n` and replaces all coordinates `k ≥ n` by `lim x`. -/
theorem cSchauderBasis_proj_succ_apply (n : ℕ) (x : ConvergentSeq 𝕜) (k : ℕ) :
    ((cSchauderBasis 𝕜).proj (n + 1) x).val k = if k < n then x.val k else cLimCLM 𝕜 x := by
  have hsum : (cSchauderBasis 𝕜).proj (n + 1) x =
      cLimCLM 𝕜 x • cConstOne 𝕜 +
        ∑ j ∈ Finset.range n, (x.val j - cLimCLM 𝕜 x) • cSingle 𝕜 j 1 := by
    rw [SchauderBasis.proj_apply, Finset.sum_range_succ', add_comm]
    simp [cSchauderBasis_zero, cSchauderBasis_succ, cSchauderBasis_coord_zero,
      cSchauderBasis_coord_succ]
  rw [hsum]
  exact cPrefixSum_apply 𝕜 n (cLimCLM 𝕜 x) (fun j ↦ x.val j) k

/-- Every tail projection `I - P_{n + 1}` of the standard Schauder basis of `ConvergentSeq 𝕜`
has operator norm equal to `2`. -/
theorem norm_id_sub_cSchauderBasis_proj_succ (n : ℕ) :
    ‖ContinuousLinearMap.id 𝕜 (ConvergentSeq 𝕜) - (cSchauderBasis 𝕜).proj (n + 1)‖ = 2 := by
  let Q := ContinuousLinearMap.id 𝕜 (ConvergentSeq 𝕜) - (cSchauderBasis 𝕜).proj (n + 1)
  change ‖Q‖ = 2
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound Q (by norm_num) fun x ↦ ?_
    have hlim : ‖cLimCLM 𝕜 x‖ ≤ ‖x‖ := by
      simpa [norm_cLimCLM] using (cLimCLM 𝕜).le_opNorm x
    change ‖(Q x).val‖ ≤ 2 * ‖x‖
    refine lp.norm_le_of_forall_le (by positivity) fun k ↦ ?_
    have hQk : (Q x).val k = x.val k - if k < n then x.val k else cLimCLM 𝕜 x := by
      simp only [Q, sub_apply, ContinuousLinearMap.id_apply, Submodule.coe_sub,
        cSchauderBasis_proj_succ_apply]
    rw [hQk]
    split_ifs
    · simp only [sub_self, norm_zero]; positivity
    · have hx_k : ‖x.val k‖ ≤ ‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x.val k
      linarith [norm_sub_le (x.val k) (cLimCLM 𝕜 x)]
  · let x : ConvergentSeq 𝕜 := cConstOne 𝕜 - (2 : 𝕜) • cSingle 𝕜 n 1
    have hx_norm : ‖x‖ ≤ 1 := by
      change ‖x.val‖ ≤ 1
      refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
      by_cases hkn : k = n
      · subst hkn
        have hval : x.val k = -1 := by
          simp only [x, Submodule.coe_sub, Submodule.coe_smul, FunLike.coe_sub, FunLike.coe_smul,
            Pi.sub_apply, Pi.smul_apply, cConstOne_apply, cSingle_apply, ↓reduceIte,
            smul_eq_mul, mul_one]
          ring
        rw [hval, norm_neg, norm_one]
      · have hval : x.val k = 1 := by
          simp only [x, Submodule.coe_sub, Submodule.coe_smul, FunLike.coe_sub, FunLike.coe_smul,
            Pi.sub_apply, Pi.smul_apply, cConstOne_apply, cSingle_apply, ite_eq_right hkn,
            smul_eq_mul, mul_zero, sub_zero]
        rw [hval, norm_one]
    have hx_lim : cLimCLM 𝕜 x = 1 := by
      rw [show x = cConstOne 𝕜 - (2 : 𝕜) • cSingle 𝕜 n 1 from rfl,
        (cLimCLM 𝕜).map_sub, (cLimCLM 𝕜).map_smul, cLimCLM_cConstOne, cLimCLM_cSingle,
        smul_zero, sub_zero]
    have hcoord : (Q x).val n = -(2 : 𝕜) := by
      have hQn : (Q x).val n = x.val n - cLimCLM 𝕜 x := by
        simp only [Q, sub_apply, ContinuousLinearMap.id_apply, Submodule.coe_sub,
          cSchauderBasis_proj_succ_apply, lt_irrefl, ↓reduceIte]
      rw [hQn, hx_lim]
      simp only [x, Submodule.coe_sub, Submodule.coe_smul, FunLike.coe_sub, FunLike.coe_smul,
        Pi.sub_apply, Pi.smul_apply, cConstOne_apply, cSingle_apply, ↓reduceIte, smul_eq_mul,
        mul_one]
      ring
    have h2 : (2 : ℝ) ≤ ‖Q x‖ := by
      have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (Q x).val n
      rw [hcoord, norm_neg, RCLike.norm_ofNat] at h
      exact h
    calc (2 : ℝ) ≤ ‖Q x‖ := h2
      _ ≤ ‖Q‖ * ‖x‖ := Q.le_opNorm x
      _ ≤ ‖Q‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg Q)
      _ = ‖Q‖ := mul_one _

/-- The coordinate values of any continuous linear functional on `ConvergentSeq 𝕜` are absolutely
summable. -/
theorem summable_norm_strongDual_cSingle (Λ : StrongDual 𝕜 (ConvergentSeq 𝕜)) :
    Summable fun k ↦ ‖Λ (cSingle 𝕜 k 1)‖ := by
  let Λ₀ : StrongDual 𝕜 C₀(ℕ, 𝕜) := Λ.comp (c0ToConvergentSeqLI 𝕜).toContinuousLinearMap
  simpa [Λ₀] using ZeroAtInftyContinuousMap.summable_norm_apply_single_one Λ₀

/-- Riesz–Schauder representation of a continuous linear functional on `ConvergentSeq 𝕜`. -/
theorem convergentSeq_strongDual_apply (Λ : StrongDual 𝕜 (ConvergentSeq 𝕜))
    (x : ConvergentSeq 𝕜) :
    Λ x = (Λ (cConstOne 𝕜) - ∑' k, Λ (cSingle 𝕜 k 1)) * cLimCLM 𝕜 x +
      ∑' k, Λ (cSingle 𝕜 k 1) * x.val k := by
  let Λ₀ : StrongDual 𝕜 C₀(ℕ, 𝕜) := Λ.comp (c0ToConvergentSeqLI 𝕜).toContinuousLinearMap
  have hsum_norm : Summable fun k ↦ ‖Λ (cSingle 𝕜 k 1)‖ :=
    summable_norm_strongDual_cSingle 𝕜 Λ
  have hsum : Summable fun k ↦ Λ (cSingle 𝕜 k 1) := hsum_norm.of_norm
  have hsum_x : Summable fun k ↦ Λ (cSingle 𝕜 k 1) * x.val k := by
    refine (hsum_norm.mul_right ‖x‖).of_norm_bounded fun k ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x.val k)
      (norm_nonneg _)
  have h0 : Λ₀ (cToC0CLM 𝕜 x) = ∑' k, Λ (cSingle 𝕜 k 1) * (x.val k - cLimCLM 𝕜 x) := by
    simpa [Λ₀] using (ZeroAtInftyContinuousMap.hasSum_apply_single_one_mul Λ₀
      (cToC0CLM 𝕜 x)).tsum_eq.symm
  have hsplit : (∑' k, Λ (cSingle 𝕜 k 1) * (x.val k - cLimCLM 𝕜 x)) =
      (∑' k, Λ (cSingle 𝕜 k 1) * x.val k) - (∑' k, Λ (cSingle 𝕜 k 1)) * cLimCLM 𝕜 x := by
    simp_rw [mul_sub]
    rw [hsum_x.tsum_sub (hsum.mul_right (cLimCLM 𝕜 x)), tsum_mul_right]
  conv_lhs => rw [eq_cLimCLM_smul_add_cToC0CLM 𝕜 x]
  rw [Λ.map_add, Λ.map_smul, smul_eq_mul]
  change cLimCLM 𝕜 x * Λ (cConstOne 𝕜) + Λ₀ (cToC0CLM 𝕜 x) = _
  rw [h0, hsplit]
  ring

/-- **Riesz–Schauder strong-dual norm formula on `c`**: for every continuous linear functional
`Λ : StrongDual 𝕜 (ConvergentSeq 𝕜)`,
`‖Λ‖ = ‖Λ e - ∑' k, Λ e⁽ᵏ⁾‖ + ∑' k, ‖Λ e⁽ᵏ⁾‖`. -/
theorem norm_convergentSeq_strongDual_eq (Λ : StrongDual 𝕜 (ConvergentSeq 𝕜)) :
    ‖Λ‖ = ‖Λ (cConstOne 𝕜) - ∑' k, Λ (cSingle 𝕜 k 1)‖ + ∑' k, ‖Λ (cSingle 𝕜 k 1)‖ := by
  set α : 𝕜 := Λ (cConstOne 𝕜) - ∑' k, Λ (cSingle 𝕜 k 1)
  have hsum_norm : Summable fun k ↦ ‖Λ (cSingle 𝕜 k 1)‖ :=
    summable_norm_strongDual_cSingle 𝕜 Λ
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [convergentSeq_strongDual_apply 𝕜 Λ x]
    have hsum_x_norm : Summable fun k ↦ ‖Λ (cSingle 𝕜 k 1) * x.val k‖ := by
      refine (hsum_norm.mul_right ‖x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x.val k)
        (norm_nonneg _)
    calc ‖α * cLimCLM 𝕜 x + ∑' k, Λ (cSingle 𝕜 k 1) * x.val k‖
        ≤ ‖α * cLimCLM 𝕜 x‖ + ‖∑' k, Λ (cSingle 𝕜 k 1) * x.val k‖ := norm_add_le _ _
      _ ≤ ‖α‖ * ‖cLimCLM 𝕜 x‖ + ∑' k, ‖Λ (cSingle 𝕜 k 1) * x.val k‖ := by
        rw [norm_mul]
        exact add_le_add le_rfl (norm_tsum_le_tsum_norm hsum_x_norm)
      _ ≤ ‖α‖ * ‖x‖ + ∑' k, ‖Λ (cSingle 𝕜 k 1)‖ * ‖x‖ := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          (by simpa [norm_cLimCLM] using (cLimCLM 𝕜).le_opNorm x) (norm_nonneg _)) ?_
        refine hsum_x_norm.tsum_le_tsum (fun k ↦ ?_) (hsum_norm.mul_right ‖x‖)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x.val k)
          (norm_nonneg _)
      _ = (‖α‖ + ∑' k, ‖Λ (cSingle 𝕜 k 1)‖) * ‖x‖ := by rw [tsum_mul_right, add_mul]
  · let phase : 𝕜 → 𝕜 := fun z ↦ conj z / (‖z‖ : 𝕜)
    have hphase_norm (z : 𝕜) : ‖phase z‖ ≤ 1 := by
      simpa [phase] using div_self_le_one ‖z‖
    have hphase_mul (z : 𝕜) : z * phase z = (‖z‖ : 𝕜) := by
      simp only [phase, mul_div_assoc', mul_comm z (conj z), RCLike.conj_mul]
      rcases eq_or_ne (‖z‖ : 𝕜) 0 with hz | hz
      · simp [hz]
      · field_simp
    have hstep (N : ℕ) :
        ‖α‖ + ∑ k ∈ Finset.range N, ‖Λ (cSingle 𝕜 k 1)‖ ≤
          ‖Λ‖ + ∑' k, ‖Λ (cSingle 𝕜 (k + N) 1)‖ := by
      let u₀ : 𝕜 := phase α
      let u : ℕ → 𝕜 := fun k ↦ phase (Λ (cSingle 𝕜 k 1))
      let x : ConvergentSeq 𝕜 :=
        u₀ • cConstOne 𝕜 + ∑ k ∈ Finset.range N, (u k - u₀) • cSingle 𝕜 k 1
      have hx_apply (k : ℕ) : x.val k = if k < N then u k else u₀ :=
        cPrefixSum_apply 𝕜 N u₀ u k
      have hx_norm : ‖x‖ ≤ 1 := by
        change ‖x.val‖ ≤ 1
        refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
        rw [hx_apply]
        split_ifs <;> exact hphase_norm _
      have hx_lim : cLimCLM 𝕜 x = u₀ := by
        refine cLimCLM_eq_of_tendsto 𝕜 (tendsto_const_nhds.congr' ?_)
        filter_upwards [eventually_ge_atTop N] with k hk
        rw [hx_apply, ite_eq_right (not_lt.2 hk)]
      have hsum_x : Summable fun k ↦ Λ (cSingle 𝕜 k 1) * x.val k := by
        refine (hsum_norm.mul_right 1).of_norm_bounded fun k ↦ ?_
        rw [norm_mul, mul_one]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (by rw [hx_apply]; split_ifs <;> exact hphase_norm _)
      have hΛx : Λ x = ((‖α‖ + ∑ k ∈ Finset.range N, ‖Λ (cSingle 𝕜 k 1)‖ : ℝ) : 𝕜) +
          (∑' k, Λ (cSingle 𝕜 (k + N) 1)) * u₀ := by
        rw [convergentSeq_strongDual_apply 𝕜 Λ x, hx_lim, ← hsum_x.sum_add_tsum_nat_add N]
        have hfin : ∑ k ∈ Finset.range N, Λ (cSingle 𝕜 k 1) * x.val k =
            ((∑ k ∈ Finset.range N, ‖Λ (cSingle 𝕜 k 1)‖ : ℝ) : 𝕜) := by
          push_cast
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hx_apply k, ite_eq_left (Finset.mem_range.1 hk)]
          exact hphase_mul _
        have htail : ∑' k, Λ (cSingle 𝕜 (k + N) 1) * x.val (k + N) =
            (∑' k, Λ (cSingle 𝕜 (k + N) 1)) * u₀ := by
          rw [← tsum_mul_right]
          exact tsum_congr fun k ↦ by rw [hx_apply (k + N), ite_eq_right (by omega)]
        rw [hfin, htail, hphase_mul α, RCLike.ofReal_add, add_assoc]
      have hnonneg : 0 ≤ ‖α‖ + ∑ k ∈ Finset.range N, ‖Λ (cSingle 𝕜 k 1)‖ :=
        add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hLHS : ‖α‖ + ∑ k ∈ Finset.range N, ‖Λ (cSingle 𝕜 k 1)‖ =
          ‖((‖α‖ + ∑ k ∈ Finset.range N, ‖Λ (cSingle 𝕜 k 1)‖ : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg hnonneg]
      have hsub : ((‖α‖ + ∑ k ∈ Finset.range N, ‖Λ (cSingle 𝕜 k 1)‖ : ℝ) : 𝕜) =
          Λ x - (∑' k, Λ (cSingle 𝕜 (k + N) 1)) * u₀ := eq_sub_of_add_eq hΛx.symm
      calc ‖α‖ + ∑ k ∈ Finset.range N, ‖Λ (cSingle 𝕜 k 1)‖
          = ‖Λ x - (∑' k, Λ (cSingle 𝕜 (k + N) 1)) * u₀‖ := by rw [hLHS, hsub]
        _ ≤ ‖Λ x‖ + ‖(∑' k, Λ (cSingle 𝕜 (k + N) 1)) * u₀‖ := norm_sub_le _ _
        _ ≤ ‖Λ‖ * ‖x‖ + ‖∑' k, Λ (cSingle 𝕜 (k + N) 1)‖ * ‖u₀‖ := by
          rw [norm_mul]
          exact add_le_add (Λ.le_opNorm x) le_rfl
        _ ≤ ‖Λ‖ + ‖∑' k, Λ (cSingle 𝕜 (k + N) 1)‖ :=
          add_le_add (mul_le_of_le_one_right (norm_nonneg Λ) hx_norm)
            (mul_le_of_le_one_right (norm_nonneg _) (hphase_norm _))
        _ ≤ ‖Λ‖ + ∑' k, ‖Λ (cSingle 𝕜 (k + N) 1)‖ :=
          add_le_add le_rfl
            (norm_tsum_le_tsum_norm (hsum_norm.comp_injective (add_left_injective N)))
    have hL : Tendsto (fun N ↦ ‖α‖ + ∑ k ∈ Finset.range N, ‖Λ (cSingle 𝕜 k 1)‖)
        atTop (𝓝 (‖α‖ + ∑' k, ‖Λ (cSingle 𝕜 k 1)‖)) :=
      tendsto_const_nhds.add hsum_norm.hasSum.tendsto_sum_nat
    have hR : Tendsto (fun N ↦ ‖Λ‖ + ∑' k, ‖Λ (cSingle 𝕜 (k + N) 1)‖)
        atTop (𝓝 (‖Λ‖ + 0)) :=
      tendsto_const_nhds.add (tendsto_sum_nat_add (fun k ↦ ‖Λ (cSingle 𝕜 k 1)‖))
    rw [add_zero] at hR
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hstep)

/-- The subspace `φ ⊂ ℓ_∞` of finitely supported sequences. -/
def finSeqSubmodule : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) where
  carrier := {x | MemFinSeq (x : ℕ → 𝕜)}
  add_mem' {x y} hx hy := (hx.union hy).subset (Function.support_add (x : ℕ → 𝕜) (y : ℕ → 𝕜))
  zero_mem' := by
    change (Function.support ((0 : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜)).Finite
    rw [FunLike.coe_zero, Function.support_zero]
    exact Set.finite_empty
  smul_mem' c {x} hx := hx.subset (Function.support_const_smul_subset c (x : ℕ → 𝕜))

@[simp]
theorem mem_finSeqSubmodule_iff (x : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    x ∈ finSeqSubmodule 𝕜 ↔ MemFinSeq (x : ℕ → 𝕜) := Iff.rfl

/-- Every finitely supported sequence in `ℓ_∞` belongs to `ConvergentSeq 𝕜` (`φ ⊆ c`). -/
theorem finSeqSubmodule_le_convergentSeq : finSeqSubmodule 𝕜 ≤ ConvergentSeq 𝕜 :=
  fun _ hx ↦ hx.memL1Seq.memCSSeq.memC0Seq.memConvergentSeq

end BanachSequenceSpaces

end SequenceSpace
