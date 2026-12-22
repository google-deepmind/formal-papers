module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Matrix.Normed

/-!
# Contractor Networks, Two-Step Operator-Norm Contraction, and Directed Path Depth

This module develops directed contractor network models on finite vertex types, their node-role
trichotomy, two-step operator-norm contraction for the associated propagation matrix, directed path
depth on finite digraphs, nilpotence on directed acyclic networks, and an explicit three-vertex
chain witness:

1. **Contractor networks (`Digraph.ContractorNetwork`)**: a directed graph `G = (V, E)` where an
   arc `digraph.Adj j i` represents a directed dependency from `j` to `i`, a row-substochastic
   weight matrix `W` supported on incoming arcs, exogenous risk scores `r`, propagation exposures
   `α`, and nonnegative loss weights `β`, together with the three-way role partition into pure
   principals (`δ_in(i) = ∅`), intermediaries (`δ_in(i) ≠ ∅ ∧ δ_out(i) ≠ ∅`), and pure obligees
   (`δ_out(i) = ∅`).
2. **Two-step contraction (`Digraph.ContractorNetwork.norm_propMatrix_sq_lt_one`)**: the diagonal
   exposure matrix `A = diag(α)` and propagation operator `A * W` satisfy `‖A * W‖ ≤ 1`,
   `‖(A * W) ^ 2‖ < 1` in the `ℓ_∞`-induced operator norm, and `(A * W) ^ t → 0` as `t → ∞`.
3. **Directed path depth (`Digraph.maxPathLength`)**: maximum length of a simple directed path on a
   finite digraph, walk-length bounds on acyclic digraphs, nilpotence `(A * W) ^ t = 0` for
   `t > d`, and terminal-column support `(A * W) ^ d * (1 - A) = (A * W) ^ d`.
4. **Three-vertex acyclic witness (`Digraph.ContractorNetwork.chainThree`)**: an explicit
   `0 → 1 → 2` chain exhibiting all three node roles, acyclicity, `maxPathLength = 2`,
   `‖A * W‖ = 1`, `‖(A * W) ^ 2‖ = 1 / 2`, and `(A * W) ^ 3 = 0`.

## Main declarations

- `Digraph.ContractorNetwork`
- `Digraph.ContractorNetwork.IsPurePrincipal`, `Digraph.ContractorNetwork.IsPureObligee`,
  `Digraph.ContractorNetwork.IsIntermediary`, `Digraph.ContractorNetwork.IsPrincipal`,
  `Digraph.ContractorNetwork.role_trichotomy`
- `Digraph.ContractorNetwork.exposureMatrix`, `Digraph.ContractorNetwork.propMatrix`,
  `Digraph.ContractorNetwork.norm_propMatrix_sq_lt_one`,
  `Digraph.ContractorNetwork.tendsto_propMatrix_pow_zero`
- `Digraph.maxPathLength`, `Digraph.ContractorNetwork.maxPathLength`,
  `Digraph.ContractorNetwork.propMatrix_pow_eq_zero_of_gt_maxPathLength`,
  `Digraph.ContractorNetwork.propMatrix_pow_maxPathLength_mul_one_sub_exposureMatrix`
- `Digraph.ContractorNetwork.chainThree`, `Digraph.ContractorNetwork.chainThree_isAcyclic`,
  `Digraph.ContractorNetwork.chainThree_roles`,
  `Digraph.ContractorNetwork.chainThree_maxPathLength`,
  `Digraph.ContractorNetwork.chainThree_norm_propMatrix`,
  `Digraph.ContractorNetwork.chainThree_norm_propMatrix_sq`,
  `Digraph.ContractorNetwork.chainThree_propMatrix_pow_three`

## Formalization notes

None.

## References

* Tamara Broderick, Ali Jadbabaie, Vanessa Lin, Manuel Quintero, Arnab Sarker, et al., *Network
  and Risk Analysis of Surety Bonds*, arXiv:2511.05691 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Digraph

open Filter Finset Matrix
open scoped Topology NNReal

/-! ### 1. Contractor Networks and Node Roles -/

/-- A directed contractor network `G = (V, E)` on a finite vertex type `V`, where a directed arc
`digraph.Adj j i` represents a contractual link from principal `j` to obligee `i`, `weight` is
the row-substochastic contract-share matrix `W` supported on incoming arcs, `risk` is the
exogenous idiosyncratic failure probability vector `r`, `exposure` is the network failure
propagation probability vector `α`, and `loss` is the nonnegative loss-given-default vector `β`. -/
@[ext]
structure ContractorNetwork (V : Type*) [Fintype V] where
  /-- Underlying directed contractor graph `G = (V, E)` (`Adj j i` means `(j, i) ∈ E`). -/
  digraph : Digraph V
  /-- Weighted adjacency matrix `W` with entry `weight i j = w_{ij}` for obligee `i` and
  principal `j`. -/
  weight : Matrix V V ℝ
  /-- Idiosyncratic independent failure probability `r_i` for each node `i`. -/
  risk : V → ℝ
  /-- Network-associated failure propagation probability `α_i` for each node `i`. -/
  exposure : V → ℝ
  /-- Financial loss-given-default payout `β_i` for each node `i`. -/
  loss : V → ℝ
  /-- An edge `(j, i) ∈ E` exists if and only if `w_{ij} > 0`. -/
  adj_iff_weight_pos : ∀ i j : V, digraph.Adj j i ↔ 0 < weight i j
  /-- All contract weights are nonnegative. -/
  weight_nonneg : ∀ i j : V, 0 ≤ weight i j
  /-- Incoming weights for every node sum to at most `1` (`W` is row-substochastic). -/
  rowSum_weight_le_one : ∀ i : V, ∑ j : V, weight i j ≤ 1
  /-- Pure principals (`δ_in(i) = ∅`) experience zero network propagation (`α_i = 0`). -/
  exposure_eq_zero_of_purePrincipal :
    ∀ i : V, digraph.inNeighborSet i = ∅ → exposure i = 0
  /-- Pure obligees (`δ_out(i) = ∅`) have incoming contract weights summing to `1`. -/
  rowSum_weight_eq_one_of_pureObligee :
    ∀ i : V, digraph.outNeighborSet i = ∅ → ∑ j : V, weight i j = 1
  /-- Pure obligees (`δ_out(i) = ∅`) have propagation probability `α_i = 1`. -/
  exposure_eq_one_of_pureObligee :
    ∀ i : V, digraph.outNeighborSet i = ∅ → exposure i = 1
  /-- Pure obligees (`δ_out(i) = ∅`) have zero idiosyncratic risk (`r_i = 0`). -/
  risk_eq_zero_of_pureObligee :
    ∀ i : V, digraph.outNeighborSet i = ∅ → risk i = 0
  /-- Pure obligees (`δ_out(i) = ∅`) incur zero direct loss (`β_i = 0`). -/
  loss_eq_zero_of_pureObligee :
    ∀ i : V, digraph.outNeighborSet i = ∅ → loss i = 0
  /-- Every non-pure-obligee (`δ_out(i) ≠ ∅`) has strictly positive idiosyncratic risk. -/
  risk_pos_of_not_pureObligee :
    ∀ i : V, digraph.outNeighborSet i ≠ ∅ → 0 < risk i
  /-- Every non-pure-obligee (`δ_out(i) ≠ ∅`) has idiosyncratic risk strictly below `1`. -/
  risk_lt_one_of_not_pureObligee :
    ∀ i : V, digraph.outNeighborSet i ≠ ∅ → risk i < 1
  /-- Every intermediary (`δ_in(i) ≠ ∅` and `δ_out(i) ≠ ∅`) has `0 < α_i`. -/
  exposure_pos_of_intermediary :
    ∀ i : V, digraph.inNeighborSet i ≠ ∅ → digraph.outNeighborSet i ≠ ∅ → 0 < exposure i
  /-- Every intermediary (`δ_in(i) ≠ ∅` and `δ_out(i) ≠ ∅`) has `α_i < 1`. -/
  exposure_lt_one_of_intermediary :
    ∀ i : V, digraph.inNeighborSet i ≠ ∅ → digraph.outNeighborSet i ≠ ∅ → exposure i < 1
  /-- Financial loss-given-default values are nonnegative (`β_i ≥ 0`). -/
  loss_nonneg : ∀ i : V, 0 ≤ loss i

namespace ContractorNetwork

section Roles

variable {V : Type*} [Fintype V] (net : ContractorNetwork V)

/-- Node `i` is a *pure principal* if it has no incoming edges (`δ_in(i) = ∅`). -/
def IsPurePrincipal (i : V) : Prop :=
  net.digraph.inNeighborSet i = ∅

/-- Definitional unfolding of `IsPurePrincipal`. -/
lemma isPurePrincipal_def (i : V) :
    net.IsPurePrincipal i = (net.digraph.inNeighborSet i = ∅) := by rfl

/-- Characterization of `IsPurePrincipal`. -/
@[simp, grind =]
lemma isPurePrincipal_iff {i : V} :
    net.IsPurePrincipal i ↔ net.digraph.inNeighborSet i = ∅ := by rfl

/-- Node `i` is a *pure obligee* if it has no outgoing edges (`δ_out(i) = ∅`). -/
def IsPureObligee (i : V) : Prop :=
  net.digraph.outNeighborSet i = ∅

/-- Definitional unfolding of `IsPureObligee`. -/
lemma isPureObligee_def (i : V) :
    net.IsPureObligee i = (net.digraph.outNeighborSet i = ∅) := by rfl

/-- Characterization of `IsPureObligee`. -/
@[simp, grind =]
lemma isPureObligee_iff {i : V} :
    net.IsPureObligee i ↔ net.digraph.outNeighborSet i = ∅ := by rfl

/-- Node `i` is an *intermediary* if it has both incoming and outgoing edges. -/
def IsIntermediary (i : V) : Prop :=
  net.digraph.inNeighborSet i ≠ ∅ ∧ net.digraph.outNeighborSet i ≠ ∅

/-- Definitional unfolding of `IsIntermediary`. -/
lemma isIntermediary_def (i : V) :
    net.IsIntermediary i =
      (net.digraph.inNeighborSet i ≠ ∅ ∧ net.digraph.outNeighborSet i ≠ ∅) := by rfl

/-- Characterization of `IsIntermediary`. -/
@[simp, grind =]
lemma isIntermediary_iff {i : V} :
    net.IsIntermediary i ↔
      net.digraph.inNeighborSet i ≠ ∅ ∧ net.digraph.outNeighborSet i ≠ ∅ := by rfl

/-- Node `i` belongs to `N = V \ O` (pure principals and intermediaries) when it is not a pure
obligee (`δ_out(i) ≠ ∅`). -/
def IsPrincipal (i : V) : Prop :=
  ¬ net.IsPureObligee i

/-- Definitional unfolding of `IsPrincipal`. -/
lemma isPrincipal_def (i : V) :
    net.IsPrincipal i = ¬ net.IsPureObligee i := by rfl

/-- Characterization of `IsPrincipal`. -/
@[simp, grind =]
lemma isPrincipal_iff {i : V} :
    net.IsPrincipal i ↔ net.digraph.outNeighborSet i ≠ ∅ := by rfl

/-- Finite set of incoming neighbors `δ_in(i) = {j : V | (j, i) ∈ E}` of node `i`. -/
noncomputable def inNeighborFinset (i : V) : Finset V := by
  classical
  exact Finset.univ.filter fun j ↦ net.digraph.Adj j i

/-- Membership characterization for `inNeighborFinset`. -/
@[simp, grind =]
lemma mem_inNeighborFinset {i j : V} :
    j ∈ net.inNeighborFinset i ↔ net.digraph.Adj j i := by
  classical
  simp [inNeighborFinset]

/-- Finite set of outgoing neighbors `δ_out(i) = {k : V | (i, k) ∈ E}` of node `i`. -/
noncomputable def outNeighborFinset (i : V) : Finset V := by
  classical
  exact Finset.univ.filter fun k ↦ net.digraph.Adj i k

/-- Membership characterization for `outNeighborFinset`. -/
@[simp, grind =]
lemma mem_outNeighborFinset {i k : V} :
    k ∈ net.outNeighborFinset i ↔ net.digraph.Adj i k := by
  classical
  simp [outNeighborFinset]

/-- `inNeighborFinset i` is empty iff `i` is a pure principal. -/
lemma inNeighborFinset_eq_empty_iff {i : V} :
    net.inNeighborFinset i = ∅ ↔ net.IsPurePrincipal i := by
  simp [Finset.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem,
    Digraph.inNeighborSet_def]

/-- `outNeighborFinset i` is empty iff `i` is a pure obligee. -/
lemma outNeighborFinset_eq_empty_iff {i : V} :
    net.outNeighborFinset i = ∅ ↔ net.IsPureObligee i := by
  simp [Finset.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem,
    Digraph.outNeighborSet_def]

/-- Weight `w_{ij}` vanishes whenever `j` is not an in-neighbor of `i`. -/
lemma weight_eq_zero_of_not_adj {i j : V} (h : ¬ net.digraph.Adj j i) :
    net.weight i j = 0 :=
  le_antisymm (not_lt.mp (mt (net.adj_iff_weight_pos i j).mpr h)) (net.weight_nonneg i j)

/-- Summing `w_{ij} * f j` over `δ_in(i)` agrees with summing over all `j : V`. -/
lemma sum_inNeighborFinset_weight_mul (i : V) (f : V → ℝ) :
    ∑ j ∈ net.inNeighborFinset i, net.weight i j * f j = ∑ j : V, net.weight i j * f j := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_inNeighborFinset] at hj
  rw [net.weight_eq_zero_of_not_adj hj, zero_mul]

/-- Every pure obligee has at least one incoming neighbor (`δ_in(i) ≠ ∅`). -/
lemma inNeighborSet_nonempty_of_isPureObligee {i : V} (hi : net.IsPureObligee i) :
    (net.digraph.inNeighborSet i).Nonempty := by
  have hsum : ∑ j : V, net.weight i j = 1 := net.rowSum_weight_eq_one_of_pureObligee i hi
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∀ j : V, net.weight i j = 0 := fun j ↦
    net.weight_eq_zero_of_not_adj fun hadj ↦ by
      have : j ∈ (∅ : Set V) := hemp ▸ hadj
      exact this
  simp [hzero] at hsum

/-- Every pure obligee has a nonempty `inNeighborFinset`. -/
lemma inNeighborFinset_nonempty_of_isPureObligee {i : V} (hi : net.IsPureObligee i) :
    (net.inNeighborFinset i).Nonempty := by
  obtain ⟨j, hj⟩ := net.inNeighborSet_nonempty_of_isPureObligee hi
  exact ⟨j, net.mem_inNeighborFinset.mpr hj⟩

/-- Pure principals and pure obligees are disjoint: no node is isolated. -/
lemma not_isPureObligee_of_isPurePrincipal {i : V} (hi : net.IsPurePrincipal i) :
    ¬ net.IsPureObligee i := fun ho ↦
  (net.inNeighborSet_nonempty_of_isPureObligee ho).ne_empty hi

/-- Every pure principal has outgoing edges (`i ∈ N`). -/
lemma isPrincipal_of_isPurePrincipal {i : V} (hi : net.IsPurePrincipal i) :
    net.IsPrincipal i :=
  net.not_isPureObligee_of_isPurePrincipal hi

/-- Every intermediary belongs to `N = V \ O`. -/
lemma isPrincipal_of_isIntermediary {i : V} (hi : net.IsIntermediary i) :
    net.IsPrincipal i :=
  hi.2

/-- A node belongs to `N` iff it is either a pure principal or an intermediary. -/
lemma isPrincipal_iff_purePrincipal_or_intermediary {i : V} :
    net.IsPrincipal i ↔ net.IsPurePrincipal i ∨ net.IsIntermediary i := by
  simp only [isPrincipal_iff, isPurePrincipal_iff, isIntermediary_iff]
  constructor
  · intro hout
    by_cases hin : net.digraph.inNeighborSet i = ∅
    · exact Or.inl hin
    · exact Or.inr ⟨hin, hout⟩
  · rintro (hin | ⟨_, hout⟩)
    · exact net.not_isPureObligee_of_isPurePrincipal hin
    · exact hout

/-- Exhaustive three-way role partition of any node `i : V`. -/
lemma role_trichotomy (i : V) :
    net.IsPurePrincipal i ∨ net.IsIntermediary i ∨ net.IsPureObligee i := by
  by_cases ho : net.IsPureObligee i
  · exact Or.inr (Or.inr ho)
  · rcases net.isPrincipal_iff_purePrincipal_or_intermediary.mp ho with hp | hm
    · exact Or.inl hp
    · exact Or.inr (Or.inl hm)

/-- Any in-neighbor `j` of a node `i` is not a pure obligee. -/
lemma isPrincipal_of_adj {i j : V} (hadj : net.digraph.Adj j i) :
    net.IsPrincipal j := by
  rw [isPrincipal_iff]
  exact Set.ne_empty_iff_nonempty.mpr ⟨i, hadj⟩

/-- Any node `j` with strictly positive weight `w_{ij} > 0` to `i` is not a pure obligee. -/
lemma isPrincipal_of_weight_pos {i j : V} (hw : 0 < net.weight i j) :
    net.IsPrincipal j :=
  net.isPrincipal_of_adj ((net.adj_iff_weight_pos i j).mpr hw)

/-- Pure principals have zero incoming weights (`w_{ij} = 0` for all `j`). -/
lemma weight_eq_zero_of_isPurePrincipal {i : V} (hi : net.IsPurePrincipal i) (j : V) :
    net.weight i j = 0 :=
  net.weight_eq_zero_of_not_adj fun hadj ↦ by
    have : j ∈ (∅ : Set V) := hi ▸ hadj
    exact this

/-- Every node has exposure `0 ≤ α_i`. -/
lemma exposure_nonneg (i : V) : 0 ≤ net.exposure i := by
  rcases net.role_trichotomy i with hp | hm | ho
  · rw [net.exposure_eq_zero_of_purePrincipal i hp]
  · exact (net.exposure_pos_of_intermediary i hm.1 hm.2).le
  · rw [net.exposure_eq_one_of_pureObligee i ho]; exact zero_le_one

/-- Every node has exposure `α_i ≤ 1`. -/
lemma exposure_le_one (i : V) : net.exposure i ≤ 1 := by
  rcases net.role_trichotomy i with hp | hm | ho
  · rw [net.exposure_eq_zero_of_purePrincipal i hp]; exact zero_le_one
  · exact (net.exposure_lt_one_of_intermediary i hm.1 hm.2).le
  · rw [net.exposure_eq_one_of_pureObligee i ho]

/-- Every non-pure-obligee (`i ∈ N`) has exposure strictly less than `1`. -/
lemma exposure_lt_one_of_isPrincipal {i : V} (hi : net.IsPrincipal i) :
    net.exposure i < 1 := by
  rcases net.isPrincipal_iff_purePrincipal_or_intermediary.mp hi with hp | hm
  · rw [net.exposure_eq_zero_of_purePrincipal i hp]; exact zero_lt_one
  · exact net.exposure_lt_one_of_intermediary i hm.1 hm.2

/-- Every node has idiosyncratic risk `0 ≤ r_i`. -/
lemma risk_nonneg (i : V) : 0 ≤ net.risk i := by
  by_cases ho : net.IsPureObligee i
  · rw [net.risk_eq_zero_of_pureObligee i ho]
  · exact (net.risk_pos_of_not_pureObligee i ho).le

/-- Every node has idiosyncratic risk `r_i < 1`. -/
lemma risk_lt_one (i : V) : net.risk i < 1 := by
  by_cases ho : net.IsPureObligee i
  · rw [net.risk_eq_zero_of_pureObligee i ho]; exact zero_lt_one
  · exact net.risk_lt_one_of_not_pureObligee i ho

/-- Every node has idiosyncratic risk `r_i ≤ 1`. -/
lemma risk_le_one (i : V) : net.risk i ≤ 1 :=
  (net.risk_lt_one i).le

/-- The contract weight matrix `W` is row-substochastic. -/
lemma isRowSubstochastic_weight : net.weight.IsRowSubstochastic :=
  ⟨net.weight_nonneg, net.rowSum_weight_le_one⟩

end Roles

/-! ### 2. Propagation Matrix and Two-Step Operator-Norm Contraction -/

section PropagationMatrix

open scoped Matrix.Norms.Operator

variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- Diagonal exposure matrix `A = diag(α)`. -/
def exposureMatrix : Matrix V V ℝ :=
  Matrix.diagonal net.exposure

/-- Definitional unfolding of `exposureMatrix`. -/
lemma exposureMatrix_def : net.exposureMatrix = Matrix.diagonal net.exposure := by rfl

/-- Diagonal entries of `exposureMatrix` equal `net.exposure`. -/
@[simp, grind =]
lemma exposureMatrix_apply_same (i : V) :
    net.exposureMatrix i i = net.exposure i :=
  Matrix.diagonal_apply_eq net.exposure i

/-- Entrywise formula for `exposureMatrix`. -/
lemma exposureMatrix_apply (i j : V) :
    net.exposureMatrix i j = if i = j then net.exposure i else 0 :=
  Matrix.diagonal_apply net.exposure i j

/-- One-step risk propagation operator `A * W`. -/
def propMatrix : Matrix V V ℝ :=
  net.exposureMatrix * net.weight

/-- Definitional unfolding of `propMatrix`. -/
lemma propMatrix_def : net.propMatrix = net.exposureMatrix * net.weight := by rfl

/-- Entrywise formula `(A * W)_{ij} = α_i * w_{ij}`. -/
@[simp, grind =]
lemma propMatrix_apply (i j : V) :
    net.propMatrix i j = net.exposure i * net.weight i j := by
  rw [propMatrix_def, exposureMatrix_def, Matrix.diagonal_mul]

/-- Every entry of `A * W` is nonnegative. -/
lemma propMatrix_nonneg (i j : V) : 0 ≤ net.propMatrix i j := by
  rw [propMatrix_apply]
  exact mul_nonneg (net.exposure_nonneg i) (net.weight_nonneg i j)

/-- The propagation matrix `A * W` is row-substochastic. -/
lemma isRowSubstochastic_propMatrix : net.propMatrix.IsRowSubstochastic := by
  refine ⟨net.propMatrix_nonneg, fun i ↦ ?_⟩
  calc ∑ j : V, net.propMatrix i j
      = net.exposure i * ∑ j : V, net.weight i j := by
          simp_rw [propMatrix_apply, ← Finset.mul_sum]
    _ ≤ 1 * 1 := mul_le_mul (net.exposure_le_one i) (net.rowSum_weight_le_one i)
          (Finset.sum_nonneg fun j _ ↦ net.weight_nonneg i j) zero_le_one
    _ = 1 := one_mul 1

/-- The `ℓ_∞`-induced operator norm of `A * W` is at most `1`. -/
lemma norm_propMatrix_le_one : ‖net.propMatrix‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast Finset.sup_le fun i _ ↦ by
    have hsum : ∑ j : V, (‖net.propMatrix i j‖₊ : ℝ) ≤ 1 := by
      have heq : ∑ j : V, (‖net.propMatrix i j‖₊ : ℝ) = ∑ j : V, net.propMatrix i j :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [coe_nnNorm, Real.norm_of_nonneg (net.propMatrix_nonneg i j)]
      rw [heq]
      exact net.isRowSubstochastic_propMatrix.rowSum_le_one i
    exact_mod_cast hsum

/-- Every row sum of `(A * W)^2` is strictly less than `1`. -/
lemma rowSum_propMatrix_sq_lt_one (i : V) :
    ∑ j : V, (net.propMatrix ^ 2) i j < 1 := by
  have hrow : ∑ j : V, (net.propMatrix ^ 2) i j ≤
      ∑ k : V, net.exposure k * net.weight i k := by
    calc ∑ j : V, (net.propMatrix ^ 2) i j
        = ∑ j : V, ∑ k : V, net.exposure i * net.weight i k *
            (net.exposure k * net.weight k j) := by
            simp_rw [sq, Matrix.mul_apply, propMatrix_apply]
      _ = net.exposure i * ∑ k : V, net.exposure k * net.weight i k *
            ∑ j : V, net.weight k j := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ 1 * ∑ k : V, net.exposure k * net.weight i k * 1 := by
            refine mul_le_mul (net.exposure_le_one i) (Finset.sum_le_sum fun k _ ↦ ?_)
              (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (net.exposure_nonneg k)
                (net.weight_nonneg i k)) (Finset.sum_nonneg fun j _ ↦ net.weight_nonneg k j))
              zero_le_one
            exact mul_le_mul_of_nonneg_left (net.rowSum_weight_le_one k)
              (mul_nonneg (net.exposure_nonneg k) (net.weight_nonneg i k))
      _ = ∑ k : V, net.exposure k * net.weight i k := by simp
  by_cases hpos : ∃ k : V, 0 < net.weight i k
  · obtain ⟨k₀, hk₀⟩ := hpos
    have hk₀_lt : net.exposure k₀ * net.weight i k₀ < net.weight i k₀ :=
      mul_lt_of_lt_one_left hk₀
        (net.exposure_lt_one_of_isPrincipal (net.isPrincipal_of_weight_pos hk₀))
    have hle : ∀ k : V, net.exposure k * net.weight i k ≤ net.weight i k := fun k ↦
      mul_le_of_le_one_left (net.weight_nonneg i k) (net.exposure_le_one k)
    have hstrict : ∑ k : V, net.exposure k * net.weight i k < ∑ k : V, net.weight i k :=
      Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨k₀, Finset.mem_univ k₀, hk₀_lt⟩
    exact hrow.trans_lt (hstrict.trans_le (net.rowSum_weight_le_one i))
  · push Not at hpos
    have hzero : ∀ k : V, net.weight i k = 0 := fun k ↦
      le_antisymm (hpos k) (net.weight_nonneg i k)
    exact hrow.trans_lt (by simp [hzero])

/-- Two-step operator-norm contraction: `‖(A * W)^2‖ < 1` in the `ℓ_∞`-induced matrix norm. -/
theorem norm_propMatrix_sq_lt_one :
    ‖(net.exposureMatrix * net.weight) ^ 2‖ < 1 := by
  change ‖net.propMatrix ^ 2‖ < 1
  rw [Matrix.linfty_opNorm_def]
  cases isEmpty_or_nonempty V with
  | inl _ => simp
  | inr _ =>
    have hsup : (Finset.univ.sup fun i : V ↦ ∑ j : V, ‖(net.propMatrix ^ 2) i j‖₊) < 1 := by
      rw [Finset.sup_lt_iff zero_lt_one]
      intro i _
      have hnn := net.isRowSubstochastic_propMatrix.pow 2
      have hlt : ∑ j : V, (‖(net.propMatrix ^ 2) i j‖₊ : ℝ) < 1 := by
        have heq : ∑ j : V, (‖(net.propMatrix ^ 2) i j‖₊ : ℝ) =
            ∑ j : V, (net.propMatrix ^ 2) i j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [coe_nnNorm, Real.norm_of_nonneg (hnn.nonneg i j)]
        rw [heq]
        exact net.rowSum_propMatrix_sq_lt_one i
      exact_mod_cast hlt
    exact_mod_cast hsup

private lemma norm_matrix_pow_le (M : Matrix V V ℝ) : ∀ k : ℕ, ‖M ^ k‖ ≤ ‖M‖ ^ k
  | 0 => by
    rw [pow_zero, pow_zero]
    cases isEmpty_or_nonempty V with
    | inl _ => simp [Matrix.linfty_opNorm_def]
    | inr _ => exact norm_one.le
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (norm_matrix_pow_le M k) (norm_nonneg M))

/-- Submultiplicative two-step norm bound `‖(A * W)^t‖ ≤ ‖(A * W)^2‖ ^ (t / 2)`. -/
lemma norm_propMatrix_pow_le (t : ℕ) :
    ‖(net.exposureMatrix * net.weight) ^ t‖ ≤
      ‖(net.exposureMatrix * net.weight) ^ 2‖ ^ (t / 2) := by
  change ‖net.propMatrix ^ t‖ ≤ ‖net.propMatrix ^ 2‖ ^ (t / 2)
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · have ht : t = 2 * (t / 2) := by omega
    conv_lhs => rw [ht, pow_mul]
    exact norm_matrix_pow_le (net.propMatrix ^ 2) (t / 2)
  · have ht : t = 2 * (t / 2) + 1 := by omega
    conv_lhs => rw [ht, pow_add, pow_one, pow_mul]
    calc ‖(net.propMatrix ^ 2) ^ (t / 2) * net.propMatrix‖
        ≤ ‖(net.propMatrix ^ 2) ^ (t / 2)‖ * ‖net.propMatrix‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ ‖(net.propMatrix ^ 2) ^ (t / 2)‖ * 1 :=
          mul_le_mul_of_nonneg_left net.norm_propMatrix_le_one (norm_nonneg _)
      _ = ‖(net.propMatrix ^ 2) ^ (t / 2)‖ := mul_one _
      _ ≤ ‖net.propMatrix ^ 2‖ ^ (t / 2) := norm_matrix_pow_le (net.propMatrix ^ 2) (t / 2)

/-- Powers `(A * W)^t` converge to `0` as `t → ∞`. -/
theorem tendsto_propMatrix_pow_zero :
    Tendsto (fun t : ℕ ↦ (net.exposureMatrix * net.weight) ^ t) atTop (𝓝 0) := by
  have hlt := net.norm_propMatrix_sq_lt_one
  have h0 : 0 ≤ ‖(net.exposureMatrix * net.weight) ^ 2‖ := norm_nonneg _
  have hdiv : Tendsto (fun t : ℕ ↦ t / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun t ht ↦ by omega⟩
  have hgeom : Tendsto (fun t : ℕ ↦ ‖(net.exposureMatrix * net.weight) ^ 2‖ ^ (t / 2))
      atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt).comp hdiv
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) net.norm_propMatrix_pow_le hgeom)

end PropagationMatrix

end ContractorNetwork

/-! ### 3. Directed Path Depth on Finite Digraphs and Acyclic Support -/

section DagDepth

private lemma arrowWalk_vertices_length {V : Type*} {D : Digraph V} {u : V} :
    ∀ {v : V} (p : TauCeti.ArrowWalk D.AdjHom u v), p.vertices.length = p.length + 1
  | _, .nil _ => rfl
  | _, .cons q e => by
    have hcons : (q.cons e).vertices = q.vertices.concat _ :=
      TauCeti.ArrowWalk.vertices_cons q e
    have hlen : (q.cons e).length = q.length + 1 := rfl
    rw [hcons, List.length_concat, arrowWalk_vertices_length q, hlen]

/-- Every simple directed path in a finite digraph has length strictly less than
`Fintype.card V`. -/
lemma length_lt_card_of_isPath {V : Type*} [Fintype V] {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) :
    p.length < Fintype.card V := by
  classical
  have hlen : p.vertices.length = p.length + 1 := arrowWalk_vertices_length p
  have hcard : p.vertices.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup ((TauCeti.ArrowWalk.isPath_def p).mp hp), hlen] at hcard
  omega

/-- Maximum length of a simple directed path in a digraph `D`. -/
noncomputable def maxPathLength {V : Type*} (D : Digraph V) : ℕ :=
  sSup {k : ℕ | ∃ u v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length = k}

/-- Definitional unfolding of `Digraph.maxPathLength`. -/
lemma maxPathLength_def {V : Type*} (D : Digraph V) :
    maxPathLength D =
      sSup {k : ℕ | ∃ u v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length = k} := by
  rfl

private lemma bddAbove_pathLengths {V : Type*} [Finite V] (D : Digraph V) :
    BddAbove
      {k : ℕ | ∃ u v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length = k} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, fun _ ⟨_, _, _, hp, hk⟩ ↦ hk ▸ (length_lt_card_of_isPath hp).le⟩

/-- Every simple directed path in a finite digraph `D` has length at most `maxPathLength D`. -/
lemma length_le_maxPathLength_of_isPath {V : Type*} [Finite V] {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) :
    p.length ≤ maxPathLength D :=
  le_csSup (bddAbove_pathLengths D) ⟨u, v, p, hp, rfl⟩

/-- In an acyclic finite digraph, every directed walk has length at most `maxPathLength D`. -/
lemma length_le_maxPathLength_of_isAcyclic {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    p.length ≤ maxPathLength D :=
  length_le_maxPathLength_of_isPath (hD.isPath_arrowWalk p)

/-- On a nonempty finite digraph, `maxPathLength D` is attained by a simple directed path. -/
lemma exists_isPath_length_eq_maxPathLength {V : Type*} [Finite V] [Nonempty V] (D : Digraph V) :
    ∃ u v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length = maxPathLength D := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : {k : ℕ | ∃ u v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom u v,
      p.IsPath ∧ p.length = k}.Nonempty :=
    ⟨0, v₀, v₀, TauCeti.ArrowWalk.nil v₀, TauCeti.ArrowWalk.isPath_nil v₀, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_pathLengths D)

private lemma arrowWalk_comp_length {V : Type*} {D : Digraph V} {u j : V}
    (p₁ : TauCeti.ArrowWalk D.AdjHom u j) :
    ∀ {i : V} (p₂ : TauCeti.ArrowWalk D.AdjHom j i),
      (p₁.comp p₂).length = p₁.length + p₂.length
  | _, .nil _ => (Nat.add_zero _).symm
  | _, .cons r e => by
    change (p₁.comp r).length + 1 = p₁.length + (r.length + 1)
    rw [arrowWalk_comp_length p₁ r, Nat.add_assoc]

namespace ContractorNetwork

variable {V : Type*} [Fintype V]

/-- Maximum directed path length `d` of the contractor network's underlying digraph. -/
noncomputable def maxPathLength (net : ContractorNetwork V) : ℕ :=
  Digraph.maxPathLength net.digraph

/-- Definitional unfolding of `ContractorNetwork.maxPathLength`. -/
lemma maxPathLength_def (net : ContractorNetwork V) :
    net.maxPathLength = Digraph.maxPathLength net.digraph := by rfl

/-- Every nonempty acyclic contractor network has strictly positive maximum path length `d > 0`. -/
lemma maxPathLength_pos_of_isAcyclic [Nonempty V] (net : ContractorNetwork V)
    (hDAG : net.digraph.IsAcyclic) :
    0 < net.maxPathLength := by
  obtain ⟨i, hi⟩ := hDAG.exists_isSink
  have ho : net.IsPureObligee i := Digraph.isSink_iff_outNeighborSet_eq_empty.mp hi
  obtain ⟨j, hj⟩ := net.inNeighborSet_nonempty_of_isPureObligee ho
  let p : TauCeti.ArrowWalk net.digraph.AdjHom j i :=
    (TauCeti.ArrowWalk.nil j).cons ⟨hj⟩
  have hp : p.IsPath := hDAG.isPath_arrowWalk p
  have hlen : p.length = 1 := rfl
  exact lt_of_lt_of_le (hlen ▸ Nat.one_pos) (length_le_maxPathLength_of_isPath hp)

/-- If `(A * W)^t_{ij} ≠ 0`, there exists a directed walk of length `t` from `j` to `i` in `G`. -/
lemma exists_arrowWalk_of_propMatrix_pow_ne_zero [DecidableEq V] (net : ContractorNetwork V) :
    ∀ {t : ℕ} {i j : V}, (net.propMatrix ^ t) i j ≠ 0 →
      ∃ p : TauCeti.ArrowWalk net.digraph.AdjHom j i, p.length = t
  | 0, i, j, hne => by
    rw [pow_zero, Matrix.one_apply] at hne
    split_ifs at hne with hij
    · subst hij; exact ⟨TauCeti.ArrowWalk.nil i, rfl⟩
    · exact (hne rfl).elim
  | t + 1, i, j, hne => by
    rw [pow_succ', Matrix.mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : net.propMatrix i k ≠ 0 := left_ne_zero_of_mul hk
    have h2 : (net.propMatrix ^ t) k j ≠ 0 := right_ne_zero_of_mul hk
    rw [propMatrix_apply] at h1
    have hwk : 0 < net.weight i k :=
      lt_of_le_of_ne (net.weight_nonneg i k) (right_ne_zero_of_mul h1).symm
    have hadj : net.digraph.Adj k i := (net.adj_iff_weight_pos i k).mpr hwk
    obtain ⟨p, hp⟩ := exists_arrowWalk_of_propMatrix_pow_ne_zero net h2
    refine ⟨p.cons ⟨hadj⟩, ?_⟩
    change p.length + 1 = t + 1
    omega

/-- On a directed acyclic contractor network, `(A * W)^t = 0` for all `t > d`. -/
theorem propMatrix_pow_eq_zero_of_gt_maxPathLength [DecidableEq V] (net : ContractorNetwork V)
    (hDAG : net.digraph.IsAcyclic) {t : ℕ} (ht : net.maxPathLength < t) :
    net.propMatrix ^ t = 0 := by
  ext i j
  by_contra hne
  obtain ⟨p, hp⟩ := net.exists_arrowWalk_of_propMatrix_pow_ne_zero hne
  exact (ht.not_ge (hp ▸ length_le_maxPathLength_of_isAcyclic hDAG p)).elim

/-- On a directed acyclic contractor network, every nonzero column of `(A * W)^d` is a pure
principal (`α_j = 0`), so `(A * W)^d * (1 - A) = (A * W)^d`. -/
theorem propMatrix_pow_maxPathLength_mul_one_sub_exposureMatrix [DecidableEq V]
    (net : ContractorNetwork V) (hDAG : net.digraph.IsAcyclic) :
    net.propMatrix ^ net.maxPathLength * (1 - net.exposureMatrix) =
      net.propMatrix ^ net.maxPathLength := by
  ext i j
  rw [Matrix.mul_sub, Matrix.mul_one, exposureMatrix_def, Matrix.sub_apply, Matrix.mul_diagonal]
  suffices (net.propMatrix ^ net.maxPathLength) i j * net.exposure j = 0 by linarith
  by_cases h0 : (net.propMatrix ^ net.maxPathLength) i j = 0
  · rw [h0, zero_mul]
  · obtain ⟨p, hp⟩ := net.exists_arrowWalk_of_propMatrix_pow_ne_zero h0
    have hpp : net.IsPurePrincipal j := by
      rw [isPurePrincipal_iff, Set.eq_empty_iff_forall_notMem]
      intro u hu
      let q : TauCeti.ArrowWalk net.digraph.AdjHom u i :=
        ((TauCeti.ArrowWalk.nil u).cons ⟨hu⟩).comp p
      have hqlen : q.length = net.maxPathLength + 1 := by
        rw [arrowWalk_comp_length, hp]
        change 1 + net.maxPathLength = net.maxPathLength + 1
        omega
      have hle : q.length ≤ net.maxPathLength := length_le_maxPathLength_of_isAcyclic hDAG q
      omega
    rw [net.exposure_eq_zero_of_purePrincipal j hpp, mul_zero]

/-! ### 4. Concrete Non-Vacuity and Sharpness Witness -/

section Witness

open scoped Matrix.Norms.Operator

private def chainThreeDigraph : Digraph (Fin 3) where
  Adj j i := (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2)

private def chainThreeWeight : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) then 1 else 0

private lemma chainThreeDigraph_adj_iff (i j : Fin 3) :
    chainThreeDigraph.Adj j i ↔ 0 < chainThreeWeight i j := by
  fin_cases i <;> fin_cases j <;> simp [chainThreeDigraph, chainThreeWeight]

private lemma chainThreeDigraph_inNeighborSet_zero :
    chainThreeDigraph.inNeighborSet 0 = ∅ := by
  ext j
  fin_cases j <;> simp [Digraph.inNeighborSet_def, chainThreeDigraph]

private lemma chainThreeDigraph_inNeighborSet_one :
    chainThreeDigraph.inNeighborSet 1 ≠ ∅ := by
  intro h
  have : (0 : Fin 3) ∈ chainThreeDigraph.inNeighborSet 1 := by
    simp [Digraph.inNeighborSet_def, chainThreeDigraph]
  rw [h] at this
  exact this

private lemma chainThreeDigraph_inNeighborSet_two :
    chainThreeDigraph.inNeighborSet 2 ≠ ∅ := by
  intro h
  have : (1 : Fin 3) ∈ chainThreeDigraph.inNeighborSet 2 := by
    simp [Digraph.inNeighborSet_def, chainThreeDigraph]
  rw [h] at this
  exact this

private lemma chainThreeDigraph_outNeighborSet_zero :
    chainThreeDigraph.outNeighborSet 0 ≠ ∅ := by
  intro h
  have : (1 : Fin 3) ∈ chainThreeDigraph.outNeighborSet 0 := by
    simp [Digraph.outNeighborSet_def, chainThreeDigraph]
  rw [h] at this
  exact this

private lemma chainThreeDigraph_outNeighborSet_one :
    chainThreeDigraph.outNeighborSet 1 ≠ ∅ := by
  intro h
  have : (2 : Fin 3) ∈ chainThreeDigraph.outNeighborSet 1 := by
    simp [Digraph.outNeighborSet_def, chainThreeDigraph]
  rw [h] at this
  exact this

private lemma chainThreeDigraph_outNeighborSet_two :
    chainThreeDigraph.outNeighborSet 2 = ∅ := by
  ext k
  fin_cases k <;> simp [Digraph.outNeighborSet_def, chainThreeDigraph]

/-- Three-vertex directed chain contractor network `0 → 1 → 2` with unit incoming weights on
nodes `1` and `2`, exposure vector `![0, 1/2, 1]`, risk `![1/4, 1/4, 0]`, and loss `![1, 1, 0]`. -/
noncomputable def chainThree : ContractorNetwork (Fin 3) where
  digraph := chainThreeDigraph
  weight := chainThreeWeight
  risk := ![1 / 4, 1 / 4, 0]
  exposure := ![0, 1 / 2, 1]
  loss := ![1, 1, 0]
  adj_iff_weight_pos := chainThreeDigraph_adj_iff
  weight_nonneg i j := by
    fin_cases i <;> fin_cases j <;> norm_num [chainThreeWeight]
  rowSum_weight_le_one i := by
    fin_cases i <;> norm_num [Fin.sum_univ_three, chainThreeWeight]
  exposure_eq_zero_of_purePrincipal i hi := by
    fin_cases i
    · rfl
    · exact absurd hi chainThreeDigraph_inNeighborSet_one
    · exact absurd hi chainThreeDigraph_inNeighborSet_two
  rowSum_weight_eq_one_of_pureObligee i hi := by
    fin_cases i
    · exact absurd hi chainThreeDigraph_outNeighborSet_zero
    · exact absurd hi chainThreeDigraph_outNeighborSet_one
    · norm_num [Fin.sum_univ_three, chainThreeWeight]
  exposure_eq_one_of_pureObligee i hi := by
    fin_cases i
    · exact absurd hi chainThreeDigraph_outNeighborSet_zero
    · exact absurd hi chainThreeDigraph_outNeighborSet_one
    · rfl
  risk_eq_zero_of_pureObligee i hi := by
    fin_cases i
    · exact absurd hi chainThreeDigraph_outNeighborSet_zero
    · exact absurd hi chainThreeDigraph_outNeighborSet_one
    · rfl
  loss_eq_zero_of_pureObligee i hi := by
    fin_cases i
    · exact absurd hi chainThreeDigraph_outNeighborSet_zero
    · exact absurd hi chainThreeDigraph_outNeighborSet_one
    · rfl
  risk_pos_of_not_pureObligee i hi := by
    fin_cases i
    · norm_num
    · norm_num
    · exact absurd chainThreeDigraph_outNeighborSet_two hi
  risk_lt_one_of_not_pureObligee i hi := by
    fin_cases i
    · norm_num
    · norm_num
    · exact absurd chainThreeDigraph_outNeighborSet_two hi
  exposure_pos_of_intermediary i hin hout := by
    fin_cases i
    · exact absurd chainThreeDigraph_inNeighborSet_zero hin
    · norm_num
    · exact absurd chainThreeDigraph_outNeighborSet_two hout
  exposure_lt_one_of_intermediary i hin hout := by
    fin_cases i
    · exact absurd chainThreeDigraph_inNeighborSet_zero hin
    · norm_num
    · exact absurd chainThreeDigraph_outNeighborSet_two hout
  loss_nonneg i := by
    fin_cases i <;> norm_num

/-- `chainThree` has an acyclic underlying digraph. -/
lemma chainThree_isAcyclic : chainThree.digraph.IsAcyclic := by
  have hlt : ∀ {x y : Fin 3}, Relation.TransGen chainThree.digraph.Adj x y → x < y := by
    intro x y hxy
    induction hxy with
    | single h =>
      change chainThreeDigraph.Adj _ _ at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ h ih =>
      change chainThreeDigraph.Adj _ _ at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact lt_trans ih (by decide)
      · exact lt_trans ih (by decide)
  intro v hv
  exact (hlt hv).false

/-- `chainThree` exhibits all three node roles: pure principal `0`, intermediary `1`, and
pure obligee `2`. -/
lemma chainThree_roles :
    chainThree.IsPurePrincipal 0 ∧ chainThree.IsIntermediary 1 ∧ chainThree.IsPureObligee 2 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · exact chainThreeDigraph_inNeighborSet_zero
  · exact chainThreeDigraph_inNeighborSet_one
  · exact chainThreeDigraph_outNeighborSet_one
  · exact chainThreeDigraph_outNeighborSet_two

/-- `chainThree` has maximum directed path length `2`. -/
lemma chainThree_maxPathLength : chainThree.maxPathLength = 2 := by
  have hge : 2 ≤ chainThree.maxPathLength := by
    have h01 : chainThree.digraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    have h12 : chainThree.digraph.Adj 1 2 := Or.inr ⟨rfl, rfl⟩
    let p : TauCeti.ArrowWalk chainThree.digraph.AdjHom 0 2 :=
      ((TauCeti.ArrowWalk.nil 0).cons ⟨h01⟩).cons ⟨h12⟩
    have hp : p.IsPath := chainThree_isAcyclic.isPath_arrowWalk p
    have hlen : p.length = 2 := rfl
    rw [← hlen, maxPathLength_def]
    exact length_le_maxPathLength_of_isPath hp
  have hle : chainThree.maxPathLength ≤ 2 := by
    obtain ⟨u, v, p, hp, hlen⟩ := exists_isPath_length_eq_maxPathLength chainThree.digraph
    have hlt := length_lt_card_of_isPath hp
    rw [Fintype.card_fin] at hlt
    rw [maxPathLength_def, ← hlen]
    omega
  omega

/-- `chainThree` saturates the one-step norm bound `‖A * W‖ = 1`. -/
lemma chainThree_norm_propMatrix : ‖chainThree.propMatrix‖ = 1 := by
  rw [Matrix.linfty_opNorm_def]
  have h0 : ∑ j : Fin 3, ‖chainThree.propMatrix 0 j‖₊ = 0 := by
    simp [propMatrix_apply, chainThree, chainThreeWeight]
  have h1 : ∑ j : Fin 3, ‖chainThree.propMatrix 1 j‖₊ = (1 / 2 : ℝ≥0) := by
    simp only [Fin.sum_univ_three, propMatrix_apply]
    ext
    norm_num [chainThree, chainThreeWeight]
  have h2 : ∑ j : Fin 3, ‖chainThree.propMatrix 2 j‖₊ = 1 := by
    simp [Fin.sum_univ_three, propMatrix_apply, chainThree, chainThreeWeight]
  have hsup : (Finset.univ.sup fun i : Fin 3 ↦ ∑ j : Fin 3, ‖chainThree.propMatrix i j‖₊) = 1 := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · fin_cases i
      · exact le_trans (le_of_eq h0) (by norm_num)
      · exact le_trans (le_of_eq h1) (by norm_num)
      · exact le_of_eq h2
    · exact le_trans h2.symm.le
        (Finset.le_sup (f := fun i : Fin 3 ↦ ∑ j : Fin 3, ‖chainThree.propMatrix i j‖₊)
          (Finset.mem_univ 2))
  rw [hsup]
  norm_num

/-- `chainThree` has exact two-step operator norm `‖(A * W)^2‖ = 1 / 2`. -/
lemma chainThree_norm_propMatrix_sq : ‖chainThree.propMatrix ^ 2‖ = 1 / 2 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then (1 / 2 : ℝ) else 0
  have hsq : chainThree.propMatrix ^ 2 = M := by
    ext i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [propMatrix_apply]
    fin_cases i <;> fin_cases j <;> norm_num [M, chainThree, chainThreeWeight]
  rw [Matrix.linfty_opNorm_def, hsq]
  have h0 : ∑ j : Fin 3, ‖M 0 j‖₊ = 0 := by
    simp [M]
  have h1 : ∑ j : Fin 3, ‖M 1 j‖₊ = 0 := by
    simp [M]
  have h2 : ∑ j : Fin 3, ‖M 2 j‖₊ = (1 / 2 : ℝ≥0) := by
    simp only [Fin.sum_univ_three]
    ext
    norm_num [M]
  have hsup : (Finset.univ.sup fun i : Fin 3 ↦ ∑ j : Fin 3, ‖M i j‖₊) = (1 / 2 : ℝ≥0) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · fin_cases i
      · exact le_trans (le_of_eq h0) (by norm_num)
      · exact le_trans (le_of_eq h1) (by norm_num)
      · exact le_of_eq h2
    · exact le_trans h2.symm.le
        (Finset.le_sup (f := fun i : Fin 3 ↦ ∑ j : Fin 3, ‖M i j‖₊) (Finset.mem_univ 2))
  rw [hsup]
  norm_num

/-- `chainThree` exhibits nilpotence at `t = 3 > maxPathLength = 2`. -/
lemma chainThree_propMatrix_pow_three : chainThree.propMatrix ^ 3 = 0 :=
  chainThree.propMatrix_pow_eq_zero_of_gt_maxPathLength chainThree_isAcyclic
    (by rw [chainThree_maxPathLength]; omega)

end Witness

end ContractorNetwork

end DagDepth

end Digraph
