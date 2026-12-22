/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Directed Incidence Matrices, Susceptance Laplacians, and PTDFs

Matrix-level theory for finite directed electrical and flow networks with vertex set `V` and edge
set `E` (`fromNode toNode : E → V`), developing directed edge--vertex incidence matrices,
endpoint-averaging matrices, unit-assignment matrices and zonal aggregation, branch and bus
susceptance matrices, slack-bus Laplacian reduction, zero-padded inverse lifting, and Power
Transfer Distribution Factor (PTDF) recovery and injection-sensitivity derivatives.

## Main declarations

- `ElectricalNetwork.directedIncidenceMatrix`, `ElectricalNetwork.endpointAvgMatrix`,
  `ElectricalNetwork.assignmentMatrix`: directed edge--vertex incidence, endpoint-averaging, and
  unit-assignment matrices with conservation, transpose pairing, and zonal aggregation identities.
- `ElectricalNetwork.lineSusceptanceMatrix`, `ElectricalNetwork.busSusceptanceMatrix`,
  `ElectricalNetwork.busSusceptanceMatrix_eq_incidence_mul`,
  `ElectricalNetwork.isSymm_busSusceptanceMatrix`,
  `ElectricalNetwork.dotProduct_busSusceptanceMatrix_mulVec`: branch susceptance matrix, symmetric
  bus susceptance Laplacian, shift invariance, total balance, and quadratic energy identity.
- `ElectricalNetwork.slackReducedMatrix`, `ElectricalNetwork.slackLiftMatrix`,
  `ElectricalNetwork.slackReducedPTDF`,
  `ElectricalNetwork.busSusceptanceMatrix_mulVec_slackLift_eq`,
  `ElectricalNetwork.slackLiftMatrix_inv_mulVec_busSusceptanceMatrix`,
  `ElectricalNetwork.slackReducedPTDF_mulVec_busSusceptanceMatrix`,
  `ElectricalNetwork.slackReducedPTDF_mulVec_eq_of_sum_eq_zero`,
  `ElectricalNetwork.slackReducedPTDF_bilateral_eq`, `ElectricalNetwork.ptdf_mulVec_add_single`,
  `ElectricalNetwork.hasDerivAt_ptdf_mulVec_add_single`,
  `ElectricalNetwork.ptdf_mulVec_add_bilateral`,
  `ElectricalNetwork.hasDerivAt_ptdf_mulVec_add_bilateral`: slack-bus reduction, zero-padded
  inverse lift, exact DC flow recovery, slack-bus invariance, and sensitivity derivatives.
- Concrete nontrivial witnesses on the two-bus single-line network and the three-bus triangle
  network (`ElectricalNetwork.twoBus_slackReducedPTDF_witness`,
  `ElectricalNetwork.triangle_slackReducedPTDF_witness`).
-/

@[expose] public section

open Matrix

namespace ElectricalNetwork

/-! ### 1. Directed Incidence, Endpoint-Averaging, and Assignment Matrices -/

section Incidence

variable {V E U Z : Type*} [DecidableEq V]

/-- The directed vertex--edge incidence matrix `A ∈ ℝ^{V × E}` with entry `+1` at the head
`toNode l`, `-1` at the tail `fromNode l`, and `0` on self-loops and non-incident pairs. -/
def directedIncidenceMatrix (fromNode toNode : E → V) : Matrix V E ℝ :=
  Matrix.of fun n l ↦ (if n = toNode l then (1 : ℝ) else 0) - (if n = fromNode l then 1 else 0)

theorem directedIncidenceMatrix_def (fromNode toNode : E → V) :
    directedIncidenceMatrix fromNode toNode =
      Matrix.of fun n l ↦
        (if n = toNode l then (1 : ℝ) else 0) - (if n = fromNode l then 1 else 0) := rfl

@[simp, grind =]
theorem directedIncidenceMatrix_apply (fromNode toNode : E → V) (n : V) (l : E) :
    directedIncidenceMatrix fromNode toNode n l =
      (if n = toNode l then (1 : ℝ) else 0) - (if n = fromNode l then 1 else 0) := rfl

/-- A self-loop edge has an identically zero column in `directedIncidenceMatrix`. -/
theorem directedIncidenceMatrix_self_eq_zero {fromNode toNode : E → V} {l : E}
    (hloop : fromNode l = toNode l) (n : V) :
    directedIncidenceMatrix fromNode toNode n l = 0 := by simp [hloop]

/-- At the head of a non-loop edge, `directedIncidenceMatrix` takes the value `1`. -/
theorem directedIncidenceMatrix_apply_toNode {fromNode toNode : E → V} {l : E}
    (hne : fromNode l ≠ toNode l) :
    directedIncidenceMatrix fromNode toNode (toNode l) l = 1 := by simp [hne.symm]

/-- At the tail of a non-loop edge, `directedIncidenceMatrix` takes the value `-1`. -/
theorem directedIncidenceMatrix_apply_fromNode {fromNode toNode : E → V} {l : E}
    (hne : fromNode l ≠ toNode l) :
    directedIncidenceMatrix fromNode toNode (fromNode l) l = -1 := by simp [hne]

/-- Outside the endpoints of edge `l`, `directedIncidenceMatrix` vanishes. -/
theorem directedIncidenceMatrix_apply_of_ne {fromNode toNode : E → V} {n : V} {l : E}
    (hto : n ≠ toNode l) (hfrom : n ≠ fromNode l) :
    directedIncidenceMatrix fromNode toNode n l = 0 := by simp [hto, hfrom]

/-- Every column of `directedIncidenceMatrix` sums to zero. -/
theorem sum_directedIncidenceMatrix_col [Fintype V] (fromNode toNode : E → V) (l : E) :
    ∑ n : V, directedIncidenceMatrix fromNode toNode n l = 0 := by simp [Finset.sum_sub_distrib]

/-- Net nodal flow `A *ᵥ f` sums to zero across all vertices (global flow conservation). -/
theorem sum_directedIncidenceMatrix_mulVec [Fintype V] [Fintype E] (fromNode toNode : E → V)
    (f : E → ℝ) : ∑ n : V, (directedIncidenceMatrix fromNode toNode *ᵥ f) n = 0 := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ ↦ by
    rw [← Finset.sum_mul, sum_directedIncidenceMatrix_col, zero_mul]

/-- The transpose incidence operator computes head-minus-tail potential differences across edges. -/
theorem directedIncidenceMatrix_transpose_mulVec_apply [Fintype V] (fromNode toNode : E → V)
    (π : V → ℝ) (l : E) :
    ((directedIncidenceMatrix fromNode toNode)ᵀ *ᵥ π) l = π (toNode l) - π (fromNode l) := by
  simp only [mulVec, dotProduct, transpose_apply, directedIncidenceMatrix_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Discrete divergence pairing: `π ⬝ᵥ (A *ᵥ f) = ∑ l, (π (toNode l) - π (fromNode l)) * f l`. -/
theorem dotProduct_directedIncidenceMatrix_mulVec [Fintype V] [Fintype E] (fromNode toNode : E → V)
    (π : V → ℝ) (f : E → ℝ) :
    π ⬝ᵥ (directedIncidenceMatrix fromNode toNode *ᵥ f) =
      ∑ l : E, (π (toNode l) - π (fromNode l)) * f l := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, directedIncidenceMatrix_transpose_mulVec_apply]

/-- The endpoint-averaging matrix `M ∈ ℝ^{V × E}` assigning weight `1 / 2` to each endpoint of
every edge (and weight `1` to the unique endpoint of a self-loop). -/
noncomputable def endpointAvgMatrix (fromNode toNode : E → V) : Matrix V E ℝ :=
  Matrix.of fun n l ↦
    ((if n = fromNode l then (1 : ℝ) else 0) + (if n = toNode l then 1 else 0)) / 2

theorem endpointAvgMatrix_def (fromNode toNode : E → V) :
    endpointAvgMatrix fromNode toNode =
      Matrix.of fun n l ↦
        ((if n = fromNode l then (1 : ℝ) else 0) + (if n = toNode l then 1 else 0)) / 2 := rfl

@[simp, grind =]
theorem endpointAvgMatrix_apply (fromNode toNode : E → V) (n : V) (l : E) :
    endpointAvgMatrix fromNode toNode n l =
      ((if n = fromNode l then (1 : ℝ) else 0) + (if n = toNode l then 1 else 0)) / 2 := rfl

/-- Every entry of `endpointAvgMatrix` is nonnegative. -/
theorem endpointAvgMatrix_nonneg (fromNode toNode : E → V) (n : V) (l : E) :
    0 ≤ endpointAvgMatrix fromNode toNode n l := by
  simp only [endpointAvgMatrix_apply]; split_ifs <;> norm_num

/-- Every column of `endpointAvgMatrix` sums to `1`. -/
theorem sum_endpointAvgMatrix_col [Fintype V] (fromNode toNode : E → V) (l : E) :
    ∑ n : V, endpointAvgMatrix fromNode toNode n l = 1 := by
  simp only [endpointAvgMatrix_apply, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  norm_num

/-- Endpoint-averaging preserves the total edge sum: `∑ n, (M *ᵥ loss) n = ∑ l, loss l`. -/
theorem sum_endpointAvgMatrix_mulVec [Fintype V] [Fintype E] (fromNode toNode : E → V)
    (loss : E → ℝ) : ∑ n : V, (endpointAvgMatrix fromNode toNode *ᵥ loss) n = ∑ l : E, loss l := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [← Finset.sum_mul, sum_endpointAvgMatrix_col, one_mul]

/-- The transpose endpoint-averaging operator evaluates the midpoint average of `π` on each edge. -/
theorem endpointAvgMatrix_transpose_mulVec_apply [Fintype V] (fromNode toNode : E → V) (π : V → ℝ)
    (l : E) :
    ((endpointAvgMatrix fromNode toNode)ᵀ *ᵥ π) l = (π (fromNode l) + π (toNode l)) / 2 := by
  simp only [mulVec, dotProduct, transpose_apply, endpointAvgMatrix_apply, div_mul_eq_mul_div,
    ← Finset.sum_div, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Pairing a nodal vector `π` against endpoint-averaged edge quantities evaluates edge midpoints.
-/
theorem dotProduct_endpointAvgMatrix_mulVec [Fintype V] [Fintype E] (fromNode toNode : E → V)
    (π : V → ℝ) (loss : E → ℝ) :
    π ⬝ᵥ (endpointAvgMatrix fromNode toNode *ᵥ loss) =
      ∑ l : E, ((π (fromNode l) + π (toNode l)) / 2) * loss l := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, endpointAvgMatrix_transpose_mulVec_apply]

/-- The unit-assignment matrix `C ∈ ℝ^{V × U}` mapping each element `u : U` to its location
`loc u : V`. -/
def assignmentMatrix (loc : U → V) : Matrix V U ℝ :=
  Matrix.of fun n u ↦ if loc u = n then (1 : ℝ) else 0

theorem assignmentMatrix_def (loc : U → V) :
    assignmentMatrix loc = Matrix.of fun n u ↦ if loc u = n then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem assignmentMatrix_apply (loc : U → V) (n : V) (u : U) :
    assignmentMatrix loc n u = if loc u = n then (1 : ℝ) else 0 := rfl

/-- Every entry of `assignmentMatrix` is nonnegative. -/
theorem assignmentMatrix_nonneg (loc : U → V) (n : V) (u : U) :
    0 ≤ assignmentMatrix loc n u := by
  simp only [assignmentMatrix_apply]; split_ifs <;> norm_num

/-- Every column of `assignmentMatrix` sums to `1`. -/
theorem sum_assignmentMatrix_col [Fintype V] (loc : U → V) (u : U) :
    ∑ n : V, assignmentMatrix loc n u = 1 := by simp

/-- Assigning unit quantities to vertices preserves their total sum. -/
theorem sum_assignmentMatrix_mulVec [Fintype V] [Fintype U] (loc : U → V) (x : U → ℝ) :
    ∑ n : V, (assignmentMatrix loc *ᵥ x) n = ∑ u : U, x u := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [← Finset.sum_mul, sum_assignmentMatrix_col, one_mul]

/-- The transpose assignment matrix pulls back a vertex function along `loc`. -/
theorem assignmentMatrix_transpose_mulVec_apply [Fintype V] (loc : U → V) (π : V → ℝ) (u : U) :
    ((assignmentMatrix loc)ᵀ *ᵥ π) u = π (loc u) := by
  simp only [mulVec, dotProduct, transpose_apply, assignmentMatrix_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Composition of location maps corresponds to multiplication of assignment matrices. -/
theorem assignmentMatrix_mul_assignmentMatrix [Fintype V] [DecidableEq Z] (zone : V → Z)
    (loc : U → V) :
    assignmentMatrix zone * assignmentMatrix loc = assignmentMatrix (zone ∘ loc) := by
  ext z u
  simp only [Matrix.mul_apply, assignmentMatrix_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply]

/-- Zonal aggregation of a directed incidence matrix produces the incidence matrix on zones. -/
theorem assignmentMatrix_mul_directedIncidenceMatrix [Fintype V] [DecidableEq Z] (zone : V → Z)
    (fromNode toNode : E → V) :
    assignmentMatrix zone * directedIncidenceMatrix fromNode toNode =
      directedIncidenceMatrix (zone ∘ fromNode) (zone ∘ toNode) := by
  ext z l
  simp only [Matrix.mul_apply, assignmentMatrix_apply, directedIncidenceMatrix_apply, mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Function.comp_apply, eq_comm (a := z)]

/-- Zonal aggregation of an endpoint-averaging matrix produces the endpoint-averaging matrix on
zones. -/
theorem assignmentMatrix_mul_endpointAvgMatrix [Fintype V] [DecidableEq Z] (zone : V → Z)
    (fromNode toNode : E → V) :
    assignmentMatrix zone * endpointAvgMatrix fromNode toNode =
      endpointAvgMatrix (zone ∘ fromNode) (zone ∘ toNode) := by
  ext z l
  simp only [Matrix.mul_apply, assignmentMatrix_apply, endpointAvgMatrix_apply, ← mul_div_assoc,
    ← Finset.sum_div, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply, eq_comm (a := z)]

end Incidence

/-! ### 2. Branch Susceptance Matrix and Bus Susceptance Laplacian -/

section Susceptance

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The branch susceptance matrix `B_line = diag(b) * (-Aᵀ) ∈ ℝ^{E × V}` mapping nodal phase
angles `θ` to directed edge flows `b l * (θ (fromNode l) - θ (toNode l))`. -/
def lineSusceptanceMatrix (fromNode toNode : E → V) (b : E → ℝ) : Matrix E V ℝ :=
  Matrix.diagonal b * (-(directedIncidenceMatrix fromNode toNode)ᵀ)

theorem lineSusceptanceMatrix_def (fromNode toNode : E → V) (b : E → ℝ) :
    lineSusceptanceMatrix fromNode toNode b =
      Matrix.diagonal b * (-(directedIncidenceMatrix fromNode toNode)ᵀ) := rfl

@[simp, grind =]
theorem lineSusceptanceMatrix_apply (fromNode toNode : E → V) (b : E → ℝ) (l : E) (n : V) :
    lineSusceptanceMatrix fromNode toNode b l n =
      b l * ((if n = fromNode l then (1 : ℝ) else 0) - (if n = toNode l then 1 else 0)) := by
  simp only [lineSusceptanceMatrix_def, diagonal_mul, Matrix.neg_apply, transpose_apply,
    directedIncidenceMatrix_apply, neg_sub]

/-- Applying `lineSusceptanceMatrix` to a nodal potential `θ` yields the DC branch flow
`b l * (θ (fromNode l) - θ (toNode l))` on each edge `l`. -/
theorem lineSusceptanceMatrix_mulVec_apply [Fintype V] (fromNode toNode : E → V) (b : E → ℝ)
    (θ : V → ℝ) (l : E) :
    (lineSusceptanceMatrix fromNode toNode b *ᵥ θ) l = b l * (θ (fromNode l) - θ (toNode l)) := by
  simp only [lineSusceptanceMatrix_def, ← mulVec_mulVec, mulVec_diagonal, neg_mulVec, Pi.neg_apply,
    directedIncidenceMatrix_transpose_mulVec_apply]
  ring

/-- Constant nodal angles produce zero branch flows. -/
theorem lineSusceptanceMatrix_mulVec_const [Fintype V] (fromNode toNode : E → V) (b : E → ℝ)
    (c : ℝ) : lineSusceptanceMatrix fromNode toNode b *ᵥ (fun _ ↦ c) = 0 := by
  ext l; simp [lineSusceptanceMatrix_mulVec_apply]

/-- Shifting all nodal angles by a uniform constant leaves all branch flows unchanged. -/
theorem lineSusceptanceMatrix_mulVec_add_const [Fintype V] (fromNode toNode : E → V) (b : E → ℝ)
    (θ : V → ℝ) (c : ℝ) :
    lineSusceptanceMatrix fromNode toNode b *ᵥ (fun n ↦ θ n + c) =
      lineSusceptanceMatrix fromNode toNode b *ᵥ θ := by
  ext l; simp only [lineSusceptanceMatrix_mulVec_apply]; ring

/-- The bus susceptance Laplacian `B_bus = (-A) * B_line ∈ ℝ^{V × V}` mapping nodal phase angles
`θ` to net outgoing DC power injections at each bus. -/
def busSusceptanceMatrix (fromNode toNode : E → V) (b : E → ℝ) : Matrix V V ℝ :=
  (-directedIncidenceMatrix fromNode toNode) * lineSusceptanceMatrix fromNode toNode b

theorem busSusceptanceMatrix_def (fromNode toNode : E → V) (b : E → ℝ) :
    busSusceptanceMatrix fromNode toNode b =
      (-directedIncidenceMatrix fromNode toNode) * lineSusceptanceMatrix fromNode toNode b := rfl

/-- Weighted incidence factorization `B_bus = A * diag(b) * Aᵀ`. -/
theorem busSusceptanceMatrix_eq_incidence_mul (fromNode toNode : E → V) (b : E → ℝ) :
    busSusceptanceMatrix fromNode toNode b =
      directedIncidenceMatrix fromNode toNode * Matrix.diagonal b *
        (directedIncidenceMatrix fromNode toNode)ᵀ := by
  rw [busSusceptanceMatrix_def, lineSusceptanceMatrix_def, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- The bus susceptance matrix equals its own transpose. -/
theorem busSusceptanceMatrix_transpose (fromNode toNode : E → V) (b : E → ℝ) :
    (busSusceptanceMatrix fromNode toNode b)ᵀ = busSusceptanceMatrix fromNode toNode b := by
  rw [busSusceptanceMatrix_eq_incidence_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- The bus susceptance matrix `B_bus` is symmetric. -/
theorem isSymm_busSusceptanceMatrix (fromNode toNode : E → V) (b : E → ℝ) :
    (busSusceptanceMatrix fromNode toNode b).IsSymm :=
  busSusceptanceMatrix_transpose fromNode toNode b

/-- Coordinatewise net DC injection leaving bus `n` under phase angles `θ`. -/
theorem busSusceptanceMatrix_mulVec_apply [Fintype V] (fromNode toNode : E → V) (b : E → ℝ)
    (θ : V → ℝ) (n : V) :
    (busSusceptanceMatrix fromNode toNode b *ᵥ θ) n =
      ∑ l : E,
        ((if n = fromNode l then (1 : ℝ) else 0) - (if n = toNode l then 1 else 0)) *
          (b l * (θ (fromNode l) - θ (toNode l))) := by
  rw [busSusceptanceMatrix_def, ← mulVec_mulVec, neg_mulVec, Pi.neg_apply, mulVec, dotProduct,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [directedIncidenceMatrix_apply, lineSusceptanceMatrix_mulVec_apply]; ring

/-- Constant nodal angles lie in the kernel of `busSusceptanceMatrix`. -/
theorem busSusceptanceMatrix_mulVec_const [Fintype V] (fromNode toNode : E → V) (b : E → ℝ)
    (c : ℝ) : busSusceptanceMatrix fromNode toNode b *ᵥ (fun _ ↦ c) = 0 := by
  rw [busSusceptanceMatrix_def, ← mulVec_mulVec, lineSusceptanceMatrix_mulVec_const, mulVec_zero]

/-- Shifting all nodal angles by a uniform constant leaves net bus injections unchanged. -/
theorem busSusceptanceMatrix_mulVec_add_const [Fintype V] (fromNode toNode : E → V) (b : E → ℝ)
    (θ : V → ℝ) (c : ℝ) :
    busSusceptanceMatrix fromNode toNode b *ᵥ (fun n ↦ θ n + c) =
      busSusceptanceMatrix fromNode toNode b *ᵥ θ := by
  rw [busSusceptanceMatrix_def, ← mulVec_mulVec, lineSusceptanceMatrix_mulVec_add_const,
    mulVec_mulVec]

/-- Net bus power injections `B_bus *ᵥ θ` sum to zero across all buses. -/
theorem sum_busSusceptanceMatrix_mulVec [Fintype V] (fromNode toNode : E → V) (b : E → ℝ)
    (θ : V → ℝ) : ∑ n : V, (busSusceptanceMatrix fromNode toNode b *ᵥ θ) n = 0 := by
  rw [busSusceptanceMatrix_def, ← mulVec_mulVec, neg_mulVec]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, sum_directedIncidenceMatrix_mulVec, neg_zero]

/-- Every column of `busSusceptanceMatrix` sums to zero. -/
theorem sum_busSusceptanceMatrix_col [Fintype V] (fromNode toNode : E → V) (b : E → ℝ) (m : V) :
    ∑ n : V, busSusceptanceMatrix fromNode toNode b n m = 0 := by
  simpa [mulVec_single] using
    sum_busSusceptanceMatrix_mulVec fromNode toNode b (Pi.single m (1 : ℝ))

/-- Every row of `busSusceptanceMatrix` sums to zero. -/
theorem sum_busSusceptanceMatrix_row [Fintype V] (fromNode toNode : E → V) (b : E → ℝ) (n : V) :
    ∑ m : V, busSusceptanceMatrix fromNode toNode b n m = 0 := by
  have hsymm : ∀ m : V, busSusceptanceMatrix fromNode toNode b n m =
      busSusceptanceMatrix fromNode toNode b m n := fun m ↦ by
    simpa [transpose_apply] using
      congrFun (congrFun (busSusceptanceMatrix_transpose fromNode toNode b).symm n) m
  simpa only [hsymm] using sum_busSusceptanceMatrix_col fromNode toNode b n

/-- Quadratic Dirichlet energy identity for the bus susceptance Laplacian:
`θ ⬝ᵥ (B_bus *ᵥ θ) = ∑ l, b l * (θ (fromNode l) - θ (toNode l)) ^ 2`. -/
theorem dotProduct_busSusceptanceMatrix_mulVec [Fintype V] (fromNode toNode : E → V) (b : E → ℝ)
    (θ : V → ℝ) :
    θ ⬝ᵥ (busSusceptanceMatrix fromNode toNode b *ᵥ θ) =
      ∑ l : E, b l * (θ (fromNode l) - θ (toNode l)) ^ 2 := by
  rw [busSusceptanceMatrix_def, ← mulVec_mulVec, neg_mulVec, dotProduct_neg,
    dotProduct_directedIncidenceMatrix_mulVec, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [lineSusceptanceMatrix_mulVec_apply]; ring

/-- When all branch susceptances are nonnegative, `busSusceptanceMatrix` is positive semidefinite.
-/
theorem dotProduct_busSusceptanceMatrix_mulVec_nonneg [Fintype V] {fromNode toNode : E → V}
    {b : E → ℝ} (hb : ∀ l, 0 ≤ b l) (θ : V → ℝ) :
    0 ≤ θ ⬝ᵥ (busSusceptanceMatrix fromNode toNode b *ᵥ θ) := by
  rw [dotProduct_busSusceptanceMatrix_mulVec]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hb l) (sq_nonneg _)

end Susceptance

/-! ### 3. Slack-Bus Reduction, Zero-Padded Inverse Lifting, and PTDF Matrices -/

section SlackReduced

variable {V : Type*}

/-- Principal submatrix of `M ∈ ℝ^{V × V}` obtained by deleting row `s` and column `s`. -/
def slackReducedMatrix (M : Matrix V V ℝ) (s : V) :
    Matrix {v : V // v ≠ s} {v : V // v ≠ s} ℝ :=
  M.submatrix Subtype.val Subtype.val

theorem slackReducedMatrix_def (M : Matrix V V ℝ) (s : V) :
    slackReducedMatrix M s = M.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem slackReducedMatrix_apply (M : Matrix V V ℝ) (s : V) (i j : {v : V // v ≠ s}) :
    slackReducedMatrix M s i j = M i.val j.val := rfl

/-- Taking the transpose commutes with slack-bus row/column deletion. -/
theorem slackReducedMatrix_transpose (M : Matrix V V ℝ) (s : V) :
    (slackReducedMatrix M s)ᵀ = slackReducedMatrix Mᵀ s := rfl

/-- Deleting row `s` and column `s` from a symmetric matrix preserves symmetry. -/
theorem isSymm_slackReducedMatrix {M : Matrix V V ℝ} (hM : M.IsSymm) (s : V) :
    (slackReducedMatrix M s).IsSymm := by
  ext i j; exact congrFun (congrFun hM i.val) j.val

end SlackReduced

section SlackLift

variable {V : Type*} [DecidableEq V]

/-- Zero-padded lift of a reduced matrix `R` on `{v // v ≠ s}` back to `V × V`, placing zeros in
row `s` and column `s`. -/
def slackLiftMatrix (s : V) (R : Matrix {v : V // v ≠ s} {v : V // v ≠ s} ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if hi : i ≠ s then if hj : j ≠ s then R ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

theorem slackLiftMatrix_def (s : V) (R : Matrix {v : V // v ≠ s} {v : V // v ≠ s} ℝ) :
    slackLiftMatrix s R =
      Matrix.of fun i j ↦
        if hi : i ≠ s then if hj : j ≠ s then R ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := rfl

@[simp, grind =]
theorem slackLiftMatrix_apply (s : V) (R : Matrix {v : V // v ≠ s} {v : V // v ≠ s} ℝ) (i j : V) :
    slackLiftMatrix s R i j =
      if hi : i ≠ s then if hj : j ≠ s then R ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := rfl

/-- Every entry in the slack row of `slackLiftMatrix s R` vanishes. -/
theorem slackLiftMatrix_apply_slack_left (s : V) (R : Matrix {v : V // v ≠ s} {v : V // v ≠ s} ℝ)
    (j : V) : slackLiftMatrix s R s j = 0 := by simp

/-- Every entry in the slack column of `slackLiftMatrix s R` vanishes. -/
theorem slackLiftMatrix_apply_slack_right (s : V) (R : Matrix {v : V // v ≠ s} {v : V // v ≠ s} ℝ)
    (i : V) : slackLiftMatrix s R i s = 0 := by simp

/-- Away from the slack bus `s`, `slackLiftMatrix s R` recovers the entries of `R`. -/
theorem slackLiftMatrix_apply_ne (s : V) (R : Matrix {v : V // v ≠ s} {v : V // v ≠ s} ℝ)
    {i j : V} (hi : i ≠ s) (hj : j ≠ s) :
    slackLiftMatrix s R i j = R ⟨i, hi⟩ ⟨j, hj⟩ := by simp [hi, hj]

@[simp, grind =]
theorem slackReducedMatrix_slackLiftMatrix (s : V)
    (R : Matrix {v : V // v ≠ s} {v : V // v ≠ s} ℝ) :
    slackReducedMatrix (slackLiftMatrix s R) s = R := by ext i j; simp [i.property, j.property]

/-- Taking the transpose commutes with zero-padded lifting. -/
theorem slackLiftMatrix_transpose (s : V) (R : Matrix {v : V // v ≠ s} {v : V // v ≠ s} ℝ) :
    (slackLiftMatrix s R)ᵀ = slackLiftMatrix s Rᵀ := by
  ext i j
  by_cases hi : i = s
  · subst hi; simp
  · by_cases hj : j = s
    · subst hj; simp
    · simp [hi, hj]

@[simp, grind =]
theorem slackLiftMatrix_mulVec_slack [Fintype V] (s : V)
    (R : Matrix {v : V // v ≠ s} {v : V // v ≠ s} ℝ) (P : V → ℝ) :
    (slackLiftMatrix s R *ᵥ P) s = 0 := by simp [mulVec, dotProduct]

private lemma sum_univ_eq_sum_subtype_ne [Fintype V] (s : V) (f : V → ℝ) (hs : f s = 0) :
    ∑ j : V, f j = ∑ j : {v : V // v ≠ s}, f j.val := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), hs, zero_add]
  exact Finset.sum_subtype (Finset.univ.erase s) (p := (· ≠ s)) (fun x ↦ by simp) f

/-- On non-slack vertices `i ≠ s`, `slackLiftMatrix s R *ᵥ P` agrees with applying `R` to the
restriction of `P` to `{v // v ≠ s}`. -/
theorem slackLiftMatrix_mulVec_of_ne [Fintype V] (s : V)
    (R : Matrix {v : V // v ≠ s} {v : V // v ≠ s} ℝ) (P : V → ℝ) {i : V} (hi : i ≠ s) :
    (slackLiftMatrix s R *ᵥ P) i = (R *ᵥ fun j : {v : V // v ≠ s} ↦ P j.val) ⟨i, hi⟩ := by
  simp only [mulVec, dotProduct]
  rw [sum_univ_eq_sum_subtype_ne s (fun j ↦ slackLiftMatrix s R i j * P j) (by simp)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [slackLiftMatrix_apply_ne s R hi j.property]

end SlackLift

section SlackPTDF

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The slack-reduced Power Transfer Distribution Factor (PTDF) matrix with slack bus `s`,
defined by `B_line * slackLiftMatrix s (slackReducedMatrix B_bus s)⁻¹`. -/
noncomputable def slackReducedPTDF (fromNode toNode : E → V) (b : E → ℝ) (s : V) : Matrix E V ℝ :=
  lineSusceptanceMatrix fromNode toNode b *
    slackLiftMatrix s (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s)⁻¹

theorem slackReducedPTDF_def (fromNode toNode : E → V) (b : E → ℝ) (s : V) :
    slackReducedPTDF fromNode toNode b s =
      lineSusceptanceMatrix fromNode toNode b *
        slackLiftMatrix s (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s)⁻¹ := rfl

@[simp, grind =]
theorem slackReducedPTDF_col_slack (fromNode toNode : E → V) (b : E → ℝ) (s : V) (l : E) :
    slackReducedPTDF fromNode toNode b s l s = 0 := by
  simp [slackReducedPTDF_def, Matrix.mul_apply]

/-- For any balanced bus injection vector `P` (`∑ n, P n = 0`), when the slack-reduced bus
susceptance matrix is nonsingular, the zero-padded inverse lift produces a nodal phase angle vector
whose net bus injections recover `P` at every bus including the slack bus `s`. -/
theorem busSusceptanceMatrix_mulVec_slackLift_eq {fromNode toNode : E → V} {b : E → ℝ} {s : V}
    (hdet : IsUnit (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s).det)
    {P : V → ℝ} (hbal : ∑ n : V, P n = 0) :
    busSusceptanceMatrix fromNode toNode b *ᵥ
        (slackLiftMatrix s (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s)⁻¹ *ᵥ P) =
      P := by
  set B := busSusceptanceMatrix fromNode toNode b
  set R := slackReducedMatrix B s
  set θ := slackLiftMatrix s R⁻¹ *ᵥ P
  have hne : ∀ i : V, i ≠ s → (B *ᵥ θ) i = P i := fun i hi ↦ by
    have hmul : (B *ᵥ θ) i = (R *ᵥ fun j : {v : V // v ≠ s} ↦ θ j.val) ⟨i, hi⟩ := by
      simp only [mulVec, dotProduct]
      rw [sum_univ_eq_sum_subtype_ne s (fun j ↦ B i j * θ j) (by simp [θ])]; rfl
    have hθ_red : (fun j : {v : V // v ≠ s} ↦ θ j.val) =
      R⁻¹ *ᵥ fun j : {v : V // v ≠ s} ↦ P j.val :=
      funext fun j ↦ slackLiftMatrix_mulVec_of_ne s R⁻¹ P j.property
    rw [hmul, hθ_red, mulVec_mulVec, Matrix.mul_nonsing_inv R hdet, one_mulVec]
  ext i
  by_cases hi : i = s
  · subst hi
    have hsumB : ∑ n : V, (B *ᵥ θ) n = 0 := sum_busSusceptanceMatrix_mulVec fromNode toNode b θ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsumB hbal
    have herase : ∑ n ∈ Finset.univ.erase i, (B *ᵥ θ) n = ∑ n ∈ Finset.univ.erase i, P n :=
      Finset.sum_congr rfl fun n hn ↦ hne n (Finset.mem_erase.mp hn).1
    linarith
  · exact hne i hi

/-- Applying the zero-padded reduced inverse to `B_bus *ᵥ θ` recovers the slack-grounded phase
angles `fun n ↦ θ n - θ s`. -/
theorem slackLiftMatrix_inv_mulVec_busSusceptanceMatrix {fromNode toNode : E → V} {b : E → ℝ}
    {s : V} (hdet : IsUnit (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s).det)
    (θ : V → ℝ) :
    slackLiftMatrix s (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s)⁻¹ *ᵥ
        (busSusceptanceMatrix fromNode toNode b *ᵥ θ) =
      fun n ↦ θ n - θ s := by
  set B := busSusceptanceMatrix fromNode toNode b
  set R := slackReducedMatrix B s
  let θ' : V → ℝ := fun n ↦ θ n - θ s
  have hBθ : B *ᵥ θ' = B *ᵥ θ := by
    simpa [θ', sub_eq_add_neg] using
      busSusceptanceMatrix_mulVec_add_const fromNode toNode b θ (-θ s)
  ext i
  by_cases hi : i = s
  · subst hi; simp
  · rw [slackLiftMatrix_mulVec_of_ne s R⁻¹ (B *ᵥ θ) hi]
    have hred : (fun j : {v : V // v ≠ s} ↦ (B *ᵥ θ) j.val) =
        R *ᵥ fun j : {v : V // v ≠ s} ↦ θ' j.val := by
      ext j
      rw [← hBθ]; simp only [mulVec, dotProduct]
      rw [sum_univ_eq_sum_subtype_ne s (fun k ↦ B j.val k * θ' k) (by simp [θ'])]; rfl
    rw [hred, mulVec_mulVec, Matrix.nonsing_inv_mul R hdet, one_mulVec]

/-- Exact DC flow recovery: when the slack-reduced bus susceptance matrix is nonsingular,
`PTDF *ᵥ (B_bus *ᵥ θ) = B_line *ᵥ θ` for every nodal angle vector `θ`. -/
theorem slackReducedPTDF_mulVec_busSusceptanceMatrix {fromNode toNode : E → V} {b : E → ℝ} {s : V}
    (hdet : IsUnit (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s).det)
    (θ : V → ℝ) :
    slackReducedPTDF fromNode toNode b s *ᵥ (busSusceptanceMatrix fromNode toNode b *ᵥ θ) =
      lineSusceptanceMatrix fromNode toNode b *ᵥ θ := by
  rw [slackReducedPTDF_def, ← mulVec_mulVec,
    slackLiftMatrix_inv_mulVec_busSusceptanceMatrix hdet θ]
  simpa [sub_eq_add_neg] using lineSusceptanceMatrix_mulVec_add_const fromNode toNode b θ (-θ s)

/-- Slack-bus invariance on balanced injections: any two nonsingular slack choices `s₁` and `s₂`
produce identical DC branch flows for every balanced bus injection vector `P`. -/
theorem slackReducedPTDF_mulVec_eq_of_sum_eq_zero {fromNode toNode : E → V} {b : E → ℝ}
    {s₁ s₂ : V}
    (hdet₁ : IsUnit (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s₁).det)
    (hdet₂ : IsUnit (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s₂).det)
    {P : V → ℝ} (hbal : ∑ n : V, P n = 0) :
    slackReducedPTDF fromNode toNode b s₁ *ᵥ P = slackReducedPTDF fromNode toNode b s₂ *ᵥ P := by
  set θ₁ := slackLiftMatrix s₁
    (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s₁)⁻¹ *ᵥ P
  have hP : busSusceptanceMatrix fromNode toNode b *ᵥ θ₁ = P :=
    busSusceptanceMatrix_mulVec_slackLift_eq hdet₁ hbal
  rw [← hP, slackReducedPTDF_mulVec_busSusceptanceMatrix hdet₁ θ₁,
    slackReducedPTDF_mulVec_busSusceptanceMatrix hdet₂ θ₁]

end SlackPTDF

section Sensitivity

variable {V E : Type*} [DecidableEq V]

private lemma update_bilateral_eq_add {n₁ n₂ : V} (hn : n₁ ≠ n₂) (t : ℝ) :
    Function.update (Function.update (0 : V → ℝ) n₁ t) n₂ (-t) =
      Function.update (0 : V → ℝ) n₁ t + Function.update (0 : V → ℝ) n₂ (-t) := by
  ext v
  by_cases hv₂ : v = n₂
  · subst hv₂; simp [hn.symm]
  · by_cases hv₁ : v = n₁
    · subst hv₁; simp [hv₂]
    · simp [hv₁, hv₂]

variable [Fintype V]

/-- Adding a single-bus perturbation `t` at bus `n` shifts line flow `l` by `PTDF l n * t`. -/
theorem ptdf_mulVec_add_single (PTDF : Matrix E V ℝ) (P : V → ℝ) (n : V) (l : E) (t : ℝ) :
    (PTDF *ᵥ (P + Function.update (0 : V → ℝ) n t)) l = (PTDF *ᵥ P) l + PTDF l n * t := by
  rw [mulVec_add, Pi.add_apply]; congr 1; simp [mulVec, dotProduct, Function.update_apply]

/-- Derivative of line flow `l` with respect to a single-bus injection perturbation at bus `n` is
`PTDF l n`. -/
theorem hasDerivAt_ptdf_mulVec_add_single (PTDF : Matrix E V ℝ) (P : V → ℝ) (n : V) (l : E)
    (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (PTDF *ᵥ (P + Function.update (0 : V → ℝ) n t)) l) (PTDF l n) t₀ := by
  rw [show (fun t : ℝ ↦ (PTDF *ᵥ (P + Function.update (0 : V → ℝ) n t)) l) =
      fun t : ℝ ↦ (PTDF *ᵥ P) l + PTDF l n * t from
    funext fun t ↦ ptdf_mulVec_add_single PTDF P n l t]
  simpa using ((hasDerivAt_id t₀).const_mul (PTDF l n)).const_add ((PTDF *ᵥ P) l)

private lemma sum_update_bilateral_eq_zero {n₁ n₂ : V} (hn : n₁ ≠ n₂) (t : ℝ) :
    ∑ n : V, Function.update (Function.update (0 : V → ℝ) n₁ t) n₂ (-t) n = 0 := by
  rw [update_bilateral_eq_add hn]; simp [Finset.sum_add_distrib, Function.update_apply]

/-- Adding a bilateral transfer `t` from `n₁` to a distinct bus `n₂` shifts line flow `l` by
`(PTDF l n₁ - PTDF l n₂) * t`. -/
theorem ptdf_mulVec_add_bilateral (PTDF : Matrix E V ℝ) (P : V → ℝ) {n₁ n₂ : V} (hn : n₁ ≠ n₂)
    (l : E) (t : ℝ) :
    (PTDF *ᵥ (P + Function.update (Function.update (0 : V → ℝ) n₁ t) n₂ (-t))) l =
      (PTDF *ᵥ P) l + (PTDF l n₁ - PTDF l n₂) * t := by
  rw [update_bilateral_eq_add hn, ← add_assoc, ptdf_mulVec_add_single, ptdf_mulVec_add_single]; ring

/-- Derivative of line flow `l` with respect to a bilateral transfer from `n₁` to a distinct bus
`n₂` is `PTDF l n₁ - PTDF l n₂`. -/
theorem hasDerivAt_ptdf_mulVec_add_bilateral (PTDF : Matrix E V ℝ) (P : V → ℝ) {n₁ n₂ : V}
    (hn : n₁ ≠ n₂) (l : E) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        (PTDF *ᵥ (P + Function.update (Function.update (0 : V → ℝ) n₁ t) n₂ (-t))) l)
      (PTDF l n₁ - PTDF l n₂) t₀ := by
  rw [show (fun t : ℝ ↦
        (PTDF *ᵥ (P + Function.update (Function.update (0 : V → ℝ) n₁ t) n₂ (-t))) l) =
      fun t : ℝ ↦ (PTDF *ᵥ P) l + (PTDF l n₁ - PTDF l n₂) * t from
    funext fun t ↦ ptdf_mulVec_add_bilateral PTDF P hn l t]
  simpa using ((hasDerivAt_id t₀).const_mul (PTDF l n₁ - PTDF l n₂)).const_add ((PTDF *ᵥ P) l)

/-- Pairwise PTDF differences `PTDF l n₁ - PTDF l n₂` (bilateral transfer sensitivities) are
independent of the choice of nonsingular slack bus. -/
theorem slackReducedPTDF_bilateral_eq [Fintype E] [DecidableEq E] {fromNode toNode : E → V}
    {b : E → ℝ} {s₁ s₂ : V}
    (hdet₁ : IsUnit (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s₁).det)
    (hdet₂ : IsUnit (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s₂).det)
    {n₁ n₂ : V} (hn : n₁ ≠ n₂) (l : E) :
    slackReducedPTDF fromNode toNode b s₁ l n₁ - slackReducedPTDF fromNode toNode b s₁ l n₂ =
      slackReducedPTDF fromNode toNode b s₂ l n₁ - slackReducedPTDF fromNode toNode b s₂ l n₂ := by
  have h := congrFun (slackReducedPTDF_mulVec_eq_of_sum_eq_zero hdet₁ hdet₂
    (sum_update_bilateral_eq_zero hn 1)) l
  have h1 := ptdf_mulVec_add_bilateral (slackReducedPTDF fromNode toNode b s₁) 0 hn l 1
  have h2 := ptdf_mulVec_add_bilateral (slackReducedPTDF fromNode toNode b s₂) 0 hn l 1
  simp only [zero_add, mulVec_zero, Pi.zero_apply, mul_one] at h1 h2
  rw [h1, h2] at h
  exact h

end Sensitivity

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- On the two-bus single-line network (`0 → 1`) with nonzero susceptance `b₀`, the slack-reduced
bus susceptance matrix at bus `0` is nonsingular, the PTDF is `[0, -1]`, and the induced DC flow
recovers `b₀ * (θ 0 - θ 1)`. -/
theorem twoBus_slackReducedPTDF_witness {b₀ : ℝ} (hb₀ : b₀ ≠ 0) :
    let fromNode : Fin 1 → Fin 2 := fun _ ↦ 0
    let toNode : Fin 1 → Fin 2 := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ b₀
    IsUnit (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) 0).det ∧
      slackReducedPTDF fromNode toNode b 0 0 0 = 0 ∧
      slackReducedPTDF fromNode toNode b 0 0 1 = -1 ∧
      ∀ θ : Fin 2 → ℝ,
        (slackReducedPTDF fromNode toNode b 0 *ᵥ
          (busSusceptanceMatrix fromNode toNode b *ᵥ θ)) 0 = b₀ * (θ 0 - θ 1) := by
  intro fromNode toNode b
  set B := busSusceptanceMatrix fromNode toNode b
  set R := slackReducedMatrix B 0
  have huniv : (Finset.univ : Finset {v : Fin 2 // v ≠ 0}) = {⟨1, by decide⟩} := by
    ext ⟨v, hv⟩; fin_cases v
    · exact absurd rfl hv
    · simp
  have hB11 : B 1 1 = b₀ := by
    rw [show B = busSusceptanceMatrix fromNode toNode b from rfl, busSusceptanceMatrix_def,
      Matrix.mul_apply]; simp [fromNode, toNode, b]
  let M : Matrix {v : Fin 2 // v ≠ 0} {v : Fin 2 // v ≠ 0} ℝ := Matrix.of fun _ _ ↦ b₀⁻¹
  have hRM : R * M = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.mul_apply, Matrix.one_apply, huniv, Finset.sum_singleton]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | exact absurd rfl hj |
      (change B 1 1 * b₀⁻¹ = 1; rw [hB11, mul_inv_cancel₀ hb₀])
  have hdet : IsUnit R.det :=
    isUnit_iff_exists_inv.mpr ⟨M.det, by rw [← det_mul, hRM, det_one]⟩
  have hptdf1 : slackReducedPTDF fromNode toNode b 0 0 1 = -1 := by
    let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have hrec := congrFun (slackReducedPTDF_mulVec_busSusceptanceMatrix hdet e₁) 0
    have hB1 : (B *ᵥ e₁) 1 = b₀ := by
      rw [show B = busSusceptanceMatrix fromNode toNode b from rfl, busSusceptanceMatrix_def,
        ← mulVec_mulVec, neg_mulVec, Pi.neg_apply]
      simp [mulVec, dotProduct, fromNode, toNode, b, e₁]
    rw [show (lineSusceptanceMatrix fromNode toNode b *ᵥ e₁) 0 = -b₀ by
      simp [lineSusceptanceMatrix_mulVec_apply, fromNode, toNode, b, e₁]] at hrec
    change (slackReducedPTDF fromNode toNode b 0 *ᵥ (B *ᵥ e₁)) 0 = -b₀ at hrec
    rw [mulVec, dotProduct, Fin.sum_univ_two, slackReducedPTDF_col_slack, zero_mul, zero_add,
      hB1] at hrec
    exact mul_right_cancel₀ hb₀ (by linarith)
  refine ⟨hdet, slackReducedPTDF_col_slack fromNode toNode b 0 0, hptdf1, fun θ ↦ ?_⟩
  rw [slackReducedPTDF_mulVec_busSusceptanceMatrix hdet θ, lineSusceptanceMatrix_mulVec_apply]

/-- On the three-bus unit-susceptance triangle (`0 → 1 → 2 → 0`) with slack bus `0`, the reduced
bus susceptance matrix is nonsingular and injecting `+1` at bus `1` (extracted at slack bus `0`)
splits `-2/3` along edge `0 → 1` and `1/3` along each of edges `1 → 2` and `2 → 0`. -/
theorem triangle_slackReducedPTDF_witness :
    let fromNode : Fin 3 → Fin 3 := ![0, 1, 2]
    let toNode : Fin 3 → Fin 3 := ![1, 2, 0]
    let b : Fin 3 → ℝ := fun _ ↦ 1
    IsUnit (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) 0).det ∧
      slackReducedPTDF fromNode toNode b 0 0 1 = -(2 / 3 : ℝ) ∧
      slackReducedPTDF fromNode toNode b 0 1 1 = (1 / 3 : ℝ) ∧
      slackReducedPTDF fromNode toNode b 0 2 1 = (1 / 3 : ℝ) := by
  intro fromNode toNode b
  set B := busSusceptanceMatrix fromNode toNode b
  set R := slackReducedMatrix B 0
  have hBval : ∀ u v : Fin 3, B u v = if u = v then 2 else -1 := fun u v ↦ by
    rw [show B = busSusceptanceMatrix fromNode toNode b from rfl, busSusceptanceMatrix_def,
      Matrix.mul_apply]
    fin_cases u <;> fin_cases v <;> simp [fromNode, toNode, b, Fin.sum_univ_three] <;> norm_num
  let M : Matrix {v : Fin 3 // v ≠ 0} {v : Fin 3 // v ≠ 0} ℝ :=
    Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else 1 / 3
  have huniv : (Finset.univ : Finset {v : Fin 3 // v ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨v, hv⟩; fin_cases v <;> first | exact absurd rfl hv | simp
  have hRM : R * M = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.mul_apply, Matrix.one_apply, huniv, Finset.sum_pair (by decide)]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | exact absurd rfl hj |
      (simp only [R, M, slackReducedMatrix_apply, hBval, of_apply]; norm_num)
  have hdet : IsUnit R.det :=
    isUnit_iff_exists_inv.mpr ⟨M.det, by rw [← det_mul, hRM, det_one]⟩
  let θ : Fin 3 → ℝ := ![0, 2 / 3, 1 / 3]
  have hBθ : B *ᵥ θ = ![-1, 1, 0] := by
    ext i; simp only [mulVec, dotProduct, Fin.sum_univ_three, hBval]
    fin_cases i <;> simp [θ] <;> norm_num
  have hrec := slackReducedPTDF_mulVec_busSusceptanceMatrix hdet θ
  change slackReducedPTDF fromNode toNode b 0 *ᵥ (B *ᵥ θ) =
    lineSusceptanceMatrix fromNode toNode b *ᵥ θ at hrec
  rw [hBθ] at hrec
  have hptdf : ∀ l : Fin 3, slackReducedPTDF fromNode toNode b 0 l 1 =
      (lineSusceptanceMatrix fromNode toNode b *ᵥ θ) l := fun l ↦ by
    have hl := congrFun hrec l; rw [mulVec, dotProduct, Fin.sum_univ_three] at hl
    simpa [slackReducedPTDF_col_slack] using hl
  refine ⟨hdet, ?_, ?_, ?_⟩
  · rw [hptdf 0, lineSusceptanceMatrix_mulVec_apply]; simp [fromNode, toNode, b, θ]
  · rw [hptdf 1, lineSusceptanceMatrix_mulVec_apply]; simp [fromNode, toNode, b, θ]; norm_num
  · rw [hptdf 2, lineSusceptanceMatrix_mulVec_apply]; simp [fromNode, toNode, b, θ]

end Witnesses

end ElectricalNetwork
