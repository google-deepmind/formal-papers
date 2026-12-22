/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Matrix Laplacian, Shifted Laplacian, Moore–Penrose Resistance, and Trace-Form Foster's Theorem

Matrix-analytic formulation of finite undirected resistor networks
(`ElectricalNetwork.ResistorNetwork`), linking `PaperLib.Combinatorics.ElectricalNetwork.Basic`
to the Hermitian functional-calculus pseudoinverse `Matrix.hermitianPseudoInverse` from
`PaperLib.Analysis.Matrix.SpectralPseudoinverse`.

## Main declarations

- `ElectricalNetwork.allOnesMatrix`, `ElectricalNetwork.rankOnePair`,
  `ElectricalNetwork.rankOnePairSym2`: all-ones matrix `J`, edge-difference rank-one matrices
  `(e_u - e_v)(e_u - e_v)ᵀ`, and trace/quadratic-form pairing identities.
- `ElectricalNetwork.ResistorNetwork.add`, `ElectricalNetwork.ResistorNetwork.conductanceSym2`:
  parallel conductance addition and unordered-pair (`Sym2 V`) conductance lift.
- `ElectricalNetwork.ResistorNetwork.laplacianMatrix`, `laplacianMatrix_mulVec_eq_netCurrent`,
  `laplacianMatrix_mulVec_eq_laplacianLin`, `laplacianMatrix_mulVecLin`,
  `isHermitian_laplacianMatrix`, `posSemidef_laplacianMatrix`, `dotProduct_laplacianMatrix_mulVec`,
  `laplacianMatrix_mulVec_eq_zero_iff`, `laplacianMatrix_eq_zero_iff_conductance_zero`,
  `laplacianMatrix_add`, `laplacianMatrix_scale`, `laplacianMatrix_mono`, `trace_laplacianMatrix`,
  `dotProduct_laplacianMatrix_mulVec_le_trace_mul`, `laplacianMatrix_le_trace_smul_one`,
  `laplacianMatrix_eq_sum_rankOnePair`, `laplacianMatrix_eq_sum_sym2`.
- `ElectricalNetwork.ResistorNetwork.shiftedLaplacian`, `posDef_shiftedLaplacian_iff`,
  `laplacianMatrix_mul_allOnes`, `commute_laplacianMatrix_allOnes`,
  `hermitianRangeProj_laplacianMatrix_add_allOnes`,
  `shiftedLaplacian_inv_eq_hermitianPseudoInverse_add`,
  `shiftedLaplacian_inv_mulVec_of_sum_eq_zero`.
- `ElectricalNetwork.ResistorNetwork.mpEffectiveResistance`, `mpEffectiveResistanceSym2`,
  `mpEffectiveResistance_eq_entry`, `mpEffectiveResistance_eq_norm_sq_cfc_sqrt`,
  `isUnitPotential_hermitianPseudoInverse_mulVec`, `mpEffectiveResistance_eq_effectiveResistance`,
  `mpEffectiveResistance_eq_dotProduct_shiftedLaplacian_inv`,
  `trace_shiftedLaplacian_inv_mul_rankOnePair`.
- `ElectricalNetwork.ResistorNetwork.foster_trace_identity`, `trace_laplacianMatrix_rangeProj`,
  `foster_eq_rank`, `rank_laplacianMatrix_le`, `foster_le_card_sub_one`,
  `rank_laplacianMatrix_of_connected`, `foster_mpEffectiveResistance_of_connected`,
  `foster_sum_sym2_eq_rank`, `foster_sum_sym2_le_card_sub_one`, `foster_sum_sym2_of_connected`.
- `ElectricalNetwork.exists_connected_two_vertex_witness`,
  `ElectricalNetwork.exists_disconnected_two_vertex_witness`,
  `ElectricalNetwork.exists_disconnected_three_vertex_separation_witness`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace ElectricalNetwork

/-! ### 1. Auxiliary Matrix Building Blocks and `unitDemand` Identities -/

section Auxiliary

variable {V : Type*}

private lemma isHermitian_smul_real {M : Matrix V V ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.eq]

/-- The all-ones square matrix `J` on `V` with every entry equal to `1`. -/
def allOnesMatrix (V : Type*) : Matrix V V ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)

theorem allOnesMatrix_def (V : Type*) : allOnesMatrix V = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem allOnesMatrix_apply (i j : V) : allOnesMatrix V i j = 1 := rfl

/-- The all-ones matrix is symmetric (Hermitian). -/
theorem isHermitian_allOnesMatrix : (allOnesMatrix V).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply]

/-- Multiplying the all-ones matrix by a vector returns the constant vector of coordinate sum. -/
@[simp, grind =]
theorem allOnesMatrix_mulVec [Fintype V] (x : V → ℝ) (i : V) :
    (allOnesMatrix V).mulVec x i = ∑ j : V, x j := by
  simp [Matrix.mulVec, dotProduct]

/-- Quadratic form of the all-ones matrix: `xᵀ J x = (∑ i, x i) ^ 2`. -/
theorem dotProduct_allOnesMatrix_mulVec [Fintype V] (x : V → ℝ) :
    x ⬝ᵥ (allOnesMatrix V).mulVec x = (∑ i : V, x i) ^ 2 := by
  simp only [dotProduct, allOnesMatrix_mulVec, ← Finset.sum_mul, sq]

/-- The all-ones matrix is positive semidefinite. -/
theorem posSemidef_allOnesMatrix [Finite V] : (allOnesMatrix V).PosSemidef := by
  have := Fintype.ofFinite V
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg isHermitian_allOnesMatrix fun x ↦ by
    simpa [dotProduct_allOnesMatrix_mulVec] using sq_nonneg (∑ i : V, x i)

/-- Multiplication law `J * J = |V| • J`. -/
theorem allOnesMatrix_mul_allOnesMatrix [Fintype V] :
    allOnesMatrix V * allOnesMatrix V = (Fintype.card V : ℝ) • allOnesMatrix V := by
  ext i j; simp [Matrix.mul_apply]

/-- Trace of the all-ones matrix: `tr(J) = |V|`. -/
@[simp, grind =]
theorem trace_allOnesMatrix [Fintype V] : (allOnesMatrix V).trace = (Fintype.card V : ℝ) := by
  simp [Matrix.trace]

/-- Antisymmetry of `unitDemand`: `δ_{u, v} = -δ_{v, u}`. -/
theorem unitDemand_symm (u v : V) : unitDemand u v = -unitDemand v u := by
  funext x; simp [unitDemand_def]

/-- `unitDemand u v` equals `Pi.single u 1 - Pi.single v 1`. -/
theorem unitDemand_eq_single_sub_single [DecidableEq V] (u v : V) :
    unitDemand u v = (Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ) := by
  funext x
  by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp [unitDemand_def, Pi.single_apply, hxu, hxv]

/-- Every unit demand vector has zero coordinate sum. -/
@[simp, grind =]
theorem sum_unitDemand [Fintype V] (u v : V) : ∑ x : V, unitDemand u v x = 0 := by
  simpa using sum_mul_unitDemand (fun _ : V ↦ (1 : ℝ)) u v

/-- Rank-one edge-difference matrix `(e_u - e_v)(e_u - e_v)ᵀ`. -/
def rankOnePair [DecidableEq V] (u v : V) : Matrix V V ℝ :=
  Matrix.vecMulVec ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ))
    ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ))

theorem rankOnePair_def [DecidableEq V] (u v : V) :
    rankOnePair u v =
      Matrix.vecMulVec ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ))
        ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ)) := rfl

@[simp, grind =]
theorem rankOnePair_apply [DecidableEq V] (u v i j : V) :
    rankOnePair u v i j =
      ((if i = u then (1 : ℝ) else 0) - if i = v then 1 else 0) *
        ((if j = u then (1 : ℝ) else 0) - if j = v then 1 else 0) := by
  simp [rankOnePair_def, Matrix.vecMulVec_apply, Pi.single_apply]

/-- `rankOnePair u v` equals `Matrix.vecMulVec (unitDemand u v) (unitDemand u v)`. -/
theorem rankOnePair_eq_vecMulVec_unitDemand [DecidableEq V] (u v : V) :
    rankOnePair u v = Matrix.vecMulVec (unitDemand u v) (unitDemand u v) := by
  rw [rankOnePair_def, unitDemand_eq_single_sub_single]

@[simp, grind =]
theorem rankOnePair_self [DecidableEq V] (u : V) : rankOnePair u u = 0 := by
  simp [rankOnePair_def]

/-- `rankOnePair u v` is symmetric in its endpoint arguments. -/
theorem rankOnePair_symm [DecidableEq V] (u v : V) : rankOnePair u v = rankOnePair v u := by
  ext i j; simp only [rankOnePair_apply]; ring

/-- Every `rankOnePair u v` is symmetric (Hermitian). -/
theorem isHermitian_rankOnePair [DecidableEq V] (u v : V) : (rankOnePair u v).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, rankOnePair_apply]; ring

/-- Quadratic form of `rankOnePair u v`: `xᵀ E_{u, v} x = (x u - x v) ^ 2`. -/
theorem dotProduct_rankOnePair_mulVec [Fintype V] [DecidableEq V] (u v : V) (x : V → ℝ) :
    x ⬝ᵥ (rankOnePair u v).mulVec x = (x u - x v) ^ 2 := by
  rw [rankOnePair_eq_vecMulVec_unitDemand]
  have h1 : ∑ j : V, unitDemand u v j * x j = x u - x v := by
    simpa [mul_comm] using sum_mul_unitDemand x u v
  have hmul : (Matrix.vecMulVec (unitDemand u v) (unitDemand u v)).mulVec x =
      (x u - x v) • unitDemand u v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : V, unitDemand u v i * unitDemand u v j * x j
        = unitDemand u v i * ∑ j : V, unitDemand u v j * x j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = (x u - x v) * unitDemand u v i := by rw [h1, mul_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul]
  simpa [dotProduct, sq] using congrArg ((x u - x v) * ·) (sum_mul_unitDemand x u v)

/-- Every `rankOnePair u v` is positive semidefinite. -/
theorem posSemidef_rankOnePair [Finite V] [DecidableEq V] (u v : V) :
    (rankOnePair u v).PosSemidef := by
  rw [rankOnePair_def]
  exact Matrix.posSemidef_vecMulVec_self_star ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v (1 : ℝ))

/-- Trace pairing `tr(A * E_{u, v}) = δ_{u, v}ᵀ A δ_{u, v}` for any matrix `A`. -/
theorem trace_mul_rankOnePair [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (u v : V) :
    (A * rankOnePair u v).trace = unitDemand u v ⬝ᵥ A.mulVec (unitDemand u v) := by
  rw [rankOnePair_eq_vecMulVec_unitDemand, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Unordered-pair lift of `rankOnePair` to `Sym2 V`. -/
def rankOnePairSym2 [DecidableEq V] : Sym2 V → Matrix V V ℝ :=
  Sym2.lift ⟨rankOnePair, rankOnePair_symm⟩

theorem rankOnePairSym2_def [DecidableEq V] (e : Sym2 V) :
    rankOnePairSym2 e = Sym2.lift ⟨rankOnePair, rankOnePair_symm⟩ e := rfl

@[simp, grind =]
theorem rankOnePairSym2_mk [DecidableEq V] (u v : V) :
    rankOnePairSym2 s(u, v) = rankOnePair u v := rfl

/-- Helper identity turning a sum over `Sym2 V` of a symmetric hollow function into half the
double sum over `V × V`. -/
private lemma two_smul_sum_sym2 {M : Type*} [AddCommMonoid M] [Fintype V]
    (f : V → V → M) (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    2 • (∑ e : Sym2 V, Sym2.lift ⟨f, hsymm⟩ e) = ∑ i : V, ∑ j : V, f i j := by
  classical
  let g : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (V × V)))
    (t := (Finset.univ : Finset (Sym2 V))) (g := g) (f := fun p ↦ f p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← Fintype.sum_prod_type', ← hfib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      have hzero : ∀ p ∈ Finset.univ.filter (fun p : V × V ↦ g p = s(u, u)), f p.1 p.2 = 0 := by
        rintro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Sym2.eq_iff] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hdiag _
      rw [Finset.sum_eq_zero hzero]; simp [hdiag]
    · have hfilt : Finset.univ.filter (fun p : V × V ↦ g p = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      have hne : (u, v) ≠ (v, u) := fun h ↦ huv (congrArg Prod.fst h)
      rw [hfilt, Finset.sum_pair hne, Sym2.lift_mk]; dsimp only; rw [← hsymm u v, two_smul]

end Auxiliary

/-! ### 2. Parallel Addition, `Sym2` Conductance Lift, and Matrix Laplacian -/

namespace ResistorNetwork

variable {V : Type*}

/-- Parallel sum of two resistor networks on the same vertex set `V`. -/
def add (N₁ N₂ : ResistorNetwork V) : ResistorNetwork V where
  conductance i j := N₁.conductance i j + N₂.conductance i j
  conductance_nonneg i j := add_nonneg (N₁.conductance_nonneg i j) (N₂.conductance_nonneg i j)
  conductance_symm i j := by rw [N₁.conductance_symm, N₂.conductance_symm]
  conductance_self i := by rw [N₁.conductance_self, N₂.conductance_self, add_zero]

@[simp, grind =]
theorem add_conductance (N₁ N₂ : ResistorNetwork V) (i j : V) :
    (N₁.add N₂).conductance i j = N₁.conductance i j + N₂.conductance i j := rfl

/-- Unordered-pair lift of edge conductances to `Sym2 V`. -/
def conductanceSym2 (N : ResistorNetwork V) : Sym2 V → ℝ :=
  Sym2.lift ⟨N.conductance, N.conductance_symm⟩

theorem conductanceSym2_def (N : ResistorNetwork V) (e : Sym2 V) :
    N.conductanceSym2 e = Sym2.lift ⟨N.conductance, N.conductance_symm⟩ e := rfl

@[simp, grind =]
theorem conductanceSym2_mk (N : ResistorNetwork V) (i j : V) :
    N.conductanceSym2 s(i, j) = N.conductance i j := rfl

theorem conductanceSym2_nonneg (N : ResistorNetwork V) (e : Sym2 V) : 0 ≤ N.conductanceSym2 e := by
  induction e using Sym2.ind with | _ i j => exact N.conductance_nonneg i j

section MatrixLaplacian

variable [Fintype V] [DecidableEq V]

/-- The weighted graph Laplacian matrix `L_N : Matrix V V ℝ`, with diagonal entries
`∑ k, N.conductance i k` and off-diagonal entries `-N.conductance i j`. -/
def laplacianMatrix (N : ResistorNetwork V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k : V, N.conductance i k else -N.conductance i j

theorem laplacianMatrix_def (N : ResistorNetwork V) :
    N.laplacianMatrix =
      Matrix.of fun i j ↦ if i = j then ∑ k : V, N.conductance i k else -N.conductance i j := rfl

@[simp, grind =]
theorem laplacianMatrix_apply (N : ResistorNetwork V) (i j : V) :
    N.laplacianMatrix i j =
      if i = j then ∑ k : V, N.conductance i k else -N.conductance i j := rfl

@[grind =]
theorem laplacianMatrix_apply_diag (N : ResistorNetwork V) (i : V) :
    N.laplacianMatrix i i = ∑ k : V, N.conductance i k := by simp [laplacianMatrix_apply]

@[grind =]
theorem laplacianMatrix_apply_ne (N : ResistorNetwork V) {i j : V} (hij : i ≠ j) :
    N.laplacianMatrix i j = -N.conductance i j := by simp [laplacianMatrix_apply, hij]

/-- Matrix-vector multiplication by `N.laplacianMatrix` equals `N.netCurrent`. -/
theorem laplacianMatrix_mulVec_eq_netCurrent (N : ResistorNetwork V) (x : V → ℝ) :
    N.laplacianMatrix.mulVec x = N.netCurrent x := by
  funext i
  rw [netCurrent_apply, Matrix.mulVec, dotProduct]
  have h1 : ∀ j : V, N.laplacianMatrix i j * x j =
      (if i = j then (∑ k : V, N.conductance i k) * x i else 0) -
        N.conductance i j * x j := fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp [laplacianMatrix_apply, N.conductance_self]
    · simp [laplacianMatrix_apply, hij]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [↓reduceIte, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]

/-- Matrix-vector multiplication by `N.laplacianMatrix` matches `N.laplacianLin`. -/
theorem laplacianMatrix_mulVec_eq_laplacianLin (N : ResistorNetwork V) (x : V → ℝ) :
    N.laplacianMatrix.mulVec x = N.laplacianLin x := N.laplacianMatrix_mulVec_eq_netCurrent x

/-- `N.laplacianMatrix.mulVecLin` coincides with `N.laplacianLin`. -/
theorem laplacianMatrix_mulVecLin (N : ResistorNetwork V) :
    N.laplacianMatrix.mulVecLin = N.laplacianLin :=
  LinearMap.ext fun x ↦ N.laplacianMatrix_mulVec_eq_laplacianLin x

/-- `N.laplacianMatrix` is symmetric (`Lᵀ = L`). -/
theorem laplacianMatrix_transpose (N : ResistorNetwork V) :
    N.laplacianMatrixᵀ = N.laplacianMatrix := by
  ext i j; simp only [Matrix.transpose_apply, laplacianMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij, N.conductance_symm]

/-- `N.laplacianMatrix` is Hermitian. -/
theorem isHermitian_laplacianMatrix (N : ResistorNetwork V) : N.laplacianMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact N.laplacianMatrix_transpose

/-- Quadratic form of the Laplacian matrix equals the Dirichlet energy. -/
theorem dotProduct_laplacianMatrix_mulVec (N : ResistorNetwork V) (x : V → ℝ) :
    x ⬝ᵥ N.laplacianMatrix.mulVec x = N.dirichletEnergy x := by
  rw [laplacianMatrix_mulVec_eq_netCurrent, dirichletEnergy_def,
    dirichletForm_eq_sum_mul_netCurrent]; rfl

/-- Explicit quadratic-sum expansion of `x ⬝ᵥ N.laplacianMatrix.mulVec x`. -/
theorem dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq (N : ResistorNetwork V) (x : V → ℝ) :
    x ⬝ᵥ N.laplacianMatrix.mulVec x =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * (x i - x j) ^ 2 := by
  rw [dotProduct_laplacianMatrix_mulVec, dirichletEnergy_eq_half_sum_sq]

/-- `N.laplacianMatrix` is positive semidefinite. -/
theorem posSemidef_laplacianMatrix (N : ResistorNetwork V) : N.laplacianMatrix.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg N.isHermitian_laplacianMatrix fun x ↦ by
    simpa [dotProduct_laplacianMatrix_mulVec] using N.dirichletEnergy_nonneg x

/-- Constant vectors lie in the kernel of `N.laplacianMatrix`. -/
@[simp]
theorem laplacianMatrix_mulVec_const (N : ResistorNetwork V) (c : ℝ) :
    N.laplacianMatrix.mulVec (fun _ ↦ c) = 0 := by
  rw [laplacianMatrix_mulVec_eq_netCurrent]; funext i; exact N.netCurrent_const c i

/-- Every vector in the range of `N.laplacianMatrix` has coordinate sum zero. -/
@[simp, grind =]
theorem sum_laplacianMatrix_mulVec_eq_zero (N : ResistorNetwork V) (x : V → ℝ) :
    ∑ i : V, (N.laplacianMatrix.mulVec x) i = 0 := by
  rw [laplacianMatrix_mulVec_eq_netCurrent]; exact N.sum_netCurrent_eq_zero x

/-- A vector lies in `ker(L_N)` if and only if it is constant on each connected component. -/
theorem laplacianMatrix_mulVec_eq_zero_iff (N : ResistorNetwork V) (x : V → ℝ) :
    N.laplacianMatrix.mulVec x = 0 ↔ ∀ i j, N.supportGraph.Reachable i j → x i = x j := by
  rw [laplacianMatrix_mulVec_eq_netCurrent, funext_iff]
  exact N.netCurrent_eq_zero_iff_forall_reachable x

/-- On a connected network, `ker(L_N)` consists precisely of the constant vectors. -/
theorem laplacianMatrix_mulVec_eq_zero_iff_const_of_connected {N : ResistorNetwork V}
    (hconn : N.Connected) (x : V → ℝ) :
    N.laplacianMatrix.mulVec x = 0 ↔ ∃ c : ℝ, ∀ i, x i = c := by
  rw [laplacianMatrix_mulVec_eq_netCurrent, funext_iff]
  exact N.netCurrent_eq_zero_iff_const_of_connected hconn x

/-- The Laplacian matrix vanishes if and only if all conductances vanish. -/
theorem laplacianMatrix_eq_zero_iff_conductance_zero (N : ResistorNetwork V) :
    N.laplacianMatrix = 0 ↔ ∀ i j, N.conductance i j = 0 := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ by ext i j; simp [laplacianMatrix_apply, h]⟩
  by_cases hij : i = j
  · subst hij; exact N.conductance_self i
  · have hij0 := congrFun (congrFun h i) j
    simp only [laplacianMatrix_apply_ne N hij, Matrix.zero_apply, neg_eq_zero] at hij0
    exact hij0

/-- Scaling conductances scales the Laplacian matrix identically. -/
theorem laplacianMatrix_scale (a : ℝ) (ha : 0 ≤ a) (N : ResistorNetwork V) :
    (N.scale a ha).laplacianMatrix = a • N.laplacianMatrix := by
  ext i j; simp only [laplacianMatrix_apply, scale_conductance, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Finset.mul_sum]
  · ring

/-- Parallel addition of networks adds their Laplacian matrices. -/
theorem laplacianMatrix_add (N₁ N₂ : ResistorNetwork V) :
    (N₁.add N₂).laplacianMatrix = N₁.laplacianMatrix + N₂.laplacianMatrix := by
  ext i j; simp only [laplacianMatrix_apply, add_conductance, Matrix.add_apply]
  split_ifs
  · rw [Finset.sum_add_distrib]
  · ring

/-- Pointwise dominance of conductances implies `L_{N₂} - L_{N₁}` is positive semidefinite. -/
theorem posSemidef_sub_laplacianMatrix_of_le {N₁ N₂ : ResistorNetwork V}
    (hle : ∀ i j, N₁.conductance i j ≤ N₂.conductance i j) :
    (N₂.laplacianMatrix - N₁.laplacianMatrix).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (N₂.isHermitian_laplacianMatrix.sub N₁.isHermitian_laplacianMatrix) fun x ↦ ?_
  have hsub : star x ⬝ᵥ (N₂.laplacianMatrix - N₁.laplacianMatrix).mulVec x =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        (N₂.conductance i j - N₁.conductance i j) * (x i - x j) ^ 2 := by
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
      dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub]
  exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sub_nonneg.mpr (hle i j)) (sq_nonneg _)

/-- Loewner monotonicity of the Laplacian matrix with respect to conductances. -/
theorem laplacianMatrix_mono {N₁ N₂ : ResistorNetwork V}
    (hle : ∀ i j, N₁.conductance i j ≤ N₂.conductance i j) :
    N₁.laplacianMatrix ≤ N₂.laplacianMatrix :=
  Matrix.le_iff.mpr (posSemidef_sub_laplacianMatrix_of_le hle)

/-- Quadratic-form monotonicity of the Laplacian matrix with respect to conductances. -/
theorem dotProduct_laplacianMatrix_le_of_le {N₁ N₂ : ResistorNetwork V}
    (hle : ∀ i j, N₁.conductance i j ≤ N₂.conductance i j) (x : V → ℝ) :
    x ⬝ᵥ N₁.laplacianMatrix.mulVec x ≤ x ⬝ᵥ N₂.laplacianMatrix.mulVec x := by
  have h := (posSemidef_sub_laplacianMatrix_of_le hle).dotProduct_mulVec_nonneg x
  simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using h

/-- Trace of the Laplacian matrix equals the total sum of conductances. -/
theorem trace_laplacianMatrix (N : ResistorNetwork V) :
    N.laplacianMatrix.trace = ∑ i : V, ∑ j : V, N.conductance i j := by simp [Matrix.trace]

omit [DecidableEq V] in
private lemma two_mul_deg_le_total (N : ResistorNetwork V) (i : V) :
    2 * ∑ j : V, N.conductance i j ≤ ∑ a : V, ∑ b : V, N.conductance a b := by
  classical
  have hsplit : ∑ a : V, ∑ b : V, N.conductance a b =
      (∑ b : V, N.conductance i b) + ∑ a ∈ Finset.univ.erase i, ∑ b : V, N.conductance a b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hge : ∑ a ∈ Finset.univ.erase i, N.conductance a i ≤
      ∑ a ∈ Finset.univ.erase i, ∑ b : V, N.conductance a b :=
    Finset.sum_le_sum fun a _ ↦
      Finset.single_le_sum (fun b _ ↦ N.conductance_nonneg a b) (Finset.mem_univ i)
  have hsym : ∑ a ∈ Finset.univ.erase i, N.conductance a i = ∑ j : V, N.conductance i j := by
    have h1 := Finset.add_sum_erase Finset.univ (fun a ↦ N.conductance a i) (Finset.mem_univ i)
    rw [N.conductance_self i, zero_add] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun j _ ↦ N.conductance_symm j i
  linarith

/-- Sharp quadratic-form upper bound `xᵀ L_N x ≤ tr(L_N) * (x ⬝ᵥ x)`. -/
theorem dotProduct_laplacianMatrix_mulVec_le_trace_mul (N : ResistorNetwork V) (x : V → ℝ) :
    x ⬝ᵥ N.laplacianMatrix.mulVec x ≤ N.laplacianMatrix.trace * (x ⬝ᵥ x) := by
  rw [dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq, trace_laplacianMatrix]
  have h1 : (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * (x i - x j) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * (2 * (x i ^ 2 + x j ^ 2)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x i + x j)]) (N.conductance_nonneg i j))
      (by positivity)
  have hswap : ∑ i : V, ∑ j : V, N.conductance i j * x j ^ 2 =
      ∑ i : V, ∑ j : V, N.conductance i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [N.conductance_symm]
  have h2 : (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * (2 * (x i ^ 2 + x j ^ 2)) =
      ∑ i : V, (2 * ∑ j : V, N.conductance i j) * x i ^ 2 := by
    calc (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * (2 * (x i ^ 2 + x j ^ 2))
        = (∑ i : V, ∑ j : V, N.conductance i j * x i ^ 2) +
            ∑ i : V, ∑ j : V, N.conductance i j * x j ^ 2 := by
          have ha : ∀ i j : V, N.conductance i j * (2 * (x i ^ 2 + x j ^ 2)) =
              2 * (N.conductance i j * x i ^ 2 + N.conductance i j * x j ^ 2) := fun _ _ ↦ by ring
          simp_rw [ha, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
      _ = 2 * ∑ i : V, (∑ j : V, N.conductance i j) * x i ^ 2 := by
          rw [hswap]; simp_rw [← Finset.sum_mul]; ring
      _ = ∑ i : V, (2 * ∑ j : V, N.conductance i j) * x i ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * (x i - x j) ^ 2
      ≤ ∑ i : V, (2 * ∑ j : V, N.conductance i j) * x i ^ 2 := h2 ▸ h1
    _ ≤ ∑ i : V, (∑ a : V, ∑ b : V, N.conductance a b) * x i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (N.two_mul_deg_le_total i) (sq_nonneg _)
    _ = (∑ a : V, ∑ b : V, N.conductance a b) * (x ⬝ᵥ x) := by
        rw [← Finset.mul_sum, dotProduct]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Loewner upper bound `L_N ≤ tr(L_N) • I`. -/
theorem laplacianMatrix_le_trace_smul_one (N : ResistorNetwork V) :
    N.laplacianMatrix ≤ N.laplacianMatrix.trace • (1 : Matrix V V ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_smul_real Matrix.isHermitian_one _).sub N.isHermitian_laplacianMatrix) fun x ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact N.dotProduct_laplacianMatrix_mulVec_le_trace_mul x

/-- Rank-one outer-product expansion of `N.laplacianMatrix` over ordered pairs `V × V`. -/
theorem laplacianMatrix_eq_sum_rankOnePair (N : ResistorNetwork V) :
    N.laplacianMatrix =
      (1 / 2 : ℝ) • ∑ i : V, ∑ j : V, N.conductance i j • rankOnePair i j := by
  ext a b
  let δ (x y : V) : ℝ := if x = y then 1 else 0
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, rankOnePair_apply]
  have hexp : ∀ i j : V, N.conductance i j * ((δ a i - δ a j) * (δ b i - δ b j)) =
      N.conductance i j * (δ a i * δ b i) - N.conductance i j * (δ a i * δ b j) -
        N.conductance i j * (δ a j * δ b i) + N.conductance i j * (δ a j * δ b j) :=
    fun _ _ ↦ by ring
  change N.laplacianMatrix a b =
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * ((δ a i - δ a j) * (δ b i - δ b j))
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ i : V, ∑ j : V, N.conductance i j * (δ a i * δ b i) =
      if a = b then ∑ j : V, N.conductance a j else 0 := by
    have hinner : ∀ i : V, ∑ j : V, N.conductance i j * (δ a i * δ b i) =
        if a = i then (if b = i then ∑ j : V, N.conductance a j else 0) else 0 := fun i ↦ by
      by_cases hai : a = i <;> by_cases hbi : b = i <;> simp [δ, hai, hbi]
    simp_rw [hinner]; simp [eq_comm]
  have hs4 : ∑ i : V, ∑ j : V, N.conductance i j * (δ a j * δ b j) =
      if a = b then ∑ j : V, N.conductance a j else 0 := by
    rw [Finset.sum_comm]; simp_rw [N.conductance_symm]; exact hs1
  have hs2 : ∑ i : V, ∑ j : V, N.conductance i j * (δ a i * δ b j) = N.conductance a b := by
    have hinner : ∀ i : V, ∑ j : V, N.conductance i j * (δ a i * δ b j) =
        if a = i then N.conductance a b else 0 := fun i ↦ by
      by_cases hai : a = i
      · subst hai; simp [δ, mul_ite]
      · simp [δ, hai]
    simp_rw [hinner]; simp
  have hs3 : ∑ i : V, ∑ j : V, N.conductance i j * (δ a j * δ b i) = N.conductance a b := by
    rw [Finset.sum_comm]
    calc ∑ j : V, ∑ i : V, N.conductance i j * (δ a j * δ b i)
        = ∑ j : V, ∑ i : V, N.conductance j i * (δ a j * δ b i) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [N.conductance_symm]
      _ = N.conductance a b := hs2
  rw [hs1, hs2, hs3, hs4, laplacianMatrix_apply]
  by_cases hab : a = b
  · subst hab; simp [N.conductance_self]; ring
  · simp [hab]; ring

/-- Rank-one outer-product expansion of `N.laplacianMatrix` over unordered pairs `Sym2 V`. -/
theorem laplacianMatrix_eq_sum_sym2 (N : ResistorNetwork V) :
    N.laplacianMatrix = ∑ e : Sym2 V, N.conductanceSym2 e • rankOnePairSym2 e := by
  have hsym : ∀ i j : V, N.conductance i j • rankOnePair i j =
      N.conductance j i • rankOnePair j i :=
    fun i j ↦ by rw [N.conductance_symm, rankOnePair_symm]
  have htwo := two_smul_sum_sym2 (fun i j ↦ N.conductance i j • rankOnePair i j) hsym
    (fun i ↦ by simp)
  have hlhs : ∑ e : Sym2 V, Sym2.lift ⟨fun i j ↦ N.conductance i j • rankOnePair i j, hsym⟩ e =
      ∑ e : Sym2 V, N.conductanceSym2 e • rankOnePairSym2 e :=
    Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ i j => rfl
  rw [hlhs] at htwo
  rw [laplacianMatrix_eq_sum_rankOnePair, ← htwo, two_smul, ← two_smul ℝ, smul_smul]; norm_num

/-- `L_N * J = 0`. -/
@[simp, grind =]
theorem laplacianMatrix_mul_allOnes (N : ResistorNetwork V) :
    N.laplacianMatrix * allOnesMatrix V = 0 := by
  ext i j
  have hcol : (N.laplacianMatrix * allOnesMatrix V) i j =
      (N.laplacianMatrix.mulVec (fun _ ↦ (1 : ℝ))) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, laplacianMatrix_mulVec_const]; rfl

/-- `J * L_N = 0`. -/
@[simp, grind =]
theorem allOnes_mul_laplacianMatrix (N : ResistorNetwork V) :
    allOnesMatrix V * N.laplacianMatrix = 0 := by
  have h := congrArg Matrix.transpose N.laplacianMatrix_mul_allOnes
  have hJ : (allOnesMatrix V)ᵀ = allOnesMatrix V := by ext _ _; rfl
  rw [Matrix.transpose_mul, Matrix.transpose_zero, N.laplacianMatrix_transpose, hJ] at h
  exact h

/-- `L_N` commutes with the all-ones matrix `J`. -/
theorem commute_laplacianMatrix_allOnes (N : ResistorNetwork V) :
    Commute N.laplacianMatrix (allOnesMatrix V) := by
  rw [Commute, SemiconjBy, laplacianMatrix_mul_allOnes, allOnes_mul_laplacianMatrix]

/-- `L_N⁺ * J = 0`. -/
@[simp, grind =]
theorem hermitianPseudoInverse_laplacianMatrix_mul_allOnes (N : ResistorNetwork V) :
    N.laplacianMatrix.hermitianPseudoInverse * allOnesMatrix V = 0 := by
  set L := N.laplacianMatrix
  calc L.hermitianPseudoInverse * allOnesMatrix V
      = L.hermitianPseudoInverse * (L * L.hermitianPseudoInverse) * allOnesMatrix V := by
        rw [← Matrix.mul_assoc, Matrix.hermitianPseudoInverse_mul_self_mul]
    _ = L.hermitianPseudoInverse * (L.hermitianPseudoInverse * L) * allOnesMatrix V := by
        rw [(Matrix.commute_hermitianPseudoInverse L).eq]
    _ = L.hermitianPseudoInverse * L.hermitianPseudoInverse * (L * allOnesMatrix V) := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [laplacianMatrix_mul_allOnes, Matrix.mul_zero]

/-- `J * L_N⁺ = 0`. -/
@[simp, grind =]
theorem allOnes_mul_hermitianPseudoInverse_laplacianMatrix (N : ResistorNetwork V) :
    allOnesMatrix V * N.laplacianMatrix.hermitianPseudoInverse = 0 := by
  have h := congrArg Matrix.conjTranspose N.hermitianPseudoInverse_laplacianMatrix_mul_allOnes
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, isHermitian_allOnesMatrix.eq,
    (Matrix.isHermitian_hermitianPseudoInverse N.laplacianMatrix).eq] at h
  exact h

end MatrixLaplacian

/-! ### 3. Shifted Laplacian `L + c • J` and Inverse--Pseudoinverse Formula -/

section ShiftedLaplacian

variable [Fintype V] [DecidableEq V]

/-- The shifted Laplacian `L_N + c • J`, where `J = allOnesMatrix V`. -/
def shiftedLaplacian (N : ResistorNetwork V) (c : ℝ) : Matrix V V ℝ :=
  N.laplacianMatrix + c • allOnesMatrix V

theorem shiftedLaplacian_def (N : ResistorNetwork V) (c : ℝ) :
    N.shiftedLaplacian c = N.laplacianMatrix + c • allOnesMatrix V := rfl

@[simp, grind =]
theorem shiftedLaplacian_apply (N : ResistorNetwork V) (c : ℝ) (i j : V) :
    N.shiftedLaplacian c i j = N.laplacianMatrix i j + c := by simp [shiftedLaplacian_def]

/-- `N.shiftedLaplacian c` is Hermitian for every `c : ℝ`. -/
theorem isHermitian_shiftedLaplacian (N : ResistorNetwork V) (c : ℝ) :
    (N.shiftedLaplacian c).IsHermitian :=
  N.isHermitian_laplacianMatrix.add (isHermitian_smul_real isHermitian_allOnesMatrix c)

/-- Quadratic form of the shifted Laplacian: `xᵀ (L_N + c J) x = 𝓔_N(x) + c (∑ i, x i)²`. -/
theorem dotProduct_shiftedLaplacian_mulVec (N : ResistorNetwork V) (c : ℝ) (x : V → ℝ) :
    x ⬝ᵥ (N.shiftedLaplacian c).mulVec x = N.dirichletEnergy x + c * (∑ i : V, x i) ^ 2 := by
  rw [shiftedLaplacian_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_laplacianMatrix_mulVec,
    dotProduct_allOnesMatrix_mulVec]

/-- For `0 ≤ c`, `N.shiftedLaplacian c` is positive semidefinite. -/
theorem posSemidef_shiftedLaplacian (N : ResistorNetwork V) {c : ℝ} (hc : 0 ≤ c) :
    (N.shiftedLaplacian c).PosSemidef :=
  N.posSemidef_laplacianMatrix.add (posSemidef_allOnesMatrix.smul hc)

/-- **Connectivity characterization via the shifted Laplacian.** For `0 < c` on a nonempty vertex
set `V`, `L_N + c • J` is positive definite if and only if `N` is connected. -/
theorem posDef_shiftedLaplacian_iff [Nonempty V] {N : ResistorNetwork V} {c : ℝ} (hc : 0 < c) :
    (N.shiftedLaplacian c).PosDef ↔ N.Connected := by
  refine ⟨fun hpd ↦ SimpleGraph.Connected.mk fun u v ↦ ?_, fun hconn ↦ ?_⟩
  · by_contra hnr
    classical
    let ψ : V → ℝ := fun x ↦ if N.supportGraph.Reachable u x then 1 else 0
    have hψ_const : ∀ a b : V, N.supportGraph.Reachable a b → ψ a = ψ b := fun a b hab ↦ by
      by_cases hua : N.supportGraph.Reachable u a
      · simp [ψ, hua, hua.trans hab]
      · simp [ψ, hua, show ¬ N.supportGraph.Reachable u b from fun hub ↦ hua (hub.trans hab.symm)]
    set n : ℝ := (Fintype.card V : ℝ)
    have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let φ : V → ℝ := fun x ↦ ψ x - (∑ y : V, ψ y) / n
    have hφ_ne : φ ≠ 0 := fun h0 ↦ by
      have hfu := congrFun h0 u; have hfv := congrFun h0 v
      simp only [φ, ψ, Pi.zero_apply, SimpleGraph.Reachable.rfl, ↓reduceIte, hnr] at hfu hfv
      linarith
    have hφ_E : N.dirichletEnergy φ = 0 :=
      (N.dirichletEnergy_eq_zero_iff_forall_reachable φ).mpr fun a b hab ↦ by
        simp only [φ, hψ_const a b hab]
    have hφ_sum : ∑ x : V, φ x = 0 := by
      simp only [φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (∑ y : V, ψ y) - n * ((∑ y : V, ψ y) / n) = 0; field_simp [hn_ne]; ring
    have hpos := hpd.dotProduct_mulVec_pos hφ_ne
    simp only [star_trivial, dotProduct_shiftedLaplacian_mulVec, hφ_E, hφ_sum,
      zero_pow two_ne_zero, mul_zero, add_zero] at hpos
    exact lt_irrefl 0 hpos
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (N.isHermitian_shiftedLaplacian c) fun x hx ↦ ?_
    simp only [star_trivial, dotProduct_shiftedLaplacian_mulVec]
    have h1 : 0 ≤ N.dirichletEnergy x := N.dirichletEnergy_nonneg x
    have h2 : 0 ≤ c * (∑ i : V, x i) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    rcases eq_or_lt_of_le (add_nonneg h1 h2) with h0 | hpos
    · exfalso
      have hE0 : N.dirichletEnergy x = 0 := by linarith
      have hsum0 : ∑ i : V, x i = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : c * (∑ i : V, x i) ^ 2 = 0)).resolve_left
          hc.ne')
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hconst : ∀ i : V, x i = x v₀ := fun i ↦
        (N.dirichletEnergy_eq_zero_iff_forall_reachable x).mp hE0 i v₀ (hconn.preconnected i v₀)
      have hn : (Fintype.card V : ℝ) * x v₀ = 0 := by
        simpa [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum0
      have hv0 : x v₀ = 0 :=
        (mul_eq_zero.mp hn).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      exact hx (funext fun i ↦ (hconst i).trans hv0)
    · exact hpos

/-- Resolution of the identity for a connected network:
`L_N.hermitianRangeProj + |V|⁻¹ • J = 1`. -/
theorem hermitianRangeProj_laplacianMatrix_add_allOnes {N : ResistorNetwork V}
    (hconn : N.Connected) :
    N.laplacianMatrix.hermitianRangeProj + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V = 1 := by
  have : Nonempty V := hconn.nonempty
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Matrix.mulVec_injective; funext x
  rw [Matrix.one_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
  set avg : ℝ := n⁻¹ * ∑ i : V, x i
  let y : V → ℝ := fun i ↦ x i - avg
  let z : V → ℝ := fun _ ↦ avg
  have hx : x = y + z := funext fun i ↦ by simp [y, z]
  have hy_sum : ∑ i : V, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avg]
    change (∑ i : V, x i) - n * (n⁻¹ * ∑ i : V, x i) = 0
    rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self]
  obtain ⟨φ, hφ⟩ := (N.exists_netCurrent_eq_iff y).mpr fun ψ hψ ↦ by
    obtain ⟨c, hc⟩ := (N.netCurrent_eq_zero_iff_const_of_connected hconn ψ).mp hψ
    simp_rw [hc, ← Finset.mul_sum, hy_sum, mul_zero]
  have hLφ : N.laplacianMatrix.mulVec φ = y := by
    rw [laplacianMatrix_mulVec_eq_netCurrent]; exact funext hφ
  have hPy : N.laplacianMatrix.hermitianRangeProj.mulVec y = y := by
    rw [← hLφ, Matrix.hermitianRangeProj_def, Matrix.mulVec_mulVec,
      Matrix.mul_hermitianPseudoInverse_mul N.isHermitian_laplacianMatrix]
  have hPz : N.laplacianMatrix.hermitianRangeProj.mulVec z = 0 := by
    rw [Matrix.hermitianRangeProj_def,
      (Matrix.commute_hermitianPseudoInverse N.laplacianMatrix).eq,
      ← Matrix.mulVec_mulVec, laplacianMatrix_mulVec_const, Matrix.mulVec_zero]
  have hJy : (allOnesMatrix V).mulVec y = 0 :=
    funext fun i ↦ by rw [allOnesMatrix_mulVec, hy_sum]; rfl
  have hJz : n⁻¹ • (allOnesMatrix V).mulVec z = z := funext fun i ↦ by
    simp only [Pi.smul_apply, allOnesMatrix_mulVec, z, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, smul_eq_mul]
    change n⁻¹ * (n * avg) = avg; rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  rw [hx, Matrix.mulVec_add, hPy, hPz, add_zero, Matrix.mulVec_add, hJy, zero_add, hJz]

/-- Right inverse identity `(L_N + c • J) * (L_N⁺ + (c * |V|²)⁻¹ • J) = 1` for connected `N`
and `c ≠ 0`. -/
theorem shiftedLaplacian_mul_pseudoinverse_add {N : ResistorNetwork V} (hconn : N.Connected)
    {c : ℝ} (hc : c ≠ 0) :
    N.shiftedLaplacian c *
        (N.laplacianMatrix.hermitianPseudoInverse +
          (c * (Fintype.card V : ℝ) ^ 2)⁻¹ • allOnesMatrix V) = 1 := by
  have : Nonempty V := hconn.nonempty
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [shiftedLaplacian_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, laplacianMatrix_mul_allOnes,
    allOnes_mul_hermitianPseudoInverse_laplacianMatrix, smul_zero, smul_zero, add_zero, zero_add,
    allOnesMatrix_mul_allOnesMatrix, smul_smul, smul_smul]
  have hcoeff : c * (c * n ^ 2)⁻¹ * n = n⁻¹ := by field_simp [hc, hn_ne]
  change N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse +
      (c * (c * n ^ 2)⁻¹ * n) • allOnesMatrix V = 1
  rw [hcoeff, ← Matrix.hermitianRangeProj_def]
  exact hermitianRangeProj_laplacianMatrix_add_allOnes hconn

/-- **Inverse of the shifted Laplacian.** For connected `N` and `c ≠ 0`,
`(L_N + c • J)⁻¹ = L_N⁺ + (c * |V|²)⁻¹ • J`. -/
theorem shiftedLaplacian_inv_eq_hermitianPseudoInverse_add {N : ResistorNetwork V}
    (hconn : N.Connected) {c : ℝ} (hc : c ≠ 0) :
    (N.shiftedLaplacian c)⁻¹ =
      N.laplacianMatrix.hermitianPseudoInverse +
        (c * (Fintype.card V : ℝ) ^ 2)⁻¹ • allOnesMatrix V :=
  Matrix.inv_eq_right_inv (shiftedLaplacian_mul_pseudoinverse_add hconn hc)

/-- On any zero-sum vector `d`, `(L_N + c • J)⁻¹` acts identically to `L_N⁺`. -/
theorem shiftedLaplacian_inv_mulVec_of_sum_eq_zero {N : ResistorNetwork V}
    (hconn : N.Connected) {c : ℝ} (hc : c ≠ 0) {d : V → ℝ} (hd : ∑ i : V, d i = 0) :
    (N.shiftedLaplacian c)⁻¹.mulVec d = N.laplacianMatrix.hermitianPseudoInverse.mulVec d := by
  rw [shiftedLaplacian_inv_eq_hermitianPseudoInverse_add hconn hc, Matrix.add_mulVec,
    Matrix.smul_mulVec]
  have hJd : (allOnesMatrix V).mulVec d = 0 := funext fun i ↦ by rw [allOnesMatrix_mulVec, hd]; rfl
  rw [hJd, smul_zero, add_zero]

/-- On any zero-sum vector `d`, `dᵀ (L_N + c • J)⁻¹ d = dᵀ L_N⁺ d`. -/
theorem dotProduct_shiftedLaplacian_inv_mulVec_of_sum_eq_zero {N : ResistorNetwork V}
    (hconn : N.Connected) {c : ℝ} (hc : c ≠ 0) {d : V → ℝ} (hd : ∑ i : V, d i = 0) :
    d ⬝ᵥ (N.shiftedLaplacian c)⁻¹.mulVec d =
      d ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec d := by
  rw [shiftedLaplacian_inv_mulVec_of_sum_eq_zero hconn hc hd]

end ShiftedLaplacian

/-! ### 4. Moore–Penrose Effective Resistance and Bridge to `Basic.effectiveResistance` -/

section MpEffectiveResistance

variable [Fintype V] [DecidableEq V]

/-- Moore–Penrose effective resistance `δ_{s, t}ᵀ L_N⁺ δ_{s, t}`. -/
noncomputable def mpEffectiveResistance (N : ResistorNetwork V) (s t : V) : ℝ :=
  unitDemand s t ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand s t)

theorem mpEffectiveResistance_def (N : ResistorNetwork V) (s t : V) :
    N.mpEffectiveResistance s t =
      unitDemand s t ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand s t) := rfl

@[simp, grind =]
theorem mpEffectiveResistance_self (N : ResistorNetwork V) (s : V) :
    N.mpEffectiveResistance s s = 0 := by
  have h0 : unitDemand s s = 0 := funext fun x ↦ unitDemand_self s x
  simp [mpEffectiveResistance_def, h0]

/-- `mpEffectiveResistance` is symmetric in `s` and `t`. -/
theorem mpEffectiveResistance_symm (N : ResistorNetwork V) (s t : V) :
    N.mpEffectiveResistance s t = N.mpEffectiveResistance t s := by
  rw [mpEffectiveResistance_def, mpEffectiveResistance_def, unitDemand_symm s t,
    Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- `mpEffectiveResistance` is always nonnegative. -/
theorem mpEffectiveResistance_nonneg (N : ResistorNetwork V) (s t : V) :
    0 ≤ N.mpEffectiveResistance s t := by
  rw [mpEffectiveResistance_def]
  simpa only [star_trivial] using
    (Matrix.posSemidef_hermitianPseudoInverse N.posSemidef_laplacianMatrix).dotProduct_mulVec_nonneg
      (unitDemand s t)

/-- Entrywise expansion `R_mp(s, t) = L⁺_{ss} + L⁺_{tt} - 2 L⁺_{st}`. -/
theorem mpEffectiveResistance_eq_entry (N : ResistorNetwork V) (s t : V) :
    N.mpEffectiveResistance s t =
      N.laplacianMatrix.hermitianPseudoInverse s s +
        N.laplacianMatrix.hermitianPseudoInverse t t -
        2 * N.laplacianMatrix.hermitianPseudoInverse s t := by
  set P := N.laplacianMatrix.hermitianPseudoInverse
  have hP_symm : P t s = P s t := by
    have hH := Matrix.isHermitian_hermitianPseudoInverse N.laplacianMatrix
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq s) t
  rw [mpEffectiveResistance_def, unitDemand_eq_single_sub_single, Matrix.mulVec_sub,
    dotProduct_sub, sub_dotProduct, sub_dotProduct]
  have hmul : ∀ u v : V,
      (Pi.single u (1 : ℝ) : V → ℝ) ⬝ᵥ P.mulVec (Pi.single v (1 : ℝ)) = P u v := fun u v ↦ by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hmul s s, hmul t s, hmul s t, hmul t t, hP_symm]; ring

private lemma dotProduct_mulVec_eq_norm_sq_cfc_sqrt {A : Matrix V V ℝ} (hA : A.PosSemidef)
    (x : V → ℝ) :
    x ⬝ᵥ A.mulVec x = ‖(CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 := by
  have hS_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsq : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
    rw [hS_psd.isHermitian.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  rw [← real_inner_self_eq_norm_sq,
    show ⟪(CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 x),
        (CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ =
      ⟪(CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 x),
        (1 : Matrix V V ℝ).toEuclideanLin ((CFC.sqrt A).toEuclideanLin (WithLp.toLp 2 x))⟫_ℝ by
      simp,
    Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.mul_one, hsq]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Euclidean norm-squared identity via `CFC.sqrt`:
`R_mp(s, t) = ‖(CFC.sqrt L_N⁺) δ_{s, t}‖²`. -/
theorem mpEffectiveResistance_eq_norm_sq_cfc_sqrt (N : ResistorNetwork V) (s t : V) :
    N.mpEffectiveResistance s t =
      ‖(CFC.sqrt N.laplacianMatrix.hermitianPseudoInverse).toEuclideanLin
          (WithLp.toLp 2 (unitDemand s t))‖ ^ 2 :=
  dotProduct_mulVec_eq_norm_sq_cfc_sqrt
    (Matrix.posSemidef_hermitianPseudoInverse N.posSemidef_laplacianMatrix) (unitDemand s t)

/-- Unordered-pair lift of `mpEffectiveResistance` to `Sym2 V`. -/
noncomputable def mpEffectiveResistanceSym2 (N : ResistorNetwork V) : Sym2 V → ℝ :=
  Sym2.lift ⟨N.mpEffectiveResistance, N.mpEffectiveResistance_symm⟩

theorem mpEffectiveResistanceSym2_def (N : ResistorNetwork V) (e : Sym2 V) :
    N.mpEffectiveResistanceSym2 e =
      Sym2.lift ⟨N.mpEffectiveResistance, N.mpEffectiveResistance_symm⟩ e := rfl

@[simp, grind =]
theorem mpEffectiveResistanceSym2_mk (N : ResistorNetwork V) (s t : V) :
    N.mpEffectiveResistanceSym2 s(s, t) = N.mpEffectiveResistance s t := rfl

theorem mpEffectiveResistanceSym2_nonneg (N : ResistorNetwork V) (e : Sym2 V) :
    0 ≤ N.mpEffectiveResistanceSym2 e := by
  induction e using Sym2.ind with | _ s t => exact N.mpEffectiveResistance_nonneg s t

/-- When `s` and `t` are reachable in `N.supportGraph`, `L_N⁺ δ_{s, t}` is a unit `s`-to-`t`
equilibrium potential. -/
theorem isUnitPotential_hermitianPseudoInverse_mulVec {N : ResistorNetwork V} {s t : V}
    (hreach : N.supportGraph.Reachable s t) :
    N.IsUnitPotential s t (N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand s t)) := by
  obtain ⟨φ, hφ⟩ := (N.exists_isUnitPotential_iff_reachable s t).mpr hreach
  have hLφ : N.laplacianMatrix.mulVec φ = unitDemand s t := by
    rw [laplacianMatrix_mulVec_eq_netCurrent]; exact funext hφ
  have hact : N.laplacianMatrix.mulVec
      (N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand s t)) = unitDemand s t := by
    rw [← hLφ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_hermitianPseudoInverse_mul N.isHermitian_laplacianMatrix]
  rw [laplacianMatrix_mulVec_eq_netCurrent] at hact
  exact fun x ↦ congrFun hact x

/-- **Bridge to Thomson's effective resistance.** On reachable pairs `s, t`, the Moore–Penrose
effective resistance agrees identically with `Basic.lean`'s `N.effectiveResistance s t`. -/
theorem mpEffectiveResistance_eq_effectiveResistance {N : ResistorNetwork V} {s t : V}
    (hreach : N.supportGraph.Reachable s t) :
    N.mpEffectiveResistance s t = N.effectiveResistance s t := by
  have hpot := isUnitPotential_hermitianPseudoInverse_mulVec hreach
  rw [effectiveResistance_eq_of_isUnitPotential hpot, ← sum_mul_unitDemand,
    mpEffectiveResistance_def]
  simp [dotProduct, mul_comm]

/-- On a connected network, `mpEffectiveResistance` and `effectiveResistance` agree everywhere. -/
theorem mpEffectiveResistance_eq_effectiveResistance_of_connected {N : ResistorNetwork V}
    (hconn : N.Connected) (s t : V) :
    N.mpEffectiveResistance s t = N.effectiveResistance s t :=
  mpEffectiveResistance_eq_effectiveResistance (hconn.preconnected s t)

/-- Distinct reachable vertices have strictly positive Moore–Penrose effective resistance. -/
theorem mpEffectiveResistance_pos_of_ne_of_reachable {N : ResistorNetwork V} {s t : V}
    (hst : s ≠ t) (hreach : N.supportGraph.Reachable s t) :
    0 < N.mpEffectiveResistance s t := by
  rw [mpEffectiveResistance_eq_effectiveResistance hreach]
  exact effectiveResistance_pos_of_ne_of_reachable hst hreach

/-- Trace formula `R_mp(s, t) = tr(L_N⁺ * E_{s, t})`. -/
theorem mpEffectiveResistance_eq_trace_mul_rankOnePair (N : ResistorNetwork V) (s t : V) :
    N.mpEffectiveResistance s t =
      (N.laplacianMatrix.hermitianPseudoInverse * rankOnePair s t).trace :=
  (trace_mul_rankOnePair N.laplacianMatrix.hermitianPseudoInverse s t).symm

/-- Shifted-Laplacian formula for connected `N` and `c ≠ 0`:
`R_mp(s, t) = δ_{s, t}ᵀ (L_N + c • J)⁻¹ δ_{s, t}`. -/
theorem mpEffectiveResistance_eq_dotProduct_shiftedLaplacian_inv {N : ResistorNetwork V}
    (hconn : N.Connected) {c : ℝ} (hc : c ≠ 0) (s t : V) :
    N.mpEffectiveResistance s t =
      unitDemand s t ⬝ᵥ (N.shiftedLaplacian c)⁻¹.mulVec (unitDemand s t) :=
  (dotProduct_shiftedLaplacian_inv_mulVec_of_sum_eq_zero hconn hc (sum_unitDemand s t)).symm

/-- Shifted-Laplacian trace formula for connected `N` and `c ≠ 0`:
`tr((L_N + c • J)⁻¹ * E_{s, t}) = R_mp(s, t)`. -/
theorem trace_shiftedLaplacian_inv_mul_rankOnePair {N : ResistorNetwork V}
    (hconn : N.Connected) {c : ℝ} (hc : c ≠ 0) (s t : V) :
    ((N.shiftedLaplacian c)⁻¹ * rankOnePair s t).trace = N.mpEffectiveResistance s t := by
  rw [trace_mul_rankOnePair, ← mpEffectiveResistance_eq_dotProduct_shiftedLaplacian_inv hconn hc]

end MpEffectiveResistance

/-! ### 5. Unconditional Foster's Network Theorem via Trace -/

section FosterTrace

variable [Fintype V] [DecidableEq V]

/-- **Unconditional trace identity for Foster's theorem.** Valid for every finite resistor
network (including disconnected or empty networks):
`(1 / 2) * ∑ i, ∑ j, c(i, j) * R_mp(i, j) = tr(L_N * L_N⁺)`. -/
theorem foster_trace_identity (N : ResistorNetwork V) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * N.mpEffectiveResistance i j =
      (N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse).trace := by
  set P := N.laplacianMatrix.hermitianPseudoInverse with hP
  rw [Matrix.trace_mul_comm]
  calc (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * N.mpEffectiveResistance i j
      = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * (P * rankOnePair i j).trace := by
        simp_rw [mpEffectiveResistance_eq_trace_mul_rankOnePair, ← hP]
    _ = (P * ((1 / 2 : ℝ) • ∑ i : V, ∑ j : V, N.conductance i j • rankOnePair i j)).trace := by
        simp only [Matrix.mul_smul, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
          smul_eq_mul]
    _ = (P * N.laplacianMatrix).trace := by rw [← laplacianMatrix_eq_sum_rankOnePair]

/-- The trace of the orthogonal range projector `L_N * L_N⁺` equals `rank(L_N)`. -/
theorem trace_laplacianMatrix_rangeProj (N : ResistorNetwork V) :
    (N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse).trace =
      (N.laplacianMatrix.rank : ℝ) := by
  set P : Matrix V V ℝ := N.laplacianMatrix.hermitianRangeProj with hP
  have hP_def : P = N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse :=
    Matrix.hermitianRangeProj_def _
  have hidem : P.mulVecLin * P.mulVecLin = (1 : ℝ) • P.mulVecLin := by
    rw [one_smul]; exact LinearMap.ext fun x ↦ by
      simp only [mul_apply_eq_comp, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP,
        Matrix.hermitianRangeProj_mul_self]
  have htr : LinearMap.trace ℝ (V → ℝ) P.mulVecLin =
      1 * (Module.finrank ℝ (LinearMap.range P.mulVecLin) : ℝ) :=
    TauCeti.LinearMap.trace_eq_mul_finrank_range hidem
  have hrange : LinearMap.range P.mulVecLin = LinearMap.range N.laplacianMatrix.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨N.laplacianMatrix.hermitianPseudoInverse.mulVec x, by
        simp [P, hP_def, Matrix.mulVec_mulVec]⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨N.laplacianMatrix.mulVec x, ?_⟩
      change P.mulVec (N.laplacianMatrix.mulVec x) = N.laplacianMatrix.mulVec x
      rw [Matrix.mulVec_mulVec, hP_def,
        Matrix.mul_hermitianPseudoInverse_mul N.isHermitian_laplacianMatrix]
  rw [← hP_def, ← Matrix.trace_mulVecLin_eq P, htr, one_mul, hrange,
    Matrix.finrank_range_mulVecLin]

/-- **Unconditional Foster's theorem (exact rank form).** -/
theorem foster_eq_rank (N : ResistorNetwork V) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * N.mpEffectiveResistance i j =
      (N.laplacianMatrix.rank : ℝ) := by
  rw [foster_trace_identity, trace_laplacianMatrix_rangeProj]

/-- On a nonempty vertex set, `rank(L_N) ≤ |V| - 1` (since constants lie in `ker(L_N)`). -/
theorem rank_laplacianMatrix_le [Nonempty V] (N : ResistorNetwork V) :
    N.laplacianMatrix.rank ≤ Fintype.card V - 1 := by
  have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker N.laplacianMatrix.mulVecLin) := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ?_
    refine ⟨⟨fun _ ↦ (1 : ℝ), LinearMap.mem_ker.mpr (N.laplacianMatrix_mulVec_const 1)⟩, ?_⟩
    intro h0; obtain ⟨v₀⟩ := ‹Nonempty V›
    exact one_ne_zero (congrFun (congrArg Subtype.val h0) v₀)
  have hrn := N.laplacianMatrix.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card ℝ, Matrix.finrank_range_mulVecLin] at hrn
  omega

/-- **Unconditional Foster inequality** (no connectivity assumption required):
`(1 / 2) * ∑ i, ∑ j, c(i, j) * R_mp(i, j) ≤ |V| - 1`. -/
theorem foster_le_card_sub_one [Nonempty V] (N : ResistorNetwork V) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * N.mpEffectiveResistance i j ≤
      (Fintype.card V : ℝ) - 1 := by
  rw [foster_eq_rank]
  have hle : (N.laplacianMatrix.rank : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr N.rank_laplacianMatrix_le
  rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hle

/-- On a connected network, `rank(L_N) = |V| - 1`. -/
theorem rank_laplacianMatrix_of_connected {N : ResistorNetwork V} (hconn : N.Connected) :
    N.laplacianMatrix.rank = Fintype.card V - 1 := by
  have : Nonempty V := hconn.nonempty
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hres := congrArg Matrix.trace (hermitianRangeProj_laplacianMatrix_add_allOnes hconn)
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_allOnesMatrix, Matrix.trace_one,
    Matrix.hermitianRangeProj_def, trace_laplacianMatrix_rangeProj] at hres
  have hcast : (N.laplacianMatrix.rank : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    change (N.laplacianMatrix.rank : ℝ) + n⁻¹ * n = n at hres
    rw [inv_mul_cancel₀ hn_ne] at hres; linarith
  exact Nat.cast_injective hcast

/-- Connected Foster identity for `mpEffectiveResistance`. -/
theorem foster_mpEffectiveResistance_of_connected {N : ResistorNetwork V} (hconn : N.Connected) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, N.conductance i j * N.mpEffectiveResistance i j =
      (Fintype.card V : ℝ) - 1 := by
  have : Nonempty V := hconn.nonempty
  rw [foster_eq_rank, rank_laplacianMatrix_of_connected hconn, Nat.cast_sub Fintype.card_pos,
    Nat.cast_one]

/-- Unordered-pair (`Sym2 V`) version of `foster_eq_rank`. -/
theorem foster_sum_sym2_eq_rank (N : ResistorNetwork V) :
    ∑ e : Sym2 V, N.conductanceSym2 e * N.mpEffectiveResistanceSym2 e =
      (N.laplacianMatrix.rank : ℝ) := by
  have hsym : ∀ i j : V, N.conductance i j * N.mpEffectiveResistance i j =
      N.conductance j i * N.mpEffectiveResistance j i :=
    fun i j ↦ by rw [N.conductance_symm, N.mpEffectiveResistance_symm]
  have htwo := two_smul_sum_sym2
    (fun i j ↦ N.conductance i j * N.mpEffectiveResistance i j) hsym
    (fun i ↦ by simp [N.conductance_self])
  have hlhs : ∑ e : Sym2 V,
        Sym2.lift ⟨fun i j ↦ N.conductance i j * N.mpEffectiveResistance i j, hsym⟩ e =
      ∑ e : Sym2 V, N.conductanceSym2 e * N.mpEffectiveResistanceSym2 e :=
    Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ i j => rfl
  rw [hlhs, two_smul] at htwo; linarith [foster_eq_rank N]

/-- Unordered-pair (`Sym2 V`) version of the unconditional Foster inequality. -/
theorem foster_sum_sym2_le_card_sub_one [Nonempty V] (N : ResistorNetwork V) :
    ∑ e : Sym2 V, N.conductanceSym2 e * N.mpEffectiveResistanceSym2 e ≤
      (Fintype.card V : ℝ) - 1 := by
  rw [foster_sum_sym2_eq_rank]
  have hle : (N.laplacianMatrix.rank : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr N.rank_laplacianMatrix_le
  rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hle

/-- Unordered-pair (`Sym2 V`) Foster identity for connected networks. -/
theorem foster_sum_sym2_of_connected {N : ResistorNetwork V} (hconn : N.Connected) :
    ∑ e : Sym2 V, N.conductanceSym2 e * N.mpEffectiveResistanceSym2 e =
      (Fintype.card V : ℝ) - 1 := by
  have : Nonempty V := hconn.nonempty
  rw [foster_sum_sym2_eq_rank, rank_laplacianMatrix_of_connected hconn,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end FosterTrace

end ResistorNetwork

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma hermitianPseudoInverse_eq_quarter_of_sq_eq_two_smul {V : Type*} [Fintype V]
    [DecidableEq V] {L : Matrix V V ℝ} (hH : L.IsHermitian) (hsq : L * L = (2 : ℝ) • L) :
    L.hermitianPseudoInverse = (1 / 4 : ℝ) • L := by
  symm
  refine Matrix.eq_hermitianPseudoInverse_of_penrose hH ?_ ?_ ?_ ?_
  · rw [Matrix.mul_smul, Matrix.smul_mul, hsq, Matrix.smul_mul, hsq, smul_smul, smul_smul]; norm_num
  · rw [Matrix.smul_mul, Matrix.mul_smul, hsq, Matrix.smul_mul, Matrix.smul_mul, hsq,
      smul_smul, smul_smul, smul_smul]; norm_num
  · rw [Matrix.mul_smul, hsq, smul_smul]; exact isHermitian_smul_real hH _
  · rw [Matrix.smul_mul, hsq, smul_smul]; exact isHermitian_smul_real hH _

/-- Connected `Fin 2` single-edge witness (`c(0, 1) = 1`): `N` is connected, `L_N + J` is
positive definite, `L_N⁺ = (1/4) • L_N`, `R_mp(0, 1) = R_eff(0, 1) = 1`, and
`tr(L_N * L_N⁺) = 1 = |V| - 1`. -/
theorem exists_connected_two_vertex_witness :
    ∃ N : ResistorNetwork (Fin 2),
      N.Connected ∧ (N.shiftedLaplacian 1).PosDef ∧
      N.laplacianMatrix.hermitianPseudoInverse = (1 / 4 : ℝ) • N.laplacianMatrix ∧
      N.mpEffectiveResistance 0 1 = 1 ∧ N.effectiveResistance 0 1 = 1 ∧
      (N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse).trace = 1 := by
  let N : ResistorNetwork (Fin 2) :=
    { conductance := fun i j ↦ if i = j then 0 else 1
      conductance_nonneg := fun i j ↦ by split_ifs <;> norm_num
      conductance_symm := fun i j ↦ by by_cases h : i = j <;> simp [h, eq_comm]
      conductance_self := fun i ↦ by simp }
  have hconn : N.Connected := SimpleGraph.Connected.mk fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by simp [N, huv])
  have hsq : N.laplacianMatrix * N.laplacianMatrix = (2 : ℝ) • N.laplacianMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two, ResistorNetwork.laplacianMatrix_apply] <;>
      norm_num
  have hpinv :=
    hermitianPseudoInverse_eq_quarter_of_sq_eq_two_smul N.isHermitian_laplacianMatrix hsq
  have hmp : N.mpEffectiveResistance 0 1 = 1 := by
    rw [ResistorNetwork.mpEffectiveResistance_eq_entry, hpinv]
    simp [N, ResistorNetwork.laplacianMatrix_apply, Fin.sum_univ_two]; norm_num
  refine ⟨N, hconn, (ResistorNetwork.posDef_shiftedLaplacian_iff one_pos).mpr hconn, hpinv, hmp, ?_,
    ?_⟩
  · rw [← ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected hconn, hmp]
  · rw [← N.foster_trace_identity, N.foster_mpEffectiveResistance_of_connected hconn]; norm_num

/-- Disconnected `Fin 2` empty-network witness (`c ≡ 0`): `¬ N.Connected`,
`¬ (N.shiftedLaplacian 1).PosDef`, and `tr(L_N * L_N⁺) = 0 < 1 = |V| - 1`. -/
theorem exists_disconnected_two_vertex_witness :
    ∃ N : ResistorNetwork (Fin 2),
      ¬ N.Connected ∧ ¬ (N.shiftedLaplacian 1).PosDef ∧
      (N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse).trace = 0 := by
  let N : ResistorNetwork (Fin 2) :=
    { conductance := fun _ _ ↦ 0
      conductance_nonneg := fun _ _ ↦ le_rfl
      conductance_symm := fun _ _ ↦ rfl
      conductance_self := fun _ ↦ rfl }
  have hL0 : N.laplacianMatrix = 0 :=
    (N.laplacianMatrix_eq_zero_iff_conductance_zero).mpr fun _ _ ↦ rfl
  have hnc : ¬ N.Connected := fun h ↦ by
    obtain ⟨w⟩ := h.preconnected 0 1
    cases w with | cons hadj _ => exact lt_irrefl (0 : ℝ) hadj
  exact ⟨N, hnc, fun hpd ↦ hnc ((ResistorNetwork.posDef_shiftedLaplacian_iff one_pos).mp hpd),
    by simp [hL0]⟩

/-- Disconnected `Fin 3` witness (single edge `{0, 1}` of conductance `1`, vertex `2` isolated):
demonstrates sharpness of the reachability hypothesis in
`mpEffectiveResistance_eq_effectiveResistance` (`R_mp(0, 2) = 1/4 ≠ 0 = R_eff(0, 2)`) and
intermediate rank `0 < tr(L_N * L_N⁺) = 1 < 2 = |V| - 1`. -/
theorem exists_disconnected_three_vertex_separation_witness :
    ∃ N : ResistorNetwork (Fin 3),
      ¬ N.supportGraph.Reachable 0 2 ∧
      N.mpEffectiveResistance 0 1 = 1 ∧ N.mpEffectiveResistance 0 2 = 1 / 4 ∧
      N.effectiveResistance 0 2 = 0 ∧
      N.mpEffectiveResistance 0 2 ≠ N.effectiveResistance 0 2 ∧
      (N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse).trace = 1 := by
  let c : Fin 3 → Fin 3 → ℝ := fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  let N : ResistorNetwork (Fin 3) :=
    { conductance := c
      conductance_nonneg := fun i j ↦ by dsimp only [c]; split_ifs <;> norm_num
      conductance_symm := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [c]
      conductance_self := fun i ↦ by fin_cases i <;> simp [c] }
  have hnr : ¬ N.supportGraph.Reachable 0 2 := by
    rintro ⟨w⟩
    have hstep : ∀ {a b : Fin 3}, N.supportGraph.Walk a b → a ≠ 2 → b ≠ 2 := by
      intro a b p; induction p with
      | nil => exact id
      | @cons u v _ hadj _ ih =>
        intro hu; refine ih ?_; fin_cases u <;> fin_cases v <;> simp [N, c] at hadj hu ⊢
    exact hstep w (by decide) rfl
  have hsq : N.laplacianMatrix * N.laplacianMatrix = (2 : ℝ) • N.laplacianMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [N, c, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        ResistorNetwork.laplacianMatrix_apply] <;> norm_num
  have hpinv :=
    hermitianPseudoInverse_eq_quarter_of_sq_eq_two_smul N.isHermitian_laplacianMatrix hsq
  have hmp01 : N.mpEffectiveResistance 0 1 = 1 := by
    rw [ResistorNetwork.mpEffectiveResistance_eq_entry, hpinv]
    simp only [N, c, Matrix.smul_apply, smul_eq_mul, ResistorNetwork.laplacianMatrix_apply,
      Fin.sum_univ_three]; norm_num
  have hmp02 : N.mpEffectiveResistance 0 2 = 1 / 4 := by
    rw [ResistorNetwork.mpEffectiveResistance_eq_entry, hpinv]
    simp only [N, c, Matrix.smul_apply, smul_eq_mul, ResistorNetwork.laplacianMatrix_apply,
      Fin.sum_univ_three]; norm_num
  have heff02 : N.effectiveResistance 0 2 = 0 := by
    have hempty : {θ | N.IsUnitFlow 0 2 θ} = ∅ := by
      ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hθ ↦ hnr ((N.exists_isUnitFlow_iff_reachable 0 2).mp ⟨θ, hθ⟩)
    rw [ResistorNetwork.effectiveResistance_def, hempty, Set.image_empty, Real.sInf_empty]
  have htr : (N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse).trace = 1 := by
    rw [hpinv, Matrix.mul_smul, hsq, smul_smul, Matrix.trace_smul, smul_eq_mul,
      ResistorNetwork.trace_laplacianMatrix]
    simp only [N, c, Fin.sum_univ_three]; norm_num
  exact ⟨N, hnr, hmp01, hmp02, heff02, by linarith, htr⟩

end Witnesses

end ElectricalNetwork

end
