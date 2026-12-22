module

public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import PaperLib.Probability.RandomWalk.LatticeWalk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Probability.RandomWalk.PolyaDimension

/-!
# Simple Random Walk Green Kernel on Locally Finite Connected Simple Graphs

This module models simple random walks on locally finite simple graphs directly on Mathlib's
`SimpleGraph V`, bridging to the real stochastic-matrix Green kernel infrastructure in
`PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel` and to the integer lattice walk
`PaperLib.ProbabilityTheory.latticeWalk` in
`PaperLib.Probability.RandomWalk.LatticeWalk.Basic` and
`PaperLib.Probability.RandomWalk.PolyaDimension`:

1. **Simple random walk transition matrix (`SimpleGraph.srwMatrix`)**:
   one-step transition probabilities `G.srwMatrix x y = (G.degree x : ℝ)⁻¹` when `G.Adj x y` and
   `0` otherwise, row-finiteness for every locally finite graph, and row-stochasticity whenever
   every vertex has positive degree (in particular, for every nontrivial connected graph).
2. **Reversibility and strict positivity**:
   detailed balance `(G.degree x : ℝ) * G.srwMatrix x y = (G.degree y : ℝ) * G.srwMatrix y x`,
   iterated `n`-step detailed balance for `matrixPow G.srwMatrix n`, reachability on connected
   graphs via walk induction, Green-function symmetry
   `(G.degree x : ℝ) * greenFun G.srwMatrix x y = (G.degree y : ℝ) * greenFun G.srwMatrix y x`,
   and strict positivity `0 < greenFun G.srwMatrix x o` on connected nontrivial transient graphs.
3. **Discrete Laplacian Green equation, superharmonic minimality, and infimum zero**:
   the point-source Laplacian identity
   `∑ y ∈ G.neighborFinset x, (greenFun G.srwMatrix x o - greenFun G.srwMatrix y o) =`
   `if x = o then (G.degree o : ℝ) else 0`,
   superharmonicity and off-origin harmonicity, minimality of `x ↦ greenFun G.srwMatrix x o` among
   all nonnegative discrete superharmonic functions with unit source at `o`, and the consequent
   vanishing infimum `sInf (Set.range (fun x ↦ greenFun G.srwMatrix x o)) = 0`.
4. **Standard integer lattice graph (`SimpleGraph.latticeGraph d`) and `latticeWalk d` bridge**:
   the nearest-neighbor graph on `Fin d → ℤ`, local finiteness with explicit `2d`-element
   `neighborFinset`, `2d`-regularity, connectivity for `[NeZero d]`, kernel identification
   `transitionKernelOfMatrix (latticeGraph d).srwMatrix =`
   `PaperLib.ProbabilityTheory.latticeWalk d`,
   Green-function series representation, Pólya transience characterization
   `IsTransientChain (latticeGraph d).srwMatrix ↔ 3 ≤ d`, and `[Nontrivial]` witnesses contrasting
   `d = 3` (transient) with `d = 2` (recurrent).

## Main declarations

* `SimpleGraph.srwMatrix`, `SimpleGraph.srwMatrix_def`, `SimpleGraph.srwMatrix_of_adj`,
  `SimpleGraph.srwMatrix_of_not_adj`, `SimpleGraph.srwMatrix_self`,
  `SimpleGraph.srwMatrix_nonneg`, `SimpleGraph.isRowFiniteMatrix_srwMatrix`,
  `SimpleGraph.isStochasticMatrix_srwMatrix`,
  `SimpleGraph.isStochasticMatrix_srwMatrix_of_connected`.
* `SimpleGraph.degree_mul_srwMatrix_symm`, `SimpleGraph.degree_mul_matrixPow_srwMatrix_symm`,
  `SimpleGraph.exists_matrixPow_srwMatrix_pos_of_connected`,
  `SimpleGraph.degree_mul_greenFun_srwMatrix_symm`, `SimpleGraph.greenFun_srwMatrix_pos`.
* `SimpleGraph.sum_neighborFinset_sub_greenFun_srwMatrix`,
  `SimpleGraph.greenFun_srwMatrix_superharmonic`,
  `SimpleGraph.greenFun_srwMatrix_harmonic_of_ne`,
  `SimpleGraph.greenFun_srwMatrix_le_of_superharmonic`,
  `SimpleGraph.sInf_range_greenFun_srwMatrix_eq_zero`.
* `SimpleGraph.latticeGraph`, `SimpleGraph.latticeGraph_adj`,
  `SimpleGraph.latticeGraph_adj_iff_sum_abs_sub_eq_one`,
  `SimpleGraph.instLocallyFiniteLatticeGraph`, `SimpleGraph.neighborFinset_latticeGraph`,
  `SimpleGraph.degree_latticeGraph`, `SimpleGraph.connected_latticeGraph`,
  `SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph`,
  `SimpleGraph.greenFun_srwMatrix_latticeGraph_eq_tsum`,
  `SimpleGraph.isTransientChain_srwMatrix_latticeGraph_iff`,
  `SimpleGraph.isTransientChain_srwMatrix_latticeGraph_three`,
  `SimpleGraph.not_isTransientChain_srwMatrix_latticeGraph_two`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open TauCeti.Probability PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Finset

namespace SimpleGraph

/-! ### 1. Simple Random Walk Transition Matrix -/

section SRWMatrix

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Transition probability matrix of the simple random walk on a locally finite simple graph `G`:
`G.srwMatrix x y = (G.degree x : ℝ)⁻¹` if `G.Adj x y`, and `0` otherwise. -/
noncomputable def srwMatrix (x y : V) : ℝ := by
  classical
  exact if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0

/-- Definitional expansion of `SimpleGraph.srwMatrix`. -/
theorem srwMatrix_def (x y : V) [Decidable (G.Adj x y)] :
    G.srwMatrix x y = if G.Adj x y then (G.degree x : ℝ)⁻¹ else 0 := by
  classical
  simp only [srwMatrix]
  split_ifs <;> rfl

/-- On adjacent vertices, `G.srwMatrix x y = (G.degree x : ℝ)⁻¹`. -/
@[simp, grind =]
theorem srwMatrix_of_adj {x y : V} (h : G.Adj x y) :
    G.srwMatrix x y = (G.degree x : ℝ)⁻¹ := by
  classical
  rw [srwMatrix_def, ite_eq_left h]

/-- On non-adjacent vertices, `G.srwMatrix x y = 0`. -/
@[simp, grind =]
theorem srwMatrix_of_not_adj {x y : V} (h : ¬ G.Adj x y) :
    G.srwMatrix x y = 0 := by
  classical
  rw [srwMatrix_def, ite_eq_right h]

/-- Diagonal entries of `G.srwMatrix` vanish because `G` is loopless. -/
@[grind =]
theorem srwMatrix_self (x : V) : G.srwMatrix x x = 0 :=
  G.srwMatrix_of_not_adj (G.loopless.irrefl x)

/-- Every entry of `G.srwMatrix` is nonnegative. -/
theorem srwMatrix_nonneg (x y : V) : 0 ≤ G.srwMatrix x y := by
  classical
  rw [srwMatrix_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Every row of `G.srwMatrix` is finitely supported, hence `G.srwMatrix` is row-finite. -/
theorem isRowFiniteMatrix_srwMatrix : IsRowFiniteMatrix G.srwMatrix := by
  intro x
  refine (G.neighborFinset x).finite_toSet.subset fun y hy ↦ ?_
  by_contra hnot
  rw [Finset.mem_coe, G.mem_neighborFinset] at hnot
  exact hy (G.srwMatrix_of_not_adj hnot)

/-- Row sum of `G.srwMatrix x y * f y` reduces to an average over `G.neighborFinset x`. -/
theorem tsum_srwMatrix_mul (f : V → ℝ) (x : V) :
    ∑' y : V, G.srwMatrix x y * f y =
      (G.degree x : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, f y := by
  rw [tsum_eq_sum (s := G.neighborFinset x)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [G.srwMatrix_of_adj ((G.mem_neighborFinset x y).mp hy)]
  · intro y hy
    rw [G.srwMatrix_of_not_adj (by rwa [← G.mem_neighborFinset]), zero_mul]

/-- The simple random walk matrix `G.srwMatrix` is row-stochastic whenever every vertex has
positive degree. -/
theorem isStochasticMatrix_srwMatrix (hdeg : ∀ x : V, 0 < G.degree x) :
    IsStochasticMatrix G.srwMatrix := by
  refine ⟨G.srwMatrix_nonneg, fun x ↦ ?_⟩
  refine ⟨summable_of_ne_finset_zero (s := G.neighborFinset x) fun y hy ↦
    G.srwMatrix_of_not_adj (by rwa [← G.mem_neighborFinset]), ?_⟩
  have h1 : ∑' y : V, G.srwMatrix x y = ∑' y : V, G.srwMatrix x y * 1 := by simp
  rw [h1, G.tsum_srwMatrix_mul (fun _ ↦ 1) x, Finset.sum_const, G.card_neighborFinset_eq_degree,
    nsmul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hdeg x).ne')]

/-- The simple random walk matrix `G.srwMatrix` of a connected locally finite graph on a
nontrivial vertex type is row-stochastic. -/
theorem isStochasticMatrix_srwMatrix_of_connected [Nontrivial V] (hconn : G.Connected) :
    IsStochasticMatrix G.srwMatrix :=
  G.isStochasticMatrix_srwMatrix fun x ↦ hconn.preconnected.degree_pos_of_nontrivial x

/-- One-step detailed balance for `G.srwMatrix` with respect to the vertex degree measure:
`(G.degree x : ℝ) * G.srwMatrix x y = (G.degree y : ℝ) * G.srwMatrix y x`. -/
theorem degree_mul_srwMatrix_symm (x y : V) :
    (G.degree x : ℝ) * G.srwMatrix x y = (G.degree y : ℝ) * G.srwMatrix y x := by
  by_cases hxy : G.Adj x y
  · have hx : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hxy.degree_pos_left.ne'
    have hy : (G.degree y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hxy.degree_pos_right.ne'
    rw [G.srwMatrix_of_adj hxy, G.srwMatrix_of_adj hxy.symm, mul_inv_cancel₀ hx, mul_inv_cancel₀ hy]
  · have hyx : ¬ G.Adj y x := fun h ↦ hxy h.symm
    rw [G.srwMatrix_of_not_adj hxy, G.srwMatrix_of_not_adj hyx, mul_zero, mul_zero]

end SRWMatrix

/-! ### 2. Reversibility and Strict Positivity on Connected Graphs -/

section ReversibilityAndPositivity

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
variable (G : SimpleGraph V) [G.LocallyFinite]

/-- `n`-step detailed balance for the simple random walk on a locally finite graph with positive
degrees:
`(G.degree x : ℝ) * matrixPow G.srwMatrix n x y = (G.degree y : ℝ) * matrixPow G.srwMatrix n y x`.
-/
theorem degree_mul_matrixPow_srwMatrix_symm (hdeg : ∀ v : V, 0 < G.degree v) (n : ℕ) (x y : V) :
    (G.degree x : ℝ) * matrixPow G.srwMatrix n x y =
      (G.degree y : ℝ) * matrixPow G.srwMatrix n y x := by
  have hP : IsStochasticMatrix G.srwMatrix := G.isStochasticMatrix_srwMatrix hdeg
  induction n generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [matrixPow_zero_of_ne _ hxy, matrixPow_zero_of_ne _ (Ne.symm hxy), mul_zero, mul_zero]
  | succ n ih =>
    have hL : (G.degree x : ℝ) * matrixPow G.srwMatrix (n + 1) x y =
        ∑' w : V, (G.degree x : ℝ) * (G.srwMatrix x w * matrixPow G.srwMatrix n w y) := by
      rw [matrixPow_succ_left hP n x y, tsum_mul_left]
    have hR : (G.degree y : ℝ) * matrixPow G.srwMatrix (n + 1) y x =
        ∑' w : V, (G.degree y : ℝ) * (matrixPow G.srwMatrix n y w * G.srwMatrix w x) := by
      rw [matrixPow_succ_right hP n y x, tsum_mul_left]
    rw [hL, hR]
    refine tsum_congr fun w ↦ ?_
    calc (G.degree x : ℝ) * (G.srwMatrix x w * matrixPow G.srwMatrix n w y)
        = ((G.degree x : ℝ) * G.srwMatrix x w) * matrixPow G.srwMatrix n w y := by ring
      _ = ((G.degree w : ℝ) * G.srwMatrix w x) * matrixPow G.srwMatrix n w y := by
          rw [G.degree_mul_srwMatrix_symm x w]
      _ = ((G.degree w : ℝ) * matrixPow G.srwMatrix n w y) * G.srwMatrix w x := by ring
      _ = ((G.degree y : ℝ) * matrixPow G.srwMatrix n y w) * G.srwMatrix w x := by
          rw [ih w y]
      _ = (G.degree y : ℝ) * (matrixPow G.srwMatrix n y w * G.srwMatrix w x) := by ring

private theorem matrixPow_srwMatrix_pos_of_walk (hdeg : ∀ v : V, 0 < G.degree v)
    {x y : V} (p : G.Walk x y) :
    0 < matrixPow G.srwMatrix p.length x y := by
  have hP : IsStochasticMatrix G.srwMatrix := G.isStochasticMatrix_srwMatrix hdeg
  induction p with
  | nil =>
    simp [matrixPow_zero_self]
  | @cons u v w huv q ih =>
    have hstep : 0 < G.srwMatrix u v := by
      rw [G.srwMatrix_of_adj huv]
      exact inv_pos.mpr (Nat.cast_pos.mpr (hdeg u))
    have hlen : (Walk.cons huv q).length = 1 + q.length := by
      simp [Walk.length_cons, Nat.add_comm]
    rw [hlen]
    have hle := mul_le_matrixPow_add hP 1 q.length u v w
    rw [matrixPow_one hP] at hle
    exact lt_of_lt_of_le (mul_pos hstep ih) hle

/-- On a connected locally finite graph on a nontrivial vertex type, every pair of vertices is
mutually reachable in finitely many steps with strictly positive probability. -/
theorem exists_matrixPow_srwMatrix_pos_of_connected [Nontrivial V] (hconn : G.Connected)
    (x y : V) : ∃ n : ℕ, 0 < matrixPow G.srwMatrix n x y := by
  obtain ⟨p⟩ := hconn x y
  exact ⟨p.length,
    G.matrixPow_srwMatrix_pos_of_walk (fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v) p⟩

/-- Detailed balance for the Green function of a transient simple random walk on a locally finite
graph with positive degrees:
`(G.degree x : ℝ) * greenFun G.srwMatrix x y = (G.degree y : ℝ) * greenFun G.srwMatrix y x`. -/
theorem degree_mul_greenFun_srwMatrix_symm (hdeg : ∀ v : V, 0 < G.degree v)
    (ht : IsTransientChain G.srwMatrix) (x y : V) :
    (G.degree x : ℝ) * greenFun G.srwMatrix x y =
      (G.degree y : ℝ) * greenFun G.srwMatrix y x := by
  have hP : IsStochasticMatrix G.srwMatrix := G.isStochasticMatrix_srwMatrix hdeg
  rw [greenFun_eq_tsum hP (ht.greenFunENNReal_ne_top hP x y),
    greenFun_eq_tsum hP (ht.greenFunENNReal_ne_top hP y x), ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun n ↦ G.degree_mul_matrixPow_srwMatrix_symm hdeg n x y

/-- On a connected nontrivial locally finite graph whose simple random walk is transient, the
Green function `greenFun G.srwMatrix x o` is strictly positive for all `x o : V`. -/
theorem greenFun_srwMatrix_pos [Nontrivial V] (hconn : G.Connected)
    (ht : IsTransientChain G.srwMatrix) (x o : V) :
    0 < greenFun G.srwMatrix x o :=
  (greenFun_pos_iff_exists_matrixPow_pos (G.isStochasticMatrix_srwMatrix_of_connected hconn) ht
    x o).mpr (G.exists_matrixPow_srwMatrix_pos_of_connected hconn x o)

end ReversibilityAndPositivity

/-! ### 3. Discrete Laplacian Green Equation, Minimality, and Infimum Zero -/

section LaplacianAndMinimality

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
variable (G : SimpleGraph V) [G.LocallyFinite]

/-- **Discrete Laplacian Green equation**: for a connected nontrivial locally finite transient
graph `G`, the unnormalized discrete Laplacian of `x ↦ greenFun G.srwMatrix x o` equals
`(G.degree o : ℝ)` at `x = o` and `0` elsewhere. -/
theorem sum_neighborFinset_sub_greenFun_srwMatrix [Nontrivial V] (hconn : G.Connected)
    (ht : IsTransientChain G.srwMatrix) (x o : V) [Decidable (x = o)] :
    ∑ y ∈ G.neighborFinset x,
        (greenFun G.srwMatrix x o - greenFun G.srwMatrix y o) =
      if x = o then (G.degree o : ℝ) else 0 := by
  have hP : IsStochasticMatrix G.srwMatrix := G.isStochasticMatrix_srwMatrix_of_connected hconn
  have hdx : (G.degree x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hconn.preconnected.degree_pos_of_nontrivial x).ne'
  have hgreen := greenFun_eq_delta_add_left hP ht x o
  rw [G.tsum_srwMatrix_mul (fun y ↦ greenFun G.srwMatrix y o) x] at hgreen
  have hmul := congrArg (fun t : ℝ ↦ (G.degree x : ℝ) * t) hgreen
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hdx, one_mul] at hmul
  rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  split_ifs with hxo
  · subst hxo
    rw [ite_eq_left rfl, mul_one] at hmul
    linarith
  · rw [ite_eq_right hxo, mul_zero, zero_add] at hmul
    linarith

/-- The Green function `x ↦ greenFun G.srwMatrix x o` is discrete superharmonic everywhere. -/
theorem greenFun_srwMatrix_superharmonic [Nontrivial V] (hconn : G.Connected)
    (ht : IsTransientChain G.srwMatrix) (x o : V) :
    0 ≤ ∑ y ∈ G.neighborFinset x,
      (greenFun G.srwMatrix x o - greenFun G.srwMatrix y o) := by
  classical
  rw [G.sum_neighborFinset_sub_greenFun_srwMatrix hconn ht x o]
  split_ifs
  · positivity
  · exact le_rfl

/-- The Green function `x ↦ greenFun G.srwMatrix x o` is discrete harmonic away from `o`. -/
theorem greenFun_srwMatrix_harmonic_of_ne [Nontrivial V] (hconn : G.Connected)
    (ht : IsTransientChain G.srwMatrix) {x o : V} (hxo : x ≠ o) :
    ∑ y ∈ G.neighborFinset x,
      (greenFun G.srwMatrix x o - greenFun G.srwMatrix y o) = 0 := by
  classical
  rw [G.sum_neighborFinset_sub_greenFun_srwMatrix hconn ht x o, ite_eq_right hxo]

private theorem sum_range_matrixPow_le_of_superharmonic_step
    [DecidableEq V] (hdeg : ∀ v : V, 0 < G.degree v) {o : V} {u : V → ℝ}
    (hu_step : ∀ x : V,
      (if x = o then (1 : ℝ) else 0) + ∑' y : V, G.srwMatrix x y * u y ≤ u x)
    (N : ℕ) :
    ∀ x : V,
      (∑ n ∈ Finset.range N, matrixPow G.srwMatrix n x o) +
          ∑' y : V, matrixPow G.srwMatrix N x y * u y ≤ u x := by
  have hP : IsStochasticMatrix G.srwMatrix := G.isStochasticMatrix_srwMatrix hdeg
  have hfin : IsRowFiniteMatrix G.srwMatrix := G.isRowFiniteMatrix_srwMatrix
  induction N with
  | zero =>
    intro x
    rw [Finset.sum_range_zero, zero_add]
    rw [tsum_eq_single x]
    · rw [matrixPow_zero_self, one_mul]
    · intro y hyx
      rw [matrixPow_zero_of_ne _ (Ne.symm hyx), zero_mul]
  | succ N ih =>
    intro x
    have hsum_step : Summable (fun y : V ↦ G.srwMatrix x y * u y) :=
      summable_mul_of_isRowFiniteMatrix hfin u x
    have hsum_rhs : Summable (fun y : V ↦
        G.srwMatrix x y * ((∑ n ∈ Finset.range N, matrixPow G.srwMatrix n y o) +
          ∑' z : V, matrixPow G.srwMatrix N y z * u z)) :=
      summable_mul_of_isRowFiniteMatrix hfin _ x
    have hmono : ∑' y : V, G.srwMatrix x y *
          ((∑ n ∈ Finset.range N, matrixPow G.srwMatrix n y o) +
            ∑' z : V, matrixPow G.srwMatrix N y z * u z) ≤
        ∑' y : V, G.srwMatrix x y * u y :=
      hsum_rhs.tsum_le_tsum
        (fun y ↦ mul_le_mul_of_nonneg_left (ih y) (G.srwMatrix_nonneg x y)) hsum_step
    have hsplit : ∑' y : V, G.srwMatrix x y *
          ((∑ n ∈ Finset.range N, matrixPow G.srwMatrix n y o) +
            ∑' z : V, matrixPow G.srwMatrix N y z * u z) =
        (∑ n ∈ Finset.range N, matrixPow G.srwMatrix (n + 1) x o) +
          ∑' z : V, matrixPow G.srwMatrix (N + 1) x z * u z := by
      have hterm : (fun y : V ↦ G.srwMatrix x y *
            ((∑ n ∈ Finset.range N, matrixPow G.srwMatrix n y o) +
              ∑' z : V, matrixPow G.srwMatrix N y z * u z)) =
          fun y : V ↦ (G.srwMatrix x y * ∑ n ∈ Finset.range N, matrixPow G.srwMatrix n y o) +
            (G.srwMatrix x y * ∑' z : V, matrixPow G.srwMatrix N y z * u z) := by
        ext y; ring
      rw [hterm,
        (summable_mul_of_isRowFiniteMatrix hfin _ x).tsum_add
          (summable_mul_of_isRowFiniteMatrix hfin _ x)]
      congr 1
      · calc ∑' y : V, G.srwMatrix x y * ∑ n ∈ Finset.range N, matrixPow G.srwMatrix n y o
            = ∑' y : V, ∑ n ∈ Finset.range N, G.srwMatrix x y * matrixPow G.srwMatrix n y o :=
              tsum_congr fun y ↦ Finset.mul_sum _ _ _
          _ = ∑ n ∈ Finset.range N, ∑' y : V, G.srwMatrix x y * matrixPow G.srwMatrix n y o :=
              Summable.tsum_finsetSum fun n _ ↦ summable_mul_of_isRowFiniteMatrix hfin _ x
          _ = ∑ n ∈ Finset.range N, matrixPow G.srwMatrix (n + 1) x o :=
              Finset.sum_congr rfl fun n _ ↦ (matrixPow_succ_left hP n x o).symm
      · have hfinN := isRowFiniteMatrix_matrixPow hP hfin N
        let S : Finset V := (G.neighborFinset x).biUnion fun y ↦ (hfinN y).toFinset
        have hsub : ∀ z ∉ S, matrixPow G.srwMatrix (N + 1) x z = 0 := by
          intro z hz
          rw [matrixPow_succ_left hP N x z, tsum_eq_sum (s := G.neighborFinset x)]
          · refine Finset.sum_eq_zero fun y hy ↦ ?_
            have h0 : matrixPow G.srwMatrix N y z = 0 := by
              by_contra hne
              exact hz (Finset.mem_biUnion.mpr ⟨y, hy, (Set.Finite.mem_toFinset _).mpr hne⟩)
            rw [h0, mul_zero]
          · intro y hy
            rw [G.srwMatrix_of_not_adj (by rwa [← G.mem_neighborFinset]), zero_mul]
        calc ∑' y : V, G.srwMatrix x y * ∑' z : V, matrixPow G.srwMatrix N y z * u z
            = ∑ y ∈ G.neighborFinset x,
                G.srwMatrix x y * ∑' z : V, matrixPow G.srwMatrix N y z * u z :=
              tsum_eq_sum fun y hy ↦ by
                rw [G.srwMatrix_of_not_adj (by rwa [← G.mem_neighborFinset]), zero_mul]
          _ = ∑ y ∈ G.neighborFinset x,
                G.srwMatrix x y * ∑ z ∈ S, matrixPow G.srwMatrix N y z * u z := by
              refine Finset.sum_congr rfl fun y hy ↦ ?_
              congr 1
              refine tsum_eq_sum fun z hz ↦ ?_
              have h0 : matrixPow G.srwMatrix N y z = 0 := by
                by_contra hne
                exact hz (Finset.mem_biUnion.mpr ⟨y, hy, (Set.Finite.mem_toFinset _).mpr hne⟩)
              rw [h0, zero_mul]
          _ = ∑ y ∈ G.neighborFinset x, ∑ z ∈ S,
                G.srwMatrix x y * matrixPow G.srwMatrix N y z * u z := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun z _ ↦ by ring
          _ = ∑ z ∈ S, (∑ y ∈ G.neighborFinset x,
                G.srwMatrix x y * matrixPow G.srwMatrix N y z) * u z := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun z _ ↦ (Finset.sum_mul _ _ _).symm
          _ = ∑ z ∈ S, matrixPow G.srwMatrix (N + 1) x z * u z := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              congr 1
              rw [matrixPow_succ_left hP N x z]
              exact (tsum_eq_sum fun y hy ↦ by
                rw [G.srwMatrix_of_not_adj (by rwa [← G.mem_neighborFinset]), zero_mul]).symm
          _ = ∑' z : V, matrixPow G.srwMatrix (N + 1) x z * u z :=
              (tsum_eq_sum fun z hz ↦ by rw [hsub z hz, zero_mul]).symm
    have hrange : ∑ n ∈ Finset.range (N + 1), matrixPow G.srwMatrix n x o =
        (if x = o then (1 : ℝ) else 0) +
          ∑ n ∈ Finset.range N, matrixPow G.srwMatrix (n + 1) x o := by
      rw [Finset.sum_range_succ', add_comm, matrixPow_zero_eq_ite]
    linarith [hu_step x, hmono, hsplit, hrange]

/-- **Minimality of the Green function**: on a connected nontrivial locally finite transient graph
`G`, any nonnegative discrete superharmonic function `u : V → ℝ` with discrete Laplacian at least
`G.degree o` at `o` dominates `greenFun G.srwMatrix · o` everywhere. -/
theorem greenFun_srwMatrix_le_of_superharmonic [Nontrivial V] (hconn : G.Connected)
    (ht : IsTransientChain G.srwMatrix) {o : V} {u : V → ℝ}
    (hu_nonneg : ∀ x : V, 0 ≤ u x)
    (hu_super : ∀ x : V, 0 ≤ ∑ y ∈ G.neighborFinset x, (u x - u y))
    (hu_source : (G.degree o : ℝ) ≤ ∑ y ∈ G.neighborFinset o, (u o - u y)) :
    ∀ x : V, greenFun G.srwMatrix x o ≤ u x := by
  classical
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v
  have hP : IsStochasticMatrix G.srwMatrix := G.isStochasticMatrix_srwMatrix hdeg
  have hu_step : ∀ x : V,
      (if x = o then (1 : ℝ) else 0) + ∑' y : V, G.srwMatrix x y * u y ≤ u x := by
    intro x
    have hdx_pos : (0 : ℝ) < G.degree x := Nat.cast_pos.mpr (hdeg x)
    rw [G.tsum_srwMatrix_mul u x]
    have hsum_sub : ∑ y ∈ G.neighborFinset x, (u x - u y) =
        (G.degree x : ℝ) * u x - ∑ y ∈ G.neighborFinset x, u y := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hbound : (if x = o then (G.degree x : ℝ) else 0) ≤
        (G.degree x : ℝ) * u x - ∑ y ∈ G.neighborFinset x, u y := by
      rw [← hsum_sub]
      split_ifs with hxo
      · subst hxo; exact hu_source
      · exact hu_super x
    have hdiv := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hdx_pos.le)
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hdx_pos.ne', one_mul] at hdiv
    have hite : (G.degree x : ℝ)⁻¹ * (if x = o then (G.degree x : ℝ) else 0) =
        if x = o then 1 else 0 := by
      split_ifs
      · exact inv_mul_cancel₀ hdx_pos.ne'
      · exact mul_zero _
    rw [hite] at hdiv
    linarith
  intro x
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, matrixPow G.srwMatrix n x o ≤ u x := by
    intro N
    have hle := G.sum_range_matrixPow_le_of_superharmonic_step hdeg hu_step N x
    have htail : 0 ≤ ∑' y : V, matrixPow G.srwMatrix N x y * u y :=
      tsum_nonneg fun y ↦ mul_nonneg (matrixPow_nonneg _ N x y) (hu_nonneg y)
    linarith
  have hsum : Summable (fun n : ℕ ↦ matrixPow G.srwMatrix n x o) :=
    (isTransientChain_iff_summable hP).mp ht x o
  rw [greenFun_eq_tsum hP (ht.greenFunENNReal_ne_top hP x o)]
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial)

/-- **Vanishing infimum of the Green function**: on a connected nontrivial locally finite transient
graph `G`, the infimum of `x ↦ greenFun G.srwMatrix x o` over all vertices equals `0`. -/
theorem sInf_range_greenFun_srwMatrix_eq_zero [Nontrivial V] (hconn : G.Connected)
    (ht : IsTransientChain G.srwMatrix) (o : V) :
    sInf (Set.range (fun x : V ↦ greenFun G.srwMatrix x o)) = 0 := by
  let c : ℝ := sInf (Set.range (fun x : V ↦ greenFun G.srwMatrix x o))
  have hne : (Set.range (fun x : V ↦ greenFun G.srwMatrix x o)).Nonempty :=
    ⟨greenFun G.srwMatrix o o, o, rfl⟩
  have hbdd : BddBelow (Set.range (fun x : V ↦ greenFun G.srwMatrix x o)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact greenFun_nonneg _ x o⟩
  have hc_nonneg : 0 ≤ c := le_csInf hne (by rintro _ ⟨x, rfl⟩; exact greenFun_nonneg _ x o)
  have hc_le : ∀ x : V, c ≤ greenFun G.srwMatrix x o := fun x ↦ csInf_le hbdd ⟨x, rfl⟩
  let u : V → ℝ := fun x ↦ greenFun G.srwMatrix x o - c
  have hlap : ∀ x : V, ∑ y ∈ G.neighborFinset x, (u x - u y) =
      ∑ y ∈ G.neighborFinset x, (greenFun G.srwMatrix x o - greenFun G.srwMatrix y o) := fun x ↦
    Finset.sum_congr rfl fun y _ ↦ by dsimp [u]; ring
  have hmin := G.greenFun_srwMatrix_le_of_superharmonic hconn ht (u := u)
    (fun x ↦ sub_nonneg.mpr (hc_le x))
    (fun x ↦ by rw [hlap x]; exact G.greenFun_srwMatrix_superharmonic hconn ht x o)
    (by
      classical
      rw [hlap o, G.sum_neighborFinset_sub_greenFun_srwMatrix hconn ht o o, ite_eq_left rfl])
    o
  have hc_nonpos : c ≤ 0 := by dsimp [u] at hmin; linarith
  exact le_antisymm hc_nonpos hc_nonneg

end LaplacianAndMinimality

/-! ### 4. Standard Integer Lattice Graph and Bridge to `PaperLib.ProbabilityTheory.latticeWalk` -/

section LatticeGraph

/-- The standard nearest-neighbor graph on the `d`-dimensional integer lattice `Fin d → ℤ`:
`x` and `y` are adjacent iff `y = x + latticeSignedBasis d p` for some signed basis step
`p : Fin d × Bool`. -/
def latticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := ∃ p : Fin d × Bool, y = x + latticeSignedBasis d p
  symm := ⟨by
    rintro x y ⟨p, rfl⟩
    refine ⟨(p.1, !p.2), ?_⟩
    rw [← neg_latticeSignedBasis, add_neg_cancel_right]⟩
  loopless := ⟨by
    rintro x ⟨p, hp⟩
    have h0 : latticeSignedBasis d p = 0 := by
      funext i
      have hi := congrFun hp i
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      omega
    have hval := congrFun h0 p.1
    rw [latticeSignedBasis_apply, ite_eq_left rfl] at hval
    cases hp2 : p.2 <;> simp [hp2] at hval⟩

/-- Definitional adjacency characterization for `SimpleGraph.latticeGraph`. -/
@[simp, grind =]
theorem latticeGraph_adj (d : ℕ) (x y : Fin d → ℤ) :
    (latticeGraph d).Adj x y ↔ ∃ p : Fin d × Bool, y = x + latticeSignedBasis d p :=
  Iff.rfl

/-- Adjacency in `latticeGraph d` is equivalent to `ℓ¹` distance `1`:
`∑ i : Fin d, |x i - y i| = 1`. -/
theorem latticeGraph_adj_iff_sum_abs_sub_eq_one (d : ℕ) (x y : Fin d → ℤ) :
    (latticeGraph d).Adj x y ↔ ∑ i : Fin d, |x i - y i| = 1 := by
  constructor
  · rintro ⟨⟨j, b⟩, rfl⟩
    rw [Finset.sum_eq_single j]
    · simp only [Pi.add_apply, latticeSignedBasis_apply, ↓reduceIte]
      cases b <;> simp
    · intro i _ hij
      simp [latticeSignedBasis_apply, hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro hsum
    have hex : ∃ j : Fin d, |x j - y j| ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin d, |x i - y i| = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    obtain ⟨j, hj⟩ := hex
    have hle_j : |x j - y j| ≤ ∑ i : Fin d, |x i - y i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i - y i)) (Finset.mem_univ j)
    have hj_abs : |x j - y j| = 1 := by
      have hpos : 0 < |x j - y j| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hj)
      omega
    have hother : ∀ i : Fin d, i ≠ j → x i = y i := by
      intro i hij
      have hpair : |x i - y i| + |x j - y j| ≤ ∑ k : Fin d, |x k - y k| := by
        have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ abs_nonneg (x k - y k)
        rwa [Finset.sum_pair hij] at hle
      have hi0 : |x i - y i| = 0 := by
        have hnn := abs_nonneg (x i - y i)
        omega
      exact sub_eq_zero.mp (abs_eq_zero.mp hi0)
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hj_abs with hpos | hneg
    · refine ⟨(j, false), funext fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij
        simp only [Pi.add_apply, latticeSignedBasis_apply, ↓reduceIte, Bool.false_eq_true]
        omega
      · simp only [Pi.add_apply, latticeSignedBasis_apply, hij, ↓reduceIte, add_zero]
        exact (hother i hij).symm
    · refine ⟨(j, true), funext fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij
        simp only [Pi.add_apply, latticeSignedBasis_apply, ↓reduceIte]
        omega
      · simp only [Pi.add_apply, latticeSignedBasis_apply, hij, ↓reduceIte, add_zero]
        exact (hother i hij).symm

/-- Explicit finite neighbor set equivalence for `latticeGraph d` at `x`, showing local
finiteness. -/
noncomputable instance instLocallyFiniteLatticeGraph (d : ℕ) : (latticeGraph d).LocallyFinite :=
  fun x ↦
  Fintype.ofEquiv (Fin d × Bool)
    { toFun := fun p ↦ ⟨x + latticeSignedBasis d p, ⟨p, rfl⟩⟩
      invFun := fun y ↦ Classical.choose y.property
      left_inv := fun p ↦ by
        have hspec := Classical.choose_spec (show ∃ q : Fin d × Bool,
          x + latticeSignedBasis d p = x + latticeSignedBasis d q from ⟨p, rfl⟩)
        exact (latticeSignedBasis_injective d (add_left_cancel hspec)).symm
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.property).symm }

/-- Explicit `neighborFinset` of `latticeGraph d` at `x`: the image of `Finset.univ` under
`p ↦ x + latticeSignedBasis d p`. -/
theorem neighborFinset_latticeGraph (d : ℕ) (x : Fin d → ℤ) :
    (latticeGraph d).neighborFinset x =
      (Finset.univ : Finset (Fin d × Bool)).image (fun p ↦ x + latticeSignedBasis d p) := by
  ext y
  simp [mem_neighborFinset, latticeGraph_adj, eq_comm]

/-- `latticeGraph d` is `2 * d`-regular at every vertex `x : Fin d → ℤ`. -/
@[simp, grind =]
theorem degree_latticeGraph (d : ℕ) (x : Fin d → ℤ) :
    (latticeGraph d).degree x = 2 * d := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_latticeGraph, Finset.card_image_of_injective]
  · simp [Fintype.card_prod, mul_comm]
  · intro p q hpq
    exact latticeSignedBasis_injective d (add_left_cancel hpq)

private theorem latticeGraph_reachable_add_nat_smul (d : ℕ) (i : Fin d) (b : Bool) :
    ∀ (k : ℕ) (x : Fin d → ℤ),
      (latticeGraph d).Reachable x (x + (k : ℤ) • latticeSignedBasis d (i, b))
  | 0, x => by simp
  | k + 1, x => by
    have h1 : (latticeGraph d).Reachable x (x + latticeSignedBasis d (i, b)) :=
      Adj.reachable ⟨(i, b), rfl⟩
    refine h1.trans ?_
    have heq : (x + latticeSignedBasis d (i, b)) + (k : ℤ) • latticeSignedBasis d (i, b) =
        x + ((k + 1 : ℕ) : ℤ) • latticeSignedBasis d (i, b) := by
      push_cast; rw [add_smul, one_smul]; abel
    rw [← heq]
    exact latticeGraph_reachable_add_nat_smul d i b k (x + latticeSignedBasis d (i, b))

private theorem latticeGraph_reachable_add_zsmul_single (d : ℕ) (i : Fin d) (c : ℤ)
    (x : Fin d → ℤ) :
    (latticeGraph d).Reachable x (x + c • Pi.single i 1) := by
  rcases Int.eq_nat_or_neg c with ⟨k, rfl | rfl⟩
  · simpa using latticeGraph_reachable_add_nat_smul d i true k x
  · convert latticeGraph_reachable_add_nat_smul d i false k x using 1; ext j; simp

/-- The integer lattice graph `latticeGraph d` is connected for every dimension `d : ℕ` (in
particular for `[NeZero d]`). -/
theorem connected_latticeGraph (d : ℕ) : (latticeGraph d).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  suffices h : ∀ s : Finset (Fin d),
      (latticeGraph d).Reachable x (x + ∑ i ∈ s, (y i - x i) • Pi.single i 1) by
    convert h Finset.univ using 1
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← add_comm (∑ j ∈ s, _), ← add_assoc]
    exact ih.trans (latticeGraph_reachable_add_zsmul_single d i (y i - x i) _)

/-- Exact Markov kernel identification: for `d ≥ 1` (`[NeZero d]`), the transition kernel of
the simple random walk on `latticeGraph d` coincides with
`PaperLib.ProbabilityTheory.latticeWalk d`. -/
theorem transitionKernelOfMatrix_srwMatrix_latticeGraph (d : ℕ) [NeZero d] :
    transitionKernelOfMatrix (latticeGraph d).srwMatrix = latticeWalk d := by
  ext x : 1
  apply Measure.ext_iff_singleton.mpr
  intro y
  rw [transitionKernelOfMatrix_apply_singleton]
  by_cases hadj : (latticeGraph d).Adj x y
  · obtain ⟨p, rfl⟩ := hadj
    rw [(latticeGraph d).srwMatrix_of_adj ⟨p, rfl⟩, degree_latticeGraph,
      latticeWalk_apply_add_signedBasis]
    have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
      positivity
    rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.ofReal_inv_of_pos hd_pos,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  · rw [(latticeGraph d).srwMatrix_of_not_adj hadj, ENNReal.ofReal_zero]
    rw [latticeWalk_apply_singleton, latticeStepMeasure_def,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hempty : latticeSignedBasis d ⁻¹' {y - x} = ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hp
      exact hadj ⟨p, by rw [hp]; abel⟩
    rw [hempty, measure_empty]

/-- **Pólya transience characterization for `SimpleGraph.latticeGraph`**: for `d ≥ 1`
(`[NeZero d]`), the simple random walk on `latticeGraph d` is transient if and only if `3 ≤ d`. -/
@[grind =]
theorem isTransientChain_srwMatrix_latticeGraph_iff (d : ℕ) [NeZero d] :
    IsTransientChain (latticeGraph d).srwMatrix ↔ 3 ≤ d := by
  have hker := transitionKernelOfMatrix_srwMatrix_latticeGraph d
  simp_rw [isTransientChain_iff, greenFunENNReal_def, hker,
    latticeWalk_tsum_pow_apply_self_lt_top_iff]
  exact ⟨fun h ↦ h 0, fun hd _ ↦ hd⟩

/-- Series representation of the Green function of `latticeGraph d` in terms of `latticeWalk d`:
for `3 ≤ d`, `greenFun (latticeGraph d).srwMatrix x 0 = ∑' n, ((latticeWalk d ^ n) 0).real {x}`. -/
theorem greenFun_srwMatrix_latticeGraph_eq_tsum {d : ℕ} (hd : 3 ≤ d) (x : Fin d → ℤ) :
    greenFun (latticeGraph d).srwMatrix x 0 =
      ∑' n : ℕ, ((latticeWalk d ^ n) 0).real {x} := by
  have : NeZero d := ⟨by omega⟩
  have hker := transitionKernelOfMatrix_srwMatrix_latticeGraph d
  have hP : IsStochasticMatrix (latticeGraph d).srwMatrix :=
    (latticeGraph d).isStochasticMatrix_srwMatrix fun v ↦ by rw [degree_latticeGraph]; omega
  have ht : IsTransientChain (latticeGraph d).srwMatrix :=
    (isTransientChain_srwMatrix_latticeGraph_iff d).mpr hd
  rw [greenFun_eq_tsum hP (ht.greenFunENNReal_ne_top hP x 0)]
  refine tsum_congr fun n ↦ ?_
  rw [matrixPow_def, hker, measureReal_def, latticeWalk_pow_symm d n 0 x]

/-- Positive `[Nontrivial]` transience witness: the 3-dimensional integer lattice `latticeGraph 3`
has a transient simple random walk. -/
theorem isTransientChain_srwMatrix_latticeGraph_three :
    IsTransientChain (latticeGraph 3).srwMatrix :=
  (isTransientChain_srwMatrix_latticeGraph_iff 3).mpr le_rfl

/-- Negative `[Nontrivial]` transience witness: the 2-dimensional integer lattice `latticeGraph 2`
does not have a transient simple random walk. -/
theorem not_isTransientChain_srwMatrix_latticeGraph_two :
    ¬ IsTransientChain (latticeGraph 2).srwMatrix := by
  rw [isTransientChain_srwMatrix_latticeGraph_iff]
  omega

end LatticeGraph

end SimpleGraph
