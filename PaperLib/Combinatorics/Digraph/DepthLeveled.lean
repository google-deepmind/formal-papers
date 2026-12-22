module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Depth-Leveled Digraphs, Triangular Rate Generators, Relaxation Spectra, and Flux Conservation

This module develops the combinatorial, spectral, and differential theory of depth-leveled
directed graphs (`Digraph V`), weighted transition-rate generators, and continuous-time master
equations on arbitrary and finite vertex types:

1. **Depth functions and uniform leveling**:
   `Digraph.IsDepthFunction` (`D.Adj u v → Φ v < Φ u`) and `Digraph.IsUniformlyLeveled`
   (`D.Adj u v → Φ u = Φ v + 1`), with definitional unfoldings and `@[simp, grind =]`
   characterizations, downward monotonicity under `D₁ ≤ D₂`, induced-subdigraph inheritance,
   acyclicity of depth-admitting digraphs (`Digraph.IsDepthFunction.isAcyclic`), exact walk-length
   conservation `Φ u = Φ v + p.length` along `TauCeti.ArrowWalk D.AdjHom u v`
   (`Digraph.IsUniformlyLeveled.length_arrowWalk`), and non-increasing finite vertex orderings
   `Digraph.IsDepthFunction.exists_decreasing_equiv_fin` together with
   `Digraph.decreasing_symm_lt`.
2. **Weighted digraph exit rates, generator matrices, spectra, and stationary kernel dimension**:
   vertex exit rates `Digraph.exitRate w u = ∑ v, w u v`, column-generator matrices
   `Digraph.generatorMatrix w` with diagonal `-exitRate w u` and off-diagonal entries `w u v`,
   vanishing column sums under zero diagonal rates (`Digraph.sum_generatorMatrix_col`), lower
   triangularization under depth-decreasing reindexing
   (`Digraph.isLowerTriangular_generatorMatrix_of_depth`), exact characteristic polynomial
   factorization `∏ u, (X + C (exitRate w u))` (`Digraph.charpoly_generatorMatrix_of_depth`),
   real spectrum `{-exitRate w u | u : V}` (`Digraph.spectrum_generatorMatrix_of_depth`),
   endomorphism eigenvalue characterization (`Digraph.hasEigenvalue_toLin'_generatorMatrix_iff`),
   and stationary kernel dimension `Module.finrank ℝ (LinearMap.ker (generatorMatrix w).toLin')`
   counting zero-exit-rate vertices (`Digraph.finrank_ker_toLin'_generatorMatrix`) via linear
   independence of nonzero columns in lower-triangular matrices with vanishing zero-diagonal
   columns.
3. **Node-wise flux conservation and weighted/depth descent along master equations**:
   total mass conservation `Digraph.hasDerivAt_sum_eq_zero_of_masterEq` and
   `Digraph.sum_eq_const_of_masterEq`, general potential flux identity
   `Digraph.hasDerivAt_weightedSum_of_masterEq`, and exact linear depth-descent rate
   `Digraph.hasDerivAt_depthSum_of_uniformlyLeveled`.
4. **Concrete witnesses on `Fin 3`**:
   uniformly leveled 3-state cascade `0 → 1 → 2` with equal exit rates on `0` and `1` (including
   triangularization, spectrum, kernel dimension `1`, and explicit exponential master-equation
   trajectory), non-uniformly-leveled DAG with shortcut `0 → 2`, and two-sink kernel dimension `2`
   witness.

## Main declarations

- `Digraph.IsDepthFunction`, `Digraph.isDepthFunction_def`, `Digraph.isDepthFunction_iff`,
  `Digraph.IsDepthFunction.anti`, `Digraph.IsDepthFunction.induce`,
  `Digraph.IsDepthFunction.isAcyclic`
- `Digraph.IsUniformlyLeveled`, `Digraph.isUniformlyLeveled_def`,
  `Digraph.isUniformlyLeveled_iff`, `Digraph.IsUniformlyLeveled.isDepthFunction`,
  `Digraph.IsUniformlyLeveled.anti`, `Digraph.IsUniformlyLeveled.induce`,
  `Digraph.IsUniformlyLeveled.length_arrowWalk`
- `Digraph.IsDepthFunction.exists_decreasing_equiv_fin`, `Digraph.decreasing_symm_lt`
- `Digraph.exitRate`, `Digraph.exitRate_def`, `Digraph.exitRate_apply`,
  `Digraph.generatorMatrix`, `Digraph.generatorMatrix_def`,
  `Digraph.generatorMatrix_apply_self`, `Digraph.generatorMatrix_apply_ne`,
  `Digraph.sum_generatorMatrix_col`
- `Digraph.isLowerTriangular_generatorMatrix_of_depth`,
  `Digraph.charpoly_generatorMatrix_of_depth`, `Digraph.spectrum_generatorMatrix_of_depth`,
  `Digraph.hasEigenvalue_toLin'_generatorMatrix_iff`, `Digraph.finrank_ker_toLin'_generatorMatrix`
- `Digraph.hasDerivAt_sum_eq_zero_of_masterEq`, `Digraph.sum_eq_const_of_masterEq`,
  `Digraph.hasDerivAt_weightedSum_of_masterEq`, `Digraph.hasDerivAt_depthSum_of_uniformlyLeveled`
- `Digraph.cascadePath3`, `Digraph.cascadeDepth3`, `Digraph.shortcutDag3`,
  `Digraph.cascadeRates3`, `Digraph.twoSinkRates3`, `Digraph.cascadeTrajectory3`

## References

* Gombojav O Ariunbold, Vaidyanathan Sivaraman, *Time-Resolved Edge Flux on the SU(3) Triangle:
  A Cooperative-Decay Graph Framework with Exact Bateman Solutions*, arXiv:2608.22664 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix

namespace Digraph

/-! ### Depth Functions and Uniform Leveling -/

section DepthAndLeveling

variable {V : Type*}

/-- A function `Φ : V → ℕ` is a depth function on a digraph `D` if every directed arc `D.Adj u v`
strictly decreases `Φ`, i.e., `Φ v < Φ u`. -/
def IsDepthFunction (D : Digraph V) (Φ : V → ℕ) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u

/-- Definitional unfolding of `Digraph.IsDepthFunction`. -/
lemma isDepthFunction_def (D : Digraph V) (Φ : V → ℕ) :
    D.IsDepthFunction Φ = ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u := rfl

/-- Characterization of `Digraph.IsDepthFunction` via strict depth decrease along arcs. -/
@[simp, grind =] theorem isDepthFunction_iff {D : Digraph V} {Φ : V → ℕ} :
    D.IsDepthFunction Φ ↔ ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u := .rfl

/-- Along any arc `D.Adj u v`, a depth function `Φ` satisfies `Φ v < Φ u`. -/
theorem IsDepthFunction.lt_of_adj {D : Digraph V} {Φ : V → ℕ} (hΦ : D.IsDepthFunction Φ)
    {u v : V} (huv : D.Adj u v) : Φ v < Φ u := hΦ huv

/-- Depth functions are downward closed under spanning subdigraph inclusion `D₁ ≤ D₂`. -/
theorem IsDepthFunction.anti {D₁ D₂ : Digraph V} {Φ : V → ℕ} (hle : D₁ ≤ D₂)
    (hΦ : D₂.IsDepthFunction Φ) : D₁.IsDepthFunction Φ :=
  fun _ _ huv ↦ hΦ (hle huv)

/-- Restricting a depth function on `D` to any induced subdigraph `D.induce S` yields a depth
function on `D.induce S`. -/
theorem IsDepthFunction.induce {D : Digraph V} {Φ : V → ℕ} (hΦ : D.IsDepthFunction Φ) (S : Set V) :
    (D.induce S).IsDepthFunction (fun v : S ↦ Φ v.val) :=
  fun _ _ huv ↦ hΦ (induce_adj.mp huv)

/-- Positive-length reachability in a digraph with depth function `Φ` strictly decreases `Φ`. -/
theorem IsDepthFunction.lt_of_transGen {D : Digraph V} {Φ : V → ℕ} (hΦ : D.IsDepthFunction Φ)
    {u v : V} (huv : TransGen D.Adj u v) : Φ v < Φ u := by
  induction huv with
  | single hadj => exact hΦ hadj
  | tail _ hadj ih => exact (hΦ hadj).trans ih

/-- Reflexive-transitive reachability in a digraph with depth function `Φ` weakly decreases `Φ`. -/
theorem IsDepthFunction.le_of_reflTransGen {D : Digraph V} {Φ : V → ℕ} (hΦ : D.IsDepthFunction Φ)
    {u v : V} (huv : ReflTransGen D.Adj u v) : Φ v ≤ Φ u := by
  rcases reflTransGen_iff_eq_or_transGen.mp huv with rfl | htr
  · exact le_rfl
  · exact (hΦ.lt_of_transGen htr).le

/-- Every digraph admitting a depth function `Φ : V → ℕ` is acyclic (`D.IsAcyclic`). -/
theorem IsDepthFunction.isAcyclic {D : Digraph V} {Φ : V → ℕ} (hΦ : D.IsDepthFunction Φ) :
    D.IsAcyclic :=
  isAcyclic_iff.mpr fun v hv ↦ Nat.lt_irrefl (Φ v) (hΦ.lt_of_transGen hv)

/-- A function `Φ : V → ℕ` uniformly levels a digraph `D` if every directed arc `D.Adj u v`
decreases `Φ` by exactly `1`, i.e., `Φ u = Φ v + 1`. -/
def IsUniformlyLeveled (D : Digraph V) (Φ : V → ℕ) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → Φ u = Φ v + 1

/-- Definitional unfolding of `Digraph.IsUniformlyLeveled`. -/
lemma isUniformlyLeveled_def (D : Digraph V) (Φ : V → ℕ) :
    D.IsUniformlyLeveled Φ = ∀ ⦃u v : V⦄, D.Adj u v → Φ u = Φ v + 1 := rfl

/-- Characterization of `Digraph.IsUniformlyLeveled` via unit depth drops along arcs. -/
@[simp, grind =] theorem isUniformlyLeveled_iff {D : Digraph V} {Φ : V → ℕ} :
    D.IsUniformlyLeveled Φ ↔ ∀ ⦃u v : V⦄, D.Adj u v → Φ u = Φ v + 1 := .rfl

/-- Along any arc `D.Adj u v` in a uniformly leveled digraph, `Φ u = Φ v + 1`. -/
theorem IsUniformlyLeveled.eq_add_one_of_adj {D : Digraph V} {Φ : V → ℕ}
    (hΦ : D.IsUniformlyLeveled Φ) {u v : V} (huv : D.Adj u v) : Φ u = Φ v + 1 := hΦ huv

/-- Every uniform leveling `Φ` is in particular a depth function (`D.IsDepthFunction Φ`). -/
theorem IsUniformlyLeveled.isDepthFunction {D : Digraph V} {Φ : V → ℕ}
    (hΦ : D.IsUniformlyLeveled Φ) : D.IsDepthFunction Φ :=
  fun _ _ huv ↦ by have := hΦ huv; omega

/-- Every uniformly leveled digraph is acyclic. -/
theorem IsUniformlyLeveled.isAcyclic {D : Digraph V} {Φ : V → ℕ}
    (hΦ : D.IsUniformlyLeveled Φ) : D.IsAcyclic :=
  hΦ.isDepthFunction.isAcyclic

/-- Uniform leveling is downward closed under spanning subdigraph inclusion `D₁ ≤ D₂`. -/
theorem IsUniformlyLeveled.anti {D₁ D₂ : Digraph V} {Φ : V → ℕ} (hle : D₁ ≤ D₂)
    (hΦ : D₂.IsUniformlyLeveled Φ) : D₁.IsUniformlyLeveled Φ :=
  fun _ _ huv ↦ hΦ (hle huv)

/-- Restricting a uniform leveling on `D` to any induced subdigraph `D.induce S` yields a uniform
leveling on `D.induce S`. -/
theorem IsUniformlyLeveled.induce {D : Digraph V} {Φ : V → ℕ} (hΦ : D.IsUniformlyLeveled Φ)
    (S : Set V) : (D.induce S).IsUniformlyLeveled (fun v : S ↦ Φ v.val) :=
  fun _ _ huv ↦ hΦ (induce_adj.mp huv)

/-- In a uniformly leveled digraph, the depth drop along any directed walk
`p : TauCeti.ArrowWalk D.AdjHom u v` equals its length: `Φ u = Φ v + p.length`. -/
theorem IsUniformlyLeveled.length_arrowWalk {D : Digraph V} {Φ : V → ℕ}
    (hΦ : D.IsUniformlyLeveled Φ) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    Φ u = Φ v + p.length := by
  induction p with
  | nil => simp
  | @cons _ _ q e ih =>
    rw [ih, hΦ e.down]
    exact Nat.add_right_comm _ 1 _

/-- In a uniformly leveled digraph, all directed walks between the same two vertices have equal
length. -/
theorem IsUniformlyLeveled.arrowWalk_length_eq {D : Digraph V} {Φ : V → ℕ}
    (hΦ : D.IsUniformlyLeveled Φ) {u v : V} (p q : TauCeti.ArrowWalk D.AdjHom u v) :
    p.length = q.length := by
  have hp := hΦ.length_arrowWalk p
  have hq := hΦ.length_arrowWalk q
  omega

/-- Any finite vertex type equipped with a depth function `Φ : V → ℕ` admits an enumeration
`σ : Fin (Fintype.card V) ≃ V` with non-increasing depth (`i ≤ j → Φ (σ j) ≤ Φ (σ i)`). -/
theorem IsDepthFunction.exists_decreasing_equiv_fin [Fintype V] {D : Digraph V} {Φ : V → ℕ}
    (_ : D.IsDepthFunction Φ) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      ∀ ⦃i j : Fin (Fintype.card V)⦄, i ≤ j → Φ (σ j) ≤ Φ (σ i) := by
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → OrderDual ℕ ×ₗ Fin (Fintype.card V) :=
    fun v ↦ toLex (OrderDual.toDual (Φ v), e₀ v)
  have hf : Injective f := fun u v huv ↦ e₀.injective (congrArg (fun x ↦ (ofLex x).2) huv)
  let l : LinearOrder V := LinearOrder.lift' f hf
  let iso : Fin (Fintype.card V) ≃o V := @Fintype.orderIsoFinOfCardEq V l _ (Fintype.card V) rfl
  refine ⟨iso.toEquiv, fun i j hij ↦ ?_⟩
  have hle : f (iso i) ≤ f (iso j) := iso.map_rel_iff.mpr hij
  rcases Prod.Lex.toLex_le_toLex.mp hle with hlt | ⟨heq, _⟩
  · exact OrderDual.toDual_le_toDual.mp hlt.le
  · exact OrderDual.toDual_le_toDual.mp heq.le

/-- Any non-increasing enumeration `σ : Fin (Fintype.card V) ≃ V` with respect to `Φ : V → ℕ`
maps strict depth drops `Φ v < Φ u` to strictly increasing indices `σ.symm u < σ.symm v`. -/
theorem decreasing_symm_lt [Fintype V] {Φ : V → ℕ} {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ ⦃i j : Fin (Fintype.card V)⦄, i ≤ j → Φ (σ j) ≤ Φ (σ i))
    {u v : V} (huv : Φ v < Φ u) : σ.symm u < σ.symm v := by
  by_contra! hle
  have hΦ := hσ hle
  simp only [Equiv.apply_symm_apply] at hΦ
  omega

end DepthAndLeveling

/-! ### Exit Rates, Generator Matrices, Spectra, and Stationary Kernel Dimension -/

section GeneratorAndSpectrum

variable {V : Type*} [Fintype V]

/-- Total outgoing transition rate `∑ v, w u v` from vertex `u` under edge weight `w`. -/
def exitRate (w : V → V → ℝ) (u : V) : ℝ := ∑ v, w u v

/-- Definitional unfolding of `Digraph.exitRate`. -/
lemma exitRate_def (w : V → V → ℝ) (u : V) : exitRate w u = ∑ v, w u v := rfl

/-- Evaluation of `Digraph.exitRate w u` as a finite sum over targets. -/
@[simp, grind =] theorem exitRate_apply (w : V → V → ℝ) (u : V) :
    exitRate w u = ∑ v, w u v := rfl

section MatrixAndKernel

variable [DecidableEq V]

/-- Column-generator matrix `Q` of a weighted transition system `w : V → V → ℝ`, with entries
`Q v u = -exitRate w u` on the diagonal `v = u` and `Q v u = w u v` for `v ≠ u`. -/
def generatorMatrix (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun v u ↦ if v = u then -exitRate w u else w u v

/-- Definitional unfolding of `Digraph.generatorMatrix`. -/
lemma generatorMatrix_def (w : V → V → ℝ) :
    generatorMatrix w = Matrix.of fun v u ↦ if v = u then -exitRate w u else w u v := rfl

/-- Diagonal entries of `Digraph.generatorMatrix w` equal `-exitRate w u`. -/
@[simp] theorem generatorMatrix_apply_self (w : V → V → ℝ) (u : V) :
    generatorMatrix w u u = -exitRate w u :=
  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- Off-diagonal entries `(v, u)` (`v ≠ u`) of `Digraph.generatorMatrix w` equal `w u v`. -/
@[simp] theorem generatorMatrix_apply_ne (w : V → V → ℝ) {v u : V} (hvu : v ≠ u) :
    generatorMatrix w v u = w u v :=
  ite_eq_right_iff.mpr fun h ↦ (hvu h).elim

/-- Under zero diagonal self-transition rate `w u u = 0`, column `u` of `generatorMatrix w` sums
to `0`. -/
theorem sum_generatorMatrix_col (w : V → V → ℝ) {u : V} (hu : w u u = 0) :
    ∑ v, generatorMatrix w v u = 0 := by
  have hsplit : ∑ v, w u v = w u u + ∑ v ∈ Finset.univ.erase u, w u v :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ w u v) (Finset.mem_univ u)).symm
  have hcol : ∑ v, generatorMatrix w v u =
      generatorMatrix w u u + ∑ v ∈ Finset.univ.erase u, generatorMatrix w v u :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ generatorMatrix w v u) (Finset.mem_univ u)).symm
  have hoff : ∑ v ∈ Finset.univ.erase u, generatorMatrix w v u =
      ∑ v ∈ Finset.univ.erase u, w u v :=
    Finset.sum_congr rfl fun v hv ↦ generatorMatrix_apply_ne w (Finset.ne_of_mem_erase hv)
  rw [hcol, generatorMatrix_apply_self, exitRate_apply, hoff, hsplit, hu]
  ring

/-- If positive-weight transitions strictly decrease `Φ` and `σ : Fin (Fintype.card V) ≃ V` orders
vertices in decreasing depth (`Φ v < Φ u → σ.symm u < σ.symm v`), then reindexing
`generatorMatrix w` by `σ.symm` produces a lower-triangular matrix. -/
theorem isLowerTriangular_generatorMatrix_of_depth {w : V → V → ℝ} {Φ : V → ℕ}
    (hw : ∀ u v, w u v ≠ 0 → Φ v < Φ u) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ ⦃u v : V⦄, Φ v < Φ u → σ.symm u < σ.symm v) :
    ((generatorMatrix w).reindex σ.symm σ.symm).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := hij
  have hne : σ i ≠ σ j := fun h ↦ hij'.ne (σ.injective h)
  rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, generatorMatrix_apply_ne _ hne]
  by_contra hw0
  have hlt : σ.symm (σ j) < σ.symm (σ i) := hσ (hw (σ j) (σ i) hw0)
  simp only [Equiv.symm_apply_apply] at hlt
  exact hij'.not_gt hlt

/-- If every nonzero transition rate strictly decreases a depth function `Φ : V → ℕ`, the
characteristic polynomial of `generatorMatrix w` factors completely as
`∏ u : V, (Polynomial.X + Polynomial.C (exitRate w u))`. -/
theorem charpoly_generatorMatrix_of_depth {w : V → V → ℝ} {Φ : V → ℕ}
    (hw : ∀ u v, w u v ≠ 0 → Φ v < Φ u) :
    (generatorMatrix w).charpoly = ∏ u : V, (Polynomial.X + Polynomial.C (exitRate w u)) := by
  let D : Digraph V := ⟨fun u v ↦ w u v ≠ 0⟩
  have hΦ : D.IsDepthFunction Φ := fun _ _ huv ↦ hw _ _ huv
  obtain ⟨σ, hσ⟩ := hΦ.exists_decreasing_equiv_fin
  let M : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ :=
    (generatorMatrix w).reindex σ.symm σ.symm
  have hM : M.IsLowerTriangular :=
    isLowerTriangular_generatorMatrix_of_depth hw (fun _ _ huv ↦ decreasing_symm_lt hσ huv)
  rw [← Matrix.charpoly_reindex σ.symm (generatorMatrix w)]
  change M.charpoly = _
  rw [Matrix.charpoly, Matrix.det_of_isLowerTriangular M.charmatrix hM.charmatrix,
    ← Equiv.prod_comp σ (fun u : V ↦ Polynomial.X + Polynomial.C (exitRate w u))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdiag : M i i = -exitRate w (σ i) := by
    simp [M, Matrix.reindex_apply]
  rw [Matrix.charmatrix_apply_eq, hdiag, Polynomial.C_neg, sub_neg_eq_add]

/-- When nonzero transition rates strictly decrease a depth function `Φ`, the real spectrum of
`generatorMatrix w` equals `{-exitRate w u | u : V}`. -/
theorem spectrum_generatorMatrix_of_depth {w : V → V → ℝ} {Φ : V → ℕ}
    (hw : ∀ u v, w u v ≠ 0 → Φ v < Φ u) :
    spectrum ℝ (generatorMatrix w) = { -exitRate w u | u : V } := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_generatorMatrix_of_depth hw, Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, add_eq_zero_iff_eq_neg]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩⟩

/-- When nonzero transition rates strictly decrease a depth function `Φ`, `μ : ℝ` is an eigenvalue
of `Matrix.toLin' (generatorMatrix w)` if and only if `μ = -exitRate w u` for some `u : V`. -/
theorem hasEigenvalue_toLin'_generatorMatrix_iff {w : V → V → ℝ} {Φ : V → ℕ}
    (hw : ∀ u v, w u v ≠ 0 → Φ v < Φ u) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (generatorMatrix w)) μ ↔
      ∃ u : V, μ = -exitRate w u := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.toLin'_apply', Matrix.spectrum_mulVecLin,
    spectrum_generatorMatrix_of_depth hw]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩⟩

/-- Helper: for any lower-triangular `n × n` real matrix `L` whose zero-diagonal columns vanish
identically, `dim ker L.toLin'` equals the number of zero diagonal entries. -/
private theorem finrank_ker_toLin'_of_isLowerTriangular_of_col_zero {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsLowerTriangular)
    (hcol : ∀ j : Fin n, L j j = 0 → ∀ i : Fin n, L i j = 0) :
    Module.finrank ℝ (LinearMap.ker L.toLin') =
      (Finset.univ.filter fun j : Fin n ↦ L j j = 0).card := by
  let ι := { j : Fin n // L j j ≠ 0 }
  let cols : ι → (Fin n → ℝ) := fun j i ↦ L i j.val
  have hlin : LinearIndependent ℝ cols := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra! hne
    obtain ⟨j₁, hj₁⟩ := hne
    have hS : (Finset.univ.filter fun j : ι ↦ g j ≠ 0).Nonempty :=
      ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩⟩
    obtain ⟨j₀, hj₀, hj₀_min⟩ := Finset.exists_min_image _ (fun j : ι ↦ j.val) hS
    have hg0 : g j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
    have hsum : ∑ j : ι, g j * L j₀.val j.val = 0 := by
      simpa [cols, smul_eq_mul] using congrFun hg j₀.val
    have hsingle : ∑ j : ι, g j * L j₀.val j.val = g j₀ * L j₀.val j₀.val := by
      refine Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ ?_) (fun h ↦ (h (Finset.mem_univ j₀)).elim)
      by_cases hgj : g j = 0
      · rw [hgj, zero_mul]
      · have hjS : j ∈ Finset.univ.filter fun k : ι ↦ g k ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj⟩
        have hlt : j₀.val < j.val :=
          lt_of_le_of_ne (hj₀_min j hjS) (Subtype.coe_injective.ne hjj₀.symm)
        rw [hL hlt, mul_zero]
    rw [hsingle] at hsum
    exact (mul_eq_zero.mp hsum).elim hg0 j₀.property
  have hrange : LinearMap.range L.toLin' = Submodule.span ℝ (Set.range cols) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hexp : L.toLin' x = ∑ j : Fin n, x j • (fun i ↦ L i j) := by
        ext i
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hexp]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : L j j = 0
      · have hzero : (fun i ↦ L i j) = 0 := funext fun i ↦ hcol j hj i
        rw [hzero, smul_zero]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro y ⟨j, rfl⟩
      refine ⟨Pi.single j.val 1, ?_⟩
      ext i
      simp [cols, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hfr_range : Module.finrank ℝ (LinearMap.range L.toLin') =
      (Finset.univ.filter fun j : Fin n ↦ L j j ≠ 0).card := by
    rw [hrange, finrank_span_eq_card hlin, Fintype.card_subtype]
  have hrn := LinearMap.finrank_range_add_finrank_ker L.toLin'
  rw [Module.finrank_fin_fun, hfr_range] at hrn
  have hpart := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
    (fun j : Fin n ↦ L j j ≠ 0)
  simp only [ne_eq] at hrn hpart
  simp only [not_not, Finset.card_fin] at hpart
  omega

/-- For any nonnegative weight matrix `w` whose positive transitions strictly decrease a depth
function `Φ`, the stationary kernel dimension
`Module.finrank ℝ (LinearMap.ker (generatorMatrix w).toLin')` equals the number of zero-exit-rate
vertices `u : V`. -/
theorem finrank_ker_toLin'_generatorMatrix {w : V → V → ℝ} {Φ : V → ℕ}
    (hnonneg : ∀ u v, 0 ≤ w u v) (hdepth : ∀ u v, 0 < w u v → Φ v < Φ u) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (generatorMatrix w))) =
      (Finset.univ.filter fun u : V ↦ exitRate w u = 0).card := by
  have hw_ne : ∀ u v, w u v ≠ 0 → Φ v < Φ u :=
    fun u v huv ↦ hdepth u v (lt_of_le_of_ne (hnonneg u v) huv.symm)
  let D : Digraph V := ⟨fun u v ↦ w u v ≠ 0⟩
  have hΦ : D.IsDepthFunction Φ := fun _ _ huv ↦ hw_ne _ _ huv
  obtain ⟨σ, hσ⟩ := hΦ.exists_decreasing_equiv_fin
  let L : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ :=
    (generatorMatrix w).reindex σ.symm σ.symm
  have hL : L.IsLowerTriangular :=
    isLowerTriangular_generatorMatrix_of_depth hw_ne (fun _ _ huv ↦ decreasing_symm_lt hσ huv)
  have hcol : ∀ j : Fin (Fintype.card V), L j j = 0 → ∀ i : Fin (Fintype.card V), L i j = 0 := by
    intro j hj i
    have hexit0 : exitRate w (σ j) = 0 := by
      have hj' : -exitRate w (σ j) = 0 := by simpa [L, Matrix.reindex_apply] using hj
      linarith
    have hw0 : ∀ v, w (σ j) v = 0 := by
      have hsum0 : ∑ v, w (σ j) v = 0 := by simpa [exitRate_apply] using hexit0
      exact fun v ↦ Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hnonneg (σ j) x) |>.mp
        hsum0 v (Finset.mem_univ v)
    by_cases hij : i = j
    · subst hij
      simpa [L, Matrix.reindex_apply] using hexit0
    · have hne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
      simp [L, Matrix.reindex_apply, hne, hw0 (σ i)]
  have heq_ker : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (generatorMatrix w))) =
      Module.finrank ℝ (LinearMap.ker L.toLin') := by
    refine LinearEquiv.finrank_eq ?_
    refine
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v ∘ σ, LinearMap.mem_ker.mpr ?_⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨y ∘ σ.symm, LinearMap.mem_ker.mpr ?_⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (funext fun u ↦ by simp)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (funext fun i ↦ by simp)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    · ext i
      have hvi : ((generatorMatrix w).toLin' v) (σ i) = 0 :=
        congrFun (LinearMap.mem_ker.mp hv) (σ i)
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      have hsub : ∑ x : Fin (Fintype.card V), L i x * (v ∘ σ) x =
          ∑ x : Fin (Fintype.card V), generatorMatrix w (σ i) (σ x) * v (σ x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [L]
        rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Function.comp_apply]
      rw [hsub, Equiv.sum_comp σ (fun u ↦ generatorMatrix w (σ i) u * v u)]
      exact hvi
    · ext u
      have hyu : (L.toLin' y) (σ.symm u) = 0 :=
        congrFun (LinearMap.mem_ker.mp hy) (σ.symm u)
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      simp_rw [Function.comp_apply]
      rw [← Equiv.sum_comp σ (fun v ↦ generatorMatrix w u v * y (σ.symm v))]
      have hrew : ∑ i : Fin (Fintype.card V), generatorMatrix w u (σ i) * y (σ.symm (σ i)) =
          ∑ i : Fin (Fintype.card V), L (σ.symm u) i * y i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [L]
        rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          σ.apply_symm_apply, σ.symm_apply_apply]
      rw [hrew]
      exact hyu
  rw [heq_ker, finrank_ker_toLin'_of_isLowerTriangular_of_col_zero hL hcol]
  refine Finset.card_bij (fun j _ ↦ σ j)
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ σ.injective h) (fun u hu ↦ ?_)
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hj' : generatorMatrix w (σ j) (σ j) = 0 := by
      simpa [L, Matrix.reindex_apply] using hj.2
    rwa [generatorMatrix_apply_self, neg_eq_zero] at hj'
  · rw [Finset.mem_filter] at hu
    refine ⟨σ.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply u⟩
    dsimp only [L]
    rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, σ.apply_symm_apply,
      generatorMatrix_apply_self, neg_eq_zero]
    exact hu.2

end MatrixAndKernel

end GeneratorAndSpectrum

/-! ### Master-Equation Conservation Laws and Weighted/Depth Descent -/

section MasterEquation

variable {V : Type*} [Fintype V]

/-- Node-wise flux conservation in a continuous-time master equation with zero diagonal rates
(`w u u = 0`) implies vanishing derivative of the total mass `∑ u, P u t`. -/
theorem hasDerivAt_sum_eq_zero_of_masterEq {w : V → V → ℝ} {P : V → ℝ → ℝ} {t : ℝ}
    (hw : ∀ u, w u u = 0)
    (hP : ∀ u, HasDerivAt (P u) (∑ p, w p u * P p t - exitRate w u * P u t) t) :
    HasDerivAt (fun s ↦ ∑ u, P u s) 0 t := by
  classical
  have hsum : HasDerivAt (fun s ↦ ∑ u, P u s)
      (∑ u, (∑ p, w p u * P p t - exitRate w u * P u t)) t := by
    convert HasDerivAt.sum fun u _ ↦ hP u using 1
    ext s
    simp
  have hzero : ∑ u, (∑ p, w p u * P p t - exitRate w u * P u t) = 0 := by
    have hnode : ∀ u : V, ∑ p, w p u * P p t - exitRate w u * P u t =
        ∑ p, generatorMatrix w u p * P p t := by
      intro u
      have h1 : ∑ p, w p u * P p t =
          w u u * P u t + ∑ p ∈ Finset.univ.erase u, w p u * P p t :=
        (Finset.add_sum_erase Finset.univ (fun p ↦ w p u * P p t) (Finset.mem_univ u)).symm
      have h2 : ∑ p, generatorMatrix w u p * P p t =
          generatorMatrix w u u * P u t +
            ∑ p ∈ Finset.univ.erase u, generatorMatrix w u p * P p t :=
        (Finset.add_sum_erase Finset.univ
          (fun p ↦ generatorMatrix w u p * P p t) (Finset.mem_univ u)).symm
      have hoff : ∑ p ∈ Finset.univ.erase u, generatorMatrix w u p * P p t =
          ∑ p ∈ Finset.univ.erase u, w p u * P p t :=
        Finset.sum_congr rfl fun p hp ↦ by
          rw [generatorMatrix_apply_ne w (Finset.ne_of_mem_erase hp).symm]
      rw [h2, generatorMatrix_apply_self, hoff, h1, hw u]
      ring
    simp_rw [hnode]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [← Finset.sum_mul, sum_generatorMatrix_col w (hw p), zero_mul]
  rwa [hzero] at hsum

/-- Global probability/mass conservation: solutions to a master equation with zero diagonal rates
preserve `∑ u, P u t = ∑ u, P u 0` for all `t : ℝ`. -/
theorem sum_eq_const_of_masterEq {w : V → V → ℝ} {P : V → ℝ → ℝ} (hw : ∀ u, w u u = 0)
    (hP : ∀ u s, HasDerivAt (P u) (∑ p, w p u * P p s - exitRate w u * P u s) s) (t : ℝ) :
    ∑ u, P u t = ∑ u, P u 0 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ ∑ u, P u τ) 0 s :=
    fun s ↦ hasDerivAt_sum_eq_zero_of_masterEq hw (fun u ↦ hP u s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Potential flux identity: for any node potential `Ψ : V → ℝ`, the weighted sum
`∑ u, Ψ u * P u t` evolves according to `- ∑ u, ∑ v, (Ψ u - Ψ v) * w u v * P u t`. -/
theorem hasDerivAt_weightedSum_of_masterEq {w : V → V → ℝ} {P : V → ℝ → ℝ} {t : ℝ}
    (hP : ∀ u, HasDerivAt (P u) (∑ p, w p u * P p t - exitRate w u * P u t) t)
    (Ψ : V → ℝ) :
    HasDerivAt (fun s ↦ ∑ u, Ψ u * P u s)
      (- ∑ u, ∑ v, (Ψ u - Ψ v) * w u v * P u t) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ u, Ψ u * P u s)
      (∑ u, Ψ u * (∑ p, w p u * P p t - exitRate w u * P u t)) t := by
    convert HasDerivAt.sum fun u _ ↦ (hP u).const_mul (Ψ u) using 1
    ext s
    simp
  have hid : ∑ u, Ψ u * (∑ p, w p u * P p t - exitRate w u * P u t) =
      - ∑ u, ∑ v, (Ψ u - Ψ v) * w u v * P u t := by
    have hin : ∑ u, Ψ u * (∑ p, w p u * P p t) = ∑ u, ∑ v, Ψ v * w u v * P u t := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    have hout : ∑ u, Ψ u * (exitRate w u * P u t) = ∑ u, ∑ v, Ψ u * w u v * P u t := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [exitRate_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, hin, hout, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  rwa [hid] at hsum

/-- Uniformly leveled depth descent: if every nonzero transition rate `w u v ≠ 0` drops the
depth `Φ : V → ℕ` by `1` (`Φ u = Φ v + 1`), then the expected depth `∑ u, (Φ u : ℝ) * P u t`
decreases at the total jump rate `- ∑ u, ∑ v, w u v * P u t`. -/
theorem hasDerivAt_depthSum_of_uniformlyLeveled {w : V → V → ℝ} {Φ : V → ℕ} {P : V → ℝ → ℝ} {t : ℝ}
    (hw : ∀ u v, w u v ≠ 0 → Φ u = Φ v + 1)
    (hP : ∀ u, HasDerivAt (P u) (∑ p, w p u * P p t - exitRate w u * P u t) t) :
    HasDerivAt (fun s ↦ ∑ u, (Φ u : ℝ) * P u s) (- ∑ u, ∑ v, w u v * P u t) t := by
  have hwtd := hasDerivAt_weightedSum_of_masterEq hP (fun u ↦ (Φ u : ℝ))
  have hsimp : ∑ u, ∑ v, ((Φ u : ℝ) - (Φ v : ℝ)) * w u v * P u t = ∑ u, ∑ v, w u v * P u t := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : w u v = 0
    · simp [huv]
    · have hstep : (Φ u : ℝ) = (Φ v : ℝ) + 1 := by exact_mod_cast hw u v huv
      rw [hstep]
      ring
  rwa [hsimp] at hwtd

end MasterEquation

/-! ### Concrete Non-Vacuity and Sharpness Witnesses on `Fin 3` -/

section Witnesses

/-- The 3-state directed cascade path `0 → 1 → 2` on `Fin 3`. -/
def cascadePath3 : Digraph (Fin 3) where
  Adj u v := u.val + 1 = v.val

/-- Canonical depth function `Φ u = 2 - u` on `Fin 3`, assigning `2, 1, 0` to `0, 1, 2`. -/
def cascadeDepth3 (u : Fin 3) : ℕ := 2 - u.val

/-- `cascadeDepth3` uniformly levels `cascadePath3`. -/
theorem isUniformlyLeveled_cascadePath3 : cascadePath3.IsUniformlyLeveled cascadeDepth3 := by
  intro u v huv
  change u.val + 1 = v.val at huv
  simp only [cascadeDepth3]
  omega

/-- The 3-state DAG `0 → 1 → 2` augmented with the shortcut arc `0 → 2`. -/
def shortcutDag3 : Digraph (Fin 3) where
  Adj u v := u.val < v.val

/-- `cascadeDepth3` is a valid depth function on `shortcutDag3` (so `shortcutDag3` is acyclic). -/
theorem isDepthFunction_shortcutDag3 : shortcutDag3.IsDepthFunction cascadeDepth3 := by
  intro u v huv
  change u.val < v.val at huv
  simp only [cascadeDepth3]
  omega

/-- `shortcutDag3` is not uniformly leveled by `cascadeDepth3` due to the shortcut arc `0 → 2`. -/
theorem not_isUniformlyLeveled_shortcutDag3 : ¬ shortcutDag3.IsUniformlyLeveled cascadeDepth3 := by
  intro h
  have hadj : shortcutDag3.Adj 0 2 := Nat.zero_lt_succ 1
  have heq := h hadj
  simp [cascadeDepth3] at heq

/-- Uniformly leveled transition rates on `0 → 1 → 2` with equal exit rate `r` on states `0` and
`1` and absorbing sink `2`. -/
def cascadeRates3 (r : ℝ) (u v : Fin 3) : ℝ :=
  if u.val + 1 = v.val then r else 0

private lemma cascadeRates3_depth (r : ℝ) :
    ∀ u v : Fin 3, cascadeRates3 r u v ≠ 0 → cascadeDepth3 v < cascadeDepth3 u := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all [cascadeRates3, cascadeDepth3]

private lemma cascadeRates3_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ∀ u v : Fin 3, 0 ≤ cascadeRates3 r u v := by
  intro u v
  fin_cases u <;> fin_cases v <;> simp [cascadeRates3, hr]

/-- Exit rate of state `0` in `cascadeRates3 r` is `r`. -/
theorem exitRate_cascadeRates3_zero (r : ℝ) : exitRate (cascadeRates3 r) 0 = r := by
  rw [exitRate_apply, Fin.sum_univ_three]
  simp [cascadeRates3]

/-- Exit rate of state `1` in `cascadeRates3 r` is `r`. -/
theorem exitRate_cascadeRates3_one (r : ℝ) : exitRate (cascadeRates3 r) 1 = r := by
  rw [exitRate_apply, Fin.sum_univ_three]
  simp [cascadeRates3]

/-- Exit rate of absorbing sink `2` in `cascadeRates3 r` is `0`. -/
theorem exitRate_cascadeRates3_two (r : ℝ) : exitRate (cascadeRates3 r) 2 = 0 := by
  rw [exitRate_apply, Fin.sum_univ_three]
  simp [cascadeRates3]

/-- With the canonical vertex ordering on `Fin 3`, `generatorMatrix (cascadeRates3 r)` is lower
triangular. -/
theorem isLowerTriangular_generatorMatrix_cascadeRates3 (r : ℝ) :
    (generatorMatrix (cascadeRates3 r)).IsLowerTriangular := by
  let e : Fin (Fintype.card (Fin 3)) ≃o Fin 3 := Fin.castOrderIso (Fintype.card_fin 3)
  have htri := isLowerTriangular_generatorMatrix_of_depth (Φ := cascadeDepth3)
    (σ := e.toEquiv) (cascadeRates3_depth r) (fun u v huv ↦ by
      apply e.symm.lt_iff_lt.mpr
      fin_cases u <;> fin_cases v <;>
        simp only [cascadeDepth3, Fin.lt_def] at huv ⊢ <;> omega)
  intro i j hij
  have hij' : e.symm i < e.symm j := e.symm.lt_iff_lt.mpr hij
  have h0 := htri hij'
  simpa [e, Matrix.reindex_apply] using h0

/-- Characteristic polynomial of `generatorMatrix (cascadeRates3 r)` is `(X + C r)^2 * X`. -/
theorem charpoly_generatorMatrix_cascadeRates3 (r : ℝ) :
    (generatorMatrix (cascadeRates3 r)).charpoly =
      (Polynomial.X + Polynomial.C r) ^ 2 * Polynomial.X := by
  rw [charpoly_generatorMatrix_of_depth (cascadeRates3_depth r), Fin.prod_univ_three,
    exitRate_cascadeRates3_zero, exitRate_cascadeRates3_one, exitRate_cascadeRates3_two,
    Polynomial.C_0, add_zero]
  ring

/-- For `r ≠ 0`, the real spectrum of `generatorMatrix (cascadeRates3 r)` is `{-r, 0}`. -/
theorem spectrum_generatorMatrix_cascadeRates3 {r : ℝ} (_ : r ≠ 0) :
    spectrum ℝ (generatorMatrix (cascadeRates3 r)) = {-r, 0} := by
  rw [spectrum_generatorMatrix_of_depth (cascadeRates3_depth r)]
  ext μ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl⟩
    rcases (by revert u; decide : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
    · exact Or.inl (by rw [exitRate_cascadeRates3_zero])
    · exact Or.inl (by rw [exitRate_cascadeRates3_one])
    · exact Or.inr (by rw [exitRate_cascadeRates3_two, neg_zero])
  · rintro (rfl | rfl)
    · exact ⟨0, by rw [exitRate_cascadeRates3_zero]⟩
    · exact ⟨2, by rw [exitRate_cascadeRates3_two, neg_zero]⟩

/-- For `0 < r`, the stationary kernel of `generatorMatrix (cascadeRates3 r)` is 1-dimensional. -/
theorem finrank_ker_toLin'_generatorMatrix_cascadeRates3 {r : ℝ} (hr : 0 < r) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (generatorMatrix (cascadeRates3 r)))) = 1 := by
  rw [finrank_ker_toLin'_generatorMatrix (cascadeRates3_nonneg hr.le)
    (fun u v huv ↦ cascadeRates3_depth r u v huv.ne')]
  have hfilt : (Finset.univ.filter fun u : Fin 3 ↦ exitRate (cascadeRates3 r) u = 0) = {2} := by
    ext u
    rw [Finset.mem_filter, Finset.mem_singleton]
    rcases (by revert u; decide : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
    · rw [exitRate_cascadeRates3_zero]
      simp [hr.ne']
    · rw [exitRate_cascadeRates3_one]
      simp [hr.ne']
    · rw [exitRate_cascadeRates3_two]
      simp
  rw [hfilt, Finset.card_singleton]

/-- Two-sink transition rates on `Fin 3` (`0 → 1` at rate `r`, with both `1` and `2` absorbing). -/
def twoSinkRates3 (r : ℝ) (u v : Fin 3) : ℝ :=
  if u = 0 ∧ v = 1 then r else 0

/-- For `0 < r`, the stationary kernel of `generatorMatrix (twoSinkRates3 r)` is 2-dimensional. -/
theorem finrank_ker_toLin'_generatorMatrix_twoSinkRates3 {r : ℝ} (hr : 0 < r) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (generatorMatrix (twoSinkRates3 r)))) = 2 := by
  have hnonneg : ∀ u v, 0 ≤ twoSinkRates3 r u v := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [twoSinkRates3, hr.le]
  have hdepth : ∀ u v, 0 < twoSinkRates3 r u v → cascadeDepth3 v < cascadeDepth3 u := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [twoSinkRates3, cascadeDepth3]
  rw [finrank_ker_toLin'_generatorMatrix hnonneg hdepth]
  have hexit0 : exitRate (twoSinkRates3 r) 0 = r := by
    rw [exitRate_apply, Fin.sum_univ_three]
    simp [twoSinkRates3]
  have hexit1 : exitRate (twoSinkRates3 r) 1 = 0 := by
    rw [exitRate_apply, Fin.sum_univ_three]
    simp [twoSinkRates3]
  have hexit2 : exitRate (twoSinkRates3 r) 2 = 0 := by
    rw [exitRate_apply, Fin.sum_univ_three]
    simp [twoSinkRates3]
  have hfilt : (Finset.univ.filter fun u : Fin 3 ↦ exitRate (twoSinkRates3 r) u = 0) = {1, 2} := by
    ext u
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases (by revert u; decide : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
    · rw [hexit0]
      simp [hr.ne']
    · rw [hexit1]
      simp
    · rw [hexit2]
      simp
  rw [hfilt, Finset.card_pair (by decide)]

/-- Explicit analytical trajectory for the equal-exit-rate 3-state cascade `cascadeRates3 r`
initialized at `(1, 0, 0)`. -/
noncomputable def cascadeTrajectory3 (r : ℝ) (u : Fin 3) (t : ℝ) : ℝ :=
  if u = 0 then Real.exp (-r * t)
  else if u = 1 then r * t * Real.exp (-r * t)
  else 1 - (1 + r * t) * Real.exp (-r * t)

private lemma cascadeTrajectory3_zero (r t : ℝ) :
    cascadeTrajectory3 r 0 t = Real.exp (-r * t) := rfl

private lemma cascadeTrajectory3_one (r t : ℝ) :
    cascadeTrajectory3 r 1 t = r * t * Real.exp (-r * t) := by
  simp [cascadeTrajectory3]

private lemma cascadeTrajectory3_two (r t : ℝ) :
    cascadeTrajectory3 r 2 t = 1 - (1 + r * t) * Real.exp (-r * t) := by
  simp [cascadeTrajectory3]

/-- `cascadeTrajectory3 r` satisfies the continuous-time master equation for `cascadeRates3 r` at
every time `t : ℝ`. -/
theorem cascadeTrajectory3_masterEq (r : ℝ) (u : Fin 3) (t : ℝ) :
    HasDerivAt (cascadeTrajectory3 r u)
      (∑ p, cascadeRates3 r p u * cascadeTrajectory3 r p t -
        exitRate (cascadeRates3 r) u * cascadeTrajectory3 r u t) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (-r * Real.exp (-r * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r)).exp
  have hlin1 : HasDerivAt (fun s ↦ r * s) r t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul r
  rcases (by revert u; decide : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
  · have hfn : cascadeTrajectory3 r 0 = fun s ↦ Real.exp (-r * s) :=
      funext (cascadeTrajectory3_zero r)
    have hsum : ∑ p : Fin 3, cascadeRates3 r p 0 * cascadeTrajectory3 r p t -
        exitRate (cascadeRates3 r) 0 * cascadeTrajectory3 r 0 t = -r * Real.exp (-r * t) := by
      rw [Fin.sum_univ_three, exitRate_cascadeRates3_zero, cascadeTrajectory3_zero,
        cascadeTrajectory3_one, cascadeTrajectory3_two]
      simp only [cascadeRates3]
      norm_num
    rw [hsum, hfn]
    exact hexp
  · have hfn : cascadeTrajectory3 r 1 = fun s ↦ r * s * Real.exp (-r * s) :=
      funext (cascadeTrajectory3_one r)
    have hprod : HasDerivAt (fun s ↦ r * s * Real.exp (-r * s))
        (r * Real.exp (-r * t) + r * t * (-r * Real.exp (-r * t))) t :=
      hlin1.mul hexp
    have hsum : ∑ p : Fin 3, cascadeRates3 r p 1 * cascadeTrajectory3 r p t -
        exitRate (cascadeRates3 r) 1 * cascadeTrajectory3 r 1 t =
        r * Real.exp (-r * t) + r * t * (-r * Real.exp (-r * t)) := by
      rw [Fin.sum_univ_three, exitRate_cascadeRates3_one, cascadeTrajectory3_zero,
        cascadeTrajectory3_one, cascadeTrajectory3_two]
      simp only [cascadeRates3]
      norm_num
      ring
    rw [hsum, hfn]
    exact hprod
  · have hfn : cascadeTrajectory3 r 2 = fun s ↦ 1 - (1 + r * s) * Real.exp (-r * s) :=
      funext (cascadeTrajectory3_two r)
    have hprod : HasDerivAt (fun s ↦ (1 + r * s) * Real.exp (-r * s))
        (r * Real.exp (-r * t) + (1 + r * t) * (-r * Real.exp (-r * t))) t :=
      (hlin1.const_add 1).mul hexp
    have hsub : HasDerivAt (fun s ↦ 1 - (1 + r * s) * Real.exp (-r * s))
        (0 - (r * Real.exp (-r * t) + (1 + r * t) * (-r * Real.exp (-r * t)))) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hprod
    have hsum : ∑ p : Fin 3, cascadeRates3 r p 2 * cascadeTrajectory3 r p t -
        exitRate (cascadeRates3 r) 2 * cascadeTrajectory3 r 2 t =
        0 - (r * Real.exp (-r * t) + (1 + r * t) * (-r * Real.exp (-r * t))) := by
      rw [Fin.sum_univ_three, exitRate_cascadeRates3_two, cascadeTrajectory3_zero,
        cascadeTrajectory3_one, cascadeTrajectory3_two]
      simp only [cascadeRates3]
      norm_num
      ring
    rw [hsum, hfn]
    exact hsub

/-- Total probability along `cascadeTrajectory3 r` is identically `1` for all `t : ℝ`. -/
theorem cascadeTrajectory3_sum_eq_one (r t : ℝ) :
    ∑ u : Fin 3, cascadeTrajectory3 r u t = 1 := by
  have hw : ∀ u : Fin 3, cascadeRates3 r u u = 0 := by
    intro u
    fin_cases u <;> simp [cascadeRates3]
  rw [sum_eq_const_of_masterEq hw (cascadeTrajectory3_masterEq r) t, Fin.sum_univ_three,
    cascadeTrajectory3_zero, cascadeTrajectory3_one, cascadeTrajectory3_two]
  ring

/-- Expected depth along `cascadeTrajectory3 r` decreases at rate `-r * (P₀(t) + P₁(t))`. -/
theorem cascadeTrajectory3_depth_descent (r t : ℝ) :
    HasDerivAt (fun s ↦ ∑ u : Fin 3, (cascadeDepth3 u : ℝ) * cascadeTrajectory3 r u s)
      (-(r * (cascadeTrajectory3 r 0 t + cascadeTrajectory3 r 1 t))) t := by
  have hw : ∀ u v : Fin 3, cascadeRates3 r u v ≠ 0 → cascadeDepth3 u = cascadeDepth3 v + 1 := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [cascadeRates3, cascadeDepth3]
  have hd := hasDerivAt_depthSum_of_uniformlyLeveled hw (fun u ↦ cascadeTrajectory3_masterEq r u t)
  have hsum : - ∑ u : Fin 3, ∑ v : Fin 3, cascadeRates3 r u v * cascadeTrajectory3 r u t =
      -(r * (cascadeTrajectory3 r 0 t + cascadeTrajectory3 r 1 t)) := by
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, cascadeRates3, cascadeTrajectory3_zero, cascadeTrajectory3_one,
      cascadeTrajectory3_two]
    norm_num
    ring
  rwa [hsum] at hd

end Witnesses

end Digraph
