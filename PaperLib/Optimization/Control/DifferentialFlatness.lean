module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Differential Flatness, Faà di Bruno Jets, Jacobian Influence Digraphs, and Structural Solvability

This module develops continuous-time and structural foundations for differentially flat nonlinear
multi-input multi-output (MIMO) control systems under standard Lean axioms on canonical `Mathlib`
and `TauCeti` carriers:

1. **Controlled ODEs, box constraints, and integrator chains**: `Dynamics.IsControlledODESolOn`,
   `Dynamics.IsBoxConstrainedOn`, scalar `Dynamics.integratorChainState`,
   `Dynamics.IsIntegratorChainTrajOn`, and multi-channel `Dynamics.mimoIntegratorState` (Fliess,
   Lévine, Martin, and Rouchon, *Int. J. Control* 61 (1995), 1327–1361).
2. **Jets, Faà di Bruno polynomials, and parameterized flat backtransformations**:
   `Dynamics.jetVector`, `Dynamics.faaDiBrunoJet` (with explicit low-order evaluations up to order
   `3` and exact bridge `Dynamics.iteratedDeriv_comp_eq_faaDiBrunoJet` to `OrderedFinpartition`),
   `Dynamics.IsFlatBacktransformationOn`, and
   `Dynamics.isControlledODESolOn_of_flatBacktransformation`
   (Rothfuß, *Anwendung der flachheitsbasierten Analyse und Regelung nichtlinearer
   Mehrgrößensysteme*, VDI Verlag, 1997).
3. **Differential independence rank obstructions**: Fréchet-derivative factorization and
   differential-relation obstructions `Dynamics.not_fderiv_surjective_of_factor_lt`,
   `Dynamics.not_fderiv_surjective_of_relation_ne_zero`, and prolonged jet-dimension counting
   `Dynamics.not_fderiv_surjective_jet_of_order_bound`.
4. **Jacobian influence digraphs and structural nonsingularity**:
   `Digraph.jacobianInfluenceDigraph`, vertex-disjoint input–output path covers
   `Digraph.IsInputOutputPathCover` with reachability obstructions (Lin, *IEEE Trans. Autom.
   Control* 19 (1974), 201–208; Schulze, Schenk, and Mitsos, *Comput. Chem. Eng.* 145 (2021),
   107155), and `Matrix.IsStructurallySolvable` characterized via Leibniz permutation transversals
   `Matrix.isStructurallySolvable_iff_exists_perm` (Duff, Erisman, and Reid, *Direct Methods for
   Sparse Matrices*, Oxford University Press, 2017).

## Main declarations

- `Dynamics.IsControlledODESolOn`, `Dynamics.IsBoxConstrainedOn`, `Dynamics.integratorChainState`,
  `Dynamics.IsIntegratorChainTrajOn`, `Dynamics.isIntegratorChainTrajOn_integratorChainState`,
  `Dynamics.mimoIntegratorState`, `Dynamics.isIntegratorChainTrajOn_mimoIntegratorState`.
- `Dynamics.jetVector`, `Dynamics.faaDiBrunoJet`, `Dynamics.faaDiBrunoJet_zero`,
  `Dynamics.faaDiBrunoJet_one`, `Dynamics.faaDiBrunoJet_two`, `Dynamics.faaDiBrunoJet_three`,
  `Dynamics.iteratedDeriv_comp_eq_faaDiBrunoJet`, `Dynamics.jetTrunc`, `Dynamics.jetShift`,
  `Dynamics.IsFlatBacktransformationOn`,
  `Dynamics.isControlledODESolOn_of_flatBacktransformation`,
  `Dynamics.isFlatBacktransformationOn_coupledQuadratic`.
- `Dynamics.not_fderiv_surjective_of_factor_lt`,
  `Dynamics.not_fderiv_surjective_of_relation_ne_zero`,
  `Dynamics.jet_dim_sub_lt_of_order_bound`, `Dynamics.jet_dim_sub_succ_lt_of_mul_le`,
  `Dynamics.not_fderiv_surjective_jet_of_order_bound`.
- `Digraph.jacobianInfluenceDigraph`, `Digraph.IsInputOutputPathCover`,
  `Digraph.not_isInputOutputPathCover_of_not_reachable`,
  `Digraph.not_isInputOutputPathCover_of_not_reachable_from_input`,
  `Digraph.not_isInputOutputPathCover_disconnected_fin3`,
  `Digraph.isInputOutputPathCover_chain_fin3`.
- `Matrix.IsStructurallySolvable`, `Matrix.isStructurallySolvable_iff_exists_perm`,
  `Matrix.isStructurallySolvable_offDiag_fin2`,
  `Matrix.not_isStructurallySolvable_zeroRow_fin2`.

## References

* Florian Joseph Baader, Philipp Althaus, André Bardow, Manuel Dahmen, *Demand Response for Flat
  Nonlinear MIMO Processes using Dynamic Ramping Constraints*, arXiv:2205.14598 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace Dynamics

/-! ### Controlled ODEs, box constraints, and integrator chains -/

section ControlledODESolutions

variable {E U P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair `(x, u)` with exogenous parameter signal `p` is a **controlled ODE solution** on `s`
for vector field `f : E → U → P → E` if `x` has derivative `f (x t) (u t) (p t)` at every `t ∈ s`.
-/
def IsControlledODESolOn (f : E → U → P → E) (x : ℝ → E) (u : ℝ → U)
    (p : ℝ → P) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (f (x t) (u t) (p t)) t

theorem isControlledODESolOn_def (f : E → U → P → E) (x : ℝ → E) (u : ℝ → U)
    (p : ℝ → P) (s : Set ℝ) :
    IsControlledODESolOn f x u p s =
      (∀ t ∈ s, HasDerivAt x (f (x t) (u t) (p t)) t) := by
  rfl

@[simp, grind =]
theorem isControlledODESolOn_iff {f : E → U → P → E} {x : ℝ → E} {u : ℝ → U}
    {p : ℝ → P} {s : Set ℝ} :
    IsControlledODESolOn f x u p s ↔ ∀ t ∈ s, HasDerivAt x (f (x t) (u t) (p t)) t :=
  Iff.rfl

/-- Restriction of a controlled ODE solution to a subset `s' ⊆ s`. -/
theorem IsControlledODESolOn.mono {f : E → U → P → E} {x : ℝ → E} {u : ℝ → U}
    {p : ℝ → P} {s s' : Set ℝ} (h : IsControlledODESolOn f x u p s) (hs : s' ⊆ s) :
    IsControlledODESolOn f x u p s' :=
  fun t ht ↦ h t (hs ht)

end ControlledODESolutions

section BoxConstraints

variable {ι α : Type*} [Preorder α]

/-- Pointwise **box constraint** on `z : ℝ → ι → α` along `s`: for every `t ∈ s` and every
coordinate `i`, `z t i ∈ Set.Icc (lo i) (hi i)`. -/
def IsBoxConstrainedOn (lo hi : ι → α) (z : ℝ → ι → α) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i : ι, z t i ∈ Set.Icc (lo i) (hi i)

theorem isBoxConstrainedOn_def (lo hi : ι → α) (z : ℝ → ι → α) (s : Set ℝ) :
    IsBoxConstrainedOn lo hi z s = (∀ t ∈ s, ∀ i : ι, z t i ∈ Set.Icc (lo i) (hi i)) := by
  rfl

@[simp, grind =]
theorem isBoxConstrainedOn_iff {lo hi : ι → α} {z : ℝ → ι → α} {s : Set ℝ} :
    IsBoxConstrainedOn lo hi z s ↔ ∀ t ∈ s, ∀ i : ι, lo i ≤ z t i ∧ z t i ≤ hi i :=
  Iff.rfl

/-- Restriction of a box constraint to a subset `s' ⊆ s`. -/
theorem IsBoxConstrainedOn.mono {lo hi : ι → α} {z : ℝ → ι → α} {s s' : Set ℝ}
    (h : IsBoxConstrainedOn lo hi z s) (hs : s' ⊆ s) :
    IsBoxConstrainedOn lo hi z s' :=
  fun t ht i ↦ h t (hs ht) i

end BoxConstraints

section IntegratorChains

/-- The `d`-th order **integrator chain state** `(y t, y' t, ..., y^{(d - 1)} t) : Fin d → ℝ`
of a scalar curve `y : ℝ → ℝ` at time `t`. -/
noncomputable def integratorChainState (d : ℕ) (y : ℝ → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun i ↦ iteratedDeriv i.val y t

theorem integratorChainState_def (d : ℕ) (y : ℝ → ℝ) (t : ℝ) :
    integratorChainState d y t = fun i ↦ iteratedDeriv i.val y t := by
  rfl

@[simp, grind =]
theorem integratorChainState_apply (d : ℕ) (y : ℝ → ℝ) (t : ℝ) (i : Fin d) :
    integratorChainState d y t i = iteratedDeriv i.val y t := by
  rfl

/-- A trajectory `z : ℝ → Fin d → ℝ` is an **integrator chain trajectory** driven by `v : ℝ → ℝ`
on `s` if `z_i'(t) = z_{i+1}(t)` for `i + 1 < d` and `z_{d-1}'(t) = v(t)` at every `t ∈ s`. -/
def IsIntegratorChainTrajOn (d : ℕ) (z : ℝ → Fin d → ℝ) (v : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i : Fin d,
    HasDerivAt (fun τ ↦ z τ i) (if h : i.val + 1 < d then z t ⟨i.val + 1, h⟩ else v t) t

theorem isIntegratorChainTrajOn_def (d : ℕ) (z : ℝ → Fin d → ℝ) (v : ℝ → ℝ) (s : Set ℝ) :
    IsIntegratorChainTrajOn d z v s =
      (∀ t ∈ s, ∀ i : Fin d,
        HasDerivAt (fun τ ↦ z τ i) (if h : i.val + 1 < d then z t ⟨i.val + 1, h⟩ else v t) t) := by
  rfl

@[simp, grind =]
theorem isIntegratorChainTrajOn_iff {d : ℕ} {z : ℝ → Fin d → ℝ} {v : ℝ → ℝ} {s : Set ℝ} :
    IsIntegratorChainTrajOn d z v s ↔
      ∀ t ∈ s, ∀ i : Fin d,
        HasDerivAt (fun τ ↦ z τ i) (if h : i.val + 1 < d then z t ⟨i.val + 1, h⟩ else v t) t :=
  Iff.rfl

/-- Vector-valued `HasDerivAt` characterization of `Dynamics.IsIntegratorChainTrajOn`. -/
theorem isIntegratorChainTrajOn_iff_hasDerivAt {d : ℕ} {z : ℝ → Fin d → ℝ} {v : ℝ → ℝ}
    {s : Set ℝ} :
    IsIntegratorChainTrajOn d z v s ↔
      ∀ t ∈ s, HasDerivAt z (fun i : Fin d ↦ if h : i.val + 1 < d then z t ⟨i.val + 1, h⟩ else v t)
        t :=
  forall₂_congr fun _ _ ↦ hasDerivAt_pi.symm

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {k n : ℕ} {g : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ n g t) (hk : k < n) :
    DifferentiableAt ℝ (iteratedDeriv k g) t := by
  have hf : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) t :=
    hg.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr hk)
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.differentiableAt).comp t hf

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {k n : ℕ} {g : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ n g t) (hk : k < n) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g t) t := by
  have hd := (differentiableAt_iteratedDeriv_of_contDiffAt hg hk).hasDerivAt
  simpa only [← iteratedDeriv_succ] using hd

/-- Any `C^d` scalar curve `y` satisfying `y^{(d)} = v` on `s` generates an integrator chain
trajectory via `Dynamics.integratorChainState`. -/
theorem isIntegratorChainTrajOn_integratorChainState {d : ℕ} {y v : ℝ → ℝ} {s : Set ℝ}
    (hy : ∀ t ∈ s, ContDiffAt ℝ d y t) (hv : ∀ t ∈ s, iteratedDeriv d y t = v t) :
    IsIntegratorChainTrajOn d (integratorChainState d y) v s := by
  intro t ht i
  have hd := hasDerivAt_iteratedDeriv_of_contDiffAt (hy t ht) i.isLt
  split_ifs with hi
  · simpa only [integratorChainState_apply] using hd
  · have hid : i.val + 1 = d := by omega
    have hval : iteratedDeriv (i.val + 1) y t = v t := by rw [hid, hv t ht]
    simpa only [integratorChainState_apply, hval] using hd

/-- The **MIMO integrator chain state** collecting `integratorChainState (r j) (y j) t` across
all `m` output channels `j : Fin m` with orders `r : Fin m → ℕ`. -/
noncomputable def mimoIntegratorState {m : ℕ} (r : Fin m → ℕ) (y : Fin m → ℝ → ℝ)
    (t : ℝ) (j : Fin m) : Fin (r j) → ℝ :=
  integratorChainState (r j) (y j) t

theorem mimoIntegratorState_def {m : ℕ} (r : Fin m → ℕ) (y : Fin m → ℝ → ℝ)
    (t : ℝ) (j : Fin m) :
    mimoIntegratorState r y t j = integratorChainState (r j) (y j) t := by
  rfl

@[simp, grind =]
theorem mimoIntegratorState_apply {m : ℕ} (r : Fin m → ℕ) (y : Fin m → ℝ → ℝ)
    (t : ℝ) (j : Fin m) (i : Fin (r j)) :
    mimoIntegratorState r y t j i = iteratedDeriv i.val (y j) t := by
  rfl

/-- Each channel `j` of a smooth multi-output `y` with `y_j^{(r j)} = v_j` on `s` solves the
corresponding integrator chain of order `r j`. -/
theorem isIntegratorChainTrajOn_mimoIntegratorState {m : ℕ} {r : Fin m → ℕ}
    {y : Fin m → ℝ → ℝ} {v : ℝ → Fin m → ℝ} {s : Set ℝ}
    (hy : ∀ j, ∀ t ∈ s, ContDiffAt ℝ (r j) (y j) t)
    (hv : ∀ j, ∀ t ∈ s, iteratedDeriv (r j) (y j) t = v t j) :
    ∀ j : Fin m, IsIntegratorChainTrajOn (r j) (fun t ↦ mimoIntegratorState r y t j)
      (fun t ↦ v t j) s :=
  fun j ↦ isIntegratorChainTrajOn_integratorChainState (hy j) (hv j)

end IntegratorChains

/-! ### Jets, Faà di Bruno composition polynomials, and flat backtransformations -/

section FaaDiBrunoAndFlatness

/-- The `k`-th order **jet vector** `(f t, f' t, ..., f^{(k)} t) : Fin (k + 1) → E` of `f` at
`t`. -/
noncomputable def jetVector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : ℝ → E) (t : ℝ) : Fin (k + 1) → E :=
  fun j ↦ iteratedDeriv j.val f t

theorem jetVector_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : ℝ → E) (t : ℝ) :
    jetVector k f t = fun j ↦ iteratedDeriv j.val f t := by
  rfl

@[simp, grind =]
theorem jetVector_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : ℝ → E) (t : ℝ) (j : Fin (k + 1)) :
    jetVector k f t j = iteratedDeriv j.val f t := by
  rfl

/-- Evaluation of `Dynamics.jetVector` at order `0` recovers `f t`. -/
theorem jetVector_zero_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : ℝ → E) (t : ℝ) :
    jetVector k f t 0 = f t := by
  simp [jetVector]

private def faaTerm {R : Type*} [CommSemiring R] {i : ℕ} (p r : Fin (i + 1) → R)
    (c : OrderedFinpartition i) : R :=
  p ⟨c.length, Nat.lt_succ_of_le c.length_le⟩ *
    ∏ j : Fin c.length, r ⟨c.partSize j, Nat.lt_succ_of_le (c.partSize_le j)⟩

private def faaStep {R : Type*} [CommSemiring R] {i : ℕ} (p r : Fin (i + 2) → R)
    (c : OrderedFinpartition i) : R :=
  ∑ o : Option (Fin c.length), faaTerm p r (c.extend o)

/-- Algebraic **Faà di Bruno composition polynomial** of order `i` evaluating the `i`-th derivative
of a scalar composition `g ∘ f` from the outer jet `p : Fin (i + 1) → R` and inner jet
`r : Fin (i + 1) → R` via Mathlib's `OrderedFinpartition i`. -/
noncomputable def faaDiBrunoJet {R : Type*} [CommSemiring R]
    (i : ℕ) (p r : Fin (i + 1) → R) : R :=
  ∑ c : OrderedFinpartition i,
    p ⟨c.length, Nat.lt_succ_of_le c.length_le⟩ *
      ∏ j : Fin c.length, r ⟨c.partSize j, Nat.lt_succ_of_le (c.partSize_le j)⟩

theorem faaDiBrunoJet_def {R : Type*} [CommSemiring R]
    (i : ℕ) (p r : Fin (i + 1) → R) :
    faaDiBrunoJet i p r =
      ∑ c : OrderedFinpartition i,
        p ⟨c.length, Nat.lt_succ_of_le c.length_le⟩ *
          ∏ j : Fin c.length, r ⟨c.partSize j, Nat.lt_succ_of_le (c.partSize_le j)⟩ := by
  rfl

/-- Zeroth-order Faà di Bruno composition formula: `(g ∘ f)(t) = g(f(t))`. -/
@[simp, grind =]
theorem faaDiBrunoJet_zero {R : Type*} [CommSemiring R] (p r : Fin 1 → R) :
    faaDiBrunoJet 0 p r = p 0 := by
  rw [faaDiBrunoJet_def, Fintype.sum_unique, OrderedFinpartition.default_eq]
  have hprod : (∏ j : Fin (OrderedFinpartition.atomic 0).length,
      r ⟨(OrderedFinpartition.atomic 0).partSize j,
        Nat.lt_succ_of_le ((OrderedFinpartition.atomic 0).partSize_le j)⟩) = 1 :=
    Finset.prod_eq_one fun j _ ↦ Fin.elim0 j
  rw [hprod, mul_one]
  rfl

private lemma faaTerm_one {R : Type*} [CommSemiring R] {i : ℕ} (p r : Fin (i + 1) → R)
    (h1 : 1 < i + 1) (c : OrderedFinpartition i) (hc : c.length = 1) :
    faaTerm p r c = p ⟨1, h1⟩ *
      r ⟨c.partSize (Fin.cast hc.symm 0), Nat.lt_succ_of_le (c.partSize_le _)⟩ := by
  simp only [faaTerm]
  have hp : (⟨c.length, Nat.lt_succ_of_le c.length_le⟩ : Fin (i + 1)) = ⟨1, h1⟩ := Fin.ext hc
  rw [hp]; congr 1
  exact (Fintype.prod_equiv (finCongr hc) _
    (fun j : Fin 1 ↦ r ⟨c.partSize (Fin.cast hc.symm j), Nat.lt_succ_of_le (c.partSize_le _)⟩)
    fun _ ↦ rfl).trans (Fin.prod_univ_one _)

private lemma faaTerm_two {R : Type*} [CommSemiring R] {i : ℕ} (p r : Fin (i + 1) → R)
    (h2 : 2 < i + 1) (c : OrderedFinpartition i) (hc : c.length = 2) :
    faaTerm p r c = p ⟨2, h2⟩ *
      (r ⟨c.partSize (Fin.cast hc.symm 0), Nat.lt_succ_of_le (c.partSize_le _)⟩ *
       r ⟨c.partSize (Fin.cast hc.symm 1), Nat.lt_succ_of_le (c.partSize_le _)⟩) := by
  simp only [faaTerm]
  have hp : (⟨c.length, Nat.lt_succ_of_le c.length_le⟩ : Fin (i + 1)) = ⟨2, h2⟩ := Fin.ext hc
  rw [hp]; congr 1
  exact (Fintype.prod_equiv (finCongr hc) _
    (fun j : Fin 2 ↦ r ⟨c.partSize (Fin.cast hc.symm j), Nat.lt_succ_of_le (c.partSize_le _)⟩)
    fun _ ↦ rfl).trans (Fin.prod_univ_two _)

private lemma faaTerm_three_fin4 {R : Type*} [CommSemiring R] (p r : Fin 4 → R)
    (c : OrderedFinpartition 3) (hc : c.length = 3) :
    faaTerm p r c = p 3 *
      (r ⟨c.partSize (Fin.cast hc.symm 0), Nat.lt_succ_of_le (c.partSize_le _)⟩ *
       r ⟨c.partSize (Fin.cast hc.symm 1), Nat.lt_succ_of_le (c.partSize_le _)⟩ *
       r ⟨c.partSize (Fin.cast hc.symm 2), Nat.lt_succ_of_le (c.partSize_le _)⟩) := by
  simp only [faaTerm]
  have hp : (⟨c.length, Nat.lt_succ_of_le c.length_le⟩ : Fin 4) = 3 := Fin.ext hc
  rw [hp]; congr 1
  exact (Fintype.prod_equiv (finCongr hc) _
    (fun j : Fin 3 ↦ r ⟨c.partSize (Fin.cast hc.symm j), Nat.lt_succ_of_le (c.partSize_le _)⟩)
    fun _ ↦ rfl).trans (Fin.prod_univ_three _)

/-- First-order Faà di Bruno composition formula (chain rule): `(g ∘ f)' = g'(f) * f'`. -/
@[simp, grind =]
theorem faaDiBrunoJet_one {R : Type*} [CommSemiring R] (p r : Fin 2 → R) :
    faaDiBrunoJet 1 p r = p 1 * r 1 := by
  change ∑ c : OrderedFinpartition 1, faaTerm p r c = _
  rw [Fintype.sum_unique, OrderedFinpartition.default_eq, faaTerm_one p r (by decide) _ rfl]
  rfl

/-- Second-order Faà di Bruno composition formula:
`(g ∘ f)'' = g''(f) * (f')^2 + g'(f) * f''`. -/
theorem faaDiBrunoJet_two {R : Type*} [CommSemiring R] (p r : Fin 3 → R) :
    faaDiBrunoJet 2 p r = p 2 * r 1 ^ 2 + p 1 * r 2 := by
  change ∑ c : OrderedFinpartition 2, faaTerm p r c = _
  rw [← (OrderedFinpartition.extendEquiv 1).sum_comp, Fintype.sum_sigma, Fintype.sum_unique,
    OrderedFinpartition.default_eq]
  simp only [Fintype.sum_option, OrderedFinpartition.extendEquiv_apply,
    OrderedFinpartition.extend_none, OrderedFinpartition.extend_some]
  change faaTerm p r (OrderedFinpartition.atomic 1).extendLeft +
      ∑ i : Fin 1, faaTerm p r ((OrderedFinpartition.atomic 1).extendMiddle i) = _
  rw [Fin.sum_univ_one, faaTerm_two p r (by decide) _ rfl, faaTerm_one p r (by decide) _ rfl]
  change p 2 * (r 1 * r 1) + p 1 * r 2 = _
  ring

/-- Third-order Faà di Bruno composition formula:
`(g ∘ f)''' = g'''(f) * (f')^3 + 3 * g''(f) * f'' * f' + g'(f) * f'''`. -/
theorem faaDiBrunoJet_three {R : Type*} [CommSemiring R] (p r : Fin 4 → R) :
    faaDiBrunoJet 3 p r =
      p 3 * r 1 ^ 3 + 3 * p 2 * r 2 * r 1 + p 1 * r 3 := by
  change ∑ c : OrderedFinpartition 3, faaTerm p r c = _
  rw [← (OrderedFinpartition.extendEquiv 2).sum_comp, Fintype.sum_sigma]
  simp only [OrderedFinpartition.extendEquiv_apply]
  change ∑ c : OrderedFinpartition 2, faaStep p r c = _
  rw [← (OrderedFinpartition.extendEquiv 1).sum_comp, Fintype.sum_sigma, Fintype.sum_unique,
    OrderedFinpartition.default_eq]
  simp only [Fintype.sum_option, OrderedFinpartition.extendEquiv_apply,
    OrderedFinpartition.extend_none, OrderedFinpartition.extend_some, faaStep]
  change faaTerm p r (OrderedFinpartition.atomic 1).extendLeft.extendLeft +
      ∑ i : Fin 2, faaTerm p r ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle i) +
      ∑ i : Fin 1, (faaTerm p r ((OrderedFinpartition.atomic 1).extendMiddle i).extendLeft +
        ∑ j : Fin 1,
          faaTerm p r (((OrderedFinpartition.atomic 1).extendMiddle i).extendMiddle j)) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one,
    faaTerm_three_fin4 p r _ rfl, faaTerm_two p r (by decide) _ rfl,
    faaTerm_two p r (by decide) _ rfl, faaTerm_two p r (by decide) _ rfl,
    faaTerm_one p r (by decide) _ rfl]
  change p 3 * (r 1 * r 1 * r 1) + (p 2 * (r 2 * r 1) + p 2 * (r 1 * r 2)) +
      (p 2 * (r 1 * r 2) + p 1 * r 3) = _
  ring

/-- Exact Faà di Bruno jet identity for `iteratedDeriv i (g ∘ f) x` in terms of
`Dynamics.faaDiBrunoJet` and `Dynamics.jetVector`. -/
theorem iteratedDeriv_comp_eq_faaDiBrunoJet {g f : ℝ → ℝ} {x : ℝ} {i : ℕ}
    (hg : ContDiffAt ℝ i g (f x)) (hf : ContDiffAt ℝ i f x) :
    iteratedDeriv i (g ∘ f) x =
      faaDiBrunoJet i (jetVector i g (f x)) (jetVector i f x) := by
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hg hf le_rfl, faaDiBrunoJet_def]
  simp [jetVector]

/-- Prefix truncation of a `(b + 1)`-jet to an `(a + 1)`-jet for `a ≤ b`. -/
def jetTrunc {a b : ℕ} (hab : a ≤ b) (r : Fin (b + 1) → ℝ) : Fin (a + 1) → ℝ :=
  fun i ↦ r ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hab)⟩

theorem jetTrunc_def {a b : ℕ} (hab : a ≤ b) (r : Fin (b + 1) → ℝ) :
    jetTrunc hab r = fun i ↦ r ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hab)⟩ := by
  rfl

@[simp, grind =]
theorem jetTrunc_apply {a b : ℕ} (hab : a ≤ b) (r : Fin (b + 1) → ℝ) (i : Fin (a + 1)) :
    jetTrunc hab r i = r ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hab)⟩ := by
  rfl

/-- Time-derivative shift of a `(b + 1)`-jet to orders `1 .. a + 1` for `a + 1 ≤ b`. -/
def jetShift {a b : ℕ} (hab : a + 1 ≤ b) (r : Fin (b + 1) → ℝ) : Fin (a + 1) → ℝ :=
  fun i ↦ r ⟨i.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) (Nat.succ_le_succ hab)⟩

theorem jetShift_def {a b : ℕ} (hab : a + 1 ≤ b) (r : Fin (b + 1) → ℝ) :
    jetShift hab r =
      fun i ↦ r ⟨i.val +
        1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) (Nat.succ_le_succ hab)⟩ := by
  rfl

@[simp, grind =]
theorem jetShift_apply {a b : ℕ} (hab : a + 1 ≤ b) (r : Fin (b + 1) → ℝ)
    (i : Fin (a + 1)) :
    jetShift hab r i =
      r ⟨i.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) (Nat.succ_le_succ hab)⟩ := by
  rfl

/-- A pair of maps `(ψx, ψu)` of derivative orders `(β, ζ)` is a **flat backtransformation** for
the parameterized controlled ODE `ẋ = f(x, u, p)` on jet domain
`D ⊆ (Fin m → Fin (β + 1) → ℝ) × (Fin (ζ + 1) → ℝ)` if `ψx` maps `(y, ..., y^{(β-1)})` and
`(p, ..., p^{(ζ-1)})` to states, `ψu` maps `(y, ..., y^{(β)})` and `(p, ..., p^{(ζ)})` to inputs,
and at every `(Y, R) ∈ D`, `ψx` is differentiable at `(Fin.init ∘ Y, Fin.init R)` with directional
derivative along `(Fin.tail ∘ Y, Fin.tail R)` equal to `f (ψx ...) (ψu Y R) (R 0)`. -/
def IsFlatBacktransformationOn {n m : ℕ} (β ζ : ℕ)
    (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → Fin n → ℝ)
    (ψx : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ)
    (ψu : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ)
    (D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin (ζ + 1) → ℝ))) : Prop :=
  ∀ (Y : Fin m → Fin (β + 1) → ℝ) (R : Fin (ζ + 1) → ℝ), (Y, R) ∈ D →
    DifferentiableAt ℝ (Function.uncurry ψx) (fun k ↦ Fin.init (Y k), Fin.init R) ∧
      fderiv ℝ (Function.uncurry ψx) (fun k ↦ Fin.init (Y k), Fin.init R)
          (fun k ↦ Fin.tail (Y k), Fin.tail R) =
        f (ψx (fun k ↦ Fin.init (Y k)) (Fin.init R)) (ψu Y R) (R 0)

theorem isFlatBacktransformationOn_def {n m : ℕ} (β ζ : ℕ)
    (f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → Fin n → ℝ)
    (ψx : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ)
    (ψu : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ)
    (D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin (ζ + 1) → ℝ))) :
    IsFlatBacktransformationOn β ζ f ψx ψu D =
      (∀ (Y : Fin m → Fin (β + 1) → ℝ) (R : Fin (ζ + 1) → ℝ), (Y, R) ∈ D →
        DifferentiableAt ℝ (Function.uncurry ψx) (fun k ↦ Fin.init (Y k), Fin.init R) ∧
          fderiv ℝ (Function.uncurry ψx) (fun k ↦ Fin.init (Y k), Fin.init R)
              (fun k ↦ Fin.tail (Y k), Fin.tail R) =
            f (ψx (fun k ↦ Fin.init (Y k)) (Fin.init R)) (ψu Y R) (R 0)) := by
  rfl

@[simp, grind =]
theorem isFlatBacktransformationOn_iff {n m β ζ : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → Fin n → ℝ}
    {ψx : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ}
    {ψu : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ}
    {D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin (ζ + 1) → ℝ))} :
    IsFlatBacktransformationOn β ζ f ψx ψu D ↔
      ∀ (Y : Fin m → Fin (β + 1) → ℝ) (R : Fin (ζ + 1) → ℝ), (Y, R) ∈ D →
        DifferentiableAt ℝ (Function.uncurry ψx) (fun k ↦ Fin.init (Y k), Fin.init R) ∧
          fderiv ℝ (Function.uncurry ψx) (fun k ↦ Fin.init (Y k), Fin.init R)
              (fun k ↦ Fin.tail (Y k), Fin.tail R) =
            f (ψx (fun k ↦ Fin.init (Y k)) (Fin.init R)) (ψu Y R) (R 0) :=
  Iff.rfl

private lemma init_jetVector_eq_integratorChainState {d : ℕ} (g : ℝ → ℝ) (t : ℝ) :
    Fin.init (jetVector d g t) = integratorChainState d g t := by
  ext i
  simp [Fin.init, jetVector_apply, integratorChainState_apply, Fin.val_castSucc]

/-- **Trajectory reconstruction for flat backtransformations.** Given a flat backtransformation
`(ψx, ψu)` of orders `(β, ζ)` for `f` on `D`, any `C^β` flat-output curve `y : Fin m → ℝ → ℝ` and
`C^ζ` exogenous curve `p : ℝ → ℝ` whose `(β, ζ)`-jets stay in `D` along `s` reconstruct an exact
controlled ODE solution `(x, u)` of `ẋ = f(x, u, p)` on `s`. -/
theorem isControlledODESolOn_of_flatBacktransformation {n m β ζ : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → Fin n → ℝ}
    {ψx : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ}
    {ψu : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ}
    {D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin (ζ + 1) → ℝ))}
    (hflat : IsFlatBacktransformationOn β ζ f ψx ψu D)
    {y : Fin m → ℝ → ℝ} {p : ℝ → ℝ} {s : Set ℝ}
    (hy : ∀ k, ∀ t ∈ s, ContDiffAt ℝ β (y k) t)
    (hp : ∀ t ∈ s, ContDiffAt ℝ ζ p t)
    (hD : ∀ t ∈ s, (fun k ↦ jetVector β (y k) t, jetVector ζ p t) ∈ D) :
    IsControlledODESolOn f
      (fun t ↦ ψx (fun k ↦ integratorChainState β (y k) t) (integratorChainState ζ p t))
      (fun t ↦ ψu (fun k ↦ jetVector β (y k) t) (jetVector ζ p t))
      p s := by
  intro t ht
  let Y : Fin m → Fin (β + 1) → ℝ := fun k ↦ jetVector β (y k) t
  let R : Fin (ζ + 1) → ℝ := jetVector ζ p t
  obtain ⟨hdiff, hfderiv⟩ := hflat Y R (hD t ht)
  have hinitY : (fun k ↦ Fin.init (Y k)) = fun k ↦ integratorChainState β (y k) t :=
    funext fun k ↦ init_jetVector_eq_integratorChainState (y k) t
  have hinitR : Fin.init R = integratorChainState ζ p t :=
    init_jetVector_eq_integratorChainState p t
  have h_jetY : HasDerivAt (fun τ k ↦ integratorChainState β (y k) τ)
      (fun k ↦ Fin.tail (Y k)) t := by
    rw [hasDerivAt_pi]; intro k; rw [hasDerivAt_pi]; intro i
    simpa [Fin.tail, Y, jetVector_apply, integratorChainState_apply] using
      hasDerivAt_iteratedDeriv_of_contDiffAt (hy k t ht) i.isLt
  have h_jetR : HasDerivAt (integratorChainState ζ p) (Fin.tail R) t := by
    rw [hasDerivAt_pi]; intro i
    simpa [Fin.tail, R, jetVector_apply, integratorChainState_apply] using
      hasDerivAt_iteratedDeriv_of_contDiffAt (hp t ht) i.isLt
  rw [hinitY, hinitR] at hdiff hfderiv
  have hcomp := (hdiff.hasFDerivAt).comp_hasDerivAt t (h_jetY.prodMk h_jetR)
  rw [hfderiv] at hcomp
  simpa only [Function.comp_def, Function.uncurry, R, jetVector_zero_apply] using hcomp

end FaaDiBrunoAndFlatness

/-! ### Differential independence jet-dimension obstruction -/

section JetDimensionObstruction

/-- **Differential rank obstruction via low-dimensional factorization.** If a map `F : E → H`
locally equals `g ∘ h` near `x₀` through an intermediate space `K` with
`Cardinal.lift.{v} (Module.rank 𝕜 K) < Cardinal.lift.{u} (Module.rank 𝕜 H)`, where `h` is
differentiable at `x₀` and `g` is differentiable at `h x₀`, then `fderiv 𝕜 F x₀` cannot be
surjective. -/
theorem not_fderiv_surjective_of_factor_lt.{w, x, u, v}
    {𝕜 : Type w} {E : Type x} {K : Type u} {H : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {F : E → H} {h : E → K} {g : K → H} {x₀ : E}
    (hfac : F =ᶠ[𝓝 x₀] g ∘ h) (hh : DifferentiableAt 𝕜 h x₀)
    (hg : DifferentiableAt 𝕜 g (h x₀))
    (hdim : Cardinal.lift.{v} (Module.rank 𝕜 K) < Cardinal.lift.{u} (Module.rank 𝕜 H)) :
    ¬ Function.Surjective (fderiv 𝕜 F x₀) := by
  intro hsurj
  have hf_eq : fderiv 𝕜 F x₀ = (fderiv 𝕜 g (h x₀)).comp (fderiv 𝕜 h x₀) :=
    hfac.fderiv_eq.trans (fderiv_comp x₀ hg hh)
  have hg_surj : Function.Surjective (fderiv 𝕜 g (h x₀)).toLinearMap := fun y ↦ by
    obtain ⟨v, rfl⟩ := hsurj y
    exact ⟨fderiv 𝕜 h x₀ v, by simp [hf_eq]⟩
  exact hdim.not_ge ((fderiv 𝕜 g (h x₀)).toLinearMap.lift_rank_le_of_surjective hg_surj)

/-- **Differential relation obstruction.** If a relation `R : H → G` is constant near `F x₀` along
`F` (i.e. `R ∘ F =ᶠ[𝓝 x₀] fun _ ↦ c`), with `F` differentiable at `x₀`, `R` differentiable at
`F x₀`, and `fderiv 𝕜 R (F x₀) ≠ 0`, then `fderiv 𝕜 F x₀` cannot be surjective. -/
theorem not_fderiv_surjective_of_relation_ne_zero
    {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {F : E → H} {R : H → G} {x₀ : E} {c : G}
    (hrel : R ∘ F =ᶠ[𝓝 x₀] fun _ ↦ c) (hF : DifferentiableAt 𝕜 F x₀)
    (hR : DifferentiableAt 𝕜 R (F x₀)) (hR_ne : fderiv 𝕜 R (F x₀) ≠ 0) :
    ¬ Function.Surjective (fderiv 𝕜 F x₀) := by
  intro hsurj
  have hcomp : (fderiv 𝕜 R (F x₀)).comp (fderiv 𝕜 F x₀) = 0 := by
    rw [← fderiv_comp x₀ hR hF, hrel.fderiv_eq, fderiv_const_apply]
  apply hR_ne
  ext w
  obtain ⟨v, hv⟩ := hsurj w
  have := DFunLike.congr_fun hcomp v
  simpa [ContinuousLinearMap.comp_apply, hv] using this

/-- **Prolonged jet-dimension inequality.** Eliminating `β + s + 1 - k` prolonged differential
equations of order `k` from the `(β + s)`-jet of `m ≥ 1` flat outputs drops the free dimension
strictly below `m * (s + 1)` whenever `(m - 1) * β + k ≤ s`. -/
theorem jet_dim_sub_lt_of_order_bound {m β k s : ℕ} (hm : 0 < m)
    (hord : (m - 1) * β + k ≤ s) :
    m * (β + s + 1) - (β + s + 1 - k) < m * (s + 1) := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨m', rfl⟩
  simp only [Nat.add_sub_cancel] at hord
  have hk_le : k ≤ β + s + 1 := by omega
  have hsub_le : β + s + 1 - k ≤ (m' + 1) * (β + s + 1) := by
    calc
      β + s + 1 - k ≤ β + s + 1 := Nat.sub_le _ _
      _ = 1 * (β + s + 1) := (Nat.one_mul _).symm
      _ ≤ (m' + 1) * (β + s + 1) := Nat.mul_le_mul_right _ (Nat.le_add_left 1 m')
  zify [hk_le, hsub_le]
  have hle : (m' : ℤ) * β + k ≤ s := by exact_mod_cast hord
  linarith

/-- Specialization of `Dynamics.jet_dim_sub_lt_of_order_bound` at `k = β`: when `0 < m` and
`m * β ≤ s`, `m * (β + s + 1) - (s + 1) < m * (s + 1)`. -/
theorem jet_dim_sub_succ_lt_of_mul_le {m β s : ℕ} (hm : 0 < m) (hord : m * β ≤ s) :
    m * (β + s + 1) - (s + 1) < m * (s + 1) := by
  have hord' : (m - 1) * β + β ≤ s := by
    rcases Nat.exists_eq_add_of_le' hm with ⟨m', rfl⟩
    simp only [Nat.add_sub_cancel]
    linarith [hord]
  have h := jet_dim_sub_lt_of_order_bound (m := m) (β := β) (k := β) (s := s) hm hord'
  have heq : β + s + 1 - β = s + 1 := by omega
  rwa [heq] at h

/-- **Jet-space differential independence obstruction.** If a map
`Φ : E → (Fin m → Fin (s + 1) → ℝ)` with `0 < m` locally factors near `x₀` through a
finite-dimensional parameter space `K` of dimension at most
`m * (β + s + 1) - (β + s + 1 - k)` where `(m - 1) * β + k ≤ s`, then `fderiv ℝ Φ x₀` cannot be
surjective. -/
theorem not_fderiv_surjective_jet_of_order_bound
    {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [Module.Finite ℝ K]
    {m β k s : ℕ} (hm : 0 < m) (hord : (m - 1) * β + k ≤ s)
    {Φ : E → (Fin m → Fin (s + 1) → ℝ)} {h : E → K}
    {g : K → (Fin m → Fin (s + 1) → ℝ)} {x₀ : E}
    (hfac : Φ =ᶠ[𝓝 x₀] g ∘ h) (hh : DifferentiableAt ℝ h x₀)
    (hg : DifferentiableAt ℝ g (h x₀))
    (hK : Module.finrank ℝ K ≤ m * (β + s + 1) - (β + s + 1 - k)) :
    ¬ Function.Surjective (fderiv ℝ Φ x₀) := by
  refine not_fderiv_surjective_of_factor_lt hfac hh hg ?_
  have hfin : Module.finrank ℝ (Fin m → Fin (s + 1) → ℝ) = m * (s + 1) := by
    simp [Module.finrank_pi_fintype]
  rw [← Module.finrank_eq_rank (R := ℝ) (M := K),
    ← Module.finrank_eq_rank (R := ℝ) (M := Fin m → Fin (s + 1) → ℝ), hfin,
    Cardinal.lift_natCast, Cardinal.lift_natCast, Nat.cast_lt]
  exact lt_of_le_of_lt hK (jet_dim_sub_lt_of_order_bound hm hord)

end JetDimensionObstruction

/-! ### Nonlinear flat backtransformation verification -/

section Examples

/-- The 3-state, 2-input nonlinear system `ẋ₀ = x₁ + p`, `ẋ₁ = u₀ - x₁`, `ẋ₂ = x₁^2 + u₁`
admits a global flat backtransformation of orders `(β, ζ) = (2, 1)` on `Set.univ` for flat outputs
`(x₀, x₂)`. -/
theorem isFlatBacktransformationOn_coupledQuadratic :
    let f : (Fin 3 → ℝ) → (Fin 2 → ℝ) → ℝ → Fin 3 → ℝ :=
      fun x u p ↦ ![x 1 + p, u 0 - x 1, x 1 ^ 2 + u 1]
    let ψx : (Fin 2 → Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 3 → ℝ :=
      fun Y R ↦ ![Y 0 0, Y 0 1 - R 0, Y 1 0]
    let ψu : (Fin 2 → Fin 3 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun Y R ↦ ![Y 0 2 - R 1 + (Y 0 1 - R 0), Y 1 1 - (Y 0 1 - R 0) ^ 2]
    IsFlatBacktransformationOn 2 1 f ψx ψu Set.univ := by
  intro f ψx ψu Y R _
  let fst := ContinuousLinearMap.fst ℝ (Fin 2 → Fin 2 → ℝ) (Fin 1 → ℝ)
  let snd := ContinuousLinearMap.snd ℝ (Fin 2 → Fin 2 → ℝ) (Fin 1 → ℝ)
  let y00 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp fst)
  let y01 := (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp fst)
  let y10 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp fst)
  let r0 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp snd
  let L : ((Fin 2 → Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![y00, y01 - r0, y10]
  have hL : Function.uncurry ψx = L := by ext p i; fin_cases i <;> rfl
  rw [hL]
  refine ⟨L.differentiableAt, ?_⟩
  rw [L.fderiv]; ext i; fin_cases i
  · change Y 0 1 = (Y 0 1 - R 0) + R 0; ring
  · change Y 0 2 - R 1 = (Y 0 2 - R 1 + (Y 0 1 - R 0)) - (Y 0 1 - R 0); ring
  · change Y 1 1 = (Y 0 1 - R 0) ^ 2 + (Y 1 1 - (Y 0 1 - R 0) ^ 2); ring

end Examples

end Dynamics

/-! ### Jacobian influence digraphs, disjoint path covers, and structural solvability -/

namespace Digraph

section JacobianInfluence

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The **Jacobian influence digraph** of `f : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)` at `(x₀, u₀)` on
state-plus-input vertices `ι ⊕ κ`:
- an edge `Sum.inl j → Sum.inl i` exists iff `∂f_i/∂x_j (x₀, u₀) ≠ 0`,
- an edge `Sum.inr k → Sum.inl i` exists iff `∂f_i/∂u_k (x₀, u₀) ≠ 0`,
- no edge enters any input vertex `Sum.inr _`. -/
noncomputable def jacobianInfluenceDigraph
    (f : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (u₀ : κ → ℝ) : Digraph (ι ⊕ κ) where
  Adj v w := match v, w with
    | .inl j, .inl i => fderiv ℝ (fun x ↦ f x u₀ i) x₀ (Pi.single j 1) ≠ 0
    | .inr k, .inl i => fderiv ℝ (fun u ↦ f x₀ u i) u₀ (Pi.single k 1) ≠ 0
    | _, .inr _ => False

theorem jacobianInfluenceDigraph_def
    (f : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (u₀ : κ → ℝ) :
    (jacobianInfluenceDigraph f x₀ u₀).Adj = fun v w ↦
      match v, w with
      | .inl j, .inl i => fderiv ℝ (fun x ↦ f x u₀ i) x₀ (Pi.single j 1) ≠ 0
      | .inr k, .inl i => fderiv ℝ (fun u ↦ f x₀ u i) u₀ (Pi.single k 1) ≠ 0
      | _, .inr _ => False := by
  rfl

@[simp, grind =]
theorem jacobianInfluenceDigraph_adj_inl_inl
    {f : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {u₀ : κ → ℝ} {j i : ι} :
    (jacobianInfluenceDigraph f x₀ u₀).Adj (.inl j) (.inl i) ↔
      fderiv ℝ (fun x ↦ f x u₀ i) x₀ (Pi.single j 1) ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem jacobianInfluenceDigraph_adj_inr_inl
    {f : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {u₀ : κ → ℝ} {k : κ} {i : ι} :
    (jacobianInfluenceDigraph f x₀ u₀).Adj (.inr k) (.inl i) ↔
      fderiv ℝ (fun u ↦ f x₀ u i) u₀ (Pi.single k 1) ≠ 0 :=
  Iff.rfl

@[simp]
theorem jacobianInfluenceDigraph_not_adj_inr
    {f : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {u₀ : κ → ℝ}
    {v : ι ⊕ κ} {k : κ} :
    ¬ (jacobianInfluenceDigraph f x₀ u₀).Adj v (.inr k) := by
  cases v <;> simp [jacobianInfluenceDigraph_def]

end JacobianInfluence

section InputOutputPathCover

variable {ι κ : Type*}

/-- A digraph `G : Digraph (ι ⊕ κ)` admits an **input-output path cover** for candidate flat
outputs `outputs : κ → ι` if there exist a permutation `σ : Equiv.Perm κ` pairing inputs to outputs
and pairwise vertex-disjoint directed paths `P k` in `G` from `Sum.inr (σ k)` to
`Sum.inl (outputs k)` whose vertices cover every state `Sum.inl i` (`i : ι`). -/
def IsInputOutputPathCover (G : Digraph (ι ⊕ κ)) (outputs : κ → ι) : Prop :=
  ∃ (σ : Equiv.Perm κ)
    (P : ∀ k : κ, TauCeti.ArrowWalk G.AdjHom (.inr (σ k)) (.inl (outputs k))),
    (∀ k, (P k).IsPath) ∧
    (Pairwise fun j k ↦ (P j).vertices.Disjoint (P k).vertices) ∧
    (∀ i : ι, ∃ k : κ, Sum.inl i ∈ (P k).vertices)

theorem isInputOutputPathCover_def (G : Digraph (ι ⊕ κ)) (outputs : κ → ι) :
    G.IsInputOutputPathCover outputs =
      (∃ (σ : Equiv.Perm κ)
        (P : ∀ k : κ, TauCeti.ArrowWalk G.AdjHom (.inr (σ k)) (.inl (outputs k))),
        (∀ k, (P k).IsPath) ∧
        (Pairwise fun j k ↦ (P j).vertices.Disjoint (P k).vertices) ∧
        (∀ i : ι, ∃ k : κ, Sum.inl i ∈ (P k).vertices)) := by
  rfl

@[simp, grind =]
theorem isInputOutputPathCover_iff {G : Digraph (ι ⊕ κ)} {outputs : κ → ι} :
    G.IsInputOutputPathCover outputs ↔
      ∃ (σ : Equiv.Perm κ)
        (P : ∀ k : κ, TauCeti.ArrowWalk G.AdjHom (.inr (σ k)) (.inl (outputs k))),
        (∀ k, (P k).IsPath) ∧
        (Pairwise fun j k ↦ (P j).vertices.Disjoint (P k).vertices) ∧
        (∀ i : ι, ∃ k : κ, Sum.inl i ∈ (P k).vertices) :=
  Iff.rfl

/-- **Output-reachability obstruction for input-output path covers.** If some state `i : ι` cannot
reach any selected output `outputs k` by a directed walk in `G`, then `G` admits no input-output
path cover for `outputs`. -/
theorem not_isInputOutputPathCover_of_not_reachable
    {G : Digraph (ι ⊕ κ)} {outputs : κ → ι}
    (h : ∃ i : ι, ∀ k : κ, ¬ Relation.ReflTransGen G.Adj (.inl i) (.inl (outputs k))) :
    ¬ G.IsInputOutputPathCover outputs := by
  rintro ⟨_, P, -, -, hcov⟩
  obtain ⟨i, hnr⟩ := h
  obtain ⟨k, hik⟩ := hcov i
  obtain ⟨_, p₂, -⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices (ι ⊕ κ) ⟨G.AdjHom⟩ _ _ (P k) (.inl i) hik
  exact hnr k (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩)

/-- **Input-reachability obstruction for input-output path covers.** If some state `i : ι` is not
reachable from any input `Sum.inr k` in `G`, then `G` admits no input-output path cover. -/
theorem not_isInputOutputPathCover_of_not_reachable_from_input
    {G : Digraph (ι ⊕ κ)} {outputs : κ → ι}
    (h : ∃ i : ι, ∀ k : κ, ¬ Relation.ReflTransGen G.Adj (.inr k) (.inl i)) :
    ¬ G.IsInputOutputPathCover outputs := by
  rintro ⟨σ, P, -, -, hcov⟩
  obtain ⟨i, hnr⟩ := h
  obtain ⟨k, hik⟩ := hcov i
  obtain ⟨p₁, _, -⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices (ι ⊕ κ) ⟨G.AdjHom⟩ _ _ (P k) (.inl i) hik
  exact hnr (σ k) (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩)

/-- For `f(x, u) = (u₀, x₁^2 + u₁, x₀)` at `(0, 0)`, candidate outputs `(x₀, x₁)` fail
`Digraph.IsInputOutputPathCover` because `x₂` has no outgoing walk to `x₀` or `x₁`. -/
theorem not_isInputOutputPathCover_disconnected_fin3 :
    let f : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun x u ↦ ![u 0, x 1 ^ 2 + u 1, x 0]
    ¬ (jacobianInfluenceDigraph f 0 0).IsInputOutputPathCover ![0, 1] := by
  intro f
  let G := jacobianInfluenceDigraph f 0 0
  refine not_isInputOutputPathCover_of_not_reachable (G := G) ⟨2, fun k hwalk ↦ ?_⟩
  have hno_out : ∀ v, ¬ G.Adj (.inl 2) v := by
    intro v hadj
    rcases v with i | k'
    · rw [jacobianInfluenceDigraph_adj_inl_inl] at hadj
      fin_cases i
      · have h0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ f x 0 0) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 :=
          hasFDerivAt_const (0 : ℝ) (0 : Fin 3 → ℝ)
        simp [h0.fderiv] at hadj
      · have h1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ f x 0 1) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 :=
          ((((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).hasFDerivAt
            (x := (0 : Fin 3 → ℝ))).pow 2).add_const ((0 : Fin 2 → ℝ) 1)).congr_fderiv
            (by simp)
        simp [h1.fderiv] at hadj
      · have h2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ f x 0 2)
            (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) 0 :=
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).hasFDerivAt (x := (0 : Fin 3 → ℝ))
        simp [h2.fderiv] at hadj
    · exact jacobianInfluenceDigraph_not_adj_inr hadj
  rcases Relation.ReflTransGen.cases_head hwalk with heq | ⟨y, hadj, _⟩
  · fin_cases k <;> simp at heq
  · exact hno_out y hadj

/-- For `f(x, u) = (u₀, x₁^2 + u₁, x₀)` at `(0, 0)`, candidate outputs `(x₂, x₁)` admit the
vertex-disjoint input-output path cover `u₀ → x₀ → x₂` and `u₁ → x₁`. -/
theorem isInputOutputPathCover_chain_fin3 :
    let f : (Fin 3 → ℝ) → (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun x u ↦ ![u 0, x 1 ^ 2 + u 1, x 0]
    (jacobianInfluenceDigraph f 0 0).IsInputOutputPathCover ![2, 1] := by
  intro f
  let G := jacobianInfluenceDigraph f 0 0
  have he0 : G.AdjHom (.inr 0) (.inl 0) := ⟨by
    rw [jacobianInfluenceDigraph_adj_inr_inl]
    have h : HasFDerivAt (fun u : Fin 2 → ℝ ↦ f 0 u 0)
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := (0 : Fin 2 → ℝ))
    simp [h.fderiv]⟩
  have he1 : G.AdjHom (.inr 1) (.inl 1) := ⟨by
    rw [jacobianInfluenceDigraph_adj_inr_inl]
    have h : HasFDerivAt (fun u : Fin 2 → ℝ ↦ f 0 u 1)
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt
        (x := (0 : Fin 2 → ℝ))).const_add ((0 : ℝ) ^ 2)
    simp [h.fderiv]⟩
  have he2 : G.AdjHom (.inl 0) (.inl 2) := ⟨by
    rw [jacobianInfluenceDigraph_adj_inl_inl]
    have h : HasFDerivAt (fun x : Fin 3 → ℝ ↦ f x 0 2)
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).hasFDerivAt (x := (0 : Fin 3 → ℝ))
    simp [h.fderiv]⟩
  let P0 : TauCeti.ArrowWalk G.AdjHom (.inr 0) (.inl 2) :=
    ((TauCeti.ArrowWalk.nil _).cons he0).cons he2
  let P1 : TauCeti.ArrowWalk G.AdjHom (.inr 1) (.inl 1) := (TauCeti.ArrowWalk.nil _).cons he1
  let P : ∀ k : Fin 2,
      TauCeti.ArrowWalk G.AdjHom (.inr (Equiv.refl (Fin 2) k)) (.inl (![2, 1] k))
    | 0 => P0 | 1 => P1
  refine ⟨Equiv.refl (Fin 2), P, fun k ↦ ?_, fun j k hjk ↦ ?_, fun i ↦ ?_⟩
  · fin_cases k
    · change P0.IsPath; rw [TauCeti.ArrowWalk.isPath_def]; simp [P0]
    · change P1.IsPath; rw [TauCeti.ArrowWalk.isPath_def]; simp [P1]
  · fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · change P0.vertices.Disjoint P1.vertices; simp [P0, P1, List.Disjoint]
    · change P1.vertices.Disjoint P0.vertices; simp [P0, P1, List.Disjoint]
    · exact (hjk rfl).elim
  · fin_cases i
    · exact ⟨0, by change Sum.inl 0 ∈ P0.vertices; simp [P0]⟩
    · exact ⟨1, by change Sum.inl 1 ∈ P1.vertices; simp [P1]⟩
    · exact ⟨0, by change Sum.inl 2 ∈ P0.vertices; simp [P0]⟩

end InputOutputPathCover

end Digraph

namespace Matrix

section StructuralSolvability

/-- A square matrix `A : Matrix ι ι R` is **structurally solvable** (structurally nonsingular) if
some matrix `B` supported within the nonzero pattern of `A` (`∀ i j, A i j = 0 → B i j = 0`) has
unit determinant. -/
def IsStructurallySolvable {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) : Prop :=
  ∃ B : Matrix ι ι R, (∀ i j, A i j = 0 → B i j = 0) ∧ IsUnit B.det

theorem isStructurallySolvable_def {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) :
    A.IsStructurallySolvable =
      (∃ B : Matrix ι ι R, (∀ i j, A i j = 0 → B i j = 0) ∧ IsUnit B.det) := by
  rfl

/-- **Combinatorial transversal characterization of structural solvability.** Over any nontrivial
commutative ring `R`, a square matrix `A` is structurally solvable iff there exists a permutation
`σ : Equiv.Perm ι` whose entries `A i (σ i)` are all nonzero. -/
theorem isStructurallySolvable_iff_exists_perm {ι R : Type*} [DecidableEq ι] [Fintype ι]
    [CommRing R] [Nontrivial R] {A : Matrix ι ι R} :
    A.IsStructurallySolvable ↔ ∃ σ : Equiv.Perm ι, ∀ i : ι, A i (σ i) ≠ 0 := by
  constructor
  · rintro ⟨B, hsupp, hunit⟩
    by_contra hno
    push Not at hno
    have hdet : B.det = 0 := by
      rw [Matrix.det_apply]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      obtain ⟨i, hi⟩ := hno τ⁻¹
      have hprod : (∏ j : ι, B (τ j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (τ⁻¹ i)) (hsupp _ _ (by simpa using hi))
      simp [hprod]
    exact hunit.ne_zero hdet
  · rintro ⟨σ, hσ⟩
    refine ⟨(1 : Matrix ι ι R).submatrix σ id, fun i j hij ↦ ?_, ?_⟩
    · have hne : σ i ≠ j := fun h ↦ hσ i (h ▸ hij)
      rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne hne]
    · rw [Matrix.det_permute σ (1 : Matrix ι ι R), Matrix.det_one, mul_one]
      exact (Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign σ)).isUnit

/-- Off-diagonal swap pattern on `Fin 2` is structurally solvable via `Equiv.swap 0 1`. -/
theorem isStructurallySolvable_offDiag_fin2 :
    Matrix.IsStructurallySolvable (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) := by
  rw [isStructurallySolvable_iff_exists_perm]
  refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
  fin_cases i <;> simp

/-- A `2 × 2` matrix with an identically zero row is not structurally solvable. -/
theorem not_isStructurallySolvable_zeroRow_fin2 :
    ¬ Matrix.IsStructurallySolvable (Matrix.of fun i _ : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
  rw [isStructurallySolvable_iff_exists_perm]
  rintro ⟨σ, hσ⟩
  simpa using hσ 1

end StructuralSolvability

end Matrix

end
