/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Charpoly.Nilpotent
public import TauCeti.LinearAlgebra.Charpoly.Quotient
public import TauCeti.LinearAlgebra.End.RangePow

import PaperLib.LinearAlgebra.Charpoly.Minpoly
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Linear Finite Dynamical Systems: Transition Digraphs, Cycle Submodules, and Trajectory Termination

This module develops the structural theory of discrete-time linear dynamical systems
$x(t+1) = f(x(t))$ on finite-dimensional vector spaces (and matrix systems $w(t+1) = M w(t)$)
over fields and finite fields:

1. **Transition digraphs and cycle submodules** (`Dynamics.transitionEdge`,
   `Dynamics.IsDirectedCycleAt`, `Dynamics.InTransitionCycle`,
   `Dynamics.inTransitionCycle_iff_exists_pow_eq`, `Matrix.transitionEdge`,
   `Matrix.InTransitionCycle`): the state transition digraph $\mathcal{G}_f$ with directed edges
   $f(v) = u$, simple directed cycles, and the periodic characterization of cycle vertices.
2. **Fitting range stabilization and Toledo's cycle-subspace dimension formula**
   (`Module.End.range_pow_finrank_succ`, `Module.End.ker_pow_finrank_succ`,
   `Module.End.isCompl_ker_range_pow_finrank`, `Module.End.cycleSubmodule`,
   `Module.End.pow_finrank_mem_cycleSubmodule`,
   `Module.End.mem_cycleSubmodule_iff_inTransitionCycle`,
   `Module.End.charpoly_eq_X_pow_mul_cycleRestrict_charpoly`,
   `Module.End.finrank_cycleSubmodule_eq_natDegree`, and `Matrix.*` counterparts): stabilization of
   range and kernel powers at $\dim_K V$, finite-step entry into the cycle submodule, coincidence
   of the cycle set with $\mathrm{range}(f^{\dim_K V})$ over finite fields, and Toledo's formula
   $\dim_K(\mathbb{C}_f) = \deg(f_A)$ whenever $P_f(\lambda) = \lambda^k f_A(\lambda)$ with
   $f_A(0) \ne 0$.
3. **Nilpotent termination and eventually constant trajectories**
   (`isNilpotent_iff_exists_pos_pow_eq_zero`, `Module.End.nilpotent_tfae`, `Matrix.nilpotent_tfae`,
   `Module.End.eventually_const_trajectory_iff_minpoly_dvd`,
   `Module.End.eventually_const_trajectory_iff_isNilpotent_or_minpoly_eq`,
   `Module.End.eventually_const_trajectory_iff_of_not_isNilpotent`,
   `Module.End.eventually_const_on_invtSubmodule_iff`, and `Matrix.*` counterparts):
   three-way nilpotent termination equivalence and minimal-polynomial characterizations of
   eventually constant trajectories.
4. **Finite-field witnesses** (`Matrix.zero_fin_two_zmod_witness`,
   `Matrix.cycle_fin_two_zmod_three_witness`): concrete finite-field witnesses illustrating the
   nilpotent branch of trajectory termination and full-dimensional cycle subspaces.

## Main declarations

- `Dynamics.transitionEdge`, `Dynamics.IsDirectedCycleAt`, `Dynamics.InTransitionCycle`,
  `Dynamics.inTransitionCycle_iff_exists_pow_eq`, `Matrix.transitionEdge`,
  `Matrix.InTransitionCycle`, `Matrix.inTransitionCycle_iff_exists_pow_eq`
- `Module.End.range_pow_finrank_succ`, `Module.End.ker_pow_finrank_succ`,
  `Module.End.isCompl_ker_range_pow_finrank`, `Module.End.cycleSubmodule`,
  `Module.End.pow_finrank_mem_cycleSubmodule`, `Module.End.pow_mem_cycleSubmodule_of_le`,
  `Module.End.mem_cycleSubmodule_iff_inTransitionCycle`,
  `Module.End.charpoly_eq_X_pow_mul_cycleRestrict_charpoly`,
  `Module.End.finrank_cycleSubmodule_eq_natDegree`
- `Matrix.cycleSubmodule`, `Matrix.pow_card_mem_cycleSubmodule`,
  `Matrix.pow_mem_cycleSubmodule_of_le`, `Matrix.mem_cycleSubmodule_iff_inTransitionCycle`,
  `Matrix.finrank_cycleSubmodule_eq_natDegree`
- `isNilpotent_iff_exists_pos_pow_eq_zero`, `Module.End.nilpotent_tfae`, `Matrix.nilpotent_tfae`,
  `Module.End.eventually_const_trajectory_iff_minpoly_dvd`,
  `Module.End.eventually_const_trajectory_iff_isNilpotent_or_minpoly_eq`,
  `Module.End.eventually_const_trajectory_iff_of_not_isNilpotent`,
  `Module.End.eventually_const_on_invtSubmodule_iff`,
  `Matrix.eventually_const_trajectory_iff_minpoly_dvd`,
  `Matrix.eventually_const_trajectory_iff_isNilpotent_or_minpoly_eq`,
  `Matrix.eventually_const_trajectory_iff_of_not_isNilpotent`
- `Matrix.zero_fin_two_zmod_witness`, `Matrix.cycle_fin_two_zmod_three_witness`

## References

* Siyu Zou, Ting Li, Jiandong Zhu, *Synchronization of High-Dimensional Linear Networks over
  Finite Fields*, arXiv:2405.07558 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module Polynomial

/-! ### 1. Transition digraphs and cycle vertices -/

namespace Dynamics

section Semiring

variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

/-- Directed edge relation of the transition digraph $\mathcal{G}_f$: there is a directed edge
$(u, v)$ if and only if $f(v) = u$. -/
def transitionEdge (f : Module.End K V) (u v : V) : Prop :=
  f v = u

/-- Definitional expansion of `Dynamics.transitionEdge`. -/
theorem transitionEdge_def (f : Module.End K V) (u v : V) :
    transitionEdge f u v = (f v = u) := rfl

/-- Evaluation of `Dynamics.transitionEdge`. -/
@[simp, grind =]
theorem transitionEdge_iff (f : Module.End K V) (u v : V) :
    transitionEdge f u v ↔ f v = u := Iff.rfl

/-- Predicate stating that `v` lies on a simple directed cycle of positive length `k` in the
transition digraph of `f`. -/
def IsDirectedCycleAt (f : Module.End K V) (v : V) (k : ℕ) : Prop :=
  0 < k ∧ (f ^ k) v = v ∧ ∀ i j : Fin k, (f ^ i.val) v = (f ^ j.val) v → i = j

/-- Definitional expansion of `Dynamics.IsDirectedCycleAt`. -/
theorem isDirectedCycleAt_def (f : Module.End K V) (v : V) (k : ℕ) :
    IsDirectedCycleAt f v k =
      (0 < k ∧ (f ^ k) v = v ∧ ∀ i j : Fin k, (f ^ i.val) v = (f ^ j.val) v → i = j) := rfl

/-- Membership of `v` in the union of all simple directed cycles of the transition digraph of
`f`. -/
def InTransitionCycle (f : Module.End K V) (v : V) : Prop :=
  ∃ k : ℕ, IsDirectedCycleAt f v k

/-- Definitional expansion of `Dynamics.InTransitionCycle`. -/
theorem inTransitionCycle_def (f : Module.End K V) (v : V) :
    InTransitionCycle f v = ∃ k : ℕ, IsDirectedCycleAt f v k := rfl

private lemma pow_sub_eq_of_pow_eq {f : Module.End K V} {v : V} {m a b : ℕ}
    (hm : (f ^ m) v = v) (hbm : b ≤ m) (hab : (f ^ a) v = (f ^ b) v) :
    (f ^ (m - b + a)) v = v := by
  have hsum : (m - b) + b = m := Nat.sub_add_cancel hbm
  calc (f ^ (m - b + a)) v
      = (f ^ (m - b)) ((f ^ a) v) := by rw [pow_add, mul_apply_eq_comp]
    _ = (f ^ (m - b)) ((f ^ b) v) := by rw [hab]
    _ = (f ^ ((m - b) + b)) v := by rw [← mul_apply_eq_comp, ← pow_add]
    _ = v := by rw [hsum, hm]

/-- A state `v` lies on a simple directed cycle of `f` if and only if `(f ^ k) v = v` for some
positive integer `k`. -/
@[simp, grind =]
theorem inTransitionCycle_iff_exists_pow_eq (f : Module.End K V) (v : V) :
    InTransitionCycle f v ↔ ∃ k : ℕ, 0 < k ∧ (f ^ k) v = v := by
  classical
  refine ⟨fun ⟨k, hk, hpow, _⟩ ↦ ⟨k, hk, hpow⟩, fun hex ↦ ?_⟩
  let m := Nat.find hex
  have hm : 0 < m ∧ (f ^ m) v = v := Nat.find_spec hex
  refine ⟨m, hm.1, hm.2, fun i j hij ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact Nat.find_min hex (by omega)
      ⟨by omega, pow_sub_eq_of_pow_eq hm.2 (Nat.le_of_lt j.isLt) hij⟩
  · exact Nat.find_min hex (by omega)
      ⟨by omega, pow_sub_eq_of_pow_eq hm.2 (Nat.le_of_lt i.isLt) hij.symm⟩

/-- Every cycle vertex of `f` lies in `LinearMap.range (f ^ N)` for every `N : ℕ`. -/
theorem inTransitionCycle_mem_range_pow {f : Module.End K V} {v : V}
    (hv : InTransitionCycle f v) (N : ℕ) :
    v ∈ LinearMap.range (f ^ N) := by
  obtain ⟨k, hk, hpow⟩ := (inTransitionCycle_iff_exists_pow_eq f v).mp hv
  have hiter : ∀ m : ℕ, (f ^ (m * k)) v = v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, add_comm, pow_add, mul_apply_eq_comp, ih, hpow]
  have hle : N ≤ N * k := Nat.le_mul_of_pos_right N hk
  refine ⟨(f ^ (N * k - N)) v, ?_⟩
  rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_cancel' hle, hiter N]

end Semiring

section CommSemiring

variable {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]

/-- Over a commutative semiring, `0` lies in `Dynamics.InTransitionCycle f`. -/
theorem inTransitionCycle_zero (f : Module.End K V) : InTransitionCycle f 0 :=
  (inTransitionCycle_iff_exists_pow_eq f 0).mpr ⟨1, Nat.one_pos, by simp⟩

/-- Over a commutative semiring, `Dynamics.InTransitionCycle f` is closed under addition. -/
theorem inTransitionCycle_add {f : Module.End K V} {u v : V}
    (hu : InTransitionCycle f u) (hv : InTransitionCycle f v) :
    InTransitionCycle f (u + v) := by
  obtain ⟨a, ha, hau⟩ := (inTransitionCycle_iff_exists_pow_eq f u).mp hu
  obtain ⟨b, hb, hbv⟩ := (inTransitionCycle_iff_exists_pow_eq f v).mp hv
  have hiter : ∀ (g : Module.End K V) (x : V) (c : ℕ),
      (g ^ c) x = x → ∀ m : ℕ, (g ^ (m * c)) x = x := by
    intro g x c hgx m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, add_comm, pow_add, mul_apply_eq_comp, ih, hgx]
  refine (inTransitionCycle_iff_exists_pow_eq f (u + v)).mpr ⟨a * b, Nat.mul_pos ha hb, ?_⟩
  rw [map_add, show a * b = b * a from mul_comm a b, hiter f u a hau b,
    show b * a = a * b from mul_comm b a, hiter f v b hbv a]

/-- Over a commutative semiring, `Dynamics.InTransitionCycle f` is closed under scalar
multiplication. -/
theorem inTransitionCycle_smul {f : Module.End K V} (c : K) {v : V}
    (hv : InTransitionCycle f v) :
    InTransitionCycle f (c • v) := by
  obtain ⟨k, hk, hkv⟩ := (inTransitionCycle_iff_exists_pow_eq f v).mp hv
  exact (inTransitionCycle_iff_exists_pow_eq f (c • v)).mpr ⟨k, hk, by rw [map_smul, hkv]⟩

end CommSemiring

end Dynamics

namespace Matrix

section TransitionEdge

variable {n K : Type*} [Fintype n] [CommSemiring K]

/-- Directed edge relation of the transition digraph $\mathcal{G}_A$ for a matrix $A \in M_n(K)$:
there is a directed edge $(u, v)$ if and only if $A v = u$. -/
def transitionEdge (A : Matrix n n K) (u v : n → K) : Prop :=
  A *ᵥ v = u

/-- Definitional expansion of `Matrix.transitionEdge`. -/
theorem transitionEdge_def (A : Matrix n n K) (u v : n → K) :
    transitionEdge A u v = (A *ᵥ v = u) := rfl

/-- Evaluation of `Matrix.transitionEdge`. -/
@[simp, grind =]
theorem transitionEdge_iff (A : Matrix n n K) (u v : n → K) :
    transitionEdge A u v ↔ A *ᵥ v = u := Iff.rfl

end TransitionEdge

section CommSemiring

variable {n K : Type*} [Fintype n] [CommSemiring K]

/-- Membership of `v : n → K` in the cycle set $\mathbb{C}_A$ of the matrix transition digraph
$\mathcal{G}_A$. -/
def InTransitionCycle (A : Matrix n n K) (v : n → K) : Prop :=
  Dynamics.InTransitionCycle A.mulVecLin v

/-- Definitional expansion of `Matrix.InTransitionCycle`. -/
theorem inTransitionCycle_def (A : Matrix n n K) (v : n → K) :
    InTransitionCycle A v = Dynamics.InTransitionCycle A.mulVecLin v := rfl

private lemma mulVecLin_pow_apply [DecidableEq n] (A : Matrix n n K) (k : ℕ) (v : n → K) :
    (A.mulVecLin ^ k) v = (A ^ k) *ᵥ v := by
  rw [← Matrix.mulVecLin_pow, Matrix.mulVecLin_apply]

/-- A state vector `v : n → K` lies in $\mathbb{C}_A$ if and only if `(A ^ k) *ᵥ v = v` for some
positive integer `k`. -/
@[simp, grind =]
theorem inTransitionCycle_iff_exists_pow_eq [DecidableEq n] (A : Matrix n n K) (v : n → K) :
    InTransitionCycle A v ↔ ∃ k : ℕ, 0 < k ∧ (A ^ k) *ᵥ v = v := by
  rw [inTransitionCycle_def, Dynamics.inTransitionCycle_iff_exists_pow_eq]
  simp_rw [mulVecLin_pow_apply]

end CommSemiring

end Matrix

/-! ### 2. Fitting range stabilization and Toledo's cycle-subspace dimension formula -/

namespace Module.End

section CycleSubmoduleBasic

variable {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]

/-- The stable cycle submodule $\mathbb{C}_f = \mathrm{range}(f^{\dim_K V})$ of an endomorphism
`f` on a vector space `V`. -/
noncomputable def cycleSubmodule (f : End K V) : Submodule K V :=
  LinearMap.range (f ^ Module.finrank K V)

/-- Definitional expansion of `Module.End.cycleSubmodule`. -/
theorem cycleSubmodule_def (f : End K V) :
    cycleSubmodule f = LinearMap.range (f ^ Module.finrank K V) := rfl

/-- Characterization of membership in `Module.End.cycleSubmodule`. -/
@[simp, grind =]
theorem mem_cycleSubmodule_iff (f : End K V) (v : V) :
    v ∈ cycleSubmodule f ↔ v ∈ LinearMap.range (f ^ Module.finrank K V) := Iff.rfl

/-- `Module.End.cycleSubmodule f` is `f`-invariant. -/
theorem mapsTo_cycleSubmodule (f : End K V) :
    ∀ v ∈ cycleSubmodule f, f v ∈ cycleSubmodule f :=
  f.mapsTo_range_pow (Module.finrank K V)

/-- Every trajectory under `f` enters `Module.End.cycleSubmodule f` in `Module.finrank K V`
steps. -/
theorem pow_finrank_mem_cycleSubmodule (f : End K V) (v : V) :
    (f ^ Module.finrank K V) v ∈ cycleSubmodule f :=
  LinearMap.mem_range_self _ v

/-- Every trajectory under `f` remains in `Module.End.cycleSubmodule f` for all steps
`t ≥ Module.finrank K V`. -/
theorem pow_mem_cycleSubmodule_of_le (f : End K V) (v : V) {t : ℕ}
    (ht : Module.finrank K V ≤ t) :
    (f ^ t) v ∈ cycleSubmodule f := by
  have hadd : ∀ k : ℕ, (f ^ (Module.finrank K V + k)) v ∈ cycleSubmodule f := by
    intro k
    induction k with
    | zero => simp [pow_finrank_mem_cycleSubmodule f v]
    | succ k ih =>
      rw [← add_assoc, pow_succ', mul_apply_eq_comp]
      exact mapsTo_cycleSubmodule f _ ih
  simpa [Nat.add_sub_cancel' ht] using hadd (t - Module.finrank K V)

end CycleSubmoduleBasic

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For an endomorphism `f` of a finite-dimensional vector space `V`, the descending chain of
ranges `LinearMap.range (f ^ k)` stabilizes at `k = Module.finrank K V`. -/
theorem range_pow_finrank_succ (f : End K V) :
    LinearMap.range (f ^ (Module.finrank K V + 1)) =
      LinearMap.range (f ^ Module.finrank K V) := by
  set N := Module.finrank K V
  have hantitone : ∀ k : ℕ, LinearMap.range (f ^ (k + 1)) ≤ LinearMap.range (f ^ k) := by
    intro k y ⟨x, hx⟩
    rw [pow_add, pow_one, mul_apply_eq_comp] at hx
    exact ⟨f x, hx⟩
  by_contra hne
  have hlt_all : ∀ k ≤ N,
      Module.finrank K (LinearMap.range (f ^ (k + 1))) <
        Module.finrank K (LinearMap.range (f ^ k)) := by
    intro k hk
    have hneq : LinearMap.range (f ^ (k + 1)) ≠ LinearMap.range (f ^ k) := by
      intro heq
      have hadd := LinearMap.range_pow_add_eq_of_range_pow_succ_eq heq (N - k)
      have hadd1 := LinearMap.range_pow_add_eq_of_range_pow_succ_eq heq (N - k + 1)
      rw [Nat.add_sub_cancel' hk] at hadd
      have hidx : k + (N - k + 1) = N + 1 := by omega
      rw [hidx] at hadd1
      exact hne (hadd1.trans hadd.symm)
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hantitone k) hneq)
  have hbound : ∀ k ≤ N + 1,
      Module.finrank K (LinearMap.range (f ^ k)) + k ≤ N := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [N, Submodule.finrank_le]
    | succ k ih =>
      intro hk
      have hkN : k ≤ N := by omega
      have h1 := ih (by omega)
      have h2 := hlt_all k hkN
      omega
  have hcontra := hbound (N + 1) le_rfl
  omega

/-- For an endomorphism `f` of a finite-dimensional vector space `V`, the ascending chain of
kernels `LinearMap.ker (f ^ k)` stabilizes at `k = Module.finrank K V`. -/
theorem ker_pow_finrank_succ (f : End K V) :
    LinearMap.ker (f ^ (Module.finrank K V + 1)) =
      LinearMap.ker (f ^ Module.finrank K V) := by
  set N := Module.finrank K V
  have hle : LinearMap.ker (f ^ N) ≤ LinearMap.ker (f ^ (N + 1)) := by
    intro x hx
    rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]
  have hrk1 := LinearMap.finrank_range_add_finrank_ker (f ^ (N + 1))
  have hrk0 := LinearMap.finrank_range_add_finrank_ker (f ^ N)
  rw [range_pow_finrank_succ f] at hrk1
  have hfin : Module.finrank K (LinearMap.ker (f ^ (N + 1))) =
      Module.finrank K (LinearMap.ker (f ^ N)) := by linarith
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin.symm).symm

private lemma ker_pow_add_eq_of_ker_pow_succ_eq {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] {f : Module.End R M} {n : ℕ}
    (h : LinearMap.ker (f ^ (n + 1)) = LinearMap.ker (f ^ n)) (m : ℕ) :
    LinearMap.ker (f ^ (n + m)) = LinearMap.ker (f ^ n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x
    have h1 : (f ^ (n + (m + 1))) x = (f ^ (n + m)) (f x) := by
      rw [← add_assoc, pow_add, pow_one, mul_apply_eq_comp]
    have h2 : (f ^ (n + 1)) x = (f ^ n) (f x) := by
      rw [pow_add, pow_one, mul_apply_eq_comp]
    rw [LinearMap.mem_ker, h1, ← LinearMap.mem_ker, ih, LinearMap.mem_ker, ← h2,
      ← LinearMap.mem_ker, h]

/-- **Fitting Splitting at `Module.finrank K V`**: `ker (f ^ dim V)` and `range (f ^ dim V)` are
complementary `f`-invariant submodules of `V`. -/
theorem isCompl_ker_range_pow_finrank (f : End K V) :
    IsCompl (LinearMap.ker (f ^ Module.finrank K V))
      (LinearMap.range (f ^ Module.finrank K V)) := by
  set N := Module.finrank K V
  refine ⟨?_, LinearMap.codisjoint_ker_pow_range_pow_of_range_pow_succ_eq
    (range_pow_finrank_succ f)⟩
  rw [disjoint_iff]
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range, Submodule.mem_bot]
  refine ⟨fun ⟨hxk, y, hy⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨map_zero _, 0, map_zero _⟩⟩
  have hy2 : y ∈ LinearMap.ker (f ^ (N + N)) := by
    rw [LinearMap.mem_ker, pow_add, mul_apply_eq_comp, hy, hxk]
  rw [ker_pow_add_eq_of_ker_pow_succ_eq (ker_pow_finrank_succ f) N, LinearMap.mem_ker] at hy2
  rw [← hy, hy2]

/-- Over any finite field `K`, membership in `Module.End.cycleSubmodule f` coincides with
belonging to a simple directed cycle of the transition digraph of `f`. -/
theorem mem_cycleSubmodule_iff_inTransitionCycle [Finite K] (f : End K V) (v : V) :
    v ∈ cycleSubmodule f ↔ Dynamics.InTransitionCycle f v := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ Dynamics.inTransitionCycle_mem_range_pow hv (Module.finrank K V)⟩
  have hbij : Function.Bijective (f.restrict (mapsTo_cycleSubmodule f)) :=
    LinearMap.bijective_restrict_range_pow_of_stable f (Module.finrank K V)
      (ker_pow_finrank_succ f) (range_pow_finrank_succ f) (mapsTo_cycleSubmodule f)
  let σ : Equiv.Perm (cycleSubmodule f) :=
    Equiv.ofBijective (f.restrict (mapsTo_cycleSubmodule f)) hbij
  have hfinV : Finite V := Module.finite_of_finite K
  have hfinW : Finite (cycleSubmodule f) := Subtype.finite
  have hk_pos : 0 < orderOf σ := orderOf_pos σ
  have hk_pow : (σ ^ orderOf σ) ⟨v, hv⟩ = ⟨v, hv⟩ := by
    rw [pow_orderOf_eq_one σ, Equiv.Perm.one_apply]
  have hpow_coe : ∀ m : ℕ, ((σ ^ m) ⟨v, hv⟩ : V) = (f ^ m) v := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', mul_apply_eq_comp]
      change f (((σ ^ m) ⟨v, hv⟩ : cycleSubmodule f) : V) = f ((f ^ m) v)
      rw [ih]
  have hval : ((σ ^ orderOf σ) ⟨v, hv⟩ : V) = v := congrArg Subtype.val hk_pow
  rw [hpow_coe] at hval
  exact (Dynamics.inTransitionCycle_iff_exists_pow_eq f v).mpr ⟨orderOf σ, hk_pos, hval⟩

omit V in
private lemma charpoly_eval_zero_ne_zero_of_bijective {W : Type*} [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (g : End K W) (hg : Function.Bijective g) :
    g.charpoly.eval 0 ≠ 0 := by
  intro h0
  have hmin0 : (minpoly K g).eval 0 = 0 := by
    obtain ⟨q, hq⟩ := LinearMap.charpoly_dvd_minpoly_pow g
    have hpow : (minpoly K g).eval 0 ^ Module.finrank K W = 0 := by
      rw [← Polynomial.eval_pow, hq, Polynomial.eval_mul, h0, zero_mul]
    exact eq_zero_of_pow_eq_zero hpow
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hmin0
  rw [map_zero, sub_zero] at hq
  have hmon : (minpoly K g).Monic := minpoly.monic (LinearMap.isIntegral g)
  have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hmon.ne_zero)
  have hq_aeval : Polynomial.aeval g q = 0 := by
    ext x
    apply hg.1
    rw [LinearMap.zero_apply]
    have hmin_x := LinearMap.congr_fun (minpoly.aeval K g) x
    simpa [hq, mul_apply_eq_comp] using hmin_x
  have hdeg_le := Polynomial.natDegree_le_of_dvd (minpoly.dvd K g hq_aeval) hq_ne
  have hdeg_mul : (minpoly K g).natDegree = 1 + q.natDegree := by
    rw [hq, Polynomial.natDegree_X_mul hq_ne, add_comm]
  omega

/-- **Toledo's Characteristic Polynomial Factorization**: for every endomorphism `f` of a
finite-dimensional vector space `V`,
`f.charpoly = X ^ (dim V - dim (cycleSubmodule f)) * (f|_{cycleSubmodule f}).charpoly`,
where the second factor is monic of degree `dim (cycleSubmodule f)` and does not vanish at `0`. -/
theorem charpoly_eq_X_pow_mul_cycleRestrict_charpoly (f : End K V) :
    f.charpoly =
      Polynomial.X ^ (Module.finrank K V - Module.finrank K (cycleSubmodule f)) *
        (f.restrict (mapsTo_cycleSubmodule f)).charpoly := by
  set W₀ := LinearMap.ker (f ^ Module.finrank K V)
  set W₁ := cycleSubmodule f
  have hW₀ : ∀ x ∈ W₀, f x ∈ W₀ := f.mapsTo_ker_pow (Module.finrank K V)
  have hcompl : IsCompl W₀ W₁ := f.isCompl_ker_range_pow_finrank
  let e : (V ⧸ W₀) ≃ₗ[K] W₁ := W₀.quotientEquivOfIsCompl W₁ hcompl
  have hconj : e.conj (W₀.mapQ W₀ f hW₀) = f.restrict (mapsTo_cycleSubmodule f) := by
    ext ⟨y, hy⟩
    change ((e ((W₀.mapQ W₀ f hW₀) (e.symm ⟨y, hy⟩)) : W₁) : V) = f y
    rw [Submodule.quotientEquivOfIsCompl_symm_apply, Submodule.mapQ_apply]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨f y, mapsTo_cycleSubmodule f y hy⟩)
  have hnil : IsNilpotent (f.restrict hW₀) :=
    ⟨Module.finrank K V, LinearMap.pow_restrict_ker_pow_eq_zero f (Module.finrank K V) hW₀⟩
  have hchar₀ : (f.restrict hW₀).charpoly = Polynomial.X ^ Module.finrank K W₀ :=
    LinearMap.charpoly_eq_X_pow_finrank_of_isNilpotent hnil
  have hchar₁ :
      (W₀.mapQ W₀ f hW₀).charpoly = (f.restrict (mapsTo_cycleSubmodule f)).charpoly := by
    rw [← hconj, LinearEquiv.charpoly_conj]
  have hdim_sum : Module.finrank K W₀ + Module.finrank K W₁ = Module.finrank K V :=
    Submodule.finrank_add_eq_of_isCompl hcompl
  have hdim_sub : Module.finrank K W₀ = Module.finrank K V - Module.finrank K W₁ := by omega
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W₀ f hW₀, hchar₀, hchar₁, hdim_sub]

/-- **Toledo's Cycle-Subspace Dimension Formula**: if `P_f(λ) = λ ^ k * g(λ)` with `g(0) ≠ 0`,
then `dim_K (cycleSubmodule f) = deg(g)` and `k = dim_K V - dim_K (cycleSubmodule f)`. -/
theorem finrank_cycleSubmodule_eq_natDegree (f : End K V) {k : ℕ} {g : K[X]}
    (hchar : f.charpoly = Polynomial.X ^ k * g) (hg0 : g.eval 0 ≠ 0) :
    Module.finrank K (cycleSubmodule f) = g.natDegree ∧
      k = Module.finrank K V - Module.finrank K (cycleSubmodule f) := by
  let p := (f.restrict (mapsTo_cycleSubmodule f)).charpoly
  set m := Module.finrank K V - Module.finrank K (cycleSubmodule f)
  have hbij : Function.Bijective (f.restrict (mapsTo_cycleSubmodule f)) :=
    LinearMap.bijective_restrict_range_pow_of_stable f (Module.finrank K V)
      (ker_pow_finrank_succ f) (range_pow_finrank_succ f) (mapsTo_cycleSubmodule f)
  have hp0 : p.eval 0 ≠ 0 := charpoly_eval_zero_ne_zero_of_bijective _ hbij
  have hp_ne : p ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  have hg_ne : g ≠ 0 := fun h ↦ hg0 (by simp [h])
  have heq : Polynomial.X ^ k * g = Polynomial.X ^ m * p :=
    hchar.symm.trans (charpoly_eq_X_pow_mul_cycleRestrict_charpoly f)
  have hk_eq : k = m := by
    have hmult := congrArg (Polynomial.rootMultiplicity 0) heq
    have hg_rm : Polynomial.rootMultiplicity 0 g = 0 := by
      rw [Polynomial.rootMultiplicity_eq_zero_iff]
      tauto
    have hp_rm : Polynomial.rootMultiplicity 0 p = 0 := by
      rw [Polynomial.rootMultiplicity_eq_zero_iff]
      tauto
    have hXk : (Polynomial.X : K[X]) ^ k ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
    have hXm : (Polynomial.X : K[X]) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
    have hrm_Xk : Polynomial.rootMultiplicity (0 : K) (Polynomial.X ^ k) = k := by
      simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) k
    have hrm_Xm : Polynomial.rootMultiplicity (0 : K) (Polynomial.X ^ m) = m := by
      simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : K) m
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hXk hg_ne),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hXm hp_ne),
      hrm_Xk, hrm_Xm, hg_rm, hp_rm, add_zero, add_zero] at hmult
    exact hmult
  have hg_eq_p : g = p := by
    rw [hk_eq] at heq
    exact mul_left_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero) heq
  refine ⟨?_, hk_eq⟩
  rw [hg_eq_p]
  exact (LinearMap.charpoly_natDegree _).symm

end Field

end Module.End

namespace Matrix

section Field

variable {n K : Type*} [Fintype n] [Field K]

/-- The cycle submodule $\mathbb{C}_A$ of a square matrix $A \in M_n(K)$. -/
noncomputable def cycleSubmodule (A : Matrix n n K) : Submodule K (n → K) :=
  Module.End.cycleSubmodule A.mulVecLin

/-- Definitional expansion of `Matrix.cycleSubmodule`. -/
theorem cycleSubmodule_def (A : Matrix n n K) :
    cycleSubmodule A = Module.End.cycleSubmodule A.mulVecLin := rfl

private lemma mulVecLin_pow_mulVec [DecidableEq n] (A : Matrix n n K) (k : ℕ) (v : n → K) :
    (A.mulVecLin ^ k) v = (A ^ k) *ᵥ v := by
  rw [← Matrix.mulVecLin_pow, Matrix.mulVecLin_apply]

/-- Characterization of membership in `Matrix.cycleSubmodule A`. -/
@[simp, grind =]
theorem mem_cycleSubmodule_iff [DecidableEq n] (A : Matrix n n K) (v : n → K) :
    v ∈ cycleSubmodule A ↔ v ∈ LinearMap.range (A ^ Fintype.card n).mulVecLin := by
  rw [cycleSubmodule_def, Module.End.mem_cycleSubmodule_iff, Module.finrank_pi,
    ← Matrix.mulVecLin_pow]

/-- Every trajectory $w(t) = A^t w_0$ enters `Matrix.cycleSubmodule A` in at most
`Fintype.card n` steps. -/
theorem pow_card_mem_cycleSubmodule [DecidableEq n] (A : Matrix n n K) (w₀ : n → K) :
    (A ^ Fintype.card n) *ᵥ w₀ ∈ cycleSubmodule A := by
  rw [cycleSubmodule_def, ← Module.finrank_pi (R := K) (ι := n), ← mulVecLin_pow_mulVec]
  exact Module.End.pow_finrank_mem_cycleSubmodule A.mulVecLin w₀

/-- Every trajectory $w(t) = A^t w_0$ stays in `Matrix.cycleSubmodule A` for all
`t ≥ Fintype.card n`. -/
theorem pow_mem_cycleSubmodule_of_le [DecidableEq n] (A : Matrix n n K) (w₀ : n → K) {t : ℕ}
    (ht : Fintype.card n ≤ t) :
    (A ^ t) *ᵥ w₀ ∈ cycleSubmodule A := by
  rw [cycleSubmodule_def, ← mulVecLin_pow_mulVec]
  exact Module.End.pow_mem_cycleSubmodule_of_le A.mulVecLin w₀
    (by simpa [Module.finrank_pi] using ht)

/-- Over any finite field `K`, membership in `Matrix.cycleSubmodule A` coincides with
`Matrix.InTransitionCycle A v`. -/
theorem mem_cycleSubmodule_iff_inTransitionCycle [Finite K] (A : Matrix n n K) (v : n → K) :
    v ∈ cycleSubmodule A ↔ InTransitionCycle A v := by
  rw [cycleSubmodule_def]
  exact Module.End.mem_cycleSubmodule_iff_inTransitionCycle A.mulVecLin v

/-- **Toledo's Cycle-Subspace Dimension Formula for Matrices**: if
$P_A(\lambda) = \lambda^k f_A(\lambda)$ with $f_A(0) \ne 0$, then
$\dim_K(\mathbb{C}_A) = \deg(f_A)$ and $k = |n| - \dim_K(\mathbb{C}_A)$. -/
theorem finrank_cycleSubmodule_eq_natDegree [DecidableEq n] (A : Matrix n n K)
    {k : ℕ} {fA : K[X]} (hchar : A.charpoly = Polynomial.X ^ k * fA) (hfA0 : fA.eval 0 ≠ 0) :
    Module.finrank K (cycleSubmodule A) = fA.natDegree ∧
      k = Fintype.card n - Module.finrank K (cycleSubmodule A) := by
  rw [cycleSubmodule_def]
  simpa [Matrix.charpoly_mulVecLin, Module.finrank_pi] using
    Module.End.finrank_cycleSubmodule_eq_natDegree A.mulVecLin
      (by simpa [Matrix.charpoly_mulVecLin] using hchar) hfA0

end Field

end Matrix

/-! ### 3. Nilpotent termination and eventually constant trajectories -/

/-- In any monoid with zero, `IsNilpotent x` is equivalent to the existence of a positive integer
`k > 0` with `x ^ k = 0`. -/
theorem isNilpotent_iff_exists_pos_pow_eq_zero {R : Type*} [MonoidWithZero R] (x : R) :
    IsNilpotent x ↔ ∃ k : ℕ, 0 < k ∧ x ^ k = 0 := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  cases k with
  | zero =>
    refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one, ← one_mul x, ← pow_zero x, hk, zero_mul]
  | succ k => exact ⟨k + 1, Nat.succ_pos k, hk⟩

namespace Module.End

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Three-way characterization of nilpotent endomorphisms over any field `K`:
1. every trajectory `(f ^ t) v` terminates at `0`;
2. `f.charpoly = X ^ Module.finrank K V`;
3. `IsNilpotent f`. -/
theorem nilpotent_tfae (f : End K V) : List.TFAE
    [∀ v : V, ∃ T : ℕ, ∀ t ≥ T, (f ^ t) v = 0,
     f.charpoly = Polynomial.X ^ Module.finrank K V,
     IsNilpotent f] := by
  tfae_have 1 → 3 := fun hzero ↦ by
    let b := Module.Free.chooseBasis K V
    choose T hT using fun i ↦ hzero (b i)
    let T₀ := Finset.univ.sup T
    refine ⟨T₀, b.ext fun i ↦ ?_⟩
    rw [LinearMap.zero_apply]
    exact hT i T₀ (Finset.le_sup (Finset.mem_univ i))
  tfae_have 3 → 2 := fun hnil ↦
    LinearMap.charpoly_eq_X_pow_finrank_of_isNilpotent hnil
  tfae_have 2 → 1 := fun hchar v ↦ by
    have hpow : f ^ Module.finrank K V = 0 := by
      simpa [hchar] using LinearMap.aeval_self_charpoly f
    refine ⟨Module.finrank K V, fun t ht ↦ ?_⟩
    rw [← Nat.add_sub_cancel' ht, pow_add, mul_apply_eq_comp,
      show (f ^ Module.finrank K V) ((f ^ (t - Module.finrank K V)) v) = 0 by simp [hpow]]
  tfae_finish

omit V in
private lemma monic_dvd_X_pow_mul_X_sub_one_classify {m : K[X]}
    (hm_mon : m.Monic) {T N : ℕ} (hm_deg : m.natDegree ≤ N)
    (hdvd : m ∣ Polynomial.X ^ T * (Polynomial.X - 1)) :
    m ∣ Polynomial.X ^ N * (Polynomial.X - 1) ∧
      ((∃ k ≤ N, m = Polynomial.X ^ k) ∨
        ∃ s < N, m = Polynomial.X ^ s * (Polynomial.X - 1)) := by
  set k := Polynomial.rootMultiplicity 0 m
  obtain ⟨q, hmq, hq_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd m hm_mon.ne_zero 0
  simp only [map_zero, sub_zero] at hmq hq_ndvd
  have hq_mon : q.Monic :=
    (Polynomial.monic_X_pow k).of_mul_monic_left (hmq ▸ hm_mon)
  have hcop : IsCoprime q (Polynomial.X ^ T) :=
    (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hq_ndvd).symm.pow_right
  have hq_dvd_sub : q ∣ Polynomial.X - 1 :=
    hcop.dvd_of_dvd_mul_left ((dvd_mul_left q (Polynomial.X ^ k)).trans (hmq ▸ hdvd))
  obtain ⟨r, hr⟩ := hq_dvd_sub
  rcases (irreducible_iff.mp (Polynomial.irreducible_X_sub_C (1 : K))).2 hr with
      hunit | hunit_r
  · have hq1 : q = 1 := hq_mon.eq_one_of_isUnit hunit
    have hm_eq : m = Polynomial.X ^ k := by rw [hmq, hq1, mul_one]
    have hk_le : k ≤ N := by simpa [hm_eq] using hm_deg
    refine ⟨?_, Or.inl ⟨k, hk_le, hm_eq⟩⟩
    rw [hm_eq]
    exact (pow_dvd_pow Polynomial.X hk_le).trans (dvd_mul_right _ _)
  · have hsub_mon : (Polynomial.X - 1 : K[X]).Monic := Polynomial.monic_X_sub_C 1
    have hassoc : Associated q (Polynomial.X - 1) := ⟨hunit_r.unit, hr.symm⟩
    have hq_eq : q = Polynomial.X - 1 :=
      Polynomial.eq_of_monic_of_associated hq_mon hsub_mon hassoc
    have hm_eq : m = Polynomial.X ^ k * (Polynomial.X - 1) := by rw [hmq, hq_eq]
    have hdeg_eq : m.natDegree = k + 1 := by
      have hsub_deg : (Polynomial.X - 1 : K[X]).natDegree = 1 := by compute_degree!
      rw [hm_eq, (Polynomial.monic_X_pow k).natDegree_mul hsub_mon,
        Polynomial.natDegree_X_pow, hsub_deg]
    have hk_lt : k < N := by omega
    refine ⟨?_, Or.inr ⟨k, hk_lt, hm_eq⟩⟩
    rw [hm_eq]
    exact mul_dvd_mul_right (pow_dvd_pow Polynomial.X hk_lt.le) _

private lemma minpoly_dvd_X_pow_mul_X_sub_one_of_eventually_const (f : End K V)
    (hconst : ∀ v : V, ∃ α : V, ∃ T : ℕ, ∀ t ≥ T, (f ^ t) v = α) :
    minpoly K f ∣ Polynomial.X ^ Module.finrank K V * (Polynomial.X - 1) ∧
      (IsNilpotent f ∨
        ∃ s < Module.finrank K V, minpoly K f = Polynomial.X ^ s * (Polynomial.X - 1)) := by
  let b := Module.Free.chooseBasis K V
  choose α T hT using fun i ↦ hconst (b i)
  let T₀ := Finset.univ.sup T
  have haeval :
      Polynomial.aeval f (Polynomial.X ^ T₀ * (Polynomial.X - 1 : K[X])) = 0 := by
    refine b.ext fun i ↦ ?_
    have hi₀ : T i ≤ T₀ := Finset.le_sup (Finset.mem_univ i)
    have hi₁ : T i ≤ T₀ + 1 := Nat.le_succ_of_le hi₀
    have hsub : Polynomial.aeval f (Polynomial.X - 1 : K[X]) = f - 1 := by simp
    rw [map_mul, map_pow, Polynomial.aeval_X, hsub, mul_apply_eq_comp,
      LinearMap.sub_apply, one_apply_eq_self, map_sub, ← mul_apply_eq_comp, ← pow_succ,
      hT i (T₀ + 1) hi₁, hT i T₀ hi₀, sub_self, LinearMap.zero_apply]
  have hdvdT : minpoly K f ∣ Polynomial.X ^ T₀ * (Polynomial.X - 1) :=
    minpoly.dvd K f haeval
  have hdeg : (minpoly K f).natDegree ≤ Module.finrank K V := by
    simpa [LinearMap.charpoly_natDegree] using
      Polynomial.natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly f)
        (LinearMap.charpoly_monic f).ne_zero
  obtain ⟨hdvdN, hclass⟩ := monic_dvd_X_pow_mul_X_sub_one_classify
    (minpoly.monic (LinearMap.isIntegral f)) hdeg hdvdT
  refine ⟨hdvdN, ?_⟩
  rcases hclass with ⟨k, _, hk_eq⟩ | hs
  · refine Or.inl ⟨k, ?_⟩
    simpa [hk_eq] using minpoly.aeval K f
  · exact Or.inr hs

/-- Every trajectory `(f ^ t) v` on a finite-dimensional space `V` terminates at a constant
vector if and only if `minpoly K f ∣ X ^ Module.finrank K V * (X - 1)`. -/
theorem eventually_const_trajectory_iff_minpoly_dvd (f : End K V) :
    (∀ v : V, ∃ α : V, ∃ T : ℕ, ∀ t ≥ T, (f ^ t) v = α) ↔
      minpoly K f ∣ Polynomial.X ^ Module.finrank K V * (Polynomial.X - 1) := by
  refine ⟨fun hconst ↦ (minpoly_dvd_X_pow_mul_X_sub_one_of_eventually_const f hconst).1,
    fun hdvd v ↦ ?_⟩
  set N := Module.finrank K V
  have haeval :
      Polynomial.aeval f (Polynomial.X ^ N * (Polynomial.X - 1 : K[X])) = 0 :=
    Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval K f)
  have hsucc : f ^ (N + 1) = f ^ N := by
    have hsub : Polynomial.aeval f (Polynomial.X - 1 : K[X]) = f - 1 := by simp
    rw [map_mul, map_pow, Polynomial.aeval_X, hsub, mul_sub, mul_one, ← pow_succ, sub_eq_zero]
      at haeval
    exact haeval
  have hge : ∀ t ≥ N, f ^ t = f ^ N := by
    intro t ht
    rw [← Nat.add_sub_cancel' ht]
    induction (t - N) with
    | zero => simp
    | succ m ih => rw [← add_assoc, pow_succ, ih, ← pow_succ, hsucc]
  exact ⟨(f ^ N) v, N, fun t ht ↦ by rw [hge t ht]⟩

/-- Every trajectory `(f ^ t) v` on a finite-dimensional space `V` terminates at a constant
vector if and only if `IsNilpotent f` or `minpoly K f = X ^ s * (X - 1)` for some
`s < Module.finrank K V`. -/
theorem eventually_const_trajectory_iff_isNilpotent_or_minpoly_eq (f : End K V) :
    (∀ v : V, ∃ α : V, ∃ T : ℕ, ∀ t ≥ T, (f ^ t) v = α) ↔
      IsNilpotent f ∨
        ∃ s < Module.finrank K V, minpoly K f = Polynomial.X ^ s * (Polynomial.X - 1) := by
  refine ⟨fun hconst ↦ (minpoly_dvd_X_pow_mul_X_sub_one_of_eventually_const f hconst).2,
    fun h ↦ (eventually_const_trajectory_iff_minpoly_dvd f).mpr ?_⟩
  rcases h with ⟨k, hk⟩ | ⟨s, hs, hmin⟩
  · have hdvd : minpoly K f ∣ Polynomial.X ^ Module.finrank K V := by
      have hchar : f.charpoly = Polynomial.X ^ Module.finrank K V :=
        LinearMap.charpoly_eq_X_pow_finrank_of_isNilpotent ⟨k, hk⟩
      exact hchar ▸ LinearMap.minpoly_dvd_charpoly f
    exact hdvd.trans (dvd_mul_right _ _)
  · rw [hmin]
    exact mul_dvd_mul_right (pow_dvd_pow Polynomial.X hs.le) _

/-- When `f` is not nilpotent, every trajectory `(f ^ t) v` terminates at a constant vector if and
only if `minpoly K f = X ^ s * (X - 1)` for some `s ≤ Module.finrank K V - 1`. -/
theorem eventually_const_trajectory_iff_of_not_isNilpotent (f : End K V)
    (hf : ¬ IsNilpotent f) :
    (∀ v : V, ∃ α : V, ∃ T : ℕ, ∀ t ≥ T, (f ^ t) v = α) ↔
      ∃ s ≤ Module.finrank K V - 1, minpoly K f = Polynomial.X ^ s * (Polynomial.X - 1) := by
  rw [eventually_const_trajectory_iff_isNilpotent_or_minpoly_eq, or_iff_right hf]
  have hpos : 0 < Module.finrank K V := by
    by_contra h0
    have hzero : Module.finrank K V = 0 := Nat.eq_zero_of_not_pos h0
    have : Subsingleton V := Module.finrank_zero_iff.mp hzero
    exact hf ⟨1, Subsingleton.elim _ _⟩
  refine ⟨fun ⟨s, hs, hmin⟩ ↦ ⟨s, by omega, hmin⟩,
    fun ⟨s, hs, hmin⟩ ↦ ⟨s, by omega, hmin⟩⟩

/-- On an `f`-invariant submodule `W`, every trajectory starting in `W` terminates at a constant
vector in `W` if and only if `minpoly K (f.restrict hW) ∣ X ^ Module.finrank K W * (X - 1)`. -/
theorem eventually_const_on_invtSubmodule_iff (f : End K V) {W : Submodule K V}
    (hW : ∀ v ∈ W, f v ∈ W) :
    (∀ v ∈ W, ∃ α ∈ W, ∃ T : ℕ, ∀ t ≥ T, (f ^ t) v = α) ↔
      minpoly K (f.restrict hW) ∣ Polynomial.X ^ Module.finrank K W * (Polynomial.X - 1) := by
  have hcoe : ∀ (w : W) (t : ℕ), (((f.restrict hW) ^ t) w : V) = (f ^ t) (w : V) := by
    intro w t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.restrict_apply, Subtype.coe_mk, ih,
        pow_succ', mul_apply_eq_comp]
  rw [← eventually_const_trajectory_iff_minpoly_dvd (f.restrict hW)]
  refine ⟨fun h ⟨v, hv⟩ ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨α, hαW, T, hT⟩ := h v hv
    exact ⟨⟨α, hαW⟩, T, fun t ht ↦ Subtype.ext (by simpa [hcoe] using hT t ht)⟩
  · obtain ⟨⟨α, hαW⟩, T, hT⟩ := h ⟨v, hv⟩
    exact ⟨α, hαW, T, fun t ht ↦ by simpa [hcoe] using congrArg Subtype.val (hT t ht)⟩

end Field

end Module.End

namespace Matrix

section Field

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

private lemma isNilpotent_mulVecLin_iff_matrix (A : Matrix n n K) :
    IsNilpotent A.mulVecLin ↔ IsNilpotent A := by
  simp only [IsNilpotent]
  refine exists_congr fun k ↦ ?_
  rw [← Matrix.mulVecLin_pow]
  exact ⟨fun h ↦ Matrix.mulVecLin_injective (h.trans Matrix.mulVecLin_zero.symm),
    fun h ↦ h ▸ Matrix.mulVecLin_zero⟩

/-- Three-way characterization of nilpotent matrices $M \in M_n(K)$ over any field `K`:
1. every trajectory $w(t) = M^t w_0$ terminates at $0$;
2. $P_M(\lambda) = \lambda^{|n|}$;
3. `IsNilpotent M`. -/
theorem nilpotent_tfae (M : Matrix n n K) : List.TFAE
    [∀ w₀ : n → K, ∃ T : ℕ, ∀ t ≥ T, (M ^ t) *ᵥ w₀ = 0,
     M.charpoly = Polynomial.X ^ Fintype.card n,
     IsNilpotent M] := by
  simpa [mulVecLin_pow_mulVec, Matrix.charpoly_mulVecLin, Module.finrank_pi,
    isNilpotent_mulVecLin_iff_matrix] using Module.End.nilpotent_tfae M.mulVecLin

/-- Every trajectory $w(t) = M^t w_0$ terminates at a constant vector if and only if
$\mu_{K, M}(\lambda) \mid \lambda^{|n|}(\lambda - 1)$. -/
theorem eventually_const_trajectory_iff_minpoly_dvd (M : Matrix n n K) :
    (∀ w₀ : n → K, ∃ α : n → K, ∃ T : ℕ, ∀ t ≥ T, (M ^ t) *ᵥ w₀ = α) ↔
      minpoly K M ∣ Polynomial.X ^ Fintype.card n * (Polynomial.X - 1) := by
  simpa [mulVecLin_pow_mulVec, Matrix.minpoly_mulVecLin, Module.finrank_pi] using
    Module.End.eventually_const_trajectory_iff_minpoly_dvd M.mulVecLin

/-- Every trajectory $w(t) = M^t w_0$ terminates at a constant vector if and only if `M` is
nilpotent or $\mu_{K, M}(\lambda) = \lambda^s(\lambda - 1)$ for some $s < |n|$. -/
theorem eventually_const_trajectory_iff_isNilpotent_or_minpoly_eq (M : Matrix n n K) :
    (∀ w₀ : n → K, ∃ α : n → K, ∃ T : ℕ, ∀ t ≥ T, (M ^ t) *ᵥ w₀ = α) ↔
      IsNilpotent M ∨
        ∃ s < Fintype.card n, minpoly K M = Polynomial.X ^ s * (Polynomial.X - 1) := by
  simpa [mulVecLin_pow_mulVec, Matrix.minpoly_mulVecLin, Module.finrank_pi,
    isNilpotent_mulVecLin_iff_matrix] using
    Module.End.eventually_const_trajectory_iff_isNilpotent_or_minpoly_eq M.mulVecLin

/-- When `M` is not nilpotent, every trajectory $w(t) = M^t w_0$ terminates at a constant vector if
and only if $\mu_{K, M}(\lambda) = \lambda^s(\lambda - 1)$ for some $s \le |n| - 1$. -/
theorem eventually_const_trajectory_iff_of_not_isNilpotent (M : Matrix n n K)
    (hM : ¬ IsNilpotent M) :
    (∀ w₀ : n → K, ∃ α : n → K, ∃ T : ℕ, ∀ t ≥ T, (M ^ t) *ᵥ w₀ = α) ↔
      ∃ s ≤ Fintype.card n - 1, minpoly K M = Polynomial.X ^ s * (Polynomial.X - 1) := by
  simpa [mulVecLin_pow_mulVec, Matrix.minpoly_mulVecLin, Module.finrank_pi] using
    Module.End.eventually_const_trajectory_iff_of_not_isNilpotent M.mulVecLin
      ((isNilpotent_mulVecLin_iff_matrix M).not.mpr hM)

end Field

end Matrix

/-! ### 4. Concrete finite-field witnesses -/

namespace Matrix

/-- Over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$, every trajectory of the zero matrix $0_{2 \times 2}$
terminates at $0$, yet no $s \in \mathbb{N}$ satisfies $\mu_{\mathbb{F}_2, 0}(\lambda) =
\lambda^s(\lambda - 1)$, showing why the nilpotent branch is essential in the minimal-polynomial
termination criterion. -/
theorem zero_fin_two_zmod_witness :
    (∀ w₀ : Fin 2 → ZMod 2, ∃ α : Fin 2 → ZMod 2, ∃ T : ℕ,
        ∀ t ≥ T, ((0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ t) *ᵥ w₀ = α) ∧
      ¬ ∃ s : ℕ, minpoly (ZMod 2) (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
        Polynomial.X ^ s * (Polynomial.X - 1) := by
  refine ⟨fun w₀ ↦ ⟨0, 1, fun t ht ↦ ?_⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  · have ht0 : t ≠ 0 := by omega
    simp [zero_pow ht0]
  · have hmin_dvd : minpoly (ZMod 2) (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∣ Polynomial.X := by
      refine minpoly.dvd (ZMod 2) _ ?_
      simp
    have hX_irred : Irreducible (Polynomial.X : (ZMod 2)[X]) := Polynomial.irreducible_X
    have hmon : (minpoly (ZMod 2) (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))).Monic :=
      minpoly.monic isIntegral_zero
    obtain ⟨r, hr⟩ := hmin_dvd
    have hmin_eq : minpoly (ZMod 2) (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = Polynomial.X := by
      rcases (irreducible_iff.mp hX_irred).2 hr with hu | hu_r
      · exfalso
        have h1 := hmon.eq_one_of_isUnit hu
        have haev := minpoly.aeval (ZMod 2) (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))
        rw [h1, map_one] at haev
        exact one_ne_zero haev
      · exact Polynomial.eq_of_monic_of_associated hmon Polynomial.monic_X ⟨hu_r.unit, hr.symm⟩
    have heval := congrArg (Polynomial.eval (1 : ZMod 2)) (hmin_eq.symm.trans hs)
    simp at heval

private lemma cycle_fin_two_zmod_three_witness_aux (C : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (hC : C = Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 2) :
    C.charpoly = Polynomial.X ^ 2 + 1 ∧
      Module.finrank (ZMod 3) (cycleSubmodule C) = 2 ∧
      C ^ 4 = 1 := by
  have hchar : C.charpoly = Polynomial.X ^ 2 + 1 := by
    rw [hC, Matrix.charpoly_fin_two]
    have htr : (Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (1 : ZMod 3) else
        if j = 0 then 1 else 2)).trace = 0 := by decide
    have hdet : (Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (1 : ZMod 3) else
        if j = 0 then 1 else 2)).det = 1 := by decide
    rw [htr, hdet, map_zero, zero_mul, sub_zero, map_one]
  have hchar' : C.charpoly = Polynomial.X ^ 0 * (Polynomial.X ^ 2 + 1) := by
    rw [hchar, pow_zero, one_mul]
  have hf0 : (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]).eval 0 ≠ 0 := by simp
  have hdim : Module.finrank (ZMod 3) (cycleSubmodule C) = 2 := by
    have h := (finrank_cycleSubmodule_eq_natDegree C hchar' hf0).1
    have hdeg : (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
      compute_degree!
    exact h.trans hdeg
  have hpow4 : C ^ 4 = 1 := by
    subst hC
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  exact ⟨hchar, hdim, hpow4⟩

/-- Over $\mathbb{F}_3 = \mathrm{ZMod}\ 3$, the $2 \times 2$ matrix with rows `[1, 1]` and `[1, 2]`
has characteristic polynomial $\lambda^2 + 1$ with nonzero constant term, cycle subspace
$\mathbb{C}_C$ of full dimension $2$, and $C^4 = 1$. -/
theorem cycle_fin_two_zmod_three_witness :
    let C : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
      Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 2
    C.charpoly = Polynomial.X ^ 2 + 1 ∧
      Module.finrank (ZMod 3) (cycleSubmodule C) = 2 ∧
      C ^ 4 = 1 :=
  cycle_fin_two_zmod_three_witness_aux
    (Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 2) rfl

end Matrix
