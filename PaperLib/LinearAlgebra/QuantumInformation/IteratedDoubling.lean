module

public import PaperLib.LinearAlgebra.QuantumInformation.LocalBoost

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-!
# Iterated Doubling Operators and Bridge Commutator Identities

This module develops the iterated right-overlap doubling operators `iteratedDoublingAt` and
`iteratedDoublingSum` spanning `commutatorBoundedSubmodule b H m`, together with the one-local
and two-local difference bridge families `oneLocalBridge` and `twoLocalDiffBridge` and their
sitewise boundary commutator identities on periodic `N`-site spin chains `ZMod N` under standard
Lean axioms.

## Main declarations

- `QuantumInformation.iteratedDoublingAt`, `QuantumInformation.iteratedDoublingAt_two`,
  `QuantumInformation.iteratedDoublingAt_succ`, `QuantumInformation.iteratedDoublingSum`,
  `QuantumInformation.iteratedDoublingSum_def`: iterated right-overlap doubling operators.
- `QuantumInformation.iteratedDoublingAt_mem_supportSubmodule`,
  `QuantumInformation.iteratedDoublingAt_mem_strictlyLocalAt`,
  `QuantumInformation.iteratedDoublingAt_eq_neg_comm_shift`,
  `QuantumInformation.sum_H2_mem_commutatorBounded`,
  `QuantumInformation.iteratedDoublingSum_mem_commutatorBounded`,
  `QuantumInformation.eq_smul_iteratedDoublingSum_of_mem_commutatorBounded`: support bounds,
  membership in `commutatorBoundedSubmodule`, and one-dimensionality for `2 ≤ m` and `2 * m ≤ N`.
- `QuantumInformation.oneLocalBridge`, `QuantumInformation.oneLocalBridge_three`,
  `QuantumInformation.oneLocalBridge_succ`,
  `QuantumInformation.oneLocalBridge_mem_supportSubmodule`,
  `QuantumInformation.oneLocalBridge_boundary`: bridge operators resolving single-site boundary
  commutators of `iteratedDoublingAt`.
- `QuantumInformation.twoLocalDiffBridge`, `QuantumInformation.twoLocalDiffBridge_five`,
  `QuantumInformation.twoLocalDiffBridge_succ`,
  `QuantumInformation.twoLocalDiffBridge_mem_supportSubmodule`,
  `QuantumInformation.twoLocalDiffBridge_boundary`: difference bridge operators resolving two-site
  boundary commutators of `iteratedDoublingAt`.

## References

* Shunsuke Sengoku, Haruki Watanabe, *Absence of nontrivial local conserved quantities in a
  class of $U(1)$-symmetric spin-1 chains*, arXiv:2608.17548 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace QuantumInformation

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma lie_jacobi {A : Type*} [Ring A] (x y z : A) :
    ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_comm_right {A : Type*} [Ring A] {x y z : A} (h : ⁅y, z⁆ = 0) :
    ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ := by
  rw [lie_jacobi, h, lie_zero, add_zero]

private lemma lie_four_middle {A : Type*} [Ring A] {a b c : A} (hac : ⁅a, c⁆ = 0) :
    (2 : ℤ) • ⁅⁅⁅a, b⁆, c⁆, b⁆ = ⁅⁅⁅a, b⁆, b⁆, c⁆ - ⁅⁅⁅b, c⁆, b⁆, a⁆ := by
  have h1 : ⁅⁅⁅a, b⁆, c⁆, b⁆ = ⁅⁅⁅a, b⁆, b⁆, c⁆ + ⁅⁅a, b⁆, ⁅c, b⁆⁆ :=
    lie_jacobi ⁅a, b⁆ c b
  have habc : ⁅⁅a, b⁆, c⁆ = -⁅⁅b, c⁆, a⁆ := by
    have h := lie_jacobi a b c
    rw [hac, zero_lie, zero_add] at h
    rw [h, ← lie_skew]
  have hs : ⁅⁅b, c⁆, ⁅a, b⁆⁆ = ⁅⁅a, b⁆, ⁅c, b⁆⁆ := by
    simp only [Ring.lie_def]; noncomm_ring
  have h2 : ⁅⁅⁅a, b⁆, c⁆, b⁆ = -⁅⁅⁅b, c⁆, b⁆, a⁆ - ⁅⁅a, b⁆, ⁅c, b⁆⁆ := by
    rw [habc, neg_lie, lie_jacobi ⁅b, c⁆ a b, neg_add, hs]; abel
  rw [two_zsmul]
  calc
    ⁅⁅⁅a, b⁆, c⁆, b⁆ + ⁅⁅⁅a, b⁆, c⁆, b⁆
      = (⁅⁅⁅a, b⁆, b⁆, c⁆ + ⁅⁅a, b⁆, ⁅c, b⁆⁆) +
          (-⁅⁅⁅b, c⁆, b⁆, a⁆ - ⁅⁅a, b⁆, ⁅c, b⁆⁆) := congrArg₂ (· + ·) h1 h2
    _ = ⁅⁅⁅a, b⁆, b⁆, c⁆ - ⁅⁅⁅b, c⁆, b⁆, a⁆ := by abel

private lemma sum_lie {ι A : Type*} [Ring A] (s : Finset ι) (f : ι → A) (y : A) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_sum {ι A : Type*} [Ring A] (x : A) (s : Finset ι) (f : ι → A) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma opLen_finset_sum_le {N : ℕ} [NeZero N] {σ τ R ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (s : Finset ι)
    (f : ι → Matrix (ZMod N → σ) (ZMod N → σ) R) {l : ℕ}
    (hf : ∀ x ∈ s, opLen b (f x) ≤ l) :
    opLen b (∑ x ∈ s, f x) ≤ l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opLen_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (opLen_add_le b _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

private lemma periodicArc_add_mem_of_lt {N : ℕ} (i : ZMod N) {m r : ℕ}
    (hr : r + 1 < m) : periodicArc N (i + (r : ZMod N)) 2 ⊆ periodicArc N i m := by
  intro z hz
  obtain ⟨s, hs, hsz⟩ := mem_periodicArc_iff.mp hz
  refine mem_periodicArc_iff.mpr ⟨r + s, by omega, ?_⟩
  rw [Nat.cast_add, ← add_assoc, hsz]

private lemma comm_H2_H2 {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    {a c : ℕ} (hac : a + 2 ≤ c) (hcN : c + 2 ≤ N) (i : ZMod N) :
    ⁅H2 (i + (a : ZMod N)), H2 (i + (c : ZMod N))⁆ = 0 := by
  have hdisj : Disjoint (periodicArc N (i + (a : ZMod N)) 2)
      (periodicArc N (i + (c : ZMod N)) 2) := by
    rw [Finset.disjoint_left]; intro z hza hzc
    obtain ⟨r₁, hr₁, h₁⟩ := mem_periodicArc_iff.mp hza
    obtain ⟨r₂, hr₂, h₂⟩ := mem_periodicArc_iff.mp hzc
    have heq : i + ((a + r₁ : ℕ) : ZMod N) = i + ((c + r₂ : ℕ) : ZMod N) := by
      rw [Nat.cast_add, Nat.cast_add, ← add_assoc, ← add_assoc, h₁, h₂]
    have := periodicArc_injOn hcN i (by omega : a + r₁ < c + 2) (by omega : c + r₂ < c + 2) heq
    omega
  exact commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj
    (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _))
    (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _))

private lemma comm_H2_H1 {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    {a c : ℕ} (hsep : c < a ∨ a + 2 ≤ c) (haN : a + 2 ≤ N) (hcN : c < N) (i : ZMod N) :
    ⁅H2 (i + (a : ZMod N)), H1 (i + (c : ZMod N))⁆ = 0 := by
  have hdisj : Disjoint (periodicArc N (i + (a : ZMod N)) 2) {i + (c : ZMod N)} := by
    rw [Finset.disjoint_singleton_right]; intro hc
    obtain ⟨r, hr, hrc⟩ := mem_periodicArc_iff.mp hc
    have heq : i + ((a + r : ℕ) : ZMod N) = i + (c : ZMod N) := by
      rw [Nat.cast_add, ← add_assoc, hrc]
    have := periodicArc_injOn (max_le haN (by omega : c + 1 ≤ N)) i
      (by omega : a + r < max (a + 2) (c + 1)) (by omega : c < max (a + 2) (c + 1)) heq
    omega
  exact commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj
    (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _)) (hH1 _)

section IteratedDoubling

/-- Iterated right-overlap commutator operator `G^{(m)}_i` on `m` consecutive sites starting at
`i : ZMod N`, defined by `G^{(2)}_i = H2 i` and `G^{(m+1)}_i = ⁅G^{(m)}_i, H2 (i + m - 1)⁆`
for `m ≥ 2` (returning `0` for `m < 2`). -/
def iteratedDoublingAt {N : ℕ} [NeZero N] {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R) :
    ℕ → ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R
  | 0, _ => 0
  | 1, _ => 0
  | 2, i => H2 i
  | m + 3, i => ⁅iteratedDoublingAt H2 (m + 2) i, H2 (i + ((m + 1 : ℕ) : ZMod N))⁆

@[simp]
theorem iteratedDoublingAt_two {N : ℕ} [NeZero N] {σ R : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing R]
    (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R) (i : ZMod N) :
    iteratedDoublingAt H2 2 i = H2 i := by rfl

@[simp]
theorem iteratedDoublingAt_succ {N : ℕ} [NeZero N] {σ R : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing R]
    (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R) {m : ℕ} (hm2 : 2 ≤ m) (i : ZMod N) :
    iteratedDoublingAt H2 (m + 1) i =
      ⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm2
  rfl

/-- Translation-summed iterated doubling operator `∑ i : ZMod N, iteratedDoublingAt H2 m i`. -/
def iteratedDoublingSum {N : ℕ} [NeZero N] {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R) (m : ℕ) :
    Matrix (ZMod N → σ) (ZMod N → σ) R :=
  ∑ i : ZMod N, iteratedDoublingAt H2 m i

theorem iteratedDoublingSum_def {N : ℕ} [NeZero N] {σ R : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing R]
    (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R) (m : ℕ) :
    iteratedDoublingSum H2 m = ∑ i : ZMod N, iteratedDoublingAt H2 m i := by rfl

/-- For `2 ≤ m`, `iteratedDoublingAt H2 m i` is supported in the arc `periodicArc N i m`. -/
theorem iteratedDoublingAt_mem_supportSubmodule {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    {m : ℕ} (hm2 : 2 ≤ m) (i : ZMod N) :
    iteratedDoublingAt H2 m i ∈ supportSubmodule b (periodicArc N i m) := by
  induction m, hm2 using Nat.le_induction with
  | base => exact strictlyLocalAtSubmodule_le_supportSubmodule b 2 i (hH2 i)
  | succ m hm2 ih =>
    rw [iteratedDoublingAt_succ H2 hm2 i]
    have hunion : periodicArc N i m ∪ periodicArc N (i + ((m - 1 : ℕ) : ZMod N)) 2 ⊆
        periodicArc N i (m + 1) :=
      Finset.union_subset (periodicArc_mono i (Nat.le_succ m))
        (periodicArc_add_mem_of_lt i (r := m - 1) (by omega))
    exact supportSubmodule_mono b hunion
      (commutator_mem_supportSubmodule_union b hb_one ih
        (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _)))

/-- For `2 ≤ m` and `2 * m ≤ N`, `iteratedDoublingAt H2 m i` lies in
`strictlyLocalAtSubmodule b m i`. -/
theorem iteratedDoublingAt_mem_strictlyLocalAt {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    {m : ℕ} (hm2 : 2 ≤ m) (hmN : 2 * m ≤ N) (i : ZMod N) :
    iteratedDoublingAt H2 m i ∈ strictlyLocalAtSubmodule b m i := by
  induction m, hm2 using Nat.le_induction with
  | base => exact hH2 i
  | succ m hm2 ih =>
    rw [iteratedDoublingAt_succ H2 hm2 i]
    exact commutator_mem_strictlyLocalAt_of_right_overlap b hb_one hb_tr hm2
      (by omega) (ih (by omega)) (hH2 _)

/-- Left-shift commutator recurrence `G^{(m)}_i = -⁅G^{(m-1)}_{i+1}, H2 i⁆` for `4 ≤ m ≤ N`. -/
theorem iteratedDoublingAt_eq_neg_comm_shift {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    {m : ℕ} (hm4 : 4 ≤ m) (hmN : m ≤ N) (i : ZMod N) :
    iteratedDoublingAt H2 m i = -⁅iteratedDoublingAt H2 (m - 1) (i + 1), H2 i⁆ := by
  induction m, hm4 using Nat.le_induction with
  | base =>
    rw [iteratedDoublingAt_succ H2 (by omega) i, iteratedDoublingAt_succ H2 (by omega) i,
      iteratedDoublingAt_two]
    have hs : (i + 1) + ((1 : ℕ) : ZMod N) = i + ((2 : ℕ) : ZMod N) := by
      simp only [Nat.cast_one, Nat.cast_ofNat]; ring
    have hc : ⁅H2 (i + ((2 : ℕ) : ZMod N)), H2 i⁆ = 0 := by
      rw [← lie_skew]
      simpa using neg_eq_zero.mpr (comm_H2_H2 b hb_one hH2 (a := 0) (c := 2) (by omega) hmN i)
    rw [show (4 - 1 : ℕ) = 3 from rfl, iteratedDoublingAt_succ H2 (by omega) (i + 1),
      iteratedDoublingAt_two, hs]
    simp only [Nat.reduceSub, Nat.cast_one]
    rw [lie_comm_right hc, ← lie_skew (H2 i) (H2 (i + 1)), neg_lie]
  | succ m hm4 ih =>
    have hm1 := ih (by omega)
    rw [iteratedDoublingAt_succ H2 (by omega) i, hm1, neg_lie]
    have hcomm : ⁅H2 i, H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ = 0 := by
      simpa using comm_H2_H2 b hb_one hH2 (a := 0) (c := m - 1) (by omega) (by omega) i
    rw [lie_comm_right hcomm]
    have hs : (i + 1) + ((m - 2 : ℕ) : ZMod N) = i + ((m - 1 : ℕ) : ZMod N) := by
      have hn : 1 + (m - 2) = m - 1 := by omega
      rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, hn]
    have hm_sub : m + 1 - 1 = m := rfl
    conv_rhs =>
      rw [hm_sub, show m = (m - 1) + 1 by omega,
        iteratedDoublingAt_succ H2 (by omega) (i + 1), Nat.sub_sub, hs]

/-- Whenever `4 ≤ N`, the nearest-neighbor sum `∑ j, H2 j` always belongs to
`commutatorBoundedSubmodule b H 2`. -/
theorem sum_H2_mem_commutatorBounded {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j}) (hN4 : 4 ≤ N) :
    (∑ j : ZMod N, H2 j) ∈ commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) 2 := by
  refine (mem_commutatorBoundedSubmodule_iff ..).mpr
    ⟨sum_mem_strictlyLocalSubmodule b (by omega) hH2, ?_⟩
  have hcomm : ⁅∑ j : ZMod N, H2 j, ∑ j : ZMod N, (H2 j + H1 j)⁆ =
      ∑ i : ZMod N, ∑ j : ZMod N, ⁅H2 i, H1 j⁆ := by
    rw [Finset.sum_add_distrib, lie_add, lie_self, zero_add, sum_lie]
    refine Finset.sum_congr rfl fun i _ ↦ lie_sum (H2 i) Finset.univ H1
  rw [hcomm]
  refine opLen_finset_sum_le b Finset.univ _ fun i _ ↦
    opLen_finset_sum_le b Finset.univ _ fun j _ ↦ ?_
  have hH2i := strictlyLocalAtSubmodule_le_supportSubmodule b 2 i (hH2 i)
  by_cases hj : j ∈ periodicArc N i 2
  · have hunion : periodicArc N i 2 ∪ {j} ⊆ periodicArc N i 2 :=
      Finset.union_subset (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr hj)
    have hmem := commutator_mem_supportSubmodule_union b hb_one hH2i (hH1 j)
    exact opLen_le_of_mem_supportSubmodule_periodicArc b (supportSubmodule_mono b hunion hmem)
  · rw [commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one
      (Finset.disjoint_singleton_right.mpr hj) hH2i (hH1 j), opLen_zero]
    exact Nat.zero_le 2

/-- For `2 ≤ m` and `2 * m ≤ N`, `iteratedDoublingSum H2 m` belongs to
`commutatorBoundedSubmodule b H m`. -/
theorem iteratedDoublingSum_mem_commutatorBounded {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    {m : ℕ} (hm2 : 2 ≤ m) (hmN : 2 * m ≤ N) :
    iteratedDoublingSum H2 m ∈
      commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) m := by
  induction m, hm2 using Nat.le_induction with
  | base => simpa [iteratedDoublingSum_def] using sum_H2_mem_commutatorBounded b hb_one hH2 hH1 hmN
  | succ m hm2 ih =>
    have hmem_prev := ih (by omega)
    let x : commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) m :=
      ⟨iteratedDoublingSum H2 m, hmem_prev⟩
    let y := boostLocalMap b hb_one hb_tr hH2 hH1 (k := m + 1) (by omega) hmN x
    have hy : (y : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) = iteratedDoublingSum H2 (m + 1) := by
      change (boostLocalMap b hb_one hb_tr hH2 hH1 (k := m + 1) (by omega) hmN x :
          Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) = _
      rw [boostLocalMap_coe, iteratedDoublingSum_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]
      dsimp [x]
      rw [iteratedDoublingSum_def, localPartAt_sum_of_mem_strictlyLocalAtSubmodule b (by omega)
        (iteratedDoublingAt_mem_strictlyLocalAt b hb_one hb_tr hH2 hm2 (by omega)) i,
        iteratedDoublingAt_succ H2 hm2 i]
    simpa [hy] using y.property

/-- Under local commutator injectivity and uniqueness of length-`2` commutator-bounded
operators, every element of `commutatorBoundedSubmodule b H m` (`2 ≤ m`, `2 * m ≤ N`) is a
scalar multiple of `iteratedDoublingSum H2 m`. -/
theorem eq_smul_iteratedDoublingSum_of_mem_commutatorBounded {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    (hInj : IsLocallyCommutatorInjective H2)
    (hB : ∀ X ∈ commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) 2,
      ∃ c : 𝕜, X = c • ∑ j : ZMod N, H2 j)
    {m : ℕ} (hm2 : 2 ≤ m) (hmN : 2 * m ≤ N)
    {X : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hX : X ∈ commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) m) :
    ∃ c : 𝕜, X = c • iteratedDoublingSum H2 m := by
  induction m, hm2 using Nat.le_induction generalizing X with
  | base =>
    simpa [iteratedDoublingSum_def] using hB X hX
  | succ m hm2 ih =>
    let e := boostLocalEquiv b hb_one hb_tr hH2 hH1 hInj (k := m + 1) (by omega) hmN
    let Y := e.symm ⟨X, hX⟩
    obtain ⟨c, hc⟩ := ih (by omega) Y.property
    refine ⟨c, ?_⟩
    have hX_eq : X = (e Y : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) := by
      have hsub : (e Y : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) =
          (⟨X, hX⟩ : commutatorBoundedSubmodule b _ (m + 1)).val :=
        congrArg Subtype.val (e.apply_symm_apply ⟨X, hX⟩)
      exact hsub.symm
    rw [hX_eq, boostLocalEquiv_apply_coe, hc, iteratedDoublingSum_def]
    simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]
    calc
      (∑ i : ZMod N,
          ⁅localPartAt b m i (c • ∑ j : ZMod N, iteratedDoublingAt H2 m j),
            H2 (i + ((m - 1 : ℕ) : ZMod N))⁆)
        = ∑ i : ZMod N, c • iteratedDoublingAt H2 (m + 1) i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, localPartAt_sum_of_mem_strictlyLocalAtSubmodule b (by omega)
              (iteratedDoublingAt_mem_strictlyLocalAt b hb_one hb_tr hH2 hm2 (by omega)) i,
              smul_lie, iteratedDoublingAt_succ H2 hm2 i]
      _ = c • ∑ i : ZMod N, iteratedDoublingAt H2 (m + 1) i := (Finset.smul_sum ..).symm

end IteratedDoubling

section BridgeFamilies

/-- One-local bridge operator family `T^{(m)}_i` (`m ≥ 3`), supported on `m - 1` sites starting
at `i`, defined recursively from `T^{(3)}_i = ⁅H2 i, H1 i - H1 (i + 1)⁆`. -/
def oneLocalBridge {N : ℕ} [NeZero N] {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R) :
    ℕ → ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 0
  | 3, i => ⁅H2 i, H1 i - H1 (i + 1)⁆
  | m + 4, i =>
      ⁅oneLocalBridge H2 H1 (m + 3) i, H2 (i + ((m + 1 : ℕ) : ZMod N))⁆ -
        ⁅iteratedDoublingAt H2 (m + 3) i, H1 (i + ((m + 2 : ℕ) : ZMod N))⁆

@[simp]
theorem oneLocalBridge_three {N : ℕ} [NeZero N] {σ R : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing R]
    (H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R) (i : ZMod N) :
    oneLocalBridge H2 H1 3 i = ⁅H2 i, H1 i - H1 (i + 1)⁆ := by rfl

@[simp]
theorem oneLocalBridge_succ {N : ℕ} [NeZero N] {σ R : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing R]
    (H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R) {m : ℕ} (hm3 : 3 ≤ m) (i : ZMod N) :
    oneLocalBridge H2 H1 (m + 1) i =
      ⁅oneLocalBridge H2 H1 m i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ -
        ⁅iteratedDoublingAt H2 m i, H1 (i + ((m - 1 : ℕ) : ZMod N))⁆ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm3
  rfl

/-- For `3 ≤ m`, `oneLocalBridge H2 H1 m i` is supported in `periodicArc N i (m - 1)`. -/
theorem oneLocalBridge_mem_supportSubmodule {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    {m : ℕ} (hm3 : 3 ≤ m) (i : ZMod N) :
    oneLocalBridge H2 H1 m i ∈ supportSubmodule b (periodicArc N i (m - 1)) := by
  induction m, hm3 using Nat.le_induction with
  | base =>
    rw [oneLocalBridge_three]
    have h1 : H1 i ∈ supportSubmodule b (periodicArc N i 2) :=
      supportSubmodule_mono b (Finset.singleton_subset_iff.mpr
        (mem_periodicArc_iff.mpr ⟨0, by omega, by simp⟩)) (hH1 i)
    have h2 : H1 (i + 1) ∈ supportSubmodule b (periodicArc N i 2) :=
      supportSubmodule_mono b (Finset.singleton_subset_iff.mpr
        (mem_periodicArc_iff.mpr ⟨1, by omega, by simp⟩)) (hH1 (i + 1))
    simpa [Finset.union_self] using
      commutator_mem_supportSubmodule_union b hb_one
        (strictlyLocalAtSubmodule_le_supportSubmodule b 2 i (hH2 i)) (Submodule.sub_mem _ h1 h2)
  | succ m hm3 ih =>
    rw [oneLocalBridge_succ H2 H1 hm3 i]
    have ht : ⁅oneLocalBridge H2 H1 m i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ ∈
        supportSubmodule b (periodicArc N i m) := by
      have hunion : periodicArc N i (m - 1) ∪
          periodicArc N (i + ((m - 2 : ℕ) : ZMod N)) 2 ⊆ periodicArc N i m :=
        Finset.union_subset (periodicArc_mono i (by omega))
          (periodicArc_add_mem_of_lt i (r := m - 2) (by omega))
      exact supportSubmodule_mono b hunion
        (commutator_mem_supportSubmodule_union b hb_one ih
          (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _)))
    have hg : ⁅iteratedDoublingAt H2 m i, H1 (i + ((m - 1 : ℕ) : ZMod N))⁆ ∈
        supportSubmodule b (periodicArc N i m) := by
      have hunion : periodicArc N i m ∪ {i + ((m - 1 : ℕ) : ZMod N)} ⊆ periodicArc N i m :=
        Finset.union_subset (Finset.Subset.refl _)
          (Finset.singleton_subset_iff.mpr (mem_periodicArc_iff.mpr ⟨m - 1, by omega, rfl⟩))
      exact supportSubmodule_mono b hunion
        (commutator_mem_supportSubmodule_union b hb_one
          (iteratedDoublingAt_mem_supportSubmodule b hb_one hH2 (by omega) i) (hH1 _))
    exact Submodule.sub_mem _ ht hg

/-- Boundary identity for `oneLocalBridge`: for `3 ≤ m` and `m + 1 ≤ N`, the sitewise boundary
sum `⁅T^{(m)}_i, H2 (i + m - 2)⁆ + ⁅T^{(m)}_{i+1}, H2 i⁆` equals
`⁅G^{(m)}_i, H1 i - H1 (i + 1) + H1 (i + m - 1)⁆`. -/
theorem oneLocalBridge_boundary {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    {m : ℕ} (hm3 : 3 ≤ m) (hmN : m + 1 ≤ N) (i : ZMod N) :
    ⁅oneLocalBridge H2 H1 m i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
      ⁅oneLocalBridge H2 H1 m (i + 1), H2 i⁆ =
        ⁅iteratedDoublingAt H2 m i, H1 i - H1 (i + 1) + H1 (i + ((m - 1 : ℕ) : ZMod N))⁆ := by
  induction m, hm3 using Nat.le_induction with
  | base =>
    rw [oneLocalBridge_three, oneLocalBridge_three, iteratedDoublingAt_succ H2 (by omega) i,
      iteratedDoublingAt_two]
    have h02 : ⁅H2 i, H1 (i + 1 + 1)⁆ = 0 := by
      have ha : i + 1 + 1 = i + ((2 : ℕ) : ZMod N) := by simp only [Nat.cast_ofNat]; ring
      rw [ha]
      simpa using comm_H2_H1 b hb_one hH2 hH1 (a := 0) (c := 2) (Or.inr le_rfl) (by omega)
        (by omega) i
    have h10 : ⁅H2 (i + 1), H1 i⁆ = 0 := by
      simpa using comm_H2_H1 b hb_one hH2 hH1 (a := 1) (c := 0) (Or.inl (by omega)) (by omega)
        (by omega) i
    have h12 : i + 1 + 1 = i + ((2 : ℕ) : ZMod N) := by simp only [Nat.cast_ofNat]; ring
    simp only [Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat, lie_sub, sub_lie, lie_add]
    have hc_02 : ⁅H1 (i + 1 + 1), H2 i⁆ = 0 := by rw [← lie_skew, h02, neg_zero]
    have hc_10 : ⁅H1 i, H2 (i + 1)⁆ = 0 := by rw [← lie_skew, h10, neg_zero]
    have hu0 : ⁅⁅H2 i, H1 i⁆, H2 (i + 1)⁆ = ⁅⁅H2 i, H2 (i + 1)⁆, H1 i⁆ := lie_comm_right hc_10
    have hu2 : -⁅⁅H2 (i + 1), H1 (i + 1 + 1)⁆, H2 i⁆ =
        ⁅⁅H2 i, H2 (i + 1)⁆, H1 (i + ((2 : ℕ) : ZMod N))⁆ := by
      rw [lie_comm_right hc_02, ← h12, ← lie_skew (H2 (i + 1)) (H2 i), neg_lie, neg_neg]
    have hu1 : -⁅⁅H2 i, H1 (i + 1)⁆, H2 (i + 1)⁆ + ⁅⁅H2 (i + 1), H1 (i + 1)⁆, H2 i⁆ =
        -⁅⁅H2 i, H2 (i + 1)⁆, H1 (i + 1)⁆ := by
      simp only [Ring.lie_def]; noncomm_ring
    rw [hu0]
    calc
      ⁅⁅H2 i, H2 (i + 1)⁆, H1 i⁆ - ⁅⁅H2 i, H1 (i + 1)⁆, H2 (i + 1)⁆ +
          (⁅⁅H2 (i + 1), H1 (i + 1)⁆, H2 i⁆ - ⁅⁅H2 (i + 1), H1 (i + 1 + 1)⁆, H2 i⁆)
        = ⁅⁅H2 i, H2 (i + 1)⁆, H1 i⁆ +
            (-⁅⁅H2 i, H1 (i + 1)⁆, H2 (i + 1)⁆ + ⁅⁅H2 (i + 1), H1 (i + 1)⁆, H2 i⁆) +
            (-⁅⁅H2 (i + 1), H1 (i + 1 + 1)⁆, H2 i⁆) := by abel
      _ = _ := by rw [hu1, hu2]; simp only [Nat.cast_ofNat]; abel
  | succ m hm3 ih =>
    have ih' := ih (by omega)
    rw [oneLocalBridge_succ H2 H1 hm3 i, oneLocalBridge_succ H2 H1 hm3 (i + 1)]
    have hm1_cast : (i + 1) + ((m - 2 : ℕ) : ZMod N) = i + ((m - 1 : ℕ) : ZMod N) := by
      have hn : 1 + (m - 2) = m - 1 := by omega
      rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, hn]
    have hm0_cast : (i + 1) + ((m - 1 : ℕ) : ZMod N) = i + (m : ZMod N) := by
      have hn : 1 + (m - 1) = m := by omega
      rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, hn]
    rw [show m + 1 - 2 = m - 1 by omega, show m + 1 - 1 = m from rfl, hm1_cast, hm0_cast]
    simp only [sub_lie]
    have hcomm_H2 : ⁅H2 (i + ((m - 1 : ℕ) : ZMod N)), H2 i⁆ = 0 := by
      rw [← lie_skew]
      simpa using neg_eq_zero.mpr (comm_H2_H2 b hb_one hH2 (a := 0) (c := m - 1)
        (by omega) (by omega) i)
    have hcomm_u0 : ⁅H1 i, H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ = 0 := by
      rw [← lie_skew]
      simpa using neg_eq_zero.mpr (comm_H2_H1 b hb_one hH2 hH1 (a := m - 1) (c := 0)
        (Or.inl (by omega)) (by omega) (by omega) i)
    have hcomm_u1 : ⁅H1 (i + 1), H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ = 0 := by
      rw [← lie_skew]
      simpa using neg_eq_zero.mpr (comm_H2_H1 b hb_one hH2 hH1 (a := m - 1) (c := 1)
        (Or.inl (by omega)) (by omega) (by omega) i)
    have hcomm_um : ⁅H1 (i + (m : ZMod N)), H2 i⁆ = 0 := by
      rw [← lie_skew]
      simpa using neg_eq_zero.mpr (comm_H2_H1 b hb_one hH2 hH1 (a := 0) (c := m)
        (Or.inr (by omega)) (by omega) (by omega) i)
    have hterm_right :
        -⁅⁅iteratedDoublingAt H2 m (i + 1), H1 (i + (m : ZMod N))⁆, H2 i⁆ =
          ⁅iteratedDoublingAt H2 (m + 1) i, H1 (i + (m : ZMod N))⁆ := by
      have h := iteratedDoublingAt_eq_neg_comm_shift b hb_one hH2 (m := m + 1) (by omega)
        (by omega) i
      simp only [Nat.add_sub_cancel] at h
      rw [lie_comm_right hcomm_um, ← neg_lie, ← h]
    have hcomb :
        ⁅⁅oneLocalBridge H2 H1 m i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆,
            H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ +
          ⁅⁅oneLocalBridge H2 H1 m (i + 1), H2 i⁆, H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ =
            ⁅iteratedDoublingAt H2 (m + 1) i, H1 i - H1 (i + 1)⁆ +
              ⁅⁅iteratedDoublingAt H2 m i, H1 (i + ((m - 1 : ℕ) : ZMod N))⁆,
                H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ := by
      conv_lhs =>
        rw [← add_lie, ih', lie_jacobi, add_lie, sub_lie, hcomm_u0, hcomm_u1, sub_zero, zero_add,
          lie_add, ← iteratedDoublingAt_succ H2 (by omega) i]
      have hjac_last :
          ⁅iteratedDoublingAt H2 m i,
              ⁅H1 (i + ((m - 1 : ℕ) : ZMod N)), H2 (i + ((m - 1 : ℕ) : ZMod N))⁆⁆ =
            ⁅⁅iteratedDoublingAt H2 m i, H1 (i + ((m - 1 : ℕ) : ZMod N))⁆,
              H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ -
              ⁅iteratedDoublingAt H2 (m + 1) i, H1 (i + ((m - 1 : ℕ) : ZMod N))⁆ := by
        rw [iteratedDoublingAt_succ H2 (by omega) i]
        simp only [Ring.lie_def]; noncomm_ring
      rw [hjac_last]; abel
    rw [sub_add_sub_comm, lie_comm_right hcomm_H2]
    calc
      ⁅⁅oneLocalBridge H2 H1 m i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆,
          H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ +
        ⁅⁅oneLocalBridge H2 H1 m (i + 1), H2 i⁆, H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ -
        (⁅⁅iteratedDoublingAt H2 m i, H1 (i + ((m - 1 : ℕ) : ZMod N))⁆,
            H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ +
          ⁅⁅iteratedDoublingAt H2 m (i + 1), H1 (i + (m : ZMod N))⁆, H2 i⁆)
        = (⁅iteratedDoublingAt H2 (m + 1) i, H1 i - H1 (i + 1)⁆ +
            ⁅⁅iteratedDoublingAt H2 m i, H1 (i + ((m - 1 : ℕ) : ZMod N))⁆,
              H2 (i + ((m - 1 : ℕ) : ZMod N))⁆) -
          ⁅⁅iteratedDoublingAt H2 m i, H1 (i + ((m - 1 : ℕ) : ZMod N))⁆,
            H2 (i + ((m - 1 : ℕ) : ZMod N))⁆ +
          (-⁅⁅iteratedDoublingAt H2 m (i + 1), H1 (i + (m : ZMod N))⁆, H2 i⁆) := by
          rw [hcomb]; abel
      _ = _ := by rw [hterm_right]; simp only [lie_add, lie_sub]; abel

/-- Two-local difference bridge operator family `C^{(m)}_i` (`m ≥ 5`), supported on `m - 2` sites
starting at `i`, resolving the two-site boundary remainder in Hokkyo's descent identity. -/
def twoLocalDiffBridge {N : ℕ} [NeZero N] {σ 𝕜 : Type*} [Fintype σ] [DecidableEq σ] [CommRing 𝕜]
    (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) :
    ℕ → ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 0
  | 3, _ => 0
  | 4, _ => 0
  | 5, i => ⁅iteratedDoublingAt H2 3 i, H2 (i + 1) - H2 i⁆
  | m + 6, i =>
      ⁅twoLocalDiffBridge H2 (m + 5) i, H2 (i + ((m + 2 : ℕ) : ZMod N))⁆ +
        ⁅iteratedDoublingAt H2 (m + 4) i, H2 (i + ((m + 2 : ℕ) : ZMod N))⁆ -
        ((m + 3 : ℕ) : 𝕜) • ⁅iteratedDoublingAt H2 (m + 4) i, H2 (i + ((m + 1 : ℕ) : ZMod N))⁆

theorem twoLocalDiffBridge_five {N : ℕ} [NeZero N] {σ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing 𝕜]
    (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) (i : ZMod N) :
    twoLocalDiffBridge H2 5 i = ⁅iteratedDoublingAt H2 3 i, H2 (i + 1) - H2 i⁆ := by rfl

theorem twoLocalDiffBridge_succ {N : ℕ} [NeZero N] {σ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing 𝕜]
    (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) {m : ℕ} (hm5 : 5 ≤ m) (i : ZMod N) :
    twoLocalDiffBridge H2 (m + 1) i =
      ⁅twoLocalDiffBridge H2 m i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ +
        ⁅iteratedDoublingAt H2 (m - 1) i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ -
        ((m - 2 : ℕ) : 𝕜) •
          ⁅iteratedDoublingAt H2 (m - 1) i, H2 (i + ((m - 4 : ℕ) : ZMod N))⁆ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm5
  rfl

/-- For `5 ≤ m`, `twoLocalDiffBridge H2 m i` is supported in `periodicArc N i (m - 2)`. -/
theorem twoLocalDiffBridge_mem_supportSubmodule {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    {m : ℕ} (hm5 : 5 ≤ m) (i : ZMod N) :
    twoLocalDiffBridge H2 m i ∈ supportSubmodule b (periodicArc N i (m - 2)) := by
  induction m, hm5 using Nat.le_induction with
  | base =>
    rw [twoLocalDiffBridge_five]
    have hdiff : H2 (i + 1) - H2 i ∈ supportSubmodule b (periodicArc N i 3) :=
      Submodule.sub_mem _
        (supportSubmodule_mono b
          (by simpa using periodicArc_add_mem_of_lt i (r := 1) (by omega))
          (strictlyLocalAtSubmodule_le_supportSubmodule b 2 (i + 1) (hH2 (i + 1))))
        (supportSubmodule_mono b (periodicArc_mono i (by omega))
          (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _)))
    have hmem := commutator_mem_supportSubmodule_union b hb_one
      (iteratedDoublingAt_mem_supportSubmodule b hb_one hH2 (m := 3) (by omega) i) hdiff
    rwa [Finset.union_self] at hmem
  | succ m hm5 ih =>
    rw [twoLocalDiffBridge_succ H2 hm5 i]
    have hC : ⁅twoLocalDiffBridge H2 m i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ ∈
        supportSubmodule b (periodicArc N i (m - 1)) := by
      have hunion : periodicArc N i (m - 2) ∪
          periodicArc N (i + ((m - 3 : ℕ) : ZMod N)) 2 ⊆ periodicArc N i (m - 1) :=
        Finset.union_subset (periodicArc_mono i (by omega))
          (periodicArc_add_mem_of_lt i (r := m - 3) (by omega))
      exact supportSubmodule_mono b hunion
        (commutator_mem_supportSubmodule_union b hb_one ih
          (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _)))
    have hG : ∀ r : ℕ, r + 1 < m - 1 →
        ⁅iteratedDoublingAt H2 (m - 1) i, H2 (i + (r : ZMod N))⁆ ∈
          supportSubmodule b (periodicArc N i (m - 1)) := fun r hr ↦ by
      have hunion : periodicArc N i (m - 1) ∪ periodicArc N (i + (r : ZMod N)) 2 ⊆
          periodicArc N i (m - 1) :=
        Finset.union_subset (Finset.Subset.refl _) (periodicArc_add_mem_of_lt i hr)
      exact supportSubmodule_mono b hunion
        (commutator_mem_supportSubmodule_union b hb_one
          (iteratedDoublingAt_mem_supportSubmodule b hb_one hH2 (by omega) i)
          (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _)))
    exact Submodule.sub_mem _ (Submodule.add_mem _ hC (hG (m - 3) (by omega)))
      (Submodule.smul_mem _ _ (hG (m - 4) (by omega)))

private lemma twoLocalDiffBridge_boundary_base {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hN5 : 5 ≤ N) (i : ZMod N) :
    ⁅twoLocalDiffBridge H2 5 i, H2 (i + ((2 : ℕ) : ZMod N))⁆ +
      ⁅twoLocalDiffBridge H2 5 (i + 1), H2 i⁆ =
        ⁅iteratedDoublingAt H2 4 i,
          (∑ r ∈ Finset.range 1, -H2 (i + (r : ZMod N))) +
            (2 : 𝕜) • H2 (i + ((1 : ℕ) : ZMod N)) - H2 (i + ((2 : ℕ) : ZMod N))⁆ := by
  have hac : ⁅H2 i, H2 (i + ((2 : ℕ) : ZMod N))⁆ = 0 := by
    simpa using comm_H2_H2 b hb_one hH2 (a := 0) (c := 2) (by omega) (by omega) i
  have h12 : i + 1 + 1 = i + ((2 : ℕ) : ZMod N) := by simp only [Nat.cast_ofNat]; ring
  rw [twoLocalDiffBridge_five, twoLocalDiffBridge_five, Finset.sum_range_one, Nat.cast_zero,
    add_zero, iteratedDoublingAt_succ H2 (by omega) i, iteratedDoublingAt_two,
    iteratedDoublingAt_succ H2 (by omega) (i + 1), iteratedDoublingAt_two,
    iteratedDoublingAt_succ H2 (by omega) i, iteratedDoublingAt_succ H2 (by omega) i,
    iteratedDoublingAt_two]
  simp only [Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat] at *
  rw [h12]
  have ht1 : ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 i⁆, H2 (i + 2)⁆ =
      ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆, H2 i⁆ := lie_comm_right hac
  have ht2 : ⁅⁅⁅H2 (i + 1), H2 (i + 2)⁆, H2 (i + 2)⁆, H2 i⁆ =
      -⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆, H2 (i + 2)⁆ := by
    have hac' : ⁅H2 (i + 2), H2 i⁆ = 0 := by rw [← lie_skew, hac, neg_zero]
    rw [lie_comm_right hac',
      show ⁅⁅H2 (i + 1), H2 (i + 2)⁆, H2 i⁆ = -⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆ by
        rw [lie_comm_right hac', ← lie_skew (H2 i) (H2 (i + 1)), neg_lie, neg_neg],
      neg_lie]
  have ht3 : ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 1)⁆, H2 (i + 2)⁆ -
      ⁅⁅⁅H2 (i + 1), H2 (i + 2)⁆, H2 (i + 1)⁆, H2 i⁆ =
        (2 : 𝕜) • ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆, H2 (i + 1)⁆ := by
    have h4 := lie_four_middle (b := H2 (i + 1)) hac
    have hc : ((2 : ℤ) • ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆, H2 (i + 1)⁆ :
        Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) =
        (2 : 𝕜) • ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆, H2 (i + 1)⁆ := by rw [two_zsmul, two_smul]
    rw [← hc]; exact h4.symm
  simp only [lie_sub, sub_lie, lie_add, lie_neg, lie_smul]
  rw [ht1, ht2]
  calc
    ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 1)⁆, H2 (i + 2)⁆ -
        ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆, H2 i⁆ +
        (-⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆, H2 (i + 2)⁆ -
          ⁅⁅⁅H2 (i + 1), H2 (i + 2)⁆, H2 (i + 1)⁆, H2 i⁆)
      = (⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 1)⁆, H2 (i + 2)⁆ -
          ⁅⁅⁅H2 (i + 1), H2 (i + 2)⁆, H2 (i + 1)⁆, H2 i⁆) -
          ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆, H2 i⁆ -
          ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆, H2 (i + 2)⁆ := by abel
    _ = -⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆, H2 i⁆ +
          (2 : 𝕜) • ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆, H2 (i + 1)⁆ -
          ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + 2)⁆, H2 (i + 2)⁆ := by rw [ht3]; abel

private lemma twoLocalDiffBridge_boundary_step {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    {m : ℕ} (hm5 : 5 ≤ m) (hmN : m + 1 ≤ N) (i : ZMod N)
    (ih : ⁅twoLocalDiffBridge H2 m i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ +
      ⁅twoLocalDiffBridge H2 m (i + 1), H2 i⁆ =
        ⁅iteratedDoublingAt H2 (m - 1) i,
          (∑ r ∈ Finset.range (m - 4), -H2 (i + (r : ZMod N))) +
            ((m - 3 : ℕ) : 𝕜) • H2 (i + ((m - 4 : ℕ) : ZMod N)) -
            H2 (i + ((m - 3 : ℕ) : ZMod N))⁆) :
    ⁅twoLocalDiffBridge H2 (m + 1) i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
      ⁅twoLocalDiffBridge H2 (m + 1) (i + 1), H2 i⁆ =
        ⁅iteratedDoublingAt H2 m i,
          (∑ r ∈ Finset.range (m - 3), -H2 (i + (r : ZMod N))) +
            ((m - 2 : ℕ) : 𝕜) • H2 (i + ((m - 3 : ℕ) : ZMod N)) -
            H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ := by
  rw [twoLocalDiffBridge_succ H2 hm5 i, twoLocalDiffBridge_succ H2 hm5 (i + 1)]
  have hm2_cast : (i + 1) + ((m - 3 : ℕ) : ZMod N) = i + ((m - 2 : ℕ) : ZMod N) := by
    have hn : 1 + (m - 3) = m - 2 := by omega
    rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, hn]
  have hm3_cast : (i + 1) + ((m - 4 : ℕ) : ZMod N) = i + ((m - 3 : ℕ) : ZMod N) := by
    have hn : 1 + (m - 4) = m - 3 := by omega
    rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, hn]
  rw [hm2_cast, hm3_cast]
  have hcomm_H2 : ⁅H2 (i + ((m - 2 : ℕ) : ZMod N)), H2 i⁆ = 0 := by
    rw [← lie_skew]
    simpa using neg_eq_zero.mpr (comm_H2_H2 b hb_one hH2 (a := 0) (c := m - 2)
      (by omega) (by omega) i)
  have hcomm_H2_m3 : ⁅H2 (i + ((m - 3 : ℕ) : ZMod N)), H2 i⁆ = 0 := by
    rw [← lie_skew]
    simpa using neg_eq_zero.mpr (comm_H2_H2 b hb_one hH2 (a := 0) (c := m - 3)
      (by omega) (by omega) i)
  have hcomm_sum : ⁅∑ r ∈ Finset.range (m - 4), -H2 (i + (r : ZMod N)),
      H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ = 0 := by
    rw [sum_lie]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [neg_lie, comm_H2_H2 b hb_one hH2 (by omega) (by omega) i, neg_zero]
  have hcomm_m4 : ⁅H2 (i + ((m - 4 : ℕ) : ZMod N)), H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ = 0 :=
    comm_H2_H2 b hb_one hH2 (by omega) (by omega) i
  have hG_m2 : iteratedDoublingAt H2 m i =
      ⁅iteratedDoublingAt H2 (m - 1) i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [iteratedDoublingAt_succ H2 (by omega) i, Nat.sub_sub]
  have hG_shift_m2 : ⁅iteratedDoublingAt H2 (m - 1) (i + 1), H2 i⁆ =
      -iteratedDoublingAt H2 m i := by
    have h := iteratedDoublingAt_eq_neg_comm_shift b hb_one hH2 (m := m) (by omega) (by omega) i
    exact neg_eq_iff_eq_neg.mp h.symm
  have hjac_cancel :
      ⁅⁅twoLocalDiffBridge H2 m i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆,
          H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
        ⁅⁅twoLocalDiffBridge H2 m (i + 1), H2 i⁆, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ =
        ⁅iteratedDoublingAt H2 m i,
          (∑ r ∈ Finset.range (m - 4), -H2 (i + (r : ZMod N))) +
            ((m - 3 : ℕ) : 𝕜) • H2 (i + ((m - 4 : ℕ) : ZMod N))⁆ -
          ⁅⁅iteratedDoublingAt H2 (m - 1) i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆,
            H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ := by
    conv_lhs =>
      rw [← add_lie, ih, lie_jacobi, sub_lie, add_lie, smul_lie,
        hcomm_sum, hcomm_m4, smul_zero, add_zero, zero_sub, lie_neg, ← hG_m2, lie_sub]
    have hjac_last :
        ⁅iteratedDoublingAt H2 (m - 1) i,
            ⁅H2 (i + ((m - 3 : ℕ) : ZMod N)), H2 (i + ((m - 2 : ℕ) : ZMod N))⁆⁆ =
          ⁅⁅iteratedDoublingAt H2 (m - 1) i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆,
            H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ -
            ⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ := by
      rw [hG_m2]; simp only [Ring.lie_def]; noncomm_ring
    rw [hjac_last]; abel
  have hR1 :
      ⁅⁅iteratedDoublingAt H2 (m - 1) (i + 1), H2 (i + ((m - 2 : ℕ) : ZMod N))⁆, H2 i⁆ =
        -⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ := by
    rw [lie_comm_right hcomm_H2, hG_shift_m2, neg_lie]
  have hR2 :
      ⁅⁅iteratedDoublingAt H2 (m - 1) (i + 1), H2 (i + ((m - 3 : ℕ) : ZMod N))⁆, H2 i⁆ =
        -⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ := by
    rw [lie_comm_right hcomm_H2_m3, hG_shift_m2, neg_lie]
  have hrng : Finset.range (m - 3) = insert (m - 4) (Finset.range (m - 4)) := by
    rw [show m - 3 = m - 4 + 1 by omega, Finset.range_add_one]
  have hc1 : (((m - 3 : ℕ) : 𝕜) - ((m - 2 : ℕ) : 𝕜)) = -1 := by
    have hm_ge : m - 2 = (m - 3) + 1 := by omega
    rw [hm_ge, Nat.cast_add, Nat.cast_one]; ring
  have hshift_C : ⁅⁅twoLocalDiffBridge H2 m (i + 1), H2 (i + ((m - 2 : ℕ) : ZMod N))⁆, H2 i⁆ =
      ⁅⁅twoLocalDiffBridge H2 m (i + 1), H2 i⁆, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ :=
    lie_comm_right hcomm_H2
  simp only [sub_lie, add_lie, smul_lie]
  rw [hshift_C]
  calc
    (⁅⁅twoLocalDiffBridge H2 m i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆,
        H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
        ⁅⁅iteratedDoublingAt H2 (m - 1) i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆,
          H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ -
        ((m - 2 : ℕ) : 𝕜) •
          ⁅⁅iteratedDoublingAt H2 (m - 1) i, H2 (i + ((m - 4 : ℕ) : ZMod N))⁆,
            H2 (i + ((m - 2 : ℕ) : ZMod N))⁆) +
        (⁅⁅twoLocalDiffBridge H2 m (i + 1), H2 i⁆, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
          ⁅⁅iteratedDoublingAt H2 (m - 1) (i + 1), H2 (i + ((m - 2 : ℕ) : ZMod N))⁆, H2 i⁆ -
          ((m - 2 : ℕ) : 𝕜) •
            ⁅⁅iteratedDoublingAt H2 (m - 1) (i + 1), H2 (i + ((m - 3 : ℕ) : ZMod N))⁆, H2 i⁆)
      = (⁅⁅twoLocalDiffBridge H2 m i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆,
            H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
          ⁅⁅twoLocalDiffBridge H2 m (i + 1), H2 i⁆, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆) +
          ⁅⁅iteratedDoublingAt H2 (m - 1) i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆,
            H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ -
          ((m - 2 : ℕ) : 𝕜) • ⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 4 : ℕ) : ZMod N))⁆ +
          (-⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆) +
          ((m - 2 : ℕ) : 𝕜) • ⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ := by
          rw [lie_comm_right hcomm_m4, ← hG_m2, hR1, hR2, smul_neg, sub_neg_eq_add]; abel
    _ = ⁅iteratedDoublingAt H2 m i,
          (∑ r ∈ Finset.range (m - 4), -H2 (i + (r : ZMod N))) +
            ((m - 3 : ℕ) : 𝕜) • H2 (i + ((m - 4 : ℕ) : ZMod N))⁆ -
          ((m - 2 : ℕ) : 𝕜) • ⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 4 : ℕ) : ZMod N))⁆ -
          ⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
          ((m - 2 : ℕ) : 𝕜) • ⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ := by
          rw [hjac_cancel]; abel
    _ = ⁅iteratedDoublingAt H2 m i, ∑ r ∈ Finset.range (m - 4), -H2 (i + (r : ZMod N))⁆ +
          (((m - 3 : ℕ) : 𝕜) - ((m - 2 : ℕ) : 𝕜)) •
            ⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 4 : ℕ) : ZMod N))⁆ +
          ((m - 2 : ℕ) : 𝕜) • ⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ -
          ⁅iteratedDoublingAt H2 m i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ := by
          simp only [lie_add, lie_smul]; rw [sub_smul]; abel
    _ = _ := by
          rw [hc1, neg_one_smul, lie_sub, lie_add, hrng, Finset.sum_insert Finset.notMem_range_self,
            lie_add, lie_neg, lie_smul]; abel

/-- Boundary identity for `twoLocalDiffBridge`: for `5 ≤ m ≤ N`,
`⁅C^{(m)}_i, H2 (i + m - 3)⁆ + ⁅C^{(m)}_{i+1}, H2 i⁆` resolves the asymmetric two-site
boundary commutator of `G^{(m-1)}_i`. -/
theorem twoLocalDiffBridge_boundary {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    {m : ℕ} (hm5 : 5 ≤ m) (hmN : m ≤ N) (i : ZMod N) :
    ⁅twoLocalDiffBridge H2 m i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ +
      ⁅twoLocalDiffBridge H2 m (i + 1), H2 i⁆ =
        ⁅iteratedDoublingAt H2 (m - 1) i,
          (∑ r ∈ Finset.range (m - 4), -H2 (i + (r : ZMod N))) +
            ((m - 3 : ℕ) : 𝕜) • H2 (i + ((m - 4 : ℕ) : ZMod N)) -
            H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ := by
  induction m, hm5 using Nat.le_induction with
  | base => exact twoLocalDiffBridge_boundary_base b hb_one hH2 hmN i
  | succ m hm5 ih =>
    simpa only [show m + 1 - 3 = m - 2 by omega, show m + 1 - 1 = m from rfl,
      show m + 1 - 4 = m - 3 by omega] using
      twoLocalDiffBridge_boundary_step b hb_one hH2 hm5 hmN i (ih (by omega))

end BridgeFamilies

end QuantumInformation

end
