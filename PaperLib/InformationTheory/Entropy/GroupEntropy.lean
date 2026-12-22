/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Tsallis
public import TauCeti.RingTheory.FormalGroup.LazardRing.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Group Entropies, Formal Group Laws, and Inverse Concavity–Convexity Duality

This module develops the axiomatic foundation of group entropies, their bridge to
one-dimensional formal group laws and the Lazard ring, and the real-analytic calculus of group
logarithms and group exponentials including inverse concavity–convexity duality.

## Main declarations

- `InformationTheory.prodDist`, `InformationTheory.prodDist_def`,
  `InformationTheory.prodDist_apply`, `InformationTheory.prodDist_finProdFinEquiv`,
  `ProbabilityTheory.IsProbDist.prodDist`, `InformationTheory.IsGroupCompositionLaw`,
  `InformationTheory.IsGroupCompositionLaw.zero_left`,
  `InformationTheory.IsGroupCompositionLaw.rescaled`.
- `InformationTheory.IsSK1Continuous`, `InformationTheory.IsSK2MaxUniform`,
  `InformationTheory.IsSK3Expansible`, `InformationTheory.IsEntropicFunction`,
  `InformationTheory.IsStrictlyComposable`, `InformationTheory.IsWeaklyComposable`,
  `InformationTheory.IsStrictlyComposable.isWeaklyComposable`,
  `InformationTheory.IsGroupEntropy`.
- `InformationTheory.isGroupEntropy_finiteShannonEntropy`,
  `InformationTheory.isGroupEntropy_tsallisEntropy`,
  `InformationTheory.zEntropy`, `InformationTheory.zEntropy_nonneg`,
  `InformationTheory.isSK1Continuous_zEntropy`, `InformationTheory.isSK2MaxUniform_zEntropy`,
  `InformationTheory.isSK3Expansible_zEntropy`, `InformationTheory.isEntropicFunction_zEntropy`,
  `InformationTheory.isStrictlyComposable_zEntropy`, `InformationTheory.isGroupEntropy_zEntropy`,
  `InformationTheory.concaveOn_zEntropy`.
- `InformationTheory.isComm_inv_smul_additive`,
  `InformationTheory.inv_smul_additive_toPowerSeries`,
  `InformationTheory.subst_inv_smul_additive_toPowerSeries`,
  `InformationTheory.existsUnique_lazardRingHom`,
  `InformationTheory.lazardRing_map_lift_inv_smul_additive`,
  `InformationTheory.lazardRing_lift_inv_smul_additive_map`.
- `InformationTheory.groupLog`, `InformationTheory.groupExp`,
  `InformationTheory.groupLog_one`, `InformationTheory.groupExp_zero`,
  `InformationTheory.groupExp_groupLog`, `InformationTheory.groupLog_groupExp`,
  `InformationTheory.groupLog_mul`, `InformationTheory.strictMonoOn_groupLog`,
  `InformationTheory.strictMono_groupExp`,
  `InformationTheory.strictConvexOn_of_strictConcaveOn_inv`,
  `InformationTheory.strictConcaveOn_of_strictConvexOn_inv`,
  `InformationTheory.strictConvexOn_groupExp`,
  `InformationTheory.strictConvexOn_groupExp_of_concaveOn`.

## References

* Andrzej Cichocki, Piergiulio Tempesta, *Group Entropies and Mirror Duality: A Class of
  Flexible Mirror Descent Updates for Machine Learning*, arXiv:2603.08651 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators
open Finset ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Product distributions, group composition laws, and Shannon–Khinchin axioms -/

/-- Independent product distribution $(p \times q)_k = p_i q_j$ on $\mathrm{Fin}\,(m \cdot n)$
indexed via `finProdFinEquiv.symm`. -/
def prodDist {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ) : Fin (m * n) → ℝ :=
  fun k ↦ let ij := finProdFinEquiv.symm k; p ij.1 * q ij.2

/-- Definitional unfolding of `InformationTheory.prodDist`. -/
lemma prodDist_def {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ) :
    prodDist p q = fun k ↦ let ij := finProdFinEquiv.symm k; p ij.1 * q ij.2 := by rfl

/-- Pointwise evaluation of `InformationTheory.prodDist` at an arbitrary index `k : Fin (m * n)`. -/
@[simp, grind =]
lemma prodDist_apply {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ) (k : Fin (m * n)) :
    prodDist p q k = p (finProdFinEquiv.symm k).1 * q (finProdFinEquiv.symm k).2 := by rfl

/-- Pointwise evaluation of `InformationTheory.prodDist` at `finProdFinEquiv (i, j)`. -/
@[grind =]
lemma prodDist_finProdFinEquiv {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    prodDist p q (finProdFinEquiv (i, j)) = p i * q j := by
  rw [prodDist_apply, Equiv.symm_apply_apply]

/-- Factoring the sum of `f (prodDist p q k)` when `f` multiplies across coordinates of `p` and
`q`. -/
theorem sum_comp_prodDist {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ} (f : ℝ → ℝ)
    (hf : ∀ i j, f (p i * q j) = f (p i) * f (q j)) :
    ∑ k : Fin (m * n), f (prodDist p q k) = (∑ i : Fin m, f (p i)) * (∑ j : Fin n, f (q j)) := by
  rw [← Equiv.sum_comp finProdFinEquiv (fun k ↦ f (prodDist p q k)), Fintype.sum_prod_type]
  simp_rw [prodDist_finProdFinEquiv, hf, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The total mass of `InformationTheory.prodDist p q` is the product of the total masses of `p`
and `q`. -/
theorem sum_prodDist {m n : ℕ} (p : Fin m → ℝ) (q : Fin n → ℝ) :
    ∑ k : Fin (m * n), prodDist p q k = (∑ i : Fin m, p i) * (∑ j : Fin n, q j) :=
  sum_comp_prodDist id fun _ _ ↦ rfl

end InformationTheory

namespace ProbabilityTheory

/-- The independent product `InformationTheory.prodDist p q` of two finite probability
distributions is a probability distribution on `Fin (m * n)`. -/
theorem IsProbDist.prodDist {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    IsProbDist (InformationTheory.prodDist p q) := by
  rw [isProbDist_iff]
  refine ⟨fun k ↦ by
    rw [InformationTheory.prodDist_apply]
    exact mul_nonneg (hp.nonneg _) (hq.nonneg _), ?_⟩
  rw [InformationTheory.sum_prodDist, hp.sum_eq_one, hq.sum_eq_one, mul_one]

end ProbabilityTheory

namespace InformationTheory

section Axioms

private lemma isProbDist_uniform (n : ℕ) (hn : 0 < n) :
    IsProbDist (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by
  rw [isProbDist_iff]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n), by simp [hn0]⟩

/-- The product of uniform distributions on `Fin m` and `Fin n` is the uniform distribution on
`Fin (m * n)`. -/
theorem prodDist_uniform (m n : ℕ) :
    prodDist (fun _ : Fin m ↦ (m : ℝ)⁻¹) (fun _ : Fin n ↦ (n : ℝ)⁻¹) =
      fun _ : Fin (m * n) ↦ ((m * n : ℕ) : ℝ)⁻¹ := by
  ext k
  rw [prodDist_apply, Nat.cast_mul, mul_inv, mul_comm]

/-- A binary operation $\Phi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is a group
composition law if it is commutative, admits $0$ as a two-sided identity, and is associative
(that is, a commutative monoid law with identity $0$; global inverses on $\mathbb{R}$ are not
assumed). -/
@[ext]
structure IsGroupCompositionLaw (Φ : ℝ → ℝ → ℝ) : Prop where
  /-- Commutativity: $\Phi(x, y) = \Phi(y, x)$. -/
  comm : ∀ x y, Φ x y = Φ y x
  /-- Right identity: $\Phi(x, 0) = x$. -/
  zero_right : ∀ x, Φ x 0 = x
  /-- Associativity: $\Phi(x, \Phi(y, z)) = \Phi(\Phi(x, y), z)$. -/
  assoc : ∀ x y z, Φ x (Φ y z) = Φ (Φ x y) z

/-- Left identity of a group composition law: $\Phi(0, x) = x$. -/
theorem IsGroupCompositionLaw.zero_left {Φ : ℝ → ℝ → ℝ} (hΦ : IsGroupCompositionLaw Φ)
    (x : ℝ) : Φ 0 x = x := by
  rw [hΦ.comm, hΦ.zero_right]

/-- Rescaling a group composition law by a nonzero scalar $c \neq 0$ via
$(x, y) \mapsto c^{-1} \Phi(c x, c y)$ yields a group composition law. -/
theorem IsGroupCompositionLaw.rescaled {Φ : ℝ → ℝ → ℝ} (hΦ : IsGroupCompositionLaw Φ)
    {c : ℝ} (hc : c ≠ 0) :
    IsGroupCompositionLaw (fun x y ↦ c⁻¹ * Φ (c * x) (c * y)) where
  comm x y := by rw [hΦ.comm]
  zero_right x := by rw [mul_zero, hΦ.zero_right, inv_mul_cancel_left₀ hc]
  assoc x y z := by
    rw [mul_inv_cancel_left₀ hc, mul_inv_cancel_left₀ hc, hΦ.assoc]

/-- The first Shannon–Khinchin axiom (SK1): for every $n \in \mathbb{N}$, the functional $S$ is
continuous on the probability simplex $\{p : \mathrm{Fin}\,n \to \mathbb{R} \mid
\mathrm{IsProbDist}\,p\}$. -/
def IsSK1Continuous (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n : ℕ, ContinuousOn S {p : Fin n → ℝ | IsProbDist p}

/-- Definitional unfolding of `InformationTheory.IsSK1Continuous`. -/
lemma isSK1Continuous_def (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) :
    IsSK1Continuous S = ∀ n : ℕ, ContinuousOn S {p : Fin n → ℝ | IsProbDist p} := by rfl

/-- Characterization of `InformationTheory.IsSK1Continuous`. -/
lemma isSK1Continuous_iff {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} :
    IsSK1Continuous S ↔ ∀ n : ℕ, ContinuousOn S {p : Fin n → ℝ | IsProbDist p} := by rfl

/-- The second Shannon–Khinchin axiom (SK2): on every finite outcome space, $S$ attains its
maximum on the uniform distribution. -/
def IsSK2MaxUniform (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) : Prop :=
  ∀ {n : ℕ} {p : Fin n → ℝ}, IsProbDist p → S p ≤ S (fun _ : Fin n ↦ (n : ℝ)⁻¹)

/-- Definitional unfolding of `InformationTheory.IsSK2MaxUniform`. -/
lemma isSK2MaxUniform_def (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) :
    IsSK2MaxUniform S =
      ∀ {n : ℕ} {p : Fin n → ℝ}, IsProbDist p → S p ≤ S (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by rfl

/-- Characterization of `InformationTheory.IsSK2MaxUniform`. -/
lemma isSK2MaxUniform_iff {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} :
    IsSK2MaxUniform S ↔
      ∀ {n : ℕ} {p : Fin n → ℝ}, IsProbDist p → S p ≤ S (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by rfl

/-- The third Shannon–Khinchin axiom (SK3, expansibility): appending a zero-probability outcome
leaves $S$ unchanged. -/
def IsSK3Expansible (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) : Prop :=
  ∀ {n : ℕ} {p : Fin n → ℝ}, IsProbDist p → S (Fin.snoc p 0) = S p

/-- Definitional unfolding of `InformationTheory.IsSK3Expansible`. -/
lemma isSK3Expansible_def (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) :
    IsSK3Expansible S =
      ∀ {n : ℕ} {p : Fin n → ℝ}, IsProbDist p → S (Fin.snoc p 0) = S p := by rfl

/-- Characterization of `InformationTheory.IsSK3Expansible`. -/
lemma isSK3Expansible_iff {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} :
    IsSK3Expansible S ↔
      ∀ {n : ℕ} {p : Fin n → ℝ}, IsProbDist p → S (Fin.snoc p 0) = S p := by rfl

/-- An entropic function in the sense of Shannon–Khinchin: a functional $S$ that is nonnegative on
all finite probability distributions and satisfies (SK1), (SK2), and (SK3). -/
def IsEntropicFunction (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) : Prop :=
  (∀ {n : ℕ} {p : Fin n → ℝ}, IsProbDist p → 0 ≤ S p) ∧
    IsSK1Continuous S ∧ IsSK2MaxUniform S ∧ IsSK3Expansible S

/-- Definitional unfolding of `InformationTheory.IsEntropicFunction`. -/
lemma isEntropicFunction_def (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) :
    IsEntropicFunction S =
      ((∀ {n : ℕ} {p : Fin n → ℝ}, IsProbDist p → 0 ≤ S p) ∧
        IsSK1Continuous S ∧ IsSK2MaxUniform S ∧ IsSK3Expansible S) := by rfl

/-- Characterization of `InformationTheory.IsEntropicFunction`. -/
lemma isEntropicFunction_iff {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} :
    IsEntropicFunction S ↔
      (∀ {n : ℕ} {p : Fin n → ℝ}, IsProbDist p → 0 ≤ S p) ∧
        IsSK1Continuous S ∧ IsSK2MaxUniform S ∧ IsSK3Expansible S := by rfl

/-- Nonnegativity of an entropic function on any finite probability distribution. -/
theorem IsEntropicFunction.nonneg {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ}
    (hS : IsEntropicFunction S) {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) : 0 ≤ S p :=
  (isEntropicFunction_iff.mp hS).1 hp

/-- Projection from `InformationTheory.IsEntropicFunction` to (SK1) continuity. -/
theorem IsEntropicFunction.sk1 {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ}
    (hS : IsEntropicFunction S) : IsSK1Continuous S :=
  (isEntropicFunction_iff.mp hS).2.1

/-- Projection from `InformationTheory.IsEntropicFunction` to (SK2) uniform maximality. -/
theorem IsEntropicFunction.sk2 {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ}
    (hS : IsEntropicFunction S) : IsSK2MaxUniform S :=
  (isEntropicFunction_iff.mp hS).2.2.1

/-- Projection from `InformationTheory.IsEntropicFunction` to (SK3) expansibility. -/
theorem IsEntropicFunction.sk3 {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ}
    (hS : IsEntropicFunction S) : IsSK3Expansible S :=
  (isEntropicFunction_iff.mp hS).2.2.2

/-- Strict composability of $S$ with respect to $\Phi$: for all independent finite probability
distributions $p$ and $q$, $S(p \times q) = \Phi(S(p), S(q))$. -/
def IsStrictlyComposable (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) (Φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ},
    IsProbDist p → IsProbDist q → S (prodDist p q) = Φ (S p) (S q)

/-- Definitional unfolding of `InformationTheory.IsStrictlyComposable`. -/
lemma isStrictlyComposable_def (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) (Φ : ℝ → ℝ → ℝ) :
    IsStrictlyComposable S Φ =
      ∀ {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ},
        IsProbDist p → IsProbDist q → S (prodDist p q) = Φ (S p) (S q) := by rfl

/-- Characterization of `InformationTheory.IsStrictlyComposable`. -/
lemma isStrictlyComposable_iff {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {Φ : ℝ → ℝ → ℝ} :
    IsStrictlyComposable S Φ ↔
      ∀ {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ},
        IsProbDist p → IsProbDist q → S (prodDist p q) = Φ (S p) (S q) := by rfl

/-- Weak composability of $S$ with respect to $\Phi$: $S(u_m \times u_n) = \Phi(S(u_m), S(u_n))$
for all positive integers $m, n > 0$. -/
def IsWeaklyComposable (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) (Φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ {m n : ℕ}, 0 < m → 0 < n →
    S (prodDist (fun _ : Fin m ↦ (m : ℝ)⁻¹) (fun _ : Fin n ↦ (n : ℝ)⁻¹)) =
      Φ (S (fun _ : Fin m ↦ (m : ℝ)⁻¹)) (S (fun _ : Fin n ↦ (n : ℝ)⁻¹))

/-- Definitional unfolding of `InformationTheory.IsWeaklyComposable`. -/
lemma isWeaklyComposable_def (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) (Φ : ℝ → ℝ → ℝ) :
    IsWeaklyComposable S Φ =
      ∀ {m n : ℕ}, 0 < m → 0 < n →
        S (prodDist (fun _ : Fin m ↦ (m : ℝ)⁻¹) (fun _ : Fin n ↦ (n : ℝ)⁻¹)) =
          Φ (S (fun _ : Fin m ↦ (m : ℝ)⁻¹)) (S (fun _ : Fin n ↦ (n : ℝ)⁻¹)) := by rfl

/-- Characterization of `InformationTheory.IsWeaklyComposable`. -/
lemma isWeaklyComposable_iff {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {Φ : ℝ → ℝ → ℝ} :
    IsWeaklyComposable S Φ ↔
      ∀ {m n : ℕ}, 0 < m → 0 < n →
        S (prodDist (fun _ : Fin m ↦ (m : ℝ)⁻¹) (fun _ : Fin n ↦ (n : ℝ)⁻¹)) =
          Φ (S (fun _ : Fin m ↦ (m : ℝ)⁻¹)) (S (fun _ : Fin n ↦ (n : ℝ)⁻¹)) := by rfl

/-- Every strictly composable functional is weakly composable. -/
theorem IsStrictlyComposable.isWeaklyComposable {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ}
    {Φ : ℝ → ℝ → ℝ} (hS : IsStrictlyComposable S Φ) : IsWeaklyComposable S Φ :=
  fun hm hn ↦ isStrictlyComposable_iff.mp hS (isProbDist_uniform _ hm) (isProbDist_uniform _ hn)

/-- A group entropy with composition law $\Phi$: an entropic function satisfying (SK1)–(SK3) that
is strictly composable with respect to a group composition law $\Phi$. -/
def IsGroupEntropy (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) (Φ : ℝ → ℝ → ℝ) : Prop :=
  IsEntropicFunction S ∧ IsStrictlyComposable S Φ ∧ IsGroupCompositionLaw Φ

/-- Definitional unfolding of `InformationTheory.IsGroupEntropy`. -/
lemma isGroupEntropy_def (S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ) (Φ : ℝ → ℝ → ℝ) :
    IsGroupEntropy S Φ =
      (IsEntropicFunction S ∧ IsStrictlyComposable S Φ ∧ IsGroupCompositionLaw Φ) := by rfl

/-- Characterization of `InformationTheory.IsGroupEntropy`. -/
@[simp, grind =]
lemma isGroupEntropy_iff {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {Φ : ℝ → ℝ → ℝ} :
    IsGroupEntropy S Φ ↔
      IsEntropicFunction S ∧ IsStrictlyComposable S Φ ∧ IsGroupCompositionLaw Φ := by rfl

/-- Projection from `InformationTheory.IsGroupEntropy` to `InformationTheory.IsEntropicFunction`. -/
theorem IsGroupEntropy.isEntropicFunction {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hS : IsGroupEntropy S Φ) : IsEntropicFunction S := (isGroupEntropy_iff.mp hS).1

/-- Nonnegativity of a group entropy on any finite probability distribution. -/
theorem IsGroupEntropy.nonneg {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hS : IsGroupEntropy S Φ) {n : ℕ} {p : Fin n → ℝ} (hp : IsProbDist p) : 0 ≤ S p :=
  hS.isEntropicFunction.nonneg hp

/-- Continuity (SK1) of a group entropy. -/
theorem IsGroupEntropy.sk1 {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hS : IsGroupEntropy S Φ) : IsSK1Continuous S := hS.isEntropicFunction.sk1

/-- Uniform maximality (SK2) of a group entropy. -/
theorem IsGroupEntropy.sk2 {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hS : IsGroupEntropy S Φ) : IsSK2MaxUniform S := hS.isEntropicFunction.sk2

/-- Expansibility (SK3) of a group entropy. -/
theorem IsGroupEntropy.sk3 {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hS : IsGroupEntropy S Φ) : IsSK3Expansible S := hS.isEntropicFunction.sk3

/-- Strict composability of a group entropy. -/
theorem IsGroupEntropy.isStrictlyComposable {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hS : IsGroupEntropy S Φ) : IsStrictlyComposable S Φ := (isGroupEntropy_iff.mp hS).2.1

/-- Weak composability of a group entropy. -/
theorem IsGroupEntropy.isWeaklyComposable {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hS : IsGroupEntropy S Φ) : IsWeaklyComposable S Φ :=
  IsStrictlyComposable.isWeaklyComposable hS.isStrictlyComposable

/-- Group composition law associated with a group entropy. -/
theorem IsGroupEntropy.isGroupCompositionLaw {S : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hS : IsGroupEntropy S Φ) : IsGroupCompositionLaw Φ := (isGroupEntropy_iff.mp hS).2.2

end Axioms

/-! ### 2. Shannon, Tsallis, and $Z$-entropies as group entropies -/

section EntropyInstances

/-- Addition $(x, y) \mapsto x + y$ is a group composition law. -/
theorem isGroupCompositionLaw_add : IsGroupCompositionLaw (fun x y : ℝ ↦ x + y) where
  comm := add_comm
  zero_right := add_zero
  assoc x y z := (add_assoc x y z).symm

/-- The Tsallis composition law $(x, y) \mapsto x + y + (1 - q) x y$ is a group composition law for
every $q \in \mathbb{R}$. -/
theorem isGroupCompositionLaw_tsallis (q : ℝ) :
    IsGroupCompositionLaw (fun x y : ℝ ↦ x + y + (1 - q) * x * y) where
  comm x y := by ring
  zero_right x := by ring
  assoc x y z := by ring

private lemma mul_log_mul_eq (a b : ℝ) :
    (a * b) * Real.log (a * b) = (a * Real.log a) * b + a * (b * Real.log b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [Real.log_mul ha hb]
  ring

/-- Additivity of `InformationTheory.finiteShannonEntropy` on independent product distributions. -/
theorem finiteShannonEntropy_prodDist {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    finiteShannonEntropy (prodDist p q) = finiteShannonEntropy p + finiteShannonEntropy q := by
  rw [finiteShannonEntropy_def, finiteShannonEntropy_def, finiteShannonEntropy_def,
    ← Equiv.sum_comp finProdFinEquiv (fun k ↦ prodDist p q k * Real.log (prodDist p q k))]
  simp only [prodDist_finProdFinEquiv, Fintype.sum_prod_type, mul_log_mul_eq,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp.sum_eq_one, hq.sum_eq_one,
    mul_one, one_mul]
  ring

private lemma isSK1Continuous_finiteShannonEntropy :
    IsSK1Continuous (fun {n} ↦ finiteShannonEntropy (X := Fin n)) := by
  rw [isSK1Continuous_iff]
  intro n
  have hcont : Continuous (fun p : Fin n → ℝ ↦ finiteShannonEntropy p) := by
    simp_rw [funext (finiteShannonEntropy_def (X := Fin n))]
    exact (continuous_finsetSum Finset.univ fun i _ ↦
      Real.continuous_mul_log.comp (continuous_apply i)).neg
  exact hcont.continuousOn

private lemma isSK2MaxUniform_finiteShannonEntropy :
    IsSK2MaxUniform (fun {n} ↦ finiteShannonEntropy (X := Fin n)) := by
  rw [isSK2MaxUniform_iff]
  intro n p hp
  have _ : Nonempty (Fin n) := hp.nonempty
  have hle := finiteShannonEntropy_le_log_card hp
  have hunif : finiteShannonEntropy (fun _ : Fin n ↦ (n : ℝ)⁻¹) = Real.log n := by
    have hn0 : (n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by simpa using Fintype.card_ne_zero (α := Fin n))
    rw [finiteShannonEntropy_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Real.log_inv]
    field_simp [hn0]
  simpa [hunif] using hle

private lemma isSK3Expansible_finiteShannonEntropy :
    IsSK3Expansible (fun {n} ↦ finiteShannonEntropy (X := Fin n)) := by
  rw [isSK3Expansible_iff]
  intro n p _
  rw [finiteShannonEntropy_def, finiteShannonEntropy_def, Fin.sum_univ_castSucc]
  simp

/-- Natural-base discrete Shannon entropy `InformationTheory.finiteShannonEntropy` is a group
entropy with respect to the additive composition law. -/
theorem isGroupEntropy_finiteShannonEntropy :
    IsGroupEntropy finiteShannonEntropy (fun x y : ℝ ↦ x + y) := by
  rw [isGroupEntropy_iff, isEntropicFunction_iff, isStrictlyComposable_iff]
  exact ⟨⟨fun hp ↦ finiteShannonEntropy_nonneg hp, isSK1Continuous_finiteShannonEntropy,
      isSK2MaxUniform_finiteShannonEntropy, isSK3Expansible_finiteShannonEntropy⟩,
    fun hp hq ↦ finiteShannonEntropy_prodDist hp hq, isGroupCompositionLaw_add⟩

/-- Nonadditive composability of `InformationTheory.tsallisEntropy` on independent product
distributions for every real order $q \in \mathbb{R}$. -/
theorem tsallisEntropy_prodDist (q : ℝ) {m n : ℕ} {p : Fin m → ℝ} {r : Fin n → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) :
    tsallisEntropy q (prodDist p r) =
      tsallisEntropy q p + tsallisEntropy q r +
        (1 - q) * tsallisEntropy q p * tsallisEntropy q r := by
  by_cases hq : q = 1
  · subst hq
    simp [finiteShannonEntropy_prodDist hp hr]
  · have hsum : ∑ k : Fin (m * n), (prodDist p r k) ^ q =
        (∑ i : Fin m, (p i) ^ q) * (∑ j : Fin n, (r j) ^ q) :=
      sum_comp_prodDist (fun x ↦ x ^ q) fun i j ↦ Real.mul_rpow (hp.nonneg i) (hr.nonneg j)
    rw [tsallisEntropy_of_ne_one hq, tsallisEntropy_of_ne_one hq, tsallisEntropy_of_ne_one hq, hsum]
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    field_simp [hq1]
    ring

private lemma continuousOn_rpow_Ici {q : ℝ} (hq : 0 < q) :
    ContinuousOn (fun x : ℝ ↦ x ^ q) (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · exact (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).continuousWithinAt
  · exact (Real.continuousAt_rpow_const x q (Or.inl hxpos.ne')).continuousWithinAt

private lemma continuousOn_sum_rpow_probDist {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ContinuousOn (fun p : Fin n → ℝ ↦ ∑ i : Fin n, (p i) ^ α)
      {p : Fin n → ℝ | IsProbDist p} :=
  continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuousOn_rpow_Ici hα).comp (continuous_apply i).continuousOn fun _ hp ↦ hp.nonneg i

private lemma sum_rpow_pos_of_isProbDist {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p)
    (α : ℝ) : 0 < ∑ i : ι, (p i) ^ α := by
  obtain ⟨i₀, hi₀⟩ := hp.exists_pos
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi₀ α)
    (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hp.nonneg i) α) (Finset.mem_univ i₀))

private lemma sum_snoc_zero_rpow {n : ℕ} (p : Fin n → ℝ) {α : ℝ} (hα : 0 < α) :
    ∑ i : Fin (n + 1), (Fin.snoc p 0 i) ^ α = ∑ i : Fin n, (p i) ^ α := by
  rw [Fin.sum_univ_castSucc]
  simp [Real.zero_rpow hα.ne']

/-- For every positive order $q > 0$, Tsallis entropy `InformationTheory.tsallisEntropy q` is a
group entropy with composition law $(x, y) \mapsto x + y + (1 - q) x y$. -/
theorem isGroupEntropy_tsallisEntropy {q : ℝ} (hq : 0 < q) :
    IsGroupEntropy (tsallisEntropy q) (fun x y : ℝ ↦ x + y + (1 - q) * x * y) := by
  rw [isGroupEntropy_iff, isEntropicFunction_iff, isSK1Continuous_iff, isSK2MaxUniform_iff,
    isSK3Expansible_iff, isStrictlyComposable_iff]
  refine ⟨⟨fun hp ↦ tsallisEntropy_nonneg hq hp, ?_, ?_, ?_⟩,
    fun hp hr ↦ tsallisEntropy_prodDist q hp hr, isGroupCompositionLaw_tsallis q⟩
  · intro n
    by_cases hq1 : q = 1
    · subst hq1
      exact (isSK1Continuous_iff.mp isSK1Continuous_finiteShannonEntropy n).congr
        fun p _ ↦ tsallisEntropy_one p
    · have hcongr : Set.EqOn (fun p : Fin n → ℝ ↦ tsallisEntropy q p)
          (fun p : Fin n → ℝ ↦ (1 - ∑ i : Fin n, (p i) ^ q) / (q - 1))
          {p : Fin n → ℝ | IsProbDist p} := fun p _ ↦ tsallisEntropy_of_ne_one hq1 p
      refine ContinuousOn.congr ?_ hcongr
      exact (continuousOn_const.sub (continuousOn_sum_rpow_probDist hq n)).div_const (q - 1)
  · intro n p hp
    have _ : Nonempty (Fin n) := hp.nonempty
    rcases lt_trichotomy q 1 with hlt | rfl | hgt
    · have hle := tsallisEntropy_le_uniform_of_lt_one hq hlt hp
      have hunif := tsallisEntropy_uniform (X := Fin n) hlt.ne
      rw [Fintype.card_fin] at hle hunif
      have heq : ((n : ℝ) ^ (1 - q) - 1) / (1 - q) = (1 - (n : ℝ) ^ (1 - q)) / (q - 1) := by
        have h1 : 1 - q ≠ 0 := sub_ne_zero.mpr hlt.ne.symm
        have h2 : q - 1 ≠ 0 := sub_ne_zero.mpr hlt.ne
        field_simp [h1, h2]; ring
      rw [hunif, ← heq]
      exact hle
    · simpa only [tsallisEntropy_one] using
        isSK2MaxUniform_iff.mp isSK2MaxUniform_finiteShannonEntropy hp
    · have hle := tsallisEntropy_le_uniform_of_one_lt hgt hp
      have hunif := tsallisEntropy_uniform (X := Fin n) hgt.ne'
      rw [Fintype.card_fin] at hle hunif
      rwa [hunif]
  · intro n p _
    by_cases hq1 : q = 1
    · subst hq1
      rw [tsallisEntropy_one, tsallisEntropy_one, finiteShannonEntropy_def,
        finiteShannonEntropy_def, Fin.sum_univ_castSucc]
      simp
    · rw [tsallisEntropy_of_ne_one hq1, tsallisEntropy_of_ne_one hq1, sum_snoc_zero_rpow p hq]

/-- Tempesta's $Z$-entropy $Z_{g, \alpha}(p) = (1 - \alpha)^{-1} g(\sum_i p_i^\alpha)$ on a finite
type $\iota$ for a generalized logarithm $g : \mathbb{R} \to \mathbb{R}$ and order $\alpha \in
\mathbb{R}$. -/
def zEntropy {ι : Type*} [Fintype ι] (logG : ℝ → ℝ) (α : ℝ) (p : ι → ℝ) : ℝ :=
  (1 - α)⁻¹ * logG (∑ i : ι, (p i) ^ α)

/-- Definitional unfolding of `InformationTheory.zEntropy`. -/
lemma zEntropy_def {ι : Type*} [Fintype ι] (logG : ℝ → ℝ) (α : ℝ) (p : ι → ℝ) :
    zEntropy logG α p = (1 - α)⁻¹ * logG (∑ i : ι, (p i) ^ α) := by rfl

/-- Permutation invariance of `InformationTheory.zEntropy` along a bijection. -/
theorem zEntropy_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (logG : ℝ → ℝ) (α : ℝ)
    (e : ι ≃ κ) (p : κ → ℝ) :
    zEntropy logG α (p ∘ e) = zEntropy logG α p := by
  simp only [zEntropy_def, Function.comp_apply]
  rw [Equiv.sum_comp e fun j ↦ (p j) ^ α]

/-- For $\alpha > 0$ and $g(1) = 0$, a Dirac point mass has zero $Z$-entropy. -/
@[simp, grind =]
theorem zEntropy_pi_single {ι : Type*} [Fintype ι] [DecidableEq ι] {logG : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (h1 : logG 1 = 0) (a : ι) :
    zEntropy logG α (Pi.single a (1 : ℝ)) = 0 := by
  rw [zEntropy_def]
  have hsum : ∑ i : ι, ((Pi.single a (1 : ℝ) : ι → ℝ) i) ^ α = 1 := by
    rw [Fintype.sum_eq_single a fun i hi ↦ by simp [hi, Real.zero_rpow hα.ne']]; simp
  rw [hsum, h1, mul_zero]

/-- Value of `InformationTheory.zEntropy` at the uniform distribution on a nonempty finite type. -/
theorem zEntropy_uniform {ι : Type*} [Fintype ι] [Nonempty ι] (logG : ℝ → ℝ) (α : ℝ) :
    zEntropy logG α (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) =
      (1 - α)⁻¹ * logG ((Fintype.card ι : ℝ) ^ (1 - α)) := by
  rw [zEntropy_def]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ _ : ι, ((Fintype.card ι : ℝ)⁻¹) ^ α = (Fintype.card ι : ℝ) ^ (1 - α) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.inv_rpow hcard.le,
      ← Real.rpow_neg hcard.le, show (1 : ℝ) - α = 1 + (-α) by ring, Real.rpow_add hcard,
      Real.rpow_one]
  rw [hsum]

/-- Nonnegativity of `InformationTheory.zEntropy` for $\alpha > 0$ ($\alpha \ne 1$) when $g$ is
strictly increasing on $(0, \infty)$ with $g(1) = 0$. -/
theorem zEntropy_nonneg {ι : Type*} [Fintype ι] {logG : ℝ → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hmono : StrictMonoOn logG (Set.Ioi 0)) (h1 : logG 1 = 0)
    {p : ι → ℝ} (hp : IsProbDist p) : 0 ≤ zEntropy logG α p := by
  rw [zEntropy_def]
  have hpos : 0 < ∑ i : ι, (p i) ^ α := sum_rpow_pos_of_isProbDist hp α
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hsum : 1 ≤ ∑ i : ι, (p i) ^ α := hp.sum_eq_one ▸ Finset.sum_le_sum fun i _ ↦ by
      rcases eq_or_lt_of_le (hp.nonneg i) with hi0 | hipos
      · simp [← hi0, Real.zero_rpow hα0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hipos (hp.le_one i) hlt.le
    have hlog : 0 ≤ logG (∑ i : ι, (p i) ^ α) :=
      h1 ▸ hmono.monotoneOn (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hpos) hsum
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) hlog
  · have hsum : ∑ i : ι, (p i) ^ α ≤ 1 := hp.sum_eq_one ▸ Finset.sum_le_sum fun i _ ↦ by
      rcases eq_or_lt_of_le (hp.nonneg i) with hi0 | hipos
      · simp [← hi0, Real.zero_rpow hα0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hipos (hp.le_one i) hgt.le
    have hlog : logG (∑ i : ι, (p i) ^ α) ≤ 0 :=
      h1 ▸ hmono.monotoneOn (Set.mem_Ioi.mpr hpos) (Set.mem_Ioi.mpr zero_lt_one) hsum
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (by linarith)) hlog

/-- Continuity (SK1) of `InformationTheory.zEntropy` for $\alpha > 0$ when $g$ is continuous on
$(0, \infty)$. -/
theorem isSK1Continuous_zEntropy {logG : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hcont : ContinuousOn logG (Set.Ioi 0)) :
    IsSK1Continuous (fun {n} ↦ zEntropy (ι := Fin n) logG α) := by
  rw [isSK1Continuous_iff]
  intro n
  have hcomp : ContinuousOn (fun p : Fin n → ℝ ↦ logG (∑ i : Fin n, (p i) ^ α))
      {p : Fin n → ℝ | IsProbDist p} :=
    hcont.comp (continuousOn_sum_rpow_probDist hα n) fun p hp ↦
      Set.mem_Ioi.mpr (sum_rpow_pos_of_isProbDist hp α)
  exact (continuousOn_const.mul hcomp).congr fun p _ ↦ zEntropy_def logG α p

/-- Uniform maximality (SK2) of `InformationTheory.zEntropy` for $\alpha > 0$ ($\alpha \ne 1$)
when $g$ is strictly increasing on $(0, \infty)$. -/
theorem isSK2MaxUniform_zEntropy {logG : ℝ → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hmono : StrictMonoOn logG (Set.Ioi 0)) :
    IsSK2MaxUniform (fun {n} ↦ zEntropy (ι := Fin n) logG α) := by
  rw [isSK2MaxUniform_iff]
  intro n p hp
  have _ : Nonempty (Fin n) := hp.nonempty
  have hn_pos : 0 < n := by simpa using Fintype.card_pos (α := Fin n)
  have hcard : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hunif : IsProbDist (fun _ : Fin n ↦ (n : ℝ)⁻¹) := isProbDist_uniform n hn_pos
  have hpos_p : 0 < ∑ i : Fin n, (p i) ^ α := sum_rpow_pos_of_isProbDist hp α
  have hpos_u : 0 < ∑ _ : Fin n, ((n : ℝ)⁻¹) ^ α := sum_rpow_pos_of_isProbDist hunif α
  have hsum_unif : ∑ _ : Fin n, ((n : ℝ)⁻¹) ^ α = (n : ℝ) ^ (1 - α) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.inv_rpow hcard.le, ← Real.rpow_neg hcard.le, show (1 : ℝ) - α = 1 + (-α) by ring,
      Real.rpow_add hcard, Real.rpow_one]
  have hw_sum : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by simp [hcard.ne']
  have hw_p : ∑ i : Fin n, ((n : ℝ)⁻¹) • p i = (n : ℝ)⁻¹ := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hp.sum_eq_one, mul_one]
  rw [zEntropy_def, zEntropy_def]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hj := (Real.concaveOn_rpow hα0.le hlt.le).le_map_sum
      (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := p)
      (fun _ _ ↦ inv_nonneg.mpr hcard.le) hw_sum (fun i _ ↦ hp.nonneg i)
    rw [hw_p] at hj
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hcard.le
    rw [mul_inv_cancel_left₀ hcard.ne'] at hmul
    have hsum_le : ∑ i : Fin n, (p i) ^ α ≤ ∑ _ : Fin n, ((n : ℝ)⁻¹) ^ α := by
      rw [hsum_unif]
      simpa [← hsum_unif] using hmul
    exact mul_le_mul_of_nonneg_left
      (hmono.monotoneOn (Set.mem_Ioi.mpr hpos_p) (Set.mem_Ioi.mpr hpos_u) hsum_le)
      (inv_nonneg.mpr (by linarith))
  · have hj := (convexOn_rpow hgt.le).map_sum_le
      (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := p)
      (fun _ _ ↦ inv_nonneg.mpr hcard.le) hw_sum (fun i _ ↦ hp.nonneg i)
    rw [hw_p] at hj
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hcard.le
    rw [mul_inv_cancel_left₀ hcard.ne'] at hmul
    have hle_sum : ∑ _ : Fin n, ((n : ℝ)⁻¹) ^ α ≤ ∑ i : Fin n, (p i) ^ α := by
      rw [hsum_unif]
      simpa [← hsum_unif] using hmul
    exact mul_le_mul_of_nonpos_left
      (hmono.monotoneOn (Set.mem_Ioi.mpr hpos_u) (Set.mem_Ioi.mpr hpos_p) hle_sum)
      (inv_nonpos.mpr (by linarith))

/-- Expansibility (SK3) of `InformationTheory.zEntropy` for $\alpha > 0$. -/
theorem isSK3Expansible_zEntropy (logG : ℝ → ℝ) {α : ℝ} (hα : 0 < α) :
    IsSK3Expansible (fun {n} ↦ zEntropy (ι := Fin n) logG α) := by
  rw [isSK3Expansible_iff]
  intro n p _
  rw [zEntropy_def, zEntropy_def, sum_snoc_zero_rpow p hα]

/-- For $\alpha > 0$ ($\alpha \ne 1$) and $g$ continuous and strictly increasing on $(0, \infty)$
with $g(1) = 0$, `InformationTheory.zEntropy logG α` is an entropic function. -/
theorem isEntropicFunction_zEntropy {logG : ℝ → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hcont : ContinuousOn logG (Set.Ioi 0)) (hmono : StrictMonoOn logG (Set.Ioi 0))
    (h1 : logG 1 = 0) :
    IsEntropicFunction (fun {n} ↦ zEntropy (ι := Fin n) logG α) := by
  rw [isEntropicFunction_iff]
  exact ⟨fun hp ↦ zEntropy_nonneg hα0 hα1 hmono h1 hp, isSK1Continuous_zEntropy hα0 hcont,
    isSK2MaxUniform_zEntropy hα0 hα1 hmono, isSK3Expansible_zEntropy logG hα0⟩

/-- Composability identity for `InformationTheory.zEntropy` on independent product distributions
when $g(x y) = \Phi(g(x), g(y))$ for $x, y > 0$. -/
theorem zEntropy_prodDist {logG : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {α : ℝ} (hα1 : α ≠ 1)
    (hmul : ∀ x y, 0 < x → 0 < y → logG (x * y) = Φ (logG x) (logG y))
    {m n : ℕ} {p : Fin m → ℝ} {q : Fin n → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    zEntropy logG α (prodDist p q) =
      (1 - α)⁻¹ * Φ ((1 - α) * zEntropy logG α p) ((1 - α) * zEntropy logG α q) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hp_pos : 0 < ∑ i : Fin m, (p i) ^ α := sum_rpow_pos_of_isProbDist hp α
  have hq_pos : 0 < ∑ j : Fin n, (q j) ^ α := sum_rpow_pos_of_isProbDist hq α
  have hsum : ∑ k : Fin (m * n), (prodDist p q k) ^ α =
      (∑ i : Fin m, (p i) ^ α) * (∑ j : Fin n, (q j) ^ α) :=
    sum_comp_prodDist (fun x ↦ x ^ α) fun i j ↦ Real.mul_rpow (hp.nonneg i) (hq.nonneg j)
  rw [zEntropy_def, zEntropy_def, zEntropy_def, hsum, hmul _ _ hp_pos hq_pos,
    mul_inv_cancel_left₀ h1α, mul_inv_cancel_left₀ h1α]

/-- Strict composability of `InformationTheory.zEntropy` under the $(1 - \alpha)$-rescaled
composition law. -/
theorem isStrictlyComposable_zEntropy {logG : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {α : ℝ} (hα1 : α ≠ 1)
    (hmul : ∀ x y, 0 < x → 0 < y → logG (x * y) = Φ (logG x) (logG y)) :
    IsStrictlyComposable (fun {n} ↦ zEntropy (ι := Fin n) logG α)
      (fun u v ↦ (1 - α)⁻¹ * Φ ((1 - α) * u) ((1 - α) * v)) := by
  rw [isStrictlyComposable_iff]
  exact fun hp hq ↦ zEntropy_prodDist hα1 hmul hp hq

/-- Group entropy theorem for `InformationTheory.zEntropy`: if $\alpha > 0$ ($\alpha \ne 1$),
$\Phi$ is a group composition law, and $g : \mathbb{R} \to \mathbb{R}$ is continuous and strictly
increasing on $(0, \infty)$ with $g(1) = 0$ and $g(x y) = \Phi(g(x), g(y))$ for $x, y > 0$, then
`InformationTheory.zEntropy logG α` is a group entropy with respect to the $(1 - \alpha)$-rescaled
group composition law. -/
theorem isGroupEntropy_zEntropy {logG : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hΦ : IsGroupCompositionLaw Φ)
    (hcont : ContinuousOn logG (Set.Ioi 0)) (hmono : StrictMonoOn logG (Set.Ioi 0))
    (h1 : logG 1 = 0) (hmul : ∀ x y, 0 < x → 0 < y → logG (x * y) = Φ (logG x) (logG y)) :
    IsGroupEntropy (zEntropy logG α)
      (fun u v ↦ (1 - α)⁻¹ * Φ ((1 - α) * u) ((1 - α) * v)) := by
  rw [isGroupEntropy_iff]
  exact ⟨isEntropicFunction_zEntropy hα0 hα1 hcont hmono h1,
    isStrictlyComposable_zEntropy hα1 hmul, hΦ.rescaled (sub_ne_zero.mpr hα1.symm)⟩

/-- Specialization of `InformationTheory.isGroupEntropy_zEntropy` when the $(1 - \alpha)$-rescaled
composition law simplifies to $\Psi$ (such as $\Psi(u, v) = u + v$ for Rényi entropy). -/
theorem isGroupEntropy_zEntropy_of_mul_eq {logG : ℝ → ℝ} {Φ Ψ : ℝ → ℝ → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hΨ : IsGroupCompositionLaw Ψ)
    (hcont : ContinuousOn logG (Set.Ioi 0)) (hmono : StrictMonoOn logG (Set.Ioi 0))
    (h1 : logG 1 = 0) (hmul : ∀ x y, 0 < x → 0 < y → logG (x * y) = Φ (logG x) (logG y))
    (hres : ∀ u v, (1 - α)⁻¹ * Φ ((1 - α) * u) ((1 - α) * v) = Ψ u v) :
    IsGroupEntropy (zEntropy logG α) Ψ := by
  rw [isGroupEntropy_iff, isStrictlyComposable_iff]
  refine ⟨isEntropicFunction_zEntropy hα0 hα1 hcont hmono h1, ?_, hΨ⟩
  intro m n p q hp hq
  rw [zEntropy_prodDist hα1 hmul hp hq, hres]

/-- For $0 < \alpha < 1$, if $g$ is strictly increasing and concave on $(0, \infty)$, then
`InformationTheory.zEntropy logG α` is concave on the set of nonnegative vectors with at least one
positive coordinate (and in particular on finite probability distributions). -/
theorem concaveOn_zEntropy {ι : Type*} [Fintype ι] {logG : ℝ → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hmono : StrictMonoOn logG (Set.Ioi 0)) (hconc : ConcaveOn ℝ (Set.Ioi 0) logG) :
    ConcaveOn ℝ {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∃ i, 0 < p i} (zEntropy logG α) := by
  set D : Set (ι → ℝ) := {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∃ i, 0 < p i}
  have hD_conv : Convex ℝ D := by
    intro u hu v hv a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
    rcases eq_or_lt_of_le ha with rfl | hapos
    · rw [zero_add] at hab
      obtain ⟨i₀, hi₀⟩ := hv.2
      exact ⟨i₀, by simp [hab, hi₀]⟩
    · obtain ⟨i₀, hi₀⟩ := hu.2
      exact ⟨i₀, add_pos_of_pos_of_nonneg (mul_pos hapos hi₀) (mul_nonneg hb (hv.1 i₀))⟩
  have hsum_pos : ∀ p ∈ D, 0 < ∑ i : ι, (p i) ^ α := by
    intro p ⟨hp0, ⟨i₀, hi₀⟩⟩
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi₀ α)
      (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hp0 i) α) (Finset.mem_univ i₀))
  have hsum_conc : ConcaveOn ℝ D (fun p : ι → ℝ ↦ ∑ i : ι, (p i) ^ α) := by
    refine ⟨hD_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [smul_eq_mul] using
      (Real.concaveOn_rpow hα0.le hα1.le).2 (hu.1 i) (hv.1 i) ha hb hab
  refine ⟨hD_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hu_pos : ∑ i : ι, (u i) ^ α ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (hsum_pos u hu)
  have hv_pos : ∑ i : ι, (v i) ^ α ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (hsum_pos v hv)
  have huv_pos : a * (∑ i : ι, (u i) ^ α) + b * (∑ i : ι, (v i) ^ α) ∈ Set.Ioi 0 :=
    convex_Ioi (0 : ℝ) hu_pos hv_pos ha hb hab
  have hle1 : a * logG (∑ i : ι, (u i) ^ α) + b * logG (∑ i : ι, (v i) ^ α) ≤
      logG (a * (∑ i : ι, (u i) ^ α) + b * (∑ i : ι, (v i) ^ α)) :=
    hconc.2 hu_pos hv_pos ha hb hab
  have hle2 : logG (a * (∑ i : ι, (u i) ^ α) + b * (∑ i : ι, (v i) ^ α)) ≤
      logG (∑ i : ι, ((a • u + b • v) i) ^ α) :=
    hmono.monotoneOn huv_pos (Set.mem_Ioi.mpr (hsum_pos _ (hD_conv hu hv ha hb hab)))
      (by simpa [smul_eq_mul] using hsum_conc.2 hu hv ha hb hab)
  rw [zEntropy_def, zEntropy_def, zEntropy_def, smul_eq_mul, smul_eq_mul]
  have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (by linarith)
  calc a * ((1 - α)⁻¹ * logG (∑ i : ι, (u i) ^ α)) +
        b * ((1 - α)⁻¹ * logG (∑ i : ι, (v i) ^ α))
      = (1 - α)⁻¹ * (a * logG (∑ i : ι, (u i) ^ α) + b * logG (∑ i : ι, (v i) ^ α)) := by ring
    _ ≤ (1 - α)⁻¹ * logG (∑ i : ι, ((a • u + b • v) i) ^ α) :=
      mul_le_mul_of_nonneg_left (hle1.trans hle2) h1α

end EntropyInstances

/-! ### 3. Formal group law transport and Lazard ring classification -/

section FormalGroups

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Transporting the additive formal group law $\mathbb{G}_a$ along the inverse $G = H^{-1}$ of a
formal coordinate $H$ produces a commutative formal group law $G \bullet \mathbb{G}_a$. -/
theorem isComm_inv_smul_additive (H : TauCeti.FormalCoordinate R) :
    (H⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup R)).IsComm :=
  inferInstance

/-- The power series of $H^{-1} \bullet \mathbb{G}_a$ equals $H^{-1}(H(X_0) + H(X_1))$. -/
theorem inv_smul_additive_toPowerSeries (H : TauCeti.FormalCoordinate R) :
    (H⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup R)).toPowerSeries =
      H⁻¹.toPowerSeries.subst
        (H.toPowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) +
          H.toPowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) := by
  have hX0 : PowerSeries.HasSubst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) :=
    PowerSeries.HasSubst.X 0
  have hX1 : PowerSeries.HasSubst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) :=
    PowerSeries.HasSubst.X 1
  have hpair := MvPowerSeries.hasSubst_finTwo (H.hasSubst_subst hX0) (H.hasSubst_subst hX1)
  rw [FormalGroup.smul_toPowerSeries, inv_inv, FormalGroup.𝔾ₐ_toPowerSeries,
    MvPowerSeries.subst_add hpair, MvPowerSeries.subst_X hpair, MvPowerSeries.subst_X hpair]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- A formal coordinate $H$ linearizes the transported formal group law $F = H^{-1} \bullet
\mathbb{G}_a$ via $H(F(X_0, X_1)) = H(X_0) + H(X_1)$. -/
theorem subst_inv_smul_additive_toPowerSeries (H : TauCeti.FormalCoordinate R) :
    H.toPowerSeries.subst (H⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup R)).toPowerSeries =
      H.toPowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) +
        H.toPowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) := by
  rw [inv_smul_additive_toPowerSeries]
  have hs : PowerSeries.HasSubst
      (H.toPowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) +
        H.toPowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)) := by
    refine .of_constantCoeff_zero ?_
    rw [map_add,
      PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X 0) _
        H.constantCoeff_toPowerSeries,
      PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X 1) _
        H.constantCoeff_toPowerSeries,
      add_zero]
  exact H.subst_subst_inv hs

/-- Every commutative one-dimensional formal group law over $R$ is the base change of the
universal formal group law `TauCeti.LazardRing.formalGroup` along a unique ring homomorphism
`TauCeti.LazardRing →+* R`. -/
theorem existsUnique_lazardRingHom (F : FormalGroup R) [F.IsComm] :
    ∃! φ : TauCeti.LazardRing →+* R, TauCeti.LazardRing.formalGroup.map φ = F := by
  refine ⟨TauCeti.LazardRing.lift ⟨F, inferInstance⟩,
    TauCeti.LazardRing.map_lift ⟨F, inferInstance⟩, fun ψ hψ ↦ ?_⟩
  exact TauCeti.LazardRing.hom_ext
    (hψ.trans (TauCeti.LazardRing.map_lift ⟨F, inferInstance⟩).symm)

/-- The Lazard classifying homomorphism attached to $H^{-1} \bullet \mathbb{G}_a$ recovers
$H^{-1} \bullet \mathbb{G}_a$ by base change of the universal formal group law. -/
theorem lazardRing_map_lift_inv_smul_additive (H : TauCeti.FormalCoordinate R) :
    TauCeti.LazardRing.formalGroup.map
        (TauCeti.LazardRing.lift ⟨H⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup R), inferInstance⟩) =
      H⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup R) :=
  TauCeti.LazardRing.map_lift ⟨H⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup R), inferInstance⟩

/-- Any ring homomorphism out of `TauCeti.LazardRing` whose base change of
`TauCeti.LazardRing.formalGroup` equals $H^{-1} \bullet \mathbb{G}_a$ coincides with
`TauCeti.LazardRing.lift`. -/
theorem lazardRing_lift_inv_smul_additive_unique (H : TauCeti.FormalCoordinate R)
    {φ : TauCeti.LazardRing →+* R}
    (hφ : TauCeti.LazardRing.formalGroup.map φ = H⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup R)) :
    φ = TauCeti.LazardRing.lift ⟨H⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup R), inferInstance⟩ :=
  TauCeti.LazardRing.hom_ext (hφ.trans (lazardRing_map_lift_inv_smul_additive H).symm)

/-- Naturality of the Lazard classifying homomorphism of $H^{-1} \bullet \mathbb{G}_a$ under base
change along a ring homomorphism $f : R \to+* S$. -/
theorem lazardRing_lift_inv_smul_additive_map (f : R →+* S) (H : TauCeti.FormalCoordinate R) :
    TauCeti.LazardRing.lift
        ⟨(TauCeti.FormalCoordinate.map f H)⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup S),
          inferInstance⟩ =
      f.comp (TauCeti.LazardRing.lift
        ⟨H⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup R), inferInstance⟩) := by
  have hmap : (TauCeti.FormalCoordinate.map f H)⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup S) =
      (H⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup R)).map f := by
    rw [FormalGroup.map_smul, FormalGroup.map_𝔾ₐ, map_inv]
  refine TauCeti.LazardRing.hom_ext ?_
  rw [lazardRing_map_lift_inv_smul_additive, hmap, ← FormalGroup.map_comp,
    lazardRing_map_lift_inv_smul_additive]

end FormalGroups

/-! ### 4. Group logarithms, group exponentials, and inverse concavity–convexity duality -/

section GroupLogExp

/-- The group logarithm $\log_G(x) = G(\ln x)$ induced by a generator $G : \mathbb{R} \to
\mathbb{R}$. -/
def groupLog (G : ℝ → ℝ) (x : ℝ) : ℝ := G (Real.log x)

/-- Definitional unfolding of `InformationTheory.groupLog`. -/
lemma groupLog_def (G : ℝ → ℝ) (x : ℝ) : groupLog G x = G (Real.log x) := by rfl

/-- The group exponential $\exp_{G^{-1}}(y) = \exp(G^{-1}(y))$ induced by an inverse generator
$G^{-1} : \mathbb{R} \to \mathbb{R}$. -/
def groupExp (Ginv : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp (Ginv y)

/-- Definitional unfolding of `InformationTheory.groupExp`. -/
lemma groupExp_def (Ginv : ℝ → ℝ) (y : ℝ) : groupExp Ginv y = Real.exp (Ginv y) := by rfl

/-- Normalization $\log_G(1) = 0$ whenever $G(0) = 0$. -/
@[simp, grind =]
theorem groupLog_one {G : ℝ → ℝ} (hG : G 0 = 0) : groupLog G 1 = 0 := by
  rw [groupLog_def, Real.log_one, hG]

/-- Normalization $\exp_{G^{-1}}(0) = 1$ whenever $G^{-1}(0) = 0$. -/
@[simp, grind =]
theorem groupExp_zero {Ginv : ℝ → ℝ} (hGinv : Ginv 0 = 0) : groupExp Ginv 0 = 1 := by
  rw [groupExp_def, hGinv, Real.exp_zero]

/-- Positivity of the group exponential $\exp_{G^{-1}}(y) > 0$ for all $y \in \mathbb{R}$. -/
theorem groupExp_pos (Ginv : ℝ → ℝ) (y : ℝ) : 0 < groupExp Ginv y := by
  rw [groupExp_def]
  exact Real.exp_pos (Ginv y)

/-- Left inverse relation $\exp_{G^{-1}}(\log_G(x)) = x$ on $(0, \infty)$ when
$G^{-1}(G(t)) = t$. -/
theorem groupExp_groupLog {G Ginv : ℝ → ℝ} (hinv : ∀ t, Ginv (G t) = t) {x : ℝ} (hx : 0 < x) :
    groupExp Ginv (groupLog G x) = x := by
  rw [groupExp_def, groupLog_def, hinv, Real.exp_log hx]

/-- Right inverse relation $\log_G(\exp_{G^{-1}}(y)) = y$ when $G(G^{-1}(y)) = y$. -/
theorem groupLog_groupExp {G Ginv : ℝ → ℝ} {y : ℝ} (hinv : G (Ginv y) = y) :
    groupLog G (groupExp Ginv y) = y := by
  rw [groupLog_def, groupExp_def, Real.log_exp, hinv]

/-- Multiplicative functional equation $\log_G(x y) = G(G^{-1}(\log_G x) + G^{-1}(\log_G y))$
for $x, y > 0$ whenever $G^{-1}(G(t)) = t$. -/
theorem groupLog_mul {G Ginv : ℝ → ℝ} (hinv : ∀ t, Ginv (G t) = t)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    groupLog G (x * y) = G (Ginv (groupLog G x) + Ginv (groupLog G y)) := by
  rw [groupLog_def, Real.log_mul hx.ne' hy.ne', groupLog_def, groupLog_def, hinv, hinv]

/-- A pair of mutually inverse functions $G, G^{-1} : \mathbb{R} \to \mathbb{R}$ with $G(0) = 0$
induces a group composition law $\Phi(x, y) = G(G^{-1}(x) + G^{-1}(y))$. -/
theorem isGroupCompositionLaw_of_bijective {G Ginv : ℝ → ℝ}
    (hleft : Function.LeftInverse Ginv G) (hright : Function.RightInverse Ginv G)
    (h0 : G 0 = 0) :
    IsGroupCompositionLaw (fun x y ↦ G (Ginv x + Ginv y)) where
  comm x y := by rw [add_comm]
  zero_right x := by
    have hinv0 : Ginv 0 = 0 := calc
      Ginv 0 = Ginv (G 0) := by rw [h0]
      _ = 0 := hleft 0
    rw [hinv0, add_zero, hright x]
  assoc x y z := by rw [hleft, hleft, add_assoc]

/-- If $G : \mathbb{R} \to \mathbb{R}$ is strictly increasing, then $\log_G$ is strictly increasing
on $(0, \infty)$. -/
theorem strictMonoOn_groupLog {G : ℝ → ℝ} (hG : StrictMono G) :
    StrictMonoOn (groupLog G) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [groupLog_def, groupLog_def]
  exact hG (Real.strictMonoOn_log hx hy hxy)

/-- If $G^{-1} : \mathbb{R} \to \mathbb{R}$ is strictly increasing, then $\exp_{G^{-1}}$ is
strictly increasing on $\mathbb{R}$. -/
theorem strictMono_groupExp {Ginv : ℝ → ℝ} (hGinv : StrictMono Ginv) :
    StrictMono (groupExp Ginv) := by
  intro x y h
  rw [groupExp_def, groupExp_def]
  exact Real.exp_lt_exp.mpr (hGinv h)

/-- If $f$ is strictly increasing on $s$ and $g$ maps $t$ into $s$ as a right inverse to $f$ on
$t$, then $g$ is strictly increasing on $t$. -/
theorem strictMonoOn_of_strictMonoOn_inv {s t : Set ℝ} {f g : ℝ → ℝ}
    (hf_mono : StrictMonoOn f s) (hg_mem : ∀ y ∈ t, g y ∈ s) (hfg : ∀ y ∈ t, f (g y) = y) :
    StrictMonoOn g t := by
  intro y₁ hy₁ y₂ hy₂ hy
  by_contra! hle
  have hle' : f (g y₂) ≤ f (g y₁) := hf_mono.monotoneOn (hg_mem y₂ hy₂) (hg_mem y₁ hy₁) hle
  rw [hfg y₂ hy₂, hfg y₁ hy₁] at hle'
  exact not_lt_of_ge hle' hy

/-- **Inverse concavity–convexity duality**: if $f : \mathbb{R} \to \mathbb{R}$ is strictly
increasing and strictly concave on $s \subseteq \mathbb{R}$, $t \subseteq \mathbb{R}$ is convex,
and $g : \mathbb{R} \to \mathbb{R}$ maps $t$ into $s$ with $f(g(y)) = y$ on $t$, then $g$ is
strictly convex on $t$. -/
theorem strictConvexOn_of_strictConcaveOn_inv {s t : Set ℝ} {f g : ℝ → ℝ}
    (hf_mono : StrictMonoOn f s) (hf_conc : StrictConcaveOn ℝ s f)
    (ht : Convex ℝ t) (hg_mem : ∀ y ∈ t, g y ∈ s) (hfg : ∀ y ∈ t, f (g y) = y) :
    StrictConvexOn ℝ t g := by
  refine ⟨ht, fun y₁ hy₁ y₂ hy₂ hy a b ha hb hab ↦ ?_⟩
  have hne : g y₁ ≠ g y₂ := fun h ↦ hy (by rw [← hfg y₁ hy₁, ← hfg y₂ hy₂, h])
  have hy_mem : a • y₁ + b • y₂ ∈ t := ht hy₁ hy₂ ha.le hb.le hab
  have hgs_mem : g (a • y₁ + b • y₂) ∈ s := hg_mem _ hy_mem
  have hconv_mem : a • g y₁ + b • g y₂ ∈ s :=
    hf_conc.1 (hg_mem y₁ hy₁) (hg_mem y₂ hy₂) ha.le hb.le hab
  have hlt : f (g (a • y₁ + b • y₂)) < f (a • g y₁ + b • g y₂) := by
    have hconc := hf_conc.2 (hg_mem y₁ hy₁) (hg_mem y₂ hy₂) hne ha hb hab
    rwa [hfg y₁ hy₁, hfg y₂ hy₂, ← hfg _ hy_mem] at hconc
  exact (hf_mono.lt_iff_lt hgs_mem hconv_mem).mp hlt

/-- **Inverse concavity–convexity duality (left-inverse form)**: if $f$ is strictly increasing and
strictly concave on $s$, $t \subseteq f(s)$ is convex, and $g(f(x)) = x$ for all $x \in s$, then
$g$ is strictly convex on $t$. -/
theorem strictConvexOn_of_strictConcaveOn_leftInv {s t : Set ℝ} {f g : ℝ → ℝ}
    (hf_mono : StrictMonoOn f s) (hf_conc : StrictConcaveOn ℝ s f)
    (ht : Convex ℝ t) (ht_sub : t ⊆ f '' s) (hgf : ∀ x ∈ s, g (f x) = x) :
    StrictConvexOn ℝ t g := by
  have hg_mem : ∀ y ∈ t, g y ∈ s := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := ht_sub hy
    rwa [hgf x hx]
  have hfg : ∀ y ∈ t, f (g y) = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := ht_sub hy
    rw [hgf x hx]
  exact strictConvexOn_of_strictConcaveOn_inv hf_mono hf_conc ht hg_mem hfg

/-- **Dual inverse convexity–concavity theorem**: if $f : \mathbb{R} \to \mathbb{R}$ is strictly
increasing and strictly convex on $s \subseteq \mathbb{R}$, $t \subseteq \mathbb{R}$ is convex,
and $g : \mathbb{R} \to \mathbb{R}$ maps $t$ into $s$ with $f(g(y)) = y$ on $t$, then $g$ is
strictly concave on $t$. -/
theorem strictConcaveOn_of_strictConvexOn_inv {s t : Set ℝ} {f g : ℝ → ℝ}
    (hf_mono : StrictMonoOn f s) (hf_conv : StrictConvexOn ℝ s f)
    (ht : Convex ℝ t) (hg_mem : ∀ y ∈ t, g y ∈ s) (hfg : ∀ y ∈ t, f (g y) = y) :
    StrictConcaveOn ℝ t g := by
  refine ⟨ht, fun y₁ hy₁ y₂ hy₂ hy a b ha hb hab ↦ ?_⟩
  have hne : g y₁ ≠ g y₂ := fun h ↦ hy (by rw [← hfg y₁ hy₁, ← hfg y₂ hy₂, h])
  have hy_mem : a • y₁ + b • y₂ ∈ t := ht hy₁ hy₂ ha.le hb.le hab
  have hgs_mem : g (a • y₁ + b • y₂) ∈ s := hg_mem _ hy_mem
  have hconv_mem : a • g y₁ + b • g y₂ ∈ s :=
    hf_conv.1 (hg_mem y₁ hy₁) (hg_mem y₂ hy₂) ha.le hb.le hab
  have hlt : f (a • g y₁ + b • g y₂) < f (g (a • y₁ + b • y₂)) := by
    have hconv := hf_conv.2 (hg_mem y₁ hy₁) (hg_mem y₂ hy₂) hne ha hb hab
    rwa [hfg y₁ hy₁, hfg y₂ hy₂, ← hfg _ hy_mem] at hconv
  exact (hf_mono.lt_iff_lt hconv_mem hgs_mem).mp hlt

/-- **Dual inverse convexity–concavity theorem (left-inverse form)**: if $f$ is strictly increasing
and strictly convex on $s$, $t \subseteq f(s)$ is convex, and $g(f(x)) = x$ for all $x \in s$,
then $g$ is strictly concave on $t$. -/
theorem strictConcaveOn_of_strictConvexOn_leftInv {s t : Set ℝ} {f g : ℝ → ℝ}
    (hf_mono : StrictMonoOn f s) (hf_conv : StrictConvexOn ℝ s f)
    (ht : Convex ℝ t) (ht_sub : t ⊆ f '' s) (hgf : ∀ x ∈ s, g (f x) = x) :
    StrictConcaveOn ℝ t g := by
  have hg_mem : ∀ y ∈ t, g y ∈ s := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := ht_sub hy
    rwa [hgf x hx]
  have hfg : ∀ y ∈ t, f (g y) = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := ht_sub hy
    rw [hgf x hx]
  exact strictConcaveOn_of_strictConvexOn_inv hf_mono hf_conv ht hg_mem hfg

/-- If $G : \mathbb{R} \to \mathbb{R}$ is strictly increasing and concave on $\mathbb{R}$, then
$\log_G$ is strictly concave on $(0, \infty)$. -/
theorem strictConcaveOn_groupLog {G : ℝ → ℝ} (hmono : StrictMono G)
    (hconc : ConcaveOn ℝ Set.univ G) :
    StrictConcaveOn ℝ (Set.Ioi 0) (groupLog G) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlog_lt := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  have hG_le := hconc.2 (Set.mem_univ (Real.log x)) (Set.mem_univ (Real.log y)) ha.le hb.le hab
  rw [groupLog_def, groupLog_def, groupLog_def]
  simp only [smul_eq_mul] at hlog_lt hG_le ⊢
  exact hG_le.trans_lt (hmono hlog_lt)

/-- **Strict convexity of group exponentials**: if $\log_G$ is strictly increasing and strictly
concave on $(0, \infty)$, $t \subseteq \mathbb{R}$ is convex, and $\log_G(\exp_{G^{-1}}(y)) = y$
on $t$, then $\exp_{G^{-1}}$ is strictly convex on $t$. -/
theorem strictConvexOn_groupExp {G Ginv : ℝ → ℝ} {t : Set ℝ}
    (hmono : StrictMonoOn (groupLog G) (Set.Ioi 0))
    (hconc : StrictConcaveOn ℝ (Set.Ioi 0) (groupLog G))
    (ht : Convex ℝ t) (hinv : ∀ y ∈ t, groupLog G (groupExp Ginv y) = y) :
    StrictConvexOn ℝ t (groupExp Ginv) :=
  strictConvexOn_of_strictConcaveOn_inv hmono hconc ht (fun y _ ↦ groupExp_pos Ginv y) hinv

/-- If $G : \mathbb{R} \to \mathbb{R}$ is strictly increasing and concave on $\mathbb{R}$, $t$ is
convex, and $G(G^{-1}(y)) = y$ for all $y \in t$, then $\exp_{G^{-1}}$ is strictly convex on $t$. -/
theorem strictConvexOn_groupExp_of_concaveOn {G Ginv : ℝ → ℝ} {t : Set ℝ}
    (hmono : StrictMono G) (hconc : ConcaveOn ℝ Set.univ G)
    (ht : Convex ℝ t) (hinv : ∀ y ∈ t, G (Ginv y) = y) :
    StrictConvexOn ℝ t (groupExp Ginv) :=
  strictConvexOn_groupExp (strictMonoOn_groupLog hmono) (strictConcaveOn_groupLog hmono hconc) ht
    fun y hy ↦ groupLog_groupExp (hinv y hy)

end GroupLogExp

end InformationTheory
