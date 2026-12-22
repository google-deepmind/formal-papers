module

public import PaperLib.Analysis.BooleanFunction.NoiseOperator
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite Product Markov Semigroup and Power Norms

Tensorized single-site Markov transition kernels, Markov operators, product expectations, and
$L^r$ power norms $\|f\|_r = (\mathbb{E}_\mu[f^r])^{1/r}$ ($r \ne 0$) and
$\|f\|_0 = \exp(\mathbb{E}_\mu[\log f])$ on finite product spaces $\prod_{i \in \iota} \Omega_i$:

- **Kernel and semigroup**: `prodMarkovSiteKernel`, `prodMarkovKernel`, `prodMarkovOp`,
  `prodMarkovExpect`, `prodMarkovPowerNorm`, together with definitional and zero-exponent
  unfolding lemmas.
- **Markov and $L^r$ expansion properties**: nonnegativity (`prodMarkovKernel_nonneg`), right
  stochasticity (`sum_prodMarkovKernel_right`), stationarity (`sum_prodMarkovKernel_left`,
  `prodMarkovExpect_prodMarkovOp`), semigroup law (`prodMarkovOp_add_time`), strict positivity
  (`prodMarkovOp_pos`), monotonicity (`prodMarkovPowerNorm_mono`), and $L^r$ expansion for $r < 1$
  (`prodMarkovPowerNorm_prodMarkovOp_le`).

## Main declarations

- `BooleanFunction.prodMarkovSiteKernel`, `BooleanFunction.prodMarkovKernel`,
  `BooleanFunction.prodMarkovOp`, `BooleanFunction.prodMarkovExpect`,
  `BooleanFunction.prodMarkovPowerNorm`.
- `BooleanFunction.prodMarkovKernel_nonneg`, `BooleanFunction.sum_prodMarkovKernel_right`,
  `BooleanFunction.sum_prodMarkovKernel_left`, `BooleanFunction.prodMarkovExpect_prodMarkovOp`,
  `BooleanFunction.prodMarkovOp_add_time`, `BooleanFunction.prodMarkovOp_pos`,
  `BooleanFunction.prodMarkovPowerNorm_mono`, `BooleanFunction.prodMarkovPowerNorm_prodMarkovOp_le`.

## References

* Qiang Wu, *Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster
  Expansion*, arXiv:2610.37630 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open Finset Set
open scoped BigOperators BooleanFunction

section ProdMarkov

/-- Single-site Markov transition kernel
$k_t^{(i)}(a, b) = e^{-t}\mathbf{1}_{b = a} + (1 - e^{-t})\mu_i(b)$ on $\Omega_i$. -/
def prodMarkovSiteKernel {ι : Type*} {Ω : ι → Type*} [∀ i, DecidableEq (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (t : ℝ) (i : ι) (a b : Ω i) : ℝ :=
  Real.exp (-t) * (if b = a then 1 else 0) + (1 - Real.exp (-t)) * μ i b

/-- Definitional unfolding of `BooleanFunction.prodMarkovSiteKernel`. -/
lemma prodMarkovSiteKernel_def {ι : Type*} {Ω : ι → Type*} [∀ i, DecidableEq (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (t : ℝ) (i : ι) (a b : Ω i) :
    prodMarkovSiteKernel μ t i a b =
      Real.exp (-t) * (if b = a then 1 else 0) + (1 - Real.exp (-t)) * μ i b := rfl

/-- Product Markov transition kernel $K_t(x, y) = \prod_{i \in \iota}
\bigl(e^{-t}\mathbf{1}_{y_i = x_i} + (1 - e^{-t})\mu_i(y_i)\bigr)$ on a finite product space. -/
def prodMarkovKernel {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, DecidableEq (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (t : ℝ) (x y : (i : ι) → Ω i) : ℝ :=
  ∏ i : ι, prodMarkovSiteKernel μ t i (x i) (y i)

/-- Definitional unfolding of `BooleanFunction.prodMarkovKernel`. -/
lemma prodMarkovKernel_def {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, DecidableEq (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (t : ℝ) (x y : (i : ι) → Ω i) :
    prodMarkovKernel μ t x y =
      ∏ i : ι, (Real.exp (-t) * (if y i = x i then 1 else 0) +
        (1 - Real.exp (-t)) * μ i (y i)) := rfl

/-- Tensorized Markov semigroup operator
$T_t f(x) = \sum_{y \in \Omega} K_t(x, y)\,f(y)$. -/
def prodMarkovOp {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (t : ℝ) (f : ((i : ι) → Ω i) → ℝ) (x : (i : ι) → Ω i) : ℝ :=
  ∑ y : (i : ι) → Ω i, prodMarkovKernel μ t x y * f y

/-- Definitional unfolding of `BooleanFunction.prodMarkovOp`. -/
lemma prodMarkovOp_def {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (t : ℝ) (f : ((i : ι) → Ω i) → ℝ) (x : (i : ι) → Ω i) :
    prodMarkovOp μ t f x = ∑ y : (i : ι) → Ω i, prodMarkovKernel μ t x y * f y := rfl

/-- Product probability expectation $\mathbb{E}_\mu[f] =
\sum_{x \in \Omega} \bigl(\prod_{i \in \iota} \mu_i(x_i)\bigr) f(x)$. -/
def prodMarkovExpect {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ) (f : ((i : ι) → Ω i) → ℝ) : ℝ :=
  ∑ x : (i : ι) → Ω i, (∏ i : ι, μ i (x i)) * f x

/-- Definitional unfolding of `BooleanFunction.prodMarkovExpect`. -/
lemma prodMarkovExpect_def {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ) (f : ((i : ι) → Ω i) → ℝ) :
    prodMarkovExpect μ f = ∑ x : (i : ι) → Ω i, (∏ i : ι, μ i (x i)) * f x := rfl

/-- Power functional $\|f\|_r = (\mathbb{E}_\mu[f^r])^{1/r}$ for $r \ne 0$ and
$\|f\|_0 = \exp(\mathbb{E}_\mu[\log f])$ for positive functions $f > 0$. -/
def prodMarkovPowerNorm {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ) (r : ℝ) (f : ((i : ι) → Ω i) → ℝ) : ℝ :=
  if r = 0 then Real.exp (prodMarkovExpect μ (fun x ↦ Real.log (f x)))
  else (prodMarkovExpect μ (fun x ↦ (f x) ^ r)) ^ (1 / r)

/-- Definitional unfolding of `BooleanFunction.prodMarkovPowerNorm`. -/
lemma prodMarkovPowerNorm_def {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ) (r : ℝ) (f : ((i : ι) → Ω i) → ℝ) :
    prodMarkovPowerNorm μ r f =
      if r = 0 then Real.exp (prodMarkovExpect μ (fun x ↦ Real.log (f x)))
      else (prodMarkovExpect μ (fun x ↦ (f x) ^ r)) ^ (1 / r) := rfl

/-- Unfolding of `BooleanFunction.prodMarkovPowerNorm` for nonzero exponents $r \ne 0$. -/
lemma prodMarkovPowerNorm_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ) {r : ℝ} (hr : r ≠ 0)
    (f : ((i : ι) → Ω i) → ℝ) :
    prodMarkovPowerNorm μ r f = (prodMarkovExpect μ (fun x ↦ (f x) ^ r)) ^ (1 / r) :=
  ite_eq_right (fun h ↦ False.elim (hr h))

/-- Unfolding of `BooleanFunction.prodMarkovPowerNorm` at exponent $r = 0$. -/
@[simp]
lemma prodMarkovPowerNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ) (f : ((i : ι) → Ω i) → ℝ) :
    prodMarkovPowerNorm μ 0 f = Real.exp (prodMarkovExpect μ (fun x ↦ Real.log (f x))) :=
  ite_eq_left rfl

private lemma prodMarkovSiteKernel_nonneg {ι : Type*} {Ω : ι → Type*} [∀ i, DecidableEq (Ω i)]
    {μ : ∀ i, Ω i → ℝ} (hμ : ∀ i y, 0 ≤ μ i y) {t : ℝ} (ht : 0 ≤ t)
    (i : ι) (a b : Ω i) : 0 ≤ prodMarkovSiteKernel μ t i a b := by
  have he1 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have he2 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  dsimp [prodMarkovSiteKernel]
  split_ifs <;> positivity [hμ i b]

private lemma sum_prodMarkovSiteKernel_right {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ} (hμ_sum : ∀ i, ∑ y, μ i y = 1)
    (t : ℝ) (i : ι) (a : Ω i) : ∑ b : Ω i, prodMarkovSiteKernel μ t i a b = 1 := by
  simp only [prodMarkovSiteKernel, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, reduceIte, hμ_sum i]
  ring

private lemma sum_prodMarkovSiteKernel_left {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ} (hμ_sum : ∀ i, ∑ y, μ i y = 1)
    (t : ℝ) (i : ι) (b : Ω i) :
    ∑ a : Ω i, μ i a * prodMarkovSiteKernel μ t i a b = μ i b := by
  have hrew : ∀ a : Ω i, μ i a * prodMarkovSiteKernel μ t i a b =
      Real.exp (-t) * (if a = b then μ i a else 0) +
        ((1 - Real.exp (-t)) * μ i b) * μ i a := fun a ↦ by
    dsimp [prodMarkovSiteKernel]
    by_cases hab : a = b
    · subst hab; simp; ring
    · simp [hab, Ne.symm hab]; ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, reduceIte, hμ_sum i]
  ring

private lemma prodMarkovSiteKernel_add_time {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ} (hμ_sum : ∀ i, ∑ y, μ i y = 1)
    (t s : ℝ) (i : ι) (a c : Ω i) :
    ∑ b : Ω i, prodMarkovSiteKernel μ t i a b * prodMarkovSiteKernel μ s i b c =
      prodMarkovSiteKernel μ (t + s) i a c := by
  have hrew : ∀ b : Ω i, prodMarkovSiteKernel μ t i a b * prodMarkovSiteKernel μ s i b c =
      (Real.exp (-t) * Real.exp (-s)) * (if b = a then (if b = c then 1 else 0) else 0) +
      (Real.exp (-t) * (1 - Real.exp (-s)) * μ i c) * (if b = a then 1 else 0) +
      ((1 - Real.exp (-t)) * Real.exp (-s)) * (if b = c then μ i b else 0) +
      ((1 - Real.exp (-t)) * (1 - Real.exp (-s)) * μ i c) * μ i b := fun b ↦ by
    dsimp [prodMarkovSiteKernel]
    by_cases hba : b = a <;> by_cases hbc : b = c
    · subst hba hbc; simp; ring
    · subst hba; simp [hbc, Ne.symm hbc]; ring
    · subst hbc; simp [hba]; ring
    · simp [hba, hbc, Ne.symm hbc]; ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, reduceIte, hμ_sum i]
  dsimp [prodMarkovSiteKernel]
  rw [show -(t + s) = -t + -s by ring, Real.exp_add]
  by_cases hac : a = c
  · subst hac; simp; ring
  · simp [hac, Ne.symm hac]; ring

/-- Nonnegativity of `BooleanFunction.prodMarkovKernel` for $t \ge 0$. -/
theorem prodMarkovKernel_nonneg {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ} (hμ : ∀ i y, 0 ≤ μ i y)
    {t : ℝ} (ht : 0 ≤ t) (x y : (i : ι) → Ω i) :
    0 ≤ prodMarkovKernel μ t x y :=
  Finset.prod_nonneg fun i _ ↦ prodMarkovSiteKernel_nonneg hμ ht i (x i) (y i)

/-- Right stochasticity of `BooleanFunction.prodMarkovKernel`. -/
@[simp]
theorem sum_prodMarkovKernel_right {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ_sum : ∀ i, ∑ y, μ i y = 1) (t : ℝ) (x : (i : ι) → Ω i) :
    ∑ y : (i : ι) → Ω i, prodMarkovKernel μ t x y = 1 := by
  simp_rw [prodMarkovKernel, ← Fintype.prod_sum, sum_prodMarkovSiteKernel_right hμ_sum]
  simp

/-- Stationarity of the product measure under `BooleanFunction.prodMarkovKernel`. -/
@[simp]
theorem sum_prodMarkovKernel_left {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ_sum : ∀ i, ∑ y, μ i y = 1) (t : ℝ) (y : (i : ι) → Ω i) :
    ∑ x : (i : ι) → Ω i, (∏ i : ι, μ i (x i)) * prodMarkovKernel μ t x y = ∏ i : ι, μ i (y i) := by
  simp_rw [prodMarkovKernel, ← Finset.prod_mul_distrib]
  refine Eq.trans (Fintype.prod_sum (fun i a ↦ μ i a * prodMarkovSiteKernel μ t i a (y i))).symm ?_
  exact Finset.prod_congr rfl fun i _ ↦ sum_prodMarkovSiteKernel_left hμ_sum t i (y i)

/-- Stationarity of `BooleanFunction.prodMarkovExpect` under `BooleanFunction.prodMarkovOp`. -/
@[simp]
theorem prodMarkovExpect_prodMarkovOp {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ_sum : ∀ i, ∑ y, μ i y = 1) (t : ℝ) (f : ((i : ι) → Ω i) → ℝ) :
    prodMarkovExpect μ (prodMarkovOp μ t f) = prodMarkovExpect μ f := by
  rw [prodMarkovExpect_def, prodMarkovExpect_def]
  simp_rw [prodMarkovOp_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpull : ∀ x : (i : ι) → Ω i,
      (∏ i : ι, μ i (x i)) * (prodMarkovKernel μ t x y * f y) =
      ((∏ i : ι, μ i (x i)) * prodMarkovKernel μ t x y) * f y := fun _ ↦ by ring
  simp_rw [hpull, ← Finset.sum_mul, sum_prodMarkovKernel_left hμ_sum]

/-- Semigroup composition `prodMarkovOp μ (t + s) f = prodMarkovOp μ t (prodMarkovOp μ s f)`. -/
theorem prodMarkovOp_add_time {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ_sum : ∀ i, ∑ y, μ i y = 1) (t s : ℝ) (f : ((i : ι) → Ω i) → ℝ) :
    prodMarkovOp μ (t + s) f = prodMarkovOp μ t (prodMarkovOp μ s f) := by
  ext x
  rw [prodMarkovOp_def, prodMarkovOp_def]
  simp_rw [prodMarkovOp_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hpull : ∀ y : (i : ι) → Ω i,
      prodMarkovKernel μ t x y * (prodMarkovKernel μ s y z * f z) =
      (prodMarkovKernel μ t x y * prodMarkovKernel μ s y z) * f z := fun _ ↦ by ring
  simp_rw [hpull, ← Finset.sum_mul]
  congr 1
  simp_rw [prodMarkovKernel, ← Finset.prod_mul_distrib]
  refine Eq.trans (Finset.prod_congr rfl fun i _ ↦
    (prodMarkovSiteKernel_add_time hμ_sum t s i (x i) (z i)).symm) ?_
  exact Fintype.prod_sum
    (fun i b ↦ prodMarkovSiteKernel μ t i (x i) b * prodMarkovSiteKernel μ s i b (z i))

/-- Strict positivity preservation of `BooleanFunction.prodMarkovOp` for $t \ge 0$. -/
theorem prodMarkovOp_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ : ∀ i y, 0 ≤ μ i y) (hμ_sum : ∀ i, ∑ y, μ i y = 1) {t : ℝ} (ht : 0 ≤ t)
    {f : ((i : ι) → Ω i) → ℝ} (hf : ∀ x, 0 < f x) (x : (i : ι) → Ω i) :
    0 < prodMarkovOp μ t f x := by
  rw [prodMarkovOp_def]
  have hne : ∃ y : (i : ι) → Ω i, 0 < prodMarkovKernel μ t x y := by
    by_contra! hle
    have hzero : ∑ y : (i : ι) → Ω i, prodMarkovKernel μ t x y = 0 :=
      Finset.sum_eq_zero fun y _ ↦ le_antisymm (hle y) (prodMarkovKernel_nonneg hμ ht x y)
    linarith [sum_prodMarkovKernel_right hμ_sum t x]
  obtain ⟨y₀, hy₀⟩ := hne
  exact Finset.sum_pos' (fun y _ ↦ mul_nonneg (prodMarkovKernel_nonneg hμ ht x y) (hf y).le)
    ⟨y₀, Finset.mem_univ y₀, mul_pos hy₀ (hf y₀)⟩

/-- Strict positivity of `BooleanFunction.prodMarkovExpect` on strictly positive functions. -/
lemma prodMarkovExpect_pos_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ} (hμ : ∀ i y, 0 ≤ μ i y)
    (hμ_sum : ∀ i, ∑ y, μ i y = 1) {g : ((i : ι) → Ω i) → ℝ} (hg : ∀ x, 0 < g x) :
    0 < prodMarkovExpect μ g := by
  have hsum1 : ∑ x : (i : ι) → Ω i, (∏ i : ι, μ i (x i)) = 1 := by
    rw [← Fintype.prod_sum]; simp [hμ_sum]
  have hne : ∃ x : (i : ι) → Ω i, 0 < ∏ i : ι, μ i (x i) := by
    by_contra! hle
    have h0 : ∑ x : (i : ι) → Ω i, (∏ i : ι, μ i (x i)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦
        le_antisymm (hle x) (Finset.prod_nonneg fun i _ ↦ hμ i (x i))
    linarith
  obtain ⟨x₀, hx₀⟩ := hne
  rw [prodMarkovExpect_def]
  exact Finset.sum_pos'
    (fun x _ ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ hμ i (x i)) (hg x).le)
    ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (hg x₀)⟩

/-- Monotonicity of `BooleanFunction.prodMarkovPowerNorm` on positive functions for all
$r \in \mathbb{R}$. -/
theorem prodMarkovPowerNorm_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ} (hμ : ∀ i y, 0 ≤ μ i y)
    (hμ_sum : ∀ i, ∑ y, μ i y = 1) (r : ℝ) {f g : ((i : ι) → Ω i) → ℝ}
    (hf : ∀ x, 0 < f x) (hfg : ∀ x, f x ≤ g x) :
    prodMarkovPowerNorm μ r f ≤ prodMarkovPowerNorm μ r g := by
  have hg : ∀ x, 0 < g x := fun x ↦ (hf x).trans_le (hfg x)
  have hw_nn : ∀ x : (i : ι) → Ω i, 0 ≤ ∏ i : ι, μ i (x i) :=
    fun x ↦ Finset.prod_nonneg fun i _ ↦ hμ i (x i)
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rw [prodMarkovPowerNorm_of_ne_zero μ hr_neg.ne, prodMarkovPowerNorm_of_ne_zero μ hr_neg.ne]
    have hexp : prodMarkovExpect μ (fun x ↦ g x ^ r) ≤ prodMarkovExpect μ (fun x ↦ f x ^ r) :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hf x) (hfg x) hr_neg.le) (hw_nn x)
    have hpos_g : 0 < prodMarkovExpect μ (fun x ↦ g x ^ r) :=
      prodMarkovExpect_pos_of_pos hμ hμ_sum fun x ↦ Real.rpow_pos_of_pos (hg x) r
    exact Real.rpow_le_rpow_of_nonpos hpos_g hexp (one_div_nonpos.mpr hr_neg.le)
  · simp only [prodMarkovPowerNorm_zero]
    exact Real.exp_le_exp.mpr (Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (Real.log_le_log (hf x) (hfg x)) (hw_nn x))
  · rw [prodMarkovPowerNorm_of_ne_zero μ hr_pos.ne', prodMarkovPowerNorm_of_ne_zero μ hr_pos.ne']
    have hexp : prodMarkovExpect μ (fun x ↦ f x ^ r) ≤ prodMarkovExpect μ (fun x ↦ g x ^ r) :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hf x).le (hfg x) hr_pos.le) (hw_nn x)
    have hnn_f : 0 ≤ prodMarkovExpect μ (fun x ↦ f x ^ r) :=
      (prodMarkovExpect_pos_of_pos hμ hμ_sum fun x ↦ Real.rpow_pos_of_pos (hf x) r).le
    exact Real.rpow_le_rpow hnn_f hexp (by positivity)

private lemma finite_jensen_rpow_neg {α : Type*} [Fintype α] {w u : α → ℝ}
    (hw : ∀ y, 0 ≤ w y) (hw_sum : ∑ y, w y = 1) (hu : ∀ y, 0 < u y) {r : ℝ} (hr : r < 0) :
    (∑ y, w y * u y) ^ r ≤ ∑ y, w y * u y ^ r := by
  have hp : 1 < 1 - r := by linarith
  have hpq : Real.HolderConjugate (1 - r) ((1 - r) / (-r)) :=
    Real.holderConjugate_iff.mpr
      ⟨hp, by field_simp [(by linarith : 1 - r ≠ 0), hr.ne]; ring⟩
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun y ↦ (w y * u y ^ r) ^ (1 / (1 - r)))
    (g := fun y ↦ (w y * u y) ^ (1 / ((1 - r) / (-r)))) hpq
    (fun y _ ↦ Real.rpow_nonneg (mul_nonneg (hw y) (Real.rpow_pos_of_pos (hu y) r).le) _)
    (fun y _ ↦ Real.rpow_nonneg (mul_nonneg (hw y) (hu y).le) _)
  have hlhs : ∑ y : α, (w y * u y ^ r) ^ (1 / (1 - r)) *
      (w y * u y) ^ (1 / ((1 - r) / (-r))) = 1 := by
    calc ∑ y : α, (w y * u y ^ r) ^ (1 / (1 - r)) *
          (w y * u y) ^ (1 / ((1 - r) / (-r)))
        = ∑ y : α, w y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hwy : w y = 0
          · simp only [hwy, zero_mul, mul_eq_zero]
            left
            exact Real.zero_rpow (one_div_ne_zero (by linarith))
          · have hwy_pos : 0 < w y := lt_of_le_of_ne (hw y) (Ne.symm hwy)
            rw [Real.mul_rpow (hw y) (Real.rpow_pos_of_pos (hu y) r).le,
              Real.mul_rpow (hw y) (hu y).le, mul_mul_mul_comm,
              ← Real.rpow_add hwy_pos, ← Real.rpow_mul (hu y).le, ← Real.rpow_add (hu y)]
            have hexpw : 1 / (1 - r) + 1 / ((1 - r) / (-r)) = 1 := by
              field_simp [(by linarith : 1 - r ≠ 0), hr.ne]; ring
            have hexp0 : r * (1 / (1 - r)) + 1 / ((1 - r) / (-r)) = 0 := by
              field_simp [(by linarith : 1 - r ≠ 0), hr.ne]; ring
            rw [hexpw, Real.rpow_one, hexp0, Real.rpow_zero, mul_one]
      _ = 1 := hw_sum
  have hnorm1 : (∑ y : α, ((w y * u y ^ r) ^ (1 / (1 - r))) ^ (1 - r)) ^ (1 / (1 - r)) =
      (∑ y : α, w y * u y ^ r) ^ (1 / (1 - r)) := by
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Real.rpow_mul (mul_nonneg (hw y) (Real.rpow_pos_of_pos (hu y) r).le),
      one_div_mul_cancel (by linarith), Real.rpow_one]
  have hnorm2 : (∑ y : α, ((w y * u y) ^ (1 / ((1 - r) / (-r)))) ^ ((1 - r) / (-r))) ^
      (1 / ((1 - r) / (-r))) = (∑ y : α, w y * u y) ^ ((-r) / (1 - r)) := by
    have hinv : 1 / ((1 - r) / (-r)) = (-r) / (1 - r) := by
      field_simp [(by linarith : 1 - r ≠ 0), hr.ne]
    have hexp1 : ((-r) / (1 - r)) * ((1 - r) / (-r)) = 1 := by
      rw [div_mul_div_cancel₀ (by linarith : 1 - r ≠ 0), div_self (neg_ne_zero.mpr hr.ne)]
    rw [hinv]; congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Real.rpow_mul (mul_nonneg (hw y) (hu y).le), hexp1, Real.rpow_one]
  rw [hlhs, hnorm1, hnorm2] at hhold
  have hpow := Real.rpow_le_rpow zero_le_one hhold (by linarith : 0 ≤ 1 - r)
  have hsum2_pos : 0 < ∑ y : α, w y * u y := by
    by_contra! hle
    have h0 : ∑ y : α, w y = 0 := Finset.sum_eq_zero fun y _ ↦
      by_contra fun hwy ↦ by
        have hp' : 0 < w y * u y := mul_pos (lt_of_le_of_ne (hw y) (Ne.symm hwy)) (hu y)
        have hle' :=
          Finset.single_le_sum (fun z _ ↦ mul_nonneg (hw z) (hu z).le) (Finset.mem_univ y)
        linarith
    linarith
  have h1_nn : 0 ≤ (∑ y : α, w y * u y ^ r) ^ (1 / (1 - r)) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hw y) (Real.rpow_pos_of_pos (hu y) r).le) _
  have h2_nn : 0 ≤ (∑ y : α, w y * u y) ^ ((-r) / (1 - r)) :=
    Real.rpow_nonneg hsum2_pos.le _
  rw [Real.one_rpow, Real.mul_rpow h1_nn h2_nn,
    ← Real.rpow_mul (Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hw y) (Real.rpow_pos_of_pos (hu y) r).le),
    ← Real.rpow_mul hsum2_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one,
    div_mul_cancel₀ _ (by linarith)] at hpow
  have hdiv := div_le_div_of_nonneg_right hpow (Real.rpow_pos_of_pos hsum2_pos (-r)).le
  rwa [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hsum2_pos (-r)).ne',
    one_div, ← Real.rpow_neg hsum2_pos.le, neg_neg] at hdiv

/-- **$L^r$ Expansion for $r < 1$**: for every $r < 1$, $t \ge 0$, and positive function $f > 0$,
$\|T_t f\|_r \ge \|f\|_r$. -/
theorem prodMarkovPowerNorm_prodMarkovOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ : ∀ i y, 0 ≤ μ i y) (hμ_sum : ∀ i, ∑ y, μ i y = 1)
    {r t : ℝ} (hr : r < 1) (ht : 0 ≤ t) {f : ((i : ι) → Ω i) → ℝ} (hf : ∀ x, 0 < f x) :
    prodMarkovPowerNorm μ r f ≤ prodMarkovPowerNorm μ r (prodMarkovOp μ t f) := by
  have hop_pos : ∀ x, 0 < prodMarkovOp μ t f x := prodMarkovOp_pos hμ hμ_sum ht hf
  have hw_nn : ∀ x : (i : ι) → Ω i, 0 ≤ ∏ i : ι, μ i (x i) :=
    fun x ↦ Finset.prod_nonneg fun i _ ↦ hμ i (x i)
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rw [prodMarkovPowerNorm_of_ne_zero μ hr_neg.ne, prodMarkovPowerNorm_of_ne_zero μ hr_neg.ne]
    have hpt : ∀ x : (i : ι) → Ω i, prodMarkovOp μ t f x ^ r ≤
        prodMarkovOp μ t (fun y ↦ f y ^ r) x := fun x ↦
      finite_jensen_rpow_neg (fun y ↦ prodMarkovKernel_nonneg hμ ht x y)
        (sum_prodMarkovKernel_right hμ_sum t x) hf hr_neg
    have hexp : prodMarkovExpect μ (fun x ↦ prodMarkovOp μ t f x ^ r) ≤
        prodMarkovExpect μ (fun x ↦ f x ^ r) := by
      calc prodMarkovExpect μ (fun x ↦ prodMarkovOp μ t f x ^ r)
          ≤ prodMarkovExpect μ (prodMarkovOp μ t (fun y ↦ f y ^ r)) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (hw_nn x)
        _ = prodMarkovExpect μ (fun x ↦ f x ^ r) := prodMarkovExpect_prodMarkovOp hμ_sum t _
    have hpos_op : 0 < prodMarkovExpect μ (fun x ↦ prodMarkovOp μ t f x ^ r) :=
      prodMarkovExpect_pos_of_pos hμ hμ_sum fun x ↦ Real.rpow_pos_of_pos (hop_pos x) r
    exact Real.rpow_le_rpow_of_nonpos hpos_op hexp (one_div_nonpos.mpr hr_neg.le)
  · simp only [prodMarkovPowerNorm_zero]
    have hpt : ∀ x : (i : ι) → Ω i, prodMarkovOp μ t (fun y ↦ Real.log (f y)) x ≤
        Real.log (prodMarkovOp μ t f x) := fun x ↦ by
      have hj := convexOn_exp.map_sum_le
        (fun y _ ↦ prodMarkovKernel_nonneg hμ ht x y) (sum_prodMarkovKernel_right hμ_sum t x)
        (fun y _ ↦ Set.mem_univ (Real.log (f y)))
      simp only [smul_eq_mul, Real.exp_log (hf _)] at hj
      rw [prodMarkovOp_def, prodMarkovOp_def]
      have hlog := Real.log_le_log (Real.exp_pos _) hj
      rwa [Real.log_exp] at hlog
    have hexp : prodMarkovExpect μ (fun x ↦ Real.log (f x)) ≤
        prodMarkovExpect μ (fun x ↦ Real.log (prodMarkovOp μ t f x)) := by
      calc prodMarkovExpect μ (fun x ↦ Real.log (f x))
          = prodMarkovExpect μ (prodMarkovOp μ t (fun y ↦ Real.log (f y))) :=
            (prodMarkovExpect_prodMarkovOp hμ_sum t _).symm
        _ ≤ prodMarkovExpect μ (fun x ↦ Real.log (prodMarkovOp μ t f x)) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (hw_nn x)
    exact Real.exp_le_exp.mpr hexp
  · rw [prodMarkovPowerNorm_of_ne_zero μ hr_pos.ne', prodMarkovPowerNorm_of_ne_zero μ hr_pos.ne']
    have hpt : ∀ x : (i : ι) → Ω i, prodMarkovOp μ t (fun y ↦ f y ^ r) x ≤
        prodMarkovOp μ t f x ^ r := fun x ↦ by
      have h1r : 1 ≤ 1 / r := (one_le_div hr_pos).mpr hr.le
      have ham := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
        (prodMarkovKernel μ t x) (fun y ↦ f y ^ r)
        (fun y _ ↦ prodMarkovKernel_nonneg hμ ht x y) (sum_prodMarkovKernel_right hμ_sum t x)
        (fun y _ ↦ Real.rpow_nonneg (hf y).le r) h1r
      have hrpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun y _ ↦
          mul_nonneg (prodMarkovKernel_nonneg hμ ht x y) (Real.rpow_nonneg (hf y).le r)) _)
        ham hr_pos.le
      rw [← Real.rpow_mul (Finset.sum_nonneg fun y _ ↦
          mul_nonneg (prodMarkovKernel_nonneg hμ ht x y) (Real.rpow_nonneg (hf y).le r)),
        one_div_mul_cancel hr_pos.ne', Real.rpow_one] at hrpow
      rw [prodMarkovOp_def, prodMarkovOp_def]
      refine hrpow.trans_eq (congr_arg (fun z : ℝ ↦ z ^ r) (Finset.sum_congr rfl fun y _ ↦ ?_))
      rw [← Real.rpow_mul (hf y).le, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    have hexp : prodMarkovExpect μ (fun x ↦ f x ^ r) ≤
        prodMarkovExpect μ (fun x ↦ prodMarkovOp μ t f x ^ r) := by
      calc prodMarkovExpect μ (fun x ↦ f x ^ r)
          = prodMarkovExpect μ (prodMarkovOp μ t (fun y ↦ f y ^ r)) :=
            (prodMarkovExpect_prodMarkovOp hμ_sum t _).symm
        _ ≤ prodMarkovExpect μ (fun x ↦ prodMarkovOp μ t f x ^ r) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (hw_nn x)
    have hnn_f : 0 ≤ prodMarkovExpect μ (fun x ↦ f x ^ r) :=
      (prodMarkovExpect_pos_of_pos hμ hμ_sum fun x ↦ Real.rpow_pos_of_pos (hf x) r).le
    exact Real.rpow_le_rpow hnn_f hexp (by positivity)

end ProdMarkov

end BooleanFunction

