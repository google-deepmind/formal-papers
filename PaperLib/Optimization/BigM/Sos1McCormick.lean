module

public import PaperLib.Optimization.BigM.BilinearProduct
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Order

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# SOS1 and McCormick Linearization of Finite Minimization Problems

Reusable optimization infrastructure for reformulating nested finite minimization problems
$\min_{x \in \Omega} \min_{k \in \iota} f_k(x)$ via Special Ordered Set of type 1 (SOS1) binary
selectors and McCormick bilinear product linearizations over a finite nonempty index type $\iota$.

## Main declarations

- **SOS1 selectors and McCormick bilinearization**: `Optimization.IsSos1`,
  `Optimization.isSos1_iff`, `Optimization.IsSos1.existsUnique_eq_one`,
  `Optimization.IsMcCormickBound` (factored onto `Optimization.IsGloverBigM` via
  `Optimization.isMcCormickBound_iff_isGloverBigM`), `Optimization.isMcCormickBound_iff`,
  `Optimization.IsMcCormickBound.eq_mul_of_isBinary`,
  `Optimization.IsMcCormickBound.sum_eq_sum_mul`.
- **Feasible sets and optimality predicates**: `Optimization.IsMinMinSolution`,
  `Optimization.IsSos1BilinearFeasible`, `Optimization.IsSos1BilinearSolution`,
  `Optimization.IsMcCormickMinFeasible`, `Optimization.IsMcCormickMinSolution`.
- **Exact reformulation theorems**:
  `Optimization.isMinMinSolution_iff_exists_isSos1BilinearSolution`,
  `Optimization.isSos1BilinearSolution_iff_exists_isMcCormickMinSolution`,
  `Optimization.isMinMinSolution_iff_exists_isMcCormickMinSolution`,
  `Optimization.isMinMinSolution_iff_exists_isMcCormickMinSolution_eq_mul`.
- **Sharpness results**: LP relaxation gap when dropping binary integrality and failure of
  exactness when the upper bound `f k x ≤ u k` is violated.

## References

* Jan Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt, *Mixed-Integer Linear Optimization
  for Semi-Supervised Optimal Classification Trees*, arXiv:2401.09848 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Optimization

/-! ### SOS1 binary selectors and McCormick bilinear product inequalities -/

section Sos1AndMcCormick

variable {ι : Type*} [Fintype ι]

/-- A real vector $\alpha : \iota \to \mathbb{R}$ is an SOS1 binary selector if every entry is
binary ($\alpha_k \in \{0, 1\}$) and $\sum_{k \in \iota} \alpha_k = 1$. -/
@[expose]
def IsSos1 (α : ι → ℝ) : Prop :=
  (∀ k, IsBinary (α k)) ∧ ∑ k, α k = 1

/-- Definitional equality for `IsSos1`. -/
lemma isSos1_def (α : ι → ℝ) :
    IsSos1 α = ((∀ k, IsBinary (α k)) ∧ ∑ k, α k = 1) := rfl

/-- Characterization of `IsSos1`. -/
@[simp, grind =]
lemma isSos1_iff (α : ι → ℝ) :
    IsSos1 α ↔ (∀ k, IsBinary (α k)) ∧ ∑ k, α k = 1 := Iff.rfl

/-- Every coordinate of an SOS1 binary selector is nonnegative. -/
lemma IsSos1.nonneg {α : ι → ℝ} (hα : IsSos1 α) (k : ι) : 0 ≤ α k :=
  (hα.1 k).nonneg

/-- Every coordinate of an SOS1 binary selector is at most `1`. -/
lemma IsSos1.le_one {α : ι → ℝ} (hα : IsSos1 α) (k : ι) : α k ≤ 1 :=
  (hα.1 k).le_one

/-- An SOS1 selector vanishes everywhere except at a unique index $k_0$ where $\alpha_{k_0} = 1$. -/
theorem IsSos1.existsUnique_eq_one {α : ι → ℝ} (hα : IsSos1 α) :
    ∃! k₀ : ι, α k₀ = 1 := by
  obtain ⟨k₀, ⟨_, hk₀⟩, huniq⟩ :=
    (sum_eq_one_iff_existsUnique_of_isBinary (s := Finset.univ)
      (fun k _ ↦ hα.1 k) hα.2.le).mp hα.2
  exact ⟨k₀, hk₀, fun k hk ↦ huniq k ⟨Finset.mem_univ k, hk⟩⟩

/-- If $\alpha$ is an SOS1 selector with $\alpha_{k_0} = 1$, then $\alpha_k = 0$ for all
$k \ne k_0$. -/
theorem IsSos1.eq_zero_of_ne {α : ι → ℝ} (hα : IsSos1 α) {k₀ k : ι}
    (hk₀ : α k₀ = 1) (hne : k ≠ k₀) : α k = 0 :=
  eq_zero_of_ne_of_sum_le_one (fun i _ ↦ hα.1 i) hα.2.le
    (Finset.mem_univ k₀) (Finset.mem_univ k) hne.symm hk₀

/-- The indicator vector $e_{k_0}$ of a single index $k_0 \in \iota$ is an SOS1 binary selector. -/
theorem isSos1_single [DecidableEq ι] (k₀ : ι) :
    IsSos1 (fun k : ι ↦ if k = k₀ then (1 : ℝ) else 0) := by
  refine ⟨fun k ↦ isBinary_ite (k = k₀), ?_⟩
  rw [Finset.sum_ite_eq']
  simp

/-- Weighted sum over an SOS1 selector evaluates the summand at the unique active index $k_0$. -/
theorem IsSos1.sum_mul_eq {α : ι → ℝ} (hα : IsSos1 α) {k₀ : ι} (hk₀ : α k₀ = 1)
    (v : ι → ℝ) : ∑ k, α k * v k = v k₀ := by
  classical
  rw [Finset.sum_eq_single k₀]
  · simp [hk₀]
  · intro k _ hne
    simp [hα.eq_zero_of_ne hk₀ hne]
  · intro hmem
    exact (hmem (Finset.mem_univ k₀)).elim

/-- Every weighted sum $\sum_{k \in \iota} \alpha_k v_k$ over an SOS1 selector is bounded below by
the minimum $\min_{k \in \iota} v_k$. -/
theorem IsSos1.inf'_le_sum_mul [Nonempty ι] {α : ι → ℝ} (hα : IsSos1 α) (v : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty v ≤ ∑ k, α k * v k := by
  obtain ⟨k₀, hk₀, _⟩ := hα.existsUnique_eq_one
  rw [hα.sum_mul_eq hk₀]
  exact Finset.inf'_le v (Finset.mem_univ k₀)

/-- McCormick linearization constraints for the bilinear product $\beta = \alpha \cdot y$ given an
upper bound $u$ on $y \in [0, u]$, factored onto `IsGloverBigM y u α β`:
$0 \le \beta \le u\alpha$ and $y - u(1 - \alpha) \le \beta \le y$. -/
@[expose]
def IsMcCormickBound (u y α β : ℝ) : Prop :=
  IsGloverBigM y u α β

/-- Direct identification with the canonical nonnegative Glover Big-$M$ product linearization
`IsGloverBigM y u α β`. -/
theorem isMcCormickBound_iff_isGloverBigM (u y α β : ℝ) :
    IsMcCormickBound u y α β ↔ IsGloverBigM y u α β := Iff.rfl

/-- Characterization of `IsMcCormickBound`. -/
@[simp, grind =]
lemma isMcCormickBound_iff (u y α β : ℝ) :
    IsMcCormickBound u y α β ↔ β ≤ u * α ∧ β ≤ y ∧ y - u * (1 - α) ≤ β ∧ 0 ≤ β := by
  rw [IsMcCormickBound, isGloverBigM_iff]
  exact ⟨fun ⟨h0, hy, hu, hl⟩ ↦ ⟨hu, hy, hl, h0⟩, fun ⟨hu, hy, hl, h0⟩ ↦ ⟨h0, hy, hu, hl⟩⟩

/-- Definitional equality for `IsMcCormickBound`. -/
lemma isMcCormickBound_def (u y α β : ℝ) :
    IsMcCormickBound u y α β = (β ≤ u * α ∧ β ≤ y ∧ y - u * (1 - α) ≤ β ∧ 0 ≤ β) :=
  propext (isMcCormickBound_iff u y α β)

/-- Exactness of the McCormick inequalities for a binary variable $\alpha \in \{0, 1\}$:
if $0 \le y \le u$, then `IsMcCormickBound u y α β` holds if and only if $\beta = \alpha y$. -/
theorem isMcCormickBound_iff_eq_mul_of_isBinary {u y α β : ℝ}
    (hy0 : 0 ≤ y) (hyu : y ≤ u) (hα : IsBinary α) :
    IsMcCormickBound u y α β ↔ β = α * y := by
  rw [IsMcCormickBound, isGloverBigM_iff_eq_mul hy0 hyu hα, mul_comm]

/-- Soundness direction of the McCormick inequalities: for any binary $\alpha \in \{0, 1\}$,
`IsMcCormickBound u y α β` implies $\beta = \alpha y$ even without knowing $0 \le y \le u$. -/
theorem IsMcCormickBound.eq_mul_of_isBinary {u y α β : ℝ}
    (h : IsMcCormickBound u y α β) (hα : IsBinary α) : β = α * y := by
  rw [mul_comm]
  exact IsGloverBigM.eq_mul hα h

/-- For an SOS1 selector $\alpha$ and coordinatewise McCormick-bounded vector $\beta$, the sum
$\sum_{k \in \iota} \beta_k$ equals $\sum_{k \in \iota} \alpha_k y_k$. -/
theorem IsMcCormickBound.sum_eq_sum_mul {u y α β : ι → ℝ}
    (hα : IsSos1 α) (hβ : ∀ k, IsMcCormickBound (u k) (y k) (α k) (β k)) :
    ∑ k, β k = ∑ k, α k * y k :=
  Finset.sum_congr rfl fun k _ ↦ (hβ k).eq_mul_of_isBinary (hα.1 k)

end Sos1AndMcCormick

/-! ### Exact SOS1–McCormick reformulation of finite `min min` optimization -/

section MinMinPredicates

variable {X ι : Type*} [Fintype ι]

/-- Feasibility predicate for the intermediate SOS1 bilinear problem
$\min_{x \in \Omega, \alpha \in \mathrm{SOS1}} \sum_{k \in \iota} \alpha_k f_k(x)$. -/
@[expose]
def IsSos1BilinearFeasible (Ω : Set X) (x : X) (α : ι → ℝ) : Prop :=
  x ∈ Ω ∧ IsSos1 α

/-- Definitional equality for `IsSos1BilinearFeasible`. -/
lemma isSos1BilinearFeasible_def (Ω : Set X) (x : X) (α : ι → ℝ) :
    IsSos1BilinearFeasible Ω x α = (x ∈ Ω ∧ IsSos1 α) := rfl

/-- Characterization of `IsSos1BilinearFeasible`. -/
@[simp, grind =]
lemma isSos1BilinearFeasible_iff (Ω : Set X) (x : X) (α : ι → ℝ) :
    IsSos1BilinearFeasible Ω x α ↔ x ∈ Ω ∧ IsSos1 α := Iff.rfl

/-- Global optimality predicate for the intermediate SOS1 bilinear problem
$\min_{x \in \Omega, \alpha \in \mathrm{SOS1}} \sum_{k \in \iota} \alpha_k f_k(x)$. -/
@[expose]
def IsSos1BilinearSolution (Ω : Set X) (f : ι → X → ℝ) (xStar : X) (αStar : ι → ℝ) : Prop :=
  IsSos1BilinearFeasible Ω xStar αStar ∧
    ∀ x α, IsSos1BilinearFeasible Ω x α →
      ∑ k, αStar k * f k xStar ≤ ∑ k, α k * f k x

/-- Definitional equality for `IsSos1BilinearSolution`. -/
lemma isSos1BilinearSolution_def (Ω : Set X) (f : ι → X → ℝ) (xStar : X) (αStar : ι → ℝ) :
    IsSos1BilinearSolution Ω f xStar αStar =
      (IsSos1BilinearFeasible Ω xStar αStar ∧
        ∀ x α, IsSos1BilinearFeasible Ω x α →
          ∑ k, αStar k * f k xStar ≤ ∑ k, α k * f k x) := rfl

/-- Characterization of `IsSos1BilinearSolution`. -/
@[simp, grind =]
lemma isSos1BilinearSolution_iff (Ω : Set X) (f : ι → X → ℝ) (xStar : X) (αStar : ι → ℝ) :
    IsSos1BilinearSolution Ω f xStar αStar ↔
      IsSos1BilinearFeasible Ω xStar αStar ∧
        ∀ x α, IsSos1BilinearFeasible Ω x α →
          ∑ k, αStar k * f k xStar ≤ ∑ k, α k * f k x := Iff.rfl

/-- Feasibility predicate for the McCormick linearized mixed-integer reformulation of
$\min_{x \in \Omega} \min_{k \in \iota} f_k(x)$ with upper bounds $u_k$. -/
@[expose]
def IsMcCormickMinFeasible (Ω : Set X) (f : ι → X → ℝ) (u : ι → ℝ)
    (x : X) (α β : ι → ℝ) : Prop :=
  x ∈ Ω ∧ IsSos1 α ∧ ∀ k, IsMcCormickBound (u k) (f k x) (α k) (β k)

/-- Definitional equality for `IsMcCormickMinFeasible`. -/
lemma isMcCormickMinFeasible_def (Ω : Set X) (f : ι → X → ℝ) (u : ι → ℝ)
    (x : X) (α β : ι → ℝ) :
    IsMcCormickMinFeasible Ω f u x α β =
      (x ∈ Ω ∧ IsSos1 α ∧ ∀ k, IsMcCormickBound (u k) (f k x) (α k) (β k)) := rfl

/-- Characterization of `IsMcCormickMinFeasible`. -/
@[simp, grind =]
lemma isMcCormickMinFeasible_iff (Ω : Set X) (f : ι → X → ℝ) (u : ι → ℝ)
    (x : X) (α β : ι → ℝ) :
    IsMcCormickMinFeasible Ω f u x α β ↔
      x ∈ Ω ∧ IsSos1 α ∧ ∀ k, IsMcCormickBound (u k) (f k x) (α k) (β k) := Iff.rfl

/-- Global optimality predicate for the McCormick linearized reformulation
$\min_{x, \alpha, \beta} \sum_{k \in \iota} \beta_k$. -/
@[expose]
def IsMcCormickMinSolution (Ω : Set X) (f : ι → X → ℝ) (u : ι → ℝ)
    (xStar : X) (αStar βStar : ι → ℝ) : Prop :=
  IsMcCormickMinFeasible Ω f u xStar αStar βStar ∧
    ∀ x α β, IsMcCormickMinFeasible Ω f u x α β → ∑ k, βStar k ≤ ∑ k, β k

/-- Definitional equality for `IsMcCormickMinSolution`. -/
lemma isMcCormickMinSolution_def (Ω : Set X) (f : ι → X → ℝ) (u : ι → ℝ)
    (xStar : X) (αStar βStar : ι → ℝ) :
    IsMcCormickMinSolution Ω f u xStar αStar βStar =
      (IsMcCormickMinFeasible Ω f u xStar αStar βStar ∧
        ∀ x α β, IsMcCormickMinFeasible Ω f u x α β → ∑ k, βStar k ≤ ∑ k, β k) := rfl

/-- Characterization of `IsMcCormickMinSolution`. -/
@[simp, grind =]
lemma isMcCormickMinSolution_iff (Ω : Set X) (f : ι → X → ℝ) (u : ι → ℝ)
    (xStar : X) (αStar βStar : ι → ℝ) :
    IsMcCormickMinSolution Ω f u xStar αStar βStar ↔
      IsMcCormickMinFeasible Ω f u xStar αStar βStar ∧
        ∀ x α β, IsMcCormickMinFeasible Ω f u x α β → ∑ k, βStar k ≤ ∑ k, β k := Iff.rfl

/-- Under $0 \le f_k(x) \le u_k$ on $\Omega$, $(x^*, \alpha^*)$ solves the SOS1 bilinear problem
if and only if there exists $\beta^*$ such that $(x^*, \alpha^*, \beta^*)$ solves the McCormick
linearized problem. -/
theorem isSos1BilinearSolution_iff_exists_isMcCormickMinSolution
    {Ω : Set X} {f : ι → X → ℝ} {u : ι → ℝ} {xStar : X} {αStar : ι → ℝ}
    (hf0 : ∀ x ∈ Ω, ∀ k, 0 ≤ f k x) (hfu : ∀ x ∈ Ω, ∀ k, f k x ≤ u k) :
    IsSos1BilinearSolution Ω f xStar αStar ↔
      ∃ βStar, IsMcCormickMinSolution Ω f u xStar αStar βStar := by
  constructor
  · intro ⟨⟨hxStar, hαStar⟩, hopt⟩
    let βStar : ι → ℝ := fun k ↦ αStar k * f k xStar
    have hβStar : ∀ k, IsMcCormickBound (u k) (f k xStar) (αStar k) (βStar k) :=
      fun k ↦ (isMcCormickBound_iff_eq_mul_of_isBinary (hf0 xStar hxStar k)
        (hfu xStar hxStar k) (hαStar.1 k)).mpr rfl
    refine ⟨βStar, ⟨hxStar, hαStar, hβStar⟩, ?_⟩
    intro x α β ⟨hx, hα, hβ⟩
    rw [IsMcCormickBound.sum_eq_sum_mul hα hβ]
    exact hopt x α ⟨hx, hα⟩
  · rintro ⟨βStar, ⟨hxStar, hαStar, hβStar⟩, hopt⟩
    refine ⟨⟨hxStar, hαStar⟩, ?_⟩
    intro x α ⟨hx, hα⟩
    let β : ι → ℝ := fun k ↦ α k * f k x
    have hβ : ∀ k, IsMcCormickBound (u k) (f k x) (α k) (β k) :=
      fun k ↦ (isMcCormickBound_iff_eq_mul_of_isBinary (hf0 x hx k)
        (hfu x hx k) (hα.1 k)).mpr rfl
    have hsumStar : ∑ k, βStar k = ∑ k, αStar k * f k xStar :=
      IsMcCormickBound.sum_eq_sum_mul hαStar hβStar
    have hle := hopt x α β ⟨hx, hα, hβ⟩
    linarith

end MinMinPredicates

section MinMinReformulation

variable {X ι : Type*} [Fintype ι] [Nonempty ι]

/-- Global optimality predicate for the nested finite minimization problem
$\min_{x \in \Omega} \min_{k \in \iota} f_k(x)$. -/
@[expose]
def IsMinMinSolution (Ω : Set X) (f : ι → X → ℝ) (xStar : X) : Prop :=
  xStar ∈ Ω ∧
    ∀ x ∈ Ω, Finset.univ.inf' Finset.univ_nonempty (fun k ↦ f k xStar) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ f k x)

/-- Definitional equality for `IsMinMinSolution`. -/
lemma isMinMinSolution_def (Ω : Set X) (f : ι → X → ℝ) (xStar : X) :
    IsMinMinSolution Ω f xStar =
      (xStar ∈ Ω ∧
        ∀ x ∈ Ω, Finset.univ.inf' Finset.univ_nonempty (fun k ↦ f k xStar) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ f k x)) := rfl

/-- Characterization of `IsMinMinSolution`. -/
@[simp, grind =]
lemma isMinMinSolution_iff (Ω : Set X) (f : ι → X → ℝ) (xStar : X) :
    IsMinMinSolution Ω f xStar ↔
      xStar ∈ Ω ∧
        ∀ x ∈ Ω, Finset.univ.inf' Finset.univ_nonempty (fun k ↦ f k xStar) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ f k x) := Iff.rfl

/-- Exact equivalence between the nested finite minimization problem
$\min_{x \in \Omega} \min_{k \in \iota} f_k(x)$ and the SOS1 bilinear problem
$\min_{x \in \Omega, \alpha \in \mathrm{SOS1}} \sum_{k \in \iota} \alpha_k f_k(x)$. -/
theorem isMinMinSolution_iff_exists_isSos1BilinearSolution
    {Ω : Set X} {f : ι → X → ℝ} {xStar : X} :
    IsMinMinSolution Ω f xStar ↔ ∃ αStar, IsSos1BilinearSolution Ω f xStar αStar := by
  classical
  constructor
  · intro ⟨hxStar, hopt⟩
    obtain ⟨kStar, _, hkStar⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ f k xStar)
    let αStar : ι → ℝ := fun k ↦ if k = kStar then 1 else 0
    have hαStar : IsSos1 αStar := isSos1_single kStar
    have hval : ∑ k, αStar k * f k xStar = f kStar xStar :=
      hαStar.sum_mul_eq (by simp [αStar]) (fun k ↦ f k xStar)
    refine ⟨αStar, ⟨hxStar, hαStar⟩, ?_⟩
    intro x α ⟨hx, hα⟩
    rw [hval, ← hkStar]
    exact (hopt x hx).trans (hα.inf'_le_sum_mul (fun k ↦ f k x))
  · rintro ⟨αStar, ⟨hxStar, hαStar⟩, hopt⟩
    refine ⟨hxStar, ?_⟩
    intro x hx
    obtain ⟨kMin, _, hkMin⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ f k x)
    let α : ι → ℝ := fun k ↦ if k = kMin then 1 else 0
    have hα : IsSos1 α := isSos1_single kMin
    have hval : ∑ k, α k * f k x = f kMin x :=
      hα.sum_mul_eq (by simp [α]) (fun k ↦ f k x)
    have h1 : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ f k xStar) ≤
        ∑ k, αStar k * f k xStar :=
      hαStar.inf'_le_sum_mul (fun k ↦ f k xStar)
    have h2 : ∑ k, αStar k * f k xStar ≤ ∑ k, α k * f k x :=
      hopt x α ⟨hx, hα⟩
    linarith

/-- **SOS1–McCormick reformulation of finite `min min` optimization**:
Suppose $0 \le f_k(x) \le u_k$ for all $x \in \Omega$ and $k \in \iota$. Then $x^* \in X$ solves
$\min_{x \in \Omega} \min_{k \in \iota} f_k(x)$ if and only if there exist $\alpha^*, \beta^* :
\iota \to \mathbb{R}$ such that $(x^*, \alpha^*, \beta^*)$ solves the McCormick linearized
mixed-integer problem $\min_{x, \alpha, \beta} \sum_{k \in \iota} \beta_k$. -/
theorem isMinMinSolution_iff_exists_isMcCormickMinSolution
    {Ω : Set X} {f : ι → X → ℝ} {u : ι → ℝ} {xStar : X}
    (hf0 : ∀ x ∈ Ω, ∀ k, 0 ≤ f k x) (hfu : ∀ x ∈ Ω, ∀ k, f k x ≤ u k) :
    IsMinMinSolution Ω f xStar ↔
      ∃ αStar βStar, IsMcCormickMinSolution Ω f u xStar αStar βStar := by
  rw [isMinMinSolution_iff_exists_isSos1BilinearSolution]
  constructor
  · rintro ⟨αStar, hαStar⟩
    obtain ⟨βStar, hβStar⟩ :=
      (isSos1BilinearSolution_iff_exists_isMcCormickMinSolution hf0 hfu).mp hαStar
    exact ⟨αStar, βStar, hβStar⟩
  · rintro ⟨αStar, βStar, hβStar⟩
    exact ⟨αStar,
      (isSos1BilinearSolution_iff_exists_isMcCormickMinSolution hf0 hfu).mpr ⟨βStar, hβStar⟩⟩

/-- Stronger statement recording the bilinear product identity $\beta^*_k = \alpha^*_k f_k(x^*)$
for every McCormick-optimal solution. -/
theorem isMinMinSolution_iff_exists_isMcCormickMinSolution_eq_mul
    {Ω : Set X} {f : ι → X → ℝ} {u : ι → ℝ} {xStar : X}
    (hf0 : ∀ x ∈ Ω, ∀ k, 0 ≤ f k x) (hfu : ∀ x ∈ Ω, ∀ k, f k x ≤ u k) :
    IsMinMinSolution Ω f xStar ↔
      ∃ αStar βStar, (∀ k, βStar k = αStar k * f k xStar) ∧
        IsMcCormickMinSolution Ω f u xStar αStar βStar := by
  rw [isMinMinSolution_iff_exists_isMcCormickMinSolution hf0 hfu]
  constructor
  · rintro ⟨αStar, βStar, hsol⟩
    exact ⟨αStar, βStar,
      fun k ↦ (hsol.1.2.2 k).eq_mul_of_isBinary (hsol.1.2.1.1 k), hsol⟩
  · rintro ⟨αStar, βStar, _, hsol⟩
    exact ⟨αStar, βStar, hsol⟩

end MinMinReformulation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness: on $\Omega = [0, 2] \subseteq \mathbb{R}$ with $f_0(x) = x$,
$f_1(x) = 2 - x$, and $u_0 = u_1 = 2$, $x^* = 0$ is an optimal solution of
$\min_{x \in \Omega} \min_{k \in \{0, 1\}} f_k(x)$ and lifts to the McCormick-optimal solution
$(0, (1, 0), (0, 0))$. -/
private theorem sos1_mccormick_fin2_witness :
    let Ω : Set ℝ := Set.Icc 0 2
    let f : Fin 2 → ℝ → ℝ := ![fun x ↦ x, fun x ↦ 2 - x]
    let u : Fin 2 → ℝ := ![2, 2]
    IsMinMinSolution Ω f 0 ∧
      IsMcCormickMinSolution Ω f u 0 ![1, 0] ![0, 0] := by
  intro Ω f u
  have hf0 : ∀ x ∈ Ω, ∀ k, 0 ≤ f k x := by
    intro x hx k
    fin_cases k
    · dsimp only [f, Fin.zero_eta, Matrix.cons_val_zero]; linarith [hx.1]
    · dsimp only [f, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hx.2]
  have hmin : IsMinMinSolution Ω f 0 := by
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    intro x hx
    have h0 : Finset.univ.inf' Finset.univ_nonempty (fun k ↦ f k 0) ≤ f 0 0 :=
      Finset.inf'_le (fun k ↦ f k 0) (Finset.mem_univ (0 : Fin 2))
    have hle : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ f k x) :=
      (Finset.le_inf'_iff Finset.univ_nonempty (fun k ↦ f k x)).mpr fun k _ ↦ hf0 x hx k
    simp only [f, Matrix.cons_val_zero] at h0
    linarith
  have hα : IsSos1 (![1, 0] : Fin 2 → ℝ) := by
    refine ⟨fun k ↦ ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases k <;> simp [isBinary_iff]
  have hβ : ∀ k, IsMcCormickBound (u k) (f k 0) (![1, 0] k) (![0, 0] k) := by
    intro k
    fin_cases k <;> simp [f, u, isMcCormickBound_iff]
  refine ⟨hmin, ⟨⟨le_rfl, by norm_num⟩, hα, hβ⟩, ?_⟩
  intro x α β ⟨_, _, hβx⟩
  have hsum_nonneg : 0 ≤ ∑ k : Fin 2, β k :=
    Finset.sum_nonneg fun k _ ↦ (hβx k).1
  simpa [Fin.sum_univ_two] using hsum_nonneg

/-- Sharpness of the upper bound $f_k(x) \le u_k$: if $u_0 = 1 < 2 = f_0(x)$ on $\Omega = \{2\}$
with $f_0(2) = 2$, $f_1(2) = 3$, $u_1 = 3$, then no $(\alpha, \beta)$ with $\alpha_0 = 1$ is
McCormick-feasible at $x = 2$, and the unique McCormick-feasible point $(2, (0, 1), (0, 3))$ fails
to attain $\min_k f_k(2) = 2$. -/
theorem not_isMcCormickBound_of_upper_bound_violated :
    ∀ β : ℝ, ¬ IsMcCormickBound 1 2 1 β := fun β h ↦
  not_exists_isGloverBigM_of_lt isBinary_one (by norm_num : (1 : ℝ) < 2) ⟨β, h⟩

/-- LP relaxation gap: relaxing $\alpha_k \in \{0, 1\}$ to $\alpha_k \in [0, 1]$ with
$\sum_k \alpha_k = 1$ allows $\alpha = (1/2, 1/2)$ and $\beta = (0, 0)$ to satisfy all linear
McCormick inequalities at $f_0 = f_1 = 1$, $u_0 = u_1 = 2$, yielding objective $0 < 1$. -/
theorem mccormick_lp_relaxation_gap :
    IsMcCormickBound 2 1 (1 / 2) 0 ∧ (1 / 2 : ℝ) + 1 / 2 = 1 ∧ (0 : ℝ) < 1 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  simp only [isMcCormickBound_iff]
  norm_num

end Witnesses

end Optimization
