/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.PiLex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lexicographic Optimization, Non-Archimedean Scalarization, and Big-M Equivalence

This module develops order-theoretic lexicographic minimization, sequential level-set reduction,
non-Archimedean and hyperreal scalarizations, two-level heterogeneous lexicographic optimality,
and Sherali's (1982) exact Big-M scalarization over linearly strict ordered rings in
`namespace PaperLib.Optimization.Multiobjective`:

- **Order-theoretic lexicographic optimality (`[LinearOrder α]`)**: `IsLexMinOn` for
  `J : U → Fin n → α`, structural and reparameterization API, degenerate and bi-objective
  reductions, and Pareto efficiency hierarchy (`IsLexMinOn.isEfficient`,
  `IsLexMinOn.isWeaklyEfficient`, `IsLexMinOn.isMinOn_coord_zero`).
- **Sequential prefix characterization and recursive level sets**: `IsSequentialLexMinOn` and
  recursive `lexLevelSet`, with exact equivalences `isLexMinOn_iff_isSequentialLexMinOn` and
  `mem_lexLevelSet_iff_isLexMinOn`.
- **Non-Archimedean and hyperreal weighted-sum scalarization**: `nonArchWeightedObj` over an ordered
  semiring `K` with `φ : ℝ →+*o K`, transitive infinitesimal ratio propagation, strict
  lexicographic monotonicity, unconditional scalarization equivalence
  `isMinOn_nonArchWeightedObj_iff_isLexMinOn`, and specializations `hyperrealWeightedObj` and
  `epsilonWeightedObj` over `ℝ*`.
- **Two-level lexicographic optimality and Sherali's Big-M scalarization**: `IsTwoLevelLexMinOn`
  over `[Preorder β] [Preorder γ]`, sequential `IsMinOn` equivalence over `[PartialOrder β]`,
  value uniqueness, finite attainment, bridge `isTwoLevelLexMinOn_iff_isLexMinOn` to `Fin 2`,
  `sheraliObj M f g`, integer-primary `sheraliIntObj M f g`, exact Big-M equivalences
  `isMinOn_sheraliObj_iff_isLexMinOn` and `isMinOn_sheraliIntObj_iff_isTwoLevelLexMinOn`,
  `[0, U]` box-bound specialization, and finite Big-M existence.

## Main definitions

* `PaperLib.Optimization.Multiobjective.IsLexMinOn`: lexicographic minimality of `J : U → Fin n → α`
  on `S : Set U`.
* `PaperLib.Optimization.Multiobjective.IsSequentialLexMinOn`: sequential prefix-slice minimality.
* `PaperLib.Optimization.Multiobjective.lexLevelSet`: recursive lexicographic level-set
  filtration.
* `PaperLib.Optimization.Multiobjective.nonArchWeightedObj`: non-Archimedean weighted sum
  `∑ i, w i * φ (J u i)`.
* `PaperLib.Optimization.Multiobjective.hyperrealWeightedObj`: hyperreal weighted-sum objective.
* `PaperLib.Optimization.Multiobjective.epsilonWeightedObj`: infinitesimal-power scalarization with
  weights `Hyperreal.epsilon ^ (i : ℕ)`.
* `PaperLib.Optimization.Multiobjective.IsTwoLevelLexMinOn`: two-level lexicographic optimality for
  `(f : α → β, g : α → γ)` on `F : Set α`.
* `PaperLib.Optimization.Multiobjective.sheraliObj`: Sherali Big-M scalarization
  `g x + M * f x`.
* `PaperLib.Optimization.Multiobjective.sheraliIntObj`: integer-primary Big-M scalarization
  `g x + M * (f x : β)`.

## Main results

* `PaperLib.Optimization.Multiobjective.IsLexMinOn.isEfficient`,
  `PaperLib.Optimization.Multiobjective.IsLexMinOn.isWeaklyEfficient`,
  `PaperLib.Optimization.Multiobjective.isLexMinOn_iff_isSequentialLexMinOn`,
  `PaperLib.Optimization.Multiobjective.mem_lexLevelSet_iff_isLexMinOn`.
* `PaperLib.Optimization.Multiobjective.archimedeanClassMk_div_pos_of_succ`,
  `PaperLib.Optimization.Multiobjective.nonArchWeightedObj_strictMono_lex`,
  `PaperLib.Optimization.Multiobjective.isMinOn_nonArchWeightedObj_iff_isLexMinOn`,
  `PaperLib.Optimization.Multiobjective.isMinOn_hyperrealWeightedObj_iff_isLexMinOn`,
  `PaperLib.Optimization.Multiobjective.isMinOn_epsilonWeightedObj_iff_isLexMinOn`.
* `PaperLib.Optimization.Multiobjective.isTwoLevelLexMinOn_iff_isMinOn_and`,
  `PaperLib.Optimization.Multiobjective.isTwoLevelLexMinOn_iff_isLexMinOn`,
  `PaperLib.Optimization.Multiobjective.exists_isTwoLevelLexMinOn_of_finite`,
  `PaperLib.Optimization.Multiobjective.isMinOn_sheraliObj_iff_isLexMinOn`,
  `PaperLib.Optimization.Multiobjective.isMinOn_sheraliIntObj_iff_isTwoLevelLexMinOn`,
  `PaperLib.Optimization.Multiobjective.isMinOn_sheraliIntObj_iff_isTwoLevelLexMinOn_of_nonneg_le`,
  `PaperLib.Optimization.Multiobjective.exists_sheraliIntObj_iff_isTwoLevelLexMinOn_of_finite`.

## References

* A. M. Geoffrion, *Proper efficiency and the theory of vector maximization*, J. Math. Anal. Appl.
  **22** (1968), 618–630, `doi:10.1016/0022-247x(68)90201-1`.
* P. L. Yu, *Cone convexity, cone extreme points, and nondominated solutions in decision problems
  with multiobjectives*, J. Optim. Theory Appl. **14** (1974), 319–377, `doi:10.1007/bf00932614`.
* H. D. Sherali, *Equivalent weights for lexicographic multi-objective programs: Characterizations
  and computations*, European J. Oper. Res. **11** (1982), no. 4, 367–379.
* D. T. Luc, *Theory of Vector Optimization*, Lecture Notes in Econom. and Math. Systems **319**,
  Springer, Berlin, 1989, `doi:10.1007/978-3-642-50280-4`.
* K. Miettinen, *Nonlinear Multiobjective Optimization*, Kluwer Academic Publishers, Boston, 1998,
  `doi:10.1007/978-1-4615-5563-6`.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `doi:10.1017/cbo9780511809088`.
* Lorenzo Fiaschi, Marco Cococcioni, *Informed deep hierarchical classification: a non-standard
  analysis inspired approach*, arXiv:2409.16956 (2024) (source licensed under CC BY 4.0).

## Tags

multiobjective optimization, lexicographic optimization, non-Archimedean scalarization, hyperreal,
Sherali Big-M, Pareto efficiency
-/

public section

namespace PaperLib.Optimization.Multiobjective

open _root_.Multiobjective (IsEfficient IsWeaklyEfficient isEfficient_iff weightedObj
  weightedObj_fin_two)

/-! ### Order-theoretic lexicographic optimality -/

section LexicographicOrder

variable {U α : Type*} [LinearOrder α] {n : ℕ}

/-- `uStar` is a lexicographic minimizer of `J : U → Fin n → α` on `S : Set U` if `uStar ∈ S` and
`toLex (J uStar) ≤ toLex (J u)` for every `u ∈ S`. -/
@[expose]
def IsLexMinOn (S : Set U) (J : U → Fin n → α) (uStar : U) : Prop :=
  uStar ∈ S ∧ IsMinOn (fun u ↦ toLex (J u)) S uStar

/-- Logical characterization of `PaperLib.Optimization.Multiobjective.IsLexMinOn`. -/
@[grind =]
theorem isLexMinOn_iff {S : Set U} {J : U → Fin n → α} {uStar : U} :
    IsLexMinOn S J uStar ↔ uStar ∈ S ∧ IsMinOn (fun u ↦ toLex (J u)) S uStar :=
  Iff.rfl

/-- Feasibility projection for `IsLexMinOn`. -/
theorem IsLexMinOn.mem {S : Set U} {J : U → Fin n → α} {uStar : U}
    (h : IsLexMinOn S J uStar) : uStar ∈ S :=
  h.1

/-- Order-minimality projection for `IsLexMinOn`. -/
theorem IsLexMinOn.isMinOn {S : Set U} {J : U → Fin n → α} {uStar : U}
    (h : IsLexMinOn S J uStar) : IsMinOn (fun u ↦ toLex (J u)) S uStar :=
  h.2

/-- Restriction of `IsLexMinOn` to a subset `S ⊆ T` containing `uStar`. -/
theorem IsLexMinOn.of_subset {S T : Set U} {J : U → Fin n → α} {uStar : U}
    (hT : IsLexMinOn T J uStar) (hST : S ⊆ T) (huStar : uStar ∈ S) :
    IsLexMinOn S J uStar :=
  ⟨huStar, fun _ hu ↦ hT.isMinOn (hST hu)⟩

/-- Unconstrained lexicographic optimality on `Set.univ`. -/
theorem isLexMinOn_univ_iff {J : U → Fin n → α} {uStar : U} :
    IsLexMinOn Set.univ J uStar ↔ ∀ u, toLex (J uStar) ≤ toLex (J u) := by
  simp only [isLexMinOn_iff, Set.mem_univ, true_and, isMinOn_iff, forall_const]

/-- Pullback of `IsLexMinOn` along a decision-space map `g : V → U`. -/
theorem IsLexMinOn.preimage {V : Type*} (g : V → U) {S : Set U} {J : U → Fin n → α}
    {vStar : V} (h : IsLexMinOn S J (g vStar)) :
    IsLexMinOn (g ⁻¹' S) (J ∘ g) vStar :=
  ⟨h.mem, fun _ hv ↦ h.isMinOn hv⟩

/-- Preimage equivalence for `IsLexMinOn` when `S ⊆ Set.range g`. -/
theorem isLexMinOn_preimage_iff {V : Type*} {g : V → U} {S : Set U} {J : U → Fin n → α}
    {vStar : V} (hg : S ⊆ Set.range g) :
    IsLexMinOn (g ⁻¹' S) (J ∘ g) vStar ↔ IsLexMinOn S J (g vStar) := by
  refine ⟨fun h ↦ ⟨h.mem, fun u hu ↦ ?_⟩, fun h ↦ h.preimage g⟩
  obtain ⟨v, rfl⟩ := hg hu
  exact h.isMinOn hu

/-- Image equivalence for `IsLexMinOn` at `g vStar` when `vStar ∈ T`. -/
theorem isLexMinOn_image_iff {V : Type*} {g : V → U} {T : Set V} {J : U → Fin n → α}
    {vStar : V} (hv : vStar ∈ T) :
    IsLexMinOn (g '' T) J (g vStar) ↔ IsLexMinOn T (J ∘ g) vStar := by
  refine ⟨fun h ↦ ⟨hv, fun v hvT ↦ h.isMinOn ⟨v, hvT, rfl⟩⟩, fun h ↦ ⟨⟨vStar, hv, rfl⟩, ?_⟩⟩
  rintro _ ⟨v, hvT, rfl⟩
  exact h.isMinOn hvT

private theorem toLex_comp_orderEmbedding_lt_iff {β : Type*} [LinearOrder β] (φ : α ↪o β)
    {x y : Fin n → α} :
    toLex (fun i ↦ φ (x i)) < toLex (fun i ↦ φ (y i)) ↔ toLex x < toLex y := by
  change (∃ i, (∀ j < i, φ (x j) = φ (y j)) ∧ φ (x i) < φ (y i)) ↔
    ∃ i, (∀ j < i, x j = y j) ∧ x i < y i
  simp only [φ.eq_iff_eq, φ.lt_iff_lt]

private theorem toLex_comp_orderEmbedding_le_iff {β : Type*} [LinearOrder β] (φ : α ↪o β)
    {x y : Fin n → α} :
    toLex (fun i ↦ φ (x i)) ≤ toLex (fun i ↦ φ (y i)) ↔ toLex x ≤ toLex y := by
  rw [← not_lt, ← not_lt]
  exact not_congr (toLex_comp_orderEmbedding_lt_iff φ)

/-- Invariance of `IsLexMinOn` under post-composition by an order embedding `φ : α ↪o β`. -/
theorem isLexMinOn_comp_orderEmbedding_iff {β : Type*} [LinearOrder β] (φ : α ↪o β)
    {S : Set U} {J : U → Fin n → α} {uStar : U} :
    IsLexMinOn S (fun u i ↦ φ (J u i)) uStar ↔ IsLexMinOn S J uStar := by
  simp only [isLexMinOn_iff, isMinOn_iff, toLex_comp_orderEmbedding_le_iff φ]

/-- Zero-objective degeneracy: on `Fin 0 → α`, lexicographic optimality reduces to `uStar ∈ S`. -/
theorem isLexMinOn_zero {S : Set U} {J : U → Fin 0 → α} {uStar : U} :
    IsLexMinOn S J uStar ↔ uStar ∈ S := by
  refine ⟨IsLexMinOn.mem, fun huStar ↦ ⟨huStar, fun u _ ↦ ?_⟩⟩
  exact le_of_eq (congrArg toLex (Subsingleton.elim (J uStar) (J u)))

/-- Single-objective collapse of `IsLexMinOn` on `Fin 1 → α`. -/
theorem isLexMinOn_fin_one_iff {S : Set U} {J : U → Fin 1 → α} {uStar : U} :
    IsLexMinOn S J uStar ↔ uStar ∈ S ∧ IsMinOn (fun u ↦ J u 0) S uStar := by
  simp only [isLexMinOn_iff, isMinOn_iff, Pi.lex_le_iff_of_unique, Fin.default_eq_zero]
  rfl

private theorem toLex_fin_two_le_iff {x y : Fin 2 → α} :
    toLex x ≤ toLex y ↔ x 0 < y 0 ∨ (x 0 = y 0 ∧ x 1 ≤ y 1) := by
  rw [le_iff_lt_or_eq]
  change (∃ i : Fin 2, (∀ j < i, x j = y j) ∧ x i < y i) ∨ toLex x = toLex y ↔ _
  constructor
  · rintro (⟨i, hi, hlt⟩ | heq)
    · fin_cases i
      · exact Or.inl hlt
      · exact Or.inr ⟨hi 0 (by decide), hlt.le⟩
    · rw [toLex_inj] at heq
      exact Or.inr ⟨congrFun heq 0, (congrFun heq 1).le⟩
  · rintro (h0 | ⟨h0, h1⟩)
    · exact Or.inl ⟨0, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim, h0⟩
    · rcases eq_or_lt_of_le h1 with h1eq | h1lt
      · exact Or.inr (congrArg toLex (funext fun j ↦ by fin_cases j <;> assumption))
      · refine Or.inl ⟨1, fun j hj ↦ ?_, h1lt⟩
        fin_cases j
        · exact h0
        · exact (Nat.lt_irrefl 1 hj).elim

/-- Explicit two-criterion expansion of `IsLexMinOn` on `Fin 2 → α`. -/
theorem isLexMinOn_fin_two_iff {S : Set U} {J : U → Fin 2 → α} {uStar : U} :
    IsLexMinOn S J uStar ↔
      uStar ∈ S ∧ ∀ u ∈ S, J uStar 0 < J u 0 ∨ (J uStar 0 = J u 0 ∧ J uStar 1 ≤ J u 1) := by
  simp only [isLexMinOn_iff, isMinOn_iff, toLex_fin_two_le_iff]

/-- Every lexicographic minimizer on `S` is Pareto efficient on `S`. -/
theorem IsLexMinOn.isEfficient {S : Set U} {J : U → Fin n → α} {uStar : U}
    (h : IsLexMinOn S J uStar) : IsEfficient S J uStar :=
  isEfficient_iff.mpr ⟨h.mem, fun _ hu hlt ↦ not_lt_of_ge (h.isMinOn hu) (Pi.toLex_strictMono hlt)⟩

/-- For `[NeZero n]`, every lexicographic minimizer on `S` is weakly Pareto efficient on `S`. -/
theorem IsLexMinOn.isWeaklyEfficient [NeZero n] {S : Set U} {J : U → Fin n → α} {uStar : U}
    (h : IsLexMinOn S J uStar) : IsWeaklyEfficient S J uStar :=
  h.isEfficient.isWeaklyEfficient

/-- For `0 < n`, every lexicographic minimizer on `S` is weakly Pareto efficient on `S`. -/
theorem IsLexMinOn.isWeaklyEfficient_of_pos (hn : 0 < n) {S : Set U} {J : U → Fin n → α}
    {uStar : U} (h : IsLexMinOn S J uStar) : IsWeaklyEfficient S J uStar := by
  have : NeZero n := ⟨hn.ne'⟩
  exact h.isWeaklyEfficient

/-- For `0 < n`, every lexicographic minimizer minimizes the highest-priority criterion `J · 0` on
`S`. -/
theorem IsLexMinOn.isMinOn_coord_zero (hn : 0 < n) {S : Set U} {J : U → Fin n → α} {uStar : U}
    (h : IsLexMinOn S J uStar) : IsMinOn (fun u ↦ J u ⟨0, hn⟩) S uStar :=
  fun _ hu ↦ Pi.apply_le_of_toLex (h.isMinOn hu) fun j hj ↦ (Nat.not_lt_zero j.val hj).elim

/-! ### Sequential prefix characterization and recursive level sets -/

/-- `uStar` is sequentially lexicographically minimal on `S` for `J` if `uStar ∈ S` and for every
`i : Fin n`, `uStar` minimizes `J · i` over the feasible points matching `J uStar` on all prior
indices `j < i`. -/
@[expose]
def IsSequentialLexMinOn (S : Set U) (J : U → Fin n → α) (uStar : U) : Prop :=
  uStar ∈ S ∧
    ∀ i : Fin n, IsMinOn (fun u ↦ J u i) { u ∈ S | ∀ j : Fin n, j < i → J u j = J uStar j } uStar

/-- Logical characterization of `PaperLib.Optimization.Multiobjective.IsSequentialLexMinOn`. -/
@[grind =]
theorem isSequentialLexMinOn_iff {S : Set U} {J : U → Fin n → α} {uStar : U} :
    IsSequentialLexMinOn S J uStar ↔
      uStar ∈ S ∧
        ∀ i : Fin n,
          IsMinOn (fun u ↦ J u i) { u ∈ S | ∀ j : Fin n, j < i → J u j = J uStar j } uStar :=
  Iff.rfl

/-- Recursive lexicographic level sets `S₀ ⊇ S₁ ⊇ ⋯ ⊇ Sₙ`, starting at `S₀ = S` and retaining at
stage `k + 1` (for `k < n`) the minimizers of `J · ⟨k, hk⟩` over `Sₖ`. -/
@[expose]
def lexLevelSet (S : Set U) (J : U → Fin n → α) : ℕ → Set U
  | 0 => S
  | k + 1 =>
    if hk : k < n then
      { u ∈ lexLevelSet S J k | IsMinOn (fun v ↦ J v ⟨k, hk⟩) (lexLevelSet S J k) u }
    else
      lexLevelSet S J k

/-- Base case `lexLevelSet S J 0 = S`. -/
@[simp]
theorem lexLevelSet_zero (S : Set U) (J : U → Fin n → α) : lexLevelSet S J 0 = S :=
  rfl

/-- Unfolding equation for `lexLevelSet S J (k + 1)`. -/
theorem lexLevelSet_succ (S : Set U) (J : U → Fin n → α) (k : ℕ) :
    lexLevelSet S J (k + 1) =
      if hk : k < n then
        { u ∈ lexLevelSet S J k | IsMinOn (fun v ↦ J v ⟨k, hk⟩) (lexLevelSet S J k) u }
      else
        lexLevelSet S J k :=
  rfl

/-- Simplification of `lexLevelSet S J (k + 1)` when `k < n`. -/
@[simp]
theorem lexLevelSet_succ_of_lt (S : Set U) (J : U → Fin n → α) {k : ℕ} (hk : k < n) :
    lexLevelSet S J (k + 1) =
      { u ∈ lexLevelSet S J k | IsMinOn (fun v ↦ J v ⟨k, hk⟩) (lexLevelSet S J k) u } :=
  dite_eq_left hk

/-- Simplification of `lexLevelSet S J (k + 1)` once `n ≤ k`. -/
@[simp]
theorem lexLevelSet_succ_of_le (S : Set U) (J : U → Fin n → α) {k : ℕ} (hk : n ≤ k) :
    lexLevelSet S J (k + 1) = lexLevelSet S J k :=
  dite_eq_right hk.not_gt

/-- Membership characterization for `lexLevelSet S J (k + 1)` when `k < n`. -/
theorem mem_lexLevelSet_succ_of_lt {S : Set U} {J : U → Fin n → α} {k : ℕ} (hk : k < n) {u : U} :
    u ∈ lexLevelSet S J (k + 1) ↔
      u ∈ lexLevelSet S J k ∧ IsMinOn (fun v ↦ J v ⟨k, hk⟩) (lexLevelSet S J k) u := by
  rw [lexLevelSet_succ_of_lt _ _ hk]
  exact Iff.rfl

private theorem lexLevelSet_succ_subset (S : Set U) (J : U → Fin n → α) (k : ℕ) :
    lexLevelSet S J (k + 1) ⊆ lexLevelSet S J k := by
  by_cases hk : k < n
  · rw [lexLevelSet_succ_of_lt _ _ hk]
    exact fun _ h ↦ h.1
  · rw [lexLevelSet_succ_of_le _ _ (le_of_not_gt hk)]

/-- Antitonicity of the recursive level-set filtration `k ↦ lexLevelSet S J k`. -/
theorem lexLevelSet_antitone (S : Set U) (J : U → Fin n → α) :
    Antitone (lexLevelSet S J) :=
  antitone_nat_of_succ_le (lexLevelSet_succ_subset S J)

/-- Every level set `lexLevelSet S J k` is contained in the feasible set `S`. -/
theorem lexLevelSet_subset (S : Set U) (J : U → Fin n → α) (k : ℕ) :
    lexLevelSet S J k ⊆ S := by
  simpa only [lexLevelSet_zero] using lexLevelSet_antitone S J (Nat.zero_le k)

private theorem eq_of_mem_lexLevelSet {S : Set U} {J : U → Fin n → α} {k : ℕ} {u v : U}
    (hu : u ∈ lexLevelSet S J k) (hv : v ∈ lexLevelSet S J k) {j : Fin n} (hj : j.val < k) :
    J u j = J v j := by
  have hu' := lexLevelSet_antitone S J hj hu
  have hv' := lexLevelSet_antitone S J hj hv
  rw [mem_lexLevelSet_succ_of_lt j.isLt] at hu' hv'
  exact le_antisymm (hu'.2 hv'.1) (hv'.2 hu'.1)

private theorem mem_lexLevelSet_of_eq {S : Set U} {J : U → Fin n → α} {k : ℕ} {u v : U}
    (hu : u ∈ lexLevelSet S J k) (hv : v ∈ S) (heq : ∀ j : Fin n, j.val < k → J v j = J u j) :
    v ∈ lexLevelSet S J k := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    by_cases hk : k < n
    · rw [mem_lexLevelSet_succ_of_lt hk] at hu ⊢
      have hv_k : v ∈ lexLevelSet S J k := ih hu.1 fun j hj ↦ heq j (Nat.lt_succ_of_lt hj)
      refine ⟨hv_k, fun w hw ↦ ?_⟩
      change J v ⟨k, hk⟩ ≤ J w ⟨k, hk⟩
      rw [heq ⟨k, hk⟩ (Nat.lt_succ_self k)]
      exact hu.2 hw
    · rw [lexLevelSet_succ_of_le _ _ (le_of_not_gt hk)] at hu ⊢
      exact ih hu fun j hj ↦ heq j (Nat.lt_succ_of_lt hj)

/-- Prefix-minimality characterization of `uStar ∈ lexLevelSet S J k` for arbitrary `k : ℕ`. -/
theorem mem_lexLevelSet_iff {S : Set U} {J : U → Fin n → α} {k : ℕ} {uStar : U} :
    uStar ∈ lexLevelSet S J k ↔
      uStar ∈ S ∧
        ∀ i : Fin n, i.val < k →
          IsMinOn (fun u ↦ J u i) { u ∈ S | ∀ j : Fin n, j < i → J u j = J uStar j } uStar := by
  induction k with
  | zero =>
    simp only [lexLevelSet_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
  | succ k ih =>
    by_cases hk : k < n
    · rw [mem_lexLevelSet_succ_of_lt hk]
      constructor
      · rintro ⟨hu_k, hmin⟩
        obtain ⟨huS, hpref⟩ := ih.mp hu_k
        refine ⟨huS, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik
        · exact hpref i hik
        · have hik_fin : i = ⟨k, hk⟩ := Fin.ext hik
          subst hik_fin
          intro v ⟨hvS, hveq⟩
          exact hmin (mem_lexLevelSet_of_eq hu_k hvS hveq)
      · rintro ⟨huS, hpref⟩
        have hu_k : uStar ∈ lexLevelSet S J k :=
          ih.mpr ⟨huS, fun i hik ↦ hpref i (Nat.lt_succ_of_lt hik)⟩
        refine ⟨hu_k, fun v hv_k ↦ ?_⟩
        exact hpref ⟨k, hk⟩ (Nat.lt_succ_self k)
          ⟨lexLevelSet_subset S J k hv_k, fun j hj ↦ eq_of_mem_lexLevelSet hv_k hu_k hj⟩
    · have hnk : n ≤ k := le_of_not_gt hk
      rw [lexLevelSet_succ_of_le _ _ hnk, ih]
      refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
      have hi_k : i.val < k := lt_of_lt_of_le i.isLt hnk
      have hi_succ : i.val < k + 1 := Nat.lt_succ_of_lt hi_k
      simp only [hi_k, hi_succ, forall_true_left]

/-- Exact equivalence between `IsLexMinOn` and sequential prefix minimization
`IsSequentialLexMinOn`. -/
theorem isLexMinOn_iff_isSequentialLexMinOn {S : Set U} {J : U → Fin n → α} {uStar : U} :
    IsLexMinOn S J uStar ↔ IsSequentialLexMinOn S J uStar := by
  constructor
  · intro h
    refine ⟨h.mem, fun i u ⟨huS, hprefix⟩ ↦ ?_⟩
    exact Pi.apply_le_of_toLex (h.isMinOn huS) fun j hj ↦ (hprefix j hj).symm
  · intro h
    refine ⟨h.1, fun u huS ↦ ?_⟩
    classical
    by_cases heq : J uStar = J u
    · exact le_of_eq (congrArg toLex heq)
    · have hne : ∃ k : ℕ, ∃ hk : k < n, J uStar ⟨k, hk⟩ ≠ J u ⟨k, hk⟩ := by
        by_contra hall
        push Not at hall
        exact heq (funext fun i ↦ hall i.val i.isLt)
      let k := Nat.find hne
      obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hne
      let k₀ : Fin n := ⟨k, hk_lt⟩
      have hprefix : ∀ j : Fin n, j < k₀ → J u j = J uStar j := fun j hj ↦ by
        by_contra hjne
        exact Nat.find_min hne hj ⟨j.isLt, Ne.symm hjne⟩
      have hk₀_le : J uStar k₀ ≤ J u k₀ := h.2 k₀ ⟨huS, hprefix⟩
      have hlt : toLex (J uStar) < toLex (J u) :=
        ⟨k₀, fun j hj ↦ (hprefix j hj).symm, lt_of_le_of_ne hk₀_le hk_ne⟩
      exact hlt.le

/-- At horizon `n`, `lexLevelSet S J n` coincides with `IsSequentialLexMinOn S J`. -/
theorem mem_lexLevelSet_iff_isSequentialLexMinOn {S : Set U} {J : U → Fin n → α} {uStar : U} :
    uStar ∈ lexLevelSet S J n ↔ IsSequentialLexMinOn S J uStar := by
  rw [mem_lexLevelSet_iff, isSequentialLexMinOn_iff]
  simp only [Fin.isLt, forall_true_left]

/-- At horizon `n`, `lexLevelSet S J n` is the exact set of lexicographic minimizers of `J` on
`S`. -/
theorem mem_lexLevelSet_iff_isLexMinOn {S : Set U} {J : U → Fin n → α} {uStar : U} :
    uStar ∈ lexLevelSet S J n ↔ IsLexMinOn S J uStar :=
  mem_lexLevelSet_iff_isSequentialLexMinOn.trans isLexMinOn_iff_isSequentialLexMinOn.symm

/-- Sequential two-criterion characterization of `IsLexMinOn` on `Fin 2 → α`. -/
theorem isLexMinOn_fin_two_iff_sequential {S : Set U} {J : U → Fin 2 → α} {uStar : U} :
    IsLexMinOn S J uStar ↔
      uStar ∈ S ∧ IsMinOn (fun u ↦ J u 0) S uStar ∧
        IsMinOn (fun u ↦ J u 1) { u ∈ S | J u 0 = J uStar 0 } uStar := by
  rw [isLexMinOn_iff_isSequentialLexMinOn, isSequentialLexMinOn_iff, Fin.forall_fin_two]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · have hset : { u ∈ S | ∀ j : Fin 2, j < 0 → J u j = J uStar j } = S := by
      ext u
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _ j hj
      exact (Nat.not_lt_zero j.val hj).elim
    rw [hset]
  · have hset : { u ∈ S | ∀ j : Fin 2, j < 1 → J u j = J uStar j } =
        { u ∈ S | J u 0 = J uStar 0 } := by
      ext u
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ h 0 (by decide), fun h j hj ↦ ?_⟩
      fin_cases j
      · exact h
      · exact (Nat.lt_irrefl 1 hj).elim
    rw [hset]

end LexicographicOrder

/-! ### Non-Archimedean weighted-sum scalarization equivalence -/

section NonArchimedeanScalarization

section NonArchDef

/-- Non-Archimedean weighted-sum scalarization `∑ i, w i * φ (J u i)` over an ordered
semiring `K` with ordered ring homomorphism `φ : ℝ →+*o K`. -/
@[expose]
def nonArchWeightedObj (K : Type*) [Semiring K] [PartialOrder K] {U : Type*} {n : ℕ}
    (φ : ℝ →+*o K) (w : Fin n → K) (J : U → Fin n → ℝ) (u : U) : K :=
  ∑ i : Fin n, w i * φ (J u i)

variable {U K : Type*} {n : ℕ} [Semiring K] [PartialOrder K]

/-- Evaluation lemma for `PaperLib.Optimization.Multiobjective.nonArchWeightedObj`. -/
@[grind =]
theorem nonArchWeightedObj_apply (φ : ℝ →+*o K) (w : Fin n → K) (J : U → Fin n → ℝ) (u : U) :
    nonArchWeightedObj K φ w J u = ∑ i : Fin n, w i * φ (J u i) :=
  rfl

/-- Zero weights vanish under `nonArchWeightedObj`. -/
theorem nonArchWeightedObj_zero_left (φ : ℝ →+*o K) (J : U → Fin n → ℝ) (u : U) :
    nonArchWeightedObj K φ (0 : Fin n → K) J u = 0 := by
  simp only [nonArchWeightedObj_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- Zero objectives vanish under `nonArchWeightedObj`. -/
theorem nonArchWeightedObj_zero_right (φ : ℝ →+*o K) (w : Fin n → K) (u : U) :
    nonArchWeightedObj K φ w (0 : U → Fin n → ℝ) u = 0 := by
  simp only [nonArchWeightedObj_apply, Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]

/-- Additivity of `nonArchWeightedObj` in the weights. -/
theorem nonArchWeightedObj_add_left (φ : ℝ →+*o K) (w₁ w₂ : Fin n → K) (J : U → Fin n → ℝ)
    (u : U) :
    nonArchWeightedObj K φ (w₁ + w₂) J u =
      nonArchWeightedObj K φ w₁ J u + nonArchWeightedObj K φ w₂ J u := by
  simp only [nonArchWeightedObj_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `nonArchWeightedObj` in the objective map. -/
theorem nonArchWeightedObj_add_right (φ : ℝ →+*o K) (w : Fin n → K) (J₁ J₂ : U → Fin n → ℝ)
    (u : U) :
    nonArchWeightedObj K φ w (J₁ + J₂) u =
      nonArchWeightedObj K φ w J₁ u + nonArchWeightedObj K φ w J₂ u := by
  simp only [nonArchWeightedObj_apply, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `nonArchWeightedObj`. -/
theorem nonArchWeightedObj_smul_left (φ : ℝ →+*o K) (c : K) (w : Fin n → K) (J : U → Fin n → ℝ)
    (u : U) :
    nonArchWeightedObj K φ (fun i ↦ c * w i) J u = c * nonArchWeightedObj K φ w J u := by
  simp only [nonArchWeightedObj_apply, mul_assoc, Finset.mul_sum]

/-- Two-criterion expansion of `nonArchWeightedObj` on `Fin 2`. -/
theorem nonArchWeightedObj_fin_two (φ : ℝ →+*o K) (w : Fin 2 → K) (J : U → Fin 2 → ℝ) (u : U) :
    nonArchWeightedObj K φ w J u = w 0 * φ (J u 0) + w 1 * φ (J u 1) := by
  simp only [nonArchWeightedObj_apply, Fin.sum_univ_two]

end NonArchDef

section NonArchRing

variable {U K : Type*} {n : ℕ} [Ring K] [PartialOrder K]

/-- Subtraction linearity of `nonArchWeightedObj` in the weights. -/
theorem nonArchWeightedObj_sub_left (φ : ℝ →+*o K) (w₁ w₂ : Fin n → K) (J : U → Fin n → ℝ)
    (u : U) :
    nonArchWeightedObj K φ (w₁ - w₂) J u =
      nonArchWeightedObj K φ w₁ J u - nonArchWeightedObj K φ w₂ J u := by
  simp only [nonArchWeightedObj_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Subtraction linearity of `nonArchWeightedObj` in the objective map. -/
theorem nonArchWeightedObj_sub_right (φ : ℝ →+*o K) (w : Fin n → K) (J₁ J₂ : U → Fin n → ℝ)
    (u : U) :
    nonArchWeightedObj K φ w (J₁ - J₂) u =
      nonArchWeightedObj K φ w J₁ u - nonArchWeightedObj K φ w J₂ u := by
  simp only [nonArchWeightedObj_apply, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

end NonArchRing

section NonArchCommSemiring

variable {U K : Type*} {n : ℕ} [CommSemiring K] [PartialOrder K]

/-- Right scalar homogeneity of `nonArchWeightedObj`. -/
theorem nonArchWeightedObj_smul_right (φ : ℝ →+*o K) (w : Fin n → K) (c : ℝ) (J : U → Fin n → ℝ)
    (u : U) :
    nonArchWeightedObj K φ w (fun x i ↦ c * J x i) u = φ c * nonArchWeightedObj K φ w J u := by
  simp only [nonArchWeightedObj_apply, map_mul, mul_left_comm, Finset.mul_sum]

end NonArchCommSemiring

section NonArchAlgebra

variable {U K : Type*} {n : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Positive scalar invariance (`0 < c`) of `IsMinOn (nonArchWeightedObj K φ w J)`. -/
theorem isMinOn_nonArchWeightedObj_smul_iff {S : Set U} (φ : ℝ →+*o K) {w : Fin n → K}
    {J : U → Fin n → ℝ} {uStar : U} {c : K} (hc : 0 < c) :
    IsMinOn (nonArchWeightedObj K φ (fun i ↦ c * w i) J) S uStar ↔
      IsMinOn (nonArchWeightedObj K φ w J) S uStar := by
  simp only [isMinOn_iff, nonArchWeightedObj_smul_left, mul_le_mul_iff_right₀ hc]

private theorem orderRingHom_pos {φ : ℝ →+*o K} {r : ℝ} (hr : 0 < r) : 0 < φ r := by
  have hnonneg : φ 0 ≤ φ r := φ.monotone' hr.le
  rw [map_zero] at hnonneg
  refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
  have h1 : (1 : K) = 0 := by
    calc
      (1 : K) = φ (r * r⁻¹) := by rw [mul_inv_cancel₀ hr.ne', map_one]
      _ = φ r * φ r⁻¹ := map_mul φ r r⁻¹
      _ = 0 := by rw [← h0, zero_mul]
  exact one_ne_zero h1

private theorem orderRingHom_abs (φ : ℝ →+*o K) (r : ℝ) : |φ r| = φ |r| := by
  rcases le_total 0 r with hr | hr
  · have hφ : φ 0 ≤ φ r := φ.monotone' hr
    rw [map_zero] at hφ
    rw [abs_of_nonneg hr, abs_of_nonneg hφ]
  · have hφ : φ r ≤ φ 0 := φ.monotone' hr
    rw [map_zero] at hφ
    rw [abs_of_nonpos hr, abs_of_nonpos hφ, map_neg]

private theorem add_pos_arch {a b : ArchimedeanClass K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  ha.trans_le (le_add_of_nonneg_right hb.le)

/-- Transitivity of infinitesimal adjacent weight ratios: if every `w i > 0` and
`0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i)` for all adjacent pairs, then
`0 < ArchimedeanClass.mk (w j / w i)` whenever `i < j`. -/
theorem archimedeanClassMk_div_pos_of_succ {w : Fin n → K} (hw_pos : ∀ i, 0 < w i)
    (hw_step : ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i)) :
    ∀ i j : Fin n, i < j → 0 < ArchimedeanClass.mk (w j / w i) := by
  have hdiff : ∀ m : ℕ, ∀ i j : Fin n, j.val = i.val + (m + 1) →
      0 < ArchimedeanClass.mk (w j / w i) := by
    intro m
    induction m with
    | zero =>
      intro i j hij
      have hi_lt : i.val + 1 < n := by rw [← hij]; exact j.isLt
      have hj_eq : j = ⟨i.val + 1, hi_lt⟩ := Fin.ext hij
      rw [hj_eq]
      exact hw_step i hi_lt
    | succ m ih =>
      intro i j hij
      have hi_lt : i.val + 1 < n := by
        have : j.val < n := j.isLt
        omega
      let k : Fin n := ⟨i.val + 1, hi_lt⟩
      have hjk : j.val = k.val + (m + 1) := by dsimp [k]; omega
      have hk_step : 0 < ArchimedeanClass.mk (w k / w i) := hw_step i hi_lt
      have hjk_pos : 0 < ArchimedeanClass.mk (w j / w k) := ih k j hjk
      have hmul : w j / w i = (w j / w k) * (w k / w i) :=
        (div_mul_div_cancel₀ (hw_pos k).ne' (a := w j) (c := w i)).symm
      rw [hmul, ArchimedeanClass.mk_mul]
      exact add_pos_arch hjk_pos hk_step
  intro i j hij
  exact hdiff (j.val - i.val - 1) i j (by omega)

/-- Strict monotonicity of `nonArchWeightedObj K φ w` with respect to the lexicographic order on
`Fin n → ℝ`, assuming positive weights and infinitesimal adjacent ratios. -/
theorem nonArchWeightedObj_strictMono_lex (φ : ℝ →+*o K) {w : Fin n → K}
    (hw_pos : ∀ i, 0 < w i)
    (hw_step : ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i))
    {x y : Fin n → ℝ} (hxy : toLex x < toLex y) :
    ∑ i : Fin n, w i * φ (x i) < ∑ i : Fin n, w i * φ (y i) := by
  classical
  obtain ⟨k₀, hprefix, hstrict⟩ := hxy
  dsimp only [Pi.toLex_apply] at hprefix hstrict
  have harch := archimedeanClassMk_div_pos_of_succ hw_pos hw_step
  rw [← sub_pos, ← Finset.sum_sub_distrib]
  let f : Fin n → K := fun i ↦ w i * φ (y i - x i)
  have hf_eq : ∀ i, w i * φ (y i) - w i * φ (x i) = f i := fun i ↦ by
    simp only [f, map_sub, mul_sub]
  simp_rw [hf_eq]
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀)]
  let s : Finset (Fin n) := Finset.univ.filter fun k ↦ k₀ < k
  have hsplit : ∑ k ∈ Finset.univ.erase k₀, f k = ∑ k ∈ s, f k := by
    refine (Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnot ↦ ?_).symm
    · rw [Finset.mem_filter] at hk
      exact Finset.mem_erase.mpr ⟨hk.2.ne', Finset.mem_univ k⟩
    · rw [Finset.mem_erase] at hk
      rw [Finset.mem_filter] at hnot
      have hlt : k < k₀ := lt_of_le_of_ne (not_lt.mp fun hgt ↦ hnot ⟨Finset.mem_univ k, hgt⟩) hk.1
      simp only [f, hprefix k hlt, sub_self, map_zero, mul_zero]
  rw [hsplit]
  have hd_pos : 0 < (y k₀ - x k₀) / ((n + 1 : ℕ) : ℝ) :=
    div_pos (sub_pos.mpr hstrict) (by positivity)
  let M : K := w k₀ * φ ((y k₀ - x k₀) / ((n + 1 : ℕ) : ℝ))
  have hM_pos : 0 < M := mul_pos (hw_pos k₀) (orderRingHom_pos hd_pos)
  have hterm : ∀ k ∈ s, -f k ≤ M := by
    intro k hk
    rw [Finset.mem_filter] at hk
    let r : ℝ := |y k - x k|
    let c : ℝ := max r 1
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
    have hrc : r ≤ c := le_max_left r 1
    have hratio : w k / w k₀ < φ (((y k₀ - x k₀) / ((n + 1 : ℕ) : ℝ)) / c) :=
      ArchimedeanClass.lt_of_pos_of_archimedean φ (harch k₀ k hk.2) (div_pos hd_pos hc_pos)
    have hφc_pos : 0 < φ c := orderRingHom_pos hc_pos
    have hmul1 : (w k / w k₀) * φ c < φ ((y k₀ - x k₀) / ((n + 1 : ℕ) : ℝ)) := by
      have h1 := mul_lt_mul_of_pos_right hratio hφc_pos
      rwa [← map_mul, div_mul_cancel₀ _ hc_pos.ne'] at h1
    have hmul2 : w k * φ c < M := by
      have h2 := mul_lt_mul_of_pos_left hmul1 (hw_pos k₀)
      rwa [← mul_assoc, mul_div_cancel₀ _ (hw_pos k₀).ne'] at h2
    have hle_abs : -f k ≤ w k * φ r := by
      calc
        -f k ≤ |f k| := neg_le_abs (f k)
        _ = |w k| * |φ (y k - x k)| := abs_mul _ _
        _ = w k * φ r := by rw [abs_of_pos (hw_pos k), orderRingHom_abs]
    have hle_c : w k * φ r ≤ w k * φ c :=
      mul_le_mul_of_nonneg_left (φ.monotone' hrc) (hw_pos k).le
    exact (hle_abs.trans hle_c).trans hmul2.le
  have hsum_le : ∑ k ∈ s, (-f k) ≤ (s.card : K) * M := by
    calc
      ∑ k ∈ s, (-f k) ≤ ∑ _k ∈ s, M := Finset.sum_le_sum hterm
      _ = s.card • M := Finset.sum_const M
      _ = (s.card : K) * M := nsmul_eq_mul s.card M
  have hcard_lt : (s.card : K) < ((n + 1 : ℕ) : K) := by
    have hcard_nat : s.card < n + 1 :=
      Nat.lt_succ_of_le ((Finset.card_le_univ s).trans_eq (Fintype.card_fin n))
    exact_mod_cast hcard_nat
  have hM_mul : ((n + 1 : ℕ) : K) * M = f k₀ := by
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    calc
      ((n + 1 : ℕ) : K) * M
          = w k₀ * (((n + 1 : ℕ) : K) * φ ((y k₀ - x k₀) / ((n + 1 : ℕ) : ℝ))) := by
            dsimp [M]; ring
      _ = w k₀ * (φ ((n + 1 : ℕ) : ℝ) * φ ((y k₀ - x k₀) / ((n + 1 : ℕ) : ℝ))) := by
            rw [map_natCast]
      _ = w k₀ * φ (((n + 1 : ℕ) : ℝ) * ((y k₀ - x k₀) / ((n + 1 : ℕ) : ℝ))) := by
            rw [← map_mul]
      _ = f k₀ := by rw [mul_div_cancel₀ _ hn_ne]
  have hneg_lt : ∑ k ∈ s, (-f k) < f k₀ := by
    calc
      ∑ k ∈ s, (-f k) ≤ (s.card : K) * M := hsum_le
      _ < ((n + 1 : ℕ) : K) * M := mul_lt_mul_of_pos_right hcard_lt hM_pos
      _ = f k₀ := hM_mul
  rw [Finset.sum_neg_distrib, neg_lt_iff_pos_add'] at hneg_lt
  rwa [add_comm] at hneg_lt

private theorem nonArchWeightedObj_strictMono (φ : ℝ →+*o K) {w : Fin n → K}
    (hw_pos : ∀ i, 0 < w i)
    (hw_step : ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i)) :
    StrictMono fun x : Lex (Fin n → ℝ) ↦ ∑ i : Fin n, w i * φ (ofLex x i) :=
  fun _ _ h ↦ nonArchWeightedObj_strictMono_lex φ hw_pos hw_step h

/-- Order-preserving equivalence for `nonArchWeightedObj K φ w`: under positive weights and
infinitesimal adjacent ratios, `nonArchWeightedObj K φ w J u₁ ≤ nonArchWeightedObj K φ w J u₂` iff
`toLex (J u₁) ≤ toLex (J u₂)`. -/
theorem nonArchWeightedObj_le_iff_toLex_le (φ : ℝ →+*o K) {w : Fin n → K}
    (hw_pos : ∀ i, 0 < w i)
    (hw_step : ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i))
    (J : U → Fin n → ℝ) (u₁ u₂ : U) :
    nonArchWeightedObj K φ w J u₁ ≤ nonArchWeightedObj K φ w J u₂ ↔
      toLex (J u₁) ≤ toLex (J u₂) := by
  simpa only [nonArchWeightedObj_apply, ofLex_toLex] using
    (nonArchWeightedObj_strictMono φ hw_pos hw_step).le_iff_le (a := toLex (J u₁))
      (b := toLex (J u₂))

/-- Strict-order equivalence for `nonArchWeightedObj K φ w`. -/
theorem nonArchWeightedObj_lt_iff_toLex_lt (φ : ℝ →+*o K) {w : Fin n → K}
    (hw_pos : ∀ i, 0 < w i)
    (hw_step : ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i))
    (J : U → Fin n → ℝ) (u₁ u₂ : U) :
    nonArchWeightedObj K φ w J u₁ < nonArchWeightedObj K φ w J u₂ ↔
      toLex (J u₁) < toLex (J u₂) := by
  constructor
  · intro hlt
    by_contra hnot
    have hne : J u₁ ≠ J u₂ := fun heq ↦ by
      simp only [nonArchWeightedObj_apply, heq, lt_self_iff_false] at hlt
    have hgt : toLex (J u₂) < toLex (J u₁) := by
      by_contra hnot2
      exact hne ((Pi.trichotomous_lex (· < ·) (· < ·)).trichotomous (J u₁) (J u₂) hnot hnot2)
    have hlt2 : nonArchWeightedObj K φ w J u₂ < nonArchWeightedObj K φ w J u₁ :=
      nonArchWeightedObj_strictMono_lex φ hw_pos hw_step hgt
    exact lt_asymm hlt hlt2
  · intro hlt
    simpa only [nonArchWeightedObj_apply] using
      nonArchWeightedObj_strictMono_lex φ hw_pos hw_step hlt

/-- Equivalence between `IsMinOn (nonArchWeightedObj K φ w J) S uStar` and
`IsMinOn (fun u ↦ toLex (J u)) S uStar`. -/
theorem isMinOn_nonArchWeightedObj_iff_isMinOn_toLex {S : Set U} (φ : ℝ →+*o K)
    {w : Fin n → K} (hw_pos : ∀ i, 0 < w i)
    (hw_step : ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i))
    {J : U → Fin n → ℝ} {uStar : U} :
    IsMinOn (nonArchWeightedObj K φ w J) S uStar ↔ IsMinOn (fun u ↦ toLex (J u)) S uStar := by
  simp only [isMinOn_iff, nonArchWeightedObj_le_iff_toLex_le φ hw_pos hw_step]

/-- **Non-Archimedean Lexicographic Scalarization Equivalence**: for positive weights
`∀ i, 0 < w i` with infinitesimal adjacent ratios
`∀ (i : Fin n) (hi : i.val + 1 < n), 0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i)`, a
feasible point `uStar ∈ S` minimizes `nonArchWeightedObj K φ w J` on `S` if and only if it is a
lexicographic minimizer of `J` on `S`. No compactness or boundedness is required on `S` or `J`. -/
theorem isMinOn_nonArchWeightedObj_iff_isLexMinOn {S : Set U} (φ : ℝ →+*o K) {w : Fin n → K}
    (hw_pos : ∀ i, 0 < w i)
    (hw_step : ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i))
    {J : U → Fin n → ℝ} {uStar : U} (huStar : uStar ∈ S) :
    IsMinOn (nonArchWeightedObj K φ w J) S uStar ↔ IsLexMinOn S J uStar := by
  rw [isLexMinOn_iff, isMinOn_nonArchWeightedObj_iff_isMinOn_toLex φ hw_pos hw_step,
    and_iff_right huStar]

/-- Feasible minimizers of `nonArchWeightedObj K φ w J` (under infinitesimal adjacent weight
ratios) are Pareto efficient. -/
theorem isEfficient_of_isMinOn_nonArchWeightedObj {S : Set U} (φ : ℝ →+*o K) {w : Fin n → K}
    (hw_pos : ∀ i, 0 < w i)
    (hw_step : ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i))
    {J : U → Fin n → ℝ} {uStar : U} (huStar : uStar ∈ S)
    (hmin : IsMinOn (nonArchWeightedObj K φ w J) S uStar) : IsEfficient S J uStar :=
  ((isMinOn_nonArchWeightedObj_iff_isLexMinOn φ hw_pos hw_step huStar).mp hmin).isEfficient

end NonArchAlgebra

/-! ### Hyperreal and infinitesimal-power specializations -/

section HyperrealSpecialization

/-- Hyperreal weighted-sum scalarization `∑ i, w i * (J u i : ℝ*)`. -/
@[expose]
noncomputable def hyperrealWeightedObj {U : Type*} {n : ℕ} (w : Fin n → ℝ*)
    (J : U → Fin n → ℝ) (u : U) : ℝ* :=
  nonArchWeightedObj ℝ* Hyperreal.coeRingHom w J u

/-- Evaluation lemma for `PaperLib.Optimization.Multiobjective.hyperrealWeightedObj`. -/
@[grind =]
theorem hyperrealWeightedObj_apply {U : Type*} {n : ℕ} (w : Fin n → ℝ*)
    (J : U → Fin n → ℝ) (u : U) :
    hyperrealWeightedObj w J u = ∑ i : Fin n, w i * (J u i : ℝ*) :=
  rfl

/-- Two-criterion expansion of `hyperrealWeightedObj` on `Fin 2`. -/
theorem hyperrealWeightedObj_fin_two {U : Type*} (w : Fin 2 → ℝ*) (J : U → Fin 2 → ℝ) (u : U) :
    hyperrealWeightedObj w J u = w 0 * (J u 0 : ℝ*) + w 1 * (J u 1 : ℝ*) := by
  simp only [hyperrealWeightedObj_apply, Fin.sum_univ_two]

/-- Canonical infinitesimal-power hyperreal scalarization `∑ i, ε ^ (i : ℕ) * (J u i : ℝ*)`. -/
@[expose]
noncomputable def epsilonWeightedObj {U : Type*} {n : ℕ} (J : U → Fin n → ℝ) (u : U) : ℝ* :=
  hyperrealWeightedObj (fun i ↦ Hyperreal.epsilon ^ (i : ℕ)) J u

/-- Evaluation lemma for `PaperLib.Optimization.Multiobjective.epsilonWeightedObj`. -/
@[grind =]
theorem epsilonWeightedObj_apply {U : Type*} {n : ℕ} (J : U → Fin n → ℝ) (u : U) :
    epsilonWeightedObj J u = ∑ i : Fin n, Hyperreal.epsilon ^ (i : ℕ) * (J u i : ℝ*) :=
  rfl

/-- Two-criterion expansion of `epsilonWeightedObj` on `Fin 2`. -/
theorem epsilonWeightedObj_fin_two {U : Type*} (J : U → Fin 2 → ℝ) (u : U) :
    epsilonWeightedObj J u = (J u 0 : ℝ*) + Hyperreal.epsilon * (J u 1 : ℝ*) := by
  simp only [epsilonWeightedObj_apply, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_mul,
    Fin.val_one, pow_one]

/-- Hyperreal weighted-sum equivalence with lexicographic optimality under positive weights and
infinitesimal adjacent ratios `0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i)`. -/
theorem isMinOn_hyperrealWeightedObj_iff_isLexMinOn {U : Type*} {n : ℕ} {S : Set U}
    {w : Fin n → ℝ*} (hw_pos : ∀ i, 0 < w i)
    (hw_step : ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i))
    {J : U → Fin n → ℝ} {uStar : U} (huStar : uStar ∈ S) :
    IsMinOn (hyperrealWeightedObj w J) S uStar ↔ IsLexMinOn S J uStar :=
  isMinOn_nonArchWeightedObj_iff_isLexMinOn Hyperreal.coeRingHom hw_pos hw_step huStar

/-- Exact equivalence between `epsilonWeightedObj` minimization and lexicographic optimality on any
feasible set `S : Set U`. -/
theorem isMinOn_epsilonWeightedObj_iff_isLexMinOn {U : Type*} {n : ℕ} {S : Set U}
    {J : U → Fin n → ℝ} {uStar : U} (huStar : uStar ∈ S) :
    IsMinOn (epsilonWeightedObj J) S uStar ↔ IsLexMinOn S J uStar := by
  refine isMinOn_hyperrealWeightedObj_iff_isLexMinOn (fun i ↦ pow_pos Hyperreal.epsilon_pos _)
    (fun i _ ↦ ?_) huStar
  have hdiv : Hyperreal.epsilon ^ (i.val + 1) / Hyperreal.epsilon ^ i.val = Hyperreal.epsilon := by
    rw [pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero _ Hyperreal.epsilon_ne_zero)]
  simpa only [Fin.val_mk, hdiv] using Hyperreal.archimedeanClassMk_epsilon_pos

/-- Feasible minimizers of `hyperrealWeightedObj w J` (with infinitesimal adjacent ratios) are
Pareto efficient. -/
theorem isEfficient_of_isMinOn_hyperrealWeightedObj {U : Type*} {n : ℕ} {S : Set U}
    {w : Fin n → ℝ*} (hw_pos : ∀ i, 0 < w i)
    (hw_step : ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < ArchimedeanClass.mk (w ⟨i.val + 1, hi⟩ / w i))
    {J : U → Fin n → ℝ} {uStar : U} (huStar : uStar ∈ S)
    (hmin : IsMinOn (hyperrealWeightedObj w J) S uStar) : IsEfficient S J uStar :=
  ((isMinOn_hyperrealWeightedObj_iff_isLexMinOn hw_pos hw_step huStar).mp hmin).isEfficient

/-- Feasible minimizers of `epsilonWeightedObj J` are Pareto efficient. -/
theorem isEfficient_of_isMinOn_epsilonWeightedObj {U : Type*} {n : ℕ} {S : Set U}
    {J : U → Fin n → ℝ} {uStar : U} (huStar : uStar ∈ S)
    (hmin : IsMinOn (epsilonWeightedObj J) S uStar) : IsEfficient S J uStar :=
  ((isMinOn_epsilonWeightedObj_iff_isLexMinOn huStar).mp hmin).isEfficient

end HyperrealSpecialization

end NonArchimedeanScalarization

/-! ### Two-level lexicographic optimality and Sherali's Big-$M$ scalarization -/

section TwoLevelPreorder

variable {α β γ : Type*} [Preorder β] [Preorder γ]

/-- Two-level lexicographic optimality on a feasible set `F`: `x ∈ F` and for every `y ∈ F`,
either `f x < f y` strictly improves the primary objective, or `f x = f y` and `g x ≤ g y`
on the secondary objective. -/
@[expose]
def IsTwoLevelLexMinOn (F : Set α) (f : α → β) (g : α → γ) (x : α) : Prop :=
  x ∈ F ∧ ∀ y ∈ F, f x < f y ∨ (f x = f y ∧ g x ≤ g y)

/-- Logical characterization of `PaperLib.Optimization.Multiobjective.IsTwoLevelLexMinOn`. -/
@[grind =]
theorem isTwoLevelLexMinOn_iff {F : Set α} {f : α → β} {g : α → γ} {x : α} :
    IsTwoLevelLexMinOn F f g x ↔ x ∈ F ∧ ∀ y ∈ F, f x < f y ∨ (f x = f y ∧ g x ≤ g y) :=
  Iff.rfl

/-- Feasibility projection for `IsTwoLevelLexMinOn`. -/
theorem IsTwoLevelLexMinOn.mem {F : Set α} {f : α → β} {g : α → γ} {x : α}
    (h : IsTwoLevelLexMinOn F f g x) : x ∈ F :=
  h.1

/-- A two-level lexicographic minimizer minimizes the primary objective `f` over `F`. -/
theorem IsTwoLevelLexMinOn.isMinOn_primary {F : Set α} {f : α → β} {g : α → γ} {x : α}
    (h : IsTwoLevelLexMinOn F f g x) : IsMinOn f F x :=
  fun _ hy ↦ (h.2 _ hy).elim le_of_lt fun ⟨heq, _⟩ ↦ heq.le

/-- A two-level lexicographic minimizer minimizes the secondary objective `g` over the
primary-optimal level set `{y ∈ F | f y = f x}`. -/
theorem IsTwoLevelLexMinOn.isMinOn_secondary {F : Set α} {f : α → β} {g : α → γ} {x : α}
    (h : IsTwoLevelLexMinOn F f g x) : IsMinOn g {y ∈ F | f y = f x} x :=
  fun _ ⟨hyF, hfy⟩ ↦
    (h.2 _ hyF).elim (fun hlt ↦ absurd (hfy ▸ hlt) (lt_irrefl _)) fun ⟨_, hg⟩ ↦ hg

/-- Restriction of `IsTwoLevelLexMinOn` to a subset `S ⊆ T` containing `x`. -/
theorem IsTwoLevelLexMinOn.of_subset {S T : Set α} {f : α → β} {g : α → γ} {x : α}
    (hT : IsTwoLevelLexMinOn T f g x) (hST : S ⊆ T) (hxS : x ∈ S) :
    IsTwoLevelLexMinOn S f g x :=
  ⟨hxS, fun _ hy ↦ hT.2 _ (hST hy)⟩

/-- Characterization of `IsTwoLevelLexMinOn` on `Set.univ`. -/
theorem isTwoLevelLexMinOn_univ_iff {f : α → β} {g : α → γ} {x : α} :
    IsTwoLevelLexMinOn Set.univ f g x ↔ ∀ y, f x < f y ∨ (f x = f y ∧ g x ≤ g y) := by
  simp only [isTwoLevelLexMinOn_iff, Set.mem_univ, forall_const, true_and]

end TwoLevelPreorder

section TwoLevelPartialOrder

variable {α β γ : Type*} [PartialOrder β] [Preorder γ]

/-- Over `[PartialOrder β]`, `IsTwoLevelLexMinOn F f g x` is equivalent to `x ∈ F` together with
primary optimality `IsMinOn f F x` and secondary optimality `IsMinOn g {y ∈ F | f y = f x} x` on
the primary-optimal slice. -/
theorem isTwoLevelLexMinOn_iff_isMinOn_and {F : Set α} {f : α → β} {g : α → γ} {x : α} :
    IsTwoLevelLexMinOn F f g x ↔ x ∈ F ∧ IsMinOn f F x ∧ IsMinOn g {y ∈ F | f y = f x} x := by
  refine ⟨fun h ↦ ⟨h.mem, h.isMinOn_primary, h.isMinOn_secondary⟩, ?_⟩
  rintro ⟨hx, hf, hg⟩
  refine ⟨hx, fun y hy ↦ ?_⟩
  rcases lt_or_eq_of_le (hf hy) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hg ⟨hy, heq.symm⟩⟩

/-- For `x ∈ F` and `[PartialOrder β]`, `IsTwoLevelLexMinOn F f g x` is equivalent to
`IsMinOn f F x ∧ IsMinOn g {y ∈ F | f y = f x} x`. -/
theorem isTwoLevelLexMinOn_iff_isMinOn_of_mem {F : Set α} {f : α → β} {g : α → γ} {x : α}
    (hx : x ∈ F) :
    IsTwoLevelLexMinOn F f g x ↔ IsMinOn f F x ∧ IsMinOn g {y ∈ F | f y = f x} x := by
  simp only [isTwoLevelLexMinOn_iff_isMinOn_and, hx, true_and]

/-- Any two lexicographic minimizers on `F` attain the same primary value `f x = f y`. -/
theorem IsTwoLevelLexMinOn.primary_eq {F : Set α} {f : α → β} {g : α → γ} {x y : α}
    (hx : IsTwoLevelLexMinOn F f g x) (hy : IsTwoLevelLexMinOn F f g y) : f x = f y :=
  le_antisymm (hx.isMinOn_primary hy.mem) (hy.isMinOn_primary hx.mem)

end TwoLevelPartialOrder

/-- Over `[PartialOrder β] [PartialOrder γ]`, any two lexicographic minimizers on `F` attain the
same secondary value `g x = g y`. -/
theorem IsTwoLevelLexMinOn.secondary_eq {α β γ : Type*} [PartialOrder β] [PartialOrder γ]
    {F : Set α} {f : α → β} {g : α → γ} {x y : α}
    (hx : IsTwoLevelLexMinOn F f g x) (hy : IsTwoLevelLexMinOn F f g y) : g x = g y :=
  le_antisymm (hx.isMinOn_secondary ⟨hy.mem, (hx.primary_eq hy).symm⟩)
    (hy.isMinOn_secondary ⟨hx.mem, hx.primary_eq hy⟩)

section TwoLevelLinearOrder

variable {α β γ : Type*} [LinearOrder β] [LinearOrder γ]

/-- Every finite nonempty feasible set `F` attains a two-level lexicographic minimum `(f, g)`
into linearly ordered codomains `β` and `γ`. -/
theorem exists_isTwoLevelLexMinOn_of_finite {F : Set α} (hF : F.Finite) (hne : F.Nonempty)
    (f : α → β) (g : α → γ) : ∃ x, IsTwoLevelLexMinOn F f g x := by
  obtain ⟨x₀, hx₀, hfmin⟩ := Set.exists_min_image F f hF hne
  let Fopt : Set α := {y ∈ F | f y = f x₀}
  have hFopt : Fopt.Finite := hF.subset fun _ hy ↦ hy.1
  have hneOpt : Fopt.Nonempty := ⟨x₀, hx₀, rfl⟩
  obtain ⟨x, ⟨hxF, hfx⟩, hgmin⟩ := Set.exists_min_image Fopt g hFopt hneOpt
  refine ⟨x, isTwoLevelLexMinOn_iff_isMinOn_and.mpr ⟨hxF, fun y hy ↦ ?_, fun y ⟨hyF, hfy⟩ ↦ ?_⟩⟩
  · simpa [hfx] using hfmin y hy
  · exact hgmin y ⟨hyF, hfy.trans hfx⟩

end TwoLevelLinearOrder

/-- Bridge identifying two-level lexicographic optimality `IsTwoLevelLexMinOn F f g x` with
`IsLexMinOn F (fun y ↦ ![f y, g y]) x` when both objectives map into a common linear order `β`. -/
theorem isTwoLevelLexMinOn_iff_isLexMinOn {α β : Type*} [LinearOrder β] {F : Set α}
    {f g : α → β} {x : α} :
    IsTwoLevelLexMinOn F f g x ↔ IsLexMinOn F (fun y ↦ ![f y, g y]) x := by
  rw [isTwoLevelLexMinOn_iff, isLexMinOn_fin_two_iff]
  rfl

section SheraliDefs

/-- Sherali's lexicographic Big-$M$ scalarization objective `x ↦ g x + M * f x`. -/
@[expose]
def sheraliObj {α β : Type*} [Add β] [Mul β] (M : β) (f g : α → β) (x : α) : β :=
  g x + M * f x

/-- Evaluation lemma for `PaperLib.Optimization.Multiobjective.sheraliObj`. -/
@[grind =]
theorem sheraliObj_apply {α β : Type*} [Add β] [Mul β] (M : β) (f g : α → β) (x : α) :
    sheraliObj M f g x = g x + M * f x :=
  rfl

/-- Sherali's Big-$M$ scalarization specialized to an integer-valued primary objective `f : α → ℤ`:
`x ↦ g x + M * (f x : β)`. -/
@[expose]
def sheraliIntObj {α β : Type*} [Add β] [Mul β] [IntCast β]
    (M : β) (f : α → ℤ) (g : α → β) (x : α) : β :=
  g x + M * (f x : β)

/-- Evaluation lemma for `PaperLib.Optimization.Multiobjective.sheraliIntObj`. -/
@[grind =]
theorem sheraliIntObj_apply {α β : Type*} [Add β] [Mul β] [IntCast β]
    (M : β) (f : α → ℤ) (g : α → β) (x : α) :
    sheraliIntObj M f g x = g x + M * (f x : β) :=
  rfl

/-- Bridge expressing `sheraliIntObj` as `sheraliObj` applied to `fun y ↦ (f y : β)`. -/
theorem sheraliIntObj_eq_sheraliObj {α β : Type*} [Add β] [Mul β] [IntCast β]
    (M : β) (f : α → ℤ) (g : α → β) (x : α) :
    sheraliIntObj M f g x = sheraliObj M (fun y ↦ (f y : β)) g x :=
  rfl

end SheraliDefs

section SheraliEquiv

variable {α β : Type*} [Ring β] [LinearOrder β] [IsStrictOrderedRing β]

private lemma mul_pos_nonneg_of_bound {g : α → β} {F : Set α} {δ D M : β}
    (hδ_pos : 0 < δ) (hD : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ D) (hM : D < M * δ)
    {x : α} (hx : x ∈ F) : 0 ≤ M := by
  have hD_nonneg : 0 ≤ D := by simpa only [sub_self] using hD x hx x hx
  exact (pos_of_mul_pos_left (lt_of_le_of_lt hD_nonneg hM) hδ_pos.le).le

/-- Under Sherali's Big-$M$ gap condition `D < M * δ`, every strict primary improvement `f x < f y`
within `F` forces a strict improvement `sheraliObj M f g x < sheraliObj M f g y` in the
scalarized objective. -/
theorem sheraliObj_lt_of_primary_lt {F : Set α} {f g : α → β} {δ D M : β}
    (hδ_pos : 0 < δ) (hδ : ∀ x ∈ F, ∀ y ∈ F, f x < f y → δ ≤ f y - f x)
    (hD : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ D) (hM : D < M * δ)
    {x y : α} (hx : x ∈ F) (hy : y ∈ F) (hf : f x < f y) :
    sheraliObj M f g x < sheraliObj M f g y := by
  have hM_nonneg : 0 ≤ M := mul_pos_nonneg_of_bound hδ_pos hD hM hx
  have hgap : M * δ ≤ M * f y - M * f x := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hδ x hx y hy hf) hM_nonneg
  have hdiff : g x - g y < M * f y - M * f x :=
    lt_of_le_of_lt (hD x hx y hy) (lt_of_lt_of_le hM hgap)
  rw [sheraliObj_apply, sheraliObj_apply]
  have hadd : (g x - g y) + (g y + M * f x) < (M * f y - M * f x) + (g y + M * f x) :=
    add_lt_add_left hdiff (g y + M * f x)
  rw [← add_assoc, sub_add_cancel, add_comm (g y) (M * f x), ← add_assoc, sub_add_cancel,
    add_comm (M * f y) (g y)] at hadd
  exact hadd

/-- Under Sherali's Big-$M$ gap condition `D < M * δ`, any feasible inequality
`sheraliObj M f g x ≤ sheraliObj M f g y` implies `f x ≤ f y` on the primary objective. -/
theorem primary_le_of_sheraliObj_le {F : Set α} {f g : α → β} {δ D M : β}
    (hδ_pos : 0 < δ) (hδ : ∀ x ∈ F, ∀ y ∈ F, f x < f y → δ ≤ f y - f x)
    (hD : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ D) (hM : D < M * δ)
    {x y : α} (hx : x ∈ F) (hy : y ∈ F)
    (hle : sheraliObj M f g x ≤ sheraliObj M f g y) :
    f x ≤ f y := by
  by_contra hgt
  rw [not_le] at hgt
  exact not_lt_of_ge hle (sheraliObj_lt_of_primary_lt hδ_pos hδ hD hM hy hx hgt)

/-- Sherali's exact lexicographic Big-$M$ equivalence theorem: when `0 < δ`, every primary gap
within `F` is at least `δ`, secondary variations within `F` satisfy `g x - g y ≤ D`, and
`D < M * δ`, a point `x` is a feasible minimizer of `sheraliObj M f g` on `F` if and only if
`x` is a lexicographic minimizer `IsTwoLevelLexMinOn F f g x`. -/
theorem isMinOn_sheraliObj_iff_isTwoLevelLexMinOn {F : Set α} {f g : α → β} {δ D M : β}
    (hδ_pos : 0 < δ) (hδ : ∀ x ∈ F, ∀ y ∈ F, f x < f y → δ ≤ f y - f x)
    (hD : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ D) (hM : D < M * δ) {x : α} :
    (x ∈ F ∧ IsMinOn (sheraliObj M f g) F x) ↔ IsTwoLevelLexMinOn F f g x := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hle : sheraliObj M f g x ≤ sheraliObj M f g y := hmin hy
    rcases lt_or_eq_of_le (primary_le_of_sheraliObj_le hδ_pos hδ hD hM hx hy hle) with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      simp only [sheraliObj_apply, heq] at hle
      exact le_of_add_le_add_right hle
  · intro hlex
    refine ⟨hlex.mem, fun y hy ↦ ?_⟩
    rcases hlex.2 y hy with hlt | ⟨heq, hgle⟩
    · exact (sheraliObj_lt_of_primary_lt hδ_pos hδ hD hM hlex.mem hy hlt).le
    · change sheraliObj M f g x ≤ sheraliObj M f g y
      simp only [sheraliObj_apply, heq]
      exact add_le_add_left hgle (M * f y)

/-- Equivalence between `sheraliObj M f g` minimization and `IsLexMinOn F (fun y ↦ ![f y, g y])`
under Sherali's Big-$M$ gap condition. -/
theorem isMinOn_sheraliObj_iff_isLexMinOn {F : Set α} {f g : α → β} {δ D M : β}
    (hδ_pos : 0 < δ) (hδ : ∀ x ∈ F, ∀ y ∈ F, f x < f y → δ ≤ f y - f x)
    (hD : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ D) (hM : D < M * δ) {x : α} :
    (x ∈ F ∧ IsMinOn (sheraliObj M f g) F x) ↔ IsLexMinOn F (fun y ↦ ![f y, g y]) x := by
  rw [isMinOn_sheraliObj_iff_isTwoLevelLexMinOn hδ_pos hδ hD hM]
  exact isTwoLevelLexMinOn_iff_isLexMinOn

/-- Under Sherali's Big-$M$ hypotheses, every feasible minimizer of `sheraliObj M f g` on `F`
minimizes the primary objective `f` on `F`. -/
theorem isMinOn_primary_of_isMinOn_sheraliObj {F : Set α} {f g : α → β} {δ D M : β}
    (hδ_pos : 0 < δ) (hδ : ∀ x ∈ F, ∀ y ∈ F, f x < f y → δ ≤ f y - f x)
    (hD : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ D) (hM : D < M * δ)
    {x : α} (hx : x ∈ F) (hmin : IsMinOn (sheraliObj M f g) F x) :
    IsMinOn f F x :=
  ((isMinOn_sheraliObj_iff_isTwoLevelLexMinOn hδ_pos hδ hD hM).mp ⟨hx, hmin⟩).isMinOn_primary

/-- Under Sherali's Big-$M$ hypotheses, every feasible minimizer of `sheraliObj M f g` on `F`
minimizes the secondary objective `g` on the primary-optimal slice `{y ∈ F | f y = f x}`. -/
theorem isMinOn_secondary_on_primaryOpt_of_isMinOn_sheraliObj
    {F : Set α} {f g : α → β} {δ D M : β}
    (hδ_pos : 0 < δ) (hδ : ∀ x ∈ F, ∀ y ∈ F, f x < f y → δ ≤ f y - f x)
    (hD : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ D) (hM : D < M * δ)
    {x : α} (hx : x ∈ F) (hmin : IsMinOn (sheraliObj M f g) F x) :
    IsMinOn g {y ∈ F | f y = f x} x :=
  ((isMinOn_sheraliObj_iff_isTwoLevelLexMinOn hδ_pos hδ hD hM).mp ⟨hx, hmin⟩).isMinOn_secondary

private lemma isTwoLevelLexMinOn_intCast_iff {γ : Type*} [Preorder γ]
    {F : Set α} {f : α → ℤ} {g : α → γ} {x : α} :
    IsTwoLevelLexMinOn F (fun y ↦ (f y : β)) g x ↔ IsTwoLevelLexMinOn F f g x := by
  simp only [isTwoLevelLexMinOn_iff, Int.cast_lt, Int.cast_strictMono.injective.eq_iff]

private lemma one_le_sub_intCast_of_lt {x y : α} {f : α → ℤ}
    (h : (f x : β) < (f y : β)) : (1 : β) ≤ (f y : β) - (f x : β) := by
  have hlt : 0 < f y - f x := Int.sub_pos.mpr (Int.cast_lt.mp h)
  simpa only [Int.cast_sub] using Int.cast_one_le_of_pos (R := β) hlt

/-- Integer-primary Sherali strict improvement: for `f : α → ℤ`, `g x - g y ≤ D` on `F`, and
`D < M`, every strict primary improvement `f x < f y` within `F` yields
`sheraliIntObj M f g x < sheraliIntObj M f g y`. -/
theorem sheraliIntObj_lt_of_primary_lt {F : Set α} {f : α → ℤ} {g : α → β} {D M : β}
    (hD : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ D) (hM : D < M)
    {x y : α} (hx : x ∈ F) (hy : y ∈ F) (hf : f x < f y) :
    sheraliIntObj M f g x < sheraliIntObj M f g y := by
  have hM' : D < M * (1 : β) := by simpa only [mul_one] using hM
  exact sheraliObj_lt_of_primary_lt (f := fun y ↦ (f y : β)) zero_lt_one
    (fun _ _ _ _ hlt ↦ one_le_sub_intCast_of_lt hlt) hD hM' hx hy (Int.cast_lt.mpr hf)

/-- Integer-primary Sherali primary reflection: for `f : α → ℤ`, `g x - g y ≤ D` on `F`, and
`D < M`, `sheraliIntObj M f g x ≤ sheraliIntObj M f g y` implies `f x ≤ f y`. -/
theorem primary_le_of_sheraliIntObj_le {F : Set α} {f : α → ℤ} {g : α → β} {D M : β}
    (hD : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ D) (hM : D < M)
    {x y : α} (hx : x ∈ F) (hy : y ∈ F)
    (hle : sheraliIntObj M f g x ≤ sheraliIntObj M f g y) :
    f x ≤ f y := by
  have hM' : D < M * (1 : β) := by simpa only [mul_one] using hM
  exact Int.cast_le.mp (primary_le_of_sheraliObj_le (f := fun y ↦ (f y : β)) zero_lt_one
    (fun _ _ _ _ hlt ↦ one_le_sub_intCast_of_lt hlt) hD hM' hx hy hle)

/-- Integer-primary Sherali equivalence: when `f : α → ℤ`, `g x - g y ≤ D` for all `x, y ∈ F`,
and `D < M`, minimizing `sheraliIntObj M f g` on `F` is equivalent to
`IsTwoLevelLexMinOn F f g x`. -/
theorem isMinOn_sheraliIntObj_iff_isTwoLevelLexMinOn {F : Set α} {f : α → ℤ} {g : α → β}
    {D M : β} (hD : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ D) (hM : D < M) {x : α} :
    (x ∈ F ∧ IsMinOn (sheraliIntObj M f g) F x) ↔ IsTwoLevelLexMinOn F f g x := by
  have hM' : D < M * (1 : β) := by simpa only [mul_one] using hM
  have hcast := isMinOn_sheraliObj_iff_isTwoLevelLexMinOn (f := fun y ↦ (f y : β)) zero_lt_one
    (fun _ _ _ _ hlt ↦ one_le_sub_intCast_of_lt hlt) hD hM' (x := x)
  exact hcast.trans (isTwoLevelLexMinOn_intCast_iff (β := β))

/-- Under integer-primary Sherali hypotheses (`g x - g y ≤ D` and `D < M`), every feasible
minimizer of `sheraliIntObj M f g` minimizes the primary objective `f` on `F`. -/
theorem isMinOn_primary_of_isMinOn_sheraliIntObj {F : Set α} {f : α → ℤ} {g : α → β} {D M : β}
    (hD : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ D) (hM : D < M)
    {x : α} (hx : x ∈ F) (hmin : IsMinOn (sheraliIntObj M f g) F x) :
    IsMinOn f F x :=
  ((isMinOn_sheraliIntObj_iff_isTwoLevelLexMinOn hD hM).mp ⟨hx, hmin⟩).isMinOn_primary

/-- Under integer-primary Sherali hypotheses (`g x - g y ≤ D` and `D < M`), every feasible
minimizer of `sheraliIntObj M f g` minimizes `g` on the primary-optimal slice
`{y ∈ F | f y = f x}`. -/
theorem isMinOn_secondary_on_primaryOpt_of_isMinOn_sheraliIntObj
    {F : Set α} {f : α → ℤ} {g : α → β} {D M : β}
    (hD : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ D) (hM : D < M)
    {x : α} (hx : x ∈ F) (hmin : IsMinOn (sheraliIntObj M f g) F x) :
    IsMinOn g {y ∈ F | f y = f x} x :=
  ((isMinOn_sheraliIntObj_iff_isTwoLevelLexMinOn hD hM).mp ⟨hx, hmin⟩).isMinOn_secondary

private lemma diff_le_of_nonneg_le {F : Set α} {g : α → β} {U : β}
    (hg : ∀ x ∈ F, 0 ≤ g x ∧ g x ≤ U) : ∀ x ∈ F, ∀ y ∈ F, g x - g y ≤ U :=
  fun x hx y hy ↦ le_trans (sub_le_self (g x) (hg y hy).1) (hg x hx).2

/-- Box-bounded specialization of Sherali's integer-primary equivalence: if `0 ≤ g x ∧ g x ≤ U`
for all `x ∈ F` and `U < M`, then minimizing `sheraliIntObj M f g` on `F` is equivalent to
`IsTwoLevelLexMinOn F f g x`. -/
theorem isMinOn_sheraliIntObj_iff_isTwoLevelLexMinOn_of_nonneg_le
    {F : Set α} {f : α → ℤ} {g : α → β} {U M : β}
    (hg : ∀ x ∈ F, 0 ≤ g x ∧ g x ≤ U) (hM : U < M) {x : α} :
    (x ∈ F ∧ IsMinOn (sheraliIntObj M f g) F x) ↔ IsTwoLevelLexMinOn F f g x :=
  isMinOn_sheraliIntObj_iff_isTwoLevelLexMinOn (diff_le_of_nonneg_le hg) hM

/-- Under `0 ≤ g x ∧ g x ≤ U` on `F` and `U < M`, every feasible minimizer of
`sheraliIntObj M f g` minimizes the primary objective `f` on `F`. -/
theorem isMinOn_primary_of_isMinOn_sheraliIntObj_of_nonneg_le
    {F : Set α} {f : α → ℤ} {g : α → β} {U M : β}
    (hg : ∀ x ∈ F, 0 ≤ g x ∧ g x ≤ U) (hM : U < M)
    {x : α} (hx : x ∈ F) (hmin : IsMinOn (sheraliIntObj M f g) F x) :
    IsMinOn f F x :=
  isMinOn_primary_of_isMinOn_sheraliIntObj (diff_le_of_nonneg_le hg) hM hx hmin

/-- Under `0 ≤ g x ∧ g x ≤ U` on `F` and `U < M`, every feasible minimizer of
`sheraliIntObj M f g` minimizes `g` on the primary-optimal slice `{y ∈ F | f y = f x}`. -/
theorem isMinOn_secondary_on_primaryOpt_of_isMinOn_sheraliIntObj_of_nonneg_le
    {F : Set α} {f : α → ℤ} {g : α → β} {U M : β}
    (hg : ∀ x ∈ F, 0 ≤ g x ∧ g x ≤ U) (hM : U < M)
    {x : α} (hx : x ∈ F) (hmin : IsMinOn (sheraliIntObj M f g) F x) :
    IsMinOn g {y ∈ F | f y = f x} x :=
  isMinOn_secondary_on_primaryOpt_of_isMinOn_sheraliIntObj (diff_le_of_nonneg_le hg) hM hx hmin

/-- On any finite feasible set `F`, for every integer-valued primary objective `f : α → ℤ` and
secondary objective `g : α → β`, there exists a threshold `M : β` such that `sheraliIntObj M f g`
exactly captures `IsTwoLevelLexMinOn F f g`. -/
theorem exists_sheraliIntObj_iff_isTwoLevelLexMinOn_of_finite
    {F : Set α} (hF : F.Finite) (f : α → ℤ) (g : α → β) :
    ∃ M : β, ∀ x, (x ∈ F ∧ IsMinOn (sheraliIntObj M f g) F x) ↔ IsTwoLevelLexMinOn F f g x := by
  by_cases hne : F.Nonempty
  · obtain ⟨xMax, _, hgmax⟩ := Set.exists_max_image F g hF hne
    obtain ⟨xMin, _, hgmin⟩ := Set.exists_min_image F g hF hne
    refine ⟨(g xMax - g xMin) + 1, fun x ↦ ?_⟩
    exact isMinOn_sheraliIntObj_iff_isTwoLevelLexMinOn
      (fun a ha b hb ↦ sub_le_sub (hgmax a ha) (hgmin b hb))
      (lt_add_one (g xMax - g xMin))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨0, fun x ↦ ?_⟩
    simp only [Set.mem_empty_iff_false, false_and, isTwoLevelLexMinOn_iff]

end SheraliEquiv

/-! ### Separating theorems and concrete sharpness examples -/

section Witnesses

private def polyWitnessJ (x : ℝ) : Fin 2 → ℝ := ![x, -x ^ 2]

private theorem isLexMinOn_poly_witness : IsLexMinOn (Set.Ici (0 : ℝ)) polyWitnessJ 0 := by
  rw [isLexMinOn_fin_two_iff]
  refine ⟨le_rfl, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact Or.inr ⟨rfl, le_rfl⟩
  · exact Or.inl hpos

private theorem isMinOn_epsilonWeightedObj_poly_witness :
    IsMinOn (epsilonWeightedObj polyWitnessJ) (Set.Ici (0 : ℝ)) 0 :=
  (isMinOn_epsilonWeightedObj_iff_isLexMinOn le_rfl).mpr isLexMinOn_poly_witness

private theorem not_isMinOn_weightedObj_poly_witness {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0)
    (hw1 : 0 < w 1) :
    ¬ IsMinOn (weightedObj w polyWitnessJ) (Set.Ici (0 : ℝ)) 0 := by
  intro hmin
  let x : ℝ := w 0 / w 1 + 1
  have hx_mem : x ∈ Set.Ici (0 : ℝ) := add_nonneg (div_nonneg hw0 hw1.le) zero_le_one
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (div_nonneg hw0 hw1.le))
  have hle : weightedObj w polyWitnessJ 0 ≤ weightedObj w polyWitnessJ x := hmin hx_mem
  simp only [weightedObj_fin_two, polyWitnessJ, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hle
  have h0 : w 0 * 0 + w 1 * -0 ^ 2 = 0 := by ring
  have hval : w 0 * x + w 1 * -x ^ 2 = -x * w 1 := by
    dsimp [x]
    field_simp [hw1.ne']
    ring
  rw [h0, hval] at hle
  nlinarith

/-- Separation between `IsLexMinOn` / `epsilonWeightedObj` and every positive real weighted sum:
there exist `S ⊆ ℝ` and `J : ℝ → Fin 2 → ℝ` with a lexicographic and `epsilonWeightedObj`
minimizer `uStar` that minimizes `weightedObj w J` for no positive `w : Fin 2 → ℝ`. -/
theorem exists_isLexMinOn_not_isMinOn_weightedObj :
    ∃ (S : Set ℝ) (J : ℝ → Fin 2 → ℝ) (uStar : ℝ),
      IsLexMinOn S J uStar ∧ IsMinOn (epsilonWeightedObj J) S uStar ∧
        ∀ w : Fin 2 → ℝ, (∀ i, 0 < w i) → ¬ IsMinOn (weightedObj w J) S uStar :=
  ⟨Set.Ici 0, polyWitnessJ, 0, isLexMinOn_poly_witness, isMinOn_epsilonWeightedObj_poly_witness,
    fun _ hw ↦ not_isMinOn_weightedObj_poly_witness (hw 0).le (hw 1)⟩

/-- Sharpness counterexample for `[NeZero n]` in `IsLexMinOn.isWeaklyEfficient`: on `n = 0`,
`uStar = 0` is lexicographically minimal on `Set.univ` for `Fin.elim0` yet fails weak Pareto
efficiency (`StronglyDominates` holds vacuously). -/
theorem exists_isLexMinOn_not_isWeaklyEfficient_zero :
    ∃ (S : Set ℝ) (J : ℝ → Fin 0 → ℝ) (uStar : ℝ),
      IsLexMinOn S J uStar ∧ ¬ IsWeaklyEfficient S J uStar := by
  refine ⟨Set.univ, fun _ ↦ Fin.elim0, 0, isLexMinOn_zero.mpr trivial, fun hweak ↦ ?_⟩
  exact hweak.not_stronglyDominates (u := 0) trivial fun i ↦ i.elim0

/-- Pareto efficiency does not imply lexicographic optimality: on `{![0, 2], ![1, 0]}`, `![1, 0]`
is Pareto efficient yet fails `IsLexMinOn`. -/
theorem exists_isEfficient_not_isLexMinOn :
    ∃ (S : Set (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Fin 2 → ℝ) (uStar : Fin 2 → ℝ),
      IsEfficient S J uStar ∧ ¬ IsLexMinOn S J uStar := by
  refine ⟨{![0, 2], ![1, 0]}, id, ![1, 0], ⟨by simp, ?_⟩, fun hlex ↦ ?_⟩
  · rintro v (rfl | rfl) hlt
    · have h1 := (Pi.lt_def.mp hlt).1 1; norm_num at h1
    · exact lt_irrefl _ hlt
  · have hle := hlex.isMinOn_coord_zero (by decide : 0 < 2) (by simp : (![0, 2] : Fin 2 → ℝ) ∈ _)
    norm_num at hle

/-- Uniqueness of `x⋆ = 0` for `polyWitnessJ` on `[0, ∞)`. -/
example {x : ℝ} (h : IsLexMinOn (Set.Ici (0 : ℝ)) polyWitnessJ x) : x = 0 := by
  have hx0 : 0 ≤ x := h.mem
  have hle := h.isMinOn_coord_zero (by decide : 0 < 2) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  simp only [polyWitnessJ] at hle
  exact le_antisymm hle hx0

/-- Sharpness of `0 < ArchimedeanClass.mk (w 1 / w 0)` (commensurable positive weights). -/
example {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    (∀ i : Fin 2, 0 < (![(w₀ : ℝ*), (w₁ : ℝ*)] i)) ∧
      ArchimedeanClass.mk ((![(w₀ : ℝ*), (w₁ : ℝ*)] 1) / (![(w₀ : ℝ*), (w₁ : ℝ*)] 0)) = 0 ∧
        IsLexMinOn (Set.Ici (0 : ℝ)) polyWitnessJ 0 ∧
          ¬ IsMinOn (hyperrealWeightedObj ![(w₀ : ℝ*), (w₁ : ℝ*)] polyWitnessJ)
              (Set.Ici (0 : ℝ)) 0 := by
  refine ⟨fun i ↦ ?_, ?_, isLexMinOn_poly_witness, fun hmin ↦ ?_⟩
  · fin_cases i <;> simpa using ‹_›
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Hyperreal.coe_div, Hyperreal.archimedeanClassMk_coe (div_ne_zero hw₁.ne' hw₀.ne')]
  · let x : ℝ := w₀ / w₁ + 1
    have hx_mem : x ∈ Set.Ici (0 : ℝ) := add_nonneg (div_nonneg hw₀.le hw₁.le) zero_le_one
    have hle := hmin hx_mem
    simp only [hyperrealWeightedObj_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      polyWitnessJ] at hle
    have hle_coe : ((w₀ * 0 + w₁ * (-(0 : ℝ) ^ 2) : ℝ) : ℝ*) ≤
        ((w₀ * x + w₁ * (-x ^ 2) : ℝ) : ℝ*) := by
      simpa only [Set.mem_ofPred_eq, Hyperreal.coe_add, Hyperreal.coe_mul] using hle
    have hle_real : w₀ * 0 + w₁ * (-(0 : ℝ) ^ 2) ≤ w₀ * x + w₁ * (-x ^ 2) :=
      Hyperreal.coe_le_coe.mp hle_coe
    have h0 : w₀ * 0 + w₁ * (-(0 : ℝ) ^ 2) = 0 := by ring
    have hval : w₀ * x + w₁ * (-x ^ 2) = -x * w₁ := by
      dsimp [x]
      field_simp [hw₁.ne']
      ring
    rw [h0, hval] at hle_real
    have hx_pos : 0 < x :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (div_nonneg hw₀.le hw₁.le))
    nlinarith

/-- Equal hyperreal weights `![1, 1]` minimize `![1, 0]` on `{![0, 2], ![1, 0]}` without
lexicographic minimality. -/
example :
    IsMinOn (hyperrealWeightedObj (![1, 1] : Fin 2 → ℝ*) id)
      ({![(0 : ℝ), 2], ![1, 0]} : Set (Fin 2 → ℝ)) ![1, 0] ∧
      ¬ IsLexMinOn ({![(0 : ℝ), 2], ![1, 0]} : Set (Fin 2 → ℝ)) id ![1, 0] := by
  constructor
  · intro v hv
    rcases hv with rfl | rfl
    · simp only [hyperrealWeightedObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul]
      norm_cast
      norm_num
    · exact le_refl (hyperrealWeightedObj (![1, 1] : Fin 2 → ℝ*) id ![1, 0])
  · intro hlex
    have h02 : (![0, 2] : Fin 2 → ℝ) ∈ ({![(0 : ℝ), 2], ![1, 0]} : Set (Fin 2 → ℝ)) := by simp
    have hle := hlex.isMinOn_coord_zero (by decide : 0 < 2) h02
    norm_num at hle

/-- Explicit three-point sequential level-set peeling on `{![0, 5], ![0, 2], ![1, 0]}`. -/
example :
    let S : Set (Fin 2 → ℝ) := {![0, 5], ![0, 2], ![1, 0]}
    lexLevelSet S id 1 = {![0, 5], ![0, 2]} ∧ lexLevelSet S id 2 = {![0, 2]} ∧
      IsLexMinOn S id ![0, 2] ∧ ¬ IsLexMinOn S id ![0, 5] ∧ ¬ IsLexMinOn S id ![1, 0] := by
  intro S
  have h1 : lexLevelSet S id 1 = {![0, 5], ![0, 2]} := by
    ext v
    rw [mem_lexLevelSet_succ_of_lt (by decide : 0 < 2), lexLevelSet_zero]
    constructor
    · rintro ⟨(rfl | rfl | rfl), hvmin⟩
      · simp
      · simp
      · have hle := hvmin (by simp [S] : ![0, 5] ∈ S); norm_num at hle
    · rintro (rfl | rfl) <;> refine ⟨by simp [S], ?_⟩ <;> rintro w (rfl | rfl | rfl) <;> norm_num
  have h2 : lexLevelSet S id 2 = {![0, 2]} := by
    ext v
    rw [mem_lexLevelSet_succ_of_lt (by decide : 1 < 2), h1]
    constructor
    · rintro ⟨(rfl | rfl), hvmin⟩
      · have hle := hvmin (by simp : (![0, 2] : Fin 2 → ℝ) ∈ ({![0, 5], ![0, 2]} : Set _))
        norm_num at hle
      · rfl
    · rintro rfl; refine ⟨by simp, ?_⟩; rintro w (rfl | rfl) <;> norm_num
  refine ⟨h1, h2, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [← mem_lexLevelSet_iff_isLexMinOn, h2, Set.mem_singleton_iff]
  · simp only [← mem_lexLevelSet_iff_isLexMinOn, h2, Set.mem_singleton_iff] at h
    have h1' := congrFun h 1; norm_num at h1'
  · simp only [← mem_lexLevelSet_iff_isLexMinOn, h2, Set.mem_singleton_iff] at h
    have h0' := congrFun h 0; norm_num at h0'

/-- Positive witness for `sheraliIntObj` on `Fin 3` over `ℤ`. -/
example :
    (∀ x : Fin 3, 0 ≤ (![0, 10, 4] : Fin 3 → ℤ) x ∧ (![0, 10, 4] : Fin 3 → ℤ) x ≤ 10) ∧
      (10 : ℤ) < 11 ∧
      (∀ x : Fin 3,
        IsMinOn (sheraliIntObj (11 : ℤ) (![2, 1, 1] : Fin 3 → ℤ) ![0, 10, 4]) Set.univ x ↔
          x = 2) ∧
      (∀ x : Fin 3,
        IsTwoLevelLexMinOn Set.univ (![2, 1, 1] : Fin 3 → ℤ) (![0, 10, 4] : Fin 3 → ℤ) x ↔
          x = 2) := by
  refine ⟨fun x ↦ by fin_cases x <;> norm_num, by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩
  · fin_cases x <;>
      simp only [isMinOn_iff, Set.mem_univ, forall_const, sheraliIntObj_apply] <;> decide
  · fin_cases x <;>
      simp only [isTwoLevelLexMinOn_iff, Set.mem_univ, forall_const, true_and] <;> decide

/-- Boundary-equality (`M = U`) and sub-threshold (`M < U`) sharpness for `sheraliIntObj` on
`Fin 2` over `ℤ`. -/
example :
    (∀ x : Fin 2, 0 ≤ (![10, 0] : Fin 2 → ℤ) x ∧ (![10, 0] : Fin 2 → ℤ) x ≤ 10) ∧
      IsMinOn (sheraliIntObj (10 : ℤ) (![0, 1] : Fin 2 → ℤ) ![10, 0]) Set.univ 1 ∧
      (∀ x : Fin 2,
        IsMinOn (sheraliIntObj (9 : ℤ) (![0, 1] : Fin 2 → ℤ) ![10, 0]) Set.univ x ↔ x = 1) ∧
      ¬ IsMinOn (![0, 1] : Fin 2 → ℤ) Set.univ 1 ∧
      ¬ IsTwoLevelLexMinOn Set.univ (![0, 1] : Fin 2 → ℤ) (![10, 0] : Fin 2 → ℤ) 1 := by
  refine ⟨fun x ↦ by fin_cases x <;> norm_num,
    fun y _ ↦ by fin_cases y <;> norm_num [sheraliIntObj_apply], fun x ↦ ?_,
    fun hmin ↦ ?_, fun hlex ↦ absurd (hlex.isMinOn_primary (Set.mem_univ 0)) (by norm_num)⟩
  · fin_cases x <;>
      simp only [isMinOn_iff, Set.mem_univ, forall_const, sheraliIntObj_apply] <;> decide
  · have hle : (![0, 1] : Fin 2 → ℤ) 1 ≤ (![0, 1] : Fin 2 → ℤ) 0 := hmin (Set.mem_univ 0)
    norm_num at hle

end Witnesses

end PaperLib.Optimization.Multiobjective
