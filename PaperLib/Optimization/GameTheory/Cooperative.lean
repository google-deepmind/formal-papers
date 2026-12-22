module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Transferable-Utility Cooperative Games and the Core

This module develops foundational theory for transferable-utility (TU) cooperative games over a
finite player set `ι`:

- **TU cooperative games and solution sets**: `CooperativeGame ι` (a characteristic function
  `val : Finset ι → ℝ` with `val ∅ = 0`), preimputation set (`preimputationSet`), imputation set
  (`imputationSet`), core (`core`), extreme points (`coreExtremePoints`), and core-centroid
  (`coreCentroid`).
- **Nonemptiness characterizations**: universal nonemptiness of `preimputationSet`
  (`preimputationSet_nonempty`), the individual-rationality characterization of `imputationSet`
  nonemptiness (`imputationSet_nonempty_iff`), balanced weight collections (`IsBalancedWeights`),
  balanced games (`IsBalanced`), and the Bondareva–Shapley theorem
  (`core_nonempty_iff_isBalanced`).
- **Polyhedral and extreme-point geometry**: compactness (`isCompact_core`), convex polyhedron
  representation (`isConvexPolyhedron_core`), compact polyhedron and polytope structure
  (`isCompactPolyhedron_core`, `isPolytope_core`), finiteness of extreme points
  (`finite_coreExtremePoints`), Minkowski–Carathéodory reconstruction
  (`convexHull_coreExtremePoints`), attainment of linear objectives at extreme points
  (`exists_extremePoint_isMaxOn_core`), and nonemptiness and openness of the strict normal cone
  at every extreme point (`isOpen_strictMaximizingDirections_core`,
  `nonempty_strictMaximizingDirections_core`).
- **Convex (supermodular) games**: unanimity games (`unanimityGame`), supermodularity
  (`IsConvexGame`), marginal contribution vectors (`marginalVector`), and Shapley's
  characterization of the core extreme points of convex games
  (`marginalVector_mem_core_of_isConvexGame`,
  `coreExtremePoints_eq_range_marginalVector_of_isConvexGame`).

## Main declarations

- `GameTheory.CooperativeGame`: transferable-utility cooperative game with `val ∅ = 0`.
- `GameTheory.CooperativeGame.preimputationSet`, `GameTheory.CooperativeGame.imputationSet`,
  `GameTheory.CooperativeGame.core`, `GameTheory.CooperativeGame.coreExtremePoints`,
  `GameTheory.CooperativeGame.coreCentroid`: core-related solution concepts.
- `GameTheory.IsBalancedWeights`, `GameTheory.CooperativeGame.IsBalanced`,
  `GameTheory.CooperativeGame.core_nonempty_iff_isBalanced`: Bondareva–Shapley theorem.
- `GameTheory.CooperativeGame.isCompact_core`,
  `GameTheory.CooperativeGame.isConvexPolyhedron_core`,
  `GameTheory.CooperativeGame.finite_coreExtremePoints`,
  `GameTheory.CooperativeGame.convexHull_coreExtremePoints`: polyhedral structure of the core.
- `GameTheory.CooperativeGame.exists_extremePoint_isMaxOn_core`,
  `GameTheory.CooperativeGame.isOpen_strictMaximizingDirections_core`,
  `GameTheory.CooperativeGame.nonempty_strictMaximizingDirections_core`: LP vertex attainment and
  strict normal cones of core vertices.
- `GameTheory.CooperativeGame.unanimityGame`, `GameTheory.CooperativeGame.IsConvexGame`,
  `GameTheory.CooperativeGame.marginalVector`,
  `GameTheory.CooperativeGame.coreExtremePoints_eq_range_marginalVector_of_isConvexGame`: convex
  cooperative games and Shapley's marginal-vector theorem.

## Source correspondence

- Gillies (1959), *Solutions to general non-zero-sum games*, Contributions to the Theory of Games
  IV, pp. 47–85; Bondareva (1963), *Some applications of linear programming methods to the theory
  of cooperative games*, Problemy Kibernetiki 10, 119–139; Shapley (1967), *On balanced sets and
  cores*, Naval Res. Logist. Quart. 14, 453–460; Shapley (1971), *Cores of convex games*, Internat.
  J. Game Theory 1, 11–26; Peleg and Sudhölter (2007), *Introduction to the Theory of Cooperative
  Games*, Springer.
-/

public section

open scoped BigOperators Matrix

namespace GameTheory

/-! ### Transferable-utility cooperative games -/

/-- A transferable-utility (TU) cooperative game on a player type `ι`, specified by a
characteristic function assigning a real worth to each finite coalition with `val ∅ = 0`. -/
@[ext]
structure CooperativeGame (ι : Type*) where
  /-- Characteristic function assigning worth to each finite coalition. -/
  val : Finset ι → ℝ
  /-- The empty coalition has worth zero. -/
  val_empty : val ∅ = 0

namespace CooperativeGame

section Basic

variable {ι : Type*}

/-- Coerce a cooperative game directly to its characteristic function `Finset ι → ℝ`. -/
instance instCoeFun : CoeFun (CooperativeGame ι) (fun _ ↦ Finset ι → ℝ) where
  coe v := v.val

@[simp]
lemma coe_mk (f : Finset ι → ℝ) (hf : f ∅ = 0) :
    ((⟨f, hf⟩ : CooperativeGame ι) : Finset ι → ℝ) = f := by rfl

@[simp]
lemma apply_empty (v : CooperativeGame ι) : v ∅ = 0 := v.val_empty

/-- The zero cooperative game assigning worth `0` to every coalition. -/
def zero : CooperativeGame ι where
  val := fun _ ↦ 0
  val_empty := rfl

instance instZero : Zero (CooperativeGame ι) := ⟨zero⟩

@[simp]
lemma zero_apply (S : Finset ι) : (0 : CooperativeGame ι) S = 0 := by rfl

/-- Pointwise addition of cooperative games on the same player set. -/
def add (v w : CooperativeGame ι) : CooperativeGame ι where
  val S := v S + w S
  val_empty := by simp

instance instAdd : Add (CooperativeGame ι) := ⟨add⟩

@[simp]
lemma add_apply (v w : CooperativeGame ι) (S : Finset ι) : (v + w) S = v S + w S := by rfl

/-- Pointwise real scalar multiplication of a cooperative game. -/
def smul (a : ℝ) (v : CooperativeGame ι) : CooperativeGame ι where
  val S := a * v S
  val_empty := by simp

instance instSMul : SMul ℝ (CooperativeGame ι) := ⟨smul⟩

@[simp]
lemma smul_apply (a : ℝ) (v : CooperativeGame ι) (S : Finset ι) : (a • v) S = a * v S := by rfl

/-- The unanimity game on a nonempty coalition `A`: `u_A(T) = 1` if `A ⊆ T`, and `0` otherwise. -/
noncomputable def unanimityGame (A : Finset ι) (hA : A.Nonempty) : CooperativeGame ι where
  val T := by classical exact if A ⊆ T then 1 else 0
  val_empty := by
    classical
    simp only [Finset.subset_empty, ite_eq_right_iff, one_ne_zero, imp_false]
    exact hA.ne_empty

lemma unanimityGame_def (A : Finset ι) (hA : A.Nonempty) (T : Finset ι) [Decidable (A ⊆ T)] :
    unanimityGame A hA T = if A ⊆ T then 1 else 0 := by
  classical
  dsimp only [unanimityGame, DFunLike.coe]
  by_cases h : A ⊆ T <;> simp [h]

@[simp]
lemma unanimityGame_of_subset {A T : Finset ι} (hA : A.Nonempty) (hAT : A ⊆ T) :
    unanimityGame A hA T = 1 := by
  classical
  rw [unanimityGame_def]
  simp [hAT]

@[simp]
lemma unanimityGame_of_not_subset {A T : Finset ι} (hA : A.Nonempty) (hAT : ¬ A ⊆ T) :
    unanimityGame A hA T = 0 := by
  classical
  rw [unanimityGame_def]
  simp [hAT]

end Basic

/-! ### Preimputations, imputations, and the core -/

section SolutionSets

variable {ι : Type*} [Fintype ι]

/-- The preimputation set `PI(N, v)` of efficient allocations `∑ i, x i = v(N)`. -/
def preimputationSet (v : CooperativeGame ι) : Set (ι → ℝ) :=
  {x | ∑ i : ι, x i = v Finset.univ}

lemma preimputationSet_def (v : CooperativeGame ι) :
    v.preimputationSet = {x | ∑ i : ι, x i = v Finset.univ} := by rfl

@[simp, grind =]
lemma mem_preimputationSet_iff {v : CooperativeGame ι} {x : ι → ℝ} :
    x ∈ v.preimputationSet ↔ ∑ i : ι, x i = v Finset.univ := by rfl

/-- The imputation set `I(N, v)` of efficient, individually rational allocations. -/
def imputationSet (v : CooperativeGame ι) : Set (ι → ℝ) :=
  {x | ∑ i : ι, x i = v Finset.univ ∧ ∀ i : ι, v {i} ≤ x i}

lemma imputationSet_def (v : CooperativeGame ι) :
    v.imputationSet = {x | ∑ i : ι, x i = v Finset.univ ∧ ∀ i : ι, v {i} ≤ x i} := by rfl

@[simp, grind =]
lemma mem_imputationSet_iff {v : CooperativeGame ι} {x : ι → ℝ} :
    x ∈ v.imputationSet ↔ ∑ i : ι, x i = v Finset.univ ∧ ∀ i : ι, v {i} ≤ x i := by rfl

/-- The core `C(N, v)` of efficient, coalitionally rational allocations. -/
def core (v : CooperativeGame ι) : Set (ι → ℝ) :=
  {x | ∑ i : ι, x i = v Finset.univ ∧ ∀ T : Finset ι, v T ≤ ∑ i ∈ T, x i}

lemma core_def (v : CooperativeGame ι) :
    v.core = {x | ∑ i : ι, x i = v Finset.univ ∧ ∀ T : Finset ι, v T ≤ ∑ i ∈ T, x i} := by rfl

@[simp, grind =]
lemma mem_core_iff {v : CooperativeGame ι} {x : ι → ℝ} :
    x ∈ v.core ↔ ∑ i : ι, x i = v Finset.univ ∧ ∀ T : Finset ι, v T ≤ ∑ i ∈ T, x i := by rfl

/-- Equivalent characterization of the core using only proper coalitions `T ⊂ N`. -/
theorem mem_core_iff_ssubset {v : CooperativeGame ι} {x : ι → ℝ} :
    x ∈ v.core ↔ ∑ i : ι, x i = v Finset.univ ∧ ∀ T : Finset ι, T ⊂ Finset.univ →
      v T ≤ ∑ i ∈ T, x i := by
  constructor
  · rintro ⟨heff, hcoal⟩
    exact ⟨heff, fun T _ ↦ hcoal T⟩
  · rintro ⟨heff, hcoal⟩
    refine ⟨heff, fun T ↦ ?_⟩
    by_cases hT : T = Finset.univ
    · rw [hT, heff]
    · exact hcoal T (Finset.ssubset_univ_iff.mpr hT)

/-- Every imputation is a preimputation. -/
theorem imputationSet_subset_preimputationSet (v : CooperativeGame ι) :
    v.imputationSet ⊆ v.preimputationSet :=
  fun _ hx ↦ hx.1

/-- Every core allocation is an imputation. -/
theorem core_subset_imputationSet (v : CooperativeGame ι) :
    v.core ⊆ v.imputationSet := by
  intro x hx
  refine ⟨hx.1, fun i ↦ ?_⟩
  simpa using hx.2 {i}

/-- Every core allocation is a preimputation. -/
theorem core_subset_preimputationSet (v : CooperativeGame ι) :
    v.core ⊆ v.preimputationSet :=
  (core_subset_imputationSet v).trans (imputationSet_subset_preimputationSet v)

/-- The preimputation set of any TU cooperative game is always nonempty. -/
theorem preimputationSet_nonempty (v : CooperativeGame ι) : v.preimputationSet.Nonempty := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    refine ⟨Pi.single i₀ (v Finset.univ), ?_⟩
    simp [mem_preimputationSet_iff]
  · refine ⟨0, ?_⟩
    have hEmpty : (Finset.univ : Finset ι) = ∅ := by
      ext i
      exact False.elim (hι ⟨i⟩)
    simp [mem_preimputationSet_iff, hEmpty]

/-- The imputation set is nonempty iff the sum of standalone worths does not exceed `v(N)`. -/
theorem imputationSet_nonempty_iff (v : CooperativeGame ι) :
    v.imputationSet.Nonempty ↔ ∑ i : ι, v {i} ≤ v Finset.univ := by
  classical
  constructor
  · rintro ⟨x, heff, hir⟩
    calc ∑ i : ι, v {i} ≤ ∑ i : ι, x i := Finset.sum_le_sum (fun i _ ↦ hir i)
      _ = v Finset.univ := heff
  · intro hle
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      let x : ι → ℝ := fun i ↦ v {i} + if i = i₀ then (v Finset.univ - ∑ j : ι, v {j}) else 0
      refine ⟨x, ?_, ?_⟩
      · simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      · intro i
        simp only [x]
        split_ifs <;> linarith
    · refine ⟨0, ?_, fun i ↦ False.elim (hι ⟨i⟩)⟩
      have hEmpty : (Finset.univ : Finset ι) = ∅ := by
        ext i
        exact False.elim (hι ⟨i⟩)
      simp [hEmpty]

end SolutionSets

/-! ### Balancedness and the Bondareva–Shapley theorem -/

end CooperativeGame

section BalancedWeights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonnegative coalition weight vector `w : Finset ι → ℝ` is balanced if for every player `i`,
the weights of coalitions containing `i` sum to `1`. -/
def IsBalancedWeights (w : Finset ι → ℝ) : Prop :=
  (∀ T : Finset ι, 0 ≤ w T) ∧ ∀ i : ι, ∑ T : Finset ι, (if i ∈ T then w T else 0) = 1

lemma isBalancedWeights_def (w : Finset ι → ℝ) :
    IsBalancedWeights w =
      ((∀ T : Finset ι, 0 ≤ w T) ∧ ∀ i : ι, ∑ T : Finset ι, (if i ∈ T then w T else 0) = 1) := by
  rfl

@[simp, grind =]
lemma isBalancedWeights_iff {w : Finset ι → ℝ} :
    IsBalancedWeights w ↔
      (∀ T : Finset ι, 0 ≤ w T) ∧ ∀ i : ι, ∑ T : Finset ι, (if i ∈ T then w T else 0) = 1 := by
  rfl

end BalancedWeights

namespace CooperativeGame

section BondarevaShapley

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A cooperative game is balanced if every balanced weight family satisfies
`∑ T, w T * v T ≤ v(N)`. -/
def IsBalanced (v : CooperativeGame ι) : Prop :=
  ∀ w : Finset ι → ℝ, IsBalancedWeights w → ∑ T : Finset ι, w T * v T ≤ v Finset.univ

lemma isBalanced_def (v : CooperativeGame ι) :
    v.IsBalanced =
      (∀ w : Finset ι → ℝ, IsBalancedWeights w → ∑ T : Finset ι, w T * v T ≤ v Finset.univ) := by
  rfl

@[simp, grind =]
lemma isBalanced_iff {v : CooperativeGame ι} :
    v.IsBalanced ↔
      ∀ w : Finset ι → ℝ, IsBalancedWeights w → ∑ T : Finset ι, w T * v T ≤ v Finset.univ := by
  rfl

/-- The Bondareva–Shapley theorem: a TU cooperative game has a nonempty core if and only if it is
balanced. -/
theorem core_nonempty_iff_isBalanced (v : CooperativeGame ι) :
    v.core.Nonempty ↔ v.IsBalanced := by
  constructor
  · rintro ⟨x, heff, hcoal⟩ w ⟨hw0, hw1⟩
    calc
      ∑ T : Finset ι, w T * v T
          ≤ ∑ T : Finset ι, w T * ∑ i ∈ T, x i :=
            Finset.sum_le_sum (fun T _ ↦ mul_le_mul_of_nonneg_left (hcoal T) (hw0 T))
      _ = ∑ T : Finset ι, ∑ i : ι, (if i ∈ T then w T else 0) * x i := by
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [Finset.mul_sum]
            have hite :
                ∑ i : ι, (if i ∈ T then w T else 0) * x i =
                  ∑ i : ι, if i ∈ T then w T * x i else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> ring
            rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i : ι, (∑ T : Finset ι, (if i ∈ T then w T else 0)) * x i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
      _ = ∑ i : ι, x i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hw1 i, one_mul]
      _ = v Finset.univ := heff
  · intro hbal
    let A : Matrix (Finset ι) ι ℝ := Matrix.of fun T i ↦ if i ∈ T then 1 else 0
    let b : Finset ι → ℝ := fun T ↦ v T - ∑ i ∈ T, v {i}
    let c : ι → ℝ := fun _ ↦ 1
    have hP : ∃ u : ι → ℝ, LinearProgramming.IsIneqPrimalFeasible A b u := by
      let M : ℝ := ∑ T : Finset ι, |b T|
      refine ⟨fun _ ↦ M, fun T ↦ ?_, fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)⟩
      have hAu : (A *ᵥ fun _ ↦ M) T = (T.card : ℝ) * M := by
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [hAu]
      by_cases hT : T = ∅
      · subst hT; simp [b]
      · have hpos : (1 : ℝ) ≤ (T.card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hT)
        have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
        have hbM : b T ≤ M :=
          (le_abs_self (b T)).trans
            (Finset.single_le_sum (f := fun S : Finset ι ↦ |b S|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ T))
        nlinarith
    have hD : ∃ y : Finset ι → ℝ, LinearProgramming.IsIneqDualFeasible A c y := by
      refine ⟨0, fun j ↦ ?_, fun _ ↦ le_refl 0⟩
      simp [c]
    obtain ⟨u, y, huOpt, hyOpt, hEq⟩ :=
      LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
    have huFeas := huOpt.isIneqPrimalFeasible
    have hyFeas := hyOpt.isIneqDualFeasible
    have hAty : ∀ i : ι, (Aᵀ *ᵥ y) i = ∑ T : Finset ι, if i ∈ T then y T else 0 := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply, ite_mul,
        one_mul, zero_mul]
    have hAu : ∀ T : Finset ι, (A *ᵥ u) T = ∑ i ∈ T, u i := by
      intro T
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_mem, Finset.univ_inter]
    let slack : ι → ℝ := fun i ↦ 1 - ∑ T : Finset ι, if i ∈ T then y T else 0
    have hslack : ∀ i : ι, 0 ≤ slack i := by
      intro i
      have hle := hyFeas.le i
      rw [hAty i] at hle
      simp only [c] at hle
      linarith [show slack i = 1 - ∑ T : Finset ι, if i ∈ T then y T else 0 from rfl]
    let w : Finset ι → ℝ := fun T ↦ y T + ∑ i : ι, if T = {i} then slack i else 0
    have hwBal : IsBalancedWeights w := by
      refine ⟨fun T ↦ add_nonneg (hyFeas.nonneg T) (Finset.sum_nonneg fun i _ ↦ ?_), fun i ↦ ?_⟩
      · split_ifs
        · exact hslack i
        · exact le_refl 0
      · have hsum1 :
            ∑ T : Finset ι, (if i ∈ T then w T else 0) =
              (∑ T : Finset ι, if i ∈ T then y T else 0) +
                ∑ T : Finset ι, if i ∈ T then (∑ j : ι, if T = {j} then slack j else 0) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          by_cases hi : i ∈ T <;> simp [hi, w]
        have hsum2 :
            (∑ T : Finset ι, if i ∈ T then (∑ j : ι, if T = {j} then slack j else 0) else 0) =
              slack i := by
          have hstep :
              (∑ T : Finset ι, if i ∈ T then (∑ j : ι, if T = {j} then slack j else 0) else 0) =
                ∑ j : ι, ∑ T : Finset ι, if T = {j} then (if i ∈ T then slack j else 0) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            by_cases hi : i ∈ T <;> simp [hi]
          rw [hstep]
          simp [Finset.mem_singleton]
        rw [hsum1, hsum2]
        simp only [slack]
        ring
    have hwVal : ∑ T : Finset ι, w T * v T = b ⬝ᵥ y + ∑ i : ι, v {i} := by
      have h1 :
          ∑ T : Finset ι, w T * v T =
            (∑ T : Finset ι, y T * v T) + ∑ i : ι, slack i * v {i} := by
        have hexp : ∀ T : Finset ι,
            w T * v T = y T * v T + ∑ i : ι, if T = {i} then slack i * v T else 0 := by
          intro T
          simp only [w, add_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        simp_rw [hexp, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      have h2 :
          b ⬝ᵥ y = (∑ T : Finset ι, y T * v T) -
            ∑ i : ι, (∑ T : Finset ι, if i ∈ T then y T else 0) * v {i} := by
        simp only [dotProduct, b, sub_mul, Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun T _ ↦ mul_comm _ _
        · calc
            ∑ T : Finset ι, (∑ i ∈ T, v {i}) * y T
                = ∑ T : Finset ι, ∑ i : ι, (if i ∈ T then y T else 0) * v {i} := by
                  refine Finset.sum_congr rfl fun T _ ↦ ?_
                  rw [Finset.sum_mul]
                  have hite :
                      ∑ i : ι, (if i ∈ T then y T else 0) * v {i} =
                        ∑ i : ι, if i ∈ T then v {i} * y T else 0 := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    split_ifs <;> ring
                  rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
            _ = ∑ i : ι, (∑ T : Finset ι, if i ∈ T then y T else 0) * v {i} := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
      rw [h1, h2]
      have h3 :
          ∑ i : ι, slack i * v {i} =
            (∑ i : ι, v {i}) - ∑ i : ι, (∑ T : Finset ι, if i ∈ T then y T else 0) * v {i} := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [slack]
        ring
      rw [h3]
      ring
    have hby_le : b ⬝ᵥ y ≤ v Finset.univ - ∑ i : ι, v {i} := by
      have hbv := hbal w hwBal
      linarith
    have hcu : c ⬝ᵥ u = ∑ i : ι, u i := by simp [dotProduct, c]
    let x : ι → ℝ := fun i ↦ u i + v {i}
    have hcoal : ∀ T : Finset ι, v T ≤ ∑ i ∈ T, x i := by
      intro T
      have hT := huFeas.le_mulVec T
      rw [hAu T] at hT
      simp only [b] at hT
      simp only [x, Finset.sum_add_distrib]
      linarith
    refine ⟨x, ?_, hcoal⟩
    have hge : v Finset.univ ≤ ∑ i : ι, x i := hcoal Finset.univ
    have hle : ∑ i : ι, x i ≤ v Finset.univ := by
      simp only [x, Finset.sum_add_distrib]
      linarith [hEq, hcu, hby_le]
    exact le_antisymm hle hge

end BondarevaShapley

/-! ### Polyhedral geometry and extreme points of the core -/

section CorePolytope

variable {ι : Type*} [Fintype ι]

/-- Every core allocation lies in the compact coordinate box
`∏ i, [v({i}), v(N) - v(N \ {i})]`. -/
theorem core_subset_pi_Icc [DecidableEq ι] (v : CooperativeGame ι) :
    v.core ⊆ Set.univ.pi fun i ↦
      Set.Icc (v {i}) (v Finset.univ - v (Finset.univ.erase i)) := by
  intro x hx i _
  refine ⟨?_, ?_⟩
  · simpa using hx.2 {i}
  · have herase : v (Finset.univ.erase i) ≤ ∑ j ∈ Finset.univ.erase i, x j :=
      hx.2 (Finset.univ.erase i)
    have hsplit : x i + ∑ j ∈ Finset.univ.erase i, x j = ∑ j : ι, x j :=
      Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    linarith [hx.1]

omit [Fintype ι] in
private lemma continuous_finset_sum_apply (T : Finset ι) (w : ι → ℝ) :
    Continuous (fun x : ι → ℝ ↦ ∑ i ∈ T, w i * x i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ι → ℝ ↦ (0 : ℝ))
  | @insert a s ha ih =>
    have h1 : Continuous (fun x : ι → ℝ ↦ w a * x a) := continuous_const.mul (continuous_apply a)
    exact (h1.add ih).congr fun x ↦ by
      change w a * x a + ∑ i ∈ s, w i * x i = ∑ i ∈ insert a s, w i * x i
      exact (Finset.sum_insert (f := fun i ↦ w i * x i) ha).symm

/-- The core of a TU cooperative game is closed. -/
theorem isClosed_core (v : CooperativeGame ι) : IsClosed v.core := by
  have heff : IsClosed {x : ι → ℝ | ∑ i : ι, x i = v Finset.univ} := by
    have hcont : Continuous (fun x : ι → ℝ ↦ ∑ i : ι, x i) := by
      simpa using continuous_finset_sum_apply (Finset.univ : Finset ι) (fun _ ↦ 1)
    exact isClosed_eq hcont continuous_const
  have hcoal : IsClosed (⋂ T : Finset ι, {x : ι → ℝ | v T ≤ ∑ i ∈ T, x i}) :=
    isClosed_iInter fun T ↦ by
      have hcont : Continuous (fun x : ι → ℝ ↦ ∑ i ∈ T, x i) := by
        simpa using continuous_finset_sum_apply T (fun _ ↦ 1)
      exact isClosed_le continuous_const hcont
  convert heff.inter hcoal using 1
  ext x
  simp [mem_core_iff]

/-- The core of a TU cooperative game is compact. -/
theorem isCompact_core (v : CooperativeGame ι) : IsCompact v.core := by
  classical
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_core v) (core_subset_pi_Icc v)

private noncomputable def coalitionAffineLe (T : Finset ι) (r : ℝ) : (ι → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := r - ∑ i ∈ T, x i
  linear :=
    { toFun := fun x ↦ -∑ i ∈ T, x i
      map_add' := fun x y ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun a x ↦ by simp [Finset.mul_sum] }
  map_vadd' := fun p w ↦ by simp [Finset.sum_add_distrib]; ring
  cont := by
    have hcont : Continuous (fun x : ι → ℝ ↦ ∑ i ∈ T, x i) := by
      simpa using continuous_finset_sum_apply T (fun _ ↦ 1)
    exact continuous_const.sub hcont

private noncomputable def grandAffineGe (r : ℝ) : (ι → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := (∑ i : ι, x i) - r
  linear :=
    { toFun := fun x ↦ ∑ i : ι, x i
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by simp [Finset.mul_sum] }
  map_vadd' := fun p w ↦ by simp [Finset.sum_add_distrib]; ring
  cont := by
    have hcont : Continuous (fun x : ι → ℝ ↦ ∑ i : ι, x i) := by
      simpa using continuous_finset_sum_apply (Finset.univ : Finset ι) (fun _ ↦ 1)
    exact hcont.sub continuous_const

/-- The core of a TU cooperative game is a convex polyhedron in `ℝ^ι`. -/
theorem isConvexPolyhedron_core (v : CooperativeGame ι) :
    TauCeti.IsConvexPolyhedron v.core := by
  let g : Option (Finset ι) → ((ι → ℝ) →ᴬ[ℝ] ℝ)
    | none => grandAffineGe (v Finset.univ)
    | some T => coalitionAffineLe T (v T)
  have hEq : v.core = {x : ι → ℝ | ∀ k : Option (Finset ι), g k x ≤ 0} := by
    ext x
    constructor
    · rintro ⟨heff, hcoal⟩ k
      cases k with
      | none =>
        change (∑ i : ι, x i) - v Finset.univ ≤ 0
        linarith
      | some T =>
        change v T - ∑ i ∈ T, x i ≤ 0
        linarith [hcoal T]
    · intro hk
      have hle : (∑ i : ι, x i) - v Finset.univ ≤ 0 := hk none
      have hcoal : ∀ T : Finset ι, v T ≤ ∑ i ∈ T, x i := fun T ↦ by
        have hT : v T - ∑ i ∈ T, x i ≤ 0 := hk (some T)
        linarith
      exact ⟨le_antisymm (by linarith) (hcoal Finset.univ), hcoal⟩
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The core of a TU cooperative game is convex. -/
theorem convex_core (v : CooperativeGame ι) : Convex ℝ v.core :=
  (isConvexPolyhedron_core v).convex

/-- When nonempty, the core is a compact convex polyhedron. -/
theorem isCompactPolyhedron_core (v : CooperativeGame ι) (hne : v.core.Nonempty) :
    Convex.IsCompactPolyhedron v.core :=
  ⟨hne, isCompact_core v, isConvexPolyhedron_core v⟩

/-- When nonempty, the core is a convex polytope. -/
theorem isPolytope_core (v : CooperativeGame ι) (hne : v.core.Nonempty) :
    Convex.IsPolytope v.core :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp (isCompactPolyhedron_core v hne)).2

/-- The set `E(N, v)` of extreme points of the core of a TU cooperative game. -/
def coreExtremePoints (v : CooperativeGame ι) : Set (ι → ℝ) :=
  v.core.extremePoints ℝ

lemma coreExtremePoints_def (v : CooperativeGame ι) :
    v.coreExtremePoints = v.core.extremePoints ℝ := by rfl

@[simp, grind =]
lemma mem_coreExtremePoints_iff {v : CooperativeGame ι} {x : ι → ℝ} :
    x ∈ v.coreExtremePoints ↔ x ∈ v.core.extremePoints ℝ := by rfl

/-- Every extreme point of the core lies in the core. -/
theorem coreExtremePoints_subset_core (v : CooperativeGame ι) :
    v.coreExtremePoints ⊆ v.core :=
  extremePoints_subset

/-- The extreme point set `E(N, v)` of any TU cooperative game is finite. -/
theorem finite_coreExtremePoints (v : CooperativeGame ι) : v.coreExtremePoints.Finite := by
  by_cases hne : v.core.Nonempty
  · exact (isPolytope_core v hne).extremePoints_finite
  · rw [coreExtremePoints_def, Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- The finite set of extreme points of the core. -/
noncomputable def coreExtremePointsFinset (v : CooperativeGame ι) : Finset (ι → ℝ) :=
  (finite_coreExtremePoints v).toFinset

@[simp]
lemma mem_coreExtremePointsFinset_iff {v : CooperativeGame ι} {x : ι → ℝ} :
    x ∈ v.coreExtremePointsFinset ↔ x ∈ v.coreExtremePoints :=
  Set.Finite.mem_toFinset _

@[simp]
lemma coe_coreExtremePointsFinset (v : CooperativeGame ι) :
    (v.coreExtremePointsFinset : Set (ι → ℝ)) = v.coreExtremePoints :=
  Set.Finite.coe_toFinset _

/-- Every TU cooperative game core equals the convex hull of its extreme points:
`C(N, v) = H(E(N, v))`. -/
theorem convexHull_coreExtremePoints (v : CooperativeGame ι) :
    convexHull ℝ v.coreExtremePoints = v.core := by
  by_cases hne : v.core.Nonempty
  · exact ((isPolytope_core v hne).convexHull_extremePoints).symm
  · rw [coreExtremePoints_def, Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- The extreme point set `E(N, v)` is nonempty if and only if the core `C(N, v)` is nonempty. -/
theorem coreExtremePoints_nonempty_iff (v : CooperativeGame ι) :
    v.coreExtremePoints.Nonempty ↔ v.core.Nonempty := by
  constructor
  · exact fun h ↦ h.mono (coreExtremePoints_subset_core v)
  · intro hne
    by_contra hE
    have hE' : v.coreExtremePoints = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
    have hC : v.core = ∅ := by
      rw [← convexHull_coreExtremePoints v, hE', convexHull_empty]
    exact hne.ne_empty hC

/-- The core-centroid `CC(N, v)`, defined as the arithmetic average of the extreme points of the
core (and `0` when the core is empty). -/
noncomputable def coreCentroid (v : CooperativeGame ι) : ι → ℝ :=
  ((v.coreExtremePointsFinset.card : ℝ)⁻¹) • ∑ p ∈ v.coreExtremePointsFinset, p

lemma coreCentroid_def (v : CooperativeGame ι) :
    v.coreCentroid =
      ((v.coreExtremePointsFinset.card : ℝ)⁻¹) • ∑ p ∈ v.coreExtremePointsFinset, p := by rfl

/-- When the core is nonempty, the core-centroid belongs to the core. -/
theorem coreCentroid_mem_core (v : CooperativeGame ι) (hne : v.core.Nonempty) :
    v.coreCentroid ∈ v.core := by
  have hEne : v.coreExtremePointsFinset.Nonempty := by
    rw [← Finset.coe_nonempty, coe_coreExtremePointsFinset]
    exact (coreExtremePoints_nonempty_iff v).mpr hne
  have hcard : (0 : ℝ) < (v.coreExtremePointsFinset.card : ℝ) := by
    exact_mod_cast hEne.card_pos
  rw [coreCentroid_def, Finset.smul_sum]
  refine (convex_core v).sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard.le) ?_
    (fun p hp ↦ coreExtremePoints_subset_core v (mem_coreExtremePointsFinset_iff.mp hp))
  simp [hcard.ne']

/-! ### Linear optimization over the core and strict normal cones -/

private lemma strongDual_eq_dotProduct (l : StrongDual ℝ (ι → ℝ)) :
    ∃ c : ι → ℝ, ∀ x : ι → ℝ, l x = c ⬝ᵥ x := by
  classical
  refine ⟨fun i ↦ l (Pi.single i 1), fun x ↦ ?_⟩
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Every linear objective over a nonempty cooperative game core attains its maximum at an
extreme point of the core. -/
theorem exists_extremePoint_isMaxOn_core (v : CooperativeGame ι) (hne : v.core.Nonempty)
    (c : ι → ℝ) :
    ∃ x ∈ v.coreExtremePoints, ∀ y ∈ v.core, c ⬝ᵥ y ≤ c ⬝ᵥ x := by
  have hEne : v.coreExtremePointsFinset.Nonempty := by
    rw [← Finset.coe_nonempty, coe_coreExtremePointsFinset]
    exact (coreExtremePoints_nonempty_iff v).mpr hne
  obtain ⟨x, hxE, hxMax⟩ := Finset.exists_max_image v.coreExtremePointsFinset (fun y ↦ c ⬝ᵥ y) hEne
  refine ⟨x, mem_coreExtremePointsFinset_iff.mp hxE, fun y hy ↦ ?_⟩
  rw [← convexHull_coreExtremePoints v, ← coe_coreExtremePointsFinset v,
    Finset.convexHull_eq] at hy
  obtain ⟨w, hw0, hw1, rfl⟩ := hy
  rw [Finset.centerMass_eq_of_sum_1 _ id hw1]
  simp only [id_eq]
  have hlin : c ⬝ᵥ (∑ p ∈ v.coreExtremePointsFinset, w p • p) =
      ∑ p ∈ v.coreExtremePointsFinset, w p * (c ⬝ᵥ p) := by
    rw [dotProduct]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlin]
  calc
    ∑ p ∈ v.coreExtremePointsFinset, w p * (c ⬝ᵥ p)
        ≤ ∑ p ∈ v.coreExtremePointsFinset, w p * (c ⬝ᵥ x) :=
          Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hxMax p hp) (hw0 p hp)
    _ = (∑ p ∈ v.coreExtremePointsFinset, w p) * (c ⬝ᵥ x) := by rw [← Finset.sum_mul]
    _ = c ⬝ᵥ x := by rw [hw1, one_mul]

/-- The set of direction vectors for which a given point `e` is the unique maximizer of `c ⬝ᵥ ·`
over the core `C(N, v)` is characterized by strict dominance over all other extreme points. -/
theorem strictMaximizingDirections_core_eq (v : CooperativeGame ι) {e : ι → ℝ}
    (he : e ∈ v.coreExtremePoints) :
    {c : ι → ℝ | ∀ y ∈ v.core, y ≠ e → c ⬝ᵥ y < c ⬝ᵥ e} =
      {c : ι → ℝ | ∀ e' ∈ v.coreExtremePoints, e' ≠ e → c ⬝ᵥ e' < c ⬝ᵥ e} := by
  ext c
  constructor
  · intro hc e' he' hne
    exact hc e' (coreExtremePoints_subset_core v he') hne
  · intro hc y hy hne
    rw [← convexHull_coreExtremePoints v, ← coe_coreExtremePointsFinset v,
      Finset.convexHull_eq] at hy
    obtain ⟨w, hw0, hw1, rfl⟩ := hy
    rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hne ⊢
    simp only [id_eq] at hne ⊢
    have hlin : c ⬝ᵥ (∑ p ∈ v.coreExtremePointsFinset, w p • p) =
        ∑ p ∈ v.coreExtremePointsFinset, w p * (c ⬝ᵥ p) := by
      rw [dotProduct]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin]
    have hne_exists : ∃ p ∈ v.coreExtremePointsFinset, p ≠ e ∧ 0 < w p := by
      by_contra hall
      push Not at hall
      have hzero : ∀ p ∈ v.coreExtremePointsFinset, p ≠ e → w p = 0 := fun p hp hpe ↦
        le_antisymm (hall p hp hpe) (hw0 p hp)
      have he_mem : e ∈ v.coreExtremePointsFinset := mem_coreExtremePointsFinset_iff.mpr he
      have hwe : w e = 1 := by
        rw [← hw1, Finset.sum_eq_single e]
        · intro p hp hpe; exact hzero p hp hpe
        · intro h; exact False.elim (h he_mem)
      have hye : (∑ p ∈ v.coreExtremePointsFinset, w p • p) = e := by
        rw [Finset.sum_eq_single e]
        · rw [hwe, one_smul]
        · intro p hp hpe; rw [hzero p hp hpe, zero_smul]
        · intro h; exact False.elim (h he_mem)
      exact hne hye
    obtain ⟨p₀, hp₀, hp₀ne, hwp₀⟩ := hne_exists
    calc
      ∑ p ∈ v.coreExtremePointsFinset, w p * (c ⬝ᵥ p)
          < ∑ p ∈ v.coreExtremePointsFinset, w p * (c ⬝ᵥ e) := by
            refine Finset.sum_lt_sum (fun p hp ↦ ?_) ⟨p₀, hp₀, ?_⟩
            · by_cases hpe : p = e
              · subst hpe; exact le_refl _
              · exact mul_le_mul_of_nonneg_left
                  (hc p (mem_coreExtremePointsFinset_iff.mp hp) hpe).le (hw0 p hp)
            · exact mul_lt_mul_of_pos_left
                (hc p₀ (mem_coreExtremePointsFinset_iff.mp hp₀) hp₀ne) hwp₀
      _ = (∑ p ∈ v.coreExtremePointsFinset, w p) * (c ⬝ᵥ e) := by rw [← Finset.sum_mul]
      _ = c ⬝ᵥ e := by rw [hw1, one_mul]

/-- For every extreme point `e ∈ E(N, v)`, the cone of directions strictly maximizing `c ⬝ᵥ ·` at
`e` over the core is open in `ℝ^ι`. -/
theorem isOpen_strictMaximizingDirections_core (v : CooperativeGame ι) {e : ι → ℝ}
    (he : e ∈ v.coreExtremePoints) :
    IsOpen {c : ι → ℝ | ∀ y ∈ v.core, y ≠ e → c ⬝ᵥ y < c ⬝ᵥ e} := by
  classical
  rw [strictMaximizingDirections_core_eq v he]
  have hEq :
      {c : ι → ℝ | ∀ e' ∈ v.coreExtremePoints, e' ≠ e → c ⬝ᵥ e' < c ⬝ᵥ e} =
        ⋂ e' ∈ v.coreExtremePointsFinset.filter (· ≠ e),
          {c : ι → ℝ | c ⬝ᵥ e' < c ⬝ᵥ e} := by
    ext c
    simp [mem_coreExtremePointsFinset_iff]
  rw [hEq]
  refine Set.Finite.isOpen_biInter (Finset.finite_toSet _) fun e' _ ↦ ?_
  have hcont : ∀ z : ι → ℝ, Continuous (fun c : ι → ℝ ↦ c ⬝ᵥ z) := fun z ↦ by
    have h := continuous_finset_sum_apply (Finset.univ : Finset ι) z
    exact h.congr fun c ↦ by simp [dotProduct, mul_comm]
  exact isOpen_lt (hcont e') (hcont e)

/-- For every extreme point `e ∈ E(N, v)`, there exists a direction `c ∈ ℝ^ι` strictly maximized
over `C(N, v)` uniquely at `e`. -/
theorem nonempty_strictMaximizingDirections_core (v : CooperativeGame ι) {e : ι → ℝ}
    (he : e ∈ v.coreExtremePoints) :
    {c : ι → ℝ | ∀ y ∈ v.core, y ≠ e → c ⬝ᵥ y < c ⬝ᵥ e}.Nonempty := by
  have heCore : e ∈ v.core := coreExtremePoints_subset_core v he
  have hP : Convex.IsPolytope v.core := isPolytope_core v ⟨e, heCore⟩
  have hFace : Convex.IsFace v.core {e} :=
    (hP.isFace_iff_isExtreme (convex_singleton e)).mpr (isExtreme_singleton.mpr he)
  obtain ⟨l, hl⟩ := hFace (Set.singleton_nonempty e)
  obtain ⟨c, hc⟩ := strongDual_eq_dotProduct l
  refine ⟨c, fun y hy hne ↦ ?_⟩
  have heMem : e ∈ {x ∈ v.core | ∀ z ∈ v.core, l z ≤ l x} := by
    rw [← hl]; exact Set.mem_singleton e
  have hle : l y ≤ l e := heMem.2 y hy
  have hne_l : l y ≠ l e := by
    intro heq
    have hyMem : y ∈ {x ∈ v.core | ∀ z ∈ v.core, l z ≤ l x} :=
      ⟨hy, fun z hz ↦ heq ▸ heMem.2 z hz⟩
    rw [← hl, Set.mem_singleton_iff] at hyMem
    exact hne hyMem
  rw [← hc y, ← hc e]
  exact lt_of_le_of_ne hle hne_l

end CorePolytope

/-! ### Convex (supermodular) cooperative games and Shapley's theorem -/

section ConvexGamesBasic

variable {ι : Type*} [DecidableEq ι]

/-- A cooperative game is convex (supermodular) if `v(S) + v(T) ≤ v(S ∪ T) + v(S ∩ T)` for all
coalitions `S, T`. -/
def IsConvexGame (v : CooperativeGame ι) : Prop :=
  ∀ S T : Finset ι, v S + v T ≤ v (S ∪ T) + v (S ∩ T)

lemma isConvexGame_def (v : CooperativeGame ι) :
    v.IsConvexGame = (∀ S T : Finset ι, v S + v T ≤ v (S ∪ T) + v (S ∩ T)) := by rfl

@[simp, grind =]
lemma isConvexGame_iff {v : CooperativeGame ι} :
    v.IsConvexGame ↔ ∀ S T : Finset ι, v S + v T ≤ v (S ∪ T) + v (S ∩ T) := by rfl

/-- Every unanimity game is convex (supermodular). -/
theorem isConvexGame_unanimityGame (A : Finset ι) (hA : A.Nonempty) :
    (unanimityGame A hA).IsConvexGame := by
  intro S T
  by_cases hS : A ⊆ S <;> by_cases hT : A ⊆ T
  · have hST : A ⊆ S ∩ T := Finset.subset_inter hS hT
    have hSuT : A ⊆ S ∪ T := hS.trans Finset.subset_union_left
    rw [unanimityGame_of_subset hA hS, unanimityGame_of_subset hA hT,
      unanimityGame_of_subset hA hSuT, unanimityGame_of_subset hA hST]
  · have hSuT : A ⊆ S ∪ T := hS.trans Finset.subset_union_left
    have hST : ¬ A ⊆ S ∩ T := fun h ↦ hT (h.trans Finset.inter_subset_right)
    rw [unanimityGame_of_subset hA hS, unanimityGame_of_not_subset hA hT,
      unanimityGame_of_subset hA hSuT, unanimityGame_of_not_subset hA hST]
  · have hSuT : A ⊆ S ∪ T := hT.trans Finset.subset_union_right
    have hST : ¬ A ⊆ S ∩ T := fun h ↦ hS (h.trans Finset.inter_subset_left)
    rw [unanimityGame_of_not_subset hA hS, unanimityGame_of_subset hA hT,
      unanimityGame_of_subset hA hSuT, unanimityGame_of_not_subset hA hST]
    linarith
  · have hST : ¬ A ⊆ S ∩ T := fun h ↦ hS (h.trans Finset.inter_subset_left)
    rw [unanimityGame_of_not_subset hA hS, unanimityGame_of_not_subset hA hT,
      unanimityGame_of_not_subset hA hST]
    by_cases hSuT : A ⊆ S ∪ T
    · rw [unanimityGame_of_subset hA hSuT]; norm_num
    · rw [unanimityGame_of_not_subset hA hSuT]

/-- The zero cooperative game is convex. -/
theorem isConvexGame_zero : (0 : CooperativeGame ι).IsConvexGame := by
  intro S T; simp

/-- The sum of two convex cooperative games is convex. -/
theorem IsConvexGame.add {v w : CooperativeGame ι} (hv : v.IsConvexGame) (hw : w.IsConvexGame) :
    (v + w).IsConvexGame := by
  intro S T
  simp only [add_apply]
  linarith [hv S T, hw S T]

/-- A nonnegative scalar multiple of a convex cooperative game is convex. -/
theorem IsConvexGame.smul {v : CooperativeGame ι} (hv : v.IsConvexGame) {a : ℝ} (ha : 0 ≤ a) :
    (a • v).IsConvexGame := by
  intro S T
  simp only [smul_apply]
  nlinarith [hv S T]

/-- Equivalent increasing-marginal-contribution characterization of convex cooperative games. -/
theorem isConvexGame_iff_marginal_mono {v : CooperativeGame ι} :
    v.IsConvexGame ↔
      ∀ (S T : Finset ι) (i : ι), S ⊆ T → i ∉ T →
        v (insert i S) - v S ≤ v (insert i T) - v T := by
  constructor
  · intro hv S T i hST hiT
    have hU : insert i S ∪ T = insert i T := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ((rfl | h) | h)
        · exact Or.inl rfl
        · exact Or.inr (hST h)
        · exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
    have hI : insert i S ∩ T = S := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h, hjT⟩
        · exact False.elim (hiT hjT)
        · exact h
      · exact fun hjS ↦ ⟨Or.inr hjS, hST hjS⟩
    have hsup := hv (insert i S) T
    rw [hU, hI] at hsup
    linarith
  · intro hmono S T
    suffices haux : ∀ D : Finset ι, Disjoint D T →
        v ((S ∩ T) ∪ D) + v T ≤ v (((S ∩ T) ∪ D) ∪ T) + v (S ∩ T) by
      have hdecomp : (S ∩ T) ∪ (S \ T) = S := by
        ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint (S \ T) T := Finset.sdiff_disjoint
      simpa [hdecomp] using haux (S \ T) hdisj
    intro D hD
    induction D using Finset.induction_on with
    | empty =>
      have hU : (S ∩ T) ∪ T = T := Finset.union_eq_right.mpr Finset.inter_subset_right
      simp only [Finset.union_empty, hU]
      linarith
    | @insert a D ha ih =>
      have haT : a ∉ T := (Finset.disjoint_left.mp hD) (Finset.mem_insert_self a D)
      have hD' : Disjoint D T := hD.mono_left (Finset.subset_insert a D)
      have hih := ih hD'
      have hLHS : (S ∩ T) ∪ insert a D = insert a ((S ∩ T) ∪ D) := Finset.union_insert _ _ _
      have hRHS : ((S ∩ T) ∪ insert a D) ∪ T = insert a (((S ∩ T) ∪ D) ∪ T) := by
        rw [hLHS, Finset.insert_union]
      have haNot : a ∉ ((S ∩ T) ∪ D) ∪ T := by
        simp only [Finset.mem_union, Finset.mem_inter, not_or, not_and]
        exact ⟨⟨fun _ ↦ haT, ha⟩, haT⟩
      have hm := hmono ((S ∩ T) ∪ D) (((S ∩ T) ∪ D) ∪ T) a Finset.subset_union_left haNot
      rw [hRHS, hLHS]
      linarith

end ConvexGamesBasic

section ConvexGamesCore

variable {ι : Type*} [Fintype ι]

/-- The marginal contribution vector `m^σ(v)` associated to an ordering `σ : ι ≃ Fin |ι|` of the
players. -/
noncomputable def marginalVector (v : CooperativeGame ι) (σ : ι ≃ Fin (Fintype.card ι)) : ι → ℝ :=
  fun i ↦
    v (Finset.univ.filter fun j ↦ σ j ≤ σ i) - v (Finset.univ.filter fun j ↦ σ j < σ i)

lemma marginalVector_def (v : CooperativeGame ι) (σ : ι ≃ Fin (Fintype.card ι)) :
    v.marginalVector σ = fun i ↦
      v (Finset.univ.filter fun j ↦ σ j ≤ σ i) - v (Finset.univ.filter fun j ↦ σ j < σ i) := by
  rfl

@[simp]
lemma marginalVector_apply (v : CooperativeGame ι) (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    v.marginalVector σ i =
      v (Finset.univ.filter fun j ↦ σ j ≤ σ i) - v (Finset.univ.filter fun j ↦ σ j < σ i) := by
  rfl

private lemma sum_marginalVector_prefix (v : CooperativeGame ι) (σ : ι ≃ Fin (Fintype.card ι))
    (k : ℕ) (hk : k ≤ Fintype.card ι) :
    ∑ i ∈ Finset.univ.filter (fun j : ι ↦ (σ j : ℕ) < k), v.marginalVector σ i =
      v (Finset.univ.filter fun j : ι ↦ (σ j : ℕ) < k) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < Fintype.card ι := Nat.lt_of_succ_le hk
    let i₀ : ι := σ.symm ⟨k, hk'⟩
    have hσi₀ : σ i₀ = ⟨k, hk'⟩ := σ.apply_symm_apply ⟨k, hk'⟩
    have hfilter_succ :
        Finset.univ.filter (fun j : ι ↦ (σ j : ℕ) < k + 1) =
          insert i₀ (Finset.univ.filter fun j : ι ↦ (σ j : ℕ) < k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Nat.lt_succ_iff]
      constructor
      · intro hj
        rcases eq_or_lt_of_le hj with h | h
        · left
          apply σ.injective
          rw [hσi₀]
          exact Fin.ext h
        · right; exact h
      · rintro (rfl | hj)
        · rw [hσi₀]
        · exact le_of_lt hj
    have hi₀_not : i₀ ∉ Finset.univ.filter (fun j : ι ↦ (σ j : ℕ) < k) := by
      simp [hσi₀]
    have hle_eq :
        Finset.univ.filter (fun j : ι ↦ σ j ≤ σ i₀) =
          Finset.univ.filter (fun j : ι ↦ (σ j : ℕ) < k + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσi₀, Nat.lt_succ_iff]
      rfl
    have hlt_eq :
        Finset.univ.filter (fun j : ι ↦ σ j < σ i₀) =
          Finset.univ.filter (fun j : ι ↦ (σ j : ℕ) < k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσi₀]
      rfl
    rw [hfilter_succ, Finset.sum_insert hi₀_not, ih (Nat.le_of_succ_le hk),
      marginalVector_apply, hle_eq, hlt_eq, hfilter_succ]
    ring

/-- Every marginal contribution vector is efficient (`∑ i, m^σ(v)_i = v(N)`). -/
theorem sum_marginalVector (v : CooperativeGame ι) (σ : ι ≃ Fin (Fintype.card ι)) :
    ∑ i : ι, v.marginalVector σ i = v Finset.univ := by
  have h := sum_marginalVector_prefix v σ (Fintype.card ι) (le_refl _)
  have huniv : Finset.univ.filter (fun j : ι ↦ (σ j : ℕ) < Fintype.card ι) = Finset.univ := by
    ext j; simp
  simpa [huniv] using h

/-- For a convex cooperative game, every marginal contribution vector belongs to the core. -/
theorem marginalVector_mem_core_of_isConvexGame [DecidableEq ι] {v : CooperativeGame ι}
    (hv : v.IsConvexGame) (σ : ι ≃ Fin (Fintype.card ι)) :
    v.marginalVector σ ∈ v.core := by
  refine ⟨sum_marginalVector v σ, fun T ↦ ?_⟩
  have hmono := isConvexGame_iff_marginal_mono.mp hv
  suffices h : ∀ k : ℕ, k ≤ Fintype.card ι →
      v (T.filter fun j ↦ (σ j : ℕ) < k) ≤
        ∑ i ∈ T.filter (fun j ↦ (σ j : ℕ) < k), v.marginalVector σ i by
    have hT : T.filter (fun j ↦ (σ j : ℕ) < Fintype.card ι) = T := by
      ext j; simp
    simpa [hT] using h (Fintype.card ι) (le_refl _)
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < Fintype.card ι := Nat.lt_of_succ_le hk
    let i₀ : ι := σ.symm ⟨k, hk'⟩
    have hσi₀ : σ i₀ = ⟨k, hk'⟩ := σ.apply_symm_apply ⟨k, hk'⟩
    by_cases hi₀T : i₀ ∈ T
    · have hfilter_succ :
          T.filter (fun j : ι ↦ (σ j : ℕ) < k + 1) =
            insert i₀ (T.filter fun j : ι ↦ (σ j : ℕ) < k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, Nat.lt_succ_iff]
        constructor
        · rintro ⟨hjT, hj⟩
          rcases eq_or_lt_of_le hj with h | h
          · left
            apply σ.injective
            rw [hσi₀]
            exact Fin.ext h
          · right; exact ⟨hjT, h⟩
        · rintro (rfl | ⟨hjT, hj⟩)
          · exact ⟨hi₀T, by rw [hσi₀]⟩
          · exact ⟨hjT, le_of_lt hj⟩
      have hi₀_not : i₀ ∉ T.filter (fun j : ι ↦ (σ j : ℕ) < k) := by
        simp [hσi₀]
      have hsub : T.filter (fun j : ι ↦ (σ j : ℕ) < k) ⊆
          Finset.univ.filter (fun j : ι ↦ σ j < σ i₀) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσi₀] at hj ⊢
        exact hj.2
      have hi₀_not_pre : i₀ ∉ Finset.univ.filter (fun j : ι ↦ σ j < σ i₀) := by simp
      have hinsert_pre :
          insert i₀ (Finset.univ.filter fun j : ι ↦ σ j < σ i₀) =
            Finset.univ.filter (fun j : ι ↦ σ j ≤ σ i₀) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | h)
          · exact le_refl _
          · exact le_of_lt h
        · intro h
          rcases eq_or_lt_of_le h with h' | h'
          · exact Or.inl (σ.injective h')
          · exact Or.inr h'
      have hstep := hmono _ _ i₀ hsub hi₀_not_pre
      rw [hinsert_pre] at hstep
      rw [hfilter_succ, Finset.sum_insert hi₀_not, marginalVector_apply]
      linarith [ih (Nat.le_of_succ_le hk)]
    · have hfilter_eq :
          T.filter (fun j : ι ↦ (σ j : ℕ) < k + 1) =
            T.filter (fun j : ι ↦ (σ j : ℕ) < k) := by
        ext j
        simp only [Finset.mem_filter, Nat.lt_succ_iff]
        constructor
        · rintro ⟨hjT, hj⟩
          refine ⟨hjT, lt_of_le_of_ne hj fun h ↦ hi₀T ?_⟩
          have hjeq : j = i₀ := by
            apply σ.injective
            rw [hσi₀]
            exact Fin.ext h
          exact hjeq ▸ hjT
        · rintro ⟨hjT, hj⟩
          exact ⟨hjT, le_of_lt hj⟩
      rw [hfilter_eq]
      exact ih (Nat.le_of_succ_le hk)

/-- Every convex cooperative game has a nonempty core. -/
theorem core_nonempty_of_isConvexGame [DecidableEq ι] {v : CooperativeGame ι}
    (hv : v.IsConvexGame) : v.core.Nonempty :=
  ⟨v.marginalVector (Fintype.equivFin ι),
    marginalVector_mem_core_of_isConvexGame hv (Fintype.equivFin ι)⟩

private lemma abel_sum_fin_succ : ∀ (n : ℕ) (a b : Fin (n + 1) → ℝ),
    ∑ i : Fin (n + 1), a i * b i =
      a (Fin.last n) * (∑ i : Fin (n + 1), b i) +
      ∑ m : Fin n,
        (a m.castSucc - a m.succ) * ∑ j : Fin (n + 1) with j ≤ m.castSucc, b j
  | 0, a, b => by simp
  | n + 1, a, b => by
    rw [Fin.sum_univ_castSucc,
      abel_sum_fin_succ n (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)]
    conv_rhs =>
      arg 1; arg 2; rw [Fin.sum_univ_castSucc]
    conv_rhs =>
      arg 2; rw [Fin.sum_univ_castSucc]
    have hprefix_eq : ∀ m : Fin n,
        (∑ j : Fin (n + 1) with j ≤ m.castSucc, b j.castSucc) =
          ∑ j : Fin (n + 2) with j ≤ m.castSucc.castSucc, b j := by
      intro m
      rw [Finset.sum_filter, Finset.sum_filter,
        Fin.sum_univ_castSucc (f := fun j : Fin (n + 2) ↦
          if j ≤ m.castSucc.castSucc then b j else 0)]
      have hlast : ¬ Fin.last (n + 1) ≤ m.castSucc.castSucc := by
        simp [Fin.le_def]
      simp only [hlast, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.le_def]
    have hlast_prefix :
        (∑ j : Fin (n + 2) with j ≤ (Fin.last n).castSucc, b j) =
          ∑ i : Fin (n + 1), b i.castSucc := by
      rw [Finset.sum_filter, Fin.sum_univ_castSucc (f := fun j : Fin (n + 2) ↦
        if j ≤ (Fin.last n).castSucc then b j else 0)]
      have hlast : ¬ Fin.last (n + 1) ≤ (Fin.last n).castSucc := by simp [Fin.le_def]
      simp only [hlast, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.castSucc ≤ (Fin.last n).castSucc :=
        Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)
      simp [hj]
    rw [hlast_prefix]
    have hsum_congr :
        (∑ m : Fin n, (a m.castSucc.castSucc - a m.succ.castSucc) *
            ∑ j : Fin (n + 1) with j ≤ m.castSucc, b j.castSucc) =
          ∑ m : Fin n, (a m.castSucc.castSucc - a m.castSucc.succ) *
            ∑ j : Fin (n + 2) with j ≤ m.castSucc.castSucc, b j := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hprefix_eq m, Fin.castSucc_succ]
    rw [hsum_congr, Fin.succ_last]
    ring

/-- Greedy upper bound along any ordering: if `σ` orders the players by nondecreasing objective
coefficients `c`, then `c ⬝ᵥ x ≤ c ⬝ᵥ m^σ(v)` for every `x ∈ C(N, v)`. -/
theorem dotProduct_le_marginalVector_of_monotone (v : CooperativeGame ι)
    (c : ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι))
    (hmono : Monotone (c ∘ σ.symm)) :
    ∀ x ∈ v.core, c ⬝ᵥ x ≤ c ⬝ᵥ v.marginalVector σ := by
  intro x hx
  cases hcard : Fintype.card ι with
  | zero =>
    have hEmpty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    simp [dotProduct]
  | succ n =>
    let τ : ι ≃ Fin (n + 1) := σ.trans (finCongr hcard)
    have hτ_symm : ∀ j : Fin (n + 1), τ.symm j = σ.symm (Fin.cast hcard.symm j) := fun j ↦ rfl
    have hmonoτ : Monotone (c ∘ τ.symm) := by
      intro a b hab
      have h1 : Fin.cast hcard.symm a ≤ Fin.cast hcard.symm b := hab
      simpa [Function.comp, hτ_symm] using hmono h1
    have hdot : ∀ y : ι → ℝ, c ⬝ᵥ y = ∑ j : Fin (n + 1), c (τ.symm j) * y (τ.symm j) := by
      intro y
      rw [dotProduct, ← Equiv.sum_comp τ.symm]
    have hsum_all : ∀ y : ι → ℝ, ∑ j : Fin (n + 1), y (τ.symm j) = ∑ i : ι, y i := fun y ↦
      Equiv.sum_comp τ.symm y
    have hsum_pref : ∀ (y : ι → ℝ) (m : Fin n),
        (∑ j : Fin (n + 1) with j ≤ m.castSucc, y (τ.symm j)) =
          ∑ i ∈ Finset.univ.filter (fun i : ι ↦ (σ i : ℕ) < m.val + 1), y i := by
      intro y m
      rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp τ.symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hval : (σ (τ.symm j) : ℕ) = (j : ℕ) := by
        rw [hτ_symm, σ.apply_symm_apply]; rfl
      simp [Fin.le_def, hval]
    rw [hdot x, hdot (v.marginalVector σ),
      abel_sum_fin_succ n (fun j ↦ c (τ.symm j)) (fun j ↦ x (τ.symm j)),
      abel_sum_fin_succ n (fun j ↦ c (τ.symm j)) (fun j ↦ v.marginalVector σ (τ.symm j))]
    simp only [hsum_all, hx.1, sum_marginalVector v σ]
    have hsum_le :
        (∑ m : Fin n, (c (τ.symm m.castSucc) - c (τ.symm m.succ)) *
          ∑ j : Fin (n + 1) with j ≤ m.castSucc, x (τ.symm j)) ≤
        ∑ m : Fin n, (c (τ.symm m.castSucc) - c (τ.symm m.succ)) *
          ∑ j : Fin (n + 1) with j ≤ m.castSucc, v.marginalVector σ (τ.symm j) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [hsum_pref x m, hsum_pref (v.marginalVector σ) m,
        sum_marginalVector_prefix v σ (m.val + 1) (by omega)]
      have hcoeff : c (τ.symm m.castSucc) - c (τ.symm m.succ) ≤ 0 := by
        have hm := hmonoτ (Fin.castSucc_le_succ m)
        dsimp [Function.comp] at hm
        linarith
      exact mul_le_mul_of_nonpos_left (hx.2 _) hcoeff
    linarith

/-- Shapley's theorem (1971): for a convex cooperative game, the extreme points of the core are
precisely the marginal contribution vectors `m^σ(v)`. -/
theorem coreExtremePoints_eq_range_marginalVector_of_isConvexGame [DecidableEq ι]
    {v : CooperativeGame ι} (hv : v.IsConvexGame) :
    v.coreExtremePoints = Set.range (v.marginalVector) := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := nonempty_strictMaximizingDirections_core v hx
    let e := Fintype.equivFin ι
    let π := Tuple.sort (c ∘ e.symm)
    let σ : ι ≃ Fin (Fintype.card ι) := e.trans π.symm
    have hmono : Monotone (c ∘ σ.symm) := by
      have hcomp : c ∘ σ.symm = (c ∘ e.symm) ∘ π := by
        ext a
        simp [σ, Function.comp]
      rw [hcomp]
      exact Tuple.monotone_sort (c ∘ e.symm)
    have hmax := dotProduct_le_marginalVector_of_monotone v c σ hmono x
      (coreExtremePoints_subset_core v hx)
    have hmem := marginalVector_mem_core_of_isConvexGame hv σ
    refine ⟨σ, ?_⟩
    by_contra hne
    exact not_lt_of_ge hmax (hc (v.marginalVector σ) hmem hne)
  · rintro ⟨σ, rfl⟩
    rw [mem_coreExtremePoints_iff, mem_extremePoints_iff_left]
    refine ⟨marginalVector_mem_core_of_isConvexGame hv σ, ?_⟩
    intro y hy z hz hmem
    have hprefix : ∀ k : ℕ, k ≤ Fintype.card ι →
        ∑ i ∈ Finset.univ.filter (fun j : ι ↦ (σ j : ℕ) < k), y i =
          v (Finset.univ.filter fun j : ι ↦ (σ j : ℕ) < k) := by
      intro k hk
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hmem
      set S := Finset.univ.filter fun j : ι ↦ (σ j : ℕ) < k
      have hsy : v S ≤ ∑ i ∈ S, y i := hy.2 S
      have hsz : v S ≤ ∑ i ∈ S, z i := hz.2 S
      have hsm : ∑ i ∈ S, v.marginalVector σ i = v S := sum_marginalVector_prefix v σ k hk
      have hsum_eq : a * (∑ i ∈ S, y i) + b * (∑ i ∈ S, z i) = v S := by
        rw [← hsm, ← hcomb]
        simp [Finset.mul_sum, Finset.sum_add_distrib]
      have hay : a * v S ≤ a * ∑ i ∈ S, y i := mul_le_mul_of_nonneg_left hsy ha.le
      have hbz : b * v S ≤ b * ∑ i ∈ S, z i := mul_le_mul_of_nonneg_left hsz hb.le
      have hav : a * v S + b * v S = v S := by rw [← add_mul, hab, one_mul]
      have heqy : a * ∑ i ∈ S, y i = a * v S := by linarith
      exact mul_left_cancel₀ ha.ne' heqy
    ext i
    have h1 := hprefix ((σ i : ℕ) + 1) (σ i).isLt
    have h0 := hprefix (σ i : ℕ) (Nat.le_of_lt (σ i).isLt)
    have hsplit :
        Finset.univ.filter (fun j : ι ↦ (σ j : ℕ) < (σ i : ℕ) + 1) =
          insert i (Finset.univ.filter fun j : ι ↦ (σ j : ℕ) < (σ i : ℕ)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Nat.lt_succ_iff]
      constructor
      · intro h
        rcases eq_or_lt_of_le h with h' | h'
        · exact Or.inl (σ.injective (Fin.ext h'))
        · exact Or.inr h'
      · rintro (rfl | h)
        · exact le_refl _
        · exact le_of_lt h
    have hi_not : i ∉ Finset.univ.filter (fun j : ι ↦ (σ j : ℕ) < (σ i : ℕ)) := by simp
    have hle_eq : Finset.univ.filter (fun j : ι ↦ σ j ≤ σ i) =
        Finset.univ.filter (fun j : ι ↦ (σ j : ℕ) < (σ i : ℕ) + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
      rfl
    have hlt_eq : Finset.univ.filter (fun j : ι ↦ σ j < σ i) =
        Finset.univ.filter (fun j : ι ↦ (σ j : ℕ) < (σ i : ℕ)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hsplit, Finset.sum_insert hi_not] at h1
    rw [marginalVector_apply, hle_eq, hlt_eq, hsplit]
    linarith

end ConvexGamesCore

/-! ### Canonical non-degenerate witnesses -/

section Witnesses

/-- The 3-player simple majority game (`v(T) = 1` iff `|T| ≥ 2`) has an empty core and is not
balanced. -/
theorem exists_unbalanced_three_player_game :
    ∃ v : CooperativeGame (Fin 3), v.core = ∅ ∧ ¬ v.IsBalanced := by
  let v : CooperativeGame (Fin 3) :=
    { val := fun T ↦ if 2 ≤ T.card then 1 else 0
      val_empty := by simp }
  have hEmpty : v.core = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h01 : (1 : ℝ) ≤ x 0 + x 1 := by
      have := hx.2 ({0, 1} : Finset (Fin 3))
      simpa [v] using this
    have h02 : (1 : ℝ) ≤ x 0 + x 2 := by
      have := hx.2 ({0, 2} : Finset (Fin 3))
      simpa [v] using this
    have h12 : (1 : ℝ) ≤ x 1 + x 2 := by
      have := hx.2 ({1, 2} : Finset (Fin 3))
      simpa [v] using this
    have heff : x 0 + x 1 + x 2 = 1 := by
      have := hx.1
      simpa [v, Fin.sum_univ_three] using this
    linarith
  refine ⟨v, hEmpty, fun hbal ↦ ?_⟩
  obtain ⟨x, hx⟩ := (core_nonempty_iff_isBalanced v).mpr hbal
  rw [hEmpty] at hx
  exact hx

/-- The 3-player unanimity game on `{0, 1, 2}` is convex and has a nonempty core. -/
theorem exists_convex_three_player_game_with_core :
    ∃ v : CooperativeGame (Fin 3), v.IsConvexGame ∧ v.core.Nonempty ∧ v.IsBalanced := by
  let v := unanimityGame (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
  have hconv : v.IsConvexGame := isConvexGame_unanimityGame _ _
  have hne : v.core.Nonempty := core_nonempty_of_isConvexGame hconv
  exact ⟨v, hconv, hne, (core_nonempty_iff_isBalanced v).mp hne⟩

end Witnesses

end CooperativeGame
end GameTheory

end
