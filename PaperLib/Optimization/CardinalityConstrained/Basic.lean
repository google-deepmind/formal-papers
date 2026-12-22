module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Continuous Reformulations of Cardinality-Constrained Optimization

This module develops reusable infrastructure for continuous reformulations of
cardinality-constrained optimization problems
$\min \{f(x) : x \in \Omega,\ \|x\|_0 \le \alpha\}$ on `EuclideanSpace ℝ ι`
(Burdakov–Kanzow–Schwartz 2016; Krulikovski–Ribeiro–Sachine 2021), introducing the Hadamard
complementarity set, the continuous box-simplex relaxation, the mixed-integer binary formulation
(reusing `Optimization.IsBinaryVec` from `PaperLib.Optimization.IntegerProgramming.BlockFixing`),
their exact feasibility and global-optimality equivalences, and the Krulikovski–Ribeiro–Sachine
active-cardinality characterization of local minimizers.

## Main declarations

- `Optimization.hadamardProd`, `Optimization.hadamardZeroSet`,
  `Optimization.continuous_hadamardProd`, `Optimization.isClosed_hadamardZeroSet`,
  `Optimization.not_convex_hadamardZeroSet`, `Optimization.not_convex_hadamardZeroSet_fin2`:
  coordinatewise Hadamard product on `EuclideanSpace ℝ ι`, its closed nonconvex zero set
  `{(x, y) | x ∘ y = 0}`, and general and explicit `Fin 2` non-convexity witnesses.
- `Optimization.cardFeasibleSet`, `Optimization.isClosed_setOf_l0Norm_le`,
  `Optimization.isClosed_cardFeasibleSet`, `Optimization.isCompact_cardFeasibleSet`:
  cardinality-constrained feasible set $\{x \in \Omega : \|x\|_0 \le \alpha\}$ and its closedness
  and compactness properties.
- `Optimization.cardRelaxAuxSet`, `Optimization.cardRelaxBaseSet`,
  `Optimization.cardRelaxFeasibleSet`, `Optimization.cardBinaryFeasibleSet`,
  `Optimization.cardIndicatorAux`:
  auxiliary polyhedral set $\{y \in [0, 1]^\iota : \sum_i y_i \ge |\iota| - \alpha\}$, base
  product set, continuous relaxed feasible set, binary feasible set, canonical support-complement
  indicator vector, and their closedness, convexity, and compactness properties.
- `Optimization.l0Norm_le_of_mem_cardRelaxFeasibleSet`,
  `Optimization.mem_cardBinaryFeasibleSet_cardIndicatorAux`,
  `Optimization.mem_cardFeasibleSet_iff_exists_mem_cardRelaxFeasibleSet`,
  `Optimization.mem_cardFeasibleSet_iff_exists_mem_cardBinaryFeasibleSet`,
  `Optimization.isMinOn_cardRelaxFeasibleSet_iff`,
  `Optimization.isMinOn_cardFeasibleSet_iff_exists_isMinOn_cardRelaxFeasibleSet`:
  exact feasibility and global-minimizer equivalence between the cardinality-constrained problem,
  its binary reformulation, and its continuous relaxation.
- `Optimization.hadamardProd_eq_zero_iff_add_le_one_of_isBinaryVec`,
  `Optimization.inner_eq_zero_iff_hadamardProd_eq_zero`:
  linearized binary-MIP equivalence $x \circ y = 0 \iff x + y \le \mathbf{1}$ on $[0, 1]^\iota$
  and inner-product characterization $\langle x, y \rangle = 0 \iff x \circ y = 0$ on nonnegative
  vectors.
- `Optimization.eq_cardIndicatorAux_of_l0Norm_eq`,
  `Optimization.isLocalMinOn_cardFeasibleSet_of_isLocalMinOn_cardRelaxFeasibleSet`,
  `Optimization.exists_ne_isLocalMinOn_cardRelaxFeasibleSet_of_l0Norm_lt`,
  `Optimization.l0Norm_eq_iff_unique_isLocalMinOn_cardRelaxFeasibleSet`,
  `Optimization.cardRelaxFeasibleSet_localMin_active_iff`:
  Krulikovski–Ribeiro–Sachine active-cardinality local-minimizer theorem characterizing
  $\|x\|_0 = \alpha$ by uniqueness of the local-minimizer auxiliary partner $y$.
- `Optimization.exists_fin_two_active_cardRelax_witness`,
  `Optimization.exists_fin_three_inactive_binary_cardRelax_witness`,
  `Optimization.exists_fin_two_card_lt_alpha_sharpness_witness`:
  concrete `Fin 2` and `Fin 3` witnesses illustrating active uniqueness, inactive non-uniqueness
  with a binary partner, and sharpness of the hypothesis $\alpha \le |\iota|$.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Optimization

/-! ### 1. Hadamard product, binary predicate, and canonical indicator -/

section PointwiseOps

variable {ι : Type*}

/-- Coordinatewise Hadamard product $x \circ y$ on `EuclideanSpace ℝ ι`. -/
def hadamardProd (x y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ x i * y i

/-- Definitional equality for `Optimization.hadamardProd`. -/
lemma hadamardProd_def (x y : EuclideanSpace ℝ ι) :
    hadamardProd x y = WithLp.toLp 2 fun i ↦ x i * y i := rfl

@[simp, grind =]
lemma hadamardProd_apply (x y : EuclideanSpace ℝ ι) (i : ι) :
    hadamardProd x y i = x i * y i := rfl

/-- Commutativity of `Optimization.hadamardProd`. -/
theorem hadamardProd_comm (x y : EuclideanSpace ℝ ι) : hadamardProd x y = hadamardProd y x := by
  ext i; exact mul_comm (x i) (y i)

@[simp, grind =]
lemma hadamardProd_zero_left (y : EuclideanSpace ℝ ι) : hadamardProd 0 y = 0 := by
  ext i; simp [hadamardProd_apply]

@[simp, grind =]
lemma hadamardProd_zero_right (x : EuclideanSpace ℝ ι) : hadamardProd x 0 = 0 := by
  ext i; simp [hadamardProd_apply]

/-- Coordinatewise characterization of `hadamardProd x y = 0`. -/
theorem hadamardProd_eq_zero_iff (x y : EuclideanSpace ℝ ι) :
    hadamardProd x y = 0 ↔ ∀ i, x i * y i = 0 :=
  ⟨fun h i ↦ by simpa [hadamardProd_apply] using congrFun (congrArg WithLp.ofLp h) i,
    fun h ↦ by ext i; simpa [hadamardProd_apply] using h i⟩

/-- Canonical support-complement binary indicator vector `y` attached to `x`:
`y_i = 1` if `x_i = 0`, and `y_i = 0` otherwise. -/
noncomputable def cardIndicatorAux (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical
  exact WithLp.toLp 2 fun i ↦ if x i = 0 then (1 : ℝ) else 0

/-- Definitional equality for `Optimization.cardIndicatorAux`. -/
lemma cardIndicatorAux_def (x : EuclideanSpace ℝ ι) [DecidablePred (fun i : ι ↦ x i = 0)] :
    cardIndicatorAux x = WithLp.toLp 2 fun i ↦ if x i = 0 then (1 : ℝ) else 0 := by
  classical ext i; simp [cardIndicatorAux]

/-- Coordinate evaluation of `Optimization.cardIndicatorAux`. -/
lemma cardIndicatorAux_apply (x : EuclideanSpace ℝ ι) (i : ι) [Decidable (x i = 0)] :
    cardIndicatorAux x i = if x i = 0 then (1 : ℝ) else 0 := by
  classical simp [cardIndicatorAux]

/-- `Optimization.cardIndicatorAux x` is always a binary vector. -/
theorem isBinaryVec_cardIndicatorAux (x : EuclideanSpace ℝ ι) :
    IsBinaryVec (cardIndicatorAux x) := by
  classical
  rw [isBinaryVec_iff]
  intro i
  rw [cardIndicatorAux_apply]
  exact isBinary_ite (x i = 0)

/-- `x` and `cardIndicatorAux x` always satisfy the Hadamard complementarity condition. -/
@[simp, grind =]
theorem hadamardProd_cardIndicatorAux (x : EuclideanSpace ℝ ι) :
    hadamardProd x (cardIndicatorAux x) = 0 := by
  classical rw [hadamardProd_eq_zero_iff]; intro i; rw [cardIndicatorAux_apply]
  split_ifs with h <;> simp [h]

/-- Linearized binary-MIP equivalence on the unit hypercube: if $x \in [0, 1]^\iota$ and
$y \in \{0, 1\}^\iota$, then $x \circ y = 0$ if and only if $x_i + y_i \le 1$ for all $i$. -/
theorem hadamardProd_eq_zero_iff_add_le_one_of_isBinaryVec {x y : EuclideanSpace ℝ ι}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : IsBinaryVec y) :
    hadamardProd x y = 0 ↔ ∀ i, x i + y i ≤ 1 := by
  rw [hadamardProd_eq_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ <;> rcases (isBinary_iff (y i)).mp (hy i) with hy0 | hy1
  · linarith [(hx i).2]
  · have hxi : x i = 0 := by simpa [hy1] using h i
    linarith
  · simp [hy0]
  · simp [le_antisymm (by linarith [h i]) (hx i).1]

private lemma isOpen_setOf_forall_ne_zero (S : Finset ι) :
    IsOpen {z : EuclideanSpace ℝ ι | ∀ i ∈ S, z i ≠ 0} := by
  have heq : {z : EuclideanSpace ℝ ι | ∀ i ∈ S, z i ≠ 0} =
      ⋂ i ∈ (S : Set ι), {z : EuclideanSpace ℝ ι | z i ≠ 0} := by ext z; simp
  rw [heq]
  exact S.finite_toSet.isOpen_biInter fun i _ ↦
    isOpen_ne.preimage (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)

private lemma add_smul_single_ne [DecidableEq ι] (y : EuclideanSpace ℝ ι) (i₀ : ι) {t : ℝ}
    (ht : t ≠ 0) : y + t • EuclideanSpace.single i₀ (1 : ℝ) ≠ y := fun heq ↦ by
  have hcoord : (y + t • EuclideanSpace.single i₀ (1 : ℝ)) i₀ = y i₀ :=
    congrFun (congrArg WithLp.ofLp heq) i₀
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, mul_one] at hcoord
  exact ht (add_eq_left.mp hcoord)

private lemma hadamardProd_add_smul_single [DecidableEq ι] {x y : EuclideanSpace ℝ ι} {i₀ : ι}
    (hxy : hadamardProd x y = 0) (hxi₀ : x i₀ = 0) (t : ℝ) :
    hadamardProd x (y + t • EuclideanSpace.single i₀ (1 : ℝ)) = 0 := by
  have hhad := (hadamardProd_eq_zero_iff x y).mp hxy
  rw [hadamardProd_eq_zero_iff]
  intro i
  by_cases hi : i = i₀
  · subst hi; simp [hxi₀]
  · simp [hi, hhad i]

end PointwiseOps

section FinitePointwise

variable {ι : Type*} [Finite ι]

/-- Continuity of the uncurried Hadamard product `(x, y) ↦ hadamardProd x y`. -/
@[continuity, fun_prop]
theorem continuous_hadamardProd :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ hadamardProd p.1 p.2) := by
  have := Fintype.ofFinite ι
  rw [show (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ hadamardProd p.1 p.2) =
      fun p ↦ (WithLp.equiv 2 (ι → ℝ)).symm (fun i ↦ p.1 i * p.2 i) from rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  have h1 : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_fst
  have h2 : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_snd
  exact h1.mul h2

end FinitePointwise

/-- The Hadamard complementarity set `{(x, y) | hadamardProd x y = 0}` in the product space
`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
def hadamardZeroSet (ι : Type*) :
    Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  {p | hadamardProd p.1 p.2 = 0}

/-- Auxiliary polyhedral set
$\{y \in \mathbb{R}^\iota : |\iota| - \alpha \le \sum_i y_i,\ 0 \le y_i \le 1\ \forall i\}$
in the continuous relaxation of cardinality-constrained optimization. -/
def cardRelaxAuxSet (ι : Type*) [Fintype ι] (α : ℕ) : Set (EuclideanSpace ℝ ι) :=
  {y | (Fintype.card ι : ℝ) - α ≤ ∑ i, y i ∧ ∀ i, 0 ≤ y i ∧ y i ≤ 1}

section HadamardZeroAPI

variable {ι : Type*}

/-- Definitional equality for `Optimization.hadamardZeroSet`. -/
lemma hadamardZeroSet_def :
    hadamardZeroSet ι = {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | hadamardProd p.1 p.2 = 0} :=
  rfl

@[simp, grind =]
lemma mem_hadamardZeroSet_iff (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    p ∈ hadamardZeroSet ι ↔ hadamardProd p.1 p.2 = 0 := Iff.rfl

/-- `Optimization.hadamardZeroSet` is closed in `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
theorem isClosed_hadamardZeroSet [Finite ι] : IsClosed (hadamardZeroSet ι) :=
  isClosed_eq continuous_hadamardProd continuous_const

end HadamardZeroAPI

/-! ### 2. Cardinality-constrained and relaxed feasible sets -/

section CoreDefs

variable {ι : Type*} [Fintype ι]

/-- The cardinality-constrained feasible set $\{x \in \Omega : \|x\|_0 \le \alpha\}$. -/
def cardFeasibleSet (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) : Set (EuclideanSpace ℝ ι) :=
  {x ∈ Ω | EuclideanSpace.l0Norm x ≤ α}

/-- Definitional equality for `Optimization.cardFeasibleSet`. -/
lemma cardFeasibleSet_def (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) :
    cardFeasibleSet Ω α = {x ∈ Ω | EuclideanSpace.l0Norm x ≤ α} := rfl

@[simp, grind =]
lemma mem_cardFeasibleSet_iff (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) (x : EuclideanSpace ℝ ι) :
    x ∈ cardFeasibleSet Ω α ↔ x ∈ Ω ∧ EuclideanSpace.l0Norm x ≤ α := Iff.rfl

/-- `cardFeasibleSet Ω α` is a subset of `Ω`. -/
theorem cardFeasibleSet_subset (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) :
    cardFeasibleSet Ω α ⊆ Ω := fun _ hx ↦ hx.1

/-- `cardFeasibleSet Ω α` is monotone in the cardinality bound `α`. -/
theorem cardFeasibleSet_mono_right (Ω : Set (EuclideanSpace ℝ ι)) {α β : ℕ} (h : α ≤ β) :
    cardFeasibleSet Ω α ⊆ cardFeasibleSet Ω β :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans h⟩

/-- When `Fintype.card ι ≤ α`, the cardinality constraint is vacuous and
`cardFeasibleSet Ω α = Ω`. -/
theorem cardFeasibleSet_eq_self_of_card_le (Ω : Set (EuclideanSpace ℝ ι)) {α : ℕ}
    (h : Fintype.card ι ≤ α) : cardFeasibleSet Ω α = Ω := by
  ext x
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, (EuclideanSpace.l0Norm_le_card x).trans h⟩⟩

/-- Definitional equality for `Optimization.cardRelaxAuxSet`. -/
lemma cardRelaxAuxSet_def (α : ℕ) :
    cardRelaxAuxSet ι α =
      {y : EuclideanSpace ℝ ι | (Fintype.card ι : ℝ) - α ≤ ∑ i, y i ∧ ∀ i, 0 ≤ y i ∧ y i ≤ 1} :=
  rfl

@[simp, grind =]
lemma mem_cardRelaxAuxSet_iff (α : ℕ) (y : EuclideanSpace ℝ ι) :
    y ∈ cardRelaxAuxSet ι α ↔ (Fintype.card ι : ℝ) - α ≤ ∑ i, y i ∧ ∀ i, 0 ≤ y i ∧ y i ≤ 1 :=
  Iff.rfl

/-- Product base set `Ω ×ˢ cardRelaxAuxSet ι α` before imposing the Hadamard constraint. -/
def cardRelaxBaseSet (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) :
    Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  Ω ×ˢ cardRelaxAuxSet ι α

/-- Definitional equality for `Optimization.cardRelaxBaseSet`. -/
lemma cardRelaxBaseSet_def (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) :
    cardRelaxBaseSet Ω α = Ω ×ˢ cardRelaxAuxSet ι α := rfl

@[simp, grind =]
lemma mem_cardRelaxBaseSet_iff (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    p ∈ cardRelaxBaseSet Ω α ↔ p.1 ∈ Ω ∧ p.2 ∈ cardRelaxAuxSet ι α := Iff.rfl

/-- Feasible set of the continuous relaxation:
`{(x, y) ∈ Ω × cardRelaxAuxSet ι α | hadamardProd x y = 0}`. -/
def cardRelaxFeasibleSet (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) :
    Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  {p ∈ cardRelaxBaseSet Ω α | hadamardProd p.1 p.2 = 0}

/-- Definitional equality for `Optimization.cardRelaxFeasibleSet`. -/
lemma cardRelaxFeasibleSet_def (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) :
    cardRelaxFeasibleSet Ω α = {p ∈ cardRelaxBaseSet Ω α | hadamardProd p.1 p.2 = 0} := rfl

@[simp, grind =]
lemma mem_cardRelaxFeasibleSet_iff (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    p ∈ cardRelaxFeasibleSet Ω α ↔ p ∈ cardRelaxBaseSet Ω α ∧ hadamardProd p.1 p.2 = 0 := Iff.rfl

/-- `cardRelaxFeasibleSet Ω α` is contained in `cardRelaxBaseSet Ω α`. -/
theorem cardRelaxFeasibleSet_subset_base (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) :
    cardRelaxFeasibleSet Ω α ⊆ cardRelaxBaseSet Ω α := fun _ hp ↦ hp.1

/-- Feasible set of the mixed-integer binary reformulation: relaxed feasible pairs `(x, y)` with
`IsBinaryVec y`. -/
def cardBinaryFeasibleSet (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) :
    Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  {p ∈ cardRelaxFeasibleSet Ω α | IsBinaryVec p.2}

/-- Definitional equality for `Optimization.cardBinaryFeasibleSet`. -/
lemma cardBinaryFeasibleSet_def (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) :
    cardBinaryFeasibleSet Ω α = {p ∈ cardRelaxFeasibleSet Ω α | IsBinaryVec p.2} := rfl

@[simp, grind =]
lemma mem_cardBinaryFeasibleSet_iff (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    p ∈ cardBinaryFeasibleSet Ω α ↔ p ∈ cardRelaxFeasibleSet Ω α ∧ IsBinaryVec p.2 := Iff.rfl

private lemma card_filter_eq_zero_add_l0Norm (x : EuclideanSpace ℝ ι)
    [DecidablePred (fun i : ι ↦ x i = 0)] :
    (Finset.univ.filter fun i : ι ↦ x i = 0).card + EuclideanSpace.l0Norm x = Fintype.card ι := by
  classical
  rw [EuclideanSpace.l0Norm_def]
  have hdisj : Disjoint (Finset.univ.filter fun i : ι ↦ x i = 0)
      (Finset.univ.filter fun i : ι ↦ x i ≠ 0) :=
    Finset.disjoint_filter.mpr fun _ _ h0 hne ↦ hne h0
  have hunion : (Finset.univ.filter fun i : ι ↦ x i = 0) ∪
      (Finset.univ.filter fun i : ι ↦ x i ≠ 0) = Finset.univ := by
    ext i
    simp [em]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- Exact sum identity for `Optimization.cardIndicatorAux`:
$\sum_i (\mathrm{cardIndicatorAux}(x))_i = |\iota| - \|x\|_0$. -/
theorem sum_cardIndicatorAux (x : EuclideanSpace ℝ ι) :
    ∑ i, cardIndicatorAux x i = (Fintype.card ι : ℝ) - EuclideanSpace.l0Norm x := by
  classical
  have hsum :
      ∑ i : ι, cardIndicatorAux x i =
        ((Finset.univ.filter fun i : ι ↦ x i = 0).card : ℝ) := by
    simp [cardIndicatorAux_apply]
  have hpart_real :
      ((Finset.univ.filter fun i : ι ↦ x i = 0).card : ℝ) +
        (EuclideanSpace.l0Norm x : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast card_filter_eq_zero_add_l0Norm x
  linarith

/-! ### 3. Topological properties, convexity, and non-convexity of the Hadamard set -/

/-- Every sublevel set $\{x : \|x\|_0 \le \alpha\}$ is closed in `EuclideanSpace ℝ ι`, because
every nonzero coordinate remains nonzero on an open neighborhood. -/
theorem isClosed_setOf_l0Norm_le (α : ℕ) :
    IsClosed {x : EuclideanSpace ℝ ι | EuclideanSpace.l0Norm x ≤ α} := by
  classical
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  have hx_gt : α < EuclideanSpace.l0Norm x := by simpa using hx
  set S : Finset ι := Finset.univ.filter fun i : ι ↦ x i ≠ 0
  have hx_mem : x ∈ {z : EuclideanSpace ℝ ι | ∀ i ∈ S, z i ≠ 0} := fun i hi ↦
    (Finset.mem_filter.mp hi).2
  refine Filter.mem_of_superset ((isOpen_setOf_forall_ne_zero S).mem_nhds hx_mem) fun z hz ↦ ?_
  have hsub : S ⊆ Finset.univ.filter fun i : ι ↦ z i ≠ 0 := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz i hi⟩
  have hcard_le : EuclideanSpace.l0Norm x ≤ EuclideanSpace.l0Norm z := by
    rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]
    exact Finset.card_le_card hsub
  change ¬ EuclideanSpace.l0Norm z ≤ α
  omega

/-- If `Ω` is closed, then `cardFeasibleSet Ω α` is closed. -/
theorem isClosed_cardFeasibleSet {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsClosed Ω) (α : ℕ) :
    IsClosed (cardFeasibleSet Ω α) :=
  hΩ.inter (isClosed_setOf_l0Norm_le α)

/-- If `Ω` is compact, then `cardFeasibleSet Ω α` is compact. -/
theorem isCompact_cardFeasibleSet {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsCompact Ω) (α : ℕ) :
    IsCompact (cardFeasibleSet Ω α) :=
  hΩ.inter_right (isClosed_setOf_l0Norm_le α)

/-- `Optimization.cardRelaxAuxSet ι α` is closed. -/
theorem isClosed_cardRelaxAuxSet (α : ℕ) : IsClosed (cardRelaxAuxSet ι α) := by
  have hsum_cont : Continuous (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, y i) := by fun_prop
  have h1 : IsClosed {y : EuclideanSpace ℝ ι | (Fintype.card ι : ℝ) - α ≤ ∑ i, y i} :=
    isClosed_le continuous_const hsum_cont
  have h2 : IsClosed {y : EuclideanSpace ℝ ι | ∀ i, 0 ≤ y i ∧ y i ≤ 1} := by
    have heq : {y : EuclideanSpace ℝ ι | ∀ i, 0 ≤ y i ∧ y i ≤ 1} =
        ⋂ i : ι, {y : EuclideanSpace ℝ ι | 0 ≤ y i ∧ y i ≤ 1} := by ext y; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)).inter
        (isClosed_le (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i) continuous_const)
  exact h1.inter h2

/-- `Optimization.cardRelaxAuxSet ι α` is convex. -/
theorem convex_cardRelaxAuxSet (α : ℕ) : Convex ℝ (cardRelaxAuxSet ι α) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨?_, fun i ↦ ?_⟩
  · have hsum : ∑ i : ι, (a • y₁ + b • y₂) i = a * ∑ i, y₁ i + b * ∑ i, y₂ i := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    nlinarith [mul_le_mul_of_nonneg_left hy₁.1 ha, mul_le_mul_of_nonneg_left hy₂.1 hb]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hy₁.2 i).1, (hy₂.2 i).1], by nlinarith [(hy₁.2 i).2, (hy₂.2 i).2]⟩

/-- `Optimization.cardRelaxAuxSet ι α` is compact. -/
theorem isCompact_cardRelaxAuxSet (α : ℕ) : IsCompact (cardRelaxAuxSet ι α) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ ι)
    (Real.sqrt (Fintype.card ι))).of_isClosed_subset (isClosed_cardRelaxAuxSet α) fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, y i ^ 2 ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [(hy.2 i).1, (hy.2 i).2]
      _ = (Fintype.card ι : ℝ) := by simp
  nlinarith [norm_nonneg y, Real.sqrt_nonneg (Fintype.card ι)]

/-- If `Ω` is closed, then `cardRelaxBaseSet Ω α` is closed. -/
theorem isClosed_cardRelaxBaseSet {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsClosed Ω) (α : ℕ) :
    IsClosed (cardRelaxBaseSet Ω α) :=
  hΩ.prod (isClosed_cardRelaxAuxSet α)

/-- If `Ω` is convex, then `cardRelaxBaseSet Ω α` is convex. -/
theorem convex_cardRelaxBaseSet {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : Convex ℝ Ω) (α : ℕ) :
    Convex ℝ (cardRelaxBaseSet Ω α) :=
  hΩ.prod (convex_cardRelaxAuxSet α)

/-- If `Ω` is compact, then `cardRelaxBaseSet Ω α` is compact. -/
theorem isCompact_cardRelaxBaseSet {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsCompact Ω) (α : ℕ) :
    IsCompact (cardRelaxBaseSet Ω α) :=
  hΩ.prod (isCompact_cardRelaxAuxSet α)

/-- If `Ω` is closed, then `cardRelaxFeasibleSet Ω α` is closed. -/
theorem isClosed_cardRelaxFeasibleSet {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsClosed Ω) (α : ℕ) :
    IsClosed (cardRelaxFeasibleSet Ω α) :=
  (isClosed_cardRelaxBaseSet hΩ α).inter isClosed_hadamardZeroSet

/-- If `Ω` is compact, then `cardRelaxFeasibleSet Ω α` is compact. -/
theorem isCompact_cardRelaxFeasibleSet {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsCompact Ω) (α : ℕ) :
    IsCompact (cardRelaxFeasibleSet Ω α) :=
  (isCompact_cardRelaxBaseSet hΩ α).inter_right isClosed_hadamardZeroSet

/-- Whenever $|\iota| \ge 2$, the Hadamard zero set `{(x, y) | x ∘ y = 0}` is not convex. -/
theorem not_convex_hadamardZeroSet (hcard : 2 ≤ Fintype.card ι) :
    ¬ Convex ℝ (hadamardZeroSet ι) := by
  classical
  have h1 : 1 < Fintype.card ι := lt_of_lt_of_le (by norm_num) hcard
  obtain ⟨i₀, i₁, hne⟩ := Fintype.exists_pair_of_one_lt_card h1
  set p₁ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    (EuclideanSpace.single i₀ (1 : ℝ), EuclideanSpace.single i₁ (1 : ℝ))
  set p₂ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    (EuclideanSpace.single i₁ (1 : ℝ), EuclideanSpace.single i₀ (1 : ℝ))
  have hp₁ : p₁ ∈ hadamardZeroSet ι := by
    rw [mem_hadamardZeroSet_iff, hadamardProd_eq_zero_iff]
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [p₁, hne]
    · simp [p₁, PiLp.single_apply, hi]
  have hp₂ : p₂ ∈ hadamardZeroSet ι := by
    rw [mem_hadamardZeroSet_iff, hadamardProd_eq_zero_iff]
    intro i
    by_cases hi : i = i₁
    · subst hi; simp [p₂, hne.symm]
    · simp [p₂, PiLp.single_apply, hi]
  intro hconv
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [mem_hadamardZeroSet_iff, hadamardProd_eq_zero_iff] at hmid
  have hi₀ := hmid i₀
  simp [p₁, p₂, hne] at hi₀

/-- Explicit `Fin 2` non-convexity witness for `hadamardZeroSet (Fin 2)` using
`((1, 0), (0, 1))` and `((0, 1), (1, 0))` and their midpoint. -/
theorem not_convex_hadamardZeroSet_fin2 :
    ¬ Convex ℝ (hadamardZeroSet (Fin 2)) := by
  set p₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1])
  set p₂ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0])
  have hp₁ : p₁ ∈ hadamardZeroSet (Fin 2) :=
    (hadamardProd_eq_zero_iff _ _).mpr fun i ↦ by fin_cases i <;> simp [p₁]
  have hp₂ : p₂ ∈ hadamardZeroSet (Fin 2) :=
    (hadamardProd_eq_zero_iff _ _).mpr fun i ↦ by fin_cases i <;> simp [p₂]
  intro hconv
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h0 := ((hadamardProd_eq_zero_iff _ _).mp hmid) 0
  simp [p₁, p₂] at h0

/-! ### 4. Exact feasibility, global-optimality, and inner-product equivalences -/

/-- Any relaxed feasible pair `(x, y)` projects to a cardinality-feasible vector
`x ∈ cardFeasibleSet Ω α`. -/
theorem l0Norm_le_of_mem_cardRelaxFeasibleSet {Ω : Set (EuclideanSpace ℝ ι)} {α : ℕ}
    {x y : EuclideanSpace ℝ ι} (h : (x, y) ∈ cardRelaxFeasibleSet Ω α) :
    x ∈ cardFeasibleSet Ω α := by
  classical
  refine ⟨h.1.1, ?_⟩
  have hhad : ∀ i, x i * y i = 0 := (hadamardProd_eq_zero_iff x y).mp h.2
  have hy_le : ∀ i, y i ≤ cardIndicatorAux x i := by
    intro i
    rw [cardIndicatorAux_apply]
    split_ifs with hxi
    · exact (h.1.2.2 i).2
    · have hy0 : y i = 0 := (mul_eq_zero.mp (hhad i)).resolve_left hxi
      simp [hy0]
  have hsum_le : ∑ i, y i ≤ (Fintype.card ι : ℝ) - EuclideanSpace.l0Norm x := by
    rw [← sum_cardIndicatorAux x]
    exact Finset.sum_le_sum fun i _ ↦ hy_le i
  have hreal : (EuclideanSpace.l0Norm x : ℝ) ≤ (α : ℝ) := by
    linarith [h.1.2.1]
  exact_mod_cast hreal

/-- Every cardinality-feasible vector `x` lifts via `cardIndicatorAux x` into the binary feasible
set `cardBinaryFeasibleSet Ω α`. -/
theorem mem_cardBinaryFeasibleSet_cardIndicatorAux {Ω : Set (EuclideanSpace ℝ ι)} {α : ℕ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ cardFeasibleSet Ω α) :
    (x, cardIndicatorAux x) ∈ cardBinaryFeasibleSet Ω α := by
  classical
  refine ⟨⟨⟨hx.1, ?_, ?_⟩, hadamardProd_cardIndicatorAux x⟩, isBinaryVec_cardIndicatorAux x⟩
  · rw [sum_cardIndicatorAux x]
    have hreal : (EuclideanSpace.l0Norm x : ℝ) ≤ (α : ℝ) := by exact_mod_cast hx.2
    linarith
  · intro i
    rw [cardIndicatorAux_apply]
    split_ifs <;> norm_num

/-- Exact feasibility equivalence between the original cardinality-constrained problem and its
continuous relaxation. -/
theorem mem_cardFeasibleSet_iff_exists_mem_cardRelaxFeasibleSet
    (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) (x : EuclideanSpace ℝ ι) :
    x ∈ cardFeasibleSet Ω α ↔ ∃ y, (x, y) ∈ cardRelaxFeasibleSet Ω α :=
  ⟨fun hx ↦ ⟨cardIndicatorAux x, (mem_cardBinaryFeasibleSet_cardIndicatorAux hx).1⟩,
    fun ⟨_, hxy⟩ ↦ l0Norm_le_of_mem_cardRelaxFeasibleSet hxy⟩

/-- Exact feasibility equivalence between the original cardinality-constrained problem and its
binary mixed-integer reformulation. -/
theorem mem_cardFeasibleSet_iff_exists_mem_cardBinaryFeasibleSet
    (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) (x : EuclideanSpace ℝ ι) :
    x ∈ cardFeasibleSet Ω α ↔ ∃ y, (x, y) ∈ cardBinaryFeasibleSet Ω α :=
  ⟨fun hx ↦ ⟨cardIndicatorAux x, mem_cardBinaryFeasibleSet_cardIndicatorAux hx⟩,
    fun ⟨_, hxy⟩ ↦ l0Norm_le_of_mem_cardRelaxFeasibleSet hxy.1⟩

/-- Global minimality of a pair `(x, y)` in the continuous relaxation is equivalent to global
minimality of `x` in the original cardinality-constrained problem. -/
theorem isMinOn_cardRelaxFeasibleSet_iff (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ)
    (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    IsMinOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f p.1)
      (cardRelaxFeasibleSet Ω α) (x, y) ↔
      IsMinOn f (cardFeasibleSet Ω α) x :=
  ⟨fun hmin _ hz ↦ hmin (mem_cardBinaryFeasibleSet_cardIndicatorAux hz).1,
    fun hmin _ hp ↦ hmin (l0Norm_le_of_mem_cardRelaxFeasibleSet hp)⟩

/-- Complete global-optimality equivalence (including feasibility membership) between the original
cardinality-constrained problem and its continuous relaxation. -/
theorem isMinOn_cardFeasibleSet_iff_exists_isMinOn_cardRelaxFeasibleSet
    (Ω : Set (EuclideanSpace ℝ ι)) (α : ℕ) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    (x ∈ cardFeasibleSet Ω α ∧ IsMinOn f (cardFeasibleSet Ω α) x) ↔
      ∃ y, (x, y) ∈ cardRelaxFeasibleSet Ω α ∧
        IsMinOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f p.1)
          (cardRelaxFeasibleSet Ω α) (x, y) := by
  constructor
  · rintro ⟨hx, hmin⟩
    have hxy := (mem_cardBinaryFeasibleSet_cardIndicatorAux hx).1
    exact ⟨cardIndicatorAux x, hxy,
      (isMinOn_cardRelaxFeasibleSet_iff Ω α f x (cardIndicatorAux x)).mpr hmin⟩
  · rintro ⟨y, hxy, hmin⟩
    exact ⟨l0Norm_le_of_mem_cardRelaxFeasibleSet hxy,
      (isMinOn_cardRelaxFeasibleSet_iff Ω α f x y).mp hmin⟩

/-- Inner-product characterization of the Hadamard constraint on nonnegative vectors: if
$x_i \ge 0$ and $y_i \ge 0$ for all $i$, then $\langle x, y \rangle = 0$ if and only if
$x \circ y = 0$ (and $\langle x, y \rangle \ge 0$). -/
theorem inner_eq_zero_iff_hadamardProd_eq_zero {x y : EuclideanSpace ℝ ι}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (0 ≤ ⟪x, y⟫_ℝ) ∧ (⟪x, y⟫_ℝ = 0 ↔ hadamardProd x y = 0) := by
  have hinner : ⟪x, y⟫_ℝ = ∑ i : ι, x i * y i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ x i * y i :=
    fun i _ ↦ mul_nonneg (hx i) (hy i)
  refine ⟨hinner ▸ Finset.sum_nonneg hnonneg, ?_⟩
  rw [hinner, Finset.sum_eq_zero_iff_of_nonneg hnonneg, hadamardProd_eq_zero_iff]
  simp

/-! ### 5. Krulikovski–Ribeiro–Sachine active-cardinality local-minimizer theorem -/

/-- When the cardinality constraint is active ($\|x\|_0 = \alpha$), the auxiliary partner `y` of
any relaxed feasible pair `(x, y)` is uniquely forced to be `cardIndicatorAux x` (and is therefore
binary). -/
theorem eq_cardIndicatorAux_of_l0Norm_eq {Ω : Set (EuclideanSpace ℝ ι)} {α : ℕ}
    {x y : EuclideanSpace ℝ ι} (hmem : (x, y) ∈ cardRelaxFeasibleSet Ω α)
    (hcard : EuclideanSpace.l0Norm x = α) :
    y = cardIndicatorAux x := by
  classical
  have hhad : ∀ i, x i * y i = 0 := (hadamardProd_eq_zero_iff x y).mp hmem.2
  have hy_le : ∀ i, y i ≤ cardIndicatorAux x i := by
    intro i
    rw [cardIndicatorAux_apply]
    split_ifs with hxi
    · exact (hmem.1.2.2 i).2
    · have hy0 : y i = 0 := (mul_eq_zero.mp (hhad i)).resolve_left hxi
      simp [hy0]
  have hsum_eq : ∑ i, cardIndicatorAux x i = ∑ i, y i := by
    refine le_antisymm ?_ (Finset.sum_le_sum fun i _ ↦ hy_le i)
    rw [sum_cardIndicatorAux x, hcard]
    exact hmem.1.2.1
  have hdiff_zero : ∑ i : ι, (cardIndicatorAux x i - y i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hall : ∀ i ∈ (Finset.univ : Finset ι), cardIndicatorAux x i - y i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hy_le i)).mp hdiff_zero
  ext i
  linarith [hall i (Finset.mem_univ i)]

/-- When `(x, y)` is a local minimizer of the continuous relaxation and the cardinality constraint
is active ($\|x\|_0 = \alpha$), `x` is a local minimizer of the original cardinality-constrained
problem. -/
theorem isLocalMinOn_cardFeasibleSet_of_isLocalMinOn_cardRelaxFeasibleSet
    {Ω : Set (EuclideanSpace ℝ ι)} {α : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    {x y : EuclideanSpace ℝ ι} (hmem : (x, y) ∈ cardRelaxFeasibleSet Ω α)
    (hloc : IsLocalMinOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f p.1)
      (cardRelaxFeasibleSet Ω α) (x, y))
    (hcard : EuclideanSpace.l0Norm x = α) :
    IsLocalMinOn f (cardFeasibleSet Ω α) x := by
  classical
  have hy_eq : y = cardIndicatorAux x := eq_cardIndicatorAux_of_l0Norm_eq hmem hcard
  rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff] at hloc ⊢
  rw [mem_nhdsWithin] at hloc
  obtain ⟨U, hU_open, hxyU, hU_sub⟩ := hloc
  rw [isOpen_prod_iff] at hU_open
  obtain ⟨V, W, hV_open, hW_open, hxV, hyW, hVW⟩ := hU_open x y hxyU
  set S : Finset ι := Finset.univ.filter fun i : ι ↦ x i ≠ 0
  have hx_mem_S : x ∈ {z : EuclideanSpace ℝ ι | ∀ i ∈ S, z i ≠ 0} := fun i hi ↦
    (Finset.mem_filter.mp hi).2
  rw [mem_nhdsWithin]
  refine ⟨V ∩ {z : EuclideanSpace ℝ ι | ∀ i ∈ S, z i ≠ 0},
    hV_open.inter (isOpen_setOf_forall_ne_zero S), ⟨hxV, hx_mem_S⟩, fun z hz ↦ ?_⟩
  rcases hz with ⟨⟨hzV, hzS⟩, hz_feas⟩
  have hS_sub : S ⊆ Finset.univ.filter fun i : ι ↦ z i ≠ 0 := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzS i hi⟩
  have hS_card_ge : (Finset.univ.filter fun i : ι ↦ z i ≠ 0).card ≤ S.card := by
    have h1 : EuclideanSpace.l0Norm z ≤ EuclideanSpace.l0Norm x := hcard.symm ▸ hz_feas.2
    simpa [EuclideanSpace.l0Norm_def, S] using h1
  have hsupp_eq : (Finset.univ.filter fun i : ι ↦ z i ≠ 0) = S :=
    Finset.eq_of_subset_of_card_le hS_sub hS_card_ge |>.symm
  have hind_eq : cardIndicatorAux z = y := by
    rw [hy_eq]
    ext i
    rw [cardIndicatorAux_apply, cardIndicatorAux_apply]
    have hiff : z i ≠ 0 ↔ x i ≠ 0 := by
      have hmem_iff := Finset.ext_iff.mp hsupp_eq i
      simpa [S] using hmem_iff
    have hzero_iff : z i = 0 ↔ x i = 0 := not_iff_not.mp hiff
    by_cases hxi : x i = 0
    · simp [hxi, hzero_iff.mpr hxi]
    · simp [hxi, mt hzero_iff.mp hxi]
  have hzy_feas : (z, y) ∈ cardRelaxFeasibleSet Ω α := by
    rw [← hind_eq]
    exact (mem_cardBinaryFeasibleSet_cardIndicatorAux hz_feas).1
  have hzy_in : (z, y) ∈ U ∩ cardRelaxFeasibleSet Ω α :=
    ⟨hVW (Set.mk_mem_prod hzV hyW), hzy_feas⟩
  exact hU_sub hzy_in

private lemma single_perturb_mem_ball [DecidableEq ι] {y : EuclideanSpace ℝ ι} {i₀ : ι}
    {t ε : ℝ} (ht : |t| < ε) :
    y + t • EuclideanSpace.single i₀ (1 : ℝ) ∈ Metric.ball y ε := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : y + t • EuclideanSpace.single i₀ (1 : ℝ) - y =
      t • EuclideanSpace.single i₀ (1 : ℝ) := by simp
  rw [hsub, norm_smul, Real.norm_eq_abs]
  have hsingle_norm : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by simp
  rw [hsingle_norm, mul_one]
  exact ht

private lemma sum_add_smul_single [DecidableEq ι] (y : EuclideanSpace ℝ ι) (i₀ : ι) (t : ℝ) :
    ∑ i : ι, (y + t • EuclideanSpace.single i₀ (1 : ℝ)) i = (∑ i, y i) + t := by
  have hsingle : ∑ i : ι, (t • EuclideanSpace.single i₀ (1 : ℝ)) i = t := by
    rw [Fintype.sum_eq_single i₀]
    · simp
    · intro j hj; simp [hj]
  simp only [PiLp.add_apply, Finset.sum_add_distrib, hsingle]

/-- When $\alpha \le |\iota|$ and the cardinality constraint is strictly inactive
($\|x\|_0 < \alpha$), any local minimizer `(x, y)` of the continuous relaxation admits a distinct
auxiliary partner `y' ≠ y` such that `(x, y')` is also feasible and locally optimal. -/
theorem exists_ne_isLocalMinOn_cardRelaxFeasibleSet_of_l0Norm_lt
    {Ω : Set (EuclideanSpace ℝ ι)} {α : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    {x y : EuclideanSpace ℝ ι} (hα : α ≤ Fintype.card ι)
    (hmem : (x, y) ∈ cardRelaxFeasibleSet Ω α)
    (hloc : IsLocalMinOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f p.1)
      (cardRelaxFeasibleSet Ω α) (x, y))
    (hlt : EuclideanSpace.l0Norm x < α) :
    ∃ y' ≠ y, (x, y') ∈ cardRelaxFeasibleSet Ω α ∧
      IsLocalMinOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f p.1)
        (cardRelaxFeasibleSet Ω α) (x, y') := by
  classical
  rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff, mem_nhdsWithin] at hloc
  obtain ⟨U, hU_open, hxyU, hU_sub⟩ := hloc
  rw [isOpen_prod_iff] at hU_open
  obtain ⟨V, W, hV_open, hW_open, hxV, hyW, hVW⟩ := hU_open x y hxyU
  obtain ⟨ε, hε_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open y hyW
  have hloc_of_ball : ∀ y', (x, y') ∈ cardRelaxFeasibleSet Ω α →
      y' ∈ Metric.ball y ε →
      IsLocalMinOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f p.1)
        (cardRelaxFeasibleSet Ω α) (x, y') := by
    intro y' hy'_feas hy'_ball
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff, mem_nhdsWithin]
    refine ⟨V ×ˢ Metric.ball y ε, hV_open.prod Metric.isOpen_ball, ⟨hxV, hy'_ball⟩, ?_⟩
    intro p hp
    exact hU_sub ⟨hVW ⟨hp.1.1, hball_W hp.1.2⟩, hp.2⟩
  set Z : Finset ι := Finset.univ.filter fun i : ι ↦ x i = 0
  have hpart : Z.card + EuclideanSpace.l0Norm x = Fintype.card ι :=
    card_filter_eq_zero_add_l0Norm x
  have hZ_nonempty : Z.Nonempty := Finset.card_pos.mp (by omega)
  have hhad : ∀ i, x i * y i = 0 := (hadamardProd_eq_zero_iff x y).mp hmem.2
  by_cases hlt1 : ∃ i₀ ∈ Z, y i₀ < 1
  · obtain ⟨i₀, hi₀Z, hyi₀_lt⟩ := hlt1
    have hxi₀ : x i₀ = 0 := (Finset.mem_filter.mp hi₀Z).2
    set δ : ℝ := min (1 - y i₀) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    set y' : EuclideanSpace ℝ ι := y + δ • EuclideanSpace.single i₀ (1 : ℝ)
    have hy'_feas : (x, y') ∈ cardRelaxFeasibleSet Ω α := by
      refine ⟨⟨hmem.1.1, ?_, fun i ↦ ?_⟩, hadamardProd_add_smul_single hmem.2 hxi₀ δ⟩
      · rw [sum_add_smul_single]; linarith [hmem.1.2.1]
      · by_cases hi : i = i₀
        · subst hi; simp only [y', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_eq_same, mul_one]
          exact ⟨by linarith [(hmem.1.2.2 i).1], by linarith [min_le_left (1 - y i) (ε / 2)]⟩
        · simpa [y', hi] using hmem.1.2.2 i
    have hy'_ball : y' ∈ Metric.ball y ε := single_perturb_mem_ball
      (by rw [abs_of_pos hδ_pos]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
    exact ⟨y', add_smul_single_ne y i₀ hδ_pos.ne', hy'_feas, hloc_of_ball y' hy'_feas hy'_ball⟩
  · push Not at hlt1
    obtain ⟨i₀, hi₀Z⟩ := hZ_nonempty
    have hyi₀_eq : y i₀ = 1 := le_antisymm (hmem.1.2.2 i₀).2 (hlt1 i₀ hi₀Z)
    have hxi₀ : x i₀ = 0 := (Finset.mem_filter.mp hi₀Z).2
    have hsum_y : ∑ i : ι, y i = (Z.card : ℝ) := by
      have hsum_eq : ∑ i : ι, y i = ∑ i : ι, if i ∈ Z then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          split_ifs with hiZ
          · exact le_antisymm (hmem.1.2.2 i).2 (hlt1 i hiZ)
          · exact (mul_eq_zero.mp (hhad i)).resolve_left (by simpa [Z] using hiZ)
      rw [hsum_eq]; simp
    have hslack_pos : 0 < (Z.card : ℝ) - ((Fintype.card ι : ℝ) - α) := by
      have hcast : (Fintype.card ι : ℝ) < (Z.card : ℝ) + (α : ℝ) := by
        exact_mod_cast (by omega : Fintype.card ι < Z.card + α)
      linarith
    set δ : ℝ := min (min 1 ((Z.card : ℝ) - ((Fintype.card ι : ℝ) - α))) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min zero_lt_one hslack_pos) (by linarith)
    set y' : EuclideanSpace ℝ ι := y + (-δ) • EuclideanSpace.single i₀ (1 : ℝ)
    have hy'_feas : (x, y') ∈ cardRelaxFeasibleSet Ω α := by
      refine ⟨⟨hmem.1.1, ?_, fun i ↦ ?_⟩, hadamardProd_add_smul_single hmem.2 hxi₀ (-δ)⟩
      · rw [sum_add_smul_single, hsum_y]
        have hδ_le : δ ≤ (Z.card : ℝ) - ((Fintype.card ι : ℝ) - α) :=
          le_trans (min_le_left _ _) (min_le_right (1 : ℝ) _)
        linarith
      · by_cases hi : i = i₀
        · subst hi; simp only [y', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_eq_same, mul_one, hyi₀_eq]
          have hδ_le_one : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_left (1 : ℝ) _)
          exact ⟨by linarith, by linarith⟩
        · simpa [y', hi] using hmem.1.2.2 i
    have hy'_ball : y' ∈ Metric.ball y ε := single_perturb_mem_ball
      (by rw [abs_neg, abs_of_pos hδ_pos]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
    exact ⟨y', add_smul_single_ne y i₀ (neg_ne_zero.mpr hδ_pos.ne'), hy'_feas,
      hloc_of_ball y' hy'_feas hy'_ball⟩

/-- Krulikovski–Ribeiro–Sachine active-cardinality characterization: for $\alpha \le |\iota|$ and
a local minimizer `(x, y)` of the continuous relaxation, $\|x\|_0 = \alpha$ holds if and only if
`y` is the unique auxiliary vector for which `(x, y')` is a local minimizer of the continuous
relaxation. -/
theorem l0Norm_eq_iff_unique_isLocalMinOn_cardRelaxFeasibleSet
    {Ω : Set (EuclideanSpace ℝ ι)} {α : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    {x y : EuclideanSpace ℝ ι} (hα : α ≤ Fintype.card ι)
    (hmem : (x, y) ∈ cardRelaxFeasibleSet Ω α)
    (hloc : IsLocalMinOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f p.1)
      (cardRelaxFeasibleSet Ω α) (x, y)) :
    EuclideanSpace.l0Norm x = α ↔
      ∀ y', (x, y') ∈ cardRelaxFeasibleSet Ω α →
        IsLocalMinOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f p.1)
          (cardRelaxFeasibleSet Ω α) (x, y') → y' = y := by
  constructor
  · intro hcard y' hy'_mem _
    rw [eq_cardIndicatorAux_of_l0Norm_eq hy'_mem hcard,
      eq_cardIndicatorAux_of_l0Norm_eq hmem hcard]
  · intro huniq
    have hle : EuclideanSpace.l0Norm x ≤ α := (l0Norm_le_of_mem_cardRelaxFeasibleSet hmem).2
    by_contra hne
    have hlt : EuclideanSpace.l0Norm x < α := lt_of_le_of_ne hle hne
    obtain ⟨y', hy'_ne, hy'_mem, hy'_loc⟩ :=
      exists_ne_isLocalMinOn_cardRelaxFeasibleSet_of_l0Norm_lt hα hmem hloc hlt
    exact hy'_ne (huniq y' hy'_mem hy'_loc)

/-- Combined headline Krulikovski–Ribeiro–Sachine theorem: under $\alpha \le |\iota|$, if `(x, y)`
is a local minimizer of the continuous relaxation, then $\|x\|_0 = \alpha$ if and only if `y` is
the unique auxiliary partner yielding a local minimizer `(x, y')`; moreover, when
$\|x\|_0 = \alpha$, `y` is binary and `x` is a local minimizer of the original
cardinality-constrained problem. -/
theorem cardRelaxFeasibleSet_localMin_active_iff
    {Ω : Set (EuclideanSpace ℝ ι)} {α : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    {x y : EuclideanSpace ℝ ι} (hα : α ≤ Fintype.card ι)
    (hmem : (x, y) ∈ cardRelaxFeasibleSet Ω α)
    (hloc : IsLocalMinOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f p.1)
      (cardRelaxFeasibleSet Ω α) (x, y)) :
    (EuclideanSpace.l0Norm x = α ↔
      ∀ y', (x, y') ∈ cardRelaxFeasibleSet Ω α →
        IsLocalMinOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ f p.1)
          (cardRelaxFeasibleSet Ω α) (x, y') → y' = y) ∧
    (EuclideanSpace.l0Norm x = α →
      IsBinaryVec y ∧ IsLocalMinOn f (cardFeasibleSet Ω α) x) :=
  ⟨l0Norm_eq_iff_unique_isLocalMinOn_cardRelaxFeasibleSet hα hmem hloc, fun hcard ↦
    ⟨eq_cardIndicatorAux_of_l0Norm_eq hmem hcard ▸ isBinaryVec_cardIndicatorAux x,
      isLocalMinOn_cardFeasibleSet_of_isLocalMinOn_cardRelaxFeasibleSet hmem hloc hcard⟩⟩

end CoreDefs

/-! ### 6. Concrete witnesses and hypothesis sharpness -/

/-- Active-cardinality witness on `Fin 2` with `α = 1`, `Ω = Set.univ`, and quadratic objective
`f(x) = (x 0 - 1)^2 + x 1^2`: at `x = (1, 0)` and `y = (0, 1)`, one has `‖x‖₀ = 1`, `y` is binary
and unique among feasible local-minimizer partners, and `x` is a local minimizer of the original
cardinality-constrained problem. -/
theorem exists_fin_two_active_cardRelax_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 - 1) ^ 2 + (x 1) ^ 2
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    EuclideanSpace.l0Norm x = 1 ∧
      (x, y) ∈ cardRelaxFeasibleSet Ω 1 ∧
      IsBinaryVec y ∧
      IsLocalMinOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ f p.1)
        (cardRelaxFeasibleSet Ω 1) (x, y) ∧
      (∀ y', (x, y') ∈ cardRelaxFeasibleSet Ω 1 →
        IsLocalMinOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ f p.1)
          (cardRelaxFeasibleSet Ω 1) (x, y') → y' = y) ∧
      IsLocalMinOn f (cardFeasibleSet Ω 1) x := by
  intro Ω f x y
  have hcard : EuclideanSpace.l0Norm x = 1 := by
    classical
    rw [EuclideanSpace.l0Norm_def,
      show (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ 0) = {0} by ext i; fin_cases i <;> simp [x],
      Finset.card_singleton]
  have hmem : (x, y) ∈ cardRelaxFeasibleSet Ω 1 :=
    ⟨⟨trivial, by simp [y, Fin.sum_univ_two]; norm_num, fun i ↦ by fin_cases i <;> simp [y]⟩,
      (hadamardProd_eq_zero_iff x y).mpr fun i ↦ by fin_cases i <;> simp [x, y]⟩
  have hmin : IsMinOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ f p.1)
      (cardRelaxFeasibleSet Ω 1) (x, y) := fun p _ ↦ by
    change f x ≤ f p.1
    linarith [show f x = 0 by norm_num [f, x],
      show 0 ≤ f p.1 from add_nonneg (sq_nonneg _) (sq_nonneg _)]
  have hloc := hmin.isLocalMinOn
  have hmain := cardRelaxFeasibleSet_localMin_active_iff (by norm_num) hmem hloc
  exact ⟨hcard, hmem, (hmain.2 hcard).1, hloc, hmain.1.mp hcard, (hmain.2 hcard).2⟩

/-- Inactive-cardinality witness on `Fin 3` with `α = 2`: at `x = (1, 0, 0)` (so `‖x‖₀ = 1 < 2`)
and binary `y = (0, 1, 0)`, `(x, y)` is a binary local minimizer of the continuous relaxation, yet
`y` is NOT unique because `y' = (0, 1, 1)` is a distinct binary local-minimizer partner. -/
theorem exists_fin_three_inactive_binary_cardRelax_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (x 0 - 1) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let y' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
    EuclideanSpace.l0Norm x = 1 ∧
      EuclideanSpace.l0Norm x < 2 ∧
      y' ≠ y ∧
      (x, y) ∈ cardBinaryFeasibleSet Ω 2 ∧
      (x, y') ∈ cardBinaryFeasibleSet Ω 2 ∧
      IsLocalMinOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ f p.1)
        (cardRelaxFeasibleSet Ω 2) (x, y) ∧
      IsLocalMinOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ f p.1)
        (cardRelaxFeasibleSet Ω 2) (x, y') := by
  intro Ω f x y y'
  have hcard : EuclideanSpace.l0Norm x = 1 := by
    classical
    rw [EuclideanSpace.l0Norm_def,
      show (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ 0) = {0} by ext i; fin_cases i <;> simp [x],
      Finset.card_singleton]
  have hne : y' ≠ y := fun heq ↦ by
    have h2 := congrFun (congrArg WithLp.ofLp heq) 2; simp [y, y'] at h2
  have hmem_y : (x, y) ∈ cardBinaryFeasibleSet Ω 2 :=
    ⟨⟨⟨trivial, by simp [y, Fin.sum_univ_three]; norm_num, fun i ↦ by fin_cases i <;> simp [y]⟩,
      (hadamardProd_eq_zero_iff x y).mpr fun i ↦ by fin_cases i <;> simp [x, y]⟩,
      fun i ↦ by fin_cases i <;> simp [y]⟩
  have hmem_y' : (x, y') ∈ cardBinaryFeasibleSet Ω 2 :=
    ⟨⟨⟨trivial, by simp [y', Fin.sum_univ_three]; norm_num, fun i ↦ by fin_cases i <;> simp [y']⟩,
      (hadamardProd_eq_zero_iff x y').mpr fun i ↦ by fin_cases i <;> simp [x, y']⟩,
      fun i ↦ by fin_cases i <;> simp [y']⟩
  have hmin : ∀ w,
      IsMinOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ f p.1)
        (cardRelaxFeasibleSet Ω 2) (x, w) := fun _ p _ ↦ by
    change f x ≤ f p.1
    linarith [show f x = 0 by norm_num [f, x],
      show 0 ≤ f p.1 from add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)]
  exact ⟨hcard, by omega, hne, hmem_y, hmem_y', (hmin y).isLocalMinOn, (hmin y').isLocalMinOn⟩

/-- Sharpness counterexample showing that the hypothesis `α ≤ Fintype.card ι` in
`l0Norm_eq_iff_unique_isLocalMinOn_cardRelaxFeasibleSet` cannot be omitted: on `Fin 2` with
`α = 3 > 2`, the full-support point `x = (1, 1)` satisfies `‖x‖₀ = 2 ≠ 3`, yet `y = (0, 0)` is the
unique feasible auxiliary partner (and a local minimizer for the constant objective `0`). -/
theorem exists_fin_two_card_lt_alpha_sharpness_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let y : EuclideanSpace ℝ (Fin 2) := 0
    Fintype.card (Fin 2) < 3 ∧
      EuclideanSpace.l0Norm x = 2 ∧
      EuclideanSpace.l0Norm x ≠ 3 ∧
      (x, y) ∈ cardRelaxFeasibleSet Ω 3 ∧
      IsLocalMinOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ f p.1)
        (cardRelaxFeasibleSet Ω 3) (x, y) ∧
      (∀ y', (x, y') ∈ cardRelaxFeasibleSet Ω 3 → y' = y) := by
  intro Ω f x y
  have hcard : EuclideanSpace.l0Norm x = 2 := by
    classical
    rw [EuclideanSpace.l0Norm_def,
      show (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ 0) = Finset.univ by
        ext i; fin_cases i <;> simp [x],
      Finset.card_univ, Fintype.card_fin]
  have hmem : (x, y) ∈ cardRelaxFeasibleSet Ω 3 :=
    ⟨⟨trivial, by simp [y]; norm_num, fun _ ↦ by simp [y]⟩, by simp [y]⟩
  have hloc : IsLocalMinOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ f p.1)
      (cardRelaxFeasibleSet Ω 3) (x, y) :=
    (show IsMinOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ f p.1)
      (cardRelaxFeasibleSet Ω 3) (x, y) from fun _ _ ↦ le_rfl).isLocalMinOn
  have huniq : ∀ y', (x, y') ∈ cardRelaxFeasibleSet Ω 3 → y' = y := fun y' hy' ↦ by
    have hhad := (hadamardProd_eq_zero_iff x y').mp hy'.2
    ext i; fin_cases i <;> [simpa [x, y] using hhad 0; simpa [x, y] using hhad 1]
  exact ⟨by norm_num, hcard, by omega, hmem, hloc, huniq⟩

end Optimization
