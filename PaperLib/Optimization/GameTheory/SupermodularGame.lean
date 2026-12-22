module

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Supermodular Games, Increasing Differences, and Sublattices

This module develops order-theoretic and differential foundations for supermodular strategic-form
games over preordered and lattice-ordered strategy spaces:

- **Increasing differences**: `HasIncreasingDifferencesOn f S T` for $f : X \to Y \to \beta$ on
  $S \times T$, together with definitional and difference characterizations
  (`hasIncreasingDifferencesOn_def`, `hasIncreasingDifferencesOn_iff`,
  `hasIncreasingDifferencesOn_iff_sub`), algebraic closure properties
  (`HasIncreasingDifferencesOn.swap`, `HasIncreasingDifferencesOn.add`,
  `HasIncreasingDifferencesOn.smul_of_nonneg`, `HasIncreasingDifferencesOn.mono`), and first- and
  second-order calculus criteria on compact real boxes
  (`hasIncreasingDifferencesOn_Icc_of_monotoneOn_deriv`,
  `hasIncreasingDifferencesOn_Icc_of_deriv2_nonneg`).
- **Sublattices and supermodular functions**: `IsSublatticeOn` and `IsSupermodularOn` on
  lattice-ordered spaces, closedness of intervals (`isSublatticeOn_Icc`), algebraic closure rules,
  and automatic supermodularity on linear orders (`isSupermodularOn_of_linearOrder`).
- **Supermodular games and coordinate interpolation**: `IsSupermodularGameOn S u` requiring each
  strategy set $S_i$ to be a sublattice, each unilateral payoff $y \mapsto u_i(y, x_{-i})$ to be
  supermodular on $S_i$, and every distinct player pair $i \ne j$ to satisfy increasing differences
  on $S_i \times S_j$, together with the finite-player profile interpolation inequality
  (`IsSupermodularGameOn.increasingDifferences_profile`).
- **Coordination and anti-coordination witnesses**: a concrete two-player continuous coordination
  game on $[0, 1]^2$ (`bilinearCoordinationPayoff`,
  `isSupermodularGameOn_bilinearCoordinationPayoff`) contrasted with bilinear anti-coordination
  (`bilinearAntiCoordinationPayoff`, `exists_not_hasIncreasingDifferencesOn`,
  `not_isSupermodularGameOn_bilinearAntiCoordinationPayoff`).

## Main declarations

- `GameTheory.HasIncreasingDifferencesOn`, `GameTheory.hasIncreasingDifferencesOn_def`,
  `GameTheory.hasIncreasingDifferencesOn_iff`, `GameTheory.hasIncreasingDifferencesOn_iff_sub`,
  `GameTheory.HasIncreasingDifferencesOn.swap`, `GameTheory.HasIncreasingDifferencesOn.add`,
  `GameTheory.HasIncreasingDifferencesOn.smul_of_nonneg`,
  `GameTheory.hasIncreasingDifferencesOn_Icc_of_monotoneOn_deriv`,
  `GameTheory.hasIncreasingDifferencesOn_Icc_of_deriv2_nonneg`: increasing differences and smooth
  partial-derivative criteria.
- `GameTheory.IsSublatticeOn`, `GameTheory.isSublatticeOn_Icc`, `GameTheory.IsSupermodularOn`,
  `GameTheory.isSupermodularOn_of_linearOrder`: sublattices and supermodular functions.
- `GameTheory.IsSupermodularGameOn`, `GameTheory.isSupermodularGameOn_def`,
  `GameTheory.isSupermodularGameOn_iff`,
  `GameTheory.IsSupermodularGameOn.increasingDifferences_profile`: supermodular games and
  profile-level increasing differences.
- `GameTheory.bilinearCoordinationPayoff`,
  `GameTheory.isSupermodularGameOn_bilinearCoordinationPayoff`,
  `GameTheory.exists_not_hasIncreasingDifferencesOn`: two-player coordination and anti-coordination
  witnesses.

## References

* Zhongyu Wang, Tiejun Lv, Jie Zeng, Wei Ni, *Placement and Resource Allocation of
  Wireless-Powered Multiantenna UAV for Energy-Efficient Multiuser NOMA*, arXiv:2204.09350
  (2022) (source licensed under CC0 1.0).
-/

public section

namespace GameTheory

section IncreasingDifferences

variable {X Y β : Type*}

/-- A bivariate function $f : X \to Y \to \beta$ has *increasing differences* on $S \times T$ if
for all $x_1 \le x_2$ in $S$ and $y_1 \le y_2$ in $T$,
$f(x_2, y_1) + f(x_1, y_2) \le f(x_1, y_1) + f(x_2, y_2)$. -/
@[expose]
def HasIncreasingDifferencesOn [Preorder X] [Preorder Y] [Add β] [Preorder β]
    (f : X → Y → β) (S : Set X) (T : Set Y) : Prop :=
  ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≤ x₂ → ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≤ y₂ →
    f x₂ y₁ + f x₁ y₂ ≤ f x₁ y₁ + f x₂ y₂

/-- Definitional equality for `HasIncreasingDifferencesOn`. -/
theorem hasIncreasingDifferencesOn_def [Preorder X] [Preorder Y] [Add β] [Preorder β]
    (f : X → Y → β) (S : Set X) (T : Set Y) :
    HasIncreasingDifferencesOn f S T =
      (∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≤ x₂ → ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≤ y₂ →
        f x₂ y₁ + f x₁ y₂ ≤ f x₁ y₁ + f x₂ y₂) :=
  rfl

/-- Logical characterization of `HasIncreasingDifferencesOn` on $S \times T$. -/
@[grind =]
theorem hasIncreasingDifferencesOn_iff [Preorder X] [Preorder Y] [Add β] [Preorder β]
    {f : X → Y → β} {S : Set X} {T : Set Y} :
    HasIncreasingDifferencesOn f S T ↔
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≤ x₂ → ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≤ y₂ →
        f x₂ y₁ + f x₁ y₂ ≤ f x₁ y₁ + f x₂ y₂ :=
  Iff.rfl

/-- Difference characterization of `HasIncreasingDifferencesOn` in an ordered commutative group:
$f(x_1, y_2) - f(x_1, y_1) \le f(x_2, y_2) - f(x_2, y_1)$ for $x_1 \le x_2$ in $S$ and
$y_1 \le y_2$ in $T$. -/
theorem hasIncreasingDifferencesOn_iff_sub [Preorder X] [Preorder Y]
    [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]
    {f : X → Y → β} {S : Set X} {T : Set Y} :
    HasIncreasingDifferencesOn f S T ↔
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≤ x₂ → ∀ y₁ ∈ T, ∀ y₂ ∈ T, y₁ ≤ y₂ →
        f x₁ y₂ - f x₁ y₁ ≤ f x₂ y₂ - f x₂ y₁ := by
  simp only [hasIncreasingDifferencesOn_iff, sub_le_sub_iff, add_comm]

/-- Symmetry of increasing differences: if $f$ has increasing differences on $S \times T$, then
$(y, x) \mapsto f(x, y)$ has increasing differences on $T \times S$. -/
theorem HasIncreasingDifferencesOn.swap [Preorder X] [Preorder Y]
    [AddCommSemigroup β] [Preorder β] {f : X → Y → β} {S : Set X} {T : Set Y}
    (hf : HasIncreasingDifferencesOn f S T) :
    HasIncreasingDifferencesOn (fun y x ↦ f x y) T S := by
  intro y₁ hy₁ y₂ hy₂ hy x₁ hx₁ x₂ hx₂ hx
  dsimp only
  rw [add_comm (f x₁ y₂) (f x₂ y₁)]
  exact hf x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy

/-- Pointwise sum of two functions with increasing differences on $S \times T$ again has
increasing differences on $S \times T$. -/
theorem HasIncreasingDifferencesOn.add [Preorder X] [Preorder Y]
    [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {f g : X → Y → β} {S : Set X} {T : Set Y}
    (hf : HasIncreasingDifferencesOn f S T) (hg : HasIncreasingDifferencesOn g S T) :
    HasIncreasingDifferencesOn (fun x y ↦ f x y + g x y) S T := by
  intro x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy
  dsimp only
  rw [add_add_add_comm (f x₂ y₁) (g x₂ y₁), add_add_add_comm (f x₁ y₁) (g x₁ y₁)]
  exact add_le_add (hf x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy) (hg x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy)

/-- Nonnegative scalar multiplication preserves increasing differences on $S \times T$. -/
theorem HasIncreasingDifferencesOn.smul_of_nonneg [Preorder X] [Preorder Y]
    {R : Type*} [Zero R] [Preorder R] [AddCommMonoid β] [Preorder β]
    [DistribSMul R β] [PosSMulMono R β]
    {c : R} (hc : 0 ≤ c) {f : X → Y → β} {S : Set X} {T : Set Y}
    (hf : HasIncreasingDifferencesOn f S T) :
    HasIncreasingDifferencesOn (fun x y ↦ c • f x y) S T := by
  intro x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy
  dsimp only
  rw [← smul_add, ← smul_add]
  exact smul_le_smul_of_nonneg_left (hf x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy) hc

/-- Increasing differences is preserved under restriction to smaller subsets. -/
theorem HasIncreasingDifferencesOn.mono [Preorder X] [Preorder Y] [Add β] [Preorder β]
    {f : X → Y → β} {S S' : Set X} {T T' : Set Y}
    (hf : HasIncreasingDifferencesOn f S T) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    HasIncreasingDifferencesOn f S' T' :=
  fun _ hx₁ _ hx₂ hx _ hy₁ _ hy₂ hy ↦ hf _ (hS hx₁) _ (hS hx₂) hx _ (hT hy₁) _ (hT hy₂) hy

/-- First-order partial-derivative criterion for increasing differences on a real rectangle
$[a_1, b_1] \times [a_2, b_2]$: if $x \mapsto f(x, y)$ is continuous on $[a_1, b_1]$ for each
$y \in [a_2, b_2]$, differentiable at every $x \in \mathrm{interior}([a_1, b_1])$, and the partial
derivative $y \mapsto \frac{\partial f}{\partial x}(x, y)$ is monotone nondecreasing on
$[a_2, b_2]$ for each $x \in \mathrm{interior}([a_1, b_1])$, then $f$ has increasing differences on
$[a_1, b_1] \times [a_2, b_2]$. -/
theorem hasIncreasingDifferencesOn_Icc_of_monotoneOn_deriv
    {f : ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hcont : ∀ y ∈ Set.Icc a₂ b₂, ContinuousOn (fun x ↦ f x y) (Set.Icc a₁ b₁))
    (hdiff : ∀ x ∈ interior (Set.Icc a₁ b₁), ∀ y ∈ Set.Icc a₂ b₂,
      DifferentiableAt ℝ (fun t ↦ f t y) x)
    (hmono : ∀ x ∈ interior (Set.Icc a₁ b₁),
      MonotoneOn (fun y ↦ deriv (fun t ↦ f t y) x) (Set.Icc a₂ b₂)) :
    HasIncreasingDifferencesOn f (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
  intro x₁ hx₁ x₂ hx₂ hx y₁ hy₁ y₂ hy₂ hy
  have hg_mono : MonotoneOn (fun x ↦ f x y₂ - f x y₁) (Set.Icc a₁ b₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a₁ b₁)
      ((hcont y₂ hy₂).sub (hcont y₁ hy₁)) ?_ fun x hx_int ↦ ?_
    · exact fun x hx_int ↦
        ((hdiff x hx_int y₂ hy₂).sub (hdiff x hx_int y₁ hy₁)).differentiableWithinAt
    · change 0 ≤ deriv ((fun t ↦ f t y₂) - fun t ↦ f t y₁) x
      rw [deriv_sub (hdiff x hx_int y₂ hy₂) (hdiff x hx_int y₁ hy₁)]
      exact sub_nonneg.mpr (hmono x hx_int hy₁ hy₂ hy)
  have hdiff_le := hg_mono hx₁ hx₂ hx
  linarith

/-- Second-order mixed-partial criterion for increasing differences on a real rectangle
$[a_1, b_1] \times [a_2, b_2]$: if $f$ has continuous sections in $x$ on $[a_1, b_1]$, partial
derivative $\frac{\partial f}{\partial x}(x, \cdot)$ continuous on $[a_2, b_2]$, and nonnegative
mixed second partial derivative $\frac{\partial^2 f}{\partial y \partial x}(x, y) \ge 0$ on the
interior of $[a_1, b_1] \times [a_2, b_2]$, then $f$ has increasing differences on
$[a_1, b_1] \times [a_2, b_2]$. -/
theorem hasIncreasingDifferencesOn_Icc_of_deriv2_nonneg
    {f : ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hcont : ∀ y ∈ Set.Icc a₂ b₂, ContinuousOn (fun x ↦ f x y) (Set.Icc a₁ b₁))
    (hdiff₁ : ∀ x ∈ interior (Set.Icc a₁ b₁), ∀ y ∈ Set.Icc a₂ b₂,
      DifferentiableAt ℝ (fun t ↦ f t y) x)
    (hcont₁ : ∀ x ∈ interior (Set.Icc a₁ b₁),
      ContinuousOn (fun y ↦ deriv (fun t ↦ f t y) x) (Set.Icc a₂ b₂))
    (hdiff₂ : ∀ x ∈ interior (Set.Icc a₁ b₁), ∀ y ∈ interior (Set.Icc a₂ b₂),
      DifferentiableAt ℝ (fun s ↦ deriv (fun t ↦ f t s) x) y)
    (hnonneg : ∀ x ∈ interior (Set.Icc a₁ b₁), ∀ y ∈ interior (Set.Icc a₂ b₂),
      0 ≤ deriv (fun s ↦ deriv (fun t ↦ f t s) x) y) :
    HasIncreasingDifferencesOn f (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
  refine hasIncreasingDifferencesOn_Icc_of_monotoneOn_deriv hcont hdiff₁ fun x hx ↦ ?_
  exact monotoneOn_of_deriv_nonneg (convex_Icc a₂ b₂) (hcont₁ x hx)
    (fun y hy ↦ (hdiff₂ x hx y hy).differentiableWithinAt) (hnonneg x hx)

end IncreasingDifferences

section SublatticeAndSupermodularity

variable {X β : Type*}

/-- A subset $S \subseteq X$ of a lattice is a *sublattice* if it is closed under pairwise joins
$x \sqcup y$ and meets $x \sqcap y$. -/
@[expose]
def IsSublatticeOn [Lattice X] (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S ∧ x ⊓ y ∈ S

/-- Definitional equality for `IsSublatticeOn`. -/
theorem isSublatticeOn_def [Lattice X] (S : Set X) :
    IsSublatticeOn S = (∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S ∧ x ⊓ y ∈ S) :=
  rfl

/-- Logical characterization of `IsSublatticeOn`. -/
@[grind =]
theorem isSublatticeOn_iff [Lattice X] {S : Set X} :
    IsSublatticeOn S ↔ ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S ∧ x ⊓ y ∈ S :=
  Iff.rfl

/-- Sublattice closure under pairwise joins. -/
theorem IsSublatticeOn.sup_mem [Lattice X] {S : Set X} (hS : IsSublatticeOn S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S :=
  (hS x hx y hy).1

/-- Sublattice closure under pairwise meets. -/
theorem IsSublatticeOn.inf_mem [Lattice X] {S : Set X} (hS : IsSublatticeOn S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  (hS x hx y hy).2

/-- The full ambient lattice is a sublattice. -/
theorem isSublatticeOn_univ [Lattice X] : IsSublatticeOn (Set.univ : Set X) :=
  fun _ _ _ _ ↦ ⟨trivial, trivial⟩

/-- Every closed order interval $[a, b]$ in a lattice is a sublattice. -/
theorem isSublatticeOn_Icc [Lattice X] (a b : X) : IsSublatticeOn (Set.Icc a b) := by
  intro x hx y hy
  exact ⟨⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩, ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩⟩

/-- A function $f : X \to \beta$ on a lattice is *supermodular* on $S \subseteq X$ if
$f(x) + f(y) \le f(x \sqcup y) + f(x \sqcap y)$ for all $x, y \in S$. -/
@[expose]
def IsSupermodularOn [Lattice X] [Add β] [Preorder β] (f : X → β) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)

/-- Definitional equality for `IsSupermodularOn`. -/
theorem isSupermodularOn_def [Lattice X] [Add β] [Preorder β] (f : X → β) (S : Set X) :
    IsSupermodularOn f S = (∀ x ∈ S, ∀ y ∈ S, f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)) :=
  rfl

/-- Logical characterization of `IsSupermodularOn`. -/
@[grind =]
theorem isSupermodularOn_iff [Lattice X] [Add β] [Preorder β] {f : X → β} {S : Set X} :
    IsSupermodularOn f S ↔ ∀ x ∈ S, ∀ y ∈ S, f x + f y ≤ f (x ⊔ y) + f (x ⊓ y) :=
  Iff.rfl

/-- Pointwise sum of two supermodular functions on $S$ is supermodular on $S$. -/
theorem IsSupermodularOn.add [Lattice X]
    [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {f g : X → β} {S : Set X} (hf : IsSupermodularOn f S) (hg : IsSupermodularOn g S) :
    IsSupermodularOn (fun x ↦ f x + g x) S := by
  intro x hx y hy
  dsimp only
  rw [add_add_add_comm (f x) (g x), add_add_add_comm (f (x ⊔ y)) (g (x ⊔ y))]
  exact add_le_add (hf x hx y hy) (hg x hx y hy)

/-- Nonnegative scalar multiplication preserves supermodularity on $S$. -/
theorem IsSupermodularOn.smul_of_nonneg [Lattice X]
    {R : Type*} [Zero R] [Preorder R] [AddCommMonoid β] [Preorder β]
    [DistribSMul R β] [PosSMulMono R β]
    {c : R} (hc : 0 ≤ c) {f : X → β} {S : Set X} (hf : IsSupermodularOn f S) :
    IsSupermodularOn (fun x ↦ c • f x) S := by
  intro x hx y hy
  dsimp only
  rw [← smul_add, ← smul_add]
  exact smul_le_smul_of_nonneg_left (hf x hx y hy) hc

/-- Every function on a linear order is automatically supermodular on any subset $S$, since
$\{x \sqcup y, x \sqcap y\} = \{x, y\}$. -/
theorem isSupermodularOn_of_linearOrder [LinearOrder X] [AddCommMonoid β] [Preorder β]
    (f : X → β) (S : Set X) : IsSupermodularOn f S := by
  intro x _ y _
  rcases le_total x y with hxy | hyx
  · rw [sup_eq_right.mpr hxy, inf_eq_left.mpr hxy, add_comm (f y)]
  · rw [sup_eq_left.mpr hyx, inf_eq_right.mpr hyx]

end SublatticeAndSupermodularity

section SupermodularGames

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- A strategic-form game $(S, u)$ is a *supermodular game* on $S$ if each feasible strategy set
$S_i$ is a sublattice of $X_i$, each player's payoff is supermodular in her own strategy on $S_i$
for every feasible opponent profile $x \in \prod_k S_k$, and every pair of distinct players
$i \ne j$ exhibits increasing differences on $S_i \times S_j$. -/
@[expose]
def IsSupermodularGameOn [DecidableEq ι] [∀ i, Lattice (X i)] [Add β] [Preorder β]
    (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) : Prop :=
  (∀ i, IsSublatticeOn (S i)) ∧
    (∀ i, ∀ x ∈ Set.pi Set.univ S, IsSupermodularOn (fun y ↦ u i (Function.update x i y)) (S i)) ∧
    (∀ i j, i ≠ j → ∀ x ∈ Set.pi Set.univ S,
      HasIncreasingDifferencesOn
        (fun yᵢ yⱼ ↦ u i (Function.update (Function.update x j yⱼ) i yᵢ)) (S i) (S j))

/-- Definitional equality for `IsSupermodularGameOn`. -/
theorem isSupermodularGameOn_def [DecidableEq ι] [∀ i, Lattice (X i)] [Add β] [Preorder β]
    (S : ∀ i, Set (X i)) (u : ι → (∀ j, X j) → β) :
    IsSupermodularGameOn S u =
      ((∀ i, IsSublatticeOn (S i)) ∧
        (∀ i, ∀ x ∈ Set.pi Set.univ S,
          IsSupermodularOn (fun y ↦ u i (Function.update x i y)) (S i)) ∧
        (∀ i j, i ≠ j → ∀ x ∈ Set.pi Set.univ S,
          HasIncreasingDifferencesOn
            (fun yᵢ yⱼ ↦ u i (Function.update (Function.update x j yⱼ) i yᵢ)) (S i) (S j))) :=
  rfl

/-- Logical characterization of `IsSupermodularGameOn`. -/
@[grind =]
theorem isSupermodularGameOn_iff [DecidableEq ι] [∀ i, Lattice (X i)] [Add β] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β} :
    IsSupermodularGameOn S u ↔
      (∀ i, IsSublatticeOn (S i)) ∧
        (∀ i, ∀ x ∈ Set.pi Set.univ S,
          IsSupermodularOn (fun y ↦ u i (Function.update x i y)) (S i)) ∧
        (∀ i j, i ≠ j → ∀ x ∈ Set.pi Set.univ S,
          HasIncreasingDifferencesOn
            (fun yᵢ yⱼ ↦ u i (Function.update (Function.update x j yⱼ) i yᵢ)) (S i) (S j)) :=
  Iff.rfl

/-- Each player's feasible strategy set $S_i$ in a supermodular game is a sublattice. -/
theorem IsSupermodularGameOn.sublattice [DecidableEq ι] [∀ i, Lattice (X i)] [Add β] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) (i : ι) : IsSublatticeOn (S i) :=
  hgame.1 i

/-- Each player's unilateral payoff section on $S_i$ in a supermodular game is supermodular. -/
theorem IsSupermodularGameOn.supermodular [DecidableEq ι] [∀ i, Lattice (X i)] [Add β] [Preorder β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) {i : ι} {x : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S) :
    IsSupermodularOn (fun y ↦ u i (Function.update x i y)) (S i) :=
  hgame.2.1 i x hx

/-- Distinct players $i \ne j$ in a supermodular game have increasing differences on
$S_i \times S_j$. -/
theorem IsSupermodularGameOn.increasingDifferences [DecidableEq ι] [∀ i, Lattice (X i)]
    [Add β] [Preorder β] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) {i j : ι} (hij : i ≠ j) {x : ∀ k, X k}
    (hx : x ∈ Set.pi Set.univ S) :
    HasIncreasingDifferencesOn
      (fun yᵢ yⱼ ↦ u i (Function.update (Function.update x j yⱼ) i yᵢ)) (S i) (S j) :=
  hgame.2.2 i j hij x hx

/-- Swapped-argument increasing differences on $S_j \times S_i$ for distinct players $i \ne j$ in
a supermodular game over a commutative semigroup. -/
theorem IsSupermodularGameOn.increasingDifferences_comm [DecidableEq ι] [∀ i, Lattice (X i)]
    [AddCommSemigroup β] [Preorder β] {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) {i j : ι} (hij : i ≠ j) {x : ∀ k, X k}
    (hx : x ∈ Set.pi Set.univ S) :
    HasIncreasingDifferencesOn
      (fun yⱼ yᵢ ↦ u i (Function.update (Function.update x j yⱼ) i yᵢ)) (S j) (S i) :=
  (hgame.increasingDifferences hij hx).swap

/-- Coordinate-interpolation lemma for finite-player supermodular games: for feasible profiles
$x \le x'$ in $\prod_j S_j$ and feasible actions $y_1 \le y_2$ in $S_i$, player $i$'s payoff
satisfies $u_i(y_1, x'_{-i}) + u_i(y_2, x_{-i}) \le u_i(y_1, x_{-i}) + u_i(y_2, x'_{-i})$. -/
theorem IsSupermodularGameOn.increasingDifferences_profile [Finite ι] [DecidableEq ι]
    [∀ i, Lattice (X i)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u)
    {x x' : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S) (hx' : x' ∈ Set.pi Set.univ S)
    (hxx' : x ≤ x') {i : ι} {y₁ y₂ : X i} (hy₁ : y₁ ∈ S i) (hy₂ : y₂ ∈ S i)
    (hyy : y₁ ≤ y₂) :
    u i (Function.update x' i y₁) + u i (Function.update x i y₂) ≤
      u i (Function.update x i y₁) + u i (Function.update x' i y₂) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let patch : Finset ι → ∀ k, X k := fun s k ↦ if k ∈ s then x' k else x k
  have hpatch_mem : ∀ s : Finset ι, patch s ∈ Set.pi Set.univ S := by
    intro s k _
    by_cases hk : k ∈ s
    · simp only [patch, hk, ↓reduceIte]
      exact hx' k trivial
    · simp only [patch, hk, ↓reduceIte]
      exact hx k trivial
  have hind : ∀ s : Finset ι, i ∉ s →
      u i (Function.update (patch s) i y₁) + u i (Function.update x i y₂) ≤
        u i (Function.update x i y₁) + u i (Function.update (patch s) i y₂) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have h0 : patch ∅ = x := by
        ext k
        simp only [patch, Finset.notMem_empty, ↓reduceIte]
      rw [h0]
    | insert j s hj ih =>
      intro hij_ins
      have hij : i ≠ j := fun h ↦ hij_ins (h ▸ Finset.mem_insert_self i s)
      have his : i ∉ s := fun h ↦ hij_ins (Finset.mem_insert_of_mem h)
      have hIH := ih his
      let w : ∀ k, X k := patch s
      have hw_mem : w ∈ Set.pi Set.univ S := hpatch_mem s
      have hstep_eq : patch (insert j s) = Function.update w j (x' j) := by
        ext k
        by_cases hkj : k = j
        · subst hkj
          simp only [patch, Finset.mem_insert_self, ↓reduceIte, Function.update_self]
        · simp only [patch, Finset.mem_insert, hkj, false_or, Function.update_of_ne hkj, w]
      have hw_eq : w = Function.update w j (x j) := by
        ext k
        by_cases hkj : k = j
        · subst hkj
          simp only [w, patch, hj, ↓reduceIte, Function.update_self]
        · simp only [Function.update_of_ne hkj, w]
      have hid := hgame.increasingDifferences hij hw_mem y₁ hy₁ y₂ hy₂ hyy
        (x j) (hx j trivial) (x' j) (hx' j trivial) (hxx' j)
      dsimp only at hid
      rw [← hstep_eq, ← hw_eq] at hid
      have hid_sub :
          u i (Function.update (patch (insert j s)) i y₁) - u i (Function.update w i y₁) ≤
            u i (Function.update (patch (insert j s)) i y₂) - u i (Function.update w i y₂) :=
        sub_le_sub_iff.mpr (by rw [add_comm (u i (Function.update (patch (insert j s)) i y₁)),
          add_comm (u i (Function.update (patch (insert j s)) i y₂))]; exact hid)
      have hIH_sub :
          u i (Function.update w i y₁) - u i (Function.update x i y₁) ≤
            u i (Function.update w i y₂) - u i (Function.update x i y₂) :=
        sub_le_sub_iff.mpr <| by
          rw [add_comm (u i (Function.update w i y₂)) (u i (Function.update x i y₁))]
          exact hIH
      have hsum_sub := add_le_add hid_sub hIH_sub
      rw [sub_add_sub_cancel, sub_add_sub_cancel, sub_le_sub_iff,
        add_comm (u i (Function.update (patch (insert j s)) i y₂))
          (u i (Function.update x i y₁))] at hsum_sub
      exact hsum_sub
  have hfinal := hind (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ)
  have hupd_eq : ∀ y : X i,
      Function.update (patch (Finset.univ.erase i)) i y = Function.update x' i y := by
    intro y
    ext k
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hki, patch, Finset.mem_erase, Finset.mem_univ, and_true]
      split_ifs with hne
      · rfl
      · exact absurd hki hne
  simpa only [hupd_eq] using hfinal

/-- Bundled increasing-differences form of `IsSupermodularGameOn.increasingDifferences_profile`:
for each player $i$, $(x, y) \mapsto u_i(y, x_{-i})$ has increasing differences on
$(\prod_j S_j) \times S_i$. -/
theorem IsSupermodularGameOn.hasIncreasingDifferencesOn_update [Finite ι] [DecidableEq ι]
    [∀ i, Lattice (X i)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) (i : ι) :
    HasIncreasingDifferencesOn (fun x y ↦ u i (Function.update x i y))
      (Set.pi Set.univ S) (S i) :=
  fun _ hx _ hx' hxx' _ hy₁ _ hy₂ hyy ↦
    hgame.increasingDifferences_profile hx hx' hxx' hy₁ hy₂ hyy

end SupermodularGames

section SupermodularGameWitnesses

/-- Two-player continuous coordination game payoff on $[0, 1]^2$: player $i \in \mathrm{Fin}\, 2$
receives $u_i(x) = x_i x_{1 - i}$. -/
@[expose]
def bilinearCoordinationPayoff (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  x i * x (1 - i)

/-- Definitional equality for `bilinearCoordinationPayoff`. -/
theorem bilinearCoordinationPayoff_def (i : Fin 2) (x : Fin 2 → ℝ) :
    bilinearCoordinationPayoff i x = x i * x (1 - i) :=
  rfl

/-- Pointwise evaluation of `bilinearCoordinationPayoff`. -/
@[simp, grind =]
theorem bilinearCoordinationPayoff_apply (i : Fin 2) (x : Fin 2 → ℝ) :
    bilinearCoordinationPayoff i x = x i * x (1 - i) :=
  rfl

/-- Real multiplication $(x, y) \mapsto x y$ has increasing differences on any pair of subsets
$S, T \subseteq \mathbb{R}$. -/
theorem hasIncreasingDifferencesOn_mul (S T : Set ℝ) :
    HasIncreasingDifferencesOn (fun x y : ℝ ↦ x * y) S T := by
  intro x₁ _ x₂ _ hx y₁ _ y₂ _ hy
  nlinarith

/-- The two-player continuous coordination game `bilinearCoordinationPayoff` on $[0, 1]^2$ is a
supermodular game. -/
theorem isSupermodularGameOn_bilinearCoordinationPayoff :
    IsSupermodularGameOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) bilinearCoordinationPayoff := by
  refine ⟨fun _ ↦ isSublatticeOn_Icc 0 1,
    fun i _ _ ↦ isSupermodularOn_of_linearOrder _ _, ?_⟩
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
  · intro hij
    exact absurd rfl hij
  · intro _ x _ y₁ _ y₂ _ hy z₁ _ z₂ _ hz
    have h10 : (1 - 0 : Fin 2) = 1 := rfl
    simp only [bilinearCoordinationPayoff_apply, h10, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    nlinarith
  · intro _ x _ y₁ _ y₂ _ hy z₁ _ z₂ _ hz
    have h11 : (1 - 1 : Fin 2) = 0 := rfl
    simp only [bilinearCoordinationPayoff_apply, h11, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    nlinarith
  · intro hij
    exact absurd rfl hij

/-- Two-player continuous bilinear anti-coordination payoff on $[0, 1]^2$: player
$i \in \mathrm{Fin}\, 2$ receives $u_i(x) = -x_i x_{1 - i}$. -/
@[expose]
def bilinearAntiCoordinationPayoff (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  -(x i * x (1 - i))

/-- Definitional equality for `bilinearAntiCoordinationPayoff`. -/
theorem bilinearAntiCoordinationPayoff_def (i : Fin 2) (x : Fin 2 → ℝ) :
    bilinearAntiCoordinationPayoff i x = -(x i * x (1 - i)) :=
  rfl

/-- Pointwise evaluation of `bilinearAntiCoordinationPayoff`. -/
@[simp, grind =]
theorem bilinearAntiCoordinationPayoff_apply (i : Fin 2) (x : Fin 2 → ℝ) :
    bilinearAntiCoordinationPayoff i x = -(x i * x (1 - i)) :=
  rfl

/-- Bilinear anti-coordination $(x, y) \mapsto -x y$ fails increasing differences on
$[0, 1] \times [0, 1]$. -/
theorem not_hasIncreasingDifferencesOn_neg_mul_Icc :
    ¬ HasIncreasingDifferencesOn (fun x y : ℝ ↦ -(x * y))
      (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro hid
  have h := hid 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
    0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
  linarith

/-- The two-player continuous anti-coordination game `bilinearAntiCoordinationPayoff` on $[0, 1]^2$
is not a supermodular game. -/
theorem not_isSupermodularGameOn_bilinearAntiCoordinationPayoff :
    ¬ IsSupermodularGameOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) bilinearAntiCoordinationPayoff := by
  intro hgame
  have hid := hgame.increasingDifferences (by decide : (0 : Fin 2) ≠ 1)
    (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
  have h := hid 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
    0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h10 : (1 - 0 : Fin 2) = 1 := rfl
  simp only [bilinearAntiCoordinationPayoff_apply, h10, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h
  linarith

/-- Negative separation witness for `HasIncreasingDifferencesOn`: bilinear anti-coordination
$(x, y) \mapsto -x y$ fails increasing differences on nonempty compact intervals $[0, 1]$. -/
theorem exists_not_hasIncreasingDifferencesOn :
    ∃ (f : ℝ → ℝ → ℝ) (S T : Set ℝ),
      S.Nonempty ∧ T.Nonempty ∧ ¬ HasIncreasingDifferencesOn f S T :=
  ⟨fun x y ↦ -(x * y), Set.Icc 0 1, Set.Icc 0 1,
    ⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, zero_le_one⟩,
    not_hasIncreasingDifferencesOn_neg_mul_Icc⟩

end SupermodularGameWitnesses

end GameTheory

end
