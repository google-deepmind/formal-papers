module

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.SaddlePoint

import PaperLib.Optimization.GameTheory.Kakutani
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Two-Player Zero-Sum Games, Saddle-Point Duality, and von Neumann's Minimax Theorem

This module develops two-player strictly competitive (zero-sum) strategic games, saddle-point
duality, Sion-type compact quasiconvex-quasiconcave minimax theory, and von Neumann's bilinear
minimax theorem on standard simplices:

- **Two-player zero-sum strategic games and saddle points**: heterogeneous two-player strategy
  families (`GameTheory.twoPlayerSpace`), constrained sets (`GameTheory.twoPlayerSet`), action
  profiles (`GameTheory.twoPlayerProfile`), and zero-sum payoff profiles
  (`GameTheory.zeroSumPayoff`) where player $0$ minimizes `-f` and player $1$ maximizes `f`. Over
  any ordered additive abelian group, pure Nash equilibria of `zeroSumPayoff f` coincide with
  Mathlib's `IsSaddlePointOn` (`GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn`,
  `GameTheory.isNashEquilibrium_zeroSumPayoff_iff`), and over any partial order saddle points form
  a rectangular product with a unique saddle value (`GameTheory.isSaddlePointOn_rectangular_value`,
  `GameTheory.isSaddlePointOn_value_eq`).
- **Guarded real maximin and minimax values**: lower maximin value (`GameTheory.maximinValue`) and
  upper minimax value (`GameTheory.minimaxValue`) formulated via `sSup`/`sInf` over explicit set
  images, the weak minimax inequality $\underline{v} \le \overline{v}$ under explicit nonemptiness
  and slice-boundedness guards (`GameTheory.maximinValue_le_minimaxValue`), and exact saddle-point
  value identities (`GameTheory.maximinValue_eq_of_isSaddlePointOn`,
  `GameTheory.minimaxValue_eq_of_isSaddlePointOn`,
  `GameTheory.maximinValue_eq_minimaxValue_of_isSaddlePointOn`).
- **Compact quasiconvex-quasiconcave minimax theorem**: on nonempty compact subsets $X \subseteq
  E_1$ and $Y \subseteq E_2$ of finite-dimensional real normed spaces, any jointly continuous kernel
  $f : E_1 \to E_2 \to \mathbb{R}$ that is quasiconvex in its first argument and quasiconcave in
  its second argument admits a saddle point $(a^*, b^*) \in X \times Y$ via `kakutani_fixed_point`
  (`GameTheory.exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn`,
  `GameTheory.exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn`) and strong
  minimax duality (`GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn`,
  `GameTheory.maximinValue_eq_minimaxValue_of_quasiconvexOn_quasiconcaveOn`).
- **von Neumann's bilinear matrix minimax theorem and pure duality gap**: bilinear expected payoffs
  on `Convexity.StdSimplex ℝ M × Convexity.StdSimplex ℝ N` (`GameTheory.matrixBilinearPayoff`),
  saddle-point existence and value link (`GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff`,
  `GameTheory.maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn`,
  `GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff`), strong minimax equality
  (`GameTheory.vonNeumann_minimax`), pure-vertex reductions of inner extrema
  (`GameTheory.sInf_matrixBilinearPayoff_eq_inf'`, `GameTheory.sSup_matrixBilinearPayoff_eq_sup'`),
  and the Matching Pennies separation witness (`GameTheory.matchingPenniesMatrix`) linked to
  `GameTheory.matchingPenniesPayoff` and exhibiting a strict pure-strategy duality gap $-1 < 1$
  (`GameTheory.pure_duality_gap_matchingPenniesMatrix`) resolved to mixed value $0$ at
  `(StdSimplex.barycenter, StdSimplex.barycenter)` alongside `[Nontrivial]` existential witnesses.

## Main declarations

- `GameTheory.twoPlayerSpace`, `GameTheory.twoPlayerSet`, `GameTheory.twoPlayerProfile`,
  `GameTheory.zeroSumPayoff`: two-player heterogeneous strategic-form representation of a zero-sum
  kernel $f$.
- `GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn`,
  `GameTheory.isNashEquilibrium_zeroSumPayoff_iff`,
  `GameTheory.isSaddlePointOn_value_eq`, `GameTheory.isSaddlePointOn_rectangular_value`:
  equivalence between zero-sum Nash equilibria and `IsSaddlePointOn`, rectangularity, and 4-way
  saddle-value equality.
- `GameTheory.maximinValue`, `GameTheory.minimaxValue`, `GameTheory.maximinValue_le_minimaxValue`,
  `GameTheory.maximinValue_eq_of_isSaddlePointOn`,
  `GameTheory.minimaxValue_eq_of_isSaddlePointOn`,
  `GameTheory.maximinValue_eq_minimaxValue_of_isSaddlePointOn`: guarded lower and upper game values,
  weak minimax inequality, and saddle-point value identities.
- `GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn`,
  `GameTheory.exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn`,
  `GameTheory.exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn`,
  `GameTheory.maximinValue_eq_minimaxValue_of_quasiconvexOn_quasiconcaveOn`: Sion-type compact
  quasiconvex-quasiconcave saddle-point existence, value link, and minimax theorem.
- `GameTheory.matrixBilinearPayoff`, `GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff`,
  `GameTheory.maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn`,
  `GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff`,
  `GameTheory.vonNeumann_minimax`, `GameTheory.sInf_matrixBilinearPayoff_eq_inf'`,
  `GameTheory.sSup_matrixBilinearPayoff_eq_sup'`: von Neumann's bilinear matrix minimax theorem and
  pure-strategy vertex reductions on `Convexity.StdSimplex`.
- `GameTheory.matchingPenniesMatrix`,
  `GameTheory.zeroSumPayoff_matchingPenniesMatrix_eq_matchingPenniesPayoff`,
  `GameTheory.zeroSumPayoff_matchingPenniesMatrix_twoPlayerProfile`,
  `GameTheory.pure_duality_gap_matchingPenniesMatrix`,
  `GameTheory.not_exists_isSaddlePointOn_univ_matchingPenniesMatrix`,
  `GameTheory.isSaddlePointOn_matchingPenniesMatrix_barycenter`,
  `GameTheory.maximinValue_matrixBilinearPayoff_matchingPenniesMatrix`,
  `GameTheory.minimaxValue_matrixBilinearPayoff_matchingPenniesMatrix`: Matching Pennies pure
  duality gap and mixed barycenter resolution.

## References

* Sung Chan Choi, *Counter-terrorism analysis using cooperative game theory*, arXiv:2101.01079
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GameTheory

/-! ### Two-player zero-sum strategic games and saddle-point characterization -/

section ZeroSumGame

universe u

/-- Strategy-space family indexed by `Fin 2` assigning $E_1$ to player $0$ and $E_2$ to player
$1$. -/
def twoPlayerSpace (E₁ E₂ : Type u) : Fin 2 → Type u :=
  Fin.cases E₁ (fun _ ↦ E₂)

/-- Definitional equality for `twoPlayerSpace`. -/
theorem twoPlayerSpace_def (E₁ E₂ : Type u) :
    twoPlayerSpace E₁ E₂ = Fin.cases E₁ (fun _ ↦ E₂) :=
  rfl

/-- Player $0$'s ambient strategy space in `twoPlayerSpace E₁ E₂` is $E_1$. -/
theorem twoPlayerSpace_zero (E₁ E₂ : Type u) :
    twoPlayerSpace E₁ E₂ 0 = E₁ :=
  rfl

/-- Player $1$'s ambient strategy space in `twoPlayerSpace E₁ E₂` is $E_2$. -/
theorem twoPlayerSpace_one (E₁ E₂ : Type u) :
    twoPlayerSpace E₁ E₂ 1 = E₂ :=
  rfl

/-- Constrained strategy-set family indexed by `Fin 2` assigning $X \subseteq E_1$ to player $0$
and $Y \subseteq E_2$ to player $1$. -/
def twoPlayerSet {E₁ E₂ : Type u} (X : Set E₁) (Y : Set E₂) :
    ∀ i : Fin 2, Set (twoPlayerSpace E₁ E₂ i) :=
  Fin.cases X (fun _ ↦ Y)

/-- Definitional equality for `twoPlayerSet`. -/
theorem twoPlayerSet_def {E₁ E₂ : Type u} (X : Set E₁) (Y : Set E₂) :
    twoPlayerSet X Y = Fin.cases X (fun _ ↦ Y) :=
  rfl

/-- Player $0$'s constrained strategy set in `twoPlayerSet X Y` is $X$. -/
@[simp, grind =]
theorem twoPlayerSet_zero {E₁ E₂ : Type u} (X : Set E₁) (Y : Set E₂) :
    twoPlayerSet X Y 0 = X :=
  rfl

/-- Player $1$'s constrained strategy set in `twoPlayerSet X Y` is $Y$. -/
@[simp, grind =]
theorem twoPlayerSet_one {E₁ E₂ : Type u} (X : Set E₁) (Y : Set E₂) :
    twoPlayerSet X Y 1 = Y :=
  rfl

/-- Two-player action profile in `∀ i : Fin 2, twoPlayerSpace E₁ E₂ i` pairing $a \in E_1$ for
player $0$ with $b \in E_2$ for player $1$. -/
def twoPlayerProfile {E₁ E₂ : Type u} (a : E₁) (b : E₂) :
    ∀ i : Fin 2, twoPlayerSpace E₁ E₂ i :=
  Fin.cases a (fun _ ↦ b)

/-- Definitional equality for `twoPlayerProfile`. -/
theorem twoPlayerProfile_def {E₁ E₂ : Type u} (a : E₁) (b : E₂) :
    twoPlayerProfile a b = Fin.cases a (fun _ ↦ b) :=
  rfl

/-- Player $0$'s coordinate in `twoPlayerProfile a b` is $a$. -/
@[simp, grind =]
theorem twoPlayerProfile_zero {E₁ E₂ : Type u} (a : E₁) (b : E₂) :
    twoPlayerProfile a b 0 = a :=
  rfl

/-- Player $1$'s coordinate in `twoPlayerProfile a b` is $b$. -/
@[simp, grind =]
theorem twoPlayerProfile_one {E₁ E₂ : Type u} (a : E₁) (b : E₂) :
    twoPlayerProfile a b 1 = b :=
  rfl

/-- Two-player zero-sum payoff family associated to a kernel $f : E_1 \to E_2 \to \beta$: player
$0$ receives $-f(p_0, p_1)$ (minimizing $f$) and player $1$ receives $f(p_0, p_1)$ (maximizing
$f$). -/
def zeroSumPayoff {E₁ E₂ : Type u} {β : Type*} [Neg β] (f : E₁ → E₂ → β) :
    Fin 2 → (∀ j, twoPlayerSpace E₁ E₂ j) → β :=
  Fin.cases (fun p ↦ -f (p 0) (p 1)) (fun _ p ↦ f (p 0) (p 1))

/-- Definitional equality for `zeroSumPayoff`. -/
theorem zeroSumPayoff_def {E₁ E₂ : Type u} {β : Type*} [Neg β] (f : E₁ → E₂ → β) :
    zeroSumPayoff f = Fin.cases (fun p ↦ -f (p 0) (p 1)) (fun _ p ↦ f (p 0) (p 1)) :=
  rfl

/-- Player $0$'s payoff evaluation in `zeroSumPayoff f` is $-f(p_0, p_1)$. -/
@[simp, grind =]
theorem zeroSumPayoff_zero {E₁ E₂ : Type u} {β : Type*} [Neg β] (f : E₁ → E₂ → β)
    (p : ∀ j, twoPlayerSpace E₁ E₂ j) :
    zeroSumPayoff f 0 p = -f (p 0) (p 1) :=
  rfl

/-- Player $1$'s payoff evaluation in `zeroSumPayoff f` is $f(p_0, p_1)$. -/
@[simp, grind =]
theorem zeroSumPayoff_one {E₁ E₂ : Type u} {β : Type*} [Neg β] (f : E₁ → E₂ → β)
    (p : ∀ j, twoPlayerSpace E₁ E₂ j) :
    zeroSumPayoff f 1 p = f (p 0) (p 1) :=
  rfl

/-- Over an ordered additive abelian group $\beta$, `twoPlayerProfile a b` is a constrained pure
Nash equilibrium of `zeroSumPayoff f` on `twoPlayerSet X Y` if and only if $a \in X$, $b \in Y$,
and $(a, b)$ is a saddle point of $f$ on $X \times Y$. -/
theorem isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn
    {E₁ E₂ : Type u} {β : Type*} [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → β} {a : E₁} {b : E₂} :
    IsNashEquilibriumOn (twoPlayerSet X Y) (zeroSumPayoff f) (twoPlayerProfile a b) ↔
      a ∈ X ∧ b ∈ Y ∧ IsSaddlePointOn X Y f a b := by
  rw [isNashEquilibriumOn_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [twoPlayerProfile_zero, twoPlayerSet_zero, twoPlayerProfile_one, twoPlayerSet_one,
    zeroSumPayoff_zero, zeroSumPayoff_one, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), neg_le_neg_iff]
  refine ⟨fun ⟨⟨ha, hb⟩, h0, h1⟩ ↦ ⟨ha, hb, fun x hx y hy ↦ (h1 y hy).trans (h0 x hx)⟩,
    fun ⟨ha, hb, hs⟩ ↦ ⟨⟨ha, hb⟩, fun x hx ↦ hs x hx b hb, fun y hy ↦ hs a ha y hy⟩⟩

/-- Unconstrained specialization: over an ordered additive abelian group $\beta$,
`twoPlayerProfile a b` is a pure Nash equilibrium of `zeroSumPayoff f` if and only if $(a, b)$ is
a saddle point of $f$ on `Set.univ ×ˢ Set.univ`. -/
theorem isNashEquilibrium_zeroSumPayoff_iff
    {E₁ E₂ : Type u} {β : Type*} [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {f : E₁ → E₂ → β} {a : E₁} {b : E₂} :
    IsNashEquilibrium (zeroSumPayoff f) (twoPlayerProfile a b) ↔
      IsSaddlePointOn Set.univ Set.univ f a b := by
  rw [← isNashEquilibriumOn_univ_iff]
  have hset : (fun i : Fin 2 ↦ (Set.univ : Set (twoPlayerSpace E₁ E₂ i))) =
      twoPlayerSet (Set.univ : Set E₁) (Set.univ : Set E₂) := by
    ext i
    fin_cases i <;> rfl
  rw [hset, isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn]
  simp

end ZeroSumGame

/-! ### Saddle-point rectangularity, value uniqueness, and guarded minimax values -/

section SaddlePointValues

/-- Uniqueness of saddle-point values over a partial order: any two feasible saddle points
$(a_1, b_1), (a_2, b_2) \in X \times Y$ of $f$ attain the same payoff value
$f(a_1, b_1) = f(a_2, b_2)$. -/
theorem isSaddlePointOn_value_eq {E₁ E₂ β : Type*} [PartialOrder β]
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → β} {a₁ a₂ : E₁} {b₁ b₂ : E₂}
    (ha₁ : a₁ ∈ X) (hb₁ : b₁ ∈ Y) (ha₂ : a₂ ∈ X) (hb₂ : b₂ ∈ Y)
    (h₁ : IsSaddlePointOn X Y f a₁ b₁) (h₂ : IsSaddlePointOn X Y f a₂ b₂) :
    f a₁ b₁ = f a₂ b₂ :=
  le_antisymm ((h₁ a₂ ha₂ b₁ hb₁).trans (h₂ a₂ ha₂ b₁ hb₁))
    ((h₂ a₁ ha₁ b₂ hb₂).trans (h₁ a₁ ha₁ b₂ hb₂))

/-- **Rectangularity and 4-way value equality of saddle points**: over a partially ordered
codomain $\beta$, if $(a_1, b_1) \in X \times Y$ and $(a_2, b_2) \in X \times Y$ are saddle points
of $f$ on $X \times Y$, then the cross-pairs $(a_1, b_2)$ and $(a_2, b_1)$ are also saddle points
of $f$ on $X \times Y$, and $f(a_1, b_1) = f(a_1, b_2) = f(a_2, b_1) = f(a_2, b_2)$. -/
theorem isSaddlePointOn_rectangular_value {E₁ E₂ β : Type*} [PartialOrder β]
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → β} {a₁ a₂ : E₁} {b₁ b₂ : E₂}
    (ha₁ : a₁ ∈ X) (hb₁ : b₁ ∈ Y) (ha₂ : a₂ ∈ X) (hb₂ : b₂ ∈ Y)
    (h₁ : IsSaddlePointOn X Y f a₁ b₁) (h₂ : IsSaddlePointOn X Y f a₂ b₂) :
    IsSaddlePointOn X Y f a₁ b₂ ∧ IsSaddlePointOn X Y f a₂ b₁ ∧
      f a₁ b₁ = f a₁ b₂ ∧ f a₁ b₂ = f a₂ b₁ ∧ f a₂ b₁ = f a₂ b₂ := by
  have hs₁₂ : IsSaddlePointOn X Y f a₁ b₂ := h₁.swap_left ha₂ hb₁ h₂
  have hs₂₁ : IsSaddlePointOn X Y f a₂ b₁ := h₁.swap_right ha₁ hb₂ h₂
  exact ⟨hs₁₂, hs₂₁,
    isSaddlePointOn_value_eq ha₁ hb₁ ha₁ hb₂ h₁ hs₁₂,
    isSaddlePointOn_value_eq ha₁ hb₂ ha₂ hb₁ hs₁₂ hs₂₁,
    isSaddlePointOn_value_eq ha₂ hb₁ ha₂ hb₂ hs₂₁ h₂⟩

/-- Lower (maximin) value $\underline{v} = \sup_{y \in Y} \inf_{x \in X} f(x, y)$ of a real-valued
kernel $f : E_1 \to E_2 \to \mathbb{R}$ on $X \times Y$, defined via `sSup` and `sInf` on explicit
set images. -/
noncomputable def maximinValue {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) : ℝ :=
  sSup ((fun y ↦ sInf ((fun x ↦ f x y) '' X)) '' Y)

/-- Definitional equality for `maximinValue`. -/
theorem maximinValue_def {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) :
    maximinValue X Y f = sSup ((fun y ↦ sInf ((fun x ↦ f x y) '' X)) '' Y) :=
  rfl

/-- Upper (minimax) value $\overline{v} = \inf_{x \in X} \sup_{y \in Y} f(x, y)$ of a real-valued
kernel $f : E_1 \to E_2 \to \mathbb{R}$ on $X \times Y$, defined via `sInf` and `sSup` on explicit
set images. -/
noncomputable def minimaxValue {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) : ℝ :=
  sInf ((fun x ↦ sSup ((fun y ↦ f x y) '' Y)) '' X)

/-- Definitional equality for `minimaxValue`. -/
theorem minimaxValue_def {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) :
    minimaxValue X Y f = sInf ((fun x ↦ sSup ((fun y ↦ f x y) '' Y)) '' X) :=
  rfl

/-- **Weak minimax inequality**: when $X$ and $Y$ are nonempty, every column slice $x \mapsto
f(x, y)$ ($y \in Y$) is bounded below on $X$, and every row slice $y \mapsto f(x, y)$ ($x \in X$)
is bounded above on $Y$, the maximin lower value does not exceed the minimax upper value:
$\underline{v} \le \overline{v}$. -/
theorem maximinValue_le_minimaxValue {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y)) :
    maximinValue X Y f ≤ minimaxValue X Y f := by
  rw [maximinValue_def, minimaxValue_def]
  refine csSup_le (hY.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine le_csInf (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le (hbdd_below y hy) ⟨x, hx, rfl⟩).trans
    (le_csSup (hbdd_above x hx) ⟨y, hy, rfl⟩)

/-- At any feasible saddle point $(a, b) \in X \times Y$ of $f$, if every column slice
$x \mapsto f(x, y)$ ($y \in Y$) is bounded below on $X$, the maximin value equals $f(a, b)$. -/
theorem maximinValue_eq_of_isSaddlePointOn {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} {a : E₁} {b : E₂}
    (ha : a ∈ X) (hb : b ∈ Y) (hsaddle : IsSaddlePointOn X Y f a b)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X)) :
    maximinValue X Y f = f a b := by
  rw [maximinValue_def]
  have hinf_b : sInf ((fun x ↦ f x b) '' X) = f a b := by
    refine le_antisymm (csInf_le (hbdd_below b hb) ⟨a, ha, rfl⟩) ?_
    refine le_csInf (Set.Nonempty.image _ ⟨a, ha⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hsaddle x hx b hb
  have hle : ∀ y ∈ Y, sInf ((fun x ↦ f x y) '' X) ≤ f a b := fun y hy ↦
    (csInf_le (hbdd_below y hy) ⟨a, ha, rfl⟩).trans (hsaddle a ha y hy)
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ ⟨b, hb⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hle y hy
  · rw [← hinf_b]
    exact le_csSup ⟨f a b, by rintro _ ⟨y, hy, rfl⟩; exact hle y hy⟩ ⟨b, hb, rfl⟩

/-- At any feasible saddle point $(a, b) \in X \times Y$ of $f$, if every row slice
$y \mapsto f(x, y)$ ($x \in X$) is bounded above on $Y$, the minimax value equals $f(a, b)$. -/
theorem minimaxValue_eq_of_isSaddlePointOn {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} {a : E₁} {b : E₂}
    (ha : a ∈ X) (hb : b ∈ Y) (hsaddle : IsSaddlePointOn X Y f a b)
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y)) :
    minimaxValue X Y f = f a b := by
  rw [minimaxValue_def]
  have hsup_a : sSup ((fun y ↦ f a y) '' Y) = f a b := by
    refine le_antisymm ?_ (le_csSup (hbdd_above a ha) ⟨b, hb, rfl⟩)
    refine csSup_le (Set.Nonempty.image _ ⟨b, hb⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hsaddle a ha y hy
  have hge : ∀ x ∈ X, f a b ≤ sSup ((fun y ↦ f x y) '' Y) := fun x hx ↦
    (hsaddle x hx b hb).trans (le_csSup (hbdd_above x hx) ⟨b, hb, rfl⟩)
  refine le_antisymm ?_ ?_
  · rw [← hsup_a]
    exact csInf_le ⟨f a b, by rintro _ ⟨x, hx, rfl⟩; exact hge x hx⟩ ⟨a, ha, rfl⟩
  · refine le_csInf (Set.Nonempty.image _ ⟨a, ha⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hge x hx

/-- Strong minimax duality from a feasible saddle point $(a, b) \in X \times Y$ under column lower
boundedness and row upper boundedness: $\underline{v} = \overline{v}$. -/
theorem maximinValue_eq_minimaxValue_of_isSaddlePointOn {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} {a : E₁} {b : E₂}
    (ha : a ∈ X) (hb : b ∈ Y) (hsaddle : IsSaddlePointOn X Y f a b)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y)) :
    maximinValue X Y f = minimaxValue X Y f :=
  (maximinValue_eq_of_isSaddlePointOn ha hb hsaddle hbdd_below).trans
    (minimaxValue_eq_of_isSaddlePointOn ha hb hsaddle hbdd_above).symm

end SaddlePointValues

/-! ### Compact quasiconvex-quasiconcave minimax theorem -/

section CompactSaddlePointValue

/-- On compact subsets $X \subseteq E_1$ and $Y \subseteq E_2$ of topological spaces, any feasible
saddle point $(a, b) \in X \times Y$ of a kernel $f : E_1 \to E_2 \to \mathbb{R}$ jointly
continuous on $X \times Y$ satisfies $\underline{v} = f(a, b) = \overline{v}$. -/
theorem maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ} {a : E₁} {b : E₂}
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hcont : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (ha : a ∈ X) (hb : b ∈ Y) (hsaddle : IsSaddlePointOn X Y f a b) :
    maximinValue X Y f = f a b ∧ f a b = minimaxValue X Y f := by
  have hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X) := by
    intro y hy
    have hslice : ContinuousOn (fun x ↦ f x y) X :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx ↦ ⟨hx, hy⟩)
    exact (hX_comp.image_of_continuousOn hslice).bddBelow
  have hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y) := by
    intro x hx
    have hslice : ContinuousOn (f x) Y :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy ↦ ⟨hx, hy⟩)
    exact (hY_comp.image_of_continuousOn hslice).bddAbove
  exact ⟨maximinValue_eq_of_isSaddlePointOn ha hb hsaddle hbdd_below,
    (minimaxValue_eq_of_isSaddlePointOn ha hb hsaddle hbdd_above).symm⟩

end CompactSaddlePointValue

section CompactQuasiconvexMinimax

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- **Compact quasiconvex-quasiconcave saddle-point theorem**: if $X \subseteq E_1$ and
$Y \subseteq E_2$ are nonempty compact subsets of finite-dimensional real normed spaces, and
$f : E_1 \to E_2 \to \mathbb{R}$ is jointly continuous on $X \times Y$ with $x \mapsto f(x, y)$
quasiconvex on $X$ for every $y \in Y$ and $y \mapsto f(x, y)$ quasiconcave on $Y$ for every
$x \in X$, then $f$ admits a saddle point $(a, b) \in X \times Y$. -/
theorem exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hcont : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ f x y))
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ f x y)) :
    ∃ a ∈ X, ∃ b ∈ Y, IsSaddlePointOn X Y f a b := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  obtain ⟨y₀, hy₀⟩ := hY_ne
  have hX_conv : Convex ℝ X := (hqconv y₀ hy₀).convex
  have hY_conv : Convex ℝ Y := (hqconc x₀ hx₀).convex
  let F : E₁ × E₂ → Set (E₁ × E₂) :=
    fun p ↦ argmaxOn X (fun y x ↦ -f x y) p.2 ×ˢ argmaxOn Y f p.1
  have hcont_neg : ContinuousOn (Function.uncurry (fun y x ↦ -f x y)) (Y ×ˢ X) := by
    have heq : Function.uncurry (fun y x ↦ -f x y) =
        (fun z : ℝ ↦ -z) ∘ Function.uncurry f ∘ Prod.swap := by
      ext ⟨y, x⟩
      rfl
    rw [heq]
    exact continuous_neg.comp_continuousOn
      (hcont.comp continuous_swap.continuousOn fun ⟨y, x⟩ h ↦ ⟨h.2, h.1⟩)
  have hcg₁ : HasClosedGraphOn (X ×ˢ Y) X ((argmaxOn X (fun y x ↦ -f x y)) ∘ Prod.snd) :=
    (hasClosedGraphOn_argmaxOn hcont_neg).comp_continuousOn
      continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have hcg₂ : HasClosedGraphOn (X ×ˢ Y) Y ((argmaxOn Y f) ∘ Prod.fst) :=
    (hasClosedGraphOn_argmaxOn hcont).comp_continuousOn
      continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hF_closed : HasClosedGraphOn (X ×ˢ Y) (X ×ˢ Y) F :=
    hcg₁.prod hcg₂
  have hF_sub : ∀ p ∈ X ×ˢ Y, F p ⊆ X ×ˢ Y :=
    fun _ _ ↦ Set.prod_mono argmaxOn_subset argmaxOn_subset
  have hF_ne : ∀ p ∈ X ×ˢ Y, (F p).Nonempty := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hcont_x : ContinuousOn (fun x' ↦ -f x' y) X :=
      hcont_neg.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx' ↦ ⟨hy, hx'⟩)
    have hcont_y : ContinuousOn (f x) Y :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy' ↦ ⟨hx, hy'⟩)
    exact (nonempty_argmaxOn ⟨x₀, hx₀⟩ hX_comp hcont_x).prod
      (nonempty_argmaxOn ⟨y₀, hy₀⟩ hY_comp hcont_y)
  have hF_conv : ∀ p ∈ X ×ˢ Y, Convex ℝ (F p) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hqconc_neg : QuasiconcaveOn ℝ X (fun x' ↦ -f x' y) :=
      (hqconv y hy).antitone_comp fun _ _ hab ↦ neg_le_neg hab
    exact (convex_argmaxOn hqconc_neg).prod (convex_argmaxOn (hqconc x hx))
  have hXY_ne : (X ×ˢ Y).Nonempty := ⟨(x₀, y₀), hx₀, hy₀⟩
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab_mem⟩ :=
    kakutani_fixed_point hXY_ne (hX_comp.prod hY_comp)
      (hX_conv.prod hY_conv) hF_sub hF_ne hF_conv hF_closed
  rcases Set.mem_prod.mp hab_mem with ⟨ha_max, hb_max⟩
  rw [mem_argmaxOn_iff] at ha_max hb_max
  refine ⟨a, ha, b, hb, fun x hx y hy ↦ ?_⟩
  exact (hb_max.2 y hy).trans (neg_le_neg_iff.mp (ha_max.2 x hx))

/-- **Compact quasiconvex-quasiconcave minimax theorem**: if $X \subseteq E_1$ and
$Y \subseteq E_2$ are nonempty compact subsets of finite-dimensional real normed spaces, and
$f : E_1 \to E_2 \to \mathbb{R}$ is jointly continuous on $X \times Y$ with $x \mapsto f(x, y)$
quasiconvex on $X$ for every $y \in Y$ and $y \mapsto f(x, y)$ quasiconcave on $Y$ for every
$x \in X$, then $f$ admits a saddle point $(a, b) \in X \times Y$ satisfying
$\underline{v} = f(a, b) = \overline{v}$. -/
theorem exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hcont : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ f x y))
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ f x y)) :
    ∃ a ∈ X, ∃ b ∈ Y, IsSaddlePointOn X Y f a b ∧
      maximinValue X Y f = f a b ∧ f a b = minimaxValue X Y f := by
  obtain ⟨a, ha, b, hb, hsaddle⟩ :=
    exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn
      hX_ne hX_comp hY_ne hY_comp hcont hqconv hqconc
  exact ⟨a, ha, b, hb, hsaddle,
    maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
      hX_comp hY_comp hcont ha hb hsaddle⟩

/-- **Compact quasiconvex-quasiconcave minimax equality**: if $X \subseteq E_1$ and
$Y \subseteq E_2$ are nonempty compact subsets of finite-dimensional real normed spaces, and
$f : E_1 \to E_2 \to \mathbb{R}$ is jointly continuous on $X \times Y$ with $x \mapsto f(x, y)$
quasiconvex on $X$ for every $y \in Y$ and $y \mapsto f(x, y)$ quasiconcave on $Y$ for every
$x \in X$, the maximin lower value and minimax upper value of $f$ on $X \times Y$ coincide. -/
theorem maximinValue_eq_minimaxValue_of_quasiconvexOn_quasiconcaveOn
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hcont : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ f x y))
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ f x y)) :
    maximinValue X Y f = minimaxValue X Y f := by
  obtain ⟨_, _, _, _, _, h₁, h₂⟩ :=
    exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn
      hX_ne hX_comp hY_ne hY_comp hcont hqconv hqconc
  exact h₁.trans h₂

end CompactQuasiconvexMinimax

/-! ### von Neumann's bilinear matrix minimax theorem -/

section VonNeumannMinimax

/-- Bilinear expected payoff $\Phi_A(p, q) = \sum_{i \in M} \sum_{j \in N} p_i A_{ij} q_j$ of a
payoff matrix $A : M \to N \to \mathbb{R}$ evaluated on mixed strategies
$p \in \Delta(M)$ and $q \in \Delta(N)$. -/
noncomputable def matrixBilinearPayoff {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) (p : Convexity.StdSimplex ℝ M) (q : Convexity.StdSimplex ℝ N) : ℝ :=
  ∑ i, ∑ j, p.weights i * A i j * q.weights j

/-- Definitional equality for `matrixBilinearPayoff`. -/
theorem matrixBilinearPayoff_def {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) :
    matrixBilinearPayoff A =
      fun (p : Convexity.StdSimplex ℝ M) (q : Convexity.StdSimplex ℝ N) ↦
        ∑ i, ∑ j, p.weights i * A i j * q.weights j :=
  rfl

/-- Evaluation formula for `matrixBilinearPayoff`. -/
@[grind =]
theorem matrixBilinearPayoff_apply {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) (p : Convexity.StdSimplex ℝ M) (q : Convexity.StdSimplex ℝ N) :
    matrixBilinearPayoff A p q = ∑ i, ∑ j, p.weights i * A i j * q.weights j :=
  rfl

/-- Evaluating `matrixBilinearPayoff A` at a pure row strategy `StdSimplex.single i` extracts the
$i$-th expected row payoff $\sum_j A_{ij} q_j$. -/
@[grind =]
theorem matrixBilinearPayoff_single_left {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) (i : M) (q : Convexity.StdSimplex ℝ N) :
    matrixBilinearPayoff A (Convexity.StdSimplex.single i) q = ∑ j, A i j * q.weights j := by
  classical
  rw [matrixBilinearPayoff_apply, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi'.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Evaluating `matrixBilinearPayoff A` at a pure column strategy `StdSimplex.single j` extracts
the $j$-th expected column payoff $\sum_i p_i A_{ij}$. -/
@[grind =]
theorem matrixBilinearPayoff_single_right {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) (p : Convexity.StdSimplex ℝ M) (j : N) :
    matrixBilinearPayoff A p (Convexity.StdSimplex.single j) = ∑ i, p.weights i * A i j := by
  classical
  rw [matrixBilinearPayoff_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [hj'.symm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Evaluating `matrixBilinearPayoff A` at pure vertices
`(StdSimplex.single i, StdSimplex.single j)` recovers the matrix entry $A_{ij}$. -/
@[simp, grind =]
theorem matrixBilinearPayoff_single_single {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) (i : M) (j : N) :
    matrixBilinearPayoff A (Convexity.StdSimplex.single i) (Convexity.StdSimplex.single j) =
      A i j := by
  classical
  rw [matrixBilinearPayoff_single_left, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [hj'.symm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Ambient bilinear form on `(M → ℝ) × (N → ℝ)` extending `matrixBilinearPayoff`. -/
private def ambientBilinearPayoff {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) (x : M → ℝ) (y : N → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

private lemma ambientBilinearPayoff_quasiconvexOn {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) {X : Set (M → ℝ)} (hX : Convex ℝ X) (y : N → ℝ) :
    QuasiconvexOn ℝ X (fun x ↦ ambientBilinearPayoff A x y) := by
  let L : (M → ℝ) →ₗ[ℝ] ℝ := ∑ i : M, (∑ j : N, A i j * y j) • LinearMap.proj i
  have hL : (fun x ↦ ambientBilinearPayoff A x y) = L := by
    ext x
    simp only [ambientBilinearPayoff, L, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hL]
  exact (L.convexOn hX).quasiconvexOn

private lemma ambientBilinearPayoff_quasiconcaveOn {M N : Type*} [Fintype M] [Fintype N]
    (A : M → N → ℝ) {Y : Set (N → ℝ)} (hY : Convex ℝ Y) (x : M → ℝ) :
    QuasiconcaveOn ℝ Y (fun y ↦ ambientBilinearPayoff A x y) := by
  let L : (N → ℝ) →ₗ[ℝ] ℝ := ∑ j : N, (∑ i : M, x i * A i j) • LinearMap.proj j
  have hL : (fun y ↦ ambientBilinearPayoff A x y) = L := by
    ext y
    rw [ambientBilinearPayoff, Finset.sum_comm]
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hL]
  exact (L.concaveOn hY).quasiconcaveOn

private lemma convex_range_weights (M : Type*) :
    Convex ℝ (Set.range (fun p : Convexity.StdSimplex ℝ M ↦ ⇑p.weights)) := by
  rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ a b ha hb hab
  refine ⟨⟨a • p₁.weights + b • p₂.weights, fun i ↦ ?_, ?_⟩, rfl⟩
  · exact add_nonneg (mul_nonneg ha (p₁.weights_nonneg i)) (mul_nonneg hb (p₂.weights_nonneg i))
  · simp [Finsupp.sum_add_index', Finsupp.sum_smul_index', ← Finsupp.mul_sum,
      p₁.total, p₂.total, hab]

/-- **von Neumann's saddle-point existence theorem**: every finite matrix game $A : M \to N \to
\mathbb{R}$ over nonempty finite action sets $M, N$ admits a mixed-strategy saddle point
$(p^*, q^*) \in \Delta(M) \times \Delta(N)$. -/
theorem exists_isSaddlePointOn_matrixBilinearPayoff {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] (A : M → N → ℝ) :
    ∃ p : Convexity.StdSimplex ℝ M, ∃ q : Convexity.StdSimplex ℝ N,
      IsSaddlePointOn Set.univ Set.univ (matrixBilinearPayoff A) p q := by
  let X : Set (M → ℝ) := Set.range (fun p : Convexity.StdSimplex ℝ M ↦ ⇑p.weights)
  let Y : Set (N → ℝ) := Set.range (fun q : Convexity.StdSimplex ℝ N ↦ ⇑q.weights)
  have hX_comp : IsCompact X :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous
  have hY_comp : IsCompact Y :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ N).continuous
  have hcont : Continuous (Function.uncurry (ambientBilinearPayoff A)) := by
    change Continuous (fun xy : (M → ℝ) × (N → ℝ) ↦ ∑ i, ∑ j, xy.1 i * A i j * xy.2 j)
    fun_prop
  obtain ⟨x, ⟨p, rfl⟩, y, ⟨q, rfl⟩, hsaddle⟩ :=
    exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn
      (Set.range_nonempty _) hX_comp (Set.range_nonempty _) hY_comp hcont.continuousOn
      (fun y _ ↦ ambientBilinearPayoff_quasiconvexOn A (convex_range_weights M) y)
      (fun x _ ↦ ambientBilinearPayoff_quasiconcaveOn A (convex_range_weights N) x)
  exact ⟨p, q, fun p' _ q' _ ↦ hsaddle p'.weights ⟨p', rfl⟩ q'.weights ⟨q', rfl⟩⟩

/-- Pure-vertex reduction for player $0$'s best-response infimum: for any mixed column strategy
$q \in \Delta(N)$,
$\inf_{p \in \Delta(M)} \Phi_A(p, q) = \min_{i \in M} \sum_{j \in N} A_{ij} q_j$. -/
theorem sInf_matrixBilinearPayoff_eq_inf' {M N : Type*} [Fintype M] [Fintype N] [Nonempty M]
    (A : M → N → ℝ) (q : Convexity.StdSimplex ℝ N) :
    sInf ((fun p : Convexity.StdSimplex ℝ M ↦ matrixBilinearPayoff A p q) '' Set.univ) =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, A i j * q.weights j) := by
  let c : M → ℝ := fun i ↦ ∑ j, A i j * q.weights j
  have hp_eq : ∀ p : Convexity.StdSimplex ℝ M,
      matrixBilinearPayoff A p q = ∑ i, p.weights i * c i := by
    intro p
    simp only [matrixBilinearPayoff_apply, c, Finset.mul_sum, mul_assoc]
  have hp_ge : ∀ p : Convexity.StdSimplex ℝ M,
      Finset.univ.inf' Finset.univ_nonempty c ≤ matrixBilinearPayoff A p q := by
    intro p
    rw [hp_eq p]
    calc Finset.univ.inf' Finset.univ_nonempty c
        = (∑ i : M, p.weights i) * Finset.univ.inf' Finset.univ_nonempty c := by
          rw [p.total_of_fintype, one_mul]
      _ = ∑ i : M, p.weights i * Finset.univ.inf' Finset.univ_nonempty c :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ i : M, p.weights i * c i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le c (Finset.mem_univ i)) (p.weights_nonneg i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
  have hsingle : matrixBilinearPayoff A (Convexity.StdSimplex.single i₀) q =
      Finset.univ.inf' Finset.univ_nonempty c := by
    rw [matrixBilinearPayoff_single_left]
    exact hi₀.symm
  refine le_antisymm ?_ ?_
  · rw [← hsingle]
    exact csInf_le ⟨Finset.univ.inf' Finset.univ_nonempty c,
      by rintro _ ⟨p, -, rfl⟩; exact hp_ge p⟩
      ⟨Convexity.StdSimplex.single i₀, Set.mem_univ _, rfl⟩
  · refine le_csInf (Set.Nonempty.image _ Set.univ_nonempty) ?_
    rintro _ ⟨p, -, rfl⟩
    exact hp_ge p

/-- Pure-vertex reduction for player $1$'s best-response supremum: for any mixed row strategy
$p \in \Delta(M)$,
$\sup_{q \in \Delta(N)} \Phi_A(p, q) = \max_{j \in N} \sum_{i \in M} p_i A_{ij}$. -/
theorem sSup_matrixBilinearPayoff_eq_sup' {M N : Type*} [Fintype M] [Fintype N] [Nonempty N]
    (A : M → N → ℝ) (p : Convexity.StdSimplex ℝ M) :
    sSup ((fun q : Convexity.StdSimplex ℝ N ↦ matrixBilinearPayoff A p q) '' Set.univ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, p.weights i * A i j) := by
  let d : N → ℝ := fun j ↦ ∑ i, p.weights i * A i j
  have hq_eq : ∀ q : Convexity.StdSimplex ℝ N,
      matrixBilinearPayoff A p q = ∑ j, d j * q.weights j := by
    intro q
    rw [matrixBilinearPayoff_apply, Finset.sum_comm]
    simp only [d, Finset.sum_mul]
  have hq_le : ∀ q : Convexity.StdSimplex ℝ N,
      matrixBilinearPayoff A p q ≤ Finset.univ.sup' Finset.univ_nonempty d := by
    intro q
    rw [hq_eq q]
    calc ∑ j : N, d j * q.weights j
        ≤ ∑ j : N, Finset.univ.sup' Finset.univ_nonempty d * q.weights j :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' d (Finset.mem_univ j)) (q.weights_nonneg j)
      _ = Finset.univ.sup' Finset.univ_nonempty d * ∑ j : N, q.weights j :=
          (Finset.mul_sum _ _ _).symm
      _ = Finset.univ.sup' Finset.univ_nonempty d := by
          rw [q.total_of_fintype, mul_one]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hsingle : matrixBilinearPayoff A p (Convexity.StdSimplex.single j₀) =
      Finset.univ.sup' Finset.univ_nonempty d := by
    rw [matrixBilinearPayoff_single_right]
    exact hj₀.symm
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ Set.univ_nonempty) ?_
    rintro _ ⟨q, -, rfl⟩
    exact hq_le q
  · rw [← hsingle]
    exact le_csSup ⟨Finset.univ.sup' Finset.univ_nonempty d,
      by rintro _ ⟨q, -, rfl⟩; exact hq_le q⟩
      ⟨Convexity.StdSimplex.single j₀, Set.mem_univ _, rfl⟩

/-- At any mixed-strategy saddle point $(p, q) \in \Delta(M) \times \Delta(N)$ of a finite matrix
game $A : M \to N \to \mathbb{R}$, both the mixed maximin value and mixed minimax value equal
$\Phi_A(p, q)$. -/
theorem maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn {M N : Type*}
    [Fintype M] [Fintype N] {A : M → N → ℝ}
    {p : Convexity.StdSimplex ℝ M} {q : Convexity.StdSimplex ℝ N}
    (hsaddle : IsSaddlePointOn Set.univ Set.univ (matrixBilinearPayoff A) p q) :
    maximinValue Set.univ Set.univ (matrixBilinearPayoff A) = matrixBilinearPayoff A p q ∧
      matrixBilinearPayoff A p q =
        minimaxValue Set.univ Set.univ (matrixBilinearPayoff A) := by
  have hcont : Continuous (Function.uncurry (matrixBilinearPayoff A)) := by
    change Continuous (fun pq : Convexity.StdSimplex ℝ M × Convexity.StdSimplex ℝ N ↦
      ∑ i, ∑ j, pq.1.weights i * A i j * pq.2.weights j)
    fun_prop
  exact maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    isCompact_univ isCompact_univ hcont.continuousOn (Set.mem_univ p) (Set.mem_univ q) hsaddle

/-- **von Neumann's bilinear matrix minimax theorem**: every finite matrix game
$A : M \to N \to \mathbb{R}$ over nonempty finite action sets $M, N$ admits a mixed-strategy
saddle point $(p^*, q^*) \in \Delta(M) \times \Delta(N)$ satisfying
$\max_{q \in \Delta(N)} \min_{p \in \Delta(M)} \Phi_A(p, q) = \Phi_A(p^*, q^*) =
\min_{p \in \Delta(M)} \max_{q \in \Delta(N)} \Phi_A(p, q)$. -/
theorem exists_isSaddlePointOn_and_value_matrixBilinearPayoff {M N : Type*}
    [Fintype M] [Fintype N] [Nonempty M] [Nonempty N] (A : M → N → ℝ) :
    ∃ p : Convexity.StdSimplex ℝ M, ∃ q : Convexity.StdSimplex ℝ N,
      IsSaddlePointOn Set.univ Set.univ (matrixBilinearPayoff A) p q ∧
        maximinValue Set.univ Set.univ (matrixBilinearPayoff A) =
          matrixBilinearPayoff A p q ∧
        matrixBilinearPayoff A p q =
          minimaxValue Set.univ Set.univ (matrixBilinearPayoff A) := by
  obtain ⟨p, q, hsaddle⟩ := exists_isSaddlePointOn_matrixBilinearPayoff A
  exact ⟨p, q, hsaddle, maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn hsaddle⟩

/-- **von Neumann's minimax equality**: for every finite matrix game $A : M \to N \to \mathbb{R}$
on nonempty finite action sets $M, N$, the mixed maximin value and mixed minimax value over
`Convexity.StdSimplex ℝ M × Convexity.StdSimplex ℝ N` are equal. -/
theorem vonNeumann_minimax {M N : Type*} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
    (A : M → N → ℝ) :
    maximinValue Set.univ Set.univ (matrixBilinearPayoff A) =
      minimaxValue Set.univ Set.univ (matrixBilinearPayoff A) := by
  obtain ⟨_, _, _, h₁, h₂⟩ := exists_isSaddlePointOn_and_value_matrixBilinearPayoff A
  exact h₁.trans h₂

end VonNeumannMinimax

/-! ### Matching Pennies pure duality gap and mixed barycenter resolution -/

section MatchingPenniesWitness

/-- Matching Pennies kernel on `Fin 2 × Fin 2` taking value $-1$ on matching actions ($i = j$) and
$+1$ on mismatching actions ($i \ne j$), so that player $0$ (minimizing `matchingPenniesMatrix`) is
the matcher and player $1$ (maximizing `matchingPenniesMatrix`) is the mismatcher. -/
def matchingPenniesMatrix (i j : Fin 2) : ℝ :=
  if i = j then -1 else 1

/-- Definitional equality for `matchingPenniesMatrix`. -/
theorem matchingPenniesMatrix_def :
    matchingPenniesMatrix = fun (i j : Fin 2) ↦ if i = j then -1 else 1 :=
  rfl

/-- Entrywise evaluation of `matchingPenniesMatrix`. -/
@[simp, grind =]
theorem matchingPenniesMatrix_apply (i j : Fin 2) :
    matchingPenniesMatrix i j = if i = j then -1 else 1 :=
  rfl

/-- Evaluating `zeroSumPayoff matchingPenniesMatrix` at `twoPlayerProfile (x 0) (x 1)` recovers
`matchingPenniesPayoff i x` for every player `i : Fin 2` and profile `x : Fin 2 → Fin 2`. -/
theorem zeroSumPayoff_matchingPenniesMatrix_twoPlayerProfile (i : Fin 2) (x : Fin 2 → Fin 2) :
    zeroSumPayoff matchingPenniesMatrix i (twoPlayerProfile (x 0) (x 1)) =
      matchingPenniesPayoff i x := by
  fin_cases i
  · simp only [Fin.zero_eta, zeroSumPayoff_zero, twoPlayerProfile_zero, twoPlayerProfile_one,
      matchingPenniesMatrix_apply, matchingPenniesPayoff_zero]
    split_ifs <;> norm_num
  · simp only [Fin.mk_one, zeroSumPayoff_one, twoPlayerProfile_zero, twoPlayerProfile_one,
      matchingPenniesMatrix_apply, matchingPenniesPayoff_one]

/-- Evaluating `zeroSumPayoff matchingPenniesMatrix` on any dependent two-player profile
`p : ∀ j, twoPlayerSpace (Fin 2) (Fin 2) j` agrees with `matchingPenniesPayoff i ![p 0, p 1]`. -/
@[grind =]
theorem zeroSumPayoff_matchingPenniesMatrix_eq_matchingPenniesPayoff (i : Fin 2)
    (p : ∀ j, twoPlayerSpace (Fin 2) (Fin 2) j) :
    zeroSumPayoff matchingPenniesMatrix i p = matchingPenniesPayoff i ![p 0, p 1] := by
  let x : Fin 2 → Fin 2 := ![p 0, p 1]
  have hp : p = twoPlayerProfile (x 0) (x 1) := by ext j; fin_cases j <;> rfl
  nth_rw 1 [hp]
  exact zeroSumPayoff_matchingPenniesMatrix_twoPlayerProfile i x

/-- Pure-strategy maximin lower value of `matchingPenniesMatrix` on `Fin 2 × Fin 2` is $-1$. -/
theorem maximinValue_univ_matchingPenniesMatrix :
    maximinValue Set.univ Set.univ matchingPenniesMatrix = -1 := by
  have hcol : ∀ j : Fin 2,
      sInf ((fun i : Fin 2 ↦ matchingPenniesMatrix i j) '' Set.univ) = -1 := by
    intro j
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-1, ?_⟩ ⟨j, Set.mem_univ _, ?_⟩
      · rintro _ ⟨i, -, rfl⟩
        fin_cases i <;> fin_cases j <;> norm_num [matchingPenniesMatrix_apply]
      · simp
    · refine le_csInf (Set.Nonempty.image _ Set.univ_nonempty) ?_
      rintro _ ⟨i, -, rfl⟩
      fin_cases i <;> fin_cases j <;> norm_num [matchingPenniesMatrix_apply]
  rw [maximinValue_def]
  simp_rw [hcol, Set.univ_nonempty.image_const, csSup_singleton]

/-- Pure-strategy minimax upper value of `matchingPenniesMatrix` on `Fin 2 × Fin 2` is $+1$. -/
theorem minimaxValue_univ_matchingPenniesMatrix :
    minimaxValue Set.univ Set.univ matchingPenniesMatrix = 1 := by
  have hrow : ∀ i : Fin 2,
      sSup ((fun j : Fin 2 ↦ matchingPenniesMatrix i j) '' Set.univ) = 1 := by
    intro i
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.Nonempty.image _ Set.univ_nonempty) ?_
      rintro _ ⟨j, -, rfl⟩
      fin_cases i <;> fin_cases j <;> norm_num [matchingPenniesMatrix_apply]
    · refine le_csSup ⟨1, ?_⟩ ⟨i + 1, Set.mem_univ _, ?_⟩
      · rintro _ ⟨j, -, rfl⟩
        fin_cases i <;> fin_cases j <;> norm_num [matchingPenniesMatrix_apply]
      · fin_cases i <;> norm_num [matchingPenniesMatrix_apply]
  rw [minimaxValue_def]
  simp_rw [hrow, Set.univ_nonempty.image_const, csInf_singleton]

/-- **Strict pure-strategy duality gap for Matching Pennies**: on `Fin 2 × Fin 2`, the pure maximin
value $-1$ is strictly smaller than the pure minimax value $+1$. -/
theorem pure_duality_gap_matchingPenniesMatrix :
    maximinValue Set.univ Set.univ matchingPenniesMatrix = -1 ∧
      minimaxValue Set.univ Set.univ matchingPenniesMatrix = 1 ∧
      maximinValue Set.univ Set.univ matchingPenniesMatrix <
        minimaxValue Set.univ Set.univ matchingPenniesMatrix := by
  rw [maximinValue_univ_matchingPenniesMatrix, minimaxValue_univ_matchingPenniesMatrix]
  norm_num

/-- `matchingPenniesMatrix` admits no pure-strategy saddle point on `Fin 2 × Fin 2`. -/
theorem not_exists_isSaddlePointOn_univ_matchingPenniesMatrix :
    ¬ ∃ a b : Fin 2, IsSaddlePointOn Set.univ Set.univ matchingPenniesMatrix a b := by
  rintro ⟨a, b, hsaddle⟩
  have hbdd_below : ∀ j ∈ (Set.univ : Set (Fin 2)),
      BddBelow ((fun i ↦ matchingPenniesMatrix i j) '' Set.univ) :=
    fun _ _ ↦ (Set.toFinite _).bddBelow
  have hbdd_above : ∀ i ∈ (Set.univ : Set (Fin 2)),
      BddAbove ((fun j ↦ matchingPenniesMatrix i j) '' Set.univ) :=
    fun _ _ ↦ (Set.toFinite _).bddAbove
  have heq := maximinValue_eq_minimaxValue_of_isSaddlePointOn
    (Set.mem_univ a) (Set.mem_univ b) hsaddle hbdd_below hbdd_above
  exact pure_duality_gap_matchingPenniesMatrix.2.2.ne heq

/-- Against player $0$'s uniform mixed strategy `StdSimplex.barycenter`, every mixed strategy $q$ of
player $1$ yields expected payoff $0$ in `matchingPenniesMatrix`. -/
theorem matrixBilinearPayoff_matchingPenniesMatrix_barycenter_left
    (q : Convexity.StdSimplex ℝ (Fin 2)) :
    matrixBilinearPayoff matchingPenniesMatrix Convexity.StdSimplex.barycenter q = 0 := by
  simp only [matrixBilinearPayoff_apply, Fin.sum_univ_two,
    Convexity.StdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_ofNat,
    matchingPenniesMatrix_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
  linarith

/-- Against player $1$'s uniform mixed strategy `StdSimplex.barycenter`, every mixed strategy $p$ of
player $0$ yields expected payoff $0$ in `matchingPenniesMatrix`. -/
theorem matrixBilinearPayoff_matchingPenniesMatrix_barycenter_right
    (p : Convexity.StdSimplex ℝ (Fin 2)) :
    matrixBilinearPayoff matchingPenniesMatrix p Convexity.StdSimplex.barycenter = 0 := by
  simp only [matrixBilinearPayoff_apply, Fin.sum_univ_two,
    Convexity.StdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_ofNat,
    matchingPenniesMatrix_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
  linarith

/-- The uniform mixed profile `(StdSimplex.barycenter, StdSimplex.barycenter)` is a saddle point of
`matrixBilinearPayoff matchingPenniesMatrix` on `StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2)`. -/
theorem isSaddlePointOn_matchingPenniesMatrix_barycenter :
    IsSaddlePointOn Set.univ Set.univ (matrixBilinearPayoff matchingPenniesMatrix)
      Convexity.StdSimplex.barycenter Convexity.StdSimplex.barycenter := by
  intro p _ q _
  rw [matrixBilinearPayoff_matchingPenniesMatrix_barycenter_left,
    matrixBilinearPayoff_matchingPenniesMatrix_barycenter_right]

/-- The mixed maximin value of `matchingPenniesMatrix` on `StdSimplex ℝ (Fin 2)` equals $0$. -/
theorem maximinValue_matrixBilinearPayoff_matchingPenniesMatrix :
    maximinValue Set.univ Set.univ (matrixBilinearPayoff matchingPenniesMatrix) = 0 :=
  (maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn
    isSaddlePointOn_matchingPenniesMatrix_barycenter).1.trans
    (matrixBilinearPayoff_matchingPenniesMatrix_barycenter_left _)

/-- The mixed minimax value of `matchingPenniesMatrix` on `StdSimplex ℝ (Fin 2)` equals $0$. -/
theorem minimaxValue_matrixBilinearPayoff_matchingPenniesMatrix :
    minimaxValue Set.univ Set.univ (matrixBilinearPayoff matchingPenniesMatrix) = 0 := by
  rw [← vonNeumann_minimax, maximinValue_matrixBilinearPayoff_matchingPenniesMatrix]

/-- Nontrivial separation witness exhibiting a finite matrix game on nontrivial action spaces whose
pure maximin and minimax values have a strict gap (hence no pure saddle point), while its mixed
extension on `StdSimplex` has common value $0$ attained at `(barycenter, barycenter)`. -/
theorem exists_nontrivial_pure_duality_gap_and_mixed_saddlePoint :
    ∃ (n : ℕ) (_ : NeZero n) (A : Fin n → Fin n → ℝ),
      Nontrivial (Fin n) ∧
      maximinValue Set.univ Set.univ A < minimaxValue Set.univ Set.univ A ∧
      (¬ ∃ i j : Fin n, IsSaddlePointOn Set.univ Set.univ A i j) ∧
      IsSaddlePointOn Set.univ Set.univ (matrixBilinearPayoff A)
        Convexity.StdSimplex.barycenter Convexity.StdSimplex.barycenter ∧
      maximinValue Set.univ Set.univ (matrixBilinearPayoff A) = 0 ∧
      minimaxValue Set.univ Set.univ (matrixBilinearPayoff A) = 0 :=
  ⟨2, inferInstance, matchingPenniesMatrix, inferInstance,
    pure_duality_gap_matchingPenniesMatrix.2.2,
    not_exists_isSaddlePointOn_univ_matchingPenniesMatrix,
    isSaddlePointOn_matchingPenniesMatrix_barycenter,
    maximinValue_matrixBilinearPayoff_matchingPenniesMatrix,
    minimaxValue_matrixBilinearPayoff_matchingPenniesMatrix⟩

/-- Nontrivial positive witness for `IsSaddlePointOn` on a nontrivial standard simplex. -/
theorem exists_nontrivial_isSaddlePointOn :
    ∃ (E₁ E₂ : Type) (X : Set E₁) (Y : Set E₂) (f : E₁ → E₂ → ℝ) (a : E₁) (b : E₂),
      Nontrivial E₁ ∧ Nontrivial E₂ ∧ a ∈ X ∧ b ∈ Y ∧ IsSaddlePointOn X Y f a b :=
  ⟨Convexity.StdSimplex ℝ (Fin 2), Convexity.StdSimplex ℝ (Fin 2), Set.univ, Set.univ,
    matrixBilinearPayoff matchingPenniesMatrix,
    Convexity.StdSimplex.barycenter, Convexity.StdSimplex.barycenter,
    inferInstance, inferInstance, Set.mem_univ _, Set.mem_univ _,
    isSaddlePointOn_matchingPenniesMatrix_barycenter⟩

/-- Nontrivial negative witness for `IsSaddlePointOn` on a nontrivial pure action space. -/
theorem exists_nontrivial_not_isSaddlePointOn :
    ∃ (E₁ E₂ : Type) (X : Set E₁) (Y : Set E₂) (f : E₁ → E₂ → ℝ) (a : E₁) (b : E₂),
      Nontrivial E₁ ∧ Nontrivial E₂ ∧ a ∈ X ∧ b ∈ Y ∧ ¬ IsSaddlePointOn X Y f a b :=
  ⟨Fin 2, Fin 2, Set.univ, Set.univ, matchingPenniesMatrix, 0, 0,
    inferInstance, inferInstance, Set.mem_univ _, Set.mem_univ _,
    fun h ↦ not_exists_isSaddlePointOn_univ_matchingPenniesMatrix ⟨0, 0, h⟩⟩

end MatchingPenniesWitness

end GameTheory

end
