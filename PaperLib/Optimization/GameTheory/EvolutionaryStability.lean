module

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.SymmetricGame
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Evolutionary Stability, Multiplayer Invasion Hierarchies, and Replicator Vector Fields

This module develops Maynard Smith pairwise evolutionarily stable strategies, Broom–Cannings–Vickers
multiplayer evolutionarily stable strategies and invasion levels, continuous-time matrix replicator
vector fields and rest points, and positive definiteness of constant-plus-diagonal matrices:

- **Maynard Smith pairwise evolutionarily stable strategies**: pairwise evolutionary stability
  against a mutant (`IsEvolutionarilyStableAgainst`), constrained and unconstrained pairwise ESS
  (`IsEvolutionarilyStableOn`, `IsEvolutionarilyStable`), symmetric two-player embedding
  (`twoPlayerSymmGame`, `isPermInvariant_twoPlayerSymmGame`,
  `IsEvolutionarilyStableOn.payoff_le`,
  `IsEvolutionarilyStableOn.isNashEquilibriumOn_twoPlayerSymmGame`), strict Nash sufficiency
  (`isEvolutionarilyStableOn_of_payoff_lt`), off-diagonal invasion uniqueness
  (`eq_of_isEvolutionarilyStableOn_of_lt_diag`), and existence and uniqueness under indifference
  (`isEvolutionarilyStableOn_of_payoff_eq_of_lt_diag`,
  `isEvolutionarilyStableOn_iff_eq_of_indifferent`,
  `existsUnique_isEvolutionarilyStableOn_of_indifferent`).
- **Broom–Cannings–Vickers multiplayer evolutionarily stable strategies**: the $(n - j, j)$ mutant
  opponent profile (`mutantOpponentProfile`) with slot-count formulas (`card_filter_lt_sub_fin`,
  `card_filter_not_lt_sub_fin`, `card_filter_mutantOpponentProfile_eq_left`,
  `card_filter_mutantOpponentProfile_eq_right`), opponent-permutation invariance
  (`IsOpponentPermInvariant`, `IsOpponentPermInvariant.payoff_ite_mem_eq_mutantOpponentProfile`),
  multiplayer ESS and exact invasion level $J$ (`IsMultiplayerESSAgainst`, `IsMultiplayerESSOn`,
  `IsMultiplayerESS`, `IsMultiplayerESSAtLevelOn`), level uniqueness and zero-mutant Nash necessity
  (`IsMultiplayerESSAtLevelOn.isMultiplayerESSOn`, `IsMultiplayerESSAtLevelOn.level_unique`,
  `IsMultiplayerESSOn.payoff_le_zero`), two-player equivalence
  (`isMultiplayerESSOn_one_iff_isEvolutionarilyStableOn`), level-$\le 1$ criteria
  (`isMultiplayerESSOn_of_level_le_one`, `isMultiplayerESSAtLevelOn_one_of_indifferent_witness`),
  and uniqueness from symmetric-Nash uniqueness (`eq_of_isMultiplayerESSOn_of_unique_symm_nash`,
  `existsUnique_isMultiplayerESSOn_of_unique_symm_nash`).
- **Continuous-time matrix replicator vector field**: excess fitness (`replicatorPayoffDiff`),
  replicator vector field (`replicatorVecField`), tangent-space mass conservation
  (`sum_replicatorVecField`, `sum_replicatorVecField_of_sum_eq_one`), replicator rest points
  (`IsReplicatorEquilibrium`, `isReplicatorEquilibrium_iff`, `isReplicatorEquilibrium_single`,
  `isReplicatorEquilibrium_of_const_mulVec`), and simplex Nash / pairwise ESS bridges
  (`isReplicatorEquilibrium_of_simplex_nash`,
  `isReplicatorEquilibrium_of_isEvolutionarilyStableOn`).
- **Positive definiteness of constant-plus-positive-diagonal matrices**: `constAddDiagMatrix C ε`,
  Hermitianness (`isSymm_constAddDiagMatrix`, `isHermitian_constAddDiagMatrix`), quadratic-form
  identity $x^{\mathsf{T}} H x = C (\sum_i x_i)^2 + \sum_i \varepsilon_i x_i^2$
  (`dotProduct_constAddDiagMatrix_mulVec`), positive definiteness (`posDef_constAddDiagMatrix`,
  `posDef_constAddDiagMatrix_of_nonneg`), and sharpness
  (`not_posDef_constAddDiagMatrix_of_two_zeros`).
- **Concrete two-action anti-coordination witnesses**: `antiCoordinationMatrix`, unique pairwise and
  level-$1$ multiplayer ESS at $(1/2, 1/2)$ on `simplexSet (Fin 2)`, pure vertex rest points that
  are not ESS, and interior non-equilibrium $(1/4, 3/4)$.

## Main declarations

- `GameTheory.IsEvolutionarilyStableAgainst`, `GameTheory.IsEvolutionarilyStableOn`,
  `GameTheory.IsEvolutionarilyStable`, `GameTheory.twoPlayerSymmGame`,
  `GameTheory.eq_of_isEvolutionarilyStableOn_of_lt_diag`,
  `GameTheory.existsUnique_isEvolutionarilyStableOn_of_indifferent`: Maynard Smith pairwise ESS,
  symmetric two-player Nash bridge, and off-diagonal invasion uniqueness.
- `GameTheory.mutantOpponentProfile`, `GameTheory.IsOpponentPermInvariant`,
  `GameTheory.IsMultiplayerESSAgainst`, `GameTheory.IsMultiplayerESSOn`,
  `GameTheory.IsMultiplayerESS`, `GameTheory.IsMultiplayerESSAtLevelOn`,
  `GameTheory.IsOpponentPermInvariant.payoff_ite_mem_eq_mutantOpponentProfile`,
  `GameTheory.IsMultiplayerESSAtLevelOn.level_unique`,
  `GameTheory.isMultiplayerESSOn_one_iff_isEvolutionarilyStableOn`,
  `GameTheory.eq_of_isMultiplayerESSOn_of_unique_symm_nash`: multiplayer ESS, opponent-slot
  invariance, level uniqueness, two-player equivalence, and symmetric-Nash uniqueness.
- `GameTheory.replicatorPayoffDiff`, `GameTheory.replicatorVecField`,
  `GameTheory.IsReplicatorEquilibrium`, `GameTheory.sum_replicatorVecField_of_sum_eq_one`,
  `GameTheory.isReplicatorEquilibrium_iff`, `GameTheory.isReplicatorEquilibrium_single`,
  `GameTheory.isReplicatorEquilibrium_of_const_mulVec`,
  `GameTheory.isReplicatorEquilibrium_of_isEvolutionarilyStableOn`: continuous-time matrix
  replicator vector field, mass conservation, rest-point characterizations, and ESS bridge.
- `GameTheory.constAddDiagMatrix`, `GameTheory.dotProduct_constAddDiagMatrix_mulVec`,
  `GameTheory.posDef_constAddDiagMatrix_of_nonneg`, `GameTheory.posDef_constAddDiagMatrix`,
  `GameTheory.not_posDef_constAddDiagMatrix_of_two_zeros`: constant-plus-diagonal positive
  definiteness and sharpness.
- `GameTheory.antiCoordinationMatrix`, `GameTheory.simplexSet`,
  `GameTheory.isEvolutionarilyStableOn_antiCoordination_iff`,
  `GameTheory.isMultiplayerESSAtLevelOn_one_antiCoordination_uniform`,
  `GameTheory.not_isReplicatorEquilibrium_antiCoordination_quarter`: concrete `Fin 2` witnesses.

## References

* Hana Krakovská, Rudolf Hanel, Mark Broom, *Fairness in Multi-Proposer-Multi-Responder
  Ultimatum Game*, arXiv:2408.02410 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GameTheory

/-! ### 1. Maynard Smith pairwise evolutionarily stable strategies -/

section PairwiseESS

variable {α : Type*}

/-- Canonical two-player symmetric strategic-form game on `Fin 2` associated to a focal-opponent
payoff $\pi : \alpha \to \alpha \to \mathbb{R}$, assigning $\pi(z_0, z_1)$ to player $0$ and
$\pi(z_1, z_0)$ to player $1$. -/
def twoPlayerSymmGame (π : α → α → ℝ) : Fin 2 → (Fin 2 → α) → ℝ :=
  fun i z ↦ if i = 0 then π (z 0) (z 1) else π (z 1) (z 0)

/-- Definitional equality for `twoPlayerSymmGame`. -/
theorem twoPlayerSymmGame_def (π : α → α → ℝ) (i : Fin 2) (z : Fin 2 → α) :
    twoPlayerSymmGame π i z = if i = 0 then π (z 0) (z 1) else π (z 1) (z 0) := rfl

/-- Evaluation of `twoPlayerSymmGame` for player `0`. -/
@[simp, grind =]
theorem twoPlayerSymmGame_zero (π : α → α → ℝ) (z : Fin 2 → α) :
    twoPlayerSymmGame π 0 z = π (z 0) (z 1) := rfl

/-- Evaluation of `twoPlayerSymmGame` for player `1`. -/
@[simp, grind =]
theorem twoPlayerSymmGame_one (π : α → α → ℝ) (z : Fin 2 → α) :
    twoPlayerSymmGame π 1 z = π (z 1) (z 0) := rfl

/-- `twoPlayerSymmGame π` is permutation-invariant on `Fin 2`. -/
theorem isPermInvariant_twoPlayerSymmGame (π : α → α → ℝ) :
    IsPermInvariant (twoPlayerSymmGame π) := by
  intro σ i z
  have h01 : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  rw [twoPlayerSymmGame_def, twoPlayerSymmGame_def]
  simp only [permuteProfile_apply]
  fin_cases i
  · have hi0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    rw [hi0]
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1
    · exact absurd (h0.trans h1.symm) h01
    · rw [h0, h1]
    · rw [h0, h1]; simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
    · exact absurd (h0.trans h1.symm) h01
  · have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    rw [hi1]
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1
    · exact absurd (h0.trans h1.symm) h01
    · rw [h0, h1]
    · rw [h0, h1]; simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
    · exact absurd (h0.trans h1.symm) h01

/-- A constant profile `(x, x)` is a constrained Nash equilibrium of `twoPlayerSymmGame π` on
`S × S` if and only if $x \in S$ and $\pi(y, x) \le \pi(x, x)$ for all $y \in S$. -/
theorem isNashEquilibriumOn_const_twoPlayerSymmGame_iff {S : Set α} (π : α → α → ℝ) (x : α) :
    IsNashEquilibriumOn (fun _ ↦ S) (twoPlayerSymmGame π) (fun _ ↦ x) ↔
      x ∈ S ∧ ∀ y ∈ S, π y x ≤ π x x := by
  rw [isNashEquilibriumOn_const_iff_of_isPermInvariant (isPermInvariant_twoPlayerSymmGame π) 0 x]
  simp only [twoPlayerSymmGame_zero, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]

/-- A constant profile `(x, x)` is an unconstrained Nash equilibrium of `twoPlayerSymmGame π` if
and only if $\pi(y, x) \le \pi(x, x)$ for all $y : \alpha$. -/
theorem isNashEquilibrium_const_twoPlayerSymmGame_iff (π : α → α → ℝ) (x : α) :
    IsNashEquilibrium (twoPlayerSymmGame π) (fun _ ↦ x) ↔ ∀ y : α, π y x ≤ π x x := by
  simpa only [isNashEquilibriumOn_univ_iff, Set.mem_univ, true_and, forall_const] using
    isNashEquilibriumOn_const_twoPlayerSymmGame_iff (S := Set.univ) π x

/-- Maynard Smith pairwise evolutionary stability of an incumbent strategy $x$ against a mutant
strategy $y$ under focal-opponent payoff $\pi$: either $\pi(y, x) < \pi(x, x)$, or
$\pi(y, x) = \pi(x, x)$ and $\pi(y, y) < \pi(x, y)$. -/
def IsEvolutionarilyStableAgainst (π : α → α → ℝ) (x y : α) : Prop :=
  π y x < π x x ∨ (π y x = π x x ∧ π y y < π x y)

/-- Definitional equality for `IsEvolutionarilyStableAgainst`. -/
theorem isEvolutionarilyStableAgainst_def (π : α → α → ℝ) (x y : α) :
    IsEvolutionarilyStableAgainst π x y =
      (π y x < π x x ∨ (π y x = π x x ∧ π y y < π x y)) := rfl

/-- Logical characterization of `IsEvolutionarilyStableAgainst`. -/
@[simp, grind =]
theorem isEvolutionarilyStableAgainst_iff {π : α → α → ℝ} {x y : α} :
    IsEvolutionarilyStableAgainst π x y ↔
      π y x < π x x ∨ (π y x = π x x ∧ π y y < π x y) := Iff.rfl

/-- Pairwise evolutionary stability of $x$ against $y$ implies $\pi(y, x) \le \pi(x, x)$. -/
theorem IsEvolutionarilyStableAgainst.payoff_le {π : α → α → ℝ} {x y : α}
    (h : IsEvolutionarilyStableAgainst π x y) : π y x ≤ π x x :=
  h.elim le_of_lt fun h2 ↦ h2.1.le

/-- Strategy $x$ is a **constrained pairwise evolutionarily stable strategy** (ESS) on feasible
strategy set $S \subseteq \alpha$ under payoff $\pi$ if $x \in S$ and $x$ is evolutionarily stable
against every $y \in S$ with $y \ne x$. -/
def IsEvolutionarilyStableOn (S : Set α) (π : α → α → ℝ) (x : α) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, y ≠ x → IsEvolutionarilyStableAgainst π x y

/-- Definitional equality for `IsEvolutionarilyStableOn`. -/
theorem isEvolutionarilyStableOn_def (S : Set α) (π : α → α → ℝ) (x : α) :
    IsEvolutionarilyStableOn S π x =
      (x ∈ S ∧ ∀ y ∈ S, y ≠ x → IsEvolutionarilyStableAgainst π x y) := rfl

/-- Logical characterization of `IsEvolutionarilyStableOn`. -/
theorem isEvolutionarilyStableOn_iff {S : Set α} {π : α → α → ℝ} {x : α} :
    IsEvolutionarilyStableOn S π x ↔
      x ∈ S ∧ ∀ y ∈ S, y ≠ x → IsEvolutionarilyStableAgainst π x y := Iff.rfl

/-- A constrained pairwise ESS on $S$ belongs to $S$. -/
theorem IsEvolutionarilyStableOn.mem {S : Set α} {π : α → α → ℝ} {x : α}
    (h : IsEvolutionarilyStableOn S π x) : x ∈ S := h.1

/-- A constrained pairwise ESS on $S$ is evolutionarily stable against every $y \in S \setminus
\{x\}$. -/
theorem IsEvolutionarilyStableOn.against {S : Set α} {π : α → α → ℝ} {x y : α}
    (h : IsEvolutionarilyStableOn S π x) (hy : y ∈ S) (hne : y ≠ x) :
    IsEvolutionarilyStableAgainst π x y := h.2 y hy hne

/-- Strategy $x$ is an **unconstrained pairwise evolutionarily stable strategy** under payoff $\pi$
if $x$ is evolutionarily stable against every $y \ne x$ in $\alpha$. -/
def IsEvolutionarilyStable (π : α → α → ℝ) (x : α) : Prop :=
  ∀ y : α, y ≠ x → IsEvolutionarilyStableAgainst π x y

/-- Definitional equality for `IsEvolutionarilyStable`. -/
theorem isEvolutionarilyStable_def (π : α → α → ℝ) (x : α) :
    IsEvolutionarilyStable π x = (∀ y : α, y ≠ x → IsEvolutionarilyStableAgainst π x y) := rfl

/-- Logical characterization of `IsEvolutionarilyStable`. -/
theorem isEvolutionarilyStable_iff {π : α → α → ℝ} {x : α} :
    IsEvolutionarilyStable π x ↔ ∀ y : α, y ≠ x → IsEvolutionarilyStableAgainst π x y := Iff.rfl

/-- Constrained pairwise ESS on `Set.univ` coincides with `IsEvolutionarilyStable`. -/
@[simp]
theorem isEvolutionarilyStableOn_univ_iff {π : α → α → ℝ} {x : α} :
    IsEvolutionarilyStableOn Set.univ π x ↔ IsEvolutionarilyStable π x := by
  simp only [isEvolutionarilyStableOn_iff, Set.mem_univ, true_and, forall_const,
    isEvolutionarilyStable_iff]

/-- Every constrained pairwise ESS $x$ on $S$ satisfies $\pi(y, x) \le \pi(x, x)$ for all
$y \in S$. -/
theorem IsEvolutionarilyStableOn.payoff_le {S : Set α} {π : α → α → ℝ} {x : α}
    (h : IsEvolutionarilyStableOn S π x) {y : α} (hy : y ∈ S) : π y x ≤ π x x := by
  by_cases hyx : y = x
  · subst hyx; exact le_rfl
  · exact (h.against hy hyx).payoff_le

/-- Every unconstrained pairwise ESS $x$ satisfies $\pi(y, x) \le \pi(x, x)$ for all $y : \alpha$.
-/
theorem IsEvolutionarilyStable.payoff_le {π : α → α → ℝ} {x : α}
    (h : IsEvolutionarilyStable π x) (y : α) : π y x ≤ π x x :=
  (isEvolutionarilyStableOn_univ_iff.mpr h).payoff_le (Set.mem_univ y)

/-- Bridge from constrained pairwise ESS to constrained symmetric two-player Nash equilibrium. -/
theorem IsEvolutionarilyStableOn.isNashEquilibriumOn_twoPlayerSymmGame {S : Set α}
    {π : α → α → ℝ} {x : α} (h : IsEvolutionarilyStableOn S π x) :
    IsNashEquilibriumOn (fun _ ↦ S) (twoPlayerSymmGame π) (fun _ ↦ x) :=
  (isNashEquilibriumOn_const_twoPlayerSymmGame_iff π x).mpr ⟨h.mem, fun _ hy ↦ h.payoff_le hy⟩

/-- Bridge from unconstrained pairwise ESS to symmetric two-player Nash equilibrium. -/
theorem IsEvolutionarilyStable.isNashEquilibrium_twoPlayerSymmGame {π : α → α → ℝ} {x : α}
    (h : IsEvolutionarilyStable π x) :
    IsNashEquilibrium (twoPlayerSymmGame π) (fun _ ↦ x) :=
  (isNashEquilibrium_const_twoPlayerSymmGame_iff π x).mpr h.payoff_le

/-- Every strict symmetric Nash equilibrium on $S$ is a constrained pairwise ESS on $S$. -/
theorem isEvolutionarilyStableOn_of_payoff_lt {S : Set α} {π : α → α → ℝ} {x : α}
    (hx : x ∈ S) (hlt : ∀ y ∈ S, y ≠ x → π y x < π x x) :
    IsEvolutionarilyStableOn S π x :=
  ⟨hx, fun y hy hne ↦ Or.inl (hlt y hy hne)⟩

/-- **General off-diagonal invasion uniqueness**: if $x \in S$ strictly outperforms every other
strategy $z \in S \setminus \{x\}$ against $z$ itself ($\pi(z, z) < \pi(x, z)$), then no strategy
other than $x$ can be a constrained pairwise ESS on $S$. -/
theorem eq_of_isEvolutionarilyStableOn_of_lt_diag {S : Set α} {π : α → α → ℝ} {x z : α}
    (hx : x ∈ S) (hdiag : ∀ w ∈ S, w ≠ x → π w w < π x w)
    (hz : IsEvolutionarilyStableOn S π z) : z = x := by
  by_contra hzx
  exact (hdiag z hz.mem hzx).not_ge (hz.payoff_le hx)

/-- If $x \in S$ satisfies $\pi(y, x) = \pi(x, x)$ on $S$ and $\pi(y, y) < \pi(x, y)$ on
$S \setminus \{x\}$, then $x$ is a constrained pairwise ESS on $S$. -/
theorem isEvolutionarilyStableOn_of_payoff_eq_of_lt_diag {S : Set α} {π : α → α → ℝ} {x : α}
    (hx : x ∈ S) (heq : ∀ y ∈ S, π y x = π x x) (hdiag : ∀ y ∈ S, y ≠ x → π y y < π x y) :
    IsEvolutionarilyStableOn S π x :=
  ⟨hx, fun y hy hne ↦ Or.inr ⟨heq y hy, hdiag y hy hne⟩⟩

/-- Alias of `eq_of_isEvolutionarilyStableOn_of_lt_diag`: if $x \in S$ strictly outperforms every
$y \in S \setminus \{x\}$ against $y$ itself ($\pi(y, y) < \pi(x, y)$), then any constrained
pairwise ESS $z$ on $S$ equals $x$. -/
theorem eq_of_isEvolutionarilyStableOn_of_payoff_eq {S : Set α} {π : α → α → ℝ} {x z : α}
    (hx : x ∈ S) (hdiag : ∀ y ∈ S, y ≠ x → π y y < π x y)
    (hz : IsEvolutionarilyStableOn S π z) : z = x :=
  eq_of_isEvolutionarilyStableOn_of_lt_diag hx hdiag hz

/-- Exact characterization `IsEvolutionarilyStableOn S π z ↔ z = x` when $x \in S$ satisfies total
indifference $\pi(y, x) = \pi(x, x)$ on $S$ and $\pi(y, y) < \pi(x, y)$ on $S \setminus \{x\}$. -/
theorem isEvolutionarilyStableOn_iff_eq_of_indifferent {S : Set α} {π : α → α → ℝ} {x z : α}
    (hx : x ∈ S) (heq : ∀ y ∈ S, π y x = π x x) (hdiag : ∀ y ∈ S, y ≠ x → π y y < π x y) :
    IsEvolutionarilyStableOn S π z ↔ z = x :=
  ⟨eq_of_isEvolutionarilyStableOn_of_lt_diag hx hdiag,
    fun h ↦ h ▸ isEvolutionarilyStableOn_of_payoff_eq_of_lt_diag hx heq hdiag⟩

/-- Existence and uniqueness of a constrained pairwise ESS on $S$ under total indifference against
$x$ and strict off-diagonal invasion advantage $\pi(y, y) < \pi(x, y)$. -/
theorem existsUnique_isEvolutionarilyStableOn_of_indifferent {S : Set α} {π : α → α → ℝ} {x : α}
    (hx : x ∈ S) (heq : ∀ y ∈ S, π y x = π x x) (hdiag : ∀ y ∈ S, y ≠ x → π y y < π x y) :
    ∃! z, IsEvolutionarilyStableOn S π z :=
  ⟨x, isEvolutionarilyStableOn_of_payoff_eq_of_lt_diag hx heq hdiag,
    fun _ hz ↦ eq_of_isEvolutionarilyStableOn_of_lt_diag hx hdiag hz⟩

end PairwiseESS

/-! ### 2. Broom–Cannings–Vickers multiplayer evolutionarily stable strategies -/

section MultiplayerESS

variable {α : Type*}

/-- Canonical $(n - j, j)$ mutant opponent profile on `Fin n` for an $(n + 1)$-player game: the
first $n - j$ opponent slots play incumbent $A$ and the remaining slots play mutant $Y$. -/
def mutantOpponentProfile (n j : ℕ) (A Y : α) : Fin n → α :=
  fun k ↦ if k.val < n - j then A else Y

/-- Definitional equality for `mutantOpponentProfile`. -/
theorem mutantOpponentProfile_def (n j : ℕ) (A Y : α) :
    mutantOpponentProfile n j A Y = fun k ↦ if k.val < n - j then A else Y := rfl

/-- Coordinatewise evaluation of `mutantOpponentProfile`. -/
@[simp, grind =]
theorem mutantOpponentProfile_apply (n j : ℕ) (A Y : α) (k : Fin n) :
    mutantOpponentProfile n j A Y k = if k.val < n - j then A else Y := rfl

/-- At $j = 0$ mutants, all $n$ opponents in `mutantOpponentProfile` play the incumbent $A$. -/
@[simp]
theorem mutantOpponentProfile_zero (n : ℕ) (A Y : α) :
    mutantOpponentProfile n 0 A Y = fun _ ↦ A := by
  funext k; simp only [mutantOpponentProfile_apply, Nat.sub_zero, k.isLt, ↓reduceIte]

/-- Whenever $n \le j$, all $n$ opponents in `mutantOpponentProfile` play the mutant $Y$. -/
theorem mutantOpponentProfile_of_le {n j : ℕ} (hnj : n ≤ j) (A Y : α) :
    mutantOpponentProfile n j A Y = fun _ ↦ Y := by
  funext k
  simp only [mutantOpponentProfile_apply, Nat.sub_eq_zero_of_le hnj, Nat.not_lt_zero, ↓reduceIte]

/-- At $j = n$ mutants, all $n$ opponents in `mutantOpponentProfile` play the mutant $Y$. -/
@[simp]
theorem mutantOpponentProfile_self (n : ℕ) (A Y : α) :
    mutantOpponentProfile n n A Y = fun _ ↦ Y :=
  mutantOpponentProfile_of_le le_rfl A Y

/-- Specialization of `mutantOpponentProfile` to $n = 1, j = 0$. -/
theorem mutantOpponentProfile_one_zero (A Y : α) :
    mutantOpponentProfile 1 0 A Y = fun _ ↦ A := mutantOpponentProfile_zero 1 A Y

/-- Specialization of `mutantOpponentProfile` to $n = 1, j = 1$. -/
theorem mutantOpponentProfile_one_one (A Y : α) :
    mutantOpponentProfile 1 1 A Y = fun _ ↦ Y := mutantOpponentProfile_self 1 A Y

/-- For any $n, j \in \mathbb{N}$, the number of indices $k \in \mathrm{Fin}\,n$ satisfying
$k < n - j$ equals $n - j$. -/
theorem card_filter_lt_sub_fin (n j : ℕ) :
    (Finset.univ.filter fun k : Fin n ↦ k.val < n - j).card = n - j := by
  let f : Fin (n - j) ↪ Fin n :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n j)⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hset : (Finset.univ.filter fun k : Fin n ↦ k.val < n - j) = Finset.univ.map f := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For $j \le n$, the number of indices $k \in \mathrm{Fin}\,n$ satisfying $\neg (k < n - j)$
equals $j$. -/
theorem card_filter_not_lt_sub_fin {n j : ℕ} (hj : j ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ ¬ k.val < n - j).card = j := by
  have hcompl : (Finset.univ.filter fun k : Fin n ↦ ¬ k.val < n - j) =
      (Finset.univ.filter fun k : Fin n ↦ k.val < n - j)ᶜ := by ext k; simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin, card_filter_lt_sub_fin n j]
  omega

/-- For $Y \ne A$, exactly $n - j$ opponent slots in `mutantOpponentProfile n j A Y` play $A$. -/
theorem card_filter_mutantOpponentProfile_eq_left [DecidableEq α] {n j : ℕ}
    {A Y : α} (hne : Y ≠ A) :
    (Finset.univ.filter fun k : Fin n ↦ mutantOpponentProfile n j A Y k = A).card = n - j := by
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ mutantOpponentProfile n j A Y k = A) =
      Finset.univ.filter fun k : Fin n ↦ k.val < n - j := by
    ext k
    rw [Finset.mem_filter, Finset.mem_filter, mutantOpponentProfile_apply]
    by_cases hk : k.val < n - j
    · simp only [Finset.mem_univ, true_and, hk, ↓reduceIte]
    · simp only [Finset.mem_univ, true_and, hk, ↓reduceIte, hne]
  rw [hfilt]
  exact card_filter_lt_sub_fin n j

/-- For $j \le n$ and $Y \ne A$, exactly $j$ opponent slots in `mutantOpponentProfile n j A Y`
play $Y$. -/
theorem card_filter_mutantOpponentProfile_eq_right [DecidableEq α] {n j : ℕ} (hj : j ≤ n)
    {A Y : α} (hne : Y ≠ A) :
    (Finset.univ.filter fun k : Fin n ↦ mutantOpponentProfile n j A Y k = Y).card = j := by
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ mutantOpponentProfile n j A Y k = Y) =
      Finset.univ.filter fun k : Fin n ↦ ¬ k.val < n - j := by
    ext k
    rw [Finset.mem_filter, Finset.mem_filter, mutantOpponentProfile_apply]
    by_cases hk : k.val < n - j
    · simp only [Finset.mem_univ, true_and, hk, ↓reduceIte, hne.symm, not_true_eq_false]
    · simp only [Finset.mem_univ, true_and, hk, ↓reduceIte, not_false_eq_true]
  rw [hfilt]
  exact card_filter_not_lt_sub_fin hj

/-- An $(n + 1)$-player focal-opponent payoff $u : \alpha \to (\mathrm{Fin}\,n \to \alpha) \to
\mathbb{R}$ is **opponent-permutation invariant** if permuting opponent slots by any
$\sigma \in \mathrm{Sym}(\mathrm{Fin}\,n)$ leaves the focal player's payoff unchanged. -/
def IsOpponentPermInvariant {n : ℕ} (u : α → (Fin n → α) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : α) (opp : Fin n → α), u x (opp ∘ σ) = u x opp

/-- Definitional equality for `IsOpponentPermInvariant`. -/
theorem isOpponentPermInvariant_def {n : ℕ} (u : α → (Fin n → α) → ℝ) :
    IsOpponentPermInvariant u =
      (∀ (σ : Equiv.Perm (Fin n)) (x : α) (opp : Fin n → α), u x (opp ∘ σ) = u x opp) := rfl

/-- Logical characterization of `IsOpponentPermInvariant`. -/
theorem isOpponentPermInvariant_iff {n : ℕ} {u : α → (Fin n → α) → ℝ} :
    IsOpponentPermInvariant u ↔
      ∀ (σ : Equiv.Perm (Fin n)) (x : α) (opp : Fin n → α), u x (opp ∘ σ) = u x opp := Iff.rfl

/-- Direct application of `IsOpponentPermInvariant`. -/
theorem IsOpponentPermInvariant.apply {n : ℕ} {u : α → (Fin n → α) → ℝ}
    (hu : IsOpponentPermInvariant u) (σ : Equiv.Perm (Fin n)) (x : α) (opp : Fin n → α) :
    u x (opp ∘ σ) = u x opp := hu σ x opp

/-- **Opponent-ordering independence**: if $u$ is opponent-permutation invariant, then for any
subset $I \subseteq \mathrm{Fin}\,n$ of cardinality $j$, placing $Y$ on $I$ and $A$ outside $I$
yields the exact same payoff as `mutantOpponentProfile n j A Y`. -/
theorem IsOpponentPermInvariant.payoff_ite_mem_eq_mutantOpponentProfile {n : ℕ}
    {u : α → (Fin n → α) → ℝ} (hu : IsOpponentPermInvariant u) (I : Finset (Fin n))
    {j : ℕ} (hcard : I.card = j) (x A Y : α) :
    u x (fun k ↦ if k ∈ I then Y else A) = u x (mutantOpponentProfile n j A Y) := by
  have hj : j ≤ n := hcard ▸ (by simpa only [Fintype.card_fin] using I.card_le_univ)
  let J₀ : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ ¬ k.val < n - j
  have hJ₀_card : J₀.card = j := card_filter_not_lt_sub_fin hj
  have h_eq1 : Fintype.card {k : Fin n // k ∈ J₀} = Fintype.card {k : Fin n // k ∈ I} := by
    simp only [Fintype.card_coe, hJ₀_card, hcard]
  have h_eq0 : Fintype.card {k : Fin n // ¬ k ∈ J₀} = Fintype.card {k : Fin n // ¬ k ∈ I} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hJ₀_card, hcard]
  let e1 : {k : Fin n // k ∈ J₀} ≃ {k : Fin n // k ∈ I} := Fintype.equivOfCardEq h_eq1
  let e0 : {k : Fin n // ¬ k ∈ J₀} ≃ {k : Fin n // ¬ k ∈ I} := Fintype.equivOfCardEq h_eq0
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (fun k : Fin n ↦ k ∈ J₀)).symm.trans
      ((Equiv.sumCongr e1 e0).trans (Equiv.sumCompl (fun k : Fin n ↦ k ∈ I)))
  have hcomp : ((fun k : Fin n ↦ if k ∈ I then Y else A) ∘ σ) = mutantOpponentProfile n j A Y := by
    funext k
    simp only [Function.comp_apply, mutantOpponentProfile_apply]
    by_cases hk : k.val < n - j
    · have hkJ : ¬ k ∈ J₀ := by
        simp only [J₀, Finset.mem_filter, Finset.mem_univ, true_and, not_not]; exact hk
      have hσk : σ k = (e0 ⟨k, hkJ⟩).val := by simp [σ, Equiv.sumCompl_symm_apply_of_neg hkJ]
      simp only [hk, ↓reduceIte, hσk ▸ (e0 ⟨k, hkJ⟩).property]
    · have hkJ : k ∈ J₀ := by
        simp only [J₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk
      have hσk : σ k = (e1 ⟨k, hkJ⟩).val := by simp [σ, Equiv.sumCompl_symm_apply_of_pos hkJ]
      simp only [hk, ↓reduceIte, hσk ▸ (e1 ⟨k, hkJ⟩).property]
  rw [← hcomp, hu.apply]

/-- Two-value opponent-profile invariance: if $u$ is opponent-permutation invariant and every
opponent in `opp` plays either $A$ or $Y$, then $u(x; \mathrm{opp})$ equals $u$ evaluated at
`mutantOpponentProfile` with $j = |\{k \mid \mathrm{opp}_k = Y\}|$ mutant slots. -/
theorem IsOpponentPermInvariant.payoff_eq_mutantOpponentProfile_of_two_values [DecidableEq α]
    {n : ℕ} {u : α → (Fin n → α) → ℝ} (hu : IsOpponentPermInvariant u) {opp : Fin n → α}
    {A Y : α} (hval : ∀ k, opp k = A ∨ opp k = Y) (x : α) :
    u x opp =
      u x (mutantOpponentProfile n (Finset.univ.filter fun k ↦ opp k = Y).card A Y) := by
  let I : Finset (Fin n) := Finset.univ.filter fun k ↦ opp k = Y
  have hopp : opp = fun k ↦ if k ∈ I then Y else A := by
    funext k
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hk : opp k = Y
    · simp only [hk, ↓reduceIte]
    · simp only [hk, ↓reduceIte]; exact (hval k).resolve_right hk
  nth_rw 1 [hopp]
  exact hu.payoff_ite_mem_eq_mutantOpponentProfile I rfl x A Y

/-- Broom–Cannings–Vickers multiplayer evolutionary stability of incumbent $A$ against mutant $Y$
under an $(n + 1)$-player focal-opponent payoff $u$: there exists $j \le n$ such that $A$ strictly
outperforms $Y$ against $w^{(n, j)}(A, Y)$ while tying against $w^{(n, i)}(A, Y)$ for all $i < j$.
-/
def IsMultiplayerESSAgainst {n : ℕ} (u : α → (Fin n → α) → ℝ) (A Y : α) : Prop :=
  ∃ j ≤ n, u Y (mutantOpponentProfile n j A Y) < u A (mutantOpponentProfile n j A Y) ∧
    ∀ i < j, u Y (mutantOpponentProfile n i A Y) = u A (mutantOpponentProfile n i A Y)

/-- Definitional equality for `IsMultiplayerESSAgainst`. -/
theorem isMultiplayerESSAgainst_def {n : ℕ} (u : α → (Fin n → α) → ℝ) (A Y : α) :
    IsMultiplayerESSAgainst u A Y =
      (∃ j ≤ n, u Y (mutantOpponentProfile n j A Y) < u A (mutantOpponentProfile n j A Y) ∧
        ∀ i < j, u Y (mutantOpponentProfile n i A Y) = u A (mutantOpponentProfile n i A Y)) := rfl

/-- Logical characterization of `IsMultiplayerESSAgainst`. -/
theorem isMultiplayerESSAgainst_iff {n : ℕ} {u : α → (Fin n → α) → ℝ} {A Y : α} :
    IsMultiplayerESSAgainst u A Y ↔
      ∃ j ≤ n, u Y (mutantOpponentProfile n j A Y) < u A (mutantOpponentProfile n j A Y) ∧
        ∀ i < j, u Y (mutantOpponentProfile n i A Y) = u A (mutantOpponentProfile n i A Y) :=
  Iff.rfl

/-- Strategy $A$ is a **constrained multiplayer evolutionarily stable strategy** on feasible set
$S \subseteq \alpha$ under $u$ if $A \in S$ and $A$ is multiplayer evolutionarily stable against
every $Y \in S$ with $Y \ne A$. -/
def IsMultiplayerESSOn {n : ℕ} (S : Set α) (u : α → (Fin n → α) → ℝ) (A : α) : Prop :=
  A ∈ S ∧ ∀ Y ∈ S, Y ≠ A → IsMultiplayerESSAgainst u A Y

/-- Definitional equality for `IsMultiplayerESSOn`. -/
theorem isMultiplayerESSOn_def {n : ℕ} (S : Set α) (u : α → (Fin n → α) → ℝ) (A : α) :
    IsMultiplayerESSOn S u A = (A ∈ S ∧ ∀ Y ∈ S, Y ≠ A → IsMultiplayerESSAgainst u A Y) := rfl

/-- Logical characterization of `IsMultiplayerESSOn`. -/
theorem isMultiplayerESSOn_iff {n : ℕ} {S : Set α} {u : α → (Fin n → α) → ℝ} {A : α} :
    IsMultiplayerESSOn S u A ↔ A ∈ S ∧ ∀ Y ∈ S, Y ≠ A → IsMultiplayerESSAgainst u A Y := Iff.rfl

/-- Every constrained multiplayer ESS on $S$ belongs to $S$. -/
theorem IsMultiplayerESSOn.mem {n : ℕ} {S : Set α} {u : α → (Fin n → α) → ℝ} {A : α}
    (h : IsMultiplayerESSOn S u A) : A ∈ S := h.1

/-- A constrained multiplayer ESS on $S$ is multiplayer evolutionarily stable against every
$Y \in S$ with $Y \ne A$. -/
theorem IsMultiplayerESSOn.against {n : ℕ} {S : Set α} {u : α → (Fin n → α) → ℝ} {A Y : α}
    (h : IsMultiplayerESSOn S u A) (hY : Y ∈ S) (hne : Y ≠ A) :
    IsMultiplayerESSAgainst u A Y := h.2 Y hY hne

/-- Unconstrained multiplayer evolutionarily stable strategy across all strategies in $\alpha$. -/
def IsMultiplayerESS {n : ℕ} (u : α → (Fin n → α) → ℝ) (A : α) : Prop :=
  ∀ Y : α, Y ≠ A → IsMultiplayerESSAgainst u A Y

/-- Definitional equality for `IsMultiplayerESS`. -/
theorem isMultiplayerESS_def {n : ℕ} (u : α → (Fin n → α) → ℝ) (A : α) :
    IsMultiplayerESS u A = (∀ Y : α, Y ≠ A → IsMultiplayerESSAgainst u A Y) := rfl

/-- Logical characterization of `IsMultiplayerESS`. -/
theorem isMultiplayerESS_iff {n : ℕ} {u : α → (Fin n → α) → ℝ} {A : α} :
    IsMultiplayerESS u A ↔ ∀ Y : α, Y ≠ A → IsMultiplayerESSAgainst u A Y := Iff.rfl

/-- Constrained multiplayer ESS on `Set.univ` coincides with `IsMultiplayerESS`. -/
@[simp]
theorem isMultiplayerESSOn_univ_iff {n : ℕ} {u : α → (Fin n → α) → ℝ} {A : α} :
    IsMultiplayerESSOn Set.univ u A ↔ IsMultiplayerESS u A := by
  simp only [isMultiplayerESSOn_iff, Set.mem_univ, true_and, forall_const, isMultiplayerESS_iff]

/-- Strategy $A$ is a **constrained multiplayer ESS at level $J$** on $S$ under $u$ if $A \in S$,
every $Y \in S \setminus \{A\}$ meets the multiplayer ESS transition condition at some
$j \le \min(J, n)$, and at least one $Y \in S \setminus \{A\}$ meets it at $j = J \le n$ precisely.
-/
def IsMultiplayerESSAtLevelOn {n : ℕ} (S : Set α) (u : α → (Fin n → α) → ℝ) (J : ℕ) (A : α) :
    Prop :=
  A ∈ S ∧
    (∀ Y ∈ S, Y ≠ A →
      ∃ j ≤ min J n, u Y (mutantOpponentProfile n j A Y) < u A (mutantOpponentProfile n j A Y) ∧
        ∀ i < j, u Y (mutantOpponentProfile n i A Y) = u A (mutantOpponentProfile n i A Y)) ∧
    (∃ Y ∈ S, Y ≠ A ∧ J ≤ n ∧
      u Y (mutantOpponentProfile n J A Y) < u A (mutantOpponentProfile n J A Y) ∧
      ∀ i < J, u Y (mutantOpponentProfile n i A Y) = u A (mutantOpponentProfile n i A Y))

/-- Definitional equality for `IsMultiplayerESSAtLevelOn`. -/
theorem isMultiplayerESSAtLevelOn_def {n : ℕ} (S : Set α) (u : α → (Fin n → α) → ℝ) (J : ℕ)
    (A : α) :
    IsMultiplayerESSAtLevelOn S u J A =
      (A ∈ S ∧
        (∀ Y ∈ S, Y ≠ A →
          ∃ j ≤ min J n,
            u Y (mutantOpponentProfile n j A Y) < u A (mutantOpponentProfile n j A Y) ∧
              ∀ i < j,
                u Y (mutantOpponentProfile n i A Y) = u A (mutantOpponentProfile n i A Y)) ∧
        (∃ Y ∈ S, Y ≠ A ∧ J ≤ n ∧
          u Y (mutantOpponentProfile n J A Y) < u A (mutantOpponentProfile n J A Y) ∧
          ∀ i < J, u Y (mutantOpponentProfile n i A Y) = u A (mutantOpponentProfile n i A Y))) :=
  rfl

/-- Logical characterization of `IsMultiplayerESSAtLevelOn`. -/
theorem isMultiplayerESSAtLevelOn_iff {n : ℕ} {S : Set α} {u : α → (Fin n → α) → ℝ} {J : ℕ}
    {A : α} :
    IsMultiplayerESSAtLevelOn S u J A ↔
      A ∈ S ∧
        (∀ Y ∈ S, Y ≠ A →
          ∃ j ≤ min J n,
            u Y (mutantOpponentProfile n j A Y) < u A (mutantOpponentProfile n j A Y) ∧
              ∀ i < j,
                u Y (mutantOpponentProfile n i A Y) = u A (mutantOpponentProfile n i A Y)) ∧
        (∃ Y ∈ S, Y ≠ A ∧ J ≤ n ∧
          u Y (mutantOpponentProfile n J A Y) < u A (mutantOpponentProfile n J A Y) ∧
          ∀ i < J, u Y (mutantOpponentProfile n i A Y) = u A (mutantOpponentProfile n i A Y)) :=
  Iff.rfl

/-- A constrained multiplayer ESS at level $J$ on $S$ belongs to $S$. -/
theorem IsMultiplayerESSAtLevelOn.mem {n : ℕ} {S : Set α} {u : α → (Fin n → α) → ℝ} {J : ℕ}
    {A : α} (h : IsMultiplayerESSAtLevelOn S u J A) : A ∈ S := h.1

/-- For any fixed strategies $A, Y$, at most one transition index $j \in \mathbb{N}$ can satisfy
strict inequality at $j$ together with equality for all $i < j$. -/
theorem eq_of_mutant_transition_index {n : ℕ} {u : α → (Fin n → α) → ℝ} {A Y : α} {j₁ j₂ : ℕ}
    (hlt₁ : u Y (mutantOpponentProfile n j₁ A Y) < u A (mutantOpponentProfile n j₁ A Y))
    (heq₁ : ∀ i < j₁, u Y (mutantOpponentProfile n i A Y) = u A (mutantOpponentProfile n i A Y))
    (hlt₂ : u Y (mutantOpponentProfile n j₂ A Y) < u A (mutantOpponentProfile n j₂ A Y))
    (heq₂ : ∀ i < j₂, u Y (mutantOpponentProfile n i A Y) = u A (mutantOpponentProfile n i A Y)) :
    j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with h12 | rfl | h21
  · exact absurd (heq₂ j₁ h12) hlt₁.ne
  · rfl
  · exact absurd (heq₁ j₂ h21) hlt₂.ne

/-- If $A$ is a constrained multiplayer ESS at level $J$ on $S$, then $J \le n$. -/
theorem IsMultiplayerESSAtLevelOn.level_le {n : ℕ} {S : Set α} {u : α → (Fin n → α) → ℝ} {J : ℕ}
    {A : α} (h : IsMultiplayerESSAtLevelOn S u J A) : J ≤ n := by
  obtain ⟨_, _, _, hJn, _, _⟩ := h.2.2; exact hJn

/-- Every constrained multiplayer ESS at level $J$ on $S$ is a constrained multiplayer ESS on $S$.
-/
theorem IsMultiplayerESSAtLevelOn.isMultiplayerESSOn {n : ℕ} {S : Set α}
    {u : α → (Fin n → α) → ℝ} {J : ℕ} {A : α} (h : IsMultiplayerESSAtLevelOn S u J A) :
    IsMultiplayerESSOn S u A := by
  refine ⟨h.1, fun Y hY hne ↦ ?_⟩
  obtain ⟨j, hj, hlt, heq⟩ := h.2.1 Y hY hne
  exact ⟨j, hj.trans (min_le_right J n), hlt, heq⟩

/-- **Uniqueness of multiplayer ESS level**: if $A$ is a constrained multiplayer ESS at level $J_1$
and at level $J_2$ on $S$, then $J_1 = J_2$. -/
theorem IsMultiplayerESSAtLevelOn.level_unique {n : ℕ} {S : Set α} {u : α → (Fin n → α) → ℝ}
    {J₁ J₂ : ℕ} {A : α} (h₁ : IsMultiplayerESSAtLevelOn S u J₁ A)
    (h₂ : IsMultiplayerESSAtLevelOn S u J₂ A) : J₁ = J₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Y₁, hY₁, hne₁, _, hlt₁, heq₁⟩ := h₁.2.2
    obtain ⟨j, hj, hlt, heq⟩ := h₂.2.1 Y₁ hY₁ hne₁
    exact (eq_of_mutant_transition_index hlt₁ heq₁ hlt heq) ▸ hj.trans (min_le_left J₂ n)
  · obtain ⟨Y₂, hY₂, hne₂, _, hlt₂, heq₂⟩ := h₂.2.2
    obtain ⟨j, hj, hlt, heq⟩ := h₁.2.1 Y₂ hY₂ hne₂
    exact (eq_of_mutant_transition_index hlt₂ heq₂ hlt heq) ▸ hj.trans (min_le_left J₁ n)

/-- Multiplayer evolutionary stability of $A$ against $Y$ implies $u(Y; A^n) \le u(A; A^n)$. -/
theorem IsMultiplayerESSAgainst.payoff_le_zero {n : ℕ} {u : α → (Fin n → α) → ℝ} {A Y : α}
    (h : IsMultiplayerESSAgainst u A Y) : u Y (fun _ ↦ A) ≤ u A (fun _ ↦ A) := by
  obtain ⟨j, _, hlt, heq⟩ := h
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simpa only [mutantOpponentProfile_zero] using hlt.le
  · simpa only [mutantOpponentProfile_zero] using (heq 0 hjpos).le

/-- **Symmetric Nash necessity for multiplayer ESS**: every constrained multiplayer ESS $A$ on $S$
satisfies $u(Y; A^n) \le u(A; A^n)$ for all $Y \in S$. -/
theorem IsMultiplayerESSOn.payoff_le_zero {n : ℕ} {S : Set α} {u : α → (Fin n → α) → ℝ} {A : α}
    (h : IsMultiplayerESSOn S u A) {Y : α} (hY : Y ∈ S) : u Y (fun _ ↦ A) ≤ u A (fun _ ↦ A) := by
  by_cases hYA : Y = A
  · subst hYA; exact le_rfl
  · exact (h.against hY hYA).payoff_le_zero

/-- For two-player games ($n = 1$), `IsMultiplayerESSAgainst u A Y` is equivalent to Maynard Smith
`IsEvolutionarilyStableAgainst` for the pairwise payoff `(x, y) ↦ u x (fun _ ↦ y)`. -/
theorem isMultiplayerESSAgainst_one_iff {u : α → (Fin 1 → α) → ℝ} {A Y : α} :
    IsMultiplayerESSAgainst u A Y ↔
      IsEvolutionarilyStableAgainst (fun x y ↦ u x (fun _ ↦ y)) A Y := by
  rw [isMultiplayerESSAgainst_iff, isEvolutionarilyStableAgainst_iff]
  constructor
  · rintro ⟨j, hj, hlt, heq⟩
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · exact Or.inl (by simpa only [mutantOpponentProfile_one_zero] using hlt)
    · exact Or.inr ⟨by simpa only [mutantOpponentProfile_one_zero] using heq 0 Nat.zero_lt_one,
        by simpa only [mutantOpponentProfile_one_one] using hlt⟩
  · rintro (hlt | ⟨heq0, hlt1⟩)
    · refine ⟨0, Nat.zero_le 1, ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
      simpa only [mutantOpponentProfile_one_zero] using hlt
    · refine ⟨1, le_rfl, ?_, fun i hi ↦ ?_⟩
      · simpa only [mutantOpponentProfile_one_one] using hlt1
      · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        simpa only [mutantOpponentProfile_one_zero] using heq0

/-- **Two-player equivalence ($n = 1$)**: `IsMultiplayerESSOn` for $n = 1$ coincides with Maynard
Smith `IsEvolutionarilyStableOn` for `(x, y) ↦ u x (fun _ ↦ y)`. -/
theorem isMultiplayerESSOn_one_iff_isEvolutionarilyStableOn {S : Set α}
    {u : α → (Fin 1 → α) → ℝ} {A : α} :
    IsMultiplayerESSOn S u A ↔ IsEvolutionarilyStableOn S (fun x y ↦ u x (fun _ ↦ y)) A := by
  simp only [isMultiplayerESSOn_iff, isEvolutionarilyStableOn_iff, isMultiplayerESSAgainst_one_iff]

/-- Unconstrained two-player ($n = 1$) equivalence between `IsMultiplayerESS` and
`IsEvolutionarilyStable`. -/
theorem isMultiplayerESS_one_iff_isEvolutionarilyStable {u : α → (Fin 1 → α) → ℝ} {A : α} :
    IsMultiplayerESS u A ↔ IsEvolutionarilyStable (fun x y ↦ u x (fun _ ↦ y)) A := by
  rw [← isMultiplayerESSOn_univ_iff, isMultiplayerESSOn_one_iff_isEvolutionarilyStableOn,
    isEvolutionarilyStableOn_univ_iff]

/-- **Level-at-most-$1$ sufficiency criterion**: when $1 \le n$ and $A \in S$, if every alternative
$Y \in S \setminus \{A\}$ either strictly loses at $j = 0$ ($u(Y; A^n) < u(A; A^n)$) or ties at
$j = 0$ and strictly loses at $j = 1$, then $A$ is a constrained multiplayer ESS on $S$. -/
theorem isMultiplayerESSOn_of_level_le_one {n : ℕ} (hn : 1 ≤ n) {S : Set α}
    {u : α → (Fin n → α) → ℝ} {A : α} (hA : A ∈ S)
    (hcond : ∀ Y ∈ S, Y ≠ A →
      u Y (fun _ ↦ A) < u A (fun _ ↦ A) ∨
        (u Y (fun _ ↦ A) = u A (fun _ ↦ A) ∧
          u Y (mutantOpponentProfile n 1 A Y) < u A (mutantOpponentProfile n 1 A Y))) :
    IsMultiplayerESSOn S u A := by
  refine ⟨hA, fun Y hY hne ↦ ?_⟩
  rcases hcond Y hY hne with hlt0 | ⟨heq0, hlt1⟩
  · refine ⟨0, Nat.zero_le n, ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    simpa only [mutantOpponentProfile_zero] using hlt0
  · refine ⟨1, hn, hlt1, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    simpa only [mutantOpponentProfile_zero] using heq0

/-- **Exact level-$1$ constructor**: under the level-at-most-$1$ condition with $1 \le n$, if at
least one $Y_0 \in S \setminus \{A\}$ ties against pure incumbents ($u(Y_0; A^n) = u(A; A^n)$),
then $A$ is a constrained multiplayer ESS at level $1$ on $S$. -/
theorem isMultiplayerESSAtLevelOn_one_of_indifferent_witness {n : ℕ} (hn : 1 ≤ n) {S : Set α}
    {u : α → (Fin n → α) → ℝ} {A : α} (hA : A ∈ S)
    (hcond : ∀ Y ∈ S, Y ≠ A →
      u Y (fun _ ↦ A) < u A (fun _ ↦ A) ∨
        (u Y (fun _ ↦ A) = u A (fun _ ↦ A) ∧
          u Y (mutantOpponentProfile n 1 A Y) < u A (mutantOpponentProfile n 1 A Y)))
    {Y₀ : α} (hY₀ : Y₀ ∈ S) (hne₀ : Y₀ ≠ A) (htie₀ : u Y₀ (fun _ ↦ A) = u A (fun _ ↦ A)) :
    IsMultiplayerESSAtLevelOn S u 1 A := by
  refine ⟨hA, fun Y hY hne ↦ ?_, ?_⟩
  · rcases hcond Y hY hne with hlt0 | ⟨heq0, hlt1⟩
    · refine ⟨0, Nat.zero_le _, ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
      simpa only [mutantOpponentProfile_zero] using hlt0
    · refine ⟨1, le_min le_rfl hn, hlt1, fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simpa only [mutantOpponentProfile_zero] using heq0
  · rcases hcond Y₀ hY₀ hne₀ with hlt0 | ⟨_, hlt1⟩
    · exact absurd htie₀ hlt0.ne
    · refine ⟨Y₀, hY₀, hne₀, hn, hlt1, fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simpa only [mutantOpponentProfile_zero] using htie₀

/-- **Global uniqueness of multiplayer ESS via unique symmetric Nash equilibrium**: if $A$ is the
only strategy in $S$ satisfying $\forall Y \in S, u(Y; Z^n) \le u(Z; Z^n)$, then every constrained
multiplayer ESS on $S$ equals $A$. -/
theorem eq_of_isMultiplayerESSOn_of_unique_symm_nash {n : ℕ} {S : Set α}
    {u : α → (Fin n → α) → ℝ} {A X : α}
    (huniq : ∀ Z ∈ S, (∀ Y ∈ S, u Y (fun _ ↦ Z) ≤ u Z (fun _ ↦ Z)) → Z = A)
    (hX : IsMultiplayerESSOn S u X) : X = A :=
  huniq X hX.mem fun _ hY ↦ hX.payoff_le_zero hY

/-- Exact characterization `IsMultiplayerESSOn S u X ↔ X = A` when $A$ is a constrained multiplayer
ESS on $S$ and the unique symmetric Nash equilibrium on $S$. -/
theorem isMultiplayerESSOn_iff_eq_of_unique_symm_nash {n : ℕ} {S : Set α}
    {u : α → (Fin n → α) → ℝ} {A X : α} (hA : IsMultiplayerESSOn S u A)
    (huniq : ∀ Z ∈ S, (∀ Y ∈ S, u Y (fun _ ↦ Z) ≤ u Z (fun _ ↦ Z)) → Z = A) :
    IsMultiplayerESSOn S u X ↔ X = A :=
  ⟨eq_of_isMultiplayerESSOn_of_unique_symm_nash huniq, fun h ↦ h ▸ hA⟩

/-- Existence and uniqueness `∃! X, IsMultiplayerESSOn S u X` when $A$ is a constrained multiplayer
ESS on $S$ and the unique symmetric Nash equilibrium on $S$. -/
theorem existsUnique_isMultiplayerESSOn_of_unique_symm_nash {n : ℕ} {S : Set α}
    {u : α → (Fin n → α) → ℝ} {A : α} (hA : IsMultiplayerESSOn S u A)
    (huniq : ∀ Z ∈ S, (∀ Y ∈ S, u Y (fun _ ↦ Z) ≤ u Z (fun _ ↦ Z)) → Z = A) :
    ∃! X, IsMultiplayerESSOn S u X :=
  ⟨A, hA, fun _ hX ↦ eq_of_isMultiplayerESSOn_of_unique_symm_nash huniq hX⟩

end MultiplayerESS

/-! ### 3. Continuous-time matrix replicator vector field -/

section ReplicatorDynamics

variable {ι : Type*} [Fintype ι]

/-- Replicator payoff excess $(P x)_i - x^{\mathsf{T}} P x$ of pure type $i$ at population state $x$
under payoff matrix $P$. -/
def replicatorPayoffDiff (P : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  P.mulVec x i - dotProduct x (P.mulVec x)

/-- Definitional equality for `replicatorPayoffDiff`. -/
theorem replicatorPayoffDiff_def (P : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    replicatorPayoffDiff P x i = P.mulVec x i - dotProduct x (P.mulVec x) := rfl

/-- Coordinatewise evaluation of `replicatorPayoffDiff`. -/
@[simp, grind =]
theorem replicatorPayoffDiff_apply (P : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    replicatorPayoffDiff P x i = P.mulVec x i - dotProduct x (P.mulVec x) := rfl

/-- Continuous-time matrix replicator vector field $\dot{x}_i = x_i ((P x)_i - x^{\mathsf{T}} P x)$
associated to payoff matrix $P$. -/
def replicatorVecField (P : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  x i * (P.mulVec x i - dotProduct x (P.mulVec x))

/-- Definitional equality for `replicatorVecField`. -/
theorem replicatorVecField_def (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    replicatorVecField P x = fun i ↦ x i * (P.mulVec x i - dotProduct x (P.mulVec x)) := rfl

/-- Coordinatewise evaluation of `replicatorVecField`. -/
@[simp, grind =]
theorem replicatorVecField_apply (P : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    replicatorVecField P x i = x i * (P.mulVec x i - dotProduct x (P.mulVec x)) := rfl

/-- Coordinate sum identity $\sum_i V_P(x)_i = (1 - \sum_i x_i) (x^{\mathsf{T}} P x)$ for the
replicator vector field. -/
theorem sum_replicatorVecField (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∑ i : ι, replicatorVecField P x i = (1 - ∑ i : ι, x i) * dotProduct x (P.mulVec x) := by
  have hdot : ∑ i : ι, x i * P.mulVec x i = dotProduct x (P.mulVec x) := rfl
  calc
    ∑ i : ι, replicatorVecField P x i
      = ∑ i : ι, (x i * P.mulVec x i - x i * dotProduct x (P.mulVec x)) :=
        Finset.sum_congr rfl fun i _ ↦ mul_sub (x i) _ _
    _ = (∑ i : ι, x i * P.mulVec x i) - ∑ i : ι, x i * dotProduct x (P.mulVec x) :=
        Finset.sum_sub_distrib _ _
    _ = dotProduct x (P.mulVec x) - (∑ i : ι, x i) * dotProduct x (P.mulVec x) := by
        rw [hdot, ← Finset.sum_mul]
    _ = (1 - ∑ i : ι, x i) * dotProduct x (P.mulVec x) := by ring

/-- **Tangent-space conservation of total mass**: whenever $\sum_i x_i = 1$, the coordinates of
`replicatorVecField P x` sum to $0$. -/
theorem sum_replicatorVecField_of_sum_eq_one (P : Matrix ι ι ℝ) {x : ι → ℝ}
    (hx : ∑ i : ι, x i = 1) : ∑ i : ι, replicatorVecField P x i = 0 := by
  rw [sum_replicatorVecField, hx, sub_self, zero_mul]

/-- A vector $x : \iota \to \mathbb{R}$ is a **replicator equilibrium** (rest point) of matrix $P$
if `replicatorVecField P x = 0`. -/
def IsReplicatorEquilibrium (P : Matrix ι ι ℝ) (x : ι → ℝ) : Prop :=
  replicatorVecField P x = 0

/-- Definitional equality for `IsReplicatorEquilibrium`. -/
theorem isReplicatorEquilibrium_def (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsReplicatorEquilibrium P x = (replicatorVecField P x = 0) := rfl

/-- Characterization of `IsReplicatorEquilibrium` via vanishing of `replicatorVecField`. -/
theorem isReplicatorEquilibrium_iff_vecField_eq_zero {P : Matrix ι ι ℝ} {x : ι → ℝ} :
    IsReplicatorEquilibrium P x ↔ replicatorVecField P x = 0 := Iff.rfl

/-- **Coordinatewise characterization of replicator equilibria**: $x$ is a rest point of
`replicatorVecField P` if and only if every coordinate either vanishes ($x_i = 0$) or achieves the
population mean payoff ($(P x)_i = x^{\mathsf{T}} P x$). -/
theorem isReplicatorEquilibrium_iff {P : Matrix ι ι ℝ} {x : ι → ℝ} :
    IsReplicatorEquilibrium P x ↔
      ∀ i : ι, x i = 0 ∨ P.mulVec x i = dotProduct x (P.mulVec x) := by
  rw [isReplicatorEquilibrium_def, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [replicatorVecField_apply, Pi.zero_apply, mul_eq_zero, sub_eq_zero]

/-- The zero vector is a replicator equilibrium of any payoff matrix $P$. -/
theorem isReplicatorEquilibrium_zero (P : Matrix ι ι ℝ) : IsReplicatorEquilibrium P 0 :=
  isReplicatorEquilibrium_iff.mpr fun _ ↦ Or.inl rfl

/-- If $\sum_i x_i = 1$ and $(P x)_i = c$ on $\{i \mid x_i \ne 0\}$, then $x^{\mathsf{T}} P x = c$.
-/
theorem dotProduct_mulVec_eq_of_const_support {P : Matrix ι ι ℝ} {x : ι → ℝ} {c : ℝ}
    (hx : ∑ i : ι, x i = 1) (hc : ∀ i : ι, x i ≠ 0 → P.mulVec x i = c) :
    dotProduct x (P.mulVec x) = c := by
  calc
    dotProduct x (P.mulVec x) = ∑ i : ι, x i * P.mulVec x i := rfl
    _ = ∑ i : ι, x i * c := Finset.sum_congr rfl fun i _ ↦ by
        by_cases hxi : x i = 0
        · simp only [hxi, zero_mul]
        · rw [hc i hxi]
    _ = (∑ i : ι, x i) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by rw [hx, one_mul]

/-- **Active-support constant-payoff rest-point criterion**: if $\sum_i x_i = 1$ and $(P x)_i$ takes
a constant value $c$ across all $i$ with $x_i \ne 0$, then $x$ is a replicator equilibrium of $P$.
-/
theorem isReplicatorEquilibrium_of_const_mulVec {P : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : ∑ i : ι, x i = 1) (hconst : ∃ c : ℝ, ∀ i : ι, x i ≠ 0 → P.mulVec x i = c) :
    IsReplicatorEquilibrium P x := by
  obtain ⟨c, hc⟩ := hconst
  have hdot := dotProduct_mulVec_eq_of_const_support hx hc
  exact isReplicatorEquilibrium_iff.mpr fun i ↦
    if hxi : x i = 0 then Or.inl hxi else Or.inr ((hc i hxi).trans hdot.symm)

/-- Every pure strategy vertex `Pi.single k 1` is a replicator equilibrium of $P$. -/
theorem isReplicatorEquilibrium_single [DecidableEq ι] (P : Matrix ι ι ℝ) (k : ι) :
    IsReplicatorEquilibrium P (Pi.single k 1) := by
  refine isReplicatorEquilibrium_of_const_mulVec
    (Fintype.sum_pi_single' k (1 : ℝ)) ⟨P.mulVec (Pi.single k 1) k, fun i hi ↦ ?_⟩
  by_cases hik : i = k
  · subst hik; rfl
  · exact absurd (Pi.single_eq_of_ne (M := fun _ : ι ↦ ℝ) hik (1 : ℝ)) hi

end ReplicatorDynamics

/-- Standard probability simplex $\Delta(\iota) = \{x : \iota \to \mathbb{R} \mid (\forall i,
0 \le x_i) \wedge \sum_i x_i = 1\}$ in ambient coordinate space $\iota \to \mathbb{R}$. -/
def simplexSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Definitional equality for `simplexSet`. -/
theorem simplexSet_def (ι : Type*) [Fintype ι] :
    simplexSet ι = {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := rfl

section ReplicatorSimplex

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `simplexSet`. -/
@[simp]
theorem mem_simplexSet_iff {x : ι → ℝ} :
    x ∈ simplexSet ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := Iff.rfl

/-- Every pure unit basis vector `Pi.single k 1` belongs to `simplexSet ι`. -/
theorem single_mem_simplexSet [DecidableEq ι] (k : ι) :
    Pi.single k (1 : ℝ) ∈ simplexSet ι := by
  refine ⟨fun i ↦ ?_, Fintype.sum_pi_single' k (1 : ℝ)⟩
  by_cases hik : i = k
  · subst hik; simp only [Pi.single_eq_same, zero_le_one]
  · simp only [Pi.single_eq_of_ne hik, le_refl]

/-- If $x \in \Delta(\iota)$ satisfies $(P x)_i \le x^{\mathsf{T}} P x$ for every pure strategy $i$,
then $x$ is a replicator equilibrium of $P$. -/
theorem isReplicatorEquilibrium_of_mulVec_le {P : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx_nonneg : ∀ i : ι, 0 ≤ x i) (hx_sum : ∑ i : ι, x i = 1)
    (hle : ∀ i : ι, P.mulVec x i ≤ dotProduct x (P.mulVec x)) :
    IsReplicatorEquilibrium P x := by
  have hsum_zero : ∑ i : ι, x i * (dotProduct x (P.mulVec x) - P.mulVec x i) = 0 := by
    have hneg : (∑ i : ι, x i * (dotProduct x (P.mulVec x) - P.mulVec x i)) =
        - ∑ i : ι, replicatorVecField P x i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [replicatorVecField_apply]; ring
    rw [hneg, sum_replicatorVecField_of_sum_eq_one P hx_sum, neg_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hx_nonneg i) (sub_nonneg.mpr (hle i))).mp hsum_zero
  exact isReplicatorEquilibrium_iff.mpr fun i ↦
    (mul_eq_zero.mp (hall i (Finset.mem_univ i))).imp id fun h ↦ (sub_eq_zero.mp h).symm

/-- **Bridge from symmetric simplex Nash equilibrium to replicator rest point**: if $x \in
\Delta(\iota)$ satisfies $y^{\mathsf{T}} P x \le x^{\mathsf{T}} P x$ for all $y \in \Delta(\iota)$,
then $x$ is a replicator equilibrium of $P$. -/
theorem isReplicatorEquilibrium_of_simplex_nash {P : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : x ∈ simplexSet ι)
    (hnash : ∀ y ∈ simplexSet ι, dotProduct y (P.mulVec x) ≤ dotProduct x (P.mulVec x)) :
    IsReplicatorEquilibrium P x := by
  classical
  refine isReplicatorEquilibrium_of_mulVec_le hx.1 hx.2 fun i ↦ ?_
  have hi := hnash (Pi.single i 1) (single_mem_simplexSet i)
  have hdot : dotProduct (Pi.single i (1 : ℝ)) (P.mulVec x) = P.mulVec x i := by
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rwa [hdot] at hi

/-- **Bridge from pairwise ESS on the simplex to replicator rest point**: every constrained pairwise
ESS $x$ on `simplexSet ι` for `(y, z) ↦ y ⬝ᵥ (P *ᵥ z)` is a replicator equilibrium of $P$. -/
theorem isReplicatorEquilibrium_of_isEvolutionarilyStableOn {P : Matrix ι ι ℝ} {x : ι → ℝ}
    (hess : IsEvolutionarilyStableOn (simplexSet ι) (fun y z ↦ dotProduct y (P.mulVec z)) x) :
    IsReplicatorEquilibrium P x :=
  isReplicatorEquilibrium_of_simplex_nash hess.mem fun _ hy ↦ hess.payoff_le hy

end ReplicatorSimplex

/-! ### 4. Positive definiteness of constant-plus-positive-diagonal matrices -/

section ConstAddDiagPosDef

variable {ι : Type*}

/-- Square matrix $H(C, \varepsilon)$ with off-diagonal entries $C$ and diagonal entries
$C + \varepsilon_i$. -/
def constAddDiagMatrix [DecidableEq ι] (C : ℝ) (ε : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then C + ε i else C

/-- Definitional equality for `constAddDiagMatrix`. -/
theorem constAddDiagMatrix_def [DecidableEq ι] (C : ℝ) (ε : ι → ℝ) :
    constAddDiagMatrix C ε = Matrix.of fun i j ↦ if i = j then C + ε i else C := rfl

/-- Entrywise evaluation of `constAddDiagMatrix`. -/
@[simp, grind =]
theorem constAddDiagMatrix_apply [DecidableEq ι] (C : ℝ) (ε : ι → ℝ) (i j : ι) :
    constAddDiagMatrix C ε i j = if i = j then C + ε i else C := rfl

/-- Diagonal entry of `constAddDiagMatrix`. -/
theorem constAddDiagMatrix_apply_same [DecidableEq ι] (C : ℝ) (ε : ι → ℝ) (i : ι) :
    constAddDiagMatrix C ε i i = C + ε i := by simp only [constAddDiagMatrix_apply, ↓reduceIte]

/-- Off-diagonal entry of `constAddDiagMatrix`. -/
theorem constAddDiagMatrix_apply_of_ne [DecidableEq ι] (C : ℝ) (ε : ι → ℝ) {i j : ι}
    (hij : i ≠ j) : constAddDiagMatrix C ε i j = C := by
  simp only [constAddDiagMatrix_apply, hij, ↓reduceIte]

/-- Decomposition of `constAddDiagMatrix C ε` into constant-$C$ matrix plus `Matrix.diagonal ε`. -/
theorem constAddDiagMatrix_eq_add_diagonal [DecidableEq ι] (C : ℝ) (ε : ι → ℝ) :
    constAddDiagMatrix C ε = Matrix.of (fun _ _ ↦ C) + Matrix.diagonal ε := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [constAddDiagMatrix_apply, ↓reduceIte, Matrix.add_apply, Matrix.of_apply,
      Matrix.diagonal_apply_eq]
  · simp only [constAddDiagMatrix_apply, hij, ↓reduceIte, Matrix.add_apply, Matrix.of_apply,
      Matrix.diagonal_apply_ne _ hij, add_zero]

/-- Transpose invariance of `constAddDiagMatrix`. -/
@[simp]
theorem transpose_constAddDiagMatrix [DecidableEq ι] (C : ℝ) (ε : ι → ℝ) :
    (constAddDiagMatrix C ε).transpose = constAddDiagMatrix C ε := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.transpose_apply]
  · simp only [Matrix.transpose_apply, constAddDiagMatrix_apply, hij, Ne.symm hij, ↓reduceIte]

/-- `constAddDiagMatrix C ε` is symmetric. -/
theorem isSymm_constAddDiagMatrix [DecidableEq ι] (C : ℝ) (ε : ι → ℝ) :
    (constAddDiagMatrix C ε).IsSymm := transpose_constAddDiagMatrix C ε

/-- `constAddDiagMatrix C ε` is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_constAddDiagMatrix [DecidableEq ι] (C : ℝ) (ε : ι → ℝ) :
    (constAddDiagMatrix C ε).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_constAddDiagMatrix C ε)

/-- **Sum-of-squares quadratic-form identity**:
$x^{\mathsf{T}} H(C, \varepsilon) x = C (\sum_i x_i)^2 + \sum_i \varepsilon_i x_i^2$. -/
theorem dotProduct_constAddDiagMatrix_mulVec [Fintype ι] [DecidableEq ι] (C : ℝ) (ε : ι → ℝ)
    (x : ι → ℝ) :
    dotProduct x ((constAddDiagMatrix C ε).mulVec x) =
      C * (∑ i : ι, x i) ^ 2 + ∑ i : ι, ε i * (x i) ^ 2 := by
  rw [constAddDiagMatrix_eq_add_diagonal, Matrix.add_mulVec, dotProduct_add]
  have hconst : dotProduct x ((Matrix.of fun _ _ : ι ↦ C).mulVec x) = C * (∑ i : ι, x i) ^ 2 := by
    calc
      dotProduct x ((Matrix.of fun _ _ : ι ↦ C).mulVec x)
        = ∑ i : ι, x i * ∑ j : ι, C * x j := rfl
      _ = ∑ i : ι, x i * (C * ∑ j : ι, x j) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
      _ = (∑ i : ι, x i) * (C * ∑ j : ι, x j) := (Finset.sum_mul _ _ _).symm
      _ = C * (∑ i : ι, x i) ^ 2 := by ring
  have hdiag : dotProduct x ((Matrix.diagonal ε).mulVec x) = ∑ i : ι, ε i * (x i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_diagonal]; ring
  rw [hconst, hdiag]

/-- Strict positivity of $x^{\mathsf{T}} H(C, \varepsilon) x$ for $x \ne 0$ when $0 \le C$ and
$\varepsilon_i > 0$. -/
theorem dotProduct_constAddDiagMatrix_mulVec_pos [Fintype ι] [DecidableEq ι] {C : ℝ} {ε : ι → ℝ}
    (hC : 0 ≤ C) (hε : ∀ i : ι, 0 < ε i) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x ((constAddDiagMatrix C ε).mulVec x) := by
  have hex : ∃ i₀ : ι, x i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [dotProduct_constAddDiagMatrix_mulVec]
  have hterm₁ : 0 ≤ C * (∑ i : ι, x i) ^ 2 := mul_nonneg hC (sq_nonneg _)
  have hterm₂ : 0 < ∑ i : ι, ε i * (x i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hε i).le (sq_nonneg (x i)))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hε i₀) (sq_pos_of_ne_zero hi₀)⟩
  linarith

/-- **Positive definiteness of constant-plus-positive-diagonal matrices ($0 \le C$)**: if $0 \le C$
and $\varepsilon_i > 0$ for every $i \in \iota$, then `constAddDiagMatrix C ε` is positive definite.
-/
theorem posDef_constAddDiagMatrix_of_nonneg [Finite ι] [DecidableEq ι] {C : ℝ} {ε : ι → ℝ}
    (hC : 0 ≤ C) (hε : ∀ i : ι, 0 < ε i) : (constAddDiagMatrix C ε).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_constAddDiagMatrix C ε) fun x hx ↦ ?_
  simpa only [star_trivial] using dotProduct_constAddDiagMatrix_mulVec_pos hC hε hx

/-- **Positive definiteness of constant-plus-positive-diagonal matrices ($0 < C$)**: if $0 < C$ and
$\varepsilon_i > 0$ for every $i \in \iota$, then `constAddDiagMatrix C ε` is positive definite. -/
theorem posDef_constAddDiagMatrix [Finite ι] [DecidableEq ι] {C : ℝ} {ε : ι → ℝ}
    (hC : 0 < C) (hε : ∀ i : ι, 0 < ε i) : (constAddDiagMatrix C ε).PosDef :=
  posDef_constAddDiagMatrix_of_nonneg hC.le hε

/-- **Sharpness of strict diagonal positivity**: if two distinct indices $i \ne j$ satisfy
$\varepsilon_i = \varepsilon_j = 0$, then `constAddDiagMatrix C ε` is not positive definite. -/
theorem not_posDef_constAddDiagMatrix_of_two_zeros [Finite ι] [DecidableEq ι] (C : ℝ)
    {ε : ι → ℝ} {i j : ι} (hij : i ≠ j) (hεi : ε i = 0) (hεj : ε j = 0) :
    ¬ (constAddDiagMatrix C ε).PosDef := by
  cases nonempty_fintype ι
  intro hpos
  let v : ι → ℝ := Pi.single i 1 - Pi.single j 1
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hvi : v i = 0 := congrFun h0 i
    simp only [v, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_zero,
      one_ne_zero] at hvi
  have hv_pos := hpos.dotProduct_mulVec_pos hv_ne
  simp only [star_trivial, dotProduct_constAddDiagMatrix_mulVec] at hv_pos
  have hsum_v : ∑ k : ι, v k = 0 := by
    simp only [v, Pi.sub_apply, Finset.sum_sub_distrib]
    rw [Fintype.sum_pi_single' i (1 : ℝ), Fintype.sum_pi_single' j (1 : ℝ), sub_self]
  have hdiag_v : ∑ k : ι, ε k * (v k) ^ 2 = 0 := Finset.sum_eq_zero fun k _ ↦ by
    by_cases hki : k = i
    · subst hki; simp only [hεi, zero_mul]
    · by_cases hkj : k = j
      · subst hkj; simp only [hεj, zero_mul]
      · simp only [v, Pi.sub_apply, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, sub_self,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  rw [hsum_v, hdiag_v] at hv_pos
  norm_num at hv_pos

end ConstAddDiagPosDef

/-! ### 5. Concrete two-action anti-coordination witnesses on `Fin 2` -/

section Witnesses

/-- $2 \times 2$ payoff matrix of the symmetric anti-coordination (Hawk–Dove / Chicken) game on
`Fin 2`, with $0$ on the diagonal and $1$ off the diagonal. -/
def antiCoordinationMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional equality for `antiCoordinationMatrix`. -/
theorem antiCoordinationMatrix_def :
    antiCoordinationMatrix = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := rfl

/-- Entrywise evaluation of `antiCoordinationMatrix`. -/
@[simp, grind =]
theorem antiCoordinationMatrix_apply (i j : Fin 2) :
    antiCoordinationMatrix i j = if i = j then 0 else 1 := rfl

/-- Closed-form bilinear payoff $x^{\mathsf{T}} A^{\mathrm{ac}} y = x_0 y_1 + x_1 y_0$ for
`antiCoordinationMatrix`. -/
theorem dotProduct_antiCoordinationMatrix_mulVec (x y : Fin 2 → ℝ) :
    dotProduct x (antiCoordinationMatrix.mulVec y) = x 0 * y 1 + x 1 * y 0 := by
  change ∑ i : Fin 2, x i * ∑ j : Fin 2, antiCoordinationMatrix i j * y j = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-- `antiCoordinationPayoff` coincides with `twoPlayerSymmGame` applied to
`antiCoordinationMatrix`. -/
theorem antiCoordinationPayoff_eq_twoPlayerSymmGame :
    antiCoordinationPayoff = twoPlayerSymmGame fun a b : Fin 2 ↦ antiCoordinationMatrix a b := by
  funext i z
  rw [antiCoordinationPayoff_def, twoPlayerSymmGame_def]
  fin_cases i
  · have hi0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    rw [hi0]
    simp only [↓reduceIte, antiCoordinationMatrix_apply]
  · have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    rw [hi1]
    simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), antiCoordinationMatrix_apply, eq_comm]

/-- Uniform coin-flip strategy $(1/2, 1/2)$ on `Fin 2`. -/
noncomputable def uniformFinTwo : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)

/-- Definitional equality for `uniformFinTwo`. -/
theorem uniformFinTwo_def : uniformFinTwo = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := rfl

/-- Coordinatewise evaluation of `uniformFinTwo`. -/
@[simp, grind =]
theorem uniformFinTwo_apply (i : Fin 2) : uniformFinTwo i = (1 / 2 : ℝ) := rfl

/-- `uniformFinTwo` belongs to `simplexSet (Fin 2)`. -/
theorem uniformFinTwo_mem_simplexSet : uniformFinTwo ∈ simplexSet (Fin 2) := by
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  rw [Fin.sum_univ_two]; norm_num

private lemma antiCoordination_payoff_against_uniform {y : Fin 2 → ℝ}
    (hy : y ∈ simplexSet (Fin 2)) :
    dotProduct y (antiCoordinationMatrix.mulVec uniformFinTwo) =
      dotProduct uniformFinTwo (antiCoordinationMatrix.mulVec uniformFinTwo) := by
  have hy_sum : y 0 + y 1 = 1 := by simpa only [Fin.sum_univ_two] using hy.2
  rw [dotProduct_antiCoordinationMatrix_mulVec, dotProduct_antiCoordinationMatrix_mulVec]
  simp only [uniformFinTwo_apply]; linarith

private lemma antiCoordination_lt_diag_of_ne_uniform {y : Fin 2 → ℝ}
    (hy : y ∈ simplexSet (Fin 2)) (hne : y ≠ uniformFinTwo) :
    dotProduct y (antiCoordinationMatrix.mulVec y) <
      dotProduct uniformFinTwo (antiCoordinationMatrix.mulVec y) := by
  have hy_sum : y 0 + y 1 = 1 := by simpa only [Fin.sum_univ_two] using hy.2
  have hy0_ne : y 0 ≠ 1 / 2 := fun h0 ↦ hne <| funext fun i ↦ by
    have h1 : y 1 = 1 / 2 := by linarith
    fin_cases i
    · exact h0.trans (uniformFinTwo_apply 0).symm
    · exact h1.trans (uniformFinTwo_apply 1).symm
  have hsq : 0 < 2 * (y 0 - 1 / 2) ^ 2 :=
    mul_pos two_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy0_ne))
  rw [dotProduct_antiCoordinationMatrix_mulVec, dotProduct_antiCoordinationMatrix_mulVec]
  simp only [uniformFinTwo_apply]
  have hy1 : y 1 = 1 - y 0 := by linarith
  have hdiff : 1 / 2 * y 1 + 1 / 2 * y 0 - (y 0 * y 1 + y 1 * y 0) = 2 * (y 0 - 1 / 2) ^ 2 := by
    rw [hy1]; ring
  linarith

/-- `uniformFinTwo` is a constrained pairwise ESS on `simplexSet (Fin 2)` for
`antiCoordinationMatrix`. -/
theorem isEvolutionarilyStableOn_antiCoordination_uniform :
    IsEvolutionarilyStableOn (simplexSet (Fin 2))
      (fun x y ↦ dotProduct x (antiCoordinationMatrix.mulVec y)) uniformFinTwo :=
  isEvolutionarilyStableOn_of_payoff_eq_of_lt_diag uniformFinTwo_mem_simplexSet
    (fun _ hy ↦ antiCoordination_payoff_against_uniform hy)
    (fun _ hy hne ↦ antiCoordination_lt_diag_of_ne_uniform hy hne)

/-- Exact characterization of constrained pairwise ESS on `simplexSet (Fin 2)` for
`antiCoordinationMatrix`: a strategy is ESS if and only if it equals `uniformFinTwo`. -/
theorem isEvolutionarilyStableOn_antiCoordination_iff {z : Fin 2 → ℝ} :
    IsEvolutionarilyStableOn (simplexSet (Fin 2))
      (fun x y ↦ dotProduct x (antiCoordinationMatrix.mulVec y)) z ↔ z = uniformFinTwo :=
  isEvolutionarilyStableOn_iff_eq_of_indifferent uniformFinTwo_mem_simplexSet
    (fun _ hy ↦ antiCoordination_payoff_against_uniform hy)
    (fun _ hy hne ↦ antiCoordination_lt_diag_of_ne_uniform hy hne)

/-- `uniformFinTwo` is the unique constrained pairwise ESS on `simplexSet (Fin 2)` for
`antiCoordinationMatrix`. -/
theorem existsUnique_isEvolutionarilyStableOn_antiCoordination :
    ∃! z, IsEvolutionarilyStableOn (simplexSet (Fin 2))
      (fun x y ↦ dotProduct x (antiCoordinationMatrix.mulVec y)) z :=
  existsUnique_isEvolutionarilyStableOn_of_indifferent uniformFinTwo_mem_simplexSet
    (fun _ hy ↦ antiCoordination_payoff_against_uniform hy)
    (fun _ hy hne ↦ antiCoordination_lt_diag_of_ne_uniform hy hne)

/-- Pure strategy $e_0 = (1, 0)$ is not a constrained pairwise ESS on `simplexSet (Fin 2)` for
`antiCoordinationMatrix`. -/
theorem not_isEvolutionarilyStableOn_antiCoordination_single_zero :
    ¬ IsEvolutionarilyStableOn (simplexSet (Fin 2))
      (fun x y ↦ dotProduct x (antiCoordinationMatrix.mulVec y)) (Pi.single 0 1) := by
  rw [isEvolutionarilyStableOn_antiCoordination_iff]
  intro h
  have h0 := congrFun h 0
  simp only [Pi.single_eq_same, uniformFinTwo_apply] at h0
  norm_num at h0

/-- Pure strategy $e_1 = (0, 1)$ is not a constrained pairwise ESS on `simplexSet (Fin 2)` for
`antiCoordinationMatrix`. -/
theorem not_isEvolutionarilyStableOn_antiCoordination_single_one :
    ¬ IsEvolutionarilyStableOn (simplexSet (Fin 2))
      (fun x y ↦ dotProduct x (antiCoordinationMatrix.mulVec y)) (Pi.single 1 1) := by
  rw [isEvolutionarilyStableOn_antiCoordination_iff]
  intro h
  have h1 := congrFun h 1
  simp only [Pi.single_eq_same, uniformFinTwo_apply] at h1
  norm_num at h1

/-- Exact characterization of two-player ($n = 1$) constrained multiplayer ESS on
`simplexSet (Fin 2)` for `antiCoordinationMatrix`. -/
theorem isMultiplayerESSOn_one_antiCoordination_iff {z : Fin 2 → ℝ} :
    IsMultiplayerESSOn (simplexSet (Fin 2))
      (fun x (opp : Fin 1 → Fin 2 → ℝ) ↦ dotProduct x (antiCoordinationMatrix.mulVec (opp 0))) z ↔
      z = uniformFinTwo := by
  rw [isMultiplayerESSOn_one_iff_isEvolutionarilyStableOn,
    isEvolutionarilyStableOn_antiCoordination_iff]

/-- `uniformFinTwo` is a constrained multiplayer ESS at level $1$ ($n = 1$) on
`simplexSet (Fin 2)` for `antiCoordinationMatrix`. -/
theorem isMultiplayerESSAtLevelOn_one_antiCoordination_uniform :
    IsMultiplayerESSAtLevelOn (simplexSet (Fin 2))
      (fun x (opp : Fin 1 → Fin 2 → ℝ) ↦ dotProduct x (antiCoordinationMatrix.mulVec (opp 0))) 1
      uniformFinTwo := by
  have he0_ne : (Pi.single (0 : Fin 2) (1 : ℝ)) ≠ uniformFinTwo := fun h ↦ by
    have h0 := congrFun h 0
    simp only [Pi.single_eq_same, uniformFinTwo_apply] at h0
    norm_num at h0
  refine isMultiplayerESSAtLevelOn_one_of_indifferent_witness le_rfl uniformFinTwo_mem_simplexSet
    (fun Y hY hne ↦ Or.inr ⟨antiCoordination_payoff_against_uniform hY, ?_⟩)
    (single_mem_simplexSet 0) he0_ne
    (antiCoordination_payoff_against_uniform (single_mem_simplexSet 0))
  simpa only [mutantOpponentProfile_one_one] using antiCoordination_lt_diag_of_ne_uniform hY hne

/-- Pure strategy $e_0 = (1, 0)$ is not a constrained multiplayer ESS ($n = 1$) on
`simplexSet (Fin 2)` for `antiCoordinationMatrix`. -/
theorem not_isMultiplayerESSOn_one_antiCoordination_single_zero :
    ¬ IsMultiplayerESSOn (simplexSet (Fin 2))
      (fun x (opp : Fin 1 → Fin 2 → ℝ) ↦ dotProduct x (antiCoordinationMatrix.mulVec (opp 0)))
      (Pi.single 0 1) := by
  rw [isMultiplayerESSOn_one_iff_isEvolutionarilyStableOn]
  exact not_isEvolutionarilyStableOn_antiCoordination_single_zero

/-- `uniformFinTwo` is a replicator equilibrium of `antiCoordinationMatrix`. -/
theorem isReplicatorEquilibrium_antiCoordination_uniform :
    IsReplicatorEquilibrium antiCoordinationMatrix uniformFinTwo :=
  isReplicatorEquilibrium_of_isEvolutionarilyStableOn
    isEvolutionarilyStableOn_antiCoordination_uniform

/-- Pure strategy $e_0 = (1, 0)$ is a replicator equilibrium of `antiCoordinationMatrix`. -/
theorem isReplicatorEquilibrium_antiCoordination_single_zero :
    IsReplicatorEquilibrium antiCoordinationMatrix (Pi.single 0 1) :=
  isReplicatorEquilibrium_single antiCoordinationMatrix 0

/-- Pure strategy $e_1 = (0, 1)$ is a replicator equilibrium of `antiCoordinationMatrix`. -/
theorem isReplicatorEquilibrium_antiCoordination_single_one :
    IsReplicatorEquilibrium antiCoordinationMatrix (Pi.single 1 1) :=
  isReplicatorEquilibrium_single antiCoordinationMatrix 1

/-- The interior simplex state $(1/4, 3/4)$ is not a replicator equilibrium of
`antiCoordinationMatrix`. -/
theorem not_isReplicatorEquilibrium_antiCoordination_quarter :
    ¬ IsReplicatorEquilibrium antiCoordinationMatrix ![(1 / 4 : ℝ), 3 / 4] := by
  rw [isReplicatorEquilibrium_iff_vecField_eq_zero]
  intro h
  have h0 : replicatorVecField antiCoordinationMatrix ![(1 / 4 : ℝ), 3 / 4] 0 = 0 := congrFun h 0
  rw [replicatorVecField_apply, dotProduct_antiCoordinationMatrix_mulVec] at h0
  have hmul : antiCoordinationMatrix.mulVec ![(1 / 4 : ℝ), 3 / 4] 0 = 3 / 4 := by
    change ∑ j : Fin 2, antiCoordinationMatrix 0 j * ![(1 / 4 : ℝ), 3 / 4] j = 3 / 4
    rw [Fin.sum_univ_two]; norm_num
  rw [hmul] at h0; norm_num at h0

/-- Non-vacuity witness for `IsEvolutionarilyStableOn` on `simplexSet (Fin 2)`. -/
theorem exists_nontrivial_isEvolutionarilyStableOn :
    ∃ (π : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ),
      IsEvolutionarilyStableOn (simplexSet (Fin 2)) π x :=
  ⟨fun x y ↦ dotProduct x (antiCoordinationMatrix.mulVec y), uniformFinTwo,
    isEvolutionarilyStableOn_antiCoordination_uniform⟩

/-- Non-tautology witness for `IsEvolutionarilyStableOn` on `simplexSet (Fin 2)`. -/
theorem exists_nontrivial_not_isEvolutionarilyStableOn :
    ∃ (π : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ),
      x ∈ simplexSet (Fin 2) ∧ ¬ IsEvolutionarilyStableOn (simplexSet (Fin 2)) π x :=
  ⟨fun x y ↦ dotProduct x (antiCoordinationMatrix.mulVec y), Pi.single 0 1,
    single_mem_simplexSet 0, not_isEvolutionarilyStableOn_antiCoordination_single_zero⟩

/-- Non-vacuity witness for `IsMultiplayerESSAtLevelOn` on `simplexSet (Fin 2)`. -/
theorem exists_nontrivial_isMultiplayerESSAtLevelOn :
    ∃ (u : (Fin 2 → ℝ) → (Fin 1 → Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ),
      IsMultiplayerESSAtLevelOn (simplexSet (Fin 2)) u 1 x :=
  ⟨fun x opp ↦ dotProduct x (antiCoordinationMatrix.mulVec (opp 0)), uniformFinTwo,
    isMultiplayerESSAtLevelOn_one_antiCoordination_uniform⟩

/-- Non-tautology witness for `IsMultiplayerESSOn` on `simplexSet (Fin 2)`. -/
theorem exists_nontrivial_not_isMultiplayerESSOn :
    ∃ (u : (Fin 2 → ℝ) → (Fin 1 → Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ),
      x ∈ simplexSet (Fin 2) ∧ ¬ IsMultiplayerESSOn (simplexSet (Fin 2)) u x :=
  ⟨fun x opp ↦ dotProduct x (antiCoordinationMatrix.mulVec (opp 0)), Pi.single 0 1,
    single_mem_simplexSet 0, not_isMultiplayerESSOn_one_antiCoordination_single_zero⟩

/-- Non-vacuity witness for `IsReplicatorEquilibrium` on `simplexSet (Fin 2)`. -/
theorem exists_nontrivial_isReplicatorEquilibrium :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      x ∈ simplexSet (Fin 2) ∧ IsReplicatorEquilibrium P x :=
  ⟨antiCoordinationMatrix, uniformFinTwo, uniformFinTwo_mem_simplexSet,
    isReplicatorEquilibrium_antiCoordination_uniform⟩

/-- Non-tautology witness for `IsReplicatorEquilibrium` on `simplexSet (Fin 2)`. -/
theorem exists_nontrivial_not_isReplicatorEquilibrium :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      x ∈ simplexSet (Fin 2) ∧ ¬ IsReplicatorEquilibrium P x := by
  refine ⟨antiCoordinationMatrix, ![(1 / 4 : ℝ), 3 / 4], ?_,
    not_isReplicatorEquilibrium_antiCoordination_quarter⟩
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  rw [Fin.sum_univ_two]; norm_num

end Witnesses

end GameTheory
