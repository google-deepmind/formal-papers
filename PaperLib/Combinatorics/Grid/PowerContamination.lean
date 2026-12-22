module

public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Combinatorics.Enumerative.Schroder
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Closure

/-!
# Power Contamination on Rectangular Grid Graphs

This module develops the power contamination model on finite rectangular grids
$\mathrm{Fin}\,n \times \mathrm{Fin}\,m$ (`Combinatorics.Grid.rectGridGraph` $n$ $m$), introduced by
Ainouche and Bouroubi (2021) as a geometric cellular-automaton variant of graph power domination.

## Main declarations

- **Neighborhoods and local threat rules**:
  `Combinatorics.Grid.gridChebyshevDist`, `Combinatorics.Grid.mooreNeighborhood`,
  `Combinatorics.Grid.vonNeumannNeighborhood`, `Combinatorics.Grid.IsPowerThreatenedBy`,
  `Combinatorics.Grid.IsPowerContamRulePair`, `Combinatorics.Grid.isPowerThreatenedBy_iff_rulePair`.
- **Closure operator and computable propagation**:
  `Combinatorics.Grid.IsPowerContamClosed`, `Combinatorics.Grid.powerContamStep`,
  `Combinatorics.Grid.powerContamClosure`, `Combinatorics.Grid.powerContamStepFinset`,
  `Combinatorics.Grid.powerContamClosureFinset`, `Combinatorics.Grid.coe_powerContamClosureFinset`,
  `Combinatorics.Grid.gridContaminatesBool`, `Combinatorics.Grid.gridContaminatesBool_iff`.
- **Extremal parameters and optimal configurations**:
  `Combinatorics.Grid.IsPowerContaminatingSet`, `Combinatorics.Grid.IsPowerContaminatingFinset`,
  `Combinatorics.Grid.powerContamNumber`, `Combinatorics.Grid.IsOptimalPowerContamSet`,
  `Combinatorics.Grid.IsOptimalPowerContamFinset`, `Combinatorics.Grid.optimalPowerContamCount`.
- **Grid symmetries and subgrid monotonicity**:
  `Combinatorics.Grid.powerContamClosure_image_swap`, `Combinatorics.Grid.powerContamNumber_comm`,
  `Combinatorics.Grid.optimalPowerContamCount_comm`,
  `Combinatorics.Grid.powerContamClosure_image_revRow`,
  `Combinatorics.Grid.powerContamClosure_image_revCol`,
  `Combinatorics.Grid.gridSubgridEmbed`,
  `Combinatorics.Grid.image_powerContamClosure_subgridEmbed_subset`,
  `Combinatorics.Grid.range_subgridEmbed_subset_powerContamClosure`.
- **Canonical open enumerative conjectures** (under standard Lean axioms as `Prop` predicates):
  `Combinatorics.Grid.PowerContamTwoRowOddCountConjecture`,
  `Combinatorics.Grid.PowerContamOddSquareSchroderConjecture`, together with base-case verifications
  `Combinatorics.Grid.optimalPowerContamCount_two_three` and
  `Combinatorics.Grid.optimalPowerContamCount_three_three`.

## References

* El-Mehdi Mehiri, Mohammed L. Nadji, *The Power Contamination Problem on Grids Revisited:
  Optimality, Combinatorics, and Links to Integer Sequences*, arXiv:2509.12756 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

/-! ### 1. Chebyshev Distance, Moore & von Neumann Neighborhoods, and Threat Rules -/

section NeighborhoodsAndRules

/-- The Chebyshev ($\ell_\infty$) distance $\max(|u_1 - v_1|, |u_2 - v_2|)$ between two cells of
$\mathrm{Fin}\,n \times \mathrm{Fin}\,m$. -/
def gridChebyshevDist {n m : ℕ} (u v : Fin n × Fin m) : ℕ :=
  max ((u.1 : ℤ) - v.1).natAbs ((u.2 : ℤ) - v.2).natAbs

lemma gridChebyshevDist_def {n m : ℕ} (u v : Fin n × Fin m) :
    gridChebyshevDist u v = max ((u.1 : ℤ) - v.1).natAbs ((u.2 : ℤ) - v.2).natAbs := by
  rfl

@[simp, grind =]
lemma gridChebyshevDist_self {n m : ℕ} (u : Fin n × Fin m) : gridChebyshevDist u u = 0 := by
  simp [gridChebyshevDist_def]

lemma gridChebyshevDist_comm {n m : ℕ} (u v : Fin n × Fin m) :
    gridChebyshevDist u v = gridChebyshevDist v u := by
  rw [gridChebyshevDist_def, gridChebyshevDist_def]; omega

@[simp, grind =]
lemma gridChebyshevDist_swap {n m : ℕ} (u v : Fin n × Fin m) :
    gridChebyshevDist u.swap v.swap = gridChebyshevDist u v := by
  rcases u with ⟨u₁, u₂⟩; rcases v with ⟨v₁, v₂⟩
  simp [gridChebyshevDist_def, max_comm]

/-- The open Moore ($8$-cell King) neighborhood of $u$ in $\mathrm{Fin}\,n \times \mathrm{Fin}\,m$,
consisting of all cells $v \ne u$ at Chebyshev distance at most $1$. -/
def mooreNeighborhood (n m : ℕ) (u : Fin n × Fin m) : Set (Fin n × Fin m) :=
  { v | v ≠ u ∧ gridChebyshevDist u v ≤ 1 }

lemma mooreNeighborhood_def (n m : ℕ) (u : Fin n × Fin m) :
    mooreNeighborhood n m u = { v | v ≠ u ∧ gridChebyshevDist u v ≤ 1 } := by
  rfl

@[simp, grind =]
lemma mem_mooreNeighborhood {n m : ℕ} {u v : Fin n × Fin m} :
    v ∈ mooreNeighborhood n m u ↔ v ≠ u ∧ gridChebyshevDist u v ≤ 1 := by
  rfl

/-- The open von Neumann ($4$-cell orthogonal) neighborhood of $u$ in
$\mathrm{Fin}\,n \times \mathrm{Fin}\,m$, defined as the neighbor set of $u$ in
`Combinatorics.Grid.rectGridGraph` $n$ $m$. -/
def vonNeumannNeighborhood (n m : ℕ) (u : Fin n × Fin m) : Set (Fin n × Fin m) :=
  (rectGridGraph n m).neighborSet u

lemma vonNeumannNeighborhood_def (n m : ℕ) (u : Fin n × Fin m) :
    vonNeumannNeighborhood n m u = (rectGridGraph n m).neighborSet u := by
  rfl

@[simp, grind =]
lemma mem_vonNeumannNeighborhood {n m : ℕ} {u v : Fin n × Fin m} :
    v ∈ vonNeumannNeighborhood n m u ↔ rectGridDist u v = 1 := by
  rfl

/-- Cell $u$ is threatened with power contamination by two distinct cells $v$ and $w$ if either
both $v$ and $w$ lie in the von Neumann neighborhood of $u$, or both $v$ and $w$ lie in the Moore
neighborhood of $u$ and their Moore neighborhoods intersect solely at $\{u\}$
(Ainouche and Bouroubi 2021). -/
def IsPowerThreatenedBy {n m : ℕ} (u v w : Fin n × Fin m) : Prop :=
  v ≠ w ∧
    ((v ∈ vonNeumannNeighborhood n m u ∧ w ∈ vonNeumannNeighborhood n m u) ∨
      (v ∈ mooreNeighborhood n m u ∧ w ∈ mooreNeighborhood n m u ∧
        mooreNeighborhood n m v ∩ mooreNeighborhood n m w = {u}))

lemma isPowerThreatenedBy_def {n m : ℕ} (u v w : Fin n × Fin m) :
    IsPowerThreatenedBy u v w ↔
      v ≠ w ∧
        ((v ∈ vonNeumannNeighborhood n m u ∧ w ∈ vonNeumannNeighborhood n m u) ∨
          (v ∈ mooreNeighborhood n m u ∧ w ∈ mooreNeighborhood n m u ∧
            mooreNeighborhood n m v ∩ mooreNeighborhood n m w = {u})) := by
  rfl

lemma IsPowerThreatenedBy.symm {n m : ℕ} {u v w : Fin n × Fin m}
    (h : IsPowerThreatenedBy u v w) : IsPowerThreatenedBy u w v := by
  rcases h with ⟨hvw, ⟨hv, hw⟩ | ⟨hv, hw, hint⟩⟩
  · exact ⟨hvw.symm, Or.inl ⟨hw, hv⟩⟩
  · exact ⟨hvw.symm, Or.inr ⟨hw, hv, Set.inter_comm _ _ ▸ hint⟩⟩

/-- Directed coordinate form of the eight elementary power contamination rules (opposite diagonals,
opposite orthogonal neighbors, and orthogonal corners around $u$). -/
def IsPowerContamRulePair {n m : ℕ} (u v w : Fin n × Fin m) : Prop :=
  ((v.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
      (w.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1) ∨
  ((v.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
      (w.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1) ∨
  ((v.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) ∧
      (w.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (w.2 : ℤ) = (u.2 : ℤ)) ∨
  ((v.1 : ℤ) = (u.1 : ℤ) ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
      (w.1 : ℤ) = (u.1 : ℤ) ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1) ∨
  ((v.1 : ℤ) = (u.1 : ℤ) ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
      (w.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (w.2 : ℤ) = (u.2 : ℤ)) ∨
  ((v.1 : ℤ) = (u.1 : ℤ) ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
      (w.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (w.2 : ℤ) = (u.2 : ℤ)) ∨
  ((v.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) ∧
      (w.1 : ℤ) = (u.1 : ℤ) ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1) ∨
  ((v.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) ∧
      (w.1 : ℤ) = (u.1 : ℤ) ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1)

lemma isPowerContamRulePair_def {n m : ℕ} (u v w : Fin n × Fin m) :
    IsPowerContamRulePair u v w ↔
      ((v.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
          (w.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1) ∨
      ((v.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
          (w.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1) ∨
      ((v.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) ∧
          (w.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (w.2 : ℤ) = (u.2 : ℤ)) ∨
      ((v.1 : ℤ) = (u.1 : ℤ) ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
          (w.1 : ℤ) = (u.1 : ℤ) ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1) ∨
      ((v.1 : ℤ) = (u.1 : ℤ) ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
          (w.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (w.2 : ℤ) = (u.2 : ℤ)) ∨
      ((v.1 : ℤ) = (u.1 : ℤ) ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
          (w.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (w.2 : ℤ) = (u.2 : ℤ)) ∨
      ((v.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) ∧
          (w.1 : ℤ) = (u.1 : ℤ) ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1) ∨
      ((v.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) ∧
          (w.1 : ℤ) = (u.1 : ℤ) ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1) := by
  rfl

private def IsOppDiagPair {n m : ℕ} (u v w : Fin n × Fin m) : Prop :=
  ((v.1 : ℤ) - u.1).natAbs = 1 ∧ ((v.2 : ℤ) - u.2).natAbs = 1 ∧
    (v.1 : ℤ) + w.1 = 2 * u.1 ∧ (v.2 : ℤ) + w.2 = 2 * u.2

private lemma rulePair_of_coords {n m : ℕ} {u v w : Fin n × Fin m} {di₁ dj₁ di₂ dj₂ : ℤ}
    (h1 : (v.1 : ℤ) = u.1 + di₁) (h2 : (v.2 : ℤ) = u.2 + dj₁)
    (h3 : (w.1 : ℤ) = u.1 + di₂) (h4 : (w.2 : ℤ) = u.2 + dj₂)
    (hcase : (di₁ = -1 ∧ dj₁ = -1 ∧ di₂ = 1 ∧ dj₂ = 1) ∨
      (di₁ = 1 ∧ dj₁ = -1 ∧ di₂ = -1 ∧ dj₂ = 1) ∨
      (di₁ = -1 ∧ dj₁ = 0 ∧ di₂ = 1 ∧ dj₂ = 0) ∨
      (di₁ = 0 ∧ dj₁ = -1 ∧ di₂ = 0 ∧ dj₂ = 1) ∨
      (di₁ = 0 ∧ dj₁ = -1 ∧ di₂ = -1 ∧ dj₂ = 0) ∨
      (di₁ = 0 ∧ dj₁ = -1 ∧ di₂ = 1 ∧ dj₂ = 0) ∨
      (di₁ = 1 ∧ dj₁ = 0 ∧ di₂ = 0 ∧ dj₂ = 1) ∨
      (di₁ = -1 ∧ dj₁ = 0 ∧ di₂ = 0 ∧ dj₂ = 1)) :
    IsPowerContamRulePair u v w := by
  rw [isPowerContamRulePair_def]
  rcases hcase with c | c | c | c | c | c | c | c
  · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
  · exact Or.inr <| Or.inl ⟨by omega, by omega, by omega, by omega⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega, by omega, by omega⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega, by omega, by omega⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨by omega, by omega, by omega, by omega⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨by omega, by omega, by omega, by omega⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨by omega, by omega, by omega, by omega⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr ⟨by omega, by omega, by omega, by omega⟩

private lemma step_one_cases {a b : ℤ} :
    (a - b).natAbs + 0 = 1 → b = a - 1 ∨ b = a + 1 := by omega

private lemma vn_step_cases {u1 u2 v1 v2 : ℤ}
    (hv : (u1 - v1).natAbs + (u2 - v2).natAbs = 1) :
    (v1 = u1 - 1 ∧ v2 = u2) ∨ (v1 = u1 + 1 ∧ v2 = u2) ∨
      (v1 = u1 ∧ v2 = u2 - 1) ∨ (v1 = u1 ∧ v2 = u2 + 1) := by
  by_cases h1 : (u1 - v1).natAbs = 0
  · have hv1 : v1 = u1 := by omega
    have h2 : (u2 - v2).natAbs + 0 = 1 := by omega
    rcases step_one_cases h2 with c | c
    · exact Or.inr (Or.inr (Or.inl ⟨hv1, c⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hv1, c⟩))
  · have h2 : (u2 - v2).natAbs = 0 := by omega
    have hv2 : v2 = u2 := by omega
    have h1' : (u1 - v1).natAbs + 0 = 1 := by omega
    rcases step_one_cases h1' with c | c
    · exact Or.inl ⟨c, hv2⟩
    · exact Or.inr (Or.inl ⟨c, hv2⟩)

private lemma vn_pair_to_rule {n m : ℕ} {u v w : Fin n × Fin m}
    (hne : v ≠ w) (hv : rectGridDist u v = 1) (hw : rectGridDist u w = 1) :
    IsPowerContamRulePair u v w ∨ IsPowerContamRulePair u w v := by
  rw [rectGridDist_def] at hv hw
  rcases vn_step_cases hv with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;>
    rcases vn_step_cases hw with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
  · exfalso; exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · exact Or.inl <| Or.inr <| Or.inr <| Or.inl ⟨hv1, hv2, hw1, hw2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hw1, hw2, hv1, hv2⟩
  · exact Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨hv1, hv2, hw1, hw2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hw1, hw2, hv1, hv2⟩
  · exfalso; exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hw1, hw2, hv1, hv2⟩
  · exact Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨hv1, hv2, hw1, hw2⟩
  · exact Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hv1, hv2, hw1, hw2⟩
  · exact Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hv1, hv2, hw1, hw2⟩
  · exfalso; exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · exact Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hv1, hv2, hw1, hw2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨hw1, hw2, hv1, hv2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨hw1, hw2, hv1, hv2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hw1, hw2, hv1, hv2⟩
  · exfalso; exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma rulePair_or_symm_iff_vn_or_oppDiag {n m : ℕ} {u v w : Fin n × Fin m} :
    (IsPowerContamRulePair u v w ∨ IsPowerContamRulePair u w v) ↔
      (v ≠ w ∧ rectGridDist u v = 1 ∧ rectGridDist u w = 1) ∨ IsOppDiagPair u v w := by
  have dir1 : ∀ {a b : Fin n × Fin m}, IsPowerContamRulePair u a b →
      (a ≠ b ∧ rectGridDist u a = 1 ∧ rectGridDist u b = 1) ∨ IsOppDiagPair u a b := by
    intro a b h
    rw [isPowerContamRulePair_def] at h
    rcases h with h | h | h | h | h | h | h | h
    · right; dsimp [IsOppDiagPair]; omega
    · right; dsimp [IsOppDiagPair]; omega
    all_goals
      left
      refine ⟨fun heq ↦ ?_, by rw [rectGridDist_def]; omega, by rw [rectGridDist_def]; omega⟩
      have h1 : (a.1 : ℤ) = b.1 := by rw [heq]
      have h2 : (a.2 : ℤ) = b.2 := by rw [heq]
      omega
  constructor
  · rintro (h | h)
    · exact dir1 h
    · rcases dir1 h with ⟨hne, h1, h2⟩ | ⟨hd1, hd2, hs1, hs2⟩
      · exact Or.inl ⟨hne.symm, h2, h1⟩
      · exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
  · rintro (⟨hne, hv, hw⟩ | ⟨hd1, hd2, hs1, hs2⟩)
    · exact vn_pair_to_rule hne hv hw
    · have c1 : (v.1 : ℤ) = u.1 - 1 ∨ (v.1 : ℤ) = u.1 + 1 := by omega
      have c2 : (v.2 : ℤ) = u.2 - 1 ∨ (v.2 : ℤ) = u.2 + 1 := by omega
      rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
      · exact Or.inl <| Or.inl ⟨c1, c2, by omega, by omega⟩
      · exact Or.inr <| Or.inr <| Or.inl ⟨by omega, by omega, c1, c2⟩
      · exact Or.inl <| Or.inr <| Or.inl ⟨c1, c2, by omega, by omega⟩
      · exact Or.inr <| Or.inl ⟨by omega, by omega, c1, c2⟩

private lemma exists_two_interval_bound {n a b c : ℕ}
    (hn : 2 ≤ n) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : ((a : ℤ) - b).natAbs ≤ 1)
    (hac : ((a : ℤ) - c).natAbs ≤ 1)
    (hbc : ((b : ℤ) - c).natAbs ≤ 1) :
    ∃ lo : ℕ, lo + 1 < n ∧
      (a = lo ∨ a = lo + 1) ∧ (b = lo ∨ b = lo + 1) ∧ (c = lo ∨ c = lo + 1) := by
  by_cases hsame : a = b ∧ b = c
  · by_cases h0 : a = 0
    · exact ⟨0, by omega, Or.inl h0, Or.inl (by omega), Or.inl (by omega)⟩
    · exact ⟨a - 1, by omega, Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
  · exact ⟨min a (min b c), by omega, by omega, by omega, by omega⟩

private lemma two_by_two_fourth_bit (u1 u2 v1 v2 w1 w2 : Fin 2)
    (hvu : (u1, u2) ≠ (v1, v2)) (hwu : (u1, u2) ≠ (w1, w2)) (hvw : (v1, v2) ≠ (w1, w2)) :
    ∃ r c : Fin 2, (r, c) ≠ (u1, u2) ∧ (r, c) ≠ (v1, v2) ∧ (r, c) ≠ (w1, w2) := by
  revert u1 u2 v1 v2 w1 w2
  decide

private lemma bit_sub_natAbs_le_one {lo x : ℕ} (hx : x = lo ∨ x = lo + 1) (b : Fin 2) :
    ((x : ℤ) - ↑(lo + b.val)).natAbs ≤ 1 := by
  have hb := b.isLt; omega

private lemma fourth_corner_of_two_by_two {n m u1 u2 v1 v2 w1 w2 rLo cLo : ℕ}
    (hrLo : rLo + 1 < n) (hcLo : cLo + 1 < m)
    (hur : u1 = rLo ∨ u1 = rLo + 1) (hvr : v1 = rLo ∨ v1 = rLo + 1)
    (hwr : w1 = rLo ∨ w1 = rLo + 1)
    (huc : u2 = cLo ∨ u2 = cLo + 1) (hvc : v2 = cLo ∨ v2 = cLo + 1)
    (hwc : w2 = cLo ∨ w2 = cLo + 1)
    (hvu : u1 ≠ v1 ∨ u2 ≠ v2) (hwu : u1 ≠ w1 ∨ u2 ≠ w2) (hvw : v1 ≠ w1 ∨ v2 ≠ w2) :
    ∃ r c : ℕ, r < n ∧ c < m ∧
      (r ≠ u1 ∨ c ≠ u2) ∧ (r ≠ v1 ∨ c ≠ v2) ∧ (r ≠ w1 ∨ c ≠ w2) ∧
      ((v1 : ℤ) - r).natAbs ≤ 1 ∧ ((v2 : ℤ) - c).natAbs ≤ 1 ∧
      ((w1 : ℤ) - r).natAbs ≤ 1 ∧ ((w2 : ℤ) - c).natAbs ≤ 1 := by
  let bu1 : Fin 2 := ⟨u1 - rLo, by rcases hur with rfl | rfl <;> omega⟩
  let bu2 : Fin 2 := ⟨u2 - cLo, by rcases huc with rfl | rfl <;> omega⟩
  let bv1 : Fin 2 := ⟨v1 - rLo, by rcases hvr with rfl | rfl <;> omega⟩
  let bv2 : Fin 2 := ⟨v2 - cLo, by rcases hvc with rfl | rfl <;> omega⟩
  let bw1 : Fin 2 := ⟨w1 - rLo, by rcases hwr with rfl | rfl <;> omega⟩
  let bw2 : Fin 2 := ⟨w2 - cLo, by rcases hwc with rfl | rfl <;> omega⟩
  have eq_of_bit {lo x y : ℕ} (hx : x = lo ∨ x = lo + 1) (hy : y = lo ∨ y = lo + 1)
      (he : x - lo = y - lo) : x = y := by omega
  have hbvu : (bu1, bu2) ≠ (bv1, bv2) := fun h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact hvu.elim (fun ne ↦ ne (eq_of_bit hur hvr (Fin.mk.inj h1)))
      (fun ne ↦ ne (eq_of_bit huc hvc (Fin.mk.inj h2)))
  have hbwu : (bu1, bu2) ≠ (bw1, bw2) := fun h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact hwu.elim (fun ne ↦ ne (eq_of_bit hur hwr (Fin.mk.inj h1)))
      (fun ne ↦ ne (eq_of_bit huc hwc (Fin.mk.inj h2)))
  have hbvw : (bv1, bv2) ≠ (bw1, bw2) := fun h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact hvw.elim (fun ne ↦ ne (eq_of_bit hvr hwr (Fin.mk.inj h1)))
      (fun ne ↦ ne (eq_of_bit hvc hwc (Fin.mk.inj h2)))
  obtain ⟨br, bc, hru, hrv, hrw⟩ := two_by_two_fourth_bit bu1 bu2 bv1 bv2 bw1 bw2 hbvu hbwu hbvw
  have hbr := br.isLt; have hbc := bc.isLt
  have ne_shift {x y : ℕ} {bx by_ : Fin 2} (hx : x = rLo ∨ x = rLo + 1)
      (hy : y = cLo ∨ y = cLo + 1) (hbx : bx.val = x - rLo) (hby : by_.val = y - cLo)
      (hne : (br, bc) ≠ (bx, by_)) : rLo + br.val ≠ x ∨ cLo + bc.val ≠ y := by
    by_contra hc; push Not at hc
    have e1 : br = bx := Fin.ext (by rw [hbx]; omega)
    have e2 : bc = by_ := Fin.ext (by rw [hby]; omega)
    exact hne (Prod.ext e1 e2)
  exact ⟨rLo + br.val, cLo + bc.val, by omega, by omega,
    ne_shift hur huc rfl rfl hru, ne_shift hvr hvc rfl rfl hrv, ne_shift hwr hwc rfl rfl hrw,
    bit_sub_natAbs_le_one hvr br, bit_sub_natAbs_le_one hvc bc,
    bit_sub_natAbs_le_one hwr br, bit_sub_natAbs_le_one hwc bc⟩

private lemma gap_two_endpoints {u v w : ℕ}
    (hv : ((u : ℤ) - v).natAbs ≤ 1) (hw : ((u : ℤ) - w).natAbs ≤ 1)
    (hd : ((v : ℤ) - w).natAbs = 2) :
    ((v : ℤ) - u).natAbs = 1 ∧ (v : ℤ) + w = 2 * u ∧ v ≠ u ∧ w ≠ u := by omega

private lemma other_col_of_adj {m u v w : ℕ} (hvM : ((u : ℤ) - v).natAbs ≤ 1)
    (hwM : ((u : ℤ) - w).natAbs ≤ 1) (hd : ((v : ℤ) - w).natAbs ≠ 2) (hne : v ≠ w)
    (hv : v < m) (hw : w < m) :
    v + w - u < m ∧ v + w - u ≠ u ∧
      ((v : ℤ) - ↑(v + w - u)).natAbs ≤ 1 ∧ ((w : ℤ) - ↑(v + w - u)).natAbs ≤ 1 := by omega

private lemma common_neighbor_row_gap_two {n m u1 u2 v1 v2 w1 w2 : ℕ}
    (hu1 : u1 < n) (hv2 : v2 < m) (hw2 : w2 < m)
    (hvM1 : ((u1 : ℤ) - v1).natAbs ≤ 1) (hvM2 : ((u2 : ℤ) - v2).natAbs ≤ 1)
    (hwM1 : ((u1 : ℤ) - w1).natAbs ≤ 1) (hwM2 : ((u2 : ℤ) - w2).natAbs ≤ 1)
    (hd1 : ((v1 : ℤ) - w1).natAbs = 2) (hd2 : ((v2 : ℤ) - w2).natAbs ≠ 2)
    (hvn : ¬ (((u1 : ℤ) - v1).natAbs + ((u2 : ℤ) - v2).natAbs = 1 ∧
      ((u1 : ℤ) - w1).natAbs + ((u2 : ℤ) - w2).natAbs = 1)) :
    ∃ r c : ℕ, r < n ∧ c < m ∧
      (r ≠ u1 ∨ c ≠ u2) ∧ (r ≠ v1 ∨ c ≠ v2) ∧ (r ≠ w1 ∨ c ≠ w2) ∧
      ((v1 : ℤ) - r).natAbs ≤ 1 ∧ ((v2 : ℤ) - c).natAbs ≤ 1 ∧
      ((w1 : ℤ) - r).natAbs ≤ 1 ∧ ((w2 : ℤ) - c).natAbs ≤ 1 := by
  obtain ⟨_, _, hv1u, hw1u⟩ := gap_two_endpoints hvM1 hwM1 hd1
  have hv1d : ((v1 : ℤ) - u1).natAbs ≤ 1 := by omega
  have hw1d : ((w1 : ℤ) - u1).natAbs ≤ 1 := by omega
  by_cases hc_eq : v2 = w2
  · have hcu : v2 ≠ u2 := fun heq ↦ hvn ⟨by omega, by omega⟩
    exact ⟨u1, v2, hu1, hv2, Or.inr hcu, Or.inl hv1u.symm, Or.inl hw1u.symm,
      hv1d, by simp, hw1d, by simp [hc_eq]⟩
  · obtain ⟨hcm, hcu, hdv, hdw⟩ := other_col_of_adj hvM2 hwM2 hd2 hc_eq hv2 hw2
    exact ⟨u1, v2 + w2 - u2, hu1, hcm, Or.inr hcu, Or.inl hv1u.symm, Or.inl hw1u.symm,
      hv1d, hdv, hw1d, hdw⟩

private lemma le_one_of_ne_two {u v w : ℕ}
    (hv : ((u : ℤ) - v).natAbs ≤ 1) (hw : ((u : ℤ) - w).natAbs ≤ 1)
    (hd : ((v : ℤ) - w).natAbs ≠ 2) : ((v : ℤ) - w).natAbs ≤ 1 := by omega

private lemma two_le_of_three_pts {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n)
    (hne : a ≠ b ∨ a ≠ c ∨ b ≠ c) : 2 ≤ n := by omega

private lemma exists_second_common_moore_neighbor {n m u1 u2 v1 v2 w1 w2 : ℕ}
    (hu1 : u1 < n) (hu2 : u2 < m) (hv1 : v1 < n) (hv2 : v2 < m) (hw1 : w1 < n) (hw2 : w2 < m)
    (hvu : u1 ≠ v1 ∨ u2 ≠ v2) (hwu : u1 ≠ w1 ∨ u2 ≠ w2) (hvw : v1 ≠ w1 ∨ v2 ≠ w2)
    (hvM1 : ((u1 : ℤ) - v1).natAbs ≤ 1) (hvM2 : ((u2 : ℤ) - v2).natAbs ≤ 1)
    (hwM1 : ((u1 : ℤ) - w1).natAbs ≤ 1) (hwM2 : ((u2 : ℤ) - w2).natAbs ≤ 1)
    (hvn : ¬ (((u1 : ℤ) - v1).natAbs + ((u2 : ℤ) - v2).natAbs = 1 ∧
      ((u1 : ℤ) - w1).natAbs + ((u2 : ℤ) - w2).natAbs = 1))
    (hopp : ¬ (((v1 : ℤ) - u1).natAbs = 1 ∧ ((v2 : ℤ) - u2).natAbs = 1 ∧
      (v1 : ℤ) + w1 = 2 * u1 ∧ (v2 : ℤ) + w2 = 2 * u2)) :
    ∃ r c : ℕ, r < n ∧ c < m ∧
      (r ≠ u1 ∨ c ≠ u2) ∧ (r ≠ v1 ∨ c ≠ v2) ∧ (r ≠ w1 ∨ c ≠ w2) ∧
      ((v1 : ℤ) - r).natAbs ≤ 1 ∧ ((v2 : ℤ) - c).natAbs ≤ 1 ∧
      ((w1 : ℤ) - r).natAbs ≤ 1 ∧ ((w2 : ℤ) - c).natAbs ≤ 1 := by
  by_cases hd1 : ((v1 : ℤ) - w1).natAbs = 2
  · by_cases hd2 : ((v2 : ℤ) - w2).natAbs = 2
    · exfalso
      obtain ⟨e1, s1, _, _⟩ := gap_two_endpoints hvM1 hwM1 hd1
      obtain ⟨e2, s2, _, _⟩ := gap_two_endpoints hvM2 hwM2 hd2
      exact hopp ⟨e1, e2, s1, s2⟩
    · exact common_neighbor_row_gap_two hu1 hv2 hw2 hvM1 hvM2 hwM1 hwM2 hd1 hd2 hvn
  · by_cases hd2 : ((v2 : ℤ) - w2).natAbs = 2
    · obtain ⟨c, r, hcm, hrn, hcu, hcv, hcw, h2v, h1v, h2w, h1w⟩ :=
        common_neighbor_row_gap_two hu2 hv1 hw1 hvM2 hvM1 hwM2 hwM1 hd2 hd1
          (fun ⟨h1, h2⟩ ↦ hvn ⟨by omega, by omega⟩)
      exact ⟨r, c, hrn, hcm, hcu.symm, hcv.symm, hcw.symm, h1v, h2v, h1w, h2w⟩
    · have hner : u1 ≠ v1 ∨ u1 ≠ w1 ∨ v1 ≠ w1 := by
        by_contra hc; push Not at hc
        rcases hc with ⟨rfl, rfl, _⟩
        have hnec : u2 ≠ v2 ∧ u2 ≠ w2 ∧ v2 ≠ w2 :=
          ⟨hvu.resolve_left (not_not.mpr rfl), hwu.resolve_left (not_not.mpr rfl),
            hvw.resolve_left (not_not.mpr rfl)⟩
        exact hd2 (by omega)
      have hnec : u2 ≠ v2 ∨ u2 ≠ w2 ∨ v2 ≠ w2 := by
        by_contra hc; push Not at hc
        rcases hc with ⟨rfl, rfl, _⟩
        have : u1 ≠ v1 ∧ u1 ≠ w1 ∧ v1 ≠ w1 :=
          ⟨hvu.resolve_right (not_not.mpr rfl), hwu.resolve_right (not_not.mpr rfl),
            hvw.resolve_right (not_not.mpr rfl)⟩
        exact hd1 (by omega)
      obtain ⟨rLo, hrLo, hur, hvr, hwr⟩ := exists_two_interval_bound
        (two_le_of_three_pts hu1 hv1 hw1 hner) hu1 hv1 hw1 hvM1 hwM1
        (le_one_of_ne_two hvM1 hwM1 hd1)
      obtain ⟨cLo, hcLo, huc, hvc, hwc⟩ := exists_two_interval_bound
        (two_le_of_three_pts hu2 hv2 hw2 hnec) hu2 hv2 hw2 hvM2 hwM2
        (le_one_of_ne_two hvM2 hwM2 hd2)
      exact fourth_corner_of_two_by_two hrLo hcLo hur hvr hwr huc hvc hwc hvu hwu hvw

/-- Equivalence between `Combinatorics.Grid.IsPowerThreatenedBy` and the eight elementary
geometric contamination rules (up to swapping the two contaminating cells $v$ and $w$). -/
theorem isPowerThreatenedBy_iff_rulePair {n m : ℕ} {u v w : Fin n × Fin m} :
    IsPowerThreatenedBy u v w ↔ IsPowerContamRulePair u v w ∨ IsPowerContamRulePair u w v := by
  rw [rulePair_or_symm_iff_vn_or_oppDiag, isPowerThreatenedBy_def]
  constructor
  · rintro ⟨hvw, ⟨hv, hw⟩ | ⟨⟨hvu, hvM⟩, ⟨hwu, hwM⟩, hint⟩⟩
    · rw [mem_vonNeumannNeighborhood] at hv hw
      exact Or.inl ⟨hvw, hv, hw⟩
    · by_cases hvn : rectGridDist u v = 1 ∧ rectGridDist u w = 1
      · exact Or.inl ⟨hvw, hvn.1, hvn.2⟩
      · by_cases hopp : IsOppDiagPair u v w
        · exact Or.inr hopp
        · exfalso
          rw [gridChebyshevDist_def] at hvM hwM
          rw [rectGridDist_def, rectGridDist_def] at hvn
          dsimp [IsOppDiagPair] at hopp
          have hvu_p : u.1.val ≠ v.1.val ∨ u.2.val ≠ v.2.val := by
            by_contra hc; push Not at hc
            exact hvu (Prod.ext (Fin.ext hc.1.symm) (Fin.ext hc.2.symm))
          have hwu_p : u.1.val ≠ w.1.val ∨ u.2.val ≠ w.2.val := by
            by_contra hc; push Not at hc
            exact hwu (Prod.ext (Fin.ext hc.1.symm) (Fin.ext hc.2.symm))
          have hvw_p : v.1.val ≠ w.1.val ∨ v.2.val ≠ w.2.val := by
            by_contra hc; push Not at hc
            exact hvw (Prod.ext (Fin.ext hc.1) (Fin.ext hc.2))
          obtain ⟨r, c, hrn, hcm, hzu, hzv, hzw, hdv1, hdv2, hdw1, hdw2⟩ :=
            exists_second_common_moore_neighbor u.1.isLt u.2.isLt v.1.isLt v.2.isLt
              w.1.isLt w.2.isLt hvu_p hwu_p hvw_p (le_of_max_le_left hvM)
              (le_of_max_le_right hvM) (le_of_max_le_left hwM) (le_of_max_le_right hwM) hvn hopp
          let z : Fin n × Fin m := (⟨r, hrn⟩, ⟨c, hcm⟩)
          have hz_mem : z ∈ mooreNeighborhood n m v ∩ mooreNeighborhood n m w := by
            refine ⟨⟨fun h ↦ ?_, max_le hdv1 hdv2⟩, ⟨fun h ↦ ?_, max_le hdw1 hdw2⟩⟩
            · exact hzv.elim (fun h1 ↦ h1 (congrArg (fun p ↦ p.1.val) h))
                (fun h2 ↦ h2 (congrArg (fun p ↦ p.2.val) h))
            · exact hzw.elim (fun h1 ↦ h1 (congrArg (fun p ↦ p.1.val) h))
                (fun h2 ↦ h2 (congrArg (fun p ↦ p.2.val) h))
          rw [hint, Set.mem_singleton_iff] at hz_mem
          exact hzu.elim (fun h1 ↦ h1 (congrArg (fun p ↦ p.1.val) hz_mem))
            (fun h2 ↦ h2 (congrArg (fun p ↦ p.2.val) hz_mem))
  · rintro (⟨hne, hv, hw⟩ | ⟨hd1, hd2, hs1, hs2⟩)
    · exact ⟨hne, Or.inl ⟨hv, hw⟩⟩
    · refine ⟨fun hvw ↦ ?_, Or.inr ⟨⟨fun hvu ↦ ?_, max_le (by omega) (by omega)⟩,
        ⟨fun hwu ↦ ?_, max_le (by omega) (by omega)⟩, ?_⟩⟩
      · have := congrArg (fun p ↦ p.1.val) hvw; omega
      · have := congrArg (fun p ↦ p.1.val) hvu; omega
      · have := congrArg (fun p ↦ p.1.val) hwu; omega
      · ext z
        simp only [Set.mem_inter_iff, mem_mooreNeighborhood, gridChebyshevDist_def,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨⟨_, hzv⟩, ⟨_, hzw⟩⟩ ↦ ?_, ?_⟩
        · have := le_of_max_le_left hzv; have := le_of_max_le_right hzv
          have := le_of_max_le_left hzw; have := le_of_max_le_right hzw
          ext <;> omega
        · rintro rfl
          refine ⟨⟨fun hv ↦ ?_, max_le (by omega) (by omega)⟩,
            ⟨fun hw ↦ ?_, max_le (by omega) (by omega)⟩⟩
          · have := congrArg (fun p ↦ p.1.val) hv; omega
          · have := congrArg (fun p ↦ p.1.val) hw; omega

private lemma isPowerThreatenedBy_iff_vn_or_oppDiag {n m : ℕ} {u v w : Fin n × Fin m} :
    IsPowerThreatenedBy u v w ↔
      (v ≠ w ∧ rectGridDist u v = 1 ∧ rectGridDist u w = 1) ∨ IsOppDiagPair u v w :=
  isPowerThreatenedBy_iff_rulePair.trans rulePair_or_symm_iff_vn_or_oppDiag

/-- Every threatened cell $u$ lies inside the coordinate bounding box of its two contaminating
cells $v$ and $w$. -/
lemma isPowerThreatenedBy_bounding_box {n m : ℕ} {u v w : Fin n × Fin m}
    (h : IsPowerThreatenedBy u v w) :
    min v.1.val w.1.val ≤ u.1.val ∧ u.1.val ≤ max v.1.val w.1.val ∧
      min v.2.val w.2.val ≤ u.2.val ∧ u.2.val ≤ max v.2.val w.2.val := by
  have bound1 {a b c : ℕ} (h1 : ((a : ℤ) - b).natAbs ≤ 1) (h2 : ((a : ℤ) - c).natAbs ≤ 1)
      (hne : ¬ ((b + 1 < a ∧ c + 1 < a) ∨ (a + 1 < b ∧ a + 1 < c) ∨
        (b = c ∧ b ≠ a))) :
      min b c ≤ a ∧ a ≤ max b c := by omega
  rw [isPowerThreatenedBy_iff_vn_or_oppDiag] at h
  rcases h with ⟨hne, hv, hw⟩ | ⟨hd1, hd2, hs1, hs2⟩
  · rw [rectGridDist_def] at hv hw
    have hvw : v.1.val ≠ w.1.val ∨ v.2.val ≠ w.2.val := by
      by_contra hc; push Not at hc
      exact hne (Prod.ext (Fin.ext hc.1) (Fin.ext hc.2))
    have hb1 := bound1 (a := u.1.val) (b := v.1.val) (c := w.1.val)
      (by omega) (by omega) (by omega)
    have hb2 := bound1 (a := u.2.val) (b := v.2.val) (c := w.2.val)
      (by omega) (by omega) (by omega)
    exact ⟨hb1.1, hb1.2, hb2.1, hb2.2⟩
  · have hb1 := bound1 (a := u.1.val) (b := v.1.val) (c := w.1.val)
      (by omega) (by omega) (by omega)
    have hb2 := bound1 (a := u.2.val) (b := v.2.val) (c := w.2.val)
      (by omega) (by omega) (by omega)
    exact ⟨hb1.1, hb1.2, hb2.1, hb2.2⟩

end NeighborhoodsAndRules

/-! ### 2. Synchronous Step, Closure Operator, and Computable Propagation -/

section ClosureAndFinset

/-- A subset $X \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,m$ is closed under power
contamination if every cell threatened by two cells in $X$ already belongs to $X$. -/
def IsPowerContamClosed {n m : ℕ} (X : Set (Fin n × Fin m)) : Prop :=
  ∀ ⦃u v w : Fin n × Fin m⦄, v ∈ X → w ∈ X → IsPowerThreatenedBy u v w → u ∈ X

lemma isPowerContamClosed_def {n m : ℕ} (X : Set (Fin n × Fin m)) :
    IsPowerContamClosed X ↔
      ∀ ⦃u v w : Fin n × Fin m⦄, v ∈ X → w ∈ X → IsPowerThreatenedBy u v w → u ∈ X := by
  rfl

@[simp]
lemma isPowerContamClosed_univ (n m : ℕ) :
    IsPowerContamClosed (Set.univ : Set (Fin n × Fin m)) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

lemma isPowerContamClosed_sInter {n m : ℕ} (ℱ : Set (Set (Fin n × Fin m)))
    (hℱ : ∀ X ∈ ℱ, IsPowerContamClosed X) : IsPowerContamClosed (⋂₀ ℱ) :=
  fun _ _ _ hv hw hth X hX ↦ hℱ X hX (hv X hX) (hw X hX) hth

/-- One synchronous step of power contamination on $\mathrm{Fin}\,n \times \mathrm{Fin}\,m$. -/
def powerContamStep {n m : ℕ} (X : Set (Fin n × Fin m)) : Set (Fin n × Fin m) :=
  X ∪ { u | ∃ v ∈ X, ∃ w ∈ X, IsPowerThreatenedBy u v w }

lemma powerContamStep_def {n m : ℕ} (X : Set (Fin n × Fin m)) :
    powerContamStep X = X ∪ { u | ∃ v ∈ X, ∃ w ∈ X, IsPowerThreatenedBy u v w } := by
  rfl

@[simp, grind =]
lemma mem_powerContamStep {n m : ℕ} {X : Set (Fin n × Fin m)} {u : Fin n × Fin m} :
    u ∈ powerContamStep X ↔ u ∈ X ∨ ∃ v ∈ X, ∃ w ∈ X, IsPowerThreatenedBy u v w := by
  rfl

lemma subset_powerContamStep {n m : ℕ} (X : Set (Fin n × Fin m)) : X ⊆ powerContamStep X :=
  Set.subset_union_left

lemma powerContamStep_mono {n m : ℕ} : Monotone (@powerContamStep n m) := by
  intro X Y hXY u hu
  rcases hu with hu | ⟨v, hv, w, hw, hth⟩
  · exact Or.inl (hXY hu)
  · exact Or.inr ⟨v, hXY hv, w, hXY hw, hth⟩

lemma powerContamStep_eq_self_iff {n m : ℕ} {X : Set (Fin n × Fin m)} :
    powerContamStep X = X ↔ IsPowerContamClosed X := by
  constructor
  · intro h u v w hv hw hth
    rw [← h]; exact Or.inr ⟨v, hv, w, hw, hth⟩
  · intro h
    refine Set.Subset.antisymm ?_ (subset_powerContamStep X)
    rintro u (hu | ⟨v, hv, w, hw, hth⟩)
    · exact hu
    · exact h hv hw hth

/-- The power contamination closure operator $C(S)$ on subsets of
$\mathrm{Fin}\,n \times \mathrm{Fin}\,m$, sending each initial set $S$ to the least
power-contamination-closed superset of $S$. -/
def powerContamClosure (n m : ℕ) : ClosureOperator (Set (Fin n × Fin m)) :=
  ClosureOperator.ofCompletePred (@IsPowerContamClosed n m)
    (fun ℱ hℱ ↦ isPowerContamClosed_sInter ℱ hℱ)

lemma subset_powerContamClosure {n m : ℕ} (S : Set (Fin n × Fin m)) :
    S ⊆ powerContamClosure n m S :=
  (powerContamClosure n m).le_closure S

lemma isPowerContamClosed_powerContamClosure {n m : ℕ} (S : Set (Fin n × Fin m)) :
    IsPowerContamClosed (powerContamClosure n m S) :=
  (powerContamClosure n m).isClosed_closure S

lemma powerContamClosure_minimal {n m : ℕ} {S T : Set (Fin n × Fin m)}
    (hST : S ⊆ T) (hT : IsPowerContamClosed T) : powerContamClosure n m S ⊆ T :=
  (powerContamClosure n m).closure_min hST hT

lemma powerContamClosure_eq_self_of_closed {n m : ℕ} {X : Set (Fin n × Fin m)}
    (hX : IsPowerContamClosed X) : powerContamClosure n m X = X :=
  Set.Subset.antisymm (powerContamClosure_minimal Set.Subset.rfl hX) (subset_powerContamClosure X)

lemma mem_powerContamClosure_of_threatened {n m : ℕ} {S : Set (Fin n × Fin m)}
    {u v w : Fin n × Fin m} (hv : v ∈ powerContamClosure n m S)
    (hw : w ∈ powerContamClosure n m S) (hth : IsPowerThreatenedBy u v w) :
    u ∈ powerContamClosure n m S :=
  isPowerContamClosed_powerContamClosure S hv hw hth

lemma mem_powerContamClosure_of_rulePair {n m : ℕ} {S : Set (Fin n × Fin m)}
    {u v w : Fin n × Fin m} (hv : v ∈ powerContamClosure n m S)
    (hw : w ∈ powerContamClosure n m S) (hrule : IsPowerContamRulePair u v w) :
    u ∈ powerContamClosure n m S :=
  mem_powerContamClosure_of_threatened hv hw (isPowerThreatenedBy_iff_rulePair.mpr (Or.inl hrule))

/-- Coordinate-offset lookup on $\mathrm{Fin}\,n \times \mathrm{Fin}\,m$ used by the computable
Boolean propagation engine. -/
@[expose]
def gridCellAtOffset {n m : ℕ} (u : Fin n × Fin m) (di dj : ℤ) : Option (Fin n × Fin m) :=
  let r : ℤ := (u.1 : ℤ) + di
  let c : ℤ := (u.2 : ℤ) + dj
  if hr : 0 ≤ r ∧ r < n then
    if hc : 0 ≤ c ∧ c < m then
      some (⟨r.toNat, by omega⟩, ⟨c.toNat, by omega⟩)
    else none
  else none

private lemma gridCellAtOffset_eq_some_iff {n m : ℕ} {u v : Fin n × Fin m} {di dj : ℤ} :
    gridCellAtOffset u di dj = some v ↔
      (v.1 : ℤ) = (u.1 : ℤ) + di ∧ (v.2 : ℤ) = (u.2 : ℤ) + dj := by
  dsimp [gridCellAtOffset]
  split_ifs with hr hc
  · simp only [Option.some.injEq, Prod.ext_iff, Fin.ext_iff]
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    omega
  · simp only [false_iff]
    have hv2 := v.2.isLt; omega
  · simp only [false_iff]
    have hv1 := v.1.isLt; omega

/-- Boolean check of a single offset rule pair $(di_1, dj_1)$ and $(di_2, dj_2)$ around $u$. -/
@[expose]
def gridCheckOffsetBool {n m : ℕ} (p : Fin n × Fin m → Bool) (u : Fin n × Fin m)
    (di₁ dj₁ di₂ dj₂ : ℤ) : Bool :=
  match gridCellAtOffset u di₁ dj₁, gridCellAtOffset u di₂ dj₂ with
  | some v, some w => p v && p w
  | _, _ => false

private lemma gridCheckOffsetBool_eq_true_iff {n m : ℕ} {p : Fin n × Fin m → Bool}
    {u : Fin n × Fin m} {di₁ dj₁ di₂ dj₂ : ℤ} :
    gridCheckOffsetBool p u di₁ dj₁ di₂ dj₂ = true ↔
      ∃ v w : Fin n × Fin m, p v = true ∧ p w = true ∧
        (v.1 : ℤ) = (u.1 : ℤ) + di₁ ∧ (v.2 : ℤ) = (u.2 : ℤ) + dj₁ ∧
          (w.1 : ℤ) = (u.1 : ℤ) + di₂ ∧ (w.2 : ℤ) = (u.2 : ℤ) + dj₂ := by
  dsimp [gridCheckOffsetBool]
  cases h1 : gridCellAtOffset u di₁ dj₁ with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨v, _, _, _, hv1, hv2, _, _⟩
    have := gridCellAtOffset_eq_some_iff.mpr ⟨hv1, hv2⟩
    rw [h1] at this; cases this
  | some v =>
    cases h2 : gridCellAtOffset u di₂ dj₂ with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, w, _, _, _, _, hw1, hw2⟩
      have := gridCellAtOffset_eq_some_iff.mpr ⟨hw1, hw2⟩
      rw [h2] at this; cases this
    | some w =>
      rw [gridCellAtOffset_eq_some_iff] at h1 h2
      simp only [Bool.and_eq_true]
      constructor
      · rintro ⟨hv, hw⟩
        exact ⟨v, w, hv, hw, h1.1, h1.2, h2.1, h2.2⟩
      · rintro ⟨v', w', hv', hw', hv1, hv2, hw1, hw2⟩
        have hveq : v' = v := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        have hweq : w' = w := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        exact ⟨hveq ▸ hv', hweq ▸ hw'⟩

/-- Boolean check whether $u$ satisfies at least one of the eight power contamination rules under
indicator $p$. -/
@[expose]
def gridHasRuleBool {n m : ℕ} (p : Fin n × Fin m → Bool) (u : Fin n × Fin m) : Bool :=
  gridCheckOffsetBool p u (-1) (-1) 1 1 ||
  gridCheckOffsetBool p u 1 (-1) (-1) 1 ||
  gridCheckOffsetBool p u (-1) 0 1 0 ||
  gridCheckOffsetBool p u 0 (-1) 0 1 ||
  gridCheckOffsetBool p u 0 (-1) (-1) 0 ||
  gridCheckOffsetBool p u 0 (-1) 1 0 ||
  gridCheckOffsetBool p u 1 0 0 1 ||
  gridCheckOffsetBool p u (-1) 0 0 1

private lemma gridHasRuleBool_of_rulePair {n m : ℕ} {p : Fin n × Fin m → Bool}
    {u a b : Fin n × Fin m} (ha : p a = true) (hb : p b = true)
    (hr : IsPowerContamRulePair u a b) : gridHasRuleBool p u = true := by
  dsimp [gridHasRuleBool]
  simp only [Bool.or_eq_true, gridCheckOffsetBool_eq_true_iff]
  rw [isPowerContamRulePair_def] at hr
  rcases hr with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl
      ⟨a, b, ha, hb, by omega, by omega, by omega, by omega⟩
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
      ⟨a, b, ha, hb, by omega, by omega, by omega, by omega⟩
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
      ⟨a, b, ha, hb, by omega, by omega, by omega, by omega⟩
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr
      ⟨a, b, ha, hb, by omega, by omega, by omega, by omega⟩
  · exact Or.inl <| Or.inl <| Or.inl <| Or.inr
      ⟨a, b, ha, hb, by omega, by omega, by omega, by omega⟩
  · exact Or.inl <| Or.inl <| Or.inr
      ⟨a, b, ha, hb, by omega, by omega, by omega, by omega⟩
  · exact Or.inl <| Or.inr
      ⟨a, b, ha, hb, by omega, by omega, by omega, by omega⟩
  · exact Or.inr
      ⟨a, b, ha, hb, by omega, by omega, by omega, by omega⟩

private lemma gridHasRuleBool_eq_true_iff {n m : ℕ} {p : Fin n × Fin m → Bool}
    {u : Fin n × Fin m} :
    gridHasRuleBool p u = true ↔
      ∃ v w : Fin n × Fin m, p v = true ∧ p w = true ∧ IsPowerThreatenedBy u v w := by
  constructor
  · intro h
    dsimp [gridHasRuleBool] at h
    simp only [Bool.or_eq_true, gridCheckOffsetBool_eq_true_iff] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;>
    · rcases h with ⟨v, w, hv, hw, h1, h2, h3, h4⟩
      exact ⟨v, w, hv, hw, isPowerThreatenedBy_iff_rulePair.mpr
        (Or.inl (rulePair_of_coords h1 h2 h3 h4 (by omega)))⟩
  · rintro ⟨v, w, hv, hw, hth⟩
    exact (isPowerThreatenedBy_iff_rulePair.mp hth).elim
      (gridHasRuleBool_of_rulePair hv hw) (gridHasRuleBool_of_rulePair hw hv)

/-- One Boolean propagation step on indicator functions
$\mathrm{Fin}\,n \times \mathrm{Fin}\,m \to \mathrm{Bool}$. -/
@[expose]
def gridContamStepBool {n m : ℕ} (p : Fin n × Fin m → Bool) : Fin n × Fin m → Bool :=
  fun u ↦ p u || gridHasRuleBool p u

/-- Boolean propagation closure obtained by iterating `gridContamStepBool` $n \cdot m$ times. -/
@[expose]
def gridContamClosureBool {n m : ℕ} (p : Fin n × Fin m → Bool) : Fin n × Fin m → Bool :=
  (gridContamStepBool^[n * m]) p

/-- Pure-Boolean test checking whether indicator $p$ contaminates every cell of
$\mathrm{Fin}\,n \times \mathrm{Fin}\,m$ (reduces directly in the kernel via `decide`). -/
@[expose]
def gridContaminatesBool {n m : ℕ} (p : Fin n × Fin m → Bool) : Bool :=
  (List.finRange n).all fun i ↦ (List.finRange m).all fun j ↦ gridContamClosureBool p (i, j)

/-- Computable synchronous step of power contamination on finite cell sets. -/
def powerContamStepFinset {n m : ℕ} (S : Finset (Fin n × Fin m)) : Finset (Fin n × Fin m) :=
  S ∪ Finset.univ.filter (fun u ↦ gridHasRuleBool (fun x ↦ decide (x ∈ S)) u)

@[simp, grind =]
lemma coe_powerContamStepFinset {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    (powerContamStepFinset S : Set (Fin n × Fin m)) =
      powerContamStep (S : Set (Fin n × Fin m)) := by
  ext u
  simp only [powerContamStepFinset, Finset.coe_union, Finset.coe_filter, Finset.mem_univ,
    true_and, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, gridHasRuleBool_eq_true_iff,
    decide_eq_true_eq, powerContamStep_def]
  exact or_congr_right ⟨fun ⟨v, w, hv, hw, hth⟩ ↦ ⟨v, hv, w, hw, hth⟩,
    fun ⟨v, hv, w, hw, hth⟩ ↦ ⟨v, w, hv, hw, hth⟩⟩

lemma subset_powerContamStepFinset {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    S ⊆ powerContamStepFinset S :=
  Finset.subset_union_left

/-- Computable power contamination closure on `Finset (Fin n × Fin m)`, obtained by iterating
`powerContamStepFinset` $n \cdot m$ times. -/
def powerContamClosureFinset {n m : ℕ} (S : Finset (Fin n × Fin m)) : Finset (Fin n × Fin m) :=
  (powerContamStepFinset^[n * m]) S

private lemma fixed_iterate_of_inflationary {α : Type*} [Fintype α]
    (f : Finset α → Finset α) (hf : ∀ X, X ⊆ f X) (S : Finset α) :
    f ((f^[Fintype.card α]) S) = (f^[Fintype.card α]) S := by
  by_contra hne
  have hstrict : ∀ t ≤ Fintype.card α, t ≤ ((f^[t]) S).card := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hsub : (f^[t]) S ⊆ (f^[t + 1]) S := by rw [Function.iterate_succ_apply']; exact hf _
      by_cases heq : (f^[t + 1]) S = (f^[t]) S
      · exfalso
        have hstep : f ((f^[t]) S) = (f^[t]) S := by
          simpa only [Function.iterate_succ_apply'] using heq
        have hconst : ∀ k, (f^[t + k]) S = (f^[t]) S := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ihk => rw [← Nat.add_assoc, Function.iterate_succ_apply', ihk, hstep]
        have hcard : (f^[Fintype.card α]) S = (f^[t]) S := by
          simpa [Nat.add_sub_of_le (by omega : t ≤ Fintype.card α)] using
            hconst (Fintype.card α - t)
        exact hne (by rw [hcard, hstep])
      · have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm heq⟩)
        have iht := ih (by omega); omega
  have huniv : (f^[Fintype.card α]) S = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (hstrict _ le_rfl))
  exact hne (by rw [huniv]; exact Finset.eq_univ_of_forall fun x ↦ hf _ (Finset.mem_univ x))

/-- Coercion from `powerContamClosureFinset` agrees with the set-theoretic closure operator
`powerContamClosure`. -/
@[simp, grind =]
theorem coe_powerContamClosureFinset {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    (powerContamClosureFinset S : Set (Fin n × Fin m)) =
      powerContamClosure n m (S : Set (Fin n × Fin m)) := by
  have hcard : Fintype.card (Fin n × Fin m) = n * m := by simp
  apply Set.Subset.antisymm
  · suffices ∀ t, (((powerContamStepFinset^[t]) S : Finset (Fin n × Fin m)) :
        Set (Fin n × Fin m)) ⊆ powerContamClosure n m (S : Set (Fin n × Fin m)) from this (n * m)
    intro t; induction t with
    | zero => exact subset_powerContamClosure _
    | succ t ih =>
      rw [Function.iterate_succ_apply', coe_powerContamStepFinset]
      rintro u (hu | ⟨v, hv, w, hw, hth⟩)
      · exact ih hu
      · exact mem_powerContamClosure_of_threatened (ih hv) (ih hw) hth
  · refine powerContamClosure_minimal ?_ ?_
    · suffices ∀ t, S ⊆ (powerContamStepFinset^[t]) S from Finset.coe_subset.mpr (this (n * m))
      intro t; induction t with
      | zero => exact Finset.Subset.rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply']; exact ih.trans (subset_powerContamStepFinset _)
    · rw [← powerContamStep_eq_self_iff, ← coe_powerContamStepFinset]; congr 1
      dsimp [powerContamClosureFinset]; rw [← hcard]
      exact fixed_iterate_of_inflationary powerContamStepFinset subset_powerContamStepFinset S

private lemma iterate_gridContamStepBool_iff {n m : ℕ} (p : Fin n × Fin m → Bool) (t : ℕ) :
    ∀ u, ((gridContamStepBool^[t]) p u = true ↔
      u ∈ ((powerContamStepFinset^[t]) (Finset.univ.filter fun x ↦ p x = true))) := by
  induction t with
  | zero => intro u; simp
  | succ t ih =>
    intro u
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp [gridContamStepBool, powerContamStepFinset]
    simp only [Bool.or_eq_true, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ih]
    have hfun : (fun x ↦ decide (x ∈ (powerContamStepFinset^[t])
        (Finset.univ.filter fun y ↦ p y = true))) = (gridContamStepBool^[t]) p := by
      ext x
      by_cases hx : (gridContamStepBool^[t]) p x = true
      · simp [hx, (ih x).mp hx]
      · simp [Bool.eq_false_iff.mpr hx, mt (ih x).mpr hx]
    rw [hfun]

lemma gridContamClosureBool_eq_true_iff {n m : ℕ} (p : Fin n × Fin m → Bool)
    (u : Fin n × Fin m) :
    gridContamClosureBool p u = true ↔ u ∈ powerContamClosure n m { x | p x = true } := by
  dsimp [gridContamClosureBool]
  let S₀ : Finset (Fin n × Fin m) := Finset.univ.filter fun x ↦ p x = true
  have h1 : (gridContamStepBool^[n * m]) p u = true ↔ u ∈ powerContamClosureFinset S₀ :=
    iterate_gridContamStepBool_iff p (n * m) u
  have hS₀ : (S₀ : Set (Fin n × Fin m)) = { x | p x = true } := by ext x; simp [S₀]
  rw [h1, ← Finset.mem_coe, coe_powerContamClosureFinset, hS₀]

end ClosureAndFinset

/-! ### 3. Contaminating Sets, Power Contamination Number, and Optimal Solutions -/

section ExtremalParameters

/-- A subset $S \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,m$ is a power contaminating set if
its power contamination closure is the entire grid. -/
def IsPowerContaminatingSet {n m : ℕ} (S : Set (Fin n × Fin m)) : Prop :=
  powerContamClosure n m S = Set.univ

lemma isPowerContaminatingSet_def {n m : ℕ} (S : Set (Fin n × Fin m)) :
    IsPowerContaminatingSet S ↔ powerContamClosure n m S = Set.univ := by rfl

@[grind =]
lemma isPowerContaminatingSet_iff_forall {n m : ℕ} {S : Set (Fin n × Fin m)} :
    IsPowerContaminatingSet S ↔ ∀ u : Fin n × Fin m, u ∈ powerContamClosure n m S :=
  Set.eq_univ_iff_forall

lemma isPowerContaminatingSet_univ (n m : ℕ) :
    IsPowerContaminatingSet (Set.univ : Set (Fin n × Fin m)) :=
  Set.eq_univ_of_subset (subset_powerContamClosure _) rfl

lemma IsPowerContaminatingSet.mono {n m : ℕ} {S T : Set (Fin n × Fin m)}
    (hS : IsPowerContaminatingSet S) (hST : S ⊆ T) : IsPowerContaminatingSet T :=
  Set.eq_univ_of_subset ((powerContamClosure n m).monotone hST) hS

/-- Exact bridge between the pure-Boolean kernel checker `gridContaminatesBool` and
`IsPowerContaminatingSet`. -/
theorem gridContaminatesBool_iff {n m : ℕ} (p : Fin n × Fin m → Bool) :
    gridContaminatesBool p = true ↔ IsPowerContaminatingSet { x | p x = true } := by
  simp [gridContaminatesBool, gridContamClosureBool_eq_true_iff, isPowerContaminatingSet_iff_forall,
    Prod.forall]

/-- Finite-set version of `IsPowerContaminatingSet`, equipped with computable decidability. -/
def IsPowerContaminatingFinset {n m : ℕ} (S : Finset (Fin n × Fin m)) : Prop :=
  powerContamClosureFinset S = Finset.univ

lemma isPowerContaminatingFinset_def {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    IsPowerContaminatingFinset S ↔ powerContamClosureFinset S = Finset.univ := by rfl

instance instDecidableIsPowerContaminatingFinset {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    Decidable (IsPowerContaminatingFinset S) :=
  inferInstanceAs (Decidable (powerContamClosureFinset S = Finset.univ))

@[simp, grind =]
lemma isPowerContaminatingFinset_iff_coe {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    IsPowerContaminatingFinset S ↔ IsPowerContaminatingSet (S : Set (Fin n × Fin m)) := by
  rw [isPowerContaminatingFinset_def, isPowerContaminatingSet_def,
    ← coe_powerContamClosureFinset, ← Finset.coe_univ, Finset.coe_inj]

lemma gridContaminatesBool_finset_iff {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    gridContaminatesBool (fun x ↦ decide (x ∈ S)) = true ↔ IsPowerContaminatingFinset S := by
  rw [gridContaminatesBool_iff, isPowerContaminatingFinset_iff_coe]; simp

lemma isPowerContaminatingFinset_univ (n m : ℕ) :
    IsPowerContaminatingFinset (Finset.univ : Finset (Fin n × Fin m)) := by
  rw [isPowerContaminatingFinset_iff_coe, Finset.coe_univ]; exact isPowerContaminatingSet_univ n m

/-- The power contamination number $\gamma_c(G(n, m))$: minimum cardinality of a power
contaminating subset of $\mathrm{Fin}\,n \times \mathrm{Fin}\,m$. -/
noncomputable def powerContamNumber (n m : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset (Fin n × Fin m), IsPowerContaminatingFinset S ∧ S.card = k }

lemma powerContamNumber_def (n m : ℕ) :
    powerContamNumber n m =
      sInf { k : ℕ | ∃ S : Finset (Fin n × Fin m), IsPowerContaminatingFinset S ∧ S.card = k } := by
  rfl

lemma exists_isPowerContaminatingFinset_card_eq (n m : ℕ) :
    ∃ S : Finset (Fin n × Fin m), IsPowerContaminatingFinset S ∧ S.card = powerContamNumber n m :=
  Nat.sInf_mem (s := { k : ℕ | ∃ S : Finset (Fin n × Fin m),
      IsPowerContaminatingFinset S ∧ S.card = k })
    ⟨(Finset.univ : Finset (Fin n × Fin m)).card,
      ⟨Finset.univ, isPowerContaminatingFinset_univ n m, rfl⟩⟩

lemma powerContamNumber_le_card_of_isPowerContaminatingFinset {n m : ℕ}
    {S : Finset (Fin n × Fin m)} (hS : IsPowerContaminatingFinset S) :
    powerContamNumber n m ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

lemma powerContamNumber_le_ncard_of_isPowerContaminatingSet {n m : ℕ}
    {S : Set (Fin n × Fin m)} (hS : IsPowerContaminatingSet S) :
    powerContamNumber n m ≤ S.ncard := by
  classical
  have hF : IsPowerContaminatingFinset S.toFinset := by
    rw [isPowerContaminatingFinset_iff_coe, Set.coe_toFinset]; exact hS
  simpa [Set.ncard_eq_toFinset_card'] using
    powerContamNumber_le_card_of_isPowerContaminatingFinset hF

lemma powerContamNumber_eq_iff {n m k : ℕ} :
    powerContamNumber n m = k ↔
      (∃ S : Finset (Fin n × Fin m), IsPowerContaminatingFinset S ∧ S.card = k) ∧
        ∀ S : Finset (Fin n × Fin m), IsPowerContaminatingFinset S → k ≤ S.card := by
  constructor
  · rintro rfl
    exact ⟨exists_isPowerContaminatingFinset_card_eq n m,
      fun S hS ↦ powerContamNumber_le_card_of_isPowerContaminatingFinset hS⟩
  · rintro ⟨⟨S, hS, rfl⟩, hmin⟩
    apply le_antisymm (powerContamNumber_le_card_of_isPowerContaminatingFinset hS)
    obtain ⟨T, hT, hTcard⟩ := exists_isPowerContaminatingFinset_card_eq n m
    exact hTcard ▸ hmin T hT

/-- A subset $S \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,m$ is an optimal power contaminating
set if it contaminates the whole grid and has cardinality $\gamma_c(G(n, m))$. -/
def IsOptimalPowerContamSet {n m : ℕ} (S : Set (Fin n × Fin m)) : Prop :=
  IsPowerContaminatingSet S ∧ S.ncard = powerContamNumber n m

lemma isOptimalPowerContamSet_def {n m : ℕ} (S : Set (Fin n × Fin m)) :
    IsOptimalPowerContamSet S ↔ IsPowerContaminatingSet S ∧ S.ncard = powerContamNumber n m := by
  rfl

/-- Finite-set version of `IsOptimalPowerContamSet`. -/
def IsOptimalPowerContamFinset {n m : ℕ} (S : Finset (Fin n × Fin m)) : Prop :=
  IsPowerContaminatingFinset S ∧ S.card = powerContamNumber n m

lemma isOptimalPowerContamFinset_def {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    IsOptimalPowerContamFinset S ↔
      IsPowerContaminatingFinset S ∧ S.card = powerContamNumber n m := by rfl

@[simp, grind =]
lemma isOptimalPowerContamFinset_iff_coe {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    IsOptimalPowerContamFinset S ↔ IsOptimalPowerContamSet (S : Set (Fin n × Fin m)) := by
  rw [isOptimalPowerContamFinset_def, isOptimalPowerContamSet_def,
    isPowerContaminatingFinset_iff_coe, Set.ncard_coe_finset]

/-- The number $\alpha_{n, m}$ of optimal power contaminating subsets of
$\mathrm{Fin}\,n \times \mathrm{Fin}\,m$. -/
noncomputable def optimalPowerContamCount (n m : ℕ) : ℕ :=
  ((Finset.univ.powersetCard (powerContamNumber n m)).filter
    (@IsPowerContaminatingFinset n m)).card

lemma optimalPowerContamCount_def (n m : ℕ) :
    optimalPowerContamCount n m =
      ((Finset.univ.powersetCard (powerContamNumber n m)).filter
        (@IsPowerContaminatingFinset n m)).card := by rfl

lemma optimalPowerContamCount_eq_card_filter_univ (n m : ℕ)
    [DecidablePred (@IsOptimalPowerContamFinset n m)] :
    optimalPowerContamCount n m =
      (Finset.univ.filter (@IsOptimalPowerContamFinset n m)).card := by
  rw [optimalPowerContamCount_def]
  refine Finset.card_bij (fun S _ ↦ S) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isOptimalPowerContamFinset_def S).mpr ⟨hS.2, hS.1.2⟩⟩
  · intro S hS
    rw [Finset.mem_filter, isOptimalPowerContamFinset_def] at hS
    exact ⟨S, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS.2.2⟩, hS.2.1⟩, rfl⟩

end ExtremalParameters

/-! ### 4. Grid Symmetries and Contiguous Subgrid Monotonicity -/

section SymmetriesAndSubgrids

@[simp, grind =]
lemma isPowerThreatenedBy_swap {n m : ℕ} {u v w : Fin n × Fin m} :
    IsPowerThreatenedBy u.swap v.swap w.swap ↔ IsPowerThreatenedBy u v w := by
  have one : ∀ {a b : ℕ} {x y z : Fin a × Fin b},
      IsPowerThreatenedBy x y z → IsPowerThreatenedBy x.swap y.swap z.swap := by
    intro a b x y z h
    rw [isPowerThreatenedBy_iff_vn_or_oppDiag] at h ⊢
    rcases h with ⟨hne, hv, hw⟩ | ⟨hd1, hd2, hs1, hs2⟩
    · exact Or.inl ⟨fun heq ↦ hne (Prod.swap_injective heq), by simpa using hv, by simpa using hw⟩
    · exact Or.inr ⟨hd2, hd1, hs2, hs1⟩
  exact ⟨fun h ↦ by simpa using one h, one⟩

/-- Row-reversal involution $(i, j) \mapsto (\mathrm{rev}\,i, j)$ on
$\mathrm{Fin}\,n \times \mathrm{Fin}\,m$. -/
def gridRevRow {n m : ℕ} (u : Fin n × Fin m) : Fin n × Fin m := (u.1.rev, u.2)

@[simp, grind =]
lemma gridRevRow_fst {n m : ℕ} (u : Fin n × Fin m) : (gridRevRow u).1 = u.1.rev := by rfl

@[simp, grind =]
lemma gridRevRow_snd {n m : ℕ} (u : Fin n × Fin m) : (gridRevRow u).2 = u.2 := by rfl

@[simp, grind =]
lemma gridRevRow_involutive {n m : ℕ} (u : Fin n × Fin m) : gridRevRow (gridRevRow u) = u := by
  ext <;> simp

lemma gridRevRow_injective (n m : ℕ) : Function.Injective (@gridRevRow n m) :=
  Function.Involutive.injective gridRevRow_involutive

/-- Column-reversal involution $(i, j) \mapsto (i, \mathrm{rev}\,j)$ on
$\mathrm{Fin}\,n \times \mathrm{Fin}\,m$. -/
def gridRevCol {n m : ℕ} (u : Fin n × Fin m) : Fin n × Fin m := (u.1, u.2.rev)

@[simp, grind =]
lemma gridRevCol_fst {n m : ℕ} (u : Fin n × Fin m) : (gridRevCol u).1 = u.1 := by rfl

@[simp, grind =]
lemma gridRevCol_snd {n m : ℕ} (u : Fin n × Fin m) : (gridRevCol u).2 = u.2.rev := by rfl

@[simp, grind =]
lemma gridRevCol_involutive {n m : ℕ} (u : Fin n × Fin m) : gridRevCol (gridRevCol u) = u := by
  ext <;> simp

lemma gridRevCol_injective (n m : ℕ) : Function.Injective (@gridRevCol n m) :=
  Function.Involutive.injective gridRevCol_involutive

@[simp, grind =]
lemma isPowerThreatenedBy_revRow {n m : ℕ} {u v w : Fin n × Fin m} :
    IsPowerThreatenedBy (gridRevRow u) (gridRevRow v) (gridRevRow w) ↔
      IsPowerThreatenedBy u v w := by
  have one : ∀ {x y z : Fin n × Fin m},
      IsPowerThreatenedBy x y z →
        IsPowerThreatenedBy (gridRevRow x) (gridRevRow y) (gridRevRow z) := by
    intro x y z h
    have hx := x.1.isLt; have hy := y.1.isLt; have hz := z.1.isLt
    rw [isPowerThreatenedBy_iff_vn_or_oppDiag] at h ⊢
    rcases h with ⟨hne, hv, hw⟩ | ⟨hd1, hd2, hs1, hs2⟩
    · refine Or.inl ⟨fun heq ↦ hne (gridRevRow_injective n m heq), ?_, ?_⟩
      · rw [rectGridDist_def] at hv ⊢; simp only [gridRevRow_fst, gridRevRow_snd, Fin.val_rev]
        omega
      · rw [rectGridDist_def] at hw ⊢; simp only [gridRevRow_fst, gridRevRow_snd, Fin.val_rev]
        omega
    · dsimp [IsOppDiagPair]; simp only [gridRevRow_fst, gridRevRow_snd, Fin.val_rev]
      exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
  exact ⟨fun h ↦ by simpa using one h, one⟩

@[simp, grind =]
lemma isPowerThreatenedBy_revCol {n m : ℕ} {u v w : Fin n × Fin m} :
    IsPowerThreatenedBy (gridRevCol u) (gridRevCol v) (gridRevCol w) ↔
      IsPowerThreatenedBy u v w := by
  have hswap : ∀ p : Fin n × Fin m, (gridRevCol p).swap = gridRevRow p.swap := fun p ↦ by
    ext <;> simp
  rw [← isPowerThreatenedBy_swap, hswap u, hswap v, hswap w, isPowerThreatenedBy_revRow,
    isPowerThreatenedBy_swap]

private lemma powerContamClosure_image_equiv {n₁ m₁ n₂ m₂ : ℕ}
    (e : Fin n₁ × Fin m₁ ≃ Fin n₂ × Fin m₂)
    (he : ∀ u v w, IsPowerThreatenedBy (e u) (e v) (e w) ↔ IsPowerThreatenedBy u v w)
    (S : Set (Fin n₁ × Fin m₁)) :
    powerContamClosure n₂ m₂ (e '' S) = e '' powerContamClosure n₁ m₁ S := by
  apply Set.Subset.antisymm
  · refine powerContamClosure_minimal (Set.image_mono (subset_powerContamClosure S)) ?_
    rintro x _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ hth
    obtain ⟨u, rfl⟩ := e.surjective x
    exact ⟨u, mem_powerContamClosure_of_threatened hv hw ((he u v w).mp hth), rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine powerContamClosure_minimal (T := e ⁻¹' powerContamClosure n₂ m₂ (e '' S))
      (fun x hx ↦ subset_powerContamClosure _ ⟨x, hx, rfl⟩)
      (fun x y z hy hz hth ↦ mem_powerContamClosure_of_threatened hy hz ((he x y z).mpr hth)) hu

/-- Transpose equivariance of `powerContamClosure` under coordinate swap. -/
theorem powerContamClosure_image_swap {n m : ℕ} (S : Set (Fin n × Fin m)) :
    powerContamClosure m n (Prod.swap '' S) = Prod.swap '' powerContamClosure n m S :=
  powerContamClosure_image_equiv (Equiv.prodComm (Fin n) (Fin m))
    (fun _ _ _ ↦ isPowerThreatenedBy_swap) S

/-- Row-reversal equivariance of `powerContamClosure`. -/
theorem powerContamClosure_image_revRow {n m : ℕ} (S : Set (Fin n × Fin m)) :
    powerContamClosure n m (gridRevRow '' S) = gridRevRow '' powerContamClosure n m S :=
  powerContamClosure_image_equiv
    ⟨gridRevRow, gridRevRow, gridRevRow_involutive, gridRevRow_involutive⟩
    (fun _ _ _ ↦ isPowerThreatenedBy_revRow) S

/-- Column-reversal equivariance of `powerContamClosure`. -/
theorem powerContamClosure_image_revCol {n m : ℕ} (S : Set (Fin n × Fin m)) :
    powerContamClosure n m (gridRevCol '' S) = gridRevCol '' powerContamClosure n m S :=
  powerContamClosure_image_equiv
    ⟨gridRevCol, gridRevCol, gridRevCol_involutive, gridRevCol_involutive⟩
    (fun _ _ _ ↦ isPowerThreatenedBy_revCol) S

private lemma isPowerContaminatingSet_image_equiv {n₁ m₁ n₂ m₂ : ℕ}
    (e : Fin n₁ × Fin m₁ ≃ Fin n₂ × Fin m₂)
    (he : ∀ u v w, IsPowerThreatenedBy (e u) (e v) (e w) ↔ IsPowerThreatenedBy u v w)
    (S : Set (Fin n₁ × Fin m₁)) :
    IsPowerContaminatingSet (e '' S) ↔ IsPowerContaminatingSet S := by
  rw [isPowerContaminatingSet_def, isPowerContaminatingSet_def,
    powerContamClosure_image_equiv e he S]
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun u ↦ ?_, fun h ↦ ?_⟩
  · rcases (h ▸ Set.mem_univ (e u) : e u ∈ e '' _) with ⟨x, hx, hxeq⟩
    exact e.injective hxeq ▸ hx
  · rw [h]; exact Set.eq_univ_of_forall fun y ↦ ⟨e.symm y, Set.mem_univ _, e.apply_symm_apply y⟩

@[simp, grind =]
theorem isPowerContaminatingSet_image_swap {n m : ℕ} (S : Set (Fin n × Fin m)) :
    IsPowerContaminatingSet (Prod.swap '' S) ↔ IsPowerContaminatingSet S :=
  isPowerContaminatingSet_image_equiv (Equiv.prodComm (Fin n) (Fin m))
    (fun _ _ _ ↦ isPowerThreatenedBy_swap) S

@[simp, grind =]
theorem isPowerContaminatingSet_image_revRow {n m : ℕ} (S : Set (Fin n × Fin m)) :
    IsPowerContaminatingSet (gridRevRow '' S) ↔ IsPowerContaminatingSet S :=
  isPowerContaminatingSet_image_equiv
    ⟨gridRevRow, gridRevRow, gridRevRow_involutive, gridRevRow_involutive⟩
    (fun _ _ _ ↦ isPowerThreatenedBy_revRow) S

@[simp, grind =]
theorem isPowerContaminatingSet_image_revCol {n m : ℕ} (S : Set (Fin n × Fin m)) :
    IsPowerContaminatingSet (gridRevCol '' S) ↔ IsPowerContaminatingSet S :=
  isPowerContaminatingSet_image_equiv
    ⟨gridRevCol, gridRevCol, gridRevCol_involutive, gridRevCol_involutive⟩
    (fun _ _ _ ↦ isPowerThreatenedBy_revCol) S

private lemma isPowerContaminatingFinset_map_swap {a b : ℕ} {S : Finset (Fin a × Fin b)}
    (hS : IsPowerContaminatingFinset S) :
    IsPowerContaminatingFinset (S.map ⟨Prod.swap, Prod.swap_injective⟩) := by
  rw [isPowerContaminatingFinset_iff_coe] at hS ⊢
  have hcoe : ((S.map ⟨Prod.swap, Prod.swap_injective⟩ : Finset (Fin b × Fin a)) :
      Set (Fin b × Fin a)) = Prod.swap '' (S : Set (Fin a × Fin b)) := by ext x; simp
  rwa [hcoe, isPowerContaminatingSet_image_swap]

/-- Transpose symmetry of the power contamination number $\gamma_c(G(n, m)) = \gamma_c(G(m, n))$. -/
theorem powerContamNumber_comm (n m : ℕ) : powerContamNumber n m = powerContamNumber m n := by
  have le_dir : ∀ a b : ℕ, powerContamNumber b a ≤ powerContamNumber a b := fun a b ↦ by
    obtain ⟨S, hS, hcard⟩ := exists_isPowerContaminatingFinset_card_eq a b
    simpa [← hcard] using powerContamNumber_le_card_of_isPowerContaminatingFinset
      (isPowerContaminatingFinset_map_swap hS)
  exact le_antisymm (le_dir m n) (le_dir n m)

/-- Transpose symmetry of the optimal solution count $\alpha_{n, m} = \alpha_{m, n}$. -/
theorem optimalPowerContamCount_comm (n m : ℕ) :
    optimalPowerContamCount n m = optimalPowerContamCount m n := by
  classical
  rw [optimalPowerContamCount_eq_card_filter_univ, optimalPowerContamCount_eq_card_filter_univ]
  refine Finset.card_bij (fun S _ ↦ S.map ⟨Prod.swap, Prod.swap_injective⟩) ?_ ?_ ?_
  · intro S hS
    rcases (isOptimalPowerContamFinset_def S).mp (Finset.mem_filter.mp hS).2 with ⟨hc, hcard⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isOptimalPowerContamFinset_def _).mpr
      ⟨isPowerContaminatingFinset_map_swap hc,
        by rw [Finset.card_map, hcard, powerContamNumber_comm]⟩⟩
  · intro S₁ _ S₂ _ heq
    ext u; simpa using Finset.ext_iff.mp heq u.swap
  · intro T hT
    rcases (isOptimalPowerContamFinset_def T).mp (Finset.mem_filter.mp hT).2 with ⟨hc, hcard⟩
    refine ⟨T.map ⟨Prod.swap, Prod.swap_injective⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isOptimalPowerContamFinset_def _).mpr ⟨isPowerContaminatingFinset_map_swap hc,
        by rw [Finset.card_map, hcard, powerContamNumber_comm]⟩⟩, by ext ⟨j, i⟩; simp⟩

/-- Coordinate shift embedding of a contiguous $n' \times m'$ subgrid into
$\mathrm{Fin}\,n \times \mathrm{Fin}\,m$ at top-left offset $(r_0, c_0)$. -/
def gridSubgridEmbed {n m n' m' : ℕ} (r₀ c₀ : ℕ) (hr : r₀ + n' ≤ n) (hc : c₀ + m' ≤ m) :
    Fin n' × Fin m' ↪ Fin n × Fin m where
  toFun u := (⟨r₀ + u.1.val, by omega⟩, ⟨c₀ + u.2.val, by omega⟩)
  inj' u v h := Prod.ext (Fin.ext (by simpa using Fin.mk.inj (Prod.mk.inj h).1))
    (Fin.ext (by simpa using Fin.mk.inj (Prod.mk.inj h).2))

@[simp, grind =]
lemma gridSubgridEmbed_fst {n m n' m' : ℕ} (r₀ c₀ : ℕ) (hr : r₀ + n' ≤ n) (hc : c₀ + m' ≤ m)
    (u : Fin n' × Fin m') :
    ((gridSubgridEmbed r₀ c₀ hr hc u).1 : ℕ) = r₀ + u.1.val := by rfl

@[simp, grind =]
lemma gridSubgridEmbed_snd {n m n' m' : ℕ} (r₀ c₀ : ℕ) (hr : r₀ + n' ≤ n) (hc : c₀ + m' ≤ m)
    (u : Fin n' × Fin m') :
    ((gridSubgridEmbed r₀ c₀ hr hc u).2 : ℕ) = c₀ + u.2.val := by rfl

/-- Power contamination inside a contiguous subgrid embeds monotonically into the ambient grid's
power contamination closure. -/
theorem image_powerContamClosure_subgridEmbed_subset {n m n' m' : ℕ} (r₀ c₀ : ℕ)
    (hr : r₀ + n' ≤ n) (hc : c₀ + m' ≤ m) (S : Set (Fin n' × Fin m')) :
    gridSubgridEmbed r₀ c₀ hr hc '' powerContamClosure n' m' S ⊆
      powerContamClosure n m (gridSubgridEmbed r₀ c₀ hr hc '' S) := by
  rintro _ ⟨u, hu, rfl⟩
  refine powerContamClosure_minimal
    (T := gridSubgridEmbed r₀ c₀ hr hc ⁻¹'
      powerContamClosure n m (gridSubgridEmbed r₀ c₀ hr hc '' S))
    (fun x hx ↦ subset_powerContamClosure _ ⟨x, hx, rfl⟩)
    (fun x y z hy hz hth ↦ mem_powerContamClosure_of_threatened hy hz ?_) hu
  rw [isPowerThreatenedBy_iff_vn_or_oppDiag] at hth ⊢
  rcases hth with ⟨hne, hv, hw⟩ | ⟨hd1, hd2, hs1, hs2⟩
  · refine Or.inl ⟨fun heq ↦ hne ((gridSubgridEmbed r₀ c₀ hr hc).injective heq), ?_, ?_⟩
    · rw [rectGridDist_def] at hv ⊢
      simp only [gridSubgridEmbed_fst, gridSubgridEmbed_snd, Nat.cast_add]; omega
    · rw [rectGridDist_def] at hw ⊢
      simp only [gridSubgridEmbed_fst, gridSubgridEmbed_snd, Nat.cast_add]; omega
  · dsimp [IsOppDiagPair]; simp only [gridSubgridEmbed_fst, gridSubgridEmbed_snd, Nat.cast_add]
    exact Or.inr ⟨by omega, by omega, by omega, by omega⟩

/-- If the image of a contaminating set $S$ of an $n' \times m'$ subgrid lies inside
`powerContamClosure n m T`, then the entire embedded subgrid lies inside
`powerContamClosure n m T`. -/
theorem range_subgridEmbed_subset_powerContamClosure {n m n' m' : ℕ} (r₀ c₀ : ℕ)
    (hr : r₀ + n' ≤ n) (hc : c₀ + m' ≤ m) {S : Set (Fin n' × Fin m')}
    {T : Set (Fin n × Fin m)} (hS : IsPowerContaminatingSet S)
    (himg : gridSubgridEmbed r₀ c₀ hr hc '' S ⊆ powerContamClosure n m T) :
    Set.range (gridSubgridEmbed r₀ c₀ hr hc) ⊆ powerContamClosure n m T := by
  rintro _ ⟨u, rfl⟩
  have hu : u ∈ powerContamClosure n' m' S := by rw [hS]; trivial
  have h2 := (powerContamClosure n m).monotone himg
    (image_powerContamClosure_subgridEmbed_subset r₀ c₀ hr hc S ⟨u, hu, rfl⟩)
  rwa [(powerContamClosure n m).idempotent] at h2

end SymmetriesAndSubgrids

/-! ### 5. Open Enumerative Conjectures and Pure-List Small-Grid Verifications -/

section ConjecturesAndSmallWitnesses

/-- Open enumerative conjecture for two-row odd-width rectangular grids: for every integer
$k \ge 1$, the number $\alpha_{2, 2k+1}$ of optimal power contaminating sets of $G(2, 2k+1)$ equals
$(k + 1)(3k + 2) 2^{k - 1}$ (OEIS sequence A084857 shifted by one index). -/
def PowerContamTwoRowOddCountConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → optimalPowerContamCount 2 (2 * k + 1) = (k + 1) * (3 * k + 2) * 2 ^ (k - 1)

lemma powerContamTwoRowOddCountConjecture_def :
    PowerContamTwoRowOddCountConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        optimalPowerContamCount 2 (2 * k + 1) = (k + 1) * (3 * k + 2) * 2 ^ (k - 1) := by rfl

@[simp, grind =]
lemma powerContamTwoRowOddCountConjecture_iff :
    PowerContamTwoRowOddCountConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        optimalPowerContamCount 2 (2 * k + 1) = (k + 1) * (3 * k + 2) * 2 ^ (k - 1) := by rfl

/-- Open enumerative conjecture connecting odd square grids to the large Schröder numbers
(`Nat.largeSchroder`, OEIS sequence A006318; cf. Shapiro and Stephens 1991 for classical bootstrap
percolation): for every integer $k \ge 1$, $\alpha_{2k+1, 2k+1}$ equals the $k$-th large Schröder
number. -/
def PowerContamOddSquareSchroderConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → optimalPowerContamCount (2 * k + 1) (2 * k + 1) = Nat.largeSchroder k

lemma powerContamOddSquareSchroderConjecture_def :
    PowerContamOddSquareSchroderConjecture ↔
      ∀ k : ℕ, 1 ≤ k → optimalPowerContamCount (2 * k + 1) (2 * k + 1) = Nat.largeSchroder k := by
  rfl

@[simp, grind =]
lemma powerContamOddSquareSchroderConjecture_iff :
    PowerContamOddSquareSchroderConjecture ↔
      ∀ k : ℕ, 1 ≤ k → optimalPowerContamCount (2 * k + 1) (2 * k + 1) = Nat.largeSchroder k := by
  rfl

/-- Duplicate-free list of all cells of $\mathrm{Fin}\,n \times \mathrm{Fin}\,m$, used for fast
kernel-reducible enumeration of $k$-element cell subsets via `List.sublistsLen`. -/
@[expose]
def gridCellsList (n m : ℕ) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange m).map fun j ↦ (i, j)

private lemma mem_gridCellsList (n m : ℕ) (u : Fin n × Fin m) : u ∈ gridCellsList n m := by
  rcases u with ⟨i, j⟩; simp [gridCellsList]

private lemma nodup_gridCellsList (n m : ℕ) : (gridCellsList n m).Nodup := by
  dsimp [gridCellsList]; rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ (List.nodup_finRange m).map (fun j₁ j₂ h ↦ (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange n).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_
  dsimp [Function.onFun]; rw [List.disjoint_left]
  rintro ⟨r, c⟩ h1 h2
  simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2
  rcases h1 with ⟨_, h1⟩; rcases h2 with ⟨_, h2⟩
  exact hne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)

private lemma eq_filter_toFinset_of_sublist {α : Type*} [DecidableEq α]
    {L l : List α} (hsub : List.Sublist L l) (hl : l.Nodup) :
    l.filter (fun x ↦ decide (x ∈ L.toFinset)) = L := by
  induction hsub with
  | slnil => rfl
  | @cons l₁ l₂ a h ih =>
    rw [List.nodup_cons] at hl
    have ha : a ∉ l₁ := fun hm ↦ hl.1 (h.subset hm)
    rw [List.filter_cons_of_neg (by simp [ha])]; exact ih hl.2
  | @cons_cons l₁ l₂ a h ih =>
    rw [List.nodup_cons] at hl; rw [List.filter_cons_of_pos (by simp)]; congr 1
    have hcongr : l₂.filter (fun x ↦ decide (x ∈ (a :: l₁).toFinset)) =
        l₂.filter (fun x ↦ decide (x ∈ l₁.toFinset)) :=
      List.filter_congr fun x hx ↦ by simp [show x ≠ a from fun heq ↦ hl.1 (heq ▸ hx)]
    rw [hcongr, ih hl.2]

/-- Memoized list-based synchronous step on active cell lists, avoiding exponential lambda-tree
duplication during kernel `decide` evaluation. -/
@[expose]
def gridContamStepList (n m : ℕ) (S : List (Fin n × Fin m)) : List (Fin n × Fin m) :=
  (gridCellsList n m).filter fun u ↦ decide (u ∈ S) || gridHasRuleBool (fun x ↦ decide (x ∈ S)) u

/-- Memoized list-based closure on active cell lists. -/
@[expose]
def gridContamClosureList (n m : ℕ) (S : List (Fin n × Fin m)) : List (Fin n × Fin m) :=
  ((gridContamStepList n m)^[n * m]) S

/-- Pure-List Boolean test checking whether $S$ contaminates the entire $n \times m$ grid. -/
@[expose]
def gridContaminatesListBool (n m : ℕ) (S : List (Fin n × Fin m)) : Bool :=
  decide ((gridContamClosureList n m S).length = n * m)

private lemma mem_iterate_gridContamStepList {n m : ℕ} (S : List (Fin n × Fin m)) (t : ℕ) :
    ∀ u, u ∈ ((gridContamStepList n m)^[t]) S ↔
      (gridContamStepBool^[t]) (fun x ↦ decide (x ∈ S)) u = true := by
  induction t with
  | zero => intro u; simp
  | succ t ih =>
    intro u
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp [gridContamStepList, gridContamStepBool]
    have hfun : (fun x ↦ decide (x ∈ ((gridContamStepList n m)^[t]) S)) =
        (gridContamStepBool^[t]) (fun x ↦ decide (x ∈ S)) := by
      ext x
      by_cases hx : (gridContamStepBool^[t]) (fun y ↦ decide (y ∈ S)) x = true
      · simp [hx, (ih x).mpr hx]
      · simp [Bool.eq_false_iff.mpr hx, mt (ih x).mp hx]
    rw [List.mem_filter, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, hfun, ih]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_gridCellsList n m u, h⟩⟩

private lemma nodup_gridContamClosureList (n m : ℕ) (S : List (Fin n × Fin m))
    (hS : S.Nodup) : (gridContamClosureList n m S).Nodup := by
  dsimp [gridContamClosureList]
  cases n * m with
  | zero => exact hS
  | succ _ => rw [Function.iterate_succ_apply']; exact (nodup_gridCellsList n m).filter _

private lemma gridContaminatesListBool_eq {n m : ℕ} {S : List (Fin n × Fin m)} (hS : S.Nodup) :
    gridContaminatesListBool n m S = gridContaminatesBool (fun u ↦ decide (u ∈ S)) := by
  apply Bool.eq_iff_iff.mpr
  dsimp [gridContaminatesListBool]
  rw [decide_eq_true_eq, gridContaminatesBool_iff, isPowerContaminatingSet_iff_forall]
  have hnodup := nodup_gridContamClosureList n m S hS
  have hmem : ∀ u, u ∈ gridContamClosureList n m S ↔
      u ∈ powerContamClosure n m { x | decide (x ∈ S) = true } :=
    fun u ↦ (mem_iterate_gridContamStepList S (n * m) u).trans
      (gridContamClosureBool_eq_true_iff _ u)
  refine ⟨fun hlen u ↦ ?_, fun hall ↦ ?_⟩
  · rw [← hmem]
    have hcard : (gridContamClosureList n m S).toFinset.card = Fintype.card (Fin n × Fin m) := by
      rw [List.toFinset_card_of_nodup hnodup, hlen, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
    exact List.mem_toFinset.mp (Finset.eq_univ_of_card _ hcard ▸ Finset.mem_univ u)
  · have hfin : (gridContamClosureList n m S).toFinset = Finset.univ := by
      ext u; simp [(hmem u).mpr (hall u)]
    have hcard := List.toFinset_card_of_nodup hnodup
    rw [hfin, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard.symm

/-- Pure-List kernel-reducible count of contaminating $k$-element subsets of
$\mathrm{Fin}\,n \times \mathrm{Fin}\,m$. -/
@[expose]
def gridContamSubsetsOfCardCount (n m k : ℕ) : ℕ :=
  ((gridCellsList n m).sublistsLen k).countP (gridContaminatesListBool n m)

/-- Bridge identifying `gridContamSubsetsOfCardCount n m k` with the cardinality of contaminating
`Finset`s of size $k$. -/
theorem gridContamSubsetsOfCardCount_eq (n m k : ℕ) :
    gridContamSubsetsOfCardCount n m k =
      ((Finset.univ.powersetCard k).filter (@IsPowerContaminatingFinset n m)).card := by
  have hl := nodup_gridCellsList n m
  let goodL := ((gridCellsList n m).sublistsLen k).filter (gridContaminatesListBool n m)
  have hcount : gridContamSubsetsOfCardCount n m k = goodL.length :=
    List.countP_eq_length_filter ..
  have hinj : ∀ L₁ ∈ goodL, ∀ L₂ ∈ goodL, L₁.toFinset = L₂.toFinset → L₁ = L₂ :=
    fun L₁ h₁ L₂ h₂ heq ↦ by
      rw [← eq_filter_toFinset_of_sublist (List.mem_sublistsLen.mp (List.mem_filter.mp h₁).1).1 hl,
        ← eq_filter_toFinset_of_sublist (List.mem_sublistsLen.mp (List.mem_filter.mp h₂).1).1 hl,
        heq]
  have hgood_nodup : (goodL.map List.toFinset).Nodup :=
    (List.nodup_map_iff_inj_on ((List.nodup_sublistsLen k hl).filter _)).mpr hinj
  rw [hcount, ← List.length_map List.toFinset, ← List.toFinset_card_of_nodup hgood_nodup]
  congr 1; ext S
  simp only [List.mem_toFinset, List.mem_map, goodL, List.mem_filter, List.mem_sublistsLen,
    Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨L, ⟨⟨hsub, hlen⟩, hbool⟩, rfl⟩
    refine ⟨by rw [List.toFinset_card_of_nodup (hl.sublist hsub), hlen], ?_⟩
    rw [gridContaminatesListBool_eq (hl.sublist hsub)] at hbool
    rw [← gridContaminatesBool_finset_iff]; simpa only [List.mem_toFinset] using hbool
  · rintro ⟨hcard, hcont⟩
    let L := (gridCellsList n m).filter (fun x ↦ decide (x ∈ S))
    have hL_fin : L.toFinset = S := by ext x; simp [L, mem_gridCellsList]
    have hL_sub := List.filter_sublist (l := gridCellsList n m) (p := fun x ↦ decide (x ∈ S))
    refine ⟨L, ⟨⟨hL_sub, by rw [← List.toFinset_card_of_nodup (hl.sublist hL_sub), hL_fin, hcard]⟩,
      ?_⟩, hL_fin⟩
    rw [gridContaminatesListBool_eq (hl.sublist hL_sub)]
    have hfun : (fun u ↦ decide (u ∈ L)) = (fun u ↦ decide (u ∈ S)) := by
      ext u; simp [← List.mem_toFinset, hL_fin]
    rwa [hfun, gridContaminatesBool_finset_iff]

private lemma powerContamNumber_eq_of_list_counts {n m k : ℕ}
    (hpos : 0 < gridContamSubsetsOfCardCount n m k)
    (hzero : ∀ j < k, gridContamSubsetsOfCardCount n m j = 0) :
    powerContamNumber n m = k := by
  rw [powerContamNumber_eq_iff]
  refine ⟨?_, fun S hS ↦ ?_⟩
  · rw [gridContamSubsetsOfCardCount_eq, Finset.card_pos] at hpos
    rcases hpos with ⟨S, hS⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact ⟨S, hS.2, hS.1.2⟩
  · by_contra hlt
    have hz := hzero S.card (Nat.lt_of_not_ge hlt)
    rw [gridContamSubsetsOfCardCount_eq] at hz
    have hcpos : 0 < ((Finset.univ.powersetCard S.card).filter
        (@IsPowerContaminatingFinset n m)).card :=
      Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hS⟩⟩
    omega

private lemma powerContamNumber_two_three : powerContamNumber 2 3 = 3 := by
  refine powerContamNumber_eq_of_list_counts (by decide) fun j hj ↦ ?_
  match j with | 0 => decide | 1 => decide | 2 => decide

private lemma powerContamNumber_three_three : powerContamNumber 3 3 = 2 := by
  refine powerContamNumber_eq_of_list_counts (by decide) fun j hj ↦ ?_
  match j with | 0 => decide | 1 => decide

/-- Unconditional verification of the $k = 1$ instance of `PowerContamTwoRowOddCountConjecture`:
$\alpha_{2, 3} = 10 = (1 + 1)(3 \cdot 1 + 2) 2^0$. -/
theorem optimalPowerContamCount_two_three : optimalPowerContamCount 2 3 = 10 := by
  rw [optimalPowerContamCount_def, powerContamNumber_two_three, ← gridContamSubsetsOfCardCount_eq]
  decide

/-- Unconditional verification of the $k = 1$ instance of
`PowerContamOddSquareSchroderConjecture`: $\alpha_{3, 3} = 2 = \mathrm{largeSchroder}(1)$. -/
theorem optimalPowerContamCount_three_three :
    optimalPowerContamCount 3 3 = Nat.largeSchroder 1 := by
  rw [optimalPowerContamCount_def, powerContamNumber_three_three,
    ← gridContamSubsetsOfCardCount_eq, Nat.largeSchroder_one]
  decide

end ConjecturesAndSmallWitnesses

end Combinatorics.Grid
