module

public import PaperLib.Combinatorics.Ramsey.PowerDifference
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multi-Degree Polynomial Density Hales–Jewett, Polynomial Difference, and Clique Difference

Defines canonical `Prop` predicates for multi-degree versions of Gowers' polynomial density
Hales–Jewett conjecture, its `k = 2` specialization, the polynomial difference conjecture, the
square difference conjecture (reusing `Combinatorics.PowerDifferenceConjectureAt 2`), and the
graph-theoretic clique difference conjecture on `SimpleGraph (Fin n)`, together with their
unconditional implications, base cases, and boundary refutations under standard Lean axioms.

## Main declarations

* `Combinatorics.MultiDegTuple`, `Combinatorics.multiDegPower`,
  `Combinatorics.multiDegPower_def`, `Combinatorics.mem_multiDegPower`,
  `Combinatorics.multiDegPower_mono`, `Combinatorics.multiDegPower_empty`,
  `Combinatorics.multiDegPower_nonempty_iff`, `Combinatorics.card_multiDegPower`.
* `Combinatorics.IsMultiDegPolyDHJPoint`, `Combinatorics.isMultiDegPolyDHJPoint_def`,
  `Combinatorics.isMultiDegPolyDHJPoint_iff`,
  `Combinatorics.MultiDegreePolyDHJConjectureAt`,
  `Combinatorics.multiDegreePolyDHJConjectureAt_def`,
  `Combinatorics.multiDegreePolyDHJConjectureAt_iff`,
  `Combinatorics.MultiDegreePolyDHJConjecture`,
  `Combinatorics.multiDegreePolyDHJConjecture_def`,
  `Combinatorics.multiDegreePolyDHJConjecture_iff`.
* `Combinatorics.MultiDegreePolyDHJTwoConjectureAt`,
  `Combinatorics.multiDegreePolyDHJTwoConjectureAt_def`,
  `Combinatorics.multiDegreePolyDHJTwoConjectureAt_iff`,
  `Combinatorics.MultiDegreePolyDHJTwoConjecture`,
  `Combinatorics.multiDegreePolyDHJTwoConjecture_def`,
  `Combinatorics.multiDegreePolyDHJTwoConjecture_iff`.
* `Combinatorics.PolynomialDifferenceConjectureAt`,
  `Combinatorics.polynomialDifferenceConjectureAt_def`,
  `Combinatorics.polynomialDifferenceConjectureAt_iff`,
  `Combinatorics.PolynomialDifferenceConjecture`,
  `Combinatorics.polynomialDifferenceConjecture_def`,
  `Combinatorics.polynomialDifferenceConjecture_iff`.
* `Combinatorics.SquareDifferenceConjecture`,
  `Combinatorics.squareDifferenceConjecture_def`,
  `Combinatorics.squareDifferenceConjecture_iff`.
* `Combinatorics.IsCliqueDifferencePair`, `Combinatorics.isCliqueDifferencePair_def`,
  `Combinatorics.isCliqueDifferencePair_iff`, `Combinatorics.CliqueDifferenceConjecture`,
  `Combinatorics.cliqueDifferenceConjecture_def`,
  `Combinatorics.cliqueDifferenceConjecture_iff`.
* `Combinatorics.multiDegreePolyDHJConjecture_implies_polynomialDensityHalesJewettConjecture`,
  `Combinatorics.multiDegreePolyDHJConjecture_implies_two`,
  `Combinatorics.multiDegreePolyDHJTwoConjecture_implies_polynomialDifferenceConjecture`,
  `Combinatorics.polynomialDifferenceConjecture_implies_powerDifferenceConjecture`,
  `Combinatorics.powerDifferenceConjecture_implies_squareDifferenceConjecture`,
  `Combinatorics.polynomialDifferenceConjectureAt_one_one`,
  `Combinatorics.not_polynomialDifferenceConjectureAt_zero_deg`,
  `Combinatorics.exists_cliqueDifferencePair_fin_two_witness`.

## Source correspondence

Standalone canonical open-conjecture module in `PaperLib/Combinatorics/Ramsey/` following
W. T. Gowers, *The first unknown case of polynomial DHJ* (2009),
https://gowers.wordpress.com/2009/11/14/the-first-unknown-case-of-polynomial-dhj/, and
T. Karam, *Three applications of coverings to difference patterns*, SIAM Journal on Discrete
Mathematics (2026), DOI 10.1137/24m1720111.
-/

public section

namespace Combinatorics

section MultiDegAmbient

/-- Ambient disjoint union `[n]^{d₁} ⊔ ⋯ ⊔ [n]^{dₛ}` of tuple powers over `Fin n`. -/
abbrev MultiDegTuple (s : ℕ) (d : Fin s → ℕ) (n : ℕ) : Type :=
  Σ i : Fin s, (Fin (d i) → Fin n)

/-- The multi-degree power subset `S^{d₁} ⊔ ⋯ ⊔ S^{dₛ} ⊆ MultiDegTuple s d n` induced by
`S : Finset (Fin n)`. -/
def multiDegPower {s : ℕ} {d : Fin s → ℕ} {n : ℕ} (S : Finset (Fin n)) :
    Finset (MultiDegTuple s d n) :=
  Finset.univ.filter fun x ↦ ∀ k : Fin (d x.1), x.2 k ∈ S

/-- Unfolding equality for `Combinatorics.multiDegPower`. -/
lemma multiDegPower_def {s : ℕ} {d : Fin s → ℕ} {n : ℕ} (S : Finset (Fin n)) :
    multiDegPower (d := d) S =
      Finset.univ.filter fun x : MultiDegTuple s d n ↦ ∀ k : Fin (d x.1), x.2 k ∈ S := by rfl

/-- Membership characterization for `Combinatorics.multiDegPower`. -/
@[simp, grind =]
lemma mem_multiDegPower {s : ℕ} {d : Fin s → ℕ} {n : ℕ} {S : Finset (Fin n)}
    {x : MultiDegTuple s d n} :
    x ∈ multiDegPower S ↔ ∀ k : Fin (d x.1), x.2 k ∈ S := by
  simp [multiDegPower]

/-- Monotonicity of `Combinatorics.multiDegPower` with respect to subset inclusion. -/
theorem multiDegPower_mono {s : ℕ} {d : Fin s → ℕ} {n : ℕ} {S T : Finset (Fin n)}
    (h : S ⊆ T) : multiDegPower (d := d) S ⊆ multiDegPower (d := d) T := fun _ hx ↦
  mem_multiDegPower.mpr fun k ↦ h (mem_multiDegPower.mp hx k)

/-- If every degree `d i` is positive, then `multiDegPower ∅ = ∅`. -/
theorem multiDegPower_empty {s : ℕ} {d : Fin s → ℕ} {n : ℕ} (hd : ∀ i, 1 ≤ d i) :
    multiDegPower (d := d) (∅ : Finset (Fin n)) = ∅ := by
  ext ⟨i, u⟩
  simp only [mem_multiDegPower, Finset.notMem_empty, iff_false, not_forall]
  exact ⟨⟨0, hd i⟩, id⟩

/-- For `1 ≤ s` and positive degrees `d i ≥ 1`, `multiDegPower S` is nonempty iff `S` is
nonempty. -/
theorem multiDegPower_nonempty_iff {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) {S : Finset (Fin n)} :
    (multiDegPower (d := d) S).Nonempty ↔ S.Nonempty := by
  constructor
  · rintro ⟨⟨i, u⟩, hu⟩
    exact ⟨u ⟨0, hd i⟩, mem_multiDegPower.mp hu ⟨0, hd i⟩⟩
  · rintro ⟨a, ha⟩
    exact ⟨⟨⟨0, hs⟩, fun _ ↦ a⟩, mem_multiDegPower.mpr fun _ ↦ ha⟩

/-- Exact cardinality `∑ i, S.card ^ (d i)` of `Combinatorics.multiDegPower S`. -/
theorem card_multiDegPower {s : ℕ} {d : Fin s → ℕ} {n : ℕ} (S : Finset (Fin n)) :
    (multiDegPower (d := d) S).card = ∑ i : Fin s, S.card ^ (d i) := by
  have heq : multiDegPower (d := d) S =
      Finset.univ.sigma fun i : Fin s ↦ Fintype.piFinset (fun _ : Fin (d i) ↦ S) := by
    ext ⟨i, u⟩
    simp [mem_multiDegPower, Fintype.mem_piFinset]
  rw [heq, Finset.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- For `1 ≤ s` and positive degrees `d i ≥ 1`, `A ≠ B ∧ A ⊆ B ∧ B \ A = multiDegPower S`
implies `S.Nonempty`. -/
theorem nonempty_of_ne_of_subset_of_sdiff_eq_multiDegPower {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (hs : 1 ≤ s) (hd : ∀ i, 1 ≤ d i) {A B : Finset (MultiDegTuple s d n)} {S : Finset (Fin n)}
    (hne : A ≠ B) (hsub : A ⊆ B) (hdiff : B \ A = multiDegPower S) : S.Nonempty := by
  rw [← multiDegPower_nonempty_iff hs hd, ← hdiff]
  exact Finset.sdiff_nonempty.mpr fun hBA ↦ hne (Finset.Subset.antisymm hsub hBA)

end MultiDegAmbient

section MultiDegPolyDHJ

/-- Predicate asserting that `x` lies in the multi-degree polynomial-DHJ subspace determined by
wildcard set `S ⊆ Fin n` and exterior assignment `y`: on each block `S^{dᵢ}`, `x i` is constant,
and outside `S^{dᵢ}` it agrees with `y`. -/
def IsMultiDegPolyDHJPoint {k s : ℕ} {d : Fin s → ℕ} {n : ℕ} (S : Finset (Fin n))
    (y : ∀ i : Fin s, {u : Fin (d i) → Fin n // ¬ ∀ j, u j ∈ S} → Fin k)
    (x : ∀ i : Fin s, (Fin (d i) → Fin n) → Fin k) : Prop :=
  (∀ i : Fin s, ∃ c : Fin k, ∀ u : Fin (d i) → Fin n, (∀ j, u j ∈ S) → x i u = c) ∧
    (∀ (i : Fin s) (u : Fin (d i) → Fin n) (hu : ¬ ∀ j, u j ∈ S), x i u = y i ⟨u, hu⟩)

/-- Unfolding equality for `Combinatorics.IsMultiDegPolyDHJPoint`. -/
lemma isMultiDegPolyDHJPoint_def {k s : ℕ} {d : Fin s → ℕ} {n : ℕ} (S : Finset (Fin n))
    (y : ∀ i : Fin s, {u : Fin (d i) → Fin n // ¬ ∀ j, u j ∈ S} → Fin k)
    (x : ∀ i : Fin s, (Fin (d i) → Fin n) → Fin k) :
    IsMultiDegPolyDHJPoint S y x =
      ((∀ i : Fin s, ∃ c : Fin k, ∀ u : Fin (d i) → Fin n, (∀ j, u j ∈ S) → x i u = c) ∧
        (∀ (i : Fin s) (u : Fin (d i) → Fin n) (hu : ¬ ∀ j, u j ∈ S),
          x i u = y i ⟨u, hu⟩)) := by rfl

/-- Logical characterization of `Combinatorics.IsMultiDegPolyDHJPoint`. -/
@[simp, grind =]
lemma isMultiDegPolyDHJPoint_iff {k s : ℕ} {d : Fin s → ℕ} {n : ℕ} (S : Finset (Fin n))
    (y : ∀ i : Fin s, {u : Fin (d i) → Fin n // ¬ ∀ j, u j ∈ S} → Fin k)
    (x : ∀ i : Fin s, (Fin (d i) → Fin n) → Fin k) :
    IsMultiDegPolyDHJPoint S y x ↔
      (∀ i : Fin s, ∃ c : Fin k, ∀ u : Fin (d i) → Fin n, (∀ j, u j ∈ S) → x i u = c) ∧
        (∀ (i : Fin s) (u : Fin (d i) → Fin n) (hu : ¬ ∀ j, u j ∈ S),
          x i u = y i ⟨u, hu⟩) := by rfl

/-- **Multi-Degree Polynomial Density Hales–Jewett Conjecture** at alphabet size `k` and degree
tuple `d : Fin s → ℕ` (Gowers 2009; Karam 2026). -/
def MultiDegreePolyDHJConjectureAt (k s : ℕ) (d : Fin s → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ 𝒜 : Finset (∀ i : Fin s, (Fin (d i) → Fin n) → Fin k),
      δ * (Fintype.card (∀ i : Fin s, (Fin (d i) → Fin n) → Fin k) : ℝ) ≤ (𝒜.card : ℝ) →
      ∃ S : Finset (Fin n), S.Nonempty ∧
        ∃ y : (∀ i : Fin s, {u : Fin (d i) → Fin n // ¬ ∀ j, u j ∈ S} → Fin k),
          ∀ x, IsMultiDegPolyDHJPoint S y x → x ∈ 𝒜

/-- Unfolding equality for `Combinatorics.MultiDegreePolyDHJConjectureAt`. -/
lemma multiDegreePolyDHJConjectureAt_def (k s : ℕ) (d : Fin s → ℕ) :
    MultiDegreePolyDHJConjectureAt k s d =
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (∀ i : Fin s, (Fin (d i) → Fin n) → Fin k),
          δ * (Fintype.card (∀ i : Fin s, (Fin (d i) → Fin n) → Fin k) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ S : Finset (Fin n), S.Nonempty ∧
            ∃ y : (∀ i : Fin s, {u : Fin (d i) → Fin n // ¬ ∀ j, u j ∈ S} → Fin k),
              ∀ x, IsMultiDegPolyDHJPoint S y x → x ∈ 𝒜) := by rfl

/-- Logical characterization of `Combinatorics.MultiDegreePolyDHJConjectureAt`. -/
@[simp, grind =]
lemma multiDegreePolyDHJConjectureAt_iff (k s : ℕ) (d : Fin s → ℕ) :
    MultiDegreePolyDHJConjectureAt k s d ↔
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (∀ i : Fin s, (Fin (d i) → Fin n) → Fin k),
          δ * (Fintype.card (∀ i : Fin s, (Fin (d i) → Fin n) → Fin k) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ S : Finset (Fin n), S.Nonempty ∧
            ∃ y : (∀ i : Fin s, {u : Fin (d i) → Fin n // ¬ ∀ j, u j ∈ S} → Fin k),
              ∀ x, IsMultiDegPolyDHJPoint S y x → x ∈ 𝒜 := by rfl

/-- **Multi-Degree Polynomial Density Hales–Jewett Conjecture** (Gowers 2009; Karam 2026):
`MultiDegreePolyDHJConjectureAt k s d` holds for all `k, s ≥ 1` and all positive degree tuples
`d : Fin s → ℕ`. -/
def MultiDegreePolyDHJConjecture : Prop :=
  ∀ k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) →
    MultiDegreePolyDHJConjectureAt k s d

/-- Unfolding equality for `Combinatorics.MultiDegreePolyDHJConjecture`. -/
lemma multiDegreePolyDHJConjecture_def :
    MultiDegreePolyDHJConjecture =
      (∀ k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) →
        MultiDegreePolyDHJConjectureAt k s d) := by rfl

/-- Logical characterization of `Combinatorics.MultiDegreePolyDHJConjecture`. -/
@[simp, grind =]
lemma multiDegreePolyDHJConjecture_iff :
    MultiDegreePolyDHJConjecture ↔
      ∀ k s : ℕ, 1 ≤ k → 1 ≤ s → ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) →
        MultiDegreePolyDHJConjectureAt k s d := by rfl

/-- **`k = 2` Multi-Degree Polynomial Density Hales–Jewett Conjecture** at degree tuple `d`:
every dense family `𝒜 ⊆ 𝒫([n]^{d₁} ⊔ ⋯ ⊔ [n]^{dₛ})` contains all `2^s` disjoint unions
`A ∪ ⋃_{r ∈ T} S^{d_r}` for some nonempty `S ⊆ [n]` and `A` disjoint from `S^{d₁} ⊔ ⋯ ⊔ S^{dₛ}`. -/
def MultiDegreePolyDHJTwoConjectureAt (s : ℕ) (d : Fin s → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
      δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
      ∃ S : Finset (Fin n), S.Nonempty ∧
        ∃ A : Finset (MultiDegTuple s d n),
          Disjoint A (multiDegPower S) ∧
          ∀ T : Finset (Fin s),
            (A ∪ (multiDegPower S).filter (fun x ↦ x.1 ∈ T)) ∈ 𝒜

/-- Unfolding equality for `Combinatorics.MultiDegreePolyDHJTwoConjectureAt`. -/
lemma multiDegreePolyDHJTwoConjectureAt_def (s : ℕ) (d : Fin s → ℕ) :
    MultiDegreePolyDHJTwoConjectureAt s d =
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
          δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ S : Finset (Fin n), S.Nonempty ∧
            ∃ A : Finset (MultiDegTuple s d n),
              Disjoint A (multiDegPower S) ∧
              ∀ T : Finset (Fin s),
                (A ∪ (multiDegPower S).filter (fun x ↦ x.1 ∈ T)) ∈ 𝒜) := by rfl

/-- Logical characterization of `Combinatorics.MultiDegreePolyDHJTwoConjectureAt`. -/
@[simp, grind =]
lemma multiDegreePolyDHJTwoConjectureAt_iff (s : ℕ) (d : Fin s → ℕ) :
    MultiDegreePolyDHJTwoConjectureAt s d ↔
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
          δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ S : Finset (Fin n), S.Nonempty ∧
            ∃ A : Finset (MultiDegTuple s d n),
              Disjoint A (multiDegPower S) ∧
              ∀ T : Finset (Fin s),
                (A ∪ (multiDegPower S).filter (fun x ↦ x.1 ∈ T)) ∈ 𝒜 := by rfl

/-- **`k = 2` Multi-Degree Polynomial Density Hales–Jewett Conjecture**
(Gowers 2009; Karam 2026). -/
def MultiDegreePolyDHJTwoConjecture : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) → MultiDegreePolyDHJTwoConjectureAt s d

/-- Unfolding equality for `Combinatorics.MultiDegreePolyDHJTwoConjecture`. -/
lemma multiDegreePolyDHJTwoConjecture_def :
    MultiDegreePolyDHJTwoConjecture =
      (∀ s : ℕ, 1 ≤ s → ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) →
        MultiDegreePolyDHJTwoConjectureAt s d) := by rfl

/-- Logical characterization of `Combinatorics.MultiDegreePolyDHJTwoConjecture`. -/
@[simp, grind =]
lemma multiDegreePolyDHJTwoConjecture_iff :
    MultiDegreePolyDHJTwoConjecture ↔
      ∀ s : ℕ, 1 ≤ s → ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) →
        MultiDegreePolyDHJTwoConjectureAt s d := by rfl

end MultiDegPolyDHJ

section PolySquareCliqueDiff

/-- **Polynomial Difference Conjecture at degree tuple `d : Fin s → ℕ`** (Karam 2026):
every dense family `𝒜 ⊆ 𝒫([n]^{d₁} ⊔ ⋯ ⊔ [n]^{dₛ})` contains distinct `A ⊆ B` with
`B \ A = S^{d₁} ⊔ ⋯ ⊔ S^{dₛ}` for some `S ⊆ [n]`. -/
def PolynomialDifferenceConjectureAt (s : ℕ) (d : Fin s → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
      δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
      ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
        ∃ S : Finset (Fin n), B \ A = multiDegPower S

/-- Unfolding equality for `Combinatorics.PolynomialDifferenceConjectureAt`. -/
lemma polynomialDifferenceConjectureAt_def (s : ℕ) (d : Fin s → ℕ) :
    PolynomialDifferenceConjectureAt s d =
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
          δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
            ∃ S : Finset (Fin n), B \ A = multiDegPower S) := by rfl

/-- Logical characterization of `Combinatorics.PolynomialDifferenceConjectureAt`. -/
@[simp, grind =]
lemma polynomialDifferenceConjectureAt_iff (s : ℕ) (d : Fin s → ℕ) :
    PolynomialDifferenceConjectureAt s d ↔
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (Finset (MultiDegTuple s d n)),
          δ * (Fintype.card (Finset (MultiDegTuple s d n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
            ∃ S : Finset (Fin n), B \ A = multiDegPower S := by rfl

/-- **Polynomial Difference Conjecture** (Karam 2026): `PolynomialDifferenceConjectureAt s d` holds
for all `s ≥ 1` and all positive degree tuples `d : Fin s → ℕ`. -/
def PolynomialDifferenceConjecture : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) → PolynomialDifferenceConjectureAt s d

/-- Unfolding equality for `Combinatorics.PolynomialDifferenceConjecture`. -/
lemma polynomialDifferenceConjecture_def :
    PolynomialDifferenceConjecture =
      (∀ s : ℕ, 1 ≤ s → ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) →
        PolynomialDifferenceConjectureAt s d) := by rfl

/-- Logical characterization of `Combinatorics.PolynomialDifferenceConjecture`. -/
@[simp, grind =]
lemma polynomialDifferenceConjecture_iff :
    PolynomialDifferenceConjecture ↔
      ∀ s : ℕ, 1 ≤ s → ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) →
        PolynomialDifferenceConjectureAt s d := by rfl

/-- **Gowers' Square Difference Conjecture** (Gowers 2009): the `d = 2` case of the power-difference
conjecture (`Combinatorics.PowerDifferenceConjectureAt 2`). -/
def SquareDifferenceConjecture : Prop :=
  PowerDifferenceConjectureAt 2

/-- Unfolding equality for `Combinatorics.SquareDifferenceConjecture`. -/
lemma squareDifferenceConjecture_def :
    SquareDifferenceConjecture = PowerDifferenceConjectureAt 2 := by rfl

/-- Logical characterization of `Combinatorics.SquareDifferenceConjecture`. -/
@[simp, grind =]
lemma squareDifferenceConjecture_iff :
    SquareDifferenceConjecture ↔ PowerDifferenceConjectureAt 2 := by rfl

/-- Predicate asserting that `(H, G)` is a clique difference pair of simple graphs on `Fin n`:
`H` is a proper subgraph of `G` whose edge complement in `G` is the edge set of a clique on some
subset `S ⊆ Fin n`. -/
def IsCliqueDifferencePair {n : ℕ} (H G : SimpleGraph (Fin n)) : Prop :=
  H ≠ G ∧ H ≤ G ∧
    ∃ S : Finset (Fin n), ∀ x y : Fin n,
      (G.Adj x y ∧ ¬ H.Adj x y) ↔ (x ≠ y ∧ x ∈ S ∧ y ∈ S)

/-- Unfolding equality for `Combinatorics.IsCliqueDifferencePair`. -/
lemma isCliqueDifferencePair_def {n : ℕ} (H G : SimpleGraph (Fin n)) :
    IsCliqueDifferencePair H G =
      (H ≠ G ∧ H ≤ G ∧
        ∃ S : Finset (Fin n), ∀ x y : Fin n,
          (G.Adj x y ∧ ¬ H.Adj x y) ↔ (x ≠ y ∧ x ∈ S ∧ y ∈ S)) := by rfl

/-- Logical characterization of `Combinatorics.IsCliqueDifferencePair`. -/
@[simp, grind =]
lemma isCliqueDifferencePair_iff {n : ℕ} (H G : SimpleGraph (Fin n)) :
    IsCliqueDifferencePair H G ↔
      H ≠ G ∧ H ≤ G ∧
        ∃ S : Finset (Fin n), ∀ x y : Fin n,
          (G.Adj x y ∧ ¬ H.Adj x y) ↔ (x ≠ y ∧ x ∈ S ∧ y ∈ S) := by rfl

/-- **Gowers' Clique Difference Conjecture** (Gowers 2009): for every `δ > 0`, for sufficiently
large `n`, every collection of simple graphs on `Fin n` of density at least `δ` (i.e. cardinality
at least `δ * 2 ^ (n.choose 2)`) contains a clique difference pair `(H, G)`. -/
def CliqueDifferenceConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ 𝒢 : Finset (SimpleGraph (Fin n)),
      δ * ((2 : ℝ) ^ (n.choose 2)) ≤ (𝒢.card : ℝ) →
      ∃ H ∈ 𝒢, ∃ G ∈ 𝒢, IsCliqueDifferencePair H G

/-- Unfolding equality for `Combinatorics.CliqueDifferenceConjecture`. -/
lemma cliqueDifferenceConjecture_def :
    CliqueDifferenceConjecture =
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒢 : Finset (SimpleGraph (Fin n)),
          δ * ((2 : ℝ) ^ (n.choose 2)) ≤ (𝒢.card : ℝ) →
          ∃ H ∈ 𝒢, ∃ G ∈ 𝒢, IsCliqueDifferencePair H G) := by rfl

/-- Logical characterization of `Combinatorics.CliqueDifferenceConjecture`. -/
@[simp, grind =]
lemma cliqueDifferenceConjecture_iff :
    CliqueDifferenceConjecture ↔
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒢 : Finset (SimpleGraph (Fin n)),
          δ * ((2 : ℝ) ^ (n.choose 2)) ≤ (𝒢.card : ℝ) →
          ∃ H ∈ 𝒢, ∃ G ∈ 𝒢, IsCliqueDifferencePair H G := by rfl

end PolySquareCliqueDiff

section ImplicationsAndBaseCases

/-- Specializing the multi-degree polynomial DHJ conjecture to `d_i = i + 1` recovers
`Combinatorics.PolynomialDensityHalesJewettConjecture`. -/
theorem multiDegreePolyDHJConjecture_implies_polynomialDensityHalesJewettConjecture
    (h : MultiDegreePolyDHJConjecture) : PolynomialDensityHalesJewettConjecture := by
  intro k d hk hd
  exact h k d hk hd (fun m ↦ m.val + 1) (fun m ↦ Nat.succ_le_succ (Nat.zero_le m.val))

private def finsetMultiDegEquivFun (s : ℕ) (d : Fin s → ℕ) (n : ℕ) :
    Finset (MultiDegTuple s d n) ≃ (∀ i : Fin s, (Fin (d i) → Fin n) → Fin 2) where
  toFun A i u := if (⟨i, u⟩ : MultiDegTuple s d n) ∈ A then 1 else 0
  invFun x := Finset.univ.filter fun p ↦ x p.1 p.2 = 1
  left_inv A := by ext ⟨i, u⟩; simp
  right_inv x := by
    ext i u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Fin.exists_fin_two.mp ⟨x i u, rfl⟩ with h | h <;> simp [h]

/-- Taking `k = 2` in `MultiDegreePolyDHJConjecture` implies `MultiDegreePolyDHJTwoConjecture`. -/
theorem multiDegreePolyDHJConjecture_implies_two
    (h : MultiDegreePolyDHJConjecture) : MultiDegreePolyDHJTwoConjecture := by
  intro s hs d hd δ hδ
  obtain ⟨N, hN⟩ := h 2 s (by omega) hs d hd δ hδ
  refine ⟨N, fun n hn 𝒜 hcard ↦ ?_⟩
  let e := finsetMultiDegEquivFun s d n
  let ℬ := 𝒜.map e.toEmbedding
  have hcardB : δ * (Fintype.card (∀ i : Fin s, (Fin (d i) → Fin n) → Fin 2) : ℝ) ≤
      (ℬ.card : ℝ) := by
    simpa [ℬ, Fintype.card_congr e] using hcard
  obtain ⟨S, hSne, y, hy⟩ := hN n hn ℬ hcardB
  let x₀ : ∀ i : Fin s, (Fin (d i) → Fin n) → Fin 2 :=
    fun i u ↦ if hS : ∀ j, u j ∈ S then 0 else y i ⟨u, hS⟩
  let A : Finset (MultiDegTuple s d n) := e.symm x₀
  refine ⟨S, hSne, A, ?_, fun T ↦ ?_⟩
  · rw [Finset.disjoint_left]
    intro ⟨i, u⟩ huA huS
    have h1 : x₀ i u = 1 := (Finset.mem_filter.mp huA).2
    have h0 : x₀ i u = 0 := by simp [x₀, mem_multiDegPower.mp huS]
    exact absurd (h0.symm.trans h1) (by decide)
  · let xT : ∀ i : Fin s, (Fin (d i) → Fin n) → Fin 2 :=
      fun i u ↦ if hS : ∀ j, u j ∈ S then (if i ∈ T then 1 else 0) else y i ⟨u, hS⟩
    have hxT : IsMultiDegPolyDHJPoint S y xT := by
      refine ⟨fun i ↦ ⟨if i ∈ T then 1 else 0, fun u hu ↦ by simp [xT, hu]⟩,
        fun i u hu ↦ by simp [xT, hu]⟩
    have hmemB : xT ∈ ℬ := hy xT hxT
    have heq : e.symm xT = A ∪ (multiDegPower S).filter (fun p ↦ p.1 ∈ T) := by
      ext ⟨i, u⟩
      simp only [A, e, finsetMultiDegEquivFun, Equiv.coe_fn_symm_mk, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and, mem_multiDegPower]
      by_cases hu : ∀ j, u j ∈ S
      · simp [xT, x₀, hu]
      · simp [xT, x₀, hu]
    obtain ⟨B, hB, hBeq⟩ := Finset.mem_map.mp hmemB
    simp only [Equiv.toEmbedding_apply] at hBeq
    have hB' : B = A ∪ (multiDegPower S).filter (fun p ↦ p.1 ∈ T) := by
      rw [← heq, ← hBeq, Equiv.symm_apply_apply]
    exact hB' ▸ hB

/-- `MultiDegreePolyDHJTwoConjecture` implies `PolynomialDifferenceConjecture` by taking `T = ∅`
and `T = Finset.univ`. -/
theorem multiDegreePolyDHJTwoConjecture_implies_polynomialDifferenceConjecture
    (h : MultiDegreePolyDHJTwoConjecture) : PolynomialDifferenceConjecture := by
  intro s hs d hd δ hδ
  obtain ⟨N, hN⟩ := h s hs d hd δ hδ
  refine ⟨N, fun n hn 𝒜 hcard ↦ ?_⟩
  obtain ⟨S, hSne, A, hdisj, hT⟩ := hN n hn 𝒜 hcard
  have hA : A ∈ 𝒜 := by simpa using hT ∅
  have hB : A ∪ multiDegPower S ∈ 𝒜 := by simpa using hT Finset.univ
  have hdiff : (A ∪ multiDegPower S) \ A = multiDegPower S :=
    Finset.union_sdiff_cancel_left hdisj
  have hne : A ≠ A ∪ multiDegPower S := by
    intro heq
    have hemp : (multiDegPower (d := d) S).Nonempty :=
      (multiDegPower_nonempty_iff hs hd).mpr hSne
    rw [← hdiff, ← heq, Finset.sdiff_self] at hemp
    exact Finset.not_nonempty_empty hemp
  exact ⟨A, hA, A ∪ multiDegPower S, hB, hne, Finset.subset_union_left, S, hdiff⟩

private def multiDegOneEquiv (d n : ℕ) : MultiDegTuple 1 (fun _ ↦ d) n ≃ (Fin d → Fin n) where
  toFun p := p.2
  invFun u := ⟨0, u⟩
  left_inv p := by rcases p with ⟨i, u⟩; rw [Fin.eq_zero i]
  right_inv _ := rfl

/-- Specializing `PolynomialDifferenceConjecture` to `s = 1` recovers
`Combinatorics.PowerDifferenceConjecture`. -/
theorem polynomialDifferenceConjecture_implies_powerDifferenceConjecture
    (h : PolynomialDifferenceConjecture) : PowerDifferenceConjecture := by
  intro d hd δ hδ
  obtain ⟨N, hN⟩ := h 1 le_rfl (fun _ ↦ d) (fun _ ↦ hd) δ hδ
  refine ⟨N, fun n hn 𝒜 hcard ↦ ?_⟩
  let e := multiDegOneEquiv d n
  let eSet : Finset (Fin d → Fin n) ≃ Finset (MultiDegTuple 1 (fun _ ↦ d) n) :=
    Equiv.finsetCongr e.symm
  let ℬ := 𝒜.map eSet.toEmbedding
  have hcardB : δ * (Fintype.card (Finset (MultiDegTuple 1 (fun _ ↦ d) n)) : ℝ) ≤
      (ℬ.card : ℝ) := by
    simpa [ℬ, Fintype.card_congr eSet] using hcard
  obtain ⟨A', hA', B', hB', hne', hsub', S, hdiff'⟩ := hN n hn ℬ hcardB
  obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hA'
  obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hB'
  simp only [Equiv.toEmbedding_apply] at hne' hsub' hdiff'
  refine ⟨A, hA, B, hB, fun hab ↦ hne' (congrArg eSet hab), ?_, S, ?_⟩
  · intro u hu
    have hmem : e.symm u ∈ eSet B := hsub' (by simpa [eSet] using hu)
    simpa [eSet] using hmem
  · ext u
    have hmem : e.symm u ∈ eSet B \ eSet A ↔ e.symm u ∈ multiDegPower (d := fun _ ↦ d) S := by
      rw [hdiff']
    simpa [eSet, e, multiDegOneEquiv, Finset.mem_sdiff, mem_multiDegPower,
      Fintype.mem_piFinset] using hmem

/-- `Combinatorics.PowerDifferenceConjecture` implies `Combinatorics.SquareDifferenceConjecture`. -/
theorem powerDifferenceConjecture_implies_squareDifferenceConjecture
    (h : PowerDifferenceConjecture) : SquareDifferenceConjecture :=
  h 2 (by omega)

/-- Unconditional base case `s = 1, d₁ = 1` of `PolynomialDifferenceConjectureAt`, deduced from
`Combinatorics.powerDifferenceConjectureAt_one`. -/
theorem polynomialDifferenceConjectureAt_one_one :
    PolynomialDifferenceConjectureAt 1 (fun _ ↦ 1) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := powerDifferenceConjectureAt_one δ hδ
  refine ⟨N, fun n hn 𝒜 hcard ↦ ?_⟩
  let e := multiDegOneEquiv 1 n
  let eSet : Finset (MultiDegTuple 1 (fun _ ↦ 1) n) ≃ Finset (Fin 1 → Fin n) :=
    Equiv.finsetCongr e
  let ℬ := 𝒜.map eSet.toEmbedding
  have hcardB : δ * (Fintype.card (Finset (Fin 1 → Fin n)) : ℝ) ≤ (ℬ.card : ℝ) := by
    simpa [ℬ, Fintype.card_congr eSet] using hcard
  obtain ⟨A', hA', B', hB', hne', hsub', S, hdiff'⟩ := hN n hn ℬ hcardB
  obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hA'
  obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hB'
  simp only [Equiv.toEmbedding_apply] at hne' hsub' hdiff'
  refine ⟨A, hA, B, hB, fun hab ↦ hne' (congrArg eSet hab), ?_, S, ?_⟩
  · intro p hp
    have hmem : e p ∈ eSet B := hsub' (by simpa [eSet] using hp)
    simpa [eSet] using hmem
  · ext ⟨i, u⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hmem : e ⟨0, u⟩ ∈ eSet B \ eSet A ↔
        e ⟨0, u⟩ ∈ Fintype.piFinset (fun _ : Fin 1 ↦ S) := by
      rw [hdiff']
    simpa [eSet, e, multiDegOneEquiv, Finset.mem_sdiff, mem_multiDegPower,
      Fintype.mem_piFinset] using hmem

/-- Sharpness boundary: `PolynomialDifferenceConjectureAt 1 (fun _ ↦ 0)` is false, showing the
positivity hypothesis `1 ≤ d i` cannot be omitted. -/
theorem not_polynomialDifferenceConjectureAt_zero_deg :
    ¬ PolynomialDifferenceConjectureAt 1 (fun _ ↦ 0) := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  let x₀ : MultiDegTuple 1 (fun _ ↦ 0) N := ⟨0, Fin.elim0⟩
  let 𝒜 : Finset (Finset (MultiDegTuple 1 (fun _ ↦ 0) N)) := {{x₀}}
  have huniq : Fintype.card (MultiDegTuple 1 (fun _ ↦ 0) N) = 1 := by
    rw [Fintype.card_sigma]
    simp
  have hcard : (1 / 2 : ℝ) *
      (Fintype.card (Finset (MultiDegTuple 1 (fun _ ↦ 0) N)) : ℝ) ≤ (𝒜.card : ℝ) := by
    rw [Fintype.card_finset, huniq]
    norm_num [𝒜]
  obtain ⟨A, hA, B, hB, hne, _, _, _⟩ := hN N le_rfl 𝒜 hcard
  simp only [𝒜, Finset.mem_singleton] at hA hB
  exact hne (hA.trans hB.symm)

/-- Concrete non-vacuity witness for `Combinatorics.IsCliqueDifferencePair` on `Fin 2`. -/
theorem exists_cliqueDifferencePair_fin_two_witness :
    ∃ H G : SimpleGraph (Fin 2), IsCliqueDifferencePair H G := by
  refine ⟨⊥, ⊤, ?_, bot_le, Finset.univ, fun x y ↦ by simp⟩
  intro h
  have h01 : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 ↔ (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by rw [h]
  simp at h01

end ImplicationsAndBaseCases

end Combinatorics
