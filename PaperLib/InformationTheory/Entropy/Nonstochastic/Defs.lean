module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic

/-!
# Uncertain Variables, Non-Stochastic Entropies, and Brute-Force Guessing Leakage

Foundational definitions and structural lemmas for non-stochastic information theory and
brute-force guessing leakage over nonempty uncertainty spaces:

- Marginal, joint, family-joint, and conditional ranges (`PaperLib.InformationTheory.marginalRange`,
  `PaperLib.InformationTheory.jointRange`, `PaperLib.InformationTheory.familyJointRange`,
  `PaperLib.InformationTheory.condRangeEvent`, `PaperLib.InformationTheory.condRange`,
  `PaperLib.InformationTheory.condRange₂`) together with canonical finite-range finset projections
  (`PaperLib.InformationTheory.marginalFinset`, `PaperLib.InformationTheory.condFinset`) and
  minimum conditional cardinality (`PaperLib.InformationTheory.minCondCard`).
- Hartley entropy $H_0(X)$, conditional Hartley entropy $H_0(X \mid Y)$, and $0$-mutual
  information $I_0(X; Y)$ (`PaperLib.InformationTheory.hartleyEntropy`,
  `PaperLib.InformationTheory.condHartleyEntropy`, `PaperLib.InformationTheory.zeroMutualInfo`,
  plus base-$b$ variants).
- Unrelatedness, conditional unrelatedness, and uncertain Markov chains $X - Y - Z$ and
  $U - X - Y - Z$ (`PaperLib.InformationTheory.Unrelated`,
  `PaperLib.InformationTheory.CondUnrelated`, `PaperLib.InformationTheory.FamilyUnrelated`,
  `PaperLib.InformationTheory.FamilyCondUnrelated`,
  `PaperLib.InformationTheory.UncertainMarkov`, `PaperLib.InformationTheory.UncertainMarkov4`),
  including symmetry, joint-product characterizations, and functional closure under $U = g \circ X$.
- Non-stochastic brute-force guessing leakage $\mathcal{L}(U \to Y)$ and
  $\varepsilon$-identifiability (`PaperLib.InformationTheory.guessingLeakage`,
  `PaperLib.InformationTheory.guessingLeakageBase`,
  `PaperLib.InformationTheory.IsNonstochasticIdentifiable`), together with the supremum
  representation, nonnegativity, vanishing under unrelatedness, and the non-stochastic
  data-processing inequality.

## Main declarations

- `PaperLib.InformationTheory.marginalRange`, `PaperLib.InformationTheory.jointRange`,
  `PaperLib.InformationTheory.familyJointRange`, `PaperLib.InformationTheory.condRangeEvent`,
  `PaperLib.InformationTheory.condRange`, `PaperLib.InformationTheory.condRange₂`,
  `PaperLib.InformationTheory.marginalFinset`, `PaperLib.InformationTheory.condFinset`,
  `PaperLib.InformationTheory.minCondCard`.
- `PaperLib.InformationTheory.hartleyEntropyBase`, `PaperLib.InformationTheory.hartleyEntropy`,
  `PaperLib.InformationTheory.condHartleyEntropyBase`,
  `PaperLib.InformationTheory.condHartleyEntropy`,
  `PaperLib.InformationTheory.zeroMutualInfoBase`, `PaperLib.InformationTheory.zeroMutualInfo`.
- `PaperLib.InformationTheory.Unrelated`, `PaperLib.InformationTheory.CondUnrelated`,
  `PaperLib.InformationTheory.FamilyUnrelated`, `PaperLib.InformationTheory.FamilyCondUnrelated`,
  `PaperLib.InformationTheory.UncertainMarkov`, `PaperLib.InformationTheory.UncertainMarkov4`.
- `PaperLib.InformationTheory.guessingLeakageBase`, `PaperLib.InformationTheory.guessingLeakage`,
  `PaperLib.InformationTheory.guessingLeakage_eq_sup`,
  `PaperLib.InformationTheory.guessingLeakage_nonneg`,
  `PaperLib.InformationTheory.guessingLeakage_eq_zero_of_unrelated`,
  `PaperLib.InformationTheory.guessingLeakage_dpi`,
  `PaperLib.InformationTheory.IsNonstochasticIdentifiableBase`,
  `PaperLib.InformationTheory.IsNonstochasticIdentifiable`.

## References

* Ni Ding, Farhad Farokhi, *Measuring Information Leakage in Non-stochastic Brute-Force
  Guessing*, arXiv:2107.01113 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.InformationTheory

section Ranges

variable {Ω α β γ δ : Type*}

/-- Marginal range $\llbracket X \rrbracket = \{X(\omega) : \omega \in \Omega\}$ of an
uncertain variable $X : \Omega \to \alpha$. -/
@[expose] def marginalRange (X : Ω → α) : Set α := Set.range X

/-- Definitional unfolding of `marginalRange`. -/
lemma marginalRange_def (X : Ω → α) : marginalRange X = Set.range X := (rfl)

/-- Membership characterization for `marginalRange`. -/
@[simp, grind =]
lemma mem_marginalRange (X : Ω → α) (x : α) : x ∈ marginalRange X ↔ ∃ ω, X ω = x :=
  Set.mem_range

/-- On a nonempty uncertainty space, every uncertain variable has nonempty marginal range. -/
lemma marginalRange_nonempty [Nonempty Ω] (X : Ω → α) : (marginalRange X).Nonempty :=
  Set.range_nonempty X

/-- Joint range $\llbracket X, Y \rrbracket = \{(X(\omega), Y(\omega)) : \omega \in \Omega\}$ of
two uncertain variables $X : \Omega \to \alpha$ and $Y : \Omega \to \beta$. -/
@[expose] def jointRange (X : Ω → α) (Y : Ω → β) : Set (α × β) := Set.range fun ω ↦ (X ω, Y ω)

/-- Definitional unfolding of `jointRange`. -/
lemma jointRange_def (X : Ω → α) (Y : Ω → β) :
    jointRange X Y = Set.range fun ω ↦ (X ω, Y ω) := (rfl)

/-- Membership characterization for `jointRange`. -/
@[simp, grind =]
lemma mem_jointRange (X : Ω → α) (Y : Ω → β) (p : α × β) :
    p ∈ jointRange X Y ↔ ∃ ω, (X ω, Y ω) = p :=
  Set.mem_range

/-- On a nonempty uncertainty space, every pair of uncertain variables has nonempty joint range. -/
lemma jointRange_nonempty [Nonempty Ω] (X : Ω → α) (Y : Ω → β) :
    (jointRange X Y).Nonempty :=
  Set.range_nonempty _

/-- The joint range $\llbracket X, Y \rrbracket$ is contained in
$\llbracket X \rrbracket \times \llbracket Y \rrbracket$. -/
lemma jointRange_subset_prod (X : Ω → α) (Y : Ω → β) :
    jointRange X Y ⊆ marginalRange X ×ˢ marginalRange Y := by
  rintro ⟨x, y⟩ ⟨ω, hω⟩
  rcases Prod.ext_iff.mp hω with ⟨hx, hy⟩
  exact ⟨⟨ω, hx⟩, ⟨ω, hy⟩⟩

/-- If $X$ and $Y$ have finite marginal ranges, then their joint range is finite. -/
lemma jointRange_finite {X : Ω → α} {Y : Ω → β}
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    (jointRange X Y).Finite :=
  (hX.prod hY).subset (jointRange_subset_prod X Y)

/-- Joint range $\llbracket (X_i)_{i \in \iota} \rrbracket$ of a family of uncertain variables
$X_i : \Omega \to \alpha_i$. -/
def familyJointRange {ι : Type*} {α : ι → Type*} (X : ∀ i : ι, Ω → α i) :
    Set (∀ i : ι, α i) :=
  Set.range fun ω i ↦ X i ω

/-- Definitional unfolding of `familyJointRange`. -/
lemma familyJointRange_def {ι : Type*} {α : ι → Type*} (X : ∀ i : ι, Ω → α i) :
    familyJointRange X = Set.range fun ω i ↦ X i ω := (rfl)

/-- Membership characterization for `familyJointRange`. -/
@[simp, grind =]
lemma mem_familyJointRange {ι : Type*} {α : ι → Type*} (X : ∀ i : ι, Ω → α i)
    (f : ∀ i : ι, α i) :
    f ∈ familyJointRange X ↔ ∃ ω, (fun i ↦ X i ω) = f :=
  Set.mem_range

/-- Event-conditioned range $\llbracket X \mid Y(\omega) \in S \rrbracket$ of $X$ given
$Y \in S$. -/
def condRangeEvent (X : Ω → α) (Y : Ω → β) (S : Set β) : Set α :=
  {x | ∃ ω, X ω = x ∧ Y ω ∈ S}

/-- Definitional unfolding of `condRangeEvent`. -/
lemma condRangeEvent_def (X : Ω → α) (Y : Ω → β) (S : Set β) :
    condRangeEvent X Y S = {x | ∃ ω, X ω = x ∧ Y ω ∈ S} := (rfl)

/-- Membership characterization for `condRangeEvent`. -/
@[simp, grind =]
lemma mem_condRangeEvent (X : Ω → α) (Y : Ω → β) (S : Set β) (x : α) :
    x ∈ condRangeEvent X Y S ↔ ∃ ω, X ω = x ∧ Y ω ∈ S :=
  Iff.rfl

/-- Conditional range $\llbracket X \mid Y(\omega) = y \rrbracket$ of $X$ given $Y = y$. -/
@[expose] def condRange (X : Ω → α) (Y : Ω → β) (y : β) : Set α :=
  {x | ∃ ω, X ω = x ∧ Y ω = y}

/-- Definitional unfolding of `condRange`. -/
lemma condRange_def (X : Ω → α) (Y : Ω → β) (y : β) :
    condRange X Y y = {x | ∃ ω, X ω = x ∧ Y ω = y} := (rfl)

/-- Membership characterization for `condRange`. -/
@[simp, grind =]
lemma mem_condRange (X : Ω → α) (Y : Ω → β) (y : β) (x : α) :
    x ∈ condRange X Y y ↔ ∃ ω, X ω = x ∧ Y ω = y :=
  Iff.rfl

/-- Singleton event conditioning coincides with `condRange`. -/
@[simp]
lemma condRangeEvent_singleton (X : Ω → α) (Y : Ω → β) (y : β) :
    condRangeEvent X Y {y} = condRange X Y y :=
  (rfl)

/-- Every conditional range $\llbracket X \mid Y = y \rrbracket$ is a subset of
$\llbracket X \rrbracket$. -/
lemma condRange_subset_marginalRange (X : Ω → α) (Y : Ω → β) (y : β) :
    condRange X Y y ⊆ marginalRange X := by
  rintro x ⟨ω, hx, _⟩
  exact ⟨ω, hx⟩

/-- $\llbracket X \mid Y = y \rrbracket$ is nonempty if and only if
$y \in \llbracket Y \rrbracket$. -/
@[simp]
lemma condRange_nonempty_iff (X : Ω → α) (Y : Ω → β) (y : β) :
    (condRange X Y y).Nonempty ↔ y ∈ marginalRange Y := by
  constructor
  · rintro ⟨x, ω, _, hy⟩
    exact ⟨ω, hy⟩
  · rintro ⟨ω, hy⟩
    exact ⟨X ω, ω, rfl, hy⟩

/-- If $X$ has finite marginal range, then every conditional range
$\llbracket X \mid Y = y \rrbracket$ is finite. -/
lemma condRange_finite (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) (y : β) :
    (condRange X Y y).Finite :=
  hX.subset (condRange_subset_marginalRange X Y y)

/-- Conditional range of a post-composed variable $g \circ X$ given $Y = y$. -/
lemma condRange_comp_left (g : α → δ) (X : Ω → α) (Y : Ω → β) (y : β) :
    condRange (g ∘ X) Y y = g '' condRange X Y y := by
  ext d
  simp only [mem_condRange, Function.comp_apply, Set.mem_image]
  constructor
  · rintro ⟨ω, rfl, hy⟩
    exact ⟨X ω, ⟨ω, rfl, hy⟩, rfl⟩
  · rintro ⟨x, ⟨ω, rfl, hy⟩, rfl⟩
    exact ⟨ω, rfl, hy⟩

/-- Two-variable conditional range
$\llbracket X_1 \mid X_2(\omega) = x_2, Y(\omega) = y \rrbracket$. -/
def condRange₂ (X₁ : Ω → α) (X₂ : Ω → β) (Y : Ω → γ) (x₂ : β) (y : γ) : Set α :=
  {x₁ | ∃ ω, X₁ ω = x₁ ∧ X₂ ω = x₂ ∧ Y ω = y}

/-- Definitional unfolding of `condRange₂`. -/
lemma condRange₂_def (X₁ : Ω → α) (X₂ : Ω → β) (Y : Ω → γ) (x₂ : β) (y : γ) :
    condRange₂ X₁ X₂ Y x₂ y = {x₁ | ∃ ω, X₁ ω = x₁ ∧ X₂ ω = x₂ ∧ Y ω = y} := (rfl)

/-- Membership characterization for `condRange₂`. -/
@[simp, grind =]
lemma mem_condRange₂ (X₁ : Ω → α) (X₂ : Ω → β) (Y : Ω → γ) (x₂ : β) (y : γ) (x₁ : α) :
    x₁ ∈ condRange₂ X₁ X₂ Y x₂ y ↔ ∃ ω, X₁ ω = x₁ ∧ X₂ ω = x₂ ∧ Y ω = y :=
  Iff.rfl

/-- Canonical `Finset` representing the finite marginal range $\llbracket X \rrbracket$. -/
def marginalFinset (X : Ω → α) (hX : (marginalRange X).Finite) : Finset α :=
  hX.toFinset

/-- Definitional unfolding of `marginalFinset`. -/
lemma marginalFinset_def (X : Ω → α) (hX : (marginalRange X).Finite) :
    marginalFinset X hX = hX.toFinset := (rfl)

/-- Membership characterization for `marginalFinset`. -/
@[simp, grind =]
lemma mem_marginalFinset (X : Ω → α) (hX : (marginalRange X).Finite) (x : α) :
    x ∈ marginalFinset X hX ↔ x ∈ marginalRange X :=
  hX.mem_toFinset

/-- Coercion of `marginalFinset` back to `Set α`. -/
@[simp]
lemma coe_marginalFinset (X : Ω → α) (hX : (marginalRange X).Finite) :
    (marginalFinset X hX : Set α) = marginalRange X :=
  hX.coe_toFinset

/-- On a nonempty uncertainty space, `marginalFinset` is nonempty. -/
lemma marginalFinset_nonempty [Nonempty Ω] (X : Ω → α) (hX : (marginalRange X).Finite) :
    (marginalFinset X hX).Nonempty := by
  obtain ⟨x, hx⟩ := marginalRange_nonempty X
  exact ⟨x, (mem_marginalFinset X hX x).mpr hx⟩

/-- On a nonempty uncertainty space, the cardinality of `marginalFinset` is positive. -/
lemma card_marginalFinset_pos [Nonempty Ω] (X : Ω → α) (hX : (marginalRange X).Finite) :
    0 < (marginalFinset X hX).card :=
  Finset.card_pos.mpr (marginalFinset_nonempty X hX)

/-- Canonical `Finset` representing the finite conditional range
$\llbracket X \mid Y(\omega) = y \rrbracket$. -/
def condFinset (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) (y : β) : Finset α :=
  (condRange_finite X Y hX y).toFinset

/-- Definitional unfolding of `condFinset`. -/
lemma condFinset_def (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) (y : β) :
    condFinset X Y hX y = (condRange_finite X Y hX y).toFinset := (rfl)

/-- Membership characterization for `condFinset`. -/
@[simp, grind =]
lemma mem_condFinset (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) (y : β) (x : α) :
    x ∈ condFinset X Y hX y ↔ x ∈ condRange X Y y :=
  (condRange_finite X Y hX y).mem_toFinset

/-- Coercion of `condFinset` back to `Set α`. -/
@[simp]
lemma coe_condFinset (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) (y : β) :
    (condFinset X Y hX y : Set α) = condRange X Y y :=
  (condRange_finite X Y hX y).coe_toFinset

/-- Every `condFinset` is a subset of `marginalFinset`. -/
lemma condFinset_subset_marginalFinset (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite)
    (y : β) :
    condFinset X Y hX y ⊆ marginalFinset X hX := by
  intro x hx
  rw [mem_marginalFinset]
  exact condRange_subset_marginalRange X Y y ((mem_condFinset X Y hX y x).mp hx)

/-- Cardinality of `condFinset` is at most that of `marginalFinset`. -/
lemma card_condFinset_le (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) (y : β) :
    (condFinset X Y hX y).card ≤ (marginalFinset X hX).card :=
  Finset.card_le_card (condFinset_subset_marginalFinset X Y hX y)

/-- For $y \in \llbracket Y \rrbracket$, `condFinset` has strictly positive cardinality. -/
lemma card_condFinset_pos (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite)
    {y : β} (hy : y ∈ marginalRange Y) :
    0 < (condFinset X Y hX y).card := by
  obtain ⟨x, hx⟩ := (condRange_nonempty_iff X Y y).mpr hy
  exact Finset.card_pos.mpr ⟨x, (mem_condFinset X Y hX y x).mpr hx⟩

/-- Post-composition preserves finiteness of the marginal range. -/
lemma marginalRange_finite_comp (g : α → δ) {X : Ω → α} (hX : (marginalRange X).Finite) :
    (marginalRange (g ∘ X)).Finite := by
  rw [marginalRange_def, Set.range_comp]
  exact hX.image g

/-- Image characterization for `marginalFinset` under post-composition. -/
lemma marginalFinset_comp [DecidableEq δ] (g : α → δ) (X : Ω → α)
    (hX : (marginalRange X).Finite) :
    marginalFinset (g ∘ X) (marginalRange_finite_comp g hX) =
      (marginalFinset X hX).image g := by
  ext d
  simp only [mem_marginalFinset, mem_marginalRange, Function.comp_apply, Finset.mem_image]
  constructor
  · rintro ⟨ω, rfl⟩
    exact ⟨X ω, ⟨ω, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨ω, rfl⟩, rfl⟩
    exact ⟨ω, rfl⟩

/-- Image characterization for `condFinset` under post-composition. -/
lemma condFinset_comp_left [DecidableEq δ] (g : α → δ) (X : Ω → α) (Y : Ω → β)
    (hX : (marginalRange X).Finite) (y : β) :
    condFinset (g ∘ X) Y (marginalRange_finite_comp g hX) y =
      (condFinset X Y hX y).image g := by
  ext d
  simp only [mem_condFinset, Finset.mem_image]
  rw [condRange_comp_left]
  rfl

/-- Minimum conditional range cardinality
$\min_{y \in \llbracket Y \rrbracket} |\llbracket X \mid Y(\omega) = y \rrbracket|$. -/
def minCondCard (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) : ℕ :=
  (marginalFinset Y hY).inf' (marginalFinset_nonempty Y hY) fun y ↦ (condFinset X Y hX y).card

/-- Definitional unfolding of `minCondCard`. -/
lemma minCondCard_def (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    minCondCard X Y hX hY =
      (marginalFinset Y hY).inf' (marginalFinset_nonempty Y hY)
        fun y ↦ (condFinset X Y hX y).card :=
  (rfl)

/-- For every $y \in \llbracket Y \rrbracket$,
`minCondCard X Y hX hY ≤ (condFinset X Y hX y).card`. -/
lemma minCondCard_le (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    {y : β} (hy : y ∈ marginalRange Y) :
    minCondCard X Y hX hY ≤ (condFinset X Y hX y).card := by
  rw [minCondCard_def]
  exact Finset.inf'_le (fun z ↦ (condFinset X Y hX z).card)
    ((mem_marginalFinset Y hY y).mpr hy)

/-- Existence of $y^* \in \llbracket Y \rrbracket$ attaining `minCondCard`. -/
lemma exists_mem_marginalRange_card_condFinset_eq_minCondCard (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    ∃ y ∈ marginalRange Y, (condFinset X Y hX y).card = minCondCard X Y hX hY := by
  rw [minCondCard_def]
  obtain ⟨y, hy, hy_eq⟩ := Finset.exists_mem_eq_inf' (marginalFinset_nonempty Y hY)
    (fun z ↦ (condFinset X Y hX z).card)
  exact ⟨y, (mem_marginalFinset Y hY y).mp hy, hy_eq.symm⟩

/-- On a nonempty uncertainty space, `1 ≤ minCondCard X Y hX hY`. -/
lemma one_le_minCondCard (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    1 ≤ minCondCard X Y hX hY := by
  obtain ⟨y, hy, hy_eq⟩ := exists_mem_marginalRange_card_condFinset_eq_minCondCard X Y hX hY
  rw [← hy_eq]
  exact card_condFinset_pos X Y hX hy

/-- On a nonempty uncertainty space, `0 < minCondCard X Y hX hY`. -/
lemma minCondCard_pos (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    0 < minCondCard X Y hX hY :=
  one_le_minCondCard X Y hX hY

/-- `minCondCard X Y hX hY ≤ (marginalFinset X hX).card`. -/
lemma minCondCard_le_card_marginalFinset (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    minCondCard X Y hX hY ≤ (marginalFinset X hX).card := by
  obtain ⟨y, _, hy_eq⟩ := exists_mem_marginalRange_card_condFinset_eq_minCondCard X Y hX hY
  rw [← hy_eq]
  exact card_condFinset_le X Y hX y

end Ranges

section Entropies

variable {Ω α β : Type*}

/-- Base-$b$ Hartley entropy $H_0(X) = \log_b |\llbracket X \rrbracket|$ of a finite-range
uncertain variable $X$. -/
def hartleyEntropyBase (b : ℝ) (X : Ω → α) (hX : (marginalRange X).Finite) : ℝ :=
  Real.logb b (marginalFinset X hX).card

/-- Definitional unfolding of `hartleyEntropyBase`. -/
lemma hartleyEntropyBase_def (b : ℝ) (X : Ω → α) (hX : (marginalRange X).Finite) :
    hartleyEntropyBase b X hX = Real.logb b (marginalFinset X hX).card := (rfl)

/-- Natural-logarithm Hartley entropy $H_0(X) = \log |\llbracket X \rrbracket|$ of a finite-range
uncertain variable $X$. -/
def hartleyEntropy (X : Ω → α) (hX : (marginalRange X).Finite) : ℝ :=
  Real.log (marginalFinset X hX).card

/-- Definitional unfolding of `hartleyEntropy`. -/
lemma hartleyEntropy_def (X : Ω → α) (hX : (marginalRange X).Finite) :
    hartleyEntropy X hX = Real.log (marginalFinset X hX).card := (rfl)

/-- Relation between base-$b$ and natural-logarithm Hartley entropy. -/
lemma hartleyEntropyBase_eq_div_log (b : ℝ) (X : Ω → α) (hX : (marginalRange X).Finite) :
    hartleyEntropyBase b X hX = hartleyEntropy X hX / Real.log b := (rfl)

/-- On a nonempty uncertainty space, natural Hartley entropy is nonnegative. -/
lemma hartleyEntropy_nonneg [Nonempty Ω] (X : Ω → α) (hX : (marginalRange X).Finite) :
    0 ≤ hartleyEntropy X hX := by
  rw [hartleyEntropy_def]
  apply Real.log_nonneg
  exact_mod_cast card_marginalFinset_pos X hX

/-- On a nonempty uncertainty space with base $b > 1$, base-$b$ Hartley entropy is nonnegative. -/
lemma hartleyEntropyBase_nonneg [Nonempty Ω] {b : ℝ} (hb : 1 < b) (X : Ω → α)
    (hX : (marginalRange X).Finite) :
    0 ≤ hartleyEntropyBase b X hX := by
  rw [hartleyEntropyBase_def]
  apply Real.logb_nonneg hb
  exact_mod_cast card_marginalFinset_pos X hX

/-- Base-$b$ conditional Hartley entropy
$H_0(X \mid Y) =
\max_{y \in \llbracket Y \rrbracket} \log_b |\llbracket X \mid Y(\omega) = y \rrbracket|$. -/
def condHartleyEntropyBase (b : ℝ) (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) : ℝ :=
  (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
    fun y ↦ Real.logb b (condFinset X Y hX y).card

/-- Definitional unfolding of `condHartleyEntropyBase`. -/
lemma condHartleyEntropyBase_def (b : ℝ) (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    condHartleyEntropyBase b X Y hX hY =
      (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
        fun y ↦ Real.logb b (condFinset X Y hX y).card :=
  (rfl)

/-- Natural-logarithm conditional Hartley entropy
$H_0(X \mid Y) =
\max_{y \in \llbracket Y \rrbracket} \log |\llbracket X \mid Y(\omega) = y \rrbracket|$. -/
def condHartleyEntropy (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) : ℝ :=
  (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
    fun y ↦ Real.log (condFinset X Y hX y).card

/-- Definitional unfolding of `condHartleyEntropy`. -/
lemma condHartleyEntropy_def (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    condHartleyEntropy X Y hX hY =
      (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
        fun y ↦ Real.log (condFinset X Y hX y).card :=
  (rfl)

/-- Base-$b$ $0$-mutual information $I_0(X; Y) = H_0(X) - H_0(X \mid Y)$. -/
def zeroMutualInfoBase (b : ℝ) (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) : ℝ :=
  hartleyEntropyBase b X hX - condHartleyEntropyBase b X Y hX hY

/-- Definitional unfolding of `zeroMutualInfoBase`. -/
lemma zeroMutualInfoBase_def (b : ℝ) (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    zeroMutualInfoBase b X Y hX hY =
      hartleyEntropyBase b X hX - condHartleyEntropyBase b X Y hX hY :=
  (rfl)

/-- Natural-logarithm $0$-mutual information $I_0(X; Y) = H_0(X) - H_0(X \mid Y)$. -/
def zeroMutualInfo (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) : ℝ :=
  hartleyEntropy X hX - condHartleyEntropy X Y hX hY

/-- Definitional unfolding of `zeroMutualInfo`. -/
lemma zeroMutualInfo_def (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    zeroMutualInfo X Y hX hY = hartleyEntropy X hX - condHartleyEntropy X Y hX hY :=
  (rfl)

/-- $0$-mutual information is nonnegative: $0 \le I_0(X; Y)$. -/
lemma zeroMutualInfo_nonneg (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    0 ≤ zeroMutualInfo X Y hX hY := by
  rw [zeroMutualInfo_def, sub_nonneg, condHartleyEntropy_def, hartleyEntropy_def]
  refine Finset.sup'_le (marginalFinset_nonempty Y hY) _ fun y hy ↦ ?_
  have hy' : y ∈ marginalRange Y := (mem_marginalFinset Y hY y).mp hy
  refine Real.log_le_log ?_ ?_
  · exact_mod_cast card_condFinset_pos X Y hX hy'
  · exact_mod_cast card_condFinset_le X Y hX y

end Entropies

section UnrelatedAndMarkov

variable {Ω α β γ δ : Type*}

/-- Uncertain variables $X$ and $Y$ are unrelated if
$\llbracket X \mid Y(\omega) = y \rrbracket = \llbracket X \rrbracket$ for every
$y \in \llbracket Y \rrbracket$. -/
def Unrelated (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ y ∈ marginalRange Y, condRange X Y y = marginalRange X

/-- Definitional unfolding of `Unrelated`. -/
lemma unrelated_def (X : Ω → α) (Y : Ω → β) :
    Unrelated X Y ↔ ∀ y ∈ marginalRange Y, condRange X Y y = marginalRange X :=
  Iff.rfl

/-- $X$ and $Y$ are unrelated if and only if
$\llbracket X, Y \rrbracket = \llbracket X \rrbracket \times \llbracket Y \rrbracket$. -/
theorem unrelated_iff_jointRange_eq_prod (X : Ω → α) (Y : Ω → β) :
    Unrelated X Y ↔ jointRange X Y = marginalRange X ×ˢ marginalRange Y := by
  rw [unrelated_def]
  constructor
  · intro h
    refine Set.Subset.antisymm (jointRange_subset_prod X Y) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : x ∈ condRange X Y y := by rw [h y hy]; exact hx
    rcases (mem_condRange X Y y x).mp hx' with ⟨ω, rfl, rfl⟩
    exact ⟨ω, rfl⟩
  · intro h y hy
    refine Set.Subset.antisymm (condRange_subset_marginalRange X Y y) ?_
    intro x hx
    have hxy : (x, y) ∈ jointRange X Y := by rw [h]; exact ⟨hx, hy⟩
    rcases (mem_jointRange X Y (x, y)).mp hxy with ⟨ω, hω⟩
    rcases Prod.ext_iff.mp hω with ⟨rfl, rfl⟩
    exact ⟨ω, rfl, rfl⟩

/-- Unrelatedness is symmetric: `Unrelated X Y ↔ Unrelated Y X`. -/
theorem unrelated_symm (X : Ω → α) (Y : Ω → β) : Unrelated X Y ↔ Unrelated Y X := by
  rw [unrelated_iff_jointRange_eq_prod, unrelated_iff_jointRange_eq_prod]
  constructor <;> intro h <;> ext ⟨a, b⟩
  · have hmem : (b, a) ∈ jointRange X Y ↔ (b, a) ∈ marginalRange X ×ˢ marginalRange Y := by
      rw [h]
    simpa [mem_jointRange, Prod.ext_iff, and_comm] using hmem
  · have hmem : (b, a) ∈ jointRange Y X ↔ (b, a) ∈ marginalRange Y ×ˢ marginalRange X := by
      rw [h]
    simpa [mem_jointRange, Prod.ext_iff, and_comm] using hmem

/-- Uncertain variables $X_1$ and $X_2$ are conditionally unrelated given $Y$ if
$\llbracket X_1 \mid X_2(\omega) = x_2, Y(\omega) = y \rrbracket =
\llbracket X_1 \mid Y(\omega) = y \rrbracket$ for all $(x_2, y) \in \llbracket X_2, Y \rrbracket$.
-/
def CondUnrelated (X₁ : Ω → α) (X₂ : Ω → β) (Y : Ω → γ) : Prop :=
  ∀ x₂ y, (x₂, y) ∈ jointRange X₂ Y → condRange₂ X₁ X₂ Y x₂ y = condRange X₁ Y y

/-- Definitional unfolding of `CondUnrelated`. -/
lemma condUnrelated_def (X₁ : Ω → α) (X₂ : Ω → β) (Y : Ω → γ) :
    CondUnrelated X₁ X₂ Y ↔
      ∀ x₂ y, (x₂, y) ∈ jointRange X₂ Y → condRange₂ X₁ X₂ Y x₂ y = condRange X₁ Y y :=
  Iff.rfl

private lemma condUnrelated_imp {Ω A B γ : Type*} {U : Ω → A} {V : Ω → B} {Y : Ω → γ}
    (hUVY : CondUnrelated U V Y) : CondUnrelated V U Y := by
  intro u y ⟨ω₀, hω₀⟩
  obtain ⟨hu₀, hy₀⟩ := Prod.ext_iff.mp hω₀
  ext v
  simp only [mem_condRange₂, mem_condRange]
  constructor
  · rintro ⟨ω, hv, _, hy⟩
    exact ⟨ω, hv, hy⟩
  · rintro ⟨ω, hv, hy⟩
    have hmem : u ∈ condRange U Y y := ⟨ω₀, hu₀, hy₀⟩
    have hvy : (v, y) ∈ jointRange V Y := ⟨ω, Prod.ext hv hy⟩
    rw [← hUVY v y hvy] at hmem
    rcases (mem_condRange₂ U V Y v y u).mp hmem with ⟨ω', hu', hv', hy'⟩
    exact ⟨ω', hv', hu', hy'⟩

/-- Conditional unrelatedness is symmetric in its first two arguments. -/
theorem condUnrelated_symm (X₁ : Ω → α) (X₂ : Ω → β) (Y : Ω → γ) :
    CondUnrelated X₁ X₂ Y ↔ CondUnrelated X₂ X₁ Y :=
  ⟨condUnrelated_imp, condUnrelated_imp⟩

/-- A family of uncertain variables $(X_i)_{i \in \iota}$ is unrelated if its joint range equals
the Cartesian product of the marginal ranges $\prod_{i \in \iota} \llbracket X_i \rrbracket$. -/
def FamilyUnrelated {ι : Type*} {α : ι → Type*} (X : ∀ i : ι, Ω → α i) : Prop :=
  familyJointRange X = Set.pi Set.univ fun i ↦ marginalRange (X i)

/-- Definitional unfolding of `FamilyUnrelated`. -/
lemma familyUnrelated_def {ι : Type*} {α : ι → Type*} (X : ∀ i : ι, Ω → α i) :
    FamilyUnrelated X ↔ familyJointRange X = Set.pi Set.univ fun i ↦ marginalRange (X i) :=
  Iff.rfl

/-- Pointwise characterization of `FamilyUnrelated`. -/
theorem familyUnrelated_iff {ι : Type*} {α : ι → Type*} (X : ∀ i : ι, Ω → α i) :
    FamilyUnrelated X ↔
      ∀ f : ∀ i : ι, α i, (∀ i, f i ∈ marginalRange (X i)) → ∃ ω, (fun i ↦ X i ω) = f := by
  rw [familyUnrelated_def]
  constructor
  · intro h f hf
    have hmem : f ∈ familyJointRange X := by rw [h]; exact fun i _ ↦ hf i
    exact (mem_familyJointRange X f).mp hmem
  · intro h
    ext f
    simp only [mem_familyJointRange, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨ω, rfl⟩ i
      exact ⟨ω, rfl⟩
    · exact h f

/-- A family of uncertain variables $(X_i)_{i \in \iota}$ is conditionally unrelated given $Y$ if
for every $y \in \llbracket Y \rrbracket$, the conditional joint range equals
$\prod_{i \in \iota} \llbracket X_i \mid Y = y \rrbracket$. -/
def FamilyCondUnrelated {ι : Type*} {α : ι → Type*} (X : ∀ i : ι, Ω → α i) (Y : Ω → γ) :
    Prop :=
  ∀ y ∈ marginalRange Y,
    {f : ∀ i : ι, α i | ∃ ω, (fun i ↦ X i ω) = f ∧ Y ω = y} =
      Set.pi Set.univ fun i ↦ condRange (X i) Y y

/-- Definitional unfolding of `FamilyCondUnrelated`. -/
lemma familyCondUnrelated_def {ι : Type*} {α : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : Ω → γ) :
    FamilyCondUnrelated X Y ↔
      ∀ y ∈ marginalRange Y,
        {f : ∀ i : ι, α i | ∃ ω, (fun i ↦ X i ω) = f ∧ Y ω = y} =
          Set.pi Set.univ fun i ↦ condRange (X i) Y y :=
  Iff.rfl

/-- Uncertain variables $X, Y, Z$ form an uncertain Markov chain $X - Y - Z$ if $X$ and $Z$
are conditionally unrelated given $Y$. -/
def UncertainMarkov (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  CondUnrelated X Z Y

/-- Definitional unfolding of `UncertainMarkov`. -/
lemma uncertainMarkov_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    UncertainMarkov X Y Z ↔ CondUnrelated X Z Y :=
  Iff.rfl

/-- Symmetry of the uncertain Markov chain property: $X - Y - Z \iff Z - Y - X$. -/
theorem uncertainMarkov_symm (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    UncertainMarkov X Y Z ↔ UncertainMarkov Z Y X :=
  condUnrelated_symm X Z Y

/-- Any deterministic function $g \circ X$ forms an uncertain Markov chain $(g \circ X) - X - Y$.
-/
theorem uncertainMarkov_of_comp_left (g : α → δ) (X : Ω → α) (Y : Ω → β) :
    UncertainMarkov (g ∘ X) X Y := by
  rw [uncertainMarkov_def, condUnrelated_def]
  intro y x ⟨ω₀, hω₀⟩
  obtain ⟨hy₀, hx₀⟩ := Prod.ext_iff.mp hω₀
  ext d
  simp only [mem_condRange₂, mem_condRange, Function.comp_apply]
  constructor
  · rintro ⟨ω, rfl, _, rfl⟩
    exact ⟨ω, rfl, rfl⟩
  · rintro ⟨ω, hd, hx⟩
    exact ⟨ω₀, (congrArg g (hx₀.trans hx.symm)).trans hd, hy₀, hx₀⟩

/-- Post-composing the left endpoint preserves uncertain Markov chains:
if $X - Y - Z$, then $(g \circ X) - Y - Z$. -/
theorem uncertainMarkov_comp_left (g : α → δ) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h : UncertainMarkov X Y Z) :
    UncertainMarkov (g ∘ X) Y Z := by
  rw [uncertainMarkov_def, condUnrelated_def] at h ⊢
  intro z y hzy
  ext d
  simp only [mem_condRange₂, mem_condRange, Function.comp_apply]
  constructor
  · rintro ⟨ω, rfl, _, rfl⟩
    exact ⟨ω, rfl, rfl⟩
  · rintro ⟨ω, rfl, rfl⟩
    have hx : X ω ∈ condRange X Y (Y ω) := ⟨ω, rfl, rfl⟩
    rw [← h z (Y ω) hzy] at hx
    rcases (mem_condRange₂ X Z Y z (Y ω) (X ω)).mp hx with ⟨ω', hx', hz', hy'⟩
    exact ⟨ω', congrArg g hx', hz', hy'⟩

/-- Post-composing the right endpoint preserves uncertain Markov chains:
if $X - Y - Z$, then $X - Y - (h \circ Z)$. -/
theorem uncertainMarkov_comp_right (h : γ → δ) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hXYZ : UncertainMarkov X Y Z) :
    UncertainMarkov X Y (h ∘ Z) :=
  (uncertainMarkov_symm (h ∘ Z) Y X).mp
    (uncertainMarkov_comp_left h ((uncertainMarkov_symm X Y Z).mp hXYZ))

/-- If $U - X - Y$ and $X$ is unrelated to $Y$, then $U$ is unrelated to $Y$. -/
theorem unrelated_of_uncertainMarkov_of_unrelated {U : Ω → δ} {X : Ω → α} {Y : Ω → β}
    (hUXY : UncertainMarkov U X Y) (hXY : Unrelated X Y) :
    Unrelated U Y := by
  rw [unrelated_def]
  intro y hy
  refine Set.Subset.antisymm (condRange_subset_marginalRange U Y y) ?_
  rintro u ⟨ω₁, rfl⟩
  have hx : X ω₁ ∈ marginalRange X := ⟨ω₁, rfl⟩
  rw [← hXY y hy] at hx
  rcases (mem_condRange X Y y (X ω₁)).mp hx with ⟨ω₂, hx₂, hy₂⟩
  have hyx : (y, X ω₁) ∈ jointRange Y X := ⟨ω₂, Prod.ext hy₂ hx₂⟩
  have hu : U ω₁ ∈ condRange U X (X ω₁) := ⟨ω₁, rfl, rfl⟩
  rw [uncertainMarkov_def, condUnrelated_def] at hUXY
  rw [← hUXY y (X ω₁) hyx] at hu
  rcases (mem_condRange₂ U Y X y (X ω₁) (U ω₁)).mp hu with ⟨ω₃, hu₃, hy₃, _⟩
  exact ⟨ω₃, hu₃, hy₃⟩

/-- Four-variable uncertain Markov chain $U - X - Y - Z$, requiring every ordered triple
to form an uncertain Markov chain. -/
def UncertainMarkov4 (U : Ω → δ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  UncertainMarkov U X Y ∧ UncertainMarkov U X Z ∧ UncertainMarkov U Y Z ∧ UncertainMarkov X Y Z

/-- Definitional unfolding of `UncertainMarkov4`. -/
lemma uncertainMarkov4_def (U : Ω → δ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    UncertainMarkov4 U X Y Z ↔
      UncertainMarkov U X Y ∧ UncertainMarkov U X Z ∧
        UncertainMarkov U Y Z ∧ UncertainMarkov X Y Z :=
  Iff.rfl

/-- If $X - Y - Z$ forms an uncertain Markov chain and $g : \alpha \to \delta$, then
$(g \circ X) - X - Y - Z$ forms a four-variable uncertain Markov chain. -/
theorem uncertainMarkov4_of_comp_left (g : α → δ) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hXYZ : UncertainMarkov X Y Z) :
    UncertainMarkov4 (g ∘ X) X Y Z := by
  refine ⟨uncertainMarkov_of_comp_left g X Y, uncertainMarkov_of_comp_left g X Z,
    uncertainMarkov_comp_left g hXYZ, hXYZ⟩

end UnrelatedAndMarkov

section GuessingLeakage

variable {Ω α β γ δ : Type*}

/-- Base-$b$ non-stochastic brute-force guessing leakage
$\mathcal{L}_b(U \to Y) = \log_b\bigl(|\llbracket U \rrbracket| /
\min_{y \in \llbracket Y \rrbracket} |\llbracket U \mid Y(\omega) = y \rrbracket|\bigr)$. -/
def guessingLeakageBase (b : ℝ) (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) : ℝ :=
  Real.logb b ((marginalFinset U hU).card / minCondCard U Y hU hY)

/-- Definitional unfolding of `guessingLeakageBase`. -/
lemma guessingLeakageBase_def (b : ℝ) (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    guessingLeakageBase b U Y hU hY =
      Real.logb b ((marginalFinset U hU).card / minCondCard U Y hU hY) :=
  (rfl)

/-- Natural-logarithm non-stochastic brute-force guessing leakage
$\mathcal{L}(U \to Y) = \log\bigl(|\llbracket U \rrbracket| /
\min_{y \in \llbracket Y \rrbracket} |\llbracket U \mid Y(\omega) = y \rrbracket|\bigr)$. -/
def guessingLeakage (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) : ℝ :=
  Real.log ((marginalFinset U hU).card / minCondCard U Y hU hY)

/-- Definitional unfolding of `guessingLeakage`. -/
lemma guessingLeakage_def (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    guessingLeakage U Y hU hY =
      Real.log ((marginalFinset U hU).card / minCondCard U Y hU hY) :=
  (rfl)

/-- Base-$b$ guessing leakage equals natural guessing leakage divided by $\log b$. -/
lemma guessingLeakageBase_eq_div_log (b : ℝ) (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    guessingLeakageBase b U Y hU hY = guessingLeakage U Y hU hY / Real.log b :=
  (rfl)

/-- Base-$e$ guessing leakage coincides with natural guessing leakage. -/
@[simp]
lemma guessingLeakageBase_exp_one (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    guessingLeakageBase (Real.exp 1) U Y hU hY = guessingLeakage U Y hU hY := by
  rw [guessingLeakageBase_eq_div_log, Real.log_exp, div_one]

/-- Equivalence between the minimum-denominator and maximum-logarithm formulations of
base-$b$ non-stochastic guessing leakage for $b > 1$. -/
theorem guessingLeakageBase_eq_sup {b : ℝ} (hb : 1 < b) (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    guessingLeakageBase b U Y hU hY =
      (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
        fun y ↦ Real.logb b ((marginalFinset U hU).card / (condFinset U Y hU y).card) := by
  rw [guessingLeakageBase_def]
  have hM_pos : (0 : ℝ) < (marginalFinset U hU).card := by
    exact_mod_cast card_marginalFinset_pos U hU
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := exists_mem_marginalRange_card_condFinset_eq_minCondCard U Y hU hY
  have hy₀_fin : y₀ ∈ marginalFinset Y hY := (mem_marginalFinset Y hY y₀).mpr hy₀
  refine le_antisymm ?_ ?_
  · rw [← hy₀_eq]
    exact Finset.le_sup'
      (fun y ↦ Real.logb b ((marginalFinset U hU).card / (condFinset U Y hU y).card)) hy₀_fin
  · refine Finset.sup'_le (marginalFinset_nonempty Y hY) _ fun y hy ↦ ?_
    have hy' : y ∈ marginalRange Y := (mem_marginalFinset Y hY y).mp hy
    have hcy_pos : (0 : ℝ) < (condFinset U Y hU y).card := by
      exact_mod_cast card_condFinset_pos U Y hU hy'
    have hm_pos : (0 : ℝ) < minCondCard U Y hU hY := by
      exact_mod_cast minCondCard_pos U Y hU hY
    have hm_le : (minCondCard U Y hU hY : ℝ) ≤ (condFinset U Y hU y).card := by
      exact_mod_cast minCondCard_le U Y hU hY hy'
    exact (Real.logb_le_logb hb (div_pos hM_pos hcy_pos) (div_pos hM_pos hm_pos)).mpr
      (div_le_div_of_nonneg_left hM_pos.le hm_pos hm_le)

/-- Equivalence between the minimum-denominator and maximum-logarithm formulations of
natural-logarithm non-stochastic guessing leakage. -/
theorem guessingLeakage_eq_sup (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    guessingLeakage U Y hU hY =
      (marginalFinset Y hY).sup' (marginalFinset_nonempty Y hY)
        fun y ↦ Real.log ((marginalFinset U hU).card / (condFinset U Y hU y).card) := by
  have h := guessingLeakageBase_eq_sup (Real.one_lt_exp_iff.mpr zero_lt_one) U Y hU hY
  rw [guessingLeakageBase_exp_one] at h
  simpa [Real.logb, Real.log_exp] using h

/-- Non-stochastic guessing leakage is nonnegative for every base $b > 1$. -/
theorem guessingLeakageBase_nonneg {b : ℝ} (hb : 1 < b) (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    0 ≤ guessingLeakageBase b U Y hU hY := by
  rw [guessingLeakageBase_def]
  have hm_pos : (0 : ℝ) < minCondCard U Y hU hY := by
    exact_mod_cast minCondCard_pos U Y hU hY
  have hm_le : (minCondCard U Y hU hY : ℝ) ≤ (marginalFinset U hU).card := by
    exact_mod_cast minCondCard_le_card_marginalFinset U Y hU hY
  exact Real.logb_nonneg hb ((one_le_div hm_pos).mpr hm_le)

/-- Non-stochastic guessing leakage is nonnegative: $0 \le \mathcal{L}(U \to Y)$. -/
theorem guessingLeakage_nonneg (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    0 ≤ guessingLeakage U Y hU hY := by
  rw [← guessingLeakageBase_exp_one]
  exact guessingLeakageBase_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) U Y hU hY

/-- If $U - X - Y$ forms an uncertain Markov chain and $X$ is unrelated to $Y$, then
$\mathcal{L}_b(U \to Y) = 0$. -/
theorem guessingLeakageBase_eq_zero_of_unrelated (b : ℝ) {U : Ω → δ} {X : Ω → α} {Y : Ω → β}
    [Nonempty Ω] (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite)
    (hUXY : UncertainMarkov U X Y) (hXY : Unrelated X Y) :
    guessingLeakageBase b U Y hU hY = 0 := by
  have hUY : Unrelated U Y := unrelated_of_uncertainMarkov_of_unrelated hUXY hXY
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := exists_mem_marginalRange_card_condFinset_eq_minCondCard U Y hU hY
  have hcard : (condFinset U Y hU y₀).card = (marginalFinset U hU).card := by
    have hset : condFinset U Y hU y₀ = marginalFinset U hU := by
      rw [← Finset.coe_inj, coe_condFinset, coe_marginalFinset]
      exact hUY y₀ hy₀
    rw [hset]
  rw [guessingLeakageBase_def, ← hy₀_eq, hcard]
  have hpos : (marginalFinset U hU).card ≠ 0 := (card_marginalFinset_pos U hU).ne'
  rw [div_self (Nat.cast_ne_zero.mpr hpos), Real.logb_one]

/-- If $U - X - Y$ forms an uncertain Markov chain and $X$ is unrelated to $Y$, then
$\mathcal{L}(U \to Y) = 0$. -/
theorem guessingLeakage_eq_zero_of_unrelated {U : Ω → δ} {X : Ω → α} {Y : Ω → β}
    [Nonempty Ω] (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite)
    (hUXY : UncertainMarkov U X Y) (hXY : Unrelated X Y) :
    guessingLeakage U Y hU hY = 0 := by
  rw [← guessingLeakageBase_exp_one]
  exact guessingLeakageBase_eq_zero_of_unrelated (Real.exp 1) hU hY hUXY hXY

/-- Conditional range decomposition along an uncertain Markov chain $U - Y - Z$:
$\llbracket U \mid Z = z \rrbracket =
\bigcup_{y \in \llbracket Y \mid Z = z \rrbracket} \llbracket U \mid Y = y \rrbracket$. -/
lemma condRange_eq_biUnion_of_uncertainMarkov {U : Ω → δ} {Y : Ω → β} {Z : Ω → γ}
    (hUYZ : UncertainMarkov U Y Z) (z : γ) :
    condRange U Z z = ⋃ y ∈ condRange Y Z z, condRange U Y y := by
  ext u
  simp only [mem_condRange, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ω, rfl, rfl⟩
    exact ⟨Y ω, ⟨ω, rfl, rfl⟩, ω, rfl, rfl⟩
  · rintro ⟨y, ⟨ω₁, rfl, rfl⟩, ⟨ω₂, rfl, hy₂⟩⟩
    have hzy : (Z ω₁, Y ω₁) ∈ jointRange Z Y := ⟨ω₁, rfl⟩
    have hu : U ω₂ ∈ condRange U Y (Y ω₁) := ⟨ω₂, rfl, hy₂⟩
    rw [uncertainMarkov_def, condUnrelated_def] at hUYZ
    rw [← hUYZ (Z ω₁) (Y ω₁) hzy] at hu
    rcases (mem_condRange₂ U Z Y (Z ω₁) (Y ω₁) (U ω₂)).mp hu with ⟨ω₃, hu₃, hz₃, _⟩
    exact ⟨ω₃, hu₃, hz₃⟩

/-- Minimum conditional cardinality is nondecreasing along an uncertain Markov chain
$U - X - Y - Z$. -/
lemma minCondCard_le_of_uncertainMarkov4 {U : Ω → δ} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    [Nonempty Ω] (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite)
    (hZ : (marginalRange Z).Finite) (h : UncertainMarkov4 U X Y Z) :
    minCondCard U Y hU hY ≤ minCondCard U Z hU hZ := by
  obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_mem_marginalRange_card_condFinset_eq_minCondCard U Z hU hZ
  obtain ⟨y₀, hy₀⟩ := (condRange_nonempty_iff Y Z z₀).mpr hz₀
  have hy₀_marg : y₀ ∈ marginalRange Y := condRange_subset_marginalRange Y Z z₀ hy₀
  have hsub : condFinset U Y hU y₀ ⊆ condFinset U Z hU z₀ := by
    intro u hu
    rw [mem_condFinset] at hu ⊢
    rw [condRange_eq_biUnion_of_uncertainMarkov h.2.2.1 z₀]
    exact Set.mem_biUnion hy₀ hu
  calc
    minCondCard U Y hU hY ≤ (condFinset U Y hU y₀).card := minCondCard_le U Y hU hY hy₀_marg
    _ ≤ (condFinset U Z hU z₀).card := Finset.card_le_card hsub
    _ = minCondCard U Z hU hZ := hz₀_eq

/-- **Data processing inequality** for base-$b$ non-stochastic guessing leakage ($b > 1$):
if $U - X - Y - Z$ forms an uncertain Markov chain, then
$\mathcal{L}_b(U \to Z) \le \mathcal{L}_b(U \to Y)$. -/
theorem guessingLeakageBase_dpi {b : ℝ} (hb : 1 < b) {U : Ω → δ} {X : Ω → α}
    {Y : Ω → β} {Z : Ω → γ} [Nonempty Ω] (hU : (marginalRange U).Finite)
    (hY : (marginalRange Y).Finite) (hZ : (marginalRange Z).Finite)
    (h : UncertainMarkov4 U X Y Z) :
    guessingLeakageBase b U Z hU hZ ≤ guessingLeakageBase b U Y hU hY := by
  rw [guessingLeakageBase_def, guessingLeakageBase_def]
  have hM_pos : (0 : ℝ) < (marginalFinset U hU).card := by
    exact_mod_cast card_marginalFinset_pos U hU
  have hmy_pos : (0 : ℝ) < minCondCard U Y hU hY := by
    exact_mod_cast minCondCard_pos U Y hU hY
  have hmz_pos : (0 : ℝ) < minCondCard U Z hU hZ := by
    exact_mod_cast minCondCard_pos U Z hU hZ
  have hm_le : (minCondCard U Y hU hY : ℝ) ≤ minCondCard U Z hU hZ := by
    exact_mod_cast minCondCard_le_of_uncertainMarkov4 hU hY hZ h
  exact (Real.logb_le_logb hb (div_pos hM_pos hmz_pos) (div_pos hM_pos hmy_pos)).mpr
    (div_le_div_of_nonneg_left hM_pos.le hmy_pos hm_le)

/-- **Data processing inequality** for non-stochastic guessing leakage:
if $U - X - Y - Z$ forms an uncertain Markov chain, then
$\mathcal{L}(U \to Z) \le \mathcal{L}(U \to Y)$. -/
theorem guessingLeakage_dpi {U : Ω → δ} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    [Nonempty Ω] (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite)
    (hZ : (marginalRange Z).Finite) (h : UncertainMarkov4 U X Y Z) :
    guessingLeakage U Z hU hZ ≤ guessingLeakage U Y hU hY := by
  rw [← guessingLeakageBase_exp_one, ← guessingLeakageBase_exp_one]
  exact guessingLeakageBase_dpi (Real.one_lt_exp_iff.mpr zero_lt_one) hU hY hZ h

/-- An uncertain variable $Y$ (e.g., generated via $Y = \mathfrak{M} \circ X$) is
$\varepsilon$-non-stochastically identifiable on attribute $U$ in base $b$ if
$\mathcal{L}_b(U \to Y) \le \varepsilon$. -/
@[expose] def IsNonstochasticIdentifiableBase (b ε : ℝ) (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) : Prop :=
  guessingLeakageBase b U Y hU hY ≤ ε

/-- Definitional unfolding of `IsNonstochasticIdentifiableBase`. -/
lemma isNonstochasticIdentifiableBase_def (b ε : ℝ) (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    IsNonstochasticIdentifiableBase b ε U Y hU hY ↔ guessingLeakageBase b U Y hU hY ≤ ε :=
  Iff.rfl

/-- An uncertain variable $Y$ is $\varepsilon$-non-stochastically identifiable on attribute $U$
(in natural logarithms) if $\mathcal{L}(U \to Y) \le \varepsilon$. -/
@[expose] def IsNonstochasticIdentifiable (ε : ℝ) (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) : Prop :=
  guessingLeakage U Y hU hY ≤ ε

/-- Definitional unfolding of `IsNonstochasticIdentifiable`. -/
lemma isNonstochasticIdentifiable_def (ε : ℝ) (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    IsNonstochasticIdentifiable ε U Y hU hY ↔ guessingLeakage U Y hU hY ≤ ε :=
  Iff.rfl

/-- Pointwise characterization of base-$b$ $\varepsilon$-non-stochastic identifiability across
every $y \in \llbracket Y \rrbracket$. -/
theorem isNonstochasticIdentifiableBase_iff_forall {b ε : ℝ} (hb : 1 < b)
    (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    IsNonstochasticIdentifiableBase b ε U Y hU hY ↔
      ∀ y ∈ marginalRange Y,
        Real.logb b ((marginalFinset U hU).card / (condFinset U Y hU y).card) ≤ ε := by
  rw [isNonstochasticIdentifiableBase_def, guessingLeakageBase_eq_sup hb U Y hU hY]
  constructor
  · intro h y hy
    exact (Finset.le_sup' (fun z ↦ Real.logb b ((marginalFinset U hU).card /
      (condFinset U Y hU z).card)) ((mem_marginalFinset Y hY y).mpr hy)).trans h
  · intro h
    refine Finset.sup'_le (marginalFinset_nonempty Y hY) _ fun y hy ↦ ?_
    exact h y ((mem_marginalFinset Y hY y).mp hy)

/-- Pointwise characterization of $\varepsilon$-non-stochastic identifiability across every
$y \in \llbracket Y \rrbracket$. -/
theorem isNonstochasticIdentifiable_iff_forall (ε : ℝ) (U : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hY : (marginalRange Y).Finite) :
    IsNonstochasticIdentifiable ε U Y hU hY ↔
      ∀ y ∈ marginalRange Y,
        Real.log ((marginalFinset U hU).card / (condFinset U Y hU y).card) ≤ ε := by
  have h := isNonstochasticIdentifiableBase_iff_forall
    (Real.one_lt_exp_iff.mpr zero_lt_one) (ε := ε) U Y hU hY
  rw [isNonstochasticIdentifiableBase_def, guessingLeakageBase_exp_one] at h
  simpa [isNonstochasticIdentifiable_def, Real.logb, Real.log_exp] using h

end GuessingLeakage

end PaperLib.InformationTheory
