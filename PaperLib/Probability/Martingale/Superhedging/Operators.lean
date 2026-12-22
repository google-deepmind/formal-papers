module

public import PaperLib.Probability.Martingale.Superhedging.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Conditional Superhedging Outer Integrals and Nullity Calculus

This module defines the conditional superhedging operators `overlineI` (`Ī_j`), `overlineSigma`
(`σ̄_j`), and `underlineSigma` (`σ̲_j`), conditional and global null functions/sets and
almost-everywhere relations, continuity from below (`PropertyL` / `AssumptionLAE`), and conditional
and global integrability. It proves constancy on conditional node spaces, countable subadditivity of
`overlineI`, Leinert's nullity characterizations, nullity of arbitrage trajectory sets, and the
fundamental sublinearity, conditional a.e. monotonicity, positive homogeneity, and iterated `Ī`
inequalities.

## Main declarations

* `PaperLib.ProbabilityTheory.Superhedging.indicatorEReal`,
  `PaperLib.ProbabilityTheory.Superhedging.overlineI`,
  `PaperLib.ProbabilityTheory.Superhedging.overlineI0`,
  `PaperLib.ProbabilityTheory.Superhedging.condNorm`,
  `PaperLib.ProbabilityTheory.Superhedging.norm0`: extended-real indicator, conditional nonnegative
  outer
  operator `Ī_j`, and conditional norm `‖·‖_j`.
* `PaperLib.ProbabilityTheory.Superhedging.IsCondNullFn`,
  `PaperLib.ProbabilityTheory.Superhedging.IsCondNullSet`,
  `PaperLib.ProbabilityTheory.Superhedging.IsNullFn`,
  `PaperLib.ProbabilityTheory.Superhedging.IsNullSet`,
  `PaperLib.ProbabilityTheory.Superhedging.HoldsCondAE`,
  `PaperLib.ProbabilityTheory.Superhedging.HoldsAE`:
  conditional and global nullity and almost-everywhere predicates.
* `PaperLib.ProbabilityTheory.Superhedging.overlineSigma`,
  `PaperLib.ProbabilityTheory.Superhedging.overlineSigma0`,
  `PaperLib.ProbabilityTheory.Superhedging.underlineSigma`,
  `PaperLib.ProbabilityTheory.Superhedging.underlineSigma0`: conditional superhedging outer and
  inner
  integrals `σ̄_j` and `σ̲_j`.
* `PaperLib.ProbabilityTheory.Superhedging.PropertyL`,
  `PaperLib.ProbabilityTheory.Superhedging.PropertyL0`,
  `PaperLib.ProbabilityTheory.Superhedging.badLSet`,
  `PaperLib.ProbabilityTheory.Superhedging.AssumptionLAE`,
  `PaperLib.ProbabilityTheory.Superhedging.IsCondIntegrable`,
  `PaperLib.ProbabilityTheory.Superhedging.IsIntegrable`:
  conditional continuity from below `(L_{(S, j)})`, `Assumption (L)-a.e.`, and integrability.
* `PaperLib.ProbabilityTheory.Superhedging.overlineI_nonnegSeries_le`,
  `PaperLib.ProbabilityTheory.Superhedging.isCondNullFn_iff_condAE_eq_zero`,
  `PaperLib.ProbabilityTheory.Superhedging.isCondNullSet_arbTailSet`,
  `PaperLib.ProbabilityTheory.Superhedging.overlineSigma_upperAdd_le`,
  `PaperLib.ProbabilityTheory.Superhedging.overlineI_overlineI_le`,
  `PaperLib.ProbabilityTheory.Superhedging.overlineSigma_mono_of_ae_le`: countable subadditivity,
  Leinert's
  nullity characterizations, nullity of arbitrage trajectory sets, subadditivity, iterated `Ī`
  bound, and global a.e. monotonicity.

## References

* C. Bender, S. E. Ferrando, K. Gajewski, A. L. Gonzalez, *Superhedging Supermartingales*,
  arXiv:2312.14445 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal ENNReal BigOperators Topology
open Filter Set

namespace PaperLib.ProbabilityTheory.Superhedging

/-! ### Extended-real indicator and fundamental operators -/

/-- Extended-real `{0, 1}`-valued indicator function of a set `E` of trajectories. -/
noncomputable def indicatorEReal (E : Set (ℕ → ℝ)) (S : ℕ → ℝ) : EReal :=
  by classical exact if S ∈ E then 1 else 0

lemma indicatorEReal_def (E : Set (ℕ → ℝ)) (S : ℕ → ℝ) :
    indicatorEReal E S = by classical exact if S ∈ E then 1 else 0 := by rfl

@[simp]
lemma indicatorEReal_of_mem {E : Set (ℕ → ℝ)} {S : ℕ → ℝ} (hS : S ∈ E) :
    indicatorEReal E S = 1 := by rw [indicatorEReal_def]; exact ite_eq_left hS

@[simp]
lemma indicatorEReal_of_notMem {E : Set (ℕ → ℝ)} {S : ℕ → ℝ} (hS : S ∉ E) :
    indicatorEReal E S = 0 := by rw [indicatorEReal_def]; exact ite_eq_right hS

lemma indicatorEReal_empty (S : ℕ → ℝ) : indicatorEReal ∅ S = 0 :=
  indicatorEReal_of_notMem (notMem_empty S)

@[simp]
lemma indicatorEReal_nonneg (E : Set (ℕ → ℝ)) (S : ℕ → ℝ) : 0 ≤ indicatorEReal E S := by
  by_cases h : S ∈ E <;> simp [h]

@[simp]
lemma erealAbs_indicatorEReal (E : Set (ℕ → ℝ)) (S : ℕ → ℝ) :
    erealAbs (indicatorEReal E S) = indicatorEReal E S :=
  erealAbs_of_nonneg (indicatorEReal_nonneg E S)

lemma indicatorEReal_mono {E₁ E₂ : Set (ℕ → ℝ)} (h : E₁ ⊆ E₂) (S : ℕ → ℝ) :
    indicatorEReal E₁ S ≤ indicatorEReal E₂ S := by
  by_cases h1 : S ∈ E₁
  · simp [h1, h h1]
  · simp [h1]

lemma indicatorEReal_iUnion_le (E : ℕ → Set (ℕ → ℝ)) (S : ℕ → ℝ) :
    indicatorEReal (⋃ k, E k) S ≤ nonnegSeries (fun k ↦ indicatorEReal (E k) S) := by
  by_cases h : S ∈ ⋃ k, E k
  · rcases mem_iUnion.mp h with ⟨k, hk⟩
    rw [indicatorEReal_of_mem h]
    exact (indicatorEReal_of_mem hk).symm.trans_le
      (le_nonnegSeries (fun m ↦ indicatorEReal (E m) S) k)
  · rw [indicatorEReal_of_notMem h]; exact nonnegSeries_nonneg _

/-- Conditional auxiliary outer operator `Ī_j f(S)` at node `(S, j)`. -/
noncomputable def overlineI (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal)
    (S : ℕ → ℝ) : EReal :=
  sInf {c : EReal | ∃ (V : ℕ → ℝ) (H : ℕ → ℕ → (ℕ → ℝ) → ℝ),
    (∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) ∧
    (∀ T ∈ condSpace 𝒮 S j, f T ≤ nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T)) ∧
    c = nonnegSeries (fun m ↦ (V m : EReal))}

lemma overlineI_def (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    overlineI 𝒮 j f S =
      sInf {c : EReal | ∃ (V : ℕ → ℝ) (H : ℕ → ℕ → (ℕ → ℝ) → ℝ),
        (∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) ∧
        (∀ T ∈ condSpace 𝒮 S j, f T ≤ nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T)) ∧
        c = nonnegSeries (fun m ↦ (V m : EReal))} := by rfl

/-- Global auxiliary outer operator `Ī f = Ī_0 f(s_0)`. -/
@[expose] noncomputable def overlineI0 (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) : EReal :=
  overlineI 𝒮 0 f (fun _ ↦ 𝒮.s0)

lemma overlineI0_def (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) :
    overlineI0 𝒮 f = overlineI 𝒮 0 f (fun _ ↦ 𝒮.s0) := by rfl

/-- Conditional outer norm `‖f‖_j(S) = Ī_j |f|(S)` at node `(S, j)`. -/
@[expose] noncomputable def condNorm (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal)
    (S : ℕ → ℝ) : EReal :=
  overlineI 𝒮 j (fun T ↦ erealAbs (f T)) S

lemma condNorm_def (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    condNorm 𝒮 j f S = overlineI 𝒮 j (fun T ↦ erealAbs (f T)) S := by rfl

/-- Global outer norm `‖f‖ = ‖f‖_0(s_0)`. -/
@[expose] noncomputable def norm0 (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) : EReal :=
  condNorm 𝒮 0 f (fun _ ↦ 𝒮.s0)

lemma norm0_def (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) :
    norm0 𝒮 f = condNorm 𝒮 0 f (fun _ ↦ 𝒮.s0) := by rfl

/-- A function `g` is conditionally null at `(S, j)` if `‖g‖_j(S) = 0`. -/
@[expose] def IsCondNullFn (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (g : (ℕ → ℝ) → EReal) : Prop :=
  condNorm 𝒮 j g S = 0

lemma isCondNullFn_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (g : (ℕ → ℝ) → EReal) :
    IsCondNullFn 𝒮 S j g ↔ condNorm 𝒮 j g S = 0 := Iff.rfl

/-- A set `E` of trajectories is conditionally null at `(S, j)` if `‖1_E‖_j(S) = 0`. -/
@[expose] def IsCondNullSet (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (E : Set (ℕ → ℝ)) : Prop :=
  condNorm 𝒮 j (indicatorEReal E) S = 0

lemma isCondNullSet_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (E : Set (ℕ → ℝ)) :
    IsCondNullSet 𝒮 S j E ↔ condNorm 𝒮 j (indicatorEReal E) S = 0 := Iff.rfl

/-- A function `g` is globally null on `𝒮` if `‖g‖ = 0`. -/
@[expose] def IsNullFn (𝒮 : TrajectorySpace) (g : (ℕ → ℝ) → EReal) : Prop := norm0 𝒮 g = 0

lemma isNullFn_def (𝒮 : TrajectorySpace) (g : (ℕ → ℝ) → EReal) :
    IsNullFn 𝒮 g ↔ norm0 𝒮 g = 0 := Iff.rfl

/-- A set `E` of trajectories is globally null on `𝒮` if `‖1_E‖ = 0`. -/
@[expose] def IsNullSet (𝒮 : TrajectorySpace) (E : Set (ℕ → ℝ)) : Prop :=
  norm0 𝒮 (indicatorEReal E) = 0

lemma isNullSet_def (𝒮 : TrajectorySpace) (E : Set (ℕ → ℝ)) :
    IsNullSet 𝒮 E ↔ norm0 𝒮 (indicatorEReal E) = 0 := Iff.rfl

/-- A property `P` holds conditionally a.e. at `(S, j)` if `{T ∈ condSpace 𝒮 S j | ¬ P T}` is
conditionally null at `(S, j)`. -/
@[expose] def HoldsCondAE (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (P : (ℕ → ℝ) → Prop) : Prop :=
  IsCondNullSet 𝒮 S j {T ∈ condSpace 𝒮 S j | ¬ P T}

lemma holdsCondAE_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (P : (ℕ → ℝ) → Prop) :
    HoldsCondAE 𝒮 S j P ↔ IsCondNullSet 𝒮 S j {T ∈ condSpace 𝒮 S j | ¬ P T} := Iff.rfl

/-- A property `P` holds globally a.e. on `𝒮` if `{T ∈ 𝒮 | ¬ P T}` is a null set. -/
@[expose] def HoldsAE (𝒮 : TrajectorySpace) (P : (ℕ → ℝ) → Prop) : Prop :=
  IsNullSet 𝒮 {T ∈ 𝒮 | ¬ P T}

lemma holdsAE_def (𝒮 : TrajectorySpace) (P : (ℕ → ℝ) → Prop) :
    HoldsAE 𝒮 P ↔ IsNullSet 𝒮 {T ∈ 𝒮 | ¬ P T} := Iff.rfl

/-- Conditional superhedging outer integral `σ̄_j f(S)` at node `(S, j)`. -/
noncomputable def overlineSigma (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal)
    (S : ℕ → ℝ) : EReal :=
  sInf {c : EReal | ∃ (V0 : ℝ) (H0 : ℕ → (ℕ → ℝ) → ℝ) (n0 : ℕ)
      (V : ℕ → ℝ) (H : ℕ → ℕ → (ℕ → ℝ) → ℝ),
    IsCondPortfolio 𝒮 S j H0 ∧
    (∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) ∧
    (∀ T ∈ condSpace 𝒮 S j,
      f T ≤ upperAdd (portfolioVal V0 H0 j n0 T : EReal)
        (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T))) ∧
    c = upperAdd (V0 : EReal) (nonnegSeries (fun m ↦ (V m : EReal)))}

lemma overlineSigma_def (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    overlineSigma 𝒮 j f S =
      sInf {c : EReal | ∃ (V0 : ℝ) (H0 : ℕ → (ℕ → ℝ) → ℝ) (n0 : ℕ)
          (V : ℕ → ℝ) (H : ℕ → ℕ → (ℕ → ℝ) → ℝ),
        IsCondPortfolio 𝒮 S j H0 ∧
        (∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) ∧
        (∀ T ∈ condSpace 𝒮 S j,
          f T ≤ upperAdd (portfolioVal V0 H0 j n0 T : EReal)
            (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T))) ∧
        c = upperAdd (V0 : EReal) (nonnegSeries (fun m ↦ (V m : EReal)))} := by rfl

/-- Global superhedging outer integral `σ̄ f = σ̄_0 f(s_0)`. -/
@[expose] noncomputable def overlineSigma0 (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) : EReal :=
  overlineSigma 𝒮 0 f (fun _ ↦ 𝒮.s0)

lemma overlineSigma0_def (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) :
    overlineSigma0 𝒮 f = overlineSigma 𝒮 0 f (fun _ ↦ 𝒮.s0) := by rfl

/-- Conditional inner integral `σ̲_j f(S) = -σ̄_j(-f)(S)`. -/
@[expose] noncomputable def underlineSigma (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal)
    (S : ℕ → ℝ) : EReal :=
  -overlineSigma 𝒮 j (fun T ↦ -f T) S

lemma underlineSigma_def (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    underlineSigma 𝒮 j f S = -overlineSigma 𝒮 j (fun T ↦ -f T) S := by rfl

/-- Global inner integral `σ̲ f = σ̲_0 f(s_0)`. -/
@[expose] noncomputable def underlineSigma0 (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) : EReal :=
  underlineSigma 𝒮 0 f (fun _ ↦ 𝒮.s0)

lemma underlineSigma0_def (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) :
    underlineSigma0 𝒮 f = underlineSigma 𝒮 0 f (fun _ ↦ 𝒮.s0) := by rfl

/-- Conditional continuity from below `(L_{(S, j)})` at node `(S, j)`. -/
@[expose] def PropertyL (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) : Prop :=
  ∀ (V0 : ℝ) (H0 : ℕ → (ℕ → ℝ) → ℝ) (nf : ℕ) (V : ℕ → ℝ) (H : ℕ → ℕ → (ℕ → ℝ) → ℝ),
    IsCondPortfolio 𝒮 S j H0 →
    (∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) →
    (∀ T ∈ condSpace 𝒮 S j,
      (portfolioVal V0 H0 j nf T : EReal) ≤
        nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T)) →
    (V0 : EReal) ≤ nonnegSeries (fun m ↦ (V m : EReal))

lemma propertyL_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    PropertyL 𝒮 S j ↔
      ∀ (V0 : ℝ) (H0 : ℕ → (ℕ → ℝ) → ℝ) (nf : ℕ) (V : ℕ → ℝ) (H : ℕ → ℕ → (ℕ → ℝ) → ℝ),
        IsCondPortfolio 𝒮 S j H0 →
        (∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) →
        (∀ T ∈ condSpace 𝒮 S j,
          (portfolioVal V0 H0 j nf T : EReal) ≤
            nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T)) →
        (V0 : EReal) ≤ nonnegSeries (fun m ↦ (V m : EReal)) := Iff.rfl

/-- Global continuity from below `(L) = (L_{(s_0, 0)})`. -/
@[expose] def PropertyL0 (𝒮 : TrajectorySpace) : Prop := PropertyL 𝒮 (fun _ ↦ 𝒮.s0) 0

lemma propertyL0_def (𝒮 : TrajectorySpace) :
    PropertyL0 𝒮 ↔ PropertyL 𝒮 (fun _ ↦ 𝒮.s0) 0 := Iff.rfl

/-- Exceptional trajectory set `𝒩^{(L)} = {S ∈ 𝒮 | ∃ j, ¬ PropertyL 𝒮 S j}` where conditional
continuity from below fails at some time `j`. -/
@[expose] def badLSet (𝒮 : TrajectorySpace) : Set (ℕ → ℝ) := {S ∈ 𝒮 | ∃ j, ¬ PropertyL 𝒮 S j}

lemma badLSet_def (𝒮 : TrajectorySpace) :
    badLSet 𝒮 = {S ∈ 𝒮 | ∃ j, ¬ PropertyL 𝒮 S j} := by rfl

/-- Assumption `(L)-a.e.`: global `(L)` holds at time `0` and `badLSet 𝒮` is an `Ī`-null set. -/
@[expose] def AssumptionLAE (𝒮 : TrajectorySpace) : Prop :=
  PropertyL0 𝒮 ∧ IsNullSet 𝒮 (badLSet 𝒮)

lemma assumptionLAE_def (𝒮 : TrajectorySpace) :
    AssumptionLAE 𝒮 ↔ PropertyL0 𝒮 ∧ IsNullSet 𝒮 (badLSet 𝒮) := Iff.rfl

/-- A function `f` is conditionally integrable at time `j` if `σ̲_j f = σ̄_j f` a.e. on `𝒮`. -/
@[expose] def IsCondIntegrable (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) : Prop :=
  HoldsAE 𝒮 (fun S ↦ underlineSigma 𝒮 j f S = overlineSigma 𝒮 j f S)

lemma isCondIntegrable_def (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) :
    IsCondIntegrable 𝒮 j f ↔
      HoldsAE 𝒮 (fun S ↦ underlineSigma 𝒮 j f S = overlineSigma 𝒮 j f S) := Iff.rfl

/-- A function `f` is globally integrable on `𝒮` if `σ̲_0 f = σ̄_0 f`. -/
@[expose] def IsIntegrable (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) : Prop :=
  underlineSigma0 𝒮 f = overlineSigma0 𝒮 f

lemma isIntegrable_def (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) :
    IsIntegrable 𝒮 f ↔ underlineSigma0 𝒮 f = overlineSigma0 𝒮 f := Iff.rfl

/-! ### Constancy on conditional spaces and basic operator comparisons -/

lemma overlineI_congr_condSpace {𝒮 : TrajectorySpace} {j : ℕ} {f : (ℕ → ℝ) → EReal}
    {S T : ℕ → ℝ} (hEq : condSpace 𝒮 T j = condSpace 𝒮 S j) :
    overlineI 𝒮 j f T = overlineI 𝒮 j f S := by
  have hnp : ∀ V H, IsNonnegCondPortfolio 𝒮 T j V H ↔ IsNonnegCondPortfolio 𝒮 S j V H :=
    fun _ _ ↦ by simp only [isNonnegCondPortfolio_def, isCondPortfolio_def, hEq]
  simp only [overlineI_def, hnp, hEq]

lemma overlineI_eq_of_mem_condSpace {𝒮 : TrajectorySpace} {j : ℕ} {f : (ℕ → ℝ) → EReal}
    {S T : ℕ → ℝ} (hT : T ∈ condSpace 𝒮 S j) :
    overlineI 𝒮 j f T = overlineI 𝒮 j f S :=
  overlineI_congr_condSpace (condSpace_eq_of_mem hT)

lemma hasMaturity_overlineI (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) :
    HasMaturity 𝒮 j (overlineI 𝒮 j f) :=
  fun _ _ _ hT ↦ overlineI_eq_of_mem_condSpace hT

lemma overlineI_zero_eq {𝒮 : TrajectorySpace} {f : (ℕ → ℝ) → EReal} {S : ℕ → ℝ} (hS : S ∈ 𝒮) :
    overlineI 𝒮 0 f S = overlineI0 𝒮 f :=
  overlineI_congr_condSpace ((condSpace_zero hS).trans (condSpace_zero_const 𝒮).symm)

lemma condNorm_eq_of_mem_condSpace {𝒮 : TrajectorySpace} {j : ℕ} {f : (ℕ → ℝ) → EReal}
    {S T : ℕ → ℝ} (hT : T ∈ condSpace 𝒮 S j) :
    condNorm 𝒮 j f T = condNorm 𝒮 j f S :=
  overlineI_eq_of_mem_condSpace hT

lemma condNorm_zero_eq {𝒮 : TrajectorySpace} {f : (ℕ → ℝ) → EReal} {S : ℕ → ℝ} (hS : S ∈ 𝒮) :
    condNorm 𝒮 0 f S = norm0 𝒮 f :=
  overlineI_zero_eq hS

lemma overlineSigma_congr_condSpace {𝒮 : TrajectorySpace} {j : ℕ} {f : (ℕ → ℝ) → EReal}
    {S T : ℕ → ℝ} (hEq : condSpace 𝒮 T j = condSpace 𝒮 S j) :
    overlineSigma 𝒮 j f T = overlineSigma 𝒮 j f S := by
  have hcp : ∀ H0, IsCondPortfolio 𝒮 T j H0 ↔ IsCondPortfolio 𝒮 S j H0 :=
    fun _ ↦ by simp only [isCondPortfolio_def, hEq]
  have hnp : ∀ V H, IsNonnegCondPortfolio 𝒮 T j V H ↔ IsNonnegCondPortfolio 𝒮 S j V H :=
    fun _ _ ↦ by simp only [isNonnegCondPortfolio_def, isCondPortfolio_def, hEq]
  simp only [overlineSigma_def, hcp, hnp, hEq]

lemma overlineSigma_eq_of_mem_condSpace {𝒮 : TrajectorySpace} {j : ℕ} {f : (ℕ → ℝ) → EReal}
    {S T : ℕ → ℝ} (hT : T ∈ condSpace 𝒮 S j) :
    overlineSigma 𝒮 j f T = overlineSigma 𝒮 j f S :=
  overlineSigma_congr_condSpace (condSpace_eq_of_mem hT)

lemma hasMaturity_overlineSigma (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) :
    HasMaturity 𝒮 j (overlineSigma 𝒮 j f) :=
  fun _ _ _ hT ↦ overlineSigma_eq_of_mem_condSpace hT

lemma overlineSigma_zero_eq {𝒮 : TrajectorySpace} {f : (ℕ → ℝ) → EReal} {S : ℕ → ℝ}
    (hS : S ∈ 𝒮) :
    overlineSigma 𝒮 0 f S = overlineSigma0 𝒮 f :=
  overlineSigma_congr_condSpace ((condSpace_zero hS).trans (condSpace_zero_const 𝒮).symm)

lemma underlineSigma_eq_of_mem_condSpace {𝒮 : TrajectorySpace} {j : ℕ} {f : (ℕ → ℝ) → EReal}
    {S T : ℕ → ℝ} (hT : T ∈ condSpace 𝒮 S j) :
    underlineSigma 𝒮 j f T = underlineSigma 𝒮 j f S := by
  rw [underlineSigma_def, underlineSigma_def, overlineSigma_eq_of_mem_condSpace hT]

lemma hasMaturity_underlineSigma (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) :
    HasMaturity 𝒮 j (underlineSigma 𝒮 j f) :=
  fun _ _ _ hT ↦ underlineSigma_eq_of_mem_condSpace hT

lemma underlineSigma_zero_eq {𝒮 : TrajectorySpace} {f : (ℕ → ℝ) → EReal} {S : ℕ → ℝ}
    (hS : S ∈ 𝒮) :
    underlineSigma 𝒮 0 f S = underlineSigma0 𝒮 f := by
  rw [underlineSigma_def, underlineSigma0_def, underlineSigma_def, overlineSigma_zero_eq hS,
    overlineSigma0_def]

lemma overlineSigma_neg (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    overlineSigma 𝒮 j (fun T ↦ -f T) S = -underlineSigma 𝒮 j f S := by
  rw [underlineSigma_def, neg_neg]

lemma underlineSigma_neg (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    underlineSigma 𝒮 j (fun T ↦ -f T) S = -overlineSigma 𝒮 j f S := by
  simp [underlineSigma_def]

lemma propertyL_congr_condSpace {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hEq : condSpace 𝒮 T j = condSpace 𝒮 S j) :
    PropertyL 𝒮 T j ↔ PropertyL 𝒮 S j := by
  have hcp : ∀ H0, IsCondPortfolio 𝒮 T j H0 ↔ IsCondPortfolio 𝒮 S j H0 :=
    fun _ ↦ by simp only [isCondPortfolio_def, hEq]
  have hnp : ∀ V H, IsNonnegCondPortfolio 𝒮 T j V H ↔ IsNonnegCondPortfolio 𝒮 S j V H :=
    fun _ _ ↦ by simp only [isNonnegCondPortfolio_def, isCondPortfolio_def, hEq]
  simp only [propertyL_def, hcp, hnp, hEq]

lemma propertyL_iff_of_mem_condSpace {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j : ℕ}
    (hT : T ∈ condSpace 𝒮 S j) :
    PropertyL 𝒮 T j ↔ PropertyL 𝒮 S j :=
  propertyL_congr_condSpace (condSpace_eq_of_mem hT)

lemma propertyL_zero_iff {𝒮 : TrajectorySpace} {S : ℕ → ℝ} (hS : S ∈ 𝒮) :
    PropertyL 𝒮 S 0 ↔ PropertyL0 𝒮 :=
  propertyL_congr_condSpace ((condSpace_zero hS).trans (condSpace_zero_const 𝒮).symm)

lemma overlineSigma_le_overlineI (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal)
    (S : ℕ → ℝ) :
    overlineSigma 𝒮 j f S ≤ overlineI 𝒮 j f S := by
  rw [overlineI_def]
  refine le_sInf ?_
  rintro c ⟨V, H, hnp, hcov, rfl⟩
  rw [overlineSigma_def]
  exact sInf_le ⟨0, fun _ _ ↦ 0, j, V, H, isCondPortfolio_zero 𝒮 S j, hnp,
    fun T hT ↦ by simpa using hcov T hT, by simp⟩

/-! ### Properties of `overlineI`, null functions, and null sets -/

@[simp]
lemma overlineI_nonneg (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    0 ≤ overlineI 𝒮 j f S := by
  rw [overlineI_def]; refine le_sInf ?_; rintro c ⟨V, _, _, _, rfl⟩; exact nonnegSeries_nonneg _

@[simp]
lemma condNorm_nonneg (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    0 ≤ condNorm 𝒮 j f S :=
  overlineI_nonneg 𝒮 j _ S

@[simp]
lemma norm0_nonneg (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) : 0 ≤ norm0 𝒮 f :=
  condNorm_nonneg 𝒮 0 f _

lemma overlineI_le_of_cover {𝒮 : TrajectorySpace} {j : ℕ} {f : (ℕ → ℝ) → EReal} {S : ℕ → ℝ}
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m))
    (hcov : ∀ T ∈ condSpace 𝒮 S j, f T ≤ nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T)) :
    overlineI 𝒮 j f S ≤ nonnegSeries (fun m ↦ (V m : EReal)) :=
  sInf_le ⟨V, H, hnp, hcov, rfl⟩

@[simp]
lemma overlineI_zero (𝒮 : TrajectorySpace) (j : ℕ) (S : ℕ → ℝ) :
    overlineI 𝒮 j (fun _ ↦ 0) S = 0 := by
  refine le_antisymm ?_ (overlineI_nonneg 𝒮 j _ S)
  simpa using overlineI_le_of_cover (V := fun _ ↦ 0) (H := fun _ _ _ ↦ 0)
    (fun _ ↦ isNonnegCondPortfolio_const le_rfl) fun _ _ ↦ nonnegSeries_nonneg _

@[simp]
lemma condNorm_zero (𝒮 : TrajectorySpace) (j : ℕ) (S : ℕ → ℝ) :
    condNorm 𝒮 j (fun _ ↦ 0) S = 0 := by simp [condNorm_def]

@[simp]
lemma isCondNullSet_empty (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    IsCondNullSet 𝒮 S j ∅ := by
  rw [isCondNullSet_def]
  have hf : indicatorEReal (∅ : Set (ℕ → ℝ)) = fun _ ↦ 0 := by ext T; simp
  rw [hf, condNorm_zero]

@[simp]
lemma isNullSet_empty (𝒮 : TrajectorySpace) : IsNullSet 𝒮 ∅ := isCondNullSet_empty 𝒮 _ 0

lemma overlineI_mono_on_condSpace {𝒮 : TrajectorySpace} {j : ℕ} {f g : (ℕ → ℝ) → EReal}
    {S : ℕ → ℝ} (h : ∀ T ∈ condSpace 𝒮 S j, f T ≤ g T) :
    overlineI 𝒮 j f S ≤ overlineI 𝒮 j g S := by
  rw [overlineI_def, overlineI_def]; refine sInf_le_sInf ?_
  rintro c ⟨V, H, hnp, hcov, rfl⟩
  exact ⟨V, H, hnp, fun T hT ↦ (h T hT).trans (hcov T hT), rfl⟩

lemma overlineI_mono {𝒮 : TrajectorySpace} {j : ℕ} {f g : (ℕ → ℝ) → EReal}
    (h : ∀ T ∈ 𝒮, f T ≤ g T) (S : ℕ → ℝ) :
    overlineI 𝒮 j f S ≤ overlineI 𝒮 j g S :=
  overlineI_mono_on_condSpace fun T hT ↦ h T hT.1

lemma condNorm_eq_overlineI_of_nonneg {𝒮 : TrajectorySpace} {j : ℕ} {f : (ℕ → ℝ) → EReal}
    {S : ℕ → ℝ} (hf : ∀ T ∈ condSpace 𝒮 S j, 0 ≤ f T) :
    condNorm 𝒮 j f S = overlineI 𝒮 j f S := by
  rw [condNorm_def]
  exact le_antisymm
    (overlineI_mono_on_condSpace fun T hT ↦ (erealAbs_of_nonneg (hf T hT)).le)
    (overlineI_mono_on_condSpace fun T _ ↦ le_erealAbs (f T))

lemma condNorm_indicatorEReal (𝒮 : TrajectorySpace) (j : ℕ) (E : Set (ℕ → ℝ)) (S : ℕ → ℝ) :
    condNorm 𝒮 j (indicatorEReal E) S = overlineI 𝒮 j (indicatorEReal E) S :=
  condNorm_eq_overlineI_of_nonneg fun T _ ↦ indicatorEReal_nonneg E T

lemma overlineI_smul_of_nonneg {𝒮 : TrajectorySpace} {j : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    overlineI 𝒮 j (fun T ↦ (c : EReal) * f T) S = (c : EReal) * overlineI 𝒮 j f S := by
  have hscale : ∀ (a : ℝ), 0 < a → ∀ (g : (ℕ → ℝ) → EReal),
      overlineI 𝒮 j (fun T ↦ (a : EReal) * g T) S ≤ (a : EReal) * overlineI 𝒮 j g S := by
    intro a ha g
    refine le_of_forall_gt fun b hb ↦ ?_
    have hdiv : overlineI 𝒮 j g S < b / (a : EReal) := by
      rwa [EReal.lt_div_iff (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a), mul_comm]
    rw [overlineI_def, sInf_lt_iff] at hdiv
    rcases hdiv with ⟨d, ⟨V, H, hnp, hcov, rfl⟩, hd⟩
    have hnp' : ∀ m, IsNonnegCondPortfolio 𝒮 S j (a * V m) (fun i U ↦ a * H m i U) :=
      fun m ↦ (hnp m).smul ha.le
    have hcov' : ∀ T ∈ condSpace 𝒮 S j,
        (a : EReal) * g T ≤
          nonnegSeries (fun m ↦ liminfPortfolio (a * V m) (fun i U ↦ a * H m i U) j T) := by
      intro T hT
      simp_rw [liminfPortfolio_smul ha.le]
      rw [nonnegSeries_mul_const ha.le fun m ↦ liminfPortfolio_nonneg (hnp m) hT]
      exact mul_le_mul_of_nonneg_left (hcov T hT) (EReal.coe_nonneg.mpr ha.le)
    have hle : overlineI 𝒮 j (fun T ↦ (a : EReal) * g T) S ≤
        (a : EReal) * nonnegSeries (fun m ↦ (V m : EReal)) := by
      refine (overlineI_le_of_cover hnp' hcov').trans_eq ?_
      simp_rw [EReal.coe_mul]
      exact nonnegSeries_mul_const ha.le fun m ↦ EReal.coe_nonneg.mpr (hnp m).2.1
    refine hle.trans_lt ?_
    rwa [mul_comm (a : EReal), ← EReal.lt_div_iff (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a)]
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · refine le_antisymm (hscale c hc_pos f) ?_
    have hinv := hscale c⁻¹ (inv_pos.mpr hc_pos) (fun T ↦ (c : EReal) * f T)
    have hfun : (fun T ↦ ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * f T)) = f := by
      ext T
      rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc_pos.ne', EReal.coe_one, one_mul]
    rw [hfun] at hinv
    calc
      (c : EReal) * overlineI 𝒮 j f S ≤
          (c : EReal) * (((c⁻¹ : ℝ) : EReal) * overlineI 𝒮 j (fun T ↦ (c : EReal) * f T) S) :=
        mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr hc)
      _ = overlineI 𝒮 j (fun T ↦ (c : EReal) * f T) S := by
        rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc_pos.ne', EReal.coe_one, one_mul]

/-- Countable subadditivity of the conditional outer operator `overlineI`. -/
theorem overlineI_nonnegSeries_le (𝒮 : TrajectorySpace) (j : ℕ) (f : ℕ → (ℕ → ℝ) → EReal)
    (S : ℕ → ℝ) :
    overlineI 𝒮 j (fun T ↦ nonnegSeries (fun k ↦ f k T)) S ≤
      nonnegSeries (fun k ↦ overlineI 𝒮 j (f k) S) := by
  induction hrhs : nonnegSeries (fun k ↦ overlineI 𝒮 j (f k) S) with
  | bot => exact absurd (hrhs ▸ nonnegSeries_nonneg _) (not_le_of_gt EReal.bot_lt_zero)
  | top => exact le_top
  | coe B =>
    have hlt_top : ∀ k, overlineI 𝒮 j (f k) S < ⊤ := fun k ↦
      lt_of_le_of_lt (le_nonnegSeries (fun m ↦ overlineI 𝒮 j (f m) S) k)
        (hrhs ▸ EReal.coe_lt_top B)
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact absurd hb not_lt_bot
    | top => exact le_top
    | coe R =>
      have hBR : B < R := EReal.coe_lt_coe_iff.mp hb
      let ε : ℝ := R - B
      have hε : 0 < ε := sub_pos.mpr hBR
      have hex : ∀ k, ∃ (V : ℕ → ℝ) (H : ℕ → ℕ → (ℕ → ℝ) → ℝ),
          (∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) ∧
          (∀ T ∈ condSpace 𝒮 S j, f k T ≤ nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T)) ∧
          nonnegSeries (fun m ↦ (V m : EReal)) ≤
            overlineI 𝒮 j (f k) S + ((ε / 2 / 2 ^ k : ℝ) : EReal) := by
        intro k
        have hk_pos : (0 : ℝ) < ε / 2 / 2 ^ k :=
          div_pos (div_pos hε zero_lt_two) (pow_pos zero_lt_two k)
        have hk_lt : overlineI 𝒮 j (f k) S <
            overlineI 𝒮 j (f k) S + ((ε / 2 / 2 ^ k : ℝ) : EReal) := by
          have hfin : overlineI 𝒮 j (f k) S ≠ ⊥ :=
            ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (overlineI_nonneg 𝒮 j (f k) S))
          lift overlineI 𝒮 j (f k) S to ℝ using ⟨(hlt_top k).ne, hfin⟩ with r
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
        rw [overlineI_def, sInf_lt_iff] at hk_lt
        rcases hk_lt with ⟨c, ⟨V, H, hnp, hcov, rfl⟩, hc⟩
        exact ⟨V, H, hnp, hcov, hc.le⟩
      choose V H hnp hcov hbound using hex
      let Vp : ℕ → ℝ := fun p ↦ V (Nat.unpair p).1 (Nat.unpair p).2
      let Hp : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun p ↦ H (Nat.unpair p).1 (Nat.unpair p).2
      have hnp_p : ∀ p, IsNonnegCondPortfolio 𝒮 S j (Vp p) (Hp p) := fun p ↦ hnp _ _
      have hcov_p : ∀ T ∈ condSpace 𝒮 S j,
          nonnegSeries (fun k ↦ f k T) ≤
            nonnegSeries (fun p ↦ liminfPortfolio (Vp p) (Hp p) j T) := by
        intro T hT
        rw [show (fun p ↦ liminfPortfolio (Vp p) (Hp p) j T) =
            fun p ↦ (fun k m ↦ liminfPortfolio (V k m) (H k m) j T)
              (Nat.unpair p).1 (Nat.unpair p).2 from rfl,
          nonnegSeries_pair (fun k m ↦ liminfPortfolio (V k m) (H k m) j T)]
        exact nonnegSeries_mono fun k ↦ hcov k T hT
      calc
        overlineI 𝒮 j (fun T ↦ nonnegSeries (fun k ↦ f k T)) S ≤
            nonnegSeries (fun p ↦ (Vp p : EReal)) := overlineI_le_of_cover hnp_p hcov_p
        _ = nonnegSeries (fun k ↦ nonnegSeries (fun m ↦ (V k m : EReal))) :=
          nonnegSeries_pair (fun k m ↦ (V k m : EReal))
        _ ≤ nonnegSeries (fun k ↦ upperAdd (overlineI 𝒮 j (f k) S)
              ((ε / 2 / 2 ^ k : ℝ) : EReal)) := by
          refine nonnegSeries_mono fun k ↦ (hbound k).trans_eq ?_
          exact (upperAdd_eq_add_of_nonneg (overlineI_nonneg 𝒮 j (f k) S)
            (EReal.coe_nonneg.mpr (by positivity))).symm
        _ = upperAdd (nonnegSeries (fun k ↦ overlineI 𝒮 j (f k) S))
              (nonnegSeries (fun k ↦ ((ε / 2 / 2 ^ k : ℝ) : EReal))) :=
          nonnegSeries_upperAdd (fun k ↦ overlineI_nonneg 𝒮 j (f k) S)
            (fun k ↦ EReal.coe_nonneg.mpr (by positivity))
        _ = (R : EReal) := by
          have hgeom : nonnegSeries (fun k ↦ ((ε / 2 / 2 ^ k : ℝ) : EReal)) = (ε : EReal) := by
            rw [nonnegSeries_coe_eq_tsum (fun k ↦ by positivity) ⟨ε, hasSum_geometric_two' ε⟩,
              (hasSum_geometric_two' ε).tsum_eq]
          rw [hrhs, hgeom, upperAdd_coe]
          congr 1; dsimp [ε]; ring

lemma overlineI_upperAdd_le (𝒮 : TrajectorySpace) (j : ℕ) {f g : (ℕ → ℝ) → EReal} {S : ℕ → ℝ}
    (hf : ∀ T ∈ condSpace 𝒮 S j, 0 ≤ f T) (hg : ∀ T ∈ condSpace 𝒮 S j, 0 ≤ g T) :
    overlineI 𝒮 j (fun T ↦ upperAdd (f T) (g T)) S ≤
      upperAdd (overlineI 𝒮 j f S) (overlineI 𝒮 j g S) := by
  let seq : ℕ → (ℕ → ℝ) → EReal := fun k T ↦ Nat.casesOn k (f T)
    (fun m ↦ Nat.casesOn m (g T) (fun _ ↦ 0))
  have hpoint : ∀ T ∈ condSpace 𝒮 S j, upperAdd (f T) (g T) ≤ nonnegSeries (fun k ↦ seq k T) := by
    intro T hT
    rw [nonnegSeries_cons _ _ (hf T hT), nonnegSeries_cons _ _ (hg T hT), nonnegSeries_zero,
      upperAdd_zero]
  have hseq_I : (fun k ↦ overlineI 𝒮 j (seq k) S) =
      fun k ↦ Nat.casesOn k (overlineI 𝒮 j f S)
        (fun m ↦ Nat.casesOn m (overlineI 𝒮 j g S) (fun _ ↦ 0)) := by
    ext k; rcases k with _ | _ | k <;> simp [seq]
  calc
    overlineI 𝒮 j (fun T ↦ upperAdd (f T) (g T)) S ≤
        overlineI 𝒮 j (fun T ↦ nonnegSeries (fun k ↦ seq k T)) S :=
      overlineI_mono_on_condSpace hpoint
    _ ≤ nonnegSeries (fun k ↦ overlineI 𝒮 j (seq k) S) := overlineI_nonnegSeries_le 𝒮 j seq S
    _ = upperAdd (overlineI 𝒮 j f S) (overlineI 𝒮 j g S) := by
      rw [hseq_I, nonnegSeries_cons _ _ (overlineI_nonneg 𝒮 j _ S),
        nonnegSeries_cons _ _ (overlineI_nonneg 𝒮 j _ S), nonnegSeries_zero, upperAdd_zero]

lemma overlineI_indicator_carrier_le_one (𝒮 : TrajectorySpace) (j : ℕ) (S : ℕ → ℝ) :
    overlineI 𝒮 j (indicatorEReal 𝒮.carrier) S ≤ 1 := by
  let V : ℕ → ℝ := fun m ↦ if m = 0 then 1 else 0
  let H : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun _ _ _ ↦ 0
  have hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m) := fun m ↦ by
    refine isNonnegCondPortfolio_const ?_; dsimp only [V]; split_ifs <;> norm_num
  have hcov : ∀ T ∈ condSpace 𝒮 S j,
      indicatorEReal 𝒮.carrier T ≤ nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T) := by
    intro T hT; rw [indicatorEReal_of_mem hT.1]
    have h0 : liminfPortfolio (V 0) (H 0) j T = 1 := by simp [V, H]
    exact h0 ▸ le_nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T) 0
  refine (overlineI_le_of_cover hnp hcov).trans_eq ?_
  have hv : (fun m ↦ (V m : EReal)) = fun m ↦ if m = 0 then 1 else 0 := by
    ext m; dsimp only [V]; split_ifs <;> simp
  rw [hv, nonnegSeries_single 0 zero_le_one]

lemma overlineI0_indicator_carrier_le_one (𝒮 : TrajectorySpace) :
    overlineI0 𝒮 (indicatorEReal 𝒮.carrier) ≤ 1 :=
  overlineI_indicator_carrier_le_one 𝒮 0 _

/-! #### Leinert's nullity propositions and almost-everywhere calculus -/

lemma isCondNullSet_subset {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {E₁ E₂ : Set (ℕ → ℝ)}
    (hsub : E₁ ∩ condSpace 𝒮 S j ⊆ E₂) (h2 : IsCondNullSet 𝒮 S j E₂) :
    IsCondNullSet 𝒮 S j E₁ := by
  rw [isCondNullSet_def] at h2 ⊢
  refine le_antisymm ?_ (condNorm_nonneg 𝒮 j _ S)
  rw [← h2, condNorm_indicatorEReal, condNorm_indicatorEReal]
  refine overlineI_mono_on_condSpace fun T hT ↦ ?_
  by_cases h1 : T ∈ E₁
  · simp [h1, hsub ⟨h1, hT⟩]
  · simp [h1]

lemma isNullSet_subset {𝒮 : TrajectorySpace} {E₁ E₂ : Set (ℕ → ℝ)}
    (hsub : E₁ ∩ 𝒮.carrier ⊆ E₂) (h2 : IsNullSet 𝒮 E₂) :
    IsNullSet 𝒮 E₁ :=
  isCondNullSet_subset (by simpa using hsub) h2

/-- Countable union of conditionally null sets at `(S, j)` is conditionally null at `(S, j)`. -/
theorem isCondNullSet_iUnion {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {E : ℕ → Set (ℕ → ℝ)}
    (hE : ∀ k, IsCondNullSet 𝒮 S j (E k)) :
    IsCondNullSet 𝒮 S j (⋃ k, E k) := by
  rw [isCondNullSet_def, condNorm_indicatorEReal]
  refine le_antisymm ?_ (overlineI_nonneg 𝒮 j _ S)
  calc
    overlineI 𝒮 j (indicatorEReal (⋃ k, E k)) S ≤
        overlineI 𝒮 j (fun T ↦ nonnegSeries (fun k ↦ indicatorEReal (E k) T)) S :=
      overlineI_mono_on_condSpace fun T _ ↦ indicatorEReal_iUnion_le E T
    _ ≤ nonnegSeries (fun k ↦ overlineI 𝒮 j (indicatorEReal (E k)) S) :=
      overlineI_nonnegSeries_le 𝒮 j _ S
    _ = 0 := by
      have hz : ∀ k, overlineI 𝒮 j (indicatorEReal (E k)) S = 0 := fun k ↦ by
        rw [← condNorm_indicatorEReal]; exact hE k
      simp [hz]

/-- Countable union of globally null sets is a globally null set. -/
theorem isNullSet_iUnion {𝒮 : TrajectorySpace} {E : ℕ → Set (ℕ → ℝ)}
    (hE : ∀ k, IsNullSet 𝒮 (E k)) :
    IsNullSet 𝒮 (⋃ k, E k) :=
  isCondNullSet_iUnion hE

lemma isCondNullSet_union {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {E₁ E₂ : Set (ℕ → ℝ)}
    (h₁ : IsCondNullSet 𝒮 S j E₁) (h₂ : IsCondNullSet 𝒮 S j E₂) :
    IsCondNullSet 𝒮 S j (E₁ ∪ E₂) := by
  let E : ℕ → Set (ℕ → ℝ) := fun k ↦ if k = 0 then E₁ else E₂
  have hEq : E₁ ∪ E₂ = ⋃ k, E k := by
    ext T; simp only [mem_union, mem_iUnion, E]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨0, by simp [h1]⟩) (fun h2 ↦ ⟨1, by simp [h2]⟩),
      fun ⟨k, hk⟩ ↦ by by_cases hk0 : k = 0 <;> simp_all⟩
  rw [hEq]
  exact isCondNullSet_iUnion fun k ↦ by dsimp only [E]; split_ifs; exacts [h₁, h₂]

lemma isNullSet_union {𝒮 : TrajectorySpace} {E₁ E₂ : Set (ℕ → ℝ)}
    (h₁ : IsNullSet 𝒮 E₁) (h₂ : IsNullSet 𝒮 E₂) :
    IsNullSet 𝒮 (E₁ ∪ E₂) :=
  isCondNullSet_union h₁ h₂

lemma top_mul_indicatorEReal_nonneg (E : Set (ℕ → ℝ)) (T : ℕ → ℝ) :
    0 ≤ (⊤ : EReal) * indicatorEReal E T := by
  by_cases h : T ∈ E <;> simp [h]

lemma isCondNullFn_top_indicator_iff {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    {E : Set (ℕ → ℝ)} :
    IsCondNullFn 𝒮 S j (fun T ↦ ⊤ * indicatorEReal E T) ↔ IsCondNullSet 𝒮 S j E := by
  rw [isCondNullFn_def, isCondNullSet_def, condNorm_indicatorEReal,
    condNorm_eq_overlineI_of_nonneg fun T _ ↦ top_mul_indicatorEReal_nonneg E T]
  constructor
  · intro h0
    refine le_antisymm ?_ (overlineI_nonneg 𝒮 j _ S)
    rw [← h0]; refine overlineI_mono_on_condSpace fun T _ ↦ ?_
    by_cases h : T ∈ E <;> simp [h]
  · intro h0
    refine le_antisymm ?_ (overlineI_nonneg 𝒮 j _ S)
    calc
      overlineI 𝒮 j (fun T ↦ ⊤ * indicatorEReal E T) S ≤
          overlineI 𝒮 j (fun T ↦ nonnegSeries (fun _ ↦ indicatorEReal E T)) S := by
        refine overlineI_mono_on_condSpace fun T _ ↦ ?_
        by_cases h : T ∈ E
        · rw [indicatorEReal_of_mem h, mul_one,
            nonnegSeries_const_pos (show (0 : EReal) < 1 by norm_num)]
        · simp [h]
      _ ≤ nonnegSeries (fun _ ↦ overlineI 𝒮 j (indicatorEReal E) S) :=
        overlineI_nonnegSeries_le 𝒮 j _ S
      _ = 0 := by simp [h0]

/-- Leinert's conditional nullity characterization: `‖g‖_j(S) = 0` if and only if `g = 0`
conditionally a.e. at `(S, j)`. -/
theorem isCondNullFn_iff_condAE_eq_zero {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    {g : (ℕ → ℝ) → EReal} :
    IsCondNullFn 𝒮 S j g ↔ HoldsCondAE 𝒮 S j (fun T ↦ g T = 0) := by
  constructor
  · intro hg; rw [holdsCondAE_def]
    let E_k : ℕ → Set (ℕ → ℝ) :=
      fun k ↦ {T ∈ condSpace 𝒮 S j | (((((k : ℝ) + 1)⁻¹ : ℝ) : EReal)) ≤ erealAbs (g T)}
    have hcov_set : {T ∈ condSpace 𝒮 S j | ¬ g T = 0} ⊆ ⋃ k, E_k k := by
      rintro T ⟨hT, hne⟩
      have hne0 : erealAbs (g T) ≠ 0 := mt erealAbs_eq_zero_iff.mp hne
      have hpos : 0 < erealAbs (g T) := lt_of_le_of_ne (erealAbs_nonneg (g T)) hne0.symm
      rw [mem_iUnion]
      induction hgt : erealAbs (g T) with
      | bot => rw [hgt] at hpos; exact absurd hpos not_lt_bot
      | top => refine ⟨0, hT, ?_⟩; rw [hgt]; exact le_top
      | coe r =>
        rw [hgt] at hpos
        have hr : 0 < r := EReal.coe_pos.mp hpos
        obtain ⟨k, hk⟩ := exists_nat_gt r⁻¹
        refine ⟨k, hT, ?_⟩
        rw [hgt, EReal.coe_le_coe_iff]
        exact (inv_lt_comm₀ hr (by positivity)).mp (hk.trans (by linarith)) |>.le
    refine isCondNullSet_subset (inter_subset_left.trans hcov_set) (isCondNullSet_iUnion fun k ↦ ?_)
    rw [isCondNullSet_def, condNorm_indicatorEReal]
    refine le_antisymm ?_ (overlineI_nonneg 𝒮 j _ S)
    have hpos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    calc
      overlineI 𝒮 j (indicatorEReal (E_k k)) S ≤
          overlineI 𝒮 j (fun T ↦ (((k : ℝ) + 1 : ℝ) : EReal) * erealAbs (g T)) S := by
        refine overlineI_mono_on_condSpace fun T _ ↦ ?_
        by_cases hm : T ∈ E_k k
        · rw [indicatorEReal_of_mem hm]
          have hle := mul_le_mul_of_nonneg_left hm.2 (EReal.coe_nonneg.mpr hpos)
          rwa [← EReal.coe_mul, mul_inv_cancel₀ (by positivity), EReal.coe_one] at hle
        · rw [indicatorEReal_of_notMem hm]
          exact mul_nonneg (EReal.coe_nonneg.mpr hpos) (erealAbs_nonneg _)
      _ = (((k : ℝ) + 1 : ℝ) : EReal) * condNorm 𝒮 j g S := overlineI_smul_of_nonneg hpos _ S
      _ = 0 := by rw [hg, mul_zero]
  · intro hae
    let E := {U ∈ condSpace 𝒮 S j | ¬ g U = 0}
    rw [isCondNullFn_def, condNorm_def]
    refine le_antisymm ?_ (overlineI_nonneg 𝒮 j _ S)
    have h0 : overlineI 𝒮 j (fun T ↦ ⊤ * indicatorEReal E T) S = 0 := by
      have hnull := isCondNullFn_top_indicator_iff.mpr hae
      rwa [isCondNullFn_def,
        condNorm_eq_overlineI_of_nonneg fun T _ ↦ top_mul_indicatorEReal_nonneg E T] at hnull
    rw [← h0]
    refine overlineI_mono_on_condSpace fun T hT ↦ ?_
    by_cases hzero : g T = 0
    · simp [hzero, top_mul_indicatorEReal_nonneg]
    · have hm : T ∈ E := ⟨hT, hzero⟩
      rw [indicatorEReal_of_mem hm, mul_one]; exact le_top

/-- Leinert's global nullity characterization: `‖g‖ = 0` if and only if `g = 0` a.e. on `𝒮`. -/
theorem isNullFn_iff_ae_eq_zero {𝒮 : TrajectorySpace} {g : (ℕ → ℝ) → EReal} :
    IsNullFn 𝒮 g ↔ HoldsAE 𝒮 (fun T ↦ g T = 0) := by
  rw [isNullFn_def, norm0_def, ← isCondNullFn_def, isCondNullFn_iff_condAE_eq_zero,
    holdsCondAE_def, isCondNullSet_def, ← norm0_def, ← isNullSet_def, holdsAE_def,
    condSpace_zero_const]
  rfl

lemma holdsCondAE_of_forall {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {P : (ℕ → ℝ) → Prop}
    (h : ∀ T ∈ condSpace 𝒮 S j, P T) :
    HoldsCondAE 𝒮 S j P :=
  isCondNullSet_subset (fun T ⟨⟨hT, hnP⟩, _⟩ ↦ absurd (h T hT) hnP) (isCondNullSet_empty 𝒮 S j)

lemma holdsAE_of_forall {𝒮 : TrajectorySpace} {P : (ℕ → ℝ) → Prop} (h : ∀ T ∈ 𝒮, P T) :
    HoldsAE 𝒮 P :=
  isNullSet_subset (fun T ⟨⟨hT, hnP⟩, _⟩ ↦ absurd (h T hT) hnP) (isNullSet_empty 𝒮)

lemma holdsCondAE_mono {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {P Q : (ℕ → ℝ) → Prop}
    (hpq : ∀ T ∈ condSpace 𝒮 S j, P T → Q T) (hP : HoldsCondAE 𝒮 S j P) :
    HoldsCondAE 𝒮 S j Q := by
  refine isCondNullSet_subset ?_ hP
  rintro T ⟨⟨hT, hnQ⟩, _⟩; exact ⟨hT, fun hp ↦ hnQ (hpq T hT hp)⟩

lemma holdsAE_mono {𝒮 : TrajectorySpace} {P Q : (ℕ → ℝ) → Prop}
    (hpq : ∀ T ∈ 𝒮, P T → Q T) (hP : HoldsAE 𝒮 P) :
    HoldsAE 𝒮 Q := by
  refine isNullSet_subset ?_ hP
  rintro T ⟨⟨hT, hnQ⟩, _⟩; exact ⟨hT, fun hp ↦ hnQ (hpq T hT hp)⟩

lemma holdsCondAE_and {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ} {P Q : (ℕ → ℝ) → Prop}
    (hP : HoldsCondAE 𝒮 S j P) (hQ : HoldsCondAE 𝒮 S j Q) :
    HoldsCondAE 𝒮 S j (fun T ↦ P T ∧ Q T) := by
  refine isCondNullSet_subset ?_ (isCondNullSet_union hP hQ)
  rintro T ⟨⟨hT, hnot⟩, _⟩
  by_cases hp : P T
  · exact Or.inr ⟨hT, fun hq ↦ hnot ⟨hp, hq⟩⟩
  · exact Or.inl ⟨hT, hp⟩

lemma holdsAE_and {𝒮 : TrajectorySpace} {P Q : (ℕ → ℝ) → Prop}
    (hP : HoldsAE 𝒮 P) (hQ : HoldsAE 𝒮 Q) :
    HoldsAE 𝒮 (fun T ↦ P T ∧ Q T) := by
  refine isNullSet_subset ?_ (isNullSet_union hP hQ)
  rintro T ⟨⟨hT, hnot⟩, _⟩
  by_cases hp : P T
  · exact Or.inr ⟨hT, fun hq ↦ hnot ⟨hp, hq⟩⟩
  · exact Or.inl ⟨hT, hp⟩

lemma holdsAE_forall_nat {𝒮 : TrajectorySpace} {P : ℕ → (ℕ → ℝ) → Prop}
    (hP : ∀ k, HoldsAE 𝒮 (P k)) :
    HoldsAE 𝒮 (fun T ↦ ∀ k, P k T) := by
  refine isNullSet_subset ?_ (isNullSet_iUnion hP)
  rintro T ⟨⟨hT, hnot⟩, _⟩; push Not at hnot; rcases hnot with ⟨k, hk⟩
  exact mem_iUnion.mpr ⟨k, hT, hk⟩

/-! ### Arbitrage nodes and null sets -/

/-- At any type II arbitrage node `(S, j)`, the conditional outer integral `σ̄_j f(S)` equals `-∞`
for every function `f`. -/
theorem overlineSigma_eq_bot_of_typeII {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hII : IsTypeIIArbitrageNode 𝒮 S j) (f : (ℕ → ℝ) → EReal) :
    overlineSigma 𝒮 j f S = ⊥ := by
  classical
  rw [eq_bot_iff]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  induction b with
  | bot => exact absurd hb not_lt_bot
  | top => exact le_top
  | coe r =>
    rw [isTypeIIArbitrageNode_iff] at hII
    let sgn : ℝ := if ∀ T ∈ condSpace 𝒮 S j, 0 < delta T j then 1 else -1
    have hsgn_pos : ∀ T ∈ condSpace 𝒮 S j, 0 < sgn * delta T j := by
      intro T hT; dsimp only [sgn]; split_ifs with hall
      · simpa using hall T hT
      · rcases hII.2 with h1 | h2
        · exact absurd h1 hall
        · linarith [h2 T hT]
    let Hstep : ℕ → (ℕ → ℝ) → ℝ := fun i _ ↦ if i = j then sgn else 0
    have hstep_eq : ∀ {n}, j + 1 ≤ n → ∀ (T), portfolioVal 0 Hstep j n T = sgn * delta T j := by
      intro n hn T
      rw [portfolioVal_split 0 Hstep (Nat.le_succ j) hn T]
      have h1 : portfolioVal 0 Hstep j (j + 1) T = sgn * delta T j := by
        simp [portfolioVal_succ 0 Hstep le_rfl, Hstep]
      have htail : ∑ i ∈ Finset.Ico (j + 1) n, Hstep i T * delta T i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hne : i ≠ j := Nat.ne_of_gt (Nat.lt_of_succ_le (Finset.mem_Ico.mp hi).1)
          simp [Hstep, hne]
      rw [h1, portfolioVal_def, htail, add_zero]
    have hnp : IsNonnegCondPortfolio 𝒮 S j 0 Hstep := by
      refine ⟨isCondPortfolio_const 𝒮 S j _, le_rfl, fun n hn T hT ↦ ?_⟩
      rcases hn.eq_or_lt with rfl | hgt
      · simp
      · rw [hstep_eq (Nat.succ_le_of_lt hgt) T]; exact (hsgn_pos T hT).le
    have hlim_pos : ∀ T ∈ condSpace 𝒮 S j, 0 < liminfPortfolio 0 Hstep j T := by
      intro T hT
      have hev : (fun n ↦ (portfolioVal 0 Hstep j n T : EReal)) =ᶠ[atTop]
          fun _ ↦ ((sgn * delta T j : ℝ) : EReal) := by
        filter_upwards [eventually_ge_atTop (j + 1)] with n hn
        exact congr_arg Real.toEReal (hstep_eq hn T)
      rw [liminfPortfolio_def, liminf_congr hev, liminf_const]
      exact EReal.coe_pos.mpr (hsgn_pos T hT)
    rw [overlineSigma_def]
    refine sInf_le ⟨r, fun _ _ ↦ 0, j, fun _ ↦ 0, fun _ ↦ Hstep,
      isCondPortfolio_zero 𝒮 S j, fun _ ↦ hnp, ?_, by simp⟩
    intro T hT
    rw [nonnegSeries_const_pos (hlim_pos T hT), upperAdd_top]; exact le_top

lemma not_propertyL_of_typeII {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hII : IsTypeIIArbitrageNode 𝒮 S j) :
    ¬ PropertyL 𝒮 S j := by
  intro hL
  have hlt : overlineSigma 𝒮 j (fun _ ↦ 0) S < 0 := by
    rw [overlineSigma_eq_bot_of_typeII hII]; exact EReal.bot_lt_zero
  rw [overlineSigma_def, sInf_lt_iff] at hlt
  rcases hlt with ⟨c, ⟨V0, H0, n0, V, H, hcp, hnp, hcov, rfl⟩, hc⟩
  have hdom : ∀ T ∈ condSpace 𝒮 S j,
      (portfolioVal (-V0) (fun i U ↦ -H0 i U) j n0 T : EReal) ≤
        nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T) := by
    intro T hT
    rw [portfolioVal_neg, EReal.coe_neg, ← nonneg_iff_of_upperSub, upperSub_def, neg_neg,
      upperAdd_comm]
    exact hcov T hT
  have hv := hL (-V0) (fun i U ↦ -H0 i U) n0 V H hcp.neg hnp hdom
  rw [EReal.coe_neg, ← nonneg_iff_of_upperSub, upperSub_def, neg_neg, upperAdd_comm] at hv
  exact not_lt_of_ge hv hc

lemma typeIIArbSet_subset_badLSet (𝒮 : TrajectorySpace) :
    typeIIArbSet 𝒮 ⊆ badLSet 𝒮 :=
  fun _ ⟨hS, j, hII⟩ ↦ ⟨hS, j, not_propertyL_of_typeII hII⟩

private lemma isCondNullSet_arbStepSet_signed (𝒮 : TrajectorySpace) (S : ℕ → ℝ) {k j : ℕ}
    (hkj : k ≤ j) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    IsCondNullSet 𝒮 S k {T ∈ arbStepSet 𝒮 j | 0 < sgn * delta T j} := by
  classical
  let Nsgn : Set (ℕ → ℝ) := {T ∈ arbStepSet 𝒮 j | 0 < sgn * delta T j}
  let Esgn : Set (ℕ → ℝ) := {U ∈ 𝒮 | ∃ W ∈ Nsgn, U ∈ condSpace 𝒮 W j}
  let Hsgn : ℕ → (ℕ → ℝ) → ℝ := fun i U ↦ if i = j ∧ U ∈ Esgn then sgn else 0
  have hcp : IsCondPortfolio 𝒮 S k Hsgn := by
    intro i _ T hT U hU hTU; dsimp only [Hsgn]
    by_cases hij : i = j
    · subst hij
      have heq_mem : T ∈ Esgn ↔ U ∈ Esgn := by
        simp only [Esgn, Set.mem_ofPred_eq, hT.1, hU.1, true_and]
        constructor <;> rintro ⟨W, hW, hmem⟩ <;> refine ⟨W, hW, ?_⟩
        · exact ⟨hU.1, fun m hm ↦ (hTU m hm).symm.trans (hmem.2 m hm)⟩
        · exact ⟨hT.1, fun m hm ↦ (hTU m hm).trans (hmem.2 m hm)⟩
      by_cases hTE : T ∈ Esgn
      · simp [hTE, heq_mem.mp hTE]
      · simp [hTE, mt heq_mem.mpr hTE]
    · simp [hij]
  have hstep_nonneg : ∀ T ∈ 𝒮, 0 ≤ Hsgn j T * delta T j := by
    intro T _; dsimp only [Hsgn]
    split_ifs with hcond
    · rcases hcond.2 with ⟨_, ⟨W, ⟨⟨hW, harbW, _⟩, hWsgn⟩, hTW⟩⟩
      rw [isArbitrageNode_iff] at harbW
      rcases hsgn with rfl | rfl <;> rcases harbW.2 with ⟨hge, _⟩ | ⟨hle, _⟩
      · simpa using hge T hTW
      · linarith [hle W (self_mem_condSpace hW j)]
      · linarith [hge W (self_mem_condSpace hW j)]
      · linarith [hle T hTW]
    · simp
  have hnp : IsNonnegCondPortfolio 𝒮 S k 0 Hsgn := by
    refine ⟨hcp, le_rfl, fun n _ T hT ↦ ?_⟩
    rw [portfolioVal_def, zero_add]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; exact hstep_nonneg T hT.1
    · simp [Hsgn, hij]
  have hcov : ∀ T ∈ condSpace 𝒮 S k,
      indicatorEReal Nsgn T ≤ nonnegSeries (fun _ ↦ liminfPortfolio 0 Hsgn k T) := by
    intro T hT
    by_cases hTN : T ∈ Nsgn
    · have hTE : T ∈ Esgn := ⟨hT.1, T, hTN, self_mem_condSpace hT.1 j⟩
      have hev : (fun n ↦ (portfolioVal 0 Hsgn k n T : EReal)) =ᶠ[atTop]
          fun _ ↦ ((sgn * delta T j : ℝ) : EReal) := by
        filter_upwards [eventually_ge_atTop (j + 1)] with n hn
        congr 1
        rw [portfolioVal_def, zero_add,
          Finset.sum_eq_single j (fun i _ hij ↦ by simp [Hsgn, hij])
            (fun hj ↦ absurd (Finset.mem_Ico.mpr ⟨hkj, hn⟩) hj)]
        simp [Hsgn, hTE]
      have hpos : 0 < liminfPortfolio 0 Hsgn k T := by
        rw [liminfPortfolio_def, liminf_congr hev, liminf_const]; exact EReal.coe_pos.mpr hTN.2
      rw [nonnegSeries_const_pos hpos]; exact le_top
    · rw [indicatorEReal_of_notMem hTN]; exact nonnegSeries_nonneg _
  rw [isCondNullSet_def, condNorm_indicatorEReal]
  exact le_antisymm ((overlineI_le_of_cover (fun _ ↦ hnp) hcov).trans_eq (by simp))
    (overlineI_nonneg 𝒮 k _ S)

/-- For every `0 ≤ k ≤ j`, the nonzero-step arbitrage set `arbStepSet 𝒮 j` is conditionally null
at `(S, k)`. -/
theorem isCondNullSet_arbStepSet (𝒮 : TrajectorySpace) (S : ℕ → ℝ) {k j : ℕ} (hkj : k ≤ j) :
    IsCondNullSet 𝒮 S k (arbStepSet 𝒮 j) := by
  refine isCondNullSet_subset (inter_subset_left.trans ?_)
    (isCondNullSet_union (isCondNullSet_arbStepSet_signed 𝒮 S hkj 1 (Or.inl rfl))
      (isCondNullSet_arbStepSet_signed 𝒮 S hkj (-1) (Or.inr rfl)))
  rintro T ⟨hT, harb, hne⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr ⟨⟨hT, harb, hne⟩, by linarith⟩
  · exact Or.inl ⟨⟨hT, harb, hne⟩, by linarith⟩

/-- For every `k ≤ j`, the tail arbitrage set `arbTailSet 𝒮 j` is conditionally null at `(S, k)`. -/
theorem isCondNullSet_arbTailSet (𝒮 : TrajectorySpace) (S : ℕ → ℝ) {k j : ℕ} (hkj : k ≤ j) :
    IsCondNullSet 𝒮 S k (arbTailSet 𝒮 j) := by
  have heq : arbTailSet 𝒮 j = ⋃ m, arbStepSet 𝒮 (j + m) := by
    ext T; rw [arbTailSet_def]; simp only [mem_iUnion]
    exact ⟨fun ⟨i, hij, hT⟩ ↦ ⟨i - j, by rwa [Nat.add_sub_of_le hij]⟩,
      fun ⟨m, hT⟩ ↦ ⟨j + m, Nat.le_add_right j m, hT⟩⟩
  rw [heq]
  exact isCondNullSet_iUnion fun m ↦
    isCondNullSet_arbStepSet 𝒮 S (hkj.trans (Nat.le_add_right j m))

lemma isCondNullSet_arbNodeSet (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    IsCondNullSet 𝒮 S j (arbNodeSet 𝒮 S j) :=
  isCondNullSet_subset (inter_subset_left.trans inter_subset_left)
    (isCondNullSet_arbTailSet 𝒮 S le_rfl)

lemma isNullSet_arbTailSet_zero (𝒮 : TrajectorySpace) : IsNullSet 𝒮 (arbTailSet 𝒮 0) :=
  isCondNullSet_arbTailSet 𝒮 _ le_rfl

lemma isNullSet_typeIArbSet (𝒮 : TrajectorySpace) : IsNullSet 𝒮 (typeIArbSet 𝒮) := by
  refine isNullSet_subset (inter_subset_left.trans ?_) (isNullSet_arbTailSet_zero 𝒮)
  rw [arbTailSet_zero_eq_union]; exact subset_union_left

lemma isNullSet_typeIIArbSet (𝒮 : TrajectorySpace) : IsNullSet 𝒮 (typeIIArbSet 𝒮) := by
  refine isNullSet_subset (inter_subset_left.trans ?_) (isNullSet_arbTailSet_zero 𝒮)
  rw [arbTailSet_zero_eq_union]; exact subset_union_right

/-! ### Basic properties of `overlineSigma` and `overlineI` -/

lemma overlineSigma_le_of_portfolioVal {𝒮 : TrajectorySpace} {j n0 : ℕ} {S : ℕ → ℝ}
    {V0 : ℝ} {H0 : ℕ → (ℕ → ℝ) → ℝ} (hcp : IsCondPortfolio 𝒮 S j H0) {f : (ℕ → ℝ) → EReal}
    (hdom : ∀ T ∈ condSpace 𝒮 S j, f T ≤ (portfolioVal V0 H0 j n0 T : EReal)) :
    overlineSigma 𝒮 j f S ≤ (V0 : EReal) := by
  rw [overlineSigma_def]
  have hmem : (V0 : EReal) ∈ {c : EReal | ∃ (V0' : ℝ) (H0' : ℕ → (ℕ → ℝ) → ℝ) (n0' : ℕ)
      (V : ℕ → ℝ) (H : ℕ → ℕ → (ℕ → ℝ) → ℝ),
    IsCondPortfolio 𝒮 S j H0' ∧
    (∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) ∧
    (∀ T ∈ condSpace 𝒮 S j,
      f T ≤ upperAdd (portfolioVal V0' H0' j n0' T : EReal)
        (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T))) ∧
    c = upperAdd (V0' : EReal) (nonnegSeries (fun m ↦ (V m : EReal)))} := by
    refine ⟨V0, H0, n0, fun _ ↦ 0, fun _ _ _ ↦ 0, hcp,
      fun _ ↦ isNonnegCondPortfolio_const le_rfl, ?_, by simp⟩
    intro T hT
    exact (hdom T hT).trans (by simp)
  exact sInf_le hmem

/-- If `f` is constant on `condSpace 𝒮 S j`, then `σ̄_j f(S) ≤ f(S)`. -/
theorem overlineSigma_le_of_const_on_condSpace {𝒮 : TrajectorySpace} {j : ℕ} {S : ℕ → ℝ}
    {f : (ℕ → ℝ) → EReal} (hconst : ∀ T ∈ condSpace 𝒮 S j, f T = f S) :
    overlineSigma 𝒮 j f S ≤ f S := by
  induction hfs : f S with
  | top => exact le_top
  | bot =>
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact absurd hb not_lt_bot
    | top => exact le_top
    | coe r =>
      exact overlineSigma_le_of_portfolioVal (n0 := j) (isCondPortfolio_zero 𝒮 S j)
        fun T hT ↦ by rw [hconst T hT, hfs]; exact bot_le
  | coe r =>
    exact overlineSigma_le_of_portfolioVal (n0 := j) (isCondPortfolio_zero 𝒮 S j)
      fun T hT ↦ by rw [hconst T hT, hfs]; simp

lemma overlineSigma_zero_le (𝒮 : TrajectorySpace) (j : ℕ) (S : ℕ → ℝ) :
    overlineSigma 𝒮 j (fun _ ↦ 0) S ≤ 0 :=
  overlineSigma_le_of_const_on_condSpace fun _ _ ↦ rfl

lemma le_underlineSigma_of_const_on_condSpace {𝒮 : TrajectorySpace} {j : ℕ} {S : ℕ → ℝ}
    {f : (ℕ → ℝ) → EReal} (hconst : ∀ T ∈ condSpace 𝒮 S j, f T = f S) :
    f S ≤ underlineSigma 𝒮 j f S := by
  rw [underlineSigma_def, EReal.le_neg]
  exact overlineSigma_le_of_const_on_condSpace fun T hT ↦ congr_arg Neg.neg (hconst T hT)

lemma zero_le_underlineSigma_zero (𝒮 : TrajectorySpace) (j : ℕ) (S : ℕ → ℝ) :
    0 ≤ underlineSigma 𝒮 j (fun _ ↦ 0) S :=
  le_underlineSigma_of_const_on_condSpace (f := fun _ ↦ 0) fun _ _ ↦ rfl

lemma overlineSigma_mono_on_condSpace {𝒮 : TrajectorySpace} {j : ℕ} {f g : (ℕ → ℝ) → EReal}
    {S : ℕ → ℝ} (h : ∀ T ∈ condSpace 𝒮 S j, f T ≤ g T) :
    overlineSigma 𝒮 j f S ≤ overlineSigma 𝒮 j g S := by
  rw [overlineSigma_def, overlineSigma_def]; refine sInf_le_sInf ?_
  rintro c ⟨V0, H0, n0, V, H, hcp, hnp, hcov, rfl⟩
  exact ⟨V0, H0, n0, V, H, hcp, hnp, fun T hT ↦ (h T hT).trans (hcov T hT), rfl⟩

lemma overlineSigma_mono {𝒮 : TrajectorySpace} {j : ℕ} {f g : (ℕ → ℝ) → EReal}
    (h : ∀ T ∈ 𝒮, f T ≤ g T) (S : ℕ → ℝ) :
    overlineSigma 𝒮 j f S ≤ overlineSigma 𝒮 j g S :=
  overlineSigma_mono_on_condSpace fun T hT ↦ h T hT.1

lemma portfolioVal_truncate_max (V0 : ℝ) (H0 : ℕ → (ℕ → ℝ) → ℝ) {j n1 n0 : ℕ}
    (hn : max j n1 ≤ n0) (T : ℕ → ℝ) :
    portfolioVal V0 (fun i U ↦ if i < max j n1 then H0 i U else 0) j n0 T =
      portfolioVal V0 H0 j n1 T := by
  by_cases hjn : j ≤ n1
  · have hm : max j n1 = n1 := max_eq_right hjn
    rw [portfolioVal_split V0 _ hjn (hm ▸ hn) T]
    have hf1 : portfolioVal V0 (fun i U ↦ if i < max j n1 then H0 i U else 0) j n1 T =
        portfolioVal V0 H0 j n1 T := by
      rw [portfolioVal_def, portfolioVal_def]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hm, ite_eq_left (Finset.mem_Ico.mp hi).2]
    have hf2 : ∑ i ∈ Finset.Ico n1 n0, (if i < max j n1 then H0 i T else 0) * delta T i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hm, ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1), zero_mul]
    rw [hf1, portfolioVal_def, hf2, add_zero]
  · have hm : max j n1 = j := max_eq_left (le_of_not_ge hjn)
    rw [portfolioVal_of_le V0 H0 (le_of_not_ge hjn), portfolioVal_def]
    have hf2 : ∑ i ∈ Finset.Ico j n0, (if i < max j n1 then H0 i T else 0) * delta T i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hm, ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1), zero_mul]
    rw [hf2, add_zero]

/-- Subadditivity of the conditional outer integral `overlineSigma` with respect to `upperAdd`. -/
theorem overlineSigma_upperAdd_le (𝒮 : TrajectorySpace) (j : ℕ) (f g : (ℕ → ℝ) → EReal)
    (S : ℕ → ℝ) :
    overlineSigma 𝒮 j (fun T ↦ upperAdd (f T) (g T)) S ≤
      upperAdd (overlineSigma 𝒮 j f S) (overlineSigma 𝒮 j g S) := by
  by_cases htop : upperAdd (overlineSigma 𝒮 j f S) (overlineSigma 𝒮 j g S) = ⊤
  · rw [htop]; exact le_top
  · have hft : overlineSigma 𝒮 j f S ≠ ⊤ := fun h ↦ by simp [h] at htop
    have hgt : overlineSigma 𝒮 j g S ≠ ⊤ := fun h ↦ by simp [h] at htop
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact absurd hb not_lt_bot
    | top => exact le_top
    | coe r =>
      have hex_pair : ∃ a₁ a₂ : ℝ, overlineSigma 𝒮 j f S < (a₁ : EReal) ∧
          overlineSigma 𝒮 j g S < (a₂ : EReal) ∧ a₁ + a₂ ≤ r := by
        induction h1 : overlineSigma 𝒮 j f S with
        | top => exact absurd h1 hft
        | bot =>
          induction h2 : overlineSigma 𝒮 j g S with
          | top => exact absurd h2 hgt
          | bot => exact ⟨r / 2, r / 2, EReal.bot_lt_coe _, EReal.bot_lt_coe _, by linarith⟩
          | coe x₂ =>
            exact ⟨r - x₂ - 1, x₂ + 1, EReal.bot_lt_coe _,
              EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
        | coe x₁ =>
          induction h2 : overlineSigma 𝒮 j g S with
          | top => exact absurd h2 hgt
          | bot =>
            exact ⟨x₁ + 1, r - x₁ - 1, EReal.coe_lt_coe_iff.mpr (by linarith),
              EReal.bot_lt_coe _, by linarith⟩
          | coe x₂ =>
            have hlt_r : x₁ + x₂ < r := by
              rw [h1, h2, upperAdd_coe, EReal.coe_lt_coe_iff] at hb; exact hb
            exact ⟨x₁ + (r - (x₁ + x₂)) / 2, x₂ + (r - (x₁ + x₂)) / 2,
              EReal.coe_lt_coe_iff.mpr (by linarith),
              EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
      rcases hex_pair with ⟨a₁, a₂, ha₁, ha₂, hsum⟩
      rw [overlineSigma_def, sInf_lt_iff] at ha₁ ha₂
      rcases ha₁ with ⟨_, ⟨V0₁, H0₁, n₁, V₁, H₁, hcp₁, hnp₁, hcov₁, rfl⟩, hc₁⟩
      rcases ha₂ with ⟨_, ⟨V0₂, H0₂, n₂, V₂, H₂, hcp₂, hnp₂, hcov₂, rfl⟩, hc₂⟩
      let n₀ := max (max j n₁) (max j n₂)
      let H0₁' : ℕ → (ℕ → ℝ) → ℝ := fun i U ↦ if i < max j n₁ then H0₁ i U else 0
      let H0₂' : ℕ → (ℕ → ℝ) → ℝ := fun i U ↦ if i < max j n₂ then H0₂ i U else 0
      let Vsum : ℕ → ℝ := fun m ↦ V₁ m + V₂ m
      let Hsum : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun m i U ↦ H₁ m i U + H₂ m i U
      have hle_sig : overlineSigma 𝒮 j (fun T ↦ upperAdd (f T) (g T)) S ≤
          upperAdd ((V0₁ + V0₂ : ℝ) : EReal) (nonnegSeries (fun m ↦ (Vsum m : EReal))) := by
        rw [overlineSigma_def]
        refine sInf_le ⟨V0₁ + V0₂, fun i U ↦ H0₁' i U + H0₂' i U, n₀, Vsum, Hsum,
          (hcp₁.truncate _).add (hcp₂.truncate _), fun m ↦ (hnp₁ m).add (hnp₂ m), ?_, rfl⟩
        intro T hT
        calc
          upperAdd (f T) (g T) ≤
              upperAdd (upperAdd (portfolioVal V0₁ H0₁ j n₁ T : EReal)
                (nonnegSeries (fun m ↦ liminfPortfolio (V₁ m) (H₁ m) j T)))
              (upperAdd (portfolioVal V0₂ H0₂ j n₂ T : EReal)
                (nonnegSeries (fun m ↦ liminfPortfolio (V₂ m) (H₂ m) j T))) :=
            upperAdd_le_upperAdd (hcov₁ T hT) (hcov₂ T hT)
          _ = upperAdd (portfolioVal (V0₁ + V0₂) (fun i U ↦ H0₁' i U + H0₂' i U) j n₀ T : EReal)
                (upperAdd (nonnegSeries (fun m ↦ liminfPortfolio (V₁ m) (H₁ m) j T))
                  (nonnegSeries (fun m ↦ liminfPortfolio (V₂ m) (H₂ m) j T))) := by
            rw [portfolioVal_add, portfolioVal_truncate_max V0₁ H0₁ (le_max_left _ _),
              portfolioVal_truncate_max V0₂ H0₂ (le_max_right _ _), ← upperAdd_coe,
              upperAdd_assoc, upperAdd_assoc]
            congr 1; rw [← upperAdd_assoc, upperAdd_comm (nonnegSeries _), upperAdd_assoc]
          _ ≤ upperAdd (portfolioVal (V0₁ + V0₂) (fun i U ↦ H0₁' i U + H0₂' i U) j n₀ T : EReal)
                (nonnegSeries (fun m ↦ liminfPortfolio (Vsum m) (Hsum m) j T)) := by
            refine upperAdd_le_upperAdd le_rfl ?_
            rw [← nonnegSeries_upperAdd (fun m ↦ liminfPortfolio_nonneg (hnp₁ m) hT)
              (fun m ↦ liminfPortfolio_nonneg (hnp₂ m) hT)]
            refine nonnegSeries_mono fun m ↦ ?_
            rw [upperAdd_eq_add_of_nonneg (liminfPortfolio_nonneg (hnp₁ m) hT)
              (liminfPortfolio_nonneg (hnp₂ m) hT)]
            exact le_liminfPortfolio_add _ _ _ _ j T
      refine hle_sig.trans ?_
      have hv_eq : nonnegSeries (fun m ↦ (Vsum m : EReal)) =
          upperAdd (nonnegSeries (fun m ↦ (V₁ m : EReal)))
            (nonnegSeries (fun m ↦ (V₂ m : EReal))) := by
        simp_rw [Vsum, ← upperAdd_coe]
        exact nonnegSeries_upperAdd (fun m ↦ EReal.coe_nonneg.mpr (hnp₁ m).2.1)
          (fun m ↦ EReal.coe_nonneg.mpr (hnp₂ m).2.1)
      rw [hv_eq, ← upperAdd_coe, upperAdd_assoc]
      have hrearr : upperAdd (V0₁ : EReal) (upperAdd (V0₂ : EReal)
          (upperAdd (nonnegSeries (fun m ↦ (V₁ m : EReal)))
            (nonnegSeries (fun m ↦ (V₂ m : EReal))))) =
          upperAdd (upperAdd (V0₁ : EReal) (nonnegSeries (fun m ↦ (V₁ m : EReal))))
            (upperAdd (V0₂ : EReal) (nonnegSeries (fun m ↦ (V₂ m : EReal)))) := by
        rw [upperAdd_assoc]; congr 1
        rw [← upperAdd_assoc, upperAdd_comm (V0₂ : EReal), upperAdd_assoc]
      rw [hrearr]
      exact (upperAdd_le_upperAdd hc₁.le hc₂.le).trans
        (by rw [upperAdd_coe, EReal.coe_le_coe_iff]; exact hsum)

lemma le_underlineSigma_add (𝒮 : TrajectorySpace) (j : ℕ) (f g : (ℕ → ℝ) → EReal)
    (S : ℕ → ℝ) :
    underlineSigma 𝒮 j f S + underlineSigma 𝒮 j g S ≤
      underlineSigma 𝒮 j (fun T ↦ f T + g T) S := by
  rw [underlineSigma_def, underlineSigma_def, underlineSigma_def]
  have h1 := overlineSigma_upperAdd_le 𝒮 j (fun T ↦ -f T) (fun T ↦ -g T) S
  have hfun : (fun T ↦ -(f T + g T)) = fun T ↦ upperAdd (-f T) (-g T) := by
    ext T; exact neg_add_eq_upperAdd_neg (f T) (g T)
  rw [hfun]
  have hneg := EReal.neg_le_neg_iff.mpr h1
  rwa [neg_upperAdd] at hneg

/-- Conditional a.e. monotonicity of `overlineSigma`: if `f ≤ g` conditionally a.e. at `(S, j)`,
then `σ̄_j f(S) ≤ σ̄_j g(S)`. -/
theorem overlineSigma_mono_of_condAE_le {𝒮 : TrajectorySpace} {j : ℕ} {f g : (ℕ → ℝ) → EReal}
    {S : ℕ → ℝ} (h : HoldsCondAE 𝒮 S j (fun T ↦ f T ≤ g T)) :
    overlineSigma 𝒮 j f S ≤ overlineSigma 𝒮 j g S := by
  let E := {T ∈ condSpace 𝒮 S j | ¬ f T ≤ g T}
  have hnull : overlineI 𝒮 j (fun T ↦ ⊤ * indicatorEReal E T) S = 0 := by
    have hn := isCondNullFn_top_indicator_iff.mpr h
    rwa [isCondNullFn_def,
      condNorm_eq_overlineI_of_nonneg fun T _ ↦ top_mul_indicatorEReal_nonneg E T] at hn
  have hdom : ∀ T ∈ condSpace 𝒮 S j, f T ≤ upperAdd (g T) (⊤ * indicatorEReal E T) := by
    intro T hT
    by_cases hle : f T ≤ g T
    · have hnot : T ∉ E := fun hm ↦ hm.2 hle; simpa [hnot] using hle
    · have hm : T ∈ E := ⟨hT, hle⟩; simp [hm]
  calc
    overlineSigma 𝒮 j f S ≤ overlineSigma 𝒮 j (fun T ↦ upperAdd (g T) (⊤ * indicatorEReal E T)) S :=
      overlineSigma_mono_on_condSpace hdom
    _ ≤ upperAdd (overlineSigma 𝒮 j g S) (overlineSigma 𝒮 j (fun T ↦ ⊤ * indicatorEReal E T) S) :=
      overlineSigma_upperAdd_le 𝒮 j _ _ S
    _ ≤ upperAdd (overlineSigma 𝒮 j g S) (overlineI 𝒮 j (fun T ↦ ⊤ * indicatorEReal E T) S) :=
      upperAdd_le_upperAdd le_rfl (overlineSigma_le_overlineI 𝒮 j _ S)
    _ = overlineSigma 𝒮 j g S := by rw [hnull, upperAdd_zero]

lemma underlineSigma_mono_of_condAE_le {𝒮 : TrajectorySpace} {j : ℕ} {f g : (ℕ → ℝ) → EReal}
    {S : ℕ → ℝ} (h : HoldsCondAE 𝒮 S j (fun T ↦ f T ≤ g T)) :
    underlineSigma 𝒮 j f S ≤ underlineSigma 𝒮 j g S := by
  rw [underlineSigma_def, underlineSigma_def, EReal.neg_le_neg_iff]
  exact overlineSigma_mono_of_condAE_le
    (holdsCondAE_mono (fun _ _ hfg ↦ EReal.neg_le_neg_iff.mpr hfg) h)

/-- Positive homogeneity `σ̄_j (c f)(S) = c σ̄_j f(S)` for strictly positive real scalars
`0 < c`. -/
theorem overlineSigma_smul_of_pos (𝒮 : TrajectorySpace) (j : ℕ) {c : ℝ} (hc : 0 < c)
    (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    overlineSigma 𝒮 j (fun T ↦ (c : EReal) * f T) S = (c : EReal) * overlineSigma 𝒮 j f S := by
  have hscale : ∀ (a : ℝ), 0 < a → ∀ (g : (ℕ → ℝ) → EReal),
      overlineSigma 𝒮 j (fun T ↦ (a : EReal) * g T) S ≤ (a : EReal) * overlineSigma 𝒮 j g S := by
    intro a ha g
    refine le_of_forall_gt fun b hb ↦ ?_
    have hdiv : overlineSigma 𝒮 j g S < b / (a : EReal) := by
      rwa [EReal.lt_div_iff (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a), mul_comm]
    rw [overlineSigma_def, sInf_lt_iff] at hdiv
    rcases hdiv with ⟨d, ⟨V0, H0, n0, V, H, hcp, hnp, hcov, rfl⟩, hd⟩
    have hle : overlineSigma 𝒮 j (fun T ↦ (a : EReal) * g T) S ≤
        (a : EReal) * upperAdd (V0 : EReal) (nonnegSeries (fun m ↦ (V m : EReal))) := by
      rw [overlineSigma_def]
      have hmem : upperAdd ((a * V0 : ℝ) : EReal)
          (nonnegSeries (fun m ↦ ((a * V m : ℝ) : EReal))) ∈
          {e : EReal | ∃ (V0' : ℝ) (H0' : ℕ → (ℕ → ℝ) → ℝ) (n0' : ℕ)
              (V' : ℕ → ℝ) (H' : ℕ → ℕ → (ℕ → ℝ) → ℝ),
            IsCondPortfolio 𝒮 S j H0' ∧
            (∀ m, IsNonnegCondPortfolio 𝒮 S j (V' m) (H' m)) ∧
            (∀ T ∈ condSpace 𝒮 S j,
              (a : EReal) * g T ≤ upperAdd (portfolioVal V0' H0' j n0' T : EReal)
                (nonnegSeries (fun m ↦ liminfPortfolio (V' m) (H' m) j T))) ∧
            e = upperAdd (V0' : EReal) (nonnegSeries (fun m ↦ (V' m : EReal)))} := by
        refine ⟨a * V0, fun i U ↦ a * H0 i U, n0, fun m ↦ a * V m,
          fun m i U ↦ a * H m i U, hcp.smul a, fun m ↦ (hnp m).smul ha.le, ?_, rfl⟩
        intro T hT
        calc
          (a : EReal) * g T ≤ (a : EReal) * upperAdd (portfolioVal V0 H0 j n0 T : EReal)
              (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T)) :=
            mul_le_mul_of_nonneg_left (hcov T hT) (EReal.coe_nonneg.mpr ha.le)
          _ = upperAdd (portfolioVal (a * V0) (fun i U ↦ a * H0 i U) j n0 T : EReal)
              (nonnegSeries (fun m ↦ liminfPortfolio (a * V m) (fun i U ↦ a * H m i U) j T)) := by
            rw [mul_upperAdd_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ha.le) (EReal.coe_ne_top a),
              ← EReal.coe_mul, ← portfolioVal_smul,
              ← nonnegSeries_mul_const ha.le fun m ↦ liminfPortfolio_nonneg (hnp m) hT]
            simp_rw [liminfPortfolio_smul ha.le]
      refine (sInf_le hmem).trans_eq ?_
      rw [mul_upperAdd_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ha.le) (EReal.coe_ne_top a),
        ← EReal.coe_mul, ← nonnegSeries_mul_const ha.le
          fun m ↦ EReal.coe_nonneg.mpr (hnp m).2.1]
      simp_rw [EReal.coe_mul]
    refine hle.trans_lt ?_
    rwa [mul_comm (a : EReal), ← EReal.lt_div_iff (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a)]
  refine le_antisymm (hscale c hc f) ?_
  have hinv := hscale c⁻¹ (inv_pos.mpr hc) (fun T ↦ (c : EReal) * f T)
  have hfun : (fun T ↦ ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * f T)) = f := by
    ext T; rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]
  rw [hfun] at hinv
  calc
    (c : EReal) * overlineSigma 𝒮 j f S ≤
        (c : EReal) * (((c⁻¹ : ℝ) : EReal) * overlineSigma 𝒮 j (fun T ↦ (c : EReal) * f T) S) :=
      mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr hc.le)
    _ = overlineSigma 𝒮 j (fun T ↦ (c : EReal) * f T) S := by
      rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]

/-- Conditional positive homogeneity bound: if `g ≥ 0` is constant on `condSpace 𝒮 S j` with
`g S ≠ ⊤`, then `σ̄_j (g f)(S) ≤ g(S) σ̄_j f(S)`. -/
theorem overlineSigma_mul_const_le {𝒮 : TrajectorySpace} {j : ℕ} {S : ℕ → ℝ}
    {f g : (ℕ → ℝ) → EReal} (hg_const : ∀ T ∈ condSpace 𝒮 S j, g T = g S)
    (hg_nonneg : 0 ≤ g S) (hg_top : g S ≠ ⊤) :
    overlineSigma 𝒮 j (fun T ↦ g T * f T) S ≤ g S * overlineSigma 𝒮 j f S := by
  have hcongr : overlineSigma 𝒮 j (fun T ↦ g T * f T) S =
      overlineSigma 𝒮 j (fun T ↦ g S * f T) S :=
    le_antisymm
      (overlineSigma_mono_on_condSpace fun T hT ↦ by rw [hg_const T hT])
      (overlineSigma_mono_on_condSpace fun T hT ↦ by rw [hg_const T hT])
  rw [hcongr]
  induction hgs : g S with
  | bot => exact absurd (hgs ▸ hg_nonneg) (not_le_of_gt EReal.bot_lt_zero)
  | top => exact absurd hgs hg_top
  | coe c =>
    have hc : 0 ≤ c := EReal.coe_nonneg.mp (hgs ▸ hg_nonneg)
    rcases hc.eq_or_lt with rfl | hc_pos
    · simpa using overlineSigma_zero_le 𝒮 j S
    · exact (overlineSigma_smul_of_pos 𝒮 j hc_pos f S).le

/-- Iterated conditional `overlineI` inequality: for `j ≤ k`, `Ī_j (Ī_k f)(S) ≤ Ī_j f(S)`. -/
theorem overlineI_overlineI_le {𝒮 : TrajectorySpace} {j k : ℕ} (hjk : j ≤ k)
    (f : (ℕ → ℝ) → EReal) {S : ℕ → ℝ} :
    overlineI 𝒮 j (overlineI 𝒮 k f) S ≤ overlineI 𝒮 j f S := by
  rw [overlineI_def (j := j) (f := f)]
  refine le_sInf ?_
  rintro c ⟨V, H, hnp, hcov, rfl⟩
  have hnp_trunc : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m)
      (fun i U ↦ if i < k then H m i U else 0) :=
    fun m ↦ (hnp m).truncate hjk
  have hcov_trunc : ∀ T ∈ condSpace 𝒮 S j,
      overlineI 𝒮 k f T ≤
        nonnegSeries (fun m ↦
          liminfPortfolio (V m) (fun i U ↦ if i < k then H m i U else 0) j T) := by
    intro T hT
    have hnp_k : ∀ m, IsNonnegCondPortfolio 𝒮 T k (portfolioVal (V m) (H m) j k T) (H m) :=
      fun m ↦ (hnp m).shift hjk hT
    have hcov_k : ∀ U ∈ condSpace 𝒮 T k,
        f U ≤ nonnegSeries (fun m ↦
          liminfPortfolio (portfolioVal (V m) (H m) j k T) (H m) k U) := by
      intro U hU
      have hU_S : U ∈ condSpace 𝒮 S j :=
        (condSpace_mono hjk).trans_eq (condSpace_eq_of_mem hT) hU
      refine (hcov U hU_S).trans_eq ?_
      congr 1; ext m
      have hval : portfolioVal (V m) (H m) j k U = portfolioVal (V m) (H m) j k T :=
        portfolioVal_congr_on_condSpace (hnp m).1 (V m) hU_S hT hU.2
      rw [liminfPortfolio_shift (V m) (H m) hjk U, hval]
    refine (overlineI_le_of_cover hnp_k hcov_k).trans_eq ?_
    congr 1; ext m; exact (liminfPortfolio_eq_of_truncate (V m) (H m) hjk T).symm
  exact overlineI_le_of_cover hnp_trunc hcov_trunc

lemma overlineI0_overlineI_le (𝒮 : TrajectorySpace) (k : ℕ) (f : (ℕ → ℝ) → EReal) :
    overlineI0 𝒮 (overlineI 𝒮 k f) ≤ overlineI0 𝒮 f :=
  overlineI_overlineI_le (Nat.zero_le k) f

lemma isNullFn_overlineI_of_isNullFn {𝒮 : TrajectorySpace} {f : (ℕ → ℝ) → EReal}
    (hf : ∀ T ∈ 𝒮, 0 ≤ f T) (hnull : IsNullFn 𝒮 f) (k : ℕ) :
    IsNullFn 𝒮 (overlineI 𝒮 k f) := by
  rw [isNullFn_def, norm0_def, condNorm_eq_overlineI_of_nonneg fun T _ ↦ overlineI_nonneg 𝒮 k f T]
  refine le_antisymm ?_ (overlineI_nonneg 𝒮 0 _ _)
  refine (overlineI0_overlineI_le 𝒮 k f).trans_eq ?_
  rw [← hnull, norm0_def, condNorm_eq_overlineI_of_nonneg (by simpa using hf)]; rfl

lemma holdsAE_isCondNullSet_of_isNullSet {𝒮 : TrajectorySpace} {E : Set (ℕ → ℝ)}
    (hE : IsNullSet 𝒮 E) (j : ℕ) :
    HoldsAE 𝒮 (fun S ↦ IsCondNullSet 𝒮 S j E) := by
  have hfn : IsNullFn 𝒮 (overlineI 𝒮 j (indicatorEReal E)) := by
    refine isNullFn_overlineI_of_isNullFn (fun T _ ↦ indicatorEReal_nonneg E T) ?_ j
    rwa [isNullFn_def]
  rw [isNullFn_iff_ae_eq_zero] at hfn
  exact holdsAE_mono (fun S _ h0 ↦ by rwa [isCondNullSet_def, condNorm_indicatorEReal]) hfn

/-- Global a.e. monotonicity of `overlineSigma`: if `f ≤ g` globally a.e. on `𝒮`, then
`σ̄_j f ≤ σ̄_j g` globally a.e. on `𝒮` for every `j`. -/
theorem overlineSigma_mono_of_ae_le {𝒮 : TrajectorySpace} (j : ℕ) {f g : (ℕ → ℝ) → EReal}
    (h : HoldsAE 𝒮 (fun S ↦ f S ≤ g S)) :
    HoldsAE 𝒮 (fun S ↦ overlineSigma 𝒮 j f S ≤ overlineSigma 𝒮 j g S) := by
  refine holdsAE_mono (fun S _ hcond ↦ overlineSigma_mono_of_condAE_le ?_)
    (holdsAE_isCondNullSet_of_isNullSet h j)
  refine isCondNullSet_subset ?_ hcond
  rintro T ⟨⟨hTS, hnle⟩, _⟩
  exact ⟨hTS.1, hnle⟩

lemma underlineSigma_mono_of_ae_le {𝒮 : TrajectorySpace} (j : ℕ) {f g : (ℕ → ℝ) → EReal}
    (h : HoldsAE 𝒮 (fun S ↦ f S ≤ g S)) :
    HoldsAE 𝒮 (fun S ↦ underlineSigma 𝒮 j f S ≤ underlineSigma 𝒮 j g S) := by
  have hneg : HoldsAE 𝒮 (fun S ↦ -g S ≤ -f S) :=
    holdsAE_mono (fun _ _ hfg ↦ EReal.neg_le_neg_iff.mpr hfg) h
  refine holdsAE_mono (fun _ _ hle ↦ ?_) (overlineSigma_mono_of_ae_le j hneg)
  rw [underlineSigma_def, underlineSigma_def]
  exact EReal.neg_le_neg_iff.mpr hle

end PaperLib.ProbabilityTheory.Superhedging
