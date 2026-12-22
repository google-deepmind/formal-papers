module

public import Mathlib.Data.Finset.Sups
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Ahlswede–Daykin Theorem, Holley's Criterion, and Lattice FKG Inequalities

Positive-correlation and stochastic-monotonicity inequalities for nonnegative weights and
finite-volume Gibbs probability measures on distributive lattices.

## Main declarations
- `ProbabilityTheory.SatisfiesFourFunctions`, `ProbabilityTheory.setSup`,
  `ProbabilityTheory.setInf`, `ProbabilityTheory.HolleyDominates`,
  `ProbabilityTheory.IsLogSupermodular`, `ProbabilityTheory.boolSquarePosWeight`,
  `ProbabilityTheory.boolSquareNegWeight`.
- `ProbabilityTheory.ahlswede_daykin_finset`, `ProbabilityTheory.ahlswede_daykin_set`,
  `ProbabilityTheory.holley_sum_isUpperSet`, `ProbabilityTheory.holley_sum_monotone`.
- `ProbabilityTheory.fkg_sum_monotone`, `ProbabilityTheory.fkg_sum_isSublattice`,
  `ProbabilityTheory.latticeGibbsMeasure`, `ProbabilityTheory.fkg_integral_latticeGibbsMeasure`,
  `ProbabilityTheory.fkg_latticeGibbsMeasure_real_inter_isUpperSet`.

## References

* Shaojie Tang, *Stochastic Submodular Probing with State-Dependent Costs*, arXiv:1909.01795
  (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Finset MeasureTheory
open scoped ENNReal FinsetFamily

private lemma sum_filter_eq_sum_indicator {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] (g : α → ℝ) : (∑ x with x ∈ S, g x) = ∑ x, S.indicator g x := by
  rw [← sum_indicator_subset _ (filter_subset (· ∈ S) univ)]
  exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]

private lemma sum_toFinset_eq_sum_indicator {α : Type*} [Fintype α] (S : Set α) [Fintype S]
    (g : α → ℝ) : (∑ x ∈ S.toFinset, g x) = ∑ x, S.indicator g x := by
  rw [← sum_indicator_subset _ S.toFinset.subset_univ]
  exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]

private lemma monotone_indicator_one_of_isUpperSet {L : Type*} [Preorder L] {U : Set L}
    (hU : IsUpperSet U) : Monotone (U.indicator (1 : L → ℝ)) := fun x y hxy ↦ by
  by_cases hx : x ∈ U
  · simp [hx, hU hxy hx]
  · by_cases hy : y ∈ U <;> simp [hx, hy]

/-- Four functions $f_1, f_2, f_3, f_4 : L \to \mathbb{R}$ on a lattice $L$ satisfy the
four-functions hypothesis if each is nonnegative and
$f_1(x) f_2(y) \le f_3(x \sqcup y) f_4(x \sqcap y)$ for all $x, y \in L$. -/
def SatisfiesFourFunctions {L : Type*} [Lattice L] (f₁ f₂ f₃ f₄ : L → ℝ) : Prop :=
  (∀ x, 0 ≤ f₁ x) ∧ (∀ x, 0 ≤ f₂ x) ∧ (∀ x, 0 ≤ f₃ x) ∧ (∀ x, 0 ≤ f₄ x) ∧
    ∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)

/-- Definitional unfolding of `SatisfiesFourFunctions`. -/
theorem satisfiesFourFunctions_def {L : Type*} [Lattice L] (f₁ f₂ f₃ f₄ : L → ℝ) :
    SatisfiesFourFunctions f₁ f₂ f₃ f₄ = ((∀ x, 0 ≤ f₁ x) ∧ (∀ x, 0 ≤ f₂ x) ∧
      (∀ x, 0 ≤ f₃ x) ∧ (∀ x, 0 ≤ f₄ x) ∧ ∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)) := rfl

/-- Characterization of `SatisfiesFourFunctions f₁ f₂ f₃ f₄` by nonnegativity and the
four-functions inequality. -/
@[simp, grind =] theorem satisfiesFourFunctions_iff {L : Type*} [Lattice L] {f₁ f₂ f₃ f₄ : L → ℝ} :
    SatisfiesFourFunctions f₁ f₂ f₃ f₄ ↔ (∀ x, 0 ≤ f₁ x) ∧ (∀ x, 0 ≤ f₂ x) ∧
      (∀ x, 0 ≤ f₃ x) ∧ (∀ x, 0 ≤ f₄ x) ∧ ∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y) := Iff.rfl

/-- Pointwise join $A \vee B = \{x \sqcup y \mid x \in A,\, y \in B\}$ of two subsets. -/
def setSup {L : Type*} [Max L] (A B : Set L) : Set L := Set.image2 (· ⊔ ·) A B

/-- Definitional unfolding of the pointwise subset join `setSup`. -/
theorem setSup_def {L : Type*} [Max L] (A B : Set L) : setSup A B = Set.image2 (· ⊔ ·) A B := rfl

/-- Membership criterion for the pointwise subset join `setSup A B`. -/
@[simp, grind =] theorem mem_setSup {L : Type*} [Max L] {A B : Set L} {z : L} :
    z ∈ setSup A B ↔ ∃ x ∈ A, ∃ y ∈ B, x ⊔ y = z := Set.mem_image2

/-- The pointwise join of the empty set on the left with any set $B$ is empty. -/
@[simp, grind =] theorem setSup_empty_left {L : Type*} [Max L] (B : Set L) :
    setSup (∅ : Set L) B = ∅ := Set.image2_empty_left

/-- The pointwise join of any set $A$ with the empty set on the right is empty. -/
@[simp, grind =] theorem setSup_empty_right {L : Type*} [Max L] (A : Set L) :
    setSup A (∅ : Set L) = ∅ := Set.image2_empty_right

/-- On a join-semilattice, the pointwise join of `Set.univ` with itself is `Set.univ`. -/
@[simp, grind =] theorem setSup_univ_self {L : Type*} [SemilatticeSup L] :
    setSup (Set.univ : Set L) Set.univ = Set.univ :=
  Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, trivial, x, trivial, sup_idem x⟩⟩

/-- Pointwise meet $A \wedge B = \{x \sqcap y \mid x \in A,\, y \in B\}$ of two subsets. -/
def setInf {L : Type*} [Min L] (A B : Set L) : Set L := Set.image2 (· ⊓ ·) A B

/-- Definitional unfolding of the pointwise subset meet `setInf`. -/
theorem setInf_def {L : Type*} [Min L] (A B : Set L) : setInf A B = Set.image2 (· ⊓ ·) A B := rfl

/-- Membership criterion for the pointwise subset meet `setInf A B`. -/
@[simp, grind =] theorem mem_setInf {L : Type*} [Min L] {A B : Set L} {z : L} :
    z ∈ setInf A B ↔ ∃ x ∈ A, ∃ y ∈ B, x ⊓ y = z := Set.mem_image2

/-- The pointwise meet of the empty set on the left with any set $B$ is empty. -/
@[simp, grind =] theorem setInf_empty_left {L : Type*} [Min L] (B : Set L) :
    setInf (∅ : Set L) B = ∅ := Set.image2_empty_left

/-- The pointwise meet of any set $A$ with the empty set on the right is empty. -/
@[simp, grind =] theorem setInf_empty_right {L : Type*} [Min L] (A : Set L) :
    setInf A (∅ : Set L) = ∅ := Set.image2_empty_right

/-- On a meet-semilattice, the pointwise meet of `Set.univ` with itself is `Set.univ`. -/
@[simp, grind =] theorem setInf_univ_self {L : Type*} [SemilatticeInf L] :
    setInf (Set.univ : Set L) Set.univ = Set.univ :=
  Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, trivial, x, trivial, inf_idem x⟩⟩

/-- Weights $\mu, \nu : L \to \mathbb{R}$ on a lattice $L$ satisfy Holley's domination hypothesis
($\mu \preceq_{\mathrm{H}} \nu$) if $\mu, \nu \ge 0$ and
$\mu(x) \nu(y) \le \nu(x \sqcup y) \mu(x \sqcap y)$ for all $x, y \in L$. -/
def HolleyDominates {L : Type*} [Lattice L] (μ ν : L → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∀ x, 0 ≤ ν x) ∧ ∀ x y, μ x * ν y ≤ ν (x ⊔ y) * μ (x ⊓ y)

/-- Definitional unfolding of `HolleyDominates`. -/
theorem holleyDominates_def {L : Type*} [Lattice L] (μ ν : L → ℝ) :
    HolleyDominates μ ν = ((∀ x, 0 ≤ μ x) ∧ (∀ x, 0 ≤ ν x) ∧
      ∀ x y, μ x * ν y ≤ ν (x ⊔ y) * μ (x ⊓ y)) := rfl

/-- Characterization of `HolleyDominates μ ν` by nonnegativity and Holley's lattice inequality. -/
@[simp, grind =] theorem holleyDominates_iff {L : Type*} [Lattice L] {μ ν : L → ℝ} :
    HolleyDominates μ ν ↔ (∀ x, 0 ≤ μ x) ∧ (∀ x, 0 ≤ ν x) ∧
      ∀ x y, μ x * ν y ≤ ν (x ⊔ y) * μ (x ⊓ y) := Iff.rfl

/-- A weight $\mu : L \to \mathbb{R}$ on a lattice $L$ is log-supermodular if $\mu \ge 0$ and
$\mu(x) \mu(y) \le \mu(x \sqcup y) \mu(x \sqcap y)$ for all $x, y \in L$. -/
def IsLogSupermodular {L : Type*} [Lattice L] (μ : L → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∀ x y, μ x * μ y ≤ μ (x ⊔ y) * μ (x ⊓ y)

/-- Definitional unfolding of `IsLogSupermodular`. -/
theorem isLogSupermodular_def {L : Type*} [Lattice L] (μ : L → ℝ) :
    IsLogSupermodular μ = ((∀ x, 0 ≤ μ x) ∧ ∀ x y, μ x * μ y ≤ μ (x ⊔ y) * μ (x ⊓ y)) := rfl

/-- Characterization of `IsLogSupermodular μ` by nonnegativity and the FKG lattice inequality. -/
@[simp, grind =] theorem isLogSupermodular_iff {L : Type*} [Lattice L] {μ : L → ℝ} :
    IsLogSupermodular μ ↔ (∀ x, 0 ≤ μ x) ∧ ∀ x y, μ x * μ y ≤ μ (x ⊔ y) * μ (x ⊓ y) := Iff.rfl

/-- A weight $\mu$ is log-supermodular if and only if $\mu$ Holley-dominates itself. -/
theorem isLogSupermodular_iff_holleyDominates {L : Type*} [Lattice L] {μ : L → ℝ} :
    IsLogSupermodular μ ↔ HolleyDominates μ μ := by simp

/-- A weight $\mu$ is log-supermodular iff $(\mu, \mu, \mu, \mu)$ satisfies the four-functions
hypothesis. -/
theorem isLogSupermodular_iff_satisfiesFourFunctions {L : Type*} [Lattice L] {μ : L → ℝ} :
    IsLogSupermodular μ ↔ SatisfiesFourFunctions μ μ μ μ := by simp

/-- Every nonnegative real-valued function on a linearly ordered type is log-supermodular. -/
theorem isLogSupermodular_of_linearOrder {L : Type*} [LinearOrder L] {μ : L → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) : IsLogSupermodular μ :=
  ⟨hμ, fun x y ↦ by
    rcases le_total x y with hxy | hyx
    · rw [sup_eq_right.mpr hxy, inf_eq_left.mpr hxy, mul_comm]
    · rw [sup_eq_left.mpr hyx, inf_eq_right.mpr hyx]⟩

/-- Every nonnegative constant function on a lattice is log-supermodular. -/
theorem isLogSupermodular_const {L : Type*} [Lattice L] {c : ℝ} (hc : 0 ≤ c) :
    IsLogSupermodular (fun _ : L ↦ c) := ⟨fun _ ↦ hc, fun _ _ ↦ le_rfl⟩

/-- Holley domination is closed under pointwise multiplication of weights. -/
theorem HolleyDominates.mul {L : Type*} [Lattice L] {μ₁ ν₁ μ₂ ν₂ : L → ℝ}
    (h₁ : HolleyDominates μ₁ ν₁) (h₂ : HolleyDominates μ₂ ν₂) :
    HolleyDominates (fun x ↦ μ₁ x * μ₂ x) (fun x ↦ ν₁ x * ν₂ x) := by
  rcases h₁ with ⟨hμ₁, hν₁, hle₁⟩; rcases h₂ with ⟨hμ₂, hν₂, hle₂⟩
  refine ⟨fun x ↦ mul_nonneg (hμ₁ x) (hμ₂ x), fun x ↦ mul_nonneg (hν₁ x) (hν₂ x), fun x y ↦ ?_⟩
  calc (μ₁ x * μ₂ x) * (ν₁ y * ν₂ y) = (μ₁ x * ν₁ y) * (μ₂ x * ν₂ y) := by ring
    _ ≤ (ν₁ (x ⊔ y) * μ₁ (x ⊓ y)) * (ν₂ (x ⊔ y) * μ₂ (x ⊓ y)) :=
        mul_le_mul (hle₁ x y) (hle₂ x y) (mul_nonneg (hμ₂ x) (hν₂ y)) (mul_nonneg (hν₁ _) (hμ₁ _))
    _ = (ν₁ (x ⊔ y) * ν₂ (x ⊔ y)) * (μ₁ (x ⊓ y) * μ₂ (x ⊓ y)) := by ring

/-- Log-supermodularity is closed under pointwise multiplication of weights. -/
theorem IsLogSupermodular.mul {L : Type*} [Lattice L] {μ ν : L → ℝ}
    (hμ : IsLogSupermodular μ) (hν : IsLogSupermodular ν) :
    IsLogSupermodular (fun x ↦ μ x * ν x) := by
  rw [isLogSupermodular_iff_holleyDominates] at hμ hν ⊢; exact hμ.mul hν

/-- Precomposition with an order isomorphism preserves and reflects `SatisfiesFourFunctions`. -/
theorem satisfiesFourFunctions_comp_orderIso_iff {L L' : Type*} [Lattice L] [Lattice L']
    (φ : L' ≃o L) {f₁ f₂ f₃ f₄ : L → ℝ} :
    SatisfiesFourFunctions (f₁ ∘ φ) (f₂ ∘ φ) (f₃ ∘ φ) (f₄ ∘ φ) ↔
      SatisfiesFourFunctions f₁ f₂ f₃ f₄ :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, hle⟩ ↦ ⟨fun x ↦ by simpa using h₁ (φ.symm x),
      fun x ↦ by simpa using h₂ (φ.symm x), fun x ↦ by simpa using h₃ (φ.symm x),
      fun x ↦ by simpa using h₄ (φ.symm x),
      fun x y ↦ by simpa [Function.comp_apply, map_sup, map_inf] using hle (φ.symm x) (φ.symm y)⟩,
    fun ⟨h₁, h₂, h₃, h₄, hle⟩ ↦ ⟨fun x ↦ h₁ (φ x), fun x ↦ h₂ (φ x), fun x ↦ h₃ (φ x),
      fun x ↦ h₄ (φ x),
      fun x y ↦ by simpa [Function.comp_apply, map_sup, map_inf] using hle (φ x) (φ y)⟩⟩

/-- Precomposition with an order isomorphism preserves and reflects `HolleyDominates`. -/
theorem holleyDominates_comp_orderIso_iff {L L' : Type*} [Lattice L] [Lattice L']
    (φ : L' ≃o L) {μ ν : L → ℝ} : HolleyDominates (μ ∘ φ) (ν ∘ φ) ↔ HolleyDominates μ ν := by
  have h := satisfiesFourFunctions_comp_orderIso_iff φ (f₁ := μ) (f₂ := ν) (f₃ := ν) (f₄ := μ)
  simp only [satisfiesFourFunctions_iff, holleyDominates_iff] at h ⊢; tauto

/-- Precomposition with an order isomorphism preserves and reflects `IsLogSupermodular`. -/
theorem isLogSupermodular_comp_orderIso_iff {L L' : Type*} [Lattice L] [Lattice L']
    (φ : L' ≃o L) {μ : L → ℝ} : IsLogSupermodular (μ ∘ φ) ↔ IsLogSupermodular μ := by
  rw [isLogSupermodular_iff_holleyDominates, isLogSupermodular_iff_holleyDominates,
    holleyDominates_comp_orderIso_iff]

/-- Restricting a log-supermodular weight to a sublattice $S \subseteq L$ via `Set.indicator`
preserves log-supermodularity. -/
theorem IsLogSupermodular.indicator {L : Type*} [Lattice L] {μ : L → ℝ}
    (hμ : IsLogSupermodular μ) {S : Set L} (hS : IsSublattice S) :
    IsLogSupermodular (S.indicator μ) := by
  rcases hμ with ⟨hμ₀, hle⟩
  refine ⟨fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hμ₀ _) x, fun x y ↦ ?_⟩
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (hS.supClosed hx hy), Set.indicator_of_mem (hS.infClosed hx hy)]
      exact hle x y
    · simp only [Set.indicator_of_notMem hy, mul_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hμ₀ _) _)
        (Set.indicator_nonneg (fun _ _ ↦ hμ₀ _) _)
  · simp only [Set.indicator_of_notMem hx, zero_mul]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hμ₀ _) _)
      (Set.indicator_nonneg (fun _ _ ↦ hμ₀ _) _)

/-- Multiplying a log-supermodular weight by the `{0, 1}`-indicator of a sublattice $S \subseteq L$
preserves log-supermodularity. -/
theorem IsLogSupermodular.mul_indicator_one {L : Type*} [Lattice L] {μ : L → ℝ}
    (hμ : IsLogSupermodular μ) {S : Set L} (hS : IsSublattice S) :
    IsLogSupermodular (fun x ↦ μ x * S.indicator 1 x) := by
  have heq : (fun x ↦ μ x * S.indicator 1 x) = S.indicator μ := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  exact heq ▸ hμ.indicator hS

/-- If $\mu \preceq_{\mathrm{H}} \nu$ and $U \subseteq L$ is an upper set, then
$(\mu \cdot \mathbf{1}_U, \nu, \nu \cdot \mathbf{1}_U, \mu)$ satisfies `SatisfiesFourFunctions`. -/
theorem HolleyDominates.satisfiesFourFunctions_indicator_isUpperSet {L : Type*} [Lattice L]
    {μ ν : L → ℝ} (hμν : HolleyDominates μ ν) {U : Set L} (hU : IsUpperSet U) :
    SatisfiesFourFunctions (U.indicator μ) ν (U.indicator ν) μ := by
  rcases hμν with ⟨hμ, hν, hle⟩
  refine ⟨fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hμ _) x, hν,
    fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hν _) x, hμ, fun x y ↦ ?_⟩
  by_cases hx : x ∈ U
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hU le_sup_left hx)]; exact hle x y
  · simp only [Set.indicator_of_notMem hx, zero_mul]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hν _) _) (hμ _)

/-- Ferromagnetic positive witness weight $w_+(a, b) = \exp(\mathbf{1}_a \mathbf{1}_b)$ on
`Bool × Bool`. -/
noncomputable def boolSquarePosWeight (p : Bool × Bool) : ℝ :=
  Real.exp ((if p.1 then 1 else 0) * (if p.2 then 1 else 0))

/-- Definitional unfolding of `boolSquarePosWeight`. -/
theorem boolSquarePosWeight_def (p : Bool × Bool) :
    boolSquarePosWeight p = Real.exp ((if p.1 then 1 else 0) * (if p.2 then 1 else 0)) := rfl

/-- Coordinate evaluation of `boolSquarePosWeight` on a pair `(a, b) : Bool × Bool`. -/
@[simp, grind =] theorem boolSquarePosWeight_apply (a b : Bool) :
    boolSquarePosWeight (a, b) = Real.exp ((if a then 1 else 0) * (if b then 1 else 0)) := rfl

/-- `boolSquarePosWeight` is strictly positive on `Bool × Bool`. -/
theorem boolSquarePosWeight_pos (p : Bool × Bool) : 0 < boolSquarePosWeight p := Real.exp_pos _

/-- `boolSquarePosWeight` is non-constant on `Bool × Bool` ($1 = w_+(0, 0) < w_+(1, 1) = e$). -/
theorem boolSquarePosWeight_nonconstant :
    boolSquarePosWeight (false, false) ≠ boolSquarePosWeight (true, true) := by
  simpa [boolSquarePosWeight] using (Real.one_lt_exp_iff.mpr zero_lt_one).ne

/-- `boolSquarePosWeight` is log-supermodular on `Bool × Bool`. -/
theorem isLogSupermodular_boolSquarePosWeight : IsLogSupermodular boolSquarePosWeight := by
  refine ⟨fun p ↦ (boolSquarePosWeight_pos p).le, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ ?_⟩
  simp only [boolSquarePosWeight_apply, Prod.mk_sup_mk, Prod.mk_inf_mk, ← Real.exp_add,
    Real.exp_le_exp]
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> norm_num

/-- Antiferromagnetic negative witness $w_-(a, b) = \mathbf{1}_{a \ne b}$ on `Bool × Bool`. -/
def boolSquareNegWeight (p : Bool × Bool) : ℝ := if p.1 ≠ p.2 then 1 else 0

/-- Definitional unfolding of `boolSquareNegWeight`. -/
theorem boolSquareNegWeight_def (p : Bool × Bool) :
    boolSquareNegWeight p = if p.1 ≠ p.2 then 1 else 0 := rfl

/-- Coordinate evaluation of `boolSquareNegWeight` on a pair `(a, b) : Bool × Bool`. -/
@[simp, grind =] theorem boolSquareNegWeight_apply (a b : Bool) :
    boolSquareNegWeight (a, b) = if a ≠ b then 1 else 0 := rfl

/-- `boolSquareNegWeight` violates log-supermodularity on `Bool × Bool`. -/
theorem not_isLogSupermodular_boolSquareNegWeight : ¬ IsLogSupermodular boolSquareNegWeight := by
  rintro ⟨_, h⟩; have h1 := h (true, false) (false, true); norm_num [boolSquareNegWeight] at h1

/-- Nontrivial positive witness for `IsLogSupermodular` on `Bool × Bool`. -/
theorem exists_nontrivial_isLogSupermodular :
    ∃ (L : Type) (_ : DistribLattice L) (_ : Fintype L) (_ : Nontrivial L) (μ : L → ℝ),
      (∀ x, 0 < μ x) ∧ (∃ x y, μ x ≠ μ y) ∧ IsLogSupermodular μ :=
  ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, boolSquarePosWeight,
    boolSquarePosWeight_pos, ⟨(false, false), (true, true), boolSquarePosWeight_nonconstant⟩,
    isLogSupermodular_boolSquarePosWeight⟩

/-- Nontrivial negative witness for `IsLogSupermodular` on `Bool × Bool`. -/
theorem exists_nontrivial_not_isLogSupermodular :
    ∃ (L : Type) (_ : DistribLattice L) (_ : Fintype L) (_ : Nontrivial L) (μ : L → ℝ),
      (∀ x, 0 ≤ μ x) ∧ ¬ IsLogSupermodular μ :=
  ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, boolSquareNegWeight,
    fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> norm_num [boolSquareNegWeight],
    not_isLogSupermodular_boolSquareNegWeight⟩

/-- Nontrivial positive witness for `SatisfiesFourFunctions` on `Bool × Bool`. -/
theorem exists_nontrivial_satisfiesFourFunctions :
    ∃ (L : Type) (_ : DistribLattice L) (_ : Fintype L) (_ : Nontrivial L) (f₁ f₂ f₃ f₄ : L → ℝ),
      (∃ x y, f₁ x ≠ f₁ y) ∧ SatisfiesFourFunctions f₁ f₂ f₃ f₄ :=
  ⟨Bool × Bool, inferInstance, inferInstance, inferInstance,
    boolSquarePosWeight, boolSquarePosWeight, boolSquarePosWeight, boolSquarePosWeight,
    ⟨(false, false), (true, true), boolSquarePosWeight_nonconstant⟩,
    isLogSupermodular_iff_satisfiesFourFunctions.mp isLogSupermodular_boolSquarePosWeight⟩

/-- Nontrivial negative witness for `SatisfiesFourFunctions` on `Bool × Bool`. -/
theorem exists_nontrivial_not_satisfiesFourFunctions :
    ∃ (L : Type) (_ : DistribLattice L) (_ : Fintype L) (_ : Nontrivial L) (f₁ f₂ f₃ f₄ : L → ℝ),
      (∀ x, 0 ≤ f₁ x ∧ 0 ≤ f₂ x ∧ 0 ≤ f₃ x ∧ 0 ≤ f₄ x) ∧
        ¬ SatisfiesFourFunctions f₁ f₂ f₃ f₄ :=
  ⟨Bool × Bool, inferInstance, inferInstance, inferInstance,
    boolSquareNegWeight, boolSquareNegWeight, boolSquareNegWeight, boolSquareNegWeight,
    fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> norm_num [boolSquareNegWeight],
    fun h ↦ not_isLogSupermodular_boolSquareNegWeight
      (isLogSupermodular_iff_satisfiesFourFunctions.mpr h)⟩

/-- Nontrivial positive witness for `HolleyDominates` between distinct weights on `Bool × Bool`. -/
theorem exists_nontrivial_holleyDominates :
    ∃ (L : Type) (_ : DistribLattice L) (_ : Fintype L) (_ : Nontrivial L) (μ ν : L → ℝ),
      μ ≠ ν ∧ HolleyDominates μ ν := by
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, fun _ ↦ 1, boolSquarePosWeight,
    fun h ↦ boolSquarePosWeight_nonconstant ((congr_fun h (false, false)).symm.trans
      (congr_fun h (true, true))), fun _ ↦ zero_le_one, fun p ↦ (boolSquarePosWeight_pos p).le,
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ ?_⟩
  simp only [one_mul, mul_one, boolSquarePosWeight_apply, Prod.mk_sup_mk, Real.exp_le_exp]
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> norm_num

/-- Nontrivial negative witness for `HolleyDominates` on `Bool × Bool`. -/
theorem exists_nontrivial_not_holleyDominates :
    ∃ (L : Type) (_ : DistribLattice L) (_ : Fintype L) (_ : Nontrivial L) (μ ν : L → ℝ),
      (∀ x, 0 ≤ μ x ∧ 0 ≤ ν x) ∧ ¬ HolleyDominates μ ν :=
  ⟨Bool × Bool, inferInstance, inferInstance, inferInstance,
    boolSquareNegWeight, boolSquareNegWeight,
    fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> norm_num [boolSquareNegWeight],
    fun h ↦ not_isLogSupermodular_boolSquareNegWeight (isLogSupermodular_iff_holleyDominates.mpr h)⟩

/-- **Ahlswede–Daykin four-functions theorem** (`Finset` form) on a distributive lattice $L$. -/
theorem ahlswede_daykin_finset {L : Type*} [DistribLattice L] [DecidableEq L]
    {f₁ f₂ f₃ f₄ : L → ℝ} (hf : SatisfiesFourFunctions f₁ f₂ f₃ f₄) (A B : Finset L) :
    (∑ x ∈ A, f₁ x) * (∑ y ∈ B, f₂ y) ≤ (∑ z ∈ A ⊻ B, f₃ z) * (∑ w ∈ A ⊼ B, f₄ w) := by
  rcases hf with ⟨h₁, h₂, h₃, h₄, h⟩; rw [mul_comm (∑ z ∈ A ⊻ B, f₃ z)]
  exact four_functions_theorem f₁ f₂ f₄ f₃ h₁ h₂ h₄ h₃
    (fun x y ↦ (h x y).trans_eq (mul_comm _ _)) A B

/-- **Ahlswede–Daykin four-functions theorem** (`Set` form) on a finite distributive lattice $L$:
$(\sum_{x \in A} f_1(x)) (\sum_{y \in B} f_2(y)) \le
(\sum_{z \in A \vee B} f_3(z)) (\sum_{w \in A \wedge B} f_4(w))$. -/
theorem ahlswede_daykin_set {L : Type*} [Fintype L] [DistribLattice L]
    {f₁ f₂ f₃ f₄ : L → ℝ} (hf : SatisfiesFourFunctions f₁ f₂ f₃ f₄) (A B : Set L) :
    (∑ x, A.indicator f₁ x) * (∑ y, B.indicator f₂ y) ≤
      (∑ z, (setSup A B).indicator f₃ z) * (∑ w, (setInf A B).indicator f₄ w) := by
  classical
  have hsup : (setSup A B).toFinset = A.toFinset ⊻ B.toFinset := by
    ext z; simp [Set.mem_toFinset, mem_setSup, Finset.mem_sups]
  have hinf : (setInf A B).toFinset = A.toFinset ⊼ B.toFinset := by
    ext w; simp [Set.mem_toFinset, mem_setInf, Finset.mem_infs]
  rw [← sum_toFinset_eq_sum_indicator A, ← sum_toFinset_eq_sum_indicator B,
    ← sum_toFinset_eq_sum_indicator (setSup A B), ← sum_toFinset_eq_sum_indicator (setInf A B),
    hsup, hinf]
  exact ahlswede_daykin_finset hf A.toFinset B.toFinset

/-- **Holley's inequality for upper sets**: if $\mu \preceq_{\mathrm{H}} \nu$ on a finite
distributive lattice $L$ and $U \subseteq L$ is an upper set, then
$(\sum_{y \in L} \nu(y)) (\sum_{x \in U} \mu(x)) \le
(\sum_{x \in L} \mu(x)) (\sum_{y \in U} \nu(y))$. -/
theorem holley_sum_isUpperSet {L : Type*} [Fintype L] [DistribLattice L]
    {μ ν : L → ℝ} (hμν : HolleyDominates μ ν) {U : Set L} (hU : IsUpperSet U) :
    (∑ y, ν y) * (∑ x, U.indicator μ x) ≤ (∑ x, μ x) * (∑ y, U.indicator ν y) := by
  rcases hμν.satisfiesFourFunctions_indicator_isUpperSet hU with ⟨h₁, h₂, h₃, h₄, h⟩
  simpa only [mul_comm (∑ y, ν y)] using four_functions_theorem_univ (U.indicator μ) ν μ
    (U.indicator ν) h₁ h₂ h₄ h₃ (fun x y ↦ (h x y).trans_eq (mul_comm _ _))

/-- `Finset.filter` form of Holley's inequality for a decidable upper set $U \subseteq L$. -/
theorem holley_sum_filter_isUpperSet {L : Type*} [Fintype L] [DistribLattice L]
    {μ ν : L → ℝ} (hμν : HolleyDominates μ ν) {U : Set L} [DecidablePred (· ∈ U)]
    (hU : IsUpperSet U) :
    (∑ y, ν y) * (∑ x with x ∈ U, μ x) ≤ (∑ x, μ x) * (∑ y with y ∈ U, ν y) := by
  rw [sum_filter_eq_sum_indicator, sum_filter_eq_sum_indicator]; exact holley_sum_isUpperSet hμν hU

/-- `Set.toFinset` form of Holley's inequality for an upper set $U \subseteq L$. -/
theorem holley_sum_toFinset_isUpperSet {L : Type*} [Fintype L] [DistribLattice L]
    {μ ν : L → ℝ} (hμν : HolleyDominates μ ν) {U : Set L} [Fintype U] (hU : IsUpperSet U) :
    (∑ y, ν y) * (∑ x ∈ U.toFinset, μ x) ≤ (∑ x, μ x) * (∑ y ∈ U.toFinset, ν y) := by
  rw [sum_toFinset_eq_sum_indicator, sum_toFinset_eq_sum_indicator]
  exact holley_sum_isUpperSet hμν hU

/-- **Holley's stochastic domination criterion** for arbitrary (possibly signed) monotone
observables $f : L \to \mathbb{R}$ on a finite distributive lattice $L$. -/
theorem holley_sum_monotone {L : Type*} [Fintype L] [DistribLattice L]
    {μ ν : L → ℝ} (hμν : HolleyDominates μ ν) {f : L → ℝ} (hf : Monotone f) :
    (∑ y, ν y) * (∑ x, μ x * f x) ≤ (∑ x, μ x) * (∑ y, ν y * f y) := by
  by_cases hL : Nonempty L
  · set m : ℝ := univ.inf' univ_nonempty f
    set g : L → ℝ := fun x ↦ f x - m
    have hg₀ : ∀ x, 0 ≤ g x := fun x ↦ sub_nonneg.mpr (inf'_le f (mem_univ x))
    have hg : Monotone g := fun x y hxy ↦ sub_le_sub_right (hf hxy) m
    rcases hμν with ⟨hμ, hν, hle⟩
    have huniv_ineq := four_functions_theorem_univ (fun x ↦ μ x * g x) ν μ (fun z ↦ ν z * g z)
      (fun x ↦ mul_nonneg (hμ x) (hg₀ x)) hν hμ (fun z ↦ mul_nonneg (hν z) (hg₀ z)) (fun x y ↦ by
        calc (μ x * g x) * ν y = (μ x * ν y) * g x := by ring
          _ ≤ (ν (x ⊔ y) * μ (x ⊓ y)) * g (x ⊔ y) :=
              mul_le_mul (hle x y) (hg le_sup_left) (hg₀ x) (mul_nonneg (hν _) (hμ _))
          _ = μ (x ⊓ y) * (ν (x ⊔ y) * g (x ⊔ y)) := by ring)
    have hexpand (w : L → ℝ) : ∑ x, w x * f x = ∑ x, w x * g x + m * ∑ x, w x := by
      simp_rw [g, mul_sub, sum_sub_distrib, ← sum_mul, mul_comm _ m]; ring
    rw [hexpand μ, hexpand ν]; linarith [mul_comm (∑ x, μ x * g x) (∑ y, ν y)]
  · simp [not_nonempty_iff.mp hL]

/-- **Fortuin–Kasteleyn–Ginibre (FKG) correlation inequality** for arbitrary (possibly signed)
monotone nondecreasing functions $f, g : L \to \mathbb{R}$ on a finite distributive lattice $L$. -/
theorem fkg_sum_monotone {L : Type*} [Fintype L] [DistribLattice L] {μ : L → ℝ}
    (hμ : IsLogSupermodular μ) {f g : L → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∑ x, μ x * f x) * (∑ y, μ y * g y) ≤ (∑ z, μ z) * (∑ x, μ x * (f x * g x)) := by
  by_cases hL : Nonempty L
  · set c : ℝ := univ.inf' univ_nonempty g
    set h : L → ℝ := fun x ↦ g x - c
    have hh₀ : ∀ x, 0 ≤ h x := fun x ↦ sub_nonneg.mpr (inf'_le g (mem_univ x))
    have hh : Monotone h := fun x y hxy ↦ sub_le_sub_right (hg hxy) c
    rcases hμ with ⟨hμ₀, hle⟩
    have hdom : HolleyDominates μ (fun y ↦ μ y * h y) :=
      ⟨hμ₀, fun y ↦ mul_nonneg (hμ₀ y) (hh₀ y), fun x y ↦ by
        calc μ x * (μ y * h y) = (μ x * μ y) * h y := by ring
          _ ≤ (μ (x ⊔ y) * μ (x ⊓ y)) * h (x ⊔ y) :=
              mul_le_mul (hle x y) (hh le_sup_right) (hh₀ y) (mul_nonneg (hμ₀ _) (hμ₀ _))
          _ = (μ (x ⊔ y) * h (x ⊔ y)) * μ (x ⊓ y) := by ring⟩
    have hhol := holley_sum_monotone hdom hf
    have hexp1 : ∑ y, μ y * g y = ∑ y, μ y * h y + c * ∑ y, μ y := by
      simp_rw [h, mul_sub, sum_sub_distrib, ← sum_mul, mul_comm _ c]; ring
    have hexp2 : ∑ x, μ x * (f x * g x) = ∑ x, (μ x * h x) * f x + c * ∑ x, μ x * f x := by
      have hfg : ∀ x, μ x * (f x * g x) = (μ x * h x) * f x + (μ x * f x) * c := fun x ↦ by
        simp only [h]; ring
      simp_rw [hfg, sum_add_distrib, ← sum_mul, mul_comm _ c]
    rw [hexp1, hexp2]; linarith [mul_comm (∑ y, μ y * h y) (∑ x, μ x * f x)]
  · simp [not_nonempty_iff.mp hL]

/-- Normalized finite-volume Gibbs measure $\mathbb{P}_\mu = \sum_{x \in L}
\frac{\mu(x)}{\sum_{z \in L} \mu(z)} \delta_x$ on a finite measurable space $L$. -/
noncomputable def latticeGibbsMeasure {L : Type*} [Fintype L] [MeasurableSpace L] (μ : L → ℝ) :
    Measure L := ∑ x : L, ENNReal.ofReal (μ x / ∑ z, μ z) • Measure.dirac x

/-- Definitional unfolding of `latticeGibbsMeasure` as a normalized sum of Dirac measures. -/
theorem latticeGibbsMeasure_def {L : Type*} [Fintype L] [MeasurableSpace L] (μ : L → ℝ) :
    latticeGibbsMeasure μ = ∑ x : L, ENNReal.ofReal (μ x / ∑ z, μ z) • Measure.dirac x := rfl

/-- When $\mu \ge 0$ and $\sum_{x \in L} \mu(x) > 0$, `latticeGibbsMeasure μ` is a probability
measure. -/
theorem isProbabilityMeasure_latticeGibbsMeasure {L : Type*} [Fintype L] [MeasurableSpace L]
    {μ : L → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hZ : 0 < ∑ x, μ x) :
    IsProbabilityMeasure (latticeGibbsMeasure μ) := by
  refine ⟨?_⟩
  simp only [latticeGibbsMeasure, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg (hμ x) hZ.le)]
  simp [← Finset.sum_div, div_self hZ.ne']

/-- Real-valued probability of an event $s \subseteq L$ under `latticeGibbsMeasure μ` when
singletons in $L$ are measurable. -/
@[simp, grind =] theorem latticeGibbsMeasure_real_apply {L : Type*} [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {μ : L → ℝ} (hμ : ∀ x, 0 ≤ μ x) (s : Set L) :
    (latticeGibbsMeasure μ).real s = (∑ x, s.indicator μ x) / ∑ z, μ z := by
  simp only [Measure.real, latticeGibbsMeasure, sum_apply, smul_apply, Measure.dirac_apply,
    smul_eq_mul]
  rw [ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
    by_cases hx : x ∈ s <;> simp [hx]))]
  rcases le_or_gt (∑ z, μ z) 0 with hZ | hZ
  · simp [le_antisymm hZ (Finset.sum_nonneg fun z _ ↦ hμ z)]
  · simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (hμ _) hZ.le)]
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]

/-- Bochner expectation of $f : L \to \mathbb{R}$ under `latticeGibbsMeasure μ` when singletons in
$L$ are measurable. -/
@[simp, grind =] theorem integral_latticeGibbsMeasure {L : Type*} [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {μ : L → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : L → ℝ) :
    ∫ x, f x ∂latticeGibbsMeasure μ = (∑ x, μ x * f x) / ∑ z, μ z := by
  have hf := measurable_of_finite f
  have hint : ∀ x ∈ (Finset.univ : Finset L),
      Integrable f (ENNReal.ofReal (μ x / ∑ z, μ z) • Measure.dirac x) := fun x _ ↦
    Integrable.smul_measure ⟨hf.aestronglyMeasurable,
      by simp [HasFiniteIntegral, lintegral_dirac' _ hf.eNorm]⟩ ENNReal.ofReal_ne_top
  rw [latticeGibbsMeasure, integral_finsetSum_measure hint]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rcases le_or_gt (∑ z, μ z) 0 with hZ | hZ
  · simp [le_antisymm hZ (Finset.sum_nonneg fun z _ ↦ hμ z)]
  · simp_rw [ENNReal.toReal_ofReal (div_nonneg (hμ _) hZ.le), div_mul_eq_mul_div, ← Finset.sum_div]

/-- Normalized expectation form of Holley's stochastic domination inequality when singletons in $L$
are measurable. -/
theorem holley_integral_latticeGibbsMeasure {L : Type*} [Fintype L] [DistribLattice L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {μ ν : L → ℝ} (hμν : HolleyDominates μ ν)
    (hZμ : 0 < ∑ x, μ x) (hZν : 0 < ∑ y, ν y) {f : L → ℝ} (hf : Monotone f) :
    ∫ x, f x ∂latticeGibbsMeasure μ ≤ ∫ y, f y ∂latticeGibbsMeasure ν := by
  rw [integral_latticeGibbsMeasure hμν.1 f, integral_latticeGibbsMeasure hμν.2.1 f,
    div_le_div_iff₀ hZμ hZν]
  linarith [holley_sum_monotone hμν hf]

/-- **Normalized FKG expectation inequality** on a finite distributive lattice with measurable
singletons: $\mathbb{E}_\mu[f] \mathbb{E}_\mu[g] \le \mathbb{E}_\mu[f g]$ for all monotone
nondecreasing $f, g : L \to \mathbb{R}$. -/
theorem fkg_integral_latticeGibbsMeasure {L : Type*} [Fintype L] [DistribLattice L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {μ : L → ℝ} (hμ : IsLogSupermodular μ)
    (hZ : 0 < ∑ z, μ z) {f g : L → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∫ x, f x ∂latticeGibbsMeasure μ) * (∫ y, g y ∂latticeGibbsMeasure μ) ≤
      ∫ x, f x * g x ∂latticeGibbsMeasure μ := by
  rw [integral_latticeGibbsMeasure hμ.1 f, integral_latticeGibbsMeasure hμ.1 g,
    integral_latticeGibbsMeasure hμ.1 (fun x ↦ f x * g x), div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  linarith [mul_le_mul_of_nonneg_right (fkg_sum_monotone hμ hf hg) hZ.le]

/-- **FKG positive correlation for upper sets** on a finite distributive lattice with measurable
singletons: $\mathbb{P}_\mu(U) \mathbb{P}_\mu(V) \le \mathbb{P}_\mu(U \cap V)$. -/
theorem fkg_latticeGibbsMeasure_real_inter_isUpperSet {L : Type*} [Fintype L] [DistribLattice L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {μ : L → ℝ} (hμ : IsLogSupermodular μ)
    (hZ : 0 < ∑ z, μ z) {U V : Set L} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (latticeGibbsMeasure μ).real U * (latticeGibbsMeasure μ).real V ≤
      (latticeGibbsMeasure μ).real (U ∩ V) := by
  rw [latticeGibbsMeasure_real_apply hμ.1 U, latticeGibbsMeasure_real_apply hμ.1 V,
    latticeGibbsMeasure_real_apply hμ.1 (U ∩ V), div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  have hfkg := fkg_sum_monotone hμ (monotone_indicator_one_of_isUpperSet hU)
    (monotone_indicator_one_of_isUpperSet hV)
  have hind_eq (S : Set L) : (∑ x, μ x * S.indicator 1 x) = ∑ x, S.indicator μ x :=
    sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]
  have hinter_eq :
      (∑ x, μ x * (U.indicator 1 x * V.indicator 1 x)) = ∑ x, (U ∩ V).indicator μ x :=
    sum_congr rfl fun x _ ↦ by by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V <;> simp [hxU, hxV]
  rw [hind_eq U, hind_eq V, hinter_eq] at hfkg
  linarith [mul_le_mul_of_nonneg_right hfkg hZ.le]

/-- **Sublattice-conditioned FKG inequality** for a sublattice $S \subseteq L$ and monotone
nondecreasing functions $f, g : L \to \mathbb{R}$. -/
theorem fkg_sum_isSublattice {L : Type*} [Fintype L] [DistribLattice L]
    {μ : L → ℝ} (hμ : IsLogSupermodular μ) {S : Set L} (hS : IsSublattice S)
    {f g : L → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∑ x, S.indicator (fun z ↦ μ z * f z) x) *
        (∑ y, S.indicator (fun z ↦ μ z * g z) y) ≤
      (∑ z, S.indicator μ z) * (∑ x, S.indicator (fun z ↦ μ z * (f z * g z)) x) := by
  have hfkg := fkg_sum_monotone (hμ.indicator hS) hf hg
  have hind (h : L → ℝ) :
      (∑ x, S.indicator μ x * h x) = ∑ x, S.indicator (fun z ↦ μ z * h z) x :=
    sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]
  rw [hind f, hind g, hind (fun z ↦ f z * g z)] at hfkg; exact hfkg

/-- `Finset.filter` form of the sublattice-conditioned FKG inequality when membership in the
sublattice $S \subseteq L$ is decidable. -/
theorem fkg_sum_filter_isSublattice {L : Type*} [Fintype L] [DistribLattice L]
    {μ : L → ℝ} (hμ : IsLogSupermodular μ) {S : Set L} [DecidablePred (· ∈ S)]
    (hS : IsSublattice S) {f g : L → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∑ x with x ∈ S, μ x * f x) * (∑ y with y ∈ S, μ y * g y) ≤
      (∑ z with z ∈ S, μ z) * (∑ x with x ∈ S, μ x * (f x * g x)) := by
  rw [sum_filter_eq_sum_indicator, sum_filter_eq_sum_indicator, sum_filter_eq_sum_indicator,
    sum_filter_eq_sum_indicator]
  exact fkg_sum_isSublattice hμ hS hf hg

end ProbabilityTheory
