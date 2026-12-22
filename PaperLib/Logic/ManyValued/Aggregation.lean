module

public import PaperLib.Order.Lattice.ResiduatedTriangularNorm

/-!
# Fuzzy Negations, Aggregation Functions, and One-Sided Continuity

This module develops fuzzy negations, indexed and binary aggregation functions, annihilators and
neutral elements, one-sided continuity in the second variable, and the left-continuity
characterization of residuated triangular norms on `unitInterval`.

## Main declarations

- `IsFuzzyNegation`, `IsStrictFuzzyNegation`, `IsStrongFuzzyNegation`, `FuzzyNegation`,
  `unitInterval.continuous_of_antitone_surjective`: fuzzy negations on `unitInterval`, proving
  every strong fuzzy negation is strict and continuous, plus `halfUnitInterval` symmetry/order
  lemmas (`symm_halfUnitInterval`, `zero_lt_halfUnitInterval`, `halfUnitInterval_lt_one`).
- `IsAggregation`, `Aggregation`, `IsAggregationAnnihilator`: indexed aggregations on
  `ι → unitInterval`, domain nonemptiness, and `Aggregation.{inf,sup,proj,arithMean}`.
- `IsBinaryAggregation`, `BinaryAggregation`, `IsLeftAnnihilator`, `IsRightAnnihilator`,
  `IsAnnihilator`, `IsLeftNeutral`, `IsRightNeutral`, `IsNeutral`: binary aggregations, bounded
  order, `Fin 2` isomorphism, and neutral/annihilator laws.
- `IsLeftContinuousSecond`, `IsRightContinuousSecond`, `isLeftContinuousSecond_tfae`,
  `isRightContinuousSecond_tfae`, `TNorm.resid_eq_sSup`, `TNorm.zero_resid`,
  `TNorm.IsResiduated.galoisConnection`, `TNorm.IsResiduated.map_iSup_right`,
  `TNorm.IsResiduated.map_iSup_left`, `TNorm.isResiduated_iff_isLeftContinuousSecond`: one-sided
  continuity, nonempty supremum/infimum preservation, Galois adjunction, and residuation.
-/

@[expose] public section

section FuzzyNegations

open unitInterval

variable {N : I → I}

/-- A map $N : [0, 1] \to [0, 1]$ is a fuzzy negation if $N(0) = 1$, $N(1) = 0$, and $N$ is
order-reversing (`Antitone`). -/
def IsFuzzyNegation (N : I → I) : Prop := N 0 = 1 ∧ N 1 = 0 ∧ Antitone N

/-- Definitional unfolding of `IsFuzzyNegation`. -/
@[simp, grind =] lemma isFuzzyNegation_iff : IsFuzzyNegation N ↔ N 0 = 1 ∧ N 1 = 0 ∧ Antitone N :=
  Iff.rfl

/-- Every fuzzy negation maps $0$ to $1$. -/
lemma IsFuzzyNegation.map_zero (hN : IsFuzzyNegation N) : N 0 = 1 := hN.1

/-- Every fuzzy negation maps $1$ to $0$. -/
lemma IsFuzzyNegation.map_one (hN : IsFuzzyNegation N) : N 1 = 0 := hN.2.1

/-- Every fuzzy negation is order-reversing (`Antitone`). -/
lemma IsFuzzyNegation.antitone (hN : IsFuzzyNegation N) : Antitone N := hN.2.2

/-- A map $N : [0, 1] \to [0, 1]$ is a strict fuzzy negation if it is a continuous, strictly
decreasing (`StrictAnti`) fuzzy negation. -/
def IsStrictFuzzyNegation (N : I → I) : Prop := IsFuzzyNegation N ∧ Continuous N ∧ StrictAnti N

/-- Definitional unfolding of `IsStrictFuzzyNegation`. -/
@[simp, grind =] lemma isStrictFuzzyNegation_iff :
    IsStrictFuzzyNegation N ↔ IsFuzzyNegation N ∧ Continuous N ∧ StrictAnti N := Iff.rfl

/-- Every strict fuzzy negation is a fuzzy negation. -/
lemma IsStrictFuzzyNegation.isFuzzyNegation (hN : IsStrictFuzzyNegation N) :
    IsFuzzyNegation N := hN.1

/-- Every strict fuzzy negation is continuous. -/
lemma IsStrictFuzzyNegation.continuous (hN : IsStrictFuzzyNegation N) : Continuous N := hN.2.1

/-- Every strict fuzzy negation is strictly decreasing. -/
lemma IsStrictFuzzyNegation.strictAnti (hN : IsStrictFuzzyNegation N) : StrictAnti N := hN.2.2

/-- Every strict fuzzy negation is injective. -/
lemma IsStrictFuzzyNegation.injective (hN : IsStrictFuzzyNegation N) : Function.Injective N :=
  hN.strictAnti.injective

/-- Every strict fuzzy negation on $[0, 1]$ is surjective by the intermediate value theorem. -/
lemma IsStrictFuzzyNegation.surjective (hN : IsStrictFuzzyNegation N) : Function.Surjective N := by
  intro y
  have hy : y ∈ Set.Icc (N 1) (N 0) := by
    rw [hN.isFuzzyNegation.map_one, hN.isFuzzyNegation.map_zero]; exact ⟨nonneg y, le_one y⟩
  rcases intermediate_value_Icc' nonneg' hN.continuous.continuousOn hy with ⟨x, -, hx⟩
  exact ⟨x, hx⟩

/-- Every strict fuzzy negation on $[0, 1]$ is bijective. -/
theorem IsStrictFuzzyNegation.bijective (hN : IsStrictFuzzyNegation N) : Function.Bijective N :=
  ⟨hN.injective, hN.surjective⟩

/-- A map $N : [0, 1] \to [0, 1]$ is a strong fuzzy negation if it is an involutive fuzzy negation
($N(N(x)) = x$ for all $x \in [0, 1]$). -/
def IsStrongFuzzyNegation (N : I → I) : Prop := IsFuzzyNegation N ∧ Function.Involutive N

/-- Definitional unfolding of `IsStrongFuzzyNegation`. -/
@[simp, grind =] lemma isStrongFuzzyNegation_iff :
    IsStrongFuzzyNegation N ↔ IsFuzzyNegation N ∧ Function.Involutive N := Iff.rfl

/-- Every strong fuzzy negation is a fuzzy negation. -/
lemma IsStrongFuzzyNegation.isFuzzyNegation (hN : IsStrongFuzzyNegation N) : IsFuzzyNegation N :=
  hN.1

/-- Every strong fuzzy negation is an involution on $[0, 1]$. -/
lemma IsStrongFuzzyNegation.involutive (hN : IsStrongFuzzyNegation N) : Function.Involutive N :=
  hN.2

/-- Every strong fuzzy negation on $[0, 1]$ is bijective. -/
theorem IsStrongFuzzyNegation.bijective (hN : IsStrongFuzzyNegation N) : Function.Bijective N :=
  hN.involutive.bijective

/-- Every strong fuzzy negation on $[0, 1]$ is strictly decreasing. -/
theorem IsStrongFuzzyNegation.strictAnti (hN : IsStrongFuzzyNegation N) : StrictAnti N :=
  hN.isFuzzyNegation.antitone.strictAnti_of_injective hN.bijective.injective

/-- Every antitone surjective map from a linearly ordered space with the order topology into
$[0, 1]$ is continuous. -/
theorem unitInterval.continuous_of_antitone_surjective {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] {f : α → I} (hf : Antitone f)
    (hsurj : Function.Surjective f) : Continuous f := by
  have hmono : Monotone (σ ∘ f) := fun _ _ hxy ↦ symm_le_symm.mpr (hf hxy)
  have hcont := hmono.continuous_of_surjective (symm_bijective.surjective.comp hsurj)
  rw [show f = σ ∘ (σ ∘ f) from funext fun x ↦ (symm_symm (f x)).symm]
  exact continuous_symm.comp hcont

/-- Every strong fuzzy negation on $[0, 1]$ is continuous. -/
theorem IsStrongFuzzyNegation.continuous (hN : IsStrongFuzzyNegation N) : Continuous N :=
  unitInterval.continuous_of_antitone_surjective hN.isFuzzyNegation.antitone hN.bijective.surjective

/-- Every strong fuzzy negation on $[0, 1]$ is a strict fuzzy negation. -/
theorem IsStrongFuzzyNegation.isStrictFuzzyNegation (hN : IsStrongFuzzyNegation N) :
    IsStrictFuzzyNegation N := ⟨hN.isFuzzyNegation, hN.continuous, hN.strictAnti⟩

/-- Bundled structure of a fuzzy negation on the real unit interval $[0, 1]$. -/
structure FuzzyNegation where
  /-- The underlying unary function $[0, 1] \to [0, 1]$. -/
  toFun : I → I
  /-- Boundary condition at $0$: $N(0) = 1$. -/
  map_zero' : toFun 0 = 1
  /-- Boundary condition at $1$: $N(1) = 0$. -/
  map_one' : toFun 1 = 0
  /-- Order-reversing monotonicity: $x \le y \implies N(y) \le N(x)$. -/
  antitone' : Antitone toFun

namespace FuzzyNegation

/-- `FunLike` instance coercing a bundled `FuzzyNegation` to `unitInterval → unitInterval`. -/
instance instFunLike : FunLike FuzzyNegation I I :=
  { coe := toFun, coe_injective := fun N₁ N₂ h ↦ by cases N₁; cases N₂; congr }

/-- Underlying function coercion equals `FuzzyNegation.toFun`. -/
@[simp, grind =] lemma toFun_eq_coe (N : FuzzyNegation) : N.toFun = ⇑N := rfl

/-- Extensionality for bundled fuzzy negations. -/
@[ext] lemma ext {N₁ N₂ : FuzzyNegation} (h : ∀ x, N₁ x = N₂ x) : N₁ = N₂ := DFunLike.ext N₁ N₂ h

/-- A bundled fuzzy negation maps $0$ to $1$. -/
@[simp, grind =] lemma map_zero (N : FuzzyNegation) : N 0 = 1 := N.map_zero'

/-- A bundled fuzzy negation maps $1$ to $0$. -/
@[simp, grind =] lemma map_one (N : FuzzyNegation) : N 1 = 0 := N.map_one'

/-- A bundled fuzzy negation is order-reversing. -/
lemma antitone (N : FuzzyNegation) : Antitone N := N.antitone'

/-- The underlying map of a bundled `FuzzyNegation` satisfies `IsFuzzyNegation`. -/
lemma isFuzzyNegation (N : FuzzyNegation) : IsFuzzyNegation N := ⟨N.map_zero, N.map_one, N.antitone⟩

/-- Construct a bundled `FuzzyNegation` from a map satisfying `IsFuzzyNegation`. -/
def ofIsFuzzyNegation (f : I → I) (hf : IsFuzzyNegation f) : FuzzyNegation :=
  ⟨f, hf.1, hf.2.1, hf.2.2⟩

/-- Evaluation of `ofIsFuzzyNegation f hf` at `x` equals `f x`. -/
@[simp, grind =] lemma ofIsFuzzyNegation_apply (f : I → I) (hf : IsFuzzyNegation f) (x : I) :
    ofIsFuzzyNegation f hf x = f x := rfl

/-- Pointwise dominance partial order on bundled fuzzy negations. -/
instance instPartialOrder : PartialOrder FuzzyNegation :=
  { le := fun N₁ N₂ ↦ ∀ x, N₁ x ≤ N₂ x, le_refl := fun _ _ ↦ le_rfl,
    le_trans := fun _ _ _ h₁₂ h₂₃ x ↦ (h₁₂ x).trans (h₂₃ x),
    le_antisymm := fun _ _ h₁₂ h₂₁ ↦ ext fun x ↦ le_antisymm (h₁₂ x) (h₂₁ x) }

/-- Pointwise dominance on `FuzzyNegation`: $N_1 \le N_2 \iff \forall x, N_1(x) \le N_2(x)$. -/
lemma le_def {N₁ N₂ : FuzzyNegation} : N₁ ≤ N₂ ↔ ∀ x, N₁ x ≤ N₂ x := Iff.rfl

/-- The standard Zadeh/Łukasiewicz fuzzy negation $\sigma(x) = 1 - x$ as a `FuzzyNegation`. -/
def standard : FuzzyNegation := ⟨σ, symm_zero, symm_one, strictAnti_symm.antitone⟩

/-- Evaluation of `FuzzyNegation.standard` at `x` equals `σ x`. -/
@[simp, grind =] lemma standard_apply (x : I) : standard x = σ x := rfl

end FuzzyNegation

/-- The standard involution $\sigma(x) = 1 - x$ on $[0, 1]$ is a fuzzy negation. -/
theorem unitInterval.isFuzzyNegation_symm : IsFuzzyNegation σ :=
  FuzzyNegation.standard.isFuzzyNegation

/-- The standard involution $\sigma(x) = 1 - x$ on $[0, 1]$ is a strong fuzzy negation. -/
theorem unitInterval.isStrongFuzzyNegation_symm : IsStrongFuzzyNegation σ :=
  ⟨unitInterval.isFuzzyNegation_symm, symm_involutive⟩

/-- The standard involution $\sigma(x) = 1 - x$ on $[0, 1]$ is a strict fuzzy negation. -/
theorem unitInterval.isStrictFuzzyNegation_symm : IsStrictFuzzyNegation σ :=
  unitInterval.isStrongFuzzyNegation_symm.isStrictFuzzyNegation

/-- The bundled standard fuzzy negation `FuzzyNegation.standard` is a strong fuzzy negation. -/
theorem FuzzyNegation.isStrongFuzzyNegation_standard :
    IsStrongFuzzyNegation FuzzyNegation.standard := unitInterval.isStrongFuzzyNegation_symm

/-- Central symmetry fixes the midpoint $1/2 \in [0, 1]$: $\sigma(1/2) = 1/2$. -/
@[simp, grind =] lemma symm_halfUnitInterval : σ halfUnitInterval = halfUnitInterval :=
  Subtype.ext (by norm_num [coe_symm_eq, coe_halfUnitInterval])

/-- The midpoint $1/2 \in [0, 1]$ is strictly positive. -/
lemma zero_lt_halfUnitInterval : (0 : I) < halfUnitInterval :=
  lt_of_le_of_ne nonneg' halfUnitInterval_ne_zero.symm

/-- The midpoint $1/2 \in [0, 1]$ is strictly less than $1$. -/
lemma halfUnitInterval_lt_one : halfUnitInterval < 1 :=
  lt_of_le_of_ne le_one' halfUnitInterval_ne_one

/-- The quadratic fuzzy negation $N_{\mathrm{quad}}(x) = 1 - x^2$ on $[0, 1]$. -/
def quadFuzzyNegation (x : I) : I :=
  ⟨1 - (x : ℝ) ^ 2, by nlinarith [x.property.1, x.property.2], by nlinarith [x.property.1,
      x.property.2]⟩

/-- Real coercion of `quadFuzzyNegation x` equals $1 - x^2$. -/
@[simp, grind =] lemma coe_quadFuzzyNegation (x : I) :
    (quadFuzzyNegation x : ℝ) = 1 - (x : ℝ) ^ 2 := rfl

/-- The quadratic map $x \mapsto 1 - x^2$ on $[0, 1]$ is a strict fuzzy negation. -/
theorem isStrictFuzzyNegation_quadFuzzyNegation : IsStrictFuzzyNegation quadFuzzyNegation := by
  have hstrict : StrictAnti quadFuzzyNegation := fun x y (hxy : (x : ℝ) < y) ↦ by
    rw [← Subtype.coe_lt_coe, coe_quadFuzzyNegation, coe_quadFuzzyNegation]; nlinarith
        [x.property.1]
  exact ⟨⟨Subtype.ext (by simp [quadFuzzyNegation]), Subtype.ext (by simp [quadFuzzyNegation]),
    hstrict.antitone⟩, Continuous.subtype_mk (continuous_const.sub (continuous_subtypeVal.pow 2))
    _, hstrict⟩

/-- The quadratic map $x \mapsto 1 - x^2$ on $[0, 1]$ is not a strong fuzzy negation. -/
theorem not_isStrongFuzzyNegation_quadFuzzyNegation :
    ¬ IsStrongFuzzyNegation quadFuzzyNegation := fun h ↦ by
  have hval := congrArg Subtype.val (h.involutive halfUnitInterval)
  norm_num [coe_quadFuzzyNegation, coe_halfUnitInterval] at hval

namespace FuzzyNegation

/-- Bundled fuzzy negations form a nontrivial type. -/
instance instNontrivial : Nontrivial FuzzyNegation :=
  ⟨⟨standard, ofIsFuzzyNegation quadFuzzyNegation
    isStrictFuzzyNegation_quadFuzzyNegation.isFuzzyNegation, fun h ↦ by
    have hv := congrArg Subtype.val (DFunLike.congr_fun h halfUnitInterval)
    norm_num [coe_symm_eq, coe_quadFuzzyNegation, coe_halfUnitInterval] at hv⟩⟩

end FuzzyNegation

/-- The Gödel threshold fuzzy negation on $[0, 1]$, sending $0$ to $1$ and $x > 0$ to $0$. -/
noncomputable def godelFuzzyNegation (x : I) : I := by classical exact if x = 0 then 1 else 0

/-- Evaluation formula for `godelFuzzyNegation x`. -/
@[simp, grind =] lemma godelFuzzyNegation_apply (x : I) [Decidable (x = 0)] :
    godelFuzzyNegation x = if x = 0 then 1 else 0 := by
  dsimp only [godelFuzzyNegation]; split_ifs <;> rfl

/-- The Gödel threshold negation is a fuzzy negation on $[0, 1]$. -/
theorem isFuzzyNegation_godelFuzzyNegation : IsFuzzyNegation godelFuzzyNegation := by
  classical refine ⟨by simp, by simp [one_ne_zero], fun x y hxy ↦ ?_⟩
  simp only [godelFuzzyNegation_apply]; split_ifs with hy hx
  · exact le_rfl
  · exact False.elim (hx (le_antisymm (hy ▸ hxy) (nonneg x)))
  · exact nonneg'
  · exact le_rfl

/-- The Gödel threshold negation is not a strict fuzzy negation. -/
theorem not_isStrictFuzzyNegation_godelFuzzyNegation :
    ¬ IsStrictFuzzyNegation godelFuzzyNegation := fun h ↦ by
  classical
  have hanti := h.strictAnti halfUnitInterval_lt_one
  simp only [godelFuzzyNegation_apply, one_ne_zero, halfUnitInterval_ne_zero, ↓reduceIte] at hanti
  exact lt_irrefl 0 hanti

/-- The identity map on $[0, 1]$ is not a fuzzy negation. -/
theorem not_isFuzzyNegation_id : ¬ IsFuzzyNegation id := fun h ↦ zero_ne_one h.map_zero

/-- The constant zero map on $[0, 1]$ is not a fuzzy negation. -/
theorem not_isFuzzyNegation_zero : ¬ IsFuzzyNegation (Function.const I 0) :=
  fun h ↦ zero_ne_one h.map_zero

/-- Non-vacuity witness: there exists a fuzzy negation on $[0, 1]$. -/
lemma exists_isFuzzyNegation : ∃ N, IsFuzzyNegation N := ⟨σ, unitInterval.isFuzzyNegation_symm⟩

/-- Non-tautology witness: there exists a unary map on $[0, 1]$ that is not a fuzzy negation. -/
lemma exists_not_isFuzzyNegation : ∃ N, ¬ IsFuzzyNegation N := ⟨id, not_isFuzzyNegation_id⟩

/-- Non-vacuity witness: there exists a strict fuzzy negation on $[0, 1]$. -/
lemma exists_isStrictFuzzyNegation : ∃ N, IsStrictFuzzyNegation N :=
  ⟨quadFuzzyNegation, isStrictFuzzyNegation_quadFuzzyNegation⟩

/-- Non-tautology witness: there exists a unary map on $[0, 1]$ that is not a strict fuzzy
negation. -/
lemma exists_not_isStrictFuzzyNegation : ∃ N, ¬ IsStrictFuzzyNegation N :=
  ⟨godelFuzzyNegation, not_isStrictFuzzyNegation_godelFuzzyNegation⟩

/-- Non-vacuity witness: there exists a strong fuzzy negation on $[0, 1]$. -/
lemma exists_isStrongFuzzyNegation : ∃ N, IsStrongFuzzyNegation N :=
  ⟨FuzzyNegation.standard, FuzzyNegation.isStrongFuzzyNegation_standard⟩

/-- Non-tautology witness: there exists a unary map on $[0, 1]$ that is not a strong fuzzy
negation. -/
lemma exists_not_isStrongFuzzyNegation : ∃ N, ¬ IsStrongFuzzyNegation N :=
  ⟨quadFuzzyNegation, not_isStrongFuzzyNegation_quadFuzzyNegation⟩

end FuzzyNegations

section IndexedAggregations

open unitInterval

/-- An indexed map $A : [0, 1]^\iota \to [0, 1]$ is an $\iota$-ary aggregation function if it
preserves the constant $0$ and $1$ families and is coordinatewise non-decreasing (`Monotone`). -/
def IsAggregation {ι : Type*} (A : (ι → I) → I) : Prop :=
  A (fun _ ↦ 0) = 0 ∧ A (fun _ ↦ 1) = 1 ∧ Monotone A

/-- Definitional unfolding of `IsAggregation`. -/
@[simp, grind =] lemma isAggregation_iff {ι : Type*} {A : (ι → I) → I} :
    IsAggregation A ↔ A (fun _ ↦ 0) = 0 ∧ A (fun _ ↦ 1) = 1 ∧ Monotone A := Iff.rfl

/-- Every $\iota$-ary aggregation function maps the constant $0$ family to $0$. -/
lemma IsAggregation.map_zero {ι : Type*} {A : (ι → I) → I} (hA : IsAggregation A) :
    A (fun _ ↦ 0) = 0 := hA.1

/-- Every $\iota$-ary aggregation function maps the constant $1$ family to $1$. -/
lemma IsAggregation.map_one {ι : Type*} {A : (ι → I) → I} (hA : IsAggregation A) :
    A (fun _ ↦ 1) = 1 := hA.2.1

/-- Every $\iota$-ary aggregation function is coordinatewise non-decreasing. -/
lemma IsAggregation.monotone {ι : Type*} {A : (ι → I) → I} (hA : IsAggregation A) :
    Monotone A := hA.2.2

/-- The index type $\iota$ of any $\iota$-ary aggregation function on $[0, 1]$ is nonempty. -/
theorem IsAggregation.nonempty {ι : Type*} {A : (ι → I) → I} (hA : IsAggregation A) :
    Nonempty ι := by
  by_contra hemp; rw [not_nonempty_iff] at hemp
  have heq : (fun _ : ι ↦ (0 : I)) = (fun _ : ι ↦ (1 : I)) := funext fun i ↦ hemp.elim i
  exact zero_ne_one (hA.map_zero.symm.trans (heq ▸ hA.map_one))

/-- Bundled structure of an $\iota$-ary aggregation function $[0, 1]^\iota \to [0, 1]$. -/
structure Aggregation (ι : Type*) where
  /-- The underlying $\iota$-ary operation $[0, 1]^\iota \to [0, 1]$. -/
  toFun : (ι → I) → I
  /-- Boundary condition at the constant $0$ family: $A(\mathbf{0}) = 0$. -/
  map_zero' : toFun (fun _ ↦ 0) = 0
  /-- Boundary condition at the constant $1$ family: $A(\mathbf{1}) = 1$. -/
  map_one' : toFun (fun _ ↦ 1) = 1
  /-- Coordinatewise monotonicity: $x \le y \implies A(x) \le A(y)$. -/
  monotone' : Monotone toFun

namespace Aggregation

variable {ι : Type*}

/-- `FunLike` instance coercing a bundled `Aggregation ι` to `(ι → unitInterval) → unitInterval`. -/
instance instFunLike : FunLike (Aggregation ι) (ι → I) I :=
  { coe := toFun, coe_injective := fun A₁ A₂ h ↦ by cases A₁; cases A₂; congr }

/-- Underlying function coercion equals `Aggregation.toFun`. -/
@[simp, grind =] lemma toFun_eq_coe (A : Aggregation ι) : A.toFun = ⇑A := rfl

/-- Extensionality for bundled $\iota$-ary aggregation functions. -/
@[ext] lemma ext {A₁ A₂ : Aggregation ι} (h : ∀ x, A₁ x = A₂ x) : A₁ = A₂ := DFunLike.ext A₁ A₂ h

/-- The underlying map of a bundled `Aggregation ι` satisfies `IsAggregation`. -/
lemma isAggregation (A : Aggregation ι) : IsAggregation A := ⟨A.map_zero', A.map_one', A.monotone'⟩

/-- Construct a bundled `Aggregation ι` from a map satisfying `IsAggregation`. -/
def ofIsAggregation (f : (ι → I) → I) (hf : IsAggregation f) : Aggregation ι :=
  ⟨f, hf.1, hf.2.1, hf.2.2⟩

/-- Evaluation of `ofIsAggregation f hf` at `x` equals `f x`. -/
@[simp, grind =] lemma ofIsAggregation_apply (f : (ι → I) → I) (hf : IsAggregation f)
    (x : ι → I) : ofIsAggregation f hf x = f x := rfl

/-- A bundled $\iota$-ary aggregation function maps the constant $0$ family to $0$. -/
@[simp, grind =] lemma map_zero (A : Aggregation ι) : A (fun _ ↦ 0) = 0 := A.map_zero'

/-- A bundled $\iota$-ary aggregation function maps the constant $1$ family to $1$. -/
@[simp, grind =] lemma map_one (A : Aggregation ι) : A (fun _ ↦ 1) = 1 := A.map_one'

/-- A bundled $\iota$-ary aggregation function is coordinatewise non-decreasing. -/
lemma monotone (A : Aggregation ι) : Monotone A := A.monotone'

/-- Pointwise dominance partial order on $\iota$-ary aggregation functions. -/
instance instPartialOrder : PartialOrder (Aggregation ι) :=
  { le := fun A₁ A₂ ↦ ∀ x, A₁ x ≤ A₂ x, le_refl := fun _ _ ↦ le_rfl,
    le_trans := fun _ _ _ h₁₂ h₂₃ x ↦ (h₁₂ x).trans (h₂₃ x),
    le_antisymm := fun _ _ h₁₂ h₂₁ ↦ ext fun x ↦ le_antisymm (h₁₂ x) (h₂₁ x) }

/-- Pointwise dominance on `Aggregation`: $A_1 \le A_2 \iff \forall x, A_1(x) \le A_2(x)$. -/
lemma le_def {A₁ A₂ : Aggregation ι} : A₁ ≤ A₂ ↔ ∀ x, A₁ x ≤ A₂ x := Iff.rfl

/-- The infimum aggregation $x \mapsto \inf_{i \in \iota} x_i$ on a nonempty index type $\iota$. -/
noncomputable def inf [Nonempty ι] : Aggregation ι :=
  ⟨fun x ↦ ⨅ i, x i, ciInf_const, ciInf_const, fun _ _ h ↦ iInf_mono h⟩

/-- Evaluation of `Aggregation.inf` at `x` equals `⨅ i, x i`. -/
@[simp, grind =] lemma inf_apply [Nonempty ι] (x : ι → I) : Aggregation.inf x = ⨅ i, x i := rfl

/-- The supremum aggregation $x \mapsto \sup_{i \in \iota} x_i$ on a nonempty index type $\iota$. -/
noncomputable def sup [Nonempty ι] : Aggregation ι :=
  ⟨fun x ↦ ⨆ i, x i, ciSup_const, ciSup_const, fun _ _ h ↦ iSup_mono h⟩

/-- Evaluation of `Aggregation.sup` at `x` equals `⨆ i, x i`. -/
@[simp, grind =] lemma sup_apply [Nonempty ι] (x : ι → I) : Aggregation.sup x = ⨆ i, x i := rfl

/-- The $i_0$-th coordinate projection $x \mapsto x_{i_0}$ as an $\iota$-ary aggregation. -/
def proj (i₀ : ι) : Aggregation ι := ⟨fun x ↦ x i₀, rfl, rfl, fun _ _ h ↦ h i₀⟩

/-- Evaluation of the coordinate projection aggregation `proj i₀` at `x` equals `x i₀`. -/
@[simp, grind =] lemma proj_apply (i₀ : ι) (x : ι → I) : proj i₀ x = x i₀ := rfl

/-- Bundled $\iota$-ary aggregation functions form a nontrivial type when `ι` is nonempty. -/
instance instNontrivial [Nonempty ι] : Nontrivial (Aggregation ι) := by
  rcases ‹Nonempty ι› with ⟨i₀⟩
  have hsq : IsAggregation (fun x : ι → I ↦ x i₀ * x i₀) :=
    ⟨zero_mul 0, one_mul 1, fun _ _ h ↦ mul_le_mul (h i₀) (h i₀) (nonneg _) (nonneg _)⟩
  refine ⟨⟨proj i₀, ofIsAggregation _ hsq, fun h ↦ ?_⟩⟩
  have hv := congrArg Subtype.val (DFunLike.congr_fun h (fun _ ↦ halfUnitInterval))
  rw [proj_apply, ofIsAggregation_apply, Set.Icc.coe_mul, coe_halfUnitInterval] at hv
  norm_num at hv

/-- The $n$-ary arithmetic mean $x \mapsto \frac{1}{n}\sum_i x_i$ on `Fin n` ($n \ne 0$). -/
noncomputable def arithMean (n : ℕ) [NeZero n] : Aggregation (Fin n) where
  toFun x := ⟨(∑ i : Fin n, (x i : ℝ)) / n,
    unitInterval.div_mem (Finset.sum_nonneg fun i _ ↦ (x i).property.1) (Nat.cast_nonneg n)
      ((Finset.sum_le_sum fun i _ ↦ (x i).property.2).trans_eq (by simp))⟩
  map_zero' := Subtype.ext (by simp)
  map_one' := Subtype.ext (by simp [NeZero.ne n])
  monotone' _ _ hxy := Subtype.coe_le_coe.mp <|
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hxy i) (Nat.cast_nonneg n)

/-- Real coercion of `arithMean n x` equals the arithmetic average of coordinates. -/
@[simp, grind =] lemma coe_arithMean (n : ℕ) [NeZero n] (x : Fin n → I) :
    (arithMean n x : ℝ) = (∑ i : Fin n, (x i : ℝ)) / n := rfl

/-- The $n$-ary arithmetic mean dominates the minimum aggregation on `Fin n` for $n \neq 0$. -/
theorem inf_le_arithMean (n : ℕ) [NeZero n] :
    (Aggregation.inf : Aggregation (Fin n)) ≤ arithMean n := le_def.mpr fun x ↦ by
  rw [← Subtype.coe_le_coe, coe_arithMean, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
  simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Subtype.coe_le_coe.mpr (iInf_le x i)

/-- The $n$-ary arithmetic mean is dominated by the maximum aggregation on `Fin n` ($n \neq 0$). -/
theorem arithMean_le_sup (n : ℕ) [NeZero n] :
    arithMean n ≤ (Aggregation.sup : Aggregation (Fin n)) := le_def.mpr fun x ↦ by
  rw [← Subtype.coe_le_coe, coe_arithMean, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
  simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Subtype.coe_le_coe.mpr (le_iSup x i)

end Aggregation

/-- An element $a \in [0, 1]$ is an annihilator of $A : [0, 1]^\iota \to [0, 1]$ if $A(x) = a$
whenever $x_i = a$ for some coordinate $i \in \iota$. -/
def IsAggregationAnnihilator {ι : Type*} (A : (ι → I) → I) (a : I) : Prop :=
  ∀ (x : ι → I) (i : ι), x i = a → A x = a

/-- Definitional unfolding of `IsAggregationAnnihilator`. -/
@[simp, grind =] lemma isAggregationAnnihilator_iff {ι : Type*} {A : (ι → I) → I} {a : I} :
    IsAggregationAnnihilator A a ↔ ∀ (x : ι → I) (i : ι), x i = a → A x = a := Iff.rfl

/-- Zero is an annihilator of the infimum aggregation function on any nonempty index type. -/
theorem isAggregationAnnihilator_inf_zero {ι : Type*} [Nonempty ι] :
    IsAggregationAnnihilator (Aggregation.inf : Aggregation ι) 0 := fun x i hxi ↦ by
  rw [Aggregation.inf_apply]; exact le_antisymm ((iInf_le x i).trans_eq hxi) (nonneg _)

/-- One is an annihilator of the supremum aggregation function on any nonempty index type. -/
theorem isAggregationAnnihilator_sup_one {ι : Type*} [Nonempty ι] :
    IsAggregationAnnihilator (Aggregation.sup : Aggregation ι) 1 := fun x i hxi ↦ by
  rw [Aggregation.sup_apply]; exact le_antisymm (le_one _) (hxi.symm.trans_le (le_iSup x i))

/-- One is not an annihilator of the binary infimum aggregation function on `Fin 2`. -/
theorem not_isAggregationAnnihilator_inf_one :
    ¬ IsAggregationAnnihilator (Aggregation.inf : Aggregation (Fin 2)) 1 := by
  intro h
  let v : Fin 2 → I := fun k ↦ if k = 0 then 1 else 0
  have hv0 : Aggregation.inf v ≤ 0 :=
    (Aggregation.inf_apply v).trans_le ((iInf_le v 1).trans_eq rfl)
  exact zero_ne_one ((le_antisymm hv0 (nonneg _)).symm.trans (h v 0 rfl))

/-- The constant zero function on $[0, 1]^\iota$ is never an aggregation function. -/
theorem not_isAggregation_const_zero {ι : Type*} : ¬ IsAggregation (Function.const (ι → I) 0) :=
  fun h ↦ zero_ne_one h.map_one

/-- Non-vacuity witness: there exists an $\iota$-ary aggregation function when `ι` is nonempty. -/
lemma exists_isAggregation {ι : Type*} [Nonempty ι] : ∃ A : (ι → I) → I, IsAggregation A :=
  ⟨Aggregation.inf, Aggregation.inf.isAggregation⟩

/-- Non-tautology witness: there exists a map $(ι → [0, 1]) → [0, 1]$ that is not an aggregation
function. -/
lemma exists_not_isAggregation {ι : Type*} : ∃ A : (ι → I) → I, ¬ IsAggregation A :=
  ⟨Function.const (ι → I) 0, not_isAggregation_const_zero⟩

/-- Non-vacuity witness: there exists an $\iota$-ary aggregation with an annihilator when `ι` is
nonempty. -/
lemma exists_isAggregationAnnihilator {ι : Type*} [Nonempty ι] :
    ∃ (A : (ι → I) → I) (a : I), IsAggregationAnnihilator A a :=
  ⟨Aggregation.inf, 0, isAggregationAnnihilator_inf_zero⟩

/-- Non-tautology witness: there exists a binary aggregation and an element failing to be its
annihilator. -/
lemma exists_not_isAggregationAnnihilator :
    ∃ (A : (Fin 2 → I) → I) (a : I), ¬ IsAggregationAnnihilator A a :=
  ⟨Aggregation.inf, 1, not_isAggregationAnnihilator_inf_one⟩

end IndexedAggregations

section BinaryAggregationsAndOneSidedContinuity

open unitInterval

variable {A F : I → I → I}

/-- A binary operation $A : [0, 1] \to [0, 1] \to [0, 1]$ is a binary aggregation function if
$A(0, 0) = 0$, $A(1, 1) = 1$, and $A$ is jointly non-decreasing in both variables. -/
def IsBinaryAggregation (A : I → I → I) : Prop :=
  A 0 0 = 0 ∧ A 1 1 = 1 ∧ ∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → A x₁ y₁ ≤ A x₂ y₂

/-- Definitional unfolding of `IsBinaryAggregation`. -/
@[simp, grind =] lemma isBinaryAggregation_iff : IsBinaryAggregation A ↔
    A 0 0 = 0 ∧ A 1 1 = 1 ∧ ∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → A x₁ y₁ ≤ A x₂ y₂ := Iff.rfl

/-- Every binary aggregation function maps $(0, 0)$ to $0$. -/
lemma IsBinaryAggregation.map_zero_zero (hA : IsBinaryAggregation A) : A 0 0 = 0 := hA.1

/-- Every binary aggregation function maps $(1, 1)$ to $1$. -/
lemma IsBinaryAggregation.map_one_one (hA : IsBinaryAggregation A) : A 1 1 = 1 := hA.2.1

/-- Every binary aggregation function is jointly non-decreasing in both arguments. -/
lemma IsBinaryAggregation.mono (hA : IsBinaryAggregation A) {x₁ x₂ y₁ y₂ : I}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : A x₁ y₁ ≤ A x₂ y₂ := hA.2.2 hx hy

/-- Every binary aggregation function is non-decreasing in its first argument. -/
lemma IsBinaryAggregation.mono_left (hA : IsBinaryAggregation A) (y : I) :
    Monotone (fun x ↦ A x y) := fun _ _ hx ↦ hA.mono hx le_rfl

/-- Every binary aggregation function is non-decreasing in its second argument. -/
lemma IsBinaryAggregation.mono_right (hA : IsBinaryAggregation A) (x : I) :
    Monotone (fun y ↦ A x y) := fun _ _ hy ↦ hA.mono le_rfl hy

/-- Equivalence between `Fin 2`-indexed and curried binary aggregations on $[0, 1]$. -/
theorem isAggregation_fin_two_iff_isBinaryAggregation :
    IsAggregation (fun v : Fin 2 → I ↦ A (v 0) (v 1)) ↔ IsBinaryAggregation A := by
  refine ⟨fun h ↦ ⟨h.map_zero, h.map_one, fun x₁ x₂ y₁ y₂ hx hy ↦ ?_⟩,
    fun h ↦ ⟨h.map_zero_zero, h.map_one_one, fun v₁ v₂ hv ↦ h.mono (hv 0) (hv 1)⟩⟩
  refine h.monotone (show (fun i : Fin 2 ↦ if i = 0 then x₁ else y₁) ≤
    (fun i : Fin 2 ↦ if i = 0 then x₂ else y₂) from fun i ↦ ?_)
  dsimp; split_ifs; exacts [hx, hy]

/-- Bundled structure of a binary aggregation function $[0, 1] \to [0, 1] \to [0, 1]$. -/
structure BinaryAggregation where
  /-- The underlying curried binary operation $[0, 1] \to [0, 1] \to [0, 1]$. -/
  toFun : I → I → I
  /-- Boundary condition at $(0, 0)$: $A(0, 0) = 0$. -/
  map_zero_zero' : toFun 0 0 = 0
  /-- Boundary condition at $(1, 1)$: $A(1, 1) = 1$. -/
  map_one_one' : toFun 1 1 = 1
  /-- Joint monotonicity in both coordinates. -/
  mono' : ∀ ⦃x₁ x₂ y₁ y₂⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → toFun x₁ y₁ ≤ toFun x₂ y₂

namespace BinaryAggregation

/-- `FunLike` instance coercing a `BinaryAggregation` to a binary operation on `unitInterval`. -/
instance instFunLike : FunLike BinaryAggregation I (I → I) :=
  { coe := toFun, coe_injective := fun A₁ A₂ h ↦ by cases A₁; cases A₂; congr }

/-- Underlying function coercion equals `BinaryAggregation.toFun`. -/
@[simp, grind =] lemma toFun_eq_coe (A : BinaryAggregation) : A.toFun = ⇑A := rfl

/-- Extensionality for bundled binary aggregation functions. -/
@[ext] lemma ext {A₁ A₂ : BinaryAggregation} (h : ∀ x y, A₁ x y = A₂ x y) : A₁ = A₂ :=
  DFunLike.ext A₁ A₂ fun x ↦ funext (h x)

/-- A bundled binary aggregation function maps $(0, 0)$ to $0$. -/
@[simp, grind =] lemma map_zero_zero (A : BinaryAggregation) : A 0 0 = 0 := A.map_zero_zero'

/-- A bundled binary aggregation function maps $(1, 1)$ to $1$. -/
@[simp, grind =] lemma map_one_one (A : BinaryAggregation) : A 1 1 = 1 := A.map_one_one'

/-- A bundled binary aggregation function is jointly non-decreasing in both coordinates. -/
lemma mono (A : BinaryAggregation) {x₁ x₂ y₁ y₂ : I} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    A x₁ y₁ ≤ A x₂ y₂ := A.mono' hx hy

/-- The underlying operation of a bundled `BinaryAggregation` satisfies `IsBinaryAggregation`. -/
lemma isBinaryAggregation (A : BinaryAggregation) : IsBinaryAggregation A :=
  ⟨A.map_zero_zero, A.map_one_one, fun _ _ _ _ hx hy ↦ A.mono hx hy⟩

/-- Construct a bundled `BinaryAggregation` from an operation satisfying `IsBinaryAggregation`. -/
def ofIsBinaryAggregation (f : I → I → I) (hf : IsBinaryAggregation f) : BinaryAggregation :=
  ⟨f, hf.1, hf.2.1, hf.2.2⟩

/-- Evaluation of `ofIsBinaryAggregation f hf` at `(x, y)` equals `f x y`. -/
@[simp, grind =] lemma ofIsBinaryAggregation_apply (f : I → I → I) (hf : IsBinaryAggregation f)
    (x y : I) : ofIsBinaryAggregation f hf x y = f x y := rfl

/-- Pointwise dominance partial order on bundled binary aggregation functions. -/
instance instPartialOrder : PartialOrder BinaryAggregation :=
  { le := fun A₁ A₂ ↦ ∀ x y, A₁ x y ≤ A₂ x y, le_refl := fun _ _ _ ↦ le_rfl,
    le_trans := fun _ _ _ h₁₂ h₂₃ x y ↦ (h₁₂ x y).trans (h₂₃ x y),
    le_antisymm := fun _ _ h₁₂ h₂₁ ↦ ext fun x y ↦ le_antisymm (h₁₂ x y) (h₂₁ x y) }

/-- Pointwise dominance on `BinaryAggregation`: $A_1 \le A_2$ iff $A_1(x, y) \le A_2(x, y)$. -/
lemma le_def {A₁ A₂ : BinaryAggregation} : A₁ ≤ A₂ ↔ ∀ x y, A₁ x y ≤ A₂ x y := Iff.rfl

/-- Underlying operation of the weakest binary aggregation ($1$ at $(1, 1)$ and $0$ elsewhere). -/
noncomputable def botAggFun (x y : I) : I := by classical exact if x = 1 ∧ y = 1 then 1 else 0

/-- Evaluation formula for `botAggFun x y`. -/
@[simp, grind =] lemma botAggFun_apply (x y : I) [Decidable (x = 1 ∧ y = 1)] :
    botAggFun x y = if x = 1 ∧ y = 1 then 1 else 0 := by
  dsimp only [botAggFun]; split_ifs <;> rfl

/-- The weakest binary aggregation function $A_\bot$ ($1$ at $(1, 1)$ and $0$ elsewhere). -/
noncomputable def botAgg : BinaryAggregation where
  toFun := botAggFun
  map_zero_zero' := by classical simp [botAggFun_apply, zero_ne_one]
  map_one_one' := by classical simp [botAggFun_apply]
  mono' x₁ x₂ y₁ y₂ hx hy := by
    classical simp only [botAggFun_apply]; split_ifs with h₁ h₂
    · exact le_rfl
    · exact False.elim <| h₂ ⟨le_antisymm (le_one x₂) (h₁.1 ▸ hx),
        le_antisymm (le_one y₂) (h₁.2 ▸ hy)⟩
    · exact nonneg'
    · exact le_rfl

/-- Evaluation formula for the weakest binary aggregation `botAgg x y`. -/
@[simp, grind =] lemma botAgg_apply (x y : I) [Decidable (x = 1 ∧ y = 1)] :
    botAgg x y = if x = 1 ∧ y = 1 then 1 else 0 := botAggFun_apply x y

/-- Underlying operation of the strongest binary aggregation ($0$ at $(0, 0)$ and $1$ elsewhere). -/
noncomputable def topAggFun (x y : I) : I := by classical exact if x = 0 ∧ y = 0 then 0 else 1

/-- Evaluation formula for `topAggFun x y`. -/
@[simp, grind =] lemma topAggFun_apply (x y : I) [Decidable (x = 0 ∧ y = 0)] :
    topAggFun x y = if x = 0 ∧ y = 0 then 0 else 1 := by
  dsimp only [topAggFun]; split_ifs <;> rfl

/-- The strongest binary aggregation function $A_\top$ ($0$ at $(0, 0)$ and $1$ elsewhere). -/
noncomputable def topAgg : BinaryAggregation where
  toFun := topAggFun
  map_zero_zero' := by classical simp [topAggFun_apply]
  map_one_one' := by classical simp [topAggFun_apply, one_ne_zero]
  mono' x₁ x₂ y₁ y₂ hx hy := by
    classical simp only [topAggFun_apply]; split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact nonneg'
    · exact False.elim <| h₁ ⟨le_antisymm (h₂.1 ▸ hx) (nonneg x₁),
        le_antisymm (h₂.2 ▸ hy) (nonneg y₁)⟩
    · exact le_rfl

/-- Evaluation formula for the strongest binary aggregation `topAgg x y`. -/
@[simp, grind =] lemma topAgg_apply (x y : I) [Decidable (x = 0 ∧ y = 0)] :
    topAgg x y = if x = 0 ∧ y = 0 then 0 else 1 := topAggFun_apply x y

/-- Every bundled binary aggregation function dominates `botAgg` pointwise. -/
lemma botAgg_le (A : BinaryAggregation) : botAgg ≤ A := le_def.mpr fun x y ↦ by
  classical rw [botAgg_apply]; split_ifs with h
  · rw [h.1, h.2, A.map_one_one]
  · exact nonneg'

/-- Every bundled binary aggregation function is dominated pointwise by `topAgg`. -/
lemma le_topAgg (A : BinaryAggregation) : A ≤ topAgg := le_def.mpr fun x y ↦ by
  classical rw [topAgg_apply]; split_ifs with h
  · rw [h.1, h.2, A.map_zero_zero]
  · exact le_one'

/-- Pointwise bounded-order structure on `BinaryAggregation` (`botAgg` and `topAgg`). -/
noncomputable instance instBoundedOrder : BoundedOrder BinaryAggregation :=
  { bot := botAgg, bot_le := botAgg_le, top := topAgg, le_top := le_topAgg }

/-- The bottom element of `BinaryAggregation` is `botAgg`. -/
@[simp, grind =] lemma bot_eq_botAgg : (⊥ : BinaryAggregation) = botAgg := rfl

/-- The top element of `BinaryAggregation` is `topAgg`. -/
@[simp, grind =] lemma top_eq_topAgg : (⊤ : BinaryAggregation) = topAgg := rfl

/-- Bundled binary aggregation functions form a nontrivial type. -/
instance instNontrivial : Nontrivial BinaryAggregation := ⟨⟨botAgg, topAgg, fun h ↦ by
  classical have hv := congrFun (DFunLike.congr_fun h 0) 1
  simp only [botAgg_apply, topAgg_apply, zero_ne_one, one_ne_zero, false_and, and_false,
    ↓reduceIte] at hv⟩⟩

/-- Canonical order isomorphism between `BinaryAggregation` and `Aggregation (Fin 2)`. -/
def orderIsoAggregationFinTwo : BinaryAggregation ≃o Aggregation (Fin 2) where
  toFun A := Aggregation.ofIsAggregation (fun v ↦ A (v 0) (v 1))
    (isAggregation_fin_two_iff_isBinaryAggregation.mpr A.isBinaryAggregation)
  invFun B := ofIsBinaryAggregation (fun x y ↦ B (fun i ↦ if i = 0 then x else y))
    ⟨by simpa only [ite_self] using B.map_zero, by simpa only [ite_self] using B.map_one,
      fun x₁ x₂ y₁ y₂ hx hy ↦ B.monotone fun i ↦ by dsimp; split_ifs; exacts [hx, hy]⟩
  left_inv A := by ext x y; simp
  right_inv B := Aggregation.ext fun v ↦ congrArg B <| funext fun ⟨k, hk⟩ ↦ by
    rcases k with _ | _ | k <;> [rfl; rfl; omega]
  map_rel_iff' := ⟨fun h x y ↦ h (fun i ↦ if i = 0 then x else y), fun h v ↦ h (v 0) (v 1)⟩

/-- Forward evaluation of `orderIsoAggregationFinTwo` on a `Fin 2`-tuple `v`. -/
@[simp, grind =] lemma orderIsoAggregationFinTwo_apply (A : BinaryAggregation) (v : Fin 2 → I) :
    orderIsoAggregationFinTwo A v = A (v 0) (v 1) := rfl

/-- Inverse evaluation of `orderIsoAggregationFinTwo.symm` on a pair `(x, y)`. -/
@[simp, grind =] lemma orderIsoAggregationFinTwo_symm_apply (B : Aggregation (Fin 2)) (x y : I) :
    orderIsoAggregationFinTwo.symm B x y = B (fun i ↦ if i = 0 then x else y) := rfl

end BinaryAggregation

/-- Left annihilator of $A : [0, 1]^2 \to [0, 1]$: $A(a, x) = a$ for all $x \in [0, 1]$. -/
def IsLeftAnnihilator (A : I → I → I) (a : I) : Prop := ∀ x, A a x = a

/-- Definitional unfolding of `IsLeftAnnihilator`. -/
@[simp, grind =] lemma isLeftAnnihilator_iff {a : I} : IsLeftAnnihilator A a ↔ ∀ x, A a x = a :=
  Iff.rfl

/-- Right annihilator of $A : [0, 1]^2 \to [0, 1]$: $A(x, a) = a$ for all $x \in [0, 1]$. -/
def IsRightAnnihilator (A : I → I → I) (a : I) : Prop := ∀ x, A x a = a

/-- Definitional unfolding of `IsRightAnnihilator`. -/
@[simp, grind =] lemma isRightAnnihilator_iff {a : I} : IsRightAnnihilator A a ↔ ∀ x, A x a = a :=
  Iff.rfl

/-- An element $a \in [0, 1]$ is a two-sided annihilator of $A : [0, 1]^2 \to [0, 1]$ if
$A(a, x) = a$ and $A(x, a) = a$ for all $x \in [0, 1]$. -/
def IsAnnihilator (A : I → I → I) (a : I) : Prop := IsLeftAnnihilator A a ∧ IsRightAnnihilator A a

/-- Definitional unfolding of `IsAnnihilator`. -/
@[simp, grind =] lemma isAnnihilator_iff {a : I} :
    IsAnnihilator A a ↔ IsLeftAnnihilator A a ∧ IsRightAnnihilator A a := Iff.rfl

/-- Left neutral element of $A : [0, 1]^2 \to [0, 1]$: $A(e, x) = x$ for all $x \in [0, 1]$. -/
def IsLeftNeutral (A : I → I → I) (e : I) : Prop := ∀ x, A e x = x

/-- Definitional unfolding of `IsLeftNeutral`. -/
@[simp, grind =] lemma isLeftNeutral_iff {e : I} : IsLeftNeutral A e ↔ ∀ x, A e x = x := Iff.rfl

/-- Right neutral element of $A : [0, 1]^2 \to [0, 1]$: $A(x, e) = x$ for all $x \in [0, 1]$. -/
def IsRightNeutral (A : I → I → I) (e : I) : Prop := ∀ x, A x e = x

/-- Definitional unfolding of `IsRightNeutral`. -/
@[simp, grind =] lemma isRightNeutral_iff {e : I} : IsRightNeutral A e ↔ ∀ x, A x e = x := Iff.rfl

/-- An element $e \in [0, 1]$ is a two-sided neutral element of $A : [0, 1]^2 \to [0, 1]$ if
$A(e, x) = x$ and $A(x, e) = x$ for all $x \in [0, 1]$. -/
def IsNeutral (A : I → I → I) (e : I) : Prop := IsLeftNeutral A e ∧ IsRightNeutral A e

/-- Definitional unfolding of `IsNeutral`. -/
@[simp, grind =] lemma isNeutral_iff {e : I} :
    IsNeutral A e ↔ IsLeftNeutral A e ∧ IsRightNeutral A e := Iff.rfl

/-- Any left neutral element and right neutral element of a binary operation coincide. -/
theorem IsLeftNeutral.eq_of_isRightNeutral {e₁ e₂ : I} (h₁ : IsLeftNeutral A e₁)
    (h₂ : IsRightNeutral A e₂) : e₁ = e₂ := (h₂ e₁).symm.trans (h₁ e₂)

/-- Any left annihilator and right annihilator of a binary operation coincide. -/
theorem IsLeftAnnihilator.eq_of_isRightAnnihilator {a₁ a₂ : I} (h₁ : IsLeftAnnihilator A a₁)
    (h₂ : IsRightAnnihilator A a₂) : a₁ = a₂ := (h₁ a₂).symm.trans (h₂ a₁)

/-- A binary aggregation $A$ on $[0, 1]$ with left neutral element $1$ satisfies $A(x, y) \le y$. -/
theorem IsBinaryAggregation.le_right_of_isLeftNeutral_one (hA : IsBinaryAggregation A)
    (he : IsLeftNeutral A 1) (x y : I) : A x y ≤ y :=
  (hA.mono_left y (le_one' : x ≤ 1)).trans_eq (he y)

/-- A binary aggregation $A$ with right neutral element $1$ satisfies $A(x, y) \le x$. -/
theorem IsBinaryAggregation.le_left_of_isRightNeutral_one (hA : IsBinaryAggregation A)
    (he : IsRightNeutral A 1) (x y : I) : A x y ≤ x :=
  (hA.mono_right x (le_one' : y ≤ 1)).trans_eq (he x)

/-- A binary aggregation $A$ on $[0, 1]$ with left neutral element $1$ satisfies $A(x, 0) = 0$. -/
theorem IsBinaryAggregation.apply_zero_of_isLeftNeutral_one (hA : IsBinaryAggregation A)
    (he : IsLeftNeutral A 1) (x : I) : A x 0 = 0 :=
  le_antisymm (hA.le_right_of_isLeftNeutral_one he x 0) (nonneg _)

/-- For an operation with left neutral element $1$, $A(1, y) > 0$ whenever $y > 0$. -/
theorem IsLeftNeutral.pos_of_one (he : IsLeftNeutral A 1) {y : I} (hy : 0 < y) : 0 < A 1 y :=
  hy.trans_eq (he y).symm

/-- A binary aggregation $A$ with left neutral element $0$ satisfies $y \le A(x, y)$. -/
theorem IsBinaryAggregation.right_le_of_isLeftNeutral_zero (hA : IsBinaryAggregation A)
    (he : IsLeftNeutral A 0) (x y : I) : y ≤ A x y :=
  (he y).symm.trans_le (hA.mono (nonneg x) le_rfl)

/-- A binary aggregation $A$ with right neutral element $0$ satisfies $x \le A(x, y)$. -/
theorem IsBinaryAggregation.left_le_of_isRightNeutral_zero (hA : IsBinaryAggregation A)
    (he : IsRightNeutral A 0) (x y : I) : x ≤ A x y :=
  (he x).symm.trans_le (hA.mono le_rfl (nonneg y))

/-- Non-vacuity witness: there exists a binary aggregation function on $[0, 1]$. -/
lemma exists_isBinaryAggregation : ∃ A, IsBinaryAggregation A :=
  ⟨BinaryAggregation.botAgg, BinaryAggregation.botAgg.isBinaryAggregation⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not a binary
aggregation function. -/
lemma exists_not_isBinaryAggregation : ∃ A, ¬ IsBinaryAggregation A :=
  ⟨fun _ _ ↦ 0, fun h ↦ zero_ne_one h.map_one_one⟩

/-- Non-vacuity witness: there exists a binary operation on $[0, 1]$ with a left annihilator. -/
lemma exists_isLeftAnnihilator : ∃ A a, IsLeftAnnihilator A a :=
  ⟨TNorm.godel, 0, TNorm.godel.zero_left⟩

/-- Non-tautology witness: there exists a binary operation and element failing left annihilation. -/
lemma exists_not_isLeftAnnihilator : ∃ A a, ¬ IsLeftAnnihilator A a :=
  ⟨TNorm.godel, 1, fun h ↦ zero_ne_one ((TNorm.godel.one_left 0).symm.trans (h 0))⟩

/-- Non-vacuity witness: there exists a binary operation on $[0, 1]$ with a right annihilator. -/
lemma exists_isRightAnnihilator : ∃ A a, IsRightAnnihilator A a :=
  ⟨TNorm.godel, 0, TNorm.godel.zero_right⟩

/-- Non-tautology witness: there exists a binary operation and element failing right
annihilation. -/
lemma exists_not_isRightAnnihilator : ∃ A a, ¬ IsRightAnnihilator A a :=
  ⟨TNorm.godel, 1, fun h ↦ zero_ne_one ((TNorm.godel.one_right 0).symm.trans (h 0))⟩

/-- Non-vacuity witness: there exists a binary operation on $[0, 1]$ with a two-sided
annihilator. -/
lemma exists_isAnnihilator : ∃ A a, IsAnnihilator A a :=
  ⟨TNorm.godel, 0, TNorm.godel.zero_left, TNorm.godel.zero_right⟩

/-- Non-tautology witness: there exists a binary operation and element failing two-sided
annihilation. -/
lemma exists_not_isAnnihilator : ∃ A a, ¬ IsAnnihilator A a :=
  ⟨TNorm.godel, 1, fun h ↦ zero_ne_one ((TNorm.godel.one_left 0).symm.trans (h.1 0))⟩

/-- Non-vacuity witness: there exists a binary operation on $[0, 1]$ with a left neutral
element. -/
lemma exists_isLeftNeutral : ∃ A e, IsLeftNeutral A e := ⟨TNorm.godel, 1, TNorm.godel.one_left⟩

/-- Non-tautology witness: there exists a binary operation and element failing left neutrality. -/
lemma exists_not_isLeftNeutral : ∃ A e, ¬ IsLeftNeutral A e :=
  ⟨TNorm.godel, 0, fun h ↦ zero_ne_one ((TNorm.godel.zero_left 1).symm.trans (h 1))⟩

/-- Non-vacuity witness: there exists a binary operation on $[0, 1]$ with a right neutral
element. -/
lemma exists_isRightNeutral : ∃ A e, IsRightNeutral A e := ⟨TNorm.godel, 1, TNorm.godel.one_right⟩

/-- Non-tautology witness: there exists a binary operation and element failing right neutrality. -/
lemma exists_not_isRightNeutral : ∃ A e, ¬ IsRightNeutral A e :=
  ⟨TNorm.godel, 0, fun h ↦ zero_ne_one ((TNorm.godel.zero_right 1).symm.trans (h 1))⟩

/-- Non-vacuity witness: there exists a binary operation on $[0, 1]$ with a two-sided neutral
element. -/
lemma exists_isNeutral : ∃ A e, IsNeutral A e :=
  ⟨TNorm.godel, 1, TNorm.godel.one_left, TNorm.godel.one_right⟩

/-- Non-tautology witness: there exists a binary operation and element failing two-sided
neutrality. -/
lemma exists_not_isNeutral : ∃ A e, ¬ IsNeutral A e :=
  ⟨TNorm.godel, 0, fun h ↦ zero_ne_one ((TNorm.godel.zero_left 1).symm.trans (h.1 1))⟩

/-- A binary function $F : [0, 1] \to [0, 1] \to [0, 1]$ is left-continuous in its second variable
if $z \mapsto F(x, z)$ is continuous within $[0, y]$ at every $y \in [0, 1]$ for every fixed
$x \in [0, 1]$. -/
def IsLeftContinuousSecond (F : I → I → I) : Prop := ∀ x y, ContinuousWithinAt (F x) (Set.Iic y) y

/-- Definitional unfolding of `IsLeftContinuousSecond`. -/
@[simp, grind =] lemma isLeftContinuousSecond_iff :
    IsLeftContinuousSecond F ↔ ∀ x y, ContinuousWithinAt (F x) (Set.Iic y) y := Iff.rfl

/-- A binary function $F : [0, 1] \to [0, 1] \to [0, 1]$ is right-continuous in its second variable
if $z \mapsto F(x, z)$ is continuous within $[y, 1]$ at every $y \in [0, 1]$ for every fixed
$x \in [0, 1]$. -/
def IsRightContinuousSecond (F : I → I → I) : Prop := ∀ x y, ContinuousWithinAt (F x) (Set.Ici y) y

/-- Definitional unfolding of `IsRightContinuousSecond`. -/
@[simp, grind =] lemma isRightContinuousSecond_iff :
    IsRightContinuousSecond F ↔ ∀ x y, ContinuousWithinAt (F x) (Set.Ici y) y := Iff.rfl

/-- For a binary operation on $[0, 1]$ that is non-decreasing in its second variable, topological
left-continuity in the second variable is equivalent to sectionwise order-theoretic
left-continuity (`LeftOrdContinuous`). -/
theorem isLeftContinuousSecond_iff_leftOrdContinuous (hmono : ∀ x, Monotone (F x)) :
    IsLeftContinuousSecond F ↔ ∀ x, LeftOrdContinuous (F x) :=
  ⟨fun hc x ↦ (hmono x).leftOrdContinuous (hc x), fun h x _ ↦ (h x).continuousWithinAt_Iic⟩

/-- Order-topological characterization of left-continuity in the second variable on $[0, 1]$: when
$F(x, \cdot)$ is non-decreasing for every $x$, $F$ is left-continuous in its second variable if and
only if $F(x, \sup S) = \sup (F(x) '' S)$ for every nonempty subset $S \subseteq [0, 1]$. -/
theorem isLeftContinuousSecond_iff_map_sSup (hmono : ∀ x, Monotone (F x)) :
    IsLeftContinuousSecond F ↔ ∀ x (S : Set I), S.Nonempty → F x (sSup S) = sSup (F x '' S) := by
  rw [isLeftContinuousSecond_iff_leftOrdContinuous hmono]
  refine ⟨fun h x S hS ↦ (h x).map_sSup' hS, fun h x S y hS hy ↦ ?_⟩
  rw [← hy.sSup_eq, h x S hS]; exact isLUB_sSup (F x '' S)

/-- Nonempty subset supremum preservation for binary operations on $[0, 1]$ that are non-decreasing
and left-continuous in the second variable. -/
theorem IsLeftContinuousSecond.map_sSup (hc : IsLeftContinuousSecond F)
    (hmono : ∀ x, Monotone (F x)) (x : I) {S : Set I} (hS : S.Nonempty) :
    F x (sSup S) = sSup (F x '' S) := (isLeftContinuousSecond_iff_map_sSup hmono).mp hc x S hS

/-- Nonempty indexed supremum preservation for binary operations on $[0, 1]$ that are
non-decreasing and left-continuous in the second variable. -/
theorem IsLeftContinuousSecond.map_iSup {ι : Type*} [Nonempty ι] (hc : IsLeftContinuousSecond F)
    (hmono : ∀ x, Monotone (F x)) (x : I) (g : ι → I) : F x (⨆ i, g i) = ⨆ i, F x (g i) :=
  ((isLeftContinuousSecond_iff_leftOrdContinuous hmono).mp hc x).map_iSup g

/-- Characterization of `IsLeftContinuousSecond` via `unitInterval`-indexed suprema when
$F(x, \cdot)$ is non-decreasing for every $x$. -/
theorem isLeftContinuousSecond_iff_map_iSup (hmono : ∀ x, Monotone (F x)) :
    IsLeftContinuousSecond F ↔ ∀ x (g : I → I), F x (⨆ i, g i) = ⨆ i, F x (g i) := by
  refine ⟨fun hc x g ↦ hc.map_iSup hmono x g, ?_⟩
  rw [isLeftContinuousSecond_iff_map_sSup hmono]; intro h x S ⟨z₀, hz₀⟩
  classical
  let g : I → I := fun u ↦ if u ∈ S then u else z₀
  have hrange : Set.range g = S := by
    ext u; refine ⟨?_, fun hu ↦ ⟨u, by simp [g, hu]⟩⟩
    rintro ⟨v, rfl⟩; dsimp [g]; split_ifs with hv; exacts [hv, hz₀]
  have h1 : sSup S = ⨆ i, g i := by rw [← hrange, sSup_range]
  have h2 : sSup (F x '' S) = ⨆ i, F x (g i) := by rw [← hrange, ← Set.range_comp, sSup_range]; rfl
  rw [h1, h2, h x g]

/-- For a binary operation on $[0, 1]$ that is non-decreasing in its second variable, the following
are equivalent: (1) left-continuity in the second variable, (2) sectionwise order-theoretic
left-continuity, (3) preservation of suprema of nonempty subsets of $[0, 1]$, and (4) preservation
of suprema of nonempty indexed families in $[0, 1]$. -/
theorem isLeftContinuousSecond_tfae (hmono : ∀ x, Monotone (F x)) :
    [IsLeftContinuousSecond F, ∀ x, LeftOrdContinuous (F x),
      ∀ x (S : Set I), S.Nonempty → F x (sSup S) = sSup (F x '' S),
      ∀ (ι : Type) [Nonempty ι] (x : I) (g : ι → I), F x (⨆ i, g i) = ⨆ i, F x (g i)].TFAE := by
  tfae_have 1 ↔ 2 := isLeftContinuousSecond_iff_leftOrdContinuous hmono
  tfae_have 1 ↔ 3 := isLeftContinuousSecond_iff_map_sSup hmono
  tfae_have 1 → 4 := fun hc _ _ x g ↦ hc.map_iSup hmono x g
  tfae_have 4 → 1 := fun h ↦ (isLeftContinuousSecond_iff_map_iSup hmono).mpr (h I)
  tfae_finish

/-- For a binary operation on $[0, 1]$ that is non-decreasing in its second variable, topological
right-continuity in the second variable is equivalent to sectionwise order-theoretic
right-continuity (`RightOrdContinuous`). -/
theorem isRightContinuousSecond_iff_rightOrdContinuous (hmono : ∀ x, Monotone (F x)) :
    IsRightContinuousSecond F ↔ ∀ x, RightOrdContinuous (F x) :=
  ⟨fun hc x ↦ (hmono x).rightOrdContinuous (hc x), fun h x _ ↦ (h x).continuousWithinAt_Ici⟩

/-- Order-topological characterization of right-continuity in the second variable on $[0, 1]$: when
$F(x, \cdot)$ is non-decreasing for every $x$, $F$ is right-continuous in its second variable if and
only if $F(x, \inf S) = \inf (F(x) '' S)$ for every nonempty subset $S \subseteq [0, 1]$. -/
theorem isRightContinuousSecond_iff_map_sInf (hmono : ∀ x, Monotone (F x)) :
    IsRightContinuousSecond F ↔ ∀ x (S : Set I), S.Nonempty → F x (sInf S) = sInf (F x '' S) := by
  rw [isRightContinuousSecond_iff_rightOrdContinuous hmono]
  refine ⟨fun h x S hS ↦ (h x).map_sInf' hS, fun h x S y hS hy ↦ ?_⟩
  rw [← hy.sInf_eq, h x S hS]; exact isGLB_sInf (F x '' S)

/-- Nonempty subset infimum preservation for binary operations on $[0, 1]$ that are non-decreasing
and right-continuous in the second variable. -/
theorem IsRightContinuousSecond.map_sInf (hc : IsRightContinuousSecond F)
    (hmono : ∀ x, Monotone (F x)) (x : I) {S : Set I} (hS : S.Nonempty) :
    F x (sInf S) = sInf (F x '' S) := (isRightContinuousSecond_iff_map_sInf hmono).mp hc x S hS

/-- Nonempty indexed infimum preservation for binary operations on $[0, 1]$ that are
non-decreasing and right-continuous in the second variable. -/
theorem IsRightContinuousSecond.map_iInf {ι : Type*} [Nonempty ι] (hc : IsRightContinuousSecond F)
    (hmono : ∀ x, Monotone (F x)) (x : I) (g : ι → I) : F x (⨅ i, g i) = ⨅ i, F x (g i) :=
  ((isRightContinuousSecond_iff_rightOrdContinuous hmono).mp hc x).map_iInf g

/-- Characterization of `IsRightContinuousSecond` via `unitInterval`-indexed infima when
$F(x, \cdot)$ is non-decreasing for every $x$. -/
theorem isRightContinuousSecond_iff_map_iInf (hmono : ∀ x, Monotone (F x)) :
    IsRightContinuousSecond F ↔ ∀ x (g : I → I), F x (⨅ i, g i) = ⨅ i, F x (g i) := by
  refine ⟨fun hc x g ↦ hc.map_iInf hmono x g, ?_⟩
  rw [isRightContinuousSecond_iff_map_sInf hmono]; intro h x S ⟨z₀, hz₀⟩
  classical
  let g : I → I := fun u ↦ if u ∈ S then u else z₀
  have hrange : Set.range g = S := by
    ext u; refine ⟨?_, fun hu ↦ ⟨u, by simp [g, hu]⟩⟩
    rintro ⟨v, rfl⟩; dsimp [g]; split_ifs with hv; exacts [hv, hz₀]
  have h1 : sInf S = ⨅ i, g i := by rw [← hrange, sInf_range]
  have h2 : sInf (F x '' S) = ⨅ i, F x (g i) := by rw [← hrange, ← Set.range_comp, sInf_range]; rfl
  rw [h1, h2, h x g]

/-- For a binary operation on $[0, 1]$ that is non-decreasing in its second variable, the following
are equivalent: (1) right-continuity in the second variable, (2) sectionwise order-theoretic
right-continuity, (3) preservation of infima of nonempty subsets of $[0, 1]$, and (4) preservation
of infima of nonempty indexed families in $[0, 1]$. -/
theorem isRightContinuousSecond_tfae (hmono : ∀ x, Monotone (F x)) :
    [IsRightContinuousSecond F, ∀ x, RightOrdContinuous (F x),
      ∀ x (S : Set I), S.Nonempty → F x (sInf S) = sInf (F x '' S),
      ∀ (ι : Type) [Nonempty ι] (x : I) (g : ι → I), F x (⨅ i, g i) = ⨅ i, F x (g i)].TFAE := by
  tfae_have 1 ↔ 2 := isRightContinuousSecond_iff_rightOrdContinuous hmono
  tfae_have 1 ↔ 3 := isRightContinuousSecond_iff_map_sInf hmono
  tfae_have 1 → 4 := fun hc _ _ x g ↦ hc.map_iInf hmono x g
  tfae_have 4 → 1 := fun h ↦ (isRightContinuousSecond_iff_map_iInf hmono).mpr (h I)
  tfae_finish

/-- Every binary operation on $[0, 1]^2$ that is continuous in its second variable is
left-continuous in its second variable. -/
theorem isLeftContinuousSecond_of_continuous_right (hF : ∀ x, Continuous (F x)) :
    IsLeftContinuousSecond F := fun x _ ↦ (hF x).continuousWithinAt

/-- Every binary operation on $[0, 1]^2$ that is continuous in its second variable is
right-continuous in its second variable. -/
theorem isRightContinuousSecond_of_continuous_right (hF : ∀ x, Continuous (F x)) :
    IsRightContinuousSecond F := fun x _ ↦ (hF x).continuousWithinAt

/-- Every jointly continuous binary operation on $[0, 1]^2$ is left-continuous in variable 2. -/
theorem isLeftContinuousSecond_of_continuous (hF : Continuous fun p : I × I ↦ F p.1 p.2) :
    IsLeftContinuousSecond F :=
  isLeftContinuousSecond_of_continuous_right fun _ ↦
    hF.comp (continuous_const.prodMk continuous_id)

/-- Every jointly continuous binary operation on $[0, 1]^2$ is right-continuous in variable 2. -/
theorem isRightContinuousSecond_of_continuous (hF : Continuous fun p : I × I ↦ F p.1 p.2) :
    IsRightContinuousSecond F :=
  isRightContinuousSecond_of_continuous_right fun _ ↦
    hF.comp (continuous_const.prodMk continuous_id)

/-- For any triangular norm $T$ and $x, y \in [0, 1]$, the residuum equals the lattice supremum
$R_T(x, y) = \sup \{z \in [0, 1] \mid T(x, z) \le y\}$ in `unitInterval`. -/
theorem TNorm.resid_eq_sSup (T : TNorm) (x y : I) : T.resid x y = sSup {z : I | T x z ≤ y} := by
  refine le_antisymm ?_ (sSup_le fun _ hz ↦ T.le_resid_of_mul_le (T.comm x _ ▸ hz))
  rw [← Subtype.coe_le_coe, T.coe_resid]
  exact csSup_le (T.residSet_nonempty x y) fun _ h ↦ by
    rcases h with ⟨z, hz, rfl⟩
    exact Subtype.coe_le_coe.mpr (le_sSup (show T x z ≤ y from T.comm z x ▸ hz))

/-- For any triangular norm $T$, the residuum satisfies $R_T(0, y) = 1$ for all $y \in [0, 1]$. -/
@[simp, grind =] theorem TNorm.zero_resid (T : TNorm) (y : I) : T.resid 0 y = 1 :=
  le_antisymm le_one' (T.le_resid_of_mul_le (by rw [T.zero_right]; exact nonneg'))

/-- For a residuated triangular norm $T$ and $x \in [0, 1]$, multiplication by $x$ is left adjoint
to $R_T(x, \cdot)$ as a Galois connection. -/
theorem TNorm.IsResiduated.galoisConnection {T : TNorm} (hT : T.IsResiduated) (x : I) :
    GaloisConnection (T x) (T.resid x) := fun z y ↦ by
  rw [T.comm x z]; exact (hT x y z).symm

/-- Every residuated triangular norm preserves arbitrary indexed suprema in its second argument. -/
theorem TNorm.IsResiduated.map_iSup_right {ι : Sort*} {T : TNorm} (hT : T.IsResiduated)
    (a : I) (f : ι → I) : T a (⨆ i, f i) = ⨆ i, T a (f i) :=
  (hT.galoisConnection a).l_iSup

/-- Every residuated triangular norm preserves arbitrary indexed suprema in its first argument. -/
theorem TNorm.IsResiduated.map_iSup_left {ι : Sort*} {T : TNorm} (hT : T.IsResiduated)
    (f : ι → I) (b : I) : T (⨆ i, f i) b = ⨆ i, T (f i) b := by
  rw [T.comm, hT.map_iSup_right]; exact iSup_congr fun i ↦ T.comm b (f i)

/-- A triangular norm $T$ on $[0, 1]$ is residuated ($z \le R_T(x, y) \iff T(z, x) \le y$ for all
$x, y, z \in [0, 1]$) if and only if $T$ is left-continuous in its second variable. -/
theorem TNorm.isResiduated_iff_isLeftContinuousSecond {T : TNorm} :
    T.IsResiduated ↔ IsLeftContinuousSecond T := by
  refine ⟨fun hres ↦ (isLeftContinuousSecond_iff_leftOrdContinuous T.mono_right).mpr fun x ↦
      (hres.galoisConnection x).leftOrdContinuous,
    fun hc ↦ TNorm.isResiduated_iff_resid_mul_le.mpr fun x y ↦ ?_⟩
  have hS : {z : I | T x z ≤ y}.Nonempty :=
    ⟨0, by change T x 0 ≤ y; rw [T.zero_right]; exact nonneg'⟩
  rw [T.comm, T.resid_eq_sSup, hc.map_sSup T.mono_right x hS]
  exact sSup_le fun _ h ↦ by rcases h with ⟨z, hz, rfl⟩; exact hz

/-- The drastic t-norm $T_{\mathrm{D}}$ is not left-continuous in its second variable. -/
theorem not_isLeftContinuousSecond_drastic : ¬ IsLeftContinuousSecond TNorm.drastic :=
  mt TNorm.isResiduated_iff_isLeftContinuousSecond.mpr TNorm.not_isResiduated_drastic

/-- The drastic s-norm $S_{\mathrm{D}}$ is not right-continuous in its second variable. -/
theorem not_isRightContinuousSecond_snorm_drastic : ¬ IsRightContinuousSecond SNorm.drastic := by
  rw [isRightContinuousSecond_iff_map_sInf SNorm.drastic.mono_right]; intro h
  have hinf : sInf (Set.Ioi (0 : I)) = 0 := by
    refine le_antisymm ?_ (nonneg _)
    by_contra hgt
    rcases exists_between (lt_of_not_ge hgt) with ⟨m, hm0, hms⟩
    exact hms.not_ge (sInf_le hm0)
  have heq := h halfUnitInterval (Set.Ioi 0) ⟨1, zero_lt_one⟩
  rw [hinf, SNorm.drastic.zero_right] at heq
  have hrhs : sInf (SNorm.drastic halfUnitInterval '' Set.Ioi (0 : I)) = 1 := by
    classical refine le_antisymm (le_one _) (le_sInf fun _ h ↦ ?_)
    rcases h with ⟨z, hz, rfl⟩
    have hmin : min halfUnitInterval z ≠ 0 :=
      mt unitInterval.min_eq_zero_iff.mp (not_or.mpr ⟨halfUnitInterval_ne_zero, ne_of_gt hz⟩)
    simp only [SNorm.drastic_apply, hmin, ↓reduceIte, le_rfl]
  exact halfUnitInterval_ne_one (heq.trans hrhs)

/-- Non-vacuity witness: there exists a binary operation on $[0, 1]$ that is left-continuous in
its second variable. -/
lemma exists_isLeftContinuousSecond : ∃ F, IsLeftContinuousSecond F :=
  ⟨TNorm.godel, isLeftContinuousSecond_of_continuous TNorm.continuous_godel⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not left-continuous
in its second variable. -/
lemma exists_not_isLeftContinuousSecond : ∃ F, ¬ IsLeftContinuousSecond F :=
  ⟨TNorm.drastic, not_isLeftContinuousSecond_drastic⟩

/-- Non-vacuity witness: there exists a binary operation on $[0, 1]$ that is right-continuous in
its second variable. -/
lemma exists_isRightContinuousSecond : ∃ F, IsRightContinuousSecond F :=
  ⟨SNorm.godel, isRightContinuousSecond_of_continuous SNorm.continuous_godel⟩

/-- Non-tautology witness: there exists a binary operation on $[0, 1]$ that is not right-continuous
in its second variable. -/
lemma exists_not_isRightContinuousSecond : ∃ F, ¬ IsRightContinuousSecond F :=
  ⟨SNorm.drastic, not_isRightContinuousSecond_snorm_drastic⟩

end BinaryAggregationsAndOneSidedContinuity
