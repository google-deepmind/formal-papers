module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.DeltaSystem
public import PaperLib.SetTheory.Forcing.ChainCondition
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.Real.Cardinality

/-!
# Chain Conditions, Rasiowa–Sikorski, and Martin's Axiom

This module develops forcing preorders (oriented downward so `q ≤ p` means that `q` extends or
strengthens `p`), compatibility and forcing antichains, downward-dense sets and generic order
filters, the countable chain condition (`ccc`) and Knaster's condition (Property K) together with
product permanence, Cohen's partial order of finite partial functions without decidable-equality
restrictions, the Rasiowa–Sikorski theorem, Martin's Axiom `MA(κ)`, Cohen's diagonalization
refutation at the continuum `𝔠 = 2 ^ ℵ₀`, and the ZFC dichotomy between the Continuum Hypothesis
`CH` (`𝔠 = ℵ₁`) and `MA(ℵ₁)`:

1. **Forcing preorders, compatibility, dense sets, generic filters, `ccc`, Knaster's condition, and
   `Forcing` bridges**:
   `Order.Compatible`, `Order.Incompatible`, `Order.IsForcingAntichain`, `Order.IsDenseSet` (with
   duality bridge `Order.isDenseSet_iff_isCofinal_ofDual` to `IsCofinal`), `Order.PFilter.IsGeneric`
   on `Order.PFilter`, `Order.HasCountableChainCondition`, and `Order.HasKnasterCondition` (at
   `[LE P]` generality), together with canonical bridge equivalences and conversions on
   `[Preorder P]` identifying them with `Forcing.Compat`, `IsAntichain Forcing.Compat`,
   `Forcing.IsDense`, `Forcing.HasCCC`, `Forcing.HasChainCondition P (Cardinal.aleph 1)`, and
   `Forcing.IsKnaster`.
2. **Countable preorders, the Knaster–`ccc` hierarchy, and product permanence**:
   every countable type with `[LE P]` satisfies `Order.HasKnasterCondition`, Knaster's condition
   unconditionally implies `Order.HasCountableChainCondition`, and `Order.HasKnasterCondition`
   is preserved under coordinatewise products `P × Q` of preorders (delegating to
   `Forcing.instIsKnasterProd` from `PaperLib.SetTheory.Forcing.ChainCondition`), yielding `ccc`
   for products of Knaster preorders in ZFC.
3. **Cohen finite partial functions without `[DecidableEq]`**:
   `Order.FinPartialFun I J` models finite partial assignments `p : I → Option J` with finite
   active domain `p.domSet = {i | (p i).isSome}`, ordered by reverse extension `q ≤ p`. Using the
   `[DecidableEq]`-free indexed `Δ`-system theorem
   `Set.exists_uncountable_pairwise_inter_eq_of_finite`
   and uncountable pigeonhole `Set.exists_uncountable_fiber_of_countable`, `Order.FinPartialFun I J`
   satisfies `Order.HasKnasterCondition` and `Order.HasCountableChainCondition` for every index
   type `I` and countable value type `J`.
4. **Rasiowa–Sikorski, Martin's Axiom, Cohen refutation at `𝔠`, and the `CH` vs. `MA(ℵ₁)`
   dichotomy**:
   `Order.exists_pfilter_isGeneric_of_countable` (delegating to `Forcing.exists_generic_pfilter`)
   constructs a `𝒟`-generic `Order.PFilter P` containing any prescribed condition `p₀ : P` for any
   countable family `𝒟` of downward-dense sets. We define `Cardinal.MartinsAxiom κ` (`MA(κ)`) and
   `Cardinal.ContinuumHypothesis` (`CH`), prove `MA(κ)` for all `κ ≤ ℵ₀` and monotonicity in `κ`,
   refute `MA(𝔠)` in ZFC via finite binary prefix forcing (`Cardinal.not_martinsAxiom_continuum`),
   and establish the sharp dichotomy between `CH` and `MA(ℵ₁)` together with `[Nontrivial]`
   uncountable positive and negative witnesses on `Order.FinPartialFun ℝ Bool` and
   `Order.DiscretePoset ℝ`.

## Main declarations

- `Order.Compatible`, `Order.Incompatible`, `Order.IsForcingAntichain`, `Order.IsDenseSet`,
  `Order.isDenseSet_iff_isCofinal_ofDual`, `Order.PFilter.IsGeneric`,
  `Order.PFilter.compatible_of_mem`: forcing compatibility, strong antichains, downward-dense sets,
  and `𝒟`-generic order filters.
- `Order.HasCountableChainCondition`, `Order.HasKnasterCondition`,
  `Order.compatible_iff_forcingCompat`, `Order.isForcingAntichain_iff_isAntichain_forcingCompat`,
  `Order.isDenseSet_iff_forcingIsDense`, `Order.hasCountableChainCondition_iff_forcingHasCCC`,
  `Order.hasCountableChainCondition_iff_forcingHasChainCondition_aleph_one`,
  `Order.hasKnasterCondition_iff_forcingIsKnaster`,
  `Order.HasCountableChainCondition.toForcingHasCCC`,
  `Order.HasCountableChainCondition.ofForcingHasCCC`,
  `Order.HasKnasterCondition.toForcingIsKnaster`,
  `Order.HasKnasterCondition.ofForcingIsKnaster`,
  `Order.HasKnasterCondition.of_countable`,
  `Order.HasKnasterCondition.hasCountableChainCondition`,
  `Order.HasKnasterCondition.prod`,
  `Order.HasCountableChainCondition.prod_of_hasKnasterCondition`: the countable chain condition,
  Knaster's condition, canonical bridges to `PaperLib.SetTheory.Forcing.ChainCondition`, and
  product permanence.
- `Order.FinPartialFun`, `Order.FinPartialFun.domSet`, `Order.FinPartialFun.empty`,
  `Order.FinPartialFun.single`, `Order.compatible_finPartialFun_iff`,
  `Order.FinPartialFun.instHasKnasterCondition`,
  `Order.FinPartialFun.hasCountableChainCondition`,
  `Order.FinPartialFun.not_countable`: Cohen's poset of finite partial functions and its Knaster
  and `ccc` properties.
- `Order.exists_pfilter_isGeneric_of_countable`: the Rasiowa–Sikorski generic-filter theorem.
- `Cardinal.MartinsAxiom`, `Cardinal.MartinsAxiomFull`, `Cardinal.ContinuumHypothesis`,
  `Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one`,
  `Cardinal.MartinsAxiom.mono`, `Cardinal.martinsAxiom_of_le_aleph0`,
  `Cardinal.martinsAxiom_aleph0`, `Cardinal.not_martinsAxiom_continuum`,
  `Cardinal.MartinsAxiom.lt_continuum`, `Cardinal.MartinsAxiom.aleph_one_lt_continuum`,
  `Cardinal.MartinsAxiom.not_continuumHypothesis`,
  `Cardinal.ContinuumHypothesis.not_martinsAxiom_aleph_one`,
  `Cardinal.ContinuumHypothesis.forall_lt_continuum_martinsAxiom`: Martin's Axiom, Cohen's ZFC
  refutation at `𝔠`, and the `CH` vs. `MA(ℵ₁)` dichotomy.
- `Order.DiscretePoset`, `Order.DiscretePoset.equiv`,
  `Order.DiscretePoset.not_hasCountableChainCondition`,
  `Order.DiscretePoset.not_hasKnasterCondition`,
  `Order.exists_nontrivial_uncountable_knaster_and_non_ccc`,
  `Cardinal.exists_martinsAxiom_and_not_martinsAxiom`: concrete `[Nontrivial]` positive and
  negative witnesses for chain conditions and `Cardinal.MartinsAxiom`.
-/

public section

universe u

namespace Order

section ForcingDefs

/-- Two conditions `p, q : P` in an ordered type `(P, ≤)` are *compatible* (under the downward
forcing convention where `r ≤ p` means `r` extends `p`) if there exists a common extension `r : P`
satisfying `r ≤ p` and `r ≤ q`. -/
def Compatible {P : Type*} [LE P] (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

theorem compatible_def {P : Type*} [LE P] (p q : P) :
    Compatible p q = (∃ r : P, r ≤ p ∧ r ≤ q) := by rfl

@[simp, grind =]
theorem compatible_iff {P : Type*} [LE P] {p q : P} :
    Compatible p q ↔ ∃ r : P, r ≤ p ∧ r ≤ q := by rfl

/-- Compatibility is reflexive on any preorder. -/
theorem Compatible.refl {P : Type*} [Preorder P] (p : P) : Compatible p p :=
  ⟨p, le_rfl, le_rfl⟩

/-- Compatibility is symmetric on any type with `≤`. -/
theorem Compatible.symm {P : Type*} [LE P] {p q : P} (h : Compatible p q) : Compatible q p :=
  let ⟨r, hrp, hrq⟩ := h
  ⟨r, hrq, hrp⟩

/-- Symmetry equivalence for `Order.Compatible`. -/
theorem compatible_comm {P : Type*} [LE P] {p q : P} : Compatible p q ↔ Compatible q p :=
  ⟨Compatible.symm, Compatible.symm⟩

/-- In a preorder, `p ≤ q` implies that `p` and `q` are compatible (witnessed by `p`). -/
theorem Compatible.of_le_left {P : Type*} [Preorder P] {p q : P} (h : p ≤ q) : Compatible p q :=
  ⟨p, le_rfl, h⟩

/-- In a preorder, `q ≤ p` implies that `p` and `q` are compatible (witnessed by `q`). -/
theorem Compatible.of_le_right {P : Type*} [Preorder P] {p q : P} (h : q ≤ p) : Compatible p q :=
  ⟨q, h, le_rfl⟩

/-- Coordinatewise characterization of compatibility in a product order `P × Q`. -/
@[simp high]
theorem compatible_prod_iff {P Q : Type*} [LE P] [LE Q] {x y : P × Q} :
    Compatible x y ↔ Compatible x.1 y.1 ∧ Compatible x.2 y.2 := by
  simp only [compatible_iff, Prod.exists]
  exact ⟨fun ⟨r₁, r₂, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ ↦ ⟨⟨r₁, h₁, h₃⟩, ⟨r₂, h₂, h₄⟩⟩,
    fun ⟨⟨r₁, h₁, h₃⟩, ⟨r₂, h₂, h₄⟩⟩ ↦ ⟨r₁, r₂, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩⟩

/-- Two conditions `p, q : P` are *incompatible* if they admit no common lower bound in `P`. -/
def Incompatible {P : Type*} [LE P] (p q : P) : Prop :=
  ¬ Compatible p q

theorem incompatible_def {P : Type*} [LE P] (p q : P) :
    Incompatible p q = ¬ Compatible p q := by rfl

@[simp, grind =]
theorem incompatible_iff {P : Type*} [LE P] {p q : P} :
    Incompatible p q ↔ ¬ Compatible p q := by rfl

/-- Incompatibility is symmetric on any type with `≤`. -/
theorem Incompatible.symm {P : Type*} [LE P] {p q : P} (h : Incompatible p q) :
    Incompatible q p :=
  fun hqp ↦ h hqp.symm

/-- Incompatible elements in a preorder are necessarily distinct. -/
theorem Incompatible.ne {P : Type*} [Preorder P] {p q : P} (h : Incompatible p q) : p ≠ q :=
  fun hpq ↦ h (hpq ▸ Compatible.refl p)

/-- A subset `A : Set P` is a *strong antichain* (or *forcing antichain*) if any two distinct
elements of `A` are incompatible in `P`. -/
def IsForcingAntichain {P : Type*} [LE P] (A : Set P) : Prop :=
  A.Pairwise Incompatible

theorem isForcingAntichain_def {P : Type*} [LE P] (A : Set P) :
    IsForcingAntichain A = A.Pairwise Incompatible := by rfl

@[simp, grind =]
theorem isForcingAntichain_iff {P : Type*} [LE P] {A : Set P} :
    IsForcingAntichain A ↔ A.Pairwise Incompatible := by rfl

/-- Any subset of a forcing antichain is a forcing antichain. -/
theorem IsForcingAntichain.mono {P : Type*} [LE P] {A B : Set P} (hAB : A ⊆ B)
    (hB : IsForcingAntichain B) : IsForcingAntichain A :=
  Set.Pairwise.mono hAB hB

@[simp high]
theorem isForcingAntichain_empty {P : Type*} [LE P] : IsForcingAntichain (∅ : Set P) :=
  Set.pairwise_empty Incompatible

@[simp high]
theorem isForcingAntichain_singleton {P : Type*} [LE P] (p : P) :
    IsForcingAntichain ({p} : Set P) :=
  Set.pairwise_singleton p Incompatible

/-- A subset `D : Set P` is *downward dense* (or *dense* in the forcing sense) if every condition
`p : P` admits an extension `q ∈ D` with `q ≤ p`. -/
def IsDenseSet {P : Type*} [LE P] (D : Set P) : Prop :=
  ∀ p : P, ∃ q ∈ D, q ≤ p

theorem isDenseSet_def {P : Type*} [LE P] (D : Set P) :
    IsDenseSet D = (∀ p : P, ∃ q ∈ D, q ≤ p) := by rfl

@[simp, grind =]
theorem isDenseSet_iff {P : Type*} [LE P] {D : Set P} :
    IsDenseSet D ↔ ∀ p : P, ∃ q ∈ D, q ≤ p := by rfl

@[simp high]
theorem isDenseSet_univ {P : Type*} [Preorder P] : IsDenseSet (Set.univ : Set P) :=
  fun p ↦ ⟨p, Set.mem_univ p, le_rfl⟩

/-- Any superset of a downward-dense set is downward dense. -/
theorem IsDenseSet.mono {P : Type*} [LE P] {D E : Set P} (hDE : D ⊆ E) (hD : IsDenseSet D) :
    IsDenseSet E := by
  intro p
  obtain ⟨q, hqD, hqp⟩ := hD p
  exact ⟨q, hDE hqD, hqp⟩

/-- Downward density of `D : Set P` in a preorder `P` is equivalent to cofinality of `D` in the
order dual `Pᵒᵈ` (`IsCofinal (OrderDual.ofDual ⁻¹' D)`). -/
theorem isDenseSet_iff_isCofinal_ofDual {P : Type*} [Preorder P] {D : Set P} :
    IsDenseSet D ↔ IsCofinal (OrderDual.ofDual ⁻¹' D) := by
  rfl

/-- Any two conditions belonging to a filter `G : Order.PFilter P` are compatible in `P`. -/
theorem PFilter.compatible_of_mem {P : Type*} [Preorder P] {G : Order.PFilter P} {p q : P}
    (hp : p ∈ G) (hq : q ∈ G) : Compatible p q :=
  G.compat hp hq

/-- An ordered type `(P, ≤)` satisfies the *countable chain condition* (`ccc`) if every strong
(forcing) antichain `A : Set P` is countable. -/
class HasCountableChainCondition (P : Type*) [LE P] : Prop where
  /-- Every forcing antichain in `P` is countable. -/
  countable_of_isForcingAntichain : ∀ ⦃A : Set P⦄, IsForcingAntichain A → A.Countable

/-- Characterization of `Order.HasCountableChainCondition`. -/
theorem hasCountableChainCondition_iff {P : Type*} [LE P] :
    HasCountableChainCondition P ↔ ∀ ⦃A : Set P⦄, IsForcingAntichain A → A.Countable :=
  ⟨fun h ↦ h.countable_of_isForcingAntichain, fun h ↦ ⟨h⟩⟩

/-- An ordered type `(P, ≤)` satisfies *Knaster's condition* (*Property K*) if every uncountable
subset `U : Set P` contains an uncountable pairwise-compatible subset `V ⊆ U`. -/
class HasKnasterCondition (P : Type*) [LE P] : Prop where
  /-- Every uncountable subset of `P` contains an uncountable pairwise-compatible subset. -/
  exists_uncountable_pairwise_compatible :
    ∀ ⦃U : Set P⦄, ¬ U.Countable → ∃ V ⊆ U, ¬ V.Countable ∧ V.Pairwise Compatible

/-- Characterization of `Order.HasKnasterCondition`. -/
theorem hasKnasterCondition_iff {P : Type*} [LE P] :
    HasKnasterCondition P ↔
      ∀ ⦃U : Set P⦄, ¬ U.Countable → ∃ V ⊆ U, ¬ V.Countable ∧ V.Pairwise Compatible :=
  ⟨fun h ↦ h.exists_uncountable_pairwise_compatible, fun h ↦ ⟨h⟩⟩

/-- Bridge equivalence identifying `Order.Compatible` with `Forcing.Compat` on any preorder. -/
theorem compatible_iff_forcingCompat {P : Type*} [Preorder P] {p q : P} :
    Compatible p q ↔ Forcing.Compat p q :=
  Iff.rfl

/-- Bridge equivalence identifying `Order.IsForcingAntichain` with `IsAntichain Forcing.Compat` on
any preorder. -/
theorem isForcingAntichain_iff_isAntichain_forcingCompat {P : Type*} [Preorder P] {A : Set P} :
    IsForcingAntichain A ↔ IsAntichain (Forcing.Compat (P := P)) A :=
  Iff.rfl

/-- Bridge equivalence identifying `Order.IsDenseSet` with `Forcing.IsDense` on any preorder. -/
theorem isDenseSet_iff_forcingIsDense {P : Type*} [Preorder P] {D : Set P} :
    IsDenseSet D ↔ Forcing.IsDense D := by
  simp only [isDenseSet_iff, Forcing.isDense_iff]
  exact forall_congr' fun _ ↦ exists_congr fun _ ↦ and_comm

/-- Bridge equivalence identifying `Order.HasCountableChainCondition` with `Forcing.HasCCC` on any
preorder. -/
theorem hasCountableChainCondition_iff_forcingHasCCC {P : Type*} [Preorder P] :
    HasCountableChainCondition P ↔ Forcing.HasCCC P := by
  rw [hasCountableChainCondition_iff, Forcing.hasCCC_iff]
  rfl

/-- Bridge equivalence identifying `Order.HasCountableChainCondition P` with the `ℵ₁`-chain
condition `Forcing.HasChainCondition P (Cardinal.aleph 1)` on any preorder `P : Type u`. -/
theorem hasCountableChainCondition_iff_forcingHasChainCondition_aleph_one {P : Type u}
    [Preorder P] :
    HasCountableChainCondition P ↔ Forcing.HasChainCondition P (Cardinal.aleph 1) :=
  hasCountableChainCondition_iff_forcingHasCCC.trans
    Forcing.hasChainCondition_aleph_one_iff_hasCCC.symm

/-- Bridge equivalence identifying `Order.HasKnasterCondition` with `Forcing.IsKnaster` on any
preorder. -/
theorem hasKnasterCondition_iff_forcingIsKnaster {P : Type*} [Preorder P] :
    HasKnasterCondition P ↔ Forcing.IsKnaster P := by
  rw [hasKnasterCondition_iff, Forcing.isKnaster_iff]
  rfl

/-- Converts `Order.HasCountableChainCondition P` to `Forcing.HasCCC P` on any preorder. -/
theorem HasCountableChainCondition.toForcingHasCCC {P : Type*} [Preorder P]
    (h : HasCountableChainCondition P) : Forcing.HasCCC P :=
  hasCountableChainCondition_iff_forcingHasCCC.mp h

/-- Converts `Forcing.HasCCC P` to `Order.HasCountableChainCondition P` on any preorder. -/
theorem HasCountableChainCondition.ofForcingHasCCC {P : Type*} [Preorder P]
    (h : Forcing.HasCCC P) : HasCountableChainCondition P :=
  hasCountableChainCondition_iff_forcingHasCCC.mpr h

/-- Converts `Order.HasKnasterCondition P` to `Forcing.IsKnaster P` on any preorder. -/
theorem HasKnasterCondition.toForcingIsKnaster {P : Type*} [Preorder P]
    (h : HasKnasterCondition P) : Forcing.IsKnaster P :=
  hasKnasterCondition_iff_forcingIsKnaster.mp h

/-- Converts `Forcing.IsKnaster P` to `Order.HasKnasterCondition P` on any preorder. -/
theorem HasKnasterCondition.ofForcingIsKnaster {P : Type*} [Preorder P]
    (h : Forcing.IsKnaster P) : HasKnasterCondition P :=
  hasKnasterCondition_iff_forcingIsKnaster.mpr h

end ForcingDefs

section KnasterHierarchy

/-- Every countable type with `≤` satisfies Knaster's condition vacuously, since it possesses no
uncountable subsets. -/
instance HasKnasterCondition.of_countable {P : Type*} [LE P] [Countable P] :
    HasKnasterCondition P where
  exists_uncountable_pairwise_compatible _ hU := False.elim (hU (Set.to_countable _))

/-- **Knaster Implies `ccc`**: every ordered type `(P, ≤)` satisfying Knaster's condition satisfies
the countable chain condition. -/
theorem HasKnasterCondition.hasCountableChainCondition {P : Type*} [LE P]
    [HasKnasterCondition P] : HasCountableChainCondition P where
  countable_of_isForcingAntichain A hA := by
    by_contra hunc
    obtain ⟨V, hVA, hV_unc, hV_compat⟩ :=
      HasKnasterCondition.exists_uncountable_pairwise_compatible hunc
    have hnt : V.Nontrivial := by
      by_contra hnot
      exact hV_unc (Set.not_nontrivial_iff.mp hnot).countable
    obtain ⟨p, hp, q, hq, hpq⟩ := hnt
    exact hA (hVA hp) (hVA hq) hpq (hV_compat hp hq hpq)

/-- Typeclass instance deriving `Order.HasCountableChainCondition P` from
`Order.HasKnasterCondition P`. -/
instance instHasCountableChainConditionOfHasKnasterCondition {P : Type*} [LE P]
    [HasKnasterCondition P] : HasCountableChainCondition P :=
  HasKnasterCondition.hasCountableChainCondition

/-- **Product Permanence of Knaster's Condition**: if `(P, ≤)` and `(Q, ≤)` are preorders
satisfying Knaster's condition, then the coordinatewise product preorder `P × Q` satisfies
Knaster's condition. -/
theorem HasKnasterCondition.prod {P Q : Type*} [Preorder P] [Preorder Q]
    [HasKnasterCondition P] [HasKnasterCondition Q] : HasKnasterCondition (P × Q) :=
  have : Forcing.IsKnaster P := HasKnasterCondition.toForcingIsKnaster inferInstance
  have : Forcing.IsKnaster Q := HasKnasterCondition.toForcingIsKnaster inferInstance
  HasKnasterCondition.ofForcingIsKnaster Forcing.instIsKnasterProd

/-- Coordinatewise product instance for `Order.HasKnasterCondition`. -/
instance instHasKnasterConditionProd {P Q : Type*} [Preorder P] [Preorder Q]
    [HasKnasterCondition P] [HasKnasterCondition Q] : HasKnasterCondition (P × Q) :=
  HasKnasterCondition.prod

/-- The coordinatewise product of two Knaster preorders satisfies the countable chain condition in
ZFC. -/
theorem HasCountableChainCondition.prod_of_hasKnasterCondition {P Q : Type*}
    [Preorder P] [Preorder Q] [HasKnasterCondition P] [HasKnasterCondition Q] :
    HasCountableChainCondition (P × Q) :=
  HasKnasterCondition.prod.hasCountableChainCondition

end KnasterHierarchy

section FinPartialFun

/-- **Cohen's Poset of Finite Partial Functions (`Fn(I, J)`)**: a finite partial function from an
index type `I` to a value type `J` (requiring no `DecidableEq` on `I` or `J`), represented by an
`Option J`-valued assignment `toFun : I → Option J` whose active domain `{i | (toFun i).isSome}`
is finite. -/
@[ext]
structure FinPartialFun (I J : Type*) where
  /-- Underlying partial assignment into `Option J`. -/
  toFun : I → Option J
  /-- Finiteness of the active domain `{i | (toFun i).isSome}`. -/
  finite_dom : {i : I | (toFun i).isSome}.Finite

namespace FinPartialFun

/-- `FunLike` coercion of a finite partial function `p : FinPartialFun I J` to `I → Option J`. -/
instance instFunLike {I J : Type*} : FunLike (FinPartialFun I J) I (Option J) where
  coe p := p.toFun
  coe_injective _ _ h := FinPartialFun.ext h

/-- The underlying map `p.toFun` of a finite partial function agrees with its `FunLike` coercion. -/
theorem toFun_eq_coe {I J : Type*} (p : FinPartialFun I J) :
    p.toFun = (p : I → Option J) := by
  rfl

@[simp, grind =]
theorem coe_mk {I J : Type*} (f : I → Option J) (hf : {i : I | (f i).isSome}.Finite) :
    ((⟨f, hf⟩ : FinPartialFun I J) : I → Option J) = f := by
  rfl

@[simp, grind =]
theorem mk_apply {I J : Type*} (f : I → Option J) (hf : {i : I | (f i).isSome}.Finite) (i : I) :
    (⟨f, hf⟩ : FinPartialFun I J) i = f i := by
  rfl

/-- Active domain `{i : I | (p.toFun i).isSome}` of a finite partial function
`p : FinPartialFun I J`. -/
def domSet {I J : Type*} (p : FinPartialFun I J) : Set I :=
  {i : I | (p.toFun i).isSome}

/-- Definitional equality unfolding `Order.FinPartialFun.domSet`. -/
theorem domSet_def {I J : Type*} (p : FinPartialFun I J) :
    p.domSet = {i : I | (p.toFun i).isSome} := by
  rfl

@[simp, grind =]
theorem mem_domSet_iff {I J : Type*} {p : FinPartialFun I J} {i : I} :
    i ∈ p.domSet ↔ (p.toFun i).isSome := by
  rfl

/-- The active domain `p.domSet` of any `p : FinPartialFun I J` is finite. -/
theorem finite_domSet {I J : Type*} (p : FinPartialFun I J) : p.domSet.Finite :=
  p.finite_dom

/-- The empty partial function in `FinPartialFun I J`, undefined everywhere. -/
def empty {I J : Type*} : FinPartialFun I J where
  toFun _ := none
  finite_dom := by simp

/-- Definitional equality unfolding `Order.FinPartialFun.empty`. -/
theorem empty_def {I J : Type*} :
    (empty : FinPartialFun I J) = ⟨fun _ ↦ none, by simp⟩ := by
  rfl

@[simp, grind =]
theorem empty_apply {I J : Type*} (i : I) : (empty : FinPartialFun I J) i = none := by
  rfl

@[simp]
theorem empty_toFun {I J : Type*} (i : I) : (empty : FinPartialFun I J).toFun i = none := by
  rfl

@[simp]
theorem domSet_empty {I J : Type*} : (empty : FinPartialFun I J).domSet = ∅ := by
  ext i
  simp [mem_domSet_iff]

/-- `FinPartialFun I J` is always inhabited by `FinPartialFun.empty`. -/
instance instInhabited {I J : Type*} : Inhabited (FinPartialFun I J) :=
  ⟨empty⟩

/-- Reverse-extension partial order on `FinPartialFun I J`: `q ≤ p` means `q` extends `p`, i.e.,
every value assigned by `p` is also assigned identically by `q`. -/
instance instPartialOrder {I J : Type*} : PartialOrder (FinPartialFun I J) where
  le q p := ∀ i (b : J), p.toFun i = some b → q.toFun i = some b
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ i b h := h₁ i b (h₂ i b h)
  le_antisymm q p hqp hpq := by
    refine FinPartialFun.ext (funext fun i ↦ ?_)
    cases hp : p.toFun i with
    | none =>
      cases hq : q.toFun i with
      | none => rfl
      | some b => exact (hpq i b hq).symm.trans hp
    | some b => exact hqp i b hp

@[simp, grind =]
theorem le_iff {I J : Type*} {q p : FinPartialFun I J} :
    q ≤ p ↔ ∀ i (b : J), p.toFun i = some b → q.toFun i = some b := by
  rfl

/-- Reverse extension `q ≤ p` reverses inclusion on active domains (`p.domSet ⊆ q.domSet`). -/
theorem domSet_subset_of_le {I J : Type*} {q p : FinPartialFun I J} (h : q ≤ p) :
    p.domSet ⊆ q.domSet := by
  intro i hi
  rw [mem_domSet_iff, Option.isSome_iff_exists] at hi ⊢
  obtain ⟨b, hb⟩ := hi
  exact ⟨b, le_iff.mp h i b hb⟩

/-- Single-point partial assignment sending `i : I` to `some b` and all other indices to `none`,
defined without `[DecidableEq I]` via classical proposition decidability. -/
noncomputable def single {I J : Type*} (i : I) (b : J) : FinPartialFun I J :=
  ⟨fun x ↦ @ite _ (x = i) (Classical.propDecidable (x = i)) (some b) none,
    (Set.finite_singleton i).subset fun x hx ↦ by
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hnone :
          @ite _ (x = i) (Classical.propDecidable (x = i)) (some b) none = none :=
        (@ite_eq_right_iff _ (x = i) (Classical.propDecidable (x = i)) (some b) none).mpr
          fun h ↦ False.elim (hne h)
      change (@ite _ (x = i) (Classical.propDecidable (x = i)) (some b) none).isSome = true at hx
      rw [hnone] at hx
      exact Bool.false_ne_true hx⟩

/-- Definitional equality unfolding the underlying map of `Order.FinPartialFun.single`. -/
theorem single_def {I J : Type*} (i : I) (b : J) :
    (single i b : I → Option J) =
      fun x ↦ @ite _ (x = i) (Classical.propDecidable (x = i)) (some b) none := by
  rfl

@[simp, grind =]
theorem single_apply {I J : Type*} [DecidableEq I] (i : I) (b : J) (x : I) :
    single i b x = if x = i then some b else none := by
  change @ite _ (x = i) (Classical.propDecidable (x = i)) (some b) none =
    if x = i then some b else none
  congr

@[simp]
theorem single_self {I J : Type*} (i : I) (b : J) :
    single i b i = some b := by
  classical
  simp

/-- Evaluating `FinPartialFun.single i b` away from `i` yields `none`. -/
theorem single_of_ne {I J : Type*} {i x : I} (b : J) (hx : x ≠ i) :
    single i b x = none := by
  classical
  simp [hx]

/-- For any fixed value `b : J`, the map `i ↦ FinPartialFun.single i b` is injective. -/
theorem single_left_injective {I J : Type*} (b : J) :
    Function.Injective (fun i : I ↦ single i b) := by
  intro i₁ i₂ h
  by_contra hne
  have h₁ : single i₁ b i₁ = single i₂ b i₁ := DFunLike.congr_fun h i₁
  rw [single_self, single_of_ne b hne] at h₁
  exact Option.some_ne_none b h₁

/-- Whenever `I` and `J` are nonempty, `FinPartialFun I J` is nontrivial (witnessed by `empty` and
a singleton partial function). -/
instance instNontrivial {I J : Type*} [Nonempty I] [Nonempty J] :
    Nontrivial (FinPartialFun I J) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨b⟩ := ‹Nonempty J›
  refine ⟨empty, single i b, fun h ↦ ?_⟩
  have hi : (empty : FinPartialFun I J) i = single i b i := DFunLike.congr_fun h i
  rw [empty_apply, single_self] at hi
  exact Option.some_ne_none b hi.symm

/-- Whenever `I` is uncountable and `J` is nonempty, Cohen's poset `FinPartialFun I J` is
uncountable. -/
theorem not_countable {I J : Type*} [Uncountable I] [Nonempty J] :
    ¬ Countable (FinPartialFun I J) := by
  obtain ⟨b⟩ := ‹Nonempty J›
  intro hcnt
  have hI : Countable I := Function.Injective.countable (single_left_injective b)
  exact not_countable_iff.mpr ‹Uncountable I› hI

end FinPartialFun

/-- Two finite partial functions `p, q : FinPartialFun I J` are compatible in the reverse-extension
order if and only if they agree on the intersection `p.domSet ∩ q.domSet` of their active
domains. -/
theorem compatible_finPartialFun_iff {I J : Type*} {p q : FinPartialFun I J} :
    Compatible p q ↔ ∀ i ∈ p.domSet ∩ q.domSet, p.toFun i = q.toFun i := by
  rw [compatible_iff]
  constructor
  · rintro ⟨r, hrp, hrq⟩ i ⟨hip, hiq⟩
    rw [FinPartialFun.mem_domSet_iff, Option.isSome_iff_exists] at hip hiq
    obtain ⟨bp, hbp⟩ := hip
    obtain ⟨bq, hbq⟩ := hiq
    have hr₁ : r.toFun i = some bp := FinPartialFun.le_iff.mp hrp i bp hbp
    have hr₂ : r.toFun i = some bq := FinPartialFun.le_iff.mp hrq i bq hbq
    rw [hbp, hbq, ← hr₁, hr₂]
  · intro h
    refine ⟨⟨fun i ↦ (p.toFun i).or (q.toFun i), ?_⟩, ?_, ?_⟩
    · refine (p.finite_dom.union q.finite_dom).subset fun i hi ↦ ?_
      change ((p.toFun i).or (q.toFun i)).isSome = true at hi
      cases hp : p.toFun i with
      | none =>
        rw [hp, Option.none_or] at hi
        exact Or.inr hi
      | some b =>
        exact Or.inl (by simp [hp])
    · intro i b hbp
      change (p.toFun i).or (q.toFun i) = some b
      rw [hbp]
      rfl
    · intro i b hbq
      change (p.toFun i).or (q.toFun i) = some b
      cases hp : p.toFun i with
      | none => exact hbq
      | some bp =>
        have hip : i ∈ p.domSet := by simp [FinPartialFun.mem_domSet_iff, hp]
        have hiq : i ∈ q.domSet := by simp [FinPartialFun.mem_domSet_iff, hbq]
        have heq : p.toFun i = q.toFun i := h i ⟨hip, hiq⟩
        rw [hp] at heq
        exact heq.trans hbq

/-- **Knaster Property of Cohen Finite Partial Functions**: for every index type `I` and every
countable value type `J`, Cohen's poset `FinPartialFun I J` ordered by reverse extension satisfies
Knaster's condition. -/
instance FinPartialFun.instHasKnasterCondition {I J : Type*} [Countable J] :
    HasKnasterCondition (FinPartialFun I J) where
  exists_uncountable_pairwise_compatible U hU := by
    obtain ⟨r, U₀, hr_fin, hU₀_sub, hU₀_unc, hU₀_pw⟩ :=
      Set.exists_uncountable_pairwise_inter_eq_of_finite hU
        (F := FinPartialFun.domSet) fun p _ ↦ p.finite_domSet
    have : Finite r := hr_fin.to_subtype
    obtain ⟨g, hV_unc⟩ :=
      Set.exists_uncountable_fiber_of_countable hU₀_unc
        (fun p : FinPartialFun I J ↦ fun x : r ↦ p.toFun x.val)
    refine ⟨{p ∈ U₀ | (fun x : r ↦ p.toFun x.val) = g},
      (Set.sep_subset _ _).trans hU₀_sub, hV_unc, ?_⟩
    intro p hp q hq hpq
    rw [compatible_finPartialFun_iff, hU₀_pw hp.1 hq.1 hpq]
    intro i hi
    exact congrFun (hp.2.trans hq.2.symm) ⟨i, hi⟩

/-- For every index type `I` and every countable value type `J`, Cohen's poset `FinPartialFun I J`
satisfies the countable chain condition. -/
theorem FinPartialFun.hasCountableChainCondition {I J : Type*} [Countable J] :
    HasCountableChainCondition (FinPartialFun I J) :=
  FinPartialFun.instHasKnasterCondition.hasCountableChainCondition

end FinPartialFun

section RasiowaSikorski

/-- **Rasiowa–Sikorski Theorem**: for any preorder `(P, ≤)`, any initial condition `p₀ : P`, and any
countable collection `𝒟 : Set (Set P)` of downward-dense subsets of `P`, there exists a
`𝒟`-generic filter `G : Order.PFilter P` containing `p₀`. -/
theorem exists_pfilter_isGeneric_of_countable {P : Type*} [Preorder P] (p₀ : P)
    {𝒟 : Set (Set P)} (h𝒟 : 𝒟.Countable) (hdense : ∀ D ∈ 𝒟, IsDenseSet D) :
    ∃ G : Order.PFilter P, p₀ ∈ G ∧ G.IsGeneric 𝒟 :=
  Forcing.exists_generic_pfilter 𝒟 h𝒟
    (fun D hD ↦ isDenseSet_iff_forcingIsDense.mp (hdense D hD)) p₀

end RasiowaSikorski

end Order

namespace Cardinal

section MartinsAxiom

/-- **Martin's Axiom at `κ` (`MA(κ)`)**: for every nonempty preorder `P : Type u` satisfying the
countable chain condition and every family `𝒟 : Set (Set P)` of downward-dense subsets of `P` with
`Cardinal.mk 𝒟 ≤ κ`, there exists a `𝒟`-generic order filter `G : Order.PFilter P`. -/
def MartinsAxiom (κ : Cardinal.{u}) : Prop :=
  ∀ (P : Type u) [Preorder P] [Nonempty P], Order.HasCountableChainCondition P →
    ∀ (𝒟 : Set (Set P)), (∀ D ∈ 𝒟, Order.IsDenseSet D) →
      Cardinal.mk 𝒟 ≤ κ → ∃ G : Order.PFilter P, G.IsGeneric 𝒟

/-- Definitional equality unfolding `Cardinal.MartinsAxiom`. -/
theorem martinsAxiom_def (κ : Cardinal.{u}) :
    MartinsAxiom κ =
      (∀ (P : Type u) [Preorder P] [Nonempty P], Order.HasCountableChainCondition P →
        ∀ (𝒟 : Set (Set P)), (∀ D ∈ 𝒟, Order.IsDenseSet D) →
          Cardinal.mk 𝒟 ≤ κ → ∃ G : Order.PFilter P, G.IsGeneric 𝒟) := by
  rfl

/-- Characterization of `Cardinal.MartinsAxiom κ`. -/
theorem martinsAxiom_iff {κ : Cardinal.{u}} :
    MartinsAxiom κ ↔
      ∀ (P : Type u) [Preorder P] [Nonempty P], Order.HasCountableChainCondition P →
        ∀ (𝒟 : Set (Set P)), (∀ D ∈ 𝒟, Order.IsDenseSet D) →
          Cardinal.mk 𝒟 ≤ κ → ∃ G : Order.PFilter P, G.IsGeneric 𝒟 := by
  rfl

/-- **Full Martin's Axiom (`MA`)**: `MA(κ)` holds for every cardinal `κ < 𝔠` strictly below the
continuum. -/
def MartinsAxiomFull : Prop :=
  ∀ κ : Cardinal.{u}, κ < Cardinal.continuum → MartinsAxiom κ

theorem martinsAxiomFull_def :
    MartinsAxiomFull.{u} = (∀ κ : Cardinal.{u}, κ < Cardinal.continuum → MartinsAxiom κ) := by rfl

@[simp, grind =]
theorem martinsAxiomFull_iff :
    MartinsAxiomFull.{u} ↔ ∀ κ : Cardinal.{u}, κ < Cardinal.continuum → MartinsAxiom κ := by rfl

/-- **The Continuum Hypothesis (`CH`)**: the cardinality of the continuum `𝔠 = 2 ^ ℵ₀` equals the
first uncountable cardinal `ℵ₁`. -/
def ContinuumHypothesis : Prop :=
  Cardinal.continuum.{0} = Cardinal.aleph 1

/-- Definitional equality unfolding `Cardinal.ContinuumHypothesis`. -/
theorem continuumHypothesis_def :
    ContinuumHypothesis = (Cardinal.continuum.{0} = Cardinal.aleph 1) := by
  rfl

@[simp, grind =]
theorem continuumHypothesis_iff :
    ContinuumHypothesis ↔ Cardinal.continuum.{0} = Cardinal.aleph 1 := by
  rfl

/-- Universe-polymorphic equivalence for `Cardinal.ContinuumHypothesis`: `CH` holds if and only if
`Cardinal.continuum.{u} = Cardinal.aleph 1` in any universe `u`. -/
theorem continuumHypothesis_iff_continuum_eq_aleph_one :
    ContinuumHypothesis ↔ Cardinal.continuum.{u} = Cardinal.aleph 1 := by
  rw [continuumHypothesis_iff, ← Cardinal.lift_inj.{0, u}]
  simp

/-- Downward monotonicity of Martin's Axiom in the cardinal bound: if `κ₁ ≤ κ₂` and `MA(κ₂)` holds,
then `MA(κ₁)` holds. -/
theorem MartinsAxiom.mono {κ₁ κ₂ : Cardinal.{u}} (h : κ₁ ≤ κ₂) (hma : MartinsAxiom κ₂) :
    MartinsAxiom κ₁ :=
  fun P _ _ hccc 𝒟 hdense hmk ↦ hma P hccc 𝒟 hdense (hmk.trans h)

/-- **Unconditional ZFC Range of `MA(κ)` (`κ ≤ ℵ₀`)**: by the Rasiowa–Sikorski theorem,
`Cardinal.MartinsAxiom κ` holds unconditionally in ZFC (formalized under standard Lean axioms) for
every cardinal `κ ≤ ℵ₀`. -/
theorem martinsAxiom_of_le_aleph0 {κ : Cardinal.{u}} (hκ : κ ≤ Cardinal.aleph0) :
    MartinsAxiom κ := by
  intro P _ hne _ 𝒟 hdense hmk
  obtain ⟨p₀⟩ := hne
  have hcnt : 𝒟.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hmk.trans hκ)
  obtain ⟨G, -, hG⟩ := Order.exists_pfilter_isGeneric_of_countable p₀ hcnt hdense
  exact ⟨G, hG⟩

/-- **Martin's Axiom at `ℵ₀` (`MA(ℵ₀)`)**: holds unconditionally in ZFC (formalized in Lean with
standard axioms). -/
theorem martinsAxiom_aleph0 : MartinsAxiom (Cardinal.aleph0 : Cardinal.{u}) :=
  martinsAxiom_of_le_aleph0 le_rfl

/-- Finite binary sequences lifted to `Type u`, ordered by reverse prefix extension for Cohen's
diagonalization refutation of `MA(𝔠)`. -/
private structure BinaryPrefixPoset : Type u where
  /-- Underlying finite binary sequence. -/
  val : List Bool

private instance : Preorder BinaryPrefixPoset.{u} where
  le t s := s.val <+: t.val
  le_refl s := List.prefix_refl s.val
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁

private instance : Nonempty BinaryPrefixPoset.{u} :=
  ⟨⟨[]⟩⟩

private instance : Countable BinaryPrefixPoset.{u} :=
  Function.Injective.countable (f := BinaryPrefixPoset.val) fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h

/-- **Cohen's ZFC Refutation at the Continuum**: `¬ MA(𝔠)` holds unconditionally in ZFC (formalized
under standard Lean axioms), proved by
diagonalizing a hypothetical generic filter on the countable poset `{0, 1}^{<ω}` of finite binary
sequences against the `𝔠`-sized family of dense diagonalization sets
`D_f = {s | ∃ n < |s|, s(n) ≠ f(n)}`. -/
theorem not_martinsAxiom_continuum : ¬ MartinsAxiom (Cardinal.continuum : Cardinal.{u}) := by
  intro hma
  let D : (ℕ → Bool) → Set BinaryPrefixPoset.{u} := fun f ↦
    {s : BinaryPrefixPoset.{u} | ∃ (n : ℕ) (hn : n < s.val.length), s.val[n] ≠ f n}
  let 𝒟 : Set (Set BinaryPrefixPoset.{u}) := Set.range (D ∘ ULift.down.{u})
  have hdense : ∀ S ∈ 𝒟, Order.IsDenseSet S := by
    rintro S ⟨⟨f⟩, rfl⟩ ⟨p⟩
    refine ⟨⟨p ++ [!f p.length]⟩, ?_, List.prefix_append p [!f p.length]⟩
    exact ⟨p.length, by simp, by simp⟩
  have hmk : Cardinal.mk 𝒟 ≤ (Cardinal.continuum : Cardinal.{u}) := by
    calc
      Cardinal.mk 𝒟 ≤ Cardinal.mk (ULift.{u} (ℕ → Bool)) := Cardinal.mk_range_le
      _ = Cardinal.lift.{u} (Cardinal.mk (ℕ → Bool)) := Cardinal.mk_uLift _
      _ = Cardinal.continuum := by simp
  obtain ⟨G, hG⟩ := hma BinaryPrefixPoset.{u} inferInstance 𝒟 hdense hmk
  classical
  let fG : ℕ → Bool := fun n ↦
    if h : ∃ s ∈ G, n < s.val.length then
      h.choose.val[n]'(h.choose_spec.2)
    else false
  have hfG_eq : ∀ s ∈ G, ∀ (n : ℕ) (hn : n < s.val.length), fG n = s.val[n] := by
    intro s hs n hn
    have hex : ∃ t ∈ G, n < t.val.length := ⟨s, hs, hn⟩
    have hfG_n : fG n = hex.choose.val[n]'(hex.choose_spec.2) := by
      dsimp only [fG]
      split_ifs
      rfl
    let t := hex.choose
    have ht : t ∈ G := hex.choose_spec.1
    have hnt : n < t.val.length := hex.choose_spec.2
    obtain ⟨r, -, hrt, hrs⟩ := G.directed t ht s hs
    have h₁ : t.val[n] = r.val[n]'(Nat.lt_of_lt_of_le hnt hrt.length_le) := hrt.getElem hnt
    have h₂ : s.val[n] = r.val[n]'(Nat.lt_of_lt_of_le hn hrs.length_le) := hrs.getElem hn
    exact hfG_n.trans (h₁.trans h₂.symm)
  have hmemD : D fG ∈ 𝒟 := ⟨ULift.up fG, rfl⟩
  obtain ⟨s, ⟨n, hn, hne⟩, hsG⟩ := Order.PFilter.isGeneric_iff.mp hG (D fG) hmemD
  exact hne (hfG_eq s hsG n hn).symm

/-- Whenever `MA(κ)` holds, `κ` is strictly smaller than the continuum `𝔠`. -/
theorem MartinsAxiom.lt_continuum {κ : Cardinal.{u}} (h : MartinsAxiom κ) :
    κ < Cardinal.continuum := by
  by_contra! hle
  exact not_martinsAxiom_continuum (h.mono hle)

/-- Under `MA(ℵ₁)`, the continuum strictly exceeds `ℵ₁` (`ℵ₁ < 𝔠`). -/
theorem MartinsAxiom.aleph_one_lt_continuum
    (h : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) :
    (Cardinal.aleph 1 : Cardinal.{u}) < Cardinal.continuum :=
  h.lt_continuum

/-- `MA(ℵ₁)` refutes the Continuum Hypothesis (`¬ CH`). -/
theorem MartinsAxiom.not_continuumHypothesis
    (h : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) : ¬ ContinuumHypothesis := by
  rw [continuumHypothesis_iff_continuum_eq_aleph_one.{u}]
  exact h.aleph_one_lt_continuum.ne'

/-- Under the Continuum Hypothesis (`CH`), `MA(ℵ₁)` fails (`¬ MA(ℵ₁)`). -/
theorem ContinuumHypothesis.not_martinsAxiom_aleph_one (h : ContinuumHypothesis) :
    ¬ MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}) := by
  rw [← continuumHypothesis_iff_continuum_eq_aleph_one.{u}.mp h]
  exact not_martinsAxiom_continuum

/-- Under the Continuum Hypothesis (`CH`), full Martin's Axiom below the continuum
(`∀ κ < 𝔠, MA(κ)`) holds unconditionally because every cardinal `κ < 𝔠 = ℵ₁` satisfies `κ ≤ ℵ₀`. -/
theorem ContinuumHypothesis.forall_lt_continuum_martinsAxiom (h : ContinuumHypothesis) :
    ∀ κ : Cardinal.{u}, κ < Cardinal.continuum → MartinsAxiom κ := by
  intro κ hκ
  rw [continuumHypothesis_iff_continuum_eq_aleph_one.{u}.mp h] at hκ
  refine martinsAxiom_of_le_aleph0 ?_
  by_contra! hlt
  exact not_le_of_gt hκ (Cardinal.aleph_one_le_iff.mpr hlt)

/-- Under `CH`, full Martin's Axiom `MartinsAxiomFull` (`∀ κ < 𝔠, MA(κ)`) holds unconditionally. -/
theorem ContinuumHypothesis.martinsAxiomFull (h : ContinuumHypothesis) : MartinsAxiomFull.{u} :=
  h.forall_lt_continuum_martinsAxiom

/-- Under `MartinsAxiomFull` and `¬ CH`, `MA(ℵ₁)` holds (`ℵ₁ < 𝔠`). -/
theorem MartinsAxiomFull.martinsAxiom_aleph_one_of_not_continuumHypothesis
    (hma : MartinsAxiomFull.{u}) (hnc : ¬ ContinuumHypothesis) :
    MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}) := by
  refine hma (Cardinal.aleph 1) (lt_of_le_of_ne Cardinal.aleph_one_le_continuum ?_)
  exact fun heq ↦ hnc (continuumHypothesis_iff_continuum_eq_aleph_one.{u}.mpr heq.symm)

/-- Positive and negative witnesses for `Cardinal.MartinsAxiom` in ZFC: `MA(ℵ₀)` holds whereas
`MA(𝔠)` fails. -/
theorem exists_martinsAxiom_and_not_martinsAxiom :
    (∃ κ : Cardinal.{u}, MartinsAxiom κ) ∧ (∃ κ : Cardinal.{u}, ¬ MartinsAxiom κ) :=
  ⟨⟨Cardinal.aleph0, martinsAxiom_aleph0⟩, ⟨Cardinal.continuum, not_martinsAxiom_continuum⟩⟩

end MartinsAxiom

end Cardinal

namespace Order

section Witnesses

/-- Wrapper equipping any type `α` with the discrete equality partial order `x ≤ y ↔ x = y`,
providing a canonical antichain poset on uncountable ground types. -/
@[ext]
structure DiscretePoset (α : Type*) where
  /-- Wraps an element of `α` into `DiscretePoset α`. -/
  of ::
  /-- Extracts the underlying element of `α`. -/
  val : α

namespace DiscretePoset

/-- Canonical equivalence between `DiscretePoset α` and `α`. -/
def equiv (α : Type*) : DiscretePoset α ≃ α where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional equality unfolding `Order.DiscretePoset.equiv`. -/
theorem equiv_def (α : Type*) :
    equiv α = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by
  rfl

@[simp, grind =]
theorem equiv_apply {α : Type*} (x : DiscretePoset α) : equiv α x = x.val := by
  rfl

@[simp, grind =]
theorem equiv_symm_apply {α : Type*} (a : α) : (equiv α).symm a = of a := by
  rfl

/-- Discrete equality partial order on `DiscretePoset α` (`x ≤ y ↔ x = y`). -/
instance instPartialOrder {α : Type*} : PartialOrder (DiscretePoset α) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

@[simp, grind =]
theorem le_iff {α : Type*} {x y : DiscretePoset α} : x ≤ y ↔ x = y := by
  rfl

/-- `DiscretePoset α` inherits `[Nonempty]` from `α`. -/
instance instNonempty {α : Type*} [Nonempty α] : Nonempty (DiscretePoset α) :=
  Nonempty.map of ‹Nonempty α›

/-- `DiscretePoset α` inherits `[Nontrivial]` from `α`. -/
instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (DiscretePoset α) :=
  (equiv α).symm.injective.nontrivial

/-- Two elements of `DiscretePoset α` are compatible if and only if they are equal. -/
@[grind =]
theorem compatible_iff_eq {α : Type*} {x y : DiscretePoset α} :
    Compatible x y ↔ x = y := by
  simp only [Order.compatible_iff, le_iff]
  exact ⟨fun ⟨r, hrx, hry⟩ ↦ hrx.symm.trans hry, fun h ↦ ⟨x, rfl, h⟩⟩

/-- Every distinct pair in `DiscretePoset α` is incompatible, so `Set.univ` is a forcing
antichain. -/
theorem isForcingAntichain_univ (α : Type*) :
    IsForcingAntichain (Set.univ : Set (DiscretePoset α)) := by
  rw [Order.isForcingAntichain_iff]
  intro x _ y _ hxy
  rw [Order.incompatible_iff, compatible_iff_eq]
  exact hxy

/-- Over any uncountable ground type `α`, `DiscretePoset α` fails the countable chain condition. -/
theorem not_hasCountableChainCondition {α : Type*} [Uncountable α] :
    ¬ HasCountableChainCondition (DiscretePoset α) := by
  intro hccc
  have hcnt : (Set.univ : Set (DiscretePoset α)).Countable :=
    hccc.countable_of_isForcingAntichain (isForcingAntichain_univ α)
  have _ : Countable (DiscretePoset α) := Set.countable_univ_iff.mp hcnt
  have hcnt_α : Countable α := Function.Injective.countable (equiv α).symm.injective
  exact not_countable_iff.mpr ‹Uncountable α› hcnt_α

/-- Over any uncountable ground type `α`, `DiscretePoset α` fails Knaster's condition. -/
theorem not_hasKnasterCondition {α : Type*} [Uncountable α] :
    ¬ HasKnasterCondition (DiscretePoset α) :=
  fun hK ↦ not_hasCountableChainCondition (α := α) hK.hasCountableChainCondition

end DiscretePoset

/-- Combined `[Nontrivial]` uncountable positive and negative witnesses for
`Order.HasKnasterCondition` and `Order.HasCountableChainCondition`: `FinPartialFun ℝ Bool` is
nontrivial and uncountable yet satisfies both Knaster's condition and `ccc`, whereas
`DiscretePoset ℝ` is nontrivial and uncountable and fails both `ccc` and Knaster's condition. -/
theorem exists_nontrivial_uncountable_knaster_and_non_ccc :
    (Nontrivial (FinPartialFun ℝ Bool) ∧ ¬ Countable (FinPartialFun ℝ Bool) ∧
      HasKnasterCondition (FinPartialFun ℝ Bool) ∧
      HasCountableChainCondition (FinPartialFun ℝ Bool)) ∧
    (Nontrivial (DiscretePoset ℝ) ∧ ¬ Countable (DiscretePoset ℝ) ∧
      ¬ HasCountableChainCondition (DiscretePoset ℝ) ∧
      ¬ HasKnasterCondition (DiscretePoset ℝ)) := by
  refine ⟨⟨inferInstance, FinPartialFun.not_countable, inferInstance, inferInstance⟩,
    ⟨inferInstance, ?_, DiscretePoset.not_hasCountableChainCondition,
      DiscretePoset.not_hasKnasterCondition⟩⟩
  intro hcnt
  have hR : Countable ℝ :=
    @Function.Injective.countable _ _ hcnt _ (DiscretePoset.equiv ℝ).symm.injective
  exact not_countable_iff.mpr (inferInstance : Uncountable ℝ) hR

end Witnesses

end Order

end
