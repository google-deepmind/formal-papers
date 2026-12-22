/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.PureTypeSystem.Conversion

import Mathlib.Logic.Relation

/-!
# Pure Type System Specifications, Typing Derivations, and Inversion

This module formalizes Barendregt-style Pure Type System (PTS) specifications (`PTSSpec`), standard
two- and three-sort PTS instances (`stlc`, `lambda2`, `lambdaOmega`, `lambdaC`, `lambdaHOL`,
`lambdaUMinus`, `lambdaU`, `typeInType`), context-compatible conversion closures (`CompatClosure`,
`CompatConv`), the PTS typing judgement (`Derivable`) parameterized by a constant signature `sig`
and conversion relation `conv`, context validity (`ValidCtx`), general weakening (`weaken_insert`),
substitution (`subst`), derived arrow/composition typing rules, structural inversion lemmas, and
separation between $\lambda\mathsf{HOL}$ and $\lambda\mathsf{U}^{-}$. All declarations live in
`namespace PaperLib.Computability.TypeTheory.PureTypeSystem` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.TypeTheory.PureTypeSystem.PTSSpec`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.PTSSpec.ofPairs`:
  PTS sort axiom and rule specifications.
* `PaperLib.Computability.TypeTheory.PureTypeSystem.Sort2`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Sort3`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.PTSSpec.stlc`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.PTSSpec.lambda2`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.PTSSpec.lambdaOmega`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.PTSSpec.lambdaC`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.PTSSpec.lambdaHOL`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.PTSSpec.lambdaUMinus`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.PTSSpec.lambdaU`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.PTSSpec.typeInType`:
  standard PTS sort universes and $\lambda$-cube / higher-order logic specifications.
* `PaperLib.Computability.TypeTheory.PureTypeSystem.CompatClosure`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.CompatConv`:
  congruence closure of an auxiliary relation `R` and $\beta R$-convertibility
  (`ConvUnder (CompatClosure R)`).
* `PaperLib.Computability.TypeTheory.PureTypeSystem.EmptySig`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.ClosedAt`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.ValidCtx`:
  PTS typing judgements, context validity, and closedness predicates.

## Main results

* `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable.weaken_insert`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable.subst`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable.arrow_pi`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable.arrow_lam`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable.arrow_app`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable.comp_lam`:
  structural metatheorems and derived non-dependent arrow and composition rules.
* `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable.sort_inv`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable.const_inv`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable.var_zero_inv`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable.pi_inv`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable.lam_inv`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.Derivable.app_inv`:
  inversion lemmas for PTS typing derivations.
* `PaperLib.Computability.TypeTheory.PureTypeSystem.lambdaHOL_not_derivable_impredicative_box`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.lambdaUMinus_derivable_impredicative_box`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.not_derivable_star_star_lambdaHOL`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.exists_derivable_lambdaHOL`,
  `PaperLib.Computability.TypeTheory.PureTypeSystem.exists_not_derivable_lambdaHOL`:
  separation between $\lambda\mathsf{HOL}$ and $\lambda\mathsf{U}^{-}$, consistency of sort
  axioms, and non-vacuity witnesses.

## References

* H. P. Barendregt, *Lambda Calculi with Types*, in *Handbook of Logic in Computer Science*,
  Vol. 2: Background: Computational Structures (S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum,
  eds.), Oxford University Press, 1992, pp. 117–309, ISBN 0-19-853761-1.
* H. Geuvers and M.-J. Nederhof, *Modular proof of strong normalization for the calculus of
  constructions*, Journal of Functional Programming **1** (1991), no. 2, 155–189,
  doi:10.1017/S0956796800020037.
* A. J. C. Hurkens, *A simplification of Girard's paradox*, in *Typed Lambda Calculi and
  Applications* (TLCA 1995), Lecture Notes in Computer Science 902, Springer, 1995, pp. 266–278,
  doi:10.1007/BFb0014058.

## Tags

pure type system, typing judgement, weakening, substitution, inversion, lambda cube, lambda HOL
-/

public section

namespace PaperLib.Computability.TypeTheory.PureTypeSystem

universe u v

/-! ### PTS Specifications and Standard Type Systems -/

/-- Specification of a Pure Type System (PTS) over sorts `S : Type u`, consisting of sort axioms
`s₁ : s₂` and dependent-product formation rules `(s₁, s₂, s₃)`. -/
@[expose] def PTSSpec (S : Type u) : Type u :=
  (S → S → Prop) × (S → S → S → Prop)

/-- Axiom relation `P.axioms s₁ s₂` encoding `⊢ sort s₁ : sort s₂`. -/
@[expose] def PTSSpec.axioms {S : Type u} (P : PTSSpec S) : S → S → Prop :=
  P.1

/-- Rule relation `P.rules s₁ s₂ s₃` encoding formation of `Π x : A. B : s₃` from `A : s₁` and
`B : s₂`. -/
@[expose] def PTSSpec.rules {S : Type u} (P : PTSSpec S) : S → S → S → Prop :=
  P.2

/-- Extensionality for `PTSSpec`: two specifications with equal axiom and rule relations are
equal. -/
@[ext]
theorem PTSSpec.ext {S : Type u} {P₁ P₂ : PTSSpec S}
    (hax : P₁.axioms = P₂.axioms) (hrul : P₁.rules = P₂.rules) :
    P₁ = P₂ :=
  Prod.ext hax hrul

/-- Constructs a PTS specification from Barendregt's two-tuple rule convention where `(s₁, s₂)`
denotes `(s₁, s₂, s₂)`. -/
@[expose] def PTSSpec.ofPairs {S : Type u} (axioms : S → S → Prop) (rules2 : S → S → Prop) :
    PTSSpec S :=
  (axioms, fun s₁ s₂ s₃ ↦ rules2 s₁ s₂ ∧ s₃ = s₂)

/-- Sort axiom projection of `PTSSpec.ofPairs`. -/
@[simp]
theorem PTSSpec.ofPairs_axioms {S : Type u} (axioms : S → S → Prop) (rules2 : S → S → Prop)
    (s₁ s₂ : S) :
    (PTSSpec.ofPairs axioms rules2).axioms s₁ s₂ = axioms s₁ s₂ :=
  rfl

/-- Product rule characterization of `PTSSpec.ofPairs`. -/
@[simp]
theorem PTSSpec.ofPairs_rules {S : Type u} (axioms : S → S → Prop) (rules2 : S → S → Prop)
    (s₁ s₂ s₃ : S) :
    (PTSSpec.ofPairs axioms rules2).rules s₁ s₂ s₃ ↔ rules2 s₁ s₂ ∧ s₃ = s₂ :=
  Iff.rfl

/-- Two-sort PTS universe `{*, □}` for the $\lambda$-cube. -/
inductive Sort2 : Type
  /-- The sort of types/propositions `*`. -/
  | star : Sort2
  /-- The sort of kinds `□`. -/
  | box : Sort2
  deriving DecidableEq, Repr

instance Sort2.instInhabited : Inhabited Sort2 :=
  ⟨.star⟩

instance Sort2.instNontrivial : Nontrivial Sort2 :=
  ⟨⟨.star, .box, fun h ↦ by cases h⟩⟩

/-- Three-sort PTS universe `{*, □, Δ}` for minimal higher-order logic and systems
$\lambda\mathsf{U}^{-}$ and $\lambda\mathsf{U}$. -/
inductive Sort3 : Type
  /-- The sort of propositions `*`. -/
  | star : Sort3
  /-- The sort of small types `□`. -/
  | box : Sort3
  /-- The top sort `Δ` classifying `□`. -/
  | delta : Sort3
  deriving DecidableEq, Repr

instance Sort3.instInhabited : Inhabited Sort3 :=
  ⟨.star⟩

instance Sort3.instNontrivial : Nontrivial Sort3 :=
  ⟨⟨.star, .box, fun h ↦ by cases h⟩⟩

/-- Simply typed $\lambda$-calculus (`λ→`) as a PTS over `Sort2`. -/
@[expose] def PTSSpec.stlc : PTSSpec Sort2 :=
  PTSSpec.ofPairs
    (fun s₁ s₂ ↦ s₁ = .star ∧ s₂ = .box)
    (fun s₁ s₂ ↦ s₁ = .star ∧ s₂ = .star)

/-- System F (`λ2`) as a PTS over `Sort2`. -/
@[expose] def PTSSpec.lambda2 : PTSSpec Sort2 :=
  PTSSpec.ofPairs
    (fun s₁ s₂ ↦ s₁ = .star ∧ s₂ = .box)
    (fun s₁ s₂ ↦ (s₁ = .star ∧ s₂ = .star) ∨ (s₁ = .box ∧ s₂ = .star))

/-- Higher-order polymorphic $\lambda$-calculus (System $F_\omega$, `λω`) as a PTS over
`Sort2`. -/
@[expose] def PTSSpec.lambdaOmega : PTSSpec Sort2 :=
  PTSSpec.ofPairs
    (fun s₁ s₂ ↦ s₁ = .star ∧ s₂ = .box)
    (fun s₁ s₂ ↦ (s₁ = .star ∧ s₂ = .star) ∨ (s₁ = .box ∧ s₂ = .box) ∨
      (s₁ = .box ∧ s₂ = .star))

/-- Calculus of Constructions (`λC`) as a PTS over `Sort2`. -/
@[expose] def PTSSpec.lambdaC : PTSSpec Sort2 :=
  PTSSpec.ofPairs
    (fun s₁ s₂ ↦ s₁ = .star ∧ s₂ = .box)
    (fun _ _ ↦ True)

/-- Minimal Higher-Order Logic (`λHOL`) with sorts `*, □, Δ`, axioms `* : □`, `□ : Δ`, and rules
`(*, *)`, `(□, □)`, `(□, *)`. -/
@[expose] def PTSSpec.lambdaHOL : PTSSpec Sort3 :=
  PTSSpec.ofPairs
    (fun s₁ s₂ ↦ (s₁ = .star ∧ s₂ = .box) ∨ (s₁ = .box ∧ s₂ = .delta))
    (fun s₁ s₂ ↦ (s₁ = .star ∧ s₂ = .star) ∨ (s₁ = .box ∧ s₂ = .box) ∨
      (s₁ = .box ∧ s₂ = .star))

/-- System `λU⁻` extending `λHOL` with the impredicative rule `(Δ, □)`. -/
@[expose] def PTSSpec.lambdaUMinus : PTSSpec Sort3 :=
  PTSSpec.ofPairs
    (fun s₁ s₂ ↦ (s₁ = .star ∧ s₂ = .box) ∨ (s₁ = .box ∧ s₂ = .delta))
    (fun s₁ s₂ ↦ (s₁ = .star ∧ s₂ = .star) ∨ (s₁ = .box ∧ s₂ = .box) ∨
      (s₁ = .box ∧ s₂ = .star) ∨ (s₁ = .delta ∧ s₂ = .box))

/-- System `λU` extending `λU⁻` with the rule `(Δ, *)`. -/
@[expose] def PTSSpec.lambdaU : PTSSpec Sort3 :=
  PTSSpec.ofPairs
    (fun s₁ s₂ ↦ (s₁ = .star ∧ s₂ = .box) ∨ (s₁ = .box ∧ s₂ = .delta))
    (fun s₁ s₂ ↦ (s₁ = .star ∧ s₂ = .star) ∨ (s₁ = .box ∧ s₂ = .box) ∨
      (s₁ = .box ∧ s₂ = .star) ∨ (s₁ = .delta ∧ s₂ = .box) ∨ (s₁ = .delta ∧ s₂ = .star))

/-- Impredicative `Type : Type` (`λ*`) as a single-sort PTS. -/
@[expose] def PTSSpec.typeInType : PTSSpec PUnit :=
  ⟨fun _ _ ↦ True, fun _ _ _ ↦ True⟩

/-- Characterization of sort axioms in `λHOL`. -/
@[simp]
theorem PTSSpec.lambdaHOL_axioms_iff (s₁ s₂ : Sort3) :
    PTSSpec.lambdaHOL.axioms s₁ s₂ ↔ (s₁ = .star ∧ s₂ = .box) ∨ (s₁ = .box ∧ s₂ = .delta) :=
  Iff.rfl

/-- Characterization of product formation rules in `λHOL`. -/
@[simp]
theorem PTSSpec.lambdaHOL_rules_iff (s₁ s₂ s₃ : Sort3) :
    PTSSpec.lambdaHOL.rules s₁ s₂ s₃ ↔
      ((s₁ = .star ∧ s₂ = .star) ∨ (s₁ = .box ∧ s₂ = .box) ∨ (s₁ = .box ∧ s₂ = .star)) ∧
        s₃ = s₂ :=
  Iff.rfl

/-- Characterization of sort axioms in `λU⁻`. -/
@[simp]
theorem PTSSpec.lambdaUMinus_axioms_iff (s₁ s₂ : Sort3) :
    PTSSpec.lambdaUMinus.axioms s₁ s₂ ↔
      (s₁ = .star ∧ s₂ = .box) ∨ (s₁ = .box ∧ s₂ = .delta) :=
  Iff.rfl

/-- Characterization of product formation rules in `λU⁻`. -/
@[simp]
theorem PTSSpec.lambdaUMinus_rules_iff (s₁ s₂ s₃ : Sort3) :
    PTSSpec.lambdaUMinus.rules s₁ s₂ s₃ ↔
      ((s₁ = .star ∧ s₂ = .star) ∨ (s₁ = .box ∧ s₂ = .box) ∨ (s₁ = .box ∧ s₂ = .star) ∨
        (s₁ = .delta ∧ s₂ = .box)) ∧ s₃ = s₂ :=
  Iff.rfl

/-- Characterization of sort axioms in `λU`. -/
@[simp]
theorem PTSSpec.lambdaU_axioms_iff (s₁ s₂ : Sort3) :
    PTSSpec.lambdaU.axioms s₁ s₂ ↔ (s₁ = .star ∧ s₂ = .box) ∨ (s₁ = .box ∧ s₂ = .delta) :=
  Iff.rfl

/-- Characterization of product formation rules in `λU`. -/
@[simp]
theorem PTSSpec.lambdaU_rules_iff (s₁ s₂ s₃ : Sort3) :
    PTSSpec.lambdaU.rules s₁ s₂ s₃ ↔
      ((s₁ = .star ∧ s₂ = .star) ∨ (s₁ = .box ∧ s₂ = .box) ∨ (s₁ = .box ∧ s₂ = .star) ∨
        (s₁ = .delta ∧ s₂ = .box) ∨ (s₁ = .delta ∧ s₂ = .star)) ∧ s₃ = s₂ :=
  Iff.rfl

/-- Characterization of sort axioms in `λ→`. -/
@[simp]
theorem PTSSpec.stlc_axioms_iff (s₁ s₂ : Sort2) :
    PTSSpec.stlc.axioms s₁ s₂ ↔ s₁ = .star ∧ s₂ = .box :=
  Iff.rfl

/-- Characterization of product formation rules in `λ→`. -/
@[simp]
theorem PTSSpec.stlc_rules_iff (s₁ s₂ s₃ : Sort2) :
    PTSSpec.stlc.rules s₁ s₂ s₃ ↔ s₁ = .star ∧ s₂ = .star ∧ s₃ = s₂ :=
  and_assoc

/-- Characterization of sort axioms in `λ2`. -/
@[simp]
theorem PTSSpec.lambda2_axioms_iff (s₁ s₂ : Sort2) :
    PTSSpec.lambda2.axioms s₁ s₂ ↔ s₁ = .star ∧ s₂ = .box :=
  Iff.rfl

/-- Characterization of product formation rules in `λ2`. -/
@[simp]
theorem PTSSpec.lambda2_rules_iff (s₁ s₂ s₃ : Sort2) :
    PTSSpec.lambda2.rules s₁ s₂ s₃ ↔
      ((s₁ = .star ∧ s₂ = .star) ∨ (s₁ = .box ∧ s₂ = .star)) ∧ s₃ = s₂ :=
  Iff.rfl

/-- Characterization of sort axioms in `λω`. -/
@[simp]
theorem PTSSpec.lambdaOmega_axioms_iff (s₁ s₂ : Sort2) :
    PTSSpec.lambdaOmega.axioms s₁ s₂ ↔ s₁ = .star ∧ s₂ = .box :=
  Iff.rfl

/-- Characterization of product formation rules in `λω`. -/
@[simp]
theorem PTSSpec.lambdaOmega_rules_iff (s₁ s₂ s₃ : Sort2) :
    PTSSpec.lambdaOmega.rules s₁ s₂ s₃ ↔
      ((s₁ = .star ∧ s₂ = .star) ∨ (s₁ = .box ∧ s₂ = .box) ∨ (s₁ = .box ∧ s₂ = .star)) ∧
        s₃ = s₂ :=
  Iff.rfl

/-- Characterization of sort axioms in `λC`. -/
@[simp]
theorem PTSSpec.lambdaC_axioms_iff (s₁ s₂ : Sort2) :
    PTSSpec.lambdaC.axioms s₁ s₂ ↔ s₁ = .star ∧ s₂ = .box :=
  Iff.rfl

/-- Characterization of product formation rules in `λC`. -/
@[simp]
theorem PTSSpec.lambdaC_rules_iff (s₁ s₂ s₃ : Sort2) :
    PTSSpec.lambdaC.rules s₁ s₂ s₃ ↔ s₃ = s₂ := by
  simp [PTSSpec.lambdaC]

/-- Every sort pair is an axiom in `λ*`. -/
@[simp]
theorem PTSSpec.typeInType_axioms (s₁ s₂ : PUnit) : PTSSpec.typeInType.axioms s₁ s₂ :=
  trivial

/-- Every sort triple is a product formation rule in `λ*`. -/
@[simp]
theorem PTSSpec.typeInType_rules (s₁ s₂ s₃ : PUnit) : PTSSpec.typeInType.rules s₁ s₂ s₃ :=
  trivial

/-! ### Congruence Closure and Compatible Conversion -/

section CompatConversion

variable {S : Type u} {C : Type v}

/-- Syntactic congruence closure of an arbitrary binary relation `R` on PTS terms. -/
inductive CompatClosure (R : Term S C → Term S C → Prop) : Term S C → Term S C → Prop
  /-- Base rule from `R`. -/
  | step {a b : Term S C} : R a b → CompatClosure R a b
  /-- Left application congruence. -/
  | appLeft {M₁ M₂ N : Term S C} : CompatClosure R M₁ M₂ → CompatClosure R (.app M₁ N) (.app M₂ N)
  /-- Right application congruence. -/
  | appRight {M N₁ N₂ : Term S C} :
      CompatClosure R N₁ N₂ → CompatClosure R (.app M N₁) (.app M N₂)
  /-- $\lambda$-domain congruence. -/
  | lamDom {A₁ A₂ M : Term S C} :
      CompatClosure R A₁ A₂ → CompatClosure R (.lam A₁ M) (.lam A₂ M)
  /-- $\lambda$-body congruence. -/
  | lamBody {A M₁ M₂ : Term S C} :
      CompatClosure R M₁ M₂ → CompatClosure R (.lam A M₁) (.lam A M₂)
  /-- $\Pi$-domain congruence. -/
  | piDom {A₁ A₂ B : Term S C} :
      CompatClosure R A₁ A₂ → CompatClosure R (.pi A₁ B) (.pi A₂ B)
  /-- $\Pi$-codomain congruence. -/
  | piBody {A B₁ B₂ : Term S C} :
      CompatClosure R B₁ B₂ → CompatClosure R (.pi A B₁) (.pi A B₂)

/-- $\beta R$-convertibility: equivalence closure of one-step $\beta$-reduction together with the
syntactic congruence closure of `R`. -/
@[expose] def CompatConv (R : Term S C → Term S C → Prop) (M N : Term S C) : Prop :=
  ConvUnder (CompatClosure R) M N

/-- Definitional expansion of `CompatConv`. -/
theorem compatConv_def (R : Term S C → Term S C → Prop) (M N : Term S C) :
    CompatConv R M N = ConvUnder (CompatClosure R) M N :=
  rfl

/-- Reflexivity of `CompatConv R`. -/
theorem CompatConv.refl (R : Term S C → Term S C → Prop) (M : Term S C) : CompatConv R M M :=
  ConvUnder.refl _ M

/-- Symmetry of `CompatConv R`. -/
theorem CompatConv.symm {R : Term S C → Term S C → Prop} {M N : Term S C}
    (h : CompatConv R M N) : CompatConv R N M :=
  ConvUnder.symm h

/-- Transitivity of `CompatConv R`. -/
theorem CompatConv.trans {R : Term S C → Term S C → Prop} {M N P : Term S C}
    (h₁ : CompatConv R M N) (h₂ : CompatConv R N P) : CompatConv R M P :=
  ConvUnder.trans h₁ h₂

/-- `CompatConv R` is an equivalence relation on `Term S C`. -/
theorem CompatConv.equivalence (R : Term S C → Term S C → Prop) :
    Equivalence (CompatConv (S := S) (C := C) R) :=
  Relation.EqvGen.equivalence _

/-- Lift `BetaConv` into `CompatConv R`. -/
theorem CompatConv.of_betaConv {R : Term S C → Term S C → Prop} {M N : Term S C}
    (h : BetaConv M N) : CompatConv R M N :=
  ConvUnder.of_betaConv h

/-- Lift a single `BetaStep` into `CompatConv R`. -/
theorem CompatConv.of_betaStep {R : Term S C → Term S C → Prop} {M N : Term S C}
    (h : BetaStep M N) : CompatConv R M N :=
  CompatConv.of_betaConv (BetaConv.of_step h)

/-- Root $\beta$-contraction in `CompatConv R`. -/
theorem CompatConv.beta (R : Term S C → Term S C → Prop) (A M N : Term S C) :
    CompatConv R (.app (.lam A M) N) (subst 0 N M) :=
  CompatConv.of_betaStep (.beta A M N)

/-- Lift an `R`-step into `CompatConv R`. -/
theorem CompatConv.of_rel {R : Term S C → Term S C → Prop} {M N : Term S C}
    (h : R M N) : CompatConv R M N :=
  ConvUnder.of_rel (.step h)

private theorem CompatConv.map {R : Term S C → Term S C → Prop} {f : Term S C → Term S C}
    (hb : ∀ {a b : Term S C}, BetaStep a b → BetaStep (f a) (f b))
    (hr : ∀ {a b : Term S C}, CompatClosure R a b → CompatClosure R (f a) (f b))
    {M N : Term S C} (h : CompatConv R M N) : CompatConv R (f M) (f N) := by
  induction h with
  | rel _ _ hstep =>
    rcases hstep with hβ | hR
    · exact .of_betaStep (hb hβ)
    · exact ConvUnder.of_rel (hr hR)
  | refl => exact .refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Left application congruence for `CompatConv R`. -/
theorem CompatConv.appLeft {R : Term S C → Term S C → Prop} {M₁ M₂ N : Term S C}
    (h : CompatConv R M₁ M₂) : CompatConv R (.app M₁ N) (.app M₂ N) :=
  CompatConv.map (fun hb ↦ .appLeft hb) (fun hr ↦ .appLeft hr) h

/-- Right application congruence for `CompatConv R`. -/
theorem CompatConv.appRight {R : Term S C → Term S C → Prop} {M N₁ N₂ : Term S C}
    (h : CompatConv R N₁ N₂) : CompatConv R (.app M N₁) (.app M N₂) :=
  CompatConv.map (fun hb ↦ .appRight hb) (fun hr ↦ .appRight hr) h

/-- Application congruence for `CompatConv R`. -/
theorem CompatConv.app {R : Term S C → Term S C → Prop} {M₁ M₂ N₁ N₂ : Term S C}
    (hM : CompatConv R M₁ M₂) (hN : CompatConv R N₁ N₂) :
    CompatConv R (.app M₁ N₁) (.app M₂ N₂) :=
  (CompatConv.appLeft hM).trans (CompatConv.appRight hN)

/-- $\lambda$-domain congruence for `CompatConv R`. -/
theorem CompatConv.lamDom {R : Term S C → Term S C → Prop} {A₁ A₂ M : Term S C}
    (h : CompatConv R A₁ A₂) : CompatConv R (.lam A₁ M) (.lam A₂ M) :=
  CompatConv.map (fun hb ↦ .lamDom hb) (fun hr ↦ .lamDom hr) h

/-- $\lambda$-body congruence for `CompatConv R`. -/
theorem CompatConv.lamBody {R : Term S C → Term S C → Prop} {A M₁ M₂ : Term S C}
    (h : CompatConv R M₁ M₂) : CompatConv R (.lam A M₁) (.lam A M₂) :=
  CompatConv.map (fun hb ↦ .lamBody hb) (fun hr ↦ .lamBody hr) h

/-- $\lambda$-abstraction congruence for `CompatConv R`. -/
theorem CompatConv.lam {R : Term S C → Term S C → Prop} {A₁ A₂ M₁ M₂ : Term S C}
    (hA : CompatConv R A₁ A₂) (hM : CompatConv R M₁ M₂) :
    CompatConv R (.lam A₁ M₁) (.lam A₂ M₂) :=
  (CompatConv.lamDom hA).trans (CompatConv.lamBody hM)

/-- $\Pi$-domain congruence for `CompatConv R`. -/
theorem CompatConv.piDom {R : Term S C → Term S C → Prop} {A₁ A₂ B : Term S C}
    (h : CompatConv R A₁ A₂) : CompatConv R (.pi A₁ B) (.pi A₂ B) :=
  CompatConv.map (fun hb ↦ .piDom hb) (fun hr ↦ .piDom hr) h

/-- $\Pi$-codomain congruence for `CompatConv R`. -/
theorem CompatConv.piBody {R : Term S C → Term S C → Prop} {A B₁ B₂ : Term S C}
    (h : CompatConv R B₁ B₂) : CompatConv R (.pi A B₁) (.pi A B₂) :=
  CompatConv.map (fun hb ↦ .piBody hb) (fun hr ↦ .piBody hr) h

/-- $\Pi$-type congruence for `CompatConv R`. -/
theorem CompatConv.pi {R : Term S C → Term S C → Prop} {A₁ A₂ B₁ B₂ : Term S C}
    (hA : CompatConv R A₁ A₂) (hB : CompatConv R B₁ B₂) :
    CompatConv R (.pi A₁ B₁) (.pi A₂ B₂) :=
  (CompatConv.piDom hA).trans (CompatConv.piBody hB)

/-- Shifting preserves `CompatClosure R` whenever `R` is closed under `shift`. -/
theorem CompatClosure.shift {R : Term S C → Term S C → Prop}
    (hR : ∀ {a b} (d c : ℕ), R a b → R (PureTypeSystem.shift d c a) (PureTypeSystem.shift d c b))
    {M N : Term S C} (d c : ℕ) (h : CompatClosure R M N) :
    CompatClosure R (PureTypeSystem.shift d c M) (PureTypeSystem.shift d c N) := by
  induction h generalizing c with
  | step hab => exact .step (hR d c hab)
  | appLeft _ ih => exact .appLeft (ih c)
  | appRight _ ih => exact .appRight (ih c)
  | lamDom _ ih => exact .lamDom (ih c)
  | lamBody _ ih => exact .lamBody (ih (c + 1))
  | piDom _ ih => exact .piDom (ih c)
  | piBody _ ih => exact .piBody (ih (c + 1))

/-- Substitution preserves `CompatClosure R` whenever `R` is closed under `subst`. -/
theorem CompatClosure.subst {R : Term S C → Term S C → Prop}
    (hR : ∀ {a b} (k : ℕ) (U : Term S C),
      R a b → R (PureTypeSystem.subst k U a) (PureTypeSystem.subst k U b))
    {M N : Term S C} (k : ℕ) (U : Term S C) (h : CompatClosure R M N) :
    CompatClosure R (PureTypeSystem.subst k U M) (PureTypeSystem.subst k U N) := by
  induction h generalizing k with
  | step hab => exact .step (hR k U hab)
  | appLeft _ ih => exact .appLeft (ih k)
  | appRight _ ih => exact .appRight (ih k)
  | lamDom _ ih => exact .lamDom (ih k)
  | lamBody _ ih => exact .lamBody (ih (k + 1))
  | piDom _ ih => exact .piDom (ih k)
  | piBody _ ih => exact .piBody (ih (k + 1))

/-- Shifting preserves `CompatConv R` whenever `R` is closed under `shift`. -/
theorem CompatConv.shift {R : Term S C → Term S C → Prop}
    (hR : ∀ {a b} (d c : ℕ), R a b → R (PureTypeSystem.shift d c a) (PureTypeSystem.shift d c b))
    {M N : Term S C} (d c : ℕ) (h : CompatConv R M N) :
    CompatConv R (PureTypeSystem.shift d c M) (PureTypeSystem.shift d c N) :=
  CompatConv.map (fun hb ↦ hb.shift d c) (fun hr ↦ hr.shift hR d c) h

/-- Non-dependent arrow congruence for `CompatConv R` under shift invariance of `R`. -/
theorem CompatConv.arrow {R : Term S C → Term S C → Prop}
    (hR : ∀ {a b} (d c : ℕ), R a b → R (PureTypeSystem.shift d c a) (PureTypeSystem.shift d c b))
    {A₁ A₂ B₁ B₂ : Term S C} (hA : CompatConv R A₁ A₂) (hB : CompatConv R B₁ B₂) :
    CompatConv R (A₁.arrow B₁) (A₂.arrow B₂) :=
  CompatConv.pi hA (hB.shift hR 1 0)

/-- Function composition congruence for `CompatConv R` under shift invariance of `R`. -/
theorem CompatConv.comp {R : Term S C → Term S C → Prop}
    (hR : ∀ {a b} (d c : ℕ), R a b → R (PureTypeSystem.shift d c a) (PureTypeSystem.shift d c b))
    {A₁ A₂ g₁ g₂ f₁ f₂ : Term S C}
    (hA : CompatConv R A₁ A₂) (hg : CompatConv R g₁ g₂) (hf : CompatConv R f₁ f₂) :
    CompatConv R (Term.comp A₁ g₁ f₁) (Term.comp A₂ g₂ f₂) :=
  CompatConv.lam hA
    (CompatConv.app (hg.shift hR 1 0) (CompatConv.app (hf.shift hR 1 0) (.refl _ _)))

/-- Substituting into the argument preserves `CompatConv R` under shift invariance of `R`. -/
theorem CompatConv.subst_right {R : Term S C → Term S C → Prop}
    (hR : ∀ {a b} (d c : ℕ), R a b → R (PureTypeSystem.shift d c a) (PureTypeSystem.shift d c b))
    {U₁ U₂ : Term S C} (k : ℕ) (M : Term S C) (h : CompatConv R U₁ U₂) :
    CompatConv R (PureTypeSystem.subst k U₁ M) (PureTypeSystem.subst k U₂ M) := by
  induction M generalizing k with
  | sort | const => exact .refl _ _
  | var i =>
    simp only [subst_var]
    split_ifs
    · exact .refl _ _
    · exact h.shift hR k 0
    · exact .refl _ _
  | app M N ihM ihN => exact (ihM k).app (ihN k)
  | lam A M ihA ihM => exact (ihA k).lam (ihM (k + 1))
  | pi A B ihA ihB => exact (ihA k).pi (ihB (k + 1))

/-- Substitution preserves `CompatConv R` whenever `R` is closed under `shift` and `subst`. -/
theorem CompatConv.subst {R : Term S C → Term S C → Prop}
    (hR_shift :
      ∀ {a b} (d c : ℕ), R a b → R (PureTypeSystem.shift d c a) (PureTypeSystem.shift d c b))
    (hR_subst :
      ∀ {a b} (k : ℕ) (U : Term S C),
        R a b → R (PureTypeSystem.subst k U a) (PureTypeSystem.subst k U b))
    {M₁ M₂ U₁ U₂ : Term S C} (k : ℕ)
    (hM : CompatConv R M₁ M₂) (hU : CompatConv R U₁ U₂) :
    CompatConv R (PureTypeSystem.subst k U₁ M₁) (PureTypeSystem.subst k U₂ M₂) :=
  (CompatConv.map (fun hb ↦ hb.subst k U₁) (fun hr ↦ hr.subst hR_subst k U₁) hM).trans
    (CompatConv.subst_right hR_shift k M₂ hU)

end CompatConversion

/-! ### PTS Typing Judgement, Weakening, Substitution, and Inversion -/

section Typing

variable {S : Type u} {C : Type v}

/-- Empty constant typing signature for pure constant-free PTSs (`C = Empty`). -/
@[expose] def EmptySig (S : Type u) : Empty → Term S Empty → Prop :=
  fun e _ ↦ e.elim

/-- Structural predicate stating that all free de Bruijn variables in a term are strictly below
cutoff `c`. -/
@[expose] def ClosedAt (c : ℕ) : Term S C → Prop
  | .sort _ => True
  | .var k => k < c
  | .const _ => True
  | .app M N => ClosedAt c M ∧ ClosedAt c N
  | .lam A M => ClosedAt c A ∧ ClosedAt (c + 1) M
  | .pi A B => ClosedAt c A ∧ ClosedAt (c + 1) B

/-- Shifting at cutoff `c` or above fixes any `ClosedAt c` term. -/
theorem ClosedAt.shift_eq {c : ℕ} {M : Term S C} (hM : ClosedAt c M) (d : ℕ) :
    shift d c M = M := by
  induction M generalizing c with
  | sort | const => rfl
  | var k =>
    have hk : k < c := hM
    simp [shift_var, hk]
  | app M N ihM ihN => simp [shift_app, ihM hM.1, ihN hM.2]
  | lam A M ihA ihM => simp [shift_lam, ihA hM.1, ihM hM.2]
  | pi A B ihA ihB => simp [shift_pi, ihA hM.1, ihB hM.2]

/-- Substitution at index `c` fixes any `ClosedAt c` term. -/
theorem ClosedAt.subst_eq {c : ℕ} {M : Term S C} (hM : ClosedAt c M) (U : Term S C) :
    subst c U M = M := by
  induction M generalizing c with
  | sort | const => rfl
  | var k =>
    have hk : k < c := hM
    simp [subst_var, hk]
  | app M N ihM ihN => simp [subst_app, ihM hM.1, ihN hM.2]
  | lam A M ihA ihM => simp [subst_lam, ihA hM.1, ihM hM.2]
  | pi A B ihA ihB => simp [subst_pi, ihA hM.1, ihB hM.2]

/-- Monotonicity of `ClosedAt` in the cutoff. -/
theorem ClosedAt.mono {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) {M : Term S C} (hM : ClosedAt c₁ M) :
    ClosedAt c₂ M := by
  induction M generalizing c₁ c₂ with
  | sort | const => trivial
  | var k => exact Nat.lt_of_lt_of_le hM hc
  | app M N ihM ihN => exact ⟨ihM hc hM.1, ihN hc hM.2⟩
  | lam A M ihA ihM => exact ⟨ihA hc hM.1, ihM (Nat.add_le_add_right hc 1) hM.2⟩
  | pi A B ihA ihB => exact ⟨ihA hc hM.1, ihB (Nat.add_le_add_right hc 1) hM.2⟩

/-- Barendregt-style PTS typing judgement `P; sig; conv ⊢ Γ ⊢ M : A` in newest-first contexts. -/
inductive Derivable (P : PTSSpec S) (sig : C → Term S C → Prop)
    (conv : Term S C → Term S C → Prop) :
    List (Term S C) → Term S C → Term S C → Prop
  /-- Sort axiom rule `⊢ sort s₁ : sort s₂`. -/
  | sort {s₁ s₂ : S} :
      P.axioms s₁ s₂ →
      Derivable P sig conv [] (.sort s₁) (.sort s₂)
  /-- Constant typing rule `⊢ const c : A` for a closed well-sorted signature entry. -/
  | const {c : C} {A : Term S C} {s : S} :
      sig c A →
      Derivable P sig conv [] A (.sort s) →
      Derivable P sig conv [] (.const c) A
  /-- Variable introduction rule `(A :: Γ) ⊢ var 0 : shift 1 0 A`. -/
  | var {Γ : List (Term S C)} {A : Term S C} {s : S} :
      Derivable P sig conv Γ A (.sort s) →
      Derivable P sig conv (A :: Γ) (.var 0) (shift 1 0 A)
  /-- Weakening rule `(B :: Γ) ⊢ shift 1 0 M : shift 1 0 A`. -/
  | weak {Γ : List (Term S C)} {M A B : Term S C} {s : S} :
      Derivable P sig conv Γ M A →
      Derivable P sig conv Γ B (.sort s) →
      Derivable P sig conv (B :: Γ) (shift 1 0 M) (shift 1 0 A)
  /-- Dependent product formation rule `Γ ⊢ Π A. B : sort s₃`. -/
  | pi {Γ : List (Term S C)} {A B : Term S C} {s₁ s₂ s₃ : S} :
      P.rules s₁ s₂ s₃ →
      Derivable P sig conv Γ A (.sort s₁) →
      Derivable P sig conv (A :: Γ) B (.sort s₂) →
      Derivable P sig conv Γ (.pi A B) (.sort s₃)
  /-- $\lambda$-abstraction rule `Γ ⊢ λ A. M : Π A. B`. -/
  | lam {Γ : List (Term S C)} {A M B : Term S C} {s₁ s₂ s₃ : S} :
      P.rules s₁ s₂ s₃ →
      Derivable P sig conv Γ A (.sort s₁) →
      Derivable P sig conv (A :: Γ) B (.sort s₂) →
      Derivable P sig conv (A :: Γ) M B →
      Derivable P sig conv Γ (.lam A M) (.pi A B)
  /-- Dependent application rule `Γ ⊢ M N : subst 0 N B`. -/
  | app {Γ : List (Term S C)} {M N A B : Term S C} :
      Derivable P sig conv Γ M (.pi A B) →
      Derivable P sig conv Γ N A →
      Derivable P sig conv Γ (.app M N) (subst 0 N B)
  /-- Type conversion rule along `conv A B`. -/
  | conv {Γ : List (Term S C)} {M A B : Term S C} {s : S} :
      Derivable P sig conv Γ M A →
      Derivable P sig conv Γ B (.sort s) →
      conv A B →
      Derivable P sig conv Γ M B

/-- Context validity judgement: every prefix entry is well-sorted in the preceding prefix. -/
inductive ValidCtx (P : PTSSpec S) (sig : C → Term S C → Prop)
    (conv : Term S C → Term S C → Prop) : List (Term S C) → Prop
  /-- The empty context `[]` is valid. -/
  | nil : ValidCtx P sig conv []
  /-- Extending a valid context `Γ` with a well-sorted type `A : sort s` is valid. -/
  | cons {Γ : List (Term S C)} {A : Term S C} {s : S} :
      ValidCtx P sig conv Γ →
      Derivable P sig conv Γ A (.sort s) →
      ValidCtx P sig conv (A :: Γ)

/-- Monotonicity of PTS typing under inclusion of specifications, signatures, and conversions. -/
theorem Derivable.mono {P₁ P₂ : PTSSpec S} {sig₁ sig₂ : C → Term S C → Prop}
    {conv₁ conv₂ : Term S C → Term S C → Prop}
    (hax : ∀ s₁ s₂, P₁.axioms s₁ s₂ → P₂.axioms s₁ s₂)
    (hrul : ∀ s₁ s₂ s₃, P₁.rules s₁ s₂ s₃ → P₂.rules s₁ s₂ s₃)
    (hsig : ∀ c A, sig₁ c A → sig₂ c A)
    (hconv : ∀ A B, conv₁ A B → conv₂ A B)
    {Γ : List (Term S C)} {M A : Term S C}
    (h : Derivable P₁ sig₁ conv₁ Γ M A) : Derivable P₂ sig₂ conv₂ Γ M A := by
  induction h with
  | sort hpa => exact .sort (hax _ _ hpa)
  | const hsc _ ih => exact .const (hsig _ _ hsc) ih
  | var _ ih => exact .var ih
  | weak _ _ ih₁ ih₂ => exact .weak ih₁ ih₂
  | pi hpr _ _ ih₁ ih₂ => exact .pi (hrul _ _ _ hpr) ih₁ ih₂
  | lam hpr _ _ _ ih₁ ih₂ ih₃ => exact .lam (hrul _ _ _ hpr) ih₁ ih₂ ih₃
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | conv _ _ hc ih₁ ih₂ => exact .conv ih₁ ih₂ (hconv _ _ hc)

/-- Every derivable typing judgement takes place in a valid context. -/
theorem Derivable.validCtx {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop} {Γ : List (Term S C)} {M A : Term S C}
    (h : Derivable P sig conv Γ M A) : ValidCtx P sig conv Γ := by
  induction h with
  | sort _ | const _ _ => exact .nil
  | var hA ih => exact .cons ih hA
  | weak _ hB ih => exact .cons ih hB
  | pi _ _ _ ih _ => exact ih
  | lam _ _ _ _ ih _ _ => exact ih
  | app _ _ ih _ => exact ih
  | conv _ _ _ ih _ => exact ih

/-- Deriving a sort axiom inside any valid context. -/
theorem ValidCtx.sort {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop} {Γ : List (Term S C)}
    (hΓ : ValidCtx P sig conv Γ) {s₁ s₂ : S} (hax : P.axioms s₁ s₂) :
    Derivable P sig conv Γ (.sort s₁) (.sort s₂) := by
  induction hΓ with
  | nil => exact .sort hax
  | cons _ hA ih => simpa only [shift_sort] using Derivable.weak ih hA

/-- Deriving a signature constant inside any valid context (shifting its type by `Γ.length`). -/
theorem ValidCtx.const {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop} {Γ : List (Term S C)}
    (hΓ : ValidCtx P sig conv Γ) {c : C} {A : Term S C} {s : S}
    (hsig : sig c A) (hA : Derivable P sig conv [] A (.sort s)) :
    Derivable P sig conv Γ (.const c) (shift Γ.length 0 A) := by
  induction hΓ with
  | nil => simpa only [List.length_nil, shift_zero] using Derivable.const hsig hA
  | cons _ hB ih =>
    have hw := Derivable.weak ih hB
    simpa only [List.length_cons, shift_const,
      shift_shift_add (Nat.zero_le 0) (Nat.zero_le _) A] using hw

/-- Relation `DropCtx c Γ Γ₀` asserting that `Γ₀` is obtained from `Γ` by dropping `c` leading
entries. -/
inductive DropCtx : ℕ → List (Term S C) → List (Term S C) → Prop
  /-- Dropping `0` entries leaves `Γ` unchanged. -/
  | zero (Γ : List (Term S C)) : DropCtx 0 Γ Γ
  /-- Dropping `c + 1` entries from `A :: Γ` drops `c` entries from `Γ`. -/
  | succ {c : ℕ} (A : Term S C) {Γ Γ₀ : List (Term S C)} :
      DropCtx c Γ Γ₀ → DropCtx (c + 1) (A :: Γ) Γ₀

/-- Relation `InsertCtx c B Γ Γ'` asserting that `Γ'` inserts `B` at depth `c` in `Γ`, shifting
all `c` preceding entries above cutoff `c`. -/
inductive InsertCtx : ℕ → Term S C → List (Term S C) → List (Term S C) → Prop
  /-- Inserting `B` at depth `0` prepends `B :: Γ`. -/
  | zero (B : Term S C) (Γ : List (Term S C)) : InsertCtx 0 B Γ (B :: Γ)
  /-- Inserting `B` at depth `c + 1` in `A :: Γ` shifts `A` at cutoff `c` and recurses. -/
  | succ {c : ℕ} {A B : Term S C} {Γ Γ' : List (Term S C)} :
      InsertCtx c B Γ Γ' → InsertCtx (c + 1) B (A :: Γ) (shift 1 c A :: Γ')

/-- General PTS weakening under context insertion at arbitrary depth `c`, assuming `conv` is
preserved under `shift`. -/
theorem Derivable.weaken_insert {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop}
    (hshift : ∀ {M N : Term S C} (d c : ℕ), conv M N → conv (shift d c M) (shift d c N))
    {Γ : List (Term S C)} {M A : Term S C}
    (h : Derivable P sig conv Γ M A) :
    ∀ {c : ℕ} {B : Term S C} {Γ' Γ₀ : List (Term S C)} {s : S},
      InsertCtx c B Γ Γ' → DropCtx c Γ Γ₀ → Derivable P sig conv Γ₀ B (.sort s) →
      Derivable P sig conv Γ' (shift 1 c M) (shift 1 c A) := by
  induction h with
  | sort hax =>
    intro c B Γ' Γ₀ s hins hdrop hB
    cases hins with
    | zero =>
      cases hdrop
      exact Derivable.weak (.sort hax) hB
  | const hsig hA =>
    intro c B Γ' Γ₀ s hins hdrop hB
    cases hins with
    | zero =>
      cases hdrop
      exact Derivable.weak (.const hsig hA) hB
  | var hA ih =>
    intro c B Γ' Γ₀ s₀ hins hdrop hB
    cases hins with
    | zero =>
      cases hdrop
      exact Derivable.weak (.var hA) hB
    | @succ c' A₀ _ _ Γ_tail hins' =>
      cases hdrop with
      | succ _ hdrop' =>
        have hA' := ih hins' hdrop' hB
        simp only [shift_sort] at hA'
        have hvar := Derivable.var hA'
        simpa only [shift_var, Nat.zero_lt_succ, ↓reduceIte,
          ← shift_shift_comm (Nat.zero_le c')] using hvar
  | weak hM hA ihM ihA =>
    intro c B Γ' Γ₀ s₀ hins hdrop hB
    cases hins with
    | zero =>
      cases hdrop
      exact Derivable.weak (Derivable.weak hM hA) hB
    | @succ c' A₀ _ _ Γ_tail hins' =>
      cases hdrop with
      | succ _ hdrop' =>
        have hM' := ihM hins' hdrop' hB
        have hA' := ihA hins' hdrop' hB
        simp only [shift_sort] at hA'
        have hw := Derivable.weak hM' hA'
        simpa only [← shift_shift_comm (Nat.zero_le c')] using hw
  | pi hpr _ _ ihA ihB =>
    intro c B Γ' Γ₀ s hins hdrop hB
    have hA' := ihA hins hdrop hB
    have hB' := ihB (.succ hins) (.succ _ hdrop) hB
    simp only [shift_sort] at hA' hB' ⊢
    exact Derivable.pi hpr hA' hB'
  | lam hpr _ _ _ ihA ihB ihM =>
    intro c B Γ' Γ₀ s hins hdrop hB
    have hA' := ihA hins hdrop hB
    have hB' := ihB (.succ hins) (.succ _ hdrop) hB
    have hM' := ihM (.succ hins) (.succ _ hdrop) hB
    simp only [shift_sort] at hA' hB'
    exact Derivable.lam hpr hA' hB' hM'
  | app _ _ ihM ihN =>
    intro c B Γ' Γ₀ s hins hdrop hB
    have hM' := ihM hins hdrop hB
    have hN' := ihN hins hdrop hB
    simp only [shift_pi] at hM'
    have happ := Derivable.app hM' hN'
    have hsub := shift_subst_lt (S := S) (C := C) (d := 1) (c := c) (k := 0) (Nat.zero_le c)
    simp only [Nat.sub_zero] at hsub
    simpa only [shift_app, ← hsub] using happ
  | conv _ _ hconv ihM ihB =>
    intro c B Γ' Γ₀ s₀ hins hdrop hB
    have hM' := ihM hins hdrop hB
    have hB' := ihB hins hdrop hB
    simp only [shift_sort] at hB'
    exact Derivable.conv hM' hB' (hshift 1 c hconv)

/-- Inserting a well-sorted type at depth `c` preserves context validity. -/
theorem ValidCtx.weaken_insert {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop}
    (hshift : ∀ {M N : Term S C} (d c : ℕ), conv M N → conv (shift d c M) (shift d c N))
    {c : ℕ} {B : Term S C} {Γ Γ' Γ₀ : List (Term S C)} {s : S}
    (hΓ : ValidCtx P sig conv Γ) (hins : InsertCtx c B Γ Γ') (hdrop : DropCtx c Γ Γ₀)
    (hB : Derivable P sig conv Γ₀ B (.sort s)) : ValidCtx P sig conv Γ' := by
  induction hins generalizing Γ₀ with
  | zero _ _ =>
    cases hdrop
    exact .cons hΓ hB
  | @succ c' A B' Δ Δ' hins' ih =>
    cases hΓ with
    | cons hΔ hA =>
      cases hdrop with
      | succ _ hdrop' =>
        have hΔ' := ih hΔ hdrop' hB
        have hA' := hA.weaken_insert hshift hins' hdrop' hB
        simp only [shift_sort] at hA'
        exact .cons hΔ' hA'

/-- Substitution context relation `SubstCtx k U U_ty Γ Δ` removing the entry of type `U_ty` at
index `k` and substituting `U` into all `k` preceding entries. -/
inductive SubstCtx : ℕ → Term S C → Term S C → List (Term S C) → List (Term S C) → Prop
  /-- Base substitution at index `0`: removes `U_ty` from `U_ty :: Γ`. -/
  | zero (U U_ty : Term S C) (Γ : List (Term S C)) : SubstCtx 0 U U_ty (U_ty :: Γ) Γ
  /-- Inductive step at index `k + 1`: substitutes `U` at index `k` in `B`. -/
  | succ {k : ℕ} {B U U_ty : Term S C} {Γ Δ : List (Term S C)} :
      SubstCtx k U U_ty Γ Δ → SubstCtx (k + 1) U U_ty (B :: Γ) (subst k U B :: Δ)

/-- General PTS substitution lemma at arbitrary depth `k`, assuming `conv` is closed under
`subst`. -/
theorem Derivable.subst {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop}
    (hsubst : ∀ {M N : Term S C} (k : ℕ) (U : Term S C),
      conv M N → conv (PureTypeSystem.subst k U M) (PureTypeSystem.subst k U N))
    {Γ : List (Term S C)} {M A : Term S C}
    (h : Derivable P sig conv Γ M A) :
    ∀ {k : ℕ} {U U_ty : Term S C} {Δ Γ₀ : List (Term S C)},
      SubstCtx k U U_ty Γ Δ → DropCtx (k + 1) Γ Γ₀ → Derivable P sig conv Γ₀ U U_ty →
      Derivable P sig conv Δ (PureTypeSystem.subst k U M) (PureTypeSystem.subst k U A) := by
  induction h with
  | sort _ | const _ _ =>
    intro k U U_ty Δ Γ₀ hsub
    cases hsub
  | var _ ih =>
    intro k U U_ty Δ Γ₀ hsub hdrop hU
    cases hsub with
    | zero =>
      cases hdrop with
      | succ _ hdrop0 =>
        cases hdrop0
        simpa only [subst_var, lt_irrefl, ↓reduceIte, shift_zero, subst_shift_self] using hU
    | @succ k' _ _ _ _ Δ' hsub' =>
      cases hdrop with
      | succ _ hdrop' =>
        have hA' := ih hsub' hdrop' hU
        simp only [subst_sort] at hA'
        have hv := Derivable.var hA'
        simpa only [subst_var, Nat.zero_lt_succ, ↓reduceIte,
          ← shift_subst_ge (Nat.zero_le k')] using hv
  | weak hM _ ihM ihB =>
    intro k U U_ty Δ Γ₀ hsub hdrop hU
    cases hsub with
    | zero =>
      cases hdrop with
      | succ _ hdrop0 =>
        cases hdrop0
        simpa only [subst_shift_self] using hM
    | @succ k' _ _ _ _ Δ' hsub' =>
      cases hdrop with
      | succ _ hdrop' =>
        have hM' := ihM hsub' hdrop' hU
        have hB' := ihB hsub' hdrop' hU
        simp only [subst_sort] at hB'
        have hw := Derivable.weak hM' hB'
        simpa only [← shift_subst_ge (Nat.zero_le k')] using hw
  | pi hpr _ _ ihA ihB =>
    intro k U U_ty Δ Γ₀ hsub hdrop hU
    have hA' := ihA hsub hdrop hU
    have hB' := ihB (.succ hsub) (.succ _ hdrop) hU
    simp only [subst_sort] at hA' hB' ⊢
    exact Derivable.pi hpr hA' hB'
  | lam hpr _ _ _ ihA ihB ihM =>
    intro k U U_ty Δ Γ₀ hsub hdrop hU
    have hA' := ihA hsub hdrop hU
    have hB' := ihB (.succ hsub) (.succ _ hdrop) hU
    have hM' := ihM (.succ hsub) (.succ _ hdrop) hU
    simp only [subst_sort] at hA' hB'
    exact Derivable.lam hpr hA' hB' hM'
  | @app _ _ N₀ _ B₀ _ _ ihM ihN =>
    intro k U U_ty Δ Γ₀ hsub hdrop hU
    have hM' := ihM hsub hdrop hU
    have hN' := ihN hsub hdrop hU
    simp only [subst_pi] at hM'
    have happ := Derivable.app hM' hN'
    have hs := subst_subst (S := S) (C := C) (k := 0) (j := k) (Nat.zero_le k) N₀ U B₀
    simp only [Nat.sub_zero] at hs
    simpa only [subst_app, ← hs] using happ
  | conv _ _ hconv ihM ihB =>
    intro k U U_ty Δ Γ₀ hsub hdrop hU
    have hM' := ihM hsub hdrop hU
    have hB' := ihB hsub hdrop hU
    simp only [subst_sort] at hB'
    exact Derivable.conv hM' hB' (hsubst k U hconv)

/-- Specialized PTS substitution at index `0`. -/
theorem Derivable.subst_zero {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop}
    (hsubst : ∀ {M N : Term S C} (k : ℕ) (U : Term S C),
      conv M N → conv (PureTypeSystem.subst k U M) (PureTypeSystem.subst k U N))
    {Γ : List (Term S C)} {A M B U : Term S C}
    (hM : Derivable P sig conv (A :: Γ) M B) (hU : Derivable P sig conv Γ U A) :
    Derivable P sig conv Γ (PureTypeSystem.subst 0 U M) (PureTypeSystem.subst 0 U B) :=
  hM.subst hsubst (.zero U A Γ) (.succ A (.zero Γ)) hU

/-! ### Derived Non-Dependent Arrow and Composition Rules -/

/-- Derived non-dependent function space formation rule `Γ ⊢ A → B : sort s₃`. -/
theorem Derivable.arrow_pi {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop} {Γ : List (Term S C)} {A B : Term S C} {s₁ s₂ s₃ : S}
    (hrul : P.rules s₁ s₂ s₃)
    (hA : Derivable P sig conv Γ A (.sort s₁))
    (hB : Derivable P sig conv Γ B (.sort s₂)) :
    Derivable P sig conv Γ (A.arrow B) (.sort s₃) :=
  Derivable.pi hrul hA (by simpa only [shift_sort] using Derivable.weak hB hA)

/-- Derived non-dependent $\lambda$-abstraction rule `Γ ⊢ λ A. M : A → B`. -/
theorem Derivable.arrow_lam {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop} {Γ : List (Term S C)} {A M B : Term S C} {s₁ s₂ s₃ : S}
    (hrul : P.rules s₁ s₂ s₃)
    (hA : Derivable P sig conv Γ A (.sort s₁))
    (hB : Derivable P sig conv Γ B (.sort s₂))
    (hM : Derivable P sig conv (A :: Γ) M (shift 1 0 B)) :
    Derivable P sig conv Γ (.lam A M) (A.arrow B) :=
  Derivable.lam hrul hA (by simpa only [shift_sort] using Derivable.weak hB hA) hM

/-- Derived non-dependent arrow elimination rule `Γ ⊢ M N : B`. -/
theorem Derivable.arrow_app {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop} {Γ : List (Term S C)} {M N A B : Term S C}
    (hM : Derivable P sig conv Γ M (A.arrow B))
    (hN : Derivable P sig conv Γ N A) :
    Derivable P sig conv Γ (.app M N) B := by
  simpa only [subst_shift_self] using Derivable.app hM hN

/-- Derived function composition typing rule `Γ ⊢ Term.comp A g f : A → Z`. -/
theorem Derivable.comp_lam {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop} {Γ : List (Term S C)} {A B Z g f : Term S C}
    {s₁ s₂ s₃ : S}
    (hrul : P.rules s₁ s₂ s₃)
    (hA : Derivable P sig conv Γ A (.sort s₁))
    (hZ : Derivable P sig conv Γ Z (.sort s₂))
    (hg : Derivable P sig conv Γ g (B.arrow Z))
    (hf : Derivable P sig conv Γ f (A.arrow B)) :
    Derivable P sig conv Γ (Term.comp A g f) (A.arrow Z) := by
  refine Derivable.arrow_lam hrul hA hZ ?_
  have hg' : Derivable P sig conv (A :: Γ) (shift 1 0 g) ((shift 1 0 B).arrow (shift 1 0 Z)) := by
    simpa only [shift_arrow] using Derivable.weak hg hA
  have hf' : Derivable P sig conv (A :: Γ) (shift 1 0 f) ((shift 1 0 A).arrow (shift 1 0 B)) := by
    simpa only [shift_arrow] using Derivable.weak hf hA
  have hx : Derivable P sig conv (A :: Γ) (.var 0) (shift 1 0 A) := Derivable.var hA
  exact Derivable.arrow_app hg' (Derivable.arrow_app hf' hx)

/-! ### Structural Inversion Lemmas and System Separation -/

/-- Inversion for sort typing judgements when `conv` is reflexive and transitive. -/
theorem Derivable.sort_inv {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop}
    (hrefl : ∀ M, conv M M) (htrans : ∀ {A B D}, conv A B → conv B D → conv A D)
    (hshift : ∀ {M N : Term S C} (d c : ℕ), conv M N → conv (shift d c M) (shift d c N))
    {Γ : List (Term S C)} {s₁ : S} {T : Term S C}
    (h : Derivable P sig conv Γ (.sort s₁) T) :
    ∃ s₂ : S, P.axioms s₁ s₂ ∧ conv (.sort s₂) T := by
  have hgen : ∀ {Γ₀ : List (Term S C)} {M T₀ : Term S C},
      Derivable P sig conv Γ₀ M T₀ → M = .sort s₁ →
      ∃ s₂ : S, P.axioms s₁ s₂ ∧ conv (.sort s₂) T₀ := by
    intro Γ₀ M T₀ hd hm
    induction hd with
    | @sort s₁' s₂ hax =>
      cases hm
      exact ⟨s₂, hax, hrefl _⟩
    | const => cases hm
    | var => cases hm
    | @weak _ M' _ _ _ _ _ ih _ =>
      cases M' <;>
        simp only [shift_sort, shift_var, Nat.not_lt_zero, ↓reduceIte, shift_const,
          shift_app, shift_lam, shift_pi] at hm
      · cases hm
        rcases ih rfl with ⟨s₂, hax, hc⟩
        exact ⟨s₂, hax, by simpa only [shift_sort] using hshift 1 0 hc⟩
      all_goals cases hm
    | pi => cases hm
    | lam => cases hm
    | app => cases hm
    | conv _ _ hc ih _ =>
      rcases ih hm with ⟨s₂, hax, hca⟩
      exact ⟨s₂, hax, htrans hca hc⟩
  exact hgen h rfl

/-- Inversion for constant typing judgements when `conv` is reflexive and transitive. -/
theorem Derivable.const_inv {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop}
    (hrefl : ∀ M, conv M M) (htrans : ∀ {A B D}, conv A B → conv B D → conv A D)
    (hshift : ∀ {M N : Term S C} (d c : ℕ), conv M N → conv (shift d c M) (shift d c N))
    {Γ : List (Term S C)} {c : C} {T : Term S C}
    (h : Derivable P sig conv Γ (.const c) T) :
    ∃ A : Term S C, sig c A ∧ conv (shift Γ.length 0 A) T := by
  have hgen : ∀ {Γ₀ : List (Term S C)} {M T₀ : Term S C},
      Derivable P sig conv Γ₀ M T₀ → M = .const c →
      ∃ A : Term S C, sig c A ∧ conv (shift Γ₀.length 0 A) T₀ := by
    intro Γ₀ M T₀ hd hm
    induction hd with
    | sort => cases hm
    | @const c' A _ hsig _ =>
      cases hm
      exact ⟨A, hsig, by simpa only [List.length_nil, shift_zero] using hrefl A⟩
    | var => cases hm
    | @weak _ M' _ _ _ _ _ ih _ =>
      cases M' <;>
        simp only [shift_sort, shift_var, Nat.not_lt_zero, ↓reduceIte, shift_const,
          shift_app, shift_lam, shift_pi] at hm
      case const =>
        cases hm
        rcases ih rfl with ⟨A, hsig, hc⟩
        exact ⟨A, hsig, by
          simpa only [List.length_cons,
            shift_shift_add (Nat.zero_le 0) (Nat.zero_le _) A] using hshift 1 0 hc⟩
      all_goals cases hm
    | pi => cases hm
    | lam => cases hm
    | app => cases hm
    | conv _ _ hc ih _ =>
      rcases ih hm with ⟨A, hsig, hca⟩
      exact ⟨A, hsig, htrans hca hc⟩
  exact hgen h rfl

/-- Inversion for de Bruijn variable `0` typing judgements in `A :: Γ`. -/
theorem Derivable.var_zero_inv {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop}
    (hrefl : ∀ M, conv M M) (htrans : ∀ {A B D}, conv A B → conv B D → conv A D)
    {Γ : List (Term S C)} {A T : Term S C}
    (h : Derivable P sig conv (A :: Γ) (.var 0) T) :
    conv (shift 1 0 A) T := by
  have hgen : ∀ {Γ₀ M T₀}, Derivable P sig conv Γ₀ M T₀ →
      Γ₀ = A :: Γ → M = .var 0 → conv (shift 1 0 A) T₀ := by
    intro Γ₀ M T₀ hd hΓ hm
    induction hd with
    | sort | const => cases hΓ
    | var _ =>
      cases hΓ
      exact hrefl _
    | @weak _ M' _ _ _ _ _ =>
      cases hΓ
      cases M' <;>
        simp only [shift_sort, shift_var, Nat.not_lt_zero, ↓reduceIte, shift_const,
          shift_app, shift_lam, shift_pi] at hm <;> cases hm
    | pi | lam | app => cases hm
    | conv _ _ hc ih _ => exact htrans (ih hΓ hm) hc
  exact hgen h rfl rfl

/-- Inversion for dependent product typing judgements `Γ ⊢ Π A. B : T`. -/
theorem Derivable.pi_inv {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop}
    (hrefl : ∀ M, conv M M) (htrans : ∀ {A B D}, conv A B → conv B D → conv A D)
    (hshift : ∀ {M N : Term S C} (d c : ℕ), conv M N → conv (shift d c M) (shift d c N))
    {Γ : List (Term S C)} {A B T : Term S C}
    (h : Derivable P sig conv Γ (.pi A B) T) :
    ∃ s₁ s₂ s₃ : S, P.rules s₁ s₂ s₃ ∧
      Derivable P sig conv Γ A (.sort s₁) ∧
      Derivable P sig conv (A :: Γ) B (.sort s₂) ∧
      conv (.sort s₃) T := by
  have hgen : ∀ {Γ₀ M T₀}, Derivable P sig conv Γ₀ M T₀ →
      ∀ A₀ B₀, M = .pi A₀ B₀ →
      ∃ s₁ s₂ s₃ : S, P.rules s₁ s₂ s₃ ∧
        Derivable P sig conv Γ₀ A₀ (.sort s₁) ∧
        Derivable P sig conv (A₀ :: Γ₀) B₀ (.sort s₂) ∧
        conv (.sort s₃) T₀ := by
    intro Γ₀ M T₀ hd
    induction hd with
    | sort | const | var | lam | app =>
      intro _ _ hm
      cases hm
    | @weak Δ M' A' D s _ hD ihM _ =>
      intro A₀ B₀ hm
      cases M' with
      | pi A₁ B₁ =>
        simp only [shift_pi] at hm
        cases hm
        rcases ihM A₁ B₁ rfl with ⟨s₁, s₂, s₃, hrul, hA₁, hB₁, hc⟩
        refine ⟨s₁, s₂, s₃, hrul, ?_, ?_, ?_⟩
        · simpa only [shift_sort] using Derivable.weak hA₁ hD
        · simpa only [shift_sort] using
            hB₁.weaken_insert hshift (.succ (.zero D Δ)) (.succ A₁ (.zero Δ)) hD
        · simpa only [shift_sort] using hshift 1 0 hc
      | var =>
        simp only [shift_var, Nat.not_lt_zero, ↓reduceIte] at hm
        cases hm
      | sort | const | app | lam => cases hm
    | pi hpr hA hB =>
      intro A₀ B₀ hm
      cases hm
      exact ⟨_, _, _, hpr, hA, hB, hrefl _⟩
    | conv _ _ hc ihM _ =>
      intro A₀ B₀ hm
      rcases ihM A₀ B₀ hm with ⟨s₁, s₂, s₃, hrul, hA, hB, hca⟩
      exact ⟨s₁, s₂, s₃, hrul, hA, hB, htrans hca hc⟩
  exact hgen h A B rfl

/-- Inversion for $\lambda$-abstraction typing judgements `Γ ⊢ λ A. M : T`. -/
theorem Derivable.lam_inv {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop}
    (hrefl : ∀ M, conv M M) (htrans : ∀ {A B D}, conv A B → conv B D → conv A D)
    (hshift : ∀ {M N : Term S C} (d c : ℕ), conv M N → conv (shift d c M) (shift d c N))
    {Γ : List (Term S C)} {A M T : Term S C}
    (h : Derivable P sig conv Γ (.lam A M) T) :
    ∃ s₁ s₂ s₃ : S, ∃ B : Term S C, P.rules s₁ s₂ s₃ ∧
      Derivable P sig conv Γ A (.sort s₁) ∧
      Derivable P sig conv (A :: Γ) B (.sort s₂) ∧
      Derivable P sig conv (A :: Γ) M B ∧
      conv (.pi A B) T := by
  have hgen : ∀ {Γ₀ N T₀}, Derivable P sig conv Γ₀ N T₀ →
      ∀ A₀ M₀, N = .lam A₀ M₀ →
      ∃ s₁ s₂ s₃ : S, ∃ B : Term S C, P.rules s₁ s₂ s₃ ∧
        Derivable P sig conv Γ₀ A₀ (.sort s₁) ∧
        Derivable P sig conv (A₀ :: Γ₀) B (.sort s₂) ∧
        Derivable P sig conv (A₀ :: Γ₀) M₀ B ∧
        conv (.pi A₀ B) T₀ := by
    intro Γ₀ N T₀ hd
    induction hd with
    | sort | const | var | pi | app =>
      intro _ _ hn
      cases hn
    | @weak Δ N' A' D s _ hD ihN _ =>
      intro A₀ M₀ hn
      cases N' with
      | lam A₁ M₁ =>
        simp only [shift_lam] at hn
        cases hn
        rcases ihN A₁ M₁ rfl with ⟨s₁, s₂, s₃, B₁, hrul, hA₁, hB₁, hM₁, hc⟩
        refine ⟨s₁, s₂, s₃, shift 1 1 B₁, hrul, ?_, ?_, ?_, ?_⟩
        · simpa only [shift_sort] using Derivable.weak hA₁ hD
        · simpa only [shift_sort] using
            hB₁.weaken_insert hshift (.succ (.zero D Δ)) (.succ A₁ (.zero Δ)) hD
        · exact hM₁.weaken_insert hshift (.succ (.zero D Δ)) (.succ A₁ (.zero Δ)) hD
        · simpa only [shift_pi] using hshift 1 0 hc
      | var =>
        simp only [shift_var, Nat.not_lt_zero, ↓reduceIte] at hn
        cases hn
      | sort | const | app | pi => cases hn
    | lam hpr hA hB hM =>
      intro A₀ M₀ hn
      cases hn
      exact ⟨_, _, _, _, hpr, hA, hB, hM, hrefl _⟩
    | conv _ _ hc ihN _ =>
      intro A₀ M₀ hn
      rcases ihN A₀ M₀ hn with ⟨s₁, s₂, s₃, B, hrul, hA, hB, hM, hca⟩
      exact ⟨s₁, s₂, s₃, B, hrul, hA, hB, hM, htrans hca hc⟩
  exact hgen h A M rfl

/-- Inversion for application typing judgements `Γ ⊢ M N : T`. -/
theorem Derivable.app_inv {P : PTSSpec S} {sig : C → Term S C → Prop}
    {conv : Term S C → Term S C → Prop}
    (hrefl : ∀ M, conv M M) (htrans : ∀ {A B D}, conv A B → conv B D → conv A D)
    (hshift : ∀ {M N : Term S C} (d c : ℕ), conv M N → conv (shift d c M) (shift d c N))
    {Γ : List (Term S C)} {M N T : Term S C}
    (h : Derivable P sig conv Γ (.app M N) T) :
    ∃ A B : Term S C,
      Derivable P sig conv Γ M (.pi A B) ∧
      Derivable P sig conv Γ N A ∧
      conv (PureTypeSystem.subst 0 N B) T := by
  have hgen : ∀ {Γ₀ E T₀}, Derivable P sig conv Γ₀ E T₀ →
      ∀ M₀ N₀, E = .app M₀ N₀ →
      ∃ A B : Term S C,
        Derivable P sig conv Γ₀ M₀ (.pi A B) ∧
        Derivable P sig conv Γ₀ N₀ A ∧
        conv (PureTypeSystem.subst 0 N₀ B) T₀ := by
    intro Γ₀ E T₀ hd
    induction hd with
    | sort | const | var | pi | lam =>
      intro _ _ he
      cases he
    | @weak Δ E' _ D s _ hD ihE _ =>
      intro M₀ N₀ he
      cases E' with
      | app M₁ N₁ =>
        simp only [shift_app] at he
        cases he
        rcases ihE M₁ N₁ rfl with ⟨A₁, B₁, hM₁, hN₁, hc⟩
        refine ⟨shift 1 0 A₁, shift 1 1 B₁, ?_, Derivable.weak hN₁ hD, ?_⟩
        · simpa only [shift_pi] using Derivable.weak hM₁ hD
        · have hsub := shift_subst_lt (S := S) (C := C) (d := 1) (c := 0) (k := 0) le_rfl N₁ B₁
          simp only [Nat.sub_zero] at hsub
          simpa only [← hsub] using hshift 1 0 hc
      | var =>
        simp only [shift_var, Nat.not_lt_zero, ↓reduceIte] at he
        cases he
      | sort | const | lam | pi => cases he
    | app hM hN =>
      intro M₀ N₀ he
      cases he
      exact ⟨_, _, hM, hN, hrefl _⟩
    | conv _ _ hc ihE _ =>
      intro M₀ N₀ he
      rcases ihE M₀ N₀ he with ⟨A, B, hM, hN, hca⟩
      exact ⟨A, B, hM, hN, htrans hca hc⟩
  exact hgen h M N rfl

/-- Impredicative polymorphism over `□` (`Π X : □. *`) is not typable in `λHOL` because
`λHOL` lacks any `(Δ, s)` rule. -/
theorem lambdaHOL_not_derivable_impredicative_box
    (Γ : List (Term Sort3 Empty)) (B : Term Sort3 Empty) (T : Term Sort3 Empty) :
    ¬ Derivable PTSSpec.lambdaHOL (EmptySig Sort3) BetaConv Γ (.pi (.sort .box) B) T := by
  intro h
  rcases h.pi_inv BetaConv.refl BetaConv.trans BetaConv.shift with
    ⟨s₁, s₂, s₃, hrul, hbox, _, _⟩
  rcases hbox.sort_inv BetaConv.refl BetaConv.trans BetaConv.shift with ⟨s₁', hax, hconv⟩
  have heq : s₁' = s₁ := BetaConv.sort_inj hconv
  subst heq
  simp only [PTSSpec.lambdaHOL_axioms_iff, PTSSpec.lambdaHOL_rules_iff] at hax hrul
  rcases hax with ⟨h1, _⟩ | ⟨_, h2⟩
  · cases h1
  · subst h2
    rcases hrul with ⟨hdisj, _⟩
    rcases hdisj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

/-- In `λU⁻`, impredicative polymorphism `Π X : □. (X → X)` is derivable at sort `□` via rule
`(Δ, □)`. -/
theorem lambdaUMinus_derivable_impredicative_box :
    Derivable PTSSpec.lambdaUMinus (EmptySig Sort3) BetaConv []
      (.pi (.sort .box) ((Term.var 0).arrow (.var 0))) (.sort .box) := by
  have hbox : Derivable PTSSpec.lambdaUMinus (EmptySig Sort3) BetaConv []
      (.sort .box) (.sort .delta) :=
    .sort (by simp)
  have hx : Derivable PTSSpec.lambdaUMinus (EmptySig Sort3) BetaConv [.sort .box]
      (.var 0) (.sort .box) :=
    by simpa only [shift_sort] using Derivable.var hbox
  exact Derivable.pi (s₂ := .box) (by simp) hbox
    (Derivable.arrow_pi (s₃ := .box) (by simp) hx hx)

/-- Consistency of sort axioms in `λHOL`: `⊢ * : *` is not derivable. -/
theorem not_derivable_star_star_lambdaHOL (Γ : List (Term Sort3 Empty)) :
    ¬ Derivable PTSSpec.lambdaHOL (EmptySig Sort3) BetaConv Γ (.sort .star) (.sort .star) := by
  intro h
  rcases h.sort_inv BetaConv.refl BetaConv.trans BetaConv.shift with ⟨s₂, hax, hconv⟩
  have heq := BetaConv.sort_inj hconv
  subst heq
  simp at hax

/-- Non-vacuity witness: the polymorphic identity is derivable in empty-context `λHOL`. -/
theorem exists_derivable_lambdaHOL :
    ∃ M A : Term Sort3 Empty,
      Derivable PTSSpec.lambdaHOL (EmptySig Sort3) BetaConv [] M A := by
  refine ⟨Term.lam (.sort .star) (.var 0), (Term.sort .star).arrow (.sort .star), ?_⟩
  have hstar : Derivable PTSSpec.lambdaHOL (EmptySig Sort3) BetaConv []
      (.sort .star) (.sort .box) :=
    .sort (by simp)
  have hp : Derivable PTSSpec.lambdaHOL (EmptySig Sort3) BetaConv [.sort .star]
      (.var 0) (.sort .star) := by
    simpa only [shift_sort] using Derivable.var hstar
  exact Derivable.arrow_lam (s₃ := .box) (by simp) hstar hstar
    (by simpa only [shift_sort] using hp)

/-- Negative witness: there exists a closed PTS term that is untypable in `λHOL`. -/
theorem exists_not_derivable_lambdaHOL :
    ∃ M : Term Sort3 Empty, ∀ T : Term Sort3 Empty,
      ¬ Derivable PTSSpec.lambdaHOL (EmptySig Sort3) BetaConv [] M T :=
  ⟨.pi (.sort .box) (.sort .star), fun T h ↦
    lambdaHOL_not_derivable_impredicative_box [] (.sort .star) T h⟩

end Typing

end PaperLib.Computability.TypeTheory.PureTypeSystem
