module

public import PaperLib.Logic.ProofTheory.Rewriting
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Data.List.Shortlex

/-!
# String Rewriting Systems, Thue Congruence, Admissible Termination, and Normal-Form Transversals

Foundations of string rewriting systems (semi-Thue systems) over arbitrary alphabets on canonical
`FreeMonoid`, `Con`, `PresentedMonoid`, and `Relation` carriers inside `namespace FreeMonoid`.

## Main declarations

* `PaperLib.FreeMonoid.RewriteStep`, `PaperLib.FreeMonoid.RewritesTo`,
  `PaperLib.FreeMonoid.ThueEquiv`, `PaperLib.FreeMonoid.RewriteJoinable`,
  `PaperLib.FreeMonoid.IsRewriteIrreducible`, `PaperLib.FreeMonoid.rewriteIrreducibles`.
* `PaperLib.FreeMonoid.IsTerminatingSystem`, `PaperLib.FreeMonoid.IsLocallyConfluentSystem`,
  `PaperLib.FreeMonoid.IsConfluentSystem`, `PaperLib.FreeMonoid.IsChurchRosserSystem`,
  `PaperLib.FreeMonoid.IsConvergentSystem`, `PaperLib.FreeMonoid.IsLengthReducing`,
  `PaperLib.FreeMonoid.IsTwoSidedCompatibleWF`, `PaperLib.FreeMonoid.IsReductionOrder`,
  `PaperLib.FreeMonoid.IsOrderCompatible`, `PaperLib.FreeMonoid.ShortlexLT`.
* `PaperLib.FreeMonoid.thueCon`, `PaperLib.FreeMonoid.thueCon_eq_conGen`,
  `PaperLib.FreeMonoid.thueEquiv_iff_conGen`,
  `PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv`,
  `PaperLib.FreeMonoid.hom_respects_rewriting_tfae`,
  `PaperLib.FreeMonoid.lift_respects_rewriting_tfae`.
* `PaperLib.FreeMonoid.IsConvergentSystem.normalForm`,
  `PaperLib.FreeMonoid.IsConvergentSystem.word_problem_tfae`,
  `PaperLib.FreeMonoid.IsConvergentSystem.irreducibleEquivPresentedMonoid`,
  `PaperLib.FreeMonoid.NormalFormMonoid`,
  `PaperLib.FreeMonoid.IsConvergentSystem.normalFormMulEquiv`,
  `PaperLib.FreeMonoid.eraseSqRule`, `PaperLib.FreeMonoid.loopRule`.

## References

* F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1998,
  ISBN 0-521-77920-0.
* J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New
  Series 12, Oxford University Press, 1995, doi:10.1093/oso/9780198511946.001.0001.
* G. Huet, *Confluent reductions: Abstract properties and applications to term rewriting systems*,
  J. ACM 27 (1980), 797–821, doi:10.1145/322217.322230.
* C. C. Squier, *Word problems and a homological finiteness condition for monoids*, J. Pure Appl.
  Algebra 49 (1987), 201–217, doi:10.1016/0022-4049(87)90129-0.
* Islam Foniqi, *Twisted right-angled Artin groups*, arXiv:2407.06933 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.FreeMonoid

open _root_.FreeMonoid

universe u v

section Definitions
variable {α : Type u} (R : FreeMonoid α → FreeMonoid α → Prop)

/-- One-step string rewriting `u →_R v` on `FreeMonoid α`: two-sided context closure of `R`. -/
@[expose] def RewriteStep (u v : FreeMonoid α) : Prop :=
  ∃ p q l r : FreeMonoid α, R l r ∧ u = p * l * q ∧ v = p * r * q

/-- Definitional unfolding of `PaperLib.FreeMonoid.RewriteStep`. -/
theorem rewriteStep_def (u v : FreeMonoid α) :
    RewriteStep R u v = ∃ p q l r : FreeMonoid α, R l r ∧ u = p * l * q ∧ v = p * r * q := rfl

/-- Multi-step string derivation `u →_R^* v` (`Relation.ReflTransGen (RewriteStep R)`). -/
@[expose] def RewritesTo : FreeMonoid α → FreeMonoid α → Prop :=
  Relation.ReflTransGen (RewriteStep R)

/-- Definitional unfolding of `PaperLib.FreeMonoid.RewritesTo`. -/
theorem rewritesTo_def : RewritesTo R = Relation.ReflTransGen (RewriteStep R) := rfl

/-- `Std.Refl` instance for `PaperLib.FreeMonoid.RewritesTo R`. -/
@[expose] instance instReflRewritesTo : Std.Refl (RewritesTo R) :=
  ⟨fun _ ↦ Relation.ReflTransGen.refl⟩

/-- Symmetric Thue conversion `u ↔_R^* v` (`Relation.EqvGen (RewriteStep R)`). -/
@[expose] def ThueEquiv : FreeMonoid α → FreeMonoid α → Prop := Relation.EqvGen (RewriteStep R)

/-- Definitional unfolding of `PaperLib.FreeMonoid.ThueEquiv`. -/
theorem thueEquiv_def : ThueEquiv R = Relation.EqvGen (RewriteStep R) := rfl

/-- `Equivalence` proof for `PaperLib.FreeMonoid.ThueEquiv R`. -/
theorem equivalence_thueEquiv : Equivalence (ThueEquiv R) :=
  ⟨Relation.EqvGen.refl, fun h ↦ Relation.EqvGen.symm _ _ h,
    fun h₁ h₂ ↦ Relation.EqvGen.trans _ _ _ h₁ h₂⟩

/-- Multi-step joinability `u ↓_R v` on `FreeMonoid α` with respect to `RewriteStep R`. -/
@[expose] def RewriteJoinable : FreeMonoid α → FreeMonoid α → Prop :=
  Relation.Joinable (RewriteStep R)

/-- Definitional unfolding of `PaperLib.FreeMonoid.RewriteJoinable`. -/
theorem rewriteJoinable_def : RewriteJoinable R = Relation.Joinable (RewriteStep R) := rfl

/-- A word `w : FreeMonoid α` is `R`-irreducible if it is in normal form under `RewriteStep R`. -/
@[expose] def IsRewriteIrreducible (w : FreeMonoid α) : Prop :=
  Relation.IsNormalForm (RewriteStep R) w

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsRewriteIrreducible`. -/
theorem isRewriteIrreducible_def (w : FreeMonoid α) :
    IsRewriteIrreducible R w = Relation.IsNormalForm (RewriteStep R) w := rfl

/-- The set `Irr(R)` of `R`-irreducible words in `FreeMonoid α`. -/
@[expose] def rewriteIrreducibles : Set (FreeMonoid α) := {w | IsRewriteIrreducible R w}

/-- Definitional unfolding of `PaperLib.FreeMonoid.rewriteIrreducibles`. -/
theorem rewriteIrreducibles_def : rewriteIrreducibles R = {w | IsRewriteIrreducible R w} := rfl

/-- A string rewriting system `R` is terminating if `RewriteStep R` is terminating. -/
@[expose] def IsTerminatingSystem : Prop := Relation.IsTerminating (RewriteStep R)

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsTerminatingSystem`. -/
theorem isTerminatingSystem_def :
    IsTerminatingSystem R = Relation.IsTerminating (RewriteStep R) := rfl

/-- A string rewriting system `R` is locally confluent if `RewriteStep R` is locally confluent. -/
@[expose] def IsLocallyConfluentSystem : Prop := Relation.IsLocallyConfluent (RewriteStep R)

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsLocallyConfluentSystem`. -/
theorem isLocallyConfluentSystem_def :
    IsLocallyConfluentSystem R = Relation.IsLocallyConfluent (RewriteStep R) := rfl

/-- A string rewriting system `R` is confluent if `RewriteStep R` is confluent. -/
@[expose] def IsConfluentSystem : Prop := Relation.IsConfluent (RewriteStep R)

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsConfluentSystem`. -/
theorem isConfluentSystem_def : IsConfluentSystem R = Relation.IsConfluent (RewriteStep R) := rfl

/-- A string rewriting system `R` is Church–Rosser if `RewriteStep R` is Church–Rosser. -/
@[expose] def IsChurchRosserSystem : Prop := Relation.IsChurchRosser (RewriteStep R)

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsChurchRosserSystem`. -/
theorem isChurchRosserSystem_def :
    IsChurchRosserSystem R = Relation.IsChurchRosser (RewriteStep R) := rfl

/-- A string rewriting system `R` is convergent if it is both terminating and confluent. -/
@[expose] def IsConvergentSystem : Prop := IsTerminatingSystem R ∧ IsConfluentSystem R

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsConvergentSystem`. -/
theorem isConvergentSystem_def :
    IsConvergentSystem R = (IsTerminatingSystem R ∧ IsConfluentSystem R) := rfl

/-- A rule relation `R` is length-reducing if `r.toList.length < l.toList.length` for `R l r`. -/
@[expose] def IsLengthReducing : Prop :=
  ∀ ⦃l r : FreeMonoid α⦄, R l r → r.toList.length < l.toList.length

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsLengthReducing`. -/
theorem isLengthReducing_def :
    IsLengthReducing R = ∀ ⦃l r : FreeMonoid α⦄, R l r → r.toList.length < l.toList.length := rfl
end Definitions

section DefinitionAPI
variable {α : Type u} {R : FreeMonoid α → FreeMonoid α → Prop}

/-- Characterization of a one-step rewrite `PaperLib.FreeMonoid.RewriteStep`. -/
@[grind =] theorem rewriteStep_iff {u v : FreeMonoid α} :
    RewriteStep R u v ↔ ∃ p q l r : FreeMonoid α, R l r ∧ u = p * l * q ∧ v = p * r * q := Iff.rfl

/-- Characterization of `PaperLib.FreeMonoid.RewritesTo` as
`Relation.ReflTransGen (RewriteStep R)`. -/
theorem rewritesTo_iff_reflTransGen {u v : FreeMonoid α} :
    RewritesTo R u v ↔ Relation.ReflTransGen (RewriteStep R) u v := Iff.rfl

/-- Multi-step string derivation is reflexive. -/
theorem RewritesTo.refl (u : FreeMonoid α) : RewritesTo R u u := Relation.ReflTransGen.refl

/-- Multi-step string derivation is transitive. -/
theorem RewritesTo.trans {u v w : FreeMonoid α} (huv : RewritesTo R u v) (hvw : RewritesTo R v w) :
    RewritesTo R u w := Relation.ReflTransGen.trans huv hvw

/-- A single rewriting step yields a multi-step derivation. -/
theorem RewritesTo.single {u v : FreeMonoid α} (h : RewriteStep R u v) : RewritesTo R u v :=
  Relation.ReflTransGen.single h

/-- Prepending a single rewriting step to a derivation. -/
theorem RewritesTo.head {u v w : FreeMonoid α} (huv : RewriteStep R u v) (hvw : RewritesTo R v w) :
    RewritesTo R u w := Relation.ReflTransGen.head huv hvw

/-- Appending a single rewriting step to a derivation. -/
theorem RewritesTo.tail {u v w : FreeMonoid α} (huv : RewritesTo R u v) (hvw : RewriteStep R v w) :
    RewritesTo R u w := Relation.ReflTransGen.tail huv hvw

/-- Head case split for `PaperLib.FreeMonoid.RewritesTo`. -/
theorem RewritesTo.cases_head {u v : FreeMonoid α} (h : RewritesTo R u v) :
    u = v ∨ ∃ w, RewriteStep R u w ∧ RewritesTo R w v := Relation.ReflTransGen.cases_head h

/-- Characterization of `PaperLib.FreeMonoid.ThueEquiv` as `Relation.EqvGen (RewriteStep R)`. -/
theorem thueEquiv_iff_eqvGen {u v : FreeMonoid α} :
    ThueEquiv R u v ↔ Relation.EqvGen (RewriteStep R) u v := Iff.rfl

/-- Thue equivalence is reflexive. -/
theorem ThueEquiv.refl (u : FreeMonoid α) : ThueEquiv R u u := Relation.EqvGen.refl u

/-- Thue equivalence is symmetric. -/
theorem ThueEquiv.symm {u v : FreeMonoid α} (h : ThueEquiv R u v) : ThueEquiv R v u :=
  Relation.EqvGen.symm u v h

/-- Thue equivalence is transitive. -/
theorem ThueEquiv.trans {u v w : FreeMonoid α} (huv : ThueEquiv R u v) (hvw : ThueEquiv R v w) :
    ThueEquiv R u w := Relation.EqvGen.trans u v w huv hvw

/-- Every single rewriting step gives a Thue equivalence. -/
theorem ThueEquiv.of_rewriteStep {u v : FreeMonoid α} (h : RewriteStep R u v) : ThueEquiv R u v :=
  Relation.EqvGen.rel u v h

/-- Every rule `R l r` gives a Thue equivalence `ThueEquiv R l r`. -/
theorem ThueEquiv.of_rule {l r : FreeMonoid α} (h : R l r) : ThueEquiv R l r :=
  .of_rewriteStep ⟨1, 1, l, r, h, by simp, by simp⟩

/-- Every multi-step derivation gives a Thue equivalence. -/
theorem ThueEquiv.of_rewritesTo {u v : FreeMonoid α} (h : RewritesTo R u v) : ThueEquiv R u v :=
  Relation.reflTransGen_le_eqvGen (RewriteStep R) u v h

/-- Characterization of joinability `PaperLib.FreeMonoid.RewriteJoinable`. -/
@[grind =] theorem rewriteJoinable_iff {u v : FreeMonoid α} :
    RewriteJoinable R u v ↔ ∃ w : FreeMonoid α, RewritesTo R u w ∧ RewritesTo R v w := Iff.rfl

/-- Joinability under string rewriting is reflexive. -/
theorem RewriteJoinable.refl (u : FreeMonoid α) : RewriteJoinable R u u :=
  Relation.Joinable.refl (RewriteStep R) u

/-- Joinability under string rewriting is symmetric. -/
theorem RewriteJoinable.symm {u v : FreeMonoid α} (h : RewriteJoinable R u v) :
    RewriteJoinable R v u := Relation.Joinable.symm h

/-- Left derivation `u →_R^* v` implies joinability `u ↓_R v`. -/
theorem RewriteJoinable.of_rewritesTo_left {u v : FreeMonoid α} (h : RewritesTo R u v) :
    RewriteJoinable R u v := Relation.Joinable.of_reflTransGen_left h

/-- Right derivation `v →_R^* u` implies joinability `u ↓_R v`. -/
theorem RewriteJoinable.of_rewritesTo_right {u v : FreeMonoid α} (h : RewritesTo R v u) :
    RewriteJoinable R u v := (RewriteJoinable.of_rewritesTo_left h).symm

/-- Joinable words are Thue equivalent. -/
theorem RewriteJoinable.thueEquiv {u v : FreeMonoid α} (h : RewriteJoinable R u v) :
    ThueEquiv R u v := Relation.Joinable.eqvGen h

/-- Characterization of `PaperLib.FreeMonoid.IsRewriteIrreducible`. -/
@[grind =] theorem isRewriteIrreducible_iff {w : FreeMonoid α} :
    IsRewriteIrreducible R w ↔ ∀ v : FreeMonoid α, ¬ RewriteStep R w v := Iff.rfl

/-- An `R`-irreducible word admits no nontrivial derivations. -/
theorem IsRewriteIrreducible.eq_of_rewritesTo {u v : FreeMonoid α} (hu : IsRewriteIrreducible R u)
    (huv : RewritesTo R u v) : u = v := Relation.eq_of_isNormalForm_of_reflTransGen hu huv

/-- Joinable `R`-irreducible words are equal. -/
theorem eq_of_rewriteJoinable_of_isRewriteIrreducible {u v : FreeMonoid α}
    (hj : RewriteJoinable R u v) (hu : IsRewriteIrreducible R u) (hv : IsRewriteIrreducible R v) :
    u = v := Relation.eq_of_joinable_of_isNormalForm hj hu hv

/-- Membership characterization for `PaperLib.FreeMonoid.rewriteIrreducibles`. -/
@[simp, grind =] theorem mem_rewriteIrreducibles_iff {w : FreeMonoid α} :
    w ∈ rewriteIrreducibles R ↔ IsRewriteIrreducible R w := Iff.rfl

/-- Characterization of `PaperLib.FreeMonoid.IsTerminatingSystem` via well-foundedness. -/
@[simp, grind =] theorem isTerminatingSystem_iff :
    IsTerminatingSystem R ↔ WellFounded (fun v u ↦ RewriteStep R u v) := Iff.rfl

/-- Characterization of `PaperLib.FreeMonoid.IsLocallyConfluentSystem`. -/
@[grind =] theorem isLocallyConfluentSystem_iff : IsLocallyConfluentSystem R ↔
    ∀ u v w : FreeMonoid α, RewriteStep R u v → RewriteStep R u w → RewriteJoinable R v w := Iff.rfl

/-- Characterization of `PaperLib.FreeMonoid.IsConfluentSystem`. -/
@[grind =] theorem isConfluentSystem_iff : IsConfluentSystem R ↔
    ∀ u v w : FreeMonoid α, RewritesTo R u v → RewritesTo R u w → RewriteJoinable R v w := Iff.rfl

/-- Characterization of `PaperLib.FreeMonoid.IsChurchRosserSystem`. -/
@[grind =] theorem isChurchRosserSystem_iff : IsChurchRosserSystem R ↔
    ∀ u v : FreeMonoid α, ThueEquiv R u v → RewriteJoinable R u v := Iff.rfl

/-- Equivalence of the Church–Rosser property and confluence for string rewriting systems. -/
theorem isChurchRosserSystem_iff_isConfluentSystem :
    IsChurchRosserSystem R ↔ IsConfluentSystem R := Relation.isChurchRosser_iff_isConfluent

/-- Every confluent string rewriting system is locally confluent. -/
theorem IsConfluentSystem.isLocallyConfluentSystem (h : IsConfluentSystem R) :
    IsLocallyConfluentSystem R := Relation.IsConfluent.isLocallyConfluent h

/-- Every confluent string rewriting system is Church–Rosser. -/
theorem IsConfluentSystem.isChurchRosserSystem (h : IsConfluentSystem R) :
    IsChurchRosserSystem R := Relation.IsConfluent.isChurchRosser h

/-- Every Church–Rosser string rewriting system is confluent. -/
theorem IsChurchRosserSystem.isConfluentSystem (h : IsChurchRosserSystem R) :
    IsConfluentSystem R := Relation.IsChurchRosser.isConfluent h

/-- Characterization of `PaperLib.FreeMonoid.IsConvergentSystem`. -/
@[simp, grind =] theorem isConvergentSystem_iff :
    IsConvergentSystem R ↔ IsTerminatingSystem R ∧ IsConfluentSystem R := Iff.rfl

/-- Every convergent string rewriting system is terminating. -/
theorem IsConvergentSystem.isTerminatingSystem (h : IsConvergentSystem R) :
    IsTerminatingSystem R := h.1

/-- Every convergent string rewriting system is confluent. -/
theorem IsConvergentSystem.isConfluentSystem (h : IsConvergentSystem R) : IsConfluentSystem R := h.2

/-- Every convergent string rewriting system is Church–Rosser. -/
theorem IsConvergentSystem.isChurchRosserSystem (h : IsConvergentSystem R) :
    IsChurchRosserSystem R := h.2.isChurchRosserSystem

/-- Every convergent string rewriting system is locally confluent. -/
theorem IsConvergentSystem.isLocallyConfluentSystem (h : IsConvergentSystem R) :
    IsLocallyConfluentSystem R := h.2.isLocallyConfluentSystem

/-- **Newman's Lemma**: a terminating locally confluent string rewriting system is convergent. -/
theorem IsConvergentSystem.of_isLocallyConfluentSystem (hterm : IsTerminatingSystem R)
    (hloc : IsLocallyConfluentSystem R) : IsConvergentSystem R :=
  ⟨hterm, Relation.isConfluent_of_isTerminating_of_isLocallyConfluent hterm hloc⟩

/-- Characterization of `PaperLib.FreeMonoid.IsLengthReducing`. -/
@[grind =] theorem isLengthReducing_iff : IsLengthReducing R ↔
    ∀ ⦃l r : FreeMonoid α⦄, R l r → r.toList.length < l.toList.length := Iff.rfl

/-- Two-sided multiplication-compatible well-founded relation on `FreeMonoid α`. -/
@[expose] def IsTwoSidedCompatibleWF (ltRel : FreeMonoid α → FreeMonoid α → Prop) : Prop :=
  WellFounded ltRel ∧ ∀ p q x y : FreeMonoid α, ltRel x y → ltRel (p * x * q) (p * y * q)

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsTwoSidedCompatibleWF`. -/
theorem isTwoSidedCompatibleWF_def (ltRel : FreeMonoid α → FreeMonoid α → Prop) :
    IsTwoSidedCompatibleWF ltRel = (WellFounded ltRel ∧
      ∀ p q x y : FreeMonoid α, ltRel x y → ltRel (p * x * q) (p * y * q)) := rfl

/-- Characterization of `PaperLib.FreeMonoid.IsTwoSidedCompatibleWF`. -/
@[grind =] theorem isTwoSidedCompatibleWF_iff {ltRel : FreeMonoid α → FreeMonoid α → Prop} :
    IsTwoSidedCompatibleWF ltRel ↔ WellFounded ltRel ∧
      ∀ p q x y : FreeMonoid α, ltRel x y → ltRel (p * x * q) (p * y * q) := Iff.rfl

/-- A reduction order on `FreeMonoid α`: strict partial order + two-sided compatible WF. -/
@[expose] def IsReductionOrder (ltRel : FreeMonoid α → FreeMonoid α → Prop) : Prop :=
  IsStrictOrder (FreeMonoid α) ltRel ∧ IsTwoSidedCompatibleWF ltRel

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsReductionOrder`. -/
theorem isReductionOrder_def (ltRel : FreeMonoid α → FreeMonoid α → Prop) :
    IsReductionOrder ltRel =
      (IsStrictOrder (FreeMonoid α) ltRel ∧ IsTwoSidedCompatibleWF ltRel) := rfl

/-- Characterization of `PaperLib.FreeMonoid.IsReductionOrder`. -/
@[grind =] theorem isReductionOrder_iff {ltRel : FreeMonoid α → FreeMonoid α → Prop} :
    IsReductionOrder ltRel ↔
      IsStrictOrder (FreeMonoid α) ltRel ∧ IsTwoSidedCompatibleWF ltRel := Iff.rfl

/-- Compatibility of `R` with `ltRel`: every rule `R l r` satisfies `ltRel r l`. -/
@[expose] def IsOrderCompatible (ltRel R : FreeMonoid α → FreeMonoid α → Prop) : Prop :=
  ∀ ⦃l r : FreeMonoid α⦄, R l r → ltRel r l

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsOrderCompatible`. -/
theorem isOrderCompatible_def (ltRel R : FreeMonoid α → FreeMonoid α → Prop) :
    IsOrderCompatible ltRel R = ∀ ⦃l r : FreeMonoid α⦄, R l r → ltRel r l := rfl

/-- Characterization of `PaperLib.FreeMonoid.IsOrderCompatible`. -/
@[grind =] theorem isOrderCompatible_iff {ltRel : FreeMonoid α → FreeMonoid α → Prop} :
    IsOrderCompatible ltRel R ↔ ∀ ⦃l r : FreeMonoid α⦄, R l r → ltRel r l := Iff.rfl
end DefinitionAPI

section ContextAndIrreducible
variable {α : Type u} {β : Type v} {R : FreeMonoid α → FreeMonoid α → Prop}

/-- Every rule `R l r` embeds as a single-step rewrite `RewriteStep R l r` via empty contexts. -/
theorem RewriteStep.of_rule {l r : FreeMonoid α} (h : R l r) : RewriteStep R l r :=
  ⟨1, 1, l, r, h, by simp, by simp⟩

/-- Two-sided context compatibility of `PaperLib.FreeMonoid.RewriteStep`. -/
theorem RewriteStep.mul_context {u v : FreeMonoid α} (p q : FreeMonoid α) (h : RewriteStep R u v) :
    RewriteStep R (p * u * q) (p * v * q) :=
  let ⟨p₀, q₀, l, r, hlr, hu, hv⟩ := h
  ⟨p * p₀, q₀ * q, l, r, hlr, by simp only [hu, mul_assoc], by simp only [hv, mul_assoc]⟩

/-- Left multiplication compatibility of `PaperLib.FreeMonoid.RewriteStep`. -/
theorem RewriteStep.mul_left {u v : FreeMonoid α} (p : FreeMonoid α) (h : RewriteStep R u v) :
    RewriteStep R (p * u) (p * v) := by simpa only [mul_one] using h.mul_context p 1

/-- Right multiplication compatibility of `PaperLib.FreeMonoid.RewriteStep`. -/
theorem RewriteStep.mul_right {u v : FreeMonoid α} (q : FreeMonoid α) (h : RewriteStep R u v) :
    RewriteStep R (u * q) (v * q) := by simpa only [one_mul] using h.mul_context 1 q

/-- Two-sided context compatibility of `PaperLib.FreeMonoid.RewritesTo`. -/
theorem RewritesTo.mul_context {u v : FreeMonoid α} (p q : FreeMonoid α) (h : RewritesTo R u v) :
    RewritesTo R (p * u * q) (p * v * q) := by induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (hstep.mul_context p q)

/-- Left multiplication compatibility of `PaperLib.FreeMonoid.RewritesTo`. -/
theorem RewritesTo.mul_left {u v : FreeMonoid α} (p : FreeMonoid α) (h : RewritesTo R u v) :
    RewritesTo R (p * u) (p * v) := by simpa only [mul_one] using h.mul_context p 1

/-- Right multiplication compatibility of `PaperLib.FreeMonoid.RewritesTo`. -/
theorem RewritesTo.mul_right {u v : FreeMonoid α} (q : FreeMonoid α) (h : RewritesTo R u v) :
    RewritesTo R (u * q) (v * q) := by simpa only [one_mul] using h.mul_context 1 q

/-- Word multiplication compatibility of `PaperLib.FreeMonoid.RewritesTo`. -/
theorem RewritesTo.mul {u₁ v₁ u₂ v₂ : FreeMonoid α} (h₁ : RewritesTo R u₁ v₁)
    (h₂ : RewritesTo R u₂ v₂) : RewritesTo R (u₁ * u₂) (v₁ * v₂) :=
  (h₁.mul_right u₂).trans (h₂.mul_left v₁)

/-- Word multiplication compatibility of `PaperLib.FreeMonoid.RewriteJoinable`. -/
theorem RewriteJoinable.mul {u₁ v₁ u₂ v₂ : FreeMonoid α} (h₁ : RewriteJoinable R u₁ v₁)
    (h₂ : RewriteJoinable R u₂ v₂) : RewriteJoinable R (u₁ * u₂) (v₁ * v₂) :=
  let ⟨w₁, hu₁, hv₁⟩ := h₁; let ⟨w₂, hu₂, hv₂⟩ := h₂
  ⟨w₁ * w₂, RewritesTo.mul hu₁ hu₂, RewritesTo.mul hv₁ hv₂⟩

/-- Two-sided context compatibility of `PaperLib.FreeMonoid.RewriteJoinable`. -/
theorem RewriteJoinable.mul_context {u v : FreeMonoid α} (p q : FreeMonoid α)
    (h : RewriteJoinable R u v) : RewriteJoinable R (p * u * q) (p * v * q) :=
  ((RewriteJoinable.refl p).mul h).mul (RewriteJoinable.refl q)

/-- Left multiplication compatibility of `PaperLib.FreeMonoid.RewriteJoinable`. -/
theorem RewriteJoinable.mul_left {u v : FreeMonoid α} (p : FreeMonoid α)
    (h : RewriteJoinable R u v) : RewriteJoinable R (p * u) (p * v) :=
  (RewriteJoinable.refl p).mul h

/-- Right multiplication compatibility of `PaperLib.FreeMonoid.RewriteJoinable`. -/
theorem RewriteJoinable.mul_right {u v : FreeMonoid α} (q : FreeMonoid α)
    (h : RewriteJoinable R u v) : RewriteJoinable R (u * q) (v * q) :=
  h.mul (RewriteJoinable.refl q)

/-- Two-sided context compatibility of `PaperLib.FreeMonoid.ThueEquiv`. -/
theorem ThueEquiv.mul_context {u v : FreeMonoid α} (p q : FreeMonoid α) (h : ThueEquiv R u v) :
    ThueEquiv R (p * u * q) (p * v * q) := by induction h with
  | rel _ _ hxy => exact .of_rewriteStep (hxy.mul_context p q)
  | refl x => exact .refl (p * x * q)
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Word multiplication compatibility of `PaperLib.FreeMonoid.ThueEquiv`. -/
theorem ThueEquiv.mul {u₁ v₁ u₂ v₂ : FreeMonoid α} (h₁ : ThueEquiv R u₁ v₁)
    (h₂ : ThueEquiv R u₂ v₂) : ThueEquiv R (u₁ * u₂) (v₁ * v₂) := by
  have hleft : ThueEquiv R (u₁ * u₂) (v₁ * u₂) := by simpa only [one_mul] using h₁.mul_context 1 u₂
  have hright : ThueEquiv R (v₁ * u₂) (v₁ * v₂) := by simpa only [mul_one] using h₂.mul_context v₁ 1
  exact hleft.trans hright

/-- **Factor-avoidance characterization**: `w` is `R`-irreducible iff `w` contains no rule LHS. -/
theorem isRewriteIrreducible_iff_forall_ne_mul {w : FreeMonoid α} :
    IsRewriteIrreducible R w ↔ ∀ p q l r : FreeMonoid α, R l r → w ≠ p * l * q := by
  simp only [isRewriteIrreducible_iff, rewriteStep_iff]
  exact ⟨fun h p q l r hlr hw ↦ h (p * r * q) ⟨p, q, l, r, hlr, hw, rfl⟩,
    fun h _ ⟨p, q, l, r, hlr, hw, _⟩ ↦ h p q l r hlr hw⟩

/-- Subword heredity of `R`-irreducibility for middle factors. -/
theorem IsRewriteIrreducible.of_mul_mid {p u q : FreeMonoid α}
    (h : IsRewriteIrreducible R (p * u * q)) : IsRewriteIrreducible R u := by
  rw [isRewriteIrreducible_iff_forall_ne_mul] at h ⊢
  rintro p' q' l r hlr rfl; exact h (p * p') (q' * q) l r hlr (by simp only [mul_assoc])

/-- Subword heredity of `R`-irreducibility for prefixes. -/
theorem IsRewriteIrreducible.of_mul_left {p q : FreeMonoid α}
    (h : IsRewriteIrreducible R (p * q)) : IsRewriteIrreducible R p :=
  (show IsRewriteIrreducible R (1 * p * q) by simpa only [one_mul] using h).of_mul_mid

/-- Subword heredity of `R`-irreducibility for suffixes. -/
theorem IsRewriteIrreducible.of_mul_right {p q : FreeMonoid α}
    (h : IsRewriteIrreducible R (p * q)) : IsRewriteIrreducible R q :=
  (show IsRewriteIrreducible R (p * q * 1) by simpa only [mul_one] using h).of_mul_mid

/-- Empty-word irreducibility characterization: `1` is `R`-irreducible iff `∀ r, ¬ R 1 r`. -/
theorem isRewriteIrreducible_one_iff : IsRewriteIrreducible R 1 ↔ ∀ r : FreeMonoid α, ¬ R 1 r := by
  rw [isRewriteIrreducible_iff_forall_ne_mul]
  refine ⟨fun h r h1r ↦ h 1 1 1 r h1r (by simp), fun h p q l r hlr h1 ↦ ?_⟩
  have hlen := congr_arg (fun w : FreeMonoid α ↦ w.toList.length) h1
  simp only [toList_one, List.length_nil, toList_mul, List.length_append] at hlen
  exact h r ((FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega : l.toList.length = 0)) :
    l = 1) ▸ hlr)

/-- Monotonicity of `PaperLib.FreeMonoid.RewriteStep` in `R`. -/
theorem RewriteStep.mono {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop}
    (hR : ∀ ⦃l r⦄, R₁ l r → R₂ l r) {u v : FreeMonoid α} (h : RewriteStep R₁ u v) :
    RewriteStep R₂ u v := let ⟨p, q, l, r, hlr, hu, hv⟩ := h; ⟨p, q, l, r, hR hlr, hu, hv⟩

/-- Monotonicity of `PaperLib.FreeMonoid.RewritesTo` in `R`. -/
theorem RewritesTo.mono {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop}
    (hR : ∀ ⦃l r⦄, R₁ l r → R₂ l r) {u v : FreeMonoid α} (h : RewritesTo R₁ u v) :
    RewritesTo R₂ u v := Relation.ReflTransGen.mono (fun _ _ hs ↦ hs.mono hR) u v h

/-- Monotonicity of `PaperLib.FreeMonoid.ThueEquiv` in `R`. -/
theorem ThueEquiv.mono {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop}
    (hR : ∀ ⦃l r⦄, R₁ l r → R₂ l r) {u v : FreeMonoid α} (h : ThueEquiv R₁ u v) :
    ThueEquiv R₂ u v := Relation.EqvGen.mono (fun _ _ hs ↦ hs.mono hR) u v h

/-- Monotonicity of `PaperLib.FreeMonoid.RewriteJoinable` in `R`. -/
theorem RewriteJoinable.mono {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop}
    (hR : ∀ ⦃l r⦄, R₁ l r → R₂ l r) {u v : FreeMonoid α} (h : RewriteJoinable R₁ u v) :
    RewriteJoinable R₂ u v :=
  let ⟨w, hu, hv⟩ := h; ⟨w, RewritesTo.mono hR hu, RewritesTo.mono hR hv⟩

/-- Antitonicity of `PaperLib.FreeMonoid.IsRewriteIrreducible` in `R`. -/
theorem IsRewriteIrreducible.anti {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop}
    (hR : ∀ ⦃l r⦄, R₁ l r → R₂ l r) {w : FreeMonoid α} (h : IsRewriteIrreducible R₂ w) :
    IsRewriteIrreducible R₁ w := fun v hv ↦ h v (hv.mono hR)

/-- Antitonicity of `PaperLib.FreeMonoid.rewriteIrreducibles` in `R`. -/
theorem rewriteIrreducibles_anti {R₁ R₂ : FreeMonoid α → FreeMonoid α → Prop}
    (hR : ∀ ⦃l r⦄, R₁ l r → R₂ l r) : rewriteIrreducibles R₂ ⊆ rewriteIrreducibles R₁ :=
  fun _ hw ↦ hw.anti hR

/-- Pushforward rule relation `f_*(R)` on `FreeMonoid β` along `f : α → β`. -/
@[expose] def mapRel (f : α → β) (R : FreeMonoid α → FreeMonoid α → Prop)
    (u v : FreeMonoid β) : Prop :=
  ∃ l r : FreeMonoid α, R l r ∧ FreeMonoid.map f l = u ∧ FreeMonoid.map f r = v

/-- Definitional unfolding of `PaperLib.FreeMonoid.mapRel`. -/
theorem mapRel_def (f : α → β) (R : FreeMonoid α → FreeMonoid α → Prop) (u v : FreeMonoid β) :
    mapRel f R u v =
      ∃ l r : FreeMonoid α, R l r ∧ FreeMonoid.map f l = u ∧ FreeMonoid.map f r = v := rfl

/-- Characterization of membership in the pushforward rule relation `PaperLib.FreeMonoid.mapRel`. -/
@[grind =] theorem mapRel_iff {f : α → β} {u v : FreeMonoid β} : mapRel f R u v ↔
    ∃ l r : FreeMonoid α, R l r ∧ FreeMonoid.map f l = u ∧ FreeMonoid.map f r = v := Iff.rfl

/-- Functoriality of `PaperLib.FreeMonoid.RewriteStep` along `FreeMonoid.map f`. -/
theorem RewriteStep.map (f : α → β) {u v : FreeMonoid α} (h : RewriteStep R u v) :
    RewriteStep (mapRel f R) (FreeMonoid.map f u) (FreeMonoid.map f v) := by
  rcases h with ⟨p, q, l, r, hlr, rfl, rfl⟩
  exact ⟨FreeMonoid.map f p, FreeMonoid.map f q, FreeMonoid.map f l, FreeMonoid.map f r,
    ⟨l, r, hlr, rfl, rfl⟩, by simp only [map_mul], by simp only [map_mul]⟩

/-- Functoriality of `PaperLib.FreeMonoid.RewritesTo` along `FreeMonoid.map f`. -/
theorem RewritesTo.map (f : α → β) {u v : FreeMonoid α} (h : RewritesTo R u v) :
    RewritesTo (mapRel f R) (FreeMonoid.map f u) (FreeMonoid.map f v) := by
  induction h with | refl => exact .refl _ | tail _ hstep ih => exact ih.tail (hstep.map f)

/-- Functoriality of `PaperLib.FreeMonoid.ThueEquiv` along `FreeMonoid.map f`. -/
theorem ThueEquiv.map (f : α → β) {u v : FreeMonoid α} (h : ThueEquiv R u v) :
    ThueEquiv (mapRel f R) (FreeMonoid.map f u) (FreeMonoid.map f v) := by induction h with
  | rel _ _ hxy => exact .of_rewriteStep (hxy.map f)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
end ContextAndIrreducible

section ThueCongruence
variable {α : Type u} {M : Type v} [Monoid M]

/-- Bundled multiplicative congruence on `FreeMonoid α` with underlying relation `ThueEquiv R`. -/
@[expose] def thueCon (R : FreeMonoid α → FreeMonoid α → Prop) : Con (FreeMonoid α) :=
  ⟨⟨ThueEquiv R, equivalence_thueEquiv R⟩, ThueEquiv.mul⟩

/-- Definitional unfolding of `PaperLib.FreeMonoid.thueCon`. -/
theorem thueCon_def (R : FreeMonoid α → FreeMonoid α → Prop) :
    thueCon R = ⟨⟨ThueEquiv R, equivalence_thueEquiv R⟩, ThueEquiv.mul⟩ := rfl

/-- Characterization of the congruence relation `PaperLib.FreeMonoid.thueCon`. -/
@[simp, grind =] theorem thueCon_rel {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} : thueCon R u v ↔ ThueEquiv R u v := Iff.rfl

/-- **Thue's Congruence Theorem**: `thueCon R` coincides identically with `conGen R`. -/
theorem thueCon_eq_conGen (R : FreeMonoid α → FreeMonoid α → Prop) : thueCon R = conGen R := by
  refine le_antisymm ?_ (Con.conGen_le.mpr fun _ _ h ↦ ThueEquiv.of_rule h)
  intro u v huv; change ThueEquiv R u v at huv; induction huv with
  | rel _ _ hstep =>
    rcases hstep with ⟨p, q, l, r, hlr, rfl, rfl⟩
    exact ((conGen R).mul ((conGen R).refl p) (.of l r hlr)).mul ((conGen R).refl q)
  | refl x => exact (conGen R).refl x
  | symm _ _ _ ih => exact (conGen R).symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (conGen R).trans ih₁ ih₂

/-- Pointwise Thue congruence theorem: `ThueEquiv R u v ↔ conGen R u v`. -/
theorem thueEquiv_iff_conGen {R : FreeMonoid α → FreeMonoid α → Prop} {u v : FreeMonoid α} :
    ThueEquiv R u v ↔ conGen R u v := by rw [← thueCon_rel, thueCon_eq_conGen]

/-- **Word-problem equivalence in `PresentedMonoid R`**: `mk R u = mk R v ↔ ThueEquiv R u v`. -/
theorem presentedMonoid_mk_eq_iff_thueEquiv {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} : PresentedMonoid.mk R u = PresentedMonoid.mk R v ↔ ThueEquiv R u v :=
  PresentedMonoid.mk_eq_mk_iff.trans thueEquiv_iff_conGen.symm

/-- Single-step rewriting preserves the quotient image in `PresentedMonoid R`. -/
theorem presentedMonoid_mk_eq_of_rewriteStep {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} (h : RewriteStep R u v) :
    PresentedMonoid.mk R u = PresentedMonoid.mk R v :=
  presentedMonoid_mk_eq_iff_thueEquiv.mpr (.of_rewriteStep h)

/-- Multi-step derivation preserves the quotient image in `PresentedMonoid R`. -/
theorem presentedMonoid_mk_eq_of_rewritesTo {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} (h : RewritesTo R u v) : PresentedMonoid.mk R u = PresentedMonoid.mk R v :=
  presentedMonoid_mk_eq_iff_thueEquiv.mpr (.of_rewritesTo h)

/-- A monoid homomorphism `φ : FreeMonoid α →* M` preserves `RewriteStep R` iff it preserves `R`. -/
theorem forall_rewriteStep_apply_eq_iff (R : FreeMonoid α → FreeMonoid α → Prop)
    (φ : FreeMonoid α →* M) : (∀ u v, RewriteStep R u v → φ u = φ v) ↔ ∀ l r, R l r → φ l = φ r :=
  ⟨fun h l r hlr ↦ h l r (.of_rule hlr),
    by rintro h _ _ ⟨p, q, l, r, hlr, rfl, rfl⟩; simp only [map_mul, h l r hlr]⟩

/-- A monoid homomorphism `φ : FreeMonoid α →* M` preserves `RewritesTo R` iff it preserves `R`. -/
theorem forall_rewritesTo_apply_eq_iff (R : FreeMonoid α → FreeMonoid α → Prop)
    (φ : FreeMonoid α →* M) : (∀ u v, RewritesTo R u v → φ u = φ v) ↔ ∀ l r, R l r → φ l = φ r :=
  ⟨fun h l r hlr ↦ h l r (.single (.of_rule hlr)), fun h _ _ huv ↦ by induction huv with
    | refl => rfl
    | tail _ hs ih => exact ih.trans ((forall_rewriteStep_apply_eq_iff R φ).mpr h _ _ hs)⟩

/-- A monoid homomorphism `φ : FreeMonoid α →* M` preserves `ThueEquiv R` iff it preserves `R`. -/
theorem forall_thueEquiv_apply_eq_iff (R : FreeMonoid α → FreeMonoid α → Prop)
    (φ : FreeMonoid α →* M) : (∀ u v, ThueEquiv R u v → φ u = φ v) ↔ ∀ l r, R l r → φ l = φ r :=
  ⟨fun h l r hlr ↦ h l r (.of_rule hlr), fun h _ _ huv ↦ by induction huv with
    | rel x y hxy => exact (forall_rewriteStep_apply_eq_iff R φ).mpr h x y hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂⟩

/-- **Soundness of rewriting under monoid homomorphisms (`List.TFAE`)**. -/
theorem hom_respects_rewriting_tfae (R : FreeMonoid α → FreeMonoid α → Prop)
    (φ : FreeMonoid α →* M) : List.TFAE [∀ l r : FreeMonoid α, R l r → φ l = φ r,
      ∀ u v : FreeMonoid α, RewriteStep R u v → φ u = φ v,
      ∀ u v : FreeMonoid α, RewritesTo R u v → φ u = φ v,
      ∀ u v : FreeMonoid α, ThueEquiv R u v → φ u = φ v] := by
  tfae_have 1 ↔ 2 := (forall_rewriteStep_apply_eq_iff R φ).symm
  tfae_have 1 ↔ 3 := (forall_rewritesTo_apply_eq_iff R φ).symm
  tfae_have 1 ↔ 4 := (forall_thueEquiv_apply_eq_iff R φ).symm; tfae_finish

/-- **Soundness of rewriting under `FreeMonoid.lift f` (`List.TFAE`)**. -/
theorem lift_respects_rewriting_tfae (R : FreeMonoid α → FreeMonoid α → Prop) (f : α → M) :
    List.TFAE [∀ l r : FreeMonoid α, R l r → FreeMonoid.lift f l = FreeMonoid.lift f r,
      ∀ u v : FreeMonoid α, RewriteStep R u v → FreeMonoid.lift f u = FreeMonoid.lift f v,
      ∀ u v : FreeMonoid α, RewritesTo R u v → FreeMonoid.lift f u = FreeMonoid.lift f v,
      ∀ u v : FreeMonoid α, ThueEquiv R u v → FreeMonoid.lift f u = FreeMonoid.lift f v] :=
  hom_respects_rewriting_tfae R (FreeMonoid.lift f)

/-- `FreeMonoid.lift f` preserves `RewriteStep R` iff it preserves `R`. -/
theorem forall_rewriteStep_lift_eq_iff (R : FreeMonoid α → FreeMonoid α → Prop) (f : α → M) :
    (∀ u v, RewriteStep R u v → FreeMonoid.lift f u = FreeMonoid.lift f v) ↔
      ∀ l r, R l r → FreeMonoid.lift f l = FreeMonoid.lift f r :=
  forall_rewriteStep_apply_eq_iff R (FreeMonoid.lift f)

/-- `FreeMonoid.lift f` preserves `RewritesTo R` iff it preserves `R`. -/
theorem forall_rewritesTo_lift_eq_iff (R : FreeMonoid α → FreeMonoid α → Prop) (f : α → M) :
    (∀ u v, RewritesTo R u v → FreeMonoid.lift f u = FreeMonoid.lift f v) ↔
      ∀ l r, R l r → FreeMonoid.lift f l = FreeMonoid.lift f r :=
  forall_rewritesTo_apply_eq_iff R (FreeMonoid.lift f)

/-- `FreeMonoid.lift f` preserves `ThueEquiv R` iff it preserves `R`. -/
theorem forall_thueEquiv_lift_eq_iff (R : FreeMonoid α → FreeMonoid α → Prop) (f : α → M) :
    (∀ u v, ThueEquiv R u v → FreeMonoid.lift f u = FreeMonoid.lift f v) ↔
      ∀ l r, R l r → FreeMonoid.lift f l = FreeMonoid.lift f r :=
  forall_thueEquiv_apply_eq_iff R (FreeMonoid.lift f)
end ThueCongruence

section Termination
variable {α : Type u}

/-- Compatible two-sided relations strictly decrease along `RewriteStep R`. -/
theorem lt_of_rewriteStep {ltRel R : FreeMonoid α → FreeMonoid α → Prop}
    (hcomp : ∀ p q x y : FreeMonoid α, ltRel x y → ltRel (p * x * q) (p * y * q))
    (hord : IsOrderCompatible ltRel R) {u v : FreeMonoid α} (h : RewriteStep R u v) :
    ltRel v u := by rcases h with ⟨p, q, l, r, hlr, rfl, rfl⟩; exact hcomp p q r l (hord hlr)

/-- **Termination from compatible well-founded relations**. -/
theorem isTerminatingSystem_of_isOrderCompatible {ltRel R : FreeMonoid α → FreeMonoid α → Prop}
    (hwf : IsTwoSidedCompatibleWF ltRel) (hord : IsOrderCompatible ltRel R) :
    IsTerminatingSystem R := Subrelation.wf (fun {_ _} h ↦ lt_of_rewriteStep hwf.2 hord h) hwf.1

/-- If `ltRel` is well-founded and `R` is `ltRel`-compatible, no rule of `R` has identical sides. -/
theorem not_rule_self_of_isOrderCompatible {ltRel R : FreeMonoid α → FreeMonoid α → Prop}
    (hwf : WellFounded ltRel) (hord : IsOrderCompatible ltRel R) (w : FreeMonoid α) : ¬ R w w :=
  fun hww ↦ (WellFounded.irrefl hwf).irrefl w (hord hww)

/-- Under a compatible reduction order, no word rewrites to itself in one or more steps. -/
theorem not_transGen_rewriteStep_self {ltRel R : FreeMonoid α → FreeMonoid α → Prop}
    (hred : IsReductionOrder ltRel) (hord : IsOrderCompatible ltRel R) (w : FreeMonoid α) :
    ¬ Relation.TransGen (RewriteStep R) w w := by
  have htr : ∀ {u v : FreeMonoid α}, Relation.TransGen (RewriteStep R) u v → ltRel v u := by
    intro u v huv; induction huv with
    | single hs => exact lt_of_rewriteStep hred.2.2 hord hs
    | tail _ hs ih => exact hred.1.toIsTrans.trans _ _ _ (lt_of_rewriteStep hred.2.2 hord hs) ih
  exact fun hww ↦ hred.1.toIrrefl.irrefl w (htr hww)

/-- In a length-reducing system, every single-step rewrite strictly decreases word length. -/
theorem IsLengthReducing.length_lt_of_rewriteStep {R : FreeMonoid α → FreeMonoid α → Prop}
    (hlen : IsLengthReducing R) {u v : FreeMonoid α} (h : RewriteStep R u v) :
    v.toList.length < u.toList.length := by
  rcases h with ⟨p, q, l, r, hlr, rfl, rfl⟩
  have hrl := hlen hlr; simp only [toList_mul, List.length_append]; omega

/-- In a length-reducing system, multi-step derivations do not increase word length. -/
theorem IsLengthReducing.length_le_of_rewritesTo {R : FreeMonoid α → FreeMonoid α → Prop}
    (hlen : IsLengthReducing R) {u v : FreeMonoid α} (h : RewritesTo R u v) :
    v.toList.length ≤ u.toList.length := by
  induction h with | refl => exact le_rfl | tail _ hs ih =>
    exact (hlen.length_lt_of_rewriteStep hs).le.trans ih

/-- Every length-reducing string rewriting system is terminating. -/
theorem IsLengthReducing.isTerminatingSystem {R : FreeMonoid α → FreeMonoid α → Prop}
    (hlen : IsLengthReducing R) : IsTerminatingSystem R :=
  Subrelation.wf (fun {_ _} h ↦ hlen.length_lt_of_rewriteStep h)
    (InvImage.wf (fun w : FreeMonoid α ↦ w.toList.length) wellFounded_lt)

/-- In a length-reducing string rewriting system, the empty word `1` is irreducible. -/
theorem IsLengthReducing.isRewriteIrreducible_one {R : FreeMonoid α → FreeMonoid α → Prop}
    (hlen : IsLengthReducing R) : IsRewriteIrreducible R 1 :=
  isRewriteIrreducible_one_iff.mpr fun _ h1r ↦ Nat.not_lt_zero _ (hlen h1r)

/-- The shortlex strict order `u <_{\mathrm{sl}} v` on `FreeMonoid α`. -/
@[expose] def ShortlexLT [LT α] (u v : FreeMonoid α) : Prop :=
  List.Shortlex (· < ·) u.toList v.toList

/-- Definitional unfolding of `PaperLib.FreeMonoid.ShortlexLT`. -/
theorem shortlexLT_def [LT α] (u v : FreeMonoid α) :
    ShortlexLT u v = List.Shortlex (· < ·) u.toList v.toList := rfl

/-- Characterization of `PaperLib.FreeMonoid.ShortlexLT` via `List.Shortlex`. -/
@[simp, grind =] theorem shortlexLT_iff [LT α] {u v : FreeMonoid α} :
    ShortlexLT u v ↔ List.Shortlex (· < ·) u.toList v.toList := Iff.rfl

private lemma list_lex_irrefl {r : α → α → Prop} (hirr : ∀ a, ¬ r a a) :
    ∀ l : List α, ¬ List.Lex r l l
  | [], h => by cases h
  | _ :: _, .rel h => hirr _ h
  | _ :: tl, .cons h => list_lex_irrefl hirr tl h

private lemma list_lex_trans {r : α → α → Prop} (htr : ∀ ⦃a b c⦄, r a b → r b c → r a c) :
    ∀ {l₁ l₂ l₃ : List α}, List.Lex r l₁ l₂ → List.Lex r l₂ l₃ → List.Lex r l₁ l₃
  | _, _, _ :: _, .nil, _ => .nil
  | _, _, _, .rel h₁, .rel h₂ => .rel (htr h₁ h₂)
  | _, _, _, .rel h₁, .cons _ => .rel h₁
  | _, _, _, .cons _, .rel h₂ => .rel h₂
  | _, _, _, .cons h₁, .cons h₂ => .cons (list_lex_trans htr h₁ h₂)

private lemma list_lex_append_right_of_length_eq {r : α → α → Prop} :
    ∀ {s₁ s₂ : List α} (t : List α),
      s₁.length = s₂.length → List.Lex r s₁ s₂ → List.Lex r (s₁ ++ t) (s₂ ++ t)
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, _, _, .rel h => .rel h
  | _ :: _, _ :: _, t, hlen, .cons h =>
    .cons (list_lex_append_right_of_length_eq t (Nat.succ.inj hlen) h)

/-- Two-sided multiplication compatibility of `PaperLib.FreeMonoid.ShortlexLT` over
`[Preorder α]`. -/
theorem ShortlexLT.mul_context [Preorder α] (p q : FreeMonoid α) {x y : FreeMonoid α}
    (h : ShortlexLT x y) : ShortlexLT (p * x * q) (p * y * q) := by
  have hleft : List.Shortlex (· < ·) (p * x).toList (p * y).toList := by
    simpa only [toList_mul] using List.Shortlex.append_left h p.toList
  rw [shortlexLT_iff]
  change List.Shortlex (· < ·) ((p * x).toList ++ q.toList) ((p * y).toList ++ q.toList)
  rcases List.shortlex_def.mp hleft with hlt | ⟨heq, hlex⟩
  · exact List.Shortlex.of_length_lt (by
      simpa only [List.length_append] using Nat.add_lt_add_right hlt q.toList.length)
  · exact List.Shortlex.of_lex (by rw [List.length_append, List.length_append, heq])
      (list_lex_append_right_of_length_eq q.toList heq hlex)

/-- `IsStrictOrder` instance for `PaperLib.FreeMonoid.ShortlexLT` over `[Preorder α]`. -/
instance instIsStrictOrderShortlexLT [Preorder α] :
    IsStrictOrder (FreeMonoid α) ShortlexLT where
  irrefl u hu := (List.shortlex_def.mp hu).elim (lt_irrefl _) (fun h ↦
    list_lex_irrefl lt_irrefl u.toList h.2)
  trans u v w huv hvw := by
    rw [shortlexLT_iff, List.shortlex_def] at huv hvw ⊢
    rcases huv with hlt₁ | ⟨heq₁, hlex₁⟩ <;> rcases hvw with hlt₂ | ⟨heq₂, hlex₂⟩
    exacts [Or.inl (hlt₁.trans hlt₂), Or.inl (heq₂ ▸ hlt₁), Or.inl (heq₁.symm ▸ hlt₂),
      Or.inr ⟨heq₁.trans heq₂,
        list_lex_trans (r := (· < ·)) (fun _ _ _ h₁ h₂ ↦ lt_trans h₁ h₂) hlex₁ hlex₂⟩]

/-- `ShortlexLT` is a two-sided compatible WF relation over `[LinearOrder α] [WellFoundedLT α]`. -/
theorem isTwoSidedCompatibleWF_shortlexLT [LinearOrder α] [WellFoundedLT α] :
    IsTwoSidedCompatibleWF (ShortlexLT (α := α)) :=
  ⟨InvImage.wf FreeMonoid.toList (List.Shortlex.wf wellFounded_lt),
    fun p q _ _ h ↦ ShortlexLT.mul_context p q h⟩

/-- `ShortlexLT` is a reduction order over `[LinearOrder α] [WellFoundedLT α]`. -/
theorem isReductionOrder_shortlexLT [LinearOrder α] [WellFoundedLT α] :
    IsReductionOrder (ShortlexLT (α := α)) := ⟨inferInstance, isTwoSidedCompatibleWF_shortlexLT⟩

/-- `ShortlexLT`-compatible systems strictly decrease along `RewriteStep R`. -/
theorem shortlexLT_of_rewriteStep [LinearOrder α] {R : FreeMonoid α → FreeMonoid α → Prop}
    (hord : IsOrderCompatible ShortlexLT R) {u v : FreeMonoid α} (h : RewriteStep R u v) :
    ShortlexLT v u := lt_of_rewriteStep (fun p q _ _ ↦ ShortlexLT.mul_context p q) hord h

/-- **Shortlex termination**: `ShortlexLT`-compatible systems terminate when `[WellFoundedLT α]`. -/
theorem isTerminatingSystem_of_shortlexLT [LinearOrder α] [WellFoundedLT α]
    {R : FreeMonoid α → FreeMonoid α → Prop} (hord : IsOrderCompatible ShortlexLT R) :
    IsTerminatingSystem R :=
  isTerminatingSystem_of_isOrderCompatible isTwoSidedCompatibleWF_shortlexLT hord

/-- Direct rulewise form of shortlex termination. -/
theorem isTerminatingSystem_of_forall_shortlexLT [LinearOrder α] [WellFoundedLT α]
    {R : FreeMonoid α → FreeMonoid α → Prop}
    (hord : ∀ ⦃l r : FreeMonoid α⦄, R l r → ShortlexLT r l) : IsTerminatingSystem R :=
  isTerminatingSystem_of_shortlexLT hord
end Termination

section ConvergentNormalForms
variable {α : Type u} {R : FreeMonoid α → FreeMonoid α → Prop}

/-- Canonical `R`-irreducible normal form `nf_R(u)` for `hconv : IsConvergentSystem R`. -/
@[expose] noncomputable def IsConvergentSystem.normalForm (hconv : IsConvergentSystem R)
    (u : FreeMonoid α) : FreeMonoid α := hconv.isTerminatingSystem.normalForm u

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsConvergentSystem.normalForm`. -/
theorem IsConvergentSystem.normalForm_def (hconv : IsConvergentSystem R) (u : FreeMonoid α) :
    hconv.normalForm u = hconv.isTerminatingSystem.normalForm u := rfl

/-- Every word `u` rewrites in zero or more steps to `hconv.normalForm u`. -/
theorem IsConvergentSystem.rewritesTo_normalForm (hconv : IsConvergentSystem R)
    (u : FreeMonoid α) : RewritesTo R u (hconv.normalForm u) :=
  (hconv.isTerminatingSystem.hasNormalForm_normalForm u).1

/-- For every word `u`, `hconv.normalForm u` is `R`-irreducible. -/
theorem IsConvergentSystem.isRewriteIrreducible_normalForm (hconv : IsConvergentSystem R)
    (u : FreeMonoid α) : IsRewriteIrreducible R (hconv.normalForm u) :=
  (hconv.isTerminatingSystem.hasNormalForm_normalForm u).2

/-- Every canonical normal form belongs to `rewriteIrreducibles R`. -/
theorem IsConvergentSystem.mem_rewriteIrreducibles_normalForm (hconv : IsConvergentSystem R)
    (u : FreeMonoid α) : hconv.normalForm u ∈ rewriteIrreducibles R :=
  hconv.isRewriteIrreducible_normalForm u

/-- Uniqueness of normal forms: `u →_R^* w` and `w` irreducible imply `w = hconv.normalForm u`. -/
theorem IsConvergentSystem.eq_normalForm_of_rewritesTo_of_isRewriteIrreducible
    (hconv : IsConvergentSystem R) {u w : FreeMonoid α} (huw : RewritesTo R u w)
    (hw : IsRewriteIrreducible R w) : w = hconv.normalForm u :=
  Relation.normalForm_unique_of_isConfluent hconv.isConfluentSystem ⟨huw, hw⟩
    (hconv.isTerminatingSystem.hasNormalForm_normalForm u)

/-- A word `w` is fixed by `hconv.normalForm` if and only if `w` is `R`-irreducible. -/
theorem IsConvergentSystem.normalForm_eq_self_iff (hconv : IsConvergentSystem R)
    {w : FreeMonoid α} : hconv.normalForm w = w ↔ IsRewriteIrreducible R w :=
  ⟨fun h ↦ h ▸ hconv.isRewriteIrreducible_normalForm w,
    fun hw ↦ (hconv.eq_normalForm_of_rewritesTo_of_isRewriteIrreducible (.refl w) hw).symm⟩

/-- Every `R`-irreducible word is fixed by `hconv.normalForm`. -/
theorem IsConvergentSystem.normalForm_eq_self_of_isRewriteIrreducible
    (hconv : IsConvergentSystem R) {w : FreeMonoid α} (hw : IsRewriteIrreducible R w) :
    hconv.normalForm w = w := hconv.normalForm_eq_self_iff.mpr hw

/-- Idempotence of `hconv.normalForm`. -/
@[simp, grind =] theorem IsConvergentSystem.normalForm_idem (hconv : IsConvergentSystem R)
    (u : FreeMonoid α) : hconv.normalForm (hconv.normalForm u) = hconv.normalForm u :=
  hconv.normalForm_eq_self_of_isRewriteIrreducible (hconv.isRewriteIrreducible_normalForm u)

/-- Thue equivalence coincides with normal-form equality under convergence. -/
theorem IsConvergentSystem.thueEquiv_iff_normalForm_eq (hconv : IsConvergentSystem R)
    {u v : FreeMonoid α} : ThueEquiv R u v ↔ hconv.normalForm u = hconv.normalForm v :=
  hconv.isTerminatingSystem.eqvGen_iff_normalForm_eq hconv.isConfluentSystem

/-- Joinability coincides with Thue equivalence under convergence. -/
theorem IsConvergentSystem.rewriteJoinable_iff_thueEquiv (hconv : IsConvergentSystem R)
    {u v : FreeMonoid α} : RewriteJoinable R u v ↔ ThueEquiv R u v :=
  hconv.isConfluentSystem.joinable_iff_eqvGen

/-- Joinability coincides with normal-form equality under convergence. -/
theorem IsConvergentSystem.rewriteJoinable_iff_normalForm_eq (hconv : IsConvergentSystem R)
    {u v : FreeMonoid α} : RewriteJoinable R u v ↔ hconv.normalForm u = hconv.normalForm v :=
  hconv.rewriteJoinable_iff_thueEquiv.trans hconv.thueEquiv_iff_normalForm_eq

/-- Equality in `PresentedMonoid R` coincides with joinability in a convergent system. -/
theorem IsConvergentSystem.presentedMonoid_mk_eq_iff_rewriteJoinable (hconv : IsConvergentSystem R)
    {u v : FreeMonoid α} :
    PresentedMonoid.mk R u = PresentedMonoid.mk R v ↔ RewriteJoinable R u v :=
  presentedMonoid_mk_eq_iff_thueEquiv.trans hconv.rewriteJoinable_iff_thueEquiv.symm

/-- Equality in `PresentedMonoid R` coincides with normal-form equality in a convergent system. -/
theorem IsConvergentSystem.presentedMonoid_mk_eq_iff_normalForm_eq (hconv : IsConvergentSystem R)
    {u v : FreeMonoid α} :
    PresentedMonoid.mk R u = PresentedMonoid.mk R v ↔ hconv.normalForm u = hconv.normalForm v :=
  presentedMonoid_mk_eq_iff_thueEquiv.trans hconv.thueEquiv_iff_normalForm_eq

/-- Single-step rewriting preserves canonical normal forms. -/
theorem IsConvergentSystem.normalForm_eq_of_rewriteStep (hconv : IsConvergentSystem R)
    {u v : FreeMonoid α} (h : RewriteStep R u v) : hconv.normalForm u = hconv.normalForm v :=
  hconv.thueEquiv_iff_normalForm_eq.mp (.of_rewriteStep h)

/-- Multi-step derivation preserves canonical normal forms. -/
theorem IsConvergentSystem.normalForm_eq_of_rewritesTo (hconv : IsConvergentSystem R)
    {u v : FreeMonoid α} (h : RewritesTo R u v) : hconv.normalForm u = hconv.normalForm v :=
  hconv.thueEquiv_iff_normalForm_eq.mp (.of_rewritesTo h)

/-- **Normal-form solution of the word problem (`List.TFAE`)**. -/
theorem IsConvergentSystem.word_problem_tfae (hconv : IsConvergentSystem R) (u v : FreeMonoid α) :
    List.TFAE [PresentedMonoid.mk R u = PresentedMonoid.mk R v, ThueEquiv R u v,
      RewriteJoinable R u v, hconv.normalForm u = hconv.normalForm v] := by
  tfae_have 1 ↔ 2 := presentedMonoid_mk_eq_iff_thueEquiv
  tfae_have 2 ↔ 3 := hconv.rewriteJoinable_iff_thueEquiv.symm
  tfae_have 2 ↔ 4 := hconv.thueEquiv_iff_normalForm_eq; tfae_finish

/-- Left multiplicative absorption of `hconv.normalForm`. -/
@[simp, grind =] theorem IsConvergentSystem.normalForm_mul_left (hconv : IsConvergentSystem R)
    (u v : FreeMonoid α) : hconv.normalForm (hconv.normalForm u * v) = hconv.normalForm (u * v) :=
  (hconv.normalForm_eq_of_rewritesTo ((hconv.rewritesTo_normalForm u).mul_right v)).symm

/-- Right multiplicative absorption of `hconv.normalForm`. -/
@[simp, grind =] theorem IsConvergentSystem.normalForm_mul_right (hconv : IsConvergentSystem R)
    (u v : FreeMonoid α) : hconv.normalForm (u * hconv.normalForm v) = hconv.normalForm (u * v) :=
  (hconv.normalForm_eq_of_rewritesTo ((hconv.rewritesTo_normalForm v).mul_left u)).symm

/-- Two-sided multiplicative absorption of `hconv.normalForm`. -/
@[grind =] theorem IsConvergentSystem.normalForm_mul_normalForm (hconv : IsConvergentSystem R)
    (u v : FreeMonoid α) :
    hconv.normalForm (hconv.normalForm u * hconv.normalForm v) = hconv.normalForm (u * v) := by
  rw [hconv.normalForm_mul_left, hconv.normalForm_mul_right]

/-- **Normal-form transversal bijection** `↥(rewriteIrreducibles R) ≃ PresentedMonoid R`. -/
@[expose] noncomputable def IsConvergentSystem.irreducibleEquivPresentedMonoid
    (hconv : IsConvergentSystem R) : ↥(rewriteIrreducibles R) ≃ PresentedMonoid R where
  toFun w := PresentedMonoid.mk R w.val
  invFun := Quotient.lift
    (fun u ↦ (⟨hconv.normalForm u, hconv.mem_rewriteIrreducibles_normalForm u⟩ :
      ↥(rewriteIrreducibles R)))
    (fun _ _ huv ↦ Subtype.ext
      (hconv.thueEquiv_iff_normalForm_eq.mp (thueEquiv_iff_conGen.mpr huv)))
  left_inv w := Subtype.ext (hconv.normalForm_eq_self_of_isRewriteIrreducible w.property)
  right_inv q := PresentedMonoid.inductionOn q fun u ↦
    (presentedMonoid_mk_eq_of_rewritesTo (hconv.rewritesTo_normalForm u)).symm

/-- Definitional unfolding of
`PaperLib.FreeMonoid.IsConvergentSystem.irreducibleEquivPresentedMonoid`. -/
theorem IsConvergentSystem.irreducibleEquivPresentedMonoid_def (hconv : IsConvergentSystem R) :
    (hconv.irreducibleEquivPresentedMonoid : ↥(rewriteIrreducibles R) → PresentedMonoid R) =
      fun w ↦ PresentedMonoid.mk R w.val := rfl

/-- Evaluating `PaperLib.FreeMonoid.IsConvergentSystem.irreducibleEquivPresentedMonoid` on an
irreducible word `w`. -/
@[simp, grind =] theorem IsConvergentSystem.irreducibleEquivPresentedMonoid_apply
    (hconv : IsConvergentSystem R) (w : ↥(rewriteIrreducibles R)) :
    hconv.irreducibleEquivPresentedMonoid w = PresentedMonoid.mk R w.val := rfl

/-- Evaluating the inverse of
`PaperLib.FreeMonoid.IsConvergentSystem.irreducibleEquivPresentedMonoid` on `PresentedMonoid.mk R u`
yields the normal form of `u`. -/
@[simp, grind =] theorem IsConvergentSystem.irreducibleEquivPresentedMonoid_symm_apply_mk
    (hconv : IsConvergentSystem R) (u : FreeMonoid α) :
    hconv.irreducibleEquivPresentedMonoid.symm (PresentedMonoid.mk R u) =
      ⟨hconv.normalForm u, hconv.mem_rewriteIrreducibles_normalForm u⟩ := rfl

/-- Carrier of `R`-irreducible normal-form words for transported monoid multiplication. -/
@[expose] def NormalFormMonoid (R : FreeMonoid α → FreeMonoid α → Prop) : Type u :=
  ↥(rewriteIrreducibles R)

/-- Underlying irreducible word in `FreeMonoid α` of `w : NormalFormMonoid R`. -/
@[expose] def NormalFormMonoid.val (w : NormalFormMonoid R) : FreeMonoid α := Subtype.val w

/-- Definitional unfolding of `PaperLib.FreeMonoid.NormalFormMonoid.val`. -/
theorem NormalFormMonoid.val_def (w : NormalFormMonoid R) : w.val = Subtype.val w := rfl

/-- Every element of `NormalFormMonoid R` has `R`-irreducible underlying word. -/
theorem NormalFormMonoid.isRewriteIrreducible (w : NormalFormMonoid R) :
    IsRewriteIrreducible R w.val := w.property

/-- Extensionality for `PaperLib.FreeMonoid.NormalFormMonoid` via underlying words. -/
@[ext] theorem NormalFormMonoid.ext {w₁ w₂ : NormalFormMonoid R} (h : w₁.val = w₂.val) : w₁ = w₂ :=
  Subtype.ext h

/-- Constructor packaging `w : FreeMonoid α` and `IsRewriteIrreducible R w`. -/
@[expose] def NormalFormMonoid.mk (w : FreeMonoid α) (hw : IsRewriteIrreducible R w) :
    NormalFormMonoid R := ⟨w, hw⟩

/-- Underlying word of `PaperLib.FreeMonoid.NormalFormMonoid.mk w hw` is `w`. -/
@[simp, grind =] theorem NormalFormMonoid.val_mk (w : FreeMonoid α)
    (hw : IsRewriteIrreducible R w) : (NormalFormMonoid.mk w hw).val = w := rfl

/-- Transported monoid structure `(Irr(R), ⋆_R, nf_R(1))` on `NormalFormMonoid R`. -/
@[expose, instance_reducible] noncomputable def IsConvergentSystem.instMonoidNormalFormMonoid
    (hconv : IsConvergentSystem R) : Monoid (NormalFormMonoid R) where
  one := NormalFormMonoid.mk (hconv.normalForm 1) (hconv.isRewriteIrreducible_normalForm 1)
  mul w₁ w₂ := NormalFormMonoid.mk (hconv.normalForm (w₁.val * w₂.val))
    (hconv.isRewriteIrreducible_normalForm (w₁.val * w₂.val))
  mul_assoc w₁ w₂ w₃ := NormalFormMonoid.ext <| by
    change hconv.normalForm (hconv.normalForm (w₁.val * w₂.val) * w₃.val) =
      hconv.normalForm (w₁.val * hconv.normalForm (w₂.val * w₃.val))
    rw [hconv.normalForm_mul_left, hconv.normalForm_mul_right, mul_assoc]
  one_mul w := NormalFormMonoid.ext <| by
    change hconv.normalForm (hconv.normalForm 1 * w.val) = w.val
    rw [hconv.normalForm_mul_left, one_mul,
      hconv.normalForm_eq_self_of_isRewriteIrreducible w.isRewriteIrreducible]
  mul_one w := NormalFormMonoid.ext <| by
    change hconv.normalForm (w.val * hconv.normalForm 1) = w.val
    rw [hconv.normalForm_mul_right, mul_one,
      hconv.normalForm_eq_self_of_isRewriteIrreducible w.isRewriteIrreducible]

/-- Underlying word of the identity element `1` in `NormalFormMonoid R`. -/
@[simp, grind =] theorem IsConvergentSystem.val_one_normalFormMonoid
    (hconv : IsConvergentSystem R) :
    (@One.one (NormalFormMonoid R) hconv.instMonoidNormalFormMonoid.toOne).val =
      hconv.normalForm 1 := rfl

/-- Underlying word of a product `w₁ * w₂` in `NormalFormMonoid R`. -/
@[simp, grind =] theorem IsConvergentSystem.val_mul_normalFormMonoid (hconv : IsConvergentSystem R)
    (w₁ w₂ : NormalFormMonoid R) :
    (@HMul.hMul _ _ _ (@instHMul _ hconv.instMonoidNormalFormMonoid.toMul) w₁ w₂).val =
      hconv.normalForm (w₁.val * w₂.val) := rfl

/-- **Transported normal-form monoid isomorphism** `NormalFormMonoid R ≃* PresentedMonoid R`. -/
@[expose] noncomputable def IsConvergentSystem.normalFormMulEquiv (hconv : IsConvergentSystem R) :
    @MulEquiv (NormalFormMonoid R) (PresentedMonoid R)
      hconv.instMonoidNormalFormMonoid.toMul MulOneClass.toMul :=
  let _ : Monoid (NormalFormMonoid R) := hconv.instMonoidNormalFormMonoid
  { hconv.irreducibleEquivPresentedMonoid with
    map_mul' := fun w₁ w₂ ↦ ((presentedMonoid_mk_eq_of_rewritesTo
      (hconv.rewritesTo_normalForm (w₁.val * w₂.val))).symm).trans (map_mul _ _ _) }

/-- Evaluating `PaperLib.FreeMonoid.IsConvergentSystem.normalFormMulEquiv` on
`w : NormalFormMonoid R`. -/
@[simp, grind =] theorem IsConvergentSystem.normalFormMulEquiv_apply (hconv : IsConvergentSystem R)
    (w : NormalFormMonoid R) :
    IsConvergentSystem.normalFormMulEquiv hconv w = PresentedMonoid.mk R w.val := rfl

/-- Evaluating the inverse of `PaperLib.FreeMonoid.IsConvergentSystem.normalFormMulEquiv` on
`PresentedMonoid.mk R u`. -/
@[simp, grind =] theorem IsConvergentSystem.normalFormMulEquiv_symm_apply_mk
    (hconv : IsConvergentSystem R) (u : FreeMonoid α) :
    (@MulEquiv.symm (NormalFormMonoid R) (PresentedMonoid R)
      hconv.instMonoidNormalFormMonoid.toMul MulOneClass.toMul
      (IsConvergentSystem.normalFormMulEquiv hconv)) (PresentedMonoid.mk R u) =
      NormalFormMonoid.mk (hconv.normalForm u) (hconv.isRewriteIrreducible_normalForm u) := rfl
end ConvergentNormalForms

section Witnesses
variable {α : Type u}

/-- Single-rule idempotent erasing system `{(a², a)}` on `FreeMonoid α` for a letter `a : α`. -/
@[expose] def eraseSqRule (a : α) (l r : FreeMonoid α) : Prop := l = of a * of a ∧ r = of a

/-- Definitional unfolding of `PaperLib.FreeMonoid.eraseSqRule`. -/
theorem eraseSqRule_def (a : α) (l r : FreeMonoid α) :
    eraseSqRule a l r = (l = of a * of a ∧ r = of a) := rfl

/-- Characterization of `PaperLib.FreeMonoid.eraseSqRule`. -/
@[simp, grind =] theorem eraseSqRule_iff {a : α} {l r : FreeMonoid α} :
    eraseSqRule a l r ↔ l = of a * of a ∧ r = of a := Iff.rfl

/-- The erasing rule `eraseSqRule a` is length-reducing (`1 < 2`). -/
theorem isLengthReducing_eraseSqRule (a : α) : IsLengthReducing (eraseSqRule a) := by
  rintro _ _ ⟨rfl, rfl⟩; simp

private lemma append_eq_append_split {x₁ y₁ x₂ y₂ : List α} (h : x₁ ++ y₁ = x₂ ++ y₂)
    (hle : x₁.length ≤ x₂.length) : ∃ m : List α, x₂ = x₁ ++ m ∧ y₁ = m ++ y₂ := by
  induction x₁ generalizing x₂ with
  | nil => exact ⟨x₂, rfl, by simpa using h⟩
  | cons b bs ih =>
    cases x₂ with
    | nil => simp at hle
    | cons c cs =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 (Nat.le_of_succ_le_succ hle) with ⟨m, rfl, rfl⟩; exact ⟨m, by simp [h.1], rfl⟩

private lemma local_join_eraseSqRule_le (a : α) {p₁ q₁ p₂ q₂ : FreeMonoid α}
    (hw : p₁ * (of a * of a) * q₁ = p₂ * (of a * of a) * q₂)
    (hle : p₁.toList.length ≤ p₂.toList.length) :
    RewriteJoinable (eraseSqRule a) (p₁ * of a * q₁) (p₂ * of a * q₂) := by
  have hlist : p₁.toList ++ (a :: a :: q₁.toList) = p₂.toList ++ (a :: a :: q₂.toList) := by
    simpa only [toList_mul, toList_of, List.cons_append, List.nil_append, List.append_assoc] using
      congr_arg FreeMonoid.toList hw
  rcases append_eq_append_split hlist hle with ⟨m, hm₁, hm₂⟩; cases m with
  | nil =>
    obtain rfl : p₁ = p₂ := FreeMonoid.ext (by simpa using hm₁.symm)
    obtain rfl : q₁ = q₂ := FreeMonoid.ext (by simpa using hm₂); exact .refl _
  | cons c cs =>
    cases cs with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hm₂
      rcases hm₂ with ⟨rfl, hq₁⟩
      have hp₂ : p₂ = p₁ * of a := FreeMonoid.ext (by simpa [toList_mul, toList_of] using hm₁)
      have hq : q₁ = of a * q₂ := FreeMonoid.ext (by simpa [toList_mul, toList_of] using hq₁)
      rw [hp₂, hq]; simp only [mul_assoc]; exact .refl _
    | cons d ds =>
      simp only [List.cons_append, List.cons.injEq] at hm₂; rcases hm₂ with ⟨rfl, rfl, hq₁⟩
      have hp₂ : p₂ = p₁ * (of a * of a) * ofList ds := FreeMonoid.ext (by
        simpa only [toList_mul, toList_of, toList_ofList, List.cons_append, List.nil_append,
          List.append_assoc] using hm₁)
      have hq : q₁ = ofList ds * (of a * of a) * q₂ := FreeMonoid.ext (by
        simpa only [toList_mul, toList_of, toList_ofList, List.cons_append, List.nil_append,
          List.append_assoc] using hq₁)
      exact ⟨p₁ * of a * ofList ds * of a * q₂,
        .single ⟨p₁ * of a * ofList ds, q₂, of a * of a, of a, ⟨rfl, rfl⟩,
          by simp only [hq, mul_assoc], by simp only [mul_assoc]⟩,
        .single ⟨p₁, ofList ds * of a * q₂, of a * of a, of a, ⟨rfl, rfl⟩,
          by simp only [hp₂, mul_assoc], by simp only [mul_assoc]⟩⟩

/-- The erasing system `eraseSqRule a` is locally confluent on `FreeMonoid α`. -/
theorem isLocallyConfluentSystem_eraseSqRule (a : α) :
    IsLocallyConfluentSystem (eraseSqRule a) := by
  rintro u v₁ v₂ ⟨p₁, q₁, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ ⟨p₂, q₂, _, _, ⟨rfl, rfl⟩, hw, rfl⟩
  rcases le_total p₁.toList.length p₂.toList.length with hle | hle
  · exact local_join_eraseSqRule_le a hw hle
  · exact (local_join_eraseSqRule_le a hw.symm hle).symm

/-- **Positive convergence witness**: `eraseSqRule a` is convergent on `FreeMonoid α`. -/
theorem isConvergentSystem_eraseSqRule (a : α) : IsConvergentSystem (eraseSqRule a) :=
  .of_isLocallyConfluentSystem (isLengthReducing_eraseSqRule a).isTerminatingSystem
    (isLocallyConfluentSystem_eraseSqRule a)

/-- Characterization of `eraseSqRule a`-irreducible words as words avoiding `of a * of a`. -/
theorem isRewriteIrreducible_eraseSqRule_iff (a : α) (w : FreeMonoid α) :
    IsRewriteIrreducible (eraseSqRule a) w ↔ ∀ p q : FreeMonoid α, w ≠ p * (of a * of a) * q := by
  rw [isRewriteIrreducible_iff_forall_ne_mul]
  exact ⟨fun h p q ↦ h p q (of a * of a) (of a) ⟨rfl, rfl⟩, fun h p q _ _ hlr ↦ hlr.1 ▸ h p q⟩

/-- Positive irreducibility witness: `of a` is `eraseSqRule a`-irreducible. -/
theorem isRewriteIrreducible_eraseSqRule_of (a : α) :
    IsRewriteIrreducible (eraseSqRule a) (of a) := by
  rw [isRewriteIrreducible_eraseSqRule_iff]; intro p q h
  have hlen := congr_arg (fun w : FreeMonoid α ↦ w.toList.length) h
  simp only [toList_of, List.length_singleton, toList_mul, List.length_append] at hlen; omega

/-- Negative irreducibility witness: `of a * of a` is not `eraseSqRule a`-irreducible. -/
theorem not_isRewriteIrreducible_eraseSqRule_sq (a : α) :
    ¬ IsRewriteIrreducible (eraseSqRule a) (of a * of a) := fun h ↦ h (of a) (.of_rule ⟨rfl, rfl⟩)

/-- Symmetric idempotent self-loop rule `{(a, a)}` on `FreeMonoid α` for a letter `a : α`. -/
@[expose] def loopRule (a : α) (l r : FreeMonoid α) : Prop := l = of a ∧ r = of a

/-- Definitional unfolding of `PaperLib.FreeMonoid.loopRule`. -/
theorem loopRule_def (a : α) (l r : FreeMonoid α) : loopRule a l r = (l = of a ∧ r = of a) := rfl

/-- Characterization of `PaperLib.FreeMonoid.loopRule`. -/
@[simp, grind =] theorem loopRule_iff {a : α} {l r : FreeMonoid α} :
    loopRule a l r ↔ l = of a ∧ r = of a := Iff.rfl

private lemma eq_of_rewritesTo_loopRule (a : α) {u v : FreeMonoid α}
    (h : RewritesTo (loopRule a) u v) : u = v := by induction h with
  | refl => rfl
  | tail _ hs ih => rcases hs with ⟨p, q, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ih

/-- **Confluence witness without termination**: `loopRule a` is confluent on `FreeMonoid α`. -/
theorem isConfluentSystem_loopRule (a : α) : IsConfluentSystem (loopRule a) := by
  intro u v w huv huw
  rw [← eq_of_rewritesTo_loopRule a huv, ← eq_of_rewritesTo_loopRule a huw]
  exact RewriteJoinable.refl u

/-- **Negative termination witness**: `loopRule a` is not terminating on `FreeMonoid α`. -/
theorem not_isTerminatingSystem_loopRule (a : α) : ¬ IsTerminatingSystem (loopRule a) :=
  fun hterm ↦ (WellFounded.irrefl hterm).irrefl (of a) (.of_rule ⟨rfl, rfl⟩)

/-- Separation witness: `loopRule a` is confluent but not convergent. -/
theorem not_isConvergentSystem_loopRule (a : α) : ¬ IsConvergentSystem (loopRule a) :=
  fun h ↦ not_isTerminatingSystem_loopRule a h.isTerminatingSystem

/-- Concrete `[Nontrivial]` witness: `PresentedMonoid (eraseSqRule true)` is nontrivial. -/
theorem nontrivial_presentedMonoid_eraseSqRule_bool :
    Nontrivial (PresentedMonoid (eraseSqRule true)) := by
  refine ⟨PresentedMonoid.mk (eraseSqRule true) 1,
    PresentedMonoid.mk (eraseSqRule true) (of true), fun heq ↦ ?_⟩
  have hnf := ((isConvergentSystem_eraseSqRule true).presentedMonoid_mk_eq_iff_normalForm_eq).mp heq
  rw [(isConvergentSystem_eraseSqRule true).normalForm_eq_self_of_isRewriteIrreducible
      (isLengthReducing_eraseSqRule true).isRewriteIrreducible_one,
    (isConvergentSystem_eraseSqRule true).normalForm_eq_self_of_isRewriteIrreducible
      (isRewriteIrreducible_eraseSqRule_of true)] at hnf
  exact one_ne_of true hnf
end Witnesses

end PaperLib.FreeMonoid
