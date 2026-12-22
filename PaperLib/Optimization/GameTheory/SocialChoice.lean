module

public import PaperLib.Optimization.GameTheory.SymmetricGame
public import PaperLib.Order.Extension.PreferenceContour
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Finite Social Choice, Condorcet Consistency, Scoring Rules, and Maskin Monotonicity

This module develops foundational structures and predicates of finite social choice theory on top
of `Order.IsPreferenceRel` and `GameTheory.permuteProfile`, under standard Lean axioms:

- **Weak-order preferences and profiles**: `GameTheory.WeakOrderPref A` bundles complete,
  transitive binary preference relations `rel : A → A → Prop` (`w x y` meaning `x` is weakly
  preferred to `y`), equipped with strict preference `WeakOrderPref.Strict`, indifference
  `WeakOrderPref.Indiff`, linearity `WeakOrderPref.IsLinear`, maximal-element sets
  `WeakOrderPref.topSet` (nonempty on finite nonempty subsets), alternative relabeling
  `WeakOrderPref.relabel` / `GameTheory.relabelProfile`, and voter permutation via
  `GameTheory.permuteProfile`.
- **Social decision rules**: `GameTheory.SocialDecisionRule N A` (nonempty-subset-valued maps on
  unrestricted profiles `N → WeakOrderPref A`) and `GameTheory.RestrictedSDR D` (on a profile
  domain `D : Set (N → WeakOrderPref A)`), together with neutrality (`GameTheory.IsNeutral`) and
  anonymity (`GameTheory.IsAnonymous`).
- **Pairwise majority and Condorcet winners**: `GameTheory.strictPrefCount`,
  `GameTheory.BeatsMajority`, `GameTheory.IsCondorcetWinner`, `GameTheory.condorcetWinners`,
  `GameTheory.condorcetDomain`, `GameTheory.IsCondorcetConsistent`, and
  `GameTheory.IsCondorcetConsistentOn`, with equivariance under voter permutations and alternative
  relabelings.
- **Positional scoring rules**: `GameTheory.altRank`, `GameTheory.altRankFin`,
  `GameTheory.IsScoringVector`, `GameTheory.positionalScore`, and `GameTheory.scoringWinners`
  (nonempty on finite nonempty alternative sets).
- **Weak Pareto optimality and Maskin monotonicity**: `GameTheory.weakParetoSet`,
  `GameTheory.weakParetoSDR`, `GameTheory.IsMaskinShift`, `GameTheory.IsMaskinMonotone`, and
  `GameTheory.IsMaskinMonotoneOn`, together with the three-voter Condorcet cycle separating
  `condorcetWinners` from `weakParetoSet`.

## Main declarations

- `GameTheory.WeakOrderPref`, `GameTheory.WeakOrderPref.Strict`,
  `GameTheory.WeakOrderPref.Indiff`, `GameTheory.WeakOrderPref.IsLinear`,
  `GameTheory.WeakOrderPref.topSet`, `GameTheory.WeakOrderPref.relabel`,
  `GameTheory.relabelProfile`
- `GameTheory.SocialDecisionRule`, `GameTheory.RestrictedSDR`,
  `GameTheory.IsNeutral`, `GameTheory.IsAnonymous`
- `GameTheory.strictPrefCount`, `GameTheory.BeatsMajority`, `GameTheory.IsCondorcetWinner`,
  `GameTheory.condorcetWinners`, `GameTheory.condorcetDomain`,
  `GameTheory.IsCondorcetConsistent`, `GameTheory.IsCondorcetConsistentOn`
- `GameTheory.altRank`, `GameTheory.altRankFin`, `GameTheory.IsScoringVector`,
  `GameTheory.positionalScore`, `GameTheory.scoringWinners`
- `GameTheory.weakParetoSet`, `GameTheory.weakParetoSDR`, `GameTheory.IsMaskinShift`,
  `GameTheory.IsMaskinMonotone`, `GameTheory.IsMaskinMonotoneOn`,
  `GameTheory.condorcetCycleProfile`

## References

* Aurelien Mekuko Yonta, Matias Núñez, Issofa Moyouwou, Nicolas Gabriel Andjiga, *An axiomatic
  derivation of Condorcet-consistent social decision rules*, arXiv:2111.14417 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace GameTheory

/-! ### Weak-Order Preferences and Profile Group Actions -/

/-- A weak-order preference relation on `A`: a complete and transitive binary relation `rel` where
`rel x y` means `x` is weakly preferred to `y`. -/
@[ext]
structure WeakOrderPref (A : Type*) where
  /-- Underlying weak preference relation (`rel x y` means `x` is at least as good as `y`). -/
  rel : A → A → Prop
  /-- Completeness and transitivity of `rel`. -/
  isPreferenceRel : Order.IsPreferenceRel rel

namespace WeakOrderPref

section Basic

variable {A : Type*}

/-- Coercion of a weak-order preference to its underlying binary relation `A → A → Prop`. -/
instance instCoeFun : CoeFun (WeakOrderPref A) (fun _ ↦ A → A → Prop) where
  coe := WeakOrderPref.rel

@[simp]
theorem coe_mk (r : A → A → Prop) (hr : Order.IsPreferenceRel r) :
    ((⟨r, hr⟩ : WeakOrderPref A) : A → A → Prop) = r := by rfl

/-- Pointwise characterization of equality for `WeakOrderPref A`. -/
theorem ext_rel_iff {w₁ w₂ : WeakOrderPref A} :
    w₁ = w₂ ↔ ∀ x y : A, w₁ x y ↔ w₂ x y := by
  constructor
  · intro h x y
    rw [h]
  · intro h
    ext x y
    exact h x y

/-- Every weak-order preference is complete (`w x y ∨ w y x`). -/
theorem complete (w : WeakOrderPref A) (x y : A) : w x y ∨ w y x :=
  w.isPreferenceRel.complete x y

/-- Every weak-order preference is transitive. -/
theorem trans (w : WeakOrderPref A) {x y z : A} (hxy : w x y) (hyz : w y z) : w x z :=
  w.isPreferenceRel.trans hxy hyz

/-- Every weak-order preference is reflexive. -/
@[simp]
theorem refl (w : WeakOrderPref A) (x : A) : w x x :=
  w.isPreferenceRel.refl x

/-- Asymmetric (strict preference) component `x ≻_w y` of a weak order `w`. -/
def Strict (w : WeakOrderPref A) (x y : A) : Prop :=
  Order.StrictPart w.rel x y

theorem strict_def (w : WeakOrderPref A) (x y : A) :
    w.Strict x y = Order.StrictPart w.rel x y := by rfl

theorem strict_iff {w : WeakOrderPref A} {x y : A} :
    w.Strict x y ↔ w x y ∧ ¬ w y x :=
  Order.strictPart_iff

/-- Under completeness of `w`, `w.Strict x y` holds iff `¬ w y x`. -/
theorem strict_iff_not {w : WeakOrderPref A} {x y : A} :
    w.Strict x y ↔ ¬ w y x :=
  w.isPreferenceRel.strictPart_iff_not

/-- Negating `w.Strict x y` recovers weak preference `w y x`. -/
@[simp]
theorem not_strict_iff {w : WeakOrderPref A} {x y : A} :
    ¬ w.Strict x y ↔ w y x :=
  w.isPreferenceRel.not_strictPart_iff

@[simp]
theorem strict_irrefl (w : WeakOrderPref A) (x : A) : ¬ w.Strict x x :=
  Order.strictPart_irrefl w.rel x

theorem strict_asymm {w : WeakOrderPref A} {x y : A} (h : w.Strict x y) : ¬ w.Strict y x :=
  Order.strictPart_asymm h

theorem strict_trans {w : WeakOrderPref A} {x y z : A}
    (hxy : w.Strict x y) (hyz : w.Strict y z) : w.Strict x z :=
  w.isPreferenceRel.strictPart_trans hxy hyz

theorem strict_of_strict_of_rel {w : WeakOrderPref A} {x y z : A}
    (hxy : w.Strict x y) (hyz : w y z) : w.Strict x z :=
  w.isPreferenceRel.strictPart_of_strictPart_of_rel hxy hyz

theorem strict_of_rel_of_strict {w : WeakOrderPref A} {x y z : A}
    (hxy : w x y) (hyz : w.Strict y z) : w.Strict x z :=
  w.isPreferenceRel.strictPart_of_rel_of_strictPart hxy hyz

/-- Symmetric (indifference) component `x ∼_w y` of a weak order `w`. -/
def Indiff (w : WeakOrderPref A) (x y : A) : Prop :=
  AntisymmRel w.rel x y

theorem indiff_def (w : WeakOrderPref A) (x y : A) :
    w.Indiff x y = AntisymmRel w.rel x y := by rfl

theorem indiff_iff {w : WeakOrderPref A} {x y : A} :
    w.Indiff x y ↔ w x y ∧ w y x := by rfl

@[simp]
theorem indiff_refl (w : WeakOrderPref A) (x : A) : w.Indiff x x :=
  ⟨w.refl x, w.refl x⟩

theorem indiff_symm {w : WeakOrderPref A} {x y : A} (h : w.Indiff x y) : w.Indiff y x :=
  ⟨h.2, h.1⟩

theorem indiff_comm {w : WeakOrderPref A} {x y : A} : w.Indiff x y ↔ w.Indiff y x :=
  ⟨indiff_symm, indiff_symm⟩

theorem indiff_trans {w : WeakOrderPref A} {x y z : A}
    (hxy : w.Indiff x y) (hyz : w.Indiff y z) : w.Indiff x z :=
  ⟨w.trans hxy.1 hyz.1, w.trans hyz.2 hxy.2⟩

/-- Weak preference `w x y` decomposes into `w.Strict x y ∨ w.Indiff x y`. -/
theorem rel_iff_strict_or_indiff {w : WeakOrderPref A} {x y : A} :
    w x y ↔ w.Strict x y ∨ w.Indiff x y := by
  simp only [strict_iff, indiff_iff]
  tauto

/-- Trichotomy for any pair of alternatives `(x, y)` under a weak order `w`. -/
theorem trichotomy (w : WeakOrderPref A) (x y : A) :
    w.Strict x y ∨ w.Indiff x y ∨ w.Strict y x := by
  by_cases hxy : w x y
  · by_cases hyx : w y x
    · exact Or.inr (Or.inl ⟨hxy, hyx⟩)
    · exact Or.inl ⟨hxy, hyx⟩
  · exact Or.inr (Or.inr ⟨(w.complete x y).resolve_left hxy, hxy⟩)

/-- A weak order `w` is a linear (strict) order if distinct alternatives are never indifferent. -/
def IsLinear (w : WeakOrderPref A) : Prop :=
  ∀ x y : A, w x y → w y x → x = y

theorem isLinear_def (w : WeakOrderPref A) :
    w.IsLinear = (∀ x y : A, w x y → w y x → x = y) := by rfl

theorem isLinear_iff {w : WeakOrderPref A} :
    w.IsLinear ↔ ∀ x y : A, w x y → w y x → x = y := by rfl

/-- `w.IsLinear` is equivalent to `IsLinearOrder A w.rel`. -/
theorem isLinear_iff_isLinearOrder {w : WeakOrderPref A} :
    w.IsLinear ↔ IsLinearOrder A w.rel := by
  constructor
  · intro hlin
    have instPre : IsPreorder A w.rel := w.isPreferenceRel.isPreorder
    have instTot : Std.Total w.rel := w.isPreferenceRel.stdTotal
    have instAnti : Std.Antisymm w.rel := ⟨hlin⟩
    exact { }
  · intro h
    exact fun x y hxy hyx ↦ h.toIsPartialOrder.toAntisymm.antisymm x y hxy hyx

/-- Under a linear preference `w`, `x ≠ y` implies `w.Strict x y ∨ w.Strict y x`. -/
theorem IsLinear.strict_or_strict {w : WeakOrderPref A} (hw : w.IsLinear) {x y : A}
    (hxy : x ≠ y) : w.Strict x y ∨ w.Strict y x := by
  rcases w.trichotomy x y with h | h | h
  · exact Or.inl h
  · exact absurd (hw x y h.1 h.2) hxy
  · exact Or.inr h

/-- The set of `w`-maximal (most-preferred) alternatives within a subset `X ⊆ A`. -/
def topSet (w : WeakOrderPref A) (X : Set A) : Set A :=
  {x ∈ X | ∀ y ∈ X, w x y}

theorem topSet_def (w : WeakOrderPref A) (X : Set A) :
    w.topSet X = {x ∈ X | ∀ y ∈ X, w x y} := by rfl

@[simp]
theorem mem_topSet_iff {w : WeakOrderPref A} {X : Set A} {x : A} :
    x ∈ w.topSet X ↔ x ∈ X ∧ ∀ y ∈ X, w x y := by rfl

theorem topSet_subset (w : WeakOrderPref A) (X : Set A) : w.topSet X ⊆ X :=
  fun _ hx ↦ hx.1

/-- Every finite nonempty subset `X ⊆ A` has a nonempty set of `w`-maximal elements. -/
theorem topSet_nonempty (w : WeakOrderPref A) {X : Set A} (hfin : X.Finite)
    (hne : X.Nonempty) : (w.topSet X).Nonempty := by
  classical
  have key : ∀ S : Finset A, S.Nonempty → (w.topSet (S : Set A)).Nonempty := by
    intro S
    induction S using Finset.cons_induction with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | cons a s _ ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · exact ⟨a, by simp⟩
      · obtain ⟨m, hm⟩ := ih hsne
        simp only [mem_topSet_iff, Finset.mem_coe] at hm ⊢
        rcases w.complete a m with ham | hma
        · refine ⟨a, Finset.mem_cons.mpr (Or.inl rfl), fun y hy ↦ ?_⟩
          rcases Finset.mem_cons.mp hy with rfl | hys
          · exact w.refl y
          · exact w.trans ham (hm.2 y hys)
        · refine ⟨m, Finset.mem_cons_of_mem hm.1, fun y hy ↦ ?_⟩
          rcases Finset.mem_cons.mp hy with rfl | hys
          · exact hma
          · exact hm.2 y hys
  obtain ⟨S, rfl⟩ := hfin.exists_finset_coe
  exact key S (Finset.coe_nonempty.mp hne)

/-- Relabeling alternatives in `w` by a permutation `σ : Equiv.Perm A`, so that `σ a` is preferred
to `σ b` in `w.relabel σ` iff `a` is preferred to `b` in `w`. -/
def relabel (w : WeakOrderPref A) (σ : Equiv.Perm A) : WeakOrderPref A where
  rel a b := w (σ.symm a) (σ.symm b)
  isPreferenceRel := by
    refine Order.isPreferenceRel_iff.mpr ⟨fun a b ↦ w.complete (σ.symm a) (σ.symm b), ?_⟩
    intro a b c hab hbc
    exact w.trans hab hbc

@[simp]
theorem relabel_apply (w : WeakOrderPref A) (σ : Equiv.Perm A) (a b : A) :
    w.relabel σ a b ↔ w (σ.symm a) (σ.symm b) := by rfl

theorem relabel_apply_self (w : WeakOrderPref A) (σ : Equiv.Perm A) (a b : A) :
    w.relabel σ (σ a) (σ b) ↔ w a b := by
  simp

@[simp]
theorem strict_relabel_iff (w : WeakOrderPref A) (σ : Equiv.Perm A) (a b : A) :
    (w.relabel σ).Strict a b ↔ w.Strict (σ.symm a) (σ.symm b) := by
  simp [strict_iff]

theorem strict_relabel_self_iff (w : WeakOrderPref A) (σ : Equiv.Perm A) (a b : A) :
    (w.relabel σ).Strict (σ a) (σ b) ↔ w.Strict a b := by
  simp [strict_iff]

@[simp]
theorem indiff_relabel_iff (w : WeakOrderPref A) (σ : Equiv.Perm A) (a b : A) :
    (w.relabel σ).Indiff a b ↔ w.Indiff (σ.symm a) (σ.symm b) := by
  simp [indiff_iff]

@[simp]
theorem relabel_refl (w : WeakOrderPref A) : w.relabel (Equiv.refl A) = w := by
  ext a b
  rfl

theorem relabel_relabel (w : WeakOrderPref A) (σ τ : Equiv.Perm A) :
    (w.relabel σ).relabel τ = w.relabel (τ * σ) := by
  ext a b
  simp [Equiv.Perm.mul_def]

@[simp]
theorem relabel_symm_self (w : WeakOrderPref A) (σ : Equiv.Perm A) :
    (w.relabel σ).relabel σ.symm = w := by
  ext a b
  simp

@[simp]
theorem isLinear_relabel_iff (w : WeakOrderPref A) (σ : Equiv.Perm A) :
    (w.relabel σ).IsLinear ↔ w.IsLinear := by
  constructor
  · intro h x y hxy hyx
    apply σ.injective
    exact h (σ x) (σ y) (by simpa using hxy) (by simpa using hyx)
  · intro h x y hxy hyx
    exact σ.symm.injective (h (σ.symm x) (σ.symm y) hxy hyx)

/-- The universal indifference weak order on `A`, ranking all alternatives as tied. -/
def universalIndiff (A : Type*) : WeakOrderPref A where
  rel _ _ := True
  isPreferenceRel :=
    Order.isPreferenceRel_iff.mpr ⟨fun _ _ ↦ Or.inl trivial, fun _ _ _ _ _ ↦ trivial⟩

@[simp]
theorem universalIndiff_apply (x y : A) : universalIndiff A x y := by trivial

@[simp]
theorem not_strict_universalIndiff (x y : A) : ¬ (universalIndiff A).Strict x y := by
  simp [strict_iff]

/-- Canonical weak-order preference induced by `(· ≤ ·)` on a linearly ordered type, where smaller
elements represent higher-ranked alternatives (`ofLe x y ↔ x ≤ y`). -/
def ofLe (A : Type*) [LinearOrder A] : WeakOrderPref A where
  rel := (· ≤ ·)
  isPreferenceRel := Order.isPreferenceRel_le

@[simp]
theorem ofLe_apply [LinearOrder A] (x y : A) : ofLe A x y ↔ x ≤ y := by rfl

@[simp]
theorem strict_ofLe_iff [LinearOrder A] (x y : A) : (ofLe A).Strict x y ↔ x < y := by
  rw [strict_iff, ofLe_apply, ofLe_apply, ← lt_iff_le_not_ge]

theorem isLinear_ofLe (A : Type*) [LinearOrder A] : (ofLe A).IsLinear :=
  fun _ _ hxy hyx ↦ le_antisymm hxy hyx

end Basic

end WeakOrderPref

/-- Relabel alternatives across a preference profile `R : N → WeakOrderPref A` by `σ : Perm A`. -/
def relabelProfile {N A : Type*} (σ : Equiv.Perm A) (R : N → WeakOrderPref A) :
    N → WeakOrderPref A :=
  fun i ↦ (R i).relabel σ

theorem relabelProfile_def {N A : Type*} (σ : Equiv.Perm A) (R : N → WeakOrderPref A) :
    relabelProfile σ R = fun i ↦ (R i).relabel σ := by rfl

@[simp]
theorem relabelProfile_apply {N A : Type*} (σ : Equiv.Perm A) (R : N → WeakOrderPref A) (i : N) :
    relabelProfile σ R i = (R i).relabel σ := by rfl

@[simp]
theorem relabelProfile_refl {N A : Type*} (R : N → WeakOrderPref A) :
    relabelProfile (Equiv.refl A) R = R := by
  ext i a b
  rfl

theorem relabelProfile_mul {N A : Type*} (τ σ : Equiv.Perm A) (R : N → WeakOrderPref A) :
    relabelProfile (τ * σ) R = relabelProfile τ (relabelProfile σ R) := by
  funext i
  exact ((R i).relabel_relabel σ τ).symm

@[simp]
theorem relabelProfile_symm_self {N A : Type*} (σ : Equiv.Perm A) (R : N → WeakOrderPref A) :
    relabelProfile σ.symm (relabelProfile σ R) = R := by
  funext i
  exact (R i).relabel_symm_self σ

theorem permuteProfile_relabelProfile {N A : Type*} (π : Equiv.Perm N) (σ : Equiv.Perm A)
    (R : N → WeakOrderPref A) :
    permuteProfile π (relabelProfile σ R) = relabelProfile σ (permuteProfile π R) := by rfl

/-! ### Social Decision Rules on Unrestricted and Restricted Domains -/

/-- A social decision rule (SDR) on voters `N` and alternatives `A`: a mapping from weak-order
preference profiles `N → WeakOrderPref A` to nonempty subsets of `A`. -/
@[ext]
structure SocialDecisionRule (N A : Type*) where
  /-- Underlying choice correspondence from preference profiles to subsets of `A`. -/
  toFun : (N → WeakOrderPref A) → Set A
  /-- Nonemptiness of the winning set on every preference profile. -/
  nonempty' : ∀ R, (toFun R).Nonempty

namespace SocialDecisionRule

variable {N A : Type*}

/-- Coercion of a `SocialDecisionRule` to its profile-evaluation map. -/
instance instCoeFun : CoeFun (SocialDecisionRule N A) (fun _ ↦ (N → WeakOrderPref A) → Set A) where
  coe := SocialDecisionRule.toFun

@[simp]
theorem coe_mk (f : (N → WeakOrderPref A) → Set A) (hf : ∀ R, (f R).Nonempty) :
    ((⟨f, hf⟩ : SocialDecisionRule N A) : (N → WeakOrderPref A) → Set A) = f := by rfl

/-- Every social decision rule returns a nonempty subset of alternatives on every profile. -/
theorem apply_nonempty (C : SocialDecisionRule N A) (R : N → WeakOrderPref A) :
    (C R).Nonempty :=
  C.nonempty' R

end SocialDecisionRule

/-- A social decision rule defined on a restricted domain `D ⊆ (N → WeakOrderPref A)` of
preference profiles. -/
@[ext]
structure RestrictedSDR {N A : Type*} (D : Set (N → WeakOrderPref A)) where
  /-- Underlying choice correspondence on profiles in `D`. -/
  toFun : D → Set A
  /-- Nonemptiness of the winning set on every profile in `D`. -/
  nonempty' : ∀ R : D, (toFun R).Nonempty

namespace RestrictedSDR

variable {N A : Type*} {D : Set (N → WeakOrderPref A)}

/-- Coercion of a `RestrictedSDR` to its domain-evaluation map. -/
instance instCoeFun : CoeFun (RestrictedSDR D) (fun _ ↦ D → Set A) where
  coe := RestrictedSDR.toFun

@[simp]
theorem coe_mk (f : D → Set A) (hf : ∀ R : D, (f R).Nonempty) :
    ((⟨f, hf⟩ : RestrictedSDR D) : D → Set A) = f := by rfl

/-- Every restricted social decision rule returns a nonempty subset on every profile in `D`. -/
theorem apply_nonempty (C : RestrictedSDR D) (R : D) : (C R).Nonempty :=
  C.nonempty' R

end RestrictedSDR

/-- Restrict an unrestricted `SocialDecisionRule` to a subset `D` of preference profiles. -/
def SocialDecisionRule.restrict {N A : Type*} (C : SocialDecisionRule N A)
    (D : Set (N → WeakOrderPref A)) : RestrictedSDR D where
  toFun R := C R.val
  nonempty' R := C.apply_nonempty R.val

@[simp]
theorem SocialDecisionRule.restrict_apply {N A : Type*} (C : SocialDecisionRule N A)
    (D : Set (N → WeakOrderPref A)) (R : D) : C.restrict D R = C R.val := by rfl

/-- Neutrality of a social decision rule across all preference profiles: relabeling alternatives
by `σ` permutes the winning set by `σ`. -/
def IsNeutral {N A : Type*} (C : SocialDecisionRule N A) : Prop :=
  ∀ (R : N → WeakOrderPref A) (σ : Equiv.Perm A), C (relabelProfile σ R) = σ '' C R

theorem isNeutral_def {N A : Type*} (C : SocialDecisionRule N A) :
    IsNeutral C = (∀ (R : N → WeakOrderPref A) (σ : Equiv.Perm A),
      C (relabelProfile σ R) = σ '' C R) := by rfl

@[simp]
theorem isNeutral_iff {N A : Type*} {C : SocialDecisionRule N A} :
    IsNeutral C ↔
      ∀ (R : N → WeakOrderPref A) (σ : Equiv.Perm A), C (relabelProfile σ R) = σ '' C R := by
  rfl

/-- Anonymity of a social decision rule across all preference profiles: permuting voters leaves
the winning set unchanged. -/
def IsAnonymous {N A : Type*} (C : SocialDecisionRule N A) : Prop :=
  ∀ (R : N → WeakOrderPref A) (π : Equiv.Perm N), C (permuteProfile π R) = C R

theorem isAnonymous_def {N A : Type*} (C : SocialDecisionRule N A) :
    IsAnonymous C =
      (∀ (R : N → WeakOrderPref A) (π : Equiv.Perm N), C (permuteProfile π R) = C R) := by rfl

@[simp]
theorem isAnonymous_iff {N A : Type*} {C : SocialDecisionRule N A} :
    IsAnonymous C ↔
      ∀ (R : N → WeakOrderPref A) (π : Equiv.Perm N), C (permuteProfile π R) = C R := by
  rfl

/-! ### Pairwise Majority Comparisons and Condorcet Winners -/

section Condorcet

variable {N A : Type*}

/-- Number of voters `n(x, y, R)` in electorate `N` who strictly prefer `x` to `y`. -/
noncomputable def strictPrefCount (R : N → WeakOrderPref A) (x y : A) : ℕ :=
  Nat.card {i : N // (R i).Strict x y}

theorem strictPrefCount_def (R : N → WeakOrderPref A) (x y : A) :
    strictPrefCount R x y = Nat.card {i : N // (R i).Strict x y} := by rfl

/-- Expression of `strictPrefCount R x y` as the cardinality of a filtered `Finset.univ`. -/
theorem strictPrefCount_eq_card_filter [Fintype N] (R : N → WeakOrderPref A) (x y : A)
    [DecidablePred fun i : N ↦ (R i).Strict x y] :
    strictPrefCount R x y = (Finset.univ.filter fun i : N ↦ (R i).Strict x y).card := by
  rw [strictPrefCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

@[simp]
theorem strictPrefCount_self (R : N → WeakOrderPref A) (x : A) :
    strictPrefCount R x x = 0 := by
  simp [strictPrefCount]

theorem strictPrefCount_le_card [Fintype N] (R : N → WeakOrderPref A) (x y : A) :
    strictPrefCount R x y ≤ Fintype.card N := by
  classical
  rw [strictPrefCount_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- If every voter strictly prefers `x` to `y`, then `strictPrefCount R x y = Fintype.card N`. -/
theorem strictPrefCount_eq_card_of_forall [Fintype N] {R : N → WeakOrderPref A} {x y : A}
    (h : ∀ i : N, (R i).Strict x y) : strictPrefCount R x y = Fintype.card N := by
  classical
  rw [strictPrefCount_eq_card_filter, Finset.filter_true_of_mem (fun i _ ↦ h i), Finset.card_univ]

/-- If no voter strictly prefers `x` to `y`, then `strictPrefCount R x y = 0`. -/
theorem strictPrefCount_eq_zero_of_forall_not {R : N → WeakOrderPref A} {x y : A}
    (h : ∀ i : N, ¬ (R i).Strict x y) : strictPrefCount R x y = 0 := by
  rw [strictPrefCount]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun i ↦ h i.val i.property⟩)

/-- Permuting voters preserves strict pairwise vote counts. -/
@[simp]
theorem strictPrefCount_permuteProfile (π : Equiv.Perm N) (R : N → WeakOrderPref A) (x y : A) :
    strictPrefCount (permuteProfile π R) x y = strictPrefCount R x y := by
  unfold strictPrefCount
  refine Nat.card_congr ?_
  exact
    { toFun := fun i ↦ ⟨π i.val, i.property⟩
      invFun := fun j ↦ ⟨π.symm j.val, by simpa using j.property⟩
      left_inv := fun i ↦ Subtype.ext (π.symm_apply_apply i.val)
      right_inv := fun j ↦ Subtype.ext (π.apply_symm_apply j.val) }

/-- Relabeling alternatives by `σ` transports strict pairwise vote counts equivariantly. -/
@[simp]
theorem strictPrefCount_relabelProfile (σ : Equiv.Perm A) (R : N → WeakOrderPref A) (x y : A) :
    strictPrefCount (relabelProfile σ R) (σ x) (σ y) = strictPrefCount R x y := by
  unfold strictPrefCount
  refine Nat.card_congr ?_
  exact
    { toFun := fun i ↦ ⟨i.val, by simpa using i.property⟩
      invFun := fun i ↦ ⟨i.val, by simpa using i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Alternative `x` beats `y` in a pairwise majority vote (`n(x, y, R) > n(y, x, R)`). -/
def BeatsMajority (R : N → WeakOrderPref A) (x y : A) : Prop :=
  strictPrefCount R y x < strictPrefCount R x y

theorem beatsMajority_def (R : N → WeakOrderPref A) (x y : A) :
    BeatsMajority R x y = (strictPrefCount R y x < strictPrefCount R x y) := by rfl

@[simp]
theorem beatsMajority_iff {R : N → WeakOrderPref A} {x y : A} :
    BeatsMajority R x y ↔ strictPrefCount R y x < strictPrefCount R x y := by rfl

theorem beatsMajority_asymm {R : N → WeakOrderPref A} {x y : A} (h : BeatsMajority R x y) :
    ¬ BeatsMajority R y x :=
  Nat.lt_asymm h

/-- Alternative `x` is a (weak) Condorcet winner in `R` if `n(x, y, R) ≥ n(y, x, R)` for all
`y ≠ x`. -/
def IsCondorcetWinner (R : N → WeakOrderPref A) (x : A) : Prop :=
  ∀ y : A, y ≠ x → strictPrefCount R y x ≤ strictPrefCount R x y

theorem isCondorcetWinner_def (R : N → WeakOrderPref A) (x : A) :
    IsCondorcetWinner R x =
      (∀ y : A, y ≠ x → strictPrefCount R y x ≤ strictPrefCount R x y) := by rfl

@[simp]
theorem isCondorcetWinner_iff {R : N → WeakOrderPref A} {x : A} :
    IsCondorcetWinner R x ↔
      ∀ y : A, y ≠ x → strictPrefCount R y x ≤ strictPrefCount R x y := by rfl

/-- Equivalent characterization of `IsCondorcetWinner R x` quantifying over all `y : A`. -/
theorem isCondorcetWinner_iff_forall {R : N → WeakOrderPref A} {x : A} :
    IsCondorcetWinner R x ↔ ∀ y : A, strictPrefCount R y x ≤ strictPrefCount R x y := by
  constructor
  · intro h y
    by_cases hy : y = x
    · subst hy
      exact le_rfl
    · exact h y hy
  · exact fun h y _ ↦ h y

/-- The (possibly empty) set `CW(R)` of all Condorcet winners in profile `R`. -/
def condorcetWinners (R : N → WeakOrderPref A) : Set A :=
  {x : A | IsCondorcetWinner R x}

theorem condorcetWinners_def (R : N → WeakOrderPref A) :
    condorcetWinners R = {x : A | IsCondorcetWinner R x} := by rfl

@[simp]
theorem mem_condorcetWinners_iff {R : N → WeakOrderPref A} {x : A} :
    x ∈ condorcetWinners R ↔ IsCondorcetWinner R x := by rfl

/-- Voter permutations leave `condorcetWinners` unchanged. -/
@[simp]
theorem condorcetWinners_permuteProfile (π : Equiv.Perm N) (R : N → WeakOrderPref A) :
    condorcetWinners (permuteProfile π R) = condorcetWinners R := by
  ext x
  simp [IsCondorcetWinner]

/-- Alternative relabelings act equivariantly on `condorcetWinners`. -/
@[simp]
theorem condorcetWinners_relabelProfile (σ : Equiv.Perm A) (R : N → WeakOrderPref A) :
    condorcetWinners (relabelProfile σ R) = σ '' condorcetWinners R := by
  ext a
  constructor
  · intro ha
    refine ⟨σ.symm a, ?_, σ.apply_symm_apply a⟩
    intro y hy
    have hne : σ y ≠ a := fun h ↦ hy (σ.symm_apply_eq.mpr h.symm).symm
    have h := ha (σ y) hne
    have h1 : strictPrefCount (relabelProfile σ R) (σ y) a =
        strictPrefCount R y (σ.symm a) := by
      simpa using strictPrefCount_relabelProfile σ R y (σ.symm a)
    have h2 : strictPrefCount (relabelProfile σ R) a (σ y) =
        strictPrefCount R (σ.symm a) y := by
      simpa using strictPrefCount_relabelProfile σ R (σ.symm a) y
    rw [h1, h2] at h
    exact h
  · rintro ⟨x, hx, rfl⟩ y hy
    have hne : σ.symm y ≠ x := fun h ↦ hy (by rw [← h, σ.apply_symm_apply])
    have h := hx (σ.symm y) hne
    have h1 : strictPrefCount (relabelProfile σ R) y (σ x) =
        strictPrefCount R (σ.symm y) x := by
      simpa using strictPrefCount_relabelProfile σ R (σ.symm y) x
    have h2 : strictPrefCount (relabelProfile σ R) (σ x) y =
        strictPrefCount R x (σ.symm y) := by
      simpa using strictPrefCount_relabelProfile σ R x (σ.symm y)
    rw [h1, h2]
    exact h

/-- The Condorcet domain `W_*^N` of all profiles admitting at least one Condorcet winner. -/
def condorcetDomain (N A : Type*) : Set (N → WeakOrderPref A) :=
  {R : N → WeakOrderPref A | (condorcetWinners R).Nonempty}

theorem condorcetDomain_def (N A : Type*) :
    condorcetDomain N A = {R : N → WeakOrderPref A | (condorcetWinners R).Nonempty} := by rfl

@[simp]
theorem mem_condorcetDomain_iff {R : N → WeakOrderPref A} :
    R ∈ condorcetDomain N A ↔ (condorcetWinners R).Nonempty := by rfl

/-- An SDR `C` is Condorcet-consistent if `C R = condorcetWinners R` whenever
`condorcetWinners R` is nonempty. -/
def IsCondorcetConsistent (C : SocialDecisionRule N A) : Prop :=
  ∀ R : N → WeakOrderPref A, (condorcetWinners R).Nonempty → C R = condorcetWinners R

theorem isCondorcetConsistent_def (C : SocialDecisionRule N A) :
    IsCondorcetConsistent C =
      (∀ R : N → WeakOrderPref A, (condorcetWinners R).Nonempty → C R = condorcetWinners R) := by
  rfl

@[simp]
theorem isCondorcetConsistent_iff {C : SocialDecisionRule N A} :
    IsCondorcetConsistent C ↔
      ∀ R : N → WeakOrderPref A, (condorcetWinners R).Nonempty → C R = condorcetWinners R := by
  rfl

/-- Condorcet consistency for a restricted-domain social decision rule `C : RestrictedSDR D`. -/
def IsCondorcetConsistentOn {D : Set (N → WeakOrderPref A)} (C : RestrictedSDR D) : Prop :=
  ∀ R : D, (condorcetWinners R.val).Nonempty → C R = condorcetWinners R.val

theorem isCondorcetConsistentOn_def {D : Set (N → WeakOrderPref A)} (C : RestrictedSDR D) :
    IsCondorcetConsistentOn C =
      (∀ R : D, (condorcetWinners R.val).Nonempty → C R = condorcetWinners R.val) := by rfl

@[simp]
theorem isCondorcetConsistentOn_iff {D : Set (N → WeakOrderPref A)} {C : RestrictedSDR D} :
    IsCondorcetConsistentOn C ↔
      ∀ R : D, (condorcetWinners R.val).Nonempty → C R = condorcetWinners R.val := by rfl

end Condorcet

/-! ### Positional Scoring Rules -/

section Scoring

/-- One-based rank `rg(x, w) = #{y ∈ A : y ≽_w x}` of alternative `x` in weak order `w`. -/
noncomputable def altRank {A : Type*} (w : WeakOrderPref A) (x : A) : ℕ :=
  Nat.card {y : A // w y x}

theorem altRank_def {A : Type*} (w : WeakOrderPref A) (x : A) :
    altRank w x = Nat.card {y : A // w y x} := by rfl

theorem altRank_eq_card_filter {A : Type*} [Fintype A] (w : WeakOrderPref A) (x : A)
    [DecidablePred fun y : A ↦ w y x] :
    altRank w x = (Finset.univ.filter fun y : A ↦ w y x).card := by
  rw [altRank, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Because `w x x` holds, `altRank w x` is always at least `1` on a finite alternative set. -/
theorem one_le_altRank {A : Type*} [Finite A] (w : WeakOrderPref A) (x : A) :
    1 ≤ altRank w x := by
  classical
  cases nonempty_fintype A
  rw [altRank_eq_card_filter]
  exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, w.refl x⟩⟩

/-- `altRank w x` never exceeds `Fintype.card A`. -/
theorem altRank_le_card {A : Type*} [Fintype A] (w : WeakOrderPref A) (x : A) :
    altRank w x ≤ Fintype.card A := by
  classical
  rw [altRank_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- Zero-based rank index `⟨rg(x, w) - 1, _⟩ : Fin (Fintype.card A)` for indexing scoring
vectors without truncation. -/
noncomputable def altRankFin {A : Type*} [Fintype A] (w : WeakOrderPref A) (x : A) :
    Fin (Fintype.card A) :=
  ⟨altRank w x - 1, by
    have h1 : 1 ≤ altRank w x := one_le_altRank w x
    have h2 : altRank w x ≤ Fintype.card A := altRank_le_card w x
    omega⟩

@[simp]
theorem val_altRankFin {A : Type*} [Fintype A] (w : WeakOrderPref A) (x : A) :
    (altRankFin w x).val = altRank w x - 1 := by rfl

/-- A vector `α : Fin m → ℝ` is a positional scoring vector if `α₀ ≥ α₁ ≥ … ≥ α_{m-1}` with at
least one strict inequality (`α₀ > α_{m-1}` when `m ≥ 1`). -/
def IsScoringVector {m : ℕ} (α : Fin m → ℝ) : Prop :=
  Antitone α ∧ ∃ j k : Fin m, α k < α j

theorem isScoringVector_def {m : ℕ} (α : Fin m → ℝ) :
    IsScoringVector α = (Antitone α ∧ ∃ j k : Fin m, α k < α j) := by rfl

@[simp]
theorem isScoringVector_iff {m : ℕ} {α : Fin m → ℝ} :
    IsScoringVector α ↔ Antitone α ∧ ∃ j k : Fin m, α k < α j := by rfl

/-- On a positive number `m` of alternatives, `IsScoringVector α` holds iff `α` is antitone and
`α ⟨m - 1, _⟩ < α ⟨0, _⟩`. -/
theorem isScoringVector_iff_first_gt_last {m : ℕ} (hm : 0 < m) {α : Fin m → ℝ} :
    IsScoringVector α ↔
      Antitone α ∧ α ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ < α ⟨0, hm⟩ := by
  constructor
  · rintro ⟨hanti, j, k, hjk⟩
    refine ⟨hanti, ?_⟩
    have hj : α j ≤ α ⟨0, hm⟩ := hanti (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
    have hk : α ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≤ α k :=
      hanti (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt))
    linarith
  · rintro ⟨hanti, hlt⟩
    exact ⟨hanti, ⟨0, hm⟩, ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, hlt⟩

/-- Total positional score `S_α(x, R) = ∑_{i ∈ N} α_{rg(x, R_i)}` of alternative `x` in `R`. -/
noncomputable def positionalScore {N A : Type*} [Fintype N] [Fintype A]
    (α : Fin (Fintype.card A) → ℝ) (R : N → WeakOrderPref A) (x : A) : ℝ :=
  ∑ i : N, α (altRankFin (R i) x)

theorem positionalScore_def {N A : Type*} [Fintype N] [Fintype A]
    (α : Fin (Fintype.card A) → ℝ) (R : N → WeakOrderPref A) (x : A) :
    positionalScore α R x = ∑ i : N, α (altRankFin (R i) x) := by rfl

@[simp]
theorem positionalScore_apply {N A : Type*} [Fintype N] [Fintype A]
    (α : Fin (Fintype.card A) → ℝ) (R : N → WeakOrderPref A) (x : A) :
    positionalScore α R x = ∑ i : N, α (altRankFin (R i) x) := by rfl

/-- The set `C_α(R)` of alternatives maximizing the positional score `S_α(·, R)`. -/
def scoringWinners {N A : Type*} [Fintype N] [Fintype A]
    (α : Fin (Fintype.card A) → ℝ) (R : N → WeakOrderPref A) : Set A :=
  {x : A | ∀ y : A, y ≠ x → positionalScore α R y ≤ positionalScore α R x}

theorem scoringWinners_def {N A : Type*} [Fintype N] [Fintype A]
    (α : Fin (Fintype.card A) → ℝ) (R : N → WeakOrderPref A) :
    scoringWinners α R =
      {x : A | ∀ y : A, y ≠ x → positionalScore α R y ≤ positionalScore α R x} := by rfl

@[simp]
theorem mem_scoringWinners_iff {N A : Type*} [Fintype N] [Fintype A]
    {α : Fin (Fintype.card A) → ℝ} {R : N → WeakOrderPref A} {x : A} :
    x ∈ scoringWinners α R ↔
      ∀ y : A, y ≠ x → positionalScore α R y ≤ positionalScore α R x := by rfl

theorem mem_scoringWinners_iff_forall {N A : Type*} [Fintype N] [Fintype A]
    {α : Fin (Fintype.card A) → ℝ} {R : N → WeakOrderPref A} {x : A} :
    x ∈ scoringWinners α R ↔ ∀ y : A, positionalScore α R y ≤ positionalScore α R x := by
  constructor
  · intro h y
    by_cases hy : y = x
    · subst hy
      exact le_rfl
    · exact h y hy
  · exact fun h y _ ↦ h y

/-- On a finite nonempty alternative set `A`, `scoringWinners α R` is always nonempty. -/
theorem scoringWinners_nonempty {N A : Type*} [Fintype N] [Fintype A] [Nonempty A]
    (α : Fin (Fintype.card A) → ℝ) (R : N → WeakOrderPref A) :
    (scoringWinners α R).Nonempty := by
  obtain ⟨x, -, hx⟩ :=
    Finset.exists_max_image Finset.univ (positionalScore α R) Finset.univ_nonempty
  exact ⟨x, mem_scoringWinners_iff_forall.mpr fun y ↦ hx y (Finset.mem_univ y)⟩

end Scoring

/-! ### Weak Pareto Optimality and Maskin Monotonicity -/

section ParetoAndMaskin

variable {N A : Type*}

/-- The set of weakly Pareto-optimal alternatives in `R`: alternatives `x` such that no
alternative `y` is strictly preferred to `x` by all voters (`∀ y, ∃ i, R_i x y`). -/
def weakParetoSet (R : N → WeakOrderPref A) : Set A :=
  {x : A | ∀ y : A, ∃ i : N, R i x y}

theorem weakParetoSet_def (R : N → WeakOrderPref A) :
    weakParetoSet R = {x : A | ∀ y : A, ∃ i : N, R i x y} := by rfl

@[simp]
theorem mem_weakParetoSet_iff {R : N → WeakOrderPref A} {x : A} :
    x ∈ weakParetoSet R ↔ ∀ y : A, ∃ i : N, R i x y := by rfl

/-- On a finite nonempty alternative set `A` and nonempty electorate `N`, `weakParetoSet R` is
always nonempty because any single voter's maximal element is weakly Pareto-optimal. -/
theorem weakParetoSet_nonempty [Finite A] [Nonempty A] [Nonempty N]
    (R : N → WeakOrderPref A) : (weakParetoSet R).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty N›
  obtain ⟨x, -, hx⟩ := (R i₀).topSet_nonempty Set.finite_univ Set.univ_nonempty
  exact ⟨x, fun y ↦ ⟨i₀, hx y trivial⟩⟩

/-- The weak Pareto social decision rule selecting `weakParetoSet R` on every profile. -/
def weakParetoSDR (N A : Type*) [Finite A] [Nonempty A] [Nonempty N] :
    SocialDecisionRule N A where
  toFun := weakParetoSet
  nonempty' := weakParetoSet_nonempty

@[simp]
theorem weakParetoSDR_apply [Finite A] [Nonempty A] [Nonempty N]
    (R : N → WeakOrderPref A) : weakParetoSDR N A R = weakParetoSet R := by rfl

/-- Profile `Q` is a Maskin monotonic shift for alternative `x` from `R` if for every voter `i`
and alternative `y`, strict preference `x ≻_{R_i} y` is preserved (`x ≻_{Q_i} y`) and
indifference `x ∼_{R_i} y` does not reverse (`x ≽_{Q_i} y`). -/
def IsMaskinShift (R Q : N → WeakOrderPref A) (x : A) : Prop :=
  ∀ (i : N) (y : A), ((R i).Strict x y → (Q i).Strict x y) ∧ ((R i).Indiff x y → Q i x y)

theorem isMaskinShift_def (R Q : N → WeakOrderPref A) (x : A) :
    IsMaskinShift R Q x =
      (∀ (i : N) (y : A),
        ((R i).Strict x y → (Q i).Strict x y) ∧ ((R i).Indiff x y → Q i x y)) := by rfl

theorem isMaskinShift_iff {R Q : N → WeakOrderPref A} {x : A} :
    IsMaskinShift R Q x ↔
      ∀ (i : N) (y : A),
        ((R i).Strict x y → (Q i).Strict x y) ∧ ((R i).Indiff x y → Q i x y) := by rfl

@[simp]
theorem isMaskinShift_refl (R : N → WeakOrderPref A) (x : A) : IsMaskinShift R R x :=
  fun _ _ ↦ ⟨id, fun h ↦ h.1⟩

theorem isMaskinShift_trans {R Q H : N → WeakOrderPref A} {x : A}
    (hRQ : IsMaskinShift R Q x) (hQH : IsMaskinShift Q H x) : IsMaskinShift R H x := by
  intro i y
  refine ⟨fun hs ↦ (hQH i y).1 ((hRQ i y).1 hs), fun hi ↦ ?_⟩
  have hQxy : Q i x y := (hRQ i y).2 hi
  rcases WeakOrderPref.rel_iff_strict_or_indiff.mp hQxy with hs | hind
  · exact ((hQH i y).1 hs).1
  · exact (hQH i y).2 hind

/-- Under `IsMaskinShift R Q x` on a finite electorate, strict preference counts for `x` do not
decrease and strict preference counts against `x` do not increase. -/
theorem strictPrefCount_mono_of_isMaskinShift [Finite N] {R Q : N → WeakOrderPref A} {x : A}
    (h : IsMaskinShift R Q x) (y : A) :
    strictPrefCount R x y ≤ strictPrefCount Q x y ∧
      strictPrefCount Q y x ≤ strictPrefCount R y x := by
  classical
  cases nonempty_fintype N
  simp only [strictPrefCount_eq_card_filter]
  constructor
  · apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (h i y).1 hi
  · apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases (R i).trichotomy x y with hs | hind | hyx
    · exact absurd ((h i y).1 hs) (WeakOrderPref.strict_asymm hi)
    · exact absurd ((h i y).2 hind) hi.2
    · exact hyx

/-- Maskin monotonicity (Dasgupta–Hammond–Maskin 1979; Maskin 1999) for an unrestricted SDR `C`:
if `x ∈ C R` and `Q` is a Maskin monotonic shift for `x` from `R`, then `x ∈ C Q`. -/
def IsMaskinMonotone (C : SocialDecisionRule N A) : Prop :=
  ∀ (x : A) (R Q : N → WeakOrderPref A), x ∈ C R → IsMaskinShift R Q x → x ∈ C Q

theorem isMaskinMonotone_def (C : SocialDecisionRule N A) :
    IsMaskinMonotone C =
      (∀ (x : A) (R Q : N → WeakOrderPref A), x ∈ C R → IsMaskinShift R Q x → x ∈ C Q) := by
  rfl

@[simp]
theorem isMaskinMonotone_iff {C : SocialDecisionRule N A} :
    IsMaskinMonotone C ↔
      ∀ (x : A) (R Q : N → WeakOrderPref A), x ∈ C R → IsMaskinShift R Q x → x ∈ C Q := by
  rfl

/-- Maskin monotonicity for a restricted-domain SDR `C : RestrictedSDR D`. -/
def IsMaskinMonotoneOn {D : Set (N → WeakOrderPref A)} (C : RestrictedSDR D) : Prop :=
  ∀ (x : A) (R Q : D), x ∈ C R → IsMaskinShift R.val Q.val x → x ∈ C Q

theorem isMaskinMonotoneOn_def {D : Set (N → WeakOrderPref A)} (C : RestrictedSDR D) :
    IsMaskinMonotoneOn C =
      (∀ (x : A) (R Q : D), x ∈ C R → IsMaskinShift R.val Q.val x → x ∈ C Q) := by rfl

@[simp]
theorem isMaskinMonotoneOn_iff {D : Set (N → WeakOrderPref A)} {C : RestrictedSDR D} :
    IsMaskinMonotoneOn C ↔
      ∀ (x : A) (R Q : D), x ∈ C R → IsMaskinShift R.val Q.val x → x ∈ C Q := by rfl

end ParetoAndMaskin

/-! ### Classical Condorcet Cycle Witness on `Fin 3` -/

/-- Cyclic permutation `(0 1 2)` on `Fin 3` used to form the three-voter Condorcet paradox
profile. -/
private def cycFinThree : Equiv.Perm (Fin 3) where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The classical three-voter Condorcet paradox profile on `Fin 3`: voter `0` ranks `0 ≻ 1 ≻ 2`,
voter `1` ranks `1 ≻ 2 ≻ 0`, and voter `2` ranks `2 ≻ 0 ≻ 1`. -/
def condorcetCycleProfile : Fin 3 → WeakOrderPref (Fin 3)
  | 0 => WeakOrderPref.ofLe (Fin 3)
  | 1 => (WeakOrderPref.ofLe (Fin 3)).relabel cycFinThree
  | 2 => (WeakOrderPref.ofLe (Fin 3)).relabel (cycFinThree * cycFinThree)

/-- Decidable characterization of `(condorcetCycleProfile i).Strict a b` on `Fin 3`. -/
private theorem strict_condorcetCycleProfile_iff (i a b : Fin 3) :
    (condorcetCycleProfile i).Strict a b ↔
      (i = 0 ∧ a < b) ∨ (i = 1 ∧ a - 1 < b - 1) ∨ (i = 2 ∧ a - 2 < b - 2) := by
  rw [WeakOrderPref.strict_iff]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    (dsimp [condorcetCycleProfile, WeakOrderPref.ofLe, WeakOrderPref.relabel, cycFinThree]; decide)

/-- The three-voter Condorcet cycle admits no Condorcet winner (`condorcetWinners = ∅`), whereas
every alternative is weakly Pareto-optimal (`weakParetoSet = Set.univ`). -/
theorem condorcetWinners_condorcetCycleProfile_eq_empty_and_weakParetoSet_eq_univ :
    condorcetWinners condorcetCycleProfile = ∅ ∧
      weakParetoSet condorcetCycleProfile = Set.univ := by
  classical
  have hcount (a b : Fin 3) :
      strictPrefCount condorcetCycleProfile a b =
        (Finset.univ.filter fun i : Fin 3 ↦
          (i = 0 ∧ a < b) ∨ (i = 1 ∧ a - 1 < b - 1) ∨ (i = 2 ∧ a - 2 < b - 2)).card := by
    rw [strictPrefCount_eq_card_filter]
    congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, strict_condorcetCycleProfile_iff]
  constructor
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    fin_cases x
    · dsimp at hx
      have h := hx 2 (by decide)
      rw [hcount 2 0, hcount 0 2] at h
      exact absurd h (by decide)
    · dsimp at hx
      have h := hx 0 (by decide)
      rw [hcount 0 1, hcount 1 0] at h
      exact absurd h (by decide)
    · dsimp at hx
      have h := hx 1 (by decide)
      rw [hcount 1 2, hcount 2 1] at h
      exact absurd h (by decide)
  · ext x
    simp only [mem_weakParetoSet_iff, Set.mem_univ, iff_true]
    intro y
    fin_cases x
    · exact ⟨0, by fin_cases y <;> (dsimp [condorcetCycleProfile, WeakOrderPref.ofLe]; decide)⟩
    · exact ⟨1, by
        fin_cases y <;>
          (dsimp [condorcetCycleProfile, WeakOrderPref.ofLe, WeakOrderPref.relabel, cycFinThree];
            decide)⟩
    · exact ⟨2, by
        fin_cases y <;>
          (dsimp [condorcetCycleProfile, WeakOrderPref.ofLe, WeakOrderPref.relabel, cycFinThree];
            decide)⟩

end GameTheory
