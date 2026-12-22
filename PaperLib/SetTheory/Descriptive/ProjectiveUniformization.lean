module

public import PaperLib.SetTheory.Descriptive.BorelUniformization
public import PaperLib.SetTheory.FineStructureDeterminacy.ProjectiveGames

import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Real
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Pointclass Uniformization and Projective Uniformization

Uniformization principles for pointclasses in descriptive set theory, built on the canonical
relation-uniformization predicate `Descriptive.IsUniformization` and projective hierarchy
`Descriptive.IsProjectiveSet`.

## Main declarations
* `Descriptive.IsUniformization.exists_fun_graph_eq`,
  `Descriptive.isUniformization_graph_of_forall_mem`: equivalence between uniformizing a total
  relation by a subset `P_star ⊆ R` and selecting a total function `g : X → Y` whose graph equals
  `P_star`.
* `Descriptive.PointclassUniformization`, `Descriptive.pointclassUniformization_def`,
  `Descriptive.pointclassUniformization_iff`,
  `Descriptive.PointclassUniformization.exists_fun_of_forall_exists`,
  `Descriptive.PointclassUniformization.of_injective_map`: universe-polymorphic pointclass
  uniformization predicate $\mathrm{Unif}(\Gamma)$ and transfer along injective maps.
* `Descriptive.ProjectiveUniformization`, `Descriptive.projectiveUniformization_def`,
  `Descriptive.projectiveUniformization_iff`, `Descriptive.projectiveUniformization_iff_cantor`,
  `Descriptive.ProjectiveUniformization.pointclassUniformization_cantor`,
  `Descriptive.ProjectiveUniformization.pointclassUniformization_of_polish`,
  `Descriptive.ProjectiveUniformization.exists_fun_of_polish`,
  `Descriptive.ProjectiveUniformization.exists_fun_baire`,
  `Descriptive.ProjectiveUniformization.exists_fun_cantor`: the independent set-theoretic axiom of
  projective uniformization (Moschovakis 1971; Kechris, *Classical Descriptive Set Theory*, §39.9)
  on Baire space, its equivalence with Cantor space, and its transfer to arbitrary Polish spaces.
* `Descriptive.pointclassUniformization_univ`,
  `Descriptive.exists_isProjectiveSigma_one_isUniformization_of_countable_left`,
  `Descriptive.pointclassUniformization_isProjectiveSet_of_countable_left`,
  `Descriptive.pointclassUniformization_isProjectiveSet_of_countable_right`,
  `Descriptive.not_pointclassUniformization_isOpen_real_nat`,
  `Descriptive.not_pointclassUniformization_isClosed_real_bool`: unconditional positive base cases
  and negative sharpness counterexamples proved under standard Lean axioms.

## References

* Patrick Lutz, Benjamin Siskind, *Part 1 of Martin's Conjecture for order-preserving and
  measure-preserving functions*, arXiv:2305.19646 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v w z

namespace Descriptive

open Set TopologicalSpace Topology

/-! ### Graph equivalence for total relations -/

/-- A uniformization `P_star` of a total relation `R ⊆ X × Y` is the graph of a total selecting
function `g : X → Y`. -/
theorem IsUniformization.exists_fun_graph_eq {X : Type u} {Y : Type v}
    {P_star R : Set (X × Y)} (h : IsUniformization P_star R)
    (htot : ∀ x : X, ∃ y : Y, (x, y) ∈ R) :
    ∃ g : X → Y, {p : X × Y | g p.1 = p.2} = P_star ∧ ∀ x : X, (x, g x) ∈ R := by
  classical
  let g : X → Y := fun x ↦ (h.exists_mem (htot x)).choose
  have hg_mem : ∀ x : X, (x, g x) ∈ P_star := fun x ↦ (h.exists_mem (htot x)).choose_spec
  refine ⟨g, ?_, fun x ↦ h.subset (hg_mem x)⟩
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq]
  exact ⟨fun hxy ↦ hxy ▸ hg_mem x, fun hxy ↦ h.eq_of_mem (hg_mem x) hxy⟩

/-- The graph of any selector `g : X → Y` with `∀ x, (x, g x) ∈ R` uniformizes `R`. -/
theorem isUniformization_graph_of_forall_mem {X : Type u} {Y : Type v}
    {R : Set (X × Y)} {g : X → Y} (hg : ∀ x : X, (x, g x) ∈ R) :
    IsUniformization {p : X × Y | g p.1 = p.2} R := by
  rw [isUniformization_iff]
  refine ⟨?_, fun x _ ↦ ⟨g x, rfl⟩, fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂⟩
  rintro ⟨x, y⟩ hxy
  exact (show g x = y from hxy) ▸ hg x

/-! ### Pointclass Uniformization and Projective Uniformization -/

/-- **Pointclass Uniformization** ($\mathrm{Unif}(\Gamma)$; Kechris, *Classical Descriptive Set
Theory*, §18.A): every relation `R ⊆ X × Y` in the pointclass `Γ` admits a uniformizing subset
`P_star ⊆ R` also belonging to `Γ`. -/
def PointclassUniformization {X : Type u} {Y : Type v} (Γ : Set (X × Y) → Prop) : Prop :=
  ∀ R : Set (X × Y), Γ R → ∃ P_star : Set (X × Y), Γ P_star ∧ IsUniformization P_star R

/-- Definitional unfolding of `PointclassUniformization`. -/
lemma pointclassUniformization_def {X : Type u} {Y : Type v} (Γ : Set (X × Y) → Prop) :
    PointclassUniformization Γ =
      ∀ R : Set (X × Y), Γ R → ∃ P_star : Set (X × Y), Γ P_star ∧ IsUniformization P_star R := by
  rfl

/-- Characterization of `PointclassUniformization` as a universal statement over relations. -/
lemma pointclassUniformization_iff {X : Type u} {Y : Type v} {Γ : Set (X × Y) → Prop} :
    PointclassUniformization Γ ↔
      ∀ R : Set (X × Y), Γ R → ∃ P_star : Set (X × Y), Γ P_star ∧ IsUniformization P_star R := by
  rfl

/-- Under `PointclassUniformization Γ`, every total relation `R ⊆ X × Y` in `Γ` is uniformized by
a total function `g : X → Y` whose graph lies in `Γ`. -/
theorem PointclassUniformization.exists_fun_of_forall_exists {X : Type u} {Y : Type v}
    {Γ : Set (X × Y) → Prop} (hUnif : PointclassUniformization Γ) {R : Set (X × Y)}
    (hR : Γ R) (htot : ∀ x : X, ∃ y : Y, (x, y) ∈ R) :
    ∃ g : X → Y, Γ {p : X × Y | g p.1 = p.2} ∧ ∀ x : X, (x, g x) ∈ R := by
  obtain ⟨P_star, hP_star, hU⟩ := pointclassUniformization_iff.mp hUnif R hR
  obtain ⟨g, hg_eq, hg_mem⟩ := hU.exists_fun_graph_eq htot
  exact ⟨g, hg_eq.symm ▸ hP_star, hg_mem⟩

/-- Transfer of `PointclassUniformization` along a pair of injective maps `(iX, iY)` preserving
membership in the pointclasses forward on images and backward on preimages. -/
theorem PointclassUniformization.of_injective_map {X : Type u} {Y : Type v}
    {X' : Type w} {Y' : Type z} {Γ : Set (X × Y) → Prop} {Γ' : Set (X' × Y') → Prop}
    {iX : X → X'} {iY : Y → Y'} (hiX : Function.Injective iX) (hiY : Function.Injective iY)
    (hpush : ∀ R : Set (X × Y), Γ R → Γ' (Prod.map iX iY '' R))
    (hpull : ∀ Q : Set (X' × Y'), Γ' Q → Γ (Prod.map iX iY ⁻¹' Q))
    (hUnif : PointclassUniformization Γ') :
    PointclassUniformization Γ := by
  rw [pointclassUniformization_iff] at hUnif ⊢
  intro R hR
  obtain ⟨P', hP'Γ, hP'U⟩ := hUnif (Prod.map iX iY '' R) (hpush R hR)
  refine ⟨Prod.map iX iY ⁻¹' P', hpull P' hP'Γ, isUniformization_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨x, y⟩ hxy
    obtain ⟨⟨x₁, y₁⟩, h₁R, h₁eq⟩ := hP'U.subset hxy
    have hEq := Prod.mk.inj h₁eq
    exact hiX hEq.1 ▸ hiY hEq.2 ▸ h₁R
  · rintro x ⟨y, hxy⟩
    obtain ⟨y', hy'⟩ := hP'U.exists_mem ⟨iY y, ⟨(x, y), hxy, rfl⟩⟩
    obtain ⟨⟨x₁, y₁⟩, _, h₁eq⟩ := hP'U.subset hy'
    have hEq := Prod.mk.inj h₁eq
    refine ⟨y₁, ?_⟩
    change (iX x, iY y₁) ∈ P'
    rw [hEq.2]
    exact hy'
  · intro x y₁ y₂ h₁ h₂
    exact hiY (hP'U.eq_of_mem h₁ h₂)

/-- **Projective Uniformization**: every projective binary relation `R ⊆ (ℕ → ℕ) × (ℕ → ℕ)` on
Baire space admits a projective uniformization `P_star ⊆ R`.

This independent set-theoretic axiom (Moschovakis, *Uniformization in a playful universe*,
Bull. Amer. Math. Soc. 77 (1971), 731–736; Kechris, *Classical Descriptive Set Theory*, §39.9) is
consistent with ZFC (holding both in Gödel's constructible universe $L$ and under
`Descriptive.ProjectiveDeterminacy`). -/
def ProjectiveUniformization : Prop :=
  PointclassUniformization (IsProjectiveSet (X := (ℕ → ℕ) × (ℕ → ℕ)))

/-- Definitional unfolding of `ProjectiveUniformization`. -/
lemma projectiveUniformization_def :
    ProjectiveUniformization =
      PointclassUniformization (IsProjectiveSet (X := (ℕ → ℕ) × (ℕ → ℕ))) := by
  rfl

/-- Characterization of `ProjectiveUniformization` on Baire space. -/
lemma projectiveUniformization_iff :
    ProjectiveUniformization ↔
      ∀ R : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsProjectiveSet R →
        ∃ P_star : Set ((ℕ → ℕ) × (ℕ → ℕ)),
          IsProjectiveSet P_star ∧ IsUniformization P_star R := by
  rfl

/-! ### Unconditional positive base cases and sharpness counterexamples -/

/-- Under standard Lean axioms (`Classical.choice`), the universal pointclass satisfies
`PointclassUniformization` on arbitrary types. -/
theorem pointclassUniformization_univ (X : Type u) (Y : Type v) :
    PointclassUniformization (fun _ : Set (X × Y) ↦ True) := by
  classical
  rw [pointclassUniformization_iff]
  intro R _
  let P_star : Set (X × Y) :=
    {p : X × Y | ∃ h : ∃ y : Y, (p.1, y) ∈ R, p.2 = h.choose}
  refine ⟨P_star, trivial, isUniformization_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨x, y⟩ ⟨h, hy⟩
    change y = h.choose at hy
    exact hy ▸ h.choose_spec
  · intro x hx
    exact ⟨hx.choose, hx, rfl⟩
  · rintro x y₁ y₂ ⟨h₁, hy₁⟩ ⟨h₂, hy₂⟩
    change y₁ = h₁.choose at hy₁
    change y₂ = h₂.choose at hy₂
    exact hy₁.trans hy₂.symm

/-- Unconditional positive base case: every binary relation `R ⊆ X × Y` with a countable domain
`X` (in $T_1$ spaces) admits a $\boldsymbol{\Sigma}^1_1$ uniformization. -/
theorem exists_isProjectiveSigma_one_isUniformization_of_countable_left {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T1Space X] [Countable X] [TopologicalSpace Y] [T1Space Y]
    (R : Set (X × Y)) :
    ∃ P_star : Set (X × Y), IsProjectiveSigma 1 P_star ∧ IsUniformization P_star R := by
  classical
  let P_star : Set (X × Y) :=
    ⋃ x : X, if h : ∃ y : Y, (x, y) ∈ R then {(x, h.choose)} else ∅
  have hP_sigma : IsProjectiveSigma 1 P_star := by
    refine IsProjectiveSigma.iUnion fun x ↦ ?_
    by_cases h : ∃ y : Y, (x, y) ∈ R
    · rw [dite_eq_left h]
      exact isClosed_singleton.isProjectiveSigma_one
    · rw [dite_eq_right h]
      exact IsProjectiveSigma.empty 1
  refine ⟨P_star, hP_sigma, isUniformization_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨x, y⟩ hxy
    obtain ⟨x', hx'⟩ := mem_iUnion.mp hxy
    by_cases h : ∃ y' : Y, (x', y') ∈ R
    · rw [dite_eq_left h, mem_singleton_iff] at hx'
      have hEq := Prod.mk.inj hx'
      exact hEq.1.symm ▸ hEq.2.symm ▸ h.choose_spec
    · rw [dite_eq_right h] at hx'
      exact hx'.elim
  · intro x hx
    refine ⟨hx.choose, mem_iUnion.mpr ⟨x, ?_⟩⟩
    rw [dite_eq_left hx]
    exact mem_singleton _
  · intro x y₁ y₂ h₁ h₂
    obtain ⟨x₁, hx₁⟩ := mem_iUnion.mp h₁
    obtain ⟨x₂, hx₂⟩ := mem_iUnion.mp h₂
    by_cases hA : ∃ y : Y, (x₁, y) ∈ R
    · rw [dite_eq_left hA, mem_singleton_iff] at hx₁
      obtain ⟨hx₁_eq, hy₁_eq⟩ := Prod.mk.inj hx₁
      by_cases hB : ∃ y : Y, (x₂, y) ∈ R
      · rw [dite_eq_left hB, mem_singleton_iff] at hx₂
        obtain ⟨hx₂_eq, hy₂_eq⟩ := Prod.mk.inj hx₂
        subst hx₁_eq
        subst hx₂_eq
        exact hy₁_eq.trans hy₂_eq.symm
      · rw [dite_eq_right hB] at hx₂; exact hx₂.elim
    · rw [dite_eq_right hA] at hx₁; exact hx₁.elim

/-- Unconditional positive base case: projective relations with a countable domain `X` (in $T_1$
spaces) always admit a $\boldsymbol{\Sigma}^1_1$ (hence projective) uniformization. -/
theorem pointclassUniformization_isProjectiveSet_of_countable_left {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T1Space X] [Countable X] [TopologicalSpace Y] [T1Space Y] :
    PointclassUniformization (IsProjectiveSet (X := X × Y)) := by
  rw [pointclassUniformization_iff]
  intro R _
  obtain ⟨P_star, hP_sigma, hP_unif⟩ :=
    exists_isProjectiveSigma_one_isUniformization_of_countable_left R
  exact ⟨P_star, ⟨1, le_rfl, hP_sigma⟩, hP_unif⟩

/-- Unconditional positive base case: projective relations with a countable codomain `Y`
(on pseudometrizable spaces) always admit a projective uniformization. -/
theorem pointclassUniformization_isProjectiveSet_of_countable_right {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [T1Space Y] [Countable Y] :
    PointclassUniformization (IsProjectiveSet (X := X × Y)) := by
  classical
  rw [pointclassUniformization_iff]
  intro R hR
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨∅, isProjectiveSet_empty, isUniformization_iff.mpr ⟨empty_subset _, ?_, ?_⟩⟩
    · rintro _ ⟨y, _⟩; exact isEmptyElim y
    · intro _ _ _ h₁; exact h₁.elim
  · obtain ⟨e, he⟩ := exists_surjective_nat Y
    obtain ⟨n, hn, hRn⟩ := hR
    let slice : ℕ → Set (X × Y) := fun k ↦
      (R ∩ (Prod.snd ⁻¹' {e k})) ∩
        ⋂ j : Fin k, (fun p : X × Y ↦ (p.1, e j.val)) ⁻¹' Rᶜ
    let P_star : Set (X × Y) := ⋃ k : ℕ, slice k
    have hslice_proj : ∀ k : ℕ, IsProjectiveSigma (n + 1) (slice k) := fun k ↦ by
      have hR_succ : IsProjectiveSigma (n + 1) R := hRn.mono_succ
      have hEq_closed : IsClosed (Prod.snd ⁻¹' ({e k} : Set Y) : Set (X × Y)) :=
        isClosed_singleton.preimage continuous_snd
      have hEq_succ : IsProjectiveSigma (n + 1) (Prod.snd ⁻¹' ({e k} : Set Y) : Set (X × Y)) :=
        hEq_closed.isProjectiveSigma_one.mono (Nat.le_add_left 1 n)
      have hprev : ∀ j : Fin k,
          IsProjectiveSigma (n + 1) ((fun p : X × Y ↦ (p.1, e j.val)) ⁻¹' Rᶜ) := fun j ↦ by
        have hcont : Continuous (fun p : X × Y ↦ (p.1, e j.val)) :=
          continuous_fst.prodMk continuous_const
        exact (hRn.isProjectivePi_compl.preimage hcont).isProjectiveSigma_succ hn
      exact (hR_succ.inter hEq_succ).inter (IsProjectiveSigma.iInter hprev)
    refine ⟨P_star, ⟨n + 1, Nat.le_add_left 1 n, IsProjectiveSigma.iUnion_nat hslice_proj⟩,
      isUniformization_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rintro p hp
      obtain ⟨k, hk⟩ := mem_iUnion.mp hp
      exact hk.1.1
    · rintro x ⟨y, hxy⟩
      obtain ⟨k₀, hk₀⟩ := he y
      have hex : ∃ k : ℕ, (x, e k) ∈ R := ⟨k₀, hk₀.symm ▸ hxy⟩
      let m := Nat.find hex
      have hm : (x, e m) ∈ R := Nat.find_spec hex
      refine ⟨e m, mem_iUnion.mpr ⟨m, ⟨hm, rfl⟩, mem_iInter.mpr fun j ↦ ?_⟩⟩
      exact Nat.find_min hex j.isLt
    · intro x y₁ y₂ h₁ h₂
      obtain ⟨k₁, ⟨h₁R, h₁eq⟩, h₁min⟩ := mem_iUnion.mp h₁
      obtain ⟨k₂, ⟨h₂R, h₂eq⟩, h₂min⟩ := mem_iUnion.mp h₂
      have hy₁ : y₁ = e k₁ := h₁eq
      have hy₂ : y₂ = e k₂ := h₂eq
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact (mem_iInter.mp h₂min ⟨k₁, hlt⟩ (hy₁ ▸ h₁R)).elim
      · exact hy₁.trans hy₂.symm
      · exact (mem_iInter.mp h₁min ⟨k₂, hgt⟩ (hy₂ ▸ h₂R)).elim

/-- Sharpness counterexample: open subsets of `ℝ × ℕ` fail `PointclassUniformization` (re-exporting
the connectedness obstruction from `BorelUniformization`). -/
theorem not_pointclassUniformization_isOpen_real_nat :
    ¬ PointclassUniformization (IsOpen (X := ℝ × ℕ)) := by
  intro hUnif
  obtain ⟨P, hP_open, hP_no⟩ := exists_isOpen_not_isOpen_uniformization_real_nat
  exact hP_no (pointclassUniformization_iff.mp hUnif P hP_open)

/-- Sharpness counterexample: closed subsets of `ℝ × Bool` fail `PointclassUniformization`
(by connectedness of `ℝ`, applied to `((-∞, 0] × {false}) ∪ ([0, ∞) × {true})`). -/
theorem not_pointclassUniformization_isClosed_real_bool :
    ¬ PointclassUniformization (IsClosed (X := ℝ × Bool)) := by
  intro hUnif
  let R : Set (ℝ × Bool) := (Iic (0 : ℝ) ×ˢ {false}) ∪ (Ici (0 : ℝ) ×ˢ {true})
  have hR_closed : IsClosed R :=
    (isClosed_Iic.prod isClosed_singleton).union (isClosed_Ici.prod isClosed_singleton)
  obtain ⟨P_star, hP_closed, hP_unif⟩ := pointclassUniformization_iff.mp hUnif R hR_closed
  let A : Set ℝ := (fun x : ℝ ↦ (x, false)) ⁻¹' P_star
  let B : Set ℝ := (fun x : ℝ ↦ (x, true)) ⁻¹' P_star
  have hA_closed : IsClosed A := hP_closed.preimage (continuous_id.prodMk continuous_const)
  have hB_closed : IsClosed B := hP_closed.preimage (continuous_id.prodMk continuous_const)
  have hcover : (univ : Set ℝ) ⊆ A ∪ B := by
    intro x _
    have hmem : ∃ b : Bool, (x, b) ∈ R := by
      rcases le_total x 0 with hx | hx
      · exact ⟨false, Or.inl ⟨hx, rfl⟩⟩
      · exact ⟨true, Or.inr ⟨hx, rfl⟩⟩
    obtain ⟨b, hb⟩ := hP_unif.exists_mem hmem
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦
    Bool.false_ne_true (hP_unif.eq_of_mem hxA hxB)
  have hsplit := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
    isPreconnected_univ A B hA_closed hB_closed hcover hdisj
  rcases hsplit with hA | hB
  · have h1A : ((1 : ℝ), false) ∈ P_star := hA (mem_univ (1 : ℝ))
    rcases hP_unif.subset h1A with ⟨hle, _⟩ | ⟨_, hft⟩
    · exact absurd (show (1 : ℝ) ≤ 0 from hle) (by norm_num)
    · exact Bool.false_ne_true hft
  · have hm1B : ((-1 : ℝ), true) ∈ P_star := hB (mem_univ (-1 : ℝ))
    rcases hP_unif.subset hm1B with ⟨_, htf⟩ | ⟨hge, _⟩
    · exact Bool.false_ne_true htf.symm
    · exact absurd (show (0 : ℝ) ≤ -1 from hge) (by norm_num)

/-! ### Equivalence with Cantor space and transfer across Polish spaces -/

private def cantorToBaire (x : ℕ → Bool) : ℕ → ℕ :=
  fun n ↦ if x n then 1 else 0

private def baireToCantorRetract (α : ℕ → ℕ) : ℕ → Bool :=
  fun n ↦ decide (α n ≠ 0)

private lemma continuous_cantorToBaire : Continuous cantorToBaire :=
  continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℕ) else 0)).comp
      (continuous_apply n)

private lemma continuous_baireToCantorRetract : Continuous baireToCantorRetract :=
  continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := fun k : ℕ ↦ decide (k ≠ 0))).comp
      (continuous_apply n)

private lemma baireToCantorRetract_cantorToBaire (x : ℕ → Bool) :
    baireToCantorRetract (cantorToBaire x) = x := by
  funext n
  cases hx : x n <;> simp [baireToCantorRetract, cantorToBaire, hx]

private lemma cantorToBaire_injective : Function.Injective cantorToBaire :=
  Function.LeftInverse.injective baireToCantorRetract_cantorToBaire

private lemma isClosed_range_cantorToBaire : IsClosed (range cantorToBaire) := by
  have hEq : range cantorToBaire = ⋂ n : ℕ, (fun α : ℕ → ℕ ↦ α n) ⁻¹' ({0, 1} : Set ℕ) := by
    ext α
    simp only [mem_range, mem_iInter, mem_preimage, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩ n
      cases x n <;> simp [cantorToBaire]
    · intro h
      refine ⟨baireToCantorRetract α, funext fun n ↦ ?_⟩
      rcases h n with h0 | h1
      · simp [cantorToBaire, baireToCantorRetract, h0]
      · simp [cantorToBaire, baireToCantorRetract, h1]
  rw [hEq]
  exact isClosed_iInter fun n ↦ (isClosed_discrete ({0, 1} : Set ℕ)).preimage (continuous_apply n)

private lemma not_countable_baire : ¬ Countable (ℕ → ℕ) := fun _ ↦ by
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨n, hn⟩ := hf (fun k ↦ f k k + 1)
  exact Nat.succ_ne_self (f n n) (congrFun hn n).symm

private lemma not_countable_cantor : ¬ Countable (ℕ → Bool) := fun _ ↦ by
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k ↦ !(f k k))
  exact Bool.not_ne_self (f n n) (congrFun hn n).symm

private lemma isProjectiveSet_preimage_measurableEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵐ Y) {B : Set Y} (hB : IsProjectiveSet B) :
    IsProjectiveSet (e ⁻¹' B) := by
  obtain ⟨n, hn, hBn⟩ := hB
  let eX : ULift.{v} X ≃ₜ X := Homeomorph.ulift
  let eY : ULift.{u} Y ≃ₜ Y := Homeomorph.ulift
  have _ : PolishSpace (ULift.{v} X) := eX.isClosedEmbedding.polishSpace
  have _ : PolishSpace (ULift.{u} Y) := eY.isClosedEmbedding.polishSpace
  let _ : MeasurableSpace (ULift.{v} X) := borel (ULift.{v} X)
  let _ : MeasurableSpace (ULift.{u} Y) := borel (ULift.{u} Y)
  have _ : BorelSpace (ULift.{v} X) := ⟨rfl⟩
  have _ : BorelSpace (ULift.{u} Y) := ⟨rfl⟩
  have heX_meas : Measurable eX := eX.continuous.measurable
  have heY_symm_meas : Measurable eY.symm := eY.symm.continuous.measurable
  let f : ULift.{v} X → ULift.{u} Y := fun x ↦ eY.symm (e (eX x))
  have hf_meas : Measurable f :=
    heY_symm_meas.comp (e.measurable.comp heX_meas)
  have hB'_proj : IsProjectiveSigma n (eY ⁻¹' B) := hBn.preimage eY.continuous
  have hgraph_meas : MeasurableSet {p : ULift.{v} X × ULift.{u} Y | f p.1 = p.2} :=
    measurableSet_eq_fun (hf_meas.comp measurable_fst) measurable_snd
  have hgraph_proj : IsProjectiveSigma n {p : ULift.{v} X × ULift.{u} Y | f p.1 = p.2} :=
    (MeasurableSet.isProjectiveDelta_one hgraph_meas).1.mono hn
  have hpre_eq : f ⁻¹' (eY ⁻¹' B) =
      Prod.fst '' ({p : ULift.{v} X × ULift.{u} Y | f p.1 = p.2} ∩ Prod.snd ⁻¹' (eY ⁻¹' B)) := by
    ext x
    simp only [mem_preimage, mem_image, mem_inter_iff, mem_ofPred_eq, Prod.exists]
    exact ⟨fun hx ↦ ⟨x, f x, ⟨rfl, hx⟩, rfl⟩, fun ⟨_, _, ⟨hfx, hB'⟩, hx⟩ ↦ hx ▸ hfx ▸ hB'⟩
  have hpre_proj : IsProjectiveSigma n (f ⁻¹' (eY ⁻¹' B)) := by
    rw [hpre_eq]
    exact (hgraph_proj.inter (hB'_proj.preimage continuous_snd)).fst_image_of_polish
  have hpull_eq : eX.symm ⁻¹' (f ⁻¹' (eY ⁻¹' B)) = e ⁻¹' B := by
    ext x
    simp [f, eX, eY]
  exact ⟨n, hn, hpull_eq ▸ hpre_proj.preimage eX.symm.continuous⟩

/-- Under `ProjectiveUniformization` on Baire space, every projective relation on Cantor space
`(ℕ → Bool) × (ℕ → Bool)` admits a projective uniformization. -/
theorem ProjectiveUniformization.pointclassUniformization_cantor
    (hUnif : ProjectiveUniformization) :
    PointclassUniformization (IsProjectiveSet (X := (ℕ → Bool) × (ℕ → Bool))) := by
  refine PointclassUniformization.of_injective_map cantorToBaire_injective cantorToBaire_injective
    ?_ ?_ (projectiveUniformization_def ▸ hUnif)
  · intro R ⟨n, hn, hRn⟩
    have hEq : Prod.map cantorToBaire cantorToBaire '' R =
        (range cantorToBaire ×ˢ range cantorToBaire) ∩
          (Prod.map baireToCantorRetract baireToCantorRetract ⁻¹' R) := by
      ext ⟨α, β⟩
      simp only [mem_image, mem_inter_iff, mem_prod, mem_range, mem_preimage, Prod.exists,
        Prod.map_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨x, y, hxy, rfl, rfl⟩
        exact ⟨⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩, by
          simpa [baireToCantorRetract_cantorToBaire] using hxy⟩
      · rintro ⟨⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩, hxy⟩
        exact ⟨x, y, by simpa [baireToCantorRetract_cantorToBaire] using hxy, rfl, rfl⟩
    rw [hEq]
    have hclosed : IsClosed (range cantorToBaire ×ˢ range cantorToBaire) :=
      isClosed_range_cantorToBaire.prod isClosed_range_cantorToBaire
    have hcont : Continuous (Prod.map baireToCantorRetract baireToCantorRetract) :=
      continuous_baireToCantorRetract.prodMap continuous_baireToCantorRetract
    exact ⟨n, hn, (hclosed.isProjectiveSigma_one.mono hn).inter (hRn.preimage hcont)⟩
  · intro Q hQ
    exact hQ.preimage (continuous_cantorToBaire.prodMap continuous_cantorToBaire)

/-- `ProjectiveUniformization` on Baire space is equivalent to projective uniformization on Cantor
space `(ℕ → Bool) × (ℕ → Bool)`. -/
theorem projectiveUniformization_iff_cantor :
    ProjectiveUniformization ↔
      PointclassUniformization (IsProjectiveSet (X := (ℕ → Bool) × (ℕ → Bool))) := by
  refine ⟨ProjectiveUniformization.pointclassUniformization_cantor, fun hCantor ↦ ?_⟩
  rw [projectiveUniformization_def]
  let e : (ℕ → ℕ) ≃ᵐ (ℕ → Bool) :=
    PolishSpace.measurableEquivOfNotCountable not_countable_baire not_countable_cantor
  refine PointclassUniformization.of_injective_map e.injective e.injective ?_ ?_ hCantor
  · intro R hR
    have hEq : Prod.map e e '' R = (e.prodCongr e).symm ⁻¹' R := by
      ext ⟨x, y⟩
      simp only [mem_image, mem_preimage, Prod.exists, Prod.map_apply, Prod.mk.injEq]
      refine ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ?_,
        fun h ↦ ⟨e.symm x, e.symm y, h, e.apply_symm_apply x, e.apply_symm_apply y⟩⟩
      change (e.symm x, e.symm y) ∈ R
      rw [← ha, ← hb, e.symm_apply_apply, e.symm_apply_apply]
      exact hab
    rw [hEq]
    exact isProjectiveSet_preimage_measurableEquiv (e.prodCongr e).symm hR
  · intro Q hQ
    exact isProjectiveSet_preimage_measurableEquiv (e.prodCongr e) hQ

/-- Under `ProjectiveUniformization`, every projective relation on any product `X × Y` of Polish
spaces (across arbitrary universes `Type u` and `Type v`) admits a projective uniformization. -/
theorem ProjectiveUniformization.pointclassUniformization_of_polish {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
    (hUnif : ProjectiveUniformization) :
    PointclassUniformization (IsProjectiveSet (X := X × Y)) := by
  by_cases hX : Countable X
  · exact pointclassUniformization_isProjectiveSet_of_countable_left
  · by_cases hY : Countable Y
    · exact pointclassUniformization_isProjectiveSet_of_countable_right
    · let _ : MeasurableSpace X := borel X
      let _ : MeasurableSpace Y := borel Y
      have _ : BorelSpace X := ⟨rfl⟩
      have _ : BorelSpace Y := ⟨rfl⟩
      let eX : X ≃ᵐ (ℕ → ℕ) :=
        PolishSpace.measurableEquivOfNotCountable hX not_countable_baire
      let eY : Y ≃ᵐ (ℕ → ℕ) :=
        PolishSpace.measurableEquivOfNotCountable hY not_countable_baire
      refine PointclassUniformization.of_injective_map eX.injective eY.injective ?_ ?_
        (projectiveUniformization_def ▸ hUnif)
      · intro R hR
        have hEq : Prod.map eX eY '' R = (eX.prodCongr eY).symm ⁻¹' R := by
          ext ⟨α, β⟩
          simp only [mem_image, mem_preimage, Prod.exists, Prod.map_apply, Prod.mk.injEq]
          refine ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ?_,
            fun h ↦ ⟨eX.symm α, eY.symm β, h, eX.apply_symm_apply α, eY.apply_symm_apply β⟩⟩
          change (eX.symm α, eY.symm β) ∈ R
          rw [← ha, ← hb, eX.symm_apply_apply, eY.symm_apply_apply]
          exact hab
        rw [hEq]
        exact isProjectiveSet_preimage_measurableEquiv (eX.prodCongr eY).symm hR
      · intro Q hQ
        exact isProjectiveSet_preimage_measurableEquiv (eX.prodCongr eY) hQ

/-- Under `ProjectiveUniformization`, every total projective relation on any product `X × Y` of
Polish spaces (across arbitrary universes `Type u` and `Type v`) is uniformized by a function with
projective graph. -/
theorem ProjectiveUniformization.exists_fun_of_polish {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
    (hUnif : ProjectiveUniformization) {R : Set (X × Y)} (hR : IsProjectiveSet R)
    (htot : ∀ x : X, ∃ y : Y, (x, y) ∈ R) :
    ∃ g : X → Y, IsProjectiveSet {p : X × Y | g p.1 = p.2} ∧ ∀ x : X, (x, g x) ∈ R :=
  (hUnif.pointclassUniformization_of_polish (X := X) (Y := Y)).exists_fun_of_forall_exists
    hR htot

/-- Under `ProjectiveUniformization`, every total projective relation on Baire space
`(ℕ → ℕ) × (ℕ → ℕ)` is uniformized by a function with projective graph. -/
theorem ProjectiveUniformization.exists_fun_baire (hUnif : ProjectiveUniformization)
    {R : Set ((ℕ → ℕ) × (ℕ → ℕ))} (hR : IsProjectiveSet R)
    (htot : ∀ x : ℕ → ℕ, ∃ y : ℕ → ℕ, (x, y) ∈ R) :
    ∃ g : (ℕ → ℕ) → (ℕ → ℕ),
      IsProjectiveSet {p : (ℕ → ℕ) × (ℕ → ℕ) | g p.1 = p.2} ∧ ∀ x : ℕ → ℕ, (x, g x) ∈ R :=
  (projectiveUniformization_def ▸ hUnif).exists_fun_of_forall_exists hR htot

/-- Under `ProjectiveUniformization`, every total projective relation on Cantor space
`(ℕ → Bool) × (ℕ → Bool)` is uniformized by a function with projective graph. -/
theorem ProjectiveUniformization.exists_fun_cantor (hUnif : ProjectiveUniformization)
    {R : Set ((ℕ → Bool) × (ℕ → Bool))} (hR : IsProjectiveSet R)
    (htot : ∀ x : ℕ → Bool, ∃ y : ℕ → Bool, (x, y) ∈ R) :
    ∃ g : (ℕ → Bool) → (ℕ → Bool),
      IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | g p.1 = p.2} ∧ ∀ x : ℕ → Bool, (x, g x) ∈ R :=
  hUnif.pointclassUniformization_cantor.exists_fun_of_forall_exists hR htot

end Descriptive
