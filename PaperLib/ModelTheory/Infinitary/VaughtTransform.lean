module

public import Mathlib.ModelTheory.Complexity
public import TauCeti.ModelTheory.RelationalConfiguration.Isomorphism
public import TauCeti.ModelTheory.RelationalConfiguration.ModelsOf
public import TauCeti.Topology.Algebra.Group.Perm

import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.ModelTheory.Syntax

/-!
# Boldface Borel Hierarchy, Permutation Cylinders, and Vaught's Baire-Category Transforms

This module develops the descriptive-set-theoretic infrastructure underlying the invariant Borel
model theory of countable relational structures (`L_{ω₁ω}` and the López–Escobar theorem):

1. **Boldface Borel pointclasses (`TopologicalSpace.IsBorelSigma`, `TopologicalSpace.IsBorelPi`)**:
   transfinite inductive $\boldsymbol{\Sigma}^0_\alpha$ and $\boldsymbol{\Pi}^0_\alpha$ pointclasses
   indexed by countable ordinals $\alpha \ge 1$ (`Ordinal.{0}`), including duality, level-$1$
   identifications with open and closed sets, countable union/intersection and continuous-preimage
   closure, $F_\sigma$ representation of open sets and strict-predecessor $\boldsymbol{\Pi}^0_\beta$
   level decomposition (`IsBorelSigma.exists_eq_iUnion_isBorelPi_lt`) together with finite
   intersection/union closure on pseudometrizable spaces, exhaustion of the Borel $\sigma$-algebra
   strictly below $\omega_1$ (`measurableSet_iff_exists_lt_omega_one_isBorelSigma`), and a concrete
   separation witness on Cantor space `ℕ → Bool`.
2. **Permutation cylinders (`Equiv.Perm.cylinder`) and formula evaluation sets**:
   clopen tuple-stabilizer cosets $\{g \in \mathrm{Sym}(\mathbb{N}) \mid \forall i,\, g(i) = u(i)\}$
   inside the Polish group `Equiv.Perm ℕ`, nonemptiness iff `Function.Injective u`, Polish and Baire
   subspace instances, refinement by appended cylinders
   (`Equiv.Perm.exists_append_cylinder_subset`),
   and equivariant formula evaluation sets (`TauCeti.RelationalConfiguration.evalModelsOf`).
3. **Vaught's Baire-category transforms (`vaughtStar`, `vaughtDelta`)**:
   comeager ($B^{*u}$) and nonmeager ($B^{\Delta u}$) transforms along `Equiv.Perm.cylinder u` on
   `RelationalConfiguration L ℕ`, De Morgan duality, countable intersection/union commutation, open
   evaluation (`mem_vaughtDelta_of_isOpen_iff`), Baire-category localization to an extended tuple
   (`mem_vaughtDelta_iff_exists_vaughtStar_of_borel`, `mem_vaughtDelta_iff_exists_vaughtStar`),
   and fixed-point invariance on isomorphism-invariant classes (`vaughtStar_elim0_eq_self`,
   `vaughtDelta_elim0_eq_self`).

## Main declarations

- `TopologicalSpace.IsBorelSigma`, `TopologicalSpace.IsBorelPi`,
  `TopologicalSpace.isBorelSigma_one_iff`, `TopologicalSpace.isBorelPi_one_iff`,
  `TopologicalSpace.IsOpen.exists_eq_iUnion_isClosed`,
  `TopologicalSpace.IsBorelSigma.exists_eq_iUnion_isBorelPi_lt`,
  `TopologicalSpace.IsBorelSigma.inter`, `TopologicalSpace.IsBorelPi.union`,
  `TopologicalSpace.measurableSet_iff_exists_lt_omega_one_isBorelSigma`
- `TopologicalSpace.cantorFalseSingleton_isBorelPi_one`,
  `TopologicalSpace.cantorFalseSingleton_isBorelSigma_two`,
  `TopologicalSpace.not_cantorFalseSingleton_isBorelSigma_one`
- `Equiv.Perm.cylinder`, `Equiv.Perm.isClopen_cylinder`, `Equiv.Perm.cylinder_nonempty_iff`,
  `Equiv.Perm.instPolishSpaceCylinder`, `Equiv.Perm.instBaireSpaceCylinder`,
  `Equiv.Perm.exists_append_cylinder_subset`
- `TauCeti.RelationalConfiguration.evalModelsOf`,
  `TauCeti.RelationalConfiguration.smul_evalModelsOf`,
  `TauCeti.RelationalConfiguration.isClopen_evalModelsOf_of_isQF`
- `TauCeti.RelationalConfiguration.vaughtStar`, `TauCeti.RelationalConfiguration.vaughtDelta`,
  `TauCeti.RelationalConfiguration.mem_vaughtDelta_of_isOpen_iff`,
  `TauCeti.RelationalConfiguration.mem_vaughtDelta_iff_exists_vaughtStar_of_borel`,
  `TauCeti.RelationalConfiguration.mem_vaughtDelta_iff_exists_vaughtStar`,
  `TauCeti.RelationalConfiguration.vaughtStar_elim0_eq_self`,
  `TauCeti.RelationalConfiguration.vaughtDelta_elim0_eq_self`
-/

@[expose] public section

universe u v w uι

/-! ### 1. Boldface Borel Hierarchy -/

namespace TopologicalSpace

open Set Filter Topology
open scoped Ordinal

section General

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The boldface Borel pointclass $\boldsymbol{\Sigma}^0_\alpha$ ($\alpha \ge 1$ in `Ordinal.{0}`)
on a topological space `X`: generated from open sets at levels $\alpha \ge 1$ by complements from
strictly lower positive levels $\beta < \alpha$, countable unions indexed by `ℕ`, and upward level
monotonicity. -/
inductive IsBorelSigma : Ordinal.{0} → Set X → Prop
  /-- Every open set belongs to $\boldsymbol{\Sigma}^0_\alpha$ for $\alpha \ge 1$. -/
  | isOpen {α : Ordinal.{0}} (hα : 1 ≤ α) {U : Set X} (hU : IsOpen U) : IsBorelSigma α U
  /-- The complement of a $\boldsymbol{\Sigma}^0_\beta$ set ($1 \le \beta < \alpha$) belongs to
  $\boldsymbol{\Sigma}^0_\alpha$. -/
  | compl_lt {β α : Ordinal.{0}} (hβ : 1 ≤ β) (hβα : β < α) {B : Set X} :
      IsBorelSigma β B → IsBorelSigma α Bᶜ
  /-- Countable unions preserve $\boldsymbol{\Sigma}^0_\alpha$. -/
  | iUnion {α : Ordinal.{0}} {f : ℕ → Set X} :
      (∀ n, IsBorelSigma α (f n)) → IsBorelSigma α (⋃ n, f n)
  /-- Cumulative upward monotonicity in the ordinal level. -/
  | mono {β α : Ordinal.{0}} (hβα : β ≤ α) {B : Set X} :
      IsBorelSigma β B → IsBorelSigma α B

/-- The dual boldface Borel pointclass $\boldsymbol{\Pi}^0_\alpha$ on a topological space `X`:
a set $C \subseteq X$ belongs to $\boldsymbol{\Pi}^0_\alpha$ when its complement $C^{\mathsf{c}}$
belongs to $\boldsymbol{\Sigma}^0_\alpha$. -/
def IsBorelPi (α : Ordinal.{0}) (C : Set X) : Prop :=
  IsBorelSigma α Cᶜ

/-- Definitional unfolding of `IsBorelPi`. -/
theorem isBorelPi_def (α : Ordinal.{0}) (C : Set X) : IsBorelPi α C = IsBorelSigma α Cᶜ := rfl

/-- A set belongs to $\boldsymbol{\Pi}^0_\alpha$ iff its complement belongs to
$\boldsymbol{\Sigma}^0_\alpha$. -/
@[grind =]
theorem isBorelPi_iff {α : Ordinal.{0}} {C : Set X} : IsBorelPi α C ↔ IsBorelSigma α Cᶜ := Iff.rfl

/-- Complement duality: $B^{\mathsf{c}} \in \boldsymbol{\Pi}^0_\alpha$ iff
$B \in \boldsymbol{\Sigma}^0_\alpha$. -/
@[simp]
theorem isBorelPi_compl_iff {α : Ordinal.{0}} {B : Set X} : IsBorelPi α Bᶜ ↔ IsBorelSigma α B := by
  rw [isBorelPi_iff, compl_compl]

/-- Complement duality: $C^{\mathsf{c}} \in \boldsymbol{\Sigma}^0_\alpha$ iff
$C \in \boldsymbol{\Pi}^0_\alpha$. -/
@[simp]
theorem isBorelSigma_compl_iff_isBorelPi {α : Ordinal.{0}} {C : Set X} :
    IsBorelSigma α Cᶜ ↔ IsBorelPi α C := Iff.rfl

/-- Every boldface $\boldsymbol{\Sigma}^0_\alpha$ membership has level $1 \le \alpha$. -/
theorem IsBorelSigma.one_le {α : Ordinal.{0}} {B : Set X} (h : IsBorelSigma α B) : 1 ≤ α := by
  induction h with
  | isOpen hα _ => exact hα
  | compl_lt hβ hβα _ _ => exact hβ.trans hβα.le
  | iUnion _ ih => exact ih 0
  | mono hβα _ ih => exact ih.trans hβα

/-- No set belongs to $\boldsymbol{\Sigma}^0_0$. -/
@[simp]
theorem not_isBorelSigma_zero {B : Set X} : ¬ IsBorelSigma 0 B :=
  fun h ↦ not_le_of_gt zero_lt_one h.one_le

/-- Every boldface $\boldsymbol{\Pi}^0_\alpha$ membership has level $1 \le \alpha$. -/
theorem IsBorelPi.one_le {α : Ordinal.{0}} {C : Set X} (h : IsBorelPi α C) : 1 ≤ α :=
  (isBorelPi_iff.mp h).one_le

/-- No set belongs to $\boldsymbol{\Pi}^0_0$. -/
@[simp]
theorem not_isBorelPi_zero {C : Set X} : ¬ IsBorelPi 0 C :=
  fun h ↦ not_le_of_gt zero_lt_one h.one_le

/-- At level $1$, $\boldsymbol{\Sigma}^0_1$ coincides with the open sets. -/
@[simp]
theorem isBorelSigma_one_iff {U : Set X} : IsBorelSigma 1 U ↔ IsOpen U := by
  refine ⟨fun h ↦ ?_, IsBorelSigma.isOpen le_rfl⟩
  have key : ∀ {α : Ordinal.{0}} {V : Set X}, IsBorelSigma α V → α ≤ 1 → IsOpen V := by
    intro α V hV
    induction hV with
    | isOpen _ hU => exact fun _ ↦ hU
    | compl_lt hβ hβα _ _ =>
      exact fun hα1 ↦ absurd (hβ.trans_lt (hβα.trans_le hα1)) (lt_irrefl 1)
    | iUnion _ ih => exact fun hα1 ↦ isOpen_iUnion fun n ↦ ih n hα1
    | mono hβα _ ih => exact fun hα1 ↦ ih (hβα.trans hα1)
  exact key h le_rfl

/-- At level $1$, $\boldsymbol{\Pi}^0_1$ coincides with the closed sets. -/
@[simp]
theorem isBorelPi_one_iff {C : Set X} : IsBorelPi 1 C ↔ IsClosed C := by
  rw [isBorelPi_iff, isBorelSigma_one_iff, isOpen_compl_iff]

/-- The empty set belongs to $\boldsymbol{\Sigma}^0_\alpha$ for every $\alpha \ge 1$. -/
theorem IsBorelSigma.empty {α : Ordinal.{0}} (hα : 1 ≤ α) : IsBorelSigma α (∅ : Set X) :=
  .isOpen hα isOpen_empty

/-- The whole space belongs to $\boldsymbol{\Sigma}^0_\alpha$ for every $\alpha \ge 1$. -/
theorem IsBorelSigma.univ {α : Ordinal.{0}} (hα : 1 ≤ α) : IsBorelSigma α (Set.univ : Set X) :=
  .isOpen hα isOpen_univ

/-- The empty set belongs to $\boldsymbol{\Pi}^0_\alpha$ for every $\alpha \ge 1$. -/
theorem IsBorelPi.empty {α : Ordinal.{0}} (hα : 1 ≤ α) : IsBorelPi α (∅ : Set X) := by
  rw [isBorelPi_iff, compl_empty]; exact .univ hα

/-- The whole space belongs to $\boldsymbol{\Pi}^0_\alpha$ for every $\alpha \ge 1$. -/
theorem IsBorelPi.univ {α : Ordinal.{0}} (hα : 1 ≤ α) : IsBorelPi α (Set.univ : Set X) := by
  rw [isBorelPi_iff, compl_univ]; exact .empty hα

/-- Every closed set belongs to $\boldsymbol{\Pi}^0_\alpha$ for $\alpha \ge 1$. -/
theorem _root_.IsClosed.isBorelPi {α : Ordinal.{0}} (hα : 1 ≤ α) {C : Set X} (hC : IsClosed C) :
    IsBorelPi α C :=
  isBorelPi_iff.mpr (.isOpen hα hC.isOpen_compl)

/-- Every clopen set belongs to $\boldsymbol{\Sigma}^0_\alpha$ for $\alpha \ge 1$. -/
theorem _root_.IsClopen.isBorelSigma {α : Ordinal.{0}} (hα : 1 ≤ α) {B : Set X} (hB : IsClopen B) :
    IsBorelSigma α B :=
  .isOpen hα hB.isOpen

/-- Every clopen set belongs to $\boldsymbol{\Pi}^0_\alpha$ for $\alpha \ge 1$. -/
theorem _root_.IsClopen.isBorelPi {α : Ordinal.{0}} (hα : 1 ≤ α) {B : Set X} (hB : IsClopen B) :
    IsBorelPi α B :=
  hB.isClosed.isBorelPi hα

/-- Binary unions preserve $\boldsymbol{\Sigma}^0_\alpha$. -/
theorem IsBorelSigma.union {α : Ordinal.{0}} {A B : Set X} (hA : IsBorelSigma α A)
    (hB : IsBorelSigma α B) : IsBorelSigma α (A ∪ B) := by
  have heq : A ∪ B = ⋃ n : ℕ, if n = 0 then A else B := by
    ext x; simp only [mem_union, mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨0, hx⟩) (fun hx ↦ ⟨1, hx⟩),
      fun ⟨n, hn⟩ ↦ by split_ifs at hn <;> [exact Or.inl hn; exact Or.inr hn]⟩
  rw [heq]; refine .iUnion fun n ↦ ?_; split_ifs <;> assumption

/-- Binary intersections preserve $\boldsymbol{\Pi}^0_\alpha$. -/
theorem IsBorelPi.inter {α : Ordinal.{0}} {A B : Set X} (hA : IsBorelPi α A) (hB : IsBorelPi α B) :
    IsBorelPi α (A ∩ B) := by
  rw [isBorelPi_iff, compl_inter]; exact (isBorelPi_iff.mp hA).union (isBorelPi_iff.mp hB)

/-- Countable intersections preserve $\boldsymbol{\Pi}^0_\alpha$. -/
theorem IsBorelPi.iInter {α : Ordinal.{0}} {C : ℕ → Set X} (hC : ∀ n, IsBorelPi α (C n)) :
    IsBorelPi α (⋂ n, C n) := by
  rw [isBorelPi_iff, compl_iInter]; exact .iUnion fun n ↦ isBorelPi_iff.mp (hC n)

/-- Cumulative upward monotonicity for $\boldsymbol{\Pi}^0_\alpha$. -/
theorem IsBorelPi.mono {β α : Ordinal.{0}} (hβα : β ≤ α) {C : Set X} (hC : IsBorelPi β C) :
    IsBorelPi α C :=
  isBorelPi_iff.mpr ((isBorelPi_iff.mp hC).mono hβα)

/-- Every $\boldsymbol{\Sigma}^0_\beta$ set ($1 \le \beta < \alpha$) belongs to
$\boldsymbol{\Pi}^0_\alpha$. -/
theorem IsBorelPi.of_isBorelSigma_lt {β α : Ordinal.{0}} (hβ : 1 ≤ β) (hβα : β < α) {B : Set X}
    (hB : IsBorelSigma β B) : IsBorelPi α B :=
  isBorelPi_iff.mpr (.compl_lt hβ hβα hB)

/-- Every $\boldsymbol{\Pi}^0_\beta$ set ($1 \le \beta < \alpha$) belongs to
$\boldsymbol{\Sigma}^0_\alpha$. -/
theorem IsBorelSigma.of_isBorelPi_lt {β α : Ordinal.{0}} (hβ : 1 ≤ β) (hβα : β < α) {C : Set X}
    (hC : IsBorelPi β C) : IsBorelSigma α C := by
  simpa only [compl_compl] using IsBorelSigma.compl_lt hβ hβα (isBorelPi_iff.mp hC)

/-- Continuous preimages preserve $\boldsymbol{\Sigma}^0_\alpha$. -/
theorem IsBorelSigma.preimage {α : Ordinal.{0}} {B : Set Y} (hB : IsBorelSigma α B) {f : X → Y}
    (hf : Continuous f) : IsBorelSigma α (f ⁻¹' B) := by
  induction hB with
  | isOpen hα hU => exact .isOpen hα (hU.preimage hf)
  | compl_lt hβ hβα _ ih => exact .compl_lt hβ hβα ih
  | iUnion _ ih => rw [preimage_iUnion]; exact .iUnion ih
  | mono hβα _ ih => exact .mono hβα ih

/-- Continuous preimages preserve $\boldsymbol{\Pi}^0_\alpha$. -/
theorem IsBorelPi.preimage {α : Ordinal.{0}} {C : Set Y} (hC : IsBorelPi α C) {f : X → Y}
    (hf : Continuous f) : IsBorelPi α (f ⁻¹' C) :=
  isBorelPi_iff.mpr ((isBorelPi_iff.mp hC).preimage hf)

end General

section Metrizable

variable {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]

/-- In a pseudometrizable space, every open set is an $F_\sigma$ set: a countable union of closed
sets. -/
theorem _root_.IsOpen.exists_eq_iUnion_isClosed {U : Set X} (hU : IsOpen U) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ U = ⋃ n, F n := by
  obtain ⟨V, hVo, hUc⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
  refine ⟨fun n ↦ (V n)ᶜ, fun n ↦ (hVo n).isClosed_compl, ?_⟩
  rw [← compl_compl U, hUc, compl_iInter]

/-- **Level Decomposition of Boldface $\boldsymbol{\Sigma}^0_\alpha$ Sets**: in a pseudometrizable
space, for every ordinal $1 < \alpha$, any $B \in \boldsymbol{\Sigma}^0_\alpha$ decomposes as a
countable union $B = \bigcup_{n \in \mathbb{N}} C_n$ of sets $C_n \in \boldsymbol{\Pi}^0_{\beta_n}$
at strictly smaller positive levels $1 \le \beta_n < \alpha$. -/
theorem IsBorelSigma.exists_eq_iUnion_isBorelPi_lt {α : Ordinal.{0}} (hα : 1 < α) {B : Set X}
    (hB : IsBorelSigma α B) :
    ∃ (β : ℕ → Ordinal.{0}) (C : ℕ → Set X),
      (∀ n, 1 ≤ β n ∧ β n < α ∧ IsBorelPi (β n) (C n)) ∧ B = ⋃ n, C n := by
  have key : ∀ {γ : Ordinal.{0}} {S : Set X}, IsBorelSigma γ S → ∀ δ : Ordinal.{0},
      γ ≤ δ → 1 < δ →
      ∃ (β : ℕ → Ordinal.{0}) (C : ℕ → Set X),
        (∀ n, 1 ≤ β n ∧ β n < δ ∧ IsBorelPi (β n) (C n)) ∧ S = ⋃ n, C n := by
    intro γ S hS
    induction hS with
    | isOpen _ hU =>
      intro δ _ hδ
      obtain ⟨F, hFc, rfl⟩ := hU.exists_eq_iUnion_isClosed
      exact ⟨fun _ ↦ 1, F, fun n ↦ ⟨le_rfl, hδ, isBorelPi_one_iff.mpr (hFc n)⟩, rfl⟩
    | compl_lt hβ₀ hβ₀γ hB₀ _ =>
      intro δ hγδ _
      exact ⟨fun _ ↦ _, fun _ ↦ _,
        fun _ ↦ ⟨hβ₀, hβ₀γ.trans_le hγδ, isBorelPi_compl_iff.mpr hB₀⟩, (iUnion_const _).symm⟩
    | iUnion _ ih =>
      intro δ hγδ hδ
      choose β C hC heq using fun n ↦ ih n δ hγδ hδ
      let e := Nat.pairEquiv
      refine ⟨fun k ↦ β (e.symm k).1 (e.symm k).2, fun k ↦ C (e.symm k).1 (e.symm k).2,
        fun k ↦ hC (e.symm k).1 (e.symm k).2, ?_⟩
      ext x; simp only [heq, mem_iUnion]
      exact ⟨fun ⟨n, m, hnm⟩ ↦ ⟨e (n, m), by simpa only [Equiv.symm_apply_apply] using hnm⟩,
        fun ⟨k, hk⟩ ↦ ⟨(e.symm k).1, (e.symm k).2, hk⟩⟩
    | mono hβ₀γ _ ih => exact fun δ hγδ hδ ↦ ih δ (hβ₀γ.trans hγδ) hδ
  exact key hB α le_rfl hα

/-- Finite intersections preserve $\boldsymbol{\Sigma}^0_\alpha$ in any pseudometrizable space. -/
theorem IsBorelSigma.inter {α : Ordinal.{0}} {A B : Set X} (hA : IsBorelSigma α A)
    (hB : IsBorelSigma α B) : IsBorelSigma α (A ∩ B) := by
  rcases hA.one_le.eq_or_lt with rfl | hlt
  · rw [isBorelSigma_one_iff] at hA hB ⊢; exact hA.inter hB
  · obtain ⟨βA, CA, hCA, rfl⟩ := hA.exists_eq_iUnion_isBorelPi_lt hlt
    obtain ⟨βB, CB, hCB, rfl⟩ := hB.exists_eq_iUnion_isBorelPi_lt hlt
    let e := Nat.pairEquiv
    have heq : (⋃ n, CA n) ∩ (⋃ m, CB m) = ⋃ k : ℕ, CA (e.symm k).1 ∩ CB (e.symm k).2 := by
      ext x; simp only [mem_inter_iff, mem_iUnion]
      exact ⟨fun ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ ↦
          ⟨e (n, m), by simpa only [Equiv.symm_apply_apply] using And.intro hn hm⟩,
        fun ⟨k, hk1, hk2⟩ ↦ ⟨⟨(e.symm k).1, hk1⟩, ⟨(e.symm k).2, hk2⟩⟩⟩
    rw [heq]; refine .iUnion fun k ↦ ?_
    set n := (e.symm k).1; set m := (e.symm k).2
    exact .of_isBorelPi_lt ((hCA n).1.trans (le_max_left _ _)) (max_lt (hCA n).2.1 (hCB m).2.1)
      (((hCA n).2.2.mono (le_max_left _ _)).inter ((hCB m).2.2.mono (le_max_right _ _)))

/-- Finite unions preserve $\boldsymbol{\Pi}^0_\alpha$ in any pseudometrizable space. -/
theorem IsBorelPi.union {α : Ordinal.{0}} {A B : Set X} (hA : IsBorelPi α A) (hB : IsBorelPi α B) :
    IsBorelPi α (A ∪ B) := by
  rw [isBorelPi_iff, compl_union]; exact (isBorelPi_iff.mp hA).inter (isBorelPi_iff.mp hB)

end Metrizable

section Measurable

variable {X : Type*} [TopologicalSpace X]

/-- Every $\boldsymbol{\Sigma}^0_\alpha$ set is Borel measurable whenever open sets are
measurable. -/
theorem IsBorelSigma.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X] {α : Ordinal.{0}}
    {B : Set X} (hB : IsBorelSigma α B) : MeasurableSet B := by
  induction hB with
  | isOpen _ hU => exact hU.measurableSet
  | compl_lt _ _ _ ih => exact ih.compl
  | iUnion _ ih => exact .iUnion ih
  | mono _ _ ih => exact ih

/-- Every $\boldsymbol{\Pi}^0_\alpha$ set is Borel measurable whenever open sets are measurable. -/
theorem IsBorelPi.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X] {α : Ordinal.{0}}
    {C : Set X} (hC : IsBorelPi α C) : MeasurableSet C := by
  rw [← compl_compl C]; exact (isBorelPi_iff.mp hC).measurableSet.compl

/-- **Borel $\sigma$-Algebra Exhaustiveness**: in a `BorelSpace X`, the Borel measurable subsets are
precisely the sets belonging to $\boldsymbol{\Sigma}^0_\alpha$ at some countable ordinal level
$1 \le \alpha < \omega_1$. -/
theorem measurableSet_iff_exists_lt_omega_one_isBorelSigma [MeasurableSpace X] [BorelSpace X]
    {B : Set X} :
    MeasurableSet B ↔ ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < ω₁ ∧ IsBorelSigma α B := by
  refine ⟨fun hB ↦ ?_, fun ⟨_, _, _, h⟩ ↦ h.measurableSet⟩
  induction B, hB using MeasurableSet.induction_on_open with
  | isOpen U hU =>
    exact ⟨1, le_rfl, Ordinal.one_lt_omega0.trans_le (Ordinal.omega0_le_omega 1),
      .isOpen le_rfl hU⟩
  | compl s _ ihs =>
    obtain ⟨α, hα1, hαω, hs⟩ := ihs
    exact ⟨Order.succ α, hα1.trans (Order.le_succ α),
      (Cardinal.isSuccLimit_omega 1).succ_lt hαω, .compl_lt hα1 (Order.lt_succ α) hs⟩
  | iUnion f _ _ ihf =>
    choose α hα1 hαω hf using ihf
    exact ⟨⨆ n : ℕ, α n, (hα1 0).trans (Ordinal.le_iSup α 0), Ordinal.iSup_lt_omega_one hαω,
      .iUnion fun n ↦ (hf n).mono (Ordinal.le_iSup α n)⟩

end Measurable

section Witness

/-- Positive $\boldsymbol{\Pi}^0_1$ witness on the nontrivial Polish Cantor space `ℕ → Bool`: the
singleton `{fun _ ↦ false}` is closed, hence $\boldsymbol{\Pi}^0_1$. -/
theorem cantorFalseSingleton_isBorelPi_one :
    IsBorelPi 1 ({fun _ : ℕ ↦ false} : Set (ℕ → Bool)) :=
  isBorelPi_one_iff.mpr isClosed_singleton

/-- Strict level-$2$ witness on Cantor space `ℕ → Bool`: `{fun _ ↦ false}` belongs to
$\boldsymbol{\Sigma}^0_2$. -/
theorem cantorFalseSingleton_isBorelSigma_two :
    IsBorelSigma 2 ({fun _ : ℕ ↦ false} : Set (ℕ → Bool)) :=
  .of_isBorelPi_lt le_rfl one_lt_two cantorFalseSingleton_isBorelPi_one

/-- Negative separation witness on Cantor space `ℕ → Bool`: `{fun _ ↦ false}` is not open, hence
does not belong to $\boldsymbol{\Sigma}^0_1$. -/
theorem not_cantorFalseSingleton_isBorelSigma_one :
    ¬ IsBorelSigma 1 ({fun _ : ℕ ↦ false} : Set (ℕ → Bool)) := by
  rw [isBorelSigma_one_iff]
  intro hopen
  rw [isOpen_pi_iff] at hopen
  obtain ⟨I, u, hu, hsub⟩ := hopen (fun _ ↦ false) rfl
  let x : ℕ → Bool := fun n ↦ if n ∈ I then false else true
  have hx : x ∈ Set.pi (↑I) u := fun n hn ↦ by
    have hfn : (fun _ : ℕ ↦ false) n ∈ u n := (hu n hn).2
    simpa only [x, Finset.mem_coe.mp hn, ↓reduceIte] using hfn
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset I
  have hxm : x m = false := congrFun (hsub hx) m
  simp [x, hm] at hxm

end Witness

end TopologicalSpace

/-! ### 2. Permutation Cylinders & Joint Continuity of the Logic Action -/

namespace Equiv.Perm

open Filter Topology

/-- The permutation cylinder in `Equiv.Perm ℕ` determined by a finite tuple `u : Fin k → ℕ`,
consisting of all permutations sending each `i : Fin k` to `u i`. -/
def cylinder {k : ℕ} (u : Fin k → ℕ) : _root_.Set (Equiv.Perm ℕ) :=
  {g : Equiv.Perm ℕ | ∀ i : Fin k, g i = u i}

/-- Definitional unfolding of `Equiv.Perm.cylinder`. -/
theorem cylinder_def {k : ℕ} (u : Fin k → ℕ) :
    cylinder u = {g : Equiv.Perm ℕ | ∀ i : Fin k, g i = u i} := rfl

/-- Membership characterization for a permutation cylinder `cylinder u`. -/
@[simp, grind =]
theorem mem_cylinder_iff {k : ℕ} {u : Fin k → ℕ} {g : Equiv.Perm ℕ} :
    g ∈ cylinder u ↔ ∀ i : Fin k, g i = u i := Iff.rfl

/-- The permutation cylinder of the empty tuple `Fin.elim0` is all of `Equiv.Perm ℕ`. -/
@[simp]
theorem cylinder_elim0 : cylinder (Fin.elim0 : Fin 0 → ℕ) = _root_.Set.univ := by ext g; simp

/-- Every permutation cylinder `cylinder u` is open in `Equiv.Perm ℕ`. -/
theorem isOpen_cylinder {k : ℕ} (u : Fin k → ℕ) : IsOpen (cylinder u) := by
  have heq : cylinder u = ⋂ i : Fin k, (fun g : Equiv.Perm ℕ ↦ g i) ⁻¹' {u i} := by ext g; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete {u i}).preimage (continuous_apply (i : ℕ))

/-- Every permutation cylinder `cylinder u` is closed in `Equiv.Perm ℕ`. -/
theorem isClosed_cylinder {k : ℕ} (u : Fin k → ℕ) : IsClosed (cylinder u) := by
  have heq : cylinder u = ⋂ i : Fin k, (fun g : Equiv.Perm ℕ ↦ g i) ⁻¹' {u i} := by ext g; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ (isClosed_singleton (x := u i)).preimage (continuous_apply (i : ℕ))

/-- Every permutation cylinder `cylinder u` is clopen in `Equiv.Perm ℕ`. -/
theorem isClopen_cylinder {k : ℕ} (u : Fin k → ℕ) : IsClopen (cylinder u) :=
  ⟨isClosed_cylinder u, isOpen_cylinder u⟩

/-- Appending additional tuple coordinates shrinks the permutation cylinder. -/
theorem cylinder_append_subset {k m : ℕ} (u : Fin k → ℕ) (w : Fin m → ℕ) :
    cylinder (Fin.append u w) ⊆ cylinder u := fun _ hg ↦
  mem_cylinder_iff.mpr fun i ↦ by
    simpa only [Fin.val_castAdd, Fin.append_left] using (mem_cylinder_iff.mp hg (Fin.castAdd m i))

/-- A permutation cylinder `cylinder u` is nonempty if and only if `u` is injective. -/
@[simp]
theorem cylinder_nonempty_iff {k : ℕ} (u : Fin k → ℕ) :
    (cylinder u).Nonempty ↔ Function.Injective u := by
  refine ⟨fun ⟨g, hg⟩ i j hij ↦ ?_, fun hu ↦ ?_⟩
  · rw [mem_cylinder_iff] at hg
    exact Fin.val_injective (g.injective (by rw [hg i, hg j, hij]))
  · obtain ⟨σ, _, hσ⟩ := exists_finite_compl_fixedBy_apply_eq Fin.valEmbedding ⟨u, hu⟩
    exact ⟨σ, mem_cylinder_iff.mpr hσ⟩

/-- Every permutation cylinder is a Polish subspace of `Equiv.Perm ℕ`. -/
instance instPolishSpaceCylinder {k : ℕ} (u : Fin k → ℕ) : PolishSpace (cylinder u) :=
  (isClosed_cylinder u).polishSpace

/-- Every permutation cylinder is a Baire space. -/
instance instBaireSpaceCylinder {k : ℕ} (u : Fin k → ℕ) : BaireSpace (cylinder u) :=
  (isOpen_cylinder u).baireSpace

/-- **Neighborhood Basis inside `cylinder u`**: for any injective tuple `u : Fin k → ℕ`, open set
`U ⊆ Equiv.Perm ℕ`, and `g ∈ cylinder u ∩ U`, there exists an extension `Fin.append u w` that is
injective, still contains `g`, and satisfies `cylinder (Fin.append u w) ⊆ U`. -/
theorem exists_append_cylinder_subset {k : ℕ} {u : Fin k → ℕ} (hu : Function.Injective u)
    {U : _root_.Set (Equiv.Perm ℕ)} (hU : IsOpen U) {g : Equiv.Perm ℕ} (hgu : g ∈ cylinder u)
    (hgU : g ∈ U) :
    ∃ (m : ℕ) (w : Fin m → ℕ),
      Function.Injective (Fin.append u w) ∧
        g ∈ cylinder (Fin.append u w) ∧ cylinder (Fin.append u w) ⊆ U := by
  have h1 : (fun h : Equiv.Perm ℕ ↦ g * h) ⁻¹' U ∈ 𝓝 (1 : Equiv.Perm ℕ) := by
    refine (continuous_const_mul g).continuousAt.preimage_mem_nhds ?_
    simpa only [mul_one] using hU.mem_nhds hgU
  obtain ⟨s, hsfin, hsub⟩ := hasBasis_nhds_one_fixingSubgroup.mem_iff.mp h1
  classical
  obtain ⟨N, hNs⟩ := Finset.exists_nat_subset_range hsfin.toFinset
  let m := max k N - k
  have hkM : k + m = max k N := Nat.add_sub_of_le (le_max_left k N)
  let w : Fin m → ℕ := fun j ↦ g (k + j.val)
  have heq : ∀ i : Fin (k + m), Fin.append u w i = g i := fun i ↦
    Fin.addCases (fun i₀ ↦ by rw [Fin.append_left, Fin.val_castAdd, mem_cylinder_iff.mp hgu i₀])
      (fun j₀ ↦ by rw [Fin.append_right, Fin.val_natAdd]) i
  have hgw : Function.Injective w := fun _ _ hj ↦ Fin.ext (Nat.add_left_cancel (g.injective hj))
  refine ⟨m, w, fun i₁ i₂ ↦ ?_, mem_cylinder_iff.mpr fun i ↦ (heq i).symm, fun h hh ↦ ?_⟩
  · refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) i₂)
      (fun b₁ ↦ Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) i₂) i₁
    · exact fun hi ↦ congrArg (Fin.castAdd m) (hu (by simpa only [Fin.append_left] using hi))
    · intro hi
      have hga : u a₁ = g a₁ := (mem_cylinder_iff.mp hgu a₁).symm
      have := g.injective (by simpa only [Fin.append_left, Fin.append_right, hga, w] using hi)
      omega
    · intro hi
      have hga : u a₂ = g a₂ := (mem_cylinder_iff.mp hgu a₂).symm
      have := g.injective (by simpa only [Fin.append_left, Fin.append_right, hga, w] using hi)
      omega
    · exact fun hi ↦ congrArg (Fin.natAdd k) (hgw (by simpa only [Fin.append_right] using hi))
  · rw [mem_cylinder_iff] at hh
    have hfix : g⁻¹ * h ∈ fixingSubgroup (Equiv.Perm ℕ) s := by
      rw [mem_fixingSubgroup_iff]
      intro x hx
      have hxN : x < N := Finset.mem_range.mp (hNs (hsfin.mem_toFinset.mpr hx))
      let ix : Fin (k + m) := ⟨x, hkM.symm ▸ hxN.trans_le (le_max_right k N)⟩
      have hhx : h x = g x := by change h ix = g ix; rw [hh ix, heq ix]
      simp [Equiv.Perm.smul_def, hhx]
    simpa only [_root_.Set.mem_preimage, mul_inv_cancel_left] using hsub hfix

end Equiv.Perm

namespace TauCeti.RelationalConfiguration

open FirstOrder FirstOrder.Language Filter Set Topology
open scoped Pointwise

section EvalModelsOf

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w} {ι : Type uι}

/-- Evaluation set of an infinitary bounded formula `φ` at a vertex tuple `u : Fin k → V`: the set
of relational configurations whose decoded structure realizes `φ` at `u`. -/
def evalModelsOf {k : ℕ} (φ : L.BoundedFormulaInf ι Empty k) (u : Fin k → V) :
    Set (RelationalConfiguration L V) :=
  {c | @BoundedFormulaInf.Realize L ι Empty V c.toStructure k φ Empty.elim u}

/-- Definitional unfolding of `evalModelsOf`. -/
theorem evalModelsOf_def {k : ℕ} (φ : L.BoundedFormulaInf ι Empty k) (u : Fin k → V) :
    evalModelsOf φ u =
      {c | @BoundedFormulaInf.Realize L ι Empty V c.toStructure k φ Empty.elim u} := rfl

/-- Membership in `evalModelsOf φ u` is realization of `φ` at tuple `u` in `c.toStructure`. -/
@[simp low, grind =]
theorem mem_evalModelsOf_iff {k : ℕ} {φ : L.BoundedFormulaInf ι Empty k} {u : Fin k → V}
    {c : RelationalConfiguration L V} :
    c ∈ evalModelsOf φ u ↔
      @BoundedFormulaInf.Realize L ι Empty V c.toStructure k φ Empty.elim u := Iff.rfl

/-- For sentences (`k = 0`), `evalModelsOf φ Fin.elim0` coincides with `modelsOf φ`. -/
@[simp]
theorem evalModelsOf_elim0_eq_modelsOf (φ : L.SentenceInf ι) :
    evalModelsOf φ (Fin.elim0 : Fin 0 → V) = modelsOf (V := V) φ := by
  ext c
  simp only [mem_evalModelsOf_iff, mem_modelsOf, SentenceInf.realize_def, FormulaInf.realize_def,
    Subsingleton.elim (Fin.elim0 : Fin 0 → V) default]

/-- The evaluation set of `⊥` is empty. -/
@[simp]
theorem evalModelsOf_bot {k : ℕ} (u : Fin k → V) :
    evalModelsOf (⊥ : L.BoundedFormulaInf ι Empty k) u = ∅ := by ext c; simp

/-- The evaluation set of `⊤` is the whole configuration space. -/
@[simp]
theorem evalModelsOf_top {k : ℕ} (u : Fin k → V) :
    evalModelsOf (⊤ : L.BoundedFormulaInf ι Empty k) u = Set.univ := by ext c; simp

/-- Negation corresponds to set complement under `evalModelsOf`. -/
@[simp]
theorem evalModelsOf_not {k : ℕ} (φ : L.BoundedFormulaInf ι Empty k) (u : Fin k → V) :
    evalModelsOf φ.not u = (evalModelsOf φ u)ᶜ := by ext c; simp

/-- Implication corresponds to complement union under `evalModelsOf`. -/
@[simp]
theorem evalModelsOf_imp {k : ℕ} (φ ψ : L.BoundedFormulaInf ι Empty k) (u : Fin k → V) :
    evalModelsOf (φ.imp ψ) u = (evalModelsOf φ u)ᶜ ∪ evalModelsOf ψ u := by
  ext c; simp [imp_iff_not_or]

/-- Binary conjunction corresponds to intersection under `evalModelsOf`. -/
@[simp]
theorem evalModelsOf_inf {k : ℕ} (φ ψ : L.BoundedFormulaInf ι Empty k) (u : Fin k → V) :
    evalModelsOf (φ ⊓ ψ) u = evalModelsOf φ u ∩ evalModelsOf ψ u := by ext c; simp

/-- Binary disjunction corresponds to union under `evalModelsOf`. -/
@[simp]
theorem evalModelsOf_sup {k : ℕ} (φ ψ : L.BoundedFormulaInf ι Empty k) (u : Fin k → V) :
    evalModelsOf (φ ⊔ ψ) u = evalModelsOf φ u ∪ evalModelsOf ψ u := by ext c; simp

/-- Infinitary conjunction corresponds to indexed intersection under `evalModelsOf`. -/
@[simp]
theorem evalModelsOf_iInf {k : ℕ} (φs : ι → L.BoundedFormulaInf ι Empty k) (u : Fin k → V) :
    evalModelsOf (BoundedFormulaInf.iInf φs) u = ⋂ i, evalModelsOf (φs i) u := by ext c; simp

/-- Infinitary disjunction corresponds to indexed union under `evalModelsOf`. -/
@[simp]
theorem evalModelsOf_iSup {k : ℕ} (φs : ι → L.BoundedFormulaInf ι Empty k) (u : Fin k → V) :
    evalModelsOf (BoundedFormulaInf.iSup φs) u = ⋃ i, evalModelsOf (φs i) u := by ext c; simp

/-- Universal quantification corresponds to intersection over `x : V` under `evalModelsOf`. -/
@[simp]
theorem evalModelsOf_all {k : ℕ} (φ : L.BoundedFormulaInf ι Empty (k + 1)) (u : Fin k → V) :
    evalModelsOf φ.all u = ⋂ x : V, evalModelsOf φ (Fin.snoc u x) := by ext c; simp

/-- Existential quantification corresponds to union over `x : V` under `evalModelsOf`. -/
@[simp]
theorem evalModelsOf_ex {k : ℕ} (φ : L.BoundedFormulaInf ι Empty (k + 1)) (u : Fin k → V) :
    evalModelsOf φ.ex u = ⋃ x : V, evalModelsOf φ (Fin.snoc u x) := by ext c; simp

/-- Inverse permutation action on a configuration shifts the evaluation tuple by `g ∘ u`. -/
@[simp]
theorem inv_smul_mem_evalModelsOf_iff {k : ℕ} (g : Equiv.Perm V) (φ : L.BoundedFormulaInf ι Empty k)
    (u : Fin k → V) (c : RelationalConfiguration L V) :
    g⁻¹ • c ∈ evalModelsOf φ u ↔ c ∈ evalModelsOf φ (g ∘ u) := by
  rw [mem_evalModelsOf_iff, mem_evalModelsOf_iff, toStructure_perm_smul]
  let _ : L.Structure V := c.toStructure
  let e : @Language.Equiv L V V c.toStructure (Equiv.inducedStructure g⁻¹) :=
    @Equiv.inducedStructureEquiv L V V c.toStructure g⁻¹
  have he : (e : V → V) = ⇑g⁻¹ := rfl
  have htr := @StrongHomClass.realize_boundedFormulaInf L ι Empty k V V
    c.toStructure (Equiv.inducedStructure g⁻¹) _ _ _ e φ Empty.elim (g ∘ u)
  have hempty : (e ∘ (Empty.elim : Empty → V)) = Empty.elim := Subsingleton.elim _ _
  have hgu : (e ∘ (g ∘ u)) = u := by ext i; simp [he]
  rw [hempty, hgu] at htr
  exact htr

/-- **Equivariance of Formula Evaluation Sets**: acting on `evalModelsOf φ u` by a permutation
`g : Equiv.Perm V` translates the evaluation tuple to `g ∘ u`. -/
@[simp]
theorem smul_evalModelsOf {k : ℕ} (g : Equiv.Perm V) (φ : L.BoundedFormulaInf ι Empty k)
    (u : Fin k → V) :
    g • evalModelsOf φ u = evalModelsOf φ (g ∘ u) := by
  ext c; rw [Set.mem_smul_set_iff_inv_smul_mem, inv_smul_mem_evalModelsOf_iff]

/-- In a relational language, the evaluation set of any quantifier-free finitary formula embedded
into `L_{ω₁ω}` is clopen in the product topology on `RelationalConfiguration L V`. -/
theorem isClopen_evalModelsOf_of_isQF {k : ℕ} {θ : L.BoundedFormula Empty k} (hθ : θ.IsQF)
    (u : Fin k → V) : IsClopen (evalModelsOf θ.toOmega u) := by
  induction hθ with
  | falsum =>
    have heq : evalModelsOf (BoundedFormula.falsum : L.BoundedFormula Empty k).toOmega u = ∅ := by
      ext c; simp
    rw [heq]; exact isClopen_empty
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      obtain ⟨i₁, rfl⟩ := t₁.exists_eq_var_inr_of_isRelational
      obtain ⟨i₂, rfl⟩ := t₂.exists_eq_var_inr_of_isRelational
      have heq : evalModelsOf ((Term.var (.inr i₁) =' Term.var (.inr i₂) :
          L.BoundedFormula Empty k).toOmega) u = {c | u i₁ = u i₂} := by ext c; simp
      rw [heq]
      by_cases hij : u i₁ = u i₂
      · simp only [hij, ofPred_true]; exact isClopen_univ
      · simp only [hij, ofPred_false]; exact isClopen_empty
    | rel R ts =>
      choose idx hidx using fun i ↦ (ts i).exists_eq_var_inr_of_isRelational
      have heq : evalModelsOf ((R.boundedFormula ts : L.BoundedFormula Empty k).toOmega) u =
          {c | c.eval (atom R (u ∘ idx)) = true} := by ext c; simp [hidx, Function.comp_def]
      rw [heq]; exact isClopen_setOf_eval _ true
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    have heq : evalModelsOf (φ₁.imp φ₂).toOmega u =
        (evalModelsOf φ₁.toOmega u)ᶜ ∪ evalModelsOf φ₂.toOmega u := by ext c; simp
    rw [heq]; exact ih₁.compl.union ih₂

end EvalModelsOf

/-! ### 3. Vaught's Baire-Category Transforms & Calculus -/

section VaughtTransforms

variable {L : Language.{u, v}}

/-- **Vaught's Universal Transform** $B^{*u}$ along a tuple `u : Fin k → ℕ`: the set of
configurations `c` for which `{g ∈ cylinder u | g⁻¹ • c ∈ B}` is comeager in `cylinder u`. -/
def vaughtStar {k : ℕ} (u : Fin k → ℕ) (B : Set (RelationalConfiguration L ℕ)) :
    Set (RelationalConfiguration L ℕ) :=
  {c | {g : Equiv.Perm.cylinder u | (g.val⁻¹ • c) ∈ B} ∈ residual (Equiv.Perm.cylinder u)}

/-- Definitional unfolding of `vaughtStar`. -/
theorem vaughtStar_def {k : ℕ} (u : Fin k → ℕ) (B : Set (RelationalConfiguration L ℕ)) :
    vaughtStar u B =
      {c | {g : Equiv.Perm.cylinder u | (g.val⁻¹ • c) ∈ B} ∈ residual (Equiv.Perm.cylinder u)} :=
        rfl

/-- Membership characterization for Vaught's universal transform `vaughtStar`. -/
@[simp low, grind =]
theorem mem_vaughtStar_iff {k : ℕ} {u : Fin k → ℕ} {B : Set (RelationalConfiguration L ℕ)}
    {c : RelationalConfiguration L ℕ} :
    c ∈ vaughtStar u B ↔
      {g : Equiv.Perm.cylinder u | (g.val⁻¹ • c) ∈ B} ∈ residual (Equiv.Perm.cylinder u) := Iff.rfl

/-- **Vaught's Existential Transform** $B^{\Delta u}$ along a tuple `u : Fin k → ℕ`: the set of
configurations `c` for which `{g ∈ cylinder u | g⁻¹ • c ∈ B}` is nonmeager in `cylinder u`. -/
def vaughtDelta {k : ℕ} (u : Fin k → ℕ) (B : Set (RelationalConfiguration L ℕ)) :
    Set (RelationalConfiguration L ℕ) :=
  {c | ¬ IsMeagre ({g : Equiv.Perm.cylinder u | (g.val⁻¹ • c) ∈ B} : Set (Equiv.Perm.cylinder u))}

/-- Definitional unfolding of `vaughtDelta`. -/
theorem vaughtDelta_def {k : ℕ} (u : Fin k → ℕ) (B : Set (RelationalConfiguration L ℕ)) :
    vaughtDelta u B =
      {c | ¬ IsMeagre ({g : Equiv.Perm.cylinder u | (g.val⁻¹ • c) ∈ B} :
        Set (Equiv.Perm.cylinder u))} := rfl

/-- Membership characterization for Vaught's existential transform `vaughtDelta`. -/
@[simp low, grind =]
theorem mem_vaughtDelta_iff {k : ℕ} {u : Fin k → ℕ} {B : Set (RelationalConfiguration L ℕ)}
    {c : RelationalConfiguration L ℕ} :
    c ∈ vaughtDelta u B ↔
      ¬ IsMeagre ({g : Equiv.Perm.cylinder u | (g.val⁻¹ • c) ∈ B} : Set (Equiv.Perm.cylinder u)) :=
  Iff.rfl

/-- Complement duality for `vaughtStar`: $(B^{\mathsf{c}})^{*u} = (B^{\Delta u})^{\mathsf{c}}$. -/
@[simp]
theorem vaughtStar_compl {k : ℕ} (u : Fin k → ℕ) (B : Set (RelationalConfiguration L ℕ)) :
    vaughtStar u Bᶜ = (vaughtDelta u B)ᶜ := by
  ext c; rw [mem_compl_iff, mem_vaughtDelta_iff, not_not, mem_vaughtStar_iff, IsMeagre]; rfl

/-- Complement duality for `vaughtDelta`: $(B^{\mathsf{c}})^{\Delta u} = (B^{*u})^{\mathsf{c}}$. -/
@[simp]
theorem vaughtDelta_compl {k : ℕ} (u : Fin k → ℕ) (B : Set (RelationalConfiguration L ℕ)) :
    vaughtDelta u Bᶜ = (vaughtStar u B)ᶜ := by
  rw [← compl_inj_iff, compl_compl, ← vaughtStar_compl, compl_compl]

/-- Monotonicity of `vaughtStar` in the target set. -/
theorem vaughtStar_mono {k : ℕ} (u : Fin k → ℕ) {A B : Set (RelationalConfiguration L ℕ)}
    (hAB : A ⊆ B) : vaughtStar u A ⊆ vaughtStar u B := fun _ hc ↦
  mem_vaughtStar_iff.mpr (Filter.mem_of_superset (mem_vaughtStar_iff.mp hc) fun _ hg ↦ hAB hg)

/-- Monotonicity of `vaughtDelta` in the target set. -/
theorem vaughtDelta_mono {k : ℕ} (u : Fin k → ℕ) {A B : Set (RelationalConfiguration L ℕ)}
    (hAB : A ⊆ B) : vaughtDelta u A ⊆ vaughtDelta u B := by
  rw [← compl_subset_compl, ← vaughtStar_compl, ← vaughtStar_compl]
  exact vaughtStar_mono u (compl_subset_compl.mpr hAB)

/-- Vaught's universal transform `vaughtStar` commutes with countable intersections. -/
@[simp]
theorem vaughtStar_iInter {k : ℕ} (u : Fin k → ℕ) (B : ℕ → Set (RelationalConfiguration L ℕ)) :
    vaughtStar u (⋂ n, B n) = ⋂ n, vaughtStar u (B n) := by
  ext c; simp only [mem_vaughtStar_iff, mem_iInter]
  have heq : {g : Equiv.Perm.cylinder u | ∀ n, g.val⁻¹ • c ∈ B n} =
      ⋂ n, {g : Equiv.Perm.cylinder u | g.val⁻¹ • c ∈ B n} := by ext g; simp
  rw [heq, countable_iInter_mem]

/-- Vaught's existential transform `vaughtDelta` commutes with countable unions. -/
@[simp]
theorem vaughtDelta_iUnion {k : ℕ} (u : Fin k → ℕ) (B : ℕ → Set (RelationalConfiguration L ℕ)) :
    vaughtDelta u (⋃ n, B n) = ⋃ n, vaughtDelta u (B n) := by
  rw [← compl_inj_iff, ← vaughtStar_compl, compl_iUnion, vaughtStar_iInter]; simp [compl_iUnion]

/-- For an injective tuple `u`, `cylinder u` is a nonempty Baire space, so comeager fibers are
nonmeager (`vaughtStar u B ⊆ vaughtDelta u B`). -/
theorem vaughtStar_subset_vaughtDelta {k : ℕ} {u : Fin k → ℕ} (hu : Function.Injective u)
    (B : Set (RelationalConfiguration L ℕ)) :
    vaughtStar u B ⊆ vaughtDelta u B := by
  have hne : Nonempty (Equiv.Perm.cylinder u) :=
    Set.nonempty_coe_sort.mpr ((Equiv.Perm.cylinder_nonempty_iff u).mpr hu)
  intro c hc hm
  have hempty : (∅ : Set (Equiv.Perm.cylinder u)) ∈ residual (Equiv.Perm.cylinder u) := by
    simpa only [inter_compl_self] using Filter.inter_mem (mem_vaughtStar_iff.mp hc) hm
  have hd : Dense (∅ : Set (Equiv.Perm.cylinder u)) := dense_of_mem_residual hempty
  rw [dense_iff_closure_eq, closure_empty, eq_comm, univ_eq_empty_iff] at hd
  exact not_isEmpty_of_nonempty (Equiv.Perm.cylinder u) hd

/-- **Open Evaluation Lemma**: for an open set `D` of configurations on `ℕ` and any tuple `u`,
`c ∈ vaughtDelta u D` holds if and only if there exists `g ∈ Equiv.Perm.cylinder u` with
`g⁻¹ • c ∈ D`. -/
theorem mem_vaughtDelta_of_isOpen_iff {k : ℕ} {u : Fin k → ℕ}
    {D : Set (RelationalConfiguration L ℕ)} (hD : IsOpen D) {c : RelationalConfiguration L ℕ} :
    c ∈ vaughtDelta u D ↔ ∃ g ∈ Equiv.Perm.cylinder u, g⁻¹ • c ∈ D := by
  let S : Set (Equiv.Perm.cylinder u) := {g : Equiv.Perm.cylinder u | g.val⁻¹ • c ∈ D}
  have hcont : Continuous (fun g : Equiv.Perm.cylinder u ↦ g.val⁻¹ • c) :=
    (continuous_inv.comp continuous_subtypeVal).smul continuous_const
  rw [mem_vaughtDelta_iff]
  refine ⟨fun hnm ↦ ?_,
    fun ⟨g, hgu, hgc⟩ ↦ not_isMeagre_of_isOpen (hD.preimage hcont) ⟨⟨g, hgu⟩, hgc⟩⟩
  by_contra! hall
  have hempty : S = ∅ := by ext ⟨g, hgu⟩; simpa [S] using hall g hgu
  change ¬ IsMeagre S at hnm; rw [hempty] at hnm; exact hnm IsMeagre.empty

private theorem isOpenMap_inclusion_cylinder {k m : ℕ} (u : Fin k → ℕ) (w : Fin m → ℕ) :
    IsOpenMap (Set.inclusion (Equiv.Perm.cylinder_append_subset u w)) := by
  intro V hV
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
  have himg : Set.inclusion (Equiv.Perm.cylinder_append_subset u w) '' (Subtype.val ⁻¹' V') =
      Subtype.val ⁻¹' (V' ∩ Equiv.Perm.cylinder (Fin.append u w)) := by
    ext ⟨h, hhu⟩
    simp only [Set.inclusion, mem_image, mem_preimage, mem_inter_iff, Subtype.ext_iff]
    exact ⟨fun ⟨⟨h', hh'⟩, hh'V, heq⟩ ↦ heq ▸ ⟨hh'V, hh'⟩,
      fun ⟨hhV, hhw⟩ ↦ ⟨⟨h, hhw⟩, hhV, rfl⟩⟩
  rw [himg]; exact (hV'.inter (Equiv.Perm.isOpen_cylinder _)).preimage continuous_subtypeVal

/-- **Baire Localization Lemma (Borel Topology)**: for an arbitrary language `L`, any Borel set `B`
in the product topology on `RelationalConfiguration L ℕ`, and any injective tuple `u : Fin k → ℕ`,
`c ∈ vaughtDelta u B` holds if and only if `c ∈ vaughtStar (Fin.append u w) B` for some injective
extension `Fin.append u w`. -/
theorem mem_vaughtDelta_iff_exists_vaughtStar_of_borel {k : ℕ} {u : Fin k → ℕ}
    (hu : Function.Injective u) {B : Set (RelationalConfiguration L ℕ)}
    (hB : @MeasurableSet (RelationalConfiguration L ℕ) (borel (RelationalConfiguration L ℕ)) B)
    {c : RelationalConfiguration L ℕ} :
    c ∈ vaughtDelta u B ↔
      ∃ (m : ℕ) (w : Fin m → ℕ),
        Function.Injective (Fin.append u w) ∧ c ∈ vaughtStar (Fin.append u w) B := by
  let S : Set (Equiv.Perm.cylinder u) := {g : Equiv.Perm.cylinder u | g.val⁻¹ • c ∈ B}
  refine ⟨fun hc ↦ ?_, fun ⟨m, w, huw, hcw⟩ ↦ ?_⟩
  · let _ : MeasurableSpace (Equiv.Perm.cylinder u) := borel (Equiv.Perm.cylinder u)
    have : BorelSpace (Equiv.Perm.cylinder u) := ⟨rfl⟩
    have hcont : Continuous (fun g : Equiv.Perm.cylinder u ↦ g.val⁻¹ • c) :=
      (continuous_inv.comp continuous_subtypeVal).smul continuous_const
    have hSm : MeasurableSet S := hcont.borel_measurable hB
    obtain ⟨U, hUo, hSU⟩ := hSm.baireMeasurableSet.residualEq_isOpen
    have hUnm : ¬ IsMeagre U := fun hUm ↦ (mem_vaughtDelta_iff.mp hc) <| by
      change Sᶜ ∈ residual (Equiv.Perm.cylinder u)
      filter_upwards [Filter.eventuallyEqSet_iff.mp hSU, hUm] with x hx hxU
      rwa [mem_compl_iff, hx]
    have hUne : U.Nonempty := by
      by_contra! hempty; exact hUnm (hempty ▸ IsMeagre.empty)
    obtain ⟨⟨g, hgu⟩, hgU⟩ := hUne
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨m, w, huw, _, hsub⟩ := Equiv.Perm.exists_append_cylinder_subset hu hWo hgu hgU
    refine ⟨m, w, huw, mem_vaughtStar_iff.mpr ?_⟩
    let hsub_cyl := Equiv.Perm.cylinder_append_subset u w
    have hpull := (tendsto_residual_of_isOpenMap (continuous_inclusion hsub_cyl)
      (isOpenMap_inclusion_cylinder u w)).eventually (Filter.eventuallyEqSet_iff.mp hSU)
    filter_upwards [hpull] with h hh
    change Set.inclusion hsub_cyl h ∈ S; rw [hh]; exact hsub h.property
  · have hcwΔ : c ∈ vaughtDelta (Fin.append u w) B := vaughtStar_subset_vaughtDelta huw B hcw
    rw [mem_vaughtDelta_iff] at hcwΔ ⊢
    let hsub_cyl := Equiv.Perm.cylinder_append_subset u w
    exact fun hSm ↦ hcwΔ <| hSm.preimage_of_isOpenMap (continuous_inclusion hsub_cyl)
      (isOpenMap_inclusion_cylinder u w)

/-- **Baire Localization Lemma**: for an arbitrary language `L`, any measurable set `B` in the
product $\sigma$-algebra on `RelationalConfiguration L ℕ`, and any injective tuple
`u : Fin k → ℕ`, `c ∈ vaughtDelta u B` holds if and only if `c ∈ vaughtStar (Fin.append u w) B`
for some injective extension `Fin.append u w`. -/
theorem mem_vaughtDelta_iff_exists_vaughtStar {k : ℕ} {u : Fin k → ℕ}
    (hu : Function.Injective u) {B : Set (RelationalConfiguration L ℕ)}
    (hB : MeasurableSet B) {c : RelationalConfiguration L ℕ} :
    c ∈ vaughtDelta u B ↔
      ∃ (m : ℕ) (w : Fin m → ℕ),
        Function.Injective (Fin.append u w) ∧ c ∈ vaughtStar (Fin.append u w) B := by
  refine mem_vaughtDelta_iff_exists_vaughtStar_of_borel hu ?_
  have hid : @Measurable (RelationalConfiguration L ℕ) (RelationalConfiguration L ℕ)
      (borel (RelationalConfiguration L ℕ)) inferInstance id :=
    (@measurable_iff L ℕ (RelationalConfiguration L ℕ)
      (borel (RelationalConfiguration L ℕ)) id).mpr fun a ↦
      (continuous_eval a).borel_measurable.mono le_rfl (le_of_eq BorelSpace.measurable_eq)
  exact hid hB

private theorem mem_of_mem_vaughtDelta_elim0 [L.IsRelational]
    {B : Set (RelationalConfiguration L ℕ)}
    (hB : IsomorphismInvariant B) {c : RelationalConfiguration L ℕ}
    (hc : c ∈ vaughtDelta (Fin.elim0 : Fin 0 → ℕ) B) : c ∈ B := by
  rw [mem_vaughtDelta_iff] at hc
  by_contra hnot
  let S : Set (Equiv.Perm.cylinder (Fin.elim0 : Fin 0 → ℕ)) :=
    {g : Equiv.Perm.cylinder (Fin.elim0 : Fin 0 → ℕ) | g.val⁻¹ • c ∈ B}
  have hempty : S = ∅ := by
    ext ⟨g, _⟩; simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun hgB ↦ hnot ((hB.mem_iff (isoSetoid_perm_smul g⁻¹ c)).mpr hgB)
  change ¬ IsMeagre S at hc; rw [hempty] at hc; exact hc IsMeagre.empty

/-- **Invariance Fixed-Point Lemma (`vaughtStar`)**: an isomorphism-invariant set of relational
configurations on `ℕ` is fixed by `vaughtStar` at the empty tuple `Fin.elim0`. -/
theorem vaughtStar_elim0_eq_self [L.IsRelational] {B : Set (RelationalConfiguration L ℕ)}
    (hB : IsomorphismInvariant B) :
    vaughtStar (Fin.elim0 : Fin 0 → ℕ) B = B := by
  have hinj : Function.Injective (Fin.elim0 : Fin 0 → ℕ) := fun i ↦ i.elim0
  ext c
  refine ⟨fun hc ↦ mem_of_mem_vaughtDelta_elim0 hB (vaughtStar_subset_vaughtDelta hinj B hc),
    fun hc ↦ mem_vaughtStar_iff.mpr ?_⟩
  let S : Set (Equiv.Perm.cylinder (Fin.elim0 : Fin 0 → ℕ)) :=
    {g : Equiv.Perm.cylinder (Fin.elim0 : Fin 0 → ℕ) | g.val⁻¹ • c ∈ B}
  have huniv : S = Set.univ := by
    ext ⟨g, _⟩; simp only [S, mem_ofPred_eq, mem_univ, iff_true]
    exact (hB.mem_iff (isoSetoid_perm_smul g⁻¹ c)).mp hc
  change S ∈ residual _; rw [huniv]; exact Filter.univ_mem

/-- **Invariance Fixed-Point Lemma (`vaughtDelta`)**: an isomorphism-invariant set of relational
configurations on `ℕ` is fixed by `vaughtDelta` at the empty tuple `Fin.elim0`. -/
theorem vaughtDelta_elim0_eq_self [L.IsRelational] {B : Set (RelationalConfiguration L ℕ)}
    (hB : IsomorphismInvariant B) :
    vaughtDelta (Fin.elim0 : Fin 0 → ℕ) B = B := by
  have hinj : Function.Injective (Fin.elim0 : Fin 0 → ℕ) := fun i ↦ i.elim0
  exact Subset.antisymm (fun _ hc ↦ mem_of_mem_vaughtDelta_elim0 hB hc) fun _ hc ↦
    vaughtStar_subset_vaughtDelta hinj B ((vaughtStar_elim0_eq_self hB).symm ▸ hc)

end VaughtTransforms

end TauCeti.RelationalConfiguration
