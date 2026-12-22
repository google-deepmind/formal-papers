module

public import PaperLib.SetTheory.IteratedProperForcing.CountableSupport.Basic
public import PaperLib.SetTheory.IteratedProperForcing.CountableSupport.Stage

import PaperLib.SetTheory.Cardinal.ClubFilter
import PaperLib.SetTheory.IteratedProperForcing.ShelahIteration

/-!
# Forcing Density and Abraham–Shelah $\kappa$-cc for Countable-Support Iterations

This module develops forcing density predicates and the Abraham–Shelah
$\kappa$-chain condition preservation theorem (under standard Lean axioms)
for countable-support iterations on canonical
`Forcing.CountableSupportIter` carriers:

1. **Forcing density (`Forcing.HasDensityLt`, `Forcing.HasDensityLe`)**:
   a forcing preorder `P` has density `< κ` (resp. `≤ κ`) if it admits a dense subset `D ⊆ P` with
   `#D < κ` (resp. `#D ≤ κ`). Every preorder with `HasDensityLt P κ` satisfies
   `HasChainCondition P κ`.
2. **Abraham–Shelah $\kappa$-cc Theorem for Countable-Support Iterations**:
   for any regular cardinal $\kappa \ge \aleph_2$ and any countable-support iteration
   `I : Forcing.CountableSupportIter κ.ord.ToType Q` whose proper open initial segments
   `I.InitialLt a` have density `< κ`, the full countable-support poset
   `Forcing.CountableSupportPoset I` satisfies `HasChainCondition (CountableSupportPoset I) κ`
   (`Forcing.CountableSupportIter.hasChainCondition_poset`). Under stagewise cardinality bounds
   `#(Q a) < κ` and `∀ μ < κ, μ ^ ℵ₀ < κ`, the initial-segment density hypothesis is discharged
   automatically (`Forcing.CountableSupportIter.hasChainCondition_poset_of_stage_card_lt`).
   Specializing to $\kappa = \aleph_2$ under $\mathrm{CH}$ (`2 ^ ℵ₀ = ℵ₁`), we obtain
   `Forcing.aleph_two_power_aleph0_eq` (`ℵ₂ ^ ℵ₀ = ℵ₂`) and
   `Forcing.CountableSupportIter.aleph_two_isProper_and_hasChainCondition` combining Shelah's
   countable-support proper iteration theorem with the $\aleph_2$-cc.

## Main declarations

- `Forcing.HasDensityLt`, `Forcing.HasDensityLe`, `Forcing.HasDensityLt.hasChainCondition`,
  `Forcing.hasDensityLt_binaryTreeCond_aleph_one`, `Forcing.not_hasDensityLt_one`:
  forcing density predicates, chain-condition bound, and positive/negative witnesses.
- `Forcing.CountableSupportIter.hasChainCondition_poset`,
  `Forcing.CountableSupportIter.card_initialLt_le`,
  `Forcing.CountableSupportIter.hasChainCondition_poset_of_stage_card_lt`,
  `Forcing.power_aleph0_lt_aleph_two_of_ch`, `Forcing.aleph_two_power_aleph0_eq`,
  `Forcing.CountableSupportIter.aleph_two_isProper_and_hasChainCondition`: Abraham–Shelah
  $\kappa$-cc theorem and $\aleph_2$-iteration specialization under $\mathrm{CH}$.

## References

* Alan Dow, Klaas Pieter Hart, *$\mathsf{PFA}$ and $\omega_1$-free compact spaces*,
  arXiv:2104.13698 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function
open scoped Cardinal Ordinal

universe u

namespace Forcing

/-! ### Forcing density predicates `HasDensityLt` and `HasDensityLe` -/

section Density

/-- A forcing preorder `P : Type u` has **density strictly less than `κ`** if it admits a dense
subset `D ⊆ P` with `#D < κ`. -/
def HasDensityLt (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop :=
  ∃ D : Set P, IsDense D ∧ #D < κ

theorem hasDensityLt_def (P : Type u) [Preorder P] (κ : Cardinal.{u}) :
    HasDensityLt P κ = ∃ D : Set P, IsDense D ∧ #D < κ := rfl

@[simp, grind =]
theorem hasDensityLt_iff {P : Type u} [Preorder P] {κ : Cardinal.{u}} :
    HasDensityLt P κ ↔ ∃ D : Set P, IsDense D ∧ #D < κ := Iff.rfl

/-- A forcing preorder `P : Type u` has **density at most `κ`** if it admits a dense subset
`D ⊆ P` with `#D ≤ κ`. -/
def HasDensityLe (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop :=
  ∃ D : Set P, IsDense D ∧ #D ≤ κ

theorem hasDensityLe_def (P : Type u) [Preorder P] (κ : Cardinal.{u}) :
    HasDensityLe P κ = ∃ D : Set P, IsDense D ∧ #D ≤ κ := rfl

@[simp, grind =]
theorem hasDensityLe_iff {P : Type u} [Preorder P] {κ : Cardinal.{u}} :
    HasDensityLe P κ ↔ ∃ D : Set P, IsDense D ∧ #D ≤ κ := Iff.rfl

/-- Monotonicity of `HasDensityLt` in the cardinal bound. -/
theorem HasDensityLt.mono {P : Type u} [Preorder P] {κ₁ κ₂ : Cardinal.{u}}
    (h : HasDensityLt P κ₁) (hle : κ₁ ≤ κ₂) : HasDensityLt P κ₂ :=
  let ⟨D, hD, hcard⟩ := h; ⟨D, hD, hcard.trans_le hle⟩

/-- Monotonicity of `HasDensityLe` in the cardinal bound. -/
theorem HasDensityLe.mono {P : Type u} [Preorder P] {κ₁ κ₂ : Cardinal.{u}}
    (h : HasDensityLe P κ₁) (hle : κ₁ ≤ κ₂) : HasDensityLe P κ₂ :=
  let ⟨D, hD, hcard⟩ := h; ⟨D, hD, hcard.trans hle⟩

/-- `HasDensityLt P κ` implies `HasDensityLe P κ`. -/
theorem HasDensityLt.hasDensityLe {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (h : HasDensityLt P κ) : HasDensityLe P κ :=
  let ⟨D, hD, hcard⟩ := h; ⟨D, hD, hcard.le⟩

/-- Any preorder with carrier cardinality `< κ` satisfies `HasDensityLt P κ`. -/
theorem hasDensityLt_of_card_lt {P : Type u} [Preorder P] {κ : Cardinal.{u}} (h : #P < κ) :
    HasDensityLt P κ :=
  ⟨Set.univ, isDense_univ, by simpa using h⟩

/-- Any preorder with carrier cardinality `≤ κ` satisfies `HasDensityLe P κ`. -/
theorem hasDensityLe_of_card_le {P : Type u} [Preorder P] {κ : Cardinal.{u}} (h : #P ≤ κ) :
    HasDensityLe P κ :=
  ⟨Set.univ, isDense_univ, by simpa using h⟩

/-- Every preorder with density `< κ` satisfies the `κ`-chain condition `HasChainCondition P κ`. -/
theorem HasDensityLt.hasChainCondition {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (h : HasDensityLt P κ) : HasChainCondition P κ := by
  obtain ⟨D, hD, hDcard⟩ := h
  refine ⟨fun A hA ↦ ?_⟩
  have hex : ∀ a : A, ∃ d : D, d.val ≤ a.val := fun a ↦
    let ⟨d, hda, hdD⟩ := isDense_iff.mp hD a.val; ⟨⟨d, hdD⟩, hda⟩
  choose f hf using hex
  have hinj : Function.Injective f := fun a₁ a₂ hEq ↦ by
    by_contra hne
    have hcomp : Compat a₁.val a₂.val :=
      compat_iff.mpr ⟨(f a₁).val, hf a₁, hEq ▸ hf a₂⟩
    exact isAntichain_compat_iff.mp hA a₁.property a₂.property (Subtype.coe_ne_coe.mpr hne) hcomp
  exact (Cardinal.mk_le_of_injective hinj).trans_lt hDcard

/-- Every preorder with `HasDensityLe P κ` has `HasDensityLt P (Order.succ κ)`. -/
theorem HasDensityLe.hasDensityLt_succ {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (h : HasDensityLe P κ) : HasDensityLt P (Order.succ κ) :=
  let ⟨D, hD, hcard⟩ := h; ⟨D, hD, Order.lt_succ_of_le hcard⟩

private lemma countable_binaryTreeCond : Countable BinaryTreeCond :=
  Countable.of_equiv (List Bool) ⟨BinaryTreeCond.mk, BinaryTreeCond.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Positive witness: `BinaryTreeCond` has density `< ℵ₁`. -/
theorem hasDensityLt_binaryTreeCond_aleph_one :
    HasDensityLt BinaryTreeCond (Cardinal.aleph 1) :=
  hasDensityLt_of_card_lt <|
    (Cardinal.mk_le_aleph0_iff.mpr countable_binaryTreeCond).trans_lt Cardinal.aleph0_lt_aleph_one

/-- Negative witness: no nonempty preorder has density `< 1`. -/
theorem not_hasDensityLt_one {P : Type u} [Preorder P] [Nonempty P] :
    ¬ HasDensityLt P 1 := by
  rintro ⟨D, hD, hcard⟩
  obtain ⟨p₀⟩ := ‹Nonempty P›
  obtain ⟨d, -, hdD⟩ := isDense_iff.mp hD p₀
  have h1 : (1 : Cardinal.{u}) ≤ #D := Cardinal.one_le_iff_ne_zero.mpr <|
    Cardinal.mk_ne_zero_iff.mpr ⟨⟨d, hdD⟩⟩
  exact not_lt_of_ge h1 hcard

end Density

/-! ### Abraham–Shelah $\kappa$-cc Theorem for Countable-Support Iterations -/

section AbrahamShelahCC

private lemma cof_toType_ord_ne_aleph0 {κ : Cardinal.{u}} (hreg : κ.IsRegular)
    (hκ2 : Cardinal.aleph 2 ≤ κ) : Order.cof κ.ord.ToType ≠ ℵ₀ := by
  rw [← Ordinal.cof_type, Ordinal.type_toType, hreg.cof_ord]
  exact ((Cardinal.aleph0_lt_aleph_one.trans (Cardinal.aleph_lt_aleph.mpr one_lt_two)).trans_le
    hκ2).ne'

private lemma fodor_clubFilter {α : Type u} [LinearOrder α] [WellFoundedLT α] [Nonempty α]
    [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) {S : Set α} (hS : IsStationary S)
    {g : α → α} (hg : Set.IsRegressiveOn g S) :
    ∃ a : α, IsStationary (S ∩ g ⁻¹' {a}) := by
  by_contra! hnot
  have hmem : ∀ a : α, (S ∩ g ⁻¹' {a})ᶜ ∈ Order.clubFilter α hα := fun a ↦
    not_not.mp fun hc ↦ hnot a ((Order.isStationary_iff_compl_notMem_clubFilter hα).mpr hc)
  have hdiag : Set.diagInter (fun a ↦ (S ∩ g ⁻¹' {a})ᶜ) ∈ Order.clubFilter α hα :=
    (Order.isNormal_clubFilter hα).diagInter_mem hmem
  have hsub : Set.diagInter (fun a ↦ (S ∩ g ⁻¹' {a})ᶜ) ⊆ Sᶜ := by
    intro x hx hxS
    exact Set.mem_diagInter_iff.mp hx (g x) (hg x hxS) ⟨hxS, rfl⟩
  exact (Order.isStationary_iff_compl_notMem_clubFilter hα).mp hS
    (Filter.mem_of_superset hdiag hsub)

private lemma exists_mem_stationary_of_Ici {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) {S : Set α} (hS : IsStationary S) (b : α) :
    ∃ x ∈ S, b ≤ x := by
  have hclub : Set.Ici b ∈ Order.clubFilter α hα := Order.Ici_mem_clubFilter hα b
  obtain ⟨C, hC_sub, hC_club⟩ := Order.mem_clubFilter_iff.mp hclub
  obtain ⟨x, hxS, hxC⟩ := hS hC_club
  exact ⟨x, hxS, hC_sub hxC⟩

private lemma exists_bound_of_card_lt_toType {κ : Cardinal.{u}} (hreg : κ.IsRegular)
    {A : Set κ.ord.ToType} (hA : #A < κ) :
    ∃ b : κ.ord.ToType, ∀ a ∈ A, a < b := by
  have hlt' : #A < Order.cof κ.ord.ToType := by
    rwa [← Ordinal.cof_type, Ordinal.type_toType, hreg.cof_ord]
  have hnot_cof : ¬ IsCofinal A := fun hcof ↦ not_le_of_gt hlt' (Order.cof_le hcof)
  rw [IsCofinal] at hnot_cof
  push Not at hnot_cof
  exact hnot_cof

private lemma mk_Iio_toType_lt {κ : Cardinal.{u}} (a : κ.ord.ToType) :
    #(Set.Iio a) < κ := by
  have h := Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rwa [Cardinal.mk_ord_toType] at h

private lemma isStationary_cof_eq_aleph_one {κ : Cardinal.{u}} (hreg : κ.IsRegular)
    (hκ2 : Cardinal.aleph 2 ≤ κ) :
    IsStationary {ξ : κ.ord.ToType |
      ∀ A : Set κ.ord.ToType, A.Countable → (∀ a ∈ A, a < ξ) → ∃ b < ξ, ∀ a ∈ A, a < b} := by
  intro C hC
  have hgt : ∀ b : κ.ord.ToType, ∃ c ∈ C, b < c := fun b ↦ by
    let o := ((Ordinal.ToType.mk (o := κ.ord)).symm b).val
    have ho : o < κ.ord := ((Ordinal.ToType.mk (o := κ.ord)).symm b).property
    have hsucc : Order.succ o < κ.ord :=
      (Cardinal.isSuccLimit_ord hreg.aleph0_le).succ_lt ho
    let b' : κ.ord.ToType := Ordinal.ToType.mk ⟨Order.succ o, hsucc⟩
    have hbb' : b < b' := by
      have hlt : (Ordinal.ToType.mk (o := κ.ord)).symm b < ⟨Order.succ o, hsucc⟩ :=
        Subtype.mk_lt_mk.mpr (Order.lt_succ o)
      simpa [b'] using (Ordinal.ToType.mk (o := κ.ord)).lt_iff_lt.mpr hlt
    obtain ⟨c, hcC, hbc⟩ := hC.isCofinal b'
    exact ⟨c, hcC, hbb'.trans_le hbc⟩
  let nextC : κ.ord.ToType → κ.ord.ToType := fun b ↦ Classical.choose (hgt b)
  have hnextC_mem : ∀ b, nextC b ∈ C := fun b ↦ (Classical.choose_spec (hgt b)).1
  have hnextC_gt : ∀ b, b < nextC b := fun b ↦ (Classical.choose_spec (hgt b)).2
  let Ω₁ := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  let stepFn : ∀ α : Ω₁, (∀ β : Ω₁, β < α → κ.ord.ToType) → κ.ord.ToType := fun α ih ↦
    have hcard_lt : #(Set.range fun β : Set.Iio α ↦ ih β.val β.property) < κ :=
      (Cardinal.mk_range_le.trans_lt (mk_Iio_toType_lt α)).trans
        ((Cardinal.aleph_lt_aleph.mpr one_lt_two).trans_le hκ2)
    nextC (Classical.choose (exists_bound_of_card_lt_toType hreg hcard_lt))
  let g : Ω₁ → κ.ord.ToType := WellFounded.fix wellFounded_lt stepFn
  have hg_eq : ∀ α, g α = stepFn α (fun β _ ↦ g β) := fun α ↦ WellFounded.fix_eq _ _ α
  have hg_mem : ∀ α : Ω₁, g α ∈ C := fun α ↦ by rw [hg_eq]; exact hnextC_mem _
  have hg_strict : StrictMono g := fun β α hβα ↦ by
    rw [hg_eq α]
    have hcard_lt : #(Set.range fun γ : Set.Iio α ↦ g γ.val) < κ :=
      (Cardinal.mk_range_le.trans_lt (mk_Iio_toType_lt α)).trans
        ((Cardinal.aleph_lt_aleph.mpr one_lt_two).trans_le hκ2)
    have hle : g β < Classical.choose (exists_bound_of_card_lt_toType hreg hcard_lt) :=
      Classical.choose_spec (exists_bound_of_card_lt_toType hreg hcard_lt) (g β) ⟨⟨β, hβα⟩, rfl⟩
    exact hle.trans (hnextC_gt _)
  have hrange_lt : #(Set.range g) < κ := by
    calc #(Set.range g) ≤ #Ω₁ := Cardinal.mk_range_le
      _ = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
      _ < κ := (Cardinal.aleph_lt_aleph.mpr one_lt_two).trans_le hκ2
  obtain ⟨u, hu⟩ := exists_bound_of_card_lt_toType hreg hrange_lt
  let S_ub : Set κ.ord.ToType := {x : κ.ord.ToType | ∀ α : Ω₁, g α ≤ x}
  have hSub_ne : S_ub.Nonempty := ⟨u, fun α ↦ (hu (g α) ⟨α, rfl⟩).le⟩
  let ξ : κ.ord.ToType := WellFounded.min wellFounded_lt S_ub hSub_ne
  have hξ_ub : ∀ α : Ω₁, g α ≤ ξ := WellFounded.min_mem wellFounded_lt S_ub hSub_ne
  have hξ_lub : IsLUB (Set.range g) ξ :=
    ⟨by rintro _ ⟨α, rfl⟩; exact hξ_ub α,
     fun y hy ↦ le_of_not_gt fun hlt ↦
       WellFounded.not_lt_min wellFounded_lt S_ub (fun α ↦ hy ⟨α, rfl⟩) hlt⟩
  have : Nonempty Ω₁ := by
    have hpos : (0 : Ordinal.{u}) < (Cardinal.aleph 1 : Cardinal.{u}).ord :=
      Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one)
    exact ⟨Ordinal.ToType.mk ⟨0, hpos⟩⟩
  have hξC : ξ ∈ C :=
    (dirSupClosed_iff_of_linearOrder.mp hC.dirSupClosed)
      (by rintro _ ⟨α, rfl⟩; exact hg_mem α) (Set.range_nonempty g) hξ_lub
  refine ⟨ξ, ?_, hξC⟩
  intro A hA hA_lt
  have hstep : ∀ a ∈ A, ∃ α : Ω₁, a < g α := by
    intro a ha
    by_contra! hle
    exact not_le_of_gt (hA_lt a ha) (hξ_lub.2 (by rintro _ ⟨α, rfl⟩; exact hle α))
  choose φ hφ using fun a : A ↦ hstep a.val a.property
  have hφ_lt : #(Set.range φ) < Cardinal.aleph 1 :=
    (Cardinal.mk_range_le.trans (Cardinal.le_aleph0_iff_set_countable.mpr hA)).trans_lt
      Cardinal.aleph0_lt_aleph_one
  obtain ⟨α₀, hα₀⟩ := exists_bound_of_card_lt_toType Cardinal.isRegular_aleph_one hφ_lt
  let o₀ := ((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm α₀).val
  have ho₀ : o₀ < (Cardinal.aleph 1 : Cardinal.{u}).ord :=
    ((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm α₀).property
  have hs₀ := (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt ho₀
  let α₁ : Ω₁ := Ordinal.ToType.mk ⟨Order.succ o₀, hs₀⟩
  have hα₁ : α₀ < α₁ := by
    have hlt : (Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm α₀ <
        ⟨Order.succ o₀, hs₀⟩ := Subtype.mk_lt_mk.mpr (Order.lt_succ o₀)
    simpa [α₁] using
      (Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).lt_iff_lt.mpr hlt
  refine ⟨g α₀, (hg_strict hα₁).trans_le (hξ_ub α₁), fun a ha ↦ ?_⟩
  exact (hφ ⟨a, ha⟩).trans (hg_strict (hα₀ (φ ⟨a, ha⟩) ⟨⟨a, ha⟩, rfl⟩))

/-- **Abraham–Shelah $\kappa$-Chain Condition Theorem for Countable-Support Iterations**:
if $\kappa \ge \aleph_2$ is a regular cardinal and `I : CountableSupportIter κ.ord.ToType Q` is
any countable-support iteration whose proper open initial segments `I.InitialLt a` have density
`< κ`, then the full countable-support iteration `CountableSupportPoset I` satisfies
`HasChainCondition (CountableSupportPoset I) κ`. -/
theorem CountableSupportIter.hasChainCondition_poset {κ : Cardinal.{u}} (hreg : κ.IsRegular)
    (hκ2 : Cardinal.aleph 2 ≤ κ) {Q : κ.ord.ToType → Type u} [∀ a, Top (Q a)]
    (I : CountableSupportIter κ.ord.ToType Q)
    (hdense : ∀ a : κ.ord.ToType, HasDensityLt (I.InitialLt a) κ) :
    HasChainCondition (CountableSupportPoset I) κ := by
  have : Nonempty κ.ord.ToType := by
    have hpos : (0 : Ordinal.{u}) < κ.ord :=
      Cardinal.ord_pos.mpr ((Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).trans
        ((Cardinal.aleph_lt_aleph.mpr one_lt_two).trans_le hκ2))
    exact ⟨Ordinal.ToType.mk ⟨0, hpos⟩⟩
  have : IsRegularCardinalOrder κ.ord.ToType :=
    ⟨by rw [Ordinal.type_toType, ← Ordinal.cof_type κ.ord.ToType, Ordinal.type_toType,
      hreg.cof_ord]⟩
  refine ⟨fun A hA ↦ lt_of_not_ge fun hcard ↦ ?_⟩
  have hle : #κ.ord.ToType ≤ #A := by rwa [Cardinal.mk_ord_toType]
  obtain ⟨p⟩ := (Cardinal.le_def _ _).mp hle
  let S : Set κ.ord.ToType :=
    {ξ : κ.ord.ToType |
      ∀ B : Set κ.ord.ToType, B.Countable → (∀ a ∈ B, a < ξ) → ∃ b < ξ, ∀ a ∈ B, a < b}
  have hS_stat : IsStationary S := isStationary_cof_eq_aleph_one hreg hκ2
  have hS_bound : ∀ ξ ∈ S, ∃ b < ξ, ∀ c ∈ ((p ξ).val.supp : Set κ.ord.ToType), c < ξ → c < b := by
    intro ξ hξ
    refine hξ (((p ξ).val.supp : Set κ.ord.ToType) ∩ Set.Iio ξ)
      ((p ξ).val.toCond.countable_support'.mono Set.inter_subset_left) (fun _ h ↦ h.2) |>.imp
      fun b ⟨hb, hlt⟩ ↦ ⟨hb, fun c hc hcξ ↦ hlt c ⟨hc, hcξ⟩⟩
  classical
  let g : κ.ord.ToType → κ.ord.ToType := fun ξ ↦
    if h : ξ ∈ S then Classical.choose (hS_bound ξ h) else ξ
  have hg_reg : Set.IsRegressiveOn g S := fun ξ hξ ↦ by
    simp only [g, hξ, ↓reduceDIte]
    exact (Classical.choose_spec (hS_bound ξ hξ)).1
  have hneω : Order.cof κ.ord.ToType ≠ ℵ₀ := cof_toType_ord_ne_aleph0 hreg hκ2
  obtain ⟨a₀, ha₀_stat⟩ := fodor_clubFilter hneω hS_stat hg_reg
  have hS'_spec : ∀ ξ ∈ S ∩ g ⁻¹' {a₀},
      ∀ c ∈ ((p ξ).val.supp : Set κ.ord.ToType), c < ξ → c < a₀ := by
    intro ξ ⟨hξS, hξg⟩ c hc hcξ
    have hgξ : Classical.choose (hS_bound ξ hξS) = a₀ := by
      have : g ξ = a₀ := hξg
      simpa only [g, hξS, ↓reduceDIte] using this
    exact hgξ ▸ (Classical.choose_spec (hS_bound ξ hξS)).2 c hc hcξ
  have hS'_unbdd : ∀ b : κ.ord.ToType, ∃ ξ ∈ S ∩ g ⁻¹' {a₀}, b ≤ ξ :=
    fun b ↦ exists_mem_stationary_of_Ici hneω ha₀_stat b
  have hstep_bound : ∀ (t : Set κ.ord.ToType), #t < κ →
      ∃ ξ ∈ S ∩ g ⁻¹' {a₀}, (∀ x ∈ t, x < ξ) ∧
        ∀ x ∈ t, ∀ c ∈ ((p x).val.supp : Set κ.ord.ToType), c < ξ := by
    intro t ht
    let U : Set κ.ord.ToType := t ∪ ⋃ x ∈ t, ((p x).val.supp : Set κ.ord.ToType)
    have hU_lt : #U < κ := by
      have hbi : #(⋃ x ∈ t, ((p x).val.supp : Set κ.ord.ToType)) < κ := by
        have h1 : #(⋃ x ∈ t, ((p x).val.supp : Set κ.ord.ToType)) ≤
            Cardinal.sum fun x : t ↦ #((p x.val).val.supp : Set κ.ord.ToType) := by
          simpa only [Set.biUnion_eq_iUnion] using Cardinal.mk_iUnion_le_sum_mk
        have h2 : (Cardinal.sum fun x : t ↦ #((p x.val).val.supp : Set κ.ord.ToType)) ≤
            #t * ℵ₀ := by
          calc (Cardinal.sum fun x : t ↦ #((p x.val).val.supp : Set κ.ord.ToType))
              ≤ Cardinal.sum fun _ : t ↦ (ℵ₀ : Cardinal.{u}) :=
                Cardinal.sum_le_sum _ _ fun x ↦
                  Cardinal.le_aleph0_iff_set_countable.mpr (p x.val).val.toCond.countable_support'
            _ = #t * ℵ₀ := by simp [Cardinal.sum_const]
        exact (h1.trans h2).trans_lt (Cardinal.mul_lt_of_lt hreg.aleph0_le ht
          ((Cardinal.aleph0_lt_aleph_one.trans (Cardinal.aleph_lt_aleph.mpr one_lt_two)).trans_le
            hκ2))
      exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hreg.aleph0_le ht hbi)
    obtain ⟨b, hb⟩ := exists_bound_of_card_lt_toType hreg hU_lt
    obtain ⟨ξ, hξS', hbξ⟩ := hS'_unbdd b
    refine ⟨ξ, hξS', fun x hx ↦ (hb x (Or.inl hx)).trans_le hbξ,
      fun x hx c hc ↦ (hb c (Or.inr (Set.mem_biUnion hx hc))).trans_le hbξ⟩
  let ηStep : ∀ γ : κ.ord.ToType, (∀ δ : κ.ord.ToType, δ < γ → κ.ord.ToType) → κ.ord.ToType :=
    fun γ ih ↦
      have hcard_lt : #(Set.range fun δ : Set.Iio γ ↦ ih δ.val δ.property) < κ :=
        Cardinal.mk_range_le.trans_lt (mk_Iio_toType_lt γ)
      Classical.choose (hstep_bound _ hcard_lt)
  let η : κ.ord.ToType → κ.ord.ToType := WellFounded.fix wellFounded_lt ηStep
  have hη_eq : ∀ γ, η γ = ηStep γ (fun δ _ ↦ η δ) := fun γ ↦ WellFounded.fix_eq _ _ γ
  have hη_mem : ∀ γ : κ.ord.ToType, η γ ∈ S ∩ g ⁻¹' {a₀} := fun γ ↦ by
    rw [hη_eq γ]
    have hcard_lt : #(Set.range fun δ : Set.Iio γ ↦ η δ.val) < κ :=
      Cardinal.mk_range_le.trans_lt (mk_Iio_toType_lt γ)
    exact (Classical.choose_spec (hstep_bound (Set.range fun δ : Set.Iio γ ↦ η δ.val) hcard_lt)).1
  have hη_strict : StrictMono η := fun δ γ hδγ ↦ by
    rw [hη_eq γ]
    have hcard_lt : #(Set.range fun x : Set.Iio γ ↦ η x.val) < κ :=
      Cardinal.mk_range_le.trans_lt (mk_Iio_toType_lt γ)
    exact (Classical.choose_spec (hstep_bound (Set.range fun x : Set.Iio γ ↦ η x.val) hcard_lt)).2.1
      (η δ) ⟨⟨δ, hδγ⟩, rfl⟩
  have hη_supp : ∀ {δ γ : κ.ord.ToType}, δ < γ →
      ∀ c ∈ ((p (η δ)).val.supp : Set κ.ord.ToType), c < η γ := fun {δ γ} hδγ c hc ↦ by
    rw [hη_eq γ]
    have hcard_lt : #(Set.range fun x : Set.Iio γ ↦ η x.val) < κ :=
      Cardinal.mk_range_le.trans_lt (mk_Iio_toType_lt γ)
    exact (Classical.choose_spec (hstep_bound (Set.range fun x : Set.Iio γ ↦ η x.val) hcard_lt)).2.2
      (η δ) ⟨⟨δ, hδγ⟩, rfl⟩ c hc
  obtain ⟨D, hD_dense, hD_card⟩ := hdense a₀
  have hpick : ∀ γ : κ.ord.ToType, ∃ d : D, d.val ≤ (p (η γ)).val.truncLt a₀ := fun γ ↦
    let ⟨d, hdp, hdD⟩ := isDense_iff.mp hD_dense ((p (η γ)).val.truncLt a₀); ⟨⟨d, hdD⟩, hdp⟩
  choose d hd using hpick
  have hnot_inj : ¬ Function.Injective d := fun hinj ↦
    not_lt_of_ge ((Cardinal.mk_ord_toType κ).symm.trans_le (Cardinal.mk_le_of_injective hinj))
      hD_card
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨δ₁, δ₂, hd_eq, hne⟩ := hnot_inj
  wlog hlt : δ₁ < δ₂ generalizing δ₁ δ₂
  · exact this δ₂ δ₁ hd_eq.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  let u : CountableSupportPoset I :=
    CountableSupportPoset.splice a₀ (d δ₁).val.val (p (η δ₁)).val
  let r : CountableSupportPoset I := CountableSupportPoset.splice (η δ₂) u (p (η δ₂)).val
  have ha₀_le : a₀ ≤ η δ₂ :=
    (show g (η δ₂) = a₀ from (hη_mem δ₂).2) ▸ (hg_reg (η δ₂) (hη_mem δ₂).1).le
  have hr₁ : r ≤ (p (η δ₁)).val := fun c ↦ by
    by_cases hc₁ : c < a₀
    · have hc₂ : c < η δ₂ := hc₁.trans_le ha₀_le
      have hseg : r.toCond.truncSeg c = (d δ₁).val.val.toCond.truncSeg c :=
        CountableSupportCond.truncSeg_eq_of_forall_lt fun x hxc ↦ by
          change r x = (d δ₁).val.val x
          simp [r, u, hxc.trans hc₁, (hxc.trans hc₁).trans_le ha₀_le]
      rw [hseg]
      have hrc : r c = (d δ₁).val.val c := by simp [r, u, hc₁, hc₂]
      rw [hrc]
      have h1 : I.StageLe c ((d δ₁).val.val.toCond.truncSeg c) ((d δ₁).val.val c)
          ((p (η δ₁)).val.trunc a₀ c) := Subtype.mk_le_mk.mp (hd δ₁) c
      rwa [CountableSupportPoset.trunc_apply_of_lt hc₁] at h1
    · by_cases hc₂ : c < η δ₂
      · have hrc : r c = (p (η δ₁)).val c := by simp [r, u, hc₂, le_of_not_gt hc₁]
        rw [hrc]; exact I.stageLe_refl c _ _
      · have hp₁ : (p (η δ₁)).val c = ⊤ := by
          by_contra hne_top
          exact not_lt_of_ge (le_of_not_gt hc₂) (hη_supp hlt c hne_top)
        rw [hp₁]; exact I.stageLe_top c _ _
  have hr₂ : r ≤ (p (η δ₂)).val := fun c ↦ by
    by_cases hc₁ : c < a₀
    · have hc₂ : c < η δ₂ := hc₁.trans_le ha₀_le
      have hseg : r.toCond.truncSeg c = (d δ₂).val.val.toCond.truncSeg c :=
        CountableSupportCond.truncSeg_eq_of_forall_lt fun x hxc ↦ by
          change r x = (d δ₂).val.val x
          simp [r, u, hd_eq, hxc.trans hc₁, (hxc.trans hc₁).trans_le ha₀_le]
      rw [hseg]
      have hrc : r c = (d δ₂).val.val c := by simp [r, u, hc₁, hc₂, hd_eq]
      rw [hrc]
      have h2 : I.StageLe c ((d δ₂).val.val.toCond.truncSeg c) ((d δ₂).val.val c)
          ((p (η δ₂)).val.trunc a₀ c) := Subtype.mk_le_mk.mp (hd δ₂) c
      rwa [CountableSupportPoset.trunc_apply_of_lt hc₁] at h2
    · by_cases hc₂ : c < η δ₂
      · have hp₂ : (p (η δ₂)).val c = ⊤ := by
          by_contra hne_top
          exact hc₁ (hS'_spec (η δ₂) (hη_mem δ₂) c hne_top hc₂)
        rw [hp₂]; exact I.stageLe_top c _ _
      · have hrc : r c = (p (η δ₂)).val c := by simp [r, le_of_not_gt hc₂]
        rw [hrc]; exact I.stageLe_refl c _ _
  have hcomp : Compat (p (η δ₁)).val (p (η δ₂)).val := compat_iff.mpr ⟨r, hr₁, hr₂⟩
  have hne_p : (p (η δ₁)).val ≠ (p (η δ₂)).val :=
    Subtype.coe_ne_coe.mpr (p.injective.ne (hη_strict hlt).ne)
  exact isAntichain_compat_iff.mp hA (p (η δ₁)).property (p (η δ₂)).property hne_p hcomp

/-- Cardinality bound on open initial segments `I.InitialLt a` of a countable-support iteration:
`#(I.InitialLt a) ≤ (#(Set.Iio a) * (⨆ b : Set.Iio a, #(Q b.1)) + 1) ^ ℵ₀`. -/
theorem CountableSupportIter.card_initialLt_le {α : Type u} [LinearOrder α]
    {Q : α → Type u} [∀ a, Top (Q a)] (I : CountableSupportIter α Q) (a : α) :
    #(I.InitialLt a) ≤ (#(Set.Iio a) * (⨆ b : Set.Iio a, #(Q b.val)) + 1) ^ ℵ₀ := by
  classical
  let S := Set.Iio a
  let M : Cardinal.{u} := ⨆ b : S, #(Q b.val)
  let T := (Σ b : S, Q b.val)
  have hT : #T ≤ #S * M := by
    rw [Cardinal.mk_sigma]
    calc (Cardinal.sum fun b : S ↦ #(Q b.val))
        ≤ Cardinal.sum fun _ : S ↦ M :=
          Cardinal.sum_le_sum _ _ fun b ↦ le_ciSup Cardinal.bddAbove_of_small b
      _ = #S * M := by simp [Cardinal.sum_const]
  let encode : I.InitialLt a → (ℕ → Option T) := fun p ↦
    if hne : (p.val.supp : Set α).Nonempty then
      let e := Classical.choose (p.val.toCond.countable_support'.exists_eq_range hne)
      fun n ↦
        if hlt : e n < a then some ⟨⟨e n, hlt⟩, p.val (e n)⟩ else none
    else fun _ ↦ none
  have hinj : Function.Injective encode := fun p₁ p₂ hEq ↦ by
    refine Subtype.ext (CountableSupportPoset.ext fun c ↦ ?_)
    by_cases hca : c < a
    · by_cases hp₁ : p₁.val c = ⊤
      · by_cases hp₂ : p₂.val c = ⊤
        · exact hp₁.trans hp₂.symm
        · exfalso
          have hc₂ : c ∈ (p₂.val.supp : Set α) := hp₂
          have hne₂ : (p₂.val.supp : Set α).Nonempty := ⟨c, hc₂⟩
          have hspec₂ := Classical.choose_spec
              (p₂.val.toCond.countable_support'.exists_eq_range hne₂)
          obtain ⟨n, hn⟩ : c ∈ Set.range
              (Classical.choose (p₂.val.toCond.countable_support'.exists_eq_range hne₂)) :=
            hspec₂ ▸ hc₂
          have hv := congrFun hEq n
          simp only [encode, hne₂, ↓reduceDIte, hn, hca] at hv
          by_cases hne₁ : (p₁.val.supp : Set α).Nonempty
          · simp only [hne₁, ↓reduceDIte] at hv
            by_cases hlt₁ : Classical.choose
                (p₁.val.toCond.countable_support'.exists_eq_range hne₁) n < a
            · simp only [hlt₁, ↓reduceDIte, Option.some.injEq] at hv
              have hce : Classical.choose
                  (p₁.val.toCond.countable_support'.exists_eq_range hne₁) n = c :=
                (congrArg (fun x : T ↦ x.1.val) hv).trans hn
              have hc_supp₁ : c ∈ support p₁.val.toCond.toFun := by
                rw [Classical.choose_spec (p₁.val.toCond.countable_support'.exists_eq_range hne₁)]
                exact ⟨n, hce⟩
              exact hc_supp₁ hp₁
            · simp only [hlt₁, ↓reduceDIte] at hv; cases hv
          · simp only [hne₁, ↓reduceDIte] at hv; cases hv
      · have hc₁ : c ∈ (p₁.val.supp : Set α) := hp₁
        have hne₁ : (p₁.val.supp : Set α).Nonempty := ⟨c, hc₁⟩
        have hspec₁ := Classical.choose_spec (p₁.val.toCond.countable_support'.exists_eq_range hne₁)
        obtain ⟨n, hn⟩ : c ∈ Set.range
            (Classical.choose (p₁.val.toCond.countable_support'.exists_eq_range hne₁)) :=
          hspec₁ ▸ hc₁
        have hv := congrFun hEq n
        simp only [encode, hne₁, ↓reduceDIte, hn, hca] at hv
        by_cases hne₂ : (p₂.val.supp : Set α).Nonempty
        · simp only [hne₂, ↓reduceDIte] at hv
          by_cases hlt₂ : Classical.choose
              (p₂.val.toCond.countable_support'.exists_eq_range hne₂) n < a
          · simp only [hlt₂, ↓reduceDIte, Option.some.injEq] at hv
            have hce : Classical.choose
                (p₂.val.toCond.countable_support'.exists_eq_range hne₂) n = c :=
              (congrArg (fun x : T ↦ x.1.val) hv.symm).trans hn
            have hheq : HEq (p₁.val (Classical.choose
                (p₁.val.toCond.countable_support'.exists_eq_range hne₁) n))
                (p₂.val (Classical.choose
                (p₂.val.toCond.countable_support'.exists_eq_range hne₂) n)) :=
              (Sigma.mk.inj_iff.mp hv).2
            rw [hn, hce] at hheq
            exact eq_of_heq hheq
          · simp only [hlt₂, ↓reduceDIte] at hv; cases hv
        · simp only [hne₂, ↓reduceDIte] at hv; cases hv
    · exact (p₁.property c (le_of_not_gt hca)).trans (p₂.property c (le_of_not_gt hca)).symm
  calc #(I.InitialLt a) ≤ #(ℕ → Option T) := Cardinal.mk_le_of_injective hinj
    _ = (#(Option T)) ^ ℵ₀ := by rw [Cardinal.mk_arrow, Cardinal.mk_nat]; simp
    _ = (#T + 1) ^ ℵ₀ := by simp [Cardinal.mk_option]
    _ ≤ (#S * M + 1) ^ ℵ₀ := Cardinal.power_le_power_right (add_le_add_left hT 1)

/-- **Abraham–Shelah $\kappa$-cc under Stagewise Cardinality Bounds**: if $\kappa \ge \aleph_2$ is
regular with $\mu^{\aleph_0} < \kappa$ for all $\mu < \kappa$, and every stage carrier satisfies
`#(Q a) < κ`, then `CountableSupportPoset I` satisfies `HasChainCondition _ κ`. -/
theorem CountableSupportIter.hasChainCondition_poset_of_stage_card_lt {κ : Cardinal.{u}}
    (hreg : κ.IsRegular) (hκ2 : Cardinal.aleph 2 ≤ κ)
    (hpow : ∀ μ : Cardinal.{u}, μ < κ → μ ^ ℵ₀ < κ)
    {Q : κ.ord.ToType → Type u} [∀ a, Top (Q a)]
    (I : CountableSupportIter κ.ord.ToType Q) (hQ : ∀ a, #(Q a) < κ) :
    HasChainCondition (CountableSupportPoset I) κ := by
  refine I.hasChainCondition_poset hreg hκ2 fun a ↦ hasDensityLt_of_card_lt ?_
  have hIio : #(Set.Iio a) < κ := mk_Iio_toType_lt a
  have hsup : (⨆ b : Set.Iio a, #(Q b.val)) < κ :=
    Cardinal.iSup_lt_of_lt_cof_ord (hreg.cof_ord.symm ▸ hIio) fun b ↦ hQ b.val
  have hbase : #(Set.Iio a) * (⨆ b : Set.Iio a, #(Q b.val)) + 1 < κ :=
    Cardinal.add_lt_of_lt hreg.aleph0_le (Cardinal.mul_lt_of_lt hreg.aleph0_le hIio hsup)
      (Cardinal.one_lt_aleph0.trans_le hreg.aleph0_le)
  exact (I.card_initialLt_le a).trans_lt (hpow _ hbase)

private lemma succ_aleph_one_eq_aleph_two :
    Order.succ (Cardinal.aleph 1 : Cardinal.{u}) = Cardinal.aleph 2 := by
  rw [Cardinal.succ_aleph]; norm_num

private lemma isRegular_aleph_two : (Cardinal.aleph 2 : Cardinal.{u}).IsRegular :=
  succ_aleph_one_eq_aleph_two ▸ Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph 1)

/-- Under $\mathrm{CH}$ (`2 ^ ℵ₀ = ℵ₁`), every cardinal $\mu < \aleph_2$ satisfies
$\mu^{\aleph_0} \le \aleph_1 < \aleph_2$. -/
theorem power_aleph0_lt_aleph_two_of_ch (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = Cardinal.aleph 1)
    {μ : Cardinal.{u}} (hμ : μ < Cardinal.aleph 2) :
    μ ^ ℵ₀ < Cardinal.aleph 2 := by
  have hle : μ ≤ Cardinal.aleph 1 :=
    Order.le_of_lt_succ (succ_aleph_one_eq_aleph_two.symm ▸ hμ)
  have hpow1 : (Cardinal.aleph 1 : Cardinal.{u}) ^ ℵ₀ = Cardinal.aleph 1 := by
    calc (Cardinal.aleph 1 : Cardinal.{u}) ^ ℵ₀
        = ((2 : Cardinal.{u}) ^ ℵ₀) ^ ℵ₀ := by rw [hCH]
      _ = 2 ^ (ℵ₀ * ℵ₀) := Cardinal.power_mul.symm
      _ = 2 ^ ℵ₀ := by rw [Cardinal.mul_eq_self le_rfl]
      _ = Cardinal.aleph 1 := hCH
  exact ((Cardinal.power_le_power_right hle).trans_eq hpow1).trans_lt
    (Cardinal.aleph_lt_aleph.mpr one_lt_two)

/-- **Hausdorff specialization under $\mathrm{CH}$**: if $2^{\aleph_0} = \aleph_1$, then
$\aleph_2^{\aleph_0} = \aleph_2$. -/
theorem aleph_two_power_aleph0_eq (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = Cardinal.aleph 1) :
    (Cardinal.aleph 2 : Cardinal.{u}) ^ ℵ₀ = Cardinal.aleph 2 := by
  refine le_antisymm ?_ (Cardinal.self_le_power _ Cardinal.one_lt_aleph0.le)
  let Ω₂ := (Cardinal.aleph 2 : Cardinal.{u}).ord.ToType
  have hbound : ∀ f : ℕ → Ω₂, ∃ a : Ω₂, ∀ n : ℕ, f n < a := fun f ↦ by
    have hlt : #(Set.range f) < Cardinal.aleph 2 :=
      (Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range f)).trans_lt
        (Cardinal.aleph0_lt_aleph_one.trans (Cardinal.aleph_lt_aleph.mpr one_lt_two))
    obtain ⟨a, ha⟩ := exists_bound_of_card_lt_toType isRegular_aleph_two hlt
    exact ⟨a, fun n ↦ ha (f n) ⟨n, rfl⟩⟩
  let g : (ℕ → Ω₂) → (Σ a : Ω₂, ℕ → Set.Iio a) := fun f ↦
    let a := Classical.choose (hbound f)
    ⟨a, fun n ↦ ⟨f n, Classical.choose_spec (hbound f) n⟩⟩
  have hinj : Function.Injective g := fun f₁ f₂ hEq ↦ by
    funext n
    exact congrArg (fun p : (Σ a : Ω₂, ℕ → Set.Iio a) ↦ (p.2 n).val) hEq
  calc (Cardinal.aleph 2 : Cardinal.{u}) ^ ℵ₀
      = #(ℕ → Ω₂) := by
          rw [Cardinal.mk_arrow, Cardinal.mk_ord_toType, Cardinal.mk_nat]; simp
    _ ≤ #(Σ a : Ω₂, ℕ → Set.Iio a) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.sum fun a : Ω₂ ↦ #(ℕ → Set.Iio a) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum fun _ : Ω₂ ↦ (Cardinal.aleph 2 : Cardinal.{u}) := by
        refine Cardinal.sum_le_sum _ _ fun a ↦ ?_
        have ha : #(ℕ → Set.Iio a) = #(Set.Iio a) ^ ℵ₀ := by
          rw [Cardinal.mk_arrow, Cardinal.mk_nat]; simp
        rw [ha]
        exact (power_aleph0_lt_aleph_two_of_ch hCH (mk_Iio_toType_lt a)).le
    _ = #Ω₂ * Cardinal.aleph 2 := by simp [Cardinal.sum_const]
    _ = Cardinal.aleph 2 * Cardinal.aleph 2 := by rw [Cardinal.mk_ord_toType]
    _ = Cardinal.aleph 2 := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 2)

/-- **Combined Shelah Properness + Abraham–Shelah $\aleph_2$-cc Theorem under $\mathrm{CH}$**:
for a countable-support iteration of length $\omega_2$ with stagewise antichain mixing, proper
stages, and stage carriers of size `< ℵ₂`, under $2^{\aleph_0} = \aleph_1$ the full poset
`CountableSupportPoset I` is both proper and $\aleph_2$-cc. -/
theorem CountableSupportIter.aleph_two_isProper_and_hasChainCondition
    (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = Cardinal.aleph 1)
    {Q : (Cardinal.aleph 2 : Cardinal.{u}).ord.ToType → Type u} [∀ a, Top (Q a)]
    (I : CountableSupportIter (Cardinal.aleph 2 : Cardinal.{u}).ord.ToType Q)
    (hmix : I.HasStageAntichainMixing) (hprop : ∀ a, I.IsProperStage a)
    (hQ : ∀ a, #(Q a) < Cardinal.aleph 2) :
    IsProper (CountableSupportPoset I) ∧
      HasChainCondition (CountableSupportPoset I) (Cardinal.aleph 2) :=
  ⟨I.isProper_poset hmix hprop,
    I.hasChainCondition_poset_of_stage_card_lt isRegular_aleph_two le_rfl
      (fun _ hμ ↦ power_aleph0_lt_aleph_two_of_ch hCH hμ) hQ⟩

end AbrahamShelahCC

end Forcing
