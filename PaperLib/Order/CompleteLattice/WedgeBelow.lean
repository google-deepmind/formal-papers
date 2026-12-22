/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Raney's Wedge-Below and Co-Wedge-Below Relations

This module develops Raney's wedge-below (`PaperLib.Order.WedgeBelow`) and co-wedge-below
(`PaperLib.Order.CoWedgeBelow`) relations in ordered sets and complete lattices, Raney's (1953)
characterization of completely distributive lattices, and concrete positive and negative witnesses.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.Order.WedgeBelow`, `PaperLib.Order.CoWedgeBelow`: Raney's wedge-below and
  co-wedge-below relations, with unfolding lemmas (`PaperLib.Order.wedgeBelow_def`,
  `PaperLib.Order.wedgeBelow_iff`, `PaperLib.Order.coWedgeBelow_def`,
  `PaperLib.Order.coWedgeBelow_iff`) and `OrderDual` equivalences
  (`PaperLib.Order.coWedgeBelow_toDual_iff`, `PaperLib.Order.wedgeBelow_toDual_iff`,
  `PaperLib.Order.coWedgeBelow_ofDual_iff`, `PaperLib.Order.wedgeBelow_ofDual_iff`,
  `PaperLib.Order.coWedgeBelow_iff_wedgeBelow_toDual`,
  `PaperLib.Order.wedgeBelow_iff_coWedgeBelow_ofDual`).
- `PaperLib.Order.not_wedgeBelow_bot`, `PaperLib.Order.not_wedgeBelow_bot_bot`,
  `PaperLib.Order.bot_wedgeBelow_iff`, `PaperLib.Order.bot_wedgeBelow_of_ne_bot`,
  `PaperLib.Order.WedgeBelow.mono`, `PaperLib.Order.WedgeBelow.le`,
  `PaperLib.Order.WedgeBelow.trans`, and duals `PaperLib.Order.not_coWedgeBelow_top`,
  `PaperLib.Order.not_coWedgeBelow_top_top`, `PaperLib.Order.top_coWedgeBelow_iff`,
  `PaperLib.Order.top_coWedgeBelow_of_ne_top`, `PaperLib.Order.CoWedgeBelow.mono`,
  `PaperLib.Order.CoWedgeBelow.le`, `PaperLib.Order.CoWedgeBelow.trans`: complete-lattice
  monotonicity, reflexivity-bound, and extremum rules.
- `PaperLib.Order.sSup_wedgeBelow_eq`, `PaperLib.Order.sInf_coWedgeBelow_eq`,
  `PaperLib.Order.completelyDistribLatticeOfWedgeBelow`,
  `PaperLib.Order.completelyDistribLatticeOfCoWedgeBelow`,
  `PaperLib.Order.nonempty_completelyDistribLattice_iff_forall_eq_sSup_wedgeBelow`,
  `PaperLib.Order.nonempty_completelyDistribLattice_iff_forall_eq_sInf_coWedgeBelow`,
  `PaperLib.Order.nonempty_completelyDistribLattice_toLE_iff_forall_eq_sSup_wedgeBelow`: Raney's
  (1953) characterization of completely distributive lattices.
- `PaperLib.Order.wedgeBelow_sSup_iff`, `PaperLib.Order.wedgeBelow_iSup_iff`,
  `PaperLib.Order.wedgeBelow_biSup_iff`, `PaperLib.Order.wedgeBelow_sup_iff`,
  `PaperLib.Order.coWedgeBelow_sInf_iff`, `PaperLib.Order.coWedgeBelow_iInf_iff`,
  `PaperLib.Order.coWedgeBelow_biInf_iff`, `PaperLib.Order.coWedgeBelow_inf_iff`,
  `PaperLib.Order.exists_ne_bot_wedgeBelow_of_ne_bot`,
  `PaperLib.Order.exists_ne_top_coWedgeBelow_of_ne_top`,
  `PaperLib.Order.WedgeBelow.exists_between`, `PaperLib.Order.CoWedgeBelow.exists_between`:
  join/meet-primality, non-bottom/non-top density, and interpolation in completely distributive
  lattices.
- `PaperLib.Order.wedgeBelow_bool_iff`, `PaperLib.Order.coWedgeBelow_bool_iff`,
  `PaperLib.Order.sSup_wedgeBelow_eq_bool`, `PaperLib.Order.sInf_coWedgeBelow_eq_bool`,
  `PaperLib.Order.wedgeBelow_fin_three_iff`, `PaperLib.Order.coWedgeBelow_fin_three_iff`,
  `PaperLib.Order.sSup_wedgeBelow_eq_fin_three`,
  `PaperLib.Order.sInf_coWedgeBelow_eq_fin_three`: concrete positive witnesses on `Bool` and
  `Fin 3`.
- `PaperLib.Order.M3`, `PaperLib.Order.M3.sSup_wedgeBelow_atomA_ne`,
  `PaperLib.Order.M3.sInf_coWedgeBelow_atomA_ne`, `PaperLib.Order.M3.exists_sSup_wedgeBelow_ne`,
  `PaperLib.Order.M3.exists_sInf_coWedgeBelow_ne`,
  `PaperLib.Order.M3.not_nonempty_completelyDistribLattice`,
  `PaperLib.Order.M3.not_nonempty_completelyDistribLattice_toLE`: negative sharpness witness
  showing that a general `CompleteLattice` (`M₃`) need not satisfy Raney's identity.

## References

- G. N. Raney, *A Subdirect-Union Representation for Completely Distributive Complete Lattices*,
  Proc. Amer. Math. Soc. (1953), `doi:10.1090/s0002-9939-1953-0058568-4`.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  `doi:10.1007/978-3-642-67678-9`, ISBN `3-540-10111-X`, `MR614752`.
* Yinglong Song, Jinbo Yang, *Strongly Continuous Domains*, arXiv:2211.07163 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order

section Basic

variable {P : Type*}

/-- Raney's wedge-below relation: `x` is wedge-below `y` (`x ◁ y`) if every subset `A : Set P`
with `y ≤ sSup A` contains an element `a ∈ A` satisfying `x ≤ a`. -/
@[expose] def WedgeBelow [LE P] [SupSet P] (x y : P) : Prop :=
  ∀ A : Set P, y ≤ sSup A → ∃ a ∈ A, x ≤ a

/-- Raney's co-wedge-below relation: `x` is co-wedge-below `y` (`x ◁^{co} y`) if every subset
`A : Set P` with `sInf A ≤ y` contains an element `a ∈ A` satisfying `a ≤ x`. -/
@[expose] def CoWedgeBelow [LE P] [InfSet P] (x y : P) : Prop :=
  ∀ A : Set P, sInf A ≤ y → ∃ a ∈ A, a ≤ x

/-- Definitional unfolding of `PaperLib.Order.WedgeBelow`. -/
theorem wedgeBelow_def [LE P] [SupSet P] (x y : P) :
    WedgeBelow x y = ∀ A : Set P, y ≤ sSup A → ∃ a ∈ A, x ≤ a := rfl

/-- Definitional equivalence for `PaperLib.Order.WedgeBelow`. -/
theorem wedgeBelow_iff [LE P] [SupSet P] {x y : P} :
    WedgeBelow x y ↔ ∀ A : Set P, y ≤ sSup A → ∃ a ∈ A, x ≤ a := Iff.rfl

/-- Definitional unfolding of `PaperLib.Order.CoWedgeBelow`. -/
theorem coWedgeBelow_def [LE P] [InfSet P] (x y : P) :
    CoWedgeBelow x y = ∀ A : Set P, sInf A ≤ y → ∃ a ∈ A, a ≤ x := rfl

/-- Definitional equivalence for `PaperLib.Order.CoWedgeBelow`. -/
theorem coWedgeBelow_iff [LE P] [InfSet P] {x y : P} :
    CoWedgeBelow x y ↔ ∀ A : Set P, sInf A ≤ y → ∃ a ∈ A, a ≤ x := Iff.rfl

/-- `CoWedgeBelow` on `OrderDual` reduces to `WedgeBelow` on the original order. -/
@[simp, grind =]
theorem coWedgeBelow_toDual_iff [LE P] [SupSet P] {x y : P} :
    CoWedgeBelow (OrderDual.toDual x) (OrderDual.toDual y) ↔ WedgeBelow x y := by
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · have hA' : sInf (OrderDual.ofDual ⁻¹' A) ≤ OrderDual.toDual y := by
      rw [← toDual_sSup]
      exact OrderDual.toDual_le_toDual.mpr hA
    obtain ⟨a, ha, hax⟩ := h (OrderDual.ofDual ⁻¹' A) hA'
    exact ⟨OrderDual.ofDual a, ha, OrderDual.le_toDual.mp hax⟩
  · have hA' : y ≤ sSup (OrderDual.toDual ⁻¹' A) := by
      rw [← ofDual_sInf]
      exact OrderDual.toDual_le.mp hA
    obtain ⟨a, ha, hxa⟩ := h (OrderDual.toDual ⁻¹' A) hA'
    exact ⟨OrderDual.toDual a, ha, OrderDual.toDual_le_toDual.mpr hxa⟩

/-- `WedgeBelow` on `OrderDual` reduces to `CoWedgeBelow` on the original order. -/
@[simp, grind =]
theorem wedgeBelow_toDual_iff [LE P] [InfSet P] {x y : P} :
    WedgeBelow (OrderDual.toDual x) (OrderDual.toDual y) ↔ CoWedgeBelow x y := by
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · have hA' : OrderDual.toDual y ≤ sSup (OrderDual.ofDual ⁻¹' A) := by
      rw [← toDual_sInf]
      exact OrderDual.toDual_le_toDual.mpr hA
    obtain ⟨a, ha, hxa⟩ := h (OrderDual.ofDual ⁻¹' A) hA'
    exact ⟨OrderDual.ofDual a, ha, OrderDual.toDual_le.mp hxa⟩
  · have hA' : sInf (OrderDual.toDual ⁻¹' A) ≤ y := by
      rw [← ofDual_sSup]
      exact OrderDual.le_toDual.mp hA
    obtain ⟨a, ha, hax⟩ := h (OrderDual.toDual ⁻¹' A) hA'
    exact ⟨OrderDual.toDual a, ha, OrderDual.toDual_le_toDual.mpr hax⟩

/-- `CoWedgeBelow` evaluated at `OrderDual.ofDual` reduces to `WedgeBelow`. -/
@[simp, grind =]
theorem coWedgeBelow_ofDual_iff [LE P] [InfSet P] {x y : Pᵒᵈ} :
    CoWedgeBelow (OrderDual.ofDual x) (OrderDual.ofDual y) ↔ WedgeBelow x y :=
  (wedgeBelow_toDual_iff (x := OrderDual.ofDual x) (y := OrderDual.ofDual y)).symm

/-- `WedgeBelow` evaluated at `OrderDual.ofDual` reduces to `CoWedgeBelow`. -/
@[simp, grind =]
theorem wedgeBelow_ofDual_iff [LE P] [SupSet P] {x y : Pᵒᵈ} :
    WedgeBelow (OrderDual.ofDual x) (OrderDual.ofDual y) ↔ CoWedgeBelow x y :=
  (coWedgeBelow_toDual_iff (x := OrderDual.ofDual x) (y := OrderDual.ofDual y)).symm

/-- `CoWedgeBelow` on `P` equals `WedgeBelow` on `Pᵒᵈ` via `OrderDual.toDual`. -/
theorem coWedgeBelow_iff_wedgeBelow_toDual [LE P] [InfSet P] {x y : P} :
    CoWedgeBelow x y ↔ WedgeBelow (OrderDual.toDual x) (OrderDual.toDual y) :=
  wedgeBelow_toDual_iff.symm

/-- `WedgeBelow` on `Pᵒᵈ` equals `CoWedgeBelow` on `P` via `OrderDual.ofDual`. -/
theorem wedgeBelow_iff_coWedgeBelow_ofDual [LE P] [InfSet P] {x y : Pᵒᵈ} :
    WedgeBelow x y ↔ CoWedgeBelow (OrderDual.ofDual x) (OrderDual.ofDual y) :=
  coWedgeBelow_ofDual_iff.symm

/-- `WedgeBelow` is antitone in the left argument and monotone in the right argument. -/
theorem WedgeBelow.mono [Preorder P] [SupSet P] {x' x y y' : P}
    (hx : x' ≤ x) (h : WedgeBelow x y) (hy : y ≤ y') : WedgeBelow x' y' := by
  intro A hA
  obtain ⟨a, ha, hxa⟩ := h A (hy.trans hA)
  exact ⟨a, ha, hx.trans hxa⟩

/-- `CoWedgeBelow` is monotone in the left argument and antitone in the right argument. -/
theorem CoWedgeBelow.mono [Preorder P] [InfSet P] {x x' y' y : P}
    (hx : x ≤ x') (h : CoWedgeBelow x y) (hy : y' ≤ y) : CoWedgeBelow x' y' := by
  intro A hA
  obtain ⟨a, ha, hax⟩ := h A (hA.trans hy)
  exact ⟨a, ha, hax.trans hx⟩

end Basic

section CompleteLattice

variable {L : Type*} [CompleteLattice L]

/-- No element of a complete lattice is wedge-below `⊥`. -/
@[simp]
theorem not_wedgeBelow_bot {x : L} : ¬ WedgeBelow x (⊥ : L) := by
  intro h
  obtain ⟨a, ha, _⟩ := h ∅ (by simp)
  exact ha

/-- `⊥` is never wedge-below itself. -/
theorem not_wedgeBelow_bot_bot : ¬ WedgeBelow (⊥ : L) (⊥ : L) :=
  not_wedgeBelow_bot

/-- `⊥` is wedge-below `y` if and only if `y ≠ ⊥`. -/
@[simp, grind =]
theorem bot_wedgeBelow_iff {y : L} : WedgeBelow (⊥ : L) y ↔ y ≠ ⊥ := by
  refine ⟨fun h hy ↦ ?_, fun hy A hA ↦ ?_⟩
  · subst hy
    exact not_wedgeBelow_bot h
  · by_cases hAemp : A = ∅
    · subst hAemp
      simp only [sSup_empty, le_bot_iff] at hA
      exact (hy hA).elim
    · obtain ⟨a, ha⟩ := Set.ne_empty_iff_nonempty.mp hAemp
      exact ⟨a, ha, bot_le⟩

/-- If `y ≠ ⊥`, then `⊥` is wedge-below `y`. -/
theorem bot_wedgeBelow_of_ne_bot {y : L} (hy : y ≠ ⊥) : WedgeBelow (⊥ : L) y :=
  bot_wedgeBelow_iff.mpr hy

/-- If `x` is wedge-below `y` in a complete lattice, then `x ≤ y`. -/
theorem WedgeBelow.le {x y : L} (h : WedgeBelow x y) : x ≤ y := by
  obtain ⟨a, ha, hxa⟩ := h {y} (by simp)
  rwa [Set.mem_singleton_iff.mp ha] at hxa

/-- Transitivity of `WedgeBelow` in a complete lattice. -/
theorem WedgeBelow.trans {x y z : L} (hxy : WedgeBelow x y) (hyz : WedgeBelow y z) :
    WedgeBelow x z :=
  hyz.mono hxy.le le_rfl

/-- No element of a complete lattice is co-wedge-below `⊤`. -/
@[simp]
theorem not_coWedgeBelow_top {x : L} : ¬ CoWedgeBelow x (⊤ : L) := by
  rw [coWedgeBelow_iff_wedgeBelow_toDual]
  exact not_wedgeBelow_bot

/-- `⊤` is never co-wedge-below itself. -/
theorem not_coWedgeBelow_top_top : ¬ CoWedgeBelow (⊤ : L) (⊤ : L) :=
  not_coWedgeBelow_top

/-- `⊤` is co-wedge-below `y` if and only if `y ≠ ⊤`. -/
@[simp, grind =]
theorem top_coWedgeBelow_iff {y : L} : CoWedgeBelow (⊤ : L) y ↔ y ≠ ⊤ := by
  rw [coWedgeBelow_iff_wedgeBelow_toDual]
  exact (bot_wedgeBelow_iff (y := OrderDual.toDual y)).trans OrderDual.toDual_inj.ne

/-- If `y ≠ ⊤`, then `⊤` is co-wedge-below `y`. -/
theorem top_coWedgeBelow_of_ne_top {y : L} (hy : y ≠ ⊤) : CoWedgeBelow (⊤ : L) y :=
  top_coWedgeBelow_iff.mpr hy

/-- If `x` is co-wedge-below `y` in a complete lattice, then `y ≤ x`. -/
theorem CoWedgeBelow.le {x y : L} (h : CoWedgeBelow x y) : y ≤ x :=
  (wedgeBelow_toDual_iff.mpr h).le

/-- Transitivity of `CoWedgeBelow` in a complete lattice. -/
theorem CoWedgeBelow.trans {x y z : L} (hxy : CoWedgeBelow x y) (hyz : CoWedgeBelow y z) :
    CoWedgeBelow x z :=
  hyz.mono hxy.le le_rfl

/-- Order isomorphisms preserve and reflect `WedgeBelow` between complete lattices. -/
@[simp, grind =]
theorem orderIso_wedgeBelow_iff {L' : Type*} [CompleteLattice L'] (e : L ≃o L') {x y : L} :
    WedgeBelow (e x) (e y) ↔ WedgeBelow x y := by
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · have hA' : e y ≤ sSup (e '' A) := by
      rw [sSup_image, ← e.map_sSup]
      exact e.monotone hA
    obtain ⟨b, ⟨a, ha, rfl⟩, hba⟩ := h (e '' A) hA'
    exact ⟨a, ha, e.map_rel_iff.mp hba⟩
  · have hA' : y ≤ sSup (e.symm '' A) := by
      rw [sSup_image, ← e.symm.map_sSup, ← e.symm_apply_apply y]
      exact e.symm.monotone hA
    obtain ⟨b, ⟨a, ha, rfl⟩, hxb⟩ := h (e.symm '' A) hA'
    exact ⟨a, ha, by rwa [← e.apply_symm_apply a, e.map_rel_iff]⟩

/-- Order isomorphisms preserve and reflect `CoWedgeBelow` between complete lattices. -/
@[simp, grind =]
theorem orderIso_coWedgeBelow_iff {L' : Type*} [CompleteLattice L'] (e : L ≃o L') {x y : L} :
    CoWedgeBelow (e x) (e y) ↔ CoWedgeBelow x y := by
  rw [coWedgeBelow_iff_wedgeBelow_toDual, coWedgeBelow_iff_wedgeBelow_toDual]
  exact orderIso_wedgeBelow_iff e.dual (x := OrderDual.toDual x) (y := OrderDual.toDual y)

end CompleteLattice

section RaneyCharacterization

universe u

/-- Raney's identity (1953): in a completely distributive lattice, every element `x` is the
supremum of all elements wedge-below `x`. -/
@[simp]
theorem sSup_wedgeBelow_eq {L : Type u} [CompletelyDistribLattice L] (x : L) :
    sSup {y : L | WedgeBelow y x} = x := by
  refine le_antisymm (sSup_le fun y hy ↦ hy.le) ?_
  let ι := ↥{A : Set L | x ≤ sSup A}
  let κ : ι → Type u := fun A ↦ ↥A.val
  have hinf : x ≤ ⨅ A : ι, ⨆ a : κ A, a.val := by
    refine le_iInf fun A ↦ ?_
    have hsup : (⨆ a : κ A, a.val) = sSup A.val := by
      rw [← sSup_eq_iSup']
    rw [hsup]
    exact A.property
  refine hinf.trans ?_
  rw [iInf_iSup_eq]
  refine iSup_le fun g ↦ le_sSup ?_
  intro B hB
  let B' : ι := ⟨B, hB⟩
  exact ⟨(g B').val, (g B').property, iInf_le (fun A : ι ↦ (g A).val) B'⟩

/-- Dual Raney identity: in a completely distributive lattice, every element `x` is the infimum
of all elements co-wedge-below `x`. -/
@[simp]
theorem sInf_coWedgeBelow_eq {L : Type u} [CompletelyDistribLattice L] (x : L) :
    sInf {y : L | CoWedgeBelow y x} = x := by
  have hdual := sSup_wedgeBelow_eq (OrderDual.toDual x)
  have hof := congrArg OrderDual.ofDual hdual
  rw [OrderDual.ofDual_toDual, ofDual_sSup] at hof
  convert hof using 2
  ext y
  exact coWedgeBelow_iff_wedgeBelow_toDual

/-- Raney's sufficiency theorem: a complete lattice in which every element equals the supremum of
all elements wedge-below it is completely distributive. -/
abbrev completelyDistribLatticeOfWedgeBelow {L : Type u} [CompleteLattice L]
    (h : ∀ x : L, sSup {y : L | WedgeBelow y x} = x) : CompletelyDistribLattice L :=
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq := fun {ι κ} f ↦ by
        classical
        refine le_antisymm ?_ le_iInf_iSup
        rw [← h (⨅ a, ⨆ b, f a b)]
        refine sSup_le fun y hy ↦ ?_
        have hchoose : ∀ a : ι, ∃ b : κ a, y ≤ f a b := fun a ↦ by
          have hle : (⨅ a', ⨆ b, f a' b) ≤ sSup (Set.range (f a)) := by
            rw [sSup_range]
            exact iInf_le _ a
          obtain ⟨_, ⟨b, rfl⟩, hyb⟩ := hy (Set.range (f a)) hle
          exact ⟨b, hyb⟩
        choose g hg using hchoose
        exact le_trans (le_iInf hg) (le_iSup (fun g : ∀ a, κ a ↦ ⨅ a, f a (g a)) g) }

/-- Dual Raney sufficiency theorem: a complete lattice in which every element equals the infimum
of all elements co-wedge-below it is completely distributive. -/
abbrev completelyDistribLatticeOfCoWedgeBelow {L : Type u} [CompleteLattice L]
    (h : ∀ x : L, sInf {y : L | CoWedgeBelow y x} = x) : CompletelyDistribLattice L :=
  let instDual : CompletelyDistribLattice Lᵒᵈ :=
    completelyDistribLatticeOfWedgeBelow fun x ↦ by
      have hx := congrArg OrderDual.toDual (h (OrderDual.ofDual x))
      rw [OrderDual.toDual_ofDual, toDual_sInf] at hx
      convert hx using 2
      ext y
      exact wedgeBelow_iff_coWedgeBelow_ofDual
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq := fun {ι κ} f ↦ by
        have hsup := @iSup_iInf_eq Lᵒᵈ ι κ instDual (fun a b ↦ OrderDual.toDual (f a b))
        have hof := congrArg OrderDual.ofDual hsup
        simpa only [ofDual_iSup, ofDual_iInf, OrderDual.ofDual_toDual] using hof }

/-- A complete lattice `L` extends to a `CompletelyDistribLattice` (sharing the same
`CompleteLattice` structure) if and only if every element of `L` is the supremum of all elements
wedge-below it. -/
theorem nonempty_completelyDistribLattice_iff_forall_eq_sSup_wedgeBelow
    {L : Type u} [inst : CompleteLattice L] :
    Nonempty { D : CompletelyDistribLattice L // D.toCompleteLattice = inst } ↔
      ∀ x : L, sSup {y : L | WedgeBelow y x} = x := by
  refine ⟨fun ⟨D, hD⟩ x ↦ ?_, fun h ↦ ⟨⟨completelyDistribLatticeOfWedgeBelow h, rfl⟩⟩⟩
  cases hD
  exact @sSup_wedgeBelow_eq L D x

/-- A complete lattice `L` extends to a `CompletelyDistribLattice` (sharing the same
`CompleteLattice` structure) if and only if every element of `L` is the infimum of all elements
co-wedge-below it. -/
theorem nonempty_completelyDistribLattice_iff_forall_eq_sInf_coWedgeBelow
    {L : Type u} [inst : CompleteLattice L] :
    Nonempty { D : CompletelyDistribLattice L // D.toCompleteLattice = inst } ↔
      ∀ x : L, sInf {y : L | CoWedgeBelow y x} = x := by
  refine ⟨fun ⟨D, hD⟩ x ↦ ?_, fun h ↦ ⟨⟨completelyDistribLatticeOfCoWedgeBelow h, rfl⟩⟩⟩
  cases hD
  exact @sInf_coWedgeBelow_eq L D x

private lemma sSup_eq_of_toLE_eq {L : Type*} (C₁ C₂ : CompleteLattice L)
    (h : C₁.toLE = C₂.toLE) (S : Set L) :
    @sSup L C₁.toSupSet S = @sSup L C₂.toSupSet S := by
  refine @le_antisymm L C₁.toPartialOrder _ _ ?_ ?_
  · refine @sSup_le L C₁.toCompleteSemilatticeSup S _ fun a ha ↦ ?_
    have hle : @LE.le L C₂.toLE a (@sSup L C₂.toSupSet S) :=
      @le_sSup L C₂.toCompleteSemilatticeSup S a ha
    rwa [h]
  · have hle : @LE.le L C₂.toLE (@sSup L C₂.toSupSet S) (@sSup L C₁.toSupSet S) := by
      refine @sSup_le L C₂.toCompleteSemilatticeSup S _ fun a ha ↦ ?_
      have h1 : @LE.le L C₁.toLE a (@sSup L C₁.toSupSet S) :=
        @le_sSup L C₁.toCompleteSemilatticeSup S a ha
      rwa [← h]
    rwa [h]

/-- A complete lattice `L` admits a `CompletelyDistribLattice` structure inducing the same `≤`
relation if and only if every element of `L` is the supremum of all elements wedge-below it. -/
theorem nonempty_completelyDistribLattice_toLE_iff_forall_eq_sSup_wedgeBelow
    {L : Type u} [inst : CompleteLattice L] :
    Nonempty { D : CompletelyDistribLattice L // D.toLE = inst.toLE } ↔
      ∀ x : L, sSup {y : L | WedgeBelow y x} = x := by
  refine ⟨fun ⟨D, hD⟩ x ↦ ?_, fun h ↦ ⟨⟨completelyDistribLatticeOfWedgeBelow h, rfl⟩⟩⟩
  have hs : ∀ S : Set L, @sSup L D.toSupSet S = @sSup L inst.toSupSet S :=
    sSup_eq_of_toLE_eq D.toCompleteLattice inst hD
  have hw : ∀ y : L, @WedgeBelow L D.toLE D.toSupSet y x ↔ WedgeBelow y x := fun y ↦ by
    refine forall_congr' fun A ↦ ?_
    have h1 : @LE.le L D.toLE x (@sSup L D.toSupSet A) ↔ x ≤ sSup A := by
      rw [hs, hD]
    have h2 : (∃ a ∈ A, @LE.le L D.toLE y a) ↔ ∃ a ∈ A, y ≤ a :=
      exists_congr fun a ↦ and_congr_right fun _ ↦ by rw [hD]
    rw [h1, h2]
  have hset : {y : L | @WedgeBelow L D.toLE D.toSupSet y x} = {y : L | WedgeBelow y x} := by
    ext y
    exact hw y
  rw [← hs, ← hset]
  exact @sSup_wedgeBelow_eq L D x

end RaneyCharacterization

section CompletelyDistribLattice

variable {L : Type*} [CompletelyDistribLattice L]

/-- In a completely distributive lattice, `x` is wedge-below `sSup S` if and only if `x` is
wedge-below some `y ∈ S`. -/
theorem wedgeBelow_sSup_iff {x : L} {S : Set L} :
    WedgeBelow x (sSup S) ↔ ∃ y ∈ S, WedgeBelow x y := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hyS, hxy⟩ ↦ hxy.mono le_rfl (le_sSup hyS)⟩
  let A : Set L := {z : L | ∃ y ∈ S, WedgeBelow z y}
  have hle : sSup S ≤ sSup A := by
    refine sSup_le fun y hyS ↦ ?_
    rw [← sSup_wedgeBelow_eq y]
    exact sSup_le_sSup fun z hz ↦ ⟨y, hyS, hz⟩
  obtain ⟨a, ⟨y, hyS, hay⟩, hxa⟩ := hx A hle
  exact ⟨y, hyS, hay.mono hxa le_rfl⟩

/-- In a completely distributive lattice, `x` is wedge-below `⨆ i, f i` if and only if `x` is
wedge-below `f i` for some index `i`. -/
theorem wedgeBelow_iSup_iff {ι : Sort*} {x : L} {f : ι → L} :
    WedgeBelow x (⨆ i, f i) ↔ ∃ i, WedgeBelow x (f i) := by
  rw [iSup, wedgeBelow_sSup_iff, Set.exists_range_iff]

/-- In a completely distributive lattice, `x` is wedge-below `⨆ i ∈ S, f i` if and only if `x`
is wedge-below `f i` for some `i ∈ S`. -/
theorem wedgeBelow_biSup_iff {ι : Type*} {x : L} {S : Set ι} {f : ι → L} :
    WedgeBelow x (⨆ i ∈ S, f i) ↔ ∃ i ∈ S, WedgeBelow x (f i) := by
  simp only [wedgeBelow_iSup_iff, exists_prop]

/-- In a completely distributive lattice, `x` is wedge-below `y ⊔ z` if and only if `x` is
wedge-below `y` or `x` is wedge-below `z`. -/
theorem wedgeBelow_sup_iff {x y z : L} :
    WedgeBelow x (y ⊔ z) ↔ WedgeBelow x y ∨ WedgeBelow x z := by
  rw [← sSup_pair, wedgeBelow_sSup_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]

/-- In a completely distributive lattice, `x` is co-wedge-below `sInf S` if and only if `x` is
co-wedge-below some `y ∈ S`. -/
theorem coWedgeBelow_sInf_iff {x : L} {S : Set L} :
    CoWedgeBelow x (sInf S) ↔ ∃ y ∈ S, CoWedgeBelow x y := by
  rw [coWedgeBelow_iff_wedgeBelow_toDual, toDual_sInf, wedgeBelow_sSup_iff]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨OrderDual.ofDual y, hy, ?_⟩,
    fun ⟨y, hy, hxy⟩ ↦ ⟨OrderDual.toDual y, hy, ?_⟩⟩
  · exact coWedgeBelow_iff_wedgeBelow_toDual.mpr (by simpa using hxy)
  · exact coWedgeBelow_iff_wedgeBelow_toDual.mp hxy

/-- In a completely distributive lattice, `x` is co-wedge-below `⨅ i, f i` if and only if `x`
is co-wedge-below `f i` for some index `i`. -/
theorem coWedgeBelow_iInf_iff {ι : Sort*} {x : L} {f : ι → L} :
    CoWedgeBelow x (⨅ i, f i) ↔ ∃ i, CoWedgeBelow x (f i) := by
  rw [iInf, coWedgeBelow_sInf_iff, Set.exists_range_iff]

/-- In a completely distributive lattice, `x` is co-wedge-below `⨅ i ∈ S, f i` if and only if `x`
is co-wedge-below `f i` for some `i ∈ S`. -/
theorem coWedgeBelow_biInf_iff {ι : Type*} {x : L} {S : Set ι} {f : ι → L} :
    CoWedgeBelow x (⨅ i ∈ S, f i) ↔ ∃ i ∈ S, CoWedgeBelow x (f i) := by
  simp only [coWedgeBelow_iInf_iff, exists_prop]

/-- In a completely distributive lattice, `x` is co-wedge-below `y ⊓ z` if and only if `x` is
co-wedge-below `y` or `x` is co-wedge-below `z`. -/
theorem coWedgeBelow_inf_iff {x y z : L} :
    CoWedgeBelow x (y ⊓ z) ↔ CoWedgeBelow x y ∨ CoWedgeBelow x z := by
  rw [← sInf_pair, coWedgeBelow_sInf_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]

/-- In a completely distributive lattice, every non-bottom element `x` lies above a non-bottom
element `y` that is wedge-below `x`. -/
theorem exists_ne_bot_wedgeBelow_of_ne_bot {x : L} (hx : x ≠ ⊥) :
    ∃ y ≠ ⊥, WedgeBelow y x := by
  by_contra h
  have hall : ∀ y : L, WedgeBelow y x → y = ⊥ := fun y hy ↦
    by_contra fun hy0 ↦ h ⟨y, hy0, hy⟩
  have hle : sSup {y : L | WedgeBelow y x} ≤ ⊥ := sSup_le fun y hy ↦ (hall y hy).le
  rw [sSup_wedgeBelow_eq] at hle
  exact hx (le_bot_iff.mp hle)

/-- In a completely distributive lattice, every non-top element `x` lies below a non-top element
`y` that is co-wedge-below `x`. -/
theorem exists_ne_top_coWedgeBelow_of_ne_top {x : L} (hx : x ≠ ⊤) :
    ∃ y ≠ ⊤, CoWedgeBelow y x := by
  obtain ⟨y, hy, hyx⟩ :=
    exists_ne_bot_wedgeBelow_of_ne_bot (x := OrderDual.toDual x) (OrderDual.toDual_inj.ne.mpr hx)
  refine ⟨OrderDual.ofDual y, ?_, coWedgeBelow_iff_wedgeBelow_toDual.mpr (by simpa using hyx)⟩
  intro heq
  apply hy
  exact OrderDual.ofDual_inj.mp heq

/-- Interpolation property for `WedgeBelow` in a completely distributive lattice. -/
theorem WedgeBelow.exists_between {x z : L} (hxz : WedgeBelow x z) :
    ∃ y : L, WedgeBelow x y ∧ WedgeBelow y z := by
  have hx : WedgeBelow x (sSup {y : L | WedgeBelow y z}) := by
    rwa [sSup_wedgeBelow_eq]
  obtain ⟨y, hy, hxy⟩ := wedgeBelow_sSup_iff.mp hx
  exact ⟨y, hxy, hy⟩

/-- Interpolation property for `CoWedgeBelow` in a completely distributive lattice. -/
theorem CoWedgeBelow.exists_between {x z : L} (hxz : CoWedgeBelow x z) :
    ∃ y : L, CoWedgeBelow x y ∧ CoWedgeBelow y z := by
  have hx : CoWedgeBelow x (sInf {y : L | CoWedgeBelow y z}) := by
    rwa [sInf_coWedgeBelow_eq]
  obtain ⟨y, hy, hxy⟩ := coWedgeBelow_sInf_iff.mp hx
  exact ⟨y, hxy, hy⟩

end CompletelyDistribLattice

section ConcreteWitnesses

/-- In any finite complete linear order, `x` is wedge-below `y` if and only if `x ≤ y` and
`y ≠ ⊥`. -/
theorem wedgeBelow_iff_of_finite_completeLinearOrder {L : Type*} [Finite L]
    [CompleteLinearOrder L] {x y : L} : WedgeBelow x y ↔ x ≤ y ∧ y ≠ ⊥ := by
  refine ⟨fun h ↦ ⟨h.le, fun hy ↦ not_wedgeBelow_bot (hy ▸ h)⟩, fun ⟨hxy, hy⟩ A hA ↦ ?_⟩
  have hAne : A.Nonempty := by
    by_contra hAemp
    rw [Set.not_nonempty_iff_eq_empty.mp hAemp, sSup_empty, le_bot_iff] at hA
    exact hy hA
  have hdir : DirectedOn (· ≤ ·) A := fun a ha b hb ↦
    (le_total a b).elim (fun hab ↦ ⟨b, hb, hab, le_rfl⟩) (fun hba ↦ ⟨a, ha, le_rfl, hba⟩)
  obtain ⟨a, ha, hya⟩ := (le_sSup_iff_of_directedOn hAne (Set.toFinite A) hdir).mp hA
  exact ⟨a, ha, hxy.trans hya⟩

/-- In any finite complete linear order, `x` is co-wedge-below `y` if and only if `y ≤ x` and
`y ≠ ⊤`. -/
theorem coWedgeBelow_iff_of_finite_completeLinearOrder {L : Type*} [Finite L]
    [CompleteLinearOrder L] {x y : L} : CoWedgeBelow x y ↔ y ≤ x ∧ y ≠ ⊤ := by
  rw [coWedgeBelow_iff_wedgeBelow_toDual, wedgeBelow_iff_of_finite_completeLinearOrder]
  exact and_congr OrderDual.toDual_le_toDual OrderDual.toDual_inj.ne

/-- Characterization of `WedgeBelow` on `Bool`: `WedgeBelow x y ↔ y = true`. -/
@[simp, grind =]
theorem wedgeBelow_bool_iff {x y : Bool} : WedgeBelow x y ↔ y = true := by
  rw [wedgeBelow_iff_of_finite_completeLinearOrder]
  cases x <;> cases y <;> decide

/-- Characterization of `CoWedgeBelow` on `Bool`: `CoWedgeBelow x y ↔ y = false`. -/
@[simp, grind =]
theorem coWedgeBelow_bool_iff {x y : Bool} : CoWedgeBelow x y ↔ y = false := by
  rw [coWedgeBelow_iff_of_finite_completeLinearOrder]
  cases x <;> cases y <;> decide

/-- Positive witness: `Bool` satisfies Raney's identity `sSup {y | WedgeBelow y x} = x`. -/
theorem sSup_wedgeBelow_eq_bool (x : Bool) : sSup {y : Bool | WedgeBelow y x} = x :=
  sSup_wedgeBelow_eq x

/-- Positive witness: `Bool` satisfies the dual Raney identity `sInf {y | CoWedgeBelow y x} = x`.
-/
theorem sInf_coWedgeBelow_eq_bool (x : Bool) : sInf {y : Bool | CoWedgeBelow y x} = x :=
  sInf_coWedgeBelow_eq x

/-- Characterization of `WedgeBelow` on `Fin 3`: `WedgeBelow x y ↔ x ≤ y ∧ y ≠ 0`. -/
@[simp, grind =]
theorem wedgeBelow_fin_three_iff {x y : Fin 3} : WedgeBelow x y ↔ x ≤ y ∧ y ≠ 0 :=
  wedgeBelow_iff_of_finite_completeLinearOrder

/-- Characterization of `CoWedgeBelow` on `Fin 3`: `CoWedgeBelow x y ↔ y ≤ x ∧ y ≠ 2`. -/
@[simp, grind =]
theorem coWedgeBelow_fin_three_iff {x y : Fin 3} : CoWedgeBelow x y ↔ y ≤ x ∧ y ≠ 2 :=
  coWedgeBelow_iff_of_finite_completeLinearOrder

/-- Positive witness: `Fin 3` satisfies Raney's identity `sSup {y | WedgeBelow y x} = x`. -/
theorem sSup_wedgeBelow_eq_fin_three (x : Fin 3) : sSup {y : Fin 3 | WedgeBelow y x} = x :=
  sSup_wedgeBelow_eq x

/-- Positive witness: `Fin 3` satisfies the dual Raney identity
`sInf {y | CoWedgeBelow y x} = x`. -/
theorem sInf_coWedgeBelow_eq_fin_three (x : Fin 3) : sInf {y : Fin 3 | CoWedgeBelow y x} = x :=
  sInf_coWedgeBelow_eq x

/-- The five-element modular diamond complete lattice `M₃`, consisting of `⊥`, three pairwise
incomparable atoms `atomA`, `atomB`, `atomC`, and `⊤`. It serves as a negative sharpness witness
showing that `CompleteLattice` does not suffice for Raney's identity. -/
inductive M3 : Type
  /-- Bottom element of `M₃`. -/
  | bot : M3
  /-- First atom of `M₃`. -/
  | atomA : M3
  /-- Second atom of `M₃`. -/
  | atomB : M3
  /-- Third atom of `M₃`. -/
  | atomC : M3
  /-- Top element of `M₃`. -/
  | top : M3

namespace M3

/-- Explicit kernel-reducible `DecidableEq` instance on `PaperLib.Order.M3`. -/
instance instDecidableEq : DecidableEq M3
  | .bot, .bot => isTrue rfl
  | .bot, .atomA => isFalse (fun h ↦ nomatch h)
  | .bot, .atomB => isFalse (fun h ↦ nomatch h)
  | .bot, .atomC => isFalse (fun h ↦ nomatch h)
  | .bot, .top => isFalse (fun h ↦ nomatch h)
  | .atomA, .bot => isFalse (fun h ↦ nomatch h)
  | .atomA, .atomA => isTrue rfl
  | .atomA, .atomB => isFalse (fun h ↦ nomatch h)
  | .atomA, .atomC => isFalse (fun h ↦ nomatch h)
  | .atomA, .top => isFalse (fun h ↦ nomatch h)
  | .atomB, .bot => isFalse (fun h ↦ nomatch h)
  | .atomB, .atomA => isFalse (fun h ↦ nomatch h)
  | .atomB, .atomB => isTrue rfl
  | .atomB, .atomC => isFalse (fun h ↦ nomatch h)
  | .atomB, .top => isFalse (fun h ↦ nomatch h)
  | .atomC, .bot => isFalse (fun h ↦ nomatch h)
  | .atomC, .atomA => isFalse (fun h ↦ nomatch h)
  | .atomC, .atomB => isFalse (fun h ↦ nomatch h)
  | .atomC, .atomC => isTrue rfl
  | .atomC, .top => isFalse (fun h ↦ nomatch h)
  | .top, .bot => isFalse (fun h ↦ nomatch h)
  | .top, .atomA => isFalse (fun h ↦ nomatch h)
  | .top, .atomB => isFalse (fun h ↦ nomatch h)
  | .top, .atomC => isFalse (fun h ↦ nomatch h)
  | .top, .top => isTrue rfl

/-- Finite enumeration of the five elements of `PaperLib.Order.M3`. -/
instance instFintype : Fintype M3 where
  elems := {.bot, .atomA, .atomB, .atomC, .top}
  complete := by rintro (_ | _ | _ | _ | _) <;> decide

/-- `PaperLib.Order.M3` is nontrivial (`bot ≠ top`). -/
@[expose] instance instNontrivial : Nontrivial M3 :=
  ⟨⟨.bot, .top, by decide⟩⟩

/-- Boolean order predicate on `PaperLib.Order.M3`. -/
@[expose] def leBool : M3 → M3 → Bool
  | .bot, _ => true
  | _, .top => true
  | a, b => decide (a = b)

/-- Lattice structure on the five-element diamond `PaperLib.Order.M3`. -/
instance instLattice : Lattice M3 where
  le a b := leBool a b = true
  sup a b := match a, b with
    | .bot, x => x
    | x, .bot => x
    | .atomA, .atomA => .atomA
    | .atomB, .atomB => .atomB
    | .atomC, .atomC => .atomC
    | _, _ => .top
  inf a b := match a, b with
    | .top, x => x
    | x, .top => x
    | .atomA, .atomA => .atomA
    | .atomB, .atomB => .atomB
    | .atomC, .atomC => .atomC
    | _, _ => .bot
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- Decidable order relation `≤` on `PaperLib.Order.M3`. -/
instance instDecidableLE : DecidableRel ((· ≤ ·) : M3 → M3 → Prop) :=
  fun a b ↦ decidable_of_iff (leBool a b = true) Iff.rfl

/-- Bounded order structure on `PaperLib.Order.M3`. -/
instance instBoundedOrder : BoundedOrder M3 where
  bot := .bot
  top := .top
  bot_le := by decide
  le_top := by decide

/-- Complete lattice structure on the finite bounded lattice `PaperLib.Order.M3`. -/
noncomputable instance instCompleteLattice : CompleteLattice M3 :=
  Fintype.toCompleteLattice M3

/-- Definitional characterization of `≤` on `PaperLib.Order.M3`. -/
lemma le_def {a b : M3} : (a ≤ b) = (leBool a b = true) := rfl

/-- The bottom element `⊥` of `PaperLib.Order.M3` is `M3.bot`. -/
@[simp, grind =]
lemma bot_eq : (⊥ : M3) = .bot := rfl

/-- The top element `⊤` of `PaperLib.Order.M3` is `M3.top`. -/
@[simp, grind =]
lemma top_eq : (⊤ : M3) = .top := rfl

/-- In `PaperLib.Order.M3`, `WedgeBelow y atomA` holds if and only if `y = bot`. -/
@[simp, grind =]
theorem wedgeBelow_atomA_iff {y : M3} : WedgeBelow y .atomA ↔ y = .bot := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hle : y ≤ .atomA := hy.le
    have hsup : (.atomA : M3) ≤ sSup {.atomB, .atomC} := by
      have hj : (.atomB : M3) ⊔ .atomC = .top := rfl
      rw [sSup_pair, hj]
      exact le_top
    obtain ⟨a, ha, hya⟩ := hy {.atomB, .atomC} hsup
    rcases Set.mem_insert_iff.mp ha with rfl | ha'
    · cases y <;> first | rfl | exact absurd (And.intro hle hya) (by decide)
    · rw [Set.mem_singleton_iff.mp ha'] at hya
      cases y <;> first | rfl | exact absurd (And.intro hle hya) (by decide)
  · rintro rfl
    exact bot_wedgeBelow_of_ne_bot (by decide)

/-- In `PaperLib.Order.M3`, `CoWedgeBelow y atomA` holds if and only if `y = top`. -/
@[simp, grind =]
theorem coWedgeBelow_atomA_iff {y : M3} : CoWedgeBelow y .atomA ↔ y = .top := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hle : (.atomA : M3) ≤ y := hy.le
    have hinf : sInf {.atomB, .atomC} ≤ (.atomA : M3) := by
      have hm : (.atomB : M3) ⊓ .atomC = .bot := rfl
      rw [sInf_pair, hm]
      exact bot_le
    obtain ⟨a, ha, hay⟩ := hy {.atomB, .atomC} hinf
    rcases Set.mem_insert_iff.mp ha with rfl | ha'
    · cases y <;> first | rfl | exact absurd (And.intro hle hay) (by decide)
    · rw [Set.mem_singleton_iff.mp ha'] at hay
      cases y <;> first | rfl | exact absurd (And.intro hle hay) (by decide)
  · rintro rfl
    exact top_coWedgeBelow_of_ne_top (by decide)

/-- In `PaperLib.Order.M3`, the supremum of `{y | WedgeBelow y atomA}` is `bot ≠ atomA`. -/
theorem sSup_wedgeBelow_atomA_ne : sSup {y : M3 | WedgeBelow y .atomA} ≠ .atomA := by
  have hset : {y : M3 | WedgeBelow y .atomA} = {.bot} := by
    ext y
    exact wedgeBelow_atomA_iff
  rw [hset, sSup_singleton]
  decide

/-- In `PaperLib.Order.M3`, the infimum of `{y | CoWedgeBelow y atomA}` is `top ≠ atomA`. -/
theorem sInf_coWedgeBelow_atomA_ne : sInf {y : M3 | CoWedgeBelow y .atomA} ≠ .atomA := by
  have hset : {y : M3 | CoWedgeBelow y .atomA} = {.top} := by
    ext y
    exact coWedgeBelow_atomA_iff
  rw [hset, sInf_singleton]
  decide

/-- Negative sharpness witness: `PaperLib.Order.M3` is a `CompleteLattice` in which Raney's
identity fails. -/
theorem exists_sSup_wedgeBelow_ne : ∃ x : M3, sSup {y : M3 | WedgeBelow y x} ≠ x :=
  ⟨.atomA, sSup_wedgeBelow_atomA_ne⟩

/-- Negative sharpness witness: `PaperLib.Order.M3` is a `CompleteLattice` in which the dual Raney
identity fails. -/
theorem exists_sInf_coWedgeBelow_ne : ∃ x : M3, sInf {y : M3 | CoWedgeBelow y x} ≠ x :=
  ⟨.atomA, sInf_coWedgeBelow_atomA_ne⟩

/-- Negative sharpness witness: `PaperLib.Order.M3` admits no `CompletelyDistribLattice` instance
extending its `CompleteLattice` structure. -/
theorem not_nonempty_completelyDistribLattice :
    ¬ Nonempty { D : CompletelyDistribLattice M3 // D.toCompleteLattice = instCompleteLattice } :=
  by
  rw [nonempty_completelyDistribLattice_iff_forall_eq_sSup_wedgeBelow]
  push Not
  exact exists_sSup_wedgeBelow_ne

/-- Negative sharpness witness: `PaperLib.Order.M3` admits no `CompletelyDistribLattice` instance
compatible with its partial order relation `≤`. -/
theorem not_nonempty_completelyDistribLattice_toLE :
    ¬ Nonempty { D : CompletelyDistribLattice M3 // D.toLE = instCompleteLattice.toLE } := by
  rw [nonempty_completelyDistribLattice_toLE_iff_forall_eq_sSup_wedgeBelow]
  push Not
  exact exists_sSup_wedgeBelow_ne

end M3

end ConcreteWitnesses

end PaperLib.Order
