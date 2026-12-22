module

public import PaperLib.Dynamics.CellularAutomaton.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Full-Shift Automorphisms, Surjunctivity, and Binary Permutive Rigidity

This module develops the automorphism group `FullShiftAut A G` of a full shift `G → A` (topological
self-homeomorphisms commuting with all translations `shift g`), identifies continuous
`twoSidedShift`-commuting maps on `ℤ → A` with two-sided cellular automata `twoSidedCA`, proves
Hedlund's surjunctivity theorem (`hedlund_surjective_of_injective`: every injective continuous
shift-commuting self-map of `ℤ → A` over a finite alphabet is bijective), and establishes
Hedlund's binary one-sided permutive rigidity theorem
(`rightSlidingCode_eq_oneBlock_of_injective_of_card_eq_two` and
`leftSlidingCode_eq_oneBlock_of_injective_of_card_eq_two`).

## Main declarations

* `SymbolicDynamics.FullShift.twoSidedShift_zpow_eq_shift`,
  `SymbolicDynamics.FullShift.commute_twoSidedShift_iff_forall_shift`,
  `SymbolicDynamics.FullShift.continuous_and_twoSidedShift_comm_iff_exists_twoSidedCA`: equivalence
  between commuting with `Dynamics.twoSidedShift` and commuting with every `shift g`, and
  identification with centered two-sided cellular automata `Dynamics.twoSidedCA`.
* `SymbolicDynamics.FullShift.mulFullShiftAutSubgroup` /
  `SymbolicDynamics.FullShift.fullShiftAutSubgroup`,
  `SymbolicDynamics.FullShift.MulFullShiftAut` / `SymbolicDynamics.FullShift.FullShiftAut`,
  `SymbolicDynamics.FullShift.MulFullShiftAut.toSubshiftEquiv` /
  `SymbolicDynamics.FullShift.FullShiftAut.toSubshiftEquiv`,
  `SymbolicDynamics.FullShift.FullShiftAut.twoSidedShiftAut`: the group of full-shift
  automorphisms as a subgroup of `(G → A) ≃ₜ (G → A)`, together with its bridge to
  `SubshiftEquiv (⊤ : Subshift A G) (⊤ : Subshift A G)`.
* `SymbolicDynamics.FullShift.periodicSet`,
  `SymbolicDynamics.FullShift.hedlund_surjective_of_injective`,
  `SymbolicDynamics.FullShift.hedlund_bijective_iff_injective`,
  `SymbolicDynamics.FullShift.FullShiftAut.ofInjective`: density and finiteness of periodic
  configurations, Hedlund's surjunctivity theorem on `ℤ → A` for finite alphabets, and
  construction of `FullShiftAut A ℤ` from injectivity alone.
* `SymbolicDynamics.FullShift.IsPermutiveAt`, `SymbolicDynamics.FullShift.rightSlidingCode`,
  `SymbolicDynamics.FullShift.leftSlidingCode`,
  `SymbolicDynamics.FullShift.rightSlidingCode_eq_oneBlock_of_injective_of_card_eq_two`,
  `SymbolicDynamics.FullShift.leftSlidingCode_eq_oneBlock_of_injective_of_card_eq_two`: permutive
  local rules and Hedlund's theorem that every injective one-sided permutive sliding-block code over
  a two-symbol alphabet is a `1`-block code.
* `SymbolicDynamics.FullShift.bitFlipAut`, `SymbolicDynamics.FullShift.rightXorSlidingCode`,
  `SymbolicDynamics.FullShift.zmod4RightRule`, `SymbolicDynamics.FullShift.succNatShiftMap`:
  non-vacuity and sharpness witnesses for injectivity, alphabet cardinality `2`, and finiteness.

## References

* Ivan Cuezva, *Marker endomorphisms for complex Hénon maps*, arXiv:2609.24449 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Dynamics Filter Function Set

namespace SymbolicDynamics.FullShift

/-! ### 1. Centered cellular automata and integer-shift commutation -/

section TwoSidedShiftCommutation

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- Acting by `Dynamics.twoSidedShift A ^ g` on `ℤ → A` agrees with `shift g`. -/
@[simp, grind =]
theorem twoSidedShift_zpow_eq_shift (g : ℤ) (x : ℤ → A) :
    (twoSidedShift A ^ g) x = shift g x := by
  funext k
  simp only [twoSidedShift_zpow_apply, shift_apply, add_comm]

/-- A map `(ℤ → A) → (ℤ → B)` commutes with `twoSidedShift` iff it commutes with `shift g` for
every `g : ℤ`. -/
theorem commute_twoSidedShift_iff_forall_shift (Φ : (ℤ → A) → (ℤ → B)) :
    Semiconj Φ (twoSidedShift A) (twoSidedShift B) ↔
      ∀ (g : ℤ) (x : ℤ → A), Φ (shift g x) = shift g (Φ x) := by
  refine ⟨fun h g x ↦ ?_, fun h x ↦ ?_⟩
  · have hsymm : Semiconj Φ ⇑(twoSidedShift A).symm ⇑(twoSidedShift B).symm :=
      h.inverses_right (twoSidedShift A).right_inv (twoSidedShift B).left_inv
    have hz : Φ ((twoSidedShift A ^ g) x) = (twoSidedShift B ^ g) (Φ x) := by
      cases g with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
          homeomorph_zpow_natCast_eq_iterate]
        exact h.iterate_right n x
      | negSucc n =>
        have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
        rw [hneg, ← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
          homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
        exact hsymm.iterate_right (n + 1) x
    simpa only [twoSidedShift_zpow_eq_shift] using hz
  · simpa only [← twoSidedShift_zpow_eq_shift 1, zpow_one] using h 1 x

/-- Every centered two-sided cellular automaton `twoSidedCA m τ` commutes with `shift g` for all
`g : ℤ`. -/
theorem twoSidedCA_shift {C D : Type*} (m : ℕ) (τ : (Fin (2 * m + 1) → C) → D) (g : ℤ)
    (x : ℤ → C) :
    twoSidedCA m τ (shift g x) = shift g (twoSidedCA m τ x) := by
  funext i
  simp only [twoSidedCA_apply, shift_apply]
  congr 1
  funext k
  exact congrArg x (by omega)

/-- Characterization of continuous `twoSidedShift`-commuting maps `(ℤ → A) → (ℤ → B)` as
two-sided cellular automata `twoSidedCA m τ`. -/
theorem continuous_and_twoSidedShift_comm_iff_exists_twoSidedCA
    [DiscreteTopology A] [Finite A] [DiscreteTopology B] (Φ : (ℤ → A) → (ℤ → B)) :
    (Continuous Φ ∧ Semiconj Φ (twoSidedShift A) (twoSidedShift B)) ↔
      ∃ (m : ℕ) (τ : (Fin (2 * m + 1) → A) → B), Φ = twoSidedCA m τ := by
  rw [commute_twoSidedShift_iff_forall_shift,
    continuous_and_shift_comm_iff_exists_slidingBlockCode]
  refine ⟨fun ⟨U, f, hΦ⟩ ↦ ?_,
    fun ⟨m, τ, hΦ⟩ ↦ hΦ ▸ ⟨_, _, funext fun x ↦ twoSidedCA_eq_slidingBlockCode m τ x⟩⟩
  let m : ℕ := U.sup Int.natAbs
  let τ : (Fin (2 * m + 1) → A) → B := fun w ↦
    f fun u ↦ w ⟨(u.val + (m : ℤ)).toNat, by
      have hu : u.val.natAbs ≤ m := Finset.le_sup (f := Int.natAbs) u.property
      omega⟩
  refine ⟨m, τ, funext fun x ↦ funext fun i ↦ ?_⟩
  rw [hΦ]
  simp only [slidingBlockCode_apply, twoSidedCA_apply, twoSidedWindow_apply, τ]
  congr 1
  funext u
  have hu : u.val.natAbs ≤ m := Finset.le_sup (f := Int.natAbs) u.property
  have hnonneg : 0 ≤ u.val + (m : ℤ) := by omega
  have hidx : i - (m : ℤ) + ((u.val + (m : ℤ)).toNat : ℤ) = i + u.val := by
    rw [Int.toNat_of_nonneg hnonneg]
    omega
  exact congrArg x hidx.symm

end TwoSidedShiftCommutation

/-! ### 2. Full-shift automorphism group `FullShiftAut` -/

private lemma continuous_symm_of_continuous_bijective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] (e : X ≃ Y) (he : Continuous e) :
    Continuous e.symm := by
  rw [continuous_iff_isClosed]
  intro s hs
  have himg : e.symm ⁻¹' s = e '' s := Set.ext fun y ↦
    ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (show e.symm (e x) ∈ s by rwa [e.symm_apply_apply])⟩
  rw [himg]
  exact (hs.isCompact.image he).isClosed

section FullShiftAutGroup

/-- The subgroup of `(G → A) ≃ₜ (G → A)` consisting of homeomorphisms commuting with every
multiplicative shift `mulShift g`. -/
def mulFullShiftAutSubgroup (A G : Type*) [TopologicalSpace A] [Monoid G] :
    Subgroup ((G → A) ≃ₜ (G → A)) where
  carrier := {e | ∀ (g : G) (x : G → A), e (mulShift g x) = mulShift g (e x)}
  one_mem' _ _ := rfl
  mul_mem' {e₁ e₂} h₁ h₂ g x := by
    simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [Homeomorph.mul_apply, h₂ g x, h₁ g (e₂ x), Homeomorph.mul_apply]
  inv_mem' {e} he g x := by
    simp only [Set.mem_ofPred_eq] at he ⊢
    apply e.injective
    change e (e.symm (mulShift g x)) = e (mulShift g (e.symm x))
    rw [e.apply_symm_apply, he g (e.symm x), e.apply_symm_apply]

/-- The subgroup of `(G → A) ≃ₜ (G → A)` consisting of homeomorphisms commuting with every
additive shift `shift g`. -/
def fullShiftAutSubgroup (A G : Type*) [TopologicalSpace A] [AddMonoid G] :
    Subgroup ((G → A) ≃ₜ (G → A)) where
  carrier := {e | ∀ (g : G) (x : G → A), e (shift g x) = shift g (e x)}
  one_mem' _ _ := rfl
  mul_mem' {e₁ e₂} h₁ h₂ g x := by
    simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [Homeomorph.mul_apply, h₂ g x, h₁ g (e₂ x), Homeomorph.mul_apply]
  inv_mem' {e} he g x := by
    simp only [Set.mem_ofPred_eq] at he ⊢
    apply e.injective
    change e (e.symm (shift g x)) = e (shift g (e.symm x))
    rw [e.apply_symm_apply, he g (e.symm x), e.apply_symm_apply]

/-- The group of topological automorphisms of the full shift `G → A` (for multiplicative `G`). -/
abbrev MulFullShiftAut (A G : Type*) [TopologicalSpace A] [Monoid G] : Type _ :=
  ↥(mulFullShiftAutSubgroup A G)

/-- The group of topological automorphisms of the full shift `G → A` (for additive `G`). -/
abbrev FullShiftAut (A G : Type*) [TopologicalSpace A] [AddMonoid G] : Type _ :=
  ↥(fullShiftAutSubgroup A G)

section MulFullShiftAutAPI

variable {A G : Type*} [TopologicalSpace A] [Monoid G]

/-- Pointwise identity action in `MulFullShiftAut A G` on `G → A`. -/
@[simp]
theorem MulFullShiftAut.one_apply (x : G → A) : ((1 : MulFullShiftAut A G).val) x = x := rfl

/-- Composition law in `MulFullShiftAut A G` acting on `G → A`. -/
@[simp]
theorem MulFullShiftAut.mul_apply (e₁ e₂ : MulFullShiftAut A G) (x : G → A) :
    ((e₁ * e₂).val) x = e₁.val (e₂.val x) := rfl

/-- Inversion law in `MulFullShiftAut A G` acting on `G → A`. -/
@[simp]
theorem MulFullShiftAut.inv_apply (e : MulFullShiftAut A G) (x : G → A) :
    ((e⁻¹).val) x = e.val.symm x := rfl

/-- Natural-power action of `MulFullShiftAut A G` agrees with function iteration. -/
theorem MulFullShiftAut.pow_apply (e : MulFullShiftAut A G) (n : ℕ) (x : G → A) :
    ((e ^ n).val) x = (e.val)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', MulFullShiftAut.mul_apply, ih, Function.iterate_succ_apply']

/-- Shift-commutation of every multiplicative full-shift automorphism. -/
@[simp, grind =]
theorem MulFullShiftAut.map_mulShift (e : MulFullShiftAut A G) (g : G) (x : G → A) :
    e.val (mulShift g x) = mulShift g (e.val x) := e.property g x

/-- Extensionality for `MulFullShiftAut A G` in terms of the action on configurations `G → A`. -/
@[ext]
theorem MulFullShiftAut.ext {e₁ e₂ : MulFullShiftAut A G} (h : ∀ x : G → A, e₁.val x = e₂.val x) :
    e₁ = e₂ :=
  Subtype.ext (Homeomorph.ext h)

/-- Canonical topological conjugacy `MulSubshiftEquiv ⊤ ⊤` associated with a full-shift
automorphism. -/
def MulFullShiftAut.toSubshiftEquiv (e : MulFullShiftAut A G) :
    MulSubshiftEquiv (⊤ : MulSubshift A G) (⊤ : MulSubshift A G) where
  toFun x := ⟨e.val x.val, trivial⟩
  invFun x := ⟨e.val.symm x.val, trivial⟩
  left_inv x := Subtype.ext (e.val.left_inv x.val)
  right_inv x := Subtype.ext (e.val.right_inv x.val)
  continuous_toFun := (e.val.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.val.continuous_invFun.comp continuous_subtypeVal).subtype_mk _
  map_shift' g x := Subtype.ext (e.map_mulShift g x.val)

/-- Full-shift automorphism associated with a self-conjugacy of `⊤ : MulSubshift A G`. -/
def MulFullShiftAut.ofSubshiftEquiv
    (e : MulSubshiftEquiv (⊤ : MulSubshift A G) (⊤ : MulSubshift A G)) :
    MulFullShiftAut A G :=
  ⟨{ toFun := fun x ↦ (e ⟨x, trivial⟩).val
     invFun := fun x ↦ (e.symm ⟨x, trivial⟩).val
     left_inv := fun x ↦ congrArg Subtype.val (e.symm_apply_apply ⟨x, trivial⟩)
     right_inv := fun x ↦ congrArg Subtype.val (e.apply_symm_apply ⟨x, trivial⟩)
     continuous_toFun :=
       continuous_subtypeVal.comp (e.continuous.comp (continuous_id.subtype_mk _))
     continuous_invFun :=
       continuous_subtypeVal.comp (e.symm.continuous.comp (continuous_id.subtype_mk _)) },
    fun g x ↦ congrArg Subtype.val (e.map_restrictShift g ⟨x, trivial⟩)⟩

/-- Canonical bijection between `MulFullShiftAut A G` and self-conjugacies `MulSubshiftEquiv ⊤ ⊤`.
-/
def MulFullShiftAut.equivSubshiftEquiv :
    MulFullShiftAut A G ≃ MulSubshiftEquiv (⊤ : MulSubshift A G) (⊤ : MulSubshift A G) where
  toFun := MulFullShiftAut.toSubshiftEquiv
  invFun := MulFullShiftAut.ofSubshiftEquiv
  left_inv _ := MulFullShiftAut.ext fun _ ↦ rfl
  right_inv _ := MulSubshiftEquiv.ext fun _ ↦ rfl

/-- Construct an element of `MulFullShiftAut A G` from a continuous shift-commuting bijection when
`A` is compact Hausdorff. -/
noncomputable def MulFullShiftAut.ofContinuousBijective [CompactSpace A] [T2Space A]
    (Φ : (G → A) → (G → A)) (hcont : Continuous Φ)
    (hcomm : ∀ (g : G) (x : G → A), Φ (mulShift g x) = mulShift g (Φ x))
    (hbij : Bijective Φ) : MulFullShiftAut A G :=
  let eqv := Equiv.ofBijective Φ hbij
  ⟨{ toFun := Φ
     invFun := eqv.symm
     left_inv := eqv.left_inv
     right_inv := eqv.right_inv
     continuous_toFun := hcont
     continuous_invFun := by
       rw [continuous_iff_isClosed]
       intro s hs
       have himg : eqv.symm ⁻¹' s = eqv '' s := Set.ext fun y ↦
         ⟨fun hy ↦ ⟨eqv.symm y, hy, eqv.apply_symm_apply y⟩,
           fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (show eqv.symm (eqv x) ∈ s by rwa [eqv.symm_apply_apply])⟩
       rw [himg]
       exact (hs.isCompact.image hcont).isClosed }, hcomm⟩

@[simp, grind =]
theorem MulFullShiftAut.coe_ofContinuousBijective [CompactSpace A] [T2Space A]
    (Φ : (G → A) → (G → A)) (hcont : Continuous Φ)
    (hcomm : ∀ (g : G) (x : G → A), Φ (mulShift g x) = mulShift g (Φ x))
    (hbij : Bijective Φ) (x : G → A) :
    (MulFullShiftAut.ofContinuousBijective Φ hcont hcomm hbij).val x = Φ x := rfl

end MulFullShiftAutAPI

section MulShiftAut

/-- Every translation `mulShift g` over a commutative group `G` belongs to
`MulFullShiftAut A G`. -/
def MulFullShiftAut.mulShiftAut {G : Type*} [CommGroup G] (A : Type*) [TopologicalSpace A]
    (g : G) : MulFullShiftAut A G :=
  ⟨{ toFun := mulShift g
     invFun := mulShift g⁻¹
     left_inv := fun x ↦ by rw [← mulShift_mul, mul_inv_cancel, mulShift_one]
     right_inv := fun x ↦ by rw [← mulShift_mul, inv_mul_cancel, mulShift_one]
     continuous_toFun := continuous_mulShift g
     continuous_invFun := continuous_mulShift g⁻¹ },
    fun h x ↦ by
      change mulShift g (mulShift h x) = mulShift h (mulShift g x)
      rw [← mulShift_mul, ← mulShift_mul, mul_comm h g]⟩

@[simp, grind =]
theorem MulFullShiftAut.coe_mulShiftAut {G : Type*} [CommGroup G] (A : Type*)
    [TopologicalSpace A] (g : G) (x : G → A) :
    (MulFullShiftAut.mulShiftAut A g).val x = mulShift g x := rfl

end MulShiftAut

section FullShiftAutAPI

variable {A G : Type*} [TopologicalSpace A] [AddMonoid G]

/-- Pointwise identity action in `FullShiftAut A G` on `G → A`. -/
@[simp]
theorem FullShiftAut.one_apply (x : G → A) : ((1 : FullShiftAut A G).val) x = x := rfl

/-- Composition law in `FullShiftAut A G` acting on `G → A`. -/
@[simp]
theorem FullShiftAut.mul_apply (e₁ e₂ : FullShiftAut A G) (x : G → A) :
    ((e₁ * e₂).val) x = e₁.val (e₂.val x) := rfl

/-- Inversion law in `FullShiftAut A G` acting on `G → A`. -/
@[simp]
theorem FullShiftAut.inv_apply (e : FullShiftAut A G) (x : G → A) :
    ((e⁻¹).val) x = e.val.symm x := rfl

/-- Natural-power action of `FullShiftAut A G` agrees with function iteration. -/
theorem FullShiftAut.pow_apply (e : FullShiftAut A G) (n : ℕ) (x : G → A) :
    ((e ^ n).val) x = (e.val)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', FullShiftAut.mul_apply, ih, Function.iterate_succ_apply']

/-- Shift-commutation of every additive full-shift automorphism. -/
@[simp, grind =]
theorem FullShiftAut.map_shift (e : FullShiftAut A G) (g : G) (x : G → A) :
    e.val (shift g x) = shift g (e.val x) := e.property g x

/-- Extensionality for `FullShiftAut A G` in terms of the action on configurations `G → A`. -/
@[ext]
theorem FullShiftAut.ext {e₁ e₂ : FullShiftAut A G} (h : ∀ x : G → A, e₁.val x = e₂.val x) :
    e₁ = e₂ :=
  Subtype.ext (Homeomorph.ext h)

/-- Canonical topological conjugacy `SubshiftEquiv ⊤ ⊤` associated with a full-shift automorphism.
-/
def FullShiftAut.toSubshiftEquiv (e : FullShiftAut A G) :
    SubshiftEquiv (⊤ : Subshift A G) (⊤ : Subshift A G) where
  toFun x := ⟨e.val x.val, trivial⟩
  invFun x := ⟨e.val.symm x.val, trivial⟩
  left_inv x := Subtype.ext (e.val.left_inv x.val)
  right_inv x := Subtype.ext (e.val.right_inv x.val)
  continuous_toFun := (e.val.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.val.continuous_invFun.comp continuous_subtypeVal).subtype_mk _
  map_shift' g x := Subtype.ext (e.map_shift g x.val)

/-- Full-shift automorphism associated with a self-conjugacy of `⊤ : Subshift A G`. -/
def FullShiftAut.ofSubshiftEquiv
    (e : SubshiftEquiv (⊤ : Subshift A G) (⊤ : Subshift A G)) :
    FullShiftAut A G :=
  ⟨{ toFun := fun x ↦ (e ⟨x, trivial⟩).val
     invFun := fun x ↦ (e.symm ⟨x, trivial⟩).val
     left_inv := fun x ↦ congrArg Subtype.val (e.symm_apply_apply ⟨x, trivial⟩)
     right_inv := fun x ↦ congrArg Subtype.val (e.apply_symm_apply ⟨x, trivial⟩)
     continuous_toFun :=
       continuous_subtypeVal.comp (e.continuous.comp (continuous_id.subtype_mk _))
     continuous_invFun :=
       continuous_subtypeVal.comp (e.symm.continuous.comp (continuous_id.subtype_mk _)) },
    fun g x ↦ congrArg Subtype.val (e.map_restrictShift g ⟨x, trivial⟩)⟩

/-- Canonical bijection between `FullShiftAut A G` and self-conjugacies `SubshiftEquiv ⊤ ⊤`. -/
def FullShiftAut.equivSubshiftEquiv :
    FullShiftAut A G ≃ SubshiftEquiv (⊤ : Subshift A G) (⊤ : Subshift A G) where
  toFun := FullShiftAut.toSubshiftEquiv
  invFun := FullShiftAut.ofSubshiftEquiv
  left_inv _ := FullShiftAut.ext fun _ ↦ rfl
  right_inv _ := SubshiftEquiv.ext fun _ ↦ rfl

/-- Construct an element of `FullShiftAut A G` from a continuous shift-commuting bijection when `A`
is compact Hausdorff. -/
noncomputable def FullShiftAut.ofContinuousBijective [CompactSpace A] [T2Space A]
    (Φ : (G → A) → (G → A)) (hcont : Continuous Φ)
    (hcomm : ∀ (g : G) (x : G → A), Φ (shift g x) = shift g (Φ x))
    (hbij : Bijective Φ) : FullShiftAut A G :=
  let eqv := Equiv.ofBijective Φ hbij
  ⟨{ toFun := Φ
     invFun := eqv.symm
     left_inv := eqv.left_inv
     right_inv := eqv.right_inv
     continuous_toFun := hcont
     continuous_invFun := by
       rw [continuous_iff_isClosed]
       intro s hs
       have himg : eqv.symm ⁻¹' s = eqv '' s := Set.ext fun y ↦
         ⟨fun hy ↦ ⟨eqv.symm y, hy, eqv.apply_symm_apply y⟩,
           fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (show eqv.symm (eqv x) ∈ s by rwa [eqv.symm_apply_apply])⟩
       rw [himg]
       exact (hs.isCompact.image hcont).isClosed }, hcomm⟩

@[simp, grind =]
theorem FullShiftAut.coe_ofContinuousBijective [CompactSpace A] [T2Space A]
    (Φ : (G → A) → (G → A)) (hcont : Continuous Φ)
    (hcomm : ∀ (g : G) (x : G → A), Φ (shift g x) = shift g (Φ x))
    (hbij : Bijective Φ) (x : G → A) :
    (FullShiftAut.ofContinuousBijective Φ hcont hcomm hbij).val x = Φ x := rfl

end FullShiftAutAPI

section ShiftAut

/-- Every translation `shift g` over an additive commutative group `G` belongs to
`FullShiftAut A G`. -/
def FullShiftAut.shiftAut {G : Type*} [AddCommGroup G] (A : Type*) [TopologicalSpace A]
    (g : G) : FullShiftAut A G :=
  ⟨{ toFun := shift g
     invFun := shift (-g)
     left_inv := fun x ↦ by rw [← shift_add, add_neg_cancel, shift_zero]
     right_inv := fun x ↦ by rw [← shift_add, neg_add_cancel, shift_zero]
     continuous_toFun := continuous_shift g
     continuous_invFun := continuous_shift (-g) },
    fun h x ↦ by
      change shift g (shift h x) = shift h (shift g x)
      rw [← shift_add, ← shift_add, add_comm h g]⟩

@[simp, grind =]
theorem FullShiftAut.coe_shiftAut {G : Type*} [AddCommGroup G] (A : Type*)
    [TopologicalSpace A] (g : G) (x : G → A) :
    (FullShiftAut.shiftAut A g).val x = shift g x := rfl

/-- The unit two-sided shift `twoSidedShift A` viewed as an element of `FullShiftAut A ℤ`. -/
def FullShiftAut.twoSidedShiftAut (A : Type*) [TopologicalSpace A] : FullShiftAut A ℤ :=
  FullShiftAut.shiftAut A (1 : ℤ)

@[simp, grind =]
theorem FullShiftAut.coe_twoSidedShiftAut (A : Type*) [TopologicalSpace A] (x : ℤ → A) :
    (FullShiftAut.twoSidedShiftAut A).val x = twoSidedShift A x := by
  funext k
  simp only [FullShiftAut.twoSidedShiftAut, FullShiftAut.coe_shiftAut, shift_apply,
    twoSidedShift_apply, add_comm]

end ShiftAut

end FullShiftAutGroup

/-! ### 3. Hedlund's surjunctivity theorem on `ℤ → A` -/

section HedlundSurjunctivity

/-- Set of `p`-periodic two-sided configurations `{x : ℤ → A | shift (p : ℤ) x = x}`. -/
def periodicSet (A : Type*) (p : ℕ) : Set (ℤ → A) :=
  {x | shift (p : ℤ) x = x}

theorem periodicSet_def (A : Type*) (p : ℕ) :
    periodicSet A p = {x | shift (p : ℤ) x = x} := rfl

@[simp, grind =]
theorem mem_periodicSet_iff {A : Type*} {p : ℕ} {x : ℤ → A} :
    x ∈ periodicSet A p ↔ shift (p : ℤ) x = x := Iff.rfl

private lemma apply_eq_emod_of_shift_eq {A : Type*} {p : ℕ} (hp : 0 < p) {x : ℤ → A}
    (hx : shift (p : ℤ) x = x) (k : ℤ) :
    x k = x (k % (p : ℤ)) := by
  have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
  have hstep : ∀ (m : ℕ) (r : ℤ), x (r + (m : ℤ) * (p : ℤ)) = x r := fun m r ↦ by
    induction m generalizing r with
    | zero => simp
    | succ m ih =>
      have h1 : r + ((m + 1 : ℕ) : ℤ) * (p : ℤ) = (r + (p : ℤ)) + (m : ℤ) * (p : ℤ) := by
        push_cast; ring
      rw [h1, ih (r + (p : ℤ))]
      have hsh := congrFun hx r
      simpa only [shift_apply, add_comm] using hsh
  have hneg : ∀ (m : ℕ) (r : ℤ), x (r - (m : ℤ) * (p : ℤ)) = x r := fun m r ↦ by
    have heq := hstep m (r - (m : ℤ) * (p : ℤ))
    rw [sub_add_cancel] at heq
    exact heq.symm
  let q := k / (p : ℤ)
  have hdiv : k = k % (p : ℤ) + q * (p : ℤ) := by
    rw [mul_comm, add_comm, Int.mul_ediv_add_emod]
  cases hq_case : q with
  | ofNat m =>
    conv_lhs => rw [hdiv, hq_case]
    simpa [Int.ofNat_eq_natCast] using hstep m (k % (p : ℤ))
  | negSucc m =>
    have hq : q * (p : ℤ) = -(((m + 1 : ℕ) : ℤ) * (p : ℤ)) := by
      rw [hq_case, show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, neg_mul]
    conv_lhs => rw [hdiv, hq, ← sub_eq_add_neg]
    exact hneg (m + 1) (k % (p : ℤ))

private lemma finite_periodicSet {A : Type*} [Finite A] {p : ℕ} (hp : 0 < p) :
    (periodicSet A p).Finite := by
  let f : periodicSet A p → (Fin p → A) := fun x i ↦ x.val (i.val : ℤ)
  refine Finite.of_injective f fun x y hxy ↦ Subtype.ext <| funext fun k ↦ ?_
  have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
  have hr0 : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k hpz.ne'
  have hrlt : k % (p : ℤ) < p := Int.emod_lt_of_pos k hpz
  have hidx : (k % (p : ℤ)).toNat < p := by omega
  have heq := congrFun hxy ⟨(k % (p : ℤ)).toNat, hidx⟩
  simp only [f] at heq
  rw [Int.toNat_of_nonneg hr0] at heq
  rw [apply_eq_emod_of_shift_eq hp x.property k, apply_eq_emod_of_shift_eq hp y.property k, heq]

private lemma dense_iUnion_periodicSet (A : Type*) [TopologicalSpace A] :
    Dense (⋃ p : ℕ, ⋃ (_ : 0 < p), periodicSet A p) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨I, u, hu_open, hI_sub⟩ := isOpen_pi_iff.mp hU x hx
  let M : ℕ := I.sup Int.natAbs
  let p : ℕ := 2 * M + 1
  have hp : 0 < p := by omega
  have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
  let z : ℤ → A := fun k ↦ x ((k + (M : ℤ)) % (p : ℤ) - (M : ℤ))
  have hz_per : z ∈ periodicSet A p := by
    rw [mem_periodicSet_iff]
    funext k
    simp only [shift_apply, z]
    have hmod : (p : ℤ) + k + (M : ℤ) = (k + (M : ℤ)) + 1 * (p : ℤ) := by ring
    rw [hmod, Int.add_mul_emod_self_right]
  have hz_U : z ∈ U := by
    refine hI_sub fun i hi ↦ ?_
    have hi_fin : i ∈ I := Finset.mem_coe.mp hi
    have habs : i.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hi_fin
    have h0 : 0 ≤ i + (M : ℤ) := by omega
    have hlt : i + (M : ℤ) < (p : ℤ) := by omega
    have hz_eq : z i = x i := by
      simp only [z, Int.emod_eq_of_lt h0 hlt, add_sub_cancel_right]
    rw [hz_eq]
    exact (hu_open i hi_fin).2
  exact ⟨z, hz_U, mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, hz_per⟩⟩⟩

/-- **Hedlund's Surjunctivity Theorem**: over a finite discrete alphabet `A`, every continuous
injective shift-commuting self-map `Φ : (ℤ → A) → (ℤ → A)` is surjective (and hence bijective). -/
theorem hedlund_surjective_of_injective {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] {Φ : (ℤ → A) → (ℤ → A)} (hcont : Continuous Φ)
    (hcomm : ∀ (g : ℤ) (x : ℤ → A), Φ (shift g x) = shift g (Φ x))
    (hinj : Injective Φ) : Surjective Φ := by
  have hmaps : ∀ p : ℕ, MapsTo Φ (periodicSet A p) (periodicSet A p) := fun p x hx ↦ by
    rw [mem_periodicSet_iff] at hx ⊢
    rw [← hcomm (p : ℤ) x, hx]
  have hsub : (⋃ p : ℕ, ⋃ (_ : 0 < p), periodicSet A p) ⊆ range Φ := by
    intro y hy
    obtain ⟨p, hp, hy_per⟩ := mem_iUnion₂.mp hy
    have hfin : (periodicSet A p).Finite := finite_periodicSet hp
    have hinj_res : Injective ((hmaps p).restrict Φ _ _) := fun x₁ x₂ h ↦
      Subtype.ext (hinj (congrArg Subtype.val h))
    have hsurj_res := hfin.injective_iff_surjective.mp hinj_res
    obtain ⟨x, hx⟩ := hsurj_res ⟨y, hy_per⟩
    exact ⟨x.val, congrArg Subtype.val hx⟩
  have hclosed : IsClosed (range Φ) := by
    rw [← image_univ]
    exact (isCompact_univ.image hcont).isClosed
  have huniv : (Set.univ : Set (ℤ → A)) ⊆ range Φ := by
    have hcl := hclosed.closure_subset_iff.mpr hsub
    rwa [(dense_iUnion_periodicSet A).closure_eq] at hcl
  exact fun y ↦ huniv (mem_univ y)

/-- Over a finite discrete alphabet `A`, a continuous shift-commuting map `(ℤ → A) → (ℤ → A)` is
bijective if and only if it is injective. -/
theorem hedlund_bijective_iff_injective {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] {Φ : (ℤ → A) → (ℤ → A)} (hcont : Continuous Φ)
    (hcomm : ∀ (g : ℤ) (x : ℤ → A), Φ (shift g x) = shift g (Φ x)) :
    Bijective Φ ↔ Injective Φ :=
  ⟨fun h ↦ h.1, fun hinj ↦ ⟨hinj, hedlund_surjective_of_injective hcont hcomm hinj⟩⟩

/-- Construct a `FullShiftAut A ℤ` from any continuous injective shift-commuting self-map of
`ℤ → A` over a finite discrete alphabet `A`. -/
noncomputable def FullShiftAut.ofInjective {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] (Φ : (ℤ → A) → (ℤ → A)) (hcont : Continuous Φ)
    (hcomm : ∀ (g : ℤ) (x : ℤ → A), Φ (shift g x) = shift g (Φ x)) (hinj : Injective Φ) :
    FullShiftAut A ℤ :=
  FullShiftAut.ofContinuousBijective Φ hcont hcomm
    ⟨hinj, hedlund_surjective_of_injective hcont hcomm hinj⟩

@[simp, grind =]
theorem FullShiftAut.coe_ofInjective {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] (Φ : (ℤ → A) → (ℤ → A)) (hcont : Continuous Φ)
    (hcomm : ∀ (g : ℤ) (x : ℤ → A), Φ (shift g x) = shift g (Φ x)) (hinj : Injective Φ)
    (x : ℤ → A) :
    (FullShiftAut.ofInjective Φ hcont hcomm hinj).val x = Φ x := rfl

end HedlundSurjunctivity

/-! ### 4. Permutive local rules and binary one-sided permutive rigidity -/

section PermutiveAndRigidity

/-- A local rule `f : (ι → A) → A` is **permutive** at coordinate `i : ι` if fixing all other
coordinates always yields a bijection `A → A` in coordinate `i`. -/
def IsPermutiveAt {ι A : Type*} [DecidableEq ι] (f : (ι → A) → A) (i : ι) : Prop :=
  ∀ w : ι → A, Bijective (fun s : A ↦ f (Function.update w i s))

theorem isPermutiveAt_def {ι A : Type*} [DecidableEq ι] (f : (ι → A) → A) (i : ι) :
    IsPermutiveAt f i = ∀ w : ι → A, Bijective (fun s : A ↦ f (Function.update w i s)) := rfl

theorem isPermutiveAt_iff {ι A : Type*} [DecidableEq ι] {f : (ι → A) → A} {i : ι} :
    IsPermutiveAt f i ↔ ∀ w : ι → A, Bijective (fun s : A ↦ f (Function.update w i s)) :=
  Iff.rfl

/-- Forward-looking (right) one-sided sliding-block code of span `M` on `ℤ → A`, reading
coordinates `i, i + 1, ..., i + M`. -/
def rightSlidingCode {A B : Type*} (M : ℕ) (f : (Fin (M + 1) → A) → B)
    (x : ℤ → A) (i : ℤ) : B :=
  f fun j ↦ x (i + (j.val : ℤ))

theorem rightSlidingCode_def {A B : Type*} (M : ℕ) (f : (Fin (M + 1) → A) → B)
    (x : ℤ → A) :
    rightSlidingCode M f x = fun i ↦ f fun j ↦ x (i + (j.val : ℤ)) := rfl

@[simp, grind =]
theorem rightSlidingCode_apply {A B : Type*} (M : ℕ) (f : (Fin (M + 1) → A) → B)
    (x : ℤ → A) (i : ℤ) :
    rightSlidingCode M f x i = f fun j ↦ x (i + (j.val : ℤ)) := rfl

/-- Backward-looking (left) one-sided sliding-block code of span `M` on `ℤ → A`, reading
coordinates `i - M, ..., i - 1, i`. -/
def leftSlidingCode {A B : Type*} (M : ℕ) (f : (Fin (M + 1) → A) → B)
    (x : ℤ → A) (i : ℤ) : B :=
  f fun j ↦ x (i - (M : ℤ) + (j.val : ℤ))

theorem leftSlidingCode_def {A B : Type*} (M : ℕ) (f : (Fin (M + 1) → A) → B)
    (x : ℤ → A) :
    leftSlidingCode M f x = fun i ↦ f fun j ↦ x (i - (M : ℤ) + (j.val : ℤ)) := rfl

@[simp, grind =]
theorem leftSlidingCode_apply {A B : Type*} (M : ℕ) (f : (Fin (M + 1) → A) → B)
    (x : ℤ → A) (i : ℤ) :
    leftSlidingCode M f x i = f fun j ↦ x (i - (M : ℤ) + (j.val : ℤ)) := rfl

theorem continuous_rightSlidingCode {A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] (M : ℕ) (f : (Fin (M + 1) → A) → B) :
    Continuous (rightSlidingCode M f) :=
  continuous_pi fun i ↦ continuous_of_discreteTopology.comp
    (continuous_pi fun j ↦ continuous_apply (i + (j.val : ℤ)))

theorem continuous_leftSlidingCode {A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] (M : ℕ) (f : (Fin (M + 1) → A) → B) :
    Continuous (leftSlidingCode M f) :=
  continuous_pi fun i ↦ continuous_of_discreteTopology.comp
    (continuous_pi fun j ↦ continuous_apply (i - (M : ℤ) + (j.val : ℤ)))

theorem rightSlidingCode_shift {A B : Type*} (M : ℕ) (f : (Fin (M + 1) → A) → B)
    (g : ℤ) (x : ℤ → A) :
    rightSlidingCode M f (shift g x) = shift g (rightSlidingCode M f x) := by
  funext i
  simp only [rightSlidingCode_apply, shift_apply]
  congr 1
  funext j
  exact congrArg x (by omega)

theorem leftSlidingCode_shift {A B : Type*} (M : ℕ) (f : (Fin (M + 1) → A) → B)
    (g : ℤ) (x : ℤ → A) :
    leftSlidingCode M f (shift g x) = shift g (leftSlidingCode M f x) := by
  funext i
  simp only [leftSlidingCode_apply, shift_apply]
  congr 1
  funext j
  exact congrArg x (by omega)

private def rightOneSidedCode {A : Type*} (M : ℕ) (f : (Fin (M + 1) → A) → A)
    (x : ℕ → A) (n : ℕ) : A :=
  f fun j ↦ x (n + j.val)

private lemma rightOneSidedCode_eq_slidingBlockCode {A : Type*} (M : ℕ)
    (f : (Fin (M + 1) → A) → A) (x : ℕ → A) :
    rightOneSidedCode M f x =
      slidingBlockCode (Finset.image (fun j : Fin (M + 1) ↦ j.val) Finset.univ)
        (fun w ↦ f fun j ↦ w ⟨j.val, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) x := rfl

private lemma continuous_rightOneSidedCode {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (M : ℕ) (f : (Fin (M + 1) → A) → A) :
    Continuous (rightOneSidedCode M f) := by
  rw [funext (rightOneSidedCode_eq_slidingBlockCode M f)]
  exact continuous_slidingBlockCode_of_discrete _ _

private lemma rightOneSidedCode_shift {A : Type*} (M : ℕ) (f : (Fin (M + 1) → A) → A)
    (g : ℕ) (x : ℕ → A) :
    rightOneSidedCode M f (shift g x) = shift g (rightOneSidedCode M f x) := by
  funext n
  simp only [rightOneSidedCode, shift_apply, Nat.add_assoc]

private lemma bijective_rightOneSidedCode_of_injective_rightSlidingCode {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] (a₀ : A) {M : ℕ}
    {f : (Fin (M + 1) → A) → A} (hperm : IsPermutiveAt f 0)
    (hinj : Injective (rightSlidingCode M f)) :
    Bijective (rightOneSidedCode M f) := by
  have hbij2 : Bijective (rightSlidingCode M f) :=
    ⟨hinj, hedlund_surjective_of_injective (continuous_rightSlidingCode M f)
      (rightSlidingCode_shift M f) hinj⟩
  let eqv2 := Equiv.ofBijective _ hbij2
  let e2 : (ℤ → A) ≃ₜ (ℤ → A) :=
    { toFun := rightSlidingCode M f
      invFun := eqv2.symm
      left_inv := eqv2.left_inv
      right_inv := eqv2.right_inv
      continuous_toFun := continuous_rightSlidingCode M f
      continuous_invFun :=
        continuous_symm_of_continuous_bijective eqv2 (continuous_rightSlidingCode M f) }
  have he2_coe : ∀ z : ℤ → A, e2 z = rightSlidingCode M f z := fun _ ↦ rfl
  have he2_inv_comm : ∀ (g : ℤ) (y : ℤ → A), e2.symm (shift g y) = shift g (e2.symm y) := by
    intro g y
    apply e2.injective
    rw [he2_coe (e2.symm (shift g y)), he2_coe (shift g (e2.symm y)), rightSlidingCode_shift,
      ← he2_coe (e2.symm y), e2.apply_symm_apply]
    change rightSlidingCode M f (e2.symm (shift g y)) = shift g y
    rw [← he2_coe (e2.symm (shift g y)), e2.apply_symm_apply]
  obtain ⟨U, hinv_code⟩ := (continuous_and_shift_comm_iff_exists_slidingBlockCode e2.symm).mp
    ⟨e2.continuous_invFun, he2_inv_comm⟩
  obtain ⟨f_inv, hf_inv⟩ := hinv_code
  let L : ℕ := U.sup Int.natAbs
  have hinj1 : Injective (rightOneSidedCode M f) := by
    intro x₁ x₂ hx
    let z₁ : ℤ → A := fun k ↦ if 0 ≤ k then x₁ k.toNat else a₀
    let z₂ : ℤ → A := fun k ↦ if 0 ≤ k then x₂ k.toNat else a₀
    have hz_nonneg : ∀ (k : ℤ), 0 ≤ k →
        rightSlidingCode M f z₁ k = rightSlidingCode M f z₂ k := fun k hk ↦ by
      have hsub : (fun j : Fin (M + 1) ↦ z₁ (k + (j.val : ℤ))) =
          fun j : Fin (M + 1) ↦ x₁ (k.toNat + j.val) := by
        funext j
        have hkj : 0 ≤ k + (j.val : ℤ) := by omega
        simp only [z₁, ite_eq_left hkj]
        congr 1
        omega
      have hsub2 : (fun j : Fin (M + 1) ↦ z₂ (k + (j.val : ℤ))) =
          fun j : Fin (M + 1) ↦ x₂ (k.toNat + j.val) := by
        funext j
        have hkj : 0 ≤ k + (j.val : ℤ) := by omega
        simp only [z₂, ite_eq_left hkj]
        congr 1
        omega
      change f (fun j ↦ z₁ (k + (j.val : ℤ))) = f (fun j ↦ z₂ (k + (j.val : ℤ)))
      rw [hsub, hsub2]
      exact congrFun hx k.toNat
    have hx_ge : ∀ n : ℕ, L ≤ n → x₁ n = x₂ n := fun n hn ↦ by
      have hz₁_eq : z₁ (n : ℤ) =
          slidingBlockCode U f_inv (rightSlidingCode M f z₁) (n : ℤ) := by
        have hinv1 := congrFun (congrFun hf_inv (rightSlidingCode M f z₁)) (n : ℤ)
        have hlhs : e2.symm (rightSlidingCode M f z₁) = z₁ := e2.left_inv z₁
        exact (congrFun hlhs (n : ℤ)).symm.trans hinv1
      have hz₂_eq : z₂ (n : ℤ) =
          slidingBlockCode U f_inv (rightSlidingCode M f z₂) (n : ℤ) := by
        have hinv2 := congrFun (congrFun hf_inv (rightSlidingCode M f z₂)) (n : ℤ)
        have hlhs : e2.symm (rightSlidingCode M f z₂) = z₂ := e2.left_inv z₂
        exact (congrFun hlhs (n : ℤ)).symm.trans hinv2
      have hcongr : slidingBlockCode U f_inv (rightSlidingCode M f z₁) (n : ℤ) =
          slidingBlockCode U f_inv (rightSlidingCode M f z₂) (n : ℤ) :=
        slidingBlockCode_apply_congr f_inv fun u hu ↦ by
          have hu_le : u.natAbs ≤ L := Finset.le_sup (f := Int.natAbs) hu
          exact hz_nonneg ((n : ℤ) + u) (by omega)
      have hn1 : z₁ (n : ℤ) = x₁ n := by
        simp only [z₁, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
      have hn2 : z₂ (n : ℤ) = x₂ n := by
        simp only [z₂, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
      rw [← hn1, ← hn2, hz₁_eq, hz₂_eq, hcongr]
    have hx_down : ∀ d : ℕ, ∀ n : ℕ, L ≤ n + d → x₁ n = x₂ n := fun d ↦ by
      induction d with
      | zero => exact fun n hn ↦ hx_ge n (by omega)
      | succ d ih =>
        intro n hn
        by_cases hn_ge : L ≤ n + d
        · exact ih n hn_ge
        · have hagree : ∀ j : Fin (M + 1), j ≠ 0 → x₁ (n + j.val) = x₂ (n + j.val) := fun j hj ↦
            ih (n + j.val) (by
              have hjpos : 0 < j.val := Fin.pos_of_ne_zero hj
              omega)
          have hf_eq : f (fun j ↦ x₁ (n + j.val)) = f (fun j ↦ x₂ (n + j.val)) := congrFun hx n
          have hw2 : (fun j : Fin (M + 1) ↦ x₂ (n + j.val)) =
              Function.update (fun j : Fin (M + 1) ↦ x₁ (n + j.val)) 0 (x₂ n) := by
            funext j
            by_cases hj : j = 0
            · subst hj; simp
            · rw [Function.update_of_ne hj, hagree j hj]
          have hw1 : (fun j : Fin (M + 1) ↦ x₁ (n + j.val)) =
              Function.update (fun j : Fin (M + 1) ↦ x₁ (n + j.val)) 0 (x₁ n) := by
            funext j
            by_cases hj : j = 0
            · subst hj; simp
            · rw [Function.update_of_ne hj]
          rw [hw1, hw2] at hf_eq
          exact (hperm _).1 hf_eq
    funext n
    exact hx_down L n (by omega)
  have hsurj1 : Surjective (rightOneSidedCode M f) := fun y ↦ by
    obtain ⟨z, hz⟩ := hbij2.2 fun k ↦ if 0 ≤ k then y k.toNat else a₀
    refine ⟨fun n ↦ z (n : ℤ), funext fun n ↦ ?_⟩
    have hcongr := congrFun hz (n : ℤ)
    simp only [rightSlidingCode_apply, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
      at hcongr
    refine Eq.trans (congrArg f (funext fun j ↦ ?_)) hcongr
    have hkj : (n : ℤ) + (j.val : ℤ) = ((n + j.val : ℕ) : ℤ) := by omega
    exact congrArg z hkj.symm
  exact ⟨hinj1, hsurj1⟩

private lemma exists_oneSided_invWindow_at_zero {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (a₀ : A) {M : ℕ} {f : (Fin (M + 1) → A) → A}
    (hperm : IsPermutiveAt f 0) (hinj : Injective (rightSlidingCode M f)) :
    ∃ (R : ℕ) (h : (Fin (R + 1) → A) → A),
      ∀ x : ℕ → A, h (fun i ↦ rightOneSidedCode M f x i.val) = x 0 := by
  have hbij1 := bijective_rightOneSidedCode_of_injective_rightSlidingCode a₀ hperm hinj
  let eqv1 := Equiv.ofBijective _ hbij1
  let e1 : (ℕ → A) ≃ₜ (ℕ → A) :=
    { toFun := rightOneSidedCode M f
      invFun := eqv1.symm
      left_inv := eqv1.left_inv
      right_inv := eqv1.right_inv
      continuous_toFun := continuous_rightOneSidedCode M f
      continuous_invFun :=
        continuous_symm_of_continuous_bijective eqv1 (continuous_rightOneSidedCode M f) }
  have he1_coe : ∀ z : ℕ → A, e1 z = rightOneSidedCode M f z := fun _ ↦ rfl
  have he1_inv_comm : ∀ (g : ℕ) (y : ℕ → A), e1.symm (shift g y) = shift g (e1.symm y) := by
    intro g y
    apply e1.injective
    rw [he1_coe (e1.symm (shift g y)), he1_coe (shift g (e1.symm y)), rightOneSidedCode_shift,
      ← he1_coe (e1.symm y), e1.apply_symm_apply]
    change rightOneSidedCode M f (e1.symm (shift g y)) = shift g y
    rw [← he1_coe (e1.symm (shift g y)), e1.apply_symm_apply]
  obtain ⟨V, h_inv, hf_inv⟩ :=
    (continuous_and_shift_comm_iff_exists_slidingBlockCode e1.symm).mp
      ⟨e1.continuous_invFun, he1_inv_comm⟩
  let R : ℕ := V.sup id
  let h : (Fin (R + 1) → A) → A := fun w ↦
    h_inv fun v ↦ w ⟨v.val, by
      have hv : v.val ≤ R := Finset.le_sup (f := id) v.property
      omega⟩
  refine ⟨R, h, fun x ↦ ?_⟩
  have hlhs : e1.symm (rightOneSidedCode M f x) = x := e1.left_inv x
  have heq : e1.symm (rightOneSidedCode M f x) 0 = x 0 := congrFun hlhs 0
  have hcode : e1.symm (rightOneSidedCode M f x) 0 =
      slidingBlockCode V h_inv (rightOneSidedCode M f x) 0 :=
    congrFun (congrFun hf_inv (rightOneSidedCode M f x)) 0
  rw [← heq, hcode, slidingBlockCode_apply]
  simp only [h, zero_add]

private noncomputable def prependSolve {A : Type*} {M : ℕ} (a₀ : A)
    (f : (Fin (M + 1) → A) → A) (hperm : IsPermutiveAt f 0) (y : A) (tail : ℕ → A) :
    ℕ → A :=
  let w : Fin (M + 1) → A := fun j ↦ if j.val = 0 then a₀ else tail (j.val - 1)
  let s : A := (Equiv.ofBijective _ (hperm w)).symm y
  fun
    | 0 => s
    | n + 1 => tail n

private lemma rightOneSidedCode_prependSolve_zero {A : Type*} {M : ℕ} (a₀ : A)
    (f : (Fin (M + 1) → A) → A) (hperm : IsPermutiveAt f 0) (y : A) (tail : ℕ → A) :
    rightOneSidedCode M f (prependSolve a₀ f hperm y tail) 0 = y := by
  let w : Fin (M + 1) → A := fun j ↦ if j.val = 0 then a₀ else tail (j.val - 1)
  have hw : (fun j : Fin (M + 1) ↦ prependSolve a₀ f hperm y tail (0 + j.val)) =
      Function.update w 0 ((Equiv.ofBijective _ (hperm w)).symm y) := by
    funext j
    by_cases hj : j = 0
    · subst hj
      rw [Function.update_self]
      rfl
    · have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      have hsucc : j.val = (j.val - 1) + 1 := by omega
      rw [Function.update_of_ne hj]
      simp only [zero_add, w, ite_eq_right hj0]
      conv_lhs => rw [hsucc]
      rfl
  change f (fun j ↦ prependSolve a₀ f hperm y tail (0 + j.val)) = y
  rw [hw]
  exact (Equiv.ofBijective _ (hperm w)).apply_symm_apply y

private noncomputable def buildSolve {A : Type*} {M : ℕ} (a₀ : A)
    (f : (Fin (M + 1) → A) → A) (hperm : IsPermutiveAt f 0) :
    List A → (ℕ → A) → (ℕ → A)
  | [], tail => tail
  | y :: ys, tail => prependSolve a₀ f hperm y (buildSolve a₀ f hperm ys tail)

private lemma symm_ofBijective_congr {α β : Type*} {f g : α → β} (hf : Bijective f)
    (hg : Bijective g) (h : f = g) (y : β) :
    (Equiv.ofBijective f hf).symm y = (Equiv.ofBijective g hg).symm y := by
  subst h
  rfl

private lemma buildSolve_congr {A : Type*} {M : ℕ} (a₀ : A)
    (f : (Fin (M + 1) → A) → A) (hperm : IsPermutiveAt f 0) (u : List A)
    {tail₁ tail₂ : ℕ → A} (htail : ∀ k < M, tail₁ k = tail₂ k) :
    ∀ k < u.length + M, buildSolve a₀ f hperm u tail₁ k = buildSolve a₀ f hperm u tail₂ k := by
  induction u with
  | nil => exact fun k hk ↦ htail k (by simpa using hk)
  | cons y ys ih =>
    intro k hk
    have hys : ∀ j < M, buildSolve a₀ f hperm ys tail₁ j = buildSolve a₀ f hperm ys tail₂ j :=
      fun j hj ↦ ih j (by omega)
    have hfun :
        (fun j : Fin (M + 1) ↦
          if j.val = 0 then a₀ else buildSolve a₀ f hperm ys tail₁ (j.val - 1)) =
        (fun j : Fin (M + 1) ↦
          if j.val = 0 then a₀ else buildSolve a₀ f hperm ys tail₂ (j.val - 1)) := by
      funext j
      by_cases hj : j.val = 0
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        exact hys (j.val - 1) (by omega)
    cases k with
    | zero =>
      simp only [buildSolve, prependSolve]
      exact symm_ofBijective_congr _ _ (by rw [hfun]) y
    | succ k' =>
      simp only [buildSolve, prependSolve]
      exact ih k' (by simp only [List.length_cons] at hk; omega)

private lemma rightOneSidedCode_buildSolve_lt {A : Type*} {M : ℕ} (a₀ : A)
    (f : (Fin (M + 1) → A) → A) (hperm : IsPermutiveAt f 0) (u : List A) (tail : ℕ → A)
    {i : ℕ} (hi : i < u.length) :
    rightOneSidedCode M f (buildSolve a₀ f hperm u tail) i = u[i] := by
  induction u generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero =>
      simpa only [buildSolve, List.getElem_cons_zero] using
        rightOneSidedCode_prependSolve_zero a₀ f hperm y (buildSolve a₀ f hperm ys tail)
    | succ i' =>
      have hi' : i' < ys.length := by simpa using hi
      have hshift :
          (fun j : Fin (M + 1) ↦
            prependSolve a₀ f hperm y (buildSolve a₀ f hperm ys tail) ((i' + 1) + j.val)) =
          fun j : Fin (M + 1) ↦ buildSolve a₀ f hperm ys tail (i' + j.val) := by
        funext j
        rw [show (i' + 1) + j.val = (i' + j.val) + 1 by omega]
        rfl
      change f (fun j ↦ prependSolve a₀ f hperm y (buildSolve a₀ f hperm ys tail)
          ((i' + 1) + j.val)) = (y :: ys)[i' + 1]
      rw [hshift, List.getElem_cons_succ]
      exact ih hi'

private lemma buildSolve_add_length {A : Type*} {M : ℕ} (a₀ : A)
    (f : (Fin (M + 1) → A) → A) (hperm : IsPermutiveAt f 0) (u : List A) (tail : ℕ → A)
    (j : ℕ) :
    buildSolve a₀ f hperm u tail (u.length + j) = tail j := by
  induction u with
  | nil => simp [buildSolve]
  | cons y ys ih =>
    rw [List.length_cons, show ys.length + 1 + j = (ys.length + j) + 1 by omega]
    exact ih

private lemma eq_or_eq_of_card_eq_two {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    {c₁ c₂ : A} (hc : c₁ ≠ c₂) (c : A) : c = c₁ ∨ c = c₂ := by
  classical
  have hsub : ({c₁, c₂} : Finset A) ⊆ Finset.univ := Finset.subset_univ _
  have hcard_pair : ({c₁, c₂} : Finset A).card = 2 := Finset.card_pair hc
  have heq : ({c₁, c₂} : Finset A) = Finset.univ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_pair, Finset.card_univ, hcard])
  have hc_mem : c ∈ ({c₁, c₂} : Finset A) := heq ▸ Finset.mem_univ c
  exact Finset.mem_insert.mp hc_mem |>.imp id Finset.mem_singleton.mp

private lemma rightSlidingCode_eq_oneBlock_aux {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Fintype A] (hcard : Fintype.card A = 2) :
    ∀ (M : ℕ) (f : (Fin (M + 1) → A) → A),
      IsPermutiveAt f 0 → Injective (rightSlidingCode M f) →
      ∃ g : A ≃ A, ∀ w : Fin (M + 1) → A, f w = g (w 0)
  | 0, f, hperm, _ => by
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
    let g : A ≃ A := Equiv.ofBijective _ (hperm (fun _ ↦ a₀))
    refine ⟨g, fun w ↦ ?_⟩
    have hw : w = Function.update (fun _ : Fin 1 ↦ a₀) 0 (w 0) := by
      funext j
      obtain rfl : j = 0 := Fin.eq_zero j
      simp
    conv_lhs => rw [hw]
    rfl
  | M + 1, f, hperm, hinj => by
    classical
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
    have hex := exists_oneSided_invWindow_at_zero a₀ hperm hinj
    obtain ⟨h, hh⟩ := Nat.find_spec hex
    have hmin : ∀ r < Nat.find hex,
        ¬ ∃ h' : (Fin (r + 1) → A) → A,
          ∀ x : ℕ → A, h' (fun i ↦ rightOneSidedCode (M + 1) f x i.val) = x 0 :=
      fun _ hr ↦ Nat.find_min hex hr
    generalize hR_def : Nat.find hex = R at h hh hmin
    by_cases hR : R = 0
    · subst hR
      let h₁ : A → A := fun b ↦ h (fun _ ↦ b)
      have hh₁ : ∀ w : Fin (M + 2) → A, h₁ (f w) = w 0 := fun w ↦ by
        let x : ℕ → A := fun n ↦ if hn : n < M + 2 then w ⟨n, hn⟩ else a₀
        have hw_x : (fun j : Fin (M + 2) ↦ x (0 + j.val)) = w := by
          funext j
          simp [x, j.isLt]
        have hx0 : x 0 = w 0 := by simp [x]
        have heq := hh x
        have hconst : (fun _ : Fin 1 ↦ rightOneSidedCode (M + 1) f x 0) =
            (fun i : Fin 1 ↦ rightOneSidedCode (M + 1) f x i.val) := by
          funext i
          obtain rfl : i = 0 := Fin.eq_zero i
          rfl
        rw [← hx0, ← heq, ← hconst]
        change h (fun _ ↦ f w) = h (fun _ ↦ f (fun j ↦ x (0 + j.val)))
        rw [hw_x]
      have hh₁_surj : Surjective h₁ := fun a ↦ ⟨f (fun _ ↦ a), hh₁ (fun _ ↦ a)⟩
      have hh₁_bij : Bijective h₁ :=
        ⟨(Finite.injective_iff_surjective).mpr hh₁_surj, hh₁_surj⟩
      let g : A ≃ A := (Equiv.ofBijective h₁ hh₁_bij).symm
      refine ⟨g, fun w ↦ ?_⟩
      change f w = (Equiv.ofBijective h₁ hh₁_bij).symm (w 0)
      rw [← hh₁ w]
      exact ((Equiv.ofBijective h₁ hh₁_bij).left_inv (f w)).symm
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR
      have hdep : ∃ (u₀ : Fin (r + 1) → A) (c₁ c₂ : A),
          h (Fin.snoc u₀ c₁) ≠ h (Fin.snoc u₀ c₂) := by
        by_contra! hconst
        apply hmin r (Nat.lt_succ_self r)
        refine ⟨fun u ↦ h (Fin.snoc u a₀), fun x ↦ ?_⟩
        have hsnoc : Fin.snoc (fun i : Fin (r + 1) ↦ rightOneSidedCode (M + 1) f x i.val)
            (rightOneSidedCode (M + 1) f x (r + 1)) =
            (fun i : Fin (r + 2) ↦ rightOneSidedCode (M + 1) f x i.val) := by
          funext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp
          · simp
        calc h (Fin.snoc (fun i : Fin (r + 1) ↦ rightOneSidedCode (M + 1) f x i.val) a₀)
            = h (Fin.snoc (fun i : Fin (r + 1) ↦ rightOneSidedCode (M + 1) f x i.val)
                (rightOneSidedCode (M + 1) f x (r + 1))) :=
              hconst _ a₀ _
          _ = h (fun i : Fin (r + 2) ↦ rightOneSidedCode (M + 1) f x i.val) := by
              rw [hsnoc]
          _ = x 0 := hh x
      obtain ⟨u₀, c₁, c₂, hne⟩ := hdep
      have hc_ne : c₁ ≠ c₂ := fun hceq ↦ hne (congrArg (fun c ↦ h (Fin.snoc u₀ c)) hceq)
      let ψ : A → A := fun c ↦ h (Fin.snoc u₀ c)
      have hψ_inj : Injective ψ := fun a b hab ↦ by
        rcases eq_or_eq_of_card_eq_two hcard hc_ne a with rfl | rfl <;>
          rcases eq_or_eq_of_card_eq_two hcard hc_ne b with rfl | rfl <;>
          first | rfl | exact (hne hab).elim | exact (hne hab.symm).elim
      have hindep : ∀ (v : Fin (M + 1) → A) (d₁ d₂ : A),
          f (Fin.snoc v d₁) = f (Fin.snoc v d₂) := fun v d₁ d₂ ↦ by
        let tailFn : A → ℕ → A := fun d k ↦
          if hk : k < M + 1 then v ⟨k, hk⟩ else if k = M + 1 then d else a₀
        let x₁ : ℕ → A := buildSolve a₀ f hperm (List.ofFn u₀) (tailFn d₁)
        let x₂ : ℕ → A := buildSolve a₀ f hperm (List.ofFn u₀) (tailFn d₂)
        have hx_tail : ∀ k < M + 1, tailFn d₁ k = tailFn d₂ k := fun k hk ↦ by
          simp only [tailFn, hk, ↓reduceDIte]
        have hx0 : x₁ 0 = x₂ 0 :=
          buildSolve_congr a₀ f hperm (List.ofFn u₀) hx_tail 0 (by simp)
        have hpre : ∀ d : A, ∀ i : Fin (r + 1),
            rightOneSidedCode (M + 1) f (buildSolve a₀ f hperm (List.ofFn u₀) (tailFn d)) i.val =
              u₀ i := fun d i ↦ by
          have hi_lt : i.val < (List.ofFn u₀).length := by rw [List.length_ofFn]; exact i.isLt
          rw [rightOneSidedCode_buildSolve_lt a₀ f hperm (List.ofFn u₀) (tailFn d) hi_lt,
            List.getElem_ofFn]
        have hlast : ∀ d : A,
            rightOneSidedCode (M + 1) f (buildSolve a₀ f hperm (List.ofFn u₀) (tailFn d)) (r + 1) =
              f (Fin.snoc v d) := fun d ↦ by
          have hsub : (fun j : Fin (M + 2) ↦
              buildSolve a₀ f hperm (List.ofFn u₀) (tailFn d) ((r + 1) + j.val)) =
              Fin.snoc v d := by
            have hadd := buildSolve_add_length a₀ f hperm (List.ofFn u₀) (tailFn d)
            rw [List.length_ofFn] at hadd
            funext j
            rw [hadd]
            refine Fin.lastCases ?_ (fun k ↦ ?_) j
            · simp only [tailFn, Fin.val_last, lt_self_iff_false, ↓reduceDIte, ↓reduceIte,
                Fin.snoc_last]
            · simp only [tailFn, Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.snoc_castSucc]
          change f (fun j ↦ buildSolve a₀ f hperm (List.ofFn u₀) (tailFn d) ((r + 1) + j.val)) =
            f (Fin.snoc v d)
          rw [hsub]
        have hvec : ∀ d : A,
            (fun i : Fin (r + 2) ↦
              rightOneSidedCode (M + 1) f (buildSolve a₀ f hperm (List.ofFn u₀) (tailFn d)) i.val) =
              Fin.snoc u₀ (f (Fin.snoc v d)) := fun d ↦ by
          funext i
          refine Fin.lastCases ?_ (fun k ↦ ?_) i
          · simpa only [Fin.val_last, Fin.snoc_last] using hlast d
          · simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using hpre d k
        have heval1 : ψ (f (Fin.snoc v d₁)) = x₁ 0 := by
          change h (Fin.snoc u₀ (f (Fin.snoc v d₁))) = x₁ 0
          rw [← hvec d₁]
          exact hh x₁
        have heval2 : ψ (f (Fin.snoc v d₂)) = x₂ 0 := by
          change h (Fin.snoc u₀ (f (Fin.snoc v d₂))) = x₂ 0
          rw [← hvec d₂]
          exact hh x₂
        exact hψ_inj (heval1.trans (hx0.trans heval2.symm))
      let f' : (Fin (M + 1) → A) → A := fun v ↦ f (Fin.snoc v a₀)
      have hf'_eq : ∀ w : Fin (M + 2) → A, f w = f' (Fin.init w) := fun w ↦ by
        have hw : w = Fin.snoc (Fin.init w) (w (Fin.last (M + 1))) :=
          (Fin.snoc_init_self w).symm
        conv_lhs => rw [hw]
        exact hindep (Fin.init w) (w (Fin.last (M + 1))) a₀
      have hperm' : IsPermutiveAt f' 0 := fun v ↦ by
        have hfun : (fun s : A ↦ f' (Function.update v 0 s)) =
            (fun s : A ↦ f (Function.update (Fin.snoc v a₀) 0 s)) := by
          funext s
          change f (Fin.snoc (Function.update v 0 s) a₀) = f (Function.update (Fin.snoc v a₀) 0 s)
          congr 1
          funext j
          refine Fin.lastCases ?_ (fun k ↦ ?_) j
          · have hne : Fin.last (M + 1) ≠ 0 := by simp [Fin.ext_iff]
            rw [Fin.snoc_last, Function.update_of_ne hne, Fin.snoc_last]
          · by_cases hk : k = 0
            · subst hk
              have h0 : (Fin.castSucc (0 : Fin (M + 1))) = 0 := rfl
              rw [Fin.snoc_castSucc, Function.update_self, h0, Function.update_self]
            · have hne : k.castSucc ≠ 0 :=
                fun heq ↦ hk (Fin.ext (by simpa [Fin.val_zero] using congrArg Fin.val heq))
              rw [Fin.snoc_castSucc, Function.update_of_ne hk, Function.update_of_ne hne,
                Fin.snoc_castSucc]
        rw [hfun]
        exact hperm (Fin.snoc v a₀)
      have hinj' : Injective (rightSlidingCode M f') := by
        have hcode_eq : rightSlidingCode M f' = rightSlidingCode (M + 1) f := by
          funext x i
          simp only [rightSlidingCode_apply, hf'_eq]
          rfl
        rwa [hcode_eq]
      obtain ⟨g, hg⟩ := rightSlidingCode_eq_oneBlock_aux hcard M f' hperm' hinj'
      refine ⟨g, fun w ↦ ?_⟩
      rw [hf'_eq w, hg (Fin.init w)]
      rfl

/-- **Hedlund's Binary One-Sided Permutive Rigidity Theorem (Right-Looking Form)**: over a
two-symbol discrete alphabet `A`, every injective right-looking sliding-block code
`rightSlidingCode M f` that is permutive at coordinate `0` depends only on coordinate `0`, and
therefore acts via a `1`-block bijection `g : A ≃ A`. -/
theorem rightSlidingCode_eq_oneBlock_of_injective_of_card_eq_two {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Fintype A] (hcard : Fintype.card A = 2) (M : ℕ)
    (f : (Fin (M + 1) → A) → A) (hperm : IsPermutiveAt f 0)
    (hinj : Injective (rightSlidingCode M f)) :
    ∃ g : A ≃ A, ∀ w : Fin (M + 1) → A, f w = g (w 0) :=
  rightSlidingCode_eq_oneBlock_aux hcard M f hperm hinj

/-- **Hedlund's Binary One-Sided Permutive Rigidity Theorem (Left-Looking Form)**: over a
two-symbol discrete alphabet `A`, every injective left-looking sliding-block code
`leftSlidingCode M f` that is permutive at coordinate `Fin.last M` depends only on coordinate
`Fin.last M`, and therefore acts via a `1`-block bijection `g : A ≃ A`. -/
theorem leftSlidingCode_eq_oneBlock_of_injective_of_card_eq_two {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Fintype A] (hcard : Fintype.card A = 2) (M : ℕ)
    (f : (Fin (M + 1) → A) → A) (hperm : IsPermutiveAt f (Fin.last M))
    (hinj : Injective (leftSlidingCode M f)) :
    ∃ g : A ≃ A, ∀ w : Fin (M + 1) → A, f w = g (w (Fin.last M)) := by
  let revSeq : (ℤ → A) ≃ (ℤ → A) :=
    { toFun := fun x k ↦ x (-k)
      invFun := fun x k ↦ x (-k)
      left_inv := fun x ↦ funext fun k ↦ by simp
      right_inv := fun x ↦ funext fun k ↦ by simp }
  let fRev : (Fin (M + 1) → A) → A := fun w ↦ f (w ∘ Fin.rev)
  have hpermRev : IsPermutiveAt fRev 0 := fun w ↦ by
    have hfun : (fun s : A ↦ fRev (Function.update w 0 s)) =
        fun s : A ↦ f (Function.update (w ∘ Fin.rev) (Fin.last M) s) := by
      funext s
      dsimp only [fRev]
      congr 1
      funext j
      by_cases hj : j = Fin.last M
      · subst hj; simp
      · have hjrev : j.rev ≠ 0 := fun h ↦ hj (by simpa using congrArg Fin.rev h)
        simp [hj, hjrev]
    rw [hfun]
    exact hperm (w ∘ Fin.rev)
  have hconj : ∀ (x : ℤ → A) (i : ℤ),
      leftSlidingCode M f (revSeq x) (-i) = rightSlidingCode M fRev x i := fun x i ↦ by
    simp only [leftSlidingCode_apply, rightSlidingCode_apply, revSeq, Equiv.coe_fn_mk, fRev]
    congr 1
    funext j
    have hidx : -(-i - (M : ℤ) + ((j.val : ℤ))) = i + ((j.rev.val : ℤ)) := by
      simp only [Fin.val_rev]
      omega
    exact congrArg x hidx
  have hinjRev : Injective (rightSlidingCode M fRev) := fun x₁ x₂ h ↦ by
    apply revSeq.injective
    apply hinj
    funext k
    have hk := congrFun h (-k)
    rw [← hconj x₁ (-k), ← hconj x₂ (-k), neg_neg] at hk
    exact hk
  obtain ⟨g, hg⟩ := rightSlidingCode_eq_oneBlock_of_injective_of_card_eq_two
    hcard M fRev hpermRev hinjRev
  refine ⟨g, fun w ↦ ?_⟩
  have hw : w = (w ∘ Fin.rev) ∘ Fin.rev := by
    funext j
    simp
  conv_lhs => rw [hw]
  have h0 := hg (w ∘ Fin.rev)
  simpa only [fRev, Function.comp_apply, Fin.rev_zero] using h0

end PermutiveAndRigidity

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Coordinatewise Boolean negation `bitFlipAut : FullShiftAut Bool ℤ`, a nontrivial involution
in the full-shift automorphism group over a `2`-symbol alphabet. -/
noncomputable def bitFlipAut : FullShiftAut Bool ℤ :=
  FullShiftAut.ofContinuousBijective (fun x k ↦ !(x k))
    (continuous_pi fun k ↦ continuous_of_discreteTopology.comp (continuous_apply k))
    (fun _ _ ↦ funext fun _ ↦ rfl)
    ⟨fun x₁ x₂ h ↦ funext fun k ↦ by
        have hk := congrFun h k
        cases hx₁ : x₁ k <;> cases hx₂ : x₂ k <;> simp_all,
      fun y ↦ ⟨fun k ↦ !(y k), funext fun k ↦ Bool.not_not (y k)⟩⟩

@[simp, grind =]
theorem coe_bitFlipAut_apply (x : ℤ → Bool) (k : ℤ) :
    bitFlipAut.val x k = !(x k) := rfl

theorem bitFlipAut_ne_one_and_sq_eq_one : bitFlipAut ≠ 1 ∧ bitFlipAut ^ 2 = 1 := by
  refine ⟨fun h ↦ ?_, FullShiftAut.ext fun x ↦ funext fun k ↦ ?_⟩
  · have h0 := congrArg (fun e : FullShiftAut Bool ℤ ↦ e.val (fun _ ↦ false) 0) h
    simp at h0
  · simp [pow_two]

/-- Right-looking two-sided binary XOR sliding-block code `i ↦ bne (x i) (x (i + 1))`. -/
def rightXorSlidingCode : (ℤ → Bool) → (ℤ → Bool) :=
  rightSlidingCode 1 (fun w ↦ bne (w 0) (w 1))

theorem rightXorSlidingCode_def :
    rightXorSlidingCode = rightSlidingCode 1 (fun w ↦ bne (w 0) (w 1)) := rfl

@[simp, grind =]
theorem rightXorSlidingCode_apply (x : ℤ → Bool) (i : ℤ) :
    rightXorSlidingCode x i = bne (x i) (x (i + 1)) := by
  simp only [rightXorSlidingCode, rightSlidingCode_apply, Fin.val_zero, Int.ofNat_zero,
    add_zero, Fin.val_one, Int.ofNat_one]

/-- `rightXorSlidingCode` is permutive at coordinate `0`, continuous, shift-commuting, and
surjective, yet **not** injective (showing injectivity cannot be dropped from Hedlund's
surjunctivity or permutive rigidity theorems). -/
theorem permutive_surjective_not_injective_rightXorSlidingCode :
    IsPermutiveAt (fun w : Fin 2 → Bool ↦ bne (w 0) (w 1)) 0 ∧
      Continuous rightXorSlidingCode ∧
      (∀ (g : ℤ) (x : ℤ → Bool),
        rightXorSlidingCode (shift g x) = shift g (rightXorSlidingCode x)) ∧
      Surjective rightXorSlidingCode ∧
      ¬ Injective rightXorSlidingCode := by
  refine ⟨fun w ↦ ⟨fun a b h ↦ ?_, fun y ↦ ⟨bne y (w 1), ?_⟩⟩,
    continuous_rightSlidingCode 1 _, rightSlidingCode_shift 1 _, fun y ↦ ?_, fun hinj ↦ ?_⟩
  · simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h
    cases a <;> cases b <;> cases w 1 <;> simp_all
  · simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    cases y <;> cases w 1 <;> rfl
  · let xR : ℕ → Bool := Nat.rec false fun n acc ↦ bne acc (y (n : ℤ))
    let xL : ℕ → Bool := Nat.rec (y (-1)) fun n acc ↦ bne (y (-(n : ℤ) - 2)) acc
    refine ⟨joinHalves xL xR, funext fun i ↦ ?_⟩
    cases i with
    | ofNat n =>
      have hn1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
      simp only [Int.ofNat_eq_natCast, rightXorSlidingCode_apply, hn1, joinHalves_natCast]
      change bne (xR n) (bne (xR n) (y (n : ℤ))) = y (n : ℤ)
      cases xR n <;> cases y (n : ℤ) <;> rfl
    | negSucc n =>
      simp only [rightXorSlidingCode_apply, joinHalves_negSucc]
      cases n with
      | zero =>
        change bne (xL 0) (joinHalves xL xR 0) = y (-1)
        rw [joinHalves_zero]
        change bne (y (-1)) false = y (-1)
        cases y (-1) <;> rfl
      | succ n =>
        have hsucc : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
        rw [hsucc, joinHalves_negSucc]
        have hidx : -(n : ℤ) - 2 = Int.negSucc (n + 1) := by omega
        change bne (bne (y (-(n : ℤ) - 2)) (xL n)) (xL n) = y (Int.negSucc (n + 1))
        rw [hidx]
        cases y (Int.negSucc (n + 1)) <;> cases xL n <;> rfl
  · have heq : rightXorSlidingCode (fun _ ↦ false) = rightXorSlidingCode (fun _ ↦ true) :=
      funext fun _ ↦ rfl
    exact Bool.false_ne_true (congrFun (hinj heq) 0)

/-- On the `4`-symbol alphabet `ZMod 4`, the `2`-block rule `w ↦ w 0 + 2 * w 1` is permutive at
`0` and induces an involutive (hence bijective) one-sided sliding-block code that is **not** a
`1`-block code, witnessing sharpness of `Fintype.card A = 2` in Hedlund's rigidity theorem. -/
def zmod4RightRule (w : Fin 2 → ZMod 4) : ZMod 4 := w 0 + 2 * w 1

theorem zmod4RightRule_def (w : Fin 2 → ZMod 4) : zmod4RightRule w = w 0 + 2 * w 1 := rfl

@[simp, grind =]
theorem zmod4RightRule_apply (w : Fin 2 → ZMod 4) : zmod4RightRule w = w 0 + 2 * w 1 := rfl

theorem permutive_involutive_not_oneBlock_zmod4RightRule :
    IsPermutiveAt zmod4RightRule 0 ∧
      (∀ x : ℤ → ZMod 4, rightSlidingCode 1 zmod4RightRule (rightSlidingCode 1 zmod4RightRule x) =
        x) ∧
      Bijective (rightSlidingCode 1 zmod4RightRule) ∧
      ¬ ∃ g : ZMod 4 → ZMod 4, ∀ w : Fin 2 → ZMod 4, zmod4RightRule w = g (w 0) := by
  have hinv : ∀ x : ℤ → ZMod 4,
      rightSlidingCode 1 zmod4RightRule (rightSlidingCode 1 zmod4RightRule x) = x := fun x ↦ by
    funext i
    simp only [rightSlidingCode_apply, zmod4RightRule_apply, Fin.val_zero, Int.ofNat_zero,
      add_zero, Fin.val_one, Int.ofNat_one]
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    calc (x i + 2 * x (i + 1)) + 2 * (x (i + 1) + 2 * x (i + 1 + 1))
        = x i + (2 + 2) * x (i + 1) + (2 * 2) * x (i + 1 + 1) := by ring
      _ = x i := by
          rw [show (2 : ZMod 4) + 2 = 0 by decide, h4]
          ring
  refine ⟨fun w ↦ ⟨fun a b h ↦ ?_, fun y ↦ ⟨y - 2 * w 1, ?_⟩⟩, hinv,
    ⟨fun x₁ x₂ h ↦ by rw [← hinv x₁, ← hinv x₂, h],
      fun y ↦ ⟨rightSlidingCode 1 zmod4RightRule y, hinv y⟩⟩, ?_⟩
  · simp only [zmod4RightRule_apply, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h
    exact add_right_cancel h
  · simp only [zmod4RightRule_apply, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  · rintro ⟨g, hg⟩
    have h0 := hg (fun _ ↦ 0)
    have h1 := hg (fun j ↦ if j = 0 then 0 else 1)
    have hcmp : zmod4RightRule (fun _ ↦ 0) = zmod4RightRule (fun j ↦ if j = 0 then 0 else 1) :=
      h0.trans h1.symm
    revert hcmp
    decide

/-- On the infinite discrete alphabet `ℕ`, the pointwise successor `x ↦ (k ↦ x k + 1)` is
continuous, shift-commuting, and injective, yet **not** surjective, witnessing sharpness of
`[Finite A]` in Hedlund's surjunctivity theorem. -/
def succNatShiftMap (x : ℤ → ℕ) (k : ℤ) : ℕ := x k + 1

theorem succNatShiftMap_def (x : ℤ → ℕ) : succNatShiftMap x = fun k ↦ x k + 1 := rfl

@[simp, grind =]
theorem succNatShiftMap_apply (x : ℤ → ℕ) (k : ℤ) : succNatShiftMap x k = x k + 1 := rfl

theorem continuous_shift_injective_not_surjective_succNatShiftMap :
    Continuous succNatShiftMap ∧
      (∀ (g : ℤ) (x : ℤ → ℕ), succNatShiftMap (shift g x) = shift g (succNatShiftMap x)) ∧
      Injective succNatShiftMap ∧
      ¬ Surjective succNatShiftMap := by
  refine ⟨continuous_pi fun k ↦ continuous_of_discreteTopology.comp (continuous_apply k),
    fun _ _ ↦ rfl, fun x₁ x₂ h ↦ funext fun k ↦ Nat.succ.inj (congrFun h k), fun hsurj ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj (fun _ ↦ 0)
  have h0 := congrFun hx 0
  simp at h0

end Witnesses

end SymbolicDynamics.FullShift

