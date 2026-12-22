module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Generalized Twisted Conjugacy, Reidemeister Numbers, and Exact-Sequence Bounds

For a subgroup `H ≤ G` and a group homomorphism `φ : H →* G`, generalized `φ`-twisted conjugacy on
`G` identifies `α, β : G` whenever `α = (γ : G) * β * φ γ⁻¹` for some `γ : H`, with Reidemeister
number `Group.reidemeisterNumber φ : ℕ∞` equal to the cardinality of the quotient
`Group.TwistedConj.Quotient φ`.

This module establishes:
1. **Generalized twisted conjugacy & extended absolute value**: `Group.TwistedConj.Rel`,
   `AddGroup.TwistedConj.Rel`, `Group.reidemeisterNumber`, `AddGroup.reidemeisterNumber`,
   transport across group/additive equivalences, abelian coset-quotient identification
   `AddGroup.reidemeisterNumber_eq_card_quotient_range`, and the extended real absolute value
   `Group.ennrealAbsInf` sending `0 ↦ ⊤` and `a ≠ 0 ↦ ENNReal.ofReal |a|`.
2. **Gonçalves–Wong exact-sequence diagram lemmas**: for a normal subgroup `A₂ ◁ B₂` and a
   subgroup `B₁ ≤ B₂` with `φ : B₁ →* B₂` mapping `B₁ ⊓ A₂` into `A₂`, quotient monotonicity
   `reidemeisterNumber_le_of_quotient`, kernel-fixed-point bound
   `reidemeisterNumber_le_mul_fixedPoints_of_ker` (hence infinitude propagation when
   `Fix(quotientInducedHom)` is finite), central submultiplicativity
   `reidemeisterNumber_le_mul_of_le_center`, and exact central multiplicativity under trivial fiber
   stabilizers `reidemeisterNumber_eq_mul_of_le_center_of_trivial_stab`.
3. **Explicit examples**: Reidemeister number computations on `ℤ` (for `H = (d * m)ℤ` and
   division by `m`) and on the discrete Heisenberg group `TauCeti.HeisenbergGroup ℤ` (showing
   infinite Reidemeister number via Gonçalves–Wong Lemma (2) when the central subgroup is fixed
   pointwise and the abelianization automorphism has finite fixed-point set).

## Main declarations

- `Group.TwistedConj.Rel`, `AddGroup.TwistedConj.Rel`, `Group.TwistedConj.setoid`,
  `Group.TwistedConj.Quotient`, `Group.reidemeisterNumber`, `AddGroup.reidemeisterNumber`,
  `Group.one_le_reidemeisterNumber`, `Group.reidemeisterNumber_congr_mulEquiv`,
  `Group.reidemeisterNumber_congr_eq_top`, `Group.reidemeisterNumber_congr_multiplicative`,
  `AddGroup.TwistedConj.quotientEquivQuotientRange`,
  `AddGroup.reidemeisterNumber_eq_card_quotient_range`, `Group.ennrealAbsInf`.
- `Group.kerRestrictedHom`, `Group.quotientInducedHom`, `Group.reidemeisterNumber_le_of_quotient`,
  `Group.reidemeisterNumber_eq_top_of_quotient`,
  `Group.reidemeisterNumber_le_mul_fixedPoints_of_ker`,
  `Group.reidemeisterNumber_eq_top_of_ker_of_finite_fixedPoints`,
  `Group.reidemeisterNumber_le_mul_of_le_center`,
  `Group.reidemeisterNumber_eq_mul_of_le_center_of_trivial_stab`.
- `Group.reidemeisterNumber_int_zmultiples_div`,
  `Group.heisenberg_central_extension_reidemeisterNumber_eq_top`.

## References

* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Subgroup ENNReal

/-! ### 1. Generalized Twisted Conjugacy, Reidemeister Number, and `ennrealAbsInf` -/

namespace Group

section TwistedConjugacy

/-- **Generalized twisted conjugacy relation** on a group `G` for a homomorphism `φ : H →* G`
from a subgroup `H ≤ G`: `α` is twisted-conjugate to `β` if `∃ γ : H, α = (γ : G) * β * φ γ⁻¹`. -/
@[to_additive
/-- **Generalized twisted conjugacy relation** on an additive group `G` for a homomorphism
`φ : H →+ G` from an additive subgroup `H ≤ G`: `α` is twisted-conjugate to `β` if
`∃ γ : H, α = (γ : G) + β + φ (-γ)`. -/]
def TwistedConj.Rel {G : Type*} [Group G] {H : Subgroup G} (φ : H →* G) (α β : G) : Prop :=
  ∃ γ : H, α = (γ : G) * β * φ γ⁻¹

/-- Definitional unfolding of `Group.TwistedConj.Rel`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.TwistedConj.Rel`. -/]
theorem TwistedConj.rel_def {G : Type*} [Group G] {H : Subgroup G} (φ : H →* G) (α β : G) :
    TwistedConj.Rel φ α β = ∃ γ : H, α = (γ : G) * β * φ γ⁻¹ := rfl

/-- Characterization of `Group.TwistedConj.Rel`. -/
@[to_additive /-- Characterization of `AddGroup.TwistedConj.Rel`. -/]
theorem TwistedConj.rel_iff {G : Type*} [Group G] {H : Subgroup G} (φ : H →* G) (α β : G) :
    TwistedConj.Rel φ α β ↔ ∃ γ : H, α = (γ : G) * β * φ γ⁻¹ := Iff.rfl

/-- `Group.TwistedConj.Rel φ` is reflexive. -/
@[to_additive /-- `AddGroup.TwistedConj.Rel φ` is reflexive. -/]
theorem TwistedConj.rel_refl {G : Type*} [Group G] {H : Subgroup G} (φ : H →* G) (α : G) :
    TwistedConj.Rel φ α α := ⟨1, by simp⟩

/-- `Group.TwistedConj.Rel φ` is symmetric. -/
@[to_additive /-- `AddGroup.TwistedConj.Rel φ` is symmetric. -/]
theorem TwistedConj.rel_symm {G : Type*} [Group G] {H : Subgroup G} {φ : H →* G} {α β : G}
    (h : TwistedConj.Rel φ α β) : TwistedConj.Rel φ β α := by
  obtain ⟨γ, rfl⟩ := h; refine ⟨γ⁻¹, ?_⟩
  simp only [Subgroup.coe_inv, inv_inv, mul_assoc]
  rw [← map_mul, inv_mul_cancel, map_one, mul_one, inv_mul_cancel_left]

/-- `Group.TwistedConj.Rel φ` is transitive. -/
@[to_additive /-- `AddGroup.TwistedConj.Rel φ` is transitive. -/]
theorem TwistedConj.rel_trans {G : Type*} [Group G] {H : Subgroup G} {φ : H →* G} {α β δ : G}
    (h₁ : TwistedConj.Rel φ α β) (h₂ : TwistedConj.Rel φ β δ) : TwistedConj.Rel φ α δ := by
  obtain ⟨γ₁, rfl⟩ := h₁; obtain ⟨γ₂, rfl⟩ := h₂
  exact ⟨γ₁ * γ₂, by simp only [Subgroup.coe_mul, mul_inv_rev, map_mul, mul_assoc]⟩

/-- `Group.TwistedConj.Rel φ` is an equivalence relation on `G`. -/
@[to_additive /-- `AddGroup.TwistedConj.Rel φ` is an equivalence relation on `G`. -/]
theorem TwistedConj.equivalence {G : Type*} [Group G] {H : Subgroup G} (φ : H →* G) :
    Equivalence (TwistedConj.Rel φ) :=
  ⟨TwistedConj.rel_refl φ, TwistedConj.rel_symm, TwistedConj.rel_trans⟩

/-- The `Setoid G` of `φ`-twisted conjugacy classes on `G`. -/
@[to_additive /-- The `Setoid G` of `φ`-twisted conjugacy classes on `G`. -/]
def TwistedConj.setoid {G : Type*} [Group G] {H : Subgroup G} (φ : H →* G) : Setoid G where
  r := TwistedConj.Rel φ
  iseqv := TwistedConj.equivalence φ

/-- The quotient `TwistedConj.Quotient φ` of `φ`-twisted conjugacy classes in `G`. -/
@[to_additive /-- The quotient `AddGroup.TwistedConj.Quotient φ` of `φ`-twisted conjugacy
classes in `G`. -/]
abbrev TwistedConj.Quotient {G : Type*} [Group G] {H : Subgroup G} (φ : H →* G) :=
  _root_.Quotient (TwistedConj.setoid φ)

/-- The **Reidemeister number** `R(φ) ∈ ℕ∞` of `φ : H →* G`. -/
@[to_additive /-- The **Reidemeister number** `R(φ) ∈ ℕ∞` of `φ : H →+ G`. -/]
noncomputable def reidemeisterNumber {G : Type*} [Group G] {H : Subgroup G} (φ : H →* G) : ℕ∞ :=
  ENat.card (TwistedConj.Quotient φ)

/-- Definitional unfolding of `Group.reidemeisterNumber`. -/
@[to_additive /-- Definitional unfolding of `AddGroup.reidemeisterNumber`. -/]
theorem reidemeisterNumber_def {G : Type*} [Group G] {H : Subgroup G} (φ : H →* G) :
    reidemeisterNumber φ = ENat.card (TwistedConj.Quotient φ) := rfl

@[to_additive]
instance instNonemptyTwistedConjQuotient {G : Type*} [Group G] {H : Subgroup G} (φ : H →* G) :
    Nonempty (TwistedConj.Quotient φ) := ⟨Quotient.mk (TwistedConj.setoid φ) 1⟩

/-- Every generalized Reidemeister number is nonzero. -/
@[to_additive (attr := simp) /-- Every additive generalized Reidemeister number is nonzero. -/]
theorem reidemeisterNumber_ne_zero {G : Type*} [Group G] {H : Subgroup G} (φ : H →* G) :
    reidemeisterNumber φ ≠ 0 := ENat.card_ne_zero

/-- Every generalized Reidemeister number satisfies `1 ≤ reidemeisterNumber φ`. -/
@[to_additive /-- Every additive generalized Reidemeister number satisfies
`1 ≤ AddGroup.reidemeisterNumber φ`. -/]
theorem one_le_reidemeisterNumber {G : Type*} [Group G] {H : Subgroup G} (φ : H →* G) :
    1 ≤ reidemeisterNumber φ := (ENat.one_le_card_iff_nonempty _).mpr inferInstance

/-- Compatible equivalences on the ambient group and subgroup preserve `reidemeisterNumber`. -/
@[to_additive /-- Compatible additive equivalences preserve `AddGroup.reidemeisterNumber`. -/]
theorem reidemeisterNumber_congr_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} {φ₁ : H₁ →* G₁} {φ₂ : H₂ →* G₂}
    (e : G₁ ≃* G₂) (eH : H₁ ≃* H₂) (heH : ∀ h : H₁, (eH h : G₂) = e (h : G₁))
    (hφ : ∀ h : H₁, φ₂ (eH h) = e (φ₁ h)) :
    reidemeisterNumber φ₁ = reidemeisterNumber φ₂ := by
  have hrel : ∀ α β : G₁, TwistedConj.Rel φ₁ α β ↔ TwistedConj.Rel φ₂ (e α) (e β) := fun α β ↦ by
    refine ⟨fun ⟨γ, h⟩ ↦ ⟨eH γ, ?_⟩, fun ⟨γ, hγ⟩ ↦ ⟨eH.symm γ, e.injective ?_⟩⟩
    · rw [h, e.map_mul, e.map_mul, heH, ← eH.map_inv, ← hφ]
    · have heH_s : (eH.symm γ : G₁) = e.symm (γ : G₂) :=
        e.injective (by rw [← heH, eH.apply_symm_apply, e.apply_symm_apply])
      have hφ_s : e (φ₁ (eH.symm γ)⁻¹) = φ₂ γ⁻¹ := by
        rw [map_inv, e.map_inv, ← hφ, eH.apply_symm_apply, map_inv]
      rw [e.map_mul, e.map_mul, heH_s, e.apply_symm_apply, hφ_s]; exact hγ
  exact ENat.card_congr
    { toFun := Quotient.lift (s := TwistedConj.setoid φ₁)
        (fun α ↦ Quotient.mk (TwistedConj.setoid φ₂) (e α))
        fun _ _ h ↦ Quotient.sound ((hrel _ _).mp h)
      invFun := Quotient.lift (s := TwistedConj.setoid φ₂)
        (fun β ↦ Quotient.mk (TwistedConj.setoid φ₁) (e.symm β))
        fun β₁ β₂ h ↦ by
          have hr := (hrel (e.symm β₁) (e.symm β₂)).mpr
          rw [e.apply_symm_apply, e.apply_symm_apply] at hr
          exact Quotient.sound (hr h)
      left_inv := fun q ↦ Quotient.inductionOn q fun α ↦ by
        change Quotient.mk (TwistedConj.setoid φ₁) (e.symm (e α)) = _; simp
      right_inv := fun q ↦ Quotient.inductionOn q fun β ↦ by
        change Quotient.mk (TwistedConj.setoid φ₂) (e (e.symm β)) = _; simp }

/-- Standard twisted conjugacy via `ψ : G →* G` (`H = ⊤`) expressed directly in `G`. -/
@[to_additive /-- Standard additive twisted conjugacy via `ψ : G →+ G` (`H = ⊤`). -/]
theorem TwistedConj.rel_comp_topSubtype_iff {G : Type*} [Group G] (ψ : G →* G) (α β : G) :
    TwistedConj.Rel (ψ.comp (⊤ : Subgroup G).subtype) α β ↔ ∃ γ : G, α = γ * β * ψ γ⁻¹ :=
  ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ.val, hγ⟩, fun ⟨γ, hγ⟩ ↦ ⟨⟨γ, Subgroup.mem_top γ⟩, hγ⟩⟩

/-- When `H = ⊤`, `reidemeisterNumber` agrees with standard twisted conjugacy for `ψ : G →* G`. -/
@[to_additive /-- When `H = ⊤`, `AddGroup.reidemeisterNumber` agrees with standard twisted
conjugacy for `ψ : G →+ G`. -/]
theorem reidemeisterNumber_congr_eq_top {G : Type*} [Group G] {H : Subgroup G} (hH : H = ⊤)
    (φ : H →* G) (ψ : G →* G) (hψ : ∀ g : G, φ ⟨g, hH ▸ Subgroup.mem_top g⟩ = ψ g) :
    reidemeisterNumber φ = reidemeisterNumber (ψ.comp (⊤ : Subgroup G).subtype) :=
  reidemeisterNumber_congr_mulEquiv (MulEquiv.refl G) (MulEquiv.subgroupCongr hH)
    (fun _ ↦ rfl) fun h ↦ by change ψ h.val = φ h; rw [← hψ h.val]

/-- Transporting `Group.reidemeisterNumber` to `AddGroup.reidemeisterNumber` along
`e : G ≃* Multiplicative A`. -/
theorem reidemeisterNumber_congr_multiplicative {G A : Type*} [Group G] [AddGroup A]
    {H : Subgroup G} {L : AddSubgroup A} {φ : H →* G} {ψ : L →+ A}
    (e : G ≃* Multiplicative A) (eH : H ≃* Multiplicative L)
    (heH : ∀ h : H, (eH h).toAdd.val = (e h.val).toAdd)
    (hφ : ∀ h : H, (e (φ h)).toAdd = ψ (eH h).toAdd) :
    reidemeisterNumber φ = AddGroup.reidemeisterNumber ψ := by
  have hrel : ∀ α β : G, TwistedConj.Rel φ α β ↔
      AddGroup.TwistedConj.Rel ψ (e α).toAdd (e β).toAdd := fun α β ↦ by
    refine ⟨fun ⟨γ, h⟩ ↦ ⟨(eH γ).toAdd, ?_⟩, fun ⟨γ, hγ⟩ ↦ ⟨eH.symm (.ofAdd γ), e.injective ?_⟩⟩
    · have hinv : (e (φ γ⁻¹)).toAdd = ψ (-(eH γ).toAdd) := by
        simpa [map_inv, toAdd_inv] using hφ γ⁻¹
      rw [h, e.map_mul, e.map_mul, toAdd_mul, toAdd_mul, ← heH γ, hinv]
    · have hcoe : (e (eH.symm (.ofAdd γ) : G)).toAdd = (γ : A) := by
        simpa using (heH (eH.symm (.ofAdd γ))).symm
      have hmap : (e (φ (eH.symm (.ofAdd γ))⁻¹)).toAdd = ψ (-γ) := by
        simpa [map_inv] using hφ (eH.symm (.ofAdd γ))⁻¹
      apply Multiplicative.toAdd.injective
      change (e α).toAdd = (e ((eH.symm (.ofAdd γ) : G) * β * φ (eH.symm (.ofAdd γ))⁻¹)).toAdd
      rw [e.map_mul, e.map_mul, toAdd_mul, toAdd_mul, hcoe, hmap]; exact hγ
  exact ENat.card_congr
    { toFun := Quotient.lift (s := TwistedConj.setoid φ)
        (fun α ↦ Quotient.mk (AddGroup.TwistedConj.setoid ψ) (e α).toAdd)
        fun _ _ h ↦ Quotient.sound ((hrel _ _).mp h)
      invFun := Quotient.lift (s := AddGroup.TwistedConj.setoid ψ)
        (fun a ↦ Quotient.mk (TwistedConj.setoid φ) (e.symm (.ofAdd a)))
        fun a₁ a₂ h ↦ by
          have hr := (hrel (e.symm (.ofAdd a₁)) (e.symm (.ofAdd a₂))).mpr
          simp only [e.apply_symm_apply, toAdd_ofAdd] at hr
          exact Quotient.sound (hr h)
      left_inv := fun q ↦ Quotient.inductionOn q fun α ↦ by
        change Quotient.mk (TwistedConj.setoid φ) (e.symm (.ofAdd (e α).toAdd)) = _; simp
      right_inv := fun q ↦ Quotient.inductionOn q fun a ↦ by
        change Quotient.mk (AddGroup.TwistedConj.setoid ψ) (e (e.symm (.ofAdd a))).toAdd = _; simp }

end TwistedConjugacy

end Group

namespace AddGroup

section AddCommQuotient

/-- In an additive commutative group `A`, `φ`-twisted conjugacy classes for `φ : L →+ A` identify
canonically with cosets of `A ⧸ (L.subtype - φ).range`. -/
def TwistedConj.quotientEquivQuotientRange {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (φ : L →+ A) :
    AddGroup.TwistedConj.Quotient φ ≃ A ⧸ (L.subtype - φ).range := by
  have hiff : ∀ a b : A, AddGroup.TwistedConj.Rel φ a b ↔ a - b ∈ (L.subtype - φ).range :=
    fun a b ↦ ⟨fun ⟨γ, h⟩ ↦ ⟨γ, by change (γ : A) - φ γ = a - b; rw [h, map_neg]; abel⟩,
      fun ⟨γ, hγ⟩ ↦ ⟨γ, by
        have h1 : (γ : A) - φ γ = a - b := hγ
        rw [map_neg]; abel_nf; rw [← sub_eq_iff_eq_add.mpr (eq_add_of_sub_eq' h1.symm)]; abel⟩⟩
  exact
    { toFun := Quotient.lift (s := AddGroup.TwistedConj.setoid φ)
        (fun a ↦ QuotientAddGroup.mk' (L.subtype - φ).range a) fun a b h ↦ by
          change (a : A ⧸ (L.subtype - φ).range) = b
          rw [QuotientAddGroup.eq, neg_add_eq_sub]
          exact (hiff b a).mp (AddGroup.TwistedConj.rel_symm h)
      invFun := Quotient.lift (s := QuotientAddGroup.leftRel (L.subtype - φ).range)
        (fun a ↦ Quotient.mk (AddGroup.TwistedConj.setoid φ) a)
        fun a b h ↦ Quotient.sound <| by
          have h' : -a + b ∈ (L.subtype - φ).range := QuotientAddGroup.leftRel_apply.mp h
          rw [neg_add_eq_sub] at h'
          exact AddGroup.TwistedConj.rel_symm ((hiff b a).mpr h')
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ QuotientAddGroup.induction_on q fun _ ↦ rfl }

/-- In an additive commutative group `A`, `AddGroup.reidemeisterNumber φ` equals the cardinality of
`A ⧸ (L.subtype - φ).range`. -/
theorem reidemeisterNumber_eq_card_quotient_range {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (φ : L →+ A) :
    AddGroup.reidemeisterNumber φ = ENat.card (A ⧸ (L.subtype - φ).range) :=
  ENat.card_congr (AddGroup.TwistedConj.quotientEquivQuotientRange φ)

end AddCommQuotient

end AddGroup

namespace Group

section ENNRealAbsInf

/-- Extended absolute value on `ℝ`: sends `0` to `⊤` and nonzero `a : ℝ` to `ENNReal.ofReal |a|`. -/
noncomputable def ennrealAbsInf (a : ℝ) : ℝ≥0∞ :=
  if a = 0 then ⊤ else ENNReal.ofReal |a|

/-- Definitional unfolding of `Group.ennrealAbsInf`. -/
theorem ennrealAbsInf_def (a : ℝ) :
    ennrealAbsInf a = if a = 0 then ⊤ else ENNReal.ofReal |a| := rfl

@[simp, grind =] theorem ennrealAbsInf_zero : ennrealAbsInf 0 = ⊤ := by simp [ennrealAbsInf]

/-- Evaluation of `Group.ennrealAbsInf` on a nonzero real number. -/
theorem ennrealAbsInf_of_ne_zero {a : ℝ} (ha : a ≠ 0) : ennrealAbsInf a = ENNReal.ofReal |a| := by
  simp [ennrealAbsInf, ha]

@[simp, grind =] theorem ennrealAbsInf_eq_top_iff {a : ℝ} : ennrealAbsInf a = ⊤ ↔ a = 0 := by
  by_cases ha : a = 0 <;> simp [ennrealAbsInf_of_ne_zero, ha]

@[simp] theorem ennrealAbsInf_one : ennrealAbsInf 1 = 1 := by
  simp [ennrealAbsInf_of_ne_zero one_ne_zero]

@[simp] theorem ennrealAbsInf_neg (a : ℝ) : ennrealAbsInf (-a) = ennrealAbsInf a := by
  by_cases ha : a = 0 <;> simp [ennrealAbsInf_of_ne_zero, ha]

@[simp] theorem ennrealAbsInf_ne_zero (a : ℝ) : ennrealAbsInf a ≠ 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [ennrealAbsInf_of_ne_zero ha]; exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr ha)).ne'

/-- Multiplicativity of `Group.ennrealAbsInf` over `ℝ` (including `0 * b = 0 ↦ ⊤ * _ = ⊤`). -/
theorem ennrealAbsInf_mul (a b : ℝ) :
    ennrealAbsInf (a * b) = ennrealAbsInf a * ennrealAbsInf b := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, ennrealAbsInf_zero]
    exact (WithTop.top_mul (ennrealAbsInf_ne_zero b)).symm
  · by_cases hb : b = 0
    · rw [hb, mul_zero, ennrealAbsInf_zero]
      exact (WithTop.mul_top (ennrealAbsInf_ne_zero a)).symm
    · rw [ennrealAbsInf_of_ne_zero (mul_ne_zero ha hb), ennrealAbsInf_of_ne_zero ha,
        ennrealAbsInf_of_ne_zero hb, abs_mul, ENNReal.ofReal_mul (abs_nonneg a)]

/-- Finite-product multiplicativity of `Group.ennrealAbsInf`. -/
theorem ennrealAbsInf_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ennrealAbsInf (∏ i ∈ s, f i) = ∏ i ∈ s, ennrealAbsInf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, ennrealAbsInf_mul, ih]

/-- Evaluation of `Group.ennrealAbsInf` on an integer cast `(n : ℝ)`. -/
theorem ennrealAbsInf_intCast (n : ℤ) :
    ennrealAbsInf (n : ℝ) = if n = 0 then ⊤ else (n.natAbs : ℝ≥0∞) := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
      ennrealAbsInf_of_ne_zero (Int.cast_ne_zero.mpr hn),
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ENNReal.ofReal_natCast]

end ENNRealAbsInf

section FiberCardHelpers

private lemma enatCard_le_of_surjective {α β : Type*} {f : α → β} (hf : Function.Surjective f) :
    ENat.card β ≤ ENat.card α :=
  ENat.card_le_card_of_injective (Function.injective_surjInv hf)

private lemma enatCard_le_mul_of_fibers_le {α β : Type*} (f : α → β) (C : ℕ∞)
    (hf : ∀ b : β, ENat.card {a : α // f a = b} ≤ C) :
    ENat.card α ≤ C * ENat.card β := by
  classical
  rcases isEmpty_or_nonempty β with hE | hNE
  · have : IsEmpty α := ⟨fun a ↦ hE.false (f a)⟩
    simp [(ENat.card_eq_zero_iff_empty _).mpr this]
  · cases C with
    | top => rw [ENat.top_mul ENat.card_ne_zero]; exact le_top
    | coe c =>
      have hex : ∀ b : β, ∃ ιb : {a : α // f a = b} → Fin c, Function.Injective ιb := fun b ↦ by
        have hfin : Finite {a : α // f a = b} :=
          ENat.card_lt_top.mp ((hf b).trans_lt (ENat.natCast_lt_top c))
        let _ : Fintype {a : α // f a = b} := Fintype.ofFinite _
        have hcard : Fintype.card {a : α // f a = b} ≤ c := by
          have h' := hf b; rwa [ENat.card_eq_coe_fintype_card, Nat.cast_le] at h'
        let e := Fintype.equivFin {a : α // f a = b}
        refine ⟨fun x ↦ (e x).castLE hcard, fun x y hxy ↦ e.injective (Fin.ext ?_)⟩
        simpa using congrArg Fin.val hxy
      choose ιb hιb using hex
      have hcast : ∀ {b₁ b₂ : β} (hb : b₁ = b₂) {x : {a : α // f a = b₁}}
          {y : {a : α // f a = b₂}}, ιb b₁ x = ιb b₂ y → x.val = y.val := by
        rintro _ _ rfl x y h; exact congrArg Subtype.val (hιb _ h)
      refine (ENat.card_le_card_of_injective (f := fun a ↦ (f a, ιb (f a) ⟨a, rfl⟩))
        fun a₁ a₂ ha ↦ hcast (congrArg Prod.fst ha) (congrArg Prod.snd ha)).trans
          (by simp [ENat.card_prod, mul_comm])

private lemma enatCard_eq_mul_of_fibers_eq {α β : Type*} (f : α → β) (C : ℕ∞)
    (hf : ∀ b : β, ENat.card {a : α // f a = b} = C) :
    ENat.card α = C * ENat.card β := by
  classical
  rcases isEmpty_or_nonempty β with hE | ⟨⟨b₀⟩⟩
  · have : IsEmpty α := ⟨fun a ↦ hE.false (f a)⟩
    have hα : ENat.card α = 0 := (ENat.card_eq_zero_iff_empty _).mpr this
    have hβ : ENat.card β = 0 := (ENat.card_eq_zero_iff_empty _).mpr hE
    simp [hα, hβ]
  · cases C with
    | top =>
      have : Nonempty β := ⟨b₀⟩
      have : Infinite {a : α // f a = b₀} := ENat.card_eq_top.mp (hf b₀)
      have : Infinite α := Infinite.of_injective (Subtype.val : {a : α // f a = b₀} → α)
        Subtype.coe_injective
      rw [ENat.card_eq_top_of_infinite, ENat.top_mul ENat.card_ne_zero]
    | coe c =>
      have hfib_eq : ∀ b : β, Nonempty ({a : α // f a = b} ≃ Fin c) := fun b ↦ by
        have hfin : Finite {a : α // f a = b} :=
          ENat.card_lt_top.mp ((hf b).symm ▸ ENat.natCast_lt_top c)
        let _ : Fintype {a : α // f a = b} := Fintype.ofFinite _
        have hcard : Fintype.card {a : α // f a = b} = c := by
          have h' := hf b; rwa [ENat.card_eq_coe_fintype_card, Nat.cast_inj] at h'
        exact ⟨Fintype.equivFinOfCardEq hcard⟩
      let eb (b : β) : {a : α // f a = b} ≃ Fin c := Classical.choice (hfib_eq b)
      have hsub : ∀ {b' : β} (x : α) (hb : f x = b'), eb (f x) ⟨x, rfl⟩ = eb b' ⟨x, hb⟩ := by
        rintro _ x rfl; rfl
      have hright : ∀ (p : β × Fin c),
          (f ((eb p.1).symm p.2).val, eb (f ((eb p.1).symm p.2).val) ⟨_, rfl⟩) = p :=
            fun ⟨b, j⟩ ↦ by
        have hp : f ((eb b).symm j).val = b := ((eb b).symm j).property
        refine Prod.ext hp ?_
        rw [hsub ((eb b).symm j).val hp]
        exact (eb b).apply_symm_apply j
      let eα : α ≃ β × Fin c :=
        { toFun := fun a ↦ (f a, eb (f a) ⟨a, rfl⟩)
          invFun := fun p ↦ ((eb p.1).symm p.2).val
          left_inv := fun a ↦ by simp
          right_inv := hright }
      rw [ENat.card_congr eα, ENat.card_prod, mul_comm]; simp

end FiberCardHelpers

/-! ### 2. Gonçalves–Wong Diagram Lemmas -/

section GoncalvesWong

variable {B₂ : Type*} [Group B₂] {A₂ : Subgroup B₂} {B₁ : Subgroup B₂}
  (φ : B₁ →* B₂) (hφ : ∀ a : B₁, (a : B₂) ∈ A₂ → φ a ∈ A₂)

/-- The restricted homomorphism `B₁.subgroupOf A₂ →* A₂` induced by `φ : B₁ →* B₂` preserving
`A₂`. -/
def kerRestrictedHom : (B₁.subgroupOf A₂ : Subgroup ↥A₂) →* ↥A₂ where
  toFun a := ⟨φ ⟨a.val.val, a.property⟩, hφ ⟨a.val.val, a.property⟩ a.val.property⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' a b := Subtype.ext (map_mul φ ⟨a.val.val, a.property⟩ ⟨b.val.val, b.property⟩)

/-- Evaluation formula for `kerRestrictedHom`. -/
@[simp]
theorem kerRestrictedHom_apply (a : (B₁.subgroupOf A₂ : Subgroup ↥A₂)) :
    (kerRestrictedHom φ hφ a : B₂) = φ ⟨a.val.val, a.property⟩ := rfl

variable [A₂.Normal]

private lemma mk'_eq_one_iff {x : B₂} : QuotientGroup.mk' A₂ x = 1 ↔ x ∈ A₂ := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

/-- The quotient homomorphism `(B₁ ⊔ A₂).map (QuotientGroup.mk' A₂) →* B₂ ⧸ A₂` induced by
`φ : B₁ →* B₂` preserving `A₂`. -/
noncomputable def quotientInducedHom :
    ((B₁ ⊔ A₂).map (QuotientGroup.mk' A₂) : Subgroup (B₂ ⧸ A₂)) →* B₂ ⧸ A₂ :=
  let π : B₁ →* ↥((B₁ ⊔ A₂).map (QuotientGroup.mk' A₂)) :=
    ((QuotientGroup.mk' A₂).comp B₁.subtype).codRestrict _ fun b ↦
      Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left b.property)
  have hπ_surj : Function.Surjective π := by
    rintro ⟨q, x, hx, rfl⟩
    have hA₂_bot : A₂.map (QuotientGroup.mk' A₂) = ⊥ :=
      eq_bot_iff.mpr (by rintro _ ⟨a, ha, rfl⟩; exact mk'_eq_one_iff.mpr ha)
    have hmap : QuotientGroup.mk' A₂ x ∈ B₁.map (QuotientGroup.mk' A₂) := by
      have hq : QuotientGroup.mk' A₂ x ∈ (B₁ ⊔ A₂).map (QuotientGroup.mk' A₂) :=
        Subgroup.mem_map_of_mem _ hx
      rwa [Subgroup.map_sup, hA₂_bot, sup_bot_eq] at hq
    obtain ⟨b, hb, hbq⟩ := Subgroup.mem_map.mp hmap
    exact ⟨⟨b, hb⟩, Subtype.ext hbq⟩
  have hker : π.ker ≤ ((QuotientGroup.mk' A₂).comp φ).ker := fun b hb ↦ by
    rw [MonoidHom.mem_ker] at hb ⊢
    exact mk'_eq_one_iff.mpr (hφ b (mk'_eq_one_iff.mp (congrArg Subtype.val hb)))
  (QuotientGroup.lift π.ker ((QuotientGroup.mk' A₂).comp φ) hker).comp
    (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).symm.toMonoidHom

/-- Evaluating `quotientInducedHom` on `QuotientGroup.mk' A₂ b.1` (`b : B₁`) yields
`QuotientGroup.mk' A₂ (φ b)`. -/
theorem quotientInducedHom_mk (b : B₁) :
    quotientInducedHom φ hφ ⟨QuotientGroup.mk' A₂ b.val,
      Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left b.property)⟩ =
      QuotientGroup.mk' A₂ (φ b) := by
  dsimp [quotientInducedHom]
  let π : B₁ →* ↥((B₁ ⊔ A₂).map (QuotientGroup.mk' A₂)) :=
    ((QuotientGroup.mk' A₂).comp B₁.subtype).codRestrict _ fun x ↦
      Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left x.property)
  have hπ_surj : Function.Surjective π := by
    rintro ⟨q, x, hx, rfl⟩
    have hA₂_bot : A₂.map (QuotientGroup.mk' A₂) = ⊥ :=
      eq_bot_iff.mpr (by rintro _ ⟨a, ha, rfl⟩; exact mk'_eq_one_iff.mpr ha)
    have hmap : QuotientGroup.mk' A₂ x ∈ B₁.map (QuotientGroup.mk' A₂) := by
      have hq : QuotientGroup.mk' A₂ x ∈ (B₁ ⊔ A₂).map (QuotientGroup.mk' A₂) :=
        Subgroup.mem_map_of_mem _ hx
      rwa [Subgroup.map_sup, hA₂_bot, sup_bot_eq] at hq
    obtain ⟨c, hc, hcq⟩ := Subgroup.mem_map.mp hmap
    exact ⟨⟨c, hc⟩, Subtype.ext hcq⟩
  set e := QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
  have hsymm : e.symm (π b) = QuotientGroup.mk' π.ker b :=
    e.injective (by rw [e.apply_symm_apply]; rfl)
  change QuotientGroup.lift π.ker ((QuotientGroup.mk' A₂).comp φ) _ (e.symm (π b)) = _
  rw [hsymm]; rfl

private noncomputable def twistedConjProj :
    TwistedConj.Quotient φ → TwistedConj.Quotient (quotientInducedHom φ hφ) :=
  Quotient.lift (s := TwistedConj.setoid φ)
    (fun g ↦ Quotient.mk (TwistedConj.setoid (quotientInducedHom φ hφ))
      (QuotientGroup.mk' A₂ g)) fun α β ⟨γ, hγ⟩ ↦ Quotient.sound <| by
    let γbar : ↥((B₁ ⊔ A₂).map (QuotientGroup.mk' A₂)) :=
      ⟨QuotientGroup.mk' A₂ γ.val, Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left γ.property)⟩
    refine ⟨γbar, ?_⟩
    have hinv : quotientInducedHom φ hφ γbar⁻¹ = QuotientGroup.mk' A₂ (φ γ⁻¹) := by
      rw [map_inv, map_inv, quotientInducedHom_mk φ hφ γ, map_inv]
    change QuotientGroup.mk' A₂ α =
      γbar.val * QuotientGroup.mk' A₂ β * quotientInducedHom φ hφ γbar⁻¹
    rw [hinv, show γbar.val = QuotientGroup.mk' A₂ γ.val from rfl, ← map_mul, ← map_mul, ← hγ]

private lemma twistedConjProj_surjective : Function.Surjective (twistedConjProj φ hφ) := by
  intro q; refine Quotient.inductionOn q fun gbar ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A₂ gbar
  exact ⟨Quotient.mk (TwistedConj.setoid φ) g, rfl⟩

/-- **Gonçalves–Wong Lemma (1), inequality form**:
`reidemeisterNumber (quotientInducedHom φ hφ) ≤ reidemeisterNumber φ`. -/
theorem reidemeisterNumber_le_of_quotient :
    reidemeisterNumber (quotientInducedHom φ hφ) ≤ reidemeisterNumber φ :=
  enatCard_le_of_surjective (twistedConjProj_surjective φ hφ)

/-- **Gonçalves–Wong Lemma (1)**: if `reidemeisterNumber (quotientInducedHom φ hφ) = ⊤`, then
`reidemeisterNumber φ = ⊤`. -/
theorem reidemeisterNumber_eq_top_of_quotient
    (h : reidemeisterNumber (quotientInducedHom φ hφ) = ⊤) : reidemeisterNumber φ = ⊤ :=
  top_unique (h ▸ reidemeisterNumber_le_of_quotient φ hφ)

/-- **Gonçalves–Wong Lemma (2), quantitative bound**. -/
theorem reidemeisterNumber_le_mul_fixedPoints_of_ker :
    reidemeisterNumber (kerRestrictedHom φ hφ) ≤
      ENat.card {x : ↥((B₁ ⊔ A₂).map (QuotientGroup.mk' A₂)) //
        quotientInducedHom φ hφ x = x} * reidemeisterNumber φ := by
  let ιbar : TwistedConj.Quotient (kerRestrictedHom φ hφ) → TwistedConj.Quotient φ :=
    Quotient.lift (s := TwistedConj.setoid (kerRestrictedHom φ hφ))
      (fun a : A₂ ↦ Quotient.mk (TwistedConj.setoid φ) a.val) fun a₁ a₂ ⟨γ, hγ⟩ ↦
        Quotient.sound ⟨⟨γ.val.val, Subgroup.mem_subgroupOf.mp γ.property⟩,
          by simpa [kerRestrictedHom_apply] using congrArg Subtype.val hγ⟩
  refine enatCard_le_mul_of_fibers_le ιbar _ fun q ↦ ?_
  by_cases hne : Nonempty {c : TwistedConj.Quotient (kerRestrictedHom φ hφ) // ιbar c = q}
  · obtain ⟨c₀, hc₀⟩ := hne
    refine Quotient.inductionOn c₀ (fun a₀ hc₀ ↦ ?_) hc₀
    have hex : ∀ c : {c : TwistedConj.Quotient (kerRestrictedHom φ hφ) // ιbar c = q},
        ∃ x : {x : ↥((B₁ ⊔ A₂).map (QuotientGroup.mk' A₂)) // quotientInducedHom φ hφ x = x},
          ∃ a : A₂, c.val = Quotient.mk (TwistedConj.setoid (kerRestrictedHom φ hφ)) a ∧
            ∃ γ : B₁, a.val = γ.val * a₀.val * φ γ⁻¹ ∧
              x.val = ⟨QuotientGroup.mk' A₂ γ.val,
                Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left γ.property)⟩ := fun ⟨c, hc⟩ ↦
      Quotient.inductionOn c (fun a hc ↦ by
        obtain ⟨γ, hγ⟩ := Quotient.exact (hc.trans hc₀.symm)
        let γbar : ↥((B₁ ⊔ A₂).map (QuotientGroup.mk' A₂)) :=
          ⟨QuotientGroup.mk' A₂ γ.val, Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left γ.property)⟩
        have hfix : quotientInducedHom φ hφ γbar = γbar.val := by
          rw [quotientInducedHom_mk φ hφ γ]
          change QuotientGroup.mk' A₂ (φ γ) = QuotientGroup.mk' A₂ γ.val
          have hmk := congrArg (QuotientGroup.mk' A₂) hγ
          rw [map_mul, map_mul, mk'_eq_one_iff.mpr a.property,
            mk'_eq_one_iff.mpr a₀.property, mul_one, map_inv] at hmk
          exact (mul_inv_eq_one.mp hmk.symm).symm
        exact ⟨⟨γbar, hfix⟩, a, rfl, γ, hγ, rfl⟩) hc
    choose fx hfx using hex
    refine ENat.card_le_card_of_injective (f := fx) fun c₁ c₂ hfx_eq ↦ ?_
    obtain ⟨a₁, hc₁, γ₁, hγ₁, hx₁⟩ := hfx c₁; obtain ⟨a₂, hc₂, γ₂, hγ₂, hx₂⟩ := hfx c₂
    have hmk_eq : QuotientGroup.mk' A₂ (γ₁ : B₂) = QuotientGroup.mk' A₂ (γ₂ : B₂) := by
      have :=
        congrArg (fun p : {x : ↥((B₁ ⊔ A₂).map (QuotientGroup.mk' A₂)) // _} ↦ p.val.val) hfx_eq
      rwa [hx₁, hx₂] at this
    have hdiff : (γ₁ * γ₂⁻¹ : B₁).val ∈ A₂ := by
      rw [← mk'_eq_one_iff, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hmk_eq,
        mul_inv_cancel]
    have ha_rel : TwistedConj.Rel (kerRestrictedHom φ hφ) a₁ a₂ := by
      refine ⟨⟨⟨(γ₁ * γ₂⁻¹ : B₁).val, hdiff⟩, Subgroup.mem_subgroupOf.mpr (γ₁ * γ₂⁻¹).property⟩,
        Subtype.ext ?_⟩
      change a₁.val = (γ₁.val * γ₂.val⁻¹) * a₂.val * φ (γ₁ * γ₂⁻¹)⁻¹
      have h0 : a₀.val = γ₂.val⁻¹ * a₂.val * φ γ₂ := by
        rw [hγ₂]; simp only [mul_assoc]
        rw [← map_mul, inv_mul_cancel, map_one, mul_one, inv_mul_cancel_left]
      rw [hγ₁, h0, mul_inv_rev, inv_inv, map_mul, map_inv]; group
    exact Subtype.ext (hc₁.trans ((Quotient.sound ha_rel).trans hc₂.symm))
  · have : IsEmpty {c : TwistedConj.Quotient (kerRestrictedHom φ hφ) // ιbar c = q} :=
      not_nonempty_iff.mp hne
    simp [(ENat.card_eq_zero_iff_empty _).mpr this]

/-- **Gonçalves–Wong Lemma (2)**: if `Fix(quotientInducedHom φ hφ)` is finite and
`reidemeisterNumber (kerRestrictedHom φ hφ) = ⊤`, then `reidemeisterNumber φ = ⊤`. -/
theorem reidemeisterNumber_eq_top_of_ker_of_finite_fixedPoints
    (hfix : Finite {x : ↥((B₁ ⊔ A₂).map (QuotientGroup.mk' A₂)) //
      quotientInducedHom φ hφ x = x})
    (hker : reidemeisterNumber (kerRestrictedHom φ hφ) = ⊤) :
    reidemeisterNumber φ = ⊤ := by
  have hle := reidemeisterNumber_le_mul_fixedPoints_of_ker φ hφ
  rw [hker, top_le_iff] at hle
  by_contra hne
  exact (WithTop.mul_lt_top (ENat.card_lt_top.mpr hfix) (lt_top_iff_ne_top.mpr hne)).ne hle

omit [A₂.Normal] in
private lemma mul_comm_of_le_center (hA₂ : A₂ ≤ Subgroup.center B₂) (x y : ↥A₂) : x * y = y * x :=
  Subtype.ext (Subgroup.mem_center_iff.mp (hA₂ x.property) y.val).symm

omit [A₂.Normal] in
private lemma normal_of_le_center (hA₂ : A₂ ≤ Subgroup.center B₂) (S : Subgroup ↥A₂) : S.Normal :=
  have : IsMulCommutative ↥A₂ := ⟨⟨mul_comm_of_le_center hA₂⟩⟩
  inferInstance

private def centerFiberStab (A₂ : Subgroup B₂) [A₂.Normal] (φ : B₁ →* B₂) (g : B₂) :
    Subgroup B₁ where
  carrier := {γ : B₁ | QuotientGroup.mk' A₂ g =
    QuotientGroup.mk' A₂ γ.val * QuotientGroup.mk' A₂ g * (QuotientGroup.mk' A₂ (φ γ))⁻¹}
  one_mem' := by simp
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    change QuotientGroup.mk' A₂ g = _ at h₁ h₂ ⊢
    simp only [Subgroup.coe_mul, map_mul, mul_inv_rev]
    calc QuotientGroup.mk' A₂ g
        = QuotientGroup.mk' A₂ γ₁.val * QuotientGroup.mk' A₂ g *
            (QuotientGroup.mk' A₂ (φ γ₁))⁻¹ := h₁
      _ = QuotientGroup.mk' A₂ γ₁.val * (QuotientGroup.mk' A₂ γ₂.val * QuotientGroup.mk' A₂ g *
            (QuotientGroup.mk' A₂ (φ γ₂))⁻¹) * (QuotientGroup.mk' A₂ (φ γ₁))⁻¹ := by
          conv_lhs => rw [h₂]
      _ = _ := by group
  inv_mem' {γ} hγ := by
    change QuotientGroup.mk' A₂ g = _ at hγ ⊢
    simp only [Subgroup.coe_inv, map_inv, inv_inv]
    calc QuotientGroup.mk' A₂ g
        = (QuotientGroup.mk' A₂ γ.val)⁻¹ * (QuotientGroup.mk' A₂ γ.val * QuotientGroup.mk' A₂ g *
            (QuotientGroup.mk' A₂ (φ γ))⁻¹) * QuotientGroup.mk' A₂ (φ γ) := by group
      _ = (QuotientGroup.mk' A₂ γ.val)⁻¹ * QuotientGroup.mk' A₂ g *
            QuotientGroup.mk' A₂ (φ γ) := by rw [← hγ]

private lemma mem_A₂_of_centerFiberStab (A₂ : Subgroup B₂) [A₂.Normal] (φ : B₁ →* B₂) (g : B₂)
    {γ : B₁} (hγ : γ ∈ centerFiberStab A₂ φ g) :
    g⁻¹ * γ.val * g * (φ γ)⁻¹ ∈ A₂ := by
  rw [← QuotientGroup.eq_one_iff (N := A₂)]
  change QuotientGroup.mk' A₂ (g⁻¹ * γ.val * g * (φ γ)⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  change QuotientGroup.mk' A₂ g =
    QuotientGroup.mk' A₂ γ.val * QuotientGroup.mk' A₂ g * (QuotientGroup.mk' A₂ (φ γ))⁻¹ at hγ
  calc (QuotientGroup.mk' A₂ g)⁻¹ * QuotientGroup.mk' A₂ γ.val * QuotientGroup.mk' A₂ g *
        (QuotientGroup.mk' A₂ (φ γ))⁻¹
      = (QuotientGroup.mk' A₂ g)⁻¹ * (QuotientGroup.mk' A₂ γ.val * QuotientGroup.mk' A₂ g *
          (QuotientGroup.mk' A₂ (φ γ))⁻¹) := by group
    _ = (QuotientGroup.mk' A₂ g)⁻¹ * QuotientGroup.mk' A₂ g := by rw [← hγ]
    _ = 1 := inv_mul_cancel _

private def centerFiberStabHom (A₂ : Subgroup B₂) [A₂.Normal] (φ : B₁ →* B₂)
    (hA₂ : A₂ ≤ Subgroup.center B₂) (g : B₂) :
    centerFiberStab A₂ φ g →* ↥A₂ where
  toFun γ := ⟨g⁻¹ * γ.val.val * g * (φ γ.val)⁻¹, mem_A₂_of_centerFiberStab A₂ φ g γ.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' γ₁ γ₂ := by
    apply Subtype.ext
    have hcomm : (φ γ₁.val)⁻¹ * (g⁻¹ * γ₂.val.val * g * (φ γ₂.val)⁻¹) =
        (g⁻¹ * γ₂.val.val * g * (φ γ₂.val)⁻¹) * (φ γ₁.val)⁻¹ :=
      Subgroup.mem_center_iff.mp (hA₂ (mem_A₂_of_centerFiberStab A₂ φ g γ₂.property)) (φ γ₁.val)⁻¹
    change g⁻¹ * (γ₁.val.val * γ₂.val.val) * g * (φ (γ₁.val * γ₂.val))⁻¹ =
      (g⁻¹ * γ₁.val.val * g * (φ γ₁.val)⁻¹) * (g⁻¹ * γ₂.val.val * g * (φ γ₂.val)⁻¹)
    rw [map_mul, mul_inv_rev]
    calc g⁻¹ * (γ₁.val.val * γ₂.val.val) * g * ((φ γ₂.val)⁻¹ * (φ γ₁.val)⁻¹)
        = g⁻¹ * γ₁.val.val * g * ((g⁻¹ * γ₂.val.val * g * (φ γ₂.val)⁻¹) * (φ γ₁.val)⁻¹) := by group
      _ = g⁻¹ * γ₁.val.val * g * ((φ γ₁.val)⁻¹ * (g⁻¹ * γ₂.val.val * g * (φ γ₂.val)⁻¹)) := by
        rw [← hcomm]
      _ = _ := by group

omit [A₂.Normal] in
private def kerDiffHom (hA₂ : A₂ ≤ Subgroup.center B₂) :
    (B₁.subgroupOf A₂ : Subgroup ↥A₂) →* ↥A₂ where
  toFun a := a.val * (kerRestrictedHom φ hφ a)⁻¹
  map_one' := by simp
  map_mul' a b := by
    change a.val * b.val * (kerRestrictedHom φ hφ (a * b))⁻¹ =
      a.val * (kerRestrictedHom φ hφ a)⁻¹ * (b.val * (kerRestrictedHom φ hφ b)⁻¹)
    rw [map_mul, mul_inv_rev, mul_comm_of_le_center hA₂ (kerRestrictedHom φ hφ b)⁻¹]
    calc a.val * b.val * ((kerRestrictedHom φ hφ a)⁻¹ * (kerRestrictedHom φ hφ b)⁻¹)
        = a.val * (b.val * (kerRestrictedHom φ hφ a)⁻¹) * (kerRestrictedHom φ hφ b)⁻¹ := by group
      _ = a.val * ((kerRestrictedHom φ hφ a)⁻¹ * b.val) * (kerRestrictedHom φ hφ b)⁻¹ := by
          rw [mul_comm_of_le_center hA₂ b.val]
      _ = _ := by group

private lemma kerDiffHom_range_le_centerFiberStabHom (hA₂ : A₂ ≤ Subgroup.center B₂) (g : B₂) :
    (kerDiffHom φ hφ hA₂).range ≤ (centerFiberStabHom A₂ φ hA₂ g).range := by
  rintro x ⟨a, rfl⟩
  let b : B₁ := ⟨a.val.val, Subgroup.mem_subgroupOf.mp a.property⟩
  have ha_stab : b ∈ centerFiberStab A₂ φ g := by
    change QuotientGroup.mk' A₂ g =
      QuotientGroup.mk' A₂ a.val.val * QuotientGroup.mk' A₂ g * (QuotientGroup.mk' A₂ (φ b))⁻¹
    rw [mk'_eq_one_iff.mpr a.val.property, mk'_eq_one_iff.mpr (hφ b a.val.property), inv_one,
      one_mul, mul_one]
  refine ⟨⟨b, ha_stab⟩, Subtype.ext ?_⟩
  have hc : g⁻¹ * a.val.val * g = a.val.val := by
    rw [mul_assoc, ← Subgroup.mem_center_iff.mp (hA₂ a.val.property) g]; group
  change g⁻¹ * a.val.val * g * (φ b)⁻¹ = a.val.val * (φ b)⁻¹; rw [hc]

omit [A₂.Normal] in
private lemma card_quotient_kerDiffHom_eq (hA₂ : A₂ ≤ Subgroup.center B₂) :
    let _ := normal_of_le_center hA₂ (kerDiffHom φ hφ hA₂).range
    ENat.card (↥A₂ ⧸ (kerDiffHom φ hφ hA₂).range) =
      reidemeisterNumber (kerRestrictedHom φ hφ) := by
  let _ := normal_of_le_center hA₂ (kerDiffHom φ hφ hA₂).range
  have hrel : ∀ a₁ a₂ : ↥A₂,
      TwistedConj.Rel (kerRestrictedHom φ hφ) a₁ a₂ ↔
        a₁⁻¹ * a₂ ∈ (kerDiffHom φ hφ hA₂).range := fun a₁ a₂ ↦ by
    refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, ?_⟩, fun ⟨γ, hγ⟩ ↦ TwistedConj.rel_symm ⟨γ, ?_⟩⟩
    · change γ.val⁻¹ * (kerRestrictedHom φ hφ γ⁻¹)⁻¹ = a₁⁻¹ * a₂
      have h0 : a₁ * kerRestrictedHom φ hφ γ = γ.val * a₂ := by
        rw [hγ, mul_assoc (γ.val * a₂), ← (kerRestrictedHom φ hφ).map_mul, inv_mul_cancel,
          map_one, mul_one]
      rw [(kerRestrictedHom φ hφ).map_inv, inv_inv]
      calc γ.val⁻¹ * kerRestrictedHom φ hφ γ
          = (a₁⁻¹ * a₁) * (γ.val⁻¹ * kerRestrictedHom φ hφ γ) := by rw [inv_mul_cancel, one_mul]
        _ = a₁⁻¹ * (a₁ * γ.val⁻¹) * kerRestrictedHom φ hφ γ := by group
        _ = a₁⁻¹ * (γ.val⁻¹ * a₁) * kerRestrictedHom φ hφ γ := by
          rw [mul_comm_of_le_center hA₂ a₁ γ.val⁻¹]
        _ = a₁⁻¹ * γ.val⁻¹ * (a₁ * kerRestrictedHom φ hφ γ) := by group
        _ = a₁⁻¹ * a₂ := by rw [h0]; group
    · calc a₂ = (a₂ * a₁⁻¹) * a₁ := by group
        _ = (a₁⁻¹ * a₂) * a₁ := by rw [mul_comm_of_le_center hA₂ a₂ a₁⁻¹]
        _ = (γ.val * (kerRestrictedHom φ hφ γ)⁻¹) * a₁ := by rw [← hγ]; rfl
        _ = γ.val * ((kerRestrictedHom φ hφ γ)⁻¹ * a₁) := by group
        _ = γ.val * (a₁ * (kerRestrictedHom φ hφ γ)⁻¹) := by
          rw [mul_comm_of_le_center hA₂ _ a₁]
        _ = γ.val * a₁ * kerRestrictedHom φ hφ γ⁻¹ := by rw [map_inv]; group
  exact (ENat.card_congr
    { toFun := Quotient.lift (s := TwistedConj.setoid (kerRestrictedHom φ hφ))
        (fun a ↦ QuotientGroup.mk' _ a) fun a₁ a₂ h ↦
          QuotientGroup.eq.mpr ((hrel a₁ a₂).mp h)
      invFun := Quotient.lift (s := QuotientGroup.leftRel (kerDiffHom φ hφ hA₂).range)
        (fun a ↦ Quotient.mk (TwistedConj.setoid (kerRestrictedHom φ hφ)) a) fun a₁ a₂ h ↦
          Quotient.sound ((hrel a₁ a₂).mpr (QuotientGroup.leftRel_apply.mp h))
      left_inv := fun c ↦ Quotient.inductionOn c fun _ ↦ rfl
      right_inv := fun c ↦ QuotientGroup.induction_on c fun _ ↦ rfl }).symm

private lemma fiber_equiv_quotient_centerFiberStabHom (hA₂ : A₂ ≤ Subgroup.center B₂) (g : B₂) :
    let _ := normal_of_le_center hA₂ (centerFiberStabHom A₂ φ hA₂ g).range
    Nonempty ({c : TwistedConj.Quotient φ //
        twistedConjProj φ hφ c =
          Quotient.mk (TwistedConj.setoid (quotientInducedHom φ hφ)) (QuotientGroup.mk' A₂ g)} ≃
      ↥A₂ ⧸ (centerFiberStabHom A₂ φ hA₂ g).range) := by
  let _ := normal_of_le_center hA₂ (centerFiberStabHom A₂ φ hA₂ g).range
  have hrel_a : ∀ a₁ a₂ : ↥A₂,
      TwistedConj.Rel φ (g * a₁.val) (g * a₂.val) ↔
        a₁⁻¹ * a₂ ∈ (centerFiberStabHom A₂ φ hA₂ g).range := fun a₁ a₂ ↦ by
    refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨⟨γ, _⟩, hmem⟩ ↦ TwistedConj.rel_symm ⟨γ, ?_⟩⟩
    · have hγ_stab : γ ∈ centerFiberStab A₂ φ g := by
        change QuotientGroup.mk' A₂ g = _
        have hmk := congrArg (QuotientGroup.mk' A₂) hγ
        rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, mk'_eq_one_iff.mpr a₁.property,
          mk'_eq_one_iff.mpr a₂.property, mul_one] at hmk
        exact hmk
      refine ⟨⟨γ⁻¹, (centerFiberStab A₂ φ g).inv_mem hγ_stab⟩, Subtype.ext ?_⟩
      change g⁻¹ * γ.val⁻¹ * g * (φ γ⁻¹)⁻¹ = a₁.val⁻¹ * a₂.val
      have hc1 : φ γ * a₁.val = a₁.val * φ γ := Subgroup.mem_center_iff.mp (hA₂ a₁.property) (φ γ)
      have hc2 : a₂.val * a₁.val⁻¹ = a₁.val⁻¹ * a₂.val :=
        Subgroup.mem_center_iff.mp (hA₂ (inv_mem a₁.property)) a₂.val
      have hga : g * a₁.val * φ γ = γ.val * g * a₂.val := by
        rw [map_inv] at hγ
        calc g * a₁.val * φ γ = (γ.val * (g * a₂.val) * (φ γ)⁻¹) * φ γ := by rw [← hγ]
          _ = γ.val * g * a₂.val := by group
      have hstep : g⁻¹ * γ.val⁻¹ * g * φ γ * a₁.val = a₂.val := by
        calc g⁻¹ * γ.val⁻¹ * g * φ γ * a₁.val = g⁻¹ * γ.val⁻¹ * (g * (φ γ * a₁.val)) := by group
          _ = g⁻¹ * γ.val⁻¹ * (g * a₁.val * φ γ) := by rw [hc1]; group
          _ = g⁻¹ * γ.val⁻¹ * (γ.val * g * a₂.val) := by rw [hga]
          _ = a₂.val := by group
      rw [map_inv, inv_inv]
      calc g⁻¹ * γ.val⁻¹ * g * φ γ = (g⁻¹ * γ.val⁻¹ * g * φ γ * a₁.val) * a₁.val⁻¹ := by group
        _ = a₁.val⁻¹ * a₂.val := by rw [hstep, hc2]
    · have hmem' : g⁻¹ * γ.val * g * (φ γ)⁻¹ = a₁.val⁻¹ * a₂.val := congrArg Subtype.val hmem
      have hc1 : (φ γ)⁻¹ * a₁.val = a₁.val * (φ γ)⁻¹ :=
        Subgroup.mem_center_iff.mp (hA₂ a₁.property) (φ γ)⁻¹
      have hc2 : (a₁.val⁻¹ * a₂.val) * a₁.val = a₁.val * (a₁.val⁻¹ * a₂.val) :=
        Subgroup.mem_center_iff.mp (hA₂ a₁.property) _
      calc g * a₂.val = g * (a₁.val * (a₁.val⁻¹ * a₂.val)) := by group
        _ = g * (a₁.val⁻¹ * a₂.val) * a₁.val := by rw [← hc2]; group
        _ = g * (g⁻¹ * γ.val * g * (φ γ)⁻¹) * a₁.val := by rw [← hmem']
        _ = g * g⁻¹ * γ.val * g * ((φ γ)⁻¹ * a₁.val) := by group
        _ = γ.val * (g * a₁.val) * φ γ⁻¹ := by rw [hc1, map_inv]; group
  let f : ↥A₂ ⧸ (centerFiberStabHom A₂ φ hA₂ g).range →
      {c : TwistedConj.Quotient φ //
        twistedConjProj φ hφ c =
          Quotient.mk (TwistedConj.setoid (quotientInducedHom φ hφ)) (QuotientGroup.mk' A₂ g)} :=
    Quotient.lift (s := QuotientGroup.leftRel (centerFiberStabHom A₂ φ hA₂ g).range)
      (fun a ↦ ⟨Quotient.mk (TwistedConj.setoid φ) (g * a.val), Quotient.sound <|
        ⟨1, by
          change QuotientGroup.mk' A₂ (g * a.val) =
            (1 : B₂ ⧸ A₂) * QuotientGroup.mk' A₂ g * quotientInducedHom φ hφ (1 : _)⁻¹
          rw [map_mul, mk'_eq_one_iff.mpr a.property, inv_one, map_one,
            mul_one, one_mul, mul_one]⟩⟩)
      fun a₁ a₂ h ↦ Subtype.ext <|
        Quotient.sound ((hrel_a a₁ a₂).mpr (QuotientGroup.leftRel_apply.mp h))
  have hf_inj : Function.Injective f := fun q₁ q₂ hq ↦
    QuotientGroup.induction_on q₁ (fun a₁ ↦ QuotientGroup.induction_on q₂ (fun a₂ hq ↦
      QuotientGroup.eq.mpr ((hrel_a a₁ a₂).mp (Quotient.exact (congrArg Subtype.val hq))))) hq
  have hf_surj : Function.Surjective f := fun ⟨c, hc⟩ ↦
    Quotient.inductionOn c (fun x hc ↦ by
      obtain ⟨q, hq⟩ := Quotient.exact hc
      have hA₂_bot : A₂.map (QuotientGroup.mk' A₂) = ⊥ :=
        eq_bot_iff.mpr (by rintro _ ⟨a, ha, rfl⟩; exact mk'_eq_one_iff.mpr ha)
      have hmap : q.val ∈ B₁.map (QuotientGroup.mk' A₂) := by
        let qval : B₂ ⧸ A₂ := q.val
        have hq' : qval ∈ (B₁ ⊔ A₂).map (QuotientGroup.mk' A₂) := q.property
        rwa [Subgroup.map_sup, hA₂_bot, sup_bot_eq] at hq'
      obtain ⟨b, hb, hbq⟩ := Subgroup.mem_map.mp hmap
      have hax : g⁻¹ * (b⁻¹ * x * φ ⟨b, hb⟩) ∈ A₂ := by
        rw [← mk'_eq_one_iff, map_mul, map_inv, map_mul, map_mul, map_inv]
        let b₁ : B₁ := ⟨b, hb⟩
        have hqb : q = ⟨QuotientGroup.mk' A₂ b₁.val,
            Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left b₁.property)⟩ :=
          Subtype.ext hbq.symm
        have hq_ev : quotientInducedHom φ hφ q = QuotientGroup.mk' A₂ (φ b₁) := by
          rw [hqb, quotientInducedHom_mk φ hφ b₁]
        have hq_inv : quotientInducedHom φ hφ q⁻¹ = (QuotientGroup.mk' A₂ (φ ⟨b, hb⟩))⁻¹ := by
          rw [map_inv, hq_ev]
        rw [hq_inv, show (q : B₂ ⧸ A₂) = QuotientGroup.mk' A₂ b from hbq.symm] at hq
        rw [hq]; group
      refine ⟨QuotientGroup.mk' _ ⟨g⁻¹ * (b⁻¹ * x * φ ⟨b, hb⟩), hax⟩, Subtype.ext <|
        Quotient.sound ⟨⟨b, hb⟩⁻¹, ?_⟩⟩
      change g * (g⁻¹ * (b⁻¹ * x * φ ⟨b, hb⟩)) = (⟨b, hb⟩⁻¹ : B₁).val * x * φ ⟨b, hb⟩⁻¹⁻¹
      simp only [Subgroup.coe_inv, inv_inv]; group) hc
  exact ⟨(Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm⟩

/-- **Gonçalves–Wong Lemma (3)**: when `A₂ ≤ Subgroup.center B₂`,
`reidemeisterNumber φ ≤
reidemeisterNumber (kerRestrictedHom φ hφ) * reidemeisterNumber (quotientInducedHom φ hφ)`. -/
theorem reidemeisterNumber_le_mul_of_le_center (hA₂ : A₂ ≤ Subgroup.center B₂) :
    reidemeisterNumber φ ≤
      reidemeisterNumber (kerRestrictedHom φ hφ) *
        reidemeisterNumber (quotientInducedHom φ hφ) := by
  let _ := normal_of_le_center hA₂ (kerDiffHom φ hφ hA₂).range
  refine enatCard_le_mul_of_fibers_le (twistedConjProj φ hφ) _ fun qbar ↦ ?_
  refine Quotient.inductionOn qbar fun gbar ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A₂ gbar
  let _ := normal_of_le_center hA₂ (centerFiberStabHom A₂ φ hA₂ g).range
  obtain ⟨e⟩ := fiber_equiv_quotient_centerFiberStabHom φ hφ hA₂ g
  rw [ENat.card_congr e, ← card_quotient_kerDiffHom_eq φ hφ hA₂]
  let p : ↥A₂ ⧸ (kerDiffHom φ hφ hA₂).range →* ↥A₂ ⧸ (centerFiberStabHom A₂ φ hA₂ g).range :=
    QuotientGroup.map _ _ (MonoidHom.id ↥A₂) (by
      simpa using kerDiffHom_range_le_centerFiberStabHom φ hφ hA₂ g)
  exact enatCard_le_of_surjective (f := p) fun y ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y; exact ⟨a, rfl⟩

/-- **Exact product formula for central extensions with trivial fiber stabilizers**. -/
theorem reidemeisterNumber_eq_mul_of_le_center_of_trivial_stab (hA₂ : A₂ ≤ Subgroup.center B₂)
    (hstab : ∀ (g : B₂) (γ : B₁),
      QuotientGroup.mk' A₂ g =
        QuotientGroup.mk' A₂ γ.val * QuotientGroup.mk' A₂ g * (QuotientGroup.mk' A₂ (φ γ))⁻¹ →
      (γ : B₂) ∈ A₂) :
    reidemeisterNumber φ =
      reidemeisterNumber (kerRestrictedHom φ hφ) *
        reidemeisterNumber (quotientInducedHom φ hφ) := by
  let _ := normal_of_le_center hA₂ (kerDiffHom φ hφ hA₂).range
  refine enatCard_eq_mul_of_fibers_eq (twistedConjProj φ hφ) _ fun qbar ↦ ?_
  refine Quotient.inductionOn qbar fun gbar ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A₂ gbar
  let _ := normal_of_le_center hA₂ (centerFiberStabHom A₂ φ hA₂ g).range
  obtain ⟨e⟩ := fiber_equiv_quotient_centerFiberStabHom φ hφ hA₂ g
  have hrange : (centerFiberStabHom A₂ φ hA₂ g).range = (kerDiffHom φ hφ hA₂).range := by
    refine le_antisymm ?_ (kerDiffHom_range_le_centerFiberStabHom φ hφ hA₂ g)
    rintro x ⟨⟨γ, hγ⟩, rfl⟩
    have hγA₂ := hstab g γ hγ
    refine ⟨⟨⟨γ.val, hγA₂⟩, Subgroup.mem_subgroupOf.mpr γ.property⟩, Subtype.ext ?_⟩
    have hc : g⁻¹ * γ.val * g = γ.val := by
      rw [mul_assoc, ← Subgroup.mem_center_iff.mp (hA₂ hγA₂) g]; group
    change γ.val * (φ γ)⁻¹ = g⁻¹ * γ.val * g * (φ γ)⁻¹; rw [hc]
  rw [ENat.card_congr e, ← card_quotient_kerDiffHom_eq φ hφ hA₂,
    ENat.card_congr (QuotientGroup.quotientMulEquivOfEq hrange).toEquiv]

end GoncalvesWong

/-! ### 3. Explicit Examples on `ℤ` and `TauCeti.HeisenbergGroup ℤ` -/

section Examples

/-- On `ℤ`, for `H = (d * m)ℤ` (`d, m > 0`) and `φ(z) = z / m`, the Reidemeister number is `⊤`
when `m = 1` and `((d * m - d : ℕ) : ℕ∞)` when `m ≠ 1`. -/
theorem reidemeisterNumber_int_zmultiples_div (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    let n : ℤ := (d * m : ℕ)
    let H : AddSubgroup ℤ := AddSubgroup.zmultiples n
    let φ : H →+ ℤ :=
      { toFun := fun z ↦ z.val / (m : ℤ)
        map_zero' := Int.zero_ediv _
        map_add' := fun z₁ z₂ ↦ by
          obtain ⟨k₁, hk₁⟩ := AddSubgroup.mem_zmultiples_iff.mp z₁.property
          obtain ⟨k₂, hk₂⟩ := AddSubgroup.mem_zmultiples_iff.mp z₂.property
          have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
          have h1 : z₁.val = (m : ℤ) * (k₁ * d) := by rw [← hk₁]; push_cast [n]; ring
          have h2 : z₂.val = (m : ℤ) * (k₂ * d) := by rw [← hk₂]; push_cast [n]; ring
          have h12 : (z₁ + z₂).val = (m : ℤ) * ((k₁ + k₂) * d) := by
            change z₁.val + z₂.val = _; rw [h1, h2]; ring
          rw [h1, h2, h12, Int.mul_ediv_cancel_left _ hm0, Int.mul_ediv_cancel_left _ hm0,
            Int.mul_ediv_cancel_left _ hm0]; ring }
    AddGroup.reidemeisterNumber φ = if m = 1 then ⊤ else ((d * m - d : ℕ) : ℕ∞) := by
  intro n H φ
  rw [AddGroup.reidemeisterNumber_eq_card_quotient_range]
  have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
  have hrange : (H.subtype - φ).range = AddSubgroup.zmultiples ((d * m - d : ℤ)) := by
    ext y; rw [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
      have hdiv : (k • n) / (m : ℤ) = k * (d : ℤ) := by
        have hkn : k • n = (m : ℤ) * (k * d) := by simp [n]; ring
        rw [hkn, Int.mul_ediv_cancel_left _ hm0]
      refine ⟨k, ?_⟩
      change k * (d * m - d : ℤ) = k • n - (k • n) / (m : ℤ)
      rw [hdiv]; simp [n]; ring
    · rintro ⟨k, rfl⟩
      refine ⟨⟨k • n, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
      have hdiv : (k • n) / (m : ℤ) = k * (d : ℤ) := by
        have hkn : k • n = (m : ℤ) * (k * d) := by simp [n]; ring
        rw [hkn, Int.mul_ediv_cancel_left _ hm0]
      change k • n - (k • n) / (m : ℤ) = k • (d * m - d : ℤ)
      rw [hdiv]; simp [n]; ring
  rw [hrange]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [↓reduceIte]
    rw [Nat.cast_one, mul_one, sub_self, AddSubgroup.zmultiples_zero_eq_bot]
    have : Infinite (ℤ ⧸ (⊥ : AddSubgroup ℤ)) :=
      Infinite.of_injective _ QuotientAddGroup.quotientBot.symm.injective
    exact ENat.card_eq_top_of_infinite
  · have hm_gt : 1 < m := Nat.lt_of_le_of_ne hm (Ne.symm hm1)
    have hle : d ≤ d * m := Nat.le_mul_of_pos_right d hm
    have hpos : 0 < d * m - d := Nat.sub_pos_of_lt (lt_mul_of_one_lt_right hd hm_gt)
    have hcast : ((d * m : ℤ) - (d : ℤ)) = ((d * m - d : ℕ) : ℤ) := (Int.ofNat_sub hle).symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm1, hcast]
    have heq := Int.quotientZMultiplesNatEquivZMod (d * m - d)
    have : NeZero (d * m - d) := ⟨hpos.ne'⟩
    rw [ENat.card_congr heq.toEquiv, ENat.card_eq_coe_fintype_card, ZMod.card]

/-- Example on `TauCeti.HeisenbergGroup ℤ`: the automorphism `(x, y, z) ↦ (-x, -y, z)` fixes the
central subgroup `{(0, 0, z)}` pointwise while acting as `-id` (with finite fixed-point set
`{(0, 0)}`) on the abelianization, so Gonçalves–Wong Lemma (2) yields infinite Reidemeister number
`⊤`. -/
theorem heisenberg_central_extension_reidemeisterNumber_eq_top :
    let ψ : TauCeti.HeisenbergGroup ℤ →* TauCeti.HeisenbergGroup ℤ :=
      { toFun := fun g ↦ ⟨-g.x, -g.y, g.z⟩
        map_one' := by ext <;> simp
        map_mul' := fun a b ↦ by ext <;> simp <;> ring }
    reidemeisterNumber (ψ.comp (⊤ : Subgroup (TauCeti.HeisenbergGroup ℤ)).subtype) = ⊤ := by
  intro ψ
  have hψ : ∀ g : TauCeti.HeisenbergGroup ℤ, ψ g = ⟨-g.x, -g.y, g.z⟩ := fun _ ↦ rfl
  let Z : Subgroup (TauCeti.HeisenbergGroup ℤ) := TauCeti.HeisenbergGroup.zAxis
  have : Z.Normal :=
    ⟨fun z hz g ↦ by
      rw [show Z = TauCeti.HeisenbergGroup.zAxis from rfl,
        TauCeti.HeisenbergGroup.mem_zAxis_iff] at hz ⊢
      simp [hz.1, hz.2]⟩
  let φ := ψ.comp (⊤ : Subgroup (TauCeti.HeisenbergGroup ℤ)).subtype
  have hφ : ∀ a : (⊤ : Subgroup (TauCeti.HeisenbergGroup ℤ)),
      (a : TauCeti.HeisenbergGroup ℤ) ∈ Z → φ a ∈ Z :=
    fun a ha ↦ by
      rw [show Z = TauCeti.HeisenbergGroup.zAxis from rfl,
        TauCeti.HeisenbergGroup.mem_zAxis_iff] at ha ⊢
      simp [φ, hψ, ha.1, ha.2]
  refine reidemeisterNumber_eq_top_of_ker_of_finite_fixedPoints φ hφ ?_ ?_
  · have : Subsingleton {x : ↥((⊤ ⊔ Z).map (QuotientGroup.mk' Z)) //
        quotientInducedHom φ hφ x = x} := ⟨fun u v ↦ by
      obtain ⟨⟨q₁, _⟩, hq₁⟩ := u; obtain ⟨⟨q₂, _⟩, hq₂⟩ := v
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective Z q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective Z q₂
      have hf₁ : QuotientGroup.mk' Z (φ ⟨g₁, trivial⟩) = QuotientGroup.mk' Z g₁ := by
        rw [← quotientInducedHom_mk φ hφ ⟨g₁, trivial⟩]; exact hq₁
      have hf₂ : QuotientGroup.mk' Z (φ ⟨g₂, trivial⟩) = QuotientGroup.mk' Z g₂ := by
        rw [← quotientInducedHom_mk φ hφ ⟨g₂, trivial⟩]; exact hq₂
      have hz₁ : g₁ ∈ Z := by
        have hm : (φ ⟨g₁, trivial⟩)⁻¹ * g₁ ∈ TauCeti.HeisenbergGroup.zAxis :=
          QuotientGroup.eq.mp hf₁
        obtain ⟨hx0, hy0⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hm
        simp only [φ, hψ, MonoidHom.comp_apply, Subgroup.coe_subtype,
          TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
          TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y, neg_neg] at hx0 hy0
        exact TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨by omega, by omega⟩
      have hz₂ : g₂ ∈ Z := by
        have hm : (φ ⟨g₂, trivial⟩)⁻¹ * g₂ ∈ TauCeti.HeisenbergGroup.zAxis :=
          QuotientGroup.eq.mp hf₂
        obtain ⟨hx0, hy0⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hm
        simp only [φ, hψ, MonoidHom.comp_apply, Subgroup.coe_subtype,
          TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
          TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y, neg_neg] at hx0 hy0
        exact TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨by omega, by omega⟩
      apply Subtype.ext; apply Subtype.ext
      change QuotientGroup.mk' Z g₁ = QuotientGroup.mk' Z g₂
      rw [mk'_eq_one_iff.mpr hz₁, mk'_eq_one_iff.mpr hz₂]⟩
    exact Finite.of_subsingleton
  · have htriv : ∀ z₁ z₂ : ↥Z,
        TwistedConj.Rel (kerRestrictedHom φ hφ) z₁ z₂ → z₁ = z₂ := by
      rintro z₁ z₂ ⟨γ, hγ⟩
      have hval := congrArg Subtype.val hγ
      rw [Subgroup.coe_mul, Subgroup.coe_mul, kerRestrictedHom_apply] at hval
      simp only [Subgroup.coe_inv] at hval
      obtain ⟨hγx, hγy⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp γ.val.property
      obtain ⟨hz₁x, hz₁y⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp z₁.property
      obtain ⟨hz₂x, hz₂y⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp z₂.property
      apply Subtype.ext
      ext
      · simp [hz₁x, hz₂x]
      · simp [hz₁y, hz₂y]
      · have hz := congrArg TauCeti.HeisenbergGroup.z hval
        simp [φ, hψ, hγx, hγy, hz₂x, hz₂y] at hz
        omega
    have : Infinite (TwistedConj.Quotient (kerRestrictedHom φ hφ)) :=
      Infinite.of_injective
        (fun n : ℤ ↦ Quotient.mk (TwistedConj.setoid (kerRestrictedHom φ hφ))
          (⟨⟨0, 0, n⟩, TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩ : ↥Z))
        fun n₁ n₂ hn ↦ by
          have heq := htriv _ _ (Quotient.exact hn)
          exact congrArg (fun u : ↥Z ↦ u.val.z) heq
    exact ENat.card_eq_top_of_infinite

end Examples

end Group
