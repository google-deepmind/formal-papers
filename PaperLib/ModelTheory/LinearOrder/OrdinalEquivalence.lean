module

public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Exponential
public import TauCeti.ModelTheory.BackAndForth.Equivalence

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Transfinite Back-and-Forth Equivalence of Ordinals

This module develops modulo-`ω ^ ξ` congruence of ordinals (`Ordinal.ModOmegaPowEquiv`), its
one-point interval-splitting property and gap-wise tuple lifting (`Ordinal.ModOmegaPowGapEquiv`),
the transfinite back-and-forth equivalence criterion (`TauCeti.BFEquiv`) for well-ordered ordinal
carriers in both `FirstOrder.Language.strictOrder` (`{<}`) and `FirstOrder.Language.order`
(`{≤}`), Karp's countable limit ordinal family `α = ω ^ (γ + 1)` vs `α * ω = ω ^ (γ + 2)` below
`ω₁`, and finite-rank sharpness counterexamples on `Fin 1` vs `Fin 2` and `ω` vs `ω * 2`.

## Main declarations

- `FirstOrder.Language.sameAtomicType_strictOrder_iff`,
  `FirstOrder.Language.sameAtomicType_strictOrder_iff_lt`,
  `FirstOrder.Language.sameAtomicType_order_iff_lt`,
  `FirstOrder.Language.sameAtomicType_strictOrder_iff_sameAtomicType_order`,
  `FirstOrder.Language.bfEquiv_strictOrder_iff_bfEquiv_order`: atomic-type characterizations and
  equivalence of transfinite back-and-forth equivalence across `Language.strictOrder` and
  `Language.order` on linear orders.
- `Ordinal.ModOmegaPowEquiv`, `Ordinal.modOmegaPowEquiv_iff_eq_or_le_and_mod_eq`,
  `Ordinal.modOmegaPowEquiv_zero_iff`, `Ordinal.ModOmegaPowEquiv.anti`,
  `Ordinal.ModOmegaPowEquiv.exists_lt_split_left`,
  `Ordinal.ModOmegaPowEquiv.exists_lt_split_right`: modulo-`ω ^ ξ` congruence of ordinals,
  equivalence laws, Euclidean remainder characterization, downward monotonicity, and one-point
  interval splitting from `η + 1` to `η`.
- `Ordinal.ModOmegaPowGapEquiv`, `Ordinal.ModOmegaPowGapEquiv.exists_snoc_left`,
  `Ordinal.ModOmegaPowGapEquiv.exists_snoc_right`,
  `Ordinal.ModOmegaPowGapEquiv.bfEquiv_one_add_strictOrder`,
  `Ordinal.ModOmegaPowGapEquiv.bfEquiv_strictOrder`,
  `Ordinal.ModOmegaPowGapEquiv.bfEquiv_one_add_order`,
  `Ordinal.ModOmegaPowGapEquiv.bfEquiv_order`,
  `Ordinal.ModOmegaPowEquiv.bfEquiv_strictOrder`, `Ordinal.ModOmegaPowEquiv.bfEquiv_order`:
  gap-wise `ω ^ ξ`-congruence of finite tuples in `Θ.ToType` and `Λ.ToType` and induced
  transfinite back-and-forth equivalence at depth `1 + ξ` and depth `ξ` (including lifted depths).
- `Ordinal.exists_countable_isSuccLimit_bfEquiv_mul_omega0`,
  `Ordinal.isEmpty_orderIso_omega0_opow_add_one_mul_omega0`,
  `FirstOrder.Language.bfEquiv_one_fin_one_fin_two`,
  `FirstOrder.Language.not_bfEquiv_two_fin_one_fin_two`,
  `Ordinal.bfEquiv_two_omega0_omega0_mul_two`,
  `Ordinal.not_bfEquiv_three_omega0_omega0_mul_two`: Karp's non-isomorphic countable limit ordinal
  pairs `α = ω ^ (γ + 1)` and `α * ω` back-and-forth equivalent up to depth `γ` (and `γ + 1`), and
  sharpness witnesses at depths `1, 2, 3`.

## References

* Tapani Hyttinen, Jouko Väänänen, *On highly equivalent non-isomorphic countable models of
  arithmetic and set theory*, arXiv:2208.13052 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w w'

namespace FirstOrder.Language

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TauCeti

section StrictOrderLT

variable {M : Type w} {N : Type w'} [LT M] [LT N]
variable [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
variable [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]

/-- In `Language.strictOrder`, two `n`-tuples have the same atomic type iff they agree on all
entrywise equalities and strict inequalities. -/
theorem sameAtomicType_strictOrder_iff {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    SameAtomicType (L := Language.strictOrder) a b ↔
      (∀ i j, a i = a j ↔ b i = b j) ∧ ∀ i j, a i < a j ↔ b i < b j := by
  rw [sameAtomicType_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i j ↦ ?_, fun h k r f ↦ ?_⟩
  · simpa [relMap_ltSymb] using h ltSymb ![i, j]
  · cases r
    change RelMap (ltSymb : Language.strictOrder.Relations 2) (a ∘ f) ↔
      RelMap (ltSymb : Language.strictOrder.Relations 2) (b ∘ f)
    rw [relMap_ltSymb, relMap_ltSymb]
    exact h (f 0) (f 1)

end StrictOrderLT

section LinearOrderTransfer

variable {M : Type w} {N : Type w'} [LinearOrder M] [LinearOrder N]

/-- On linear orders equipped with compatible `StrictOrderedStructure`s, `SameAtomicType` in
`Language.strictOrder` reduces to agreement on entrywise strict inequalities. -/
theorem sameAtomicType_strictOrder_iff_lt
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    SameAtomicType (L := Language.strictOrder) a b ↔ ∀ i j, a i < a j ↔ b i < b j := by
  rw [sameAtomicType_strictOrder_iff]
  refine ⟨fun h ↦ h.2, fun hlt ↦ ⟨fun i j ↦ ?_, hlt⟩⟩
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt, ← not_lt, ← not_lt, hlt i j, hlt j i]

/-- On linear orders equipped with compatible `OrderedStructure`s, `SameAtomicType` in
`Language.order` reduces to agreement on entrywise strict inequalities. -/
theorem sameAtomicType_order_iff_lt
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    [Language.Structure Language.order N] [OrderedStructure Language.order N]
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    SameAtomicType (L := Language.order) a b ↔ ∀ i j, a i < a j ↔ b i < b j := by
  rw [sameAtomicType_iff]
  constructor
  · rintro ⟨_, hrel⟩ i j
    have hle : ∀ p q, a p ≤ a q ↔ b p ≤ b q := fun p q ↦ by
      simpa [relMap_leSymb] using hrel leSymb ![p, q]
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle i j, hle j i]
  · intro hlt
    have hle : ∀ i j, a i ≤ a j ↔ b i ≤ b j := fun i j ↦ by
      rw [← not_lt, ← not_lt, hlt j i]
    refine ⟨fun i j ↦ ?_, fun {k} r f ↦ ?_⟩
    · rw [le_antisymm_iff, le_antisymm_iff, hle i j, hle j i]
    · obtain ⟨⟩ := r
      rw [order.relation_eq_leSymb .le, relMap_leSymb, relMap_leSymb]
      exact hle (f 0) (f 1)

/-- On linear orders carrying compatible interpretations of both `<` and `≤`, atomic-type
agreement in `Language.strictOrder` coincides with atomic-type agreement in `Language.order`. -/
theorem sameAtomicType_strictOrder_iff_sameAtomicType_order
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    [Language.Structure Language.order N] [OrderedStructure Language.order N]
    {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    SameAtomicType (L := Language.strictOrder) a b ↔
      SameAtomicType (L := Language.order) a b :=
  (sameAtomicType_strictOrder_iff_lt a b).trans (sameAtomicType_order_iff_lt a b).symm

/-- On linear orders carrying compatible interpretations of both `<` and `≤`, transfinite
back-and-forth equivalence at any ordinal depth `α` in `Language.strictOrder` coincides with
transfinite back-and-forth equivalence at depth `α` in `Language.order`. -/
theorem bfEquiv_strictOrder_iff_bfEquiv_order
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]
    [Language.Structure Language.order M] [OrderedStructure Language.order M]
    [Language.Structure Language.order N] [OrderedStructure Language.order N]
    (α : Ordinal.{v}) {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    BFEquiv (L := Language.strictOrder) α n a b ↔ BFEquiv (L := Language.order) α n a b := by
  induction α using Ordinal.limitRecOn generalizing n with
  | zero =>
    rw [BFEquiv.zero, BFEquiv.zero]
    exact sameAtomicType_strictOrder_iff_sameAtomicType_order a b
  | add_one α ih =>
    rw [BFEquiv.add_one, BFEquiv.add_one]
    refine and_congr (ih a b) (and_congr ?_ ?_)
    · exact forall_congr' fun x ↦ exists_congr fun y ↦ ih (Fin.snoc a x) (Fin.snoc b y)
    · exact forall_congr' fun y ↦ exists_congr fun x ↦ ih (Fin.snoc a x) (Fin.snoc b y)
  | limit α hα ih =>
    rw [BFEquiv.limit hα, BFEquiv.limit hα]
    exact forall_congr' fun β ↦ imp_congr_right fun hβ ↦ ih β hβ a b

end LinearOrderTransfer

section FiniteSharpness

attribute [local instance] strictOrderStructure orderStructure

private lemma sameAtomicType_singleton_strictOrder {M N : Type*} [LinearOrder M] [LinearOrder N]
    [Language.Structure Language.strictOrder M] [StrictOrderedStructure Language.strictOrder M]
    [Language.Structure Language.strictOrder N] [StrictOrderedStructure Language.strictOrder N]
    (x : M) (y : N) :
    SameAtomicType (L := Language.strictOrder)
      (Fin.snoc (Fin.elim0 : Fin 0 → M) x) (Fin.snoc (Fin.elim0 : Fin 0 → N) y) := by
  rw [sameAtomicType_strictOrder_iff_lt]
  intro i j
  cases i using Fin.lastCases with
  | cast i => exact i.elim0
  | last =>
    cases j using Fin.lastCases with
    | cast j => exact j.elim0
    | last => simp

/-- The one-element order `Fin 1` and the two-element order `Fin 2` are back-and-forth equivalent
at depth `1` in `Language.strictOrder`. -/
theorem bfEquiv_one_fin_one_fin_two :
    BFEquiv (L := Language.strictOrder) (1 : Ordinal.{v}) 0
      (Fin.elim0 : Fin 0 → Fin 1) (Fin.elim0 : Fin 0 → Fin 2) := by
  rw [BFEquiv.one]
  exact ⟨sameAtomicType_elim0,
    fun x ↦ ⟨0, sameAtomicType_singleton_strictOrder x 0⟩,
    fun y ↦ ⟨0, sameAtomicType_singleton_strictOrder 0 y⟩⟩

/-- The one-element order `Fin 1` and the two-element order `Fin 2` are back-and-forth equivalent
at depth `1` in `Language.order`. -/
theorem bfEquiv_one_fin_one_fin_two_order :
    BFEquiv (L := Language.order) (1 : Ordinal.{v}) 0
      (Fin.elim0 : Fin 0 → Fin 1) (Fin.elim0 : Fin 0 → Fin 2) :=
  (bfEquiv_strictOrder_iff_bfEquiv_order 1 _ _).mp bfEquiv_one_fin_one_fin_two

/-- The one-element order `Fin 1` and the two-element order `Fin 2` are not back-and-forth
equivalent at depth `2` in `Language.strictOrder`. -/
theorem not_bfEquiv_two_fin_one_fin_two :
    ¬ BFEquiv (L := Language.strictOrder) (2 : Ordinal.{v}) 0
        (Fin.elim0 : Fin 0 → Fin 1) (Fin.elim0 : Fin 0 → Fin 2) := by
  intro h2
  have h2' : BFEquiv (L := Language.strictOrder) ((1 : Ordinal.{v}) + 1) 0
      (Fin.elim0 : Fin 0 → Fin 1) (Fin.elim0 : Fin 0 → Fin 2) := by
    simpa [one_add_one_eq_two] using h2
  obtain ⟨-, -, hback1⟩ := (BFEquiv.add_one 1 _ _).mp h2'
  obtain ⟨x₁, hx₁⟩ := hback1 0
  obtain ⟨-, -, hback0⟩ := (BFEquiv.one _ _).mp hx₁
  obtain ⟨x₂, hx₂⟩ := hback0 1
  let u : Fin 2 → Fin 1 := Fin.snoc (Fin.snoc Fin.elim0 x₁) x₂
  have h01 :=
    (hx₂.eq_iff (Fin.castSucc (Fin.last 0)) (Fin.last 1)).mp (Subsingleton.elim (u _) (u _))
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at h01
  exact absurd h01 (by decide)

/-- The one-element order `Fin 1` and the two-element order `Fin 2` are not back-and-forth
equivalent at depth `2` in `Language.order`. -/
theorem not_bfEquiv_two_fin_one_fin_two_order :
    ¬ BFEquiv (L := Language.order) (2 : Ordinal.{v}) 0
        (Fin.elim0 : Fin 0 → Fin 1) (Fin.elim0 : Fin 0 → Fin 2) :=
  mt (bfEquiv_strictOrder_iff_bfEquiv_order 2 _ _).mpr not_bfEquiv_two_fin_one_fin_two

end FiniteSharpness

end FirstOrder.Language

namespace Ordinal

open FirstOrder FirstOrder.Language TauCeti

/-- Two ordinal carrier types `σ.ToType` and `τ.ToType` are order-isomorphic iff `σ = τ`. -/
theorem nonempty_toType_orderIso_iff {σ τ : Ordinal.{u}} :
    Nonempty (σ.ToType ≃o τ.ToType) ↔ σ = τ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨OrderIso.refl _⟩⟩
  simpa only [type_toType] using e.ordinalType_congr

/-- The type `σ.ToType ≃o τ.ToType` of order isomorphisms is empty iff `σ ≠ τ`. -/
theorem isEmpty_toType_orderIso_iff {σ τ : Ordinal.{u}} :
    IsEmpty (σ.ToType ≃o τ.ToType) ↔ σ ≠ τ := by
  rw [← not_nonempty_iff, nonempty_toType_orderIso_iff]

section ModOmegaPowEquiv

/-- Congruence of ordinals `σ` and `τ` modulo non-empty left multiples of `ω ^ ξ`: either `σ = τ`,
or both `σ` and `τ` decompose as `ω ^ ξ * qᵢ + r` with positive quotients `1 ≤ q₁`, `1 ≤ q₂` and a
common remainder `r < ω ^ ξ`. -/
def ModOmegaPowEquiv (ξ σ τ : Ordinal.{u}) : Prop :=
  σ = τ ∨ ∃ q₁, 1 ≤ q₁ ∧ ∃ q₂, 1 ≤ q₂ ∧ ∃ r < ω ^ ξ,
    σ = ω ^ ξ * q₁ + r ∧ τ = ω ^ ξ * q₂ + r

/-- Definitional expansion of `Ordinal.ModOmegaPowEquiv`. -/
lemma modOmegaPowEquiv_def (ξ σ τ : Ordinal.{u}) :
    ModOmegaPowEquiv ξ σ τ =
      (σ = τ ∨ ∃ q₁, 1 ≤ q₁ ∧ ∃ q₂, 1 ≤ q₂ ∧ ∃ r < ω ^ ξ,
        σ = ω ^ ξ * q₁ + r ∧ τ = ω ^ ξ * q₂ + r) := rfl

/-- Characterization of `Ordinal.ModOmegaPowEquiv` by explicit quotient-remainder decompositions. -/
@[grind =]
theorem modOmegaPowEquiv_iff {ξ σ τ : Ordinal.{u}} :
    ModOmegaPowEquiv ξ σ τ ↔
      σ = τ ∨ ∃ q₁, 1 ≤ q₁ ∧ ∃ q₂, 1 ≤ q₂ ∧ ∃ r < ω ^ ξ,
        σ = ω ^ ξ * q₁ + r ∧ τ = ω ^ ξ * q₂ + r := Iff.rfl

namespace ModOmegaPowEquiv

/-- `Ordinal.ModOmegaPowEquiv ξ` is reflexive. -/
@[refl, simp]
theorem refl (ξ σ : Ordinal.{u}) : ModOmegaPowEquiv ξ σ σ := Or.inl rfl

/-- `Ordinal.ModOmegaPowEquiv ξ` is symmetric. -/
@[symm]
theorem symm {ξ σ τ : Ordinal.{u}} (h : ModOmegaPowEquiv ξ σ τ) : ModOmegaPowEquiv ξ τ σ := by
  rcases h with rfl | ⟨q₁, hq₁, q₂, hq₂, r, hr, hσ, hτ⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨q₂, hq₂, q₁, hq₁, r, hr, hτ, hσ⟩

/-- Symmetry equivalence for `Ordinal.ModOmegaPowEquiv`. -/
theorem comm {ξ σ τ : Ordinal.{u}} : ModOmegaPowEquiv ξ σ τ ↔ ModOmegaPowEquiv ξ τ σ :=
  ⟨symm, symm⟩

end ModOmegaPowEquiv

private lemma omega0_opow_le_of_decomp {ξ q r : Ordinal.{u}} (hq : 1 ≤ q) :
    ω ^ ξ ≤ ω ^ ξ * q + r :=
  (mul_one (ω ^ ξ)).symm.le.trans ((mul_le_mul_right hq (ω ^ ξ)).trans le_self_add)

/-- Euclidean-division characterization of `Ordinal.ModOmegaPowEquiv`: `σ` and `τ` are congruent
modulo `ω ^ ξ` iff either `σ = τ` or both are at least `ω ^ ξ` with equal `ω ^ ξ`-remainders. -/
theorem modOmegaPowEquiv_iff_eq_or_le_and_mod_eq {ξ σ τ : Ordinal.{u}} :
    ModOmegaPowEquiv ξ σ τ ↔
      σ = τ ∨ (ω ^ ξ ≤ σ ∧ ω ^ ξ ≤ τ ∧ σ % ω ^ ξ = τ % ω ^ ξ) := by
  constructor
  · rintro (rfl | ⟨q₁, hq₁, q₂, hq₂, r, hr, rfl, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨omega0_opow_le_of_decomp hq₁, omega0_opow_le_of_decomp hq₂, ?_⟩
      rw [mul_add_mod_self, mul_add_mod_self]
  · rintro (rfl | ⟨hσ, hτ, hmod⟩)
    · exact .refl ξ σ
    · have hne : ω ^ ξ ≠ 0 := opow_ne_zero ξ omega0_ne_zero
      refine Or.inr ⟨σ / ω ^ ξ, Order.one_le_iff_pos.mpr ((div_pos hne).mpr hσ),
        τ / ω ^ ξ, Order.one_le_iff_pos.mpr ((div_pos hne).mpr hτ),
        σ % ω ^ ξ, mod_lt σ hne, (div_add_mod σ (ω ^ ξ)).symm, ?_⟩
      rw [hmod, div_add_mod]

/-- `Ordinal.ModOmegaPowEquiv ξ` is transitive. -/
@[trans]
theorem ModOmegaPowEquiv.trans {ξ σ τ ρ : Ordinal.{u}}
    (h₁ : ModOmegaPowEquiv ξ σ τ) (h₂ : ModOmegaPowEquiv ξ τ ρ) :
    ModOmegaPowEquiv ξ σ ρ := by
  rw [modOmegaPowEquiv_iff_eq_or_le_and_mod_eq] at h₁ h₂ ⊢
  rcases h₁ with rfl | ⟨hσ, hτ, hmod₁⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨-, hρ, hmod₂⟩
    · exact Or.inr ⟨hσ, hτ, hmod₁⟩
    · exact Or.inr ⟨hσ, hρ, hmod₁.trans hmod₂⟩

/-- `Ordinal.ModOmegaPowEquiv ξ` packaged as a `Setoid` on `Ordinal`. -/
def modOmegaPowEquivSetoid (ξ : Ordinal.{u}) : Setoid Ordinal.{u} where
  r := ModOmegaPowEquiv ξ
  iseqv := ⟨ModOmegaPowEquiv.refl ξ, ModOmegaPowEquiv.symm, ModOmegaPowEquiv.trans⟩

/-- Relation application of `Ordinal.modOmegaPowEquivSetoid` unfolds to `ModOmegaPowEquiv`. -/
@[simp]
theorem modOmegaPowEquivSetoid_apply {ξ σ τ : Ordinal.{u}} :
    modOmegaPowEquivSetoid ξ σ τ ↔ ModOmegaPowEquiv ξ σ τ := Iff.rfl

/-- At exponent `0`, `ModOmegaPowEquiv 0 σ τ` holds iff `σ = 0 ↔ τ = 0` (both zero or both
nonzero). -/
@[simp, grind =]
theorem modOmegaPowEquiv_zero_iff {σ τ : Ordinal.{u}} :
    ModOmegaPowEquiv 0 σ τ ↔ (σ = 0 ↔ τ = 0) := by
  rw [modOmegaPowEquiv_iff_eq_or_le_and_mod_eq, opow_zero]
  simp only [mod_one, and_true, Order.one_le_iff_pos, pos_iff_ne_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | ⟨hσ, hτ⟩
    · exact Iff.rfl
    · exact iff_of_false hσ hτ
  · by_cases hσ : σ = 0
    · exact Or.inl (hσ.trans (h.mp hσ).symm)
    · exact Or.inr ⟨hσ, mt h.mpr hσ⟩

/-- Whenever `σ < ω ^ ξ`, `ModOmegaPowEquiv ξ σ τ` forces `σ = τ`. -/
theorem ModOmegaPowEquiv.eq_of_lt_left {ξ σ τ : Ordinal.{u}}
    (h : ModOmegaPowEquiv ξ σ τ) (hσ : σ < ω ^ ξ) : σ = τ := by
  rcases modOmegaPowEquiv_iff_eq_or_le_and_mod_eq.mp h with rfl | ⟨hle, -, -⟩
  · rfl
  · exact absurd hle hσ.not_ge

/-- Whenever `τ < ω ^ ξ`, `ModOmegaPowEquiv ξ σ τ` forces `σ = τ`. -/
theorem ModOmegaPowEquiv.eq_of_lt_right {ξ σ τ : Ordinal.{u}}
    (h : ModOmegaPowEquiv ξ σ τ) (hτ : τ < ω ^ ξ) : σ = τ :=
  (h.symm.eq_of_lt_left hτ).symm

/-- `0` is congruent modulo `ω ^ ξ` only to `0`. -/
@[simp, grind =]
theorem modOmegaPowEquiv_zero_left {ξ τ : Ordinal.{u}} :
    ModOmegaPowEquiv ξ 0 τ ↔ τ = 0 :=
  ⟨fun h ↦ (h.eq_of_lt_left (opow_pos ξ omega0_pos)).symm, fun h ↦ h ▸ .refl ξ 0⟩

/-- Only `0` is congruent modulo `ω ^ ξ` to `0`. -/
@[simp, grind =]
theorem modOmegaPowEquiv_zero_right {ξ σ : Ordinal.{u}} :
    ModOmegaPowEquiv ξ σ 0 ↔ σ = 0 :=
  ⟨fun h ↦ h.eq_of_lt_right (opow_pos ξ omega0_pos), fun h ↦ h ▸ .refl ξ 0⟩

/-- Downward monotonicity of `Ordinal.ModOmegaPowEquiv` in the exponent: if `β ≤ ξ` and
`ModOmegaPowEquiv ξ σ τ`, then `ModOmegaPowEquiv β σ τ`. -/
theorem ModOmegaPowEquiv.anti {β ξ σ τ : Ordinal.{u}} (hβξ : β ≤ ξ)
    (h : ModOmegaPowEquiv ξ σ τ) : ModOmegaPowEquiv β σ τ := by
  rcases h with rfl | ⟨q₁, hq₁, q₂, hq₂, r, hr, rfl, rfl⟩
  · exact .refl β σ
  · have hopow : ω ^ β * ω ^ (ξ - β) = ω ^ ξ := by
      rw [← opow_add, Ordinal.add_sub_cancel_of_le hβξ]
    have hd : 1 ≤ ω ^ (ξ - β) := Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)
    have hqpos : ∀ {q : Ordinal.{u}}, 1 ≤ q → 1 ≤ ω ^ (ξ - β) * q + r / ω ^ β := fun hq ↦
      (mul_one (1 : Ordinal.{u})).symm.le.trans ((mul_le_mul' hd hq).trans le_self_add)
    refine Or.inr ⟨ω ^ (ξ - β) * q₁ + r / ω ^ β, hqpos hq₁,
      ω ^ (ξ - β) * q₂ + r / ω ^ β, hqpos hq₂,
      r % ω ^ β, mod_lt r (opow_ne_zero β omega0_ne_zero), ?_, ?_⟩ <;>
      rw [mul_add, add_assoc, div_add_mod, ← mul_assoc, hopow]

private lemma one_lt_omega0_opow_add_one (η : Ordinal.{u}) : 1 < ω ^ (η + 1) :=
  one_lt_omega0.trans_le ((opow_one ω).symm.le.trans
    (opow_le_opow_right omega0_pos le_add_self))

private lemma omega0_opow_lt_add_one (η : Ordinal.{u}) : ω ^ η < ω ^ (η + 1) :=
  (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one η)

private lemma add_one_lt_omega0_opow_add_one {η z : Ordinal.{u}} (hz : z < ω ^ (η + 1)) :
    z + 1 < ω ^ (η + 1) :=
  isPrincipal_add_omega0_opow (η + 1) hz (one_lt_omega0_opow_add_one η)

/-- **One-point interval splitting (right-to-left / back step).** If
`ModOmegaPowEquiv (η + 1) σ τ`, then every cut point `y < τ` can be matched by a cut point `x < σ`
whose lower segment satisfies `ModOmegaPowEquiv η x y` and whose strict upper segment satisfies
`ModOmegaPowEquiv η (σ - (x + 1)) (τ - (y + 1))`. -/
theorem ModOmegaPowEquiv.exists_lt_split_right {η σ τ : Ordinal.{u}}
    (h : ModOmegaPowEquiv (η + 1) σ τ) {y : Ordinal.{u}} (hy : y < τ) :
    ∃ x < σ, ModOmegaPowEquiv η x y ∧ ModOmegaPowEquiv η (σ - (x + 1)) (τ - (y + 1)) := by
  have hη_le : η ≤ η + 1 := le_self_add
  rcases h with rfl | ⟨q₁, hq₁, q₂, hq₂, r, hr, hσ_eq, hτ_eq⟩
  · exact ⟨y, hy, .refl η y, .refl η (σ - (y + 1))⟩
  · have hσ_ge : ω ^ (η + 1) ≤ σ := hσ_eq ▸ omega0_opow_le_of_decomp hq₁
    have hτ_ge : ω ^ (η + 1) ≤ τ := hτ_eq ▸ omega0_opow_le_of_decomp hq₂
    have h_orig : ModOmegaPowEquiv (η + 1) σ τ :=
      Or.inr ⟨q₁, hq₁, q₂, hq₂, r, hr, hσ_eq, hτ_eq⟩
    by_cases hy_tail : ω ^ (η + 1) * q₂ ≤ y
    · let r' := y - ω ^ (η + 1) * q₂
      have hy_decomp : y = ω ^ (η + 1) * q₂ + r' := (Ordinal.add_sub_cancel_of_le hy_tail).symm
      have hr'_lt_r : r' < r := (add_lt_add_iff_left (ω ^ (η + 1) * q₂)).mp
        (by rwa [← hy_decomp, ← hτ_eq])
      let x := ω ^ (η + 1) * q₁ + r'
      have hx_lt : x < σ := hσ_eq ▸ (add_lt_add_iff_left (ω ^ (η + 1) * q₁)).mpr hr'_lt_r
      have hleft : ModOmegaPowEquiv η x y :=
        (ModOmegaPowEquiv.anti hη_le
          (Or.inr ⟨q₁, hq₁, q₂, hq₂, r', hr'_lt_r.trans hr, rfl, hy_decomp⟩))
      have hr'_succ_le : r' + 1 ≤ r := Order.add_one_le_of_lt hr'_lt_r
      have hsub_x : σ - (x + 1) = r - (r' + 1) := sub_eq_of_add_eq (by
        rw [show x + 1 = ω ^ (η + 1) * q₁ + (r' + 1) from add_assoc _ _ _,
          add_assoc, Ordinal.add_sub_cancel_of_le hr'_succ_le, ← hσ_eq])
      have hsub_y : τ - (y + 1) = r - (r' + 1) := sub_eq_of_add_eq (by
        rw [hy_decomp, add_assoc (ω ^ (η + 1) * q₂) r' 1,
          add_assoc, Ordinal.add_sub_cancel_of_le hr'_succ_le, ← hτ_eq])
      exact ⟨x, hx_lt, hleft, by rw [hsub_x, hsub_y]⟩
    · have hy_lt_mul : y < ω ^ (η + 1) * q₂ := lt_of_not_ge hy_tail
      by_cases hy_small : y < ω ^ η
      · have hy_lt_opow : y < ω ^ (η + 1) := hy_small.trans (omega0_opow_lt_add_one η)
        have hy1_lt : y + 1 < ω ^ (η + 1) := add_one_lt_omega0_opow_add_one hy_lt_opow
        refine ⟨y, hy_lt_opow.trans_le hσ_ge, .refl η y, ?_⟩
        rw [sub_eq_of_add_eq (add_of_omega0_opow_le hy1_lt hσ_ge),
          sub_eq_of_add_eq (add_of_omega0_opow_le hy1_lt hτ_ge)]
        exact h_orig.anti hη_le
      · have hy_ge : ω ^ η ≤ y := le_of_not_gt hy_small
        have hne_η : ω ^ η ≠ 0 := opow_ne_zero η omega0_ne_zero
        have hne_η1 : ω ^ (η + 1) ≠ 0 := opow_ne_zero (η + 1) omega0_ne_zero
        let p₂ := y / ω ^ η
        let s := y % ω ^ η
        have hs_lt : s < ω ^ η := mod_lt y hne_η
        have hp₂ : 1 ≤ p₂ := Order.one_le_iff_pos.mpr ((div_pos hne_η).mpr hy_ge)
        let x := ω ^ η * 1 + s
        have hx_lt_opow : x < ω ^ (η + 1) := by
          change ω ^ η * 1 + s < ω ^ (η + 1)
          rw [mul_one]
          exact isPrincipal_add_omega0_opow (η + 1) (omega0_opow_lt_add_one η)
            (hs_lt.trans (omega0_opow_lt_add_one η))
        have hx1_lt : x + 1 < ω ^ (η + 1) := add_one_lt_omega0_opow_add_one hx_lt_opow
        have hleft : ModOmegaPowEquiv η x y :=
          Or.inr ⟨1, le_rfl, p₂, hp₂, s, hs_lt, rfl, (div_add_mod y (ω ^ η)).symm⟩
        let k := y / ω ^ (η + 1)
        let u := y % ω ^ (η + 1)
        have hk_lt : k < q₂ := (lt_mul_iff_div_lt hne_η1).mp hy_lt_mul
        have hqk_pos : 1 ≤ q₂ - k := by
          rw [Order.one_le_iff_pos, lt_sub, add_zero]
          exact hk_lt
        have hu1_lt : u + 1 < ω ^ (η + 1) := add_one_lt_omega0_opow_add_one (mod_lt y hne_η1)
        have hsub_τ : τ - (y + 1) = ω ^ (η + 1) * (q₂ - k) + r := by
          apply sub_eq_of_add_eq
          have hy_div : y + 1 = ω ^ (η + 1) * k + (u + 1) := by rw [← add_assoc, div_add_mod]
          have habsorb :
              (u + 1) + (ω ^ (η + 1) * (q₂ - k) + r) = ω ^ (η + 1) * (q₂ - k) + r :=
            add_of_omega0_opow_le hu1_lt (omega0_opow_le_of_decomp hqk_pos)
          rw [hy_div, add_assoc, habsorb, ← add_assoc, ← mul_add,
            Ordinal.add_sub_cancel_of_le hk_lt.le, ← hτ_eq]
        refine ⟨x, hx_lt_opow.trans_le hσ_ge, hleft, ?_⟩
        rw [sub_eq_of_add_eq (add_of_omega0_opow_le hx1_lt hσ_ge), hsub_τ]
        exact (ModOmegaPowEquiv.anti hη_le
          (Or.inr ⟨q₁, hq₁, q₂ - k, hqk_pos, r, hr, hσ_eq, rfl⟩))

/-- **One-point interval splitting (left-to-right / forth step).** If
`ModOmegaPowEquiv (η + 1) σ τ`, then every cut point `x < σ` can be matched by a cut point `y < τ`
whose lower segment satisfies `ModOmegaPowEquiv η x y` and whose strict upper segment satisfies
`ModOmegaPowEquiv η (σ - (x + 1)) (τ - (y + 1))`. -/
theorem ModOmegaPowEquiv.exists_lt_split_left {η σ τ : Ordinal.{u}}
    (h : ModOmegaPowEquiv (η + 1) σ τ) {x : Ordinal.{u}} (hx : x < σ) :
    ∃ y < τ, ModOmegaPowEquiv η x y ∧ ModOmegaPowEquiv η (σ - (x + 1)) (τ - (y + 1)) := by
  obtain ⟨y, hy, hleft, hright⟩ := h.symm.exists_lt_split_right hx
  exact ⟨y, hy, hleft.symm, hright.symm⟩

end ModOmegaPowEquiv

section GapEquivAndBFEquiv

/-- Gap-wise modulo-`ω ^ ξ` congruence of finite `n`-tuples `a : Fin n → Θ.ToType` and
`b : Fin n → Λ.ToType`: `(a, b)` have the same strict-order type, and all corresponding segments
cut out by the tuples—the whole ordinals `Θ, Λ` when `n = 0`, the initial segments below a minimum
entry, the open intervals `(u, v)` of order type `v - (u + 1)` between order-adjacent entries, and
the final segments `Θ - (u_max + 1)` and `Λ - (v_max + 1)` above a maximum entry—satisfy
`ModOmegaPowEquiv ξ`. -/
structure ModOmegaPowGapEquiv (ξ : Ordinal.{u}) {Θ Λ : Ordinal.{u}} {n : ℕ}
    (a : Fin n → Θ.ToType) (b : Fin n → Λ.ToType) : Prop where
  /-- `a` and `b` have the same strict-order type. -/
  lt_iff : ∀ i j : Fin n, a i < a j ↔ b i < b j
  /-- When `n = 0`, the ambient ordinals `Θ` and `Λ` satisfy `ModOmegaPowEquiv ξ Θ Λ`. -/
  whole_of_isEmpty : IsEmpty (Fin n) → ModOmegaPowEquiv ξ Θ Λ
  /-- The segments strictly below a minimum entry satisfy `ModOmegaPowEquiv ξ`. -/
  min_gap : ∀ i : Fin n, (∀ k : Fin n, a i ≤ a k) →
    ModOmegaPowEquiv ξ (a i : Ordinal) (b i : Ordinal)
  /-- The open segments strictly between order-adjacent entries satisfy `ModOmegaPowEquiv ξ`. -/
  adj_gap : ∀ i j : Fin n, a i < a j → (∀ k : Fin n, ¬ (a i < a k ∧ a k < a j)) →
    ModOmegaPowEquiv ξ
      ((a j : Ordinal) - ((a i : Ordinal) + 1))
      ((b j : Ordinal) - ((b i : Ordinal) + 1))
  /-- The upper segments strictly above a maximum entry satisfy `ModOmegaPowEquiv ξ`. -/
  max_gap : ∀ i : Fin n, (∀ k : Fin n, a k ≤ a i) →
    ModOmegaPowEquiv ξ (Θ - ((a i : Ordinal) + 1)) (Λ - ((b i : Ordinal) + 1))

/-- Unfolded characterization of `Ordinal.ModOmegaPowGapEquiv`. -/
@[grind =]
theorem modOmegaPowGapEquiv_iff {ξ : Ordinal.{u}} {Θ Λ : Ordinal.{u}} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} :
    ModOmegaPowGapEquiv ξ a b ↔
      (∀ i j : Fin n, a i < a j ↔ b i < b j) ∧
      (IsEmpty (Fin n) → ModOmegaPowEquiv ξ Θ Λ) ∧
      (∀ i : Fin n, (∀ k : Fin n, a i ≤ a k) →
        ModOmegaPowEquiv ξ (a i : Ordinal) (b i : Ordinal)) ∧
      (∀ i j : Fin n, a i < a j → (∀ k : Fin n, ¬ (a i < a k ∧ a k < a j)) →
        ModOmegaPowEquiv ξ
          ((a j : Ordinal) - ((a i : Ordinal) + 1))
          ((b j : Ordinal) - ((b i : Ordinal) + 1))) ∧
      (∀ i : Fin n, (∀ k : Fin n, a k ≤ a i) →
        ModOmegaPowEquiv ξ (Θ - ((a i : Ordinal) + 1)) (Λ - ((b i : Ordinal) + 1))) :=
  ⟨fun h ↦ ⟨h.lt_iff, h.whole_of_isEmpty, h.min_gap, h.adj_gap, h.max_gap⟩, fun ⟨h1, h2, h3, h4,
    h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

private lemma toType_coe_lt_coe {o : Ordinal.{u}} {x y : o.ToType} :
    (x : Ordinal) < (y : Ordinal) ↔ x < y :=
  ToType.mk.symm.lt_iff_lt

private lemma toType_coe_le_coe {o : Ordinal.{u}} {x y : o.ToType} :
    (x : Ordinal) ≤ (y : Ordinal) ↔ x ≤ y :=
  ToType.mk.symm.le_iff_le

@[local simp]
private lemma toType_coe_inj {o : Ordinal.{u}} {x y : o.ToType} :
    (x : Ordinal) = (y : Ordinal) ↔ x = y :=
  ⟨fun h ↦ ToType.mk.symm.injective (Subtype.ext h), fun h ↦ h ▸ rfl⟩

@[local simp]
private lemma toType_coe_lt {o : Ordinal.{u}} (x : o.ToType) : (x : Ordinal) < o :=
  x.toOrd.property

private lemma toType_coe_mk {o α : Ordinal.{u}} (hα : α < o) :
    ((ToType.mk ⟨α, hα⟩ : o.ToType) : Ordinal) = α := by
  change (ToType.mk.symm (ToType.mk ⟨α, hα⟩)).val = α
  rw [OrderIso.symm_apply_apply]

namespace ModOmegaPowGapEquiv

/-- Every tuple is `ω ^ ξ`-gap congruent to itself. -/
@[refl, simp]
theorem refl (ξ : Ordinal.{u}) {Θ : Ordinal.{u}} {n : ℕ} (a : Fin n → Θ.ToType) :
    ModOmegaPowGapEquiv ξ a a :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ .refl ξ Θ, fun _ _ ↦ .refl ξ _, fun _ _ _ _ ↦ .refl ξ _,
    fun _ _ ↦ .refl ξ _⟩

/-- `ModOmegaPowGapEquiv` preserves `≤` comparisons between entries. -/
theorem le_iff {ξ : Ordinal.{u}} {Θ Λ : Ordinal.{u}} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} (h : ModOmegaPowGapEquiv ξ a b)
    (i j : Fin n) : a i ≤ a j ↔ b i ≤ b j := by
  rw [← not_lt, ← not_lt, h.lt_iff j i]

/-- `ModOmegaPowGapEquiv` preserves `=` comparisons between entries. -/
theorem eq_iff {ξ : Ordinal.{u}} {Θ Λ : Ordinal.{u}} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} (h : ModOmegaPowGapEquiv ξ a b)
    (i j : Fin n) : a i = a j ↔ b i = b j := by
  rw [le_antisymm_iff, le_antisymm_iff, h.le_iff i j, h.le_iff j i]

/-- `ModOmegaPowGapEquiv ξ` is symmetric across `(Θ, a)` and `(Λ, b)`. -/
@[symm]
theorem symm {ξ : Ordinal.{u}} {Θ Λ : Ordinal.{u}} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} (h : ModOmegaPowGapEquiv ξ a b) :
    ModOmegaPowGapEquiv ξ b a :=
  ⟨fun i j ↦ (h.lt_iff i j).symm, fun hemp ↦ (h.whole_of_isEmpty hemp).symm,
    fun i hmin ↦ (h.min_gap i fun k ↦ (h.le_iff i k).mpr (hmin k)).symm,
    fun i j hij hadj ↦ (h.adj_gap i j ((h.lt_iff i j).mpr hij) fun k hk ↦
      hadj k ⟨(h.lt_iff i k).mp hk.1, (h.lt_iff k j).mp hk.2⟩).symm,
    fun i hmax ↦ (h.max_gap i fun k ↦ (h.le_iff k i).mpr (hmax k)).symm⟩

/-- Downward monotonicity of `ModOmegaPowGapEquiv` in the exponent `ξ`. -/
theorem anti {β ξ : Ordinal.{u}} {Θ Λ : Ordinal.{u}} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} (hβξ : β ≤ ξ)
    (h : ModOmegaPowGapEquiv ξ a b) : ModOmegaPowGapEquiv β a b :=
  ⟨h.lt_iff, fun hemp ↦ (h.whole_of_isEmpty hemp).anti hβξ,
    fun i hi ↦ (h.min_gap i hi).anti hβξ,
    fun i j hij hadj ↦ (h.adj_gap i j hij hadj).anti hβξ,
    fun i hi ↦ (h.max_gap i hi).anti hβξ⟩

end ModOmegaPowGapEquiv

/-- On the empty tuples `Fin.elim0`, `ModOmegaPowGapEquiv ξ` reduces to `ModOmegaPowEquiv ξ Θ Λ`. -/
@[simp, grind =]
theorem modOmegaPowGapEquiv_elim0_iff {ξ Θ Λ : Ordinal.{u}} :
    ModOmegaPowGapEquiv ξ (Fin.elim0 : Fin 0 → Θ.ToType) (Fin.elim0 : Fin 0 → Λ.ToType) ↔
      ModOmegaPowEquiv ξ Θ Λ :=
  ⟨fun h ↦ h.whole_of_isEmpty inferInstance,
    fun h ↦ ⟨fun i ↦ i.elim0, fun _ ↦ h, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩

/-- Lifts `ModOmegaPowEquiv ξ σ τ` to `ModOmegaPowGapEquiv ξ` on the empty tuples. -/
theorem ModOmegaPowGapEquiv.elim0 {ξ σ τ : Ordinal.{u}} (h : ModOmegaPowEquiv ξ σ τ) :
    ModOmegaPowGapEquiv ξ (Fin.elim0 : Fin 0 → σ.ToType) (Fin.elim0 : Fin 0 → τ.ToType) :=
  modOmegaPowGapEquiv_elim0_iff.mpr h

private lemma snoc_lt_iff_of_pointwise {Θ Λ : Ordinal.{u}} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType}
    (hab : ∀ i j, a i < a j ↔ b i < b j) {x : Θ.ToType} {y : Λ.ToType}
    (hbelow : ∀ k, a k < x ↔ b k < y) (habove : ∀ k, x < a k ↔ y < b k)
    (p q : Fin (n + 1)) :
    (Fin.snoc a x : Fin (n + 1) → Θ.ToType) p <
        (Fin.snoc a x : Fin (n + 1) → Θ.ToType) q ↔
      (Fin.snoc b y : Fin (n + 1) → Λ.ToType) p <
        (Fin.snoc b y : Fin (n + 1) → Λ.ToType) q := by
  cases p using Fin.lastCases <;> cases q using Fin.lastCases <;>
    simp only [Fin.snoc_last, Fin.snoc_castSucc, lt_irrefl]
  · exact habove _
  · exact hbelow _
  · exact hab _ _

/-- Locates a point `x` relative to a nonempty tuple `a : Fin (m + 1) → Θ.ToType`: either
`x = a i₀`, `x` lies strictly below the minimum of `a`, `x` lies strictly above the maximum of `a`,
or `x` lies strictly between an order-adjacent pair `a i_lo < x < a i_hi`. -/
private lemma locate_in_nonempty_tuple {Θ : Ordinal.{u}} {m : ℕ}
    (a : Fin (m + 1) → Θ.ToType) (x : Θ.ToType) :
    (∃ i₀, x = a i₀) ∨
    (∃ i_hi, (∀ k, x < a k) ∧ (∀ k, a i_hi ≤ a k)) ∨
    (∃ i_lo, (∀ k, a k < x) ∧ (∀ k, a k ≤ a i_lo)) ∨
    (∃ i_lo i_hi, a i_lo < x ∧ x < a i_hi ∧
      (∀ k, a k < x → a k ≤ a i_lo) ∧ (∀ k, x < a k → a i_hi ≤ a k) ∧
      (∀ k, ¬ (a i_lo < a k ∧ a k < a i_hi))) := by
  classical
  by_cases hdup : ∃ i, x = a i
  · exact Or.inl hdup
  push Not at hdup
  have hlt_or_gt : ∀ k, a k < x ∨ x < a k := fun k ↦ (hdup k).symm.lt_or_gt
  by_cases hL : ∃ k, a k < x
  · obtain ⟨i_lo, hi_lo_mem, hi_lo_max⟩ :=
      (Finset.univ.filter fun k ↦ a k < x).exists_max_image a
        (by simpa [Finset.Nonempty] using hL)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_lo_mem hi_lo_max
    by_cases hU : ∃ k, x < a k
    · obtain ⟨i_hi, hi_hi_mem, hi_hi_min⟩ :=
        (Finset.univ.filter fun k ↦ x < a k).exists_min_image a
          (by simpa [Finset.Nonempty] using hU)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_hi_mem hi_hi_min
      refine Or.inr (Or.inr (Or.inr ⟨i_lo, i_hi, hi_lo_mem, hi_hi_mem, hi_lo_max, hi_hi_min, ?_⟩))
      rintro k ⟨hk1, hk2⟩
      rcases hlt_or_gt k with hk | hk
      · exact hk1.not_ge (hi_lo_max k hk)
      · exact hk2.not_ge (hi_hi_min k hk)
    · push Not at hU
      have ha_all_lt : ∀ k, a k < x := fun k ↦ (hlt_or_gt k).resolve_right (hU k).not_gt
      exact Or.inr (Or.inr (Or.inl ⟨i_lo, ha_all_lt, fun k ↦ hi_lo_max k (ha_all_lt k)⟩))
  · push Not at hL
    have hx_all_lt : ∀ k, x < a k := fun k ↦ (hlt_or_gt k).resolve_left (hL k).not_gt
    obtain ⟨i_hi, -, hi_hi_min⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
    exact Or.inr (Or.inl ⟨i_hi, hx_all_lt, fun k ↦ hi_hi_min k (Finset.mem_univ k)⟩)

private lemma ModOmegaPowGapEquiv.snoc_eq {ξ Θ Λ : Ordinal.{u}} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} (h : ModOmegaPowGapEquiv ξ a b)
    (i₀ : Fin n) : ModOmegaPowGapEquiv ξ (Fin.snoc a (a i₀)) (Fin.snoc b (b i₀)) := by
  let idx : Fin (n + 1) → Fin n := Fin.snoc id i₀
  have ha_idx : ∀ p, (Fin.snoc a (a i₀) : Fin (n + 1) → Θ.ToType) p = a (idx p) := fun p ↦ by
    cases p using Fin.lastCases <;> simp [idx]
  have hb_idx : ∀ p, (Fin.snoc b (b i₀) : Fin (n + 1) → Λ.ToType) p = b (idx p) := fun p ↦ by
    cases p using Fin.lastCases <;> simp [idx]
  refine ⟨fun p q ↦ by rw [ha_idx, ha_idx, hb_idx, hb_idx]; exact h.lt_iff _ _,
    fun hemp ↦ isEmptyElim (hemp.false (Fin.last n)),
    fun p hmin ↦ ?_, fun p q hpq hadj ↦ ?_, fun p hmax ↦ ?_⟩
  · rw [ha_idx, hb_idx]
    exact h.min_gap (idx p) fun k ↦ by simpa [ha_idx, idx] using hmin k.castSucc
  · rw [ha_idx p, hb_idx p, ha_idx q, hb_idx q]
    exact h.adj_gap (idx p) (idx q) (by simpa [ha_idx] using hpq) fun k hk ↦
      hadj k.castSucc (by simpa [ha_idx, idx] using hk)
  · rw [ha_idx, hb_idx]
    exact h.max_gap (idx p) fun k ↦ by simpa [ha_idx, idx] using hmax k.castSucc

private lemma between_below_above_iff {Θ Λ : Ordinal.{u}} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} {ξ : Ordinal.{u}}
    (h : ModOmegaPowGapEquiv ξ a b) {x : Θ.ToType} {y : Λ.ToType} {i_lo i_hi : Fin n}
    (h_ne : ∀ k, x ≠ a k) (hmax_lo : ∀ k, a k < x → a k ≤ a i_lo)
    (hmin_hi : ∀ k, x < a k → a i_hi ≤ a k) (hy_lo : b i_lo < y) (hy_hi : y < b i_hi) :
    (∀ k, a k < x ↔ b k < y) ∧ (∀ k, x < a k ↔ y < b k) := by
  refine ⟨fun k ↦ ⟨fun hk ↦ ((h.le_iff k i_lo).mp (hmax_lo k hk)).trans_lt hy_lo, fun hk ↦ ?_⟩,
    fun k ↦ ⟨fun hk ↦ hy_hi.trans_le ((h.le_iff i_hi k).mp (hmin_hi k hk)), fun hk ↦ ?_⟩⟩
  · rcases (h_ne k).symm.lt_or_gt with hk' | hk'
    · exact hk'
    · exact absurd (((h.le_iff i_hi k).mp (hmin_hi k hk')).trans_lt hk) hy_hi.not_gt
  · rcases (h_ne k).symm.lt_or_gt with hk' | hk'
    · exact absurd (hk.trans_le ((h.le_iff k i_lo).mp (hmax_lo k hk'))) hy_lo.not_gt
    · exact hk'

/-- **Tuple one-point extension at exponent `0` (forth step).** If `(a, b)` satisfies
`ModOmegaPowGapEquiv 0 a b`, then every `x : Θ.ToType` is matched by some `y : Λ.ToType` giving
`(Fin.snoc a x, Fin.snoc b y)` the same strict-order type. -/
theorem ModOmegaPowGapEquiv.exists_snoc_lt_zero_left {Θ Λ : Ordinal.{u}} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} (h : ModOmegaPowGapEquiv 0 a b)
    (x : Θ.ToType) :
    ∃ y : Λ.ToType, ∀ p q : Fin (n + 1),
      (Fin.snoc a x : Fin (n + 1) → Θ.ToType) p < (Fin.snoc a x : Fin (n + 1) → Θ.ToType) q ↔
        (Fin.snoc b y : Fin (n + 1) → Λ.ToType) p < (Fin.snoc b y : Fin (n + 1) → Λ.ToType) q := by
  cases n with
  | zero =>
    have hΘ : Θ ≠ 0 := (bot_le.trans_lt (toType_coe_lt x)).ne'
    have hΛ : 0 < Λ := pos_iff_ne_zero.mpr
      (mt (modOmegaPowEquiv_zero_iff.mp (h.whole_of_isEmpty inferInstance)).mpr hΘ)
    refine ⟨ToType.mk ⟨0, hΛ⟩, fun p q ↦ ?_⟩
    cases p using Fin.lastCases with
    | cast i => exact i.elim0
    | last => cases q using Fin.lastCases with
      | cast j => exact j.elim0
      | last => simp
  | succ m =>
    rcases locate_in_nonempty_tuple a x with
      ⟨i₀, rfl⟩ | ⟨i_hi, hx_lt, hmin_hi⟩ | ⟨i_lo, ha_lt, hmax_lo⟩ |
      ⟨i_lo, i_hi, hi_lo, hi_hi, hmax_lo, hmin_hi, hadj⟩
    · exact ⟨b i₀, (h.snoc_eq i₀).lt_iff⟩
    · have ha_pos : 0 < (a i_hi : Ordinal) :=
        bot_le.trans_lt (toType_coe_lt_coe.mpr (hx_lt i_hi))
      have hb_pos : 0 < (b i_hi : Ordinal) := pos_iff_ne_zero.mpr
        (mt (modOmegaPowEquiv_zero_iff.mp (h.min_gap i_hi hmin_hi)).mpr ha_pos.ne')
      let y : Λ.ToType := ToType.mk ⟨0, hb_pos.trans (toType_coe_lt _)⟩
      have hy_hi : y < b i_hi := by rw [← toType_coe_lt_coe, toType_coe_mk]; exact hb_pos
      exact ⟨y, snoc_lt_iff_of_pointwise h.lt_iff
        (fun k ↦ iff_of_false (hx_lt k).not_gt
          (hy_hi.trans_le ((h.le_iff i_hi k).mp (hmin_hi k))).not_gt)
        (fun k ↦ iff_of_true (hx_lt k) (hy_hi.trans_le ((h.le_iff i_hi k).mp (hmin_hi k))))⟩
    · have ha_pos : 0 < Θ - ((a i_lo : Ordinal) + 1) := lt_sub.mpr (by
        rw [add_zero]
        exact (Order.add_one_le_of_lt (toType_coe_lt_coe.mpr (ha_lt i_lo))).trans_lt
          (toType_coe_lt x))
      have hb_lt : (b i_lo : Ordinal) + 1 < Λ := by
        simpa [lt_sub] using pos_iff_ne_zero.mpr
          (mt (modOmegaPowEquiv_zero_iff.mp (h.max_gap i_lo hmax_lo)).mpr ha_pos.ne')
      let y : Λ.ToType := ToType.mk ⟨(b i_lo : Ordinal) + 1, hb_lt⟩
      have hy_lo : b i_lo < y := by rw [← toType_coe_lt_coe, toType_coe_mk]; exact lt_add_one _
      exact ⟨y, snoc_lt_iff_of_pointwise h.lt_iff
        (fun k ↦ iff_of_true (ha_lt k) (((h.le_iff k i_lo).mp (hmax_lo k)).trans_lt hy_lo))
        (fun k ↦ iff_of_false (ha_lt k).not_gt
          (((h.le_iff k i_lo).mp (hmax_lo k)).trans_lt hy_lo).not_gt)⟩
    · have ha_pos : 0 < (a i_hi : Ordinal) - ((a i_lo : Ordinal) + 1) := lt_sub.mpr (by
        rw [add_zero]
        exact (Order.add_one_le_of_lt (toType_coe_lt_coe.mpr hi_lo)).trans_lt
          (toType_coe_lt_coe.mpr hi_hi))
      have hb_lt : (b i_lo : Ordinal) + 1 < (b i_hi : Ordinal) := by
        simpa [lt_sub] using pos_iff_ne_zero.mpr
          (mt (modOmegaPowEquiv_zero_iff.mp
            (h.adj_gap i_lo i_hi (hi_lo.trans hi_hi) hadj)).mpr ha_pos.ne')
      let y : Λ.ToType := ToType.mk ⟨(b i_lo : Ordinal) + 1, hb_lt.trans (toType_coe_lt _)⟩
      have hy_lo : b i_lo < y := by rw [← toType_coe_lt_coe, toType_coe_mk]; exact lt_add_one _
      have hy_hi : y < b i_hi := by rw [← toType_coe_lt_coe, toType_coe_mk]; exact hb_lt
      have hne : ∀ k, x ≠ a k := fun k hxeq ↦ by
        subst hxeq
        exact hadj k ⟨hi_lo, hi_hi⟩
      obtain ⟨hbel, habv⟩ := between_below_above_iff h hne hmax_lo hmin_hi hy_lo hy_hi
      exact ⟨y, snoc_lt_iff_of_pointwise h.lt_iff hbel habv⟩

private lemma ModOmegaPowGapEquiv.exists_snoc_below_min {η Θ Λ : Ordinal.{u}} {m : ℕ}
    {a : Fin (m + 1) → Θ.ToType} {b : Fin (m + 1) → Λ.ToType}
    (h : ModOmegaPowGapEquiv (η + 1) a b) {x : Θ.ToType} {i_hi : Fin (m + 1)}
    (hx_lt : ∀ k, x < a k) (hmin_hi : ∀ k, a i_hi ≤ a k) :
    ∃ y : Λ.ToType, ModOmegaPowGapEquiv η (Fin.snoc a x) (Fin.snoc b y) := by
  obtain ⟨β_y, hβy_lt, hleft_gap, hright_gap⟩ :=
    (h.min_gap i_hi hmin_hi).exists_lt_split_left (toType_coe_lt_coe.mpr (hx_lt i_hi))
  let y : Λ.ToType := ToType.mk ⟨β_y, hβy_lt.trans (toType_coe_lt _)⟩
  have hy_coe : (y : Ordinal) = β_y := toType_coe_mk _
  have hy_hi : y < b i_hi := by rw [← toType_coe_lt_coe, hy_coe]; exact hβy_lt
  refine ⟨y, snoc_lt_iff_of_pointwise h.lt_iff
    (fun k ↦ iff_of_false (hx_lt k).not_gt
      (hy_hi.trans_le ((h.le_iff i_hi k).mp (hmin_hi k))).not_gt)
    (fun k ↦ iff_of_true (hx_lt k) (hy_hi.trans_le ((h.le_iff i_hi k).mp (hmin_hi k)))),
    fun hemp ↦ isEmptyElim (hemp.false (Fin.last _)),
    fun p hmin ↦ ?_, fun p q hpq hadj' ↦ ?_, fun p hmax ↦ ?_⟩
  · cases p using Fin.lastCases with
    | cast i => exact absurd (hmin (Fin.last _)) (by simpa using hx_lt i)
    | last => simpa [hy_coe] using hleft_gap
  · cases p using Fin.lastCases <;> cases q using Fin.lastCases
    · simp at hpq
    · rename_i j
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hpq ⊢
      have hj_eq : a j = a i_hi := le_antisymm
        (by_contra fun hnot ↦
          hadj' i_hi.castSucc ⟨by simpa using hx_lt i_hi, by simpa using lt_of_not_ge hnot⟩)
        (hmin_hi j)
      simpa [hj_eq, (h.eq_iff j i_hi).mp hj_eq, hy_coe] using hright_gap
    · rename_i i
      exact absurd (by simpa using hpq : a i < x) (hx_lt i).not_gt
    · rename_i i j
      simp only [Fin.snoc_castSucc] at hpq ⊢
      exact (h.adj_gap i j hpq fun k hk ↦ hadj' k.castSucc (by simpa using hk)).anti le_self_add
  · cases p using Fin.lastCases with
    | last => exact absurd (hmax i_hi.castSucc) (by simpa using hx_lt i_hi)
    | cast i => simpa using (h.max_gap i fun k ↦ by simpa using hmax k.castSucc).anti le_self_add

private lemma ModOmegaPowGapEquiv.exists_snoc_above_max {η Θ Λ : Ordinal.{u}} {m : ℕ}
    {a : Fin (m + 1) → Θ.ToType} {b : Fin (m + 1) → Λ.ToType}
    (h : ModOmegaPowGapEquiv (η + 1) a b) {x : Θ.ToType} {i_lo : Fin (m + 1)}
    (ha_lt : ∀ k, a k < x) (hmax_lo : ∀ k, a k ≤ a i_lo) :
    ∃ y : Λ.ToType, ModOmegaPowGapEquiv η (Fin.snoc a x) (Fin.snoc b y) := by
  have hx_ge_lo : (a i_lo : Ordinal) + 1 ≤ (x : Ordinal) :=
    Order.add_one_le_of_lt (toType_coe_lt_coe.mpr (ha_lt i_lo))
  have hδx_lt : (x : Ordinal) - ((a i_lo : Ordinal) + 1) < Θ - ((a i_lo : Ordinal) + 1) := by
    rw [lt_sub, Ordinal.add_sub_cancel_of_le hx_ge_lo]
    exact toType_coe_lt x
  obtain ⟨δ_y, hδy_lt, hleft_gap, hright_gap⟩ :=
    (h.max_gap i_lo hmax_lo).exists_lt_split_left hδx_lt
  let y : Λ.ToType := ToType.mk ⟨((b i_lo : Ordinal) + 1) + δ_y, lt_sub.mp hδy_lt⟩
  have hy_coe : (y : Ordinal) = ((b i_lo : Ordinal) + 1) + δ_y := toType_coe_mk _
  have hy_lo : b i_lo < y := by
    rw [← toType_coe_lt_coe, hy_coe]
    exact (lt_add_one (b i_lo : Ordinal)).trans_le le_self_add
  refine ⟨y, snoc_lt_iff_of_pointwise h.lt_iff
    (fun k ↦ iff_of_true (ha_lt k) (((h.le_iff k i_lo).mp (hmax_lo k)).trans_lt hy_lo))
    (fun k ↦ iff_of_false (ha_lt k).not_gt
      (((h.le_iff k i_lo).mp (hmax_lo k)).trans_lt hy_lo).not_gt),
    fun hemp ↦ isEmptyElim (hemp.false (Fin.last _)),
    fun p hmin ↦ ?_, fun p q hpq hadj' ↦ ?_, fun p hmax ↦ ?_⟩
  · cases p using Fin.lastCases with
    | last => exact absurd (hmin i_lo.castSucc) (by simpa using ha_lt i_lo)
    | cast i => simpa using (h.min_gap i fun k ↦ by simpa using hmin k.castSucc).anti le_self_add
  · cases p using Fin.lastCases <;> cases q using Fin.lastCases
    · simp at hpq
    · rename_i j
      exact absurd (by simpa using hpq : x < a j) (ha_lt j).not_gt
    · rename_i i
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hpq ⊢
      have hi_eq : a i = a i_lo := le_antisymm (hmax_lo i)
        (by_contra fun hnot ↦
          hadj' i_lo.castSucc ⟨by simpa using lt_of_not_ge hnot, by simpa using ha_lt i_lo⟩)
      rw [hi_eq, (h.eq_iff i i_lo).mp hi_eq, hy_coe, add_sub_cancel]
      exact hleft_gap
    · rename_i i j
      simp only [Fin.snoc_castSucc] at hpq ⊢
      exact (h.adj_gap i j hpq fun k hk ↦ hadj' k.castSucc (by simpa using hk)).anti le_self_add
  · cases p using Fin.lastCases with
    | cast i => exact absurd (hmax (Fin.last _)) (by simpa using ha_lt i)
    | last =>
      simp only [Fin.snoc_last, hy_coe]
      have hx_sub :
          Θ - ((a i_lo : Ordinal) + 1) - (((x : Ordinal) - ((a i_lo : Ordinal) + 1)) + 1) =
            Θ - ((x : Ordinal) + 1) := by
        rw [sub_sub, ← add_assoc, Ordinal.add_sub_cancel_of_le hx_ge_lo]
      have hy_sub :
          Λ - ((b i_lo : Ordinal) + 1) - (δ_y + 1) =
            Λ - ((((b i_lo : Ordinal) + 1) + δ_y) + 1) := by
        rw [sub_sub, ← add_assoc]
      rwa [← hx_sub, ← hy_sub]

private lemma ModOmegaPowGapEquiv.exists_snoc_between_adj {η Θ Λ : Ordinal.{u}} {m : ℕ}
    {a : Fin (m + 1) → Θ.ToType} {b : Fin (m + 1) → Λ.ToType}
    (h : ModOmegaPowGapEquiv (η + 1) a b) {x : Θ.ToType} {i_lo i_hi : Fin (m + 1)}
    (hi_lo : a i_lo < x) (hi_hi : x < a i_hi)
    (hmax_lo : ∀ k, a k < x → a k ≤ a i_lo) (hmin_hi : ∀ k, x < a k → a i_hi ≤ a k)
    (hadj : ∀ k, ¬ (a i_lo < a k ∧ a k < a i_hi)) :
    ∃ y : Λ.ToType, ModOmegaPowGapEquiv η (Fin.snoc a x) (Fin.snoc b y) := by
  have hx_ge_lo : (a i_lo : Ordinal) + 1 ≤ (x : Ordinal) :=
    Order.add_one_le_of_lt (toType_coe_lt_coe.mpr hi_lo)
  have hδx_lt :
      (x : Ordinal) - ((a i_lo : Ordinal) + 1) <
        (a i_hi : Ordinal) - ((a i_lo : Ordinal) + 1) := by
    rw [lt_sub, Ordinal.add_sub_cancel_of_le hx_ge_lo]
    exact toType_coe_lt_coe.mpr hi_hi
  obtain ⟨δ_y, hδy_lt, hleft_gap, hright_gap⟩ :=
    (h.adj_gap i_lo i_hi (hi_lo.trans hi_hi) hadj).exists_lt_split_left hδx_lt
  have hβy_lt_hi : ((b i_lo : Ordinal) + 1) + δ_y < (b i_hi : Ordinal) := lt_sub.mp hδy_lt
  let y : Λ.ToType :=
    ToType.mk ⟨((b i_lo : Ordinal) + 1) + δ_y, hβy_lt_hi.trans (toType_coe_lt _)⟩
  have hy_coe : (y : Ordinal) = ((b i_lo : Ordinal) + 1) + δ_y := toType_coe_mk _
  have hy_lo : b i_lo < y := by
    rw [← toType_coe_lt_coe, hy_coe]
    exact (lt_add_one (b i_lo : Ordinal)).trans_le le_self_add
  have hy_hi : y < b i_hi := by rw [← toType_coe_lt_coe, hy_coe]; exact hβy_lt_hi
  have hne : ∀ k, x ≠ a k := fun k hxeq ↦ by subst hxeq; exact hadj k ⟨hi_lo, hi_hi⟩
  obtain ⟨hbel, habv⟩ := between_below_above_iff h hne hmax_lo hmin_hi hy_lo hy_hi
  refine ⟨y, snoc_lt_iff_of_pointwise h.lt_iff hbel habv,
    fun hemp ↦ isEmptyElim (hemp.false (Fin.last _)),
    fun p hmin ↦ ?_, fun p q hpq hadj' ↦ ?_, fun p hmax ↦ ?_⟩
  · cases p using Fin.lastCases with
    | last => exact absurd (hmin i_lo.castSucc) (by simpa using hi_lo)
    | cast i => simpa using (h.min_gap i fun k ↦ by simpa using hmin k.castSucc).anti le_self_add
  · cases p using Fin.lastCases <;> cases q using Fin.lastCases
    · simp at hpq
    · rename_i j
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hpq ⊢
      have hj_eq : a j = a i_hi := le_antisymm
        (by_contra fun hnot ↦
          hadj' i_hi.castSucc ⟨by simpa using hi_hi, by simpa using lt_of_not_ge hnot⟩)
        (hmin_hi j hpq)
      rw [hj_eq, (h.eq_iff j i_hi).mp hj_eq, hy_coe]
      have hx_sub :
          (a i_hi : Ordinal) - ((a i_lo : Ordinal) + 1) -
              (((x : Ordinal) - ((a i_lo : Ordinal) + 1)) + 1) =
            (a i_hi : Ordinal) - ((x : Ordinal) + 1) := by
        rw [sub_sub, ← add_assoc, Ordinal.add_sub_cancel_of_le hx_ge_lo]
      have hy_sub :
          (b i_hi : Ordinal) - ((b i_lo : Ordinal) + 1) - (δ_y + 1) =
            (b i_hi : Ordinal) - ((((b i_lo : Ordinal) + 1) + δ_y) + 1) := by
        rw [sub_sub, ← add_assoc]
      rwa [← hx_sub, ← hy_sub]
    · rename_i i
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hpq ⊢
      have hi_eq : a i = a i_lo := le_antisymm (hmax_lo i hpq)
        (by_contra fun hnot ↦
          hadj' i_lo.castSucc ⟨by simpa using lt_of_not_ge hnot, by simpa using hi_lo⟩)
      rw [hi_eq, (h.eq_iff i i_lo).mp hi_eq, hy_coe, add_sub_cancel]
      exact hleft_gap
    · rename_i i j
      simp only [Fin.snoc_castSucc] at hpq ⊢
      exact (h.adj_gap i j hpq fun k hk ↦ hadj' k.castSucc (by simpa using hk)).anti le_self_add
  · cases p using Fin.lastCases with
    | last => exact absurd (hmax i_hi.castSucc) (by simpa using hi_hi)
    | cast i => simpa using (h.max_gap i fun k ↦ by simpa using hmax k.castSucc).anti le_self_add

/-- **Tuple one-point extension at successor exponent (forth step).** If `(a, b)` satisfies
`ModOmegaPowGapEquiv (η + 1) a b`, then every `x : Θ.ToType` is matched by some `y : Λ.ToType`
such that `ModOmegaPowGapEquiv η (Fin.snoc a x) (Fin.snoc b y)`. -/
theorem ModOmegaPowGapEquiv.exists_snoc_left {η Θ Λ : Ordinal.{u}} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} (h : ModOmegaPowGapEquiv (η + 1) a b)
    (x : Θ.ToType) :
    ∃ y : Λ.ToType, ModOmegaPowGapEquiv η (Fin.snoc a x) (Fin.snoc b y) := by
  cases n with
  | zero =>
    obtain ⟨β_y, hβ_y, hlow, hup⟩ :=
      (h.whole_of_isEmpty inferInstance).exists_lt_split_left (toType_coe_lt x)
    let y : Λ.ToType := ToType.mk ⟨β_y, hβ_y⟩
    refine ⟨y, fun p q ↦ ?_, fun hemp ↦ isEmptyElim (hemp.false 0),
      fun p _ ↦ ?_, fun p q hpq _ ↦ ?_, fun p _ ↦ ?_⟩
    · cases p using Fin.lastCases with
      | cast i => exact i.elim0
      | last => cases q using Fin.lastCases with
        | cast j => exact j.elim0
        | last => simp
    · cases p using Fin.lastCases with
      | cast i => exact i.elim0
      | last => simp only [Fin.snoc_last, y, toType_coe_mk]; exact hlow
    · cases p using Fin.lastCases with
      | cast i => exact i.elim0
      | last => cases q using Fin.lastCases with
        | cast j => exact j.elim0
        | last => exact False.elim (lt_irrefl _ hpq)
    · cases p using Fin.lastCases with
      | cast i => exact i.elim0
      | last => simp only [Fin.snoc_last, y, toType_coe_mk]; exact hup
  | succ m =>
    rcases locate_in_nonempty_tuple a x with
      ⟨i₀, rfl⟩ | ⟨_, hx_lt, hmin_hi⟩ | ⟨_, ha_lt, hmax_lo⟩ |
      ⟨_, _, hi_lo, hi_hi, hmax_lo, hmin_hi, hadj⟩
    · exact ⟨b i₀, (h.snoc_eq i₀).anti le_self_add⟩
    · exact h.exists_snoc_below_min hx_lt hmin_hi
    · exact h.exists_snoc_above_max ha_lt hmax_lo
    · exact h.exists_snoc_between_adj hi_lo hi_hi hmax_lo hmin_hi hadj

/-- **Tuple one-point extension at successor exponent (back step).** If `(a, b)` satisfies
`ModOmegaPowGapEquiv (η + 1) a b`, then every `y : Λ.ToType` is matched by some `x : Θ.ToType`
such that `ModOmegaPowGapEquiv η (Fin.snoc a x) (Fin.snoc b y)`. -/
theorem ModOmegaPowGapEquiv.exists_snoc_right {η Θ Λ : Ordinal.{u}} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} (h : ModOmegaPowGapEquiv (η + 1) a b)
    (y : Λ.ToType) :
    ∃ x : Θ.ToType, ModOmegaPowGapEquiv η (Fin.snoc a x) (Fin.snoc b y) := by
  obtain ⟨x, hx⟩ := h.symm.exists_snoc_left y
  exact ⟨x, hx.symm⟩

section StrictOrderBF

variable {ξ Θ Λ : Ordinal.{u}}

/-- **Transfinite back-and-forth criterion for ordinal tuples (`Language.strictOrder`, sharp rank
`1 + ξ`).** If `a : Fin n → Θ.ToType` and `b : Fin n → Λ.ToType` are `ω ^ ξ`-gap congruent, then
`a` and `b` are back-and-forth equivalent at depth `1 + ξ` over `Language.strictOrder`. -/
theorem ModOmegaPowGapEquiv.bfEquiv_one_add_strictOrder {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} (h : ModOmegaPowGapEquiv ξ a b)
    [Language.Structure Language.strictOrder Θ.ToType]
    [StrictOrderedStructure Language.strictOrder Θ.ToType]
    [Language.Structure Language.strictOrder Λ.ToType]
    [StrictOrderedStructure Language.strictOrder Λ.ToType] :
    BFEquiv (L := Language.strictOrder) (1 + ξ) n a b := by
  induction ξ using Ordinal.limitRecOn generalizing n with
  | zero =>
    rw [add_zero, BFEquiv.one]
    refine ⟨(sameAtomicType_strictOrder_iff_lt a b).mpr h.lt_iff, fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, hy⟩ := h.exists_snoc_lt_zero_left x
      exact ⟨y, (sameAtomicType_strictOrder_iff_lt _ _).mpr hy⟩
    · obtain ⟨x, hx⟩ := h.symm.exists_snoc_lt_zero_left y
      exact ⟨x, (sameAtomicType_strictOrder_iff_lt _ _).mpr fun p q ↦ (hx p q).symm⟩
  | add_one η ih =>
    rw [← add_assoc 1 η 1, BFEquiv.add_one]
    refine ⟨ih (h.anti le_self_add), fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, hy⟩ := h.exists_snoc_left x
      exact ⟨y, ih hy⟩
    · obtain ⟨x, hx⟩ := h.exists_snoc_right y
      exact ⟨x, ih hx⟩
  | limit ξ hξ ih =>
    rw [one_add_of_omega0_le (omega0_le_of_isSuccLimit hξ), BFEquiv.limit hξ]
    intro β hβ
    exact (ih β hβ (h.anti hβ.le)).mono le_add_self

/-- If `a : Fin n → Θ.ToType` and `b : Fin n → Λ.ToType` are `ω ^ ξ`-gap congruent, then they are
back-and-forth equivalent at depth `ξ` over `Language.strictOrder`. -/
theorem ModOmegaPowGapEquiv.bfEquiv_strictOrder {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} (h : ModOmegaPowGapEquiv ξ a b)
    [Language.Structure Language.strictOrder Θ.ToType]
    [StrictOrderedStructure Language.strictOrder Θ.ToType]
    [Language.Structure Language.strictOrder Λ.ToType]
    [StrictOrderedStructure Language.strictOrder Λ.ToType] :
    BFEquiv (L := Language.strictOrder) ξ n a b :=
  h.bfEquiv_one_add_strictOrder.mono le_add_self

/-- For any finite exponent `k : ℕ`, `ModOmegaPowGapEquiv (k : Ordinal) a b` implies back-and-forth
equivalence at depth `(k : Ordinal) + 1` over `Language.strictOrder`. -/
theorem ModOmegaPowGapEquiv.bfEquiv_natCast_add_one_strictOrder {k : ℕ} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType}
    (h : ModOmegaPowGapEquiv (k : Ordinal.{u}) a b)
    [Language.Structure Language.strictOrder Θ.ToType]
    [StrictOrderedStructure Language.strictOrder Θ.ToType]
    [Language.Structure Language.strictOrder Λ.ToType]
    [StrictOrderedStructure Language.strictOrder Λ.ToType] :
    BFEquiv (L := Language.strictOrder) ((k : Ordinal.{u}) + 1) n a b :=
  (Nat.cast_add_one_comm (α := Ordinal.{u}) k) ▸ h.bfEquiv_one_add_strictOrder

/-- Unbundled tuple back-and-forth criterion at depth `ξ` in `Language.strictOrder`. -/
theorem bfEquiv_strictOrder_of_modOmegaPowEquiv_gaps {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType}
    (hlt : ∀ i j : Fin n, a i < a j ↔ b i < b j)
    (hempty : IsEmpty (Fin n) → ModOmegaPowEquiv ξ Θ Λ)
    (hlow : ∀ i : Fin n, (∀ k : Fin n, a i ≤ a k) →
      ModOmegaPowEquiv ξ (a i : Ordinal) (b i : Ordinal))
    (hadj : ∀ i j : Fin n, a i < a j → (∀ k : Fin n, ¬ (a i < a k ∧ a k < a j)) →
      ModOmegaPowEquiv ξ
        ((a j : Ordinal) - ((a i : Ordinal) + 1))
        ((b j : Ordinal) - ((b i : Ordinal) + 1)))
    (hup : ∀ i : Fin n, (∀ k : Fin n, a k ≤ a i) →
      ModOmegaPowEquiv ξ (Θ - ((a i : Ordinal) + 1)) (Λ - ((b i : Ordinal) + 1)))
    [Language.Structure Language.strictOrder Θ.ToType]
    [StrictOrderedStructure Language.strictOrder Θ.ToType]
    [Language.Structure Language.strictOrder Λ.ToType]
    [StrictOrderedStructure Language.strictOrder Λ.ToType] :
    BFEquiv (L := Language.strictOrder) ξ n a b :=
  ModOmegaPowGapEquiv.bfEquiv_strictOrder ⟨hlt, hempty, hlow, hadj, hup⟩

/-- If `ModOmegaPowEquiv ξ Θ Λ`, then `Θ.ToType` and `Λ.ToType` are back-and-forth equivalent at
depth `1 + ξ` over `Language.strictOrder`. -/
theorem ModOmegaPowEquiv.bfEquiv_one_add_strictOrder (h : ModOmegaPowEquiv ξ Θ Λ)
    [Language.Structure Language.strictOrder Θ.ToType]
    [StrictOrderedStructure Language.strictOrder Θ.ToType]
    [Language.Structure Language.strictOrder Λ.ToType]
    [StrictOrderedStructure Language.strictOrder Λ.ToType] :
    BFEquiv (L := Language.strictOrder) (1 + ξ) 0
      (Fin.elim0 : Fin 0 → Θ.ToType) (Fin.elim0 : Fin 0 → Λ.ToType) :=
  (ModOmegaPowGapEquiv.elim0 h).bfEquiv_one_add_strictOrder

/-- If `ModOmegaPowEquiv ξ Θ Λ`, then `Θ.ToType` and `Λ.ToType` are back-and-forth equivalent at
depth `ξ` over `Language.strictOrder`. -/
theorem ModOmegaPowEquiv.bfEquiv_strictOrder (h : ModOmegaPowEquiv ξ Θ Λ)
    [Language.Structure Language.strictOrder Θ.ToType]
    [StrictOrderedStructure Language.strictOrder Θ.ToType]
    [Language.Structure Language.strictOrder Λ.ToType]
    [StrictOrderedStructure Language.strictOrder Λ.ToType] :
    BFEquiv (L := Language.strictOrder) ξ 0
      (Fin.elim0 : Fin 0 → Θ.ToType) (Fin.elim0 : Fin 0 → Λ.ToType) :=
  (ModOmegaPowGapEquiv.elim0 h).bfEquiv_strictOrder

/-- Universe-lifted depth version of `ModOmegaPowEquiv.bfEquiv_strictOrder`. -/
theorem ModOmegaPowEquiv.bfEquiv_lift_strictOrder (h : ModOmegaPowEquiv ξ Θ Λ)
    [Language.Structure Language.strictOrder Θ.ToType]
    [StrictOrderedStructure Language.strictOrder Θ.ToType]
    [Language.Structure Language.strictOrder Λ.ToType]
    [StrictOrderedStructure Language.strictOrder Λ.ToType] :
    BFEquiv (L := Language.strictOrder) (Ordinal.lift.{v} ξ) 0
      (Fin.elim0 : Fin 0 → Θ.ToType) (Fin.elim0 : Fin 0 → Λ.ToType) :=
  (BFEquiv.lift ξ _ _).mpr h.bfEquiv_strictOrder

end StrictOrderBF

section OrderBF

variable {ξ Θ Λ : Ordinal.{u}}

/-- **Transfinite back-and-forth criterion for ordinal tuples (`Language.order`, sharp rank
`1 + ξ`).** If `a : Fin n → Θ.ToType` and `b : Fin n → Λ.ToType` are `ω ^ ξ`-gap congruent, then
`a` and `b` are back-and-forth equivalent at depth `1 + ξ` over `Language.order`. -/
theorem ModOmegaPowGapEquiv.bfEquiv_one_add_order {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} (h : ModOmegaPowGapEquiv ξ a b)
    [Language.Structure Language.order Θ.ToType] [OrderedStructure Language.order Θ.ToType]
    [Language.Structure Language.order Λ.ToType] [OrderedStructure Language.order Λ.ToType] :
    BFEquiv (L := Language.order) (1 + ξ) n a b := by
  let _ : Language.Structure Language.strictOrder Θ.ToType := strictOrderStructure Θ.ToType
  let _ : Language.Structure Language.strictOrder Λ.ToType := strictOrderStructure Λ.ToType
  exact (bfEquiv_strictOrder_iff_bfEquiv_order (1 + ξ) a b).mp h.bfEquiv_one_add_strictOrder

/-- If `a : Fin n → Θ.ToType` and `b : Fin n → Λ.ToType` are `ω ^ ξ`-gap congruent, then they are
back-and-forth equivalent at depth `ξ` over `Language.order`. -/
theorem ModOmegaPowGapEquiv.bfEquiv_order {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType} (h : ModOmegaPowGapEquiv ξ a b)
    [Language.Structure Language.order Θ.ToType] [OrderedStructure Language.order Θ.ToType]
    [Language.Structure Language.order Λ.ToType] [OrderedStructure Language.order Λ.ToType] :
    BFEquiv (L := Language.order) ξ n a b :=
  h.bfEquiv_one_add_order.mono le_add_self

/-- For any finite exponent `k : ℕ`, `ModOmegaPowGapEquiv (k : Ordinal) a b` implies back-and-forth
equivalence at depth `(k : Ordinal) + 1` over `Language.order`. -/
theorem ModOmegaPowGapEquiv.bfEquiv_natCast_add_one_order {k : ℕ} {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType}
    (h : ModOmegaPowGapEquiv (k : Ordinal.{u}) a b)
    [Language.Structure Language.order Θ.ToType] [OrderedStructure Language.order Θ.ToType]
    [Language.Structure Language.order Λ.ToType] [OrderedStructure Language.order Λ.ToType] :
    BFEquiv (L := Language.order) ((k : Ordinal.{u}) + 1) n a b :=
  (Nat.cast_add_one_comm (α := Ordinal.{u}) k) ▸ h.bfEquiv_one_add_order

/-- Unbundled tuple back-and-forth criterion at depth `ξ` in `Language.order`. -/
theorem bfEquiv_order_of_modOmegaPowEquiv_gaps {n : ℕ}
    {a : Fin n → Θ.ToType} {b : Fin n → Λ.ToType}
    (hlt : ∀ i j : Fin n, a i < a j ↔ b i < b j)
    (hempty : IsEmpty (Fin n) → ModOmegaPowEquiv ξ Θ Λ)
    (hlow : ∀ i : Fin n, (∀ k : Fin n, a i ≤ a k) →
      ModOmegaPowEquiv ξ (a i : Ordinal) (b i : Ordinal))
    (hadj : ∀ i j : Fin n, a i < a j → (∀ k : Fin n, ¬ (a i < a k ∧ a k < a j)) →
      ModOmegaPowEquiv ξ
        ((a j : Ordinal) - ((a i : Ordinal) + 1))
        ((b j : Ordinal) - ((b i : Ordinal) + 1)))
    (hup : ∀ i : Fin n, (∀ k : Fin n, a k ≤ a i) →
      ModOmegaPowEquiv ξ (Θ - ((a i : Ordinal) + 1)) (Λ - ((b i : Ordinal) + 1)))
    [Language.Structure Language.order Θ.ToType] [OrderedStructure Language.order Θ.ToType]
    [Language.Structure Language.order Λ.ToType] [OrderedStructure Language.order Λ.ToType] :
    BFEquiv (L := Language.order) ξ n a b :=
  ModOmegaPowGapEquiv.bfEquiv_order ⟨hlt, hempty, hlow, hadj, hup⟩

/-- If `ModOmegaPowEquiv ξ Θ Λ`, then `Θ.ToType` and `Λ.ToType` are back-and-forth equivalent at
depth `1 + ξ` over `Language.order`. -/
theorem ModOmegaPowEquiv.bfEquiv_one_add_order (h : ModOmegaPowEquiv ξ Θ Λ)
    [Language.Structure Language.order Θ.ToType] [OrderedStructure Language.order Θ.ToType]
    [Language.Structure Language.order Λ.ToType] [OrderedStructure Language.order Λ.ToType] :
    BFEquiv (L := Language.order) (1 + ξ) 0
      (Fin.elim0 : Fin 0 → Θ.ToType) (Fin.elim0 : Fin 0 → Λ.ToType) :=
  (ModOmegaPowGapEquiv.elim0 h).bfEquiv_one_add_order

/-- If `ModOmegaPowEquiv ξ Θ Λ`, then `Θ.ToType` and `Λ.ToType` are back-and-forth equivalent at
depth `ξ` over `Language.order`. -/
theorem ModOmegaPowEquiv.bfEquiv_order (h : ModOmegaPowEquiv ξ Θ Λ)
    [Language.Structure Language.order Θ.ToType] [OrderedStructure Language.order Θ.ToType]
    [Language.Structure Language.order Λ.ToType] [OrderedStructure Language.order Λ.ToType] :
    BFEquiv (L := Language.order) ξ 0
      (Fin.elim0 : Fin 0 → Θ.ToType) (Fin.elim0 : Fin 0 → Λ.ToType) :=
  (ModOmegaPowGapEquiv.elim0 h).bfEquiv_order

/-- Universe-lifted depth version of `ModOmegaPowEquiv.bfEquiv_order`. -/
theorem ModOmegaPowEquiv.bfEquiv_lift_order (h : ModOmegaPowEquiv ξ Θ Λ)
    [Language.Structure Language.order Θ.ToType] [OrderedStructure Language.order Θ.ToType]
    [Language.Structure Language.order Λ.ToType] [OrderedStructure Language.order Λ.ToType] :
    BFEquiv (L := Language.order) (Ordinal.lift.{v} ξ) 0
      (Fin.elim0 : Fin 0 → Θ.ToType) (Fin.elim0 : Fin 0 → Λ.ToType) :=
  (BFEquiv.lift ξ _ _).mpr h.bfEquiv_order

end OrderBF

end GapEquivAndBFEquiv

section KarpCountableLimitOrdinals

/-- For every countable ordinal `γ < ω₁`, `ω ^ (γ + 1) < ω₁`. -/
theorem omega0_opow_add_one_lt_omega_one {γ : Ordinal.{u}} (hγ : γ < ω₁) :
    ω ^ (γ + 1) < ω₁ :=
  isPrincipal_opow_omega 1 omega0_lt_omega_one
    (isPrincipal_add_omega 1 hγ (one_lt_omega0.trans omega0_lt_omega_one))

/-- For every countable ordinal `γ < ω₁`, `ω ^ (γ + 1) * ω < ω₁`. -/
theorem omega0_opow_add_one_mul_omega0_lt_omega_one {γ : Ordinal.{u}} (hγ : γ < ω₁) :
    ω ^ (γ + 1) * ω < ω₁ :=
  isPrincipal_mul_omega 1 (omega0_opow_add_one_lt_omega_one hγ) omega0_lt_omega_one

/-- For every ordinal `γ`, `ω ^ (γ + 1)` is a successor-limit ordinal. -/
theorem isSuccLimit_omega0_opow_add_one (γ : Ordinal.{u}) :
    Order.IsSuccLimit (ω ^ (γ + 1)) := by
  rw [opow_add_one]
  exact isSuccLimit_mul_right (opow_pos γ omega0_pos) isSuccLimit_omega0

/-- For every ordinal `γ` and every `ξ < ω ^ (γ + 1) * ω`, `ξ + ω ^ (γ + 1) < ω ^ (γ + 1) * ω`. -/
theorem add_omega0_opow_add_one_lt_mul_omega0 {γ ξ : Ordinal.{u}}
    (hξ : ξ < ω ^ (γ + 1) * ω) : ξ + ω ^ (γ + 1) < ω ^ (γ + 1) * ω := by
  rw [← opow_add_one] at hξ ⊢
  exact isPrincipal_add_omega0_opow (γ + 1 + 1) hξ (omega0_opow_lt_add_one (γ + 1))

/-- For every ordinal `γ`, `ω ^ (γ + 1)` and `ω ^ (γ + 1) * ω` satisfy
`ModOmegaPowEquiv (γ + 1)`. -/
theorem modOmegaPowEquiv_omega0_opow_add_one_mul_omega0 (γ : Ordinal.{u}) :
    ModOmegaPowEquiv (γ + 1) (ω ^ (γ + 1)) (ω ^ (γ + 1) * ω) :=
  Or.inr ⟨1, le_rfl, ω, one_lt_omega0.le, 0, opow_pos (γ + 1) omega0_pos,
    by rw [mul_one, add_zero], by rw [add_zero]⟩

/-- For every ordinal `γ`, `(ω ^ (γ + 1)).ToType` and `(ω ^ (γ + 1) * ω).ToType` are
back-and-forth equivalent at depth `γ` (and depth `γ + 1`) over `Language.strictOrder`. -/
theorem bfEquiv_strictOrder_omega0_opow_add_one_mul_omega0 (γ : Ordinal.{u})
    [Language.Structure Language.strictOrder (ω ^ (γ + 1)).ToType]
    [StrictOrderedStructure Language.strictOrder (ω ^ (γ + 1)).ToType]
    [Language.Structure Language.strictOrder (ω ^ (γ + 1) * ω).ToType]
    [StrictOrderedStructure Language.strictOrder (ω ^ (γ + 1) * ω).ToType] :
    BFEquiv (L := Language.strictOrder) γ 0
      (Fin.elim0 : Fin 0 → (ω ^ (γ + 1)).ToType)
      (Fin.elim0 : Fin 0 → (ω ^ (γ + 1) * ω).ToType) :=
  (modOmegaPowEquiv_omega0_opow_add_one_mul_omega0 γ).bfEquiv_strictOrder.mono le_self_add

/-- For every ordinal `γ`, `(ω ^ (γ + 1)).ToType` and `(ω ^ (γ + 1) * ω).ToType` are
back-and-forth equivalent at depth `γ` (and depth `γ + 1`) over `Language.order`. -/
theorem bfEquiv_order_omega0_opow_add_one_mul_omega0 (γ : Ordinal.{u})
    [Language.Structure Language.order (ω ^ (γ + 1)).ToType]
    [OrderedStructure Language.order (ω ^ (γ + 1)).ToType]
    [Language.Structure Language.order (ω ^ (γ + 1) * ω).ToType]
    [OrderedStructure Language.order (ω ^ (γ + 1) * ω).ToType] :
    BFEquiv (L := Language.order) γ 0
      (Fin.elim0 : Fin 0 → (ω ^ (γ + 1)).ToType)
      (Fin.elim0 : Fin 0 → (ω ^ (γ + 1) * ω).ToType) :=
  (modOmegaPowEquiv_omega0_opow_add_one_mul_omega0 γ).bfEquiv_order.mono le_self_add

/-- For every ordinal `γ`, `(ω ^ (γ + 1)).ToType` and `(ω ^ (γ + 1) * ω).ToType` are not
order-isomorphic. -/
theorem isEmpty_orderIso_omega0_opow_add_one_mul_omega0 (γ : Ordinal.{u}) :
    IsEmpty ((ω ^ (γ + 1)).ToType ≃o (ω ^ (γ + 1) * ω).ToType) := by
  rw [isEmpty_toType_orderIso_iff, ← opow_add_one]
  exact (omega0_opow_lt_add_one (γ + 1)).ne

/-- **Karp's Countable Limit Ordinal Equivalence Theorem.** For every countable ordinal `γ < ω₁`,
the countable limit ordinal `α := ω ^ (γ + 1) < ω₁` satisfies `α * ω < ω₁`, `0 < α`,
`Order.IsSuccLimit α`, additive absorption `∀ ξ < α * ω, ξ + α < α * ω`,
`ModOmegaPowEquiv (γ + 1) α (α * ω)`, and back-and-forth equivalence of `α.ToType` and
`(α * ω).ToType` at depth `γ` over both `Language.strictOrder` and `Language.order`, while
`α.ToType` and `(α * ω).ToType` are not order-isomorphic. -/
theorem exists_countable_isSuccLimit_bfEquiv_mul_omega0 {γ : Ordinal.{u}} (hγ : γ < ω₁) :
    ∃ α : Ordinal.{u},
      α < ω₁ ∧
      α * ω < ω₁ ∧
      0 < α ∧
      Order.IsSuccLimit α ∧
      (∀ ξ < α * ω, ξ + α < α * ω) ∧
      ModOmegaPowEquiv (γ + 1) α (α * ω) ∧
      (let _ := strictOrderStructure α.ToType
       let _ := strictOrderStructure (α * ω).ToType
       BFEquiv (L := Language.strictOrder) γ 0
         (Fin.elim0 : Fin 0 → α.ToType) (Fin.elim0 : Fin 0 → (α * ω).ToType)) ∧
      (let _ := orderStructure α.ToType
       let _ := orderStructure (α * ω).ToType
       BFEquiv (L := Language.order) γ 0
         (Fin.elim0 : Fin 0 → α.ToType) (Fin.elim0 : Fin 0 → (α * ω).ToType)) ∧
      IsEmpty (α.ToType ≃o (α * ω).ToType) := by
  refine ⟨ω ^ (γ + 1), omega0_opow_add_one_lt_omega_one hγ,
    omega0_opow_add_one_mul_omega0_lt_omega_one hγ,
    opow_pos (γ + 1) omega0_pos, isSuccLimit_omega0_opow_add_one γ,
    fun _ ↦ add_omega0_opow_add_one_lt_mul_omega0,
    modOmegaPowEquiv_omega0_opow_add_one_mul_omega0 γ, ?_, ?_,
    isEmpty_orderIso_omega0_opow_add_one_mul_omega0 γ⟩
  · let _ := strictOrderStructure (ω ^ (γ + 1)).ToType
    let _ := strictOrderStructure (ω ^ (γ + 1) * ω).ToType
    exact bfEquiv_strictOrder_omega0_opow_add_one_mul_omega0 γ
  · let _ := orderStructure (ω ^ (γ + 1)).ToType
    let _ := orderStructure (ω ^ (γ + 1) * ω).ToType
    exact bfEquiv_order_omega0_opow_add_one_mul_omega0 γ

end KarpCountableLimitOrdinals

section OmegaSharpness

attribute [local instance] strictOrderStructure orderStructure

/-- `ω` and `ω * 2` satisfy `ModOmegaPowEquiv 1 ω (ω * 2)`. -/
theorem modOmegaPowEquiv_one_omega0_omega0_mul_two :
    ModOmegaPowEquiv 1 (ω : Ordinal.{u}) (ω * 2) :=
  Or.inr ⟨1, le_rfl, 2, one_lt_two.le, 0, by simp [omega0_pos],
    by rw [opow_one, mul_one, add_zero], by rw [opow_one, add_zero]⟩

/-- `ω.ToType` and `(ω * 2).ToType` are back-and-forth equivalent at depth `2` in
`Language.strictOrder`. -/
theorem bfEquiv_two_omega0_omega0_mul_two :
    BFEquiv (L := Language.strictOrder) (2 : Ordinal.{v}) 0
      (Fin.elim0 : Fin 0 → (ω : Ordinal.{u}).ToType)
      (Fin.elim0 : Fin 0 → (ω * 2 : Ordinal.{u}).ToType) := by
  have h2 : BFEquiv (L := Language.strictOrder) (2 : Ordinal.{u}) 0
      (Fin.elim0 : Fin 0 → (ω : Ordinal.{u}).ToType)
      (Fin.elim0 : Fin 0 → (ω * 2 : Ordinal.{u}).ToType) := by
    simpa [one_add_one_eq_two] using
      modOmegaPowEquiv_one_omega0_omega0_mul_two.bfEquiv_one_add_strictOrder
  have hlift : BFEquiv (L := Language.strictOrder) (Ordinal.lift.{v} (2 : Ordinal.{u})) 0
      (Fin.elim0 : Fin 0 → (ω : Ordinal.{u}).ToType)
      (Fin.elim0 : Fin 0 → (ω * 2 : Ordinal.{u}).ToType) :=
    (BFEquiv.lift (L := Language.strictOrder) (2 : Ordinal.{u}) _ _).mpr h2
  rw [Ordinal.lift_ofNat] at hlift
  rw [← BFEquiv.lift.{0, 0, u, u, v, u} (L := Language.strictOrder) (2 : Ordinal.{v})]
  simpa only [Ordinal.lift_ofNat] using hlift

/-- `ω.ToType` and `(ω * 2).ToType` are back-and-forth equivalent at depth `2` in
`Language.order`. -/
theorem bfEquiv_two_omega0_omega0_mul_two_order :
    BFEquiv (L := Language.order) (2 : Ordinal.{v}) 0
      (Fin.elim0 : Fin 0 → (ω : Ordinal.{u}).ToType)
      (Fin.elim0 : Fin 0 → (ω * 2 : Ordinal.{u}).ToType) :=
  (bfEquiv_strictOrder_iff_bfEquiv_order 2 _ _).mp bfEquiv_two_omega0_omega0_mul_two

/-- **Sharpness counterexample at depth `3` (`Language.strictOrder`).** `ω.ToType` and
`(ω * 2).ToType` are not back-and-forth equivalent at depth `3` in `Language.strictOrder`: in
`ω * 2`, the limit point `ω` is nonzero and has no immediate predecessor, whereas every nonzero
element `m + 1` of `ω` has immediate predecessor `m`. -/
theorem not_bfEquiv_three_omega0_omega0_mul_two :
    ¬ BFEquiv (L := Language.strictOrder) (3 : Ordinal.{v}) 0
        (Fin.elim0 : Fin 0 → (ω : Ordinal.{u}).ToType)
        (Fin.elim0 : Fin 0 → (ω * 2 : Ordinal.{u}).ToType) := by
  intro h3
  have h3' : BFEquiv (L := Language.strictOrder) ((2 : Ordinal.{v}) + 1) 0
      (Fin.elim0 : Fin 0 → (ω : Ordinal.{u}).ToType)
      (Fin.elim0 : Fin 0 → (ω * 2 : Ordinal.{u}).ToType) := by
    have h21 : (2 : Ordinal.{v}) + 1 = 3 := by norm_num
    rwa [h21]
  have hω_lt : (ω : Ordinal.{u}) < ω * 2 := lt_mul_of_one_lt_right omega0_pos one_lt_two
  let y₁ : (ω * 2 : Ordinal.{u}).ToType := ToType.mk ⟨ω, hω_lt⟩
  obtain ⟨-, -, hback2⟩ := (BFEquiv.add_one 2 _ _).mp h3'
  obtain ⟨x₁, hx₁⟩ := hback2 y₁
  obtain ⟨n, hn⟩ := lt_omega0.mp (toType_coe_lt x₁)
  have hx₁' : BFEquiv (L := Language.strictOrder) ((1 : Ordinal.{v}) + 1) 1
      (Fin.snoc Fin.elim0 x₁) (Fin.snoc Fin.elim0 y₁) := by
    simpa [one_add_one_eq_two] using hx₁
  obtain ⟨-, hforth1, hback1⟩ := (BFEquiv.add_one 1 _ _).mp hx₁'
  cases n with
  | zero =>
    let y₂ : (ω * 2 : Ordinal.{u}).ToType := ToType.mk ⟨0, omega0_pos.trans hω_lt⟩
    obtain ⟨x₂, hx₂⟩ := hback1 y₂
    have hy₂_lt_y₁ : y₂ < y₁ := by
      rw [← toType_coe_lt_coe]
      have hy₂_coe : (y₂ : Ordinal.{u}) = 0 := toType_coe_mk (omega0_pos.trans hω_lt)
      have hy₁_coe : (y₁ : Ordinal.{u}) = ω := toType_coe_mk hω_lt
      rw [hy₂_coe, hy₁_coe]
      exact omega0_pos
    have hx₂_lt_x₁ : x₂ < x₁ :=
      ((sameAtomicType_strictOrder_iff_lt _ _).mp hx₂.sameAtomicType
        (Fin.last 1) (Fin.castSucc (Fin.last 0))).mpr hy₂_lt_y₁
    have hlt0 : (x₂ : Ordinal.{u}) < 0 := by
      have hlt := toType_coe_lt_coe.mpr hx₂_lt_x₁
      rwa [hn, Nat.cast_zero] at hlt
    exact not_lt_bot hlt0
  | succ m =>
    let x₂ : (ω : Ordinal.{u}).ToType := ToType.mk ⟨m, natCast_lt_omega0 m⟩
    obtain ⟨y₂, hy₂⟩ := hforth1 x₂
    have hx₂_lt_x₁ : x₂ < x₁ := by
      rw [← toType_coe_lt_coe, hn]
      have hx₂_coe : (x₂ : Ordinal.{u}) = m := toType_coe_mk (natCast_lt_omega0 m)
      rw [hx₂_coe, Nat.cast_lt]
      exact Nat.lt_succ_self m
    have hy₂_lt_y₁ : y₂ < y₁ :=
      ((sameAtomicType_strictOrder_iff_lt _ _).mp hy₂.sameAtomicType
        (Fin.last 1) (Fin.castSucc (Fin.last 0))).mp hx₂_lt_x₁
    have hy₂_lt_ω : (y₂ : Ordinal.{u}) < ω := by
      have hlt := toType_coe_lt_coe.mpr hy₂_lt_y₁
      have hy₁_coe : (y₁ : Ordinal.{u}) = ω := toType_coe_mk hω_lt
      rwa [hy₁_coe] at hlt
    obtain ⟨k, hk⟩ := lt_omega0.mp hy₂_lt_ω
    let y₃ : (ω * 2 : Ordinal.{u}).ToType :=
      ToType.mk ⟨((k + 1 : ℕ) : Ordinal.{u}), (natCast_lt_omega0 (k + 1)).trans hω_lt⟩
    obtain ⟨-, -, hback0⟩ := (BFEquiv.one _ _).mp hy₂
    obtain ⟨x₃, hx₃⟩ := hback0 y₃
    have hatom := (sameAtomicType_strictOrder_iff_lt _ _).mp hx₃
    have hy₃_coe : (y₃ : Ordinal.{u}) = ((k + 1 : ℕ) : Ordinal.{u}) :=
      toType_coe_mk ((natCast_lt_omega0 (k + 1)).trans hω_lt)
    have hy₂_lt_y₃ : y₂ < y₃ := by
      rw [← toType_coe_lt_coe, hk, hy₃_coe, Nat.cast_lt]
      exact Nat.lt_succ_self k
    have hy₃_lt_y₁ : y₃ < y₁ := by
      have hy₁_coe : (y₁ : Ordinal.{u}) = ω := toType_coe_mk hω_lt
      rw [← toType_coe_lt_coe, hy₃_coe, hy₁_coe]
      exact natCast_lt_omega0 (k + 1)
    have hx₂_lt_x₃ : x₂ < x₃ :=
      (hatom (Fin.castSucc (Fin.last 1)) (Fin.last 2)).mpr hy₂_lt_y₃
    have hx₃_lt_x₁ : x₃ < x₁ :=
      (hatom (Fin.last 2) (Fin.castSucc (Fin.castSucc (Fin.last 0)))).mpr hy₃_lt_y₁
    obtain ⟨j, hj⟩ := lt_omega0.mp (toType_coe_lt x₃)
    have hmj : m < j := by
      have hlt := toType_coe_lt_coe.mpr hx₂_lt_x₃
      rw [show (x₂ : Ordinal.{u}) = m from toType_coe_mk (natCast_lt_omega0 m), hj, Nat.cast_lt]
        at hlt
      exact hlt
    have hjm : j < m + 1 := by
      have hlt := toType_coe_lt_coe.mpr hx₃_lt_x₁
      rwa [hj, hn, Nat.cast_lt] at hlt
    omega

/-- **Sharpness counterexample at depth `3` (`Language.order`).** `ω.ToType` and `(ω * 2).ToType`
are not back-and-forth equivalent at depth `3` in `Language.order`. -/
theorem not_bfEquiv_three_omega0_omega0_mul_two_order :
    ¬ BFEquiv (L := Language.order) (3 : Ordinal.{v}) 0
        (Fin.elim0 : Fin 0 → (ω : Ordinal.{u}).ToType)
        (Fin.elim0 : Fin 0 → (ω * 2 : Ordinal.{u}).ToType) :=
  mt (bfEquiv_strictOrder_iff_bfEquiv_order 3 _ _).mpr not_bfEquiv_three_omega0_omega0_mul_two

end OmegaSharpness

end Ordinal
