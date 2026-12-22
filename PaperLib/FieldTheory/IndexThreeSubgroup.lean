module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Index

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sumsets of Multiplicative Subgroups of Index Three in a Field

This module formalizes the coset structure of multiplicative subgroups `G : Subgroup Fˣ` of index
`3` in a division ring or field `F` and proves the sumset theorems of Leep and Shapiro (1989):

1. **Coset structure for index three (`Subgroup`)**:
   Over any division ring `F` (not necessarily commutative), if `G : Subgroup Fˣ` has index `3`,
   then `-1 ∈ G` (`Subgroup.neg_one_mem_of_index_eq_three`), so `G` is closed under negation
   (`Subgroup.neg_mem_iff_of_index_eq_three`). When `G` is normal in `G₀` of index `3` (e.g.,
   `G₀ = Fˣ` for a field `F`), any `a ∉ G` satisfies `a ^ 2 ∉ G`, `a ^ 3 ∈ G`, and partitions
   `G₀` into `G`, `aG`, and `a²G` (`Subgroup.coset_partition_of_index_eq_three`,
   `Subgroup.coset_disjoint_of_index_eq_three`).
2. **Leep–Shapiro Claim 1 (`Field.coset_subset_add_of_index_eq_three`)**:
   Over an arbitrary field `F` with `Nat.card F ≠ 4, 7`, if `G : Subgroup Fˣ` has index `3`, then
   every unit outside `G` is a sum of two elements of `G`.
3. **Leep–Shapiro Theorem 1 (`Field.exists_add_eq_of_index_eq_three`,
   `Field.unitsVal_add_self_eq_univ_of_index_eq_three`)**:
   Over an arbitrary field `F` with `Nat.card F ≠ 4, 7, 13, 16`, if `G : Subgroup Fˣ` has index
   `3`, then `G.unitsVal + G.unitsVal = Set.univ`.
4. **Leep–Shapiro Proposition 6.1 (`Field.exists_add_mul_eq_of_index_eq_three`,
   `Field.unitsVal_add_smul_eq_ne_zero_of_index_eq_three`)**:
   Over a finite field `F` with `Nat.card F ≠ 4, 7`, if `G : Subgroup Fˣ` has index `3` and
   `a ∈ Fˣ \ G` lies in `G + G`, then `G.unitsVal + a • G.unitsVal = {x : F | x ≠ 0}`.
5. **Non-vacuity and sharpness witnesses**:
   Concrete witnesses on `ZMod 19` (finite positive witness), `ℚ` (infinite positive witness for
   Theorem 1), `ZMod 7` (sharpness of `7`), `ZMod 13` (sharpness of `13`), `GaloisField 2 2`
   (sharpness of `4`), and `GaloisField 2 4` (sharpness of `16`).

## Main declarations

* `Subgroup.unitsVal`, `Subgroup.unitsVal_def`, `Subgroup.mem_unitsVal_iff`,
  `Subgroup.coe_mem_unitsVal_iff`, `Subgroup.one_mem_unitsVal`, `Subgroup.zero_notMem_unitsVal`,
  `Subgroup.mul_mem_unitsVal`, `Subgroup.neg_mem_unitsVal_iff_of_index_eq_three`.
* `Subgroup.neg_one_mem_of_index_eq_three`, `Subgroup.neg_mem_iff_of_index_eq_three`,
  `Subgroup.coset_partition_of_index_eq_three`, `Subgroup.coset_disjoint_of_index_eq_three`.
* `Field.coset_subset_add_of_index_eq_three`, `Field.exists_add_eq_of_index_eq_three`,
  `Field.unitsVal_add_self_eq_univ_of_index_eq_three`.
* `Field.exists_add_mul_eq_of_index_eq_three`,
  `Field.unitsVal_add_smul_eq_ne_zero_of_index_eq_three`.
* `Field.zmod_nineteen_index_three_witness`, `Field.rat_index_three_witness`,
  `Field.zmod_seven_index_three_sharpness_witness`,
  `Field.zmod_thirteen_index_three_sharpness_witness`,
  `Field.galoisField_two_two_index_three_sharpness_witness`,
  `Field.galoisField_two_four_index_three_sharpness_witness`.

## References

* Santanu Mondal, Krishnendu Paul, Shameek Paul, *On a different weighted zero-sum constant*,
  arXiv:2110.02539 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Subgroup

/-! ### 1. Unit-subgroup images and index-three coset structure -/

section UnitsVal

variable {M : Type*} [Monoid M]

/-- The underlying subset in `M` of a subgroup `G` of units `Mˣ`. -/
def unitsVal (G : Subgroup Mˣ) : Set M := ((↑) : Mˣ → M) '' (G : Set Mˣ)

/-- Defining equation for `Subgroup.unitsVal`. -/
theorem unitsVal_def (G : Subgroup Mˣ) : G.unitsVal = ((↑) : Mˣ → M) '' (G : Set Mˣ) := rfl

/-- Membership characterization for `Subgroup.unitsVal`. -/
@[simp, grind =]
theorem mem_unitsVal_iff {G : Subgroup Mˣ} {x : M} :
    x ∈ G.unitsVal ↔ ∃ g ∈ G, (g : M) = x := Iff.rfl

/-- A unit `u : Mˣ` has its underlying value in `G.unitsVal` if and only if `u ∈ G`. -/
theorem coe_mem_unitsVal_iff {G : Subgroup Mˣ} {u : Mˣ} : (u : M) ∈ G.unitsVal ↔ u ∈ G := by
  simp [Units.val_inj]

/-- `1` always belongs to `G.unitsVal`. -/
theorem one_mem_unitsVal (G : Subgroup Mˣ) : (1 : M) ∈ G.unitsVal := ⟨1, G.one_mem, rfl⟩

/-- `0` never belongs to `G.unitsVal` in a nontrivial monoid with zero. -/
theorem zero_notMem_unitsVal {M₀ : Type*} [MonoidWithZero M₀] [Nontrivial M₀]
    (G : Subgroup M₀ˣ) : (0 : M₀) ∉ G.unitsVal := by
  rintro ⟨g, -, hg⟩; exact g.ne_zero hg

/-- `G.unitsVal` is closed under multiplication. -/
theorem mul_mem_unitsVal {G : Subgroup Mˣ} {x y : M}
    (hx : x ∈ G.unitsVal) (hy : y ∈ G.unitsVal) : x * y ∈ G.unitsVal := by
  rcases hx with ⟨g₁, hg₁, rfl⟩; rcases hy with ⟨g₂, hg₂, rfl⟩
  exact ⟨g₁ * g₂, G.mul_mem hg₁ hg₂, Units.val_mul g₁ g₂⟩

end UnitsVal

section IndexThreeCosets

/-- Over any division ring `F`, every multiplicative subgroup `G : Subgroup Fˣ` of index `3`
contains `-1`. -/
theorem neg_one_mem_of_index_eq_three {F : Type*} [DivisionRing F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) : (-1 : Fˣ) ∈ G := by
  have hcard : Nat.card (Fˣ ⧸ G) = 3 := hidx
  have hfin : Finite (Fˣ ⧸ G) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (Fˣ ⧸ G) := Fintype.ofFinite (Fˣ ⧸ G)
  let e : (Fˣ ⧸ G) ≃ Fin 3 := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hcard)
  let f : Fˣ ⧸ G → Fˣ ⧸ G := fun q ↦ (-1 : Fˣ) • q
  have hf_inv : Function.Involutive f := fun q ↦ by simp [f, smul_smul]
  let g : Fin 3 → Fin 3 := fun i ↦ e (f (e.symm i))
  have hg_inv : Function.Involutive g := fun i ↦ by simp [g, hf_inv (e.symm i)]
  have hg_inj : Function.Injective g := hg_inv.injective
  have hfix_fin : ∃ i : Fin 3, g i = i := by
    by_cases h0 : g 0 = 0
    · exact ⟨0, h0⟩
    · by_cases h1 : g 1 = 1
      · exact ⟨1, h1⟩
      · refine ⟨2, Fin.ext ?_⟩
        have h20 : (g 2).val ≠ 0 := fun hv ↦ by
          have h2 : g 2 = 0 := Fin.ext hv
          have h02 : g 0 = 2 := by rw [← h2, hg_inv]
          have h10 : (g 1).val ≠ 0 :=
            fun h' ↦ absurd (hg_inj ((Fin.ext h').trans h2.symm)) (by decide)
          have h12 : (g 1).val ≠ 2 :=
            fun h' ↦ absurd (hg_inj ((Fin.ext h').trans h02.symm)) (by decide)
          have hlt := (g 1).isLt
          exact h1 (Fin.ext (by omega))
        have h21 : (g 2).val ≠ 1 := fun hv ↦ by
          have h2 : g 2 = 1 := Fin.ext hv
          have h12 : g 1 = 2 := by rw [← h2, hg_inv]
          have h01 : (g 0).val ≠ 1 :=
            fun h' ↦ absurd (hg_inj ((Fin.ext h').trans h2.symm)) (by decide)
          have h02 : (g 0).val ≠ 2 :=
            fun h' ↦ absurd (hg_inj ((Fin.ext h').trans h12.symm)) (by decide)
          have hlt := (g 0).isLt
          exact h0 (Fin.ext (by omega))
        have hlt := (g 2).isLt
        omega
  obtain ⟨i, hi⟩ := hfix_fin
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (e.symm i)
  have hfix' : f (e.symm i) = e.symm i := e.injective (by simpa [g] using hi)
  rw [← hu] at hfix'
  have hmem : ((-1 : Fˣ) * u)⁻¹ * u ∈ G := QuotientGroup.eq.mp hfix'
  rwa [(by ext; simp : (((-1 : Fˣ) * u)⁻¹ * u : Fˣ) = (-1 : Fˣ))] at hmem

/-- Over any division ring `F`, a subgroup `G : Subgroup Fˣ` of index `3` is closed under
negation. -/
theorem neg_mem_iff_of_index_eq_three {F : Type*} [DivisionRing F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) {g : Fˣ} : -g ∈ G ↔ g ∈ G := by
  rw [(by ext; simp : (-g : Fˣ) = (-1 : Fˣ) * g)]
  exact G.mul_mem_cancel_left (neg_one_mem_of_index_eq_three hidx)

/-- Over any division ring `F`, `G.unitsVal` is closed under negation when `G.index = 3`. -/
theorem neg_mem_unitsVal_iff_of_index_eq_three {F : Type*} [DivisionRing F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) {x : F} : -x ∈ G.unitsVal ↔ x ∈ G.unitsVal := by
  constructor
  · rintro ⟨g, hg, hgx⟩
    exact ⟨-g, (neg_mem_iff_of_index_eq_three hidx).mpr hg, by simp [hgx]⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨-g, (neg_mem_iff_of_index_eq_three hidx).mpr hg, rfl⟩

/-- **Index-three normal coset partition.** If `G` is a normal subgroup of `G₀` of index `3` and
`a ∉ G`, then `a ^ 2 ∉ G`, `a ^ 3 ∈ G`, and every `x : G₀` lies in `G`, `aG`, or `a²G`. -/
theorem coset_partition_of_index_eq_three {G₀ : Type*} [Group G₀] {G : Subgroup G₀}
    [G.Normal] (hidx : G.index = 3) {a : G₀} (ha : a ∉ G) :
    a ^ 2 ∉ G ∧ a ^ 3 ∈ G ∧
      ∀ x : G₀, x ∈ G ∨ (∃ g ∈ G, x = a * g) ∨ (∃ g ∈ G, x = a ^ 2 * g) := by
  have hcard : Nat.card (G₀ ⧸ G) = 3 := hidx
  have ha_ne1 : (a : G₀ ⧸ G) ≠ 1 := fun h ↦ ha ((QuotientGroup.eq_one_iff a).mp h)
  have hpow3_q : (a : G₀ ⧸ G) ^ 3 = 1 := by
    simpa [hcard] using pow_card_eq_one' (x := (a : G₀ ⧸ G))
  have ha3 : a ^ 3 ∈ G := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact hpow3_q
  have ha2_ne1 : (a : G₀ ⧸ G) ^ 2 ≠ 1 := fun h2 ↦ ha_ne1 <| by
    have hmul : (a : G₀ ⧸ G) ^ 2 * (a : G₀ ⧸ G) = (a : G₀ ⧸ G) ^ 3 := (pow_succ _ 2).symm
    simpa [h2, hpow3_q] using hmul
  have ha2 : a ^ 2 ∉ G := fun h2 ↦
    ha2_ne1 (by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact h2)
  have ha_ne_a2 : (a : G₀ ⧸ G) ≠ (a : G₀ ⧸ G) ^ 2 := fun h12 ↦ ha_ne1 <| by
    have hmul : (a : G₀ ⧸ G) * 1 = (a : G₀ ⧸ G) * (a : G₀ ⧸ G) := by simpa [sq] using h12
    exact (mul_left_cancel hmul).symm
  have hfin : Finite (G₀ ⧸ G) := Nat.finite_of_card_ne_zero (by omega)
  let e : Fin 3 → G₀ ⧸ G := ![1, (a : G₀ ⧸ G), (a : G₀ ⧸ G) ^ 2]
  have hinj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [e, ha_ne1.symm, ha2_ne1.symm, ha_ne_a2.symm]
  have hbij : Function.Bijective e :=
    (Nat.bijective_iff_injective_and_card e).mpr ⟨hinj, by simp [hcard]⟩
  refine ⟨ha2, ha3, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hbij.2 (x : G₀ ⧸ G)
  fin_cases i
  · exact Or.inl ((QuotientGroup.eq_one_iff x).mp hi.symm)
  · have hi' : (a : G₀ ⧸ G) = (x : G₀ ⧸ G) := by simpa [e] using hi
    exact Or.inr (Or.inl ⟨a⁻¹ * x, QuotientGroup.eq.mp hi', by group⟩)
  · have hi' : ((a ^ 2 : G₀) : G₀ ⧸ G) = (x : G₀ ⧸ G) := by
      simpa [e, QuotientGroup.mk_pow] using hi
    exact Or.inr (Or.inr ⟨(a ^ 2)⁻¹ * x, QuotientGroup.eq.mp hi', by group⟩)

/-- Pairwise disjointness of `G`, `aG`, and `a²G` when `a ∉ G` and `a ^ 2 ∉ G`. -/
theorem coset_disjoint_of_index_eq_three {G₀ : Type*} [Group G₀] {G : Subgroup G₀}
    {a : G₀} (ha : a ∉ G) (ha2 : a ^ 2 ∉ G) (x : G₀) :
    ¬ (x ∈ G ∧ ∃ g ∈ G, x = a * g) ∧
    ¬ (x ∈ G ∧ ∃ g ∈ G, x = a ^ 2 * g) ∧
    ¬ ((∃ g₁ ∈ G, x = a * g₁) ∧ (∃ g₂ ∈ G, x = a ^ 2 * g₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hx, g, hg, rfl⟩; exact ha ((G.mul_mem_cancel_right hg).mp hx)
  · rintro ⟨hx, g, hg, rfl⟩; exact ha2 ((G.mul_mem_cancel_right hg).mp hx)
  · rintro ⟨⟨g₁, hg₁, hx₁⟩, ⟨g₂, hg₂, hx₂⟩⟩
    have hmul : a * g₁ = a * (a * g₂) := by simpa [sq, mul_assoc] using hx₁.symm.trans hx₂
    have ha_eq : a = g₁ * g₂⁻¹ := by rw [mul_left_cancel hmul]; group
    exact ha (ha_eq ▸ G.mul_mem hg₁ (G.inv_mem hg₂))

end IndexThreeCosets

end Subgroup

namespace Field

/-! ### 2. Helper lemmas on finite-card field extensions and sumsets -/

section Helpers

private lemma natCard_field_of_card_subgroup {F : Type*} [Field F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) {k : ℕ} (hk : k ≠ 0) (hG : Nat.card G = k) :
    Nat.card F = 3 * k + 1 := by
  have hunits : Nat.card Fˣ = 3 * k := by rw [← G.index_mul_card, hidx, hG]
  have hfinU : Finite Fˣ := Nat.finite_of_card_ne_zero (by omega)
  let e : F ≃ Unit ⊕ Fˣ :=
    { toFun := fun x ↦ by
        classical exact if hx : x = 0 then Sum.inl () else Sum.inr (Units.mk0 x hx)
      invFun := Sum.elim (fun _ ↦ 0) Units.val
      left_inv := fun x ↦ by classical by_cases hx : x = 0 <;> simp [hx]
      right_inv := fun s ↦ by classical rcases s with ⟨⟩ | u <;> simp }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_unique, hunits, add_comm]

private lemma two_eq_zero_iff_one_eq_neg_one {F : Type*} [DivisionRing F] :
    (2 : F) = 0 ↔ (-1 : Fˣ) = 1 := by
  constructor
  · intro h2
    ext
    exact neg_eq_iff_add_eq_zero.mpr (by rw [← one_add_one_eq_two] at h2; simpa using h2)
  · intro hneg
    have hval : (-1 : F) = 1 := congrArg Units.val hneg
    calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1 : F) := by nth_rw 2 [← hval]
      _ = 0 := add_neg_cancel 1

private lemma inSum_mul_left {F : Type*} [Field F] {G : Subgroup Fˣ} {g : Fˣ} (hg : g ∈ G)
    {x : F} (hx : ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = x) :
    ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = (g : F) * x := by
  rcases hx with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
  exact ⟨g * g₁, G.mul_mem hg hg₁, g * g₂, G.mul_mem hg hg₂, by simp [mul_add]⟩

private lemma inSum_sub {F : Type*} [Field F] {G : Subgroup Fˣ} (hidx : G.index = 3)
    {g₁ g₂ : Fˣ} (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) :
    ∃ h₁ ∈ G, ∃ h₂ ∈ G, (h₁ : F) + (h₂ : F) = (g₁ : F) - (g₂ : F) :=
  ⟨g₁, hg₁, -g₂, (Subgroup.neg_mem_iff_of_index_eq_three hidx).mpr hg₂,
    by simp [sub_eq_add_neg]⟩

private lemma exists_notMem_of_index_eq_three {G₀ : Type*} [Group G₀] {G : Subgroup G₀}
    (hidx : G.index = 3) : ∃ a : G₀, a ∉ G := by
  have hcard : Nat.card (G₀ ⧸ G) = 3 := hidx
  have hfin : Finite (G₀ ⧸ G) := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial (G₀ ⧸ G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q, hq⟩ := exists_ne (QuotientGroup.mk (s := G) 1)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨a, fun ha ↦ hq (QuotientGroup.eq.mpr (by simpa using G.inv_mem ha))⟩

private lemma units_inv_sq_mul {F : Type*} [Field F] {a b : Fˣ} :
    (a ^ 2 * b)⁻¹ = a * ((a ^ 3)⁻¹ * b⁻¹) := by
  ext; simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val]
  field_simp [a.ne_zero, b.ne_zero]

private lemma units_inv_mul {F : Type*} [Field F] {a b : Fˣ} :
    (a * b)⁻¹ = a ^ 2 * ((a ^ 3)⁻¹ * b⁻¹) := by
  ext; simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val]
  field_simp [a.ne_zero, b.ne_zero]

end Helpers

/-! ### 3. Leep–Shapiro Claim 1 -/

section ClaimOne

private lemma claimOne_caseA {F : Type*} [Field F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) (h4 : Nat.card F ≠ 4) {a : Fˣ} (ha : a ∉ G)
    (hpart : a ^ 2 ∉ G ∧ a ^ 3 ∈ G ∧
      ∀ x : Fˣ, x ∈ G ∨ (∃ g ∈ G, x = a * g) ∨ (∃ g ∈ G, x = a ^ 2 * g))
    (hA : ∀ g ∈ G, (1 : F) + (g : F) = 0 ∨ ∃ h ∈ G, (1 : F) + (g : F) = (h : F)) : False := by
  let K : Set F := insert 0 G.unitsVal
  have hK0 : (0 : F) ∈ K := Or.inl rfl
  have hK1 : (1 : F) ∈ K := Or.inr G.one_mem_unitsVal
  have hK_neg : ∀ {x : F}, x ∈ K → -x ∈ K := by
    rintro x (rfl | hx)
    · simp [K]
    · exact Or.inr ((Subgroup.neg_mem_unitsVal_iff_of_index_eq_three hidx).mpr hx)
  have hK_mul : ∀ {x y : F}, x ∈ K → y ∈ K → x * y ∈ K := by
    rintro x y (rfl | hx) hy
    · simp [K]
    · rcases hy with rfl | hy
      · simp [K]
      · exact Or.inr (Subgroup.mul_mem_unitsVal hx hy)
  have hK_inv : ∀ {x : F}, x ∈ K → x⁻¹ ∈ K := by
    rintro x (rfl | ⟨g, hg, rfl⟩)
    · simp [K]
    · exact Or.inr ⟨g⁻¹, G.inv_mem hg, by simp⟩
  have hK_add : ∀ {x y : F}, x ∈ K → y ∈ K → x + y ∈ K := by
    rintro x y (rfl | ⟨g₁, hg₁, rfl⟩) hy
    · simpa using hy
    · rcases hy with rfl | ⟨g₂, hg₂, rfl⟩
      · rw [add_zero]; exact Or.inr (Subgroup.coe_mem_unitsVal_iff.mpr hg₁)
      · have hsum : (g₁ : F) + (g₂ : F) = (g₁ : F) * (1 + ((g₁⁻¹ * g₂ : Fˣ) : F)) := by
          simp [mul_add]
        rw [hsum]
        rcases hA (g₁⁻¹ * g₂) (G.mul_mem (G.inv_mem hg₁) hg₂) with h0 | ⟨h, hh, hh_eq⟩
        · rw [h0, mul_zero]; exact hK0
        · rw [hh_eq]
          exact hK_mul (Or.inr (Subgroup.coe_mem_unitsVal_iff.mpr hg₁))
            (Or.inr (Subgroup.coe_mem_unitsVal_iff.mpr hh))
  have ha_notK : (a : F) ∉ K := by
    rintro (h0 | ⟨g, hg, hga⟩)
    · exact a.ne_zero h0
    · exact ha ((Units.val_inj.mp hga) ▸ hg)
  have h_all_coset2 : ∀ k ∈ G, ∃ h ∈ G, (k : F) + (a : F) = (a : F) ^ 2 * (h : F) := by
    intro k hk
    have hka_ne : (k : F) + (a : F) ≠ 0 := fun h0 ↦ ha_notK ((eq_neg_of_add_eq_zero_right h0) ▸
      hK_neg (Or.inr (Subgroup.coe_mem_unitsVal_iff.mpr hk)))
    let u := Units.mk0 ((k : F) + (a : F)) hka_ne
    have hu_notG : u ∉ G := fun huG ↦ ha_notK <| (show (a : F) = (u : F) + -(k : F) by simp [u]) ▸
      hK_add (Or.inr (Subgroup.coe_mem_unitsVal_iff.mpr huG))
        (hK_neg (Or.inr (Subgroup.coe_mem_unitsVal_iff.mpr hk)))
    have hu_notC1 : ¬ ∃ g ∈ G, u = a * g := by
      rintro ⟨g, hg, hgu⟩
      have hval : (k : F) + (a : F) = (a : F) * (g : F) := by simpa [u] using congrArg Units.val hgu
      have hg_ne1 : (g : F) - 1 ≠ 0 := fun hg0 ↦ by
        rw [sub_eq_zero.mp hg0, mul_one] at hval
        exact k.ne_zero (add_right_cancel (hval.trans (zero_add (a : F)).symm))
      have ha_eq : (a : F) = (k : F) * ((g : F) - 1)⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ hg_ne1).mpr (by linear_combination -hval)
      have hg_sub_K : (g : F) - 1 ∈ K := by
        rw [sub_eq_add_neg]
        exact hK_add (Or.inr (Subgroup.coe_mem_unitsVal_iff.mpr hg)) (hK_neg hK1)
      exact ha_notK (ha_eq ▸
        hK_mul (Or.inr (Subgroup.coe_mem_unitsVal_iff.mpr hk)) (hK_inv hg_sub_K))
    rcases hpart.2.2 u with huG | hC1 | ⟨h, hh, hC2⟩
    · exact (hu_notG huG).elim
    · exact (hu_notC1 hC1).elim
    · exact ⟨h, hh, by simpa [u] using congrArg Units.val hC2⟩
  obtain ⟨h₁, hh₁, h1_eq⟩ := h_all_coset2 1 G.one_mem
  have hG_bot : ∀ k ∈ G, k = 1 := by
    intro k hk
    obtain ⟨hk', hhk', hk_eq⟩ := h_all_coset2 k hk
    let c : Fˣ := hk'⁻¹ * h₁
    have hcG : c ∈ G := G.mul_mem (G.inv_mem hhk') hh₁
    have hmul : (c : F) * ((k : F) + (a : F)) = 1 + (a : F) := by
      calc (c : F) * ((k : F) + (a : F)) = (c : F) * ((a : F) ^ 2 * (hk' : F)) := by rw [hk_eq]
        _ = (a : F) ^ 2 * ((hk' : F) * (c : F)) := by ring
        _ = (a : F) ^ 2 * (h₁ : F) := by simp [c]
        _ = 1 + (a : F) := by simpa using h1_eq.symm
    have hlin : (1 - (c : F)) * (a : F) = (c : F) * (k : F) - 1 := by linear_combination -hmul
    have hc1 : c = 1 := by
      by_contra hc_ne
      have h1c_ne : 1 - (c : F) ≠ 0 := sub_ne_zero.mpr (fun h ↦ hc_ne (Units.ext h.symm))
      have ha_eq : (a : F) = ((c : F) * (k : F) - 1) * (1 - (c : F))⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ h1c_ne).mpr (by linear_combination hlin)
      have hnum : (c : F) * (k : F) - 1 ∈ K := by
        rw [sub_eq_add_neg]
        exact hK_add (hK_mul (Or.inr (Subgroup.coe_mem_unitsVal_iff.mpr hcG))
          (Or.inr (Subgroup.coe_mem_unitsVal_iff.mpr hk))) (hK_neg hK1)
      have hden : 1 - (c : F) ∈ K := by
        rw [sub_eq_add_neg]
        exact hK_add hK1 (hK_neg (Or.inr (Subgroup.coe_mem_unitsVal_iff.mpr hcG)))
      exact ha_notK (ha_eq ▸ hK_mul hnum (hK_inv hden))
    rw [hc1, Units.val_one, sub_self, zero_mul, one_mul] at hlin
    exact Units.ext (eq_of_sub_eq_zero hlin.symm)
  have hsub : Subsingleton G :=
    ⟨fun x y ↦ Subtype.ext ((hG_bot x.val x.property).trans (hG_bot y.val y.property).symm)⟩
  exact h4 (natCard_field_of_card_subgroup hidx one_ne_zero Nat.card_unique)

private lemma claimOne_caseB {F : Type*} [Field F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) (h7 : Nat.card F ≠ 7) {a : Fˣ} (ha : a ∉ G)
    (hpart : a ^ 2 ∉ G ∧ a ^ 3 ∈ G ∧
      ∀ x : Fˣ, x ∈ G ∨ (∃ g ∈ G, x = a * g) ∨ (∃ g ∈ G, x = a ^ 2 * g))
    (hnot_add : ¬ ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = (a : F))
    {g₀ : Fˣ} (hg₀ : g₀ ∈ G) (hg₀_ne0 : (1 : F) + (g₀ : F) ≠ 0)
    (hg₀_notG : ∀ h ∈ G, (1 : F) + (g₀ : F) ≠ (h : F)) : False := by
  have hnot_C1 : ∀ {u : Fˣ}, (∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = (u : F)) →
      ¬ ∃ g ∈ G, u = a * g := by
    intro u ⟨g₁, hg₁, g₂, hg₂, hsum⟩ ⟨g, hg, hgu⟩
    apply hnot_add
    refine ⟨g₁ * g⁻¹, G.mul_mem hg₁ (G.inv_mem hg), g₂ * g⁻¹, G.mul_mem hg₂ (G.inv_mem hg), ?_⟩
    have hval : (u : F) = (a : F) * (g : F) := by simpa using congrArg Units.val hgu
    calc ((g₁ * g⁻¹ : Fˣ) : F) + ((g₂ * g⁻¹ : Fˣ) : F)
        = ((g₁ : F) + (g₂ : F)) * (g : F)⁻¹ := by simp [add_mul]
      _ = (a : F) := by rw [hsum, hval, mul_inv_cancel_right₀ g.ne_zero]
  have h_mem_G_or_C2 : ∀ {u : Fˣ}, (∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = (u : F)) →
      u ∈ G ∨ ∃ h ∈ G, u = a ^ 2 * h := fun hu ↦
    (hpart.2.2 _).imp_right (fun h ↦ h.resolve_left (hnot_C1 hu))
  have h_prod_C2_not_add : ∀ {u₁ u₂ : Fˣ},
      (∃ h₁ ∈ G, u₁ = a ^ 2 * h₁) → (∃ h₂ ∈ G, u₂ = a ^ 2 * h₂) →
      ¬ ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = (u₁ : F) * (u₂ : F) := by
    intro u₁ u₂ ⟨h₁, hh₁, hu₁⟩ ⟨h₂, hh₂, hu₂⟩ hsum
    apply hnot_C1 (u := u₁ * u₂) (by simpa using hsum)
    exact ⟨a ^ 3 * (h₁ * h₂), G.mul_mem hpart.2.1 (G.mul_mem hh₁ hh₂),
      by ext; simp [hu₁, hu₂]; ring⟩
  let v₀ := Units.mk0 ((1 : F) + (g₀ : F)) hg₀_ne0
  have hv₀_notG : v₀ ∉ G := fun hvG ↦ hg₀_notG v₀ hvG rfl
  have hv₀_C2 : ∃ h₀ ∈ G, v₀ = a ^ 2 * h₀ :=
    (h_mem_G_or_C2 ⟨1, G.one_mem, g₀, hg₀, rfl⟩).resolve_left hv₀_notG
  have h2_ne : (2 : F) ≠ 0 := fun h2 ↦ by
    have hsq : ((v₀ : F) * (v₀ : F)) = 1 + (g₀ : F) ^ 2 := by
      calc (v₀ : F) * (v₀ : F) = 1 + (g₀ : F) ^ 2 + (2 : F) * (g₀ : F) := by simp [v₀]; ring
        _ = 1 + (g₀ : F) ^ 2 := by rw [h2, zero_mul, add_zero]
    exact h_prod_C2_not_add hv₀_C2 hv₀_C2
      ⟨1, G.one_mem, g₀ ^ 2, G.pow_mem hg₀ 2, by simp [hsq]⟩
  let twoU := Units.mk0 (2 : F) h2_ne
  have htwo_sum : ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = (twoU : F) :=
    ⟨1, G.one_mem, 1, G.one_mem, by simp [twoU, one_add_one_eq_two]⟩
  rcases h_mem_G_or_C2 htwo_sum with htwoG | htwoC2
  · have hg₀_ne1 : g₀ ≠ 1 := fun h1 ↦
      hv₀_notG ((Units.ext (by simp [v₀, twoU, h1, one_add_one_eq_two]) : v₀ = twoU) ▸ htwoG)
    let w₁ := Units.mk0 ((1 : F) - (g₀ : F)) (sub_ne_zero.mpr (fun h ↦ hg₀_ne1 (Units.ext h.symm)))
    have hw1_sum : ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = (w₁ : F) :=
      inSum_sub hidx G.one_mem hg₀
    have hw1_G : w₁ ∈ G := by
      rcases h_mem_G_or_C2 hw1_sum with hwG | hwC2
      · exact hwG
      · exfalso; apply h_prod_C2_not_add hv₀_C2 hwC2
        have hdiff : (v₀ : F) * (w₁ : F) = (1 : F) - ((g₀ ^ 2 : Fˣ) : F) := by simp [v₀, w₁]; ring
        rw [hdiff]; exact inSum_sub hidx G.one_mem (G.pow_mem hg₀ 2)
    have hdiff_C2 : ∃ h ∈ G, v₀ * w₁ = a ^ 2 * h :=
      let ⟨h₀, hh₀, hv₀_eq⟩ := hv₀_C2
      ⟨h₀ * w₁, G.mul_mem hh₀ hw1_G, by rw [hv₀_eq, mul_assoc]⟩
    have hw2_ne : (1 : F) + (g₀ : F) ^ 2 ≠ 0 := fun h0 ↦ by
      have hsq : v₀ * v₀ = twoU * g₀ := by
        ext; calc ((v₀ * v₀ : Fˣ) : F) = (1 + (g₀ : F) ^ 2) + 2 * (g₀ : F) := by simp [v₀]; ring
          _ = ((twoU * g₀ : Fˣ) : F) := by rw [h0, zero_add]; simp [twoU]
      rcases hv₀_C2 with ⟨h₀, hh₀, hv₀_eq⟩
      exact (Subgroup.coset_disjoint_of_index_eq_three ha hpart.1 (v₀ * v₀)).1
        ⟨hsq ▸ G.mul_mem htwoG hg₀,
         ⟨a ^ 3 * (h₀ * h₀), G.mul_mem hpart.2.1 (G.mul_mem hh₀ hh₀), by ext; simp [hv₀_eq]; ring⟩⟩
    let w₂ := Units.mk0 ((1 : F) + (g₀ : F) ^ 2) hw2_ne
    have hw2_notG : w₂ ∉ G := fun hw2G ↦ h_prod_C2_not_add hv₀_C2 hv₀_C2
      ⟨w₂, hw2G, twoU * g₀, G.mul_mem htwoG hg₀, by simp [w₂, twoU, v₀]; ring⟩
    have hw2_C2 : ∃ h ∈ G, w₂ = a ^ 2 * h :=
      (h_mem_G_or_C2 ⟨1, G.one_mem, g₀ ^ 2, G.pow_mem hg₀ 2, by simp [w₂]⟩).resolve_left hw2_notG
    apply h_prod_C2_not_add hdiff_C2 hw2_C2
    have h4th : ((v₀ * w₁ : Fˣ) : F) * (w₂ : F) = (1 : F) - ((g₀ ^ 4 : Fˣ) : F) := by
      simp [v₀, w₁, w₂]; ring
    rw [h4th]; exact inSum_sub hidx G.one_mem (G.pow_mem hg₀ 4)
  · have htwo_notG : twoU ∉ G := fun hG ↦
      (Subgroup.coset_disjoint_of_index_eq_three ha hpart.1 twoU).2.1 ⟨hG, htwoC2⟩
    have h4_not_sum : ¬ ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = (4 : F) := fun h4s ↦
      h_prod_C2_not_add htwoC2 htwoC2 (by
        have h22 : (twoU : F) * (twoU : F) = 4 := by simp only [twoU, Units.val_mk0]; norm_num
        rwa [h22])
    have h_step : ∀ g ∈ G, g ≠ 1 → g ≠ -1 → ∃ u ∈ G, (u : F) = 1 + (g : F) := by
      intro g hg hg1 hgm1
      let u := Units.mk0 (1 + (g : F)) (fun h0 ↦ hgm1 (Units.ext (eq_neg_of_add_eq_zero_right h0)))
      by_contra hnot
      rcases (h_mem_G_or_C2 ⟨1, G.one_mem, g, hg, rfl⟩).resolve_left (fun huG ↦ hnot ⟨u, huG, rfl⟩)
        with ⟨hu, hhu, hu_eq⟩
      rcases htwoC2 with ⟨h₂, hh₂, htwo_eq⟩
      let v := Units.mk0 (1 - (g : F)) (sub_ne_zero.mpr (fun h ↦ hg1 (Units.ext h.symm)))
      have hv_sum : ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = (v : F) :=
        inSum_sub hidx G.one_mem hg
      rcases h_mem_G_or_C2 hv_sum with hvG | hvC2
      · let q : Fˣ := u * twoU⁻¹
        have hqG : q ∈ G := by
          have : q = hu * h₂⁻¹ := by
            dsimp [q]; rw [hu_eq, htwo_eq]; ext; simp; field_simp [a.ne_zero]
          exact this ▸ G.mul_mem hhu (G.inv_mem hh₂)
        have hvt_sum : ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = ((v * twoU⁻¹ : Fˣ) : F) := by
          have hval : ((v * twoU⁻¹ : Fˣ) : F) = (1 : F) - (q : F) := by
            simp only [q, Units.val_mul, Units.val_inv_eq_inv_val, u, v, twoU, Units.val_mk0]
            field_simp [h2_ne]; ring
          rw [hval]; exact inSum_sub hidx G.one_mem hqG
        apply hnot_C1 hvt_sum
        refine ⟨(a ^ 3)⁻¹ * v * h₂⁻¹,
          G.mul_mem (G.mul_mem (G.inv_mem hpart.2.1) hvG) (G.inv_mem hh₂), ?_⟩
        rw [htwo_eq, mul_comm v _, units_inv_sq_mul]
        simp [mul_assoc, mul_comm]
      · apply h_prod_C2_not_add ⟨hu, hhu, hu_eq⟩ hvC2
        have hmul : (u : F) * (v : F) = (1 : F) - ((g ^ 2 : Fˣ) : F) := by simp [u, v]; ring
        rw [hmul]; exact inSum_sub hidx G.one_mem (G.pow_mem hg 2)
    have hG_two : ∀ g ∈ G, g = 1 ∨ g = -1 := by
      intro g hg
      by_contra hne
      push Not at hne
      obtain ⟨u₁, hu₁G, hu₁_eq⟩ := h_step g hg hne.1 hne.2
      have hu₁_ne1 : u₁ ≠ 1 := fun h1 ↦ g.ne_zero <| by
        have : (1 : F) + (g : F) = 1 := hu₁_eq.symm.trans (by simp [h1])
        linear_combination this
      have hu₁_nem1 : u₁ ≠ -1 := fun hm1 ↦ htwo_notG <| by
        have : (1 : F) + (g : F) = -1 := hu₁_eq.symm.trans (by simp [hm1])
        exact (Units.ext (by simp [twoU]; linear_combination this) : twoU = -g) ▸
          (Subgroup.neg_mem_iff_of_index_eq_three hidx).mpr hg
      obtain ⟨u₂, hu₂G, hu₂_eq⟩ := h_step (-g)
        ((Subgroup.neg_mem_iff_of_index_eq_three hidx).mpr hg)
        (fun h ↦ hne.2 (by rw [← neg_neg g, h])) (fun h ↦ hne.1 (neg_inj.mp h))
      have hu₂_ne1 : u₂ ≠ 1 := fun h1 ↦ g.ne_zero <| by
        have : (1 : F) - (g : F) = 1 := by simpa [sub_eq_add_neg, h1] using hu₂_eq.symm
        linear_combination -this
      have hu₂_nem1 : u₂ ≠ -1 := fun hm1 ↦ htwo_notG <| by
        have : (1 : F) - (g : F) = -1 := by simpa [sub_eq_add_neg, hm1] using hu₂_eq.symm
        exact (Units.ext (by simp [twoU]; linear_combination this) : twoU = g) ▸ hg
      obtain ⟨w₁, hw₁G, hw₁_eq⟩ := h_step u₁ hu₁G hu₁_ne1 hu₁_nem1
      obtain ⟨w₂, hw₂G, hw₂_eq⟩ := h_step u₂ hu₂G hu₂_ne1 hu₂_nem1
      apply h4_not_sum
      refine ⟨w₁, hw₁G, w₂, hw₂G, ?_⟩
      rw [hw₁_eq, hw₂_eq, hu₁_eq, hu₂_eq]; simp only [Units.val_neg]; ring
    have h1_ne_m1 : (-1 : Fˣ) ≠ 1 := mt two_eq_zero_iff_one_eq_neg_one.mpr h2_ne
    let e : Fin 2 → G := ![⟨1, G.one_mem⟩, ⟨-1, Subgroup.neg_one_mem_of_index_eq_three hidx⟩]
    have hinj : Function.Injective e := fun i j hij ↦ by
      have hval := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp_all [e, h1_ne_m1.symm]
    have hsurj : Function.Surjective e := by
      rintro ⟨g, hg⟩
      rcases hG_two g hg with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    have hcardG : Nat.card G = 2 := by
      rw [← Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩), Nat.card_fin]
    exact h7 (natCard_field_of_card_subgroup hidx (by omega) hcardG)

/-- **Leep–Shapiro Claim 1.** Over an arbitrary field `F` (finite or infinite) with `Nat.card F ≠ 4`
and `Nat.card F ≠ 7`, if `G : Subgroup Fˣ` has index `3`, then every unit outside `G` is a sum of
two elements of `G`. -/
theorem coset_subset_add_of_index_eq_three {F : Type*} [Field F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) (h4 : Nat.card F ≠ 4) (h7 : Nat.card F ≠ 7)
    {x : Fˣ} (hx : x ∉ G) :
    ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = (x : F) := by
  by_contra hnot_add
  have hpart := Subgroup.coset_partition_of_index_eq_three hidx hx
  by_cases hA : ∀ g ∈ G, (1 : F) + (g : F) = 0 ∨ ∃ h ∈ G, (1 : F) + (g : F) = (h : F)
  · exact claimOne_caseA hidx h4 hx hpart hA
  · push Not at hA
    rcases hA with ⟨g₀, hg₀, hg₀_ne0, hg₀_notG⟩
    exact claimOne_caseB hidx h7 hx hpart hnot_add hg₀ hg₀_ne0 hg₀_notG

end ClaimOne

/-! ### 4. Leep–Shapiro Theorem 1 -/

section TheoremOne

private lemma thmOne_charNeTwo {F : Type*} [Field F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) (h7 : Nat.card F ≠ 7) (h13 : Nat.card F ≠ 13)
    (hnot1 : ¬ ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = 1) (h2 : (2 : F) ≠ 0) : False := by
  have hnot_inG : ∀ {u : Fˣ}, u ∈ G → ¬ ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = (u : F) := by
    intro u hu ⟨g₁, hg₁, g₂, hg₂, hsum⟩
    apply hnot1
    refine ⟨u⁻¹ * g₁, G.mul_mem (G.inv_mem hu) hg₁, u⁻¹ * g₂, G.mul_mem (G.inv_mem hu) hg₂, ?_⟩
    calc ((u⁻¹ * g₁ : Fˣ) : F) + ((u⁻¹ * g₂ : Fˣ) : F)
        = (u : F)⁻¹ * ((g₁ : F) + (g₂ : F)) := by simp [mul_add]
      _ = 1 := by rw [hsum, inv_mul_cancel₀ u.ne_zero]
  let a := Units.mk0 (2 : F) h2
  have ha_notG : a ∉ G := fun haG ↦
    hnot_inG haG ⟨1, G.one_mem, 1, G.one_mem, by simp [a, one_add_one_eq_two]⟩
  have hpart := Subgroup.coset_partition_of_index_eq_three hidx ha_notG
  have h_one_sub_sq : ∀ {g : Fˣ}, g ∈ G → g ≠ 1 → g ≠ -1 →
      (∃ h ∈ G, (1 : F) + (g : F) = (a : F) ^ 2 * (h : F)) ∧
      (∃ h ∈ G, (1 : F) - (g : F) = (a : F) ^ 2 * (h : F)) ∧
      (∃ h ∈ G, (1 : F) - (g : F) ^ 2 = (a : F) * (h : F)) := by
    intro g hg hg1 hgm1
    let u := Units.mk0 (1 + (g : F)) (fun h0 ↦ hgm1 (Units.ext (eq_neg_of_add_eq_zero_right h0)))
    let v := Units.mk0 (1 - (g : F)) (sub_ne_zero.mpr (fun h ↦ hg1 (Units.ext h.symm)))
    have hu_notG : u ∉ G := fun huG ↦ hnot_inG huG ⟨1, G.one_mem, g, hg, by simp [u]⟩
    have hv_notG : v ∉ G := fun hvG ↦ hnot_inG hvG (inSum_sub hidx G.one_mem hg)
    have huv_notG : u * v ∉ G := fun huvG ↦ hnot_inG huvG <| by
      have hval : ((u * v : Fˣ) : F) = (1 : F) - ((g ^ 2 : Fˣ) : F) := by simp [u, v]; ring
      rw [hval]; exact inSum_sub hidx G.one_mem (G.pow_mem hg 2)
    have h_mixed : ∀ {w₁ w₂ h₁ h₂ : Fˣ}, h₁ ∈ G → h₂ ∈ G → w₁ * w₂ = u * v →
        (w₁ = a * h₁ ∧ w₂ = a ^ 2 * h₂) → False := by
      rintro w₁ w₂ h₁ h₂ hh₁ hh₂ hw ⟨hw₁, hw₂⟩
      exact huv_notG ((by rw [← hw, hw₁, hw₂]; ext; simp; ring : u * v = a ^ 3 * (h₁ * h₂)) ▸
        G.mul_mem hpart.2.1 (G.mul_mem hh₁ hh₂))
    have hu_coset := (hpart.2.2 u).resolve_left hu_notG
    have hv_coset := (hpart.2.2 v).resolve_left hv_notG
    have hu_C2 : ∃ h ∈ G, u = a ^ 2 * h := by
      rcases hu_coset with ⟨h₁, hh₁, hu_eq⟩ | hu_C2
      · rcases hv_coset with ⟨h₂, hh₂, hv_eq⟩ | ⟨h₂, hh₂, hv_eq⟩
        · exfalso; apply hnot1
          refine ⟨h₁, hh₁, h₂, hh₂, ?_⟩
          have h2eq : (a : F) * ((h₁ : F) + (h₂ : F)) = (a : F) := by
            calc (a : F) * ((h₁ : F) + (h₂ : F)) = (u : F) + (v : F) := by
                  rw [mul_add, hu_eq, hv_eq]; simp
              _ = (a : F) := by simp [u, v, a]; ring
          exact mul_left_cancel₀ a.ne_zero (h2eq.trans (mul_one (a : F)).symm)
        · exact (h_mixed hh₁ hh₂ rfl ⟨hu_eq, hv_eq⟩).elim
      · exact hu_C2
    have hv_C2 : ∃ h ∈ G, v = a ^ 2 * h := by
      rcases hu_C2 with ⟨h₁, hh₁, hu_eq⟩
      rcases hv_coset with ⟨h₂, hh₂, hv_eq⟩ | hv_C2
      · exact (h_mixed hh₂ hh₁ (mul_comm v u) ⟨hv_eq, hu_eq⟩).elim
      · exact hv_C2
    rcases hu_C2 with ⟨h₁, hh₁, hu_eq⟩; rcases hv_C2 with ⟨h₂, hh₂, hv_eq⟩
    refine ⟨⟨h₁, hh₁, by simpa [u] using congrArg Units.val hu_eq⟩,
      ⟨h₂, hh₂, by simpa [v] using congrArg Units.val hv_eq⟩,
      ⟨a ^ 3 * (h₁ * h₂), G.mul_mem hpart.2.1 (G.mul_mem hh₁ hh₂), ?_⟩⟩
    have huv_eq : ((u * v : Fˣ) : F) = (a : F) * ((a ^ 3 * (h₁ * h₂) : Fˣ) : F) :=
      congrArg Units.val (by ext; simp [hu_eq, hv_eq]; ring : u * v = a * (a ^ 3 * (h₁ * h₂)))
    have hmul : 1 - (g : F) ^ 2 = (u : F) * (v : F) := by simp [u, v]; ring
    simpa [hmul] using huv_eq
  have hG_four : ∀ g ∈ G, g = 1 ∨ g = -1 ∨ g ^ 2 = -1 := by
    intro g hg
    by_contra hne
    push Not at hne
    rcases hne with ⟨hg1, hgm1, hg2m1⟩
    have hg2_1 : g ^ 2 ≠ 1 := fun hsq1 ↦ by
      have : ((g : F) - 1) * ((g : F) + 1) = 0 := by
        have hval : (g : F) ^ 2 = 1 := by simpa using congrArg Units.val hsq1
        linear_combination hval
      rcases mul_eq_zero.mp this with h1 | hm1
      · exact hg1 (Units.ext (sub_eq_zero.mp h1))
      · exact hgm1 (Units.ext (by simp only [Units.val_neg, Units.val_one]; linear_combination hm1))
    obtain ⟨_, _, ⟨h₁, hh₁, h1sq⟩⟩ := h_one_sub_sq hg hg1 hgm1
    obtain ⟨_, ⟨h₂, hh₂, h2sq⟩, _⟩ := h_one_sub_sq (G.pow_mem hg 2) hg2_1 hg2m1
    apply (Subgroup.coset_disjoint_of_index_eq_three ha_notG hpart.1 (a * h₁)).2.2
    exact ⟨⟨h₁, hh₁, rfl⟩, ⟨h₂, hh₂, by ext; simpa using h1sq.symm.trans h2sq⟩⟩
  have h1_ne_m1 : (-1 : Fˣ) ≠ 1 := mt two_eq_zero_iff_one_eq_neg_one.mpr h2
  by_cases hi : ∃ i ∈ G, i ^ 2 = -1
  · rcases hi with ⟨i, hiG, hi2⟩
    have hi_ne1 : i ≠ 1 := fun h1 ↦ h1_ne_m1 (by simpa [h1] using hi2.symm)
    have hi_nem1 : i ≠ -1 := fun hm1 ↦ h1_ne_m1 (by simpa [hm1] using hi2.symm)
    have hi_ne_mi : i ≠ -i := fun h ↦ (mul_ne_zero h2 i.ne_zero) <| by
      have : (i : F) = -(i : F) := by simpa using congrArg Units.val h
      linear_combination this
    have hmi_ne1 : -i ≠ 1 := fun h ↦ hi_nem1 (neg_eq_iff_eq_neg.mp h)
    have hmi_nem1 : -i ≠ -1 := fun h ↦ hi_ne1 (neg_inj.mp h)
    have hmem_four : ∀ g ∈ G, g = 1 ∨ g = -1 ∨ g = i ∨ g = -i := by
      intro g hg
      rcases hG_four g hg with rfl | rfl | hg2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · have hdiff : ((g : F) - (i : F)) * ((g : F) + (i : F)) = 0 := by
          have hgval : (g : F) ^ 2 = -1 := by simpa using congrArg Units.val hg2
          have hival : (i : F) ^ 2 = -1 := by simpa using congrArg Units.val hi2
          linear_combination hgval - hival
        rcases mul_eq_zero.mp hdiff with hgi | hgmi
        · exact Or.inr (Or.inr (Or.inl (Units.ext (sub_eq_zero.mp hgi))))
        · exact Or.inr (Or.inr (Or.inr
            (Units.ext (by simp only [Units.val_neg]; linear_combination hgmi))))
    let e : Fin 4 → G :=
      ![⟨1, G.one_mem⟩, ⟨-1, Subgroup.neg_one_mem_of_index_eq_three hidx⟩, ⟨i, hiG⟩,
        ⟨-i, (Subgroup.neg_mem_iff_of_index_eq_three hidx).mpr hiG⟩]
    have hinj : Function.Injective e := fun j k hjk ↦ by
      have hval := congrArg Subtype.val hjk
      fin_cases j <;> fin_cases k <;> dsimp [e] at hval
      all_goals (first
        | rfl | exact absurd hval h1_ne_m1.symm | exact absurd hval h1_ne_m1
        | exact absurd hval hi_ne1.symm | exact absurd hval hi_ne1
        | exact absurd hval hi_nem1.symm | exact absurd hval hi_nem1
        | exact absurd hval hmi_ne1.symm | exact absurd hval hmi_ne1
        | exact absurd hval hmi_nem1.symm | exact absurd hval hmi_nem1
        | exact absurd hval hi_ne_mi | exact absurd hval hi_ne_mi.symm)
    have hsurj : Function.Surjective e := by
      rintro ⟨g, hg⟩
      rcases hmem_four g hg with rfl | rfl | rfl | rfl <;>
        [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
    have hcardG : Nat.card G = 4 := by
      rw [← Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩), Nat.card_fin]
    exact h13 (natCard_field_of_card_subgroup hidx (by omega) hcardG)
  · push Not at hi
    let e : Fin 2 → G := ![⟨1, G.one_mem⟩, ⟨-1, Subgroup.neg_one_mem_of_index_eq_three hidx⟩]
    have hinj : Function.Injective e := fun j k hjk ↦ by
      have hval := congrArg Subtype.val hjk
      fin_cases j <;> fin_cases k <;> simp_all [e, h1_ne_m1.symm]
    have hsurj : Function.Surjective e := by
      rintro ⟨g, hg⟩
      rcases hG_four g hg with rfl | rfl | hg2
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact (hi g hg hg2).elim
    have hcardG : Nat.card G = 2 := by
      rw [← Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩), Nat.card_fin]
    exact h7 (natCard_field_of_card_subgroup hidx (by omega) hcardG)

private lemma thmOne_charTwo {F : Type*} [Field F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) (h4 : Nat.card F ≠ 4) (h16 : Nat.card F ≠ 16)
    (hnot1 : ¬ ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = 1) (h2 : (2 : F) = 0) : False := by
  have hneg_self : ∀ x : F, -x = x := fun x ↦ by
    calc -x = -x + 2 * x := by rw [h2, zero_mul, add_zero]
      _ = x := by ring
  have hadd_sq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y ↦ by
    calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]
  have hsq_inj : Function.Injective (fun g : Fˣ ↦ g ^ 2) := fun g₁ g₂ hsq ↦ by
    dsimp only at hsq
    have hval : ((g₁ : F) + (g₂ : F)) ^ 2 = 0 := by
      rw [hadd_sq, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hsq]
      calc (g₂ : F) ^ 2 + (g₂ : F) ^ 2 = 2 * (g₂ : F) ^ 2 := by ring
        _ = 0 := by rw [h2, zero_mul]
    exact Units.ext ((eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hval)).trans (hneg_self _))
  have hnot_inG : ∀ {x : F}, (∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = x) →
      ∀ g ∈ G, (g : F) ≠ x := by
    intro x ⟨g₁, hg₁, g₂, hg₂, hsum⟩ g hg hgx
    apply hnot1
    refine ⟨g⁻¹ * g₁, G.mul_mem (G.inv_mem hg) hg₁, g⁻¹ * g₂, G.mul_mem (G.inv_mem hg) hg₂, ?_⟩
    calc ((g⁻¹ * g₁ : Fˣ) : F) + ((g⁻¹ * g₂ : Fˣ) : F)
        = (g : F)⁻¹ * ((g₁ : F) + (g₂ : F)) := by simp [mul_add]
      _ = 1 := by rw [hsum, ← hgx, inv_mul_cancel₀ g.ne_zero]
  obtain ⟨a, ha⟩ := exists_notMem_of_index_eq_three hidx
  have hpart := Subgroup.coset_partition_of_index_eq_three hidx ha
  let inC1 : F → Prop := fun x ↦ ∃ h ∈ G, x = (a : F) * (h : F)
  let inC2 : F → Prop := fun x ↦ ∃ h ∈ G, x = (a : F) ^ 2 * (h : F)
  have hC1_disj_C2 : ∀ x : F, ¬ (inC1 x ∧ inC2 x) := by
    rintro x ⟨⟨h₁, hh₁, hx₁⟩, ⟨h₂, hh₂, hx₂⟩⟩
    let u := Units.mk0 x (by rw [hx₁]; exact mul_ne_zero a.ne_zero h₁.ne_zero)
    exact (Subgroup.coset_disjoint_of_index_eq_three ha hpart.1 u).2.2
      ⟨⟨h₁, hh₁, Units.ext (by simp [u, hx₁])⟩, ⟨h₂, hh₂, Units.ext (by simp [u, hx₂])⟩⟩
  have h_trichotomy : ∀ {x : F}, x ≠ 0 → (∀ g ∈ G, (g : F) ≠ x) → inC1 x ∨ inC2 x := by
    intro x hx0 hxnotG
    let u := Units.mk0 x hx0
    rcases (hpart.2.2 u).resolve_left (fun huG ↦ hxnotG u huG rfl) with
      ⟨h, hh, hu⟩ | ⟨h, hh, hu⟩
    · exact Or.inl ⟨h, hh, by simpa [u] using congrArg Units.val hu⟩
    · exact Or.inr ⟨h, hh, by simpa [u] using congrArg Units.val hu⟩
  have hC1_mul_G : ∀ {x : F} {g : Fˣ}, inC1 x → g ∈ G → inC1 ((g : F) * x) := by
    rintro x g ⟨h, hh, rfl⟩ hg; exact ⟨g * h, G.mul_mem hg hh, by simp [mul_left_comm]⟩
  have hC2_mul_G : ∀ {x : F} {g : Fˣ}, inC2 x → g ∈ G → inC2 ((g : F) * x) := by
    rintro x g ⟨h, hh, rfl⟩ hg; exact ⟨g * h, G.mul_mem hg hh, by simp [mul_left_comm]⟩
  let S1 : Fˣ → Prop := fun g ↦ g ∈ G ∧ g ≠ 1 ∧ inC1 (1 + (g : F))
  let S2 : Fˣ → Prop := fun g ↦ g ∈ G ∧ g ≠ 1 ∧ inC2 (1 + (g : F))
  have hG_part : ∀ g ∈ G, g = 1 ∨ S1 g ∨ S2 g := fun g hg ↦ by
    by_cases hg1 : g = 1
    · exact Or.inl hg1
    · have h1g_ne : 1 + (g : F) ≠ 0 := fun h0 ↦ hg1 <| Units.ext <|
        (eq_neg_of_add_eq_zero_right h0).trans (hneg_self 1)
      rcases h_trichotomy h1g_ne (hnot_inG ⟨1, G.one_mem, g, hg, rfl⟩) with hC1 | hC2
      · exact Or.inr (Or.inl ⟨hg, hg1, hC1⟩)
      · exact Or.inr (Or.inr ⟨hg, hg1, hC2⟩)
  have hS1_add : ∀ {x y : Fˣ}, S1 x → S1 y → x ≠ y →
      inC2 ((x : F) + (y : F)) ∧ S2 (x * y⁻¹) := by
    intro x y ⟨hxG, _, hx1⟩ ⟨hyG, _, hy1⟩ hxy
    have hsum_ne : (x : F) + (y : F) ≠ 0 := fun h0 ↦ hxy <| Units.ext <|
      (eq_neg_of_add_eq_zero_left h0).trans (hneg_self _)
    have hsum_C2 : inC2 ((x : F) + (y : F)) := by
      rcases h_trichotomy hsum_ne (hnot_inG ⟨x, hxG, y, hyG, rfl⟩) with ⟨h₀, hh₀, h0_eq⟩ | hC2
      · exfalso
        rcases hx1 with ⟨h₁, hh₁, hx1_eq⟩; rcases hy1 with ⟨h₂, hh₂, hy1_eq⟩
        have heq_a : (a : F) * ((h₁ : F) + (h₂ : F)) = (a : F) * (h₀ : F) := by
          have h12 : (1 + (x : F)) + (1 + (y : F)) = (x : F) + (y : F) := by
            calc (1 + (x : F)) + (1 + (y : F)) = 2 + ((x : F) + (y : F)) := by ring
              _ = (x : F) + (y : F) := by rw [h2, zero_add]
          rw [mul_add, ← hx1_eq, ← hy1_eq, h12, h0_eq]
        exact hnot_inG ⟨h₁, hh₁, h₂, hh₂, mul_left_cancel₀ a.ne_zero heq_a⟩ h₀ hh₀ rfl
      · exact hC2
    refine ⟨hsum_C2, G.mul_mem hxG (G.inv_mem hyG), fun h ↦ hxy (mul_inv_eq_one.mp h), ?_⟩
    have hval : 1 + ((x * y⁻¹ : Fˣ) : F) = ((y⁻¹ : Fˣ) : F) * ((x : F) + (y : F)) := by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp [y.ne_zero]; ring
    rw [hval]; exact hC2_mul_G hsum_C2 (G.inv_mem hyG)
  have hS2_add : ∀ {u v : Fˣ}, S2 u → S2 v → u ≠ v →
      inC1 ((u : F) + (v : F)) ∧ S1 (u * v⁻¹) := by
    intro u v ⟨huG, _, hu2⟩ ⟨hvG, _, hv2⟩ huv
    have hsum_ne : (u : F) + (v : F) ≠ 0 := fun h0 ↦ huv <| Units.ext <|
      (eq_neg_of_add_eq_zero_left h0).trans (hneg_self _)
    have hsum_C1 : inC1 ((u : F) + (v : F)) := by
      rcases h_trichotomy hsum_ne (hnot_inG ⟨u, huG, v, hvG, rfl⟩) with hC1 | ⟨h₀, hh₀, h0_eq⟩
      · exact hC1
      · exfalso
        rcases hu2 with ⟨h₁, hh₁, hu2_eq⟩; rcases hv2 with ⟨h₂, hh₂, hv2_eq⟩
        have heq_a2 : (a : F) ^ 2 * ((h₁ : F) + (h₂ : F)) = (a : F) ^ 2 * (h₀ : F) := by
          have h12 : (1 + (u : F)) + (1 + (v : F)) = (u : F) + (v : F) := by
            calc (1 + (u : F)) + (1 + (v : F)) = 2 + ((u : F) + (v : F)) := by ring
              _ = (u : F) + (v : F) := by rw [h2, zero_add]
          rw [mul_add, ← hu2_eq, ← hv2_eq, h12, h0_eq]
        exact hnot_inG ⟨h₁, hh₁, h₂, hh₂,
          mul_left_cancel₀ (pow_ne_zero 2 a.ne_zero) heq_a2⟩ h₀ hh₀ rfl
    refine ⟨hsum_C1, G.mul_mem huG (G.inv_mem hvG), fun h ↦ huv (mul_inv_eq_one.mp h), ?_⟩
    have hval : 1 + ((u * v⁻¹ : Fˣ) : F) = ((v⁻¹ : Fˣ) : F) * ((u : F) + (v : F)) := by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp [v.ne_zero]; ring
    rw [hval]; exact hC1_mul_G hsum_C1 (G.inv_mem hvG)
  have hS1_no_three : ∀ x y z : Fˣ, S1 x → S1 y → S1 z →
      x ≠ y → x ≠ z → y ≠ z → False := by
    intro x y z hx hy hz hxy hxz hyz
    have hsum_C1 := (hS2_add (hS1_add hx hy hxy).2 (hS1_add hx hz hxz).2
      (fun heq ↦ hyz (inv_inj.mp (mul_left_cancel heq)))).1
    have hfactor : ((x * y⁻¹ : Fˣ) : F) + ((x * z⁻¹ : Fˣ) : F) =
        ((x * y⁻¹ * z⁻¹ : Fˣ) : F) * ((y : F) + (z : F)) := by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp [y.ne_zero, z.ne_zero]; ring
    have hsum_C2 := hC2_mul_G (hS1_add hy hz hyz).1
      (G.mul_mem (G.mul_mem hx.1 (G.inv_mem hy.1)) (G.inv_mem hz.1))
    rw [← hfactor] at hsum_C2
    exact hC1_disj_C2 _ ⟨hsum_C1, hsum_C2⟩
  have hS1_sq : ∀ {g : Fˣ}, S1 g → S2 (g ^ 2) := fun ⟨hgG, hg1, h, hh, hC1⟩ ↦
    ⟨G.pow_mem hgG 2, fun h' ↦ hg1 (hsq_inj (by simpa using h')),
      ⟨h ^ 2, G.pow_mem hh 2, by
        rw [Units.val_pow_eq_pow_val, ← one_pow 2, ← hadd_sq, hC1]; simp [mul_pow]⟩⟩
  have hS2_sq : ∀ {g : Fˣ}, S2 g → S1 (g ^ 2) := fun ⟨hgG, hg1, h, hh, hC2⟩ ↦
    ⟨G.pow_mem hgG 2, fun h' ↦ hg1 (hsq_inj (by simpa using h')),
      ⟨a ^ 3 * h ^ 2, G.mul_mem hpart.2.1 (G.pow_mem hh 2), by
        rw [Units.val_pow_eq_pow_val, ← one_pow 2, ← hadd_sq, hC2]; simp; ring⟩⟩
  have hS1_inv : ∀ {g : Fˣ}, S1 g → S1 g⁻¹ := by
    intro g ⟨hgG, hg1, hC1⟩
    refine ⟨G.inv_mem hgG, fun h ↦ hg1 (inv_eq_one.mp h), ?_⟩
    have hval : 1 + ((g⁻¹ : Fˣ) : F) = ((g⁻¹ : Fˣ) : F) * (1 + (g : F)) := by
      simp only [Units.val_inv_eq_inv_val]; field_simp [g.ne_zero]; ring
    rw [hval]; exact hC1_mul_G hC1 (G.inv_mem hgG)
  by_cases hS1_empty : ∀ g : Fˣ, ¬ S1 g
  · have hG_bot : ∀ g ∈ G, g = 1 := fun g hg ↦ by
      rcases hG_part g hg with rfl | h1 | h2
      · rfl
      · exact (hS1_empty g h1).elim
      · exact (hS1_empty (g ^ 2) (hS2_sq h2)).elim
    have hsub : Subsingleton G :=
      ⟨fun x y ↦ Subtype.ext ((hG_bot x.val x.property).trans (hG_bot y.val y.property).symm)⟩
    exact h4 (natCard_field_of_card_subgroup hidx one_ne_zero Nat.card_unique)
  · push Not at hS1_empty
    obtain ⟨x, hxS1⟩ := hS1_empty
    have hxiS1 : S1 x⁻¹ := hS1_inv hxS1
    have hx_ne_xi : x ≠ x⁻¹ := fun h ↦ hxS1.2.1 <| hsq_inj <| by
      calc x ^ 2 = x * x := sq x
        _ = x * x⁻¹ := by nth_rw 2 [h]
        _ = 1 ^ 2 := by simp
    have hx2_S2 := hS1_sq hxS1
    have hxi2_S2 := hS1_sq hxiS1
    have hx2_ne_xi2 : x ^ 2 ≠ x⁻¹ ^ 2 := fun h ↦ hx_ne_xi (hsq_inj h)
    have hS1_eq : ∀ y : Fˣ, S1 y → y = x ∨ y = x⁻¹ := fun y hy ↦ by
      by_contra hne; push Not at hne
      exact hS1_no_three x x⁻¹ y hxS1 hxiS1 hy hx_ne_xi hne.1.symm hne.2.symm
    have hS1_eq4 : ∀ y : Fˣ, S1 y → y = (x ^ 2) ^ 2 ∨ y = (x⁻¹ ^ 2) ^ 2 := fun y hy ↦ by
      by_contra hne; push Not at hne
      exact hS1_no_three ((x ^ 2) ^ 2) ((x⁻¹ ^ 2) ^ 2) y (hS2_sq hx2_S2) (hS2_sq hxi2_S2) hy
        (fun h ↦ hx2_ne_xi2 (hsq_inj h)) hne.1.symm hne.2.symm
    have hS2_eq : ∀ z : Fˣ, S2 z → z = x ^ 2 ∨ z = x⁻¹ ^ 2 := fun z hz ↦
      (hS1_eq4 (z ^ 2) (hS2_sq hz)).imp (fun h ↦ hsq_inj h) (fun h ↦ hsq_inj h)
    have hG_five : ∀ g ∈ G, g = 1 ∨ g = x ∨ g = x⁻¹ ∨ g = x ^ 2 ∨ g = x⁻¹ ^ 2 := fun g hg ↦ by
      rcases hG_part g hg with rfl | h1 | h2
      · exact Or.inl rfl
      · rcases hS1_eq g h1 with rfl | rfl <;> tauto
      · rcases hS2_eq g h2 with rfl | rfl <;> tauto
    have hS1_disj_S2 : ∀ u v : Fˣ, S1 u → S2 v → u ≠ v := by
      rintro u v ⟨_, _, h1⟩ ⟨_, _, h2⟩ rfl; exact hC1_disj_C2 _ ⟨h1, h2⟩
    let e : Fin 5 → G :=
      ![⟨1, G.one_mem⟩, ⟨x, hxS1.1⟩, ⟨x⁻¹, hxiS1.1⟩, ⟨x ^ 2, hx2_S2.1⟩, ⟨x⁻¹ ^ 2, hxi2_S2.1⟩]
    have hinj : Function.Injective e := fun j k hjk ↦ by
      have hval := congrArg Subtype.val hjk
      have h1x := hxS1.2.1.symm; have h1xi := hxiS1.2.1.symm
      have h1x2 := hx2_S2.2.1.symm; have h1xi2 := hxi2_S2.2.1.symm
      have hxx2 := hS1_disj_S2 x (x ^ 2) hxS1 hx2_S2
      have hxxi2 := hS1_disj_S2 x (x⁻¹ ^ 2) hxS1 hxi2_S2
      have hxix2 := hS1_disj_S2 x⁻¹ (x ^ 2) hxiS1 hx2_S2
      have hxixi2 := hS1_disj_S2 x⁻¹ (x⁻¹ ^ 2) hxiS1 hxi2_S2
      fin_cases j <;> fin_cases k <;> dsimp [e] at hval
      all_goals (first
        | rfl | exact absurd hval h1x | exact absurd hval h1x.symm
        | exact absurd hval h1xi | exact absurd hval h1xi.symm
        | exact absurd hval h1x2 | exact absurd hval h1x2.symm
        | exact absurd hval h1xi2 | exact absurd hval h1xi2.symm
        | exact absurd hval hx_ne_xi | exact absurd hval hx_ne_xi.symm
        | exact absurd hval hx2_ne_xi2 | exact absurd hval hx2_ne_xi2.symm
        | exact absurd hval hxx2 | exact absurd hval hxx2.symm
        | exact absurd hval hxxi2 | exact absurd hval hxxi2.symm
        | exact absurd hval hxix2 | exact absurd hval hxix2.symm
        | exact absurd hval hxixi2 | exact absurd hval hxixi2.symm)
    have hsurj : Function.Surjective e := by
      rintro ⟨g, hg⟩
      rcases hG_five g hg with rfl | rfl | rfl | rfl | rfl <;>
        [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩]
    have hcardG : Nat.card G = 5 := by
      rw [← Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩), Nat.card_fin]
    exact h16 (natCard_field_of_card_subgroup hidx (by omega) hcardG)

/-- **Leep–Shapiro Theorem 1.** Over an arbitrary field `F` (finite or infinite) with
`Nat.card F ≠ 4, 7, 13, 16`, if `G : Subgroup Fˣ` has index `3`, then every element `x : F` is a
sum of two elements of `G`. -/
theorem exists_add_eq_of_index_eq_three {F : Type*} [Field F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) (h4 : Nat.card F ≠ 4) (h7 : Nat.card F ≠ 7)
    (h13 : Nat.card F ≠ 13) (h16 : Nat.card F ≠ 16) (x : F) :
    ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = x := by
  have h_one : ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = 1 := by
    by_contra hnot1
    rcases ne_or_eq (2 : F) 0 with h2 | h2
    · exact thmOne_charNeTwo hidx h7 h13 hnot1 h2
    · exact thmOne_charTwo hidx h4 h16 hnot1 h2
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, G.one_mem, -1, Subgroup.neg_one_mem_of_index_eq_three hidx, by simp⟩
  · let u := Units.mk0 x hx
    by_cases hu : u ∈ G
    · simpa [u] using inSum_mul_left hu h_one
    · exact coset_subset_add_of_index_eq_three hidx h4 h7 hu

/-- **Leep–Shapiro Theorem 1 (set-sumset form).** Over an arbitrary field `F` (finite or infinite)
with `Nat.card F ≠ 4, 7, 13, 16`, every subgroup `G : Subgroup Fˣ` of index `3` satisfies
`G.unitsVal + G.unitsVal = Set.univ`. -/
theorem unitsVal_add_self_eq_univ_of_index_eq_three {F : Type*} [Field F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) (h4 : Nat.card F ≠ 4) (h7 : Nat.card F ≠ 7)
    (h13 : Nat.card F ≠ 13) (h16 : Nat.card F ≠ 16) :
    G.unitsVal + G.unitsVal = Set.univ := by
  ext x
  simp only [Set.mem_add, Subgroup.mem_unitsVal_iff, Set.mem_univ, iff_true]
  obtain ⟨g₁, hg₁, g₂, hg₂, hsum⟩ :=
    exists_add_eq_of_index_eq_three hidx h4 h7 h13 h16 x
  exact ⟨(g₁ : F), ⟨g₁, hg₁, rfl⟩, (g₂ : F), ⟨g₂, hg₂, rfl⟩, hsum⟩

end TheoremOne

/-! ### 5. Leep–Shapiro Proposition 6.1 -/

section PropositionSixOne

private lemma propSixOne_hit_coset2 {F : Type*} [Field F] [Finite F] {G : Subgroup Fˣ}
    (hidx : G.index = 3) {au : Fˣ} (hau_notG : au ∉ G)
    (hpart : au ^ 2 ∉ G ∧ au ^ 3 ∈ G ∧
      ∀ x : Fˣ, x ∈ G ∨ (∃ g ∈ G, x = au * g) ∨ (∃ g ∈ G, x = au ^ 2 * g)) :
    ∃ g ∈ G, ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (au : F) * (g₂ : F) = ((au ^ 2 * g : Fˣ) : F) := by
  classical
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  have hneg1 : (-1 : Fˣ) ∈ G := Subgroup.neg_one_mem_of_index_eq_three hidx
  let C : Fin 3 → Finset Fˣ :=
    ![Finset.univ.filter (fun u : Fˣ ↦ u ∈ G),
      Finset.univ.filter (fun u : Fˣ ↦ ∃ g ∈ G, u = au * g),
      Finset.univ.filter (fun u : Fˣ ↦ ∃ g ∈ G, u = au ^ 2 * g)]
  have hC0_mem : ∀ {u : Fˣ}, u ∈ C 0 ↔ u ∈ G := by simp [C]
  have hC1_mem : ∀ {u : Fˣ}, u ∈ C 1 ↔ ∃ g ∈ G, u = au * g := by simp [C]
  have hC2_mem : ∀ {u : Fˣ}, u ∈ C 2 ↔ ∃ g ∈ G, u = au ^ 2 * g := by simp [C]
  have hC_disj : ∀ (u : Fˣ) (i j : Fin 3), u ∈ C i → u ∈ C j → i = j := by
    intro u i j hi hj
    have hd := Subgroup.coset_disjoint_of_index_eq_three hau_notG hpart.1 u
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hd.1 ⟨hC0_mem.mp hi, hC1_mem.mp hj⟩).elim
    · exact (hd.2.1 ⟨hC0_mem.mp hi, hC2_mem.mp hj⟩).elim
    · exact (hd.1 ⟨hC0_mem.mp hj, hC1_mem.mp hi⟩).elim
    · rfl
    · exact (hd.2.2 ⟨hC1_mem.mp hi, hC2_mem.mp hj⟩).elim
    · exact (hd.2.1 ⟨hC0_mem.mp hj, hC2_mem.mp hi⟩).elim
    · exact (hd.2.2 ⟨hC1_mem.mp hj, hC2_mem.mp hi⟩).elim
    · rfl
  have hC0_card_eq_C1 : (C 0).card = (C 1).card :=
    Finset.card_bij (fun u _ ↦ au * u)
      (fun _ hu ↦ hC1_mem.mpr ⟨_, hC0_mem.mp hu, rfl⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun _ hu ↦ let ⟨g, hg, hg'⟩ := hC1_mem.mp hu; ⟨g, hC0_mem.mpr hg, hg'.symm⟩)
  let S (i j : Fin 3) : Finset Fˣ :=
    (C i).filter (fun u ↦ ∃ v ∈ C j, (1 : F) + (u : F) = (v : F))
  have hS_part : ∀ (i : Fin 3) (u : Fˣ), u ∈ C i → (1 : F) + (u : F) ≠ 0 →
      ∃ j : Fin 3, u ∈ S i j := by
    intro i u hu hne
    let v := Units.mk0 ((1 : F) + (u : F)) hne
    rcases hpart.2.2 v with hv0 | hv1 | hv2
    · exact ⟨0, Finset.mem_filter.mpr ⟨hu, v, hC0_mem.mpr hv0, rfl⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨hu, v, hC1_mem.mpr hv1, rfl⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨hu, v, hC2_mem.mpr hv2, rfl⟩⟩
  have hS_disj : ∀ (i j₁ j₂ : Fin 3), j₁ ≠ j₂ → Disjoint (S i j₁) (S i j₂) := by
    intro i j₁ j₂ hne
    rw [Finset.disjoint_left]
    rintro u hu₁ hu₂
    rcases (Finset.mem_filter.mp hu₁).2 with ⟨v₁, hv₁, h1⟩
    rcases (Finset.mem_filter.mp hu₂).2 with ⟨v₂, hv₂, h2⟩
    exact hne (hC_disj v₁ j₁ j₂ hv₁ (Units.ext (h1.symm.trans h2) ▸ hv₂))
  have hC1_card : (C 1).card = (S 1 0).card + (S 1 1).card + (S 1 2).card := by
    have hU : C 1 = S 1 0 ∪ (S 1 1 ∪ S 1 2) := by
      ext u
      refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
      · have hne : (1 : F) + (u : F) ≠ 0 := fun h0 ↦ by
          have hum1 : u = -1 := Units.ext (by simpa using eq_neg_of_add_eq_zero_right h0)
          exact absurd (hC_disj u 0 1 (hC0_mem.mpr (hum1 ▸ hneg1)) hu) (by decide)
        obtain ⟨j, hj⟩ := hS_part 1 u hu hne
        fin_cases j
        · exact Finset.mem_union_left _ hj
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hj)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hj)
      · rcases Finset.mem_union.mp hu with h0 | h12
        · exact (Finset.mem_filter.mp h0).1
        · rcases Finset.mem_union.mp h12 with h1 | h2 <;> exact (Finset.mem_filter.mp ‹_›).1
    have h12 := Finset.card_union_of_disjoint (hS_disj 1 1 2 (by decide))
    have h012 := Finset.card_union_of_disjoint
      (Finset.disjoint_union_right.mpr ⟨hS_disj 1 0 1 (by decide), hS_disj 1 0 2 (by decide)⟩)
    rw [hU, h012, h12, add_assoc]
  have hC0_card : (C 0).card = 1 + (S 0 0).card + (S 0 1).card + (S 0 2).card := by
    have hU : C 0 = insert (-1 : Fˣ) (S 0 0 ∪ (S 0 1 ∪ S 0 2)) := by
      ext u
      refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
      · by_cases hum1 : u = -1
        · subst hum1; exact Finset.mem_insert_self _ _
        · obtain ⟨j, hj⟩ := hS_part 0 u hu
            (fun h0 ↦ hum1 (Units.ext (by simpa using eq_neg_of_add_eq_zero_right h0)))
          apply Finset.mem_insert_of_mem
          fin_cases j
          · exact Finset.mem_union_left _ hj
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hj)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hj)
      · rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hC0_mem.mpr hneg1
        · rcases Finset.mem_union.mp hu' with h0 | h12
          · exact (Finset.mem_filter.mp h0).1
          · rcases Finset.mem_union.mp h12 with h1 | h2 <;> exact (Finset.mem_filter.mp ‹_›).1
    have hm1_not_S : ∀ j : Fin 3, (-1 : Fˣ) ∉ S 0 j := fun j hj ↦ by
      rcases (Finset.mem_filter.mp hj).2 with ⟨v, _, hv⟩
      simp only [Units.val_neg, Units.val_one, add_neg_cancel] at hv
      exact v.ne_zero hv.symm
    have h12 := Finset.card_union_of_disjoint (hS_disj 0 1 2 (by decide))
    have h012 := Finset.card_union_of_disjoint
      (Finset.disjoint_union_right.mpr ⟨hS_disj 0 0 1 (by decide), hS_disj 0 0 2 (by decide)⟩)
    have hnot : (-1 : Fˣ) ∉ S 0 0 ∪ (S 0 1 ∪ S 0 2) := by
      simp [hm1_not_S 0, hm1_not_S 1, hm1_not_S 2]
    rw [hU, Finset.card_insert_of_notMem hnot, h012, h12]; omega
  have hC_neg : ∀ (i : Fin 3) {u : Fˣ}, u ∈ C i → -u ∈ C i := by
    intro i u hu
    fin_cases i
    · exact hC0_mem.mpr ((Subgroup.neg_mem_iff_of_index_eq_three hidx).mpr (hC0_mem.mp hu))
    · rcases hC1_mem.mp hu with ⟨g, hg, rfl⟩
      exact hC1_mem.mpr ⟨-g, (Subgroup.neg_mem_iff_of_index_eq_three hidx).mpr hg, by simp⟩
    · rcases hC2_mem.mp hu with ⟨g, hg, rfl⟩
      exact hC2_mem.mpr ⟨-g, (Subgroup.neg_mem_iff_of_index_eq_three hidx).mpr hg, by simp⟩
  have hS_0i_eq_i0 : ∀ (i : Fin 3), i ≠ 0 → (S 0 i).card = (S i 0).card := by
    intro i hi0
    have hmap_ne : ∀ {u : Fˣ}, u ∈ S 0 i ∨ u ∈ S i 0 → -1 - (u : F) ≠ 0 := by
      intro u hu h0
      have hu_m1 : u = -1 :=
        Units.ext (by simp only [Units.val_neg, Units.val_one]; linear_combination -h0)
      rcases hu with hu0 | hui
      · rcases (Finset.mem_filter.mp hu0).2 with ⟨v, _, hv⟩
        rw [hu_m1] at hv; simp only [Units.val_neg, Units.val_one, add_neg_cancel] at hv
        exact v.ne_zero hv.symm
      · exact hi0 (hC_disj u 0 i (hC0_mem.mpr (hu_m1 ▸ hneg1)) (Finset.mem_filter.mp hui).1).symm
    refine Finset.card_bij
      (fun u hu ↦ Units.mk0 (-1 - (u : F)) (hmap_ne (Or.inl hu))) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu0, v, hv, hv_eq⟩
      have hmv_eq : Units.mk0 (-1 - (u : F)) (hmap_ne (Or.inl hu)) = -v := by
        ext; simp only [Units.val_mk0, Units.val_neg]; linear_combination -hv_eq
      refine Finset.mem_filter.mpr ⟨hmv_eq ▸ hC_neg i hv, -u, hC_neg 0 hu0, ?_⟩
      simp only [Units.val_mk0, Units.val_neg]; ring
    · intro u₁ _ u₂ _ h
      have hval := congrArg Units.val h
      simp only [Units.val_mk0] at hval
      exact Units.ext (by linear_combination -hval)
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwi, y, hy0, hy_eq⟩
      let u := Units.mk0 (-1 - (w : F)) (hmap_ne (Or.inr hw))
      have hu_eq : u = -y := by
        ext; simp only [u, Units.val_mk0, Units.val_neg]; linear_combination -hy_eq
      refine ⟨u, Finset.mem_filter.mpr ⟨hu_eq ▸ hC_neg 0 hy0, -w, hC_neg i hwi, ?_⟩, ?_⟩
      · simp only [u, Units.val_mk0, Units.val_neg]; ring
      · ext; simp only [u, Units.val_mk0]; ring
  have hS01 : (S 0 1).card = (S 1 0).card := hS_0i_eq_i0 1 (by decide)
  have hS02 : (S 0 2).card = (S 2 0).card := hS_0i_eq_i0 2 (by decide)
  have hS20_eq_S11 : (S 2 0).card = (S 1 1).card := by
    refine Finset.card_bij (fun u _ ↦ u⁻¹) ?_ (fun _ _ _ _ h ↦ inv_inj.mp h) ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu2, v, hv0, hv_eq⟩
      rcases hC2_mem.mp hu2 with ⟨g, hg, rfl⟩
      have hinv_C1 : (au ^ 2 * g)⁻¹ ∈ C 1 := hC1_mem.mpr
        ⟨(au ^ 3)⁻¹ * g⁻¹, G.mul_mem (G.inv_mem hpart.2.1) (G.inv_mem hg), units_inv_sq_mul⟩
      refine Finset.mem_filter.mpr ⟨hinv_C1, (au ^ 2 * g)⁻¹ * v, ?_, ?_⟩
      · rcases hC1_mem.mp hinv_C1 with ⟨h, hh, hh_eq⟩
        exact hC1_mem.mpr ⟨h * v, G.mul_mem hh (hC0_mem.mp hv0), by rw [hh_eq, mul_assoc]⟩
      · simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val]
        simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hv_eq
        rw [← hv_eq]; field_simp [au.ne_zero, g.ne_zero]; ring
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw1, v, hv1, hv_eq⟩
      rcases hC1_mem.mp hw1 with ⟨g, hg, rfl⟩
      rcases hC1_mem.mp hv1 with ⟨h, hh, hv_coset⟩
      have hinv_C2 : (au * g)⁻¹ ∈ C 2 := hC2_mem.mpr
        ⟨(au ^ 3)⁻¹ * g⁻¹, G.mul_mem (G.inv_mem hpart.2.1) (G.inv_mem hg), units_inv_mul⟩
      refine ⟨(au * g)⁻¹, Finset.mem_filter.mpr ⟨hinv_C2, (au * g)⁻¹ * v, ?_, ?_⟩, inv_inv _⟩
      · have hprod : (au * g)⁻¹ * v = g⁻¹ * h := by rw [hv_coset]; group
        exact hC0_mem.mpr (hprod ▸ G.mul_mem (G.inv_mem hg) hh)
      · simp only [Units.val_inv_eq_inv_val, Units.val_mul]
        simp only [Units.val_mul] at hv_eq
        rw [← hv_eq]; field_simp [au.ne_zero, g.ne_zero]; ring
  have hS12_pos : 0 < (S 1 2).card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hS12_pos
  rcases Finset.mem_filter.mp hu with ⟨hu1, v, hv2, hv_eq⟩
  rcases hC1_mem.mp hu1 with ⟨g, hg, rfl⟩
  rcases hC2_mem.mp hv2 with ⟨h, hh, rfl⟩
  exact ⟨h, hh, 1, G.one_mem, g, hg, by simpa using hv_eq⟩

/-- **Leep–Shapiro Proposition 6.1.** Over a finite field `F` with `Nat.card F ≠ 4, 7`, if
`G : Subgroup Fˣ` has index `3` and `a : F` is a nonzero element outside `G` lying in `G + G`, then
every nonzero element `x : F` can be written as `g₁ + a * g₂` with `g₁, g₂ ∈ G`. -/
theorem exists_add_mul_eq_of_index_eq_three {F : Type*} [Field F] [Finite F]
    {G : Subgroup Fˣ} (hidx : G.index = 3) (h4 : Nat.card F ≠ 4) (h7 : Nat.card F ≠ 7)
    {a : F} (ha_add : ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = a)
    (ha_ne : a ≠ 0) (ha_not_mem : ∀ g ∈ G, (g : F) ≠ a) {x : F} (hx : x ≠ 0) :
    ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + a * (g₂ : F) = x := by
  let au := Units.mk0 a ha_ne
  have hau_notG : au ∉ G := fun h ↦ ha_not_mem au h rfl
  have hpart := Subgroup.coset_partition_of_index_eq_three hidx hau_notG
  have hneg1 : (-1 : Fˣ) ∈ G := Subgroup.neg_one_mem_of_index_eq_three hidx
  have hinvariant : ∀ {u₀ u g : Fˣ}, g ∈ G → u = u₀ * g →
      (∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + a * (g₂ : F) = (u₀ : F)) →
      ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + a * (g₂ : F) = (u : F) := by
    intro u₀ u g hg hu ⟨g₁, hg₁, g₂, hg₂, hsum⟩
    refine ⟨g₁ * g, G.mul_mem hg₁ hg, g₂ * g, G.mul_mem hg₂ hg, ?_⟩
    rw [hu]; simp only [Units.val_mul, ← hsum]; ring
  have hhit0 : ∃ u ∈ G, ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + a * (g₂ : F) = (u : F) := by
    rcases ha_add with ⟨g₁, hg₁, g₂, hg₂, hsum⟩
    refine ⟨g₂, hg₂, -g₁, (Subgroup.neg_mem_iff_of_index_eq_three hidx).mpr hg₁, 1, G.one_mem, ?_⟩
    simp only [Units.val_neg, Units.val_one, mul_one]; linear_combination -hsum
  have hhit1 : ∃ g ∈ G, ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + a * (g₂ : F) = a * (g : F) := by
    have hau_inv_notG : au⁻¹ ∉ G := fun h ↦ hau_notG (G.inv_mem_iff.mp h)
    obtain ⟨h₁, hh₁, h₂, hh₂, hsum⟩ := coset_subset_add_of_index_eq_three hidx h4 h7 hau_inv_notG
    refine ⟨h₁⁻¹ * h₂, G.mul_mem (G.inv_mem hh₁) hh₂, h₁⁻¹, G.inv_mem hh₁, -1, hneg1, ?_⟩
    have hsum' : (h₁ : F) + (h₂ : F) = a⁻¹ := by simpa [au] using hsum
    have hmul := congrArg (fun z : F ↦ a * (h₁ : F)⁻¹ * z) hsum'
    simp only [mul_add] at hmul
    have h1 : a * (h₁ : F)⁻¹ * (h₁ : F) = a := by
      rw [mul_assoc, inv_mul_cancel₀ h₁.ne_zero, mul_one]
    have h2 : a * (h₁ : F)⁻¹ * a⁻¹ = (h₁ : F)⁻¹ := by
      rw [mul_right_comm a (h₁ : F)⁻¹ a⁻¹, mul_inv_cancel₀ ha_ne, one_mul]
    rw [h1, h2] at hmul
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one]
    linear_combination -hmul
  have hhit2 := propSixOne_hit_coset2 hidx hau_notG hpart
  let u := Units.mk0 x hx
  rcases hpart.2.2 u with hu0 | ⟨g, hg, hu1⟩ | ⟨g, hg, hu2⟩
  · rcases hhit0 with ⟨u₀, hu₀, hsum0⟩
    exact hinvariant (u := u) (u₀ := u₀) (G.mul_mem (G.inv_mem hu₀) hu0) (by group) hsum0
  · rcases hhit1 with ⟨g₀, hg₀, g₁, hg₁, g₂, hg₂, hsum1⟩
    exact hinvariant (u := u) (u₀ := au * g₀) (G.mul_mem (G.inv_mem hg₀) hg)
      (by rw [hu1]; group) ⟨g₁, hg₁, g₂, hg₂, by simpa [au] using hsum1⟩
  · rcases hhit2 with ⟨g₀, hg₀, g₁, hg₁, g₂, hg₂, hsum2⟩
    exact hinvariant (u := u) (u₀ := au ^ 2 * g₀) (G.mul_mem (G.inv_mem hg₀) hg)
      (by rw [hu2]; group) ⟨g₁, hg₁, g₂, hg₂, by simpa [au] using hsum2⟩

/-- **Leep–Shapiro Proposition 6.1 (set-sumset form).** Over a finite field `F` with
`Nat.card F ≠ 4, 7`, if `G : Subgroup Fˣ` has index `3` and `a : F` is a nonzero element outside
`G` lying in `G + G`, then `G.unitsVal + a • G.unitsVal = {x : F | x ≠ 0}`. -/
theorem unitsVal_add_smul_eq_ne_zero_of_index_eq_three {F : Type*} [Field F] [Finite F]
    {G : Subgroup Fˣ} (hidx : G.index = 3) (h4 : Nat.card F ≠ 4) (h7 : Nat.card F ≠ 7)
    {a : F} (ha_add : ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : F) + (g₂ : F) = a)
    (ha_ne : a ≠ 0) (ha_not_mem : ∀ g ∈ G, (g : F) ≠ a) :
    G.unitsVal + a • G.unitsVal = {x : F | x ≠ 0} := by
  ext x
  simp only [Set.mem_add, Set.mem_smul_set, Subgroup.mem_unitsVal_iff, smul_eq_mul,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨_, ⟨g₂, hg₂, rfl⟩, rfl⟩, hsum⟩ h0
    have ha_eq : a = ((-1 * g₁ * g₂⁻¹ : Fˣ) : F) := by
      simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val]
      exact (eq_mul_inv_iff_mul_eq₀ g₂.ne_zero).mpr (by linear_combination hsum.trans h0)
    exact ha_not_mem _
      (G.mul_mem (G.mul_mem (Subgroup.neg_one_mem_of_index_eq_three hidx) hg₁) (G.inv_mem hg₂))
      ha_eq.symm
  · intro hx
    obtain ⟨g₁, hg₁, g₂, hg₂, hsum⟩ :=
      exists_add_mul_eq_of_index_eq_three hidx h4 h7 ha_add ha_ne ha_not_mem hx
    exact ⟨(g₁ : F), ⟨g₁, hg₁, rfl⟩, a * (g₂ : F), ⟨(g₂ : F), ⟨g₂, hg₂, rfl⟩, rfl⟩, hsum⟩

end PropositionSixOne

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma zmod_cubes_index_three (p : ℕ) [Fact p.Prime]
    (hcardU : Nat.card (ZMod p)ˣ = p - 1) (hgcd : (p - 1).gcd 3 = 3) :
    (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range.index = 3 := by
  rw [IsCyclic.index_powMonoidHom_range, hcardU, hgcd]

private lemma zmod19_two_not_cube :
    ∀ u : (ZMod 19)ˣ, ((u ^ 3 : (ZMod 19)ˣ) : ZMod 19) ≠ 2 := by decide

private lemma zmod7_three_not_cube :
    ∀ u : (ZMod 7)ˣ, u ^ 3 ≠ ZMod.unitOfCoprime 3 (by decide) := by decide

private lemma zmod7_three_not_sum_cubes :
    ∀ y₁ y₂ : (ZMod 7)ˣ, ((y₁ ^ 3 : (ZMod 7)ˣ) : ZMod 7) +
      ((y₂ ^ 3 : (ZMod 7)ˣ) : ZMod 7) ≠ 3 := by decide

private lemma zmod7_two_not_cube :
    ∀ u : (ZMod 7)ˣ, ((u ^ 3 : (ZMod 7)ˣ) : ZMod 7) ≠ 2 := by decide

private lemma zmod7_two_not_smul_sum :
    ∀ y₁ y₂ : (ZMod 7)ˣ, ((y₁ ^ 3 : (ZMod 7)ˣ) : ZMod 7) +
      2 * ((y₂ ^ 3 : (ZMod 7)ˣ) : ZMod 7) ≠ 2 := by decide

private lemma zmod13_one_not_sum_cubes :
    ∀ y₁ y₂ : (ZMod 13)ˣ, ((y₁ ^ 3 : (ZMod 13)ˣ) : ZMod 13) +
      ((y₂ ^ 3 : (ZMod 13)ˣ) : ZMod 13) ≠ 1 := by decide

private lemma zmod13_two_not_cube :
    ∀ u : (ZMod 13)ˣ, ((u ^ 3 : (ZMod 13)ˣ) : ZMod 13) ≠ 2 := by decide

private lemma zmod19_two_ne_zero : (2 : ZMod 19) ≠ 0 := by decide

private lemma zmod7_two_ne_zero : (2 : ZMod 7) ≠ 0 := by decide

private lemma zmod13_two_ne_zero : (2 : ZMod 13) ≠ 0 := by decide

/-- Authentic finite `[Nontrivial]` non-vacuity witness for both Leep–Shapiro Theorem 1 and
Proposition 6.1: over `ZMod 19`, the cube subgroup `G` has index `3`, `Nat.card (ZMod 19) = 19`,
`G.unitsVal + G.unitsVal = Set.univ`, and
`G.unitsVal + (2 : ZMod 19) • G.unitsVal = {x | x ≠ 0}`. -/
theorem zmod_nineteen_index_three_witness :
    Nontrivial (ZMod 19) ∧
      let G : Subgroup (ZMod 19)ˣ := (powMonoidHom 3 : (ZMod 19)ˣ →* (ZMod 19)ˣ).range
      G.index = 3 ∧ Nat.card (ZMod 19) = 19 ∧ G.unitsVal + G.unitsVal = Set.univ ∧
        (∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : ZMod 19) + (g₂ : ZMod 19) = 2) ∧
        (2 : ZMod 19) ≠ 0 ∧ (∀ g ∈ G, (g : ZMod 19) ≠ 2) ∧
        G.unitsVal + (2 : ZMod 19) • G.unitsVal = {x : ZMod 19 | x ≠ 0} := by
  have h19 : Fact (Nat.Prime 19) := ⟨by decide⟩
  refine ⟨inferInstance, ?_⟩
  dsimp only
  set G : Subgroup (ZMod 19)ˣ := (powMonoidHom 3 : (ZMod 19)ˣ →* (ZMod 19)ˣ).range
  have hcard : Nat.card (ZMod 19) = 19 := Nat.card_zmod 19
  have hcardU : Nat.card (ZMod 19)ˣ = 18 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  have hidx : G.index = 3 := zmod_cubes_index_three 19 hcardU (by decide)
  have h2_add : ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : ZMod 19) + (g₂ : ZMod 19) = 2 :=
    ⟨1, G.one_mem, 1, G.one_mem, by norm_num⟩
  have h2_ne : (2 : ZMod 19) ≠ 0 := zmod19_two_ne_zero
  have h2_notG : ∀ g ∈ G, (g : ZMod 19) ≠ 2 := fun g ⟨y, hy⟩ ↦ by
    simpa [powMonoidHom_apply, ← hy] using zmod19_two_not_cube y
  exact ⟨hidx, hcard,
    unitsVal_add_self_eq_univ_of_index_eq_three hidx (by omega) (by omega) (by omega) (by omega),
    h2_add, h2_ne, h2_notG,
    unitsVal_add_smul_eq_ne_zero_of_index_eq_three hidx (by omega) (by omega)
      h2_add h2_ne h2_notG⟩

/-- Authentic infinite `[Nontrivial]` non-vacuity witness for Leep–Shapiro Theorem 1: over `ℚ`
(`Nat.card ℚ = 0`), the kernel of the `2`-adic valuation modulo `3` is a subgroup `G : Subgroup ℚˣ`
of index `3`, and Theorem 1 yields `G.unitsVal + G.unitsVal = Set.univ`. -/
theorem rat_index_three_witness :
    Nontrivial ℚ ∧ Nat.card ℚ = 0 ∧
      ∃ G : Subgroup ℚˣ, G.index = 3 ∧ G.unitsVal + G.unitsVal = Set.univ := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : ℚˣ →* Multiplicative (ZMod 3) :=
    { toFun := fun u ↦ Multiplicative.ofAdd ((padicValRat 2 (u : ℚ) : ℤ) : ZMod 3)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [Units.val_mul, padicValRat.mul x.ne_zero y.ne_zero, Int.cast_add, ofAdd_add] }
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective z
    refine ⟨Units.mk0 ((2 : ℚ) ^ (n.val : ℕ)) (by positivity), ?_⟩
    apply Multiplicative.toAdd.injective
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Units.val_mk0,
      padicValRat.pow (2 : ℚ)]
    rw [show padicValRat 2 (2 : ℚ) = 1 from by
      simpa using padicValRat.self (p := 2) (by decide)]
    simp
  have hidx : φ.ker.index = 3 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
      Nat.card_congr (Subgroup.topEquiv (G := Multiplicative (ZMod 3))).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcard : Nat.card ℚ = 0 := Nat.card_eq_zero_of_infinite
  exact ⟨inferInstance, hcard, φ.ker, hidx,
    unitsVal_add_self_eq_univ_of_index_eq_three hidx (by omega) (by omega) (by omega) (by omega)⟩

/-- Sharpness witness for `Nat.card F ≠ 7`: over `ZMod 7`, the subgroup `G` of cubes has index `3`
and `Nat.card (ZMod 7) = 7`, while Claim 1 (`3 ∉ G` yet `3 ∉ G + G`), Theorem 1
(`G.unitsVal + G.unitsVal ≠ Set.univ`), and Proposition 6.1
(`G.unitsVal + 2 • G.unitsVal ≠ {x | x ≠ 0}`) all fail. -/
theorem zmod_seven_index_three_sharpness_witness :
    Nontrivial (ZMod 7) ∧
      let G : Subgroup (ZMod 7)ˣ := (powMonoidHom 3 : (ZMod 7)ˣ →* (ZMod 7)ˣ).range
      G.index = 3 ∧ Nat.card (ZMod 7) = 7 ∧
        ((ZMod.unitOfCoprime 3 (by decide) ∉ G) ∧
          ¬ ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : ZMod 7) + (g₂ : ZMod 7) = 3) ∧
        G.unitsVal + G.unitsVal ≠ Set.univ ∧
        (∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : ZMod 7) + (g₂ : ZMod 7) = 2) ∧
        (2 : ZMod 7) ≠ 0 ∧ (∀ g ∈ G, (g : ZMod 7) ≠ 2) ∧
        G.unitsVal + (2 : ZMod 7) • G.unitsVal ≠ {x : ZMod 7 | x ≠ 0} := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨inferInstance, ?_⟩
  dsimp only
  set G : Subgroup (ZMod 7)ˣ := (powMonoidHom 3 : (ZMod 7)ˣ →* (ZMod 7)ˣ).range
  have hcard : Nat.card (ZMod 7) = 7 := Nat.card_zmod 7
  have hcardU : Nat.card (ZMod 7)ˣ = 6 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  have hidx : G.index = 3 := zmod_cubes_index_three 7 hcardU (by decide)
  have h3_notG : ZMod.unitOfCoprime 3 (by decide) ∉ G := fun ⟨y, hy⟩ ↦
    zmod7_three_not_cube y (by simpa [powMonoidHom_apply] using hy)
  have h3_not_add : ¬ ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : ZMod 7) + (g₂ : ZMod 7) = 3 :=
    fun ⟨_, ⟨y₁, rfl⟩, _, ⟨y₂, rfl⟩, hsum⟩ ↦ zmod7_three_not_sum_cubes y₁ y₂ hsum
  have h_not_univ : G.unitsVal + G.unitsVal ≠ Set.univ := fun h ↦ by
    rcases Set.mem_add.mp (h ▸ Set.mem_univ (3 : ZMod 7)) with
      ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, hsum⟩
    exact h3_not_add ⟨g₁, hg₁, g₂, hg₂, hsum⟩
  have h2_add : ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : ZMod 7) + (g₂ : ZMod 7) = 2 :=
    ⟨1, G.one_mem, 1, G.one_mem, by norm_num⟩
  have h2_ne : (2 : ZMod 7) ≠ 0 := zmod7_two_ne_zero
  have h2_notG : ∀ g ∈ G, (g : ZMod 7) ≠ 2 := fun g ⟨y, hy⟩ ↦ by
    simpa [powMonoidHom_apply, ← hy] using zmod7_two_not_cube y
  have h_not_smul : G.unitsVal + (2 : ZMod 7) • G.unitsVal ≠ {x : ZMod 7 | x ≠ 0} := fun h ↦ by
    have h2 : (2 : ZMod 7) ∈ G.unitsVal + (2 : ZMod 7) • G.unitsVal := by rw [h]; exact h2_ne
    rcases Set.mem_add.mp h2 with
      ⟨_, ⟨_, ⟨y₁, rfl⟩, rfl⟩, _, ⟨_, ⟨_, ⟨y₂, rfl⟩, rfl⟩, rfl⟩, hsum⟩
    exact zmod7_two_not_smul_sum y₁ y₂ (by simpa using hsum)
  exact ⟨hidx, hcard, ⟨h3_notG, h3_not_add⟩, h_not_univ, h2_add, h2_ne, h2_notG, h_not_smul⟩

/-- Sharpness witness for `Nat.card F ≠ 13`: over `ZMod 13`, the subgroup `G` of cubes has
index `3` and `Nat.card (ZMod 13) = 13`; Theorem 1 fails (`1 ∉ G + G`, so
`G.unitsVal + G.unitsVal ≠ Set.univ`), while Claim 1 and Proposition 6.1 still hold. -/
theorem zmod_thirteen_index_three_sharpness_witness :
    Nontrivial (ZMod 13) ∧
      let G : Subgroup (ZMod 13)ˣ := (powMonoidHom 3 : (ZMod 13)ˣ →* (ZMod 13)ˣ).range
      G.index = 3 ∧ Nat.card (ZMod 13) = 13 ∧
        ¬ (∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : ZMod 13) + (g₂ : ZMod 13) = 1) ∧
        G.unitsVal + G.unitsVal ≠ Set.univ ∧
        (∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : ZMod 13) + (g₂ : ZMod 13) = 2) ∧
        (2 : ZMod 13) ≠ 0 ∧ (∀ g ∈ G, (g : ZMod 13) ≠ 2) ∧
        G.unitsVal + (2 : ZMod 13) • G.unitsVal = {x : ZMod 13 | x ≠ 0} := by
  have h13 : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine ⟨inferInstance, ?_⟩
  dsimp only
  set G : Subgroup (ZMod 13)ˣ := (powMonoidHom 3 : (ZMod 13)ˣ →* (ZMod 13)ˣ).range
  have hcard : Nat.card (ZMod 13) = 13 := Nat.card_zmod 13
  have hcardU : Nat.card (ZMod 13)ˣ = 12 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  have hidx : G.index = 3 := zmod_cubes_index_three 13 hcardU (by decide)
  have h1_not_add : ¬ ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : ZMod 13) + (g₂ : ZMod 13) = 1 :=
    fun ⟨_, ⟨y₁, rfl⟩, _, ⟨y₂, rfl⟩, hsum⟩ ↦ zmod13_one_not_sum_cubes y₁ y₂ hsum
  have h_not_univ : G.unitsVal + G.unitsVal ≠ Set.univ := fun h ↦ by
    rcases Set.mem_add.mp (h ▸ Set.mem_univ (1 : ZMod 13)) with
      ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, hsum⟩
    exact h1_not_add ⟨g₁, hg₁, g₂, hg₂, hsum⟩
  have h2_add : ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : ZMod 13) + (g₂ : ZMod 13) = 2 :=
    ⟨1, G.one_mem, 1, G.one_mem, by norm_num⟩
  have h2_ne : (2 : ZMod 13) ≠ 0 := zmod13_two_ne_zero
  have h2_notG : ∀ g ∈ G, (g : ZMod 13) ≠ 2 := fun g ⟨y, hy⟩ ↦ by
    simpa [powMonoidHom_apply, ← hy] using zmod13_two_not_cube y
  exact ⟨hidx, hcard, h1_not_add, h_not_univ, h2_add, h2_ne, h2_notG,
    unitsVal_add_smul_eq_ne_zero_of_index_eq_three hidx (by omega) (by omega)
      h2_add h2_ne h2_notG⟩

/-- Sharpness witness for `Nat.card F ≠ 4`: over `GaloisField 2 2`, the trivial subgroup
`G = ⊥` has index `3` and `Nat.card (GaloisField 2 2) = 4`, while `G.unitsVal + G.unitsVal = {0}`,
so both Claim 1 and Theorem 1 fail. -/
theorem galoisField_two_two_index_three_sharpness_witness :
    Nontrivial (GaloisField 2 2) ∧
      let G : Subgroup (GaloisField 2 2)ˣ := ⊥
      G.index = 3 ∧ Nat.card (GaloisField 2 2) = 4 ∧
        G.unitsVal + G.unitsVal = {(0 : GaloisField 2 2)} ∧
        G.unitsVal + G.unitsVal ≠ Set.univ ∧
        ∃ x : (GaloisField 2 2)ˣ, x ∉ G ∧
          ¬ ∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : GaloisField 2 2) + (g₂ : GaloisField 2 2) = x := by
  classical
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨inferInstance, ?_⟩
  dsimp only
  set G : Subgroup (GaloisField 2 2)ˣ := ⊥
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  have hcardU : Nat.card (GaloisField 2 2)ˣ = 3 := by
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
  have hidx : G.index = 3 := by rw [Subgroup.index_bot, hcardU]
  have h2_zero : (2 : GaloisField 2 2) = 0 := CharTwo.two_eq_zero
  have hsum_zero : G.unitsVal + G.unitsVal = {(0 : GaloisField 2 2)} := by
    ext z
    simp only [Set.mem_add, Subgroup.mem_unitsVal_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, hsum⟩
      rw [Subgroup.mem_bot.mp hg₁, Subgroup.mem_bot.mp hg₂] at hsum
      simpa [← hsum, one_add_one_eq_two] using h2_zero
    · rintro rfl
      exact ⟨1, ⟨1, G.one_mem, rfl⟩, 1, ⟨1, G.one_mem, rfl⟩,
        by simpa [one_add_one_eq_two] using h2_zero⟩
  have hnot_univ : G.unitsVal + G.unitsVal ≠ Set.univ := fun h ↦ by
    have h1 : (1 : GaloisField 2 2) ∈ ({0} : Set (GaloisField 2 2)) := by
      rw [← hsum_zero, h]; exact Set.mem_univ 1
    exact one_ne_zero (Set.mem_singleton_iff.mp h1)
  obtain ⟨x, hx⟩ := exists_notMem_of_index_eq_three hidx
  refine ⟨hidx, hcard, hsum_zero, hnot_univ, ⟨x, hx, ?_⟩⟩
  rintro ⟨g₁, hg₁, g₂, hg₂, hsum⟩
  have hx_mem : (x : GaloisField 2 2) ∈ ({0} : Set (GaloisField 2 2)) := by
    rw [← hsum_zero]
    exact Set.mem_add.mpr ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, hsum⟩
  exact x.ne_zero (Set.mem_singleton_iff.mp hx_mem)

/-- Sharpness witness for `Nat.card F ≠ 16`: over `GaloisField 2 4`, the subgroup `G` of cubes
has index `3` and `Nat.card (GaloisField 2 4) = 16`, while `1 ∉ G + G`, so
`G.unitsVal + G.unitsVal ≠ Set.univ` and Theorem 1 fails. -/
theorem galoisField_two_four_index_three_sharpness_witness :
    Nontrivial (GaloisField 2 4) ∧
      let G : Subgroup (GaloisField 2 4)ˣ :=
        (powMonoidHom 3 : (GaloisField 2 4)ˣ →* (GaloisField 2 4)ˣ).range
      G.index = 3 ∧ Nat.card (GaloisField 2 4) = 16 ∧
        ¬ (∃ g₁ ∈ G, ∃ g₂ ∈ G, (g₁ : GaloisField 2 4) + (g₂ : GaloisField 2 4) = 1) ∧
        G.unitsVal + G.unitsVal ≠ Set.univ := by
  classical
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨inferInstance, ?_⟩
  dsimp only
  set G : Subgroup (GaloisField 2 4)ˣ :=
    (powMonoidHom 3 : (GaloisField 2 4)ˣ →* (GaloisField 2 4)ˣ).range
  have hcard : Nat.card (GaloisField 2 4) = 16 := GaloisField.card 2 4 (by decide)
  have hcardU : Nat.card (GaloisField 2 4)ˣ = 15 := by
    let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcard]
  have hidx : G.index = 3 := by rw [IsCyclic.index_powMonoidHom_range, hcardU]; decide
  have h2_zero : (2 : GaloisField 2 4) = 0 := CharTwo.two_eq_zero
  have hpow5_one : ∀ g ∈ G, (g : GaloisField 2 4) ^ 5 = 1 := by
    rintro g ⟨y, rfl⟩
    rw [powMonoidHom_apply, ← Units.val_pow_eq_pow_val, ← pow_mul]
    have hy15 : y ^ 15 = 1 := by simpa [hcardU] using pow_card_eq_one' (x := y)
    rw [show 3 * 5 = 15 by norm_num, hy15, Units.val_one]
  have h1_not_add : ¬ ∃ g₁ ∈ G, ∃ g₂ ∈ G,
      (g₁ : GaloisField 2 4) + (g₂ : GaloisField 2 4) = 1 := by
    rintro ⟨g₁, hg₁, g₂, hg₂, hsum⟩
    set x : GaloisField 2 4 := (g₁ : GaloisField 2 4)
    have hx5 : x ^ 5 = 1 := hpow5_one g₁ hg₁
    have h1x_eq : 1 + x = (g₂ : GaloisField 2 4) := by
      calc 1 + x = (x + (g₂ : GaloisField 2 4)) + x := by rw [hsum]
        _ = (g₂ : GaloisField 2 4) + 2 * x := by ring
        _ = (g₂ : GaloisField 2 4) := by rw [h2_zero, zero_mul, add_zero]
    have h1x5 : (1 + x) ^ 5 = 1 := by rw [h1x_eq]; exact hpow5_one g₂ hg₂
    have hexpand : (1 + x) ^ 5 = x ^ 5 + x ^ 4 + x + 1 := by
      have hsq : ∀ z w : GaloisField 2 4, (z + w) ^ 2 = z ^ 2 + w ^ 2 := fun z w ↦ by
        calc (z + w) ^ 2 = z ^ 2 + w ^ 2 + 2 * (z * w) := by ring
          _ = z ^ 2 + w ^ 2 := by rw [h2_zero, zero_mul, add_zero]
      have h4 : (1 + x) ^ 4 = 1 + x ^ 4 := by
        calc (1 + x) ^ 4 = ((1 + x) ^ 2) ^ 2 := by ring
          _ = (1 ^ 2 + x ^ 2) ^ 2 := by rw [hsq]
          _ = (1 ^ 2) ^ 2 + (x ^ 2) ^ 2 := by rw [hsq]
          _ = 1 + x ^ 4 := by ring
      calc (1 + x) ^ 5 = (1 + x) ^ 4 * (1 + x) := by ring
        _ = (1 + x ^ 4) * (1 + x) := by rw [h4]
        _ = x ^ 5 + x ^ 4 + x + 1 := by ring
    have hx4_x : x ^ 4 + x + 1 = 0 := by
      have h0 : x ^ 5 + x ^ 4 + x + 1 = 1 := hexpand.symm.trans h1x5
      rw [hx5] at h0
      calc x ^ 4 + x + 1 = (1 + x ^ 4 + x + 1) - 1 := by ring
        _ = 0 := by rw [h0, sub_self]
    have hx2_x : x ^ 2 + x + 1 = 0 := by
      have hmul : x * (x ^ 4 + x + 1) = 0 := by rw [hx4_x, mul_zero]
      have hre : x ^ 5 + x ^ 2 + x = 0 := by linear_combination hmul
      rw [hx5] at hre
      linear_combination hre
    have hx3 : x ^ 3 = 1 := by linear_combination (x - 1) * hx2_x
    have hx1 : x = 1 := by
      have hmul : x * x ^ 5 = (x ^ 3) ^ 2 := by ring
      rw [hx5, hx3, mul_one, one_pow] at hmul; exact hmul
    rw [hx1] at hx2_x
    have h1_zero : (1 : GaloisField 2 4) = 0 := by
      calc (1 : GaloisField 2 4) = (1 : GaloisField 2 4) ^ 2 + 1 + 1 - 2 := by ring
        _ = 0 := by rw [hx2_x, h2_zero, sub_zero]
    exact one_ne_zero h1_zero
  have h_not_univ : G.unitsVal + G.unitsVal ≠ Set.univ := fun h ↦ by
    have h1 : (1 : GaloisField 2 4) ∈ G.unitsVal + G.unitsVal := h ▸ Set.mem_univ 1
    rcases Set.mem_add.mp h1 with ⟨_, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, hsum⟩
    exact h1_not_add ⟨g₁, hg₁, g₂, hg₂, hsum⟩
  exact ⟨hidx, hcard, h1_not_add, h_not_univ⟩

end Witnesses

end Field
