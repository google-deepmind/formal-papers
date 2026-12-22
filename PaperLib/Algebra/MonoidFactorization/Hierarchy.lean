module

public import PaperLib.Algebra.MonoidFactorization.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Algebra.Group.Equiv.FinsuppAut
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Factorization Hierarchy, Weight Criteria, and Characterizations

This module develops the structural hierarchy and characterizations of additive commutative monoid
factorizations above `PaperLib.Algebra.MonoidFactorization.Basic`:

1. The six-property implication hierarchy: `UF → HF → BF → ACCP` and `UF → FF → BF` for arbitrary
   additive commutative monoids, and `ACCP → Atomic` for cancellative additive commutative monoids.
2. Additive weight criteria (`isBoundedFactorizationAddMonoid_of_weight` and
   `isFiniteFactorizationAddMonoid_of_weight`) for pointed monoids admitting a uniformly positive
   real-valued additive homomorphism.
3. The length-homomorphism characterization of half-factoriality
   (`isHalfFactorialAddMonoid_iff_exists_addMonoidHom_nat`).
4. The `ℚ`-linear independence characterization of unique factorization for pointed atomic
   submonoids of `ℚ`-vector spaces
   (`AddSubmonoid.isUniqueFactorizationAddMonoid_iff_linearIndependent`).

## Main declarations

- `IsUniqueFactorizationAddMonoid.toIsHalfFactorialAddMonoid`,
  `IsUniqueFactorizationAddMonoid.toIsFiniteFactorizationAddMonoid`,
  `IsHalfFactorialAddMonoid.toIsBoundedFactorizationAddMonoid`,
  `IsFiniteFactorizationAddMonoid.toIsBoundedFactorizationAddMonoid`,
  `IsBoundedFactorizationAddMonoid.toIsACCPAddMonoid`,
  `IsACCPAddMonoid.toIsAtomicAddMonoid`: the six-property implication hierarchy.
- `AddCommMonoid.toReducedEquiv`, `AddCommMonoid.addFactorizationLength_mul_le_of_weight`,
  `AddCommMonoid.addFactorizationLength_le_div_of_weight`,
  `AddCommMonoid.isBoundedFactorizationAddMonoid_of_weight`,
  `AddCommMonoid.isFiniteFactorizationAddMonoid_of_weight`: additive weight criteria.
- `IsHalfFactorialAddMonoid.lengthHom`,
  `IsHalfFactorialAddMonoid.lengthHom_mem_addFactorizationLengths`,
  `IsHalfFactorialAddMonoid.lengthHom_eq_of_mem_addFactorizationLengths`,
  `IsHalfFactorialAddMonoid.lengthHom_of_addIrreducible`,
  `isHalfFactorialAddMonoid_iff_exists_addMonoidHom_nat`: length-homomorphism characterization of
  half-factoriality.
- `AddSubmonoid.isUniqueFactorizationAddMonoid_iff_linearIndependent`: `ℚ`-linear independence
  characterization of unique factorization.
-/

@[expose] public section

open Algebra Function PaperLib

/-! ### Six-Property Implication Hierarchy -/

section Hierarchy

open _root_.AddCommMonoid
open _root_.PaperLib.AddCommMonoid

/-- Every unique factorization additive monoid is half-factorial. -/
instance (priority := 100) IsUniqueFactorizationAddMonoid.toIsHalfFactorialAddMonoid
    (M : Type*) [AddCommMonoid M] [IsUniqueFactorizationAddMonoid M] :
    IsHalfFactorialAddMonoid M where
  subsingleton_lengths x := by
    rw [addFactorizationLengths_def]
    exact (IsUniqueFactorizationAddMonoid.subsingleton_factorizations x).image
      (addFactorizationLength M)

/-- Every unique factorization additive monoid is a finite factorization monoid. -/
instance (priority := 100) IsUniqueFactorizationAddMonoid.toIsFiniteFactorizationAddMonoid
    (M : Type*) [AddCommMonoid M] [IsUniqueFactorizationAddMonoid M] :
    IsFiniteFactorizationAddMonoid M where
  finite_factorizations x :=
    (IsUniqueFactorizationAddMonoid.subsingleton_factorizations x).finite

/-- Every half-factorial additive monoid is a bounded factorization monoid. -/
instance (priority := 100) IsHalfFactorialAddMonoid.toIsBoundedFactorizationAddMonoid
    (M : Type*) [AddCommMonoid M] [IsHalfFactorialAddMonoid M] :
    IsBoundedFactorizationAddMonoid M where
  finite_lengths x := (IsHalfFactorialAddMonoid.subsingleton_lengths x).finite

/-- Every finite factorization additive monoid is a bounded factorization monoid. -/
instance (priority := 100) IsFiniteFactorizationAddMonoid.toIsBoundedFactorizationAddMonoid
    (M : Type*) [AddCommMonoid M] [IsFiniteFactorizationAddMonoid M] :
    IsBoundedFactorizationAddMonoid M where
  finite_lengths x := by
    rw [addFactorizationLengths_def]
    exact (IsFiniteFactorizationAddMonoid.finite_factorizations x).image (addFactorizationLength M)

/-- Every bounded factorization additive commutative monoid satisfies ACCP. -/
instance (priority := 100) IsBoundedFactorizationAddMonoid.toIsACCPAddMonoid
    (M : Type*) [AddCommMonoid M] [IsBoundedFactorizationAddMonoid M] :
    IsACCPAddMonoid M := by
  rw [isACCPAddMonoid_iff_not_exists_strict_chain]
  rintro ⟨f, hf⟩
  have hstep : ∀ n : ℕ, ∃ d : M, ¬ IsAddUnit d ∧ f n = f (n + 1) + d := by
    intro n
    obtain ⟨⟨d, hfd⟩, hnot⟩ := hf n
    refine ⟨d, fun hdu ↦ hnot ⟨(-hdu.addUnit : AddUnits M), ?_⟩, hfd⟩
    calc
      f (n + 1) = f (n + 1) + ((hdu.addUnit : M) + (-hdu.addUnit : AddUnits M)) := by
          rw [AddUnits.add_neg, add_zero]
      _ = (f (n + 1) + d) + (-hdu.addUnit : AddUnits M) := by
          rw [← add_assoc, IsAddUnit.addUnit_spec hdu]
      _ = f n + (-hdu.addUnit : AddUnits M) := by rw [hfd]
  choose d hd hfd using hstep
  have hprefix : ∀ k : ℕ, ∃ u : AddFactorization M,
      k ≤ addFactorizationLength M u ∧
        addFactorizationMap M u + toReduced (f k) = toReduced (f 0) := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _, by rw [map_zero, zero_add]⟩
    | succ k ih =>
      obtain ⟨u, hulen, hueq⟩ := ih
      obtain ⟨w, hw⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty (d k)
      have hwlen : 0 < addFactorizationLength M w :=
        pos_of_mem_addFactorizationLengths (hd k) (mem_addFactorizationLengths_iff.mpr ⟨w, hw, rfl⟩)
      refine ⟨u + w, ?_, ?_⟩
      · rw [map_add]
        omega
      · rw [map_add, mem_addFactorizationsOf_iff.mp hw, add_assoc, ← map_add,
          add_comm (d k) (f (k + 1)), ← hfd k, hueq]
  have hbdd : BddAbove (addFactorizationLengths (f 0)) :=
    Set.finite_iff_bddAbove.mp (IsBoundedFactorizationAddMonoid.finite_lengths (f 0))
  obtain ⟨N, hN⟩ := hbdd
  obtain ⟨u, hulen, hueq⟩ := hprefix (N + 1)
  obtain ⟨z, hz⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty (f (N + 1))
  have huz : u + z ∈ addFactorizationsOf (f 0) := by
    rw [mem_addFactorizationsOf_iff, map_add, mem_addFactorizationsOf_iff.mp hz, hueq]
  have hlen_le : addFactorizationLength M (u + z) ≤ N :=
    hN (mem_addFactorizationLengths_iff.mpr ⟨u + z, huz, rfl⟩)
  rw [map_add] at hlen_le
  omega

/-- Every cancellative additive commutative monoid satisfying ACCP is atomic. -/
instance (priority := 100) IsACCPAddMonoid.toIsAtomicAddMonoid
    (M : Type*) [AddCommMonoid M] [IsCancelAdd M] [IsACCPAddMonoid M] :
    IsAtomicAddMonoid M where
  exists_factorization x₀ hx₀ := by
    refine (wf_strictDvd_of_isACCPAddMonoid M).induction
      (C := fun x ↦ ¬ IsAddUnit x → (addFactorizationsOf x).Nonempty)
      x₀ (fun x ih hx ↦ ?_) hx₀
    by_cases hirr : AddIrreducible x
    · rw [PaperLib.AddIrreducible.addFactorizationsOf_eq hirr]
      exact Set.singleton_nonempty _
    · rw [addIrreducible_iff] at hirr
      push Not at hirr
      obtain ⟨a, b, hab, ha, hb⟩ := hirr hx
      obtain ⟨za, hza⟩ := ih a ⟨b, hb, hab⟩ ha
      obtain ⟨zb, hzb⟩ := ih b ⟨a, ha, hab.trans (add_comm a b)⟩ hb
      exact ⟨za + zb, hab ▸ add_mem_addFactorizationsOf_add hza hzb⟩

end Hierarchy

/-! ### Additive Weight Criteria -/

namespace AddCommMonoid

section Weight

open _root_.PaperLib.AddCommMonoid

/-- In a pointed additive commutative monoid, `toReduced : M →+ ReducedAddMonoid M` is an
additive equivalence. -/
noncomputable def toReducedEquiv (M : Type*) [AddCommMonoid M] [Subsingleton (AddUnits M)] :
    M ≃+ ReducedAddMonoid M :=
  AddEquiv.ofBijective toReduced
    ⟨fun a b hab ↦ by
      obtain ⟨u, hu⟩ := toReduced_eq_iff.mp hab
      rw [AddUnits.eq_zero u, AddUnits.val_zero, add_zero] at hu
      exact hu,
    toReduced_surjective⟩

variable {M : Type*} [AddCommMonoid M] [Subsingleton (AddUnits M)]

/-- Evaluation of `toReducedEquiv M` agrees with `toReduced`. -/
@[simp, grind =]
lemma toReducedEquiv_apply (x : M) : toReducedEquiv M x = toReduced x :=
  rfl

/-- Applying `toReduced` to `(toReducedEquiv M).symm y` recovers `y`. -/
@[simp, grind =]
lemma toReduced_toReducedEquiv_symm (y : ReducedAddMonoid M) :
    toReduced ((toReducedEquiv M).symm y) = y :=
  (toReducedEquiv M).apply_symm_apply y

private lemma addFactorizationLength_mul_le_map_weight (w : M →+ ℝ) {δ : ℝ}
    (hw : ∀ x : M, x ≠ 0 → δ ≤ w x) (z : AddFactorization M) :
    (addFactorizationLength M z : ℝ) * δ ≤
      w ((toReducedEquiv M).symm (addFactorizationMap M z)) := by
  refine z.induction ?_ ?_
  · simp
  · intro a n f _ _ ih
    have ha0 : (toReducedEquiv M).symm a.val ≠ 0 := by
      intro h0
      have ha1 : a.val = 0 := by
        simpa only [toReduced_toReducedEquiv_symm, map_zero] using congrArg toReduced h0
      exact a.property.ne_zero ha1
    have hwa : δ ≤ w ((toReducedEquiv M).symm a.val) := hw _ ha0
    rw [map_add (addFactorizationLength M), addFactorizationLength_single,
      map_add (addFactorizationMap M), addFactorizationMap_single,
      map_add (toReducedEquiv M).symm, map_nsmul (toReducedEquiv M).symm,
      map_add w, map_nsmul w, nsmul_eq_mul, Nat.cast_add, add_mul]
    have hmul : (n : ℝ) * δ ≤ (n : ℝ) * w ((toReducedEquiv M).symm a.val) :=
      mul_le_mul_of_nonneg_left hwa (Nat.cast_nonneg n)
    linarith

/-- Under an additive weight `w : M →+ ℝ` bounded below by `δ > 0` on nonzero elements, every
factorization `z ∈ addFactorizationsOf x` satisfies `(addFactorizationLength M z : ℝ) * δ ≤ w x`.
-/
theorem addFactorizationLength_mul_le_of_weight (w : M →+ ℝ) {δ : ℝ}
    (hw : ∀ x : M, x ≠ 0 → δ ≤ w x) {x : M} {z : AddFactorization M}
    (hz : z ∈ addFactorizationsOf x) :
    (addFactorizationLength M z : ℝ) * δ ≤ w x := by
  have h := addFactorizationLength_mul_le_map_weight w hw z
  rw [mem_addFactorizationsOf_iff.mp hz, ← toReducedEquiv_apply,
    (toReducedEquiv M).symm_apply_apply] at h
  exact h

/-- Under an additive weight `w : M →+ ℝ` bounded below by `δ > 0` on nonzero elements, every
factorization `z ∈ addFactorizationsOf x` has length at most `w x / δ`. -/
theorem addFactorizationLength_le_div_of_weight (w : M →+ ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ x : M, x ≠ 0 → δ ≤ w x) {x : M} {z : AddFactorization M}
    (hz : z ∈ addFactorizationsOf x) :
    (addFactorizationLength M z : ℝ) ≤ w x / δ :=
  (le_div_iff₀ hδ).mpr (addFactorizationLength_mul_le_of_weight w hw hz)

/-- A pointed additive commutative monoid admitting an additive weight `w : M →+ ℝ` bounded
below by `δ > 0` on nonzero elements is a bounded factorization monoid. -/
theorem isBoundedFactorizationAddMonoid_of_weight (w : M →+ ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ x : M, x ≠ 0 → δ ≤ w x) : IsBoundedFactorizationAddMonoid M where
  exists_factorization x₀ hx₀ := by
    have hwf : WellFounded (fun a b : M ↦ Nat.floor (w a / δ) < Nat.floor (w b / δ)) :=
      InvImage.wf (fun y ↦ Nat.floor (w y / δ)) Nat.lt_wfRel.wf
    refine hwf.induction (C := fun x ↦ ¬ IsAddUnit x → (addFactorizationsOf x).Nonempty) x₀
      (fun x ih hx ↦ ?_) hx₀
    have hx0 : x ≠ 0 := by rwa [ne_eq, ← isAddUnit_iff_eq_zero]
    by_cases hirr : AddIrreducible x
    · rw [PaperLib.AddIrreducible.addFactorizationsOf_eq hirr]
      exact Set.singleton_nonempty _
    · rw [addIrreducible_iff_of_subsingleton_addUnits] at hirr
      push Not at hirr
      obtain ⟨a, b, hab, ha0, hb0⟩ := hirr hx0
      have hwa : δ ≤ w a := hw a ha0
      have hwb : δ ≤ w b := hw b hb0
      have ha_nonneg : 0 ≤ w a / δ := div_nonneg (le_trans hδ.le hwa) hδ.le
      have hb_nonneg : 0 ≤ w b / δ := div_nonneg (le_trans hδ.le hwb) hδ.le
      have ha_lt : Nat.floor (w a / δ) < Nat.floor (w x / δ) := by
        have hstep : w a / δ + 1 ≤ w x / δ := by
          rw [hab, map_add, ← div_self hδ.ne', ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hδ.le
        have hfl := Nat.floor_mono hstep
        rw [Nat.floor_add_one ha_nonneg] at hfl
        omega
      have hb_lt : Nat.floor (w b / δ) < Nat.floor (w x / δ) := by
        have hstep : w b / δ + 1 ≤ w x / δ := by
          rw [hab, map_add, ← div_self hδ.ne', ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hδ.le
        have hfl := Nat.floor_mono hstep
        rw [Nat.floor_add_one hb_nonneg] at hfl
        omega
      obtain ⟨za, hza⟩ := ih a ha_lt (by rwa [isAddUnit_iff_eq_zero])
      obtain ⟨zb, hzb⟩ := ih b hb_lt (by rwa [isAddUnit_iff_eq_zero])
      exact ⟨za + zb, hab ▸ add_mem_addFactorizationsOf_add hza hzb⟩
  finite_lengths x := by
    refine (Set.finite_Iic (Nat.floor (w x / δ))).subset ?_
    intro n hn
    rw [mem_addFactorizationLengths_iff] at hn
    obtain ⟨z, hz, rfl⟩ := hn
    exact Nat.le_floor (addFactorizationLength_le_div_of_weight w hδ hw hz)

/-- A pointed additive commutative monoid admitting an additive weight `w : M →+ ℝ` bounded
below by `δ > 0` on nonzero elements, such that `{a : M | AddIrreducible a ∧ w a ≤ R}` is finite
for every `R : ℝ`, is a finite factorization monoid. -/
theorem isFiniteFactorizationAddMonoid_of_weight (w : M →+ ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ x : M, x ≠ 0 → δ ≤ w x)
    (hfin : ∀ R : ℝ, {a : M | AddIrreducible a ∧ w a ≤ R}.Finite) :
    IsFiniteFactorizationAddMonoid M := by
  classical
  let _ : IsBoundedFactorizationAddMonoid M := isBoundedFactorizationAddMonoid_of_weight w hδ hw
  refine { finite_factorizations := fun x ↦ ?_ }
  let g : {b : ReducedAddMonoid M // AddIrreducible b} → M := fun b ↦ (toReducedEquiv M).symm b.val
  have hg_inj : Injective g := (toReducedEquiv M).symm.injective.comp Subtype.val_injective
  have hw_nonneg : ∀ y : M, 0 ≤ w y := fun y ↦ by
    by_cases hy : y = 0
    · simp [hy]
    · exact le_trans hδ.le (hw y hy)
  let S_red : Set {b : ReducedAddMonoid M // AddIrreducible b} := {b | w (g b) ≤ w x}
  have hS_sub : S_red ⊆ g ⁻¹' {a : M | AddIrreducible a ∧ w a ≤ w x} := fun b hb ↦
    ⟨addIrreducible_toReduced_iff.mp (by simpa [g] using b.property), hb⟩
  have hS_fin : S_red.Finite :=
    ((hfin (w x)).preimage hg_inj.injOn).subset hS_sub
  let F : Finset {b : ReducedAddMonoid M // AddIrreducible b} := hS_fin.toFinset
  let N : ℕ := Nat.floor (w x / δ)
  have hsum_w : ∀ z : AddFactorization M,
      z.sum (fun a n ↦ (n : ℝ) * w (g a)) =
        w ((toReducedEquiv M).symm (addFactorizationMap M z)) := fun z ↦ by
    refine z.induction ?_ ?_
    · simp
    · intro a n f _ _ ih
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun b n₁ n₂ ↦ by push_cast; ring),
        Finsupp.sum_single_index (by simp), ih, map_add (addFactorizationMap M),
        addFactorizationMap_single, map_add (toReducedEquiv M).symm,
        map_nsmul (toReducedEquiv M).symm, map_add w, map_nsmul w, nsmul_eq_mul]
  have hsupp_sub : ∀ z ∈ addFactorizationsOf x, z.support ⊆ F := fun z hz b hb ↦ by
    rw [Set.Finite.mem_toFinset]
    change w (g b) ≤ w x
    have hsum := hsum_w z
    rw [mem_addFactorizationsOf_iff.mp hz, ← toReducedEquiv_apply,
      (toReducedEquiv M).symm_apply_apply] at hsum
    have hle_sum : (z b : ℝ) * w (g b) ≤ z.sum (fun a n ↦ (n : ℝ) * w (g a)) := by
      rw [Finsupp.sum]
      exact Finset.single_le_sum (f := fun a ↦ (z a : ℝ) * w (g a))
        (fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw_nonneg (g a))) hb
    have hzb1 : (1 : ℝ) ≤ (z b : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb))
    have h1 : w (g b) ≤ (z b : ℝ) * w (g b) := by
      simpa using mul_le_mul_of_nonneg_right hzb1 (hw_nonneg (g b))
    linarith
  have hbound : ∀ z ∈ addFactorizationsOf x, ∀ b, z b ≤ N := fun z hz b ↦ by
    have hlen : addFactorizationLength M z ≤ N :=
      Nat.le_floor (addFactorizationLength_le_div_of_weight w hδ hw hz)
    by_cases hb : b ∈ z.support
    · have hle : z b ≤ addFactorizationLength M z := by
        rw [addFactorizationLength_apply, Finsupp.sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hb
      exact hle.trans hlen
    · rw [Finsupp.notMem_support_iff.mp hb]
      exact Nat.zero_le N
  let φ : addFactorizationsOf x → (F → Fin (N + 1)) := fun z b ↦
    ⟨z.val b.val, Nat.lt_succ_of_le (hbound z.val z.property b.val)⟩
  have hφ_inj : Injective φ := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
    apply Subtype.ext
    ext b
    by_cases hb : b ∈ F
    · exact congrArg Fin.val (congrFun heq ⟨b, hb⟩)
    · have h1 : b ∉ z₁.support := fun h ↦ hb (hsupp_sub z₁ hz₁ h)
      have h2 : b ∉ z₂.support := fun h ↦ hb (hsupp_sub z₂ hz₂ h)
      rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
  have hfin_type : Finite (addFactorizationsOf x) := Finite.of_injective φ hφ_inj
  exact Set.toFinite (addFactorizationsOf x)

end Weight

end AddCommMonoid

/-! ### Length Homomorphism Characterization of Half-Factoriality -/

section LengthHomomorphism

open _root_.AddCommMonoid
open _root_.PaperLib.AddCommMonoid

private lemma addMonoidHom_nat_eq_zero_of_isAddUnit {M : Type*} [AddCommMonoid M]
    (ℓ : M →+ ℕ) {u : M} (hu : IsAddUnit u) : ℓ u = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_neg
  have hsum : ℓ u + ℓ v = 0 := by rw [← map_add, hv, map_zero]
  omega

private lemma addMonoidHom_nat_eq_of_toReduced_eq {M : Type*} [AddCommMonoid M]
    (ℓ : M →+ ℕ) {a b : M} (h : toReduced a = toReduced b) : ℓ a = ℓ b := by
  obtain ⟨u, hu⟩ := toReduced_eq_iff.mp h
  have h1 := congrArg ℓ hu
  rw [map_add, addMonoidHom_nat_eq_zero_of_isAddUnit ℓ u.isAddUnit, add_zero] at h1
  exact h1

private lemma addMonoidHom_nat_apply_eq_length {M : Type*} [AddCommMonoid M]
    (ℓ : M →+ ℕ) (hℓ : ∀ a : M, AddIrreducible a → ℓ a = 1)
    {x : M} {z : AddFactorization M} (hz : z ∈ addFactorizationsOf x) :
    ℓ x = addFactorizationLength M z := by
  let ℓ_red : ReducedAddMonoid M →+ ℕ :=
    (unitAddCon M).lift ℓ fun _ _ hab ↦
      addMonoidHom_nat_eq_of_toReduced_eq ℓ ((AddCon.eq (unitAddCon M)).mpr hab)
  have hℓ_red : ∀ y : M, ℓ_red (toReduced y) = ℓ y := fun _ ↦ rfl
  have hsum : ∀ w : AddFactorization M,
      ℓ_red (addFactorizationMap M w) = addFactorizationLength M w := fun w ↦ by
    refine w.induction ?_ ?_
    · rw [map_zero, map_zero, map_zero]
    · intro a n f _ _ ih
      obtain ⟨a₀, ha₀⟩ := toReduced_surjective a.val
      have ha₀_irr : AddIrreducible a₀ := addIrreducible_toReduced_iff.mp (ha₀ ▸ a.property)
      have ha_val : ℓ_red a.val = 1 := by rw [← ha₀, hℓ_red, hℓ a₀ ha₀_irr]
      rw [map_add (addFactorizationMap M), addFactorizationMap_single, map_add ℓ_red,
        map_nsmul ℓ_red, ha_val, smul_eq_mul, mul_one, ih, map_add (addFactorizationLength M),
        addFactorizationLength_single]
  rw [← hℓ_red x, ← mem_addFactorizationsOf_iff.mp hz, hsum z]

/-- Canonical length homomorphism `M →+ ℕ` on a half-factorial additive commutative monoid `M`,
sending each element to its unique factorization length. -/
noncomputable def IsHalfFactorialAddMonoid.lengthHom (M : Type*) [AddCommMonoid M]
    [IsHalfFactorialAddMonoid M] : M →+ ℕ where
  toFun x := Classical.choose (IsAtomicAddMonoid.addFactorizationLengths_nonempty x)
  map_zero' := by
    let n₀ := Classical.choose (IsAtomicAddMonoid.addFactorizationLengths_nonempty (0 : M))
    have hmem : n₀ ∈ addFactorizationLengths (0 : M) :=
      Classical.choose_spec (IsAtomicAddMonoid.addFactorizationLengths_nonempty (0 : M))
    rw [addFactorizationLengths_zero] at hmem
    exact Set.mem_singleton_iff.mp hmem
  map_add' x y := by
    have hx := Classical.choose_spec (IsAtomicAddMonoid.addFactorizationLengths_nonempty x)
    have hy := Classical.choose_spec (IsAtomicAddMonoid.addFactorizationLengths_nonempty y)
    have hxy := Classical.choose_spec (IsAtomicAddMonoid.addFactorizationLengths_nonempty (x + y))
    exact IsHalfFactorialAddMonoid.subsingleton_lengths (x + y) hxy
      (add_mem_addFactorizationLengths_add hx hy)

/-- The value `IsHalfFactorialAddMonoid.lengthHom M x` belongs to `addFactorizationLengths x`. -/
theorem IsHalfFactorialAddMonoid.lengthHom_mem_addFactorizationLengths {M : Type*}
    [AddCommMonoid M] [IsHalfFactorialAddMonoid M] (x : M) :
    IsHalfFactorialAddMonoid.lengthHom M x ∈ addFactorizationLengths x :=
  Classical.choose_spec (IsAtomicAddMonoid.addFactorizationLengths_nonempty x)

/-- Any element `n ∈ addFactorizationLengths x` equals
`IsHalfFactorialAddMonoid.lengthHom M x`. -/
theorem IsHalfFactorialAddMonoid.lengthHom_eq_of_mem_addFactorizationLengths {M : Type*}
    [AddCommMonoid M] [IsHalfFactorialAddMonoid M] {x : M} {n : ℕ}
    (hn : n ∈ addFactorizationLengths x) :
    IsHalfFactorialAddMonoid.lengthHom M x = n :=
  IsHalfFactorialAddMonoid.subsingleton_lengths x
    (IsHalfFactorialAddMonoid.lengthHom_mem_addFactorizationLengths x) hn

/-- `IsHalfFactorialAddMonoid.lengthHom M` takes the value `1` on every atom. -/
@[simp]
theorem IsHalfFactorialAddMonoid.lengthHom_of_addIrreducible {M : Type*} [AddCommMonoid M]
    [IsHalfFactorialAddMonoid M] {a : M} (ha : AddIrreducible a) :
    IsHalfFactorialAddMonoid.lengthHom M a = 1 :=
  IsHalfFactorialAddMonoid.lengthHom_eq_of_mem_addFactorizationLengths
    (by rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha]; exact Set.mem_singleton 1)

/-- An atomic additive commutative monoid `M` is half-factorial if and only if there exists a
monoid homomorphism `ℓ : M →+ ℕ` sending every atom of `M` to `1`. -/
theorem isHalfFactorialAddMonoid_iff_exists_addMonoidHom_nat (M : Type*) [AddCommMonoid M]
    [IsAtomicAddMonoid M] :
    IsHalfFactorialAddMonoid M ↔ ∃ ℓ : M →+ ℕ, ∀ a : M, AddIrreducible a → ℓ a = 1 := by
  constructor
  · intro _
    exact ⟨IsHalfFactorialAddMonoid.lengthHom M,
      fun _ ha ↦ IsHalfFactorialAddMonoid.lengthHom_of_addIrreducible ha⟩
  · rintro ⟨ℓ, hℓ⟩
    refine ⟨fun x n₁ hn₁ n₂ hn₂ ↦ ?_⟩
    rw [mem_addFactorizationLengths_iff] at hn₁ hn₂
    obtain ⟨z₁, hz₁, rfl⟩ := hn₁
    obtain ⟨z₂, hz₂, rfl⟩ := hn₂
    rw [← addMonoidHom_nat_apply_eq_length ℓ hℓ hz₁,
      ← addMonoidHom_nat_apply_eq_length ℓ hℓ hz₂]

end LengthHomomorphism

/-! ### Rational Linear Independence Characterization of Unique Factorization -/

section LinearIndependence

open _root_.AddCommMonoid
open _root_.PaperLib.AddCommMonoid

/-- A pointed atomic additive submonoid `M` of a `ℚ`-vector space `V` is a unique factorization
monoid if and only if its atoms are `ℚ`-linearly independent in `V`. -/
theorem AddSubmonoid.isUniqueFactorizationAddMonoid_iff_linearIndependent
    {V : Type*} [AddCommGroup V] [Module ℚ V] (M : AddSubmonoid V)
    [Subsingleton (AddUnits M)] [IsAtomicAddMonoid M] :
    IsUniqueFactorizationAddMonoid M ↔
      LinearIndependent ℚ (fun a : {a : M // AddIrreducible a} ↦ ((a : M) : V)) := by
  let atomEquiv : {a : M // AddIrreducible a} ≃ {b : ReducedAddMonoid M // AddIrreducible b} :=
    { toFun := fun a ↦ ⟨toReduced a.val, addIrreducible_toReduced_iff.mpr a.property⟩
      invFun := fun b ↦ ⟨(toReducedEquiv M).symm b.val,
        addIrreducible_toReduced_iff.mp (by simpa using b.property)⟩
      left_inv := fun a ↦ Subtype.ext ((toReducedEquiv M).symm_apply_apply a.val)
      right_inv := fun b ↦ Subtype.ext (toReduced_toReducedEquiv_symm b.val) }
  let factEquiv : ({a : M // AddIrreducible a} →₀ ℕ) ≃+ AddFactorization M :=
    Finsupp.domCongr atomEquiv
  let evalM : ({a : M // AddIrreducible a} →₀ ℕ) →+ M :=
    Finsupp.liftAddHom fun a : {a : M // AddIrreducible a} ↦
      { toFun := fun n : ℕ ↦ n • (a : M)
        map_zero' := zero_nsmul _
        map_add' := fun n₁ n₂ ↦ add_nsmul _ n₁ n₂ }
  have heval : ∀ f : {a : M // AddIrreducible a} →₀ ℕ,
      (toReducedEquiv M).symm (addFactorizationMap M (factEquiv f)) = evalM f := fun f ↦ by
    refine f.induction ?_ ?_
    · simp
    · intro a n g _ _ ih
      have hsingle : factEquiv (Finsupp.single a n) = Finsupp.single (atomEquiv a) n :=
        PaperLib.Finsupp.domCongr_single atomEquiv a n
      rw [map_add factEquiv, map_add (addFactorizationMap M), hsingle, addFactorizationMap_single,
        map_add (toReducedEquiv M).symm, map_nsmul (toReducedEquiv M).symm, ih, map_add evalM,
        Finsupp.liftAddHom_apply_single]
      change n • (toReducedEquiv M).symm (toReduced a.val) + evalM g = n • a.val + evalM g
      rw [← toReducedEquiv_apply, (toReducedEquiv M).symm_apply_apply]
  have hmem : ∀ (x : M) (f : {a : M // AddIrreducible a} →₀ ℕ),
      factEquiv f ∈ addFactorizationsOf x ↔ evalM f = x := fun x f ↦ by
    rw [mem_addFactorizationsOf_iff, ← heval f, ← toReducedEquiv_apply,
      (toReducedEquiv M).symm_apply_eq]
  have hcoe_evalM : ∀ (f : {a : M // AddIrreducible a} →₀ ℕ)
      (S : Finset {a : M // AddIrreducible a}), f.support ⊆ S →
      ((evalM f : M) : V) = ∑ a ∈ S, (f a : ℚ) • ((a : M) : V) := fun f S hsub ↦ by
    classical
    change M.subtype (f.sum fun a n ↦ n • (a : M)) = ∑ a ∈ S, (f a : ℚ) • ((a : M) : V)
    rw [Finsupp.sum_of_support_subset f hsub (fun a n ↦ n • (a : M)) (fun _ _ ↦ zero_nsmul _),
      map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ((f a • (a : M) : M) : V) = (f a : ℚ) • ((a : M) : V)
    rw [AddSubmonoidClass.coe_nsmul, Nat.cast_smul_eq_nsmul]
  constructor
  · intro _
    rw [linearIndependent_iff]
    intro l hl
    classical
    let D : ℕ := ∏ a ∈ l.support, (l a).den
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun a _ ↦ (l a).den_nz)
    have hex_int : ∀ a : {a : M // AddIrreducible a}, ∃ c : ℤ, (D : ℚ) * l a = c := fun a ↦ by
      by_cases ha : a ∈ l.support
      · obtain ⟨k, hk⟩ : (l a).den ∣ D := Finset.dvd_prod_of_mem _ ha
        refine ⟨(k : ℤ) * (l a).num, ?_⟩
        have hnum : ((l a).den : ℚ) * l a = (l a).num := Rat.den_mul_eq_num (l a)
        calc
          (D : ℚ) * l a = (k : ℚ) * (((l a).den : ℚ) * l a) := by
            rw [hk, Nat.cast_mul]; ring
          _ = (k : ℚ) * ((l a).num : ℚ) := by rw [hnum]
          _ = (((k : ℤ) * (l a).num : ℤ) : ℚ) := by push_cast; rfl
      · refine ⟨0, ?_⟩
        rw [Finsupp.notMem_support_iff.mp ha, mul_zero, Int.cast_zero]
    choose c hc using hex_int
    let p : {a : M // AddIrreducible a} →₀ ℕ :=
      Finsupp.onFinset l.support (fun a ↦ (c a).toNat) fun a ha ↦ by
        by_contra hnot
        have hc0 : c a = 0 := Int.cast_injective (by
          rw [← hc a, Finsupp.notMem_support_iff.mp hnot, mul_zero, Int.cast_zero])
        rw [hc0] at ha
        exact ha rfl
    let q : {a : M // AddIrreducible a} →₀ ℕ :=
      Finsupp.onFinset l.support (fun a ↦ (-c a).toNat) fun a ha ↦ by
        by_contra hnot
        have hc0 : c a = 0 := Int.cast_injective (by
          rw [← hc a, Finsupp.notMem_support_iff.mp hnot, mul_zero, Int.cast_zero])
        rw [hc0, neg_zero] at ha
        exact ha rfl
    have hsum_pq : evalM p = evalM q := by
      apply Subtype.coe_injective
      have hcomb : ((evalM p : M) : V) - ((evalM q : M) : V) = 0 := by
        rw [hcoe_evalM p l.support Finsupp.support_onFinset_subset,
          hcoe_evalM q l.support Finsupp.support_onFinset_subset, ← Finset.sum_sub_distrib]
        have hterm : ∑ a ∈ l.support, ((p a : ℚ) • ((a : M) : V) - (q a : ℚ) • ((a : M) : V)) =
            (D : ℚ) • (Finsupp.linearCombination ℚ (fun a : {a : M // AddIrreducible a} ↦
              ((a : M) : V)) l) := by
          rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hpq : (p a : ℚ) - (q a : ℚ) = (c a : ℚ) := by
            have hcp : ((c a).toNat : ℤ) - ((-c a).toNat : ℤ) = c a := by omega
            have hcpQ : (((c a).toNat : ℚ)) - (((-c a).toNat : ℚ)) = (c a : ℚ) := by
              exact_mod_cast hcp
            simpa only [p, q, Finsupp.onFinset_apply] using hcpQ
          rw [← sub_smul, hpq, ← hc a, mul_smul]
        rw [hterm, hl, smul_zero]
      exact sub_eq_zero.mp hcomb
    let x : M := evalM q
    have hfp : factEquiv p ∈ addFactorizationsOf x := (hmem x p).mpr hsum_pq
    have hfq : factEquiv q ∈ addFactorizationsOf x := (hmem x q).mpr rfl
    have hpq_eq : p = q := factEquiv.injective
      (IsUniqueFactorizationAddMonoid.subsingleton_factorizations x hfp hfq)
    ext a
    have hc0 : (c a : ℚ) = 0 := by
      have hpa : p a = q a := congrArg (fun f ↦ f a) hpq_eq
      have hpa' : (c a).toNat = (-c a).toNat := by simpa [p, q, Finsupp.onFinset_apply] using hpa
      have : c a = 0 := by omega
      simp [this]
    have hDa : (D : ℚ) * l a = 0 := by rw [hc a, hc0]
    exact (mul_eq_zero.mp hDa).resolve_left hD_ne
  · intro hli
    refine ⟨fun x z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    obtain ⟨f₁, rfl⟩ := factEquiv.surjective z₁
    obtain ⟨f₂, rfl⟩ := factEquiv.surjective z₂
    have hf₁ : evalM f₁ = x := (hmem x f₁).mp hz₁
    have hf₂ : evalM f₂ = x := (hmem x f₂).mp hz₂
    have hcoe_lc : ∀ f : {a : M // AddIrreducible a} →₀ ℕ,
        Finsupp.linearCombination ℚ
          (fun a : {a : M // AddIrreducible a} ↦ ((a : M) : V))
          (f.mapRange (Nat.cast : ℕ → ℚ) Nat.cast_zero) =
          ((evalM f : M) : V) := fun f ↦ by
      refine f.induction ?_ ?_
      · simp
      · intro a n g _ _ ih
        have hmap : (Finsupp.single a n + g).mapRange (Nat.cast : ℕ → ℚ) Nat.cast_zero =
            Finsupp.single a (n : ℚ) + g.mapRange (Nat.cast : ℕ → ℚ) Nat.cast_zero := by
          ext b
          by_cases hb : b = a
          · subst hb; simp
          · simp [Finsupp.single_eq_of_ne hb]
        rw [hmap, map_add, Finsupp.linearCombination_single, ih, map_add evalM,
          Finsupp.liftAddHom_apply_single, AddSubmonoid.coe_add]
        change (n : ℚ) • ((a : M) : V) + ((evalM g : M) : V) =
          ((n • (a : M) : M) : V) + ((evalM g : M) : V)
        rw [AddSubmonoidClass.coe_nsmul, Nat.cast_smul_eq_nsmul]
    have hlin : Finsupp.linearCombination ℚ
        (fun a : {a : M // AddIrreducible a} ↦ ((a : M) : V))
        (f₁.mapRange (Nat.cast : ℕ → ℚ) Nat.cast_zero -
          f₂.mapRange (Nat.cast : ℕ → ℚ) Nat.cast_zero) = 0 := by
      rw [map_sub, sub_eq_zero, hcoe_lc f₁, hcoe_lc f₂, hf₁, hf₂]
    have hdiff := (linearIndependent_iff.mp hli) _ hlin
    have hmap_eq : f₁.mapRange (Nat.cast : ℕ → ℚ) Nat.cast_zero =
        f₂.mapRange (Nat.cast : ℕ → ℚ) Nat.cast_zero := sub_eq_zero.mp hdiff
    congr 1
    ext a
    exact Nat.cast_injective (congrArg (fun f ↦ f a) hmap_eq)

end LinearIndependence
