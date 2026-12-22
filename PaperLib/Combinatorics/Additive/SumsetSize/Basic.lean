module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Sumset-Size Sets, Cardinality Bounds, and Domain Equivalences

This module develops the core theory of sumset-size sets `Finset.nsmulSumsetSizeSet X h k`:
1. **Freiman `h`-isomorphism invariance**: `IsAddFreimanIso.iff_fin_sum_eq`,
   `IsAddFreimanIso.card_nsmul_eq`, and `IsAddFreimanIso.ncard_nsmul_eq`.
2. **Cardinality bounds and finiteness**: stars-and-bars upper bounds
   (`Finset.card_nsmul_le_choose_add_sub_one`, `Finset.card_nsmul_le_choose_card_sub_one`),
   linear-order Cauchy–Davenport lower bounds (`Finset.le_card_nsmul_of_linearOrder`), and
   `Finset.finite_sumsetSizeSet`.
3. **Invariance and domain equivalences**: invariance under injective additive homomorphisms,
   translations, and real affine maps (`Finset.card_nsmul_affine_real`), together with domain
   equalities across `ℕ`, `ℤ`, and `ℚ` in one and `n` dimensions.

## Main declarations

* `IsAddFreimanIso.iff_fin_sum_eq`, `IsAddFreimanIso.card_nsmul_eq`,
  `IsAddFreimanIso.ncard_nsmul_eq`.
* `Finset.nsmulSumsetSizeSet`, `Finset.nsmulSumsetSizeSet_def`,
  `Finset.mem_sumsetSizeSet_iff_ncard`, `Finset.mem_nsmulSumsetSizeSet_iff`,
  `Finset.card_nsmul_mem_sumsetSizeSet`.
* `Finset.le_card_nsmul_of_linearOrder`, `Finset.card_nsmul_le_choose_add_sub_one`,
  `Finset.card_nsmul_le_choose_card_sub_one`, `Finset.sumsetSizeSet_subset_Iic`,
  `Finset.finite_sumsetSizeSet`, `Finset.sumsetSizeSet_subset_Icc_of_linearOrder`.
* `Finset.sumsetSizeSet_subset_of_injective`, `Finset.card_nsmul_vadd_finset`,
  `Finset.card_nsmul_affine_real`, `Finset.sumsetSizeSet_nat_eq_int`,
  `Finset.sumsetSizeSet_int_eq_rat`, `Finset.sumsetSizeSet_int_subset_real`,
  `Finset.sumsetSizeSet_pi_nat_eq_int`, `Finset.sumsetSizeSet_pi_int_eq_rat`,
  `Finset.sumsetSizeSet_pi_int_subset_real`.

## References

* Melvyn B. Nathanson, *Compression and complexity for sumset sizes in additive number theory*,
  arXiv:2505.20998 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Pointwise

namespace IsAddFreimanIso

private lemma mem_nsmul_iff_exists_multiset {X : Type*} [AddCommMonoid X] [DecidableEq X]
    {A : Finset X} {h : ℕ} {x : X} :
    x ∈ h • A ↔ ∃ s : Multiset X, (∀ a ∈ s, a ∈ A) ∧ Multiset.card s = h ∧ s.sum = x := by
  induction h generalizing x with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero]
    exact ⟨fun hx ↦ ⟨0, by simp, rfl, hx.symm⟩, fun ⟨s, _, h0, hs⟩ ↦ by
      rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hs; exact hs.symm⟩
  | succ k ih =>
    rw [succ_nsmul, Finset.mem_add]
    constructor
    · rintro ⟨y, hy, a, ha, rfl⟩
      obtain ⟨s, hsA, hsc, rfl⟩ := (ih (x := y)).mp hy
      exact ⟨a ::ₘ s, fun b hb ↦ (Multiset.mem_cons.mp hb).elim (fun hba ↦ hba ▸ ha) (hsA b),
        by simp [hsc], by rw [Multiset.sum_cons, add_comm]⟩
    · rintro ⟨s, hsA, hsc, rfl⟩
      have hs_ne : s ≠ 0 := fun h0 ↦ by
        rw [h0, Multiset.card_zero] at hsc; exact Nat.succ_ne_zero k hsc.symm
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs_ne
      have hcons := Multiset.cons_erase ha
      have hcard := congr_arg Multiset.card hcons
      rw [Multiset.card_cons, hsc] at hcard
      refine ⟨(s.erase a).sum, (ih (x := (s.erase a).sum)).mpr
        ⟨s.erase a, fun b hb ↦ hsA b (Multiset.mem_of_mem_erase hb), by omega, rfl⟩,
        a, hsA a ha, ?_⟩
      rw [add_comm, ← Multiset.sum_cons a (s.erase a), hcons]

private lemma sum_univ_val_map {M : Type*} [AddCommMonoid M] {h : ℕ} (f : Fin h → M) :
    ((Finset.univ.val : Multiset (Fin h)).map f).sum = ∑ i : Fin h, f i := by
  rw [Finset.sum_eq_multiset_sum]

/-- Equivalent tuple-sum characterization of an additive `h`-Freiman isomorphism. -/
theorem iff_fin_sum_eq {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    {h : ℕ} {A : Set X} {B : Set Y} {φ : X → Y} :
    IsAddFreimanIso h A B φ ↔ Set.BijOn φ A B ∧
      ∀ a b : Fin h → X, (∀ i, a i ∈ A) → (∀ i, b i ∈ A) →
        (∑ i : Fin h, φ (a i) = ∑ i : Fin h, φ (b i) ↔ ∑ i : Fin h, a i = ∑ i : Fin h, b i) := by
  constructor
  · intro hφ
    refine ⟨hφ.bijOn, fun a b ha hb ↦ ?_⟩
    let s : Multiset X := (Finset.univ.val).map a
    let t : Multiset X := (Finset.univ.val).map b
    have hsA : ∀ x ∈ s, x ∈ A := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact ha i
    have htA : ∀ x ∈ t, x ∈ A := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact hb i
    have hsc : Multiset.card s = h := by simp [s]
    have htc : Multiset.card t = h := by simp [t]
    have hs1 : (s.map φ).sum = ∑ i : Fin h, φ (a i) := by
      dsimp [s]; rw [Multiset.map_map]; exact sum_univ_val_map (fun i ↦ φ (a i))
    have ht1 : (t.map φ).sum = ∑ i : Fin h, φ (b i) := by
      dsimp [t]; rw [Multiset.map_map]; exact sum_univ_val_map (fun i ↦ φ (b i))
    have hs2 : s.sum = ∑ i : Fin h, a i := sum_univ_val_map a
    have ht2 : t.sum = ∑ i : Fin h, b i := sum_univ_val_map b
    rw [← hs1, ← ht1, ← hs2, ← ht2]
    exact hφ.map_sum_eq_map_sum hsA htA hsc htc
  · rintro ⟨hbij, hsum⟩
    refine ⟨hbij, fun {s t} hs ht hsc htc ↦ ?_⟩
    have hex : ∀ (u : Multiset X), Multiset.card u = h →
        ∃ a : Fin h → X, (Finset.univ.val).map a = u := fun u hu ↦ by
      subst hu
      let l := u.toList
      have hl : l.length = Multiset.card u := Multiset.length_toList u
      let a : Fin (Multiset.card u) → X := fun i ↦ l[i.val]'(hl.symm ▸ i.isLt)
      refine ⟨a, ?_⟩
      have hlist : (List.finRange (Multiset.card u)).map a = l := by
        apply List.ext_getElem
        · simp [hl]
        · intro i h1 h2
          simp [a]
      have hm : (Finset.univ.val : Multiset (Fin (Multiset.card u))) =
          (List.finRange (Multiset.card u) : Multiset (Fin (Multiset.card u))) := rfl
      rw [hm, Multiset.map_coe, hlist]
      exact Multiset.coe_toList u
    obtain ⟨a, ha_eq⟩ := hex s hsc
    obtain ⟨b, hb_eq⟩ := hex t htc
    have haA : ∀ i, a i ∈ A := fun i ↦ hs (ha_eq ▸ Multiset.mem_map_of_mem a (mem_univ i))
    have hbA : ∀ i, b i ∈ A := fun i ↦ ht (hb_eq ▸ Multiset.mem_map_of_mem b (mem_univ i))
    have h1 : (s.map φ).sum = ∑ i : Fin h, φ (a i) := by
      rw [← ha_eq, Multiset.map_map]; exact sum_univ_val_map (fun i ↦ φ (a i))
    have h2 : (t.map φ).sum = ∑ i : Fin h, φ (b i) := by
      rw [← hb_eq, Multiset.map_map]; exact sum_univ_val_map (fun i ↦ φ (b i))
    have h3 : s.sum = ∑ i : Fin h, a i := by rw [← ha_eq]; exact sum_univ_val_map a
    have h4 : t.sum = ∑ i : Fin h, b i := by rw [← hb_eq]; exact sum_univ_val_map b
    rw [h1, h2, h3, h4]
    exact hsum a b haA hbA

/-- An additive `h`-Freiman isomorphism preserves the `Finset.card` of `h`-fold sumsets. -/
theorem card_nsmul_eq {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    [DecidableEq X] [DecidableEq Y] {h : ℕ} {A : Finset X} {B : Finset Y} {φ : X → Y}
    (hφ : IsAddFreimanIso h (A : Set X) (B : Set Y) φ) : #(h • A) = #(h • B) := by
  rcases Nat.eq_zero_or_pos h with rfl | _
  · simp
  refine Finset.card_bij (fun x hx ↦ ((mem_nsmul_iff_exists_multiset.mp hx).choose.map φ).sum)
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun y hy ↦ ?_)
  · have hs := (mem_nsmul_iff_exists_multiset.mp hx).choose_spec
    exact mem_nsmul_iff_exists_multiset.mpr ⟨_, fun b hb ↦ by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb; exact hφ.bijOn.mapsTo (hs.1 a ha),
      by simp [hs.2.1], rfl⟩
  · have hs₁ := (mem_nsmul_iff_exists_multiset.mp hx₁).choose_spec
    have hs₂ := (mem_nsmul_iff_exists_multiset.mp hx₂).choose_spec
    exact hs₁.2.2.symm.trans (((hφ.map_sum_eq_map_sum (fun _ ha ↦ hs₁.1 _ ha)
      (fun _ ha ↦ hs₂.1 _ ha) hs₁.2.1 hs₂.2.1).mp heq).trans hs₂.2.2)
  · obtain ⟨t, htB, htc, hts⟩ := mem_nsmul_iff_exists_multiset.mp hy
    let s := t.map (φ.invFunOn (A : Set X))
    have hsA : ∀ a ∈ s, a ∈ A := fun a ha ↦ by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha; exact hφ.invFunOn.bijOn.mapsTo (htB b hb)
    have hsx : s.sum ∈ h • A := mem_nsmul_iff_exists_multiset.mpr ⟨s, hsA, by simp [s, htc], rfl⟩
    have hch := (mem_nsmul_iff_exists_multiset.mp hsx).choose_spec
    have h1 := (hφ.map_sum_eq_map_sum (fun _ ha ↦ hch.1 _ ha) (fun _ ha ↦ hsA _ ha)
      hch.2.1 (by simp [s, htc])).mpr hch.2.2
    have hsmap : s.map φ = t := by
      dsimp [s]
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun b hb ↦
        hφ.bijOn.surjOn.rightInvOn_invFunOn (htB b hb)).trans (Multiset.map_id' t)
    exact ⟨s.sum, hsx, by rw [h1, hsmap, hts]⟩

/-- An additive `h`-Freiman isomorphism preserves the `Set.ncard` of `h`-fold sumsets. -/
theorem ncard_nsmul_eq {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    {h : ℕ} {A : Finset X} {B : Finset Y} {φ : X → Y}
    (hφ : IsAddFreimanIso h (A : Set X) (B : Set Y) φ) :
    (h • (A : Set X)).ncard = (h • (B : Set Y)).ncard := by
  classical
  simp only [← Finset.coe_nsmul, Set.ncard_coe_finset]
  exact hφ.card_nsmul_eq

end IsAddFreimanIso

namespace Finset

section SumsetSizeSet

/-- The set of `h`-fold sumset cardinalities `{#(h • A) | A : Finset X, #A = k}`. -/
noncomputable def nsmulSumsetSizeSet (X : Type*) [AddCommMonoid X] (h k : ℕ) : Set ℕ :=
  {t : ℕ | ∃ A : Finset X, #A = k ∧ (h • (A : Set X)).ncard = t}

theorem nsmulSumsetSizeSet_def (X : Type*) [AddCommMonoid X] (h k : ℕ) :
    nsmulSumsetSizeSet X h k = {t : ℕ | ∃ A : Finset X, #A = k ∧ (h • (A : Set X)).ncard = t} := by
  rfl

theorem mem_sumsetSizeSet_iff_ncard {X : Type*} [AddCommMonoid X] {h k t : ℕ} :
    t ∈ nsmulSumsetSizeSet X h k ↔ ∃ A : Finset X, #A = k ∧ (h • (A : Set X)).ncard = t := by
  rfl

@[grind =]
theorem mem_nsmulSumsetSizeSet_iff {X : Type*} [AddCommMonoid X] [DecidableEq X] {h k t : ℕ} :
    t ∈ nsmulSumsetSizeSet X h k ↔ ∃ A : Finset X, #A = k ∧ #(h • A) = t := by
  simp only [mem_sumsetSizeSet_iff_ncard, ← Finset.coe_nsmul, Set.ncard_coe_finset]

/-- The cardinality of `h • A` belongs to `Finset.nsmulSumsetSizeSet X h (#A)`. -/
theorem card_nsmul_mem_sumsetSizeSet {X : Type*} [AddCommMonoid X] [DecidableEq X]
    (h : ℕ) (A : Finset X) : #(h • A) ∈ nsmulSumsetSizeSet X h (#A) :=
  mem_nsmulSumsetSizeSet_iff.mpr ⟨A, rfl, rfl⟩

/-- Iterated sumset lower bound `h * #A - h + 1 ≤ #(h • A)` for nonempty `A`. -/
theorem le_card_nsmul_of_linearOrder {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedCancelAddMonoid α] {A : Finset α} (hA : A.Nonempty) (h : ℕ) :
    h * #A - h + 1 ≤ #(h • A) := by
  have hA1 : 1 ≤ #A := Finset.card_pos.mpr hA
  induction h with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul]
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (hA.nsmul (n := k)) hA
    have hk_le : k ≤ k * #A := Nat.le_mul_of_pos_right k hA1
    rw [Nat.add_one_mul]
    omega

/-- The antidiagonal sum map `f ↦ ∑ x ∈ A, f x • x` surjects onto `h • A`. -/
theorem image_finsuppAntidiag_sum_eq_nsmul {X : Type*} [AddCommMonoid X] [DecidableEq X]
    (A : Finset X) : ∀ h : ℕ, (A.finsuppAntidiag h).image (fun f ↦ ∑ x ∈ A, f x • x) = h • A
  | 0 => by
    ext z
    simp only [mem_image, mem_finsuppAntidiag, zero_nsmul, mem_zero]
    exact ⟨fun ⟨f, ⟨hf0, _⟩, hf⟩ ↦ hf ▸ Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.sum_eq_zero_iff.mp hf0 x hx, zero_smul],
      fun hz ↦ ⟨0, ⟨by simp, by simp⟩, by simp [hz]⟩⟩
  | h + 1 => by
    have ih := image_finsuppAntidiag_sum_eq_nsmul A h
    ext z
    rw [succ_nsmul, mem_add, mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [mem_finsuppAntidiag] at hf
      have hex : ∃ a ∈ A, f a ≠ 0 := by
        by_contra hn
        push Not at hn
        have h0 : A.sum f = 0 := Finset.sum_eq_zero hn
        have h1 := hf.1
        omega
      obtain ⟨a, haA, hfa⟩ := hex
      let g : X →₀ ℕ := Finsupp.update f a (f a - 1)
      have hg_supp : g.support ⊆ A := fun x hx ↦ if hxa : x = a then hxa ▸ haA else
        hf.2 (by simpa [g, Finsupp.mem_support_iff, hxa] using hx)
      have hsf := Finset.add_sum_erase A f haA
      have her1 : ∑ x ∈ A.erase a, g x = ∑ x ∈ A.erase a, f x := Finset.sum_congr rfl fun x hx ↦ by
        simp [g, Finsupp.coe_update, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      have hg_sum : ∑ x ∈ A, g x = h := by
        rw [← Finset.add_sum_erase A g haA, her1]
        simp only [g, Finsupp.coe_update, Function.update_self]
        rw [hf.1] at hsf
        omega
      refine ⟨∑ x ∈ A, g x • x, ih ▸ mem_image_of_mem _
        (mem_finsuppAntidiag.mpr ⟨hg_sum, hg_supp⟩), a, haA, ?_⟩
      have her2 : ∑ x ∈ A.erase a, g x • x = ∑ x ∈ A.erase a, f x • x :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [g, Finsupp.coe_update, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [← Finset.add_sum_erase A (fun x ↦ g x • x) haA,
        ← Finset.add_sum_erase A (fun x ↦ f x • x) haA, her2]
      simp only [g, Finsupp.coe_update, Function.update_self]
      rw [add_right_comm ((f a - 1) • a)]
      congr 1
      conv_lhs => rhs; rw [← one_nsmul a]
      rw [← add_nsmul, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hfa)]
    · rintro ⟨y, hy, a, haA, rfl⟩
      rw [← ih, mem_image] at hy
      obtain ⟨g, hg, rfl⟩ := hy
      rw [mem_finsuppAntidiag] at hg
      let f : X →₀ ℕ := g + Finsupp.single a 1
      have hss : ∑ x ∈ A, (Finsupp.single a 1 : X →₀ ℕ) x = 1 := by
        rw [Finset.sum_eq_single a (fun _ _ hxa ↦ by simp [Ne.symm hxa]) (absurd haA)]
        simp
      have hsn : ∑ x ∈ A, (Finsupp.single a 1 : X →₀ ℕ) x • x = a := by
        rw [Finset.sum_eq_single a (fun _ _ hxa ↦ by simp [Ne.symm hxa]) (absurd haA)]
        simp
      refine ⟨f, mem_finsuppAntidiag.mpr ⟨by simp only [f, FunLike.coe_add, Pi.add_apply,
        Finset.sum_add_distrib, hg.1, hss], fun x hx ↦ (Finset.mem_union.mp
          (Finsupp.support_add hx)).elim (fun h1 ↦ hg.2 h1)
          (fun h2 ↦ (by simpa using Finsupp.support_single_subset h2 : x = a) ▸ haA)⟩,
        by simp only [f, FunLike.coe_add, Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hsn]⟩

/-- Stars-and-bars upper bound `#(h • A) ≤ (#A + h - 1).choose h`. -/
theorem card_nsmul_le_choose_add_sub_one {X : Type*} [AddCommMonoid X] [DecidableEq X]
    (h : ℕ) (A : Finset X) : #(h • A) ≤ (#A + h - 1).choose h := by
  rw [← image_finsuppAntidiag_sum_eq_nsmul A h]
  exact card_image_le.trans_eq (card_finsuppAntidiag_nat_eq_choose h)

/-- Stars-and-bars upper bound `#(h • A) ≤ (h + #A - 1).choose (#A - 1)` for nonempty `A`. -/
theorem card_nsmul_le_choose_card_sub_one {X : Type*} [AddCommMonoid X] [DecidableEq X]
    {A : Finset X} (hA : A.Nonempty) (h : ℕ) : #(h • A) ≤ (h + #A - 1).choose (#A - 1) := by
  have h1 : 1 ≤ #A := Finset.card_pos.mpr hA
  calc #(h • A) ≤ (#A + h - 1).choose h := card_nsmul_le_choose_add_sub_one h A
    _ = (#A + h - 1).choose (#A + h - 1 - h) := (Nat.choose_symm (by omega)).symm
    _ = (h + #A - 1).choose (#A - 1) := by congr 1 <;> omega

/-- Universal upper interval containment for `Finset.nsmulSumsetSizeSet`. -/
theorem sumsetSizeSet_subset_Iic (X : Type*) [AddCommMonoid X] (h k : ℕ) :
    nsmulSumsetSizeSet X h k ⊆ Set.Iic ((k + h - 1).choose h) := by
  classical
  intro t ht
  rw [mem_nsmulSumsetSizeSet_iff] at ht
  obtain ⟨A, rfl, rfl⟩ := ht
  exact card_nsmul_le_choose_add_sub_one h A

/-- Every sumset-size set `Finset.nsmulSumsetSizeSet X h k` is finite. -/
theorem finite_sumsetSizeSet (X : Type*) [AddCommMonoid X] (h k : ℕ) :
    (nsmulSumsetSizeSet X h k).Finite :=
  (Set.finite_Iic ((k + h - 1).choose h)).subset (sumsetSizeSet_subset_Iic X h k)

/-- Universal interval containment in a linearly ordered cancellative additive monoid. -/
theorem sumsetSizeSet_subset_Icc_of_linearOrder (X : Type*) [AddCommMonoid X] [LinearOrder X]
    [IsOrderedCancelAddMonoid X] {h k : ℕ} (hk : 1 ≤ k) :
    nsmulSumsetSizeSet X h k ⊆ Set.Icc (h * k - h + 1) ((k + h - 1).choose h) := by
  intro t ht
  rw [mem_nsmulSumsetSizeSet_iff] at ht
  obtain ⟨A, hA, rfl⟩ := ht
  exact ⟨by have := le_card_nsmul_of_linearOrder (Finset.card_pos.mp (by omega : 0 < #A)) h
            rwa [hA] at this, by have := card_nsmul_le_choose_add_sub_one h A; rwa [hA] at this⟩

end SumsetSizeSet

section Invariance

private lemma card_nsmul_image_of_injective {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    [DecidableEq X] [DecidableEq Y] {f : X →+ Y} (hf : Function.Injective f)
    (h : ℕ) (A : Finset X) : #(h • A.image f) = #(h • A) := by
  rw [← image_nsmul f A h, card_image_of_injective _ hf]

/-- Injective additive monoid homomorphisms induce inclusions of `Finset.nsmulSumsetSizeSet`. -/
theorem sumsetSizeSet_subset_of_injective {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    {f : X →+ Y} (hf : Function.Injective f) (h k : ℕ) :
    nsmulSumsetSizeSet X h k ⊆ nsmulSumsetSizeSet Y h k := by
  classical
  intro t ht
  rw [mem_nsmulSumsetSizeSet_iff] at ht ⊢
  obtain ⟨A, hA, rfl⟩ := ht
  exact ⟨A.image f, (card_image_of_injective A hf).trans hA, card_nsmul_image_of_injective hf h A⟩

/-- Translation of a finite set preserves the cardinality of `h • A`. -/
theorem card_nsmul_vadd_finset {X : Type*} [AddCommGroup X] [DecidableEq X]
    (h : ℕ) (μ : X) (A : Finset X) : #(h • (μ +ᵥ A)) = #(h • A) := by
  have h_eq : h • (μ +ᵥ A) = (h • μ) +ᵥ (h • A) := by
    induction h with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, ih, succ_nsmul, succ_nsmul, vadd_add_assoc, add_vadd_comm, vadd_vadd]
  rw [h_eq, card_vadd_finset]

/-- Affine transformation `x ↦ lam * x + μ` (`lam ≠ 0`) on `ℝ` preserves `#A` and `#(h • A)`. -/
theorem card_nsmul_affine_real (h : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (μ : ℝ) (A : Finset ℝ) :
    #(A.image fun x ↦ lam * x + μ) = #A ∧ #(h • (A.image fun x ↦ lam * x + μ)) = #(h • A) := by
  have hinj : Function.Injective (fun x : ℝ ↦ lam * x + μ) := fun x y hxy ↦
    mul_left_cancel₀ hlam (add_right_cancel hxy)
  have heq : A.image (fun x ↦ lam * x + μ) = μ +ᵥ A.image (DistribSMul.toAddMonoidHom ℝ lam) := by
    ext y
    simp only [mem_image, mem_vadd_finset, DistribSMul.toAddMonoidHom_apply, smul_eq_mul,
      vadd_eq_add]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨lam * a, ⟨a, ha, rfl⟩, add_comm μ (lam * a)⟩
    · rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, add_comm (lam * a) μ⟩
  refine ⟨card_image_of_injective A hinj, ?_⟩
  rw [heq, card_nsmul_vadd_finset,
    card_nsmul_image_of_injective (f := DistribSMul.toAddMonoidHom ℝ lam)
      (mul_right_injective₀ hlam)]

private lemma card_nsmul_eq_of_eq_image {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    [DecidableEq X] [DecidableEq Y] {f : X →+ Y} (hf : Function.Injective f) {A' : Finset Y}
    {B : Finset X} (himg : B.image f = A') (h : ℕ) : #B = #A' ∧ #(h • B) = #(h • A') :=
  ⟨by rw [← himg, card_image_of_injective B hf], by rw [← himg, card_nsmul_image_of_injective hf]⟩

/-- Equality `Finset.nsmulSumsetSizeSet ℕ h k = Finset.nsmulSumsetSizeSet ℤ h k`. -/
theorem sumsetSizeSet_nat_eq_int (h k : ℕ) :
    nsmulSumsetSizeSet ℕ h k = nsmulSumsetSizeSet ℤ h k := by
  apply Set.Subset.antisymm (sumsetSizeSet_subset_of_injective (f := Nat.castAddMonoidHom ℤ)
    (fun _ _ h ↦ Int.ofNat.inj h) h k)
  intro t ht
  rw [mem_nsmulSumsetSizeSet_iff] at ht ⊢
  obtain ⟨A, hA, rfl⟩ := ht
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨∅, hA, by cases h <;> simp⟩
  · let m : ℤ := A.min' hAne
    let A' : Finset ℤ := (-m) +ᵥ A
    have hnn : ∀ x ∈ A', 0 ≤ x := fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hx
      have := A.min'_le a ha
      dsimp [m]
      omega
    let B : Finset ℕ := A'.image Int.toNat
    have himg : B.image (Nat.castAddMonoidHom ℤ) = A' := by
      ext x
      simp only [B, mem_image, Nat.coe_castAddMonoidHom]
      constructor
      · rintro ⟨n, ⟨y, hy, rfl⟩, rfl⟩; simpa [Int.toNat_of_nonneg (hnn y hy)] using hy
      · exact fun hx ↦ ⟨x.toNat, ⟨x, hx, rfl⟩, Int.toNat_of_nonneg (hnn x hx)⟩
    obtain ⟨hc, hs⟩ := card_nsmul_eq_of_eq_image (f := Nat.castAddMonoidHom ℤ)
      (fun _ _ h ↦ Int.ofNat.inj h) himg h
    exact ⟨B, hc.trans ((card_vadd_finset (-m) A).trans hA),
      hs.trans (card_nsmul_vadd_finset h (-m) A)⟩

private lemma rat_mul_denom_eq_int {q : ℚ} {D : ℕ} (hdvd : (q.den : ℤ) ∣ (D : ℤ)) :
    ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q := by
  obtain ⟨c, hc⟩ := hdvd
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hcQ : (D : ℚ) = (q.den : ℚ) * (c : ℚ) := by exact_mod_cast hc
  refine ⟨q.num * c, ?_⟩
  calc ((q.num * c : ℤ) : ℚ) = (q.num : ℚ) * (c : ℚ) := by push_cast; rfl
    _ = ((q.num : ℚ) / (q.den : ℚ) * (q.den : ℚ)) * (c : ℚ) := by rw [div_mul_cancel₀ _ hden]
    _ = q * ((q.den : ℚ) * (c : ℚ)) := by rw [Rat.num_div_den, mul_assoc]
    _ = (D : ℚ) * q := by rw [← hcQ, mul_comm]

/-- Equality `Finset.nsmulSumsetSizeSet ℤ h k = Finset.nsmulSumsetSizeSet ℚ h k`. -/
theorem sumsetSizeSet_int_eq_rat (h k : ℕ) :
    nsmulSumsetSizeSet ℤ h k = nsmulSumsetSizeSet ℚ h k := by
  let castZ : ℤ →+ ℚ := (Int.castRingHom ℚ).toAddMonoidHom
  apply Set.Subset.antisymm (sumsetSizeSet_subset_of_injective (f := castZ) Int.cast_injective h k)
  intro t ht
  rw [mem_nsmulSumsetSizeSet_iff] at ht ⊢
  obtain ⟨A, hA, rfl⟩ := ht
  let D : ℕ := ∏ a ∈ A, a.den
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun a _ ↦ a.den_pos).ne'
  let mulD : ℚ →+ ℚ := AddMonoidHom.mulLeft (D : ℚ)
  have hmulD_inj : Function.Injective mulD := mul_right_injective₀ hD_ne
  let A' : Finset ℚ := A.image mulD
  have hA'_int : ∀ q ∈ A', ∃ z : ℤ, (z : ℚ) = q := fun q hq ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
    exact rat_mul_denom_eq_int (mod_cast Finset.dvd_prod_of_mem (fun x : ℚ ↦ x.den) ha)
  let B : Finset ℤ := A'.image Rat.num
  have himg : B.image castZ = A' := by
    ext q
    simp only [B, mem_image, castZ, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, Int.coe_castRingHom]
    constructor
    · rintro ⟨z, ⟨q', hq', rfl⟩, rfl⟩; obtain ⟨w, hw⟩ := hA'_int q' hq'; simpa [← hw] using hq'
    · exact fun hq ↦ by obtain ⟨z, rfl⟩ := hA'_int q hq; exact ⟨z, ⟨_, hq, by simp⟩, rfl⟩
  obtain ⟨hc, hs⟩ := card_nsmul_eq_of_eq_image (f := castZ) Int.cast_injective himg h
  exact ⟨B, hc.trans ((card_image_of_injective A hmulD_inj).trans hA),
    hs.trans (card_nsmul_image_of_injective hmulD_inj h A)⟩

/-- Inclusion `Finset.nsmulSumsetSizeSet ℤ h k ⊆ Finset.nsmulSumsetSizeSet ℝ h k`. -/
theorem sumsetSizeSet_int_subset_real (h k : ℕ) :
    nsmulSumsetSizeSet ℤ h k ⊆ nsmulSumsetSizeSet ℝ h k :=
  sumsetSizeSet_subset_of_injective (f := (Int.castRingHom ℝ).toAddMonoidHom) Int.cast_injective h k

/-- Equality `Finset.nsmulSumsetSizeSet (Fin n → ℕ) h k =
Finset.nsmulSumsetSizeSet (Fin n → ℤ) h k`. -/
theorem sumsetSizeSet_pi_nat_eq_int (n h k : ℕ) :
    nsmulSumsetSizeSet (Fin n → ℕ) h k = nsmulSumsetSizeSet (Fin n → ℤ) h k := by
  let castHom : (Fin n → ℕ) →+ (Fin n → ℤ) := (Nat.castAddMonoidHom ℤ).compLeft (Fin n)
  have hcast_inj : Function.Injective castHom := fun _ _ huv ↦ funext fun i ↦
    Nat.cast_injective (congr_fun huv i)
  apply Set.Subset.antisymm (sumsetSizeSet_subset_of_injective hcast_inj h k)
  intro t ht
  rw [mem_nsmulSumsetSizeSet_iff] at ht ⊢
  obtain ⟨A, hA, rfl⟩ := ht
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨∅, hA, by cases h <;> simp⟩
  · let m : Fin n → ℤ := fun i ↦ (A.image fun v ↦ v i).min' (hAne.image _)
    let A' : Finset (Fin n → ℤ) := (-m) +ᵥ A
    have hnn : ∀ v ∈ A', ∀ i, 0 ≤ v i := fun v hv i ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hv
      have hle := Finset.min'_le _ (a i) (mem_image_of_mem (fun w : Fin n → ℤ ↦ w i) ha)
      change 0 ≤ (-m + a) i
      simp only [m, Pi.add_apply, Pi.neg_apply] at hle ⊢
      omega
    let B : Finset (Fin n → ℕ) := A'.image fun v i ↦ (v i).toNat
    have himg : B.image castHom = A' := by
      ext v
      simp only [B, mem_image]
      constructor
      · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; convert hy using 1; ext i
        simpa [castHom] using Int.toNat_of_nonneg (hnn y hy i)
      · exact fun hv ↦ ⟨fun i ↦ (v i).toNat, ⟨v, hv, rfl⟩,
          funext fun i ↦ by simpa [castHom] using Int.toNat_of_nonneg (hnn v hv i)⟩
    obtain ⟨hc, hs⟩ := card_nsmul_eq_of_eq_image hcast_inj himg h
    exact ⟨B, hc.trans ((card_vadd_finset (-m) A).trans hA),
      hs.trans (card_nsmul_vadd_finset h (-m) A)⟩

/-- Equality `Finset.nsmulSumsetSizeSet (Fin n → ℤ) h k =
Finset.nsmulSumsetSizeSet (Fin n → ℚ) h k`. -/
theorem sumsetSizeSet_pi_int_eq_rat (n h k : ℕ) :
    nsmulSumsetSizeSet (Fin n → ℤ) h k = nsmulSumsetSizeSet (Fin n → ℚ) h k := by
  let castHom : (Fin n → ℤ) →+ (Fin n → ℚ) := (Int.castRingHom ℚ).toAddMonoidHom.compLeft (Fin n)
  have hcast_inj : Function.Injective castHom := fun _ _ huv ↦ funext fun i ↦
    Int.cast_injective (congr_fun huv i)
  apply Set.Subset.antisymm (sumsetSizeSet_subset_of_injective hcast_inj h k)
  intro t ht
  rw [mem_nsmulSumsetSizeSet_iff] at ht ⊢
  obtain ⟨A, hA, rfl⟩ := ht
  let D : ℕ := ∏ v ∈ A, ∏ i : Fin n, (v i).den
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.prod_pos fun v _ ↦ Finset.prod_pos fun i _ ↦ (v i).den_pos).ne'
  let mulD : (Fin n → ℚ) →+ (Fin n → ℚ) :=
    { toFun := fun v i ↦ (D : ℚ) * v i
      map_zero' := by ext; simp
      map_add' := fun u v ↦ by ext i; simp [mul_add] }
  have hmulD_inj : Function.Injective mulD := fun _ _ huv ↦ funext fun i ↦
    mul_left_cancel₀ hD_ne (congr_fun huv i)
  let A' : Finset (Fin n → ℚ) := A.image mulD
  have hA'_int : ∀ v ∈ A', ∀ i : Fin n, ∃ z : ℤ, (z : ℚ) = v i := fun v hv i ↦ by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    exact rat_mul_denom_eq_int (mod_cast (Finset.dvd_prod_of_mem (fun j : Fin n ↦ (w j).den)
      (mem_univ i)).trans (Finset.dvd_prod_of_mem _ hw))
  let B : Finset (Fin n → ℤ) := A'.image fun v i ↦ (v i).num
  have himg : B.image castHom = A' := by
    ext v
    simp only [B, mem_image]
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; convert hy using 1; ext i
      obtain ⟨z, hz⟩ := hA'_int y hy i; simp [castHom, ← hz]
    · exact fun hv ↦ ⟨fun i ↦ (v i).num, ⟨v, hv, rfl⟩, funext fun i ↦ by
        obtain ⟨z, hz⟩ := hA'_int v hv i; simp [castHom, ← hz]⟩
  obtain ⟨hc, hs⟩ := card_nsmul_eq_of_eq_image hcast_inj himg h
  exact ⟨B, hc.trans ((card_image_of_injective A hmulD_inj).trans hA),
    hs.trans (card_nsmul_image_of_injective hmulD_inj h A)⟩

/-- Inclusion `Finset.nsmulSumsetSizeSet (Fin n → ℤ) h k ⊆
Finset.nsmulSumsetSizeSet (Fin n → ℝ) h k`. -/
theorem sumsetSizeSet_pi_int_subset_real (n h k : ℕ) :
    nsmulSumsetSizeSet (Fin n → ℤ) h k ⊆ nsmulSumsetSizeSet (Fin n → ℝ) h k :=
  sumsetSizeSet_subset_of_injective
    (f := (Int.castRingHom ℝ).toAddMonoidHom.compLeft (Fin n))
    (fun _ _ huv ↦ funext fun i ↦ Int.cast_injective (congr_fun huv i)) h k

end Invariance

end Finset
