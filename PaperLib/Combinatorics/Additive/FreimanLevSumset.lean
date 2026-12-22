module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import PaperLib.Combinatorics.Additive.Kneser
import PaperLib.Combinatorics.Additive.NathansonSarkozy
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Freiman's `(3n - 3)`-Theorem, Lev's Sumset Theorems, and Dixmier's Frobenius Bound

This module develops structural growth and interval-representation bounds for iterated sumsets
`h • A` of a normalized finite set of integers `A : Finset ℤ` satisfying `3 ≤ #A`, `A.min' hA = 0`,
and `A.gcd id = 1`, together with Dixmier's upper bound on the Frobenius number of the generated
numerical semigroup. Setting `l := A.max' hA` and writing `l - 1 = k * (#A - 2) + r` with
`k, r : ℕ` and `r ≤ #A - 3` (which forces `1 ≤ k`), we formalize:

1. Reflection invariance of `A.image (l - ·)` and `m • (A.image (l - ·))`.
2. Lev's one-step growth bound (1996, Theorem 1)
   `#((h - 1) • A) + min l.toNat (h * (#A - 2) + 1) ≤ #(h • A)`, Freiman's `(3n - 3)`-theorem
   (1962), and telescoped bounds at and above the critical order `k`.
3. Lev's optimal representation theorems (1997, Theorems 1 and 3(ii)): centered intervals in `m • A`
   for `m ≥ 2 * k` and consecutive-integer blocks of length `(m - k) * l + k * (#A - 1 - r) + 1`
   for `m ≥ 3 * k`.
4. Dixmier's Frobenius number bound (1990, Theorem 3):
   `(AddSubmonoid.closure ((A.image Int.toNat : Finset ℕ) : Set ℕ)).numericalFrobenius ≤
    (k : ℤ) * (l - #A + r + 1) - 1`.
5. Simultaneous tightness witness on `A = {0, 3, 6, 8, 9}` (`#A = 5`, `l = 9`, `k = 2`, `r = 2`).

## Main declarations

* `Finset.min'_image_sub_left`, `Finset.max'_image_sub_left`, `Finset.gcd_image_sub_left`,
  `Finset.nsmul_image_sub_left`: reflection invariance of normalized finsets and iterated sumsets.
* `Finset.card_nsmul_sub_card_pred_nsmul_ge`: Lev's one-step sumset growth bound.
* `Finset.freiman_three_n_sub_three`: Freiman's `(3n - 3)`-theorem.
* `Finset.two_mul_card_nsmul_k_ge`, `Finset.card_nsmul_ge_of_ge_k`: telescoped Lev bounds.
* `Finset.Icc_subset_nsmul_of_two_mul_le`: Lev's interval representation theorem (`m ≥ 2 * k`).
* `Finset.exists_Icc_subset_nsmul_of_three_mul_le`: Lev's consecutive block theorem (`m ≥ 3 * k`).
* `Finset.mem_closure_of_dixmier_le`, `Finset.isNumericalSemigroup_closure_toNat`,
  `Finset.numericalFrobenius_le_dixmier`: Dixmier's Frobenius number bound.
* `Finset.exists_freiman_lev_dixmier_sharp_witness`: simultaneous tightness witness.

## References

* Vsevolod F. Lev, *The structure of higher sumsets*, arXiv:2110.03554 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Finset

/-! ### Basic helpers for normalized integer finsets -/

section Basic

private lemma subset_Icc_of_min'_eq_zero {A : Finset ℤ} (hA : A.Nonempty) (hmin : A.min' hA = 0) :
    A ⊆ Icc 0 (A.max' hA) := fun a ha ↦ mem_Icc.mpr ⟨hmin ▸ min'_le A a ha, le_max' A a ha⟩

private lemma card_sub_one_le_max' {A : Finset ℤ} (hA : A.Nonempty) (hmin : A.min' hA = 0) :
    (#A : ℤ) - 1 ≤ A.max' hA := by
  have hsub := subset_Icc_of_min'_eq_zero hA hmin
  have h0_le : (0 : ℤ) ≤ A.max' hA := (mem_Icc.mp (hsub (hmin ▸ min'_mem A hA))).2
  have hle := card_le_card hsub; rw [Int.card_Icc] at hle; omega

private lemma one_le_k_of_max'_sub_one_eq {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) {k r : ℕ}
    (hl : A.max' hA - 1 = (k : ℤ) * (#A - 2) + r) (hr : r ≤ #A - 3) :
    1 ≤ k ∧ (A.max' hA).toNat = k * (#A - 2) + r + 1 := by
  have hmax := card_sub_one_le_max' hA hmin
  have hmul : (k : ℤ) * ((#A : ℤ) - 2) = ((k * (#A - 2) : ℕ) : ℤ) := by
    rw [← (by omega : ((#A - 2 : ℕ) : ℤ) = (#A : ℤ) - 2)]; push_cast; rfl
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk; simp only [Nat.cast_zero, zero_mul, zero_add] at hl; omega
  rw [hmul] at hl; exact ⟨hk_pos, by omega⟩

private lemma nsmul_subset_Icc {A : Finset ℤ} {l : ℤ} (hsub : A ⊆ Icc 0 l) (m : ℕ) :
    m • A ⊆ Icc 0 ((m : ℤ) * l) := by
  induction m with
  | zero =>
    rw [zero_nsmul, Nat.cast_zero, zero_mul]
    exact fun x hx ↦ (mem_zero.mp hx) ▸ mem_Icc.mpr ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy, a, ha, rfl⟩ := mem_add.mp (succ_nsmul A n ▸ hx)
    have hy' := mem_Icc.mp (ih hy); have ha' := mem_Icc.mp (hsub ha)
    refine mem_Icc.mpr ⟨by omega, ?_⟩; push_cast; linarith

private lemma nsmul_subset_nsmul_of_le {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) : m₁ • A ⊆ m₂ • A := by
  induction hm with
  | refl => exact Subset.rfl
  | @step n _ ih =>
    exact fun x hx ↦ (succ_nsmul A n).symm ▸ mem_add.mpr ⟨x, ih hx, 0, h0, add_zero x⟩

private lemma nsmul_image_addMonoidHom {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (A : Finset G) (m : ℕ) :
    m • (A.image f) = (m • A).image f := by
  induction m with
  | zero => rw [zero_nsmul, zero_nsmul]; ext x; simp [mem_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, ih, ← image_add f]

private lemma card_add_ge_int {X Y : Finset ℤ} (hX : X.Nonempty) (hY : Y.Nonempty) :
    #X + #Y ≤ #(X + Y) + 1 := by
  set y₀ := Y.min' hY; set x₁ := X.max' hX
  have hy₀ : y₀ ∈ Y := min'_mem Y hY; have hx₁ : x₁ ∈ X := max'_mem X hX
  have hS₁ : X.image (· + y₀) ⊆ X + Y := fun _ hz ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz; exact add_mem_add hx hy₀
  have hS₂ : (Y.erase y₀).image (x₁ + ·) ⊆ X + Y := fun _ hz ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; exact add_mem_add hx₁ (mem_of_mem_erase hy)
  have hdisj : Disjoint (X.image (· + y₀)) ((Y.erase y₀).image (x₁ + ·)) :=
    disjoint_left.mpr fun _ hz₁ hz₂ ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz₁; obtain ⟨y, hy, hxy⟩ := mem_image.mp hz₂
      have := le_max' X x hx
      have : y₀ < y := lt_of_le_of_ne (min'_le Y y (mem_of_mem_erase hy)) (ne_of_mem_erase hy).symm
      omega
  have hle := card_le_card (union_subset hS₁ hS₂)
  rw [card_union_of_disjoint hdisj, card_image_of_injective X (add_left_injective y₀),
    card_image_of_injective _ (add_right_injective x₁), card_erase_of_mem hy₀] at hle
  have := hY.card_pos; omega

end Basic

/-! ### Reflection of normalized integer finsets -/

section Reflection

/-- Reflecting a nonempty finite set `A : Finset ℤ` across `l := A.max' hA` via `a ↦ l - a`
produces a finite set with minimum `0`. -/
theorem min'_image_sub_left {A : Finset ℤ} (hA : A.Nonempty) :
    (A.image (A.max' hA - ·)).min' (hA.image _) = 0 :=
  le_antisymm (min'_le _ 0 (mem_image.mpr ⟨A.max' hA, max'_mem A hA, sub_self _⟩))
    (le_min' _ _ _ fun _ hy ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy; have := le_max' A a ha; omega)

/-- Reflecting a normalized finite set `A : Finset ℤ` across `l := A.max' hA` via `a ↦ l - a`
preserves the maximum `A.max' hA`. -/
theorem max'_image_sub_left {A : Finset ℤ} (hA : A.Nonempty) (hmin : A.min' hA = 0) :
    (A.image (A.max' hA - ·)).max' (hA.image _) = A.max' hA :=
  le_antisymm
    (max'_le _ _ _ fun _ hy ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy; have : 0 ≤ a := hmin ▸ min'_le A a ha; omega)
    (le_max' _ (A.max' hA) (mem_image.mpr ⟨0, hmin ▸ min'_mem A hA, sub_zero _⟩))

/-- Reflecting a normalized finite set `A : Finset ℤ` across `A.max' hA` preserves coprimality
`A.gcd id = 1`. -/
theorem gcd_image_sub_left {A : Finset ℤ} (hA : A.Nonempty) (hmin : A.min' hA = 0)
    (hgcd : A.gcd id = 1) :
    (A.image (A.max' hA - ·)).gcd id = 1 := by
  set g := (A.image (A.max' hA - ·)).gcd id
  have hg_nn : 0 ≤ g := Int.nonneg_of_normalize_eq_self normalize_gcd
  have hg_l : g ∣ A.max' hA := gcd_dvd (mem_image.mpr ⟨0, hmin ▸ min'_mem A hA, sub_zero _⟩)
  have hg_one : g ∣ (1 : ℤ) := hgcd ▸ dvd_gcd fun a ha ↦
    (by ring : a = A.max' hA - (A.max' hA - a)) ▸
      dvd_sub hg_l (gcd_dvd (mem_image_of_mem (A.max' hA - ·) ha))
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hg_one) with h1 | hm1
  · exact h1
  · omega

/-- Iterated sumsets commute with reflection across `l`:
`m • (A.image (l - ·)) = (m • A).image ((m : ℤ) * l - ·)`. -/
theorem nsmul_image_sub_left (l : ℤ) (A : Finset ℤ) (m : ℕ) :
    m • (A.image (l - ·)) = (m • A).image ((m : ℤ) * l - ·) := by
  induction m with
  | zero => rw [zero_nsmul, zero_nsmul, Nat.cast_zero, zero_mul]; ext x; simp [mem_zero]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, ih]; ext z; simp only [mem_add, mem_image]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, _, ⟨a, ha, rfl⟩, h⟩ ↦
        ⟨y + a, ⟨y, hy, a, ha, rfl⟩, by rw [← h]; push_cast; ring⟩,
      fun ⟨_, ⟨y, hy, a, ha, rfl⟩, h⟩ ↦
        ⟨(n : ℤ) * l - y, ⟨y, hy, rfl⟩, l - a, ⟨a, ha, rfl⟩, by rw [← h]; push_cast; ring⟩⟩

end Reflection

/-! ### Lev's one-step growth bound and Freiman's `(3n - 3)`-theorem -/

section LevGrowth

private lemma card_image_zmod_int {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) :
    #(A.image (Int.cast : ℤ → ZMod (A.max' hA).toNat)) = #A - 1 := by
  set l := (A.max' hA).toNat
  have hmax := card_sub_one_le_max' hA hmin
  have hl_eq : (l : ℤ) = A.max' hA := by omega
  have h0_mem : (0 : ℤ) ∈ A := hmin ▸ min'_mem A hA
  have hl_mem : (l : ℤ) ∈ A := hl_eq ▸ max'_mem A hA
  have himg : A.image (Int.cast : ℤ → ZMod l) =
      (A.erase (l : ℤ)).image (Int.cast : ℤ → ZMod l) := by
    ext x; simp only [mem_image, mem_erase]
    refine ⟨fun ⟨a, ha, h⟩ ↦ ?_, fun ⟨a, ⟨_, ha⟩, h⟩ ↦ ⟨a, ha, h⟩⟩
    by_cases hal : a = (l : ℤ)
    · subst hal; exact ⟨0, ⟨by omega, h0_mem⟩, by simpa using h⟩
    · exact ⟨a, ⟨hal, ha⟩, h⟩
  rw [himg, card_image_of_injOn, card_erase_of_mem hl_mem]
  intro a ha b hb hab
  rw [mem_coe, mem_erase] at ha hb
  have ha_bnd := mem_Icc.mp (subset_Icc_of_min'_eq_zero hA hmin ha.2)
  have hb_bnd := mem_Icc.mp (subset_Icc_of_min'_eq_zero hA hmin hb.2)
  have hab_z : ((a.toNat : ℤ) : ZMod l) = ((b.toNat : ℤ) : ZMod l) := by
    rw [(by omega : (a.toNat : ℤ) = a), (by omega : (b.toNat : ℤ) = b)]; exact hab
  rw [Int.cast_natCast, Int.cast_natCast] at hab_z
  have hmod := (ZMod.natCast_eq_natCast_iff' a.toNat b.toNat l).mp hab_z
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < l),
    Nat.mod_eq_of_lt (by omega : b.toNat < l)] at hmod
  omega

private lemma card_fiber_pred_add_one_le {A : Finset ℤ} {l h : ℕ} (hl : 0 < l) (hh : 1 ≤ h)
    (h0 : (0 : ℤ) ∈ A) (hl_mem : (l : ℤ) ∈ A)
    {z : ZMod l} (hz : z ∈ h • A.image (Int.cast : ℤ → ZMod l)) :
    #(((h - 1) • A).filter fun y : ℤ ↦ (y : ZMod l) = z) + 1 ≤
      #((h • A).filter fun y : ℤ ↦ (y : ZMod l) = z) := by
  set F₁ := ((h - 1) • A).filter fun y : ℤ ↦ (y : ZMod l) = z
  set F₂ := (h • A).filter fun y : ℤ ↦ (y : ZMod l) = z
  have hsub : F₁ ⊆ F₂ := fun _ hy ↦ by
    obtain ⟨hy1, hyz⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨nsmul_subset_nsmul_of_le h0 (Nat.sub_le h 1) hy1, hyz⟩
  by_cases hne : F₁.Nonempty
  · set y₀ := F₁.max' hne
    obtain ⟨hy₀_mem, hy₀_z⟩ := mem_filter.mp (max'_mem F₁ hne)
    have hsucc : (h - 1) • A + A = h • A := by rw [← succ_nsmul, Nat.sub_add_cancel hh]
    have hyl_F₂ : y₀ + (l : ℤ) ∈ F₂ := mem_filter.mpr ⟨hsucc ▸ add_mem_add hy₀_mem hl_mem,
      by rw [Int.cast_add, hy₀_z, Int.cast_natCast, ZMod.natCast_self, add_zero]⟩
    have hyl_not : y₀ + (l : ℤ) ∉ F₁ := fun hmem ↦ by have := le_max' F₁ _ hmem; omega
    calc #F₁ + 1 = #(insert (y₀ + (l : ℤ)) F₁) := (card_insert_of_notMem hyl_not).symm
      _ ≤ #F₂ := card_le_card (insert_subset_iff.mpr ⟨hyl_F₂, hsub⟩)
  · rw [not_nonempty_iff_eq_empty] at hne; rw [hne, card_empty, zero_add]
    have hcast : h • A.image (Int.cast : ℤ → ZMod l) = (h • A).image (Int.cast : ℤ → ZMod l) :=
      nsmul_image_addMonoidHom (Int.castAddHom (ZMod l)) A h
    obtain ⟨y, hy, hyz⟩ := mem_image.mp (hcast ▸ hz)
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hyz⟩⟩

private lemma card_nsmul_ge_pred_add_zmod {A : Finset ℤ} {l h : ℕ} (hl : 0 < l) (hh : 1 ≤ h)
    (h0 : (0 : ℤ) ∈ A) (hl_mem : (l : ℤ) ∈ A) :
    #((h - 1) • A) + #(h • A.image (Int.cast : ℤ → ZMod l)) ≤ #(h • A) := by
  set Abar := A.image (Int.cast : ℤ → ZMod l)
  have hcast_h : h • Abar = (h • A).image (Int.cast : ℤ → ZMod l) :=
    nsmul_image_addMonoidHom (Int.castAddHom (ZMod l)) A h
  rw [card_eq_sum_card_fiberwise (f := fun y : ℤ ↦ (y : ZMod l)) (t := h • Abar)
    (fun _ hy ↦ hcast_h ▸ mem_image_of_mem _ hy),
    card_eq_sum_card_fiberwise (f := fun y : ℤ ↦ (y : ZMod l)) (t := h • Abar)
    (fun _ hy ↦ hcast_h ▸ mem_image_of_mem _ (nsmul_subset_nsmul_of_le h0 (Nat.sub_le h 1) hy))]
  calc (∑ z ∈ h • Abar, #(((h - 1) • A).filter fun y : ℤ ↦ (y : ZMod l) = z)) + #(h • Abar)
      = ∑ z ∈ h • Abar, (#(((h - 1) • A).filter fun y : ℤ ↦ (y : ZMod l) = z) + 1) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ z ∈ h • Abar, #((h • A).filter fun y : ℤ ↦ (y : ZMod l) = z) :=
        sum_le_sum fun _ hz ↦ card_fiber_pred_add_one_le hl hh h0 hl_mem hz

private lemma card_ker_castHom {l d t : ℕ} [NeZero l] [NeZero d] (hdt : d * t = l) (hd : d ∣ l) :
    #(univ.filter fun x : ZMod l ↦ ZMod.castHom hd (ZMod d) x = 0) = t := by
  have hd_pos : 0 < d := NeZero.pos d
  have hker : (univ.filter fun x : ZMod l ↦ ZMod.castHom hd (ZMod d) x = 0) =
      (range t).image fun k : ℕ ↦ ((k * d : ℕ) : ZMod l) := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    refine ⟨fun hx ↦ ?_, fun ⟨k, _, h⟩ ↦
      h ▸ by rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]⟩
    have h1 : ZMod.castHom hd (ZMod d) (x.val : ZMod l) = 0 := by rwa [ZMod.natCast_zmod_val]
    have hdvd : d ∣ x.val :=
      (ZMod.natCast_eq_zero_iff x.val d).mp (by simpa only [map_natCast] using h1)
    have hx_lt : x.val < l := x.val_lt
    exact ⟨x.val / d, by have := Nat.mul_div_cancel' hdvd; nlinarith,
      by rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]⟩
  rw [hker, card_image_of_injOn, card_range]
  intro k₁ hk₁ k₂ hk₂ hEq
  rw [mem_coe, mem_range] at hk₁ hk₂
  have hmod := (ZMod.natCast_eq_natCast_iff' (k₁ * d) (k₂ * d) l).mp hEq
  rw [Nat.mod_eq_of_lt (by nlinarith : k₁ * d < l),
    Nat.mod_eq_of_lt (by nlinarith : k₂ * d < l)] at hmod
  exact Nat.eq_of_mul_eq_mul_right hd_pos hmod

private lemma addStabilizer_eq_ker_castHom {l d t : ℕ} [NeZero l] [NeZero d]
    (hdt : d * t = l) (hd : d ∣ l) {S : Finset (ZMod l)} (hS : S.Nonempty)
    (ht : #S.addStabilizer = t) :
    ∀ x : ZMod l, x ∈ S.addStabilizer ↔ ZMod.castHom hd (ZMod d) x = 0 := by
  set K := univ.filter fun x : ZMod l ↦ ZMod.castHom hd (ZMod d) x = 0
  have ht_pos : 0 < t := ht ▸ card_addStabilizer_pos hS
  have hsub : S.addStabilizer ⊆ K := fun x hx ↦ mem_filter.mpr ⟨mem_univ x, by
    have hx_stab := (mem_addStabilizer_iff_mem_stabilizer hS).mp hx
    have hcard_stab : Nat.card (AddAction.stabilizer (ZMod l) S) = t := by
      rw [← card_addStabilizer_eq_natCard hS, ht]
    have hnsmul : t • x = 0 := congrArg Subtype.val
      (hcard_stab ▸ card_nsmul_eq_zero' (x := (⟨x, hx_stab⟩ : AddAction.stabilizer (ZMod l) S)))
    have hcast_zero : ((t * x.val : ℕ) : ZMod l) = 0 := by
      rw [Nat.cast_mul, ← nsmul_eq_mul, ZMod.natCast_zmod_val, hnsmul]
    have hd_dvd : d ∣ x.val := (Nat.mul_dvd_mul_iff_left ht_pos).mp
      (by rw [mul_comm t d, hdt]; exact (ZMod.natCast_eq_zero_iff (t * x.val) l).mp hcast_zero)
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hd_dvd⟩
  have hEq : S.addStabilizer = K :=
    eq_of_subset_of_card_le hsub (by rw [card_ker_castHom hdt hd, ht])
  intro x; rw [hEq, mem_filter]; exact ⟨And.right, fun h ↦ ⟨mem_univ x, h⟩⟩

private lemma saturated_props_of_add_ker {l d t : ℕ} [NeZero l] [NeZero d]
    (hdt : d * t = l) (hd : d ∣ l) {H U : Finset (ZMod l)}
    (hH_ker : ∀ x : ZMod l, x ∈ H ↔ ZMod.castHom hd (ZMod d) x = 0) (hUH : U + H = U) :
    (∀ z : ZMod l, z ∈ U ↔ ZMod.castHom hd (ZMod d) z ∈ U.image (ZMod.castHom hd (ZMod d))) ∧
    (∀ x ∈ U.image (ZMod.castHom hd (ZMod d)),
      #(U.filter fun z ↦ ZMod.castHom hd (ZMod d) z = x) = t) ∧
    #U = #(U.image (ZMod.castHom hd (ZMod d))) * t := by
  set π := ZMod.castHom hd (ZMod d)
  have hsat : ∀ z : ZMod l, z ∈ U ↔ π z ∈ U.image π := fun z ↦
    ⟨mem_image_of_mem π, fun hz ↦ by
      obtain ⟨z', hz', hzz'⟩ := mem_image.mp hz
      have hmem : z' + (z - z') ∈ U + H :=
        add_mem_add hz' ((hH_ker _).mpr (by rw [map_sub, hzz', sub_self]))
      rwa [add_sub_cancel, hUH] at hmem⟩
  have hfib : ∀ x ∈ U.image π, #(U.filter fun z ↦ π z = x) = t := fun x hx ↦ by
    set z₀ : ZMod l := (x.val : ZMod l)
    have hz₀ : π z₀ = x := by simp only [π, z₀, map_natCast, ZMod.natCast_zmod_val]
    have hEq : U.filter (fun z ↦ π z = x) = z₀ +ᵥ (univ.filter fun z : ZMod l ↦ π z = 0) := by
      ext z; simp only [mem_filter, mem_univ, true_and, mem_vadd_finset, vadd_eq_add]
      exact ⟨fun ⟨_, hzx⟩ ↦ ⟨z - z₀, by rw [map_sub, hzx, hz₀, sub_self], add_sub_cancel z₀ z⟩,
        fun ⟨w, hw, h⟩ ↦ by
          have hzx : π z = x := by rw [← h, map_add, hz₀, hw, add_zero]
          exact ⟨(hsat z).mpr (hzx ▸ hx), hzx⟩⟩
    rw [hEq, card_vadd_finset, card_ker_castHom hdt hd]
  refine ⟨hsat, hfib, ?_⟩
  rw [card_eq_sum_card_fiberwise (f := π) (t := U.image π) (fun _ hz ↦ mem_image_of_mem π hz),
    sum_congr rfl hfib, sum_const, smul_eq_mul]

private lemma card_fiber_nsmul_mod_d_ge {A : Finset ℤ} {d m_lb : ℕ} (hmlb : 1 ≤ m_lb)
    (hfib : ∀ w ∈ A.image (Int.cast : ℤ → ZMod d),
      m_lb ≤ #(A.filter fun a : ℤ ↦ (a : ZMod d) = w))
    {m : ℕ} (hm : 1 ≤ m) {x : ZMod d} (hx : x ∈ m • A.image (Int.cast : ℤ → ZMod d)) :
    m * m_lb ≤ #((m • A).filter fun y : ℤ ↦ (y : ZMod d) = x) + (m - 1) := by
  induction m, hm using Nat.le_induction generalizing x with
  | base => simp only [one_nsmul, one_mul, Nat.sub_self, add_zero] at hx ⊢; exact hfib x hx
  | succ n hn ih =>
    rw [succ_nsmul, mem_add] at hx; obtain ⟨x₁, hx₁, w, hw, rfl⟩ := hx
    set X := (n • A).filter fun y : ℤ ↦ (y : ZMod d) = x₁
    set Y := A.filter fun a : ℤ ↦ (a : ZMod d) = w
    have hX_lb : n * m_lb ≤ #X + (n - 1) := ih hx₁
    have hY_lb : m_lb ≤ #Y := hfib w hw
    have hX_ne : X.Nonempty := card_pos.mp (by have := Nat.le_mul_of_pos_right n hmlb; omega)
    have hY_ne : Y.Nonempty := card_pos.mp (by omega)
    have hXY_sub : X + Y ⊆ ((n + 1) • A).filter fun y : ℤ ↦ (y : ZMod d) = x₁ + w := fun _ hz ↦ by
      obtain ⟨y₁, hy₁, a, ha, rfl⟩ := mem_add.mp hz
      obtain ⟨hy₁A, hy₁d⟩ := mem_filter.mp hy₁; obtain ⟨haA, had⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(succ_nsmul A n).symm ▸ add_mem_add hy₁A haA,
        by rw [Int.cast_add, hy₁d, had]⟩
    have hadd := card_add_ge_int hX_ne hY_ne
    have hle := card_le_card hXY_sub
    have hmul : (n + 1) * m_lb = n * m_lb + m_lb := by ring
    omega

private lemma card_filter_zmod_d_eq_sum {l d : ℕ} (hd : d ∣ l)
    {B : Finset ℤ} {S : Finset (ZMod l)} {x : ZMod d} (hB : ∀ y ∈ B, (y : ZMod l) ∈ S) :
    #(B.filter fun y : ℤ ↦ (y : ZMod d) = x) =
      ∑ z ∈ S.filter (fun z : ZMod l ↦ ZMod.castHom hd (ZMod d) z = x),
        #(B.filter fun y : ℤ ↦ (y : ZMod l) = z) := by
  set π := ZMod.castHom hd (ZMod d)
  rw [card_eq_sum_card_fiberwise (f := fun y : ℤ ↦ (y : ZMod l)) (t := S.filter fun z ↦ π z = x)]
  · refine sum_congr rfl fun z hz ↦ congrArg card ?_
    ext y; simp only [mem_filter]
    exact ⟨fun ⟨⟨hy, _⟩, hyz⟩ ↦ ⟨hy, hyz⟩,
      fun ⟨hy, hyz⟩ ↦ ⟨⟨hy, by rw [← map_intCast π y, hyz, (mem_filter.mp hz).2]⟩, hyz⟩⟩
  · intro y hy; obtain ⟨hyB, hyd⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hB y hyB, by rw [map_intCast, hyd]⟩

private lemma lev_step_algebra {n h r₀ t s q δ a₁ a₂ : ℕ}
    (hn : 3 ≤ n) (hh : 2 ≤ h) (hr₀ : 2 ≤ r₀) (hδ_eq : n - 1 + δ = r₀ * t)
    (hs_lb : h * (r₀ - 1) + 1 ≤ s) (hsq : s - q + q = s) (hq_lb : r₀ - 1 ≤ q)
    (hδ_ineq : h * δ + h ≤ (h - 1) * t)
    (hcomb : a₁ + (s - q) * t + q * (h * (t - δ)) ≤ a₂ + q * (h - 1)) :
    a₁ + (h * (n - 2) + 1) ≤ a₂ := by
  have hδ_le_t : δ ≤ t := by
    have : (h - 1) * t ≤ h * t := Nat.mul_le_mul_right t (Nat.sub_le h 1); nlinarith
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hh1 : 1 ≤ h := by omega
  have hr1 : 1 ≤ r₀ := by omega
  have hqs : q ≤ s := by omega
  zify [hn1, hn2, hh1, hr1, hδ_le_t, hqs] at hδ_eq hs_lb hsq hq_lb hδ_ineq hcomb ⊢
  set Δ : ℤ := ((h : ℤ) - 1) * t - h * δ - h + 1
  have hΔ : 1 ≤ Δ := by linarith
  have h1 : ((h : ℤ) * (r₀ - 1) + 1) * t ≤ (s : ℤ) * t := by nlinarith
  have h2 : ((r₀ : ℤ) - 1) * Δ ≤ (q : ℤ) * Δ := by nlinarith
  have h3 : 0 ≤ ((r₀ : ℤ) - 2) * Δ := by nlinarith
  nlinarith

private lemma lev_step_pred_sum {A : Finset ℤ} {l h d t : ℕ} [NeZero l]
    (hh : 1 ≤ h) (h0 : (0 : ℤ) ∈ A) (hl_mem : (l : ℤ) ∈ A) (hd : d ∣ l)
    (hpred : (h - 1) • A.image (Int.cast : ℤ → ZMod d) ⊆ h • A.image (Int.cast : ℤ → ZMod d))
    (hfib : ∀ x ∈ h • A.image (Int.cast : ℤ → ZMod d),
      #((h • A.image (Int.cast : ℤ → ZMod l)).filter fun z ↦ ZMod.castHom hd (ZMod d) z = x) = t) :
    #((h - 1) • A) + #((h - 1) • A.image (Int.cast : ℤ → ZMod d)) * t ≤
      ∑ x ∈ (h - 1) • A.image (Int.cast : ℤ → ZMod d),
        #((h • A).filter fun y : ℤ ↦ (y : ZMod d) = x) := by
  set Abar := A.image (Int.cast : ℤ → ZMod l)
  set Atilde := A.image (Int.cast : ℤ → ZMod d)
  have hcast_h : h • Abar = (h • A).image (Int.cast : ℤ → ZMod l) :=
    nsmul_image_addMonoidHom (Int.castAddHom (ZMod l)) A h
  have hcast_d : (h - 1) • Atilde = ((h - 1) • A).image (Int.cast : ℤ → ZMod d) :=
    nsmul_image_addMonoidHom (Int.castAddHom (ZMod d)) A (h - 1)
  rw [card_eq_sum_card_fiberwise (f := fun y : ℤ ↦ (y : ZMod d)) (t := (h - 1) • Atilde)
    (fun _ hy ↦ hcast_d ▸ mem_image_of_mem _ hy), ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  rw [card_filter_zmod_d_eq_sum hd (S := h • Abar) (fun _ hy ↦ hcast_h ▸ mem_image_of_mem _ hy),
    card_filter_zmod_d_eq_sum hd (S := h • Abar)
      (fun _ hy ↦ hcast_h ▸ mem_image_of_mem _ (nsmul_subset_nsmul_of_le h0 (Nat.sub_le h 1) hy)),
    ← hfib x (hpred hx)]
  calc (∑ z ∈ (h • Abar).filter (fun z ↦ ZMod.castHom hd (ZMod d) z = x),
          #(((h - 1) • A).filter fun y : ℤ ↦ (y : ZMod l) = z)) +
        #((h • Abar).filter fun z ↦ ZMod.castHom hd (ZMod d) z = x)
      = ∑ z ∈ (h • Abar).filter (fun z ↦ ZMod.castHom hd (ZMod d) z = x),
          (#(((h - 1) • A).filter fun y : ℤ ↦ (y : ZMod l) = z) + 1) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ z ∈ (h • Abar).filter (fun z ↦ ZMod.castHom hd (ZMod d) z = x),
          #((h • A).filter fun y : ℤ ↦ (y : ZMod l) = z) :=
        sum_le_sum fun _ hz ↦
          card_fiber_pred_add_one_le (NeZero.pos l) hh h0 hl_mem (mem_filter.mp hz).1

private lemma lev_step_nontrivial_stab {A : Finset ℤ} {l h d t : ℕ} [NeZero l] [NeZero d]
    (hcard : 3 ≤ #A) (hh : 2 ≤ h) (h0 : (0 : ℤ) ∈ A) (hl_mem : (l : ℤ) ∈ A)
    (hgcd : A.gcd id = 1) (hdt : d * t = l) (hd_gt1 : 1 < d)
    (hAbar_card : #(A.image (Int.cast : ℤ → ZMod l)) = #A - 1)
    (ht_eq : #(h • A.image (Int.cast : ℤ → ZMod l)).addStabilizer = t)
    (hlt_h : #(h • A.image (Int.cast : ℤ → ZMod l)) < h * (#A - 2) + 1) :
    #((h - 1) • A) + (h * (#A - 2) + 1) ≤ #(h • A) := by
  set n := #A; set Abar : Finset (ZMod l) := A.image (Int.cast : ℤ → ZMod l)
  set H := (h • Abar).addStabilizer
  have h0_bar : (0 : ZMod l) ∈ Abar := mem_image.mpr ⟨0, h0, Int.cast_zero⟩
  have hAbar_ne : Abar.Nonempty := ⟨0, h0_bar⟩
  have hhAbar_ne : (h • Abar).Nonempty := hAbar_ne.nsmul
  have hd_dvd_l : d ∣ l := ⟨t, hdt.symm⟩
  set π : ZMod l →+* ZMod d := ZMod.castHom hd_dvd_l (ZMod d)
  have hH_ker := addStabilizer_eq_ker_castHom hdt hd_dvd_l hhAbar_ne ht_eq
  set Atilde : Finset (ZMod d) := A.image (Int.cast : ℤ → ZMod d)
  set r₀ := #Atilde
  have hAtilde_pi : Abar.image π = Atilde := by
    ext x; simp only [Atilde, Abar, mem_image]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, (map_intCast π a).symm.trans h⟩,
      fun ⟨a, ha, h⟩ ↦ ⟨(a : ZMod l), ⟨a, ha, rfl⟩, (map_intCast π a).trans h⟩⟩
  have h0_tilde : (0 : ZMod d) ∈ Atilde := mem_image.mpr ⟨0, h0, Int.cast_zero⟩
  have hAtilde_ne : Atilde.Nonempty := ⟨0, h0_tilde⟩
  have hr₀_ge2 : 2 ≤ r₀ := by
    by_contra hr₀_le
    have hr₀_eq1 : r₀ = 1 := by have := hAtilde_ne.card_pos; omega
    have hsing : Atilde = {0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr h0_tilde)
      (by rw [card_singleton]; exact hr₀_eq1.le)).symm
    have hd_dvd_one : (d : ℤ) ∣ 1 := hgcd ▸ dvd_gcd fun a ha ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd a d).mp
        (mem_singleton.mp (hsing ▸ mem_image_of_mem _ ha))
    have := Nat.le_of_dvd Nat.one_pos (Int.ofNat_dvd.mp hd_dvd_one); omega
  have hnsmul_pi : h • Atilde = (h • Abar).image π := by
    rw [← hAtilde_pi]; exact nsmul_image_addMonoidHom π.toAddMonoidHom Abar h
  have hnsmul_d : ∀ m : ℕ, m • Atilde = (m • A).image (Int.cast : ℤ → ZMod d) :=
    nsmul_image_addMonoidHom (Int.castAddHom (ZMod d)) A
  obtain ⟨hsat, hfib_hAbar, hhAbar_card⟩ :=
    saturated_props_of_add_ker hdt hd_dvd_l hH_ker (add_addStabilizer_eq_self hhAbar_ne)
  rw [← hnsmul_pi] at hsat hfib_hAbar hhAbar_card
  have hAbarH_img : (Abar + H).image π = Atilde := by
    rw [← hAtilde_pi]; ext x; simp only [mem_image, mem_add]
    exact ⟨fun ⟨_, ⟨a, ha, g, hg, rfl⟩, h⟩ ↦
        ⟨a, ha, by rw [← h, map_add, (hH_ker g).mp hg, add_zero]⟩,
      fun ⟨a, ha, h⟩ ↦ ⟨a, ⟨a, ha, 0, zero_mem_addStabilizer hhAbar_ne, add_zero a⟩, h⟩⟩
  obtain ⟨_, hfib_AbarH, hAbarH_card⟩ := saturated_props_of_add_ker hdt hd_dvd_l (U := Abar + H)
    hH_ker (by rw [add_assoc, addStabilizer_add_self hhAbar_ne])
  rw [hAbarH_img] at hfib_AbarH hAbarH_card
  set s := #(h • Atilde)
  have hAbar_sub_H : Abar ⊆ Abar + H := fun z hz ↦
    mem_add.mpr ⟨z, hz, 0, zero_mem_addStabilizer hhAbar_ne, add_zero z⟩
  have hAbar_le_r₀t : n - 1 ≤ r₀ * t := by
    rw [← hAbar_card, ← hAbarH_card]; exact card_le_card hAbar_sub_H
  set δ := r₀ * t - (n - 1)
  have hstab_tilde : (h • Atilde).addStabilizer = {0} := by
    ext u; rw [mem_addStabilizer_iff hAtilde_ne.nsmul, mem_singleton]
    refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ zero_vadd _ _⟩
    set g : ZMod l := (u.val : ZMod l)
    have hpg : π g = u := by simp only [π, g, map_natCast, ZMod.natCast_zmod_val]
    have hgH : g ∈ H := (mem_addStabilizer_iff hhAbar_ne).mpr (by
      ext z; simp only [mem_vadd_finset, vadd_eq_add]
      refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun hz ↦ ?_⟩
      · rw [← h, hsat, map_add, hpg, ← hu]; exact vadd_mem_vadd_finset ((hsat w).mp hw)
      · obtain ⟨y, hy, hyu⟩ := mem_vadd_finset.mp (hu.symm ▸ (hsat z).mp hz)
        simp only [vadd_eq_add] at hyu
        exact ⟨z - g, (hsat _).mpr (by rw [map_sub, hpg, ← hyu, add_sub_cancel_left]; exact hy),
          add_sub_cancel g z⟩)
    exact hpg ▸ (hH_ker g).mp hgH
  have hs_lb : h * (r₀ - 1) + 1 ≤ s := by
    have hiter := card_nsmul_addStabilizer_le hAtilde_ne h
    rw [hstab_tilde] at hiter
    change h * #(Atilde + (0 : Finset (ZMod d))) ≤ s + (h - 1) * #(0 : Finset (ZMod d)) at hiter
    rw [add_zero, card_zero, mul_one] at hiter
    change h * r₀ ≤ s + (h - 1) at hiter
    have : h * r₀ = h * (r₀ - 1) + h := by
      conv_lhs => rw [(by omega : r₀ = (r₀ - 1) + 1), mul_add, mul_one]
    omega
  have hsucc_tilde : (h - 1) • Atilde + Atilde = h • Atilde := by
    rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ h)]
  have hpred_sub : (h - 1) • Atilde ⊆ h • Atilde := fun x hx ↦
    hsucc_tilde ▸ mem_add.mpr ⟨x, hx, 0, h0_tilde, add_zero x⟩
  set Q := (h • Atilde) \ ((h - 1) • Atilde); set q := #Q
  have hsq : q + #((h - 1) • Atilde) = s := card_sdiff_add_card_eq_card hpred_sub
  have hq_lb : r₀ - 1 ≤ q := by
    have hkneser := card_add_card_le_card_add_add_card_stabilizer
      (hAtilde_ne.nsmul (n := h - 1)) hAtilde_ne
    rw [hsucc_tilde, hstab_tilde, card_singleton] at hkneser; omega
  have hδ_ineq : h * δ + h ≤ (h - 1) * t := by
    have h1 : (h * (r₀ - 1) + 1) * t ≤ s * t := Nat.mul_le_mul_right t hs_lb
    have h2 : s * t ≤ h * (n - 2) := by omega
    have h3 : n - 1 + δ = r₀ * t := by omega
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hh1 : 1 ≤ h := by omega
    have hr1 : 1 ≤ r₀ := by omega
    zify [hn1, hn2, hh1, hr1] at h1 h2 h3 ⊢; nlinarith
  have ht_sub_δ : 1 ≤ t - δ := by
    have : h * δ + h ≤ h * t := le_trans hδ_ineq (Nat.mul_le_mul_right t (Nat.sub_le h 1))
    have : δ + 1 ≤ t := by nlinarith
    omega
  have hCw_lb : ∀ w ∈ Atilde, t - δ ≤ #(A.filter fun a : ℤ ↦ (a : ZMod d) = w) := fun w hw ↦ by
    set Fw := Abar.filter fun z ↦ π z = w; set Gw := (Abar + H).filter fun z ↦ π z = w
    have hdiff_sub : Gw \ Fw ⊆ (Abar + H) \ Abar := fun _ hz ↦ by
      obtain ⟨hzG, hzF⟩ := mem_sdiff.mp hz; obtain ⟨hzAH, hzw⟩ := mem_filter.mp hzG
      exact mem_sdiff.mpr ⟨hzAH, fun hzA ↦ hzF (mem_filter.mpr ⟨hzA, hzw⟩)⟩
    have hdiff_le : #(Gw \ Fw) ≤ δ := le_trans (card_le_card hdiff_sub)
      (by rw [card_sdiff_of_subset hAbar_sub_H, hAbarH_card, hAbar_card])
    have hGw_card : #Gw = t := hfib_AbarH w hw
    have hFw_lb : t - δ ≤ #Fw := by
      have : #(Gw \ Fw) + #Fw = #Gw :=
        card_sdiff_add_card_eq_card (filter_subset_filter (fun z ↦ π z = w) hAbar_sub_H)
      omega
    have hFw_img : Fw ⊆ (A.filter fun a : ℤ ↦ (a : ZMod d) = w).image (Int.cast : ℤ → ZMod l) := by
      intro _ hz
      obtain ⟨hzAbar, hzw⟩ := mem_filter.mp hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hzAbar
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, by rwa [← map_intCast π a]⟩, rfl⟩
    exact le_trans hFw_lb (le_trans (card_le_card hFw_img) card_image_le)
  have hsum_pred : #((h - 1) • A) + #((h - 1) • Atilde) * t ≤
      ∑ x ∈ (h - 1) • Atilde, #((h • A).filter fun y : ℤ ↦ (y : ZMod d) = x) :=
    lev_step_pred_sum (by omega : 1 ≤ h) h0 hl_mem hd_dvd_l hpred_sub hfib_hAbar
  have hsum_Q : q * (h * (t - δ)) ≤
      (∑ x ∈ Q, #((h • A).filter fun y : ℤ ↦ (y : ZMod d) = x)) + q * (h - 1) := by
    calc q * (h * (t - δ)) = ∑ _x ∈ Q, (h * (t - δ)) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ Q, (#((h • A).filter fun y : ℤ ↦ (y : ZMod d) = x) + (h - 1)) :=
          sum_le_sum fun _ hx ↦ card_fiber_nsmul_mod_d_ge ht_sub_δ hCw_lb (by omega)
            (mem_sdiff.mp hx).1
      _ = (∑ x ∈ Q, #((h • A).filter fun y : ℤ ↦ (y : ZMod d) = x)) + q * (h - 1) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
  have hpart_h : #(h • A) =
      (∑ x ∈ (h - 1) • Atilde, #((h • A).filter fun y : ℤ ↦ (y : ZMod d) = x)) +
      (∑ x ∈ Q, #((h • A).filter fun y : ℤ ↦ (y : ZMod d) = x)) := by
    rw [card_eq_sum_card_fiberwise (f := fun y : ℤ ↦ (y : ZMod d)) (t := h • Atilde)
      (fun _ hy ↦ hnsmul_d h ▸ mem_image_of_mem _ hy),
      ← sum_union disjoint_sdiff, union_sdiff_of_subset hpred_sub]
  have hcomb : #((h - 1) • A) + (s - q) * t + q * (h * (t - δ)) ≤ #(h • A) + q * (h - 1) := by
    rw [← (by omega : #((h - 1) • Atilde) = s - q)]; omega
  exact lev_step_algebra hcard hh hr₀_ge2 (by omega) hs_lb (by omega) hq_lb hδ_ineq hcomb

/-- **Lev's One-Step Sumset Growth Bound (1996, Theorem 1)**: for a normalized finite set of
integers `A : Finset ℤ` with `3 ≤ #A`, `A.min' hA = 0`, and `A.gcd id = 1`, every `h ≥ 1`
satisfies `#((h - 1) • A) + min (A.max' hA).toNat (h * (#A - 2) + 1) ≤ #(h • A)`. -/
theorem card_nsmul_sub_card_pred_nsmul_ge {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) (hgcd : A.gcd id = 1) {h : ℕ} (hh : 1 ≤ h) :
    #((h - 1) • A) + min (A.max' hA).toNat (h * (#A - 2) + 1) ≤ #(h • A) := by
  set n := #A; set l := (A.max' hA).toNat
  have hmax := card_sub_one_le_max' hA hmin
  have hl_eq : (l : ℤ) = A.max' hA := by omega
  have h0_mem : (0 : ℤ) ∈ A := hmin ▸ min'_mem A hA
  have hl_mem : (l : ℤ) ∈ A := hl_eq ▸ max'_mem A hA
  by_cases hh1 : h = 1
  · subst hh1; simp only [Nat.sub_self, zero_nsmul, card_zero, one_nsmul, one_mul]
    rw [(by omega : min l (n - 2 + 1) = n - 1)]; omega
  have hh2 : 2 ≤ h := by omega
  have : NeZero l := ⟨by omega⟩
  set Abar : Finset (ZMod l) := A.image (Int.cast : ℤ → ZMod l)
  have hAbar_card : #Abar = n - 1 := card_image_zmod_int hA hcard hmin
  have hAbar_ne : Abar.Nonempty := ⟨0, mem_image.mpr ⟨0, h0_mem, Int.cast_zero⟩⟩
  have hfib_sum : #((h - 1) • A) + #(h • Abar) ≤ #(h • A) :=
    card_nsmul_ge_pred_add_zmod (l := l) (by omega) hh h0_mem hl_mem
  by_cases hbig : min l (h * (n - 2) + 1) ≤ #(h • Abar)
  · omega
  push Not at hbig
  have hlt_l : #(h • Abar) < l := lt_of_lt_of_le hbig (min_le_left _ _)
  have hlt_h : #(h • Abar) < h * (n - 2) + 1 := lt_of_lt_of_le hbig (min_le_right _ _)
  set H := (h • Abar).addStabilizer; set t := #H
  have hhAbar_ne : (h • Abar).Nonempty := hAbar_ne.nsmul
  have ht_pos : 1 ≤ t := card_addStabilizer_pos hhAbar_ne
  have ht_dvd_l : t ∣ l := by
    have hdvd := AddSubgroup.card_addSubgroup_dvd_card (AddAction.stabilizer (ZMod l) (h • Abar))
    rwa [← card_addStabilizer_eq_natCard hhAbar_ne, Nat.card_zmod] at hdvd
  have ht_le_hAbar : t ≤ #(h • Abar) := by
    have ⟨a, ha⟩ := hhAbar_ne
    calc t = #(a +ᵥ H) := (card_vadd_finset a H).symm
      _ ≤ #(h • Abar) := card_le_card fun _ hz ↦ by
        obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.mp hz
        exact add_addStabilizer_eq_self hhAbar_ne ▸ add_mem_add ha hg
  have ht_gt1 : 1 < t := by
    by_contra ht1
    have ht_eq1 : t = 1 := by omega
    have hH_sub : H = {0} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (zero_mem_addStabilizer hhAbar_ne))
        (by rw [card_singleton]; exact ht_eq1.le)).symm
    have hiter := card_nsmul_addStabilizer_le hAbar_ne h
    change h * #(Abar + H) ≤ #(h • Abar) + (h - 1) * t at hiter
    rw [hH_sub] at hiter
    change h * #(Abar + (0 : Finset (ZMod l))) ≤ #(h • Abar) + (h - 1) * t at hiter
    rw [add_zero, hAbar_card, ht_eq1, mul_one] at hiter
    have hmul : h * (n - 1) = h * (n - 2) + h := by
      rw [(by omega : n - 1 = (n - 2) + 1), mul_add, mul_one]
    omega
  set d := l / t
  have hdt : d * t = l := Nat.div_mul_cancel ht_dvd_l
  have hd_gt1 : 1 < d := by nlinarith
  have : NeZero d := ⟨by omega⟩
  exact le_trans (Nat.add_le_add_left (min_le_right _ _) _)
    (lev_step_nontrivial_stab hcard hh2 h0_mem hl_mem hgcd hdt hd_gt1 hAbar_card rfl hlt_h)

/-- **Freiman's `(3n - 3)`-Theorem (1962)**: for a normalized finite set of integers `A : Finset ℤ`
with `3 ≤ #A`, `A.min' hA = 0`, and `A.gcd id = 1`,
`min (A.max' hA).toNat (2 * #A - 3) + #A ≤ #(2 • A)`. -/
theorem freiman_three_n_sub_three {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) (hgcd : A.gcd id = 1) :
    min (A.max' hA).toNat (2 * #A - 3) + #A ≤ #(2 • A) := by
  have h2 := card_nsmul_sub_card_pred_nsmul_ge hA hcard hmin hgcd (h := 2) (by omega)
  simp only [Nat.reduceSub, one_nsmul] at h2
  rw [(by omega : 2 * (#A - 2) + 1 = 2 * #A - 3), add_comm] at h2; exact h2

/-- Telescoped Lev growth bound at the critical order `k`: if `A.max' hA - 1 = k * (#A - 2) + r`
with `r ≤ #A - 3`, then `k * (A.max' hA).toNat + k * (#A - 1 - r) + 2 ≤ 2 * #(k • A)`. -/
theorem two_mul_card_nsmul_k_ge {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) (hgcd : A.gcd id = 1) {k r : ℕ}
    (hl : A.max' hA - 1 = (k : ℤ) * (#A - 2) + r) (hr : r ≤ #A - 3) :
    k * (A.max' hA).toNat + k * (#A - 1 - r) + 2 ≤ 2 * #(k • A) := by
  obtain ⟨_, hl_nat⟩ := one_le_k_of_max'_sub_one_eq hA hcard hmin hl hr
  have htele : ∀ j ≤ k, 2 + j * (j + 1) * (#A - 2) + 2 * j ≤ 2 * #(j • A) := by
    intro j hj
    induction j with
    | zero => simp only [zero_nsmul, card_zero, zero_mul, add_zero, mul_zero]; omega
    | succ m ih =>
      have hih := ih (Nat.le_of_succ_le hj)
      have hstep := card_nsmul_sub_card_pred_nsmul_ge hA hcard hmin hgcd (h := m + 1) (by omega)
      rw [Nat.add_sub_cancel, min_eq_right (by
        rw [hl_nat]; have := Nat.mul_le_mul_right (#A - 2) hj; omega)] at hstep
      have : (m + 1) * (m + 1 + 1) * (#A - 2) =
          m * (m + 1) * (#A - 2) + 2 * ((m + 1) * (#A - 2)) := by ring
      omega
  have hk_bound := htele k le_rfl
  have hsum : r + 1 + (#A - 1 - r) = (#A - 2) + 2 := by omega
  have halg : k * (A.max' hA).toNat + k * (#A - 1 - r) + 2 =
      2 + k * (k + 1) * (#A - 2) + 2 * k := by
    rw [hl_nat]
    calc k * (k * (#A - 2) + r + 1) + k * (#A - 1 - r) + 2
        = k * (k * (#A - 2) + (r + 1 + (#A - 1 - r))) + 2 := by ring
      _ = k * (k * (#A - 2) + ((#A - 2) + 2)) + 2 := by rw [hsum]
      _ = 2 + k * (k + 1) * (#A - 2) + 2 * k := by ring
  omega

/-- Linear growth of `h • A` at rate `(A.max' hA).toNat` for all `h ≥ k`: if
`A.max' hA - 1 = k * (#A - 2) + r` with `r ≤ #A - 3` and `k ≤ h`, then
`#(k • A) + (h - k) * (A.max' hA).toNat ≤ #(h • A)`. -/
theorem card_nsmul_ge_of_ge_k {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) (hgcd : A.gcd id = 1) {k r h : ℕ}
    (hl : A.max' hA - 1 = (k : ℤ) * (#A - 2) + r) (hr : r ≤ #A - 3) (hkh : k ≤ h) :
    #(k • A) + (h - k) * (A.max' hA).toNat ≤ #(h • A) := by
  obtain ⟨_, hl_nat⟩ := one_le_k_of_max'_sub_one_eq hA hcard hmin hl hr
  induction h, hkh using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    have hstep := card_nsmul_sub_card_pred_nsmul_ge hA hcard hmin hgcd (h := m + 1) (by omega)
    rw [Nat.add_sub_cancel, min_eq_left (by
      rw [hl_nat]
      have := Nat.mul_le_mul_right (#A - 2) (Nat.add_le_add_right hkm 1)
      have : (k + 1) * (#A - 2) = k * (#A - 2) + (#A - 2) := by ring
      omega)] at hstep
    rw [(by omega : m + 1 - k = (m - k) + 1), add_mul, one_mul]; omega

end LevGrowth

/-! ### Lev's optimal representation theorems (1997) -/

section LevRepresentations

private lemma two_mul_card_nsmul_k_ge_int {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) (hgcd : A.gcd id = 1) {k r : ℕ}
    (hl : A.max' hA - 1 = (k : ℤ) * (#A - 2) + r) (hr : r ≤ #A - 3) :
    (k : ℤ) * A.max' hA + (k : ℤ) * ((#A : ℤ) - 1 - r) + 2 ≤ 2 * (#(k • A) : ℤ) := by
  have hmax := card_sub_one_le_max' hA hmin
  have h1 := Nat.cast_le (α := ℤ).mpr (two_mul_card_nsmul_k_ge hA hcard hmin hgcd hl hr)
  push_cast at h1
  rw [(by omega : ((A.max' hA).toNat : ℤ) = A.max' hA),
    (by omega : ((#A - 1 - r : ℕ) : ℤ) = (#A : ℤ) - 1 - r)] at h1
  linarith

private lemma mem_nsmul_of_le_sub_k_mul {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) (hgcd : A.gcd id = 1) {k r m : ℕ}
    (hl : A.max' hA - 1 = (k : ℤ) * (#A - 2) + r) (hr : r ≤ #A - 3) (hm : 2 * k ≤ m)
    {x : ℤ} (hx_lo : (k : ℤ) * A.max' hA - k * (#A - 1 - r) ≤ x)
    (hx_hi : x ≤ ((m - k : ℕ) : ℤ) * A.max' hA) :
    x ∈ m • A := by
  set l := A.max' hA; set R : ℤ := (k : ℤ) * ((#A : ℤ) - 1 - r)
  have hmax := card_sub_one_le_max' hA hmin
  have hR_nn : 0 ≤ R := by have : (0 : ℤ) ≤ (#A : ℤ) - 1 - r := by omega
                           positivity
  have hA_sub : A ⊆ Icc 0 l := subset_Icc_of_min'_eq_zero hA hmin
  set S₁ := k • A; set S₂ := ((m - k) • A).image (x - ·)
  set U := Icc (x - ((m - k : ℕ) : ℤ) * l) (max ((k : ℤ) * l) x)
  have hS₁_sub : S₁ ⊆ U := fun _ hy ↦ by
    have hyb := mem_Icc.mp (nsmul_subset_Icc hA_sub k hy)
    exact mem_Icc.mpr ⟨by omega, le_trans hyb.2 (le_max_left _ _)⟩
  have hS₂_sub : S₂ ⊆ U := fun _ hy ↦ by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have hzb := mem_Icc.mp (nsmul_subset_Icc hA_sub (m - k) hz)
    exact mem_Icc.mpr ⟨by omega, le_trans (by omega) (le_max_right _ _)⟩
  have h2k_z := two_mul_card_nsmul_k_ge_int hA hcard hmin hgcd hl hr
  have hge_z : (#S₁ : ℤ) + ((m - k - k : ℕ) : ℤ) * l ≤ (#((m - k) • A) : ℤ) := by
    have := Nat.cast_le (α := ℤ).mpr
      (card_nsmul_ge_of_ge_k hA hcard hmin hgcd hl hr (h := m - k) (by omega))
    push_cast at this; rwa [(by omega : (l.toNat : ℤ) = l)] at this
  have hsum_card : (#U : ℤ) < (#S₁ : ℤ) + (#S₂ : ℤ) := by
    rw [card_image_of_injective _ sub_right_injective]
    have hl_nn : 0 ≤ l := by omega
    have hlo_le : x - ((m - k : ℕ) : ℤ) * l ≤ max ((k : ℤ) * l) x :=
      le_trans (by nlinarith) (le_max_right _ _)
    have hU_card : (#U : ℤ) ≤ ((m - k : ℕ) : ℤ) * l + R + 1 := by
      rw [(by rw [Int.card_Icc]; omega :
        (#U : ℤ) = max ((k : ℤ) * l) x - (x - ((m - k : ℕ) : ℤ) * l) + 1)]
      rcases le_total x ((k : ℤ) * l) with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]; linarith
    have hmk_eq : ((m - k : ℕ) : ℤ) = (k : ℤ) + ((m - k - k : ℕ) : ℤ) := by omega
    nlinarith
  have hinter : (S₁ ∩ S₂).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hempty
    have hle := card_le_card (union_subset hS₁_sub hS₂_sub)
    rw [card_union_of_disjoint hempty] at hle; omega
  obtain ⟨y, hy⟩ := hinter
  obtain ⟨hy₁, hy₂⟩ := mem_inter.mp hy
  obtain ⟨z, hz, _⟩ := mem_image.mp hy₂
  rw [← (by rw [← add_nsmul, Nat.add_sub_cancel' (by omega)] : k • A + (m - k) • A = m • A),
    ← (by omega : y + z = x)]
  exact add_mem_add hy₁ hz

/-- **Lev's Optimal Representation Theorem (1997, Theorem 1)**: for a normalized finite set of
integers `A : Finset ℤ` with `3 ≤ #A`, `A.min' hA = 0`, `A.gcd id = 1`, and
`A.max' hA - 1 = k * (#A - 2) + r` (`r ≤ #A - 3`), every `m ≥ 2 * k` satisfies
`Icc (k * l - k * (#A - 1 - r)) ((m - k) * l + k * (#A - 1 - r)) ⊆ m • A`. -/
theorem Icc_subset_nsmul_of_two_mul_le {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) (hgcd : A.gcd id = 1) {k r m : ℕ}
    (hl : A.max' hA - 1 = (k : ℤ) * (#A - 2) + r) (hr : r ≤ #A - 3) (hm : 2 * k ≤ m) :
    Icc ((k : ℤ) * A.max' hA - k * (#A - 1 - r))
      (((m - k : ℕ) : ℤ) * A.max' hA + k * (#A - 1 - r)) ⊆ m • A := by
  intro x hx; obtain ⟨hx_lo, hx_hi⟩ := mem_Icc.mp hx
  set l := A.max' hA
  by_cases hmid : x ≤ ((m - k : ℕ) : ℤ) * l
  · exact mem_nsmul_of_le_sub_k_mul hA hcard hmin hgcd hl hr hm hx_lo hmid
  · push Not at hmid
    set A' := A.image (l - ·)
    have hA' : A'.Nonempty := hA.image _
    have hcard' : #A' = #A := card_image_of_injective A sub_right_injective
    have hmin' : A'.min' hA' = 0 := min'_image_sub_left hA
    have hmax' : A'.max' hA' = l := max'_image_sub_left hA hmin
    have hgcd' : A'.gcd id = 1 := gcd_image_sub_left hA hmin hgcd
    have hmk : ((m - k : ℕ) : ℤ) + (k : ℤ) = (m : ℤ) := by omega
    have hmax_pos : 0 ≤ l := by have := card_sub_one_le_max' hA hmin; omega
    have h2k_le : (k : ℤ) ≤ ((m - k : ℕ) : ℤ) := by omega
    have hmem' : (m : ℤ) * l - x ∈ m • A' :=
      mem_nsmul_of_le_sub_k_mul hA' (by omega) hmin' hgcd' (by rw [hmax', hcard']; exact hl)
        (by rw [hcard']; exact hr) hm (by rw [hmax', hcard']; nlinarith) (by rw [hmax']; nlinarith)
    rw [nsmul_image_sub_left l A m] at hmem'
    obtain ⟨y, hy, _⟩ := mem_image.mp hmem'
    rwa [(by omega : x = y)]

private lemma card_inter_Icc_add_le_of_notMem_add {X Y : Finset ℤ} {e : ℤ} (he : 0 ≤ e)
    (hnot : e ∉ X + Y) :
    (#(X ∩ Icc 0 e) : ℤ) + (#(Y ∩ Icc 0 e) : ℤ) ≤ e + 1 := by
  set S₁ := (X ∩ Icc 0 e).image (e - ·)
  have hS₁_sub : S₁ ⊆ Icc 0 e := fun _ hz ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have := mem_Icc.mp (mem_inter.mp hx).2; exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hdisj : Disjoint S₁ (Y ∩ Icc 0 e) := disjoint_left.mpr fun _ hz₁ hz₂ ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz₁
    exact hnot (mem_add.mpr ⟨x, (mem_inter.mp hx).1, e - x, (mem_inter.mp hz₂).1,
      add_sub_cancel x e⟩)
  have hle := card_le_card (union_subset hS₁_sub (inter_subset_right (s₁ := Y)))
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ sub_right_injective, Int.card_Icc]
    at hle
  omega

private lemma card_inter_Icc_reflection (A : Finset ℤ) (l : ℤ) (t : ℕ) (e : ℤ) :
    #((t • A) ∩ Icc ((t : ℤ) * l - e) ((t : ℤ) * l)) =
      #((t • A.image (l - ·)) ∩ Icc 0 e) := by
  have himg : ((t • A) ∩ Icc ((t : ℤ) * l - e) ((t : ℤ) * l)).image ((t : ℤ) * l - ·) =
      (t • A.image (l - ·)) ∩ Icc 0 e := by
    rw [nsmul_image_sub_left l A t]; ext z; simp only [mem_image, mem_inter, mem_Icc]
    exact ⟨fun ⟨y, ⟨hyA, _, _⟩, h⟩ ↦ h ▸ ⟨⟨y, hyA, rfl⟩, by omega, by omega⟩,
      fun ⟨⟨y, hyA, h⟩, _, _⟩ ↦ ⟨y, ⟨hyA, by omega, by omega⟩, h⟩⟩
  rw [← himg, card_image_of_injective _ sub_right_injective]

private lemma card_nsmul_le_endpoints_add_mid {A : Finset ℤ} {l : ℤ} (t : ℕ) (e₁ e₂' : ℤ)
    (hA_sub : A ⊆ Icc 0 l) (he : e₁ + e₂' ≤ (t : ℤ) * l - 2) :
    (#(t • A) : ℤ) ≤ (#((t • A) ∩ Icc 0 e₁) : ℤ) +
      (#((t • A.image (l - ·)) ∩ Icc 0 e₂') : ℤ) + ((t : ℤ) * l - e₁ - e₂' - 1) := by
  have hcov : t • A ⊆ ((t • A) ∩ Icc 0 e₁) ∪ Icc (e₁ + 1) ((t : ℤ) * l - e₂' - 1) ∪
      ((t • A) ∩ Icc ((t : ℤ) * l - e₂') ((t : ℤ) * l)) := by
    intro y hy; have hyb := mem_Icc.mp (nsmul_subset_Icc hA_sub t hy)
    by_cases hy1 : y ≤ e₁
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hy, mem_Icc.mpr ⟨hyb.1, hy1⟩⟩))
    · by_cases hy2 : y ≤ (t : ℤ) * l - e₂' - 1
      · exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega, hy2⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hy, mem_Icc.mpr ⟨by omega, hyb.2⟩⟩)
  have h2 := le_trans (le_trans (card_le_card hcov) (card_union_le _ _))
    (Nat.add_le_add_right (card_union_le _ _) _)
  rw [card_inter_Icc_reflection A l t e₂', Int.card_Icc] at h2; omega

private lemma gap_sum_le_of_notMem_three_mul {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) (hgcd : A.gcd id = 1) {k r : ℕ}
    (hl : A.max' hA - 1 = (k : ℤ) * (#A - 2) + r) (hr : r ≤ #A - 3)
    {e₁ e₂' : ℤ} (he₁_nn : 0 ≤ e₁) (he₂'_nn : 0 ≤ e₂')
    (he₁_lt : e₁ < (k : ℤ) * A.max' hA - k * (#A - 1 - r))
    (he₂'_lt : e₂' < (k : ℤ) * A.max' hA - k * (#A - 1 - r))
    (he₁_not3 : e₁ ∉ (3 * k) • A) (he₂'_not3 : e₂' ∉ (3 * k) • A.image (A.max' hA - ·))
    (he₁_not2 : e₁ ∉ (2 * k) • A) (he₂'_not2 : e₂' ∉ (2 * k) • A.image (A.max' hA - ·)) :
    e₁ + e₂' ≤ (k : ℤ) * A.max' hA - k * (#A - 1 - r) - 2 := by
  set l := A.max' hA; set R : ℤ := (k : ℤ) * ((#A : ℤ) - 1 - r)
  set S := k • A; set T := (2 * k) • A
  set S' := k • A.image (l - ·); set T' := (2 * k) • A.image (l - ·)
  have hA_sub : A ⊆ Icc 0 l := subset_Icc_of_min'_eq_zero hA hmin
  have hmax := card_sub_one_le_max' hA hmin
  have hR_nn : 0 ≤ R := by have : (0 : ℤ) ≤ (#A : ℤ) - 1 - r := by omega
                           positivity
  have hST_e₁ := card_inter_Icc_add_le_of_notMem_add he₁_nn
    (by rwa [(by rw [← add_nsmul]; congr 1; omega : S + T = (3 * k) • A)])
  have hST_e₂' := card_inter_Icc_add_le_of_notMem_add he₂'_nn
    (by rwa [(by rw [← add_nsmul]; congr 1; omega : S' + T' = (3 * k) • A.image (l - ·))])
  have hSS_e₁ := card_inter_Icc_add_le_of_notMem_add he₁_nn
    (by rwa [(by rw [← add_nsmul]; congr 1; omega : S + S = (2 * k) • A)])
  have hSS_e₂' := card_inter_Icc_add_le_of_notMem_add he₂'_nn
    (by rwa [(by rw [← add_nsmul]; congr 1; omega : S' + S' = (2 * k) • A.image (l - ·))])
  have h2k_z := two_mul_card_nsmul_k_ge_int hA hcard hmin hgcd hl hr
  have hT_lb_z : (#S : ℤ) + (k : ℤ) * l ≤ (#T : ℤ) := by
    have hge := card_nsmul_ge_of_ge_k hA hcard hmin hgcd hl hr (h := 2 * k) (by omega)
    rw [(by omega : 2 * k - k = k)] at hge
    have := Nat.cast_le (α := ℤ).mpr hge
    push_cast at this; rwa [(by omega : (l.toNat : ℤ) = l)] at this
  have hsum_lt : e₁ + e₂' ≤ (k : ℤ) * l - 2 := by
    by_contra hge; push Not at hge
    have hS_cov : S ⊆ (S ∩ Icc 0 e₁) ∪ (S ∩ Icc ((k : ℤ) * l - e₂') ((k : ℤ) * l)) := fun y hy ↦ by
      have hyb := mem_Icc.mp (nsmul_subset_Icc hA_sub k hy)
      by_cases hy1 : y ≤ e₁
      · exact mem_union_left _ (mem_inter.mpr ⟨hy, mem_Icc.mpr ⟨hyb.1, hy1⟩⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hy, mem_Icc.mpr ⟨by omega, hyb.2⟩⟩)
    have hS_le : (#S : ℤ) ≤ (#(S ∩ Icc 0 e₁) : ℤ) + (#(S' ∩ Icc 0 e₂') : ℤ) := by
      have h2 := le_trans (card_le_card hS_cov) (card_union_le _ _)
      rw [card_inter_Icc_reflection A l k e₂'] at h2; exact_mod_cast h2
    have hT_le := card_nsmul_le_endpoints_add_mid (2 * k) e₁ e₂' hA_sub (by push_cast; linarith)
    push_cast at hT_le; linarith
  have hS_le2 := card_nsmul_le_endpoints_add_mid k e₁ e₂' hA_sub hsum_lt
  linarith

/-- **Lev's Consecutive-Integer Block Theorem (1997, Theorem 3(ii))**: for a normalized finite set
of integers `A : Finset ℤ` with `3 ≤ #A`, `A.min' hA = 0`, `A.gcd id = 1`, and
`A.max' hA - 1 = k * (#A - 2) + r` (`r ≤ #A - 3`), every `m ≥ 3 * k` admits an integer `a` such
that `Finset.Icc a (a + ((m - k : ℕ) : ℤ) * A.max' hA + k * (#A - 1 - r)) ⊆ m • A`. -/
theorem exists_Icc_subset_nsmul_of_three_mul_le {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) (hgcd : A.gcd id = 1) {k r m : ℕ}
    (hl : A.max' hA - 1 = (k : ℤ) * (#A - 2) + r) (hr : r ≤ #A - 3) (hm : 3 * k ≤ m) :
    ∃ a : ℤ,
      Icc a (a + ((m - k : ℕ) : ℤ) * A.max' hA + k * (#A - 1 - r)) ⊆ m • A := by
  set l := A.max' hA; set R : ℤ := (k : ℤ) * ((#A : ℤ) - 1 - r)
  have h0_mem : (0 : ℤ) ∈ A := hmin ▸ min'_mem A hA
  have hmax := card_sub_one_le_max' hA hmin
  have hR_nn : 0 ≤ R := by have : (0 : ℤ) ≤ (#A : ℤ) - 1 - r := by omega
                           positivity
  have hIcc1 : Icc ((k : ℤ) * l - R) (((m - k : ℕ) : ℤ) * l + R) ⊆ m • A :=
    Icc_subset_nsmul_of_two_mul_le hA hcard hmin hgcd hl hr (by omega : 2 * k ≤ m)
  set Lgaps := (Icc 0 ((k : ℤ) * l - R)).filter (· ∉ m • A)
  set Rgaps := (Icc (((m - k : ℕ) : ℤ) * l + R) ((m : ℤ) * l)).filter (· ∉ m • A)
  have hmk : ((m - k : ℕ) : ℤ) + (k : ℤ) = (m : ℤ) := by omega
  by_cases hL : Lgaps.Nonempty
  · by_cases hR : Rgaps.Nonempty
    · set e₁ := Lgaps.max' hL; set e₂ := Rgaps.min' hR
      obtain ⟨he₁_Icc, he₁_not⟩ := mem_filter.mp (max'_mem Lgaps hL)
      obtain ⟨he₂_Icc, he₂_not⟩ := mem_filter.mp (min'_mem Rgaps hR)
      change e₁ ∉ m • A at he₁_not; change e₂ ∉ m • A at he₂_not
      have he₁_bnd : 0 ≤ e₁ ∧ e₁ ≤ (k : ℤ) * l - R := mem_Icc.mp he₁_Icc
      have he₂_bnd : ((m - k : ℕ) : ℤ) * l + R ≤ e₂ ∧ e₂ ≤ (m : ℤ) * l := mem_Icc.mp he₂_Icc
      have hklR_le : (k : ℤ) * l - R ≤ ((m - k : ℕ) : ℤ) * l + R := by
        have : (k : ℤ) ≤ ((m - k : ℕ) : ℤ) := by omega
        nlinarith
      have he₁_lt : e₁ < (k : ℤ) * l - R :=
        lt_of_le_of_ne he₁_bnd.2 fun hEq ↦ he₁_not (hIcc1 (mem_Icc.mpr ⟨hEq.ge, hEq ▸ hklR_le⟩))
      have he₂_gt : ((m - k : ℕ) : ℤ) * l + R < e₂ :=
        lt_of_le_of_ne he₂_bnd.1 fun hEq ↦ he₂_not (hIcc1 (mem_Icc.mpr ⟨hEq ▸ hklR_le, hEq.ge⟩))
      have hblock : Icc (e₁ + 1) (e₂ - 1) ⊆ m • A := fun z hz ↦ by
        obtain ⟨hz₁, hz₂⟩ := mem_Icc.mp hz
        by_cases h1 : z ≤ (k : ℤ) * l - R
        · by_contra hz_not
          have := le_max' Lgaps z (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h1⟩, hz_not⟩); omega
        · by_cases h2 : z ≤ ((m - k : ℕ) : ℤ) * l + R
          · exact hIcc1 (mem_Icc.mpr ⟨by omega, h2⟩)
          · by_contra hz_not
            have := min'_le Rgaps z (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hz_not⟩)
            omega
      set e₂' := (m : ℤ) * l - e₂
      have h0_mem' : (0 : ℤ) ∈ A.image (l - ·) := mem_image.mpr ⟨l, max'_mem A hA, sub_self l⟩
      have he₂'_not : e₂' ∉ m • A.image (l - ·) := fun hmem ↦ by
        rw [nsmul_image_sub_left l A m] at hmem
        obtain ⟨y, hy, _⟩ := mem_image.mp hmem; exact he₂_not ((by omega : e₂ = y) ▸ hy)
      have hsum_le := gap_sum_le_of_notMem_three_mul hA hcard hmin hgcd hl hr he₁_bnd.1
        (by omega) he₁_lt (by nlinarith)
        (fun h ↦ he₁_not (nsmul_subset_nsmul_of_le h0_mem hm h))
        (fun h ↦ he₂'_not (nsmul_subset_nsmul_of_le h0_mem' hm h))
        (fun h ↦ he₁_not (nsmul_subset_nsmul_of_le h0_mem (by omega) h))
        (fun h ↦ he₂'_not (nsmul_subset_nsmul_of_le h0_mem' (by omega) h))
      exact ⟨e₁ + 1, subset_trans (Icc_subset_Icc_right (by nlinarith)) hblock⟩
    · rw [not_nonempty_iff_eq_empty] at hR
      refine ⟨(k : ℤ) * l - R, fun z hz ↦ ?_⟩; obtain ⟨hz_lo, hz_hi⟩ := mem_Icc.mp hz
      by_cases h1 : z ≤ ((m - k : ℕ) : ℤ) * l + R
      · exact hIcc1 (mem_Icc.mpr ⟨hz_lo, h1⟩)
      · by_contra hz_not
        exact notMem_empty z (hR ▸ mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by nlinarith⟩, hz_not⟩)
  · rw [not_nonempty_iff_eq_empty] at hL
    refine ⟨0, fun z hz ↦ ?_⟩; obtain ⟨hz_lo, hz_hi⟩ := mem_Icc.mp hz
    by_cases h1 : z ≤ (k : ℤ) * l - R
    · by_contra hz_not
      exact notMem_empty z (hL ▸ mem_filter.mpr ⟨mem_Icc.mpr ⟨hz_lo, h1⟩, hz_not⟩)
    · exact hIcc1 (mem_Icc.mpr ⟨by omega, by linarith⟩)

end LevRepresentations

/-! ### Dixmier's Frobenius number bound (1990) -/

section Dixmier

private lemma nsmul_subset_closure (A : Finset ℤ) (m : ℕ) :
    ∀ x ∈ m • A, x ∈ AddSubmonoid.closure (A : Set ℤ) := by
  induction m with
  | zero => exact fun x hx ↦ (mem_zero.mp (zero_nsmul A ▸ hx)) ▸ AddSubmonoid.zero_mem _
  | succ n ih =>
    intro x hx; obtain ⟨y, hy, a, ha, rfl⟩ := mem_add.mp (succ_nsmul A n ▸ hx)
    exact AddSubmonoid.add_mem _ (ih y hy) (AddSubmonoid.subset_closure ha)

private lemma dixmier_threshold_nonneg {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) {k r : ℕ}
    (hl : A.max' hA - 1 = (k : ℤ) * (#A - 2) + r) (hr : r ≤ #A - 3) :
    0 ≤ (k : ℤ) * (A.max' hA - #A + r + 1) := by
  obtain ⟨hk, _⟩ := one_le_k_of_max'_sub_one_eq hA hcard hmin hl hr
  have : 0 ≤ A.max' hA - #A + r + 1 := by nlinarith
  positivity

/-- **Dixmier's Threshold for Submonoid Membership (1990, Theorem 3)**: for a normalized finite set
of integers `A : Finset ℤ` with `3 ≤ #A`, `A.min' hA = 0`, `A.gcd id = 1`, and
`A.max' hA - 1 = k * (#A - 2) + r` (`r ≤ #A - 3`), every integer
`z ≥ (k : ℤ) * (A.max' hA - #A + r + 1)` belongs to `AddSubmonoid.closure (A : Set ℤ)`. -/
theorem mem_closure_of_dixmier_le {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) (hgcd : A.gcd id = 1) {k r : ℕ}
    (hl : A.max' hA - 1 = (k : ℤ) * (#A - 2) + r) (hr : r ≤ #A - 3)
    {z : ℤ} (hz : (k : ℤ) * (A.max' hA - #A + r + 1) ≤ z) :
    z ∈ AddSubmonoid.closure (A : Set ℤ) := by
  have hmax := card_sub_one_le_max' hA hmin
  have hz_nn : 0 ≤ z := le_trans (dixmier_threshold_nonneg hA hcard hmin hl hr) hz
  set m := max (2 * k) (k + z.toNat)
  have hIcc := Icc_subset_nsmul_of_two_mul_le hA hcard hmin hgcd hl hr
    (le_max_left (2 * k) (k + z.toNat))
  refine nsmul_subset_closure A m z (hIcc (mem_Icc.mpr ⟨by linarith, ?_⟩))
  have hmk : (z.toNat : ℤ) ≤ ((m - k : ℕ) : ℤ) := by omega
  have hR_nn : 0 ≤ (k : ℤ) * ((#A : ℤ) - 1 - r) := by
    have : (0 : ℤ) ≤ (#A : ℤ) - 1 - r := by omega
    positivity
  have hz_eq : (z.toNat : ℤ) = z := by omega
  nlinarith

private lemma mem_closure_toNat_iff {A : Finset ℤ} (hnonneg : ∀ a ∈ A, 0 ≤ a) (n : ℕ) :
    n ∈ AddSubmonoid.closure ((A.image Int.toNat : Finset ℕ) : Set ℕ) ↔
      (n : ℤ) ∈ AddSubmonoid.closure (A : Set ℤ) := by
  have hmap : (A : Set ℤ) =
      (Nat.castAddMonoidHom ℤ) '' ((A.image Int.toNat : Finset ℕ) : Set ℕ) := by
    ext x; simp only [mem_coe, Set.mem_image, mem_image, Nat.coe_castAddMonoidHom]
    exact ⟨fun hx ↦ ⟨x.toNat, ⟨x, hx, rfl⟩, Int.toNat_of_nonneg (hnonneg x hx)⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ h ▸ (Int.toNat_of_nonneg (hnonneg a ha)).symm ▸ ha⟩
  rw [hmap, ← AddMonoidHom.map_mclosure, AddSubmonoid.mem_map]
  exact ⟨fun hn ↦ ⟨n, hn, rfl⟩, fun ⟨m, hm, hmn⟩ ↦ (Nat.cast_injective hmn) ▸ hm⟩

/-- The additive submonoid of `ℕ` generated by a normalized finite set `A : Finset ℤ` with
`3 ≤ #A`, `A.min' hA = 0`, and `A.gcd id = 1` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_toNat {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) (hgcd : A.gcd id = 1) :
    (AddSubmonoid.closure ((A.image Int.toNat : Finset ℕ) : Set ℕ)).IsNumericalSemigroup := by
  have hmax := card_sub_one_le_max' hA hmin
  set k := ((A.max' hA).toNat - 1) / (#A - 2); set r := ((A.max' hA).toNat - 1) % (#A - 2)
  have hdiv : k * (#A - 2) + r = (A.max' hA).toNat - 1 := by
    simpa only [mul_comm] using Nat.div_add_mod ((A.max' hA).toNat - 1) (#A - 2)
  have hr : r ≤ #A - 3 := by
    have := Nat.mod_lt ((A.max' hA).toNat - 1) (by omega : 0 < #A - 2); omega
  have hl : A.max' hA - 1 = (k : ℤ) * (#A - 2) + r := by
    have hdiv_z := congrArg (Nat.cast : ℕ → ℤ) hdiv
    have h1 : 1 ≤ (A.max' hA).toNat := by omega
    have h2 : 2 ≤ #A := by omega
    zify [h1, h2] at hdiv_z; omega
  rw [AddSubmonoid.isNumericalSemigroup_iff_exists_bound]
  refine ⟨((k : ℤ) * (A.max' hA - #A + r + 1)).toNat, fun n hn ↦ ?_⟩
  rw [mem_closure_toNat_iff (fun a ha ↦ hmin ▸ min'_le A a ha)]
  exact mem_closure_of_dixmier_le hA hcard hmin hgcd hl hr (by omega)

/-- **Dixmier's Frobenius Number Bound (1990, Theorem 3)**: for a normalized finite set of integers
`A : Finset ℤ` with `3 ≤ #A`, `A.min' hA = 0`, `A.gcd id = 1`, and
`A.max' hA - 1 = k * (#A - 2) + r` (`r ≤ #A - 3`), the numerical semigroup generated by
`A.image Int.toNat` satisfies
`numericalFrobenius ≤ (k : ℤ) * (A.max' hA - #A + r + 1) - 1`. -/
theorem numericalFrobenius_le_dixmier {A : Finset ℤ} (hA : A.Nonempty) (hcard : 3 ≤ #A)
    (hmin : A.min' hA = 0) (hgcd : A.gcd id = 1) {k r : ℕ}
    (hl : A.max' hA - 1 = (k : ℤ) * (#A - 2) + r) (hr : r ≤ #A - 3) :
    (AddSubmonoid.closure ((A.image Int.toNat : Finset ℕ) : Set ℕ)).numericalFrobenius ≤
      (k : ℤ) * (A.max' hA - #A + r + 1) - 1 := by
  set S := AddSubmonoid.closure ((A.image Int.toNat : Finset ℕ) : Set ℕ)
  set D := (k : ℤ) * (A.max' hA - #A + r + 1)
  have hS := isNumericalSemigroup_closure_toNat hA hcard hmin hgcd
  have hD_nn := dixmier_threshold_nonneg hA hcard hmin hl hr
  have hcond : S.numericalConductor ≤ D.toNat :=
    (AddSubmonoid.numericalConductor_le_iff hS).mpr fun n hn ↦ by
      rw [mem_closure_toNat_iff (fun a ha ↦ hmin ▸ min'_le A a ha)]
      exact mem_closure_of_dixmier_le hA hcard hmin hgcd hl hr (by omega)
  have hfrob := AddSubmonoid.numericalFrobenius_add_one S; omega

end Dixmier

/-! ### Concrete witness and simultaneous tightness -/

section Witnesses

private lemma witness_props (A : Finset ℤ) (hA_eq : A = {0, 3, 6, 8, 9}) :
    ∃ (hA : A.Nonempty),
      #A = 5 ∧ A.min' hA = 0 ∧ A.max' hA = 9 ∧ A.gcd id = 1 ∧
      #(2 • A) = min (A.max' hA).toNat (2 * #A - 3) + #A ∧
      2 * #(2 • A) = 2 * (A.max' hA).toNat + 2 * (#A - 1 - 2) + 2 ∧
      Icc (14 : ℤ) 22 ⊆ 4 • A ∧ (13 : ℤ) ∉ 4 • A ∧
      Icc (14 : ℤ) 54 ⊆ 6 • A ∧ (13 : ℤ) ∉ 6 • A ∧ (55 : ℤ) ∉ 6 • A ∧
      (AddSubmonoid.closure ((A.image Int.toNat : Finset ℕ) : Set ℕ)).numericalFrobenius = 13 := by
  have hA : A.Nonempty := ⟨0, by simp [hA_eq]⟩
  have hcard : #A = 5 := by simp [hA_eq]
  have hmin : A.min' hA = 0 := le_antisymm (min'_le A 0 (by simp [hA_eq]))
    (le_min' A hA 0 fun _ ha ↦ by simp only [hA_eq, mem_insert, mem_singleton] at ha; omega)
  have hmax : A.max' hA = 9 := le_antisymm
    (max'_le A hA 9 fun _ ha ↦ by simp only [hA_eq, mem_insert, mem_singleton] at ha; omega)
    (le_max' A 9 (by simp [hA_eq]))
  have hgcd : A.gcd id = 1 := by
    have hg_nn : 0 ≤ A.gcd id := Int.nonneg_of_normalize_eq_self normalize_gcd
    have hd1 : A.gcd id ∣ (1 : ℤ) := by
      have := dvd_sub (gcd_dvd (s := A) (f := id) (b := 9) (by simp [hA_eq]))
        (gcd_dvd (s := A) (f := id) (b := 8) (by simp [hA_eq]))
      norm_num at this; exact this
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd1) with h1 | hm1
    · exact h1
    · omega
  have h2A_eq : 2 • A = {0, 3, 6, 8, 9, 11, 12, 14, 15, 16, 17, 18} := by
    rw [two_nsmul]; ext x; simp only [hA_eq, mem_add, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl | rfl <;> omega
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, 0, by simp, rfl⟩
      · exact ⟨0, by simp, 3, by simp, rfl⟩
      · exact ⟨0, by simp, 6, by simp, rfl⟩
      · exact ⟨0, by simp, 8, by simp, rfl⟩
      · exact ⟨0, by simp, 9, by simp, rfl⟩
      · exact ⟨3, by simp, 8, by simp, rfl⟩
      · exact ⟨3, by simp, 9, by simp, rfl⟩
      · exact ⟨6, by simp, 8, by simp, rfl⟩
      · exact ⟨6, by simp, 9, by simp, rfl⟩
      · exact ⟨8, by simp, 8, by simp, rfl⟩
      · exact ⟨8, by simp, 9, by simp, rfl⟩
      · exact ⟨9, by simp, 9, by simp, rfl⟩
  have h2A : #(2 • A) = 12 := by rw [h2A_eq]; simp
  have hl : A.max' hA - 1 = (2 : ℕ) * (#A - 2) + (2 : ℕ) := by rw [hmax, hcard]; norm_num
  have hr : (2 : ℕ) ≤ #A - 3 := by omega
  have hIcc4 : Icc (14 : ℤ) 22 ⊆ 4 • A := by
    have h := Icc_subset_nsmul_of_two_mul_le hA (by omega) hmin hgcd hl hr (m := 4) (by omega)
    rw [hmax, hcard] at h
    norm_num at h
    exact h
  set S := AddSubmonoid.closure ((A.image Int.toNat : Finset ℕ) : Set ℕ)
  have h13_notS : 13 ∉ S := fun h13 ↦ by
    have hinv : ∀ n ∈ S, n % 3 = 0 ∨ (8 ≤ n ∧ n % 3 = 2) ∨ 16 ≤ n := fun n hn ↦ by
      refine AddSubmonoid.closure_induction (motive := fun n _ ↦
        n % 3 = 0 ∨ (8 ≤ n ∧ n % 3 = 2) ∨ 16 ≤ n) ?_ (Or.inl rfl) (fun _ _ _ _ _ _ ↦ by omega) hn
      intro x hx
      have hEq : A.image Int.toNat = ({0, 3, 6, 8, 9} : Finset ℕ) := by simp [hA_eq]
      rw [mem_coe, hEq] at hx; simp only [mem_insert, mem_singleton] at hx; omega
    have := hinv 13 h13; omega
  have h13_notZ : ((13 : ℕ) : ℤ) ∉ AddSubmonoid.closure (A : Set ℤ) :=
    (mem_closure_toNat_iff (fun a ha ↦ hmin ▸ min'_le A a ha) 13).not.mp h13_notS
  have h13_not4 : (13 : ℤ) ∉ 4 • A := fun h ↦ h13_notZ (nsmul_subset_closure A 4 13 h)
  have h13_not6 : (13 : ℤ) ∉ 6 • A := fun h ↦ h13_notZ (nsmul_subset_closure A 6 13 h)
  have h55_not6 : (55 : ℤ) ∉ 6 • A := fun h ↦ by
    have := mem_Icc.mp (nsmul_subset_Icc (subset_Icc_of_min'_eq_zero hA hmin) 6 h)
    rw [hmax] at this; omega
  have hIcc6 : Icc (14 : ℤ) 54 ⊆ 6 • A := by
    obtain ⟨a, ha⟩ := exists_Icc_subset_nsmul_of_three_mul_le hA (by omega) hmin hgcd hl hr
      (m := 6) (by omega)
    rw [hmax, hcard] at ha
    have ha' : Icc a (a + 40) ⊆ 6 • A := by
      norm_num at ha
      rwa [(by ring : a + 36 + 4 = a + 40)] at ha
    have ha_ge0 : 0 ≤ a := (mem_Icc.mp (nsmul_subset_Icc (subset_Icc_of_min'_eq_zero hA hmin) 6
      (ha' (mem_Icc.mpr ⟨le_rfl, by omega⟩)))).1
    have ha_le14 : a ≤ 14 := by
      have := mem_Icc.mp (nsmul_subset_Icc (subset_Icc_of_min'_eq_zero hA hmin) 6
        (ha' (mem_Icc.mpr ⟨by omega, le_rfl⟩)))
      rw [hmax] at this; omega
    have ha_ge14 : 14 ≤ a := by
      by_contra hlt; exact h13_not6 (ha' (mem_Icc.mpr ⟨by omega, by omega⟩))
    rw [(by omega : a = 14)] at ha'
    rwa [(by norm_num : (14 : ℤ) + 40 = 54)] at ha'
  have hfrob : S.numericalFrobenius = 13 :=
    (AddSubmonoid.numericalFrobenius_eq_natCast_iff S 13).mpr ⟨h13_notS, fun n hn ↦
      (mem_closure_toNat_iff (fun a ha ↦ hmin ▸ min'_le A a ha) n).mpr
        (mem_closure_of_dixmier_le hA (by omega) hmin hgcd hl hr (by rw [hmax, hcard]; omega))⟩
  refine ⟨hA, hcard, hmin, hmax, hgcd, ?_, ?_, hIcc4, h13_not4, hIcc6, h13_not6, h55_not6, hfrob⟩
  · rw [h2A, hmax, hcard]; norm_num
  · rw [h2A, hmax, hcard]; norm_num

/-- Simultaneous sharpness and non-vacuity witness on `A = {0, 3, 6, 8, 9}` (`#A = 5`, `l = 9`,
`k = 2`, `r = 2`): achieves exact equality in Freiman's `(3n - 3)`-theorem (`#(2 • A) = 12`),
Lev's telescoped bound (`2 * #(2 • A) = 24`), Lev's Theorem 1 left endpoint (`Icc 14 22 ⊆ 4 • A`,
`13 ∉ 4 • A`), Lev's Theorem 3(ii) maximal block length at `m = 6` (`Icc 14 54 ⊆ 6 • A`,
`13 ∉ 6 • A`, `55 ∉ 6 • A`), and Dixmier's Frobenius bound (`numericalFrobenius = 13`). -/
theorem exists_freiman_lev_dixmier_sharp_witness :
    ∃ (A : Finset ℤ) (hA : A.Nonempty),
      #A = 5 ∧ A.min' hA = 0 ∧ A.max' hA = 9 ∧ A.gcd id = 1 ∧
      #(2 • A) = min (A.max' hA).toNat (2 * #A - 3) + #A ∧
      2 * #(2 • A) = 2 * (A.max' hA).toNat + 2 * (#A - 1 - 2) + 2 ∧
      Icc (14 : ℤ) 22 ⊆ 4 • A ∧ (13 : ℤ) ∉ 4 • A ∧
      Icc (14 : ℤ) 54 ⊆ 6 • A ∧ (13 : ℤ) ∉ 6 • A ∧ (55 : ℤ) ∉ 6 • A ∧
      (AddSubmonoid.closure ((A.image Int.toNat : Finset ℕ) : Set ℕ)).numericalFrobenius = 13 :=
  ⟨{0, 3, 6, 8, 9}, witness_props {0, 3, 6, 8, 9} rfl⟩

end Witnesses

end Finset
