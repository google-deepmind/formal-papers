module

public import PaperLib.Combinatorics.MenonDifferenceSet.Defs
public import PaperLib.Combinatorics.MenonDifferenceSet.GroupClassification
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.Combinatorics.DifferenceSet.DillonDihedral
import PaperLib.NumberTheory.Cyclotomic.PrimePowerNorm
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Menon-Quotient Character Obstructions and Excluded Cyclic-Sylow Families ($G_1, G_2, G_3, G_5$)

This module develops shared quotient-convolution, dihedral-dichotomy, and $V_4$/$C_4$ character-sum
obstruction tools for Menon difference sets of order $4p^2$ ($p \ge 5$ prime) under
`Finset.MenonQuotient`, and proves the nonexistence of Menon difference sets in the four excluded
cyclic-Sylow-$p$ Iiams families $G_1(p)$, $G_2(p)$, $G_3(p)$, and $G_5(p)$. All proofs use
standard Lean axioms.

## Main declarations

- `Finset.MenonQuotient.exists_menon_sub_of_menon`,
  `Finset.MenonQuotient.fiberCount`,
  `Finset.MenonQuotient.fiberCount_add_conv_of_menon`,
  `Finset.MenonQuotient.char_normSq_of_conv`,
  `Finset.MenonQuotient.dihedral_fiber_conv_of_menon`,
  `Finset.MenonQuotient.dihedral_char_dichotomy`,
  `Finset.MenonQuotient.v4_coset_sizes_of_conv`,
  `Finset.MenonQuotient.c4_coset_sizes_of_conv`,
  `Finset.MenonQuotient.not_two_mul_charSum_eq_prime_mul_pow`,
  `Finset.MenonQuotient.v4_four_charSum_unique`,
  `Finset.MenonQuotient.false_of_charSum_eq_and_bounds`.
- `Finset.not_exists_isMenonDifferenceSet_iiamsG1`,
  `Finset.not_exists_isMenonDifferenceSet_iiamsG2`,
  `Finset.not_exists_isMenonDifferenceSet_iiamsG3`,
  `Finset.not_exists_isMenonDifferenceSet_iiamsG5`.

## Formalization notes

None.

## References

* Stephen P. Humphries, Nathan L. Nicholson, *Difference sets disjoint from a subgroup II:
  groups of order $4p^2$*, arXiv:2103.09892 (2021) (source licensed under CC BY 4.0).
-/
public section

namespace Finset

open PresentedGroup PaperLib.GroupTheory PaperLib.Combinatorics.MenonDifferenceSet

/-! ### Section 1: Shared Menon-Reduction, Quotient, Dihedral, and Character-Sum Helpers -/

namespace MenonQuotient

section SharedHelpers

/-- Shared Menon-quotient helper `exists_menon_sub_of_menon`. -/
theorem exists_menon_sub_of_menon {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hcard : Fintype.card G = 4 * p ^ 2)
    {D : Finset G} (hD : D.IsMenonDifferenceSet) :
    ∃ E : Finset G, E.IsMulDifferenceSet (4 * p ^ 2) (2 * p ^ 2 - p) (p ^ 2 - p) := by
  rcases (isMenonDifferenceSet_iff_of_card_eq hcard).mp hD with h | h
  · exact ⟨D, h⟩
  · exact ⟨univ \ D, (isMulDifferenceSet_univ_sdiff_menon_sub_iff hp.pos).mpr h⟩

/-- Fiber count `h ↦ #{g ∈ D | φ g = h}` as an integer function on `H`. -/
def fiberCount {G H : Type*} [DecidableEq H] (φ : G → H) (D : Finset G) (h : H) : ℤ :=
  #((D.filter fun g ↦ φ g = h))

/-- Definitional unfolding of `fiberCount`. -/
theorem fiberCount_def {G H : Type*} [DecidableEq H] (φ : G → H) (D : Finset G) (h : H) :
    fiberCount φ D h = #((D.filter fun g ↦ φ g = h)) := by rfl

/-- Shared Menon-quotient helper `fiberCount_nonneg`. -/
theorem fiberCount_nonneg {G H : Type*} [DecidableEq H] (φ : G → H) (D : Finset G) (h : H) :
    0 ≤ fiberCount φ D h :=
  Int.natCast_nonneg _

/-- Shared Menon-quotient helper `fiberCount_le_card_fiber`. -/
theorem fiberCount_le_card_fiber {G H : Type*} [Fintype G] [DecidableEq H]
    (φ : G → H) (D : Finset G) (h : H) :
    fiberCount φ D h ≤ #((univ : Finset G).filter fun g ↦ φ g = h) := by
  rw [fiberCount_def]; exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ D))

/-- Shared Menon-quotient helper `sum_fiberCount`. -/
theorem sum_fiberCount {G H : Type*} [Fintype H] [DecidableEq H]
    (φ : G → H) (D : Finset G) :
    ∑ h : H, fiberCount φ D h = #D := by
  have h := card_eq_sum_card_fiberwise (f := φ) (s := D) (t := (univ : Finset H))
    (fun _ _ ↦ mem_univ _)
  simp only [fiberCount_def]; exact_mod_cast h.symm

private lemma mulDiffCount_fiber_sum {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (φ : G →* H) (D : Finset G) (h : H) :
    ∑ y : H, fiberCount φ D (h * y) * fiberCount φ D y =
      ∑ g ∈ (univ : Finset G).filter fun g ↦ φ g = h, (mulDiffCount D D g : ℤ) := by
  have hnat : ∑ y : H, #(D.filter fun a ↦ φ a = h * y) * #(D.filter fun b ↦ φ b = y) =
      ∑ g ∈ (univ : Finset G).filter fun g ↦ φ g = h, mulDiffCount D D g := by
    have hlhs : ∑ y : H, #(D.filter fun a ↦ φ a = h * y) * #(D.filter fun b ↦ φ b = y) =
        #((D ×ˢ D).filter fun q ↦ φ (q.1 * q.2⁻¹) = h) := by
      have hfib := card_eq_sum_card_fiberwise (f := fun q : G × G ↦ φ q.2)
        (s := (D ×ˢ D).filter fun q ↦ φ (q.1 * q.2⁻¹) = h) (t := (univ : Finset H))
        (fun _ _ ↦ mem_univ _)
      rw [hfib]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [← card_product]
      refine card_bij (fun q _ ↦ q) ?_ (fun _ _ _ _ hq ↦ hq) ?_
      · rintro ⟨a, b⟩ hq
        rw [mem_product, mem_filter, mem_filter] at hq
        rw [mem_filter, mem_filter, mem_product]
        exact ⟨⟨⟨hq.1.1, hq.2.1⟩, by rw [map_mul, map_inv, hq.1.2, hq.2.2, mul_inv_cancel_right]⟩,
          hq.2.2⟩
      · rintro ⟨a, b⟩ hq
        rw [mem_filter, mem_filter, mem_product] at hq
        refine ⟨(a, b), mem_product.mpr ⟨mem_filter.mpr ⟨hq.1.1.1, ?_⟩,
          mem_filter.mpr ⟨hq.1.1.2, hq.2⟩⟩, rfl⟩
        have h1 := hq.1.2
        rw [map_mul, map_inv, hq.2] at h1
        exact eq_mul_of_mul_inv_eq h1
    have hrhs : ∑ g ∈ (univ : Finset G).filter fun g ↦ φ g = h, mulDiffCount D D g =
        #((D ×ˢ D).filter fun q ↦ φ (q.1 * q.2⁻¹) = h) := by
      have hfib := card_eq_sum_card_fiberwise (f := fun q : G × G ↦ q.1 * q.2⁻¹)
        (s := (D ×ˢ D).filter fun q ↦ φ (q.1 * q.2⁻¹) = h)
        (t := (univ : Finset G).filter fun g ↦ φ g = h)
        (fun q hq ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩)
      rw [hfib]
      refine sum_congr rfl fun g hg ↦ ?_
      rw [mulDiffCount_def]
      congr 1; ext q
      simp only [mem_filter]
      exact ⟨fun hq ↦ ⟨⟨hq.1, hq.2 ▸ (mem_filter.mp hg).2⟩, hq.2⟩, fun hq ↦ ⟨hq.1.1, hq.2⟩⟩
    exact hlhs.trans hrhs.symm
  simp only [fiberCount_def]; exact_mod_cast hnat

/-- Convolution identity for `fiberCount φ D` when `D` is a Menon `(4p^2, 2p^2-p, p^2-p)`-DS and
`φ : G →* H` has constant fiber size `m`. -/
theorem fiberCount_conv_of_menon {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] {p m : ℕ} (hp : p.Prime)
    {D : Finset G} (hD : D.IsMulDifferenceSet (4 * p ^ 2) (2 * p ^ 2 - p) (p ^ 2 - p))
    (φ : G →* H) (hfib : ∀ h : H, #((univ : Finset G).filter fun g ↦ φ g = h) = m) (h : H) :
    ∑ y : H, fiberCount φ D (h * y) * fiberCount φ D y =
      (if h = 1 then (p : ℤ) ^ 2 else 0) + (m : ℤ) * ((p : ℤ) ^ 2 - p) := by
  have hp2 : p ≤ p ^ 2 := by nlinarith [hp.two_le]
  have hsum := mulDiffCount_fiber_sum φ D h
  rw [hsum]
  by_cases hh : h = 1
  · subst hh
    have h1mem : (1 : G) ∈ (univ : Finset G).filter fun g ↦ φ g = 1 :=
      mem_filter.mpr ⟨mem_univ _, map_one φ⟩
    rw [← add_sum_erase _ _ h1mem, mulDiffCount_self_one, hD.card]
    have herase : ∑ g ∈ ((univ : Finset G).filter fun g ↦ φ g = 1).erase 1,
        (mulDiffCount D D g : ℤ) =
        ∑ _g ∈ ((univ : Finset G).filter fun g ↦ φ g = 1).erase 1, ((p ^ 2 - p : ℕ) : ℤ) :=
      sum_congr rfl fun g hg ↦ by rw [hD.mulDiffCount_eq (ne_of_mem_erase hg)]
    rw [herase, sum_const, card_erase_of_mem h1mem, hfib 1, nsmul_eq_mul]
    have hm1 : 1 ≤ m := by rw [← hfib 1]; exact card_pos.mpr ⟨1, h1mem⟩
    have h2p : p ≤ 2 * p ^ 2 := by nlinarith
    simp only [ite_true]
    zify [hp2, hm1, h2p]; ring
  · rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hh, zero_add]
    have hconst : ∑ g ∈ (univ : Finset G).filter fun g ↦ φ g = h, (mulDiffCount D D g : ℤ) =
        ∑ _g ∈ (univ : Finset G).filter fun g ↦ φ g = h, ((p ^ 2 - p : ℕ) : ℤ) :=
      sum_congr rfl fun g hg ↦ by
        have hg1 : g ≠ 1 := fun h1 ↦ hh (by rw [← (mem_filter.mp hg).2, h1, map_one])
        rw [hD.mulDiffCount_eq hg1]
    rw [hconst, sum_const, hfib h, nsmul_eq_mul]
    have hcast : ((p ^ 2 - p : ℕ) : ℤ) = (p : ℤ) ^ 2 - p := by zify [hp2]
    rw [hcast]

/-- Additive-group version of `fiberCount_conv_of_menon` for `φ : G →* Multiplicative A`. -/
theorem fiberCount_add_conv_of_menon {G A : Type*} [Group G] [AddGroup A] [Fintype G]
    [Fintype A] [DecidableEq G] [DecidableEq A] {p m : ℕ} (hp : p.Prime)
    {D : Finset G} (hD : D.IsMulDifferenceSet (4 * p ^ 2) (2 * p ^ 2 - p) (p ^ 2 - p))
    (φ : G →* Multiplicative A)
    (hfib : ∀ a : A, #((univ : Finset G).filter fun g ↦ Multiplicative.toAdd (φ g) = a) = m) :
    let f : A → ℤ := fun a ↦ fiberCount (fun g ↦ Multiplicative.toAdd (φ g)) D a
    (∀ a : A, 0 ≤ f a ∧ f a ≤ m) ∧
    (∑ a : A, f a = 2 * (p : ℤ) ^ 2 - p) ∧
    (∀ h : A, ∑ y : A, f (h + y) * f y =
      (if h = 0 then (p : ℤ) ^ 2 else 0) + (m : ℤ) * ((p : ℤ) ^ 2 - p)) := by
  have hp2 : p ≤ p ^ 2 := by nlinarith [hp.two_le]
  have hfib' : ∀ a : Multiplicative A, #((univ : Finset G).filter fun g ↦ φ g = a) = m := by
    intro a
    convert hfib (Multiplicative.toAdd a) using 2
    ext g; simp [Multiplicative.toAdd.injective.eq_iff]
  refine ⟨fun a ↦ ⟨fiberCount_nonneg _ _ _, ?_⟩, ?_, fun h ↦ ?_⟩
  · exact (fiberCount_le_card_fiber _ D a).trans (by rw [hfib a])
  · rw [sum_fiberCount, hD.card]; have h2p : p ≤ 2 * p ^ 2 := by nlinarith
    zify [h2p]
  · have hconv := fiberCount_conv_of_menon hp hD φ hfib' (Multiplicative.ofAdd h)
    have hrew : ∑ y : Multiplicative A,
          fiberCount φ D (Multiplicative.ofAdd h * y) * fiberCount φ D y =
        ∑ y : A, fiberCount (fun g ↦ Multiplicative.toAdd (φ g)) D (h + y) *
          fiberCount (fun g ↦ Multiplicative.toAdd (φ g)) D y := by
      refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun y ↦ ?_
      rfl
    rw [hrew] at hconv
    simpa [Multiplicative.ofAdd.injective.eq_iff] using hconv

/-- General additive-character norm-squared identity from a constant-off-zero convolution. -/
theorem char_normSq_of_conv {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (f : A → ℤ) (c : ℤ) (p : ℕ)
    (hconv : ∀ h : A, ∑ y : A, f (h + y) * f y = (if h = 0 then (p : ℤ) ^ 2 else 0) + c)
    (χ : A → ℂ) (hχ0 : χ 0 = 1) (hχadd : ∀ a b : A, χ (a + b) = χ a * χ b)
    (hχneg : ∀ a : A, χ (-a) = star (χ a)) (hχsum : ∑ a : A, χ a = 0) :
    ‖∑ x : A, (f x : ℂ) * χ x‖ ^ 2 = (p : ℝ) ^ 2 := by
  let S : ℂ := ∑ x : A, (f x : ℂ) * χ x
  have hmul : S * star S = ((p : ℂ) ^ 2) := by
    have hstar : star S = ∑ y : A, (f y : ℂ) * χ (-y) := by
      simp only [S, star_sum, star_mul', Complex.star_def, map_intCast]
      exact sum_congr rfl fun y _ ↦ by rw [← Complex.star_def, ← hχneg y, mul_comm]
    calc S * star S
      _ = ∑ x : A, ∑ y : A, ((f x * f y : ℤ) : ℂ) * χ (x - y) := by
          rw [hstar, sum_mul]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ ↦ ?_
          rw [sub_eq_add_neg, hχadd]; push_cast; ring
      _ = ∑ y : A, ∑ x : A, ((f x * f y : ℤ) : ℂ) * χ (x - y) := sum_comm
      _ = ∑ y : A, ∑ h : A, ((f (h + y) * f y : ℤ) : ℂ) * χ h := by
          refine sum_congr rfl fun y _ ↦
            Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ by simp
      _ = ∑ h : A, (∑ y : A, ((f (h + y) * f y : ℤ) : ℂ)) * χ h := by
          rw [sum_comm]; exact sum_congr rfl fun h _ ↦ (sum_mul _ _ _).symm
      _ = ∑ h : A, ((((if h = 0 then (p : ℤ) ^ 2 else 0) + c : ℤ) : ℂ)) * χ h := by
          refine sum_congr rfl fun h _ ↦ ?_
          rw [← Int.cast_sum, hconv h]
      _ = (p : ℂ) ^ 2 * χ 0 + (c : ℂ) * ∑ h : A, χ h := by
          simp only [Int.cast_add, add_mul, sum_add_distrib, ← mul_sum]
          congr 1
          rw [sum_eq_single (0 : A) (fun h _ hh ↦ by simp [hh]) (fun h ↦ absurd (mem_univ _) h)]
          simp
      _ = (p : ℂ) ^ 2 := by rw [hχ0, hχsum, mul_one, mul_zero, add_zero]
  have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hcast : ((‖S‖ ^ 2 : ℝ) : ℂ) = (((p : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [hnorm, hmul]; push_cast; rfl
  exact Complex.ofReal_injective hcast

/-- Standard character helpers for `ζ : ℂ` with `IsPrimitiveRoot ζ n`. -/
theorem zmod_pow_add' {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (a b : ZMod n) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) n]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

/-- Shared Menon-quotient helper `zmod_pow_neg_eq_star`. -/
theorem zmod_pow_neg_eq_star {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (a : ZMod n) :
    ζ ^ (-a).val = star (ζ ^ a.val) := by
  have hnorm : ‖ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (NeZero.ne n)).mp (by rw [← norm_pow, hζ, norm_one])
  have h1 : ζ ^ a.val * star (ζ ^ a.val) = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', norm_pow, hnorm, one_pow]; norm_num
  have h2 : ζ ^ a.val * ζ ^ (-a).val = 1 := by
    rw [← zmod_pow_add' hζ, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hne : ζ ^ a.val ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at h1)
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

/-- Shared Menon-quotient helper `zmod_sum_pow_zero`. -/
theorem zmod_sum_pow_zero {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (hn : 1 < n) : ∑ a : ZMod n, ζ ^ a.val = 0 := by
  have hmul : ζ * ∑ a : ZMod n, ζ ^ a.val = ∑ a : ZMod n, ζ ^ a.val := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun a ↦ ?_
    change ζ * ζ ^ a.val = ζ ^ (a + 1).val
    rw [zmod_pow_add' hζ.pow_eq_one, (ZMod.val_eq_one hn 1).mpr rfl, pow_one, mul_comm]
  have hne : ζ ≠ 1 := fun h1 ↦ by
    have hdvd := hζ.dvd_of_pow_eq_one 1 (by simpa using h1)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  exact (mul_eq_zero.mp (show (ζ - 1) * ∑ a : ZMod n, ζ ^ a.val = 0 by
    rw [sub_mul, one_mul, hmul, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- Dihedral quotient convolution identity: for `φ : G →* GeneralizedDihedral (Multiplicative A)`
with constant fiber size `m`, the rotation and reflection fiber counts `a, b : A → ℤ` satisfy
`a * a⁻¹ + b * b⁻¹ = p^2 δ_0 + m(p^2 - p)` and `2 (a * b) = m(p^2 - p)`. -/
theorem dihedral_fiber_conv_of_menon {G A : Type*} [Group G] [AddCommGroup A]
    [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A] {p m : ℕ} (hp : p.Prime)
    {D : Finset G} (hD : D.IsMulDifferenceSet (4 * p ^ 2) (2 * p ^ 2 - p) (p ^ 2 - p))
    (φ : G →* GeneralizedDihedral (Multiplicative A))
    (hfib : ∀ h : GeneralizedDihedral (Multiplicative A),
      #((univ : Finset G).filter fun g ↦ φ g = h) = m) :
    let a : A → ℤ := fun x ↦ fiberCount φ D (GeneralizedDihedral.rot (Multiplicative.ofAdd x))
    let b : A → ℤ := fun x ↦ fiberCount φ D (GeneralizedDihedral.refl (Multiplicative.ofAdd x))
    (∀ x : A, 0 ≤ a x ∧ a x ≤ m ∧ 0 ≤ b x ∧ b x ≤ m) ∧
    (∑ x : A, a x + ∑ x : A, b x = 2 * (p : ℤ) ^ 2 - p) ∧
    (∀ h : A, ∑ y : A, (a (h + y) * a y + b (h + y) * b y) =
      (if h = 0 then (p : ℤ) ^ 2 else 0) + (m : ℤ) * ((p : ℤ) ^ 2 - p)) ∧
    (∀ h : A, 2 * ∑ y : A, a (h - y) * b y = (m : ℤ) * ((p : ℤ) ^ 2 - p)) := by
  have hp2 : p ≤ p ^ 2 := by nlinarith [hp.two_le]
  let a : A → ℤ := fun x ↦ fiberCount φ D (GeneralizedDihedral.rot (Multiplicative.ofAdd x))
  let b : A → ℤ := fun x ↦ fiberCount φ D (GeneralizedDihedral.refl (Multiplicative.ofAdd x))
  have hsum_dih : ∀ f : GeneralizedDihedral (Multiplicative A) → ℤ,
      ∑ y : GeneralizedDihedral (Multiplicative A), f y =
        ∑ x : A, f (GeneralizedDihedral.rot (Multiplicative.ofAdd x)) +
          ∑ x : A, f (GeneralizedDihedral.refl (Multiplicative.ofAdd x)) := fun f ↦ by
    let e : A ⊕ A ≃ GeneralizedDihedral (Multiplicative A) :=
      { toFun := Sum.elim (fun x ↦ GeneralizedDihedral.rot (Multiplicative.ofAdd x))
          (fun x ↦ GeneralizedDihedral.refl (Multiplicative.ofAdd x))
        invFun := fun g ↦ if Multiplicative.toAdd g.right = 0 then
          Sum.inl (Multiplicative.toAdd g.left) else Sum.inr (Multiplicative.toAdd g.left)
        left_inv := fun s ↦ by
          cases s <;>
            simp [GeneralizedDihedral.left_rot, GeneralizedDihedral.right_rot,
              GeneralizedDihedral.left_refl, GeneralizedDihedral.right_refl]
        right_inv := fun g ↦ by
          rcases GeneralizedDihedral.eq_rot_or_refl g with ⟨x, rfl⟩ | ⟨x, rfl⟩
          · simp
          · simp [GeneralizedDihedral.left_refl, GeneralizedDihedral.right_refl] }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl
  refine ⟨fun x ↦ ⟨fiberCount_nonneg _ _ _, (fiberCount_le_card_fiber _ D _).trans (by rw [hfib]),
      fiberCount_nonneg _ _ _, (fiberCount_le_card_fiber _ D _).trans (by rw [hfib])⟩,
    ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have htot := sum_fiberCount φ D
    have h2p : p ≤ 2 * p ^ 2 := by nlinarith
    rw [hsum_dih, hD.card] at htot; zify [h2p] at htot; exact htot
  · have hconv := fiberCount_conv_of_menon hp hD φ hfib
      (GeneralizedDihedral.rot (Multiplicative.ofAdd h))
    rw [hsum_dih] at hconv
    have hite : (if GeneralizedDihedral.rot (Multiplicative.ofAdd h) = 1 then (p : ℤ) ^ 2 else 0) =
        (if h = 0 then (p : ℤ) ^ 2 else 0) := by
      congr 1; exact propext (by
        rw [← GeneralizedDihedral.rot_one, GeneralizedDihedral.rot_inj]
        exact ofAdd_eq_one)
    rw [hite] at hconv
    rw [sum_add_distrib]
    simpa only [GeneralizedDihedral.rot_mul_rot, GeneralizedDihedral.rot_mul_refl,
      ← ofAdd_add] using hconv
  · have hconv := fiberCount_conv_of_menon hp hD φ hfib
      (GeneralizedDihedral.refl (Multiplicative.ofAdd h))
    rw [hsum_dih] at hconv
    have hne : GeneralizedDihedral.refl (Multiplicative.ofAdd h) ≠ 1 := by
      rw [← GeneralizedDihedral.rot_one]; exact GeneralizedDihedral.refl_ne_rot _ _
    rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hne, zero_add] at hconv
    have h1 : ∑ x : A, fiberCount φ D (GeneralizedDihedral.refl (Multiplicative.ofAdd h) *
          GeneralizedDihedral.rot (Multiplicative.ofAdd x)) * a x =
        ∑ y : A, a (h - y) * b y := by
      refine Fintype.sum_equiv (Equiv.subLeft h) _ _ fun x ↦ ?_
      change fiberCount φ D (GeneralizedDihedral.refl (Multiplicative.ofAdd h) *
        GeneralizedDihedral.rot (Multiplicative.ofAdd x)) * a x = a (h - (h - x)) * b (h - x)
      rw [GeneralizedDihedral.refl_mul_rot, ← ofAdd_neg, ← ofAdd_add, sub_sub_cancel,
        ← sub_eq_add_neg, mul_comm]
    have h2 : ∑ x : A, fiberCount φ D (GeneralizedDihedral.refl (Multiplicative.ofAdd h) *
          GeneralizedDihedral.refl (Multiplicative.ofAdd x)) * b x =
        ∑ y : A, a (h - y) * b y := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [GeneralizedDihedral.refl_mul_refl, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
    dsimp only [a, b] at h1 h2; rw [h1, h2] at hconv; linarith

/-- Character-sum dichotomy for dihedral quotients: for any nontrivial character `χ` of `A`,
`‖X‖^2 + ‖Y‖^2 = p^2` and `X * Y = 0`. -/
theorem dihedral_char_dichotomy {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (a b : A → ℤ) (c : ℤ) (p : ℕ)
    (hrot : ∀ h : A, ∑ y : A, (a (h + y) * a y + b (h + y) * b y) =
      (if h = 0 then (p : ℤ) ^ 2 else 0) + c)
    (hrefl : ∀ h : A, 2 * ∑ y : A, a (h - y) * b y = c)
    (χ : A → ℂ) (hχ0 : χ 0 = 1) (hχadd : ∀ x y : A, χ (x + y) = χ x * χ y)
    (hχneg : ∀ x : A, χ (-x) = star (χ x)) (hχsum : ∑ x : A, χ x = 0) :
    ‖∑ x : A, (a x : ℂ) * χ x‖ ^ 2 + ‖∑ x : A, (b x : ℂ) * χ x‖ ^ 2 = (p : ℝ) ^ 2 ∧
    (∑ x : A, (a x : ℂ) * χ x) * (∑ x : A, (b x : ℂ) * χ x) = 0 := by
  let X : ℂ := ∑ x : A, (a x : ℂ) * χ x
  let Y : ℂ := ∑ x : A, (b x : ℂ) * χ x
  have hXY : X * Y = 0 := by
    have h2 : (2 : ℂ) * (X * Y) = 0 := by
      calc (2 : ℂ) * (X * Y)
        _ = ∑ x : A, ∑ y : A, (2 : ℂ) * ((a x * b y : ℤ) : ℂ) * χ (x + y) := by
            rw [sum_mul, mul_sum]
            refine sum_congr rfl fun x _ ↦ ?_
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun y _ ↦ ?_
            rw [hχadd]; push_cast; ring
        _ = ∑ y : A, ∑ x : A, (2 : ℂ) * ((a x * b y : ℤ) : ℂ) * χ (x + y) := sum_comm
        _ = ∑ y : A, ∑ h : A, (2 : ℂ) * ((a (h - y) * b y : ℤ) : ℂ) * χ h := by
            refine sum_congr rfl fun y _ ↦
              Fintype.sum_equiv (Equiv.addRight y) _ _ fun x ↦ by simp
        _ = ∑ h : A, (((2 * ∑ y : A, a (h - y) * b y : ℤ) : ℂ)) * χ h := by
            rw [sum_comm]
            refine sum_congr rfl fun h _ ↦ ?_
            push_cast [mul_sum, sum_mul]
            exact sum_congr rfl fun y _ ↦ by ring
        _ = (c : ℂ) * ∑ h : A, χ h := by
            simp_rw [hrefl]; rw [← mul_sum]
        _ = 0 := by rw [hχsum, mul_zero]
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hsum_sq : X * star X + Y * star Y = (p : ℂ) ^ 2 := by
    have hstar : ∀ (f : A → ℤ),
        (∑ x : A, (f x : ℂ) * χ x) * star (∑ x : A, (f x : ℂ) * χ x) =
          ∑ h : A, (∑ y : A, ((f (h + y) * f y : ℤ) : ℂ)) * χ h := fun f ↦ by
      have hs : star (∑ x : A, (f x : ℂ) * χ x) = ∑ y : A, (f y : ℂ) * χ (-y) := by
        simp only [star_sum, star_mul', Complex.star_def, map_intCast]
        exact sum_congr rfl fun y _ ↦ by rw [← Complex.star_def, ← hχneg y, mul_comm]
      calc _ = ∑ x : A, ∑ y : A, ((f x * f y : ℤ) : ℂ) * χ (x - y) := by
              rw [hs, sum_mul]; refine sum_congr rfl fun x _ ↦ ?_
              rw [mul_sum]; refine sum_congr rfl fun y _ ↦ ?_
              rw [sub_eq_add_neg, hχadd]; push_cast; ring
        _ = ∑ y : A, ∑ x : A, ((f x * f y : ℤ) : ℂ) * χ (x - y) := sum_comm
        _ = ∑ y : A, ∑ h : A, ((f (h + y) * f y : ℤ) : ℂ) * χ h :=
              sum_congr rfl fun y _ ↦ Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ by simp
        _ = _ := by rw [sum_comm]; exact sum_congr rfl fun h _ ↦ (sum_mul _ _ _).symm
    calc X * star X + Y * star Y
      _ = ∑ h : A, (∑ y : A, ((a (h + y) * a y + b (h + y) * b y : ℤ) : ℂ)) * χ h := by
          rw [hstar a, hstar b, ← sum_add_distrib]
          refine sum_congr rfl fun h _ ↦ ?_
          rw [← add_mul, ← sum_add_distrib]
          congr 1; exact sum_congr rfl fun y _ ↦ by push_cast; ring
      _ = ∑ h : A, ((((if h = 0 then (p : ℤ) ^ 2 else 0) + c : ℤ) : ℂ)) * χ h := by
          refine sum_congr rfl fun h _ ↦ by rw [← Int.cast_sum, hrot h]
      _ = (p : ℂ) ^ 2 * χ 0 + (c : ℂ) * ∑ h : A, χ h := by
          simp only [Int.cast_add, add_mul, sum_add_distrib, ← mul_sum]
          congr 1
          rw [sum_eq_single (0 : A) (fun h _ hh ↦ by simp [hh]) (fun h ↦ absurd (mem_univ _) h)]
          simp
      _ = (p : ℂ) ^ 2 := by rw [hχ0, hχsum, mul_one, mul_zero, add_zero]
  have hnorm : ((‖X‖ ^ 2 + ‖Y‖ ^ 2 : ℝ) : ℂ) = (((p : ℝ) ^ 2 : ℝ) : ℂ) := by
    have hX : ((‖X‖ ^ 2 : ℝ) : ℂ) = X * star X := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hY : ((‖Y‖ ^ 2 : ℝ) : ℂ) = Y * star Y := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [Complex.ofReal_add, hX, hY, hsum_sq]; push_cast; rfl
  exact ⟨Complex.ofReal_injective hnorm, hXY⟩

/-- Quotient coset-size identity on `ZMod 2 × ZMod 2`: each coset size `s` satisfies
`2 * s = p ^ 2 + p` or `2 * s = p ^ 2 - p`. -/
theorem v4_coset_sizes_of_conv {p : ℕ} (hp_odd : Odd p) (f : ZMod 2 × ZMod 2 → ℤ)
    (hsum : ∑ q : ZMod 2 × ZMod 2, f q = 2 * (p : ℤ) ^ 2 - p)
    (hconv : ∀ h : ZMod 2 × ZMod 2, ∑ y : ZMod 2 × ZMod 2, f (h + y) * f y =
      (if h = 0 then (p : ℤ) ^ 2 else 0) + (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - p)) :
    ∀ q : ZMod 2 × ZMod 2, 2 * f q = (p : ℤ) ^ 2 + p ∨ 2 * f q = (p : ℤ) ^ 2 - p := by
  let a := f (0, 0); let b := f (1, 0); let c := f (0, 1); let d := f (1, 1)
  have h1 : a + b + c + d = 2 * (p : ℤ) ^ 2 - p := by
    have hu : (univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
    rw [hu, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton] at hsum
    linarith
  have hev : ∀ h : ZMod 2 × ZMod 2, ∑ y : ZMod 2 × ZMod 2, f (h + y) * f y =
      f (h + (0, 0)) * a + f (h + (1, 0)) * b + f (h + (0, 1)) * c + f (h + (1, 1)) * d := by
    intro h
    have hu : (univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
    rw [hu, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton]; ring
  have h00 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ^ 2 + (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - p) := by
    have h := hconv (0, 0); rw [hev] at h; simpa [a, b, c, d, sq] using h
  have h10 : 2 * (a * b + c * d) = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - p) := by
    have h := hconv (1, 0); rw [hev] at h
    have hne : ((1 : ZMod 2), (0 : ZMod 2)) ≠ 0 := by decide
    simp only [hne, ite_false, zero_add] at h
    have he0 : ((1 : ZMod 2), (0 : ZMod 2)) + (0, 0) = (1, 0) := by decide
    have he1 : ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (0, 0) := by decide
    have he2 : ((1 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (1, 1) := by decide
    have he3 : ((1 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (0, 1) := by decide
    rw [he0, he1, he2, he3] at h; linarith
  have h01 : 2 * (a * c + b * d) = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - p) := by
    have h := hconv (0, 1); rw [hev] at h
    have hne : ((0 : ZMod 2), (1 : ZMod 2)) ≠ 0 := by decide
    simp only [hne, ite_false, zero_add] at h
    have he0 : ((0 : ZMod 2), (1 : ZMod 2)) + (0, 0) = (0, 1) := by decide
    have he1 : ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) := by decide
    have he2 : ((0 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (0, 0) := by decide
    have he3 : ((0 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (1, 0) := by decide
    rw [he0, he1, he2, he3] at h; linarith
  have h11 : 2 * (a * d + b * c) = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - p) := by
    have h := hconv (1, 1); rw [hev] at h
    have hne : ((1 : ZMod 2), (1 : ZMod 2)) ≠ 0 := by decide
    simp only [hne, ite_false, zero_add] at h
    have he0 : ((1 : ZMod 2), (1 : ZMod 2)) + (0, 0) = (1, 1) := by decide
    have he1 : ((1 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (0, 1) := by decide
    have he2 : ((1 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (1, 0) := by decide
    have he3 : ((1 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (0, 0) := by decide
    rw [he0, he1, he2, he3] at h; linarith
  have hs1 : (a + b - c - d) ^ 2 = (p : ℤ) ^ 2 := by nlinarith
  have hs2 : (a - b + c - d) ^ 2 = (p : ℤ) ^ 2 := by nlinarith
  have hs3 : (a - b - c + d) ^ 2 = (p : ℤ) ^ 2 := by nlinarith
  have hp2_odd : ((p : ℤ) ^ 2) % 2 = 1 := by
    rcases hp_odd with ⟨k, rfl⟩; push_cast
    rw [show (2 * (k : ℤ) + 1) ^ 2 = 2 * (2 * (k : ℤ) ^ 2 + 2 * k) + 1 by ring]; omega
  have hsolve : ∀ s1 s2 s3 : ℤ, (s1 = p ∨ s1 = -p) → (s2 = p ∨ s2 = -p) →
      (s3 = p ∨ s3 = -p) → a + b - c - d = s1 → a - b + c - d = s2 →
      a - b - c + d = s3 →
      (2 * a = (p : ℤ) ^ 2 + p ∨ 2 * a = (p : ℤ) ^ 2 - p) ∧
      (2 * b = (p : ℤ) ^ 2 + p ∨ 2 * b = (p : ℤ) ^ 2 - p) ∧
      (2 * c = (p : ℤ) ^ 2 + p ∨ 2 * c = (p : ℤ) ^ 2 - p) ∧
      (2 * d = (p : ℤ) ^ 2 + p ∨ 2 * d = (p : ℤ) ^ 2 - p) := by
    intro s1 s2 s3 hs1' hs2' hs3' e1 e2 e3
    rcases hs1' with rfl | rfl <;> rcases hs2' with rfl | rfl <;> rcases hs3' with rfl | rfl <;>
      first
      | (exfalso; have hq : (p : ℤ) ^ 2 = 2 * a := by linarith
         rw [hq, Int.mul_emod_right] at hp2_odd; exact absurd hp2_odd (by decide))
      | (exfalso; have hq : (p : ℤ) ^ 2 = 2 * b := by linarith
         rw [hq, Int.mul_emod_right] at hp2_odd; exact absurd hp2_odd (by decide))
      | exact ⟨by (first | (left; linarith) | (right; linarith)),
          by (first | (left; linarith) | (right; linarith)),
          by (first | (left; linarith) | (right; linarith)),
          by (first | (left; linarith) | (right; linarith))⟩
  obtain ⟨ha, hb, hc, hd⟩ := hsolve (a + b - c - d) (a - b + c - d) (a - b - c + d)
    (sq_eq_sq_iff_eq_or_eq_neg.mp hs1) (sq_eq_sq_iff_eq_or_eq_neg.mp hs2)
    (sq_eq_sq_iff_eq_or_eq_neg.mp hs3) rfl rfl rfl
  have h2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  intro ⟨q1, q2⟩
  rcases h2 q1 with rfl | rfl <;> rcases h2 q2 with rfl | rfl
  · exact ha
  · exact hc
  · exact hb
  · exact hd

/-- If `p` is a prime with `p % 4 = 3` and `x^2 + y^2 = p^2` in `ℤ`, then `x = 0 ∨ y = 0`. -/
private lemma eq_zero_or_eq_zero_of_sq_add_sq_eq_prime_sq {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) {x y : ℤ} (h : x ^ 2 + y ^ 2 = (p : ℤ) ^ 2) : x = 0 ∨ y = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : (p : ℤ) ∣ x := by
    by_contra hndvd
    have hx0 : (x : ZMod p) ≠ 0 := fun h0 ↦ hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h0)
    have hxy0 : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
      have hc := congrArg (Int.cast (R := ZMod p)) h
      push_cast at hc; simpa [ZMod.natCast_self] using hc
    let z : ZMod p := (y : ZMod p) * (x : ZMod p)⁻¹
    have hz2 : z ^ 2 = -1 := by
      have h1 : (x : ZMod p) ^ 2 * (z ^ 2 + 1) = 0 := by
        calc (x : ZMod p) ^ 2 * (z ^ 2 + 1)
          _ = ((x : ZMod p) * (x : ZMod p)⁻¹) ^ 2 * (y : ZMod p) ^ 2 + (x : ZMod p) ^ 2 := by
              dsimp only [z]; ring
          _ = (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 := by rw [mul_inv_cancel₀ hx0]; ring
          _ = 0 := hxy0
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hx0))
    have hz0 : z ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hz2
      exact (one_ne_zero (α := ZMod p)) (neg_eq_zero.mp hz2.symm)
    have hflt : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz0
    have hpow : z ^ (p - 1) = -1 := by
      obtain ⟨k, hk⟩ : ∃ k, p - 1 = 2 * (2 * k + 1) := ⟨p / 4, by omega⟩
      rw [hk, pow_mul, hz2, Odd.neg_one_pow ⟨k, rfl⟩]
    have h2 : (2 : ZMod p) = 0 := by
      have h1m1 : (1 : ZMod p) = -1 := hflt.symm.trans hpow
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + -1 := by nth_rw 2 [h1m1]
        _ = 0 := add_neg_cancel 1
    have hdvd2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by decide) hdvd2; omega
  obtain ⟨u, rfl⟩ := hdvd
  have hy_dvd : (p : ℤ) ∣ y := by
    have hpy2 : (p : ℤ) ∣ y ^ 2 := ⟨(p : ℤ) * (1 - u ^ 2), by linarith⟩
    exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpy2
  obtain ⟨v, rfl⟩ := hy_dvd
  have huv : u ^ 2 + v ^ 2 = 1 := by
    have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact mul_left_cancel₀ hp0 (by nlinarith)
  have hu : u = 0 ∨ u = 1 ∨ u = -1 := by
    have hle : -1 ≤ u ∧ u ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  rcases hu with rfl | rfl | rfl
  · left; ring
  · right; have hv : v = 0 := by nlinarith
    rw [hv]; ring
  · right; have hv : v = 0 := by nlinarith
    rw [hv]; ring

/-- Quotient coset-size identity on `ZMod 4` when `p` is prime with `p % 4 = 3`: each coset size
`s` satisfies `2 * s = p ^ 2 + p` or `2 * s = p ^ 2 - p`. -/
theorem c4_coset_sizes_of_conv {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (f : ZMod 4 → ℤ)
    (hsum : ∑ k : ZMod 4, f k = 2 * (p : ℤ) ^ 2 - p)
    (hconv : ∀ h : ZMod 4, ∑ y : ZMod 4, f (h + y) * f y =
      (if h = 0 then (p : ℤ) ^ 2 else 0) + (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - p)) :
    ∀ k : ZMod 4, 2 * f k = (p : ℤ) ^ 2 + p ∨ 2 * f k = (p : ℤ) ^ 2 - p := by
  let a := f 0; let b := f 1; let c := f 2; let d := f 3
  have hu : (univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have h1 : a + b + c + d = 2 * (p : ℤ) ^ 2 - p := by
    rw [hu, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton] at hsum
    linarith
  have hev : ∀ h : ZMod 4, ∑ y : ZMod 4, f (h + y) * f y =
      f (h + 0) * a + f (h + 1) * b + f (h + 2) * c + f (h + 3) * d := by
    intro h
    rw [hu, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton]; ring
  have h0 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ^ 2 + (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - p) := by
    have h := hconv 0; rw [hev] at h; simpa [a, b, c, d, sq] using h
  have h2 : 2 * (a * c + b * d) = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - p) := by
    have h := hconv 2; rw [hev] at h
    have hne : (2 : ZMod 4) ≠ 0 := by decide
    simp only [hne, ite_false, zero_add] at h
    have e1 : (2 : ZMod 4) + 1 = 3 := by decide
    have e2 : (2 : ZMod 4) + 2 = 0 := by decide
    have e3 : (2 : ZMod 4) + 3 = 1 := by decide
    rw [add_zero, e1, e2, e3] at h; linarith
  have h13 : (a + c) * (b + d) = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - p) := by
    have h := hconv 1; rw [hev] at h
    have hne : (1 : ZMod 4) ≠ 0 := by decide
    simp only [hne, ite_false, zero_add] at h
    have e1 : (1 : ZMod 4) + 1 = 2 := by decide
    have e2 : (1 : ZMod 4) + 2 = 3 := by decide
    have e3 : (1 : ZMod 4) + 3 = 0 := by decide
    rw [add_zero, e1, e2, e3] at h
    have h3 := hconv 3; rw [hev] at h3
    have hne3 : (3 : ZMod 4) ≠ 0 := by decide
    simp only [hne3, ite_false, zero_add] at h3
    have f1 : (3 : ZMod 4) + 1 = 0 := by decide
    have f2 : (3 : ZMod 4) + 2 = 1 := by decide
    have f3 : (3 : ZMod 4) + 3 = 2 := by decide
    rw [add_zero, f1, f2, f3] at h3
    linarith
  have hsq_even : ((a + c) - (b + d)) ^ 2 = (p : ℤ) ^ 2 := by nlinarith
  have hsum_sq : (a - c) ^ 2 + (b - d) ^ 2 = (p : ℤ) ^ 2 := by nlinarith
  have hp_odd : (p : ℤ) % 2 = 1 := by omega
  have hp2_odd : ((p : ℤ) ^ 2) % 2 = 1 := by
    have : (p : ℤ) ^ 2 = (p : ℤ) * p := sq _
    rw [this, Int.mul_emod, hp_odd]; decide
  have hk_cases : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_even with he | he <;>
    rcases eq_zero_or_eq_zero_of_sq_add_sq_eq_prime_sq hp hp3 hsum_sq with h0' | h0'
  · have : (a + c) % 2 = 1 := by omega
    omega
  · have hsq_ac : (a - c) ^ 2 = (p : ℤ) ^ 2 := by rw [h0'] at hsum_sq; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_ac with hac | hac <;>
      (intro k; rcases hk_cases k with rfl | rfl | rfl | rfl <;>
        first | (left; omega) | (right; omega))
  · have hsq_bd : (b - d) ^ 2 = (p : ℤ) ^ 2 := by rw [h0'] at hsum_sq; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_bd with hbd | hbd <;>
      (intro k; rcases hk_cases k with rfl | rfl | rfl | rfl <;>
        first | (left; omega) | (right; omega))
  · have : (b + d) % 2 = 1 := by omega
    omega

/-- In `ℤ[ζ_p]` (`p` odd prime), `2 * ∑ x, g x * ζ^x` cannot equal `ε * p * ζ^j` (`ε = ±1`). -/
theorem not_two_mul_charSum_eq_prime_mul_pow {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp_odd : Odd p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (g : ZMod p → ℤ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (j : ZMod p)
    (h : 2 * ∑ x : ZMod p, (g x : ℂ) * ζ ^ x.val = (ε * p : ℂ) * ζ ^ j.val) : False := by
  let c : ZMod p → ℤ := fun x ↦ 2 * g x - if x = j then ε * (p : ℤ) else 0
  have hc_sum : ∑ x : ZMod p, (c x : ℂ) * ζ ^ x.val = 0 := by
    have hrew : ∑ x : ZMod p, (c x : ℂ) * ζ ^ x.val =
        2 * ∑ x : ZMod p, (g x : ℂ) * ζ ^ x.val - (ε * p : ℂ) * ζ ^ j.val := by
      simp only [c, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, sub_mul, sum_sub_distrib,
        mul_assoc, ← mul_sum]
      congr 1
      rw [sum_eq_single j (fun x _ hx ↦ by simp [hx]) (fun hj ↦ absurd (mem_univ _) hj)]
      simp [mul_assoc]
    rw [hrew, h, sub_self]
  have : Fact p.Prime := ⟨hp⟩
  have hc_const := (PaperLib.Cyclotomic.zmod_prime_sum_eq_zero_iff_const c ζ hζ).mp hc_sum
  have hne : j + 1 ≠ j := fun h1 ↦ by
    have h10 : (1 : ZMod p) = 0 := by linear_combination h1
    exact one_ne_zero h10
  have heq := hc_const j (j + 1)
  simp only [c, ite_true, hne, ite_false, sub_zero] at heq
  rcases hp_odd with ⟨m, hm⟩
  rcases hε with rfl | rfl <;> omega

/-- Characters of `ZMod 2 × ZMod 2` indexed by `r : ZMod 2 × ZMod 2`. -/
def sgnV4 (r q : ZMod 2 × ZMod 2) : ℤ :=
  if r.1 * q.1 + r.2 * q.2 = 0 then 1 else -1

/-- Definitional unfolding of `sgnV4`. -/
theorem sgnV4_def (r q : ZMod 2 × ZMod 2) :
    sgnV4 r q = if r.1 * q.1 + r.2 * q.2 = 0 then 1 else -1 := by rfl

/-- Shared Menon-quotient helper `sgnV4_zero_right`. -/
theorem sgnV4_zero_right (r : ZMod 2 × ZMod 2) : sgnV4 r 0 = 1 := by
  rcases r with ⟨r1, r2⟩; fin_cases r1 <;> fin_cases r2 <;> decide

/-- Shared Menon-quotient helper `sgnV4_add_right`. -/
theorem sgnV4_add_right (r q₁ q₂ : ZMod 2 × ZMod 2) :
    sgnV4 r (q₁ + q₂) = sgnV4 r q₁ * sgnV4 r q₂ := by
  rcases r with ⟨r1, r2⟩; rcases q₁ with ⟨a1, a2⟩; rcases q₂ with ⟨b1, b2⟩
  fin_cases r1 <;> fin_cases r2 <;> fin_cases a1 <;> fin_cases a2 <;>
    fin_cases b1 <;> fin_cases b2 <;> decide

/-- Shared Menon-quotient helper `sgnV4_neg_right`. -/
theorem sgnV4_neg_right (r q : ZMod 2 × ZMod 2) : sgnV4 r (-q) = sgnV4 r q := by
  rcases r with ⟨r1, r2⟩; rcases q with ⟨a1, a2⟩
  fin_cases r1 <;> fin_cases r2 <;> fin_cases a1 <;> fin_cases a2 <;> decide

/-- Shared Menon-quotient helper `sgnV4_sq`. -/
theorem sgnV4_sq (r q : ZMod 2 × ZMod 2) : sgnV4 r q * sgnV4 r q = 1 := by
  rcases r with ⟨r1, r2⟩; rcases q with ⟨a1, a2⟩
  fin_cases r1 <;> fin_cases r2 <;> fin_cases a1 <;> fin_cases a2 <;> decide

/-- Shared Menon-quotient helper `sgnV4_eq_pm_one`. -/
theorem sgnV4_eq_pm_one (r q : ZMod 2 × ZMod 2) : sgnV4 r q = 1 ∨ sgnV4 r q = -1 := by
  dsimp [sgnV4]; split_ifs <;> simp

/-- Shared Menon-quotient helper `sum_sgnV4_left`. -/
theorem sum_sgnV4_left (q : ZMod 2 × ZMod 2) :
    ∑ r : ZMod 2 × ZMod 2, sgnV4 r q = if q = 0 then 4 else 0 := by
  rcases q with ⟨q1, q2⟩; fin_cases q1 <;> fin_cases q2 <;> decide

private def v4EquivFin4 : ZMod 2 × ZMod 2 ≃ Fin 4 where
  toFun q :=
    if q.1 = 0 then (if q.2 = 0 then 0 else 1) else (if q.2 = 0 then 2 else 3)
  invFun i := match i with | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  left_inv q := by rcases q with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Four-component `V4` character-sum rigidity on `ZMod p`: if for every `r : ZMod 2 × ZMod 2`
the signed combination `∑ q, sgnV4 r q * F_q(ζ)` has norm squared `p^2` for all primitive `p`-th
roots `ζ`, then there is a unique `q_* : ZMod 2 × ZMod 2` with `F_{q_*}(ζ) = ε * p * ζ^j` for all
primitive `ζ`, and `F_q(ζ) = 0` for all `q ≠ q_*` and all primitive `ζ`. -/
theorem v4_four_charSum_unique {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (F : ZMod 2 × ZMod 2 → ZMod p → ℤ)
    (hnorm : ∀ (r : ZMod 2 × ZMod 2) (ζ : ℂ), IsPrimitiveRoot ζ p →
      ‖∑ x : ZMod p, ((∑ q : ZMod 2 × ZMod 2, sgnV4 r q * F q x : ℤ) : ℂ) * ζ ^ x.val‖ ^ 2 =
        (p : ℝ) ^ 2) :
    ∃ (q₀ : ZMod 2 × ZMod 2) (ε : ℤ) (j₀ : ZMod p), (ε = 1 ∨ ε = -1) ∧
      (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
        ∑ x : ZMod p, (F q₀ x : ℂ) * ζ ^ x.val = (ε * p : ℂ) * ζ ^ j₀.val) ∧
      (∀ q : ZMod 2 × ZMod 2, q ≠ q₀ → ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
        ∑ x : ZMod p, (F q x : ℂ) * ζ ^ x.val = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  let ep1 : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have hep1_val : ∀ x : ZMod (p ^ 1), (ep1 x).val = x.val := fun x ↦ by
    rw [show ep1 x = (x.val : ZMod p) by rw [← map_natCast ep1 x.val, ZMod.natCast_zmod_val],
      ZMod.val_natCast_of_lt (by simpa [pow_one] using ZMod.val_lt x)]
  have hchar : ∀ r : ZMod 2 × ZMod 2, ∃ (e : ℤ) (j : ZMod p), (e = 1 ∨ e = -1) ∧
      ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
        ∑ x : ZMod p, ((∑ q : ZMod 2 × ZMod 2, sgnV4 r q * F q x : ℤ) : ℂ) * ζ ^ x.val =
          (e * p : ℂ) * ζ ^ j.val := fun r ↦ by
    have hsum_eq : ∀ ζ : ℂ,
        ∑ x : ZMod (p ^ 1),
          ((∑ q : ZMod 2 × ZMod 2, sgnV4 r q * F q (ep1 x) : ℤ) : ℂ) * ζ ^ x.val =
        ∑ x : ZMod p, ((∑ q : ZMod 2 × ZMod 2, sgnV4 r q * F q x : ℤ) : ℂ) * ζ ^ x.val :=
      fun ζ ↦ Fintype.sum_equiv ep1.toEquiv _ _ fun x ↦ by simp [hep1_val]
    obtain ⟨e, j₁, he, hj₁⟩ :=
      PaperLib.Cyclotomic.exists_sign_mul_prime_mul_pow_of_normSq_eq_prime_sq
        (a := 1) Nat.one_pos (fun x ↦ ∑ q : ZMod 2 × ZMod 2, sgnV4 r q * F q (ep1 x))
        (fun ζ hζ ↦ by rw [hsum_eq]; exact hnorm r ζ (by simpa [pow_one] using hζ))
    exact ⟨e, ep1 j₁, he, fun ζ hζ ↦ by
      rw [← hsum_eq, hep1_val]; exact hj₁ ζ (by simpa [pow_one] using hζ)⟩
  choose e j he hj using hchar
  have hfour : ∀ (q : ZMod 2 × ZMod 2) (ζ : ℂ), IsPrimitiveRoot ζ p →
      4 * ∑ x : ZMod p, (F q x : ℂ) * ζ ^ x.val =
        (p : ℂ) * ∑ r : ZMod 2 × ZMod 2, ((sgnV4 r q * e r : ℤ) : ℂ) * ζ ^ (j r).val := by
    intro q ζ hζ
    have hsum_r : ∑ r : ZMod 2 × ZMod 2, (sgnV4 r q : ℂ) *
        (∑ x : ZMod p, ((∑ q' : ZMod 2 × ZMod 2, sgnV4 r q' * F q' x : ℤ) : ℂ) * ζ ^ x.val) =
        (p : ℂ) * ∑ r : ZMod 2 × ZMod 2, ((sgnV4 r q * e r : ℤ) : ℂ) * ζ ^ (j r).val := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [hj r ζ hζ]; push_cast; ring
    rw [← hsum_r]
    calc 4 * ∑ x : ZMod p, (F q x : ℂ) * ζ ^ x.val
      _ = ∑ x : ZMod p, (∑ q' : ZMod 2 × ZMod 2,
            ((∑ r : ZMod 2 × ZMod 2, sgnV4 r q * sgnV4 r q' : ℤ) : ℂ) * (F q' x : ℂ)) *
              ζ ^ x.val := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          have hinner : ∀ q' : ZMod 2 × ZMod 2,
              ∑ r : ZMod 2 × ZMod 2, sgnV4 r q * sgnV4 r q' = if q' = q then 4 else 0 := fun q' ↦ by
            have h1 : ∀ r : ZMod 2 × ZMod 2, sgnV4 r q * sgnV4 r q' = sgnV4 r (q' - q) := fun r ↦ by
              rw [sub_eq_add_neg, sgnV4_add_right, sgnV4_neg_right, mul_comm]
            simp_rw [h1, sum_sgnV4_left, sub_eq_zero]
          simp_rw [hinner]
          rw [sum_eq_single q (fun q' _ hq' ↦ by simp [hq']) (fun hq ↦ absurd (mem_univ _) hq)]
          simp [mul_assoc]
      _ = ∑ r : ZMod 2 × ZMod 2, (sgnV4 r q : ℂ) *
            (∑ x : ZMod p, ((∑ q' : ZMod 2 × ZMod 2,
              sgnV4 r q' * F q' x : ℤ) : ℂ) * ζ ^ x.val) := by
          calc ∑ x : ZMod p, (∑ q' : ZMod 2 × ZMod 2,
                ((∑ r : ZMod 2 × ZMod 2, sgnV4 r q * sgnV4 r q' : ℤ) : ℂ) * (F q' x : ℂ)) *
                  ζ ^ x.val
            _ = ∑ x : ZMod p, ∑ q' : ZMod 2 × ZMod 2, ∑ r : ZMod 2 × ZMod 2,
                  (sgnV4 r q : ℂ) * ((sgnV4 r q' : ℂ) * (F q' x : ℂ) * ζ ^ x.val) := by
                refine sum_congr rfl fun x _ ↦ ?_
                rw [sum_mul]; refine sum_congr rfl fun q' _ ↦ ?_
                simp only [Int.cast_sum, Int.cast_mul, sum_mul]
                exact sum_congr rfl fun r _ ↦ by ring
            _ = ∑ x : ZMod p, ∑ r : ZMod 2 × ZMod 2, ∑ q' : ZMod 2 × ZMod 2,
                  (sgnV4 r q : ℂ) * ((sgnV4 r q' : ℂ) * (F q' x : ℂ) * ζ ^ x.val) :=
                sum_congr rfl fun _ _ ↦ sum_comm
            _ = ∑ r : ZMod 2 × ZMod 2, ∑ x : ZMod p, ∑ q' : ZMod 2 × ZMod 2,
                  (sgnV4 r q : ℂ) * ((sgnV4 r q' : ℂ) * (F q' x : ℂ) * ζ ^ x.val) := sum_comm
            _ = _ := by
                refine sum_congr rfl fun r _ ↦ ?_
                rw [mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
                simp only [Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℕ))
  have hζ₀ : IsPrimitiveRoot ζ₀ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hdich : ∀ q : ZMod 2 × ZMod 2,
      (∀ ζ : ℂ, IsPrimitiveRoot ζ p → ∑ x : ZMod p, (F q x : ℂ) * ζ ^ x.val = 0) ∨
      ∃ (ε : ℤ) (j₀ : ZMod p), (ε = 1 ∨ ε = -1) ∧
        (∀ r : ZMod 2 × ZMod 2, sgnV4 r q * e r = ε ∧ j r = j₀) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ x : ZMod p, (F q x : ℂ) * ζ ^ x.val = (ε * p : ℂ) * ζ ^ j₀.val) := by
    intro q
    let e' : Fin 4 → ℤ := fun i ↦ sgnV4 (v4EquivFin4.symm i) q * e (v4EquivFin4.symm i)
    let j' : Fin 4 → ZMod p := fun i ↦ j (v4EquivFin4.symm i)
    have he' : ∀ i : Fin 4, e' i = 1 ∨ e' i = -1 := fun i ↦ by
      rcases sgnV4_eq_pm_one (v4EquivFin4.symm i) q with h1 | h1 <;>
        rcases he (v4EquivFin4.symm i) with h2 | h2 <;> simp [e', h1, h2]
    have h4' : 4 * ∑ x : ZMod p, (F q x : ℂ) * ζ₀ ^ x.val =
        (p : ℂ) * ∑ i : Fin 4, (e' i : ℂ) * ζ₀ ^ (j' i).val := by
      rw [hfour q ζ₀ hζ₀]
      exact congrArg ((p : ℂ) * ·)
        (Fintype.sum_equiv v4EquivFin4.symm _ _ (fun _ ↦ rfl)).symm
    rcases PaperLib.Cyclotomic.zmod_prime_four_signed_roots_dvd_four
        hp5 hζ₀ (F q) e' he' j' h4' with
      hzero | ⟨ε, j₀, hε, hall⟩
    · left
      have h0 : ∑ x : ZMod p, (F q x : ℂ) * ζ₀ ^ x.val = 0 := by
        rw [hzero, mul_zero] at h4'
        exact (mul_eq_zero.mp h4').resolve_left (by norm_num)
      have hconst :=
        (PaperLib.Cyclotomic.zmod_prime_sum_eq_zero_iff_const (F q) ζ₀ hζ₀).mp h0
      intro ζ hζ
      exact (PaperLib.Cyclotomic.zmod_prime_sum_eq_zero_iff_const (F q) ζ hζ).mpr hconst
    · right
      have hall' : ∀ r : ZMod 2 × ZMod 2, sgnV4 r q * e r = ε ∧ j r = j₀ := fun r ↦ by
        have hi := hall (v4EquivFin4 r)
        simpa [e', j'] using hi
      refine ⟨ε, j₀, hε, hall', fun ζ hζ ↦ ?_⟩
      have h4z := hfour q ζ hζ
      have hrhs : ∑ r : ZMod 2 × ZMod 2, ((sgnV4 r q * e r : ℤ) : ℂ) * ζ ^ (j r).val =
          4 * ((ε : ℂ) * ζ ^ j₀.val) := by
        have hterm : ∀ r : ZMod 2 × ZMod 2, ((sgnV4 r q * e r : ℤ) : ℂ) * ζ ^ (j r).val =
            (ε : ℂ) * ζ ^ j₀.val := fun r ↦ by rw [(hall' r).1, (hall' r).2]
        simp_rw [hterm, sum_const, card_univ]
        have hc : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
        rw [hc]; ring
      rw [hrhs] at h4z
      exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by linear_combination h4z)
  have hex : ∃ q₀ : ZMod 2 × ZMod 2, ∃ (ε : ℤ) (j₀ : ZMod p), (ε = 1 ∨ ε = -1) ∧
      (∀ r : ZMod 2 × ZMod 2, sgnV4 r q₀ * e r = ε ∧ j r = j₀) ∧
      (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
        ∑ x : ZMod p, (F q₀ x : ℂ) * ζ ^ x.val = (ε * p : ℂ) * ζ ^ j₀.val) := by
    by_contra hnone; push Not at hnone
    have hall0 : ∀ q : ZMod 2 × ZMod 2, ∑ x : ZMod p, (F q x : ℂ) * ζ₀ ^ x.val = 0 := fun q ↦
      (hdich q).resolve_right (fun ⟨ε, j₀, hε, hr, hz⟩ ↦ by
        obtain ⟨ζ, hζ, hne⟩ := hnone q ε j₀ hε hr
        exact hne (hz ζ hζ)) ζ₀ hζ₀
    have hsum0 := hj 0 ζ₀ hζ₀
    have h0_eq : ∑ x : ZMod p, ((∑ q : ZMod 2 × ZMod 2, sgnV4 0 q * F q x : ℤ) : ℂ) * ζ₀ ^ x.val =
        0 := by
      have hs : ∀ q : ZMod 2 × ZMod 2, sgnV4 0 q = 1 := fun ⟨a, b⟩ ↦ by
        fin_cases a <;> fin_cases b <;> decide
      simp_rw [hs, one_mul, Int.cast_sum, sum_mul]
      rw [sum_comm]
      exact sum_eq_zero fun q _ ↦ hall0 q
    rw [h0_eq] at hsum0
    have hne : ((e 0 * p : ℂ) * ζ₀ ^ (j 0).val) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (Nat.cast_ne_zero.mpr hp.ne_zero))
        (pow_ne_zero _ (hζ₀.ne_zero hp.ne_zero))
      rcases he 0 with h1 | h1 <;> simp [h1]
    exact hne hsum0.symm
  obtain ⟨q₀, ε, j₀, hε, hr₀, hF₀⟩ := hex
  refine ⟨q₀, ε, j₀, hε, hF₀, fun q hq ↦ ?_⟩
  rcases hdich q with hzero | ⟨ε', _, hε', hr', _⟩
  · exact hzero
  · exfalso
    have hconst : ∀ r : ZMod 2 × ZMod 2, sgnV4 r (q - q₀) = ε' * ε := fun r ↦ by
      have h1 := (hr' r).1; have h0 := (hr₀ r).1
      have he2 : e r * e r = 1 := by rcases he r with h | h <;> simp [h]
      have hmul : sgnV4 r q * sgnV4 r q₀ = ε' * ε := by
        calc sgnV4 r q * sgnV4 r q₀
          _ = (sgnV4 r q * e r) * (sgnV4 r q₀ * e r) := by
              calc sgnV4 r q * sgnV4 r q₀
                _ = sgnV4 r q * sgnV4 r q₀ * (e r * e r) := by rw [he2, mul_one]
                _ = _ := by ring
          _ = ε' * ε := by rw [h1, h0]
      rwa [sub_eq_add_neg, sgnV4_add_right, sgnV4_neg_right]
    have hsum_s := sum_sgnV4_left (q - q₀)
    have hsub_ne : q - q₀ ≠ 0 := sub_ne_zero.mpr hq
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub_ne] at hsum_s
    simp_rw [hconst, sum_const, card_univ] at hsum_s
    have hc : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
    rw [hc] at hsum_s
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp at hsum_s

/-- Common contradiction for `G7`, `G9`, and `G11`: a function `f : ZMod p → ℤ` with values in
`[0, p]`, total sum `S` satisfying `2 * S = p ^ 2 ± p`, and every primitive character sum equal
to `ε * p * ζ ^ j` (`ε = ±1`) cannot exist when `5 ≤ p`. -/
theorem false_of_charSum_eq_and_bounds {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (f : ZMod p → ℤ) (hf_bd : ∀ x : ZMod p, 0 ≤ f x ∧ f x ≤ p)
    (S : ℤ) (hS : ∑ x : ZMod p, f x = S)
    (hS_val : 2 * S = (p : ℤ) ^ 2 + p ∨ 2 * S = (p : ℤ) ^ 2 - p)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (j : ZMod p)
    (hchar : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val = (ε * p : ℂ) * ζ ^ j.val) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hev := PaperLib.Cyclotomic.zmod_prime_eval_of_charSum_eq f S (ε * p) j
    hS (by simpa using hchar) j
  simp only [ite_true] at hev
  have hbd := hf_bd j
  rcases hS_val with hS' | hS' <;> rcases hε with rfl | rfl <;> nlinarith

end SharedHelpers

end MenonQuotient

open MenonQuotient

/-! ### Section 2: Nonexistence in `G1`, `G2`, `G5`, and `G3` -/

section CyclicOrderFamilies

/-- Nonexistence of Menon difference sets in `IiamsG1 p` for every prime `p ≥ 5`. -/
theorem not_exists_isMenonDifferenceSet_iiamsG1 {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∃ D : Finset (IiamsG1 p), D.IsMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  have hcard : Fintype.card (IiamsG1 p) = 4 * p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_iiamsG1]
  obtain ⟨E, hE⟩ := exists_menon_sub_of_menon hp hcard hD
  let φ : IiamsG1 p →* Multiplicative (ZMod (p ^ 2)) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (Multiplicative.toAdd g).1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hfib : ∀ a : ZMod (p ^ 2),
      #((univ : Finset (IiamsG1 p)).filter fun g ↦ Multiplicative.toAdd (φ g) = a) = 4 := by
    intro a
    refine (card_bij (fun g _ ↦ (Multiplicative.toAdd g).2)
      (fun _ _ ↦ mem_univ _)
      (fun g₁ hg₁ g₂ hg₂ h2 ↦ Multiplicative.toAdd.injective
        (Prod.ext ((mem_filter.mp hg₁).2.trans (mem_filter.mp hg₂).2.symm) h2))
      (fun b _ ↦ ⟨Multiplicative.ofAdd (a, b),
        mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)).trans (by simp [ZMod.card])
  obtain ⟨hbd, _, hconv⟩ := fiberCount_add_conv_of_menon hp hE φ hfib
  let f : ZMod (p ^ 2) → ℤ := fun a ↦ fiberCount (fun g ↦ Multiplicative.toAdd (φ g)) E a
  have : Fact p.Prime := ⟨hp⟩
  have hnorm : ∀ ζ : ℂ, IsPrimitiveRoot ζ (p ^ 2) →
      ‖∑ x : ZMod (p ^ 2), (f x : ℂ) * ζ ^ x.val‖ ^ 2 = (p : ℝ) ^ 2 := fun ζ hζ ↦
    char_normSq_of_conv f (4 * ((p : ℤ) ^ 2 - p)) p hconv (fun x ↦ ζ ^ x.val) (by simp)
      (zmod_pow_add' hζ.pow_eq_one) (zmod_pow_neg_eq_star hζ.pow_eq_one)
      (zmod_sum_pow_zero hζ (by nlinarith [hp.two_le]))
  obtain ⟨x₀, y, hdiff⟩ :=
    PaperLib.Cyclotomic.exists_abs_sub_eq_prime_of_normSq_zmod_prime_sq Nat.zero_lt_two f hnorm
  have hx : 0 ≤ f x₀ ∧ f x₀ ≤ 4 := hbd x₀
  have hy : 0 ≤ f y ∧ f y ≤ 4 := hbd y
  have habs : |f x₀ - f y| ≤ 4 := abs_le.mpr ⟨by omega, by omega⟩
  omega

/-- Nonexistence of Menon difference sets in `IiamsG2 p` for every prime `p ≥ 5`. -/
theorem not_exists_isMenonDifferenceSet_iiamsG2 {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∃ D : Finset (IiamsG2 p), D.IsMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  have hcard : Fintype.card (IiamsG2 p) = 4 * p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_iiamsG2]
  obtain ⟨E, hE⟩ := exists_menon_sub_of_menon hp hcard hD
  let φ : IiamsG2 p →* Multiplicative (ZMod (p ^ 2)) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (Multiplicative.toAdd g).1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hfib : ∀ a : ZMod (p ^ 2),
      #((univ : Finset (IiamsG2 p)).filter fun g ↦ Multiplicative.toAdd (φ g) = a) = 4 := by
    intro a
    refine (card_bij (fun g _ ↦ (Multiplicative.toAdd g).2)
      (fun _ _ ↦ mem_univ _)
      (fun g₁ hg₁ g₂ hg₂ h2 ↦ Multiplicative.toAdd.injective
        (Prod.ext ((mem_filter.mp hg₁).2.trans (mem_filter.mp hg₂).2.symm) h2))
      (fun b _ ↦ ⟨Multiplicative.ofAdd (a, b),
        mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)).trans (by simp)
  obtain ⟨hbd, _, hconv⟩ := fiberCount_add_conv_of_menon hp hE φ hfib
  let f : ZMod (p ^ 2) → ℤ := fun a ↦ fiberCount (fun g ↦ Multiplicative.toAdd (φ g)) E a
  have : Fact p.Prime := ⟨hp⟩
  have hnorm : ∀ ζ : ℂ, IsPrimitiveRoot ζ (p ^ 2) →
      ‖∑ x : ZMod (p ^ 2), (f x : ℂ) * ζ ^ x.val‖ ^ 2 = (p : ℝ) ^ 2 := fun ζ hζ ↦
    char_normSq_of_conv f (4 * ((p : ℤ) ^ 2 - p)) p hconv (fun x ↦ ζ ^ x.val) (by simp)
      (zmod_pow_add' hζ.pow_eq_one) (zmod_pow_neg_eq_star hζ.pow_eq_one)
      (zmod_sum_pow_zero hζ (by nlinarith [hp.two_le]))
  obtain ⟨x₀, y, hdiff⟩ :=
    PaperLib.Cyclotomic.exists_abs_sub_eq_prime_of_normSq_zmod_prime_sq Nat.zero_lt_two f hnorm
  have hx : 0 ≤ f x₀ ∧ f x₀ ≤ 4 := hbd x₀
  have hy : 0 ≤ f y ∧ f y ≤ 4 := hbd y
  have habs : |f x₀ - f y| ≤ 4 := abs_le.mpr ⟨by omega, by omega⟩
  omega

/-- Nonexistence of Menon difference sets in `IiamsG5 p` for every prime `p ≥ 5` (via Dillon's
Dihedral Trick reducing to `IiamsG2 p`). -/
theorem not_exists_isMenonDifferenceSet_iiamsG5 {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∃ D : Finset (IiamsG5 p), D.IsMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  have hcard : Fintype.card (IiamsG5 p) = 4 * p ^ 2 := by
    rw [GeneralizedDihedral.card_eq_two_mul, Fintype.card_congr Multiplicative.toAdd,
      Fintype.card_prod, ZMod.card, ZMod.card]; ring
  obtain ⟨E, hE⟩ := exists_menon_sub_of_menon hp hcard hD
  let ι : Multiplicative (ZMod (p ^ 2) × ZMod 2) →* IiamsG2 p :=
    { toFun := fun g ↦
        Multiplicative.ofAdd ((Multiplicative.toAdd g).1, ((Multiplicative.toAdd g).2, 0))
      map_one' := rfl
      map_mul' := fun _ _ ↦ by
        apply Multiplicative.toAdd.injective; ext <;> simp }
  have hι : Function.Injective ι := fun x y hxy ↦ by
    have h := congrArg Multiplicative.toAdd hxy
    simp only [ι, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h
    exact Multiplicative.toAdd.injective
      (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
  let g₀ : IiamsG2 p := Multiplicative.ofAdd (0, (0, 1))
  have hg₀ : ∀ h, ι h ≠ g₀ := fun h hh ↦ by
    have := congrArg (fun z ↦ (Multiplicative.toAdd z).2.2) hh
    exact (by decide : (0 : ZMod 2) ≠ 1) this
  have hcover : ∀ x : IiamsG2 p, (∃ h, x = ι h) ∨ (∃ h, x = ι h * g₀) := fun x ↦ by
    rcases hx : Multiplicative.toAdd x with ⟨a, b, c⟩
    have hx' : x = Multiplicative.ofAdd (a, b, c) := by rw [← hx, ofAdd_toAdd]
    have hc : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hc c with rfl | rfl
    · left; refine ⟨Multiplicative.ofAdd (a, b), hx'⟩
    · right; refine ⟨Multiplicative.ofAdd (a, b), ?_⟩
      rw [hx']; apply Multiplicative.toAdd.injective; ext <;> simp [ι, g₀]
  have htrans :=
    PaperLib.GeneralizedDihedral.isMulDifferenceSet_dillonTransferredSet ι hι hg₀ hcover hE
  exact not_exists_isMenonDifferenceSet_iiamsG2 hp hp5 ⟨_, isMenonDifferenceSet_of_sub htrans⟩

/-- Nonexistence of Menon difference sets in `IiamsG3 p` for every prime `p ≥ 5`. -/
theorem not_exists_isMenonDifferenceSet_iiamsG3 {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∃ D : Finset (IiamsG3 p), D.IsMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  have hcard : Fintype.card (IiamsG3 p) = 4 * p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, SemidirectProduct.card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, mul_comm]
  obtain ⟨E, hE⟩ := exists_menon_sub_of_menon hp hcard hD
  have hk4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  let mod2 : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
    { toFun := fun k ↦ Multiplicative.ofAdd ((Multiplicative.toAdd k).val : ZMod 2)
      map_one' := rfl
      map_mul' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
        obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
        rcases hk4 a with rfl | rfl | rfl | rfl <;>
          rcases hk4 b with rfl | rfl | rfl | rfl <;> decide }
  have hmod2 : ∀ k : ZMod 4,
      mod2 (Multiplicative.ofAdd k) = Multiplicative.ofAdd (k.val : ZMod 2) := fun _ ↦ rfl
  let φ : IiamsG3 p →* GeneralizedDihedral (Multiplicative (ZMod (p ^ 2))) :=
    { toFun := fun g ↦ ⟨g.left, mod2 g.right⟩
      map_one' := rfl
      map_mul' := fun x y ↦ by
        refine SemidirectProduct.ext ?_ (map_mul mod2 x.right y.right)
        simp only [SemidirectProduct.mul_left, GeneralizedDihedral.action_apply]
        congr 1
        obtain ⟨k, hk⟩ := Multiplicative.ofAdd.surjective x.right
        rw [← hk]
        rcases hk4 k with rfl | rfl | rfl | rfl
        · have h0 : Multiplicative.toAdd (mod2 (Multiplicative.ofAdd (0 : ZMod 4))) = 0 := by
            rw [hmod2]; decide
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
          change (zmodFourAction (AddEquiv.neg (ZMod (p ^ 2))) _ 1) y.left = y.left
          simp
        · have h1 : Multiplicative.toAdd (mod2 (Multiplicative.ofAdd (1 : ZMod 4))) ≠ 0 := by
            rw [hmod2]; decide
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zmodFourAction_ofAdd_one]
          exact Multiplicative.toAdd.injective (by simp)
        · have h2 : Multiplicative.toAdd (mod2 (Multiplicative.ofAdd (2 : ZMod 4))) = 0 := by
            rw [hmod2]; decide
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          obtain ⟨u, hu⟩ := Multiplicative.ofAdd.surjective y.left
          rw [← hu, zmodFourAction_ofAdd_two_apply]; simp
        · have h3 : Multiplicative.toAdd (mod2 (Multiplicative.ofAdd (3 : ZMod 4))) ≠ 0 := by
            rw [hmod2]; decide
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3]
          obtain ⟨u, hu⟩ := Multiplicative.ofAdd.surjective y.left
          rw [← hu, zmodFourAction_ofAdd_three_apply]
          exact Multiplicative.toAdd.injective (by simp) }
  have hfib : ∀ h : GeneralizedDihedral (Multiplicative (ZMod (p ^ 2))),
      #((univ : Finset (IiamsG3 p)).filter fun g ↦ φ g = h) = 2 := by
    intro ⟨u, s⟩
    obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective s
    have ht : t = 0 ∨ t = 1 := by revert t; decide
    rcases ht with rfl | rfl
    · refine (card_bij (fun g _ ↦ (Multiplicative.toAdd g.right = 2))
        (fun _ _ ↦ mem_univ _) ?_ ?_).trans (by decide)
      · intro g₁ hg₁ g₂ hg₂ hb
        have h1 := (mem_filter.mp hg₁).2; have h2 := (mem_filter.mp hg₂).2
        have hl : g₁.left = g₂.left := (congrArg SemidirectProduct.left h1).trans
          (congrArg SemidirectProduct.left h2).symm
        have hr1 : mod2 g₁.right = Multiplicative.ofAdd 0 := congrArg SemidirectProduct.right h1
        have hr2 : mod2 g₂.right = Multiplicative.ofAdd 0 := congrArg SemidirectProduct.right h2
        obtain ⟨k₁, hk₁⟩ := Multiplicative.ofAdd.surjective g₁.right
        obtain ⟨k₂, hk₂⟩ := Multiplicative.ofAdd.surjective g₂.right
        rw [← hk₁, hmod2] at hr1; rw [← hk₂, hmod2] at hr2
        rw [← hk₁, ← hk₂] at hb
        refine SemidirectProduct.ext hl ?_
        rw [← hk₁, ← hk₂]
        rcases hk4 k₁ with rfl | rfl | rfl | rfl <;>
          rcases hk4 k₂ with rfl | rfl | rfl | rfl <;>
          first | rfl | (exfalso; revert hr1 hr2 hb; decide)
      · intro b _
        by_cases hb : b
        · exact ⟨⟨u, Multiplicative.ofAdd 2⟩,
            mem_filter.mpr ⟨mem_univ _, SemidirectProduct.ext rfl
              (by change mod2 (Multiplicative.ofAdd _) = Multiplicative.ofAdd _;
                  rw [hmod2]; decide)⟩,
            by simp [hb]⟩
        · exact ⟨⟨u, Multiplicative.ofAdd 0⟩,
            mem_filter.mpr ⟨mem_univ _, SemidirectProduct.ext rfl
              (by change mod2 (Multiplicative.ofAdd _) = Multiplicative.ofAdd _;
                  rw [hmod2]; decide)⟩,
            by simp only [toAdd_ofAdd, hb]; decide⟩
    · refine (card_bij (fun g _ ↦ (Multiplicative.toAdd g.right = 3))
        (fun _ _ ↦ mem_univ _) ?_ ?_).trans (by decide)
      · intro g₁ hg₁ g₂ hg₂ hb
        have h1 := (mem_filter.mp hg₁).2; have h2 := (mem_filter.mp hg₂).2
        have hl : g₁.left = g₂.left := (congrArg SemidirectProduct.left h1).trans
          (congrArg SemidirectProduct.left h2).symm
        have hr1 : mod2 g₁.right = Multiplicative.ofAdd 1 := congrArg SemidirectProduct.right h1
        have hr2 : mod2 g₂.right = Multiplicative.ofAdd 1 := congrArg SemidirectProduct.right h2
        obtain ⟨k₁, hk₁⟩ := Multiplicative.ofAdd.surjective g₁.right
        obtain ⟨k₂, hk₂⟩ := Multiplicative.ofAdd.surjective g₂.right
        rw [← hk₁, hmod2] at hr1; rw [← hk₂, hmod2] at hr2
        rw [← hk₁, ← hk₂] at hb
        refine SemidirectProduct.ext hl ?_
        rw [← hk₁, ← hk₂]
        rcases hk4 k₁ with rfl | rfl | rfl | rfl <;>
          rcases hk4 k₂ with rfl | rfl | rfl | rfl <;>
          first | rfl | (exfalso; revert hr1 hr2 hb; decide)
      · intro b _
        by_cases hb : b
        · exact ⟨⟨u, Multiplicative.ofAdd 3⟩,
            mem_filter.mpr ⟨mem_univ _, SemidirectProduct.ext rfl
              (by change mod2 (Multiplicative.ofAdd _) = Multiplicative.ofAdd _;
                  rw [hmod2]; decide)⟩,
            by simp [hb]⟩
        · exact ⟨⟨u, Multiplicative.ofAdd 1⟩,
            mem_filter.mpr ⟨mem_univ _, SemidirectProduct.ext rfl
              (by change mod2 (Multiplicative.ofAdd _) = Multiplicative.ofAdd _;
                  rw [hmod2]; decide)⟩,
            by simp only [toAdd_ofAdd, hb]; decide⟩
  obtain ⟨hbd, _, hrot, hrefl⟩ := dihedral_fiber_conv_of_menon hp hE φ hfib
  let a : ZMod (p ^ 2) → ℤ :=
    fun x ↦ fiberCount φ E (GeneralizedDihedral.rot (Multiplicative.ofAdd x))
  let b : ZMod (p ^ 2) → ℤ :=
    fun x ↦ fiberCount φ E (GeneralizedDihedral.refl (Multiplicative.ofAdd x))
  let f : ZMod (p ^ 2) → ℤ := fun x ↦ a x + b x
  have : Fact p.Prime := ⟨hp⟩
  have hnorm : ∀ ζ : ℂ, IsPrimitiveRoot ζ (p ^ 2) →
      ‖∑ x : ZMod (p ^ 2), (f x : ℂ) * ζ ^ x.val‖ ^ 2 = (p : ℝ) ^ 2 := fun ζ hζ ↦ by
    obtain ⟨hsq, hmul⟩ := dihedral_char_dichotomy a b (2 * ((p : ℤ) ^ 2 - p)) p hrot hrefl
      (fun x ↦ ζ ^ x.val) (by simp) (zmod_pow_add' hζ.pow_eq_one)
      (zmod_pow_neg_eq_star hζ.pow_eq_one) (zmod_sum_pow_zero hζ (by nlinarith [hp.two_le]))
    have hsplit : ∑ x : ZMod (p ^ 2), (f x : ℂ) * ζ ^ x.val =
        (∑ x : ZMod (p ^ 2), (a x : ℂ) * ζ ^ x.val) +
          (∑ x : ZMod (p ^ 2), (b x : ℂ) * ζ ^ x.val) := by
      simp only [f, Int.cast_add, add_mul, sum_add_distrib]
    rw [hsplit]
    rcases mul_eq_zero.mp hmul with hX | hY
    · rw [hX, zero_add]; rw [hX, norm_zero, zero_pow two_ne_zero, zero_add] at hsq; exact hsq
    · rw [hY, add_zero]; rw [hY, norm_zero, zero_pow two_ne_zero, add_zero] at hsq; exact hsq
  obtain ⟨x₀, y, hdiff⟩ :=
    PaperLib.Cyclotomic.exists_abs_sub_eq_prime_of_normSq_zmod_prime_sq Nat.zero_lt_two f hnorm
  have hx : 0 ≤ a x₀ ∧ a x₀ ≤ 2 ∧ 0 ≤ b x₀ ∧ b x₀ ≤ 2 := hbd x₀
  have hy : 0 ≤ a y ∧ a y ≤ 2 ∧ 0 ≤ b y ∧ b y ≤ 2 := hbd y
  have habs : |f x₀ - f y| ≤ 4 := abs_le.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
  omega

end CyclicOrderFamilies

end Finset
