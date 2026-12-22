module

public import PaperLib.Combinatorics.MenonDifferenceSet.Defs
public import PaperLib.Combinatorics.MenonDifferenceSet.GroupClassification

import PaperLib.Combinatorics.DifferenceSet.DillonDihedral
import PaperLib.Combinatorics.MenonDifferenceSet.ExcludedFamilies
import PaperLib.Combinatorics.MenonDifferenceSet.IiamsModels
import PaperLib.NumberTheory.Cyclotomic.PrimePowerNorm
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Excluded Elementary-Abelian-Sylow Families ($G_6, G_7, G_8, G_9, G_{11}$)

This module proves the nonexistence of Menon difference sets of order $4p^2$ ($p \ge 5$ prime) in
the four universally excluded elementary-abelian-Sylow-$p$ Iiams families $G_6(p)$, $G_8(p)$,
$G_7(p)$, and $G_9(p)$, as well as in the family $G_{11}(p)$ whenever $p \equiv 3 \pmod{4}$.
All proofs use standard Lean axioms.

## Main declarations

- `Finset.not_exists_isMenonDifferenceSet_iiamsG6`: nonexistence in $G_6(p) = C_p^2 \times V_4$.
- `Finset.not_exists_isMenonDifferenceSet_iiamsG8`: nonexistence in
  $G_8(p) = \mathrm{Dih}(C_p^2 \times C_2)$.
- `Finset.not_exists_isMenonDifferenceSet_iiamsG7`: nonexistence in
  $G_7(p) = \mathrm{Dih}(C_p) \times C_p \times C_2$.
- `Finset.not_exists_isMenonDifferenceSet_iiamsG9`: nonexistence in
  $G_9(p) = \mathrm{Dih}(C_p) \times \mathrm{Dih}(C_p)$.
- `Finset.not_exists_isMenonDifferenceSet_iiamsG11_of_mod_four_eq_three`: nonexistence in any
  finite group isomorphic to $G_{11}(p)$ when $p \equiv 3 \pmod{4}$.

## References

* Stephen P. Humphries, Nathan L. Nicholson, *Difference sets disjoint from a subgroup II:
  groups of order $4p^2$*, arXiv:2103.09892 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

open PresentedGroup PaperLib.GroupTheory PaperLib.Combinatorics.MenonDifferenceSet
open MenonQuotient

/-! ### Private Character and Quotient Helpers -/

section PrivateHelpers

private lemma zmod_v4_char_normSq {p : ℕ} [NeZero p] (hp : p.Prime)
    (f : ZMod p × (ZMod 2 × ZMod 2) → ℤ) (c : ℤ)
    (hconv : ∀ h : ZMod p × (ZMod 2 × ZMod 2),
      ∑ y : ZMod p × (ZMod 2 × ZMod 2), f (h + y) * f y =
        (if h = 0 then (p : ℤ) ^ 2 else 0) + c)
    (r : ZMod 2 × ZMod 2) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ‖∑ x : ZMod p, ((∑ q : ZMod 2 × ZMod 2, sgnV4 r q * f (x, q) : ℤ) : ℂ) * ζ ^ x.val‖ ^ 2 =
      (p : ℝ) ^ 2 := by
  let χ : ZMod p × (ZMod 2 × ZMod 2) → ℂ := fun y ↦ (sgnV4 r y.2 : ℂ) * ζ ^ y.1.val
  have hχ0 : χ 0 = 1 := by simp [χ, sgnV4_zero_right]
  have hχadd : ∀ a b : ZMod p × (ZMod 2 × ZMod 2), χ (a + b) = χ a * χ b := fun a b ↦ by
    simp only [χ, Prod.fst_add, Prod.snd_add, sgnV4_add_right, Int.cast_mul,
      zmod_pow_add' hζ.pow_eq_one]
    ring
  have hχneg : ∀ a : ZMod p × (ZMod 2 × ZMod 2), χ (-a) = star (χ a) := fun a ↦ by
    simp only [χ, Prod.fst_neg, Prod.snd_neg, sgnV4_neg_right, zmod_pow_neg_eq_star hζ.pow_eq_one,
      star_mul', Complex.star_def, map_intCast]
  have hχsum : ∑ a : ZMod p × (ZMod 2 × ZMod 2), χ a = 0 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : ZMod p,
        ∑ q : ZMod 2 × ZMod 2, (sgnV4 r q : ℂ) * ζ ^ x.val =
          (∑ q : ZMod 2 × ZMod 2, (sgnV4 r q : ℂ)) * ζ ^ x.val := fun x ↦ (sum_mul _ _ _).symm
    simp_rw [χ, hinner, ← mul_sum, zmod_sum_pow_zero hζ hp.one_lt, mul_zero]
  have hrew : ∑ y : ZMod p × (ZMod 2 × ZMod 2), (f y : ℂ) * χ y =
      ∑ x : ZMod p, ((∑ q : ZMod 2 × ZMod 2, sgnV4 r q * f (x, q) : ℤ) : ℂ) * ζ ^ x.val := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [χ, Int.cast_sum, Int.cast_mul, sum_mul]
    exact sum_congr rfl fun q _ ↦ by ring
  rw [← hrew]
  exact char_normSq_of_conv f c p hconv χ hχ0 hχadd hχneg hχsum

private def sgn2 (b c : ZMod 2) : ℤ := if b * c = 0 then 1 else -1

private lemma sgn2_zero_right (b : ZMod 2) : sgn2 b 0 = 1 := by
  fin_cases b <;> decide

private lemma sgn2_add_right (b c₁ c₂ : ZMod 2) : sgn2 b (c₁ + c₂) = sgn2 b c₁ * sgn2 b c₂ := by
  fin_cases b <;> fin_cases c₁ <;> fin_cases c₂ <;> decide

private lemma sgn2_neg_right (b c : ZMod 2) : sgn2 b (-c) = sgn2 b c := by
  fin_cases b <;> fin_cases c <;> decide

private lemma sgn2_mul_sgn2 (r q : ZMod 2 × ZMod 2) :
    sgnV4 r q = sgn2 r.1 q.1 * sgn2 r.2 q.2 := by
  rw [sgnV4_def]
  rcases r with ⟨r1, r2⟩; rcases q with ⟨q1, q2⟩
  fin_cases r1 <;> fin_cases r2 <;> fin_cases q1 <;> fin_cases q2 <;> decide

private lemma sgn2_eq_pm_one (b c : ZMod 2) : sgn2 b c = 1 ∨ sgn2 b c = -1 := by
  fin_cases b <;> fin_cases c <;> decide

private def sgn4 (k : ZMod 4) : ℤ := if k = 0 ∨ k = 2 then 1 else -1

private lemma sgn4_zero : sgn4 0 = 1 := by decide

private lemma sgn4_add (a b : ZMod 4) : sgn4 (a + b) = sgn4 a * sgn4 b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma sgn4_neg (a : ZMod 4) : sgn4 (-a) = sgn4 a := by
  fin_cases a <;> decide

private lemma sgn4_eq_pm_one (a : ZMod 4) : sgn4 a = 1 ∨ sgn4 a = -1 := by
  fin_cases a <;> decide

private lemma sgn4_add_two (a : ZMod 4) : sgn4 (a + 2) = sgn4 a := by
  fin_cases a <;> decide

private lemma exists_sign_mul_prime_mul_pow_zmod_prime {p : ℕ} [NeZero p]
    (hp : p.Prime) (f : ZMod p → ℤ)
    (hf : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ‖∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val‖ ^ 2 = (p : ℝ) ^ 2) :
    ∃ (ε : ℤ) (j : ZMod p), (ε = 1 ∨ ε = -1) ∧
      ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
        ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val = (ε * p : ℂ) * ζ ^ j.val := by
  have : Fact p.Prime := ⟨hp⟩
  let ep1 : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have hep1_val : ∀ x : ZMod (p ^ 1), (ep1 x).val = x.val := fun x ↦ by
    rw [show ep1 x = (x.val : ZMod p) by rw [← map_natCast ep1 x.val, ZMod.natCast_zmod_val],
      ZMod.val_natCast_of_lt (by simpa [pow_one] using ZMod.val_lt x)]
  have hsum_eq : ∀ ζ : ℂ,
      ∑ x : ZMod (p ^ 1), (f (ep1 x) : ℂ) * ζ ^ x.val =
        ∑ x : ZMod p, (f x : ℂ) * ζ ^ x.val :=
    fun ζ ↦ Fintype.sum_equiv ep1.toEquiv _ _ fun x ↦ by simp [hep1_val]
  obtain ⟨ε, j₁, hε, hj₁⟩ :=
    PaperLib.Cyclotomic.exists_sign_mul_prime_mul_pow_of_normSq_eq_prime_sq
      (a := 1) Nat.one_pos (fun x ↦ f (ep1 x))
      (fun ζ hζ ↦ by rw [hsum_eq]; exact hf ζ (by simpa [pow_one] using hζ))
  exact ⟨ε, ep1 j₁, hε, fun ζ hζ ↦ by
    rw [← hsum_eq, hep1_val]; exact hj₁ ζ (by simpa [pow_one] using hζ)⟩

private lemma complex_I_pow_four : (Complex.I : ℂ) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num

private lemma neg_complex_I_pow_four : (-Complex.I : ℂ) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; simp

private lemma c4_ortho (k k' : ZMod 4) :
    (1 : ℂ) + (sgn4 k : ℂ) * (sgn4 k' : ℂ) +
        Complex.I ^ (-k).val * Complex.I ^ k'.val +
        (-Complex.I) ^ (-k).val * (-Complex.I) ^ k'.val =
      if k' = k then 4 else 0 := by
  have hs : sgn4 k * sgn4 k' = sgn4 (k' - k) := by
    rw [sub_eq_add_neg, sgn4_add, sgn4_neg, mul_comm]
  have hite : (if k' = k then (4 : ℂ) else 0) = if k' - k = 0 then 4 else 0 := by
    simp [sub_eq_zero]
  rw [← Int.cast_mul, hs, ← zmod_pow_add' complex_I_pow_four,
    ← zmod_pow_add' neg_complex_I_pow_four, neg_add_eq_sub, hite]
  generalize k' - k = m
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by revert m; decide
  rcases hm with rfl | rfl | rfl | rfl
  · rw [show sgn4 0 = 1 by decide, show (0 : ZMod 4).val = 0 by decide]; norm_num
  · rw [show sgn4 1 = -1 by decide, show (1 : ZMod 4).val = 1 by decide,
      ite_eq_right_iff.mpr (by decide)]; push_cast; ring
  · rw [show sgn4 2 = 1 by decide, show (2 : ZMod 4).val = 2 by decide,
      ite_eq_right_iff.mpr (by decide)]; push_cast; ring_nf; simp [Complex.I_sq]
  · rw [show sgn4 3 = -1 by decide, show (3 : ZMod 4).val = 3 by decide,
      ite_eq_right_iff.mpr (by decide)]; push_cast; ring

private lemma star_isPrimitiveRoot {p : ℕ} (hp : p.Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) : IsPrimitiveRoot (star ζ) p := by
  have hnorm : ‖ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hp.ne_zero).mp
      (by rw [← norm_pow, hζ.pow_eq_one, norm_one])
  have hmul : ζ * star ζ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hnorm]; norm_num
  have hmul2 : ζ * ζ ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.pos, hζ.pow_eq_one]
  have h1 : star ζ = ζ ^ (p - 1) :=
    mul_left_cancel₀ (hζ.ne_zero hp.ne_zero) (hmul.trans hmul2.symm)
  rw [h1]
  exact hζ.pow_of_coprime (p - 1) ((Nat.coprime_self_sub_left hp.pos).mpr (Nat.coprime_one_left p))

private lemma projDir_add {p : ℕ} (d : Option (ZMod p)) (u v : ZMod p × ZMod p) :
    PaperLib.Cyclotomic.projDir d (u + v) =
      PaperLib.Cyclotomic.projDir d u + PaperLib.Cyclotomic.projDir d v := by
  cases d with
  | none => simp
  | some m => simp; ring

end PrivateHelpers

/-! ### Section 1: Nonexistence in `G6` and `G8` -/

section AbelianAndDihedralPlane

/-- Nonexistence of Menon difference sets in `IiamsG6 p` for every prime `p ≥ 5`. -/
theorem not_exists_isMenonDifferenceSet_iiamsG6 {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∃ D : Finset (IiamsG6 p), D.IsMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  have hcard : Fintype.card (IiamsG6 p) = 4 * p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_iiamsG6]
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨E, hE⟩ := exists_menon_sub_of_menon hp hcard hD
  let f : ZMod 2 × ZMod 2 → ZMod p × ZMod p → ℤ :=
    fun q v ↦ if Multiplicative.ofAdd (v, q) ∈ E then 1 else 0
  let S : ZMod 2 × ZMod 2 → ℤ := fun q ↦ ∑ v : ZMod p × ZMod p, f q v
  let πV4 : IiamsG6 p →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (Multiplicative.toAdd g).2
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hfibV4 : ∀ q : ZMod 2 × ZMod 2,
      #((univ : Finset (IiamsG6 p)).filter fun g ↦ Multiplicative.toAdd (πV4 g) = q) = p ^ 2 := by
    intro q
    refine (card_bij (fun g _ ↦ (Multiplicative.toAdd g).1) (fun _ _ ↦ mem_univ _)
      (fun g₁ hg₁ g₂ hg₂ h1 ↦ Multiplicative.toAdd.injective
        (Prod.ext h1 ((mem_filter.mp hg₁).2.trans (mem_filter.mp hg₂).2.symm)))
      (fun v _ ↦ ⟨Multiplicative.ofAdd (v, q), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)).trans ?_
    simp [ZMod.card, sq]
  have hS_eq : ∀ q : ZMod 2 × ZMod 2,
      fiberCount (fun g ↦ Multiplicative.toAdd (πV4 g)) E q = S q := fun q ↦ by
    rw [fiberCount_def]
    have hsum : S q = #((univ : Finset (ZMod p × ZMod p)).filter
        fun v ↦ Multiplicative.ofAdd (v, q) ∈ E) := by
      simp [S, f, sum_boole]
    rw [hsum]
    refine congrArg Nat.cast (card_bij (fun g _ ↦ (Multiplicative.toAdd g).1) ?_ ?_ ?_)
    · intro g hg
      have hge := mem_filter.mp hg
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hpair : Multiplicative.ofAdd ((Multiplicative.toAdd g).1, q) = g := by
        rw [← hge.2]; exact ofAdd_toAdd g
      rw [hpair]; exact hge.1
    · intro g₁ hg₁ g₂ hg₂ h1
      exact Multiplicative.toAdd.injective
        (Prod.ext h1 ((mem_filter.mp hg₁).2.trans (mem_filter.mp hg₂).2.symm))
    · intro v hv
      exact ⟨Multiplicative.ofAdd (v, q), mem_filter.mpr ⟨(mem_filter.mp hv).2, rfl⟩, rfl⟩
  obtain ⟨_, hsumV4, hconvV4⟩ := fiberCount_add_conv_of_menon hp hE πV4 hfibV4
  have hS_val : ∀ q : ZMod 2 × ZMod 2,
      2 * S q = (p : ℤ) ^ 2 + p ∨ 2 * S q = (p : ℤ) ^ 2 - p := by
    have hv4 := v4_coset_sizes_of_conv hp_odd
      (fun q ↦ fiberCount (fun g ↦ Multiplicative.toAdd (πV4 g)) E q) hsumV4 hconvV4
    intro q; simpa only [hS_eq q] using hv4 q
  let πd : Option (ZMod p) → IiamsG6 p →* Multiplicative (ZMod p × (ZMod 2 × ZMod 2)) :=
    fun d ↦
      { toFun := fun g ↦
          Multiplicative.ofAdd (PaperLib.Cyclotomic.projDir d (Multiplicative.toAdd g).1,
            (Multiplicative.toAdd g).2)
        map_one' := by
          apply Multiplicative.toAdd.injective
          cases d <;> simp
        map_mul' := fun x y ↦ by
          apply Multiplicative.toAdd.injective
          simp [projDir_add] }
  have hfibd : ∀ (d : Option (ZMod p)) (aq : ZMod p × (ZMod 2 × ZMod 2)),
      #((univ : Finset (IiamsG6 p)).filter fun g ↦ Multiplicative.toAdd (πd d g) = aq) = p := by
    intro d ⟨a, q⟩
    cases d with
    | none =>
      refine (card_bij (fun g _ ↦ (Multiplicative.toAdd g).1.2) (fun _ _ ↦ mem_univ _) ?_ ?_).trans
        (by simp [ZMod.card])
      · intro g₁ hg₁ g₂ hg₂ h2
        have e1 := (mem_filter.mp hg₁).2; have e2 := (mem_filter.mp hg₂).2
        simp only [πd, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
          PaperLib.Cyclotomic.projDir_none] at e1 e2
        exact Multiplicative.toAdd.injective
          (Prod.ext (Prod.ext ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm) h2)
            ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm))
      · intro t _
        exact ⟨Multiplicative.ofAdd ((a, t), q),
          mem_filter.mpr ⟨mem_univ _, by simp [πd]⟩, rfl⟩
    | some m =>
      refine (card_bij (fun g _ ↦ (Multiplicative.toAdd g).1.1) (fun _ _ ↦ mem_univ _) ?_ ?_).trans
        (by simp [ZMod.card])
      · intro g₁ hg₁ g₂ hg₂ h1
        have e1 := (mem_filter.mp hg₁).2; have e2 := (mem_filter.mp hg₂).2
        simp only [πd, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
          PaperLib.Cyclotomic.projDir_some] at e1 e2
        have h2 : (Multiplicative.toAdd g₁).1.2 = (Multiplicative.toAdd g₂).1.2 := by
          have ha1 := (Prod.mk.inj e1).1; have ha2 := (Prod.mk.inj e2).1
          rw [h1] at ha1; linear_combination ha1 - ha2
        exact Multiplicative.toAdd.injective
          (Prod.ext (Prod.ext h1 h2) ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm))
      · intro t _
        exact ⟨Multiplicative.ofAdd ((t, a + m * t), q),
          mem_filter.mpr ⟨mem_univ _, by simp [πd]⟩, rfl⟩
  let F : Option (ZMod p) → ZMod 2 × ZMod 2 → ZMod p → ℤ :=
    fun d q a ↦ fiberCount (fun g ↦ Multiplicative.toAdd (πd d g)) E (a, q)
  have hF_char : ∀ (d : Option (ZMod p)) (q : ZMod 2 × ZMod 2) (ζ : ℂ),
      ∑ v : ZMod p × ZMod p, (f q v : ℂ) * ζ ^ (PaperLib.Cyclotomic.projDir d v).val =
        ∑ a : ZMod p, (F d q a : ℂ) * ζ ^ a.val := by
    intro d q ζ
    have hF_eq : ∀ a : ZMod p,
        F d q a = ∑ v : ZMod p × ZMod p,
          if PaperLib.Cyclotomic.projDir d v = a then f q v else 0 := by
      intro a
      rw [show F d q a = #((E.filter fun g ↦ Multiplicative.toAdd (πd d g) = (a, q))) from
        fiberCount_def _ _ _]
      have hrhs : (∑ v : ZMod p × ZMod p,
            if PaperLib.Cyclotomic.projDir d v = a then f q v else 0) =
          #((univ : Finset (ZMod p × ZMod p)).filter
            fun v ↦ PaperLib.Cyclotomic.projDir d v = a ∧ Multiplicative.ofAdd (v, q) ∈ E) := by
        rw [← sum_boole]
        refine sum_congr rfl fun v _ ↦ ?_
        dsimp only [f]; split_ifs <;> simp_all
      rw [hrhs]
      refine congrArg Nat.cast (card_bij (fun g _ ↦ (Multiplicative.toAdd g).1) ?_ ?_ ?_)
      · intro g hg
        have hge := mem_filter.mp hg
        have heq := hge.2
        simp only [πd, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at heq
        refine mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj heq).1, ?_⟩
        have hpair : Multiplicative.ofAdd ((Multiplicative.toAdd g).1, q) = g := by
          rw [← (Prod.mk.inj heq).2]; exact ofAdd_toAdd g
        rw [hpair]; exact hge.1
      · intro g₁ hg₁ g₂ hg₂ h1
        have e1 := (mem_filter.mp hg₁).2; have e2 := (mem_filter.mp hg₂).2
        simp only [πd, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at e1 e2
        exact Multiplicative.toAdd.injective
          (Prod.ext h1 ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm))
      · intro v hv
        have hve := (mem_filter.mp hv).2
        refine ⟨Multiplicative.ofAdd (v, q), mem_filter.mpr ⟨hve.2, ?_⟩, rfl⟩
        simp [πd, hve.1]
    simp_rw [hF_eq, Int.cast_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [sum_eq_single (PaperLib.Cyclotomic.projDir d v) (fun a _ ha ↦ by simp [Ne.symm ha])
      (fun hv ↦ absurd (mem_univ _) hv)]
    simp
  have hdir : ∀ d : Option (ZMod p), ∃ (q₀ : ZMod 2 × ZMod 2) (ε : ℤ) (c : ZMod p),
      (ε = 1 ∨ ε = -1) ∧
      (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
        ∑ a : ZMod p, (F d q₀ a : ℂ) * ζ ^ a.val = (ε * p : ℂ) * ζ ^ c.val) ∧
      (∀ q : ZMod 2 × ZMod 2, q ≠ q₀ → ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
        ∑ a : ZMod p, (F d q a : ℂ) * ζ ^ a.val = 0) := by
    intro d
    obtain ⟨_, _, hconvd⟩ := fiberCount_add_conv_of_menon hp hE (πd d) (hfibd d)
    exact v4_four_charSum_unique hp hp5 (F d) fun r ζ hζ ↦
      zmod_v4_char_normSq hp (fun aq ↦ fiberCount (fun g ↦ Multiplicative.toAdd (πd d g)) E aq)
        ((p : ℤ) * ((p : ℤ) ^ 2 - p)) hconvd r hζ
  choose q₀ ε c hε hq₀ hne using hdir
  let N : ZMod 2 × ZMod 2 → ℕ :=
    fun q ↦ #((univ : Finset (Option (ZMod p))).filter fun d ↦ q₀ d = q)
  have hsumN : ∑ q : ZMod 2 × ZMod 2, N q = p + 1 := by
    have hfib := card_eq_sum_card_fiberwise (f := q₀) (s := (univ : Finset (Option (ZMod p))))
      (t := (univ : Finset (ZMod 2 × ZMod 2))) (fun _ _ ↦ mem_univ _)
    rw [← hfib, card_univ, Fintype.card_option, ZMod.card]
  have hex_q : ∃ q : ZMod 2 × ZMod 2, 4 * N q ≤ p + 1 := by
    by_contra hall; push Not at hall
    have hlt : ∑ _q : ZMod 2 × ZMod 2, (p + 1) < ∑ q : ZMod 2 × ZMod 2, 4 * N q :=
      sum_lt_sum_of_nonempty univ_nonempty fun q _ ↦ hall q
    rw [sum_const, card_univ, ← mul_sum, hsumN] at hlt
    have hc4 : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
    rw [hc4, smul_eq_mul] at hlt; omega
  obtain ⟨q, hNq⟩ := hex_q
  let w : Option (ZMod p) → ℤ := fun d ↦ if q₀ d = q then ε d else 0
  have : Fact p.Prime := ⟨hp⟩
  have hinv := PaperLib.Cyclotomic.zmod_prime_prod_fourier_inversion (f q) (S q)
    (fun d ↦ w d * p) c rfl
    (fun d ζ hζ ↦ by
      rw [hF_char d q ζ]
      by_cases hd : q₀ d = q
      · rw [← hd, hq₀ d ζ hζ]; simp [w, hd]
      · rw [hne d q (Ne.symm hd) ζ hζ]; simp [w, hd])
    (0, 0)
  let K : ℤ := ∑ d : Option (ZMod p),
    if PaperLib.Cyclotomic.projDir d (0, 0) = c d then w d else 0
  let W : ℤ := ∑ d : Option (ZMod p), w d
  have hsum_w : ∑ d : Option (ZMod p),
      w d * (p : ℤ) *
          (if PaperLib.Cyclotomic.projDir d (0, 0) = c d then (p : ℤ) - 1 else -1) =
        (p : ℤ) * ((p : ℤ) * K - W) := by
    have hterm : ∀ d : Option (ZMod p),
        w d * (p : ℤ) *
            (if PaperLib.Cyclotomic.projDir d (0, 0) = c d then (p : ℤ) - 1 else -1) =
          (p : ℤ) * ((p : ℤ) *
            (if PaperLib.Cyclotomic.projDir d (0, 0) = c d then w d else 0) - w d) := fun d ↦ by
      split_ifs <;> ring
    simp_rw [hterm, ← mul_sum, sum_sub_distrib, ← mul_sum]; rfl
  rw [hsum_w] at hinv
  have hσ_ex : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ 2 * S q = (p : ℤ) ^ 2 + σ * p := by
    rcases hS_val q with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨σ, hσ, hSq⟩ := hσ_ex
  let R : ℤ := σ - 2 * W
  have hdvd : (p : ℤ) ∣ R := by
    have hmul : (p : ℤ) * R = (p : ℤ) * ((p : ℤ) * (2 * f q (0, 0) - 1 - 2 * K)) := by
      dsimp only [R]; linear_combination -2 * hinv - hSq
    have hR : R = (p : ℤ) * (2 * f q (0, 0) - 1 - 2 * K) :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hmul
    exact ⟨2 * f q (0, 0) - 1 - 2 * K, hR⟩
  have hR0 : R ≠ 0 := by rcases hσ with rfl | rfl <;> dsimp only [R] <;> omega
  have hW_le : |W| ≤ (N q : ℤ) := by
    have htri := abs_sum_le_sum_abs w (univ : Finset (Option (ZMod p)))
    have habs_w : ∑ d : Option (ZMod p), |w d| = (N q : ℤ) := by
      have hterm : ∀ d : Option (ZMod p), |w d| = if q₀ d = q then (1 : ℤ) else 0 := fun d ↦ by
        dsimp only [w]
        split_ifs
        · rcases hε d with h1 | h1 <;> simp [h1]
        · simp
      simp_rw [hterm, sum_boole]; rfl
    exact htri.trans_eq habs_w
  have hR_lt : |R| < (p : ℤ) := by
    have h1 : |R| ≤ 1 + 2 * |W| := by
      rcases hσ with rfl | rfl <;> dsimp only [R] <;>
        rcases abs_cases W with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases (1 - 2 * W) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases (-1 - 2 * W) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    omega
  have hp_le : (p : ℤ) ≤ |R| := by
    rcases abs_cases R with ⟨hR, hpos⟩ | ⟨hR, hneg⟩
    · rw [hR]; exact Int.le_of_dvd (by omega) hdvd
    · rw [hR]; exact Int.le_of_dvd (by omega) hdvd.neg_right
  omega

/-- Nonexistence of Menon difference sets in `IiamsG8 p` for every prime `p ≥ 5` (via Dillon's
Dihedral Trick reducing to `IiamsG6 p`). -/
theorem not_exists_isMenonDifferenceSet_iiamsG8 {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∃ D : Finset (IiamsG8 p), D.IsMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  have hcard : Fintype.card (IiamsG8 p) = 4 * p ^ 2 := by
    rw [GeneralizedDihedral.card_eq_two_mul, Fintype.card_congr Multiplicative.toAdd,
      Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]; ring
  obtain ⟨E, hE⟩ := exists_menon_sub_of_menon hp hcard hD
  let ι : Multiplicative ((ZMod p × ZMod p) × ZMod 2) →* IiamsG6 p :=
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
  let g₀ : IiamsG6 p := Multiplicative.ofAdd ((0, 0), (0, 1))
  have hg₀ : ∀ h, ι h ≠ g₀ := fun h hh ↦ by
    have := congrArg (fun z ↦ (Multiplicative.toAdd z).2.2) hh
    exact (by decide : (0 : ZMod 2) ≠ 1) this
  have hcover : ∀ x : IiamsG6 p, (∃ h, x = ι h) ∨ (∃ h, x = ι h * g₀) := fun x ↦ by
    rcases hx : Multiplicative.toAdd x with ⟨v, b, c⟩
    have hx' : x = Multiplicative.ofAdd (v, b, c) := by rw [← hx, ofAdd_toAdd]
    have hc : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hc c with rfl | rfl
    · left; exact ⟨Multiplicative.ofAdd (v, b), hx'⟩
    · right; refine ⟨Multiplicative.ofAdd (v, b), ?_⟩
      rw [hx']; apply Multiplicative.toAdd.injective; ext <;> simp [ι, g₀]
  have htrans :=
    PaperLib.GeneralizedDihedral.isMulDifferenceSet_dillonTransferredSet ι hι hg₀ hcover hE
  exact not_exists_isMenonDifferenceSet_iiamsG6 hp hp5 ⟨_, isMenonDifferenceSet_of_sub htrans⟩

end AbelianAndDihedralPlane

/-! ### Section 2: Nonexistence in `G7` and `G9` -/

section DihedralProducts

/-- Nonexistence of Menon difference sets in `IiamsG7 p` for every prime `p ≥ 5`. -/
theorem not_exists_isMenonDifferenceSet_iiamsG7 {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∃ D : Finset (IiamsG7 p), D.IsMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  have hcard : Fintype.card (IiamsG7 p) = 4 * p ^ 2 := by
    rw [Fintype.card_prod, GeneralizedDihedral.card_eq_two_mul,
      Fintype.card_congr Multiplicative.toAdd, Fintype.card_congr Multiplicative.toAdd,
      Fintype.card_prod, ZMod.card, ZMod.card]; ring
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨E, hE⟩ := exists_menon_sub_of_menon hp hcard hD
  let φ : IiamsG7 p →* Multiplicative (ZMod p × (ZMod 2 × ZMod 2)) :=
    { toFun := fun g ↦
        Multiplicative.ofAdd ((Multiplicative.toAdd g.2).1,
          (Multiplicative.toAdd g.1.right, (Multiplicative.toAdd g.2).2))
      map_one' := rfl
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        simp [SemidirectProduct.mul_right] }
  have hfib : ∀ aq : ZMod p × (ZMod 2 × ZMod 2),
      #((univ : Finset (IiamsG7 p)).filter fun g ↦ Multiplicative.toAdd (φ g) = aq) = p := by
    rintro ⟨a, q1, q2⟩
    refine (card_bij (fun g _ ↦ Multiplicative.toAdd g.1.left) (fun _ _ ↦ mem_univ _) ?_ ?_).trans
      (by simp [ZMod.card])
    · intro g₁ hg₁ g₂ hg₂ hl
      have e1 := (mem_filter.mp hg₁).2; have e2 := (mem_filter.mp hg₂).2
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at e1 e2
      have hr : g₁.1.right = g₂.1.right := Multiplicative.toAdd.injective
        ((Prod.mk.inj (Prod.mk.inj e1).2).1.trans (Prod.mk.inj (Prod.mk.inj e2).2).1.symm)
      have h2 : g₁.2 = g₂.2 := Multiplicative.toAdd.injective (Prod.ext
        ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
        ((Prod.mk.inj (Prod.mk.inj e1).2).2.trans (Prod.mk.inj (Prod.mk.inj e2).2).2.symm))
      exact Prod.ext (SemidirectProduct.ext (Multiplicative.toAdd.injective hl) hr) h2
    · intro u _
      exact ⟨(⟨Multiplicative.ofAdd u, Multiplicative.ofAdd q1⟩, Multiplicative.ofAdd (a, q2)),
        mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  let πV4 : IiamsG7 p →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun g ↦
        Multiplicative.ofAdd (Multiplicative.toAdd g.1.right, (Multiplicative.toAdd g.2).2)
      map_one' := rfl
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        simp [SemidirectProduct.mul_right] }
  have hfibV4 : ∀ q : ZMod 2 × ZMod 2,
      #((univ : Finset (IiamsG7 p)).filter fun g ↦ Multiplicative.toAdd (πV4 g) = q) = p ^ 2 := by
    rintro ⟨q1, q2⟩
    refine (card_bij (fun g _ ↦ (Multiplicative.toAdd g.1.left, (Multiplicative.toAdd g.2).1))
      (fun _ _ ↦ mem_univ _) ?_ ?_).trans (by simp [ZMod.card, sq])
    · intro g₁ hg₁ g₂ hg₂ h12
      have e1 := (mem_filter.mp hg₁).2; have e2 := (mem_filter.mp hg₂).2
      simp only [πV4, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at e1 e2
      have hr : g₁.1.right = g₂.1.right := Multiplicative.toAdd.injective
        ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
      have h2 : g₁.2 = g₂.2 := Multiplicative.toAdd.injective (Prod.ext
        (Prod.mk.inj h12).2 ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm))
      exact Prod.ext
        (SemidirectProduct.ext (Multiplicative.toAdd.injective (Prod.mk.inj h12).1) hr) h2
    · rintro ⟨u, a⟩ _
      exact ⟨(⟨Multiplicative.ofAdd u, Multiplicative.ofAdd q1⟩, Multiplicative.ofAdd (a, q2)),
        mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨hbd, _, hconv⟩ := fiberCount_add_conv_of_menon hp hE φ hfib
  obtain ⟨_, hsumV4, hconvV4⟩ := fiberCount_add_conv_of_menon hp hE πV4 hfibV4
  let F : ZMod 2 × ZMod 2 → ZMod p → ℤ :=
    fun q x ↦ fiberCount (fun g ↦ Multiplicative.toAdd (φ g)) E (x, q)
  let S : ZMod 2 × ZMod 2 → ℤ :=
    fun q ↦ fiberCount (fun g ↦ Multiplicative.toAdd (πV4 g)) E q
  have hS_val := v4_coset_sizes_of_conv hp_odd S hsumV4 hconvV4
  have hF_sum : ∀ q : ZMod 2 × ZMod 2, ∑ x : ZMod p, F q x = S q := by
    intro q
    have hnat : ∑ x : ZMod p, #(E.filter fun g ↦ Multiplicative.toAdd (φ g) = (x, q)) =
        #(E.filter fun g ↦ Multiplicative.toAdd (πV4 g) = q) := by
      have h := card_eq_sum_card_fiberwise
        (f := fun g : IiamsG7 p ↦ (Multiplicative.toAdd g.2).1)
        (s := E.filter fun g ↦ Multiplicative.toAdd (πV4 g) = q)
        (t := (univ : Finset (ZMod p))) (fun _ _ ↦ mem_univ _)
      rw [h]
      refine sum_congr rfl fun x _ ↦ ?_
      congr 1; ext g
      simp only [mem_filter, φ, πV4, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Prod.mk.injEq]
      tauto
    simp only [F, S, fiberCount_def]; exact_mod_cast hnat
  obtain ⟨q₀, ε, j₀, hε, hchar, _⟩ := v4_four_charSum_unique hp hp5 F fun r ζ hζ ↦
    zmod_v4_char_normSq hp (fun aq ↦ fiberCount (fun g ↦ Multiplicative.toAdd (φ g)) E aq)
      ((p : ℤ) * ((p : ℤ) ^ 2 - p)) hconv r hζ
  exact false_of_charSum_eq_and_bounds hp hp5 (F q₀) (fun x ↦ hbd (x, q₀)) (S q₀)
    (hF_sum q₀) (hS_val q₀) ε hε j₀ hchar

/-- Nonexistence of Menon difference sets in `IiamsG9 p` for every prime `p ≥ 5`. -/
theorem not_exists_isMenonDifferenceSet_iiamsG9 {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∃ D : Finset (IiamsG9 p), D.IsMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  have hcard : Fintype.card (IiamsG9 p) = 4 * p ^ 2 := by
    rw [Fintype.card_prod, GeneralizedDihedral.card_eq_two_mul,
      Fintype.card_congr Multiplicative.toAdd, ZMod.card]; ring
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨E, hE⟩ := exists_menon_sub_of_menon hp hcard hD
  have hneg2 : ∀ c : ZMod 2, -c = c := by decide
  let φ : IiamsG9 p →* GeneralizedDihedral (Multiplicative (ZMod p × ZMod 2)) :=
    { toFun := fun g ↦
        ⟨Multiplicative.ofAdd (Multiplicative.toAdd g.1.left, Multiplicative.toAdd g.2.right),
          g.1.right⟩
      map_one' := rfl
      map_mul' := fun x y ↦ by
        refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl
        simp only [Prod.fst_mul, Prod.snd_mul, SemidirectProduct.mul_left,
          SemidirectProduct.mul_right, GeneralizedDihedral.action_apply, toAdd_mul, toAdd_ofAdd]
        split_ifs
        · rfl
        · ext
          · simp
          · simp [hneg2] }
  have hfib : ∀ h : GeneralizedDihedral (Multiplicative (ZMod p × ZMod 2)),
      #((univ : Finset (IiamsG9 p)).filter fun g ↦ φ g = h) = p := by
    rintro ⟨u, s⟩
    refine (card_bij (fun g _ ↦ Multiplicative.toAdd g.2.left) (fun _ _ ↦ mem_univ _) ?_ ?_).trans
      (by simp [ZMod.card])
    · intro g₁ hg₁ g₂ hg₂ hl2
      have e1 := (mem_filter.mp hg₁).2; have e2 := (mem_filter.mp hg₂).2
      have hl := (congrArg (fun z ↦ Multiplicative.toAdd z.left) e1).trans
        (congrArg (fun z ↦ Multiplicative.toAdd z.left) e2).symm
      have hr := (congrArg SemidirectProduct.right e1).trans
        (congrArg SemidirectProduct.right e2).symm
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at hl hr
      exact Prod.ext
        (SemidirectProduct.ext (Multiplicative.toAdd.injective (Prod.mk.inj hl).1) hr)
        (SemidirectProduct.ext (Multiplicative.toAdd.injective hl2)
          (Multiplicative.toAdd.injective (Prod.mk.inj hl).2))
    · intro t _
      exact ⟨(⟨Multiplicative.ofAdd (Multiplicative.toAdd u).1, s⟩,
          ⟨Multiplicative.ofAdd t, Multiplicative.ofAdd (Multiplicative.toAdd u).2⟩),
        mem_filter.mpr ⟨mem_univ _, SemidirectProduct.ext (by simp [φ]) rfl⟩, rfl⟩
  obtain ⟨hbd, _, hrot, hrefl⟩ := dihedral_fiber_conv_of_menon hp hE φ hfib
  let a : ZMod p × ZMod 2 → ℤ :=
    fun xc ↦ fiberCount φ E (GeneralizedDihedral.rot (Multiplicative.ofAdd xc))
  let b : ZMod p × ZMod 2 → ℤ :=
    fun xc ↦ fiberCount φ E (GeneralizedDihedral.refl (Multiplicative.ofAdd xc))
  let F : ZMod 2 × ZMod 2 → ZMod p → ℤ := fun sc x ↦ if sc.1 = 0 then a (x, sc.2) else b (x, sc.2)
  have hnorm : ∀ (r : ZMod 2 × ZMod 2) (ζ : ℂ), IsPrimitiveRoot ζ p →
      ‖∑ x : ZMod p, ((∑ q : ZMod 2 × ZMod 2, sgnV4 r q * F q x : ℤ) : ℂ) * ζ ^ x.val‖ ^ 2 =
        (p : ℝ) ^ 2 := by
    intro r ζ hζ
    let χ : ZMod p × ZMod 2 → ℂ := fun xc ↦ (sgn2 r.2 xc.2 : ℂ) * ζ ^ xc.1.val
    have hχ0 : χ 0 = 1 := by simp [χ, sgn2_zero_right]
    have hχadd : ∀ u v : ZMod p × ZMod 2, χ (u + v) = χ u * χ v := fun u v ↦ by
      simp only [χ, Prod.fst_add, Prod.snd_add, sgn2_add_right, Int.cast_mul,
        zmod_pow_add' hζ.pow_eq_one]
      ring
    have hχneg : ∀ u : ZMod p × ZMod 2, χ (-u) = star (χ u) := fun u ↦ by
      simp only [χ, Prod.fst_neg, Prod.snd_neg, sgn2_neg_right, zmod_pow_neg_eq_star hζ.pow_eq_one,
        star_mul', Complex.star_def, map_intCast]
    have hχsum : ∑ u : ZMod p × ZMod 2, χ u = 0 := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ x : ZMod p,
          ∑ c : ZMod 2, (sgn2 r.2 c : ℂ) * ζ ^ x.val =
            (∑ c : ZMod 2, (sgn2 r.2 c : ℂ)) * ζ ^ x.val := fun x ↦ (sum_mul _ _ _).symm
      simp_rw [χ, hinner, ← mul_sum, zmod_sum_pow_zero hζ hp.one_lt, mul_zero]
    obtain ⟨hsq, hmul⟩ := dihedral_char_dichotomy a b ((p : ℤ) * ((p : ℤ) ^ 2 - p)) p hrot hrefl
      χ hχ0 hχadd hχneg hχsum
    let X : ℂ := ∑ u : ZMod p × ZMod 2, (a u : ℂ) * χ u
    let Y : ℂ := ∑ u : ZMod p × ZMod 2, (b u : ℂ) * χ u
    have hsplit : ∑ x : ZMod p,
        ((∑ q : ZMod 2 × ZMod 2, sgnV4 r q * F q x : ℤ) : ℂ) * ζ ^ x.val =
          X + (sgn2 r.1 1 : ℂ) * Y := by
      have hu2 : (univ : Finset (ZMod 2)) = {0, 1} := by decide
      have hX : X = ∑ x : ZMod p, ((∑ c : ZMod 2, sgn2 r.2 c * a (x, c) : ℤ) : ℂ) * ζ ^ x.val := by
        dsimp only [X, χ]; rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [Int.cast_sum, Int.cast_mul, sum_mul]
        exact sum_congr rfl fun c _ ↦ by ring
      have hY : Y = ∑ x : ZMod p, ((∑ c : ZMod 2, sgn2 r.2 c * b (x, c) : ℤ) : ℂ) * ζ ^ x.val := by
        dsimp only [Y, χ]; rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [Int.cast_sum, Int.cast_mul, sum_mul]
        exact sum_congr rfl fun c _ ↦ by ring
      rw [hX, hY, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_prod_type, hu2, sum_insert (by decide), sum_singleton]
      simp only [F, sgn2_mul_sgn2, sgn2_zero_right, one_mul, ite_true,
        show (1 : ZMod 2) ≠ 0 by decide, ite_false, Int.cast_add, Int.cast_mul,
        Int.cast_sum, mul_assoc, ← mul_sum]
      ring
    rw [hsplit]
    rcases mul_eq_zero.mp hmul with hX0 | hY0
    · change X = 0 at hX0
      change ‖X‖ ^ 2 + ‖Y‖ ^ 2 = (p : ℝ) ^ 2 at hsq
      rw [hX0, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
      rw [hX0, zero_add, norm_mul, mul_pow]
      have hn : ‖(sgn2 r.1 1 : ℂ)‖ = 1 := by
        rcases sgn2_eq_pm_one r.1 1 with h1 | h1 <;> simp [h1]
      rw [hn, one_pow, one_mul]; exact hsq
    · change Y = 0 at hY0
      change ‖X‖ ^ 2 + ‖Y‖ ^ 2 = (p : ℝ) ^ 2 at hsq
      rw [hY0, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
      rw [hY0, mul_zero, add_zero]; exact hsq
  let πV4 : IiamsG9 p →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun g ↦
        Multiplicative.ofAdd (Multiplicative.toAdd g.1.right, Multiplicative.toAdd g.2.right)
      map_one' := rfl
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        simp [SemidirectProduct.mul_right] }
  have hfibV4 : ∀ q : ZMod 2 × ZMod 2,
      #((univ : Finset (IiamsG9 p)).filter fun g ↦ Multiplicative.toAdd (πV4 g) = q) = p ^ 2 := by
    rintro ⟨q1, q2⟩
    refine (card_bij (fun g _ ↦ (Multiplicative.toAdd g.1.left, Multiplicative.toAdd g.2.left))
      (fun _ _ ↦ mem_univ _) ?_ ?_).trans (by simp [ZMod.card, sq])
    · intro g₁ hg₁ g₂ hg₂ h12
      have e1 := (mem_filter.mp hg₁).2; have e2 := (mem_filter.mp hg₂).2
      simp only [πV4, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at e1 e2
      exact Prod.ext
        (SemidirectProduct.ext (Multiplicative.toAdd.injective (Prod.mk.inj h12).1)
          (Multiplicative.toAdd.injective ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)))
        (SemidirectProduct.ext (Multiplicative.toAdd.injective (Prod.mk.inj h12).2)
          (Multiplicative.toAdd.injective ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm)))
    · rintro ⟨u, v⟩ _
      exact ⟨(⟨Multiplicative.ofAdd u, Multiplicative.ofAdd q1⟩,
          ⟨Multiplicative.ofAdd v, Multiplicative.ofAdd q2⟩),
        mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨_, hsumV4, hconvV4⟩ := fiberCount_add_conv_of_menon hp hE πV4 hfibV4
  let S : ZMod 2 × ZMod 2 → ℤ := fun q ↦ fiberCount (fun g ↦ Multiplicative.toAdd (πV4 g)) E q
  have hS_val := v4_coset_sizes_of_conv hp_odd S hsumV4 hconvV4
  have hF_sum : ∀ q : ZMod 2 × ZMod 2, ∑ x : ZMod p, F q x = S q := by
    rintro ⟨s, c⟩
    have hs : s = 0 ∨ s = 1 := by revert s; decide
    have hnat : ∑ x : ZMod p,
          #(E.filter fun g ↦ φ g =
            if s = 0 then GeneralizedDihedral.rot (Multiplicative.ofAdd (x, c))
            else GeneralizedDihedral.refl (Multiplicative.ofAdd (x, c))) =
        #(E.filter fun g ↦ Multiplicative.toAdd (πV4 g) = (s, c)) := by
      have h := card_eq_sum_card_fiberwise
        (f := fun g : IiamsG9 p ↦ Multiplicative.toAdd g.1.left)
        (s := E.filter fun g ↦ Multiplicative.toAdd (πV4 g) = (s, c))
        (t := (univ : Finset (ZMod p))) (fun _ _ ↦ mem_univ _)
      rw [h]
      refine sum_congr rfl fun x _ ↦ ?_
      congr 1; ext g
      simp only [mem_filter]
      rcases hs with rfl | rfl
      · simp only [ite_true]
        constructor
        · rintro ⟨hg, hφ⟩
          have hl := congrArg (fun z ↦ Multiplicative.toAdd z.left) hφ
          have hr := congrArg (fun z ↦ Multiplicative.toAdd z.right) hφ
          simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, GeneralizedDihedral.left_rot,
            GeneralizedDihedral.right_rot, toAdd_ofAdd, toAdd_one] at hl hr
          exact ⟨⟨hg, Prod.ext hr (Prod.mk.inj hl).2⟩, (Prod.mk.inj hl).1⟩
        · rintro ⟨⟨hg, hπ⟩, hx⟩
          simp only [πV4, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at hπ
          refine ⟨hg, SemidirectProduct.ext ?_ ?_⟩
          · rw [GeneralizedDihedral.left_rot]
            exact Multiplicative.toAdd.injective (Prod.ext hx (Prod.mk.inj hπ).2)
          · rw [GeneralizedDihedral.right_rot]
            exact Multiplicative.toAdd.injective (Prod.mk.inj hπ).1
      · simp only [show (1 : ZMod 2) ≠ 0 by decide, ite_false]
        constructor
        · rintro ⟨hg, hφ⟩
          have hl := congrArg (fun z ↦ Multiplicative.toAdd z.left) hφ
          have hr := congrArg (fun z ↦ Multiplicative.toAdd z.right) hφ
          simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, GeneralizedDihedral.left_refl,
            GeneralizedDihedral.right_refl, toAdd_ofAdd] at hl hr
          exact ⟨⟨hg, Prod.ext hr (Prod.mk.inj hl).2⟩, (Prod.mk.inj hl).1⟩
        · rintro ⟨⟨hg, hπ⟩, hx⟩
          simp only [πV4, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at hπ
          refine ⟨hg, SemidirectProduct.ext ?_ ?_⟩
          · rw [GeneralizedDihedral.left_refl]
            exact Multiplicative.toAdd.injective (Prod.ext hx (Prod.mk.inj hπ).2)
          · rw [GeneralizedDihedral.right_refl]
            exact Multiplicative.toAdd.injective (Prod.mk.inj hπ).1
    have hrew : ∀ x : ZMod p, F (s, c) x =
        #(E.filter fun g ↦ φ g =
          if s = 0 then GeneralizedDihedral.rot (Multiplicative.ofAdd (x, c))
          else GeneralizedDihedral.refl (Multiplicative.ofAdd (x, c))) := fun x ↦ by
      dsimp only [F, a, b]; split_ifs <;> rw [fiberCount_def]
    simp_rw [hrew, S, fiberCount_def]; exact_mod_cast hnat
  obtain ⟨q₀, ε, j₀, hε, hchar, _⟩ := v4_four_charSum_unique hp hp5 F hnorm
  have hF_bd : ∀ x : ZMod p, 0 ≤ F q₀ x ∧ F q₀ x ≤ p := fun x ↦ by
    dsimp only [F]; split_ifs
    · exact ⟨(hbd (x, q₀.2)).1, (hbd (x, q₀.2)).2.1⟩
    · exact ⟨(hbd (x, q₀.2)).2.2.1, (hbd (x, q₀.2)).2.2.2⟩
  exact false_of_charSum_eq_and_bounds hp hp5 (F q₀) hF_bd (S q₀)
    (hF_sum q₀) (hS_val q₀) ε hε j₀ hchar

end DihedralProducts

/-! ### Section 3: Nonexistence in `G11` when `p ≡ 3 (mod 4)` -/

section IiamsG11ModThree

/-- Nonexistence of Menon difference sets in any finite group isomorphic to `IiamsG11 p` when
`p ≥ 5` is a prime with `p % 4 = 3`. -/
theorem not_exists_isMenonDifferenceSet_iiamsG11_of_mod_four_eq_three
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p % 4 = 3) (e : G ≃* IiamsG11 p) :
    ¬ ∃ D : Finset G, D.IsMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  let e' : G ≃* SemidirectG11 p := e.trans (iiamsG11MulEquiv hp)
  have hD' : (D.map e'.toEmbedding).IsMenonDifferenceSet :=
    (e'.isMenonDifferenceSet_map_iff).mpr hD
  have hcard : Fintype.card (SemidirectG11 p) = 4 * p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, SemidirectProduct.card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_prod, Nat.card_zmod, Nat.card_zmod]; ring
  obtain ⟨E, hE⟩ := exists_menon_sub_of_menon hp hcard hD'
  have hact_fst : ∀ (k : Multiplicative (ZMod 4)) (v : Multiplicative (ZMod p × ZMod p)),
      (Multiplicative.toAdd
        (zmodFourAction (iiamsG11Aut p) (iiamsG11Aut_iter_four p) k v)).1 =
        (Multiplicative.toAdd v).1 := by
    intro k v
    obtain ⟨k', rfl⟩ := Multiplicative.ofAdd.surjective k
    obtain ⟨v', rfl⟩ := Multiplicative.ofAdd.surjective v
    have hk4 : k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 := by revert k'; decide
    rcases hk4 with rfl | rfl | rfl | rfl
    · change (Multiplicative.toAdd (zmodFourAction _ _ 1 (Multiplicative.ofAdd v'))).1 = _
      simp
    · rw [zmodFourAction_ofAdd_one]; simp
    · rw [zmodFourAction_ofAdd_two_apply]; simp
    · rw [zmodFourAction_ofAdd_three_apply]; simp
  let φ : SemidirectG11 p →* Multiplicative (ZMod p × ZMod 4) :=
    { toFun := fun g ↦
        Multiplicative.ofAdd ((Multiplicative.toAdd g.left).1, Multiplicative.toAdd g.right)
      map_one' := rfl
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd,
          Prod.fst_add, hact_fst]
        rfl }
  have hfib : ∀ ak : ZMod p × ZMod 4,
      #((univ : Finset (SemidirectG11 p)).filter fun g ↦ Multiplicative.toAdd (φ g) = ak) = p := by
    rintro ⟨a, k⟩
    refine (card_bij (fun g _ ↦ (Multiplicative.toAdd g.left).2) (fun _ _ ↦ mem_univ _) ?_ ?_).trans
      (by simp [ZMod.card])
    · intro g₁ hg₁ g₂ hg₂ h2
      have e1 := (mem_filter.mp hg₁).2; have e2 := (mem_filter.mp hg₂).2
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at e1 e2
      exact SemidirectProduct.ext
        (Multiplicative.toAdd.injective
          (Prod.ext ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm) h2))
        (Multiplicative.toAdd.injective ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm))
    · intro b _
      exact ⟨⟨Multiplicative.ofAdd (a, b), Multiplicative.ofAdd k⟩,
        mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  let πC4 : SemidirectG11 p →* Multiplicative (ZMod 4) :=
    { toFun := fun g ↦ g.right
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hfibC4 : ∀ k : ZMod 4,
      #((univ : Finset (SemidirectG11 p)).filter fun g ↦ Multiplicative.toAdd (πC4 g) = k) =
        p ^ 2 := by
    intro k
    refine (card_bij (fun g _ ↦ Multiplicative.toAdd g.left) (fun _ _ ↦ mem_univ _) ?_ ?_).trans
      (by simp [ZMod.card, sq])
    · intro g₁ hg₁ g₂ hg₂ hl
      have e1 := (mem_filter.mp hg₁).2; have e2 := (mem_filter.mp hg₂).2
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective hl)
        (Multiplicative.toAdd.injective (e1.trans e2.symm))
    · intro v _
      exact ⟨⟨Multiplicative.ofAdd v, Multiplicative.ofAdd k⟩,
        mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨hbd, _, hconv⟩ := fiberCount_add_conv_of_menon hp hE φ hfib
  obtain ⟨_, hsumC4, hconvC4⟩ := fiberCount_add_conv_of_menon hp hE πC4 hfibC4
  let F : ZMod p × ZMod 4 → ℤ := fun ak ↦ fiberCount (fun g ↦ Multiplicative.toAdd (φ g)) E ak
  let S : ZMod 4 → ℤ := fun k ↦ fiberCount (fun g ↦ Multiplicative.toAdd (πC4 g)) E k
  have hS_val := c4_coset_sizes_of_conv hp hp3 S hsumC4 hconvC4
  have hF_sum : ∀ k : ZMod 4, ∑ x : ZMod p, F (x, k) = S k := by
    intro k
    have hnat : ∑ x : ZMod p, #(E.filter fun g ↦ Multiplicative.toAdd (φ g) = (x, k)) =
        #(E.filter fun g ↦ Multiplicative.toAdd (πC4 g) = k) := by
      have h := card_eq_sum_card_fiberwise
        (f := fun g : SemidirectG11 p ↦ (Multiplicative.toAdd g.left).1)
        (s := E.filter fun g ↦ Multiplicative.toAdd (πC4 g) = k)
        (t := (univ : Finset (ZMod p))) (fun _ _ ↦ mem_univ _)
      rw [h]
      refine sum_congr rfl fun x _ ↦ ?_
      congr 1; ext g
      simp only [mem_filter, φ, πC4, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Prod.mk.injEq]
      tauto
    simp only [F, S, fiberCount_def]; exact_mod_cast hnat
  have hnorm0 : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ‖∑ x : ZMod p, ((∑ k : ZMod 4, F (x, k) : ℤ) : ℂ) * ζ ^ x.val‖ ^ 2 = (p : ℝ) ^ 2 := by
    intro ζ hζ
    have hrew : ∑ y : ZMod p × ZMod 4, (F y : ℂ) * ζ ^ y.1.val =
        ∑ x : ZMod p, ((∑ k : ZMod 4, F (x, k) : ℤ) : ℂ) * ζ ^ x.val := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ ↦ ?_
      simp [Int.cast_sum, sum_mul]
    rw [← hrew]
    refine char_normSq_of_conv F ((p : ℤ) * ((p : ℤ) ^ 2 - p)) p hconv (fun y ↦ ζ ^ y.1.val)
      (by simp) (fun a b ↦ by simp [zmod_pow_add' hζ.pow_eq_one])
      (fun a ↦ by simp [zmod_pow_neg_eq_star hζ.pow_eq_one]) ?_
    rw [Fintype.sum_prod_type]
    simp_rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, zmod_sum_pow_zero hζ hp.one_lt,
      mul_zero]
  obtain ⟨ε₀, j₀, hε₀, hA⟩ := exists_sign_mul_prime_mul_pow_zmod_prime hp
    (fun x ↦ ∑ k : ZMod 4, F (x, k)) hnorm0
  have hnorm2 : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ‖∑ x : ZMod p, ((∑ k : ZMod 4, sgn4 k * F (x, k) : ℤ) : ℂ) * ζ ^ x.val‖ ^ 2 =
        (p : ℝ) ^ 2 := by
    intro ζ hζ
    let χ : ZMod p × ZMod 4 → ℂ := fun y ↦ (sgn4 y.2 : ℂ) * ζ ^ y.1.val
    have hrew : ∑ y : ZMod p × ZMod 4, (F y : ℂ) * χ y =
        ∑ x : ZMod p, ((∑ k : ZMod 4, sgn4 k * F (x, k) : ℤ) : ℂ) * ζ ^ x.val := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [χ, Int.cast_sum, Int.cast_mul, sum_mul]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [← hrew]
    refine char_normSq_of_conv F ((p : ℤ) * ((p : ℤ) ^ 2 - p)) p hconv χ
      (by simp [χ, sgn4_zero])
      (fun a b ↦ by
        simp only [χ, Prod.fst_add, Prod.snd_add, sgn4_add, Int.cast_mul,
          zmod_pow_add' hζ.pow_eq_one]; ring)
      (fun a ↦ by
        simp only [χ, Prod.fst_neg, Prod.snd_neg, sgn4_neg, zmod_pow_neg_eq_star hζ.pow_eq_one,
          star_mul', Complex.star_def, map_intCast]) ?_
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : ZMod p,
        ∑ k : ZMod 4, (sgn4 k : ℂ) * ζ ^ x.val = (∑ k : ZMod 4, (sgn4 k : ℂ)) * ζ ^ x.val :=
      fun x ↦ (sum_mul _ _ _).symm
    simp_rw [χ, hinner, ← mul_sum, zmod_sum_pow_zero hζ hp.one_lt, mul_zero]
  obtain ⟨ε₂, j₂, hε₂, hB⟩ := exists_sign_mul_prime_mul_pow_zmod_prime hp
    (fun x ↦ ∑ k : ZMod 4, sgn4 k * F (x, k)) hnorm2
  have hnorm1 : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ‖∑ x : ZMod p, ∑ k : ZMod 4, (F (x, k) : ℂ) * ζ ^ x.val * Complex.I ^ k.val‖ ^ 2 =
        (p : ℝ) ^ 2 := by
    intro ζ hζ
    let χ : ZMod p × ZMod 4 → ℂ := fun y ↦ ζ ^ y.1.val * Complex.I ^ y.2.val
    have hrew : ∑ y : ZMod p × ZMod 4, (F y : ℂ) * χ y =
        ∑ x : ZMod p, ∑ k : ZMod 4, (F (x, k) : ℂ) * ζ ^ x.val * Complex.I ^ k.val := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun k _ ↦ by dsimp only [χ]; ring
    rw [← hrew]
    refine char_normSq_of_conv F ((p : ℤ) * ((p : ℤ) ^ 2 - p)) p hconv χ
      (by simp [χ])
      (fun a b ↦ by
        simp only [χ, Prod.fst_add, Prod.snd_add, zmod_pow_add' hζ.pow_eq_one,
          zmod_pow_add' complex_I_pow_four]; ring)
      (fun a ↦ by
        simp only [χ, Prod.fst_neg, Prod.snd_neg, zmod_pow_neg_eq_star hζ.pow_eq_one,
          zmod_pow_neg_eq_star complex_I_pow_four, star_mul']) ?_
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : ZMod p,
        ∑ k : ZMod 4, ζ ^ x.val * Complex.I ^ k.val =
          ζ ^ x.val * ∑ k : ZMod 4, Complex.I ^ k.val := fun x ↦ (mul_sum _ _ _).symm
    simp_rw [χ, hinner, ← sum_mul, zmod_sum_pow_zero hζ hp.one_lt, zero_mul]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, j₁, hC⟩ :=
    PaperLib.Cyclotomic.exists_unit_mul_prime_mul_pow_of_normSq_eq_prime_sq_mod_four_eq_three
      hp3 F hnorm1
  have hD_sum : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ∑ x : ZMod p, ∑ k : ZMod 4, (F (x, k) : ℂ) * ζ ^ x.val * (-Complex.I) ^ k.val =
        (p : ℂ) * (-Complex.I) ^ r.val * ζ ^ j₁.val := by
    intro ζ hζ
    have hstar := congrArg star (hC (star ζ) (star_isPrimitiveRoot hp hζ))
    simpa only [Complex.star_def, map_sum, map_mul, map_pow, map_intCast, map_natCast,
      Complex.conj_I, Complex.conj_conj] using hstar
  have hfour : ∀ (k : ZMod 4) (ζ : ℂ), IsPrimitiveRoot ζ p →
      4 * ∑ x : ZMod p, (F (x, k) : ℂ) * ζ ^ x.val =
        (p : ℂ) * ((ε₀ : ℂ) * ζ ^ j₀.val + ((sgn4 k * ε₂ : ℤ) : ℂ) * ζ ^ j₂.val +
          (Complex.I ^ (r - k).val + (-Complex.I) ^ (r - k).val) * ζ ^ j₁.val) := by
    intro k ζ hζ
    have hcomb :
        (∑ x : ZMod p, ((∑ k' : ZMod 4, F (x, k') : ℤ) : ℂ) * ζ ^ x.val) +
        (sgn4 k : ℂ) * (∑ x : ZMod p, ((∑ k' : ZMod 4, sgn4 k' * F (x, k') : ℤ) : ℂ) * ζ ^ x.val) +
        Complex.I ^ (-k).val *
          (∑ x : ZMod p, ∑ k' : ZMod 4, (F (x, k') : ℂ) * ζ ^ x.val * Complex.I ^ k'.val) +
        (-Complex.I) ^ (-k).val *
          (∑ x : ZMod p, ∑ k' : ZMod 4, (F (x, k') : ℂ) * ζ ^ x.val * (-Complex.I) ^ k'.val) =
        4 * ∑ x : ZMod p, (F (x, k) : ℂ) * ζ ^ x.val := by
      simp only [Int.cast_sum, Int.cast_mul, sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      have hinner :
          ∑ k' : ZMod 4, ((F (x, k') : ℂ) * ζ ^ x.val +
            (sgn4 k : ℂ) * ((sgn4 k' : ℂ) * (F (x, k') : ℂ) * ζ ^ x.val) +
            Complex.I ^ (-k).val * ((F (x, k') : ℂ) * ζ ^ x.val * Complex.I ^ k'.val) +
            (-Complex.I) ^ (-k).val * ((F (x, k') : ℂ) * ζ ^ x.val * (-Complex.I) ^ k'.val)) =
          ∑ k' : ZMod 4,
            ((1 : ℂ) + (sgn4 k : ℂ) * (sgn4 k' : ℂ) +
              Complex.I ^ (-k).val * Complex.I ^ k'.val +
              (-Complex.I) ^ (-k).val * (-Complex.I) ^ k'.val) *
              ((F (x, k') : ℂ) * ζ ^ x.val) :=
        sum_congr rfl fun k' _ ↦ by ring
      rw [hinner]
      simp_rw [c4_ortho k]
      rw [sum_eq_single k (fun k' _ hk' ↦ by simp [hk']) (fun hk ↦ absurd (mem_univ _) hk)]
      simp
    rw [← hcomb, hA ζ hζ, hB ζ hζ, hC ζ hζ, hD_sum ζ hζ]
    have hIsub : Complex.I ^ (-k).val * Complex.I ^ r.val = Complex.I ^ (r - k).val := by
      rw [← zmod_pow_add' complex_I_pow_four, neg_add_eq_sub]
    have hnIsub : (-Complex.I) ^ (-k).val * (-Complex.I) ^ r.val = (-Complex.I) ^ (r - k).val := by
      rw [← zmod_pow_add' neg_complex_I_pow_four, neg_add_eq_sub]
    calc (ε₀ * p : ℂ) * ζ ^ j₀.val + (sgn4 k : ℂ) * ((ε₂ * p : ℂ) * ζ ^ j₂.val) +
          Complex.I ^ (-k).val * ((p : ℂ) * Complex.I ^ r.val * ζ ^ j₁.val) +
          (-Complex.I) ^ (-k).val * ((p : ℂ) * (-Complex.I) ^ r.val * ζ ^ j₁.val)
      _ = (p : ℂ) * ((ε₀ : ℂ) * ζ ^ j₀.val + ((sgn4 k * ε₂ : ℤ) : ℂ) * ζ ^ j₂.val +
            (Complex.I ^ (-k).val * Complex.I ^ r.val +
              (-Complex.I) ^ (-k).val * (-Complex.I) ^ r.val) * ζ ^ j₁.val) := by push_cast; ring
      _ = _ := by rw [hIsub, hnIsub]
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℕ))
  have hζ₀ : IsPrimitiveRoot ζ₀ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let ePlus : Fin 4 → ℤ := fun i ↦ match i with | 0 => ε₀ | 1 => sgn4 r * ε₂ | 2 => 1 | 3 => 1
  let eMinus : Fin 4 → ℤ := fun i ↦ match i with | 0 => ε₀ | 1 => sgn4 r * ε₂ | 2 => -1 | 3 => -1
  let jVec : Fin 4 → ZMod p := fun i ↦ match i with | 0 => j₀ | 1 => j₂ | 2 => j₁ | 3 => j₁
  have he_sgn : sgn4 r * ε₂ = 1 ∨ sgn4 r * ε₂ = -1 := by
    rcases sgn4_eq_pm_one r with h1 | h1 <;> rcases hε₂ with h2 | h2 <;> simp [h1, h2]
  have hePlus : ∀ i : Fin 4, ePlus i = 1 ∨ ePlus i = -1 := fun i ↦ by
    fin_cases i
    · exact hε₀
    · exact he_sgn
    · exact Or.inl rfl
    · exact Or.inl rfl
  have heMinus : ∀ i : Fin 4, eMinus i = 1 ∨ eMinus i = -1 := fun i ↦ by
    fin_cases i
    · exact hε₀
    · exact he_sgn
    · exact Or.inr rfl
    · exact Or.inr rfl
  have hfour_r : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      4 * ∑ x : ZMod p, (F (x, r) : ℂ) * ζ ^ x.val =
        (p : ℂ) * ∑ i : Fin 4, (ePlus i : ℂ) * ζ ^ (jVec i).val := by
    intro ζ hζ
    rw [hfour r ζ hζ, Fin.sum_univ_four]
    simp only [ePlus, jVec, sub_self, ZMod.val_zero, pow_zero, Int.cast_one, one_mul]
    ring
  have hfour_r2 : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      4 * ∑ x : ZMod p, (F (x, r + 2) : ℂ) * ζ ^ x.val =
        (p : ℂ) * ∑ i : Fin 4, (eMinus i : ℂ) * ζ ^ (jVec i).val := by
    intro ζ hζ
    rw [hfour (r + 2) ζ hζ, Fin.sum_univ_four]
    have hsub : r - (r + 2) = (2 : ZMod 4) := by ring_nf; decide
    have hval2 : (2 : ZMod 4).val = 2 := by decide
    rw [hsub, hval2, sgn4_add_two]
    simp only [eMinus, jVec, Complex.I_sq, neg_sq, Int.cast_neg, Int.cast_one]
    ring
  have hzero_r : ∑ i : Fin 4, (ePlus i : ℂ) * ζ₀ ^ (jVec i).val = 0 := by
    rcases PaperLib.Cyclotomic.zmod_prime_four_signed_roots_dvd_four hp5 hζ₀
        (fun x ↦ F (x, r)) ePlus hePlus jVec (hfour_r ζ₀ hζ₀) with h0 | ⟨ε, j, hε, hall⟩
    · exact h0
    · exfalso
      have hchar : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ x : ZMod p, (F (x, r) : ℂ) * ζ ^ x.val = (ε * p : ℂ) * ζ ^ j.val := fun ζ hζ ↦ by
        have h4 := hfour_r ζ hζ
        have hrhs : ∑ i : Fin 4, (ePlus i : ℂ) * ζ ^ (jVec i).val = 4 * ((ε : ℂ) * ζ ^ j.val) := by
          simp_rw [show ∀ i : Fin 4, (ePlus i : ℂ) * ζ ^ (jVec i).val = (ε : ℂ) * ζ ^ j.val from
            fun i ↦ by rw [(hall i).1, (hall i).2], sum_const, card_univ, Fintype.card_fin]
          ring
        rw [hrhs] at h4
        exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by linear_combination h4)
      exact false_of_charSum_eq_and_bounds hp hp5 (fun x ↦ F (x, r)) (fun x ↦ hbd (x, r))
        (S r) (hF_sum r) (hS_val r) ε hε j hchar
  have hzero_r2 : ∑ i : Fin 4, (eMinus i : ℂ) * ζ₀ ^ (jVec i).val = 0 := by
    rcases PaperLib.Cyclotomic.zmod_prime_four_signed_roots_dvd_four hp5 hζ₀
        (fun x ↦ F (x, r + 2)) eMinus heMinus jVec (hfour_r2 ζ₀ hζ₀) with h0 | ⟨ε, j, hε, hall⟩
    · exact h0
    · exfalso
      have hchar : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ x : ZMod p, (F (x, r + 2) : ℂ) * ζ ^ x.val = (ε * p : ℂ) * ζ ^ j.val := fun ζ hζ ↦ by
        have h4 := hfour_r2 ζ hζ
        have hrhs : ∑ i : Fin 4, (eMinus i : ℂ) * ζ ^ (jVec i).val =
            4 * ((ε : ℂ) * ζ ^ j.val) := by
          simp_rw [show ∀ i : Fin 4, (eMinus i : ℂ) * ζ ^ (jVec i).val = (ε : ℂ) * ζ ^ j.val from
            fun i ↦ by rw [(hall i).1, (hall i).2], sum_const, card_univ, Fintype.card_fin]
          ring
        rw [hrhs] at h4
        exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by linear_combination h4)
      exact false_of_charSum_eq_and_bounds hp hp5 (fun x ↦ F (x, r + 2)) (fun x ↦ hbd (x, r + 2))
        (S (r + 2)) (hF_sum (r + 2)) (hS_val (r + 2)) ε hε j hchar
  have hdiff : (4 : ℂ) * ζ₀ ^ j₁.val = 0 := by
    rw [Fin.sum_univ_four] at hzero_r hzero_r2
    simp only [ePlus, eMinus, jVec, Int.cast_one, Int.cast_neg] at hzero_r hzero_r2
    linear_combination hzero_r - hzero_r2
  have hne : (4 : ℂ) * ζ₀ ^ j₁.val ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (hζ₀.ne_zero hp.ne_zero))
  exact hne hdiff

end IiamsG11ModThree

end Finset
