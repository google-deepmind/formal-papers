module

public import PaperLib.Combinatorics.MenonDifferenceSet.Defs
public import PaperLib.Combinatorics.MenonDifferenceSet.GroupClassification

import PaperLib.Combinatorics.MenonDifferenceSet.CyclicFourObstruction
import PaperLib.Combinatorics.MenonDifferenceSet.ExcludedFamilies
import PaperLib.NumberTheory.Cyclotomic.PrimePowerNorm
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nonexistence of Menon Difference Sets in $G_{10}(p)$ and $G_{12}(p)$ ($p \ge 5$)

This module proves the nonexistence of Menon (Hadamard) difference sets in the two cyclic-Sylow-$2$
elementary-abelian-Sylow-$p$ groups of order $4p^2$ ($p \ge 5$ prime):
- $G_{10}(p) = (\mathbb{Z}/p\mathbb{Z})^2 \times \mathbb{Z}/4\mathbb{Z}$, and
- $G_{12}(p) = (\mathbb{Z}/p\mathbb{Z})^2 \rtimes_{-1} \mathbb{Z}/4\mathbb{Z}$.

Both groups reduce to the same coupled $(\mathbb{Z}/p\mathbb{Z})^2$ Fourier-autocorrelation system
$(B, D', A, C)$, which splits by two-dimensional Fourier inversion into a parity-excluded branch
and three geometric obstruction branches proved in
`PaperLib.Combinatorics.MenonDifferenceSet.CyclicFourObstruction`.

All proofs use standard Lean axioms.

## Main declarations

- `Finset.not_exists_isMenonDifferenceSet_iiamsG10`
- `Finset.not_exists_isMenonDifferenceSet_iiamsG12`

## Formalization notes

None.

## References

* Stephen P. Humphries, Nathan L. Nicholson, *Difference sets disjoint from a subgroup II:
  groups of order $4p^2$*, arXiv:2103.09892 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

open PresentedGroup PaperLib.GroupTheory PaperLib.Combinatorics.MenonDifferenceSet
open PaperLib.Cyclotomic MenonQuotient CyclicFourObstruction

/-! ### Section 1: Unified Core Contradiction for the Coupled $(B, D', A, C)$ System -/

section CoreSystem

private lemma fourier_inv_filter {p : ℕ} [NeZero p] (hp : p.Prime)
    (F : ZMod p × ZMod p → ℤ) (S : ℤ) (P : Option (ZMod p) → Bool) (b₀ : Bool)
    (ε : Option (ZMod p) → ℤ) (c : Option (ZMod p) → ZMod p)
    (hS : ∑ v : ZMod p × ZMod p, F v = S)
    (hchar : ∀ (d : Option (ZMod p)) (ζ : ℂ), IsPrimitiveRoot ζ p →
      ∑ v : ZMod p × ZMod p, (F v : ℂ) * ζ ^ (projDir d v).val =
        ((if P d = b₀ then ε d else 0) * p : ℂ) * ζ ^ (c d).val) (v : ZMod p × ZMod p) :
    (p : ℤ) ^ 2 * F v = S - (p : ℤ) * (∑ d ∈ univ.filter fun d ↦ P d = b₀, ε d) +
      (p : ℤ) ^ 2 * ∑ d ∈ univ.filter fun d ↦ P d = b₀, if projDir d v = c d then ε d else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hv := zmod_prime_prod_fourier_inversion F S
    (fun d ↦ (if P d = b₀ then ε d else 0) * p) c hS
    (fun d ζ hζ ↦ by simpa only [Int.cast_mul, Int.cast_natCast] using hchar d ζ hζ) v
  have hsum : ∑ d : Option (ZMod p), (if P d = b₀ then ε d else 0) *
        (if projDir d v = c d then (p : ℤ) - 1 else -1) =
      (p : ℤ) * (∑ d ∈ univ.filter fun d ↦ P d = b₀, if projDir d v = c d then ε d else 0) -
        ∑ d ∈ univ.filter fun d ↦ P d = b₀, ε d := by
    simp_rw [show ∀ d : Option (ZMod p), (if P d = b₀ then ε d else 0) *
        (if projDir d v = c d then (p : ℤ) - 1 else -1) =
        (p : ℤ) * (if P d = b₀ then (if projDir d v = c d then ε d else 0) else 0) -
          (if P d = b₀ then ε d else 0) from fun d ↦ by
      by_cases hb : P d = b₀ <;> by_cases hp' : projDir d v = c d <;>
        simp only [hb, hp', ite_true, ite_false] <;> ring]
    rw [sum_sub_distrib, ← mul_sum,
      show (∑ d : Option (ZMod p), if P d = b₀ then (if projDir d v = c d then ε d else 0) else 0) =
        ∑ d ∈ univ.filter fun d ↦ P d = b₀, if projDir d v =
          c d then ε d else 0 by rw [← sum_filter],
      show (∑ d : Option (ZMod p), if P d = b₀ then ε d else 0) =
        ∑ d ∈ univ.filter fun d ↦ P d = b₀, ε d by rw [← sum_filter]]
  have hmul : ∑ d : Option (ZMod p), (if P d = b₀ then ε d else 0) * (p : ℤ) *
      (if projDir d v = c d then (p : ℤ) - 1 else -1) =
      (p : ℤ) * ∑ d : Option (ZMod p), (if P d = b₀ then ε d else 0) *
        (if projDir d v = c d then (p : ℤ) - 1 else -1) := by
    rw [mul_sum]; refine sum_congr rfl fun d _ ↦ by ring
  rw [hmul, hsum] at hv; linear_combination hv

private lemma false_of_c4_system {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (B D' A C : ZMod p × ZMod p → ℤ)
    (hB_rng : ∀ v, 0 ≤ B v ∧ B v ≤ 2) (hD_rng : ∀ v, 0 ≤ D' v ∧ D' v ≤ 2)
    (hA_supp : ∀ v, (B v = 1 → A v = 1 ∨ A v = -1) ∧ (B v ≠ 1 → A v = 0))
    (hC_supp : ∀ v, (D' v = 1 → C v = 1 ∨ C v = -1) ∧ (D' v ≠ 1 → C v = 0))
    (hSB : ∑ v : ZMod p × ZMod p, B v = (p : ℤ) ^ 2 - p)
    (hSD : ∑ v : ZMod p × ZMod p, D' v = (p : ℤ) ^ 2)
    (hauto : ∀ g : ZMod p × ZMod p,
      (∑ v : ZMod p × ZMod p, A v * A (v - g)) + (∑ v : ZMod p × ZMod p, C v * C (v - g)) =
      if g = 0 then (p : ℤ) ^ 2 else 0)
    (hchar : ∀ d : Option (ZMod p),
      (∃ (ε : ℤ) (c : ZMod p), (ε = 1 ∨ ε = -1) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ v : ZMod p × ZMod p, (B v : ℂ) * ζ ^ (projDir d v).val = (ε * p : ℂ) * ζ ^ c.val) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ v : ZMod p × ZMod p, (D' v : ℂ) * ζ ^ (projDir d v).val = 0)) ∨
      (∃ (ε : ℤ) (c : ZMod p), (ε = 1 ∨ ε = -1) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ v : ZMod p × ZMod p, (B v : ℂ) * ζ ^ (projDir d v).val = 0) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ v : ZMod p × ZMod p, (D' v : ℂ) * ζ ^ (projDir d v).val = (ε * p : ℂ) * ζ ^ c.val))) :
    False := by
  classical
  have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hex : ∀ d : Option (ZMod p),
      ∃ (b : Bool) (ε : ℤ) (c : ZMod p), (ε = 1 ∨ ε = -1) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p → ∑ v : ZMod p × ZMod p, (B v : ℂ) * ζ ^ (projDir d v).val =
            ((if b = true then ε else 0) * p : ℂ) * ζ ^ c.val) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p → ∑ v : ZMod p × ZMod p, (D' v : ℂ) * ζ ^ (projDir d v).val =
            ((if b = false then ε else 0) * p : ℂ) * ζ ^ c.val) := fun d ↦ by
    rcases hchar d with ⟨ε, c, hε, hB, hD⟩ | ⟨ε, c, hε, hB, hD⟩
    · exact ⟨true, ε, c, hε, fun ζ hζ ↦ by simpa using hB ζ hζ, fun ζ hζ ↦ by simpa using hD ζ hζ⟩
    · exact ⟨false, ε, c, hε, fun ζ hζ ↦ by simpa using hB ζ hζ, fun ζ hζ ↦ by simpa using hD ζ hζ⟩
  let onB : Option (ZMod p) → Bool := fun d ↦ Classical.choose (hex d)
  let ε : Option (ZMod p) → ℤ := fun d ↦ Classical.choose (Classical.choose_spec (hex d))
  let c : Option (ZMod p) → ZMod p :=
    fun d ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hex d)))
  have hspec : ∀ d : Option (ZMod p), (ε d = 1 ∨ ε d = -1) ∧
      (∀ ζ : ℂ, IsPrimitiveRoot ζ p → ∑ v : ZMod p × ZMod p, (B v : ℂ) * ζ ^ (projDir d v).val =
          ((if onB d = true then ε d else 0) * p : ℂ) * ζ ^ (c d).val) ∧
      (∀ ζ : ℂ, IsPrimitiveRoot ζ p → ∑ v : ZMod p × ZMod p, (D' v : ℂ) * ζ ^ (projDir d v).val =
          ((if onB d = false then ε d else 0) * p : ℂ) * ζ ^ (c d).val) :=
    fun d ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex d)))
  have hε : ∀ d, ε d = 1 ∨ ε d = -1 := fun d ↦ (hspec d).1
  let S_B : Finset (Option (ZMod p)) := univ.filter fun d ↦ onB d = true
  let S_D : Finset (Option (ZMod p)) := univ.filter fun d ↦ onB d = false
  have hcard_sum : #S_B + #S_D = p + 1 := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Option (ZMod p))))
      (p := fun d ↦ onB d = true)
    rw [show univ.filter (fun d ↦ ¬ onB d = true) = S_D by ext d; simp [S_D],
      card_univ, Fintype.card_option, ZMod.card] at h1; exact h1
  let sumB : ℤ := ∑ d ∈ S_B, ε d; let sumD : ℤ := ∑ d ∈ S_D, ε d
  have hB_inv : ∀ v : ZMod p × ZMod p, (p : ℤ) * B v = (p : ℤ) - 1 - sumB +
      (p : ℤ) * ∑ d ∈ S_B, if projDir d v = c d then ε d else 0 := fun v ↦
    mul_left_cancel₀ hp_ne (by
      have := fourier_inv_filter hp B _ onB true ε c hSB (fun d ↦ (hspec d).2.1) v
      linear_combination this)
  have hD_inv : ∀ v : ZMod p × ZMod p, (p : ℤ) * D' v = (p : ℤ) - sumD +
      (p : ℤ) * ∑ d ∈ S_D, if projDir d v = c d then ε d else 0 := fun v ↦
    mul_left_cancel₀ hp_ne (by
      have := fourier_inv_filter hp D' _ onB false ε c hSD (fun d ↦ (hspec d).2.2) v
      linear_combination this)
  have hdvd_B : (p : ℤ) ∣ 1 + sumB :=
    ⟨1 + (∑ d ∈ S_B, if projDir d 0 = c d then ε d else 0) - B 0, by have := hB_inv 0; linarith⟩
  have hdvd_D : (p : ℤ) ∣ sumD :=
    ⟨1 + (∑ d ∈ S_D, if projDir d 0 = c d then ε d else 0) - D' 0, by have := hD_inv 0; linarith⟩
  have habs_le : ∀ S : Finset (Option (ZMod p)), |∑ d ∈ S, ε d| ≤ (#S : ℤ) := fun S ↦
    (abs_sum_le_sum_abs _ _).trans (by
      rw [sum_congr rfl fun d _ ↦ show |ε d| = 1 by rcases hε d with h | h <;> simp [h],
        sum_const, nsmul_eq_mul, mul_one])
  have hsumD_bd : |sumD| ≤ (#S_D : ℤ) := habs_le S_D
  have hsumB_bd : |sumB| ≤ (#S_B : ℤ) := habs_le S_B
  have hsumD_cases : sumD = 0 ∨ ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ sumD = σ * (p : ℤ) := by
    obtain ⟨k, hk⟩ := hdvd_D; have h1 := abs_le.mp hsumD_bd
    have : k = -1 ∨ k = 0 ∨ k = 1 := by
      have : -1 ≤ k ∧ k ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
    rcases this with rfl | rfl | rfl
    · exact Or.inr ⟨-1, Or.inr rfl, by linarith⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨1, Or.inl rfl, by linarith⟩
  rcases hsumD_cases with hsumD0 | ⟨σ, hσ, hsumD_eq⟩
  · have hND_even : Even #S_D := by
      have hpar : (2 : ℤ) ∣ sumD - (#S_D : ℤ) := by
        dsimp only [sumD]
        rw [show (#S_D : ℤ) = ∑ _d ∈ S_D, (1 : ℤ) by rw [sum_const, nsmul_eq_mul, mul_one],
          ← sum_sub_distrib]
        exact Finset.dvd_sum fun d _ ↦ by rcases hε d with h | h <;> rw [h] <;> decide
      rw [hsumD0, zero_sub, dvd_neg] at hpar; obtain ⟨k, hk⟩ := hpar; exact ⟨k.toNat, by omega⟩
    by_cases hND0 : #S_D = 0
    · have hSD_empty : S_D = ∅ := card_eq_zero.mp hND0
      have honB_none : onB none = true := by
        by_contra h
        have hfalse : onB none = false := by
          cases hb : onB none with | false => rfl | true => exact absurd hb h
        have hmem : (none : Option (ZMod p)) ∈ S_D := mem_filter.mpr ⟨mem_univ _, hfalse⟩
        rw [hSD_empty] at hmem; exact notMem_empty _ hmem
      refine false_of_constant_support hp hp5 B D' A C hB_rng hA_supp hC_supp hauto (fun v ↦ by
          have hv := hD_inv v; rw [hsumD0, hSD_empty, sum_empty, mul_zero, sub_zero, add_zero] at hv
          exact mul_left_cancel₀ hp_ne (by linarith))
        (ε none) (hε none) (c none) fun ζ hζ ↦ by
          simpa only [honB_none, ite_true] using (hspec none).2.1 ζ hζ
    · have hND_ge2 : 2 ≤ #S_D := by rcases hND_even with ⟨k, hk⟩; omega
      have hsumB_cases : sumB = -1 ∨ sumB = (p : ℤ) - 1 := by
        obtain ⟨k, hk⟩ := hdvd_B; have h1 := abs_le.mp hsumB_bd
        have : k = 0 ∨ k = 1 := by
          have : 0 ≤ k ∧ k ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
        rcases this with rfl | rfl
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rcases hsumB_cases with hsumB_neg1 | hsumB_pm1
      · have hparB : (2 : ℤ) ∣ sumB - (#S_B : ℤ) := by
          dsimp only [sumB]
          rw [show (#S_B : ℤ) = ∑ _d ∈ S_B, (1 : ℤ) by rw [sum_const, nsmul_eq_mul, mul_one],
            ← sum_sub_distrib]
          exact Finset.dvd_sum fun d _ ↦ by rcases hε d with h | h <;> rw [h] <;> decide
        obtain ⟨k, hk⟩ := hparB
        rcases hND_even with ⟨m, hm⟩
        obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega)
        omega
      · have h1 := abs_le.mp hsumB_bd
        have hNB_eq : #S_B = p - 1 := by omega
        have hND_eq : #S_D = 2 := by omega
        have hε_SB : ∀ d ∈ S_B, ε d = 1 := fun d hd ↦ by
          by_contra hne; have hd_neg : ε d = -1 := (hε d).resolve_left hne
          have h1' := add_sum_erase S_B ε hd
          have h2' := (le_abs_self _).trans (habs_le (S_B.erase d))
          have h3' := card_erase_of_mem hd; change ε d + ∑ d' ∈ S_B.erase d, ε d' = sumB at h1'
          omega
        obtain ⟨d₁, d₂, hd₁₂, hSD_pair⟩ := card_eq_two.mp hND_eq
        have hsum_pair : ε d₁ + ε d₂ = 0 := by
          have := hsumD0; dsimp only [sumD] at this; rwa [hSD_pair, sum_pair hd₁₂] at this
        have hex_ord : ∃ a b : Option (ZMod p), a ≠ b ∧ S_D = {a, b} ∧ ε a = 1 ∧ ε b = -1 := by
          rcases hε d₁ with h1' | h1' <;> rcases hε d₂ with h2' | h2'
          · omega
          · exact ⟨d₁, d₂, hd₁₂, hSD_pair, h1', h2'⟩
          · exact ⟨d₂, d₁, hd₁₂.symm, by rw [hSD_pair, pair_comm], h2', h1'⟩
          · omega
        obtain ⟨a, b, hab, hSD_ab, hεa, hεb⟩ := hex_ord
        have hSB_eq : S_B = (univ.erase a).erase b := by
          ext d; simp only [S_B, mem_filter, mem_univ, true_and, mem_erase, and_true]
          have hmemD : onB d = false ↔ d = a ∨ d = b := by
            have : d ∈ S_D ↔ d = a ∨ d = b := by rw [hSD_ab]; simp
            simpa only [S_D, mem_filter, mem_univ, true_and] using this
          cases hb : onB d
          · simp only [reduceCtorEq, false_iff, not_and, not_not]
            exact fun hdb ↦ (hmemD.mp hb).resolve_right hdb
          · simp only [true_iff]
            have hne : ¬ (d = a ∨ d = b) := fun h ↦ by cases hmemD.mpr h ▸ hb
            push Not at hne; exact ⟨hne.2, hne.1⟩
        exact false_of_parabolic_line_family hp hp5 B D' A C hB_rng hA_supp hC_supp hauto
          S_B a b hab hSB_eq c
          (fun v ↦ by
            have hv := hB_inv v; rw [hsumB_pm1] at hv
            have hsum : ∑ d ∈ S_B, (if projDir d v = c d then ε d else 0) =
                #(S_B.filter fun d ↦ projDir d v = c d) := by
              rw [← sum_filter, sum_congr rfl fun d hd ↦ hε_SB d (mem_filter.mp hd).1,
                sum_const, nsmul_eq_mul, mul_one]
            rw [hsum] at hv; exact mul_left_cancel₀ hp_ne (by linarith))
          (fun v ↦ by
            have hv := hD_inv v; rw [hsumD0, hSD_ab, sum_pair hab, hεa, hεb] at hv
            refine mul_left_cancel₀ hp_ne ?_
            by_cases h1' : projDir a v = c a <;> by_cases h2' : projDir b v = c b <;>
              simp only [h1', h2', ite_true, ite_false] at hv ⊢ <;> linarith)
  · have h1 := abs_le.mp hsumD_bd
    have hNB_le1 : #S_B ≤ 1 := by rcases hσ with rfl | rfl <;> omega
    have hNB_ne0 : #S_B ≠ 0 := fun h0 ↦ by
      have hSB0 : sumB = 0 := by dsimp only [sumB]; rw [card_eq_zero.mp h0, sum_empty]
      rw [hSB0, add_zero] at hdvd_B; have := Int.le_of_dvd (by omega) hdvd_B; omega
    obtain ⟨d₀, hSB_sing⟩ := card_eq_one.mp (by omega : #S_B = 1)
    have hsumB_eq : sumB = ε d₀ := by dsimp only [sumB]; rw [hSB_sing, sum_singleton]
    have hεd₀ : ε d₀ = -1 := by
      rw [hsumB_eq] at hdvd_B
      rcases hε d₀ with h | h
      · rw [h] at hdvd_B; have := Int.le_of_dvd (by omega) hdvd_B; omega
      · exact h
    have hSD_eq : S_D = univ.erase d₀ := by
      ext d
      have hmemB : onB d = true ↔ d = d₀ := by
        have : d ∈ S_B ↔ d = d₀ := by rw [hSB_sing, mem_singleton]
        simpa only [S_B, mem_filter, mem_univ, true_and] using this
      simp only [S_D, mem_filter, mem_univ, true_and, mem_erase, and_true]
      cases hb : onB d
      · simp only [true_iff]; exact fun h ↦ by cases hmemB.mpr h ▸ hb
      · simp only [reduceCtorEq, false_iff, not_not]; exact hmemB.mp hb
    have hND_eq : #S_D = p := by omega
    have hε_SD : ∀ d ∈ S_D, ε d = σ := fun d hd ↦ by
      have h1' := add_sum_erase S_D ε hd; have h2' := abs_le.mp (habs_le (S_D.erase d))
      have h3' := card_erase_of_mem hd; change ε d + ∑ d' ∈ S_D.erase d, ε d' = sumD at h1'
      rcases hσ with rfl | rfl <;> rcases hε d with h | h <;> omega
    exact false_of_single_dir_quad_lines hp hp5 B D' A C hD_rng hA_supp hC_supp hauto d₀ σ hσ c
      (fun v ↦ by
        have hv := hB_inv v; rw [hsumB_eq, hSB_sing, sum_singleton, hεd₀] at hv
        refine mul_left_cancel₀ hp_ne ?_
        by_cases h' : projDir d₀ v =
          c d₀ <;> simp only [h', ite_true, ite_false] at hv ⊢ <;> linarith)
      (fun v ↦ by
        have hv := hD_inv v; rw [hsumD_eq] at hv
        have hsum : ∑ d ∈ S_D, (if projDir d v = c d then ε d else 0) =
            σ * (#(S_D.filter fun d ↦ projDir d v = c d) : ℤ) := by
          rw [← sum_filter, sum_congr rfl fun d hd ↦ hε_SD d (mem_filter.mp hd).1,
            sum_const, nsmul_eq_mul, mul_comm]
        rw [hsum, hSD_eq] at hv; exact mul_left_cancel₀ hp_ne (by linarith))

private lemma false_of_c4_system_sym {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (B D' A C : ZMod p × ZMod p → ℤ)
    (hB_rng : ∀ v, 0 ≤ B v ∧ B v ≤ 2) (hD_rng : ∀ v, 0 ≤ D' v ∧ D' v ≤ 2)
    (hA_supp : ∀ v, (B v = 1 → A v = 1 ∨ A v = -1) ∧ (B v ≠ 1 → A v = 0))
    (hC_supp : ∀ v, (D' v = 1 → C v = 1 ∨ C v = -1) ∧ (D' v ≠ 1 → C v = 0))
    (hS : (∑ v : ZMod p × ZMod p, B v = (p : ℤ) ^ 2 - p ∧
        ∑ v : ZMod p × ZMod p, D' v = (p : ℤ) ^ 2) ∨
      (∑ v : ZMod p × ZMod p, B v = (p : ℤ) ^ 2 ∧
        ∑ v : ZMod p × ZMod p, D' v = (p : ℤ) ^ 2 - p))
    (hauto : ∀ g : ZMod p × ZMod p,
      (∑ v : ZMod p × ZMod p, A v * A (v - g)) + (∑ v : ZMod p × ZMod p, C v * C (v - g)) =
      if g = 0 then (p : ℤ) ^ 2 else 0)
    (hchar : ∀ d : Option (ZMod p),
      (∃ (ε : ℤ) (c : ZMod p), (ε = 1 ∨ ε = -1) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ v : ZMod p × ZMod p, (B v : ℂ) * ζ ^ (projDir d v).val = (ε * p : ℂ) * ζ ^ c.val) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ v : ZMod p × ZMod p, (D' v : ℂ) * ζ ^ (projDir d v).val = 0)) ∨
      (∃ (ε : ℤ) (c : ZMod p), (ε = 1 ∨ ε = -1) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ v : ZMod p × ZMod p, (B v : ℂ) * ζ ^ (projDir d v).val = 0) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ v : ZMod p × ZMod p, (D' v : ℂ) * ζ ^ (projDir d v).val = (ε * p : ℂ) * ζ ^ c.val))) :
    False := by
  rcases hS with ⟨hSB, hSD⟩ | ⟨hSB, hSD⟩
  · exact false_of_c4_system hp hp5 B D' A C hB_rng hD_rng hA_supp hC_supp hSB hSD hauto hchar
  · exact false_of_c4_system hp hp5 D' B C A hD_rng hB_rng hC_supp hA_supp hSD hSB
      (fun g ↦ by rw [add_comm]; exact hauto g)
      (fun d ↦ by
        rcases hchar d with ⟨ε, c, hε, hB, hD⟩ | ⟨ε, c, hε, hB, hD⟩
        · exact Or.inr ⟨ε, c, hε, hD, hB⟩
        · exact Or.inl ⟨ε, c, hε, hD, hB⟩)

end CoreSystem

/-! ### Section 2: Shared $C_4$-Quotient Helpers and Nonexistence in $G_{10}(p)$ and $G_{12}(p)$ -/

section MainTheorems

private lemma zmod4_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide

private lemma zmod2_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

private lemma sum_zmod2_eq {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ t : ZMod 2, f t = f 0 + f 1 := Fin.sum_univ_two f

private def mod2Hom : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) where
  toFun k := Multiplicative.ofAdd ((Multiplicative.toAdd k).val : ZMod 2)
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
    rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
      rcases zmod4_cases b with rfl | rfl | rfl | rfl <;> decide

private lemma fiberCount_c4_coord_split {G : Type*} [DecidableEq G] {p : ℕ} [NeZero p]
    (e : G ≃ (ZMod p × ZMod p) × ZMod 4) (E : Finset G)
    (P : ZMod p × ZMod p → Prop) [DecidablePred P] (t : ZMod 2) (k₁ k₂ : ZMod 4) (hne : k₁ ≠ k₂)
    (hiff : ∀ k : ZMod 4, (k.val : ZMod 2) = t ↔ k = k₁ ∨ k = k₂) :
    (#(E.filter fun g ↦ P (e g).1 ∧ (((e g).2).val : ZMod 2) = t) : ℤ) =
      ∑ v ∈ (univ : Finset (ZMod p × ZMod p)).filter P,
        ((if e.symm (v, k₁) ∈ E then (1 : ℤ) else 0) +
          (if e.symm (v, k₂) ∈ E then (1 : ℤ) else 0)) := by
  rw [sum_add_distrib]
  have hcard_k : ∀ k : ZMod 4, (#(E.filter fun g ↦ P (e g).1 ∧ (e g).2 = k) : ℤ) =
      ∑ v ∈ (univ : Finset (ZMod p × ZMod p)).filter P,
        if e.symm (v, k) ∈ E then (1 : ℤ) else 0 := fun k ↦ by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_bij (fun g _ ↦ (e g).1)
      (fun g hg ↦ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2.1⟩, by
        rw [← (mem_filter.mp hg).2.2, Prod.mk.eta, e.symm_apply_apply]; exact (mem_filter.mp hg).1⟩)
      (fun g₁ hg₁ g₂ hg₂ h ↦ e.injective (Prod.ext h
        ((mem_filter.mp hg₁).2.2.trans (mem_filter.mp hg₂).2.2.symm)))
      (fun v hv ↦ ⟨e.symm (v, k),
        mem_filter.mpr ⟨(mem_filter.mp hv).2, by
          rw [e.apply_symm_apply]; exact ⟨(mem_filter.mp (mem_filter.mp hv).1).2, rfl⟩⟩,
        by rw [e.apply_symm_apply]⟩) :
      #(E.filter fun g ↦ P (e g).1 ∧ (e g).2 = k) =
        #(((univ : Finset (ZMod p × ZMod p)).filter P).filter fun v ↦ e.symm (v, k) ∈ E))
  have hsplit : (E.filter fun g ↦ P (e g).1 ∧ (((e g).2).val : ZMod 2) = t) =
      (E.filter fun g ↦ P (e g).1 ∧ (e g).2 = k₁) ∪ (E.filter fun g ↦ P (e g).1 ∧
        (e g).2 = k₂) := by
    ext g; simp only [mem_filter, mem_union, hiff]; tauto
  have hdisj' : Disjoint (E.filter fun g ↦ P (e g).1 ∧ (e g).2 = k₁)
      (E.filter fun g ↦ P (e g).1 ∧ (e g).2 = k₂) := by
    rw [disjoint_filter]; intro g _ h1 h2; exact hne (h1.2.symm.trans h2.2)
  rw [hsplit, card_union_of_disjoint hdisj', Nat.cast_add, hcard_k k₁, hcard_k k₂]

private lemma card_c4_dir_fiber {G : Type*} [Fintype G] {p : ℕ} [NeZero p]
    (e : G ≃ (ZMod p × ZMod p) × ZMod 4) (d : Option (ZMod p)) (a : ZMod p) (t : ZMod 2) :
    #((univ : Finset G).filter fun g ↦ projDir d (e g).1 = a ∧ (((e g).2).val : ZMod 2) = t) =
      2 * p := by
  have hkt : #((univ : Finset (ZMod 4)).filter fun k ↦ (k.val : ZMod 2) = t) = 2 := by
    rcases zmod2_cases t with rfl | rfl <;> decide
  rw [show 2 * p = #(((univ : Finset (ZMod p × ZMod p)).filter fun v ↦ projDir d v = a) ×ˢ
      ((univ : Finset (ZMod 4)).filter fun k ↦ (k.val : ZMod 2) = t)) by
    rw [card_product, card_projDir_eq, hkt, mul_comm]]
  exact Finset.card_bij (fun g _ ↦ e g)
    (fun g hg ↦ mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2.1⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2.2⟩⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun ⟨v, k⟩ hvk ↦ ⟨e.symm (v, k), mem_filter.mpr ⟨mem_univ _, by
      rw [e.apply_symm_apply]
      exact ⟨(mem_filter.mp (mem_product.mp hvk).1).2, (mem_filter.mp (mem_product.mp hvk).2).2⟩⟩,
      e.apply_symm_apply _⟩)

private lemma false_of_c4_group {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (e : G ≃ (ZMod p × ZMod p) × ZMod 4) {E : Finset G}
    (hE : E.IsMulDifferenceSet (4 * p ^ 2) (2 * p ^ 2 - p) (p ^ 2 - p))
    (he1 : e 1 = (0, 0))
    (hmul_even : ∀ u v k₁ k₂, (k₁ - k₂ = 0 ∨ k₁ - k₂ = 2) →
      e.symm (u, k₁) * (e.symm (v, k₂))⁻¹ = e.symm (u - v, k₁ - k₂))
    (hright_mul_inv : ∀ a b : G, (e (a * b⁻¹)).2 = (e a).2 - (e b).2)
    (φ2 : G →* Multiplicative (ZMod 2))
    (hφ2 : ∀ g, Multiplicative.toAdd (φ2 g) = (((e g).2).val : ZMod 2))
    (hchar_f : ∀ d : Option (ZMod p),
      let fB : ZMod p → ℤ := fun a ↦
        ∑ v ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun v ↦ projDir d v = a),
          ((if e.symm (v, 0) ∈ E then (1 : ℤ) else 0) + (if e.symm (v, 2) ∈ E then 1 else 0))
      let fD : ZMod p → ℤ := fun a ↦
        ∑ v ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun v ↦ projDir d v = a),
          ((if e.symm (v, 1) ∈ E then (1 : ℤ) else 0) + (if e.symm (v, 3) ∈ E then 1 else 0))
      (∃ (ε : ℤ) (c : ZMod p), (ε = 1 ∨ ε = -1) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ a : ZMod p, (fB a : ℂ) * ζ ^ a.val = (ε * p : ℂ) * ζ ^ c.val) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p → ∑ a : ZMod p, (fD a : ℂ) * ζ ^ a.val = 0)) ∨
      (∃ (ε : ℤ) (c : ZMod p), (ε = 1 ∨ ε = -1) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p → ∑ a : ZMod p, (fB a : ℂ) * ζ ^ a.val = 0) ∧
        (∀ ζ : ℂ, IsPrimitiveRoot ζ p →
          ∑ a : ZMod p, (fD a : ℂ) * ζ ^ a.val = (ε * p : ℂ) * ζ ^ c.val))) :
    False := by
  let ind : ZMod 4 → ZMod p × ZMod p → ℤ := fun k v ↦ if e.symm (v, k) ∈ E then 1 else 0
  let B : ZMod p × ZMod p → ℤ := fun v ↦ ind 0 v + ind 2 v
  let A : ZMod p × ZMod p → ℤ := fun v ↦ ind 0 v - ind 2 v
  let D' : ZMod p × ZMod p → ℤ := fun v ↦ ind 1 v + ind 3 v
  let C : ZMod p × ZMod p → ℤ := fun v ↦ ind 1 v - ind 3 v
  have hpair : ∀ k₁ k₂ v, (0 ≤ ind k₁ v + ind k₂ v ∧ ind k₁ v + ind k₂ v ≤ 2) ∧
      ((ind k₁ v + ind k₂ v = 1 → ind k₁ v - ind k₂ v = 1 ∨ ind k₁ v - ind k₂ v = -1) ∧
        (ind k₁ v + ind k₂ v ≠ 1 → ind k₁ v - ind k₂ v = 0)) := fun k₁ k₂ v ↦ by
    dsimp only [ind]; split_ifs <;> omega
  -- 1. Autocorrelation identity for (A, C).
  have hauto : ∀ g : ZMod p × ZMod p,
      (∑ v : ZMod p × ZMod p, A v * A (v - g)) + (∑ v : ZMod p × ZMod p, C v * C (v - g)) =
      if g = 0 then (p : ℤ) ^ 2 else 0 := fun g ↦ by
    have hdiff : ∀ r : ZMod 4, (r = 0 ∨ r = 2) →
        ∑ v : ZMod p × ZMod p, ∑ k : ZMod 4, ind k v * ind (k - r) (v - g) =
          (mulDiffCount E E (e.symm (g, r)) : ℤ) := fun r hr ↦ by
      have hnat : (∑ v : ZMod p × ZMod p, ∑ k : ZMod 4,
          if e.symm (v, k) ∈ E ∧ e.symm (v - g, k - r) ∈ E then 1 else 0) =
          mulDiffCount E E (e.symm (g, r)) := by
        rw [mulDiffCount_def, ← Fintype.sum_prod_type', ← sum_filter, sum_const, smul_eq_mul,
          mul_one]
        refine Finset.card_bij (fun x _ ↦ (e.symm x, e.symm (x.1 - g, x.2 - r))) ?_
          (fun _ _ _ _ h ↦ e.symm.injective (Prod.mk.inj h).1) ?_
        · rintro ⟨v, k⟩ hx; rcases (mem_filter.mp hx).2 with ⟨h1, h2⟩
          refine mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, ?_⟩
          rw [hmul_even v (v - g) k (k -
            r) (by rwa [sub_sub_cancel]), sub_sub_cancel, sub_sub_cancel]
        · rintro ⟨a, b⟩ hab
          rcases mem_filter.mp hab with ⟨hprod, hmul⟩; rcases mem_product.mp hprod with ⟨ha, hb⟩
          have hk_sub : (e a).2 - (e b).2 = r := by
            rw [← hright_mul_inv a b, hmul, e.apply_symm_apply]
          have hmul' : e.symm ((e a).1 - (e b).1, (e a).2 - (e b).2) = e.symm (g, r) := by
            rw [← hmul_even _ _ _ _ (hk_sub.symm ▸ hr), Prod.mk.eta, Prod.mk.eta,
              e.symm_apply_apply, e.symm_apply_apply, hmul]
          have hv_sub : (e a).1 - (e b).1 = g := (Prod.mk.inj (e.symm.injective hmul')).1
          have heb : e b = ((e a).1 - g, (e a).2 - r) :=
            Prod.ext (by rw [← hv_sub, sub_sub_cancel]) (by rw [← hk_sub, sub_sub_cancel])
          refine ⟨e a, mem_filter.mpr ⟨mem_univ _, by rwa [Prod.mk.eta, e.symm_apply_apply],
            by rw [← heb, e.symm_apply_apply]; exact hb⟩,
            Prod.ext (e.symm_apply_apply a)
              (by change e.symm ((e a).1 - g, (e a).2 - r) = b; rw [← heb, e.symm_apply_apply])⟩
      simp_rw [show ∀ v k, ind k v * ind (k - r) (v - g) =
          ((if e.symm (v, k) ∈ E ∧ e.symm (v - g, k - r) ∈ E then (1 : ℕ) else 0 : ℕ) : ℤ) from
        fun v k ↦ by dsimp only [ind]; by_cases h1 : e.symm (v, k) ∈ E <;>
          by_cases h2 : e.symm (v - g, k - r) ∈ E <;> simp [h1, h2]]
      exact_mod_cast hnat
    have hsub : (∑ v : ZMod p × ZMod p, A v * A (v - g)) +
      (∑ v : ZMod p × ZMod p, C v * C (v - g)) =
        (∑ v : ZMod p × ZMod p, ∑ k : ZMod 4, ind k v * ind k (v - g)) -
          (∑ v : ZMod p × ZMod p, ∑ k : ZMod 4, ind k v * ind (k - 2) (v - g)) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ ↦ ?_
      have hk : ∀ f : ZMod 4 → ℤ, ∑ k : ZMod 4, f k = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four
      rw [hk, hk]; dsimp only [A, C]
      have h02 : (0 : ZMod 4) - 2 = 2 := by decide
      have h12 : (1 : ZMod 4) - 2 = 3 := by decide
      have h22 : (2 : ZMod 4) - 2 = 0 := by decide
      have h32 : (3 : ZMod 4) - 2 = 1 := by decide
      rw [h02, h12, h22, h32]; ring
    have hp2 : p ≤ p ^ 2 := by nlinarith [hp.two_le]
    have h2p : p ≤ 2 * p ^ 2 := by nlinarith
    have h0 := hdiff 0 (Or.inl rfl); simp only [sub_zero] at h0
    have h2 := hdiff 2 (Or.inr rfl)
    have hm2 : (mulDiffCount E E (e.symm (g, 2)) : ℤ) = (p : ℤ) ^ 2 - p := by
      have hne : e.symm (g, 2) ≠ 1 := fun h ↦ by
        have h20 : (2 : ZMod 4) = 0 := by
          have := congrArg (fun x ↦ (e x).2) h; rwa [e.apply_symm_apply, he1] at this
        exact absurd h20 (by decide)
      rw [hE.2.2 _ hne]; zify [hp2]
    rw [hsub, h0, h2, hm2]
    by_cases hg : g = 0
    · subst hg; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        show e.symm (0, 0) = 1 from e.injective (by rw [e.apply_symm_apply, he1]),
        mulDiffCount_self_one, hE.card]; zify [h2p]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg]
      have hne : e.symm (g, 0) ≠ 1 := fun h ↦ hg (by
        have := congrArg (fun x ↦ (e x).1) h; rwa [e.apply_symm_apply, he1] at this)
      rw [hE.2.2 _ hne]; zify [hp2]; ring
  -- 2. Coset sizes via ZMod 2 quotient.
  have hfib2 : ∀ t : ZMod 2,
      #((univ : Finset G).filter fun g ↦ Multiplicative.toAdd (φ2 g) = t) = 2 * p ^ 2 := fun t ↦ by
    have hkt : #((univ : Finset (ZMod 4)).filter fun k ↦ (k.val : ZMod 2) = t) = 2 := by
      rcases zmod2_cases t with rfl | rfl <;> decide
    rw [show 2 * p ^ 2 = #((univ : Finset (ZMod p × ZMod p)) ×ˢ
        ((univ : Finset (ZMod 4)).filter fun k ↦ (k.val : ZMod 2) = t)) by
      rw [card_product, hkt, card_univ, Fintype.card_prod, ZMod.card]; ring]
    exact Finset.card_bij (fun g _ ↦ e g)
      (fun g hg ↦ mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by
        rw [← hφ2 g]; exact (mem_filter.mp hg).2⟩⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun ⟨v, k⟩ hvk ↦ ⟨e.symm (v, k), mem_filter.mpr ⟨mem_univ _, by
        rw [hφ2, e.apply_symm_apply]; exact (mem_filter.mp (mem_product.mp hvk).2).2⟩,
        e.apply_symm_apply _⟩)
  obtain ⟨_, hsum2, hconv2⟩ := fiberCount_add_conv_of_menon hp hE φ2 hfib2
  let f2 : ZMod 2 → ℤ := fun t ↦ fiberCount (fun g ↦ Multiplicative.toAdd (φ2 g)) E t
  have hf2_eq : ∀ (t : ZMod 2) (k₁ k₂ : ZMod 4), k₁ ≠ k₂ →
      (∀ k : ZMod 4, (k.val : ZMod 2) = t ↔ k = k₁ ∨ k = k₂) →
      f2 t = ∑ v : ZMod p × ZMod p, (ind k₁ v + ind k₂ v) := fun t k₁ k₂ hne hiff ↦ by
    have h := fiberCount_c4_coord_split e E (fun _ ↦ True) t k₁ k₂ hne hiff
    simp only [true_and, filter_true] at h
    rw [show f2 t = (#(E.filter fun g ↦ (((e g).2).val : ZMod 2) = t) : ℤ) by
      dsimp only [f2]; rw [fiberCount_def]; congr 2; ext g; simp only [mem_filter, hφ2], h]
  have hS : (∑ v : ZMod p × ZMod p, B v = (p : ℤ) ^ 2 - p ∧
        ∑ v : ZMod p × ZMod p, D' v = (p : ℤ) ^ 2) ∨
      (∑ v : ZMod p × ZMod p, B v = (p : ℤ) ^ 2 ∧
        ∑ v : ZMod p × ZMod p, D' v = (p : ℤ) ^ 2 - p) := by
    rw [← hf2_eq 0 0 2 (by decide) (by decide), ← hf2_eq 1 1 3 (by decide) (by decide)]
    have hsum' : f2 0 + f2 1 = 2 * (p : ℤ) ^ 2 - p := by simpa only [sum_zmod2_eq] using hsum2
    have hconv0 : f2 0 * f2 0 + f2 1 * f2 1 =
        (p : ℤ) ^ 2 + 2 * (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - p) := by
      have h := hconv2 0; rw [sum_zmod2_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h
      simpa only [zero_add, add_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using h
    have hconv1 : f2 1 * f2 0 + f2 0 * f2 1 = 2 * (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 - p) := by
      have h := hconv2 1
      rw [sum_zmod2_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)] at h
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [add_zero, h11, zero_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (f2 0 - f2 1) ^ 2 = (p : ℤ) ^ 2 by
      linear_combination hconv0 - hconv1) with h | h
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  exact false_of_c4_system_sym hp hp5 B D' A C
    (fun v ↦ (hpair 0 2 v).1) (fun v ↦ (hpair 1 3 v).1)
    (fun v ↦ (hpair 0 2 v).2) (fun v ↦ (hpair 1 3 v).2) hS hauto
    fun d ↦ by simpa only [B, D', ind, zmod_prime_charSum_eq_proj] using hchar_f d

/-- Nonexistence of Menon difference sets in `PresentedGroup.IiamsG10 p` for every prime `p ≥ 5`. -/
theorem not_exists_isMenonDifferenceSet_iiamsG10 {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∃ D : Finset (IiamsG10 p), D.IsMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hcard : Fintype.card (IiamsG10 p) = 4 * p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_iiamsG10]
  obtain ⟨E, hE⟩ := exists_menon_sub_of_menon hp hcard hD
  let e : IiamsG10 p ≃ (ZMod p × ZMod p) × ZMod 4 := Multiplicative.toAdd
  let φ2 : IiamsG10 p →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ mod2Hom (Multiplicative.ofAdd (e g).2)
      map_one' := rfl
      map_mul' := fun x y ↦ by
        change mod2Hom (Multiplicative.ofAdd ((e x).2 + (e y).2)) = _; rw [ofAdd_add, map_mul] }
  refine false_of_c4_group hp hp5 e hE rfl
    (fun u v k₁ k₂ _ ↦ Multiplicative.toAdd.injective
      (Prod.ext (sub_eq_add_neg u v).symm (sub_eq_add_neg k₁ k₂).symm))
    (fun a b ↦ by simp only [e, toAdd_mul, toAdd_inv, Prod.snd_add, Prod.snd_neg, sub_eq_add_neg])
    φ2 (fun _ ↦ rfl) fun d ↦ ?_
  intro fB fD
  let φ : IiamsG10 p →* Multiplicative (ZMod p × ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (projDir d (e g).1, Multiplicative.toAdd (φ2 g))
      map_one' := Multiplicative.toAdd.injective (Prod.ext (projDir_zero d) rfl)
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (Prod.ext (projDir_add d _ _) (by
        change Multiplicative.toAdd (φ2 (x * y)) = _; rw [map_mul]; rfl)) }
  have hfib : ∀ q : ZMod p × ZMod 2,
      #((univ : Finset (IiamsG10 p)).filter fun g ↦ Multiplicative.toAdd (φ g) = q) = 2 * p :=
    fun ⟨a, t⟩ ↦ (congrArg Finset.card (by
      ext g; simp only [mem_filter, mem_univ, true_and]
      exact (Prod.mk.injEq _ _ _ _).to_iff)).trans (card_c4_dir_fiber e d a t)
  obtain ⟨_, _, hconv⟩ := fiberCount_add_conv_of_menon hp hE φ hfib
  let f : ZMod p × ZMod 2 → ℤ := fun q ↦ fiberCount (fun g ↦ Multiplicative.toAdd (φ g)) E q
  have hf_eq : ∀ (a : ZMod p) (t : ZMod 2) (k₁ k₂ : ZMod 4), k₁ ≠ k₂ →
      (∀ k : ZMod 4, (k.val : ZMod 2) = t ↔ k = k₁ ∨ k = k₂) →
      f (a, t) = ∑ v ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun v ↦ projDir d v = a),
        ((if e.symm (v, k₁) ∈ E then (1 : ℤ) else 0) + (if e.symm (v, k₂) ∈ E then 1 else 0)) :=
    fun a t k₁ k₂ hne hiff ↦ by
      rw [show f (a, t) = (#(E.filter fun g ↦ projDir d (e g).1 = a ∧
          (((e g).2).val : ZMod 2) = t) : ℤ) by
        dsimp only [f]; rw [fiberCount_def]
        exact_mod_cast congrArg Finset.card (by
          ext g; simp only [mem_filter]
          exact and_congr_right fun _ ↦ (Prod.mk.injEq _ _ _ _).to_iff)]
      exact fiberCount_c4_coord_split e E (fun v ↦ projDir d v = a) t k₁ k₂ hne hiff
  have hf0 : ∀ a, f (a, 0) = fB a := fun a ↦ hf_eq a 0 0 2 (by decide) (by decide)
  have hf1 : ∀ a, f (a, 1) = fD a := fun a ↦ hf_eq a 1 1 3 (by decide) (by decide)
  have hnorm_sgn : ∀ (s : ℤ), (s = 1 ∨ s = -1) → ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ‖∑ a : ZMod p, ((fB a + s * fD a : ℤ) : ℂ) * ζ ^ a.val‖ ^ 2 = (p : ℝ) ^ 2 :=
        fun s hs ζ hζ ↦ by
    let χ : ZMod p × ZMod 2 → ℂ := fun q ↦ ζ ^ q.1.val * (if q.2 = 0 then (1 : ℂ) else (s : ℂ))
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h01 : (1 : ZMod 2) ≠ 0 := by decide
    have h := char_normSq_of_conv f ((2 * p : ℕ) * ((p : ℤ) ^ 2 - p)) p hconv χ (by simp [χ])
      (fun ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ ↦ by
        dsimp only [χ]; rw [Prod.fst_add, Prod.snd_add, zmod_pow_add' hζ.pow_eq_one]
        rcases zmod2_cases t₁ with rfl | rfl <;> rcases zmod2_cases t₂ with rfl | rfl <;>
          rcases hs with rfl | rfl <;> simp only [add_zero, zero_add, h11, h01, ite_true,
            ite_false, Int.cast_one, Int.cast_neg] <;> ring)
      (fun ⟨a, t⟩ ↦ by
        dsimp only [χ]; rw [Prod.fst_neg, Prod.snd_neg, zmod_pow_neg_eq_star hζ.pow_eq_one,
          star_mul']
        rcases zmod2_cases t with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [mul_comm])
      (by
        rw [Fintype.sum_prod_type]
        simp_rw [show ∀ a : ZMod p, ∑ t : ZMod 2, χ (a, t) = ζ ^ a.val * (1 + (s : ℂ)) from
          fun a ↦ by rw [sum_zmod2_eq]; dsimp only [χ]; simp [h01, mul_add]]
        rw [← sum_mul, zmod_sum_pow_zero hζ hp.one_lt, zero_mul])
    have hrew : ∑ q : ZMod p × ZMod 2, (f q : ℂ) * χ q =
        ∑ a : ZMod p, ((fB a + s * fD a : ℤ) : ℂ) * ζ ^ a.val := by
      rw [Fintype.sum_prod_type]; refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_zmod2_eq]; dsimp only [χ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h01, hf0 a, hf1 a]; push_cast; ring
    rwa [hrew] at h
  obtain ⟨e₁, j₁, he₁, hj₁⟩ := normSq_zmod_prime_to_sign hp hp_odd (fun a ↦ fB a + fD a)
    fun ζ hζ ↦ by simpa only [one_mul] using hnorm_sgn 1 (Or.inl rfl) ζ hζ
  obtain ⟨e₂, j₂, he₂, hj₂⟩ := normSq_zmod_prime_to_sign hp hp_odd (fun a ↦ fB a - fD a)
    fun ζ hζ ↦ by simpa only [neg_one_mul, ← sub_eq_add_neg] using hnorm_sgn (-1) (Or.inr rfl) ζ hζ
  have h2B : ∀ ζ : ℂ, IsPrimitiveRoot ζ p → 2 * ∑ a : ZMod p, (fB a : ℂ) * ζ ^ a.val =
      (p : ℂ) * ((e₁ : ℂ) * ζ ^ j₁.val + (e₂ : ℂ) * ζ ^ j₂.val) := fun ζ hζ ↦ by
    have hadd : (∑ a : ZMod p, ((fB a + fD a : ℤ) : ℂ) * ζ ^ a.val) +
        (∑ a : ZMod p, ((fB a - fD a : ℤ) : ℂ) * ζ ^ a.val) =
        2 * ∑ a : ZMod p, (fB a : ℂ) * ζ ^ a.val := by
      rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun a _ ↦ by push_cast; ring
    rw [← hadd, hj₁ ζ hζ, hj₂ ζ hζ]; ring
  have h2D : ∀ ζ : ℂ, IsPrimitiveRoot ζ p → 2 * ∑ a : ZMod p, (fD a : ℂ) * ζ ^ a.val =
      (p : ℂ) * ((e₁ : ℂ) * ζ ^ j₁.val - (e₂ : ℂ) * ζ ^ j₂.val) := fun ζ hζ ↦ by
    have hsub : (∑ a : ZMod p, ((fB a + fD a : ℤ) : ℂ) * ζ ^ a.val) -
        (∑ a : ZMod p, ((fB a - fD a : ℤ) : ℂ) * ζ ^ a.val) =
        2 * ∑ a : ZMod p, (fD a : ℂ) * ζ ^ a.val := by
      rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun a _ ↦ by push_cast; ring
    rw [← hsub, hj₁ ζ hζ, hj₂ ζ hζ]; ring
  have hζ₀ := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have : Fact p.Prime := ⟨hp⟩
  have hj_eq : j₁ = j₂ :=
    zmod_prime_two_signed_roots_dvd_two (by omega) hζ₀ fB he₁ (h2B _ hζ₀)
  subst hj_eq
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
  · exact Or.inl ⟨1, j₁, Or.inl rfl,
      fun ζ hζ ↦ by have h := h2B ζ hζ; push_cast at h ⊢; linear_combination h / 2,
      fun ζ hζ ↦ by have h := h2D ζ hζ; push_cast at h ⊢; linear_combination h / 2⟩
  · exact Or.inr ⟨1, j₁, Or.inl rfl,
      fun ζ hζ ↦ by have h := h2B ζ hζ; push_cast at h ⊢; linear_combination h / 2,
      fun ζ hζ ↦ by have h := h2D ζ hζ; push_cast at h ⊢; linear_combination h / 2⟩
  · exact Or.inr ⟨-1, j₁, Or.inr rfl,
      fun ζ hζ ↦ by have h := h2B ζ hζ; push_cast at h ⊢; linear_combination h / 2,
      fun ζ hζ ↦ by have h := h2D ζ hζ; push_cast at h ⊢; linear_combination h / 2⟩
  · exact Or.inl ⟨-1, j₁, Or.inr rfl,
      fun ζ hζ ↦ by have h := h2B ζ hζ; push_cast at h ⊢; linear_combination h / 2,
      fun ζ hζ ↦ by have h := h2D ζ hζ; push_cast at h ⊢; linear_combination h / 2⟩

/-- Nonexistence of Menon difference sets in `PresentedGroup.IiamsG12 p` for every prime `p ≥ 5`. -/
theorem not_exists_isMenonDifferenceSet_iiamsG12 {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ∃ D : Finset (IiamsG12 p), D.IsMenonDifferenceSet := by
  rintro ⟨D, hD⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hcard : Fintype.card (IiamsG12 p) = 4 * p ^ 2 := by
    rw [← Nat.card_eq_fintype_card, SemidirectProduct.card,
      Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_prod, Nat.card_zmod, Nat.card_zmod]; ring
  obtain ⟨E, hE⟩ := exists_menon_sub_of_menon hp hcard hD
  let e : IiamsG12 p ≃ (ZMod p × ZMod p) × ZMod 4 :=
    { toFun := fun g ↦ (Multiplicative.toAdd g.left, Multiplicative.toAdd g.right)
      invFun := fun x ↦ ⟨Multiplicative.ofAdd x.1, Multiplicative.ofAdd x.2⟩
      left_inv := fun ⟨_, _⟩ ↦ SemidirectProduct.ext rfl rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hact_eval : ∀ (k : ZMod 4) (u : ZMod p × ZMod p),
      (zmodFourAction (AddEquiv.neg (ZMod p × ZMod p)) (fun a ↦ by simp) (Multiplicative.ofAdd k))
        (Multiplicative.ofAdd u) =
      Multiplicative.ofAdd (if (k.val : ZMod 2) = 0 then u else -u) := fun k u ↦ by
    rcases zmod4_cases k with rfl | rfl | rfl | rfl
    · change (zmodFourAction (AddEquiv.neg _) _ 1) (Multiplicative.ofAdd u) = _
      simp only [map_one, MulAut.one_apply]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : ((0 : ZMod 4).val : ZMod 2) = 0) h]
    · rw [zmodFourAction_ofAdd_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : ((1 : ZMod 4).val : ZMod 2) ≠ 0)]
      exact Multiplicative.toAdd.injective (by simp)
    · rw [zmodFourAction_ofAdd_two_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd (by decide : ((2 : ZMod 4).val : ZMod 2) = 0) h]; simp
    · rw [zmodFourAction_ofAdd_three_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : ((3 : ZMod 4).val : ZMod 2) ≠ 0)]
      exact Multiplicative.toAdd.injective (by simp)
  let φ2 : IiamsG12 p →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ mod2Hom g.right, map_one' := rfl, map_mul' := fun _ _ ↦ map_mul mod2Hom _ _ }
  refine false_of_c4_group hp hp5 e hE rfl
    (fun u v k₁ k₂ hdiff ↦ (eq_mul_inv_of_mul_eq (SemidirectProduct.ext (by
      simp only [e, Equiv.coe_fn_symm_mk, SemidirectProduct.mul_left, hact_eval]
      have hpar : ((k₁ - k₂).val : ZMod 2) = 0 := by rcases hdiff with h | h <;> rw [h] <;> decide
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hpar h, ← ofAdd_add, sub_add_cancel])
      (by simp only [e, Equiv.coe_fn_symm_mk, SemidirectProduct.mul_right, ← ofAdd_add,
        sub_add_cancel]))).symm)
    (fun a b ↦ by
      simp only [e, Equiv.coe_fn_mk, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
        toAdd_mul, toAdd_inv, sub_eq_add_neg])
    φ2 (fun _ ↦ rfl) fun d ↦ ?_
  intro fB fD
  let φ : IiamsG12 p →* GeneralizedDihedral (Multiplicative (ZMod p)) :=
    { toFun := fun g ↦ ⟨Multiplicative.ofAdd (projDir d (e g).1), mod2Hom g.right⟩
      map_one' := SemidirectProduct.ext (by simp [e, projDir_zero]) rfl
      map_mul' := fun x y ↦ by
        refine SemidirectProduct.ext ?_ (map_mul mod2Hom x.right y.right)
        simp only [e, Equiv.coe_fn_mk, SemidirectProduct.mul_left, GeneralizedDihedral.action_apply]
        obtain ⟨u, hu⟩ := Multiplicative.ofAdd.surjective y.left
        obtain ⟨k, hk⟩ := Multiplicative.ofAdd.surjective x.right
        rw [← hu, ← hk, hact_eval, toAdd_mul, toAdd_ofAdd, projDir_add]
        change Multiplicative.ofAdd (projDir d (Multiplicative.toAdd x.left) +
            projDir d (if (k.val : ZMod 2) = 0 then u else -u)) =
          Multiplicative.ofAdd (projDir d (Multiplicative.toAdd x.left)) *
            if (k.val : ZMod 2) = 0 then Multiplicative.ofAdd (projDir d u)
            else (Multiplicative.ofAdd (projDir d u))⁻¹
        by_cases h0 : (k.val : ZMod 2) = 0
        · simp only [h0, ite_true, ← ofAdd_add]
        · simp only [h0, ite_false, projDir_neg, ← ofAdd_neg, ← ofAdd_add] }
  have hfib : ∀ h : GeneralizedDihedral (Multiplicative (ZMod p)),
      #((univ : Finset (IiamsG12 p)).filter fun g ↦ φ g = h) = 2 * p := fun ⟨x, s⟩ ↦ by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective s
    rw [← card_c4_dir_fiber e d a t]; congr 1; ext g
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ ⟨Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left h),
        Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right h)⟩,
      fun ⟨h1, h2⟩ ↦ SemidirectProduct.ext (congrArg Multiplicative.ofAdd h1)
        (congrArg Multiplicative.ofAdd h2)⟩
  obtain ⟨_, _, hrot, hrefl⟩ := dihedral_fiber_conv_of_menon hp hE φ hfib
  have hfib_eq : ∀ (a : ZMod p) (t : ZMod 2) (k₁ k₂ : ZMod 4), k₁ ≠ k₂ →
      (∀ k : ZMod 4, (k.val : ZMod 2) = t ↔ k = k₁ ∨ k = k₂) →
      fiberCount φ E ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd t⟩ =
        ∑ v ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun v ↦ projDir d v = a),
          ((if e.symm (v, k₁) ∈ E then (1 : ℤ) else 0) + (if e.symm (v, k₂) ∈ E then 1 else 0)) :=
    fun a t k₁ k₂ hne hiff ↦ by
      rw [show fiberCount φ E ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd t⟩ =
          (#(E.filter fun g ↦ projDir d (e g).1 = a ∧ (((e g).2).val : ZMod 2) = t) : ℤ) by
        rw [fiberCount_def]
        exact_mod_cast congrArg Finset.card (by
          ext g; simp only [mem_filter]
          exact and_congr_right fun _ ↦
            ⟨fun h ↦ ⟨Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left h),
              Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right h)⟩,
            fun ⟨h1, h2⟩ ↦ SemidirectProduct.ext (congrArg Multiplicative.ofAdd h1)
              (congrArg Multiplicative.ofAdd h2)⟩)]
      exact fiberCount_c4_coord_split e E (fun v ↦ projDir d v = a) t k₁ k₂ hne hiff
  have hrot_eq : ∀ a : ZMod p,
      fiberCount φ E (GeneralizedDihedral.rot (Multiplicative.ofAdd a)) = fB a := fun a ↦
    hfib_eq a 0 0 2 (by decide) (by decide)
  have hrefl_eq : ∀ a : ZMod p,
      fiberCount φ E (GeneralizedDihedral.refl (Multiplicative.ofAdd a)) = fD a := fun a ↦
    hfib_eq a 1 1 3 (by decide) (by decide)
  have hdih : ∀ ζ : ℂ, IsPrimitiveRoot ζ p →
      ‖∑ a : ZMod p, (fB a : ℂ) * ζ ^ a.val‖ ^ 2 + ‖∑ a : ZMod p, (fD a : ℂ) * ζ ^ a.val‖ ^ 2 =
        (p : ℝ) ^ 2 ∧
      (∑ a : ZMod p, (fB a : ℂ) * ζ ^ a.val) * (∑ a : ZMod p, (fD a : ℂ) * ζ ^ a.val) = 0 :=
    fun ζ hζ ↦ dihedral_char_dichotomy fB fD (((2 * p : ℕ) : ℤ) * ((p : ℤ) ^ 2 - p)) p
      (fun h ↦ by simpa only [hrot_eq, hrefl_eq] using hrot h)
      (fun h ↦ by simpa only [hrot_eq, hrefl_eq] using hrefl h)
      (fun x ↦ ζ ^ x.val) (by simp) (zmod_pow_add' hζ.pow_eq_one)
      (zmod_pow_neg_eq_star hζ.pow_eq_one) (zmod_sum_pow_zero hζ hp.one_lt)
  have hζ₀ := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have : Fact p.Prime := ⟨hp⟩
  rcases mul_eq_zero.mp (hdih _ hζ₀).2 with hB0 | hD0
  · have hBall : ∀ ζ : ℂ, IsPrimitiveRoot ζ p → ∑ a : ZMod p, (fB a : ℂ) * ζ ^ a.val = 0 :=
      fun ζ hζ ↦ (zmod_prime_sum_eq_zero_iff_const fB ζ hζ).mpr
        ((zmod_prime_sum_eq_zero_iff_const fB _ hζ₀).mp hB0)
    obtain ⟨ε, c, hε, hc⟩ := normSq_zmod_prime_to_sign hp hp_odd fD fun ζ hζ ↦ by
      have hsq := (hdih ζ hζ).1; rw [hBall ζ hζ, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
      exact hsq
    exact Or.inr ⟨ε, c, hε, hBall, hc⟩
  · have hDall : ∀ ζ : ℂ, IsPrimitiveRoot ζ p → ∑ a : ZMod p, (fD a : ℂ) * ζ ^ a.val = 0 :=
      fun ζ hζ ↦ (zmod_prime_sum_eq_zero_iff_const fD ζ hζ).mpr
        ((zmod_prime_sum_eq_zero_iff_const fD _ hζ₀).mp hD0)
    obtain ⟨ε, c, hε, hc⟩ := normSq_zmod_prime_to_sign hp hp_odd fB fun ζ hζ ↦ by
      have hsq := (hdih ζ hζ).1; rw [hDall ζ hζ, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
      exact hsq
    exact Or.inl ⟨ε, c, hε, hc, hDall⟩

end MainTheorems

end Finset
