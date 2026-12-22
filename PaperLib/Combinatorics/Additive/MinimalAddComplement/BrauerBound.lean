/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import PaperLib.Combinatorics.Additive.MinimalAddComplement.Derived

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.FrobeniusNumber

/-!
# Brauer's Positive Linear Combination Theorem, Sharpness, and Finite-Set Interface

This module establishes the dominance of Brauer's sequential prefix-gcd derived bounds by Brauer's
endpoint-product bounds on monotone tuples (`Nat.brauerPosDerivedBound_le_brauerPosBound`,
`Nat.brauerDerivedBound_le_brauerFrobeniusBound`), deduces Brauer's positive linear combination
theorem (`Nat.exists_pos_linear_combination_of_gt_brauerPosBound`) and Frobenius closure corollary
(`Nat.mem_closure_range_of_gt_brauerFrobeniusBound`), verifies two- and three-generator
evaluations and sharpness witnesses (`Nat.brauerPosBound_fin_two`,
`Nat.not_exists_pos_linear_combination_brauerPosBound_pair`, `Nat.brauerPosBound_witness_three`,
`Nat.exists_pos_linear_combination_two_three_five`,
`Nat.not_exists_pos_linear_combination_two_four_five`), and provides an order-independent
`Finset ℕ` interface (`Finset.brauerPosBound`, `Finset.brauerFrobeniusBound`,
`Finset.exists_pos_linear_combination_of_gt_brauerPosBound`,
`Finset.mem_closure_of_gt_brauerFrobeniusBound`), unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Finset.brauerPosBound`: Brauer's positive linear combination bound on finite sets `S : Finset ℕ`.
* `Finset.brauerFrobeniusBound`: Brauer's Frobenius bound `S.brauerPosBound - ∑ s ∈ S, s` on
  `S : Finset ℕ`.

## Main results

* `Nat.brauerPosDerivedBound_le_brauerPosBound`, `Nat.brauerDerivedBound_le_brauerFrobeniusBound`:
  product-sum dominance bounds comparing `Nat.brauerPosDerivedBound` and `Nat.brauerDerivedBound`
  against `Nat.brauerPosBound` and `Nat.brauerFrobeniusBound` on monotone tuples of positive
  integers.
* `Nat.exists_pos_linear_combination_of_gt_brauerPosBound`: Brauer's positive linear combination
  theorem for monotone coprime tuples `a : Fin (k + 2) → ℕ` of positive integers.
* `Nat.mem_closure_range_of_gt_brauerFrobeniusBound`: Brauer's Frobenius closure corollary for
  monotone coprime tuples `a : Fin (k + 2) → ℕ` of positive integers.
* `Nat.brauerPosBound_fin_two`, `Nat.not_exists_pos_linear_combination_brauerPosBound_pair`:
  two-generator specialization `a₀ * a₁` and Sylvester sharpness for coprime pairs.
* `Nat.brauerPosBound_witness_three`, `Nat.exists_pos_linear_combination_two_three_five`,
  `Nat.not_exists_pos_linear_combination_two_four_five`: three-generator non-vacuity and sharpness
  witnesses on `![2, 3, 5]` and `![2, 4, 5]`.
* `Finset.brauerPosBound_def`, `Finset.brauerPosBound_empty`,
  `Finset.brauerPosBound_add_min_add_max`, `Finset.brauerPosBound_eq_orderEmbOfFin`,
  `Finset.exists_pos_linear_combination_of_gt_brauerPosBound`, `Finset.brauerFrobeniusBound_def`,
  `Finset.mem_closure_of_gt_brauerFrobeniusBound`: algebraic identities and representability
  results for the finite-set interface.

## References

* Alfred Brauer, *On a problem of partitions*, Amer. J. Math. **64** (1942), 299–312.
* J. J. Sylvester, *On subinvariants, i.e. semi-invariants to binary quantics of an unlimited
  order*, Amer. J. Math. **5** (1882), 79–136.
* Min Tang, Wenjing He, *On a problem of minimal additive complements for not eventually
  periodic $S$-difference sets*, arXiv:2607.27059 (2026) (source licensed under CC BY 4.0).

## Tags

additive combinatorics, Frobenius problem, Brauer bound, linear Diophantine equations
-/

public section

namespace Nat

/-! ### 1. Dominance of the derived bound by Brauer's bound and Brauer's main theorem -/

private lemma finset_gcd_map {α β : Type*} (s : Finset α) (f : α ↪ β) (g : β → ℕ) :
    (s.map f).gcd g = s.gcd (g ∘ f) := by
  apply Nat.dvd_antisymm
  · exact Finset.dvd_gcd fun x hx ↦ Finset.gcd_dvd (Finset.mem_map_of_mem f hx)
  · refine Finset.dvd_gcd fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.gcd_dvd hx

private lemma gcd_Iic_zero {m : ℕ} (a : Fin (m + 1) → ℕ) :
    (Finset.Iic (0 : Fin (m + 1))).gcd a = a 0 := by
  have hbot : (0 : Fin (m + 1)) = ⊥ := rfl
  rw [hbot, Finset.Iic_bot, Finset.gcd_singleton]
  exact normalize_eq (a 0)

private lemma gcd_Iic_last {m : ℕ} (a : Fin (m + 1) → ℕ) :
    (Finset.Iic (Fin.last m)).gcd a = Finset.univ.gcd a := by
  have htop : Fin.last m = (⊤ : Fin (m + 1)) := rfl
  rw [htop, Finset.Iic_top]

private lemma gcd_Iic_castSucc {m : ℕ} (a : Fin (m + 2) → ℕ) (j : Fin (m + 1)) :
    (Finset.Iic j.castSucc).gcd a = (Finset.Iic j).gcd (a ∘ Fin.castSucc) := by
  have hmap : Finset.Iic j.castSucc =
      (Finset.Iic j).map ⟨Fin.castSucc, Fin.castSucc_injective (m + 1)⟩ := by
    ext x
    simp only [Finset.mem_Iic, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      have hlt : x.val < m + 1 := Nat.lt_of_le_of_lt hx j.isLt
      refine ⟨⟨x.val, hlt⟩, ?_, ?_⟩
      · exact Fin.mk_le_mk.mpr hx
      · ext; rfl
    · rintro ⟨y, hy, rfl⟩
      exact Fin.castSucc_le_castSucc_iff.mpr hy
  rw [hmap, finset_gcd_map]
  rfl

private lemma gcd_Iic_dvd_of_le {m : ℕ} (a : Fin (m + 1) → ℕ) {i j : Fin (m + 1)} (hij : i ≤ j) :
    (Finset.Iic j).gcd a ∣ (Finset.Iic i).gcd a :=
  Finset.gcd_mono (Finset.Iic_subset_Iic.mpr hij)

private lemma gcd_Iic_pos {m : ℕ} {a : Fin (m + 1) → ℕ} (ha0 : 0 < a 0) (j : Fin (m + 1)) :
    0 < (Finset.Iic j).gcd a := by
  have hdvd : (Finset.Iic j).gcd a ∣ a 0 :=
    Finset.gcd_dvd (Finset.mem_Iic.mpr (Fin.zero_le j))
  exact Nat.pos_of_dvd_of_pos hdvd ha0

private lemma gcd_univ_snoc {m : ℕ} (a : Fin (m + 2) → ℕ) :
    Finset.univ.gcd a =
      Nat.gcd (Finset.univ.gcd (a ∘ Fin.castSucc)) (a (Fin.last (m + 1))) := by
  have huniv : (Finset.univ : Finset (Fin (m + 2))) =
      insert (Fin.last (m + 1))
        (Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective (m + 1)⟩) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_iff]
    rcases Fin.eq_castSucc_or_eq_last x with ⟨y, rfl⟩ | rfl
    · exact Or.inr ⟨y, trivial, rfl⟩
    · exact Or.inl rfl
  rw [huniv, Finset.gcd_insert, finset_gcd_map]
  exact Nat.gcd_comm _ _

private lemma sum_mul_le_sum_init_add_prod_mul_last :
    ∀ {r : ℕ} {b q : Fin (r + 1) → ℕ},
      Monotone b → (∀ j, 0 < q j) →
      ∑ j : Fin (r + 1), b j * q j ≤
        (∑ j : Fin r, b j.castSucc) + (∏ j : Fin (r + 1), q j) * b (Fin.last r)
  | 0, b, q, _, _ => by
    rw [Fin.sum_univ_one, Fin.prod_univ_one]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.last_zero]
    exact (Nat.mul_comm _ _).le
  | r + 1, b, q, hb, hq => by
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hih := sum_mul_le_sum_init_add_prod_mul_last
      (b := b ∘ Fin.castSucc) (q := q ∘ Fin.castSucc)
      (fun i j hij ↦ hb (Fin.castSucc_le_castSucc_iff.mpr hij))
      (fun j ↦ hq j.castSucc)
    have hM_pos : 0 < ∏ j : Fin (r + 1), q j.castSucc :=
      Finset.prod_pos fun j _ ↦ hq j.castSucc
    have hQ_pos : 0 < q (Fin.last (r + 1)) := hq (Fin.last (r + 1))
    have hb_le : b (Fin.last r).castSucc ≤ b (Fin.last (r + 1)) :=
      hb (Fin.le_last _)
    have hsum_split : ∑ j : Fin (r + 1), b j.castSucc =
        (∑ j : Fin r, b j.castSucc.castSucc) + b (Fin.last r).castSucc :=
      Fin.sum_univ_castSucc (fun j : Fin (r + 1) ↦ b j.castSucc)
    rw [hsum_split]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hM_pos
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' hQ_pos
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hb_le
    change (∑ j : Fin (r + 1), b j.castSucc * q j.castSucc) ≤
      (∑ j : Fin r, b j.castSucc.castSucc) +
        (∏ j : Fin (r + 1), q j.castSucc) * b (Fin.last r).castSucc at hih
    have hstep :
        (∏ j : Fin (r + 1), q j.castSucc) * b (Fin.last r).castSucc +
          b (Fin.last (r + 1)) * q (Fin.last (r + 1)) ≤
        b (Fin.last r).castSucc +
          ((∏ j : Fin (r + 1), q j.castSucc) * q (Fin.last (r + 1))) *
            b (Fin.last (r + 1)) := by
      rw [hm, hs, hd]
      have hnonneg : 0 ≤ m * s * b (Fin.last r).castSucc + m * s * d + m * d := Nat.zero_le _
      linarith
    omega

private lemma prod_gcd_div_mul_last :
    ∀ {m : ℕ} {a : Fin (m + 1) → ℕ},
      (∀ i, 0 < a i) →
      (∏ j : Fin m, ((Finset.Iic j.castSucc).gcd a / (Finset.Iic j.succ).gcd a)) *
        Finset.univ.gcd a = a 0
  | 0, a, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [← gcd_Iic_last, show Fin.last 0 = (0 : Fin 1) from rfl, gcd_Iic_zero]
  | m + 1, a, hpos => by
    rw [Fin.prod_univ_castSucc]
    have hdiv : ((Finset.Iic (Fin.last m).castSucc).gcd a /
        (Finset.Iic (Fin.last m).succ).gcd a) * Finset.univ.gcd a =
        Finset.univ.gcd (a ∘ Fin.castSucc) := by
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hlast, gcd_Iic_last, gcd_Iic_castSucc a (Fin.last m), gcd_Iic_last]
      have hdvd : Finset.univ.gcd a ∣ Finset.univ.gcd (a ∘ Fin.castSucc) := by
        rw [gcd_univ_snoc]
        exact Nat.gcd_dvd_left _ _
      exact Nat.div_mul_cancel hdvd
    have hprod_eq :
        ∏ i : Fin m,
          ((Finset.Iic i.castSucc.castSucc).gcd a / (Finset.Iic i.castSucc.succ).gcd a) =
        ∏ i : Fin m,
          ((Finset.Iic i.castSucc).gcd (a ∘ Fin.castSucc) /
            (Finset.Iic i.succ).gcd (a ∘ Fin.castSucc)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.succ_castSucc, gcd_Iic_castSucc a i.castSucc, gcd_Iic_castSucc a i.succ]
    rw [mul_assoc, hdiv, hprod_eq]
    exact prod_gcd_div_mul_last (a := a ∘ Fin.castSucc) (fun i ↦ hpos i.castSucc)

/-- For any monotone tuple `a : Fin (k + 2) → ℕ` of positive natural numbers, Brauer's positive
derived bound is at most `Nat.brauerPosBound a`. -/
theorem brauerPosDerivedBound_le_brauerPosBound {k : ℕ} {a : Fin (k + 2) → ℕ}
    (hpos : ∀ i, 0 < a i) (hmono : Monotone a) :
    brauerPosDerivedBound a ≤ brauerPosBound a := by
  rw [brauerPosDerivedBound_def, brauerPosBound_def]
  let b : Fin (k + 1) → ℕ := fun j ↦ a j.succ
  let q : Fin (k + 1) → ℕ := fun j ↦ (Finset.Iic j.castSucc).gcd a / (Finset.Iic j.succ).gcd a
  have hb : Monotone b := fun i j hij ↦ hmono (Fin.succ_le_succ_iff.mpr hij)
  have hq : ∀ j, 0 < q j := by
    intro j
    exact Nat.div_pos
      (Nat.le_of_dvd (gcd_Iic_pos (hpos 0) j.castSucc) (gcd_Iic_dvd_of_le a j.castSucc_le_succ))
      (gcd_Iic_pos (hpos 0) j.succ)
  have hineq := sum_mul_le_sum_init_add_prod_mul_last hb hq
  have hprod_le : ∏ j : Fin (k + 1), q j ≤ a 0 := by
    have htel := prod_gcd_div_mul_last (a := a) hpos
    have hgcd_pos : 0 < Finset.univ.gcd a := by
      rw [← gcd_Iic_last]
      exact gcd_Iic_pos (hpos 0) (Fin.last (k + 1))
    exact (Nat.le_mul_of_pos_right _ hgcd_pos).trans_eq htel
  have hsum_eq : ∑ j : Fin k, b j.castSucc = ∑ i : Fin k, a i.succ.castSucc :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp only [b]; rw [Fin.succ_castSucc]
  have hlast_eq : b (Fin.last k) = a (Fin.last (k + 1)) := rfl
  calc ∑ j : Fin (k + 1), a j.succ * ((Finset.Iic j.castSucc).gcd a / (Finset.Iic j.succ).gcd a)
      = ∑ j : Fin (k + 1), b j * q j := rfl
    _ ≤ (∑ j : Fin k, b j.castSucc) + (∏ j : Fin (k + 1), q j) * b (Fin.last k) := hineq
    _ = (∑ i : Fin k, a i.succ.castSucc) + (∏ j : Fin (k + 1), q j) * a (Fin.last (k + 1)) := by
      rw [hsum_eq, hlast_eq]
    _ ≤ (∑ i : Fin k, a i.succ.castSucc) + a 0 * a (Fin.last (k + 1)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hprod_le) _

/-- For any monotone tuple `a : Fin (k + 2) → ℕ` of positive natural numbers, Brauer's derived
Frobenius bound is at most `Nat.brauerFrobeniusBound a`. -/
theorem brauerDerivedBound_le_brauerFrobeniusBound {k : ℕ} {a : Fin (k + 2) → ℕ}
    (hpos : ∀ i, 0 < a i) (hmono : Monotone a) :
    brauerDerivedBound a ≤ brauerFrobeniusBound a :=
  Nat.sub_le_sub_right (brauerPosDerivedBound_le_brauerPosBound hpos hmono) _

/-- **Brauer's positive linear combination theorem**: if `a : Fin (k + 2) → ℕ` is a monotone tuple
of positive natural numbers with `Finset.univ.gcd a = 1`, then every `n > Nat.brauerPosBound a`
has a representation `∑ i : Fin (k + 2), a i * x i = n` in strictly positive natural numbers
`0 < x i`. -/
theorem exists_pos_linear_combination_of_gt_brauerPosBound {k : ℕ} {a : Fin (k + 2) → ℕ}
    (hpos : ∀ i, 0 < a i) (hmono : Monotone a) (hgcd : Finset.univ.gcd a = 1)
    {n : ℕ} (hn : brauerPosBound a < n) :
    ∃ x : Fin (k + 2) → ℕ, (∀ i, 0 < x i) ∧ ∑ i : Fin (k + 2), a i * x i = n :=
  exists_pos_linear_combination_of_gt_brauerPosDerivedBound hpos (hgcd.symm ▸ one_dvd n)
    (lt_of_le_of_lt (brauerPosDerivedBound_le_brauerPosBound hpos hmono) hn)

/-- **Brauer's Frobenius bound corollary**: if `a : Fin (k + 2) → ℕ` is a monotone tuple of
positive natural numbers with `Finset.univ.gcd a = 1`, then every `n > Nat.brauerFrobeniusBound a`
belongs to `AddSubmonoid.closure (Set.range a)`. -/
theorem mem_closure_range_of_gt_brauerFrobeniusBound {k : ℕ} {a : Fin (k + 2) → ℕ}
    (hpos : ∀ i, 0 < a i) (hmono : Monotone a) (hgcd : Finset.univ.gcd a = 1)
    {n : ℕ} (hn : brauerFrobeniusBound a < n) :
    n ∈ AddSubmonoid.closure (Set.range a) :=
  mem_closure_of_gt_brauerDerivedBound hpos (hgcd.symm ▸ one_dvd n)
    (lt_of_le_of_lt (brauerDerivedBound_le_brauerFrobeniusBound hpos hmono) hn)

/-! ### 2. Two- and three-generator evaluations and sharpness -/

/-- For a two-element tuple `![a₀, a₁] : Fin 2 → ℕ`, Brauer's positive bound reduces to the product
`a₀ * a₁`. -/
@[simp, grind =]
theorem brauerPosBound_fin_two (a₀ a₁ : ℕ) :
    brauerPosBound ![a₀, a₁] = a₀ * a₁ := by
  simp [brauerPosBound_def, Fin.last]

/-- **Sharpness of Brauer's positive bound for coprime pairs**: for any coprime `a, b : ℕ`, the
threshold `Nat.brauerPosBound ![a, b] = a * b` cannot be represented as a strictly positive integer
linear combination `a * x 0 + b * x 1` (`0 < x 0`, `0 < x 1`). -/
theorem not_exists_pos_linear_combination_brauerPosBound_pair {a b : ℕ}
    (hcop : Nat.Coprime a b) :
    ¬ ∃ x : Fin 2 → ℕ, (∀ i, 0 < x i) ∧
      ∑ i : Fin 2, ![a, b] i * x i = brauerPosBound ![a, b] := by
  rintro ⟨x, hx, hsum⟩
  rw [Fin.sum_univ_two, brauerPosBound_fin_two] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
  refine hcop.mul_add_mul_ne_mul (Nat.ne_of_gt (hx 0)) (Nat.ne_of_gt (hx 1)) ?_
  linarith

/-- Concrete three-generator evaluation: `Nat.brauerPosBound ![2, 3, 5] = 13`. -/
@[simp, grind =]
theorem brauerPosBound_witness_three : brauerPosBound ![2, 3, 5] = 13 := by
  simp [brauerPosBound_def, Fin.last]

/-- Non-vacuity witness on `![2, 3, 5]`: every `n > 13` is a strictly positive integer linear
combination of `2`, `3`, and `5`. -/
theorem exists_pos_linear_combination_two_three_five {n : ℕ} (hn : 13 < n) :
    ∃ x : Fin 3 → ℕ, (∀ i, 0 < x i) ∧ 2 * x 0 + 3 * x 1 + 5 * x 2 = n := by
  have hpos : ∀ i : Fin 3, 0 < (![2, 3, 5] : Fin 3 → ℕ) i := by decide
  have hmono : Monotone (![2, 3, 5] : Fin 3 → ℕ) := by decide
  have hgcd : Finset.univ.gcd (![2, 3, 5] : Fin 3 → ℕ) = 1 := by decide
  obtain ⟨x, hx, hsum⟩ := exists_pos_linear_combination_of_gt_brauerPosBound hpos hmono hgcd
    (brauerPosBound_witness_three.symm ▸ hn)
  refine ⟨x, hx, ?_⟩
  rw [Fin.sum_univ_three] at hsum
  simpa using hsum

/-- Three-generator sharpness witness on `![2, 4, 5]`: `Nat.brauerPosBound ![2, 4, 5] = 14` holds
for the strictly increasing coprime triple `![2, 4, 5]`, yet `14` admits no representation as a
strictly positive integer linear combination `2 * x 0 + 4 * x 1 + 5 * x 2`. -/
theorem not_exists_pos_linear_combination_two_four_five :
    brauerPosBound ![2, 4, 5] = 14 ∧
      ¬ ∃ x : Fin 3 → ℕ, (∀ i, 0 < x i) ∧
        ∑ i : Fin 3, ![2, 4, 5] i * x i = brauerPosBound ![2, 4, 5] := by
  have hb : brauerPosBound ![2, 4, 5] = 14 := by
    simp [brauerPosBound_def, Fin.last]
  refine ⟨hb, ?_⟩
  rw [hb]
  rintro ⟨x, hx, hsum⟩
  have hsum' : 2 * x 0 + 4 * x 1 + 5 * x 2 = 14 := by
    simpa [Fin.sum_univ_three] using hsum
  have hx0 := hx 0
  have hx1 := hx 1
  have hx2 := hx 2
  omega

end Nat

/-! ### 3. Finite-set (`Finset ℕ`) interface for Brauer's bounds -/

namespace Finset

/-- **Brauer's positive linear combination bound** for a finite set `S : Finset ℕ`: for `S` with at
least two elements `s₁ < s₂ < ⋯ < sₗ`, this equals `(s₂ + ⋯ + sₗ₋₁) + s₁ * sₗ` (and `0` when
`S = ∅`). -/
@[expose] def brauerPosBound (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then
    (∑ s ∈ (S.erase (S.min' h)).erase (S.max' h), s) + S.min' h * S.max' h
  else 0

/-- Definitional unfolding of `Finset.brauerPosBound`. -/
theorem brauerPosBound_def (S : Finset ℕ) :
    S.brauerPosBound =
      if h : S.Nonempty then
        (∑ s ∈ (S.erase (S.min' h)).erase (S.max' h), s) + S.min' h * S.max' h
      else 0 :=
  rfl

@[simp, grind =]
theorem brauerPosBound_empty : (∅ : Finset ℕ).brauerPosBound = 0 := by
  simp [brauerPosBound_def]

/-- When `2 ≤ S.card`, adding `S.min'` and `S.max'` to `S.brauerPosBound` yields `(∑ s ∈ S, s)` plus
`S.min' * S.max'`. -/
theorem brauerPosBound_add_min_add_max {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hne : S.Nonempty := Finset.card_pos.mp (by omega)) :
    S.brauerPosBound + S.min' hne + S.max' hne =
      (∑ s ∈ S, s) + S.min' hne * S.max' hne := by
  rw [brauerPosBound_def]
  simp only [hne, ↓reduceDIte]
  have hne_minmax : S.min' hne ≠ S.max' hne := by
    intro heq
    have hsub : S ⊆ {S.min' hne} := fun x hx ↦
      Finset.mem_singleton.mpr (le_antisymm (heq ▸ S.le_max' x hx) (S.min'_le x hx))
    have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  have hmax_mem : S.max' hne ∈ S.erase (S.min' hne) :=
    Finset.mem_erase.mpr ⟨hne_minmax.symm, S.max'_mem hne⟩
  have h1 := Finset.add_sum_erase (S.erase (S.min' hne)) id hmax_mem
  have h2 := Finset.add_sum_erase S id (S.min'_mem hne)
  simp only [id_eq] at h1 h2
  omega

private lemma sum_orderEmbOfFin {S : Finset ℕ} {k : ℕ} (hcard : S.card = k + 2) :
    ∑ i : Fin (k + 2), S.orderEmbOfFin hcard i = ∑ s ∈ S, s := by
  have h := Finset.sum_map (Finset.univ : Finset (Fin (k + 2)))
    (S.orderEmbOfFin hcard).toEmbedding id
  rw [Finset.map_orderEmbOfFin_univ S hcard] at h
  exact h.symm

private lemma gcd_orderEmbOfFin {S : Finset ℕ} {k : ℕ} (hcard : S.card = k + 2)
    (hgcd : S.gcd id = 1) :
    Finset.univ.gcd (fun i ↦ S.orderEmbOfFin hcard i) = 1 := by
  have hmap := Nat.finset_gcd_map Finset.univ (S.orderEmbOfFin hcard).toEmbedding id
  rw [Finset.map_orderEmbOfFin_univ S hcard] at hmap
  exact hmap.symm.trans hgcd

/-- Identification of `Finset.brauerPosBound S` with `Nat.brauerPosBound (S.orderEmbOfFin hcard)`
whenever `S.card = k + 2`. -/
theorem brauerPosBound_eq_orderEmbOfFin {S : Finset ℕ} {k : ℕ} (hcard : S.card = k + 2) :
    S.brauerPosBound = Nat.brauerPosBound (S.orderEmbOfFin hcard) := by
  have hcard2 : 2 ≤ S.card := by omega
  have hne : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Nat.succ_pos (k + 1))
  let e := S.orderEmbOfFin hcard
  have hmin : e 0 = S.min' hne := S.orderEmbOfFin_zero hcard (Nat.succ_pos (k + 1))
  have hlast : e (Fin.last (k + 1)) = S.max' hne :=
    S.orderEmbOfFin_last hcard (Nat.succ_pos (k + 1))
  have h1 := brauerPosBound_add_min_add_max hcard2 hne
  have h2 := Nat.brauerPosBound_add_first_add_last e
  rw [hmin, hlast, sum_orderEmbOfFin hcard] at h2
  change S.brauerPosBound = Nat.brauerPosBound e
  omega

/-- **Brauer's positive linear combination theorem for `Finset ℕ`**: if `S : Finset ℕ` has
`2 ≤ S.card`, `∀ s ∈ S, 0 < s`, and `S.gcd id = 1`, then every `n > S.brauerPosBound` can be
written as `∑ s ∈ S, s * x s = n` with `0 < x s` for all `s ∈ S`. -/
theorem exists_pos_linear_combination_of_gt_brauerPosBound {S : Finset ℕ}
    (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s) (hgcd : S.gcd id = 1)
    {n : ℕ} (hn : S.brauerPosBound < n) :
    ∃ x : ℕ → ℕ, (∀ s ∈ S, 0 < x s) ∧ ∑ s ∈ S, s * x s = n := by
  have hk : S.card = (S.card - 2) + 2 := by omega
  let e := S.orderEmbOfFin hk
  have himg : Finset.univ.map e.toEmbedding = S := Finset.map_orderEmbOfFin_univ S hk
  have he_pos : ∀ i : Fin ((S.card - 2) + 2), 0 < e i :=
    fun i ↦ hpos (e i) (S.orderEmbOfFin_mem hk i)
  have he_gcd : Finset.univ.gcd (fun i ↦ e i) = 1 := gcd_orderEmbOfFin hk hgcd
  rw [brauerPosBound_eq_orderEmbOfFin hk] at hn
  obtain ⟨y, hy_pos, hy_sum⟩ :=
    Nat.exists_pos_linear_combination_of_gt_brauerPosBound he_pos e.monotone he_gcd hn
  classical
  let x : ℕ → ℕ := fun s ↦
    if hs : ∃ i, e i = s then y (Classical.choose hs) else 1
  refine ⟨x, ?_, ?_⟩
  · intro s hs
    have hex : ∃ i, e i = s := by
      have hmem : s ∈ Finset.univ.map e.toEmbedding := himg.symm ▸ hs
      simpa using hmem
    simp only [x, hex, ↓reduceDIte]
    exact hy_pos (Classical.choose hex)
  · have hsum_map :=
      Finset.sum_map (Finset.univ : Finset (Fin ((S.card - 2) + 2))) e.toEmbedding
        (fun s ↦ s * x s)
    rw [himg] at hsum_map
    rw [hsum_map]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hy_sum
    have hex : ∃ j, e j = e i := ⟨i, rfl⟩
    have hchoose : Classical.choose hex = i := e.injective (Classical.choose_spec hex)
    change e i * x (e i) = e i * y i
    simp only [x, hex, ↓reduceDIte, hchoose]

/-- **Brauer's Frobenius bound** for a finite set `S : Finset ℕ`:
`S.brauerPosBound - ∑ s ∈ S, s`. -/
@[expose] def brauerFrobeniusBound (S : Finset ℕ) : ℕ :=
  S.brauerPosBound - ∑ s ∈ S, s

/-- Definitional unfolding of `Finset.brauerFrobeniusBound`. -/
theorem brauerFrobeniusBound_def (S : Finset ℕ) :
    S.brauerFrobeniusBound = S.brauerPosBound - ∑ s ∈ S, s :=
  rfl

/-- **Brauer's Frobenius bound corollary for `Finset ℕ`**: if `S : Finset ℕ` has `2 ≤ S.card`,
`∀ s ∈ S, 0 < s`, and `S.gcd id = 1`, then every `n > S.brauerFrobeniusBound` belongs to
`AddSubmonoid.closure (S : Set ℕ)`. -/
theorem mem_closure_of_gt_brauerFrobeniusBound {S : Finset ℕ}
    (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s) (hgcd : S.gcd id = 1)
    {n : ℕ} (hn : S.brauerFrobeniusBound < n) :
    n ∈ AddSubmonoid.closure (S : Set ℕ) := by
  have hk : S.card = (S.card - 2) + 2 := by omega
  let e := S.orderEmbOfFin hk
  have hfb : S.brauerFrobeniusBound = Nat.brauerFrobeniusBound e := by
    rw [brauerFrobeniusBound_def, Nat.brauerFrobeniusBound_def,
      brauerPosBound_eq_orderEmbOfFin hk, ← sum_orderEmbOfFin hk]
  have he_pos : ∀ i : Fin ((S.card - 2) + 2), 0 < e i :=
    fun i ↦ hpos (e i) (S.orderEmbOfFin_mem hk i)
  have he_gcd : Finset.univ.gcd (fun i ↦ e i) = 1 := gcd_orderEmbOfFin hk hgcd
  have hrange : Set.range (fun i ↦ e i) = (S : Set ℕ) :=
    Finset.range_orderEmbOfFin S hk
  rw [← hrange]
  exact Nat.mem_closure_range_of_gt_brauerFrobeniusBound he_pos e.monotone he_gcd (hfb ▸ hn)

end Finset
