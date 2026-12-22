module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import PaperLib.Combinatorics.SetFamily.Wilson

import Mathlib.Tactic.Positivity

/-!
# Weighted $t$-Intersecting Families and the $p$-Biased Measure

This module proves the Frankl–Tokushige $p$-biased $t$-intersection theorem on the canonical
$p$-biased product measure `BooleanFunction.pBiasedMeasure` together with cylinder marginalization,
non-uniform Ahlswede–Khachatrian balls, integer coding-theory corollaries, and exact equality and
sharpness witnesses:

1. **Finset coercion, cylinder marginalization, and non-uniform AK balls**:
   `BooleanFunction.pBiasedMeasure_coe` expresses `BooleanFunction.pBiasedMeasure p (ℱ : Set _)` as
   `∑ A ∈ ℱ, BooleanFunction.pBiasedWeight p A`; `BooleanFunction.pBiasedMeasure_inter_mem`
   marginalizes cylinder families `{A : Finset α | A ∩ X ∈ 𝒢}` onto a coordinate subset `X`; and
   `Finset.akNonUniformBall` defines `{A : Finset α | t + 1 ≤ #(A ∩ X)}` with exact measure
   evaluation `BooleanFunction.pBiasedMeasure_akNonUniformBall`.
2. **Frankl–Tokushige $p$-biased $t$-intersection theorem**:
   `BooleanFunction.pBiasedMeasure_le_pow_of_isTIntersecting` establishes
   `BooleanFunction.pBiasedMeasure p ℱ ≤ p ^ t` whenever `0 ≤ p`, `p * (t + 1) ≤ 1`, and
   `ℱ : Set (Finset α)` is `t`-intersecting, proved under standard Lean axioms via
   product-space blowup to `α ⊕ Fin m`, Wilson's exact $t$-intersecting EKR upper bound
   (`Finset.card_le_choose_sub_of_sized_isTIntersecting`), and passage to the limit `m → ∞`.
3. **Integer and coding-theory corollaries**:
   `Finset.sum_mul_pow_le_of_isTIntersecting` and `Finset.sum_sub_pow_le_of_isTIntersecting`,
   giving `∑ A ∈ ℱ, a ^ #A * (b - a) ^ (n - #A) ≤ a ^ t * b ^ (n - t)` for `(t + 1) * a ≤ b`
   and `∑ A ∈ ℱ, (q - 1) ^ (n - #A) ≤ q ^ (n - t)` for `t + 1 ≤ q`.
4. **Equality and sharpness witnesses**: exact attainment at `p = 1 / (t + 1)` by nontrivial
   `akNonUniformBall` families, strict exceedance
   `p ^ t < BooleanFunction.pBiasedMeasure p (akNonUniformBall X t)` whenever `1 < p * (t + 1)` and
   `p < 1`, and concrete `[Nontrivial]` witnesses on `Fin 3` (`t = 1, q = 2`) and `Fin 4`
   (`t = 2, q = 3`, `q = 2`, `q = 4`).

## Main declarations

- `BooleanFunction.pBiasedMeasure_coe`, `BooleanFunction.pBiasedMeasure_inter_mem`.
- `Finset.akNonUniformBall`, `Finset.akNonUniformBall_def`, `Finset.mem_akNonUniformBall`,
  `Finset.isTIntersecting_akNonUniformBall`, `Finset.inf_akNonUniformBall_eq_empty`,
  `Finset.isNontriviallyTIntersecting_akNonUniformBall`,
  `BooleanFunction.pBiasedMeasure_akNonUniformBall`.
- `BooleanFunction.pBiasedMeasure_le_pow_of_isTIntersecting`: Frankl–Tokushige `p`-biased
  `t`-intersection theorem.
- `Finset.sum_mul_pow_le_of_isTIntersecting`, `Finset.sum_sub_pow_le_of_isTIntersecting`: integer
  weighted and coding-theory corollaries.
- `BooleanFunction.pBiasedMeasure_akNonUniformBall_at_threshold`,
  `BooleanFunction.exists_isNontriviallyTIntersecting_pBiasedMeasure_eq_pow`,
  `BooleanFunction.pow_lt_pBiasedMeasure_akNonUniformBall`,
  `BooleanFunction.exists_isTIntersecting_pow_lt_pBiasedMeasure`,
  `Finset.exists_weighted_intersection_witness_fin_three`,
  `Finset.exists_weighted_intersection_witness_fin_four`: equality, strict exceedance, and
  concrete `[Nontrivial]` witnesses.

## References

* Xuan Wang, Tuvi Etzion, Denis Krotov, Minjia Shi, *Maximum Size $t$-Intersecting Families and
  Anticodes*, arXiv:2503.15116 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology
open Finset

/-! ### 1. Finset coercion, marginalization, and non-uniform AK balls -/

namespace BooleanFunction

private def binomProb (p : ℝ) (n k : ℕ) : ℝ := p ^ k * (1 - p) ^ (n - k)

private lemma sum_powerset_binomProb_eq_one {α : Type*} (U : Finset α) (p : ℝ) :
    ∑ A ∈ U.powerset, binomProb p #U #A = 1 := by
  rw [Finset.sum_powerset_apply_card]
  have hsum : ∑ k ∈ range (#U + 1), (#U).choose k • binomProb p #U k =
      ∑ k ∈ range (#U + 1), p ^ k * (1 - p) ^ (#U - k) * ((#U).choose k : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nsmul_eq_mul, binomProb]
    ring
  rw [hsum, ← add_pow, add_sub_cancel, one_pow]

/-- For any `ℱ : Finset (Finset α)`, `BooleanFunction.pBiasedMeasure p (ℱ : Set (Finset α))` equals
the finite sum `∑ A ∈ ℱ, BooleanFunction.pBiasedWeight p A`. -/
theorem pBiasedMeasure_coe {α : Type*} [Fintype α] (p : ℝ)
    (ℱ : Finset (Finset α)) :
    pBiasedMeasure p (ℱ : Set (Finset α)) = ∑ A ∈ ℱ, pBiasedWeight p A := by
  classical
  rw [pBiasedMeasure_def]
  simp only [mem_coe, Finset.sum_ite_mem, Finset.univ_inter]

/-- Marginalization of `BooleanFunction.pBiasedMeasure` onto a coordinate subset `X`: when every
member of `𝒢` lies in `X`, the cylinder event `{A : Finset α | A ∩ X ∈ 𝒢}` has `p`-biased measure
`∑ S ∈ 𝒢, p ^ #S * (1 - p) ^ (#X - #S)`. -/
theorem pBiasedMeasure_inter_mem {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ)
    {X : Finset α} {𝒢 : Finset (Finset α)} (h𝒢 : ∀ S ∈ 𝒢, S ⊆ X) :
    pBiasedMeasure p {A : Finset α | A ∩ X ∈ 𝒢} =
      ∑ S ∈ 𝒢, p ^ #S * (1 - p) ^ (#X - #S) := by
  have hcoe : ({A : Finset α | A ∩ X ∈ 𝒢} : Set (Finset α)) =
      ((Finset.univ.filter fun A : Finset α ↦ A ∩ X ∈ 𝒢) : Set (Finset α)) := by
    ext A; simp
  rw [hcoe, pBiasedMeasure_coe]
  have hsum :
      ∑ A ∈ Finset.univ.filter (fun A : Finset α ↦ A ∩ X ∈ 𝒢), pBiasedWeight p A =
        ∑ pSB ∈ 𝒢 ×ˢ (Finset.univ \ X).powerset,
          binomProb p (Fintype.card α) #(pSB.1 ∪ pSB.2) := by
    refine Finset.sum_bij (fun A _ ↦ (A ∩ X, A \ X)) ?_ ?_ ?_ ?_
    · intro A hA
      rw [mem_filter] at hA
      exact mem_product.mpr ⟨hA.2, mem_powerset.mpr fun x hx ↦
        mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩⟩
    · intro A₁ _ A₂ _ heq
      have h1 : A₁ ∩ X = A₂ ∩ X := congrArg Prod.fst heq
      have h2 : A₁ \ X = A₂ \ X := congrArg Prod.snd heq
      have hsplit (A : Finset α) : A ∩ X ∪ A \ X = A := by rw [union_comm, sdiff_union_inter]
      rw [← hsplit A₁, ← hsplit A₂, h1, h2]
    · rintro ⟨S, B⟩ hpSB
      obtain ⟨hS, hB⟩ := mem_product.mp hpSB
      have hSX := h𝒢 S hS
      have hBsub := mem_powerset.mp hB
      have hdisjBX : Disjoint B X := disjoint_sdiff_self_left.mono_left hBsub
      have hSB_inter : (S ∪ B) ∩ X = S := by
        rw [union_inter_distrib_right, inter_eq_left.mpr hSX,
          disjoint_iff_inter_eq_empty.mp hdisjBX, union_empty]
      have hSB_sdiff : (S ∪ B) \ X = B := by
        ext x
        simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨hx, hxX⟩ ↦ hx.elim (fun hxs ↦ False.elim (hxX (hSX hxs))) id,
          fun hxB ↦ ⟨Or.inr hxB, (mem_sdiff.mp (hBsub hxB)).2⟩⟩
      exact ⟨S ∪ B, mem_filter.mpr ⟨mem_univ _, by rw [hSB_inter]; exact hS⟩,
        Prod.ext hSB_inter hSB_sdiff⟩
    · intro A _
      rw [union_comm, sdiff_union_inter, pBiasedWeight_def, binomProb]
  rw [hsum, sum_product]
  have hfactor : ∀ S ∈ 𝒢,
      (∑ B ∈ (Finset.univ \ X).powerset, binomProb p (Fintype.card α) #(S ∪ B)) =
        p ^ #S * (1 - p) ^ (#X - #S) := fun S hS ↦ by
    have hSX := h𝒢 S hS
    have hSX_card : #S ≤ #X := card_le_card hSX
    have hX_card : #X ≤ Fintype.card α := X.card_le_univ
    have hUX_card : #(Finset.univ \ X) = Fintype.card α - #X := by
      rw [card_sdiff_of_subset (subset_univ X), card_univ]
    have hterm : ∀ B ∈ (Finset.univ \ X).powerset,
        binomProb p (Fintype.card α) #(S ∪ B) =
          (p ^ #S * (1 - p) ^ (#X - #S)) * binomProb p #(Finset.univ \ X) #B := fun B hB ↦ by
      have hBsub := mem_powerset.mp hB
      have hdisjSB : Disjoint S B := disjoint_sdiff_self_right.mono hSX hBsub
      have hB_card : #B ≤ #(Finset.univ \ X) := card_le_card hBsub
      rw [card_union_of_disjoint hdisjSB, binomProb, binomProb,
        pow_add, show Fintype.card α - (#S + #B) = (#X - #S) + (#(Finset.univ \ X) - #B) by
          omega,
        pow_add]
      ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_powerset_binomProb_eq_one, mul_one]
  exact sum_congr rfl hfactor

end BooleanFunction

namespace Finset

section AKNonUniformBall

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The non-uniform Ahlswede–Khachatrian ball `{A : Finset α | t + 1 ≤ #(A ∩ X)}`. -/
def akNonUniformBall (X : Finset α) (t : ℕ) : Finset (Finset α) :=
  Finset.univ.filter fun A : Finset α ↦ t + 1 ≤ #(A ∩ X)

/-- Definitional unfolding of `Finset.akNonUniformBall`. -/
theorem akNonUniformBall_def (X : Finset α) (t : ℕ) :
    akNonUniformBall X t = Finset.univ.filter fun A : Finset α ↦ t + 1 ≤ #(A ∩ X) := by rfl

/-- Membership characterization for `Finset.akNonUniformBall`. -/
@[simp, grind =] theorem mem_akNonUniformBall {X : Finset α} {t : ℕ} {A : Finset α} :
    A ∈ akNonUniformBall X t ↔ t + 1 ≤ #(A ∩ X) := by
  simp [akNonUniformBall_def]

/-- Whenever `#X ≤ t + 2`, `akNonUniformBall X t` is `t`-intersecting. -/
theorem isTIntersecting_akNonUniformBall {X : Finset α} {t : ℕ} (hX : #X ≤ t + 2) :
    (akNonUniformBall X t : Set (Finset α)).IsTIntersecting t := by
  intro A hA B hB
  have hAX := mem_akNonUniformBall.mp hA
  have hBX := mem_akNonUniformBall.mp hB
  have hunion : #((A ∩ X) ∪ (B ∩ X)) ≤ t + 2 :=
    (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hX
  have hsum := card_union_add_card_inter (A ∩ X) (B ∩ X)
  exact (show t ≤ #((A ∩ X) ∩ (B ∩ X)) by omega).trans
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left))

/-- When `#X = t + 2`, the common intersection `(akNonUniformBall X t).inf id` is empty. -/
theorem inf_akNonUniformBall_eq_empty {X : Finset α} {t : ℕ} (hX : #X = t + 2) :
    (akNonUniformBall X t).inf id = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  by_cases hzX : z ∈ X
  · have hmem : X.erase z ∈ akNonUniformBall X t := mem_akNonUniformBall.mpr (by
      rw [inter_eq_left.mpr (erase_subset z X), card_erase_of_mem hzX, hX]; omega)
    exact notMem_erase z X ((Finset.inf_le hmem : (akNonUniformBall X t).inf id ⊆ X.erase z) hz)
  · have hmem : X ∈ akNonUniformBall X t := mem_akNonUniformBall.mpr (by
      rw [inter_self, hX]; omega)
    exact hzX ((Finset.inf_le hmem : (akNonUniformBall X t).inf id ⊆ X) hz)

/-- For `1 ≤ t` and `#X = t + 2`, `akNonUniformBall X t` is nontrivially `t`-intersecting. -/
theorem isNontriviallyTIntersecting_akNonUniformBall {X : Finset α} {t : ℕ} (ht : 1 ≤ t)
    (hX : #X = t + 2) : (akNonUniformBall X t).IsNontriviallyTIntersecting t := by
  rw [isNontriviallyTIntersecting_iff, inf_akNonUniformBall_eq_empty hX, card_empty]
  exact ⟨isTIntersecting_akNonUniformBall hX.le, ht⟩

end AKNonUniformBall

end Finset

namespace BooleanFunction

/-- Exact evaluation of `BooleanFunction.pBiasedMeasure` on `Finset.akNonUniformBall X t` when
`#X = t + 2`. -/
theorem pBiasedMeasure_akNonUniformBall {α : Type*} [Fintype α] [DecidableEq α]
    {X : Finset α} {t : ℕ} (p : ℝ) (hX : #X = t + 2) :
    pBiasedMeasure p (Finset.akNonUniformBall X t : Set (Finset α)) =
      p ^ t * (p * ((t + 2 : ℝ) - (t + 1 : ℝ) * p)) := by
  let 𝒢 : Finset (Finset α) := X.powersetCard (t + 1) ∪ X.powersetCard (t + 2)
  have h𝒢 : ∀ S ∈ 𝒢, S ⊆ X := fun S hS ↦ by
    rcases mem_union.mp hS with h1 | h2
    · exact (mem_powersetCard.mp h1).1
    · exact (mem_powersetCard.mp h2).1
  have hfilt : (Finset.akNonUniformBall X t : Set (Finset α)) =
      {A : Finset α | A ∩ X ∈ 𝒢} := by
    ext A
    simp only [Finset.mem_coe, Finset.mem_akNonUniformBall, Set.mem_ofPred_eq, 𝒢, mem_union,
      mem_powersetCard, inter_subset_right, true_and]
    refine ⟨fun hge ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.ge) (fun h2 ↦ by omega)⟩
    have hle : #(A ∩ X) ≤ t + 2 := hX ▸ card_le_card inter_subset_right
    omega
  rw [hfilt, pBiasedMeasure_inter_mem p h𝒢]
  have hdisj : Disjoint (X.powersetCard (t + 1)) (X.powersetCard (t + 2)) :=
    Finset.disjoint_powersetCard_of_ne (by omega) X X
  rw [sum_union hdisj]
  have h1 : ∑ S ∈ X.powersetCard (t + 1), p ^ #S * (1 - p) ^ (#X - #S) =
      ((t + 2 : ℝ)) * (p ^ (t + 1) * (1 - p)) := by
    have hterm : ∀ S ∈ X.powersetCard (t + 1),
        p ^ #S * (1 - p) ^ (#X - #S) = p ^ (t + 1) * (1 - p) := fun S hS ↦ by
      rw [(mem_powersetCard.mp hS).2, hX, show t + 2 - (t + 1) = 1 by omega, pow_one]
    rw [sum_congr rfl hterm, sum_const, card_powersetCard, hX,
      ← Nat.choose_symm (Nat.le_succ (t + 1)), show t + 2 - (t + 1) = 1 by omega,
      Nat.choose_one_right, nsmul_eq_mul]
    push_cast; ring
  have h2 : ∑ S ∈ X.powersetCard (t + 2), p ^ #S * (1 - p) ^ (#X - #S) = p ^ (t + 2) := by
    rw [← hX, powersetCard_self, sum_singleton, hX, Nat.sub_self, pow_zero, mul_one]
  rw [h1, h2, show t + 2 = t + 1 + 1 by omega, pow_succ p (t + 1), pow_succ p t]
  ring

/-! ### 2. The Frankl–Tokushige `p`-biased `t`-intersection theorem -/

section FranklTokushige

private lemma descFactorial_eq_prod_range (x r : ℕ) :
    x.descFactorial r = ∏ j ∈ range r, (x - j) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.descFactorial_succ, prod_range_succ, ih, Nat.mul_comm]

private lemma prod_range_sub_div (x r N : ℕ) (hrx : r ≤ x) (hN : 0 < N) :
    ∏ j ∈ range r, (((x : ℝ) - (j : ℝ)) / (N : ℝ)) =
      (x.factorial : ℝ) / (((x - r).factorial : ℝ) * (N : ℝ) ^ r) := by
  have hprod : ∏ j ∈ range r, (((x : ℝ) - (j : ℝ)) / (N : ℝ)) =
      (x.descFactorial r : ℝ) / (N : ℝ) ^ r := by
    rw [prod_div_distrib, prod_const, card_range, descFactorial_eq_prod_range, Nat.cast_prod]
    congr 1
    refine prod_congr rfl fun j hj ↦ ?_
    have hjx : j ≤ x := (mem_range.mp hj).le.trans hrx
    rw [Nat.cast_sub hjx]
  have hfac : ((x - r).factorial : ℝ) * (x.descFactorial r : ℝ) = (x.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hrx
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hxr_ne : ((x - r).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hprod]
  field_simp
  rw [mul_comm (x.descFactorial r : ℝ), hfac]

private lemma choose_sub_div_choose_eq_prod {n m k a : ℕ} (hN_pos : 0 < n + m)
    (han : a ≤ n) (hak : a ≤ k) (hkm : k ≤ m) :
    (m.choose (k - a) : ℝ) / ((n + m).choose k : ℝ) =
      (∏ j ∈ range a, (((k : ℝ) - (j : ℝ)) / ((n + m : ℕ) : ℝ))) *
        (∏ j ∈ range (n - a), (((n + m : ℕ) : ℝ) - (k : ℝ) - (j : ℝ)) / ((n + m : ℕ) : ℝ)) /
        (∏ j ∈ range n, (((n + m : ℕ) : ℝ) - (j : ℝ)) / ((n + m : ℕ) : ℝ)) := by
  have hkN : k ≤ n + m := hkm.trans (Nat.le_add_left m n)
  have hna : n - a ≤ n + m - k := by omega
  have hnN : n ≤ n + m := Nat.le_add_right n m
  have h1 := prod_range_sub_div k a (n + m) hak hN_pos
  have h2 : ∏ j ∈ range (n - a),
      ((((n + m : ℕ) : ℝ) - (k : ℝ) - (j : ℝ)) / ((n + m : ℕ) : ℝ)) =
      ((n + m - k).factorial : ℝ) /
        (((n + m - k - (n - a)).factorial : ℝ) * ((n + m : ℕ) : ℝ) ^ (n - a)) := by
    have hcast : ∀ j : ℕ, ((n + m : ℕ) : ℝ) - (k : ℝ) - (j : ℝ) =
        (((n + m - k : ℕ) : ℝ) - (j : ℝ)) := fun j ↦ by
      rw [Nat.cast_sub hkN]
    simp_rw [hcast]
    exact prod_range_sub_div (n + m - k) (n - a) (n + m) hna hN_pos
  have h3 := prod_range_sub_div (n + m) n (n + m) hnN hN_pos
  rw [Johnson.choose_cast_eq_div (by omega : k - a ≤ m),
    Johnson.choose_cast_eq_div hkN, h1, h2, h3]
  have heq1 : n + m - k - (n - a) = m - (k - a) := by omega
  have heq2 : n + m - n = m := by omega
  have hpow : ((n + m : ℕ) : ℝ) ^ a * ((n + m : ℕ) : ℝ) ^ (n - a) =
      ((n + m : ℕ) : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' han]
  rw [heq1, heq2, ← hpow]
  have hN_ne : ((n + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hfac_ne : ∀ r : ℕ, (r.factorial : ℝ) ≠ 0 := fun r ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp [hN_ne, hfac_ne]

private lemma choose_sub_t_div_choose_eq_prod {N k t : ℕ} (hN_pos : 0 < N)
    (htk : t ≤ k) (hkN : k ≤ N) :
    ((N - t).choose (k - t) : ℝ) / (N.choose k : ℝ) =
      (∏ j ∈ range t, (((k : ℝ) - (j : ℝ)) / (N : ℝ))) /
        (∏ j ∈ range t, (((N : ℝ) - (j : ℝ)) / (N : ℝ))) := by
  have htN : t ≤ N := htk.trans hkN
  have h1 := prod_range_sub_div k t N htk hN_pos
  have h2 := prod_range_sub_div N t N htN hN_pos
  rw [Johnson.choose_cast_eq_div (by omega : k - t ≤ N - t),
    Johnson.choose_cast_eq_div hkN, h1, h2, show N - t - (k - t) = N - k by omega]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hfac_ne : ∀ r : ℕ, (r.factorial : ℝ) ≠ 0 := fun r ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp [hN_ne, hfac_ne]

private lemma card_blowup_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {m k : ℕ} (hnk : Fintype.card α ≤ k) :
    #(((Finset.univ : Finset (α ⊕ Fin m)).powersetCard k).filter fun S ↦
        S.preimage Sum.inl Sum.inl_injective.injOn ∈ ℱ) =
      ∑ A ∈ ℱ, m.choose (k - #A) := by
  let f : Finset (α ⊕ Fin m) → Finset α := fun S ↦ S.preimage Sum.inl Sum.inl_injective.injOn
  rw [Finset.card_eq_sum_card_fiberwise
    (s := ((Finset.univ : Finset (α ⊕ Fin m)).powersetCard k).filter fun S ↦ f S ∈ ℱ)
    (t := ℱ) (f := f) fun S hS ↦ (mem_filter.mp hS).2]
  refine sum_congr rfl fun A hA ↦ ?_
  have hAk : #A ≤ k := A.card_le_univ.trans hnk
  conv_rhs =>
    rw [← Fintype.card_fin m, ← card_univ (α := Fin m),
      ← card_powersetCard (k - #A) (Finset.univ : Finset (Fin m))]
  refine Finset.card_bij (fun S _ ↦ S.preimage Sum.inr Sum.inr_injective.injOn) ?_ ?_ ?_
  · intro S hS
    rw [mem_filter, mem_filter, mem_powersetCard_univ] at hS
    rcases hS with ⟨⟨hSk, hfS⟩, hSA⟩
    rw [mem_powersetCard_univ]
    have hsplit : S = (A.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((S.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [← hSA]
      ext z
      cases z <;> simp [f]
    have hdisj : Disjoint (A.map ⟨Sum.inl, Sum.inl_injective⟩)
        ((S.preimage Sum.inr Sum.inr_injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [disjoint_left]
      intro z hz1 hz2
      obtain ⟨a, _, rfl⟩ := mem_map.mp hz1
      obtain ⟨b, _, hb⟩ := mem_map.mp hz2
      cases hb
    have hcard := congrArg Finset.card hsplit
    rw [card_union_of_disjoint hdisj, card_map, card_map, hSk] at hcard
    omega
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := (mem_filter.mp hS₁).2
    have h2 := (mem_filter.mp hS₂).2
    ext z
    cases z with
    | inl a =>
      have := congrArg (a ∈ ·) (h1.trans h2.symm)
      simpa [f] using this
    | inr b =>
      have := congrArg (b ∈ ·) heq
      simpa using this
  · intro B hB
    rw [mem_powersetCard_univ] at hB
    let S := A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint (A.map ⟨Sum.inl, Sum.inl_injective⟩)
        (B.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [disjoint_left]
      intro z hz1 hz2
      obtain ⟨a, _, rfl⟩ := mem_map.mp hz1
      obtain ⟨b, _, hb⟩ := mem_map.mp hz2
      cases hb
    have hfS : f S = A := by ext a; simp [f, S]
    have hgS : S.preimage Sum.inr Sum.inr_injective.injOn = B := by ext b; simp [S]
    have hSk : #S = k := by
      rw [card_union_of_disjoint hdisj, card_map, card_map, hB]
      omega
    exact ⟨S, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard_univ.mpr hSk, hfS ▸ hA⟩, hfS⟩, hgS⟩

private lemma tendsto_const_div_add (n j : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ (j : ℝ) / ((n + m : ℕ) : ℝ)) Filter.atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)) ?_ ?_
  · exact Filter.Eventually.of_forall fun _ ↦ by positivity
  · refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hle : (m : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left m n
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg j) hm_pos hle

private lemma tendsto_floor_mul_div (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) :
    Filter.Tendsto
      (fun m : ℕ ↦ (Nat.floor (p * ((n + m : ℕ) : ℝ)) : ℝ) / ((n + m : ℕ) : ℝ))
      Filter.atTop (𝓝 p) := by
  have hlow : Filter.Tendsto (fun m : ℕ ↦ p - 1 / (m : ℝ)) Filter.atTop (𝓝 p) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hN_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n + m)
    have hlt := Nat.lt_floor_add_one (p * ((n + m : ℕ) : ℝ))
    have h1 : p - 1 / ((n + m : ℕ) : ℝ) <
        (Nat.floor (p * ((n + m : ℕ) : ℝ)) : ℝ) / ((n + m : ℕ) : ℝ) := by
      rw [lt_div_iff₀ hN_pos]
      calc (p - 1 / ((n + m : ℕ) : ℝ)) * ((n + m : ℕ) : ℝ)
          = p * ((n + m : ℕ) : ℝ) - 1 := by field_simp
        _ < (Nat.floor (p * ((n + m : ℕ) : ℝ)) : ℝ) := by linarith
    have h2 : 1 / ((n + m : ℕ) : ℝ) ≤ 1 / (m : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hm_pos (by exact_mod_cast Nat.le_add_left m n)
    linarith
  · refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hN_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n + m)
    exact (div_le_iff₀ hN_pos).mpr (Nat.floor_le (by positivity))

private lemma pBiasedMeasure_coe_le_pow_of_isTIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {t : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hpt : p * ((t + 1 : ℕ) : ℝ) ≤ 1) (hint : (ℱ : Set (Finset α)).IsTIntersecting t) :
    pBiasedMeasure p (ℱ : Set (Finset α)) ≤ p ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · have hp1 : p ≤ 1 := by simpa using hpt
    simpa using pBiasedMeasure_le_one ⟨hp0, hp1⟩ (ℱ : Set (Finset α))
  · rcases hp0.eq_or_lt with rfl | hp_pos
    · rw [zero_pow ht1.ne', pBiasedMeasure_coe]
      refine le_of_eq (sum_eq_zero fun A hA ↦ ?_)
      have hcard : 1 ≤ #A := by
        have hle : t ≤ #A := by simpa using hint hA hA
        omega
      rw [pBiasedWeight_def, zero_pow (Nat.ne_of_gt hcard), zero_mul]
    · set n := Fintype.card α
      let N : ℕ → ℕ := fun m ↦ n + m
      let k : ℕ → ℕ := fun m ↦ Nat.floor (p * (N m : ℝ))
      let 𝒢 : ∀ m : ℕ, Finset (Finset (α ⊕ Fin m)) := fun m ↦
        ((Finset.univ : Finset (α ⊕ Fin m)).powersetCard (k m)).filter fun S ↦
          S.preimage Sum.inl Sum.inl_injective.injOn ∈ ℱ
      have h𝒢_sz : ∀ m, (𝒢 m : Set (Finset (α ⊕ Fin m))).Sized (k m) := fun m S hS ↦
        mem_powersetCard_univ.mp (mem_filter.mp hS).1
      have h𝒢_int : ∀ m, (𝒢 m : Set (Finset (α ⊕ Fin m))).IsTIntersecting t := by
        intro m S₁ hS₁ S₂ hS₂
        have hA₁ : S₁.preimage Sum.inl Sum.inl_injective.injOn ∈ ℱ := (mem_filter.mp hS₁).2
        have hA₂ : S₂.preimage Sum.inl Sum.inl_injective.injOn ∈ ℱ := (mem_filter.mp hS₂).2
        have hsub : ((S₁.preimage Sum.inl Sum.inl_injective.injOn) ∩
            (S₂.preimage Sum.inl Sum.inl_injective.injOn)).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆
            S₁ ∩ S₂ := by
          intro z hz
          obtain ⟨a, ha, rfl⟩ := mem_map.mp hz
          obtain ⟨ha1, ha2⟩ := mem_inter.mp ha
          exact mem_inter.mpr ⟨(mem_preimage.mp ha1), (mem_preimage.mp ha2)⟩
        exact (hint hA₁ hA₂).trans ((card_map _).symm.trans_le (card_le_card hsub))
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge (((max n t : ℕ) : ℝ) / p)
      let M : ℕ := max n M₀
      have hk_bound : ∀ m ≥ M,
          n ≤ m ∧ n ≤ k m ∧ t ≤ k m ∧ k m ≤ m ∧ k m ≤ N m ∧
            (t + 1) * (k m - t + 1) ≤ N m := by
        intro m hm
        have hnm : n ≤ m := (le_max_left n M₀).trans hm
        have hM₀m : M₀ ≤ m := (le_max_right n M₀).trans hm
        have hmax_le : ((max n t : ℕ) : ℝ) ≤ p * (N m : ℝ) := by
          have h1 : ((max n t : ℕ) : ℝ) ≤ p * (M₀ : ℝ) := (div_le_iff₀' hp_pos).mp hM₀
          have h2 : (M₀ : ℝ) ≤ (N m : ℝ) := by exact_mod_cast hM₀m.trans (Nat.le_add_left m n)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hp0)
        have hmax_k : max n t ≤ k m := Nat.le_floor hmax_le
        have hnk : n ≤ k m := (le_max_left n t).trans hmax_k
        have htk : t ≤ k m := (le_max_right n t).trans hmax_k
        have hmuk : (t + 1) * k m ≤ N m := by
          have hfloor : (k m : ℝ) ≤ p * (N m : ℝ) := Nat.floor_le (by positivity)
          have hreal : (((t + 1) * k m : ℕ) : ℝ) ≤ (N m : ℝ) := by
            push_cast
            calc ((t : ℝ) + 1) * (k m : ℝ)
                ≤ ((t : ℝ) + 1) * (p * (N m : ℝ)) :=
                  mul_le_mul_of_nonneg_left hfloor (by positivity)
              _ = (p * ((t + 1 : ℕ) : ℝ)) * (N m : ℝ) := by push_cast; ring
              _ ≤ 1 * (N m : ℝ) := mul_le_mul_of_nonneg_right hpt (by positivity)
              _ = (N m : ℝ) := one_mul _
          exact_mod_cast hreal
        have h2k : 2 * k m ≤ N m :=
          (Nat.mul_le_mul_right (k m) (by omega : 2 ≤ t + 1)).trans hmuk
        have hkm : k m ≤ m := by dsimp [N] at h2k; omega
        have hkN : k m ≤ N m := hkm.trans (Nat.le_add_left m n)
        have hthr : (t + 1) * (k m - t + 1) ≤ N m :=
          (Nat.mul_le_mul_left (t + 1) (by omega : k m - t + 1 ≤ k m)).trans hmuk
        exact ⟨hnm, hnk, htk, hkm, hkN, hthr⟩
      have hevent_le : ∀ᶠ m in Filter.atTop,
          (#(𝒢 m) : ℝ) / ((N m).choose (k m) : ℝ) ≤
            ((N m - t).choose (k m - t) : ℝ) / ((N m).choose (k m) : ℝ) := by
        refine Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
        obtain ⟨_, _, htk, _, hkN, hthr⟩ := hk_bound m hm
        have hwilson : #(𝒢 m) ≤ (N m - t).choose (k m - t) := by
          have hw := card_le_choose_sub_of_sized_isTIntersecting htk
            (by simpa [N, Fintype.card_sum, Fintype.card_fin] using hthr)
            (h𝒢_sz m) (h𝒢_int m)
          simpa [N, Fintype.card_sum, Fintype.card_fin] using hw
        have hden : (0 : ℝ) < ((N m).choose (k m) : ℝ) := by
          exact_mod_cast Nat.choose_pos hkN
        exact div_le_div_of_nonneg_right (by exact_mod_cast hwilson) hden.le
      have hlim_kN : Filter.Tendsto (fun m : ℕ ↦ (k m : ℝ) / (N m : ℝ)) Filter.atTop (𝓝 p) :=
        tendsto_floor_mul_div n hp0
      have hlim_ratio_k : ∀ j : ℕ,
          Filter.Tendsto (fun m : ℕ ↦ ((k m : ℝ) - (j : ℝ)) / (N m : ℝ)) Filter.atTop (𝓝 p) := by
        intro j
        have hsub : Filter.Tendsto (fun m : ℕ ↦ (k m : ℝ) / (N m : ℝ) - (j : ℝ) / (N m : ℝ))
            Filter.atTop (𝓝 (p - 0)) := hlim_kN.sub (tendsto_const_div_add n j)
        rw [sub_zero] at hsub
        refine hsub.congr fun m ↦ ?_
        ring
      have hlim_ratio_N : ∀ j : ℕ,
          Filter.Tendsto (fun m : ℕ ↦ ((N m : ℝ) - (j : ℝ)) / (N m : ℝ)) Filter.atTop (𝓝 1) := by
        intro j
        have hsub : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) - (j : ℝ) / (N m : ℝ))
            Filter.atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub (tendsto_const_div_add n j)
        rw [sub_zero] at hsub
        refine hsub.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
        have hN_ne : (N m : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [N]; omega : N m ≠ 0)
        field_simp
      have hlim_ratio_Nk : ∀ j : ℕ,
          Filter.Tendsto (fun m : ℕ ↦ ((N m : ℝ) - (k m : ℝ) - (j : ℝ)) / (N m : ℝ))
            Filter.atTop (𝓝 (1 - p)) := by
        intro j
        have hsub : Filter.Tendsto
            (fun m : ℕ ↦ (1 : ℝ) - (k m : ℝ) / (N m : ℝ) - (j : ℝ) / (N m : ℝ))
            Filter.atTop (𝓝 (1 - p - 0)) :=
          (tendsto_const_nhds.sub hlim_kN).sub (tendsto_const_div_add n j)
        rw [sub_zero] at hsub
        refine hsub.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
        have hN_ne : (N m : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [N]; omega : N m ≠ 0)
        field_simp
      have hlim_lhs : Filter.Tendsto
          (fun m : ℕ ↦ (#(𝒢 m) : ℝ) / ((N m).choose (k m) : ℝ))
          Filter.atTop (𝓝 (pBiasedMeasure p (ℱ : Set (Finset α)))) := by
        have hterm : ∀ A ∈ ℱ, Filter.Tendsto
            (fun m : ℕ ↦ (m.choose (k m - #A) : ℝ) / ((N m).choose (k m) : ℝ))
            Filter.atTop (𝓝 (pBiasedWeight p A)) := by
          intro A _
          have ha_n : #A ≤ n := A.card_le_univ
          have hp1 : Filter.Tendsto
              (fun m : ℕ ↦ ∏ j ∈ range #A, (((k m : ℝ) - (j : ℝ)) / (N m : ℝ)))
              Filter.atTop (𝓝 (p ^ #A)) := by
            simpa [prod_const, card_range] using
              tendsto_finsetProd (range #A) fun j _ ↦ hlim_ratio_k j
          have hp2 : Filter.Tendsto
              (fun m : ℕ ↦ ∏ j ∈ range (n - #A),
                (((N m : ℝ) - (k m : ℝ) - (j : ℝ)) / (N m : ℝ)))
              Filter.atTop (𝓝 ((1 - p) ^ (n - #A))) := by
            simpa [prod_const, card_range] using
              tendsto_finsetProd (range (n - #A)) fun j _ ↦ hlim_ratio_Nk j
          have hp3 : Filter.Tendsto
              (fun m : ℕ ↦ ∏ j ∈ range n, (((N m : ℝ) - (j : ℝ)) / (N m : ℝ)))
              Filter.atTop (𝓝 (1 : ℝ)) := by
            simpa [prod_const, card_range] using
              tendsto_finsetProd (range n) fun j _ ↦ hlim_ratio_N j
          have hlim_prod : Filter.Tendsto
              (fun m : ℕ ↦
                (∏ j ∈ range #A, (((k m : ℝ) - (j : ℝ)) / (N m : ℝ))) *
                (∏ j ∈ range (n - #A), (((N m : ℝ) - (k m : ℝ) - (j : ℝ)) / (N m : ℝ))) /
                (∏ j ∈ range n, (((N m : ℝ) - (j : ℝ)) / (N m : ℝ))))
              Filter.atTop (𝓝 (p ^ #A * (1 - p) ^ (n - #A) / 1)) :=
            (hp1.mul hp2).div hp3 one_ne_zero
          rw [div_one, ← pBiasedWeight_def] at hlim_prod
          refine hlim_prod.congr' (Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
          obtain ⟨_, hnk, _, hkm, _, _⟩ := hk_bound m hm
          have hN_pos : 0 < N m := by dsimp [N]; omega
          exact (choose_sub_div_choose_eq_prod hN_pos ha_n (ha_n.trans hnk) hkm).symm
        have hsum_lim : Filter.Tendsto
            (fun m : ℕ ↦ ∑ A ∈ ℱ, (m.choose (k m - #A) : ℝ) / ((N m).choose (k m) : ℝ))
            Filter.atTop (𝓝 (pBiasedMeasure p (ℱ : Set (Finset α)))) := by
          rw [pBiasedMeasure_coe]
          exact tendsto_finsetSum ℱ hterm
        refine hsum_lim.congr' (Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
        obtain ⟨_, hnk, _, _, _, _⟩ := hk_bound m hm
        dsimp only [𝒢]
        rw [card_blowup_eq_sum hnk, Nat.cast_sum, sum_div]
      have hlim_rhs : Filter.Tendsto
          (fun m : ℕ ↦ ((N m - t).choose (k m - t) : ℝ) / ((N m).choose (k m) : ℝ))
          Filter.atTop (𝓝 (p ^ t)) := by
        have hp1 : Filter.Tendsto
            (fun m : ℕ ↦ ∏ j ∈ range t, (((k m : ℝ) - (j : ℝ)) / (N m : ℝ)))
            Filter.atTop (𝓝 (p ^ t)) := by
          simpa [prod_const, card_range] using
            tendsto_finsetProd (range t) fun j _ ↦ hlim_ratio_k j
        have hp2 : Filter.Tendsto
            (fun m : ℕ ↦ ∏ j ∈ range t, (((N m : ℝ) - (j : ℝ)) / (N m : ℝ)))
            Filter.atTop (𝓝 (1 : ℝ)) := by
          simpa [prod_const, card_range] using
            tendsto_finsetProd (range t) fun j _ ↦ hlim_ratio_N j
        have hlim_div := hp1.div hp2 one_ne_zero
        rw [div_one] at hlim_div
        refine hlim_div.congr' (Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
        obtain ⟨_, _, htk, _, hkN, _⟩ := hk_bound m hm
        exact (choose_sub_t_div_choose_eq_prod (by dsimp [N]; omega : 0 < N m) htk hkN).symm
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hevent_le

/-- **Frankl–Tokushige `p`-Biased `t`-Intersection Theorem**: if `0 ≤ p`, `p * (t + 1) ≤ 1`,
and `ℱ : Set (Finset α)` is `t`-intersecting, then `BooleanFunction.pBiasedMeasure p ℱ ≤ p ^ t`. -/
theorem pBiasedMeasure_le_pow_of_isTIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Set (Finset α)} {t : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hpt : p * ((t + 1 : ℕ) : ℝ) ≤ 1) (hint : ℱ.IsTIntersecting t) :
    pBiasedMeasure p ℱ ≤ p ^ t := by
  classical
  let ℱ₀ : Finset (Finset α) := Finset.univ.filter (· ∈ ℱ)
  have hcoe : (ℱ₀ : Set (Finset α)) = ℱ := by ext A; simp [ℱ₀]
  rw [← hcoe]
  exact pBiasedMeasure_coe_le_pow_of_isTIntersecting hp0 hpt (by simpa [hcoe] using hint)

end FranklTokushige

end BooleanFunction

namespace Finset

/-! ### 3. Integer and coding-theory corollaries -/

section IntegerCoding

/-- **Weighted Integer `t`-Intersection Inequality**: for `1 ≤ b` and `(t + 1) * a ≤ b`,
every `t`-intersecting family `ℱ : Finset (Finset α)` satisfies
`∑ A ∈ ℱ, a ^ #A * (b - a) ^ (Fintype.card α - #A) ≤ a ^ t * b ^ (Fintype.card α - t)`. -/
theorem sum_mul_pow_le_of_isTIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {t a b : ℕ} (hb : 1 ≤ b) (hab : (t + 1) * a ≤ b)
    (hint : (ℱ : Set (Finset α)).IsTIntersecting t) :
    ∑ A ∈ ℱ, a ^ #A * (b - a) ^ (Fintype.card α - #A) ≤
      a ^ t * b ^ (Fintype.card α - t) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp
  · set n := Fintype.card α
    have htn : t ≤ n :=
      (by simpa using hint hA₀ hA₀ : t ≤ #A₀).trans A₀.card_le_univ
    have hab_le : a ≤ b := (Nat.le_mul_of_pos_left a (Nat.succ_pos t)).trans hab
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hpt : ((a : ℝ) / (b : ℝ)) * ((t + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hb_pos]
      exact_mod_cast (by simpa [Nat.mul_comm] using hab : a * (t + 1) ≤ b)
    have hft := BooleanFunction.pBiasedMeasure_le_pow_of_isTIntersecting
      (ℱ := (ℱ : Set (Finset α))) (t := t) (p := (a : ℝ) / (b : ℝ)) (by positivity) hpt hint
    have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
    have hmul := mul_le_mul_of_nonneg_right hft hbn_pos.le
    have hrhs : ((a : ℝ) / (b : ℝ)) ^ t * (b : ℝ) ^ n =
        ((a ^ t * b ^ (n - t) : ℕ) : ℝ) := by
      have hpow : (b : ℝ) ^ n = (b : ℝ) ^ t * (b : ℝ) ^ (n - t) := by
        rw [← pow_add, Nat.add_sub_cancel' htn]
      rw [div_pow, hpow, div_mul_eq_mul_div, mul_comm ((a : ℝ) ^ t), mul_assoc,
        mul_div_cancel_left₀ _ (pow_ne_zero t hb_pos.ne')]
      push_cast; ring
    have hlhs : BooleanFunction.pBiasedMeasure ((a : ℝ) / (b : ℝ)) (ℱ : Set (Finset α)) *
          (b : ℝ) ^ n =
        ((∑ A ∈ ℱ, a ^ #A * (b - a) ^ (n - #A) : ℕ) : ℝ) := by
      rw [BooleanFunction.pBiasedMeasure_coe, sum_mul, Nat.cast_sum]
      refine sum_congr rfl fun A _ ↦ ?_
      have hAn : #A ≤ n := A.card_le_univ
      have hpow : (b : ℝ) ^ n = (b : ℝ) ^ #A * (b : ℝ) ^ (n - #A) := by
        rw [← pow_add, Nat.add_sub_cancel' hAn]
      rw [BooleanFunction.pBiasedWeight_def, hpow, div_pow, one_sub_div hb_pos.ne', div_pow,
        show ((b : ℝ) - (a : ℝ)) = ((b - a : ℕ) : ℝ) by rw [Nat.cast_sub hab_le]]
      have hbA_ne : (b : ℝ) ^ #A ≠ 0 := pow_ne_zero _ hb_pos.ne'
      have hbnA_ne : (b : ℝ) ^ (n - #A) ≠ 0 := pow_ne_zero _ hb_pos.ne'
      dsimp only [n]
      push_cast
      field_simp [hbA_ne, hbnA_ne]
    rw [hlhs, hrhs] at hmul
    exact_mod_cast hmul

/-- **Coding-Theory `t`-Intersection Bound**: for `t + 1 ≤ q`, every `t`-intersecting family
`ℱ : Finset (Finset α)` satisfies
`∑ A ∈ ℱ, (q - 1) ^ (Fintype.card α - #A) ≤ q ^ (Fintype.card α - t)`. -/
theorem sum_sub_pow_le_of_isTIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {t q : ℕ} (hq : t + 1 ≤ q)
    (hint : (ℱ : Set (Finset α)).IsTIntersecting t) :
    ∑ A ∈ ℱ, (q - 1) ^ (Fintype.card α - #A) ≤ q ^ (Fintype.card α - t) := by
  simpa using sum_mul_pow_le_of_isTIntersecting (a := 1) (b := q)
    (by omega) (by omega) hint

end IntegerCoding

end Finset

/-! ### 4. Equality, strict exceedance, and `[Nontrivial]` witnesses -/

namespace BooleanFunction

/-- At the critical threshold `p = 1 / (t + 1)`, `Finset.akNonUniformBall X t` (`#X = t + 2`)
attains exact equality `p ^ t` in the Frankl–Tokushige bound. -/
theorem pBiasedMeasure_akNonUniformBall_at_threshold {α : Type*} [Fintype α] [DecidableEq α]
    {X : Finset α} {t : ℕ} (hX : #X = t + 2) :
    pBiasedMeasure (1 / ((t + 1 : ℕ) : ℝ)) (Finset.akNonUniformBall X t : Set (Finset α)) =
      (1 / ((t + 1 : ℕ) : ℝ)) ^ t := by
  rw [pBiasedMeasure_akNonUniformBall _ hX]
  have ht1_ne : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
  field_simp [ht1_ne]
  push_cast; ring

/-- Whenever `1 ≤ t` and `t + 2 ≤ Fintype.card α`, there exists a nontrivially `t`-intersecting
family attaining exact equality `(1 / (t + 1)) ^ t` at `p = 1 / (t + 1)`. -/
theorem exists_isNontriviallyTIntersecting_pBiasedMeasure_eq_pow {α : Type*} [Fintype α]
    [DecidableEq α] {t : ℕ} (ht : 1 ≤ t) (hn : t + 2 ≤ Fintype.card α) :
    ∃ ℱ : Finset (Finset α), ℱ.IsNontriviallyTIntersecting t ∧
      pBiasedMeasure (1 / ((t + 1 : ℕ) : ℝ)) (ℱ : Set (Finset α)) =
        (1 / ((t + 1 : ℕ) : ℝ)) ^ t := by
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset α)) (by simpa using hn)
  exact ⟨Finset.akNonUniformBall X t, Finset.isNontriviallyTIntersecting_akNonUniformBall ht hX,
    pBiasedMeasure_akNonUniformBall_at_threshold hX⟩

/-- Above the critical threshold (`1 < p * (t + 1)` and `p < 1`), `Finset.akNonUniformBall X t`
(`#X = t + 2`) strictly exceeds `p ^ t`. -/
theorem pow_lt_pBiasedMeasure_akNonUniformBall {α : Type*} [Fintype α] [DecidableEq α]
    {X : Finset α} {t : ℕ} {p : ℝ} (hX : #X = t + 2)
    (hpt : 1 < p * ((t + 1 : ℕ) : ℝ)) (hp1 : p < 1) :
    p ^ t < pBiasedMeasure p (Finset.akNonUniformBall X t : Set (Finset α)) := by
  rw [pBiasedMeasure_akNonUniformBall p hX]
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hp_pos : 0 < p := by nlinarith
  have hpow_pos : 0 < p ^ t := pow_pos hp_pos t
  have hfac : 1 < p * ((t + 2 : ℝ) - (t + 1 : ℝ) * p) := by
    have hdiff : p * ((t + 2 : ℝ) - (t + 1 : ℝ) * p) - 1 =
        (1 - p) * (p * ((t + 1 : ℕ) : ℝ) - 1) := by
      push_cast; ring
    have hpos : 0 < (1 - p) * (p * ((t + 1 : ℕ) : ℝ) - 1) :=
      mul_pos (sub_pos.mpr hp1) (sub_pos.mpr hpt)
    linarith
  exact lt_mul_of_one_lt_right hpow_pos hfac

/-- Sharpness of `p * (t + 1) ≤ 1`: whenever `t + 2 ≤ Fintype.card α`, `1 < p * (t + 1)`, and
`p < 1`, there exists a `t`-intersecting family with `p ^ t < BooleanFunction.pBiasedMeasure p ℱ`.
-/
theorem exists_isTIntersecting_pow_lt_pBiasedMeasure {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} (hn : t + 2 ≤ Fintype.card α) {p : ℝ} (hpt : 1 < p * ((t + 1 : ℕ) : ℝ))
    (hp1 : p < 1) :
    ∃ ℱ : Finset (Finset α), (ℱ : Set (Finset α)).IsTIntersecting t ∧
      p ^ t < pBiasedMeasure p (ℱ : Set (Finset α)) := by
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset α)) (by simpa using hn)
  exact ⟨Finset.akNonUniformBall X t, Finset.isTIntersecting_akNonUniformBall hX.le,
    pow_lt_pBiasedMeasure_akNonUniformBall hX hpt hp1⟩

end BooleanFunction

namespace Finset

/-- Concrete `[Nontrivial]` witnesses on `Fin 3` (`t = 1, q = 2`): the majority family
`akNonUniformBall univ 1` is nontrivially `1`-intersecting, attains equality at `p = 1 / 2` and
in the `q = 2` coding bound, and strictly exceeds `p ^ 1` at `p = 2 / 3`. -/
theorem exists_weighted_intersection_witness_fin_three :
    let ℱ := akNonUniformBall (Finset.univ : Finset (Fin 3)) 1
    Nontrivial (Fin 3) ∧
      ℱ.IsNontriviallyTIntersecting 1 ∧
      BooleanFunction.pBiasedMeasure (1 / 2) (ℱ : Set (Finset (Fin 3))) = (1 / 2 : ℝ) ^ 1 ∧
      ∑ A ∈ ℱ, (2 - 1) ^ (Fintype.card (Fin 3) - #A) =
        2 ^ (Fintype.card (Fin 3) - 1) ∧
      (2 / 3 : ℝ) ^ 1 < BooleanFunction.pBiasedMeasure (2 / 3) (ℱ : Set (Finset (Fin 3))) := by
  dsimp only
  have hX : #(Finset.univ : Finset (Fin 3)) = 1 + 2 := by decide
  refine ⟨inferInstance, isNontriviallyTIntersecting_akNonUniformBall le_rfl hX, ?_,
    by decide, ?_⟩
  · simpa using BooleanFunction.pBiasedMeasure_akNonUniformBall_at_threshold (α := Fin 3) hX
  · exact BooleanFunction.pow_lt_pBiasedMeasure_akNonUniformBall hX (by norm_num) (by norm_num)

/-- Concrete `[Nontrivial]` witnesses on `Fin 4` (`t = 2`, `q = 2, 3, 4`): `akNonUniformBall univ 2`
is nontrivially `2`-intersecting, attains equality at `q = 3` (`p = 1 / 3`), strictly exceeds the
bound at `q = 2` (`p = 1 / 2`), and lies strictly below the trivial `2`-star at `q = 4`
(`p = 1 / 4`). -/
theorem exists_weighted_intersection_witness_fin_four :
    let ℱ := akNonUniformBall (Finset.univ : Finset (Fin 4)) 2
    let 𝒮 := Finset.univ.filter fun A : Finset (Fin 4) ↦ ({0, 1} : Finset (Fin 4)) ⊆ A
    Nontrivial (Fin 4) ∧
      ℱ.IsNontriviallyTIntersecting 2 ∧
      BooleanFunction.pBiasedMeasure (1 / 3) (ℱ : Set (Finset (Fin 4))) = (1 / 3 : ℝ) ^ 2 ∧
      ∑ A ∈ ℱ, (3 - 1) ^ (Fintype.card (Fin 4) - #A) =
        3 ^ (Fintype.card (Fin 4) - 2) ∧
      (1 / 2 : ℝ) ^ 2 < BooleanFunction.pBiasedMeasure (1 / 2) (ℱ : Set (Finset (Fin 4))) ∧
      2 ^ (Fintype.card (Fin 4) - 2) <
        ∑ A ∈ ℱ, (2 - 1) ^ (Fintype.card (Fin 4) - #A) ∧
      BooleanFunction.pBiasedMeasure (1 / 4) (ℱ : Set (Finset (Fin 4))) < (1 / 4 : ℝ) ^ 2 ∧
      ∑ A ∈ ℱ, (4 - 1) ^ (Fintype.card (Fin 4) - #A) <
        4 ^ (Fintype.card (Fin 4) - 2) ∧
      (𝒮 : Set (Finset (Fin 4))).IsTriviallyTIntersecting 2 ∧
      BooleanFunction.pBiasedMeasure (1 / 4) (𝒮 : Set (Finset (Fin 4))) = (1 / 4 : ℝ) ^ 2 ∧
      ∑ A ∈ 𝒮, (4 - 1) ^ (Fintype.card (Fin 4) - #A) =
        4 ^ (Fintype.card (Fin 4) - 2) := by
  dsimp only
  have hX : #(Finset.univ : Finset (Fin 4)) = 2 + 2 := by decide
  have hS : (((Finset.univ.filter fun A : Finset (Fin 4) ↦ ({0, 1} : Finset (Fin 4)) ⊆ A) :
      Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) =
      BooleanFunction.principalUpper ({0, 1} : Finset (Fin 4)) := by
    ext A; simp
  refine ⟨inferInstance, isNontriviallyTIntersecting_akNonUniformBall (by omega) hX, ?_,
    by decide, ?_, by decide, ?_, by decide, ?_, ?_, by decide⟩
  · simpa using BooleanFunction.pBiasedMeasure_akNonUniformBall_at_threshold (α := Fin 4) hX
  · exact BooleanFunction.pow_lt_pBiasedMeasure_akNonUniformBall hX (by norm_num) (by norm_num)
  · rw [BooleanFunction.pBiasedMeasure_akNonUniformBall _ hX]; norm_num
  · exact ⟨{0, 1}, by decide, fun F hF ↦ (mem_filter.mp hF).2⟩
  · rw [hS, BooleanFunction.pBiasedMeasure_principalUpper]; norm_num

end Finset

end
