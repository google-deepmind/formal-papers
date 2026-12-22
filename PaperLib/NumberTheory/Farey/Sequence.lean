module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Totient
public import TauCeti.Data.Rat.BoundedDen

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Classical Farey Sequences, Totient Cardinality, Quadratic Bounds, and Endpoints

This module develops the foundational arithmetic and order structure of the classical Farey
sequence $\mathcal{F}(Q)$ of order $Q \in \mathbb{N}$ on $[0, 1]$ and its half-open counterpart
$\mathcal{F}_{[0, 1)}(Q)$ on $[0, 1)$ directly on canonical `ℚ` and `ℕ` carriers:

- **Half-open and closed Farey finite sets**: `Rat.fareyHalfOpenFinset` and `Rat.fareyFinset`
  with exact lowest-terms membership characterizations (`Rat.mem_fareyHalfOpenFinset`,
  `Rat.mem_fareyFinset`), monotonicity in $Q$, boundary handling at $Q = 0$, and concrete
  membership and non-membership witnesses;
- **Euler totient cardinality formulas**: `Rat.fareyCard`, `Rat.card_fareyHalfOpenFinset`
  ($\#\mathcal{F}_{[0, 1)}(Q) = \sum_{q=1}^Q \varphi(q)$), and `Rat.card_fareyFinset`
  ($\#\mathcal{F}(Q) = 1 + \sum_{q=1}^Q \varphi(q)$ for $Q \ge 1$);
- **Coprime lattice-rectangle and summatory totient bounds**:
  `Nat.mul_le_two_mul_card_coprime_Icc_product`, `Nat.sq_le_four_mul_sum_totient`,
  `Nat.quarter_mul_sq_le_sum_totient`, `Nat.sum_totient_le_sq`, and `Nat.sum_totient_le_sq_real`
  establishing $\frac{1}{4} Q^2 \le \sum_{q=1}^Q \varphi(q) \le Q^2$;
- **Sorted Farey enumeration and endpoints**: `Rat.fareyList`, `Rat.fareyElem` (extended by $0$
  out of range), strict monotonicity (`Rat.sortedLT_fareyList`, `Rat.strictMonoOn_fareyElem`), and
  initial, second, and terminal terms ($0$, $1 / Q$, and $1$ for $Q \ge 1$);
- **Bounded-denominator bridge, reflection symmetry, and denominator fibers**:
  `Rat.coe_fareyFinset_eq_setOf_boundedDen`, `Rat.fareyFinset_eq_boundedDen_toFinset`,
  `Rat.one_sub_mem_fareyFinset_iff`, `Rat.fareyReflectEquiv`, `Rat.two_mul_sum_fareyFinset`,
  `Rat.sum_fareyFinset`, `Rat.fareyFinset_one`, `Rat.fareyFinset_two`, `Rat.fareyFinset_three`,
  `Rat.fareyFinset_succ_sdiff`, and denominator-fiber counts
  (`Rat.card_fareyFinset_sdiff_one_filter_den_eq`, `Rat.card_fareyFinset_sdiff_zero_filter_den_eq`,
  `Rat.card_fareyFinset_sdiff_zero`).

## Main declarations

- `Nat.mul_le_two_mul_card_coprime_Icc_product`, `Nat.sq_le_four_mul_sum_totient`,
  `Nat.quarter_mul_sq_le_sum_totient`, `Nat.sum_totient_le_sq`, `Nat.sum_totient_le_sq_real`
- `Rat.fareyHalfOpenFinset`, `Rat.fareyFinset`, `Rat.fareyCard`, `Rat.fareyList`, `Rat.fareyElem`
- `Rat.mem_fareyHalfOpenFinset`, `Rat.mem_fareyFinset`, `Rat.coe_fareyFinset_eq_setOf_boundedDen`,
  `Rat.fareyFinset_eq_boundedDen_toFinset`, `Rat.card_fareyHalfOpenFinset`,
  `Rat.fareyCard_eq_sum_totient`, `Rat.card_fareyFinset`, `Rat.fareyReflectEquiv`,
  `Rat.two_mul_sum_fareyFinset`, `Rat.sum_fareyFinset`
- `Rat.sortedLT_fareyList`, `Rat.strictMonoOn_fareyElem`, `Rat.fareyList_getElem?_zero`,
  `Rat.fareyList_getElem?_one`, `Rat.fareyList_getLast?`, `Rat.fareyElem_zero`,
  `Rat.fareyElem_one`, `Rat.fareyElem_fareyCard`

## References

* Shai Haran, *Meditations on the Farey Fractal*, arXiv:2105.14537 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Nat

private lemma card_filter_dvd_Icc (X : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc 1 X).filter fun x ↦ d ∣ x).card = X / d := by
  have heq : ((Finset.Icc 1 X).filter fun x ↦ d ∣ x) =
      (Finset.Icc 1 (X / d)).image fun k ↦ d * k := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hx1, hxX⟩, k, rfl⟩
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp at hx1
        · exact hkpos
      exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hd).mpr (mul_comm d k ▸ hxX)⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkX⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hk1, (Nat.mul_le_mul_left d hkX).trans (Nat.mul_div_le X d)⟩,
        dvd_mul_right d k⟩
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt hd)),
    Nat.card_Icc]
  simp

/-- For $A, B \in \mathbb{N}$, the lattice rectangle $\{1, \dots, A\} \times \{1, \dots, B\}$
contains at least $A B / 2$ coprime pairs $(x, y)$. -/
theorem mul_le_two_mul_card_coprime_Icc_product (A B : ℕ) :
    A * B ≤
      2 * ((Finset.Icc 1 A ×ˢ Finset.Icc 1 B).filter fun p ↦ Nat.Coprime p.1 p.2).card := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp
  let S := Finset.Icc 1 A ×ˢ Finset.Icc 1 B
  let C := S.filter fun p ↦ Nat.Coprime p.1 p.2
  let N := S.filter fun p ↦ ¬ Nat.Coprime p.1 p.2
  let M : ℕ → Finset (ℕ × ℕ) := fun d ↦ S.filter fun p ↦ d ∣ p.1 ∧ d ∣ p.2
  have hS : S.card = A * B := by
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    simp
  have hpart : C.card + N.card = A * B := by
    rw [← hS]
    exact S.card_filter_add_card_filter_not (fun p : ℕ × ℕ ↦ Nat.Coprime p.1 p.2)
  have hM_card : ∀ d : ℕ, 1 ≤ d → ((M d).card : ℝ) ≤ ((A : ℝ) * (B : ℝ)) / (d : ℝ) ^ 2 := by
    intro d hd
    have hprod : M d =
        ((Finset.Icc 1 A).filter (d ∣ ·)) ×ˢ ((Finset.Icc 1 B).filter (d ∣ ·)) := by
      ext ⟨x, y⟩
      simp [M, S, and_left_comm, and_assoc]
    have hMc : (M d).card = (A / d) * (B / d) := by
      rw [hprod, Finset.card_product, card_filter_dvd_Icc A hd, card_filter_dvd_Icc B hd]
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hAd : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hdR).mpr (by exact_mod_cast Nat.div_mul_le_self A d)
    have hBd : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hdR).mpr (by exact_mod_cast Nat.div_mul_le_self B d)
    calc
      ((M d).card : ℝ) = ((A / d : ℕ) : ℝ) * ((B / d : ℕ) : ℝ) := by exact_mod_cast hMc
      _ ≤ ((A : ℝ) / (d : ℝ)) * ((B : ℝ) / (d : ℝ)) := by gcongr
      _ = ((A : ℝ) * (B : ℝ)) / (d : ℝ) ^ 2 := by ring
  have hcov : N ⊆ M 2 ∪ (Finset.Icc 1 A).biUnion fun k ↦ M (2 * k + 1) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, _⟩
    have hpA := (Finset.mem_product.mp hpS).1
    have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hpA).1
    let g := Nat.gcd p.1 p.2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 hp1
    have hg_le : g ≤ A := (Nat.le_of_dvd hp1 (Nat.gcd_dvd_left p.1 p.2)).trans
      (Finset.mem_Icc.mp hpA).2
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases h2 : 2 ∣ g
    · exact Or.inl (Finset.mem_filter.mpr ⟨hpS, dvd_trans h2 (Nat.gcd_dvd_left _ _),
        dvd_trans h2 (Nat.gcd_dvd_right _ _)⟩)
    · refine Or.inr ⟨g / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hg_odd : 2 * (g / 2) + 1 = g := by omega
      rw [hg_odd]
      exact Finset.mem_filter.mpr ⟨hpS, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  have hN_le_nat : N.card ≤ (M 2).card + ∑ k ∈ Finset.Icc 1 A, (M (2 * k + 1)).card :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hsum_odd : ∑ k ∈ Finset.Icc 1 A, ((M (2 * k + 1)).card : ℝ) ≤
      ((A : ℝ) * (B : ℝ)) / 4 := by
    have hterm : ∀ k ∈ Finset.Icc 1 A, ((M (2 * k + 1)).card : ℝ) ≤
        ((A : ℝ) * (B : ℝ)) / 4 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hM_step := hM_card (2 * k + 1) (by omega)
      have hinv : 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((4 : ℝ) * (k : ℝ) * ((k : ℝ) + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
      have htel : 1 / ((4 : ℝ) * (k : ℝ) * ((k : ℝ) + 1)) =
          (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      calc
        ((M (2 * k + 1)).card : ℝ)
          ≤ ((A : ℝ) * (B : ℝ)) * (1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
            simpa [div_eq_mul_inv] using hM_step
        _ ≤ ((A : ℝ) * (B : ℝ)) * ((1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) := by
            rw [← htel]
            exact mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = ((A : ℝ) * (B : ℝ)) / 4 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by ring
    have htel_sum : ∑ k ∈ Finset.Icc 1 A, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
        1 - 1 / ((A + 1 : ℕ) : ℝ) := by
      have hsub := Finset.sum_Icc_sub hA (fun k : ℕ ↦ -(1 / (k : ℝ)))
      calc
        ∑ k ∈ Finset.Icc 1 A, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
          = ∑ k ∈ Finset.Icc 1 A, (-(1 / ((k + 1 : ℕ) : ℝ)) - -(1 / (k : ℝ))) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = -(1 / ((A + 1 : ℕ) : ℝ)) - -(1 / ((1 : ℕ) : ℝ)) := hsub
        _ = 1 - 1 / ((A + 1 : ℕ) : ℝ) := by norm_num; ring
    calc
      ∑ k ∈ Finset.Icc 1 A, ((M (2 * k + 1)).card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 A,
            ((A : ℝ) * (B : ℝ)) / 4 * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((A : ℝ) * (B : ℝ)) / 4 * (1 - 1 / ((A + 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, htel_sum]
      _ ≤ ((A : ℝ) * (B : ℝ)) / 4 * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) (by positivity)
      _ = ((A : ℝ) * (B : ℝ)) / 4 := mul_one _
  have hM2 : ((M 2).card : ℝ) ≤ ((A : ℝ) * (B : ℝ)) / 4 := by
    have h2 := hM_card 2 (by decide)
    norm_num at h2
    exact h2
  have hN_cast : (N.card : ℝ) ≤
      ((M 2).card : ℝ) + ∑ k ∈ Finset.Icc 1 A, ((M (2 * k + 1)).card : ℝ) := by
    exact_mod_cast hN_le_nat
  have hpart_real : (C.card : ℝ) + (N.card : ℝ) = (A : ℝ) * (B : ℝ) := by exact_mod_cast hpart
  have hC_real : (A : ℝ) * (B : ℝ) ≤ 2 * (C.card : ℝ) := by linarith
  exact_mod_cast hC_real

/-- For every $Q \in \mathbb{N}$, the summatory Euler totient function satisfies
$Q^2 \le 4 \sum_{q=1}^Q \varphi(q)$. -/
theorem sq_le_four_mul_sum_totient (Q : ℕ) : Q ^ 2 ≤ 4 * ∑ q ∈ Finset.Icc 1 Q, Nat.totient q := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  · let C := (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q).filter fun p ↦ Nat.Coprime p.1 p.2
    let C₁ := C.filter fun p ↦ p.1 ≤ p.2
    let C₂ := C.filter fun p ↦ p.2 ≤ p.1
    have hcov : C ⊆ C₁ ∪ C₂ := fun p hp ↦
      (le_total p.1 p.2).elim
        (fun h ↦ Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, h⟩)))
        (fun h ↦ Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, h⟩)))
    have hswap : C₂ = C₁.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [C₂, C₁, C, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hba⟩
        exact ⟨b, a, ⟨⟨⟨hb, ha⟩, hc.symm⟩, hba⟩, rfl, rfl⟩
      · rintro ⟨x, y, ⟨⟨⟨hx, hy⟩, hc⟩, hxy⟩, rfl, rfl⟩
        exact ⟨⟨⟨hy, hx⟩, hc.symm⟩, hxy⟩
    have hC₁_eq : C₁ = (Finset.Icc 1 Q).biUnion fun b ↦
        ((Finset.Icc 1 b).filter fun a ↦ Nat.Coprime a b).image fun a ↦ (a, b) := by
      ext ⟨a, b⟩
      simp only [C₁, C, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, hbQ⟩⟩, hc⟩, hab⟩
        exact ⟨b, ⟨hb1, hbQ⟩, a, ⟨⟨ha1, hab⟩, hc⟩, rfl, rfl⟩
      · rintro ⟨b', ⟨hb1, hbQ⟩, a', ⟨⟨ha1, hab'⟩, hc⟩, rfl, rfl⟩
        exact ⟨⟨⟨⟨ha1, hab'.trans hbQ⟩, ⟨hb1, hbQ⟩⟩, hc⟩, hab'⟩
    have hC₁_card : C₁.card = ∑ q ∈ Finset.Icc 1 Q, Nat.totient q := by
      rw [hC₁_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hb).1 with hb_eq | hblt
        · subst hb_eq
          decide
        · rw [Nat.totient_eq_card_coprime]
          apply congr_arg Finset.card
          ext a
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
          refine ⟨fun ⟨⟨_, hab⟩, hc⟩ ↦ ⟨?_, hc.symm⟩, fun ⟨hab, hc⟩ ↦ ⟨⟨?_, hab.le⟩, hc.symm⟩⟩
          · rcases eq_or_lt_of_le hab with rfl | hlt
            · have ha1 : a = 1 := by simpa using hc
              omega
            · exact hlt
          · rcases Nat.eq_zero_or_pos a with rfl | hapos
            · have hb1 : b = 1 := by simpa using hc
              omega
            · exact hapos
      · intro b₁ _ b₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        rintro _ ha₁ ha₂
        rcases Finset.mem_image.mp ha₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp ha₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    have hC_le : C.card ≤ 2 * ∑ q ∈ Finset.Icc 1 Q, Nat.totient q := by
      calc
        C.card ≤ C₁.card + C₂.card := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        _ ≤ C₁.card + C₁.card := by rw [hswap]; exact Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * ∑ q ∈ Finset.Icc 1 Q, Nat.totient q := by rw [hC₁_card, two_mul]
    calc
      Q ^ 2 = Q * Q := sq Q
      _ ≤ 2 * C.card := mul_le_two_mul_card_coprime_Icc_product Q Q
      _ ≤ 4 * ∑ q ∈ Finset.Icc 1 Q, Nat.totient q := by omega

/-- For every $Q \in \mathbb{N}$, the real-valued summatory Euler totient function satisfies
$\frac{1}{4} Q^2 \le \sum_{q=1}^Q \varphi(q)$. -/
theorem quarter_mul_sq_le_sum_totient (Q : ℕ) :
    (1 / 4 : ℝ) * (Q : ℝ) ^ 2 ≤ ∑ q ∈ Finset.Icc 1 Q, (Nat.totient q : ℝ) := by
  have hcast : (Q : ℝ) ^ 2 ≤ 4 * ∑ q ∈ Finset.Icc 1 Q, (Nat.totient q : ℝ) := by
    exact_mod_cast sq_le_four_mul_sum_totient Q
  linarith

/-- For every $Q \in \mathbb{N}$, the summatory Euler totient function satisfies
$\sum_{q=1}^Q \varphi(q) \le Q^2$. -/
theorem sum_totient_le_sq (Q : ℕ) : ∑ q ∈ Finset.Icc 1 Q, Nat.totient q ≤ Q ^ 2 := by
  calc
    ∑ q ∈ Finset.Icc 1 Q, Nat.totient q
      ≤ ∑ q ∈ Finset.Icc 1 Q, Q :=
        Finset.sum_le_sum fun q hq ↦ (Nat.totient_le q).trans (Finset.mem_Icc.mp hq).2
    _ = (Finset.Icc 1 Q).card * Q := Finset.sum_const_nat fun _ _ ↦ rfl
    _ ≤ Q ^ 2 := by rw [Nat.card_Icc, sq]; exact Nat.mul_le_mul_right Q (by omega)

/-- For every $Q \in \mathbb{N}$, the real-valued summatory Euler totient function satisfies
$\sum_{q=1}^Q \varphi(q) \le Q^2$. -/
theorem sum_totient_le_sq_real (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (Nat.totient q : ℝ) ≤ (Q : ℝ) ^ 2 := by
  exact_mod_cast sum_totient_le_sq Q

end Nat

namespace Rat

private lemma den_natCast_div_eq_of_coprime {p q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    ((p : ℚ) / (q : ℚ)).den = q := by
  have hden : (((p : ℤ) / (q : ℤ) : ℚ).den : ℤ) = (q : ℤ) :=
    Rat.den_div_eq_of_coprime (by exact_mod_cast hq) (by simpa using hcop)
  exact Int.ofNat_inj.mp (by simpa using hden)

/-- The half-open Farey finite set $\mathcal{F}_{[0, 1)}(Q)$ of order $Q \in \mathbb{N}$,
consisting of all rational numbers $r \in [0, 1)$ with reduced denominator
$r.\mathrm{den} \le Q$. -/
def fareyHalfOpenFinset (Q : ℕ) : Finset ℚ :=
  (Finset.Icc 1 Q).biUnion fun q ↦
    ((Finset.range q).filter fun p ↦ Nat.Coprime p q).image fun (p : ℕ) ↦ (p : ℚ) / (q : ℚ)

/-- Definitional unfolding of `Rat.fareyHalfOpenFinset`. -/
lemma fareyHalfOpenFinset_def (Q : ℕ) :
    fareyHalfOpenFinset Q =
      (Finset.Icc 1 Q).biUnion fun q ↦
        ((Finset.range q).filter fun p ↦ Nat.Coprime p q).image
          fun (p : ℕ) ↦ (p : ℚ) / (q : ℚ) := rfl

/-- At order $Q = 0$, `Rat.fareyHalfOpenFinset` is empty. -/
@[simp]
lemma fareyHalfOpenFinset_zero : fareyHalfOpenFinset 0 = ∅ := by
  simp [fareyHalfOpenFinset]

/-- A rational number $r$ belongs to `Rat.fareyHalfOpenFinset` at order $Q$ if and only if
$0 \le r < 1$ and $r.\mathrm{den} \le Q$. -/
@[simp, grind =]
theorem mem_fareyHalfOpenFinset {Q : ℕ} {r : ℚ} :
    r ∈ fareyHalfOpenFinset Q ↔ (0 ≤ r ∧ r < 1) ∧ r.den ≤ Q := by
  simp only [fareyHalfOpenFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨q, ⟨hq1, hqQ⟩, p, ⟨hpq, hcop⟩, rfl⟩
    have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq1
    exact ⟨⟨by positivity, (div_lt_one hq0).mpr (by exact_mod_cast hpq)⟩,
      by rw [den_natCast_div_eq_of_coprime hq1 hcop]; exact hqQ⟩
  · rintro ⟨⟨hr0, hr1⟩, hden⟩
    have hZ : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr0)
    refine ⟨r.den, ⟨r.pos, hden⟩, r.num.natAbs, ⟨?_, r.reduced⟩, ?_⟩
    · have hltQ : (r.num : ℚ) / (r.den : ℚ) < 1 := by rwa [Rat.num_div_den]
      have hlt : r.num < (r.den : ℤ) := by
        exact_mod_cast (div_lt_one (by exact_mod_cast r.pos)).mp hltQ
      omega
    · have hcast : ((r.num.natAbs : ℕ) : ℚ) = (r.num : ℚ) := by rw [← Int.cast_natCast, hZ]
      rw [hcast, Rat.num_div_den]

/-- For $Q \ge 1$, $0$ belongs to `Rat.fareyHalfOpenFinset` at order $Q$. -/
lemma zero_mem_fareyHalfOpenFinset {Q : ℕ} (hQ : 1 ≤ Q) : (0 : ℚ) ∈ fareyHalfOpenFinset Q := by
  simp [hQ]

/-- For every $Q \in \mathbb{N}$, $1$ does not belong to `Rat.fareyHalfOpenFinset` at order $Q$. -/
lemma not_one_mem_fareyHalfOpenFinset (Q : ℕ) : (1 : ℚ) ∉ fareyHalfOpenFinset Q := by
  simp

/-- `Rat.fareyHalfOpenFinset` is monotone in the order $Q$. -/
lemma fareyHalfOpenFinset_mono : Monotone fareyHalfOpenFinset := by
  intro Q₁ Q₂ hQ r hr
  rw [mem_fareyHalfOpenFinset] at hr ⊢
  exact ⟨hr.1, hr.2.trans hQ⟩

/-- The closed Farey finite set $\mathcal{F}(Q)$ of order $Q \in \mathbb{N}$, consisting of all
rational numbers $r \in [0, 1]$ with reduced denominator $r.\mathrm{den} \le Q$. -/
def fareyFinset (Q : ℕ) : Finset ℚ :=
  if Q = 0 then ∅ else insert 1 (fareyHalfOpenFinset Q)

/-- Definitional unfolding of `Rat.fareyFinset`. -/
lemma fareyFinset_def (Q : ℕ) :
    fareyFinset Q = if Q = 0 then ∅ else insert 1 (fareyHalfOpenFinset Q) := rfl

/-- At order $Q = 0$, `Rat.fareyFinset` is empty. -/
@[simp]
lemma fareyFinset_zero : fareyFinset 0 = ∅ := by
  simp [fareyFinset]

/-- A rational number $r$ belongs to `Rat.fareyFinset` at order $Q$ if and only if
$0 \le r \le 1$ and $r.\mathrm{den} \le Q$. -/
@[simp, grind =]
theorem mem_fareyFinset {Q : ℕ} {r : ℚ} : r ∈ fareyFinset Q ↔ (0 ≤ r ∧ r ≤ 1) ∧ r.den ≤ Q := by
  rw [fareyFinset]
  split_ifs with hQ
  · subst hQ
    simp [Nat.not_le_of_gt r.pos]
  · have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ
    simp only [Finset.mem_insert, mem_fareyHalfOpenFinset]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨⟨hr0, hr1⟩, hden⟩)
      · exact ⟨⟨zero_le_one, le_rfl⟩, by simpa using hQ1⟩
      · exact ⟨⟨hr0, hr1.le⟩, hden⟩
    · rintro ⟨⟨hr0, hr1⟩, hden⟩
      rcases eq_or_lt_of_le hr1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hr0, hlt⟩, hden⟩

/-- For $Q \ge 1$, `Rat.fareyFinset` is obtained from `Rat.fareyHalfOpenFinset` by inserting $1$. -/
lemma fareyFinset_eq_insert_one {Q : ℕ} (hQ : 1 ≤ Q) :
    fareyFinset Q = insert 1 (fareyHalfOpenFinset Q) := by
  rw [fareyFinset, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hQ)]

/-- For $Q \ge 1$, $0$ belongs to `Rat.fareyFinset` at order $Q$. -/
lemma zero_mem_fareyFinset {Q : ℕ} (hQ : 1 ≤ Q) : (0 : ℚ) ∈ fareyFinset Q := by
  simp [hQ]

/-- For $Q \ge 1$, $1$ belongs to `Rat.fareyFinset` at order $Q$. -/
lemma one_mem_fareyFinset {Q : ℕ} (hQ : 1 ≤ Q) : (1 : ℚ) ∈ fareyFinset Q := by
  simp [hQ]

/-- For $Q \ge 1$, $1 / Q$ belongs to `Rat.fareyFinset` at order $Q$. -/
lemma inv_natCast_mem_fareyFinset {Q : ℕ} (hQ : 1 ≤ Q) : (1 / (Q : ℚ)) ∈ fareyFinset Q := by
  rw [mem_fareyFinset]
  have hQ0 : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
  refine ⟨⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hQ) hQ0.le⟩, ?_⟩
  rw [one_div, Rat.inv_natCast_den_of_pos hQ]

/-- `Rat.fareyHalfOpenFinset` is contained in `Rat.fareyFinset` at every order $Q$. -/
lemma fareyHalfOpenFinset_subset_fareyFinset (Q : ℕ) : fareyHalfOpenFinset Q ⊆ fareyFinset Q :=
  fun _ hr ↦ mem_fareyFinset.mpr
    ⟨⟨(mem_fareyHalfOpenFinset.mp hr).1.1, (mem_fareyHalfOpenFinset.mp hr).1.2.le⟩,
      (mem_fareyHalfOpenFinset.mp hr).2⟩

/-- Erasing $1$ from `Rat.fareyFinset` recovers `Rat.fareyHalfOpenFinset` at every order $Q$. -/
lemma fareyFinset_erase_one (Q : ℕ) : (fareyFinset Q).erase 1 = fareyHalfOpenFinset Q := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  · rw [fareyFinset_eq_insert_one hQ, Finset.erase_insert (not_one_mem_fareyHalfOpenFinset Q)]

/-- `Rat.fareyFinset` is monotone in the order $Q$. -/
lemma fareyFinset_mono : Monotone fareyFinset := by
  intro Q₁ Q₂ hQ r hr
  rw [mem_fareyFinset] at hr ⊢
  exact ⟨hr.1, hr.2.trans hQ⟩

/-- Cardinality $N(Q) = \#\mathcal{F}_{[0, 1)}(Q)$ of the half-open Farey sequence of order $Q$. -/
def fareyCard (Q : ℕ) : ℕ := (fareyHalfOpenFinset Q).card

/-- Definitional unfolding of `Rat.fareyCard`. -/
lemma fareyCard_def (Q : ℕ) : fareyCard Q = (fareyHalfOpenFinset Q).card := rfl

/-- At order $Q = 0$, `Rat.fareyCard` equals $0$. -/
@[simp]
lemma fareyCard_zero : fareyCard 0 = 0 := by
  simp [fareyCard]

/-- For $Q \ge 1$, the half-open Farey cardinality $N(Q)$ is strictly positive. -/
lemma fareyCard_pos {Q : ℕ} (hQ : 1 ≤ Q) : 0 < fareyCard Q :=
  Finset.card_pos.mpr ⟨0, zero_mem_fareyHalfOpenFinset hQ⟩

/-- `Rat.fareyCard` is monotone in the order $Q$. -/
lemma fareyCard_mono : Monotone fareyCard := fun _ _ hQ ↦
  Finset.card_le_card (fareyHalfOpenFinset_mono hQ)

/-- For every $Q \in \mathbb{N}$, the cardinality of `Rat.fareyHalfOpenFinset` at order $Q$ equals
$\sum_{q=1}^Q \varphi(q)$. -/
theorem card_fareyHalfOpenFinset (Q : ℕ) :
    (fareyHalfOpenFinset Q).card = ∑ q ∈ Finset.Icc 1 Q, Nat.totient q := by
  rw [fareyHalfOpenFinset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Finset.mem_Icc.mp hq).1
    rw [Finset.card_image_of_injOn]
    · rw [Nat.totient_eq_card_coprime]
      apply congr_arg Finset.card
      ext p
      simp [Nat.Coprime, Nat.gcd_comm]
    · intro p₁ _ p₂ _ heq
      have hmul : (p₁ : ℚ) = (p₂ : ℚ) := by
        simpa [div_mul_cancel₀ _ hq0] using congr_arg (· * (q : ℚ)) heq
      exact_mod_cast hmul
  · intro q₁ hq₁ q₂ hq₂ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro r hr₁ hr₂
    rcases Finset.mem_image.mp hr₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨p₂, hp₂, heq⟩
    have hd₁ : ((p₁ : ℚ) / (q₁ : ℚ)).den = q₁ :=
      den_natCast_div_eq_of_coprime (Finset.mem_Icc.mp hq₁).1 (Finset.mem_filter.mp hp₁).2
    have hd₂ : ((p₂ : ℚ) / (q₂ : ℚ)).den = q₂ :=
      den_natCast_div_eq_of_coprime (Finset.mem_Icc.mp hq₂).1 (Finset.mem_filter.mp hp₂).2
    have hd_eq : ((p₂ : ℚ) / (q₂ : ℚ)).den = ((p₁ : ℚ) / (q₁ : ℚ)).den := congr_arg Rat.den heq
    exact hne (by omega)

/-- For every $Q \in \mathbb{N}$, `Rat.fareyCard` at order $Q$ equals
$\sum_{q=1}^Q \varphi(q)$. -/
lemma fareyCard_eq_sum_totient (Q : ℕ) : fareyCard Q = ∑ q ∈ Finset.Icc 1 Q, Nat.totient q :=
  card_fareyHalfOpenFinset Q

/-- For every $Q \ge 1$, the cardinality of `Rat.fareyFinset` at order $Q$ equals
$1 + \sum_{q=1}^Q \varphi(q)$. -/
theorem card_fareyFinset {Q : ℕ} (hQ : 1 ≤ Q) :
    (fareyFinset Q).card = 1 + ∑ q ∈ Finset.Icc 1 Q, Nat.totient q := by
  rw [fareyFinset_eq_insert_one hQ,
    Finset.card_insert_of_notMem (not_one_mem_fareyHalfOpenFinset Q),
    card_fareyHalfOpenFinset, add_comm]

/-- For every $Q \ge 1$, the cardinality of `Rat.fareyFinset` at order $Q$ equals
`Rat.fareyCard Q + 1`. -/
lemma card_fareyFinset_eq_add_one {Q : ℕ} (hQ : 1 ≤ Q) :
    (fareyFinset Q).card = fareyCard Q + 1 := by
  rw [card_fareyFinset hQ, fareyCard_eq_sum_totient, add_comm]

/-- At order $Q = 0$, `Rat.fareyFinset` has cardinality $0$. -/
lemma card_fareyFinset_zero : (fareyFinset 0).card = 0 := by
  simp

/-- Quadratic lower bound on `Rat.fareyCard`: for every $Q \in \mathbb{N}$,
$Q^2 \le 4\, N(Q)$. -/
theorem sq_le_four_mul_fareyCard (Q : ℕ) : Q ^ 2 ≤ 4 * fareyCard Q := by
  rw [fareyCard_eq_sum_totient]
  exact Nat.sq_le_four_mul_sum_totient Q

/-- Real-valued quadratic lower bound on `Rat.fareyCard`: for every $Q \in \mathbb{N}$,
$\frac{1}{4} Q^2 \le N(Q)$. -/
theorem quarter_mul_sq_le_fareyCard (Q : ℕ) : (1 / 4 : ℝ) * (Q : ℝ) ^ 2 ≤ (fareyCard Q : ℝ) := by
  rw [fareyCard_eq_sum_totient, Nat.cast_sum]
  exact Nat.quarter_mul_sq_le_sum_totient Q

/-- Quadratic upper bound on `Rat.fareyCard`: for every $Q \in \mathbb{N}$, $N(Q) \le Q^2$. -/
theorem fareyCard_le_sq (Q : ℕ) : fareyCard Q ≤ Q ^ 2 := by
  rw [fareyCard_eq_sum_totient]
  exact Nat.sum_totient_le_sq Q

/-- Strictly increasing list enumeration of the closed Farey sequence $\mathcal{F}(Q)$. -/
def fareyList (Q : ℕ) : List ℚ := (fareyFinset Q).sort

/-- Definitional unfolding of `Rat.fareyList`. -/
lemma fareyList_def (Q : ℕ) : fareyList Q = (fareyFinset Q).sort := rfl

/-- At order $Q = 0$, `Rat.fareyList` is the empty list. -/
@[simp]
lemma fareyList_zero : fareyList 0 = [] := by
  simp [fareyList]

/-- A rational number $r$ belongs to `Rat.fareyList` at order $Q$ if and only if it belongs to
`Rat.fareyFinset Q`. -/
@[simp]
lemma mem_fareyList {Q : ℕ} {r : ℚ} : r ∈ fareyList Q ↔ r ∈ fareyFinset Q :=
  Finset.mem_sort (· ≤ ·)

/-- The length of `Rat.fareyList Q` equals the cardinality of `Rat.fareyFinset Q`. -/
@[simp]
lemma length_fareyList (Q : ℕ) : (fareyList Q).length = (fareyFinset Q).card :=
  Finset.length_sort (· ≤ ·)

/-- For $Q \ge 1$, the length of `Rat.fareyList` at order $Q$ equals `Rat.fareyCard Q + 1`. -/
lemma length_fareyList_eq_add_one {Q : ℕ} (hQ : 1 ≤ Q) :
    (fareyList Q).length = fareyCard Q + 1 := by
  rw [length_fareyList, card_fareyFinset_eq_add_one hQ]

/-- Element accessor for `Rat.fareyList` at order $Q$ with default value $0$ out of bounds. -/
def fareyElem (Q i : ℕ) : ℚ := (fareyList Q).getD i 0

/-- Definitional unfolding of `Rat.fareyElem`. -/
lemma fareyElem_def (Q i : ℕ) : fareyElem Q i = (fareyList Q).getD i 0 := rfl

/-- At order $Q = 0$, `Rat.fareyElem` evaluates to $0$ at every index $i \in \mathbb{N}$. -/
@[simp]
lemma fareyElem_zero_left (i : ℕ) : fareyElem 0 i = 0 := by
  simp [fareyElem]

/-- For every in-bounds index $i < (\mathrm{fareyList}\, Q).\mathrm{length}$, indexing into
`Rat.fareyList` yields `some (Rat.fareyElem Q i)`. -/
lemma getElem?_fareyList_eq_some_fareyElem {Q i : ℕ} (hi : i < (fareyList Q).length) :
    (fareyList Q)[i]? = some (fareyElem Q i) := by
  simp [fareyElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Out-of-bounds indices at or beyond `(Rat.fareyList Q).length` evaluate to $0$. -/
lemma fareyElem_of_length_le {Q i : ℕ} (hi : (fareyList Q).length ≤ i) : fareyElem Q i = 0 := by
  simp [fareyElem, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/-- Indices strictly greater than `Rat.fareyCard Q` evaluate to $0$. -/
lemma fareyElem_of_fareyCard_lt {Q i : ℕ} (hi : fareyCard Q < i) : fareyElem Q i = 0 := by
  apply fareyElem_of_length_le
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  · rw [length_fareyList_eq_add_one hQ]
    omega

/-- For every $Q \in \mathbb{N}$, `Rat.fareyList` at order $Q$ is strictly increasing with
respect to $<$. -/
theorem sortedLT_fareyList (Q : ℕ) : (fareyList Q).SortedLT :=
  Finset.sortedLT_sort (fareyFinset Q)

/-- For $Q \ge 1$, `Rat.fareyElem Q` is strictly increasing on $\{0, \dots, N(Q)\}$. -/
lemma strictMonoOn_fareyElem {Q : ℕ} (hQ : 1 ≤ Q) :
    StrictMonoOn (fareyElem Q) (Set.Iic (fareyCard Q)) := by
  intro i hi j hj hij
  have hlen := length_fareyList_eq_add_one hQ
  have hi_lt : i < (fareyList Q).length := by simp only [Set.mem_Iic] at hi; omega
  have hj_lt : j < (fareyList Q).length := by simp only [Set.mem_Iic] at hj; omega
  have heqi : fareyElem Q i = (fareyList Q)[i]'hi_lt := by
    simp [fareyElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
  have heqj : fareyElem Q j = (fareyList Q)[j]'hj_lt := by
    simp [fareyElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
  rw [heqi, heqj]
  exact (sortedLT_fareyList Q).pairwise.rel_get_of_lt hij

/-- For $Q \ge 1$ and $i \le N(Q)$, `Rat.fareyElem Q i` belongs to `Rat.fareyFinset Q`. -/
lemma fareyElem_mem_fareyFinset {Q i : ℕ} (hQ : 1 ≤ Q) (hi : i ≤ fareyCard Q) :
    fareyElem Q i ∈ fareyFinset Q := by
  have hi_lt : i < (fareyList Q).length := by
    rw [length_fareyList_eq_add_one hQ]
    omega
  have heq : fareyElem Q i = (fareyList Q)[i]'hi_lt := by
    simp [fareyElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
  rw [heq]
  exact mem_fareyList.mp (List.getElem_mem hi_lt)

/-- Every value `Rat.fareyElem Q i` is nonnegative. -/
lemma fareyElem_nonneg (Q i : ℕ) : 0 ≤ fareyElem Q i := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  · by_cases hi : i ≤ fareyCard Q
    · exact (mem_fareyFinset.mp (fareyElem_mem_fareyFinset hQ hi)).1.1
    · rw [fareyElem_of_fareyCard_lt (Nat.lt_of_not_ge hi)]

/-- Every value `Rat.fareyElem Q i` is at most $1$. -/
lemma fareyElem_le_one (Q i : ℕ) : fareyElem Q i ≤ 1 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp [zero_le_one]
  · by_cases hi : i ≤ fareyCard Q
    · exact (mem_fareyFinset.mp (fareyElem_mem_fareyFinset hQ hi)).1.2
    · rw [fareyElem_of_fareyCard_lt (Nat.lt_of_not_ge hi)]
      exact zero_le_one

/-- For $Q \ge 1$ and $i \le N(Q)$, the reduced denominator of `Rat.fareyElem Q i` is at most
$Q$. -/
lemma fareyElem_den_le {Q i : ℕ} (hQ : 1 ≤ Q) (hi : i ≤ fareyCard Q) :
    (fareyElem Q i).den ≤ Q :=
  (mem_fareyFinset.mp (fareyElem_mem_fareyFinset hQ hi)).2

/-- For every $Q \ge 1$, the initial element of `Rat.fareyList` at order $Q$ is $0$. -/
theorem fareyList_getElem?_zero {Q : ℕ} (hQ : 1 ≤ Q) : (fareyList Q)[0]? = some 0 := by
  have hlen : 0 < (fareyList Q).length := by rw [length_fareyList_eq_add_one hQ]; omega
  rw [List.getElem?_eq_getElem hlen]
  congr 1
  change ((fareyFinset Q).sort)[0]'(by simpa [fareyList_def] using hlen) = 0
  rw [Finset.sorted_zero_eq_min']
  exact le_antisymm (Finset.min'_le _ 0 (zero_mem_fareyFinset hQ))
    ((Finset.le_min'_iff _ _).mpr fun r hr ↦ (mem_fareyFinset.mp hr).1.1)

/-- For every $Q \in \mathbb{N}$, the index-$0$ Farey element `Rat.fareyElem Q 0` equals $0$. -/
@[simp]
lemma fareyElem_zero (Q : ℕ) : fareyElem Q 0 = 0 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  · simp [fareyElem, List.getD_eq_getElem?_getD, fareyList_getElem?_zero hQ]

/-- For every $Q \ge 1$, the second element of `Rat.fareyList` at order $Q$ is $1 / Q$. -/
theorem fareyList_getElem?_one {Q : ℕ} (hQ : 1 ≤ Q) : (fareyList Q)[1]? = some (1 / (Q : ℚ)) := by
  have hpos := fareyCard_pos hQ
  have hlen : 1 < (fareyList Q).length := by rw [length_fareyList_eq_add_one hQ]; omega
  rw [List.getElem?_eq_getElem hlen]
  congr 1
  have h0_eq : (fareyList Q)[0]'(Nat.lt_trans Nat.zero_lt_one hlen) = 0 :=
    Option.some.inj ((List.getElem?_eq_getElem (Nat.lt_trans Nat.zero_lt_one hlen)).symm.trans
      (fareyList_getElem?_zero hQ))
  have hlt01 : (0 : ℚ) < (fareyList Q)[1]'hlen :=
    h0_eq ▸ (sortedLT_fareyList Q).pairwise.rel_get_of_lt Nat.zero_lt_one
  have hmem1 : (fareyList Q)[1]'hlen ∈ fareyFinset Q := mem_fareyList.mp (List.getElem_mem hlen)
  apply le_antisymm
  · rcases List.mem_iff_getElem.mp (mem_fareyList.mpr (inv_natCast_mem_fareyFinset hQ)) with
      ⟨k, hk, hk_eq⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exfalso
      rw [h0_eq] at hk_eq
      have hposQ : (0 : ℚ) < 1 / (Q : ℚ) := by
        have hQ0 : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
        positivity
      linarith
    · rw [← hk_eq]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with h1k | h1k
      · subst h1k
        exact le_rfl
      · exact ((sortedLT_fareyList Q).pairwise.rel_get_of_lt h1k).le
  · let r := (fareyList Q)[1]'hlen
    have hr_num : 1 ≤ r.num := Rat.num_pos.mpr hlt01
    have hr0 : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.pos
    calc
      1 / (Q : ℚ) ≤ 1 / (r.den : ℚ) :=
        one_div_le_one_div_of_le hr0 (by exact_mod_cast (mem_fareyFinset.mp hmem1).2)
      _ ≤ (r.num : ℚ) / (r.den : ℚ) := by gcongr; exact_mod_cast hr_num
      _ = r := Rat.num_div_den r

/-- For every $Q \ge 1$, the index-$1$ Farey element equals $1 / Q$. -/
theorem fareyElem_one {Q : ℕ} (hQ : 1 ≤ Q) : fareyElem Q 1 = 1 / (Q : ℚ) := by
  simp [fareyElem, List.getD_eq_getElem?_getD, fareyList_getElem?_one hQ]

/-- For every $Q \ge 1$, the last element of `Rat.fareyList` at order $Q$ is $1$. -/
theorem fareyList_getLast? {Q : ℕ} (hQ : 1 ≤ Q) : (fareyList Q).getLast? = some 1 := by
  have hlen : 0 < (fareyList Q).length := by rw [length_fareyList_eq_add_one hQ]; omega
  have hsub : (fareyList Q).length - 1 < (fareyList Q).length := Nat.sub_lt hlen Nat.zero_lt_one
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hsub]
  congr 1
  change ((fareyFinset Q).sort)[((fareyFinset Q).sort).length - 1]'(by
    simpa [fareyList_def] using hsub) = 1
  rw [Finset.sorted_last_eq_max']
  exact le_antisymm ((Finset.max'_le_iff _ _).mpr fun r hr ↦ (mem_fareyFinset.mp hr).1.2)
    (Finset.le_max' _ 1 (one_mem_fareyFinset hQ))

/-- For every $Q \ge 1$, the terminal Farey element at index `Rat.fareyCard Q` equals $1$. -/
theorem fareyElem_fareyCard {Q : ℕ} (hQ : 1 ≤ Q) : fareyElem Q (fareyCard Q) = 1 := by
  have hlast := fareyList_getLast? hQ
  rw [List.getLast?_eq_getElem?, length_fareyList_eq_add_one hQ, Nat.add_sub_cancel] at hlast
  simp [fareyElem, List.getD_eq_getElem?_getD, hlast]

/-! ### Concrete Witnesses and Cardinality Evaluations -/

/-- Non-vacuity witness: `Rat.fareyHalfOpenFinset` is nonempty at positive orders. -/
theorem exists_mem_fareyHalfOpenFinset : ∃ Q : ℕ, ∃ r : ℚ, r ∈ fareyHalfOpenFinset Q :=
  ⟨1, 0, zero_mem_fareyHalfOpenFinset le_rfl⟩

/-- Non-tautology witness: there exist $Q \ge 1$ and $r \in [0, 1) \cap \mathbb{Q}$ outside
`Rat.fareyHalfOpenFinset Q` (specifically $r = 1 / 3$ at $Q = 2$). -/
theorem exists_not_mem_fareyHalfOpenFinset :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∃ r : ℚ, 0 ≤ r ∧ r < 1 ∧ r ∉ fareyHalfOpenFinset Q := by
  refine ⟨2, by decide, 1 / 3, by norm_num, by norm_num, ?_⟩
  rw [mem_fareyHalfOpenFinset]
  have hden : ((1 / 3 : ℚ).den) = 3 := by simp [one_div]
  omega

/-- Non-vacuity witness: `Rat.fareyFinset` is nonempty at positive orders. -/
theorem exists_mem_fareyFinset : ∃ Q : ℕ, ∃ r : ℚ, r ∈ fareyFinset Q :=
  ⟨2, 1 / 2, by simpa using inv_natCast_mem_fareyFinset (by decide : 1 ≤ 2)⟩

/-- Non-tautology witness: there exist $Q \ge 1$ and $r \in [0, 1] \cap \mathbb{Q}$ outside
`Rat.fareyFinset Q` (specifically $r = 1 / 3$ at $Q = 2$). -/
theorem exists_not_mem_fareyFinset :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧ r ∉ fareyFinset Q := by
  refine ⟨2, by decide, 1 / 3, by norm_num, by norm_num, ?_⟩
  rw [mem_fareyFinset]
  have hden : ((1 / 3 : ℚ).den) = 3 := by simp [one_div]
  omega

/-- At order $Q = 1$, `Rat.fareyCard 1 = 1`. -/
lemma fareyCard_one_eq : fareyCard 1 = 1 := by
  rw [fareyCard_eq_sum_totient]
  simp

/-- At order $Q = 2$, `Rat.fareyCard 2 = 2`. -/
lemma fareyCard_two_eq : fareyCard 2 = 2 := by
  rw [fareyCard_eq_sum_totient, show Finset.Icc 1 2 = {1, 2} by decide]
  simp

/-- At order $Q = 3$, `Rat.fareyCard 3 = 4`. -/
lemma fareyCard_three_eq : fareyCard 3 = 4 := by
  rw [fareyCard_eq_sum_totient, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp [Nat.totient_prime Nat.prime_three]

/-! ### Bounded-Denominator Bridge, Small Orders, Reflection Symmetry, and Denominator Fibers -/

/-- Set-coercion bridge to `TauCeti.Data.Rat.BoundedDen`: as a subset of `ℚ`, `Rat.fareyFinset Q`
equals `{r : ℚ | r.den ≤ Q ∧ (r : ℝ) ∈ Set.Icc 0 1}`. -/
theorem coe_fareyFinset_eq_setOf_boundedDen (Q : ℕ) :
    (fareyFinset Q : Set ℚ) = {r : ℚ | r.den ≤ Q ∧ (r : ℝ) ∈ Set.Icc 0 1} := by
  ext r
  simp only [Finset.mem_coe, mem_fareyFinset, Set.mem_ofPred_eq, Set.mem_Icc, Rat.cast_nonneg]
  have h1 : ((r : ℝ) ≤ 1) ↔ r ≤ 1 := by exact_mod_cast Iff.rfl
  rw [h1]
  tauto

/-- `Rat.fareyFinset Q` agrees with the `Set.Finite.toFinset` materialization of the `TauCeti`
bounded-denominator finiteness theorem `Bornology.IsBounded.finite_setOf_rat_den_le` on `[0, 1]`. -/
theorem fareyFinset_eq_boundedDen_toFinset (Q : ℕ) :
    fareyFinset Q = ((Metric.isBounded_Icc (0 : ℝ) 1).finite_setOf_rat_den_le Q).toFinset := by
  rw [← Finset.coe_inj, Set.Finite.coe_toFinset, coe_fareyFinset_eq_setOf_boundedDen]

private lemma eq_of_mem_unit_den_le_three {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (r.den = 1 → r = 0 ∨ r = 1) ∧
      (r.den = 2 → r = 1 / 2) ∧
      (r.den = 3 → r = 1 / 3 ∨ r = 2 / 3) := by
  have hnum0 : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
  have hnum_le : r.num ≤ (r.den : ℤ) := by
    have hQ : (r.num : ℚ) ≤ (r.den : ℚ) := by rwa [← r.num_div_den, div_le_one hden_pos] at hr1
    exact_mod_cast hQ
  have hcop := r.reduced
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_, fun hd ↦ ?_⟩
  · rw [hd] at hnum_le
    have hcases : r.num = 0 ∨ r.num = 1 := by omega
    rcases hcases with hn | hn <;> rw [← r.num_div_den, hn, hd] <;> norm_num
  · rw [hd] at hnum_le hcop
    have hcases : r.num = 0 ∨ r.num = 1 ∨ r.num = 2 := by omega
    rcases hcases with hn | hn | hn
    · rw [hn] at hcop; simp at hcop
    · rw [← r.num_div_den, hn, hd]; norm_num
    · rw [hn] at hcop; simp at hcop
  · rw [hd] at hnum_le hcop
    have hcases : r.num = 0 ∨ r.num = 1 ∨ r.num = 2 ∨ r.num = 3 := by omega
    rcases hcases with hn | hn | hn | hn
    · rw [hn] at hcop; simp at hcop
    · left; rw [← r.num_div_den, hn, hd]; norm_num
    · right; rw [← r.num_div_den, hn, hd]; norm_num
    · rw [hn] at hcop; simp at hcop

/-- At order `1`, `Rat.fareyFinset 1 = {0, 1}`. -/
theorem fareyFinset_one : fareyFinset 1 = {0, 1} := by
  ext r
  simp only [mem_fareyFinset, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨⟨hr0, hr1⟩, hden⟩ ↦
    (eq_of_mem_unit_den_le_three hr0 hr1).1 (le_antisymm hden r.den_pos),
    by rintro (rfl | rfl) <;> norm_num⟩

/-- At order `2`, `Rat.fareyFinset 2 = {0, 1 / 2, 1}`. -/
theorem fareyFinset_two : fareyFinset 2 = {0, 1 / 2, 1} := by
  ext r
  simp only [mem_fareyFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hr0, hr1⟩, hden⟩
    have h := eq_of_mem_unit_den_le_three hr0 hr1
    have hd : r.den = 1 ∨ r.den = 2 := by have := r.den_pos; omega
    rcases hd with hd1 | hd2
    · exact (h.1 hd1).imp id (Or.inr ·)
    · exact Or.inr (Or.inl (h.2.1 hd2))
  · rintro (rfl | rfl | rfl)
    · norm_num
    · exact ⟨by norm_num, by simp [one_div]⟩
    · norm_num

/-- At order `3`, `Rat.fareyFinset 3 = {0, 1 / 3, 1 / 2, 2 / 3, 1}`. -/
theorem fareyFinset_three : fareyFinset 3 = {0, 1 / 3, 1 / 2, 2 / 3, 1} := by
  ext r
  simp only [mem_fareyFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hr0, hr1⟩, hden⟩
    have h := eq_of_mem_unit_den_le_three hr0 hr1
    have hd : r.den = 1 ∨ r.den = 2 ∨ r.den = 3 := by have := r.den_pos; omega
    rcases hd with hd1 | hd2 | hd3
    · rcases h.1 hd1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inl (h.2.1 hd2)))
    · rcases h.2.2 hd3 with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · exact ⟨by norm_num, by simp [one_div]⟩
    · exact ⟨by norm_num, by simp [one_div]⟩
    · refine ⟨by norm_num, ?_⟩
      have hdenZ : ((((2 : ℤ) : ℚ) / ((3 : ℤ) : ℚ)).den : ℤ) = 3 :=
        Rat.den_div_eq_of_coprime (by norm_num) (by decide)
      have hden : ((2 / 3 : ℚ)).den = 3 := by simpa using Int.ofNat_inj.mp hdenZ
      omega
    · norm_num

private lemma den_one_sub (r : ℚ) : (1 - r).den = r.den := by
  have heq : (1 : ℚ) - r = -r + (1 : ℤ) := by push_cast; ring
  rw [heq, Rat.add_intCast_den, Rat.neg_den]

/-- Reflection invariance of `Rat.fareyFinset Q`: `1 - r ∈ fareyFinset Q ↔ r ∈ fareyFinset Q`. -/
theorem one_sub_mem_fareyFinset_iff {Q : ℕ} {r : ℚ} :
    1 - r ∈ fareyFinset Q ↔ r ∈ fareyFinset Q := by
  simp only [mem_fareyFinset, den_one_sub]
  constructor <;> rintro ⟨⟨h0, h1⟩, hden⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hden⟩

/-- The self-inverse reflection bijection `r ↦ 1 - r` on `Rat.fareyFinset Q`. -/
def fareyReflectEquiv (Q : ℕ) : fareyFinset Q ≃ fareyFinset Q where
  toFun r := ⟨1 - r.val, one_sub_mem_fareyFinset_iff.mpr r.property⟩
  invFun r := ⟨1 - r.val, one_sub_mem_fareyFinset_iff.mpr r.property⟩
  left_inv r := by ext; ring
  right_inv r := by ext; ring

/-- Coercion of `Rat.fareyReflectEquiv Q r` to `ℚ` equals `1 - r`. -/
@[simp, grind =]
lemma coe_fareyReflectEquiv_apply (Q : ℕ) (r : fareyFinset Q) :
    ((fareyReflectEquiv Q r : fareyFinset Q) : ℚ) = 1 - (r : ℚ) :=
  rfl

/-- `Rat.fareyReflectEquiv Q` is its own inverse. -/
@[simp, grind =]
lemma fareyReflectEquiv_symm (Q : ℕ) : (fareyReflectEquiv Q).symm = fareyReflectEquiv Q :=
  rfl

/-- Applying `Rat.fareyReflectEquiv Q` twice is the identity on `Rat.fareyFinset Q`. -/
@[simp, grind =]
lemma fareyReflectEquiv_apply_apply (Q : ℕ) (r : fareyFinset Q) :
    fareyReflectEquiv Q (fareyReflectEquiv Q r) = r :=
  (fareyReflectEquiv Q).left_inv r

/-- Twice the sum of the elements of `Rat.fareyFinset Q` equals `(fareyFinset Q).card`. -/
theorem two_mul_sum_fareyFinset (Q : ℕ) :
    2 * ∑ r ∈ fareyFinset Q, r = ((fareyFinset Q).card : ℚ) := by
  have huniv : ∑ r : fareyFinset Q, (r : ℚ) = ∑ r : fareyFinset Q, (1 - (r : ℚ)) := by
    conv_lhs => rw [← Equiv.sum_comp (fareyReflectEquiv Q) (fun x : fareyFinset Q ↦ (x : ℚ))]
    simp only [coe_fareyReflectEquiv_apply]
  have hsum : ∑ r ∈ fareyFinset Q, r = ∑ r ∈ fareyFinset Q, (1 - r) := by
    rw [Finset.univ_eq_attach] at huniv
    simpa only [Finset.sum_attach (fareyFinset Q) (fun x : ℚ ↦ x),
      Finset.sum_attach (fareyFinset Q) (1 - ·)] using huniv
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  linarith

/-- The sum of the elements of `Rat.fareyFinset Q` equals `(fareyFinset Q).card / 2`. -/
theorem sum_fareyFinset (Q : ℕ) :
    ∑ r ∈ fareyFinset Q, r = ((fareyFinset Q).card : ℚ) / 2 := by
  linarith [two_mul_sum_fareyFinset Q]

/-- Level-step set difference: `fareyFinset (Q + 1) \ fareyFinset Q` consists precisely of those
elements of `fareyFinset (Q + 1)` with reduced denominator `Q + 1`. -/
theorem fareyFinset_succ_sdiff (Q : ℕ) :
    fareyFinset (Q + 1) \ fareyFinset Q = (fareyFinset (Q + 1)).filter fun r ↦ r.den = Q + 1 := by
  ext r
  simp only [Finset.mem_sdiff, Finset.mem_filter, mem_fareyFinset]
  constructor
  · rintro ⟨⟨⟨hr0, hr1⟩, hrQ1⟩, hnot⟩
    have hgt : ¬ r.den ≤ Q := fun hle ↦ hnot ⟨⟨hr0, hr1⟩, hle⟩
    exact ⟨⟨⟨hr0, hr1⟩, hrQ1⟩, by omega⟩
  · rintro ⟨⟨⟨hr0, hr1⟩, hrQ1⟩, hden⟩
    exact ⟨⟨⟨hr0, hr1⟩, hrQ1⟩, fun h ↦ by omega⟩

/-- For every `q ≤ Q`, the number of fractions in `fareyFinset Q \ {1}` of reduced denominator `q`
equals `Nat.totient q` (covering all `1 ≤ q ≤ Q` as well as `q = 0`). -/
theorem card_fareyFinset_sdiff_one_filter_den_eq {Q q : ℕ} (hq : q ≤ Q) :
    ((fareyFinset Q \ {1}).filter fun r ↦ r.den = q).card = Nat.totient q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · rw [Nat.totient_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun r _ ↦ r.den_pos.ne'
  · rw [Nat.totient_eq_card_coprime]
    symm
    refine Finset.card_bij (fun (a : ℕ) _ ↦ (a : ℚ) / (q : ℚ))
      (fun a ha ↦ ?_) (fun a₁ _ a₂ _ heq ↦ ?_) (fun r hr ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at ha
      have hcop : a.Coprime q := ha.2.symm
      have hq_posQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
      have hlt1 : (a : ℚ) / (q : ℚ) < 1 := (div_lt_one hq_posQ).mpr (Nat.cast_lt.mpr ha.1)
      have hden : ((a : ℚ) / (q : ℚ)).den = q := by
        have hdenZ : ((((a : ℤ) : ℚ) / ((q : ℤ) : ℚ)).den : ℤ) = (q : ℤ) :=
          Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr hq_pos)
            (by simpa [Int.natAbs_natCast] using hcop)
        simpa using Int.ofNat_inj.mp hdenZ
      rw [Finset.mem_filter, Finset.mem_sdiff, mem_fareyFinset, Finset.mem_singleton]
      exact ⟨⟨⟨⟨div_nonneg (Nat.cast_nonneg a) hq_posQ.le, hlt1.le⟩, hden.trans_le hq⟩, hlt1.ne⟩,
        hden⟩
    · exact Nat.cast_injective (div_left_inj₀ (Nat.cast_ne_zero.mpr hq_pos.ne') |>.mp heq)
    · rw [Finset.mem_filter, Finset.mem_sdiff, mem_fareyFinset, Finset.mem_singleton] at hr
      rcases hr with ⟨⟨⟨⟨hr0, hr1⟩, -⟩, hr_ne1⟩, hrden⟩
      have hr_lt1 : r < 1 := lt_of_le_of_ne hr1 hr_ne1
      have hnum0 : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
      have hnum_lt : r.num < (q : ℤ) := by
        have hQ : (r.num : ℚ) < (r.den : ℚ) := by
          rwa [← r.num_div_den, div_lt_one (Nat.cast_pos.mpr r.den_pos)] at hr_lt1
        rw [← hrden]
        exact_mod_cast hQ
      refine ⟨r.num.natAbs, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · rw [← hrden]
        exact r.reduced.symm
      · rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum0, ← hrden, r.num_div_den]

/-- For every `q ≤ Q`, the number of fractions in `fareyFinset Q \ {0}` of reduced denominator `q`
equals `Nat.totient q`. -/
theorem card_fareyFinset_sdiff_zero_filter_den_eq {Q q : ℕ} (hq : q ≤ Q) :
    ((fareyFinset Q \ {0}).filter fun r ↦ r.den = q).card = Nat.totient q := by
  rw [← card_fareyFinset_sdiff_one_filter_den_eq hq]
  refine Finset.card_bij (fun r _ ↦ 1 - r) (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ by linarith)
    (fun s hs ↦ ⟨1 - s, ?_, by ring⟩)
  · simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton,
      one_sub_mem_fareyFinset_iff, den_one_sub] at hr ⊢
    exact ⟨⟨hr.1.1, fun h1 ↦ hr.1.2 (by linarith)⟩, hr.2⟩
  · simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton,
      one_sub_mem_fareyFinset_iff, den_one_sub] at hs ⊢
    exact ⟨⟨hs.1.1, fun h0 ↦ hs.1.2 (by linarith)⟩, hs.2⟩

/-- For every `Q : ℕ`, `(fareyFinset Q \ {0}).card = ∑ q ∈ Finset.Icc 1 Q, Nat.totient q`. -/
theorem card_fareyFinset_sdiff_zero (Q : ℕ) :
    (fareyFinset Q \ {0}).card = ∑ q ∈ Finset.Icc 1 Q, Nat.totient q := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun r : ℚ ↦ r.den) (t := Finset.Icc 1 Q) (fun r hr ↦ by
      rw [Finset.mem_coe, Finset.mem_sdiff, mem_fareyFinset] at hr
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨r.den_pos, hr.1.2⟩))]
  exact Finset.sum_congr rfl fun q hq ↦
    card_fareyFinset_sdiff_zero_filter_den_eq (Finset.mem_Icc.mp hq).2

end Rat
