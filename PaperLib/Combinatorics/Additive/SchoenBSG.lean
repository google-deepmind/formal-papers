module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

import PaperLib.Combinatorics.Additive.BalogSzemerediGowers
import PaperLib.Combinatorics.Additive.EnergySubadditivity
import PaperLib.Combinatorics.Additive.SolymosiEnergy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Schoen's Sharp $K^4$ Balog–Szemerédi–Gowers Theorem and the Balog–Wooley Energy Decomposition

This module proves Schoen's (2015) polynomial Balog–Szemerédi–Gowers theorem with sharp
fourth-power dependence `K ^ 4` on the inverse energy density `K` in any commutative group
(`CommGroup α`) and additive commutative group (`AddCommGroup α`), together with its sumset and
product-set consequence via Ruzsa's triangle inequality, the unconditional Balog–Wooley (2017)
low-energy decomposition theorem for finite subsets of `ℝ`, and concrete non-vacuity witnesses on
`ℤ` and `ℝ`.

## Main declarations

* `Finset.schoen_balog_szemeredi_gowers_div`, `Finset.schoen_balog_szemeredi_gowers_sub`:
  Schoen's `K ^ 4` Balog–Szemerédi–Gowers theorem with constant `4096` for quotient and difference
  sets in commutative groups.
* `Finset.schoen_balog_szemeredi_gowers_mul`, `Finset.schoen_balog_szemeredi_gowers_add`:
  Schoen's `K ^ 8` Balog–Szemerédi–Gowers corollary for product sets `A' * A'` and sumsets
  `A' + A'` via Ruzsa's triangle inequality (`(#(A' * A') : ℝ) ≤ (4096 * K ^ 4) ^ 2 * (#A' : ℝ)`).
* `Finset.balog_wooley_energy_decomp`: unconditional Balog–Wooley (2017) low-energy decomposition
  on `ℝ` partitioning any `A : Finset ℝ` into disjoint `B` and `C'` with
  `(E[B] : ℝ) ≤ C * (#A : ℝ) ^ ((3 : ℝ) - 1 / 25)` and
  `(Eₘ[C'] : ℝ) ≤ C * (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25)`.
* `Finset.schoen_balog_szemeredi_gowers_sub_witness_int`,
  `Finset.schoen_balog_szemeredi_gowers_add_witness_int`,
  `Finset.balog_wooley_energy_decomp_witness_int`: concrete non-vacuity witnesses on `ℤ` and `ℝ`.
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Finset

/-! ### Quotient-Slice Double Counting and Schoen's $K^4$ BSG Theorem -/

section SchoenBSG

variable {α : Type*} [CommGroup α] [DecidableEq α]

@[to_additive]
private def divSlice (A : Finset α) (x : α) : Finset α :=
  {a ∈ A | a / x ∈ A}

@[to_additive]
private lemma card_divSlice_eq_convolution_inv (A : Finset α) (x : α) :
    #(divSlice A x) = A.convolution A⁻¹ x := by
  rw [← card_div_eq]
  refine card_nbij' (fun a ↦ (a, a / x)) Prod.fst ?_ ?_ (fun _ _ ↦ rfl) ?_
  · intro a ha
    rw [mem_coe, divSlice, mem_filter] at ha
    rw [mem_coe, mem_filter, mem_product]
    exact ⟨⟨ha.1, ha.2⟩, div_div_cancel a x⟩
  · rintro ⟨a, b⟩ hp
    rw [mem_coe, mem_filter, mem_product] at hp
    rw [mem_coe, divSlice, mem_filter]
    refine ⟨hp.1.1, ?_⟩
    have hbx : a / x = b := by rw [← hp.2, div_div_cancel]
    exact hbx ▸ hp.1.2
  · rintro ⟨a, b⟩ hp
    rw [mem_coe, mem_filter, mem_product] at hp
    exact Prod.ext rfl (by dsimp; rw [← hp.2, div_div_cancel])

@[to_additive]
private lemma sum_card_divSlice (A : Finset α) :
    ∑ x ∈ A / A, #(divSlice A x) = #A ^ 2 := by
  simp_rw [card_divSlice_eq_convolution_inv, div_eq_mul_inv]
  rw [sum_convolution, card_inv, sq]

@[to_additive]
private lemma sum_card_divSlice_sq (A : Finset α) :
    ∑ x ∈ A / A, #(divSlice A x) ^ 2 = Eₘ[A] := by
  simp_rw [card_divSlice_eq_convolution_inv]
  exact (mulEnergy_eq_sum_sq_convolution_inv A A).symm

@[to_additive]
private noncomputable def badDivPairs (A : Finset α) (ε : ℝ) : Finset (α × α) :=
  {p ∈ A ×ˢ A | (#(divSlice A (p.1 / p.2)) : ℝ) < ε * (#A : ℝ)}

@[to_additive]
private lemma card_filter_mem_divSlice_both (A : Finset α) {a b : α} (ha : a ∈ A) (hb : b ∈ A) :
    #{x ∈ A / A | a ∈ divSlice A x ∧ b ∈ divSlice A x} = #(divSlice A (a / b)) := by
  refine card_nbij' (fun x ↦ a / x) (fun u ↦ a / u) ?_ ?_
    (fun x _ ↦ div_div_cancel a x) (fun u _ ↦ div_div_cancel a u)
  · intro x hx
    rw [mem_coe, mem_filter] at hx
    obtain ⟨_, hax, hbx⟩ := hx
    rw [divSlice, mem_filter] at hax hbx
    rw [mem_coe, divSlice, mem_filter]
    refine ⟨hax.2, ?_⟩
    have hdiv : (a / x) / (a / b) = b / x := by
      rw [div_div_div_comm, div_self', one_div, inv_div]
    exact hdiv ▸ hbx.2
  · intro u hu
    rw [mem_coe, divSlice, mem_filter] at hu
    rw [mem_coe, mem_filter]
    have hdiv : b / (a / u) = u / (a / b) := by
      rw [div_div_eq_mul_div, mul_comm, ← div_div_eq_mul_div]
    refine ⟨div_mem_div ha hu.1, ?_, ?_⟩
    · rw [divSlice, mem_filter]
      exact ⟨ha, (div_div_cancel a u).symm ▸ hu.1⟩
    · rw [divSlice, mem_filter]
      exact ⟨hb, hdiv.symm ▸ hu.2⟩

@[to_additive]
private lemma sum_card_inter_badDivPairs_le (A : Finset α) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ x ∈ A / A, (#(badDivPairs A ε ∩ (divSlice A x ×ˢ divSlice A x)) : ℝ) ≤
      ε * (#A : ℝ) ^ 3 := by
  set B := badDivPairs A ε
  have hdouble : ∑ x ∈ A / A, #(B ∩ (divSlice A x ×ˢ divSlice A x)) =
      ∑ p ∈ B, #(divSlice A (p.1 / p.2)) := by
    have h1 : ∀ x ∈ A / A, #(B ∩ (divSlice A x ×ˢ divSlice A x)) =
        #{p ∈ B | p.1 ∈ divSlice A x ∧ p.2 ∈ divSlice A x} := by
      intro x _
      congr 1
      ext ⟨a, b⟩
      simp only [mem_inter, mem_product, mem_filter]
    rw [sum_congr rfl h1]
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← sum_filter, ← card_eq_sum_ones, ← card_eq_sum_ones]
    have hpA := mem_product.1 (mem_filter.1 hp).1
    exact card_filter_mem_divSlice_both A hpA.1 hpA.2
  calc ∑ x ∈ A / A, (#(B ∩ (divSlice A x ×ˢ divSlice A x)) : ℝ)
      = ∑ p ∈ B, (#(divSlice A (p.1 / p.2)) : ℝ) := by exact_mod_cast hdouble
    _ ≤ ∑ _p ∈ B, ε * (#A : ℝ) := sum_le_sum fun _ hp ↦ (mem_filter.1 hp).2.le
    _ = (#B : ℝ) * (ε * (#A : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (#(A ×ˢ A) : ℝ) * (ε * (#A : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_le_card (filter_subset _ _)
    _ = ε * (#A : ℝ) ^ 3 := by rw [card_product, Nat.cast_mul]; ring

@[to_additive]
private lemma card_badDivPairs_inter_eq_sum (A X : Finset α) (ε : ℝ) :
    ∑ a ∈ X, #{c ∈ X | (a, c) ∈ badDivPairs A ε} =
      #(badDivPairs A ε ∩ (X ×ˢ X)) := by
  have h1 : ∀ a ∈ X, #{c ∈ X | (a, c) ∈ badDivPairs A ε} =
      #{p ∈ badDivPairs A ε ∩ (X ×ˢ X) | p.1 = a} := by
    intro a ha
    refine card_nbij' (fun c ↦ (a, c)) Prod.snd ?_ ?_ (fun _ _ ↦ rfl) ?_
    · intro c hc
      rw [mem_coe, mem_filter] at hc ⊢
      exact ⟨mem_inter.2 ⟨hc.2, mem_product.2 ⟨ha, hc.1⟩⟩, rfl⟩
    · intro p hp
      rw [mem_coe, mem_filter] at hp ⊢
      have hp' := mem_inter.1 hp.1
      exact ⟨(mem_product.1 hp'.2).2, hp.2 ▸ hp'.1⟩
    · intro p hp
      rw [mem_coe, mem_filter] at hp
      exact Prod.ext hp.2.symm rfl
  rw [sum_congr rfl h1, sum_card_fiberwise_eq_card_filter, filter_eq_self.2]
  exact fun p hp ↦ (mem_product.1 (mem_inter.1 hp).2).1

@[to_additive]
private lemma exists_good_divSlice {A : Finset α} {K : ℝ} (hK : 1 ≤ K) (hA : A.Nonempty)
    (hE : (#A : ℝ) ^ 3 / K ≤ (Eₘ[A] : ℝ)) :
    ∃ X ⊆ A,
      (#A : ℝ) / (2 * K) ≤ (#X : ℝ) ∧
      8 * (#(badDivPairs A (1 / (16 * K)) ∩ (X ×ˢ X)) : ℝ) ≤ (#X : ℝ) ^ 2 := by
  have hKpos : 0 < K := by linarith
  set ε : ℝ := 1 / (16 * K)
  have hε_pos : 0 < ε := by positivity
  set B := badDivPairs A ε
  have hdiv_ne : (A / A).Nonempty := hA.div hA
  have hsum1 : ∑ x ∈ A / A, (#(divSlice A x) : ℝ) = (#A : ℝ) ^ 2 := by
    exact_mod_cast sum_card_divSlice A
  have hsum2 : ∑ x ∈ A / A, (#(divSlice A x) : ℝ) ^ 2 = (Eₘ[A] : ℝ) := by
    exact_mod_cast sum_card_divSlice_sq A
  have hbad_sum := sum_card_inter_badDivPairs_le A hε_pos.le
  have havg : ∑ x ∈ A / A, ((#A : ℝ) / (2 * K) * (#(divSlice A x) : ℝ)) ≤
      ∑ x ∈ A / A, ((#(divSlice A x) : ℝ) ^ 2 -
        8 * (#(B ∩ (divSlice A x ×ˢ divSlice A x)) : ℝ)) := by
    rw [← mul_sum, hsum1, sum_sub_distrib, hsum2, ← mul_sum]
    have h8 : 8 * (ε * (#A : ℝ) ^ 3) = (#A : ℝ) ^ 3 / (2 * K) := by
      dsimp [ε]; ring
    have hsub : (#A : ℝ) ^ 3 / K - (#A : ℝ) ^ 3 / (2 * K) =
        (#A : ℝ) / (2 * K) * (#A : ℝ) ^ 2 := by
      field_simp [hKpos.ne']
      ring
    linarith
  obtain ⟨x₀, hx₀_mem, hx₀⟩ := exists_le_of_sum_le hdiv_ne havg
  set X := divSlice A x₀
  have hX_pos_nat : 0 < #X := by
    rw [card_divSlice_eq_convolution_inv, convolution_pos, ← div_eq_mul_inv]
    exact hx₀_mem
  have hXpos : (0 : ℝ) < #X := Nat.cast_pos.2 hX_pos_nat
  have hbad_nonneg : (0 : ℝ) ≤ #(B ∩ (X ×ˢ X)) := Nat.cast_nonneg _
  have hX_lb : (#A : ℝ) / (2 * K) ≤ (#X : ℝ) := by nlinarith
  have hbad_X : 8 * (#(B ∩ (X ×ˢ X)) : ℝ) ≤ (#X : ℝ) ^ 2 := by
    have : 0 ≤ (#A : ℝ) / (2 * K) * (#X : ℝ) := by positivity
    linarith
  exact ⟨X, filter_subset _ _, hX_lb, hbad_X⟩

@[to_additive]
private lemma card_sdiff_le_half_of_badDiv_bound {A X : Finset α} {ε : ℝ}
    (hbad_X : 8 * (#(badDivPairs A ε ∩ (X ×ˢ X)) : ℝ) ≤ (#X : ℝ) ^ 2) :
    (#X : ℝ) / 2 ≤
      (#{a ∈ X | 4 * (#{c ∈ X | (a, c) ∈ badDivPairs A ε} : ℝ) ≤ (#X : ℝ)} : ℝ) := by
  set B := badDivPairs A ε
  set A' := {a ∈ X | 4 * (#{c ∈ X | (a, c) ∈ B} : ℝ) ≤ (#X : ℝ)}
  have hA'X : A' ⊆ X := filter_subset _ _
  have hsdiff_lt : (#(X \ A') : ℝ) ≤ (#X : ℝ) / 2 := by
    by_contra! hgt
    have hsdiff_le : (#(X \ A') : ℝ) ≤ #X := by exact_mod_cast card_le_card sdiff_subset
    have hXpos : (0 : ℝ) < #X := by
      have h0 : (0 : ℝ) ≤ #(X \ A') := Nat.cast_nonneg _
      linarith
    have hmarkov : (#X : ℝ) / 4 * (#(X \ A') : ℝ) < (#(B ∩ (X ×ˢ X)) : ℝ) := by
      have hne_sdiff : (X \ A').Nonempty := by
        rw [← card_pos, ← @Nat.cast_pos ℝ]; linarith
      calc (#X : ℝ) / 4 * (#(X \ A') : ℝ)
          = ∑ _a ∈ X \ A', (#X : ℝ) / 4 := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ < ∑ a ∈ X \ A', (#{c ∈ X | (a, c) ∈ B} : ℝ) := by
            refine sum_lt_sum_of_nonempty hne_sdiff fun a ha ↦ ?_
            rw [mem_sdiff, mem_filter, not_and, not_le] at ha
            have := ha.2 ha.1
            linarith
        _ ≤ ∑ a ∈ X, (#{c ∈ X | (a, c) ∈ B} : ℝ) :=
            sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
        _ = (#(B ∩ (X ×ˢ X)) : ℝ) := by exact_mod_cast card_badDivPairs_inter_eq_sum A X ε
    nlinarith
  have hpart : (#(X \ A') : ℝ) + (#A' : ℝ) = (#X : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hA'X
  linarith

@[to_additive]
private lemma card_div_mul_slice_sq_le {A X A' : Finset α} {ε : ℝ} (hε : 0 ≤ ε)
    (hXA : X ⊆ A) (hA'X : A' ⊆ X)
    (hA'_deg : ∀ a ∈ A', 4 * (#{c ∈ X | (a, c) ∈ badDivPairs A ε} : ℝ) ≤ (#X : ℝ)) :
    (#(A' / A') : ℝ) * ((#X : ℝ) / 2 * (ε * (#A : ℝ)) ^ 2) ≤ (#A : ℝ) ^ 4 := by
  set B := badDivPairs A ε
  have hA'A : A' ⊆ A := hA'X.trans hXA
  have hfiber : ∀ d ∈ A' / A',
      (#X : ℝ) / 2 * (ε * (#A : ℝ)) ^ 2 ≤
        #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | (q.1.1 / q.1.2) / (q.2.1 / q.2.2) = d} := by
    intro d hd
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_div.1 hd
    set U₁ := {c ∈ X | (a₁, c) ∈ B}
    set U₂ := {c ∈ X | (a₂, c) ∈ B}
    have hU₁ : 4 * (#U₁ : ℝ) ≤ (#X : ℝ) := hA'_deg a₁ ha₁
    have hU₂ : 4 * (#U₂ : ℝ) ≤ (#X : ℝ) := hA'_deg a₂ ha₂
    set R := X \ (U₁ ∪ U₂)
    have hR_lb : (#X : ℝ) / 2 ≤ (#R : ℝ) := by
      have hunion : (#(U₁ ∪ U₂) : ℝ) ≤ (#U₁ : ℝ) + (#U₂ : ℝ) := by
        exact_mod_cast card_union_le U₁ U₂
      have hsdiff : (#X : ℝ) ≤ (#R : ℝ) + (#(U₁ ∪ U₂) : ℝ) := by
        have hle : #X ≤ #R + #(U₁ ∪ U₂) :=
          card_sdiff_add_card X (U₁ ∪ U₂) ▸ card_le_card subset_union_left
        exact_mod_cast hle
      linarith
    set S := R.biUnion fun c ↦
      ({c} : Finset α) ×ˢ (divSlice A (a₁ / c) ×ˢ divSlice A (a₂ / c))
    have hS_lb : (#X : ℝ) / 2 * (ε * (#A : ℝ)) ^ 2 ≤ (#S : ℝ) := by
      have hdisj : (R : Set α).PairwiseDisjoint
          (fun c ↦ ({c} : Finset α) ×ˢ (divSlice A (a₁ / c) ×ˢ divSlice A (a₂ / c))) := by
        intro c₁ _ c₂ _ hne
        simp only [Function.onFun, disjoint_left, mem_product, mem_singleton]
        rintro ⟨_, _, _⟩ ⟨rfl, _⟩ ⟨h, _⟩
        exact hne h
      have hS_eq : (#S : ℝ) =
          ∑ c ∈ R, (#(divSlice A (a₁ / c)) : ℝ) * (#(divSlice A (a₂ / c)) : ℝ) := by
        rw [card_biUnion hdisj, Nat.cast_sum]
        exact sum_congr rfl fun _ _ ↦ by simp [card_product]
      rw [hS_eq]
      calc (#X : ℝ) / 2 * (ε * (#A : ℝ)) ^ 2
          ≤ (#R : ℝ) * (ε * (#A : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hR_lb (sq_nonneg _)
        _ = ∑ _c ∈ R, (ε * (#A : ℝ)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ R, (#(divSlice A (a₁ / c)) : ℝ) * (#(divSlice A (a₂ / c)) : ℝ) := by
            refine sum_le_sum fun c hc ↦ ?_
            rw [mem_sdiff, mem_union, not_or] at hc
            obtain ⟨hcX, hc₁, hc₂⟩ := hc
            have h1 : ε * (#A : ℝ) ≤ (#(divSlice A (a₁ / c)) : ℝ) := by
              rw [mem_filter, not_and] at hc₁
              have hnb := hc₁ hcX
              change (a₁, c) ∉ badDivPairs A ε at hnb
              rw [badDivPairs, mem_filter, mem_product, not_and, not_lt] at hnb
              exact hnb ⟨hA'A ha₁, hXA hcX⟩
            have h2 : ε * (#A : ℝ) ≤ (#(divSlice A (a₂ / c)) : ℝ) := by
              rw [mem_filter, not_and] at hc₂
              have hnb := hc₂ hcX
              change (a₂, c) ∉ badDivPairs A ε at hnb
              rw [badDivPairs, mem_filter, mem_product, not_and, not_lt] at hnb
              exact hnb ⟨hA'A ha₂, hXA hcX⟩
            exact sq (ε * (#A : ℝ)) ▸ mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
    have hinj : #S ≤
        #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | (q.1.1 / q.1.2) / (q.2.1 / q.2.2) = a₁ / a₂} := by
      refine card_le_card_of_injOn
        (fun t ↦ ((t.2.1, t.2.1 / (a₁ / t.1)), (t.2.2, t.2.2 / (a₂ / t.1)))) ?_ ?_
      · rintro ⟨c, u₁, u₂⟩ ht
        rw [mem_coe, mem_biUnion] at ht
        obtain ⟨c', _, ht⟩ := ht
        rw [mem_product, mem_singleton, mem_product] at ht
        obtain ⟨rfl, hu₁, hu₂⟩ := ht
        rw [divSlice, mem_filter] at hu₁ hu₂
        rw [mem_coe, mem_filter, mem_product, mem_product, mem_product]
        refine ⟨⟨⟨hu₁.1, hu₁.2⟩, hu₂.1, hu₂.2⟩, ?_⟩
        rw [div_div_cancel, div_div_cancel, div_div_div_cancel_right]
      · rintro ⟨c₁, u₁, u₂⟩ _ ⟨c₂, v₁, v₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, h1⟩, rfl, h2⟩ := h
        have hdiv : a₁ / c₁ = a₁ / c₂ := by
          calc a₁ / c₁ = u₁ / (u₁ / (a₁ / c₁)) := (div_div_cancel u₁ (a₁ / c₁)).symm
            _ = u₁ / (u₁ / (a₁ / c₂)) := by rw [h1]
            _ = a₁ / c₂ := div_div_cancel u₁ (a₁ / c₂)
        have hc : c₁ = c₂ := by
          calc c₁ = a₁ / (a₁ / c₁) := (div_div_cancel a₁ c₁).symm
            _ = a₁ / (a₁ / c₂) := by rw [hdiv]
            _ = c₂ := div_div_cancel a₁ c₂
        subst hc
        rfl
    exact hS_lb.trans (by exact_mod_cast hinj)
  calc (#(A' / A') : ℝ) * ((#X : ℝ) / 2 * (ε * (#A : ℝ)) ^ 2)
      = ∑ _d ∈ A' / A', (#X : ℝ) / 2 * (ε * (#A : ℝ)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ A' / A',
          (#{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | (q.1.1 / q.1.2) / (q.2.1 / q.2.2) = d} : ℝ) :=
        sum_le_sum hfiber
    _ = (#{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
          (q.1.1 / q.1.2) / (q.2.1 / q.2.2) ∈ A' / A'} : ℝ) := by
        exact_mod_cast sum_card_fiberwise_eq_card_filter ..
    _ ≤ (#((A ×ˢ A) ×ˢ (A ×ˢ A)) : ℝ) := by exact_mod_cast card_le_card (filter_subset _ _)
    _ = (#A : ℝ) ^ 4 := by simp only [card_product, Nat.cast_mul]; ring

/-- **Schoen's (2015) $K^4$ Balog–Szemerédi–Gowers theorem (quotient form)**. In a commutative
group `α`, if a nonempty finite subset `A : Finset α` and `K : ℝ` with `1 ≤ K` satisfy
`(#A : ℝ) ^ 3 / K ≤ (Eₘ[A] : ℝ)`, then there exists a subset `A' ⊆ A` such that
`(#A : ℝ) / (4 * K) ≤ (#A' : ℝ)` and `(#(A' / A') : ℝ) ≤ 4096 * K ^ 4 * (#A' : ℝ)`. -/
@[to_additive
/-- **Schoen's (2015) $K^4$ Balog–Szemerédi–Gowers theorem (difference form)**. In an additive
commutative group `α`, if a nonempty finite subset `A : Finset α` and `K : ℝ` with `1 ≤ K` satisfy
`(#A : ℝ) ^ 3 / K ≤ (E[A] : ℝ)`, then there exists a subset `A' ⊆ A` such that
`(#A : ℝ) / (4 * K) ≤ (#A' : ℝ)` and `(#(A' - A') : ℝ) ≤ 4096 * K ^ 4 * (#A' : ℝ)`. -/]
theorem schoen_balog_szemeredi_gowers_div {A : Finset α} {K : ℝ} (hK : 1 ≤ K) (hA : A.Nonempty)
    (hE : (#A : ℝ) ^ 3 / K ≤ (Eₘ[A] : ℝ)) :
    ∃ A' : Finset α, A' ⊆ A ∧
      (#A : ℝ) / (4 * K) ≤ (#A' : ℝ) ∧
      (#(A' / A') : ℝ) ≤ 4096 * K ^ 4 * (#A' : ℝ) := by
  have hKpos : 0 < K := by linarith
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  set ε : ℝ := 1 / (16 * K)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨X, hXA, hX_lb, hbad_X⟩ := exists_good_divSlice hK hA hE
  have hXpos : (0 : ℝ) < #X := lt_of_lt_of_le (by positivity) hX_lb
  set A' := {a ∈ X | 4 * (#{c ∈ X | (a, c) ∈ badDivPairs A ε} : ℝ) ≤ (#X : ℝ)}
  have hA'X : A' ⊆ X := filter_subset _ _
  have hA'A : A' ⊆ A := hA'X.trans hXA
  have hA'_X : (#X : ℝ) / 2 ≤ (#A' : ℝ) := card_sdiff_le_half_of_badDiv_bound hbad_X
  have hA'_lb : (#A : ℝ) / (4 * K) ≤ (#A' : ℝ) := by
    have hhalf : (#A : ℝ) / (4 * K) = ((#A : ℝ) / (2 * K)) / 2 := by ring
    linarith
  have hcount : (#(A' / A') : ℝ) * ((#X : ℝ) / 2 * (ε * (#A : ℝ)) ^ 2) ≤ (#A : ℝ) ^ 4 :=
    card_div_mul_slice_sq_le hε_pos.le hXA hA'X fun _ ha ↦ (mem_filter.1 ha).2
  have hX_cube : (#A : ℝ) ≤ 2 * K * (#X : ℝ) := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * K)).1 hX_lb
    linarith
  have hA4 : (#A : ℝ) ^ 4 ≤ 2 * K * (#X : ℝ) * (#A : ℝ) ^ 3 := by
    calc (#A : ℝ) ^ 4 = (#A : ℝ) * (#A : ℝ) ^ 3 := by ring
      _ ≤ (2 * K * (#X : ℝ)) * (#A : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hX_cube (by positivity)
  have hlhs : (#(A' / A') : ℝ) * ((#X : ℝ) * (#A : ℝ) ^ 2 / (512 * K ^ 2)) =
      (#(A' / A') : ℝ) * ((#X : ℝ) / 2 * (ε * (#A : ℝ)) ^ 2) := by
    dsimp [ε]; ring
  have h1 : (#(A' / A') : ℝ) * ((#X : ℝ) * (#A : ℝ) ^ 2) ≤
      1024 * K ^ 3 * (#X : ℝ) * (#A : ℝ) ^ 3 := by
    have hc' : (#(A' / A') : ℝ) * ((#X : ℝ) * (#A : ℝ) ^ 2 / (512 * K ^ 2)) ≤
        2 * K * (#X : ℝ) * (#A : ℝ) ^ 3 := by linarith
    have hm := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 512 * K ^ 2)
    have hsimp1 : (#(A' / A') : ℝ) * ((#X : ℝ) * (#A : ℝ) ^ 2 / (512 * K ^ 2)) * (512 * K ^ 2) =
        (#(A' / A') : ℝ) * ((#X : ℝ) * (#A : ℝ) ^ 2) := by
      field_simp [hKpos.ne']
    rw [hsimp1] at hm
    linarith
  have h2 : (#(A' / A') : ℝ) * ((#X : ℝ) * (#A : ℝ) ^ 2) ≤
      2048 * K ^ 4 * (#X : ℝ) ^ 2 * (#A : ℝ) ^ 2 := by
    calc (#(A' / A') : ℝ) * ((#X : ℝ) * (#A : ℝ) ^ 2)
        ≤ 1024 * K ^ 3 * (#X : ℝ) * (#A : ℝ) ^ 3 := h1
      _ = 1024 * K ^ 3 * (#X : ℝ) * (#A : ℝ) ^ 2 * (#A : ℝ) := by ring
      _ ≤ 1024 * K ^ 3 * (#X : ℝ) * (#A : ℝ) ^ 2 * (2 * K * (#X : ℝ)) :=
          mul_le_mul_of_nonneg_left hX_cube (by positivity)
      _ = 2048 * K ^ 4 * (#X : ℝ) ^ 2 * (#A : ℝ) ^ 2 := by ring
  have hdiv_X : (#(A' / A') : ℝ) ≤ 2048 * K ^ 4 * (#X : ℝ) := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (#X : ℝ) * (#A : ℝ) ^ 2)
    linarith
  have hdiv_bound : (#(A' / A') : ℝ) ≤ 4096 * K ^ 4 * (#A' : ℝ) := by
    have hX_le_2A' : (#X : ℝ) ≤ 2 * (#A' : ℝ) := by linarith
    calc (#(A' / A') : ℝ) ≤ 2048 * K ^ 4 * (#X : ℝ) := hdiv_X
      _ ≤ 2048 * K ^ 4 * (2 * (#A' : ℝ)) :=
          mul_le_mul_of_nonneg_left hX_le_2A' (by positivity)
      _ = 4096 * K ^ 4 * (#A' : ℝ) := by ring
  exact ⟨A', hA'A, hA'_lb, hdiv_bound⟩

/-- **Schoen's (2015) Balog–Szemerédi–Gowers theorem (product-set form)**. In a commutative
group `α`, if a nonempty finite subset `A : Finset α` and `K : ℝ` with `1 ≤ K` satisfy
`(#A : ℝ) ^ 3 / K ≤ (Eₘ[A] : ℝ)`, then there exists a subset `A' ⊆ A` such that
`(#A : ℝ) / (4 * K) ≤ (#A' : ℝ)` and `(#(A' * A') : ℝ) ≤ (4096 * K ^ 4) ^ 2 * (#A' : ℝ)`. -/
@[to_additive
/-- **Schoen's (2015) Balog–Szemerédi–Gowers theorem (sumset form)**. In an additive commutative
group `α`, if a nonempty finite subset `A : Finset α` and `K : ℝ` with `1 ≤ K` satisfy
`(#A : ℝ) ^ 3 / K ≤ (E[A] : ℝ)`, then there exists a subset `A' ⊆ A` such that
`(#A : ℝ) / (4 * K) ≤ (#A' : ℝ)` and `(#(A' + A') : ℝ) ≤ (4096 * K ^ 4) ^ 2 * (#A' : ℝ)`. -/]
theorem schoen_balog_szemeredi_gowers_mul {A : Finset α} {K : ℝ} (hK : 1 ≤ K) (hA : A.Nonempty)
    (hE : (#A : ℝ) ^ 3 / K ≤ (Eₘ[A] : ℝ)) :
    ∃ A' : Finset α, A' ⊆ A ∧
      (#A : ℝ) / (4 * K) ≤ (#A' : ℝ) ∧
      (#(A' * A') : ℝ) ≤ (4096 * K ^ 4) ^ 2 * (#A' : ℝ) := by
  obtain ⟨A', hA'A, hA'_lb, hdiv⟩ := schoen_balog_szemeredi_gowers_div hK hA hE
  have hKpos : 0 < K := by linarith
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hA'pos : (0 : ℝ) < #A' := lt_of_lt_of_le (by positivity) hA'_lb
  have hruzsa : (#(A' * A') : ℝ) * (#A' : ℝ) ≤ (#(A' / A') : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast ruzsa_triangle_inequality_mul_div_div A' A' A'
  have hsq : (#(A' / A') : ℝ) ^ 2 ≤ ((4096 * K ^ 4) * (#A' : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2
  have hmul : (#(A' * A') : ℝ) ≤ (4096 * K ^ 4) ^ 2 * (#A' : ℝ) := by
    refine le_of_mul_le_mul_right ?_ hA'pos
    calc (#(A' * A') : ℝ) * (#A' : ℝ)
        ≤ ((4096 * K ^ 4) * (#A' : ℝ)) ^ 2 := hruzsa.trans hsq
      _ = ((4096 * K ^ 4) ^ 2 * (#A' : ℝ)) * (#A' : ℝ) := by ring
  exact ⟨A', hA'A, hA'_lb, hmul⟩

end SchoenBSG

/-! ### Unconditional Balog–Wooley (2017) Low-Energy Decomposition on `ℝ` -/

section BalogWooley

private lemma addEnergy_le_card_cube {α : Type*} [AddGroup α] [DecidableEq α] (S : Finset α) :
    E[S] ≤ #S ^ 3 := by
  have hsum : E[S] = ∑ x ∈ S + S, S.addConvolution S x ^ 2 :=
    addEnergy_eq_sum_sq_addConvolution S S
  rw [hsum]
  calc ∑ x ∈ S + S, S.addConvolution S x ^ 2
      ≤ ∑ x ∈ S + S, #S * S.addConvolution S x := by
        refine sum_le_sum fun x _ ↦ ?_
        rw [sq, mul_comm (S.addConvolution S x)]
        exact Nat.mul_le_mul_right _ addConvolution_le_card_left
    _ = #S * ∑ x ∈ S + S, S.addConvolution S x := (mul_sum ..).symm
    _ = #S * (#S * #S) := by rw [sum_addConvolution]
    _ = #S ^ 3 := by ring

private lemma balog_wooley_extraction (A : Finset ℝ) :
    ∀ n : ℕ, ∀ R : Finset ℝ, #R ≤ n → R ⊆ A →
      ∃ (B : Finset ℝ) (m : ℕ) (P : Fin m → Finset ℝ),
        B ⊆ R ∧
        (E[B] : ℝ) ≤ (#A : ℝ) ^ ((3 : ℝ) - 1 / 25) ∧
        ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint P ∧
        Disjoint B (univ.biUnion P) ∧
        B ∪ univ.biUnion P = R ∧
        ∀ i : Fin m,
          (#A : ℝ) ^ ((71 : ℝ) / 75) / 4 ≤ (#(P i) : ℝ) ∧
          (Eₘ[P i] : ℝ) ≤
            (84 / Real.log 2) * ((4096 : ℝ) ^ 2) ^ 2 * (#A : ℝ) ^ ((16 : ℝ) / 25) *
              (#(P i) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro R hR_card _
    have hR0 : R = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hR_card)
    subst hR0
    refine ⟨∅, 0, Fin.elim0, Subset.rfl, ?_, ?_, ?_, by simp, fun i ↦ i.elim0⟩
    · simp only [addEnergy_empty_left, Nat.cast_zero]
      positivity
    · intro i _
      exact i.elim0
    · simp
  | succ n ih =>
    intro R hR_card hRA
    by_cases hlow : (E[R] : ℝ) ≤ (#A : ℝ) ^ ((3 : ℝ) - 1 / 25)
    · refine ⟨R, 0, Fin.elim0, Subset.rfl, hlow, ?_, ?_, by simp, fun i ↦ i.elim0⟩
      · intro i _
        exact i.elim0
      · simp
    · push Not at hlow
      have hER_pos : (0 : ℝ) < (E[R] : ℝ) := lt_of_le_of_lt (by positivity) hlow
      have hER_nat_pos : 0 < E[R] := Nat.cast_pos.1 hER_pos
      have hR_ne : R.Nonempty := addEnergy_self_pos_iff.1 hER_nat_pos
      have hA_ne : A.Nonempty := hR_ne.mono hRA
      have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.2 hA_ne.card_pos
      have hA_one : (1 : ℝ) ≤ #A := by exact_mod_cast hA_ne.card_pos
      have hR_le_A : (#R : ℝ) ≤ #A := by exact_mod_cast card_le_card hRA
      have hER_le_R3 : (E[R] : ℝ) ≤ (#R : ℝ) ^ 3 := by exact_mod_cast addEnergy_le_card_cube R
      set K : ℝ := (#A : ℝ) ^ ((1 : ℝ) / 25)
      have hK_ge_one : 1 ≤ K := by
        calc (1 : ℝ) = (#A : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
          _ ≤ (#A : ℝ) ^ ((1 : ℝ) / 25) :=
              Real.rpow_le_rpow_of_exponent_le hA_one (by norm_num)
      have hK_pos : 0 < K := by linarith
      have hA_split : (#A : ℝ) ^ ((3 : ℝ) - 1 / 25) = (#A : ℝ) ^ 3 / K := by
        dsimp [K]
        rw [Real.rpow_sub hA_pos, Real.rpow_ofNat]
      have hR3_div_K : (#R : ℝ) ^ 3 / K ≤ (E[R] : ℝ) := by
        have h1 : (#R : ℝ) ^ 3 / K ≤ (#A : ℝ) ^ 3 / K :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le_A 3) hK_pos.le
        linarith
      obtain ⟨Q, hQR, hQ_lb_R, hQ_add⟩ :=
        schoen_balog_szemeredi_gowers_add hK_ge_one hR_ne hR3_div_K
      have hR_lb : (#A : ℝ) ^ ((74 : ℝ) / 75) ≤ (#R : ℝ) := by
        have hcube : (#A : ℝ) ^ ((3 : ℝ) - 1 / 25) < (#R : ℝ) ^ 3 := hlow.trans_le hER_le_R3
        have hrpow_eq : ((#A : ℝ) ^ ((74 : ℝ) / 75)) ^ 3 = (#A : ℝ) ^ ((3 : ℝ) - 1 / 25) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
          norm_num
        by_contra! hlt
        have : (#R : ℝ) ^ 3 < ((#A : ℝ) ^ ((74 : ℝ) / 75)) ^ 3 :=
          pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num)
        linarith
      have hQ_lb_A : (#A : ℝ) ^ ((71 : ℝ) / 75) / 4 ≤ (#Q : ℝ) := by
        have hexp : (#A : ℝ) ^ ((74 : ℝ) / 75) / K = (#A : ℝ) ^ ((71 : ℝ) / 75) := by
          dsimp [K]
          rw [← Real.rpow_sub hA_pos]
          norm_num
        calc (#A : ℝ) ^ ((71 : ℝ) / 75) / 4
            = ((#A : ℝ) ^ ((74 : ℝ) / 75) / K) / 4 := by rw [hexp]
          _ = (#A : ℝ) ^ ((74 : ℝ) / 75) / (4 * K) := by ring
          _ ≤ (#R : ℝ) / (4 * K) :=
              div_le_div_of_nonneg_right hR_lb (by positivity)
          _ ≤ (#Q : ℝ) := hQ_lb_R
      have hQ_pos_real : (0 : ℝ) < #Q := lt_of_lt_of_le (by positivity) hQ_lb_A
      have hQ_ne : Q.Nonempty := card_pos.1 (Nat.cast_pos.1 hQ_pos_real)
      have hQ_le_A : #Q ≤ #A := card_le_card (hQR.trans hRA)
      have hQ_mulE : (Eₘ[Q] : ℝ) ≤
          (84 / Real.log 2) * ((4096 : ℝ) ^ 2) ^ 2 * (#A : ℝ) ^ ((16 : ℝ) / 25) *
            (#Q : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) := by
        have hsol := solymosi_mulEnergy_le_doubling hQ_ne hQ_add
        have hlog_mono : Real.log (2 * (#Q : ℝ)) ≤ Real.log (2 * (#A : ℝ)) := by
          refine Real.log_le_log (by positivity) ?_
          have : (#Q : ℝ) ≤ #A := by exact_mod_cast hQ_le_A
          linarith
        have hlog_nonneg : 0 ≤ Real.log (2 * (#Q : ℝ)) := by
          refine Real.log_nonneg ?_
          have : (1 : ℝ) ≤ #Q := by exact_mod_cast hQ_ne.card_pos
          linarith
        have hK16 : ((4096 * K ^ 4) ^ 2) ^ 2 =
            ((4096 : ℝ) ^ 2) ^ 2 * (#A : ℝ) ^ ((16 : ℝ) / 25) := by
          have halg : ((4096 * K ^ 4) ^ 2) ^ 2 = ((4096 : ℝ) ^ 2) ^ 2 * K ^ 16 := by ring
          have hpow16 : K ^ 16 = (#A : ℝ) ^ ((16 : ℝ) / 25) := by
            dsimp [K]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
            norm_num
          rw [halg, hpow16]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        calc (Eₘ[Q] : ℝ)
            ≤ (84 / Real.log 2) * ((4096 * K ^ 4) ^ 2) ^ 2 * (#Q : ℝ) ^ 2 *
                Real.log (2 * (#Q : ℝ)) := hsol
          _ = (84 / Real.log 2) * ((4096 : ℝ) ^ 2) ^ 2 * (#A : ℝ) ^ ((16 : ℝ) / 25) *
                (#Q : ℝ) ^ 2 * Real.log (2 * (#Q : ℝ)) := by rw [hK16]; ring
          _ ≤ (84 / Real.log 2) * ((4096 : ℝ) ^ 2) ^ 2 * (#A : ℝ) ^ ((16 : ℝ) / 25) *
                (#Q : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) := by gcongr
      have hsdiff_card : #(R \ Q) ≤ n := by
        have hposQ : 0 < #Q := hQ_ne.card_pos
        have heq := card_sdiff_add_card_eq_card hQR
        omega
      obtain ⟨B, m, P, hB_sub, hEB, hP_disj, hBP_disj, hBP_union, hP_props⟩ :=
        ih (R \ Q) hsdiff_card (sdiff_subset.trans hRA)
      let P' : Fin (m + 1) → Finset ℝ := Fin.cons Q P
      have hQ_disj_sdiff : Disjoint Q (R \ Q) := disjoint_sdiff_self_right
      have hP_sub_sdiff : univ.biUnion P ⊆ R \ Q := by
        rw [← hBP_union]
        exact subset_union_right
      have hB_disj_Q : Disjoint B Q :=
        Disjoint.mono hB_sub Subset.rfl hQ_disj_sdiff.symm
      have hP_disj_Q : ∀ i : Fin m, Disjoint (P i) Q := fun i ↦
        Disjoint.mono ((subset_biUnion_of_mem P (mem_univ i)).trans hP_sub_sdiff)
          Subset.rfl hQ_disj_sdiff.symm
      have hP'_disj : ((univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint P' := by
        intro i _ j _
        refine Fin.cases (motive := fun i ↦ ∀ j : Fin (m + 1), i ≠ j → Disjoint (P' i) (P' j))
          ?_ ?_ i j
        · intro j
          refine Fin.cases (motive := fun j ↦ (0 : Fin (m + 1)) ≠ j → Disjoint (P' 0) (P' j))
            ?_ ?_ j
          · intro hij
            exact (hij rfl).elim
          · intro j' _
            simpa only [P', Fin.cons_zero, Fin.cons_succ] using (hP_disj_Q j').symm
        · intro i' j
          refine Fin.cases (motive := fun j ↦ i'.succ ≠ j → Disjoint (P' i'.succ) (P' j))
            ?_ ?_ j
          · intro _
            simpa only [P', Fin.cons_zero, Fin.cons_succ] using hP_disj_Q i'
          · intro j' hij
            have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
            simpa only [P', Fin.cons_succ] using
              hP_disj (mem_coe.2 (mem_univ i')) (mem_coe.2 (mem_univ j')) hij'
      have hbiUnion_P' : univ.biUnion P' = Q ∪ univ.biUnion P := by
        ext x
        simp only [mem_biUnion, mem_univ, true_and, mem_union, Fin.exists_fin_succ, P',
          Fin.cons_zero, Fin.cons_succ]
      refine ⟨B, m + 1, P', hB_sub.trans sdiff_subset, hEB, hP'_disj, ?_, ?_, ?_⟩
      · rw [hbiUnion_P', disjoint_union_right]
        exact ⟨hB_disj_Q, hBP_disj⟩
      · rw [hbiUnion_P', ← union_assoc, union_comm B Q, union_assoc, hBP_union,
          union_sdiff_of_subset hQR]
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa [P'] using And.intro hQ_lb_A hQ_mulE
        · intro i'
          simpa [P'] using hP_props i'

private lemma mulEnergy_image_units_val {α : Type*} [DecidableEq α] [CommGroupWithZero α]
    (U : Finset αˣ) : Eₘ[U.image (Units.val : αˣ → α)] = Eₘ[U] := by
  rw [mulEnergy, mulEnergy]
  symm
  refine card_bij
    (fun (x : (αˣ × αˣ) × αˣ × αˣ) _ ↦
      ((Units.val x.1.1, Units.val x.1.2), (Units.val x.2.1, Units.val x.2.2)))
    ?_ ?_ ?_
  · rintro ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩ hx
    simp only [mem_filter, mem_product, mem_image] at hx ⊢
    refine ⟨⟨⟨⟨u₁, hx.1.1.1, rfl⟩, ⟨u₂, hx.1.1.2, rfl⟩⟩,
      ⟨v₁, hx.1.2.1, rfl⟩, ⟨v₂, hx.1.2.2, rfl⟩⟩, ?_⟩
    exact_mod_cast congrArg (Units.val : αˣ → α) hx.2
  · rintro ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩ _ ⟨⟨u₁', u₂'⟩, ⟨v₁', v₂'⟩⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (Units.ext h.1.1) (Units.ext h.1.2))
      (Prod.ext (Units.ext h.2.1) (Units.ext h.2.2))
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hx
    simp only [mem_filter, mem_product, mem_image] at hx
    obtain ⟨⟨⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, rfl⟩⟩, ⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩, heq⟩ := hx
    refine ⟨((u₁, u₂), (v₁, v₂)), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    refine ⟨⟨⟨hu₁, hu₂⟩, hv₁, hv₂⟩, Units.ext ?_⟩
    simpa [Units.val_mul] using heq

private lemma balog_wooley_combine_pieces {A C' : Finset ℝ} {m : ℕ} {P : Fin m → Finset ℝ}
    {c_sol : ℝ} (hc_sol : 0 < c_sol) (hC'_ne : C'.Nonempty) (hC'_sub_A : C' ⊆ A)
    (hP_disj : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint P)
    (hC'_def : C' = univ.biUnion P)
    (hP_lb : ∀ i : Fin m, (#A : ℝ) ^ ((71 : ℝ) / 75) / 4 ≤ (#(P i) : ℝ))
    (hP_mulE : ∀ i : Fin m, (Eₘ[P i] : ℝ) ≤
      c_sol * (#A : ℝ) ^ ((16 : ℝ) / 25) * (#(P i) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ))) :
    (Eₘ[C'] : ℝ) ≤
      (c_sol * 16 * (75 * (2 : ℝ) ^ ((1 : ℝ) / 75)) + 4) * (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) := by
  have hC'_pos : (0 : ℝ) < #C' := Nat.cast_pos.2 hC'_ne.card_pos
  have hC'_one : (1 : ℝ) ≤ #C' := by exact_mod_cast hC'_ne.card_pos
  have hA_ne : A.Nonempty := hC'_ne.mono hC'_sub_A
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.2 hA_ne.card_pos
  have hA_one : (1 : ℝ) ≤ #A := by exact_mod_cast hA_ne.card_pos
  have hC'_le_A : (#C' : ℝ) ≤ #A := by exact_mod_cast card_le_card hC'_sub_A
  let P₀ : Fin m → Finset ℝ := fun i ↦ (P i).erase 0
  let U : Fin m → Finset ℝˣ := fun i ↦
    (P₀ i).attach.image fun x ↦ Units.mk0 x.val (mem_erase.1 x.property).1
  have hU_val : ∀ i : Fin m, (U i).image (Units.val : ℝˣ → ℝ) = P₀ i := fun i ↦ by
    ext x
    simp only [U, mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ha
    · intro hx
      exact ⟨Units.mk0 x (mem_erase.1 hx).1, ⟨x, hx, rfl⟩, rfl⟩
  have hU_disj : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint U := by
    intro i hi j hj hij
    change Disjoint (U i) (U j)
    rw [disjoint_left]
    intro u hui huj
    have h1 : (u : ℝ) ∈ P i :=
      erase_subset _ _ (hU_val i ▸ mem_image_of_mem (Units.val : ℝˣ → ℝ) hui)
    have h2 : (u : ℝ) ∈ P j :=
      erase_subset _ _ (hU_val j ▸ mem_image_of_mem (Units.val : ℝˣ → ℝ) huj)
    exact disjoint_left.1 (hP_disj hi hj hij) h1 h2
  have herase_val : (univ.disjiUnion U hU_disj).image (Units.val : ℝˣ → ℝ) = C'.erase 0 := by
    rw [disjiUnion_eq_biUnion, biUnion_image, hC'_def]
    ext x
    simp only [mem_biUnion, mem_univ, true_and, hU_val, P₀, mem_erase]
    exact ⟨fun ⟨i, hx0, hi⟩ ↦ ⟨hx0, i, hi⟩, fun ⟨hx0, i, hi⟩ ↦ ⟨i, hx0, hi⟩⟩
  have hcard_C' : #C' = ∑ i : Fin m, #(P i) := by
    rw [hC'_def]
    exact card_biUnion hP_disj
  have hcard_C'_real : (#C' : ℝ) = ∑ i : Fin m, (#(P i) : ℝ) := by
    exact_mod_cast hcard_C'
  have hm_bound : (m : ℝ) * (#A : ℝ) ^ ((71 : ℝ) / 75) ≤ 4 * (#C' : ℝ) := by
    have hsum_lb : ∑ _i : Fin m, (#A : ℝ) ^ ((71 : ℝ) / 75) / 4 ≤
        ∑ i : Fin m, (#(P i) : ℝ) :=
      sum_le_sum fun i _ ↦ hP_lb i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hcard_C'_real] at hsum_lb
    linarith
  set M : ℝ := c_sol * (#A : ℝ) ^ ((16 : ℝ) / 25) * Real.log (2 * (#A : ℝ))
  have hlogA_nonneg : 0 ≤ Real.log (2 * (#A : ℝ)) := Real.log_nonneg (by linarith)
  have hM_nonneg : 0 ≤ M := by positivity
  have hsubadd : (Eₘ[C'.erase 0] : ℝ) ≤ (∑ i : Fin m, (Eₘ[P₀ i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
    have hE_eq : Eₘ[C'.erase 0] = Eₘ[univ.disjiUnion U hU_disj] := by
      rw [← herase_val, mulEnergy_image_units_val]
    have hEU : ∀ i : Fin m, Eₘ[U i] = Eₘ[P₀ i] := fun i ↦ by
      rw [← hU_val i, mulEnergy_image_units_val]
    rw [hE_eq]
    simpa only [hEU] using mulEnergy_disjiUnion_le_sum_rpow_pow_four univ U hU_disj
  have hpiece_rpow : ∀ i : Fin m,
      (Eₘ[P₀ i] : ℝ) ^ (1 / 4 : ℝ) ≤ M ^ (1 / 4 : ℝ) * (#(P i) : ℝ) ^ (1 / 2 : ℝ) := by
    intro i
    have hmono_E : Eₘ[P₀ i] ≤ Eₘ[P i] := mulEnergy_mono (erase_subset _ _) (erase_subset _ _)
    have hEi : (Eₘ[P₀ i] : ℝ) ≤ M * (#(P i) : ℝ) ^ 2 := by
      calc (Eₘ[P₀ i] : ℝ) ≤ (Eₘ[P i] : ℝ) := by exact_mod_cast hmono_E
        _ ≤ c_sol * (#A : ℝ) ^ ((16 : ℝ) / 25) * (#(P i) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) :=
            hP_mulE i
        _ = M * (#(P i) : ℝ) ^ 2 := by dsimp [M]; ring
    calc (Eₘ[P₀ i] : ℝ) ^ (1 / 4 : ℝ)
        ≤ (M * (#(P i) : ℝ) ^ 2) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hEi (by norm_num)
      _ = M ^ (1 / 4 : ℝ) * ((#(P i) : ℝ) ^ 2) ^ (1 / 4 : ℝ) :=
          Real.mul_rpow hM_nonneg (sq_nonneg _)
      _ = M ^ (1 / 4 : ℝ) * (#(P i) : ℝ) ^ (1 / 2 : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast (#(P i) : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
  have hsum_half_sq : (∑ i : Fin m, (#(P i) : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (m : ℝ) * (#C' : ℝ) := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ (#(P i) : ℝ) ^ (1 / 2 : ℝ))
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs
    have hsq_half : ∀ i : Fin m, ((#(P i) : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (#(P i) : ℝ) := fun i ↦ by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    simpa only [hsq_half, ← hcard_C'_real] using hcs
  have hsum_half_four :
      (∑ i : Fin m, (#(P i) : ℝ) ^ (1 / 2 : ℝ)) ^ 4 ≤ (m : ℝ) ^ 2 * (#C' : ℝ) ^ 2 := by
    calc (∑ i : Fin m, (#(P i) : ℝ) ^ (1 / 2 : ℝ)) ^ 4
        = ((∑ i : Fin m, (#(P i) : ℝ) ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
      _ ≤ ((m : ℝ) * (#C' : ℝ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsum_half_sq 2
      _ = (m : ℝ) ^ 2 * (#C' : ℝ) ^ 2 := by ring
  have hM_four : (M ^ (1 / 4 : ℝ)) ^ 4 = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nonneg]
    norm_num
  have hE0_M : (Eₘ[C'.erase 0] : ℝ) ≤ M * (m : ℝ) ^ 2 * (#C' : ℝ) ^ 2 := by
    calc (Eₘ[C'.erase 0] : ℝ)
        ≤ (∑ i : Fin m, (Eₘ[P₀ i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := hsubadd
      _ ≤ (∑ i : Fin m, M ^ (1 / 4 : ℝ) * (#(P i) : ℝ) ^ (1 / 2 : ℝ)) ^ 4 := by
          refine pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) ?_ 4
          exact sum_le_sum fun i _ ↦ hpiece_rpow i
      _ = (M ^ (1 / 4 : ℝ)) ^ 4 * (∑ i : Fin m, (#(P i) : ℝ) ^ (1 / 2 : ℝ)) ^ 4 := by
          rw [← mul_sum, mul_pow]
      _ ≤ M * ((m : ℝ) ^ 2 * (#C' : ℝ) ^ 2) := by
          rw [hM_four]
          exact mul_le_mul_of_nonneg_left hsum_half_four hM_nonneg
      _ = M * (m : ℝ) ^ 2 * (#C' : ℝ) ^ 2 := by ring
  have hm_sq : (m : ℝ) ^ 2 ≤ 16 * (#C' : ℝ) ^ 2 / (#A : ℝ) ^ ((142 : ℝ) / 75) := by
    have hpos142 : 0 < (#A : ℝ) ^ ((142 : ℝ) / 75) := by positivity
    rw [le_div_iff₀ hpos142]
    have hpow142 : ((#A : ℝ) ^ ((71 : ℝ) / 75)) ^ 2 = (#A : ℝ) ^ ((142 : ℝ) / 75) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
      norm_num
    calc (m : ℝ) ^ 2 * (#A : ℝ) ^ ((142 : ℝ) / 75)
        = ((m : ℝ) * (#A : ℝ) ^ ((71 : ℝ) / 75)) ^ 2 := by rw [mul_pow, hpow142]
      _ ≤ (4 * (#C' : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hm_bound 2
      _ = 16 * (#C' : ℝ) ^ 2 := by ring
  have hlog_rpow : Real.log (2 * (#A : ℝ)) ≤
      75 * (2 : ℝ) ^ ((1 : ℝ) / 75) * (#A : ℝ) ^ ((1 : ℝ) / 75) := by
    have h1 := Real.log_le_rpow_div (by positivity : 0 ≤ 2 * (#A : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 75)
    have hmul : (2 * (#A : ℝ)) ^ ((1 : ℝ) / 75) =
        (2 : ℝ) ^ ((1 : ℝ) / 75) * (#A : ℝ) ^ ((1 : ℝ) / 75) :=
      Real.mul_rpow (by norm_num) hA_pos.le
    rw [hmul] at h1
    linarith
  set C₀ : ℝ := c_sol * 16 * (75 * (2 : ℝ) ^ ((1 : ℝ) / 75))
  have hMm2 : M * (m : ℝ) ^ 2 * (#C' : ℝ) ^ 2 ≤ C₀ * (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) := by
    have hA_exp : (#A : ℝ) ^ ((16 : ℝ) / 25) * (#A : ℝ) ^ ((1 : ℝ) / 75) /
        (#A : ℝ) ^ ((142 : ℝ) / 75) = (#A : ℝ) ^ (-(93 : ℝ) / 75) := by
      rw [← Real.rpow_add hA_pos, ← Real.rpow_sub hA_pos]
      norm_num
    have hneg_mono : (#A : ℝ) ^ (-(93 : ℝ) / 75) ≤ (#C' : ℝ) ^ (-(93 : ℝ) / 75) :=
      Real.rpow_le_rpow_of_nonpos hC'_pos hC'_le_A (by norm_num)
    have hC'_comb : (#C' : ℝ) ^ (-(93 : ℝ) / 75) * (#C' : ℝ) ^ 4 =
        (#C' : ℝ) ^ ((207 : ℝ) / 75) := by
      rw [← Real.rpow_natCast (#C' : ℝ) 4, ← Real.rpow_add hC'_pos]
      norm_num
    have hC'_exp_le : (#C' : ℝ) ^ ((207 : ℝ) / 75) ≤ (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) :=
      Real.rpow_le_rpow_of_exponent_le hC'_one (by norm_num)
    have hprod_le : ((#A : ℝ) ^ ((16 : ℝ) / 25) * (#A : ℝ) ^ ((1 : ℝ) / 75) /
        (#A : ℝ) ^ ((142 : ℝ) / 75)) * (#C' : ℝ) ^ 4 ≤ (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) := by
      calc ((#A : ℝ) ^ ((16 : ℝ) / 25) * (#A : ℝ) ^ ((1 : ℝ) / 75) /
            (#A : ℝ) ^ ((142 : ℝ) / 75)) * (#C' : ℝ) ^ 4
          = (#A : ℝ) ^ (-(93 : ℝ) / 75) * (#C' : ℝ) ^ 4 := by rw [hA_exp]
        _ ≤ (#C' : ℝ) ^ (-(93 : ℝ) / 75) * (#C' : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right hneg_mono (by positivity)
        _ = (#C' : ℝ) ^ ((207 : ℝ) / 75) := hC'_comb
        _ ≤ (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) := hC'_exp_le
    calc M * (m : ℝ) ^ 2 * (#C' : ℝ) ^ 2
        ≤ M * (16 * (#C' : ℝ) ^ 2 / (#A : ℝ) ^ ((142 : ℝ) / 75)) * (#C' : ℝ) ^ 2 := by gcongr
      _ = c_sol * 16 * ((#A : ℝ) ^ ((16 : ℝ) / 25) / (#A : ℝ) ^ ((142 : ℝ) / 75) *
            Real.log (2 * (#A : ℝ))) * (#C' : ℝ) ^ 4 := by dsimp [M]; ring
      _ ≤ c_sol * 16 * ((#A : ℝ) ^ ((16 : ℝ) / 25) / (#A : ℝ) ^ ((142 : ℝ) / 75) *
            (75 * (2 : ℝ) ^ ((1 : ℝ) / 75) * (#A : ℝ) ^ ((1 : ℝ) / 75))) * (#C' : ℝ) ^ 4 := by
          gcongr
      _ = C₀ * (((#A : ℝ) ^ ((16 : ℝ) / 25) * (#A : ℝ) ^ ((1 : ℝ) / 75) /
            (#A : ℝ) ^ ((142 : ℝ) / 75)) * (#C' : ℝ) ^ 4) := by dsimp [C₀]; ring
      _ ≤ C₀ * (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have hzero_rem : (Eₘ[C'] : ℝ) ≤ (Eₘ[C'.erase 0] : ℝ) + 4 * (#C' : ℝ) ^ 2 := by
    exact_mod_cast mulEnergy_le_mulEnergy_erase_zero_add_four_mul_card_sq C'
  have hsq_le_rpow : (#C' : ℝ) ^ 2 ≤ (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) := by
    rw [← Real.rpow_natCast (#C' : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hC'_one (by norm_num)
  calc (Eₘ[C'] : ℝ)
      ≤ (Eₘ[C'.erase 0] : ℝ) + 4 * (#C' : ℝ) ^ 2 := hzero_rem
    _ ≤ M * (m : ℝ) ^ 2 * (#C' : ℝ) ^ 2 + 4 * (#C' : ℝ) ^ 2 := by linarith
    _ ≤ C₀ * (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) + 4 * (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) :=
        add_le_add hMm2 (mul_le_mul_of_nonneg_left hsq_le_rpow (by norm_num))
    _ = (C₀ + 4) * (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) := by ring

/-- **Balog–Wooley (2017) unconditional low-energy decomposition theorem on `ℝ`**. There exists an
absolute constant `C > 0` such that every finite subset `A : Finset ℝ` decomposes into disjoint
subsets `B, C' : Finset ℝ` with `B ∪ C' = A`, `(E[B] : ℝ) ≤ C * (#A : ℝ) ^ ((3 : ℝ) - 1 / 25)`,
and `(Eₘ[C'] : ℝ) ≤ C * (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25)`. -/
theorem balog_wooley_energy_decomp :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ,
      ∃ B C' : Finset ℝ,
        Disjoint B C' ∧
        B ∪ C' = A ∧
        (E[B] : ℝ) ≤ C * (#A : ℝ) ^ ((3 : ℝ) - 1 / 25) ∧
        (Eₘ[C'] : ℝ) ≤ C * (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c_sol : ℝ := (84 / Real.log 2) * ((4096 : ℝ) ^ 2) ^ 2
  have hc_sol_pos : 0 < c_sol := by positivity
  let C : ℝ := max 1 (c_sol * 16 * (75 * (2 : ℝ) ^ ((1 : ℝ) / 75)) + 4)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_ge_one : 1 ≤ C := le_max_left _ _
  have hC_ge_sum : c_sol * 16 * (75 * (2 : ℝ) ^ ((1 : ℝ) / 75)) + 4 ≤ C := le_max_right _ _
  refine ⟨C, hC_pos, fun A ↦ ?_⟩
  obtain ⟨B, m, P, _, hEB_raw, hP_disj, hBP_disj, hBP_union, hP_props⟩ :=
    balog_wooley_extraction A #A A le_rfl Subset.rfl
  let C' : Finset ℝ := univ.biUnion P
  have hEB : (E[B] : ℝ) ≤ C * (#A : ℝ) ^ ((3 : ℝ) - 1 / 25) := by
    calc (E[B] : ℝ) ≤ 1 * (#A : ℝ) ^ ((3 : ℝ) - 1 / 25) := by rw [one_mul]; exact hEB_raw
      _ ≤ C * (#A : ℝ) ^ ((3 : ℝ) - 1 / 25) :=
          mul_le_mul_of_nonneg_right hC_ge_one (by positivity)
  refine ⟨B, C', hBP_disj, hBP_union, hEB, ?_⟩
  by_cases hC'_ne : C'.Nonempty
  · have hC'_sub_A : C' ⊆ A := by
      rw [← hBP_union]
      exact subset_union_right
    have hcomb := balog_wooley_combine_pieces hc_sol_pos hC'_ne hC'_sub_A hP_disj rfl
      (fun i ↦ (hP_props i).1) (fun i ↦ (hP_props i).2)
    exact hcomb.trans (mul_le_mul_of_nonneg_right hC_ge_sum (by positivity))
  · rw [not_nonempty_iff_eq_empty.mp hC'_ne]
    simp only [mulEnergy_empty_left, Nat.cast_zero, card_empty]
    positivity

end BalogWooley

/-! ### Concrete Non-Vacuity Witnesses on `ℤ` and `ℝ` -/

section Witnesses

/-- Concrete non-vacuity witness on `ℤ` for Schoen's `K ^ 4` Balog–Szemerédi–Gowers difference
theorem: `A = {0, 1, 2} : Finset ℤ` satisfies `(#A : ℝ) ^ 3 / 2 ≤ (E[A] : ℝ)` (with `#A = 3` and
`E[A] = 19`), hence admits `A' ⊆ A` with `3 / 8 ≤ (#A' : ℝ)` and
`(#(A' - A') : ℝ) ≤ 65536 * (#A' : ℝ)`. -/
theorem schoen_balog_szemeredi_gowers_sub_witness_int :
    let A : Finset ℤ := {0, 1, 2}
    (#A : ℝ) ^ 3 / 2 ≤ (E[A] : ℝ) ∧
    ∃ A' : Finset ℤ, A' ⊆ A ∧
      (#A : ℝ) / 8 ≤ (#A' : ℝ) ∧
      (#(A' - A') : ℝ) ≤ 65536 * (#A' : ℝ) := by
  let A : Finset ℤ := {0, 1, 2}
  have hcard : #A = 3 := by decide
  have hE : E[A] = 19 := by decide
  have hhyp : (#A : ℝ) ^ 3 / 2 ≤ (E[A] : ℝ) := by
    rw [hcard, hE]
    norm_num
  refine ⟨hhyp, ?_⟩
  obtain ⟨A', hA'A, hlb, hub⟩ :=
    schoen_balog_szemeredi_gowers_sub (by norm_num : (1 : ℝ) ≤ 2) ⟨0, by decide⟩ hhyp
  refine ⟨A', hA'A, ?_, ?_⟩
  · linarith
  · linarith

/-- Concrete non-vacuity witness on `ℤ` for Schoen's `K ^ 8` Balog–Szemerédi–Gowers sumset
theorem on `A = {0, 1, 2} : Finset ℤ` with `K = 2`. -/
theorem schoen_balog_szemeredi_gowers_add_witness_int :
    let A : Finset ℤ := {0, 1, 2}
    (#A : ℝ) ^ 3 / 2 ≤ (E[A] : ℝ) ∧
    ∃ A' : Finset ℤ, A' ⊆ A ∧
      (#A : ℝ) / 8 ≤ (#A' : ℝ) ∧
      (#(A' + A') : ℝ) ≤ (4096 * (2 : ℝ) ^ 4) ^ 2 * (#A' : ℝ) := by
  let A : Finset ℤ := {0, 1, 2}
  have hcard : #A = 3 := by decide
  have hE : E[A] = 19 := by decide
  have hhyp : (#A : ℝ) ^ 3 / 2 ≤ (E[A] : ℝ) := by
    rw [hcard, hE]
    norm_num
  refine ⟨hhyp, ?_⟩
  obtain ⟨A', hA'A, hlb, hub⟩ :=
    schoen_balog_szemeredi_gowers_add (by norm_num : (1 : ℝ) ≤ 2) ⟨0, by decide⟩ hhyp
  exact ⟨A', hA'A, by linarith, hub⟩

/-- Concrete non-vacuity witness for the unconditional Balog–Wooley low-energy decomposition on the
three-element set `({0, 1, 2} : Finset ℤ)` embedded in `ℝ`. -/
theorem balog_wooley_energy_decomp_witness_int :
    let A : Finset ℝ := ({0, 1, 2} : Finset ℤ).image (Int.cast : ℤ → ℝ)
    #A = 3 ∧
    ∃ C : ℝ, 0 < C ∧ ∃ B C' : Finset ℝ,
      Disjoint B C' ∧
      B ∪ C' = A ∧
      (E[B] : ℝ) ≤ C * (#A : ℝ) ^ ((3 : ℝ) - 1 / 25) ∧
      (Eₘ[C'] : ℝ) ≤ C * (#C' : ℝ) ^ ((3 : ℝ) - 1 / 25) := by
  let A : Finset ℝ := ({0, 1, 2} : Finset ℤ).image (Int.cast : ℤ → ℝ)
  have hcard : #A = 3 := by
    dsimp [A]
    rw [card_image_of_injective _ Int.cast_injective]
    decide
  obtain ⟨C, hC, hdecomp⟩ := balog_wooley_energy_decomp
  exact ⟨hcard, C, hC, hdecomp A⟩

end Witnesses

end Finset
