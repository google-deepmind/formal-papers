module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.Energy

import PaperLib.Combinatorics.Additive.EnergySubadditivity

/-!
# Solymosi's Multiplicative Energy Bound

This module formalizes Solymosi's theorem bounding the multiplicative energy `Eₘ[A]` of a finite
set `A ⊆ ℝ` in terms of its sumset cardinality `#(A + A)` (J. Solymosi, *Bounding multiplicative
energy by the sumset*, Adv. Math. 222 (2009), no. 2, 402–408), together with the general algebraic
reductions removing `0`, splitting into positive and negative parts, and reflecting under negation.

## Main declarations

* `Finset.mulEnergy_image_neg`: negation invariance `Eₘ[A.image (- ·)] = Eₘ[A]` in any
  `[Mul α] [HasDistribNeg α]`.
* `Finset.mulEnergy_le_mulEnergy_erase_zero_add_four_mul_card_sq`: zero-removal bound
  `Eₘ[A] ≤ Eₘ[A.erase 0] + 4 * #A ^ 2` in any `[MulZeroClass α] [NoZeroDivisors α]`.
* `Finset.mulEnergy_union_le_eight_mul_add_of_not_mem_zero`: binary union energy bound
  `Eₘ[A ∪ B] ≤ 8 * (Eₘ[A] + Eₘ[B])` for zero-free finite subsets in any `[CommGroupWithZero α]`.
* `Finset.solymosi_mulEnergy_le_nat_of_pos`, `Finset.solymosi_mulEnergy_le_of_pos`: Solymosi's
  multiplicative energy bound for finite sets of positive real numbers:
  `Eₘ[A] ≤ 5 * (Nat.log 2 #A + 1) * #(A + A) ^ 2` and
  `(Eₘ[A] : ℝ) ≤ (5 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ))`.
* `Finset.solymosi_mulEnergy_le_nat`, `Finset.solymosi_mulEnergy_le`: Solymosi's multiplicative
  energy bound for arbitrary finite real sets `A : Finset ℝ`:
  `Eₘ[A] ≤ 84 * (Nat.log 2 #A + 1) * #(A + A) ^ 2` and
  `(Eₘ[A] : ℝ) ≤ (84 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ))`.
* `Finset.solymosi_mulEnergy_le_doubling`, `Finset.exists_const_solymosi_mulEnergy_le`:
  doubling-constant and existential forms of Solymosi's theorem.
* `Finset.solymosi_mulEnergy_pair_one_two`, `Finset.solymosi_mulEnergy_signed_zero_witness`:
  concrete non-vacuity and strictness witnesses on `{1, 2}` and `{-1, 0, 1}`.

## References

* Oliver Roche-Newton, Audie Warren, *Additive and multiplicative Sidon sets*, arXiv:2103.13066
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Finset

/-! ### Algebraic Reductions for Multiplicative Energy -/

section AlgebraicReductions

/-- Negating every element of a finite subset `A` preserves its multiplicative energy in any
multiplicative structure with distributive negation. -/
theorem mulEnergy_image_neg {α : Type*} [DecidableEq α] [Mul α] [HasDistribNeg α]
    (A : Finset α) : Eₘ[A.image Neg.neg] = Eₘ[A] := by
  let e : ((α × α) × α × α) ≃ ((α × α) × α × α) :=
    ((Equiv.neg α).prodCongr (Equiv.neg α)).prodCongr
      ((Equiv.neg α).prodCongr (Equiv.neg α))
  rw [mulEnergy, mulEnergy]
  refine (card_equiv e ?_).symm
  rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
  simp only [e, mem_filter, mem_product, mem_image, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.neg_apply, neg_mul_neg]
  constructor
  · rintro ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, heq⟩
    exact ⟨⟨⟨⟨_, ha₁, rfl⟩, ⟨_, ha₂, rfl⟩⟩, ⟨_, hb₁, rfl⟩, ⟨_, hb₂, rfl⟩⟩, heq⟩
  · rintro ⟨⟨⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩, ⟨y₁, hy₁, h₃⟩, ⟨y₂, hy₂, h₄⟩⟩, heq⟩
    exact ⟨⟨⟨neg_injective h₁ ▸ hx₁, neg_injective h₂ ▸ hx₂⟩,
      neg_injective h₃ ▸ hy₁, neg_injective h₄ ▸ hy₂⟩, heq⟩

/-- Removing `0` from a finite subset `A` of a `MulZeroClass` without zero divisors reduces the
multiplicative energy by at most `4 * #A ^ 2`. -/
theorem mulEnergy_le_mulEnergy_erase_zero_add_four_mul_card_sq {α : Type*} [DecidableEq α]
    [MulZeroClass α] [NoZeroDivisors α] (A : Finset α) :
    Eₘ[A] ≤ Eₘ[A.erase 0] + 4 * #A ^ 2 := by
  let Q : Finset ((α × α) × α × α) :=
    {x ∈ (A ×ˢ A) ×ˢ A ×ˢ A | x.1.1 * x.2.1 = x.1.2 * x.2.2}
  let Q₀ : Finset ((α × α) × α × α) :=
    {x ∈ (A.erase 0 ×ˢ A.erase 0) ×ˢ A.erase 0 ×ˢ A.erase 0 | x.1.1 * x.2.1 = x.1.2 * x.2.2}
  let S₁ : Finset ((α × α) × α × α) := (A ×ˢ A).image fun p ↦ ((0, 0), (p.1, p.2))
  let S₂ : Finset ((α × α) × α × α) := (A ×ˢ A).image fun p ↦ ((0, p.1), (p.2, 0))
  let S₃ : Finset ((α × α) × α × α) := (A ×ˢ A).image fun p ↦ ((p.1, 0), (0, p.2))
  let S₄ : Finset ((α × α) × α × α) := (A ×ˢ A).image fun p ↦ ((p.1, p.2), (0, 0))
  have hsub : Q ⊆ Q₀ ∪ (S₁ ∪ S₂ ∪ S₃ ∪ S₄) := by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hx
    simp only [Q, mem_filter, mem_product] at hx
    obtain ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, heq⟩ := hx
    by_cases hnz : a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ b₁ ≠ 0 ∧ b₂ ≠ 0
    · refine mem_union_left _ ?_
      simp only [Q₀, mem_filter, mem_product, mem_erase]
      exact ⟨⟨⟨⟨hnz.1, ha₁⟩, ⟨hnz.2.1, ha₂⟩⟩, ⟨hnz.2.2.1, hb₁⟩, ⟨hnz.2.2.2, hb₂⟩⟩, heq⟩
    · refine mem_union_right _ ?_
      have hzero : (a₁ = 0 ∨ b₁ = 0) ∧ (a₂ = 0 ∨ b₂ = 0) := by
        have h1 : a₁ = 0 ∨ b₁ = 0 → a₂ = 0 ∨ b₂ = 0 := fun h ↦ by
          have : a₁ * b₁ = 0 := by rcases h with rfl | rfl <;> simp
          exact mul_eq_zero.mp (heq.symm.trans this)
        have h2 : a₂ = 0 ∨ b₂ = 0 → a₁ = 0 ∨ b₁ = 0 := fun h ↦ by
          have : a₂ * b₂ = 0 := by rcases h with rfl | rfl <;> simp
          exact mul_eq_zero.mp (heq.trans this)
        by_cases ha₁0 : a₁ = 0
        · exact ⟨Or.inl ha₁0, h1 (Or.inl ha₁0)⟩
        · by_cases hb₁0 : b₁ = 0
          · exact ⟨Or.inr hb₁0, h1 (Or.inr hb₁0)⟩
          · by_cases ha₂0 : a₂ = 0
            · exact ⟨h2 (Or.inl ha₂0), Or.inl ha₂0⟩
            · have hb₂0 : b₂ = 0 := by tauto
              exact ⟨h2 (Or.inr hb₂0), Or.inr hb₂0⟩
      rcases hzero with ⟨rfl | rfl, rfl | rfl⟩
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_image.mpr ⟨(b₁, b₂), mem_product.mpr ⟨hb₁, hb₂⟩, rfl⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨(a₂, b₁), mem_product.mpr ⟨ha₂, hb₁⟩, rfl⟩)))
      · exact mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨(a₁, b₂), mem_product.mpr ⟨ha₁, hb₂⟩, rfl⟩))
      · exact mem_union_right _
          (mem_image.mpr ⟨(a₁, a₂), mem_product.mpr ⟨ha₁, ha₂⟩, rfl⟩)
  have hS : ∀ f : α × α → (α × α) × α × α, #((A ×ˢ A).image f) ≤ #A ^ 2 := fun f ↦
    calc #((A ×ˢ A).image f) ≤ #(A ×ˢ A) := card_image_le
      _ = #A ^ 2 := by rw [card_product, sq]
  have h1 : #S₁ ≤ #A ^ 2 := hS _
  have h2 : #S₂ ≤ #A ^ 2 := hS _
  have h3 : #S₃ ≤ #A ^ 2 := hS _
  have h4 : #S₄ ≤ #A ^ 2 := hS _
  have hu1 : #(S₁ ∪ S₂) ≤ #S₁ + #S₂ := card_union_le S₁ S₂
  have hu2 : #(S₁ ∪ S₂ ∪ S₃) ≤ #(S₁ ∪ S₂) + #S₃ := card_union_le (S₁ ∪ S₂) S₃
  have hu3 : #(S₁ ∪ S₂ ∪ S₃ ∪ S₄) ≤ #(S₁ ∪ S₂ ∪ S₃) + #S₄ := card_union_le (S₁ ∪ S₂ ∪ S₃) S₄
  calc Eₘ[A] = #Q := rfl
    _ ≤ #(Q₀ ∪ (S₁ ∪ S₂ ∪ S₃ ∪ S₄)) := card_le_card hsub
    _ ≤ #Q₀ + #(S₁ ∪ S₂ ∪ S₃ ∪ S₄) := card_union_le _ _
    _ ≤ #Q₀ + 4 * #A ^ 2 := by omega
    _ = Eₘ[A.erase 0] + 4 * #A ^ 2 := rfl

private lemma mulEnergy_image_units_val {α : Type*} [DecidableEq α] [CommGroupWithZero α]
    (U : Finset αˣ) : Eₘ[U.image (Units.val : αˣ → α)] = Eₘ[U] := by
  rw [mulEnergy, mulEnergy]
  symm
  refine Finset.card_bij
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

/-- Binary union energy bound for zero-free finite subsets of a `CommGroupWithZero`:
if `0 ∉ A` and `0 ∉ B`, then `Eₘ[A ∪ B] ≤ 8 * (Eₘ[A] + Eₘ[B])`. -/
theorem mulEnergy_union_le_eight_mul_add_of_not_mem_zero {α : Type*} [DecidableEq α]
    [CommGroupWithZero α] {A B : Finset α} (hA : (0 : α) ∉ A) (hB : (0 : α) ∉ B) :
    Eₘ[A ∪ B] ≤ 8 * (Eₘ[A] + Eₘ[B]) := by
  let U : Finset αˣ := A.attach.image fun x ↦ Units.mk0 x.val (fun h ↦ hA (h ▸ x.property))
  let V : Finset αˣ := B.attach.image fun x ↦ Units.mk0 x.val (fun h ↦ hB (h ▸ x.property))
  have hU : U.image (Units.val : αˣ → α) = A := by
    ext x
    simp only [U, mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ha
    · intro hx; exact ⟨Units.mk0 x (fun h ↦ hA (h ▸ hx)), ⟨x, hx, rfl⟩, rfl⟩
  have hV : V.image (Units.val : αˣ → α) = B := by
    ext x
    simp only [V, mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact hb
    · intro hx; exact ⟨Units.mk0 x (fun h ↦ hB (h ▸ hx)), ⟨x, hx, rfl⟩, rfl⟩
  have hUV : (U ∪ V).image (Units.val : αˣ → α) = A ∪ B := by
    rw [image_union, hU, hV]
  rw [← hUV, ← hU, ← hV, mulEnergy_image_units_val, mulEnergy_image_units_val,
    mulEnergy_image_units_val]
  exact mulEnergy_union_le_eight_mul_add U V

end AlgebraicReductions

/-! ### Solymosi's Theorem for Positive Real Sets -/

section SolymosiPositive

private noncomputable def rayPoints (A : Finset ℝ) (s : ℝ) : Finset (ℝ × ℝ) :=
  (A ×ˢ A).filter fun p ↦ p.2 = s * p.1

private lemma mem_rayPoints_iff {A : Finset ℝ} {s : ℝ} {p : ℝ × ℝ} :
    p ∈ rayPoints A s ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 = s * p.1 := by
  simp only [rayPoints, mem_filter, mem_product, and_assoc]

private lemma card_rayPoints_pos {A : Finset ℝ} (hA : ∀ a ∈ A, 0 < a) {s : ℝ} (hs : s ∈ A / A) :
    0 < #(rayPoints A s) := by
  rw [card_pos]
  obtain ⟨y, hy, x, hx, rfl⟩ := mem_div.mp hs
  refine ⟨(x, y), mem_rayPoints_iff.mpr ⟨hx, hy, ?_⟩⟩
  exact (div_mul_cancel₀ y (hA x hx).ne').symm

private lemma card_rayPoints_le_card (A : Finset ℝ) (s : ℝ) :
    #(rayPoints A s) ≤ #A := by
  refine card_le_card_of_injOn Prod.fst (fun p hp ↦ (mem_rayPoints_iff.mp hp).1) ?_
  rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hfst
  simp only at hfst
  subst hfst
  have h1 := (mem_rayPoints_iff.mp hp₁).2.2
  have h2 := (mem_rayPoints_iff.mp hp₂).2.2
  exact Prod.ext rfl (h1.trans h2.symm)

private lemma mulEnergy_eq_sum_card_rayPoints_sq {A : Finset ℝ} (hA : ∀ a ∈ A, 0 < a) :
    Eₘ[A] = ∑ s ∈ A / A, #(rayPoints A s) ^ 2 := by
  have hdisj : ((A / A : Finset ℝ) : Set ℝ).PairwiseDisjoint
      fun s ↦ rayPoints A s ×ˢ rayPoints A s := by
    intro s₁ _ s₂ _ hne
    simp only [Function.onFun, disjoint_left, mem_product, mem_rayPoints_iff]
    rintro ⟨⟨x₁, y₁⟩, _⟩ ⟨⟨hx₁, _, hy₁⟩, _⟩ ⟨⟨_, _, hy₁'⟩, _⟩
    have hx₁_ne : x₁ ≠ 0 := (hA x₁ hx₁).ne'
    exact hne (mul_right_cancel₀ hx₁_ne (hy₁.symm.trans hy₁'))
  have hsum : ∑ s ∈ A / A, #(rayPoints A s) ^ 2 =
      #((A / A).biUnion fun s ↦ rayPoints A s ×ˢ rayPoints A s) := by
    rw [card_biUnion hdisj]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [card_product, sq]
  rw [hsum, mulEnergy]
  refine card_equiv ((Equiv.prodComm ℝ ℝ).prodCongr (Equiv.refl (ℝ × ℝ))) ?_
  rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
  simp only [mem_filter, mem_product, mem_biUnion, mem_rayPoints_iff,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.coe_refl, id_eq]
  constructor
  · rintro ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, heq⟩
    refine ⟨a₁ / a₂, div_mem_div ha₁ ha₂, ⟨ha₂, ha₁, ?_⟩, ⟨hb₁, hb₂, ?_⟩⟩
    · exact (div_mul_cancel₀ a₁ (hA a₂ ha₂).ne').symm
    · have ha₂_ne : a₂ ≠ 0 := (hA a₂ ha₂).ne'
      calc b₂ = (a₂ * b₂) / a₂ := (mul_div_cancel_left₀ b₂ ha₂_ne).symm
        _ = (a₁ * b₁) / a₂ := by rw [heq]
        _ = a₁ / a₂ * b₁ := (div_mul_eq_mul_div a₁ a₂ b₁).symm
  · rintro ⟨s, _, ⟨ha₂, ha₁, hs₁⟩, ⟨hb₁, hb₂, hs₂⟩⟩
    refine ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, ?_⟩
    rw [hs₁, hs₂]
    ring

private lemma sum_fin_eq_init_add_last {L : ℕ} (hL : 0 < L) (g : Fin L → ℕ) :
    ∑ i : Fin L, g i = (∑ i : Fin (L - 1), g ⟨i.val, by omega⟩) + g ⟨L - 1, by omega⟩ := by
  have herase := (add_sum_erase (univ : Finset (Fin L)) g (mem_univ ⟨L - 1, by omega⟩)).symm
  rw [herase, add_comm]
  congr 1
  symm
  refine sum_bij (fun (i : Fin (L - 1)) _ ↦ (⟨i.val, by omega⟩ : Fin L)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro heq
    have := Fin.mk.inj heq
    omega
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro j hj
    obtain ⟨hne, _⟩ := mem_erase.mp hj
    have hlt : j.val < L - 1 := by
      have hne' : j.val ≠ L - 1 := fun h ↦ hne (Fin.ext h)
      omega
    exact ⟨⟨j.val, hlt⟩, mem_univ _, Fin.ext rfl⟩

private lemma solymosi_dyadic_layer_le {A : Finset ℝ} (hA_ne : A.Nonempty)
    (hA : ∀ a ∈ A, 0 < a) (j : ℕ) :
    ∑ s ∈ (A / A).filter (fun s ↦ Nat.log 2 #(rayPoints A s) = j),
        #(rayPoints A s) ^ 2 ≤ 5 * #(A + A) ^ 2 := by
  let S : Finset ℝ := (A / A).filter fun s ↦ Nat.log 2 #(rayPoints A s) = j
  change ∑ s ∈ S, #(rayPoints A s) ^ 2 ≤ 5 * #(A + A) ^ 2
  set L : ℕ := #S with hL_def
  by_cases hL0 : L = 0
  · have hSempty : S = ∅ := card_eq_zero.mp hL0
    simp [hSempty]
  · have hL_pos : 0 < L := Nat.pos_of_ne_zero hL0
    let e : Fin L ↪o ℝ := S.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin L, e i ∈ S := fun i ↦ S.orderEmbOfFin_mem rfl i
    have he_div : ∀ i : Fin L, e i ∈ A / A := fun i ↦ (mem_filter.mp (he_mem i)).1
    have he_log : ∀ i : Fin L, Nat.log 2 #(rayPoints A (e i)) = j :=
      fun i ↦ (mem_filter.mp (he_mem i)).2
    have he_lb : ∀ i : Fin L, 2 ^ j ≤ #(rayPoints A (e i)) := fun i ↦ by
      rw [← he_log i]
      exact Nat.pow_log_le_self 2 (card_rayPoints_pos hA (he_div i)).ne'
    have he_ub : ∀ i : Fin L, #(rayPoints A (e i)) ≤ 2 ^ (j + 1) := fun i ↦ by
      have hlt : #(rayPoints A (e i)) < 2 ^ (j + 1) := by
        rw [← he_log i]
        exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
      exact hlt.le
    let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun pq ↦ (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)
    let W : Fin (L - 1) → Finset (ℝ × ℝ) := fun i ↦
      (rayPoints A (e ⟨i.val, by omega⟩) ×ˢ rayPoints A (e ⟨i.val + 1, by omega⟩)).image f
    have hW_sub : ∀ i : Fin (L - 1), W i ⊆ (A + A) ×ˢ (A + A) := by
      intro i
      rintro ⟨u, v⟩ huv
      obtain ⟨⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩, hp, hfeq⟩ := mem_image.mp huv
      simp only [mem_product, mem_rayPoints_iff] at hp
      simp only [f, Prod.mk.injEq] at hfeq
      rw [← hfeq.1, ← hfeq.2]
      exact mem_product.mpr ⟨add_mem_add hp.1.1 hp.2.1, add_mem_add hp.1.2.1 hp.2.2.1⟩
    have hW_card : ∀ i : Fin (L - 1),
        #(W i) = #(rayPoints A (e ⟨i.val, by omega⟩)) * #(rayPoints A (e ⟨i.val +
          1, by omega⟩)) := by
      intro i
      rw [← card_product]
      refine card_image_of_injOn ?_
      rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hp ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ hp' hfeq
      simp only [mem_coe, mem_product, mem_rayPoints_iff] at hp hp'
      simp only [f, Prod.mk.injEq] at hfeq
      have hlt : e ⟨i.val, by omega⟩ < e ⟨i.val + 1, by omega⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
      have hdiff_ne : e ⟨i.val + 1, by omega⟩ - e ⟨i.val, by omega⟩ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hx1_eq : x₁ = x₁' := by
        have hlin : (e ⟨i.val + 1, by omega⟩ - e ⟨i.val, by omega⟩) * x₁ =
            (e ⟨i.val + 1, by omega⟩ - e ⟨i.val, by omega⟩) * x₁' := by
          have h1 : (e ⟨i.val + 1, by omega⟩ - e ⟨i.val, by omega⟩) * x₁ =
              e ⟨i.val + 1, by omega⟩ * (x₁ + x₂) - (y₁ + y₂) := by
            rw [hp.1.2.2, hp.2.2.2]; ring
          have h2 : (e ⟨i.val + 1, by omega⟩ - e ⟨i.val, by omega⟩) * x₁' =
              e ⟨i.val + 1, by omega⟩ * (x₁' + x₂') - (y₁' + y₂') := by
            rw [hp'.1.2.2, hp'.2.2.2]; ring
          rw [h1, h2, hfeq.1, hfeq.2]
        exact mul_left_cancel₀ hdiff_ne hlin
      have hx2_eq : x₂ = x₂' := by linarith [hfeq.1]
      have hy1_eq : y₁ = y₁' := by rw [hp.1.2.2, hp'.1.2.2, hx1_eq]
      have hy2_eq : y₂ = y₂' := by rw [hp.2.2.2, hp'.2.2.2, hx2_eq]
      exact Prod.ext (Prod.ext hx1_eq hy1_eq) (Prod.ext hx2_eq hy2_eq)
    have hW_slope : ∀ (i : Fin (L - 1)) (u v : ℝ), (u, v) ∈ W i →
        0 < u ∧ e ⟨i.val, by omega⟩ * u < v ∧ v < e ⟨i.val + 1, by omega⟩ * u := by
      intro i u v huv
      obtain ⟨⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩, hp, hfeq⟩ := mem_image.mp huv
      simp only [mem_product, mem_rayPoints_iff] at hp
      simp only [f, Prod.mk.injEq] at hfeq
      have hx₁_pos : 0 < x₁ := hA x₁ hp.1.1
      have hx₂_pos : 0 < x₂ := hA x₂ hp.2.1
      have hlt : e ⟨i.val, by omega⟩ < e ⟨i.val + 1, by omega⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
      rw [← hfeq.1, ← hfeq.2, hp.1.2.2, hp.2.2.2]
      refine ⟨add_pos hx₁_pos hx₂_pos, ?_, ?_⟩ <;> nlinarith
    have hW_disj : ((univ : Finset (Fin (L - 1))) : Set (Fin (L - 1))).PairwiseDisjoint W := by
      intro i _ i' _ hne
      simp only [Function.onFun, disjoint_left]
      rintro ⟨u, v⟩ hi hi'
      obtain ⟨hu, hlo, hhi⟩ := hW_slope i u v hi
      obtain ⟨_, hlo', hhi'⟩ := hW_slope i' u v hi'
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : e ⟨i.val + 1, by omega⟩ ≤ e ⟨i'.val, by omega⟩ :=
          e.monotone (Fin.mk_le_mk.mpr hlt)
        nlinarith
      · have hle : e ⟨i'.val + 1, by omega⟩ ≤ e ⟨i.val, by omega⟩ :=
          e.monotone (Fin.mk_le_mk.mpr hgt)
        nlinarith
    have hpack : (L - 1) * 4 ^ j ≤ #(A + A) ^ 2 := by
      calc (L - 1) * 4 ^ j
          = ∑ _i : Fin (L - 1), 2 ^ j * 2 ^ j := by
              rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
              have h4 : 4 ^ j = 2 ^ j * 2 ^ j := by
                rw [← mul_pow]; norm_num
              rw [h4]
        _ ≤ ∑ i : Fin (L - 1),
              #(rayPoints A (e ⟨i.val, by omega⟩)) * #(rayPoints A (e ⟨i.val + 1, by omega⟩)) :=
            sum_le_sum fun i _ ↦ Nat.mul_le_mul (he_lb _) (he_lb _)
        _ = ∑ i : Fin (L - 1), #(W i) := sum_congr rfl fun i _ ↦ (hW_card i).symm
        _ = #(univ.biUnion W) := (card_biUnion hW_disj).symm
        _ ≤ #((A + A) ×ˢ (A + A)) :=
            card_le_card (biUnion_subset.mpr fun i _ ↦ hW_sub i)
        _ = #(A + A) ^ 2 := by rw [card_product, sq]
    have hsum_eq : ∑ s ∈ S, #(rayPoints A s) ^ 2 = ∑ i : Fin L, #(rayPoints A (e i)) ^ 2 := by
      have hrange : S = univ.image (fun i : Fin L ↦ e i) := by
        ext x
        simp only [mem_image, mem_univ, true_and]
        refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ he_mem i⟩
        have hx' : x ∈ (S : Set ℝ) := mem_coe.mpr hx
        rw [← S.range_orderEmbOfFin rfl] at hx'
        exact hx'
      rw [hrange, sum_image (fun _ _ _ _ h ↦ e.injective h)]
    have hcard_le : #A ≤ #(A + A) := by
      obtain ⟨a₀, ha₀⟩ := hA_ne
      exact card_le_card_of_injOn (fun a ↦ a + a₀) (fun a ha ↦ add_mem_add ha ha₀)
        (fun a₁ _ a₂ _ h ↦ add_right_cancel h)
    have hsplit : ∑ i : Fin L, #(rayPoints A (e i)) ^ 2 =
        (∑ i : Fin (L - 1), #(rayPoints A (e ⟨i.val, by omega⟩)) ^ 2) +
          #(rayPoints A (e ⟨L - 1, by omega⟩)) ^ 2 :=
      sum_fin_eq_init_add_last hL_pos (fun i ↦ #(rayPoints A (e i)) ^ 2)
    have hinit : ∑ i : Fin (L - 1), #(rayPoints A (e ⟨i.val, by omega⟩)) ^ 2 ≤
        4 * #(A + A) ^ 2 := by
      calc ∑ i : Fin (L - 1), #(rayPoints A (e ⟨i.val, by omega⟩)) ^ 2
          ≤ ∑ _i : Fin (L - 1), (2 ^ (j + 1)) ^ 2 :=
            sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (he_ub _) 2
        _ = (L - 1) * (2 ^ (j + 1)) ^ 2 := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ = 4 * ((L - 1) * 4 ^ j) := by
            have hpow : (2 ^ (j + 1)) ^ 2 = 4 * 4 ^ j :=
              calc (2 ^ (j + 1)) ^ 2 = (2 * 2 ^ j) ^ 2 := by rw [pow_succ' 2 j]
                _ = 4 * (2 ^ j * 2 ^ j) := by ring
                _ = 4 * 4 ^ j := by rw [← mul_pow]; norm_num
            rw [hpow]; ring
        _ ≤ 4 * #(A + A) ^ 2 := Nat.mul_le_mul_left 4 hpack
    have hlast : #(rayPoints A (e ⟨L - 1, by omega⟩)) ^ 2 ≤ #(A + A) ^ 2 :=
      Nat.pow_le_pow_left ((card_rayPoints_le_card A _).trans hcard_le) 2
    rw [hsum_eq, hsplit]
    omega

/-- Natural-number form of Solymosi's theorem for finite sets of positive real numbers:
if every element of `A : Finset ℝ` is strictly positive, then
`Eₘ[A] ≤ 5 * (Nat.log 2 #A + 1) * #(A + A) ^ 2`. -/
theorem solymosi_mulEnergy_le_nat_of_pos {A : Finset ℝ} (hA : ∀ a ∈ A, 0 < a) :
    Eₘ[A] ≤ 5 * (Nat.log 2 #A + 1) * #(A + A) ^ 2 := by
  by_cases hne : A.Nonempty
  · rw [mulEnergy_eq_sum_card_rayPoints_sq hA]
    have hmaps : ∀ s ∈ A / A, Nat.log 2 #(rayPoints A s) ∈ range (Nat.log 2 #A + 1) := by
      intro s _
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.log_mono_right (card_rayPoints_le_card A s)
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc ∑ j ∈ range (Nat.log 2 #A + 1),
            ∑ s ∈ (A / A).filter (fun s ↦ Nat.log 2 #(rayPoints A s) = j),
              #(rayPoints A s) ^ 2
        ≤ ∑ _j ∈ range (Nat.log 2 #A + 1), 5 * #(A + A) ^ 2 :=
          sum_le_sum fun j _ ↦ solymosi_dyadic_layer_le hne hA j
      _ = 5 * (Nat.log 2 #A + 1) * #(A + A) ^ 2 := by
          rw [sum_const, card_range, smul_eq_mul]; ring
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma natLog_two_add_one_le_log_div {n : ℕ} (hn : 0 < n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2_pos]
  have hpow_nat : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn.ne')
  have hpow_real : (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 2 * (n : ℝ) := by
    exact_mod_cast hpow_nat
  have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1)) hpow_real
  rwa [Real.log_pow] at hlog_le

/-- Solymosi's theorem for finite nonempty sets of positive real numbers:
if `A : Finset ℝ` is nonempty and every `a ∈ A` satisfies `0 < a`, then
`(Eₘ[A] : ℝ) ≤ (5 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ))`. -/
theorem solymosi_mulEnergy_le_of_pos {A : Finset ℝ} (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 0 < a) :
    (Eₘ[A] : ℝ) ≤ (5 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) := by
  have hnat : (Eₘ[A] : ℝ) ≤ 5 * ((Nat.log 2 #A + 1 : ℕ) : ℝ) * (#(A + A) : ℝ) ^ 2 := by
    exact_mod_cast solymosi_mulEnergy_le_nat_of_pos hA
  have hlog := natLog_two_add_one_le_log_div hA_ne.card_pos
  calc (Eₘ[A] : ℝ)
      ≤ 5 * ((Nat.log 2 #A + 1 : ℕ) : ℝ) * (#(A + A) : ℝ) ^ 2 := hnat
    _ ≤ 5 * (Real.log (2 * (#A : ℝ)) / Real.log 2) * (#(A + A) : ℝ) ^ 2 := by gcongr
    _ = (5 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) := by ring

end SolymosiPositive

/-! ### Solymosi's Theorem for Arbitrary Finite Real Sets -/

section SolymosiGeneral

/-- Natural-number form of Solymosi's theorem for an arbitrary finite subset `A : Finset ℝ`:
`Eₘ[A] ≤ 84 * (Nat.log 2 #A + 1) * #(A + A) ^ 2`. -/
theorem solymosi_mulEnergy_le_nat (A : Finset ℝ) :
    Eₘ[A] ≤ 84 * (Nat.log 2 #A + 1) * #(A + A) ^ 2 := by
  by_cases hne : A.Nonempty
  · let Apos : Finset ℝ := A.filter (0 < ·)
    let Aneg : Finset ℝ := A.filter (· < 0)
    have herase : A.erase 0 = Apos ∪ Aneg := by
      ext x
      simp only [Apos, Aneg, mem_erase, mem_union, mem_filter]
      constructor
      · rintro ⟨hne0, hx⟩
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · exact Or.inr ⟨hx, hlt⟩
        · exact Or.inl ⟨hx, hgt⟩
      · rintro (⟨hx, hgt⟩ | ⟨hx, hlt⟩)
        · exact ⟨hgt.ne', hx⟩
        · exact ⟨hlt.ne, hx⟩
    have h0pos : (0 : ℝ) ∉ Apos := by simp [Apos]
    have h0neg : (0 : ℝ) ∉ Aneg := by simp [Aneg]
    have hpos_all : ∀ a ∈ Apos, 0 < a := fun a ha ↦ (mem_filter.mp ha).2
    have hneg_all : ∀ a ∈ Aneg.image Neg.neg, 0 < a := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact neg_pos.mpr (mem_filter.mp hb).2
    have hcard_pos : #Apos ≤ #A := card_filter_le _ _
    have hcard_neg : #(Aneg.image Neg.neg) ≤ #A :=
      card_image_le.trans (card_filter_le _ _)
    have hsum_pos : #(Apos + Apos) ≤ #(A + A) :=
      card_le_card (add_subset_add (filter_subset _ _) (filter_subset _ _))
    have hsum_neg : #(Aneg.image Neg.neg + Aneg.image Neg.neg) ≤ #(A + A) := by
      have himg : Aneg.image Neg.neg + Aneg.image Neg.neg = (Aneg + Aneg).image Neg.neg := by
        ext x
        simp only [mem_add, mem_image]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, neg_add a b⟩
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, (neg_add a b).symm⟩
      rw [himg, card_image_of_injective _ neg_injective]
      exact card_le_card (add_subset_add (filter_subset _ _) (filter_subset _ _))
    set M : ℕ := (Nat.log 2 #A + 1) * #(A + A) ^ 2
    have hEpos : Eₘ[Apos] ≤ 5 * M := by
      have h := (solymosi_mulEnergy_le_nat_of_pos hpos_all).trans
        (Nat.mul_le_mul
          (Nat.mul_le_mul_left 5 (Nat.add_le_add_right (Nat.log_mono_right hcard_pos) 1))
          (Nat.pow_le_pow_left hsum_pos 2))
      simpa [M, mul_assoc] using h
    have hEneg : Eₘ[Aneg] ≤ 5 * M := by
      rw [← mulEnergy_image_neg Aneg]
      have h := (solymosi_mulEnergy_le_nat_of_pos hneg_all).trans
        (Nat.mul_le_mul
          (Nat.mul_le_mul_left 5 (Nat.add_le_add_right (Nat.log_mono_right hcard_neg) 1))
          (Nat.pow_le_pow_left hsum_neg 2))
      simpa [M, mul_assoc] using h
    have hcard_le : #A ≤ #(A + A) := by
      obtain ⟨a₀, ha₀⟩ := hne
      exact card_le_card_of_injOn (fun a ↦ a + a₀) (fun a ha ↦ add_mem_add ha ha₀)
        (fun a₁ _ a₂ _ h ↦ add_right_cancel h)
    have h4 : 4 * #A ^ 2 ≤ 4 * M := by
      have h1 : 1 ≤ Nat.log 2 #A + 1 := Nat.succ_pos _
      calc 4 * #A ^ 2 = 4 * (1 * #A ^ 2) := by ring
        _ ≤ 4 * M :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hcard_le 2))
    have hsplit : Eₘ[A] ≤ 8 * (Eₘ[Apos] + Eₘ[Aneg]) + 4 * #A ^ 2 := by
      calc Eₘ[A] ≤ Eₘ[A.erase 0] + 4 * #A ^ 2 :=
              mulEnergy_le_mulEnergy_erase_zero_add_four_mul_card_sq A
        _ = Eₘ[Apos ∪ Aneg] + 4 * #A ^ 2 := by rw [herase]
        _ ≤ 8 * (Eₘ[Apos] + Eₘ[Aneg]) + 4 * #A ^ 2 :=
              Nat.add_le_add_right (mulEnergy_union_le_eight_mul_add_of_not_mem_zero h0pos h0neg) _
    calc Eₘ[A] ≤ 8 * (Eₘ[Apos] + Eₘ[Aneg]) + 4 * #A ^ 2 := hsplit
      _ ≤ 8 * (5 * M + 5 * M) + 4 * M := by omega
      _ = 84 * (Nat.log 2 #A + 1) * #(A + A) ^ 2 := by dsimp only [M]; ring
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Solymosi's theorem for arbitrary finite nonempty sets of real numbers:
for every nonempty `A : Finset ℝ`,
`(Eₘ[A] : ℝ) ≤ (84 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ))`. -/
theorem solymosi_mulEnergy_le {A : Finset ℝ} (hA : A.Nonempty) :
    (Eₘ[A] : ℝ) ≤ (84 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) := by
  have hnat : (Eₘ[A] : ℝ) ≤ 84 * ((Nat.log 2 #A + 1 : ℕ) : ℝ) * (#(A + A) : ℝ) ^ 2 := by
    exact_mod_cast solymosi_mulEnergy_le_nat A
  have hlog := natLog_two_add_one_le_log_div hA.card_pos
  calc (Eₘ[A] : ℝ)
      ≤ 84 * ((Nat.log 2 #A + 1 : ℕ) : ℝ) * (#(A + A) : ℝ) ^ 2 := hnat
    _ ≤ 84 * (Real.log (2 * (#A : ℝ)) / Real.log 2) * (#(A + A) : ℝ) ^ 2 := by gcongr
    _ = (84 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) := by ring

/-- Doubling-constant corollary of Solymosi's theorem: if `A : Finset ℝ` is nonempty and
`(#(A + A) : ℝ) ≤ K * (#A : ℝ)`, then
`(Eₘ[A] : ℝ) ≤ (84 / Real.log 2) * K ^ 2 * (#A : ℝ) ^ 2 * Real.log (2 * (#A : ℝ))`. -/
theorem solymosi_mulEnergy_le_doubling {A : Finset ℝ} (hA : A.Nonempty) {K : ℝ}
    (hK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) :
    (Eₘ[A] : ℝ) ≤ (84 / Real.log 2) * K ^ 2 * (#A : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nonneg : 0 ≤ Real.log (2 * (#A : ℝ)) := by
    have h1 : (1 : ℝ) ≤ 2 * (#A : ℝ) := by
      have : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA.card_pos
      linarith
    exact Real.log_nonneg h1
  have hsq : (#(A + A) : ℝ) ^ 2 ≤ K ^ 2 * (#A : ℝ) ^ 2 := by
    calc (#(A + A) : ℝ) ^ 2 ≤ (K * (#A : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hK 2
      _ = K ^ 2 * (#A : ℝ) ^ 2 := mul_pow K _ 2
  calc (Eₘ[A] : ℝ)
      ≤ (84 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) :=
        solymosi_mulEnergy_le hA
    _ ≤ (84 / Real.log 2) * (K ^ 2 * (#A : ℝ) ^ 2) * Real.log (2 * (#A : ℝ)) := by gcongr
    _ = (84 / Real.log 2) * K ^ 2 * (#A : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) := by ring

/-- Existential constant form of Solymosi's multiplicative energy bound on `ℝ`. -/
theorem exists_const_solymosi_mulEnergy_le :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ, A.Nonempty →
      (Eₘ[A] : ℝ) ≤ C * (#(A + A) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) :=
  ⟨84 / Real.log 2, div_pos (by norm_num) (Real.log_pos (by norm_num)),
    fun _ hA ↦ solymosi_mulEnergy_le hA⟩

end SolymosiGeneral

/-! ### Non-Vacuity and Strictness Witnesses -/

section Witnesses

private lemma mulEnergy_image_intCast (S : Finset ℤ) :
    Eₘ[S.image (Int.cast : ℤ → ℝ)] = Eₘ[S] := by
  rw [mulEnergy, mulEnergy]
  symm
  refine Finset.card_bij
    (fun (x : (ℤ × ℤ) × ℤ × ℤ) _ ↦
      (((x.1.1 : ℝ), (x.1.2 : ℝ)), ((x.2.1 : ℝ), (x.2.2 : ℝ))))
    ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hx
    simp only [mem_filter, mem_product, mem_image] at hx ⊢
    refine ⟨⟨⟨⟨a₁, hx.1.1.1, rfl⟩, ⟨a₂, hx.1.1.2, rfl⟩⟩,
      ⟨b₁, hx.1.2.1, rfl⟩, ⟨b₂, hx.1.2.2, rfl⟩⟩, ?_⟩
    exact_mod_cast hx.2
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ _ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ _ h
    simp only [Prod.mk.injEq, Int.cast_inj] at h
    exact Prod.ext (Prod.ext h.1.1 h.1.2) (Prod.ext h.2.1 h.2.2)
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hx
    simp only [mem_filter, mem_product, mem_image] at hx
    obtain ⟨⟨⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩, ⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, rfl⟩⟩, heq⟩ := hx
    refine ⟨((x₁, x₂), (y₁, y₂)), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    refine ⟨⟨⟨hx₁, hx₂⟩, hy₁, hy₂⟩, ?_⟩
    exact_mod_cast heq

private lemma card_add_image_intCast (S : Finset ℤ) :
    #(S.image (Int.cast : ℤ → ℝ) + S.image (Int.cast : ℤ → ℝ)) = #(S + S) := by
  have himg : S.image (Int.cast : ℤ → ℝ) + S.image (Int.cast : ℤ → ℝ) =
      (S + S).image (Int.cast : ℤ → ℝ) := by
    ext x
    simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, Int.cast_add a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : ℝ), ⟨a, ha, rfl⟩, (b : ℝ), ⟨b, hb, rfl⟩, (Int.cast_add a b).symm⟩
  rw [himg, card_image_of_injective _ Int.cast_injective]

/-- Concrete witness for Solymosi's theorem on the positive set `A = {1, 2} ⊆ ℝ`:
`Eₘ[{1, 2}] = 6`, `#({1, 2} + {1, 2}) = 3`, and the Solymosi bound holds strictly (`6 < 90`). -/
theorem solymosi_mulEnergy_pair_one_two :
    let A : Finset ℝ := {1, 2}
    Eₘ[A] = 6 ∧ #(A + A) = 3 ∧
    (Eₘ[A] : ℝ) < (5 / Real.log 2) * (#(A + A) : ℝ) ^ 2 * Real.log (2 * (#A : ℝ)) := by
  let S : Finset ℤ := {1, 2}
  have hA : ({1, 2} : Finset ℝ) = S.image (Int.cast : ℤ → ℝ) := by
    simp [S]
  have hE : Eₘ[({1, 2} : Finset ℝ)] = 6 := by
    rw [hA, mulEnergy_image_intCast]
    decide
  have hsum : #( ({1, 2} : Finset ℝ) + {1, 2} ) = 3 := by
    rw [hA, card_add_image_intCast]
    decide
  have hcard : #({1, 2} : Finset ℝ) = 2 := by
    rw [hA, card_image_of_injective _ Int.cast_injective]
    decide
  refine ⟨hE, hsum, ?_⟩
  rw [hE, hsum, hcard]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log (2 * (2 : ℝ)) = 2 * Real.log 2 := by
    have : (2 : ℝ) * 2 = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    norm_num
  rw [Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, hlog4]
  have hrhs : (5 / Real.log 2) * (3 : ℝ) ^ 2 * (2 * Real.log 2) = 90 := by
    field_simp [hlog2_pos.ne']
    ring
  rw [hrhs]
  norm_num

/-- Concrete signed witness containing `0` on `A = {-1, 0, 1} ⊆ ℝ`:
`Eₘ[A] = 33`, `Eₘ[A.erase 0] = 8`, `#(A + A) = 5`, and `Eₘ[A] ≤ Eₘ[A.erase 0] + 4 * #A ^ 2`. -/
theorem solymosi_mulEnergy_signed_zero_witness :
    let A : Finset ℝ := {-1, 0, 1}
    Eₘ[A] = 33 ∧ Eₘ[A.erase 0] = 8 ∧ #(A + A) = 5 ∧ Eₘ[A] ≤ Eₘ[A.erase 0] + 4 * #A ^ 2 := by
  let S : Finset ℤ := {-1, 0, 1}
  have hA : ({-1, 0, 1} : Finset ℝ) = S.image (Int.cast : ℤ → ℝ) := by
    simp [S]
  have hA0 : ({-1, 0, 1} : Finset ℝ).erase 0 = (S.erase 0).image (Int.cast : ℤ → ℝ) := by
    rw [hA]
    ext x
    simp only [mem_erase, mem_image]
    constructor
    · rintro ⟨hx0, a, ha, rfl⟩
      exact ⟨a, ⟨by exact_mod_cast hx0, ha⟩, rfl⟩
    · rintro ⟨a, ⟨ha0, haS⟩, rfl⟩
      exact ⟨by exact_mod_cast ha0, a, haS, rfl⟩
  have hE : Eₘ[({-1, 0, 1} : Finset ℝ)] = 33 := by
    rw [hA, mulEnergy_image_intCast]
    decide
  have hE0 : Eₘ[({-1, 0, 1} : Finset ℝ).erase 0] = 8 := by
    rw [hA0, mulEnergy_image_intCast]
    decide
  have hsum : #( ({-1, 0, 1} : Finset ℝ) + {-1, 0, 1} ) = 5 := by
    rw [hA, card_add_image_intCast]
    decide
  exact ⟨hE, hE0, hsum, mulEnergy_le_mulEnergy_erase_zero_add_four_mul_card_sq _⟩

end Witnesses

end Finset
