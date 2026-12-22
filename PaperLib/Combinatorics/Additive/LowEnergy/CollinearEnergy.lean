/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

import PaperLib.Combinatorics.PlanarIncidence.RichLines

/-!
# Fiber Convolution Cauchy–Schwarz and Planar Collinear-Triples Energy Bounds

This module establishes the incidence-geometric core of the unconditional sum-product energy
decomposition over `ℝ` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
combining a fiberwise multiplicative-convolution Cauchy–Schwarz inequality with a planar
collinear-triples reduction to `AffineSubspace.pointLineIncidences_le_szemerediTrotter` and
`AffineSubspace.card_planarRichPairLines_le`:

1. **Fiber convolution Cauchy–Schwarz
   (`PaperLib.Finset.pow_four_mul_mulEnergy_le_card_sq_mul_sum`)**: in any magma `α`, if every
   element `q ∈ Q` belongs to at least `σ ≥ 0` fibers `X y` across `y ∈ R`, then
   `σ ^ 4 * Eₘ[Q] ≤ (#R) ^ 2 * ∑ y₁ ∈ R, ∑ y₂ ∈ R, Eₘ[X y₁, X y₂]`.
2. **Planar collinear-triples sum-shell bound
   (`PaperLib.Finset.sum_mulEnergy_filter_add_mem_le`)**: for any finite subsets `Q, R, S ⊆ ℝ` with
   `0 ∉ Q`, off-diagonal multiplicative quadruples across the additive fibers
   `X y = {q ∈ Q : q + y ∈ S}` inject into collinear planar triples with one point in `R × R` and
   two distinct points in `S × S`, yielding a dyadic Szemerédi–Trotter bound on
   `∑ y₁ ∈ R, ∑ y₂ ∈ R, Eₘ[X y₁, X y₂]`.
3. **Regularized degree-shell energy bound
   (`PaperLib.Finset.pow_four_mul_mulEnergy_le_of_degree_bounds`)**: combines the lower and upper
   degree bounds `σ ≤ deg(q) ≤ 2 * σ` on `q ∈ Q` into a single upper bound on `σ ^ 4 * Eₘ[Q]`.

## Main declarations

* `PaperLib.Finset.pow_four_mul_mulEnergy_le_card_sq_mul_sum`: general fiberwise Cauchy–Schwarz
  lower bound for multiplicative energy in any magma.
* `PaperLib.Finset.sum_mulEnergy_filter_add_mem_le`: planar collinear-triples Szemerédi–Trotter
  upper bound on the summed cross-fiber multiplicative energy over `ℝ`.
* `PaperLib.Finset.pow_four_mul_mulEnergy_le_of_degree_bounds`: combined multiplicative energy
  bound on a degree-regularized subset `Q ⊆ ℝ \ {0}`.

## References

* Oliver Roche-Newton, Audie Warren, *Additive and multiplicative Sidon sets*, arXiv:2103.13066
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Pointwise Combinatorics.Additive

namespace PaperLib.Finset

/-! ### 1. Fiber Convolution Cauchy–Schwarz Inequality -/

section FiberCauchySchwarz

private theorem mul_deg_le_sum_fiber_prod {α ι : Type*} [Mul α] [DecidableEq α]
    (Q : Finset α) (R : Finset ι) (X : ι → Finset α) (x : α) :
    ∑ p ∈ (Q ×ˢ Q).filter (fun p ↦ p.1 * p.2 = x),
        #(R.filter fun y ↦ p.1 ∈ X y) * #(R.filter fun y ↦ p.2 ∈ X y) ≤
      ∑ z ∈ R ×ˢ R, #((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) := by
  classical
  let F := (Q ×ˢ Q).filter fun p ↦ p.1 * p.2 = x
  have hprod : ∀ p : α × α,
      #(R.filter fun y ↦ p.1 ∈ X y) * #(R.filter fun y ↦ p.2 ∈ X y) =
        ∑ z ∈ R ×ˢ R, if p.1 ∈ X z.1 ∧ p.2 ∈ X z.2 then 1 else 0 := fun p ↦ by
    rw [← card_product, ← sum_filter, ← card_eq_sum_ones]
    congr 1
    ext ⟨y₁, y₂⟩
    simp only [mem_product, mem_filter]
    tauto
  change ∑ p ∈ F, _ ≤ _
  simp_rw [hprod]
  rw [sum_comm]
  refine sum_le_sum fun z _ ↦ ?_
  rw [← sum_filter, ← card_eq_sum_ones]
  refine card_le_card fun p hp ↦ ?_
  simp only [F, mem_filter, mem_product] at hp ⊢
  exact ⟨⟨hp.2.1, hp.2.2⟩, hp.1.2⟩

/-- **Fiberwise Cauchy–Schwarz inequality for multiplicative energy**: in any magma `α`, if every
element `q ∈ Q` lies in at least `σ ≥ 0` fibers `X y` for `y ∈ R`, then
`σ ^ 4 * (Eₘ[Q] : ℝ) ≤ (#R : ℝ) ^ 2 * ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ)`. -/
theorem pow_four_mul_mulEnergy_le_card_sq_mul_sum {α ι : Type*} [Mul α] [DecidableEq α]
    (Q : Finset α) (R : Finset ι) (X : ι → Finset α) {σ : ℝ} (hσ : 0 ≤ σ)
    (hdeg : ∀ q ∈ Q, σ ≤ (#(R.filter fun y ↦ q ∈ X y) : ℝ)) :
    σ ^ 4 * (Eₘ[Q] : ℝ) ≤
      (#R : ℝ) ^ 2 * ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) := by
  classical
  have hpointwise : ∀ x ∈ Q * Q,
      σ ^ 4 * (#((Q ×ˢ Q).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 ≤
        (#(R ×ˢ R) : ℝ) *
          ∑ z ∈ R ×ˢ R, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 := by
    intro x _
    set F_Q := (Q ×ˢ Q).filter fun p ↦ p.1 * p.2 = x
    have hlo : σ ^ 2 * (#F_Q : ℝ) ≤
        ∑ z ∈ R ×ˢ R, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) := by
      calc σ ^ 2 * (#F_Q : ℝ)
          = ∑ _p ∈ F_Q, σ * σ := by
              rw [sum_const, nsmul_eq_mul]
              ring
        _ ≤ ∑ p ∈ F_Q,
              (#(R.filter fun y ↦ p.1 ∈ X y) : ℝ) *
                (#(R.filter fun y ↦ p.2 ∈ X y) : ℝ) := by
            refine sum_le_sum fun p hp ↦ ?_
            have hpQ := mem_product.mp (mem_filter.mp hp).1
            exact mul_le_mul (hdeg p.1 hpQ.1) (hdeg p.2 hpQ.2) hσ (Nat.cast_nonneg _)
        _ ≤ ∑ z ∈ R ×ˢ R, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) := by
            exact_mod_cast mul_deg_le_sum_fiber_prod Q R X x
    have hsq : (σ ^ 2 * (#F_Q : ℝ)) ^ 2 ≤
        (∑ z ∈ R ×ˢ R, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlo 2
    have hcs := sum_mul_sq_le_sq_mul_sq (R ×ˢ R) (fun _ ↦ (1 : ℝ))
      (fun z ↦ (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
    calc σ ^ 4 * (#F_Q : ℝ) ^ 2
        = (σ ^ 2 * (#F_Q : ℝ)) ^ 2 := by ring
      _ ≤ (#(R ×ˢ R) : ℝ) *
            ∑ z ∈ R ×ˢ R, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 :=
          hsq.trans hcs
  have hfiber_le : ∀ z : ι × ι,
      ∑ x ∈ Q * Q, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 ≤
        (Eₘ[X z.1, X z.2] : ℝ) := fun z ↦ by
    let g : α → ℝ := fun x ↦ (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2
    have hzero : ∑ x ∈ (Q * Q).filter (fun x ↦ x ∉ X z.1 * X z.2), g x = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      rw [mem_filter] at hx
      have hemp : (X z.1 ×ˢ X z.2).filter (fun p ↦ p.1 * p.2 = x) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        rw [mem_filter, mem_product] at hp
        exact hx.2 (hp.2 ▸ mul_mem_mul hp.1.1 hp.1.2)
      simp [g, hemp]
    have hsplit := sum_filter_add_sum_filter_not (Q * Q) (fun x ↦ x ∈ X z.1 * X z.2) g
    have hsub : ∑ x ∈ Q * Q, g x = ∑ x ∈ (Q * Q).filter (fun x ↦ x ∈ X z.1 * X z.2), g x := by
      linarith
    change ∑ x ∈ Q * Q, g x ≤ (Eₘ[X z.1, X z.2] : ℝ)
    rw [hsub]
    calc ∑ x ∈ (Q * Q).filter (fun x ↦ x ∈ X z.1 * X z.2), g x
        ≤ ∑ x ∈ X z.1 * X z.2, g x := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
          intro x hx
          exact (mem_filter.mp hx).2
      _ = (Eₘ[X z.1, X z.2] : ℝ) := by
          dsimp only [g]
          exact_mod_cast (mulEnergy_eq_sum_sq' (X z.1) (X z.2)).symm
  have hQ_eq : (Eₘ[Q] : ℝ) =
      ∑ x ∈ Q * Q, (#((Q ×ˢ Q).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 := by
    exact_mod_cast mulEnergy_eq_sum_sq' Q Q
  calc σ ^ 4 * (Eₘ[Q] : ℝ)
      = ∑ x ∈ Q * Q, σ ^ 4 * (#((Q ×ˢ Q).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 := by
          rw [hQ_eq, mul_sum]
    _ ≤ ∑ x ∈ Q * Q, (#(R ×ˢ R) : ℝ) *
          ∑ z ∈ R ×ˢ R, (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 :=
        sum_le_sum hpointwise
    _ = (#(R ×ˢ R) : ℝ) *
          ∑ z ∈ R ×ˢ R, ∑ x ∈ Q * Q,
            (#((X z.1 ×ˢ X z.2).filter fun p ↦ p.1 * p.2 = x) : ℝ) ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ ≤ (#(R ×ˢ R) : ℝ) * ∑ z ∈ R ×ˢ R, (Eₘ[X z.1, X z.2] : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ hfiber_le z) (Nat.cast_nonneg _)
    _ = (#R : ℝ) ^ 2 * ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) := by
        rw [card_product, Nat.cast_mul, sq, sum_product]

end FiberCauchySchwarz

/-! ### 2. Planar Collinear-Triples Geometry and Szemerédi–Trotter Bucketing -/

section PlanarCollinearTriples

private noncomputable def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 y

private theorem planarPt_coords_and_inj (x₁ y₁ x₂ y₂ : ℝ) :
    planarPt x₁ y₁ 0 = x₁ ∧
      planarPt x₁ y₁ 1 = y₁ ∧
      (planarPt x₁ y₁ = planarPt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂) := by
  have h0 : ∀ a b : ℝ, planarPt a b 0 = a := fun a b ↦ by
    simp [planarPt]
  have h1 : ∀ a b : ℝ, planarPt a b 1 = b := fun a b ↦ by
    simp [planarPt]
  refine ⟨h0 x₁ y₁, h1 x₁ y₁, ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩⟩
  exact ⟨by rw [← h0 x₁ y₁, ← h0 x₂ y₂, h], by rw [← h1 x₁ y₁, ← h1 x₂ y₂, h]⟩

private noncomputable def planarGrid (A : Finset ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (A ×ˢ A).image fun p ↦ planarPt p.1 p.2

private theorem card_planarGrid (A : Finset ℝ) :
    #(planarGrid A) = #A ^ 2 := by
  rw [planarGrid, card_image_of_injOn, card_product, sq]
  intro p₁ _ p₂ _ h
  obtain ⟨hx, hy⟩ := (planarPt_coords_and_inj p₁.1 p₁.2 p₂.1 p₂.2).2.2.mp h
  exact Prod.ext hx hy

private theorem finrank_and_nonvertical_line {p q : EuclideanSpace ℝ (Fin 2)}
    (hpq0 : p 0 ≠ q 0) (S : Finset ℝ) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 ∧
      AffineSubspace.pointLineIncidences (planarGrid S) {line[ℝ, p, q]} ≤ #S := by
  classical
  have hpq : p ≠ q := fun h ↦ hpq0 (congrArg (· 0) h)
  have hdim : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  refine ⟨hdim, ?_⟩
  rw [AffineSubspace.pointLineIncidences_singleton_right]
  refine card_le_card_of_injOn (fun u ↦ u 0) ?_ ?_
  · intro u hu
    rw [mem_coe, mem_filter] at hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu.1
    rw [mem_coe]
    dsimp only
    rw [(planarPt_coords_and_inj z.1 z.2 0 0).1]
    exact (mem_product.mp hz).1
  · intro u₁ hu₁ u₂ hu₂ hu0
    rw [mem_coe, mem_filter] at hu₁ hu₂
    have hvsub : u₁ -ᵥ u₂ ∈ vectorSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hu₁.2 hu₂.2
    rw [vectorSpan_pair, Submodule.mem_span_singleton] at hvsub
    obtain ⟨t, ht⟩ := hvsub
    have ht0 : t * (p 0 - q 0) = u₁ 0 - u₂ 0 := congrArg (· 0) ht
    have hd : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr hpq0
    have ht_zero : t = 0 := by
      have hmul0 : t * (p 0 - q 0) = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_right hd
    rw [ht_zero, zero_smul] at ht
    exact sub_eq_zero.mp ht.symm

private theorem collinear_triple_props {S : Finset ℝ} {y₁ y₂ a₁ a₂ b₁ b₂ : ℝ}
    (ha₁0 : a₁ ≠ 0) (ha₂0 : a₂ ≠ 0) (ha₁₂ : a₁ ≠ a₂)
    (hy₁a₁ : a₁ + y₁ ∈ S) (hy₂b₂ : b₂ + y₂ ∈ S)
    (hy₁a₂ : a₂ + y₁ ∈ S) (hy₂b₁ : b₁ + y₂ ∈ S)
    (hmul : a₁ * b₁ = a₂ * b₂) :
    let P₀ := planarPt y₁ y₂
    let P₁ := planarPt (y₁ + a₁) (y₂ + b₂)
    let P₂ := planarPt (y₁ + a₂) (y₂ + b₁)
    let ℓ := line[ℝ, P₀, P₁]
    P₁ ∈ planarGrid S ∧
      P₂ ∈ planarGrid S ∧
      P₁ ∈ ℓ ∧
      P₂ ∈ ℓ ∧
      2 ≤ AffineSubspace.pointLineIncidences (planarGrid S) {ℓ} := by
  classical
  dsimp only
  set P₀ := planarPt y₁ y₂
  set P₁ := planarPt (y₁ + a₁) (y₂ + b₂)
  set P₂ := planarPt (y₁ + a₂) (y₂ + b₁)
  set ℓ := line[ℝ, P₀, P₁]
  have hP₁S : P₁ ∈ planarGrid S := mem_image.mpr
    ⟨(y₁ + a₁, y₂ + b₂), mem_product.mpr ⟨add_comm y₁ a₁ ▸ hy₁a₁, add_comm y₂ b₂ ▸ hy₂b₂⟩, rfl⟩
  have hP₂S : P₂ ∈ planarGrid S := mem_image.mpr
    ⟨(y₁ + a₂, y₂ + b₁), mem_product.mpr ⟨add_comm y₁ a₂ ▸ hy₁a₂, add_comm y₂ b₁ ▸ hy₂b₁⟩, rfl⟩
  have hP₀0 : P₀ 0 = y₁ := (planarPt_coords_and_inj y₁ y₂ 0 0).1
  have hP₀1 : P₀ 1 = y₂ := (planarPt_coords_and_inj y₁ y₂ 0 0).2.1
  have hP₁0 : P₁ 0 = y₁ + a₁ := (planarPt_coords_and_inj (y₁ + a₁) (y₂ + b₂) 0 0).1
  have hP₁1 : P₁ 1 = y₂ + b₂ := (planarPt_coords_and_inj (y₁ + a₁) (y₂ + b₂) 0 0).2.1
  have hP₂0 : P₂ 0 = y₁ + a₂ := (planarPt_coords_and_inj (y₁ + a₂) (y₂ + b₁) 0 0).1
  have hP₂1 : P₂ 1 = y₂ + b₁ := (planarPt_coords_and_inj (y₁ + a₂) (y₂ + b₁) 0 0).2.1
  have h01_ne : P₀ 0 ≠ P₁ 0 := by
    rw [hP₀0, hP₁0]
    intro h
    exact ha₁0 (by linarith)
  have h02_ne : P₀ 0 ≠ P₂ 0 := by
    rw [hP₀0, hP₂0]
    intro h
    exact ha₂0 (by linarith)
  have hline_eq : line[ℝ, P₀, P₁] = line[ℝ, P₀, P₂] := by
    rw [AffineSubspace.planarLine_eq_iff_slope_eq h01_ne h02_ne]
    rw [hP₀0, hP₀1, hP₁0, hP₁1, hP₂0, hP₂1]
    have hd₁ : y₁ - (y₁ + a₁) ≠ 0 := by
      intro h
      exact ha₁0 (by linarith)
    have hd₂ : y₁ - (y₁ + a₂) ≠ 0 := by
      intro h
      exact ha₂0 (by linarith)
    rw [div_eq_div_iff hd₁ hd₂]
    linear_combination -hmul
  have hP₁ℓ : P₁ ∈ ℓ := right_mem_affineSpan_pair ℝ P₀ P₁
  have hP₂ℓ : P₂ ∈ ℓ := by
    change P₂ ∈ line[ℝ, P₀, P₁]
    rw [hline_eq]
    exact right_mem_affineSpan_pair ℝ P₀ P₂
  have hP₁₂_ne : P₁ ≠ P₂ := by
    intro h
    have hc : P₁ 0 = P₂ 0 := congrArg (· 0) h
    rw [hP₁0, hP₂0] at hc
    exact ha₁₂ (by linarith)
  have h2_le : 2 ≤ AffineSubspace.pointLineIncidences (planarGrid S) {ℓ} := by
    rw [AffineSubspace.pointLineIncidences_singleton_right]
    have hsub : ({P₁, P₂} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆
        (planarGrid S).filter (· ∈ ℓ) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_filter.mpr ⟨hP₁S, hP₁ℓ⟩
      · rw [mem_singleton.mp hx']
        exact mem_filter.mpr ⟨hP₂S, hP₂ℓ⟩
    exact (card_pair hP₁₂_ne).symm.le.trans (card_le_card hsub)
  exact ⟨hP₁S, hP₂S, hP₁ℓ, hP₂ℓ, h2_le⟩

private theorem shell_incidence_real_bound (R S : Finset ℝ) {D t : ℕ}
    (ht2 : 2 ≤ t) (htS : t ≤ #S) (hDt : #S ^ 2 ≤ D * t) :
    let P_R := planarGrid R
    let P_S := planarGrid S
    let L_t := AffineSubspace.planarRichPairLines P_S t
    4 * (t : ℝ) ^ 2 * (AffineSubspace.pointLineIncidences P_R L_t : ℝ) ≤
      4624 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) +
        16 * (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2 +
        16448 * (D : ℝ) * (#S : ℝ) ^ 2 := by
  dsimp only
  set P_R := planarGrid R
  set P_S := planarGrid S
  set L_t := AffineSubspace.planarRichPairLines P_S t
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    linarith
  have htS_real : (t : ℝ) ≤ (#S : ℝ) := by exact_mod_cast htS
  have hPR_card : (#P_R : ℝ) = (#R : ℝ) ^ 2 := by exact_mod_cast card_planarGrid R
  have hPS_card : (#P_S : ℝ) = (#S : ℝ) ^ 2 := by exact_mod_cast card_planarGrid S
  have hLt_raw := AffineSubspace.card_planarRichPairLines_le P_S ht2
  rw [hPS_card] at hLt_raw
  have hS_pow4 : ((#S : ℝ) ^ 2) ^ 2 = (#S : ℝ) ^ 4 := by ring
  rw [hS_pow4] at hLt_raw
  have hterm2_le : (#S : ℝ) ^ 2 / (t : ℝ) ≤ (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ ht_pos (pow_pos ht_pos 3)]
    have hsq : (t : ℝ) ^ 2 ≤ (#S : ℝ) ^ 2 := pow_le_pow_left₀ ht_pos.le htS_real 2
    calc (#S : ℝ) ^ 2 * (t : ℝ) ^ 3
        = ((#S : ℝ) ^ 2 * (t : ℝ)) * (t : ℝ) ^ 2 := by ring
      _ ≤ ((#S : ℝ) ^ 2 * (t : ℝ)) * (#S : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (#S : ℝ) ^ 4 * (t : ℝ) := by ring
  have hLt_le_4112 : (#L_t : ℝ) ≤ 4112 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 := by
    have h16 : 16 * (#S : ℝ) ^ 2 / (t : ℝ) ≤ 16 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 := by
      have h1 : 16 * (#S : ℝ) ^ 2 / (t : ℝ) = 16 * ((#S : ℝ) ^ 2 / (t : ℝ)) := by ring
      have h2 : 16 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 = 16 * ((#S : ℝ) ^ 4 / (t : ℝ) ^ 3) := by ring
      linarith
    have hsum : 4096 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 + 16 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 =
        4112 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 := by ring
    linarith
  have hLt_cube : (#L_t : ℝ) ≤ (17 * (#S : ℝ) ^ (4 / 3 : ℝ) / (t : ℝ)) ^ 3 := by
    have hS43 : ((#S : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = (#S : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hrhs : (17 * (#S : ℝ) ^ (4 / 3 : ℝ) / (t : ℝ)) ^ 3 =
        4913 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 := by
      rw [div_pow, mul_pow, hS43]
      norm_num
    rw [hrhs]
    have hnonneg : 0 ≤ (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 := by positivity
    have h4112 : 4112 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 =
        4112 * ((#S : ℝ) ^ 4 / (t : ℝ) ^ 3) := by ring
    have h4913 : 4913 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3 =
        4913 * ((#S : ℝ) ^ 4 / (t : ℝ) ^ 3) := by ring
    linarith
  have hLt_rpow : (#L_t : ℝ) ^ (2 / 3 : ℝ) ≤
      289 * (#S : ℝ) ^ (8 / 3 : ℝ) / (t : ℝ) ^ 2 := by
    calc (#L_t : ℝ) ^ (2 / 3 : ℝ)
        ≤ ((17 * (#S : ℝ) ^ (4 / 3 : ℝ) / (t : ℝ)) ^ (3 : ℕ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hLt_cube (by norm_num)
      _ = (17 * (#S : ℝ) ^ (4 / 3 : ℝ) / (t : ℝ)) ^ (2 : ℝ) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
          norm_num
      _ = (17 * (#S : ℝ) ^ (4 / 3 : ℝ) / (t : ℝ)) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      _ = 289 * (#S : ℝ) ^ (8 / 3 : ℝ) / (t : ℝ) ^ 2 := by
          rw [div_pow, mul_pow, ← Real.rpow_natCast ((#S : ℝ) ^ (4 / 3 : ℝ)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
  have hPR_rpow : (#P_R : ℝ) ^ (2 / 3 : ℝ) = (#R : ℝ) ^ (4 / 3 : ℝ) := by
    rw [hPR_card, ← Real.rpow_natCast (#R : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hst := AffineSubspace.pointLineIncidences_le_szemerediTrotter P_R L_t
    fun _ hℓ ↦ AffineSubspace.finrank_direction_of_mem_planarRichPairLines hℓ
  rw [hPR_rpow, hPR_card] at hst
  have hpart1 : 16 * (t : ℝ) ^ 2 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#L_t : ℝ) ^ (2 / 3 : ℝ) ≤
      4624 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) := by
    calc 16 * (t : ℝ) ^ 2 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#L_t : ℝ) ^ (2 / 3 : ℝ)
        ≤ 16 * (t : ℝ) ^ 2 * (#R : ℝ) ^ (4 / 3 : ℝ) *
            (289 * (#S : ℝ) ^ (8 / 3 : ℝ) / (t : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hLt_rpow (by positivity)
      _ = 4624 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) := by
          field_simp [ht_pos.ne']
          ring
  have hpart2 : 16 * (t : ℝ) ^ 2 * (#R : ℝ) ^ 2 ≤ 16 * (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2 := by
    have hsq : (t : ℝ) ^ 2 ≤ (#S : ℝ) ^ 2 := pow_le_pow_left₀ ht_pos.le htS_real 2
    nlinarith [sq_nonneg (#R : ℝ)]
  have hpart3 : 4 * (t : ℝ) ^ 2 * (#L_t : ℝ) ≤ 16448 * (D : ℝ) * (#S : ℝ) ^ 2 := by
    have hS2_le_Dt : (#S : ℝ) ^ 2 ≤ (D : ℝ) * (t : ℝ) := by exact_mod_cast hDt
    have hdiv_le : (#S : ℝ) ^ 2 / (t : ℝ) ≤ (D : ℝ) := (div_le_iff₀ ht_pos).mpr hS2_le_Dt
    calc 4 * (t : ℝ) ^ 2 * (#L_t : ℝ)
        ≤ 4 * (t : ℝ) ^ 2 * (4112 * (#S : ℝ) ^ 4 / (t : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hLt_le_4112 (by positivity)
      _ = 16448 * (#S : ℝ) ^ 2 * ((#S : ℝ) ^ 2 / (t : ℝ)) := by
          field_simp [ht_pos.ne']
          ring
      _ ≤ 16448 * (#S : ℝ) ^ 2 * (D : ℝ) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = 16448 * (D : ℝ) * (#S : ℝ) ^ 2 := by ring
  have hmul_st := mul_le_mul_of_nonneg_left hst (by positivity : (0 : ℝ) ≤ 4 * (t : ℝ) ^ 2)
  linarith

/-- **Planar collinear-triples sum-shell bound**: for any finite subsets `Q, R, S ⊆ ℝ` with
`0 ∉ Q`, writing `D = ∑ y ∈ R, #{q ∈ Q : q + y ∈ S}`, the summed cross-fiber multiplicative
energy across `y₁, y₂ ∈ R` satisfies the Szemerédi–Trotter incidence bound with `Nat.log 2 #S + 1`
dyadic richness shells. -/
theorem sum_mulEnergy_filter_add_mem_le {Q R S : Finset ℝ} (hQ0 : (0 : ℝ) ∉ Q) :
    let D : ℕ := ∑ y ∈ R, #(Q.filter fun q ↦ q + y ∈ S)
    ∑ y₁ ∈ R, ∑ y₂ ∈ R,
        (Eₘ[Q.filter fun q ↦ q + y₁ ∈ S, Q.filter fun q ↦ q + y₂ ∈ S] : ℝ) ≤
      16449 * ((Nat.log 2 #S + 1 : ℕ) : ℝ) *
        ((D : ℝ) ^ 2 + (D : ℝ) * (#S : ℝ) ^ 2 +
          (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) +
          (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2) := by
  classical
  intro D
  let X : ℝ → Finset ℝ := fun y ↦ Q.filter fun q ↦ q + y ∈ S
  by_cases hD0 : D = 0
  · have hX_emp : ∀ y ∈ R, X y = ∅ := by
      intro y hy
      exact card_eq_zero.mp ((sum_eq_zero_iff.mp hD0) y hy)
    have hlhs0 : ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) = 0 := by
      refine sum_eq_zero fun y₁ hy₁ ↦ sum_eq_zero fun y₂ _ ↦ ?_
      rw [hX_emp y₁ hy₁, mulEnergy_empty_left, Nat.cast_zero]
    change ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) ≤ _
    rw [hlhs0]
    exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
      (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  · have hD_pos : 0 < D := Nat.pos_of_ne_zero hD0
    let G' : Finset (ℝ × ℝ) := (R ×ˢ Q).filter fun yq ↦ yq.2 + yq.1 ∈ S
    have hG'_card : #G' = D := by
      dsimp only [G', D]
      simp_rw [card_eq_sum_ones, sum_filter, sum_product]
    let T : Finset ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      (R ×ˢ R).biUnion fun z ↦
        ({z} : Finset (ℝ × ℝ)) ×ˢ
          (((X z.1 ×ˢ X z.1) ×ˢ (X z.2 ×ˢ X z.2)).filter
            fun q ↦ q.1.1 * q.2.1 = q.1.2 * q.2.2)
    have hT_eq : ∑ y₁ ∈ R, ∑ y₂ ∈ R, Eₘ[X y₁, X y₂] = #T := by
      dsimp only [T]
      rw [card_biUnion]
      · rw [← sum_product R R (fun z ↦ Eₘ[X z.1, X z.2])]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [card_product, card_singleton, one_mul]
        rfl
      · intro z₁ _ z₂ _ hne
        simp only [Function.onFun, disjoint_left, mem_product, mem_singleton]
        rintro ⟨_, _⟩ ⟨rfl, _⟩ ⟨hz, _⟩
        exact hne hz
    have hT_mem : ∀ s ∈ T,
        s.1.1 ∈ R ∧ s.1.2 ∈ R ∧
          s.2.1.1 ∈ X s.1.1 ∧ s.2.1.2 ∈ X s.1.1 ∧
          s.2.2.1 ∈ X s.1.2 ∧ s.2.2.2 ∈ X s.1.2 ∧
          s.2.1.1 * s.2.2.1 = s.2.1.2 * s.2.2.2 := by
      rintro ⟨⟨y₁, y₂⟩, ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ hs
      simp only [T, mem_biUnion, mem_product, mem_singleton, mem_filter] at hs
      obtain ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, hz_eq, ⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, hmul⟩ := hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz_eq
      exact ⟨hz₁, hz₂, ha₁, ha₂, hb₁, hb₂, hmul⟩
    let T_diag := T.filter fun s ↦ s.2.1.1 = s.2.1.2
    let T_off := T.filter fun s ↦ s.2.1.1 ≠ s.2.1.2
    have hT_split : #T = #T_diag + #T_off := by
      have h := sum_filter_add_sum_filter_not T (fun s ↦ s.2.1.1 = s.2.1.2) (fun _ ↦ (1 : ℕ))
      simp only [sum_const, smul_eq_mul, mul_one] at h
      exact h.symm
    have hdiag_le : #T_diag ≤ D ^ 2 := by
      rw [← hG'_card, sq, ← card_product]
      refine card_le_card_of_injOn
        (fun s ↦ ((s.1.1, s.2.1.1), (s.1.2, s.2.2.1))) ?_ ?_
      · intro s hs
        obtain ⟨hsT, _⟩ := mem_filter.mp hs
        obtain ⟨hy₁, hy₂, ha₁, _, hb₁, _, _⟩ := hT_mem s hsT
        obtain ⟨ha₁Q, ha₁S⟩ := mem_filter.mp ha₁
        obtain ⟨hb₁Q, hb₁S⟩ := mem_filter.mp hb₁
        exact mem_coe.mpr (mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy₁, ha₁Q⟩, ha₁S⟩,
           mem_filter.mpr ⟨mem_product.mpr ⟨hy₂, hb₁Q⟩, hb₁S⟩⟩)
      · rintro ⟨⟨y₁, y₂⟩, ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ hs
          ⟨⟨y₁', y₂'⟩, ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩⟩ hs' heq
        obtain ⟨hsT, ha_eq⟩ := mem_filter.mp (mem_coe.mp hs)
        obtain ⟨hsT', ha_eq'⟩ := mem_filter.mp (mem_coe.mp hs')
        obtain ⟨_, _, ha₁, _, _, _, hmul⟩ := hT_mem _ hsT
        obtain ⟨_, _, ha₁', _, _, _, hmul'⟩ := hT_mem _ hsT'
        dsimp only at ha_eq ha_eq' hmul hmul' heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := heq
        subst ha_eq
        subst ha_eq'
        have ha₁0 : a₁ ≠ 0 := fun h ↦ hQ0 (h ▸ (mem_filter.mp ha₁).1)
        have hb_eq : b₁ = b₂ := mul_left_cancel₀ ha₁0 hmul
        have hb_eq' : b₁ = b₂' := mul_left_cancel₀ ha₁0 hmul'
        rw [← hb_eq, ← hb_eq']
    let P_R := planarGrid R
    let P_S := planarGrid S
    let L₀ : ℕ := max 2 (#S ^ 2 / D + 1)
    have hL₀_ge2 : 2 ≤ L₀ := le_max_left 2 _
    have hL₀_pos : 0 < L₀ := by omega
    have hS2_lt_DL₀ : #S ^ 2 < D * L₀ := by
      have h1 : #S ^ 2 < D * (#S ^ 2 / D + 1) := Nat.lt_mul_div_succ (#S ^ 2) hD_pos
      have h2 : D * (#S ^ 2 / D + 1) ≤ D * L₀ := Nat.mul_le_mul_left D (le_max_right 2 _)
      omega
    have hD2L₀_le : D ^ 2 * L₀ ≤ 3 * D ^ 2 + D * #S ^ 2 := by
      have hmax : L₀ ≤ 2 + (#S ^ 2 / D + 1) :=
        max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      have hDL₀ : D * L₀ ≤ 3 * D + #S ^ 2 := by
        calc D * L₀ ≤ D * (2 + (#S ^ 2 / D + 1)) := Nat.mul_le_mul_left D hmax
          _ = 3 * D + D * (#S ^ 2 / D) := by ring
          _ ≤ 3 * D + #S ^ 2 := Nat.add_le_add_left (Nat.mul_div_le (#S ^ 2) D) _
      calc D ^ 2 * L₀ = D * (D * L₀) := by ring
        _ ≤ D * (3 * D + #S ^ 2) := Nat.mul_le_mul_left D hDL₀
        _ = 3 * D ^ 2 + D * #S ^ 2 := by ring
    let linePair : (ℝ × ℝ) × (ℝ × ℝ) → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun p ↦ line[ℝ, planarPt p.1.1 p.2.1, planarPt (p.1.1 + p.1.2) (p.2.1 + p.2.2)]
    let lineSext : ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) →
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun s ↦ linePair ((s.1.1, s.2.1.1), (s.1.2, s.2.2.2))
    let T_low := T_off.filter fun s ↦
      AffineSubspace.pointLineIncidences P_S {lineSext s} < L₀
    let T_high := T_off.filter fun s ↦
      L₀ ≤ AffineSubspace.pointLineIncidences P_S {lineSext s}
    have hToff_split : #T_off = #T_low + #T_high := by
      have h := sum_filter_add_sum_filter_not T_off
        (fun s ↦ AffineSubspace.pointLineIncidences P_S {lineSext s} < L₀) (fun _ ↦ (1 : ℕ))
      simp only [sum_const, smul_eq_mul, mul_one, not_lt] at h
      exact h.symm
    have hlow_le : #T_low ≤ D ^ 2 * L₀ := by
      let Pairs_low := (G' ×ˢ G').filter fun p ↦
        AffineSubspace.pointLineIncidences P_S {linePair p} < L₀
      let U_low := Pairs_low.biUnion fun p ↦
        ({p} : Finset ((ℝ × ℝ) × (ℝ × ℝ))) ×ˢ (P_S.filter (· ∈ linePair p))
      have hinj_low : #T_low ≤ #U_low := by
        refine card_le_card_of_injOn
          (fun s ↦ (((s.1.1, s.2.1.1), (s.1.2, s.2.2.2)),
            planarPt (s.1.1 + s.2.1.2) (s.1.2 + s.2.2.1))) ?_ ?_
        · intro s hs
          obtain ⟨hs_off, hinc_lt⟩ := mem_filter.mp (mem_coe.mp hs)
          obtain ⟨hsT, ha₁₂⟩ := mem_filter.mp hs_off
          obtain ⟨hy₁, hy₂, ha₁, ha₂, hb₁, hb₂, hmul⟩ := hT_mem s hsT
          obtain ⟨ha₁Q, ha₁S⟩ := mem_filter.mp ha₁
          obtain ⟨ha₂Q, ha₂S⟩ := mem_filter.mp ha₂
          obtain ⟨_, hb₁S⟩ := mem_filter.mp hb₁
          obtain ⟨hb₂Q, hb₂S⟩ := mem_filter.mp hb₂
          have ha₁0 : s.2.1.1 ≠ 0 := fun h ↦ hQ0 (h ▸ ha₁Q)
          have ha₂0 : s.2.1.2 ≠ 0 := fun h ↦ hQ0 (h ▸ ha₂Q)
          obtain ⟨_, hP₂S, _, hP₂ℓ, _⟩ := collinear_triple_props ha₁0 ha₂0 ha₁₂
            ha₁S hb₂S ha₂S hb₁S hmul
          have hp_mem : ((s.1.1, s.2.1.1), (s.1.2, s.2.2.2)) ∈ Pairs_low :=
            mem_filter.mpr ⟨mem_product.mpr
              ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy₁, ha₁Q⟩, ha₁S⟩,
               mem_filter.mpr ⟨mem_product.mpr ⟨hy₂, hb₂Q⟩, hb₂S⟩⟩, hinc_lt⟩
          exact mem_coe.mpr (mem_biUnion.mpr
            ⟨((s.1.1, s.2.1.1), (s.1.2, s.2.2.2)), hp_mem,
             mem_product.mpr ⟨mem_singleton_self _, mem_filter.mpr ⟨hP₂S, hP₂ℓ⟩⟩⟩)
        · rintro ⟨⟨y₁, y₂⟩, ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ _
            ⟨⟨y₁', y₂'⟩, ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          obtain ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, hpt⟩ := heq
          obtain ⟨hx, hy⟩ := (planarPt_coords_and_inj _ _ _ _).2.2.mp hpt
          have ha₂_eq : a₂ = a₂' := by linarith
          have hb₁_eq : b₁ = b₁' := by linarith
          rw [ha₂_eq, hb₁_eq]
      have hU_card : #U_low ≤ D ^ 2 * L₀ := by
        calc #U_low
            ≤ ∑ p ∈ Pairs_low,
                #(({p} : Finset ((ℝ × ℝ) × (ℝ × ℝ))) ×ˢ (P_S.filter (· ∈ linePair p))) :=
              card_biUnion_le
          _ ≤ ∑ _p ∈ Pairs_low, L₀ := by
              refine sum_le_sum fun p hp ↦ ?_
              rw [card_product, card_singleton, one_mul,
                ← AffineSubspace.pointLineIncidences_singleton_right]
              exact (mem_filter.mp hp).2.le
          _ = #Pairs_low * L₀ := by rw [sum_const, smul_eq_mul]
          _ ≤ #(G' ×ˢ G') * L₀ := Nat.mul_le_mul_right L₀ (card_le_card (filter_subset _ _))
          _ = D ^ 2 * L₀ := by rw [card_product, hG'_card, sq]
      exact hinj_low.trans hU_card
    let J := (range (Nat.log 2 #S + 1)).filter fun j ↦ L₀ * 2 ^ j ≤ #S
    let L_rich : ℕ → Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
      fun j ↦ AffineSubspace.planarRichPairLines P_S (L₀ * 2 ^ j)
    let L_shell : ℕ → Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
      fun j ↦ (L_rich j).filter fun ℓ ↦
        AffineSubspace.pointLineIncidences P_S {ℓ} < 2 * (L₀ * 2 ^ j)
    let U_high := J.biUnion fun j ↦
      (L_shell j).biUnion fun ℓ ↦
        (P_R.filter (· ∈ ℓ)) ×ˢ ((P_S.filter (· ∈ ℓ)) ×ˢ (P_S.filter (· ∈ ℓ)))
    have hinj_high : #T_high ≤ #U_high := by
      refine card_le_card_of_injOn
        (fun s ↦ (planarPt s.1.1 s.1.2,
          (planarPt (s.1.1 + s.2.1.1) (s.1.2 + s.2.2.2),
           planarPt (s.1.1 + s.2.1.2) (s.1.2 + s.2.2.1)))) ?_ ?_
      · intro s hs
        obtain ⟨hs_off, hinc_ge⟩ := mem_filter.mp (mem_coe.mp hs)
        obtain ⟨hsT, ha₁₂⟩ := mem_filter.mp hs_off
        obtain ⟨hy₁, hy₂, ha₁, ha₂, hb₁, hb₂, hmul⟩ := hT_mem s hsT
        obtain ⟨ha₁Q, ha₁S⟩ := mem_filter.mp ha₁
        obtain ⟨ha₂Q, ha₂S⟩ := mem_filter.mp ha₂
        obtain ⟨_, hb₁S⟩ := mem_filter.mp hb₁
        obtain ⟨_, hb₂S⟩ := mem_filter.mp hb₂
        have ha₁0 : s.2.1.1 ≠ 0 := fun h ↦ hQ0 (h ▸ ha₁Q)
        have ha₂0 : s.2.1.2 ≠ 0 := fun h ↦ hQ0 (h ▸ ha₂Q)
        obtain ⟨hP₁S, hP₂S, hP₁ℓ, hP₂ℓ, _⟩ := collinear_triple_props ha₁0 ha₂0 ha₁₂
          ha₁S hb₂S ha₂S hb₁S hmul
        have hP₀0_ne : (planarPt s.1.1 s.1.2) 0 ≠
            (planarPt (s.1.1 + s.2.1.1) (s.1.2 + s.2.2.2)) 0 := by
          rw [(planarPt_coords_and_inj _ _ 0 0).1, (planarPt_coords_and_inj _ _ 0 0).1]
          intro h
          exact ha₁0 (by linarith)
        obtain ⟨hℓ_dim, hinc_le_S⟩ := finrank_and_nonvertical_line hP₀0_ne S
        set m := AffineSubspace.pointLineIncidences P_S {lineSext s}
        set j := Nat.log 2 (m / L₀)
        have hm_div_pos : 0 < m / L₀ := Nat.div_pos hinc_ge hL₀_pos
        have htj_le_m : L₀ * 2 ^ j ≤ m := by
          calc L₀ * 2 ^ j ≤ L₀ * (m / L₀) :=
                Nat.mul_le_mul_left L₀ (Nat.pow_log_le_self 2 hm_div_pos.ne')
            _ ≤ m := Nat.mul_div_le m L₀
        have hm_lt_2tj : m < 2 * (L₀ * 2 ^ j) := by
          have hpow_gt : m / L₀ < 2 ^ (j + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m / L₀)
          have hsucc_le : m / L₀ + 1 ≤ 2 * 2 ^ j := by
            rw [pow_succ'] at hpow_gt
            omega
          have hm_lt_succ : m < L₀ * (m / L₀ + 1) := by
            have hmod := Nat.mod_lt m hL₀_pos
            have hdiv := Nat.div_add_mod m L₀
            linarith
          calc m < L₀ * (m / L₀ + 1) := hm_lt_succ
            _ ≤ L₀ * (2 * 2 ^ j) := Nat.mul_le_mul_left L₀ hsucc_le
            _ = 2 * (L₀ * 2 ^ j) := by ring
        have hj_mem_J : j ∈ J := by
          refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ?_), htj_le_m.trans hinc_le_S⟩
          exact Nat.log_mono_right ((Nat.div_le_self m L₀).trans hinc_le_S)
        have htj_ge2 : 2 ≤ L₀ * 2 ^ j := by
          have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
          calc 2 ≤ L₀ * 1 := by omega
            _ ≤ L₀ * 2 ^ j := Nat.mul_le_mul_left L₀ h1
        have hℓ_rich : lineSext s ∈ L_rich j :=
          (AffineSubspace.mem_planarRichPairLines_iff_pointLineIncidences_of_two_le htj_ge2).mpr
            ⟨hℓ_dim, htj_le_m⟩
        have hℓ_shell : lineSext s ∈ L_shell j := mem_filter.mpr ⟨hℓ_rich, hm_lt_2tj⟩
        have hP₀R : planarPt s.1.1 s.1.2 ∈ P_R :=
          mem_image.mpr ⟨(s.1.1, s.1.2), mem_product.mpr ⟨hy₁, hy₂⟩, rfl⟩
        have hP₀ℓ : planarPt s.1.1 s.1.2 ∈ lineSext s := left_mem_affineSpan_pair ℝ _ _
        exact mem_coe.mpr (mem_biUnion.mpr ⟨j, hj_mem_J, mem_biUnion.mpr ⟨lineSext s, hℓ_shell,
          mem_product.mpr ⟨mem_filter.mpr ⟨hP₀R, hP₀ℓ⟩,
            mem_product.mpr ⟨mem_filter.mpr ⟨hP₁S, hP₁ℓ⟩, mem_filter.mpr ⟨hP₂S, hP₂ℓ⟩⟩⟩⟩⟩)
      · rintro ⟨⟨y₁, y₂⟩, ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ _
          ⟨⟨y₁', y₂'⟩, ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨hp0, hp1, hp2⟩ := heq
        obtain ⟨hy₁_eq, hy₂_eq⟩ := (planarPt_coords_and_inj _ _ _ _).2.2.mp hp0
        obtain ⟨hx₁_eq, hby₂_eq⟩ := (planarPt_coords_and_inj _ _ _ _).2.2.mp hp1
        obtain ⟨hx₂_eq, hby₁_eq⟩ := (planarPt_coords_and_inj _ _ _ _).2.2.mp hp2
        subst hy₁_eq
        subst hy₂_eq
        have ha₁_eq : a₁ = a₁' := by linarith
        have ha₂_eq : a₂ = a₂' := by linarith
        have hb₁_eq : b₁ = b₁' := by linarith
        have hb₂_eq : b₂ = b₂' := by linarith
        rw [ha₁_eq, ha₂_eq, hb₁_eq, hb₂_eq]
    have hUhigh_le : #U_high ≤
        ∑ j ∈ J, 4 * (L₀ * 2 ^ j) ^ 2 *
          AffineSubspace.pointLineIncidences P_R (L_rich j) := by
      calc #U_high
          ≤ ∑ j ∈ J, #((L_shell j).biUnion fun ℓ ↦
              (P_R.filter (· ∈ ℓ)) ×ˢ ((P_S.filter (· ∈ ℓ)) ×ˢ (P_S.filter (· ∈ ℓ)))) :=
            card_biUnion_le
        _ ≤ ∑ j ∈ J, ∑ ℓ ∈ L_shell j,
              #((P_R.filter (· ∈ ℓ)) ×ˢ ((P_S.filter (· ∈ ℓ)) ×ˢ (P_S.filter (· ∈ ℓ)))) :=
            sum_le_sum fun _ _ ↦ card_biUnion_le
        _ ≤ ∑ j ∈ J, ∑ ℓ ∈ L_shell j,
              #(P_R.filter (· ∈ ℓ)) * (4 * (L₀ * 2 ^ j) ^ 2) := by
            refine sum_le_sum fun j _ ↦ sum_le_sum fun ℓ hℓ ↦ ?_
            rw [card_product, card_product]
            have hlt : #(P_S.filter (· ∈ ℓ)) ≤ 2 * (L₀ * 2 ^ j) := by
              rw [← AffineSubspace.pointLineIncidences_singleton_right]
              exact (mem_filter.mp hℓ).2.le
            have hsq : #(P_S.filter (· ∈ ℓ)) * #(P_S.filter (· ∈ ℓ)) ≤
                4 * (L₀ * 2 ^ j) ^ 2 := by
              calc #(P_S.filter (· ∈ ℓ)) * #(P_S.filter (· ∈ ℓ))
                  ≤ (2 * (L₀ * 2 ^ j)) * (2 * (L₀ * 2 ^ j)) := Nat.mul_le_mul hlt hlt
                _ = 4 * (L₀ * 2 ^ j) ^ 2 := by ring
            exact Nat.mul_le_mul_left _ hsq
        _ ≤ ∑ j ∈ J, ∑ ℓ ∈ L_rich j,
              #(P_R.filter (· ∈ ℓ)) * (4 * (L₀ * 2 ^ j) ^ 2) := by
            refine sum_le_sum fun j _ ↦
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
        _ = ∑ j ∈ J, 4 * (L₀ * 2 ^ j) ^ 2 *
              AffineSubspace.pointLineIncidences P_R (L_rich j) := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [AffineSubspace.pointLineIncidences_eq_sum_lines, ← sum_mul, mul_comm]
    set B_shell : ℝ :=
      4624 * (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) +
        16 * (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2 +
        16448 * (D : ℝ) * (#S : ℝ) ^ 2
    have hB_nonneg : 0 ≤ B_shell :=
      add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))
    have hThigh_real : (#T_high : ℝ) ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) * B_shell := by
      have hcast : (#T_high : ℝ) ≤
          ∑ j ∈ J, 4 * ((L₀ * 2 ^ j : ℕ) : ℝ) ^ 2 *
            (AffineSubspace.pointLineIncidences P_R (L_rich j) : ℝ) := by
        exact_mod_cast hinj_high.trans hUhigh_le
      have hJ_card : (#J : ℝ) ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) := by
        have hnat : #J ≤ Nat.log 2 #S + 1 :=
          (card_filter_le _ _).trans_eq (card_range _)
        exact_mod_cast hnat
      calc (#T_high : ℝ)
          ≤ ∑ j ∈ J, 4 * ((L₀ * 2 ^ j : ℕ) : ℝ) ^ 2 *
              (AffineSubspace.pointLineIncidences P_R (L_rich j) : ℝ) := hcast
        _ ≤ ∑ _j ∈ J, B_shell := by
            refine sum_le_sum fun j hj ↦ ?_
            have hj_le_S : L₀ * 2 ^ j ≤ #S := (mem_filter.mp hj).2
            have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
            have htj_ge2 : 2 ≤ L₀ * 2 ^ j := by
              calc 2 ≤ L₀ * 1 := by omega
                _ ≤ L₀ * 2 ^ j := Nat.mul_le_mul_left L₀ h1
            have hDtj : #S ^ 2 ≤ D * (L₀ * 2 ^ j) := by
              have hle : D * L₀ ≤ D * (L₀ * 2 ^ j) :=
                Nat.mul_le_mul_left D (Nat.le_mul_of_pos_right L₀ h1)
              omega
            exact shell_incidence_real_bound R S htj_ge2 hj_le_S hDtj
        _ = (#J : ℝ) * B_shell := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) * B_shell :=
            mul_le_mul_of_nonneg_right hJ_card hB_nonneg
    have hdiag_low_nat : #T_diag + #T_low ≤ 4 * D ^ 2 + D * #S ^ 2 := by
      have h1 := Nat.add_le_add hdiag_le (hlow_le.trans hD2L₀_le)
      omega
    have hdiag_low_real : (#T_diag : ℝ) + (#T_off : ℝ) ≤
        4 * (D : ℝ) ^ 2 + (D : ℝ) * (#S : ℝ) ^ 2 +
          ((Nat.log 2 #S + 1 : ℕ) : ℝ) * B_shell := by
      have h1 : (#T_diag : ℝ) + (#T_low : ℝ) ≤ 4 * (D : ℝ) ^ 2 + (D : ℝ) * (#S : ℝ) ^ 2 := by
        exact_mod_cast hdiag_low_nat
      have h2 : (#T_off : ℝ) = (#T_low : ℝ) + (#T_high : ℝ) := by exact_mod_cast hToff_split
      linarith
    have hlog_ge1 : (1 : ℝ) ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (Nat.log 2 #S)
    have hsum_real : ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) =
        (#T_diag : ℝ) + (#T_off : ℝ) := by
      have h1 : ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) = (#T : ℝ) := by
        exact_mod_cast hT_eq
      have h2 : (#T : ℝ) = (#T_diag : ℝ) + (#T_off : ℝ) := by exact_mod_cast hT_split
      linarith
    change ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) ≤ _
    rw [hsum_real]
    have hbase_le : 4 * (D : ℝ) ^ 2 + (D : ℝ) * (#S : ℝ) ^ 2 ≤
        ((Nat.log 2 #S + 1 : ℕ) : ℝ) * (4 * (D : ℝ) ^ 2 + (D : ℝ) * (#S : ℝ) ^ 2) :=
      le_mul_of_one_le_left
        (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        hlog_ge1
    dsimp only [B_shell] at hdiag_low_real
    have hnn1 : 0 ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) * (D : ℝ) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hnn2 : 0 ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) *
        ((#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ)) := by positivity
    have hnn3 : 0 ≤ ((Nat.log 2 #S + 1 : ℕ) : ℝ) *
        ((#R : ℝ) ^ 2 * (#S : ℝ) ^ 2) := by positivity
    linarith

/-- **Degree-regularized multiplicative energy bound over `ℝ`**: if `Q, R, S ⊆ ℝ` are finite sets
with `0 ∉ Q` and `σ ≥ 0` satisfies `σ ≤ #{y ∈ R : q + y ∈ S} ≤ 2 * σ` for every `q ∈ Q`, then
`σ ^ 4 * Eₘ[Q]` is bounded via `PaperLib.Finset.pow_four_mul_mulEnergy_le_card_sq_mul_sum` and
`PaperLib.Finset.sum_mulEnergy_filter_add_mem_le`. -/
theorem pow_four_mul_mulEnergy_le_of_degree_bounds {Q R S : Finset ℝ}
    (hQ0 : (0 : ℝ) ∉ Q) {σ : ℝ} (hσ : 0 ≤ σ)
    (hlo : ∀ q ∈ Q, σ ≤ (#(R.filter fun y ↦ q + y ∈ S) : ℝ))
    (hhi : ∀ q ∈ Q, (#(R.filter fun y ↦ q + y ∈ S) : ℝ) ≤ 2 * σ) :
    σ ^ 4 * (Eₘ[Q] : ℝ) ≤
      65796 * ((Nat.log 2 #S + 1 : ℕ) : ℝ) * (#R : ℝ) ^ 2 *
        ((σ * (#Q : ℝ)) ^ 2 + σ * (#Q : ℝ) * (#S : ℝ) ^ 2 +
          (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) +
          (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2) := by
  classical
  let X : ℝ → Finset ℝ := fun y ↦ Q.filter fun q ↦ q + y ∈ S
  have hdeg_X : ∀ q ∈ Q, σ ≤ (#(R.filter fun y ↦ q ∈ X y) : ℝ) := by
    intro q hq
    have heq : (R.filter fun y ↦ q ∈ X y) = R.filter fun y ↦ q + y ∈ S := by
      ext y
      simp only [X, mem_filter, hq, true_and]
    rw [heq]
    exact hlo q hq
  have hcs := pow_four_mul_mulEnergy_le_card_sq_mul_sum Q R X hσ hdeg_X
  have hst := sum_mulEnergy_filter_add_mem_le (R := R) (S := S) hQ0
  set D : ℕ := ∑ y ∈ R, #(Q.filter fun q ↦ q + y ∈ S)
  have hD_swap : D = ∑ q ∈ Q, #(R.filter fun y ↦ q + y ∈ S) := by
    dsimp only [D]
    simp_rw [card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hD_le : (D : ℝ) ≤ 2 * (σ * (#Q : ℝ)) := by
    rw [hD_swap, Nat.cast_sum]
    calc ∑ q ∈ Q, (#(R.filter fun y ↦ q + y ∈ S) : ℝ)
        ≤ ∑ _q ∈ Q, 2 * σ := sum_le_sum hhi
      _ = 2 * (σ * (#Q : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
          ring
  have hD_sq : (D : ℝ) ^ 2 ≤ 4 * (σ * (#Q : ℝ)) ^ 2 := by
    calc (D : ℝ) ^ 2 ≤ (2 * (σ * (#Q : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le 2
      _ = 4 * (σ * (#Q : ℝ)) ^ 2 := by ring
  have hDS : (D : ℝ) * (#S : ℝ) ^ 2 ≤ 2 * (σ * (#Q : ℝ) * (#S : ℝ) ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hD_le (sq_nonneg (#S : ℝ))
    linarith
  have hsum_inner :
      (D : ℝ) ^ 2 + (D : ℝ) * (#S : ℝ) ^ 2 +
          (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) +
          (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2 ≤
        4 * ((σ * (#Q : ℝ)) ^ 2 + σ * (#Q : ℝ) * (#S : ℝ) ^ 2 +
          (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) +
          (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2) := by
    have hnn1 : 0 ≤ σ * (#Q : ℝ) * (#S : ℝ) ^ 2 := by positivity
    have hnn2 : 0 ≤ (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) := by positivity
    have hnn3 : 0 ≤ (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2 := by positivity
    linarith
  calc σ ^ 4 * (Eₘ[Q] : ℝ)
      ≤ (#R : ℝ) ^ 2 * ∑ y₁ ∈ R, ∑ y₂ ∈ R, (Eₘ[X y₁, X y₂] : ℝ) := hcs
    _ ≤ (#R : ℝ) ^ 2 *
          (16449 * ((Nat.log 2 #S + 1 : ℕ) : ℝ) *
            ((D : ℝ) ^ 2 + (D : ℝ) * (#S : ℝ) ^ 2 +
              (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) +
              (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hst (sq_nonneg (#R : ℝ))
    _ ≤ (#R : ℝ) ^ 2 *
          (16449 * ((Nat.log 2 #S + 1 : ℕ) : ℝ) *
            (4 * ((σ * (#Q : ℝ)) ^ 2 + σ * (#Q : ℝ) * (#S : ℝ) ^ 2 +
              (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) +
              (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (#R : ℝ))
        exact mul_le_mul_of_nonneg_left hsum_inner (by positivity)
    _ = 65796 * ((Nat.log 2 #S + 1 : ℕ) : ℝ) * (#R : ℝ) ^ 2 *
          ((σ * (#Q : ℝ)) ^ 2 + σ * (#Q : ℝ) * (#S : ℝ) ^ 2 +
            (#R : ℝ) ^ (4 / 3 : ℝ) * (#S : ℝ) ^ (8 / 3 : ℝ) +
            (#R : ℝ) ^ 2 * (#S : ℝ) ^ 2) := by ring

end PlanarCollinearTriples

end PaperLib.Finset
