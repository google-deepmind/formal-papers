module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Galois-Field Power-of-Two `k`-Wise Independent Hash Families

This module defines $k$-wise independent hash families (`IsKWiseIndependentHash`) and develops
finite-field polynomial hash families under standard Lean axioms with balanced-fiber
postcomposition, seed-product projection, tuple and subset-event probability factorizations, and
an explicit binary Galois-field hash family `Fin n → Fin (2 ^ ℓ)` of seed cardinality
`2 ^ (k * max ℓ (Nat.clog 2 n))`.

## Main definitions

- `PaperLib.BinaryGaloisHash.IsKWiseIndependentHash`: predicate for a $k$-wise independent hash
  family with uniform joint marginals on all subsets of cardinality at most $k$.
- `PaperLib.BinaryGaloisHash.modTwoPowProj`: modular reduction from `Fin (2 ^ r)` to
  `Fin (2 ^ ℓ)`.
- `PaperLib.BinaryGaloisHash.galoisEquivFin`: canonical bijection `GaloisField 2 r ≃ Fin (2 ^ r)`
  for `r ≠ 0`.
- `PaperLib.BinaryGaloisHash.binaryGaloisHash`: explicit `GF(2 ^ max ℓ (Nat.clog 2 n))` polynomial
  hash family from `Fin n` to `Fin (2 ^ ℓ)`.

## Main results

- `PaperLib.BinaryGaloisHash.isKWiseIndependentHash_comp_balanced`,
  `PaperLib.BinaryGaloisHash.isKWiseIndependentHash_comp_prod_fst`: preservation of `k`-wise
  independence under constant-fiber postcomposition and product-seed projection.
- `PaperLib.BinaryGaloisHash.tuple_mem_prob`, `PaperLib.BinaryGaloisHash.tuple_prob`,
  `PaperLib.BinaryGaloisHash.marginal_mem_prob`, `PaperLib.BinaryGaloisHash.pair_mem_prob`,
  `PaperLib.BinaryGaloisHash.quad_mem_prob`: exact real-valued tuple and subset-event product
  probabilities.
- `PaperLib.BinaryGaloisHash.isKWiseIndependentHash_binaryGaloisHash`,
  `PaperLib.BinaryGaloisHash.card_binaryGaloisHash_index`,
  `PaperLib.BinaryGaloisHash.exists_kWiseIndependentHash_fin_two_pow`,
  `PaperLib.BinaryGaloisHash.not_isKWiseIndependentHash_const`: explicit power-of-two `GF(2^r)`
  construction with seed size `2 ^ (k * max ℓ (Nat.clog 2 n))` and constant-family impossibility.

## References

- M. N. Wegman and J. L. Carter, *New hash functions and their use in authentication and set
  equality*, J. Comput. System Sci. 22 (1981), no. 3, 265–279,
  doi:10.1016/0022-0000(81)90033-7.
- S. P. Vadhan, *Pseudorandomness*, Found. Trends Theor. Comput. Sci. 7 (2012), no. 1–3, 1–336,
  Section 3.5, doi:10.1561/0400000010.
-/

public section

open scoped BigOperators

namespace PaperLib.BinaryGaloisHash

/-- A hash family `H : ι → α → β` is $k$-wise independent if for every subset `T : Finset α` of
cardinality at most `k` and every target assignment `y : T → β`, the density of seeds `i : ι`
satisfying `T.restrict (H i) = y` equals `((Fintype.card β : ℚ≥0) ^ T.card)⁻¹`. -/
structure IsKWiseIndependentHash {α β ι : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    (k : ℕ) (H : ι → α → β) : Prop where
  /-- Uniform density on every subset `T` of cardinality at most `k`. -/
  dens_filter_restrict_eq :
    ∀ {T : Finset α}, T.card ≤ k → ∀ y : T → β,
      Finset.dens ({i : ι | T.restrict (H i) = y} : Finset ι) =
        ((Fintype.card β : ℚ≥0) ^ T.card)⁻¹

private lemma IsKWiseIndependentHash.nonempty {α β ι : Type*} [Fintype ι] [Fintype β]
    [DecidableEq β] {k : ℕ} {H : ι → α → β} (hH : IsKWiseIndependentHash k H) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 := hH.dens_filter_restrict_eq (T := ∅) (Nat.zero_le k)
    (fun a ↦ (Finset.notMem_empty _ a.property).elim)
  have hempty : ({i : ι | (∅ : Finset α).restrict (H i) =
      fun a ↦ (Finset.notMem_empty _ a.property).elim} : Finset ι) = ∅ :=
    Finset.eq_empty_of_isEmpty _
  rw [hempty, Finset.dens_empty, Finset.card_empty, pow_zero, inv_one] at h0
  exact zero_ne_one h0

private lemma IsKWiseIndependentHash.comp {α α' β ι : Type*} [Fintype ι] [Fintype β]
    [DecidableEq β] {k : ℕ} {H : ι → α → β} (hH : IsKWiseIndependentHash k H)
    {f : α' → α} (hf : Function.Injective f) :
    IsKWiseIndependentHash k (fun i x ↦ H i (f x)) where
  dens_filter_restrict_eq {T} hT y := by
    classical
    let T' : Finset α := T.image f
    have hcard : T'.card = T.card := Finset.card_image_of_injective T hf
    let e : T ≃ T' :=
      Equiv.ofBijective (fun a ↦ ⟨f a.val, Finset.mem_image_of_mem f a.property⟩)
        ⟨fun a b h ↦ Subtype.ext (hf (congrArg Subtype.val h)),
          fun ⟨b, hb⟩ ↦ by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            exact ⟨⟨a, ha⟩, rfl⟩⟩
    have hfilt : ({i : ι | T.restrict (fun x ↦ H i (f x)) = y} : Finset ι) =
        ({i : ι | T'.restrict (H i) = y ∘ e.symm} : Finset ι) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Finset.restrict,
        Function.comp_apply]
      constructor
      · intro hi b
        have hb : f (e.symm b).val = b.val := congrArg Subtype.val (e.apply_symm_apply b)
        simpa [hb] using hi (e.symm b)
      · intro hi a
        have ha : (e a).val = f a.val := rfl
        simpa [ha, e.symm_apply_apply] using hi (e a)
    rw [hfilt, hH.dens_filter_restrict_eq (hcard.le.trans hT) (y ∘ e.symm), hcard]

private lemma IsKWiseIndependentHash.expect_restrict_nnrat {α β ι : Type*} [DecidableEq α]
    [Fintype ι] [Fintype β] [DecidableEq β] {k : ℕ} {H : ι → α → β}
    (hH : IsKWiseIndependentHash k H) {T : Finset α} (hT : T.card ≤ k) (g : (T → β) → ℚ≥0) :
    (𝔼 i : ι, g (T.restrict (H i))) = 𝔼 y : T → β, g y := by
  classical
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  have hpart : ∑ i : ι, g (T.restrict (H i)) =
      ∑ y : T → β, (({i : ι | T.restrict (H i) = y} : Finset ι).card : ℚ≥0) * g y := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun i ↦ T.restrict (H i)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [hpart, div_eq_mul_inv, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_right_comm, ← div_eq_mul_inv, ← Finset.dens_eq_card_div_card,
    hH.dens_filter_restrict_eq hT y, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, mul_comm]

private lemma IsKWiseIndependentHash.expect_restrict_real {α β ι : Type*} [DecidableEq α]
    [Fintype ι] [Fintype β] [DecidableEq β] {k : ℕ} {H : ι → α → β}
    (hH : IsKWiseIndependentHash k H) {T : Finset α} (hT : T.card ≤ k) (g : (T → β) → ℝ) :
    (𝔼 i : ι, g (T.restrict (H i))) = 𝔼 y : T → β, g y := by
  classical
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  have hpart : ∑ i : ι, g (T.restrict (H i)) =
      ∑ y : T → β, (({i : ι | T.restrict (H i) = y} : Finset ι).card : ℝ) * g y := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun i ↦ T.restrict (H i)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [hpart, div_eq_mul_inv, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hq := hH.dens_filter_restrict_eq hT y
  rw [Finset.dens_eq_card_div_card] at hq
  have hr : (({i : ι | T.restrict (H i) = y} : Finset ι).card : ℝ) / (Fintype.card ι : ℝ) =
      ((Fintype.card β : ℝ) ^ T.card)⁻¹ := by
    have hq' : (({i : ι | T.restrict (H i) = y} : Finset ι).card : ℚ≥0) / (Fintype.card ι : ℚ≥0) =
        (((Fintype.card β ^ T.card : ℕ) : ℚ≥0))⁻¹ := by
      simpa only [Nat.cast_pow] using hq
    have hcast := congrArg (NNRat.cast : ℚ≥0 → ℝ) hq'
    rw [NNRat.cast_div, NNRat.cast_inv, NNRat.cast_natCast, NNRat.cast_natCast, NNRat.cast_natCast,
      Nat.cast_pow] at hcast
    exact hcast
  rw [mul_right_comm, ← div_eq_mul_inv, hr, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow,
    mul_comm]

private lemma IsKWiseIndependentHash.expect_prod_real {α β ι : Type*} [Fintype ι] [Fintype β]
    [DecidableEq β] {k : ℕ} {H : ι → α → β} (hH : IsKWiseIndependentHash k H)
    {T : Finset α} (hT : T.card ≤ k) (f : α → β → ℝ) :
    (𝔼 i : ι, ∏ x ∈ T, f x (H i x)) = ∏ x ∈ T, 𝔼 b : β, f x b := by
  classical
  have h1 : (𝔼 i : ι, ∏ x ∈ T, f x (H i x)) =
      𝔼 i : ι, ∏ x : T, f x.val (T.restrict (H i) x) := by
    refine Finset.expect_congr rfl fun i _ ↦ ?_
    exact (Finset.prod_coe_sort T fun x ↦ f x (H i x)).symm
  rw [h1, hH.expect_restrict_real hT (fun y : T → β ↦ ∏ x : T, f x.val (y x)),
    Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum,
    Finset.prod_coe_sort T (fun x ↦ ∑ j : β, f x j),
    Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, ← Finset.prod_const,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card]

private lemma expect_comp_fst_nnrat {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (f : ι → ℚ≥0) :
    (𝔼 p : ι × κ, f p.1) = 𝔼 i : ι, f i := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hκ : (Fintype.card κ : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_comm (Fintype.card ι : ℚ≥0), mul_div_mul_left _ _ hκ]

section ClosureAndProbabilities

/-- If every fiber of `g : β → γ` has constant cardinality `d`, then
`Fintype.card β = d * Fintype.card γ`. -/
lemma card_eq_mul_of_card_fiber_eq {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ]
    (g : β → γ) (d : ℕ) (hg : ∀ b : γ, (Finset.univ.filter fun y : β ↦ g y = b).card = d) :
    Fintype.card β = d * Fintype.card γ := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hg]

/-- Postcomposing a $k$-wise independent hash family with a balanced map `g : β → γ` whose fibers
each have cardinality `d` preserves $k$-wise independence. -/
theorem isKWiseIndependentHash_comp_balanced {α β γ ι : Type*} [Fintype ι]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] {k : ℕ} {H : ι → α → β}
    (hH : IsKWiseIndependentHash k H) {g : β → γ} {d : ℕ}
    (hg : ∀ b : γ, (Finset.univ.filter fun y : β ↦ g y = b).card = d) :
    IsKWiseIndependentHash k (fun i x ↦ g (H i x)) where
  dens_filter_restrict_eq {T} hT z := by
    classical
    have : Nonempty ι := hH.nonempty
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · have hall : ({i : ι | (∅ : Finset α).restrict (fun x ↦ g (H i x)) = z} : Finset ι) =
          Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        funext x
        exact (Finset.notMem_empty _ x.property).elim
      rw [hall, Finset.dens_univ, Finset.card_empty, pow_zero, inv_one]
    · let i₀ : ι := Classical.arbitrary ι
      have hd_pos : 0 < d := by
        rw [← hg (g (H i₀ x₀)), Finset.card_pos]
        exact ⟨H i₀ x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      let gT (y : T → β) : T → γ := fun a ↦ g (y a)
      have hexp := hH.expect_restrict_nnrat hT (fun y : T → β ↦ if gT y = z then (1 : ℚ≥0) else 0)
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Finset.sum_boole,
        Finset.sum_boole] at hexp
      have hfilt_eq : ({i : ι | T.restrict (fun x ↦ g (H i x)) = z} : Finset ι) =
          ({i : ι | gT (T.restrict (H i)) = z} : Finset ι) :=
        Finset.filter_congr fun _ _ ↦ Iff.rfl
      rw [hfilt_eq, Finset.dens_eq_card_div_card, hexp]
      have hpi : ({y : T → β | gT y = z} : Finset (T → β)) =
          Fintype.piFinset (fun a : T ↦ Finset.univ.filter fun b : β ↦ g b = z a) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, gT,
          funext_iff]
      have hnum : ({y : T → β | gT y = z} : Finset (T → β)).card = d ^ T.card := by
        rw [hpi, Fintype.card_piFinset]
        simp only [hg, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have hden : Fintype.card (T → β) = d ^ T.card * Fintype.card γ ^ T.card := by
        rw [Fintype.card_fun, Fintype.card_coe, card_eq_mul_of_card_fiber_eq g d hg, mul_pow]
      have hd_ne : ((d : ℚ≥0) ^ T.card) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hd_pos.ne')
      rw [hnum, hden, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]

/-- Ignoring an independent auxiliary seed component `κ` preserves $k$-wise independence. -/
theorem isKWiseIndependentHash_comp_prod_fst {α β ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [Fintype β] [DecidableEq β] {k : ℕ} {H : ι → α → β}
    (hH : IsKWiseIndependentHash k H) :
    IsKWiseIndependentHash k (fun (p : ι × κ) x ↦ H p.1 x) where
  dens_filter_restrict_eq {T} hT y := by
    classical
    have h1 :
        (Finset.dens ({p : ι × κ | T.restrict (H p.1) = y} : Finset (ι × κ)) : ℚ≥0) =
          𝔼 p : ι × κ, (if T.restrict (H p.1) = y then (1 : ℚ≥0) else 0) := by
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Finset.dens_eq_card_div_card]
    rw [h1, expect_comp_fst_nnrat (fun i : ι ↦ if T.restrict (H i) = y then (1 : ℚ≥0) else 0),
      Fintype.expect_eq_sum_div_card, Finset.sum_boole, ← Finset.dens_eq_card_div_card]
    exact hH.dens_filter_restrict_eq hT y

/-- Under a $k$-wise independent hash family, for any $m \le k$ distinct query points
`x : Fin m → α` and target subsets `A : Fin m → Finset β`, the joint event `∀ j, H i (x j) ∈ A j`
has real probability `∏ j, (A j).card / Fintype.card β`. -/
theorem tuple_mem_prob {α β ι : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    {k m : ℕ} {H : ι → α → β} (hH : IsKWiseIndependentHash k H)
    (hm : m ≤ k) {x : Fin m → α} (hx : Function.Injective x) (A : Fin m → Finset β) :
    ((Finset.univ.filter fun i : ι ↦ ∀ j : Fin m, H i (x j) ∈ A j).card : ℝ) /
        (Fintype.card ι : ℝ) = ∏ j : Fin m, ((A j).card : ℝ) / (Fintype.card β : ℝ) := by
  classical
  have hcomp : IsKWiseIndependentHash k (fun i (j : Fin m) ↦ H i (x j)) :=
    hH.comp hx
  have hexp := hcomp.expect_prod_real (T := (Finset.univ : Finset (Fin m))) (by simp [hm])
    (fun j b ↦ if b ∈ A j then (1 : ℝ) else 0)
  have hlhs :
      (𝔼 i : ι, ∏ j : Fin m, if H i (x j) ∈ A j then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i : ι ↦ ∀ j : Fin m, H i (x j) ∈ A j).card : ℝ) /
          (Fintype.card ι : ℝ) := by
    have hprod_ite : ∀ i : ι,
        (∏ j : Fin m, if H i (x j) ∈ A j then (1 : ℝ) else 0) =
          if ∀ j : Fin m, H i (x j) ∈ A j then 1 else 0 := fun i ↦ by
      by_cases hi : ∀ j : Fin m, H i (x j) ∈ A j
      · simp [hi]
      · push Not at hi
        obtain ⟨j₀, hj₀⟩ := hi
        rw [ite_eq_right (fun h ↦ hj₀ (h j₀)),
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])]
    simp_rw [hprod_ite]
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  have hrhs :
      (∏ j : Fin m, 𝔼 b : β, if b ∈ A j then (1 : ℝ) else 0) =
        ∏ j : Fin m, ((A j).card : ℝ) / (Fintype.card β : ℝ) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [← hlhs, ← hrhs]
  exact hexp

/-- Under a $k$-wise independent hash family, any $m \le k$ distinct query points `x : Fin m → α`
match a prescribed tuple `b : Fin m → β` with real probability `(Fintype.card β : ℝ)⁻¹ ^ m`. -/
theorem tuple_prob {α β ι : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    {k m : ℕ} {H : ι → α → β} (hH : IsKWiseIndependentHash k H)
    (hm : m ≤ k) {x : Fin m → α} (hx : Function.Injective x) (b : Fin m → β) :
    ((Finset.univ.filter fun i : ι ↦ ∀ j : Fin m, H i (x j) = b j).card : ℝ) /
        (Fintype.card ι : ℝ) = ((Fintype.card β : ℝ)⁻¹) ^ m := by
  have h := tuple_mem_prob hH hm hx (fun j ↦ {b j})
  simpa only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, one_div,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- Marginal subset-event probability for a $k$-wise independent hash family ($1 \le k$). -/
theorem marginal_mem_prob {α β ι : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    {k : ℕ} {H : ι → α → β} (hH : IsKWiseIndependentHash k H)
    (hk : 1 ≤ k) (x : α) (A : Finset β) :
    ((Finset.univ.filter fun i : ι ↦ H i x ∈ A).card : ℝ) / (Fintype.card ι : ℝ) =
      (A.card : ℝ) / (Fintype.card β : ℝ) := by
  have h := tuple_mem_prob hH hk (x := fun _ : Fin 1 ↦ x)
    (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ A)
  simpa only [Fin.forall_fin_one, Fin.prod_univ_one] using h

/-- Pairwise subset-event product probability at two distinct query points ($2 \le k$). -/
theorem pair_mem_prob {α β ι : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    {k : ℕ} {H : ι → α → β} (hH : IsKWiseIndependentHash k H)
    (hk : 2 ≤ k) {x₁ x₂ : α} (hx : x₁ ≠ x₂) (A₁ A₂ : Finset β) :
    ((Finset.univ.filter fun i : ι ↦ H i x₁ ∈ A₁ ∧ H i x₂ ∈ A₂).card : ℝ) /
        (Fintype.card ι : ℝ) =
      ((A₁.card : ℝ) / (Fintype.card β : ℝ)) * ((A₂.card : ℝ) / (Fintype.card β : ℝ)) := by
  have hinj : Function.Injective ![x₁, x₂] := fun j₁ j₂ hEq ↦ by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  have h := tuple_mem_prob hH hk hinj ![A₁, A₂]
  simpa only [Fin.forall_fin_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

/-- Four-wise subset-event product probability at four pairwise distinct query points
($4 \le k$). -/
theorem quad_mem_prob {α β ι : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    {k : ℕ} {H : ι → α → β} (hH : IsKWiseIndependentHash k H)
    (hk : 4 ≤ k) {x₁ x₂ x₃ x₄ : α}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (A₁ A₂ A₃ A₄ : Finset β) :
    ((Finset.univ.filter fun i : ι ↦
        H i x₁ ∈ A₁ ∧ H i x₂ ∈ A₂ ∧ H i x₃ ∈ A₃ ∧ H i x₄ ∈ A₄).card : ℝ) /
        (Fintype.card ι : ℝ) =
      ((A₁.card : ℝ) / (Fintype.card β : ℝ)) * ((A₂.card : ℝ) / (Fintype.card β : ℝ)) *
        ((A₃.card : ℝ) / (Fintype.card β : ℝ)) * ((A₄.card : ℝ) / (Fintype.card β : ℝ)) := by
  have hinj : Function.Injective ![x₁, x₂, x₃, x₄] := fun j₁ j₂ hEq ↦ by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  have h := tuple_mem_prob hH hk hinj ![A₁, A₂, A₃, A₄]
  simpa only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Fin.prod_univ_succ,
    Fin.prod_univ_zero, mul_one, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_succ] using h

end ClosureAndProbabilities

/-! ### Power-of-Two Binary Galois-Field Construction and Sharpness -/

section BinaryGaloisConstruction

/-- Modular projection from `Fin (2 ^ r)` onto `Fin (2 ^ ℓ)` via `x ↦ x % 2 ^ ℓ`. -/
def modTwoPowProj (r ℓ : ℕ) (x : Fin (2 ^ r)) : Fin (2 ^ ℓ) :=
  ⟨x.val % 2 ^ ℓ, Nat.mod_lt _ (pow_pos (by norm_num) ℓ)⟩

/-- Underlying natural-number value of `modTwoPowProj r ℓ x`. -/
@[simp, grind =]
lemma modTwoPowProj_val (r ℓ : ℕ) (x : Fin (2 ^ r)) :
    (modTwoPowProj r ℓ x).val = x.val % 2 ^ ℓ := by
  rfl

/-- When `ℓ ≤ r`, every residue class `b : Fin (2 ^ ℓ)` has exactly `2 ^ (r - ℓ)` preimages
under `modTwoPowProj r ℓ`. -/
lemma card_filter_modTwoPowProj_eq {r ℓ : ℕ} (hℓr : ℓ ≤ r) (b : Fin (2 ^ ℓ)) :
    (Finset.univ.filter fun x : Fin (2 ^ r) ↦ modTwoPowProj r ℓ x = b).card = 2 ^ (r - ℓ) := by
  have h2ℓ : 0 < 2 ^ ℓ := pow_pos (by norm_num) ℓ
  have hpow : 2 ^ (r - ℓ) * 2 ^ ℓ = 2 ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hℓr]
  let e : Fin (2 ^ (r - ℓ)) ≃ {x : Fin (2 ^ r) // modTwoPowProj r ℓ x = b} :=
    { toFun := fun q ↦
        ⟨⟨q.val * 2 ^ ℓ + b.val, by
          have hq : q.val + 1 ≤ 2 ^ (r - ℓ) := q.isLt
          calc
            q.val * 2 ^ ℓ + b.val < q.val * 2 ^ ℓ + 2 ^ ℓ := Nat.add_lt_add_left b.isLt _
            _ = (q.val + 1) * 2 ^ ℓ := by ring
            _ ≤ 2 ^ (r - ℓ) * 2 ^ ℓ := Nat.mul_le_mul_right _ hq
            _ = 2 ^ r := hpow⟩,
          Fin.ext (by
            simp only [modTwoPowProj_val]
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt b.isLt])⟩
      invFun := fun x ↦
        ⟨x.val.val / 2 ^ ℓ, Nat.div_lt_of_lt_mul (by rw [mul_comm, hpow]; exact x.val.isLt)⟩
      left_inv := fun q ↦ Fin.ext (by
        simp only
        rw [mul_comm q.val (2 ^ ℓ), Nat.mul_add_div h2ℓ, Nat.div_eq_of_lt b.isLt, add_zero])
      right_inv := fun x ↦ Subtype.ext (Fin.ext (by
        have hx : x.val.val % 2 ^ ℓ = b.val := congrArg Fin.val x.property
        simp only [← hx]
        exact Nat.div_add_mod' x.val.val (2 ^ ℓ))) }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]

/-- Canonical bijection between `GaloisField 2 r` (`r ≠ 0`) and `Fin (2 ^ r)`. -/
noncomputable def galoisEquivFin (r : ℕ) (hr : r ≠ 0) : GaloisField 2 r ≃ Fin (2 ^ r) :=
  let _ := Fintype.ofFinite (GaloisField 2 r)
  Fintype.equivFinOfCardEq (by rw [Fintype.card_eq_nat_card, GaloisField.card 2 r hr])

/-- Polynomial evaluation hash `x ↦ ∑ j : Fin k, coeffs j * x ^ j.val` over a ring `F`. -/
private def polynomialHash {F : Type*} [Semiring F] {k : ℕ} (coeffs : Fin k → F) (x : F) : F :=
  ∑ j : Fin k, coeffs j * x ^ j.val

private lemma isKWiseIndependentHash_polynomialHash {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (k : ℕ) :
    IsKWiseIndependentHash k (polynomialHash : (Fin k → F) → F → F) where
  dens_filter_restrict_eq {T} hT y := by
    classical
    let evalT : (Fin k → F) →ₗ[F] (T → F) :=
      { toFun := fun coeffs x ↦ polynomialHash coeffs x.val
        map_add' := fun c₁ c₂ ↦ funext fun x ↦ by
          simp [polynomialHash, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c ↦ funext fun x ↦ by
          simp [polynomialHash, Finset.mul_sum, mul_assoc] }
    have hsurj : Function.Surjective evalT := fun z ↦ by
      let r : F → F := fun x ↦ if hx : x ∈ T then z ⟨x, hx⟩ else 0
      let p : Polynomial F := Lagrange.interpolate T id r
      refine ⟨fun j ↦ p.coeff j.val, funext fun x ↦ ?_⟩
      have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨x.val, x.property⟩
      have hdeg : p.degree < (T.card : WithBot ℕ) :=
        Lagrange.degree_interpolate_lt r (Set.injOn_id (T : Set F))
      have heval : polynomialHash (fun j : Fin k ↦ p.coeff j.val) x.val = p.eval x.val := by
        rw [polynomialHash, Polynomial.eval_eq_sum_range' (n := k)]
        · exact (Fin.sum_univ_eq_sum_range (fun j ↦ p.coeff j * x.val ^ j) k).trans rfl
        · rcases eq_or_ne p 0 with hp0 | hp
          · rw [hp0, Polynomial.natDegree_zero]; omega
          · have hlt : p.natDegree < T.card := by
              rwa [Polynomial.degree_eq_natDegree hp, Nat.cast_lt] at hdeg
            exact lt_of_lt_of_le hlt hT
      have hnode := Lagrange.eval_interpolate_at_node r (Set.injOn_id (T : Set F)) x.property
      dsimp only [id_eq] at hnode
      change polynomialHash (fun j : Fin k ↦ p.coeff j.val) x.val = z x
      rw [heval, hnode]
      simp [r, x.property]
    have hfiber : ∀ z : T → F,
        (Finset.univ.filter fun c : Fin k → F ↦ evalT c = z).card =
          Fintype.card (LinearMap.ker evalT) := fun z ↦ by
      obtain ⟨c₀, rfl⟩ := hsurj z
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨c, hc⟩ ↦ ⟨c - c₀, by simp [LinearMap.mem_ker, map_sub, hc]⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨v + c₀, by
            simp [LinearMap.mem_ker.mp hv, map_add]⟩
          left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (sub_add_cancel c c₀)
          right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (add_sub_cancel_right v c₀) }
    set d := Fintype.card (LinearMap.ker evalT)
    have htot := card_eq_mul_of_card_fiber_eq (fun c ↦ evalT c) d hfiber
    have hd_pos : 0 < d := Fintype.card_pos_iff.mpr ⟨0⟩
    have hd_ne : (d : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hfilt : ({c : Fin k → F | T.restrict (polynomialHash c) = y} : Finset _) =
        Finset.univ.filter fun c : Fin k → F ↦ evalT c = y := rfl
    rw [hfilt, Finset.dens_eq_card_div_card, hfiber y, htot, Fintype.card_fun, Fintype.card_coe,
      Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hd_ne,
      one_mul]

/-- Explicit $k$-wise independent hash family from `Fin n` to `Fin (2 ^ ℓ)` built from polynomial
evaluation over `GaloisField 2 (max ℓ (Nat.clog 2 n))` and modular reduction modulo `2 ^ ℓ`. When
`max ℓ (Nat.clog 2 n) = 0` (so `ℓ = 0` and `2 ^ ℓ = 1`), it returns the unique element of `Fin 1`.
-/
noncomputable def binaryGaloisHash (k n ℓ : ℕ) :
    (Fin k → GaloisField 2 (max ℓ (Nat.clog 2 n))) → Fin n → Fin (2 ^ ℓ) :=
  let r := max ℓ (Nat.clog 2 n)
  if hr : r = 0 then
    fun _ _ ↦ ⟨0, by
      have hℓ0 : ℓ = 0 := Nat.eq_zero_of_le_zero ((le_max_left ℓ _).trans_eq hr)
      simp [hℓ0]⟩
  else
    let e := galoisEquivFin r hr
    let embed : Fin n → GaloisField 2 r := fun i ↦
      e.symm ⟨i.val, lt_of_lt_of_le i.isLt
        (Nat.le_trans (Nat.le_pow_clog Nat.one_lt_two n)
          (Nat.pow_le_pow_right (by norm_num) (le_max_right ℓ _)))⟩
    fun coeffs i ↦ modTwoPowProj r ℓ (e (polynomialHash coeffs (embed i)))

private lemma isKWise_fieldModTwoPow {F : Type*} [Field F] [Fintype F]
    {k n ℓ r : ℕ} (e : F ≃ Fin (2 ^ r)) (hn : n ≤ 2 ^ r) (hℓr : ℓ ≤ r) :
    IsKWiseIndependentHash k (fun (coeffs : Fin k → F) (i : Fin n) ↦
      modTwoPowProj r ℓ (e (polynomialHash coeffs
        (e.symm ⟨i.val, lt_of_lt_of_le i.isLt hn⟩)))) := by
  classical
  have hpoly : IsKWiseIndependentHash k
      (polynomialHash : (Fin k → F) → F → F) :=
    isKWiseIndependentHash_polynomialHash (F := F) k
  have hinj : Function.Injective (fun i : Fin n ↦ e.symm ⟨i.val, lt_of_lt_of_le i.isLt hn⟩) :=
    fun _ _ hEq ↦ Fin.ext (congrArg (Fin.val : Fin (2 ^ r) → ℕ) (e.symm.injective hEq))
  have hpre : IsKWiseIndependentHash k (fun (coeffs : Fin k → F) (i : Fin n) ↦
      polynomialHash coeffs (e.symm ⟨i.val, lt_of_lt_of_le i.isLt hn⟩)) :=
    hpoly.comp hinj
  have hbal : ∀ b : Fin (2 ^ ℓ),
      (Finset.univ.filter fun y : F ↦ modTwoPowProj r ℓ (e y) = b).card =
        2 ^ (r - ℓ) := fun b ↦ by
    rw [← Fintype.card_subtype, ← card_filter_modTwoPowProj_eq hℓr b, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun y ↦ ⟨e y.val, y.property⟩
        invFun := fun x ↦ ⟨e.symm x.val, by rw [e.apply_symm_apply]; exact x.property⟩
        left_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.val)
        right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.val) }
  exact isKWiseIndependentHash_comp_balanced hpre (g := fun y ↦ modTwoPowProj r ℓ (e y)) hbal

/-- The explicit binary Galois-field construction `binaryGaloisHash k n ℓ` satisfies
`IsKWiseIndependentHash k`. -/
theorem isKWiseIndependentHash_binaryGaloisHash (k n ℓ : ℕ)
    [Fintype (GaloisField 2 (max ℓ (Nat.clog 2 n)))] :
    IsKWiseIndependentHash k (binaryGaloisHash k n ℓ) := by
  classical
  by_cases hr : max ℓ (Nat.clog 2 n) = 0
  · refine ⟨fun {T} _ y ↦ ?_⟩
    have hℓ0 : ℓ = 0 := Nat.eq_zero_of_le_zero ((le_max_left ℓ _).trans_eq hr)
    have h2ℓ : 2 ^ ℓ = 1 := by rw [hℓ0, pow_zero]
    have hall : ({coeffs : Fin k → GaloisField 2 (max ℓ (Nat.clog 2 n)) |
        T.restrict (binaryGaloisHash k n ℓ coeffs) = y} : Finset _) = Finset.univ := by
      ext coeffs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      funext a
      exact Fin.ext (by
        have h1 := (T.restrict (binaryGaloisHash k n ℓ coeffs) a).isLt
        have h2 := (y a).isLt
        omega)
    rw [hall, Finset.dens_univ, Fintype.card_fin, h2ℓ, Nat.cast_one, one_pow, inv_one]
  · have hn : n ≤ 2 ^ max ℓ (Nat.clog 2 n) :=
      Nat.le_trans (Nat.le_pow_clog Nat.one_lt_two n)
        (Nat.pow_le_pow_right (by norm_num) (le_max_right ℓ _))
    have hcomp := isKWise_fieldModTwoPow (k := k) (galoisEquivFin (max ℓ (Nat.clog 2 n)) hr)
      hn (le_max_left ℓ (Nat.clog 2 n))
    have hfun :
        (fun coeffs (i : Fin n) ↦
          modTwoPowProj (max ℓ (Nat.clog 2 n)) ℓ (galoisEquivFin (max ℓ (Nat.clog 2 n)) hr
            (polynomialHash coeffs
              ((galoisEquivFin (max ℓ (Nat.clog 2 n)) hr).symm
                ⟨i.val, lt_of_lt_of_le i.isLt hn⟩)))) = binaryGaloisHash k n ℓ := by
      funext coeffs i
      rw [binaryGaloisHash]
      dsimp only
      split_ifs
      rfl
    rwa [hfun] at hcomp

/-- Seed-space cardinality of `binaryGaloisHash k n ℓ` whenever `0 < max ℓ (Nat.clog 2 n)`. -/
lemma card_binaryGaloisHash_index (k n ℓ : ℕ) (hr : 0 < max ℓ (Nat.clog 2 n))
    [Fintype (GaloisField 2 (max ℓ (Nat.clog 2 n)))] :
    Fintype.card (Fin k → GaloisField 2 (max ℓ (Nat.clog 2 n))) =
      2 ^ (k * max ℓ (Nat.clog 2 n)) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_eq_nat_card,
    GaloisField.card 2 _ hr.ne', ← pow_mul, mul_comm]

/-- Existence of an explicit $k$-wise independent hash family `Fin n → Fin (2 ^ ℓ)` with seed
cardinality `2 ^ (k * max ℓ (Nat.clog 2 n))`. -/
theorem exists_kWiseIndependentHash_fin_two_pow (k n ℓ : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (H : ι → Fin n → Fin (2 ^ ℓ)),
      IsKWiseIndependentHash k H ∧
        Fintype.card ι = 2 ^ (k * max ℓ (Nat.clog 2 n)) := by
  by_cases hr : max ℓ (Nat.clog 2 n) = 0
  · have hℓ0 : ℓ = 0 := Nat.eq_zero_of_le_zero ((le_max_left ℓ _).trans_eq hr)
    subst hℓ0
    refine ⟨Unit, inferInstance, inferInstance, fun _ _ ↦ 0, ⟨fun {T} _ y ↦ ?_⟩,
      by rw [hr, mul_zero, pow_zero, Fintype.card_unit]⟩
    have hall : ({u : Unit | T.restrict (fun _ : Fin n ↦ (0 : Fin (2 ^ 0))) = y} : Finset Unit) =
        Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      funext a
      exact Fin.ext (by have h := (y a).isLt; norm_num at h; omega)
    rw [hall, Finset.dens_univ, Fintype.card_fin, pow_zero, Nat.cast_one, one_pow, inv_one]
  · let instF : Fintype (GaloisField 2 (max ℓ (Nat.clog 2 n))) := Fintype.ofFinite _
    exact ⟨Fin k → GaloisField 2 (max ℓ (Nat.clog 2 n)), inferInstance, inferInstance,
      binaryGaloisHash k n ℓ, @isKWiseIndependentHash_binaryGaloisHash k n ℓ instF,
      @card_binaryGaloisHash_index k n ℓ (Nat.pos_of_ne_zero hr) instF⟩

/-- Negative / sharpness witness: a constant hash family into a target of cardinality at least `2`
over a nonempty domain fails $k$-wise independence for every $k \ge 1$. -/
theorem not_isKWiseIndependentHash_const {α β ι : Type*} [Fintype ι]
    [Fintype β] [DecidableEq β] [Nonempty α] (hβ : 1 < Fintype.card β)
    {k : ℕ} (hk : 1 ≤ k) (b₀ : β) :
    ¬ IsKWiseIndependentHash k (fun (_ : ι) (_ : α) ↦ b₀) := by
  intro hH
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hex : ∃ b₁ : β, b₁ ≠ b₀ := by
    by_contra! hle
    have hcard : Fintype.card β ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun x y ↦ (hle x).trans (hle y).symm
    omega
  obtain ⟨b₁, hb₁⟩ := hex
  have h := hH.dens_filter_restrict_eq (T := {a₀}) (by simpa using hk) (fun _ ↦ b₁)
  have hempty : ({_i : ι | ({a₀} : Finset α).restrict (fun _ ↦ b₀) = fun _ ↦ b₁} : Finset ι) =
      ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro _ _ hEq
    exact hb₁.symm (congrFun hEq ⟨a₀, Finset.mem_singleton_self a₀⟩)
  rw [hempty, Finset.dens_empty, Finset.card_singleton, pow_one] at h
  have hpos : (0 : ℚ≥0) < ((Fintype.card β : ℚ≥0))⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hβ))
  exact hpos.ne h

private theorem exists_twoWise_finThree_finTwo :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (H : ι → Fin 3 → Fin 2),
      IsKWiseIndependentHash 2 H ∧ Fintype.card ι = 16 := by
  have h := exists_kWiseIndependentHash_fin_two_pow 2 3 1
  have hcalc : max 1 (Nat.clog 2 3) = 2 := by decide
  simpa [hcalc] using h

private theorem exists_oneWise_not_twoWise_finTwo :
    ∃ H : Fin 2 → Fin 2 → Fin 2,
      IsKWiseIndependentHash 1 H ∧
        ¬ IsKWiseIndependentHash 2 H := by
  refine ⟨fun i _ ↦ i, ⟨fun {T} hT y ↦ ?_⟩, fun h2 ↦ ?_⟩
  · rcases T.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · have hall : ({i : Fin 2 | (∅ : Finset (Fin 2)).restrict (fun _ ↦ i) = y} : Finset _) =
          Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        funext x
        exact (Finset.notMem_empty _ x.property).elim
      rw [hall, Finset.dens_univ, Finset.card_empty, pow_zero, inv_one]
    · have hT_eq : T = {a₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨ha₀, fun x hx ↦ Finset.card_le_one.mp hT x hx a₀ ha₀⟩
      subst hT_eq
      have hcard : ({i : Fin 2 | ({a₀} : Finset (Fin 2)).restrict (fun _ ↦ i) = y} : Finset _).card
          = 1 := by
        refine Finset.card_eq_one.mpr ⟨y ⟨a₀, Finset.mem_singleton_self a₀⟩, ?_⟩
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff,
          Finset.restrict]
        exact ⟨fun hi ↦ hi ⟨a₀, Finset.mem_singleton_self a₀⟩,
          fun hi x ↦ by
            have hx : x = ⟨a₀, Finset.mem_singleton_self a₀⟩ :=
              Subtype.ext (Finset.mem_singleton.mp x.property)
            rw [hx, hi]⟩
      rw [Finset.dens_eq_card_div_card, hcard, Finset.card_singleton, pow_one, Fintype.card_fin]
      norm_num
  · have h := h2.dens_filter_restrict_eq (T := Finset.univ) (by simp) (fun a ↦ a.val)
    have hempty : ({i : Fin 2 |
        (Finset.univ : Finset (Fin 2)).restrict (fun _ ↦ i) = fun a ↦ a.val} : Finset (Fin 2)) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hEq
      have h0 := congrFun hEq ⟨0, Finset.mem_univ 0⟩
      have h1 := congrFun hEq ⟨1, Finset.mem_univ 1⟩
      dsimp [Finset.restrict] at h0 h1
      have : (0 : Fin 2) = 1 := h0.symm.trans h1
      exact absurd this (by decide)
    rw [hempty, Finset.dens_empty, Finset.card_univ, Fintype.card_fin] at h
    norm_num at h

end BinaryGaloisConstruction

end PaperLib.BinaryGaloisHash
