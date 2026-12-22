module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.BalogSzemerediGowers
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Dyadic Tuple-Sumset Halving, Popular Intersections, and Small-Doubling Core Extraction

This module develops the combinatorial reduction machinery underlying higher-uniformity
Balog–Szemerédi–Gowers theorems on restricted tuple sumsets in commutative additive groups, proved
under standard Lean axioms:

1. **Cauchy–Schwarz popular set intersections**:
   - `Finset.exists_popular_inter_of_card_ge` and
     `Finset.exists_popular_inter_subset_of_card_ge`: given a family `F: ι → Finset α` of subsets
     of a finite ambient set `W` with `L ≤ #(F y)` for all `y ∈ Y`, Cauchy–Schwarz yields an anchor
     `y₀ ∈ Y` and a dense subfamily `Y₁ ⊆ Y` whose pairwise intersections `F y ∩ F y₀` all have
     cardinality at least `L ^ 2 / (2 * #W)`.
2. **Uniform-multiplicity dyadic fiber pruning**:
   - `Finset.exists_dyadic_fiber_subset`: partitions a nonempty finite set `R` with `#R ≤ M` by
     the binary logarithm `Nat.log 2` of fiber multiplicities of `f: α → β`, extracting a nonempty
     subset `R' ⊆ R` of size at least `#R / (Nat.log 2 M + 1)` on which preimages of arbitrary
     subsets `H' ⊆ R'.image f` retain proportional mass.
3. **Dense translate-overlap BSG core and iterated sumset transfer
**:
   - `Finset.exists_small_doubling_of_dense_add_subset`: combines Cauchy–Schwarz on restricted sum
     fibers with the asymmetric polynomial Balog–Szemerédi–Gowers theorem to extract a nonempty
     subset `H' ⊆ V` with `#(H' + H') ≤ 2 ^ 44 * (#Z) ^ (50 * τ) * #H'`.
   - `Finset.card_nsmul_le_of_singleton_add_subset_of_doubling`: transfers small doubling of `H'`
     to iterated sumset bounds `#(ℓ' • A') ≤ K ^ ℓ' * #H'` for any translated subset
     `{g₀} + A' ⊆ H'` via the Plünnecke–Ruzsa inequality.
4. **Coordinate fiber projection, single-coordinate slicing, and the dyadic halving dichotomy
**:
   - `Finset.exists_prefix_fiber_of_le` and `Finset.exists_coord_slice_of_nonempty`: reduce higher
     tuple arities `k ≥ k₀` to `k₀` by suffix pigeonhole and slice `r`-tuples down to `A' ⊆ A` by
     prefix pigeonhole.
   - `Finset.exists_halving_drop_or_core`: for any dense family `S ⊆ A ^ (r + r)`, either some
     half-arity family `S' ⊆ A ^ r` of size `≥ (#A) ^ (r - 6 * δ)` has compressed tuple sumset
     `≤ #(Σ(S)) ^ (1 - τ)`, or `A` contains a dense slice `A' ⊆ A` translated inside a
     small-doubling subset `H'` of `Σ(S)`.

## Main declarations

* `Finset.exists_popular_inter_of_card_ge`, `Finset.exists_popular_inter_subset_of_card_ge`
* `Finset.exists_dyadic_fiber_subset`
* `Finset.exists_small_doubling_of_dense_add_subset`,
  `Finset.card_nsmul_le_of_singleton_add_subset_of_doubling`
* `Finset.exists_prefix_fiber_of_le`, `Finset.exists_coord_slice_of_nonempty`,
  `Finset.exists_halving_drop_or_core`

## References

* Lisa Sauermann, Dmitrii Zakharov, *On the Erd\H{o}s--Ginzburg--Ziv Problem in large
  dimension*, arXiv:2302.14737 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise Combinatorics.Additive

namespace Finset

/-! ### 1. Cauchy–Schwarz Popular Set Intersections -/

section PopularInter

private lemma sum_sum_card_inter_eq_sum_sq {ι α : Type*} [DecidableEq α]
    (Y : Finset ι) (W : Finset α) (F : ι → Finset α) (hFW : ∀ y ∈ Y, F y ⊆ W) :
    (∑ y₁ ∈ Y, ∑ y₂ ∈ Y, #(F y₁ ∩ F y₂)) =
      ∑ x ∈ W, #{y ∈ Y | x ∈ F y} ^ 2 := by
  have h1 : ∀ y₁ ∈ Y, (∑ y₂ ∈ Y, #(F y₁ ∩ F y₂)) =
      ∑ x ∈ W, if x ∈ F y₁ then #{y₂ ∈ Y | x ∈ F y₂} else 0 := by
    intro y₁ hy₁
    have hsub : F y₁ ⊆ W := hFW y₁ hy₁
    have h2 : ∀ y₂ ∈ Y, #(F y₁ ∩ F y₂) = ∑ x ∈ F y₁, if x ∈ F y₂ then 1 else 0 := by
      intro y₂ _
      rw [← card_filter, filter_mem_eq_inter]
    rw [sum_congr rfl h2, sum_comm]
    have h3 : (∑ x ∈ F y₁, ∑ y₂ ∈ Y, if x ∈ F y₂ then 1 else 0) =
        ∑ x ∈ F y₁, #{y₂ ∈ Y | x ∈ F y₂} :=
      sum_congr rfl fun x _ ↦ by rw [card_filter]
    rw [h3, ← sum_filter]
    congr 1
    exact (filter_mem_eq_inter.trans (inter_eq_right.mpr hsub)).symm
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_filter, sum_const, smul_eq_mul, sq]

private lemma sum_card_eq_sum_fiber {ι α : Type*} [DecidableEq α]
    (Y : Finset ι) (W : Finset α) (F : ι → Finset α) (hFW : ∀ y ∈ Y, F y ⊆ W) :
    (∑ y ∈ Y, #(F y)) = ∑ x ∈ W, #{y ∈ Y | x ∈ F y} := by
  have h1 : ∀ y ∈ Y, #(F y) = ∑ x ∈ W, if x ∈ F y then 1 else 0 := by
    intro y hy
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hFW y hy)]
  rw [sum_congr rfl h1, sum_comm]
  exact sum_congr rfl fun x _ ↦ by rw [card_filter]

/-- **Cauchy–Schwarz popular intersection lemma**: if `Y` and `W` are nonempty finite sets and
every `y ∈ Y` indexes a subset `F y ⊆ W` of cardinality at least `L ≥ 0`, then there exists an
anchor `y₀ ∈ Y` whose intersections `F y ∩ F y₀` have average cardinality at least `L ^ 2 / #W`
across `y ∈ Y`. -/
theorem exists_popular_inter_of_card_ge {ι α : Type*} [DecidableEq α]
    {Y : Finset ι} (hY : Y.Nonempty) {W : Finset α} (hW : W.Nonempty)
    (F : ι → Finset α) (hFW : ∀ y ∈ Y, F y ⊆ W)
    {L : ℝ} (hL₀ : 0 ≤ L) (hFL : ∀ y ∈ Y, L ≤ (#(F y) : ℝ)) :
    ∃ y₀ ∈ Y, (#Y : ℝ) * L ^ 2 / (#W : ℝ) ≤ ∑ y ∈ Y, (#(F y ∩ F y₀) : ℝ) := by
  have hW_pos : (0 : ℝ) < (#W : ℝ) := Nat.cast_pos.mpr hW.card_pos
  have hsum_ge : (#Y : ℝ) * L ≤ ∑ x ∈ W, (#{y ∈ Y | x ∈ F y} : ℝ) := by
    have heq : (∑ y ∈ Y, (#(F y) : ℝ)) = ∑ x ∈ W, (#{y ∈ Y | x ∈ F y} : ℝ) := by
      exact_mod_cast sum_card_eq_sum_fiber Y W F hFW
    calc (#Y : ℝ) * L = ∑ _y ∈ Y, L := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Y, (#(F y) : ℝ) := sum_le_sum hFL
      _ = ∑ x ∈ W, (#{y ∈ Y | x ∈ F y} : ℝ) := heq
  have hcs := sum_mul_sq_le_sq_mul_sq W (fun _ ↦ (1 : ℝ)) (fun x ↦ (#{y ∈ Y | x ∈ F y} : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq_le : ((#Y : ℝ) * L) ^ 2 ≤
      (#W : ℝ) * ∑ y₀ ∈ Y, ∑ y ∈ Y, (#(F y ∩ F y₀) : ℝ) := by
    have hpow : ((#Y : ℝ) * L) ^ 2 ≤ (∑ x ∈ W, (#{y ∈ Y | x ∈ F y} : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_ge 2
    have hdouble : (∑ x ∈ W, (#{y ∈ Y | x ∈ F y} : ℝ) ^ 2) =
        ∑ y₀ ∈ Y, ∑ y ∈ Y, (#(F y ∩ F y₀) : ℝ) := by
      rw [sum_comm]
      exact_mod_cast (sum_sum_card_inter_eq_sum_sq Y W F hFW).symm
    exact hpow.trans (hdouble ▸ hcs)
  have havg : ∑ _y₀ ∈ Y, ((#Y : ℝ) * L ^ 2 / (#W : ℝ)) ≤
      ∑ y₀ ∈ Y, ∑ y ∈ Y, (#(F y ∩ F y₀) : ℝ) := by
    rw [sum_const, nsmul_eq_mul]
    have h1 := (div_le_iff₀ hW_pos).mpr (mul_comm (#W : ℝ) _ ▸ hsq_le)
    linarith [show (#Y : ℝ) * ((#Y : ℝ) * L ^ 2 / (#W : ℝ)) =
      ((#Y : ℝ) * L) ^ 2 / (#W : ℝ) by ring]
  exact exists_le_of_sum_le hY havg

/-- **Popular intersection subfamily extraction**: under the hypotheses of
`Finset.exists_popular_inter_of_card_ge`, there exist `y₀ ∈ Y` and a subset `Y₁ ⊆ Y` of
cardinality at least `#Y * L ^ 2 / (2 * #W ^ 2)` such that `#(F y ∩ F y₀) ≥ L ^ 2 / (2 * #W)` for
every `y ∈ Y₁`. -/
theorem exists_popular_inter_subset_of_card_ge {ι α : Type*} [DecidableEq α]
    {Y : Finset ι} (hY : Y.Nonempty) {W : Finset α} (hW : W.Nonempty)
    (F : ι → Finset α) (hFW : ∀ y ∈ Y, F y ⊆ W)
    {L : ℝ} (hL₀ : 0 ≤ L) (hFL : ∀ y ∈ Y, L ≤ (#(F y) : ℝ)) :
    ∃ y₀ ∈ Y, ∃ Y₁ ⊆ Y,
      (#Y : ℝ) * L ^ 2 / (2 * (#W : ℝ) ^ 2) ≤ (#Y₁ : ℝ) ∧
      ∀ y ∈ Y₁, L ^ 2 / (2 * (#W : ℝ)) ≤ (#(F y ∩ F y₀) : ℝ) := by
  classical
  have hW_pos : (0 : ℝ) < (#W : ℝ) := Nat.cast_pos.mpr hW.card_pos
  obtain ⟨y₀, hy₀, hsum⟩ := exists_popular_inter_of_card_ge hY hW F hFW hL₀ hFL
  set μ : ℝ := L ^ 2 / (2 * (#W : ℝ))
  set Y₁ : Finset ι := Y.filter fun y ↦ μ ≤ (#(F y ∩ F y₀) : ℝ)
  have hY₁_sub : Y₁ ⊆ Y := filter_subset _ _
  have hsplit : (∑ y ∈ Y, (#(F y ∩ F y₀) : ℝ)) =
      (∑ y ∈ Y₁, (#(F y ∩ F y₀) : ℝ)) + ∑ y ∈ Y \ Y₁, (#(F y ∩ F y₀) : ℝ) := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hY₁_sub]
  have hup₁ : (∑ y ∈ Y₁, (#(F y ∩ F y₀) : ℝ)) ≤ (#Y₁ : ℝ) * (#W : ℝ) := by
    calc (∑ y ∈ Y₁, (#(F y ∩ F y₀) : ℝ))
        ≤ ∑ _y ∈ Y₁, (#W : ℝ) := by
          refine sum_le_sum fun y hy ↦ ?_
          exact_mod_cast card_le_card (inter_subset_right.trans (hFW y₀ hy₀))
      _ = (#Y₁ : ℝ) * (#W : ℝ) := by rw [sum_const, nsmul_eq_mul]
  have hup₂ : (∑ y ∈ Y \ Y₁, (#(F y ∩ F y₀) : ℝ)) ≤ (#Y : ℝ) * μ := by
    have hμ_nn : 0 ≤ μ := by positivity
    calc (∑ y ∈ Y \ Y₁, (#(F y ∩ F y₀) : ℝ))
        ≤ ∑ _y ∈ Y \ Y₁, μ := by
          refine sum_le_sum fun y hy ↦ ?_
          rw [mem_sdiff, mem_filter, not_and, not_le] at hy
          exact (hy.2 hy.1).le
      _ = (#(Y \ Y₁) : ℝ) * μ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (#Y : ℝ) * μ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) hμ_nn
  have hdiff : (#Y : ℝ) * μ ≤ (#Y₁ : ℝ) * (#W : ℝ) := by
    have htwo : (#Y : ℝ) * L ^ 2 / (#W : ℝ) = 2 * ((#Y : ℝ) * μ) := by
      dsimp [μ]
      field_simp [hW_pos.ne']
    linarith
  have hcard : (#Y : ℝ) * L ^ 2 / (2 * (#W : ℝ) ^ 2) ≤ (#Y₁ : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have heq : (#Y : ℝ) * L ^ 2 = (#Y : ℝ) * μ * (2 * (#W : ℝ)) := by
      dsimp [μ]
      field_simp [hW_pos.ne']
    nlinarith
  exact ⟨y₀, hy₀, Y₁, hY₁_sub, hcard, fun y hy ↦ (mem_filter.mp hy).2⟩

end PopularInter

/-! ### 2. Uniform-Multiplicity Dyadic Fiber Pruning -/

section DyadicFiber

/-- **Uniform-multiplicity dyadic fiber pruning**: for any nonempty finite set `R : Finset α` with
`#R ≤ M` and any map `f : α → β`, partitioning `R` by `Nat.log 2` of the `f`-fiber
multiplicity yields a nonempty subset `R' ⊆ R` with `#R ≤ (Nat.log 2 M + 1) * #R'` such that for
every `H' ⊆ R'.image f`, `#R' * #H' ≤ 2 * #(R'.image f) * #{z ∈ R' | f z ∈ H'}`. -/
theorem exists_dyadic_fiber_subset {α β : Type*} [DecidableEq β]
    {R : Finset α} (hR : R.Nonempty) {M : ℕ} (hRM : #R ≤ M) (f : α → β) :
    ∃ R' ⊆ R,
      R'.Nonempty ∧
      (#R : ℝ) ≤ ((Nat.log 2 M + 1 : ℕ) : ℝ) * (#R' : ℝ) ∧
      ∀ H' ⊆ R'.image f,
        (#R' : ℝ) * (#H' : ℝ) ≤
          2 * (#(R'.image f) : ℝ) * (#(R'.filter fun z ↦ f z ∈ H') : ℝ) := by
  classical
  let mult : β → ℕ := fun b ↦ #{z ∈ R | f z = b}
  let B : ℕ := Nat.log 2 M + 1
  let bucket : ℕ → Finset α := fun t ↦ R.filter fun z ↦ Nat.log 2 (mult (f z)) = t
  have hB_ne : (range B).Nonempty := nonempty_range_iff.mpr (by omega)
  have hpart : ∑ t ∈ range B, #(bucket t) = #R := by
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    intro z hz
    rw [mem_range]
    have hm_le : mult (f z) ≤ M :=
      (card_le_card (filter_subset _ _)).trans hRM
    exact Nat.lt_succ_of_le (Nat.log_mono_right hm_le)
  have havg : ∑ _t ∈ range B, ((#R : ℝ) / (B : ℝ)) ≤ ∑ t ∈ range B, (#(bucket t) : ℝ) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hB_pos.ne']
    exact_mod_cast hpart.symm.le
  obtain ⟨t₀, _, ht₀⟩ := exists_le_of_sum_le hB_ne havg
  set R' := bucket t₀
  have hR'_sub : R' ⊆ R := filter_subset _ _
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hR'_card : (#R : ℝ) ≤ (B : ℝ) * (#R' : ℝ) := by
    have := (div_le_iff₀' hB_pos).mp ht₀
    linarith
  have hR'_ne : R'.Nonempty := by
    have hR_pos : (0 : ℝ) < (#R : ℝ) := Nat.cast_pos.mpr hR.card_pos
    have hpos : (0 : ℝ) < (#R' : ℝ) := pos_of_mul_pos_right (hR_pos.trans_le hR'_card) hB_pos.le
    exact card_pos.mp (Nat.cast_pos.mp hpos)
  refine ⟨R', hR'_sub, hR'_ne, hR'_card, fun H' hH' ↦ ?_⟩
  have hfiber_eq : ∀ v ∈ R'.image f, #{z ∈ R' | f z = v} = mult v := by
    intro v hv
    obtain ⟨z₀, hz₀, rfl⟩ := mem_image.mp hv
    have ht₀_eq : Nat.log 2 (mult (f z₀)) = t₀ := (mem_filter.mp hz₀).2
    congr 1
    ext z
    simp only [R', bucket, mem_filter]
    exact ⟨fun ⟨⟨hzR, _⟩, hfz⟩ ↦ ⟨hzR, hfz⟩,
      fun ⟨hzR, hfz⟩ ↦ ⟨⟨hzR, hfz.symm ▸ ht₀_eq⟩, hfz⟩⟩
  have hfiber_bounds : ∀ v ∈ R'.image f,
      2 ^ t₀ ≤ #{z ∈ R' | f z = v} ∧ #{z ∈ R' | f z = v} ≤ 2 ^ (t₀ + 1) := by
    intro v hv
    obtain ⟨z₀, hz₀, rfl⟩ := mem_image.mp hv
    have hz₀R : z₀ ∈ R := hR'_sub hz₀
    have ht₀_eq : Nat.log 2 (mult (f z₀)) = t₀ := (mem_filter.mp hz₀).2
    have hm_pos : 0 < mult (f z₀) := card_pos.mpr ⟨z₀, mem_filter.mpr ⟨hz₀R, rfl⟩⟩
    have hm_ne : mult (f z₀) ≠ 0 := hm_pos.ne'
    rw [hfiber_eq (f z₀) hv, ← ht₀_eq]
    exact ⟨Nat.pow_log_le_self 2 hm_ne,
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _).le⟩
  have hR'_upper : #R' ≤ 2 * #(R'.image f) * 2 ^ t₀ := by
    have hsum_R' : ∑ v ∈ R'.image f, #{z ∈ R' | f z = v} = #R' := by
      rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
      exact fun z hz ↦ mem_image_of_mem f hz
    calc #R' = ∑ v ∈ R'.image f, #{z ∈ R' | f z = v} := hsum_R'.symm
      _ ≤ ∑ _v ∈ R'.image f, 2 ^ (t₀ + 1) :=
          sum_le_sum fun v hv ↦ (hfiber_bounds v hv).2
      _ = #(R'.image f) * 2 ^ (t₀ + 1) := by rw [sum_const, smul_eq_mul]
      _ = 2 * #(R'.image f) * 2 ^ t₀ := by ring
  have hH'_lower : #H' * 2 ^ t₀ ≤ #{z ∈ R' | f z ∈ H'} := by
    have hsum_H' : ∑ v ∈ H', #{z ∈ R' | f z = v} = #{z ∈ R' | f z ∈ H'} :=
      sum_card_fiberwise_eq_card_filter R' H' f
    calc #H' * 2 ^ t₀ = ∑ _v ∈ H', 2 ^ t₀ := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ H', #{z ∈ R' | f z = v} :=
          sum_le_sum fun v hv ↦ (hfiber_bounds v (hH' hv)).1
      _ = #{z ∈ R' | f z ∈ H'} := hsum_H'
  have hnat : #R' * #H' ≤ 2 * #(R'.image f) * #{z ∈ R' | f z ∈ H'} := by
    calc #R' * #H' ≤ (2 * #(R'.image f) * 2 ^ t₀) * #H' := Nat.mul_le_mul_right _ hR'_upper
      _ = 2 * #(R'.image f) * (#H' * 2 ^ t₀) := by ring
      _ ≤ 2 * #(R'.image f) * #{z ∈ R' | f z ∈ H'} := Nat.mul_le_mul_left _ hH'_lower
  exact_mod_cast hnat

end DyadicFiber

/-! ### 3. Dense Translate-Overlap BSG Core and Iterated Sumset Transfer -/

section BSGCore

private lemma sq_card_restricted_add_le_card_mul_addEnergy
    {G : Type*} [AddCommGroup G] [DecidableEq G] (V U Z : Finset G) :
    (#((V ×ˢ U).filter fun p ↦ p.1 + p.2 ∈ Z) : ℝ) ^ 2 ≤
      (#Z : ℝ) * (E[V, U] : ℝ) := by
  let E_VU := (V ×ˢ U).filter fun p ↦ p.1 + p.2 ∈ Z
  have hsum : #E_VU = ∑ z ∈ Z, V.addConvolution U z := by
    have hfib : ∀ z ∈ Z, #{p ∈ E_VU | p.1 + p.2 = z} = V.addConvolution U z := by
      intro z hz
      rw [← card_add_eq]
      congr 1
      ext p
      simp only [E_VU, mem_filter]
      exact ⟨fun ⟨⟨hp, _⟩, heq⟩ ↦ ⟨hp, heq⟩, fun ⟨hp, heq⟩ ↦ ⟨⟨hp, heq ▸ hz⟩, heq⟩⟩
    rw [← sum_congr rfl hfib, sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    exact fun p hp ↦ (mem_filter.mp hp).2
  have hcs := sum_mul_sq_le_sq_mul_sq Z (fun _ ↦ (1 : ℝ)) (fun z ↦ (V.addConvolution U z : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsub_sum : (∑ z ∈ Z, (V.addConvolution U z : ℝ) ^ 2) ≤ (E[V, U] : ℝ) := by
    have hnat : (∑ z ∈ Z, V.addConvolution U z ^ 2) ≤ E[V, U] := by
      rw [addEnergy_eq_sum_sq_addConvolution]
      have hsplit : (∑ z ∈ Z, V.addConvolution U z ^ 2) =
          (∑ z ∈ Z ∩ (V + U), V.addConvolution U z ^ 2) +
            ∑ z ∈ Z \ (V + U), V.addConvolution U z ^ 2 := by
        have hunion : (Z ∩ (V + U)) ∪ (Z \ (V + U)) = Z := by
          ext x
          simp only [mem_union, mem_inter, mem_sdiff]
          tauto
        rw [← sum_union (disjoint_sdiff_self_right.mono_left inter_subset_right), hunion]
      have hzero : (∑ z ∈ Z \ (V + U), V.addConvolution U z ^ 2) = 0 := by
        refine sum_eq_zero fun z hz ↦ ?_
        have hc0 : V.addConvolution U z = 0 := by
          by_contra hne
          exact (mem_sdiff.mp hz).2 (addConvolution_ne_zero.mp hne)
        rw [hc0, zero_pow (by omega)]
      rw [hsplit, hzero, add_zero]
      exact sum_le_sum_of_subset inter_subset_right
    exact_mod_cast hnat
  have hsum_real : (#E_VU : ℝ) = ∑ z ∈ Z, (V.addConvolution U z : ℝ) := by
    exact_mod_cast hsum
  rw [hsum_real]
  exact hcs.trans (mul_le_mul_of_nonneg_left hsub_sum (Nat.cast_nonneg _))

/-- **Dense translate-overlap small-doubling core extraction**: in a commutative additive group `G`,
if nonempty finite subsets `U, V, Z ⊆ G` satisfy `#V ≤ #Z`, `(#Z) ^ (1 - τ) ≤ #U` (`τ : ℝ`), and
every `u ∈ U` admits a subset `I ⊆ V` with `{u} + I ⊆ Z` and `(#Z) ^ (1 - τ) ≤ #I`, then `V`
contains a nonempty subset `H'` with `(#Z) ^ (-(5 / 2) * τ) / 8 * #V ≤ #H'` and
`#(H' + H') ≤ 2 ^ 44 * (#Z) ^ (50 * τ) * #H'`. -/
theorem exists_small_doubling_of_dense_add_subset
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {U V Z : Finset G} (hU : U.Nonempty) (hV : V.Nonempty) (hZ : Z.Nonempty)
    (hVZ : #V ≤ #Z) {τ : ℝ}
    (hU_card : (#Z : ℝ) ^ (1 - τ) ≤ (#U : ℝ))
    (hI : ∀ u ∈ U, ∃ I ⊆ V, {u} + I ⊆ Z ∧ (#Z : ℝ) ^ (1 - τ) ≤ (#I : ℝ)) :
    ∃ H' ⊆ V,
      H'.Nonempty ∧
      (#Z : ℝ) ^ (-(5 / 2 : ℝ) * τ) / 8 * (#V : ℝ) ≤ (#H' : ℝ) ∧
      (#(H' + H') : ℝ) ≤ 2 ^ 44 * (#Z : ℝ) ^ (50 * τ) * (#H' : ℝ) := by
  have hZ_pos : (0 : ℝ) < (#Z : ℝ) := Nat.cast_pos.mpr hZ.card_pos
  let E_VU := (V ×ˢ U).filter fun p ↦ p.1 + p.2 ∈ Z
  have hE_card : (#U : ℝ) * (#Z : ℝ) ^ (1 - τ) ≤ (#E_VU : ℝ) := by
    have hfib_sum : (∑ u ∈ U, (#{v ∈ V | v + u ∈ Z} : ℝ)) = (#E_VU : ℝ) := by
      have h1 : ∀ u ∈ U, #{v ∈ V | v + u ∈ Z} = #{p ∈ E_VU | p.2 = u} := by
        intro u hu
        refine card_nbij' (fun v ↦ (v, u)) Prod.fst ?_ ?_ (fun _ _ ↦ rfl) ?_
        · intro v hv
          rw [mem_coe, mem_filter] at hv ⊢
          exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hv.1, hu⟩, hv.2⟩, rfl⟩
        · intro p hp
          rw [mem_coe, mem_filter] at hp ⊢
          have hpE := mem_filter.mp hp.1
          exact ⟨(mem_product.mp hpE.1).1, hp.2 ▸ hpE.2⟩
        · intro p hp
          rw [mem_coe, mem_filter] at hp
          exact Prod.ext rfl hp.2.symm
      have hnat : (∑ u ∈ U, #{v ∈ V | v + u ∈ Z}) = #E_VU := by
        rw [sum_congr rfl h1, sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
        exact fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).2
      exact_mod_cast hnat
    rw [← hfib_sum]
    calc (#U : ℝ) * (#Z : ℝ) ^ (1 - τ)
        = ∑ _u ∈ U, (#Z : ℝ) ^ (1 - τ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ U, (#{v ∈ V | v + u ∈ Z} : ℝ) := by
          refine sum_le_sum fun u hu ↦ ?_
          obtain ⟨I, hIV, huI, hIcard⟩ := hI u hu
          refine hIcard.trans (Nat.cast_le.mpr (card_le_card fun v hv ↦ ?_))
          rw [mem_filter]
          exact ⟨hIV hv, add_comm u v ▸ huI (add_mem_add (mem_singleton_self u) hv)⟩
  have hcs := sq_card_restricted_add_le_card_mul_addEnergy V U Z
  have hE_low : (#U : ℝ) ^ 2 * (#Z : ℝ) ^ (1 - 2 * τ) ≤ (E[V, U] : ℝ) := by
    have hsq : ((#U : ℝ) * (#Z : ℝ) ^ (1 - τ)) ^ 2 ≤ (#Z : ℝ) * (E[V, U] : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hE_card 2).trans hcs
    have hexp : ((#Z : ℝ) ^ (1 - τ)) ^ 2 = (#Z : ℝ) * (#Z : ℝ) ^ (1 - 2 * τ) := by
      calc ((#Z : ℝ) ^ (1 - τ)) ^ 2
          = (#Z : ℝ) ^ ((1 - τ) * 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hZ_pos.le, Nat.cast_ofNat]
        _ = (#Z : ℝ) ^ ((1 : ℝ) + (1 - 2 * τ)) := by congr 1; ring
        _ = (#Z : ℝ) * (#Z : ℝ) ^ (1 - 2 * τ) := by rw [Real.rpow_add hZ_pos, Real.rpow_one]
    have hmul : (#Z : ℝ) * ((#U : ℝ) ^ 2 * (#Z : ℝ) ^ (1 - 2 * τ)) ≤
        (#Z : ℝ) * (E[V, U] : ℝ) := by
      calc (#Z : ℝ) * ((#U : ℝ) ^ 2 * (#Z : ℝ) ^ (1 - 2 * τ))
          = (#U : ℝ) ^ 2 * ((#Z : ℝ) * (#Z : ℝ) ^ (1 - 2 * τ)) := by ring
        _ = ((#U : ℝ) * (#Z : ℝ) ^ (1 - τ)) ^ 2 := by rw [← hexp]; ring
        _ ≤ (#Z : ℝ) * (E[V, U] : ℝ) := hsq
    exact le_of_mul_le_mul_left hmul hZ_pos
  set c_bsg : ℝ := (#Z : ℝ) ^ (-(5 / 2 : ℝ) * τ)
  have hc_pos : 0 < c_bsg := Real.rpow_pos_of_pos hZ_pos _
  have hE_bsg : c_bsg ^ 2 * (#V : ℝ) ^ 3 * (#U : ℝ) ^ 3 ≤ (E[V, U] : ℝ) ^ 2 := by
    have hc_sq : c_bsg ^ 2 = (#Z : ℝ) ^ (-5 * τ) := by
      dsimp [c_bsg]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hZ_pos.le]
      congr 1
      ring
    have hVZ_real : (#V : ℝ) ^ 3 ≤ (#Z : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hVZ) 3
    have hZ_split : (#Z : ℝ) ^ (-5 * τ) * (#Z : ℝ) ^ 3 =
        (#Z : ℝ) ^ (1 - τ) * (#Z : ℝ) ^ (2 - 4 * τ) := by
      rw [← Real.rpow_natCast (#Z : ℝ) 3, ← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos]
      congr 1
      ring
    calc c_bsg ^ 2 * (#V : ℝ) ^ 3 * (#U : ℝ) ^ 3
        ≤ (#Z : ℝ) ^ (-5 * τ) * (#Z : ℝ) ^ 3 * (#U : ℝ) ^ 3 := by
          rw [hc_sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hVZ_real (by positivity)) (by positivity)
      _ = (#Z : ℝ) ^ (1 - τ) * (#Z : ℝ) ^ (2 - 4 * τ) * (#U : ℝ) ^ 3 := by rw [hZ_split]
      _ ≤ (#U : ℝ) * (#Z : ℝ) ^ (2 - 4 * τ) * (#U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hU_card (by positivity)) (by positivity)
      _ = ((#U : ℝ) ^ 2 * (#Z : ℝ) ^ (1 - 2 * τ)) ^ 2 := by
          have hexp2 : ((#Z : ℝ) ^ (1 - 2 * τ)) ^ 2 = (#Z : ℝ) ^ (2 - 4 * τ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hZ_pos.le]
            congr 1
            ring
          rw [← hexp2]
          ring
      _ ≤ (E[V, U] : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hE_low 2
  obtain ⟨H', hH'V, hH'_ne, hH'_card, _, hH'_add⟩ :=
    balog_szemeredi_gowers_sub_and_add hV hU hc_pos hE_bsg
  have hV_le_H' : (#V : ℝ) ≤ 8 / c_bsg * (#H' : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    linarith
  have hH'_doub : (#(H' + H') : ℝ) ≤ 2 ^ 44 * (#Z : ℝ) ^ (50 * τ) * (#H' : ℝ) := by
    have hc20 : c_bsg ^ 20 = (#Z : ℝ) ^ (-50 * τ) := by
      dsimp [c_bsg]
      rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul hZ_pos.le]
      congr 1
      ring
    have hinv : 1 / c_bsg ^ 20 = (#Z : ℝ) ^ (50 * τ) := by
      rw [hc20, one_div, ← Real.rpow_neg hZ_pos.le]
      congr 1
      ring
    calc (#(H' + H') : ℝ)
        ≤ 2 ^ 41 / c_bsg ^ 19 * (#V : ℝ) := hH'_add
      _ ≤ 2 ^ 41 / c_bsg ^ 19 * (8 / c_bsg * (#H' : ℝ)) :=
          mul_le_mul_of_nonneg_left hV_le_H' (by positivity)
      _ = 2 ^ 44 * (1 / c_bsg ^ 20) * (#H' : ℝ) := by
          field_simp [hc_pos.ne']
          ring
      _ = 2 ^ 44 * (#Z : ℝ) ^ (50 * τ) * (#H' : ℝ) := by rw [hinv]
  exact ⟨H', hH'V, hH'_ne, hH'_card, hH'_doub⟩

private lemma singleton_nsmul_add_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (g₀ : G) (A' : Finset G) :
    ∀ ℓ' : ℕ, ({ℓ' • g₀} : Finset G) + ℓ' • A' = ℓ' • (({g₀} : Finset G) + A')
  | 0 => by simp [singleton_zero]
  | ℓ' + 1 => by
    rw [succ_nsmul, ← singleton_add_singleton, succ_nsmul, add_assoc,
      ← add_assoc ({g₀} : Finset G), add_comm ({g₀} : Finset G) (ℓ' • A'), add_assoc,
      ← add_assoc ({ℓ' • g₀} : Finset G), singleton_nsmul_add_nsmul g₀ A' ℓ', ← succ_nsmul]

/-- **Iterated sumset bound via translated containment and Plünnecke–Ruzsa**: if `H' ⊆ G` is
nonempty with `#(H' + H') ≤ K * #H'` and `{g₀} + A' ⊆ H'`, then
`#(ℓ' • A') ≤ K ^ ℓ' * #H'` for every `ℓ' : ℕ`. -/
theorem card_nsmul_le_of_singleton_add_subset_of_doubling
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A' H' : Finset G} (hH' : H'.Nonempty) {g₀ : G} (hsub : ({g₀} : Finset G) + A' ⊆ H')
    {K : ℝ} (hdoub : (#(H' + H') : ℝ) ≤ K * (#H' : ℝ)) (ℓ' : ℕ) :
    (#(ℓ' • A') : ℝ) ≤ K ^ ℓ' * (#H' : ℝ) := by
  have hH'_pos : (0 : ℝ) < (#H' : ℝ) := Nat.cast_pos.mpr hH'.card_pos
  have hcard_le : #(ℓ' • A') ≤ #(ℓ' • H') := by
    have hsub' : ({ℓ' • g₀} : Finset G) + ℓ' • A' ⊆ ℓ' • H' := by
      rw [singleton_nsmul_add_nsmul]
      exact nsmul_subset_nsmul_left hsub
    simpa only [card_singleton_add] using card_le_card hsub'
  have hpr_rat := pluennecke_ruzsa_inequality_nsmul_add hH' H' ℓ'
  have hpr : (#(ℓ' • H') : ℝ) ≤ ((#(H' + H') : ℝ) / (#H' : ℝ)) ^ ℓ' * (#H' : ℝ) := by
    have hcast : ((#(ℓ' • H') : ℚ≥0) : ℝ) ≤
        ((((#(H' + H') / #H' : ℚ≥0) ^ ℓ' * #H' : ℚ≥0)) : ℝ) :=
      NNRat.cast_le.mpr hpr_rat
    simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using hcast
  have hdiv_le : (#(H' + H') : ℝ) / (#H' : ℝ) ≤ K := (div_le_iff₀ hH'_pos).mpr hdoub
  calc (#(ℓ' • A') : ℝ)
      ≤ (#(ℓ' • H') : ℝ) := Nat.cast_le.mpr hcard_le
    _ ≤ ((#(H' + H') : ℝ) / (#H' : ℝ)) ^ ℓ' * (#H' : ℝ) := hpr
    _ ≤ K ^ ℓ' * (#H' : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdiv_le ℓ') hH'_pos.le

end BSGCore

/-! ### 4. Coordinate Splitting, Suffix Projection, and the Dyadic Halving Dichotomy -/

section HalvingDichotomy

private lemma fin_append_left_right {G : Type*} {m n : ℕ} (x : Fin (m + n) → G) :
    Fin.append (fun i ↦ x (Fin.castAdd n i)) (fun j ↦ x (Fin.natAdd m j)) = x := by
  funext k
  exact Fin.addCases (fun i ↦ Fin.append_left _ _ i) (fun j ↦ Fin.append_right _ _ j) k

private lemma sum_fin_append {G : Type*} [AddCommMonoid G] {m n : ℕ}
    (u : Fin m → G) (v : Fin n → G) :
    (∑ k : Fin (m + n), Fin.append u v k) = (∑ i : Fin m, u i) + ∑ j : Fin n, v j := by
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- **Suffix pigeonhole arity reduction**: if `k₀ ≤ k`, `A : Finset G` is nonempty, and every
tuple in `S : Finset (Fin k → G)` has entries in `A`, then fixing a popular suffix in
`A ^ (k - k₀)` yields a family `S₀ : Finset (Fin k₀ → G)` with entries in `A` such that
`#S ≤ #A ^ (k - k₀) * #S₀` and `#(S₀.image (∑)) ≤ #(S.image (∑))`. -/
theorem exists_prefix_fiber_of_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k₀ k : ℕ} (hk : k₀ ≤ k) {A : Finset G} (hA : A.Nonempty)
    (S : Finset (Fin k → G)) (hSA : ∀ y ∈ S, ∀ i : Fin k, y i ∈ A) :
    ∃ S₀ : Finset (Fin k₀ → G),
      (∀ u ∈ S₀, ∀ i : Fin k₀, u i ∈ A) ∧
      (#S : ℝ) ≤ (#A : ℝ) ^ (k - k₀) * (#S₀ : ℝ) ∧
      #(S₀.image fun u ↦ ∑ i : Fin k₀, u i) ≤ #(S.image fun y ↦ ∑ i : Fin k, y i) := by
  let m : ℕ := k - k₀
  have hkm : k₀ + m = k := Nat.add_sub_of_le hk
  let e : Fin (k₀ + m) ≃ Fin k := finCongr hkm
  let Ak₀ : Finset (Fin k₀ → G) := Fintype.piFinset fun _ : Fin k₀ ↦ A
  let Am : Finset (Fin m → G) := Fintype.piFinset fun _ : Fin m ↦ A
  obtain ⟨a₀, ha₀⟩ := hA
  have hAm_ne : Am.Nonempty := ⟨fun _ ↦ a₀, Fintype.mem_piFinset.mpr fun _ ↦ ha₀⟩
  let mkTuple : (Fin k₀ → G) → (Fin m → G) → (Fin k → G) :=
    fun u v i ↦ Fin.append u v (e.symm i)
  let fiber : (Fin m → G) → Finset (Fin k₀ → G) :=
    fun v ↦ Ak₀.filter fun u ↦ mkTuple u v ∈ S
  have hpart : ∑ v ∈ Am, #(fiber v) = #S := by
    let tailOf : (Fin k → G) → (Fin m → G) := fun y j ↦ y (e (Fin.natAdd k₀ j))
    let headOf : (Fin k → G) → (Fin k₀ → G) := fun y i ↦ y (e (Fin.castAdd m i))
    have hmk_inv : ∀ y : Fin k → G, mkTuple (headOf y) (tailOf y) = y := by
      intro y
      funext i
      dsimp [mkTuple, headOf, tailOf]
      have happ := fin_append_left_right (fun r : Fin (k₀ + m) ↦ y (e r))
      have hcongr := congrFun happ (e.symm i)
      simpa using hcongr
    have hfib_eq : ∀ v ∈ Am, #(fiber v) = #{y ∈ S | tailOf y = v} := by
      intro v hv
      refine card_nbij' (fun u ↦ mkTuple u v) headOf ?_ ?_ ?_ ?_
      · intro u hu
        rw [mem_coe, mem_filter] at hu ⊢
        refine ⟨hu.2, ?_⟩
        funext j
        simp [tailOf, mkTuple, Fin.append_right]
      · intro y hy
        rw [mem_coe, mem_filter] at hy ⊢
        refine ⟨Fintype.mem_piFinset.mpr fun i ↦ hSA y hy.1 _, ?_⟩
        rw [← hy.2, hmk_inv]
        exact hy.1
      · intro u _
        funext i
        simp [headOf, mkTuple, Fin.append_left]
      · intro y hy
        rw [mem_coe, mem_filter] at hy
        rw [← hy.2]
        exact hmk_inv y
    rw [sum_congr rfl hfib_eq, sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    intro y hy
    exact Fintype.mem_piFinset.mpr fun j ↦ hSA y hy _
  have hAm_card : (#Am : ℝ) = (#A : ℝ) ^ m := by
    simp [Am, Fintype.card_piFinset]
  have hAm_pos : (0 : ℝ) < (#Am : ℝ) := Nat.cast_pos.mpr hAm_ne.card_pos
  have havg : ∑ _v ∈ Am, ((#S : ℝ) / (#Am : ℝ)) ≤ ∑ v ∈ Am, (#(fiber v) : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hAm_pos.ne']
    exact_mod_cast hpart.symm.le
  obtain ⟨v₀, _, hv₀⟩ := exists_le_of_sum_le hAm_ne havg
  set S₀ := fiber v₀
  have hS₀_card : (#S : ℝ) ≤ (#A : ℝ) ^ m * (#S₀ : ℝ) := by
    have := (div_le_iff₀' hAm_pos).mp hv₀
    rwa [hAm_card] at this
  have hS₀_A : ∀ u ∈ S₀, ∀ i : Fin k₀, u i ∈ A :=
    fun u hu i ↦ Fintype.mem_piFinset.mp (mem_filter.mp hu).1 i
  let s₀ : G := ∑ j : Fin m, v₀ j
  have hsub : (S₀.image fun u ↦ ∑ i : Fin k₀, u i) + {s₀} ⊆
      S.image fun y ↦ ∑ i : Fin k, y i := by
    intro z hz
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_add.mp hz
    rw [mem_singleton.mp hg]
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨mkTuple u v₀, (mem_filter.mp hu).2, ?_⟩
    have hsum_e : (∑ i : Fin k, mkTuple u v₀ i) =
        ∑ r : Fin (k₀ + m), Fin.append u v₀ r := by
      refine Equiv.sum_comp e.symm (fun r ↦ Fin.append u v₀ r)
    rw [hsum_e, sum_fin_append]
  have hsum_card : #(S₀.image fun u ↦ ∑ i : Fin k₀, u i) ≤
      #(S.image fun y ↦ ∑ i : Fin k, y i) := by
    simpa only [card_add_singleton] using card_le_card hsub
  exact ⟨S₀, hS₀_A, hS₀_card, hsum_card⟩

/-- **Single-coordinate slice extraction**: if `1 ≤ r`, `A : Finset G` is nonempty, and every
tuple `z ∈ H''` (`H'' : Finset (Fin r → G)`) has entries in `A` and coordinate sum in `H'`, then
fixing a popular `(r - 1)`-prefix yields `A' ⊆ A` and `g₀ : G` with
`#H'' ≤ #A ^ (r - 1) * #A'` and `{g₀} + A' ⊆ H'`. -/
theorem exists_coord_slice_of_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G]
    {r : ℕ} (hr : 1 ≤ r) {A : Finset G} (hA : A.Nonempty)
    (H'' : Finset (Fin r → G)) (hA_mem : ∀ z ∈ H'', ∀ i : Fin r, z i ∈ A)
    {H' : Finset G} (hsum_mem : ∀ z ∈ H'', (∑ i : Fin r, z i) ∈ H') :
    ∃ A' ⊆ A, ∃ g₀ : G,
      (#H'' : ℝ) ≤ (#A : ℝ) ^ (r - 1) * (#A' : ℝ) ∧
      ({g₀} : Finset G) + A' ⊆ H' := by
  let m : ℕ := r - 1
  have hm : m + 1 = r := Nat.sub_add_cancel hr
  let e : Fin (m + 1) ≃ Fin r := finCongr hm
  let Am : Finset (Fin m → G) := Fintype.piFinset fun _ : Fin m ↦ A
  obtain ⟨a₀, ha₀⟩ := hA
  have hAm_ne : Am.Nonempty := ⟨fun _ ↦ a₀, Fintype.mem_piFinset.mpr fun _ ↦ ha₀⟩
  let mkSnoc : (Fin m → G) → G → (Fin r → G) :=
    fun w a i ↦ Fin.snoc (α := fun _ ↦ G) w a (e.symm i)
  let slice : (Fin m → G) → Finset G := fun w ↦ A.filter fun a ↦ mkSnoc w a ∈ H''
  have hpart : ∑ w ∈ Am, #(slice w) = #H'' := by
    let initOf : (Fin r → G) → (Fin m → G) := fun z i ↦ z (e i.castSucc)
    let lastOf : (Fin r → G) → G := fun z ↦ z (e (Fin.last m))
    have hsnoc_inv : ∀ z : Fin r → G, mkSnoc (initOf z) (lastOf z) = z := by
      intro z
      funext i
      dsimp [mkSnoc, initOf, lastOf]
      have h1 := congrFun (Fin.snoc_init_self (fun j : Fin (m + 1) ↦ z (e j))) (e.symm i)
      exact h1.trans (congrArg z (e.apply_symm_apply i))
    have hfib_eq : ∀ w ∈ Am, #(slice w) = #{z ∈ H'' | initOf z = w} := by
      intro w _
      refine card_nbij' (fun a ↦ mkSnoc w a) lastOf ?_ ?_ ?_ ?_
      · intro a ha
        rw [mem_coe, mem_filter] at ha ⊢
        refine ⟨ha.2, ?_⟩
        funext i
        simp [initOf, mkSnoc]
      · intro z hz
        rw [mem_coe, mem_filter] at hz ⊢
        refine ⟨hA_mem z hz.1 _, ?_⟩
        rw [← hz.2, hsnoc_inv]
        exact hz.1
      · intro a _
        simp [lastOf, mkSnoc]
      · intro z hz
        rw [mem_coe, mem_filter] at hz
        rw [← hz.2]
        exact hsnoc_inv z
    rw [sum_congr rfl hfib_eq, sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    intro z hz
    exact Fintype.mem_piFinset.mpr fun i ↦ hA_mem z hz _
  have hAm_card : (#Am : ℝ) = (#A : ℝ) ^ m := by
    simp [Am, Fintype.card_piFinset]
  have hAm_pos : (0 : ℝ) < (#Am : ℝ) := Nat.cast_pos.mpr hAm_ne.card_pos
  have havg : ∑ _w ∈ Am, ((#H'' : ℝ) / (#Am : ℝ)) ≤ ∑ w ∈ Am, (#(slice w) : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hAm_pos.ne']
    exact_mod_cast hpart.symm.le
  obtain ⟨w₀, _, hw₀⟩ := exists_le_of_sum_le hAm_ne havg
  set A' := slice w₀
  have hA'_sub : A' ⊆ A := filter_subset _ _
  have hA'_card : (#H'' : ℝ) ≤ (#A : ℝ) ^ m * (#A' : ℝ) := by
    have := (div_le_iff₀' hAm_pos).mp hw₀
    rwa [hAm_card] at this
  let g₀ : G := ∑ i : Fin m, w₀ i
  have hg₀_sub : ({g₀} : Finset G) + A' ⊆ H' := by
    intro x hx
    obtain ⟨g, hg, a, ha, rfl⟩ := mem_add.mp hx
    rw [mem_singleton.mp hg]
    have hmem : mkSnoc w₀ a ∈ H'' := (mem_filter.mp ha).2
    have hsum_eq : (∑ i : Fin r, mkSnoc w₀ a i) = g₀ + a := by
      have he : (∑ i : Fin r, mkSnoc w₀ a i) =
          ∑ j : Fin (m + 1), Fin.snoc (α := fun _ ↦ G) w₀ a j :=
        Equiv.sum_comp e.symm (fun j ↦ Fin.snoc (α := fun _ ↦ G) w₀ a j)
      rw [he, Fin.sum_univ_castSucc]
      simp [g₀]
    exact hsum_eq ▸ hsum_mem _ hmem
  exact ⟨A', hA'_sub, g₀, hA'_card, hg₀_sub⟩

/-- **Dyadic tuple-sumset halving dichotomy**: let `1 ≤ r`, `A : Finset G` (`2 ≤ #A`), and
`S : Finset (Fin (r + r) → G)` with entries in `A` and
`(#A) ^ ((r + r) - δ) ≤ #S` (`δ, τ : ℝ`), assuming `4 ≤ (#A) ^ δ` and
`2 * (Nat.log 2 (#A ^ r) + 1) ≤ (#A) ^ δ`. Let `Z := S.image (∑)`. Then either:
1. *(Sumset compression)*: there exists `S' : Finset (Fin r → G)` with entries in `A`,
   `(#A) ^ (r - 6 * δ) ≤ #S'`, and `#(S'.image (∑)) ≤ (#Z) ^ (1 - τ)`; or
2. *(Small-doubling core)*: there exist `A' ⊆ A`, a nonempty `H' : Finset G` with `#H' ≤ #Z`, and
   `g₀ : G` such that `{g₀} + A' ⊆ H'`,
   `(#A) ^ (1 - 2 * δ) * (#Z) ^ (-(5 / 2) * τ) / 16 ≤ #A'`, and
   `#(H' + H') ≤ 2 ^ 44 * (#Z) ^ (50 * τ) * #H'`. -/
theorem exists_halving_drop_or_core {G : Type*} [AddCommGroup G] [DecidableEq G]
    {r : ℕ} (hr : 1 ≤ r) {A : Finset G} (hA₂ : 2 ≤ #A)
    (S : Finset (Fin (r + r) → G)) (hSA : ∀ x ∈ S, ∀ i : Fin (r + r), x i ∈ A)
    {δ τ : ℝ}
    (hS_card : (#A : ℝ) ^ (((r + r : ℕ) : ℝ) - δ) ≤ (#S : ℝ))
    (hN_four : 4 ≤ (#A : ℝ) ^ δ)
    (hN_log : 2 * ((Nat.log 2 (#A ^ r) + 1 : ℕ) : ℝ) ≤ (#A : ℝ) ^ δ) :
    (∃ S' : Finset (Fin r → G),
      (∀ z ∈ S', ∀ i : Fin r, z i ∈ A) ∧
      (#A : ℝ) ^ ((r : ℝ) - 6 * δ) ≤ (#S' : ℝ) ∧
      (#(S'.image fun z ↦ ∑ i : Fin r, z i) : ℝ) ≤
        (#(S.image fun x ↦ ∑ i : Fin (r + r), x i) : ℝ) ^ (1 - τ)) ∨
    (∃ (A' H' : Finset G) (g₀ : G),
      A' ⊆ A ∧ H'.Nonempty ∧
      (#H' : ℝ) ≤ (#(S.image fun x ↦ ∑ i : Fin (r + r), x i) : ℝ) ∧
      ({g₀} : Finset G) + A' ⊆ H' ∧
      (#A : ℝ) ^ (1 - 2 * δ) *
        (#(S.image fun x ↦ ∑ i : Fin (r + r), x i) : ℝ) ^ (-(5 / 2 : ℝ) * τ) / 16 ≤ (#A' : ℝ) ∧
      (#(H' + H') : ℝ) ≤
        2 ^ 44 * (#(S.image fun x ↦ ∑ i : Fin (r + r), x i) : ℝ) ^ (50 * τ) * (#H' : ℝ)) := by
  let N : ℝ := (#A : ℝ)
  have hN₂ : 2 ≤ N := Nat.ofNat_le_cast.mpr hA₂
  have hN_pos : 0 < N := by linarith
  have hA_ne : A.Nonempty := card_pos.mp (by omega)
  let f : (Fin r → G) → G := fun z ↦ ∑ i : Fin r, z i
  let Z : Finset G := S.image fun x ↦ ∑ i : Fin (r + r), x i
  by_cases hdrop : ∃ S' : Finset (Fin r → G),
      (∀ z ∈ S', ∀ i : Fin r, z i ∈ A) ∧
      N ^ ((r : ℝ) - 6 * δ) ≤ (#S' : ℝ) ∧
      (#(S'.image f) : ℝ) ≤ (#Z : ℝ) ^ (1 - τ)
  · exact Or.inl hdrop
  · right
    push Not at hdrop
    have hS_ne : S.Nonempty := by
      have hpos : (0 : ℝ) < (#S : ℝ) := (Real.rpow_pos_of_pos hN_pos _).trans_le hS_card
      exact card_pos.mp (Nat.cast_pos.mp hpos)
    have hZ_ne : Z.Nonempty := hS_ne.image _
    let Ar : Finset (Fin r → G) := Fintype.piFinset fun _ : Fin r ↦ A
    have hAr_ne : Ar.Nonempty := by
      rcases id hA_ne with ⟨a₀, ha₀⟩
      exact ⟨fun _ ↦ a₀, Fintype.mem_piFinset.mpr fun _ ↦ ha₀⟩
    have hAr_card_nat : #Ar = #A ^ r := by simp [Ar, Fintype.card_piFinset]
    have hAr_card : (#Ar : ℝ) = N ^ (r : ℝ) := by
      rw [hAr_card_nat, Nat.cast_pow, Real.rpow_natCast]
    let R : (Fin r → G) → Finset (Fin r → G) := fun y ↦ Ar.filter fun z ↦ Fin.append y z ∈ S
    have hsum_R : ∑ y ∈ Ar, #(R y) = #S := by
      let lhsOf : (Fin (r + r) → G) → (Fin r → G) := fun x i ↦ x (Fin.castAdd r i)
      let rhsOf : (Fin (r + r) → G) → (Fin r → G) := fun x j ↦ x (Fin.natAdd r j)
      have hfib : ∀ y ∈ Ar, #(R y) = #{x ∈ S | lhsOf x = y} := by
        intro y _
        refine card_nbij' (fun z ↦ Fin.append y z) rhsOf ?_ ?_ ?_ ?_
        · intro z hz
          rw [mem_coe, mem_filter] at hz ⊢
          refine ⟨hz.2, ?_⟩
          funext i
          exact Fin.append_left y z i
        · intro x hx
          rw [mem_coe, mem_filter] at hx ⊢
          refine ⟨Fintype.mem_piFinset.mpr fun j ↦ hSA x hx.1 _, ?_⟩
          rw [← hx.2]
          dsimp only [lhsOf, rhsOf]
          rw [fin_append_left_right]
          exact hx.1
        · intro z _
          funext j
          exact Fin.append_right y z j
        · intro x hx
          rw [mem_coe, mem_filter] at hx
          rw [← hx.2]
          exact fin_append_left_right x
      rw [sum_congr rfl hfib, sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
      intro x hx
      exact Fintype.mem_piFinset.mpr fun i ↦ hSA x hx _
    let Y₀ : Finset (Fin r → G) := Ar.filter fun y ↦ N ^ ((r : ℝ) - δ) / 2 ≤ (#(R y) : ℝ)
    have hY₀_sub : Y₀ ⊆ Ar := filter_subset _ _
    have hY₀_card : N ^ ((r : ℝ) - δ) / 2 ≤ (#Y₀ : ℝ) := by
      have hsplit : (∑ y ∈ Ar, (#(R y) : ℝ)) =
          (∑ y ∈ Y₀, (#(R y) : ℝ)) + ∑ y ∈ Ar \ Y₀, (#(R y) : ℝ) := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hY₀_sub]
      have hlow_sum : N ^ (((r + r : ℕ) : ℝ) - δ) ≤ ∑ y ∈ Ar, (#(R y) : ℝ) := by
        have heq : (∑ y ∈ Ar, (#(R y) : ℝ)) = (#S : ℝ) := by exact_mod_cast hsum_R
        rwa [heq]
      have hup_bad : (∑ y ∈ Ar \ Y₀, (#(R y) : ℝ)) ≤ N ^ (((r + r : ℕ) : ℝ) - δ) / 2 := by
        calc (∑ y ∈ Ar \ Y₀, (#(R y) : ℝ))
            ≤ ∑ _y ∈ Ar \ Y₀, (N ^ ((r : ℝ) - δ) / 2) := by
              refine sum_le_sum fun y hy ↦ ?_
              rw [mem_sdiff, mem_filter, not_and, not_le] at hy
              exact (hy.2 hy.1).le
          _ = (#(Ar \ Y₀) : ℝ) * (N ^ ((r : ℝ) - δ) / 2) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (#Ar : ℝ) * (N ^ ((r : ℝ) - δ) / 2) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset)
                (by positivity)
          _ = N ^ (((r + r : ℕ) : ℝ) - δ) / 2 := by
              rw [hAr_card, mul_div_assoc', ← Real.rpow_add hN_pos]
              congr 2
              push_cast
              ring
      have hup_good : (∑ y ∈ Y₀, (#(R y) : ℝ)) ≤ (#Y₀ : ℝ) * N ^ (r : ℝ) := by
        calc (∑ y ∈ Y₀, (#(R y) : ℝ))
            ≤ ∑ _y ∈ Y₀, (#Ar : ℝ) := by
              refine sum_le_sum fun y _ ↦ ?_
              exact_mod_cast card_le_card (filter_subset _ _)
          _ = (#Y₀ : ℝ) * N ^ (r : ℝ) := by rw [sum_const, nsmul_eq_mul, hAr_card]
      have hmul : N ^ (((r + r : ℕ) : ℝ) - δ) / 2 ≤ (#Y₀ : ℝ) * N ^ (r : ℝ) := by linarith
      have hNr_pos : 0 < N ^ (r : ℝ) := Real.rpow_pos_of_pos hN_pos _
      have hrr : N ^ (((r + r : ℕ) : ℝ) - δ) / 2 =
          (N ^ ((r : ℝ) - δ) / 2) * N ^ (r : ℝ) := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hN_pos]
        congr 2
        push_cast
        ring
      rw [hrr] at hmul
      exact le_of_mul_le_mul_right hmul hNr_pos
    have hY₀_ne : Y₀.Nonempty := by
      have hpos : (0 : ℝ) < (#Y₀ : ℝ) := lt_of_lt_of_le (by positivity) hY₀_card
      exact card_pos.mp (Nat.cast_pos.mp hpos)
    have hex_dyadic : ∀ y : Fin r → G, y ∈ Y₀ →
        ∃ R' ⊆ R y, R'.Nonempty ∧
          N ^ ((r : ℝ) - 2 * δ) ≤ (#R' : ℝ) ∧
          ∀ H' ⊆ R'.image f,
            (#R' : ℝ) * (#H' : ℝ) ≤
              2 * (#(R'.image f) : ℝ) * (#(R'.filter fun z ↦ f z ∈ H') : ℝ) := by
      intro y hy
      have hy_card : N ^ ((r : ℝ) - δ) / 2 ≤ (#(R y) : ℝ) := (mem_filter.mp hy).2
      have hRy_ne : (R y).Nonempty := by
        have hpos : (0 : ℝ) < (#(R y) : ℝ) := lt_of_lt_of_le (by positivity) hy_card
        exact card_pos.mp (Nat.cast_pos.mp hpos)
      have hRy_le : #(R y) ≤ #A ^ r :=
        hAr_card_nat ▸ card_le_card (filter_subset _ _)
      obtain ⟨R', hR'sub, hR'ne, hR'log, hR'unif⟩ :=
        exists_dyadic_fiber_subset hRy_ne hRy_le f
      refine ⟨R', hR'sub, hR'ne, ?_, hR'unif⟩
      have h1 : N ^ ((r : ℝ) - δ) ≤ 2 * ((Nat.log 2 (#A ^ r) + 1 : ℕ) : ℝ) * (#R' : ℝ) := by
        linarith
      have h2 : N ^ ((r : ℝ) - δ) ≤ N ^ δ * (#R' : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_right hN_log (Nat.cast_nonneg _))
      have hsplit_exp : N ^ ((r : ℝ) - δ) = N ^ δ * N ^ ((r : ℝ) - 2 * δ) := by
        rw [← Real.rpow_add hN_pos]
        congr 1
        ring
      rw [hsplit_exp] at h2
      exact le_of_mul_le_mul_left h2 (Real.rpow_pos_of_pos hN_pos _)
    classical
    let F : (Fin r → G) → Finset (Fin r → G) :=
      fun y ↦ if hy : y ∈ Y₀ then (hex_dyadic y hy).choose else ∅
    have hF_spec : ∀ y (hy : y ∈ Y₀),
        F y ⊆ R y ∧ (F y).Nonempty ∧
          N ^ ((r : ℝ) - 2 * δ) ≤ (#(F y) : ℝ) ∧
          ∀ H' ⊆ (F y).image f,
            (#(F y) : ℝ) * (#H' : ℝ) ≤
              2 * (#((F y).image f) : ℝ) * (#((F y).filter fun z ↦ f z ∈ H') : ℝ) := by
      intro y hy
      simpa only [F, hy, ↓reduceDIte] using (hex_dyadic y hy).choose_spec
    have hF_Ar : ∀ y ∈ Y₀, F y ⊆ Ar :=
      fun y hy ↦ (hF_spec y hy).1.trans (filter_subset _ _)
    have hF_card : ∀ y ∈ Y₀, N ^ ((r : ℝ) - 2 * δ) ≤ (#(F y) : ℝ) :=
      fun y hy ↦ (hF_spec y hy).2.2.1
    obtain ⟨y₀, hy₀, Y₁, hY₁_sub, hY₁_card_raw, hY₁_inter⟩ :=
      exists_popular_inter_subset_of_card_ge hY₀_ne hAr_ne F hF_Ar (by positivity) hF_card
    have hL_sq_div : (N ^ ((r : ℝ) - 2 * δ)) ^ 2 / (2 * (#Ar : ℝ)) =
        N ^ ((r : ℝ) - 4 * δ) / 2 := by
      rw [hAr_card, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le, Nat.cast_ofNat]
      have hdiv : N ^ (((r : ℝ) - 2 * δ) * 2) / N ^ (r : ℝ) = N ^ ((r : ℝ) - 4 * δ) := by
        rw [← Real.rpow_sub hN_pos]
        congr 1
        ring
      rw [← div_div, div_right_comm, hdiv]
    have hL_sq_div2 : (N ^ ((r : ℝ) - 2 * δ)) ^ 2 / (2 * (#Ar : ℝ) ^ 2) =
        N ^ (-4 * δ) / 2 := by
      rw [hAr_card, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_natCast (N ^ (r : ℝ)) 2, ← Real.rpow_mul hN_pos.le, Nat.cast_ofNat]
      have hdiv : N ^ (((r : ℝ) - 2 * δ) * 2) / N ^ ((r : ℝ) * 2) = N ^ (-4 * δ) := by
        rw [← Real.rpow_sub hN_pos]
        congr 1
        ring
      rw [← div_div, div_right_comm, hdiv]
    have hY₁_card : N ^ ((r : ℝ) - 6 * δ) ≤ (#Y₁ : ℝ) := by
      have h1 : (N ^ ((r : ℝ) - δ) / 2) * (N ^ (-4 * δ) / 2) ≤ (#Y₁ : ℝ) := by
        calc (N ^ ((r : ℝ) - δ) / 2) * (N ^ (-4 * δ) / 2)
            ≤ (#Y₀ : ℝ) * (N ^ (-4 * δ) / 2) :=
              mul_le_mul_of_nonneg_right hY₀_card (by positivity)
          _ = (#Y₀ : ℝ) * (N ^ ((r : ℝ) - 2 * δ)) ^ 2 / (2 * (#Ar : ℝ) ^ 2) := by
              rw [mul_div_assoc, hL_sq_div2]
          _ ≤ (#Y₁ : ℝ) := hY₁_card_raw
      have h4 : N ^ ((r : ℝ) - 5 * δ) = N ^ δ * N ^ ((r : ℝ) - 6 * δ) := by
        rw [← Real.rpow_add hN_pos]
        congr 1
        ring
      have h5 : (N ^ ((r : ℝ) - δ) / 2) * (N ^ (-4 * δ) / 2) = N ^ ((r : ℝ) - 5 * δ) / 4 := by
        rw [div_mul_div_comm, ← Real.rpow_add hN_pos]
        congr 2 <;> ring
      rw [h5, h4] at h1
      have h6 : 4 * N ^ ((r : ℝ) - 6 * δ) ≤ N ^ δ * N ^ ((r : ℝ) - 6 * δ) :=
        mul_le_mul_of_nonneg_right hN_four (by positivity)
      linarith
    have hinter_card : ∀ y ∈ Y₁, N ^ ((r : ℝ) - 6 * δ) ≤ (#(F y ∩ F y₀) : ℝ) := by
      intro y hy
      have h1 : N ^ ((r : ℝ) - 4 * δ) / 2 ≤ (#(F y ∩ F y₀) : ℝ) := by
        rw [← hL_sq_div]
        exact hY₁_inter y hy
      have h2 : 2 ≤ N ^ (2 * δ) := by
        have hposδ : 0 ≤ N ^ δ := by positivity
        have hsq : (4 : ℝ) ≤ (N ^ δ) ^ 2 := by nlinarith
        have heq : (N ^ δ) ^ 2 = N ^ (2 * δ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
          congr 1
          ring
        linarith
      have h3 : N ^ ((r : ℝ) - 4 * δ) = N ^ (2 * δ) * N ^ ((r : ℝ) - 6 * δ) := by
        rw [← Real.rpow_add hN_pos]
        congr 1
        ring
      have h4 : 2 * N ^ ((r : ℝ) - 6 * δ) ≤ N ^ (2 * δ) * N ^ ((r : ℝ) - 6 * δ) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      rw [h3] at h1
      linarith
    have hY₁_A : ∀ y ∈ Y₁, ∀ i : Fin r, y i ∈ A :=
      fun y hy i ↦ Fintype.mem_piFinset.mp (hY₀_sub (hY₁_sub hy)) i
    have hY₁_ne : Y₁.Nonempty := by
      have hpos : (0 : ℝ) < (#Y₁ : ℝ) :=
        (Real.rpow_pos_of_pos hN_pos _).trans_le hY₁_card
      exact card_pos.mp (Nat.cast_pos.mp hpos)
    let U : Finset G := Y₁.image f
    let V : Finset G := (F y₀).image f
    have hU_ne : U.Nonempty := hY₁_ne.image f
    have hV_ne : V.Nonempty := (hF_spec y₀ hy₀).2.1.image f
    have hU_card : (#Z : ℝ) ^ (1 - τ) ≤ (#U : ℝ) := (hdrop Y₁ hY₁_A hY₁_card).le
    have hVZ_sub : ({f y₀} : Finset G) + V ⊆ Z := by
      intro g hg
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hg
      rw [mem_singleton.mp hu]
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
      have hzS : Fin.append y₀ z ∈ S := (mem_filter.mp ((hF_spec y₀ hy₀).1 hz)).2
      exact mem_image.mpr ⟨Fin.append y₀ z, hzS, sum_fin_append y₀ z⟩
    have hVZ : #V ≤ #Z := by
      simpa only [card_singleton_add] using card_le_card hVZ_sub
    have hI_all : ∀ u ∈ U, ∃ I ⊆ V, {u} + I ⊆ Z ∧ (#Z : ℝ) ^ (1 - τ) ≤ (#I : ℝ) := by
      intro u hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
      let J := F y ∩ F y₀
      have hJ_A : ∀ z ∈ J, ∀ i : Fin r, z i ∈ A :=
        fun z hz i ↦ Fintype.mem_piFinset.mp (hF_Ar y₀ hy₀ (mem_inter.mp hz).2) i
      have hJ_card : N ^ ((r : ℝ) - 6 * δ) ≤ (#J : ℝ) := hinter_card y hy
      refine ⟨J.image f, image_subset_image inter_subset_right, ?_, (hdrop J hJ_A hJ_card).le⟩
      intro g hg
      obtain ⟨u', hu', v, hv, rfl⟩ := mem_add.mp hg
      rw [mem_singleton.mp hu']
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
      have hy₀_mem : y ∈ Y₀ := hY₁_sub hy
      have hzS : Fin.append y z ∈ S :=
        (mem_filter.mp ((hF_spec y hy₀_mem).1 (mem_inter.mp hz).1)).2
      exact mem_image.mpr ⟨Fin.append y z, hzS, sum_fin_append y z⟩
    obtain ⟨H', hH'V, hH'_ne, hH'_card, hH'_doub⟩ :=
      exists_small_doubling_of_dense_add_subset hU_ne hV_ne hZ_ne hVZ hU_card hI_all
    have hH'Z : (#H' : ℝ) ≤ (#Z : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hH'V).trans hVZ)
    let H'' : Finset (Fin r → G) := (F y₀).filter fun z ↦ f z ∈ H'
    have hH''_unif := (hF_spec y₀ hy₀).2.2.2 H' hH'V
    have hV_pos : (0 : ℝ) < (#V : ℝ) := Nat.cast_pos.mpr hV_ne.card_pos
    have hH''_low : N ^ ((r : ℝ) - 2 * δ) * (#Z : ℝ) ^ (-(5 / 2 : ℝ) * τ) / 16 ≤ (#H'' : ℝ) := by
      have h1 : N ^ ((r : ℝ) - 2 * δ) * ((#Z : ℝ) ^ (-(5 / 2 : ℝ) * τ) / 8 * (#V : ℝ)) ≤
          (#(F y₀) : ℝ) * (#H' : ℝ) :=
        mul_le_mul (hF_spec y₀ hy₀).2.2.1 hH'_card (by positivity) (Nat.cast_nonneg _)
      have h2 : (#V : ℝ) * (N ^ ((r : ℝ) - 2 * δ) * (#Z : ℝ) ^ (-(5 / 2 : ℝ) * τ) / 16) ≤
          (#V : ℝ) * (#H'' : ℝ) := by
        change (#(F y₀) : ℝ) * (#H' : ℝ) ≤ 2 * (#V : ℝ) * (#H'' : ℝ) at hH''_unif
        linarith
      exact le_of_mul_le_mul_left h2 hV_pos
    have hH''_A : ∀ z ∈ H'', ∀ i : Fin r, z i ∈ A :=
      fun z hz i ↦ Fintype.mem_piFinset.mp (hF_Ar y₀ hy₀ (mem_filter.mp hz).1) i
    have hH''_sum : ∀ z ∈ H'', (∑ i : Fin r, z i) ∈ H' :=
      fun z hz ↦ (mem_filter.mp hz).2
    obtain ⟨A', hA'A, g₀, hA'_slice, hg₀_sub⟩ :=
      exists_coord_slice_of_nonempty hr hA_ne H'' hH''_A hH''_sum
    have hA'_low : N ^ (1 - 2 * δ) * (#Z : ℝ) ^ (-(5 / 2 : ℝ) * τ) / 16 ≤ (#A' : ℝ) := by
      have hpow_pos : 0 < N ^ (r - 1) := pow_pos hN_pos (r - 1)
      have hexp : N ^ ((r : ℝ) - 2 * δ) = N ^ (r - 1) * N ^ (1 - 2 * δ) := by
        rw [← Real.rpow_natCast N (r - 1), ← Real.rpow_add hN_pos]
        congr 1
        rw [Nat.cast_sub hr, Nat.cast_one]
        ring
      have hmul : N ^ (r - 1) * (N ^ (1 - 2 * δ) * (#Z : ℝ) ^ (-(5 / 2 : ℝ) * τ) / 16) ≤
          N ^ (r - 1) * (#A' : ℝ) := by
        calc N ^ (r - 1) * (N ^ (1 - 2 * δ) * (#Z : ℝ) ^ (-(5 / 2 : ℝ) * τ) / 16)
            = N ^ ((r : ℝ) - 2 * δ) * (#Z : ℝ) ^ (-(5 / 2 : ℝ) * τ) / 16 := by
              rw [hexp]
              ring
          _ ≤ (#H'' : ℝ) := hH''_low
          _ ≤ N ^ (r - 1) * (#A' : ℝ) := hA'_slice
      exact le_of_mul_le_mul_left hmul hpow_pos
    exact ⟨A', H', g₀, hA'A, hH'_ne, hH'Z, hg₀_sub, hA'_low, hH'_doub⟩

end HalvingDichotomy

end Finset
