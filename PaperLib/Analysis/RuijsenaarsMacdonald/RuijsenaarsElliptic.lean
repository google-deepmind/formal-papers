/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RuijsenaarsMacdonald.RuijsenaarsSum

import Mathlib.Analysis.Complex.Liouville

/-!
# Elliptic Ruijsenaars Commutativity Identity

This module proves the scalar Ruijsenaars commutativity identity for the classical odd Jacobi
theta function `UpperHalfPlane.jacobiOddTheta`
(`RuijsenaarsMacdonald.ruijsenaarsCommSum_eq_neg_jacobiOddTheta`).
On the open dense locus of generic tuples (`RuijsenaarsMacdonald.GoodTuple`), strong induction on
`m` reduces
the difference between the `(\kappa, \delta)` and `(-\kappa, -\delta)` sums to a doubly periodic
entire function in the first variable via `RuijsenaarsMacdonald.exists_entire_periodic_commDiff`,
which is
constant by compactness of the period torus and Liouville's theorem; coordinatewise perturbation
through `GoodX`-safe values bridges to the arithmetic progression $x_k = k \kappa$, where only a
single interval term survives on each side and the two terms match via index reversal.

## Main declarations

* `RuijsenaarsMacdonald.ruijsenaarsCommSum_eq_neg_jacobiOddTheta`: invariance of
  `RuijsenaarsMacdonald.ruijsenaarsCommSum τ.jacobiOddTheta p x κ δ` under `(κ, δ) ↦ (-κ, -δ)`.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Real UpperHalfPlane

namespace RuijsenaarsMacdonald

/-! ### Elliptic Case (`UpperHalfPlane.jacobiOddTheta`) -/

section Elliptic

private lemma exists_goodX_avoiding {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) (hf_neg : ∀ w, f (-w) = -f w)
    (δ : ℂ) (S : Finset ℂ) (n : ℕ) :
    ∃ z : Fin n → ℂ, GoodX n f z δ ∧
      ∀ i : Fin n, ∀ s ∈ S,
        f (z i - s) ≠ 0 ∧ f (z i - s + δ) ≠ 0 ∧ f (z i - s - δ) ≠ 0 ∧
          f (z i - s + 2 * δ) ≠ 0 ∧ f (z i - s - 2 * δ) ≠ 0 := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, (goodX_iff 0 f Fin.elim0 δ).mpr fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨z', hz'_good, hz'_avoid⟩ := ih
    let S' : Finset ℂ := S ∪ Finset.univ.image z'
    let coeffs : Finset ℤ := {0, 1, -1, 2, -2}
    have hU := isOpen_dense_biInter (S' ×ˢ coeffs)
      (fun sc : ℂ × ℤ ↦ {u : ℂ | f (u - sc.1 + (sc.2 : ℂ) * δ) ≠ 0}) fun sc _ ↦
        isOpen_dense_ne_zero_affine hf_diff hf_ne
          (L := fun u : ℂ ↦ u - sc.1 + (sc.2 : ℂ) * δ)
          ((continuous_id.sub continuous_const).add continuous_const) 1 fun p t ↦ by
            simp only [smul_eq_mul, mul_one]; ring
    obtain ⟨u, hu⟩ := hU.2.nonempty
    simp only [Set.mem_iInter, Finset.mem_product, Set.mem_ofPred_eq, coeffs, Finset.mem_insert,
      Finset.mem_singleton] at hu
    have hu_avoid : ∀ s ∈ S', f (u - s) ≠ 0 ∧ f (u - s + δ) ≠ 0 ∧ f (u - s - δ) ≠ 0 ∧
        f (u - s + 2 * δ) ≠ 0 ∧ f (u - s - 2 * δ) ≠ 0 := fun s hs ↦ by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa using hu (s, 0) ⟨hs, by simp⟩
      · simpa using hu (s, 1) ⟨hs, by simp⟩
      · simpa [sub_eq_add_neg] using hu (s, -1) ⟨hs, by simp⟩
      · simpa using hu (s, 2) ⟨hs, by simp⟩
      · simpa [sub_eq_add_neg] using hu (s, -2) ⟨hs, by simp⟩
    refine ⟨Fin.cons u z', (goodX_iff (n + 1) f (Fin.cons u z') δ).mpr fun i j hij ↦ ?_,
      fun i s hs ↦ ?_⟩
    · refine Fin.cases (fun j hij ↦ ?_) (fun i' j hij ↦ ?_) i j hij
      · refine Fin.cases (fun hij ↦ False.elim (hij rfl)) (fun j' _ ↦ ?_) j hij
        simpa using hu_avoid (z' j') (Finset.mem_union_right S (Finset.mem_image_of_mem _
          (Finset.mem_univ j')))
      · refine Fin.cases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j hij
        · have hz := hu_avoid (z' i') (Finset.mem_union_right S (Finset.mem_image_of_mem _
            (Finset.mem_univ i')))
          simp only [Fin.cons_succ, Fin.cons_zero]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [show z' i' - u = -(u - z' i') by ring, hf_neg]; exact neg_ne_zero.mpr hz.1
          · rw [show z' i' - u + δ = -(u - z' i' - δ) by ring, hf_neg]
            exact neg_ne_zero.mpr hz.2.2.1
          · rw [show z' i' - u - δ = -(u - z' i' + δ) by ring, hf_neg]
            exact neg_ne_zero.mpr hz.2.1
          · rw [show z' i' - u + 2 * δ = -(u - z' i' - 2 * δ) by ring, hf_neg]
            exact neg_ne_zero.mpr hz.2.2.2.2
          · rw [show z' i' - u - 2 * δ = -(u - z' i' + 2 * δ) by ring, hf_neg]
            exact neg_ne_zero.mpr hz.2.2.2.1
        · exact (goodX_iff n f z' δ).mp hz'_good i' j' fun h ↦ hij (congrArg Fin.succ h)
    · refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simpa using hu_avoid s (Finset.mem_union_left _ hs)
      · exact hz'_avoid i' s hs

private lemma jacobiOddTheta_commSum_eq_arith_prog (τ : ℍ) {m p : ℕ} (hp0 : 0 < p) (hpm : p < m)
    (κ δ : ℂ) :
    let x : Fin m → ℂ := fun k ↦ (k.val : ℂ) * κ
    ruijsenaarsCommSum τ.jacobiOddTheta p x κ δ =
      ruijsenaarsCommSum τ.jacobiOddTheta p x (-κ) (-δ) := by
  intro x
  let I₀ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ m - p ≤ i.val)
  let I₁ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.val < p)
  have hI₀_card : I₀.card = p := by
    have h : I₀ = Finset.univ.image (fun k : Fin p ↦ (⟨m - p + k.val, by omega⟩ : Fin m)) := by
      ext i
      simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hi ↦ ⟨⟨i.val - (m - p), by omega⟩, Fin.ext (by simp; omega)⟩,
        by rintro ⟨k, rfl⟩; simp⟩
    rw [h, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (by
      have := congrArg Fin.val hab; simp at this; omega)), Finset.card_univ, Fintype.card_fin]
  have hI₁_card : I₁.card = p := by
    have h : I₁ = Finset.univ.image (fun k : Fin p ↦ (⟨k.val, by omega⟩ : Fin m)) := by
      ext i
      simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, by rintro ⟨k, rfl⟩; exact k.isLt⟩
    rw [h, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (by
      simpa using congrArg Fin.val hab)), Finset.card_univ, Fintype.card_fin]
  have hI₀_mem : I₀ ∈ (Finset.univ : Finset (Fin m)).powersetCard p :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀_card⟩
  have hI₁_mem : I₁ ∈ (Finset.univ : Finset (Fin m)).powersetCard p :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₁_card⟩
  have hvanish_lhs : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard p, I ≠ I₀ →
      (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, commRatio τ.jacobiOddTheta (x i - x j) κ δ) = 0 := by
    intro I hI hne
    have hI_card : I.card = p := (Finset.mem_powersetCard.mp hI).2
    have hI_ne : I.Nonempty := Finset.card_pos.mp (hI_card ▸ hp0)
    have hex : ∃ i ∈ I, ∃ j ∈ Finset.univ \ I, j.val = i.val + 1 := by
      by_contra hcon
      simp only [not_exists, not_and, Finset.mem_sdiff, Finset.mem_univ, true_and] at hcon
      let a := I.min' hI_ne
      have hge : ∀ d : ℕ, ∀ k : Fin m, k.val = a.val + d → k ∈ I := by
        intro d
        induction d with
        | zero => intro k hk; rw [show k = a by exact Fin.ext hk]; exact I.min'_mem hI_ne
        | succ d ih =>
          intro k hk
          have hk0 : a.val + d < m := by omega
          by_contra hkI
          exact hcon ⟨a.val + d, hk0⟩ (ih _ rfl) k hkI hk
      have hsub : Finset.univ.filter (fun k : Fin m ↦ a.val ≤ k.val) ⊆ I := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hge (k.val - a.val) k (by omega)
      have hsup : I ⊆ Finset.univ.filter (fun k : Fin m ↦ a.val ≤ k.val) := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact I.min'_le k hk
      have hIa : I = Finset.univ.filter (fun k : Fin m ↦ a.val ≤ k.val) :=
        Finset.Subset.antisymm hsup hsub
      have hcard_a : (Finset.univ.filter (fun k : Fin m ↦ a.val ≤ k.val)).card = m - a.val := by
        have him : Finset.univ.filter (fun k : Fin m ↦ a.val ≤ k.val) =
            Finset.univ.image (fun k : Fin (m - a.val) ↦ (⟨a.val + k.val, by omega⟩ : Fin m)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hk ↦ ⟨⟨k.val - a.val, by omega⟩, Fin.ext (by simp; omega)⟩,
            by rintro ⟨r, rfl⟩; simp⟩
        rw [him, Finset.card_image_of_injective _ (fun u v huv ↦ Fin.ext (by
          have := congrArg Fin.val huv; simp at this; omega)), Finset.card_univ, Fintype.card_fin]
      have ha_eq : a.val = m - p := by rw [← hIa, hI_card] at hcard_a; omega
      exact hne (by rw [hIa]; ext k; simp [I₀, ha_eq])
    obtain ⟨i, hi, j, hj, hij⟩ := hex
    refine Finset.prod_eq_zero hi (Finset.prod_eq_zero hj ?_)
    have harg : x i - x j + κ = 0 := by simp [x, hij]; ring
    rw [commRatio_def, harg, UpperHalfPlane.jacobiOddTheta_zero, zero_mul, zero_div]
  have hvanish_rhs : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard p, I ≠ I₁ →
      (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, commRatio τ.jacobiOddTheta (x i - x j) (-κ) (-δ)) = 0 := by
    intro I hI hne
    have hI_card : I.card = p := (Finset.mem_powersetCard.mp hI).2
    have hI_ne : I.Nonempty := Finset.card_pos.mp (hI_card ▸ hp0)
    have hex : ∃ i ∈ I, ∃ j ∈ Finset.univ \ I, i.val = j.val + 1 := by
      by_contra hcon
      simp only [not_exists, not_and, Finset.mem_sdiff, Finset.mem_univ, true_and] at hcon
      let b := I.max' hI_ne
      have hle : ∀ d : ℕ, ∀ k : Fin m, k.val + d = b.val → k ∈ I := by
        intro d
        induction d with
        | zero => intro k hk; rw [show k = b by exact Fin.ext (by omega)]; exact I.max'_mem hI_ne
        | succ d ih =>
          intro k hk
          have hk0 : k.val + 1 < m := by omega
          by_contra hkI
          exact hcon ⟨k.val + 1, hk0⟩ (ih _ (by simp; omega)) k hkI rfl
      have hsub : Finset.univ.filter (fun k : Fin m ↦ k.val ≤ b.val) ⊆ I := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hle (b.val - k.val) k (by omega)
      have hsup : I ⊆ Finset.univ.filter (fun k : Fin m ↦ k.val ≤ b.val) := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact I.le_max' k hk
      have hIb : I = Finset.univ.filter (fun k : Fin m ↦ k.val ≤ b.val) :=
        Finset.Subset.antisymm hsup hsub
      have hcard_b : (Finset.univ.filter (fun k : Fin m ↦ k.val ≤ b.val)).card = b.val + 1 := by
        have him : Finset.univ.filter (fun k : Fin m ↦ k.val ≤ b.val) =
            Finset.univ.image (fun k : Fin (b.val + 1) ↦ (⟨k.val, by omega⟩ : Fin m)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hk ↦ ⟨⟨k.val, by omega⟩, Fin.ext rfl⟩, by rintro ⟨r, rfl⟩; simp; omega⟩
        rw [him, Finset.card_image_of_injective _ (fun u v huv ↦ Fin.ext (by
          simpa using congrArg Fin.val huv)), Finset.card_univ, Fintype.card_fin]
      have hb_eq : b.val = p - 1 := by rw [← hIb, hI_card] at hcard_b; omega
      exact hne (by
        rw [hIb]; ext k
        simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, hb_eq]
        exact Nat.le_sub_one_iff_lt hp0)
    obtain ⟨i, hi, j, hj, hij⟩ := hex
    refine Finset.prod_eq_zero hi (Finset.prod_eq_zero hj ?_)
    have harg : x i - x j + (-κ) = 0 := by simp [x, hij]; ring
    rw [commRatio_def, harg, UpperHalfPlane.jacobiOddTheta_zero, zero_mul, zero_div]
  rw [ruijsenaarsCommSum_eq_sum_commRatio, ruijsenaarsCommSum_eq_sum_commRatio,
    Finset.sum_eq_single I₀ (fun I hI hne ↦ hvanish_lhs I hI hne) (fun h ↦ absurd hI₀_mem h),
    Finset.sum_eq_single I₁ (fun I hI hne ↦ hvanish_rhs I hI hne) (fun h ↦ absurd hI₁_mem h)]
  refine Finset.prod_bij (fun i _ ↦ Fin.rev i) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_ ?_
  · intro i hi; simp only [I₀, I₁, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_rev] at hi ⊢; omega
  · intro i' hi'; refine ⟨Fin.rev i', ?_, Fin.rev_rev i'⟩
    simp only [I₀, I₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi' ⊢; omega
  · intro i hi
    refine Finset.prod_bij (fun j _ ↦ Fin.rev j) ?_ (fun _ _ _ _ h ↦ Fin.rev_injective h) ?_ ?_
    · intro j hj; simp only [I₀, I₁, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.val_rev] at hj ⊢; omega
    · intro j' hj'; refine ⟨Fin.rev j', ?_, Fin.rev_rev j'⟩
      simp only [I₀, I₁, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_rev] at hj' ⊢; omega
    · intro j _
      have heq : x (Fin.rev i) - x (Fin.rev j) = -(x i - x j) := by
        simp only [x, Fin.val_rev]
        rw [Nat.cast_sub (by omega : i.val + 1 ≤ m), Nat.cast_sub (by omega : j.val + 1 ≤ m)]
        push_cast; ring
      rw [heq, commRatio_neg (UpperHalfPlane.jacobiOddTheta_neg τ), neg_neg, neg_neg]

private lemma jacobiOddTheta_commRatio_periodic (τ : ℍ) (w : ℂ)
    (hw : w ∈ τ.periodPair.lattice.toAddSubgroup) (z κ δ : ℂ) :
    commRatio τ.jacobiOddTheta (z + w) κ δ = commRatio τ.jacobiOddTheta z κ δ := by
  obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.mp hw
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
  rw [commRatio_def, commRatio_def, add_sub_assoc]
  have hsh (c : ℂ) :
      τ.jacobiOddTheta (z + (a * (τ : ℂ) + b) + c) =
        ((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * (a : ℂ) * (z + c))) * τ.jacobiOddTheta (z + c) := by
    rw [show z + (a * (τ : ℂ) + b) + c = (z + c) + (a : ℂ) * (τ : ℂ) + (b : ℂ) by ring]
    exact UpperHalfPlane.jacobiOddTheta_add_int_mul_tau_add_int τ (z + c) a b
  have hsh0 : τ.jacobiOddTheta (z + (a * (τ : ℂ) + b)) =
      ((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
        2 * π * Complex.I * (a : ℂ) * (z + 0))) * τ.jacobiOddTheta z := by
    simpa only [add_zero] using hsh 0
  rw [hsh κ, hsh (δ - κ), hsh0, hsh δ]
  have hexp :
      ((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * (a : ℂ) * (z + κ))) *
        ((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * (a : ℂ) * (z + (δ - κ)))) =
        ((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * (a : ℂ) * (z + 0))) *
        ((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * (a : ℂ) * (z + δ))) := by
    have he :
        Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
            2 * π * Complex.I * (a : ℂ) * (z + κ)) *
          Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
            2 * π * Complex.I * (a : ℂ) * (z + (δ - κ))) =
          Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
              2 * π * Complex.I * (a : ℂ) * (z + 0)) *
            Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
              2 * π * Complex.I * (a : ℂ) * (z + δ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination ((-1 : ℂ) ^ (a + b)) ^ 2 * he
  have hne :
      ((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * (a : ℂ) * (z + 0))) *
        ((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * (a : ℂ) * (z + δ))) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _))
      (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _))
  have hnum :
      ((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * (a : ℂ) * (z + κ))) * τ.jacobiOddTheta (z + κ) *
        (((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * (a : ℂ) * (z + (δ - κ)))) * τ.jacobiOddTheta (z + (δ - κ))) =
        (((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
            2 * π * Complex.I * (a : ℂ) * (z + 0))) *
          ((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
            2 * π * Complex.I * (a : ℂ) * (z + δ)))) *
          (τ.jacobiOddTheta (z + κ) * τ.jacobiOddTheta (z + δ - κ)) := by
    rw [← hexp, add_sub_assoc]; ring
  have hden :
      ((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * (a : ℂ) * (z + 0))) * τ.jacobiOddTheta z *
        (((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
          2 * π * Complex.I * (a : ℂ) * (z + δ))) * τ.jacobiOddTheta (z + δ)) =
        (((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
            2 * π * Complex.I * (a : ℂ) * (z + 0))) *
          ((-1 : ℂ) ^ (a + b) * Complex.exp (-π * Complex.I * (a : ℂ) ^ 2 * (τ : ℂ) -
            2 * π * Complex.I * (a : ℂ) * (z + δ)))) *
          (τ.jacobiOddTheta z * τ.jacobiOddTheta (z + δ)) := by
    ring
  rw [add_sub_assoc, hnum, hden, mul_div_mul_left _ _ hne, add_sub_assoc]

private lemma jacobiOddTheta_commSum_eq_of_good (τ : ℍ) {m₀ : ℕ} {κ δ : ℂ}
    (hkd : GoodKD τ.jacobiOddTheta m₀ κ δ) :
    ∀ m ≤ m₀, ∀ p : ℕ, ∀ x : Fin m → ℂ, GoodX m τ.jacobiOddTheta x δ →
      ruijsenaarsCommSum τ.jacobiOddTheta p x κ δ =
        ruijsenaarsCommSum τ.jacobiOddTheta p x (-κ) (-δ) := by
  have hkd' := (goodKD_iff τ.jacobiOddTheta m₀ κ δ).mp hkd
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p x hx
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    rcases le_or_gt m p with hmp | hpm
    · rcases eq_or_lt_of_le hmp with rfl | hlt
      · rw [ruijsenaarsCommSum_card, ruijsenaarsCommSum_card]
      · rw [ruijsenaarsCommSum_gt _ hlt, ruijsenaarsCommSum_gt _ hlt]
    rcases m with _ | _ | n
    · omega
    · omega
    have hstep0 : ∀ (u v : Fin (n + 2) → ℂ),
        GoodX (n + 2) τ.jacobiOddTheta u δ → GoodX (n + 2) τ.jacobiOddTheta v δ →
        (∀ j : Fin (n + 2), j ≠ 0 → u j = v j) →
        ruijsenaarsCommSum τ.jacobiOddTheta p u κ δ -
            ruijsenaarsCommSum τ.jacobiOddTheta p u (-κ) (-δ) =
          ruijsenaarsCommSum τ.jacobiOddTheta p v κ δ -
            ruijsenaarsCommSum τ.jacobiOddTheta p v (-κ) (-δ) := by
      intro u v hu hv huv
      obtain ⟨H, hH_diff, hH_per, hHG⟩ := exists_entire_periodic_commDiff (Nat.pos_of_ne_zero hp0)
        τ.periodPair.lattice.toAddSubgroup (UpperHalfPlane.differentiable_jacobiOddTheta τ)
        (UpperHalfPlane.jacobiOddTheta_zero τ) (UpperHalfPlane.deriv_jacobiOddTheta_zero_ne_zero τ)
        (UpperHalfPlane.jacobiOddTheta_neg τ) (UpperHalfPlane.jacobiOddTheta_eq_zero_iff τ)
        (jacobiOddTheta_commRatio_periodic τ) u κ δ hu hkd'.1 hkd'.2.1
        fun j hj0 ↦ ih n (by omega) (by omega) (p - 1) (u ∘ embedPair j hj0)
          (goodX_comp_injective hu (embedPair_injective hj0))
      have hconst : H (u 0) = H (v 0) :=
        hH_diff.apply_eq_apply_of_bounded
          (IsZLattice.isCompact_range_of_periodic τ.periodPair.lattice H hH_diff.continuous
            fun z w hw ↦ hH_per w hw z).isBounded (u 0) (v 0)
      have hu' := (goodX_iff (n + 2) τ.jacobiOddTheta u δ).mp hu
      have hv' := (goodX_iff (n + 2) τ.jacobiOddTheta v δ).mp hv
      have hu0 : H (u 0) = ruijsenaarsCommSum τ.jacobiOddTheta p u κ δ -
          ruijsenaarsCommSum τ.jacobiOddTheta p u (-κ) (-δ) := by
        rw [hHG (u 0) fun j hj0 ↦ ⟨(hu' 0 j hj0.symm).1, (hu' 0 j hj0.symm).2.1,
          (hu' 0 j hj0.symm).2.2.1⟩]
        dsimp only; rw [Function.update_eq_self]
      have hv0 : H (v 0) = ruijsenaarsCommSum τ.jacobiOddTheta p v κ δ -
          ruijsenaarsCommSum τ.jacobiOddTheta p v (-κ) (-δ) := by
        have hup : Function.update u 0 (v 0) = v := by
          ext j; by_cases hj : j = 0 <;> simp [hj, huv]
        rw [hHG (v 0) fun j hj0 ↦ by
            have := hv' 0 j hj0.symm
            rw [huv j hj0]
            exact ⟨this.1, this.2.1, this.2.2.1⟩]
        dsimp only; rw [hup]
      rw [← hu0, ← hv0, hconst]
    have hstep_coord : ∀ (k : Fin (n + 2)) (u v : Fin (n + 2) → ℂ),
        GoodX (n + 2) τ.jacobiOddTheta u δ → GoodX (n + 2) τ.jacobiOddTheta v δ →
        (∀ j : Fin (n + 2), j ≠ k → u j = v j) →
        ruijsenaarsCommSum τ.jacobiOddTheta p u κ δ -
            ruijsenaarsCommSum τ.jacobiOddTheta p u (-κ) (-δ) =
          ruijsenaarsCommSum τ.jacobiOddTheta p v κ δ -
            ruijsenaarsCommSum τ.jacobiOddTheta p v (-κ) (-δ) := by
      intro k u v hu hv huv
      let σ := Equiv.swap (0 : Fin (n + 2)) k
      have h1 := hstep0 (u ∘ σ) (v ∘ σ)
        (goodX_comp_injective hu σ.injective) (goodX_comp_injective hv σ.injective)
        fun j hj0 ↦ huv (σ j) (fun h ↦ hj0 (σ.injective (by simpa [σ] using h)))
      simpa [ruijsenaarsCommSum_comp_equiv σ] using h1
    let xStar : Fin (n + 2) → ℂ := fun k ↦ (k.val : ℂ) * κ
    have hxStar_good : GoodX (n + 2) τ.jacobiOddTheta xStar δ :=
      (goodX_iff (n + 2) τ.jacobiOddTheta xStar δ).mpr fun i j hij ↦ by
        have hk1 : -((m₀ : ℤ)) ≤ (i.val : ℤ) - (j.val : ℤ) := by omega
        have hk2 : (i.val : ℤ) - (j.val : ℤ) ≤ m₀ := by omega
        have hne0 : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := by
          intro h; apply hij; exact Fin.ext (by omega)
        have hkm := hkd'.2.2 ((i.val : ℤ) - (j.val : ℤ)) hk1 hk2
        have hd : xStar i - xStar j = (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * κ := by
          simp only [xStar, Int.cast_sub, Int.cast_natCast]; ring
        rw [hd]
        exact ⟨hkm.1 hne0, hkm.2.1, hkm.2.2.1, hkm.2.2.2.1, hkm.2.2.2.2⟩
    let S : Finset ℂ := Finset.univ.image x ∪ Finset.univ.image xStar
    obtain ⟨z, hz_good, hz_avoid⟩ := exists_goodX_avoiding
      (UpperHalfPlane.differentiable_jacobiOddTheta τ)
      ⟨1 / 2, fun h ↦
        τ.periodPair.ω₂_div_two_notMem_lattice
          (by simpa using (UpperHalfPlane.jacobiOddTheta_eq_zero_iff τ (1 / 2)).mp h)⟩
      (UpperHalfPlane.jacobiOddTheta_neg τ) δ S (n + 2)
    have hz_good' := (goodX_iff (n + 2) τ.jacobiOddTheta z δ).mp hz_good
    have hbridge : ∀ (y : Fin (n + 2) → ℂ), GoodX (n + 2) τ.jacobiOddTheta y δ →
        (∀ i : Fin (n + 2), y i ∈ S) →
        ruijsenaarsCommSum τ.jacobiOddTheta p y κ δ -
            ruijsenaarsCommSum τ.jacobiOddTheta p y (-κ) (-δ) =
          ruijsenaarsCommSum τ.jacobiOddTheta p z κ δ -
            ruijsenaarsCommSum τ.jacobiOddTheta p z (-κ) (-δ) := by
      intro y hy hyS
      have hy' := (goodX_iff (n + 2) τ.jacobiOddTheta y δ).mp hy
      have hhy : ∀ k : ℕ, k ≤ n + 2 →
          GoodX (n + 2) τ.jacobiOddTheta (fun i ↦ if i.val < k then z i else y i) δ ∧
          ruijsenaarsCommSum τ.jacobiOddTheta p (fun i ↦ if i.val < k then z i else y i) κ δ -
            ruijsenaarsCommSum τ.jacobiOddTheta p
              (fun i ↦ if i.val < k then z i else y i) (-κ) (-δ) =
            ruijsenaarsCommSum τ.jacobiOddTheta p y κ δ -
              ruijsenaarsCommSum τ.jacobiOddTheta p y (-κ) (-δ) := by
        intro k hk
        induction k with
        | zero => simpa using hy
        | succ k ihk =>
          obtain ⟨hgk, heqk⟩ := ihk (by omega)
          have hrev_avoid (a b : Fin (n + 2)) :
              τ.jacobiOddTheta (y a - z b) ≠ 0 ∧
              τ.jacobiOddTheta (y a - z b + δ) ≠ 0 ∧
              τ.jacobiOddTheta (y a - z b - δ) ≠ 0 ∧
              τ.jacobiOddTheta (y a - z b + 2 * δ) ≠ 0 ∧
              τ.jacobiOddTheta (y a - z b - 2 * δ) ≠ 0 := by
            have hz := hz_avoid b (y a) (hyS a)
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [show y a - z b = -(z b - y a) by ring, UpperHalfPlane.jacobiOddTheta_neg]
              exact neg_ne_zero.mpr hz.1
            · rw [show y a - z b + δ = -(z b - y a - δ) by ring, UpperHalfPlane.jacobiOddTheta_neg]
              exact neg_ne_zero.mpr hz.2.2.1
            · rw [show y a - z b - δ = -(z b - y a + δ) by ring, UpperHalfPlane.jacobiOddTheta_neg]
              exact neg_ne_zero.mpr hz.2.1
            · rw [show y a - z b + 2 * δ = -(z b - y a - 2 * δ) by ring,
                UpperHalfPlane.jacobiOddTheta_neg]
              exact neg_ne_zero.mpr hz.2.2.2.2
            · rw [show y a - z b - 2 * δ = -(z b - y a + 2 * δ) by ring,
                UpperHalfPlane.jacobiOddTheta_neg]
              exact neg_ne_zero.mpr hz.2.2.2.1
          have hgk' : GoodX (n + 2) τ.jacobiOddTheta
              (fun i ↦ if i.val < k + 1 then z i else y i) δ :=
            (goodX_iff (n + 2) _ _ δ).mpr fun i j hij ↦ by
              by_cases hi : i.val < k + 1 <;> by_cases hj : j.val < k + 1
              · simp only [hi, hj, ↓reduceIte]; exact hz_good' i j hij
              · simp only [hi, hj, ↓reduceIte]; exact hz_avoid i (y j) (hyS j)
              · simp only [hi, hj, ↓reduceIte]; exact hrev_avoid i j
              · simp only [hi, hj, ↓reduceIte]; exact hy' i j hij
          refine ⟨hgk', (hstep_coord ⟨k, by omega⟩ _ _ hgk' hgk fun j hj ↦ ?_).trans heqk⟩
          have hjv : j.val ≠ k := fun h ↦ hj (Fin.ext h)
          by_cases hjk : j.val < k
          · simp [hjk, Nat.lt_succ_of_lt hjk]
          · simp [hjk, show ¬(j.val < k + 1) by omega]
      have hfin := (hhy (n + 2) le_rfl).2
      simpa using hfin.symm
    have hdiff_x := hbridge x hx fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))
    have hdiff_xS := hbridge xStar hxStar_good fun i ↦ Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hAP := jacobiOddTheta_commSum_eq_arith_prog τ (Nat.pos_of_ne_zero hp0) hpm κ δ
    have hsub0 : ruijsenaarsCommSum τ.jacobiOddTheta p x κ δ -
        ruijsenaarsCommSum τ.jacobiOddTheta p x (-κ) (-δ) = 0 := by
      rw [hdiff_x, ← hdiff_xS, hAP, sub_self]
    exact sub_eq_zero.mp hsub0

/-- **Elliptic Ruijsenaars commutativity identity** for `UpperHalfPlane.jacobiOddTheta`. -/
theorem ruijsenaarsCommSum_eq_neg_jacobiOddTheta (τ : ℍ) {m : ℕ} (p : ℕ) (x : Fin m → ℂ)
    (κ δ : ℂ)
    (h0 : ∀ i j : Fin m, i ≠ j → τ.jacobiOddTheta (x i - x j) ≠ 0)
    (h1 : ∀ i j : Fin m, i ≠ j → τ.jacobiOddTheta (x i - x j + δ) ≠ 0)
    (h2 : ∀ i j : Fin m, i ≠ j → τ.jacobiOddTheta (x i - x j - δ) ≠ 0) :
    ruijsenaarsCommSum τ.jacobiOddTheta p x κ δ =
      ruijsenaarsCommSum τ.jacobiOddTheta p x (-κ) (-δ) := by
  refine ruijsenaarsCommSum_eq_neg_of_dense_goodTuple
    (UpperHalfPlane.differentiable_jacobiOddTheta τ)
    ⟨1 / 2, fun h ↦
      τ.periodPair.ω₂_div_two_notMem_lattice
        (by simpa using (UpperHalfPlane.jacobiOddTheta_eq_zero_iff τ (1 / 2)).mp h)⟩
    p (fun q hq ↦ by
      have hq' := (mem_goodTuple_iff _ _ _).mp hq
      exact jacobiOddTheta_commSum_eq_of_good τ hq'.1 m le_rfl p q.1 hq'.2)
    x κ δ h0 h1 h2

end Elliptic

end RuijsenaarsMacdonald
