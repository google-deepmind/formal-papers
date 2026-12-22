/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Order.Lattice.Submodular

/-!
# Pairwise Product-Lattice Submodularity, Adjacent Monge Arrays, and $L^1$ Dispersion

This module develops local characterizations of submodularity (`TauCeti.IsSubmodular`) on finite
Cartesian products of linear orders together with the $L^1$ dispersion functional
`Real.l1Dispersion` on finite real tuples, proved under standard Lean axioms:

1. **Park's pairwise characterization** (`TauCeti.isSubmodular_pi_iff_twoCoord`,
   `TauCeti.isSubmodular_pi_iff_update_pair`): a function $f : \prod_{i \in \iota} X_i \to K$ from
   a finite product of linear orders into a partially ordered cancellative additive commutative
   monoid is submodular if and only if it satisfies the submodular inequality on pairs differing
   in at most two coordinates, equivalently on every two-coordinate `Function.update` slice.
2. **Burkard–Klinz–Rudolf adjacent $2 \times 2$ criterion**
   (`TauCeti.isSubmodular_pi_fin_iff_adjacent`): on finite integer grids
   $\prod_{i \in \iota} \mathrm{Fin}(m_i)$, global submodularity is equivalent to the adjacent
   $2 \times 2$ Monge inequalities across all pairs of distinct coordinates.
3. **$L^1$ dispersion functional** (`Real.l1Dispersion`): basic bounds, translation, negation,
   scaling, and reindexing symmetries, attainment at the lower median order statistic
   `TauCeti.orderStatistic ⟨(d - 1) / 2, _⟩` (`Real.isLeast_range_l1Dispersion`,
   `Real.l1Dispersion_eq_sum_orderStatistic`, `Real.exists_eq_l1Dispersion`), explicit evaluation
   on `Fin 2`, and global submodularity on $\mathbb{R}^\iota$ (`Real.isSubmodular_l1Dispersion`).
4. **Separation and sharpness witnesses** (`TauCeti.not_isSubmodular_mul_fin_two`,
   `TauCeti.mul_zero_two_fin_three_pairwise_sharpness`,
   `Real.l1Dispersion_strict_submodular_fin_two`): strict submodularity of $L^1$ dispersion,
   failure of submodularity for bilinear products, and necessity of checking all coordinate pairs
   rather than only consecutive index pairs in Park's theorem.

## Main definitions

* `Real.l1Dispersion`: the $L^1$ dispersion functional $\inf_{a \in \mathbb{R}} \sum_i |y_i - a|$
  on a finite real tuple.

## Main results

* `TauCeti.isSubmodular_pi_iff_twoCoord`: Park's pairwise characterization of submodularity on a
  finite product of linear orders (without decidable equality on the index type).
* `TauCeti.isSubmodular_pi_iff_update_pair`: two-coordinate `Function.update` slice
  characterization of product-lattice submodularity.
* `TauCeti.isSubmodular_pi_fin_iff_adjacent`: Burkard–Klinz–Rudolf adjacent $2 \times 2$ Monge
  criterion on $\prod_{i \in \iota} \mathrm{Fin}(m_i)$.
* `Real.l1Dispersion_def`, `Real.l1Dispersion_empty`, `Real.l1Dispersion_const`,
  `Real.l1Dispersion_zero`, `Real.l1Dispersion_nonneg`, `Real.l1Dispersion_le_sum_abs_sub`,
  `Real.l1Dispersion_add_const`, `Real.l1Dispersion_sub_const`, `Real.l1Dispersion_neg`,
  `Real.l1Dispersion_smul`, `Real.l1Dispersion_comp_equiv`: basic bounds and algebraic symmetries
  of `Real.l1Dispersion`.
* `Real.isLeast_range_l1Dispersion`, `Real.l1Dispersion_eq_sum_orderStatistic`,
  `Real.exists_eq_l1Dispersion`, `Real.l1Dispersion_fin_two`, `Real.isSubmodular_l1Dispersion`:
  median order-statistic attainment and product-lattice submodularity of `Real.l1Dispersion`.
* `TauCeti.not_isSubmodular_mul_fin_two`, `TauCeti.not_isSubmodular_mul_zero_two_fin_three`,
  `TauCeti.mul_zero_two_fin_three_pairwise_sharpness`,
  `Real.l1Dispersion_strict_submodular_fin_two`: non-vacuity, separation, and sharpness witnesses.

## References

* R. E. Burkard, B. Klinz, and R. Rudolf, "Perspectives of Monge properties in optimization",
  *Discrete Applied Mathematics* 70 (1996), 95–161, `doi:10.1016/0166-218X(95)00103-X`.
* C. Villani, *Optimal Transport: Old and New*, Springer-Verlag, 2009,
  ISBN 978-3-540-71049-3, `doi:10.1007/978-3-540-71050-9`.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser, 2015,
  ISBN 978-3-319-20827-5, `doi:10.1007/978-3-319-20828-2`.
* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952, ISBN 978-0-521-35880-4, `MR0046395`, `Zbl 0047.05302`.
* William Q. Erickson, *Expected value and a Cayley-Menger type formula for the generalized
  earth mover's distance*, arXiv:2406.07972 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

/-! ### 1. Park's pairwise characterization and Burkard–Klinz–Rudolf adjacent criterion -/

section ProductLinearOrder

variable {K : Type*} [AddCommMonoid K] [PartialOrder K] [IsOrderedCancelAddMonoid K]

private lemma add_cancel_chain {a b c d e g : K}
    (h1 : a + b ≤ c + d) (h2 : c + e ≤ g + b) :
    a + e ≤ g + d := by
  have hsum : (a + e) + (b + c) ≤ (g + d) + (b + c) := by
    calc
      (a + e) + (b + c) = (a + b) + (c + e) := by ac_rfl
      _ ≤ (c + d) + (g + b) := add_le_add h1 h2
      _ = (g + d) + (b + c) := by ac_rfl
  exact le_of_add_le_add_right hsum

/-- Single-inversion telescoping step for Park's theorem: if `u` and `w` satisfy `w s ≤ u s` at a
single coordinate `s` and `u k ≤ w k` at every other coordinate `k ≠ s`, then the two-coordinate
submodular condition implies `f (u ⊔ w) + f (u ⊓ w) ≤ f u + f w`. -/
private lemma submodular_pi_of_single_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → K}
    (h2 : ∀ x y : ∀ i, X i,
      (∃ i j : ι, ∀ k : ι, k ≠ i → k ≠ j → x k = y k) → f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y)
    (s : ι) :
    ∀ (n : ℕ) (u w : ∀ i, X i),
      (Finset.univ.filter fun t : ι ↦ t ≠ s ∧ u t < w t).card = n →
      w s ≤ u s →
      (∀ k : ι, k ≠ s → u k ≤ w k) →
      f (u ⊔ w) + f (u ⊓ w) ≤ f u + f w
  | 0, u, w, hcard, hws, _ => by
      have hwu : w ≤ u := by
        intro k
        by_cases hks : k = s
        · subst hks; exact hws
        · have hempty := Finset.card_eq_zero.mp hcard
          have hnot : ¬ (k ≠ s ∧ u k < w k) := by
            intro hk
            have hmem : k ∈ Finset.univ.filter (fun t : ι ↦ t ≠ s ∧ u t < w t) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
            rw [hempty] at hmem
            exact Finset.notMem_empty k hmem
          exact not_lt.mp fun hlt ↦ hnot ⟨hks, hlt⟩
      rw [sup_of_le_left hwu, inf_of_le_right hwu]
  | n + 1, u, w, hcard, hws, huk => by
      have hne : (Finset.univ.filter fun t : ι ↦ t ≠ s ∧ u t < w t).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨t, htmem⟩ := hne
      obtain ⟨-, hts, hutw⟩ := Finset.mem_filter.mp htmem
      let u' : ∀ i, X i := Function.update u t (w t)
      have hcard' : (Finset.univ.filter fun r : ι ↦ r ≠ s ∧ u' r < w r).card = n := by
        have hfilt : (Finset.univ.filter fun r : ι ↦ r ≠ s ∧ u' r < w r) =
            (Finset.univ.filter fun r : ι ↦ r ≠ s ∧ u r < w r).erase t := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hrt : r = t
          · subst hrt
            simp [u']
          · simp [hrt, u']
        rw [hfilt, Finset.card_erase_of_mem htmem, hcard]
        omega
      have hws' : w s ≤ u' s := by
        simpa [u', Ne.symm hts] using hws
      have huk' : ∀ k : ι, k ≠ s → u' k ≤ w k := by
        intro k hks
        by_cases hkt : k = t
        · subst hkt; simp [u']
        · simpa [u', hkt] using huk k hks
      have hih := submodular_pi_of_single_inv h2 s n u' w hcard' hws' huk'
      have hsup_eq : u' ⊔ w = u ⊔ w := by
        ext k
        by_cases hkt : k = t
        · subst hkt
          simp [u', le_of_lt hutw]
        · simp [u', hkt]
      let v : ∀ i, X i := u' ⊓ w
      have huv_two : ∃ i j : ι, ∀ k : ι, k ≠ i → k ≠ j → u k = v k := by
        refine ⟨s, t, fun k hks hkt ↦ ?_⟩
        have hle : u k ≤ w k := huk k hks
        simp [v, u', hkt, inf_of_le_left hle]
      have huv_sup : u ⊔ v = u' := by
        ext k
        by_cases hks : k = s
        · subst hks
          simp [v, u', Ne.symm hts, inf_of_le_right hws, sup_of_le_left hws]
        · by_cases hkt : k = t
          · subst hkt
            simp [v, u', le_of_lt hutw]
          · have hle : u k ≤ w k := huk k hks
            simp [v, u', hkt, inf_of_le_left hle]
      have huv_inf : u ⊓ v = u ⊓ w := by
        ext k
        by_cases hkt : k = t
        · subst hkt
          simp [v, u', le_of_lt hutw]
        · simp [v, u', hkt]
      have hstep : f u' + f (u ⊓ w) ≤ f u + f v := by
        have h := h2 u v huv_two
        rwa [huv_sup, huv_inf] at h
      rw [hsup_eq] at hih
      have hcomb := add_cancel_chain hih hstep
      simpa [add_comm] using hcomb

private lemma submodular_pi_of_card_inv {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {f : (∀ i, X i) → K}
    (h2 : ∀ x y : ∀ i, X i,
      (∃ i j : ι, ∀ k : ι, k ≠ i → k ≠ j → x k = y k) → f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y) :
    ∀ (n : ℕ) (x y : ∀ i, X i),
      (Finset.univ.filter fun s : ι ↦ y s < x s).card = n →
      f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  | 0, x, y, hcard => by
      have hxy : x ≤ y := by
        intro s
        have hempty := Finset.card_eq_zero.mp hcard
        by_contra! hlt
        have hmem : s ∈ Finset.univ.filter (fun r : ι ↦ y r < x r) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty s hmem
      rw [sup_of_le_right hxy, inf_of_le_left hxy, add_comm]
  | n + 1, x, y, hcard => by
      classical
      have hne : (Finset.univ.filter fun s : ι ↦ y s < x s).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨s, hsmem⟩ := hne
      have hysx : y s < x s := (Finset.mem_filter.mp hsmem).2
      let x' : ∀ i, X i := Function.update x s (y s)
      let w : ∀ i, X i := x' ⊔ y
      have hcard' : (Finset.univ.filter fun r : ι ↦ y r < x' r).card = n := by
        have hfilt : (Finset.univ.filter fun r : ι ↦ y r < x' r) =
            (Finset.univ.filter fun r : ι ↦ y r < x r).erase s := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hrs : r = s
          · subst hrs; simp [x']
          · simp [hrs, x']
        rw [hfilt, Finset.card_erase_of_mem hsmem, hcard]
        omega
      have hih : f w + f (x' ⊓ y) ≤ f x' + f y :=
        submodular_pi_of_card_inv h2 n x' y hcard'
      have hinf_eq : x' ⊓ y = x ⊓ y := by
        ext k
        by_cases hks : k = s
        · subst hks
          simp [x', le_of_lt hysx]
        · simp [x', hks]
      have hws : w s ≤ x s := by
        simp [w, x', le_of_lt hysx]
      have hxk : ∀ k : ι, k ≠ s → x k ≤ w k := by
        intro k hks
        simp [w, x', hks]
      have hx_sup : x ⊔ w = x ⊔ y := by
        ext k
        by_cases hks : k = s
        · subst hks
          simp [w, x']
        · simp [w, x', hks]
      have hx_inf : x ⊓ w = x' := by
        ext k
        by_cases hks : k = s
        · subst hks
          simp [w, x', le_of_lt hysx]
        · simp [w, x', hks]
      have hsingle : f (x ⊔ y) + f x' ≤ f x + f w := by
        have h := submodular_pi_of_single_inv h2 s _ x w rfl hws hxk
        rwa [hx_sup, hx_inf] at h
      rw [hinf_eq] at hih
      have hsingle' : f (x ⊔ y) + f x' ≤ f w + f x := by
        simpa [add_comm] using hsingle
      have hih' : f w + f (x ⊓ y) ≤ f y + f x' := by
        simpa [add_comm] using hih
      have hcomb := add_cancel_chain hsingle' hih'
      simpa [add_comm] using hcomb

end ProductLinearOrder

section ParkPairwise

/-- **Park's Pairwise Characterization of Product-Lattice Submodularity.** On a finite Cartesian
product of linear orders `∀ i : ι, X i`, a function `f` into a partially ordered cancellative
additive commutative monoid is submodular if and only if it satisfies the submodular inequality on
all pairs `(x, y)` that agree outside at most two coordinates. -/
theorem isSubmodular_pi_iff_twoCoord {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, LinearOrder (X i)] {K : Type*} [AddCommMonoid K] [PartialOrder K]
    [IsOrderedCancelAddMonoid K] {f : (∀ i, X i) → K} :
    IsSubmodular f ↔
      ∀ (x y : ∀ i, X i),
        (∃ i j : ι, ∀ k : ι, k ≠ i → k ≠ j → x k = y k) →
        f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y := by
  rw [isSubmodular_def]
  constructor
  · intro hf x y _
    exact hf x y
  · intro h2 x y
    let _ : Fintype ι := Fintype.ofFinite ι
    exact submodular_pi_of_card_inv h2 _ x y rfl

private lemma update_pair_submodular_of_le_ge {ι : Type*} [DecidableEq ι]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {K : Type*} [AddCommMonoid K] [LE K]
    {f : (∀ i, X i) → K} {x y : ∀ i, X i} {i j : ι}
    (hij : i ≠ j) (hxy : ∀ k : ι, k ≠ i → k ≠ j → x k = y k)
    (hxi : x i ≤ y i) (hyj : y j ≤ x j)
    (hupd : ∀ (u₁ u₂ : X i), u₁ ≤ u₂ → ∀ (v₁ v₂ : X j), v₁ ≤ v₂ →
      f (Function.update (Function.update x i u₁) j v₁) +
          f (Function.update (Function.update x i u₂) j v₂) ≤
        f (Function.update (Function.update x i u₁) j v₂) +
          f (Function.update (Function.update x i u₂) j v₁)) :
    f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y := by
  have h := hupd (x i) (y i) hxi (y j) (x j) hyj
  have h1 : Function.update (Function.update x i (x i)) j (y j) = x ⊓ y := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [inf_of_le_right hyj]
    · by_cases hki : k = i
      · subst hki; simp [hij, inf_of_le_left hxi]
      · simp [hkj, hxy k hki hkj]
  have h2 : Function.update (Function.update x i (y i)) j (x j) = x ⊔ y := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [sup_of_le_left hyj]
    · by_cases hki : k = i
      · subst hki; simp [hij, sup_of_le_right hxi]
      · simp [hki, hkj, hxy k hki hkj]
  have h3 : Function.update (Function.update x i (x i)) j (x j) = x := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hkj]
  have h4 : Function.update (Function.update x i (y i)) j (y j) = y := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki, hkj, hxy k hki hkj]
  rw [h1, h2, h3, h4, add_comm] at h
  exact h

/-- **Two-Coordinate Slice Characterization of Product-Lattice Submodularity.** On a finite
product of linear orders `∀ i : ι, X i` with decidable index equality, `f` is submodular if and
only if every two-coordinate `Function.update` slice satisfies the $2 \times 2$ Monge inequality. -/
theorem isSubmodular_pi_iff_update_pair {ι : Type*} [Finite ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, LinearOrder (X i)] {K : Type*} [AddCommMonoid K] [PartialOrder K]
    [IsOrderedCancelAddMonoid K] {f : (∀ i, X i) → K} :
    IsSubmodular f ↔
      ∀ (x : ∀ i, X i) (i j : ι), i ≠ j →
        ∀ (u₁ u₂ : X i), u₁ ≤ u₂ →
        ∀ (v₁ v₂ : X j), v₁ ≤ v₂ →
        f (Function.update (Function.update x i u₁) j v₁) +
            f (Function.update (Function.update x i u₂) j v₂) ≤
          f (Function.update (Function.update x i u₁) j v₂) +
            f (Function.update (Function.update x i u₂) j v₁) := by
  rw [isSubmodular_pi_iff_twoCoord]
  constructor
  · intro h2 x i j hij u₁ u₂ hu v₁ v₂ hv
    let p := Function.update (Function.update x i u₁) j v₂
    let q := Function.update (Function.update x i u₂) j v₁
    have hpq_two : ∃ a b : ι, ∀ k : ι, k ≠ a → k ≠ b → p k = q k := by
      refine ⟨i, j, fun k hki hkj ↦ ?_⟩
      simp [p, q, hki, hkj]
    have hpq_sup : p ⊔ q = Function.update (Function.update x i u₂) j v₂ := by
      ext k
      by_cases hkj : k = j
      · subst hkj
        simp [p, q, sup_of_le_left hv]
      · by_cases hki : k = i
        · subst hki
          simp [p, q, hij, sup_of_le_right hu]
        · simp [p, q, hki, hkj]
    have hpq_inf : p ⊓ q = Function.update (Function.update x i u₁) j v₁ := by
      ext k
      by_cases hkj : k = j
      · subst hkj
        simp [p, q, inf_of_le_right hv]
      · by_cases hki : k = i
        · subst hki
          simp [p, q, hij, inf_of_le_left hu]
        · simp [p, q, hki, hkj]
    have hineq := h2 p q hpq_two
    rw [hpq_sup, hpq_inf, add_comm] at hineq
    exact hineq
  · intro hupd x y ⟨i, j, hxy⟩
    by_cases hij : i = j
    · subst hij
      rcases le_total (x i) (y i) with hle | hge
      · have hle_all : x ≤ y := fun k ↦ by
          by_cases hki : k = i
          · subst hki; exact hle
          · exact le_of_eq (hxy k hki hki)
        rw [sup_of_le_right hle_all, inf_of_le_left hle_all, add_comm]
      · have hge_all : y ≤ x := fun k ↦ by
          by_cases hki : k = i
          · subst hki; exact hge
          · exact le_of_eq (hxy k hki hki).symm
        rw [sup_of_le_left hge_all, inf_of_le_right hge_all]
    · rcases le_total (x i) (y i) with hxi | hyi <;>
        rcases le_total (x j) (y j) with hxj | hyj
      · have hle_all : x ≤ y := fun k ↦ by
          by_cases hki : k = i
          · subst hki; exact hxi
          · by_cases hkj : k = j
            · subst hkj; exact hxj
            · exact le_of_eq (hxy k hki hkj)
        rw [sup_of_le_right hle_all, inf_of_le_left hle_all, add_comm]
      · exact update_pair_submodular_of_le_ge hij hxy hxi hyj (hupd x i j hij)
      · have hyx : ∀ k : ι, k ≠ i → k ≠ j → y k = x k := fun k hki hkj ↦ (hxy k hki hkj).symm
        have h := update_pair_submodular_of_le_ge hij hyx hyi hxj (hupd y i j hij)
        simpa [sup_comm, inf_comm, add_comm] using h
      · have hge_all : y ≤ x := fun k ↦ by
          by_cases hki : k = i
          · subst hki; exact hyi
          · by_cases hkj : k = j
            · subst hkj; exact hyj
            · exact le_of_eq (hxy k hki hkj).symm
        rw [sup_of_le_left hge_all, inf_of_le_right hge_all]

end ParkPairwise

section AdjacentFinGrid

/-- **Burkard–Klinz–Rudolf Adjacent Criterion for Multidimensional Monge Arrays.** On a finite
product of finite integer intervals `∀ i : ι, Fin (m i)`, a function `f` into a partially ordered
cancellative additive commutative monoid is submodular if and only if every adjacent $2 \times 2$
two-coordinate inequality holds. -/
theorem isSubmodular_pi_fin_iff_adjacent {ι : Type*} [Finite ι] [DecidableEq ι] {m : ι → ℕ}
    {K : Type*} [AddCommMonoid K] [PartialOrder K] [IsOrderedCancelAddMonoid K]
    {f : (∀ i, Fin (m i)) → K} :
    IsSubmodular f ↔
      ∀ (x : ∀ i, Fin (m i)) (i j : ι), i ≠ j →
        ∀ (a : ℕ) (ha : a + 1 < m i) (b : ℕ) (hb : b + 1 < m j),
          f (Function.update (Function.update x i ⟨a, by omega⟩) j ⟨b, by omega⟩) +
              f (Function.update (Function.update x i ⟨a + 1, ha⟩) j ⟨b + 1, hb⟩) ≤
            f (Function.update (Function.update x i ⟨a + 1, ha⟩) j ⟨b, by omega⟩) +
              f (Function.update (Function.update x i ⟨a, by omega⟩) j ⟨b + 1, hb⟩) := by
  rw [isSubmodular_pi_iff_update_pair]
  constructor
  · intro hupd x i j hij a ha b hb
    have h := hupd x i j hij ⟨a, by omega⟩ ⟨a + 1, ha⟩ (Fin.mk_le_mk.mpr (by omega))
      ⟨b, by omega⟩ ⟨b + 1, hb⟩ (Fin.mk_le_mk.mpr (by omega))
    exact h.trans_eq (add_comm _ _)
  · intro hadj x i j hij u₁ u₂ hu v₁ v₂ hv
    let g : Fin (m i) → Fin (m j) → K :=
      fun u v ↦ f (Function.update (Function.update x i u) j v)
    -- Step 1: telescope adjacent 2×2 inequalities along coordinate `j`.
    have hstrip : ∀ (a : ℕ) (ha : a + 1 < m i) (d : ℕ) (hd : v₁.val + d < m j),
        g ⟨a, by omega⟩ v₁ + g ⟨a + 1, ha⟩ ⟨v₁.val + d, hd⟩ ≤
          g ⟨a + 1, ha⟩ v₁ + g ⟨a, by omega⟩ ⟨v₁.val + d, hd⟩ := by
      intro a ha d
      induction d with
      | zero =>
        intro hd
        have hv_eq : (⟨v₁.val + 0, hd⟩ : Fin (m j)) = v₁ := Fin.ext (by simp)
        rw [hv_eq, add_comm]
      | succ d ih =>
        intro hd
        have hd' : v₁.val + d < m j := by omega
        have hstep1 := ih hd'
        have hstep2 : g ⟨a, by omega⟩ ⟨v₁.val + d, hd'⟩ +
            g ⟨a + 1, ha⟩ ⟨v₁.val + (d + 1), hd⟩ ≤
            g ⟨a + 1, ha⟩ ⟨v₁.val + d, hd'⟩ +
              g ⟨a, by omega⟩ ⟨v₁.val + (d + 1), hd⟩ := by
          simpa [g, Nat.add_assoc] using hadj x i j hij a ha (v₁.val + d) (by omega)
        rw [add_comm (g ⟨a + 1, ha⟩ v₁)] at hstep1
        rw [add_comm (g ⟨a + 1, ha⟩ ⟨v₁.val + d, hd'⟩)] at hstep2
        have hcomb := add_cancel_chain hstep1 hstep2
        rwa [add_comm (g ⟨a, by omega⟩ ⟨v₁.val + (d + 1), hd⟩)] at hcomb
    -- Step 2: telescope the vertical strips along coordinate `i` from `u₁` to `u₂`.
    have hrect : ∀ (d : ℕ) (hd : u₁.val + d < m i),
        g u₁ v₁ + g ⟨u₁.val + d, hd⟩ v₂ ≤ g u₁ v₂ + g ⟨u₁.val + d, hd⟩ v₁ := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hu_eq : (⟨u₁.val + 0, hd⟩ : Fin (m i)) = u₁ := Fin.ext (by simp)
        rw [hu_eq, add_comm]
      | succ d ih =>
        intro hd
        have hd' : u₁.val + d < m i := by omega
        have hstep1 := ih hd'
        have hv_eq : (⟨v₁.val + (v₂.val - v₁.val), by omega⟩ : Fin (m j)) = v₂ :=
          Fin.ext (by simp; omega)
        have hstep2 : g ⟨u₁.val + d, hd'⟩ v₁ + g ⟨u₁.val + (d + 1), hd⟩ v₂ ≤
            g ⟨u₁.val + (d + 1), hd⟩ v₁ + g ⟨u₁.val + d, hd'⟩ v₂ := by
          have hs := hstrip (u₁.val + d) (by omega) (v₂.val - v₁.val) (by omega)
          simpa [hv_eq, Nat.add_assoc] using hs
        rw [add_comm (g u₁ v₂)] at hstep1
        have hcomb := add_cancel_chain hstep1 hstep2
        rwa [add_comm (g ⟨u₁.val + (d + 1), hd⟩ v₁)] at hcomb
    have hu_eq : (⟨u₁.val + (u₂.val - u₁.val), by omega⟩ : Fin (m i)) = u₂ :=
      Fin.ext (by simp; omega)
    simpa [g, hu_eq] using hrect (u₂.val - u₁.val) (by omega)

end AdjacentFinGrid

/-! ### 2. Separation and pairwise-sharpness witnesses for product-lattice submodularity -/

/-- The bilinear product `(x₀, x₁) ↦ x₀ * x₁` on `Fin 2 → ℝ` is supermodular and not submodular. -/
theorem not_isSubmodular_mul_fin_two :
    ¬ IsSubmodular (fun x : Fin 2 → ℝ ↦ x 0 * x 1) := by
  rw [isSubmodular_def]
  intro h
  let x : Fin 2 → ℝ := ![1, 0]
  let y : Fin 2 → ℝ := ![0, 1]
  have hxy := h x y
  have hsup0 : (x ⊔ y) 0 = 1 := by simp [x, y]
  have hsup1 : (x ⊔ y) 1 = 1 := by simp [x, y]
  have hinf0 : (x ⊓ y) 0 = 0 := by simp [x, y]
  have hinf1 : (x ⊓ y) 1 = 0 := by simp [x, y]
  rw [hsup0, hsup1, hinf0, hinf1] at hxy
  simp [x, y] at hxy
  linarith

/-- On `Fin 3 → ℝ`, the non-adjacent product `x ↦ x 0 * x 2` is not submodular. -/
theorem not_isSubmodular_mul_zero_two_fin_three :
    ¬ IsSubmodular (fun x : Fin 3 → ℝ ↦ x 0 * x 2) := by
  rw [isSubmodular_def]
  intro h
  let x : Fin 3 → ℝ := ![1, 0, 0]
  let y : Fin 3 → ℝ := ![0, 0, 1]
  have hxy := h x y
  have hsup0 : (x ⊔ y) 0 = 1 := by simp [x, y]
  have hsup2 : (x ⊔ y) 2 = 1 := by simp [x, y]
  have hinf0 : (x ⊓ y) 0 = 0 := by simp [x, y]
  have hinf2 : (x ⊓ y) 2 = 0 := by simp [x, y]
  rw [hsup0, hsup2, hinf0, hinf2] at hxy
  simp [x, y] at hxy
  linarith

/-- **Pairwise-Sharpness Witness for Park's Theorem.** The function `g(x) = x 0 * x 2` on
`Fin 3 → ℝ` satisfies the submodular inequality on every `{0, 1}`-pair and on every `{1, 2}`-pair
(all consecutive coordinate pairs along `0 < 1 < 2`), yet fails `TauCeti.IsSubmodular` because it
violates the `{0, 2}`-slice inequality. -/
theorem mul_zero_two_fin_three_pairwise_sharpness :
    let g : (Fin 3 → ℝ) → ℝ := fun x ↦ x 0 * x 2
    (∀ x y : Fin 3 → ℝ, (∀ k : Fin 3, k ≠ 0 → k ≠ 1 → x k = y k) →
      g (x ⊔ y) + g (x ⊓ y) ≤ g x + g y) ∧
    (∀ x y : Fin 3 → ℝ, (∀ k : Fin 3, k ≠ 1 → k ≠ 2 → x k = y k) →
      g (x ⊔ y) + g (x ⊓ y) ≤ g x + g y) ∧
    ¬ IsSubmodular g := by
  refine ⟨?_, ?_, not_isSubmodular_mul_zero_two_fin_three⟩
  · intro x y h01
    have h2 : x 2 = y 2 := h01 2 (by decide) (by decide)
    have hmaxmin : max (x 0) (y 0) + min (x 0) (y 0) = x 0 + y 0 := max_add_min (x 0) (y 0)
    change max (x 0) (y 0) * max (x 2) (y 2) + min (x 0) (y 0) * min (x 2) (y 2) ≤
      x 0 * x 2 + y 0 * y 2
    rw [← h2, max_self, min_self]
    exact le_of_eq <| calc
      max (x 0) (y 0) * x 2 + min (x 0) (y 0) * x 2 =
          (max (x 0) (y 0) + min (x 0) (y 0)) * x 2 := by ring
      _ = (x 0 + y 0) * x 2 := by rw [hmaxmin]
      _ = x 0 * x 2 + y 0 * x 2 := by ring
  · intro x y h12
    have h0 : x 0 = y 0 := h12 0 (by decide) (by decide)
    have hmaxmin : max (x 2) (y 2) + min (x 2) (y 2) = x 2 + y 2 := max_add_min (x 2) (y 2)
    change max (x 0) (y 0) * max (x 2) (y 2) + min (x 0) (y 0) * min (x 2) (y 2) ≤
      x 0 * x 2 + y 0 * y 2
    rw [← h0, max_self, min_self]
    exact le_of_eq <| calc
      x 0 * max (x 2) (y 2) + x 0 * min (x 2) (y 2) =
          x 0 * (max (x 2) (y 2) + min (x 2) (y 2)) := by ring
      _ = x 0 * (x 2 + y 2) := by rw [hmaxmin]
      _ = x 0 * x 2 + x 0 * y 2 := by ring

end TauCeti

namespace Real

/-! ### 3. $L^1$ dispersion functional, median attainment, and product-lattice submodularity -/

section L1Dispersion

/-- The **$L^1$ dispersion** of a finite tuple `y : ι → ℝ`: the infimum over all real centers
`a : ℝ` of the total absolute deviation `∑ i : ι, |y i - a|`. -/
noncomputable def l1Dispersion {ι : Type*} [Fintype ι] (y : ι → ℝ) : ℝ :=
  sInf (Set.range fun a : ℝ ↦ ∑ i : ι, |y i - a|)

/-- Definitional unfolding of `Real.l1Dispersion`. -/
theorem l1Dispersion_def {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    l1Dispersion y = sInf (Set.range fun a : ℝ ↦ ∑ i : ι, |y i - a|) := by
  rfl

private lemma bddBelow_range_sum_abs_sub {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    BddBelow (Set.range fun a : ℝ ↦ ∑ i : ι, |y i - a|) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
theorem l1Dispersion_empty {ι : Type*} [Fintype ι] [IsEmpty ι] (y : ι → ℝ) :
    l1Dispersion y = 0 := by
  rw [l1Dispersion_def]
  have hrange : (Set.range fun a : ℝ ↦ ∑ i : ι, |y i - a|) = {(0 : ℝ)} := by
    ext r
    simp
  rw [hrange, csInf_singleton]

/-- `Real.l1Dispersion` is nonnegative for every finite tuple `y : ι → ℝ`. -/
theorem l1Dispersion_nonneg {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    0 ≤ l1Dispersion y := by
  rw [l1Dispersion_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- For every center `a : ℝ`, `Real.l1Dispersion y` is bounded above by `∑ i, |y i - a|`. -/
theorem l1Dispersion_le_sum_abs_sub {ι : Type*} [Fintype ι] (y : ι → ℝ) (a : ℝ) :
    l1Dispersion y ≤ ∑ i : ι, |y i - a| :=
  csInf_le (bddBelow_range_sum_abs_sub y) ⟨a, rfl⟩

@[simp]
theorem l1Dispersion_const {ι : Type*} [Fintype ι] (c : ℝ) :
    l1Dispersion (fun _ : ι ↦ c) = 0 := by
  apply le_antisymm
  · simpa using l1Dispersion_le_sum_abs_sub (fun _ : ι ↦ c) c
  · exact l1Dispersion_nonneg _

@[simp, grind =]
theorem l1Dispersion_zero {ι : Type*} [Fintype ι] :
    l1Dispersion (0 : ι → ℝ) = 0 :=
  l1Dispersion_const 0

@[simp]
theorem l1Dispersion_add_const {ι : Type*} [Fintype ι] (y : ι → ℝ) (c : ℝ) :
    l1Dispersion (fun i ↦ y i + c) = l1Dispersion y := by
  rw [l1Dispersion_def, l1Dispersion_def]
  congr 1
  ext r
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a - c, Finset.sum_congr rfl fun i _ ↦ ?_⟩
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
  · rintro ⟨b, rfl⟩
    refine ⟨b + c, Finset.sum_congr rfl fun i _ ↦ ?_⟩
    rw [add_sub_add_right_eq_sub]

@[simp]
theorem l1Dispersion_sub_const {ι : Type*} [Fintype ι] (y : ι → ℝ) (c : ℝ) :
    l1Dispersion (fun i ↦ y i - c) = l1Dispersion y := by
  simp [sub_eq_add_neg]

@[simp, grind =]
theorem l1Dispersion_neg {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    l1Dispersion (-y) = l1Dispersion y := by
  have hsum : ∀ (u : ι → ℝ) (a : ℝ), (∑ i : ι, |(-u) i - a|) = ∑ i : ι, |u i - (-a)| := by
    intro u a
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.neg_apply, ← abs_neg]
    congr 1
    linarith
  rw [l1Dispersion_def, l1Dispersion_def]
  congr 1
  ext r
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨-a, (hsum y a).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨-b, by simpa using (hsum (-y) b).symm⟩

private lemma l1Dispersion_smul_le {ι : Type*} [Fintype ι] (c : ℝ) (y : ι → ℝ) :
    l1Dispersion (c • y) ≤ |c| * l1Dispersion y := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hpos : 0 < |c| := abs_pos.mpr hc
    rw [← div_le_iff₀' hpos, l1Dispersion_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨b, rfl⟩
    rw [div_le_iff₀' hpos]
    calc
      l1Dispersion (c • y) ≤ ∑ i : ι, |c * y i - c * b| := by
        simpa [Pi.smul_apply, smul_eq_mul] using l1Dispersion_le_sum_abs_sub (c • y) (c * b)
      _ = ∑ i : ι, |c| * |y i - b| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_sub, abs_mul]
      _ = |c| * ∑ i : ι, |y i - b| := (Finset.mul_sum _ _ _).symm

/-- Scalar multiplication scales `Real.l1Dispersion` by `|c|`. -/
theorem l1Dispersion_smul {ι : Type*} [Fintype ι] (c : ℝ) (y : ι → ℝ) :
    l1Dispersion (c • y) = |c| * l1Dispersion y := by
  by_cases hc : c = 0
  · subst hc; simp
  · apply le_antisymm (l1Dispersion_smul_le c y)
    have hinv := l1Dispersion_smul_le c⁻¹ (c • y)
    rw [inv_smul_smul₀ hc, abs_inv] at hinv
    have hpos : 0 < |c| := abs_pos.mpr hc
    calc
      |c| * l1Dispersion y ≤ |c| * (|c|⁻¹ * l1Dispersion (c • y)) :=
        mul_le_mul_of_nonneg_left hinv (le_of_lt hpos)
      _ = l1Dispersion (c • y) := by field_simp [ne_of_gt hpos]

@[simp, grind =]
theorem l1Dispersion_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (y : ι → ℝ) :
    l1Dispersion (y ∘ e) = l1Dispersion y := by
  rw [l1Dispersion_def, l1Dispersion_def]
  congr 1
  ext r
  simp only [Set.mem_range, Function.comp_apply]
  refine exists_congr fun a ↦ ?_
  rw [Equiv.sum_comp e (fun i ↦ |y i - a|)]

private lemma abs_sub_pair_le_of_between {u m v : ℝ} (hum : u ≤ m) (hmv : m ≤ v) (a : ℝ) :
    |u - m| + |v - m| ≤ |u - a| + |v - a| := by
  have h1 : |u - m| = m - u := by
    rw [abs_of_nonpos (sub_nonpos.mpr hum)]
    ring
  have h2 : |v - m| = v - m := abs_of_nonneg (sub_nonneg.mpr hmv)
  have h3 : a - u ≤ |u - a| := by
    rw [abs_sub_comm]
    exact le_abs_self (a - u)
  have h4 : v - a ≤ |v - a| := le_abs_self (v - a)
  linarith

/-- **Median Order-Statistic Attainment of $L^1$ Dispersion.** On `Fin d` with `0 < d`, the lower
median `TauCeti.orderStatistic ⟨(d - 1) / 2, _⟩ y` attains the minimum of
`a ↦ ∑ i : Fin d, |y i - a|`. -/
theorem isLeast_range_l1Dispersion {d : ℕ} (hd : 0 < d) (y : Fin d → ℝ) :
    IsLeast (Set.range fun a : ℝ ↦ ∑ i : Fin d, |y i - a|)
      (∑ i : Fin d, |y i - TauCeti.orderStatistic ⟨(d - 1) / 2, by omega⟩ y|) := by
  let q : Fin d := ⟨(d - 1) / 2, by omega⟩
  let m : ℝ := TauCeti.orderStatistic q y
  refine ⟨⟨m, rfl⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  dsimp only
  let σ : Equiv.Perm (Fin d) := Tuple.sort y
  let z : Fin d → ℝ := y ∘ σ
  have hz_mono : Monotone z := Tuple.monotone_sort y
  have hm_eq : m = z q := by
    simp [m, z, σ, TauCeti.orderStatistic_def]
  have hsum_eq : ∀ b : ℝ, (∑ i : Fin d, |y i - b|) = ∑ k : Fin d, |z k - b| := fun b ↦
    (Equiv.sum_comp σ (fun i ↦ |y i - b|)).symm
  rw [hsum_eq m, hsum_eq a]
  have hrev : ∀ b : ℝ,
      2 * (∑ k : Fin d, |z k - b|) = ∑ k : Fin d, (|z k - b| + |z k.rev - b|) := by
    intro b
    have hr : (∑ k : Fin d, |z k.rev - b|) = ∑ k : Fin d, |z k - b| :=
      Equiv.sum_comp Fin.revPerm (fun k ↦ |z k - b|)
    rw [Finset.sum_add_distrib, hr, ← two_mul]
  have hterm : ∀ k : Fin d, |z k - m| + |z k.rev - m| ≤ |z k - a| + |z k.rev - a| := by
    intro k
    have hsplit : (k ≤ q ∧ q ≤ k.rev) ∨ (k.rev ≤ q ∧ q ≤ k) := by
      simp only [Fin.le_def, Fin.val_rev, q]
      omega
    rcases hsplit with ⟨hkq, hqr⟩ | ⟨hrq, hqk⟩
    · rw [hm_eq]
      exact abs_sub_pair_le_of_between (hz_mono hkq) (hz_mono hqr) a
    · rw [hm_eq, add_comm |z k - z q|, add_comm |z k - a|]
      exact abs_sub_pair_le_of_between (hz_mono hrq) (hz_mono hqk) a
  have h2 : 2 * (∑ k : Fin d, |z k - m|) ≤ 2 * (∑ k : Fin d, |z k - a|) := by
    rw [hrev m, hrev a]
    exact Finset.sum_le_sum fun k _ ↦ hterm k
  linarith

/-- Explicit formula for `Real.l1Dispersion` on `Fin d` (`0 < d`) at the lower median order
statistic `TauCeti.orderStatistic ⟨(d - 1) / 2, _⟩ y`. -/
theorem l1Dispersion_eq_sum_orderStatistic {d : ℕ} (hd : 0 < d) (y : Fin d → ℝ) :
    l1Dispersion y =
      ∑ i : Fin d, |y i - TauCeti.orderStatistic ⟨(d - 1) / 2, by omega⟩ y| := by
  rw [l1Dispersion_def]
  exact (isLeast_range_l1Dispersion hd y).csInf_eq

/-- On any nonempty finite index type `ι`, `Real.l1Dispersion y` is attained at one of the sample
entries `y i`. -/
theorem exists_eq_l1Dispersion {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ) :
    ∃ i : ι, (∑ j : ι, |y j - y i|) = l1Dispersion y := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hd : 0 < Fintype.card ι := Fintype.card_pos
  let q : Fin (Fintype.card ι) := ⟨(Fintype.card ι - 1) / 2, by omega⟩
  let z : Fin (Fintype.card ι) → ℝ := y ∘ e.symm
  let r₀ : Fin (Fintype.card ι) := Tuple.sort z q
  refine ⟨e.symm r₀, ?_⟩
  have hdisp : l1Dispersion y = l1Dispersion z :=
    (l1Dispersion_comp_equiv e.symm y).symm
  rw [hdisp, l1Dispersion_eq_sum_orderStatistic hd z]
  have hmed : TauCeti.orderStatistic q z = y (e.symm r₀) := by
    simp [TauCeti.orderStatistic_def, z, r₀]
  rw [hmed]
  exact (Equiv.sum_comp e.symm (fun j ↦ |y j - y (e.symm r₀)|)).symm

/-- On `Fin 2`, `Real.l1Dispersion y` equals the absolute coordinate difference `|y 0 - y 1|`. -/
theorem l1Dispersion_fin_two (y : Fin 2 → ℝ) :
    l1Dispersion y = |y 0 - y 1| := by
  rw [l1Dispersion_eq_sum_orderStatistic (by decide : 0 < 2) y]
  have hq : (⟨(2 - 1) / 2, by omega⟩ : Fin 2) = 0 := by ext; simp
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [hq, TauCeti.orderStatistic_zero]
  have hinf : Finset.univ.inf' Finset.univ_nonempty y = min (y 0) (y 1) := by
    apply le_antisymm
    · exact le_min (Finset.inf'_le y (Finset.mem_univ 0))
        (Finset.inf'_le y (Finset.mem_univ 1))
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i
      · exact min_le_left _ _
      · exact min_le_right _ _
  rw [hinf, huniv, Finset.sum_pair (by decide)]
  rcases le_total (y 0) (y 1) with hle | hge
  · rw [min_eq_left hle, sub_self, abs_zero, zero_add, abs_of_nonneg (sub_nonneg.mpr hle),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  · rw [min_eq_right hge, sub_self, abs_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr hge)]

private lemma abs_min_add_abs_max_le (p q a₁ a₂ : ℝ) :
    |min p q - min a₁ a₂| + |max p q - max a₁ a₂| ≤ |p - a₁| + |q - a₂| := by
  rcases le_total p q with hpq | hqp <;> rcases le_total a₁ a₂ with ha | ha
  · rw [min_eq_left hpq, max_eq_right hpq, min_eq_left ha, max_eq_right ha]
  · rw [min_eq_left hpq, max_eq_right hpq, min_eq_right ha, max_eq_left ha]
    rcases abs_cases (p - a₂) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (q - a₁) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases abs_cases (p - a₁) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (q - a₂) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
      linarith
  · rw [min_eq_right hqp, max_eq_left hqp, min_eq_left ha, max_eq_right ha]
    rcases abs_cases (q - a₁) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (p - a₂) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases abs_cases (p - a₁) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (q - a₂) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
      linarith
  · rw [min_eq_right hqp, max_eq_left hqp, min_eq_right ha, max_eq_left ha, add_comm]

/-- **Submodularity of $L^1$ Dispersion.** For any finite index type `ι`,
`Real.l1Dispersion : (ι → ℝ) → ℝ` is submodular on the product lattice `ι → ℝ`. -/
theorem isSubmodular_l1Dispersion {ι : Type*} [Fintype ι] :
    TauCeti.IsSubmodular (l1Dispersion (ι := ι)) := by
  rw [TauCeti.isSubmodular_def]
  intro y z
  by_cases hι : Nonempty ι
  · obtain ⟨i₁, hi₁⟩ := exists_eq_l1Dispersion y
    obtain ⟨i₂, hi₂⟩ := exists_eq_l1Dispersion z
    calc
      l1Dispersion (y ⊔ z) + l1Dispersion (y ⊓ z) ≤
          (∑ i : ι, |max (y i) (z i) - max (y i₁) (z i₂)|) +
            (∑ i : ι, |min (y i) (z i) - min (y i₁) (z i₂)|) :=
        add_le_add (l1Dispersion_le_sum_abs_sub (y ⊔ z) (max (y i₁) (z i₂)))
          (l1Dispersion_le_sum_abs_sub (y ⊓ z) (min (y i₁) (z i₂)))
      _ = ∑ i : ι,
            (|min (y i) (z i) - min (y i₁) (z i₂)| +
              |max (y i) (z i) - max (y i₁) (z i₂)|) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ add_comm _ _
      _ ≤ ∑ i : ι, (|y i - y i₁| + |z i - z i₂|) :=
        Finset.sum_le_sum fun i _ ↦ abs_min_add_abs_max_le (y i) (z i) (y i₁) (z i₂)
      _ = (∑ i : ι, |y i - y i₁|) + (∑ i : ι, |z i - z i₂|) := Finset.sum_add_distrib
      _ = l1Dispersion y + l1Dispersion z := by rw [hi₁, hi₂]
  · have _ : IsEmpty ι := not_nonempty_iff.mp hι
    simp

/-- Strict submodularity witness for `Real.l1Dispersion` on `Fin 2 → ℝ`: at `![1, 0]` and
`![0, 1]`, the join `![1, 1]` and meet `![0, 0]` have zero dispersion while each input has unit
dispersion. -/
theorem l1Dispersion_strict_submodular_fin_two :
    let x : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![0, 1]
    l1Dispersion (x ⊔ y) + l1Dispersion (x ⊓ y) < l1Dispersion x + l1Dispersion y := by
  intro x y
  rw [l1Dispersion_fin_two, l1Dispersion_fin_two, l1Dispersion_fin_two, l1Dispersion_fin_two]
  have hsup0 : (x ⊔ y) 0 = 1 := by simp [x, y]
  have hsup1 : (x ⊔ y) 1 = 1 := by simp [x, y]
  have hinf0 : (x ⊓ y) 0 = 0 := by simp [x, y]
  have hinf1 : (x ⊓ y) 1 = 0 := by simp [x, y]
  rw [hsup0, hsup1, hinf0, hinf1]
  norm_num [x, y]

end L1Dispersion

end Real
