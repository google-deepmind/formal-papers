/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.Position.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith

/-!
# Slope Characterizations and Convexity of Planar Caps and Cups

This module proves in Lean with standard axioms the slope characterizations, general-position weak
concavity/convexity equivalences, and convex position of planar caps and cups:

1. **All-triple and consecutive-triple slope characterizations**:
   `EuclideanSpace.isPlanarCap_iff_planarSlope`, `EuclideanSpace.isPlanarCup_iff_planarSlope`,
   `EuclideanSpace.isPlanarCap_iff_consecutive_planarSlope`,
   `EuclideanSpace.isPlanarCup_iff_consecutive_planarSlope`.
2. **Small-cardinality and general-position criteria**:
   `EuclideanSpace.isPlanarCap_of_card_le_two`, `EuclideanSpace.isPlanarCup_of_card_le_two`,
   `EuclideanSpace.isPlanarCap_iff_concaveOn_of_isInGeneralPositionSet`,
   `EuclideanSpace.isPlanarCup_iff_convexOn_of_isInGeneralPositionSet`.
3. **Convex position of planar caps and cups**:
   `EuclideanSpace.IsPlanarCap.isInConvexPositionSet`,
   `EuclideanSpace.IsPlanarCup.isInConvexPositionSet`,
   `EuclideanSpace.HasPlanarCap.hasPlanarNGon`, `EuclideanSpace.HasPlanarCup.hasPlanarNGon`,
   together with concrete planar cap and cup benchmark witnesses.

## Main declarations

* `EuclideanSpace.isPlanarCap_iff_planarSlope`, `EuclideanSpace.isPlanarCup_iff_planarSlope`
* `EuclideanSpace.isPlanarCap_iff_consecutive_planarSlope`,
  `EuclideanSpace.isPlanarCup_iff_consecutive_planarSlope`
* `EuclideanSpace.isPlanarCap_of_card_le_two`, `EuclideanSpace.isPlanarCup_of_card_le_two`
* `EuclideanSpace.isPlanarCap_iff_concaveOn_of_isInGeneralPositionSet`,
  `EuclideanSpace.isPlanarCup_iff_convexOn_of_isInGeneralPositionSet`
* `EuclideanSpace.IsPlanarCap.isInConvexPositionSet`,
  `EuclideanSpace.IsPlanarCup.isInConvexPositionSet`
* `EuclideanSpace.HasPlanarCap.hasPlanarNGon`, `EuclideanSpace.HasPlanarCup.hasPlanarNGon`
* `EuclideanSpace.planarCapFourExample`, `EuclideanSpace.isPlanarCap_planarCapFourExample`,
  `EuclideanSpace.planarCupFiveExample`, `EuclideanSpace.isPlanarCup_planarCupFiveExample`

## References

* Jineon Baek, *On the Erd\H{o}s-Tuza-Valtr Conjecture*, arXiv:2206.04260 (2022) (source
  licensed under CC BY 4.0).
-/

namespace EuclideanSpace

open Finset PaperLib.EuclideanSpace

section SlopeCharacterizations

private lemma strictConvexOn_univ_sq : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) :=
  (Even.strictConvexOn_pow (even_two : Even 2) (by decide : (2 : ℕ) ≠ 0))

private lemma strictConvexOn_univ_smul_sq {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ c * x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsq := strictConvexOn_univ_sq.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
  simp only [smul_eq_mul] at hsq ⊢
  nlinarith

private lemma concaveOn_univ_affine (a b : ℝ) : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ a * x + b) := by
  refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have hlin : a * (u * x + v * y) + b = u * (a * x + b) + v * (a * y + b) := by
    calc a * (u * x + v * y) + b = a * (u * x + v * y) + (u + v) * b := by rw [huv, one_mul]
      _ = u * (a * x + b) + v * (a * y + b) := by ring
  linarith

private lemma concaveOn_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, ConcaveOn ℝ Set.univ (g i)) :
    ConcaveOn ℝ Set.univ (fun x ↦ s.inf' hs (fun i ↦ g i x)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | cons i₀ s hi₀ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hg i₀ (Finset.mem_cons_self i₀ ∅)
    · have h1 : ConcaveOn ℝ Set.univ (g i₀) := hg i₀ (Finset.mem_cons_self i₀ s)
      have h2 : ConcaveOn ℝ Set.univ (fun x ↦ s.inf' hs' (fun i ↦ g i x)) :=
        ih hs' fun i hi ↦ hg i (Finset.mem_cons.mpr (Or.inr hi))
      have hfun : (fun x ↦ (Finset.cons i₀ s hi₀).inf' hs (fun i ↦ g i x)) =
          g i₀ ⊓ (fun x ↦ s.inf' hs' (fun i ↦ g i x)) := by
        ext x
        exact Finset.inf'_cons hs' _
      rw [hfun]
      exact h1.inf h2

private lemma consecutive_slopes_imply_all_triples {m : ℕ} {x y : Fin m → ℝ}
    (hx : StrictMono x)
    (hconsec : ∀ k : ℕ, (hk : k + 2 < m) →
      (y ⟨k + 2, hk⟩ - y ⟨k + 1, by omega⟩) / (x ⟨k + 2, hk⟩ - x ⟨k + 1, by omega⟩) <
        (y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩) / (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩)) :
    ∀ i j k : Fin m, i < j → j < k →
      (y k - y j) / (x k - x j) < (y j - y i) / (x j - x i) := by
  let sl (u v : Fin m) : ℝ := (y v - y u) / (x v - x u)
  have havg : ∀ u v w : Fin m, u < v → v < w → sl v w < sl u v →
      sl v w < sl u w ∧ sl u w < sl u v := by
    intro u v w huv hvw hsl
    have hxu : 0 < x v - x u := sub_pos.mpr (hx huv)
    have hxv : 0 < x w - x v := sub_pos.mpr (hx hvw)
    have hxw : 0 < x w - x u := sub_pos.mpr (hx (huv.trans hvw))
    dsimp [sl] at hsl ⊢
    rw [div_lt_div_iff₀ hxv hxu] at hsl
    constructor
    · rw [div_lt_div_iff₀ hxv hxw]
      nlinarith
    · rw [div_lt_div_iff₀ hxw hxu]
      nlinarith
  have hright : ∀ d : ℕ, ∀ i j : Fin m, i < j → j.val - i.val = d →
      ∀ (hjm : j.val - 1 < m) (him : i.val + 1 < m),
        sl ⟨j.val - 1, hjm⟩ j ≤ sl i j ∧ sl i j ≤ sl i ⟨i.val + 1, him⟩ := by
    intro d
    induction d with
    | zero =>
      intro i j hij hd
      exfalso
      have hij' : i.val < j.val := Fin.lt_def.mp hij
      omega
    | succ d ih =>
      intro i j hij hd hjm him
      have hi_lt : i.val < j.val := Fin.lt_def.mp hij
      have hj_lt : j.val < m := j.isLt
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have hij1 : j.val = i.val + 1 := by omega
        have h1 : (⟨j.val - 1, hjm⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
        have h2 : (⟨i.val + 1, him⟩ : Fin m) = j := Fin.ext hij1.symm
        rw [h1, h2]
        exact ⟨le_rfl, le_rfl⟩
      · let j' : Fin m := ⟨j.val - 1, hjm⟩
        have hj'val : j'.val = j.val - 1 := rfl
        have hij' : i < j' := Fin.lt_def.mpr (by rw [hj'val]; omega)
        have hj'j : j' < j := Fin.lt_def.mpr (by rw [hj'val]; omega)
        have hdj' : j'.val - i.val = d := by rw [hj'val]; omega
        obtain ⟨hL_ih, hR_ih⟩ := ih i j' hij' hdj' (by rw [hj'val]; omega) him
        have hc1 : sl j' j < sl ⟨j'.val - 1, by rw [hj'val]; omega⟩ j' := by
          have hk : (j.val - 2) + 2 < m := by omega
          have hstep := hconsec (j.val - 2) hk
          have heq0 : (⟨j.val - 2, by omega⟩ : Fin m) =
              ⟨j'.val - 1, by rw [hj'val]; omega⟩ :=
            Fin.ext (by dsimp only; rw [hj'val]; omega)
          have heq1 : (⟨j.val - 2 + 1, by omega⟩ : Fin m) = j' :=
            Fin.ext (by dsimp only; rw [hj'val]; omega)
          have heq2 : (⟨j.val - 2 + 2, hk⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
          dsimp only [sl]
          rw [heq0, heq1, heq2] at hstep
          exact hstep
        have hstep_ij : sl j' j < sl i j' := lt_of_lt_of_le hc1 hL_ih
        obtain ⟨hA, hB⟩ := havg i j' j hij' hj'j hstep_ij
        exact ⟨hA.le, hB.le.trans hR_ih⟩
  intro i j k hij hjk
  have hi_lt : i.val < j.val := Fin.lt_def.mp hij
  have hj_lt : j.val < k.val := Fin.lt_def.mp hjk
  have hk_lt : k.val < m := k.isLt
  have h1 := (hright (j.val - i.val) i j hij rfl (by omega) (by omega)).1
  have h2 := (hright (k.val - j.val) j k hjk rfl (by omega) (by omega)).2
  have hc : sl j ⟨j.val + 1, by omega⟩ < sl ⟨j.val - 1, by omega⟩ j := by
    have hk : (j.val - 1) + 2 < m := by omega
    have hstep := hconsec (j.val - 1) hk
    have heq1 : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
    have heq2 : (⟨j.val - 1 + 2, hk⟩ : Fin m) = ⟨j.val + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    dsimp only [sl]
    rw [heq1, heq2] at hstep
    exact hstep
  exact lt_of_le_of_lt h2 (lt_of_lt_of_le hc h1)

private lemma exists_strictConcaveOn_of_consecutive_slopes {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hinj : Set.InjOn (fun p ↦ p 0) (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hconsec : ∀ ⦃p⦄, p ∈ A → ∀ ⦃q⦄, q ∈ A → ∀ ⦃r⦄, r ∈ A →
      p 0 < q 0 → q 0 < r 0 →
      (∀ w ∈ A, ¬ (p 0 < w 0 ∧ w 0 < q 0)) →
      (∀ w ∈ A, ¬ (q 0 < w 0 ∧ w 0 < r 0)) →
      planarSlope q r < planarSlope p q) :
    ∃ f : ℝ → ℝ, StrictConcaveOn ℝ Set.univ f ∧ ∀ p ∈ A, p 1 = f (p 0) := by
  classical
  let X : Finset ℝ := A.image (fun p ↦ p 0)
  have hXcard : X.card = A.card := Finset.card_image_of_injOn hinj
  let eX : Fin A.card ≃o X := X.orderIsoOfFin hXcard
  have hex_pt : ∀ i : Fin A.card, ∃ p ∈ A, p 0 = (eX i).val := fun i ↦
    Finset.mem_image.mp (eX i).property
  choose pt hpt_mem hpt_x using hex_pt
  have hpt_surj : ∀ p ∈ A, ∃ i : Fin A.card, pt i = p := by
    intro p hp
    have hpX : p 0 ∈ X := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    let i : Fin A.card := eX.symm ⟨p 0, hpX⟩
    refine ⟨i, hinj (hpt_mem i) hp ?_⟩
    change (pt i) 0 = p 0
    rw [hpt_x i]
    change (eX (eX.symm ⟨p 0, hpX⟩)).val = p 0
    simp
  let x : Fin A.card → ℝ := fun i ↦ pt i 0
  let y : Fin A.card → ℝ := fun i ↦ pt i 1
  have hx_mono : StrictMono x := by
    intro i j hij
    dsimp [x]
    rw [hpt_x i, hpt_x j]
    exact eX.strictMono hij
  have hx_adj : ∀ k : ℕ, (hk : k + 1 < A.card) → ∀ w ∈ A,
      ¬ (x ⟨k, by omega⟩ < w 0 ∧ w 0 < x ⟨k + 1, hk⟩) := by
    intro k hk w hw ⟨hw1, hw2⟩
    rcases hpt_surj w hw with ⟨idx, rfl⟩
    have h1 : k < idx.val := Fin.lt_def.mp (hx_mono.lt_iff_lt.mp hw1)
    have h2 : idx.val < k + 1 := Fin.lt_def.mp (hx_mono.lt_iff_lt.mp hw2)
    omega
  have hconsec_idx : ∀ k : ℕ, (hk : k + 2 < A.card) →
      (y ⟨k + 2, hk⟩ - y ⟨k + 1, by omega⟩) / (x ⟨k + 2, hk⟩ - x ⟨k + 1, by omega⟩) <
        (y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩) / (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩) := by
    intro k hk
    exact hconsec (hpt_mem ⟨k, by omega⟩) (hpt_mem ⟨k + 1, by omega⟩) (hpt_mem ⟨k + 2, hk⟩)
      (hx_mono (Fin.lt_def.mpr (by dsimp; omega)))
      (hx_mono (Fin.lt_def.mpr (by dsimp; omega)))
      (hx_adj k (by omega)) (hx_adj (k + 1) hk)
  by_cases hcard0 : A.card = 0
  · refine ⟨fun t ↦ -(t ^ 2), strictConvexOn_univ_sq.neg, fun p hp ↦ ?_⟩
    exact False.elim (Finset.notMem_empty p (Finset.card_eq_zero.mp hcard0 ▸ hp))
  by_cases hcard1 : A.card = 1
  · rcases Finset.card_eq_one.mp hcard1 with ⟨p₀, hAeq⟩
    refine ⟨fun t ↦ p₀ 1 + p₀ 0 ^ 2 - t ^ 2, ?_, fun p hp ↦ ?_⟩
    · have hconst : ConcaveOn ℝ Set.univ (fun _ : ℝ ↦ p₀ 1 + p₀ 0 ^ 2) :=
        concaveOn_const (p₀ 1 + p₀ 0 ^ 2) convex_univ
      exact hconst.sub_strictConvexOn strictConvexOn_univ_sq
    · rw [hAeq, Finset.mem_singleton] at hp
      subst hp
      ring
  · have hm2 : 2 ≤ A.card := by omega
    let K : Finset (Fin A.card) := Finset.univ.filter fun k : Fin A.card ↦ k.val + 2 < A.card
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, (hk : k + 2 < A.card) →
        ε * (x ⟨k + 2, hk⟩ - x ⟨k, by omega⟩) <
          (y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩) / (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩) -
            (y ⟨k + 2, hk⟩ - y ⟨k + 1, by omega⟩) /
              (x ⟨k + 2, hk⟩ - x ⟨k + 1, by omega⟩) := by
      rcases K.eq_empty_or_nonempty with hKemp | hKne
      · refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
        exfalso
        have hmemK : (⟨k, by omega⟩ : Fin A.card) ∈ K :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        rw [hKemp] at hmemK
        exact Finset.notMem_empty _ hmemK
      · let ratio (k : Fin A.card) : ℝ :=
          if hk : k.val + 2 < A.card then
            ((y ⟨k.val + 1, by omega⟩ - y k) / (x ⟨k.val + 1, by omega⟩ - x k) -
              (y ⟨k.val + 2, hk⟩ - y ⟨k.val + 1, by omega⟩) /
                (x ⟨k.val + 2, hk⟩ - x ⟨k.val + 1, by omega⟩)) /
              (x ⟨k.val + 2, hk⟩ - x k)
          else 1
        have hratio_pos : ∀ k ∈ K, 0 < ratio k := by
          intro k hkK
          have hk : k.val + 2 < A.card := (Finset.mem_filter.mp hkK).2
          dsimp only [ratio]
          rw [dite_eq_left hk]
          have hnum : 0 <
              (y ⟨k.val + 1, by omega⟩ - y k) / (x ⟨k.val + 1, by omega⟩ - x k) -
              (y ⟨k.val + 2, hk⟩ - y ⟨k.val + 1, by omega⟩) /
                (x ⟨k.val + 2, hk⟩ - x ⟨k.val + 1, by omega⟩) :=
            sub_pos.mpr (hconsec_idx k.val hk)
          have hk_lt : k < ⟨k.val + 2, hk⟩ := Fin.lt_def.mpr (by dsimp; omega)
          have hden : 0 < x ⟨k.val + 2, hk⟩ - x k := sub_pos.mpr (hx_mono hk_lt)
          exact div_pos hnum hden
        let μ := K.inf' hKne ratio
        have hμ_pos : 0 < μ := (Finset.lt_inf'_iff hKne).mpr hratio_pos
        refine ⟨μ / 2, half_pos hμ_pos, fun k hk ↦ ?_⟩
        let kf : Fin A.card := ⟨k, by omega⟩
        have hkfK : kf ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        have hle : μ ≤ ratio kf := Finset.inf'_le ratio hkfK
        have hlt : μ / 2 < ratio kf := lt_of_lt_of_le (half_lt_self hμ_pos) hle
        change μ / 2 < if hk' : kf.val + 2 < A.card then _ else 1 at hlt
        simp only [kf, hk, ↓reduceDIte] at hlt
        have hkf_lt : kf < ⟨k + 2, hk⟩ := Fin.lt_def.mpr (by dsimp [kf]; omega)
        have hden : 0 < x ⟨k + 2, hk⟩ - x ⟨k, by omega⟩ := sub_pos.mpr (hx_mono hkf_lt)
        exact (lt_div_iff₀ hden).mp hlt
    rcases hex_eps with ⟨ε, hε_pos, hε_bound⟩
    let y' : Fin A.card → ℝ := fun i ↦ y i + ε * x i ^ 2
    have hsl_shift : ∀ i j : Fin A.card, i < j →
        (y' j - y' i) / (x j - x i) =
          (y j - y i) / (x j - x i) + ε * (x i + x j) := by
      intro i j hij
      have hne : x j - x i ≠ 0 := sub_ne_zero.mpr (hx_mono hij).ne'
      dsimp [y']
      field_simp [hne]
      ring
    have hconsec' : ∀ k : ℕ, (hk : k + 2 < A.card) →
        (y' ⟨k + 2, hk⟩ - y' ⟨k + 1, by omega⟩) / (x ⟨k + 2, hk⟩ - x ⟨k + 1, by omega⟩) <
          (y' ⟨k + 1, by omega⟩ - y' ⟨k, by omega⟩) /
            (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩) := by
      intro k hk
      have hlt1 : (⟨k + 1, by omega⟩ : Fin A.card) < ⟨k + 2, hk⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hlt0 : (⟨k, by omega⟩ : Fin A.card) < ⟨k + 1, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      rw [hsl_shift ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ hlt1,
        hsl_shift ⟨k, by omega⟩ ⟨k + 1, by omega⟩ hlt0]
      linarith [hε_bound k hk]
    have hall' := consecutive_slopes_imply_all_triples hx_mono hconsec'
    let J : Finset (Fin (A.card - 1)) := Finset.univ
    have hJne : J.Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    let s' (j : Fin (A.card - 1)) : ℝ :=
      (y' ⟨j.val + 1, by have := j.isLt; omega⟩ - y' ⟨j.val, by have := j.isLt; omega⟩) /
        (x ⟨j.val + 1, by have := j.isLt; omega⟩ - x ⟨j.val, by have := j.isLt; omega⟩)
    let L (j : Fin (A.card - 1)) (t : ℝ) : ℝ :=
      s' j * t + (y' ⟨j.val, by have := j.isLt; omega⟩ -
        s' j * x ⟨j.val, by have := j.isLt; omega⟩)
    let h (t : ℝ) : ℝ := J.inf' hJne (fun j ↦ L j t)
    have hh_conc : ConcaveOn ℝ Set.univ h :=
      concaveOn_finset_inf' J hJne L fun j _ ↦ concaveOn_univ_affine _ _
    have hL_ge : ∀ (i : Fin A.card) (j : Fin (A.card - 1)), y' i ≤ L j (x i) := by
      intro i j
      have hj_lt := j.isLt
      have hjj1 : (⟨j.val, by omega⟩ : Fin A.card) < ⟨j.val + 1, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hL_eq : L j (x i) =
          y' ⟨j.val, by omega⟩ + s' j * (x i - x ⟨j.val, by omega⟩) := by
        dsimp [L]; ring
      have hL_eq1 : L j (x i) =
          y' ⟨j.val + 1, by omega⟩ + s' j * (x i - x ⟨j.val + 1, by omega⟩) := by
        have hne : x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩ ≠ 0 :=
          sub_ne_zero.mpr (hx_mono hjj1).ne'
        dsimp [L, s']
        field_simp [hne]
        ring
      by_cases hij : i.val < j.val
      · have hij' : i < ⟨j.val, by omega⟩ := Fin.lt_def.mpr hij
        have hsl_lt : s' j < (y' ⟨j.val, by omega⟩ - y' i) / (x ⟨j.val, by omega⟩ - x i) :=
          hall' i ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ hij' hjj1
        have hdx : 0 < x ⟨j.val, by omega⟩ - x i := sub_pos.mpr (hx_mono hij')
        have hmul := (lt_div_iff₀ hdx).mp hsl_lt
        rw [hL_eq]
        linarith
      · by_cases hij0 : i.val = j.val
        · have heq : i = ⟨j.val, by omega⟩ := Fin.ext hij0
          rw [hL_eq, heq, sub_self, mul_zero, add_zero]
        · by_cases hij1 : i.val = j.val + 1
          · have heq : i = ⟨j.val + 1, by omega⟩ := Fin.ext hij1
            rw [hL_eq1, heq, sub_self, mul_zero, add_zero]
          · have hij_gt : j.val + 1 < i.val := by omega
            have hij' : (⟨j.val + 1, by omega⟩ : Fin A.card) < i := Fin.lt_def.mpr hij_gt
            have hsl_lt :
                (y' i - y' ⟨j.val + 1, by omega⟩) / (x i - x ⟨j.val + 1, by omega⟩) < s' j :=
              hall' ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ i hjj1 hij'
            have hdx : 0 < x i - x ⟨j.val + 1, by omega⟩ := sub_pos.mpr (hx_mono hij')
            have hmul := (div_lt_iff₀ hdx).mp hsl_lt
            rw [hL_eq1]
            linarith
    have hh_interp : ∀ i : Fin A.card, h (x i) = y' i := by
      intro i
      refine le_antisymm ?_ (Finset.le_inf' hJne (fun j ↦ L j (x i)) fun j _ ↦ hL_ge i j)
      by_cases hi_lt : i.val < A.card - 1
      · let j₀ : Fin (A.card - 1) := ⟨i.val, hi_lt⟩
        have hj₀_eq : L j₀ (x i) = y' i := by
          have heq : (⟨j₀.val, by omega⟩ : Fin A.card) = i := Fin.ext rfl
          dsimp [L]
          rw [heq]
          ring
        exact (Finset.inf'_le (fun j ↦ L j (x i)) (Finset.mem_univ j₀)).trans hj₀_eq.le
      · have hi_isLt := i.isLt
        have hi_last : i.val = A.card - 1 := by omega
        let j₀ : Fin (A.card - 1) := ⟨A.card - 2, by omega⟩
        have hj₀_eq : L j₀ (x i) = y' i := by
          have hj₀_lt : (⟨j₀.val, by dsimp [j₀]; omega⟩ : Fin A.card) <
              ⟨j₀.val + 1, by dsimp [j₀]; omega⟩ :=
            Fin.lt_def.mpr (by dsimp [j₀]; omega)
          have hne : x ⟨j₀.val + 1, by dsimp [j₀]; omega⟩ -
              x ⟨j₀.val, by dsimp [j₀]; omega⟩ ≠ 0 :=
            sub_ne_zero.mpr (hx_mono hj₀_lt).ne'
          have heq : (⟨j₀.val + 1, by dsimp [j₀]; omega⟩ : Fin A.card) = i :=
            Fin.ext (by dsimp [j₀]; omega)
          have hL1 : L j₀ (x i) =
              y' ⟨j₀.val + 1, by dsimp [j₀]; omega⟩ +
                s' j₀ * (x i - x ⟨j₀.val + 1, by dsimp [j₀]; omega⟩) := by
            dsimp [L, s']
            field_simp [hne]
            ring
          rw [hL1, heq, sub_self, mul_zero, add_zero]
        exact (Finset.inf'_le (fun j ↦ L j (x i)) (Finset.mem_univ j₀)).trans hj₀_eq.le
    have hsq_eps : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ ε * t ^ 2) :=
      strictConvexOn_univ_smul_sq hε_pos
    refine ⟨fun t ↦ h t - ε * t ^ 2, hh_conc.sub_strictConvexOn hsq_eps, fun p hp ↦ ?_⟩
    rcases hpt_surj p hp with ⟨i, rfl⟩
    change y i = h (x i) - ε * x i ^ 2
    rw [hh_interp i]
    dsimp [y']
    ring

/-- **All-triple slope characterization of planar caps**: `A` is a planar `a`-cap if and only if
`A.card = a`, `p ↦ p 0` is injective on `A`, and `planarSlope q r < planarSlope p q` for all
`p, q, r ∈ A` with `p 0 < q 0 < r 0`. -/
public theorem isPlanarCap_iff_planarSlope {a : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarCap a A ↔
      A.card = a ∧
      Set.InjOn (fun p ↦ p 0) (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ ⦃p⦄, p ∈ A → ∀ ⦃q⦄, q ∈ A → ∀ ⦃r⦄, r ∈ A →
        p 0 < q 0 → q 0 < r 0 → planarSlope q r < planarSlope p q := by
  constructor
  · intro hA
    refine ⟨hA.1, hA.injOn_coord_zero, ?_⟩
    rcases hA with ⟨-, f, hf, hgraph⟩
    intro p hp q hq r hr hpq hqr
    rw [planarSlope_def, planarSlope_def, hgraph p hp, hgraph q hq, hgraph r hr]
    exact hf.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) hpq hqr
  · rintro ⟨hcard, hinj, hslopes⟩
    refine ⟨hcard, exists_strictConcaveOn_of_consecutive_slopes hinj ?_⟩
    intro p hp q hq r hr hpq hqr _ _
    exact hslopes hp hq hr hpq hqr

/-- **All-triple slope characterization of planar cups**: `B` is a planar `b`-cup if and only if
`B.card = b`, `p ↦ p 0` is injective on `B`, and `planarSlope p q < planarSlope q r` for all
`p, q, r ∈ B` with `p 0 < q 0 < r 0`. -/
public theorem isPlanarCup_iff_planarSlope {b : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarCup b B ↔
      B.card = b ∧
      Set.InjOn (fun p ↦ p 0) (B : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ ⦃p⦄, p ∈ B → ∀ ⦃q⦄, q ∈ B → ∀ ⦃r⦄, r ∈ B →
        p 0 < q 0 → q 0 < r 0 → planarSlope p q < planarSlope q r := by
  rw [isPlanarCup_iff_isPlanarCap_planarReflectY, isPlanarCap_iff_planarSlope]
  simp only [Finset.card_map, Finset.mem_map, Equiv.toEmbedding_apply, LinearEquiv.coe_toEquiv]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hinj, hsl⟩
    refine ⟨fun p hp q hq hpq0 ↦ planarReflectY.injective
      (hinj (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p, hp, rfl⟩))
        (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨q, hq, rfl⟩)) hpq0), ?_⟩
    intro p hp q hq r hr hpq hqr
    have h := hsl ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩ hpq hqr
    simp only [planarSlope_planarReflectY, neg_lt_neg_iff] at h
    exact h
  · rintro ⟨hinj, hsl⟩
    refine ⟨?_, ?_⟩
    · rintro _ hp _ hq hpq0
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hp) with ⟨p, hpB, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hq) with ⟨q, hqB, rfl⟩
      congr 1
      exact hinj hpB hqB hpq0
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hqr
      simp only [planarReflectY_apply_zero] at hpq hqr
      simp only [planarSlope_planarReflectY, neg_lt_neg_iff]
      exact hsl hp hq hr hpq hqr

/-- **Consecutive-triple slope characterization of planar caps**: `A` is a planar `a`-cap if and
only if `A.card = a`, `p ↦ p 0` is injective on `A`, and `planarSlope q r < planarSlope p q` holds
for all consecutive triples `p, q, r ∈ A` along increasing `· 0` order. -/
public theorem isPlanarCap_iff_consecutive_planarSlope {a : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarCap a A ↔
      A.card = a ∧
      Set.InjOn (fun p ↦ p 0) (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ ⦃p⦄, p ∈ A → ∀ ⦃q⦄, q ∈ A → ∀ ⦃r⦄, r ∈ A →
        p 0 < q 0 → q 0 < r 0 →
        (∀ w ∈ A, ¬ (p 0 < w 0 ∧ w 0 < q 0)) →
        (∀ w ∈ A, ¬ (q 0 < w 0 ∧ w 0 < r 0)) →
        planarSlope q r < planarSlope p q := by
  rw [isPlanarCap_iff_planarSlope]
  refine and_congr_right fun hcard ↦ and_congr_right fun hinj ↦ ?_
  constructor
  · intro hall p hp q hq r hr hpq hqr _ _
    exact hall hp hq hr hpq hqr
  · intro hconsec
    have hcap : IsPlanarCap a A :=
      ⟨hcard, exists_strictConcaveOn_of_consecutive_slopes hinj hconsec⟩
    exact (isPlanarCap_iff_planarSlope.mp hcap).2.2

/-- **Consecutive-triple slope characterization of planar cups**: `B` is a planar `b`-cup if and
only if `B.card = b`, `p ↦ p 0` is injective on `B`, and `planarSlope p q < planarSlope q r` holds
for all consecutive triples `p, q, r ∈ B` along increasing `· 0` order. -/
public theorem isPlanarCup_iff_consecutive_planarSlope {b : ℕ}
    {B : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarCup b B ↔
      B.card = b ∧
      Set.InjOn (fun p ↦ p 0) (B : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ ⦃p⦄, p ∈ B → ∀ ⦃q⦄, q ∈ B → ∀ ⦃r⦄, r ∈ B →
        p 0 < q 0 → q 0 < r 0 →
        (∀ w ∈ B, ¬ (p 0 < w 0 ∧ w 0 < q 0)) →
        (∀ w ∈ B, ¬ (q 0 < w 0 ∧ w 0 < r 0)) →
        planarSlope p q < planarSlope q r := by
  rw [isPlanarCup_iff_isPlanarCap_planarReflectY, isPlanarCap_iff_consecutive_planarSlope]
  simp only [Finset.card_map, Finset.mem_map, Equiv.toEmbedding_apply, LinearEquiv.coe_toEquiv]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hinj, hsl⟩
    refine ⟨fun p hp q hq hpq0 ↦ planarReflectY.injective
      (hinj (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p, hp, rfl⟩))
        (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨q, hq, rfl⟩)) hpq0), ?_⟩
    intro p hp q hq r hr hpq hqr hadj1 hadj2
    have h := hsl ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩ hpq hqr
      (by rintro _ ⟨w, hw, rfl⟩; exact hadj1 w hw)
      (by rintro _ ⟨w, hw, rfl⟩; exact hadj2 w hw)
    simpa only [planarSlope_planarReflectY, neg_lt_neg_iff] using h
  · rintro ⟨hinj, hsl⟩
    refine ⟨?_, ?_⟩
    · rintro _ hp _ hq hpq0
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hp) with ⟨p, hpB, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hq) with ⟨q, hqB, rfl⟩
      congr 1
      exact hinj hpB hqB hpq0
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hqr hadj1 hadj2
      simp only [planarReflectY_apply_zero] at hpq hqr
      simp only [planarSlope_planarReflectY, neg_lt_neg_iff]
      exact hsl hp hq hr hpq hqr
        (fun w hw ↦ hadj1 (planarReflectY w) ⟨w, hw, rfl⟩)
        (fun w hw ↦ hadj2 (planarReflectY w) ⟨w, hw, rfl⟩)

/-- Every planar set of cardinality `a` with injective first coordinate and `a ≤ 2` is a planar
`a`-cap. -/
public theorem isPlanarCap_of_card_le_two {a : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : A.card = a) (ha : a ≤ 2)
    (hinj : Set.InjOn (fun p ↦ p 0) (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsPlanarCap a A := by
  rw [isPlanarCap_iff_planarSlope]
  refine ⟨hcard, hinj, fun p hp q hq r hr hpq hqr ↦ ?_⟩
  exfalso
  have hpq_ne : p ≠ q := fun h ↦ hpq.ne (congr_arg (fun z ↦ z 0) h)
  have hqr_ne : q ≠ r := fun h ↦ hqr.ne (congr_arg (fun z ↦ z 0) h)
  have hpr_ne : p ≠ r := fun h ↦ (hpq.trans hqr).ne (congr_arg (fun z ↦ z 0) h)
  have hsub : ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ A := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h3 : ({p, q, r} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
    classical
    rw [Finset.card_insert_of_notMem (by simp [hpq_ne, hpr_ne]),
      Finset.card_insert_of_notMem (by simp [hqr_ne]), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  omega

/-- Every planar set of cardinality `b` with injective first coordinate and `b ≤ 2` is a planar
`b`-cup. -/
public theorem isPlanarCup_of_card_le_two {b : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : B.card = b) (hb : b ≤ 2)
    (hinj : Set.InjOn (fun p ↦ p 0) (B : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsPlanarCup b B := by
  rw [isPlanarCup_iff_isPlanarCap_planarReflectY]
  refine isPlanarCap_of_card_le_two (by simp [hcard]) hb ?_
  rintro _ hp _ hq hpq0
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hp) with ⟨p, hpB, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hq) with ⟨q, hqB, rfl⟩
  congr 1
  exact hinj hpB hqB hpq0

/-- On any general-position planar set `A`, `IsPlanarCap a A` is equivalent to lying on the graph
of a weakly concave function `f : ℝ → ℝ`. -/
public theorem isPlanarCap_iff_concaveOn_of_isInGeneralPositionSet {a : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hgp : IsInGeneralPositionSet A) :
    IsPlanarCap a A ↔
      A.card = a ∧ ∃ f : ℝ → ℝ, ConcaveOn ℝ Set.univ f ∧ ∀ p ∈ A, p 1 = f (p 0) := by
  constructor
  · rintro ⟨hcard, f, hf, hgraph⟩
    exact ⟨hcard, f, hf.concaveOn, hgraph⟩
  · rintro ⟨hcard, f, hf, hgraph⟩
    have hinj : Set.InjOn (fun p ↦ p 0) (A : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro p hp q hq hpq0
      dsimp only at hpq0
      ext i
      fin_cases i
      · exact hpq0
      · change p 1 = q 1
        rw [hgraph p hp, hgraph q hq, hpq0]
    rw [isPlanarCap_iff_planarSlope]
    refine ⟨hcard, hinj, fun p hp q hq r hr hpq hqr ↦ ?_⟩
    have hle : planarSlope q r ≤ planarSlope p q := by
      rw [planarSlope_def, planarSlope_def, hgraph p hp, hgraph q hq, hgraph r hr]
      exact hf.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) hpq hqr
    have hpq_ne : p ≠ q := fun h ↦ hpq.ne (congr_arg (fun z ↦ z 0) h)
    have hqr_ne : q ≠ r := fun h ↦ hqr.ne (congr_arg (fun z ↦ z 0) h)
    have hpr_ne : p ≠ r := fun h ↦ (hpq.trans hqr).ne (congr_arg (fun z ↦ z 0) h)
    let s : Finset (EuclideanSpace ℝ (Fin 2)) := {p, q, r}
    have hsA : s ⊆ A := by
      intro z hz
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hscard : s.card ≤ 3 := Finset.card_le_three
    have haf_s := isInGeneralPositionSet_iff.mp hgp s hsA hscard
    let emb : Fin 3 ↪ s :=
      ⟨![⟨p, by simp [s]⟩, ⟨q, by simp [s]⟩, ⟨r, by simp [s]⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all⟩
    have haf3 : AffineIndependent ℝ ![p, q, r] := by
      have hcomp : ((↑) : s → EuclideanSpace ℝ (Fin 2)) ∘ emb = ![p, q, r] := by
        ext i k
        fin_cases i <;> rfl
      simpa [hcomp] using haf_s.comp_embedding emb
    have hne := (affineIndependent_three_iff_planarSlope_ne hpq hqr).mp haf3
    exact lt_of_le_of_ne hle hne.symm

/-- On any general-position planar set `B`, `IsPlanarCup b B` is equivalent to lying on the graph
of a weakly convex function `f : ℝ → ℝ`. -/
public theorem isPlanarCup_iff_convexOn_of_isInGeneralPositionSet {b : ℕ}
    {B : Finset (EuclideanSpace ℝ (Fin 2))} (hgp : IsInGeneralPositionSet B) :
    IsPlanarCup b B ↔
      B.card = b ∧ ∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧ ∀ p ∈ B, p 1 = f (p 0) := by
  have hgp' : IsInGeneralPositionSet (B.map planarReflectY.toEquiv.toEmbedding) :=
    (isInGeneralPositionSet_map_affineEquiv_iff planarReflectY.toAffineEquiv B).mpr hgp
  rw [isPlanarCup_iff_isPlanarCap_planarReflectY,
    isPlanarCap_iff_concaveOn_of_isInGeneralPositionSet hgp']
  simp only [Finset.card_map, Finset.mem_map, Equiv.toEmbedding_apply, LinearEquiv.coe_toEquiv]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨f, hf, hgraph⟩
    refine ⟨-f, hf.neg, fun p hp ↦ ?_⟩
    have h := hgraph (planarReflectY p) ⟨p, hp, rfl⟩
    simp only [planarReflectY_apply_zero, planarReflectY_apply_one] at h
    simp [← h]
  · rintro ⟨f, hf, hgraph⟩
    refine ⟨-f, hf.neg, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    simp [hgraph p hp]

/-- Every planar cap is in convex position. -/
public theorem IsPlanarCap.isInConvexPositionSet {a : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : IsPlanarCap a A) :
    IsInConvexPositionSet A := by
  classical
  have hinj := hA.injOn_coord_zero
  rcases hA with ⟨-, f, hf, hgraph⟩
  rw [isInConvexPositionSet_iff_notMem_convexHull_erase]
  intro q hq hmem
  rcases Finset.mem_convexHull'.mp hmem with ⟨w, hw0, hwsum, hwvec⟩
  have hq0 : ∑ z ∈ A.erase q, w z * z 0 = q 0 := by
    have h0 := congr_fun (congr_arg WithLp.ofLp hwvec) 0
    simpa [Finset.sum_apply] using h0
  have hq1 : ∑ z ∈ A.erase q, w z * f (z 0) = f (q 0) := by
    have h1 := congr_fun (congr_arg WithLp.ofLp hwvec) 1
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] at h1
    calc ∑ z ∈ A.erase q, w z * f (z 0)
        = ∑ z ∈ A.erase q, w z * z 1 :=
          Finset.sum_congr rfl fun z hz ↦ by rw [hgraph z (Finset.mem_of_mem_erase hz)]
      _ = q 1 := h1
      _ = f (q 0) := hgraph q hq
  have heq_jensen : f (∑ z ∈ A.erase q, w z • z 0) = ∑ z ∈ A.erase q, w z • f (z 0) := by
    simpa [smul_eq_mul, hq0] using hq1.symm
  have hall_eq := (hf.map_sum_eq_iff_of_nonneg hw0 hwsum (fun _ _ ↦ Set.mem_univ _)).mp heq_jensen
  have hex_pos : ∃ z ∈ A.erase q, w z ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have h0 : ∑ z ∈ A.erase q, w z = 0 := Finset.sum_eq_zero hall0
    linarith
  rcases hex_pos with ⟨z₀, hz₀, hwz₀⟩
  have hz₀0 : z₀ 0 = q 0 := by
    have hsum_z₀ : ∑ z ∈ A.erase q, w z * z 0 = z₀ 0 := by
      calc ∑ z ∈ A.erase q, w z * z 0
          = ∑ z ∈ A.erase q, w z * z₀ 0 := by
            refine Finset.sum_congr rfl fun z hz ↦ ?_
            by_cases hwz : w z = 0
            · simp [hwz]
            · rw [hall_eq hz hwz hz₀ hwz₀]
        _ = (∑ z ∈ A.erase q, w z) * z₀ 0 := (Finset.sum_mul _ _ _).symm
        _ = z₀ 0 := by rw [hwsum, one_mul]
    linarith
  have hzq : z₀ = q := hinj (Finset.mem_of_mem_erase hz₀) hq hz₀0
  exact (Finset.mem_erase.mp hz₀).1 hzq

/-- Every planar cup is in convex position. -/
public theorem IsPlanarCup.isInConvexPositionSet {b : ℕ} {B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hB : IsPlanarCup b B) :
    IsInConvexPositionSet B :=
  (isInConvexPositionSet_map_affineEquiv_iff planarReflectY.toAffineEquiv B).mp
    (isPlanarCup_iff_isPlanarCap_planarReflectY.mp hB).isInConvexPositionSet

/-- Every planar `n`-cap in `P` witnesses a convex `n`-gon in `P`. -/
public theorem HasPlanarCap.hasPlanarNGon {n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : HasPlanarCap n P) :
    HasPlanarNGon n P := by
  rcases h with ⟨A, hAP, hA⟩
  exact ⟨A, hAP, hA.1, hA.isInConvexPositionSet⟩

/-- Every planar `n`-cup in `P` witnesses a convex `n`-gon in `P`. -/
public theorem HasPlanarCup.hasPlanarNGon {n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : HasPlanarCup n P) :
    HasPlanarNGon n P := by
  rcases h with ⟨B, hBP, hB⟩
  exact ⟨B, hBP, hB.1, hB.isInConvexPositionSet⟩

end SlopeCharacterizations

section CapCupBenchmarks

private lemma toLp2_ne_of_ne_zero {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) :
    (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![x₂, y₂] :=
  fun heq ↦ h (congr_fun (congr_arg WithLp.ofLp heq) 0)

/-- Concrete `4`-element planar cap `{(-1, 0), (0, 3), (1, 4), (3, 2)}` with consecutive slopes
`3 > 1 > -1`. -/
@[expose] public noncomputable def planarCapFourExample : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![1, 4], WithLp.toLp 2 ![3, 2]}

/-- `EuclideanSpace.planarCapFourExample` is a planar `4`-cap. -/
public theorem isPlanarCap_planarCapFourExample :
    IsPlanarCap 4 planarCapFourExample := by
  classical
  have hcard : planarCapFourExample.card = 4 := by
    dsimp [planarCapFourExample]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr (toLp2_ne_of_ne_zero (by norm_num))
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> exact toLp2_ne_of_ne_zero (by norm_num) h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> exact toLp2_ne_of_ne_zero (by norm_num) h
  rw [isPlanarCap_iff_planarSlope]
  refine ⟨hcard, ?_, ?_⟩
  · intro p hp q hq hpq0
    dsimp only at hpq0
    simp only [planarCapFourExample, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; norm_num at hpq0)
  · intro p hp q hq r hr hpq hqr
    simp only [planarCapFourExample, Finset.mem_insert, Finset.mem_singleton] at hp hq hr
    change (p.ofLp 0 < q.ofLp 0) at hpq
    change (q.ofLp 0 < r.ofLp 0) at hqr
    rcases hp with rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl
    all_goals
      simp only [Matrix.cons_val_zero] at hpq hqr
      first
      | (exfalso; linarith)
      | norm_num [planarSlope_def]

/-- Concrete `5`-element planar cup `{(0, 3), (1, 0), (2, -1), (3, 0), (4, 3)}` on
`(x - 2)^2 - 1`. -/
@[expose] public noncomputable def planarCupFiveExample : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, -1],
    WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![4, 3]}

/-- `EuclideanSpace.planarCupFiveExample` is a planar `5`-cup. -/
public theorem isPlanarCup_planarCupFiveExample :
    IsPlanarCup 5 planarCupFiveExample := by
  classical
  have hcard : planarCupFiveExample.card = 5 := by
    dsimp [planarCupFiveExample]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr (toLp2_ne_of_ne_zero (by norm_num))
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> exact toLp2_ne_of_ne_zero (by norm_num) h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> exact toLp2_ne_of_ne_zero (by norm_num) h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h) <;> exact toLp2_ne_of_ne_zero (by norm_num) h
  refine ⟨hcard, fun t ↦ (t - 2) ^ 2 - 1, ⟨convex_univ, ?_⟩, fun p hp ↦ ?_⟩
  · intro x _ y _ hxy a b ha hb hab
    have hxy2 : x - 2 ≠ y - 2 := fun h ↦ hxy (by linarith)
    have hsq := strictConvexOn_univ_sq.2 (Set.mem_univ (x - 2)) (Set.mem_univ (y - 2))
      hxy2 ha hb hab
    have hsub : a * x + b * y - 2 = a * (x - 2) + b * (y - 2) := by
      calc a * x + b * y - 2 = a * x + b * y - (a + b) * 2 := by rw [hab, one_mul]
        _ = a * (x - 2) + b * (y - 2) := by ring
    simp only [smul_eq_mul] at hsq ⊢
    rw [hsub]
    linarith
  · simp only [planarCupFiveExample, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

end CapCupBenchmarks

end EuclideanSpace
