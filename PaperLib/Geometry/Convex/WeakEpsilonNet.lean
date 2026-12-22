module

public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Convex.Tverberg
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.Analysis.Matrix.Polar
import TauCeti.Analysis.Matrix.PosDef

/-!
# Bárány's Selection Lemma, Weak $\varepsilon$-Nets, and Quantitative Ellipsoid/Diameter Variants

This module formalizes Bárány's first selection lemma, the Alon–Bárány–Füredi–Kleitman (1992)
weak $\varepsilon$-net theorem for convex sets, the positive-definite parametrization of Euclidean
ellipsoids with Minkowski's determinant concavity, and the quantitative weak $\varepsilon$-net
theorems for ellipsoids of prescribed volume (Jung–Naszódi 2022) and convex sets of prescribed
diameter (Soberón 2016).

## Main declarations

- **Bárány's first selection lemma**: `Convex.barany_first_selection` proves that every finite
  family `p : Fin m → E` (`1 ≤ m`) in a `D`-dimensional real vector space has a point
  `q ∈ convexHull ℝ (Set.range p)` lying in the convex hulls of at least
  `((m - 1) / (D + 1) + 1).choose (D + 1)` index `(D + 1)`-subsets.
- **Classical weak $\varepsilon$-net theorem for points**: `Convex.exists_weak_eps_net_points`
  constructs a transversal `T` of size bounded solely by `D` and `ε` inside `convexHull ℝ P`
  meeting every convex set of total weight at least `ε`.
- **Positive-definite ellipsoid parametrization and Minkowski determinant concavity**:
  `Convex.det_posDef_convexCombo_ge` establishes that convex combinations of real positive-definite
  `d × d` matrices (`1 ≤ d`) of determinant at least `c > 0` remain positive definite with
  determinant at least `c`; `Convex.isEllipsoid_iff_exists_posDef` characterizes Euclidean
  ellipsoids as translates of positive-definite linear images of the unit closed ball together with
  the exact volume formula `volume E = ENNReal.ofReal Q.det * volume (Metric.closedBall 0 1)`.
- **Quantitative weak $\varepsilon$-net theorem for ellipsoids**:
  `Convex.exists_weak_eps_net_ellipsoid` constructs a finite family of volume-`v` ellipsoids of
  cardinality bounded solely by `d` and `ε` piercing (by inclusion) every convex set in a finite
  family containing weight at least `ε` of volume-`v` ellipsoids.
- **Quantitative weak $\varepsilon$-net theorem for diameter**:
  `Convex.exists_weak_eps_net_diameter` constructs a finite family of convex sets (segments) of
  diameter at least `v / (2 * √d)` piercing (by inclusion) every convex set in a finite family
  containing weight at least `ε` of convex sets of diameter at least `v`.
- **Concrete witnesses**: `Convex.exists_weak_eps_net_points_real_witness` and
  `Convex.det_posDef_convexCombo_ge_finTwo_witness` certify intended-domain inhabitation.

## References

* Nóra Frankl, Attila Jung, István Tomon, *The Quantitative Fractional Helly theorem*,
  arXiv:2402.12268 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Function MeasureTheory Metric Set
open scoped Matrix Pointwise ENNReal

namespace Convex

/-! ### Bárány's first selection lemma -/

section BaranySelection

/-- **Bárány's first selection lemma.** Given `m ≥ 1` points `p : Fin m → E` in a
`D = Module.finrank ℝ E`-dimensional real vector space `E`, there exists a point
`q ∈ convexHull ℝ (Set.range p)` such that the number of `(D + 1)`-element index subsets
`I ⊆ Fin m` with `q ∈ convexHull ℝ (p '' (I : Set (Fin m)))` is at least
`((m - 1) / (D + 1) + 1).choose (D + 1)`. -/
theorem barany_first_selection {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (hm : 1 ≤ m) (p : Fin m → E) :
    ∃ q ∈ convexHull ℝ (Set.range p),
      ((m - 1) / (Module.finrank ℝ E + 1) + 1).choose (Module.finrank ℝ E + 1) ≤
        Set.ncard {I : Finset (Fin m) |
          I.card = Module.finrank ℝ E + 1 ∧ q ∈ convexHull ℝ (p '' (I : Set (Fin m)))} := by
  classical
  set D := Module.finrank ℝ E
  set r := (m - 1) / (D + 1) + 1
  have hr : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have hcard : (r - 1) * (D + 1) + 1 ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    have hmul : ((m - 1) / (D + 1)) * (D + 1) ≤ m - 1 := Nat.div_mul_le_self (m - 1) (D + 1)
    have hrsub : r - 1 = (m - 1) / (D + 1) := Nat.add_sub_cancel _ 1
    rw [hrsub]
    omega
  obtain ⟨P, hdisj, -, -, q, hq⟩ := tverberg_partition hr hcard p
  have hqP : ∀ k : Fin r, q ∈ convexHull ℝ (p '' P k) := Set.mem_iInter.mp hq
  refine ⟨q, convexHull_mono (image_subset_range p (P ⟨0, by omega⟩)) (hqP ⟨0, by omega⟩), ?_⟩
  let good : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powersetCard (D + 1)).filter
      (fun I ↦ q ∈ convexHull ℝ (p '' (I : Set (Fin m))))
  let dom : Finset (Finset (Fin r)) := (Finset.univ : Finset (Fin r)).powersetCard (D + 1)
  have hstep : ∀ J ∈ dom, ∃ I ∈ good, ∀ k ∈ J, (P k ∩ (I : Set (Fin m))).Nonempty := by
    intro J hJ
    have hJcard : J.card = D + 1 := (Finset.mem_powersetCard.mp hJ).2
    let eJ : Fin (D + 1) ≃ J := (Fintype.equivFinOfCardEq (by simp [hJcard])).symm
    obtain ⟨z, hzP, hqz⟩ :=
      colorful_caratheodory (S := fun t : Fin (D + 1) ↦ p '' P (eJ t).val) (fun t ↦ hqP (eJ t).val)
    choose idx hidxP hidxEq using fun t : Fin (D + 1) ↦ hzP t
    have hidx_inj : Function.Injective idx := fun t₁ t₂ hEq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp
        (hdisj fun h ↦ hne (eJ.injective (Subtype.ext h))) (hidxP t₁) (hEq ▸ hidxP t₂)
    let I : Finset (Fin m) := Finset.univ.image idx
    have hIimg : p '' (I : Set (Fin m)) = Set.range z := by
      ext x
      simp only [I, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨_, ⟨t, rfl⟩, h⟩ ↦ ⟨t, h ▸ (hidxEq t).symm⟩,
        fun ⟨t, h⟩ ↦ ⟨idx t, ⟨t, rfl⟩, h ▸ hidxEq t⟩⟩
    refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]⟩, hIimg ▸ hqz⟩, fun k hk ↦ ?_⟩
    let t := eJ.symm ⟨k, hk⟩
    exact ⟨idx t, (show (eJ t).val = k by simp [t]) ▸ hidxP t,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem idx (Finset.mem_univ t))⟩
  let pick : Finset (Fin r) → Finset (Fin m) := fun J ↦
    if hJ : J ∈ dom then (hstep J hJ).choose else ∅
  have hpick_mem : ∀ J ∈ dom, pick J ∈ good := fun J hJ ↦ by
    dsimp only [pick]
    split_ifs
    exact (hstep J hJ).choose_spec.1
  have hpick_hit : ∀ J (hJ : J ∈ dom), ∀ k ∈ J, (P k ∩ (pick J : Set (Fin m))).Nonempty :=
    fun J hJ k hk ↦ by
      dsimp only [pick]
      split_ifs
      exact (hstep J hJ).choose_spec.2 k hk
  have hpick_inj : Set.InjOn pick (dom : Set (Finset (Fin r))) := by
    intro J₁ hJ₁ J₂ hJ₂ hEq
    have hJ₁' : J₁ ∈ dom := Finset.mem_coe.mp hJ₁
    have hJ₂' : J₂ ∈ dom := Finset.mem_coe.mp hJ₂
    have hIcard : (pick J₁).card = D + 1 :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hpick_mem J₁ hJ₁')).1).2
    have hJ₁card : J₁.card = D + 1 := (Finset.mem_powersetCard.mp hJ₁').2
    have hJ₂card : J₂.card = D + 1 := (Finset.mem_powersetCard.mp hJ₂').2
    have hcover : ∀ i ∈ pick J₁, ∃ k ∈ J₁, i ∈ P k := by
      have hex : ∀ k : J₁, ∃ i ∈ pick J₁, i ∈ P k.val := fun k ↦ by
        obtain ⟨i, hiP, hiI⟩ := hpick_hit J₁ hJ₁' k.val k.property
        exact ⟨i, Finset.mem_coe.mp hiI, hiP⟩
      choose f hfI hfP using hex
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj fun h ↦ hne (Subtype.ext h)) (hfP a) (hab ▸ hfP b)
      have hImgEq : (Finset.univ : Finset J₁).image f = pick J₁ :=
        Finset.eq_of_subset_of_card_le
          (fun i hi ↦ let ⟨k, _, h⟩ := Finset.mem_image.mp hi; h ▸ hfI k)
          (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe,
            hJ₁card, hIcard])
      intro i hi
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (hImgEq ▸ hi)
      exact ⟨k.val, k.property, hfP k⟩
    have hsub21 : J₂ ⊆ J₁ := fun k₂ hk₂ ↦ by
      obtain ⟨i, hiP2, hiI2⟩ := hpick_hit J₂ hJ₂' k₂ hk₂
      obtain ⟨k₁, hk₁, hiP1⟩ := hcover i (Finset.mem_coe.mp (hEq ▸ hiI2))
      have hkeq : k₁ = k₂ := by
        by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hiP1 hiP2
      exact hkeq ▸ hk₁
    exact (Finset.eq_of_subset_of_card_le hsub21 (by rw [hJ₁card, hJ₂card])).symm
  have hle : dom.card ≤ good.card := Finset.card_le_card_of_injOn pick hpick_mem hpick_inj
  have hdom : dom.card = r.choose (D + 1) := by
    simp [dom, Finset.card_powersetCard, Fintype.card_fin]
  have hgood_coe : (good : Set (Finset (Fin m))) =
      {I : Finset (Fin m) | I.card = D + 1 ∧ q ∈ convexHull ℝ (p '' (I : Set (Fin m)))} := by
    ext I; simp [good, Finset.mem_powersetCard]
  rw [← hgood_coe, Set.ncard_coe_finset, ← hdom]
  exact hle

end BaranySelection

/-! ### Classical weak `ε`-net theorem for points (ABFK 1992) -/

section WeakEpsNetPoints

private lemma pow_le_descFactorial_of_ge (n k : ℕ) (hk : 2 * k ≤ n) :
    (n - k) ^ k ≤ n.descFactorial k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ, mul_comm (n - k)]
    have h1 : n - (k + 1) ≤ n - k := Nat.sub_le_sub_left (Nat.le_succ k) n
    have h2 : (n - (k + 1)) ^ k ≤ (n - k) ^ k := Nat.pow_le_pow_left h1 k
    exact Nat.mul_le_mul (h2.trans (ih n (by omega))) h1

private lemma choose_ge_of_barany_bound (D : ℕ) {ε : ℝ} (hε : 0 < ε) {N m : ℕ}
    (hm_ge : (ε / 2) * (N : ℝ) ≤ (m : ℝ)) (hm_big : 2 * (D + 1) * (D + 1) ≤ m) :
    ((ε / (4 * ((D + 1 : ℕ) : ℝ))) ^ (D + 1) / ((D + 1).factorial : ℝ)) * (N.choose (D + 1) : ℝ) ≤
      (((m - 1) / (D + 1) + 1).choose (D + 1) : ℝ) := by
  set k := D + 1
  set r := (m - 1) / k + 1
  have hk_pos : 0 < k := Nat.succ_pos D
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hm_div : m ≤ r * k := by
    have hlt := Nat.lt_div_mul_add (a := m - 1) hk_pos
    have hmul : r * k = ((m - 1) / k) * k + k := by dsimp only [r]; ring
    have hm_pos : 1 ≤ m := le_trans (by nlinarith [Nat.succ_pos D]) hm_big
    omega
  have hr_ge_2k : 2 * k ≤ r := by
    have : (2 * k) * k ≤ r * k := by
      calc (2 * k) * k = 2 * k * k := by ring
        _ ≤ m := hm_big
        _ ≤ r * k := hm_div
    exact Nat.le_of_mul_le_mul_right this hk_pos
  have hr_sub_ge : (r : ℝ) / 2 ≤ ((r - k : ℕ) : ℝ) := by
    have hcast : (r : ℝ) ≤ 2 * ((r - k : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * (r - k))
    linarith
  have hm_le_rk : (m : ℝ) ≤ (r : ℝ) * (k : ℝ) := by exact_mod_cast hm_div
  have hr_sub_N : (ε / (4 * (k : ℝ))) * (N : ℝ) ≤ ((r - k : ℕ) : ℝ) := by
    have h2 : (ε / (2 * (k : ℝ))) * (N : ℝ) ≤ (r : ℝ) := by
      have hmul : (ε / (2 * (k : ℝ))) * (N : ℝ) * (k : ℝ) ≤ (r : ℝ) * (k : ℝ) := by
        calc (ε / (2 * (k : ℝ))) * (N : ℝ) * (k : ℝ) = (ε / 2) * (N : ℝ) := by field_simp
          _ ≤ (r : ℝ) * (k : ℝ) := hm_ge.trans hm_le_rk
      exact le_of_mul_le_mul_right hmul hk_real
    calc (ε / (4 * (k : ℝ))) * (N : ℝ) = ((ε / (2 * (k : ℝ))) * (N : ℝ)) / 2 := by ring
      _ ≤ (r : ℝ) / 2 := by linarith
      _ ≤ ((r - k : ℕ) : ℝ) := hr_sub_ge
  have hpow_le_desc : ((r - k : ℕ) : ℝ) ^ k ≤ (r.descFactorial k : ℝ) := by
    exact_mod_cast pow_le_descFactorial_of_ge r k hr_ge_2k
  have hdesc_eq : (r.descFactorial k : ℝ) = (k.factorial : ℝ) * (r.choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose r k
  have hr_choose_ge :
      ((ε / (4 * (k : ℝ))) * (N : ℝ)) ^ k / (k.factorial : ℝ) ≤ (r.choose k : ℝ) := by
    rw [div_le_iff₀ hfact_pos, mul_comm (r.choose k : ℝ), ← hdesc_eq]
    exact (pow_le_pow_left₀ (by positivity) hr_sub_N k).trans hpow_le_desc
  have hN_choose : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) :=
    Nat.choose_le_pow_div k N
  have hfact_ge_one : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc ((ε / (4 * (k : ℝ))) ^ k / (k.factorial : ℝ)) * (N.choose k : ℝ)
      ≤ ((ε / (4 * (k : ℝ))) ^ k / (k.factorial : ℝ)) * ((N : ℝ) ^ k / (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hN_choose (by positivity)
    _ ≤ ((ε / (4 * (k : ℝ))) ^ k * (N : ℝ) ^ k) / (k.factorial : ℝ) := by
        rw [div_mul_div_comm]
        exact div_le_div_of_nonneg_left (by positivity) hfact_pos (by nlinarith)
    _ = ((ε / (4 * (k : ℝ))) * (N : ℝ)) ^ k / (k.factorial : ℝ) := by rw [← mul_pow]
    _ ≤ (r.choose k : ℝ) := hr_choose_ge

private lemma greedy_unhit_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {N : ℕ} (p : Fin N → E) {ε : ℝ} (hε : 0 < ε)
    (hmin : 2 * (Module.finrank ℝ E + 1) * (Module.finrank ℝ E + 1) ≤
      Nat.ceil ((ε / 2) * (N : ℝ)))
    (T : Finset E) :
    (∀ C : Set E, Convex ℝ C →
      (ε / 2) * (N : ℝ) ≤ (Set.ncard {i : Fin N | p i ∈ C} : ℝ) →
      (C ∩ (T : Set E)).Nonempty) ∨
    ∃ q ∈ convexHull ℝ (Set.range p),
      let D := Module.finrank ℝ E
      let k := D + 1
      let c : ℝ := (ε / (4 * (k : ℝ))) ^ k / (k.factorial : ℝ)
      (Set.ncard {I : Finset (Fin N) |
        I.card = k ∧ Disjoint (convexHull ℝ (p '' (I : Set (Fin N))))
          ((insert q T : Finset E) : Set E)} : ℝ) + c * (N.choose k : ℝ) ≤
      (Set.ncard {I : Finset (Fin N) |
        I.card = k ∧ Disjoint (convexHull ℝ (p '' (I : Set (Fin N)))) (T : Set E)} : ℝ) := by
  classical
  by_cases hdone : ∀ C : Set E, Convex ℝ C →
      (ε / 2) * (N : ℝ) ≤ (Set.ncard {i : Fin N | p i ∈ C} : ℝ) →
      (C ∩ (T : Set E)).Nonempty
  · exact Or.inl hdone
  right
  push Not at hdone
  obtain ⟨C, hC_conv, hC_cnt, hC_disj⟩ := hdone
  set D := Module.finrank ℝ E
  set k := D + 1
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ p i ∈ C)
  have hS_ncard : Set.ncard {i : Fin N | p i ∈ C} = S.card := by
    have hcoe : (S : Set (Fin N)) = {i : Fin N | p i ∈ C} := by ext i; simp [S]
    rw [← hcoe, Set.ncard_coe_finset]
  set m := S.card
  have hm_ge : (ε / 2) * (N : ℝ) ≤ (m : ℝ) := hS_ncard ▸ hC_cnt
  have hm_big : 2 * k * k ≤ m := hmin.trans (Nat.ceil_le.mpr hm_ge)
  have hm_pos : 1 ≤ m := by
    have hk1 : 1 ≤ k := Nat.succ_pos D
    have hkk : 1 ≤ k * k := Nat.mul_pos hk1 hk1
    have h2 : 1 ≤ 2 * k * k := by nlinarith
    exact h2.trans hm_big
  let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let pS : Fin m → E := fun j ↦ p (eS j).val
  obtain ⟨q, hq_hull, hq_cnt⟩ := barany_first_selection hm_pos pS
  refine ⟨q, convexHull_mono (by rintro _ ⟨j, rfl⟩; exact ⟨(eS j).val, rfl⟩) hq_hull, ?_⟩
  let allTuples : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
  let unhit (U : Finset E) : Finset (Finset (Fin N)) :=
    allTuples.filter (fun I ↦ Disjoint (convexHull ℝ (p '' (I : Set (Fin N)))) (U : Set E))
  have hunhit_ncard (U : Finset E) :
      Set.ncard {I : Finset (Fin N) |
        I.card = k ∧ Disjoint (convexHull ℝ (p '' (I : Set (Fin N)))) (U : Set E)} =
      (unhit U).card := by
    have hcoe : (unhit U : Set (Finset (Fin N))) =
        {I : Finset (Fin N) |
          I.card = k ∧ Disjoint (convexHull ℝ (p '' (I : Set (Fin N)))) (U : Set E)} := by
      ext I; simp [unhit, allTuples, Finset.mem_powersetCard]
    rw [← hcoe, Set.ncard_coe_finset]
  dsimp only
  rw [hunhit_ncard (insert q T), hunhit_ncard T]
  let goodS : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powersetCard k).filter
      (fun I₀ ↦ q ∈ convexHull ℝ (pS '' (I₀ : Set (Fin m))))
  let lift : Finset (Fin m) → Finset (Fin N) := fun I₀ ↦ I₀.image (fun j ↦ (eS j).val)
  have hinj : Function.Injective (fun j : Fin m ↦ (eS j).val) :=
    Subtype.val_injective.comp eS.injective
  have hlift_inj : Set.InjOn lift (goodS : Set (Finset (Fin m))) := fun A _ B _ hEq ↦ by
    ext j
    constructor
    · intro hjA
      have hmem : (eS j).val ∈ lift B := hEq ▸ Finset.mem_image_of_mem (fun j ↦ (eS j).val) hjA
      obtain ⟨j', hj'B, hjeq⟩ := Finset.mem_image.mp hmem
      exact (hinj hjeq) ▸ hj'B
    · intro hjB
      have hmem : (eS j).val ∈ lift A := hEq.symm ▸ Finset.mem_image_of_mem (fun j ↦ (eS j).val) hjB
      obtain ⟨j', hj'A, hjeq⟩ := Finset.mem_image.mp hmem
      exact (hinj hjeq) ▸ hj'A
  have hlift_removed : ∀ I₀ ∈ goodS, lift I₀ ∈ unhit T \ unhit (insert q T) := fun I₀ hI₀ ↦ by
    have hI₀_card : I₀.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI₀).1).2
    have hq_I₀ : q ∈ convexHull ℝ (pS '' (I₀ : Set (Fin m))) := (Finset.mem_filter.mp hI₀).2
    have himgI : p '' (lift I₀ : Set (Fin N)) = pS '' (I₀ : Set (Fin m)) := by
      ext x
      simp only [lift, Finset.coe_image, Set.mem_image, pS]
      exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, h⟩ ↦ ⟨j, hj, h⟩, fun ⟨j, hj, h⟩ ↦ ⟨(eS j).val, ⟨j, hj, rfl⟩, h⟩⟩
    have hsubC : convexHull ℝ (p '' (lift I₀ : Set (Fin N))) ⊆ C :=
      convexHull_min (by
        rintro _ ⟨i, hi, rfl⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
        exact (Finset.mem_filter.mp (eS j).property).2) hC_conv
    have hdisjT : Disjoint (convexHull ℝ (p '' (lift I₀ : Set (Fin N)))) (T : Set E) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxI, hxT⟩
      have hxCT : x ∈ C ∩ (T : Set E) := ⟨hsubC hxI, hxT⟩
      rwa [hC_disj] at hxCT
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj, hI₀_card]⟩, hdisjT⟩,
      fun hmem ↦ Set.disjoint_left.mp (Finset.mem_filter.mp hmem).2
        (himgI.symm ▸ hq_I₀) (by simp)⟩
  have hsub_unhit : unhit (insert q T) ⊆ unhit T := fun I hI ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hI).1,
      (Finset.mem_filter.mp hI).2.mono_right (Finset.coe_subset.mpr (Finset.subset_insert q T))⟩
  have hremoved_le : goodS.card ≤ (unhit T \ unhit (insert q T)).card :=
    Finset.card_le_card_of_injOn lift hlift_removed hlift_inj
  have hgoodS_ge : ((m - 1) / k + 1).choose k ≤ goodS.card := by
    have hcoe : (goodS : Set (Finset (Fin m))) =
        {I₀ : Finset (Fin m) | I₀.card = k ∧ q ∈ convexHull ℝ (pS '' (I₀ : Set (Fin m)))} := by
      ext I₀; simp [goodS, Finset.mem_powersetCard]
    rwa [← hcoe, Set.ncard_coe_finset] at hq_cnt
  have hcard_diff :
      (unhit (insert q T)).card + (unhit T \ unhit (insert q T)).card = (unhit T).card := by
    rw [Finset.card_sdiff_of_subset hsub_unhit, Nat.add_sub_of_le (Finset.card_le_card hsub_unhit)]
  have hnat_bound : (unhit (insert q T)).card + ((m - 1) / k + 1).choose k ≤ (unhit T).card := by
    omega
  have hreal_bound :
      ((unhit (insert q T)).card : ℝ) + (((m - 1) / k + 1).choose k : ℝ) ≤
        ((unhit T).card : ℝ) := by
    exact_mod_cast hnat_bound
  have hchoose_real := choose_ge_of_barany_bound D hε hm_ge hm_big
  linarith

private lemma exists_multiset_transversal {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {N : ℕ} (hN : 2 * (Module.finrank ℝ E + 1) ≤ N) (p : Fin N → E)
    {ε : ℝ} (hε : 0 < ε)
    (hmin : 2 * (Module.finrank ℝ E + 1) * (Module.finrank ℝ E + 1) ≤
      Nat.ceil ((ε / 2) * (N : ℝ))) :
    ∃ T : Finset E, (T : Set E) ⊆ convexHull ℝ (Set.range p) ∧
      T.card ≤ Nat.ceil (((Module.finrank ℝ E + 1).factorial : ℝ) /
        (ε / (4 * ((Module.finrank ℝ E + 1 : ℕ) : ℝ))) ^ (Module.finrank ℝ E + 1)) ∧
      ∀ C : Set E, Convex ℝ C →
        (ε / 2) * (N : ℝ) ≤ (Set.ncard {i : Fin N | p i ∈ C} : ℝ) →
        (C ∩ (T : Set E)).Nonempty := by
  classical
  set D := Module.finrank ℝ E
  set k := D + 1
  set c : ℝ := (ε / (4 * (k : ℝ))) ^ k / (k.factorial : ℝ)
  have hc_pos : 0 < c := by positivity
  set stepBound : ℕ := Nat.ceil (1 / c)
  have hstepBound_eq :
      stepBound = Nat.ceil ((k.factorial : ℝ) / (ε / (4 * (k : ℝ))) ^ k) := by
    dsimp only [stepBound, c]
    rw [one_div_div]
  let unhitN (T : Finset E) : ℕ :=
    Set.ncard {I : Finset (Fin N) |
      I.card = k ∧ Disjoint (convexHull ℝ (p '' (I : Set (Fin N)))) (T : Set E)}
  have hN_choose_pos : 0 < (N.choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hind : ∀ t : ℕ,
      (∃ T : Finset E, (T : Set E) ⊆ convexHull ℝ (Set.range p) ∧ T.card ≤ t ∧
        ∀ C : Set E, Convex ℝ C →
          (ε / 2) * (N : ℝ) ≤ (Set.ncard {i : Fin N | p i ∈ C} : ℝ) →
          (C ∩ (T : Set E)).Nonempty) ∨
      (∃ T : Finset E, (T : Set E) ⊆ convexHull ℝ (Set.range p) ∧ T.card ≤ t ∧
        (unhitN T : ℝ) + (t : ℝ) * (c * (N.choose k : ℝ)) ≤ (N.choose k : ℝ)) := by
    intro t
    induction t with
    | zero =>
      right
      refine ⟨∅, by simp, by simp, ?_⟩
      have hunhit0 : unhitN ∅ = N.choose k := by
        have hcoe : (((Finset.univ : Finset (Fin N)).powersetCard k : Finset _) :
            Set (Finset (Fin N))) =
            {I : Finset (Fin N) |
              I.card = k ∧ Disjoint (convexHull ℝ (p '' (I : Set (Fin N)))) (∅ : Set E)} := by
          ext I; simp [Finset.mem_powersetCard]
        dsimp only [unhitN]
        rw [Finset.coe_empty, ← hcoe, Set.ncard_coe_finset, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
      simp [hunhit0]
    | succ t ih =>
      rcases ih with ⟨T, hTsub, hTcard, hTnet⟩ | ⟨T, hTsub, hTcard, hTdrop⟩
      · exact Or.inl ⟨T, hTsub, hTcard.trans (Nat.le_succ t), hTnet⟩
      · rcases greedy_unhit_step p hε hmin T with hTnet | ⟨q, hq_hull, hq_drop⟩
        · exact Or.inl ⟨T, hTsub, hTcard.trans (Nat.le_succ t), hTnet⟩
        · right
          refine ⟨insert q T, ?_, (Finset.card_insert_le q T).trans (Nat.succ_le_succ hTcard), ?_⟩
          · rw [Finset.coe_insert]; exact Set.insert_subset hq_hull hTsub
          · have hq_drop' : (unhitN (insert q T) : ℝ) + c * (N.choose k : ℝ) ≤ (unhitN T : ℝ) :=
              hq_drop
            push_cast; linarith
  rcases hind stepBound with ⟨T, hTsub, hTcard, hTnet⟩ | ⟨T, hTsub, hTcard, hTdrop⟩
  · exact ⟨T, hTsub, by rw [← hstepBound_eq]; exact hTcard, hTnet⟩
  · refine ⟨T, hTsub, by rw [← hstepBound_eq]; exact hTcard, fun C hC_conv hC_cnt ↦ ?_⟩
    have hstep_ge : 1 ≤ (stepBound : ℝ) * c := by
      calc (1 : ℝ) = (1 / c) * c := by field_simp
        _ ≤ (stepBound : ℝ) * c := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hc_pos.le
    have hunhit_le_zero : (unhitN T : ℝ) ≤ 0 := by
      have hprod : (N.choose k : ℝ) ≤ (stepBound : ℝ) * (c * (N.choose k : ℝ)) := by
        calc (N.choose k : ℝ) = 1 * (N.choose k : ℝ) := (one_mul _).symm
          _ ≤ ((stepBound : ℝ) * c) * (N.choose k : ℝ) :=
            mul_le_mul_of_nonneg_right hstep_ge hN_choose_pos.le
          _ = (stepBound : ℝ) * (c * (N.choose k : ℝ)) := mul_assoc _ _ _
      linarith
    have hunhit_zero : unhitN T = 0 := by
      have : (unhitN T : ℝ) = 0 := le_antisymm hunhit_le_zero (Nat.cast_nonneg _)
      exact_mod_cast this
    let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ p i ∈ C)
    have hS_ncard : Set.ncard {i : Fin N | p i ∈ C} = S.card := by
      have hcoe : (S : Set (Fin N)) = {i : Fin N | p i ∈ C} := by ext i; simp [S]
      rw [← hcoe, Set.ncard_coe_finset]
    have hS_ge : k ≤ S.card := by
      have hm_big : 2 * k * k ≤ S.card := hmin.trans (Nat.ceil_le.mpr (hS_ncard ▸ hC_cnt))
      nlinarith [Nat.succ_pos D]
    obtain ⟨I, hIS, hIcard⟩ := Finset.exists_subset_card_eq hS_ge
    have hnot_disj : ¬ Disjoint (convexHull ℝ (p '' (I : Set (Fin N)))) (T : Set E) := by
      intro hd
      have hmem : I ∈ {J : Finset (Fin N) |
          J.card = k ∧ Disjoint (convexHull ℝ (p '' (J : Set (Fin N)))) (T : Set E)} :=
        ⟨hIcard, hd⟩
      have hpos : 0 < unhitN T :=
        Set.ncard_pos (s := {J : Finset (Fin N) |
          J.card = k ∧ Disjoint (convexHull ℝ (p '' (J : Set (Fin N)))) (T : Set E)})
          (Set.toFinite _) |>.mpr ⟨I, hmem⟩
      omega
    rw [Set.not_disjoint_iff] at hnot_disj
    obtain ⟨x, hxI, hxT⟩ := hnot_disj
    exact ⟨x, convexHull_min (by
      rintro _ ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp (hIS (Finset.mem_coe.mp hi))).2) hC_conv hxI, hxT⟩

/-- **Alon–Bárány–Füredi–Kleitman (1992) weak `ε`-net theorem for points.** For every dimension
`D : ℕ`, there exists a bound `f : ℝ → ℕ` (depending only on `D` and `ε`) such that for every
`D`-dimensional real vector space `E`, every finite point set `P : Finset E`, every probability
weight `w : E → ℝ` supported on `P`, and every `ε ∈ (0, 1]`, there exists a transversal
`T : Finset E` with `(T : Set E) ⊆ convexHull ℝ (P : Set E)` and `T.card ≤ f ε` that intersects
every convex set `C : Set E` capturing weight at least `ε`. -/
theorem exists_weak_eps_net_points (D : ℕ) :
    ∃ f : ℝ → ℕ,
      ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
        Module.finrank ℝ E = D →
        ∀ (P : Finset E) (w : E → ℝ),
          (∀ x ∈ P, 0 ≤ w x) →
          (∑ x ∈ P, w x = 1) →
          ∀ {ε : ℝ}, ε ∈ Set.Ioc (0 : ℝ) 1 →
            ∃ T : Finset E,
              (T : Set E) ⊆ convexHull ℝ (P : Set E) ∧
              T.card ≤ f ε ∧
              ∀ C : Set E, Convex ℝ C →
                ε ≤ ∑ x ∈ P, C.indicator w x →
                (C ∩ (T : Set E)).Nonempty := by
  refine ⟨fun ε ↦ Nat.ceil (((D + 1).factorial : ℝ) /
    (ε / (4 * ((D + 1 : ℕ) : ℝ))) ^ (D + 1)), ?_⟩
  intro E _ _ _ hfin P w hw0 hw1 ε hε
  classical
  have hε_pos : 0 < ε := hε.1
  set k := D + 1
  let M : ℕ := max (Nat.ceil (2 * (P.card : ℝ) / ε))
    (Nat.ceil (4 * ((k * k : ℕ) : ℝ) / ε)) + 1
  have hM_ge1 : 2 * (P.card : ℝ) / ε ≤ (M : ℝ) := by
    have h1 : Nat.ceil (2 * (P.card : ℝ) / ε) ≤ M := (le_max_left _ _).trans (Nat.le_succ _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hM_ge2 : 4 * ((k * k : ℕ) : ℝ) / ε ≤ (M : ℝ) := by
    have h1 : Nat.ceil (4 * ((k * k : ℕ) : ℝ) / ε) ≤ M := (le_max_right _ _).trans (Nat.le_succ _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  let mult : E → ℕ := fun x ↦ if w x = 0 then 0 else Nat.ceil ((M : ℝ) * w x)
  let N : ℕ := ∑ x ∈ P, mult x
  have hmult_ge : ∀ x ∈ P, (M : ℝ) * w x ≤ (mult x : ℝ) := fun x _ ↦ by
    dsimp only [mult]
    split_ifs with h0
    · simp [h0]
    · exact Nat.le_ceil _
  have hmult_le : ∀ x ∈ P, (mult x : ℝ) ≤ (M : ℝ) * w x + 1 := fun x hx ↦ by
    dsimp only [mult]; split_ifs with h0
    · simp [h0]
    · exact (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg M) (hw0 x hx))).le
  have hN_ge : (M : ℝ) ≤ (N : ℝ) := by
    calc (M : ℝ) = ∑ x ∈ P, (M : ℝ) * w x := by rw [← Finset.mul_sum, hw1, mul_one]
      _ ≤ ∑ x ∈ P, (mult x : ℝ) := Finset.sum_le_sum hmult_ge
      _ = (N : ℝ) := by simp [N]
  have hN_le : (N : ℝ) ≤ (M : ℝ) + (P.card : ℝ) := by
    calc (N : ℝ) = ∑ x ∈ P, (mult x : ℝ) := by simp [N]
      _ ≤ ∑ x ∈ P, ((M : ℝ) * w x + 1) := Finset.sum_le_sum hmult_le
      _ = (M : ℝ) + (P.card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, mul_one, Finset.sum_const, nsmul_eq_mul,
          mul_one]
  have hP_le_M : (P.card : ℝ) ≤ (M : ℝ) := by
    have h1 : 2 * (P.card : ℝ) ≤ (M : ℝ) * ε := (div_le_iff₀ hε_pos).mp hM_ge1
    have h2 : (M : ℝ) * ε ≤ (M : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg M) hε.2
    linarith [Nat.cast_nonneg (α := ℝ) P.card]
  have hN_le_2M : (N : ℝ) ≤ 2 * (M : ℝ) := by linarith
  let σ : Type _ := Σ x : P, Fin (mult x.val)
  have hcard_σ : Fintype.card σ = N := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact Finset.sum_coe_sort P mult
  let eσ : Fin N ≃ σ := (Fintype.equivFinOfCardEq hcard_σ).symm
  let p : Fin N → E := fun i ↦ (eσ i).1.val
  have hrange_p : Set.range p ⊆ (P : Set E) := by
    rintro _ ⟨i, rfl⟩; exact Finset.mem_coe.mpr (eσ i).1.property
  have h4kk_le_eM : 4 * ((k * k : ℕ) : ℝ) ≤ (M : ℝ) * ε := (div_le_iff₀ hε_pos).mp hM_ge2
  have hmin : 2 * (Module.finrank ℝ E + 1) * (Module.finrank ℝ E + 1) ≤
      Nat.ceil ((ε / 2) * (N : ℝ)) := by
    rw [hfin]
    have h2 : ((2 * k * k : ℕ) : ℝ) ≤ (ε / 2) * (N : ℝ) := by
      have hcast : ((2 * k * k : ℕ) : ℝ) = 2 * ((k * k : ℕ) : ℝ) := by push_cast; ring
      have hNmul : (ε / 2) * (M : ℝ) ≤ (ε / 2) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hN_ge (by positivity)
      linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hN_ge_2k : 2 * (Module.finrank ℝ E + 1) ≤ N := by
    rw [hfin]
    have h2 : (M : ℝ) * ε ≤ (M : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg M) hε.2
    have h3 : ((4 * (k * k) : ℕ) : ℝ) ≤ (N : ℝ) := by
      have : ((4 * (k * k) : ℕ) : ℝ) = 4 * ((k * k : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hnat : 4 * (k * k) ≤ N := by exact_mod_cast h3
    have hkk : k ≤ k * k := Nat.le_mul_self k
    omega
  obtain ⟨T, hT_hull, hT_card, hT_net⟩ := exists_multiset_transversal hN_ge_2k p hε_pos hmin
  refine ⟨T, hT_hull.trans (convexHull_mono hrange_p), by simpa only [hfin] using hT_card,
    fun C hC_conv hC_wt ↦ ?_⟩
  apply hT_net C hC_conv
  have hcnt_eq : (Set.ncard {i : Fin N | p i ∈ C} : ℝ) =
      ∑ x ∈ P.filter (· ∈ C), (mult x : ℝ) := by
    have hcoe : ((Finset.univ.filter (fun i : Fin N ↦ p i ∈ C) : Finset (Fin N)) : Set (Fin N)) =
        {i : Fin N | p i ∈ C} := by ext i; simp
    rw [← hcoe, Set.ncard_coe_finset]
    have hnat : (Finset.univ.filter (fun i : Fin N ↦ p i ∈ C)).card =
        ∑ x ∈ P.filter (· ∈ C), mult x := by
      have hcard_equiv :
          (Finset.univ.filter (fun i : Fin N ↦ p i ∈ C)).card =
            (Finset.univ.filter (fun s : σ ↦ s.1.val ∈ C)).card :=
        Finset.card_bij (fun i _ ↦ eσ i)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h ↦ eσ.injective h)
          (fun s hs ↦ ⟨eσ.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [p] using (Finset.mem_filter.mp hs).2⟩, eσ.apply_symm_apply s⟩)
      rw [hcard_equiv]
      have hEq :
          (Finset.univ.filter (fun s : σ ↦ s.1.val ∈ C)) =
            (Finset.univ : Finset P).sigma
              (fun x ↦ (Finset.univ : Finset (Fin (mult x.val))).filter (fun _ ↦ x.val ∈ C)) := by
        ext ⟨x, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.mem_sigma]
        simp only [Finset.mem_univ, Finset.mem_filter, true_and]
      rw [hEq, Finset.card_sigma]
      have hsum_ite :
          ∑ x : P, ((Finset.univ : Finset (Fin (mult x.val))).filter (fun _ ↦ x.val ∈ C)).card =
            ∑ x : P, if x.val ∈ C then mult x.val else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hxC : x.val ∈ C <;> simp [hxC]
      rw [hsum_ite, Finset.sum_coe_sort P (fun x ↦ if x ∈ C then mult x else 0), Finset.sum_filter]
    rw [hnat, Nat.cast_sum]
  rw [hcnt_eq]
  have hwt_filter : ∑ x ∈ P, C.indicator w x = ∑ x ∈ P.filter (· ∈ C), w x := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : x ∈ C <;> simp [hx]
  rw [hwt_filter] at hC_wt
  calc (ε / 2) * (N : ℝ) ≤ (ε / 2) * (2 * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hN_le_2M (by positivity)
    _ = (M : ℝ) * ε := by ring
    _ ≤ (M : ℝ) * ∑ x ∈ P.filter (· ∈ C), w x :=
        mul_le_mul_of_nonneg_left hC_wt (Nat.cast_nonneg M)
    _ = ∑ x ∈ P.filter (· ∈ C), (M : ℝ) * w x := Finset.mul_sum _ _ _
    _ ≤ ∑ x ∈ P.filter (· ∈ C), (mult x : ℝ) :=
        Finset.sum_le_sum fun x hx ↦ hmult_ge x (Finset.mem_filter.mp hx).1

end WeakEpsNetPoints

/-! ### Positive-definite ellipsoid parametrization and Minkowski determinant inequality -/

section PosDefEllipsoids

/-- **Minkowski determinant concavity for convex combinations of positive-definite matrices.**
If `Q : ι → Matrix (Fin d) (Fin d) ℝ` (`1 ≤ d`) is a finite family of real symmetric
positive-definite matrices with `∀ i ∈ s, c ≤ (Q i).det` (`0 < c`), and `w : ι → ℝ` is a
convex weight on `s`, then `∑ i ∈ s, w i • Q i` is positive definite and has determinant at
least `c`. -/
theorem det_posDef_convexCombo_ge {d : ℕ} (hd : 1 ≤ d) {ι : Type*} (s : Finset ι)
    (Q : ι → Matrix (Fin d) (Fin d) ℝ) (w : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hQ : ∀ i ∈ s, (Q i).PosDef)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hdet : ∀ i ∈ s, c ≤ (Q i).det) :
    (∑ i ∈ s, w i • Q i).PosDef ∧ c ≤ (∑ i ∈ s, w i • Q i).det := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hsum_pd : (∑ i ∈ s, w i • Q i).PosDef := by
    have hconv : Convex ℝ {A : Matrix (Fin d) (Fin d) ℝ | A.PosDef} :=
      TauCeti.convex_setOfPred_posDef
    exact hconv.sum_mem hw0 hw1 hQ
  refine ⟨hsum_pd, ?_⟩
  have hjensen :=
    (Matrix.concaveOn_det_rpow (n := Fin d)).le_map_sum hw0 hw1 (fun i hi ↦ (hQ i hi).posSemidef)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_pos : (0 : ℝ) < (Fintype.card (Fin d) : ℝ)⁻¹ := by
    rw [Fintype.card_fin]; exact inv_pos.mpr hd_pos
  have hc_rpow_le : c ^ (Fintype.card (Fin d) : ℝ)⁻¹ ≤
      (∑ i ∈ s, w i • Q i).det ^ (Fintype.card (Fin d) : ℝ)⁻¹ := by
    calc c ^ (Fintype.card (Fin d) : ℝ)⁻¹
        = ∑ i ∈ s, w i • c ^ (Fintype.card (Fin d) : ℝ)⁻¹ := by
          rw [← Finset.sum_smul, hw1, one_smul]
      _ ≤ ∑ i ∈ s, w i • (Q i).det ^ (Fintype.card (Fin d) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [smul_eq_mul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hc.le (hdet i hi) hinv_pos.le) (hw0 i hi)
      _ ≤ (∑ i ∈ s, w i • Q i).det ^ (Fintype.card (Fin d) : ℝ)⁻¹ := hjensen
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hc.le _) hc_rpow_le hd_pos.le
  rw [Fintype.card_fin, Real.rpow_inv_rpow hc.le hd_pos.ne',
    Real.rpow_inv_rpow hsum_pd.det_pos.le hd_pos.ne'] at hpow
  exact hpow

/-- **Positive-definite parametrization and volume formula for Euclidean ellipsoids.**
A subset `E : Set (EuclideanSpace ℝ (Fin d))` is an affine ellipsoid (`Convex.IsEllipsoid E`)
if and only if there exist a center `c : EuclideanSpace ℝ (Fin d)` and a real symmetric
positive-definite matrix `Q : Matrix (Fin d) (Fin d) ℝ` such that `E` is the translate by `c` of
the image of `Metric.closedBall 0 1` under the linear map induced by `Q` and
`volume E = ENNReal.ofReal Q.det * volume (Metric.closedBall 0 1)`. -/
theorem isEllipsoid_iff_exists_posDef {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} :
    IsEllipsoid E ↔
      ∃ (c : EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ),
        Q.PosDef ∧
        E = c +ᵥ
          ((EuclideanSpace.equiv (Fin d) ℝ).symm ∘ Q.mulVec ∘
            EuclideanSpace.equiv (Fin d) ℝ) '' Metric.closedBall 0 1 ∧
        volume E = ENNReal.ofReal Q.det *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hmap_eq (A : Matrix (Fin d) (Fin d) ℝ) :
      ((EuclideanSpace.equiv (Fin d) ℝ).symm ∘ A.mulVec ∘ EuclideanSpace.equiv (Fin d) ℝ) =
        (Matrix.toEuclideanLin A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    ext x i; rfl
  have hvol_posDef (c : EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosDef) :
      volume (c +ᵥ
        ((EuclideanSpace.equiv (Fin d) ℝ).symm ∘ Q.mulVec ∘
          EuclideanSpace.equiv (Fin d) ℝ) '' Metric.closedBall 0 1) =
        ENNReal.ofReal Q.det * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [measure_vadd, hmap_eq, volume.addHaar_image_linearMap (Matrix.toEuclideanLin Q),
      LinearMap.det_toLpLin, abs_of_pos hQ.det_pos]
  constructor
  · intro hE
    rw [isEllipsoid_iff_exists_continuousLinearEquiv_add] at hE
    obtain ⟨T, c, rfl⟩ := hE
    let A : GL (Fin d) ℝ := Matrix.GeneralLinearGroup.ofEuclideanCLE T
    obtain ⟨⟨Q, U⟩, ⟨hQ_pd, hQU⟩, -⟩ := A.existsUnique_posDef_mul_unitary
    let gU : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      Matrix.UnitaryGroup.toLinearIsometryEquiv U
    have hU_ball : gU '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      ext y
      simp only [Set.mem_image, mem_closedBall_zero_iff]
      exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ by simpa [gU.norm_map] using hx,
        fun hy ↦ ⟨gU.symm y, by simpa [gU.symm.norm_map] using hy, gU.apply_symm_apply y⟩⟩
    have hT_eq : ∀ x, T x = Matrix.toEuclideanLin Q (gU x) := fun x ↦ by
      have h1 : T x = Matrix.toEuclideanCLM (𝕜 := ℝ) (A : Matrix (Fin d) (Fin d) ℝ) x := by
        rw [Matrix.GeneralLinearGroup.toEuclideanCLM_ofEuclideanCLE]
        exact rfl
      rw [h1, ← hQU, Matrix.toEuclideanCLM_apply]
      change WithLp.toLp 2 ((Q * (U : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x.ofLp) =
        WithLp.toLp 2 (Q *ᵥ (gU x).ofLp)
      rw [← Matrix.mulVec_mulVec, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    have hSetEq : (fun x ↦ T x + c) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 =
        c +ᵥ ((EuclideanSpace.equiv (Fin d) ℝ).symm ∘ Q.mulVec ∘
          EuclideanSpace.equiv (Fin d) ℝ) '' Metric.closedBall 0 1 := by
      rw [hmap_eq]
      ext y
      simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Matrix.toEuclideanLin Q (gU x), ⟨gU x, hU_ball ▸ ⟨x, hx, rfl⟩, rfl⟩,
          by rw [hT_eq x, add_comm]⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hU_ball ▸ hz
        exact ⟨x, hx, by rw [hT_eq x, add_comm]⟩
    exact ⟨c, Q, hQ_pd, hSetEq, hSetEq ▸ hvol_posDef c Q hQ_pd⟩
  · rintro ⟨c, Q, hQ_pd, rfl, -⟩
    rw [isEllipsoid_iff_exists_continuousLinearEquiv_add]
    refine ⟨Q.toEuclideanCLE hQ_pd.det_pos.ne', c, ?_⟩
    rw [hmap_eq]
    ext y
    simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add, Matrix.toEuclideanCLE_apply]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by rw [← h, add_comm]⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨Matrix.toEuclideanLin Q x, ⟨x, hx, rfl⟩, by rw [← h, add_comm]⟩⟩

end PosDefEllipsoids

/-! ### Quantitative weak `ε`-net theorem for ellipsoids (Jung–Naszódi 2022) -/

section WeakEpsNetEllipsoid

private lemma convex_setOf_ellipsoid_subset {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : Convex ℝ C) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ |
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        p.1 + Matrix.toEuclideanLin p.2 u ∈ C} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab u hu
  have hlin : (a • p₁ + b • p₂).1 + Matrix.toEuclideanLin (a • p₁ + b • p₂).2 u =
      a • (p₁.1 + Matrix.toEuclideanLin p₁.2 u) +
        b • (p₂.1 + Matrix.toEuclideanLin p₂.2 u) := by
    change a • p₁.1 + b • p₂.1 + Matrix.toEuclideanLin (a • p₁.2 + b • p₂.2) u = _
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_add, smul_add]
    abel
  rw [hlin]
  exact hC (hp₁ u hu) (hp₂ u hu) ha hb hab

private lemma ellipsoid_shrink_volume_and_subset {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 0 < v)
    (c : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (hdet : v / (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ≤ Q.det) :
    let ω := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    let s : ℝ := ((v / ω) / Q.det) ^ ((d : ℝ)⁻¹)
    let S : Set (EuclideanSpace ℝ (Fin d)) :=
      c +ᵥ ((EuclideanSpace.equiv (Fin d) ℝ).symm ∘ (s • Q).mulVec ∘
        EuclideanSpace.equiv (Fin d) ℝ) '' Metric.closedBall 0 1
    IsEllipsoid S ∧ volume S = ENNReal.ofReal v ∧
      ∀ C : Set (EuclideanSpace ℝ (Fin d)),
        (∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          c + Matrix.toEuclideanLin Q u ∈ C) →
        S ⊆ C := by
  have hball_pos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isEllipsoid_closedBall_one.measure_pos volume
  have hball_ne_top : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    isEllipsoid_closedBall_one.measure_ne_top volume
  set ω : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos hball_pos.ne' hball_ne_top
  have hω_ofReal : ENNReal.ofReal ω =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.ofReal_toReal hball_ne_top
  set cdet : ℝ := v / ω
  have hcdet_pos : 0 < cdet := div_pos hv hω_pos
  set s : ℝ := (cdet / Q.det) ^ ((d : ℝ)⁻¹)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hcdet_pos hQ.det_pos) _
  have hs_le_one : s ≤ 1 :=
    Real.rpow_le_one (div_pos hcdet_pos hQ.det_pos).le
      ((div_le_one hQ.det_pos).mpr hdet) (inv_nonneg.mpr (Nat.cast_nonneg d))
  have hsQ_pd : (s • Q).PosDef := hQ.smul hs_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdet_eq : (s • Q).det = cdet := by
    rw [Matrix.det_smul, Fintype.card_fin]
    have hs_pow : s ^ d = cdet / Q.det := by
      dsimp only [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hcdet_pos hQ.det_pos).le,
        inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
    rw [hs_pow, div_mul_cancel₀ _ hQ.det_pos.ne']
  have hlin_eq : ((EuclideanSpace.equiv (Fin d) ℝ).symm ∘ (s • Q).mulVec ∘
      EuclideanSpace.equiv (Fin d) ℝ) =
      (Matrix.toEuclideanLin (s • Q) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    ext x i; rfl
  have hvol_eq : volume (c +ᵥ ((EuclideanSpace.equiv (Fin d) ℝ).symm ∘ (s • Q).mulVec ∘
      EuclideanSpace.equiv (Fin d) ℝ) '' Metric.closedBall 0 1) = ENNReal.ofReal v := by
    rw [measure_vadd, hlin_eq, volume.addHaar_image_linearMap (Matrix.toEuclideanLin (s • Q)),
      LinearMap.det_toLpLin, abs_of_pos hsQ_pd.det_pos, hdet_eq, ← hω_ofReal,
      ← ENNReal.ofReal_mul hcdet_pos.le, div_mul_cancel₀ _ hω_pos.ne']
  refine ⟨isEllipsoid_iff_exists_posDef.mpr ⟨c, s • Q, hsQ_pd, rfl, by
    rw [hvol_eq, hdet_eq, ← hω_ofReal, ← ENNReal.ofReal_mul hcdet_pos.le,
      div_mul_cancel₀ _ hω_pos.ne']⟩, hvol_eq, fun C hC ↦ ?_⟩
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hsu_ball : s • u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs_pos.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) hs_pos.le).trans (by linarith)
  have heq : c +ᵥ (((EuclideanSpace.equiv (Fin d) ℝ).symm ∘ (s • Q).mulVec ∘
      EuclideanSpace.equiv (Fin d) ℝ) u) = c + Matrix.toEuclideanLin Q (s • u) := by
    rw [hlin_eq, vadd_eq_add, map_smul, LinearMap.smul_apply, map_smul]
  change c +ᵥ (((EuclideanSpace.equiv (Fin d) ℝ).symm ∘ (s • Q).mulVec ∘
      EuclideanSpace.equiv (Fin d) ℝ) u) ∈ C
  rw [heq]
  exact hC (s • u) hsu_ball

/-- **Quantitative weak `ε`-net theorem for ellipsoids (Jung–Naszódi 2022).**
For every dimension `d ≥ 1`, there exists `f : ℝ → ℕ` (depending only on `d` and `ε`) such that
for every target volume `v > 0`, every finite family `ℱ` of convex sets in
`EuclideanSpace ℝ (Fin d)`, every finite family `ℰ` of ellipsoids of volume `ENNReal.ofReal v`,
every `ε ∈ (0, 1]`, and every probability weight `w` on `ℰ` such that every `C ∈ ℱ` contains
weight at least `ε` of ellipsoids in `ℰ`, there exists a finite family `𝒮` of ellipsoids of
volume `ENNReal.ofReal v` with `𝒮.card ≤ f ε` such that every `C ∈ ℱ` contains some `S ∈ 𝒮`. -/
theorem exists_weak_eps_net_ellipsoid {d : ℕ} (hd : 1 ≤ d) :
    ∃ f : ℝ → ℕ,
      ∀ {v : ℝ}, 0 < v →
        ∀ (ℱ ℰ : Finset (Set (EuclideanSpace ℝ (Fin d)))),
          (∀ C ∈ ℱ, Convex ℝ C) →
          (∀ E ∈ ℰ, IsEllipsoid E ∧ volume E = ENNReal.ofReal v) →
          ∀ {ε : ℝ}, ε ∈ Set.Ioc (0 : ℝ) 1 →
            ∀ (w : Set (EuclideanSpace ℝ (Fin d)) → ℝ),
              (∀ E ∈ ℰ, 0 ≤ w E) →
              (∑ E ∈ ℰ, w E = 1) →
              (∀ C ∈ ℱ, ε ≤ ∑ E ∈ ℰ, {E' | E' ⊆ C}.indicator w E) →
              ∃ 𝒮 : Finset (Set (EuclideanSpace ℝ (Fin d))),
                𝒮.card ≤ f ε ∧
                (∀ S ∈ 𝒮, IsEllipsoid S ∧ volume S = ENNReal.ofReal v) ∧
                ∀ C ∈ ℱ, ∃ S ∈ 𝒮, S ⊆ C := by
  let D := d + d * d
  obtain ⟨f, hf⟩ := exists_weak_eps_net_points D
  refine ⟨f, ?_⟩
  intro v hv ℱ ℰ hℱ_conv hℰ_ell ε hε w hw0 hw1 hheavy
  classical
  let ell (p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :
      Set (EuclideanSpace ℝ (Fin d)) :=
    p.1 +ᵥ ((EuclideanSpace.equiv (Fin d) ℝ).symm ∘ p.2.mulVec ∘
      EuclideanSpace.equiv (Fin d) ℝ) '' Metric.closedBall 0 1
  have hrep : ∀ E ∈ ℰ, ∃ p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ,
      p.2.PosDef ∧ E = ell p ∧
      volume E = ENNReal.ofReal p.2.det *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := fun E hE ↦ by
    obtain ⟨c, Q, hQ, hEq, hvol⟩ := isEllipsoid_iff_exists_posDef.mp (hℰ_ell E hE).1
    exact ⟨(c, Q), hQ, hEq, hvol⟩
  let param : Set (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
    fun E ↦ if hE : E ∈ ℰ then (hrep E hE).choose else (0, 1)
  have hparam_pd : ∀ E ∈ ℰ, (param E).2.PosDef := fun E hE ↦ by
    dsimp only [param]; split_ifs; exact (hrep E hE).choose_spec.1
  have hparam_eq : ∀ E ∈ ℰ, E = ell (param E) := fun E hE ↦ by
    dsimp only [param]; split_ifs; exact (hrep E hE).choose_spec.2.1
  have hparam_vol : ∀ E ∈ ℰ, volume E = ENNReal.ofReal (param E).2.det *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := fun E hE ↦ by
    dsimp only [param]; split_ifs; exact (hrep E hE).choose_spec.2.2
  set ω : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos (isEllipsoid_closedBall_one.measure_pos volume).ne'
    (isEllipsoid_closedBall_one.measure_ne_top volume)
  have hω_ofReal : ENNReal.ofReal ω =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.ofReal_toReal (isEllipsoid_closedBall_one.measure_ne_top volume)
  set cdet : ℝ := v / ω
  have hcdet_pos : 0 < cdet := div_pos hv hω_pos
  have hparam_det : ∀ E ∈ ℰ, (param E).2.det = cdet := fun E hE ↦ by
    have hvol := hparam_vol E hE
    rw [(hℰ_ell E hE).2, ← hω_ofReal, ← ENNReal.ofReal_mul (hparam_pd E hE).det_pos.le] at hvol
    exact (eq_div_iff hω_pos.ne').mpr ((ENNReal.ofReal_eq_ofReal_iff hv.le
      (mul_nonneg (hparam_pd E hE).det_pos.le hω_pos.le)).mp hvol).symm
  let P : Finset (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) := ℰ.image param
  let wP : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ → ℝ :=
    fun p ↦ ∑ E ∈ ℰ.filter (fun E ↦ param E = p), w E
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) = D := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self, mul_one]
  obtain ⟨T, hT_hull, hT_card, hT_net⟩ := hf hfin P wP
    (fun _ _ ↦ Finset.sum_nonneg fun E hE ↦ hw0 E (Finset.mem_filter.mp hE).1)
    ((Finset.sum_fiberwise_of_maps_to (s := ℰ) (t := P) (g := param) (f := w)
      (fun E hE ↦ Finset.mem_image_of_mem param hE)).trans hw1) hε
  have hT_pd_det : ∀ p ∈ T, p.2.PosDef ∧ cdet ≤ p.2.det := fun p hp ↦ by
    obtain ⟨α, hα0, hα1, hαsum⟩ := Finset.mem_convexHull'.mp (hT_hull (Finset.mem_coe.mpr hp))
    have hcombo := det_posDef_convexCombo_ge hd P Prod.snd α hcdet_pos
      (fun x hx ↦ let ⟨E, hE, h⟩ := Finset.mem_image.mp hx; h ▸ hparam_pd E hE) hα0 hα1
      (fun x hx ↦ let ⟨E, hE, h⟩ := Finset.mem_image.mp hx; h ▸ (hparam_det E hE).ge)
    have hsnd : ∑ x ∈ P, α x • x.2 = p.2 := by
      have h := congrArg Prod.snd hαsum; rwa [Prod.snd_sum] at h
    rwa [hsnd] at hcombo
  let shrink (p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :
      Set (EuclideanSpace ℝ (Fin d)) :=
    ell (p.1, (cdet / p.2.det) ^ ((d : ℝ)⁻¹) • p.2)
  refine ⟨T.image shrink, Finset.card_image_le.trans hT_card, ?_, ?_⟩
  · intro S hS
    obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hQ_pd, hQ_det⟩ := hT_pd_det p hpT
    have hshr := ellipsoid_shrink_volume_and_subset hd hv p.1 hQ_pd hQ_det
    exact ⟨hshr.1, hshr.2.1⟩
  · intro C hC
    let K : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
      {p | ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        p.1 + Matrix.toEuclideanLin p.2 u ∈ C}
    have hK_heavy : ε ≤ ∑ p ∈ P, K.indicator wP p := by
      have hmem_K : ∀ E ∈ ℰ, param E ∈ K ↔ E ⊆ C := fun E hE ↦ by
        conv_rhs => rw [hparam_eq E hE]
        constructor
        · rintro hpK _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact hpK u hu
        · intro hsub u hu; exact hsub ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hsum_eq : ∑ p ∈ P, K.indicator wP p = ∑ E ∈ ℰ, {E' | E' ⊆ C}.indicator w E := by
        calc ∑ p ∈ P, K.indicator wP p
            = ∑ p ∈ P, ∑ E ∈ ℰ.filter (fun E ↦ param E = p), K.indicator (fun _ ↦ w E) p :=
              Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ K <;> simp [hp, wP]
          _ = ∑ p ∈ P, ∑ E ∈ ℰ.filter (fun E ↦ param E = p), {E' | E' ⊆ C}.indicator w E :=
              Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun E hE ↦ by
                have hEℰ : E ∈ ℰ := (Finset.mem_filter.mp hE).1
                have hEp : param E = p := (Finset.mem_filter.mp hE).2
                by_cases hsub : E ⊆ C
                · have hpK : p ∈ K := hEp ▸ (hmem_K E hEℰ).mpr hsub; simp [hpK, hsub]
                · have hpK : p ∉ K := fun h ↦ hsub ((hmem_K E hEℰ).mp (hEp.symm ▸ h))
                  simp [hpK, hsub]
          _ = ∑ E ∈ ℰ, {E' | E' ⊆ C}.indicator w E :=
              Finset.sum_fiberwise_of_maps_to (fun E hE ↦ Finset.mem_image_of_mem param hE) _
      exact hsum_eq ▸ hheavy C hC
    obtain ⟨p, hpK, hpT⟩ := hT_net K (convex_setOf_ellipsoid_subset (hℱ_conv C hC)) hK_heavy
    obtain ⟨hQ_pd, hQ_det⟩ := hT_pd_det p (Finset.mem_coe.mp hpT)
    exact ⟨shrink p, Finset.mem_image_of_mem shrink (Finset.mem_coe.mp hpT),
      (ellipsoid_shrink_volume_and_subset hd hv p.1 hQ_pd hQ_det).2.2 C hpK⟩

end WeakEpsNetEllipsoid

/-! ### Quantitative weak `ε`-net theorem for diameter (Soberón 2016) -/

section WeakEpsNetDiameter

private lemma exists_coord_diff_ge_of_ediam_ge {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 0 < v)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : ENNReal.ofReal v ≤ Metric.ediam A) :
    ∃ (j : Fin d) (x y : EuclideanSpace ℝ (Fin d)),
      x ∈ A ∧ y ∈ A ∧ v / (2 * Real.sqrt d) ≤ y j - x j := by
  have hv2_lt : ENNReal.ofReal (v / 2) < Metric.ediam A :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hv).mpr (by linarith)) hA
  have hex : ∃ x ∈ A, ∃ y ∈ A, ENNReal.ofReal (v / 2) < edist x y := by
    by_contra! hall
    exact not_lt_of_ge (Metric.ediam_le fun x hx y hy ↦ hall x hx y hy) hv2_lt
  obtain ⟨x, hxA, y, hyA, hdist_gt⟩ := hex
  rw [edist_dist] at hdist_gt
  have hdist_real : v / 2 < dist x y := by
    by_contra hle; push Not at hle
    exact not_le_of_gt hdist_gt (ENNReal.ofReal_le_ofReal hle)
  have hsq : (v / 2) ^ 2 < ∑ j : Fin d, (y j - x j) ^ 2 := by
    have hdist_sq : dist x y ^ 2 = ∑ j : Fin d, (y j - x j) ^ 2 := by
      rw [dist_comm, EuclideanSpace.dist_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.dist_eq, sq_abs]
    rw [← hdist_sq]
    exact pow_lt_pow_left₀ hdist_real (by positivity) (by norm_num)
  have hex_j : ∃ j : Fin d, (v / 2) ^ 2 / (d : ℝ) < (y j - x j) ^ 2 := by
    by_contra! hall
    have hsum_le : ∑ j : Fin d, (y j - x j) ^ 2 ≤ (v / 2) ^ 2 := by
      calc ∑ j : Fin d, (y j - x j) ^ 2
          ≤ ∑ _j : Fin d, (v / 2) ^ 2 / (d : ℝ) := Finset.sum_le_sum fun j _ ↦ hall j
        _ = (d : ℝ) * ((v / 2) ^ 2 / (d : ℝ)) := by simp
        _ = (v / 2) ^ 2 := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
    linarith
  obtain ⟨j, hj⟩ := hex_j
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have habs : v / (2 * Real.sqrt d) < |y j - x j| := by
    have hsq_eq : (v / (2 * Real.sqrt d)) ^ 2 = (v / 2) ^ 2 / (d : ℝ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), div_pow]; ring
    have hsq_lt : (v / (2 * Real.sqrt d)) ^ 2 < |y j - x j| ^ 2 := by
      rw [hsq_eq, sq_abs]; exact hj
    nlinarith [abs_nonneg (y j - x j), div_nonneg hv.le (mul_nonneg zero_le_two hsqrt_pos.le)]
  rcases le_or_gt 0 (y j - x j) with hnn | hneg
  · rw [abs_of_nonneg hnn] at habs; exact ⟨j, x, y, hxA, hyA, habs.le⟩
  · rw [abs_of_neg hneg] at habs; exact ⟨j, y, x, hyA, hxA, by linarith⟩

private lemma exists_coord_segment_net {d : ℕ} {g : ℝ → ℕ}
    (hg : ∀ (P : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ x ∈ P, 0 ≤ w x) → (∑ x ∈ P, w x = 1) →
        ∀ {ε : ℝ}, ε ∈ Set.Ioc (0 : ℝ) 1 →
          ∃ T : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
            (T : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ⊆
              convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ∧
            T.card ≤ g ε ∧
            ∀ C : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), Convex ℝ C →
              ε ≤ ∑ x ∈ P, C.indicator w x →
              (C ∩ (T : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))).Nonempty)
    {L : ℝ} {j : Fin d} {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    {ℱ 𝒞j : Finset (Set (EuclideanSpace ℝ (Fin d)))} (hℱ_conv : ∀ C ∈ ℱ, Convex ℝ C)
    {w : Set (EuclideanSpace ℝ (Fin d)) → ℝ} (hw0 : ∀ A ∈ 𝒞j, 0 ≤ w A)
    (hWle : ∑ A ∈ 𝒞j, w A ≤ 1)
    {pair : Set (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hmem₁ : ∀ A ∈ 𝒞j, (pair A).1 ∈ A) (hmem₂ : ∀ A ∈ 𝒞j, (pair A).2 ∈ A)
    (hdiff : ∀ A ∈ 𝒞j, L ≤ (pair A).2 j - (pair A).1 j) :
    ∃ 𝒮j : Finset (Set (EuclideanSpace ℝ (Fin d))),
      𝒮j.card ≤ g δ ∧
      (∀ S ∈ 𝒮j, Convex ℝ S ∧ ENNReal.ofReal L ≤ Metric.ediam S) ∧
      ∀ C ∈ ℱ, δ ≤ ∑ A ∈ 𝒞j, {A' | A' ⊆ C}.indicator w A → ∃ S ∈ 𝒮j, S ⊆ C := by
  classical
  set W : ℝ := ∑ A ∈ 𝒞j, w A
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw0
  by_cases hW : W = 0
  · refine ⟨∅, Nat.zero_le _, by simp, fun C _ hC_j ↦ ?_⟩
    exfalso
    have hle : ∑ A ∈ 𝒞j, {A' | A' ⊆ C}.indicator w A ≤ W :=
      Finset.sum_le_sum fun A hA ↦ by by_cases hsub : A ⊆ C <;> simp [hsub, hw0 A hA]
    linarith [hδ.1]
  have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW)
  let Pj : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := 𝒞j.image pair
  let wPj : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ (∑ A ∈ 𝒞j.filter (fun A ↦ pair A = p), w A) / W
  obtain ⟨Tj, hTj_hull, hTj_card, hTj_net⟩ := hg Pj wPj
    (fun _ _ ↦ div_nonneg
      (Finset.sum_nonneg fun A hA ↦ hw0 A (Finset.mem_filter.mp hA).1) hW_pos.le)
    (by
      rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to (s := 𝒞j) (t := Pj) (g := pair)
        (f := w) (fun A hA ↦ Finset.mem_image_of_mem pair hA)]
      exact div_self hW_pos.ne') hδ
  have hTj_diff : ∀ p ∈ Tj, L ≤ p.2 j - p.1 j := fun p hp ↦ by
    let H : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      {q | L ≤ q.2 j - q.1 j}
    have hH_conv : Convex ℝ H := fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ by
      change L ≤ (a • q₁.2 + b • q₂.2) j - (a • q₁.1 + b • q₂.1) j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc L = a * L + b * L := by rw [← add_mul, hab, one_mul]
        _ ≤ a * (q₁.2 j - q₁.1 j) + b * (q₂.2 j - q₂.1 j) :=
          add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
        _ = a * q₁.2 j + b * q₂.2 j - (a * q₁.1 j + b * q₂.1 j) := by ring
    have hPj_H : (Pj : Set _) ⊆ H := by
      rintro _ hpP
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hpP)
      exact hdiff A hA
    exact convexHull_min hPj_H hH_conv (hTj_hull (Finset.mem_coe.mpr hp))
  let seg (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      Set (EuclideanSpace ℝ (Fin d)) := segment ℝ p.1 p.2
  refine ⟨Tj.image seg, Finset.card_image_le.trans hTj_card, ?_, ?_⟩
  · intro S hS
    obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hS
    refine ⟨convex_segment p.1 p.2, ?_⟩
    have hdist_ge : L ≤ dist p.1 p.2 :=
      calc L ≤ p.2 j - p.1 j := hTj_diff p hpT
        _ ≤ |p.2 j - p.1 j| := le_abs_self _
        _ = ‖(p.2 - p.1) j‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
        _ ≤ ‖p.2 - p.1‖ := PiLp.norm_apply_le (p.2 - p.1) j
        _ = dist p.1 p.2 := by rw [dist_comm, dist_eq_norm]
    calc ENNReal.ofReal L ≤ ENNReal.ofReal (dist p.1 p.2) := ENNReal.ofReal_le_ofReal hdist_ge
      _ = edist p.1 p.2 := (edist_dist p.1 p.2).symm
      _ ≤ Metric.ediam (segment ℝ p.1 p.2) :=
        Metric.edist_le_ediam_of_mem (left_mem_segment ℝ p.1 p.2) (right_mem_segment ℝ p.1 p.2)
  · intro C hC hC_j
    let KC : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := C ×ˢ C
    have hKC_heavy : δ ≤ ∑ p ∈ Pj, KC.indicator wPj p := by
      have hstep1 : ∑ p ∈ Pj, KC.indicator wPj p =
          (∑ p ∈ Pj, ∑ A ∈ 𝒞j.filter (fun A ↦ pair A = p), KC.indicator (fun _ ↦ w A) p) / W := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ KC <;> simp [hp, wPj]
      rw [hstep1]
      have hnum_ge : ∑ A ∈ 𝒞j, {A' | A' ⊆ C}.indicator w A ≤
          ∑ p ∈ Pj, ∑ A ∈ 𝒞j.filter (fun A ↦ pair A = p), KC.indicator (fun _ ↦ w A) p := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := 𝒞j) (t := Pj) (g := pair)
          (fun A hA ↦ Finset.mem_image_of_mem pair hA)]
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun A hA ↦ ?_
        have hA' : A ∈ 𝒞j := (Finset.mem_filter.mp hA).1
        have hAp : pair A = p := (Finset.mem_filter.mp hA).2
        by_cases hsub : A ⊆ C
        · have hpKC : p ∈ KC := hAp ▸ ⟨hsub (hmem₁ A hA'), hsub (hmem₂ A hA')⟩
          simp [hpKC, hsub]
        · rw [Set.indicator_of_notMem (show A ∉ {A' | A' ⊆ C} from hsub)]
          exact Set.indicator_nonneg (fun _ _ ↦ hw0 A hA') p
      calc δ ≤ ∑ A ∈ 𝒞j, {A' | A' ⊆ C}.indicator w A := hC_j
        _ ≤ (∑ A ∈ 𝒞j, {A' | A' ⊆ C}.indicator w A) / W :=
          le_div_self (hδ.1.le.trans hC_j) hW_pos hWle
        _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hW_pos.le
    obtain ⟨p, hpKC, hpT⟩ := hTj_net KC ((hℱ_conv C hC).prod (hℱ_conv C hC)) hKC_heavy
    exact ⟨seg p, Finset.mem_image_of_mem seg (Finset.mem_coe.mp hpT),
      (hℱ_conv C hC).segment_subset hpKC.1 hpKC.2⟩

/-- **Quantitative weak `ε`-net theorem for diameter (Soberón 2016).**
For every dimension `d ≥ 1`, there exists `f : ℝ → ℕ` (depending only on `d` and `ε`) such that
for every `v > 0`, every finite family `ℱ` of convex sets in `EuclideanSpace ℝ (Fin d)`, every
finite family `𝒞` of convex sets of extended diameter at least `ENNReal.ofReal v`, every
`ε ∈ (0, 1]`, and every probability weight `w` on `𝒞` such that every `C ∈ ℱ` contains weight at
least `ε` of sets in `𝒞`, there exists a finite family `𝒮` of convex sets (segments) with
`𝒮.card ≤ f ε`, `∀ S ∈ 𝒮, Convex ℝ S ∧ ENNReal.ofReal (v / (2 * Real.sqrt d)) ≤ Metric.ediam S`,
and `∀ C ∈ ℱ, ∃ S ∈ 𝒮, S ⊆ C`. -/
theorem exists_weak_eps_net_diameter {d : ℕ} (hd : 1 ≤ d) :
    ∃ f : ℝ → ℕ,
      ∀ {v : ℝ}, 0 < v →
        ∀ (ℱ 𝒞 : Finset (Set (EuclideanSpace ℝ (Fin d)))),
          (∀ C ∈ ℱ, Convex ℝ C) →
          (∀ A ∈ 𝒞, Convex ℝ A ∧ ENNReal.ofReal v ≤ Metric.ediam A) →
          ∀ {ε : ℝ}, ε ∈ Set.Ioc (0 : ℝ) 1 →
            ∀ (w : Set (EuclideanSpace ℝ (Fin d)) → ℝ),
              (∀ A ∈ 𝒞, 0 ≤ w A) →
              (∑ A ∈ 𝒞, w A = 1) →
              (∀ C ∈ ℱ, ε ≤ ∑ A ∈ 𝒞, {A' | A' ⊆ C}.indicator w A) →
              ∃ 𝒮 : Finset (Set (EuclideanSpace ℝ (Fin d))),
                𝒮.card ≤ f ε ∧
                (∀ S ∈ 𝒮, Convex ℝ S ∧
                  ENNReal.ofReal (v / (2 * Real.sqrt d)) ≤ Metric.ediam S) ∧
                ∀ C ∈ ℱ, ∃ S ∈ 𝒮, S ⊆ C := by
  obtain ⟨g, hg⟩ := exists_weak_eps_net_points (2 * d)
  refine ⟨fun ε ↦ d * g (ε / (d : ℝ)), ?_⟩
  intro v hv ℱ 𝒞 hℱ_conv h𝒞_diam ε hε w hw0 hw1 hheavy
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hεd : ε / (d : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos hε.1 hd_pos, (div_le_one hd_pos).mpr (hε.2.trans (by exact_mod_cast hd))⟩
  have hpick : ∀ A ∈ 𝒞, ∃ (j : Fin d) (x y : EuclideanSpace ℝ (Fin d)),
      x ∈ A ∧ y ∈ A ∧ v / (2 * Real.sqrt d) ≤ y j - x j :=
    fun A hA ↦ exists_coord_diff_ge_of_ediam_ge hd hv (h𝒞_diam A hA).2
  let coord : Set (EuclideanSpace ℝ (Fin d)) → Fin d :=
    fun A ↦ if hA : A ∈ 𝒞 then (hpick A hA).choose else ⟨0, by omega⟩
  let pair : Set (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun A ↦ if hA : A ∈ 𝒞 then
      ((hpick A hA).choose_spec.choose, (hpick A hA).choose_spec.choose_spec.choose)
    else (0, 0)
  have hpair_mem₁ : ∀ A ∈ 𝒞, (pair A).1 ∈ A := fun A hA ↦ by
    dsimp only [pair]; split_ifs; exact (hpick A hA).choose_spec.choose_spec.choose_spec.1
  have hpair_mem₂ : ∀ A ∈ 𝒞, (pair A).2 ∈ A := fun A hA ↦ by
    dsimp only [pair]; split_ifs; exact (hpick A hA).choose_spec.choose_spec.choose_spec.2.1
  have hpair_diff : ∀ A ∈ 𝒞,
      v / (2 * Real.sqrt d) ≤ (pair A).2 (coord A) - (pair A).1 (coord A) := fun A hA ↦ by
    dsimp only [pair, coord]; split_ifs; exact (hpick A hA).choose_spec.choose_spec.choose_spec.2.2
  let 𝒞j (j : Fin d) : Finset (Set (EuclideanSpace ℝ (Fin d))) :=
    𝒞.filter (fun A ↦ coord A = j)
  have hfin2d :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = 2 * d := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, two_mul]
  have hcoord_net : ∀ j : Fin d,
      ∃ 𝒮j : Finset (Set (EuclideanSpace ℝ (Fin d))),
        𝒮j.card ≤ g (ε / (d : ℝ)) ∧
        (∀ S ∈ 𝒮j, Convex ℝ S ∧ ENNReal.ofReal (v / (2 * Real.sqrt d)) ≤ Metric.ediam S) ∧
        ∀ C ∈ ℱ, ε / (d : ℝ) ≤ ∑ A ∈ 𝒞j j, {A' | A' ⊆ C}.indicator w A →
          ∃ S ∈ 𝒮j, S ⊆ C := fun j ↦
    exists_coord_segment_net (hg hfin2d) hεd hℱ_conv
      (fun A hA ↦ hw0 A (Finset.mem_filter.mp hA).1)
      (hw1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun A hA _ ↦ hw0 A hA)
      (fun A hA ↦ hpair_mem₁ A (Finset.mem_filter.mp hA).1)
      (fun A hA ↦ hpair_mem₂ A (Finset.mem_filter.mp hA).1)
      (fun A hA ↦ (Finset.mem_filter.mp hA).2 ▸ hpair_diff A (Finset.mem_filter.mp hA).1)
  choose 𝒮fam h𝒮card h𝒮prop h𝒮hit using hcoord_net
  refine ⟨Finset.univ.biUnion 𝒮fam, ?_, ?_, ?_⟩
  · calc (Finset.univ.biUnion 𝒮fam).card ≤ ∑ j : Fin d, (𝒮fam j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin d, g (ε / (d : ℝ)) := Finset.sum_le_sum fun j _ ↦ h𝒮card j
      _ = d * g (ε / (d : ℝ)) := by simp
  · intro S hS
    obtain ⟨j, -, hSj⟩ := Finset.mem_biUnion.mp hS
    exact h𝒮prop j S hSj
  · intro C hC
    have hsum_split : ∑ j : Fin d, ∑ A ∈ 𝒞j j, {A' | A' ⊆ C}.indicator w A =
        ∑ A ∈ 𝒞, {A' | A' ⊆ C}.indicator w A :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have hex_j : ∃ j : Fin d, ε / (d : ℝ) ≤ ∑ A ∈ 𝒞j j, {A' | A' ⊆ C}.indicator w A := by
      by_contra! hall
      have hlt : ∑ j : Fin d, ∑ A ∈ 𝒞j j, {A' | A' ⊆ C}.indicator w A < ε := by
        calc ∑ j : Fin d, ∑ A ∈ 𝒞j j, {A' | A' ⊆ C}.indicator w A
            < ∑ _j : Fin d, (ε / (d : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j _ ↦ hall j
          _ = (d : ℝ) * (ε / (d : ℝ)) := by simp
          _ = ε := mul_div_cancel₀ ε hd_pos.ne'
      rw [hsum_split] at hlt
      exact not_le_of_gt hlt (hheavy C hC)
    obtain ⟨j, hj⟩ := hex_j
    obtain ⟨S, hSj, hSC⟩ := h𝒮hit j C hC hj
    exact ⟨S, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hSj⟩, hSC⟩

end WeakEpsNetDiameter

/-! ### Concrete witnesses -/

section Witnesses

/-- Concrete witness for `Convex.exists_weak_eps_net_points` in dimension `1`: on `{0, 1, 2} ⊆ ℝ`
with uniform weights and `ε = 1 / 2`, the singleton `{1}` lies inside `convexHull ℝ {0, 1, 2}` and
intersects every convex subset of `ℝ` capturing weight at least `1 / 2`. -/
theorem exists_weak_eps_net_points_real_witness :
    let P : Finset ℝ := {0, 1, 2}
    let w : ℝ → ℝ := fun _ ↦ (1 / 3 : ℝ)
    (∀ x ∈ P, 0 ≤ w x) ∧
    (∑ x ∈ P, w x = 1) ∧
    ∃ T : Finset ℝ,
      (T : Set ℝ) ⊆ convexHull ℝ (P : Set ℝ) ∧
      T.card = 1 ∧
      ∀ C : Set ℝ, Convex ℝ C →
        (1 / 2 : ℝ) ≤ ∑ x ∈ P, C.indicator w x →
        (C ∩ (T : Set ℝ)).Nonempty := by
  refine ⟨fun _ _ ↦ by norm_num, by norm_num, {1}, ?_, rfl, ?_⟩
  · intro x hx
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact subset_convexHull ℝ (({0, 1, 2} : Finset ℝ) : Set ℝ) (by simp)
  · intro C hC hwt
    by_cases h1 : (1 : ℝ) ∈ C
    · exact ⟨1, h1, by simp⟩
    · exfalso
      have h02 : (0 : ℝ) ∈ C ∧ (2 : ℝ) ∈ C := by
        have hsum : ∑ x ∈ ({0, 1, 2} : Finset ℝ), C.indicator (fun _ ↦ (1 / 3 : ℝ)) x =
            C.indicator (fun _ ↦ (1 / 3 : ℝ)) 0 +
            C.indicator (fun _ ↦ (1 / 3 : ℝ)) 1 +
            C.indicator (fun _ ↦ (1 / 3 : ℝ)) 2 := by
          simp [Finset.sum_insert, add_assoc]
        rw [hsum, Set.indicator_of_notMem h1, add_zero] at hwt
        constructor
        · by_contra h0
          rw [Set.indicator_of_notMem h0, zero_add] at hwt
          have hle : C.indicator (fun _ ↦ (1 / 3 : ℝ)) 2 ≤ 1 / 3 := by
            by_cases h2 : (2 : ℝ) ∈ C <;> simp [h2]
          linarith
        · by_contra h2
          rw [Set.indicator_of_notMem h2, add_zero] at hwt
          have hle : C.indicator (fun _ ↦ (1 / 3 : ℝ)) 0 ≤ 1 / 3 := by
            by_cases h0 : (0 : ℝ) ∈ C <;> simp [h0]
          linarith
      have hmid : (1 : ℝ) = (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) := by norm_num
      exact h1 (hmid ▸ hC h02.1 h02.2 (by norm_num) (by norm_num) (by norm_num))

/-- Concrete witness for `Convex.det_posDef_convexCombo_ge` on `2 × 2` diagonal positive-definite
matrices `diag(1, 4)` and `diag(4, 1)` (each of determinant `4`): their midpoint `diag(5/2, 5/2)`
is positive definite with determinant `25 / 4 ≥ 4`. -/
theorem det_posDef_convexCombo_ge_finTwo_witness :
    let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i ↦ if i = 0 then Matrix.diagonal ![1, 4] else Matrix.diagonal ![4, 1]
    let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    (∑ i : Fin 2, w i • Q i).PosDef ∧ (4 : ℝ) ≤ (∑ i : Fin 2, w i • Q i).det := by
  refine det_posDef_convexCombo_ge (d := 2) (by decide) Finset.univ
    (fun i : Fin 2 ↦ if i = 0 then Matrix.diagonal ![1, 4] else Matrix.diagonal ![4, 1])
    (fun _ ↦ (1 / 2 : ℝ)) (by norm_num) ?_ (fun _ _ ↦ by norm_num) (by norm_num) ?_
  · intro i _
    fin_cases i
    · change (Matrix.diagonal ![1, 4]).PosDef
      rw [Matrix.posDef_diagonal_iff]
      intro j; fin_cases j <;> norm_num
    · change (Matrix.diagonal ![4, 1]).PosDef
      rw [Matrix.posDef_diagonal_iff]
      intro j; fin_cases j <;> norm_num
  · intro i _
    fin_cases i
    · simp [Matrix.det_diagonal]
    · simp [Matrix.det_diagonal]

end Witnesses

end Convex
