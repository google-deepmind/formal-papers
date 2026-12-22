/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.AlpernStage

import PaperLib.Dynamics.Ergodic.RokhlinAlpern.SetwiseFrobenius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inductive Extension Step for Alpern's Countable Multitower Theorem

This module proves the single-stage tower extension lemma
`PaperLib.MeasureTheory.exists_next_alpernStage`, unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), used in the proof of Alpern's countable multitower
theorem (`PaperLib.Dynamics.Ergodic.RokhlinAlpern.CountableAlpern`): given a finite stage `cur`
of `m ≥ 1` towers capturing `> 3/4` of the total mass with setwise-coprime heights
`h 0, ..., h (m-1)`, one can re-tile a small fraction of long Kakutani return columns into
`h 0, ..., h m` so that the resulting stage `next` has exact normalized tower shares
`a j / ∑ i ≤ m, a i` while perturbing each existing tower base `cur.B j` by at most
`6 * a m * μ Set.univ` in symmetric difference.

## Main declarations

- `PaperLib.MeasureTheory.exists_next_alpernStage`: single-step extension of a finite
  `AlpernStage` with controlled base perturbation.

## References

- S. Alpern, *Generic properties of measure preserving homeomorphisms*, in *Ergodic Theory*,
  Lecture Notes in Mathematics, vol. 729, Springer, 1979, `doi:10.1007/bfb0063279`.
- S. Alpern, *Return times and conjugates of an antiperiodic transformation*, Ergodic Theory and
  Dynamical Systems **1** (1981), 135–143, `doi:10.1017/s0143385700009172`.
- S. Eigen and V. S. Prasad, *Multiple Rokhlin tower theorem: a simple proof*, New York J. Math.
  (1997).
- S. Alpern and V. S. Prasad, *Typical Dynamics of Volume Preserving Homeomorphisms*, Cambridge
  University Press, 2001, `doi:10.1017/cbo9780511543180`.
- D. J. Rudolph, *Fundamentals of Measurable Dynamics: Ergodic Theory on Lebesgue Spaces*,
  Clarendon Press, Oxford, 1990.
* Valery V. Ryzhikov, *Slow convergences of ergodic averages*, arXiv:2211.06599 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open _root_.MeasureTheory Filter Function Set
open scoped ENNReal

namespace PaperLib.MeasureTheory

section AlpernStep

private lemma measurableEmbedding_iterate {Y : Type*} [MeasurableSpace Y] {f : Y → Y}
    (hf : MeasurableEmbedding f) (n : ℕ) : MeasurableEmbedding f^[n] :=
  Nat.rec MeasurableEmbedding.id (fun _ ih ↦ by simpa only [iterate_succ] using ih.comp hf) n

private lemma measurableSet_image_iterate {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y) (n : ℕ)
    {B : Set Y} (hB : MeasurableSet B) : MeasurableSet ((T : Y → Y)^[n] '' B) :=
  (measurableEmbedding_iterate T.measurableEmbedding n).measurableSet_image.mpr hB

private lemma measurableEquiv_iterate_symm_apply {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y)
    (n : ℕ) (y : Y) : (T : Y → Y)^[n] ((T.symm : Y → Y)^[n] y) = y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply, ih (T.symm y), T.apply_symm_apply]

private lemma measurableEquiv_symm_iterate_apply {Y : Type*} [MeasurableSpace Y] (T : Y ≃ᵐ Y)
    (n : ℕ) (y : Y) : (T.symm : Y → Y)^[n] ((T : Y → Y)^[n] y) = y :=
  measurableEquiv_iterate_symm_apply T.symm n y

private lemma measurableEquiv_iterate_image_eq_preimage {Y : Type*} [MeasurableSpace Y]
    (T : Y ≃ᵐ Y) (n : ℕ) (B : Set Y) :
    (T : Y → Y)^[n] '' B = (T.symm : Y → Y)^[n] ⁻¹' B := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨(T.symm : Y → Y)^[n] y, hy, measurableEquiv_iterate_symm_apply T n y⟩⟩
  rintro ⟨z, hz, rfl⟩
  simpa only [mem_preimage, measurableEquiv_symm_iterate_apply] using hz

private lemma measurePreserving_image_iterate {Y : Type*} [MeasurableSpace Y] {T : Y ≃ᵐ Y}
    {ν : Measure Y} (hT : MeasurePreserving T ν ν) {B : Set Y} (hB : MeasurableSet B) (n : ℕ) :
    ν ((T : Y → Y)^[n] '' B) = ν B := by
  rw [measurableEquiv_iterate_image_eq_preimage,
    ((hT.symm T).iterate n).measure_preimage hB.nullMeasurableSet]

private lemma add_sub_mod_cancel {B : ℕ} (hB : 0 < B) (v : ℕ) (x : Fin B) :
    (v + B - (v + B - x.val) % B) % B = x.val := by
  have hxlt : x.val < B := x.isLt
  have hdiv : (v / B) * B + v % B = v := by rw [mul_comm, Nat.div_add_mod]
  have hmod : v % B < B := Nat.mod_lt v hB
  rcases lt_or_ge (v % B) x.val with hlt | hle
  · have h1 : v + B - x.val = (v / B) * B + (v % B + B - x.val) := by omega
    have hmod1 : (v + B - x.val) % B = v % B + B - x.val := by
      rw [h1, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h2 : v + B - (v + B - x.val) % B = (v / B) * B + x.val := by
      rw [hmod1]
      omega
    rw [h2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxlt]
  · have h1 : v + B - x.val = (v / B + 1) * B + (v % B - x.val) := by
      rw [Nat.succ_mul]
      omega
    have hmod1 : (v + B - x.val) % B = v % B - x.val := by
      rw [h1, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h2 : v + B - (v + B - x.val) % B = (v / B + 1) * B + x.val := by
      rw [Nat.succ_mul, hmod1]
      omega
    rw [h2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxlt]

private structure WinPlan (X : Type*) where
  R : ℕ
  wt : Fin R → ℝ
  J : Fin R → ℕ → Finset ℕ
  P : Fin R → Set X

/-- Extend an `m`-tower `AlpernStage` to `m + 1` towers while keeping the symmetric difference on
every existing tower base `j < m` bounded by `6 * a m * μ Set.univ`. -/
theorem exists_next_alpernStage {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {T : X ≃ᵐ X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) [IsAperiodic T μ]
    (h : ℕ → ℕ) (hh : ∀ j, 1 ≤ h j)
    (a : ℕ → ℝ) (ha_pos : ∀ j, 0 < a j) (ha_sum : ∑' j, a j = 1) (ha_summ : Summable a)
    (hμ_pos : 0 < μ Set.univ)
    {m : ℕ} (hm_pos : 1 ≤ m) (hsm_low : (3 : ℝ) / 4 < ∑ i ∈ Finset.range m, a i)
    (hgcd_m : (Finset.range m).gcd h = 1)
    (cur : AlpernStage T μ h a m) :
    ∃ next : AlpernStage T μ h a (m + 1),
      ∀ j < m, μ ((next.B j \ cur.B j) ∪ (cur.B j \ next.B j)) ≤
        ENNReal.ofReal (6 * a m) * μ Set.univ := by
  classical
  have : IsAtomless μ := IsAperiodic.isAtomless hT
  have hgcd_next : (Finset.range (m + 1)).gcd h = 1 := by
    rw [Finset.range_add_one, Finset.gcd_insert]
    exact Nat.dvd_one.mp (hgcd_m ▸ Nat.gcd_dvd_right (h m) ((Finset.range m).gcd h))
  let s_m : ℝ := ∑ i ∈ Finset.range m, a i
  let s_next : ℝ := ∑ i ∈ Finset.range (m + 1), a i
  have hs_next_eq : s_next = s_m + a m := Finset.sum_range_succ a m
  have hs_next_le : s_next ≤ 1 := by
    rw [← ha_sum]
    exact ha_summ.sum_le_tsum (Finset.range (m + 1)) fun i _ ↦ (ha_pos i).le
  have hs_m_pos : 0 < s_m := by linarith
  have hs_next_pos : 0 < s_next := by linarith [ha_pos m]
  have ham_lt : a m < 1 / 4 := by linarith
  let x_rat : ℝ := 3 * a m / (2 * s_next)
  let y_rat : ℝ := 2 * a m / s_next
  have hxy_lt : x_rat < y_rat := by
    have h1 : 3 * a m / (2 * s_next) < 4 * a m / (2 * s_next) :=
      div_lt_div_of_pos_right (by linarith [ha_pos m]) (by positivity)
    have h2 : 4 * a m / (2 * s_next) = 2 * a m / s_next := by ring
    dsimp [x_rat, y_rat]
    linarith
  have hy_lt_one : y_rat < 1 := by
    rw [div_lt_one hs_next_pos]
    linarith
  have hx_pos : 0 < x_rat :=
    div_pos (mul_pos (by norm_num) (ha_pos m)) (mul_pos (by norm_num) hs_next_pos)
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (2 / (y_rat - x_rat))
  let Bsp : ℕ := max B₀ 1
  have hBsp_pos : 0 < Bsp := lt_of_lt_of_le Nat.zero_lt_one (le_max_right B₀ 1)
  have hBsp_gt : 2 / (y_rat - x_rat) < (Bsp : ℝ) :=
    lt_of_lt_of_le hB₀ (Nat.cast_le.mpr (le_max_left B₀ 1))
  let psp : ℕ := Nat.floor ((Bsp : ℝ) * x_rat) + 1
  have hx_lt_pB : x_rat < (psp : ℝ) / (Bsp : ℝ) := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hBsp_pos), mul_comm]
    simpa [psp] using Nat.lt_floor_add_one ((Bsp : ℝ) * x_rat)
  have hpB_lt_y : (psp : ℝ) / (Bsp : ℝ) < y_rat := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hBsp_pos)]
    have hfl : (Nat.floor ((Bsp : ℝ) * x_rat) : ℝ) ≤ (Bsp : ℝ) * x_rat :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg Bsp) hx_pos.le)
    have hdiff : 2 < (Bsp : ℝ) * (y_rat - x_rat) :=
      (div_lt_iff₀ (sub_pos.mpr hxy_lt)).mp hBsp_gt
    have hcast : (psp : ℝ) = (Nat.floor ((Bsp : ℝ) * x_rat) : ℝ) + 1 := by simp [psp]
    linarith
  have hpsp_lt_Bsp : psp < Bsp := by
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hBsp_pos)).mp (hpB_lt_y.trans hy_lt_one)
  let Hmax : ℕ := (Finset.range m).sup h
  have hHmax_pos : 1 ≤ Hmax :=
    le_trans (hh 0) (Finset.le_sup (Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one hm_pos)))
  obtain ⟨jmin, hjmin_mem, hjmin_le⟩ := Finset.exists_min_image (Finset.range m) a
    (Finset.nonempty_range_iff.mpr (by omega))
  let amin : ℝ := a jmin
  have hamin_pos : 0 < amin := ha_pos jmin
  have hamin_le_sm : amin ≤ s_m :=
    Finset.single_le_sum (fun i _ ↦ (ha_pos i).le) hjmin_mem
  let cmin : ℝ := a m * amin / (4 * s_m * s_next)
  have hcmin_pos : 0 < cmin :=
    div_pos (mul_pos (ha_pos m) hamin_pos) (mul_pos (mul_pos (by norm_num) hs_m_pos) hs_next_pos)
  obtain ⟨M_til, hM_til_pos, htil⟩ := Dynamics.exists_convex_comb_finsetWordTiling_of_lowerBound
    (Finset.range (m + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) h
    (fun j _ ↦ hh j) hgcd_next hcmin_pos
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt
    ((4 * s_m * s_next * (Bsp : ℝ) * (Hmax : ℝ)) / (a m * amin))
  let Q : ℕ := max Q₀ (Bsp * M_til)
  have hBspM_le_Q : Bsp * M_til ≤ Q := le_max_right Q₀ (Bsp * M_til)
  have hQ_pos : 1 ≤ Q := le_trans (Nat.mul_pos hBsp_pos hM_til_pos) hBspM_le_Q
  have hQ₀_lt : (4 * s_m * s_next * (Bsp : ℝ) * (Hmax : ℝ)) / (a m * amin) < (Q : ℝ) :=
    lt_of_lt_of_le hQ₀ (Nat.cast_le.mpr (le_max_left Q₀ (Bsp * M_til)))
  obtain ⟨dec⟩ := exists_alpernColumnDecomp hT h hh m cur.toFiniteTowerPartition
    Q Bsp hQ_pos hBsp_pos
  let ι := Σ q : ℕ, Fin q → Fin m
  let Aamb := dec.Aamb
  let As := dec.As
  let σNat : ∀ u : ι, Fin u.1 → ℕ := fun u t ↦ (u.2 t).val
  let Hcol : ι → ℕ := fun u ↦ prefixHeight h (σNat u) u.1
  have hAs_sub : ∀ u b, As u b ⊆ Aamb u := fun u b ↦ by
    change dec.As u b ⊆ dec.Aamb u
    rw [← dec.As_union u]
    exact subset_iUnion (dec.As u) b
  let isActiveWin : Fin Bsp → Fin Bsp → Prop := fun b v ↦
    (v.val + Bsp - b.val) % Bsp < psp
  let isRetiledBlock : ∀ (q : ℕ), Fin Bsp → Fin q → Prop := fun q b t ↦
    t.val < Bsp * (q / Bsp) ∧ (t.val / (q / Bsp) + Bsp - b.val) % Bsp < psp
  let Dkeep : ℕ → Set X := fun j ↦
    ⋃ u : ι, ⋃ b : Fin Bsp, ⋃ (t : Fin u.1) (_ : ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j),
      (T : X → X)^[prefixHeight h (σNat u) t.val] '' As u b
  have hDkeep_m : ∀ j, MeasurableSet (Dkeep j) := fun j ↦
    MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun b ↦
      MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_image_iterate T (prefixHeight h (σNat u) t.val) (dec.As_m u b)
  have hDkeep_empty_ge : ∀ j, m ≤ j → Dkeep j = ∅ := fun j hj ↦ by
    ext y
    simp only [Dkeep, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
    intro u b t ⟨_, htj⟩ _
    have ht_lt : (u.2 t).val < m := (u.2 t).isLt
    omega
  have hDkeep_sub : ∀ j < m, Dkeep j ⊆ cur.B j := fun j _ y hy ↦ by
    simp only [Dkeep, mem_iUnion, exists_prop] at hy
    rcases hy with ⟨u, b, t, ⟨_, htj⟩, z, hz, rfl⟩
    rw [← htj]
    exact dec.col_cell_sub u t ⟨z, hAs_sub u b hz, rfl⟩
  have hslice_cell_disj : ∀ {u₁ u₂ : ι} {b₁ b₂ : Fin Bsp} {r₁ r₂ : ℕ},
      r₁ < Hcol u₁ → r₂ < Hcol u₂ → (u₁ ≠ u₂ ∨ b₁ ≠ b₂ ∨ r₁ ≠ r₂) →
      Disjoint ((T : X → X)^[r₁] '' As u₁ b₁) ((T : X → X)^[r₂] '' As u₂ b₂) := by
    intro u₁ u₂ b₁ b₂ r₁ r₂ hr₁ hr₂ hne
    rcases hne with hu | hb | hr
    · exact (dec.col_disj u₁ u₂ r₁ hr₁ r₂ hr₂ (Or.inl hu)).mono
        (Set.image_mono (hAs_sub u₁ b₁)) (Set.image_mono (hAs_sub u₂ b₂))
    · by_cases hu : u₁ = u₂
      · subst hu
        by_cases hr : r₁ = r₂
        · subst hr
          exact Set.disjoint_image_of_injective (T.injective.iterate r₁) (dec.As_disj u₁ hb)
        · exact (dec.col_disj u₁ u₁ r₁ hr₁ r₂ hr₂ (Or.inr hr)).mono
            (Set.image_mono (hAs_sub u₁ b₁)) (Set.image_mono (hAs_sub u₁ b₂))
      · exact (dec.col_disj u₁ u₂ r₁ hr₁ r₂ hr₂ (Or.inl hu)).mono
          (Set.image_mono (hAs_sub u₁ b₁)) (Set.image_mono (hAs_sub u₂ b₂))
    · by_cases hu : u₁ = u₂
      · subst hu
        exact (dec.col_disj u₁ u₁ r₁ hr₁ r₂ hr₂ (Or.inr hr)).mono
          (Set.image_mono (hAs_sub u₁ b₁)) (Set.image_mono (hAs_sub u₁ b₂))
      · exact (dec.col_disj u₁ u₂ r₁ hr₁ r₂ hr₂ (Or.inl hu)).mono
          (Set.image_mono (hAs_sub u₁ b₁)) (Set.image_mono (hAs_sub u₂ b₂))
  have hprefix_lt_Hcol : ∀ (u : ι) (t : Fin u.1), prefixHeight h (σNat u) t.val < Hcol u := by
    intro u t
    have hmono : prefixHeight h (σNat u) (t.val + 1) ≤ Hcol u :=
      prefixHeight_mono h (σNat u) t.isLt
    rw [prefixHeight_succ_lt h (σNat u) t.isLt] at hmono
    have hh_pos := hh (σNat u t)
    change prefixHeight h (σNat u) t.val + h (σNat u ⟨t.val, t.isLt⟩) ≤ Hcol u at hmono
    have hfin : (⟨t.val, t.isLt⟩ : Fin u.1) = t := rfl
    rw [hfin] at hmono
    omega
  have hprefix_inj : ∀ (u : ι) {t₁ t₂ : Fin u.1},
      prefixHeight h (σNat u) t₁.val = prefixHeight h (σNat u) t₂.val → t₁ = t₂ := by
    intro u t₁ t₂ hEq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hmono : prefixHeight h (σNat u) (t₁.val + 1) ≤ prefixHeight h (σNat u) t₂.val :=
        prefixHeight_mono h (σNat u) hlt
      rw [prefixHeight_succ_lt h (σNat u) t₁.isLt] at hmono
      have hh_pos := hh (σNat u t₁)
      have hfin : (⟨t₁.val, t₁.isLt⟩ : Fin u.1) = t₁ := rfl
      rw [hfin] at hmono
      omega
    · have hmono : prefixHeight h (σNat u) (t₂.val + 1) ≤ prefixHeight h (σNat u) t₁.val :=
        prefixHeight_mono h (σNat u) hlt
      rw [prefixHeight_succ_lt h (σNat u) t₂.isLt] at hmono
      have hh_pos := hh (σNat u t₂)
      have hfin : (⟨t₂.val, t₂.isLt⟩ : Fin u.1) = t₂ := rfl
      rw [hfin] at hmono
      omega
  have hDkeep_meas_eq : ∀ j, μ (Dkeep j) = ∑' u : ι, ∑ b : Fin Bsp,
      ((Finset.univ.filter fun t : Fin u.1 ↦
        ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j).card : ℝ≥0∞) * μ (As u b) := by
    intro j
    have hcell_m : ∀ u b (t : Fin u.1),
        MeasurableSet ((T : X → X)^[prefixHeight h (σNat u) t.val] '' As u b) := fun u b t ↦
      measurableSet_image_iterate T (prefixHeight h (σNat u) t.val) (dec.As_m u b)
    rw [measure_iUnion
      (fun u₁ u₂ hu ↦
        Set.disjoint_iUnion_left.mpr fun b₁ ↦ Set.disjoint_iUnion_left.mpr fun t₁ ↦
          Set.disjoint_iUnion_left.mpr fun _ ↦ Set.disjoint_iUnion_right.mpr fun b₂ ↦
          Set.disjoint_iUnion_right.mpr fun t₂ ↦ Set.disjoint_iUnion_right.mpr fun _ ↦
          hslice_cell_disj (hprefix_lt_Hcol u₁ t₁) (hprefix_lt_Hcol u₂ t₂) (Or.inl hu))
      (fun u ↦ MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun t ↦
        MeasurableSet.iUnion fun _ ↦ hcell_m u b t)]
    refine tsum_congr fun u ↦ ?_
    rw [measure_iUnion
      (fun b₁ b₂ hb ↦
        Set.disjoint_iUnion_left.mpr fun t₁ ↦ Set.disjoint_iUnion_left.mpr fun _ ↦
          Set.disjoint_iUnion_right.mpr fun t₂ ↦ Set.disjoint_iUnion_right.mpr fun _ ↦
          hslice_cell_disj (hprefix_lt_Hcol u t₁) (hprefix_lt_Hcol u t₂) (Or.inr (Or.inl hb)))
      (fun b ↦ MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun _ ↦ hcell_m u b t),
      tsum_fintype]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    let s_bt : Finset (Fin u.1) :=
      Finset.univ.filter fun t : Fin u.1 ↦ ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j
    have hunion_eq : (⋃ (t : Fin u.1) (_ : ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j),
        (T : X → X)^[prefixHeight h (σNat u) t.val] '' As u b) =
        ⋃ t ∈ s_bt, (T : X → X)^[prefixHeight h (σNat u) t.val] '' As u b := by
      ext x; simp [s_bt]
    rw [hunion_eq, measure_biUnion_finset
      (fun t₁ _ t₂ _ hne ↦ hslice_cell_disj (hprefix_lt_Hcol u t₁) (hprefix_lt_Hcol u t₂)
        (Or.inr (Or.inr fun hEq ↦ hne (hprefix_inj u hEq))))
      (fun t _ ↦ hcell_m u b t)]
    have hsum_bt : ∑ t ∈ s_bt, μ ((T : X → X)^[prefixHeight h (σNat u) t.val] '' As u b) =
        ∑ _t ∈ s_bt, μ (As u b) :=
      Finset.sum_congr rfl fun t _ ↦ measurePreserving_image_iterate hT (dec.As_m u b) _
    rw [hsum_bt, Finset.sum_const, nsmul_eq_mul]
  have hkeep_count : ∀ (q : ℕ) (t : Fin q),
      (Finset.univ.filter fun b : Fin Bsp ↦ ¬ isRetiledBlock q b t).card =
        if t.val < Bsp * (q / Bsp) then Bsp - psp else Bsp := by
    intro q t
    by_cases ht_lt : t.val < Bsp * (q / Bsp)
    · simp only [ht_lt, reduceIte, isRetiledBlock, true_and, not_lt]
      set v : ℕ := t.val / (q / Bsp)
      let e : Fin Bsp ≃ Fin Bsp :=
        { toFun := fun b ↦ ⟨(v + Bsp - b.val) % Bsp, Nat.mod_lt _ hBsp_pos⟩
          invFun := fun r ↦ ⟨(v + Bsp - r.val) % Bsp, Nat.mod_lt _ hBsp_pos⟩
          left_inv := fun b ↦ Fin.ext (add_sub_mod_cancel hBsp_pos v b)
          right_inv := fun r ↦ Fin.ext (add_sub_mod_cancel hBsp_pos v r) }
      have hcard_eq : (Finset.univ.filter fun b : Fin Bsp ↦ psp ≤ (v + Bsp - b.val) % Bsp).card =
          (Finset.univ.filter fun r : Fin Bsp ↦ psp ≤ r.val).card := by
        refine Finset.card_bij (fun b _ ↦ e b) (fun b hb ↦ ?_)
          (fun _ _ _ _ hEq ↦ e.injective hEq) (fun r hr ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact hb
        · refine ⟨e.symm r, ?_, e.apply_symm_apply r⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          change psp ≤ (e (e.symm r)).val
          rw [e.apply_symm_apply r]
          exact hr
      rw [hcard_eq]
      have hset : (Finset.univ.filter fun r : Fin Bsp ↦ psp ≤ r.val) =
          (Finset.Ico psp Bsp).attachFin fun r hr ↦ (Finset.mem_Ico.mp hr).2 := by
        ext r; simp [Finset.mem_Ico]
      rw [hset, Finset.card_attachFin, Nat.card_Ico]
    · simp only [ht_lt, reduceIte, isRetiledBlock, false_and, not_false_eq_true,
        Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  let Ureal : ℝ := (μ Set.univ).toReal
  have hUreal_pos : 0 < Ureal := ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ Set.univ)
  have hofReal_Ureal : ENNReal.ofReal Ureal = μ Set.univ :=
    ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)
  let d_keep : ℕ → ℝ := fun j ↦ ((h j : ℝ≥0∞) * μ (Dkeep j)).toReal / Ureal
  have hd_keep_nonneg : ∀ j, 0 ≤ d_keep j := fun _ ↦ by positivity
  have hd_keep_mul : ∀ j, (h j : ℝ≥0∞) * μ (Dkeep j) = ENNReal.ofReal (d_keep j) * μ Set.univ :=
    fun j ↦ by
      have hfin : (h j : ℝ≥0∞) * μ (Dkeep j) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ _)
      dsimp [d_keep]
      rw [ENNReal.ofReal_div_of_pos hUreal_pos, hofReal_Ureal,
        ENNReal.ofReal_toReal hfin, ENNReal.div_mul_cancel hμ_pos.ne' (measure_ne_top μ Set.univ)]
  have hAs_div : ∀ u b, μ (As u b) = μ (Aamb u) / (Bsp : ℝ≥0∞) := fun u b ↦ by
    change μ (dec.As u b) = μ (dec.Aamb u) / (Bsp : ℝ≥0∞)
    rw [← dec.As_meas u b, div_eq_mul_inv, mul_comm (Bsp : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hBsp_pos.ne') (ENNReal.natCast_ne_top Bsp),
      mul_one]
  have hBsp_div_eq : ((Bsp - psp : ℕ) : ℝ≥0∞) / (Bsp : ℝ≥0∞) =
      ENNReal.ofReal (1 - (psp : ℝ) / (Bsp : ℝ)) := by
    have hsub_eq : 1 - (psp : ℝ) / (Bsp : ℝ) = (((Bsp - psp : ℕ) : ℝ) / (Bsp : ℝ)) := by
      have hBne : (Bsp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBsp_pos.ne'
      rw [Nat.cast_sub hpsp_lt_Bsp.le]
      field_simp
    rw [hsub_eq, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hBsp_pos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  have hd_keep_bounds : ∀ j < m,
      (1 - (psp : ℝ) / (Bsp : ℝ)) * (a j / s_m) ≤ d_keep j ∧
      d_keep j ≤ (1 - (psp : ℝ) / (Bsp : ℝ)) * (a j / s_m) +
        ((Bsp * Hmax : ℕ) : ℝ) / (Q : ℝ) := by
    intro j hj
    let nKeep : ι → ℕ := fun u ↦ ∑ b : Fin Bsp,
      (Finset.univ.filter fun t : Fin u.1 ↦ ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j).card
    let nAll : ι → ℕ := fun u ↦ (Finset.univ.filter fun t : Fin u.1 ↦ (u.2 t).val = j).card
    have hnKeep_eq : ∀ u : ι, nKeep u =
        ∑ t ∈ Finset.univ.filter (fun t : Fin u.1 ↦ (u.2 t).val = j),
          (if t.val < Bsp * (u.1 / Bsp) then Bsp - psp else Bsp) := fun u ↦ by
      dsimp [nKeep]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hterm_eq : ∀ t : Fin u.1,
          (∑ b : Fin Bsp, if ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j then 1 else 0) =
            if (u.2 t).val = j then
              if t.val < Bsp * (u.1 / Bsp) then Bsp - psp else Bsp else 0 := fun t ↦ by
        by_cases htj : (u.2 t).val = j
        · simp only [htj, and_true, reduceIte, ← Finset.card_filter]
          exact hkeep_count u.1 t
        · simp [htj]
      simp_rw [hterm_eq, ← Finset.sum_filter]
    have hnKeep_ge : ∀ u : ι, (Bsp - psp) * nAll u ≤ nKeep u := fun u ↦ by
      rw [hnKeep_eq u]
      have hle : ∑ _t ∈ Finset.univ.filter (fun t : Fin u.1 ↦ (u.2 t).val = j), (Bsp - psp) ≤
          ∑ t ∈ Finset.univ.filter (fun t : Fin u.1 ↦ (u.2 t).val = j),
            (if t.val < Bsp * (u.1 / Bsp) then Bsp - psp else Bsp) :=
        Finset.sum_le_sum fun t _ ↦ by split_ifs <;> omega
      simpa [nAll, mul_comm] using hle
    have hnKeep_le : ∀ u : ι, nKeep u ≤ (Bsp - psp) * nAll u + Bsp * Bsp := fun u ↦ by
      rw [hnKeep_eq u]
      have h1 : ∑ t ∈ Finset.univ.filter (fun t : Fin u.1 ↦ (u.2 t).val = j),
            (if t.val < Bsp * (u.1 / Bsp) then Bsp - psp else Bsp) ≤
          ∑ t ∈ Finset.univ.filter (fun t : Fin u.1 ↦ (u.2 t).val = j),
            ((Bsp - psp) + if Bsp * (u.1 / Bsp) ≤ t.val then Bsp else 0) :=
        Finset.sum_le_sum fun t _ ↦ by split_ifs <;> omega
      rw [Finset.sum_add_distrib] at h1
      have hfirst : (∑ _t ∈ Finset.univ.filter (fun t : Fin u.1 ↦ (u.2 t).val = j),
          (Bsp - psp)) = (Bsp - psp) * nAll u := by simp [nAll, mul_comm]
      have hsec_le : (∑ t ∈ Finset.univ.filter (fun t : Fin u.1 ↦ (u.2 t).val = j),
          if Bsp * (u.1 / Bsp) ≤ t.val then Bsp else 0) ≤ Bsp * Bsp := by
        have hsub : Finset.univ.filter (fun t : Fin u.1 ↦ (u.2 t).val = j) ⊆ Finset.univ :=
          Finset.filter_subset _ _
        have hle2 : (∑ t ∈ Finset.univ.filter (fun t : Fin u.1 ↦ (u.2 t).val = j),
              if Bsp * (u.1 / Bsp) ≤ t.val then Bsp else 0) ≤
            ∑ t : Fin u.1, if Bsp * (u.1 / Bsp) ≤ t.val then Bsp else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
        have htail : (Finset.univ.filter fun t : Fin u.1 ↦ Bsp * (u.1 / Bsp) ≤ t.val).card ≤
            Bsp := by
          have hinj : Finset.card
              (Finset.univ.filter fun t : Fin u.1 ↦ Bsp * (u.1 / Bsp) ≤ t.val) ≤
              (Finset.range Bsp).card := by
            refine Finset.card_le_card_of_injOn (fun t : Fin u.1 ↦ t.val - Bsp * (u.1 / Bsp))
              (fun t ht ↦ Finset.mem_range.mpr ?_) (fun t₁ ht₁ t₂ ht₂ hEq ↦ Fin.ext ?_)
            · have hdm : Bsp * (u.1 / Bsp) + u.1 % Bsp = u.1 := by
                simpa [mul_comm] using Nat.div_add_mod' u.1 Bsp
              have hmod : u.1 % Bsp < Bsp := Nat.mod_lt u.1 hBsp_pos
              have ht2 := t.isLt
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht
              dsimp only
              omega
            · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht₁ ht₂
              dsimp only at hEq
              omega
          simpa using hinj
        have hsum_tail : (∑ t : Fin u.1, if Bsp * (u.1 / Bsp) ≤ t.val then Bsp else 0) =
            (Finset.univ.filter fun t : Fin u.1 ↦ Bsp * (u.1 / Bsp) ≤ t.val).card * Bsp := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        exact hle2.trans (hsum_tail ▸ Nat.mul_le_mul_right Bsp htail)
      omega
    have hDkeep_sum : (h j : ℝ≥0∞) * μ (Dkeep j) = ∑' u : ι,
        (h j : ℝ≥0∞) * ((nKeep u : ℝ≥0∞) * (μ (Aamb u) / (Bsp : ℝ≥0∞))) := by
      rw [hDkeep_meas_eq j, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun u ↦ ?_
      simp_rw [hAs_div u, ← Finset.sum_mul, ← Nat.cast_sum]
      rfl
    have hmain_eq : (h j : ℝ≥0∞) * ∑' u : ι, (nAll u : ℝ≥0∞) * μ (Aamb u) =
        ENNReal.ofReal (a j / s_m) * μ Set.univ := by
      simpa [nAll, cur.meas_eq j hj] using
        congrArg ((h j : ℝ≥0∞) * ·) (dec.curB_eq_tsum j hj).symm
    have hlow : ENNReal.ofReal ((1 - (psp : ℝ) / (Bsp : ℝ)) * (a j / s_m)) * μ Set.univ ≤
        ENNReal.ofReal (d_keep j) * μ Set.univ := by
      rw [← hd_keep_mul j, hDkeep_sum]
      have hterm : ∀ u : ι,
          (((Bsp - psp : ℕ) : ℝ≥0∞) / (Bsp : ℝ≥0∞)) *
            ((h j : ℝ≥0∞) * ((nAll u : ℝ≥0∞) * μ (Aamb u))) ≤
          (h j : ℝ≥0∞) * ((nKeep u : ℝ≥0∞) * (μ (Aamb u) / (Bsp : ℝ≥0∞))) := fun u ↦ by
        have hle := Nat.cast_le (α := ℝ≥0∞).mpr (hnKeep_ge u)
        rw [Nat.cast_mul] at hle
        calc
          (((Bsp - psp : ℕ) : ℝ≥0∞) / (Bsp : ℝ≥0∞)) *
              ((h j : ℝ≥0∞) * ((nAll u : ℝ≥0∞) * μ (Aamb u)))
              = (h j : ℝ≥0∞) * ((((Bsp - psp : ℕ) : ℝ≥0∞) * (nAll u : ℝ≥0∞)) *
                  (μ (Aamb u) / (Bsp : ℝ≥0∞))) := by
                rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          _ ≤ (h j : ℝ≥0∞) * ((nKeep u : ℝ≥0∞) * (μ (Aamb u) / (Bsp : ℝ≥0∞))) :=
              mul_le_mul_right (mul_le_mul_left hle _) _
      calc
        ENNReal.ofReal ((1 - (psp : ℝ) / (Bsp : ℝ)) * (a j / s_m)) * μ Set.univ
            = ENNReal.ofReal (1 - (psp : ℝ) / (Bsp : ℝ)) *
                (ENNReal.ofReal (a j / s_m) * μ Set.univ) := by
              rw [ENNReal.ofReal_mul (by linarith [hpB_lt_y, hy_lt_one]), mul_assoc]
        _ = (((Bsp - psp : ℕ) : ℝ≥0∞) / (Bsp : ℝ≥0∞)) *
              ((h j : ℝ≥0∞) * ∑' u : ι, (nAll u : ℝ≥0∞) * μ (Aamb u)) := by
              rw [hBsp_div_eq, hmain_eq]
        _ = ∑' u : ι, (((Bsp - psp : ℕ) : ℝ≥0∞) / (Bsp : ℝ≥0∞)) *
              ((h j : ℝ≥0∞) * ((nAll u : ℝ≥0∞) * μ (Aamb u))) := by
              simp_rw [← ENNReal.tsum_mul_left]
        _ ≤ ∑' u : ι, (h j : ℝ≥0∞) * ((nKeep u : ℝ≥0∞) * (μ (Aamb u) / (Bsp : ℝ≥0∞))) :=
              tsum_le_tsum hterm
    have hhigh : ENNReal.ofReal (d_keep j) * μ Set.univ ≤
        ENNReal.ofReal ((1 - (psp : ℝ) / (Bsp : ℝ)) * (a j / s_m) +
          ((Bsp * Hmax : ℕ) : ℝ) / (Q : ℝ)) * μ Set.univ := by
      rw [← hd_keep_mul j, hDkeep_sum]
      have hterm : ∀ u : ι,
          (h j : ℝ≥0∞) * ((nKeep u : ℝ≥0∞) * (μ (Aamb u) / (Bsp : ℝ≥0∞))) ≤
          (((Bsp - psp : ℕ) : ℝ≥0∞) / (Bsp : ℝ≥0∞)) *
            ((h j : ℝ≥0∞) * ((nAll u : ℝ≥0∞) * μ (Aamb u))) +
          ((Hmax * Bsp : ℕ) : ℝ≥0∞) * μ (Aamb u) := fun u ↦ by
        have hle := Nat.cast_le (α := ℝ≥0∞).mpr (hnKeep_le u)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hle
        have hcancel : (h j : ℝ≥0∞) * (((Bsp : ℝ≥0∞) * (Bsp : ℝ≥0∞)) *
            (μ (Aamb u) / (Bsp : ℝ≥0∞))) ≤ ((Hmax * Bsp : ℕ) : ℝ≥0∞) * μ (Aamb u) := by
          have hBeq : ((Bsp : ℝ≥0∞) * (Bsp : ℝ≥0∞)) * (μ (Aamb u) / (Bsp : ℝ≥0∞)) =
              (Bsp : ℝ≥0∞) * μ (Aamb u) := by
            rw [mul_assoc, mul_comm (Bsp : ℝ≥0∞) (μ (Aamb u) / (Bsp : ℝ≥0∞)),
              ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hBsp_pos.ne')
                (ENNReal.natCast_ne_top Bsp), mul_comm]
          rw [hBeq, ← mul_assoc, ← Nat.cast_mul]
          exact mul_le_mul_left (Nat.cast_le.mpr (Nat.mul_le_mul_right Bsp
            (Finset.le_sup (Finset.mem_range.mpr hj)))) _
        calc
          (h j : ℝ≥0∞) * ((nKeep u : ℝ≥0∞) * (μ (Aamb u) / (Bsp : ℝ≥0∞)))
              ≤ (h j : ℝ≥0∞) * ((((Bsp - psp : ℕ) : ℝ≥0∞) * (nAll u : ℝ≥0∞) +
                  (Bsp : ℝ≥0∞) * (Bsp : ℝ≥0∞)) * (μ (Aamb u) / (Bsp : ℝ≥0∞))) :=
                mul_le_mul_right (mul_le_mul_left hle _) _
          _ = (((Bsp - psp : ℕ) : ℝ≥0∞) / (Bsp : ℝ≥0∞)) *
                ((h j : ℝ≥0∞) * ((nAll u : ℝ≥0∞) * μ (Aamb u))) +
              (h j : ℝ≥0∞) * (((Bsp : ℝ≥0∞) * (Bsp : ℝ≥0∞)) *
                (μ (Aamb u) / (Bsp : ℝ≥0∞))) := by
                rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          _ ≤ (((Bsp - psp : ℕ) : ℝ≥0∞) / (Bsp : ℝ≥0∞)) *
                ((h j : ℝ≥0∞) * ((nAll u : ℝ≥0∞) * μ (Aamb u))) +
              ((Hmax * Bsp : ℕ) : ℝ≥0∞) * μ (Aamb u) := add_le_add_right hcancel _
      have htsum_tail : ∑' u : ι, ((Hmax * Bsp : ℕ) : ℝ≥0∞) * μ (Aamb u) ≤
          ENNReal.ofReal (((Bsp * Hmax : ℕ) : ℝ) / (Q : ℝ)) * μ Set.univ := by
        rw [ENNReal.tsum_mul_left]
        calc
          ((Hmax * Bsp : ℕ) : ℝ≥0∞) * ∑' u : ι, μ (Aamb u)
              ≤ ((Hmax * Bsp : ℕ) : ℝ≥0∞) * (μ Set.univ / (Q : ℝ≥0∞)) :=
                mul_le_mul_right dec.tsum_Aamb_le _
          _ = (((Bsp * Hmax : ℕ) : ℝ≥0∞) / (Q : ℝ≥0∞)) * μ Set.univ := by
                rw [div_eq_mul_inv, div_eq_mul_inv, Nat.mul_comm Hmax Bsp]
                ring
          _ = ENNReal.ofReal (((Bsp * Hmax : ℕ) : ℝ) / (Q : ℝ)) * μ Set.univ := by
                rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hQ_pos),
                  ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      calc
        ∑' u : ι, (h j : ℝ≥0∞) * ((nKeep u : ℝ≥0∞) * (μ (Aamb u) / (Bsp : ℝ≥0∞)))
            ≤ ∑' u : ι, ((((Bsp - psp : ℕ) : ℝ≥0∞) / (Bsp : ℝ≥0∞)) *
                ((h j : ℝ≥0∞) * ((nAll u : ℝ≥0∞) * μ (Aamb u))) +
                ((Hmax * Bsp : ℕ) : ℝ≥0∞) * μ (Aamb u)) := tsum_le_tsum hterm
        _ = (∑' u : ι, (((Bsp - psp : ℕ) : ℝ≥0∞) / (Bsp : ℝ≥0∞)) *
                ((h j : ℝ≥0∞) * ((nAll u : ℝ≥0∞) * μ (Aamb u)))) +
              (∑' u : ι, ((Hmax * Bsp : ℕ) : ℝ≥0∞) * μ (Aamb u)) := tsum_add
        _ ≤ ENNReal.ofReal ((1 - (psp : ℝ) / (Bsp : ℝ)) * (a j / s_m)) * μ Set.univ +
              ENNReal.ofReal (((Bsp * Hmax : ℕ) : ℝ) / (Q : ℝ)) * μ Set.univ := by
              refine add_le_add ?_ htsum_tail
              rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hmain_eq, hBsp_div_eq,
                ENNReal.ofReal_mul (by linarith [hpB_lt_y, hy_lt_one]), mul_assoc]
        _ = ENNReal.ofReal ((1 - (psp : ℝ) / (Bsp : ℝ)) * (a j / s_m) +
              ((Bsp * Hmax : ℕ) : ℝ) / (Q : ℝ)) * μ Set.univ := by
              rw [← add_mul, ENNReal.ofReal_add
                (mul_nonneg (by linarith [hpB_lt_y, hy_lt_one])
                  (div_nonneg (ha_pos j).le hs_m_pos.le))
                (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    refine ⟨?_, ?_⟩
    · exact (ENNReal.ofReal_le_ofReal_iff (hd_keep_nonneg j)).mp
        ((ENNReal.mul_le_mul_iff_left hμ_pos.ne' (measure_ne_top μ Set.univ)).mp hlow)
    · exact (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (mul_nonneg (by linarith [hpB_lt_y, hy_lt_one])
          (div_nonneg (ha_pos j).le hs_m_pos.le))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).mp
        ((ENNReal.mul_le_mul_iff_left hμ_pos.ne' (measure_ne_top μ Set.univ)).mp hhigh)
  let δ : ℕ → ℝ := fun j ↦ if j < m then a j / s_next - d_keep j else a m / s_next
  have hcmin_le_δ : ∀ j ∈ Finset.range (m + 1), cmin ≤ δ j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | hjm_eq
    · simp only [δ, hjm, reduceIte]
      have hdk := (hd_keep_bounds j hjm).2
      have hsm_ne : s_m ≠ 0 := hs_m_pos.ne'
      have hsn_ne : s_next ≠ 0 := hs_next_pos.ne'
      have hid : a j / s_next - (1 - (psp : ℝ) / (Bsp : ℝ)) * (a j / s_m) =
          (a j / s_m) * ((psp : ℝ) / (Bsp : ℝ) - a m / s_next) := by
        field_simp
        rw [hs_next_eq]
        ring
      have hterm1 : a m * amin / (2 * s_m * s_next) ≤
          (a j / s_m) * ((psp : ℝ) / (Bsp : ℝ) - a m / s_next) := by
        have hp_sub : a m / (2 * s_next) ≤ (psp : ℝ) / (Bsp : ℝ) - a m / s_next := by
          have : a m / (2 * s_next) = x_rat - a m / s_next := by dsimp [x_rat]; ring
          linarith
        have haj_sub : amin / s_m ≤ a j / s_m :=
          div_le_div_of_nonneg_right (hjmin_le j (Finset.mem_range.mpr hjm)) hs_m_pos.le
        have hmul := mul_le_mul haj_sub hp_sub
          (div_nonneg (ha_pos m).le (mul_pos two_pos hs_next_pos).le)
          (div_nonneg (ha_pos j).le hs_m_pos.le)
        have heq : (amin / s_m) * (a m / (2 * s_next)) = a m * amin / (2 * s_m * s_next) := by
          ring
        exact heq ▸ hmul
      have hterm2 : ((Bsp * Hmax : ℕ) : ℝ) / (Q : ℝ) ≤ a m * amin / (4 * s_m * s_next) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hQ_pos)
          (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hs_m_pos) hs_next_pos)]
        have h1 := (div_lt_iff₀ (mul_pos (ha_pos m) hamin_pos)).mp hQ₀_lt
        push_cast at h1 ⊢
        linarith
      have hq : a m * amin / (2 * s_m * s_next) - a m * amin / (4 * s_m * s_next) =
          a m * amin / (4 * s_m * s_next) := by ring
      dsimp [cmin]
      linarith
    · subst hjm_eq
      simp only [δ, lt_irrefl, reduceIte]
      dsimp [cmin]
      have h1 : amin ≤ 4 * s_m := by linarith
      have hle : a j * amin / (4 * s_m * s_next) ≤ a j * (4 * s_m) / (4 * s_m * s_next) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (ha_pos j).le)
          (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hs_m_pos) hs_next_pos).le
      have heq : a j * (4 * s_m) / (4 * s_m * s_next) = a j / s_next := by
        have hsm_ne : s_m ≠ 0 := hs_m_pos.ne'
        field_simp
      exact hle.trans_eq heq
  let W_share : ℝ := ∑ j ∈ Finset.range (m + 1), δ j
  have hW_share_eq : W_share = 1 - ∑ j ∈ Finset.range m, d_keep j := by
    dsimp [W_share]
    rw [Finset.sum_range_succ]
    have hsplit : (∑ j ∈ Finset.range m, δ j) + δ m =
        ((∑ j ∈ Finset.range m, a j / s_next) + a m / s_next) -
          ∑ j ∈ Finset.range m, d_keep j := by
      have hcongr : ∑ j ∈ Finset.range m, δ j =
          ∑ j ∈ Finset.range m, (a j / s_next - d_keep j) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [δ, Finset.mem_range.mp hj]
      rw [hcongr, Finset.sum_sub_distrib]
      simp [δ]
      ring
    have hsum_a : (∑ j ∈ Finset.range m, a j / s_next) + a m / s_next = 1 := by
      rw [← Finset.sum_div, ← add_div, ← Finset.sum_range_succ, div_self hs_next_pos.ne']
    linarith
  have hW_share_pos : 0 < W_share :=
    lt_of_lt_of_le hcmin_pos (le_trans
      (hcmin_le_δ m (Finset.mem_range.mpr (Nat.lt_succ_self m)))
      (Finset.single_le_sum (fun j hj ↦ (lt_of_lt_of_le hcmin_pos (hcmin_le_δ j hj)).le)
        (Finset.mem_range.mpr (Nat.lt_succ_self m))))
  have hW_share_le_one : W_share ≤ 1 := by
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range m, d_keep j :=
      Finset.sum_nonneg fun j _ ↦ hd_keep_nonneg j
    linarith
  let b_til : ℕ → ℝ := fun j ↦ δ j / W_share
  have hb_til_ge : ∀ j ∈ Finset.range (m + 1), cmin ≤ b_til j := fun j hj ↦
    le_trans (hcmin_le_δ j hj)
      (le_div_self (lt_of_lt_of_le hcmin_pos (hcmin_le_δ j hj)).le hW_share_pos hW_share_le_one)
  have hb_til_sum : ∑ j ∈ Finset.range (m + 1), b_til j = 1 := by
    simp_rw [b_til, ← Finset.sum_div]
    exact div_self hW_share_pos.ne'
  let winStart : ι → ℕ → ℕ := fun u v ↦ prefixHeight h (σNat u) (v * (u.1 / Bsp))
  let winLen : ι → Fin Bsp → ℕ := fun u v ↦ winStart u (v.val + 1) - winStart u v.val
  have hwin_bounds : ∀ (u : ι), (Aamb u).Nonempty → ∀ v : Fin Bsp,
      winStart u v.val ≤ winStart u (v.val + 1) ∧ winStart u (v.val + 1) ≤ Hcol u ∧
      M_til ≤ winLen u v := by
    intro u hu v
    have hQu : Q ≤ u.1 := dec.Aamb_ge_Q hu
    have hKu_ge : M_til ≤ u.1 / Bsp := (Nat.le_div_iff_mul_le hBsp_pos).mpr
      (by simpa [mul_comm] using hBspM_le_Q.trans hQu)
    have hv1 : v.val * (u.1 / Bsp) ≤ (v.val + 1) * (u.1 / Bsp) :=
      Nat.mul_le_mul_right _ (Nat.le_succ v.val)
    have hv2 : (v.val + 1) * (u.1 / Bsp) ≤ u.1 :=
      (Nat.mul_le_mul_right _ v.isLt).trans (Nat.mul_div_le u.1 Bsp)
    refine ⟨prefixHeight_mono h (σNat u) hv1, prefixHeight_mono h (σNat u) hv2, ?_⟩
    have hsub := prefixHeight_sub_ge h hh (σNat u) hv1 hv2
    have hdiff : (v.val + 1) * (u.1 / Bsp) - v.val * (u.1 / Bsp) = u.1 / Bsp := by
      rw [Nat.succ_mul, Nat.add_sub_cancel_left]
    dsimp [winLen, winStart]
    omega
  have hplan_ex : ∀ (u : ι) (b v : Fin Bsp), ∃ pl : WinPlan X,
      (∀ r : Fin pl.R, MeasurableSet (pl.P r)) ∧
      Pairwise (Disjoint on pl.P) ∧
      (∀ r : Fin pl.R, pl.P r ⊆ As u b) ∧
      (∀ r : Fin pl.R,
        Dynamics.IsFinsetWordTiling (Finset.range (m + 1)) h (winLen u v) (pl.J r)) ∧
      (∀ j < m + 1,
        (h j : ℝ≥0∞) * ∑ r : Fin pl.R, (((pl.J r j).card : ℝ≥0∞) * μ (pl.P r)) =
          if isActiveWin b v then ENNReal.ofReal ((winLen u v : ℝ) * b_til j) * μ (As u b)
          else 0) ∧
      (∀ _r : Fin pl.R, (Aamb u).Nonempty ∧ isActiveWin b v) := by
    intro u b v
    by_cases hact : (Aamb u).Nonempty ∧ isActiveWin b v
    · obtain ⟨hu, hbv⟩ := hact
      obtain ⟨_, _, hlen_ge⟩ := hwin_bounds u hu v
      obtain ⟨R, wt, J, hwt_nn, hwt_sum, hJt, hbal⟩ :=
        htil (winLen u v) hlen_ge b_til hb_til_ge hb_til_sum
      have hR_pos : 0 < R := by
        by_contra hR0
        obtain rfl : R = 0 := by omega
        simp at hwt_sum
      have hneR : (Finset.univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR_pos⟩, Finset.mem_univ _⟩
      let target : Fin R → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (wt r) * μ (As u b)
      have hsum_target : ∑ r ∈ (Finset.univ : Finset (Fin R)), target r = μ (As u b) := by
        simp_rw [target, ← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hwt_nn r, hwt_sum, ENNReal.ofReal_one, one_mul]
      obtain ⟨P, hPm, hPdisj, hPunion, hPmeas⟩ :=
        IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq (dec.As_m u b) (measure_lt_top μ _)
          hneR hsum_target
      refine ⟨⟨R, wt, J, P⟩, fun r ↦ hPm r (Finset.mem_univ r),
        fun r₁ r₂ hr ↦ hPdisj (Finset.mem_univ r₁) (Finset.mem_univ r₂) hr,
        fun r ↦ (subset_biUnion_of_mem (Finset.mem_univ r)).trans hPunion.le, hJt,
        fun j hj ↦ ?_, fun _ ↦ ⟨hu, hbv⟩⟩
      simp only [hbv, reduceIte]
      have hterm_eq : ∀ r : Fin R, (h j : ℝ≥0∞) * (((J r j).card : ℝ≥0∞) * μ (P r)) =
          ENNReal.ofReal (wt r * (((J r j).card * h j : ℕ) : ℝ)) * μ (As u b) := fun r ↦ by
        rw [hPmeas r (Finset.mem_univ r), ENNReal.ofReal_mul (hwt_nn r),
          ENNReal.ofReal_natCast, Nat.cast_mul]
        ring
      rw [Finset.mul_sum]
      simp_rw [hterm_eq, ← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ mul_nonneg (hwt_nn r) (Nat.cast_nonneg _),
        hbal j (Finset.mem_range.mpr hj)]
    · refine ⟨⟨0, Fin.elim0, Fin.elim0, Fin.elim0⟩, fun r ↦ r.elim0, fun r ↦ r.elim0,
        fun r ↦ r.elim0, fun r ↦ r.elim0, fun j _ ↦ ?_, fun r ↦ r.elim0⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      by_cases hbv : isActiveWin b v
      · have hu_empty : Aamb u = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hu ↦ hact ⟨hu, hbv⟩
        have hAs_empty : As u b = ∅ := Set.eq_empty_of_subset (hAs_sub u b) hu_empty
        simp [hbv, hAs_empty]
      · simp [hbv]
  let plan : ι → Fin Bsp → Fin Bsp → WinPlan X := fun u b v ↦
    Classical.choose (hplan_ex u b v)
  have hplan_spec : ∀ u b v,
      (∀ r : Fin (plan u b v).R, MeasurableSet ((plan u b v).P r)) ∧
      Pairwise (Disjoint on (plan u b v).P) ∧
      (∀ r : Fin (plan u b v).R, (plan u b v).P r ⊆ As u b) ∧
      (∀ r : Fin (plan u b v).R,
        Dynamics.IsFinsetWordTiling (Finset.range (m + 1)) h (winLen u v) ((plan u b v).J r)) ∧
      (∀ j < m + 1,
        (h j : ℝ≥0∞) * ∑ r : Fin (plan u b v).R,
            (((plan u b v).J r j).card : ℝ≥0∞) * μ ((plan u b v).P r) =
          if isActiveWin b v then ENNReal.ofReal ((winLen u v : ℝ) * b_til j) * μ (As u b)
          else 0) ∧
      (∀ _r : Fin (plan u b v).R, (Aamb u).Nonempty ∧ isActiveWin b v) :=
    fun u b v ↦ Classical.choose_spec (hplan_ex u b v)
  let Dretile : ℕ → Set X := fun j ↦
    if _ : j < m + 1 then
      ⋃ u : ι, ⋃ b : Fin Bsp, ⋃ v : Fin Bsp, ⋃ r : Fin (plan u b v).R,
        ⋃ a ∈ (plan u b v).J r j, (T : X → X)^[winStart u v.val + a] '' (plan u b v).P r
    else ∅
  have hret_cell_m : ∀ u b v (r : Fin (plan u b v).R) (a : ℕ),
      MeasurableSet ((T : X → X)^[winStart u v.val + a] '' (plan u b v).P r) :=
    fun u b v r a ↦ measurableSet_image_iterate T (winStart u v.val + a) ((hplan_spec u b v).1 r)
  have hDretile_m : ∀ j, MeasurableSet (Dretile j) := fun j ↦ by
    by_cases hj : j < m + 1
    · simp only [Dretile, hj, reduceDIte]
      exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun b ↦
        MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun r ↦
        Finset.measurableSet_biUnion ((plan u b v).J r j) fun a _ ↦ hret_cell_m u b v r a
    · simp only [Dretile, hj, reduceDIte, MeasurableSet.empty]
  have hkeep_keep_disj : ∀ j₁ < m, ∀ j₂ < m, ∀ k₁ < h j₁, ∀ k₂ < h j₂,
      (j₁ ≠ j₂ ∨ k₁ ≠ k₂) →
      Disjoint ((T : X → X)^[k₁] '' Dkeep j₁) ((T : X → X)^[k₂] '' Dkeep j₂) := by
    intro j₁ _ j₂ _ k₁ hk₁ k₂ hk₂ hne
    simp only [Dkeep, image_iUnion]
    rw [Set.disjoint_iUnion_left]; intro u₁
    rw [Set.disjoint_iUnion_left]; intro b₁
    rw [Set.disjoint_iUnion_left]; intro t₁
    rw [Set.disjoint_iUnion_left]; intro hkt₁
    rw [Set.disjoint_iUnion_right]; intro u₂
    rw [Set.disjoint_iUnion_right]; intro b₂
    rw [Set.disjoint_iUnion_right]; intro t₂
    rw [Set.disjoint_iUnion_right]; intro hkt₂
    simp only [← image_comp, ← iterate_add, add_comm k₁, add_comm k₂]
    have ht₁_lt : prefixHeight h (σNat u₁) t₁.val + k₁ < Hcol u₁ := by
      have h1 : prefixHeight h (σNat u₁) (t₁.val + 1) ≤ Hcol u₁ :=
        prefixHeight_mono h (σNat u₁) t₁.isLt
      rw [prefixHeight_succ_lt h (σNat u₁) t₁.isLt] at h1
      change prefixHeight h (σNat u₁) t₁.val + h (u₁.2 t₁).val ≤ Hcol u₁ at h1
      rw [hkt₁.2] at h1
      omega
    have ht₂_lt : prefixHeight h (σNat u₂) t₂.val + k₂ < Hcol u₂ := by
      have h2 : prefixHeight h (σNat u₂) (t₂.val + 1) ≤ Hcol u₂ :=
        prefixHeight_mono h (σNat u₂) t₂.isLt
      rw [prefixHeight_succ_lt h (σNat u₂) t₂.isLt] at h2
      change prefixHeight h (σNat u₂) t₂.val + h (u₂.2 t₂).val ≤ Hcol u₂ at h2
      rw [hkt₂.2] at h2
      omega
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have heq_ub : u₁ = u₂ ∧ b₁ = b₂ ∧
        prefixHeight h (σNat u₁) t₁.val + k₁ = prefixHeight h (σNat u₂) t₂.val + k₂ := by
      by_contra hnot
      rw [not_and_or, not_and_or] at hnot
      exact Set.disjoint_left.mp (hslice_cell_disj ht₁_lt ht₂_lt hnot) hy₁ hy₂
    obtain ⟨rfl, rfl, hht_eq⟩ := heq_ub
    obtain ⟨_, _, huniq⟩ := exists_unique_block_of_lt_prefixHeight h (σNat u₁) ht₁_lt
    have hp1 : (t₁.val, k₁) = (t₂.val, k₂) :=
      (huniq (t₁.val, k₁) ⟨t₁.isLt, by dsimp [σNat]; simpa [hkt₁.2] using hk₁, rfl⟩).trans
        (huniq (t₂.val, k₂) ⟨t₂.isLt, by dsimp [σNat]; simpa [hkt₂.2] using hk₂, hht_eq.symm⟩).symm
    have ht_eq : t₁ = t₂ := Fin.ext (congrArg Prod.fst hp1)
    have hk_eq : k₁ = k₂ := congrArg Prod.snd hp1
    rcases hne with hne | hne
    · exact hne (hkt₁.2.symm.trans ((congrArg (fun t ↦ (u₁.2 t).val) ht_eq).trans hkt₂.2))
    · exact hne hk_eq
  have hret_cell_inj : ∀ {u₁ u₂ : ι} {b₁ b₂ v₁ v₂ : Fin Bsp}
      {r₁ : Fin (plan u₁ b₁ v₁).R} {r₂ : Fin (plan u₂ b₂ v₂).R}
      {j₁ j₂ a₁ a₂ k₁ k₂ : ℕ},
      j₁ < m + 1 → j₂ < m + 1 →
      a₁ ∈ (plan u₁ b₁ v₁).J r₁ j₁ → a₂ ∈ (plan u₂ b₂ v₂).J r₂ j₂ →
      k₁ < h j₁ → k₂ < h j₂ →
      ¬ Disjoint ((T : X → X)^[winStart u₁ v₁.val + a₁ + k₁] '' (plan u₁ b₁ v₁).P r₁)
                 ((T : X → X)^[winStart u₂ v₂.val + a₂ + k₂] '' (plan u₂ b₂ v₂).P r₂) →
      u₁ = u₂ ∧ b₁ = b₂ ∧ v₁ = v₂ ∧ r₁.val = r₂.val ∧ j₁ = j₂ ∧ a₁ = a₂ ∧ k₁ = k₂ := by
    intro u₁ u₂ b₁ b₂ v₁ v₂ r₁ r₂ j₁ j₂ a₁ a₂ k₁ k₂ hj₁ hj₂ ha₁ ha₂ hk₁ hk₂ hndisj
    obtain ⟨y, hy₁, hy₂⟩ := Set.not_disjoint_iff.mp hndisj
    have hu₁_ne : (Aamb u₁).Nonempty := ((hplan_spec u₁ b₁ v₁).2.2.2.2.2 r₁).1
    have hu₂_ne : (Aamb u₂).Nonempty := ((hplan_spec u₂ b₂ v₂).2.2.2.2.2 r₂).1
    obtain ⟨_, hwin₁_le, _⟩ := hwin_bounds u₁ hu₁_ne v₁
    obtain ⟨_, hwin₂_le, _⟩ := hwin_bounds u₂ hu₂_ne v₂
    have hJt₁ := (hplan_spec u₁ b₁ v₁).2.2.2.1 r₁
    have hJt₂ := (hplan_spec u₂ b₂ v₂).2.2.2.1 r₂
    have ha₁_lt : a₁ + k₁ < winLen u₁ v₁ :=
      Nat.add_lt_of_lt_sub' (lt_of_lt_of_le hk₁ (Nat.le_sub_of_add_le'
        (hJt₁.2.2.1 j₁ (Finset.mem_range.mpr hj₁) a₁ ha₁)))
    have ha₂_lt : a₂ + k₂ < winLen u₂ v₂ :=
      Nat.add_lt_of_lt_sub' (lt_of_lt_of_le hk₂ (Nat.le_sub_of_add_le'
        (hJt₂.2.2.1 j₂ (Finset.mem_range.mpr hj₂) a₂ ha₂)))
    have ht₁_lt : winStart u₁ v₁.val + a₁ + k₁ < Hcol u₁ := by
      dsimp [winLen] at ha₁_lt
      omega
    have ht₂_lt : winStart u₂ v₂.val + a₂ + k₂ < Hcol u₂ := by
      dsimp [winLen] at ha₂_lt
      omega
    have hy₁_As : y ∈ (T : X → X)^[winStart u₁ v₁.val + a₁ + k₁] '' As u₁ b₁ :=
      Set.image_mono ((hplan_spec u₁ b₁ v₁).2.2.1 r₁) hy₁
    have hy₂_As : y ∈ (T : X → X)^[winStart u₂ v₂.val + a₂ + k₂] '' As u₂ b₂ :=
      Set.image_mono ((hplan_spec u₂ b₂ v₂).2.2.1 r₂) hy₂
    have heq_ub : u₁ = u₂ ∧ b₁ = b₂ ∧
        winStart u₁ v₁.val + a₁ + k₁ = winStart u₂ v₂.val + a₂ + k₂ := by
      by_contra hnot
      rw [not_and_or, not_and_or] at hnot
      exact Set.disjoint_left.mp (hslice_cell_disj ht₁_lt ht₂_lt hnot) hy₁_As hy₂_As
    obtain ⟨rfl, rfl, hht_eq⟩ := heq_ub
    have hv_eq : v₁ = v₂ := by
      dsimp [winStart, winLen] at hht_eq ha₁_lt ha₂_lt
      rcases lt_trichotomy v₁.val v₂.val with hvlt | hvEq | hvgt
      · exfalso
        have h1 : (v₁.val + 1) * (u₁.1 / Bsp) ≤ v₂.val * (u₁.1 / Bsp) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hvlt)
        have hmono : prefixHeight h (σNat u₁) ((v₁.val + 1) * (u₁.1 / Bsp)) ≤
            prefixHeight h (σNat u₁) (v₂.val * (u₁.1 / Bsp)) :=
          prefixHeight_mono h (σNat u₁) h1
        omega
      · exact Fin.ext hvEq
      · exfalso
        have h1 : (v₂.val + 1) * (u₁.1 / Bsp) ≤ v₁.val * (u₁.1 / Bsp) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hvgt)
        have hmono : prefixHeight h (σNat u₁) ((v₂.val + 1) * (u₁.1 / Bsp)) ≤
            prefixHeight h (σNat u₁) (v₁.val * (u₁.1 / Bsp)) :=
          prefixHeight_mono h (σNat u₁) h1
        omega
    subst hv_eq
    have hak_eq : a₁ + k₁ = a₂ + k₂ := by omega
    have hr_eq : r₁ = r₂ := by
      by_contra hrne
      have hy₂' : y ∈ (T : X → X)^[winStart u₁ v₁.val + a₁ + k₁] '' (plan u₁ b₁ v₁).P r₂ := by
        simpa [add_assoc, hak_eq] using hy₂
      exact Set.disjoint_left.mp
        (Set.disjoint_image_of_injective (T.injective.iterate (winStart u₁ v₁.val + a₁ + k₁))
          ((hplan_spec u₁ b₁ v₁).2.1 hrne)) hy₁ hy₂'
    subst hr_eq
    obtain ⟨_, _, huniq⟩ := hJt₁.2.2.2 (a₁ + k₁) ha₁_lt
    have hp1 : (⟨j₁, a₁⟩ : Σ _ : ℕ, ℕ) = ⟨j₂, a₂⟩ := by
      refine (huniq ⟨j₁, a₁⟩ ?_).trans (huniq ⟨j₂, a₂⟩ ?_).symm
      · dsimp only
        exact ⟨Finset.mem_range.mpr hj₁, ha₁, Nat.le_add_right a₁ k₁, by omega⟩
      · dsimp only
        exact ⟨Finset.mem_range.mpr hj₂, ha₂, by omega, by omega⟩
    obtain rfl : j₁ = j₂ := congrArg (Sigma.fst : (Σ _ : ℕ, ℕ) → ℕ) hp1
    have ha_eq : a₁ = a₂ := by
      have hval := congrArg (fun p : Σ _ : ℕ, ℕ ↦ p.2) hp1
      simpa using hval
    obtain rfl : a₁ = a₂ := ha_eq
    obtain rfl : k₁ = k₂ := by omega
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hkeep_ret_disj : ∀ j₁ < m, ∀ j₂ < m + 1, ∀ k₁ < h j₁, ∀ k₂ < h j₂,
      Disjoint ((T : X → X)^[k₁] '' Dkeep j₁) ((T : X → X)^[k₂] '' Dretile j₂) := by
    intro j₁ _ j₂ hj₂ k₁ hk₁ k₂ hk₂
    simp only [Dkeep, Dretile, hj₂, reduceDIte, image_iUnion]
    rw [Set.disjoint_iUnion_left]; intro u₁
    rw [Set.disjoint_iUnion_left]; intro b₁
    rw [Set.disjoint_iUnion_left]; intro t₁
    rw [Set.disjoint_iUnion_left]; intro hkt₁
    rw [Set.disjoint_iUnion_right]; intro u₂
    rw [Set.disjoint_iUnion_right]; intro b₂
    rw [Set.disjoint_iUnion_right]; intro v₂
    rw [Set.disjoint_iUnion_right]; intro r₂
    rw [Set.disjoint_iUnion_right]; intro a₂
    rw [Set.disjoint_iUnion_right]; intro ha₂
    simp only [← image_comp, ← iterate_add, add_comm k₁, add_comm k₂]
    have ht₁_lt : prefixHeight h (σNat u₁) t₁.val + k₁ < Hcol u₁ := by
      have h1 : prefixHeight h (σNat u₁) (t₁.val + 1) ≤ Hcol u₁ :=
        prefixHeight_mono h (σNat u₁) t₁.isLt
      rw [prefixHeight_succ_lt h (σNat u₁) t₁.isLt] at h1
      change prefixHeight h (σNat u₁) t₁.val + h (u₁.2 t₁).val ≤ Hcol u₁ at h1
      rw [hkt₁.2] at h1
      omega
    obtain ⟨hu₂_ne, hact_v₂⟩ := (hplan_spec u₂ b₂ v₂).2.2.2.2.2 r₂
    obtain ⟨_, hwin_le, _⟩ := hwin_bounds u₂ hu₂_ne v₂
    have hJt₂ := (hplan_spec u₂ b₂ v₂).2.2.2.1 r₂
    have ha₂_lt : a₂ + k₂ < winLen u₂ v₂ :=
      Nat.add_lt_of_lt_sub' (lt_of_lt_of_le hk₂ (Nat.le_sub_of_add_le'
        (hJt₂.2.2.1 j₂ (Finset.mem_range.mpr hj₂) a₂ ha₂)))
    have ht₂_lt : winStart u₂ v₂.val + a₂ + k₂ < Hcol u₂ := by
      dsimp [winLen] at ha₂_lt
      omega
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hy₂_As : y ∈ (T : X → X)^[winStart u₂ v₂.val + a₂ + k₂] '' As u₂ b₂ :=
      Set.image_mono ((hplan_spec u₂ b₂ v₂).2.2.1 r₂) hy₂
    have heq_ub : u₁ = u₂ ∧ b₁ = b₂ ∧
        prefixHeight h (σNat u₁) t₁.val + k₁ = winStart u₂ v₂.val + a₂ + k₂ := by
      by_contra hne
      rw [not_and_or, not_and_or] at hne
      exact Set.disjoint_left.mp (hslice_cell_disj ht₁_lt ht₂_lt hne) hy₁ hy₂_As
    obtain ⟨rfl, rfl, hht_eq⟩ := heq_ub
    have hQu : Q ≤ u₁.1 := dec.Aamb_ge_Q hu₂_ne
    have hKu_pos : 0 < u₁.1 / Bsp := lt_of_lt_of_le hM_til_pos
      ((Nat.le_div_iff_mul_le hBsp_pos).mpr (by simpa [mul_comm] using hBspM_le_Q.trans hQu))
    have ht₁_ge : v₂.val * (u₁.1 / Bsp) ≤ t₁.val := by
      by_contra hlt
      have hlt' : t₁.val + 1 ≤ v₂.val * (u₁.1 / Bsp) := by omega
      have hmono := prefixHeight_mono h (σNat u₁) hlt'
      rw [prefixHeight_succ_lt h (σNat u₁) t₁.isLt] at hmono
      change prefixHeight h (σNat u₁) t₁.val + h (u₁.2 t₁).val ≤
        prefixHeight h (σNat u₁) (v₂.val * (u₁.1 / Bsp)) at hmono
      rw [hkt₁.2] at hmono
      change prefixHeight h (σNat u₁) t₁.val + k₁ =
        prefixHeight h (σNat u₁) (v₂.val * (u₁.1 / Bsp)) + a₂ + k₂ at hht_eq
      omega
    have ht₁_lt_v : t₁.val < (v₂.val + 1) * (u₁.1 / Bsp) := by
      by_contra hge
      have hge' : (v₂.val + 1) * (u₁.1 / Bsp) ≤ t₁.val := by omega
      have hle_ws : winStart u₁ (v₂.val + 1) ≤ prefixHeight h (σNat u₁) t₁.val :=
        prefixHeight_mono h (σNat u₁) hge'
      have hlt_ws : prefixHeight h (σNat u₁) t₁.val < winStart u₁ v₂.val + winLen u₁ v₂ := by omega
      dsimp [winLen] at hlt_ws
      omega
    have ht₁_Bsp : t₁.val < Bsp * (u₁.1 / Bsp) :=
      lt_of_lt_of_le ht₁_lt_v (Nat.mul_le_mul_right _ v₂.isLt)
    have hdiv_eq : t₁.val / (u₁.1 / Bsp) = v₂.val := Nat.div_eq_of_lt_le
      (by simpa [mul_comm] using ht₁_ge) (by simpa [Nat.succ_mul, mul_comm] using ht₁_lt_v)
    exact hkt₁.1 ⟨ht₁_Bsp, hdiv_eq ▸ hact_v₂⟩
  have hret_ret_disj : ∀ j₁ < m + 1, ∀ j₂ < m + 1, ∀ k₁ < h j₁, ∀ k₂ < h j₂,
      (j₁ ≠ j₂ ∨ k₁ ≠ k₂) →
      Disjoint ((T : X → X)^[k₁] '' Dretile j₁) ((T : X → X)^[k₂] '' Dretile j₂) := by
    intro j₁ hj₁ j₂ hj₂ k₁ hk₁ k₂ hk₂ hne
    simp only [Dretile, hj₁, hj₂, reduceDIte, image_iUnion]
    rw [Set.disjoint_iUnion_left]; intro u₁
    rw [Set.disjoint_iUnion_left]; intro b₁
    rw [Set.disjoint_iUnion_left]; intro v₁
    rw [Set.disjoint_iUnion_left]; intro r₁
    rw [Set.disjoint_iUnion_left]; intro a₁
    rw [Set.disjoint_iUnion_left]; intro ha₁
    rw [Set.disjoint_iUnion_right]; intro u₂
    rw [Set.disjoint_iUnion_right]; intro b₂
    rw [Set.disjoint_iUnion_right]; intro v₂
    rw [Set.disjoint_iUnion_right]; intro r₂
    rw [Set.disjoint_iUnion_right]; intro a₂
    rw [Set.disjoint_iUnion_right]; intro ha₂
    simp only [← image_comp, ← iterate_add, add_comm k₁, add_comm k₂]
    by_contra hndisj
    obtain ⟨_, _, _, _, rfl, _, rfl⟩ :=
      hret_cell_inj hj₁ hj₂ ha₁ ha₂ hk₁ hk₂ hndisj
    rcases hne with hne | hne
    · exact hne rfl
    · exact hne rfl
  let W_retile : ℝ≥0∞ :=
    ∑' u : ι, ∑ b : Fin Bsp, ∑ v : Fin Bsp,
      if isActiveWin b v then (winLen u v : ℝ≥0∞) * μ (As u b) else 0
  have hDretile_meas_eq : ∀ j < m + 1,
      (h j : ℝ≥0∞) * μ (Dretile j) = ENNReal.ofReal (b_til j) * W_retile := by
    intro j hj
    simp only [Dretile, hj, reduceDIte]
    rw [measure_iUnion
      (fun u₁ u₂ hu ↦ by
        dsimp [Function.onFun]
        rw [Set.disjoint_iUnion_left]; intro b₁
        rw [Set.disjoint_iUnion_left]; intro v₁
        rw [Set.disjoint_iUnion_left]; intro r₁
        rw [Set.disjoint_iUnion_left]; intro a₁
        rw [Set.disjoint_iUnion_left]; intro ha₁
        rw [Set.disjoint_iUnion_right]; intro b₂
        rw [Set.disjoint_iUnion_right]; intro v₂
        rw [Set.disjoint_iUnion_right]; intro r₂
        rw [Set.disjoint_iUnion_right]; intro a₂
        rw [Set.disjoint_iUnion_right]; intro ha₂
        by_contra hndisj
        have hnd0 : ¬ Disjoint
            ((T : X → X)^[winStart u₁ v₁.val + a₁ + 0] '' (plan u₁ b₁ v₁).P r₁)
            ((T : X → X)^[winStart u₂ v₂.val + a₂ + 0] '' (plan u₂ b₂ v₂).P r₂) := by
          simpa only [add_zero] using hndisj
        obtain ⟨hu_eq, _⟩ := hret_cell_inj hj hj ha₁ ha₂ (hh j) (hh j) hnd0
        exact hu hu_eq)
      (fun u ↦ MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun v ↦
        MeasurableSet.iUnion fun r ↦ Finset.measurableSet_biUnion ((plan u b v).J r j)
          fun a _ ↦ hret_cell_m u b v r a),
      ← ENNReal.tsum_mul_left]
    simp only [W_retile, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u ↦ ?_
    rw [measure_iUnion
      (fun b₁ b₂ hb ↦ by
        dsimp [Function.onFun]
        rw [Set.disjoint_iUnion_left]; intro v₁
        rw [Set.disjoint_iUnion_left]; intro r₁
        rw [Set.disjoint_iUnion_left]; intro a₁
        rw [Set.disjoint_iUnion_left]; intro ha₁
        rw [Set.disjoint_iUnion_right]; intro v₂
        rw [Set.disjoint_iUnion_right]; intro r₂
        rw [Set.disjoint_iUnion_right]; intro a₂
        rw [Set.disjoint_iUnion_right]; intro ha₂
        by_contra hndisj
        have hnd0 : ¬ Disjoint
            ((T : X → X)^[winStart u v₁.val + a₁ + 0] '' (plan u b₁ v₁).P r₁)
            ((T : X → X)^[winStart u v₂.val + a₂ + 0] '' (plan u b₂ v₂).P r₂) := by
          simpa only [add_zero] using hndisj
        obtain ⟨_, hb_eq, _⟩ := hret_cell_inj hj hj ha₁ ha₂ (hh j) (hh j) hnd0
        exact hb hb_eq)
      (fun b ↦ MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun r ↦
        Finset.measurableSet_biUnion ((plan u b v).J r j) fun a _ ↦ hret_cell_m u b v r a),
      tsum_fintype, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [measure_iUnion
      (fun v₁ v₂ hv ↦ by
        dsimp [Function.onFun]
        rw [Set.disjoint_iUnion_left]; intro r₁
        rw [Set.disjoint_iUnion_left]; intro a₁
        rw [Set.disjoint_iUnion_left]; intro ha₁
        rw [Set.disjoint_iUnion_right]; intro r₂
        rw [Set.disjoint_iUnion_right]; intro a₂
        rw [Set.disjoint_iUnion_right]; intro ha₂
        by_contra hndisj
        have hnd0 : ¬ Disjoint
            ((T : X → X)^[winStart u v₁.val + a₁ + 0] '' (plan u b v₁).P r₁)
            ((T : X → X)^[winStart u v₂.val + a₂ + 0] '' (plan u b v₂).P r₂) := by
          simpa only [add_zero] using hndisj
        obtain ⟨_, _, hv_eq, _⟩ := hret_cell_inj hj hj ha₁ ha₂ (hh j) (hh j) hnd0
        exact hv hv_eq)
      (fun v ↦ MeasurableSet.iUnion fun r ↦
        Finset.measurableSet_biUnion ((plan u b v).J r j) fun a _ ↦ hret_cell_m u b v r a),
      tsum_fintype, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hinner_r : ∑ r : Fin (plan u b v).R,
        μ (⋃ a ∈ (plan u b v).J r j, (T : X → X)^[winStart u v.val + a] '' (plan u b v).P r) =
        ∑ r : Fin (plan u b v).R, (((plan u b v).J r j).card : ℝ≥0∞) * μ ((plan u b v).P r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [measure_biUnion_finset
        (fun a₁ ha₁ a₂ ha₂ ha ↦ by
          by_contra hndisj
          have hnd0 : ¬ Disjoint
              ((T : X → X)^[winStart u v.val + a₁ + 0] '' (plan u b v).P r)
              ((T : X → X)^[winStart u v.val + a₂ + 0] '' (plan u b v).P r) := by
            simpa only [add_zero] using hndisj
          obtain ⟨_, _, _, _, _, ha_eq, _⟩ := hret_cell_inj hj hj ha₁ ha₂ (hh j) (hh j) hnd0
          exact ha ha_eq)
        (fun a _ ↦ hret_cell_m u b v r a)]
      simp [measurePreserving_image_iterate hT ((hplan_spec u b v).1 r)]
    rw [measure_iUnion
      (fun r₁ r₂ hr ↦ by
        dsimp [Function.onFun]
        rw [Set.disjoint_iUnion_left]; intro a₁
        rw [Set.disjoint_iUnion_left]; intro ha₁
        rw [Set.disjoint_iUnion_right]; intro a₂
        rw [Set.disjoint_iUnion_right]; intro ha₂
        by_contra hndisj
        have hnd0 : ¬ Disjoint
            ((T : X → X)^[winStart u v.val + a₁ + 0] '' (plan u b v).P r₁)
            ((T : X → X)^[winStart u v.val + a₂ + 0] '' (plan u b v).P r₂) := by
          simpa only [add_zero] using hndisj
        obtain ⟨_, _, _, hr_eq, _⟩ := hret_cell_inj hj hj ha₁ ha₂ (hh j) (hh j) hnd0
        exact hr (Fin.ext hr_eq))
      (fun r ↦ Finset.measurableSet_biUnion ((plan u b v).J r j) fun a _ ↦ hret_cell_m u b v r a),
      tsum_fintype, hinner_r, (hplan_spec u b v).2.2.2.2.1 j hj]
    by_cases hbv : isActiveWin b v
    · simp only [hbv, reduceIte]
      have hbt_nn : 0 ≤ b_til j :=
        (lt_of_lt_of_le hcmin_pos (hb_til_ge j (Finset.mem_range.mpr hj))).le
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      ring
    · simp [hbv]
  have hW_retile_eq : W_retile = ENNReal.ofReal W_share * μ Set.univ := by
    have hprefix_sub : ∀ (u : ι) (A B : ℕ), A ≤ B → B ≤ u.1 →
        (∑ t ∈ Finset.Ico A B, if ht : t < u.1 then h (u.2 ⟨t, ht⟩).val else 0) =
          prefixHeight h (σNat u) B - prefixHeight h (σNat u) A := by
      intro u A B hAB hBu
      have h1 : prefixHeight h (σNat u) B = prefixHeight h (σNat u) A +
          ∑ t ∈ Finset.Ico A B, if ht : t < u.1 then h (u.2 ⟨t, ht⟩).val else 0 :=
        (Finset.sum_range_add_sum_Ico
          (fun t ↦ if ht : t < u.1 then h (u.2 ⟨t, ht⟩).val else 0) hAB).symm
      omega
    have hub_eq : ∀ (u : ι) (b : Fin Bsp),
        ((∑ j ∈ Finset.range m,
            ((Finset.univ.filter fun t : Fin u.1 ↦
              ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j).card : ℝ≥0∞) * (h j : ℝ≥0∞)) +
          (∑ v : Fin Bsp, if isActiveWin b v then (winLen u v : ℝ≥0∞) else 0)) * μ (As u b) =
        (Hcol u : ℝ≥0∞) * μ (As u b) := by
      intro u b
      by_cases hu : (Aamb u).Nonempty
      · have hQu : Q ≤ u.1 := dec.Aamb_ge_Q hu
        set K_u : ℕ := u.1 / Bsp
        have hKu_pos : 1 ≤ K_u := lt_of_lt_of_le hM_til_pos
          ((Nat.le_div_iff_mul_le hBsp_pos).mpr (by simpa [mul_comm] using hBspM_le_Q.trans hQu))
        have hKeep_nat : ∑ j ∈ Finset.range m,
            (Finset.univ.filter fun t : Fin u.1 ↦
              ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j).card * h j =
            ∑ t ∈ Finset.univ.filter (fun t : Fin u.1 ↦ ¬ isRetiledBlock u.1 b t),
              h (u.2 t).val := by
          have hpart : (Finset.univ.filter fun t : Fin u.1 ↦ ¬ isRetiledBlock u.1 b t) =
              (Finset.range m).biUnion fun j ↦
                Finset.univ.filter fun t : Fin u.1 ↦ ¬ isRetiledBlock u.1 b t ∧
                    (u.2 t).val = j := by
            ext t
            simp
          have hcard_eq : ∀ j,
              (Finset.univ.filter fun t : Fin u.1 ↦
                ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j).card * h j =
              ∑ _t ∈ Finset.univ.filter (fun t : Fin u.1 ↦
                ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j), h j := fun j ↦ by
            simp [Finset.sum_const]
          rw [Finset.sum_congr rfl fun j _ ↦ hcard_eq j, hpart,
            Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun t h1 h2 ↦
              hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hterm : (∑ t ∈ Finset.univ.filter (fun t : Fin u.1 ↦
              ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j), h (u.2 t).val) =
              ∑ _t ∈ Finset.univ.filter (fun t : Fin u.1 ↦
                ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j), h j :=
            Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2.2]
          rw [hterm]
        have hRet_nat : (∑ t ∈ Finset.univ.filter (fun t : Fin u.1 ↦ isRetiledBlock u.1 b t),
              h (u.2 t).val) =
            ∑ v : Fin Bsp, if isActiveWin b v then winLen u v else 0 := by
          have hpart : (Finset.univ.filter fun t : Fin u.1 ↦ isRetiledBlock u.1 b t) =
              (Finset.univ : Finset (Fin Bsp)).biUnion fun v ↦
                Finset.univ.filter fun t : Fin u.1 ↦ isRetiledBlock u.1 b t ∧
                    t.val / K_u = v.val := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              exists_and_left]
            refine ⟨fun ht ↦ ⟨ht, ⟨t.val / K_u, ?_⟩, rfl⟩, fun ⟨ht, _⟩ ↦ ht⟩
            have hlt1 : t.val < Bsp * K_u := ht.1
            exact (Nat.div_lt_iff_lt_mul hKu_pos).mpr (mul_comm Bsp K_u ▸ hlt1)
          rw [hpart, Finset.sum_biUnion (fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun t h1 h2 ↦
            hne (Fin.ext ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)))]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hbv : isActiveWin b v
          · simp only [hbv, reduceIte]
            have hv1 : v.val * K_u ≤ (v.val + 1) * K_u := Nat.mul_le_mul_right _ (Nat.le_succ v.val)
            have hv2 : (v.val + 1) * K_u ≤ u.1 :=
              (Nat.mul_le_mul_right _ v.isLt).trans (Nat.mul_div_le u.1 Bsp)
            have hbij : (∑ t ∈ Finset.univ.filter (fun t : Fin u.1 ↦
                  isRetiledBlock u.1 b t ∧ t.val / K_u = v.val), h (u.2 t).val) =
                ∑ t ∈ Finset.Ico (v.val * K_u) ((v.val + 1) * K_u),
                  if ht : t < u.1 then h (u.2 ⟨t, ht⟩).val else 0 := by
              refine Finset.sum_bij (fun t _ ↦ t.val) (fun t ht ↦ ?_)
                (fun _ _ _ _ hEq ↦ Fin.ext hEq) (fun t ht ↦ ?_) (fun t _ ↦ ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                rw [Finset.mem_Ico]
                have hdm := Nat.div_add_mod t.val K_u
                have hmod := Nat.mod_lt t.val hKu_pos
                rw [ht.2, mul_comm K_u v.val] at hdm
                rw [Nat.succ_mul]
                exact ⟨by omega, by omega⟩
              · rw [Finset.mem_Ico] at ht
                have htu : t < u.1 := lt_of_lt_of_le ht.2 hv2
                refine ⟨⟨t, htu⟩, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, isRetiledBlock]
                have hdiv_v : t / K_u = v.val := Nat.div_eq_of_lt_le
                  (by simpa [mul_comm] using ht.1) (by simpa [Nat.succ_mul, mul_comm] using ht.2)
                have ht_Bsp : t < Bsp * K_u :=
                  lt_of_lt_of_le ht.2 (Nat.mul_le_mul_right _ v.isLt)
                exact ⟨⟨ht_Bsp, by simpa [K_u, hdiv_v] using hbv⟩, hdiv_v⟩
              · simp [t.isLt]
            rw [hbij, hprefix_sub u (v.val * K_u) ((v.val + 1) * K_u) hv1 hv2]
          · simp only [hbv, reduceIte]
            have hempty : (Finset.univ.filter fun t : Fin u.1 ↦
                isRetiledBlock u.1 b t ∧ t.val / K_u = v.val) = ∅ := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_and]
              intro ht hdiv
              exact hbv (by simpa [K_u, hdiv] using ht.2)
            simp [hempty]
        have htot_nat : Hcol u = (∑ j ∈ Finset.range m,
            (Finset.univ.filter fun t : Fin u.1 ↦
              ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j).card * h j) +
            ∑ v : Fin Bsp, if isActiveWin b v then winLen u v else 0 := by
          rw [hKeep_nat, ← hRet_nat, Finset.sum_filter_not_add_sum_filter]
          dsimp [Hcol]
          rw [prefixHeight_def,
            Finset.sum_range fun t : ℕ ↦ if ht : t < u.1 then h (u.2 ⟨t, ht⟩).val else 0]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp [t.isLt]
        have htot_cast := congrArg (Nat.cast : ℕ → ℝ≥0∞) htot_nat
        push_cast at htot_cast
        rw [← htot_cast]
      · rw [Set.not_nonempty_iff_eq_empty] at hu
        have hAs0 : μ (As u b) = 0 := by
          rw [Set.eq_empty_of_subset (hAs_sub u b) hu, measure_empty]
        simp [hAs0]
    have hsum_all : (∑ j ∈ Finset.range m, (h j : ℝ≥0∞) * μ (Dkeep j)) + W_retile =
        μ Set.univ := by
      have hkeep_re : (∑ j ∈ Finset.range m, (h j : ℝ≥0∞) * μ (Dkeep j)) =
          ∑' u : ι, ∑ b : Fin Bsp, ∑ j ∈ Finset.range m,
            ((Finset.univ.filter fun t : Fin u.1 ↦
              ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j).card : ℝ≥0∞) *
              (h j : ℝ≥0∞) * μ (As u b) := by
        have h1 : ∀ j, (h j : ℝ≥0∞) * μ (Dkeep j) =
            ∑' u : ι, ∑ b : Fin Bsp,
              ((Finset.univ.filter fun t : Fin u.1 ↦
                ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j).card : ℝ≥0∞) *
                (h j : ℝ≥0∞) * μ (As u b) := fun j ↦ by
          rw [hDkeep_meas_eq j, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun u ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        have htsum_range : ∀ (k : ℕ) (f : ι → ℕ → ℝ≥0∞),
            (∑' u : ι, ∑ j ∈ Finset.range k, f u j) = ∑ j ∈ Finset.range k, ∑' u : ι, f u j := by
          intro k f
          induction k with
          | zero => simp
          | succ k ih => simp_rw [Finset.sum_range_succ, tsum_add, ih]
        rw [Finset.sum_congr rfl fun j _ ↦ h1 j, ← htsum_range m _]
        refine tsum_congr fun u ↦ ?_
        exact Finset.sum_comm
      have hret_re : W_retile = ∑' u : ι, ∑ b : Fin Bsp,
          (∑ v : Fin Bsp, if isActiveWin b v then (winLen u v : ℝ≥0∞) else 0) * μ (As u b) := by
        refine tsum_congr fun u ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> simp
      rw [hkeep_re, hret_re, ← tsum_add, ← dec.tsum_Hcol]
      refine tsum_congr fun u ↦ ?_
      rw [← Finset.sum_add_distrib]
      have hsum_b : ∑ b : Fin Bsp,
          ((∑ j ∈ Finset.range m,
              ((Finset.univ.filter fun t : Fin u.1 ↦
                ¬ isRetiledBlock u.1 b t ∧ (u.2 t).val = j).card : ℝ≥0∞) *
                (h j : ℝ≥0∞) * μ (As u b)) +
            (∑ v : Fin Bsp, if isActiveWin b v then (winLen u v : ℝ≥0∞) else 0) * μ (As u b)) =
          ∑ b : Fin Bsp, (Hcol u : ℝ≥0∞) * μ (As u b) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_mul, ← add_mul]
        exact hub_eq u b
      rw [hsum_b, ← Finset.mul_sum]
      have hunion_As : (∑ b : Fin Bsp, μ (As u b)) = μ (Aamb u) := by
        have hu := measure_biUnion_finset (μ := μ) (s := (Finset.univ : Finset (Fin Bsp)))
          (f := As u) (fun b₁ _ b₂ _ hb ↦ dec.As_disj u hb) (fun b _ ↦ dec.As_m u b)
        simp only [Finset.mem_univ, iUnion_true] at hu
        rw [dec.As_union u] at hu
        exact hu.symm
      rw [hunion_As]
    have hkeep_eq : (∑ j ∈ Finset.range m, (h j : ℝ≥0∞) * μ (Dkeep j)) =
        ENNReal.ofReal (∑ j ∈ Finset.range m, d_keep j) * μ Set.univ := by
      simp_rw [hd_keep_mul, ← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hd_keep_nonneg j]
    have hd_sum_le : ∑ j ∈ Finset.range m, d_keep j ≤ 1 := by
      have h1 : ENNReal.ofReal (∑ j ∈ Finset.range m, d_keep j) * μ Set.univ ≤
          ENNReal.ofReal 1 * μ Set.univ := by
        calc
          ENNReal.ofReal (∑ j ∈ Finset.range m, d_keep j) * μ Set.univ
              = ∑ j ∈ Finset.range m, (h j : ℝ≥0∞) * μ (Dkeep j) := hkeep_eq.symm
          _ ≤ (∑ j ∈ Finset.range m, (h j : ℝ≥0∞) * μ (Dkeep j)) + W_retile := le_self_add
          _ = μ Set.univ := hsum_all
          _ = ENNReal.ofReal 1 * μ Set.univ := by rw [ENNReal.ofReal_one, one_mul]
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
        ((ENNReal.mul_le_mul_iff_left hμ_pos.ne' (measure_ne_top μ Set.univ)).mp h1)
    have hW_add : (∑ j ∈ Finset.range m, (h j : ℝ≥0∞) * μ (Dkeep j)) +
        ENNReal.ofReal W_share * μ Set.univ = μ Set.univ := by
      rw [hkeep_eq, ← add_mul,
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ ↦ hd_keep_nonneg j) (by linarith),
        show (∑ j ∈ Finset.range m, d_keep j) + W_share = 1 by linarith,
        ENNReal.ofReal_one, one_mul]
    have hfin_keep : (∑ j ∈ Finset.range m, (h j : ℝ≥0∞) * μ (Dkeep j)) ≠ ⊤ := by
      rw [hkeep_eq]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ)
    exact (ENNReal.add_right_inj hfin_keep).mp (hsum_all.trans hW_add.symm)
  let Bnext : ℕ → Set X := fun j ↦ if j < m + 1 then Dkeep j ∪ Dretile j else ∅
  have hBnext_m : ∀ j, MeasurableSet (Bnext j) := fun j ↦ by
    by_cases hj : j < m + 1
    · simp only [Bnext, hj, reduceIte]
      exact (hDkeep_m j).union (hDretile_m j)
    · simp only [Bnext, hj, reduceIte, MeasurableSet.empty]
  have hBnext_empty : ∀ j, m + 1 ≤ j → Bnext j = ∅ := fun j hj ↦ by
    simp only [Bnext, not_lt.mpr hj, reduceIte]
  have hBnext_disj : ∀ j₁ < m + 1, ∀ j₂ < m + 1, ∀ k₁ < h j₁, ∀ k₂ < h j₂,
      (j₁ ≠ j₂ ∨ k₁ ≠ k₂) →
      Disjoint ((T : X → X)^[k₁] '' Bnext j₁) ((T : X → X)^[k₂] '' Bnext j₂) := by
    intro j₁ hj₁ j₂ hj₂ k₁ hk₁ k₂ hk₂ hne
    simp only [Bnext, hj₁, hj₂, reduceIte, image_union]
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · by_cases hj₁m : j₁ < m <;> by_cases hj₂m : j₂ < m
      · exact hkeep_keep_disj j₁ hj₁m j₂ hj₂m k₁ hk₁ k₂ hk₂ hne
      · simp [hDkeep_empty_ge j₂ (by omega)]
      · simp [hDkeep_empty_ge j₁ (by omega)]
      · simp [hDkeep_empty_ge j₁ (by omega)]
    · by_cases hj₁m : j₁ < m
      · exact hkeep_ret_disj j₁ hj₁m j₂ hj₂ k₁ hk₁ k₂ hk₂
      · simp [hDkeep_empty_ge j₁ (by omega)]
    · by_cases hj₂m : j₂ < m
      · exact (hkeep_ret_disj j₂ hj₂m j₁ hj₁ k₂ hk₂ k₁ hk₁).symm
      · simp [hDkeep_empty_ge j₂ (by omega)]
    · exact hret_ret_disj j₁ hj₁ j₂ hj₂ k₁ hk₁ k₂ hk₂ hne
  have hBnext_meas : ∀ j < m + 1, (h j : ℝ≥0∞) * μ (Bnext j) =
      ENNReal.ofReal (a j / s_next) * μ Set.univ := by
    intro j hj
    simp only [Bnext, hj, reduceIte]
    have hdisj_kr : Disjoint (Dkeep j) (Dretile j) := by
      by_cases hjm : j < m
      · simpa using hkeep_ret_disj j hjm j hj 0 (hh j) 0 (hh j)
      · simp [hDkeep_empty_ge j (by omega)]
    rw [measure_union hdisj_kr (hDretile_m j), mul_add, hDretile_meas_eq j hj, hW_retile_eq,
      ← mul_assoc, ← ENNReal.ofReal_mul (lt_of_lt_of_le hcmin_pos
        (hb_til_ge j (Finset.mem_range.mpr hj))).le,
      div_mul_cancel₀ _ hW_share_pos.ne']
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | hjm_eq
    · rw [hd_keep_mul j, ← add_mul, ← ENNReal.ofReal_add (hd_keep_nonneg j)
        (lt_of_lt_of_le hcmin_pos (hcmin_le_δ j (Finset.mem_range.mpr hj))).le]
      have hsum_j : d_keep j + δ j = a j / s_next := by simp [δ, hjm]
      rw [hsum_j]
    · rw [hDkeep_empty_ge j (by omega), measure_empty, mul_zero, zero_add]
      simp [δ, hjm_eq]
  have hBnext_cov : μ (Set.univ \ ⋃ j ∈ Finset.range (m + 1), ⋃ k ∈ Finset.range (h j),
      (T : X → X)^[k] '' Bnext j) = 0 := by
    let Unext : Set X := ⋃ j ∈ Finset.range (m + 1), ⋃ k ∈ Finset.range (h j),
      (T : X → X)^[k] '' Bnext j
    have hUm : MeasurableSet Unext :=
      Finset.measurableSet_biUnion (Finset.range (m + 1)) fun j _ ↦
        Finset.measurableSet_biUnion (Finset.range (h j)) fun k _ ↦
          measurableSet_image_iterate T k (hBnext_m j)
    have hμU : μ Unext = μ Set.univ := by
      rw [measure_biUnion_finset
        (fun j₁ hj₁ j₂ hj₂ hne ↦ Set.disjoint_iUnion₂_left.mpr fun k₁ hk₁ ↦
          Set.disjoint_iUnion₂_right.mpr fun k₂ hk₂ ↦
          hBnext_disj j₁ (Finset.mem_range.mp hj₁) j₂ (Finset.mem_range.mp hj₂)
            k₁ (Finset.mem_range.mp hk₁) k₂ (Finset.mem_range.mp hk₂) (Or.inl hne))
        (fun j _ ↦ Finset.measurableSet_biUnion (Finset.range (h j)) fun k _ ↦
          measurableSet_image_iterate T k (hBnext_m j))]
      have hterm_j : ∑ j ∈ Finset.range (m + 1),
          μ (⋃ k ∈ Finset.range (h j), (T : X → X)^[k] '' Bnext j) =
          ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (a j / s_next) * μ Set.univ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [measure_biUnion_finset
          (fun k₁ hk₁ k₂ hk₂ hne ↦
            hBnext_disj j (Finset.mem_range.mp hj) j (Finset.mem_range.mp hj)
              k₁ (Finset.mem_range.mp hk₁) k₂ (Finset.mem_range.mp hk₂) (Or.inr hne))
          (fun k _ ↦ measurableSet_image_iterate T k (hBnext_m j))]
        simp [measurePreserving_image_iterate hT (hBnext_m j),
          hBnext_meas j (Finset.mem_range.mp hj)]
      rw [hterm_j, ← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (ha_pos j).le hs_next_pos.le,
        ← Finset.sum_div, div_self hs_next_pos.ne', ENNReal.ofReal_one, one_mul]
    have hsp := measure_sdiff (subset_univ Unext) hUm.nullMeasurableSet (measure_ne_top μ Unext)
    rw [hμU, tsub_self] at hsp
    exact hsp
  refine ⟨
    { B := Bnext, meas := hBnext_m, empty_ge := hBnext_empty, disj := hBnext_disj,
      cov := hBnext_cov, meas_eq := hBnext_meas }, fun j hjm ↦ ?_⟩
  have hj1 : j < m + 1 := Nat.lt_succ_of_lt hjm
  have hsub_diff : (Bnext j \ cur.B j) ∪ (cur.B j \ Bnext j) ⊆
      Dretile j ∪ (cur.B j \ Dkeep j) := by
    intro x hx
    rcases hx with ⟨hxN, hxnC⟩ | ⟨hxC, hxnN⟩
    · simp only [Bnext, hj1, reduceIte, mem_union] at hxN
      rcases hxN with hxK | hxR
      · exact (hxnC (hDkeep_sub j hjm hxK)).elim
      · exact Or.inl hxR
    · refine Or.inr ⟨hxC, fun hxK ↦ hxnN ?_⟩
      simp only [Bnext, hj1, reduceIte, mem_union]
      exact Or.inl hxK
  have hW_le_pB : W_share ≤ (psp : ℝ) / (Bsp : ℝ) := by
    have hsum_low : ∑ i ∈ Finset.range m, (1 - (psp : ℝ) / (Bsp : ℝ)) * (a i / s_m) ≤
        ∑ i ∈ Finset.range m, d_keep i :=
      Finset.sum_le_sum fun i hi ↦ (hd_keep_bounds i (Finset.mem_range.mp hi)).1
    have hsum_id : ∑ i ∈ Finset.range m, (1 - (psp : ℝ) / (Bsp : ℝ)) * (a i / s_m) =
        1 - (psp : ℝ) / (Bsp : ℝ) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, div_self hs_m_pos.ne', mul_one]
    linarith
  have hpB_le_3am : (psp : ℝ) / (Bsp : ℝ) ≤ 3 * a m := by
    have h1 : y_rat ≤ 3 * a m := by
      rw [div_le_iff₀ hs_next_pos]
      nlinarith [ha_pos m]
    exact hpB_lt_y.le.trans h1
  have hδ_pos : ∀ i ∈ Finset.range (m + 1), 0 ≤ δ i := fun i hi ↦
    (lt_of_lt_of_le hcmin_pos (hcmin_le_δ i hi)).le
  have hδ_le : δ j ≤ 3 * a m := by
    have h1 : δ j ≤ W_share := Finset.single_le_sum hδ_pos (Finset.mem_range.mpr hj1)
    linarith
  have hret_le : μ (Dretile j) ≤ ENNReal.ofReal (3 * a m) * μ Set.univ := by
    have h1 : μ (Dretile j) ≤ (h j : ℝ≥0∞) * μ (Dretile j) :=
      le_mul_of_one_le_left' (by exact_mod_cast hh j)
    have h2 : (h j : ℝ≥0∞) * μ (Dretile j) = ENNReal.ofReal (δ j) * μ Set.univ := by
      rw [hDretile_meas_eq j hj1, hW_retile_eq, ← mul_assoc,
        ← ENNReal.ofReal_mul (lt_of_lt_of_le hcmin_pos
          (hb_til_ge j (Finset.mem_range.mpr hj1))).le,
        div_mul_cancel₀ _ hW_share_pos.ne']
    exact h1.trans (h2 ▸ mul_le_mul_left (ENNReal.ofReal_le_ofReal hδ_le) (μ Set.univ))
  have hdiff_le : μ (cur.B j \ Dkeep j) ≤ ENNReal.ofReal (3 * a m) * μ Set.univ := by
    have h1 : μ (cur.B j \ Dkeep j) ≤ (h j : ℝ≥0∞) * μ (cur.B j \ Dkeep j) :=
      le_mul_of_one_le_left' (by exact_mod_cast hh j)
    have hsp := measure_sdiff (hDkeep_sub j hjm) (hDkeep_m j).nullMeasurableSet
      (measure_ne_top μ _)
    have h2 : (h j : ℝ≥0∞) * μ (cur.B j \ Dkeep j) =
        ENNReal.ofReal (a j / s_m - d_keep j) * μ Set.univ := by
      rw [hsp, ENNReal.mul_sub (fun _ _ ↦ ENNReal.natCast_ne_top (h j)),
        cur.meas_eq j hjm, hd_keep_mul j,
        ← ENNReal.sub_mul (fun _ _ ↦ measure_ne_top μ _),
        ← ENNReal.ofReal_sub _ (hd_keep_nonneg j)]
    have hsub_le : a j / s_m - d_keep j ≤ 3 * a m := by
      have hdk1 := (hd_keep_bounds j hjm).1
      have h1 : a j / s_m - d_keep j ≤ ((psp : ℝ) / (Bsp : ℝ)) * (a j / s_m) := by linarith
      have haj_le : a j / s_m ≤ 1 := (div_le_one hs_m_pos).mpr
        (Finset.single_le_sum (fun i _ ↦ (ha_pos i).le) (Finset.mem_range.mpr hjm))
      have h2 : ((psp : ℝ) / (Bsp : ℝ)) * (a j / s_m) ≤ ((psp : ℝ) / (Bsp : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left haj_le (by positivity)
      linarith
    exact h1.trans (h2 ▸ mul_le_mul_left (ENNReal.ofReal_le_ofReal hsub_le) (μ Set.univ))
  calc
    μ ((Bnext j \ cur.B j) ∪ (cur.B j \ Bnext j))
        ≤ μ (Dretile j ∪ (cur.B j \ Dkeep j)) := measure_mono hsub_diff
    _ ≤ μ (Dretile j) + μ (cur.B j \ Dkeep j) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (3 * a m) * μ Set.univ + ENNReal.ofReal (3 * a m) * μ Set.univ :=
        add_le_add hret_le hdiff_le
    _ = ENNReal.ofReal (6 * a m) * μ Set.univ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith [ha_pos m]) (by linarith [ha_pos m]),
          show (3 * a m + 3 * a m : ℝ) = 6 * a m by ring]

end AlpernStep

end PaperLib.MeasureTheory
