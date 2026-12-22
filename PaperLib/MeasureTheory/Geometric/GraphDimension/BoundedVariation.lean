/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.GraphDimension.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# Fractal Dimensions of Bounded-Variation and Absolutely Continuous Graphs

This module proves, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), that graphs of bounded-variation and absolutely continuous functions on a compact
interval `[a, b]` ($a < b$) into any metric space $E$ have Hausdorff, packing, lower box, and
upper box-counting dimensions equal to `1`.

## Main results

- `MeasureTheory.upperBoxDim_graphOn_Icc_le_one_of_boundedVariationOn`: upper box dimension bound
  $\overline{\dim}_{\mathrm{B}}(\mathrm{graphOn}\,f\,[a, b]) \le 1$ for bounded-variation functions.
- `MeasureTheory.upperBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn`,
  `MeasureTheory.dimH_graphOn_Icc_eq_one_of_boundedVariationOn`,
  `MeasureTheory.packingDim_graphOn_Icc_eq_one_of_boundedVariationOn`,
  `MeasureTheory.lowerBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn`: exact four-way dimension `1`
  for bounded-variation graphs on nondegenerate `[a, b]`.
- `MeasureTheory.upperBoxDim_graphOn_Icc_eq_one_of_absolutelyContinuousOnInterval`,
  `MeasureTheory.dimH_graphOn_Icc_eq_one_of_absolutelyContinuousOnInterval`: exact dimension `1` for
  absolutely continuous graphs on nondegenerate `[a, b]`.

## References

- Kenneth Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed.,
  John Wiley & Sons, 2014, ISBN 978-1-119-94239-9.
- Pertti Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, doi:10.1017/cbo9780511623813.
- Luigi Ambrosio, Nicola Fusco, and Diego Pallara, *Functions of Bounded Variation and Free
  Discontinuity Problems*, Oxford University Press, 2000, doi:10.1093/oso/9780198502456.001.0001.
* Manuj Verma, Amit Priyadarshi, Saurabh Verma, *Vector-valued fractal functions: Fractal
  dimension and Fractional calculus*, arXiv:2205.00892 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

section BoundedVariationGraphs

private lemma coveringNumber_le_of_finset_cover {Z : Type*} [PseudoMetricSpace Z]
    {A : Set Z} {ε : ℝ≥0} {D : Finset Z} (hDA : (D : Set Z) ⊆ A)
    (hcov : A ⊆ ⋃ d ∈ D, Metric.closedBall d (ε : ℝ)) :
    Metric.coveringNumber ε A ≤ D.card :=
  ((Metric.isCover_iff_subset_iUnion_closedBall.mpr fun _ hx ↦ by
    simpa using hcov hx).coveringNumber_le_encard hDA).trans_eq
    (Set.encard_coe_eq_coe_finsetCard D)

private lemma add_sum_le_eVariationOn_Ioo {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {u v : ℝ} {k m : ℕ} {s t : ℕ → ℝ} (hs_mono : Monotone s) (ht_mono : Monotone t)
    (hs_mem : ∀ i ≤ k, s i ∈ Ioo u v) (ht_mem : ∀ j ≤ m, t j ∈ Ioo u v) (hlink : s k < t 0) :
    (∑ i ∈ Finset.range k, edist (f (s (i + 1))) (f (s i))) +
      (∑ j ∈ Finset.range m, edist (f (t (j + 1))) (f (t j))) ≤ eVariationOn f (Ioo u v) := by
  let z : ℕ → ℝ := fun i ↦ if i ≤ k then s i else if i ≤ k + 1 + m then t (i - (k + 1)) else t m
  have hz_mono : Monotone z := fun i j hij ↦ by
    by_cases hi : i ≤ k <;> by_cases hj : j ≤ k
    · simpa [z, hi, hj] using hs_mono hij
    · by_cases hj2 : j ≤ k + 1 + m <;> simp only [z, hi, ↓reduceIte, hj, hj2] <;>
        exact ((hs_mono hi).trans_lt (hlink.trans_le (ht_mono (Nat.zero_le _)))).le
    · omega
    · by_cases hi2 : i ≤ k + 1 + m <;> by_cases hj2 : j ≤ k + 1 + m <;>
        simp only [z, hi, ↓reduceIte, hi2, hj, hj2]
      · exact ht_mono (by omega)
      · exact ht_mono (by omega)
      · omega
      · exact le_rfl
  have hz_mem : ∀ i, z i ∈ Ioo u v := fun i ↦ by
    by_cases hi : i ≤ k
    · simp only [z, hi, ↓reduceIte]; exact hs_mem i hi
    · by_cases hi2 : i ≤ k + 1 + m <;> simp only [z, hi, ↓reduceIte, hi2]
      · exact ht_mem _ (by omega)
      · exact ht_mem m le_rfl
  have hsplit : ∑ i ∈ Finset.range (k + 1 + m), edist (f (z (i + 1))) (f (z i)) =
      ∑ i ∈ Finset.range k, edist (f (s (i + 1))) (f (s i)) + edist (f (t 0)) (f (s k)) +
        ∑ j ∈ Finset.range m, edist (f (t (j + 1))) (f (t j)) := by
    rw [Finset.sum_range_add, Finset.sum_range_succ]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : i + 1 ≤ k := Finset.mem_range.mp hi
        simp only [z, Nat.le_of_succ_le hi1, ↓reduceIte, hi1]
      · simp only [z, le_rfl, ↓reduceIte, Nat.not_add_one_le_self, Nat.le_add_right, Nat.sub_self]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : k + 1 + j + 1 ≤ k + 1 + m := by have := Finset.mem_range.mp hj; omega
      have hj0 : k + 1 + j ≤ k + 1 + m := by omega
      have h1 : ¬ k + 1 + j ≤ k := by omega
      have h2 : ¬ k + 1 + j + 1 ≤ k := by omega
      simp only [z, h1, ↓reduceIte, h2, hj0, hj1]
      congr 3 <;> omega
  calc (∑ i ∈ Finset.range k, edist (f (s (i + 1))) (f (s i))) +
        (∑ j ∈ Finset.range m, edist (f (t (j + 1))) (f (t j)))
      ≤ ∑ i ∈ Finset.range k, edist (f (s (i + 1))) (f (s i)) +
          (edist (f (t 0)) (f (s k)) + ∑ j ∈ Finset.range m, edist (f (t (j + 1))) (f (t j))) := by
        gcongr; exact le_add_self
    _ = ∑ i ∈ Finset.range (k + 1 + m), edist (f (z (i + 1))) (f (z i)) := by
        rw [← add_assoc, hsplit]
    _ ≤ eVariationOn f (Ioo u v) := eVariationOn.sum_le hz_mono hz_mem

private lemma exists_split_eVariationOn_Ioo {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {u v ε : ℝ} (huv : u < v) (hε : 0 < ε) (hfbv : BoundedVariationOn f (Ioo u v))
    (hgt : ENNReal.ofReal ε < eVariationOn f (Ioo u v)) :
    ∃ c ∈ Ioo u v, eVariationOn f (Ioo u c) ≤ ENNReal.ofReal ε ∧
      ENNReal.ofReal ε + eVariationOn f (Ioo c v) ≤ eVariationOn f (Ioo u v) := by
  let A : Set ℝ := {x ∈ Ioo u v | eVariationOn f (Ioo u x) ≤ ENNReal.ofReal ε}
  -- Step 1: show `A` is nonempty by iterating variation-`ε` increments from the left.
  have hA_ne : A.Nonempty := by
    by_contra hA_emp; rw [Set.not_nonempty_iff_eq_empty] at hA_emp
    have hgt_all : ∀ x ∈ Ioo u v, ENNReal.ofReal ε < eVariationOn f (Ioo u x) := fun x hx ↦ by
      by_contra hle; push Not at hle; exact (Set.ext_iff.mp hA_emp x).mp ⟨hx, hle⟩
    have hstep : ∀ n : ℕ,
        ∃ x ∈ Ioo u v, ENNReal.ofReal ((n : ℝ) * ε) ≤ eVariationOn f (Ioo x v) := by
      intro n; induction n with
      | zero => exact ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, by simp⟩
      | succ n ih =>
        rcases ih with ⟨x, hx, hx_var⟩
        obtain ⟨⟨m, t, ht_mono, ht_mem⟩, ht_gt⟩ : ∃ p : ℕ × {t : ℕ → ℝ //
            Monotone t ∧ ∀ i, t i ∈ Ioo u x},
              ENNReal.ofReal ε < ∑ i ∈ Finset.range p.1, edist (f (p.2.val (i +
                  1))) (f (p.2.val i)) :=
          lt_iSup_iff.mp (hgt_all x hx)
        dsimp at ht_gt; let x' : ℝ := (u + t 0) / 2
        have hx'_mem : x' ∈ Ioo u v :=
          ⟨by dsimp [x']; linarith [(ht_mem 0).1], by dsimp [x']; linarith [(ht_mem 0).2, hx.2]⟩
        have hadd_var :
            ENNReal.ofReal ε + eVariationOn f (Ioo x v) ≤ eVariationOn f (Ioo x' v) := by
          have : Nonempty (ℕ × {w : ℕ → ℝ // Monotone w ∧ ∀ i, w i ∈ Ioo x v}) := ⟨⟨0,
            fun _ ↦ (x + v) / 2, fun _ _ _ ↦ le_rfl,
            fun _ ↦ ⟨by linarith [hx.2], by linarith [hx.2]⟩⟩⟩
          rw [eVariationOn, ENNReal.add_iSup]
          refine iSup_le fun ⟨k, w, hw_mono, hw_mem⟩ ↦ ?_
          calc ENNReal.ofReal ε + ∑ i ∈ Finset.range k, edist (f (w (i + 1))) (f (w i))
              ≤ (∑ i ∈ Finset.range m, edist (f (t (i + 1))) (f (t i))) +
                  ∑ i ∈ Finset.range k, edist (f (w (i + 1))) (f (w i)) := by gcongr
            _ ≤ eVariationOn f (Ioo x' v) :=
                add_sum_le_eVariationOn_Ioo (s := t) (t := w) ht_mono hw_mono
                  (fun i _ ↦ ⟨by dsimp [x']; linarith [(ht_mem 0).1, ht_mono (Nat.zero_le i)],
                    (ht_mem i).2.trans hx.2⟩)
                  (fun j _ ↦ ⟨by dsimp [x']; linarith [(ht_mem 0).1, (ht_mem 0).2, (hw_mem j).1],
                    (hw_mem j).2⟩)
                  ((ht_mem m).2.trans (hw_mem 0).1)
        refine ⟨x', hx'_mem, ?_⟩
        calc ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ε)
            = ENNReal.ofReal ε + ENNReal.ofReal ((n : ℝ) * ε) := by
              push_cast; rw [← ENNReal.ofReal_add hε.le (by positivity)]; congr 1; ring
          _ ≤ ENNReal.ofReal ε + eVariationOn f (Ioo x v) := by gcongr
          _ ≤ eVariationOn f (Ioo x' v) := hadd_var
    have hε_pos_e : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hfbv hε_pos_e.ne')
    rcases hstep n with ⟨x, hx, hx_var⟩
    have hle_V : (n : ℝ≥0∞) * ENNReal.ofReal ε ≤ eVariationOn f (Ioo u v) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      exact hx_var.trans (eVariationOn.mono f fun _ h ↦ ⟨hx.1.trans h.1, h.2⟩)
    exact (lt_of_le_of_lt hle_V
      ((ENNReal.div_lt_iff (Or.inl hε_pos_e.ne') (Or.inl ENNReal.ofReal_ne_top)).mp hn)).false
  -- Step 2: take `c := sSup A`, check `c ∈ Ioo u v`, and bound variations on `(u, c)` and `(c, v)`.
  have hA_bdd : BddAbove A := ⟨v, fun _ hx ↦ hx.1.2.le⟩
  let c : ℝ := sSup A; have ⟨x₀, hx₀⟩ := hA_ne
  have huc : u < c := hx₀.1.1.trans_le (le_csSup hA_bdd hx₀)
  have hvar_uc : eVariationOn f (Ioo u c) ≤ ENNReal.ofReal ε := by
    refine iSup_le fun ⟨m, t, ht_mono, ht_mem⟩ ↦ ?_
    obtain ⟨x, hxA, htx⟩ := exists_lt_of_lt_csSup hA_ne (ht_mem m).2
    exact (eVariationOn.sum_le_of_monotoneOn_Iic (s := Ioo u x) (ht_mono.monotoneOn _)
      fun i him ↦ ⟨(ht_mem i).1, (ht_mono him).trans_lt htx⟩).trans hxA.2
  have hcv : c < v := by
    by_contra hge
    have hcv_eq : c = v := le_antisymm (csSup_le hA_ne fun _ hx ↦ hx.1.2.le) (not_lt.mp hge)
    exact (lt_of_le_of_lt (hcv_eq ▸ hvar_uc) hgt).false
  refine ⟨c, ⟨huc, hcv⟩, hvar_uc, ?_⟩
  have : Nonempty (ℕ × {t : ℕ → ℝ // Monotone t ∧ ∀ i, t i ∈ Ioo c v}) :=
    ⟨⟨0, fun _ ↦ (c + v) / 2, fun _ _ _ ↦ le_rfl, fun _ ↦ ⟨by linarith, by linarith⟩⟩⟩
  rw [eVariationOn, ENNReal.add_iSup]
  refine iSup_le fun ⟨m, t, ht_mono, ht_mem⟩ ↦ ?_
  have hy_var : ENNReal.ofReal ε < eVariationOn f (Ioo u (t 0)) := by
    by_contra hle; push Not at hle
    exact (le_csSup hA_bdd ⟨⟨huc.trans (ht_mem 0).1, (ht_mem 0).2⟩, hle⟩).not_gt (ht_mem 0).1
  obtain ⟨⟨k, s, hs_mono, hs_mem⟩, hs_gt⟩ :
      ∃ p : ℕ × {s : ℕ → ℝ // Monotone s ∧ ∀ i, s i ∈ Ioo u (t 0)},
        ENNReal.ofReal ε < ∑ i ∈ Finset.range p.1, edist (f (p.2.val (i + 1))) (f (p.2.val i)) :=
    lt_iSup_iff.mp hy_var
  dsimp at hs_gt
  calc ENNReal.ofReal ε + ∑ i ∈ Finset.range m, edist (f (t (i + 1))) (f (t i))
      ≤ (∑ i ∈ Finset.range k, edist (f (s (i + 1))) (f (s i))) +
          ∑ i ∈ Finset.range m, edist (f (t (i + 1))) (f (t i)) := by gcongr
    _ ≤ eVariationOn f (Ioo u v) := add_sum_le_eVariationOn_Ioo (s := s) (t := t) hs_mono ht_mono
        (fun i _ ↦ ⟨(hs_mem i).1, (hs_mem i).2.trans (ht_mem 0).2⟩)
        (fun j _ ↦ ⟨huc.trans (ht_mem j).1, (ht_mem j).2⟩) (hs_mem k).2

private lemma isCover_graphOn_Ioo_of_eVariationOn_le {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {u v ε : ℝ} (hε : 0 < ε) (hvar : eVariationOn f (Ioo u v) ≤ ENNReal.ofReal ε) :
    ∃ D : Finset (ℝ × E), (D : Set (ℝ × E)) ⊆ graphOn f (Ioo u v) ∧
      graphOn f (Ioo u v) ⊆ ⋃ d ∈ D, Metric.closedBall d ε ∧ D.card ≤ ⌊(v - u) / ε⌋₊ + 1 := by
  classical
  let N : ℕ := ⌊(v - u) / ε⌋₊ + 1
  let cell : ℕ → Set ℝ := fun k ↦ Ioo u v ∩ Icc (u + k * ε) (u + (k + 1) * ε)
  let picks : Finset ℕ := (Finset.range N).filter fun k ↦ (cell k).Nonempty
  choose pick hpick using fun (k : picks) ↦ (Finset.mem_filter.mp k.property).2
  let D : Finset (ℝ × E) := picks.attach.image fun k ↦ (pick k, f (pick k))
  refine ⟨D, fun q hq ↦ ?_, fun p hp ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hq) with ⟨k, _, rfl⟩
    exact ⟨pick k, (hpick k).1, rfl⟩
  · rw [mem_graphOn] at hp; rcases hp with ⟨hp_mem, hfp⟩
    have hp_eq : p = (p.1, f p.1) := Prod.ext rfl hfp.symm
    rw [hp_eq]
    let k : ℕ := ⌊(p.1 - u) / ε⌋₊
    have hk_lt : k < N := Nat.lt_succ_of_le (Nat.le_floor
      ((Nat.floor_le (div_nonneg (sub_nonneg.mpr hp_mem.1.le) hε.le)).trans
        (div_le_div_of_nonneg_right (sub_le_sub_right hp_mem.2.le u) hε.le)))
    have hpk_cell : p.1 ∈ cell k := ⟨hp_mem,
      by have := (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hp_mem.1.le) hε.le))
         linarith,
      by have := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one ((p.1 - u) / ε)); linarith⟩
    have hk_mem : k ∈ picks := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, ⟨p.1, hpk_cell⟩⟩
    refine mem_iUnion₂.mpr ⟨(pick ⟨k, hk_mem⟩, f (pick ⟨k, hk_mem⟩)),
      Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨k, hk_mem⟩), ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]; refine ⟨?_, ?_⟩
    · have h2 := (hpick ⟨k, hk_mem⟩).2
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [hpk_cell.2.1, hpk_cell.2.2, h2.1, h2.2]
    · have hed := (eVariationOn.edist_le f hp_mem (hpick ⟨k, hk_mem⟩).1).trans hvar
      rw [edist_dist] at hed; exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hed
  · calc D.card ≤ picks.attach.card := Finset.card_image_le
      _ = picks.card := Finset.card_attach
      _ ≤ (Finset.range N).card := Finset.card_filter_le _ _
      _ = N := Finset.card_range N

private lemma isCover_graphOn_Ioo_of_boundedVariationOn_ind {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {ε : ℝ} (hε : 0 < ε) :
    ∀ (M : ℕ) {u v : ℝ}, u ≤ v → BoundedVariationOn f (Ioo u v) →
      eVariationOn f (Ioo u v) ≤ ENNReal.ofReal ((M : ℝ) * ε) →
      ∃ D : Finset (ℝ × E), (D : Set (ℝ × E)) ⊆ graphOn f (Ioo u v) ∧
        graphOn f (Ioo u v) ⊆ ⋃ d ∈ D, Metric.closedBall d ε ∧
        D.card ≤ ⌊(v - u) / ε⌋₊ + 1 + 2 * M := by
  intro M; induction M with
  | zero =>
    intro u v _ _ hvar
    have hvar0 : eVariationOn f (Ioo u v) ≤ ENNReal.ofReal ε :=
      (by simpa using hvar : eVariationOn f (Ioo u v) ≤ 0).trans zero_le
    obtain ⟨D, hDA, hDcov, hDcard⟩ := isCover_graphOn_Ioo_of_eVariationOn_le hε hvar0
    exact ⟨D, hDA, hDcov, hDcard.trans (by omega)⟩
  | succ M ih =>
    intro u v huv hfbv hvar
    by_cases hle : eVariationOn f (Ioo u v) ≤ ENNReal.ofReal ε
    · obtain ⟨D, hDA, hDcov, hDcard⟩ := isCover_graphOn_Ioo_of_eVariationOn_le hε hle
      exact ⟨D, hDA, hDcov, hDcard.trans (by omega)⟩
    · push Not at hle
      have huv_lt : u < v := by
        rcases eq_or_lt_of_le huv with rfl | hlt
        · simp at hle
        · exact hlt
      obtain ⟨c, hc, hvar_uc, hvar_cv⟩ := exists_split_eVariationOn_Ioo huv_lt hε hfbv hle
      have hvar_cv_le : eVariationOn f (Ioo c v) ≤ ENNReal.ofReal ((M : ℝ) * ε) := by
        have hsum_le : ENNReal.ofReal ε + eVariationOn f (Ioo c v) ≤
            ENNReal.ofReal ε + ENNReal.ofReal ((M : ℝ) * ε) := by
          refine hvar_cv.trans (hvar.trans_eq ?_)
          push_cast; rw [← ENNReal.ofReal_add hε.le (by positivity)]; congr 1; ring
        exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum_le
      obtain ⟨D₁, hD₁A, hD₁cov, hD₁card⟩ := isCover_graphOn_Ioo_of_eVariationOn_le hε hvar_uc
      obtain ⟨D₃, hD₃A, hD₃cov, hD₃card⟩ := ih (u := c) (v := v) hc.2.le
        (hfbv.mono fun _ hx ↦ ⟨hc.1.trans hx.1, hx.2⟩) hvar_cv_le
      classical
      let D : Finset (ℝ × E) := D₁ ∪ insert (c, f c) D₃
      refine ⟨D, ?_, ?_, ?_⟩
      · intro p hp; simp only [D, Finset.mem_coe, Finset.mem_union, Finset.mem_insert] at hp
        rcases hp with h1 | rfl | h3
        · exact graphOn_mono f (s := Ioo u c) (t := Ioo u v)
            (fun _ hx ↦ ⟨hx.1, hx.2.trans hc.2⟩) (hD₁A h1)
        · exact mem_graphOn.mpr ⟨hc, rfl⟩
        · exact graphOn_mono f (s := Ioo c v) (t := Ioo u v)
            (fun _ hx ↦ ⟨hc.1.trans hx.1, hx.2⟩) (hD₃A h3)
      · intro p hp; rw [mem_graphOn] at hp
        rcases lt_trichotomy p.1 c with hlt | heq | hgt
        · rcases mem_iUnion₂.mp (hD₁cov (mem_graphOn.mpr ⟨⟨hp.1.1, hlt⟩, hp.2⟩)) with
            ⟨d, hd, hpd⟩
          exact mem_iUnion₂.mpr ⟨d, Finset.mem_union_left _ hd, hpd⟩
        · refine mem_iUnion₂.mpr ⟨(c, f c),
            Finset.mem_union_right _ (Finset.mem_insert_self _ _), ?_⟩
          rw [Metric.mem_closedBall, Prod.dist_eq, ← hp.2, heq]; simp [hε.le]
        · rcases mem_iUnion₂.mp (hD₃cov (mem_graphOn.mpr ⟨⟨hgt, hp.1.2⟩, hp.2⟩)) with
            ⟨d, hd, hpd⟩
          exact mem_iUnion₂.mpr ⟨d, Finset.mem_union_right _ (Finset.mem_insert_of_mem hd), hpd⟩
      · have hfloor_add : ⌊(c - u) / ε⌋₊ + ⌊(v - c) / ε⌋₊ ≤ ⌊(v - u) / ε⌋₊ := by
          refine Nat.le_floor ?_; push_cast
          have h1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr hc.1.le) hε.le)
          have h2 := Nat.floor_le (div_nonneg (sub_nonneg.mpr hc.2.le) hε.le)
          have hsum : (c - u) / ε + (v - c) / ε = (v - u) / ε := by ring
          linarith only [h1, h2, hsum]
        have hu : D.card ≤ D₁.card + (insert (c, f c) D₃).card := Finset.card_union_le D₁ _
        have hi := Finset.card_insert_le (c, f c) D₃
        have h_all : D.card ≤ D₁.card + (D₃.card + 1) := hu.trans (Nat.add_le_add_left hi _)
        omega

/-- Upper box-counting dimension bound for graphs of bounded-variation functions into any
pseudometric space: $\overline{\dim}_{\mathrm{B}}(\mathrm{graphOn}\,f\,[a, b]) \le 1$. -/
theorem upperBoxDim_graphOn_Icc_le_one_of_boundedVariationOn {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : BoundedVariationOn f (Icc a b)) :
    Metric.upperBoxDim (graphOn f (Icc a b)) ≤ 1 := by
  let V : ℝ := (eVariationOn f (Icc a b)).toReal
  have hV_eq : eVariationOn f (Icc a b) = ENNReal.ofReal V := (ENNReal.ofReal_toReal hf).symm
  -- Step 1: establish boundedness of the graph and reduce to `HasBoxScaling K 1`.
  have hbdd : Bornology.IsBounded (graphOn f (Icc a b)) := by
    refine Metric.isBounded_iff.mpr ⟨max (b - a) V, fun p hp q hq ↦ ?_⟩
    rw [mem_graphOn] at hp hq; rw [Prod.dist_eq]
    have hpq1 : dist p.1 q.1 ≤ b - a := by
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
    refine max_le (hpq1.trans (le_max_left _ _)) ?_
    rw [← hp.2, ← hq.2]
    have hed := (eVariationOn.edist_le f hp.1 hq.1).trans_eq hV_eq
    rw [edist_dist] at hed
    exact ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hed).trans (le_max_right _ _)
  let K : ℝ≥0 := Real.toNNReal ((b - a) + 2 * V + 5)
  have hK_coe : (K : ℝ) = (b - a) + 2 * V + 5 := Real.coe_toNNReal _
    (by linarith [sub_nonneg.mpr hab, ENNReal.toReal_nonneg (a := eVariationOn f (Icc a b))])
  suffices hbox : Metric.HasBoxScaling K 1 (graphOn f (Icc a b)) by
    simpa using Metric.upperBoxDim_le_of_hasBoxScaling hbox
  refine ⟨hbdd, fun ε hε0 hε1 ↦ ?_⟩
  -- Step 2: cover the open graph using `isCover_graphOn_Ioo_of_boundedVariationOn_ind`
  -- and add the two endpoints `(a, f a)` and `(b, f b)`.
  have hε_pos : (0 : ℝ) < ε := hε0; have hε_le1 : (ε : ℝ) ≤ 1 := hε1
  let M : ℕ := ⌊V / (ε : ℝ)⌋₊ + 1
  have hM_bound : eVariationOn f (Ioo a b) ≤ ENNReal.ofReal ((M : ℝ) * (ε : ℝ)) := by
    refine (eVariationOn.mono f Ioo_subset_Icc_self).trans (hV_eq ▸ ENNReal.ofReal_le_ofReal ?_)
    calc V = (V / (ε : ℝ)) * (ε : ℝ) := (div_mul_cancel₀ V hε_pos.ne').symm
      _ ≤ (M : ℝ) * (ε : ℝ) := by
          push_cast [M]; exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le hε_pos.le
  obtain ⟨D₀, hD₀A, hD₀cov, hD₀card⟩ :=
    isCover_graphOn_Ioo_of_boundedVariationOn_ind hε_pos M hab
      (hf.mono Ioo_subset_Icc_self) hM_bound
  classical
  let D : Finset (ℝ × E) := insert (a, f a) (insert (b, f b) D₀)
  have hDA : (D : Set (ℝ × E)) ⊆ graphOn f (Icc a b) := fun p hp ↦ by
    simp only [D, Finset.mem_coe, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | h0
    · exact mem_graphOn.mpr ⟨left_mem_Icc.mpr hab, rfl⟩
    · exact mem_graphOn.mpr ⟨right_mem_Icc.mpr hab, rfl⟩
    · exact graphOn_mono f Ioo_subset_Icc_self (hD₀A h0)
  have hD_cov : graphOn f (Icc a b) ⊆ ⋃ d ∈ D, Metric.closedBall d (ε : ℝ) := fun p hp ↦ by
    rw [mem_graphOn] at hp
    rcases eq_or_lt_of_le hp.1.1 with hpa | hpa_lt
    · refine mem_iUnion₂.mpr ⟨(a, f a), Finset.mem_insert_self _ _, ?_⟩
      have : p = (a, f a) := Prod.ext hpa.symm (hp.2.symm.trans (congrArg f hpa.symm))
      rw [this]; simp
    · rcases eq_or_lt_of_le hp.1.2 with hpb | hpb_lt
      · refine mem_iUnion₂.mpr ⟨(b, f b), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
        have : p = (b, f b) := Prod.ext hpb (hp.2.symm.trans (congrArg f hpb))
        rw [this]; simp
      · rcases mem_iUnion₂.mp (hD₀cov (mem_graphOn.mpr ⟨⟨hpa_lt, hpb_lt⟩, hp.2⟩)) with
          ⟨d, hd, hpd⟩
        exact mem_iUnion₂.mpr ⟨d, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd), hpd⟩
  have hcard_le : (D.card : ℝ) ≤ (K : ℝ) * (ε : ℝ)⁻¹ ^ (1 : ℝ) := by
    have hi1 : D.card ≤ (insert (b, f b) D₀).card + 1 := Finset.card_insert_le (a, f a) _
    have hi2 : (insert (b, f b) D₀).card ≤ D₀.card + 1 := Finset.card_insert_le (b, f b) D₀
    have h_all : D.card ≤ 2 + D₀.card := by omega
    have hinv1 : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := one_le_inv₀ hε_pos |>.mpr hε_le1
    have h1 : (⌊(b - a) / (ε : ℝ)⌋₊ : ℝ) ≤ (b - a) * (ε : ℝ)⁻¹ :=
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hε_pos.le)).trans_eq (div_eq_mul_inv _ _)
    have h2 : (⌊V / (ε : ℝ)⌋₊ : ℝ) ≤ V * (ε : ℝ)⁻¹ :=
      (Nat.floor_le (div_nonneg ENNReal.toReal_nonneg hε_pos.le)).trans_eq (div_eq_mul_inv _ _)
    have hnat : D.card ≤ ⌊(b - a) / (ε : ℝ)⌋₊ + 2 * ⌊V / (ε : ℝ)⌋₊ + 5 := by
      dsimp [M] at hD₀card; omega
    have hcast : (D.card : ℝ) ≤ (⌊(b - a) / (ε : ℝ)⌋₊ : ℝ) + 2 * (⌊V / (ε : ℝ)⌋₊ : ℝ) + 5 := by
      exact_mod_cast hnat
    have h5 : (5 : ℝ) ≤ 5 * (ε : ℝ)⁻¹ := by linarith only [hinv1]
    rw [Real.rpow_one, hK_coe]
    linarith only [hcast, h1, h2, h5, show (b - a + 2 * V + 5) * (ε : ℝ)⁻¹ =
      (b - a) * (ε : ℝ)⁻¹ + 2 * (V * (ε : ℝ)⁻¹) + 5 * (ε : ℝ)⁻¹ by ring]
  calc (Metric.coveringNumber ε (graphOn f (Icc a b)) : ℝ≥0∞) ≤ (D.card : ℝ≥0∞) :=
        ENat.toENNReal_mono (coveringNumber_le_of_finset_cover hDA hD_cov)
    _ = ENNReal.ofReal (D.card : ℝ) := (ENNReal.ofReal_natCast D.card).symm
    _ ≤ ENNReal.ofReal ((K : ℝ) * (ε : ℝ)⁻¹ ^ (1 : ℝ)) := ENNReal.ofReal_le_ofReal hcard_le
    _ = ↑(K * ε⁻¹ ^ (1 : ℝ)) := by
        rw [Real.rpow_one, ENNReal.ofReal_mul K.coe_nonneg, ← NNReal.coe_inv,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]; simp

/-- For a bounded-variation function `f : ℝ → E` on `[a, b]` (`a < b`),
`upperBoxDim (graphOn f (Icc a b)) = 1`. -/
theorem upperBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b) (hf : BoundedVariationOn f (Icc a b)) :
    Metric.upperBoxDim (graphOn f (Icc a b)) = 1 :=
  le_antisymm (upperBoxDim_graphOn_Icc_le_one_of_boundedVariationOn hab.le hf)
    (((by rw [← segment_eq_Icc hab.le]; exact (Real.dimH_segment hab.ne).symm :
      (1 : ℝ≥0∞) = dimH (Icc a b)).trans_le (Metric.dimH_le_upperBoxDim _)).trans
      (upperBoxDim_le_upperBoxDim_graphOn f (Icc a b)))

/-- For a bounded-variation function `f : ℝ → E` on `[a, b]` (`a < b`) into a metric space,
`dimH (graphOn f (Icc a b)) = 1`. -/
theorem dimH_graphOn_Icc_eq_one_of_boundedVariationOn {E : Type*} [MetricSpace E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b) (hf : BoundedVariationOn f (Icc a b)) :
    dimH (graphOn f (Icc a b)) = 1 :=
  le_antisymm ((Metric.dimH_le_upperBoxDim _).trans
    (upperBoxDim_graphOn_Icc_le_one_of_boundedVariationOn hab.le hf)) (one_le_dimH_graphOn_Icc hab)

/-- Packing dimension of a bounded-variation graph on `[a, b]` (`a < b`) equals `1`. -/
theorem packingDim_graphOn_Icc_eq_one_of_boundedVariationOn {E : Type*} [MetricSpace E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b) (hf : BoundedVariationOn f (Icc a b)) :
    Metric.packingDim (graphOn f (Icc a b)) = 1 :=
  le_antisymm ((Metric.packingDim_le_upperBoxDim _).trans
    (upperBoxDim_graphOn_Icc_le_one_of_boundedVariationOn hab.le hf))
    ((one_le_dimH_graphOn_Icc hab).trans (Metric.dimH_le_packingDim (graphOn f (Icc a b))))

/-- Lower box-counting dimension of a bounded-variation graph on `[a, b]` (`a < b`) equals `1`. -/
theorem lowerBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn {E : Type*} [MetricSpace E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b) (hf : BoundedVariationOn f (Icc a b)) :
    Metric.lowerBoxDim (graphOn f (Icc a b)) = 1 :=
  le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans
    (upperBoxDim_graphOn_Icc_le_one_of_boundedVariationOn hab.le hf))
    ((one_le_dimH_graphOn_Icc hab).trans (Metric.dimH_le_lowerBoxDim (graphOn f (Icc a b))))

/-- For an absolutely continuous function `f : ℝ → E` on `[a, b]` (`a < b`),
`upperBoxDim (graphOn f (Icc a b)) = 1`. -/
theorem upperBoxDim_graphOn_Icc_eq_one_of_absolutelyContinuousOnInterval {E : Type*}
    [PseudoMetricSpace E] {f : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    Metric.upperBoxDim (graphOn f (Icc a b)) = 1 :=
  upperBoxDim_graphOn_Icc_eq_one_of_boundedVariationOn hab
    (by simpa [uIcc_of_le hab.le] using hf.boundedVariationOn')

/-- For an absolutely continuous function `f : ℝ → E` on `[a, b]` (`a < b`) into a metric space,
`dimH (graphOn f (Icc a b)) = 1`. -/
theorem dimH_graphOn_Icc_eq_one_of_absolutelyContinuousOnInterval {E : Type*} [MetricSpace E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b) (hf : AbsolutelyContinuousOnInterval f a b) :
    dimH (graphOn f (Icc a b)) = 1 :=
  dimH_graphOn_Icc_eq_one_of_boundedVariationOn hab
    (by simpa [uIcc_of_le hab.le] using hf.boundedVariationOn')

end BoundedVariationGraphs

end MeasureTheory
