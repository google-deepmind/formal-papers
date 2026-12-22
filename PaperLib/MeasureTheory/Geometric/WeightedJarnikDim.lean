module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
import Mathlib.Analysis.PSeries

/-!
# Wang--Wu Dimension Exponents and Weighted Jarník--Besicovitch Covering Bounds

Wang--Wu rectangle-to-rectangle dimension exponent `MeasureTheory.wangWuDim`, weighted
Jarník--Besicovitch dimension exponent `MeasureTheory.weightedJarnikDim`, the water-filling
optimization theorem equating them when `∑ i, a i = 1`, Hausdorff dimension covering upper
bounds for rectangular `limsup` sets (polynomial and logarithmic-numerator forms on `Fin d → ℝ`
and `EuclideanSpace ℝ (Fin d)`), and non-vacuity / sharpness witnesses.

## Main declarations

- `MeasureTheory.wangWuCandidate`, `MeasureTheory.wangWuCandidate_def`,
  `MeasureTheory.wangWuCandidate_zero_dim`, `MeasureTheory.wangWuCandidate_eq_sum_min_max`
- `MeasureTheory.wangWuDim`, `MeasureTheory.wangWuDim_def`, `MeasureTheory.wangWuDim_zero_dim`,
  `MeasureTheory.wangWuDim_le_candidate_apply`, `MeasureTheory.wangWuDim_le_candidate_add_apply`,
  `MeasureTheory.wangWuDim_pos_and_le_dim`, `MeasureTheory.wangWuDim_le_candidate`,
  `MeasureTheory.wangWuDim_eq_dim_iff`
- `MeasureTheory.weightedJarnikDim`, `MeasureTheory.weightedJarnikDim_def`,
  `MeasureTheory.weightedJarnikDim_zero_dim`, `MeasureTheory.weightedJarnikDim_eq_inf_filter_le`,
  `MeasureTheory.weightedJarnikDim_le_apply`
- `MeasureTheory.exists_sum_eq_one_wangWuDim_eq_weightedJarnikDim`
- `MeasureTheory.dimH_rectLimsup_le_weightedJarnikDim`,
  `MeasureTheory.dimH_rectLimsup_log_div_le_weightedJarnikDim`,
  `MeasureTheory.dimH_euclidean_rectLimsup_le_weightedJarnikDim`,
  `MeasureTheory.dimH_euclidean_rectLimsup_log_div_le_weightedJarnikDim`
- `MeasureTheory.wangWuDim_witness_two`, `MeasureTheory.wangWuDim_strict_lt_dim_witness`

## References

* Gerardo González Robert, Mumtaz Hussain, Nikita Shulga, Benjamin Ward, *Approximation by
  uniformly distributed sequences*, arXiv:2507.06583 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- Candidate exponent in the Wang--Wu rectangle-to-rectangle mass transference principle: for
side-length exponents `a : Fin d → ℝ`, shrinking increments `t : Fin d → ℝ`, and scale
exponent `A : ℝ`, partitions coordinates into `{j | A ≤ a j}`,
`{j | a j + t j ≤ A} \ {j | A ≤ a j}`, and their complement. -/
noncomputable def wangWuCandidate {d : ℕ} (a t : Fin d → ℝ) (A : ℝ) : ℝ :=
  (Finset.univ.filter fun j ↦ A ≤ a j).card +
    ((Finset.univ.filter fun j ↦ a j + t j ≤ A) \
      (Finset.univ.filter fun j ↦ A ≤ a j)).card +
    ((∑ j ∈ Finset.univ \ ((Finset.univ.filter fun j ↦ A ≤ a j) ∪
        ((Finset.univ.filter fun j ↦ a j + t j ≤ A) \
          (Finset.univ.filter fun j ↦ A ≤ a j))), a j) -
      (∑ j ∈ (Finset.univ.filter fun j ↦ a j + t j ≤ A) \
        (Finset.univ.filter fun j ↦ A ≤ a j), t j)) / A

/-- Definitional unfolding of `MeasureTheory.wangWuCandidate`. -/
theorem wangWuCandidate_def {d : ℕ} (a t : Fin d → ℝ) (A : ℝ) :
    wangWuCandidate a t A =
      (Finset.univ.filter fun j ↦ A ≤ a j).card +
        ((Finset.univ.filter fun j ↦ a j + t j ≤ A) \
          (Finset.univ.filter fun j ↦ A ≤ a j)).card +
        ((∑ j ∈ Finset.univ \ ((Finset.univ.filter fun j ↦ A ≤ a j) ∪
            ((Finset.univ.filter fun j ↦ a j + t j ≤ A) \
              (Finset.univ.filter fun j ↦ A ≤ a j))), a j) -
          (∑ j ∈ (Finset.univ.filter fun j ↦ a j + t j ≤ A) \
            (Finset.univ.filter fun j ↦ A ≤ a j), t j)) / A := rfl

@[simp, grind =]
theorem wangWuCandidate_zero_dim (a t : Fin 0 → ℝ) (A : ℝ) :
    wangWuCandidate a t A = 0 := by simp [wangWuCandidate_def]

/-- The **Wang--Wu rectangle-to-rectangle dimension exponent** `wangWuDim a t`: `0` when `d = 0`,
and otherwise the minimum of `wangWuCandidate a t A` over all breakpoint scales
`A ∈ {a i | i} ∪ {a i + t i | i}`. -/
noncomputable def wangWuDim {d : ℕ} (a t : Fin d → ℝ) : ℝ :=
  if hd : d = 0 then 0
  else
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    ((Finset.univ.image a) ∪ (Finset.univ.image fun i ↦ a i + t i)).inf'
      (Finset.Nonempty.mono Finset.subset_union_left (Finset.univ_nonempty.image a))
      (wangWuCandidate a t)

/-- Definitional unfolding of `MeasureTheory.wangWuDim`. -/
theorem wangWuDim_def {d : ℕ} (a t : Fin d → ℝ) :
    wangWuDim a t =
      if hd : d = 0 then 0
      else
        let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
        ((Finset.univ.image a) ∪ (Finset.univ.image fun i ↦ a i + t i)).inf'
          (Finset.Nonempty.mono Finset.subset_union_left (Finset.univ_nonempty.image a))
          (wangWuCandidate a t) := rfl

@[simp, grind =]
theorem wangWuDim_zero_dim (a t : Fin 0 → ℝ) : wangWuDim a t = 0 := by simp [wangWuDim_def]

/-- Exact piecewise-linear formula for `wangWuCandidate`: for `0 < A` and `0 ≤ t j`, each
coordinate contributes `min 1 (max (a j / A) (1 - t j / A))`. -/
theorem wangWuCandidate_eq_sum_min_max {d : ℕ} {a t : Fin d → ℝ} {A : ℝ} (hA : 0 < A)
    (ht : ∀ j, 0 ≤ t j) :
    wangWuCandidate a t A = ∑ j : Fin d, min 1 (max (a j / A) (1 - t j / A)) := by
  rw [wangWuCandidate_def]
  set K₁ := Finset.univ.filter fun j ↦ A ≤ a j
  set K₂ := (Finset.univ.filter fun j ↦ a j + t j ≤ A) \ K₁
  set K₃ := Finset.univ \ (K₁ ∪ K₂)
  have ht1 : ∀ j ∈ K₁, min 1 (max (a j / A) (1 - t j / A)) = 1 := fun j hj ↦
    min_eq_left (((one_le_div hA).mpr (Finset.mem_filter.mp hj).2).trans (le_max_left _ _))
  have ht2 : ∀ j ∈ K₂, min 1 (max (a j / A) (1 - t j / A)) = 1 - t j / A := fun j hj ↦ by
    have h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
    rw [max_eq_right (by rw [le_sub_iff_add_le, ← add_div, div_le_one hA]; exact h)]
    exact min_eq_right (sub_le_self 1 (div_nonneg (ht j) hA.le))
  have ht3 : ∀ j ∈ K₃, min 1 (max (a j / A) (1 - t j / A)) = a j / A := fun j hj ↦ by
    have hnot := (Finset.mem_sdiff.mp hj).2
    have h1 : ¬ A ≤ a j := fun h ↦
      hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    have h2 : ¬ a j + t j ≤ A := fun h ↦ hnot (Finset.mem_union_right _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩,
        fun h' ↦ h1 (Finset.mem_filter.mp h').2⟩))
    rw [max_eq_left (by
      rw [sub_le_iff_le_add, ← add_div, one_le_div hA]; exact (not_le.mp h2).le)]
    exact min_eq_right ((div_lt_one hA).mpr (not_le.mp h1)).le
  rw [← Finset.union_sdiff_of_subset (Finset.subset_univ (K₁ ∪ K₂)),
    Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union Finset.disjoint_sdiff,
    Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2, Finset.sum_congr rfl ht3]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

/-- For `1 ≤ d`, `wangWuDim a t` is bounded above by `wangWuCandidate a t (a i)` for every `i`. -/
theorem wangWuDim_le_candidate_apply {d : ℕ} (a t : Fin d → ℝ) (i : Fin d) :
    wangWuDim a t ≤ wangWuCandidate a t (a i) := by
  have hd : d ≠ 0 := (Fin.pos_iff_nonempty.mpr ⟨i⟩).ne'
  simp only [wangWuDim_def, hd, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))

/-- For `1 ≤ d`, `wangWuDim a t` is bounded above by `wangWuCandidate a t (a i + t i)`. -/
theorem wangWuDim_le_candidate_add_apply {d : ℕ} (a t : Fin d → ℝ) (i : Fin d) :
    wangWuDim a t ≤ wangWuCandidate a t (a i + t i) := by
  have hd : d ≠ 0 := (Fin.pos_iff_nonempty.mpr ⟨i⟩).ne'
  simp only [wangWuDim_def, hd, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun j ↦ a j + t j) (Finset.mem_univ i)))

/-- Basic bounds on `wangWuDim`: for `1 ≤ d`, `0 < a j`, and `0 ≤ t j`,
`0 < wangWuDim a t ∧ wangWuDim a t ≤ d`. -/
theorem wangWuDim_pos_and_le_dim {d : ℕ} (hd : 1 ≤ d) {a t : Fin d → ℝ}
    (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j) :
    0 < wangWuDim a t ∧ wangWuDim a t ≤ d := by
  have hd0 : d ≠ 0 := by omega
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine ⟨?_, ?_⟩
  · simp only [wangWuDim_def, hd0, ↓reduceDIte, Finset.lt_inf'_iff]; intro A hA
    have hA_pos : 0 < A := by
      rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨j, -, rfl⟩
      · exact ha j
      · linarith [ha j, ht j]
    rw [wangWuCandidate_eq_sum_min_max hA_pos ht]
    exact Finset.sum_pos (fun j _ ↦ lt_min one_pos
      ((div_pos (ha j) hA_pos).trans_le (le_max_left _ _))) Finset.univ_nonempty
  · obtain ⟨i₀⟩ := ‹Nonempty (Fin d)›
    refine (wangWuDim_le_candidate_apply a t i₀).trans ?_
    rw [wangWuCandidate_eq_sum_min_max (ha i₀) ht]
    exact (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans_eq (by simp)

/-- Global breakpoint minimization: for every `A > 0`, `wangWuDim a t ≤ wangWuCandidate a t A`
because `u ↦ wangWuCandidate a t (1 / u)` is continuous, constant near `0` and `∞`, and affine
on every open interval free of `{1 / a i, 1 / (a i + t i)}`. -/
theorem wangWuDim_le_candidate {d : ℕ} {a t : Fin d → ℝ} (ha : ∀ j, 0 < a j)
    (ht : ∀ j, 0 ≤ t j) {A : ℝ} (hA : 0 < A) :
    wangWuDim a t ≤ wangWuCandidate a t A := by
  by_cases hd : d = 0; · subst hd; simp
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  let B : Finset ℝ := (Finset.univ.image a) ∪ (Finset.univ.image fun i ↦ a i + t i)
  have hB_ne : B.Nonempty :=
    Finset.Nonempty.mono Finset.subset_union_left (Finset.univ_nonempty.image a)
  have hB_pos : ∀ x ∈ B, 0 < x := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_image.mp h with ⟨j, -, rfl⟩
    · exact ha j
    · linarith [ha j, ht j]
  rw [show wangWuDim a t = B.inf' hB_ne (wangWuCandidate a t) by
    simp only [wangWuDim_def, hd, ↓reduceDIte]; rfl]
  let g : ℝ → ℝ := fun u ↦ ∑ j : Fin d, min 1 (max (a j * u) (1 - t j * u))
  have hg_eq : ∀ x > 0, wangWuCandidate a t x = g x⁻¹ := fun x hx ↦ by
    rw [wangWuCandidate_eq_sum_min_max hx ht]; simp only [g, div_eq_mul_inv]
  let U : Finset ℝ := B.image Inv.inv
  have hU_pos : ∀ u ∈ U, 0 < u := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩; exact inv_pos.mpr (hB_pos x hx)
  suffices hgoal : ∃ x ∈ B, g x⁻¹ ≤ g A⁻¹ by
    obtain ⟨x, hxB, hle⟩ := hgoal
    exact (Finset.inf'_le _ hxB).trans
      ((hg_eq x (hB_pos x hxB)).trans_le (hle.trans_eq (hg_eq A hA).symm))
  by_cases hmem : A⁻¹ ∈ U
  · rcases Finset.mem_image.mp hmem with ⟨x, hxB, hx_eq⟩; exact ⟨x, hxB, by rw [hx_eq]⟩
  set u₀ : ℝ := A⁻¹; have hu₀_pos : 0 < u₀ := inv_pos.mpr hA
  let U_lo := U.filter (· < u₀); let U_hi := U.filter (u₀ < ·)
  by_cases hhi_ne : U_hi.Nonempty
  · let β := U_hi.min' hhi_ne
    have hβU : β ∈ U := (Finset.mem_filter.mp (Finset.min'_mem U_hi hhi_ne)).1
    have hβ_gt : u₀ < β := (Finset.mem_filter.mp (Finset.min'_mem U_hi hhi_ne)).2
    by_cases hlo_ne : U_lo.Nonempty
    · let α := U_lo.max' hlo_ne
      have hαU : α ∈ U := (Finset.mem_filter.mp (Finset.max'_mem U_lo hlo_ne)).1
      have hα_lt : α < u₀ := (Finset.mem_filter.mp (Finset.max'_mem U_lo hlo_ne)).2
      have hα_pos : 0 < α := hU_pos α hαU
      have hsign : ∀ c ∈ B,
          (∀ u ∈ Set.Icc α β, c * u ≤ 1) ∨ (∀ u ∈ Set.Icc α β, 1 ≤ c * u) := fun c hc ↦ by
        have hcU : c⁻¹ ∈ U := Finset.mem_image_of_mem _ hc
        rcases lt_or_gt_of_ne (show c⁻¹ ≠ u₀ from fun h ↦ hmem (h ▸ hcU)) with hlt | hgt
        · right; intro u hu
          have hle := Finset.le_max' U_lo _ (Finset.mem_filter.mpr ⟨hcU, hlt⟩)
          exact (inv_le_iff_one_le_mul₀' (hB_pos c hc)).mp (hle.trans hu.1)
        · left; intro u hu
          have hle := Finset.min'_le U_hi _ (Finset.mem_filter.mpr ⟨hcU, hgt⟩)
          simpa [mul_inv_cancel₀ (hB_pos c hc).ne'] using
            mul_le_mul_of_nonneg_left (hu.2.trans hle) (hB_pos c hc).le
      have haff : ∀ j : Fin d, ∃ m c : ℝ, ∀ u ∈ Set.Icc α β,
          min 1 (max (a j * u) (1 - t j * u)) = m * u + c := fun j ↦ by
        have hjB : a j ∈ B :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hjtB : a j + t j ∈ B :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rcases hsign _ hjB with ha_le | ha_ge
        · rcases hsign _ hjtB with hat_le | hat_ge
          · exact ⟨-t j, 1, fun u hu ↦ by
              rw [max_eq_right (by linarith [hat_le u hu]),
                min_eq_right (by nlinarith [ht j, hα_pos, hu.1])]; ring⟩
          · exact ⟨a j, 0, fun u hu ↦ by
              rw [max_eq_left (by linarith [hat_ge u hu]), min_eq_right (ha_le u hu), add_zero]⟩
        · exact ⟨0, 1, fun u hu ↦ by
            rw [min_eq_left ((ha_ge u hu).trans (le_max_left _ _))]; ring⟩
      choose m c hmc using haff
      have hg_aff : ∀ u ∈ Set.Icc α β, g u = (∑ j, m j) * u + ∑ j, c j := fun u hu ↦ by
        simp only [g, hmc _ u hu, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hmin_end : min (g α) (g β) ≤ g u₀ := by
        rw [hg_aff α ⟨le_rfl, (hα_lt.trans hβ_gt).le⟩,
          hg_aff β ⟨(hα_lt.trans hβ_gt).le, le_rfl⟩, hg_aff u₀ ⟨hα_lt.le, hβ_gt.le⟩]
        rcases le_total (∑ j, m j) 0 with _ | _ <;>
          [exact (min_le_right _ _).trans (by nlinarith);
           exact (min_le_left _ _).trans (by nlinarith)]
      rcases min_cases (g α) (g β) with ⟨hmin, -⟩ | ⟨hmin, -⟩ <;>
        [rcases Finset.mem_image.mp hαU with ⟨x, hxB, hx_eq⟩;
         rcases Finset.mem_image.mp hβU with ⟨x, hxB, hx_eq⟩] <;>
        exact ⟨x, hxB, by rw [hx_eq, ← hmin]; exact hmin_end⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hlo_ne
      have h_le_all : ∀ x ∈ B, β ≤ x⁻¹ := fun x hx ↦ by
        by_contra h; push Not at h
        rcases eq_or_ne x⁻¹ u₀ with heq | hne
        · exact hmem (heq ▸ Finset.mem_image_of_mem _ hx)
        · exact Finset.notMem_empty x⁻¹ (hlo_ne ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem _ hx, lt_of_le_of_ne (not_lt.mp fun hgt ↦
              h.not_ge (Finset.min'_le U_hi _ (Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ hx, hgt⟩))) hne⟩)
      have hg_small :
          ∀ u : ℝ, 0 < u → u ≤ β → g u = d - (∑ j, t j) * u := fun u hu hle ↦ by
        have hterm : ∀ j, min 1 (max (a j * u) (1 - t j * u)) = 1 - t j * u := fun j ↦ by
          have hat_pos : 0 < a j + t j := by linarith [ha j, ht j]
          have hmul := mul_le_mul_of_nonneg_left (hle.trans (h_le_all _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))) hat_pos.le
          rw [mul_inv_cancel₀ hat_pos.ne'] at hmul
          rw [max_eq_right (by linarith), min_eq_right (by nlinarith [ht j, hu])]
        simp only [g, hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
      rcases Finset.mem_image.mp hβU with ⟨x, hxB, hx_eq⟩
      refine ⟨x, hxB, ?_⟩
      rw [hx_eq, hg_small β (hU_pos β hβU) le_rfl, hg_small u₀ hu₀_pos hβ_gt.le]
      nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ ht j]
  · rw [Finset.not_nonempty_iff_eq_empty] at hhi_ne
    have h_le_u₀ : ∀ x ∈ B, x⁻¹ ≤ u₀ := fun x hx ↦ by
      by_contra h; push Not at h
      exact Finset.notMem_empty x⁻¹
        (hhi_ne ▸ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx, h⟩)
    obtain ⟨j₀⟩ := ‹Nonempty (Fin d)›
    refine ⟨a j₀,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₀)), ?_⟩
    have hga : g (a j₀)⁻¹ ≤ d :=
      Finset.sum_le_sum (fun _ _ ↦ min_le_left _ _) |>.trans_eq (by simp)
    have hgu₀ : g u₀ = d := by
      have hterm : ∀ j, min 1 (max (a j * u₀) (1 - t j * u₀)) = 1 := fun j ↦ by
        have hjB : a j ∈ B :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        exact min_eq_left
          (((inv_le_iff_one_le_mul₀' (ha j)).mp (h_le_u₀ _ hjB)).trans (le_max_left _ _))
      simp [g, hterm]
    linarith

/-- Equality `wangWuDim a t = d` holds (for `0 < a j` and `0 ≤ t j`) if and only if `t j = 0`
for every coordinate `j`. -/
theorem wangWuDim_eq_dim_iff {d : ℕ} {a t : Fin d → ℝ}
    (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j) :
    wangWuDim a t = d ↔ ∀ j, t j = 0 := by
  by_cases hd : d = 0
  · subst hd; simp
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  refine ⟨fun heq i ↦ ?_, fun ht0 ↦ le_antisymm
    (wangWuDim_pos_and_le_dim (Nat.one_le_iff_ne_zero.mpr hd) ha ht).2 ?_⟩
  · have hAi : 0 < a i + t i := by linarith [ha i, ht i]
    have hle : (d : ℝ) ≤ wangWuCandidate a t (a i + t i) :=
      heq ▸ wangWuDim_le_candidate_add_apply a t i
    rw [wangWuCandidate_eq_sum_min_max hAi ht] at hle
    by_contra hti
    have hti_pos : 0 < t i := lt_of_le_of_ne (ht i) (Ne.symm hti)
    have hlt : min 1 (max (a i / (a i + t i)) (1 - t i / (a i + t i))) < 1 :=
      (min_le_right _ _).trans_lt (max_lt ((div_lt_one hAi).mpr (by linarith))
        (by linarith [div_pos hti_pos hAi]))
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ min_le_left 1
      (max (a j / (a i + t i)) (1 - t j / (a i + t i)))) ⟨i, Finset.mem_univ i, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      at hsum_lt
    linarith
  · simp only [wangWuDim_def, hd, ↓reduceDIte, Finset.le_inf'_iff]; intro A hA
    have hA_pos : 0 < A := by
      rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨j, -, rfl⟩
      · exact ha j
      · linarith [ha j, ht j]
    rw [wangWuCandidate_eq_sum_min_max hA_pos ht]
    simp [fun j ↦ show min 1 (max (a j / A) (1 - t j / A)) = 1 by
      rw [ht0 j, zero_div, sub_zero, min_eq_left (le_max_right _ _)]]

/-- The **weighted Jarník--Besicovitch dimension exponent** `weightedJarnikDim τ`: `0` when
`d = 0`, and otherwise `min_{j : Fin d} (1 + ∑_{i : τ_i < τ_j} (τ_j - τ_i)) / τ_j`. -/
noncomputable def weightedJarnikDim {d : ℕ} (τ : Fin d → ℝ) : ℝ :=
  if hd : d = 0 then 0
  else
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    Finset.univ.inf' Finset.univ_nonempty fun j ↦
      (1 + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / τ j

/-- Definitional unfolding of `MeasureTheory.weightedJarnikDim`. -/
theorem weightedJarnikDim_def {d : ℕ} (τ : Fin d → ℝ) :
    weightedJarnikDim τ =
      if hd : d = 0 then 0
      else
        let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
        Finset.univ.inf' Finset.univ_nonempty fun j ↦
          (1 + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / τ j := rfl

@[simp, grind =]
theorem weightedJarnikDim_zero_dim (τ : Fin 0 → ℝ) : weightedJarnikDim τ = 0 := by
  simp [weightedJarnikDim_def]

/-- Equivalence between strict `<` and non-strict `≤` index filters in `weightedJarnikDim`,
since `τ j - τ i = 0` whenever `τ i = τ j`. -/
theorem weightedJarnikDim_eq_inf_filter_le {d : ℕ} (hd : d ≠ 0) (τ : Fin d → ℝ) :
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    weightedJarnikDim τ =
      Finset.univ.inf' Finset.univ_nonempty fun j ↦
        (1 + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i ≤ τ j), (τ j - τ i)) / τ j := by
  intro _
  simp only [weightedJarnikDim_def, hd, ↓reduceDIte]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_; congr 2
  refine Finset.sum_subset (fun i hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.le⟩) fun i hi hnot ↦ ?_
  have hge := not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
  linarith [(Finset.mem_filter.mp hi).2]

/-- For every coordinate `j : Fin d`, `weightedJarnikDim τ` is bounded above by the `j`-th
Jarník--Besicovitch ratio `(1 + ∑_{τ_i < τ_j} (τ_j - τ_i)) / τ_j`. -/
theorem weightedJarnikDim_le_apply {d : ℕ} (τ : Fin d → ℝ) (j : Fin d) :
    weightedJarnikDim τ ≤
      (1 + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / τ j := by
  have hd : d ≠ 0 := (Fin.pos_iff_nonempty.mpr ⟨j⟩).ne'
  simp only [weightedJarnikDim_def, hd, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_univ j)

/-- **Water-filling optimization theorem**: for `1 ≤ d` and weights `τ : Fin d → ℝ`
satisfying `0 < τ i` and `1 < ∑ i, τ i`, water-filling `a_i = min D τ_i` produces exponents
`a : Fin d → ℝ` with `0 < a i ≤ τ i`, `∑ i, a i = 1`, and
`wangWuDim a (τ - a) = weightedJarnikDim τ`. -/
theorem exists_sum_eq_one_wangWuDim_eq_weightedJarnikDim {d : ℕ} (hd : 1 ≤ d)
    {τ : Fin d → ℝ} (hτ_pos : ∀ i, 0 < τ i) (hτ_sum : 1 < ∑ i : Fin d, τ i) :
    ∃ a : Fin d → ℝ, (∀ i, 0 < a i ∧ a i ≤ τ i) ∧ ∑ i : Fin d, a i = 1 ∧
      wangWuDim a (fun i ↦ τ i - a i) = weightedJarnikDim τ := by
  have hd0 : d ≠ 0 := by omega
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty τ
  have hM_ge : ∀ i, τ i ≤ M := fun i ↦ Finset.le_sup' τ (Finset.mem_univ i)
  have hM_pos : 0 < M := (hτ_pos (Classical.arbitrary (Fin d))).trans_le (hM_ge _)
  let φ : ℝ → ℝ := fun x ↦ ∑ i : Fin d, min x (τ i)
  obtain ⟨D, hD_Icc, hφD⟩ := intermediate_value_Icc hM_pos.le
    (show Continuous φ by dsimp only [φ]; fun_prop).continuousOn
    (⟨by simp [φ, fun i ↦ min_eq_left (hτ_pos i).le],
      by simp [φ, fun i ↦ min_eq_right (hM_ge i), hτ_sum.le]⟩ :
      (1 : ℝ) ∈ Set.Icc (φ 0) (φ M))
  have hD_pos : 0 < D := lt_of_le_of_ne hD_Icc.1 fun h ↦ by
    simp [φ, ← h, fun i ↦ min_eq_left (hτ_pos i).le] at hφD
  have hD_lt_M : D < M := lt_of_le_of_ne hD_Icc.2 fun h ↦ by
    simp [φ, h, fun i ↦ min_eq_right (hM_ge i)] at hφD; linarith
  let a : Fin d → ℝ := fun i ↦ min D (τ i); let t : Fin d → ℝ := fun i ↦ τ i - a i
  have ha_pos : ∀ i, 0 < a i := fun i ↦ lt_min hD_pos (hτ_pos i)
  have ha_le : ∀ i, a i ≤ τ i := fun i ↦ min_le_right D (τ i)
  have ht_nn : ∀ i, 0 ≤ t i := fun i ↦ sub_nonneg.mpr (ha_le i)
  refine ⟨a, fun i ↦ ⟨ha_pos i, ha_le i⟩, hφD, ?_⟩
  have hcand_ge_D : ∀ A : ℝ, D ≤ A → wangWuCandidate a t A =
      (1 + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < A), (A - τ i)) / A := fun A hDA ↦ by
    have hA_pos : 0 < A := hD_pos.trans_le hDA
    rw [wangWuCandidate_eq_sum_min_max hA_pos ht_nn]
    have hterm : ∀ j : Fin d, min 1 (max (a j / A) (1 - t j / A)) =
        (a j + if τ j < A then A - τ j else 0) / A := fun j ↦ by
      have hat : a j + t j = τ j := add_sub_cancel _ _
      split_ifs with hlt
      · rw [max_eq_right
            (by rw [le_sub_iff_add_le, ← add_div, hat, div_le_one hA_pos]; linarith),
          min_eq_right (sub_le_self 1 (div_nonneg (ht_nn j) hA_pos.le)),
          show 1 - t j / A = (A - t j) / A by field_simp [hA_pos.ne']]
        congr 1; dsimp only [t]; ring
      · rw [max_eq_left (by
            rw [sub_le_iff_le_add, ← add_div, hat, one_le_div hA_pos]; exact not_lt.mp hlt),
          min_eq_right ((div_le_one hA_pos).mpr ((min_le_left D (τ j)).trans hDA)), add_zero]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, show ∑ i, a i = 1 from hφD,
      Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hcand_D_eq_d : wangWuCandidate a t D = d := by
    rw [wangWuCandidate_eq_sum_min_max hD_pos ht_nn]
    simp [fun j ↦ show min 1 (max (a j / D) (1 - t j / D)) = 1 by
      rcases le_total (τ j) D with hle | hge
      · rw [show t j = 0 by simp [t, a, min_eq_right hle], zero_div, sub_zero,
          min_eq_left (le_max_right _ _)]
      · rw [show a j = D from min_eq_left hge, div_self hD_pos.ne', min_eq_left (le_max_left _ _)]]
  have hcand_le_D : ∀ i : Fin d, wangWuCandidate a t D ≤ wangWuCandidate a t (a i) := fun i ↦ by
    rw [wangWuCandidate_eq_sum_min_max hD_pos ht_nn,
      wangWuCandidate_eq_sum_min_max (ha_pos i) ht_nn]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hlt : τ j < D
    · rw [show t j = 0 by simp [t, a, min_eq_right hlt.le], zero_div, zero_div, sub_zero,
        min_eq_left (le_max_right _ _), min_eq_left (le_max_right _ _)]
    · rw [show a j = D from min_eq_left (not_lt.mp hlt), div_self hD_pos.ne',
        max_eq_left (sub_le_self 1 (div_nonneg (ht_nn j) hD_pos.le)), min_self]
      exact (min_eq_left (((one_le_div (ha_pos i)).mpr (min_le_left D (τ i))).trans
        (le_max_left _ _))).symm.le
  obtain ⟨j_max, -, hj_max⟩ := Finset.exists_max_image Finset.univ τ Finset.univ_nonempty
  have hgt_D : D < τ j_max := (le_antisymm (hM_ge j_max)
    (Finset.sup'_le Finset.univ_nonempty τ fun i _ ↦ hj_max i (Finset.mem_univ i))) ▸ hD_lt_M
  have hjarnik_le_dim : weightedJarnikDim τ ≤ d := (weightedJarnikDim_le_apply τ j_max).trans <|
    (hcand_ge_D (τ j_max) hgt_D.le).symm.trans_le <| by
      rw [wangWuCandidate_eq_sum_min_max (hτ_pos j_max) ht_nn]
      exact (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans_eq (by simp)
  refine le_antisymm ?_ ?_
  · simp only [weightedJarnikDim_def, hd0, ↓reduceDIte, Finset.le_inf'_iff]; intro j _
    by_cases hgt : D ≤ τ j
    · exact (wangWuDim_le_candidate_add_apply a t j).trans_eq
        (by rw [add_sub_cancel]; exact hcand_ge_D (τ j) hgt)
    · push Not at hgt
      have hterm_ge : ∀ i : Fin d,
          τ j - (if τ i < τ j then τ j - τ i else 0) ≤ a i := fun i ↦ by
        split_ifs with hlt
        · rw [sub_sub_cancel]; exact (min_eq_right (hlt.trans hgt).le).ge
        · rw [sub_zero]; exact le_min hgt.le (not_lt.mp hlt)
      have hstrict : τ j - (if τ j_max < τ j then τ j - τ j_max else 0) < a j_max := by
        simp only [not_lt.mpr (hgt.trans hgt_D).le, ↓reduceIte, sub_zero]
        exact hgt.trans_le (le_min le_rfl hgt_D.le)
      have hsum_lt :=
        Finset.sum_lt_sum (fun i _ ↦ hterm_ge i) ⟨j_max, Finset.mem_univ _, hstrict⟩
      rw [show ∑ i, a i = 1 from hφD, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero] at hsum_lt
      exact (wangWuDim_pos_and_le_dim hd ha_pos ht_nn).2.trans
        ((lt_div_iff₀ (hτ_pos j)).mpr (by linarith)).le
  · simp only [wangWuDim_def, hd0, ↓reduceDIte, Finset.le_inf'_iff]; intro A hA
    rw [show (fun i ↦ a i + t i) = τ from funext fun i ↦ add_sub_cancel _ _] at hA
    rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨j, -, rfl⟩
    · exact hjarnik_le_dim.trans (hcand_D_eq_d ▸ hcand_le_D j)
    · rcases le_total D (τ j) with hge | hle
      · rw [hcand_ge_D (τ j) hge]; exact weightedJarnikDim_le_apply τ j
      · exact hjarnik_le_dim.trans
          (hcand_D_eq_d ▸ (min_eq_right hle : a j = τ j) ▸ hcand_le_D j)

/-! ### Covering Upper Bounds for Rectangular Limsup Sets -/

section CoveringUpperBound

private lemma exists_closedBall_grid_cover_rect {d : ℕ} (center R : Fin d → ℝ)
    {η : ℝ} (hη : 0 < η) (hR : ∀ i, 0 < R i) :
    ∃ G : Finset (Fin d → ℝ), (G.card : ℝ) ≤ ∏ i : Fin d, (R i / η + 1) ∧
      {x : Fin d → ℝ | ∀ i, |x i - center i| < R i} ⊆ ⋃ z ∈ G, Metric.closedBall z η := by
  classical
  let m : Fin d → ℕ := fun i ↦ Nat.ceil (R i / η)
  let pt : (∀ i : Fin d, Fin (m i)) → (Fin d → ℝ) :=
    fun q i ↦ center i - R i + (2 * (q i : ℝ) + 1) * η
  refine ⟨Finset.univ.image pt, (Nat.cast_le.mpr Finset.card_image_le).trans <| by
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    gcongr with i
    exact (Nat.ceil_lt_add_one (div_pos (hR i) hη).le).le, fun x hx ↦ ?_⟩
  have hcoord : ∀ i : Fin d,
      ∃ q : Fin (m i), |x i - (center i - R i + (2 * (q : ℝ) + 1) * η)| ≤ η := fun i ↦ by
    have hxi := abs_lt.mp (hx i)
    let k : ℕ := Nat.floor ((x i - (center i - R i)) / (2 * η))
    have hk_nn : 0 ≤ (x i - (center i - R i)) / (2 * η) := div_nonneg (by linarith) (by positivity)
    have hk_lt : k < m i := by
      rw [← @Nat.cast_lt ℝ]
      calc (k : ℝ) ≤ (x i - (center i - R i)) / (2 * η) := Nat.floor_le hk_nn
        _ < (2 * R i) / (2 * η) := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
        _ = R i / η := by field_simp [hη.ne']
        _ ≤ m i := Nat.le_ceil _
    refine ⟨⟨k, hk_lt⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · have := (le_div_iff₀ (show (0 : ℝ) < 2 * η by positivity)).mp (Nat.floor_le hk_nn)
      nlinarith
    · have := (div_lt_iff₀ (show (0 : ℝ) < 2 * η by positivity)).mp
        (Nat.lt_floor_add_one ((x i - (center i - R i)) / (2 * η)))
      nlinarith
  choose q hq using hcoord
  refine mem_iUnion₂.mpr ⟨pt q, Finset.mem_image_of_mem pt (Finset.mem_univ q), ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff hη.le]; intro i; simpa [Real.dist_eq, pt] using hq i

/-- **Weighted Jarník--Besicovitch covering upper bound**: for any sequence `ω : ℕ → Fin d → ℝ`
and any positive weights `τ : Fin d → ℝ`, the rectangular `limsup` set
`{x | ∃ᶠ N in atTop, ∀ i, |x_i - ω_{N+1,i}| < (N + 1)^{-τ_i}}` has Hausdorff dimension at
most `weightedJarnikDim τ` on `Fin d → ℝ`. -/
theorem dimH_rectLimsup_le_weightedJarnikDim {d : ℕ} (ω : ℕ → Fin d → ℝ)
    {τ : Fin d → ℝ} (hτ : ∀ i, 0 < τ i) :
    dimH {x : Fin d → ℝ | ∃ᶠ N in Filter.atTop,
      ∀ i, |x i - ω (N + 1) i| < ((N + 1 : ℝ)) ^ (-τ i)} ≤
      ENNReal.ofReal (weightedJarnikDim τ) := by
  classical
  by_cases hd : d = 0
  · subst hd
    exact (Set.Subsingleton.dimH_zero fun x _ y _ ↦ Subsingleton.elim x y).trans_le zero_le
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  obtain ⟨j, -, hj_min⟩ := Finset.exists_min_image Finset.univ
    (fun k ↦ (1 + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ k), (τ k - τ i)) / τ k)
    Finset.univ_nonempty
  have hw_eq : weightedJarnikDim τ =
      (1 + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / τ j :=
    le_antisymm (weightedJarnikDim_le_apply τ j) (by
      simp only [weightedJarnikDim_def, hd, ↓reduceDIte]
      exact Finset.le_inf' Finset.univ_nonempty _ fun k hk ↦ hj_min k hk)
  let S_j : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)
  have hSj_nn : 0 ≤ S_j := Finset.sum_nonneg fun i hi ↦
    sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le
  have hs₀_pos : 0 < weightedJarnikDim τ := by
    rw [hw_eq]; exact div_pos (by linarith) (hτ j)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let s : ℝ := weightedJarnikDim τ + (ε : ℝ)
  have hs_gt : weightedJarnikDim τ < s := by
    dsimp only [s]; linarith [show (0 : ℝ) < (ε : ℝ) from mod_cast hε]
  have hs_pos : 0 < s := hs₀_pos.trans hs_gt
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  rw [show ENNReal.ofReal (weightedJarnikDim τ) + ε = (s_nn : ℝ≥0∞) by
    rw [← ENNReal.ofReal_coe_nnreal (p := s_nn),
      show (s_nn : ℝ) = weightedJarnikDim τ + (ε : ℝ) from rfl,
      ENNReal.ofReal_add hs₀_pos.le ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]]
  suffices hzero : μH[s_nn] {x : Fin d → ℝ | ∃ᶠ N in Filter.atTop,
      ∀ i, |x i - ω (N + 1) i| < ((N + 1 : ℝ)) ^ (-τ i)} = 0 by
    rw [dimH_eq_iInf]; exact iInf₂_le s_nn hzero
  have hcover_N : ∀ N : ℕ, ∃ G : Finset (Fin d → ℝ),
      (G.card : ℝ) ≤ (2 : ℝ) ^ d * ((N + 1 : ℝ)) ^ S_j ∧
      {x : Fin d → ℝ | ∀ i, |x i - ω (N + 1) i| < ((N + 1 : ℝ)) ^ (-τ i)} ⊆
        ⋃ z ∈ G, Metric.closedBall z (((N + 1 : ℝ)) ^ (-τ j)) := fun N ↦ by
    have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hN1_ge1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by norm_cast; omega
    obtain ⟨G, hG_card, hG_cov⟩ := exists_closedBall_grid_cover_rect (ω (N + 1))
      (fun i ↦ ((N + 1 : ℝ)) ^ (-τ i)) (Real.rpow_pos_of_pos hN1_pos _)
      (fun i ↦ Real.rpow_pos_of_pos hN1_pos _)
    refine ⟨G, hG_card.trans ?_, hG_cov⟩
    calc ∏ i : Fin d, (((N + 1 : ℝ)) ^ (-τ i) / ((N + 1 : ℝ)) ^ (-τ j) + 1)
        ≤ ∏ i : Fin d, (2 * ((N + 1 : ℝ)) ^ (if τ i < τ j then τ j - τ i else 0)) := by
          gcongr with i
          rw [← Real.rpow_sub hN1_pos, show -τ i - -τ j = τ j - τ i by ring]
          split_ifs with hlt
          · linarith [Real.one_le_rpow hN1_ge1 (show 0 ≤ τ j - τ i by linarith)]
          · rw [Real.rpow_zero]; linarith [Real.rpow_le_one_of_one_le_of_nonpos hN1_ge1
              (show τ j - τ i ≤ 0 by linarith [not_lt.mp hlt])]
      _ = (2 : ℝ) ^ d * ((N + 1 : ℝ)) ^ S_j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_sum_of_pos hN1_pos, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  choose G hG_card hG_cov using hcover_N
  rw [show (μH[s_nn] : Measure (Fin d → ℝ)) _ = μH[(s_nn : ℝ)] _ from rfl,
    show (s_nn : ℝ) = s from rfl, ← gaugeHausdorffMeasure_rpow hs_pos]
  refine measure_mono_null (fun x hx ↦
    Filter.mem_limsup_iff_frequently_mem.mpr (hx.mono fun N hN ↦ hG_cov N hN)) ?_
  refine gaugeHausdorffMeasure_limsup_eq_zero_of_summable
    (X := Fin d → ℝ) (ι := Fin d → ℝ) (f := fun r : ℝ ↦ r ^ s)
    (isDimensionFunction_rpow hs_pos).monotoneOn (fun t ht ↦ Real.rpow_pos_of_pos ht s)
    G (fun N z ↦ Metric.closedBall z (((N + 1 : ℝ)) ^ (-τ j)))
    (fun N _ ↦ 2 * ((N + 1 : ℝ)) ^ (-τ j))
    (fun N _ _ ↦ mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) _))
    (fun N z _ ↦ Metric.ediam_le_of_forall_dist_le fun u hu v hv ↦ by
      rw [Metric.mem_closedBall] at hu hv; linarith [dist_triangle_right u v z]) ?_
  have hp_lt : S_j - s * τ j < -1 := by
    have : weightedJarnikDim τ * τ j = 1 + S_j := by
      dsimp only [S_j]; rw [hw_eq, div_mul_cancel₀ _ (hτ j).ne']
    linarith [mul_lt_mul_of_pos_right hs_gt (hτ j)]
  refine Summable.of_nonneg_of_le (fun N ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (fun N ↦ ?_) ((((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp_lt)).congr
      fun N ↦ by push_cast; rfl).mul_left ((2 : ℝ) ^ ((d : ℝ) + s)))
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  calc ∑ _z ∈ G N, (2 * ((N + 1 : ℝ)) ^ (-τ j)) ^ s
      = (G N).card * ((2 : ℝ) ^ s * ((N + 1 : ℝ)) ^ (-τ j * s)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Real.mul_rpow zero_le_two (by positivity),
          ← Real.rpow_mul hN1_pos.le]
    _ ≤ ((2 : ℝ) ^ d * ((N + 1 : ℝ)) ^ S_j) *
          ((2 : ℝ) ^ s * ((N + 1 : ℝ)) ^ (-τ j * s)) :=
        mul_le_mul_of_nonneg_right (hG_card N) (by positivity)
    _ = (2 : ℝ) ^ ((d : ℝ) + s) * ((N + 1 : ℝ)) ^ (S_j - s * τ j) := by
        rw [mul_mul_mul_comm, ← Real.rpow_natCast 2 d, ← Real.rpow_add two_pos,
          ← Real.rpow_add hN1_pos]; congr 2; ring

/-- Logarithmic-numerator variant of `dimH_rectLimsup_le_weightedJarnikDim`: replacing
`(N + 1)⁻¹` by `C * (Real.log (N + 1))^k / (N + 1)` (`C > 0`, `k : ℕ`) preserves the upper
bound `weightedJarnikDim τ` via a `(1 - δ) • τ` exponent sandwich as `δ → 0⁺`. -/
theorem dimH_rectLimsup_log_div_le_weightedJarnikDim {d k : ℕ} (ω : ℕ → Fin d → ℝ)
    {τ : Fin d → ℝ} (hτ : ∀ i, 0 < τ i) {C : ℝ} (hC : 0 < C) :
    dimH {x : Fin d → ℝ | ∃ᶠ N in Filter.atTop,
      ∀ i, |x i - ω (N + 1) i| < (C * (Real.log (N + 1)) ^ k / (N + 1 : ℝ)) ^ (τ i)} ≤
      ENNReal.ofReal (weightedJarnikDim τ) := by
  by_cases hd : d = 0
  · subst hd
    exact (Set.Subsingleton.dimH_zero fun x _ y _ ↦ Subsingleton.elim x y).trans_le zero_le
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  let τ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty τ
  have hτ_min_pos : 0 < τ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hτ i
  have hscale : ∀ δ : ℝ, 0 < δ → δ < 1 →
      weightedJarnikDim (fun i ↦ (1 - δ) * τ i) ≤
        weightedJarnikDim τ + (δ / (1 - δ)) / τ_min := fun δ hδ _ ↦ by
    have h1δ : 0 < 1 - δ := by linarith
    obtain ⟨j, -, hj_min⟩ := Finset.exists_min_image Finset.univ
      (fun m ↦ (1 + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ m), (τ m - τ i)) / τ m)
      Finset.univ_nonempty
    have hw_eq : weightedJarnikDim τ =
        (1 + ∑ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (τ j - τ i)) / τ j :=
      le_antisymm (weightedJarnikDim_le_apply τ j) (by
        simp only [weightedJarnikDim_def, hd, ↓reduceDIte]
        exact Finset.le_inf' Finset.univ_nonempty _ fun m hm ↦ hj_min m hm)
    have hfilt : (Finset.univ.filter fun i ↦ (1 - δ) * τ i < (1 - δ) * τ j) =
        Finset.univ.filter (fun i ↦ τ i < τ j) := by ext i; simp [mul_lt_mul_iff_right₀ h1δ]
    calc weightedJarnikDim (fun i ↦ (1 - δ) * τ i)
        ≤ (1 + ∑ i ∈ Finset.univ.filter (fun i ↦ (1 - δ) * τ i < (1 - δ) * τ j),
            ((1 - δ) * τ j - (1 - δ) * τ i)) / ((1 - δ) * τ j) :=
          weightedJarnikDim_le_apply _ j
      _ = weightedJarnikDim τ + (δ / (1 - δ)) / τ j := by
          rw [hfilt]; simp_rw [← mul_sub, ← Finset.mul_sum]; rw [hw_eq]
          have := h1δ.ne'; have := (hτ j).ne'; field_simp; ring
      _ ≤ weightedJarnikDim τ + (δ / (1 - δ)) / τ_min := by
          gcongr; exact Finset.inf'_le τ (Finset.mem_univ j)
  have hsub_δ : ∀ δ : ℝ, 0 < δ → δ < 1 →
      {x : Fin d → ℝ | ∃ᶠ N in Filter.atTop,
        ∀ i, |x i - ω (N + 1) i| < (C * (Real.log (N + 1)) ^ k / (N + 1 : ℝ)) ^ (τ i)} ⊆
      {x : Fin d → ℝ | ∃ᶠ N in Filter.atTop,
        ∀ i, |x i - ω (N + 1) i| < ((N + 1 : ℝ)) ^ (-((1 - δ) * τ i))} := fun δ hδ _ ↦ by
    have htend :
        Filter.Tendsto (fun x : ℝ ↦ C * (Real.log x) ^ k / x ^ δ) Filter.atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
        (tendsto_rpow_atTop hδ)
      have hcongr : (fun x : ℝ ↦ (Real.log (x ^ δ)) ^ k / (1 * x ^ δ + 0)) =ᶠ[Filter.atTop]
          fun x : ℝ ↦ δ ^ k * ((Real.log x) ^ k / x ^ δ) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.log_rpow hx, mul_pow, one_mul, add_zero, mul_div_assoc]
      simpa [div_mul_eq_mul_div, mul_div_assoc, pow_ne_zero k hδ.ne'] using
        (Filter.Tendsto.congr' hcongr h1).const_mul (C / δ ^ k)
    have hev_N : ∀ᶠ N : ℕ in Filter.atTop,
        C * (Real.log (N + 1)) ^ k / (N + 1 : ℝ) ≤ ((N + 1 : ℝ)) ^ (-(1 - δ)) := by
      filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        tendsto_const_nhds).eventually (htend.eventually (gt_mem_nhds one_pos))] with N hN
      have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      calc C * (Real.log (N + 1 : ℝ)) ^ k / (N + 1 : ℝ)
          ≤ ((N + 1 : ℝ)) ^ δ / ((N + 1 : ℝ)) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
            exact div_le_div_of_nonneg_right
              ((div_lt_one (Real.rpow_pos_of_pos hN1_pos δ)).mp hN).le hN1_pos.le
        _ = ((N + 1 : ℝ)) ^ (-(1 - δ)) := by rw [← Real.rpow_sub hN1_pos]; congr 1; ring
    intro x hx
    refine (hx.and_eventually hev_N).mono fun N ⟨hN_in, hN_bd⟩ i ↦ (hN_in i).trans_le ?_
    have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hbase_nn : 0 ≤ C * (Real.log (N + 1 : ℝ)) ^ k / (N + 1 : ℝ) := div_nonneg
      (mul_nonneg hC.le (pow_nonneg (Real.log_nonneg (by norm_cast; omega)) k)) hN1_pos.le
    exact (Real.rpow_le_rpow hbase_nn hN_bd (hτ i).le).trans_eq
      (by rw [← Real.rpow_mul hN1_pos.le]; congr 1; ring)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let η : ℝ := (ε : ℝ) * τ_min; have hη_pos : 0 < η := mul_pos (mod_cast hε) hτ_min_pos
  let δ : ℝ := min (1 / 2) (η / (1 + η))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hη_pos (by linarith))
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_rat : (δ / (1 - δ)) / τ_min ≤ (ε : ℝ) := by
    have h1 : δ * (1 + η) ≤ η := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have h2 : δ / (1 - δ) ≤ η := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact (div_le_div_of_nonneg_right h2 hτ_min_pos.le).trans_eq
      (mul_div_cancel_right₀ _ hτ_min_pos.ne')
  refine ((dimH_mono (hsub_δ δ hδ_pos hδ_lt1)).trans
    (dimH_rectLimsup_le_weightedJarnikDim ω fun i ↦ mul_pos (by linarith) (hτ i))).trans ?_
  have hw_nn : 0 ≤ weightedJarnikDim τ := by
    simp only [weightedJarnikDim_def, hd, ↓reduceDIte]
    refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ div_nonneg ?_ (hτ j).le
    linarith [Finset.sum_nonneg fun i (hi : i ∈ Finset.univ.filter (fun i ↦ τ i < τ j)) ↦
      sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le]
  calc ENNReal.ofReal (weightedJarnikDim (fun i ↦ (1 - δ) * τ i))
      ≤ ENNReal.ofReal (weightedJarnikDim τ + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal ((hscale δ hδ_pos hδ_lt1).trans (by linarith))
    _ = ENNReal.ofReal (weightedJarnikDim τ) + ε := by
        rw [ENNReal.ofReal_add hw_nn ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Euclidean $L^2$ counterpart of `dimH_rectLimsup_le_weightedJarnikDim` via
`EuclideanSpace.equiv (Fin d) ℝ`. -/
theorem dimH_euclidean_rectLimsup_le_weightedJarnikDim {d : ℕ} (ω : ℕ → Fin d → ℝ)
    {τ : Fin d → ℝ} (hτ : ∀ i, 0 < τ i) :
    dimH {x : EuclideanSpace ℝ (Fin d) | ∃ᶠ N in Filter.atTop,
      ∀ i, |x.ofLp i - ω (N + 1) i| < ((N + 1 : ℝ)) ^ (-τ i)} ≤
      ENNReal.ofReal (weightedJarnikDim τ) := by
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∃ᶠ N in Filter.atTop,
      ∀ i, |x.ofLp i - ω (N + 1) i| < ((N + 1 : ℝ)) ^ (-τ i)} =
    (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' {y : Fin d → ℝ | ∃ᶠ N in Filter.atTop,
      ∀ i, |y i - ω (N + 1) i| < ((N + 1 : ℝ)) ^ (-τ i)} from rfl,
    ContinuousLinearEquiv.dimH_preimage]
  exact dimH_rectLimsup_le_weightedJarnikDim ω hτ

/-- Euclidean $L^2$ counterpart of `dimH_rectLimsup_log_div_le_weightedJarnikDim`. -/
theorem dimH_euclidean_rectLimsup_log_div_le_weightedJarnikDim {d k : ℕ}
    (ω : ℕ → Fin d → ℝ) {τ : Fin d → ℝ} (hτ : ∀ i, 0 < τ i) {C : ℝ} (hC : 0 < C) :
    dimH {x : EuclideanSpace ℝ (Fin d) | ∃ᶠ N in Filter.atTop, ∀ i,
      |x.ofLp i - ω (N + 1) i| < (C * (Real.log (N + 1)) ^ k / (N + 1 : ℝ)) ^ (τ i)} ≤
      ENNReal.ofReal (weightedJarnikDim τ) := by
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∃ᶠ N in Filter.atTop, ∀ i,
      |x.ofLp i - ω (N + 1) i| < (C * (Real.log (N + 1)) ^ k / (N + 1 : ℝ)) ^ (τ i)} =
    (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' {y : Fin d → ℝ | ∃ᶠ N in Filter.atTop, ∀ i,
      |y i - ω (N + 1) i| < (C * (Real.log (N + 1)) ^ k / (N + 1 : ℝ)) ^ (τ i)} from rfl,
    ContinuousLinearEquiv.dimH_preimage]
  exact dimH_rectLimsup_log_div_le_weightedJarnikDim ω hτ hC

end CoveringUpperBound

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness (`d = 2`, `a = ![1, 1]`, `t = ![0, 1]`):
`wangWuDim a t = 3 / 2 < 2` and `wangWuDim a 0 = 2`. -/
theorem wangWuDim_witness_two :
    wangWuDim (![1, 1] : Fin 2 → ℝ) ![0, 1] = 3 / 2 ∧
      wangWuDim (![1, 1] : Fin 2 → ℝ) ![0, 0] = 2 := by
  have ha : ∀ j : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
  have ht : ∀ j : Fin 2, 0 ≤ (![0, 1] : Fin 2 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
  have ht0 : ∀ j : Fin 2, (![0, 0] : Fin 2 → ℝ) j = 0 := fun j ↦ by fin_cases j <;> rfl
  refine ⟨le_antisymm ?_ ?_, (wangWuDim_eq_dim_iff ha fun j ↦ (ht0 j).ge).mpr ht0⟩
  · refine (wangWuDim_le_candidate ha ht (show (0 : ℝ) < 2 by norm_num)).trans_eq ?_
    rw [wangWuCandidate_eq_sum_min_max (show (0 : ℝ) < 2 by norm_num) ht, Fin.sum_univ_two]
    norm_num
  · simp only [wangWuDim_def, Nat.reduceEqDiff, ↓reduceDIte, Finset.le_inf'_iff]
    intro A hA
    rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨j, -, rfl⟩
    · fin_cases j <;>
        · rw [wangWuCandidate_eq_sum_min_max (by norm_num) ht, Fin.sum_univ_two]; norm_num
    · fin_cases j <;>
        · rw [wangWuCandidate_eq_sum_min_max (by norm_num) ht, Fin.sum_univ_two]; norm_num

/-- Sharpness witness for `wangWuDim_eq_dim_iff`: a strictly positive increment `t = ![0, 1]`
strictly lowers `wangWuDim (![1, 1]) ![0, 1]` below ambient dimension `2`. -/
theorem wangWuDim_strict_lt_dim_witness :
    wangWuDim (![1, 1] : Fin 2 → ℝ) ![0, 1] < 2 := by
  rw [wangWuDim_witness_two.1]; norm_num

end Witnesses

end MeasureTheory
