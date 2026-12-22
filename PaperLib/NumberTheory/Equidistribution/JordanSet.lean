/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Equidistribution.MultiDim

/-!
# Jordan-Measurable Equidistribution and Zero-Frontier Helpers

This module extends multidimensional equidistribution modulo one
(`Real.IsEquidistributedModOneMulti`) from axis-aligned boxes to arbitrary Jordan-measurable
subsets $S \subseteq [0, 1)^k$ whose topological frontier satisfies $\lambda(\partial S) = 0$, and
provides a hyperplane / half-space zero-frontier toolkit together with planar Fubini area integral
formulas in dimension $k = 2$. All results are proved unconditionally under standard Lean axioms.

## Main results

- `Real.tendsto_cesaro_mem_of_isEquidistributedModOneMulti_of_volume_frontier_eq_zero`: if
  $s : \mathbb{N} \to \mathbb{R}^k$ is equidistributed modulo $1$ and $S \subseteq [0, 1)^k$ has
  $\lambda(\partial S) = 0$, then the empirical frequency of $\{s_n\} \in S$ converges to
  $\lambda(S)$.
- `Real.volume_hyperplane_eq_zero`, `Real.volume_frontier_unitCube_eq_zero`,
  `Real.volume_frontier_halfSpace_lt_eq_zero`, `Real.volume_frontier_halfSpace_gt_eq_zero`,
  `Real.volume_frontier_halfSpace_le_eq_zero`, `Real.volume_frontier_halfSpace_ge_eq_zero`,
  `Real.volume_frontier_inter_eq_zero`, `Real.volume_frontier_union_eq_zero`: zero-frontier
  building blocks for affine half-spaces, $[0, 1)^k$, finite intersections, and finite unions.
- `Real.volume_real_fin_two_eq_integral`, `Real.volume_real_fin_two_eq_integral_swap`: planar
  Fubini area integral formulas for measurable subsets $S \subseteq [0, 1)^2$.

## References

- L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences* (1974), Wiley-Interscience,
  New York, Chapter 1, Section 1.1 and Chapter 2.
* Xiaomin Li, *Webster Sequences, Apportionment Problems, and Just-In-Time Sequencing*,
  arXiv:2006.16237 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

open PaperLib.MeasureTheory

namespace Real

private lemma volume_real_biUnion_gridBox {k M : ℕ} (hM1 : 1 ≤ M) (J : Finset (Fin k → Fin M)) :
    MeasureTheory.volume.real (⋃ c ∈ J, gridBox M c) =
      ∑ c ∈ J, MeasureTheory.volume.real (gridBox M c) :=
  MeasureTheory.measureReal_biUnion_finset
    (pairwiseDisjoint_gridBox.subset (Finset.coe_subset.mpr (Finset.subset_univ _)))
    (fun c _ ↦ measurableSet_gridBox c)
    (fun c _ ↦ ((MeasureTheory.measure_mono (gridBox_subset_unitCube hM1 c)).trans_lt
      (by rw [PaperLib.MeasureTheory.volume_unitCube k]; exact ENNReal.one_lt_top)).ne)

private lemma tendsto_cesaro_biUnion_gridBox {k M : ℕ} (hM1 : 1 ≤ M) {s : ℕ → Fin k → ℝ}
    (hs : IsEquidistributedModOneMulti s) (J : Finset (Fin k → Fin M))
    [inst : DecidablePred fun n ↦ (fun i ↦ Int.fract (s n i)) ∈ ⋃ c ∈ J, gridBox M c] :
    Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
      (fun i ↦ Int.fract (s n i)) ∈ ⋃ c ∈ J, gridBox M c).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (MeasureTheory.volume.real (⋃ c ∈ J, gridBox M c))) := by
  classical
  rw [Subsingleton.elim inst (fun _ ↦ Classical.propDecidable _),
    volume_real_biUnion_gridBox hM1 J]
  refine (tendsto_finsetSum J fun c _ ↦ tendsto_cesaro_gridBox hM1 hs c).congr fun N ↦ ?_
  let P (c : Fin k → Fin M) :=
    @Finset.filter ℕ (fun n ↦ (fun i ↦ Int.fract (s n i)) ∈ gridBox M c)
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)
  have hdisj : Set.PairwiseDisjoint (J : Set (Fin k → Fin M)) P := by
    intro c₁ _ c₂ _ hne; dsimp only [Function.onFun, P]; rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_filter] at hn₁ hn₂
    exact Set.disjoint_left.mp (pairwiseDisjoint_gridBox (Finset.mem_univ c₁)
      (Finset.mem_univ c₂) hne) hn₁.2 hn₂.2
  have heq : @Finset.filter ℕ (fun n ↦ (fun i ↦ Int.fract (s n i)) ∈ ⋃ c ∈ J, gridBox M c)
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N) = J.biUnion P := by
    ext n; simp only [P, Finset.mem_filter, Finset.mem_biUnion, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨hn, c, hc, hg⟩ ↦ ⟨c, hc, hn, hg⟩, fun ⟨c, hc, hn, hg⟩ ↦ ⟨hn, c, hc, hg⟩⟩
  rw [heq, Finset.card_biUnion hdisj]; push_cast; rw [Finset.sum_div]

private lemma card_fract_filter_div_le_of_subset {k : ℕ} (s : ℕ → Fin k → ℝ) (N : ℕ)
    {A B : Set (Fin k → ℝ)} (hAB : A ⊆ B)
    [DecidablePred fun n ↦ (fun i ↦ Int.fract (s n i)) ∈ A]
    [DecidablePred fun n ↦ (fun i ↦ Int.fract (s n i)) ∈ B] :
    (((Finset.Icc 1 N).filter fun n ↦ (fun i ↦ Int.fract (s n i)) ∈ A).card : ℝ) / (N : ℝ) ≤
      (((Finset.Icc 1 N).filter fun n ↦ (fun i ↦ Int.fract (s n i)) ∈ B).card : ℝ) / (N : ℝ) := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_))
    (Nat.cast_nonneg N)
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hAB hn.2⟩

/-- **Jordan-measurable equidistribution theorem**: if $s : \mathbb{N} \to \mathbb{R}^k$ is
equidistributed modulo $1$ and $S \subseteq [0, 1)^k$ satisfies $\lambda(\partial S) = 0$, then the
proportion of $n \in \{1, \dots, N\}$ with $\{s_n\} \in S$ converges to $\lambda(S)$ as
$N \to \infty$. -/
theorem tendsto_cesaro_mem_of_isEquidistributedModOneMulti_of_volume_frontier_eq_zero {k : ℕ}
    {s : ℕ → Fin k → ℝ} (hs : IsEquidistributedModOneMulti s)
    {S : Set (Fin k → ℝ)} (hS : S ⊆ PaperLib.MeasureTheory.unitCube k)
    (hfr : MeasureTheory.volume (frontier S) = 0)
    [DecidablePred fun n ↦ (fun i ↦ Int.fract (s n i)) ∈ S] :
    Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
      (fun i ↦ Int.fract (s n i)) ∈ S).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (MeasureTheory.volume.real S)) := by
  classical
  -- Step 1: Compactness of `frontier S` implies its `(1 / M)`-thickening has vanishing measure.
  have hfr_sub : frontier S ⊆ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1 :=
    frontier_subset_closure.trans (closure_minimal (fun x hx i _ ↦
      ⟨(mem_unitCube.mp (hS hx) i).1, (mem_unitCube.mp (hS hx) i).2.le⟩)
      (isClosed_set_pi fun _ _ ↦ isClosed_Icc))
  have hfr_comp : IsCompact (frontier S) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_frontier hfr_sub
  have hthick : Filter.Tendsto (fun M : ℕ ↦
      (MeasureTheory.volume (Metric.cthickening (1 / (M : ℝ)) (frontier S))).toReal)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_measure_cthickening_of_isCompact (μ := MeasureTheory.volume) hfr_comp
    rw [hfr] at h0
    have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (h0.comp tendsto_one_div_atTop_nhds_zero_nat)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h1
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hthick (ε / 2) (by positivity)
  let M : ℕ := max M₀ 1; have hM1 : 1 ≤ M := le_max_right M₀ 1
  have hthick_lt :
      (MeasureTheory.volume (Metric.cthickening (1 / (M : ℝ)) (frontier S))).toReal < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using
      hM₀ M (le_max_left M₀ 1)
  -- Step 2: Bracket `S` between inner and outer `gridBox` unions `U ⊆ S ⊆ V`.
  let I := Finset.univ.filter fun c : Fin k → Fin M ↦ gridBox M c ⊆ S
  let O := Finset.univ.filter fun c : Fin k → Fin M ↦ (gridBox M c ∩ S).Nonempty
  let U := ⋃ c ∈ I, gridBox M c; let V := ⋃ c ∈ O, gridBox M c
  have hUS : U ⊆ S := Set.iUnion₂_subset fun c hc ↦ (Finset.mem_filter.mp hc).2
  have hSV : S ⊆ V := fun x hx ↦ let ⟨c, hc⟩ := exists_mem_gridBox_of_mem_unitCube hM1 (hS hx)
    Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨x, hc, hx⟩⟩) hc
  have hdiff_sub : V \ U ⊆ Metric.cthickening (1 / (M : ℝ)) (frontier S) := by
    intro x ⟨hxV, hxU⟩
    dsimp only [V] at hxV; rw [Set.mem_iUnion₂] at hxV
    rcases hxV with ⟨c, hcO, hx_grid⟩
    rw [Finset.mem_filter] at hcO
    rcases hcO.2 with ⟨s₀, hs₀_grid, hs₀_S⟩
    have hc_not_I : ¬ (gridBox M c ⊆ S) := fun hsub ↦
      hxU (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hsub⟩) hx_grid)
    rw [Set.not_subset] at hc_not_I; rcases hc_not_I with ⟨t₀, ht₀_grid, ht₀_notS⟩
    have hfr_meet : (gridBox M c ∩ frontier S).Nonempty := by
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hdisj
      rcases (isPreconnected_gridBox c).subset_or_subset (u := interior S) (v := interior Sᶜ)
          isOpen_interior isOpen_interior
          (by
            rw [Set.disjoint_left]
            exact fun z hz1 hz2 ↦ interior_subset hz2 (interior_subset hz1))
          (by simpa only [compl_frontier_eq_union_interior] using hdisj.subset_compl_right) with
          h1 | h2
      · exact ht₀_notS (interior_subset (h1 ht₀_grid))
      · exact (interior_subset (h2 hs₀_grid)) hs₀_S
    rcases hfr_meet with ⟨w, hw_grid, hw_fr⟩
    exact Metric.closedBall_subset_cthickening hw_fr (1 / (M : ℝ))
      (Metric.mem_closedBall.mpr (dist_le_inv_of_mem_gridBox hM1 hx_grid hw_grid))
  have hV_le : MeasureTheory.volume V ≤ 1 := (MeasureTheory.measure_mono (Set.iUnion₂_subset
    fun c _ ↦ gridBox_subset_unitCube hM1 c)).trans_eq (PaperLib.MeasureTheory.volume_unitCube k)
  have hV_ne_top : MeasureTheory.volume V ≠ ⊤ := (hV_le.trans_lt ENNReal.one_lt_top).ne
  have hS_ne_top : MeasureTheory.volume S ≠ ⊤ :=
    ((MeasureTheory.measure_mono hSV).trans_lt (hV_le.trans_lt ENNReal.one_lt_top)).ne
  have hdiff_real : MeasureTheory.volume.real V - MeasureTheory.volume.real U < ε / 2 := by
    rw [← MeasureTheory.measureReal_sdiff (hUS.trans hSV)
      (Finset.measurableSet_biUnion I fun c _ ↦ measurableSet_gridBox c) hV_ne_top]
    exact (ENNReal.toReal_mono hfr_comp.isBounded.cthickening.measure_lt_top.ne
      (MeasureTheory.measure_mono hdiff_sub)).trans_lt hthick_lt
  -- Step 3: Sandwich the empirical frequency of `S` between those of `U` and `V`.
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_cesaro_biUnion_gridBox hM1 hs I)
    (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_cesaro_biUnion_gridBox hM1 hs O)
    (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := abs_lt.mp (by simpa only [Real.dist_eq] using hN₁ N ((le_max_left N₁ N₂).trans hN))
  have h2 := abs_lt.mp (by simpa only [Real.dist_eq] using hN₂ N ((le_max_right N₁ N₂).trans hN))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [h1.1, card_fract_filter_div_le_of_subset s N hUS,
      MeasureTheory.measureReal_mono hSV hV_ne_top, hdiff_real],
    by linarith [h2.2, card_fract_filter_div_le_of_subset s N hSV,
      MeasureTheory.measureReal_mono hUS hS_ne_top, hdiff_real]⟩

/-- Every affine hyperplane $\{x \in \mathbb{R}^k : \sum_i w_i x_i = c\}$ with $w \neq 0$ has
Lebesgue measure zero. -/
theorem volume_hyperplane_eq_zero {k : ℕ} {w : Fin k → ℝ} (hw : w ≠ 0) (c : ℝ) :
    MeasureTheory.volume {x : Fin k → ℝ | ∑ i, w i * x i = c} = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, w i₀ ≠ 0 := by by_contra! hall; exact hw (funext hall)
  let L : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i, w i * x i
      map_add' := fun x y ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hker : LinearMap.ker L ≠ ⊤ := fun htop ↦ hi₀ ((by
    simp [L, Pi.single_apply] : L (Pi.single i₀ (1 : ℝ)) = w i₀) ▸
      LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
  let x₀ : Fin k → ℝ := Pi.single i₀ (c / w i₀)
  have hx₀ : L x₀ = c := by simp [L, x₀, Pi.single_apply, mul_div_cancel₀ c hi₀]
  have hpre : {x : Fin k → ℝ | ∑ i, w i * x i = c} =
      (fun x ↦ (-x₀) + x) ⁻¹' (LinearMap.ker L : Set (Fin k → ℝ)) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      add_comm (-x₀), ← sub_eq_add_neg, map_sub, sub_eq_zero, hx₀, L]; rfl
  rw [hpre, MeasureTheory.measure_preimage_add]
  exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker L) hker

/-- The topological frontier of `PaperLib.MeasureTheory.unitCube k` has Lebesgue measure zero. -/
theorem volume_frontier_unitCube_eq_zero (k : ℕ) :
    MeasureTheory.volume (frontier (PaperLib.MeasureTheory.unitCube k)) = 0 := by
  have hsub : frontier (PaperLib.MeasureTheory.unitCube k) ⊆
      ⋃ i : Fin k, ({x : Fin k → ℝ | x i = 0} ∪ {x : Fin k → ℝ | x i = 1}) := by
    have hcl : closure (PaperLib.MeasureTheory.unitCube k) ⊆ Set.pi Set.univ fun _ : Fin k ↦
        Set.Icc (0 : ℝ) 1 :=
      closure_minimal (fun x hx i _ ↦
        ⟨(mem_unitCube.mp hx i).1, (mem_unitCube.mp hx i).2.le⟩)
        (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
    have hint : (Set.pi Set.univ fun _ : Fin k ↦ Set.Ioo (0 : ℝ) 1) ⊆
        interior (PaperLib.MeasureTheory.unitCube k) :=
      interior_maximal (fun x hx ↦ PaperLib.MeasureTheory.mem_unitCube.mpr fun i ↦
        ⟨(hx i (Set.mem_univ i)).1.le, (hx i (Set.mem_univ i)).2⟩)
        (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    intro x hx; have h1 := hcl hx.1
    have h2 : x ∉ Set.pi Set.univ fun _ : Fin k ↦ Set.Ioo (0 : ℝ) 1 := fun hm ↦ hx.2 (hint hm)
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_true_left, not_forall, not_and_or,
      not_lt] at h2
    rcases h2 with ⟨i, hle | hge⟩
    · exact Set.mem_iUnion.mpr ⟨i, Or.inl (le_antisymm hle (h1 i (Set.mem_univ i)).1)⟩
    · exact Set.mem_iUnion.mpr ⟨i, Or.inr (le_antisymm (h1 i (Set.mem_univ i)).2 hge)⟩
  refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null fun i ↦ ?_)
  have hw : (Pi.single i (1 : ℝ) : Fin k → ℝ) ≠ 0 := fun h ↦ by simpa using congr_fun h i
  exact MeasureTheory.measure_union_null
    (by simpa [Pi.single_apply] using volume_hyperplane_eq_zero hw 0)
    (by simpa [Pi.single_apply] using volume_hyperplane_eq_zero hw 1)

private lemma continuous_linear_sum {k : ℕ} (w : Fin k → ℝ) :
    Continuous (fun x : Fin k → ℝ ↦ ∑ i : Fin k, w i * x i) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

/-- The strict affine half-space $\{x \in \mathbb{R}^k : \sum_i w_i x_i < c\}$ ($w \neq 0$) has
zero-measure frontier. -/
theorem volume_frontier_halfSpace_lt_eq_zero {k : ℕ} {w : Fin k → ℝ} (hw : w ≠ 0) (c : ℝ) :
    MeasureTheory.volume (frontier {x : Fin k → ℝ | ∑ i, w i * x i < c}) = 0 :=
  MeasureTheory.measure_mono_null (frontier_lt_subset_eq (continuous_linear_sum w) continuous_const)
    (volume_hyperplane_eq_zero hw c)

/-- The strict affine half-space $\{x \in \mathbb{R}^k : c < \sum_i w_i x_i\}$ ($w \neq 0$) has
zero-measure frontier. -/
theorem volume_frontier_halfSpace_gt_eq_zero {k : ℕ} {w : Fin k → ℝ} (hw : w ≠ 0) (c : ℝ) :
    MeasureTheory.volume (frontier {x : Fin k → ℝ | c < ∑ i, w i * x i}) = 0 :=
  MeasureTheory.measure_mono_null (frontier_lt_subset_eq continuous_const (continuous_linear_sum w))
    (by simpa only [eq_comm] using volume_hyperplane_eq_zero hw c)

/-- The closed affine half-space $\{x \in \mathbb{R}^k : \sum_i w_i x_i \le c\}$ ($w \neq 0$) has
zero-measure frontier. -/
theorem volume_frontier_halfSpace_le_eq_zero {k : ℕ} {w : Fin k → ℝ} (hw : w ≠ 0) (c : ℝ) :
    MeasureTheory.volume (frontier {x : Fin k → ℝ | ∑ i, w i * x i ≤ c}) = 0 :=
  MeasureTheory.measure_mono_null (frontier_le_subset_eq (continuous_linear_sum w) continuous_const)
    (volume_hyperplane_eq_zero hw c)

/-- The closed affine half-space $\{x \in \mathbb{R}^k : c \le \sum_i w_i x_i\}$ ($w \neq 0$) has
zero-measure frontier. -/
theorem volume_frontier_halfSpace_ge_eq_zero {k : ℕ} {w : Fin k → ℝ} (hw : w ≠ 0) (c : ℝ) :
    MeasureTheory.volume (frontier {x : Fin k → ℝ | c ≤ ∑ i, w i * x i}) = 0 :=
  MeasureTheory.measure_mono_null (frontier_le_subset_eq continuous_const (continuous_linear_sum w))
    (by simpa only [eq_comm] using volume_hyperplane_eq_zero hw c)

/-- Intersection stability for zero-measure frontiers. -/
theorem volume_frontier_inter_eq_zero {k : ℕ} {A B : Set (Fin k → ℝ)}
    (hA : MeasureTheory.volume (frontier A) = 0) (hB : MeasureTheory.volume (frontier B) = 0) :
    MeasureTheory.volume (frontier (A ∩ B)) = 0 :=
  MeasureTheory.measure_mono_null ((frontier_inter_subset A B).trans
    (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))
    (MeasureTheory.measure_union_null hA hB)

/-- Union stability for zero-measure frontiers. -/
theorem volume_frontier_union_eq_zero {k : ℕ} {A B : Set (Fin k → ℝ)}
    (hA : MeasureTheory.volume (frontier A) = 0) (hB : MeasureTheory.volume (frontier B) = 0) :
    MeasureTheory.volume (frontier (A ∪ B)) = 0 :=
  MeasureTheory.measure_mono_null ((frontier_union_subset A B).trans
    (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))
    (MeasureTheory.measure_union_null hA hB)

private lemma intervalIntegral_zero_one_eq_integral {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, x ∉ Set.Ico (0 : ℝ) 1 → g x = 0) : ∫ x in (0 : ℝ)..1, g x = ∫ x : ℝ, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hg]

private lemma integrable_finTwoArrow_indicator {S : Set (Fin 2 → ℝ)}
    (hS : S ⊆ PaperLib.MeasureTheory.unitCube 2) (hSm : MeasurableSet S) :
    MeasureTheory.Integrable (fun q : ℝ × ℝ ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) ![q.1, q.2]) ∧
      MeasureTheory.volume.real S =
        ∫ q : ℝ × ℝ, Set.indicator S (fun _ ↦ (1 : ℝ)) ![q.1, q.2] := by
  have hvol_lt : MeasureTheory.volume S < ⊤ := (MeasureTheory.measure_mono hS).trans_lt
    (by rw [PaperLib.MeasureTheory.volume_unitCube 2]; exact ENNReal.one_lt_top)
  have hmp := (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  refine ⟨(by ext ⟨x, y⟩; rfl : (fun q : ℝ × ℝ ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) ![q.1, q.2])
      = (Set.indicator S (fun _ ↦ (1 : ℝ))) ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) ▸
    hmp.integrable_comp_of_integrable ((MeasureTheory.integrable_indicator_iff hSm).mpr
      (MeasureTheory.integrableOn_const hvol_lt.ne)), ?_⟩
  rw [← MeasureTheory.integral_indicator_one hSm]
  exact (hmp.integral_comp' (Set.indicator S (fun _ ↦ (1 : ℝ)))).symm

private lemma indicator_finTwoArrow_eq_zero_of_fst_notMem {S : Set (Fin 2 → ℝ)}
    (hS : S ⊆ PaperLib.MeasureTheory.unitCube 2) {x y : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1) :
    Set.indicator S (fun _ ↦ (1 : ℝ)) ![x, y] = 0 :=
  Set.indicator_of_notMem (fun hm ↦ hx (by simpa using mem_unitCube.mp (hS hm) 0)) _

private lemma indicator_finTwoArrow_eq_zero_of_snd_notMem {S : Set (Fin 2 → ℝ)}
    (hS : S ⊆ PaperLib.MeasureTheory.unitCube 2) {x y : ℝ} (hy : y ∉ Set.Ico (0 : ℝ) 1) :
    Set.indicator S (fun _ ↦ (1 : ℝ)) ![x, y] = 0 :=
  Set.indicator_of_notMem (fun hm ↦ hy (by simpa using mem_unitCube.mp (hS hm) 1)) _

/-- Planar Fubini area formula for measurable subsets $S \subseteq [0, 1)^2$ (integrating $y$ inner
and $x$ outer). -/
theorem volume_real_fin_two_eq_integral {S : Set (Fin 2 → ℝ)}
    (hS : S ⊆ unitCube 2) (hSm : MeasurableSet S) : MeasureTheory.volume.real S =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Set.indicator S (fun _ ↦ (1 : ℝ)) ![x, y] := by
  obtain ⟨hint_prod, hvol⟩ := integrable_finTwoArrow_indicator hS hSm
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ] at hint_prod hvol
  rw [hvol, MeasureTheory.integral_prod _ hint_prod, ← intervalIntegral_zero_one_eq_integral
    fun x hx ↦ by
      simp_rw [indicator_finTwoArrow_eq_zero_of_fst_notMem hS hx]
      exact MeasureTheory.integral_zero ℝ ℝ]
  exact intervalIntegral.integral_congr fun x _ ↦
    (intervalIntegral_zero_one_eq_integral
      fun y hy ↦ indicator_finTwoArrow_eq_zero_of_snd_notMem hS hy).symm

/-- Swapped-order planar Fubini area formula for measurable subsets $S \subseteq [0, 1)^2$
(integrating $x$ inner and $y$ outer). -/
theorem volume_real_fin_two_eq_integral_swap {S : Set (Fin 2 → ℝ)}
    (hS : S ⊆ unitCube 2) (hSm : MeasurableSet S) : MeasureTheory.volume.real S =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, Set.indicator S (fun _ ↦ (1 : ℝ)) ![x, y] := by
  obtain ⟨hint_prod, hvol⟩ := integrable_finTwoArrow_indicator hS hSm
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ] at hint_prod hvol
  rw [hvol, MeasureTheory.integral_prod_symm _ hint_prod, ← intervalIntegral_zero_one_eq_integral
    fun y hy ↦ by
      simp_rw [indicator_finTwoArrow_eq_zero_of_snd_notMem hS hy]
      exact MeasureTheory.integral_zero ℝ ℝ]
  exact intervalIntegral.integral_congr fun y _ ↦
    (intervalIntegral_zero_one_eq_integral
      fun x hx ↦ indicator_finTwoArrow_eq_zero_of_fst_notMem hS hx).symm

end Real
