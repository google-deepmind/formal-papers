module

public import PaperLib.Analysis.Fourier.PontryaginPlancherel
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.MeasureTheory.Group.SemidirectProduct
import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.RepresentationTheory.Compact.PeterWeyl

/-!
# Compact–Discrete, Product, and Circle Plancherel Duality

Building on the general Hausdorff LCA Plancherel theorem (`PontryaginDual.dualMeasure`,
`PontryaginDual.plancherelEquiv`), uniqueness (`PontryaginDual.dualMeasure_unique`), and
biduality (`PontryaginDual.dualMeasure_dualMeasure`), this module establishes:

1. Haar and regularity theorems for counting measure `Measure.count` on arbitrary discrete
   topological groups, normalized Haar probability measure `TauCeti.haarProb` on arbitrary
   compact Hausdorff topological groups, and products of regular $\sigma$-finite measures
   (`PontryaginDual.isHaarMeasure_count`, `PontryaginDual.regular_count`,
   `PontryaginDual.regular_haarProb`, `PontryaginDual.regular_prod`).
2. Compact–discrete Plancherel dual measure evaluations:
   * For compact Hausdorff abelian $G$: `dualMeasure (TauCeti.haarProb G) = Measure.count`
     (`PontryaginDual.dualMeasure_haarProb_eq_count`).
   * For discrete abelian $D$: `dualMeasure (Measure.count : Measure D) = TauCeti.haarProb (Dual D)`
     (`PontryaginDual.dualMeasure_count_eq_haarProb`).
3. Product Plancherel theorem:
   `dualMeasure (μ₁.prod μ₂) =`
   `((dualMeasure μ₁).prod (dualMeasure μ₂)).map (prodMulEquiv G₁ G₂).symm`
   (`PontryaginDual.dualMeasure_prod`).
4. Explicit $\widehat{K} \times \mathbb{T} \leftrightarrow K \times \mathbb{Z}$ unitary Plancherel
   equivalence (`PontryaginDual.prodCirclePlancherelEquiv`) and $L^1 \cap L^2$ pointwise Fourier
   integral formula (`PontryaginDual.coeFn_prodCirclePlancherelEquiv_toLp`).

## Main declarations

* `PontryaginDual.isHaarMeasure_count`, `PontryaginDual.regular_count`,
  `PontryaginDual.regular_haarProb`, `PontryaginDual.regular_prod`.
* `PontryaginDual.dualMeasure_haarProb_eq_count`,
  `PontryaginDual.dualMeasure_count_eq_haarProb`.
* `PontryaginDual.dualMeasure_prod`.
* `PontryaginDual.prodCirclePlancherelEquiv`,
  `PontryaginDual.coeFn_prodCirclePlancherelEquiv_toLp`.

## Formalization notes

None.

## References

* Fatemeh Esmaeelzadeh, *The square integrable representations on generalized Weyl-Heisenberg
  groups*, arXiv:2102.08719 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open CompactlySupportedContinuousMap Filter Function MeasureTheory MeasureTheory.Measure
open Set Topology
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace PontryaginDual

/-! ### 1. Haar Measure and Regularity for Discrete Counting, Compact Probability, and Products -/

section HaarAndRegularity

/-- On any discrete topological group `D` equipped with its Borel $\sigma$-algebra, counting
measure `Measure.count` is a left Haar measure. -/
theorem isHaarMeasure_count (D : Type*) [Group D] [TopologicalSpace D] [DiscreteTopology D]
    [MeasurableSpace D] [BorelSpace D] :
    (Measure.count : Measure D).IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    have hfin : K.Finite := hK.finite_of_discrete
    rw [Measure.count_apply_finite K hfin]
    exact ENNReal.natCast_lt_top _
  open_pos U _ hUne := by
    obtain ⟨x, hx⟩ := hUne
    have h1 : (Measure.count : Measure D) {x} = 1 := Measure.count_singleton x
    exact (lt_of_lt_of_le (by rw [h1]; exact zero_lt_one)
      (measure_mono (Set.singleton_subset_iff.mpr hx))).ne'
  map_mul_left_eq_self g := by
    ext s hs
    have hmul : Continuous (fun y : D ↦ g * y) := continuous_const_mul g
    rw [Measure.map_apply hmul.measurable hs,
      Measure.count_apply (hmul.measurable hs), Measure.count_apply hs]
    have hpre : (fun y : D ↦ g * y) ⁻¹' s = (fun y : D ↦ g⁻¹ * y) '' s := by
      ext y
      exact ⟨fun hy ↦ ⟨g * y, hy, by simp⟩, by rintro ⟨z, hz, rfl⟩; simp [hz]⟩
    rw [hpre, (mul_right_injective g⁻¹).encard_image s]

/-- On any discrete topological group `D` equipped with its Borel $\sigma$-algebra, counting
measure `Measure.count` is regular (without countability assumptions on `D`). -/
theorem regular_count (D : Type*) [Group D] [TopologicalSpace D] [DiscreteTopology D]
    [MeasurableSpace D] [BorelSpace D] :
    (Measure.count : Measure D).Regular := by
  have _ : (Measure.count : Measure D).IsHaarMeasure := isHaarMeasure_count D
  have _ : (Measure.count : Measure D).OuterRegular :=
    ⟨fun s _ _ hr ↦ ⟨s, Subset.rfl, isOpen_discrete s, hr⟩⟩
  refine ⟨fun U _ r hr ↦ ?_⟩
  by_cases hU : U.Finite
  · exact ⟨U, Subset.rfl, hU.isCompact, hr⟩
  · have htop : r < ⊤ := lt_of_lt_of_le hr le_top
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt htop.ne_top
    obtain ⟨t, htU, hcard⟩ := (Set.not_finite.mp hU).exists_subset_card_eq n
    refine ⟨(t : Set D), htU, t.finite_toSet.isCompact, ?_⟩
    rw [Measure.count_apply_finset t, hcard]
    exact hn

/-- Normalized Haar probability measure `TauCeti.haarProb G` on any compact Hausdorff topological
group `G` is regular. -/
theorem regular_haarProb (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] :
    (TauCeti.haarProb G).Regular := by
  rw [TauCeti.haarProb_def]
  have hpos : (0 : ℝ≥0∞) < (Measure.haar : Measure G) univ :=
    isOpen_univ.measure_pos _ Set.univ_nonempty
  exact Measure.Regular.smul (ENNReal.inv_ne_top.mpr hpos.ne')

private theorem regular_prod_of_secondCountable_of_isFiniteMeasure {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [μ.Regular] [IsFiniteMeasure μ]
    (ν : Measure Y) [ν.Regular] [IsFiniteMeasure ν] :
    (μ.prod ν).Regular := by
  have hInner : Measure.InnerRegularWRT (μ.prod ν) IsCompact IsOpen := by
    intro W hW r hr
    by_cases hX : IsEmpty X
    · have hW0 : W = ∅ := Set.eq_empty_of_isEmpty W
      simp [hW0] at hr
    · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hX
      obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis X
      let b₀ : Set (Set X) := { U ∈ b | IsCompact (closure U) }
      have hb₀_ne : b₀.Nonempty := by
        obtain ⟨K₀, hK₀_comp, hx₀_int, _⟩ := exists_compact_subset isOpen_univ (Set.mem_univ x₀)
        obtain ⟨U₀, hU₀b, _, hU₀int⟩ :=
          hb_basis.exists_subset_of_mem_open hx₀_int isOpen_interior
        have hU₀cl : closure U₀ ⊆ K₀ :=
          hK₀_comp.isClosed.closure_subset_iff.mpr (hU₀int.trans interior_subset)
        exact ⟨U₀, hU₀b, hK₀_comp.of_isClosed_subset isClosed_closure hU₀cl⟩
      have hb₀_count : b₀.Countable := hb_count.mono fun _ h ↦ h.1
      obtain ⟨U, hU_range⟩ := hb₀_count.exists_eq_range hb₀_ne
      have hU_mem : ∀ n : ℕ, U n ∈ b₀ := fun n ↦ hU_range.symm ▸ Set.mem_range_self n
      have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ hb_basis.isOpen (hU_mem n).1
      have hU_cl_comp : ∀ n : ℕ, IsCompact (closure (U n)) := fun n ↦ (hU_mem n).2
      let V : ℕ → Set Y := fun n ↦ ⋃₀ { V' : Set Y | IsOpen V' ∧ closure (U n) ×ˢ V' ⊆ W }
      have hV_open : ∀ n : ℕ, IsOpen (V n) := fun n ↦ isOpen_sUnion fun _ h ↦ h.1
      have hUV_sub : ∀ n : ℕ, closure (U n) ×ˢ V n ⊆ W := by
        intro n p ⟨hp1, V', hV', hp2⟩
        exact hV'.2 ⟨hp1, hp2⟩
      have hW_eq : W = ⋃ n : ℕ, U n ×ˢ V n := by
        apply Set.Subset.antisymm
        · rintro ⟨x, y⟩ hxy
          obtain ⟨O₁, O₂, hO₁, hO₂, hxO₁, hyO₂, hO₁₂⟩ := isOpen_prod_iff.mp hW x y hxy
          obtain ⟨K₁, hK₁_comp, hx_int, hK₁_sub⟩ := exists_compact_subset hO₁ hxO₁
          obtain ⟨U', hU'b, hxU', hU'int⟩ :=
            hb_basis.exists_subset_of_mem_open hx_int isOpen_interior
          have hU'cl : closure U' ⊆ K₁ :=
            hK₁_comp.isClosed.closure_subset_iff.mpr (hU'int.trans interior_subset)
          have hU'mem : U' ∈ b₀ := ⟨hU'b, hK₁_comp.of_isClosed_subset isClosed_closure hU'cl⟩
          rw [hU_range] at hU'mem
          obtain ⟨n, rfl⟩ := hU'mem
          refine Set.mem_iUnion.mpr ⟨n, hxU', O₂, ⟨hO₂, ?_⟩, hyO₂⟩
          exact (Set.prod_mono (hU'cl.trans hK₁_sub) Subset.rfl).trans hO₁₂
        · refine Set.iUnion_subset fun n ↦ ?_
          exact (Set.prod_mono subset_closure Subset.rfl).trans (hUV_sub n)
      let S : ℕ → Set (X × Y) := fun N ↦ ⋃ n ∈ Finset.range (N + 1), U n ×ˢ V n
      have hS_mono : Monotone S := by
        intro m n hmn
        refine Set.iUnion₂_mono' fun k hk ↦ ⟨k, ?_, Subset.rfl⟩
        exact Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.add_le_add_right hmn 1))
      have hS_union : ⋃ N, S N = W := by
        rw [hW_eq]
        refine Set.Subset.antisymm
          (Set.iUnion_subset fun N ↦ Set.iUnion₂_subset fun n _ ↦
            Set.subset_iUnion (fun n ↦ U n ×ˢ V n) n)
          (Set.iUnion_subset fun n ↦ Set.subset_iUnion_of_subset n ?_)
        exact Set.subset_biUnion_of_mem (u := fun k ↦ U k ×ˢ V k)
          (Finset.mem_range.mpr (Nat.lt_succ_self n))
      have hW_sup : (μ.prod ν) W = ⨆ N, (μ.prod ν) (S N) := by
        rw [← hS_union, hS_mono.measure_iUnion]
      rw [hW_sup] at hr
      obtain ⟨N, hN⟩ := lt_iSup_iff.mp hr
      let δ : ℝ≥0∞ := (μ.prod ν) (S N) - r
      have hδ_pos : 0 < δ := tsub_pos_of_lt hN
      have hδ_ne_top : δ ≠ ∞ :=
        ne_top_of_le_ne_top (measure_ne_top (μ.prod ν) (S N)) tsub_le_self
      let c : ℝ≥0∞ := ((N + 1 : ℕ) : ℝ≥0∞) * μ univ + 1
      have hc_ne_top : c ≠ ∞ := by
        exact ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ univ),
            ENNReal.one_ne_top⟩
      have h2c_ne_top : (2 : ℝ≥0∞) * c ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hc_ne_top
      let ε : ℝ≥0∞ := (δ / 2) / c
      have hε_ne : ε ≠ 0 :=
        (ENNReal.div_pos (ENNReal.half_pos hδ_pos.ne').ne' hc_ne_top).ne'
      have hL : ∀ n : ℕ, ∃ L : Set Y, L ⊆ V n ∧ IsCompact L ∧ ν (V n \ L) < ε := fun n ↦
        (hV_open n).measurableSet.exists_isCompact_sdiff_lt (measure_ne_top ν (V n)) hε_ne
      choose L hL_sub hL_comp hL_diff using hL
      let K : Set (X × Y) := ⋃ n ∈ Finset.range (N + 1), closure (U n) ×ˢ L n
      have hK_comp : IsCompact K :=
        Finset.isCompact_biUnion _ fun n _ ↦ (hU_cl_comp n).prod (hL_comp n)
      have hK_sub : K ⊆ W :=
        Set.iUnion₂_subset fun n _ ↦
          (Set.prod_mono Subset.rfl (hL_sub n)).trans (hUV_sub n)
      have hdiff_sub : S N \ K ⊆ ⋃ n ∈ Finset.range (N + 1), U n ×ˢ (V n \ L n) := by
        rintro p ⟨hpS, hpK⟩
        simp only [S, Set.mem_iUnion, Finset.mem_range, exists_prop] at hpS
        rcases hpS with ⟨n, hn, hp1, hp2⟩
        refine Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hp1, hp2, fun hpL ↦ hpK ?_⟩
        exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, subset_closure hp1, hpL⟩
      have hdiff_lt : (μ.prod ν) (S N \ K) < δ := by
        calc
          (μ.prod ν) (S N \ K)
              ≤ (μ.prod ν) (⋃ n ∈ Finset.range (N + 1), U n ×ˢ (V n \ L n)) :=
            measure_mono hdiff_sub
          _ ≤ ∑ n ∈ Finset.range (N + 1), (μ.prod ν) (U n ×ˢ (V n \ L n)) :=
            measure_biUnion_finset_le _ _
          _ = ∑ n ∈ Finset.range (N + 1), μ (U n) * ν (V n \ L n) := by
            refine Finset.sum_congr rfl fun n _ ↦ Measure.prod_prod _ _
          _ ≤ ∑ _ ∈ Finset.range (N + 1), μ univ * ε := by
            refine Finset.sum_le_sum fun n _ ↦ mul_le_mul' (measure_mono (Set.subset_univ _))
              (hL_diff n).le
          _ = ((N + 1 : ℕ) : ℝ≥0∞) * (μ univ * ε) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = (((N + 1 : ℕ) : ℝ≥0∞) * μ univ) * ε := (mul_assoc _ _ _).symm
          _ ≤ c * ε := mul_le_mul_of_nonneg_right le_self_add bot_le
          _ ≤ δ / 2 := ENNReal.mul_div_le
          _ < δ := ENNReal.half_lt_self hδ_pos.ne' hδ_ne_top
      have hsum_lt : r + δ < (μ.prod ν) K + δ := by
        calc
          r + δ = (μ.prod ν) (S N) := add_tsub_cancel_of_le hN.le
          _ ≤ (μ.prod ν) (K ∪ (S N \ K)) := measure_mono fun p hp ↦ by
            by_cases h : p ∈ K
            · exact Or.inl h
            · exact Or.inr ⟨hp, h⟩
          _ ≤ (μ.prod ν) K + (μ.prod ν) (S N \ K) := measure_union_le K (S N \ K)
          _ < (μ.prod ν) K + δ := ENNReal.add_lt_add_left (measure_ne_top _ _) hdiff_lt
      exact ⟨K, hK_sub, hK_comp, (ENNReal.add_lt_add_iff_right hδ_ne_top).mp hsum_lt⟩
  have hClosed : Measure.InnerRegularWRT (μ.prod ν) IsClosed IsOpen := fun W hW r hr ↦
    let ⟨K, hKW, hKc, hrK⟩ := hInner hW r hr
    ⟨K, hKW, hKc.isClosed, hrK⟩
  have hWeak : (μ.prod ν).WeaklyRegular := hClosed.weaklyRegular_of_finite (μ.prod ν)
  exact { toOuterRegular := hWeak.toOuterRegular, innerRegular := hInner }

private theorem regular_prod_of_isFiniteMeasure {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopologyEither X Y]
    (μ : Measure X) [μ.Regular] [IsFiniteMeasure μ]
    (ν : Measure Y) [ν.Regular] [IsFiniteMeasure ν] :
    (μ.prod ν).Regular := by
  rcases SecondCountableTopologyEither.out (α := X) (β := Y) with _ | _
  · exact regular_prod_of_secondCountable_of_isFiniteMeasure μ ν
  · have _ : (ν.prod μ).Regular := regular_prod_of_secondCountable_of_isFiniteMeasure ν μ
    have hmap :
        Measure.map (Homeomorph.prodComm (X := Y) (Y := X)) (ν.prod μ) = μ.prod ν :=
      Measure.prod_swap
    rw [← hmap]
    exact Measure.Regular.map (Homeomorph.prodComm (X := Y) (Y := X))

private theorem exists_monotone_isOpen_spanningSets {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.OuterRegular] [SigmaFinite μ] :
    ∃ U : ℕ → Set X, Monotone U ∧ (∀ n, IsOpen (U n)) ∧ (∀ n, μ (U n) < ∞) ∧
      (⋃ n, U n = Set.univ) := by
  have hO : ∀ n : ℕ, ∃ O : Set X,
      spanningSets μ n ⊆ O ∧ IsOpen O ∧ μ O < μ (spanningSets μ n) + 1 := fun n ↦
    (spanningSets μ n).exists_isOpen_lt_add (measure_spanningSets_lt_top μ n).ne one_ne_zero
  choose O hO_sub hO_open hO_lt using hO
  refine ⟨fun n ↦ ⋃ k ∈ Finset.range (n + 1), O k, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    exact Set.iUnion₂_mono' fun k hk ↦ ⟨k, Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.add_le_add_right hmn 1)), Subset.rfl⟩
  · exact fun n ↦ isOpen_biUnion fun k _ ↦ hO_open k
  · intro n
    refine lt_of_le_of_lt (measure_biUnion_finset_le _ _) (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_)
    exact lt_trans (hO_lt k)
      (ENNReal.add_lt_top.mpr ⟨measure_spanningSets_lt_top μ k, ENNReal.one_lt_top⟩)
  · refine Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ ?_
    have hx : x ∈ ⋃ n, spanningSets μ n := by rw [iUnion_spanningSets]; exact Set.mem_univ x
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hO_sub n hn⟩⟩

/-- Product of two regular $\sigma$-finite Borel measures on locally compact Hausdorff spaces
(with at least one factor second-countable) is regular. -/
theorem regular_prod {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopologyEither X Y]
    (μ : Measure X) [μ.Regular] [SigmaFinite μ]
    (ν : Measure Y) [ν.Regular] [SigmaFinite ν] :
    (μ.prod ν).Regular := by
  obtain ⟨U, hU_mono, hU_open, hU_fin, hU_univ⟩ := exists_monotone_isOpen_spanningSets μ
  obtain ⟨V, hV_mono, hV_open, hV_fin, hV_univ⟩ := exists_monotone_isOpen_spanningSets ν
  let S : ℕ → Set (X × Y) := fun n ↦ U n ×ˢ V n
  have hS_open : ∀ n, IsOpen (S n) := fun n ↦ (hU_open n).prod (hV_open n)
  have hS_mono : Monotone S := fun m n hmn ↦ Set.prod_mono (hU_mono hmn) (hV_mono hmn)
  have hS_univ : Set.univ ⊆ ⋃ n, S n := by
    rintro ⟨x, y⟩ _
    have hx : x ∈ ⋃ n, U n := by rw [hU_univ]; exact Set.mem_univ x
    have hy : y ∈ ⋃ n, V n := by rw [hV_univ]; exact Set.mem_univ y
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨max m k,
      hU_mono (le_max_left m k) hm, hV_mono (le_max_right m k) hk⟩
  have hReg_res : ∀ n, ((μ.prod ν).restrict (S n)).Regular := fun n ↦ by
    have h_eq : (μ.prod ν).restrict (S n) = (μ.restrict (U n)).prod (ν.restrict (V n)) :=
      (Measure.prod_restrict (U n) (V n)).symm
    rw [h_eq]
    have _ : IsFiniteMeasure (μ.restrict (U n)) := ⟨by simp [hU_fin n]⟩
    have _ : (μ.restrict (U n)).Regular :=
      Measure.Regular.restrict_of_measure_ne_top (hU_fin n).ne
    have _ : IsFiniteMeasure (ν.restrict (V n)) := ⟨by simp [hV_fin n]⟩
    have _ : (ν.restrict (V n)).Regular :=
      Measure.Regular.restrict_of_measure_ne_top (hV_fin n).ne
    exact regular_prod_of_isFiniteMeasure (μ.restrict (U n)) (ν.restrict (V n))
  have _ : (μ.prod ν).OuterRegular :=
    Measure.OuterRegular.of_restrict (fun n ↦ (hReg_res n).toOuterRegular) hS_open hS_univ
  have hFin : IsFiniteMeasureOnCompacts (μ.prod ν) := ⟨fun K hK ↦ by
    have hsub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) := fun p hp ↦
      ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    calc
      (μ.prod ν) K ≤ (μ.prod ν) ((Prod.fst '' K) ×ˢ (Prod.snd '' K)) := measure_mono hsub
      _ = μ (Prod.fst '' K) * ν (Prod.snd '' K) := Measure.prod_prod _ _
      _ < ∞ := ENNReal.mul_lt_top
        (hK.image continuous_fst).measure_lt_top
        (hK.image continuous_snd).measure_lt_top⟩
  refine { toIsFiniteMeasureOnCompacts := hFin, innerRegular := ?_ }
  intro W hW r hr
  have hW_union : ⋃ n, W ∩ S n = W := by
    rw [← Set.inter_iUnion]
    exact Set.inter_eq_left.mpr (Set.subset_univ W |>.trans hS_univ)
  have hW_sup : (μ.prod ν) W = ⨆ n, ((μ.prod ν).restrict (S n)) W := by
    conv_lhs => rw [← hW_union, (monotone_const.inter hS_mono).measure_iUnion]
    refine iSup_congr fun n ↦ ?_
    rw [Measure.restrict_apply hW.measurableSet]
  rw [hW_sup] at hr
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hr
  obtain ⟨K, hKW, hKc, hrK⟩ := (hReg_res n).innerRegular hW r hn
  exact ⟨K, hKW, hKc, hrK.trans_le (Measure.restrict_le_self K)⟩

scoped instance instIsHaarMeasureCount (D : Type*) [Group D]
    [TopologicalSpace D] [DiscreteTopology D] [MeasurableSpace D] [BorelSpace D] :
    (Measure.count : Measure D).IsHaarMeasure :=
  isHaarMeasure_count D

scoped instance instRegularCount (D : Type*) [Group D]
    [TopologicalSpace D] [DiscreteTopology D] [MeasurableSpace D] [BorelSpace D] :
    (Measure.count : Measure D).Regular :=
  regular_count D

scoped instance instRegularHaarProb (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] :
    (TauCeti.haarProb G).Regular :=
  regular_haarProb G

scoped instance instRegularProd {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopologyEither X Y]
    (μ : Measure X) [μ.Regular] [SigmaFinite μ]
    (ν : Measure Y) [ν.Regular] [SigmaFinite ν] :
    (μ.prod ν).Regular :=
  regular_prod μ ν

end HaarAndRegularity

/-! ### 2. Compact–Discrete Plancherel Duality -/

section CompactDiscretePlancherel

open scoped PontryaginDual

private theorem integral_haarProb_eq_ite {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (χ : PontryaginDual G) [Decidable (χ = 1)] :
    ∫ g : G, (χ g : ℂ) ∂TauCeti.haarProb G = if χ = 1 then 1 else 0 := by
  split_ifs with hχ
  · subst hχ; simp
  · have hne : ∃ g₀ : G, χ g₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hχ (PontryaginDual.ext hall)
    obtain ⟨g₀, hg₀⟩ := hne
    have hshift : ∫ g : G, (χ (g₀ * g) : ℂ) ∂TauCeti.haarProb G =
        ∫ g : G, (χ g : ℂ) ∂TauCeti.haarProb G :=
      integral_mul_left_eq_self (fun g : G ↦ (χ g : ℂ)) g₀
    have hmul : ∫ g : G, (χ (g₀ * g) : ℂ) ∂TauCeti.haarProb G =
        (χ g₀ : ℂ) * ∫ g : G, (χ g : ℂ) ∂TauCeti.haarProb G := by
      simp_rw [MulHomClass.map_mul χ g₀, Circle.coe_mul]
      exact integral_const_mul (χ g₀ : ℂ) _
    have hsub : ((χ g₀ : ℂ) - 1) * ∫ g : G, (χ g : ℂ) ∂TauCeti.haarProb G = 0 := by
      linear_combination hmul.symm.trans hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun hc ↦ hg₀ (Circle.ext hc))

private theorem integral_conj_mul_haarProb_eq_ite {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (χ ψ : PontryaginDual G) [Decidable (χ = ψ)] :
    ∫ g : G, star (χ g : ℂ) * (ψ g : ℂ) ∂TauCeti.haarProb G = if χ = ψ then 1 else 0 := by
  classical
  have heq : (fun g : G ↦ star (χ g : ℂ) * (ψ g : ℂ)) = fun g : G ↦ ((χ⁻¹ * ψ) g : ℂ) := by
    ext g
    rw [PontryaginDual.mul_apply, Circle.coe_mul, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj]
    rfl
  rw [heq, integral_haarProb_eq_ite]
  by_cases h : χ = ψ
  · subst h; simp
  · have h1 : χ⁻¹ * ψ ≠ 1 := fun hc ↦ h (inv_mul_eq_one.mp hc)
    simp [h, h1]

private lemma prod_fin_heq {d₁ d₂ : ℕ} (hd : d₁ = d₂) {a₁ b₁ : Fin d₁} {a₂ b₂ : Fin d₂}
    (ha : a₁.val = a₂.val) (hb : b₁.val = b₂.val) :
    HEq (a₁, b₁) (a₂, b₂) := by
  subst hd
  exact heq_of_eq (Prod.ext (Fin.ext ha) (Fin.ext hb))

private def peterWeylDualEquiv (G : Type*) [CommGroup G] [TopologicalSpace G] :
    (Σ χ : PontryaginDual G,
        Fin (TauCeti.irrepModelOfPontryaginDual χ).dim ×
          Fin (TauCeti.irrepModelOfPontryaginDual χ).dim) ≃ PontryaginDual G where
  toFun x := x.1⁻¹
  invFun χ :=
    ⟨χ⁻¹,
      ⟨0, by rw [TauCeti.irrepModelOfPontryaginDual_dim]; decide⟩,
      ⟨0, by rw [TauCeti.irrepModelOfPontryaginDual_dim]; decide⟩⟩
  left_inv x := by
    rcases x with ⟨χ, ⟨i, hi⟩, ⟨j, hj⟩⟩
    have hd : (TauCeti.irrepModelOfPontryaginDual χ).dim = 1 :=
      TauCeti.irrepModelOfPontryaginDual_dim χ
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    refine Sigma.ext (inv_inv χ) (prod_fin_heq ?_ ?_ ?_)
    · rw [inv_inv]
    · simp [hi0]
    · simp [hj0]
  right_inv χ := inv_inv χ

private theorem peterWeylCoeff_irrepModelOfPontryaginDual {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (f : C(G, ℂ)) (χ : PontryaginDual G) :
    TauCeti.peterWeylCoeff (TauCeti.irrepModelOfPontryaginDual (G := G))
        (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ f)
        ((peterWeylDualEquiv G).symm χ) =
      l1FourierTransform (TauCeti.haarProb G) f χ := by
  let F : Lp ℂ 2 (TauCeti.haarProb G) := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ f
  let x : Σ ψ : PontryaginDual G,
      Fin (TauCeti.irrepModelOfPontryaginDual ψ).dim ×
        Fin (TauCeti.irrepModelOfPontryaginDual ψ).dim :=
    (peterWeylDualEquiv G).symm χ
  have hx : x.1 = χ⁻¹ := rfl
  have hF_ae : (F : G → ℂ) =ᵐ[TauCeti.haarProb G] f :=
    ContinuousMap.coeFn_toAEEqFun (TauCeti.haarProb G) f
  have hfam_ae := TauCeti.coeFn_peterWeylFamily (TauCeti.irrepModelOfPontryaginDual (G := G)) x
  rw [TauCeti.peterWeylCoeff_eq_inner, L2.inner_def, l1FourierTransform_def]
  refine integral_congr_ae ?_
  filter_upwards [hF_ae, hfam_ae] with g hgF hgfam
  rw [hgfam, hgF, RCLike.inner_apply]
  congr 1
  have hsub :
      ((Real.sqrt (TauCeti.irrepModelOfPontryaginDual x.1).dim : ℂ) *
        ⟪(TauCeti.irrepModelOfPontryaginDual x.1).rep g
            ((TauCeti.irrepModelOfPontryaginDual x.1).basis x.2.1),
          (TauCeti.irrepModelOfPontryaginDual x.1).basis x.2.2⟫_ℂ) =
        (starRingEnd ℂ) ((x.1 g : Circle) : ℂ) := by
    have hd : (TauCeti.irrepModelOfPontryaginDual x.1).dim = 1 :=
      TauCeti.irrepModelOfPontryaginDual_dim x.1
    have hdim_sq : ((Real.sqrt (TauCeti.irrepModelOfPontryaginDual x.1).dim : ℂ)) = 1 := by
      rw [hd]; norm_num
    have hrep : (TauCeti.irrepModelOfPontryaginDual x.1).rep g
        ((TauCeti.irrepModelOfPontryaginDual x.1).basis x.2.1) =
        ((x.1 g : Circle) : ℂ) • ((TauCeti.irrepModelOfPontryaginDual x.1).basis x.2.1) :=
      TauCeti.irrepModelOfPontryaginDual_rep_apply x.1 g _
    have hij : x.2.2 = x.2.1 := Fin.ext rfl
    rw [hdim_sq, one_mul, hrep, hij, inner_smul_left, inner_self_eq_norm_sq_to_K,
      (TauCeti.irrepModelOfPontryaginDual x.1).basis.orthonormal.1 x.2.1]
    simp
  have hmul : (starRingEnd ℂ) ((starRingEnd ℂ) ((x.1 g : Circle) : ℂ)) =
      star ((χ g : Circle) : ℂ) := by
    rw [starRingEnd_self_apply, hx, PontryaginDual.inv_apply, Circle.coe_inv_eq_conj,
      RCLike.star_def]
  exact (congrArg (starRingEnd ℂ) hsub).trans hmul

private theorem parseval_compact_haarProb {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (f : C(G, ℂ)) :
    (Summable fun χ : PontryaginDual G ↦
        ‖l1FourierTransform (TauCeti.haarProb G) f χ‖ ^ 2) ∧
      (∑' χ : PontryaginDual G, ‖l1FourierTransform (TauCeti.haarProb G) f χ‖ ^ 2 =
        ∫ g : G, ‖f g‖ ^ 2 ∂TauCeti.haarProb G) := by
  let F : Lp ℂ 2 (TauCeti.haarProb G) := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ f
  have hskel := TauCeti.isIrrepSkeleton_irrepModelOfPontryaginDual (G := G)
  have hsum0 := TauCeti.summable_norm_sq_peterWeylCoeff hskel F
  have htsum0 := TauCeti.tsum_norm_sq_peterWeylCoeff hskel F
  have hsum : Summable fun χ : PontryaginDual G ↦
      ‖l1FourierTransform (TauCeti.haarProb G) f χ‖ ^ 2 := by
    have heq : (fun χ : PontryaginDual G ↦ ‖l1FourierTransform (TauCeti.haarProb G) f χ‖ ^ 2) =
        fun χ ↦ ‖TauCeti.peterWeylCoeff (TauCeti.irrepModelOfPontryaginDual (G := G)) F
          ((peterWeylDualEquiv G).symm χ)‖ ^ 2 := by
      ext χ; rw [peterWeylCoeff_irrepModelOfPontryaginDual]
    rw [heq]
    exact (peterWeylDualEquiv G).symm.summable_iff.mpr hsum0
  have hF_norm : ‖F‖ ^ 2 = ∫ g : G, ‖f g‖ ^ 2 ∂TauCeti.haarProb G := by
    have h1 : ‖F‖ ^ 2 = RCLike.re ⟪F, F⟫_ℂ := (inner_self_eq_norm_sq F).symm
    rw [h1, L2.inner_def]
    have hF_ae : (F : G → ℂ) =ᵐ[TauCeti.haarProb G] f :=
      ContinuousMap.coeFn_toAEEqFun (TauCeti.haarProb G) f
    have hcongr : (∫ g : G, ⟪(F : G → ℂ) g, (F : G → ℂ) g⟫_ℂ ∂TauCeti.haarProb G) =
        ∫ g : G, ((‖f g‖ ^ 2 : ℝ) : ℂ) ∂TauCeti.haarProb G := by
      refine integral_congr_ae ?_
      filter_upwards [hF_ae] with g hg
      rw [hg, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hcongr]
    have hint_sq : Integrable (fun g : G ↦ ‖f g‖ ^ 2) (TauCeti.haarProb G) :=
      (f.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change RCLike.re (∫ g : G, Complex.ofRealCLM (‖f g‖ ^ 2) ∂TauCeti.haarProb G) = _
    rw [Complex.ofRealCLM.integral_comp_comm hint_sq]
    simp
  have htsum : ∑' χ : PontryaginDual G, ‖l1FourierTransform (TauCeti.haarProb G) f χ‖ ^ 2 =
      ∫ g : G, ‖f g‖ ^ 2 ∂TauCeti.haarProb G := by
    rw [← hF_norm, ← htsum0, ← (peterWeylDualEquiv G).symm.tsum_eq]
    congr 1; ext χ; rw [peterWeylCoeff_irrepModelOfPontryaginDual]
  exact ⟨hsum, htsum⟩

/-- **Compact Plancherel theorem**: for any compact Hausdorff abelian group `G`, the Plancherel
dual measure of normalized Haar probability measure `TauCeti.haarProb G` is counting measure on
the discrete Pontryagin dual `PontryaginDual G`. -/
theorem dualMeasure_haarProb_eq_count (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] :
    dualMeasure (TauCeti.haarProb G) = (Measure.count : Measure (PontryaginDual G)) := by
  refine (dualMeasure_unique (TauCeti.haarProb G)
    (Measure.count : Measure (PontryaginDual G)) fun f ↦ ?_).symm
  obtain ⟨hsum, hpars⟩ := parseval_compact_haarProb f.toContinuousMap
  have hsum' : Summable fun γ : PontryaginDual G ↦
      ‖l1FourierTransform (TauCeti.haarProb G) f γ‖ ^ 2 := hsum
  have hmeas : StronglyMeasurable
      (fun γ : PontryaginDual G ↦ ‖l1FourierTransform (TauCeti.haarProb G) f γ‖ ^ 2) :=
    continuous_of_discreteTopology.measurable.stronglyMeasurable
  have hint : Integrable
      (fun γ : PontryaginDual G ↦ ‖l1FourierTransform (TauCeti.haarProb G) f γ‖ ^ 2)
      Measure.count := by
    refine ⟨hmeas.aestronglyMeasurable, hasFiniteIntegral_count_iff.mpr ?_⟩
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsum'
  have hlhs_nonneg : 0 ≤
      ∫ γ, ‖l1FourierTransform (TauCeti.haarProb G) f γ‖ ^ 2 ∂Measure.count :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hrhs_nonneg : 0 ≤
      ∑' γ : PontryaginDual G, ‖l1FourierTransform (TauCeti.haarProb G) f γ‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  have hlin :
      ENNReal.ofReal
          (∫ γ, ‖l1FourierTransform (TauCeti.haarProb G) f γ‖ ^ 2 ∂Measure.count) =
        ENNReal.ofReal
          (∑' γ : PontryaginDual G, ‖l1FourierTransform (TauCeti.haarProb G) f γ‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_count, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum']
  exact ((ENNReal.ofReal_eq_ofReal_iff hlhs_nonneg hrhs_nonneg).mp hlin).trans hpars

/-- **Discrete Plancherel theorem**: for any discrete abelian group `D`, the Plancherel dual
measure of counting measure `Measure.count` is normalized Haar probability measure
`TauCeti.haarProb (PontryaginDual D)`. -/
theorem dualMeasure_count_eq_haarProb (D : Type*) [CommGroup D] [TopologicalSpace D]
    [DiscreteTopology D] [MeasurableSpace D] [BorelSpace D]
    [MeasurableSpace (PontryaginDual D)] [BorelSpace (PontryaginDual D)] :
    dualMeasure (Measure.count : Measure D) = TauCeti.haarProb (PontryaginDual D) := by
  classical
  refine (dualMeasure_unique (Measure.count : Measure D)
    (TauCeti.haarProb (PontryaginDual D)) fun f ↦ ?_).symm
  have hfin : (tsupport (f : D → ℂ)).Finite := f.hasCompactSupport.finite_of_discrete
  let S : Finset D := hfin.toFinset
  have hf_zero : ∀ d ∉ S, f d = 0 := fun d hd ↦ by
    have hd' : d ∉ tsupport (f : D → ℂ) := by simpa [S] using hd
    exact image_eq_zero_of_notMem_tsupport hd'
  have hintOn : ∀ {E : Type} [NormedAddCommGroup E] (g : D → E),
      IntegrableOn g (S : Set D) Measure.count := fun g ↦ by
    induction S using Finset.induction with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.coe_insert, Set.insert_eq]
      exact (integrableOn_singleton (hx := by simp)).union ih
  have hf_sum : ∀ χ : PontryaginDual D,
      l1FourierTransform (Measure.count : Measure D) f χ =
        ∑ d ∈ S, f d * star (χ d : ℂ) := fun χ ↦ by
    have hint_int :
        (∫ d : D, f d * star (χ d : ℂ) ∂(Measure.count : Measure D)) =
          ∫ d in (S : Set D), f d * star (χ d : ℂ) ∂(Measure.count : Measure D) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (S : Set D))
        fun d hd ↦ by simp [hf_zero d (by simpa using hd)]).symm
    calc
      l1FourierTransform (Measure.count : Measure D) f χ
          = ∫ d : D, f d * star (χ d : ℂ) ∂(Measure.count : Measure D) :=
        l1FourierTransform_def _ _ _
      _ = ∫ d in (S : Set D), f d * star (χ d : ℂ) ∂(Measure.count : Measure D) := hint_int
      _ = ∑ d ∈ S, (Measure.count : Measure D).real {d} • (f d * star (χ d : ℂ)) :=
        setIntegral_finset S (hintOn (E := ℂ) _)
      _ = ∑ d ∈ S, f d * star (χ d : ℂ) :=
        Finset.sum_congr rfl fun d _ ↦ by simp [measureReal_def]
  have hnorm_sq : ∀ χ : PontryaginDual D,
      ((‖l1FourierTransform (Measure.count : Measure D) f χ‖ ^ 2 : ℝ) : ℂ) =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          (star (f d₁) * f d₂) *
            (star ((discreteEvalEquiv D d₂) χ : ℂ) * ((discreteEvalEquiv D d₁) χ : ℂ)) :=
    fun χ ↦ by
    conv_lhs =>
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        hf_sum χ, _root_.map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    have hmul_alg : ∀ a b c d : ℂ,
        (starRingEnd ℂ) (a * star b) * (c * star d) = (star a * c) * (star d * b) := by
      intro a b c d
      rw [_root_.map_mul, Complex.star_def, starRingEnd_self_apply]
      ring
    have hd1 : (χ d₁ : ℂ) = ((discreteEvalEquiv D d₁) χ : ℂ) := by
      simp [discreteEvalEquiv_apply]
    have hd2 : (χ d₂ : ℂ) = ((discreteEvalEquiv D d₂) χ : ℂ) := by
      simp [discreteEvalEquiv_apply]
    exact (hmul_alg (f d₁) (χ d₁ : ℂ) (f d₂) (χ d₂ : ℂ)).trans
      (congrArg₂ (fun x y ↦ (star (f d₁) * f d₂) * (star y * x)) hd1 hd2)
  have hint_orth : ∀ d₁ d₂ : D,
      ∫ χ : PontryaginDual D,
        star ((discreteEvalEquiv D d₂) χ : ℂ) * ((discreteEvalEquiv D d₁) χ : ℂ)
        ∂TauCeti.haarProb (PontryaginDual D) =
        if d₂ = d₁ then 1 else 0 := fun d₁ d₂ ↦ by
    rw [integral_conj_mul_haarProb_eq_ite]
    simp only [(discreteEvalEquiv D).injective.eq_iff]
  have hint_lhs :
      ((∫ χ : PontryaginDual D,
          ‖l1FourierTransform (Measure.count : Measure D) f χ‖ ^ 2
          ∂TauCeti.haarProb (PontryaginDual D) : ℝ) : ℂ) =
        ∑ d ∈ S, ((‖f d‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hnorm_sq]
    have hint_term : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
        Integrable (fun χ : PontryaginDual D ↦
          (star (f d₁) * f d₂) *
            (star ((discreteEvalEquiv D d₂) χ : ℂ) * ((discreteEvalEquiv D d₁) χ : ℂ)))
          (TauCeti.haarProb (PontryaginDual D)) := fun d₁ _ d₂ _ ↦
      Continuous.integrable_of_hasCompactSupport
        ((continuous_const.mul
          (((continuous_star.comp (continuous_subtypeVal.comp
            (map_continuous (discreteEvalEquiv D d₂)))).mul
            (continuous_subtypeVal.comp
              (map_continuous (discreteEvalEquiv D d₁)))))))
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun d₁ hd₁ ↦
      integrable_finsetSum _ fun d₂ hd₂ ↦ hint_term d₁ hd₁ d₂ hd₂]
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    rw [integral_finsetSum _ fun d₂ hd₂ ↦ hint_term d₁ hd₁ d₂ hd₂]
    have hsum2 : (∑ d₂ ∈ S, ∫ χ : PontryaginDual D,
        (star (f d₁) * f d₂) *
          (star ((discreteEvalEquiv D d₂) χ : ℂ) * ((discreteEvalEquiv D d₁) χ : ℂ))
        ∂TauCeti.haarProb (PontryaginDual D)) =
        ∑ d₂ ∈ S, (if d₂ = d₁ then (star (f d₁) * f d₂) else 0) := by
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      rw [integral_const_mul, hint_orth d₁ d₂]
      split_ifs <;> simp
    rw [hsum2, Finset.sum_ite_eq' S d₁]
    simp only [hd₁, ↓reduceIte, Complex.star_def]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hint_rhs :
      ((∫ d : D, ‖f d‖ ^ 2 ∂(Measure.count : Measure D) : ℝ) : ℂ) =
        ∑ d ∈ S, ((‖f d‖ ^ 2 : ℝ) : ℂ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (S : Set D))
        (fun d hd ↦ by simp [hf_zero d (by simpa using hd)]),
      setIntegral_finset S (hintOn (E := ℝ) _)]
    push_cast
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [measureReal_def]
  exact Complex.ofReal_injective (hint_lhs.trans hint_rhs.symm)

end CompactDiscretePlancherel

/-! ### 3. Product Plancherel Theorem and the
$\widehat{K} \times \mathbb{T} \leftrightarrow K \times \mathbb{Z}$ Equivalence -/

section ProductPlancherel

open scoped PontryaginDual

private theorem continuous_partial_l1FourierTransform {G₁ G₂ : Type*}
    [CommGroup G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
    [T2Space G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [TopologicalSpace G₂]
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure]
    (f : C_c(G₁ × G₂, ℂ)) :
    Continuous fun p : PontryaginDual G₁ × G₂ ↦
      ∫ x₁ : G₁, f (x₁, p.2) * star (p.1 x₁ : ℂ) ∂μ₁ := by
  let K₁ : Set G₁ := Prod.fst '' tsupport (f : G₁ × G₂ → ℂ)
  have hK₁_comp : IsCompact K₁ := f.hasCompactSupport.image continuous_fst
  have hK₁_meas : μ₁ K₁ < ⊤ := hK₁_comp.measure_lt_top
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := μ₁.real K₁ + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := ε / M
  have hδ_pos : 0 < δ := div_pos hε hM_pos
  have hpt : ∀ x₁ ∈ K₁, ∀ᶠ q : (PontryaginDual G₁ × G₂) × G₁ in 𝓝 (p₀, x₁),
      ‖f (q.2, q.1.2) * star (q.1.1 q.2 : ℂ) - f (q.2, p₀.2) * star (p₀.1 q.2 : ℂ)‖ < δ := by
    intro x₁ _
    have hcont : Continuous fun q : (PontryaginDual G₁ × G₂) × G₁ ↦
        ‖f (q.2, q.1.2) * star (q.1.1 q.2 : ℂ) - f (q.2, p₀.2) * star (p₀.1 q.2 : ℂ)‖ := by
      have hf1 : Continuous fun q : (PontryaginDual G₁ × G₂) × G₁ ↦ f (q.2, q.1.2) :=
        f.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
      have hf2 : Continuous fun q : (PontryaginDual G₁ × G₂) × G₁ ↦ f (q.2, p₀.2) :=
        f.continuous.comp (continuous_snd.prodMk continuous_const)
      have hc1 : Continuous fun q : (PontryaginDual G₁ × G₂) × G₁ ↦
          star ((q.1.1 q.2 : Circle) : ℂ) :=
        continuous_star.comp (continuous_subtypeVal.comp
          ((continuous_eval (F := G₁ →ₜ* Circle)).comp
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
      have hc2 : Continuous fun q : (PontryaginDual G₁ × G₂) × G₁ ↦
          star ((p₀.1 q.2 : Circle) : ℂ) :=
        continuous_star.comp (continuous_subtypeVal.comp
          ((map_continuous p₀.1).comp continuous_snd))
      exact ((hf1.mul hc1).sub (hf2.mul hc2)).norm
    have h0 : ‖f (x₁, p₀.2) * star (p₀.1 x₁ : ℂ) - f (x₁, p₀.2) * star (p₀.1 x₁ : ℂ)‖ < δ := by
      simpa using hδ_pos
    exact (hcont.tendsto (p₀, x₁)).eventually (gt_mem_nhds h0)
  have hnbhd := hK₁_comp.eventually_forall_of_forall_eventually
    (P := fun (p : PontryaginDual G₁ × G₂) (x₁ : G₁) ↦
      ‖f (x₁, p.2) * star (p.1 x₁ : ℂ) - f (x₁, p₀.2) * star (p₀.1 x₁ : ℂ)‖ < δ) hpt
  filter_upwards [hnbhd] with p hp
  rw [dist_eq_norm]
  have hint_sub : Integrable (fun x₁ : G₁ ↦
      f (x₁, p.2) * star (p.1 x₁ : ℂ) - f (x₁, p₀.2) * star (p₀.1 x₁ : ℂ)) μ₁ := by
    have hint_one : ∀ y : PontryaginDual G₁ × G₂,
        Integrable (fun x₁ : G₁ ↦ f (x₁, y.2) * star (y.1 x₁ : ℂ)) μ₁ := fun y ↦ by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (f.continuous.comp (continuous_id.prodMk continuous_const)).mul
          (continuous_star.comp (continuous_subtypeVal.comp (map_continuous y.1)))
      · refine HasCompactSupport.of_support_subset_isCompact hK₁_comp fun x₁ hx₁ ↦ ?_
        by_contra hx₁'
        have hx₁_zero : f (x₁, y.2) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          hx₁' ⟨(x₁, y.2), hmem, rfl⟩
        exact hx₁ (by simp [hx₁_zero])
    exact (hint_one p).sub (hint_one p₀)
  have hbound : ∀ x₁ : G₁,
      ‖f (x₁, p.2) * star (p.1 x₁ : ℂ) - f (x₁, p₀.2) * star (p₀.1 x₁ : ℂ)‖ ≤
        Set.indicator K₁ (fun _ ↦ δ) x₁ := fun x₁ ↦ by
    by_cases hx₁ : x₁ ∈ K₁
    · simpa [hx₁] using (hp x₁ hx₁).le
    · have hf1 : f (x₁, p.2) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx₁ ⟨(x₁, p.2), hmem, rfl⟩
      have hf2 : f (x₁, p₀.2) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx₁ ⟨(x₁, p₀.2), hmem, rfl⟩
      simp [hx₁, hf1, hf2]
  calc
    ‖(∫ x₁ : G₁, f (x₁, p.2) * star (p.1 x₁ : ℂ) ∂μ₁) -
        ∫ x₁ : G₁, f (x₁, p₀.2) * star (p₀.1 x₁ : ℂ) ∂μ₁‖
        = ‖∫ x₁ : G₁,
            (f (x₁, p.2) * star (p.1 x₁ : ℂ) - f (x₁, p₀.2) * star (p₀.1 x₁ : ℂ)) ∂μ₁‖ := by
          rw [← integral_sub]
          · exact Continuous.integrable_of_hasCompactSupport
              ((f.continuous.comp (continuous_id.prodMk continuous_const)).mul
                (continuous_star.comp (continuous_subtypeVal.comp (map_continuous p.1))))
              (HasCompactSupport.of_support_subset_isCompact hK₁_comp fun x₁ hx₁ ↦ by
                by_contra hx₁'
                have hz : f (x₁, p.2) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
                  hx₁' ⟨(x₁, p.2), hmem, rfl⟩
                exact hx₁ (by simp [hz]))
          · exact Continuous.integrable_of_hasCompactSupport
              ((f.continuous.comp (continuous_id.prodMk continuous_const)).mul
                (continuous_star.comp (continuous_subtypeVal.comp (map_continuous p₀.1))))
              (HasCompactSupport.of_support_subset_isCompact hK₁_comp fun x₁ hx₁ ↦ by
                by_contra hx₁'
                have hz : f (x₁, p₀.2) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
                  hx₁' ⟨(x₁, p₀.2), hmem, rfl⟩
                exact hx₁ (by simp [hz]))
    _ ≤ ∫ x₁ : G₁,
          ‖f (x₁, p.2) * star (p.1 x₁ : ℂ) - f (x₁, p₀.2) * star (p₀.1 x₁ : ℂ)‖ ∂μ₁ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x₁ : G₁, Set.indicator K₁ (fun _ ↦ δ) x₁ ∂μ₁ :=
        integral_mono hint_sub.norm ((integrable_indicator_iff hK₁_comp.measurableSet).mpr
          (integrableOn_const hK₁_meas.ne)) hbound
    _ = μ₁.real K₁ * δ := by
        rw [integral_indicator_const δ hK₁_comp.measurableSet, smul_eq_mul]
    _ < M * δ := by
        gcongr
        linarith
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- **Product Plancherel theorem**: for Hausdorff LCA groups `G₁, G₂` equipped with regular
$\sigma$-finite Haar measures `μ₁, μ₂` whose dual Plancherel measures are $\sigma$-finite,
`dualMeasure (μ₁.prod μ₂)` equals the pushforward of `(dualMeasure μ₁).prod (dualMeasure μ₂)`
along `(PontryaginDual.prodMulEquiv G₁ G₂).symm`. -/
theorem dualMeasure_prod {G₁ G₂ : Type*}
    [CommGroup G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
    [T2Space G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [MeasurableSpace (PontryaginDual G₁)] [BorelSpace (PontryaginDual G₁)]
    [CommGroup G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [LocallyCompactSpace G₂]
    [T2Space G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    [MeasurableSpace (PontryaginDual G₂)] [BorelSpace (PontryaginDual G₂)]
    [MeasurableSpace (PontryaginDual (G₁ × G₂))] [BorelSpace (PontryaginDual (G₁ × G₂))]
    [SecondCountableTopologyEither G₁ G₂]
    [SecondCountableTopologyEither (PontryaginDual G₁) (PontryaginDual G₂)]
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] [μ₁.Regular] [SigmaFinite μ₁]
    [SigmaFinite (dualMeasure μ₁)]
    (μ₂ : Measure G₂) [μ₂.IsHaarMeasure] [μ₂.Regular] [SigmaFinite μ₂]
    [SigmaFinite (dualMeasure μ₂)] :
    dualMeasure (μ₁.prod μ₂) =
      ((dualMeasure μ₁).prod (dualMeasure μ₂)).map (prodMulEquiv G₁ G₂).symm := by
  let e : PontryaginDual G₁ × PontryaginDual G₂ ≃ₜ* PontryaginDual (G₁ × G₂) :=
    (prodMulEquiv G₁ G₂).symm
  have _ : (((dualMeasure μ₁).prod (dualMeasure μ₂)).map e).IsHaarMeasure :=
    e.isHaarMeasure_map _
  have _ : (((dualMeasure μ₁).prod (dualMeasure μ₂)).map e).Regular :=
    Measure.Regular.map e.toHomeomorph
  refine (dualMeasure_unique (μ₁.prod μ₂) (((dualMeasure μ₁).prod (dualMeasure μ₂)).map e)
    fun f ↦ ?_).symm
  let F : PontryaginDual G₁ → G₂ → ℂ := fun γ₁ x₂ ↦
    ∫ x₁ : G₁, f (x₁, x₂) * star (γ₁ x₁ : ℂ) ∂μ₁
  have hF_cont : Continuous (uncurry F) := continuous_partial_l1FourierTransform μ₁ f
  have hF_cc : ∀ γ₁ : PontryaginDual G₁, HasCompactSupport (F γ₁) := fun γ₁ ↦ by
    refine HasCompactSupport.of_support_subset_isCompact
      (f.hasCompactSupport.image continuous_snd) fun x₂ hx₂ ↦ ?_
    by_contra hx₂'
    have hf0 : ∀ x₁ : G₁, f (x₁, x₂) = 0 := fun x₁ ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx₂' ⟨(x₁, x₂), hmem, rfl⟩
    exact hx₂ (by simp [F, hf0])
  let Fc : PontryaginDual G₁ → C_c(G₂, ℂ) := fun γ₁ ↦
    { toFun := F γ₁
      continuous_toFun := hF_cont.comp (continuous_const.prodMk continuous_id)
      hasCompactSupport' := hF_cc γ₁ }
  have hl1_eq : ∀ γ₁ : PontryaginDual G₁, ∀ γ₂ : PontryaginDual G₂,
      l1FourierTransform (μ₁.prod μ₂) f (e (γ₁, γ₂)) =
        l1FourierTransform μ₂ (Fc γ₁) γ₂ := fun γ₁ γ₂ ↦ by
    have hint_prod : Integrable (fun p : G₁ × G₂ ↦ f p * star (e (γ₁, γ₂) p : ℂ))
        (μ₁.prod μ₂) :=
      Continuous.integrable_of_hasCompactSupport
        (f.continuous.mul (continuous_star.comp (continuous_subtypeVal.comp
          (map_continuous (e (γ₁, γ₂))))))
        f.hasCompactSupport.mul_right
    have hcongr : ∀ x₂ : G₂,
        (∫ x₁ : G₁, f (x₁, x₂) * star ((e (γ₁, γ₂) (x₁, x₂) : Circle) : ℂ) ∂μ₁) =
          (∫ x₁ : G₁, f (x₁, x₂) * star (γ₁ x₁ : ℂ) ∂μ₁) * star (γ₂ x₂ : ℂ) := fun x₂ ↦ by
      have hpt : ∀ x₁ : G₁,
          f (x₁, x₂) * star ((e (γ₁, γ₂) (x₁, x₂) : Circle) : ℂ) =
            (f (x₁, x₂) * star (γ₁ x₁ : ℂ)) * star (γ₂ x₂ : ℂ) := fun x₁ ↦ by
        have hm : ((e (γ₁, γ₂) (x₁, x₂) : Circle) : ℂ) = (γ₁ x₁ : ℂ) * (γ₂ x₂ : ℂ) := by
          dsimp only [e]
          rw [prodMulEquiv_symm_apply, Circle.coe_mul]
        have hq := congrArg (fun z : ℂ ↦ f (x₁, x₂) * star z) hm
        simp only [star_mul'] at hq
        exact hq.trans (by ring)
      calc
        (∫ x₁ : G₁, f (x₁, x₂) * star ((e (γ₁, γ₂) (x₁, x₂) : Circle) : ℂ) ∂μ₁)
            = ∫ x₁ : G₁, (f (x₁, x₂) * star (γ₁ x₁ : ℂ)) * star (γ₂ x₂ : ℂ) ∂μ₁ :=
          integral_congr_ae (Eventually.of_forall hpt)
        _ = (∫ x₁ : G₁, f (x₁, x₂) * star (γ₁ x₁ : ℂ) ∂μ₁) * star (γ₂ x₂ : ℂ) :=
          integral_mul_const _ _
    calc
      l1FourierTransform (μ₁.prod μ₂) f (e (γ₁, γ₂))
          = ∫ p : G₁ × G₂, f p * star (e (γ₁, γ₂) p : ℂ) ∂(μ₁.prod μ₂) :=
        l1FourierTransform_def _ _ _
      _ = ∫ x₂ : G₂, ∫ x₁ : G₁,
            f (x₁, x₂) * star ((e (γ₁, γ₂) (x₁, x₂) : Circle) : ℂ) ∂μ₁ ∂μ₂ :=
        integral_prod_symm _ hint_prod
      _ = ∫ x₂ : G₂, Fc γ₁ x₂ * star (γ₂ x₂ : ℂ) ∂μ₂ :=
        integral_congr_ae (Eventually.of_forall hcongr)
      _ = l1FourierTransform μ₂ (Fc γ₁) γ₂ := (l1FourierTransform_def _ _ _).symm
  have hlin_chain :
      (∫⁻ γ : PontryaginDual (G₁ × G₂), ‖l1FourierTransform (μ₁.prod μ₂) f γ‖ₑ ^ (2 : ℝ)
          ∂(((dualMeasure μ₁).prod (dualMeasure μ₂)).map e)) =
        ∫⁻ p : G₁ × G₂, ‖f p‖ₑ ^ (2 : ℝ) ∂(μ₁.prod μ₂) := by
    have hcont_l1 : Continuous fun γ : PontryaginDual (G₁ × G₂) ↦
        l1FourierTransform (μ₁.prod μ₂) f γ :=
      continuous_l1FourierTransform (f.integrable (μ := μ₁.prod μ₂))
    rw [lintegral_map' (hcont_l1.eNorm.measurable.pow_const (2 : ℝ)).aemeasurable
      (map_continuous e).measurable.aemeasurable]
    have hmeas_lhs : Measurable fun q : PontryaginDual G₁ × PontryaginDual G₂ ↦
        ‖l1FourierTransform (μ₁.prod μ₂) f (e q)‖ₑ ^ (2 : ℝ) :=
      ((hcont_l1.comp (map_continuous e)).eNorm.measurable.pow_const (2 : ℝ))
    rw [lintegral_prod _ hmeas_lhs.aemeasurable]
    have hstep1 : ∀ γ₁ : PontryaginDual G₁,
        (∫⁻ γ₂ : PontryaginDual G₂,
            ‖l1FourierTransform (μ₁.prod μ₂) f (e (γ₁, γ₂))‖ₑ ^ (2 : ℝ) ∂dualMeasure μ₂) =
          ∫⁻ x₂ : G₂, ‖F γ₁ x₂‖ₑ ^ (2 : ℝ) ∂μ₂ := fun γ₁ ↦ by
      have heq :
          (∫⁻ γ₂ : PontryaginDual G₂,
              ‖l1FourierTransform (μ₁.prod μ₂) f (e (γ₁, γ₂))‖ₑ ^ (2 : ℝ) ∂dualMeasure μ₂) =
            ∫⁻ γ₂ : PontryaginDual G₂,
              ‖l1FourierTransform μ₂ (Fc γ₁) γ₂‖ₑ ^ (2 : ℝ) ∂dualMeasure μ₂ :=
        lintegral_congr fun γ₂ ↦ by rw [hl1_eq γ₁ γ₂]
      exact heq.trans (lintegral_enorm_sq_l1FourierTransform_eq μ₂ (Fc γ₁).integrable)
    simp_rw [hstep1]
    have _ : SecondCountableTopologyEither (PontryaginDual G₁) G₂ := by
      rcases SecondCountableTopologyEither.out (α := G₁) (β := G₂) with _ | _
      · exact ⟨Or.inl inferInstance⟩
      · exact ⟨Or.inr inferInstance⟩
    have hF_meas : Measurable fun p : PontryaginDual G₁ × G₂ ↦ ‖F p.1 p.2‖ₑ ^ (2 : ℝ) :=
      hF_cont.eNorm.measurable.pow_const (2 : ℝ)
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    have hstep2 : ∀ x₂ : G₂,
        (∫⁻ γ₁ : PontryaginDual G₁, ‖F γ₁ x₂‖ₑ ^ (2 : ℝ) ∂dualMeasure μ₁) =
          ∫⁻ x₁ : G₁, ‖f (x₁, x₂)‖ₑ ^ (2 : ℝ) ∂μ₁ := fun x₂ ↦ by
      let gx : C_c(G₁, ℂ) :=
        { toFun := fun x₁ ↦ f (x₁, x₂)
          continuous_toFun := f.continuous.comp (continuous_id.prodMk continuous_const)
          hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
            (f.hasCompactSupport.image continuous_fst) fun x₁ hx₁ ↦ by
              by_contra hx₁'
              exact hx₁ (image_eq_zero_of_notMem_tsupport fun hmem ↦ hx₁' ⟨(x₁, x₂), hmem, rfl⟩) }
      have hgx : ∀ γ₁ : PontryaginDual G₁, F γ₁ x₂ = l1FourierTransform μ₁ gx γ₁ := fun _ ↦ rfl
      have heq :
          (∫⁻ γ₁ : PontryaginDual G₁, ‖F γ₁ x₂‖ₑ ^ (2 : ℝ) ∂dualMeasure μ₁) =
            ∫⁻ γ₁ : PontryaginDual G₁,
              ‖l1FourierTransform μ₁ gx γ₁‖ₑ ^ (2 : ℝ) ∂dualMeasure μ₁ :=
        lintegral_congr fun γ₁ ↦ by rw [hgx γ₁]
      exact heq.trans (lintegral_enorm_sq_l1FourierTransform_eq μ₁ gx.integrable)
    simp_rw [hstep2]
    exact (lintegral_prod_symm (fun p : G₁ × G₂ ↦ ‖f p‖ₑ ^ (2 : ℝ))
      (f.continuous.eNorm.measurable.pow_const (2 : ℝ)).aemeasurable).symm
  have hrhs_mem : MemLp (f : G₁ × G₂ → ℂ) 2 (μ₁.prod μ₂) :=
    f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have hrhs_int : Integrable (fun p : G₁ × G₂ ↦ ‖f p‖ ^ 2) (μ₁.prod μ₂) :=
    (memLp_two_iff_integrable_sq_norm hrhs_mem.aestronglyMeasurable).mp hrhs_mem
  have hrhs_fin : (∫⁻ p : G₁ × G₂, ‖f p‖ₑ ^ (2 : ℝ) ∂(μ₁.prod μ₂)) < ⊤ := by
    rw [show (fun p : G₁ × G₂ ↦ ‖f p‖ₑ ^ (2 : ℝ)) = fun p ↦ ENNReal.ofReal (‖f p‖ ^ 2) by
        ext p; rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm],
      ← ofReal_integral_eq_lintegral_ofReal hrhs_int (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hlhs_fin :
      (∫⁻ γ : PontryaginDual (G₁ × G₂), ‖l1FourierTransform (μ₁.prod μ₂) f γ‖ₑ ^ (2 : ℝ)
          ∂(((dualMeasure μ₁).prod (dualMeasure μ₂)).map e)) < ⊤ :=
    hlin_chain.symm ▸ hrhs_fin
  have hlhs_int : Integrable
      (fun γ : PontryaginDual (G₁ × G₂) ↦ ‖l1FourierTransform (μ₁.prod μ₂) f γ‖ ^ 2)
      (((dualMeasure μ₁).prod (dualMeasure μ₂)).map e) := by
    have hcont : Continuous fun γ : PontryaginDual (G₁ × G₂) ↦
        ‖l1FourierTransform (μ₁.prod μ₂) f γ‖ ^ 2 :=
      (continuous_l1FourierTransform (f.integrable (μ := μ₁.prod μ₂))).norm.pow 2
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun γ ↦ ?_) hlhs_fin
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.rpow_two,
      ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  have hofReal :
      ENNReal.ofReal (∫ γ, ‖l1FourierTransform (μ₁.prod μ₂) f γ‖ ^ 2
          ∂(((dualMeasure μ₁).prod (dualMeasure μ₂)).map e)) =
        ENNReal.ofReal (∫ p, ‖f p‖ ^ 2 ∂(μ₁.prod μ₂)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hlhs_int (.of_forall fun _ ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hrhs_int (.of_forall fun _ ↦ sq_nonneg _)]
    refine (lintegral_congr_ae (.of_forall fun γ ↦ ?_)).trans (hlin_chain.trans
      (lintegral_congr_ae (.of_forall fun p ↦ ?_)))
    · rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    · change ‖f p‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f p‖ ^ 2)
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp hofReal

private noncomputable def lpEquivOfMeasurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) :
    Lp (α := α) ℂ 2 μ ≃ₗᵢ[ℂ] Lp (α := β) ℂ 2 ν :=
  let fwd := Lp.compMeasurePreservingₗᵢ ℂ (⇑e.symm) (he.symm e)
  { toLinearMap := fwd.toLinearMap
    invFun := Lp.compMeasurePreservingₗᵢ ℂ (⇑e) he
    norm_map' := fwd.norm_map
    left_inv := fun F ↦ Lp.ext <| by
      filter_upwards [Lp.coeFn_compMeasurePreserving (fwd F) he,
        he.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving F (he.symm e))]
        with x h1 h2
      simpa using h1.trans h2
    right_inv := fun G ↦ Lp.ext <| by
      filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ (⇑e) he G)
          (he.symm e),
        (he.symm e).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving G he)]
        with y h1 h2
      simpa [fwd] using h1.trans h2 }

private theorem coeFn_lpEquivOfMeasurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (F : Lp (α := α) ℂ 2 μ) :
    (⇑(lpEquivOfMeasurableEquiv e he F) : β → ℂ) =ᵐ[ν] fun b ↦ (F : α → ℂ) (e.symm b) :=
  (Lp.coeFn_compMeasurePreserving F (he.symm e)).trans
    ((he.symm e).quasiMeasurePreserving.ae_eq_comp (.of_forall fun _ ↦ rfl))

private noncomputable def zpowCircleEquiv : Multiplicative ℤ ≃ₜ* PontryaginDual Circle :=
  (discreteEvalEquiv (Multiplicative ℤ)).trans (congr TauCeti.circleEquivPontryaginDualInt.symm)

private theorem zpowCircleEquiv_apply (n : Multiplicative ℤ) (z : Circle) :
    zpowCircleEquiv n z = z ^ Multiplicative.toAdd n := by
  rw [zpowCircleEquiv, ContinuousMulEquiv.trans_apply, congr_apply,
    ContinuousMulEquiv.symm_symm, discreteEvalEquiv_apply,
    TauCeti.circleEquivPontryaginDualInt_apply_apply]

private noncomputable def prodCircleDualMeasurableEquiv (K : Type*) [CommGroup K]
    [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (PontryaginDual (PontryaginDual K × Circle))]
    [BorelSpace (PontryaginDual (PontryaginDual K × Circle))] :
    K × ℤ ≃ᵐ PontryaginDual (PontryaginDual K × Circle) :=
  let eInt : ℤ ≃ₜ Multiplicative ℤ :=
    { toEquiv := Multiplicative.ofAdd
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let e1 : K × ℤ ≃ₜ PontryaginDual (PontryaginDual K) × PontryaginDual Circle :=
    (evalEquiv K).toHomeomorph.prodCongr (eInt.trans zpowCircleEquiv.toHomeomorph)
  let e2 : PontryaginDual (PontryaginDual K) × PontryaginDual Circle ≃ₜ
      PontryaginDual (PontryaginDual K × Circle) :=
    (prodMulEquiv (PontryaginDual K) Circle).symm.toHomeomorph
  (e1.trans e2).toMeasurableEquiv

private theorem measurePreserving_prodCircleDualMeasurableEquiv (K : Type*) [CommGroup K]
    [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] [SigmaFinite μK] [SigmaFinite (dualMeasure μK)]
    [MeasurableSpace (PontryaginDual (PontryaginDual K × Circle))]
    [BorelSpace (PontryaginDual (PontryaginDual K × Circle))] :
    MeasurePreserving (prodCircleDualMeasurableEquiv K)
      (μK.prod (Measure.count : Measure ℤ))
      (dualMeasure ((dualMeasure μK).prod (TauCeti.haarProb Circle))) := by
  let _ : MeasurableSpace (PontryaginDual Circle) := borel _
  have _ : BorelSpace (PontryaginDual Circle) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (PontryaginDual K)) := borel _
  have _ : BorelSpace (PontryaginDual (PontryaginDual K)) := ⟨rfl⟩
  have _ : Countable (PontryaginDual Circle) :=
    Countable.of_equiv ℤ (Multiplicative.ofAdd.trans zpowCircleEquiv.toEquiv)
  have _ : SecondCountableTopology (PontryaginDual Circle) :=
    zpowCircleEquiv.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have _ : SigmaFinite (dualMeasure (TauCeti.haarProb Circle)) := by
    rw [dualMeasure_haarProb_eq_count Circle]
    infer_instance
  have hdualK : dualMeasure (dualMeasure μK) = μK.map (evalEquiv K) :=
    dualMeasure_dualMeasure μK
  have _ : SigmaFinite (dualMeasure (dualMeasure μK)) := by
    rw [hdualK]
    exact MeasurableEquiv.sigmaFinite_map (evalEquiv K).toHomeomorph.toMeasurableEquiv
  have hmp_K : MeasurePreserving (evalEquiv K) μK (dualMeasure (dualMeasure μK)) := by
    rw [hdualK]
    exact (map_continuous (evalEquiv K)).measurable.measurePreserving μK
  let eZ : ℤ ≃ₜ PontryaginDual Circle :=
    { toEquiv := Multiplicative.ofAdd.trans zpowCircleEquiv.toEquiv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have hmp_Z : MeasurePreserving eZ (Measure.count : Measure ℤ)
      (dualMeasure (TauCeti.haarProb Circle)) := by
    rw [dualMeasure_haarProb_eq_count Circle]
    refine ⟨eZ.continuous.measurable, ?_⟩
    ext s hs
    have himg : (⇑eZ ⁻¹' s) = (⇑eZ.symm) '' s := (eZ.toEquiv.image_symm_eq_preimage s).symm
    rw [Measure.map_apply eZ.continuous.measurable hs,
      Measure.count_apply (eZ.continuous.measurable hs), Measure.count_apply hs,
      himg, eZ.symm.injective.encard_image]
  have hmp_prod := hmp_K.prod hmp_Z
  have hdual_prod := dualMeasure_prod (dualMeasure μK) (TauCeti.haarProb Circle)
  have hmp_symm : MeasurePreserving (prodMulEquiv (PontryaginDual K) Circle).symm
      ((dualMeasure (dualMeasure μK)).prod (dualMeasure (TauCeti.haarProb Circle)))
      (dualMeasure ((dualMeasure μK).prod (TauCeti.haarProb Circle))) := by
    rw [hdual_prod]
    exact (map_continuous
      (prodMulEquiv (PontryaginDual K) Circle).symm).measurable.measurePreserving _
  exact hmp_symm.comp hmp_prod

/-- **Plancherel unitary equivalence** $L^2(\widehat{K} \times \mathbb{T}, d\mu_{\widehat{K}}\,
d\mu_{\mathbb{T}}) \simeq_{\mathbb{C}} L^2(K \times \mathbb{Z}, d\mu_K\,d\mathrm{count})$
identifying the Pontryagin dual of $\widehat{K} \times \mathbb{T}$ with $K \times \mathbb{Z}$. -/
def prodCirclePlancherelEquiv {K : Type*} [CommGroup K]
    [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] [SigmaFinite μK]
    [SigmaFinite (dualMeasure μK)] :
    Lp (α := PontryaginDual K × Circle) ℂ 2 ((dualMeasure μK).prod (TauCeti.haarProb Circle))
      ≃ₗᵢ[ℂ]
    Lp (α := K × ℤ) ℂ 2 (μK.prod (Measure.count : Measure ℤ)) :=
  let _ : MeasurableSpace (PontryaginDual (PontryaginDual K × Circle)) := borel _
  have _ : BorelSpace (PontryaginDual (PontryaginDual K × Circle)) := ⟨rfl⟩
  let e := prodCircleDualMeasurableEquiv K
  let he := measurePreserving_prodCircleDualMeasurableEquiv K μK
  (plancherelEquiv ((dualMeasure μK).prod (TauCeti.haarProb Circle))).trans
    (lpEquivOfMeasurableEquiv e.symm (he.symm e))

private lemma mul_star_mul (w a b : ℂ) : w * star (a * b) = w * star a * star b := by
  rw [star_mul', mul_assoc]

/-- **Explicit Fourier transform formula for `prodCirclePlancherelEquiv`**: for every
$f \in L^1 \cap L^2(\widehat{K} \times \mathbb{T})$, `prodCirclePlancherelEquiv μK (hf₂.toLp f)`
agrees $d\mu_K \times d\mathrm{count}$-almost everywhere with
$(k', n') \mapsto \int_{\widehat{K} \times \mathbb{T}} f(\xi, t)\,\overline{\xi(k')}\,
\overline{t^{n'}}\,d\mu_{\widehat{K}}(\xi)\,d\mu_{\mathbb{T}}(t)$. -/
theorem coeFn_prodCirclePlancherelEquiv_toLp {K : Type*} [CommGroup K]
    [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]
    (μK : Measure K) [μK.IsHaarMeasure] [μK.Regular] [SigmaFinite μK]
    [SigmaFinite (dualMeasure μK)]
    {f : PontryaginDual K × Circle → ℂ}
    (hf₁ : Integrable f ((dualMeasure μK).prod (TauCeti.haarProb Circle)))
    (hf₂ : MemLp f 2 ((dualMeasure μK).prod (TauCeti.haarProb Circle))) :
    (⇑(prodCirclePlancherelEquiv μK (hf₂.toLp f)) : K × ℤ → ℂ) =ᵐ[μK.prod Measure.count]
      fun p : K × ℤ ↦
        ∫ q : PontryaginDual K × Circle,
          f q * star (q.1 p.1 : ℂ) * star ((q.2 ^ p.2 : Circle) : ℂ)
          ∂((dualMeasure μK).prod (TauCeti.haarProb Circle)) := by
  let _ : MeasurableSpace (PontryaginDual (PontryaginDual K × Circle)) := borel _
  have _ : BorelSpace (PontryaginDual (PontryaginDual K × Circle)) := ⟨rfl⟩
  let ν : Measure (PontryaginDual K × Circle) :=
    (dualMeasure μK).prod (TauCeti.haarProb Circle)
  let e := prodCircleDualMeasurableEquiv K
  let he := measurePreserving_prodCircleDualMeasurableEquiv K μK
  have h1 := coeFn_lpEquivOfMeasurableEquiv e.symm (he.symm e) (plancherelEquiv ν (hf₂.toLp f))
  have h2 := he.quasiMeasurePreserving.ae_eq_comp
    (coeFn_plancherelEquiv_toLp_of_integrable ν hf₁ hf₂)
  filter_upwards [h1, h2] with p hp1 hp2
  dsimp only [prodCirclePlancherelEquiv, LinearIsometryEquiv.trans_apply]
  rw [hp1]
  have hev : ∀ q : PontryaginDual K × Circle,
      (e p q : ℂ) = (q.1 p.1 : ℂ) * ((q.2 ^ p.2 : Circle) : ℂ) := fun q ↦ by
    change (((prodMulEquiv (PontryaginDual K) Circle).symm
      (evalEquiv K p.1, zpowCircleEquiv (Multiplicative.ofAdd p.2)) q : Circle) : ℂ) = _
    rw [prodMulEquiv_symm_apply, Circle.coe_mul, evalEquiv_apply, zpowCircleEquiv_apply]
    rfl
  calc
    (⇑(plancherelEquiv ν (hf₂.toLp f)) (e.symm.symm p) : ℂ)
        = (⇑(plancherelEquiv ν (hf₂.toLp f)) (e p) : ℂ) := rfl
    _ = l1FourierTransform ν f (e p) := hp2
    _ = ∫ q : PontryaginDual K × Circle, f q * star ((e p q : Circle) : ℂ) ∂ν :=
      l1FourierTransform_def _ _ _
    _ = ∫ q : PontryaginDual K × Circle,
          f q * star (q.1 p.1 : ℂ) * star ((q.2 ^ p.2 : Circle) : ℂ) ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      exact (congrArg (fun z : ℂ ↦ f q * star z) (hev q)).trans
        (mul_star_mul (f q) (q.1 p.1 : ℂ) ((q.2 ^ p.2 : Circle) : ℂ))

end ProductPlancherel

end PontryaginDual
