/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.SubgroupExtension
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Regular
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Bochner.LocallyCompactGroup

/-!
# Følner Box Approximation and Bochner Integral Nonnegativity for Positive-Definite Functions

This module establishes Følner box approximations for normalized indicator autocorrelations on
locally compact abelian (LCA) groups and deduces integrability and Bochner integral nonnegativity
for continuous positive-definite functions from Bochner's representation theorem:

1. **Følner box approximation
   (`PaperLib.MeasureTheory.exists_isCompact_tendstoUniformlyOn_normIndicatorSelfConv_one`)**: for
   every compact subset `K` of an LCA group `G`, there is a sequence `(U_n)` of compact subsets of
   positive finite Haar measure whose normalized indicator autocorrelations converge to `1`
   uniformly on `K`.
2. **Integrability from the positive part and Bochner integral nonnegativity
   (`PaperLib.IsPositiveDefiniteSub.integrable_of_integrable_posPart`,
   `PaperLib.IsPositiveDefiniteSub.integral_real_nonneg_of_integrable`,
   `PaperLib.IsPositiveDefiniteSub.integral_nonneg_of_integrable`)**: on an LCA group with regular
   Haar measure, a continuous real-valued positive-definite function whose positive part is
   integrable is automatically integrable with nonnegative Bochner integral.

## Main declarations

* `PaperLib.MeasureTheory.exists_isCompact_tendstoUniformlyOn_normIndicatorSelfConv_one`.
* `PaperLib.IsPositiveDefiniteSub.integrable_of_integrable_posPart`,
  `PaperLib.IsPositiveDefiniteSub.integral_real_nonneg_of_integrable`,
  `PaperLib.IsPositiveDefiniteSub.integral_nonneg_of_integrable`.

## References

* Mita Dimpho Ramabulana, *On the Existence of an Extremal Function for the Delsarte Extremal
  Problem*, arXiv:2407.04410 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ComplexOrder ENNReal Pointwise Topology

/-! ### 1. Følner box approximation on LCA groups -/

namespace PaperLib.MeasureTheory

private lemma vadd_set_eq_preimage_sub {G : Type*} [AddCommGroup G] (g : G) (U : Set G) :
    g +ᵥ U = (fun y ↦ y - g) ⁻¹' U := by
  ext y; exact ⟨by rintro ⟨u, hu, rfl⟩; simpa using hu, fun hy ↦ ⟨y - g, hy, by simp⟩⟩

private lemma indicator_mul_neg_indicator_eq {G R : Type*} [AddCommGroup G] [MulZeroOneClass R]
    (U : Set G) (g y : G) :
    U.indicator (1 : G → R) y * (-U).indicator (1 : G → R) (g - y) =
      (U ∩ (g +ᵥ U)).indicator (1 : G → R) y := by
  by_cases hyU : y ∈ U <;> by_cases hyg : y - g ∈ U
  · have hneg : g - y ∈ -U := by simpa [Set.mem_neg] using hyg
    have hvadd : y ∈ g +ᵥ U := ⟨y - g, hyg, by simp⟩
    rw [Set.indicator_of_mem hyU, Set.indicator_of_mem hneg,
      Set.indicator_of_mem (Set.mem_inter hyU hvadd)]; simp
  · have hneg : g - y ∉ -U := by simpa [Set.mem_neg] using hyg
    have hvadd : y ∉ g +ᵥ U := by rintro ⟨u, hu, rfl⟩; exact hyg (by simpa using hu)
    rw [Set.indicator_of_mem hyU, Set.indicator_of_notMem hneg,
      Set.indicator_of_notMem fun h : y ∈ U ∩ (g +ᵥ U) ↦ hvadd h.2]; simp
  · simp [hyU]
  · simp [hyU]

private lemma exists_nat_div_succ_lt {M ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, M / (n + 1 : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
  have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hN' : M < ε * N := (div_lt_iff₀' hε).mp hN
  nlinarith

/-- **Følner box approximation on LCA groups.** On a locally compact Hausdorff abelian group `G`
with Haar measure `μ`, every compact subset `K ⊆ G` admits a sequence `(U_n)` of compact subsets
of positive finite measure whose normalized indicator autocorrelations converge to `1` uniformly
on `K`. -/
theorem exists_isCompact_tendstoUniformlyOn_normIndicatorSelfConv_one
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] {K : Set G} (hK : IsCompact K) :
    ∃ U : ℕ → Set G, (∀ n, IsCompact (U n) ∧ 0 < μ (U n) ∧ μ (U n) < ∞) ∧
      TendstoUniformlyOn (fun n ↦ normIndicatorSelfConv μ (U n)) 1 atTop K := by
  classical
  obtain ⟨W₀, hW₀_cpt, hW₀_nhds⟩ := exists_compact_mem_nhds (0 : G)
  let W : Set G := W₀ ∩ (-W₀)
  have hW_cpt : IsCompact W := hW₀_cpt.inter hW₀_cpt.neg
  have hW_nhds : W ∈ 𝓝 (0 : G) := Filter.inter_mem hW₀_nhds (neg_mem_nhds_zero G hW₀_nhds)
  have hW_pos : 0 < μ W :=
    (isOpen_interior.measure_pos μ ⟨0, mem_interior_iff_mem_nhds.mpr hW_nhds⟩).trans_le
      (measure_mono interior_subset)
  have hW_top : μ W < ∞ := hW_cpt.measure_lt_top
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨fun _ ↦ W, fun _ ↦ ⟨hW_cpt, hW_pos, hW_top⟩,
      Metric.tendstoUniformlyOn_iff.mpr fun _ _ ↦ Eventually.of_forall fun _ _ hx ↦ False.elim hx⟩
  · obtain ⟨t, ht_cover⟩ := (hK.union (hW_cpt.add hW_cpt)).elim_finite_subcover
      (fun x : G ↦ x +ᵥ interior W) (fun x ↦ isOpen_interior.vadd x)
      (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, ⟨0, mem_interior_iff_mem_nhds.mpr hW_nhds, add_zero z⟩⟩)
    let m : ℕ := t.card
    let e : Fin m ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    let x : Fin m → G := fun i ↦ (e i : G)
    have hx_cover : K ∪ (W + W) ⊆ ⋃ i : Fin m, (x i +ᵥ W) := by
      intro z hz
      obtain ⟨y, hy_t, hy_mem⟩ := Set.mem_iUnion₂.mp (ht_cover hz)
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨y, hy_t⟩, ?_⟩
      rw [show x (e.symm ⟨y, hy_t⟩) = y from congrArg Subtype.val (e.apply_symm_apply ⟨y, hy_t⟩)]
      exact Set.vadd_set_mono interior_subset hy_mem
    let B : ℕ → Finset G := fun k ↦
      (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).image
        fun a : Fin m → ℕ ↦ ∑ i : Fin m, (a i : ℤ) • x i
    let A : ℕ → Set G := fun k ↦ ⋃ b ∈ B k, (b +ᵥ W)
    have h0_mem_B (k : ℕ) : (0 : G) ∈ B k :=
      Finset.mem_image.mpr ⟨fun _ ↦ 0,
        Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.succ_pos k),
        Finset.sum_eq_zero fun i _ ↦ zero_smul ℤ (x i)⟩
    have hA_cpt (k : ℕ) : IsCompact (A k) := Finset.isCompact_biUnion _ fun b _ ↦ hW_cpt.vadd b
    have hA_meas (k : ℕ) : MeasurableSet (A k) := (hA_cpt k).measurableSet
    have hA_pos (k : ℕ) : 0 < μ (A k) :=
      hW_pos.trans_le (measure_mono ((zero_vadd (M := G) W).symm.trans_subset
        (Set.subset_biUnion_of_mem (s := (B k : Set G)) (u := fun b ↦ b +ᵥ W) (h0_mem_B k))))
    have hA_top (k : ℕ) : μ (A k) < ∞ := (hA_cpt k).measure_lt_top
    have hB_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : B k₁ ⊆ B k₂ := by
      intro b hb; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨a, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
        ((Finset.mem_range.mp (Fintype.mem_piFinset.mp ha i)).trans_le
          (Nat.add_le_add_right hk 1)), rfl⟩
    have hA_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : A k₁ ⊆ A k₂ :=
      Set.biUnion_mono (hB_mono hk) fun _ _ ↦ Subset.rfl
    have hshift_sub {g : G} (hg : g ∈ K) (k : ℕ) : g +ᵥ A k ⊆ A (k + 2) := by
      rintro _ ⟨z, hzA, rfl⟩
      obtain ⟨b, hbB, w, hwW, rfl⟩ := Set.mem_iUnion₂.mp hzA
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbB
      obtain ⟨i₀, w₁, hw₁W, hg_eq⟩ := Set.mem_iUnion.mp (hx_cover (Or.inl hg))
      obtain ⟨j₀, w₂, hw₂W, hw_eq⟩ :=
        Set.mem_iUnion.mp (hx_cover (Or.inr (Set.add_mem_add hwW hw₁W)))
      let a' : Fin m → ℕ := fun i ↦
        a i + (if i = i₀ then 1 else 0) + (if i = j₀ then 1 else 0)
      have ha'_mem : a' ∈ Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 2 + 1) := by
        refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_
        have hai : a i < k + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp ha i)
        have h1 : (if i = i₀ then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have h2 : (if i = j₀ then 1 else 0) ≤ 1 := by split_ifs <;> omega
        dsimp only [a']; omega
      have hb'_eq : (∑ i : Fin m, (a' i : ℤ) • x i) =
          (∑ i : Fin m, (a i : ℤ) • x i) + x i₀ + x j₀ := by
        have hterm (i : Fin m) : (a' i : ℤ) • x i =
            (a i : ℤ) • x i + (if i = i₀ then x i₀ else 0) + (if i = j₀ then x j₀ else 0) := by
          dsimp only [a']; push_cast; simp only [add_smul]; congr 1
          · congr 1
            split_ifs with h
            · subst h; exact one_smul ℤ _
            · exact zero_smul ℤ _
          · split_ifs with h
            · subst h; exact one_smul ℤ _
            · exact zero_smul ℤ _
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      refine Set.mem_iUnion₂.mpr ⟨∑ i : Fin m, (a' i : ℤ) • x i,
        Finset.mem_image.mpr ⟨a', ha'_mem, rfl⟩, w₂, hw₂W, ?_⟩
      have hg_eq' : g = x i₀ + w₁ := hg_eq.symm.trans (vadd_eq_add (x i₀) w₁)
      have hw_eq' : w + w₁ = x j₀ + w₂ := hw_eq.symm.trans (vadd_eq_add (x j₀) w₂)
      dsimp only; simp only [vadd_eq_add, hg_eq', hb'_eq]
      calc (∑ i : Fin m, (a i : ℤ) • x i) + x i₀ + x j₀ + w₂
          = (∑ i : Fin m, (a i : ℤ) • x i) + x i₀ + (x j₀ + w₂) := by abel
        _ = (∑ i : Fin m, (a i : ℤ) • x i) + x i₀ + (w + w₁) := by rw [hw_eq']
        _ = x i₀ + w₁ + ((∑ i : Fin m, (a i : ℤ) • x i) + w) := by abel
    let α : ℕ → ℝ := fun k ↦ (μ (A k)).toReal
    have hα_pos (k : ℕ) : 0 < α k := ENNReal.toReal_pos (hA_pos k).ne' (hA_top k).ne
    have hbound_k {g : G} (hg : g ∈ K) (k : ℕ) :
        1 - normIndicatorSelfConv μ (A k) g ≤ α (k + 2) / α k - 1 := by
      have hvadd_meas : MeasurableSet (g +ᵥ A k) := by
        rw [vadd_set_eq_preimage_sub]; exact (hA_meas k).preimage (measurable_sub_const g)
      have hvadd_measure : μ (g +ᵥ A k) = μ (A k) := by
        rw [vadd_set_eq_preimage_sub]
        exact (measurePreserving_sub_right μ g).measure_preimage (hA_meas k).nullMeasurableSet
      have hle_enn : μ (A k) + μ (A k) ≤ μ (A (k + 2)) + μ (A k ∩ (g +ᵥ A k)) := by
        calc μ (A k) + μ (A k) = μ (A k) + μ (g +ᵥ A k) := by rw [hvadd_measure]
          _ = μ (A k ∪ (g +ᵥ A k)) + μ (A k ∩ (g +ᵥ A k)) :=
              (measure_union_add_inter (s := A k) (t := g +ᵥ A k) hvadd_meas).symm
          _ ≤ μ (A (k + 2)) + μ (A k ∩ (g +ᵥ A k)) := by
              gcongr; exact Set.union_subset (hA_mono (Nat.le_add_right k 2)) (hshift_sub hg k)
      have hle_real : α k + α k ≤ α (k + 2) + (μ (A k ∩ (g +ᵥ A k))).toReal := by
        have h1 := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨(hA_top (k + 2)).ne,
            ((measure_mono Set.inter_subset_left).trans_lt (hA_top k)).ne⟩) hle_enn
        rwa [ENNReal.toReal_add (hA_top k).ne (hA_top k).ne,
          ENNReal.toReal_add (hA_top (k + 2)).ne
            ((measure_mono Set.inter_subset_left).trans_lt (hA_top k)).ne] at h1
      rw [normIndicatorSelfConv_eq_toReal_div μ (hA_meas k) g, sub_le_sub_iff,
        ← div_self (hα_pos k).ne', ← add_div, ← add_div, div_le_div_iff_of_pos_right (hα_pos k)]
      linarith
    have hα_upper (k : ℕ) : α k ≤ ((k + 1 : ℝ) ^ m) * (μ W).toReal := by
      have hcard : ((B k).card : ℝ) ≤ (k + 1) ^ m := by
        have hcard_nat : (B k).card ≤ (k + 1) ^ m :=
          Finset.card_image_le.trans_eq (by rw [Fintype.card_piFinset]; simp [m])
        exact_mod_cast hcard_nat
      have hmeas_le : μ (A k) ≤ (B k).card * μ W := by
        have hterm (b : G) : μ (b +ᵥ W) = μ W := by
          rw [vadd_set_eq_preimage_sub]
          exact (measurePreserving_sub_right μ b).measure_preimage
            hW_cpt.measurableSet.nullMeasurableSet
        refine (measure_biUnion_finset_le (B k) _).trans_eq ?_
        simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]
      have hreal : α k ≤ ((B k).card : ℝ) * (μ W).toReal := by
        have h1 := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hW_top.ne) hmeas_le
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
      exact hreal.trans (mul_le_mul_of_nonneg_right hcard ENNReal.toReal_nonneg)
    have hex_small (n : ℕ) : ∃ k : ℕ, α (k + 2) / α k - 1 < 1 / (n + 1 : ℝ) := by
      by_contra hall; push Not at hall
      let δ : ℝ := 1 / (n + 1 : ℝ)
      have hδ_pos : 0 < δ := by positivity
      have hstep_ge (k : ℕ) : (1 + δ) * α k ≤ α (k + 2) := by
        have hk := hall k; rwa [le_sub_iff_add_le, add_comm, le_div_iff₀ (hα_pos k)] at hk
      have hpow_ge (j : ℕ) : (1 + δ) ^ j * α 0 ≤ α (2 * j) := by
        induction j with
        | zero => simp
        | succ j ih =>
          calc (1 + δ) ^ (j + 1) * α 0 = (1 + δ) * ((1 + δ) ^ j * α 0) := by ring
            _ ≤ (1 + δ) * α (2 * j) := mul_le_mul_of_nonneg_left ih (by linarith)
            _ ≤ α (2 * j + 2) := hstep_ge (2 * j)
            _ = α (2 * (j + 1)) := by ring_nf
      have hmul_lim : Tendsto
          (fun j : ℕ ↦ ((j : ℝ) ^ m / (1 + δ) ^ j) * ((3 : ℝ) ^ m * (μ W).toReal))
          atTop (𝓝 0) := by
        simpa using (tendsto_pow_const_div_const_pow_of_one_lt m
          (r := 1 + δ) (by linarith)).mul_const ((3 : ℝ) ^ m * (μ W).toReal)
      obtain ⟨j, hj_gt1, hj_lt⟩ := ((tendsto_atTop.mp tendsto_natCast_atTop_atTop (1 : ℝ)).and
        ((Metric.tendsto_nhds.mp hmul_lim) (α 0) (hα_pos 0))).exists
      have hj_pos : (1 : ℝ) ≤ j := hj_gt1
      have h2j1 : (2 * (j : ℝ) + 1) ^ m ≤ (3 : ℝ) ^ m * (j : ℝ) ^ m := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) m
      have h1 : (1 + δ) ^ j * α 0 ≤ ((2 * (j : ℝ) + 1) ^ m) * (μ W).toReal := by
        have hu := hα_upper (2 * j); push_cast at hu; exact (hpow_ge j).trans hu
      have h3 : α 0 ≤ ((j : ℝ) ^ m / (1 + δ) ^ j) * ((3 : ℝ) ^ m * (μ W).toReal) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos (by linarith) j), mul_comm]
        exact (h1.trans (mul_le_mul_of_nonneg_right h2j1 ENNReal.toReal_nonneg)).trans_eq (by ring)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hj_lt
      exact (h3.trans_lt hj_lt).false
    choose k hk_small using hex_small
    refine ⟨fun n ↦ A (k n), fun n ↦ ⟨hA_cpt (k n), hA_pos (k n), hA_top (k n)⟩, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_div_succ_lt (M := 1) hε
    refine eventually_atTop.mpr ⟨N, fun n hn g hg ↦ ?_⟩
    dsimp only
    rw [Pi.one_apply, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (normIndicatorSelfConv_le_one μ (hA_meas (k n)) (hA_top (k n)) g))]
    exact (hbound_k hg (k n)).trans_lt ((hk_small n).trans (hN n hn))

end PaperLib.MeasureTheory

/-! ### 2. Integrability from the positive part and Bochner integral nonnegativity -/

namespace PaperLib.IsPositiveDefiniteSub

section IntegrablePosPart

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G]

private lemma hasCompactSupport_of_subset {X R : Type*} [TopologicalSpace X] [T2Space X] [Zero R]
    {K : Set X} (hK : IsCompact K) {f : X → R} (hf : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f :=
  hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx ↦ by by_contra hxK; exact hx (hf x hxK)) hK.isClosed)

private lemma exists_continuous_cutoff_of_isCompact_of_isOpen {U W : Set G} (hU : IsCompact U)
    (hW : IsOpen W) (hUW : U ⊆ W) :
    ∃ ψ : G → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ U, ψ x = 1) ∧ (∀ x ∉ W, ψ x = 0) := by
  obtain ⟨K', hK'_cpt, hUK'⟩ := exists_compact_superset hU
  let W' : Set G := W ∩ interior K'
  have hUW' : U ⊆ W' := Set.subset_inter hUW hUK'
  let ι : G → OnePoint G := (↑)
  have hι_open : Topology.IsOpenEmbedding ι := OnePoint.isOpenEmbedding_coe
  have hAB_disj : Disjoint ((ι '' W')ᶜ) (ι '' U) := by
    rw [Set.disjoint_left]; rintro _ hA ⟨x, hxU, rfl⟩; exact hA (Set.mem_image_of_mem ι (hUW' hxU))
  obtain ⟨ψ₀, hψ₀_A, hψ₀_B, hψ₀_Icc⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_compl_iff.mpr (hι_open.isOpenMap W' (hW.inter isOpen_interior)))
    (hU.image hι_open.continuous).isClosed hAB_disj
  let ψ : G → ℝ := fun x ↦ ψ₀ (ι x)
  exact ⟨ψ, ψ₀.continuous.comp hι_open.continuous,
    hasCompactSupport_of_subset hK'_cpt fun x hxK' ↦
      hψ₀_A fun ⟨y, hyW', hy_eq⟩ ↦ hxK' (interior_subset (hι_open.injective hy_eq ▸ hyW'.2)),
    fun x ↦ hψ₀_Icc (ι x), fun x hxU ↦ hψ₀_B (Set.mem_image_of_mem ι hxU),
    fun x hxW ↦ hψ₀_A fun ⟨y, hyW', hy_eq⟩ ↦ hxW (hι_open.injective hy_eq ▸ hyW'.1)⟩

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

omit [LocallyCompactSpace G] [μ.Regular] in
private lemma continuous_integral_cutoff_mul_character
    (χ : PontryaginDual (Multiplicative G)) {ψ : G → ℝ} (hψ_cont : Continuous ψ)
    {K' : Set G} (hK'_cpt : IsCompact K') (hψ_zero : ∀ x ∉ K', ψ x = 0) :
    Continuous fun g : G ↦
      ∫ y, (χ (Multiplicative.ofAdd g) : ℂ) * (ψ y : ℂ) * (ψ (y - g) : ℂ) ∂μ := by
  have hχ_cont : Continuous fun g : G ↦ (χ (Multiplicative.ofAdd g) : ℂ) :=
    continuous_subtypeVal.comp (χ.continuous.comp continuous_ofAdd)
  have hH_cont : Continuous fun p : G × G ↦
      (χ (Multiplicative.ofAdd p.1) : ℂ) * (ψ p.2 : ℂ) * (ψ (p.2 - p.1) : ℂ) :=
    ((hχ_cont.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp (hψ_cont.comp continuous_snd))).mul
      (Complex.continuous_ofReal.comp (hψ_cont.comp (continuous_snd.sub continuous_fst)))
  rw [continuous_iff_continuousAt]; intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro δ hδ
  let M' : ℝ := max (μ K').toReal 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let O : Set (G × G) := {p : G × G |
    dist ((χ (Multiplicative.ofAdd p.1) : ℂ) * (ψ p.2 : ℂ) * (ψ (p.2 - p.1) : ℂ))
      ((χ (Multiplicative.ofAdd g₀) : ℂ) * (ψ p.2 : ℂ) * (ψ (p.2 - g₀) : ℂ)) < δ / (2 * M')}
  have hO_sub : ({g₀} : Set G) ×ˢ K' ⊆ O := by
    rintro ⟨g, y⟩ ⟨hg : g = g₀, _⟩; change dist _ _ < _; rw [hg, dist_self]; positivity
  obtain ⟨U_g, _, hUg_open, _, hg₀_Ug, hK'_Vy, hrect⟩ :=
    generalized_tube_lemma isCompact_singleton hK'_cpt
      (isOpen_lt (hH_cont.dist (hH_cont.comp (continuous_const.prodMk continuous_snd)))
        continuous_const) hO_sub
  filter_upwards [hUg_open.mem_nhds (hg₀_Ug rfl)] with g hgUg
  have hint_g (g₁ : G) : Integrable
      (fun y ↦ (χ (Multiplicative.ofAdd g₁) : ℂ) * (ψ y : ℂ) * (ψ (y - g₁) : ℂ)) μ :=
    (hH_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_subset hK'_cpt fun y hyK' ↦ by simp [hψ_zero y hyK'])
  rw [dist_eq_norm, ← integral_sub (hint_g g) (hint_g g₀),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K')
      fun y hyK' ↦ by simp [hψ_zero y hyK']]
  have hbnd_y : ‖∫ y in K',
      ((χ (Multiplicative.ofAdd g) : ℂ) * (ψ y : ℂ) * (ψ (y - g) : ℂ) -
        (χ (Multiplicative.ofAdd g₀) : ℂ) * (ψ y : ℂ) * (ψ (y - g₀) : ℂ)) ∂μ‖ ≤
      (μ K').toReal * (δ / (2 * M')) :=
    (norm_integral_le_of_norm_le
      (integrableOn_const (C := δ / (2 * M')) hK'_cpt.measure_lt_top.ne)
      ((ae_restrict_mem hK'_cpt.measurableSet).mono fun y hyK' ↦
        (dist_eq_norm _ _).symm.trans_le
          (hrect (Set.mk_mem_prod hgUg (hK'_Vy hyK'))).le)).trans_eq
      (by rw [setIntegral_const, Measure.real_def, smul_eq_mul])
  calc ‖∫ y in K', _ ∂μ‖ ≤ (μ K').toReal * (δ / (2 * M')) := hbnd_y
    _ = ((μ K').toReal * (δ / M')) / 2 := by ring
    _ ≤ (M' * (δ / M')) / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hδ.le hM'_pos.le)) zero_le_two
    _ = δ / 2 := by rw [mul_div_cancel₀ _ hM'_pos.ne']
    _ < δ := half_lt_self hδ

private lemma integral_cutoff_mul_character_nonneg
    (χ : PontryaginDual (Multiplicative G)) {ψ : G → ℝ} (hψ_cont : Continuous ψ)
    {K' : Set G} (hK'_cpt : IsCompact K') (hψ_zero : ∀ x ∉ K', ψ x = 0) :
    0 ≤ (∫ g, ∫ y, (χ (Multiplicative.ofAdd g) : ℂ) * (ψ y : ℂ) * (ψ (y - g) : ℂ) ∂μ ∂μ).re := by
  have hK'K'_cpt : IsCompact (K' - K') := by rw [sub_eq_add_neg]; exact hK'_cpt.add hK'_cpt.neg
  let H : G → G → ℂ := fun g y ↦ (χ (Multiplicative.ofAdd g) : ℂ) * (ψ y : ℂ) * (ψ (y - g) : ℂ)
  have hH_cont : Continuous H.uncurry :=
    (((continuous_subtypeVal.comp (χ.continuous.comp continuous_ofAdd)).comp continuous_fst).mul
      (Complex.continuous_ofReal.comp (hψ_cont.comp continuous_snd))).mul
      (Complex.continuous_ofReal.comp (hψ_cont.comp (continuous_snd.sub continuous_fst)))
  have hH_supp : HasCompactSupport H.uncurry :=
    hasCompactSupport_of_subset (hK'K'_cpt.prod hK'_cpt) fun p hp_not ↦ by
      rw [Set.mem_prod, not_and_or] at hp_not
      rcases hp_not with hp1 | hp2
      · by_cases hyK' : p.2 ∈ K'
        · simp [H, Function.uncurry,
            hψ_zero _ fun h ↦ hp1 ⟨p.2, hyK', p.2 - p.1, h, sub_sub_self _ _⟩]
        · simp [H, Function.uncurry, hψ_zero _ hyK']
      · simp [H, Function.uncurry, hψ_zero _ hp2]
  rw [MeasureTheory.integral_integral_swap_of_hasCompactSupport hH_cont hH_supp]
  let I : ℂ := ∫ y, (χ (Multiplicative.ofAdd y) : ℂ) * (ψ y : ℂ) ∂μ
  have hinner_y (y : G) :
      ∫ g, H g y ∂μ = (χ (Multiplicative.ofAdd y) : ℂ) * (ψ y : ℂ) * conj I := by
    rw [← integral_add_left_eq_self (fun z ↦ H z y) y,
      ← integral_neg_eq_self (fun z ↦ H (y + z) y) μ]
    have hpt (z : G) : H (y + -z) y =
        (χ (Multiplicative.ofAdd y) : ℂ) * (ψ y : ℂ) *
          (conj (χ (Multiplicative.ofAdd z) : ℂ) * (ψ z : ℂ)) := by
      dsimp only [H]
      have hsub2 : y - (y + -z) = z := by abel
      rw [hsub2, ofAdd_add, ofAdd_neg, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
      ring
    simp_rw [hpt]; rw [integral_const_mul]; congr 1; dsimp only [I]
    rw [← integral_conj]; congr 1 with z
    rw [map_mul, Complex.conj_ofReal]
  simp_rw [hinner_y]
  rw [integral_mul_const, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private lemma integral_character_mul_normIndicatorSelfConv_nonneg
    (χ : PontryaginDual (Multiplicative G)) {U : Set G} (hU_cpt : IsCompact U) (hU_pos : 0 < μ U) :
    0 ≤ (∫ g, (χ (Multiplicative.ofAdd g) : ℂ) *
      (PaperLib.MeasureTheory.normIndicatorSelfConv μ U g : ℂ) ∂μ).re := by
  have hU_meas : MeasurableSet U := hU_cpt.measurableSet
  have hU_top : μ U < ∞ := hU_cpt.measure_lt_top
  obtain ⟨K', hK'_cpt, hUK'⟩ := exists_compact_superset hU_cpt
  have hK'K'_cpt : IsCompact (K' - K') := by rw [sub_eq_add_neg]; exact hK'_cpt.add hK'_cpt.neg
  have hex_W (n : ℕ) : ∃ W : Set G, U ⊆ W ∧ IsOpen W ∧
      μ W < μ U + ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
    U.exists_isOpen_lt_add hU_top.ne
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).ne'
  choose W₀ hUW₀ hW₀_open hW₀_lt using hex_W
  let W : ℕ → Set G := fun n ↦ W₀ n ∩ interior K'
  have hUW (n : ℕ) : U ⊆ W n := Set.subset_inter (hUW₀ n) hUK'
  have hW_open (n : ℕ) : IsOpen (W n) := (hW₀_open n).inter isOpen_interior
  have hWK' (n : ℕ) : W n ⊆ K' := Set.inter_subset_right.trans interior_subset
  have hW_diff (n : ℕ) : μ (W n \ U) < ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
    measure_sdiff_lt_of_lt_add hU_meas.nullMeasurableSet (hUW n) hU_top.ne
      ((measure_mono Set.inter_subset_left).trans_lt (hW₀_lt n))
  choose ψ hψ_cont _ hψ_Icc hψ_one hψ_zero using
    fun n ↦ exists_continuous_cutoff_of_isCompact_of_isOpen hU_cpt (hW_open n) (hUW n)
  let H : ℕ → G → G → ℂ := fun n g y ↦
    (χ (Multiplicative.ofAdd g) : ℂ) * (ψ n y : ℂ) * (ψ n (y - g) : ℂ)
  have hH_out (n : ℕ) {g : G} (hg : g ∉ K' - K') (y : G) : H n g y = 0 := by
    by_cases hyK' : y ∈ K'
    · simp [H, hψ_zero n _ fun h ↦ hg ⟨y, hyK', y - g, hWK' n h, sub_sub_self y g⟩]
    · simp [H, hψ_zero n _ fun h ↦ hyK' (hWK' n h)]
  have hU_out {g : G} (hg : g ∉ K' - K') (y : G) :
      U.indicator (1 : G → ℝ) y * (-U).indicator (1 : G → ℝ) (g - y) = 0 := by
    by_cases hyU : y ∈ U
    · simp [(by simpa [Set.mem_neg] using (fun h ↦ hg ⟨y, interior_subset (hUK' hyU), y - g,
        interior_subset (hUK' h), sub_sub_self y g⟩ : y - g ∉ U) : g - y ∉ -U)]
    · simp [hyU]
  have hI0_eq : ∫ g, (χ (Multiplicative.ofAdd g) : ℂ) *
      (PaperLib.MeasureTheory.normIndicatorSelfConv μ U g : ℂ) ∂μ =
      (((μ U).toReal)⁻¹ : ℂ) *
        ∫ g, (χ (Multiplicative.ofAdd g) : ℂ) *
          Complex.ofReal (∫ y, U.indicator (1 : G → ℝ) y *
            (-U).indicator (1 : G → ℝ) (g - y) ∂μ) ∂μ := by
    simp_rw [PaperLib.MeasureTheory.normIndicatorSelfConv_apply,
      PaperLib.MeasureTheory.addGroupConv_apply, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [← integral_const_mul]; congr 1 with g; ring
  have htendsto_n : Tendsto (fun n ↦ ∫ g, ∫ y, H n g y ∂μ ∂μ) atTop
      (𝓝 (∫ g, (χ (Multiplicative.ofAdd g) : ℂ) *
        Complex.ofReal (∫ y, U.indicator (1 : G → ℝ) y *
          (-U).indicator (1 : G → ℝ) (g - y) ∂μ) ∂μ)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := max ((μ (K' - K')).toReal * 2) 1
    obtain ⟨N, hN⟩ := PaperLib.MeasureTheory.exists_nat_div_succ_lt (M := M) hε
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdiff_y (g y : G) : ‖H n g y - (χ (Multiplicative.ofAdd g) : ℂ) *
        (Complex.ofReal (U.indicator (1 : G → ℝ) y) *
          Complex.ofReal ((-U).indicator (1 : G → ℝ) (g - y)))‖ ≤
        (W n \ U).indicator (1 : G → ℝ) y + (W n \ U).indicator (1 : G → ℝ) (y - g) := by
      have heq : H n g y - (χ (Multiplicative.ofAdd g) : ℂ) *
          (Complex.ofReal (U.indicator (1 : G → ℝ) y) *
            Complex.ofReal ((-U).indicator (1 : G → ℝ) (g - y))) =
          (χ (Multiplicative.ofAdd g) : ℂ) *
            Complex.ofReal ((ψ n y - U.indicator (1 : G → ℝ) y) * ψ n (y - g) +
              U.indicator (1 : G → ℝ) y * (ψ n (y - g) - (-U).indicator (1 : G → ℝ) (g - y))) := by
        dsimp only [H]; push_cast; ring
      rw [heq, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have ha_diff : |ψ n y - U.indicator (1 : G → ℝ) y| ≤ (W n \ U).indicator (1 : G → ℝ) y := by
        by_cases hyU : y ∈ U
        · simp [hyU, hψ_one n y hyU]
        · by_cases hyW : y ∈ W n
          · have h01 := hψ_Icc n y; simp [hyU, hyW, abs_of_nonneg h01.1, h01.2]
          · simp [hyU, hyW, hψ_zero n y hyW]
      have hb_diff : |ψ n (y - g) - (-U).indicator (1 : G → ℝ) (g - y)| ≤
          (W n \ U).indicator (1 : G → ℝ) (y - g) := by
        by_cases hyg : y - g ∈ U
        · simp [hyg, (by simpa [Set.mem_neg] using hyg : g - y ∈ -U), hψ_one n (y - g) hyg]
        · have hneg : g - y ∉ -U := by simpa [Set.mem_neg] using hyg
          by_cases hyW : y - g ∈ W n
          · have h01 := hψ_Icc n (y - g); simp [hyg, hneg, hyW, abs_of_nonneg h01.1, h01.2]
          · simp [hyg, hneg, hyW, hψ_zero n (y - g) hyW]
      calc |((ψ n y - U.indicator 1 y) * ψ n (y - g) +
              U.indicator 1 y * (ψ n (y - g) - (-U).indicator 1 (g - y)))|
          ≤ |ψ n y - U.indicator 1 y| * |ψ n (y - g)| +
              |U.indicator 1 y| * |ψ n (y - g) - (-U).indicator 1 (g - y)| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ (W n \ U).indicator 1 y * 1 + 1 * (W n \ U).indicator 1 (y - g) :=
            add_le_add (mul_le_mul ha_diff
                (abs_le.mpr ⟨by linarith [(hψ_Icc n (y - g)).1], (hψ_Icc n (y - g)).2⟩)
                (abs_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
              (mul_le_mul (by by_cases hy : y ∈ U <;> simp [hy]) hb_diff
                (abs_nonneg _) zero_le_one)
        _ = (W n \ U).indicator 1 y + (W n \ U).indicator 1 (y - g) := by ring
    have hW_diff_meas : MeasurableSet (W n \ U) := (hW_open n).measurableSet.diff hU_meas
    have hint_diff_y (g : G) :
        ‖(∫ y, H n g y ∂μ) - (χ (Multiplicative.ofAdd g) : ℂ) *
          Complex.ofReal (∫ y, U.indicator (1 : G → ℝ) y *
            (-U).indicator (1 : G → ℝ) (g - y) ∂μ)‖ ≤
        2 * (μ (W n \ U)).toReal := by
      have h1 : Integrable (fun y ↦ H n g y) μ :=
        ((continuous_const.mul (Complex.continuous_ofReal.comp (hψ_cont n))).mul
          (Complex.continuous_ofReal.comp ((hψ_cont n).comp
            (continuous_id.sub continuous_const)))).integrable_of_hasCompactSupport
          (hasCompactSupport_of_subset hK'_cpt fun y hyK' ↦ by
            change (χ (Multiplicative.ofAdd g) : ℂ) * (ψ n y : ℂ) * (ψ n (y - g) : ℂ) = 0
            rw [hψ_zero n y fun h ↦ hyK' (hWK' n h), Complex.ofReal_zero, mul_zero, zero_mul])
      have h2 : Integrable (fun y ↦ (χ (Multiplicative.ofAdd g) : ℂ) *
          (Complex.ofReal (U.indicator (1 : G → ℝ) y) *
            Complex.ofReal ((-U).indicator (1 : G → ℝ) (g - y)))) μ := by
        have hm : MeasurableSet (U ∩ (g +ᵥ U)) := by
          rw [PaperLib.MeasureTheory.vadd_set_eq_preimage_sub]
          exact hU_meas.inter (hU_meas.preimage (measurable_sub_const g))
        rw [show (fun y ↦ (χ (Multiplicative.ofAdd g) : ℂ) *
            (Complex.ofReal (U.indicator (1 : G → ℝ) y) *
              Complex.ofReal ((-U).indicator (1 : G → ℝ) (g - y)))) =
            (U ∩ (g +ᵥ U)).indicator fun _ ↦ (χ (Multiplicative.ofAdd g) : ℂ) by
          ext y; simp_rw [← Complex.ofReal_mul,
            PaperLib.MeasureTheory.indicator_mul_neg_indicator_eq]
          by_cases hy : y ∈ U ∩ (g +ᵥ U) <;> simp [hy]]
        exact (integrableOn_const
          ((measure_mono Set.inter_subset_left).trans_lt hU_top).ne).integrable_indicator hm
      rw [show (χ (Multiplicative.ofAdd g) : ℂ) *
          Complex.ofReal (∫ y, U.indicator (1 : G → ℝ) y * (-U).indicator (1 : G → ℝ) (g - y) ∂μ) =
          ∫ y, (χ (Multiplicative.ofAdd g) : ℂ) *
            (Complex.ofReal (U.indicator (1 : G → ℝ) y) *
              Complex.ofReal ((-U).indicator (1 : G → ℝ) (g - y))) ∂μ by
        rw [← integral_complex_ofReal, integral_const_mul]; simp_rw [Complex.ofReal_mul],
        ← integral_sub h1 h2]
      have hdom1 : Integrable ((W n \ U).indicator (1 : G → ℝ)) μ :=
        (integrableOn_const (C := (1 : ℝ))
          ((hW_diff n).trans ENNReal.ofReal_lt_top).ne).integrable_indicator hW_diff_meas
      have hdom2 : Integrable (fun y ↦ (W n \ U).indicator (1 : G → ℝ) (y - g)) μ := by
        simpa [sub_eq_add_neg] using hdom1.comp_add_right (-g)
      refine (norm_integral_le_of_norm_le (hdom1.add hdom2) (ae_of_all _ (hdiff_y g))).trans_eq ?_
      simp only [Pi.add_apply]; rw [integral_add hdom1 hdom2, integral_sub_right_eq_self _ g]
      change ∫ x, (W n \ U).indicator (fun _ ↦ (1 : ℝ)) x ∂μ +
        ∫ x, (W n \ U).indicator (fun _ ↦ (1 : ℝ)) x ∂μ = 2 * (μ (W n \ U)).toReal
      rw [integral_indicator_const (1 : ℝ) hW_diff_meas, smul_eq_mul, mul_one, Measure.real_def]
      ring
    have hdiff_int1 : Integrable (fun g ↦ ∫ y, H n g y ∂μ) μ :=
      (continuous_integral_cutoff_mul_character χ (hψ_cont n) hK'_cpt fun x hx ↦
        hψ_zero n x fun h ↦ hx (hWK' n h)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_subset hK'K'_cpt fun g hg_not ↦ by
          change (∫ y, H n g y ∂μ) = 0
          simp_rw [hH_out n hg_not]; exact integral_zero G ℂ)
    have hdiff_int2 : Integrable (fun g ↦ (χ (Multiplicative.ofAdd g) : ℂ) *
        Complex.ofReal (∫ y, U.indicator (1 : G → ℝ) y *
          (-U).indicator (1 : G → ℝ) (g - y) ∂μ)) μ := by
      rw [show (fun g ↦ (χ (Multiplicative.ofAdd g) : ℂ) *
          Complex.ofReal (∫ y, U.indicator (1 : G → ℝ) y *
            (-U).indicator (1 : G → ℝ) (g - y) ∂μ)) =
          fun g ↦ (χ (Multiplicative.ofAdd g) : ℂ) *
            (((μ U).toReal : ℂ) * (PaperLib.MeasureTheory.normIndicatorSelfConv μ U g : ℂ)) by
        ext g; congr 1; rw [← Complex.ofReal_mul]; refine congrArg Complex.ofReal ?_
        rw [PaperLib.MeasureTheory.normIndicatorSelfConv_apply,
          PaperLib.MeasureTheory.addGroupConv_apply,
          ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_pos hU_pos.ne' hU_top.ne).ne', one_mul]]
      refine ((continuous_subtypeVal.comp (χ.continuous.comp continuous_ofAdd)).mul
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (PaperLib.MeasureTheory.continuous_normIndicatorSelfConv μ hU_meas
            hU_top)))).integrable_of_hasCompactSupport
        (hasCompactSupport_of_subset hK'K'_cpt fun g hg_not ↦ ?_)
      have hint0 : ∫ y, U.indicator (1 : G → ℝ) y * (-U).indicator (1 : G → ℝ) (g - y) ∂μ = 0 := by
        simp_rw [hU_out hg_not]; simp
      change (χ (Multiplicative.ofAdd g) : ℂ) *
        (((μ U).toReal : ℂ) * (PaperLib.MeasureTheory.normIndicatorSelfConv μ U g : ℂ)) = 0
      rw [PaperLib.MeasureTheory.normIndicatorSelfConv_apply,
        PaperLib.MeasureTheory.addGroupConv_apply, hint0, mul_zero,
        Complex.ofReal_zero, mul_zero, mul_zero]
    have hset_eq : (∫ g, ((∫ y, H n g y ∂μ) - (χ (Multiplicative.ofAdd g) : ℂ) *
        Complex.ofReal (∫ y, U.indicator (1 : G → ℝ) y *
          (-U).indicator (1 : G → ℝ) (g - y) ∂μ)) ∂μ) =
        ∫ g in K' - K', ((∫ y, H n g y ∂μ) - (χ (Multiplicative.ofAdd g) : ℂ) *
          Complex.ofReal (∫ y, U.indicator (1 : G → ℝ) y *
            (-U).indicator (1 : G → ℝ) (g - y) ∂μ)) ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ by
        simp_rw [hH_out n hg, hU_out hg]; simp).symm
    rw [dist_eq_norm, ← integral_sub hdiff_int1 hdiff_int2, hset_eq]
    have hbound_tot : ‖∫ g in K' - K', ((∫ y, H n g y ∂μ) - (χ (Multiplicative.ofAdd g) : ℂ) *
        Complex.ofReal (∫ y, U.indicator (1 : G → ℝ) y *
          (-U).indicator (1 : G → ℝ) (g - y) ∂μ)) ∂μ‖ ≤
        (μ (K' - K')).toReal * (2 * (μ (W n \ U)).toReal) :=
      (norm_integral_le_of_norm_le (integrableOn_const hK'K'_cpt.measure_lt_top.ne)
        (ae_of_all _ hint_diff_y)).trans_eq
        (by rw [setIntegral_const, Measure.real_def, smul_eq_mul])
    have hW_real : (μ (W n \ U)).toReal ≤ 1 / (n + 1 : ℝ) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hW_diff n).le
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    calc ‖∫ g in K' - K', _ ∂μ‖ ≤ (μ (K' - K')).toReal * (2 * (μ (W n \ U)).toReal) := hbound_tot
      _ ≤ (μ (K' - K')).toReal * (2 * (1 / (n + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_real zero_le_two)
          ENNReal.toReal_nonneg
      _ = ((μ (K' - K')).toReal * 2) / (n + 1 : ℝ) := by ring
      _ ≤ M / (n + 1 : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ < ε := hN n hn
  rw [hI0_eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp htendsto_n) fun n ↦
      integral_cutoff_mul_character_nonneg χ (hψ_cont n) hK'_cpt
        fun x hx ↦ hψ_zero n x fun h ↦ hx (hWK' n h))

private lemma integral_mul_normIndicatorSelfConv_nonneg
    {f : G → ℝ} (hf_pd : TauCeti.IsPositiveDefiniteSub fun g ↦ (f g : ℂ))
    (hf_cont : Continuous f) {U : Set G} (hU_cpt : IsCompact U) (hU_pos : 0 < μ U) :
    0 ≤ ∫ g, f g * PaperLib.MeasureTheory.normIndicatorSelfConv μ U g ∂μ := by
  classical
  let _ : MeasurableSpace (PontryaginDual (Multiplicative G)) := borel _
  have : BorelSpace (PontryaginDual (Multiplicative G)) := ⟨rfl⟩
  have hU_meas : MeasurableSet U := hU_cpt.measurableSet
  have hU_top : μ U < ∞ := hU_cpt.measure_lt_top
  let φ : G → ℝ := PaperLib.MeasureTheory.normIndicatorSelfConv μ U
  let K₀ : Set G := closure (U - U)
  have hK₀_cpt : IsCompact K₀ := by
    rw [show K₀ = closure (U + -U) by simp [K₀, sub_eq_add_neg]]
    exact (hU_cpt.add hU_cpt.neg).closure
  obtain ⟨ν, hν_reg, hν_eq⟩ := hf_pd.exists_pontryaginMeasureTransform_eq_of_continuousAt
    (Complex.continuous_ofReal.comp hf_cont).continuousAt
  have hφ_out : ∀ g ∉ K₀, φ g = 0 := fun g hg ↦ by_contra fun hne ↦
    hg (PaperLib.MeasureTheory.tsupport_normIndicatorSelfConv_subset μ U (subset_tsupport φ hne))
  have hfg (g : G) : (f g : ℂ) = ∫ χ, (χ (Multiplicative.ofAdd g) : ℂ) ∂ν.toMeasure := by
    have h := congrFun hν_eq g; rwa [FiniteMeasure.pontryaginMeasureTransform_apply, eq_comm] at h
  have hreal_eq : ((∫ g, (f g : ℂ) * (φ g : ℂ) ∂μ).re) = ∫ g, f g * φ g ∂μ := by
    have h1 : (fun g ↦ (f g : ℂ) * (φ g : ℂ)) = fun g ↦ ((f g * φ g : ℝ) : ℂ) := by ext g; simp
    rw [h1, integral_complex_ofReal, Complex.ofReal_re]
  have hset_eq : (∫ g, (f g : ℂ) * (φ g : ℂ) ∂μ) = ∫ g in K₀, (f g : ℂ) * (φ g : ℂ) ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ by simp [hφ_out g hg]).symm
  rw [← hreal_eq, hset_eq]
  simp_rw [hfg]
  have : IsFiniteMeasure (μ.restrict K₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK₀_cpt.measure_lt_top⟩
  let F : G × PontryaginDual (Multiplicative G) → ℂ :=
    fun p ↦ (p.2 (Multiplicative.ofAdd p.1) : ℂ) * (φ p.1 : ℂ)
  have hF_cont : Continuous F :=
    (continuous_subtypeVal.comp ((continuous_eval (F := Multiplicative G →ₜ* Circle)).comp
      (continuous_snd.prodMk (continuous_ofAdd.comp continuous_fst)))).mul
      (Complex.continuous_ofReal.comp
        ((PaperLib.MeasureTheory.continuous_normIndicatorSelfConv μ hU_meas hU_top).comp
          continuous_fst))
  have hC₀_ex (m : ℕ) : ∃ K : Set (PontryaginDual (Multiplicative G)),
      IsCompact K ∧ ν.toMeasure univ < ν.toMeasure K + ENNReal.ofReal (1 / (m + 1 : ℝ)) := by
    obtain ⟨K, _, hK_cpt, hK_lt⟩ := hν_reg.innerRegular.exists_subset_lt_add
      isCompact_empty MeasurableSet.univ (measure_ne_top ν.toMeasure univ)
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))).ne'
    exact ⟨K, hK_cpt, hK_lt⟩
  choose C₀ hC₀_cpt hC₀_lt using hC₀_ex
  let C : ℕ → Set (PontryaginDual (Multiplicative G)) := fun m ↦ ⋃ j ≤ m, C₀ j
  have hC_cpt (m : ℕ) : IsCompact (C m) :=
    (Set.finite_le_nat m).isCompact_biUnion fun j _ ↦ hC₀_cpt j
  have hC_mono : Monotone C := fun _ _ hab ↦
    Set.iUnion_mono fun _ ↦ Set.iUnion_mono' fun hj ↦ ⟨le_trans hj hab, Subset.rfl⟩
  have hC_null : ν.toMeasure (univ \ ⋃ m, C m) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
    rw [zero_add]
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (ε : ℝ))
    have hm_lt : 1 / (m + 1 : ℝ) < (ε : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (m : ℝ) * (ε : ℝ) := (div_lt_iff₀ (NNReal.coe_pos.mpr hε.gt)).mp hm
      nlinarith [NNReal.coe_pos.mpr hε.gt]
    have hsub_compl : univ \ ⋃ k, C k ⊆ (C m)ᶜ := by
      intro χ hχ hχm
      exact hχ.2 (Set.mem_iUnion.mpr ⟨m, hχm⟩)
    have hC₀_sub : C₀ m ⊆ C m :=
      Set.subset_iUnion₂_of_subset m le_rfl Subset.rfl
    have hlt_m : ν.toMeasure univ < ν.toMeasure (C m) + ENNReal.ofReal (1 / (m + 1 : ℝ)) :=
      (hC₀_lt m).trans_le (add_le_add (measure_mono hC₀_sub) le_rfl)
    rw [← measure_add_measure_compl (hC_cpt m).measurableSet] at hlt_m
    have hcompl_le : ν.toMeasure (C m)ᶜ ≤ ENNReal.ofReal (1 / (m + 1 : ℝ)) :=
      le_of_lt ((ENNReal.add_lt_add_iff_left (measure_ne_top ν.toMeasure (C m))).mp hlt_m)
    exact (measure_mono hsub_compl).trans
      (hcompl_le.trans ((ENNReal.ofReal_le_ofReal hm_lt.le).trans_eq ENNReal.ofReal_coe_nnreal))
  have happrox (m : ℕ) : ∃ Fm : G × PontryaginDual (Multiplicative G) → ℂ,
      StronglyMeasurable Fm ∧ ∀ p ∈ K₀ ×ˢ C m, dist (F p) (Fm p) < 1 / (m + 1 : ℝ) := by
    let δ : ℝ := 1 / (m + 1 : ℝ)
    have hδ : 0 < δ := by positivity
    have hrect_ex (p : G × PontryaginDual (Multiplicative G)) :
        ∃ U_r : Set G, ∃ V_r : Set (PontryaginDual (Multiplicative G)),
          IsOpen U_r ∧ IsOpen V_r ∧ p.1 ∈ U_r ∧ p.2 ∈ V_r ∧
          ∀ q ∈ U_r ×ˢ V_r, dist (F q) (F p) < δ := by
      have hp_mem : (p.1, p.2) ∈ {q | dist (F q) (F p) < δ} := by simpa using hδ
      exact isOpen_prod_iff.mp (isOpen_lt (hF_cont.dist continuous_const) continuous_const)
        p.1 p.2 hp_mem
    choose U_r V_r hUr_open hVr_open hpUr hpVr hrect_lt using hrect_ex
    obtain ⟨t, ht_cov⟩ := (hK₀_cpt.prod (hC_cpt m)).elim_finite_subcover
      (fun p ↦ U_r p ×ˢ V_r p) (fun p ↦ (hUr_open p).prod (hVr_open p))
      (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hpUr p, hpVr p⟩)
    let k : ℕ := t.card
    let e : Fin k ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    let p_i : Fin k → G × PontryaginDual (Multiplicative G) := fun i ↦ (e i : _)
    let build : ℕ → G × PontryaginDual (Multiplicative G) → ℂ :=
      Nat.rec 0 fun j prev q ↦
        if hj : j < k then
          if q ∈ U_r (p_i ⟨j, hj⟩) ×ˢ V_r (p_i ⟨j, hj⟩) then F (p_i ⟨j, hj⟩) else prev q
        else prev q
    have hbuild_meas (j : ℕ) : StronglyMeasurable (build j) := by
      induction j with
      | zero => exact stronglyMeasurable_const
      | succ j ih =>
        dsimp only [build]; split_ifs with hj
        · exact StronglyMeasurable.ite
            ((hUr_open (p_i ⟨j, hj⟩)).measurableSet.prod (hVr_open (p_i ⟨j, hj⟩)).measurableSet)
            stronglyMeasurable_const ih
        · exact ih
    have hbuild_dist (j : ℕ) (hj : j ≤ k) (q : G × PontryaginDual (Multiplicative G))
        (hq : ∃ i : Fin k, i.val < j ∧ q ∈ U_r (p_i i) ×ˢ V_r (p_i i)) :
        dist (F q) (build j q) < δ := by
      induction j with
      | zero => obtain ⟨i, hi, _⟩ := hq; omega
      | succ j ih =>
        have hjlt : j < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj
        dsimp only [build]; split_ifs with hmem
        · exact hrect_lt (p_i ⟨j, hjlt⟩) q hmem
        · obtain ⟨i, hilt, hqi⟩ := hq
          have hne : i.val ≠ j := fun h ↦ hmem ((Fin.ext h.symm : (⟨j, hjlt⟩ : Fin k) = i) ▸ hqi)
          exact ih (Nat.le_of_lt hjlt) ⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hilt) hne, hqi⟩
    refine ⟨build k, hbuild_meas k, fun q hq ↦ hbuild_dist k le_rfl q ?_⟩
    obtain ⟨p, hp_t, hqp⟩ := Set.mem_iUnion₂.mp (ht_cov hq)
    refine ⟨e.symm ⟨p, hp_t⟩, (e.symm ⟨p, hp_t⟩).isLt, ?_⟩
    rwa [show p_i (e.symm ⟨p, hp_t⟩) = p from congrArg Subtype.val (e.apply_symm_apply ⟨p, hp_t⟩)]
  choose Fm hFm_meas hFm_dist using happrox
  have hF_aesm : AEStronglyMeasurable F ((μ.restrict K₀).prod ν.toMeasure) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hFm_meas m).aestronglyMeasurable) ?_
    have hae_set : ∀ᵐ q ∂((μ.restrict K₀).prod ν.toMeasure), q ∈ K₀ ×ˢ ⋃ m, C m := by
      rw [ae_iff]
      have hsub : {q : G × PontryaginDual (Multiplicative G) | ¬q ∈ K₀ ×ˢ ⋃ m, C m} ⊆
          ((K₀ᶜ ×ˢ univ) ∪ (K₀ ×ˢ (univ \ ⋃ m, C m))) := by
        rintro ⟨g, χ⟩ hnot
        by_cases hg : g ∈ K₀
        · exact Or.inr ⟨hg, trivial, fun hχ ↦ hnot ⟨hg, hχ⟩⟩
        · exact Or.inl ⟨hg, trivial⟩
      refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) bot_le
      rw [Measure.prod_prod, Measure.prod_prod, Measure.restrict_apply hK₀_cpt.measurableSet.compl,
        Set.compl_inter_self, measure_empty, zero_mul, zero_add, hC_null, mul_zero]
    filter_upwards [hae_set] with q ⟨hq1, hq2⟩
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp hq2
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := PaperLib.MeasureTheory.exists_nat_div_succ_lt (M := 1) hε
    refine eventually_atTop.mpr ⟨max m₀ N, fun m hm ↦ ?_⟩
    rw [dist_comm]; exact (hFm_dist m q ⟨hq1, hC_mono (le_of_max_le_left hm) hm₀⟩).trans
      (hN m (le_of_max_le_right hm))
  have hF_int : Integrable F ((μ.restrict K₀).prod ν.toMeasure) :=
    Integrable.of_bound hF_aesm 1 (ae_of_all _ fun p ↦ by
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (PaperLib.MeasureTheory.normIndicatorSelfConv_nonneg μ U p.1)]
      exact PaperLib.MeasureTheory.normIndicatorSelfConv_le_one μ hU_meas hU_top p.1)
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun (g : G) (χ : PontryaginDual (Multiplicative G)) ↦
      (χ (Multiplicative.ofAdd g) : ℂ) * (φ g : ℂ)) hF_int
  simp_rw [fun g : G ↦ (integral_mul_const (φ g : ℂ)
    (fun χ : PontryaginDual (Multiplicative G) ↦ (χ (Multiplicative.ofAdd g) : ℂ)) :
    (∫ χ, (χ (Multiplicative.ofAdd g) : ℂ) * (φ g : ℂ) ∂ν.toMeasure) =
      (∫ χ, (χ (Multiplicative.ofAdd g) : ℂ) ∂ν.toMeasure) * (φ g : ℂ))] at hswap
  have hre_comm :
      (∫ χ, ∫ g in K₀, (χ (Multiplicative.ofAdd g) : ℂ) * (φ g : ℂ) ∂μ ∂ν.toMeasure).re =
      ∫ χ, (∫ g in K₀, (χ (Multiplicative.ofAdd g) : ℂ) * (φ g : ℂ) ∂μ).re ∂ν.toMeasure :=
    (Complex.reCLM.integral_comp_comm hF_int.integral_prod_right).symm
  rw [hswap, hre_comm]
  refine integral_nonneg fun χ ↦ ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ by simp [hφ_out g hg]]
  exact integral_character_mul_normIndicatorSelfConv_nonneg χ hU_cpt hU_pos

/-- **Integrability from the positive part.** On a locally compact Hausdorff abelian group `G`
with regular Haar measure `μ`, if `f : G → ℝ` is continuous with `fun g ↦ (f g : ℂ)` positive
definite and `fun g ↦ max (f g) 0` is `μ`-integrable, then `f` is `μ`-integrable and
`0 ≤ ∫ g, f g ∂μ`. -/
theorem integrable_of_integrable_posPart
    {f : G → ℝ} (hf_pd : TauCeti.IsPositiveDefiniteSub fun g ↦ (f g : ℂ))
    (hf_cont : Continuous f) (hf_pos : Integrable (fun g ↦ max (f g) 0) μ) :
    Integrable f μ ∧ 0 ≤ ∫ g, f g ∂μ := by
  let f_pos : G → ℝ := fun g ↦ max (f g) 0
  let f_neg : G → ℝ := fun g ↦ max (-f g) 0
  have hf_eq (g : G) : f g = f_pos g - f_neg g := by
    dsimp only [f_pos, f_neg]
    rcases le_total 0 (f g) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hf_neg_cont : Continuous f_neg := hf_cont.neg.max continuous_const
  let C : ℝ := ∫ g, f_pos g ∂μ
  have hcompact_le {K : Set G} (hK : IsCompact K) : ∫ g in K, f_neg g ∂μ ≤ C := by
    obtain ⟨U, hU_props, hU_lim⟩ :=
      PaperLib.MeasureTheory.exists_isCompact_tendstoUniformlyOn_normIndicatorSelfConv_one μ hK
    have hstep_n (n : ℕ) :
        ∫ g in K, f_neg g * PaperLib.MeasureTheory.normIndicatorSelfConv μ (U n) g ∂μ ≤ C := by
      let φ_n : G → ℝ := PaperLib.MeasureTheory.normIndicatorSelfConv μ (U n)
      have hUn_cpt := (hU_props n).1
      have hφ_cont :=
        PaperLib.MeasureTheory.continuous_normIndicatorSelfConv μ hUn_cpt.measurableSet
          (hU_props n).2.2
      have hK₀_cpt : IsCompact (closure (U n - U n)) := by
        rw [show U n - U n = U n + -U n by rw [sub_eq_add_neg]]
        exact (hUn_cpt.add hUn_cpt.neg).closure
      have hφ_supp : HasCompactSupport φ_n :=
        hK₀_cpt.of_isClosed_subset isClosed_closure
          (PaperLib.MeasureTheory.tsupport_normIndicatorSelfConv_subset μ (U n))
      have hint_pos_n : Integrable (fun g ↦ f_pos g * φ_n g) μ :=
        ((hf_cont.max continuous_const).mul hφ_cont).integrable_of_hasCompactSupport
          hφ_supp.mul_left
      have hint_neg_n : Integrable (fun g ↦ f_neg g * φ_n g) μ :=
        (hf_neg_cont.mul hφ_cont).integrable_of_hasCompactSupport hφ_supp.mul_left
      have h0 : 0 ≤ ∫ g, f g * φ_n g ∂μ :=
        integral_mul_normIndicatorSelfConv_nonneg hf_pd hf_cont hUn_cpt (hU_props n).2.1
      have hsplit : ∫ g, f g * φ_n g ∂μ =
          (∫ g, f_pos g * φ_n g ∂μ) - ∫ g, f_neg g * φ_n g ∂μ := by
        rw [show (fun g ↦ f g * φ_n g) = fun g ↦ f_pos g * φ_n g - f_neg g * φ_n g by
          ext g; rw [hf_eq g]; ring, integral_sub hint_pos_n hint_neg_n]
      have hle_pos : ∫ g, f_pos g * φ_n g ∂μ ≤ C :=
        integral_mono hint_pos_n hf_pos fun g ↦ mul_le_of_le_one_right (le_max_right _ _)
          (PaperLib.MeasureTheory.normIndicatorSelfConv_le_one μ hUn_cpt.measurableSet
            (hU_props n).2.2 g)
      have hle_K : ∫ g in K, f_neg g * φ_n g ∂μ ≤ ∫ g, f_neg g * φ_n g ∂μ :=
        setIntegral_le_integral hint_neg_n (ae_of_all _ fun g ↦ mul_nonneg (le_max_right _ _)
          (PaperLib.MeasureTheory.normIndicatorSelfConv_nonneg μ (U n) g))
      linarith
    have htendsto_K : Tendsto
        (fun n ↦ ∫ g in K, f_neg g * PaperLib.MeasureTheory.normIndicatorSelfConv μ (U n) g ∂μ)
        atTop (𝓝 (∫ g in K, f_neg g ∂μ)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf_neg_cont.continuousOn
      let M : ℝ := max (max B 1 * (μ K).toReal) 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [Metric.tendstoUniformlyOn_iff] at hU_lim
      filter_upwards [hU_lim (ε / (2 * M)) (div_pos hε (by positivity))] with n hn
      have hint1 : IntegrableOn
          (fun g ↦ f_neg g * PaperLib.MeasureTheory.normIndicatorSelfConv μ (U n) g) K μ :=
        ContinuousOn.integrableOn_compact (μ := μ) hK (hf_neg_cont.mul
          (PaperLib.MeasureTheory.continuous_normIndicatorSelfConv μ
            (hU_props n).1.measurableSet (hU_props n).2.2)).continuousOn
      have hint2 := ContinuousOn.integrableOn_compact (μ := μ) hK hf_neg_cont.continuousOn
      rw [Real.dist_eq, ← integral_sub hint1 hint2]
      have hbnd : ‖∫ g in K,
          (f_neg g * PaperLib.MeasureTheory.normIndicatorSelfConv μ (U n) g - f_neg g) ∂μ‖ ≤
          (μ K).toReal * (max B 1 * (ε / (2 * M))) := by
        refine (norm_integral_le_of_norm_le
          (integrableOn_const (C := max B 1 * (ε / (2 * M))) (hs := hK.measure_lt_top.ne))
          ((ae_restrict_mem hK.measurableSet).mono fun g hgK ↦ ?_)).trans_eq
          (by rw [setIntegral_const, Measure.real_def, smul_eq_mul])
        rw [Real.norm_eq_abs,
          show f_neg g * PaperLib.MeasureTheory.normIndicatorSelfConv μ (U n) g - f_neg g =
            f_neg g * (PaperLib.MeasureTheory.normIndicatorSelfConv μ (U n) g - 1) by ring,
          abs_mul]
        exact mul_le_mul ((Real.norm_eq_abs _ ▸ hB g hgK).trans (le_max_left _ _))
          (by simpa [Real.dist_eq, abs_sub_comm] using (hn g hgK).le) (abs_nonneg _) (by positivity)
      calc ‖∫ g in K, _ ∂μ‖ ≤ (μ K).toReal * (max B 1 * (ε / (2 * M))) := hbnd
        _ = ((max B 1 * (μ K).toReal) * (ε / M)) / 2 := by ring
        _ ≤ (M * (ε / M)) / 2 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hε.le hM_pos.le)) zero_le_two
        _ = ε / 2 := by rw [mul_div_cancel₀ _ hM_pos.ne']
        _ < ε := half_lt_self hε
    exact le_of_tendsto' htendsto_K hstep_n
  have hlint_le : ∫⁻ g, ENNReal.ofReal (f_neg g) ∂μ ≤ ENNReal.ofReal C := by
    rw [lintegral_eq_iSup_eapprox_lintegral hf_neg_cont.measurable.ennreal_ofReal]
    refine iSup_le fun k ↦ ?_
    let s := SimpleFunc.eapprox (fun g ↦ ENNReal.ofReal (f_neg g)) k
    have hs : ∀ g, s g ≤ ENNReal.ofReal (f_neg g) := fun g ↦ by
      rw [← congrFun (SimpleFunc.iSup_coe_eapprox hf_neg_cont.measurable.ennreal_ofReal) g,
        iSup_apply]
      exact le_iSup (fun n ↦ SimpleFunc.eapprox (fun x ↦ ENNReal.ofReal (f_neg x)) n g) k
    rw [SimpleFunc.lintegral]
    have hsplit_zero : (∑ c ∈ s.range, c * μ (s ⁻¹' {c})) =
        ∑ c ∈ s.range.erase 0, c * μ (s ⁻¹' {c}) := by
      by_cases h0 : (0 : ℝ≥0∞) ∈ s.range
      · rw [← Finset.add_sum_erase s.range _ h0, zero_mul, zero_add]
      · rw [Finset.erase_eq_of_notMem h0]
    rw [hsplit_zero]
    have hmeas_c (c : ℝ≥0∞) (hc : c ∈ s.range.erase 0) :
        μ (s ⁻¹' {c}) = ⨆ (K : Set G) (_ : K ⊆ s ⁻¹' {c}) (_ : IsCompact K), μ K := by
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      obtain ⟨g₀, rfl⟩ := SimpleFunc.mem_range.mp (Finset.mem_erase.mp hc).2
      have hc_pos : 0 < (s g₀).toReal :=
        ENNReal.toReal_pos hc0 ((hs g₀).trans_lt ENNReal.ofReal_lt_top).ne
      let V : Set G := {g : G | (s g₀).toReal / 2 < f_neg g}
      have hsub_V : s ⁻¹' {s g₀} ⊆ V := by
        intro g hg; rw [Set.mem_preimage, Set.mem_singleton_iff] at hg
        have h1 : (s g₀).toReal ≤ f_neg g := by
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg ▸ hs g)
          rwa [ENNReal.toReal_ofReal (le_max_right _ _)] at h2
        change (s g₀).toReal / 2 < f_neg g; linarith
      have hV_top : μ V < ∞ := by
        rw [(isOpen_lt (continuous_const (y := (s g₀).toReal / 2))
          hf_neg_cont).measure_eq_iSup_isCompact]
        refine (iSup_le fun K ↦ iSup_le fun hKV ↦ iSup_le fun hK_cpt ↦ ?_).trans_lt
          (ENNReal.ofReal_lt_top (r := (C + 1) / ((s g₀).toReal / 2)))
        have hK_le : ((s g₀).toReal / 2) * (μ K).toReal ≤ C := by
          calc ((s g₀).toReal / 2) * (μ K).toReal
              = ∫ _ in K, ((s g₀).toReal / 2) ∂μ := by
                rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
            _ ≤ ∫ g in K, f_neg g ∂μ := setIntegral_mono_on
                (integrableOn_const (C := (s g₀).toReal / 2) hK_cpt.measure_lt_top.ne)
                (ContinuousOn.integrableOn_compact hK_cpt hf_neg_cont.continuousOn)
                hK_cpt.measurableSet fun g hgK ↦ le_of_lt (hKV hgK)
            _ ≤ C := hcompact_le hK_cpt
        rw [← ENNReal.ofReal_toReal hK_cpt.measure_lt_top.ne]
        exact ENNReal.ofReal_le_ofReal
          (by rw [le_div_iff₀ (by positivity : 0 < (s g₀).toReal / 2), mul_comm]; linarith)
      exact (s.measurableSet_preimage {s g₀}).measure_eq_iSup_isCompact_of_ne_top
        ((measure_mono hsub_V).trans_lt hV_top).ne
    have hsum_bound : ∀ (T : Finset ℝ≥0∞), T ⊆ s.range.erase 0 →
        ∀ (K₀ : Set G), IsCompact K₀ → Disjoint K₀ (⋃ c ∈ T, s ⁻¹' {c}) →
          (∫⁻ g in K₀, ENNReal.ofReal (f_neg g) ∂μ) + ∑ c ∈ T, c * μ (s ⁻¹' {c}) ≤
            ENNReal.ofReal C := by
      intro T; induction T using Finset.induction_on with
      | empty =>
        intro _ K₀ hK₀ _; simp only [Finset.sum_empty, add_zero]
        rw [← ofReal_integral_eq_lintegral_ofReal
          (ContinuousOn.integrableOn_compact hK₀ hf_neg_cont.continuousOn)
          (ae_of_all _ fun _ ↦ le_max_right _ _)]
        exact ENNReal.ofReal_le_ofReal (hcompact_le hK₀)
      | @insert a T ha ih =>
        intro hT K₀ hK₀ hdisj
        rw [Finset.sum_insert ha, add_left_comm]
        have hsup : μ (s ⁻¹' {a}) =
            ⨆ p : {K_a : Set G // K_a ⊆ s ⁻¹' {a} ∧ IsCompact K_a}, μ p.val := by
          rw [hmeas_c a (hT (Finset.mem_insert_self a T))]
          exact le_antisymm
            (iSup_le fun K ↦ iSup_le fun h1 ↦ iSup_le fun h2 ↦
              le_iSup (fun p : {K_a : Set G // K_a ⊆ s ⁻¹' {a} ∧ IsCompact K_a} ↦ μ p.val)
                ⟨K, h1, h2⟩)
            (iSup_le fun ⟨K, h1, h2⟩ ↦ le_iSup_of_le K (le_iSup_of_le h1 (le_iSup_of_le h2 le_rfl)))
        have : Nonempty {K_a : Set G // K_a ⊆ s ⁻¹' {a} ∧ IsCompact K_a} :=
          ⟨⟨∅, Set.empty_subset _, isCompact_empty⟩⟩
        rw [hsup, ENNReal.mul_iSup, ENNReal.iSup_add]
        refine iSup_le fun ⟨K_a, hKa_sub, hKa_cpt⟩ ↦ ?_
        rw [← add_assoc]
        have hdisj_union : Disjoint (K₀ ∪ K_a) (⋃ c ∈ T, s ⁻¹' {c}) := by
          refine Set.disjoint_union_left.mpr ⟨hdisj.mono_right
            (Set.biUnion_mono (Finset.subset_insert a T) fun _ _ ↦ Subset.rfl), ?_⟩
          rw [Set.disjoint_left]; intro g hgKa hgT
          obtain ⟨c, hcT, hgc⟩ := Set.mem_iUnion₂.mp hgT
          exact ha (((hKa_sub hgKa : s g = a).symm.trans hgc) ▸ hcT)
        have ha_le : a * μ K_a ≤ ∫⁻ g in K_a, ENNReal.ofReal (f_neg g) ∂μ :=
          (setLIntegral_const _ _).symm.trans_le
            (setLIntegral_mono' hKa_cpt.measurableSet fun g hgKa ↦
              (hKa_sub hgKa : s g = a) ▸ hs g)
        calc a * μ K_a + (∫⁻ g in K₀, ENNReal.ofReal (f_neg g) ∂μ) +
              ∑ c ∈ T, c * μ (s ⁻¹' {c})
            ≤ (∫⁻ g in K_a, ENNReal.ofReal (f_neg g) ∂μ) +
                (∫⁻ g in K₀, ENNReal.ofReal (f_neg g) ∂μ) +
              ∑ c ∈ T, c * μ (s ⁻¹' {c}) := add_le_add (add_le_add ha_le le_rfl) le_rfl
          _ = (∫⁻ g in K₀ ∪ K_a, ENNReal.ofReal (f_neg g) ∂μ) +
              ∑ c ∈ T, c * μ (s ⁻¹' {c}) := by
              rw [add_comm (∫⁻ g in K_a, ENNReal.ofReal (f_neg g) ∂μ),
                ← lintegral_union hKa_cpt.measurableSet (hdisj.mono_right
                  (Set.subset_iUnion₂_of_subset a (Finset.mem_insert_self a T) hKa_sub))]
          _ ≤ ENNReal.ofReal C :=
              ih ((Finset.subset_insert a T).trans hT) (K₀ ∪ K_a) (hK₀.union hKa_cpt) hdisj_union
    have h0 := hsum_bound (s.range.erase 0) Subset.rfl ∅ isCompact_empty (Set.empty_disjoint _)
    rwa [Measure.restrict_empty, lintegral_zero_measure, zero_add] at h0
  have hf_neg_int : Integrable f_neg μ := by
    refine ⟨hf_neg_cont.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_def]
    simp_rw [fun g : G ↦ (by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right (-f g) 0)] :
      ‖f_neg g‖ₑ = ENNReal.ofReal (f_neg g))]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hneg_le_C : ∫ g, f_neg g ∂μ ≤ C := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    have h2 : ∫⁻ g, ENNReal.ofReal (f_neg g) ∂μ = ENNReal.ofReal (∫ g, f_neg g ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hf_neg_int
        (ae_of_all _ fun _ ↦ le_max_right _ _)).symm
    have hnonneg : 0 ≤ ∫ g, f_neg g ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
    have hC_nonneg : 0 ≤ C := integral_nonneg fun _ ↦ le_max_right _ _
    rw [h2, ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_ofReal hC_nonneg] at h1
    exact h1
  have hsub_eq : f = f_pos - f_neg := funext hf_eq
  exact ⟨hsub_eq ▸ hf_pos.sub hf_neg_int,
    by rw [hsub_eq, integral_sub' hf_pos hf_neg_int]; linarith⟩

/-- On a locally compact Hausdorff abelian group `G` with regular Haar measure `μ`, the Bochner
integral of an integrable continuous real-valued positive-definite function is nonnegative. -/
theorem integral_real_nonneg_of_integrable
    {f : G → ℝ} (hf_pd : TauCeti.IsPositiveDefiniteSub fun g ↦ (f g : ℂ))
    (hf_cont : Continuous f) (hf_int : Integrable f μ) : 0 ≤ ∫ g, f g ∂μ :=
  (integrable_of_integrable_posPart hf_pd hf_cont (hf_int.sup (integrable_zero G ℝ μ))).2

/-- **Nonnegativity of the Bochner integral of an integrable positive-definite function.**
On a locally compact Hausdorff abelian group `G` with regular Haar measure `μ`, the Bochner
integral of any integrable continuous positive-definite function `f : G → ℂ` is real and
nonnegative. -/
theorem integral_nonneg_of_integrable
    {f : G → ℂ} (hf_pd : TauCeti.IsPositiveDefiniteSub f)
    (hf_cont : Continuous f) (hf_int : Integrable f μ) : 0 ≤ ∫ g, f g ∂μ := by
  have hre_pd : TauCeti.IsPositiveDefiniteSub fun g ↦ ((f g).re : ℂ) := by
    have heq : (fun g ↦ ((f g).re : ℂ)) =
        fun g ↦ ((1 / 2 : ℝ) : ℂ) * (f g + f (-g)) := by
      ext g; rw [hf_pd.map_neg g, Complex.add_conj]; push_cast; ring
    rw [heq]
    exact (hf_pd.add hf_pd.comp_neg).const_mul (by exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / 2))
  have him_zero : (∫ g, f g ∂μ).im = 0 := by
    have hconj_eq : conj (∫ g, f g ∂μ) = ∫ g, f g ∂μ := by
      rw [← integral_conj]
      have hpt : (fun g ↦ conj (f g)) = fun g ↦ f (-g) := funext fun g ↦ (hf_pd.map_neg g).symm
      rw [hpt, integral_neg_eq_self]
    have him := congrArg Complex.im hconj_eq
    simp only [Complex.conj_im] at him; linarith
  have hre_eq : (∫ g, f g ∂μ).re = ∫ g, (f g).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hf_int).symm
  rw [Complex.nonneg_iff, hre_eq]
  exact ⟨integral_real_nonneg_of_integrable hre_pd (Complex.continuous_re.comp hf_cont) hf_int.re,
    him_zero.symm⟩

end IntegrablePosPart

end PaperLib.IsPositiveDefiniteSub
