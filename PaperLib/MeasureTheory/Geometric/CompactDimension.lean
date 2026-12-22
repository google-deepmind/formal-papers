module

public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.Topology.MetricSpace.LowerDimension

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Compact Dimension Hierarchy, Packing--Box Regularity, and Ahlfors--David Coincidence

This module establishes Falconer's countable-cover variational formula for packing dimension,
the Tricot--Falconer Baire category lower bound and compact packing--box coincidence criterion,
Larman's lower-dimension inequality $\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(K)$ on complete
closed and compact nonempty subsets, Fraser's six-dimension hierarchy chain with its rational
non-closed sharpness witness, and Ahlfors--David scale extension, Hausdorff-measure transfer, and
full six-dimension coincidence.

## Main declarations

- `Metric.packingDim_eq_iInf_iSup_upperBoxDim`: Falconer's countable-cover variational formula
  $\dim_{\mathrm{P}}(E) = \inf \{ \sup_n \overline{\dim}_{\mathrm{B}}(A_n) :
  E \subseteq \bigcup_n A_n \}$.
- `IsClosed.iInf_upperBoxDim_inter_open_le_packingDim`,
  `IsCompact.iInf_upperBoxDim_inter_open_le_packingDim`,
  `IsClosed.packingDim_eq_upperBoxDim_of_forall_isOpen`,
  `IsCompact.packingDim_eq_upperBoxDim_of_forall_isOpen`: Tricot--Falconer Baire category lower
  bounds and equality $\dim_{\mathrm{P}}(K) = \overline{\dim}_{\mathrm{B}}(K)$ under local
  upper-box uniformity.
- `IsClosed.lowerDim_le_dimH`, `IsCompact.lowerDim_le_dimH`: Larman's inequality
  $\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(K)$ on nonempty complete closed and compact metric
  subsets.
- `IsCompact.fractal_dimension_chain`, `IsCompact.fractal_dimension_min_max_chain`,
  `IsClosed.fractal_dimension_chain`, `Metric.dimH_and_lowerDim_rat_inter_Icc_zero_one`,
  `Metric.exists_dimH_lt_lowerDim_real`: Fraser's six-dimension chain on compact nonempty sets and
  its non-closed witness on $\mathbb{Q} \cap [0, 1]$.
- `MeasureTheory.IsAhlforsRegularUpTo.extend_scale`,
  `MeasureTheory.IsAhlforsRegularUpTo.extend_scale_of_isFiniteMeasure`,
  `MeasureTheory.IsAhlforsRegularUpTo.extend_scale_one_of_isFiniteMeasure`,
  `MeasureTheory.IsAhlforsRegularUpTo.hausdorffMeasure_restrict`,
  `MeasureTheory.IsAhlforsRegularUpTo.hausdorffMeasure_pos_lt_top_and_restrict_one_of_isCompact`,
  `MeasureTheory.IsAhlforsRegularUpTo.six_dimensions_eq`,
  `MeasureTheory.IsAhlforsRegularUpTo.six_dimensions_eq_of_isCompact`,
  `MeasureTheory.IsAhlforsDavidRegularSet.six_dimensions_eq_of_totallyBounded`,
  `MeasureTheory.IsAhlforsDavidRegularSet.six_dimensions_eq_of_isBounded`: Ahlfors--David
  scale extension, restricted Hausdorff measure regularity, and six-way dimension coincidence.

## References

* Derong Kong, Beibei Sun, Zhiqiang Wang, *Open dynamical systems with a moving hole*,
  arXiv:2505.02336 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Falconer's Countable-Cover Variational Formula for Packing Dimension -/

namespace Metric

section VariationalPacking

variable {X : Type*} [PseudoMetricSpace X]

private lemma upperBoxDim_le_of_packingPreMeasure_lt_one {s : ℝ≥0} {B : Set X}
    (hB : MeasureTheory.packingPreMeasure (s : ℝ) B < 1) :
    upperBoxDim B ≤ s := by
  rcases eq_or_lt_of_le s.coe_nonneg with hs0 | hs_pos
  · have hs_zero : s = 0 := NNReal.coe_injective hs0.symm
    subst hs_zero
    have hB_empty : B = ∅ := by_contra fun hne ↦
      hB.not_ge (MeasureTheory.one_le_packingPreMeasure_zero_of_nonempty
        (ne_empty_iff_nonempty.mp hne))
    simp [hB_empty]
  · obtain ⟨δ₀, hδ₀_pos, haux_lt⟩ := MeasureTheory.packingPreMeasure_lt_iff.mp hB
    let m₀ : ℝ := min (1 / 3 : ℝ) δ₀
    have hm₀_pos : 0 < m₀ := lt_min (by norm_num) hδ₀_pos
    let C : ℝ≥0 := Real.toNNReal ((2 * m₀) ^ (-(s : ℝ)))
    have hC_coe : (C : ℝ) = (2 * m₀) ^ (-(s : ℝ)) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg (by positivity) _)
    have hpack_bound : ∀ {ε : ℝ≥0}, 0 < ε → ε ≤ 1 →
        (packingNumber ε B : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) := fun {ε} hε0 hε1 ↦ by
      have hε_pos : (0 : ℝ) < ε := hε0
      let r : ℝ := m₀ * (ε : ℝ)
      have hr_pos : 0 < r := mul_pos hm₀_pos hε_pos
      have hr_le_δ₀ : r ≤ δ₀ := (mul_le_of_le_one_right hm₀_pos.le hε1).trans (min_le_right _ _)
      have h2r_lt_ε : 2 * r < (ε : ℝ) := by have hm₀_le : m₀ ≤ 1 / 3 := min_le_left _ _; nlinarith
      have hfin_bound : ∀ F : Finset X, (F : Set X) ⊆ B →
          IsSeparated (ε : ℝ≥0∞) (F : Set X) → (F.card : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) := by
        intro F hFB hF_sep
        let e : Fin F.card ≃ F := (Finset.equivFin F).symm
        let x : Fin F.card → X := fun i ↦ (e i).val
        have hp : IsClosedBallPacking δ₀ B x (fun _ ↦ r) := by
          refine ⟨fun i ↦ hFB (e i).property, fun _ ↦ ⟨hr_pos, hr_le_δ₀⟩,
            fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
          rw [mem_closedBall] at hzi hzj
          have hsep : (ε : ℝ≥0∞) < edist (x i) (x j) :=
            hF_sep (e i).property (e j).property ((Subtype.val_injective.comp e.injective).ne hij)
          rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep
          have hdist_gt : (ε : ℝ) < dist (x i) (x j) :=
            not_le.mp fun hle ↦ hsep.not_ge (ENNReal.ofReal_le_ofReal hle)
          have htri := dist_triangle (x i) z (x j); rw [dist_comm (x i) z] at htri; linarith
        have hsum_le : (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ (s : ℝ) ≤ 1 := by
          have hsum_eq : (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * r) ^ (s : ℝ) =
              ∑ _ : Fin F.card, ENNReal.ofReal (2 * r) ^ (s : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact (hsum_eq ▸ MeasureTheory.le_packingPreMeasureAux_of_isClosedBallPacking hp).trans
            haux_lt.le
        have h2r_pos : 0 < 2 * r := mul_pos zero_lt_two hr_pos
        have hpow_pos : 0 < (2 * r) ^ (s : ℝ) := Real.rpow_pos_of_pos h2r_pos (s : ℝ)
        rw [ENNReal.ofReal_rpow_of_pos h2r_pos, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum_le
        have hcard_real : (F.card : ℝ) ≤ ((C * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) := by
          have hr_eq : 2 * r = (2 * m₀) * (ε : ℝ) := by dsimp [r]; ring
          rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv, hC_coe]
          calc
            (F.card : ℝ) ≤ 1 / (2 * r) ^ (s : ℝ) :=
                (le_div_iff₀ hpow_pos).mpr (ENNReal.ofReal_le_one.mp hsum_le)
            _ = (2 * m₀) ^ (-(s : ℝ)) * (ε : ℝ)⁻¹ ^ (s : ℝ) := by
                rw [hr_eq, Real.mul_rpow (by positivity) hε_pos.le, one_div, mul_inv,
                  ← Real.rpow_neg (by positivity), ← Real.inv_rpow hε_pos.le]
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard_real
      let M : ℕ := ⌊((C * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌋₊
      have hcard_le_M : ∀ F : Finset X, (F : Set X) ⊆ B →
          IsSeparated (ε : ℝ≥0∞) (F : Set X) → F.card ≤ M := fun F hFB hF_sep ↦ by
        have hle := hfin_bound F hFB hF_sep
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)] at hle
        exact Nat.le_floor hle
      have hpack_le_M : packingNumber ε B ≤ M := by
        refine iSup₂_le fun S hSB ↦ iSup_le fun hS_sep ↦ ?_
        by_cases hS_fin : S.Finite
        · rw [hS_fin.encard_eq_coe_toFinset_card]
          exact Nat.cast_le.mpr (hcard_le_M hS_fin.toFinset (by simpa) (hS_sep.mono (by simp)))
        · obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hS_fin (M + 1)
          exact absurd (hFcard ▸ hcard_le_M F (hFS.trans hSB) (hS_sep.mono hFS)) (by omega)
      have hM_le : (M : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le (NNReal.coe_nonneg _))
      exact (ENat.toENNReal_mono hpack_le_M).trans hM_le
    have hcov1_ne : coveringNumber 1 B ≠ ⊤ := by
      have hle : (coveringNumber 1 B : ℝ≥0∞) ≤ ↑(C * (1 : ℝ≥0)⁻¹ ^ (s : ℝ)) :=
        (ENat.toENNReal_mono (coveringNumber_le_packingNumber 1 B)).trans
          (hpack_bound zero_lt_one le_rfl)
      intro htop; rw [htop, ENat.toENNReal_top] at hle
      exact ENNReal.coe_ne_top (top_unique hle)
    have hB_bdd : Bornology.IsBounded B := by
      obtain ⟨D, _, hD_fin, hD_cov, _⟩ := exists_set_encard_eq_coveringNumber hcov1_ne
      rw [isCover_iff_subset_iUnion_closedBall] at hD_cov
      exact ((isBounded_biUnion hD_fin).mpr fun _ _ ↦ isBounded_closedBall).subset
        (by simpa using hD_cov)
    exact upperBoxDim_le_of_hasBoxScaling ⟨hB_bdd, fun ε hε0 hε1 ↦
      (ENat.toENNReal_mono (coveringNumber_le_packingNumber ε B)).trans (hpack_bound hε0 hε1)⟩

/-- Falconer's countable-cover variational characterization of packing dimension on any
pseudometric space:
$\dim_{\mathrm{P}}(E) = \inf\bigl\{ \sup_{n \in \mathbb{N}} \overline{\dim}_{\mathrm{B}}(A_n) :
E \subseteq \bigcup_{n \in \mathbb{N}} A_n \bigr\}$. -/
theorem packingDim_eq_iInf_iSup_upperBoxDim (E : Set X) :
    packingDim E = ⨅ (A : ℕ → Set X) (_ : E ⊆ ⋃ n, A n), ⨆ n, upperBoxDim (A n) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun A hA ↦ calc
      packingDim E ≤ packingDim (⋃ n, A n) := packingDim_mono hA
      _ = ⨆ n, packingDim (A n) := packingDim_iUnion A
      _ ≤ ⨆ n, upperBoxDim (A n) := iSup_mono fun n ↦ packingDim_le_upperBoxDim (A n)
  · refine le_iInf₂ fun s hs ↦ ?_
    have hlt : MeasureTheory.packingOuterMeasure (s : ℝ) E < 1 := hs ▸ zero_lt_one
    simp only [MeasureTheory.packingOuterMeasure_apply, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨B, hEB, hsum⟩ := hlt
    exact iInf₂_le_of_le B hEB (iSup_le fun n ↦ upperBoxDim_le_of_packingPreMeasure_lt_one
      ((le_tsum (fun k ↦ MeasureTheory.packingPreMeasure (s : ℝ) (B k)) n).trans_lt hsum))

end VariationalPacking

end Metric

/-! ### Tricot--Falconer Baire Category Lower Bound and Packing--Box Coincidence -/

section BairePackingBox

private lemma isComplete_iInf_upperBoxDim_inter_open_le_packingDim
    {X : Type*} [PseudoMetricSpace X] {K : Set X} (hKc : IsComplete K) (hne : K.Nonempty) :
    (⨅ (V : Set X) (_ : IsOpen V) (_ : (K ∩ V).Nonempty), Metric.upperBoxDim (K ∩ V)) ≤
      Metric.packingDim K := by
  have : CompleteSpace ↥K := hKc.completeSpace_coe
  have : Nonempty ↥K := hne.to_subtype
  rw [Metric.packingDim_eq_iInf_iSup_upperBoxDim K]
  refine le_iInf₂ fun A hKA ↦ ?_
  let F : ℕ → Set ↥K := fun n ↦ (Subtype.val : ↥K → X) ⁻¹' closure (A n)
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
    isClosed_closure.preimage continuous_subtypeVal
  have hF_union : (⋃ n, F n) = univ := by
    ext ⟨x, hxK⟩
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hKA hxK)
    exact ⟨n, subset_closure hn⟩
  obtain ⟨n, y, hyn⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_union
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior (F n)))
  have hKV_ne : (K ∩ V).Nonempty := ⟨y.val, y.property, by rw [← hV_eq] at hyn; exact hyn⟩
  have hKV_sub : K ∩ V ⊆ closure (A n) := fun z ⟨hzK, hzV⟩ ↦ by
    have hz_int : (⟨z, hzK⟩ : ↥K) ∈ interior (F n) := by rw [← hV_eq]; exact hzV
    exact show (⟨z, hzK⟩ : ↥K) ∈ F n from interior_subset hz_int
  calc
    (⨅ (V : Set X) (_ : IsOpen V) (_ : (K ∩ V).Nonempty), Metric.upperBoxDim (K ∩ V))
      ≤ Metric.upperBoxDim (K ∩ V) := iInf₂_le_of_le V hV_open (iInf_le_of_le hKV_ne le_rfl)
    _ ≤ Metric.upperBoxDim (closure (A n)) := Metric.upperBoxDim_mono hKV_sub
    _ = Metric.upperBoxDim (A n) := Metric.upperBoxDim_closure (A n)
    _ ≤ ⨆ m, Metric.upperBoxDim (A m) := le_iSup (fun m ↦ Metric.upperBoxDim (A m)) n

/-- **Tricot--Falconer Baire Category Lower Bound (closed complete version)**: if $K \subseteq X$ is
a nonempty closed subset of a complete pseudometric space, then
$\inf \{ \overline{\dim}_{\mathrm{B}}(K \cap V) : V \text{ open}, (K \cap V) \ne \emptyset \}
\le \dim_{\mathrm{P}}(K)$. -/
theorem IsClosed.iInf_upperBoxDim_inter_open_le_packingDim {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] {K : Set X} (hK : IsClosed K) (hne : K.Nonempty) :
    (⨅ (V : Set X) (_ : IsOpen V) (_ : (K ∩ V).Nonempty), Metric.upperBoxDim (K ∩ V)) ≤
      Metric.packingDim K :=
  isComplete_iInf_upperBoxDim_inter_open_le_packingDim hK.isComplete hne

/-- **Tricot--Falconer Baire Category Lower Bound (compact version)**: if $K \subseteq X$ is a
nonempty compact subset of a pseudometric space, then
$\inf \{ \overline{\dim}_{\mathrm{B}}(K \cap V) : V \text{ open}, (K \cap V) \ne \emptyset \}
\le \dim_{\mathrm{P}}(K)$. -/
theorem IsCompact.iInf_upperBoxDim_inter_open_le_packingDim {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) :
    (⨅ (V : Set X) (_ : IsOpen V) (_ : (K ∩ V).Nonempty), Metric.upperBoxDim (K ∩ V)) ≤
      Metric.packingDim K :=
  isComplete_iInf_upperBoxDim_inter_open_le_packingDim hK.isComplete hne

/-- If a closed subset $K \subseteq X$ of a complete pseudometric space satisfies
$\overline{\dim}_{\mathrm{B}}(K) \le \overline{\dim}_{\mathrm{B}}(K \cap V)$ for every open
set $V$ meeting $K$, then $\dim_{\mathrm{P}}(K) = \overline{\dim}_{\mathrm{B}}(K)$. -/
theorem IsClosed.packingDim_eq_upperBoxDim_of_forall_isOpen {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] {K : Set X} (hK : IsClosed K)
    (hV : ∀ V : Set X, IsOpen V → (K ∩ V).Nonempty →
      Metric.upperBoxDim K ≤ Metric.upperBoxDim (K ∩ V)) :
    Metric.packingDim K = Metric.upperBoxDim K := by
  by_cases hne : K.Nonempty
  · exact le_antisymm (Metric.packingDim_le_upperBoxDim K)
      ((le_iInf₂ fun V hVo ↦ le_iInf fun hKV ↦ hV V hVo hKV).trans
        (hK.iInf_upperBoxDim_inter_open_le_packingDim hne))
  · rw [not_nonempty_iff_eq_empty.mp hne, Metric.packingDim_empty, Metric.upperBoxDim_empty]

/-- **Falconer's Compact Packing--Box Regularity Criterion**: if $K \subseteq X$ is a compact subset
of a pseudometric space satisfying $\overline{\dim}_{\mathrm{B}}(K) \le
\overline{\dim}_{\mathrm{B}}(K \cap V)$ for every open set $V$ meeting $K$, then
$\dim_{\mathrm{P}}(K) = \overline{\dim}_{\mathrm{B}}(K)$. -/
theorem IsCompact.packingDim_eq_upperBoxDim_of_forall_isOpen {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K)
    (hV : ∀ V : Set X, IsOpen V → (K ∩ V).Nonempty →
      Metric.upperBoxDim K ≤ Metric.upperBoxDim (K ∩ V)) :
    Metric.packingDim K = Metric.upperBoxDim K := by
  by_cases hne : K.Nonempty
  · exact le_antisymm (Metric.packingDim_le_upperBoxDim K)
      ((le_iInf₂ fun V hVo ↦ le_iInf fun hKV ↦ hV V hVo hKV).trans
        (hK.iInf_upperBoxDim_inter_open_le_packingDim hne))
  · rw [not_nonempty_iff_eq_empty.mp hne, Metric.packingDim_empty, Metric.upperBoxDim_empty]

end BairePackingBox

/-! ### Larman's Inequality ($\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(K)$) -/

section LarmanInequality

private lemma choose_cantor_params {c s t : ℝ≥0} (hc : 0 < c) (hts : t < s) :
    ∃ (ε : ℝ≥0) (M : ℕ), 0 < ε ∧ (ε : ℝ) < 1 / 4 ∧ 2 ≤ M ∧
      M = ⌈((c * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊ ∧
      (1 : ℝ) ≤ (M : ℝ) * ((ε : ℝ) / 5) ^ (t : ℝ) := by
  have hdiff_pos : 0 < (s : ℝ) - (t : ℝ) := sub_pos.mpr hts
  have htend :
      Tendsto (fun n : ℕ ↦ ((c : ℝ) / (5 : ℝ) ^ (t : ℝ)) * (n + 5 : ℝ) ^ ((s : ℝ) - (t : ℝ)))
        atTop atTop :=
    ((tendsto_rpow_atTop hdiff_pos).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul_atTop
      (div_pos (NNReal.coe_pos.mpr hc) (Real.rpow_pos_of_pos (by norm_num) _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_ge_atTop 2)
  let ε : ℝ≥0 := ((N + 5 : ℕ) : ℝ≥0)⁻¹
  have hN5_pos : (0 : ℝ) < N + 5 := by positivity
  have hε_pos : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hε_lt : (ε : ℝ) < 1 / 4 := by
    rw [NNReal.coe_inv, NNReal.coe_natCast, one_div]
    exact inv_strictAnti₀ (by positivity) (by norm_cast; omega)
  let M : ℕ := ⌈((c * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ)⌉₊
  have hprod : 2 ≤ (c : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) * ((ε : ℝ) / 5) ^ (t : ℝ) := by
    have hε_coe : (ε : ℝ) = (N + 5 : ℝ)⁻¹ := by simp [ε]
    rw [hε_coe, inv_inv]
    calc
      (2 : ℝ) ≤ ((c : ℝ) / (5 : ℝ) ^ (t : ℝ)) * (N + 5 : ℝ) ^ ((s : ℝ) - (t : ℝ)) := hN N le_rfl
      _ = (c : ℝ) * (N + 5 : ℝ) ^ (s : ℝ) * ((N + 5 : ℝ)⁻¹ / 5) ^ (t : ℝ) := by
          rw [Real.div_rpow (inv_nonneg.mpr hN5_pos.le) (by norm_num),
            Real.inv_rpow hN5_pos.le, Real.rpow_sub hN5_pos, div_eq_mul_inv]; ring
  have hc_ge2 : 2 ≤ (c : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) := hprod.trans (mul_le_of_le_one_right
    (by positivity) (Real.rpow_le_one (by positivity) (by linarith) (NNReal.coe_nonneg t)))
  have hM_ge2 : 2 ≤ M := by
    have hgt1 : 1 < ((c * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) := by push_cast; linarith
    exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using hgt1))
  have hM_ge_c : ((c * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) ≤ M := Nat.le_ceil _
  have hM_prod : 1 ≤ (M : ℝ) * ((ε : ℝ) / 5) ^ (t : ℝ) := by
    have h1 : (c : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) ≤ M := by simpa using hM_ge_c
    have h2 : (c : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) * ((ε : ℝ) / 5) ^ (t : ℝ) ≤
        (M : ℝ) * ((ε : ℝ) / 5) ^ (t : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)
    linarith
  exact ⟨ε, M, hε_pos, hε_lt, hM_ge2, rfl, hM_prod⟩

private lemma fin_prefix_counting {I : Finset ℕ} {M : ℕ} (hM : 0 < M)
    {m : ℕ → ℕ} {c_prefix : ∀ n ∈ I, ℕ → Fin M}
    (hcov : ∀ σ : Fin (I.sup m) → Fin M,
      ∃ n ∈ I, ∃ hn : n ∈ I, ∀ j (hj : j < m n),
        σ ⟨j, lt_of_lt_of_le hj (Finset.le_sup hn)⟩ = c_prefix n hn j) :
    1 ≤ ∑ n ∈ I, (M : ℝ)⁻¹ ^ m n := by
  let N : ℕ := I.sup m
  let S (n : ℕ) : Finset (Fin N → Fin M) :=
    if hn : n ∈ I then
      Finset.univ.filter fun σ ↦
        ∀ j : Fin (m n), σ ⟨j, lt_of_lt_of_le j.isLt (Finset.le_sup hn)⟩ = c_prefix n hn j.val
    else ∅
  have huniv : (Finset.univ : Finset (Fin N → Fin M)) ⊆ I.biUnion S := by
    intro σ _
    obtain ⟨n, hn, _, hσ⟩ := hcov σ
    refine Finset.mem_biUnion.mpr ⟨n, hn, ?_⟩
    simp only [S, hn, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j ↦ hσ j.val j.isLt
  have hcard_S : ∀ n ∈ I, (S n).card ≤ M ^ (N - m n) := by
    intro n hn
    have hmn : m n ≤ N := Finset.le_sup hn
    let f : {σ : Fin N → Fin M // σ ∈ S n} → (Fin (N - m n) → Fin M) :=
      fun σ k ↦ σ.val ⟨m n + k.val, by omega⟩
    have hf_inj : Function.Injective f := fun σ₁ σ₂ h12 ↦ Subtype.ext (funext fun i ↦ by
      by_cases hi : i.val < m n
      · have hσ₁ := σ₁.property; have hσ₂ := σ₂.property
        simp only [S, hn, dite_true, Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
        exact (hσ₁ ⟨i.val, hi⟩).trans (hσ₂ ⟨i.val, hi⟩).symm
      · have h12k := congrFun h12 ⟨i.val - m n, by omega⟩
        have hidx : (⟨m n + (i.val - m n), by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
        dsimp [f] at h12k; rwa [hidx] at h12k)
    rw [← Fintype.card_coe (S n)]
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
  have hMN_le : M ^ N ≤ ∑ n ∈ I, M ^ (N - m n) := calc
    M ^ N = (Finset.univ : Finset (Fin N → Fin M)).card := by
        simp [Finset.card_univ, Fintype.card_fin]
    _ ≤ (I.biUnion S).card := Finset.card_le_card huniv
    _ ≤ ∑ n ∈ I, (S n).card := Finset.card_biUnion_le
    _ ≤ ∑ n ∈ I, M ^ (N - m n) := Finset.sum_le_sum hcard_S
  have hM_pos_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMN_pos : (0 : ℝ) < (M : ℝ) ^ N := pow_pos hM_pos_real N
  have hMN_real : (M : ℝ) ^ N ≤ ∑ n ∈ I, (M : ℝ) ^ (N - m n) := by exact_mod_cast hMN_le
  rw [← div_self hMN_pos.ne']
  calc
    (M : ℝ) ^ N / (M : ℝ) ^ N ≤ (∑ n ∈ I, (M : ℝ) ^ (N - m n)) / (M : ℝ) ^ N :=
      div_le_div_of_nonneg_right hMN_real hMN_pos.le
    _ = ∑ n ∈ I, (M : ℝ) ^ (N - m n) / (M : ℝ) ^ N := Finset.sum_div _ _ _
    _ = ∑ n ∈ I, (M : ℝ)⁻¹ ^ m n := Finset.sum_congr rfl fun n hn ↦ by
        have hpow : (M : ℝ) ^ N = (M : ℝ) ^ (N - m n) * (M : ℝ) ^ m n := by
          rw [← pow_add, Nat.sub_add_cancel (Finset.le_sup hn)]
        rw [hpow, div_mul_cancel_left₀ (pow_pos hM_pos_real _).ne', inv_pow]

private lemma exists_cantor_map_of_hasLowerDimScaling {X : Type*} [MetricSpace X] {K : Set X}
    (hKc : IsComplete K) (hne : K.Nonempty) {c s t : ℝ≥0} (hts : t < s)
    (hlow : Metric.HasLowerDimScaling c s K) :
    ∃ (M : ℕ) (α : ℝ) (g : (ℕ → Fin M) → X),
      0 < M ∧ 0 < α ∧ α < 1 / 20 ∧ 1 ≤ (M : ℝ) * α ^ (t : ℝ) ∧
      (∀ σ, g σ ∈ K) ∧ Continuous g ∧
      (∀ {σ τ : ℕ → Fin M} {k : ℕ},
        (∀ j < k, σ j = τ j) → σ k ≠ τ k → (1 / 2 : ℝ) * α ^ (k + 1) < dist (g σ) (g τ)) := by
  obtain ⟨ε, M, hε_pos, hε_lt, _, hM_eq, hM_prod⟩ := choose_cantor_params hlow.2.1 hts
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by
    have : (1 : ℝ) ≤ 0 := by simpa [h0] using hM_prod
    linarith
  let α : ℝ := (ε : ℝ) / 5
  let r₀ : ℝ := 1 / 2
  have hα_pos : 0 < α := div_pos hε_pos (by norm_num)
  have hα_lt : α < 1 / 20 := by dsimp [α]; linarith
  have hα_lt1 : α < 1 := by linarith
  have hε_lt1 : ε < 1 := by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; linarith
  let ρ : ℕ → ℝ≥0 := fun k ↦ (1 / 2 : ℝ≥0) * (ε / 5) ^ k
  have hρ_coe : ∀ k, (ρ k : ℝ) = r₀ * α ^ k := fun k ↦ by simp [ρ, r₀, α, NNReal.coe_pow]
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ by rw [← NNReal.coe_pos, hρ_coe]; positivity
  have hρ_lt1 : ∀ k, ρ k < 1 := fun k ↦ by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, hρ_coe]
    have hpow_le : α ^ k ≤ 1 := pow_le_one₀ hα_pos.le hα_lt1.le
    dsimp [r₀]; linarith
  have hstep : ∀ (k : ℕ) (p : ↥K), ∃ f : Fin M → ↥K, Function.Injective f ∧
      (∀ i, dist (f i : X) p.val < r₀ * α ^ k) ∧
      (∀ i j, i ≠ j → (ε : ℝ) * (r₀ * α ^ k) < dist (f i : X) (f j : X)) := by
    intro k p
    obtain ⟨P, hPK, hP_sep, hP_card⟩ := hlow.exists_separated_subset p.property hε_pos hε_lt1
      (hρ_pos k) (hρ_lt1 k)
    have hM_le_card : M ≤ P.card := by
      rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        NNReal.coe_natCast] at hP_card
      rw [hM_eq]; exact Nat.ceil_le.mpr (by simpa using hP_card)
    let e : Fin P.card ≃ P := (Finset.equivFin P).symm
    let idx : Fin M → P := fun i ↦ e (Fin.castLE hM_le_card i)
    have hidx_inj : Function.Injective idx := e.injective.comp (Fin.castLE_injective hM_le_card)
    refine ⟨fun i ↦ ⟨(idx i).val, (hPK (idx i).property).1⟩,
      fun i j hij ↦ hidx_inj (Subtype.ext (congrArg (Subtype.val : ↥K → X) hij)),
      fun i ↦ hρ_coe k ▸ Metric.mem_ball.mp (hPK (idx i).property).2, fun i j hij ↦ ?_⟩
    have hne_P : (idx i).val ≠ (idx j).val := fun hval ↦ hij (hidx_inj (Subtype.ext hval))
    have hsep := hP_sep (idx i).property (idx j).property hne_P
    dsimp only at hsep
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), hρ_coe k] at hsep
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne_P)).mp hsep
  choose branchStep _ hbranch_ball hbranch_sep using hstep
  obtain ⟨x₀, hx₀⟩ := hne
  let tree : (ℕ → Fin M) → ℕ → ↥K := fun σ k ↦
    Nat.rec ⟨x₀, hx₀⟩ (fun j p ↦ branchStep j p (σ j)) k
  have htree_prefix : ∀ {σ τ : ℕ → Fin M} {k : ℕ},
      (∀ j < k, σ j = τ j) → tree σ k = tree τ k := fun {σ τ k} hst ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_eq : tree σ k = tree τ k := ih fun j hj ↦ hst j (Nat.lt_succ_of_lt hj)
      have hσk : σ k = τ k := hst k (Nat.lt_succ_self k)
      change branchStep k (tree σ k) (σ k) = branchStep k (tree τ k) (τ k)
      rw [hk_eq, hσk]
  have htree_step : ∀ (σ : ℕ → Fin M) (n : ℕ),
      dist (tree σ n) (tree σ (n + 1)) ≤ r₀ * α ^ n := fun σ n ↦ by
    rw [Subtype.dist_eq, dist_comm]; exact (hbranch_ball n (tree σ n) (σ n)).le
  have : CompleteSpace ↥K := hKc.completeSpace_coe
  choose gK hgK using fun σ : ℕ → Fin M ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric α r₀ hα_lt1 (htree_step σ))
  let g : (ℕ → Fin M) → X := fun σ ↦ (gK σ).val
  have hg_tail : ∀ (σ : ℕ → Fin M) (k : ℕ),
      dist (tree σ k).val (g σ) ≤ r₀ * α ^ k / (1 - α) := fun σ k ↦ by
    have htail : dist (tree σ k) (gK σ) ≤ r₀ * α ^ k / (1 - α) :=
      dist_le_of_le_geometric_of_tendsto α r₀ hα_lt1 (htree_step σ) (hgK σ) k
    rw [Subtype.dist_eq] at htail; exact htail
  refine ⟨M, α, g, hM_pos, hα_pos, hα_lt, hM_prod, fun σ ↦ (gK σ).property, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro σ
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro η hη
    have h4_lim : Tendsto (fun k : ℕ ↦ 4 * r₀ * α ^ k) atTop (𝓝 0) := by
      simpa [mul_assoc] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt1).const_mul (4 * r₀)
    obtain ⟨k, hk⟩ := (h4_lim.eventually (gt_mem_nhds hη)).exists
    let U : Set (ℕ → Fin M) := ⋂ j : Fin k, (fun τ : ℕ → Fin M ↦ τ j.val) ⁻¹' {σ j.val}
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun j ↦ (isOpen_discrete _).preimage (continuous_apply j.val)
    have hσ_mem : σ ∈ U := by simp [U]
    refine eventually_nhds_iff.mpr ⟨U, fun τ hτ ↦ ?_, hU_open, hσ_mem⟩
    have htk : tree τ k = tree σ k := htree_prefix fun j hj ↦ by
      simpa using mem_iInter.mp hτ ⟨j, hj⟩
    have htσ := hg_tail σ k
    have htτ := hg_tail τ k
    rw [htk] at htτ
    have htri := dist_triangle (g τ) (tree σ k).val (g σ)
    rw [dist_comm (g τ) (tree σ k).val] at htri
    have h2_lt : 2 * (r₀ * α ^ k / (1 - α)) < 4 * r₀ * α ^ k := by
      have hnum_pos : 0 < r₀ * α ^ k := by positivity
      rw [mul_div_assoc', mul_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    calc
      dist (g τ) (g σ) ≤ dist (tree σ k).val (g τ) + dist (tree σ k).val (g σ) := htri
      _ ≤ r₀ * α ^ k / (1 - α) + r₀ * α ^ k / (1 - α) := add_le_add htτ htσ
      _ = 2 * (r₀ * α ^ k / (1 - α)) := (two_mul _).symm
      _ < 4 * r₀ * α ^ k := h2_lt
      _ < η := hk
  · intro σ τ k hpref hdiff
    have hk_eq : tree σ k = tree τ k := htree_prefix hpref
    have hstep_sep : (ε : ℝ) * (r₀ * α ^ k) <
        dist (tree σ (k + 1)).val (tree τ (k + 1)).val := by
      have h1 : (tree σ (k + 1)).val = (branchStep k (tree σ k) (σ k)).val := rfl
      have h2 : (tree τ (k + 1)).val = (branchStep k (tree σ k) (τ k)).val := by
        change (branchStep k (tree τ k) (τ k)).val = _
        rw [hk_eq]
      rw [h1, h2]
      exact hbranch_sep k (tree σ k) (σ k) (τ k) hdiff
    have htσ := hg_tail σ (k + 1)
    have htτ := hg_tail τ (k + 1)
    have htri1 := dist_triangle (tree σ (k + 1)).val (g σ) (tree τ (k + 1)).val
    have htri2 := dist_triangle (g σ) (g τ) (tree τ (k + 1)).val
    rw [dist_comm (g τ) (tree τ (k + 1)).val] at htri2
    have h_up : dist (tree σ (k + 1)).val (tree τ (k + 1)).val ≤
        dist (g σ) (g τ) + 2 * (r₀ * α ^ (k + 1) / (1 - α)) := calc
      dist (tree σ (k + 1)).val (tree τ (k + 1)).val
        ≤ dist (tree σ (k + 1)).val (g σ) + dist (g σ) (tree τ (k + 1)).val := htri1
      _ ≤ dist (tree σ (k + 1)).val (g σ) + (dist (g σ) (g τ) + dist (tree τ (k + 1)).val (g τ)) :=
          add_le_add le_rfl htri2
      _ ≤ r₀ * α ^ (k + 1) / (1 - α) + (dist (g σ) (g τ) + r₀ * α ^ (k + 1) / (1 - α)) :=
          add_le_add htσ (add_le_add le_rfl htτ)
      _ = dist (g σ) (g τ) + 2 * (r₀ * α ^ (k + 1) / (1 - α)) := by ring
    have hε_eq : (ε : ℝ) * (r₀ * α ^ k) = 5 * (r₀ * α ^ (k + 1)) := by
      dsimp [α]; rw [pow_succ]; ring
    have hdiv_lt : 2 * (r₀ * α ^ (k + 1) / (1 - α)) < 4 * (r₀ * α ^ (k + 1)) := by
      have hnum_pos : 0 < r₀ * α ^ (k + 1) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    dsimp only [r₀] at *; linarith

private lemma exists_thickening_radii_rpow {d η B : ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hη : 0 < η) (hB : 0 < B) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ (ρ : ℝ) ≤ B ∧ (d + 2 * (ρ : ℝ)) ^ t ≤ d ^ t + η := by
  have hcont : ContinuousAt (fun x : ℝ ↦ (d + 2 * x) ^ t) 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr ht).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη
  let ρ_real : ℝ := min (δ / 2) B
  have hρ_pos : 0 < ρ_real := lt_min (half_pos hδ_pos) hB
  refine ⟨Real.toNNReal ρ_real, Real.toNNReal_pos.mpr hρ_pos, ?_, ?_⟩
  · rw [Real.coe_toNNReal _ hρ_pos.le]; exact min_le_right _ _
  · rw [Real.coe_toNNReal _ hρ_pos.le]
    have hdist := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    rw [mul_zero, add_zero, Real.dist_eq, abs_lt] at hdist; linarith [hdist.2]

private lemma hausdorffMeasure_ge_of_cantor_map {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} {M : ℕ} {α : ℝ} {t : ℝ≥0}
    (hM_pos : 0 < M) (hα_pos : 0 < α) (hα_lt1 : α < 1) (ht_pos : 0 < t)
    (hM_prod : 1 ≤ (M : ℝ) * α ^ (t : ℝ)) {g : (ℕ → Fin M) → X}
    (hg_mem : ∀ σ, g σ ∈ K) (hg_cont : Continuous g)
    (hg_sep : ∀ {σ τ : ℕ → Fin M} {k : ℕ},
      (∀ j < k, σ j = τ j) → σ k ≠ τ k → (1 / 2 : ℝ) * α ^ (k + 1) < dist (g σ) (g τ)) :
    ENNReal.ofReal (((1 / 2 : ℝ) * α) ^ (t : ℝ) / 2) ≤ μH[(t : ℝ)] K := by
  classical
  let r₀ : ℝ := 1 / 2
  let C₀ : ℝ := (r₀ * α) ^ (t : ℝ)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (mul_pos (by norm_num) hα_pos) _
  have ht_real_pos : (0 : ℝ) < (t : ℝ) := ht_pos
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (ENNReal.ofReal (r₀ * α / 2))
    (ENNReal.ofReal_pos.mpr (by positivity)) (le_iInf₂ fun u hKu ↦ le_iInf fun hu_diam ↦ ?_)
  by_contra! hsum_lt
  let d : ℕ → ℝ := fun n ↦ (Metric.ediam (u n)).toReal
  have hd_nonneg : ∀ n, 0 ≤ d n := fun _ ↦ ENNReal.toReal_nonneg
  have hd_le : ∀ n, d n ≤ r₀ * α / 2 := fun n ↦
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hu_diam n)
  have hρ_ex : ∀ n : ℕ, ∃ ρn : ℝ≥0, 0 < ρn ∧ (ρn : ℝ) ≤ r₀ * α / 8 ∧
      (d n + 2 * (ρn : ℝ)) ^ (t : ℝ) ≤ (d n) ^ (t : ℝ) + (C₀ / 2) * (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ exists_thickening_radii_rpow ht_real_pos.le (by positivity) (by positivity)
  choose ρn hρn_pos hρn_le hρn_pow using hρ_ex
  let U : ℕ → Set X := fun n ↦ Metric.thickening (ρn n : ℝ) (u n)
  have hU_cov : (univ : Set (ℕ → Fin M)) ⊆ ⋃ n, g ⁻¹' U n := fun σ _ ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hKu (hg_mem σ))
    exact mem_iUnion.mpr ⟨n, Metric.self_subset_thickening (NNReal.coe_pos.mpr (hρn_pos n)) _ hn⟩
  obtain ⟨I₀, hI₀⟩ := isCompact_univ.elim_finite_subcover (fun n ↦ g ⁻¹' U n)
    (fun _ ↦ Metric.isOpen_thickening.preimage hg_cont) hU_cov
  let I : Finset ℕ := I₀.filter fun n ↦ (g ⁻¹' U n).Nonempty
  have hI_cov : (univ : Set (ℕ → Fin M)) ⊆ ⋃ n ∈ I, g ⁻¹' U n := fun σ hσ ↦ by
    obtain ⟨n, hnI₀, hnσ⟩ := mem_iUnion₂.mp (hI₀ hσ)
    exact mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr ⟨hnI₀, ⟨σ, hnσ⟩⟩, hnσ⟩
  let D : ℕ → ℝ := fun n ↦ d n + 2 * (ρn n : ℝ)
  have hD_pos : ∀ n, 0 < D n := fun n ↦ by
    dsimp [D]; linarith [hd_nonneg n, NNReal.coe_pos.mpr (hρn_pos n)]
  have hD_lt : ∀ n, D n < r₀ * α := fun n ↦ by
    have h1 := hd_le n
    have h2 := hρn_le n
    dsimp [D, r₀] at h1 h2 ⊢
    linarith
  have hediam_U : ∀ n, Metric.ediam (U n) ≤ ENNReal.ofReal (D n) := fun n ↦ by
    refine (Metric.ediam_thickening_le (ρn n)).trans_eq ?_
    have hed_ne : Metric.ediam (u n) ≠ ⊤ := ((hu_diam n).trans_lt ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.ofReal_toReal hed_ne, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (hd_nonneg n) (by positivity)]
  have hm_ex : ∀ n, ∃ k : ℕ, 1 ≤ k ∧ r₀ * α ^ (k + 1) ≤ D n ∧ D n < r₀ * α ^ k := fun n ↦ by
    have hlim : Tendsto (fun k : ℕ ↦ r₀ * α ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt1).const_mul r₀
    have hex : ∃ k : ℕ, r₀ * α ^ k ≤ D n :=
      let ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (hD_pos n))).exists; ⟨k, hk.le⟩
    let k₀ : ℕ := Nat.find hex
    have hk₀_le : r₀ * α ^ k₀ ≤ D n := Nat.find_spec hex
    have hk₀_ge2 : 2 ≤ k₀ := by
      by_contra! hlt2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt2) with hk0 | hk1
      · rw [hk0, pow_zero, mul_one] at hk₀_le
        have hα1 : r₀ * α ≤ r₀ := mul_le_of_le_one_right (by norm_num) hα_lt1.le
        linarith [hD_lt n]
      · rw [hk1, pow_one] at hk₀_le; linarith [hD_lt n]
    refine ⟨k₀ - 1, by omega, ?_, ?_⟩
    · rw [Nat.sub_add_cancel (by omega)]; exact hk₀_le
    · exact not_le.mp (Nat.find_min hex (Nat.sub_lt (by omega) Nat.zero_lt_one))
  choose m hm_ge1 hm_le hm_gt using hm_ex
  choose c_seq hc_seq using fun n (hn : n ∈ I) ↦
    (Finset.mem_filter.mp (show n ∈ I₀.filter _ from hn)).2
  have hcount_le : 1 ≤ ∑ n ∈ I, (M : ℝ)⁻¹ ^ m n := by
    refine fin_prefix_counting hM_pos (m := m) (c_prefix := fun n hn ↦ c_seq n hn) fun σ ↦ ?_
    let σ' : ℕ → Fin M := fun j ↦ if hj : j < I.sup m then σ ⟨j, hj⟩ else ⟨0, hM_pos⟩
    obtain ⟨n, hnI, hσ'_mem⟩ := mem_iUnion₂.mp (hI_cov (mem_univ σ'))
    refine ⟨n, hnI, hnI, fun j hj ↦ ?_⟩
    have hj_sup : j < I.sup m := lt_of_lt_of_le hj (Finset.le_sup hnI)
    have hσ'_j : σ' j = σ ⟨j, hj_sup⟩ := by dsimp [σ']; split_ifs; rfl
    rw [← hσ'_j]; by_contra hne_j
    have hex_diff : ∃ k, σ' k ≠ c_seq n hnI k := ⟨j, hne_j⟩
    let k : ℕ := Nat.find hex_diff
    have hk_lt : k < m n := lt_of_le_of_lt (Nat.find_le hne_j) hj
    have hdist_gt : r₀ * α ^ (k + 1) < dist (g σ') (g (c_seq n hnI)) :=
      hg_sep (fun i hi ↦ not_ne_iff.mp (Nat.find_min hex_diff hi)) (Nat.find_spec hex_diff)
    have hdist_le : dist (g σ') (g (c_seq n hnI)) ≤ D n := by
      have hed := Metric.edist_le_ediam_of_mem (Set.mem_preimage.mp hσ'_mem)
        (Set.mem_preimage.mp (hc_seq n hnI))
      rw [edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (hD_pos n).le).mp (hed.trans (hediam_U n))
    have hpow_mono : r₀ * α ^ (m n) ≤ r₀ * α ^ (k + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα_pos.le hα_lt1.le (by omega))
        (by norm_num : (0 : ℝ) ≤ r₀)
    linarith [hm_gt n]
  have hM_inv_le : (M : ℝ)⁻¹ ≤ α ^ (t : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hM_pos), mul_comm]; exact hM_prod
  have hC₀_le_D : C₀ ≤ ∑ n ∈ I, (D n) ^ (t : ℝ) := calc
    C₀ = C₀ * 1 := (mul_one C₀).symm
    _ ≤ C₀ * ∑ n ∈ I, (M : ℝ)⁻¹ ^ m n := mul_le_mul_of_nonneg_left hcount_le hC₀_pos.le
    _ = ∑ n ∈ I, C₀ * (M : ℝ)⁻¹ ^ m n := Finset.mul_sum _ _ _
    _ ≤ ∑ n ∈ I, C₀ * (α ^ (t : ℝ)) ^ m n := Finset.sum_le_sum fun n _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM_inv_le (m n)) hC₀_pos.le
    _ = ∑ n ∈ I, (r₀ * α ^ (m n + 1)) ^ (t : ℝ) := Finset.sum_congr rfl fun n _ ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le, mul_comm (t : ℝ) (m n : ℝ),
          Real.rpow_mul hα_pos.le, Real.rpow_natCast]
        dsimp [C₀]
        rw [← Real.mul_rpow (by positivity) (pow_nonneg hα_pos.le _), pow_succ', mul_assoc]
    _ ≤ ∑ n ∈ I, (D n) ^ (t : ℝ) := Finset.sum_le_sum fun n _ ↦
        Real.rpow_le_rpow (by positivity) (hm_le n) ht_real_pos.le
  have hsum_tail : (∑ n ∈ I, (C₀ / 2) * (1 / 2 : ℝ) ^ (n + 1)) ≤ C₀ / 2 := by
    rw [← Finset.mul_sum]
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 1)
    have htsum_eq : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
      have h0 : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      simp_rw [pow_succ']; rw [tsum_mul_left, h0]; norm_num
    exact mul_le_of_le_one_right (by positivity)
      ((hgeom.sum_le_tsum I fun _ _ ↦ by positivity).trans_eq htsum_eq)
  have hsum_real_lt : (∑ n ∈ I, (d n) ^ (t : ℝ)) < C₀ / 2 := by
    have hu_ne : ∀ n ∈ I, (u n).Nonempty := fun n hn ↦ by
      obtain ⟨σ, hσ⟩ := (Finset.mem_filter.mp (show n ∈ I₀.filter _ from hn)).2
      exact (Metric.thickening_nonempty_iff_of_pos (NNReal.coe_pos.mpr (hρn_pos n))).mp ⟨g σ, hσ⟩
    have hterm_eq : ∀ n ∈ I, ENNReal.ofReal ((d n) ^ (t : ℝ)) =
        ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (t : ℝ) := fun n hn ↦ by
      rw [iSup_pos (hu_ne n hn)]
      have hed_ne : Metric.ediam (u n) ≠ ⊤ := ((hu_diam n).trans_lt ENNReal.ofReal_lt_top).ne
      rw [← ENNReal.ofReal_toReal hed_ne, ENNReal.ofReal_rpow_of_nonneg (hd_nonneg n)
        ht_real_pos.le]
    have hI_le : (∑ n ∈ I, ENNReal.ofReal ((d n) ^ (t : ℝ))) ≤
        ∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (t : ℝ) :=
      (Finset.sum_congr rfl hterm_eq).trans_le (sum_le_tsum I)
    have hlt_enn := hI_le.trans_lt hsum_lt
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (hd_nonneg _) _] at hlt_enn
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt_enn
  have hcontra : C₀ < C₀ := calc
    C₀ ≤ ∑ n ∈ I, (D n) ^ (t : ℝ) := hC₀_le_D
    _ ≤ ∑ n ∈ I, ((d n) ^ (t : ℝ) + (C₀ / 2) * (1 / 2 : ℝ) ^ (n + 1)) :=
        Finset.sum_le_sum fun n _ ↦ hρn_pow n
    _ = (∑ n ∈ I, (d n) ^ (t : ℝ)) + ∑ n ∈ I, (C₀ / 2) * (1 / 2 : ℝ) ^ (n + 1) :=
        Finset.sum_add_distrib
    _ < C₀ / 2 + C₀ / 2 := add_lt_add_of_lt_of_le hsum_real_lt hsum_tail
    _ = C₀ := add_halves C₀
  exact lt_irrefl C₀ hcontra

private lemma isComplete_lowerDim_le_dimH {X : Type*} [MetricSpace X] {K : Set X}
    (hKc : IsComplete K) (hne : K.Nonempty) :
    Metric.lowerDim K ≤ dimH K := by
  borelize X
  by_contra! hlt
  obtain ⟨t, hdim_lt, ht_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have ht_pos : 0 < t := pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdim_lt
  obtain ⟨s, hts_enn, c, hlow⟩ := Metric.exists_hasLowerDimScaling_of_lt_lowerDim ht_lt
  have hts : t < s := by exact_mod_cast hts_enn
  obtain ⟨M, α, g, hM_pos, hα_pos, hα_lt, hM_prod, hg_mem, hg_cont, hg_sep⟩ :=
    exists_cantor_map_of_hasLowerDimScaling hKc hne hts hlow
  have hH_ge := hausdorffMeasure_ge_of_cantor_map hM_pos hα_pos (by linarith) ht_pos hM_prod
    hg_mem hg_cont hg_sep
  have hH_ne0 : μH[(t : ℝ)] K ≠ 0 :=
    ((ENNReal.ofReal_pos.mpr (half_pos (Real.rpow_pos_of_pos
      (mul_pos (by norm_num) hα_pos) _))).trans_le hH_ge).ne'
  exact hdim_lt.not_ge (le_dimH_of_hausdorffMeasure_ne_zero hH_ne0)

/-- **Larman's Inequality (closed complete version)**: every nonempty closed subset $K \subseteq X$
of a complete metric space satisfies $\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(K)$. -/
theorem IsClosed.lowerDim_le_dimH {X : Type*} [MetricSpace X] [CompleteSpace X] {K : Set X}
    (hK : IsClosed K) (hne : K.Nonempty) :
    Metric.lowerDim K ≤ dimH K :=
  isComplete_lowerDim_le_dimH hK.isComplete hne

/-- **Larman's Inequality (compact version)**: every nonempty compact subset $K \subseteq X$ of a
metric space satisfies $\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(K)$. -/
theorem IsCompact.lowerDim_le_dimH {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) :
    Metric.lowerDim K ≤ dimH K :=
  isComplete_lowerDim_le_dimH hK.isComplete hne

end LarmanInequality

/-! ### Fraser's Six-Dimension Chain and Non-Closed Sharpness Witness -/

section FraserSixDimChain

/-- **Fraser's Six-Dimension Hierarchy Chain**: for any nonempty compact subset $K \subseteq X$ of
a metric space,
$\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(K) \le \underline{\dim}_{\mathrm{B}}(K) \le
\overline{\dim}_{\mathrm{B}}(K) \le \dim_{\mathrm{A}}(K)$ and
$\dim_{\mathrm{H}}(K) \le \dim_{\mathrm{P}}(K) \le \overline{\dim}_{\mathrm{B}}(K)$. -/
theorem IsCompact.fractal_dimension_chain {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) :
    Metric.lowerDim K ≤ dimH K ∧
      dimH K ≤ Metric.lowerBoxDim K ∧
      dimH K ≤ Metric.packingDim K ∧
      Metric.lowerBoxDim K ≤ Metric.upperBoxDim K ∧
      Metric.packingDim K ≤ Metric.upperBoxDim K ∧
      Metric.upperBoxDim K ≤ Metric.assouadDim K :=
  ⟨hK.lowerDim_le_dimH hne,
    Metric.dimH_le_lowerBoxDim K,
    Metric.dimH_le_packingDim K,
    Metric.lowerBoxDim_le_upperBoxDim K,
    Metric.packingDim_le_upperBoxDim K,
    hK.isBounded.upperBoxDim_le_assouadDim⟩

/-- **Fraser's Six-Dimension Chain (min/max formulation)**: for any nonempty compact subset
$K \subseteq X$ of a metric space,
$\dim_{\mathrm{L}}(K) \le \dim_{\mathrm{H}}(K) \le
\min\{\underline{\dim}_{\mathrm{B}}(K), \dim_{\mathrm{P}}(K)\} \le
\max\{\underline{\dim}_{\mathrm{B}}(K), \dim_{\mathrm{P}}(K)\} \le
\overline{\dim}_{\mathrm{B}}(K) \le \dim_{\mathrm{A}}(K)$. -/
theorem IsCompact.fractal_dimension_min_max_chain {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) :
    Metric.lowerDim K ≤ dimH K ∧
      dimH K ≤ min (Metric.lowerBoxDim K) (Metric.packingDim K) ∧
      min (Metric.lowerBoxDim K) (Metric.packingDim K) ≤
        max (Metric.lowerBoxDim K) (Metric.packingDim K) ∧
      max (Metric.lowerBoxDim K) (Metric.packingDim K) ≤ Metric.upperBoxDim K ∧
      Metric.upperBoxDim K ≤ Metric.assouadDim K :=
  ⟨hK.lowerDim_le_dimH hne,
    le_min (Metric.dimH_le_lowerBoxDim K) (Metric.dimH_le_packingDim K),
    min_le_max,
    max_le (Metric.lowerBoxDim_le_upperBoxDim K) (Metric.packingDim_le_upperBoxDim K),
    hK.isBounded.upperBoxDim_le_assouadDim⟩

/-- **Fraser's Six-Dimension Hierarchy Chain (closed bounded complete version)**: for any nonempty
closed bounded subset $K \subseteq X$ of a complete metric space, all six fractal dimensions
satisfy the full hierarchy chain. -/
theorem IsClosed.fractal_dimension_chain {X : Type*} [MetricSpace X] [CompleteSpace X]
    {K : Set X} (hK : IsClosed K) (hne : K.Nonempty) (hbdd : Bornology.IsBounded K) :
    Metric.lowerDim K ≤ dimH K ∧
      dimH K ≤ Metric.lowerBoxDim K ∧
      dimH K ≤ Metric.packingDim K ∧
      Metric.lowerBoxDim K ≤ Metric.upperBoxDim K ∧
      Metric.packingDim K ≤ Metric.upperBoxDim K ∧
      Metric.upperBoxDim K ≤ Metric.assouadDim K :=
  ⟨hK.lowerDim_le_dimH hne,
    Metric.dimH_le_lowerBoxDim K,
    Metric.dimH_le_packingDim K,
    Metric.lowerBoxDim_le_upperBoxDim K,
    Metric.packingDim_le_upperBoxDim K,
    hbdd.upperBoxDim_le_assouadDim⟩

/-- Sharpness witness for Larman's inequality on non-closed sets: the countable dense subset
$E = \mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$ satisfies $\dim_{\mathrm{H}}(E) = 0$ and
$\dim_{\mathrm{L}}(E) = 1$. -/
theorem Metric.dimH_and_lowerDim_rat_inter_Icc_zero_one :
    let E : Set ℝ := ((↑) '' (Set.univ : Set ℚ)) ∩ Set.Icc (0 : ℝ) 1
    dimH E = 0 ∧ Metric.lowerDim E = 1 := by
  intro E
  have hE_eq : E = {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = x} := by
    ext x; simp [E, and_comm]
  have hcl : closure E = Set.Icc (0 : ℝ) 1 := hE_eq ▸ MeasureTheory.closure_rat_Icc_zero_one
  refine ⟨((Set.countable_univ.image _).mono Set.inter_subset_left).dimH_zero, ?_⟩
  rw [← Metric.lowerDim_closure E, hcl, Metric.lowerDim_Icc_zero_one]

/-- There exists a nonempty bounded subset $E \subseteq \mathbb{R}$ (not closed) with
$\dim_{\mathrm{H}}(E) < \dim_{\mathrm{L}}(E)$. -/
theorem Metric.exists_dimH_lt_lowerDim_real :
    ∃ E : Set ℝ, E.Nonempty ∧ Bornology.IsBounded E ∧ dimH E < Metric.lowerDim E := by
  obtain ⟨hdim, hlow⟩ := Metric.dimH_and_lowerDim_rat_inter_Icc_zero_one
  refine ⟨((↑) '' (Set.univ : Set ℚ)) ∩ Set.Icc (0 : ℝ) 1,
    ⟨0, ⟨0, mem_univ _, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩,
    (Metric.isBounded_Icc (0 : ℝ) 1).subset Set.inter_subset_right, ?_⟩
  rw [hdim, hlow]; norm_num

end FraserSixDimChain

/-! ### Ahlfors--David Scale Extension, Hausdorff-Measure Transfer, and 6-Dimension Coincidence -/

namespace MeasureTheory

section AhlforsScaleAndCoincidence

/-- **Ahlfors--David scale extension**: if $\mu$ is Ahlfors $(s, c_1, c_2)$-regular on $E$ up to
scale $R_0 > 0$ and $\mu(E) < \infty$, then $\mu$ is Ahlfors $(s, c_1', c_2')$-regular on $E$ up
to any finite scale $R_1 \in (0, \infty)$. -/
theorem IsAhlforsRegularUpTo.extend_scale {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {E : Set X}
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hfin : μ E ≠ ⊤) {R₁ : ℝ≥0∞}
    (hR₁_pos : 0 < R₁) (hR₁_top : R₁ ≠ ⊤) :
    ∃ c₁' c₂' : ℝ, IsAhlforsRegularUpTo μ s c₁' c₂' R₁ E := by
  obtain ⟨r₀, -, hr₀_pos_enn, hr₀_lt⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp (lt_min h.R₀_pos hR₁_pos)
  have hr₀_pos : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀_pos_enn
  have hr₀_R₀ : ENNReal.ofReal r₀ < R₀ := (lt_min_iff.mp hr₀_lt).1
  have hr₀_R₁ : ENNReal.ofReal r₀ < R₁ := (lt_min_iff.mp hr₀_lt).2
  let R₁r : ℝ := R₁.toReal
  have hR₁r_pos : 0 < R₁r := ENNReal.toReal_pos hR₁_pos.ne' hR₁_top
  have hR₁_eq : ENNReal.ofReal R₁r = R₁ := ENNReal.ofReal_toReal hR₁_top
  have hr₀_lt_R₁r : r₀ < R₁r := (ENNReal.ofReal_lt_ofReal_iff hR₁r_pos).mp (hR₁_eq ▸ hr₀_R₁)
  let c₁' : ℝ := c₁ * (r₀ / R₁r) ^ s
  let c₂' : ℝ := max c₂ ((μ.real E + 1) / r₀ ^ s)
  have hc₁'_pos : 0 < c₁' := mul_pos h.c₁_pos (Real.rpow_pos_of_pos (div_pos hr₀_pos hR₁r_pos) s)
  have hc₂'_pos : 0 < c₂' := lt_of_lt_of_le h.c₂_pos (le_max_left _ _)
  refine ⟨c₁', c₂', h.nonneg_dim, hc₁'_pos, hc₂'_pos, hR₁_pos, fun x hx r hr hrR₁ ↦ ?_⟩
  have hr_lt_R₁r : r < R₁r := (ENNReal.ofReal_lt_ofReal_iff hR₁r_pos).mp (hR₁_eq ▸ hrR₁)
  rcases le_or_gt r r₀ with hle | hgt
  · have hrR₀ : ENNReal.ofReal r < R₀ := (ENNReal.ofReal_le_ofReal hle).trans_lt hr₀_R₀
    have hr₀_div_le1 : (r₀ / R₁r) ^ s ≤ 1 :=
      Real.rpow_le_one (div_nonneg hr₀_pos.le hR₁r_pos.le)
        ((div_le_one hR₁r_pos).mpr hr₀_lt_R₁r.le) h.nonneg_dim
    have hc₁'_le : c₁' * r ^ s ≤ c₁ * r ^ s := by
      dsimp [c₁']; rw [mul_assoc, mul_comm ((r₀ / R₁r) ^ s) (r ^ s), ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg h.c₁_pos.le (Real.rpow_nonneg hr.le s)) hr₀_div_le1
    have hc₂_le : c₂ * r ^ s ≤ c₂' * r ^ s :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le s)
    exact ⟨(ENNReal.ofReal_le_ofReal hc₁'_le).trans (h.le_measure_inter_closedBall hx hr hrR₀),
      (h.measure_inter_closedBall_le hx hr hrR₀).trans (ENNReal.ofReal_le_ofReal hc₂_le)⟩
  · have hsub_ball : E ∩ Metric.closedBall x r₀ ⊆ E ∩ Metric.closedBall x r :=
      inter_subset_inter_right E (Metric.closedBall_subset_closedBall hgt.le)
    have hc₁'_le : c₁' * r ^ s ≤ c₁ * r₀ ^ s := by
      dsimp [c₁']
      calc
        c₁ * (r₀ / R₁r) ^ s * r ^ s = c₁ * (r₀ ^ s * (r / R₁r) ^ s) := by
            rw [Real.div_rpow hr₀_pos.le hR₁r_pos.le, Real.div_rpow hr.le hR₁r_pos.le]; ring
        _ ≤ c₁ * (r₀ ^ s * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_one (div_nonneg hr.le hR₁r_pos.le)
              ((div_le_one hR₁r_pos).mpr hr_lt_R₁r.le) h.nonneg_dim)
            (Real.rpow_nonneg hr₀_pos.le s)) h.c₁_pos.le
        _ = c₁ * r₀ ^ s := by ring
    have hlow_r : ENNReal.ofReal (c₁' * r ^ s) ≤ μ (E ∩ Metric.closedBall x r) :=
      (ENNReal.ofReal_le_ofReal hc₁'_le).trans
        ((h.le_measure_inter_closedBall hx hr₀_pos hr₀_R₀).trans (measure_mono hsub_ball))
    have hr₀_pow_pos : 0 < r₀ ^ s := Real.rpow_pos_of_pos hr₀_pos s
    have hup_real : μ.real E ≤ c₂' * r ^ s := calc
      μ.real E ≤ μ.real E + 1 := le_add_of_nonneg_right zero_le_one
      _ = ((μ.real E + 1) / r₀ ^ s) * r₀ ^ s := by field_simp [hr₀_pow_pos.ne']
      _ ≤ c₂' * r₀ ^ s := mul_le_mul_of_nonneg_right (le_max_right _ _) hr₀_pow_pos.le
      _ ≤ c₂' * r ^ s := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hr₀_pos.le hgt.le h.nonneg_dim) hc₂'_pos.le
    have hup_r : μ (E ∩ Metric.closedBall x r) ≤ ENNReal.ofReal (c₂' * r ^ s) := calc
      μ (E ∩ Metric.closedBall x r) ≤ μ E := measure_mono inter_subset_left
      _ = ENNReal.ofReal (μ.real E) := by rw [measureReal_def, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal (c₂' * r ^ s) := ENNReal.ofReal_le_ofReal hup_real
    exact ⟨hlow_r, hup_r⟩

/-- Finite-measure scale extension for Ahlfors--David regular sets to any finite positive scale
$R_1 \in (0, \infty)$. -/
theorem IsAhlforsRegularUpTo.extend_scale_of_isFiniteMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    {E : Set X} (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) {R₁ : ℝ≥0∞}
    (hR₁_pos : 0 < R₁) (hR₁_top : R₁ ≠ ⊤) :
    ∃ c₁' c₂' : ℝ, IsAhlforsRegularUpTo μ s c₁' c₂' R₁ E :=
  h.extend_scale (measure_ne_top μ E) hR₁_pos hR₁_top

/-- Finite-measure scale extension for Ahlfors--David regular sets up to scale $1$. -/
theorem IsAhlforsRegularUpTo.extend_scale_one_of_isFiniteMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    {E : Set X} (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) :
    ∃ c₁' c₂' : ℝ, IsAhlforsRegularUpTo μ s c₁' c₂' 1 E :=
  h.extend_scale_of_isFiniteMeasure zero_lt_one ENNReal.one_ne_top

/-- **Hausdorff-measure transfer of Ahlfors--David regularity**: if $\mu$ is Ahlfors
$(s, c_1, c_2)$-regular on $E$ up to scale $R_0 > 0$, then the restricted $s$-dimensional Hausdorff
measure $\mathcal{H}^s \llcorner E$ is Ahlfors $(s, c_1 / c_2, c_2 \cdot 20^s / c_1)$-regular on
$E$ up to scale $R_0 / 2$. -/
theorem IsAhlforsRegularUpTo.hausdorffMeasure_restrict {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {E : Set X}
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) :
    IsAhlforsRegularUpTo ((μH[s]).restrict E) s (c₁ / c₂) (c₂ * 20 ^ s / c₁) (R₀ / 2) E := by
  have hc₁'_pos : 0 < c₁ / c₂ := div_pos h.c₁_pos h.c₂_pos
  have hc₂'_pos : 0 < c₂ * 20 ^ s / c₁ :=
    div_pos (mul_pos h.c₂_pos (Real.rpow_pos_of_pos (by norm_num) s)) h.c₁_pos
  refine ⟨h.nonneg_dim, hc₁'_pos, hc₂'_pos, ENNReal.div_pos h.R₀_pos.ne' (by norm_num),
    fun x hx r hr hrR₂ ↦ ?_⟩
  have h2r_R₀ : ENNReal.ofReal (2 * r) < R₀ := by
    rw [ENNReal.ofReal_mul zero_le_two, mul_comm, ENNReal.ofReal_ofNat]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))).mp hrR₂
  have hr_R₀ : ENNReal.ofReal r < R₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h2r_R₀
  rw [Measure.restrict_eq_self (μ := μH[s]) (s := E ∩ Metric.closedBall x r) inter_subset_left]
  refine ⟨?_, ?_⟩
  · have hle := (h.le_measure_inter_closedBall hx hr hr_R₀).trans
      (h.measure_le_hausdorffMeasure inter_subset_left)
    have hc_eq : c₁ * r ^ s = c₂ * ((c₁ / c₂) * r ^ s) := by
      have hc₂_ne : c₂ ≠ 0 := h.c₂_pos.ne'; field_simp [hc₂_ne]
    rw [hc_eq, ENNReal.ofReal_mul h.c₂_pos.le] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (zero_le : 0 ≤ ENNReal.ofReal c₂⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h.c₂_pos.le),
      inv_mul_cancel₀ h.c₂_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
    simpa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h.c₂_pos.le),
      inv_mul_cancel₀ h.c₂_pos.ne'] using hmul
  · have hball_sub : E ∩ Metric.closedBall x r ⊆ Metric.ball x (2 * r) :=
      inter_subset_right.trans (Metric.closedBall_subset_ball (by linarith))
    have hup1 := h.hausdorffMeasure_le_measure_inter_of_isOpen inter_subset_left Metric.isOpen_ball
      hball_sub
    have hup2 : μ (E ∩ Metric.ball x (2 * r)) ≤ ENNReal.ofReal (c₂ * (2 * r) ^ s) :=
      (measure_mono (inter_subset_inter_right E Metric.ball_subset_closedBall)).trans
        (h.measure_inter_closedBall_le hx (by positivity) h2r_R₀)
    have h_alg : (10 ^ s / c₁) * (c₂ * (2 * r) ^ s) = (c₂ * 20 ^ s / c₁) * r ^ s := by
      rw [Real.mul_rpow zero_le_two hr.le]
      have h20 : (20 : ℝ) ^ s = 10 ^ s * 2 ^ s := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hc₁_ne : c₁ ≠ 0 := h.c₁_pos.ne'
      rw [h20]; field_simp [hc₁_ne]
    calc
      μH[s] (E ∩ Metric.closedBall x r)
        ≤ ENNReal.ofReal (10 ^ s / c₁) * μ (E ∩ Metric.ball x (2 * r)) := hup1
      _ ≤ ENNReal.ofReal (10 ^ s / c₁) * ENNReal.ofReal (c₂ * (2 * r) ^ s) :=
          mul_le_mul_of_nonneg_left hup2 zero_le
      _ = ENNReal.ofReal ((c₂ * 20 ^ s / c₁) * r ^ s) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (by norm_num) s) h.c₁_pos.le),
            h_alg]

/-- On a nonempty compact Ahlfors $(s, c_1, c_2)$-regular set $E$, $0 < \mathcal{H}^s(E) < \infty$
and the restricted Hausdorff measure $\mathcal{H}^s \llcorner E$ is Ahlfors $s$-regular on $E$
up to scale $1$. -/
theorem IsAhlforsRegularUpTo.hausdorffMeasure_pos_lt_top_and_restrict_one_of_isCompact
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {E : Set X}
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hE : IsCompact E) (hne : E.Nonempty) :
    0 < μH[s] E ∧ μH[s] E < ⊤ ∧
      ∃ c₁' c₂' : ℝ, IsAhlforsRegularUpTo ((μH[s]).restrict E) s c₁' c₂' 1 E := by
  have hH_pos : 0 < μH[s] E := h.hausdorffMeasure_pos hne
  have hμ_fin : μ E < ⊤ := h.measure_lt_top_of_totallyBounded hE.totallyBounded
  have hH_fin : μH[s] E < ⊤ := h.hausdorffMeasure_lt_top hμ_fin.ne
  have hrest_fin : ((μH[s]).restrict E) E ≠ ⊤ := by
    rw [Measure.restrict_apply_self]; exact hH_fin.ne
  exact ⟨hH_pos, hH_fin, h.hausdorffMeasure_restrict.extend_scale hrest_fin zero_lt_one
    ENNReal.one_ne_top⟩

/-- **Ahlfors--David six-dimension coincidence**: for any nonempty bounded finite-mass Ahlfors
$(s, c_1, c_2)$-regular set $E$, all six fractal dimensions coincide with $s$. -/
theorem IsAhlforsRegularUpTo.six_dimensions_eq {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {E : Set X}
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hE : E.Nonempty) (hbdd : Bornology.IsBounded E)
    (hfin : μ E ≠ ⊤) :
    Metric.lowerDim E = ENNReal.ofReal s ∧
      dimH E = ENNReal.ofReal s ∧
      Metric.lowerBoxDim E = ENNReal.ofReal s ∧
      Metric.packingDim E = ENNReal.ofReal s ∧
      Metric.upperBoxDim E = ENNReal.ofReal s ∧
      Metric.assouadDim E = ENNReal.ofReal s := by
  obtain ⟨hH, hP, hB, hA⟩ := h.dimH_and_packingDim_and_upperBoxDim_and_assouadDim_eq hE hbdd hfin
  have hL : Metric.lowerDim E = ENNReal.ofReal s := h.lowerDim_eq hE hbdd hfin
  have hLB : Metric.lowerBoxDim E = ENNReal.ofReal s :=
    le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim E).trans_eq hB)
      (hH ▸ Metric.dimH_le_lowerBoxDim E)
  exact ⟨hL, hH, hLB, hP, hB, hA⟩

/-- Six-dimension coincidence for any nonempty compact Ahlfors $(s, c_1, c_2)$-regular set. -/
theorem IsAhlforsRegularUpTo.six_dimensions_eq_of_isCompact {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {E : Set X}
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hE : IsCompact E) (hne : E.Nonempty) :
    Metric.lowerDim E = ENNReal.ofReal s ∧
      dimH E = ENNReal.ofReal s ∧
      Metric.lowerBoxDim E = ENNReal.ofReal s ∧
      Metric.packingDim E = ENNReal.ofReal s ∧
      Metric.upperBoxDim E = ENNReal.ofReal s ∧
      Metric.assouadDim E = ENNReal.ofReal s :=
  h.six_dimensions_eq hne hE.isBounded (h.measure_lt_top_of_totallyBounded hE.totallyBounded).ne

/-- Six-dimension coincidence for any nonempty totally bounded Ahlfors--David $s$-regular set
(requiring no auxiliary finiteness hypothesis on the witness measure). -/
theorem IsAhlforsDavidRegularSet.six_dimensions_eq_of_totallyBounded {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} {E : Set X}
    (h : IsAhlforsDavidRegularSet s E) (hE : E.Nonempty) (htb : TotallyBounded E) :
    Metric.lowerDim E = ENNReal.ofReal s ∧
      dimH E = ENNReal.ofReal s ∧
      Metric.lowerBoxDim E = ENNReal.ofReal s ∧
      Metric.packingDim E = ENNReal.ofReal s ∧
      Metric.upperBoxDim E = ENNReal.ofReal s ∧
      Metric.assouadDim E = ENNReal.ofReal s := by
  rcases h with ⟨μ, c₁, c₂, R₀, hμ⟩
  exact hμ.six_dimensions_eq hE htb.isBounded (hμ.measure_lt_top_of_totallyBounded htb).ne

/-- On a proper metric space, every nonempty bounded Ahlfors--David $s$-regular set satisfies
all six fractal dimensions equal to $s$. -/
theorem IsAhlforsDavidRegularSet.six_dimensions_eq_of_isBounded {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {s : ℝ} {E : Set X}
    (h : IsAhlforsDavidRegularSet s E) (hE : E.Nonempty) (hbdd : Bornology.IsBounded E) :
    Metric.lowerDim E = ENNReal.ofReal s ∧
      dimH E = ENNReal.ofReal s ∧
      Metric.lowerBoxDim E = ENNReal.ofReal s ∧
      Metric.packingDim E = ENNReal.ofReal s ∧
      Metric.upperBoxDim E = ENNReal.ofReal s ∧
      Metric.assouadDim E = ENNReal.ofReal s :=
  h.six_dimensions_eq_of_totallyBounded hE
    ((Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).totallyBounded.subset
      subset_closure)

end AhlforsScaleAndCoincidence

end MeasureTheory

end
