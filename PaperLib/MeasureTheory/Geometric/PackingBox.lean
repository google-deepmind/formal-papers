/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.Topology.MetricSpace.ProductBoxDimension

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Modified Upper Box Dimension, Baire Category Packing Equalities, and Product Bounds

This module develops the interaction between Tricot--Sullivan packing dimension
`Metric.packingDim` and the upper and lower box-counting dimensions `Metric.upperBoxDim` and
`Metric.lowerBoxDim` on pseudometric and metric spaces. All results are proved unconditionally
under standard Lean axioms.

We establish four main groups of results:
1. **Modified upper box dimension and bounded covers** (Falconer, *Fractal Geometry*,
   Proposition 3.8): bounded countable-cover extraction below any strict upper bound on
   $\dim_{\mathrm{P}}(E)$, proved via the modified upper box dimension characterization
   $\dim_{\mathrm{P}}(E) = \inf\{\sup_i \overline{\dim}_{\mathrm{B}}(A_i) :
   E \subseteq \bigcup_{i \in \mathbb{N}} A_i\}$.
2. **Baire-category open-intersection criteria** (Falconer, Corollary 3.10): for compact subsets
   of any metric space, and for closed subsets of any complete metric space, uniform lower bounds
   on $\overline{\dim}_{\mathrm{B}}(E \cap U)$ over nonempty open intersections $E \cap U$ transfer
   directly to $\dim_{\mathrm{P}}(E)$, yielding $\dim_{\mathrm{P}}(E) =
   \overline{\dim}_{\mathrm{B}}(E)$ under open-intersection invariance.
3. **Finite union stability and asymptotic separated-set / covering-number criteria**: finite union
   formulas for `Metric.upperBoxDim`, sequential separated-set lower bounds for
   `Metric.upperBoxDim` and `Metric.lowerBoxDim`, and an eventual covering-number upper-bound
   criterion for `Metric.upperBoxDim`.
4. **Product box-dimension lower bounds and $\ell^1$ sum-metric invariance**: factor lower bounds
   and superadditivity $\underline{\dim}_{\mathrm{B}}(A) + \underline{\dim}_{\mathrm{B}}(B) \le
   \underline{\dim}_{\mathrm{B}}(A \times B)$ for `Metric.lowerBoxDim`, exact additivity when
   lower and upper box dimensions coincide on both factors, and invariance of `Metric.lowerBoxDim`
   and `Metric.packingDim` under `Metric.sumProdPseudoMetricSpace`.

## Main results

- `Metric.exists_iUnion_isBounded_upperBoxDim_lt_of_packingDim_lt`,
  `Metric.exists_iUnion_isBounded_upperBoxDim_le_add_of_packingDim_lt_top`: bounded countable
  cover extraction from `Metric.packingDim`.
- `Metric.le_packingDim_of_isCompact_of_forall_isOpen`,
  `Metric.le_packingDim_of_isCompact_of_forall_ball`,
  `Metric.packingDim_eq_upperBoxDim_of_isCompact_of_forall_isOpen`,
  `Metric.le_packingDim_of_isClosed_of_forall_isOpen`,
  `Metric.packingDim_eq_upperBoxDim_of_isClosed_of_forall_isOpen`: Baire-category lower bounds and
  packing-equals-upper-box criteria for compact sets and closed sets in complete metric spaces.
- `Metric.upperBoxDim_biUnion_finset`, `Metric.upperBoxDim_biUnion_finset_eq_iSup`,
  `Metric.le_upperBoxDim_of_frequently_separated`,
  `Metric.le_lowerBoxDim_of_eventually_separated`,
  `Metric.upperBoxDim_le_of_eventually_coveringNumber`: finite union stability and asymptotic
  separated-set / covering-number criteria.
- `Metric.lowerBoxDim_prod_ge_left`, `Metric.lowerBoxDim_prod_ge_right`,
  `Metric.lowerBoxDim_add_lowerBoxDim_le_lowerBoxDim_prod`, `Metric.lowerBoxDim_sumProd_eq`,
  `Metric.packingDim_sumProd_eq`, `Metric.lowerBoxDim_and_upperBoxDim_prod_eq_add`: product lower
  bounds, $\ell^1$ sum-metric invariance, and exact product additivity.
- `Metric.packingDim_Icc_zero_one_via_open_invariant`, `Metric.lowerBoxDim_prod_Icc_zero_one`,
  `Metric.upperBoxDim_prod_Icc_zero_one`: concrete evaluations on $[0, 1] \subseteq \mathbb{R}$
  and $[0, 1]^2 \subseteq \mathbb{R} \times \mathbb{R}$.

## References

- K. J. Falconer, *Fractal Geometry*, Wiley, 2003, doi:10.1002/0470013850.
- K. J. Falconer, *Techniques in Fractal Geometry*, John Wiley & Sons, 1997.
- P. Mattila, *Geometry of sets and measures in Euclidean spaces*, Cambridge Stud. Adv. Math. 44,
  Cambridge Univ. Press, 1995, doi:10.1017/CBO9780511623813, ISBN 0-521-46576-1.
- C. Tricot, *Two definitions of fractional dimension*, Math. Proc. Cambridge Philos. Soc. 91
  (1982), 57–74, doi:10.1017/S0305004100059119.
* Jonathan M. Fraser, *On variants of the Furstenberg set problem*, arXiv:2409.03678 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Modified Upper Box Dimension and Bounded Cover Extraction -/

section ModifiedUpperBoxDim

variable {X : Type*} [PseudoMetricSpace X]

private lemma isClosedBallPacking_of_isSeparated {δ : ℝ} {A : Set X} {ρ : ℝ≥0}
    (hρ_pos : 0 < ρ) (hρ_le : (ρ : ℝ) ≤ δ) {F : Finset X}
    (hFA : (F : Set X) ⊆ A) (hF_sep : IsSeparated ((2 * ρ : ℝ≥0) : ℝ≥0∞) (F : Set X)) :
    let e : Fin F.card ≃ F := (Finset.equivFin F).symm
    IsClosedBallPacking δ A (fun i ↦ (e i).val) (fun _ ↦ (ρ : ℝ)) := by
  intro e
  refine ⟨fun i ↦ hFA (e i).property, fun _ ↦ ⟨hρ_pos, hρ_le⟩,
    fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
  rw [mem_closedBall] at hzi hzj
  have hx_ne : (e i).val ≠ (e j).val := (Subtype.val_injective.comp e.injective).ne hij
  have hsep_ij : ((2 * ρ : ℝ≥0) : ℝ≥0∞) < edist (e i).val (e j).val :=
      hF_sep (e i).property (e j).property hx_ne
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_ofNat] at hsep_ij
  have h2ρ_lt : 2 * (ρ : ℝ) < dist (e i).val (e j).val := by
    by_contra! hle
    exact hsep_ij.not_ge (ENNReal.ofReal_le_ofReal hle)
  have htri := dist_triangle (e i).val z (e j).val
  rw [dist_comm (e i).val z] at htri
  linarith

private lemma finset_card_mul_rpow_le_of_packingPreMeasureAux_le {s : ℝ≥0} {δ₀ : ℝ} {A : Set X}
    {M : ℝ≥0∞} (hM : MeasureTheory.packingPreMeasureAux (s : ℝ) δ₀ A ≤ M)
    {ρ : ℝ≥0} (hρ_pos : 0 < ρ) (hρ_le : (ρ : ℝ) ≤ δ₀) {F : Finset X}
    (hFA : (F : Set X) ⊆ A) (hF_sep : IsSeparated ((2 * ρ : ℝ≥0) : ℝ≥0∞) (F : Set X)) :
    (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) ≤ M := by
  have hp := isClosedBallPacking_of_isSeparated hρ_pos hρ_le hFA hF_sep
  have hsum : (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) =
      ∑ _ : Fin F.card, ENNReal.ofReal (2 * (ρ : ℝ)) ^ (s : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (hsum ▸ MeasureTheory.le_packingPreMeasureAux_of_isClosedBallPacking hp).trans hM

private lemma packingNumber_le_of_packingPreMeasureAux_lt_one {s : ℝ≥0} {δ₀ : ℝ} {A : Set X}
    (hM : MeasureTheory.packingPreMeasureAux (s : ℝ) δ₀ A < 1)
    {ρ : ℝ≥0} (hρ_pos : 0 < ρ) (hρ_le : (ρ : ℝ) ≤ δ₀) :
    (packingNumber (2 * ρ) A : ℝ≥0∞) ≤ ↑((2 * ρ)⁻¹ ^ (s : ℝ)) := by
  have h2ρ_pos : 0 < 2 * (ρ : ℝ) := mul_pos zero_lt_two hρ_pos
  let B : ℕ := ⌊((2 * (ρ : ℝ)) ^ (s : ℝ))⁻¹⌋₊
  have hcard_le : ∀ F : Finset X, (F : Set X) ⊆ A →
      IsSeparated ((2 * ρ : ℝ≥0) : ℝ≥0∞) (F : Set X) →
      (F.card : ℝ) ≤ (2 * (ρ : ℝ))⁻¹ ^ (s : ℝ) := fun F hFA hF_sep ↦ by
    have hmul := finset_card_mul_rpow_le_of_packingPreMeasureAux_le hM.le hρ_pos hρ_le hFA hF_sep
    rw [ENNReal.ofReal_rpow_of_pos h2ρ_pos, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hmul
    have hreal : (F.card : ℝ) * (2 * (ρ : ℝ)) ^ (s : ℝ) ≤ 1 := ENNReal.ofReal_le_one.mp hmul
    rw [Real.inv_rpow h2ρ_pos.le, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos h2ρ_pos _)]
    exact hreal
  have hpack_le_B : packingNumber (2 * ρ) A ≤ B := by
    refine iSup₂_le fun S hSA ↦ iSup_le fun hS_sep ↦ ?_
    have hF_B : ∀ F : Finset X, (F : Set X) ⊆ S → F.card ≤ B := fun F hFS ↦ by
      refine Nat.le_floor ?_
      rw [← Real.inv_rpow h2ρ_pos.le]
      exact hcard_le F (hFS.trans hSA) (hS_sep.subset hFS)
    by_cases hS_fin : S.Finite
    · rw [hS_fin.encard_eq_coe_toFinset_card]
      exact Nat.cast_le.mpr (hF_B hS_fin.toFinset (by simp))
    · obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hS_fin (B + 1)
      exact absurd (hFcard ▸ hF_B F hFS) (by omega)
  have hpack_ne_top : packingNumber (2 * ρ) A ≠ ⊤ :=
    (hpack_le_B.trans_lt (ENat.natCast_lt_top B)).ne
  obtain ⟨S, hSA, hS_fin, hS_sep, hS_card⟩ := exists_set_encard_eq_packingNumber hpack_ne_top
  rw [← hS_card, hS_fin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.coe_natCast,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  exact hcard_le hS_fin.toFinset (by simpa using hSA) (by simpa using hS_sep)

private lemma isBounded_of_packingNumber_ne_top {A : Set X} {r : ℝ≥0}
    (h : packingNumber r A ≠ ⊤) : Bornology.IsBounded A := by
  have hcov_ne : coveringNumber r A ≠ ⊤ :=
    ne_top_of_le_ne_top h (coveringNumber_le_packingNumber r A)
  obtain ⟨D, _, hD_fin, hD_cov, _⟩ := exists_set_encard_eq_coveringNumber hcov_ne
  refine ((isBounded_biUnion (f := fun x : X ↦ closedBall x (r : ℝ)) hD_fin).mpr
    fun x _ ↦ Metric.isBounded_closedBall (x := x) (r := (r : ℝ))).subset ?_
  exact isCover_iff_subset_iUnion_closedBall.mp hD_cov

private lemma exists_hasBoxScaling_of_packingPreMeasure_lt_one {s : ℝ≥0} {A : Set X}
    (hA : MeasureTheory.packingPreMeasure (s : ℝ) A < 1) :
    ∃ C : ℝ≥0, HasBoxScaling C s A := by
  obtain ⟨δ₀, hδ₀_pos, hM⟩ := MeasureTheory.packingPreMeasure_lt_iff.mp hA
  let ρ₀ : ℝ≥0 := Real.toNNReal (min δ₀ (1 / 2))
  have hρ₀_pos : 0 < ρ₀ := Real.toNNReal_pos.mpr (lt_min hδ₀_pos (by norm_num))
  have hρ₀_le_δ₀ : (ρ₀ : ℝ) ≤ δ₀ := by
    rw [Real.coe_toNNReal _ (lt_min hδ₀_pos (by norm_num)).le]; exact min_le_left _ _
  have hpack_ρ₀ : (packingNumber (2 * ρ₀) A : ℝ≥0∞) ≤ ↑((2 * ρ₀)⁻¹ ^ (s : ℝ)) :=
    packingNumber_le_of_packingPreMeasureAux_lt_one hM hρ₀_pos hρ₀_le_δ₀
  have hpack_ρ₀_ne_top : packingNumber (2 * ρ₀) A ≠ ⊤ := fun htop ↦ by
    rw [htop, ENat.toENNReal_top] at hpack_ρ₀
    exact ENNReal.coe_ne_top (top_le_iff.mp hpack_ρ₀)
  have hbdd : Bornology.IsBounded A := isBounded_of_packingNumber_ne_top hpack_ρ₀_ne_top
  let C : ℝ≥0 := max 1 ((2 * ρ₀)⁻¹ ^ (s : ℝ))
  refine ⟨C, hbdd, fun ε hε0 hε1 ↦ ?_⟩
  rcases le_or_gt (ε : ℝ) (2 * δ₀) with hε_le | hε_gt
  · have hhalf_pos : 0 < ε / 2 := half_pos hε0
    have hhalf_le : ((ε / 2 : ℝ≥0) : ℝ) ≤ δ₀ := by
      rw [NNReal.coe_div, NNReal.coe_ofNat]; linarith
    have htwo_mul : 2 * (ε / 2) = ε := by ext; push_cast; ring
    have hcov_le : (coveringNumber ε A : ℝ≥0∞) ≤ ↑(ε⁻¹ ^ (s : ℝ)) := by
      have h1 := ENat.toENNReal_mono (coveringNumber_le_packingNumber ε A)
      have h2 := packingNumber_le_of_packingPreMeasureAux_lt_one hM hhalf_pos hhalf_le
      rw [htwo_mul] at h2
      exact h1.trans h2
    have h1C : (1 : ℝ≥0) ≤ C := le_max_left 1 ((2 * ρ₀)⁻¹ ^ (s : ℝ))
    exact hcov_le.trans (ENNReal.coe_le_coe.mpr <| by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1C (zero_le (a := ε⁻¹ ^ (s : ℝ))))
  · have h2ρ₀_le_ε : 2 * ρ₀ ≤ ε := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (lt_min hδ₀_pos (by norm_num)).le]
      have hmin_le : min δ₀ (1 / 2) ≤ δ₀ := min_le_left _ _
      linarith
    have hone_le : (1 : ℝ≥0) ≤ ε⁻¹ ^ (s : ℝ) := by
      simpa only [NNReal.one_rpow] using
        NNReal.rpow_le_rpow ((one_le_inv₀ hε0).mpr hε1) s.coe_nonneg
    have hcov_le : (coveringNumber ε A : ℝ≥0∞) ≤ ↑((2 * ρ₀)⁻¹ ^ (s : ℝ)) :=
      (ENat.toENNReal_mono ((coveringNumber_anti h2ρ₀_le_ε).trans
        (coveringNumber_le_packingNumber (2 * ρ₀) A))).trans hpack_ρ₀
    exact hcov_le.trans (ENNReal.coe_le_coe.mpr <| (le_max_right 1 _).trans <| by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hone_le zero_le)

/-- Strict upper-bound cover extraction: whenever $\dim_{\mathrm{P}}(E) < t$, there exists a
countable family of bounded sets $A : \mathbb{N} \to \mathcal{P}(X)$ covering $E$ such that
$\overline{\dim}_{\mathrm{B}}(A_i) < t$ for every $i \in \mathbb{N}$. -/
theorem exists_iUnion_isBounded_upperBoxDim_lt_of_packingDim_lt {E : Set X} {t : ℝ≥0∞}
    (ht : packingDim E < t) :
    ∃ A : ℕ → Set X, E ⊆ ⋃ i, A i ∧ (∀ i, Bornology.IsBounded (A i)) ∧
      ∀ i, upperBoxDim (A i) < t := by
  obtain ⟨s, hst, hs0⟩ := exists_packingOuterMeasure_eq_zero_of_packingDim_lt ht
  have hlt1 : MeasureTheory.packingOuterMeasure (s : ℝ) E < 1 := by simp [hs0]
  rw [MeasureTheory.packingOuterMeasure_apply, iInf_lt_iff] at hlt1
  obtain ⟨A, hEA, hsum_lt1⟩ := by simpa only [iInf_lt_iff, exists_prop] using hlt1
  refine ⟨A, hEA, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (exists_hasBoxScaling_of_packingPreMeasure_lt_one <|
      (le_tsum (fun k ↦ MeasureTheory.packingPreMeasure (s : ℝ) (A k)) i).trans_lt
        hsum_lt1).choose_spec.1
  · exact (upperBoxDim_le_of_hasBoxScaling
      (exists_hasBoxScaling_of_packingPreMeasure_lt_one <|
        (le_tsum (fun k ↦ MeasureTheory.packingPreMeasure (s : ℝ) (A k)) i).trans_lt
          hsum_lt1).choose_spec).trans_lt hst

/- Modified upper box dimension equals Tricot--Sullivan packing dimension (Falconer,
Proposition 3.8): on any pseudometric space $X$ and any subset $E \subseteq X$,
$$\dim_{\mathrm{P}}(E) = \inf\Bigl\{\sup_{i \in \mathbb{N}} \overline{\dim}_{\mathrm{B}}(A_i)
  : E \subseteq \bigcup_{i \in \mathbb{N}} A_i\Bigr\}.$$ -/
private lemma packingDim_eq_iInf_iSup_upperBoxDim (E : Set X) :
    packingDim E = ⨅ (A : ℕ → Set X) (_ : E ⊆ ⋃ i, A i), ⨆ i, upperBoxDim (A i) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun A hEA ↦ ?_
    calc
      packingDim E ≤ packingDim (⋃ i, A i) := packingDim_mono hEA
      _ = ⨆ i, packingDim (A i) := packingDim_iUnion A
      _ ≤ ⨆ i, upperBoxDim (A i) := iSup_mono fun i ↦ packingDim_le_upperBoxDim (A i)
  · refine le_of_forall_gt fun t ht ↦ ?_
    obtain ⟨s, hps, hst⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
    obtain ⟨A, hEA, _, hA_lt⟩ := exists_iUnion_isBounded_upperBoxDim_lt_of_packingDim_lt hps
    exact ((iInf₂_le A hEA).trans (iSup_le fun i ↦ (hA_lt i).le)).trans_lt hst

/-- Additive bounded-cover extraction for sets of finite packing dimension: if
$\dim_{\mathrm{P}}(E) \ne \infty$ and $\varepsilon > 0$, there exists a countable family of bounded
sets $A : \mathbb{N} \to \mathcal{P}(X)$ covering $E$ with
$\overline{\dim}_{\mathrm{B}}(A_i) \le \dim_{\mathrm{P}}(E) + \varepsilon$ for every $i$. -/
theorem exists_iUnion_isBounded_upperBoxDim_le_add_of_packingDim_lt_top {E : Set X}
    (hE : packingDim E ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ → Set X, E ⊆ ⋃ i, A i ∧ (∀ i, Bornology.IsBounded (A i)) ∧
      ∀ i, upperBoxDim (A i) ≤ packingDim E + ENNReal.ofReal ε := by
  have hlt : packingDim E < packingDim E + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hE (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨A, hEA, hA_bdd, hA_lt⟩ := exists_iUnion_isBounded_upperBoxDim_lt_of_packingDim_lt hlt
  exact ⟨A, hEA, hA_bdd, fun i ↦ (hA_lt i).le⟩

end ModifiedUpperBoxDim

/-! ### Baire Category Open-Intersection Criteria for Packing Dimension -/

section BaireOpenInvariant

variable {X : Type*} [MetricSpace X]

private lemma le_packingDim_of_baireSpace_of_forall_isOpen {E : Set X}
    [BaireSpace E] (hE_ne : E.Nonempty) {c : ℝ≥0∞}
    (hopen : ∀ U : Set X, IsOpen U → (E ∩ U).Nonempty → c ≤ upperBoxDim (E ∩ U)) :
    c ≤ packingDim E := by
  rw [packingDim_eq_iInf_iSup_upperBoxDim]
  refine le_iInf₂ fun A hEA ↦ ?_
  have : Nonempty E := hE_ne.to_subtype
  let F : ℕ → Set E := fun i ↦ ((↑) : E → X) ⁻¹' closure (A i)
  have hF_closed : ∀ i, IsClosed (F i) := fun i ↦ isClosed_closure.preimage continuous_subtypeVal
  have hF_cov : ⋃ i, F i = univ := by
    ext ⟨x, hxE⟩
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true, F]
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hEA hxE)
    exact ⟨i, subset_closure hi⟩
  obtain ⟨i, ⟨y, hy⟩⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cov
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F i))
  have hEU_ne : (E ∩ U).Nonempty := by
    refine ⟨y.val, y.property, ?_⟩
    have hyU : y ∈ ((↑) : E → X) ⁻¹' U := hU_eq.symm ▸ hy
    exact hyU
  have hEU_sub : E ∩ U ⊆ closure (A i) := by
    rintro x ⟨hxE, hxU⟩
    have hmem : (⟨x, hxE⟩ : E) ∈ interior (F i) := hU_eq ▸ hxU
    have hFi : (⟨x, hxE⟩ : E) ∈ F i := interior_subset hmem
    exact hFi
  calc
    c ≤ upperBoxDim (E ∩ U) := hopen U hU_open hEU_ne
    _ ≤ upperBoxDim (closure (A i)) := upperBoxDim_mono hEU_sub
    _ = upperBoxDim (A i) := upperBoxDim_closure (A i)
    _ ≤ ⨆ j, upperBoxDim (A j) := le_iSup (fun j ↦ upperBoxDim (A j)) i

/-- Baire-category lower bound on compact sets (Falconer, Corollary 3.10): if $E \subseteq X$ is
nonempty and compact in a metric space and every nonempty open intersection $E \cap U$ satisfies
$c \le \overline{\dim}_{\mathrm{B}}(E \cap U)$, then $c \le \dim_{\mathrm{P}}(E)$. -/
theorem le_packingDim_of_isCompact_of_forall_isOpen {E : Set X}
    (hE_compact : IsCompact E) (hE_ne : E.Nonempty) {c : ℝ≥0∞}
    (hopen : ∀ U : Set X, IsOpen U → (E ∩ U).Nonempty → c ≤ upperBoxDim (E ∩ U)) :
    c ≤ packingDim E := by
  have : CompleteSpace E := hE_compact.isComplete.completeSpace_coe
  exact le_packingDim_of_baireSpace_of_forall_isOpen hE_ne hopen

/-- Ball-intersection lower bound on compact sets: if $E \subseteq X$ is nonempty and compact in a
metric space and every metric ball centered in $E$ satisfies
$c \le \overline{\dim}_{\mathrm{B}}(E \cap B(x, r))$, then $c \le \dim_{\mathrm{P}}(E)$. -/
theorem le_packingDim_of_isCompact_of_forall_ball {E : Set X}
    (hE_compact : IsCompact E) (hE_ne : E.Nonempty) {c : ℝ≥0∞}
    (hball : ∀ x ∈ E, ∀ r : ℝ, 0 < r → c ≤ upperBoxDim (E ∩ Metric.ball x r)) :
    c ≤ packingDim E := by
  refine le_packingDim_of_isCompact_of_forall_isOpen hE_compact hE_ne fun U hU hEU ↦ ?_
  obtain ⟨x, hxE, hxU⟩ := hEU
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU x hxU
  exact (hball x hxE r hr_pos).trans (upperBoxDim_mono (inter_subset_inter_right E hball_sub))

/-- Open-intersection invariance on compact sets implies $\dim_{\mathrm{P}}(E) =
\overline{\dim}_{\mathrm{B}}(E)$ (Falconer, Corollary 3.10). -/
theorem packingDim_eq_upperBoxDim_of_isCompact_of_forall_isOpen {E : Set X}
    (hE_compact : IsCompact E)
    (hopen : ∀ U : Set X, IsOpen U → (E ∩ U).Nonempty → upperBoxDim E ≤ upperBoxDim (E ∩ U)) :
    packingDim E = upperBoxDim E := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · simp
  · exact le_antisymm (packingDim_le_upperBoxDim E)
      (le_packingDim_of_isCompact_of_forall_isOpen hE_compact hE_ne hopen)

/-- Baire-category lower bound on closed sets in a complete metric space: if $E \subseteq X$ is
nonempty and closed in a complete metric space and every nonempty open intersection $E \cap U$
satisfies $c \le \overline{\dim}_{\mathrm{B}}(E \cap U)$, then $c \le \dim_{\mathrm{P}}(E)$. -/
theorem le_packingDim_of_isClosed_of_forall_isOpen [CompleteSpace X] {E : Set X}
    (hE_closed : IsClosed E) (hE_ne : E.Nonempty) {c : ℝ≥0∞}
    (hopen : ∀ U : Set X, IsOpen U → (E ∩ U).Nonempty → c ≤ upperBoxDim (E ∩ U)) :
    c ≤ packingDim E := by
  have : CompleteSpace E := hE_closed.isComplete.completeSpace_coe
  exact le_packingDim_of_baireSpace_of_forall_isOpen hE_ne hopen

/-- Open-intersection invariance on closed sets in a complete metric space implies
$\dim_{\mathrm{P}}(E) = \overline{\dim}_{\mathrm{B}}(E)$. -/
theorem packingDim_eq_upperBoxDim_of_isClosed_of_forall_isOpen [CompleteSpace X] {E : Set X}
    (hE_closed : IsClosed E)
    (hopen : ∀ U : Set X, IsOpen U → (E ∩ U).Nonempty → upperBoxDim E ≤ upperBoxDim (E ∩ U)) :
    packingDim E = upperBoxDim E := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · simp
  · exact le_antisymm (packingDim_le_upperBoxDim E)
      (le_packingDim_of_isClosed_of_forall_isOpen hE_closed hE_ne hopen)

end BaireOpenInvariant

/-! ### Finite Unions and Asymptotic Covering / Separation Criteria -/

section FiniteUnionsAndAsymptotics

variable {X : Type*} [PseudoMetricSpace X]

private lemma coveringNumber_union_le (ε : ℝ≥0) (A B : Set X) :
    coveringNumber ε (A ∪ B) ≤ coveringNumber ε A + coveringNumber ε B := by
  by_cases hA_top : coveringNumber ε A = ⊤
  · simp [hA_top]
  by_cases hB_top : coveringNumber ε B = ⊤
  · simp [hB_top]
  obtain ⟨D₁, hD₁A, _, hD₁_cov, hD₁_card⟩ := exists_set_encard_eq_coveringNumber hA_top
  obtain ⟨D₂, hD₂B, _, hD₂_cov, hD₂_card⟩ := exists_set_encard_eq_coveringNumber hB_top
  have hcov : IsCover ε (A ∪ B) (D₁ ∪ D₂) := by
    rw [isCover_iff_subset_iUnion_closedBall] at hD₁_cov hD₂_cov ⊢
    rintro x (hxA | hxB)
    · rcases mem_iUnion₂.mp (hD₁_cov hxA) with ⟨d, hd, hxd⟩
      exact mem_iUnion₂.mpr ⟨d, Or.inl hd, hxd⟩
    · rcases mem_iUnion₂.mp (hD₂_cov hxB) with ⟨d, hd, hxd⟩
      exact mem_iUnion₂.mpr ⟨d, Or.inr hd, hxd⟩
  calc
    coveringNumber ε (A ∪ B) ≤ (D₁ ∪ D₂).encard :=
      hcov.coveringNumber_le_encard (union_subset_union hD₁A hD₂B)
    _ ≤ D₁.encard + D₂.encard := encard_union_le D₁ D₂
    _ = coveringNumber ε A + coveringNumber ε B := by rw [hD₁_card, hD₂_card]

private lemma hasBoxScaling_mono_exp {C s t : ℝ≥0} {A : Set X} (h : HasBoxScaling C s A)
    (hst : s ≤ t) : HasBoxScaling C t A := by
  refine ⟨h.1, fun ε hε0 hε1 ↦ (h.2 hε0 hε1).trans (ENNReal.coe_le_coe.mpr ?_)⟩
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact NNReal.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hε0).mpr hε1) (by exact_mod_cast hst)

/- Binary union stability of upper box-counting dimension:
$\overline{\dim}_{\mathrm{B}}(A \cup B) =
\max(\overline{\dim}_{\mathrm{B}}(A), \overline{\dim}_{\mathrm{B}}(B))$. -/
private lemma upperBoxDim_union (A B : Set X) :
    upperBoxDim (A ∪ B) = max (upperBoxDim A) (upperBoxDim B) := by
  refine le_antisymm ?_ (max_le (upperBoxDim_mono subset_union_left)
    (upperBoxDim_mono subset_union_right))
  refine le_of_forall_gt fun t ht ↦ ?_
  obtain ⟨s₁, hs₁t, C₁, hC₁⟩ :=
    exists_hasBoxScaling_of_upperBoxDim_lt ((le_max_left _ _).trans_lt ht)
  obtain ⟨s₂, hs₂t, C₂, hC₂⟩ :=
    exists_hasBoxScaling_of_upperBoxDim_lt ((le_max_right _ _).trans_lt ht)
  let s : ℝ≥0 := max s₁ s₂
  have hC₁' : HasBoxScaling C₁ s A := hasBoxScaling_mono_exp hC₁ (le_max_left _ _)
  have hC₂' : HasBoxScaling C₂ s B := hasBoxScaling_mono_exp hC₂ (le_max_right _ _)
  have hU : HasBoxScaling (C₁ + C₂) s (A ∪ B) := by
    refine ⟨hC₁.1.union hC₂.1, fun ε hε0 hε1 ↦ ?_⟩
    have hcov : (coveringNumber ε (A ∪ B) : ℝ≥0∞) ≤
        (coveringNumber ε A : ℝ≥0∞) + (coveringNumber ε B : ℝ≥0∞) := by
      simpa only [ENat.toENNReal_add] using ENat.toENNReal_mono (coveringNumber_union_le ε A B)
    have hsum := add_le_add (hC₁'.2 hε0 hε1) (hC₂'.2 hε0 hε1)
    have hEq : ((C₁ * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) + ↑(C₂ * ε⁻¹ ^ (s : ℝ)) =
        ↑((C₁ + C₂) * ε⁻¹ ^ (s : ℝ)) := by
      rw [← ENNReal.coe_add, add_mul]
    exact hcov.trans (hsum.trans_eq hEq)
  exact (upperBoxDim_le_of_hasBoxScaling hU).trans_lt (by
    simpa only [s, ENNReal.coe_max] using max_lt hs₁t hs₂t)

/-- Finite union stability of upper box-counting dimension over nonempty `Finset` indices:
$\overline{\dim}_{\mathrm{B}}\bigl(\bigcup_{i \in I} A_i\bigr) =
\max_{i \in I} \overline{\dim}_{\mathrm{B}}(A_i)$. -/
theorem upperBoxDim_biUnion_finset {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (A : ι → Set X) :
    upperBoxDim (⋃ i ∈ I, A i) = I.sup' hI fun i ↦ upperBoxDim (A i) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s has hs ih =>
    simp only [Finset.cons_eq_insert, Finset.set_biUnion_insert, upperBoxDim_union,
      Finset.sup'_insert hs, ih]

/-- Finite union stability of upper box-counting dimension over arbitrary `Finset` indices:
$\overline{\dim}_{\mathrm{B}}\bigl(\bigcup_{i \in I} A_i\bigr) =
\sup_{i \in I} \overline{\dim}_{\mathrm{B}}(A_i)$. -/
theorem upperBoxDim_biUnion_finset_eq_iSup {ι : Type*} (I : Finset ι) (A : ι → Set X) :
    upperBoxDim (⋃ i ∈ I, A i) = ⨆ i ∈ I, upperBoxDim (A i) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp
  · rw [upperBoxDim_biUnion_finset I hI A, ← Finset.sup_eq_iSup, Finset.sup'_eq_sup]

private lemma false_of_separated_finset_card_ge {A : Set X} {C q : ℝ≥0} {s ε c : ℝ}
    {δ : ℝ≥0} {S : Finset X} (hc_pos : 0 < c) (hδ_pos : 0 < δ)
    (hSA : (S : Set X) ⊆ A) (hS_sep : IsSeparated ((2 * δ : ℝ≥0) : ℝ≥0∞) (S : Set X))
    (hS_card : c * (δ : ℝ) ^ (-(s - ε)) ≤ S.card)
    (hcov : (coveringNumber δ A : ℝ≥0∞) ≤ ↑(C * δ⁻¹ ^ (q : ℝ)))
    (hε_eq : -(s - ε) = -(q : ℝ) + (-ε))
    (hgt : (C : ℝ) / c < (δ : ℝ) ^ (-ε)) : False := by
  have hδ_real_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ_pos
  have hcov_ge : (S.card : ℕ∞) ≤ coveringNumber δ A := calc
    (S.card : ℕ∞) = (S : Set X).encard := (Set.encard_coe_eq_coe_finsetCard S).symm
    _ ≤ packingNumber (2 * δ) A := hS_sep.encard_le_packingNumber hSA
    _ ≤ externalCoveringNumber δ A := packingNumber_two_mul_le_externalCoveringNumber _ _
    _ ≤ coveringNumber δ A := externalCoveringNumber_le_coveringNumber _ _
  have hcard_le : (S.card : ℝ) ≤ (C : ℝ) * (δ : ℝ) ^ (-(q : ℝ)) := by
    have hupper := (ENat.toENNReal_mono hcov_ge).trans hcov
    rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at hupper
    push_cast at hupper
    rwa [Real.inv_rpow hδ_real_pos.le, ← Real.rpow_neg hδ_real_pos.le] at hupper
  have hlow : c * (δ : ℝ) ^ (-(q : ℝ)) * (δ : ℝ) ^ (-ε) ≤ (C : ℝ) * (δ : ℝ) ^ (-(q : ℝ)) := calc
    c * (δ : ℝ) ^ (-(q : ℝ)) * (δ : ℝ) ^ (-ε)
      = c * ((δ : ℝ) ^ (-(q : ℝ)) * (δ : ℝ) ^ (-ε)) := by ring
    _ = c * (δ : ℝ) ^ (-(s - ε)) := by rw [← Real.rpow_add hδ_real_pos, hε_eq]
    _ ≤ (S.card : ℝ) := hS_card
    _ ≤ (C : ℝ) * (δ : ℝ) ^ (-(q : ℝ)) := hcard_le
  have hpowq_pos : 0 < (δ : ℝ) ^ (-(q : ℝ)) := Real.rpow_pos_of_pos hδ_real_pos _
  have hmul : (C : ℝ) < c * (δ : ℝ) ^ (-ε) := (div_lt_iff₀' hc_pos).mp hgt
  nlinarith

/-- Sequential separated-set lower bound for upper box-counting dimension: if for every
$\varepsilon > 0$ there exist $c > 0$, a sequence of scales $\delta_k \to 0^+$, and finite
$(2 \delta_k)$-separated subsets $S_k \subseteq A$ with
$|S_k| \ge c \, \delta_k^{-(s - \varepsilon)}$, then $s \le \overline{\dim}_{\mathrm{B}}(A)$. -/
theorem le_upperBoxDim_of_frequently_separated {A : Set X} {s : ℝ}
    (h : ∀ ε > 0, ∃ c > 0, ∃ (δ : ℕ → ℝ≥0) (S : ℕ → Finset X),
      (∀ k, 0 < δ k) ∧ Tendsto (fun k ↦ (δ k : ℝ)) atTop (𝓝 0) ∧
      (∀ k, (S k : Set X) ⊆ A) ∧
      (∀ k, IsSeparated ((2 * δ k : ℝ≥0) : ℝ≥0∞) (S k : Set X)) ∧
      ∀ k, c * (δ k : ℝ) ^ (-(s - ε)) ≤ (S k).card) :
    ENNReal.ofReal s ≤ upperBoxDim A := by
  refine le_iInf₂ fun q ⟨C, hC⟩ ↦ ?_
  by_contra! hlt
  have hqs : (q : ℝ) < s := by
    by_contra! hle
    exact hlt.not_ge (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle)
  let ε : ℝ := (s - (q : ℝ)) / 2
  have hε_pos : 0 < ε := half_pos (sub_pos.mpr hqs)
  obtain ⟨c, hc_pos, δ, S, hδ_pos, hδ_tendsto, hSA, hS_sep, hS_card⟩ := h ε hε_pos
  have hpow_tendsto : Tendsto (fun k ↦ (δ k : ℝ) ^ (-ε)) atTop atTop := by
    have hinv : Tendsto (fun k ↦ (δ k : ℝ)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hδ_tendsto (Eventually.of_forall fun k ↦ NNReal.coe_pos.mpr (hδ_pos k)))
    refine ((tendsto_rpow_atTop hε_pos).comp hinv).congr fun k ↦ ?_
    dsimp [Function.comp_def]
    rw [Real.inv_rpow (δ k).coe_nonneg, Real.rpow_neg (δ k).coe_nonneg]
  obtain ⟨k, hδk_le1, hgt⟩ :=
    ((hδ_tendsto.eventually (Iic_mem_nhds zero_lt_one)).and
      (hpow_tendsto.eventually_gt_atTop ((C : ℝ) / c))).exists
  exact false_of_separated_finset_card_ge hc_pos (hδ_pos k) (hSA k) (hS_sep k) (hS_card k)
    (hC.2 (hδ_pos k) (by exact_mod_cast hδk_le1)) (by dsimp [ε]; ring) hgt

/-- Eventual separated-set lower bound for lower box-counting dimension: if for every
$\varepsilon > 0$ there exist $c > 0$ and $\delta_0 > 0$ such that every scale
$\delta \in (0, \delta_0)$ admits a finite $(2 \delta)$-separated subset $S \subseteq A$ with
$|S| \ge c \, \delta^{-(s - \varepsilon)}$, then $s \le \underline{\dim}_{\mathrm{B}}(A)$. -/
theorem le_lowerBoxDim_of_eventually_separated {A : Set X} {s : ℝ}
    (h : ∀ ε > 0, ∃ c > 0, ∃ δ₀ > 0, ∀ δ : ℝ≥0, 0 < δ → (δ : ℝ) < δ₀ →
      ∃ S : Finset X, (S : Set X) ⊆ A ∧
        IsSeparated ((2 * δ : ℝ≥0) : ℝ≥0∞) (S : Set X) ∧
        c * (δ : ℝ) ^ (-(s - ε)) ≤ S.card) :
    ENNReal.ofReal s ≤ lowerBoxDim A := by
  refine le_iInf₂ fun q ⟨C, hC⟩ ↦ ?_
  by_contra! hlt
  have hqs : (q : ℝ) < s := by
    by_contra! hle
    exact hlt.not_ge (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle)
  let ε : ℝ := (s - (q : ℝ)) / 2
  have hε_pos : 0 < ε := half_pos (sub_pos.mpr hqs)
  obtain ⟨c, hc_pos, δ₀, hδ₀_pos, hsep⟩ := h ε hε_pos
  let K : ℝ := max ((C : ℝ) / c) 0 + 1
  have hK_pos : 0 < K := by positivity
  let δ₁ : ℝ := min (δ₀ / 2) (K ^ (-ε⁻¹))
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀_pos) (Real.rpow_pos_of_pos hK_pos _)
  obtain ⟨δ, hδ_pos, hδ_le, hcov⟩ := hC.2 (Real.toNNReal_pos.mpr hδ₁_pos)
  have hδ_le_δ₁ : (δ : ℝ) ≤ δ₁ := by
    have := NNReal.coe_le_coe.mpr hδ_le; rwa [Real.coe_toNNReal _ hδ₁_pos.le] at this
  obtain ⟨S, hSA, hS_sep, hS_card⟩ :=
    hsep δ hδ_pos (by linarith [hδ_le_δ₁.trans (min_le_left _ _)])
  have hK_le : K ≤ (δ : ℝ) ^ (-ε) := by
    have h2 := Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.mpr hδ_pos)
      (hδ_le_δ₁.trans (min_le_right _ _)) (neg_nonpos.mpr hε_pos.le)
    rwa [← Real.rpow_mul hK_pos.le, neg_mul_neg, inv_mul_cancel₀ hε_pos.ne', Real.rpow_one] at h2
  exact false_of_separated_finset_card_ge hc_pos hδ_pos hSA hS_sep hS_card hcov (by dsimp [ε]; ring)
    (lt_of_lt_of_le (by linarith [le_max_left ((C : ℝ) / c) 0]) hK_le)

private lemma ofReal_mul_rpow_neg_eq_coe {C : ℝ} (hC : 0 ≤ C) {δ q : ℝ≥0} (hδ : 0 < δ) :
    ENNReal.ofReal (C * (δ : ℝ) ^ (-(q : ℝ))) = ↑(Real.toNNReal C * δ⁻¹ ^ (q : ℝ)) := by
  have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast
  rw [Real.coe_toNNReal C hC, Real.inv_rpow hδ_pos.le, Real.rpow_neg hδ_pos.le]

/-- Eventual covering-number upper-bound criterion for upper box-counting dimension: if $A$ is
bounded and for every $\varepsilon > 0$ there exist $C > 0$ and $\delta_0 > 0$ with
$N_\delta(A) \le C \, \delta^{-(s + \varepsilon)}$ for all $0 < \delta < \delta_0$, then
$\overline{\dim}_{\mathrm{B}}(A) \le s$. -/
theorem upperBoxDim_le_of_eventually_coveringNumber {A : Set X} (hA : Bornology.IsBounded A)
    {s : ℝ}
    (h : ∀ ε > 0, ∃ C > 0, ∃ δ₀ > 0, ∀ δ : ℝ≥0, 0 < δ → (δ : ℝ) < δ₀ →
      (coveringNumber δ A : ℝ≥0∞) ≤ ENNReal.ofReal (C * (δ : ℝ) ^ (-(s + ε)))) :
    upperBoxDim A ≤ ENNReal.ofReal s := by
  refine le_of_forall_gt fun t ht ↦ ?_
  obtain ⟨q, hsq, hqt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
  have hs_lt_q : s < (q : ℝ) := by
    by_contra! hle
    exact hsq.not_ge (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle)
  obtain ⟨C, hC_pos, δ₀, hδ₀_pos, hcov⟩ := h ((q : ℝ) - s) (sub_pos.mpr hs_lt_q)
  have hsε_eq : s + ((q : ℝ) - s) = (q : ℝ) := add_sub_cancel s (q : ℝ)
  let δ₁ : ℝ≥0 := Real.toNNReal (min (δ₀ / 2) 1)
  have hδ₁_pos : 0 < δ₁ := Real.toNNReal_pos.mpr (lt_min (half_pos hδ₀_pos) zero_lt_one)
  have hδ₁_lt_δ₀ : (δ₁ : ℝ) < δ₀ := by
    rw [Real.coe_toNNReal _ (lt_min (half_pos hδ₀_pos) zero_lt_one).le]
    linarith [min_le_left (δ₀ / 2) 1]
  let C_nn : ℝ≥0 := Real.toNNReal C
  let K : ℝ≥0 := max C_nn (C_nn * δ₁⁻¹ ^ (q : ℝ))
  refine (upperBoxDim_le_of_hasBoxScaling (C := K) ⟨hA, fun δ hδ0 hδ1 ↦ ?_⟩).trans_lt hqt
  rcases lt_or_ge (δ : ℝ) δ₀ with hlt | hge
  · have h1 := hcov δ hδ0 hlt
    rw [hsε_eq, ofReal_mul_rpow_neg_eq_coe hC_pos.le hδ0] at h1
    exact h1.trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le))
  · have hδ₁_le_δ : δ₁ ≤ δ := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (lt_min (half_pos hδ₀_pos) zero_lt_one).le]
      linarith [min_le_left (δ₀ / 2) 1]
    have h1 := (ENat.toENNReal_mono (coveringNumber_anti hδ₁_le_δ)).trans
      (hcov δ₁ hδ₁_pos hδ₁_lt_δ₀)
    rw [hsε_eq, ofReal_mul_rpow_neg_eq_coe hC_pos.le hδ₁_pos] at h1
    have hone_le : (1 : ℝ≥0) ≤ δ⁻¹ ^ (q : ℝ) := by
      simpa only [NNReal.one_rpow] using
        NNReal.rpow_le_rpow ((one_le_inv₀ hδ0).mpr hδ1) q.coe_nonneg
    exact h1.trans (ENNReal.coe_le_coe.mpr <| (le_max_right _ _).trans <| by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hone_le zero_le)

end FiniteUnionsAndAsymptotics

/-! ### Product Lower Bounds and Sum-Metric Invariance -/

section ProductLowerBounds

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma lowerBoxDim_image_le_of_lipschitzWith_one {Z W : Type*}
    [PseudoMetricSpace Z] [PseudoMetricSpace W] {f : Z → W} (hf : LipschitzWith 1 f) (S : Set Z) :
    lowerBoxDim (f '' S) ≤ lowerBoxDim S :=
  le_iInf₂ fun _ ⟨C, hC⟩ ↦ lowerBoxDim_le_of_hasLowerBoxScaling (C := C)
    ⟨hf.isBounded_image (hasLowerBoxScaling_iff.mp hC).1, fun δ hδ ↦ by
      obtain ⟨ε, hε0, hεδ, hcov⟩ := (hasLowerBoxScaling_iff.mp hC).2 hδ
      have hcov' :=
        coveringNumber_image_le_of_lipschitzOnWith (ε := ε) (hf.lipschitzOnWith (s := S))
      rw [one_mul] at hcov'
      exact ⟨ε, hε0, hεδ, (ENat.toENNReal_mono hcov').trans hcov⟩⟩

/-- Product lower bound for `Metric.lowerBoxDim` in the first factor: whenever $B$ is nonempty,
$\underline{\dim}_{\mathrm{B}}(A) \le \underline{\dim}_{\mathrm{B}}(A \times B)$. -/
theorem lowerBoxDim_prod_ge_left {A : Set X} {B : Set Y} (hB : B.Nonempty) :
    lowerBoxDim A ≤ lowerBoxDim (A ×ˢ B) := by
  have h := lowerBoxDim_image_le_of_lipschitzWith_one
    (f := (Prod.fst : X × Y → X)) (fun _ _ ↦ by simp [Prod.edist_eq]) (A ×ˢ B)
  rwa [fst_image_prod A hB] at h

/-- Product lower bound for `Metric.lowerBoxDim` in the second factor: whenever $A$ is nonempty,
$\underline{\dim}_{\mathrm{B}}(B) \le \underline{\dim}_{\mathrm{B}}(A \times B)$. -/
theorem lowerBoxDim_prod_ge_right {A : Set X} {B : Set Y} (hA : A.Nonempty) :
    lowerBoxDim B ≤ lowerBoxDim (A ×ˢ B) := by
  have h := lowerBoxDim_image_le_of_lipschitzWith_one
    (f := (Prod.snd : X × Y → Y)) (fun _ _ ↦ by simp [Prod.edist_eq]) (A ×ˢ B)
  rwa [snd_image_prod hA B] at h

private lemma packingNumber_mul_le_packingNumber_prod (ε : ℝ≥0) (A : Set X) (B : Set Y) :
    packingNumber ε A * packingNumber ε B ≤ packingNumber ε (A ×ˢ B) := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · simp
  have hpair : ∀ S₁ ⊆ A, IsSeparated (ε : ℝ≥0∞) S₁ → ∀ S₂ ⊆ B, IsSeparated (ε : ℝ≥0∞) S₂ →
      S₁.encard * S₂.encard ≤ packingNumber ε (A ×ˢ B) := fun S₁ hS₁A hS₁_sep S₂ hS₂B hS₂_sep ↦ by
    have hsep : IsSeparated (ε : ℝ≥0∞) (S₁ ×ˢ S₂) := by
      rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ hne
      rw [Prod.edist_eq]
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ y₂ := fun hy ↦ hne (Prod.ext hx hy)
        exact (hS₂_sep hy₁ hy₂ hy).trans_le le_sup_right
      · exact (hS₁_sep hx₁ hx₂ hx).trans_le le_sup_left
    exact encard_prod (s := S₁) (t := S₂) ▸ hsep.encard_le_packingNumber (prod_mono hS₁A hS₂B)
  by_cases hA_top : packingNumber ε A = ⊤
  · obtain ⟨b, hb⟩ := hB_ne
    have hB_pos : 0 < packingNumber ε B := packingNumber_pos_iff.mpr ⟨b, hb⟩
    rw [hA_top, ENat.top_mul hB_pos.ne', top_le_iff]
    refine eq_top_iff.mpr (le_of_forall_lt fun n hn ↦ ?_)
    have hn_lt : (n : ℕ∞) < packingNumber ε A := hA_top ▸ hn
    simp only [packingNumber, lt_iSup_iff] at hn_lt
    obtain ⟨S₁, hS₁A, hS₁_sep, hS₁_gt⟩ := hn_lt
    have h1 := hpair S₁ hS₁A hS₁_sep {b} (singleton_subset_iff.mpr hb) (by simp)
    rw [encard_singleton, mul_one] at h1
    exact lt_of_lt_of_le hS₁_gt h1
  by_cases hB_top : packingNumber ε B = ⊤
  · obtain ⟨a, ha⟩ := hA_ne
    have hA_pos : 0 < packingNumber ε A := packingNumber_pos_iff.mpr ⟨a, ha⟩
    rw [hB_top, ENat.mul_top hA_pos.ne', top_le_iff]
    refine eq_top_iff.mpr (le_of_forall_lt fun n hn ↦ ?_)
    have hn_lt : (n : ℕ∞) < packingNumber ε B := hB_top ▸ hn
    simp only [packingNumber, lt_iSup_iff] at hn_lt
    obtain ⟨S₂, hS₂B, hS₂_sep, hS₂_gt⟩ := hn_lt
    have h1 := hpair {a} (singleton_subset_iff.mpr ha) (by simp) S₂ hS₂B hS₂_sep
    rw [encard_singleton, one_mul] at h1
    exact lt_of_lt_of_le hS₂_gt h1
  obtain ⟨S₁, hS₁A, _, hS₁_sep, hS₁_card⟩ := exists_set_encard_eq_packingNumber hA_top
  obtain ⟨S₂, hS₂B, _, hS₂_sep, hS₂_card⟩ := exists_set_encard_eq_packingNumber hB_top
  rw [← hS₁_card, ← hS₂_card]
  exact hpair S₁ hS₁A hS₁_sep S₂ hS₂B hS₂_sep

private lemma exists_lt_packingNumber_of_lt_lowerBoxDim {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} (hS_bdd : Bornology.IsBounded S) {a : ℝ≥0} (ha : (a : ℝ≥0∞) < lowerBoxDim S) :
    ∀ C : ℝ≥0, ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ δ₀ →
      (↑(C * ε⁻¹ ^ (a : ℝ)) : ℝ≥0∞) < (packingNumber ε S : ℝ≥0∞) := by
  intro C
  by_contra! hnot
  have hlow : HasLowerBoxScaling C a S := by
    refine ⟨hS_bdd, fun δ hδ ↦ ?_⟩
    obtain ⟨ε, hε0, hεδ, hle⟩ := hnot δ hδ
    exact ⟨ε, hε0, hεδ, (ENat.toENNReal_mono (coveringNumber_le_packingNumber ε S)).trans hle⟩
  exact ha.not_ge (lowerBoxDim_le_of_hasLowerBoxScaling hlow)

/-- Product superadditivity for `Metric.lowerBoxDim`: for nonempty subsets $A \subseteq X$ and
$B \subseteq Y$,
$\underline{\dim}_{\mathrm{B}}(A) + \underline{\dim}_{\mathrm{B}}(B) \le
\underline{\dim}_{\mathrm{B}}(A \times B)$. -/
theorem lowerBoxDim_add_lowerBoxDim_le_lowerBoxDim_prod {A : Set X} {B : Set Y}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    lowerBoxDim A + lowerBoxDim B ≤ lowerBoxDim (A ×ˢ B) := by
  -- Step 1: Handle zero-dimension factors and extract boundedness from product scaling.
  rcases eq_or_ne (lowerBoxDim A) 0 with hA0 | hA_ne
  · rw [hA0, zero_add]; exact lowerBoxDim_prod_ge_right hA
  rcases eq_or_ne (lowerBoxDim B) 0 with hB0 | hB_ne
  · rw [hB0, add_zero]; exact lowerBoxDim_prod_ge_left hB
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  have hA_bdd : Bornology.IsBounded A := by
    have h := (LipschitzWith.prod_fst (α := X) (β := Y)).isBounded_image hC.1
    rwa [fst_image_prod A hB] at h
  have hB_bdd : Bornology.IsBounded B := by
    have h := (LipschitzWith.prod_snd (α := X) (β := Y)).isBounded_image hC.1
    rwa [snd_image_prod hA B] at h
  -- Step 2: Approximate `lowerBoxDim A + lowerBoxDim B` from below by `a + b` in `ℝ≥0`.
  refine le_of_forall_lt fun t ht ↦ ?_
  have hA_pos : 0 < lowerBoxDim A := pos_iff_ne_zero.mpr hA_ne
  have hB_pos : 0 < lowerBoxDim B := pos_iff_ne_zero.mpr hB_ne
  obtain ⟨a, b, ha_lt, hb_lt, ht_lt⟩ :
      ∃ a b : ℝ≥0, (a : ℝ≥0∞) < lowerBoxDim A ∧ (b : ℝ≥0∞) < lowerBoxDim B ∧
        t < (a : ℝ≥0∞) + (b : ℝ≥0∞) := by
    have hsup : lowerBoxDim A + lowerBoxDim B =
        ⨆ (a : ℝ≥0) (_ : (a : ℝ≥0∞) < lowerBoxDim A)
          (b : ℝ≥0) (_ : (b : ℝ≥0∞) < lowerBoxDim B), ((a : ℝ≥0∞) + (b : ℝ≥0∞)) := by
      refine le_antisymm ?_ (iSup₂_le fun a ha ↦ iSup₂_le fun b hb ↦ add_le_add ha.le hb.le)
      have hA_eq : lowerBoxDim A = ⨆ (a : ℝ≥0) (_ : (a : ℝ≥0∞) < lowerBoxDim A), (a : ℝ≥0∞) := by
        refine le_antisymm (le_of_forall_lt fun x hx ↦ ?_) (iSup₂_le fun a ha ↦ ha.le)
        obtain ⟨a, hxa, haA⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx
        exact hxa.trans_le (le_iSup₂_of_le a haA le_rfl)
      have hB_eq : lowerBoxDim B = ⨆ (b : ℝ≥0) (_ : (b : ℝ≥0∞) < lowerBoxDim B), (b : ℝ≥0∞) := by
        refine le_antisymm (le_of_forall_lt fun x hx ↦ ?_) (iSup₂_le fun b hb ↦ hb.le)
        obtain ⟨b, hxb, hbB⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx
        exact hxb.trans_le (le_iSup₂_of_le b hbB le_rfl)
      obtain ⟨a₀, _, ha₀⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hA_pos
      obtain ⟨b₀, _, hb₀⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hB_pos
      have : Nonempty {a : ℝ≥0 // (a : ℝ≥0∞) < lowerBoxDim A} := ⟨⟨a₀, ha₀⟩⟩
      have : Nonempty {b : ℝ≥0 // (b : ℝ≥0∞) < lowerBoxDim B} := ⟨⟨b₀, hb₀⟩⟩
      conv_lhs => rw [hA_eq, hB_eq, iSup_subtype', iSup_subtype', ENNReal.iSup_add]
      refine iSup_le fun ⟨a, ha⟩ ↦ ?_
      rw [ENNReal.add_iSup]
      exact iSup_le fun ⟨b, hb⟩ ↦ le_iSup₂_of_le a ha (le_iSup₂_of_le b hb le_rfl)
    rw [hsup, lt_iSup_iff] at ht
    obtain ⟨a, ha⟩ := ht
    simp only [lt_iSup_iff] at ha
    obtain ⟨ha_lt, b, hb_lt, ht_lt⟩ := ha
    exact ⟨a, b, ha_lt, hb_lt, ht_lt⟩
  -- Step 3: Choose a scale `ε` witness in the lower scaling sequence beating `s < a + b`.
  suffices hs_ge : (a : ℝ≥0∞) + (b : ℝ≥0∞) ≤ (s : ℝ≥0∞) from lt_of_lt_of_le ht_lt hs_ge
  by_contra! hs_lt
  have hdiff_pos : 0 < ((a + b : ℝ≥0) : ℝ) - (s : ℝ) := by
    have : (s : ℝ≥0∞) < ((a + b : ℝ≥0) : ℝ≥0∞) := by simpa only [ENNReal.coe_add] using hs_lt
    exact sub_pos.mpr (by exact_mod_cast ENNReal.coe_lt_coe.mp this)
  obtain ⟨δA, hδA_pos, hpackA⟩ := exists_lt_packingNumber_of_lt_lowerBoxDim hA_bdd ha_lt 1
  obtain ⟨δB, hδB_pos, hpackB⟩ := exists_lt_packingNumber_of_lt_lowerBoxDim hB_bdd hb_lt 1
  let K : ℝ := max ((C : ℝ) * (2 : ℝ) ^ ((a + b : ℝ≥0) : ℝ)) 0 + 1
  have hK_pos : 0 < K := by positivity
  let δ₁ : ℝ := min (min ((δA : ℝ) / 2) ((δB : ℝ) / 2)) (K ^ (-(((a + b : ℝ≥0) : ℝ) - (s : ℝ))⁻¹))
  have hδ₁_pos : 0 < δ₁ :=
    lt_min (lt_min (half_pos (NNReal.coe_pos.mpr hδA_pos)) (half_pos (NNReal.coe_pos.mpr hδB_pos)))
      (Real.rpow_pos_of_pos hK_pos _)
  obtain ⟨ε, hε0, hεδ₁, hcov⟩ := hC.2 (Real.toNNReal_pos.mpr hδ₁_pos)
  have hε_real_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε0
  have hε_le_δ₁ : (ε : ℝ) ≤ δ₁ := by
    have := NNReal.coe_le_coe.mpr hεδ₁
    rwa [Real.coe_toNNReal _ hδ₁_pos.le] at this
  have h2ε_pos : 0 < 2 * ε := mul_pos two_pos hε0
  have h2ε_le_δA : 2 * ε ≤ δA := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat]
    linarith [hε_le_δ₁.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have h2ε_le_δB : 2 * ε ≤ δB := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat]
    linarith [hε_le_δ₁.trans ((min_le_left _ _).trans (min_le_right _ _))]
  have hltA := hpackA (2 * ε) h2ε_pos h2ε_le_δA
  have hltB := hpackB (2 * ε) h2ε_pos h2ε_le_δB
  -- Step 4: Multiply packing lower bounds on `A` and `B` to contradict product covering.
  have hmul_le : ((1 * (2 * ε)⁻¹ ^ (a : ℝ) : ℝ≥0) : ℝ≥0∞) * ↑(1 * (2 * ε)⁻¹ ^ (b : ℝ)) ≤
      (coveringNumber ε (A ×ˢ B) : ℝ≥0∞) := by
    calc
      ((1 * (2 * ε)⁻¹ ^ (a : ℝ) : ℝ≥0) : ℝ≥0∞) * ↑(1 * (2 * ε)⁻¹ ^ (b : ℝ))
        ≤ (packingNumber (2 * ε) A : ℝ≥0∞) * (packingNumber (2 * ε) B : ℝ≥0∞) :=
          mul_le_mul' hltA.le hltB.le
      _ = ((packingNumber (2 * ε) A * packingNumber (2 * ε) B : ℕ∞) : ℝ≥0∞) :=
          (ENat.toENNReal_mul _ _).symm
      _ ≤ (packingNumber (2 * ε) (A ×ˢ B) : ℝ≥0∞) :=
          ENat.toENNReal_mono (packingNumber_mul_le_packingNumber_prod (2 * ε) A B)
      _ ≤ (externalCoveringNumber ε (A ×ˢ B) : ℝ≥0∞) :=
          ENat.toENNReal_mono (packingNumber_two_mul_le_externalCoveringNumber ε (A ×ˢ B))
      _ ≤ (coveringNumber ε (A ×ˢ B) : ℝ≥0∞) :=
          ENat.toENNReal_mono (externalCoveringNumber_le_coveringNumber ε (A ×ˢ B))
  have hcomb : ((1 * (2 * ε)⁻¹ ^ (a : ℝ) : ℝ≥0) : ℝ≥0∞) * ↑(1 * (2 * ε)⁻¹ ^ (b : ℝ)) ≤
      ↑(C * ε⁻¹ ^ (s : ℝ)) := hmul_le.trans hcov
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
  push_cast at hcomb
  rw [one_mul, one_mul, ← Real.rpow_add (inv_pos.mpr (mul_pos zero_lt_two hε_real_pos))] at hcomb
  have hlhs : ((2 * (ε : ℝ))⁻¹) ^ ((a : ℝ) + (b : ℝ)) =
      (2 : ℝ) ^ (-((a + b : ℝ≥0) : ℝ)) * (ε : ℝ) ^ (-((a + b : ℝ≥0) : ℝ)) := by
    rw [mul_inv, Real.mul_rpow (inv_nonneg.mpr zero_le_two) (inv_nonneg.mpr hε_real_pos.le),
      Real.inv_rpow zero_le_two, Real.inv_rpow hε_real_pos.le,
      ← Real.rpow_neg zero_le_two, ← Real.rpow_neg hε_real_pos.le, NNReal.coe_add]
  have hrhs : (C : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) = (C : ℝ) * (ε : ℝ) ^ (-(s : ℝ)) := by
    rw [Real.inv_rpow hε_real_pos.le, ← Real.rpow_neg hε_real_pos.le]
  rw [hlhs, hrhs] at hcomb
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ ((a + b : ℝ≥0) : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  have hmul2 := mul_le_mul_of_nonneg_left hcomb h2pow_pos.le
  rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul] at hmul2
  have hK_le : K ≤ (ε : ℝ) ^ (-(((a + b : ℝ≥0) : ℝ) - (s : ℝ))) := by
    have h1 : (ε : ℝ) ≤ K ^ (-(((a + b : ℝ≥0) : ℝ) - (s : ℝ))⁻¹) :=
      hε_le_δ₁.trans (min_le_right _ _)
    have h2 := Real.rpow_le_rpow_of_nonpos hε_real_pos h1 (neg_nonpos.mpr hdiff_pos.le)
    rw [← Real.rpow_mul hK_pos.le, neg_mul_neg, inv_mul_cancel₀ hdiff_pos.ne', Real.rpow_one] at h2
    exact h2
  have hexp_eq : -((a + b : ℝ≥0) : ℝ) =
      -(s : ℝ) + (-(((a + b : ℝ≥0) : ℝ) - (s : ℝ))) := by ring
  rw [hexp_eq, Real.rpow_add hε_real_pos] at hmul2
  have hεs_pos : 0 < (ε : ℝ) ^ (-(s : ℝ)) := Real.rpow_pos_of_pos hε_real_pos _
  have hC_lt_K : (C : ℝ) * (2 : ℝ) ^ ((a + b : ℝ≥0) : ℝ) < K := by
    linarith [le_max_left ((C : ℝ) * (2 : ℝ) ^ ((a + b : ℝ≥0) : ℝ)) 0]
  have hgt : (2 : ℝ) ^ ((a + b : ℝ≥0) : ℝ) * ((C : ℝ) * (ε : ℝ) ^ (-(s : ℝ))) <
      (ε : ℝ) ^ (-(s : ℝ)) * (ε : ℝ) ^ (-(((a + b : ℝ≥0) : ℝ) - (s : ℝ))) := by
    calc
      (2 : ℝ) ^ ((a + b : ℝ≥0) : ℝ) * ((C : ℝ) * (ε : ℝ) ^ (-(s : ℝ)))
        = ((C : ℝ) * (2 : ℝ) ^ ((a + b : ℝ≥0) : ℝ)) * (ε : ℝ) ^ (-(s : ℝ)) := by ring
      _ < K * (ε : ℝ) ^ (-(s : ℝ)) := mul_lt_mul_of_pos_right hC_lt_K hεs_pos
      _ ≤ (ε : ℝ) ^ (-(((a + b : ℝ≥0) : ℝ) - (s : ℝ))) * (ε : ℝ) ^ (-(s : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_le hεs_pos.le
      _ = (ε : ℝ) ^ (-(s : ℝ)) * (ε : ℝ) ^ (-(((a + b : ℝ≥0) : ℝ) - (s : ℝ))) := by ring
  linarith

/-- `Metric.lowerBoxDim` is identical under the $\ell^1$ sum product metric and the standard
$\ell^\infty$ max product metric on `X × Y`. -/
theorem lowerBoxDim_sumProd_eq (S : Set (X × Y)) :
    @lowerBoxDim (X × Y) (sumProdPseudoMetricSpace X Y) S = lowerBoxDim S := by
  have hbi : @BiLipschitzOnWith (X × Y) (X × Y) Prod.pseudoMetricSpaceMax.toPseudoEMetricSpace
      (sumProdPseudoMetricSpace X Y).toPseudoEMetricSpace 1 2 id S :=
    @BiLipschitzWith.biLipschitzOnWith (X × Y) (X × Y)
      Prod.pseudoMetricSpaceMax.toPseudoEMetricSpace
      (sumProdPseudoMetricSpace X Y).toPseudoEMetricSpace 1 2 id S
      (biLipschitzWith_id_sumProdPseudoMetricSpace X Y)
  simpa only [image_id] using @BiLipschitzOnWith.lowerBoxDim_image (X × Y) (X × Y)
    Prod.pseudoMetricSpaceMax (sumProdPseudoMetricSpace X Y) 1 2 id S hbi

/-- `Metric.packingDim` is identical under the $\ell^1$ sum product metric and the standard
$\ell^\infty$ max product metric on `X × Y`. -/
theorem packingDim_sumProd_eq (S : Set (X × Y)) :
    @packingDim (X × Y) (sumProdPseudoMetricSpace X Y) S = packingDim S := by
  have hbi : @BiLipschitzOnWith (X × Y) (X × Y) Prod.pseudoMetricSpaceMax.toPseudoEMetricSpace
      (sumProdPseudoMetricSpace X Y).toPseudoEMetricSpace 1 2 id S :=
    @BiLipschitzWith.biLipschitzOnWith (X × Y) (X × Y)
      Prod.pseudoMetricSpaceMax.toPseudoEMetricSpace
      (sumProdPseudoMetricSpace X Y).toPseudoEMetricSpace 1 2 id S
      (biLipschitzWith_id_sumProdPseudoMetricSpace X Y)
  simpa only [image_id] using @BiLipschitzOnWith.packingDim_image (X × Y) (X × Y)
    Prod.pseudoMetricSpaceMax (sumProdPseudoMetricSpace X Y) 1 2 id S hbi

/-- Exact product additivity when lower and upper box-counting dimensions coincide on both nonempty
factors: $\underline{\dim}_{\mathrm{B}}(A \times B) = \overline{\dim}_{\mathrm{B}}(A \times B) =
\overline{\dim}_{\mathrm{B}}(A) + \overline{\dim}_{\mathrm{B}}(B)$. -/
theorem lowerBoxDim_and_upperBoxDim_prod_eq_add {A : Set X} {B : Set Y}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hA_eq : lowerBoxDim A = upperBoxDim A) (hB_eq : lowerBoxDim B = upperBoxDim B) :
    lowerBoxDim (A ×ˢ B) = upperBoxDim A + upperBoxDim B ∧
      upperBoxDim (A ×ˢ B) = upperBoxDim A + upperBoxDim B := by
  have hlo : upperBoxDim A + upperBoxDim B ≤ lowerBoxDim (A ×ˢ B) := by
    rw [← hA_eq, ← hB_eq]
    exact lowerBoxDim_add_lowerBoxDim_le_lowerBoxDim_prod hA hB
  have hhi : upperBoxDim (A ×ˢ B) ≤ upperBoxDim A + upperBoxDim B := upperBoxDim_prod_le A B
  have hmid : lowerBoxDim (A ×ˢ B) ≤ upperBoxDim (A ×ˢ B) := lowerBoxDim_le_upperBoxDim (A ×ˢ B)
  exact ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

end ProductLowerBounds

/-! ### Concrete Witnesses on $\mathbb{R}$ and $\mathbb{R} \times \mathbb{R}$ -/

section ConcreteWitnesses

/-- Evaluation $\dim_{\mathrm{P}}([0, 1]) = 1$ via open-intersection invariance on the compact
interval $[0, 1] \subseteq \mathbb{R}$. -/
theorem packingDim_Icc_zero_one_via_open_invariant :
    packingDim (Icc (0 : ℝ) 1) = 1 := by
  have hopen : ∀ U : Set ℝ, IsOpen U → (Icc (0 : ℝ) 1 ∩ U).Nonempty →
      upperBoxDim (Icc (0 : ℝ) 1) ≤ upperBoxDim (Icc (0 : ℝ) 1 ∩ U) := by
    intro U hU ⟨x, hxI, hxU⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    have hsub_interval : ∃ a b : ℝ, a < b ∧ Icc a b ⊆ Icc (0 : ℝ) 1 ∩ U := by
      rcases le_or_gt x (1 / 2) with hx | hx
      · refine ⟨x, min (x + r / 2) 1, lt_min (by linarith) (by linarith), fun y hy ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
        · linarith [hxI.1, hy.1]
        · exact hy.2.trans (min_le_right _ _)
        · refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1], by linarith [hy.2.trans (min_le_left _ _)]⟩
      · refine ⟨max (x - r / 2) 0, x, max_lt (by linarith) (by linarith), fun y hy ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
        · exact (le_max_right _ _).trans hy.1
        · linarith [hxI.2, hy.2]
        · refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [(le_max_left _ _).trans hy.1], by linarith [hy.2]⟩
    obtain ⟨a, b, hab, hsub⟩ := hsub_interval
    let L : ℝ≥0 := Real.toNNReal (b - a)
    let f : ℝ → ℝ := fun t ↦ a + (b - a) * t
    have hf_img : f '' Icc (0 : ℝ) 1 = Icc a b := by
      ext y
      simp only [mem_image, mem_Icc, f]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨hya, hyb⟩
        refine ⟨(y - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (sub_pos.mpr hab)).mpr (by linarith)⟩, ?_⟩
        field_simp [(sub_pos.mpr hab).ne']
        ring
    have hf_bi : BiLipschitzOnWith L⁻¹ L f (Icc (0 : ℝ) 1) := by
      refine biLipschitzOnWith_iff_dist.mpr fun t _ t' _ ↦ ?_
      have hdist : dist (f t) (f t') = (b - a) * dist t t' := by
        dsimp [f]
        rw [Real.dist_eq, Real.dist_eq, show a + (b - a) * t - (a + (b - a) * t') =
          (b - a) * (t - t') by ring, abs_mul, abs_of_pos (sub_pos.mpr hab)]
      have hL_coe : (L : ℝ) = b - a := Real.coe_toNNReal _ (sub_pos.mpr hab).le
      rw [hdist, hL_coe]
      refine ⟨?_, le_rfl⟩
      rw [NNReal.coe_inv, hL_coe, inv_mul_cancel_left₀ (sub_pos.mpr hab).ne']
    have hdim_ab : upperBoxDim (Icc a b) = upperBoxDim (Icc (0 : ℝ) 1) := by
      rw [← hf_img, hf_bi.upperBoxDim_image]
    exact hdim_ab ▸ upperBoxDim_mono hsub
  rw [packingDim_eq_upperBoxDim_of_isCompact_of_forall_isOpen isCompact_Icc hopen,
    upperBoxDim_Icc_zero_one]

/-- Exact evaluation $\underline{\dim}_{\mathrm{B}}([0, 1] \times [0, 1]) = 2$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem lowerBoxDim_prod_Icc_zero_one :
    lowerBoxDim (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 2 := by
  have h := (lowerBoxDim_and_upperBoxDim_prod_eq_add
    (nonempty_Icc.mpr zero_le_one) (nonempty_Icc.mpr zero_le_one)
    (lowerBoxDim_Icc_zero_one.trans upperBoxDim_Icc_zero_one.symm)
    (lowerBoxDim_Icc_zero_one.trans upperBoxDim_Icc_zero_one.symm)).1
  rw [h, upperBoxDim_Icc_zero_one]
  norm_num

/-- Exact evaluation $\overline{\dim}_{\mathrm{B}}([0, 1] \times [0, 1]) = 2$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem upperBoxDim_prod_Icc_zero_one :
    upperBoxDim (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 2 := by
  have h := (lowerBoxDim_and_upperBoxDim_prod_eq_add
    (nonempty_Icc.mpr zero_le_one) (nonempty_Icc.mpr zero_le_one)
    (lowerBoxDim_Icc_zero_one.trans upperBoxDim_Icc_zero_one.symm)
    (lowerBoxDim_Icc_zero_one.trans upperBoxDim_Icc_zero_one.symm)).2
  rw [h, upperBoxDim_Icc_zero_one]
  norm_num

end ConcreteWitnesses

end Metric

end
