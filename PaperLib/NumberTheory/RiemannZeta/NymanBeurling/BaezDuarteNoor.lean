/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.NoorLog

import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.MellinRealization
import PaperLib.NumberTheory.RiemannHypothesis.MoebiusMollification

/-!
# The Báez-Duarte–Bagchi–Noor Completeness Theorem on $H^2(\mathbb{D})$

This module proves the sufficiency direction of the Nyman–Beurling–Báez-Duarte–Noor Hardy-space
characterization of the Riemann Hypothesis (`baezDuarte_noor_completeness`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), together with its two-way and three-way
equivalences:

* `PaperLib.HardySpace.baezDuarte_noor_completeness`: if `RiemannHypothesis` holds, then Noor's
  subspace `noorSpan` $= \mathrm{span}_{\mathbb{C}}\{h_k : k \ge 2\}$ is dense in
  `TauCeti.HardySpace` (Nyman 1950; Beurling 1955; Balazard–Saias–Yor 1999; Báez-Duarte 2003;
  Bagchi 2006; Noor 2019).
* `PaperLib.HardySpace.noorSpan_topologicalClosure_eq_top_iff_riemannHypothesis`:
  $\overline{\mathcal{N}} = \top \iff \mathrm{RH}$.
* `PaperLib.HardySpace.exists_mem_topologicalClosure_noorSpan_cyclic_iff_riemannHypothesis`:
  existence of a $\mathcal{W}$-cyclic vector in $\overline{\mathcal{N}}$ is equivalent to
  `RiemannHypothesis`.
* `PaperLib.HardySpace.noor_completeness_tfae`: Noor's three-way equivalence (`List.TFAE`) between
  existence of a nonzero $\mathcal{W}$-cyclic vector in $\overline{\mathcal{N}}$, density
  $\overline{\mathcal{N}} = \top$, and `RiemannHypothesis`.

The proof transports `TauCeti.HardySpace` to $L^2(\mathbb{R}, \frac{dt}{2\pi})$ along the
critical line via `toMellinL2` and `MeasureTheory.mellinPlancherelₗᵢ`, and approximates
$-e_0 = -1$ by truncated Möbius Dirichlet combinations $-\sum_{k=1}^N \mu(k) k^{-1-\delta} h_k$
using `RiemannHypothesis.tendsto_zetaHalfDiv_mul_moebiusPartialSum_sub_invZeta_Lp`,
`RiemannHypothesis.exists_delta_memLp_and_tendsto_zetaRatioSubDiv_Lp`, and
`RiemannHypothesis.tendsto_inv_riemannZeta_one_add_zero`.

## Main declarations

* `PaperLib.HardySpace.baezDuarte_noor_completeness`:
  `RiemannHypothesis → noorSpan.topologicalClosure = ⊤`.
* `PaperLib.HardySpace.noorSpan_topologicalClosure_eq_top_iff_riemannHypothesis`:
  `noorSpan.topologicalClosure = ⊤ ↔ RiemannHypothesis`.
* `PaperLib.HardySpace.exists_mem_topologicalClosure_noorSpan_cyclic_iff_riemannHypothesis`:
  $\mathcal{W}$-cyclicity in $\overline{\mathcal{N}}$ iff `RiemannHypothesis`.
* `PaperLib.HardySpace.noor_completeness_tfae`: three-way `List.TFAE` reformulation of
  `RiemannHypothesis`.

## References

* B. Nyman (1950), dilation closure characterization in $L^2(0, 1)$.
* A. Beurling, *A closure problem related to the Riemann zeta-function*, Proc. Natl. Acad. Sci.
  41 (1955).
* M. Balazard, E. Saias, and M. Yor (1999), integral representation and Hardy-space
  reformulation of the Nyman–Beurling criterion.
* L. Báez-Duarte, *Rend. Lincei Mat. Appl.* 14 (2003), 5–11.
* B. Bagchi, *On Nyman, Beurling and Baez-Duarte's Hilbert space reformulation of the Riemann
  hypothesis*, Proc. Indian Acad. Sci. (Math. Sci.) 116 (2006), Theorem 1.
* S. Waleed Noor, *A Hardy space analysis of the Báez-Duarte criterion for the RH*, Adv. Math.
  350 (2019), 242–255, Theorem 8.
* Christopher Felder, *Forward operator monoids*, arXiv:2409.16489 (2024) (source licensed under
  CC BY 4.0).
-/

open Complex Filter MeasureTheory
open TauCeti

namespace PaperLib.HardySpace

private lemma ae_coeFn_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → MeasureTheory.Lp ℂ 2 MeasureTheory.mellinVerticalMeasure) :
    (↑(∑ i ∈ s, f i) : ℝ → ℂ) =ᵐ[MeasureTheory.mellinVerticalMeasure]
      fun t : ℝ ↦ ∑ i ∈ s, (f i : ℝ → ℂ) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 2 MeasureTheory.mellinVerticalMeasure] with t ht
    simpa using ht
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [MeasureTheory.Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t ht1 ht2
    rw [ht1, Pi.add_apply, ht2, Finset.sum_insert ha]

private lemma ae_ball_finset {ι : Type*} (s : Finset ι) (P : ι → ℝ → Prop)
    (hP : ∀ i ∈ s, ∀ᵐ t : ℝ ∂MeasureTheory.mellinVerticalMeasure, P i t) :
    ∀ᵐ t : ℝ ∂MeasureTheory.mellinVerticalMeasure, ∀ i ∈ s, P i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hi ↦ absurd hi (Finset.notMem_empty _)
  | @insert a s ha ih =>
    have haP : ∀ᵐ t : ℝ ∂MeasureTheory.mellinVerticalMeasure, P a t :=
      hP a (Finset.mem_insert_self a s)
    have hsP : ∀ᵐ t : ℝ ∂MeasureTheory.mellinVerticalMeasure, ∀ i ∈ s, P i t :=
      ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    filter_upwards [haP, hsP] with t hta hts i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hta
    · exact hts i his

private lemma neg_hardyBasis_zero_mem_topologicalClosure_noorSpan (hRH : RiemannHypothesis) :
    -hardyBasis 0 ∈ noorSpan.topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  let Φ : HardySpace →ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 MeasureTheory.mellinVerticalMeasure :=
    (MeasureTheory.mellinPlancherelₗᵢ ℂ (1 / 2)).toLinearIsometry.comp toMellinL2
  have hf0_mem : MemLp
      (fun t : ℝ ↦
        riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
      2 MeasureTheory.mellinVerticalMeasure :=
    RiemannHypothesis.memLp_zetaHalfDiv_mellinVerticalMeasure hRH
  set f0Lp : MeasureTheory.Lp ℂ 2 MeasureTheory.mellinVerticalMeasure := hf0_mem.toLp _
  set Mζ : ℝ := ‖f0Lp‖ + 1
  have hMζ_pos : 0 < Mζ := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hratio_mem, hratio_small⟩ :=
    RiemannHypothesis.exists_delta_memLp_and_tendsto_zetaRatioSubDiv_Lp hRH
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    RiemannHypothesis.tendsto_inv_riemannZeta_one_add_zero (ε / (6 * Mζ)) (by positivity)
  obtain ⟨δ, hδ_pos, hδ_le_δ₀, hδ_le_half, hratio_lt⟩ :=
    hratio_small (δ₁ := δ₁ / 2) (by positivity) (ε / 3) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := hδ_le_δ₀.trans hδ₀_le
  have hinv_lt : ‖(riemannZeta (1 + (δ : ℂ)))⁻¹‖ < ε / (6 * Mζ) := by
    have hlt := hδ₁_bound hδ_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      linarith)
    simpa [Complex.dist_eq] using hlt
  have hs_re : 1 < ((1 : ℂ) + (δ : ℂ)).re := by simp [hδ_pos]
  have htend_M := RiemannHypothesis.tendsto_moebiusPartialSum_of_one_lt_re hs_re
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend_M.eventually
    (Metric.ball_mem_nhds (riemannZeta (1 + (δ : ℂ)))⁻¹ (by positivity : 0 < ε / (6 * Mζ))))
  obtain ⟨N₂, _hN₂_pos, hN₂⟩ :=
    RiemannHypothesis.tendsto_zetaHalfDiv_mul_moebiusPartialSum_sub_invZeta_Lp
      hRH hδ_pos hδ_le_quarter (by positivity : 0 < ε / 3)
  set N : ℕ := max N₁ N₂
  have hM_norm_lt : ‖RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ))‖ < ε / (3 * Mζ) := by
    have hdist : dist (RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ)))
        (riemannZeta (1 + (δ : ℂ)))⁻¹ < ε / (6 * Mζ) :=
      hN₁ N (le_max_left N₁ N₂)
    rw [Complex.dist_eq] at hdist
    calc ‖RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ))‖
        = ‖(RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ)) -
              (riemannZeta (1 + (δ : ℂ)))⁻¹) + (riemannZeta (1 + (δ : ℂ)))⁻¹‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ)) -
              (riemannZeta (1 + (δ : ℂ)))⁻¹‖ + ‖(riemannZeta (1 + (δ : ℂ)))⁻¹‖ := norm_add_le _ _
      _ < ε / (6 * Mζ) + ε / (6 * Mζ) := add_lt_add hdist hinv_lt
      _ = ε / (3 * Mζ) := by ring
  let v : HardySpace := - ∑ k ∈ Finset.Icc 1 N,
    ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ))) • noorLog k
  have hv_mem : v ∈ (noorSpan : Set HardySpace) :=
    noorSpan.neg_mem (noorSpan.sum_mem fun k hk ↦
      noorSpan.smul_mem _ (noorLog_mem_noorSpan (Finset.mem_Icc.mp hk).1))
  refine ⟨v, hv_mem, ?_⟩
  have hmoll_mem := RiemannHypothesis.memLp_zetaHalfDiv_mul_moebiusPartialSum_sub_invZeta
    hRH hδ_pos hδ_le_quarter N
  let T₁ : MeasureTheory.Lp ℂ 2 MeasureTheory.mellinVerticalMeasure := hmoll_mem.toLp _
  let T₂ : MeasureTheory.Lp ℂ 2 MeasureTheory.mellinVerticalMeasure :=
    (hratio_mem hδ_pos hδ_le_δ₀).toLp _
  let T₃ : MeasureTheory.Lp ℂ 2 MeasureTheory.mellinVerticalMeasure :=
    (RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ))) • f0Lp
  have hT₁_lt : ‖T₁‖ < ε / 3 := hN₂ N (le_max_right N₁ N₂) hmoll_mem
  have hT₂_lt : ‖T₂‖ < ε / 3 := hratio_lt (hratio_mem hδ_pos hδ_le_δ₀)
  have hT₃_lt : ‖T₃‖ < ε / 3 := by
    dsimp only [T₃]
    rw [norm_smul]
    calc ‖RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ))‖ * ‖f0Lp‖
        ≤ ‖RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ))‖ * Mζ :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg f0Lp]) (norm_nonneg _)
      _ < (ε / (3 * Mζ)) * Mζ := mul_lt_mul_of_pos_right hM_norm_lt hMζ_pos
      _ = ε / 3 := by field_simp [hMζ_pos.ne']
  have hΦ_eq : Φ v - Φ (-hardyBasis 0) = T₁ + T₂ - T₃ := by
    apply MeasureTheory.Lp.ext
    have hΦv_lp : Φ v = - ∑ k ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ))) • Φ (noorLog k) := by
      dsimp only [v]
      rw [map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact map_smul Φ _ _
    let fsum : MeasureTheory.Lp ℂ 2 MeasureTheory.mellinVerticalMeasure :=
      ∑ k ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ))) • Φ (noorLog k)
    have hae_noor : ∀ᵐ t : ℝ ∂MeasureTheory.mellinVerticalMeasure,
        ∀ k ∈ Finset.Icc 1 N,
          (Φ (noorLog k) : ℝ → ℂ) t =
            ((1 - (k : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) /
              ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
              riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
      ae_ball_finset (Finset.Icc 1 N) _ fun k hk ↦
        mellinPlancherel_toMellinL2_noorLog_ae (Finset.mem_Icc.mp hk).1
    have hae_smul : ∀ k ∈ Finset.Icc 1 N,
        (↑(((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ))) • Φ (noorLog k)) :
          ℝ → ℂ) =ᵐ[MeasureTheory.mellinVerticalMeasure]
          fun t : ℝ ↦
            ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ))) *
              (Φ (noorLog k) : ℝ → ℂ) t :=
      fun k _ ↦ MeasureTheory.Lp.coeFn_smul _ _
    have hae_smul_all := ae_ball_finset (Finset.Icc 1 N) _ hae_smul
    filter_upwards [
      MeasureTheory.Lp.coeFn_sub (Φ v) (Φ (-hardyBasis 0)),
      show (Φ v : ℝ → ℂ) =ᵐ[MeasureTheory.mellinVerticalMeasure] fun t : ℝ ↦ -(fsum : ℝ → ℂ) t
        from hΦv_lp ▸ MeasureTheory.Lp.coeFn_neg fsum,
      ae_coeFn_finset_sum (Finset.Icc 1 N) (fun k ↦
        ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ))) • Φ (noorLog k)),
      hae_smul_all, hae_noor, mellinPlancherel_toMellinL2_neg_hardyBasis_zero_ae,
      MeasureTheory.Lp.coeFn_sub (T₁ + T₂) T₃, MeasureTheory.Lp.coeFn_add T₁ T₂,
      hmoll_mem.coeFn_toLp, (hratio_mem hδ_pos hδ_le_δ₀).coeFn_toLp,
      MeasureTheory.Lp.coeFn_smul (RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ))) f0Lp,
      hf0_mem.coeFn_toLp] with
      t hsub_lhs hneg_v hsum_v hsmul_v hnoor hbase hsub_rhs hadd_rhs hT₁ hT₂ hT₃ hf₀
    change (Φ (-hardyBasis 0) : ℝ → ℂ) t = ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)⁻¹ at hbase
    rw [hsub_lhs, Pi.sub_apply, hneg_v, hsum_v, hbase, hsub_rhs, Pi.sub_apply, hadd_rhs,
      Pi.add_apply, hT₁, hT₂, hT₃, Pi.smul_apply, smul_eq_mul, hf₀]
    have hsum_eval : ∑ k ∈ Finset.Icc 1 N,
        (↑(((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ))) • Φ (noorLog k)) :
          ℝ → ℂ) t =
        ∑ k ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ))) *
            (((1 - (k : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) /
              ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
              riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hsmul_v k hk, hnoor k hk]
    rw [hsum_eval]
    set s_t : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    set w_t : ℂ := (1 / 2 + (δ : ℂ)) + (t : ℂ) * Complex.I
    have hw_ne1 : w_t ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [w_t, add_re, div_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, one_re] at hre
      linarith
    have hinv_eq : RiemannHypothesis.invZeta w_t = (riemannZeta w_t)⁻¹ :=
      RiemannHypothesis.invZeta_eq_inv_riemannZeta hw_ne1
    have hterm_eq : ∀ k ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ))) *
          (((1 - (k : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) / s_t) * riemannZeta s_t) =
        ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ)) -
          (ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ w_t) *
            (riemannZeta s_t / s_t) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow : (k : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) / (k : ℂ) ^ (1 + (δ : ℂ)) =
          ((k : ℂ) ^ w_t)⁻¹ := by
        rw [← Complex.cpow_sub _ _ hk_ne, ← Complex.cpow_neg]
        congr 1
        dsimp only [w_t]
        ring
      calc ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ))) *
              (((1 - (k : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) / s_t) * riemannZeta s_t)
          = ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ)) -
              (ArithmeticFunction.moebius k : ℂ) *
                ((k : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) /
                  (k : ℂ) ^ (1 + (δ : ℂ)))) * (riemannZeta s_t / s_t) := by ring
        _ = ((ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ (1 + (δ : ℂ)) -
              (ArithmeticFunction.moebius k : ℂ) / (k : ℂ) ^ w_t) *
              (riemannZeta s_t / s_t) := by
          rw [hpow]; ring
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, Finset.sum_sub_distrib,
      ← RiemannHypothesis.moebiusPartialSum_def N (1 + (δ : ℂ)),
      ← RiemannHypothesis.moebiusPartialSum_def N w_t, hinv_eq]
    have hmid : (riemannZeta s_t / s_t) * (- (riemannZeta w_t)⁻¹) +
        (riemannZeta s_t / riemannZeta w_t) / s_t = 0 := by
      ring
    calc -((RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ)) -
            RiemannHypothesis.moebiusPartialSum N w_t) * (riemannZeta s_t / s_t)) - s_t⁻¹
        = (riemannZeta s_t / s_t) * RiemannHypothesis.moebiusPartialSum N w_t - s_t⁻¹ -
            RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ)) * (riemannZeta s_t / s_t) := by
          ring
      _ = (riemannZeta s_t / s_t) * (RiemannHypothesis.moebiusPartialSum N w_t -
              (riemannZeta w_t)⁻¹) +
            (riemannZeta s_t / riemannZeta w_t - 1) / s_t -
            RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ)) * (riemannZeta s_t / s_t) := by
          calc (riemannZeta s_t / s_t) * RiemannHypothesis.moebiusPartialSum N w_t - s_t⁻¹ -
                  RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ)) *
                    (riemannZeta s_t / s_t)
              = (riemannZeta s_t / s_t) * RiemannHypothesis.moebiusPartialSum N w_t +
                  ((riemannZeta s_t / s_t) * (-(riemannZeta w_t)⁻¹) +
                    (riemannZeta s_t / riemannZeta w_t) / s_t) -
                  s_t⁻¹ -
                  RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ)) *
                    (riemannZeta s_t / s_t) := by rw [hmid]; ring
            _ = (riemannZeta s_t / s_t) *
                    (RiemannHypothesis.moebiusPartialSum N w_t - (riemannZeta w_t)⁻¹) +
                  (riemannZeta s_t / riemannZeta w_t - 1) / s_t -
                  RiemannHypothesis.moebiusPartialSum N (1 + (δ : ℂ)) *
                    (riemannZeta s_t / s_t) := by ring
  calc dist (-hardyBasis 0) v
      = dist v (-hardyBasis 0) := dist_comm _ _
    _ = ‖v - (-hardyBasis 0)‖ := dist_eq_norm _ _
    _ = ‖Φ (v - (-hardyBasis 0))‖ := (Φ.norm_map _).symm
    _ = ‖Φ v - Φ (-hardyBasis 0)‖ := by rw [map_sub]
    _ = ‖T₁ + T₂ - T₃‖ := by rw [hΦ_eq]
    _ ≤ ‖T₁ + T₂‖ + ‖T₃‖ := norm_sub_le _ _
    _ ≤ (‖T₁‖ + ‖T₂‖) + ‖T₃‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hT₁_lt hT₂_lt) hT₃_lt
    _ = ε := by ring

public section
noncomputable section

/-- **Báez-Duarte–Bagchi–Noor Completeness Theorem** (Nyman 1950; Beurling 1955;
Balazard–Saias–Yor 1999; Báez-Duarte 2003, *Rend. Lincei Mat. Appl.* 14, 5–11; Bagchi 2006,
*Proc. Indian Acad. Sci. (Math. Sci.)* 116, Theorem 1; Noor 2019, *Adv. Math.* 350, 242–255,
Theorem 8): if the Riemann Hypothesis holds, then the linear span `noorSpan` of
$\{h_k : k \ge 2\}$ is dense in `HardySpace`. -/
theorem baezDuarte_noor_completeness :
    RiemannHypothesis → noorSpan.topologicalClosure = ⊤ := by
  intro hRH
  have hzero : hardyBasis 0 ∈ noorSpan.topologicalClosure := by
    simpa using noorSpan.topologicalClosure.neg_mem
      (neg_hardyBasis_zero_mem_topologicalClosure_noorSpan hRH)
  have hsub : Submodule.span ℂ (Set.range fun n : ℕ+ ↦ noorOp n (hardyBasis 0)) ≤
      noorSpan.topologicalClosure := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    exact noorOp_mem_topologicalClosure_noorSpan n hzero
  have hcl := Submodule.topologicalClosure_minimal _ hsub
    (Submodule.isClosed_topologicalClosure _)
  rw [topologicalClosure_span_noorOp_hardyBasis_zero] at hcl
  exact top_unique hcl

/-- Noor's Hardy-space completeness characterization of the Riemann Hypothesis:
$\overline{\mathcal{N}} = H^2(\mathbb{D})$ if and only if `RiemannHypothesis` holds. -/
theorem noorSpan_topologicalClosure_eq_top_iff_riemannHypothesis :
    noorSpan.topologicalClosure = ⊤ ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_noorSpan_topologicalClosure_eq_top, baezDuarte_noor_completeness⟩

/-- Existence of a $\mathcal{W}$-cyclic vector inside $\overline{\mathcal{N}}$ is equivalent to
`RiemannHypothesis`. -/
theorem exists_mem_topologicalClosure_noorSpan_cyclic_iff_riemannHypothesis :
    (∃ f ∈ noorSpan.topologicalClosure,
      (Submodule.span ℂ (Set.range fun n : ℕ+ ↦ noorOp n f)).topologicalClosure = ⊤) ↔
      RiemannHypothesis :=
  exists_mem_topologicalClosure_noorSpan_cyclic_iff.trans
    noorSpan_topologicalClosure_eq_top_iff_riemannHypothesis

/-- **Noor's Three-Way Equivalence for the Riemann Hypothesis** (`List.TFAE`):
(1) $\overline{\mathcal{N}}$ contains a nonzero $\mathcal{W}$-cyclic vector,
(2) $\overline{\mathcal{N}} = H^2(\mathbb{D})$, and
(3) `RiemannHypothesis`. -/
theorem noor_completeness_tfae :
    List.TFAE [
      ∃ f ∈ noorSpan.topologicalClosure,
        f ≠ 0 ∧ (Submodule.span ℂ (Set.range fun n : ℕ+ ↦ noorOp n f)).topologicalClosure = ⊤,
      noorSpan.topologicalClosure = ⊤,
      RiemannHypothesis] := by
  have h12 : (∃ f ∈ noorSpan.topologicalClosure,
      f ≠ 0 ∧ (Submodule.span ℂ (Set.range fun n : ℕ+ ↦ noorOp n f)).topologicalClosure = ⊤) ↔
      noorSpan.topologicalClosure = ⊤ := by
    refine ⟨fun ⟨f, hf, _, hcyc⟩ ↦
      exists_mem_topologicalClosure_noorSpan_cyclic_iff.mp ⟨f, hf, hcyc⟩, fun htop ↦ ?_⟩
    refine ⟨oneSubShiftVec, ?_, oneSubShiftVec_ne_zero,
      topologicalClosure_span_noorOp_oneSubShiftVec⟩
    rw [htop]
    trivial
  have h23 := noorSpan_topologicalClosure_eq_top_iff_riemannHypothesis
  have h13 := h12.trans h23
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12
  · exact h13
  · exact h12.symm
  · exact Iff.rfl
  · exact h23
  · exact h13.symm
  · exact h23.symm
  · exact Iff.rfl

end
end

end PaperLib.HardySpace
