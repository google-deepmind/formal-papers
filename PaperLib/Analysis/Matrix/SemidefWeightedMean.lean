/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SemidefGeometricMean
public import PaperLib.Analysis.Matrix.WeightedGeometricMean

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Positive Semidefinite Weighted Matrix Geometric Mean

For finite square matrices over an `RCLike` scalar field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$), this
module extends the weighted Kubo–Ando geometric mean $A \#_t B$ (`t ∈ [0, 1]`) from the positive
definite cone to the full positive semidefinite cone via monotone downward regularization:
\[
  A \#_t B \coloneqq \lim_{k \to \infty} (A + (k + 1)^{-1} I) \#_t (B + (k + 1)^{-1} I)
\]
when `t ∈ [0, 1]` and `A, B ≥ 0`, and `0` otherwise.

## Main declarations

- `Matrix.posSemidefWeightedGeometricMean`, `Matrix.posSemidefWeightedGeometricMean_def`,
  `Matrix.PosSemidef.posSemidefWeightedGeometricMean_eq_limUnder`,
  `Matrix.posSemidefWeightedGeometricMean_of_not_mem_Icc`,
  `Matrix.posSemidefWeightedGeometricMean_of_not_posSemidef_left`,
  `Matrix.posSemidefWeightedGeometricMean_of_not_posSemidef_right`.
- `Matrix.PosSemidef.tendsto_weightedGeometricMean_nhdsGT`,
  `Matrix.PosSemidef.posSemidefWeightedGeometricMean_le_weightedGeometricMean_add_smul`,
  `Matrix.posSemidef_posSemidefWeightedGeometricMean`,
  `Matrix.isHermitian_posSemidefWeightedGeometricMean`.
- `Matrix.PosDef.posSemidefWeightedGeometricMean_eq_weightedGeometricMean_of_posSemidef`,
  `Matrix.PosDef.posSemidefWeightedGeometricMean_eq_weightedGeometricMean`,
  `Matrix.PosSemidef.posSemidefWeightedGeometricMean_half`,
  `Matrix.PosSemidef.posSemidefWeightedGeometricMean_inv_two`.
- `Matrix.PosSemidef.posSemidefWeightedGeometricMean_comm`,
  `Matrix.PosSemidef.posSemidefWeightedGeometricMean_zero`,
  `Matrix.PosSemidef.posSemidefWeightedGeometricMean_one`,
  `Matrix.PosSemidef.posSemidefWeightedGeometricMean_self`,
  `Matrix.posSemidefWeightedGeometricMean_zero_left`,
  `Matrix.posSemidefWeightedGeometricMean_zero_right`,
  `Matrix.PosSemidef.posSemidefWeightedGeometricMean_mono`,
  `Matrix.PosSemidef.posSemidefWeightedGeometricMean_smul`,
  `Matrix.PosSemidef.posSemidefWeightedGeometricMean_congr`,
  `Matrix.PosSemidef.posSemidefWeightedGeometricMean_unitary_conj`,
  `Matrix.PosSemidef.posSemidefWeightedGeometricMean_le_add`,
  `Matrix.PosSemidef.conjTranspose_mul_posSemidefGeometricMean_mul_le`.
- `Matrix.PosDef.weightedGeometricMean_midpoint`,
  `Matrix.PosDef.continuous_weightedGeometricMean`.
- `Matrix.posSemidefWeightedGeometricMean_diagonal_ofReal`,
  `Matrix.exists_posSemidefWeightedGeometricMean_singular_fin_two`.

## References

* Hamid Reza Moradi, Ibrahim Halil Gümüş, Mohammad Sababheh, *Further Properties of PPT and
  Hyponormal Matrices*, arXiv:2212.08288 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Private Helpers -/

section NoFintypeHelpers

variable {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]

private lemma posDef_add_smul_one_w {M : Matrix n n 𝕜} (hM : M.PosSemidef) {ε : ℝ}
    (hε : 0 < ε) : (M + ε • (1 : Matrix n n 𝕜)).PosDef :=
  PosDef.posSemidef_add hM ((Matrix.PosDef.one (n := n) (R := 𝕜)).smul hε)

private lemma tendsto_add_smul_one_nhdsGT_w (M : Matrix n n 𝕜) :
    Tendsto (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) (𝓝[>] 0) (𝓝 M) := by
  have h0 : Continuous (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) := by fun_prop
  simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

end NoFintypeHelpers

section SqrtAndRpowHelpers

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma tendsto_cfc_rpow_pos_w {ι : Type*} {l : Filter ι} {F : ι → Matrix n n 𝕜}
    {M : Matrix n n 𝕜} (hF : Tendsto F l (𝓝 M))
    (hF_psd : ∀ᶠ k in l, (F k).PosSemidef) (hM : M.PosSemidef) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k ↦ (F k) ^ t) l (𝓝 (M ^ t)) := by
  have hcont := (TauCeti.continuousOn_matrix_cfc (n := n) (𝕜 := 𝕜) (f := fun x : ℝ ↦ x ^ t)
    (Real.continuous_rpow_const ht.le) M hM.isHermitian).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hF
      (by filter_upwards [hF_psd] with k hk using hk.isHermitian))
  rw [CFC.rpow_eq_cfc_real hM.nonneg]
  refine hcont.congr' ?_
  filter_upwards [hF_psd] with k hk
  dsimp only [Function.comp_def]
  rw [CFC.rpow_eq_cfc_real hk.nonneg]

end SqrtAndRpowHelpers

section Helpers

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma tendsto_div_nhdsGT_w {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ ε / r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : Continuous (fun ε : ℝ ↦ ε / r) := by fun_prop
    simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using div_pos hε hr

private lemma tendsto_inv_nat_add_one_nhdsGT_w :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (by positivity))

private lemma weightedGeometricMean_add_smul_mono {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) :
    weightedGeometricMean t (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1) ≤
      weightedGeometricMean t (A + δ • (1 : Matrix n n 𝕜)) (B + δ • 1) := by
  have hδ : 0 < δ := hε.trans_le hεδ
  have h1 : ε • (1 : Matrix n n 𝕜) ≤ δ • (1 : Matrix n n 𝕜) :=
    smul_le_smul_of_nonneg_right hεδ PosSemidef.one.nonneg
  exact PosDef.weightedGeometricMean_mono ht
    (posDef_add_smul_one_w hA hε) (posDef_add_smul_one_w hA hδ)
    (posDef_add_smul_one_w hB hε) (posDef_add_smul_one_w hB hδ)
    (add_le_add_right h1 A) (add_le_add_right h1 B)

private lemma tendsto_quadForm_nhdsGT_w {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (x : n → 𝕜) :
    let q : ℝ → ℝ := fun ε ↦ RCLike.re (star x ⬝ᵥ
      weightedGeometricMean t (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1) *ᵥ x)
    Tendsto q (𝓝[>] 0) (𝓝 (sInf (q '' Ioi 0))) := by
  intro q
  have hnonneg : ∀ ε > 0, 0 ≤ q ε := fun ε _ ↦
    (posSemidef_weightedGeometricMean t _ _).re_dotProduct_nonneg x
  have hmono : ∀ {ε δ : ℝ}, 0 < ε → ε ≤ δ → q ε ≤ q δ := fun {ε δ} hε hεδ ↦ by
    have hgm := weightedGeometricMean_add_smul_mono ht hA hB hε hεδ
    have hdiff := (Matrix.le_iff.mp hgm).re_dotProduct_nonneg x
    simpa only [q, Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] using hdiff
  have hne : (q '' Ioi 0).Nonempty := ⟨q 1, 1, zero_lt_one, rfl⟩
  have hbdd : BddBelow (q '' Ioi 0) := ⟨0, by rintro _ ⟨ε, hε, rfl⟩; exact hnonneg ε hε⟩
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hb.trans_le (csInf_le hbdd ⟨ε, hε, rfl⟩)
  · obtain ⟨y, ⟨δ, hδ, rfl⟩, hqb⟩ := exists_lt_of_csInf_lt hne hb
    have hmem : Ioo 0 δ ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ))
    filter_upwards [hmem] with ε hε
    exact (hmono hε.1 hε.2.le).trans_lt hqb

private lemma re_hermitian_apply_eq_polarization_w {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    (i j : n) :
    let e : n → n → 𝕜 := fun k ↦ Pi.single k 1
    RCLike.re (H i j) =
      (RCLike.re (star (e i + e j) ⬝ᵥ H *ᵥ (e i + e j)) -
        RCLike.re (star (e i - e j) ⬝ᵥ H *ᵥ (e i - e j))) / 4 := by
  intro e
  have hij : star (e i) ⬝ᵥ H *ᵥ e j = H i j := by
    simp [e, Matrix.mulVec_single, dotProduct, Pi.single_apply]
  have hji : star (e j) ⬝ᵥ H *ᵥ e i = star (H i j) := by
    rw [← hij, hH.star_dotProduct_mulVec_comm]
  have hadd : star (e i + e j) ⬝ᵥ H *ᵥ (e i + e j) -
      star (e i - e j) ⬝ᵥ H *ᵥ (e i - e j) = (2 : 𝕜) * (H i j + star (H i j)) := by
    simp only [star_add, star_sub, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub, hij, hji]
    ring
  have hre : RCLike.re (star (e i + e j) ⬝ᵥ H *ᵥ (e i + e j)) -
      RCLike.re (star (e i - e j) ⬝ᵥ H *ᵥ (e i - e j)) = 4 * RCLike.re (H i j) := by
    rw [← map_sub, hadd, show (2 : 𝕜) = ((2 : ℝ) : 𝕜) from (RCLike.ofReal_ofNat 2).symm,
      RCLike.re_ofReal_mul, map_add, RCLike.star_def, RCLike.conj_re]
    ring
  linarith

private lemma im_hermitian_apply_eq_polarization_w {H : Matrix n n 𝕜} (hH : H.IsHermitian)
    (i j : n) :
    let e : n → n → 𝕜 := fun k ↦ Pi.single k 1
    RCLike.im (H i j) =
      (RCLike.re (star (e i - (RCLike.I : 𝕜) • e j) ⬝ᵥ H *ᵥ (e i - (RCLike.I : 𝕜) • e j)) -
        RCLike.re (star (e i + (RCLike.I : 𝕜) • e j) ⬝ᵥ H *ᵥ (e i + (RCLike.I : 𝕜) • e j))) /
        4 := by
  intro e
  have hij : star (e i) ⬝ᵥ H *ᵥ e j = H i j := by
    simp [e, Matrix.mulVec_single, dotProduct, Pi.single_apply]
  have hji : star (e j) ⬝ᵥ H *ᵥ e i = star (H i j) := by
    rw [← hij, hH.star_dotProduct_mulVec_comm]
  have hIstar : star (RCLike.I : 𝕜) = -(RCLike.I : 𝕜) := by
    simpa only [RCLike.star_def] using RCLike.conj_I (K := 𝕜)
  have h1 : star (e i) ⬝ᵥ H *ᵥ ((RCLike.I : 𝕜) • e j) = (RCLike.I : 𝕜) * H i j := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hij]
  have h2 : star ((RCLike.I : 𝕜) • e j) ⬝ᵥ H *ᵥ e i = -(RCLike.I : 𝕜) * star (H i j) := by
    rw [star_smul, smul_dotProduct, smul_eq_mul, hIstar, hji]
  have hdiff : star (e i - (RCLike.I : 𝕜) • e j) ⬝ᵥ H *ᵥ (e i - (RCLike.I : 𝕜) • e j) -
      star (e i + (RCLike.I : 𝕜) • e j) ⬝ᵥ H *ᵥ (e i + (RCLike.I : 𝕜) • e j) =
      ((2 : ℝ) : 𝕜) * ((RCLike.I : 𝕜) * star (H i j) - (RCLike.I : 𝕜) * H i j) := by
    simp only [star_sub, star_add, Matrix.mulVec_sub, Matrix.mulVec_add, sub_dotProduct,
      add_dotProduct, dotProduct_sub, dotProduct_add, h1, h2]
    rw [show ((2 : ℝ) : 𝕜) = (2 : 𝕜) from RCLike.ofReal_ofNat 2]
    ring
  have him : RCLike.re (star (e i - (RCLike.I : 𝕜) • e j) ⬝ᵥ H *ᵥ
        (e i - (RCLike.I : 𝕜) • e j)) -
      RCLike.re (star (e i + (RCLike.I : 𝕜) • e j) ⬝ᵥ H *ᵥ
        (e i + (RCLike.I : 𝕜) • e j)) = 4 * RCLike.im (H i j) := by
    rw [← map_sub, hdiff, RCLike.re_ofReal_mul, map_sub, RCLike.I_mul_re, RCLike.I_mul_re,
      RCLike.star_def, RCLike.conj_im]
    ring
  linarith

private lemma exists_tendsto_weightedGeometricMean_nhdsGT {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ L : Matrix n n 𝕜,
      Tendsto (fun ε : ℝ ↦ weightedGeometricMean t (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1))
        (𝓝[>] 0) (𝓝 L) := by
  let M : ℝ → Matrix n n 𝕜 := fun ε ↦
    weightedGeometricMean t (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1)
  let q : (n → 𝕜) → ℝ → ℝ := fun x ε ↦ RCLike.re (star x ⬝ᵥ M ε *ᵥ x)
  let qLim : (n → 𝕜) → ℝ := fun x ↦ sInf (q x '' Ioi 0)
  have hq : ∀ x : n → 𝕜, Tendsto (q x) (𝓝[>] 0) (𝓝 (qLim x)) :=
    fun x ↦ tendsto_quadForm_nhdsGT_w ht hA hB x
  let e : n → n → 𝕜 := fun k ↦ Pi.single k 1
  let L : Matrix n n 𝕜 := Matrix.of fun i j ↦
    (((qLim (e i + e j) - qLim (e i - e j)) / 4 : ℝ) : 𝕜) +
      (((qLim (e i - (RCLike.I : 𝕜) • e j) -
        qLim (e i + (RCLike.I : 𝕜) • e j)) / 4 : ℝ) : 𝕜) * (RCLike.I : 𝕜)
  refine ⟨L, tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
  have hre : Tendsto (fun ε ↦ (RCLike.re (M ε i j) : 𝕜)) (𝓝[>] 0)
      (𝓝 (((qLim (e i + e j) - qLim (e i - e j)) / 4 : ℝ) : 𝕜)) := by
    have hsub := ((hq (e i + e j)).sub (hq (e i - e j))).div_const 4
    have hcast : Tendsto (fun ε ↦ (((q (e i + e j) ε - q (e i - e j) ε) / 4 : ℝ) : 𝕜))
        (𝓝[>] 0) (𝓝 (((qLim (e i + e j) - qLim (e i - e j)) / 4 : ℝ) : 𝕜)) :=
      (RCLike.continuous_ofReal.tendsto _).comp hsub
    refine hcast.congr (fun ε ↦ ?_)
    exact congrArg (RCLike.ofReal (K := 𝕜))
      (re_hermitian_apply_eq_polarization_w (isHermitian_weightedGeometricMean t _ _) i j).symm
  have him : Tendsto (fun ε ↦ (RCLike.im (M ε i j) : 𝕜) * (RCLike.I : 𝕜)) (𝓝[>] 0)
      (𝓝 ((((qLim (e i - (RCLike.I : 𝕜) • e j) -
        qLim (e i + (RCLike.I : 𝕜) • e j)) / 4 : ℝ) : 𝕜) * (RCLike.I : 𝕜))) := by
    have hsub :=
      ((hq (e i - (RCLike.I : 𝕜) • e j)).sub (hq (e i + (RCLike.I : 𝕜) • e j))).div_const 4
    have hcast : Tendsto (fun ε ↦
        (((q (e i - (RCLike.I : 𝕜) • e j) ε -
          q (e i + (RCLike.I : 𝕜) • e j) ε) / 4 : ℝ) : 𝕜) * (RCLike.I : 𝕜))
        (𝓝[>] 0)
        (𝓝 ((((qLim (e i - (RCLike.I : 𝕜) • e j) -
          qLim (e i + (RCLike.I : 𝕜) • e j)) / 4 : ℝ) : 𝕜) * (RCLike.I : 𝕜))) :=
      ((RCLike.continuous_ofReal.tendsto _).comp hsub).mul_const (RCLike.I : 𝕜)
    refine hcast.congr (fun ε ↦ ?_)
    exact congrArg (fun r : ℝ ↦ (r : 𝕜) * (RCLike.I : 𝕜))
      (im_hermitian_apply_eq_polarization_w (isHermitian_weightedGeometricMean t _ _) i j).symm
  refine (hre.add him).congr (fun ε ↦ RCLike.re_add_im (M ε i j))

end Helpers

/-! ### Definition and Fundamental Limit Characterization -/

section Basic

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The **positive semidefinite weighted matrix geometric mean** `A #_t B` for `t ∈ [0, 1]`,
defined as the entrywise limit of `(A + (k + 1)⁻¹ • 1) #_t (B + (k + 1)⁻¹ • 1)` as `k → ∞` when
`t ∈ [0, 1]` and `A, B` are positive semidefinite, and `0` otherwise. -/
def posSemidefWeightedGeometricMean (t : ℝ) (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  @ite _ (t ∈ Icc (0 : ℝ) 1 ∧ A.PosSemidef ∧ B.PosSemidef) (Classical.propDecidable _)
    (Filter.limUnder Filter.atTop fun k : ℕ ↦
      weightedGeometricMean t (A + ((k + 1 : ℕ) : ℝ)⁻¹ • (1 : Matrix n n 𝕜))
        (B + ((k + 1 : ℕ) : ℝ)⁻¹ • 1))
    0

/-- Definitional expansion of `Matrix.posSemidefWeightedGeometricMean`. -/
theorem posSemidefWeightedGeometricMean_def (t : ℝ) (A B : Matrix n n 𝕜) :
    posSemidefWeightedGeometricMean t A B =
      @ite _ (t ∈ Icc (0 : ℝ) 1 ∧ A.PosSemidef ∧ B.PosSemidef) (Classical.propDecidable _)
        (Filter.limUnder Filter.atTop fun k : ℕ ↦
          weightedGeometricMean t (A + ((k + 1 : ℕ) : ℝ)⁻¹ • (1 : Matrix n n 𝕜))
            (B + ((k + 1 : ℕ) : ℝ)⁻¹ • 1))
        0 := by
  rw [posSemidefWeightedGeometricMean]

/-- For `t ∈ [0, 1]` and positive semidefinite matrices `A, B`,
`Matrix.posSemidefWeightedGeometricMean t A B` equals the sequential limit along
`k ↦ (k + 1)⁻¹`. -/
theorem PosSemidef.posSemidefWeightedGeometricMean_eq_limUnder {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    posSemidefWeightedGeometricMean t A B =
      Filter.limUnder Filter.atTop fun k : ℕ ↦
        weightedGeometricMean t (A + ((k + 1 : ℕ) : ℝ)⁻¹ • (1 : Matrix n n 𝕜))
          (B + ((k + 1 : ℕ) : ℝ)⁻¹ • 1) := by
  rw [posSemidefWeightedGeometricMean_def]
  exact ite_eq_left ⟨ht, hA, hB⟩

/-- Outside `t ∈ [0, 1]`, `posSemidefWeightedGeometricMean` takes the junk value `0`. -/
theorem posSemidefWeightedGeometricMean_of_not_mem_Icc {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1)
    (A B : Matrix n n 𝕜) :
    posSemidefWeightedGeometricMean t A B = 0 := by
  rw [posSemidefWeightedGeometricMean_def]
  exact ite_eq_right fun h ↦ ht h.1

/-- Outside the positive semidefinite cone on the left, `posSemidefWeightedGeometricMean` takes
the junk value `0`. -/
theorem posSemidefWeightedGeometricMean_of_not_posSemidef_left (t : ℝ) {A : Matrix n n 𝕜}
    (hA : ¬A.PosSemidef) (B : Matrix n n 𝕜) :
    posSemidefWeightedGeometricMean t A B = 0 := by
  rw [posSemidefWeightedGeometricMean_def]
  exact ite_eq_right fun h ↦ hA h.2.1

/-- Outside the positive semidefinite cone on the right, `posSemidefWeightedGeometricMean` takes
the junk value `0`. -/
theorem posSemidefWeightedGeometricMean_of_not_posSemidef_right (t : ℝ) (A : Matrix n n 𝕜)
    {B : Matrix n n 𝕜} (hB : ¬B.PosSemidef) :
    posSemidefWeightedGeometricMean t A B = 0 := by
  rw [posSemidefWeightedGeometricMean_def]
  exact ite_eq_right fun h ↦ hB h.2.2

/-- Continuous right-hand limit characterization: for `t ∈ [0, 1]` and positive semidefinite
`A, B`, as `ε → 0⁺`, `weightedGeometricMean t (A + ε • 1) (B + ε • 1)` converges entrywise to
`posSemidefWeightedGeometricMean t A B`. -/
theorem PosSemidef.tendsto_weightedGeometricMean_nhdsGT {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Tendsto (fun ε : ℝ ↦ weightedGeometricMean t (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1))
      (𝓝[>] 0) (𝓝 (posSemidefWeightedGeometricMean t A B)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_weightedGeometricMean_nhdsGT ht hA hB
  have hseq : Tendsto (fun k : ℕ ↦
      weightedGeometricMean t (A + ((k + 1 : ℕ) : ℝ)⁻¹ • (1 : Matrix n n 𝕜))
        (B + ((k + 1 : ℕ) : ℝ)⁻¹ • 1)) atTop (𝓝 L) :=
    hL.comp tendsto_inv_nat_add_one_nhdsGT_w
  have hlim : posSemidefWeightedGeometricMean t A B = L := by
    rw [hA.posSemidefWeightedGeometricMean_eq_limUnder ht hB]
    exact hseq.limUnder_eq
  rwa [hlim]

/-- Monotone downward regularization bound: for `t ∈ [0, 1]`, positive semidefinite `A, B`, and
every `ε > 0`, `posSemidefWeightedGeometricMean t A B ≤ weightedGeometricMean t (A + ε • 1)
(B + ε • 1)`. -/
theorem PosSemidef.posSemidefWeightedGeometricMean_le_weightedGeometricMean_add_smul {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    posSemidefWeightedGeometricMean t A B ≤
      weightedGeometricMean t (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1) := by
  have hmem : Ioo 0 ε ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hε))
  refine le_of_tendsto (hA.tendsto_weightedGeometricMean_nhdsGT ht hB) ?_
  filter_upwards [hmem] with δ hδ
  exact weightedGeometricMean_add_smul_mono ht hA hB hδ.1 hδ.2.le

/-- `posSemidefWeightedGeometricMean t A B` is always positive semidefinite. -/
theorem posSemidef_posSemidefWeightedGeometricMean (t : ℝ) (A B : Matrix n n 𝕜) :
    (posSemidefWeightedGeometricMean t A B).PosSemidef := by
  by_cases h : t ∈ Icc (0 : ℝ) 1 ∧ A.PosSemidef ∧ B.PosSemidef
  · refine isClosed_setOfPred_posSemidef.mem_of_tendsto
      (h.2.1.tendsto_weightedGeometricMean_nhdsGT h.1 h.2.2) (Eventually.of_forall fun ε ↦ ?_)
    exact posSemidef_weightedGeometricMean t _ _
  · rw [posSemidefWeightedGeometricMean_def, ite_eq_right h]
    exact PosSemidef.zero

/-- `posSemidefWeightedGeometricMean t A B` is always Hermitian. -/
theorem isHermitian_posSemidefWeightedGeometricMean (t : ℝ) (A B : Matrix n n 𝕜) :
    (posSemidefWeightedGeometricMean t A B).IsHermitian :=
  (posSemidef_posSemidefWeightedGeometricMean t A B).isHermitian

/-- At `t = 0`, `posSemidefWeightedGeometricMean 0 A B` equals `A` for all positive semidefinite
`A, B`. -/
@[simp, grind =]
theorem PosSemidef.posSemidefWeightedGeometricMean_zero {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    posSemidefWeightedGeometricMean 0 A B = A := by
  have hlim : Tendsto (fun ε : ℝ ↦
      weightedGeometricMean 0 (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1)) (𝓝[>] 0) (𝓝 A) := by
    refine (tendsto_add_smul_one_nhdsGT_w A).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ((posDef_add_smul_one_w hA hε).posSemidef.weightedGeometricMean_zero
      (posDef_add_smul_one_w hB hε).posSemidef).symm
  exact tendsto_nhds_unique
    (hA.tendsto_weightedGeometricMean_nhdsGT ⟨le_rfl, zero_le_one⟩ hB) hlim

/-- When `A` is positive definite and `B` is positive semidefinite, for `t ∈ [0, 1]`,
`posSemidefWeightedGeometricMean t A B` coincides with `weightedGeometricMean t A B`. -/
theorem PosDef.posSemidefWeightedGeometricMean_eq_weightedGeometricMean_of_posSemidef {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosSemidef) :
    posSemidefWeightedGeometricMean t A B = weightedGeometricMean t A B := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hA.posSemidef.posSemidefWeightedGeometricMean_zero hB,
      hA.posSemidef.weightedGeometricMean_zero hB]
  let f : ℝ → Matrix n n 𝕜 := fun ε ↦ A + ε • (1 : Matrix n n 𝕜)
  let g : ℝ → Matrix n n 𝕜 := fun ε ↦ B + ε • (1 : Matrix n n 𝕜)
  have hf_psd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (f ε).PosSemidef := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (posDef_add_smul_one_w hA.posSemidef hε).posSemidef
  have hg_psd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (g ε).PosSemidef := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (posDef_add_smul_one_w hB hε).posSemidef
  have hf_half : Tendsto (fun ε ↦ (f ε) ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 (A ^ ((1 : ℝ) / 2))) :=
    tendsto_cfc_rpow_pos_w (tendsto_add_smul_one_nhdsGT_w A) hf_psd hA.posSemidef (by norm_num)
  have hsqrtA : Tendsto (fun ε ↦ CFC.sqrt (f ε)) (𝓝[>] 0) (𝓝 (CFC.sqrt A)) := by
    simpa only [CFC.sqrt_eq_rpow] using hf_half
  have hsqrtA_det : (CFC.sqrt A).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)).ne_zero
  have hsqrtA_inv : Tendsto (fun ε ↦ (CFC.sqrt (f ε))⁻¹) (𝓝[>] 0) (𝓝 (CFC.sqrt A)⁻¹) :=
    (continuousAt_id.matrix_inv hsqrtA_det).tendsto.comp hsqrtA
  have hneg_eq : ∀ {M : Matrix n n 𝕜}, M.PosDef → M ^ (-(1 : ℝ) / 2) = (CFC.sqrt M)⁻¹ :=
    fun {M} hM ↦ by
      rw [CFC.sqrt_eq_rpow, Matrix.nonsing_inv_eq_ringInverse,
        CFC.inverse_rpow M (1 / 2) hM.isStrictlyPositive, neg_div]
  have hf_neg : Tendsto (fun ε ↦ (f ε) ^ (-(1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 (A ^ (-(1 : ℝ) / 2))) := by
    rw [hneg_eq hA]
    refine hsqrtA_inv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hneg_eq (posDef_add_smul_one_w hA.posSemidef hε)).symm
  have hmid_tend :
      Tendsto (fun ε ↦ (f ε) ^ (-(1 : ℝ) / 2) * g ε * (f ε) ^ (-(1 : ℝ) / 2))
        (𝓝[>] 0) (𝓝 (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2))) :=
    (hf_neg.mul (tendsto_add_smul_one_nhdsGT_w B)).mul hf_neg
  have hmid_psd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((f ε) ^ (-(1 : ℝ) / 2) * g ε * (f ε) ^ (-(1 : ℝ) / 2)).PosSemidef := by
    filter_upwards [hg_psd] with ε hge
    have hherm : ((f ε) ^ (-(1 : ℝ) / 2)).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := f ε) (y := -(1 : ℝ) / 2))).isHermitian
    simpa only [hherm.eq] using hge.mul_mul_conjTranspose_same ((f ε) ^ (-(1 : ℝ) / 2))
  have hmidA_psd : (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)).PosSemidef := by
    have hherm : (A ^ (-(1 : ℝ) / 2)).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := -(1 : ℝ) / 2))).isHermitian
    simpa only [hherm.eq] using hB.mul_mul_conjTranspose_same (A ^ (-(1 : ℝ) / 2))
  have hmid_rpow :
      Tendsto (fun ε ↦ ((f ε) ^ (-(1 : ℝ) / 2) * g ε * (f ε) ^ (-(1 : ℝ) / 2)) ^ t)
        (𝓝[>] 0) (𝓝 ((A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) ^ t)) :=
    tendsto_cfc_rpow_pos_w hmid_tend hmid_psd hmidA_psd ht_pos
  have hw_tend : Tendsto (fun ε ↦ weightedGeometricMean t (f ε) (g ε)) (𝓝[>] 0)
      (𝓝 (weightedGeometricMean t A B)) := by
    have hprod := (hf_half.mul hmid_rpow).mul hf_half
    simpa only [weightedGeometricMean_def] using hprod
  exact tendsto_nhds_unique (hA.posSemidef.tendsto_weightedGeometricMean_nhdsGT ht hB) hw_tend

/-- On positive definite matrices and `t ∈ [0, 1]`, `posSemidefWeightedGeometricMean t A B`
coincides with `weightedGeometricMean t A B`. -/
theorem PosDef.posSemidefWeightedGeometricMean_eq_weightedGeometricMean {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    posSemidefWeightedGeometricMean t A B = weightedGeometricMean t A B :=
  hA.posSemidefWeightedGeometricMean_eq_weightedGeometricMean_of_posSemidef ht hB.posSemidef

/-- At `t = 2⁻¹`, `posSemidefWeightedGeometricMean (2⁻¹) A B` coincides with
`posSemidefGeometricMean A B` for all positive semidefinite `A, B`. -/
@[simp, grind =]
theorem PosSemidef.posSemidefWeightedGeometricMean_inv_two {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    posSemidefWeightedGeometricMean (2⁻¹ : ℝ) A B = posSemidefGeometricMean A B := by
  have hmem : (2⁻¹ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hseq : Tendsto (fun ε : ℝ ↦
      weightedGeometricMean (2⁻¹ : ℝ) (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1)) (𝓝[>] 0)
      (𝓝 (posSemidefGeometricMean A B)) := by
    refine (hA.tendsto_geometricMean_nhdsGT hB).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ((posDef_add_smul_one_w hA hε).weightedGeometricMean_inv_two _).symm
  exact tendsto_nhds_unique (hA.tendsto_weightedGeometricMean_nhdsGT hmem hB) hseq

/-- At `t = 1 / 2`, `posSemidefWeightedGeometricMean (1 / 2) A B` coincides with
`posSemidefGeometricMean A B` for all positive semidefinite `A, B`. -/
theorem PosSemidef.posSemidefWeightedGeometricMean_half {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    posSemidefWeightedGeometricMean (1 / 2) A B = posSemidefGeometricMean A B := by
  rw [one_div, hA.posSemidefWeightedGeometricMean_inv_two hB]

end Basic

/-! ### Algebraic, Order, Congruence, and Geodesic Properties -/

section Properties

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Symmetry of the positive semidefinite weighted geometric mean for `t ∈ [0, 1]`:
`A #_t B = B #_{1 - t} A`. -/
theorem PosSemidef.posSemidefWeightedGeometricMean_comm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    posSemidefWeightedGeometricMean t A B = posSemidefWeightedGeometricMean (1 - t) B A := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hseq : (fun k : ℕ ↦
      weightedGeometricMean t (A + ((k + 1 : ℕ) : ℝ)⁻¹ • (1 : Matrix n n 𝕜))
        (B + ((k + 1 : ℕ) : ℝ)⁻¹ • 1)) =
      fun k : ℕ ↦
        weightedGeometricMean (1 - t) (B + ((k + 1 : ℕ) : ℝ)⁻¹ • (1 : Matrix n n 𝕜))
          (A + ((k + 1 : ℕ) : ℝ)⁻¹ • 1) := by
    ext k : 1
    exact (posDef_add_smul_one_w hA (by positivity)).weightedGeometricMean_comm
      (posDef_add_smul_one_w hB (by positivity)) t
  rw [hA.posSemidefWeightedGeometricMean_eq_limUnder ht hB,
    hB.posSemidefWeightedGeometricMean_eq_limUnder ht' hA, hseq]

/-- At `t = 1`, `posSemidefWeightedGeometricMean 1 A B` equals `B` for all positive semidefinite
`A, B`. -/
@[simp, grind =]
theorem PosSemidef.posSemidefWeightedGeometricMean_one {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    posSemidefWeightedGeometricMean 1 A B = B := by
  rw [hA.posSemidefWeightedGeometricMean_comm ⟨zero_le_one, le_rfl⟩ hB, sub_self,
    hB.posSemidefWeightedGeometricMean_zero hA]

/-- Self-idempotence of `posSemidefWeightedGeometricMean` for `t ∈ [0, 1]`: `A #_t A = A`. -/
@[simp, grind =]
theorem PosSemidef.posSemidefWeightedGeometricMean_self {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    posSemidefWeightedGeometricMean t A A = A := by
  have hgm : Tendsto (fun ε : ℝ ↦
      weightedGeometricMean t (A + ε • (1 : Matrix n n 𝕜)) (A + ε • 1)) (𝓝[>] 0) (𝓝 A) := by
    refine (tendsto_add_smul_one_nhdsGT_w A).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ((posDef_add_smul_one_w hA hε).weightedGeometricMean_self t).symm
  exact tendsto_nhds_unique (hA.tendsto_weightedGeometricMean_nhdsGT ht hA) hgm

/-- Left zero annihilation for `posSemidefWeightedGeometricMean` when `t ∈ [0, 1)`:
`0 #_t B = 0`. -/
theorem posSemidefWeightedGeometricMean_zero_left {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (B : Matrix n n 𝕜) :
    posSemidefWeightedGeometricMean t 0 B = 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · by_cases hB : B.PosSemidef
    · exact PosSemidef.zero.posSemidefWeightedGeometricMean_zero hB
    · exact posSemidefWeightedGeometricMean_of_not_posSemidef_right 0 0 hB
  by_cases hB : B.PosSemidef
  · have hbound : ∀ ε : ℝ, 0 < ε →
        weightedGeometricMean t ((0 : Matrix n n 𝕜) + ε • (1 : Matrix n n 𝕜)) (B + ε • 1) ≤
          ((1 - t) * ε ^ (1 - t / 2)) • (1 : Matrix n n 𝕜) +
            (t * ε ^ ((1 - t) / 2)) • (B + ε • 1) := by
      intro ε hε
      let α : ℝ := ε ^ (-t / 2)
      let β : ℝ := ε ^ ((1 - t) / 2)
      have hα : 0 < α := Real.rpow_pos_of_pos hε _
      have hβ : 0 < β := Real.rpow_pos_of_pos hε _
      have hX : (ε • (1 : Matrix n n 𝕜)).PosDef :=
        (Matrix.PosDef.one (n := n) (R := 𝕜)).smul hε
      have hY : (B + ε • (1 : Matrix n n 𝕜)).PosDef := posDef_add_smul_one_w hB hε
      have hscale : weightedGeometricMean t (α • (ε • (1 : Matrix n n 𝕜)))
          (β • (B + ε • 1)) = weightedGeometricMean t (ε • (1 : Matrix n n 𝕜)) (B + ε • 1) := by
        rw [hX.weightedGeometricMean_smul hY hα hβ t]
        have hexp : α ^ (1 - t) * β ^ t = 1 := by
          dsimp only [α, β]
          rw [← Real.rpow_mul hε.le, ← Real.rpow_mul hε.le, ← Real.rpow_add hε,
            show (-t / 2) * (1 - t) + ((1 - t) / 2) * t = 0 by ring, Real.rpow_zero]
        rw [hexp, one_smul]
      have hagm := (hX.smul hα).weightedGeometricMean_le_add ⟨ht.1, ht.2.le⟩
        (hY.smul hβ).posSemidef
      rw [hscale] at hagm
      rw [zero_add]
      refine hagm.trans_eq ?_
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      · congr 1
        dsimp only [α]
        calc (1 - t) * ε ^ (-t / 2) * ε = (1 - t) * (ε ^ (-t / 2) * ε ^ (1 : ℝ)) := by
              rw [Real.rpow_one, mul_assoc]
          _ = (1 - t) * ε ^ (1 - t / 2) := by
              rw [← Real.rpow_add hε]; congr 2; ring
    have hupper : Tendsto (fun ε : ℝ ↦
        ((1 - t) * ε ^ (1 - t / 2)) • (1 : Matrix n n 𝕜) +
          (t * ε ^ ((1 - t) / 2)) • (B + ε • 1))
        (𝓝[>] 0) (𝓝 0) := by
      have hc1 : Continuous (fun ε : ℝ ↦ ε ^ (1 - t / 2)) :=
        Real.continuous_rpow_const (by linarith [ht.2])
      have hc2 : Continuous (fun ε : ℝ ↦ ε ^ ((1 - t) / 2)) :=
        Real.continuous_rpow_const (by linarith [ht.2])
      have h0 : Continuous (fun ε : ℝ ↦
          ((1 - t) * ε ^ (1 - t / 2)) • (1 : Matrix n n 𝕜) +
            (t * ε ^ ((1 - t) / 2)) • (B + ε • 1)) := by fun_prop
      have hz1 : (0 : ℝ) ^ (1 - t / 2) = 0 := Real.zero_rpow (by linarith [ht.2])
      have hz2 : (0 : ℝ) ^ ((1 - t) / 2) = 0 := Real.zero_rpow (by linarith [ht.2])
      simpa [hz1, hz2] using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hle0 : posSemidefWeightedGeometricMean t (0 : Matrix n n 𝕜) B ≤ 0 :=
      le_of_tendsto_of_tendsto
        (PosSemidef.zero.tendsto_weightedGeometricMean_nhdsGT ⟨ht.1, ht.2.le⟩ hB) hupper
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using hbound ε hε)
    exact le_antisymm hle0 (posSemidef_posSemidefWeightedGeometricMean t 0 B).nonneg
  · exact posSemidefWeightedGeometricMean_of_not_posSemidef_right t 0 hB

/-- Right zero annihilation for `posSemidefWeightedGeometricMean` when `t ∈ (0, 1]`:
`A #_t 0 = 0`. -/
theorem posSemidefWeightedGeometricMean_zero_right {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (A : Matrix n n 𝕜) :
    posSemidefWeightedGeometricMean t A 0 = 0 := by
  by_cases hA : A.PosSemidef
  · rw [hA.posSemidefWeightedGeometricMean_comm ⟨ht.1.le, ht.2⟩ PosSemidef.zero]
    exact posSemidefWeightedGeometricMean_zero_left ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩ A
  · exact posSemidefWeightedGeometricMean_of_not_posSemidef_left t hA 0

/-- Joint Loewner monotonicity of `posSemidefWeightedGeometricMean` for `t ∈ [0, 1]`: if
`0 ≤ A ≤ A'` and `0 ≤ B ≤ B'`, then `A #_t B ≤ A' #_t B'`. -/
theorem PosSemidef.posSemidefWeightedGeometricMean_mono {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A A' B B' : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAA' : A ≤ A') (hBB' : B ≤ B') :
    posSemidefWeightedGeometricMean t A B ≤ posSemidefWeightedGeometricMean t A' B' := by
  have hA' : A'.PosSemidef := nonneg_iff_posSemidef.mp (hA.nonneg.trans hAA')
  have hB' : B'.PosSemidef := nonneg_iff_posSemidef.mp (hB.nonneg.trans hBB')
  refine le_of_tendsto_of_tendsto (hA.tendsto_weightedGeometricMean_nhdsGT ht hB)
    (hA'.tendsto_weightedGeometricMean_nhdsGT ht hB') ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact PosDef.weightedGeometricMean_mono ht (posDef_add_smul_one_w hA hε)
    (posDef_add_smul_one_w hA' hε) (posDef_add_smul_one_w hB hε) (posDef_add_smul_one_w hB' hε)
    (add_le_add_left hAA' _) (add_le_add_left hBB' _)

/-- Positive homogeneity in both arguments for `t ∈ [0, 1]` and `c, d ≥ 0`:
`(c • A) #_t (d • B) = (c ^ (1 - t) * d ^ t) • (A #_t B)`. -/
theorem PosSemidef.posSemidefWeightedGeometricMean_smul {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    posSemidefWeightedGeometricMean t (c • A) (d • B) =
      (c ^ (1 - t) * d ^ t) • posSemidefWeightedGeometricMean t A B := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simp [hA.posSemidefWeightedGeometricMean_one hB,
        PosSemidef.zero.posSemidefWeightedGeometricMean_one (hB.smul hd)]
    · rw [zero_smul, posSemidefWeightedGeometricMean_zero_left ⟨ht.1, ht_lt⟩,
        Real.zero_rpow (sub_ne_zero.mpr ht_lt.ne'), zero_mul, zero_smul]
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hA.posSemidefWeightedGeometricMean_zero hB,
        (hA.smul hc).posSemidefWeightedGeometricMean_zero PosSemidef.zero]
    · rw [zero_smul, posSemidefWeightedGeometricMean_zero_right ⟨ht_pos, ht.2⟩,
        Real.zero_rpow ht_pos.ne', mul_zero, zero_smul]
  let m : ℝ := min c d
  let M : ℝ := max c d
  have hm : 0 < m := lt_min hc_pos hd_pos
  have hM : 0 < M := lt_max_of_lt_left hc_pos
  have hscale_gm : ∀ δ : ℝ, 0 < δ →
      weightedGeometricMean t (c • (A + δ • (1 : Matrix n n 𝕜))) (d • (B + δ • 1)) =
        (c ^ (1 - t) * d ^ t) • weightedGeometricMean t (A + δ • (1 : Matrix n n 𝕜)) (B + δ • 1) :=
    fun δ hδ ↦
      (posDef_add_smul_one_w hA hδ).weightedGeometricMean_smul
        (posDef_add_smul_one_w hB hδ) hc_pos hd_pos t
  have hlow_cmp : ∀ {X : Matrix n n 𝕜} {r ε : ℝ}, 0 < r → r ≤ M → 0 < ε →
      r • (X + (ε / M) • (1 : Matrix n n 𝕜)) ≤ r • X + ε • 1 := by
    intro X r ε hr hrM hε
    rw [smul_add, smul_smul]
    refine add_le_add_right (smul_le_smul_of_nonneg_right ?_ PosSemidef.one.nonneg) _
    calc r * (ε / M) = (r / M) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one hM).mpr hrM) hε.le
      _ = ε := one_mul ε
  have hhigh_cmp : ∀ {X : Matrix n n 𝕜} {r ε : ℝ}, 0 < r → m ≤ r → 0 < ε →
      r • X + ε • (1 : Matrix n n 𝕜) ≤ r • (X + (ε / m) • 1) := by
    intro X r ε hr hmr hε
    rw [smul_add, smul_smul]
    refine add_le_add_right (smul_le_smul_of_nonneg_right ?_ PosSemidef.one.nonneg) _
    calc ε = 1 * ε := (one_mul ε).symm
      _ ≤ (r / m) * ε := mul_le_mul_of_nonneg_right ((one_le_div hm).mpr hmr) hε.le
      _ = r * (ε / m) := by ring
  have hbounds : ∀ ε : ℝ, 0 < ε →
      (c ^ (1 - t) * d ^ t) • weightedGeometricMean t
          (A + (ε / M) • (1 : Matrix n n 𝕜)) (B + (ε / M) • 1) ≤
        weightedGeometricMean t (c • A + ε • (1 : Matrix n n 𝕜)) (d • B + ε • 1) ∧
      weightedGeometricMean t (c • A + ε • (1 : Matrix n n 𝕜)) (d • B + ε • 1) ≤
        (c ^ (1 - t) * d ^ t) • weightedGeometricMean t
          (A + (ε / m) • (1 : Matrix n n 𝕜)) (B + (ε / m) • 1) := by
    intro ε hε
    have hεM : 0 < ε / M := div_pos hε hM
    have hεm : 0 < ε / m := div_pos hε hm
    refine ⟨?_, ?_⟩
    · rw [← hscale_gm (ε / M) hεM]
      exact PosDef.weightedGeometricMean_mono ht
        ((posDef_add_smul_one_w hA hεM).smul hc_pos) (posDef_add_smul_one_w (hA.smul hc) hε)
        ((posDef_add_smul_one_w hB hεM).smul hd_pos) (posDef_add_smul_one_w (hB.smul hd) hε)
        (hlow_cmp hc_pos (le_max_left c d) hε) (hlow_cmp hd_pos (le_max_right c d) hε)
    · rw [← hscale_gm (ε / m) hεm]
      exact PosDef.weightedGeometricMean_mono ht
        (posDef_add_smul_one_w (hA.smul hc) hε) ((posDef_add_smul_one_w hA hεm).smul hc_pos)
        (posDef_add_smul_one_w (hB.smul hd) hε) ((posDef_add_smul_one_w hB hεm).smul hd_pos)
        (hhigh_cmp hc_pos (min_le_left c d) hε) (hhigh_cmp hd_pos (min_le_right c d) hε)
  have ht_low : Tendsto (fun ε : ℝ ↦ (c ^ (1 - t) * d ^ t) •
      weightedGeometricMean t (A + (ε / M) • (1 : Matrix n n 𝕜)) (B + (ε / M) • 1))
      (𝓝[>] 0) (𝓝 ((c ^ (1 - t) * d ^ t) • posSemidefWeightedGeometricMean t A B)) :=
    ((hA.tendsto_weightedGeometricMean_nhdsGT ht hB).comp (tendsto_div_nhdsGT_w hM)).const_smul
      (c ^ (1 - t) * d ^ t)
  have ht_high : Tendsto (fun ε : ℝ ↦ (c ^ (1 - t) * d ^ t) •
      weightedGeometricMean t (A + (ε / m) • (1 : Matrix n n 𝕜)) (B + (ε / m) • 1))
      (𝓝[>] 0) (𝓝 ((c ^ (1 - t) * d ^ t) • posSemidefWeightedGeometricMean t A B)) :=
    ((hA.tendsto_weightedGeometricMean_nhdsGT ht hB).comp (tendsto_div_nhdsGT_w hm)).const_smul
      (c ^ (1 - t) * d ^ t)
  have hmid := (hA.smul hc).tendsto_weightedGeometricMean_nhdsGT ht (hB.smul hd)
  exact le_antisymm
    (le_of_tendsto_of_tendsto hmid ht_high
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using (hbounds ε hε).2))
    (le_of_tendsto_of_tendsto ht_low hmid
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using (hbounds ε hε).1))

private lemma posDef_le_norm_add_one_smul_w {P : Matrix n n 𝕜} (hP : P.PosDef) :
    P ≤ (‖P‖ + 1) • (1 : Matrix n n 𝕜) := by
  let M : ℝ := ‖P‖ + 1
  have hM : 0 < M := by positivity
  have hnorm : ‖M⁻¹ • P‖ ≤ 1 := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_le_one₀ hM]
    linarith [norm_nonneg P]
  have hle1 : M⁻¹ • P ≤ (1 : Matrix n n 𝕜) :=
    (hP.smul (inv_pos.mpr hM)).posSemidef.l2_opNorm_le_one_iff.mp hnorm
  have hsm := smul_le_smul_of_nonneg_left hle1 hM.le
  rwa [smul_smul, mul_inv_cancel₀ hM.ne', one_smul] at hsm

/-- Congruence equivariance of `posSemidefWeightedGeometricMean` for `t ∈ [0, 1]`: for any
invertible matrix `C`, `(C * A * Cᴴ) #_t (C * B * Cᴴ) = C * (A #_t B) * Cᴴ`. -/
theorem PosSemidef.posSemidefWeightedGeometricMean_congr {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B C : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : IsUnit C) :
    posSemidefWeightedGeometricMean t (C * A * Cᴴ) (C * B * Cᴴ) =
      C * posSemidefWeightedGeometricMean t A B * Cᴴ := by
  let P : Matrix n n 𝕜 := C * Cᴴ
  have hP : P.PosDef := PosDef.mul_conjTranspose_self C (Matrix.vecMul_injective_iff_isUnit.mpr hC)
  let M : ℝ := ‖P‖ + 1
  have hM : 0 < M := by positivity
  have hPM : P ≤ M • (1 : Matrix n n 𝕜) := posDef_le_norm_add_one_smul_w hP
  let K : ℝ := ‖P⁻¹‖ + 1
  have hK : 0 < K := by positivity
  let m : ℝ := K⁻¹
  have hm : 0 < m := inv_pos.mpr hK
  have hmP : m • (1 : Matrix n n 𝕜) ≤ P := by
    have hinv := hP.inv.inv_le_inv (posDef_le_norm_add_one_smul_w hP.inv)
    let _ : Invertible P := hP.isUnit.invertible
    have hKinv : (K • (1 : Matrix n n 𝕜))⁻¹ = m • (1 : Matrix n n 𝕜) := by
      apply Matrix.inv_eq_right_inv
      simp only [Matrix.mul_smul, smul_smul, Matrix.mul_one, m]
      rw [inv_mul_cancel₀ hK.ne', one_smul]
    rwa [Matrix.inv_inv_of_invertible, hKinv] at hinv
  have hCA_psd : (C * A * Cᴴ).PosSemidef := hA.mul_mul_conjTranspose_same C
  have hCB_psd : (C * B * Cᴴ).PosSemidef := hB.mul_mul_conjTranspose_same C
  have hCstar : IsUnit Cᴴ := by rw [← star_eq_conjTranspose]; exact hC.star
  have hconj_pd : ∀ {X : Matrix n n 𝕜}, X.PosDef → (C * X * Cᴴ).PosDef := fun hX ↦ by
    simpa only [conjTranspose_conjTranspose] using
      hX.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hCstar)
  have hcongr : ∀ δ : ℝ, 0 < δ →
      C * weightedGeometricMean t (A + δ • (1 : Matrix n n 𝕜)) (B + δ • 1) * Cᴴ =
        weightedGeometricMean t (C * (A + δ • 1) * Cᴴ) (C * (B + δ • 1) * Cᴴ) :=
    fun δ hδ ↦ (posDef_add_smul_one_w hA hδ).weightedGeometricMean_congruence
      (posDef_add_smul_one_w hB hδ) hC t
  have hlow_cmp : ∀ {X : Matrix n n 𝕜} {ε : ℝ}, 0 < ε →
      C * (X + (ε / M) • (1 : Matrix n n 𝕜)) * Cᴴ ≤ C * X * Cᴴ + ε • 1 := by
    intro X ε hε
    have hexp : C * (X + (ε / M) • (1 : Matrix n n 𝕜)) * Cᴴ = C * X * Cᴴ + (ε / M) • P := by
      simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
    rw [hexp]
    refine add_le_add_right ?_ _
    have hsm := smul_le_smul_of_nonneg_left hPM (div_pos hε hM).le
    rwa [smul_smul, div_mul_cancel₀ _ hM.ne'] at hsm
  have hhigh_cmp : ∀ {X : Matrix n n 𝕜} {ε : ℝ}, 0 < ε →
      C * X * Cᴴ + ε • (1 : Matrix n n 𝕜) ≤ C * (X + (ε / m) • 1) * Cᴴ := by
    intro X ε hε
    have hexp : C * (X + (ε / m) • (1 : Matrix n n 𝕜)) * Cᴴ = C * X * Cᴴ + (ε / m) • P := by
      simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
    rw [hexp]
    refine add_le_add_right ?_ _
    have hsm := smul_le_smul_of_nonneg_left hmP (div_pos hε hm).le
    rwa [smul_smul, div_mul_cancel₀ _ hm.ne'] at hsm
  have hbounds : ∀ ε : ℝ, 0 < ε →
      C * weightedGeometricMean t (A + (ε / M) • (1 : Matrix n n 𝕜)) (B + (ε / M) • 1) * Cᴴ ≤
        weightedGeometricMean t (C * A * Cᴴ + ε • (1 : Matrix n n 𝕜)) (C * B * Cᴴ + ε • 1) ∧
      weightedGeometricMean t (C * A * Cᴴ + ε • (1 : Matrix n n 𝕜)) (C * B * Cᴴ + ε • 1) ≤
        C * weightedGeometricMean t (A + (ε / m) • (1 : Matrix n n 𝕜))
          (B + (ε / m) • 1) * Cᴴ := by
    intro ε hε
    have hεM : 0 < ε / M := div_pos hε hM
    have hεm : 0 < ε / m := div_pos hε hm
    refine ⟨?_, ?_⟩
    · rw [hcongr (ε / M) hεM]
      exact PosDef.weightedGeometricMean_mono ht
        (hconj_pd (posDef_add_smul_one_w hA hεM)) (posDef_add_smul_one_w hCA_psd hε)
        (hconj_pd (posDef_add_smul_one_w hB hεM)) (posDef_add_smul_one_w hCB_psd hε)
        (hlow_cmp hε) (hlow_cmp hε)
    · rw [hcongr (ε / m) hεm]
      exact PosDef.weightedGeometricMean_mono ht
        (posDef_add_smul_one_w hCA_psd hε) (hconj_pd (posDef_add_smul_one_w hA hεm))
        (posDef_add_smul_one_w hCB_psd hε) (hconj_pd (posDef_add_smul_one_w hB hεm))
        (hhigh_cmp hε) (hhigh_cmp hε)
  have hconj_cont : Continuous (fun X : Matrix n n 𝕜 ↦ C * X * Cᴴ) := by fun_prop
  have ht_low : Tendsto (fun ε : ℝ ↦
      C * weightedGeometricMean t (A + (ε / M) • (1 : Matrix n n 𝕜)) (B + (ε / M) • 1) * Cᴴ)
      (𝓝[>] 0) (𝓝 (C * posSemidefWeightedGeometricMean t A B * Cᴴ)) :=
    (hconj_cont.tendsto _).comp
      ((hA.tendsto_weightedGeometricMean_nhdsGT ht hB).comp (tendsto_div_nhdsGT_w hM))
  have ht_high : Tendsto (fun ε : ℝ ↦
      C * weightedGeometricMean t (A + (ε / m) • (1 : Matrix n n 𝕜)) (B + (ε / m) • 1) * Cᴴ)
      (𝓝[>] 0) (𝓝 (C * posSemidefWeightedGeometricMean t A B * Cᴴ)) :=
    (hconj_cont.tendsto _).comp
      ((hA.tendsto_weightedGeometricMean_nhdsGT ht hB).comp (tendsto_div_nhdsGT_w hm))
  have hmid := hCA_psd.tendsto_weightedGeometricMean_nhdsGT ht hCB_psd
  exact le_antisymm
    (le_of_tendsto_of_tendsto hmid ht_high
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using (hbounds ε hε).2))
    (le_of_tendsto_of_tendsto ht_low hmid
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using (hbounds ε hε).1))

/-- Unitary conjugation equivariance of `posSemidefWeightedGeometricMean` for `t ∈ [0, 1]`. -/
theorem PosSemidef.posSemidefWeightedGeometricMean_unitary_conj {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B U : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hU : U ∈ unitaryGroup n 𝕜) :
    posSemidefWeightedGeometricMean t (U * A * Uᴴ) (U * B * Uᴴ) =
      U * posSemidefWeightedGeometricMean t A B * Uᴴ :=
  hA.posSemidefWeightedGeometricMean_congr ht hB (Unitary.toUnits ⟨U, hU⟩).isUnit

/-- Weighted operator arithmetic–geometric mean inequality on positive semidefinite matrices: for
`t ∈ [0, 1]` and positive semidefinite `A, B`, `A #_t B ≤ (1 - t) • A + t • B`. -/
theorem PosSemidef.posSemidefWeightedGeometricMean_le_add {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    posSemidefWeightedGeometricMean t A B ≤ (1 - t) • A + t • B := by
  have hupper : Tendsto (fun ε : ℝ ↦
      (1 - t) • (A + ε • (1 : Matrix n n 𝕜)) + t • (B + ε • 1))
      (𝓝[>] 0) (𝓝 ((1 - t) • A + t • B)) := by
    have h0 : Continuous (fun ε : ℝ ↦
        (1 - t) • (A + ε • (1 : Matrix n n 𝕜)) + t • (B + ε • 1)) := by fun_prop
    simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine le_of_tendsto_of_tendsto (hA.tendsto_weightedGeometricMean_nhdsGT ht hB) hupper ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (posDef_add_smul_one_w hA hε).weightedGeometricMean_le_add ht
    (posDef_add_smul_one_w hB hε).posSemidef

/-- Transformer inequality for `posSemidefGeometricMean`: for positive semidefinite `A, B` and
any matrix `C`, `Cᴴ * (A # B) * C ≤ (Cᴴ * A * C) # (Cᴴ * B * C)`. -/
theorem PosSemidef.conjTranspose_mul_posSemidefGeometricMean_mul_le {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (C : Matrix n n 𝕜) :
    Cᴴ * posSemidefGeometricMean A B * C ≤
      posSemidefGeometricMean (Cᴴ * A * C) (Cᴴ * B * C) := by
  let G := posSemidefGeometricMean A B
  have hG_herm : G.IsHermitian := isHermitian_posSemidefGeometricMean A B
  have hCG_herm : (Cᴴ * G * C).IsHermitian := isHermitian_conjTranspose_mul_mul C hG_herm
  have hblock0 : (fromBlocks A G G B).PosSemidef := hA.fromBlocks_posSemidefGeometricMean hB
  let D : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks C 0 0 C
  have hblock1 : (Dᴴ * fromBlocks A G G B * D).PosSemidef :=
    hblock0.conjTranspose_mul_mul_same D
  have hblock_eq : Dᴴ * fromBlocks A G G B * D =
      fromBlocks (Cᴴ * A * C) (Cᴴ * G * C) (Cᴴ * G * C) (Cᴴ * B * C) := by
    simp only [D, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hblock_eq] at hblock1
  exact (hA.conjTranspose_mul_mul_same C).le_posSemidefGeometricMean_of_fromBlocks
    (hB.conjTranspose_mul_mul_same C) hCG_herm hblock1

end Properties

/-! ### Geodesic Midpoint and Weight Continuity on Positive Definite Matrices -/

section Geodesic

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Geodesic midpoint identity for `weightedGeometricMean` on positive definite matrices:
`(A #_s B) # (A #_u B) = A #_{(s + u) / 2} B` for all real weights `s, u`. -/
theorem PosDef.weightedGeometricMean_midpoint {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (s u : ℝ) :
    weightedGeometricMean (1 / 2) (weightedGeometricMean s A B) (weightedGeometricMean u A B) =
      weightedGeometricMean ((s + u) / 2) A B := by
  let C : Matrix n n 𝕜 := A ^ ((1 : ℝ) / 2)
  have hC : C.PosDef := hA.rpow_posDef ((1 : ℝ) / 2)
  let A2 : Matrix n n 𝕜 := A ^ (-(1 : ℝ) / 2)
  have hA2 : A2.PosDef := hA.rpow_posDef (-(1 : ℝ) / 2)
  let M : Matrix n n 𝕜 := A2 * B * A2
  have hM : M.PosDef := by
    simpa only [M, hA2.isHermitian.eq] using
      hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hA2.isUnit)
  have hMs : (M ^ s).PosDef := hM.rpow_posDef s
  have hMu : (M ^ u).PosDef := hM.rpow_posDef u
  have hinner : weightedGeometricMean (1 / 2) (M ^ s) (M ^ u) = M ^ ((s + u) / 2) := by
    rw [weightedGeometricMean_def,
      CFC.rpow_rpow M s (-(1 : ℝ) / 2) hM.isStrictlyPositive,
      CFC.rpow_rpow M s ((1 : ℝ) / 2) hM.isStrictlyPositive,
      ← CFC.rpow_add hM.isUnit, ← CFC.rpow_add hM.isUnit,
      CFC.rpow_rpow M (s * (-(1 : ℝ) / 2) + u + s * (-(1 : ℝ) / 2)) ((1 : ℝ) / 2)
        hM.isStrictlyPositive,
      ← CFC.rpow_add hM.isUnit, ← CFC.rpow_add hM.isUnit]
    congr 1
    ring
  have hcongr := hMs.weightedGeometricMean_congruence hMu hC.isUnit (1 / 2)
  rw [hC.isHermitian.eq, hinner] at hcongr
  have hs_eq : C * M ^ s * C = weightedGeometricMean s A B := by
    rw [weightedGeometricMean_def]
  have hu_eq : C * M ^ u * C = weightedGeometricMean u A B := by
    rw [weightedGeometricMean_def]
  have hsu_eq : C * M ^ ((s + u) / 2) * C = weightedGeometricMean ((s + u) / 2) A B := by
    rw [weightedGeometricMean_def]
  rw [hs_eq, hu_eq, hsu_eq] at hcongr
  exact hcongr.symm

/-- Continuity in the weight parameter `t ↦ weightedGeometricMean t A B` for fixed positive
definite matrices `A` and `B`. -/
theorem PosDef.continuous_weightedGeometricMean {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) : Continuous (fun t : ℝ ↦ weightedGeometricMean t A B) := by
  let A2 : Matrix n n 𝕜 := A ^ (-(1 : ℝ) / 2)
  have hA2 : A2.PosDef := hA.rpow_posDef (-(1 : ℝ) / 2)
  let M : Matrix n n 𝕜 := A2 * B * A2
  have hM : M.PosDef := by
    simpa only [M, hA2.isHermitian.eq] using
      hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hA2.isUnit)
  let U : Matrix n n 𝕜 := (hM.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let d : n → ℝ := hM.isHermitian.eigenvalues
  have hpow : ∀ t : ℝ, M ^ t = U * diagonal (fun i ↦ ((d i ^ t : ℝ) : 𝕜)) * Uᴴ := fun t ↦ by
    rw [CFC.rpow_eq_cfc_real hM.posSemidef.nonneg, hM.isHermitian.cfc_eq, IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply]
    rfl
  have hM_cont : Continuous (fun t : ℝ ↦ M ^ t) := by
    have hdiag_cont : Continuous (fun t : ℝ ↦ diagonal (fun i : n ↦ ((d i ^ t : ℝ) : 𝕜))) :=
      Continuous.matrix_diagonal (continuous_pi fun i ↦ RCLike.continuous_ofReal.comp
        ((Real.continuous_const_rpow (hM.eigenvalues_pos i).ne')))
    have hfull : Continuous (fun t : ℝ ↦ U * diagonal (fun i ↦ ((d i ^ t : ℝ) : 𝕜)) * Uᴴ) := by
      fun_prop
    refine hfull.congr fun t ↦ (hpow t).symm
  have hw_cont : Continuous (fun t : ℝ ↦ A ^ ((1 : ℝ) / 2) * M ^ t * A ^ ((1 : ℝ) / 2)) := by
    fun_prop
  simpa only [weightedGeometricMean_def, A2, M] using hw_cont

end Geodesic

/-! ### Diagonal Evaluation and Singular `Fin 2` Witnesses -/

section DiagonalAndWitnesses

/-- Entrywise evaluation of `posSemidefWeightedGeometricMean` on nonnegative real diagonal matrices
for `t ∈ [0, 1]`. -/
theorem posSemidefWeightedGeometricMean_diagonal_ofReal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b : n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    posSemidefWeightedGeometricMean t (diagonal (fun i ↦ (a i : 𝕜)))
        (diagonal (fun i ↦ (b i : 𝕜))) =
      diagonal (fun i ↦ (((a i ^ (1 - t) * b i ^ t : ℝ)) : 𝕜)) := by
  have hA : (diagonal (fun i ↦ (a i : 𝕜))).PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using ha i, by simp⟩
  have hB : (diagonal (fun i ↦ (b i : 𝕜))).PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hb i, by simp⟩
  have hdiag_gm : ∀ ε : ℝ, 0 < ε →
      weightedGeometricMean t (diagonal (fun i ↦ (a i : 𝕜)) + ε • (1 : Matrix n n 𝕜))
          (diagonal (fun i ↦ (b i : 𝕜)) + ε • 1) =
        diagonal (fun i ↦ ((((a i + ε) ^ (1 - t) * (b i + ε) ^ t : ℝ)) : 𝕜)) := by
    intro ε hε
    let X : Matrix n n 𝕜 := diagonal (fun i ↦ ((a i + ε : ℝ) : 𝕜))
    let Y : Matrix n n 𝕜 := diagonal (fun i ↦ ((b i + ε : ℝ) : 𝕜))
    have hX_eq : diagonal (fun i ↦ (a i : 𝕜)) + ε • (1 : Matrix n n 𝕜) = X := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]
      congr 1; ext i; simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    have hY_eq : diagonal (fun i ↦ (b i : 𝕜)) + ε • (1 : Matrix n n 𝕜) = Y := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]
      congr 1; ext i; simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    have haε_nn : ∀ i, 0 ≤ a i + ε := fun i ↦ (add_pos_of_nonneg_of_pos (ha i) hε).le
    have hbε_nn : ∀ i, 0 ≤ b i + ε := fun i ↦ (add_pos_of_nonneg_of_pos (hb i) hε).le
    rw [hX_eq, hY_eq, weightedGeometricMean_def, rpow_diagonal_ofReal haε_nn,
      rpow_diagonal_ofReal haε_nn, diagonal_mul_diagonal, diagonal_mul_diagonal]
    have hmid : (fun i : n ↦ (((a i + ε) ^ (-(1 : ℝ) / 2) : ℝ) : 𝕜) * ((b i + ε : ℝ) : 𝕜) *
        (((a i + ε) ^ (-(1 : ℝ) / 2) : ℝ) : 𝕜)) =
        fun i : n ↦ (((((a i + ε) ^ (-1 : ℝ) * (b i + ε) : ℝ)) : 𝕜)) := by
      ext i
      rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
      congr 1
      have hpos : 0 < a i + ε := add_pos_of_nonneg_of_pos (ha i) hε
      rw [mul_right_comm, ← Real.rpow_add hpos]
      congr 2; ring
    have hmid_nn : ∀ i, 0 ≤ (a i + ε) ^ (-1 : ℝ) * (b i + ε) :=
      fun i ↦ mul_nonneg (Real.rpow_nonneg (haε_nn i) _) (hbε_nn i)
    rw [hmid, rpow_diagonal_ofReal hmid_nn, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
    congr 1
    have hx : 0 < a i + ε := add_pos_of_nonneg_of_pos (ha i) hε
    have hy : 0 < b i + ε := add_pos_of_nonneg_of_pos (hb i) hε
    rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) hy.le, ← Real.rpow_mul hx.le]
    calc (a i + ε) ^ ((1 : ℝ) / 2) *
          ((a i + ε) ^ ((-1 : ℝ) * t) * (b i + ε) ^ t) * (a i + ε) ^ ((1 : ℝ) / 2)
        = ((a i + ε) ^ ((1 : ℝ) / 2) * (a i + ε) ^ ((1 : ℝ) / 2) *
            (a i + ε) ^ ((-1 : ℝ) * t)) * (b i + ε) ^ t := by ring
      _ = (a i + ε) ^ (1 - t) * (b i + ε) ^ t := by
          rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 2; ring
  have htend_rhs : Tendsto (fun ε : ℝ ↦
      diagonal (fun i ↦ ((((a i + ε) ^ (1 - t) * (b i + ε) ^ t : ℝ)) : 𝕜)))
      (𝓝[>] 0) (𝓝 (diagonal (fun i ↦ (((a i ^ (1 - t) * b i ^ t : ℝ)) : 𝕜)))) := by
    have h_entry : ∀ i : n, Continuous (fun ε : ℝ ↦ (a i + ε) ^ (1 - t) * (b i + ε) ^ t) := by
      intro i
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
        fun_prop
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
        fun_prop
      have hc1 : Continuous (fun ε : ℝ ↦ (a i + ε) ^ (1 - t)) :=
        (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (sub_pos.mpr ht_lt).le
      have hc2 : Continuous (fun ε : ℝ ↦ (b i + ε) ^ t) :=
        (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr ht_pos.le
      exact hc1.mul hc2
    have hcont : Continuous (fun ε : ℝ ↦
        diagonal (fun i : n ↦ ((((a i + ε) ^ (1 - t) * (b i + ε) ^ t : ℝ)) : 𝕜))) :=
      Continuous.matrix_diagonal (continuous_pi fun i ↦ RCLike.continuous_ofReal.comp (h_entry i))
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact tendsto_nhds_unique (hA.tendsto_weightedGeometricMean_nhdsGT ht hB)
    (htend_rhs.congr' (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
      (hdiag_gm ε hε).symm))

/-- Concrete singular `Fin 2` witnesses for `Matrix.posSemidefWeightedGeometricMean`:
showing diagonal weighted mean evaluation at `t = 1 / 4` on singular `diag(16, 0)` and
`diag(1, 81)`, and separation from the naive pseudoinverse formula at `t = 1` on
`diag(1, 0)` and the rank-one projection `[[1, 1], [1, 1]]`. -/
theorem exists_posSemidefWeightedGeometricMean_singular_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![16, 0]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 81]
    let P : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 1], ![1, 1]]
    A.PosSemidef ∧ B.PosSemidef ∧ ¬A.PosDef ∧
      P.PosSemidef ∧ Q.PosSemidef ∧
      posSemidefWeightedGeometricMean (1 / 4) A B = diagonal ![8, 0] ∧
      posSemidefWeightedGeometricMean 1 P Q = Q ∧
      weightedGeometricMean 1 P Q ≠ Q := by
  intro A B P Q
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnotA : ¬A.PosDef := fun h ↦ by
    have h1 := h.diag_pos (i := (1 : Fin 2))
    simp [A] at h1
  have hP : P.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ : Q.PosSemidef := by
    let R : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    have hR : Rᴴ * R = Q := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, Q, Matrix.mul_apply]
    rw [← hR]
    exact posSemidef_conjTranspose_mul_self R
  have hAB : posSemidefWeightedGeometricMean (1 / 4) A B = diagonal ![8, 0] := by
    have hA' : A = diagonal (fun i : Fin 2 ↦ (![(16 : ℝ), 0] i : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, RCLike.ofReal_ofNat]
    have hB' : B = diagonal (fun i : Fin 2 ↦ (![(1 : ℝ), 81] i : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, RCLike.ofReal_ofNat]
    rw [hA', hB', posSemidefWeightedGeometricMean_diagonal_ofReal ⟨by norm_num, by norm_num⟩
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)]
    have h16 : (16 : ℝ) ^ (1 - (1 / 4 : ℝ)) = 8 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h0 : (0 : ℝ) ^ (1 - (1 / 4 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [one_div] at h16 h0 ⊢ <;>
      simp [h16, h0, RCLike.ofReal_ofNat]
  have hPQ : posSemidefWeightedGeometricMean 1 P Q = Q := hP.posSemidefWeightedGeometricMean_one hQ
  have hPQ_naive : weightedGeometricMean 1 P Q ≠ Q := by
    intro heq
    have hP_diag : P = diagonal (fun i : Fin 2 ↦ (![(1 : ℝ), 0] i : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    have hPr1 : P ^ ((1 : ℝ) / 2) = P := by
      rw [hP_diag, rpow_diagonal_ofReal (fun i ↦ by fin_cases i <;> norm_num)]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hPr2 : P ^ (-(1 : ℝ) / 2) = P := by
      rw [hP_diag, rpow_diagonal_ofReal (fun i ↦ by fin_cases i <;> norm_num)]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hmid_psd : (P * Q * P).PosSemidef := by
      simpa only [hP.isHermitian.eq] using hQ.mul_mul_conjTranspose_same P
    have h11 : (weightedGeometricMean 1 P Q) 1 1 = 0 := by
      rw [weightedGeometricMean_def, hPr1, hPr2, CFC.rpow_one _ hmid_psd.nonneg]
      simp [P, Matrix.mul_apply]
    have hQ11 : Q 1 1 = 1 := by simp [Q]
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 1 1) heq
    rw [h11, hQ11] at h01
    exact zero_ne_one h01
  exact ⟨hA, hB, hnotA, hP, hQ, hAB, hPQ, hPQ_naive⟩

end DiagonalAndWitnesses

end Matrix
