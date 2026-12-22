/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.WeightedGeometricMean

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Positive Semidefinite Matrix Geometric Mean

For finite square matrices over an `RCLike` scalar field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$), this
module constructs the Kubo–Ando geometric mean $A \# B$ on the full positive semidefinite cone via
monotone downward regularization:
\[
  A \# B \coloneqq \lim_{k \to \infty} (A + (k + 1)^{-1} I) \#_{1/2} (B + (k + 1)^{-1} I)
\]
when $A, B \ge 0$, and $0$ otherwise.

## Main declarations

- `Matrix.posSemidefGeometricMean`, `Matrix.posSemidefGeometricMean_def`,
  `Matrix.PosSemidef.posSemidefGeometricMean_eq_limUnder`,
  `Matrix.posSemidefGeometricMean_of_not_posSemidef_left`,
  `Matrix.posSemidefGeometricMean_of_not_posSemidef_right`,
  `Matrix.posSemidef_posSemidefGeometricMean`, `Matrix.isHermitian_posSemidefGeometricMean`.
- `Matrix.PosSemidef.tendsto_geometricMean_nhdsGT`,
  `Matrix.PosSemidef.posSemidefGeometricMean_le_geometricMean_add_smul`,
  `Matrix.PosDef.posSemidefGeometricMean_eq_geometricMean`,
  `Matrix.PosDef.posSemidefGeometricMean_eq_geometricMean_of_posSemidef`,
  `Matrix.PosDef.posSemidefGeometricMean_eq_weightedGeometricMean`,
  `Matrix.PosSemidef.posSemidefGeometricMean_comm`,
  `Matrix.PosSemidef.posSemidefGeometricMean_self`, `Matrix.posSemidefGeometricMean_zero_left`,
  `Matrix.posSemidefGeometricMean_zero_right`, `Matrix.PosSemidef.posSemidefGeometricMean_mono`,
  `Matrix.PosSemidef.posSemidefGeometricMean_smul`,
  `Matrix.PosSemidef.posSemidefGeometricMean_congr`,
  `Matrix.PosSemidef.posSemidefGeometricMean_unitary_conj`,
  `Matrix.PosSemidef.posSemidefGeometricMean_le_half_add`,
  `Matrix.PosSemidef.posSemidefGeometricMean_le_weighted_add`,
  `Matrix.PosSemidef.posSemidefGeometricMean_fromBlocks_zero`.
- `Matrix.PosSemidef.fromBlocks_posSemidefGeometricMean`,
  `Matrix.PosSemidef.le_posSemidefGeometricMean_of_fromBlocks`,
  `Matrix.PosSemidef.isGreatest_posSemidefGeometricMean`.
- `Matrix.PosSemidef.exists_unitary_posSemidefGeometricMean_eq`,
  `Matrix.PosDef.unique_unitary_posSemidefGeometricMean_eq`,
  `Matrix.PosDef.existsUnique_unitary_posSemidefGeometricMean_eq`.
- `Matrix.posSemidefGeometricMean_diagonal_ofReal`,
  `Matrix.exists_posSemidefGeometricMean_singular_fin_two`.

## References

* Jean-Christophe Bourin, Eun-Young Lee, *Diagonal and off-diagonal blocks of positive definite
  partitioned matrices*, arXiv:2307.02034 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Private Helpers -/

section NoFintypeHelpers

variable {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]

private lemma posDef_add_smul_one {M : Matrix n n 𝕜} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (M + ε • (1 : Matrix n n 𝕜)).PosDef :=
  PosDef.posSemidef_add hM ((Matrix.PosDef.one (n := n) (R := 𝕜)).smul hε)

private lemma tendsto_add_smul_one_nhdsGT (M : Matrix n n 𝕜) :
    Tendsto (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) (𝓝[>] 0) (𝓝 M) := by
  have h0 : Continuous (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) := by fun_prop
  simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

end NoFintypeHelpers

section BlockHelpers

variable {𝕜 n m : Type*} [RCLike 𝕜] [Finite n] [Finite m]

private lemma posDef_fromBlocks_zero {A : Matrix n n 𝕜} {B : Matrix m m 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) : (Matrix.fromBlocks A 0 0 B).PosDef := by
  classical
  have := Fintype.ofFinite n
  have := Fintype.ofFinite m
  have hHerm : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, hA.isHermitian.eq,
      hB.isHermitian.eq]
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun w hw ↦ ?_
  have hquad : star w ⬝ᵥ (Matrix.fromBlocks A 0 0 B) *ᵥ w =
      star (w ∘ Sum.inl) ⬝ᵥ A *ᵥ (w ∘ Sum.inl) +
        star (w ∘ Sum.inr) ⬝ᵥ B *ᵥ (w ∘ Sum.inr) := by
    rw [fromBlocks_mulVec, dotProduct_block]
    simp [Function.comp_def, Pi.star_def]
  rw [hquad]
  by_cases h1 : w ∘ Sum.inl = 0
  · have h2 : w ∘ Sum.inr ≠ 0 := fun h2 ↦ hw <| by
      ext (i | j)
      · exact congrFun h1 i
      · exact congrFun h2 j
    simpa [h1] using hB.dotProduct_mulVec_pos h2
  · have hnonneg := hB.posSemidef.dotProduct_mulVec_nonneg (w ∘ Sum.inr)
    exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1) hnonneg

private lemma posSemidef_fromBlocks_zero {A : Matrix n n 𝕜} {B : Matrix m m 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  have := Fintype.ofFinite m
  have hHerm : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, hA.isHermitian.eq,
      hB.isHermitian.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
  rw [fromBlocks_mulVec, dotProduct_block]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero,
    zero_add]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

end BlockHelpers

section SqrtTendsto

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

attribute [local instance] Classical.decEq

private lemma tendsto_cfc_sqrt {ι : Type*} {l : Filter ι} {F : ι → Matrix n n 𝕜}
    {M : Matrix n n 𝕜} (hF : Tendsto F l (𝓝 M))
    (hF_psd : ∀ᶠ k in l, (F k).PosSemidef) (hM : M.PosSemidef) :
    Tendsto (fun k ↦ CFC.sqrt (F k)) l (𝓝 (CFC.sqrt M)) := by
  have hcont := (TauCeti.continuousOn_matrix_cfc (n := n) (𝕜 := 𝕜) (f := Real.sqrt)
    Real.continuous_sqrt M hM.isHermitian).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hF
      (by filter_upwards [hF_psd] with k hk using hk.isHermitian))
  have hM_eq : CFC.sqrt M = cfc Real.sqrt M := by
    rw [CFC.sqrt_eq_real_sqrt M hM.nonneg, cfcₙ_eq_cfc]
  rw [hM_eq]
  refine hcont.congr' ?_
  filter_upwards [hF_psd] with k hk
  dsimp only [Function.comp_def]
  rw [CFC.sqrt_eq_real_sqrt (F k) hk.nonneg, cfcₙ_eq_cfc]

end SqrtTendsto

section Helpers

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma tendsto_div_nhdsGT {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ ε / r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : Continuous (fun ε : ℝ ↦ ε / r) := by fun_prop
    simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using div_pos hε hr

private lemma tendsto_inv_nat_add_one_nhdsGT :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (by positivity))

private lemma geometricMean_mono_posDef {A₁ A₂ B₁ B₂ : Matrix n n 𝕜}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    TauCeti.geometricMean A₁ B₁ ≤ TauCeti.geometricMean A₂ B₂ := by
  rw [← hA₁.weightedGeometricMean_half B₁, ← hA₂.weightedGeometricMean_half B₂]
  exact PosDef.weightedGeometricMean_mono ⟨by norm_num, by norm_num⟩ hA₁ hA₂ hB₁ hB₂ hA hB

private lemma geometricMean_add_smul_mono {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) :
    TauCeti.geometricMean (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1) ≤
      TauCeti.geometricMean (A + δ • (1 : Matrix n n 𝕜)) (B + δ • 1) := by
  have hδ : 0 < δ := hε.trans_le hεδ
  have h1 : ε • (1 : Matrix n n 𝕜) ≤ δ • (1 : Matrix n n 𝕜) :=
    smul_le_smul_of_nonneg_right hεδ PosSemidef.one.nonneg
  exact geometricMean_mono_posDef (posDef_add_smul_one hA hε) (posDef_add_smul_one hA hδ)
    (posDef_add_smul_one hB hε) (posDef_add_smul_one hB hδ)
    (add_le_add_right h1 A) (add_le_add_right h1 B)

private lemma tendsto_quadForm_nhdsGT {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (x : n → 𝕜) :
    let q : ℝ → ℝ := fun ε ↦ RCLike.re (star x ⬝ᵥ
      TauCeti.geometricMean (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1) *ᵥ x)
    Tendsto q (𝓝[>] 0) (𝓝 (sInf (q '' Ioi 0))) := by
  intro q
  have hnonneg : ∀ ε > 0, 0 ≤ q ε := fun ε _ ↦
    (nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg _ _)).re_dotProduct_nonneg x
  have hmono : ∀ {ε δ : ℝ}, 0 < ε → ε ≤ δ → q ε ≤ q δ := fun {ε δ} hε hεδ ↦ by
    have hgm := geometricMean_add_smul_mono hA hB hε hεδ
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

private lemma re_hermitian_apply_eq_polarization {H : Matrix n n 𝕜} (hH : H.IsHermitian)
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

private lemma im_hermitian_apply_eq_polarization {H : Matrix n n 𝕜} (hH : H.IsHermitian)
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

private lemma exists_tendsto_geometricMean_nhdsGT {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ L : Matrix n n 𝕜,
      Tendsto (fun ε : ℝ ↦ TauCeti.geometricMean (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1))
        (𝓝[>] 0) (𝓝 L) := by
  let M : ℝ → Matrix n n 𝕜 := fun ε ↦
    TauCeti.geometricMean (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1)
  let q : (n → 𝕜) → ℝ → ℝ := fun x ε ↦ RCLike.re (star x ⬝ᵥ M ε *ᵥ x)
  let qLim : (n → 𝕜) → ℝ := fun x ↦ sInf (q x '' Ioi 0)
  have hq : ∀ x : n → 𝕜, Tendsto (q x) (𝓝[>] 0) (𝓝 (qLim x)) :=
    fun x ↦ tendsto_quadForm_nhdsGT hA hB x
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
      (re_hermitian_apply_eq_polarization isHermitian_geometricMean i j).symm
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
      (im_hermitian_apply_eq_polarization isHermitian_geometricMean i j).symm
  refine (hre.add him).congr (fun ε ↦ RCLike.re_add_im (M ε i j))

end Helpers

/-! ### Definition and Fundamental Limit Characterization -/

section Basic

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The **positive semidefinite matrix geometric mean** `A # B` defined as the entrywise limit
of `(A + (k + 1)⁻¹ • 1) #_{1/2} (B + (k + 1)⁻¹ • 1)` as `k → ∞` when `A` and `B` are positive
semidefinite, and `0` otherwise. -/
def posSemidefGeometricMean (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  @ite _ (A.PosSemidef ∧ B.PosSemidef) (Classical.propDecidable _)
    (Filter.limUnder Filter.atTop fun k : ℕ ↦
      TauCeti.geometricMean (A + ((k + 1 : ℕ) : ℝ)⁻¹ • (1 : Matrix n n 𝕜))
        (B + ((k + 1 : ℕ) : ℝ)⁻¹ • 1))
    0

/-- Definitional expansion of `Matrix.posSemidefGeometricMean`. -/
theorem posSemidefGeometricMean_def (A B : Matrix n n 𝕜) :
    posSemidefGeometricMean A B =
      @ite _ (A.PosSemidef ∧ B.PosSemidef) (Classical.propDecidable _)
        (Filter.limUnder Filter.atTop fun k : ℕ ↦
          TauCeti.geometricMean (A + ((k + 1 : ℕ) : ℝ)⁻¹ • (1 : Matrix n n 𝕜))
            (B + ((k + 1 : ℕ) : ℝ)⁻¹ • 1))
        0 := by
  rw [posSemidefGeometricMean]

/-- On positive semidefinite matrices, `Matrix.posSemidefGeometricMean` equals the sequential
limit along `k ↦ (k + 1)⁻¹`. -/
theorem PosSemidef.posSemidefGeometricMean_eq_limUnder {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    posSemidefGeometricMean A B =
      Filter.limUnder Filter.atTop fun k : ℕ ↦
        TauCeti.geometricMean (A + ((k + 1 : ℕ) : ℝ)⁻¹ • (1 : Matrix n n 𝕜))
          (B + ((k + 1 : ℕ) : ℝ)⁻¹ • 1) := by
  rw [posSemidefGeometricMean_def]
  exact ite_eq_left ⟨hA, hB⟩

/-- Outside the positive semidefinite cone on the left, `posSemidefGeometricMean` takes the
junk value `0`. -/
theorem posSemidefGeometricMean_of_not_posSemidef_left {A : Matrix n n 𝕜}
    (hA : ¬A.PosSemidef) (B : Matrix n n 𝕜) :
    posSemidefGeometricMean A B = 0 := by
  rw [posSemidefGeometricMean_def]
  exact ite_eq_right fun h ↦ hA h.1

/-- Outside the positive semidefinite cone on the right, `posSemidefGeometricMean` takes the
junk value `0`. -/
theorem posSemidefGeometricMean_of_not_posSemidef_right (A : Matrix n n 𝕜)
    {B : Matrix n n 𝕜} (hB : ¬B.PosSemidef) :
    posSemidefGeometricMean A B = 0 := by
  rw [posSemidefGeometricMean_def]
  exact ite_eq_right fun h ↦ hB h.2

/-- Continuous right-hand limit characterization: as `ε → 0⁺`,
`TauCeti.geometricMean (A + ε • 1) (B + ε • 1)` converges entrywise to
`posSemidefGeometricMean A B`. -/
theorem PosSemidef.tendsto_geometricMean_nhdsGT {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Tendsto (fun ε : ℝ ↦ TauCeti.geometricMean (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1))
      (𝓝[>] 0) (𝓝 (posSemidefGeometricMean A B)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_geometricMean_nhdsGT hA hB
  have hseq : Tendsto (fun k : ℕ ↦
      TauCeti.geometricMean (A + ((k + 1 : ℕ) : ℝ)⁻¹ • (1 : Matrix n n 𝕜))
        (B + ((k + 1 : ℕ) : ℝ)⁻¹ • 1)) atTop (𝓝 L) :=
    hL.comp tendsto_inv_nat_add_one_nhdsGT
  have hlim : posSemidefGeometricMean A B = L := by
    rw [hA.posSemidefGeometricMean_eq_limUnder hB]
    exact hseq.limUnder_eq
  rwa [hlim]

/-- Monotone downward regularization bound: for every `ε > 0`,
`posSemidefGeometricMean A B ≤ TauCeti.geometricMean (A + ε • 1) (B + ε • 1)`. -/
theorem PosSemidef.posSemidefGeometricMean_le_geometricMean_add_smul {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    posSemidefGeometricMean A B ≤
      TauCeti.geometricMean (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1) := by
  have hmem : Ioo 0 ε ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hε))
  refine le_of_tendsto (hA.tendsto_geometricMean_nhdsGT hB) ?_
  filter_upwards [hmem] with δ hδ
  exact geometricMean_add_smul_mono hA hB hδ.1 hδ.2.le

/-- `posSemidefGeometricMean A B` is always positive semidefinite. -/
theorem posSemidef_posSemidefGeometricMean (A B : Matrix n n 𝕜) :
    (posSemidefGeometricMean A B).PosSemidef := by
  by_cases h : A.PosSemidef ∧ B.PosSemidef
  · refine isClosed_setOfPred_posSemidef.mem_of_tendsto
      (h.1.tendsto_geometricMean_nhdsGT h.2) (Eventually.of_forall fun ε ↦ ?_)
    exact nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg _ _)
  · rw [posSemidefGeometricMean_def, ite_eq_right h]
    exact PosSemidef.zero

/-- `posSemidefGeometricMean A B` is always Hermitian. -/
theorem isHermitian_posSemidefGeometricMean (A B : Matrix n n 𝕜) :
    (posSemidefGeometricMean A B).IsHermitian :=
  (posSemidef_posSemidefGeometricMean A B).isHermitian

/-- When `A` is positive definite and `B` is positive semidefinite,
`posSemidefGeometricMean A B` agrees with `TauCeti.geometricMean A B`. -/
theorem PosDef.posSemidefGeometricMean_eq_geometricMean_of_posSemidef {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    posSemidefGeometricMean A B = TauCeti.geometricMean A B := by
  let f : ℝ → Matrix n n 𝕜 := fun ε ↦ A + ε • (1 : Matrix n n 𝕜)
  let g : ℝ → Matrix n n 𝕜 := fun ε ↦ B + ε • (1 : Matrix n n 𝕜)
  have hf_psd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (f ε).PosSemidef := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (posDef_add_smul_one hA.posSemidef hε).posSemidef
  have hg_psd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (g ε).PosSemidef := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (posDef_add_smul_one hB hε).posSemidef
  have hsqrtA : Tendsto (fun ε ↦ CFC.sqrt (f ε)) (𝓝[>] 0) (𝓝 (CFC.sqrt A)) := by
    convert tendsto_cfc_sqrt (tendsto_add_smul_one_nhdsGT A) hf_psd hA.posSemidef
  have hsqrtA_det : (CFC.sqrt A).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)).ne_zero
  have hsqrtA_inv : Tendsto (fun ε ↦ (CFC.sqrt (f ε))⁻¹) (𝓝[>] 0) (𝓝 (CFC.sqrt A)⁻¹) :=
    (continuousAt_id.matrix_inv hsqrtA_det).tendsto.comp hsqrtA
  have hmid_psd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((CFC.sqrt (f ε))⁻¹ * g ε * (CFC.sqrt (f ε))⁻¹).PosSemidef := by
    filter_upwards [hg_psd] with ε hge
    have hinvH : ((CFC.sqrt (f ε))⁻¹).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (f ε))).isHermitian.inv
    simpa only [hinvH.eq] using hge.mul_mul_conjTranspose_same (CFC.sqrt (f ε))⁻¹
  have hmidA_psd : ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).PosSemidef := by
    have hinvH : ((CFC.sqrt A)⁻¹).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv
    simpa only [hinvH.eq] using hB.mul_mul_conjTranspose_same (CFC.sqrt A)⁻¹
  have hmid_tend : Tendsto (fun ε ↦ (CFC.sqrt (f ε))⁻¹ * g ε * (CFC.sqrt (f ε))⁻¹)
      (𝓝[>] 0) (𝓝 ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)) :=
    (hsqrtA_inv.mul (tendsto_add_smul_one_nhdsGT B)).mul hsqrtA_inv
  have hsqrt_mid :
      Tendsto (fun ε ↦ CFC.sqrt ((CFC.sqrt (f ε))⁻¹ * g ε * (CFC.sqrt (f ε))⁻¹))
        (𝓝[>] 0) (𝓝 (CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹))) := by
    convert tendsto_cfc_sqrt hmid_tend hmid_psd hmidA_psd
  have hgm_tend : Tendsto (fun ε ↦ TauCeti.geometricMean (f ε) (g ε))
      (𝓝[>] 0) (𝓝 (TauCeti.geometricMean A B)) := by
    have hprod := (hsqrtA.mul hsqrt_mid).mul hsqrtA
    refine (hprod.congr fun ε ↦ ?_).trans_eq ?_
    · rw [TauCeti.geometricMean_eq_sqrt_mul_mul, Matrix.nonsing_inv_eq_ringInverse]
    · rw [TauCeti.geometricMean_eq_sqrt_mul_mul, Matrix.nonsing_inv_eq_ringInverse]
  exact tendsto_nhds_unique (hA.posSemidef.tendsto_geometricMean_nhdsGT hB) hgm_tend

/-- On positive definite matrices, `posSemidefGeometricMean A B` coincides with
`TauCeti.geometricMean A B`. -/
theorem PosDef.posSemidefGeometricMean_eq_geometricMean {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    posSemidefGeometricMean A B = TauCeti.geometricMean A B :=
  hA.posSemidefGeometricMean_eq_geometricMean_of_posSemidef hB.posSemidef

/-- On positive definite `A` and positive semidefinite `B`, `posSemidefGeometricMean A B`
coincides with `weightedGeometricMean (1 / 2) A B`. -/
theorem PosDef.posSemidefGeometricMean_eq_weightedGeometricMean {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    posSemidefGeometricMean A B = weightedGeometricMean (1 / 2) A B := by
  rw [hA.posSemidefGeometricMean_eq_geometricMean_of_posSemidef hB,
    hA.weightedGeometricMean_half B]

end Basic

/-! ### Algebraic, Order, Congruence, and Block-Diagonal Properties -/

section Properties

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Symmetry of the positive semidefinite geometric mean: `A # B = B # A`. -/
theorem PosSemidef.posSemidefGeometricMean_comm {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    posSemidefGeometricMean A B = posSemidefGeometricMean B A := by
  have hseq : (fun k : ℕ ↦
      TauCeti.geometricMean (A + ((k + 1 : ℕ) : ℝ)⁻¹ • (1 : Matrix n n 𝕜))
        (B + ((k + 1 : ℕ) : ℝ)⁻¹ • 1)) =
      fun k : ℕ ↦
        TauCeti.geometricMean (B + ((k + 1 : ℕ) : ℝ)⁻¹ • (1 : Matrix n n 𝕜))
          (A + ((k + 1 : ℕ) : ℝ)⁻¹ • 1) := by
    ext k : 1
    exact TauCeti.geometricMean_comm
      (posDef_add_smul_one hA (by positivity)).isStrictlyPositive
      (posDef_add_smul_one hB (by positivity)).isStrictlyPositive
  rw [hA.posSemidefGeometricMean_eq_limUnder hB, hB.posSemidefGeometricMean_eq_limUnder hA, hseq]

/-- Self-idempotence of the positive semidefinite geometric mean: `A # A = A`. -/
@[simp, grind =]
theorem PosSemidef.posSemidefGeometricMean_self {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    posSemidefGeometricMean A A = A := by
  have hgm : Tendsto (fun ε : ℝ ↦
      TauCeti.geometricMean (A + ε • (1 : Matrix n n 𝕜)) (A + ε • 1)) (𝓝[>] 0) (𝓝 A) := by
    refine (tendsto_add_smul_one_nhdsGT A).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (TauCeti.geometricMean_self (posDef_add_smul_one hA hε).isStrictlyPositive).symm
  exact tendsto_nhds_unique (hA.tendsto_geometricMean_nhdsGT hA) hgm

private lemma geometricMean_le_weighted_add_posDef {X Y : Matrix n n 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) {s : ℝ} (hs : 0 < s) :
    TauCeti.geometricMean X Y ≤ s⁻¹ • X + (s / 4) • Y := by
  have hc : 0 < 2 * s⁻¹ := by positivity
  have hd : 0 < 2⁻¹ * s := by positivity
  have hscale : weightedGeometricMean (1 / 2) ((2 * s⁻¹) • X) ((2⁻¹ * s) • Y) =
      TauCeti.geometricMean X Y := by
    rw [one_div, hX.weightedGeometricMean_smul hY hc hd 2⁻¹]
    have hexp : (2 * s⁻¹) ^ (1 - 2⁻¹ : ℝ) * (2⁻¹ * s) ^ (2⁻¹ : ℝ) = 1 := by
      rw [show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num, ← Real.mul_rpow hc.le hd.le,
        show (2 * s⁻¹) * (2⁻¹ * s) = 1 by field_simp [hs.ne'], Real.one_rpow]
    rw [hexp, one_smul, hX.weightedGeometricMean_inv_two Y]
  have hagm := (hX.smul hc).weightedGeometricMean_le_add (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩ (hY.smul hd).posSemidef
  rw [hscale] at hagm
  refine hagm.trans_eq ?_
  rw [smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Left zero annihilation for `posSemidefGeometricMean`: `0 # B = 0`. -/
@[simp, grind =]
theorem posSemidefGeometricMean_zero_left (B : Matrix n n 𝕜) :
    posSemidefGeometricMean 0 B = 0 := by
  by_cases hB : B.PosSemidef
  · have hbound : ∀ ε : ℝ, 0 < ε →
        TauCeti.geometricMean ((0 : Matrix n n 𝕜) + ε • (1 : Matrix n n 𝕜)) (B + ε • 1) ≤
          Real.sqrt ε • (1 : Matrix n n 𝕜) + (Real.sqrt ε / 4) • (B + ε • 1) := by
      intro ε hε
      have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      have hle := geometricMean_le_weighted_add_posDef
        ((Matrix.PosDef.one (n := n) (R := 𝕜)).smul hε) (posDef_add_smul_one hB hε) hs
      have hcoef : (Real.sqrt ε)⁻¹ * ε = Real.sqrt ε := by
        rw [inv_mul_eq_iff_eq_mul₀ hs.ne', Real.mul_self_sqrt hε.le]
      simpa only [zero_add, smul_smul, hcoef] using hle
    have hupper : Tendsto (fun ε : ℝ ↦
        Real.sqrt ε • (1 : Matrix n n 𝕜) + (Real.sqrt ε / 4) • (B + ε • 1))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : Continuous (fun ε : ℝ ↦
          Real.sqrt ε • (1 : Matrix n n 𝕜) + (Real.sqrt ε / 4) • (B + ε • 1)) := by fun_prop
      simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hle0 : posSemidefGeometricMean (0 : Matrix n n 𝕜) B ≤ 0 :=
      le_of_tendsto_of_tendsto (PosSemidef.zero.tendsto_geometricMean_nhdsGT hB) hupper
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using hbound ε hε)
    exact le_antisymm hle0 (posSemidef_posSemidefGeometricMean 0 B).nonneg
  · exact posSemidefGeometricMean_of_not_posSemidef_right 0 hB

/-- Right zero annihilation for `posSemidefGeometricMean`: `A # 0 = 0`. -/
@[simp, grind =]
theorem posSemidefGeometricMean_zero_right (A : Matrix n n 𝕜) :
    posSemidefGeometricMean A 0 = 0 := by
  by_cases hA : A.PosSemidef
  · rw [hA.posSemidefGeometricMean_comm PosSemidef.zero, posSemidefGeometricMean_zero_left]
  · exact posSemidefGeometricMean_of_not_posSemidef_left hA 0

/-- Joint Loewner monotonicity of `posSemidefGeometricMean`: if `0 ≤ A ≤ A'` and `0 ≤ B ≤ B'`,
then `A # B ≤ A' # B'`. -/
theorem PosSemidef.posSemidefGeometricMean_mono {A A' B B' : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAA' : A ≤ A') (hBB' : B ≤ B') :
    posSemidefGeometricMean A B ≤ posSemidefGeometricMean A' B' := by
  have hA' : A'.PosSemidef := nonneg_iff_posSemidef.mp (hA.nonneg.trans hAA')
  have hB' : B'.PosSemidef := nonneg_iff_posSemidef.mp (hB.nonneg.trans hBB')
  refine le_of_tendsto_of_tendsto (hA.tendsto_geometricMean_nhdsGT hB)
    (hA'.tendsto_geometricMean_nhdsGT hB') ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact geometricMean_mono_posDef (posDef_add_smul_one hA hε) (posDef_add_smul_one hA' hε)
    (posDef_add_smul_one hB hε) (posDef_add_smul_one hB' hε)
    (add_le_add_left hAA' _) (add_le_add_left hBB' _)

/-- Positive homogeneity in both arguments: for `c, d ≥ 0` and positive semidefinite `A, B`,
`(c • A) # (d • B) = √(c * d) • (A # B)`. -/
theorem PosSemidef.posSemidefGeometricMean_smul {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    posSemidefGeometricMean (c • A) (d • B) =
      Real.sqrt (c * d) • posSemidefGeometricMean A B := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp
  let m : ℝ := min c d
  let M : ℝ := max c d
  have hm : 0 < m := lt_min hc_pos hd_pos
  have hM : 0 < M := lt_max_of_lt_left hc_pos
  have hsqrt_eq : c ^ (1 - (1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) = Real.sqrt (c * d) := by
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.mul_rpow hc hd, ← Real.sqrt_eq_rpow]
  have hscale_gm : ∀ δ : ℝ, 0 < δ →
      TauCeti.geometricMean (c • (A + δ • (1 : Matrix n n 𝕜))) (d • (B + δ • 1)) =
        Real.sqrt (c * d) • TauCeti.geometricMean (A + δ • (1 : Matrix n n 𝕜)) (B + δ • 1) := by
    intro δ hδ
    have hAδ := posDef_add_smul_one hA hδ
    have hBδ := posDef_add_smul_one hB hδ
    rw [← (hAδ.smul hc_pos).weightedGeometricMean_half (d • (B + δ • 1)),
      hAδ.weightedGeometricMean_smul hBδ hc_pos hd_pos (1 / 2), hsqrt_eq,
      hAδ.weightedGeometricMean_half]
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
      Real.sqrt (c * d) • TauCeti.geometricMean (A + (ε / M) • (1 : Matrix n n 𝕜))
          (B + (ε / M) • 1) ≤
        TauCeti.geometricMean (c • A + ε • (1 : Matrix n n 𝕜)) (d • B + ε • 1) ∧
      TauCeti.geometricMean (c • A + ε • (1 : Matrix n n 𝕜)) (d • B + ε • 1) ≤
        Real.sqrt (c * d) • TauCeti.geometricMean (A + (ε / m) • (1 : Matrix n n 𝕜))
          (B + (ε / m) • 1) := by
    intro ε hε
    have hεM : 0 < ε / M := div_pos hε hM
    have hεm : 0 < ε / m := div_pos hε hm
    refine ⟨?_, ?_⟩
    · rw [← hscale_gm (ε / M) hεM]
      exact geometricMean_mono_posDef
        ((posDef_add_smul_one hA hεM).smul hc_pos) (posDef_add_smul_one (hA.smul hc) hε)
        ((posDef_add_smul_one hB hεM).smul hd_pos) (posDef_add_smul_one (hB.smul hd) hε)
        (hlow_cmp hc_pos (le_max_left c d) hε) (hlow_cmp hd_pos (le_max_right c d) hε)
    · rw [← hscale_gm (ε / m) hεm]
      exact geometricMean_mono_posDef
        (posDef_add_smul_one (hA.smul hc) hε) ((posDef_add_smul_one hA hεm).smul hc_pos)
        (posDef_add_smul_one (hB.smul hd) hε) ((posDef_add_smul_one hB hεm).smul hd_pos)
        (hhigh_cmp hc_pos (min_le_left c d) hε) (hhigh_cmp hd_pos (min_le_right c d) hε)
  have ht_low : Tendsto (fun ε : ℝ ↦ Real.sqrt (c * d) •
      TauCeti.geometricMean (A + (ε / M) • (1 : Matrix n n 𝕜)) (B + (ε / M) • 1))
      (𝓝[>] 0) (𝓝 (Real.sqrt (c * d) • posSemidefGeometricMean A B)) :=
    ((hA.tendsto_geometricMean_nhdsGT hB).comp (tendsto_div_nhdsGT hM)).const_smul
      (Real.sqrt (c * d))
  have ht_high : Tendsto (fun ε : ℝ ↦ Real.sqrt (c * d) •
      TauCeti.geometricMean (A + (ε / m) • (1 : Matrix n n 𝕜)) (B + (ε / m) • 1))
      (𝓝[>] 0) (𝓝 (Real.sqrt (c * d) • posSemidefGeometricMean A B)) :=
    ((hA.tendsto_geometricMean_nhdsGT hB).comp (tendsto_div_nhdsGT hm)).const_smul
      (Real.sqrt (c * d))
  have hmid := (hA.smul hc).tendsto_geometricMean_nhdsGT (hB.smul hd)
  exact le_antisymm
    (le_of_tendsto_of_tendsto hmid ht_high
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using (hbounds ε hε).2))
    (le_of_tendsto_of_tendsto ht_low hmid
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using (hbounds ε hε).1))

private lemma posDef_le_norm_add_one_smul {P : Matrix n n 𝕜} (hP : P.PosDef) :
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

/-- Congruence equivariance of `posSemidefGeometricMean`: for any invertible matrix `C`,
`(C * A * Cᴴ) # (C * B * Cᴴ) = C * (A # B) * Cᴴ`. -/
theorem PosSemidef.posSemidefGeometricMean_congr {A B C : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : IsUnit C) :
    posSemidefGeometricMean (C * A * Cᴴ) (C * B * Cᴴ) = C * posSemidefGeometricMean A B * Cᴴ := by
  let P : Matrix n n 𝕜 := C * Cᴴ
  have hP : P.PosDef := PosDef.mul_conjTranspose_self C (Matrix.vecMul_injective_iff_isUnit.mpr hC)
  let M : ℝ := ‖P‖ + 1
  have hM : 0 < M := by positivity
  have hPM : P ≤ M • (1 : Matrix n n 𝕜) := posDef_le_norm_add_one_smul hP
  let K : ℝ := ‖P⁻¹‖ + 1
  have hK : 0 < K := by positivity
  let m : ℝ := K⁻¹
  have hm : 0 < m := inv_pos.mpr hK
  have hmP : m • (1 : Matrix n n 𝕜) ≤ P := by
    have hinv := hP.inv.inv_le_inv (posDef_le_norm_add_one_smul hP.inv)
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
      C * TauCeti.geometricMean (A + δ • (1 : Matrix n n 𝕜)) (B + δ • 1) * Cᴴ =
        TauCeti.geometricMean (C * (A + δ • 1) * Cᴴ) (C * (B + δ • 1) * Cᴴ) := by
    intro δ hδ
    have hAδ := posDef_add_smul_one hA hδ
    have hBδ := posDef_add_smul_one hB hδ
    rw [← hAδ.weightedGeometricMean_half, hAδ.weightedGeometricMean_congruence hBδ hC,
      (hconj_pd hAδ).weightedGeometricMean_half]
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
      C * TauCeti.geometricMean (A + (ε / M) • (1 : Matrix n n 𝕜)) (B + (ε / M) • 1) * Cᴴ ≤
        TauCeti.geometricMean (C * A * Cᴴ + ε • (1 : Matrix n n 𝕜)) (C * B * Cᴴ + ε • 1) ∧
      TauCeti.geometricMean (C * A * Cᴴ + ε • (1 : Matrix n n 𝕜)) (C * B * Cᴴ + ε • 1) ≤
        C * TauCeti.geometricMean (A + (ε / m) • (1 : Matrix n n 𝕜)) (B + (ε / m) • 1) * Cᴴ := by
    intro ε hε
    have hεM : 0 < ε / M := div_pos hε hM
    have hεm : 0 < ε / m := div_pos hε hm
    refine ⟨?_, ?_⟩
    · rw [hcongr (ε / M) hεM]
      exact geometricMean_mono_posDef
        (hconj_pd (posDef_add_smul_one hA hεM)) (posDef_add_smul_one hCA_psd hε)
        (hconj_pd (posDef_add_smul_one hB hεM)) (posDef_add_smul_one hCB_psd hε)
        (hlow_cmp hε) (hlow_cmp hε)
    · rw [hcongr (ε / m) hεm]
      exact geometricMean_mono_posDef
        (posDef_add_smul_one hCA_psd hε) (hconj_pd (posDef_add_smul_one hA hεm))
        (posDef_add_smul_one hCB_psd hε) (hconj_pd (posDef_add_smul_one hB hεm))
        (hhigh_cmp hε) (hhigh_cmp hε)
  have hconj_cont : Continuous (fun X : Matrix n n 𝕜 ↦ C * X * Cᴴ) := by fun_prop
  have ht_low : Tendsto (fun ε : ℝ ↦
      C * TauCeti.geometricMean (A + (ε / M) • (1 : Matrix n n 𝕜)) (B + (ε / M) • 1) * Cᴴ)
      (𝓝[>] 0) (𝓝 (C * posSemidefGeometricMean A B * Cᴴ)) :=
    (hconj_cont.tendsto _).comp ((hA.tendsto_geometricMean_nhdsGT hB).comp (tendsto_div_nhdsGT hM))
  have ht_high : Tendsto (fun ε : ℝ ↦
      C * TauCeti.geometricMean (A + (ε / m) • (1 : Matrix n n 𝕜)) (B + (ε / m) • 1) * Cᴴ)
      (𝓝[>] 0) (𝓝 (C * posSemidefGeometricMean A B * Cᴴ)) :=
    (hconj_cont.tendsto _).comp ((hA.tendsto_geometricMean_nhdsGT hB).comp (tendsto_div_nhdsGT hm))
  have hmid := hCA_psd.tendsto_geometricMean_nhdsGT hCB_psd
  exact le_antisymm
    (le_of_tendsto_of_tendsto hmid ht_high
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using (hbounds ε hε).2))
    (le_of_tendsto_of_tendsto ht_low hmid
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using (hbounds ε hε).1))

/-- Unitary conjugation equivariance of `posSemidefGeometricMean`. -/
theorem PosSemidef.posSemidefGeometricMean_unitary_conj {A B U : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜) :
    posSemidefGeometricMean (U * A * Uᴴ) (U * B * Uᴴ) =
      U * posSemidefGeometricMean A B * Uᴴ :=
  hA.posSemidefGeometricMean_congr hB (Unitary.toUnits ⟨U, hU⟩).isUnit

/-- Operator arithmetic–geometric mean inequality: `A # B ≤ (1 / 2) • (A + B)`. -/
theorem PosSemidef.posSemidefGeometricMean_le_half_add {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    posSemidefGeometricMean A B ≤ (1 / 2 : ℝ) • (A + B) := by
  have hupper : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) • ((A + ε • (1 : Matrix n n 𝕜)) + (B + ε • 1)))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • (A + B))) := by
    have h0 : Continuous (fun ε : ℝ ↦
        (1 / 2 : ℝ) • ((A + ε • (1 : Matrix n n 𝕜)) + (B + ε • 1))) := by fun_prop
    simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine le_of_tendsto_of_tendsto (hA.tendsto_geometricMean_nhdsGT hB) hupper ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (posDef_add_smul_one hA hε).geometricMean_le_half_smul_add (posDef_add_smul_one hB hε)

/-- Weighted operator arithmetic–geometric mean inequality: for `s > 0`,
`A # B ≤ s⁻¹ • A + (s / 4) • B`. -/
theorem PosSemidef.posSemidefGeometricMean_le_weighted_add {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {s : ℝ} (hs : 0 < s) :
    posSemidefGeometricMean A B ≤ s⁻¹ • A + (s / 4) • B := by
  have hc : 0 ≤ 2 * s⁻¹ := by positivity
  have hd : 0 ≤ 2⁻¹ * s := by positivity
  have hscale : posSemidefGeometricMean ((2 * s⁻¹) • A) ((2⁻¹ * s) • B) =
      posSemidefGeometricMean A B := by
    rw [hA.posSemidefGeometricMean_smul hB hc hd,
      show (2 * s⁻¹) * (2⁻¹ * s) = 1 by field_simp [hs.ne'], Real.sqrt_one, one_smul]
  have hagm := (hA.smul hc).posSemidefGeometricMean_le_half_add (hB.smul hd)
  rw [hscale] at hagm
  refine hagm.trans_eq ?_
  rw [smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Block-diagonal distributivity of `posSemidefGeometricMean`:
`fromBlocks A₁ 0 0 A₂ # fromBlocks B₁ 0 0 B₂ = fromBlocks (A₁ # B₁) 0 0 (A₂ # B₂)`. -/
theorem PosSemidef.posSemidefGeometricMean_fromBlocks_zero {m : Type*} [Fintype m] [DecidableEq m]
    {A₁ B₁ : Matrix n n 𝕜} {A₂ B₂ : Matrix m m 𝕜}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef) :
    posSemidefGeometricMean (fromBlocks A₁ 0 0 A₂) (fromBlocks B₁ 0 0 B₂) =
      fromBlocks (posSemidefGeometricMean A₁ B₁) 0 0 (posSemidefGeometricMean A₂ B₂) := by
  have hA_psd : (fromBlocks A₁ 0 0 A₂).PosSemidef := posSemidef_fromBlocks_zero hA₁ hA₂
  have hB_psd : (fromBlocks B₁ 0 0 B₂).PosSemidef := posSemidef_fromBlocks_zero hB₁ hB₂
  have hblock_gm : ∀ ε : ℝ, 0 < ε →
      TauCeti.geometricMean
          (fromBlocks A₁ 0 0 A₂ + ε • (1 : Matrix (n ⊕ m) (n ⊕ m) 𝕜))
          (fromBlocks B₁ 0 0 B₂ + ε • 1) =
        fromBlocks
          (TauCeti.geometricMean (A₁ + ε • (1 : Matrix n n 𝕜)) (B₁ + ε • 1))
          0 0
          (TauCeti.geometricMean (A₂ + ε • (1 : Matrix m m 𝕜)) (B₂ + ε • 1)) := by
    intro ε hε
    let X₁ := A₁ + ε • (1 : Matrix n n 𝕜)
    let X₂ := A₂ + ε • (1 : Matrix m m 𝕜)
    let Y₁ := B₁ + ε • (1 : Matrix n n 𝕜)
    let Y₂ := B₂ + ε • (1 : Matrix m m 𝕜)
    have hX₁ : X₁.PosDef := posDef_add_smul_one hA₁ hε
    have hX₂ : X₂.PosDef := posDef_add_smul_one hA₂ hε
    have hY₁ : Y₁.PosDef := posDef_add_smul_one hB₁ hε
    have hY₂ : Y₂.PosDef := posDef_add_smul_one hB₂ hε
    have hX : (fromBlocks X₁ 0 0 X₂).PosDef := posDef_fromBlocks_zero hX₁ hX₂
    let G₁ := TauCeti.geometricMean X₁ Y₁
    let G₂ := TauCeti.geometricMean X₂ Y₂
    have hG_nonneg : 0 ≤ fromBlocks G₁ 0 0 G₂ :=
      (posSemidef_fromBlocks_zero
        (nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg X₁ Y₁))
        (nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg X₂ Y₂))).nonneg
    have hX_inv : Ring.inverse (fromBlocks X₁ 0 0 X₂) =
        fromBlocks (Ring.inverse X₁) 0 0 (Ring.inverse X₂) := by
      rw [← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.nonsing_inv_eq_ringInverse,
        ← Matrix.nonsing_inv_eq_ringInverse]
      apply Matrix.inv_eq_right_inv
      have h1 : X₁ * X₁⁻¹ = 1 :=
        Matrix.mul_nonsing_inv X₁ ((Matrix.isUnit_iff_isUnit_det X₁).mp hX₁.isUnit)
      have h2 : X₂ * X₂⁻¹ = 1 :=
        Matrix.mul_nonsing_inv X₂ ((Matrix.isUnit_iff_isUnit_det X₂).mp hX₂.isUnit)
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        h1, h2, fromBlocks_one]
    have hricc : fromBlocks G₁ 0 0 G₂ * Ring.inverse (fromBlocks X₁ 0 0 X₂) *
        fromBlocks G₁ 0 0 G₂ = fromBlocks Y₁ 0 0 Y₂ := by
      rw [hX_inv]
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      congr 1
      · exact TauCeti.geometricMean_mul_ringInverse_mul_geometricMean hX₁.isStrictlyPositive
          hY₁.posSemidef.nonneg
      · exact TauCeti.geometricMean_mul_ringInverse_mul_geometricMean hX₂.isStrictlyPositive
          hY₂.posSemidef.nonneg
    have hX_eq : fromBlocks A₁ 0 0 A₂ + ε • (1 : Matrix (n ⊕ m) (n ⊕ m) 𝕜) =
        fromBlocks X₁ 0 0 X₂ := by
      rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
      simp [X₁, X₂]
    have hY_eq : fromBlocks B₁ 0 0 B₂ + ε • (1 : Matrix (n ⊕ m) (n ⊕ m) 𝕜) =
        fromBlocks Y₁ 0 0 Y₂ := by
      rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
      simp [Y₁, Y₂]
    rw [hX_eq, hY_eq]
    exact (TauCeti.eq_geometricMean_of_mul_ringInverse_mul hricc
      hX.isStrictlyPositive hG_nonneg).symm
  have h_lhs := hA_psd.tendsto_geometricMean_nhdsGT hB_psd
  have h_rhs : Tendsto (fun ε : ℝ ↦ fromBlocks
      (TauCeti.geometricMean (A₁ + ε • (1 : Matrix n n 𝕜)) (B₁ + ε • 1))
      0 0
      (TauCeti.geometricMean (A₂ + ε • (1 : Matrix m m 𝕜)) (B₂ + ε • 1)))
      (𝓝[>] 0)
      (𝓝 (fromBlocks (posSemidefGeometricMean A₁ B₁) 0 0 (posSemidefGeometricMean A₂ B₂))) := by
    have hcont : Continuous (fun p : Matrix n n 𝕜 × Matrix m m 𝕜 ↦
        fromBlocks p.1 0 0 p.2) :=
      continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd
    have hprod :=
      (hA₁.tendsto_geometricMean_nhdsGT hB₁).prodMk (hA₂.tendsto_geometricMean_nhdsGT hB₂)
    rw [← nhds_prod_eq] at hprod
    exact (hcont.tendsto _).comp hprod
  exact tendsto_nhds_unique h_lhs (h_rhs.congr'
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using (hblock_gm ε hε).symm))

end Properties

/-! ### Ando–Pusz–Woronowicz Maximality and Block Characterization -/

section APWMaximality

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Ando–Pusz–Woronowicz block positivity**: for positive semidefinite `A` and `B`, the
partitioned `2 × 2` block matrix `[[A, A # B], [A # B, B]]` is positive semidefinite. -/
theorem PosSemidef.fromBlocks_posSemidefGeometricMean {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A (posSemidefGeometricMean A B)
      (posSemidefGeometricMean A B) B).PosSemidef := by
  have hblock_eps : ∀ ε : ℝ, 0 < ε →
      (Matrix.fromBlocks (A + ε • (1 : Matrix n n 𝕜))
        (TauCeti.geometricMean (A + ε • 1) (B + ε • 1))
        (TauCeti.geometricMean (A + ε • 1) (B + ε • 1)) (B + ε • 1)).PosSemidef := by
    intro ε hε
    let Aε := A + ε • (1 : Matrix n n 𝕜)
    let Bε := B + ε • (1 : Matrix n n 𝕜)
    let Mε := TauCeti.geometricMean Aε Bε
    have hAε : Aε.PosDef := posDef_add_smul_one hA hε
    have hBε : Bε.PosDef := posDef_add_smul_one hB hε
    have hMε_herm : Mε.IsHermitian := isHermitian_geometricMean
    have hricc : Mε * Aε⁻¹ * Mε = Bε := by
      rw [Matrix.nonsing_inv_eq_ringInverse]
      exact TauCeti.geometricMean_mul_ringInverse_mul_geometricMean hAε.isStrictlyPositive
        hBε.posSemidef.nonneg
    let _ : Invertible Aε := hAε.isUnit.invertible
    have hschur : (Bε - Mεᴴ * Aε⁻¹ * Mε).PosSemidef := by
      rw [hMε_herm.eq, hricc, sub_self]
      exact PosSemidef.zero
    simpa only [hMε_herm.eq] using (hAε.fromBlocks₁₁ Mε Bε).mpr hschur
  have htend : Tendsto (fun ε : ℝ ↦ Matrix.fromBlocks (A + ε • (1 : Matrix n n 𝕜))
      (TauCeti.geometricMean (A + ε • 1) (B + ε • 1))
      (TauCeti.geometricMean (A + ε • 1) (B + ε • 1)) (B + ε • 1))
      (𝓝[>] 0)
      (𝓝 (Matrix.fromBlocks A (posSemidefGeometricMean A B)
        (posSemidefGeometricMean A B) B)) := by
    have hcont : Continuous (fun p : (Matrix n n 𝕜 × Matrix n n 𝕜) × Matrix n n 𝕜 ↦
        Matrix.fromBlocks p.1.1 p.1.2 p.1.2 p.2) :=
      (continuous_fst.comp continuous_fst).matrix_fromBlocks
        (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd
    have hprod :=
      ((tendsto_add_smul_one_nhdsGT A).prodMk (hA.tendsto_geometricMean_nhdsGT hB)).prodMk
        (tendsto_add_smul_one_nhdsGT B)
    rw [← nhds_prod_eq, ← nhds_prod_eq] at hprod
    exact (hcont.tendsto _).comp hprod
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto htend
    (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using hblock_eps ε hε)

/-- **Ando–Pusz–Woronowicz extremal maximality**: any Hermitian matrix `H` making the block
matrix `[[A, H], [H, B]]` positive semidefinite satisfies `H ≤ A # B`. -/
theorem PosSemidef.le_posSemidefGeometricMean_of_fromBlocks {A B H : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hH : H.IsHermitian)
    (hblock : (Matrix.fromBlocks A H H B).PosSemidef) :
    H ≤ posSemidefGeometricMean A B := by
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      H ≤ TauCeti.geometricMean (A + ε • (1 : Matrix n n 𝕜)) (B + ε • 1) := by
    intro ε hε
    let Aε := A + ε • (1 : Matrix n n 𝕜)
    let Bε := B + ε • (1 : Matrix n n 𝕜)
    have hAε : Aε.PosDef := posDef_add_smul_one hA hε
    have hpad : (Matrix.fromBlocks (ε • (1 : Matrix n n 𝕜)) 0 0
        (ε • (1 : Matrix n n 𝕜))).PosSemidef :=
      posSemidef_fromBlocks_zero (PosSemidef.one.smul hε.le) (PosSemidef.one.smul hε.le)
    have hblock_eps : (Matrix.fromBlocks Aε H H Bε).PosSemidef := by
      have hadd : Matrix.fromBlocks Aε H H Bε =
          Matrix.fromBlocks A H H B +
            Matrix.fromBlocks (ε • (1 : Matrix n n 𝕜)) 0 0 (ε • (1 : Matrix n n 𝕜)) := by
        rw [fromBlocks_add]; simp [Aε, Bε]
      rw [hadd]
      exact hblock.add hpad
    let _ : Invertible Aε := hAε.isUnit.invertible
    have hschur : H * Aε⁻¹ * H ≤ Bε := by
      have h1 := (hAε.fromBlocks₁₁ H Bε).mp (by simpa only [hH.eq] using hblock_eps)
      simpa only [hH.eq, Matrix.le_iff] using h1
    let S : Matrix n n 𝕜 := CFC.conjSqrt (Ring.inverse Aε) H
    have hS_herm : S.IsHermitian := by
      have hsq_herm : (CFC.sqrt (Ring.inverse Aε)).IsHermitian :=
        (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
      simpa only [S, CFC.conjSqrt_apply, hsq_herm.eq] using
        isHermitian_conjTranspose_mul_mul (CFC.sqrt (Ring.inverse Aε)) hH
    have hS_sq : S * S ≤ CFC.conjSqrt (Ring.inverse Aε) Bε := by
      have hmul : S * S = CFC.conjSqrt (Ring.inverse Aε) (H * Ring.inverse Aε * H) := by
        calc S * S = CFC.conjSqrt (Ring.inverse Aε) H * 1 * CFC.conjSqrt (Ring.inverse Aε) H := by
              rw [Matrix.mul_one]
          _ = CFC.conjSqrt (Ring.inverse Aε)
                (H * CFC.conjSqrt (Ring.inverse Aε) 1 * H) :=
              TauCeti.conjSqrt_mul_mul_conjSqrt _ _ _ _
          _ = CFC.conjSqrt (Ring.inverse Aε) (H * Ring.inverse Aε * H) := by
              rw [CFC.conjSqrt_one _ hAε.isStrictlyPositive.ringInverse.nonneg]
      rw [hmul, ← Matrix.nonsing_inv_eq_ringInverse]
      exact CFC.conjSqrt_le_conjSqrt hschur
    have hS_le_abs : S ≤ CFC.abs S := by
      rw [← sub_nonneg, CFC.abs_sub_self S hS_herm.isSelfAdjoint]
      exact nsmul_nonneg (CFC.negPart_nonneg S) 2
    have hS_sq_psd : (S * S).PosSemidef := by
      simpa only [hS_herm.eq] using posSemidef_conjTranspose_mul_self S
    have habs_eq_sqrt : CFC.abs S = CFC.sqrt (S * S) := by
      refine ((CFC.sqrt_eq_iff (S * S) (CFC.abs S) hS_sq_psd.nonneg (CFC.abs_nonneg S)).mpr ?_).symm
      rw [CFC.abs_mul_abs, star_eq_conjTranspose, hS_herm.eq]
    have hsqrt_mono : CFC.sqrt (S * S) ≤ CFC.sqrt (CFC.conjSqrt (Ring.inverse Aε) Bε) := by
      rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow]
      exact hS_sq_psd.rpow_le_rpow_of_mem_Icc_zero_one ⟨by norm_num, by norm_num⟩ hS_sq
    have hconj_back :=
      CFC.conjSqrt_le_conjSqrt (c := Aε) (hS_le_abs.trans (habs_eq_sqrt ▸ hsqrt_mono))
    rwa [CFC.conjSqrt_conjSqrt_ringInverse Aε H hAε.isStrictlyPositive,
      ← TauCeti.geometricMean_def] at hconj_back
  refine ge_of_tendsto (hA.tendsto_geometricMean_nhdsGT hB) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact hle_eps ε hε

/-- **Ando–Pusz–Woronowicz variational characterization**: `posSemidefGeometricMean A B` is the
Loewner greatest Hermitian matrix `H` such that `[[A, H], [H, B]]` is positive semidefinite. -/
theorem PosSemidef.isGreatest_posSemidefGeometricMean {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsGreatest {H : Matrix n n 𝕜 | H.IsHermitian ∧ (Matrix.fromBlocks A H H B).PosSemidef}
      (posSemidefGeometricMean A B) :=
  ⟨⟨isHermitian_posSemidefGeometricMean A B, hA.fromBlocks_posSemidefGeometricMean hB⟩,
    fun _ ⟨hH, hblock⟩ ↦ hA.le_posSemidefGeometricMean_of_fromBlocks hB hH hblock⟩

end APWMaximality

/-! ### Polar Factorization of the Positive Semidefinite Geometric Mean -/

section PolarFactorization

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Polar factorization of the positive semidefinite geometric mean**: for positive semidefinite
`A` and `B`, there exists a unitary matrix `W ∈ unitaryGroup n 𝕜` such that
`posSemidefGeometricMean A B = CFC.sqrt A * W * CFC.sqrt B`. -/
theorem PosSemidef.exists_unitary_posSemidefGeometricMean_eq {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ W ∈ unitaryGroup n 𝕜, posSemidefGeometricMean A B = CFC.sqrt A * W * CFC.sqrt B := by
  let ε : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹
  let Aseq : ℕ → Matrix n n 𝕜 := fun k ↦ A + ε k • (1 : Matrix n n 𝕜)
  let Bseq : ℕ → Matrix n n 𝕜 := fun k ↦ B + ε k • (1 : Matrix n n 𝕜)
  let Mseq : ℕ → Matrix n n 𝕜 := fun k ↦ TauCeti.geometricMean (Aseq k) (Bseq k)
  let Wseq : ℕ → Matrix n n 𝕜 := fun k ↦
    (CFC.sqrt (Aseq k))⁻¹ * Mseq k * (CFC.sqrt (Bseq k))⁻¹
  have hA_pd : ∀ k, (Aseq k).PosDef := fun k ↦ posDef_add_smul_one hA (by positivity)
  have hB_pd : ∀ k, (Bseq k).PosDef := fun k ↦ posDef_add_smul_one hB (by positivity)
  have hsqrtA_unit : ∀ k, IsUnit (CFC.sqrt (Aseq k)) :=
    fun k ↦ (hA_pd k).isStrictlyPositive.isUnit_cfcSqrt (Aseq k)
  have hsqrtB_unit : ∀ k, IsUnit (CFC.sqrt (Bseq k)) :=
    fun k ↦ (hB_pd k).isStrictlyPositive.isUnit_cfcSqrt (Bseq k)
  have hW_mem : ∀ k, Wseq k ∈ unitaryGroup n 𝕜 := fun k ↦ by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hM_herm : (Mseq k).IsHermitian := isHermitian_geometricMean
    have hSA_herm : ((CFC.sqrt (Aseq k))⁻¹).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aseq k))).isHermitian.inv
    have hSB_herm : ((CFC.sqrt (Bseq k))⁻¹).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bseq k))).isHermitian.inv
    have hW_adj : (Wseq k)ᴴ = (CFC.sqrt (Bseq k))⁻¹ * Mseq k * (CFC.sqrt (Aseq k))⁻¹ := by
      simp only [Wseq, conjTranspose_mul, hM_herm.eq, hSA_herm.eq, hSB_herm.eq, Matrix.mul_assoc]
    let _ : Invertible (CFC.sqrt (Aseq k)) := (hsqrtA_unit k).invertible
    let _ : Invertible (CFC.sqrt (Bseq k)) := (hsqrtB_unit k).invertible
    have hAA_inv : (CFC.sqrt (Aseq k))⁻¹ * (CFC.sqrt (Aseq k))⁻¹ = (Aseq k)⁻¹ := by
      symm
      apply Matrix.inv_eq_right_inv
      calc Aseq k * ((CFC.sqrt (Aseq k))⁻¹ * (CFC.sqrt (Aseq k))⁻¹)
          = CFC.sqrt (Aseq k) * (CFC.sqrt (Aseq k) * (CFC.sqrt (Aseq k))⁻¹) *
              (CFC.sqrt (Aseq k))⁻¹ := by
            nth_rw 1 [← CFC.sqrt_mul_sqrt_self (Aseq k) (hA_pd k).posSemidef.nonneg]
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]
    have hricc : Mseq k * (Aseq k)⁻¹ * Mseq k = Bseq k := by
      rw [Matrix.nonsing_inv_eq_ringInverse]
      exact TauCeti.geometricMean_mul_ringInverse_mul_geometricMean
        (hA_pd k).isStrictlyPositive (hB_pd k).posSemidef.nonneg
    calc (Wseq k)ᴴ * Wseq k
        = ((CFC.sqrt (Bseq k))⁻¹ * Mseq k * (CFC.sqrt (Aseq k))⁻¹) *
            ((CFC.sqrt (Aseq k))⁻¹ * Mseq k * (CFC.sqrt (Bseq k))⁻¹) := by rw [hW_adj]
      _ = (CFC.sqrt (Bseq k))⁻¹ *
            (Mseq k * ((CFC.sqrt (Aseq k))⁻¹ * (CFC.sqrt (Aseq k))⁻¹) * Mseq k) *
            (CFC.sqrt (Bseq k))⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt (Bseq k))⁻¹ * Bseq k * (CFC.sqrt (Bseq k))⁻¹ := by rw [hAA_inv, hricc]
      _ = (CFC.sqrt (Bseq k))⁻¹ * (CFC.sqrt (Bseq k) * CFC.sqrt (Bseq k)) *
            (CFC.sqrt (Bseq k))⁻¹ := by
          rw [CFC.sqrt_mul_sqrt_self (Bseq k) (hB_pd k).posSemidef.nonneg]
      _ = ((CFC.sqrt (Bseq k))⁻¹ * CFC.sqrt (Bseq k)) *
            (CFC.sqrt (Bseq k) * (CFC.sqrt (Bseq k))⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hM_fac : ∀ k, Mseq k = CFC.sqrt (Aseq k) * Wseq k * CFC.sqrt (Bseq k) := fun k ↦ by
    let _ : Invertible (CFC.sqrt (Aseq k)) := (hsqrtA_unit k).invertible
    let _ : Invertible (CFC.sqrt (Bseq k)) := (hsqrtB_unit k).invertible
    symm
    calc CFC.sqrt (Aseq k) * Wseq k * CFC.sqrt (Bseq k)
        = (CFC.sqrt (Aseq k) * (CFC.sqrt (Aseq k))⁻¹) * Mseq k *
            ((CFC.sqrt (Bseq k))⁻¹ * CFC.sqrt (Bseq k)) := by
          simp only [Wseq, Matrix.mul_assoc]
      _ = Mseq k := by
          rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible,
            Matrix.one_mul, Matrix.mul_one]
  obtain ⟨W, hW_unit, φ, hφ_mono, hW_tend⟩ :=
    (TauCeti.Matrix.isCompact_unitaryGroup (n := n) (𝕜 := 𝕜)).tendsto_subseq hW_mem
  have hA_sub : Tendsto (Aseq ∘ φ) atTop (𝓝 A) :=
    (tendsto_add_smul_one_nhdsGT A).comp
      (tendsto_inv_nat_add_one_nhdsGT.comp hφ_mono.tendsto_atTop)
  have hB_sub : Tendsto (Bseq ∘ φ) atTop (𝓝 B) :=
    (tendsto_add_smul_one_nhdsGT B).comp
      (tendsto_inv_nat_add_one_nhdsGT.comp hφ_mono.tendsto_atTop)
  have hsqrtA_sub : Tendsto (fun k ↦ CFC.sqrt (Aseq (φ k))) atTop (𝓝 (CFC.sqrt A)) :=
    tendsto_cfc_sqrt hA_sub (Eventually.of_forall fun k ↦ (hA_pd (φ k)).posSemidef) hA
  have hsqrtB_sub : Tendsto (fun k ↦ CFC.sqrt (Bseq (φ k))) atTop (𝓝 (CFC.sqrt B)) :=
    tendsto_cfc_sqrt hB_sub (Eventually.of_forall fun k ↦ (hB_pd (φ k)).posSemidef) hB
  have hM_sub : Tendsto (Mseq ∘ φ) atTop (𝓝 (posSemidefGeometricMean A B)) :=
    (hA.tendsto_geometricMean_nhdsGT hB).comp
      (tendsto_inv_nat_add_one_nhdsGT.comp hφ_mono.tendsto_atTop)
  have hprod_sub : Tendsto (fun k ↦ CFC.sqrt (Aseq (φ k)) * Wseq (φ k) * CFC.sqrt (Bseq (φ k)))
      atTop (𝓝 (CFC.sqrt A * W * CFC.sqrt B)) :=
    (hsqrtA_sub.mul hW_tend).mul hsqrtB_sub
  refine ⟨W, hW_unit, tendsto_nhds_unique hM_sub (hprod_sub.congr fun k ↦ (hM_fac (φ k)).symm)⟩

/-- Uniqueness formula for the unitary polar factor of `posSemidefGeometricMean A B` when `A`
and `B` are positive definite: `W = (CFC.sqrt A)⁻¹ * (A # B) * (CFC.sqrt B)⁻¹`. -/
theorem PosDef.unique_unitary_posSemidefGeometricMean_eq {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) {W : Matrix n n 𝕜}
    (hW : posSemidefGeometricMean A B = CFC.sqrt A * W * CFC.sqrt B) :
    W = (CFC.sqrt A)⁻¹ * posSemidefGeometricMean A B * (CFC.sqrt B)⁻¹ := by
  let _ : Invertible (CFC.sqrt A) := (hA.isStrictlyPositive.isUnit_cfcSqrt A).invertible
  let _ : Invertible (CFC.sqrt B) := (hB.isStrictlyPositive.isUnit_cfcSqrt B).invertible
  rw [hW]
  calc W = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * W * (CFC.sqrt B * (CFC.sqrt B)⁻¹) := by
        rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible,
          Matrix.one_mul, Matrix.mul_one]
    _ = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * W * CFC.sqrt B) * (CFC.sqrt B)⁻¹ := by
        simp only [Matrix.mul_assoc]

/-- Existence and uniqueness of the unitary matrix `W ∈ unitaryGroup n 𝕜` satisfying
`posSemidefGeometricMean A B = CFC.sqrt A * W * CFC.sqrt B` for positive definite `A` and `B`. -/
theorem PosDef.existsUnique_unitary_posSemidefGeometricMean_eq {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    ∃! W : Matrix n n 𝕜, W ∈ unitaryGroup n 𝕜 ∧
      posSemidefGeometricMean A B = CFC.sqrt A * W * CFC.sqrt B := by
  obtain ⟨W, hW_mem, hW_eq⟩ := hA.posSemidef.exists_unitary_posSemidefGeometricMean_eq hB.posSemidef
  refine ⟨W, ⟨hW_mem, hW_eq⟩, fun W' ⟨_, hW'_eq⟩ ↦ ?_⟩
  rw [hA.unique_unitary_posSemidefGeometricMean_eq hB hW'_eq,
    (hA.unique_unitary_posSemidefGeometricMean_eq hB hW_eq).symm]

end PolarFactorization

/-! ### Diagonal Evaluation and Singular `Fin 2` Witnesses -/

section DiagonalAndWitnesses

/-- Entrywise evaluation of `posSemidefGeometricMean` on nonnegative real diagonal matrices. -/
theorem posSemidefGeometricMean_diagonal_ofReal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {a b : n → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    posSemidefGeometricMean (diagonal (fun i ↦ (a i : 𝕜))) (diagonal (fun i ↦ (b i : 𝕜))) =
      diagonal (fun i ↦ (Real.sqrt (a i * b i) : 𝕜)) := by
  have hA : (diagonal (fun i ↦ (a i : 𝕜))).PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using ha i, by simp⟩
  have hB : (diagonal (fun i ↦ (b i : 𝕜))).PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hb i, by simp⟩
  have hdiag_gm : ∀ ε : ℝ, 0 < ε →
      TauCeti.geometricMean (diagonal (fun i ↦ (a i : 𝕜)) + ε • (1 : Matrix n n 𝕜))
          (diagonal (fun i ↦ (b i : 𝕜)) + ε • 1) =
        diagonal (fun i ↦ (Real.sqrt ((a i + ε) * (b i + ε)) : 𝕜)) := by
    intro ε hε
    let X : Matrix n n 𝕜 := diagonal (fun i ↦ ((a i + ε : ℝ) : 𝕜))
    let Y : Matrix n n 𝕜 := diagonal (fun i ↦ ((b i + ε : ℝ) : 𝕜))
    let G : Matrix n n 𝕜 := diagonal (fun i ↦ ((Real.sqrt ((a i + ε) * (b i + ε)) : ℝ) : 𝕜))
    have hX_eq : diagonal (fun i ↦ (a i : 𝕜)) + ε • (1 : Matrix n n 𝕜) = X := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]
      congr 1; ext i; simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    have hY_eq : diagonal (fun i ↦ (b i : 𝕜)) + ε • (1 : Matrix n n 𝕜) = Y := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]
      congr 1; ext i; simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    have hX_pd : X.PosDef := PosDef.diagonal fun i ↦
      RCLike.pos_iff.mpr ⟨by simpa using add_pos_of_nonneg_of_pos (ha i) hε, by simp⟩
    have hG_nonneg : 0 ≤ G :=
      (PosSemidef.diagonal fun i ↦
        RCLike.nonneg_iff.mpr ⟨by simp, by simp⟩).nonneg
    have hX_inv : Ring.inverse X = diagonal (fun i ↦ (((a i + ε)⁻¹ : ℝ) : 𝕜)) := by
      rw [← Matrix.nonsing_inv_eq_ringInverse]
      apply Matrix.inv_eq_right_inv
      rw [diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos : a i + ε ≠ 0 := (add_pos_of_nonneg_of_pos (ha i) hε).ne'
        simp only [diagonal_apply_eq, ← RCLike.ofReal_mul, mul_inv_cancel₀ hpos,
          RCLike.ofReal_one, Matrix.one_apply_eq]
      · simp [hij]
    have hricc : G * Ring.inverse X * G = Y := by
      rw [hX_inv, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i
      rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
      congr 1
      have haε : 0 < a i + ε := add_pos_of_nonneg_of_pos (ha i) hε
      have hbε : 0 < b i + ε := add_pos_of_nonneg_of_pos (hb i) hε
      calc Real.sqrt ((a i + ε) * (b i + ε)) * (a i + ε)⁻¹ *
            Real.sqrt ((a i + ε) * (b i + ε))
          = (Real.sqrt ((a i + ε) * (b i + ε)) * Real.sqrt ((a i + ε) * (b i + ε))) *
              (a i + ε)⁻¹ := by ring
        _ = ((a i + ε) * (b i + ε)) * (a i + ε)⁻¹ := by
            rw [Real.mul_self_sqrt (mul_pos haε hbε).le]
        _ = b i + ε := by field_simp [haε.ne']
    rw [hX_eq, hY_eq]
    exact (TauCeti.eq_geometricMean_of_mul_ringInverse_mul hricc
      hX_pd.isStrictlyPositive hG_nonneg).symm
  have htend_rhs : Tendsto (fun ε : ℝ ↦ diagonal (fun i ↦ (Real.sqrt ((a i + ε) * (b i + ε)) : 𝕜)))
      (𝓝[>] 0) (𝓝 (diagonal (fun i ↦ (Real.sqrt (a i * b i) : 𝕜)))) := by
    have hcont : Continuous (fun ε : ℝ ↦
        diagonal (fun i : n ↦ (Real.sqrt ((a i + ε) * (b i + ε)) : 𝕜))) :=
      Continuous.matrix_diagonal (continuous_pi fun i ↦ RCLike.continuous_ofReal.comp (by fun_prop))
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact tendsto_nhds_unique (hA.tendsto_geometricMean_nhdsGT hB)
    (htend_rhs.congr' (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
      (hdiag_gm ε hε).symm))

/-- Concrete singular `Fin 2` witnesses for `Matrix.posSemidefGeometricMean`:
`diag(4, 0) # diag(0, 9) = 0`, `diag(4, 1) # diag(1, 9) = diag(2, 3)`, and
`diag(4, 0) # diag(9, 1) = diag(6, 0)`. -/
theorem exists_posSemidefGeometricMean_singular_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![4, 0]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![0, 9]
    let P : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![4, 1]
    let Q : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 9]
    let R : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![9, 1]
    A.PosSemidef ∧ B.PosSemidef ∧ ¬A.PosDef ∧ ¬B.PosDef ∧
      P.PosDef ∧ Q.PosDef ∧ R.PosDef ∧
      posSemidefGeometricMean A B = 0 ∧
      posSemidefGeometricMean P Q = diagonal ![2, 3] ∧
      posSemidefGeometricMean A R = diagonal ![6, 0] := by
  intro A B P Q R
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnotA : ¬A.PosDef := fun h ↦ by
    have h1 := h.diag_pos (i := (1 : Fin 2))
    simp [A] at h1
  have hnotB : ¬B.PosDef := fun h ↦ by
    have h0 := h.diag_pos (i := (0 : Fin 2))
    simp [B] at h0
  have hP : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ : Q.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hR : R.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAB : posSemidefGeometricMean A B = 0 := by
    have hA' : A = diagonal (fun i : Fin 2 ↦ (![(4 : ℝ), 0] i : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, RCLike.ofReal_ofNat]
    have hB' : B = diagonal (fun i : Fin 2 ↦ (![(0 : ℝ), 9] i : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, RCLike.ofReal_ofNat]
    rw [hA', hB', posSemidefGeometricMean_diagonal_ofReal
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h4 : (Real.sqrt 4 : 𝕜) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), RCLike.ofReal_ofNat]
  have h9 : (Real.sqrt 9 : 𝕜) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), RCLike.ofReal_ofNat]
  have hPQ : posSemidefGeometricMean P Q = diagonal ![2, 3] := by
    have hP' : P = diagonal (fun i : Fin 2 ↦ (![(4 : ℝ), 1] i : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, RCLike.ofReal_ofNat]
    have hQ' : Q = diagonal (fun i : Fin 2 ↦ (![(1 : ℝ), 9] i : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, RCLike.ofReal_ofNat]
    rw [hP', hQ', posSemidefGeometricMean_diagonal_ofReal
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h4, h9]
  have hAR : posSemidefGeometricMean A R = diagonal ![6, 0] := by
    have hA' : A = diagonal (fun i : Fin 2 ↦ (![(4 : ℝ), 0] i : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, RCLike.ofReal_ofNat]
    have hR' : R = diagonal (fun i : Fin 2 ↦ (![(9 : ℝ), 1] i : 𝕜)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, RCLike.ofReal_ofNat]
    have hmul : (2 : 𝕜) * 3 = 6 := by norm_num
    rw [hA', hR', posSemidefGeometricMean_diagonal_ofReal
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h4, h9, hmul]
  exact ⟨hA, hB, hnotA, hnotB, hP, hQ, hR, hAB, hPQ, hAR⟩

end DiagonalAndWitnesses

end Matrix
