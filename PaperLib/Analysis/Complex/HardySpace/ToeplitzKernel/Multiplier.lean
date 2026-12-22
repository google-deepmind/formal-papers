/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Multipliers Between Toeplitz Kernels and Crofoot's Theorem on $H^2(\mathbb{T})$

This module characterizes analytic/outer-Smirnov multipliers mapping one Toeplitz kernel onto
another (Câmara–Partington) and deduces Crofoot's theorem for model spaces on
`TauCeti.HardySpace` ($H^2(\mathbb{T})$ on `UnitAddCircle`),

## Main declarations

- **Carleson multipliers and outer Smirnov ratios**:
  `Hardy.IsCarlesonMultiplierFor`, `Hardy.isCarlesonMultiplierFor_def`,
  `Hardy.isCarlesonMultiplierFor_iff`, `Hardy.IsCarlesonMultiplierFor.mono`,
  `Hardy.isCarlesonMultiplierFor_of_memLp_top`, `Hardy.isCarlesonMultiplierFor_coeFn_Linf`,
  `Hardy.IsOuterSmirnovRatio`, `Hardy.isOuterSmirnovRatio_def`,
  `Hardy.isOuterSmirnovRatio_iff`, `Hardy.IsOuterSmirnovRatio.aestronglyMeasurable`,
  `Hardy.IsOuterSmirnovRatio.ae_ne_zero`, `Hardy.IsOuterSmirnovRatio.inv`,
  `Hardy.isOuterSmirnovRatio_div`, `Hardy.isOuterSmirnovRatio_const`,
  `Hardy.isOuterSmirnovRatio_of_isUnit_hardyMultiplierAlgebra`.
- **Câmara–Partington multiplier theorem and Crofoot's theorem**:
  `Hardy.mul_ker_toeplitz_eq_iff`,
  `Hardy.mul_ker_toeplitz_eq_iff_of_isOuterSmirnovRatio`,
  `Hardy.modelSpace_smul_circle`, `Hardy.crofoot_modelSpace`.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

open TauCeti

namespace Hardy

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * star z = 1 := by
  rw [RCLike.star_def, Complex.mul_conj', hz]
  norm_num

private lemma star_mul_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    star z * z = 1 := by
  rw [mul_comm]
  exact mul_star_eq_one_of_norm_eq_one hz

private lemma star_fourier_neg_one (t : UnitAddCircle) :
    star (AddCircle.fourier (T := 1) (-1) t) = AddCircle.fourier (T := 1) 1 t := by
  rw [RCLike.star_def, AddCircle.fourier_neg, Complex.conj_conj]

private lemma ae_norm_le_norm_Linf (a : LinfT) : ∀ᵐ t ∂μT, ‖a t‖ ≤ ‖a‖ := by
  have ha : eLpNormEssSup (a : UnitAddCircle → ℂ) μT = eLpNorm (a : UnitAddCircle → ℂ) ∞ μT :=
    (eLpNorm_exponent_top (f := (a : UnitAddCircle → ℂ)) (μ := μT)
      (Lp.aestronglyMeasurable a)).symm
  have htop : eLpNormEssSup (a : UnitAddCircle → ℂ) μT ≠ ∞ := by
    rw [ha]; exact Lp.eLpNorm_ne_top a
  filter_upwards [ae_le_eLpNormEssSup (f := (a : UnitAddCircle → ℂ)) (μ := μT)] with t ht
  rw [Lp.norm_def, ← ha, ← toReal_eNorm]
  exact ENNReal.toReal_mono htop ht

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
      smul_eq_mul, mul_one]

/-! ### Carleson multipliers and outer Smirnov ratios -/

section CarlesonAndSmirnov

/-- A function $k \colon \mathbb{T} \to \mathbb{C}$ is a *Carleson multiplier* for a subspace
$X \subseteq H^2(\mathbb{T})$ if $k$ is measurable, $k f \in L^2(\mathbb{T})$ for every $f \in X$,
and there exists $C \ge 0$ such that $\int_{\mathbb{T}} \|k(t) f(t)\|^2\,dm(t) \le C \|f\|^2$
for all $f \in X$. -/
def IsCarlesonMultiplierFor (k : UnitAddCircle → ℂ) (X : Submodule ℂ HardySpace) : Prop :=
  AEStronglyMeasurable k (AddCircle.haarAddCircle (T := 1)) ∧
    (∀ f ∈ X,
      MemLp (fun t : UnitAddCircle ↦
        k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
        2 (AddCircle.haarAddCircle (T := 1))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ X,
      ∫ t : UnitAddCircle,
          ‖k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2
        ∂AddCircle.haarAddCircle ≤ C * ‖f‖ ^ 2

/-- Explicit propositional formula for `Hardy.IsCarlesonMultiplierFor`. -/
theorem isCarlesonMultiplierFor_def (k : UnitAddCircle → ℂ) (X : Submodule ℂ HardySpace) :
    IsCarlesonMultiplierFor k X =
      (AEStronglyMeasurable k (AddCircle.haarAddCircle (T := 1)) ∧
        (∀ f ∈ X,
          MemLp (fun t : UnitAddCircle ↦
            k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
            2 (AddCircle.haarAddCircle (T := 1))) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ X,
          ∫ t : UnitAddCircle,
              ‖k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2
            ∂AddCircle.haarAddCircle ≤ C * ‖f‖ ^ 2) :=
  (rfl)

/-- Definitional characterization of `Hardy.IsCarlesonMultiplierFor`. -/
@[simp, grind =]
theorem isCarlesonMultiplierFor_iff {k : UnitAddCircle → ℂ} {X : Submodule ℂ HardySpace} :
    IsCarlesonMultiplierFor k X ↔
      AEStronglyMeasurable k (AddCircle.haarAddCircle (T := 1)) ∧
        (∀ f ∈ X,
          MemLp (fun t : UnitAddCircle ↦
            k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
            2 (AddCircle.haarAddCircle (T := 1))) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ X,
          ∫ t : UnitAddCircle,
              ‖k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2
            ∂AddCircle.haarAddCircle ≤ C * ‖f‖ ^ 2 :=
  Iff.rfl

/-- Carleson multipliers restrict to smaller subspaces. -/
theorem IsCarlesonMultiplierFor.mono {k : UnitAddCircle → ℂ}
    {X Y : Submodule ℂ HardySpace} (hk : IsCarlesonMultiplierFor k X) (hYX : Y ≤ X) :
    IsCarlesonMultiplierFor k Y := by
  rcases hk with ⟨hmeas, hmem, C, hC, hbd⟩
  exact ⟨hmeas, fun f hf ↦ hmem f (hYX hf), C, hC, fun f hf ↦ hbd f (hYX hf)⟩

/-- Every essentially bounded measurable function is a Carleson multiplier for every subspace of
`TauCeti.HardySpace`. -/
theorem isCarlesonMultiplierFor_of_memLp_top {k : UnitAddCircle → ℂ}
    (hk : MemLp k ∞ (AddCircle.haarAddCircle (T := 1))) (X : Submodule ℂ HardySpace) :
    IsCarlesonMultiplierFor k X := by
  let kInf : LinfT := hk.toLp k
  refine ⟨hk.aestronglyMeasurable, fun f _ ↦ ?_, ‖kInf‖ ^ 2, sq_nonneg _, fun f _ ↦ ?_⟩
  · refine (Lp.memLp (kInf • (f : L2T))).ae_eq ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) kInf (f : L2T), hk.coeFn_toLp] with t h1 h2
    rw [h1, Pi.smul_apply', h2, smul_eq_mul]
  · have hae : (fun t : UnitAddCircle ↦ ‖k t * (f : L2T) t‖ ^ 2) =ᵐ[μT]
        fun t : UnitAddCircle ↦ ‖(kInf • (f : L2T) : L2T) t‖ ^ 2 := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) kInf (f : L2T), hk.coeFn_toLp] with t h1 h2
      rw [h1, Pi.smul_apply', h2, smul_eq_mul]
    rw [integral_congr_ae hae, Lp.integral_norm_sq_eq_norm_sq]
    have hnorm : ‖(kInf • (f : L2T) : L2T)‖ ≤ ‖kInf‖ * ‖f‖ := by
      rw [← Submodule.norm_coe f]
      exact Lp.norm_smul_le kInf (f : L2T)
    calc ‖(kInf • (f : L2T) : L2T)‖ ^ 2
        ≤ (‖kInf‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = ‖kInf‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2

/-- Every element of $L^\infty(\mathbb{T})$ is a Carleson multiplier for every subspace of
`TauCeti.HardySpace`. -/
theorem isCarlesonMultiplierFor_coeFn_Linf
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (X : Submodule ℂ HardySpace) :
    IsCarlesonMultiplierFor (a : UnitAddCircle → ℂ) X :=
  isCarlesonMultiplierFor_of_memLp_top (Lp.memLp a) X

/-- A boundary function $k \colon \mathbb{T} \to \mathbb{C}$ is an *outer Smirnov ratio* if it
agrees almost everywhere with a quotient $w / O$ of two outer functions $w, O \in H^2(\mathbb{T})$.
-/
def IsOuterSmirnovRatio (k : UnitAddCircle → ℂ) : Prop :=
  ∃ w O : HardySpace, IsOuterHardy w ∧ IsOuterHardy O ∧
    ∀ᵐ t ∂AddCircle.haarAddCircle,
      k t = (w : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t /
        (O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t

/-- Explicit propositional formula for `Hardy.IsOuterSmirnovRatio`. -/
theorem isOuterSmirnovRatio_def (k : UnitAddCircle → ℂ) :
    IsOuterSmirnovRatio k =
      (∃ w O : HardySpace, IsOuterHardy w ∧ IsOuterHardy O ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle,
          k t = (w : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t /
            (O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) :=
  (rfl)

/-- Definitional characterization of `Hardy.IsOuterSmirnovRatio`. -/
@[simp, grind =]
theorem isOuterSmirnovRatio_iff {k : UnitAddCircle → ℂ} :
    IsOuterSmirnovRatio k ↔
      ∃ w O : HardySpace, IsOuterHardy w ∧ IsOuterHardy O ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle,
          k t = (w : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t /
            (O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t :=
  Iff.rfl

/-- Every outer Smirnov ratio is strongly measurable up to null sets. -/
theorem IsOuterSmirnovRatio.aestronglyMeasurable {k : UnitAddCircle → ℂ}
    (hk : IsOuterSmirnovRatio k) :
    AEStronglyMeasurable k (AddCircle.haarAddCircle (T := 1)) := by
  rcases hk with ⟨w, O, _, _, hae⟩
  have hmeas : AEStronglyMeasurable
      (fun t : UnitAddCircle ↦ (w : L2T) t / (O : L2T) t) μT :=
    ((Lp.aestronglyMeasurable (w : L2T)).aemeasurable.div
      (Lp.aestronglyMeasurable (O : L2T)).aemeasurable).aestronglyMeasurable
  exact hmeas.congr (hae.mono fun _ ht ↦ ht.symm)

/-- Every outer Smirnov ratio is nonzero almost everywhere on $\mathbb{T}$. -/
theorem IsOuterSmirnovRatio.ae_ne_zero {k : UnitAddCircle → ℂ}
    (hk : IsOuterSmirnovRatio k) :
    ∀ᵐ t ∂AddCircle.haarAddCircle, k t ≠ 0 := by
  rcases hk with ⟨w, O, hw, hO, hae⟩
  filter_upwards [hae, HardySpace.ae_ne_zero hw.ne_zero, HardySpace.ae_ne_zero hO.ne_zero]
    with t ht hwt hOt
  rw [ht]
  exact div_ne_zero hwt hOt

/-- Pointwise inversion preserves outer Smirnov ratios. -/
theorem IsOuterSmirnovRatio.inv {k : UnitAddCircle → ℂ} (hk : IsOuterSmirnovRatio k) :
    IsOuterSmirnovRatio (fun t ↦ (k t)⁻¹) := by
  rcases hk with ⟨w, O, hw, hO, hae⟩
  refine ⟨O, w, hO, hw, ?_⟩
  filter_upwards [hae] with t ht
  rw [ht, inv_div]

/-- A quotient of two outer Hardy functions is an outer Smirnov ratio. -/
theorem isOuterSmirnovRatio_div {w O : HardySpace} (hw : IsOuterHardy w) (hO : IsOuterHardy O) :
    IsOuterSmirnovRatio (fun t : UnitAddCircle ↦
      (w : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t /
        (O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) :=
  ⟨w, O, hw, hO, Eventually.of_forall fun _ ↦ rfl⟩

/-- Any nonzero constant function on $\mathbb{T}$ is an outer Smirnov ratio. -/
theorem isOuterSmirnovRatio_const {c : ℂ} (hc : c ≠ 0) :
    IsOuterSmirnovRatio (fun _ : UnitAddCircle ↦ c) := by
  refine ⟨c • hardyBasis 0, hardyBasis 0, isOuterHardy_hardyBasis_zero.smul hc,
    isOuterHardy_hardyBasis_zero, ?_⟩
  filter_upwards [Lp.coeFn_smul c (hardyBasis 0 : L2T), AddCircle.coeFn_fourierLp (T := 1) 2 0]
    with t hsm h0
  rw [Submodule.coe_smul, hsm, Pi.smul_apply, smul_eq_mul, coe_hardyBasis,
      AddCircle.coe_fourierBasis,
    Nat.cast_zero, h0, AddCircle.fourier_zero, mul_one, div_one]

/-- Every invertible element of `TauCeti.hardyMultiplierAlgebra` is an outer Smirnov ratio. -/
theorem isOuterSmirnovRatio_of_isUnit_hardyMultiplierAlgebra
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ hardyMultiplierAlgebra) (hb : b ∈ hardyMultiplierAlgebra) (hab : a * b = 1) :
    IsOuterSmirnovRatio (a : UnitAddCircle → ℂ) := by
  refine ⟨toeplitz a (hardyBasis 0), hardyBasis 0,
    isOuterHardy_of_isUnit_hardyMultiplierAlgebra ha hb hab, isOuterHardy_hardyBasis_zero, ?_⟩
  filter_upwards [coe_toeplitz_hardyBasis_zero_ae ha, AddCircle.coeFn_fourierLp (T :=
      1) 2 0] with t hae h0
  rw [hae, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
      div_one]

end CarlesonAndSmirnov

/-! ### Câmara–Partington Theorem 3.3 and Crofoot's theorem -/

section CamaraPartingtonAndCrofoot

private lemma isCarlesonMultiplierFor_of_mapsTo_closed
    {X Y : Submodule ℂ HardySpace} (hX : IsClosed (X : Set HardySpace))
    (hY : IsClosed (Y : Set HardySpace)) {k : UnitAddCircle → ℂ}
    (hk_meas : AEStronglyMeasurable k μT)
    (hmap : ∀ f ∈ X, ∃ f' ∈ Y, (f' : L2T) =ᵐ[μT] fun t ↦ k t * (f : L2T) t) :
    IsCarlesonMultiplierFor k X := by
  have : CompleteSpace X := hX.completeSpace_coe
  have : CompleteSpace Y := hY.completeSpace_coe
  choose φ hφ_mem hφ_ae using fun f : X ↦ hmap f.val f.property
  let Φ : X →ₗ[ℂ] Y :=
    { toFun := fun f ↦ ⟨φ f, hφ_mem f⟩
      map_add' := fun f g ↦ Subtype.ext <| Subtype.ext <| Lp.ext <| by
        filter_upwards [hφ_ae (f + g), hφ_ae f, hφ_ae g,
          Lp.coeFn_add (f.val : L2T) (g.val : L2T),
          Lp.coeFn_add (φ f : L2T) (φ g : L2T)] with t h1 h2 h3 h4 h5
        change (φ (f + g) : L2T) t = ((φ f : L2T) + (φ g : L2T)) t
        rw [h1, h5, Pi.add_apply, h2, h3]
        change k t * ((f.val : L2T) + (g.val : L2T)) t = _
        rw [h4, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ Subtype.ext <| Subtype.ext <| Lp.ext <| by
        filter_upwards [hφ_ae (c • f), hφ_ae f,
          Lp.coeFn_smul c (f.val : L2T), Lp.coeFn_smul c (φ f : L2T)] with t h1 h2 h3 h4
        change (φ (c • f) : L2T) t = (c • (φ f : L2T)) t
        rw [h1, h4, Pi.smul_apply, h2, smul_eq_mul]
        change k t * (c • (f.val : L2T)) t = _
        rw [h3, Pi.smul_apply, smul_eq_mul]; ring }
  have hcont : Continuous Φ := by
    refine LinearMap.continuous_of_seq_closed_graph (𝕜 := ℂ) (E := X) (F := Y) Φ
      fun u x y hux huy ↦ ?_
    have hux_lp : Tendsto (fun n ↦ ((u n).val : L2T)) atTop (𝓝 (x.val : L2T)) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt.tendsto.comp hux
    have hux2 : Tendsto (fun n ↦ eLpNorm (⇑((u n).val : L2T) - ⇑(x.val : L2T)) 2 μT) atTop (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n ↦ ((u n).val : L2T)) (x.val : L2T)).mp hux_lp
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero hux2).exists_seq_tendsto_ae
    have huy_lp : Tendsto (fun j ↦ (φ (u (ns j)) : L2T)) atTop (𝓝 (y.val : L2T)) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt.tendsto.comp
        (huy.comp hns_mono.tendsto_atTop)
    have huy2 : Tendsto (fun j ↦ eLpNorm (⇑(φ (u (ns j)) : L2T) - ⇑(y.val : L2T)) 2 μT)
        atTop (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun j ↦ (φ (u (ns j)) : L2T)) (y.val : L2T)).mp huy_lp
    obtain ⟨ms, hms_mono, hms_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero huy2).exists_seq_tendsto_ae
    have hall : ∀ᵐ t ∂μT, ∀ j : ℕ,
        (φ (u (ns (ms j))) : L2T) t = k t * ((u (ns (ms j))).val : L2T) t :=
      ae_all_iff.mpr fun j ↦ hφ_ae (u (ns (ms j)))
    apply Subtype.ext; apply Subtype.ext; apply Lp.ext
    filter_upwards [hns_ae, hms_ae, hall, hφ_ae x] with t htx hty hkt hx_ae
    have hlim2 : Tendsto (fun j ↦ k t * ((u (ns (ms j))).val : L2T) t)
        atTop (𝓝 (k t * (x.val : L2T) t)) :=
      (htx.comp hms_mono.tendsto_atTop).const_mul (k t)
    have heq : (y.val : L2T) t = k t * (x.val : L2T) t :=
      tendsto_nhds_unique hty (hlim2.congr fun j ↦ (hkt j).symm)
    exact heq.trans hx_ae.symm
  let Φ_amb : X →ₗ[ℂ] HardySpace := Y.subtype.comp Φ
  have hcont_amb : Continuous Φ_amb := continuous_subtypeVal.comp hcont
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := Metric.continuous_iff.mp hcont_amb 0 1 one_pos
  have hCbd : ∀ f : X, ‖Φ_amb f‖ ≤ (2 / δ) * ‖f‖ := fun f ↦ by
    by_cases hf0 : ‖(f : HardySpace)‖ = 0
    · have hf_eq : f = 0 := Subtype.ext (norm_eq_zero.mp hf0)
      simp [hf_eq]
    · have hf_pos : 0 < ‖(f : HardySpace)‖ :=
        lt_of_le_of_ne (norm_nonneg (f : HardySpace)) (Ne.symm hf0)
      let c : ℂ := ((δ / (2 * ‖(f : HardySpace)‖) : ℝ) : ℂ)
      have hc_pos : 0 < δ / (2 * ‖(f : HardySpace)‖) := by positivity
      have hdist : dist (c • f) 0 < δ := by
        rw [Subtype.dist_eq, Submodule.coe_zero, dist_zero_right, SetLike.val_smul, norm_smul,
          Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_mul_eq_mul_div,
          div_lt_iff₀ (by positivity)]
        nlinarith
      have himg := hδ_bd (c • f) hdist
      rw [map_zero, dist_zero_right, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le] at himg
      have hmul : (δ / (2 * ‖(f : HardySpace)‖)) * ‖Φ_amb f‖ ≤ 1 := himg.le
      calc ‖Φ_amb f‖
          = (2 * ‖(f : HardySpace)‖ / δ) *
              ((δ / (2 * ‖(f : HardySpace)‖)) * ‖Φ_amb f‖) := by
              field_simp [hδ_pos.ne', hf_pos.ne']
        _ ≤ (2 * ‖(f : HardySpace)‖ / δ) * 1 :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (2 / δ) * ‖f‖ := by rw [mul_one, Submodule.norm_coe]; ring
  refine ⟨hk_meas, fun f hf ↦ ?_, (2 / δ) ^ 2, sq_nonneg _, fun f hf ↦ ?_⟩
  · exact (Lp.memLp (φ ⟨f, hf⟩ : L2T)).ae_eq (hφ_ae ⟨f, hf⟩)
  · have hae : (fun t ↦ ‖k t * (f : L2T) t‖ ^ 2) =ᵐ[μT]
        fun t ↦ ‖(φ ⟨f, hf⟩ : L2T) t‖ ^ 2 :=
      (hφ_ae ⟨f, hf⟩).mono fun t ht ↦ by dsimp only; rw [ht]
    rw [integral_congr_ae hae, Lp.integral_norm_sq_eq_norm_sq, Submodule.norm_coe]
    have hle : ‖φ ⟨f, hf⟩‖ ≤ (2 / δ) * ‖f‖ := hCbd ⟨f, hf⟩
    calc ‖φ ⟨f, hf⟩‖ ^ 2 ≤ ((2 / δ) * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (2 / δ) ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2

private lemma mul_ker_toeplitz_subset
    {g h : LinfT} {k : UnitAddCircle → ℂ} {p q : HardySpace}
    (hk_smir : IsOuterSmirnovRatio k)
    (hk_carl : IsCarlesonMultiplierFor k (LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace)))
    (hp : IsOuterHardy p) (hrel : ∀ᵐ t ∂μT,
      h t = g t * (star (k t) / k t) * (star ((q : L2T) t) / star ((p : L2T) t)))
    {f : HardySpace}
    (hf : f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace)) :
    ∃ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
      (f' : L2T) =ᵐ[μT] fun t ↦ k t * (f : L2T) t := by
  rcases hk_smir with ⟨w, O₀, hw, hO₀, hk_ae⟩
  have hkf_memLp : MemLp (fun t ↦ k t * (f : L2T) t) 2 μT := hk_carl.2.1 f hf
  let kf2 : L2T := hkf_memLp.toLp (fun t ↦ k t * (f : L2T) t)
  have hkf_hardy : kf2 ∈ hardySubmodule :=
    mem_hardySubmodule_of_outer_mul_eq_mul (g := w) (q := f) hO₀ (by
      filter_upwards [hkf_memLp.coeFn_toLp, hk_ae, HardySpace.ae_ne_zero hO₀.ne_zero]
        with t h1 h2 hO0
      rw [h1, h2]
      calc (w : L2T) t / (O₀ : L2T) t * (f : L2T) t * (O₀ : L2T) t
          = ((w : L2T) t / (O₀ : L2T) t * (O₀ : L2T) t) * (f : L2T) t := by ring
        _ = (w : L2T) t * (f : L2T) t := by rw [div_mul_cancel₀ _ hO0])
  let f' : HardySpace := ⟨kf2, hkf_hardy⟩
  have hf'_ae : (f' : L2T) =ᵐ[μT] fun t ↦ k t * (f : L2T) t := hkf_memLp.coeFn_toLp
  refine ⟨f', ?_, hf'_ae⟩
  obtain ⟨F, hF⟩ := (mem_hardySubmodule_orthogonal_iff_exists_hardySpace _).mp
    ((toeplitz_apply_eq_zero_iff g f).mp hf)
  have hF_ae : ∀ᵐ t ∂μT, g t * (f : L2T) t = AddCircle.fourier (T :=
      1) (-1) t * star ((F : L2T) t) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) g (f : L2T),
      coeFn_fourierLp_smul (-1) (star (F : L2T)), Lp.coeFn_star (F : L2T)] with t h1 h2 h3
    have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hF) t
    rwa [h1, Pi.smul_apply', smul_eq_mul, h2, h3, Pi.star_apply] at hpt
  have hu_memLp : MemLp (fun t : UnitAddCircle ↦ (F : L2T) t * k t) 2 μT := by
    have hmeas : AEStronglyMeasurable (fun t ↦ (F : L2T) t * k t) μT :=
      (Lp.aestronglyMeasurable (F : L2T)).mul hk_carl.1
    refine ((Lp.memLp (f' : L2T)).norm.const_mul ‖g‖).mono' hmeas ?_
    filter_upwards [hF_ae, hf'_ae, ae_norm_le_norm_Linf g] with t hFt hf't hgt
    have hFnorm : ‖(F : L2T) t‖ = ‖g t‖ * ‖(f : L2T) t‖ := by
      have h := congrArg norm hFt
      rw [norm_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, norm_star] at h
      exact h.symm
    rw [norm_mul, hFnorm, hf't, norm_mul, show ‖g t‖ * ‖(f : L2T) t‖ * ‖k t‖ =
        ‖g t‖ * (‖k t‖ * ‖(f : L2T) t‖) by ring]
    exact mul_le_mul_of_nonneg_right hgt (by positivity)
  let u2 : L2T := hu_memLp.toLp (fun t ↦ (F : L2T) t * k t)
  have hu_hardy : u2 ∈ hardySubmodule :=
    mem_hardySubmodule_of_outer_mul_eq_mul (g := F) (q := w) hO₀ (by
      filter_upwards [hu_memLp.coeFn_toLp, hk_ae, HardySpace.ae_ne_zero hO₀.ne_zero]
        with t h1 h2 hO0
      rw [h1, h2, mul_assoc, div_mul_cancel₀ _ hO0])
  let u : HardySpace := ⟨u2, hu_hardy⟩
  change toeplitz h f' = 0
  rw [toeplitz_apply_eq_zero_iff, ← fourierLp_neg_one_smul_star_mem_hardySubmodule_iff]
  refine mem_hardySubmodule_of_outer_mul_eq_mul (g := u) (q := q) hp ?_
  filter_upwards [coeFn_fourierLp_smul (-1) (star (h • (f' : L2T))),
    Lp.coeFn_star (h • (f' : L2T)), Lp.coeFn_lpSMul (r := 2) h (f' : L2T),
    hf'_ae, hF_ae, hu_memLp.coeFn_toLp, hrel,
    (IsOuterSmirnovRatio.ae_ne_zero ⟨w, O₀, hw, hO₀, hk_ae⟩),
    HardySpace.ae_ne_zero hp.ne_zero] with t h1 h2 h3 hf't hFt hut hht hk0 hp0
  rw [h1, h2, Pi.star_apply, h3, Pi.smul_apply', smul_eq_mul]
  have hp_star0 : star ((p : L2T) t) ≠ 0 := star_ne_zero.mpr hp0
  have hprod : h t * (f' : L2T) t * star ((p : L2T) t) =
      AddCircle.fourier (T := 1) (-1) t * star ((u : L2T) t) * star ((q : L2T) t) := by
    rw [hht, hf't, hut, star_mul]
    calc g t * (star (k t) / k t) * (star ((q : L2T) t) / star ((p : L2T) t)) *
          (k t * (f : L2T) t) * star ((p : L2T) t)
        = (g t * (f : L2T) t) * (star (k t) / k t * k t) *
            (star ((q : L2T) t) / star ((p : L2T) t) * star ((p : L2T) t)) := by ring
      _ = (AddCircle.fourier (T :=
          1) (-1) t * star ((F : L2T) t)) * star (k t) * star ((q : L2T) t) := by
          rw [hFt, div_mul_cancel₀ _ hk0, div_mul_cancel₀ _ hp_star0]
      _ = AddCircle.fourier (T :=
          1) (-1) t * (star (k t) * star ((F : L2T) t)) * star ((q : L2T) t) := by
          ring
  have hst := congrArg star hprod
  simp only [star_mul, star_star, star_fourier_neg_one] at hst
  calc AddCircle.fourier (T := 1) (-1) t * star (h t * (f' : L2T) t) * (p : L2T) t
      = AddCircle.fourier (T := 1) (-1) t * ((p : L2T) t * (star ((f' : L2T) t) * star (h t))) := by
        rw [star_mul]; ring
    _ = AddCircle.fourier (T :=
        1) (-1) t * ((q : L2T) t * ((u : L2T) t * AddCircle.fourier (T := 1) 1 t)) := by
        rw [hst]
    _ = (AddCircle.fourier (T := 1) (-1) t * AddCircle.fourier (T :=
        1) 1 t) * ((u : L2T) t * (q : L2T) t) := by ring
    _ = (u : L2T) t * (q : L2T) t := by rw [fourier_neg_mul_fourier, one_mul]

private lemma eq_zero_of_mul_ker_top_subset
    {h : LinfT} {k : UnitAddCircle → ℂ} (hk_ne : ∀ᵐ t ∂μT, k t ≠ 0)
    (hmap : ∀ f : HardySpace, ∃ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
      (f' : L2T) =ᵐ[μT] fun t ↦ k t * (f : L2T) t) :
    h = 0 := by
  obtain ⟨w₀, hw₀_ker, hw₀_ae⟩ := hmap (hardyBasis 0)
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    obtain ⟨t, h1, h2, h3, h4⟩ :=
      (hw₀_ae.and (hk_ne.and ((Lp.coeFn_zero ℂ 2 μT).and
        (AddCircle.coeFn_fourierLp (T := 1) 2 0)))).exists
    dsimp only at h1
    rw [h0, Submodule.coe_zero, h3, Pi.zero_apply, coe_hardyBasis, AddCircle.coe_fourierBasis,
      Nat.cast_zero, h4, AddCircle.fourier_zero, mul_one] at h1
    exact h2 h1.symm
  have hshift_ker (n : ℕ) :
      (hardyShift ^ n) w₀ ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) := by
    obtain ⟨f', hf'_ker, hf'_ae⟩ := hmap (hardyBasis n)
    have heq : (hardyShift ^ n) w₀ = f' := Subtype.ext <| Lp.ext <| by
      rw [hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply]
      filter_upwards [coeFn_fourierLp_smul (n : ℤ) (w₀ : L2T), hw₀_ae, hf'_ae,
        AddCircle.coeFn_fourierLp (T := 1) 2 0, AddCircle.coeFn_fourierLp (T :=
            1) 2 (n : ℤ)] with t h1 h2 h3 h0 hn
      rw [h1, h2, h3, coe_hardyBasis, AddCircle.coe_fourierBasis, coe_hardyBasis,
          AddCircle.coe_fourierBasis,
        Nat.cast_zero, h0, AddCircle.fourier_zero, mul_one, hn, mul_comm]
    rwa [heq]
  have hfc (m : ℤ) : AddCircle.fourierCoeff (h • (w₀ : L2T) : L2T) m = 0 := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ max (-m) 0)
    have hmn : 0 ≤ m + (n : ℤ) := by omega
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hmn
    have hker := (mem_hardySubmodule_orthogonal_iff _).mp
      ((toeplitz_apply_eq_zero_iff h ((hardyShift ^ n) w₀)).mp (hshift_ker n)) j
    have hae : (h • (((hardyShift ^ n) w₀ : HardySpace) : L2T) : L2T) =ᵐ[μT]
        (AddCircle.fourierLp (T := 1) ∞ (n : ℤ) • (h • (w₀ : L2T)) : L2T) := by
      rw [hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply]
      filter_upwards [Lp.coeFn_lpSMul (r := 2) h (AddCircle.fourierLp (T :=
          1) ∞ (n : ℤ) • (w₀ : L2T)),
        coeFn_fourierLp_smul (n : ℤ) (w₀ : L2T),
        coeFn_fourierLp_smul (n : ℤ) (h • (w₀ : L2T)),
        Lp.coeFn_lpSMul (r := 2) h (w₀ : L2T)] with t h1 h2 h3 h4
      rw [h1, Pi.smul_apply', h2, h3, h4, Pi.smul_apply', smul_eq_mul, smul_eq_mul]; ring
    rw [AddCircle.fourierCoeff_congr_ae hae, fourierCoeff_fourierLp_smul] at hker
    rwa [show (j : ℤ) - (n : ℤ) = m by omega] at hker
  have hprod0 : (h • (w₀ : L2T) : L2T) = 0 := by
    apply (AddCircle.fourierBasis (T := 1)).repr.injective
    rw [map_zero]
    ext m
    rw [AddCircle.fourierBasis_repr, FunLike.coe_zero, Pi.zero_apply]
    exact hfc m
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) h (w₀ : L2T), Lp.coeFn_zero ℂ 2 μT,
    HardySpace.ae_ne_zero hw₀_ne] with t h1 h0 hw0
  have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hprod0) t
  rw [h1, Pi.smul_apply', smul_eq_mul, h0, Pi.zero_apply] at hpt
  exact (mul_eq_zero.mp hpt).resolve_right hw0

private lemma exists_outer_symbol_relation_of_mul_ker_eq
    {g h : LinfT} (hg : g ≠ 0) (hh : h ≠ 0)
    (hg_ne : LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥)
    {k : UnitAddCircle → ℂ} (hk_smir : IsOuterSmirnovRatio k)
    (hmap : ∀ f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace),
      ∃ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
        (f' : L2T) =ᵐ[μT] fun t ↦ k t * (f : L2T) t)
    (hsurj : ∀ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
      ∃ f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace),
        (f' : L2T) =ᵐ[μT] fun t ↦ k t * (f : L2T) t) :
    ∃ p q : HardySpace, IsOuterHardy p ∧ IsOuterHardy q ∧
      ∀ᵐ t ∂μT, h t = g t * (star (k t) / k t) * (star ((q : L2T) t) / star ((p : L2T) t)) := by
  obtain ⟨f₀, hf₀_ker, hf₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg_ne
  obtain ⟨F₀, hF₀⟩ := (mem_hardySubmodule_orthogonal_iff_exists_hardySpace _).mp
    ((toeplitz_apply_eq_zero_iff g f₀).mp hf₀_ker)
  have hF₀_ne : F₀ ≠ 0 := by
    intro h0
    rw [h0, Submodule.coe_zero, star_zero,
      show (AddCircle.fourierLp (T := 1) ∞ (-1) • (0 : L2T) : L2T) = 0 from
        (Lp.multiplicationOperator_apply _ _).symm.trans (map_zero _)] at hF₀
    refine hg (Lp.eq_zero_iff_ae_eq_zero.mpr ?_)
    filter_upwards [Lp.coeFn_lpSMul (r := 2) g (f₀ : L2T), Lp.coeFn_zero ℂ 2 μT,
      HardySpace.ae_ne_zero hf₀_ne] with t h1 h2 h3
    have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hF₀) t
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, Pi.zero_apply] at hpt
    exact (mul_eq_zero.mp hpt).resolve_right h3
  obtain ⟨IF, OF, hIF, hOF, hF₀_fac⟩ := exists_inner_outer_factorization hF₀_ne
  let f₁ : HardySpace := toeplitz IF f₀
  have hf₁_eq : g • (f₁ : L2T) = AddCircle.fourierLp (T := 1) ∞ (-1) • star (OF : L2T) := by
    apply Lp.ext
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hIF.mem_hardyMultiplierAlgebra]
    have hF₀_ae : (F₀ : L2T) =ᵐ[μT] fun t ↦ IF t * (OF : L2T) t := by
      rw [hF₀_fac, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hIF.mem_hardyMultiplierAlgebra]
      exact (Lp.multiplicationOperator_ae IF (OF : L2T)).mono fun _ ht ↦ ht.trans (smul_eq_mul _ _)
    filter_upwards [Lp.coeFn_lpSMul (r := 2) g (Lp.multiplicationOperator IF (f₀ : L2T)),
      Lp.multiplicationOperator_ae IF (f₀ : L2T), Lp.coeFn_lpSMul (r := 2) g (f₀ : L2T),
      coeFn_fourierLp_smul (-1) (star (F₀ : L2T)), Lp.coeFn_star (F₀ : L2T),
      coeFn_fourierLp_smul (-1) (star (OF : L2T)), Lp.coeFn_star (OF : L2T),
      hF₀_ae, hIF.ae_norm_eq_one] with t h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hF₀) t
    rw [h3, Pi.smul_apply', smul_eq_mul, h4, h5, Pi.star_apply, h8, star_mul] at hpt
    rw [h1, Pi.smul_apply', h2, smul_eq_mul, smul_eq_mul, h6, h7, Pi.star_apply]
    calc g t * (IF t * (f₀ : L2T) t) = IF t * (g t * (f₀ : L2T) t) := by ring
      _ = IF t * (AddCircle.fourier (T := 1) (-1) t * (star ((OF : L2T) t) * star (IF t))) := by
          rw [hpt]
      _ = (IF t * star (IF t)) * (AddCircle.fourier (T := 1) (-1) t * star ((OF : L2T) t)) := by
          ring
      _ = AddCircle.fourier (T := 1) (-1) t * star ((OF : L2T) t) := by
          rw [mul_star_eq_one_of_norm_eq_one h9, one_mul]
  have hf₁_ker : f₁ ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace) := by
    change toeplitz g f₁ = 0
    rw [toeplitz_apply_eq_zero_iff, mem_hardySubmodule_orthogonal_iff_exists_hardySpace]
    exact ⟨OF, hf₁_eq⟩
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hf₀_ne <|
    (isometry_toeplitz_of_isInnerMultiplier hIF).injective (h0.trans (map_zero _).symm)
  obtain ⟨kf₁, hkf₁_ker, hkf₁_ae⟩ := hmap f₁ hf₁_ker
  have hkf₁_ne : kf₁ ≠ 0 := by
    intro h0
    obtain ⟨t, h1, h2, h3, h4⟩ :=
      (hkf₁_ae.and (hk_smir.ae_ne_zero.and ((HardySpace.ae_ne_zero hf₁_ne).and
        (Lp.coeFn_zero ℂ 2 μT)))).exists
    rw [h0, Submodule.coe_zero, h4, Pi.zero_apply] at h1
    exact mul_ne_zero h2 h3 h1.symm
  obtain ⟨G₁, hG₁⟩ := (mem_hardySubmodule_orthogonal_iff_exists_hardySpace _).mp
    ((toeplitz_apply_eq_zero_iff h kf₁).mp hkf₁_ker)
  have hG₁_ne : G₁ ≠ 0 := by
    intro h0
    rw [h0, Submodule.coe_zero, star_zero,
      show (AddCircle.fourierLp (T := 1) ∞ (-1) • (0 : L2T) : L2T) = 0 from
        (Lp.multiplicationOperator_apply _ _).symm.trans (map_zero _)] at hG₁
    refine hh (Lp.eq_zero_iff_ae_eq_zero.mpr ?_)
    filter_upwards [Lp.coeFn_lpSMul (r := 2) h (kf₁ : L2T), Lp.coeFn_zero ℂ 2 μT,
      HardySpace.ae_ne_zero hkf₁_ne] with t h1 h2 h3
    have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hG₁) t
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, Pi.zero_apply] at hpt
    exact (mul_eq_zero.mp hpt).resolve_right h3
  obtain ⟨I₁, O₁, hI₁, hO₁, hG₁_fac⟩ := exists_inner_outer_factorization hG₁_ne
  have hI₁kf₁_ker : toeplitz I₁ kf₁ ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) := by
    change toeplitz h (toeplitz I₁ kf₁) = 0
    rw [toeplitz_apply_eq_zero_iff, mem_hardySubmodule_orthogonal_iff_exists_hardySpace]
    refine ⟨O₁, Lp.ext ?_⟩
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI₁.mem_hardyMultiplierAlgebra]
    have hG₁_ae : (G₁ : L2T) =ᵐ[μT] fun t ↦ I₁ t * (O₁ : L2T) t := by
      rw [hG₁_fac, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI₁.mem_hardyMultiplierAlgebra]
      exact (Lp.multiplicationOperator_ae I₁ (O₁ : L2T)).mono fun _ ht ↦ ht.trans (smul_eq_mul _ _)
    filter_upwards [Lp.coeFn_lpSMul (r := 2) h (Lp.multiplicationOperator I₁ (kf₁ : L2T)),
      Lp.multiplicationOperator_ae I₁ (kf₁ : L2T), Lp.coeFn_lpSMul (r := 2) h (kf₁ : L2T),
      coeFn_fourierLp_smul (-1) (star (G₁ : L2T)), Lp.coeFn_star (G₁ : L2T),
      coeFn_fourierLp_smul (-1) (star (O₁ : L2T)), Lp.coeFn_star (O₁ : L2T),
      hG₁_ae, hI₁.ae_norm_eq_one] with t h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hG₁) t
    rw [h3, Pi.smul_apply', smul_eq_mul, h4, h5, Pi.star_apply, h8, star_mul] at hpt
    rw [h1, Pi.smul_apply', h2, smul_eq_mul, smul_eq_mul, h6, h7, Pi.star_apply]
    calc h t * (I₁ t * (kf₁ : L2T) t) = I₁ t * (h t * (kf₁ : L2T) t) := by ring
      _ = I₁ t * (AddCircle.fourier (T := 1) (-1) t * (star ((O₁ : L2T) t) * star (I₁ t))) := by
          rw [hpt]
      _ = (I₁ t * star (I₁ t)) * (AddCircle.fourier (T := 1) (-1) t * star ((O₁ : L2T) t)) := by
          ring
      _ = AddCircle.fourier (T := 1) (-1) t * star ((O₁ : L2T) t) := by
          rw [mul_star_eq_one_of_norm_eq_one h9, one_mul]
  obtain ⟨f₃, hf₃_ker, hf₃_ae⟩ := hsurj (toeplitz I₁ kf₁) hI₁kf₁_ker
  have hf₃_eq : toeplitz I₁ f₁ = f₃ := Subtype.ext <| Lp.ext <| by
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI₁.mem_hardyMultiplierAlgebra]
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI₁.mem_hardyMultiplierAlgebra] at hf₃_ae
    filter_upwards [Lp.multiplicationOperator_ae I₁ (f₁ : L2T),
      Lp.multiplicationOperator_ae I₁ (kf₁ : L2T), hf₃_ae, hkf₁_ae, hk_smir.ae_ne_zero]
      with t h1 h2 h3 h4 hk0
    rw [h2, smul_eq_mul, h4] at h3
    rw [h1, smul_eq_mul]
    exact mul_left_cancel₀ hk0 (by linear_combination h3)
  have hstarI₁_mem : star I₁ • (OF : L2T) ∈ hardySubmodule := by
    have horth := (toeplitz_apply_eq_zero_iff g (toeplitz I₁ f₁)).mp (hf₃_eq ▸ hf₃_ker)
    rw [← fourierLp_neg_one_smul_star_mem_hardySubmodule_iff] at horth
    have heq_lp : AddCircle.fourierLp (T := 1) ∞ (-1) • star (g • (toeplitz I₁ f₁ : L2T)) =
        star I₁ • (OF : L2T) := by
      apply Lp.ext
      rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI₁.mem_hardyMultiplierAlgebra]
      filter_upwards [coeFn_fourierLp_smul (-1)
          (star (g • Lp.multiplicationOperator I₁ (f₁ : L2T))),
        Lp.coeFn_star (g • Lp.multiplicationOperator I₁ (f₁ : L2T)),
        Lp.coeFn_lpSMul (r := 2) g (Lp.multiplicationOperator I₁ (f₁ : L2T)),
        Lp.multiplicationOperator_ae I₁ (f₁ : L2T), Lp.coeFn_lpSMul (r := 2) g (f₁ : L2T),
        coeFn_fourierLp_smul (-1) (star (OF : L2T)), Lp.coeFn_star (OF : L2T),
        Lp.coeFn_lpSMul (r := 2) (star I₁) (OF : L2T), Lp.coeFn_star I₁]
        with t h1 h2 h3 h4 h5 h6 h7 h8 h9
      have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hf₁_eq) t
      rw [h5, Pi.smul_apply', smul_eq_mul, h6, h7, Pi.star_apply] at hpt
      rw [h1, h2, Pi.star_apply, h3, Pi.smul_apply', h4, smul_eq_mul, smul_eq_mul, h8,
        Pi.smul_apply', h9, Pi.star_apply, smul_eq_mul]
      calc AddCircle.fourier (T := 1) (-1) t * star (g t * (I₁ t * (f₁ : L2T) t))
          = AddCircle.fourier (T := 1) (-1) t * (star (I₁ t) * star (g t * (f₁ : L2T) t)) := by
            rw [star_mul, star_mul, star_mul]; ring
        _ = AddCircle.fourier (T := 1) (-1) t *
              (star (I₁ t) * star (AddCircle.fourier (T := 1) (-1) t * star ((OF : L2T) t))) :=
                  by rw [hpt]
        _ = (AddCircle.fourier (T := 1) (-1) t * AddCircle.fourier (T :=
            1) 1 t) * (star (I₁ t) * (OF : L2T) t) := by
            rw [star_mul, star_star, star_fourier_neg_one]; ring
        _ = star (I₁ t) * (OF : L2T) t := by rw [fourier_neg_mul_fourier, one_mul]
    rwa [← heq_lp]
  have hstarI₁_alg : star I₁ ∈ hardyMultiplierAlgebra :=
    mem_hardyMultiplierAlgebra_of_outer_mul_mem (p := ⟨star I₁ • (OF : L2T), hstarI₁_mem⟩) hOF (by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (star I₁) (OF : L2T)] with t ht
      exact (ht.trans (smul_eq_mul _ _)).symm)
  obtain ⟨γ₁, hγ₁⟩ := exists_circle_smul_one_of_isInnerMultiplier_of_star_mem hI₁ hstarI₁_alg
  have hG₁_outer : IsOuterHardy G₁ := by
    rw [hG₁_fac, hγ₁, show ((γ₁ : ℂ) • (1 : LinfT)) = algebraMap ℂ LinfT (γ₁ : ℂ) from
      (Algebra.algebraMap_eq_smul_one (γ₁ : ℂ)).symm, toeplitz_algebraMap]
    exact hO₁.smul (Circle.coe_ne_zero γ₁)
  rcases hk_smir with ⟨w, O₀, hw, hO₀, hk_ae⟩
  have hp_memLp : MemLp (fun t : UnitAddCircle ↦ k t * (OF : L2T) t) 2 μT := by
    have hmeas : AEStronglyMeasurable (fun t ↦ k t * (OF : L2T) t) μT :=
      (IsOuterSmirnovRatio.aestronglyMeasurable ⟨w, O₀, hw, hO₀, hk_ae⟩).mul
        (Lp.aestronglyMeasurable (OF : L2T))
    refine ((Lp.memLp (kf₁ : L2T)).norm.const_mul ‖g‖).mono' hmeas ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) g (f₁ : L2T),
      coeFn_fourierLp_smul (-1) (star (OF : L2T)), Lp.coeFn_star (OF : L2T),
      hkf₁_ae, ae_norm_le_norm_Linf g] with t h1 h2 h3 h4 hgt
    have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hf₁_eq) t
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3, Pi.star_apply] at hpt
    have hOFn : ‖(OF : L2T) t‖ = ‖g t‖ * ‖(f₁ : L2T) t‖ := by
      have hn := congrArg norm hpt
      rw [norm_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, norm_star] at hn
      exact hn.symm
    rw [norm_mul, hOFn, h4, norm_mul,
      show ‖k t‖ * (‖g t‖ * ‖(f₁ : L2T) t‖) = ‖g t‖ * (‖k t‖ * ‖(f₁ : L2T) t‖) by ring]
    exact mul_le_mul_of_nonneg_right hgt (by positivity)
  let p2 : L2T := hp_memLp.toLp (fun t ↦ k t * (OF : L2T) t)
  have hp_hardy : p2 ∈ hardySubmodule :=
    mem_hardySubmodule_of_outer_mul_eq_mul (g := w) (q := OF) hO₀ (by
      filter_upwards [hp_memLp.coeFn_toLp, hk_ae, HardySpace.ae_ne_zero hO₀.ne_zero]
        with t h1 h2 hO0
      rw [h1, h2]
      calc (w : L2T) t / (O₀ : L2T) t * (OF : L2T) t * (O₀ : L2T) t
          = ((w : L2T) t / (O₀ : L2T) t * (O₀ : L2T) t) * (OF : L2T) t := by ring
        _ = (w : L2T) t * (OF : L2T) t := by rw [div_mul_cancel₀ _ hO0])
  let p : HardySpace := ⟨p2, hp_hardy⟩
  have hp_outer : IsOuterHardy p :=
    isOuterHardy_of_mul_outer_eq_mul_outer (O₀ := O₀) hw hOF (by
      filter_upwards [hp_memLp.coeFn_toLp, hk_ae, HardySpace.ae_ne_zero hO₀.ne_zero]
        with t h1 h2 hO0
      rw [h1, h2]
      calc (w : L2T) t / (O₀ : L2T) t * (OF : L2T) t * (O₀ : L2T) t
          = ((w : L2T) t / (O₀ : L2T) t * (O₀ : L2T) t) * (OF : L2T) t := by ring
        _ = (w : L2T) t * (OF : L2T) t := by rw [div_mul_cancel₀ _ hO0])
  refine ⟨p, G₁, hp_outer, hG₁_outer, ?_⟩
  filter_upwards [Lp.coeFn_lpSMul (r := 2) g (f₁ : L2T),
    coeFn_fourierLp_smul (-1) (star (OF : L2T)), Lp.coeFn_star (OF : L2T),
    Lp.coeFn_lpSMul (r := 2) h (kf₁ : L2T),
    coeFn_fourierLp_smul (-1) (star (G₁ : L2T)), Lp.coeFn_star (G₁ : L2T),
    hkf₁_ae, hp_memLp.coeFn_toLp,
    IsOuterSmirnovRatio.ae_ne_zero ⟨w, O₀, hw, hO₀, hk_ae⟩,
    HardySpace.ae_ne_zero hf₁_ne, HardySpace.ae_ne_zero hOF.ne_zero]
    with t hg1 hg2 hg3 hh1 hh2 hh3 hkf1 hp1 hk0 hf10 hOF0
  have hgf : g t * (f₁ : L2T) t = AddCircle.fourier (T := 1) (-1) t * star ((OF : L2T) t) := by
    have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hf₁_eq) t
    rwa [hg1, Pi.smul_apply', smul_eq_mul, hg2, hg3, Pi.star_apply] at hpt
  have hhkf : h t * (k t * (f₁ : L2T) t) = AddCircle.fourier (T :=
      1) (-1) t * star ((G₁ : L2T) t) := by
    have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hG₁) t
    rwa [hh1, Pi.smul_apply', smul_eq_mul, hkf1, hh2, hh3, Pi.star_apply] at hpt
  have hp_star : star ((p : L2T) t) = star (k t) * star ((OF : L2T) t) := by
    rw [hp1, star_mul, mul_comm]
  have hk_star0 : star (k t) ≠ 0 := star_ne_zero.mpr hk0
  have hOF_star0 : star ((OF : L2T) t) ≠ 0 := star_ne_zero.mpr hOF0
  rw [hp_star]
  have hmul_eq : h t * (k t * (f₁ : L2T) t * star ((OF : L2T) t)) =
      g t * (f₁ : L2T) t * star ((G₁ : L2T) t) := by
    calc h t * (k t * (f₁ : L2T) t * star ((OF : L2T) t))
        = (h t * (k t * (f₁ : L2T) t)) * star ((OF : L2T) t) := by ring
      _ = (AddCircle.fourier (T := 1) (-1) t * star ((OF : L2T) t)) * star ((G₁ : L2T) t) := by
          rw [hhkf]; ring
      _ = g t * (f₁ : L2T) t * star ((G₁ : L2T) t) := by rw [hgf]
  have hden : k t * (f₁ : L2T) t * star ((OF : L2T) t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hk0 hf10) hOF_star0
  have hdiv : h t = g t * (f₁ : L2T) t * star ((G₁ : L2T) t) /
      (k t * (f₁ : L2T) t * star ((OF : L2T) t)) := eq_div_of_mul_eq hden hmul_eq
  rw [hdiv]
  field_simp [hk0, hf10, hk_star0, hOF_star0]

/-- **Câmara–Partington multiplier theorem between Toeplitz kernels.** For symbols
$g, h \in L^\infty(\mathbb{T})$ with nontrivial Toeplitz kernels and any
$k \colon \mathbb{T} \to \mathbb{C}$, multiplication by $k$ maps $\ker T_g$ bijectively onto
$\ker T_h$ if and only if $k$ is an outer Smirnov ratio, $k$ is a Carleson multiplier for
$\ker T_g$, $k^{-1}$ is a Carleson multiplier for $\ker T_h$, and there exist outer functions
$p, q \in H^2(\mathbb{T})$ such that $h = g\,(\bar{k}/k)\,(\bar{q}/\bar{p})$ almost everywhere. -/
theorem mul_ker_toeplitz_eq_iff
    {g h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hg_ne : LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥)
    (hh_ne : LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥)
    (k : UnitAddCircle → ℂ) :
    ((∀ f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace),
        ∃ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
          (f' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
            fun t ↦ k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) ∧
      (∀ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
        ∃ f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace),
          (f' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
            fun t ↦ k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) ↔
      IsOuterSmirnovRatio k ∧
        IsCarlesonMultiplierFor k (LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace)) ∧
        IsCarlesonMultiplierFor (fun t ↦ (k t)⁻¹)
          (LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)) ∧
        ∃ p q : HardySpace, IsOuterHardy p ∧ IsOuterHardy q ∧
          ∀ᵐ t ∂AddCircle.haarAddCircle,
            h t = g t * (star (k t) / k t) *
              (star ((q : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) /
                star ((p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) := by
  constructor
  · rintro ⟨hmap, hsurj⟩
    obtain ⟨f₂, hf₂_ker, hf₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hh_ne
    obtain ⟨I₂, O₂, hI₂, hO₂, hf₂_fac⟩ := exists_inner_outer_factorization hf₂_ne
    have hO₂_ker : O₂ ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) :=
      mem_ker_toeplitz_of_toeplitz_inner_mem hI₂ (hf₂_fac ▸ hf₂_ker)
    obtain ⟨f₁, hf₁_ker, hf₁_ae⟩ := hsurj O₂ hO₂_ker
    have hf₁_ne : f₁ ≠ 0 := by
      intro h0
      obtain ⟨t, h1, h2, h3⟩ :=
        (hf₁_ae.and ((HardySpace.ae_ne_zero hO₂.ne_zero).and (Lp.coeFn_zero ℂ 2 μT))).exists
      dsimp only at h1
      rw [h0, Submodule.coe_zero, h3, Pi.zero_apply, mul_zero] at h1
      exact h2 h1
    obtain ⟨I₁, O₁, hI₁, hO₁, hf₁_fac⟩ := exists_inner_outer_factorization hf₁_ne
    have hO₁_ker : O₁ ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace) :=
      mem_ker_toeplitz_of_toeplitz_inner_mem hI₁ (hf₁_fac ▸ hf₁_ker)
    obtain ⟨w, _, hw_ae⟩ := hmap O₁ hO₁_ker
    have hI₁w_eq : toeplitz I₁ w = O₂ := Subtype.ext <| Lp.ext <| by
      rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI₁.mem_hardyMultiplierAlgebra]
      have hf₁_ae' : (f₁ : L2T) =ᵐ[μT] fun t ↦ I₁ t * (O₁ : L2T) t := by
        rw [hf₁_fac,
          coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI₁.mem_hardyMultiplierAlgebra]
        exact (Lp.multiplicationOperator_ae I₁ (O₁ : L2T)).mono fun _ ht ↦
          ht.trans (smul_eq_mul _ _)
      filter_upwards [Lp.multiplicationOperator_ae I₁ (w : L2T), hw_ae, hf₁_ae, hf₁_ae']
        with t h1 h2 h3 h4
      rw [h1, smul_eq_mul, h2, h3, h4]; ring
    have hw_outer : IsOuterHardy w := (isOuterHardy_of_toeplitz_isOuterHardy hI₁ (hI₁w_eq ▸ hO₂)).2
    have hk_smir : IsOuterSmirnovRatio k := by
      refine ⟨w, O₁, hw_outer, hO₁, ?_⟩
      filter_upwards [hw_ae, HardySpace.ae_ne_zero hO₁.ne_zero] with t ht hO10
      exact eq_div_of_mul_eq hO10 ht.symm
    have hmap_inv : ∀ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
        ∃ f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace),
          (f : L2T) =ᵐ[μT] fun t ↦ (k t)⁻¹ * (f' : L2T) t := by
      intro f' hf'
      obtain ⟨f, hf, hfeq⟩ := hsurj f' hf'
      refine ⟨f, hf, ?_⟩
      filter_upwards [hfeq, hk_smir.ae_ne_zero] with t ht hk0
      rw [ht, inv_mul_cancel_left₀ hk0]
    have hk_carl := isCarlesonMultiplierFor_of_mapsTo_closed
      (toeplitz g).isClosed_ker (toeplitz h).isClosed_ker hk_smir.aestronglyMeasurable hmap
    have hk_inv_carl := isCarlesonMultiplierFor_of_mapsTo_closed
      (toeplitz h).isClosed_ker (toeplitz g).isClosed_ker hk_smir.inv.aestronglyMeasurable hmap_inv
    refine ⟨hk_smir, hk_carl, hk_inv_carl, ?_⟩
    by_cases hg0 : g = 0
    · have hh0 : h = 0 := by
        refine eq_zero_of_mul_ker_top_subset hk_smir.ae_ne_zero fun f ↦ hmap f ?_
        change toeplitz g f = 0; rw [hg0, map_zero, zero_apply]
      refine ⟨hardyBasis 0, hardyBasis 0, isOuterHardy_hardyBasis_zero,
        isOuterHardy_hardyBasis_zero, ?_⟩
      filter_upwards [Lp.coeFn_zero ℂ ∞ μT] with t h0
      rw [hg0, hh0, h0, Pi.zero_apply, zero_mul, zero_mul]
    · by_cases hh0 : h = 0
      · exfalso
        refine hg0 (eq_zero_of_mul_ker_top_subset hk_smir.inv.ae_ne_zero fun f' ↦ hmap_inv f' ?_)
        change toeplitz h f' = 0; rw [hh0, map_zero, zero_apply]
      · exact exists_outer_symbol_relation_of_mul_ker_eq hg0 hh0 hg_ne hk_smir hmap hsurj
  · rintro ⟨hk_smir, hk_carl, hk_inv_carl, p, q, hp, hq, hrel⟩
    refine ⟨fun f hf ↦ mul_ker_toeplitz_subset hk_smir hk_carl hp hrel hf, fun f' hf' ↦ ?_⟩
    have hrel_inv : ∀ᵐ t ∂μT,
        g t = h t * (star ((k t)⁻¹) / (k t)⁻¹) *
          (star ((p : L2T) t) / star ((q : L2T) t)) := by
      filter_upwards [hrel, hk_smir.ae_ne_zero, HardySpace.ae_ne_zero hp.ne_zero,
        HardySpace.ae_ne_zero hq.ne_zero] with t ht hk0 hp0 hq0
      have hk_star0 : star (k t) ≠ 0 := star_ne_zero.mpr hk0
      have hp_star0 : star ((p : L2T) t) ≠ 0 := star_ne_zero.mpr hp0
      have hq_star0 : star ((q : L2T) t) ≠ 0 := star_ne_zero.mpr hq0
      rw [ht, star_inv₀]
      field_simp [hk0, hk_star0, hp_star0, hq_star0]
    obtain ⟨f, hf, hfeq⟩ := mul_ker_toeplitz_subset hk_smir.inv hk_inv_carl hq hrel_inv hf'
    refine ⟨f, hf, ?_⟩
    filter_upwards [hfeq, hk_smir.ae_ne_zero] with t ht hk0
    rw [ht, mul_inv_cancel_left₀ hk0]

/-- Câmara–Partington multiplier characterization when $k$ is already known to be an outer Smirnov
ratio. -/
theorem mul_ker_toeplitz_eq_iff_of_isOuterSmirnovRatio
    {g h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hg_ne : LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥)
    (hh_ne : LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) ≠ ⊥)
    {k : UnitAddCircle → ℂ} (hk : IsOuterSmirnovRatio k) :
    ((∀ f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace),
        ∃ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
          (f' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
            fun t ↦ k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) ∧
      (∀ f' ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace),
        ∃ f ∈ LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace),
          (f' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
            fun t ↦ k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) ↔
      IsCarlesonMultiplierFor k (LinearMap.ker (toeplitz g : HardySpace →ₗ[ℂ] HardySpace)) ∧
        IsCarlesonMultiplierFor (fun t ↦ (k t)⁻¹)
          (LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)) ∧
        ∃ p q : HardySpace, IsOuterHardy p ∧ IsOuterHardy q ∧
          ∀ᵐ t ∂AddCircle.haarAddCircle,
            h t = g t * (star (k t) / k t) *
              (star ((q : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) /
                star ((p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) := by
  rw [mul_ker_toeplitz_eq_iff hg_ne hh_ne k]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hk, h⟩⟩

/-- Scaling a symbol by a unimodular constant does not change its model space. -/
theorem modelSpace_smul_circle (γ : Circle)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    modelSpace ((γ : ℂ) • θ) = modelSpace θ := by
  ext f
  rw [mem_modelSpace_iff_toeplitz_star_eq_zero, mem_modelSpace_iff_toeplitz_star_eq_zero,
    star_smul, map_smul, smul_apply, smul_eq_zero]
  simp

/-- **Crofoot's theorem** for multipliers between nontrivial model spaces: if $\theta$ and $\psi$
are inner multipliers with $K_\theta \ne \{0\}$ and $K_\psi \ne \{0\}$ and multiplication by
$k \colon \mathbb{T} \to \mathbb{C}$ maps $K_\theta$ bijectively onto $K_\psi$, then
$\theta_k = \theta\,(k/\bar{k})$ defines an inner multiplier, $\psi = \gamma \theta_k$ for some
unimodular constant $\gamma \in S^1$, and $K_\psi = K_{\theta_k}$. -/
theorem crofoot_modelSpace
    {θ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (hψ : IsInnerMultiplier ψ)
    (hθ_ne : modelSpace θ ≠ ⊥) (hψ_ne : modelSpace ψ ≠ ⊥)
    {k : UnitAddCircle → ℂ}
    (hmap : ∀ f ∈ modelSpace θ, ∃ f' ∈ modelSpace ψ,
      (f' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
        fun t ↦ k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
    (hsurj : ∀ f' ∈ modelSpace ψ, ∃ f ∈ modelSpace θ,
      (f' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
        fun t ↦ k t * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) :
    ∃ θk : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      (∀ᵐ t ∂AddCircle.haarAddCircle, θk t = θ t * (k t / star (k t))) ∧
      IsInnerMultiplier θk ∧
      (∃ γ : Circle, ψ = (γ : ℂ) • θk) ∧
      modelSpace ψ = modelSpace θk := by
  have hKθ : modelSpace θ = LinearMap.ker (toeplitz (star θ) : HardySpace →ₗ[ℂ] HardySpace) := by
    ext f; exact mem_modelSpace_iff_toeplitz_star_eq_zero θ f
  have hKψ : modelSpace ψ = LinearMap.ker (toeplitz (star ψ) : HardySpace →ₗ[ℂ] HardySpace) := by
    ext f; exact mem_modelSpace_iff_toeplitz_star_eq_zero ψ f
  rw [hKθ] at hθ_ne hmap hsurj
  rw [hKψ] at hψ_ne hmap hsurj
  obtain ⟨hk_smir, _, _, p, q, hp, hq, hrel⟩ :=
    (mul_ker_toeplitz_eq_iff hθ_ne hψ_ne k).mp ⟨hmap, hsurj⟩
  have hθk_mem : MemLp (fun t : UnitAddCircle ↦ θ t * (k t / star (k t))) ∞ μT := by
    have hmeas : AEStronglyMeasurable (fun t ↦ θ t * (k t / star (k t))) μT :=
      (Lp.aestronglyMeasurable θ).mul
        ((hk_smir.aestronglyMeasurable.aemeasurable.div
          hk_smir.aestronglyMeasurable.star.aemeasurable).aestronglyMeasurable)
    refine memLp_top_of_bound hmeas 1 ?_
    filter_upwards [hθ.ae_norm_eq_one, hk_smir.ae_ne_zero] with t hθ1 hk0
    rw [norm_mul, hθ1, one_mul, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hk0)]
  let θk : LinfT := hθk_mem.toLp (fun t ↦ θ t * (k t / star (k t)))
  have hθk_ae : ∀ᵐ t ∂μT, θk t = θ t * (k t / star (k t)) := hθk_mem.coeFn_toLp
  have hθk_norm : ∀ᵐ t ∂μT, ‖θk t‖ = 1 := by
    filter_upwards [hθk_ae, hθ.ae_norm_eq_one, hk_smir.ae_ne_zero] with t ht hθ1 hk0
    rw [ht, norm_mul, hθ1, one_mul, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hk0)]
  have hrel_star : ∀ᵐ t ∂μT, ψ t * (p : L2T) t = θk t * (q : L2T) t := by
    filter_upwards [hrel, hθk_ae, Lp.coeFn_star θ, Lp.coeFn_star ψ,
      hk_smir.ae_ne_zero, HardySpace.ae_ne_zero hp.ne_zero] with t ht hθkt hsθ hsψ hk0 hp0
    have hst := congrArg star ht
    rw [hsψ, hsθ, Pi.star_apply, Pi.star_apply, star_star, star_mul, star_mul, star_star,
      star_div₀, star_div₀, star_star, star_star, star_star] at hst
    have hψ_eq : ψ t = θk t * ((q : L2T) t / (p : L2T) t) := by
      rw [hθkt]
      calc ψ t = (q : L2T) t / (p : L2T) t * (k t / star (k t) * θ t) := hst
        _ = θ t * (k t / star (k t)) * ((q : L2T) t / (p : L2T) t) := by ring
    rw [hψ_eq, mul_assoc, div_mul_cancel₀ _ hp0]
  have hθk_inner : IsInnerMultiplier θk :=
    isInnerMultiplier_of_outer_mul_mem (p := toeplitz ψ p) hq hθk_norm (by
      rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hψ.mem_hardyMultiplierAlgebra]
      filter_upwards [hrel_star, Lp.multiplicationOperator_ae ψ (p : L2T)] with t h1 h2
      rw [h2, smul_eq_mul, h1])
  let u : LinfT := ψ * star θk
  have hu_norm : ∀ᵐ t ∂μT, ‖u t‖ = 1 := by
    filter_upwards [Lp.coeFn_mul ψ (star θk), Lp.coeFn_star θk, hψ.ae_norm_eq_one, hθk_norm]
      with t h1 h2 h3 h4
    rw [h1, Pi.mul_apply, h2, Pi.star_apply, norm_mul, norm_star, h3, h4, one_mul]
  have hu_inner : IsInnerMultiplier u :=
    isInnerMultiplier_of_outer_mul_mem (p := q) hp hu_norm (by
      filter_upwards [Lp.coeFn_mul ψ (star θk), Lp.coeFn_star θk, hrel_star, hθk_norm]
        with t h1 h2 h3 h4
      rw [h1, Pi.mul_apply, h2, Pi.star_apply]
      calc ψ t * star (θk t) * (p : L2T) t = star (θk t) * (ψ t * (p : L2T) t) := by ring
        _ = star (θk t) * (θk t * (q : L2T) t) := by rw [h3]
        _ = (star (θk t) * θk t) * (q : L2T) t := by ring
        _ = (q : L2T) t := by rw [star_mul_eq_one_of_norm_eq_one h4, one_mul])
  have hstar_u_mem : star u ∈ hardyMultiplierAlgebra :=
    mem_hardyMultiplierAlgebra_of_outer_mul_mem (p := p) hq (by
      filter_upwards [Lp.coeFn_star u, Lp.coeFn_mul ψ (star θk), Lp.coeFn_star θk,
        hrel_star, hψ.ae_norm_eq_one] with t h1 h2 h3 h4 h5
      rw [h1, Pi.star_apply, h2, Pi.mul_apply, h3, Pi.star_apply, star_mul, star_star]
      calc θk t * star (ψ t) * (q : L2T) t = star (ψ t) * (θk t * (q : L2T) t) := by ring
        _ = star (ψ t) * (ψ t * (p : L2T) t) := by rw [← h4]
        _ = (star (ψ t) * ψ t) * (p : L2T) t := by ring
        _ = (p : L2T) t := by rw [star_mul_eq_one_of_norm_eq_one h5, one_mul])
  obtain ⟨γ, hγ⟩ := exists_circle_smul_one_of_isInnerMultiplier_of_star_mem hu_inner hstar_u_mem
  have hψ_eq : ψ = (γ : ℂ) • θk := by
    have hmul : u * θk = ψ := Lp.ext <| by
      filter_upwards [Lp.coeFn_mul u θk, Lp.coeFn_mul ψ (star θk), Lp.coeFn_star θk,
        hθk_norm] with t h1 h2 h3 h4
      rw [h1, Pi.mul_apply, h2, Pi.mul_apply, h3, Pi.star_apply, mul_assoc,
        star_mul_eq_one_of_norm_eq_one h4, mul_one]
    rw [← hmul, hγ, smul_mul_assoc, one_mul]
  exact ⟨θk, hθk_ae, hθk_inner, ⟨γ, hψ_eq⟩, by rw [hψ_eq, modelSpace_smul_circle]⟩

end CamaraPartingtonAndCrofoot

end Hardy
