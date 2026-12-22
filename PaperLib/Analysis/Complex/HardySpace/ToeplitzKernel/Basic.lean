/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.ShiftConjugation

import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Smirnov Outer Division and Minimal Toeplitz Kernels on $H^2(\mathbb{T})$

This module develops Smirnov-class outer division, inner–outer factorization helpers, and the
Câmara–Partington theory of minimal Toeplitz kernels on `TauCeti.HardySpace` ($H^2(\mathbb{T})$
on `UnitAddCircle`),

## Main declarations

- **Smirnov-class outer division and inner–outer helpers**:
  `Hardy.fourierLp_neg_one_smul_star_mem_hardySubmodule_iff`,
  `Hardy.mem_hardySubmodule_orthogonal_iff_exists_hardySpace`,
  `Hardy.fourierCoeff_mul_hardySpace_eq_zero`,
  `Hardy.mem_hardySubmodule_of_outer_mul_fourierCoeff_eq_zero`,
  `Hardy.mem_hardySubmodule_of_outer_mul_mem_H1`,
  `Hardy.mem_hardySubmodule_of_outer_mul_eq_mul`,
  `Hardy.mem_hardyMultiplierAlgebra_of_outer_mul_mem`,
  `Hardy.isInnerMultiplier_of_outer_mul_mem`,
  `Hardy.exists_circle_smul_one_of_isInnerMultiplier_of_star_mem`,
  `Hardy.exists_inner_outer_factorization`,
  `Hardy.isOuterHardy_of_toeplitz_isOuterHardy`,
  `Hardy.isOuterHardy_of_mul_outer_eq_mul_outer`,
  `Hardy.IsOuterHardy.toeplitz`,
  `Hardy.isOuterHardy_of_isUnit_hardyMultiplierAlgebra`,
  `Hardy.mem_ker_toeplitz_of_toeplitz_inner_mem`.
- **Minimal Toeplitz kernels** (Câmara–Partington):
  `Hardy.memLp_minToeplitzSymbol`, `Hardy.minToeplitzSymbol`,
  `Hardy.minToeplitzSymbol_def`, `Hardy.coeFn_minToeplitzSymbol_ae`,
  `Hardy.ae_norm_minToeplitzSymbol_eq_one`, `Hardy.mem_ker_toeplitz_minToeplitzSymbol`,
  `Hardy.ker_toeplitz_minToeplitzSymbol_le`, `Hardy.minToeplitzKernel`,
  `Hardy.minToeplitzKernel_def`, `Hardy.mem_minToeplitzKernel_self`,
  `Hardy.minToeplitzKernel_le_ker_toeplitz`, `Hardy.isClosed_minToeplitzKernel`,
  `Hardy.minToeplitzKernel_zero`,
  `Hardy.minToeplitzKernel_eq_ker_toeplitz_minToeplitzSymbol`,
  `Hardy.ker_toeplitz_minToeplitzSymbol_eq_of_eq`,
  `Hardy.exists_unimodular_ker_toeplitz_eq_minToeplitzKernel`,
  `Hardy.minToeplitzKernel_hardyBasis_zero`.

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

/-! ### Private circle and `L^p` helpers -/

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

private lemma fourierLp_neg_one_smul_star_involution (v : L2T) :
    AddCircle.fourierLp (T := 1) ∞ (-1) • star (AddCircle.fourierLp (T :=
        1) ∞ (-1) • star v) = v := by
  apply Lp.ext
  filter_upwards [coeFn_fourierLp_smul (-1) (star (AddCircle.fourierLp (T := 1) ∞ (-1) • star v)),
    Lp.coeFn_star (AddCircle.fourierLp (T := 1) ∞ (-1) • star v),
    coeFn_fourierLp_smul (-1) (star v), Lp.coeFn_star v] with t h1 h2 h3 h4
  rw [h1, h2, Pi.star_apply, h3, h4, Pi.star_apply, star_mul, star_star, star_fourier_neg_one]
  calc AddCircle.fourier (T := 1) (-1) t * ((v : L2T) t * AddCircle.fourier (T := 1) 1 t)
      = (AddCircle.fourier (T := 1) (-1) t * AddCircle.fourier (T := 1) 1 t) * (v : L2T) t := by
        ring
    _ = (v : L2T) t := by rw [fourier_neg_mul_fourier, one_mul]

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
      smul_eq_mul, mul_one]

private lemma norm_star_div_self_le_one (z : ℂ) : ‖star z / z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hz)]

private lemma norm_star_div_self_eq_one {z : ℂ} (hz : z ≠ 0) : ‖star z / z‖ = 1 := by
  rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hz)]

private lemma ae_norm_le_norm_Linf (a : LinfT) : ∀ᵐ t ∂μT, ‖a t‖ ≤ ‖a‖ := by
  have ha : eLpNormEssSup (a : UnitAddCircle → ℂ) μT = eLpNorm (a : UnitAddCircle → ℂ) ∞ μT :=
    (eLpNorm_exponent_top (f := (a : UnitAddCircle → ℂ)) (μ := μT)
      (Lp.aestronglyMeasurable a)).symm
  have htop : eLpNormEssSup (a : UnitAddCircle → ℂ) μT ≠ ∞ := by
    rw [ha]; exact Lp.eLpNorm_ne_top a
  filter_upwards [ae_le_eLpNormEssSup (f := (a : UnitAddCircle → ℂ)) (μ := μT)] with t ht
  rw [Lp.norm_def, ← ha, ← toReal_eNorm]
  exact ENNReal.toReal_mono htop ht

/-! ### Smirnov-class outer division and inner–outer helpers -/

section SmirnovOuterDivision

/-- The antilinear involution `v ↦ e_{-1} • star v` maps `hardySubmoduleᗮ` into
`hardySubmodule` and vice versa. -/
theorem fourierLp_neg_one_smul_star_mem_hardySubmodule_iff
    (v : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (AddCircle.fourierLp (T := 1) ∞ (-1) • star v : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈
        hardySubmodule ↔ v ∈ hardySubmoduleᗮ := by
  rw [mem_hardySubmodule_iff, mem_hardySubmodule_orthogonal_iff]
  constructor
  · intro hv n
    have h0 := hv (-(n : ℤ) - 1) (by omega)
    rw [fourierCoeff_fourierLp_smul, Lp.fourierCoeff_star] at h0
    have hidx : -(-(n : ℤ) - 1 - -1) = (n : ℤ) := by omega
    rw [hidx, star_eq_zero] at h0
    exact h0
  · intro hv n hn
    rw [fourierCoeff_fourierLp_smul, Lp.fourierCoeff_star]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(n - -1))
    rw [hk, hv k, star_zero]

/-- An ambient $L^2(\mathbb{T})$ function belongs to $H^2(\mathbb{T})^\perp$ if and only if it has
the form $e_{-1} \overline{g}$ for some $g \in H^2(\mathbb{T})$. -/
theorem mem_hardySubmodule_orthogonal_iff_exists_hardySpace
    (v : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    v ∈ hardySubmoduleᗮ ↔
      ∃ g : HardySpace,
        v = AddCircle.fourierLp (T := 1) ∞ (-1) •
          star (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  constructor
  · intro hv
    refine ⟨⟨AddCircle.fourierLp (T := 1) ∞ (-1) • star v,
      (fourierLp_neg_one_smul_star_mem_hardySubmodule_iff v).mpr hv⟩, ?_⟩
    exact (fourierLp_neg_one_smul_star_involution v).symm
  · rintro ⟨g, rfl⟩
    rw [← fourierLp_neg_one_smul_star_mem_hardySubmodule_iff,
      fourierLp_neg_one_smul_star_involution]
    exact g.property

/-- Products of two functions in `TauCeti.HardySpace` have vanishing negative Fourier
coefficients. -/
theorem fourierCoeff_mul_hardySpace_eq_zero (g q : HardySpace) {n : ℤ} (hn : n < 0) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦
        (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t *
          (q : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) n = 0 := by
  have hsum := ((Lp.memLp (g : L2T)).hasSum_fourierCoeff_mul (Lp.memLp (q : L2T)) n).tsum_eq
  rw [show (fun t : UnitAddCircle ↦ (g : L2T) t * (q : L2T) t) =
      ⇑(g : L2T) * ⇑(q : L2T) from rfl, ← hsum,
    show (fun m : ℤ ↦ AddCircle.fourierCoeff (g : L2T) m *
        AddCircle.fourierCoeff (q : L2T) (n - m)) =
      fun _ ↦ (0 : ℂ) from funext fun m ↦ by
        by_cases hm : m < 0
        · rw [HardySpace.fourierCoeff_eq_zero g hm, zero_mul]
        · rw [HardySpace.fourierCoeff_eq_zero q (by omega), mul_zero],
    tsum_zero]

/-- **Smirnov-class outer division on $H^2(\mathbb{T})$ (Fourier coefficient form).** If
$O \in H^2(\mathbb{T})$ is outer and $r \in L^2(\mathbb{T})$ satisfies
$\widehat{r O}(n) = 0$ for all $n < 0$, then $r \in H^2(\mathbb{T})$. -/
theorem mem_hardySubmodule_of_outer_mul_fourierCoeff_eq_zero
    {O : HardySpace} (hO : IsOuterHardy O)
    {r : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hr : ∀ n : ℤ, n < 0 →
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦
        r t * (O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) n = 0) :
    r ∈ hardySubmodule := by
  rw [mem_hardySubmodule_iff]
  intro n hn
  let u : L2T := AddCircle.fourierLp (T := 1) ∞ n • star r
  let Λ : HardySpace →L[ℂ] ℂ := (innerSL ℂ u).comp hardySubmodule.subtypeL
  have hΛ_apply (x : HardySpace) :
      Λ x = ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) (-n) t * r t * (x : L2T) t ∂μT := by
    change ⟪u, (x : L2T)⟫_ℂ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp_smul n (star r), Lp.coeFn_star r] with t h1 h2
    rw [RCLike.inner_apply, h1, h2, Pi.star_apply, map_mul, ← RCLike.star_def, star_star,
      RCLike.star_def, AddCircle.fourier_neg]
    ring
  have hspan : Submodule.span ℂ (Set.range fun k : ℕ ↦ (hardyShift ^ k) O) ≤ Λ.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change Λ ((hardyShift ^ k) O) = 0
    rw [hΛ_apply, hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply]
    have hzero := hr (n - (k : ℤ)) (by omega)
    rw [AddCircle.fourierCoeff] at hzero
    refine (integral_congr_ae ?_).trans hzero
    filter_upwards [coeFn_fourierLp_smul (k : ℤ) (O : L2T)] with t ht
    rw [ht, smul_eq_mul]
    have hfour : AddCircle.fourier (T := 1) (-n) t * AddCircle.fourier (T := 1) (k : ℤ) t =
        AddCircle.fourier (T := 1) (-(n - (k : ℤ))) t := by
      rw [← AddCircle.fourier_add, show -n + (k : ℤ) = -(n - (k : ℤ)) by omega]
    calc AddCircle.fourier (T := 1) (-n) t * r t * (AddCircle.fourier (T :=
        1) (k : ℤ) t * (O : L2T) t)
        = (AddCircle.fourier (T := 1) (-n) t * AddCircle.fourier (T :=
            1) (k : ℤ) t) * (r t * (O : L2T) t) := by ring
      _ = AddCircle.fourier (T := 1) (-(n - (k : ℤ))) t * (r t * (O : L2T) t) := by rw [hfour]
  have htop : (⊤ : Submodule ℂ HardySpace) ≤ Λ.ker := by
    rw [← (isOuterHardy_iff.mp hO).2]
    exact Submodule.topologicalClosure_minimal _ hspan Λ.isClosed_ker
  have h0 : Λ (hardyBasis 0) = 0 := htop Submodule.mem_top
  rw [hΛ_apply] at h0
  rw [AddCircle.fourierCoeff]
  refine (integral_congr_ae ?_).trans h0
  filter_upwards [AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht
  rw [coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, ht, AddCircle.fourier_zero,
    smul_eq_mul, mul_one]

/-- **Smirnov-class outer division on $H^2(\mathbb{T})$ (integral form).** If
$O \in H^2(\mathbb{T})$ is outer and $r \in L^2(\mathbb{T})$ satisfies
$\int_{\mathbb{T}} e_{-n}(t)\,r(t)\,O(t)\,dm(t) = 0$ for all $n < 0$, then
$r \in H^2(\mathbb{T})$. -/
theorem mem_hardySubmodule_of_outer_mul_mem_H1
    {O : HardySpace} (hO : IsOuterHardy O)
    {r : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hr : ∀ n : ℤ, n < 0 →
      ∫ t : UnitAddCircle,
        AddCircle.fourier (T := 1) (-n) t *
          (r t * (O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
        ∂AddCircle.haarAddCircle = 0) :
    r ∈ hardySubmodule :=
  mem_hardySubmodule_of_outer_mul_fourierCoeff_eq_zero hO fun n hn ↦ by
    simpa only [AddCircle.fourierCoeff, smul_eq_mul] using hr n hn

/-- **Smirnov-class outer division on $H^2(\mathbb{T})$ (product form).** If
$O \in H^2(\mathbb{T})$ is outer and $r \in L^2(\mathbb{T})$ satisfies $r O = g q$ almost
everywhere for some $g, q \in H^2(\mathbb{T})$, then $r \in H^2(\mathbb{T})$. -/
theorem mem_hardySubmodule_of_outer_mul_eq_mul
    {O g q : HardySpace} (hO : IsOuterHardy O)
    {r : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (heq : ∀ᵐ t ∂AddCircle.haarAddCircle,
      r t * (O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
        (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t *
          (q : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) :
    r ∈ hardySubmodule :=
  mem_hardySubmodule_of_outer_mul_fourierCoeff_eq_zero hO fun n hn ↦ by
    rw [AddCircle.fourierCoeff_congr_ae heq]
    exact fourierCoeff_mul_hardySpace_eq_zero g q hn

/-- **$L^\infty$ Smirnov outer division.** If $h \in L^\infty(\mathbb{T})$ and $p, q \in H^2$
with $q$ outer satisfy $h q = p$ almost everywhere, then $h \in H^\infty(\mathbb{T})$. -/
theorem mem_hardyMultiplierAlgebra_of_outer_mul_mem
    {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {p q : HardySpace} (hq : IsOuterHardy q)
    (heq : ∀ᵐ t ∂AddCircle.haarAddCircle,
      h t * (q : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
        (p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) :
    h ∈ hardyMultiplierAlgebra := by
  have hmem2 : MemLp (h : UnitAddCircle → ℂ) 2 μT := (Lp.memLp h).mono_exponent le_top
  let h2 : L2T := hmem2.toLp h
  have hh2_mem : h2 ∈ hardySubmodule :=
    mem_hardySubmodule_of_outer_mul_eq_mul (g := p) (q := hardyBasis 0) hq (by
      filter_upwards [hmem2.coeFn_toLp, heq, AddCircle.coeFn_fourierLp (T :=
          1) 2 0] with t ht1 ht2 h0
      rw [ht1, ht2, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0,
          AddCircle.fourier_zero, mul_one])
  rw [mem_hardyMultiplierAlgebra_iff]
  intro n hn
  rw [← AddCircle.fourierCoeff_congr_ae hmem2.coeFn_toLp]
  exact (mem_hardySubmodule_iff h2).mp hh2_mem n hn

/-- **$L^\infty$ Smirnov inner criterion.** A unimodular $h \in L^\infty(\mathbb{T})$ mapping an
outer Hardy function $q$ into $H^2(\mathbb{T})$ is an inner multiplier. -/
theorem isInnerMultiplier_of_outer_mul_mem
    {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {p q : HardySpace} (hq : IsOuterHardy q)
    (hnorm : ∀ᵐ t ∂AddCircle.haarAddCircle, ‖h t‖ = 1)
    (heq : ∀ᵐ t ∂AddCircle.haarAddCircle,
      h t * (q : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
        (p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) :
    IsInnerMultiplier h :=
  isInnerMultiplier_iff.mpr ⟨mem_hardyMultiplierAlgebra_of_outer_mul_mem hq heq, hnorm⟩

/-- An inner multiplier whose complex conjugate also lies in $H^\infty(\mathbb{T})$ is a
unimodular constant. -/
theorem exists_circle_smul_one_of_isInnerMultiplier_of_star_mem
    {I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hI : IsInnerMultiplier I) (hstar : star I ∈ hardyMultiplierAlgebra) :
    ∃ γ : Circle, I = (γ : ℂ) • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := by
  let c : ℂ := AddCircle.fourierCoeff I 0
  have hfc (n : ℤ) : AddCircle.fourierCoeff (fun t ↦ I t - c) n = 0 := by
    have hintI : Integrable (I : UnitAddCircle → ℂ) μT := (Lp.memLp I).integrable le_top
    have hintc : Integrable (fun _ : UnitAddCircle ↦ c) μT := integrable_const c
    have hsub : AddCircle.fourierCoeff (fun t ↦ I t - c) n =
        AddCircle.fourierCoeff (I : UnitAddCircle →
            ℂ) n - AddCircle.fourierCoeff (fun _ : UnitAddCircle ↦ c) n := by
      simp only [AddCircle.fourierCoeff, smul_sub]
      exact integral_sub (hintI.fourier_smul (-n)) (hintc.fourier_smul (-n))
    have hc_coeff : AddCircle.fourierCoeff (fun _ : UnitAddCircle ↦ c) n = if n =
        0 then c else 0 := by
      have hconst : (fun _ : UnitAddCircle ↦ c) = fun t ↦ c * AddCircle.fourier (T := 1) 0 t := by
        funext t; simp
      rw [hconst, AddCircle.fourierCoeff]
      have hmul : (∫ t : UnitAddCircle, AddCircle.fourier (T :=
          1) (-n) t • (c * AddCircle.fourier (T := 1) 0 t) ∂μT) =
          c * AddCircle.fourierCoeff (AddCircle.fourier (T := 1) 0) n := by
        rw [AddCircle.fourierCoeff, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp only [smul_eq_mul]; ring
      rw [hmul, congrFun (AddCircle.fourierCoeff_fourier (T := 1) 0) n, Pi.single_apply]
      split_ifs <;> simp
    rw [hsub, hc_coeff]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [(mem_hardyMultiplierAlgebra_iff I).mp hI.mem_hardyMultiplierAlgebra n hn,
        ite_eq_right hn.ne, sub_zero]
    · simp [c]
    · have hs := (mem_hardyMultiplierAlgebra_iff (star I)).mp hstar (-n) (by omega)
      rw [Lp.fourierCoeff_star, neg_neg, star_eq_zero] at hs
      rw [hs, ite_eq_right hn.ne', sub_zero]
  have hae : (I : UnitAddCircle → ℂ) =ᵐ[μT] fun _ ↦ c := by
    have hint : Integrable (fun t : UnitAddCircle ↦ I t - c) μT :=
      ((Lp.memLp I).integrable le_top).sub (integrable_const c)
    filter_upwards [hint.ae_eq_zero_of_forall_fourierCoeff_eq_zero hfc] with t ht
    exact sub_eq_zero.mp ht
  have hc_norm : ‖c‖ = 1 := by
    obtain ⟨t, ht1, ht2⟩ := (hae.and hI.ae_norm_eq_one).exists
    dsimp only at ht1
    rw [← ht1, ht2]
  refine ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩, Lp.ext ?_⟩
  filter_upwards [hae, Lp.coeFn_smul c (1 : LinfT), Lp.coeFn_one (E := ℂ) (μ := μT)]
    with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, Pi.one_apply, smul_eq_mul, mul_one]

/-- Every nonzero Hardy function admits an inner–outer factorization $f = T_I O$ with $I$ inner
and $O$ outer. -/
theorem exists_inner_outer_factorization {f : HardySpace} (hf : f ≠ 0) :
    ∃ (I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (O : HardySpace),
      IsInnerMultiplier I ∧ IsOuterHardy O ∧ f = toeplitz I O := by
  obtain ⟨b, s, O, hb, hs, hO, hfac⟩ := exists_canonical_factorization hf
  refine ⟨b * s, O, hb.isInnerMultiplier.mul hs.isInnerMultiplier, hO, ?_⟩
  rw [hfac, ← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic b s
      ((mem_hardyMultiplierAlgebra_iff s).mp hs.isInnerMultiplier.mem_hardyMultiplierAlgebra)]

/-- If $I$ is inner and $T_I w$ is outer, then $I$ is a unimodular constant and $w$ is outer. -/
theorem isOuterHardy_of_toeplitz_isOuterHardy
    {I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {w : HardySpace}
    (hI : IsInnerMultiplier I) (hIw : IsOuterHardy (toeplitz I w)) :
    (∃ γ : Circle, I = (γ : ℂ) • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) ∧
      IsOuterHardy w := by
  have htop : (⊤ : Submodule ℂ HardySpace) ≤ (toeplitz I).range := by
    rw [← (isOuterHardy_iff.mp hIw).2]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_range_toeplitz_of_isInnerMultiplier hI)
    rintro _ ⟨n, rfl⟩
    refine ⟨(hardyShift ^ n) w, ?_⟩
    change toeplitz I ((hardyShift ^ n) w) = (hardyShift ^ n) (toeplitz I w)
    have hcomm : toeplitz I ∘L toeplitz (AddCircle.fourierLp (T := 1) ∞ (n : ℤ)) =
        toeplitz (AddCircle.fourierLp (T := 1) ∞ (n : ℤ)) ∘L toeplitz I := by
      rw [toeplitz_comp_of_analytic I (AddCircle.fourierLp (T := 1) ∞ (n : ℤ))
          ((mem_hardyMultiplierAlgebra_iff _).mp
            ((fourierLp_mem_hardyMultiplierAlgebra_iff n).mpr (Int.natCast_nonneg n))),
        mul_comm,
        ← toeplitz_comp_of_analytic (AddCircle.fourierLp (T := 1) ∞ (n : ℤ)) I
          ((mem_hardyMultiplierAlgebra_iff I).mp hI.mem_hardyMultiplierAlgebra)]
    rw [hardyShift_pow]
    exact DFunLike.congr_fun hcomm w
  obtain ⟨u, hu⟩ : hardyBasis 0 ∈ (toeplitz I).range := htop Submodule.mem_top
  change toeplitz I u = hardyBasis 0 at hu
  have hstar_mem : star I ∈ hardyMultiplierAlgebra :=
    mem_hardyMultiplierAlgebra_of_outer_mul_mem (p := u) isOuterHardy_hardyBasis_zero (by
      have hcoe := congrArg (fun g : HardySpace ↦ (g : L2T)) hu
      rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI.mem_hardyMultiplierAlgebra] at hcoe
      filter_upwards [Lp.multiplicationOperator_ae I (u : L2T),
        Lp.coeFn_star I, hI.ae_norm_eq_one, AddCircle.coeFn_fourierLp (T :=
            1) 2 0] with t h1 h2 h3 h0
      have ht : I t * (u : L2T) t = 1 := by
        have hpt := congrFun (congrArg (fun g : L2T ↦ (g : UnitAddCircle → ℂ)) hcoe) t
        rw [h1, smul_eq_mul, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0,
          AddCircle.fourier_zero] at hpt
        exact hpt
      rw [h2, Pi.star_apply, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0,
          AddCircle.fourier_zero,
        mul_one]
      calc star (I t) = star (I t) * (I t * (u : L2T) t) := by rw [ht, mul_one]
        _ = (star (I t) * I t) * (u : L2T) t := by ring
        _ = (u : L2T) t := by rw [star_mul_eq_one_of_norm_eq_one h3, one_mul])
  obtain ⟨γ, rfl⟩ := exists_circle_smul_one_of_isInnerMultiplier_of_star_mem hI hstar_mem
  refine ⟨⟨γ, rfl⟩, ?_⟩
  have hscal : toeplitz ((γ : ℂ) • (1 : LinfT)) w = (γ : ℂ) • w := by
    rw [show ((γ : ℂ) • (1 : LinfT)) = algebraMap ℂ LinfT (γ : ℂ) from
      (Algebra.algebraMap_eq_smul_one (γ : ℂ)).symm, toeplitz_algebraMap]
    rfl
  rw [hscal] at hIw
  have hw : w = ((γ : ℂ)⁻¹) • ((γ : ℂ) • w) := by
    rw [smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero γ), one_smul]
  rw [hw]
  exact hIw.smul (inv_ne_zero (Circle.coe_ne_zero γ))

/-- **Outer stability under products.** If $p, O_0, w, O_F \in H^2(\mathbb{T})$ with $w$ and
$O_F$ outer satisfy $p O_0 = w O_F$ almost everywhere, then $p$ is outer. -/
theorem isOuterHardy_of_mul_outer_eq_mul_outer
    {p O₀ w O_F : HardySpace} (hw : IsOuterHardy w) (hOF : IsOuterHardy O_F)
    (heq : ∀ᵐ t ∂AddCircle.haarAddCircle,
      (p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t *
          (O₀ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
        (w : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t *
          (O_F : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) :
    IsOuterHardy p := by
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h0 : ∀ᵐ t ∂μT, (w : L2T) t * (O_F : L2T) t = 0 := by
      filter_upwards [heq, Lp.coeFn_zero ℂ 2 μT] with t ht hzero
      rw [hp0, Submodule.coe_zero, hzero, Pi.zero_apply, zero_mul] at ht
      exact ht.symm
    obtain ⟨t, ht0, hwt, hOFt⟩ :=
      (h0.and ((HardySpace.ae_ne_zero hw.ne_zero).and (HardySpace.ae_ne_zero hOF.ne_zero))).exists
    exact mul_ne_zero hwt hOFt ht0
  obtain ⟨Ip, Op, hIp, hOp, hp_fac⟩ := exists_inner_outer_factorization hp_ne
  have hp_ae : ((p : HardySpace) : L2T) =ᵐ[μT] fun t ↦ Ip t * (Op : L2T) t := by
    rw [hp_fac, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hIp.mem_hardyMultiplierAlgebra]
    exact (Lp.multiplicationOperator_ae Ip (Op : L2T)).mono fun _ ht ↦ ht.trans (smul_eq_mul _ _)
  let u : L2T := star Ip • (w : L2T)
  have hu_mem : u ∈ hardySubmodule :=
    mem_hardySubmodule_of_outer_mul_eq_mul (g := Op) (q := O₀) hOF (by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (star Ip) (w : L2T), Lp.coeFn_star Ip,
        hIp.ae_norm_eq_one, hp_ae, heq] with t h1 h2 h3 h4 h5
      rw [h1, Pi.smul_apply', h2, Pi.star_apply, smul_eq_mul, mul_assoc, ← h5, h4]
      calc star (Ip t) * (Ip t * (Op : L2T) t * (O₀ : L2T) t)
          = (star (Ip t) * Ip t) * ((Op : L2T) t * (O₀ : L2T) t) := by ring
        _ = (Op : L2T) t * (O₀ : L2T) t := by
            rw [star_mul_eq_one_of_norm_eq_one h3, one_mul])
  have hstar_mem : star Ip ∈ hardyMultiplierAlgebra :=
    mem_hardyMultiplierAlgebra_of_outer_mul_mem (p := ⟨u, hu_mem⟩) hw (by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (star Ip) (w : L2T)] with t ht
      exact (ht.trans (smul_eq_mul _ _)).symm)
  obtain ⟨γ, hγ⟩ := exists_circle_smul_one_of_isInnerMultiplier_of_star_mem hIp hstar_mem
  rw [hp_fac, hγ, show ((γ : ℂ) • (1 : LinfT)) = algebraMap ℂ LinfT (γ : ℂ) from
    (Algebra.algebraMap_eq_smul_one (γ : ℂ)).symm, toeplitz_algebraMap]
  exact hOp.smul (Circle.coe_ne_zero γ)

/-- Multiplying an outer Hardy function by an outer $H^\infty(\mathbb{T})$ multiplier yields an
outer Hardy function. -/
theorem IsOuterHardy.toeplitz
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra)
    (ha_outer : IsOuterHardy (toeplitz a (hardyBasis 0)))
    {O : HardySpace} (hO : IsOuterHardy O) :
    IsOuterHardy (toeplitz a O) := by
  refine isOuterHardy_of_mul_outer_eq_mul_outer (O₀ := hardyBasis 0) ha_outer hO ?_
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a (O : L2T), coe_toeplitz_hardyBasis_zero_ae ha,
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t h1 h2 h0
  rw [h1, h2, smul_eq_mul, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0,
      AddCircle.fourier_zero,
    mul_one]

/-- Every invertible element of `TauCeti.hardyMultiplierAlgebra` defines an outer Hardy function. -/
theorem isOuterHardy_of_isUnit_hardyMultiplierAlgebra
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ hardyMultiplierAlgebra) (hb : b ∈ hardyMultiplierAlgebra) (hab : a * b = 1) :
    IsOuterHardy (toeplitz a (hardyBasis 0)) := by
  refine isOuterHardy_of_mul_outer_eq_mul_outer (O₀ := toeplitz b (hardyBasis 0))
    isOuterHardy_hardyBasis_zero isOuterHardy_hardyBasis_zero ?_
  have h1 : ∀ᵐ t ∂μT, a t * b t = 1 := by
    filter_upwards [Lp.coeFn_mul a b, Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul hone
    have hpt := congrFun (congrArg (fun g : LinfT ↦ (g : UnitAddCircle → ℂ)) hab) t
    rw [hmul, Pi.mul_apply, hone, Pi.one_apply] at hpt
    exact hpt
  filter_upwards [coe_toeplitz_hardyBasis_zero_ae ha, coe_toeplitz_hardyBasis_zero_ae hb,
    h1, AddCircle.coeFn_fourierLp (T := 1) 2 0] with t hta htb ht1 h0
  rw [hta, htb, ht1, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0,
      AddCircle.fourier_zero, mul_one]

/-- **Divisibility of Toeplitz kernels by inner factors.** If $I$ is inner and
$T_I f \in \ker T_h$, then $f \in \ker T_h$. -/
theorem mem_ker_toeplitz_of_toeplitz_inner_mem
    {h I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hI : IsInnerMultiplier I) {f : HardySpace}
    (hf : toeplitz I f ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)) :
    f ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) := by
  change toeplitz h f = 0
  rw [toeplitz_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro x hx
  have hIf : h • (toeplitz I f : L2T) ∈ hardySubmoduleᗮ :=
    (toeplitz_apply_eq_zero_iff h (toeplitz I f)).mp hf
  have hIx : (toeplitz I ⟨x, hx⟩ : L2T) ∈ hardySubmodule := (toeplitz I ⟨x, hx⟩).property
  have hzero := (Submodule.mem_orthogonal hardySubmodule _).mp hIf _ hIx
  refine Eq.trans ?_ hzero
  rw [L2.inner_def, L2.inner_def,
    coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI.mem_hardyMultiplierAlgebra,
    coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI.mem_hardyMultiplierAlgebra]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) h (f : L2T),
    Lp.coeFn_lpSMul (r := 2) h (Lp.multiplicationOperator I (f : L2T)),
    Lp.multiplicationOperator_ae I (f : L2T), Lp.multiplicationOperator_ae I x,
    hI.ae_norm_eq_one] with t h1 h2 h3 h4 h5
  rw [h1, h2, Pi.smul_apply', Pi.smul_apply', h3, h4, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply, map_mul, ← RCLike.star_def]
  calc h t * (f : L2T) t * star (x t)
      = (I t * star (I t)) * (h t * (f : L2T) t * star (x t)) := by
          rw [mul_star_eq_one_of_norm_eq_one h5, one_mul]
    _ = h t * (I t * (f : L2T) t) * (star (I t) * star (x t)) := by ring

end SmirnovOuterDivision

/-! ### Minimal Toeplitz kernels -/

section MinimalToeplitzKernel

/-- Measurability and essential boundedness of the minimal Toeplitz symbol expression
$t \mapsto e_{-1}(t)\,\overline{I(t)}\,\overline{O(t)}/O(t)$. -/
theorem memLp_minToeplitzSymbol
    (I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (O : HardySpace) :
    MemLp (fun t : UnitAddCircle ↦
        AddCircle.fourier (T := 1) (-1) t * star (I t) *
          (star ((O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) /
            (O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t))
      ∞ (AddCircle.haarAddCircle (T := 1)) := by
  have hmeas : AEStronglyMeasurable
      (fun t : UnitAddCircle ↦ AddCircle.fourier (T := 1) (-1) t * star (I t) *
        (star ((O : L2T) t) / (O : L2T) t)) μT :=
    (((AddCircle.fourier (T := 1) (-1)).continuous.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable I).star).mul
      ((Lp.aestronglyMeasurable (O : L2T)).star.aemeasurable.div
        (Lp.aestronglyMeasurable (O : L2T)).aemeasurable).aestronglyMeasurable)
  refine memLp_top_of_bound hmeas ‖I‖ ?_
  filter_upwards [ae_norm_le_norm_Linf I] with t hIt
  rw [norm_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, norm_star]
  exact (mul_le_mul_of_nonneg_left (norm_star_div_self_le_one _) (norm_nonneg _)).trans
    (by rwa [mul_one])

/-- The minimal Toeplitz symbol $\bar{z}\,\bar{I}\,\bar{O}/O \in L^\infty(\mathbb{T})$ attached
to an inner multiplier $I$ and outer function $O \in H^2(\mathbb{T})$. -/
def minToeplitzSymbol
    (I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (O : HardySpace) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (memLp_minToeplitzSymbol I O).toLp
    (fun t : UnitAddCircle ↦
      AddCircle.fourier (T := 1) (-1) t * star (I t) *
        (star ((O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) /
          (O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t))

/-- Explicit `MemLp.toLp` definition of `Hardy.minToeplitzSymbol`. -/
theorem minToeplitzSymbol_def
    (I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (O : HardySpace) :
    minToeplitzSymbol I O =
      (memLp_minToeplitzSymbol I O).toLp
        (fun t : UnitAddCircle ↦
          AddCircle.fourier (T := 1) (-1) t * star (I t) *
            (star ((O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) /
              (O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)) :=
  (rfl)

/-- Almost-everywhere boundary formula for `Hardy.minToeplitzSymbol`. -/
theorem coeFn_minToeplitzSymbol_ae
    (I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (O : HardySpace) :
    (minToeplitzSymbol I O : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t ↦ AddCircle.fourier (T := 1) (-1) t * star (I t) *
        (star ((O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) /
          (O : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) :=
  (memLp_minToeplitzSymbol I O).coeFn_toLp

/-- For an inner multiplier $I$ and nonzero $O \in H^2(\mathbb{T})$, `Hardy.minToeplitzSymbol`
is unimodular almost everywhere. -/
theorem ae_norm_minToeplitzSymbol_eq_one
    {I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {O : HardySpace}
    (hI : IsInnerMultiplier I) (hO : O ≠ 0) :
    ∀ᵐ t ∂AddCircle.haarAddCircle, ‖minToeplitzSymbol I O t‖ = 1 := by
  filter_upwards [coeFn_minToeplitzSymbol_ae I O, hI.ae_norm_eq_one,
    HardySpace.ae_ne_zero hO] with t ht hIt hOt
  rw [ht, norm_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul, norm_star, hIt,
      one_mul,
    norm_star_div_self_eq_one hOt]

/-- For an inner multiplier $I$ and nonzero $O \in H^2(\mathbb{T})$, the function $f = T_I O$
belongs to the kernel of $T_{\mathrm{minToeplitzSymbol}\,I\,O}$. -/
theorem mem_ker_toeplitz_minToeplitzSymbol
    {I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {O : HardySpace}
    (hI : IsInnerMultiplier I) (hO : O ≠ 0) :
    toeplitz I O ∈
      LinearMap.ker (toeplitz (minToeplitzSymbol I O) : HardySpace →ₗ[ℂ] HardySpace) := by
  change toeplitz (minToeplitzSymbol I O) (toeplitz I O) = 0
  rw [toeplitz_apply_eq_zero_iff, mem_hardySubmodule_orthogonal_iff_exists_hardySpace]
  refine ⟨O, Lp.ext ?_⟩
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI.mem_hardyMultiplierAlgebra]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (minToeplitzSymbol I O)
      (Lp.multiplicationOperator I (O : L2T)),
    Lp.multiplicationOperator_ae I (O : L2T), coeFn_minToeplitzSymbol_ae I O,
    coeFn_fourierLp_smul (-1) (star (O : L2T)), Lp.coeFn_star (O : L2T),
    hI.ae_norm_eq_one, HardySpace.ae_ne_zero hO] with t h1 h2 h3 h4 h5 hI1 hO0
  rw [h1, Pi.smul_apply', h2, h3, h4, h5, Pi.star_apply, smul_eq_mul, smul_eq_mul]
  calc AddCircle.fourier (T := 1) (-1) t * star (I t) * (star ((O : L2T) t) / (O : L2T) t) *
        (I t * (O : L2T) t)
      = AddCircle.fourier (T := 1) (-1) t * (star (I t) * I t) *
          (star ((O : L2T) t) / (O : L2T) t * (O : L2T) t) := by ring
    _ = AddCircle.fourier (T := 1) (-1) t * star ((O : L2T) t) := by
          rw [star_mul_eq_one_of_norm_eq_one hI1, mul_one, div_mul_cancel₀ _ hO0]

/-- **Minimality of the minimal Toeplitz kernel** (Câmara–Partington): if $f = T_I O$ with $I$
inner and $O$ outer lies in $\ker T_h$ for some $h \in L^\infty(\mathbb{T})$, then
$\ker T_{\bar{z}\bar{I}\bar{O}/O} \subseteq \ker T_h$. -/
theorem ker_toeplitz_minToeplitzSymbol_le
    {h I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {O : HardySpace}
    (hI : IsInnerMultiplier I) (hO : IsOuterHardy O)
    (hf : toeplitz I O ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)) :
    LinearMap.ker (toeplitz (minToeplitzSymbol I O) : HardySpace →ₗ[ℂ] HardySpace) ≤
      LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) := by
  obtain ⟨g, hg⟩ := (mem_hardySubmodule_orthogonal_iff_exists_hardySpace _).mp
    ((toeplitz_apply_eq_zero_iff h (toeplitz I O)).mp hf)
  have hg_ae : ∀ᵐ t ∂μT,
      h t * (I t * (O : L2T) t) = AddCircle.fourier (T := 1) (-1) t * star ((g : L2T) t) := by
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI.mem_hardyMultiplierAlgebra] at hg
    filter_upwards [Lp.coeFn_lpSMul (r := 2) h (Lp.multiplicationOperator I (O : L2T)),
      Lp.multiplicationOperator_ae I (O : L2T),
      coeFn_fourierLp_smul (-1) (star (g : L2T)), Lp.coeFn_star (g : L2T)] with t h1 h2 h3 h4
    have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hg) t
    rwa [h1, Pi.smul_apply', h2, smul_eq_mul, smul_eq_mul, h3, h4, Pi.star_apply] at hpt
  intro k hk
  obtain ⟨q, hq⟩ := (mem_hardySubmodule_orthogonal_iff_exists_hardySpace _).mp
    ((toeplitz_apply_eq_zero_iff (minToeplitzSymbol I O) k).mp hk)
  have hq_ae : ∀ᵐ t ∂μT,
      star (I t) * (star ((O : L2T) t) / (O : L2T) t) * (k : L2T) t = star ((q : L2T) t) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (minToeplitzSymbol I O) (k : L2T),
      coeFn_minToeplitzSymbol_ae I O, coeFn_fourierLp_smul (-1) (star (q : L2T)),
      Lp.coeFn_star (q : L2T)] with t h1 h2 h3 h4
    have hpt := congrFun (congrArg (fun x : L2T ↦ (x : UnitAddCircle → ℂ)) hq) t
    rw [h1, Pi.smul_apply', h2, smul_eq_mul, h3, h4, Pi.star_apply] at hpt
    have hmul : AddCircle.fourier (T := 1) (-1) t *
        (star (I t) * (star ((O : L2T) t) / (O : L2T) t) * (k : L2T) t) =
        AddCircle.fourier (T := 1) (-1) t * star ((q : L2T) t) := by
      calc _ = AddCircle.fourier (T := 1) (-1) t * star (I t) * (star ((O : L2T) t) / (O : L2T) t) *
            (k : L2T) t := by ring
        _ = _ := hpt
    exact mul_left_cancel₀ (fourier_apply_ne_zero (-1) t) hmul
  change toeplitz h k = 0
  rw [toeplitz_apply_eq_zero_iff, ← fourierLp_neg_one_smul_star_mem_hardySubmodule_iff]
  refine mem_hardySubmodule_of_outer_mul_eq_mul (g := g) (q := q) hO ?_
  filter_upwards [coeFn_fourierLp_smul (-1) (star (h • (k : L2T))),
    Lp.coeFn_star (h • (k : L2T)), Lp.coeFn_lpSMul (r := 2) h (k : L2T),
    hg_ae, hq_ae, hI.ae_norm_eq_one, HardySpace.ae_ne_zero hO.ne_zero]
    with t h1 h2 h3 hgt hqt hI1 hO0
  rw [h1, h2, Pi.star_apply, h3, Pi.smul_apply', smul_eq_mul]
  have hg_star : (g : L2T) t =
      AddCircle.fourier (T := 1) (-1) t * star (h t) * star (I t) * star ((O : L2T) t) := by
    have hst := congrArg star hgt
    simp only [star_mul, star_star, star_fourier_neg_one] at hst
    calc (g : L2T) t = AddCircle.fourier (T :=
        1) (-1) t * ((g : L2T) t * AddCircle.fourier (T := 1) 1 t) := by
          calc (g : L2T) t = (AddCircle.fourier (T := 1) (-1) t * AddCircle.fourier (T :=
              1) 1 t) * (g : L2T) t := by
                rw [fourier_neg_mul_fourier, one_mul]
            _ = AddCircle.fourier (T := 1) (-1) t * ((g : L2T) t * AddCircle.fourier (T :=
                1) 1 t) := by ring
      _ = AddCircle.fourier (T := 1) (-1) t * (star ((O : L2T) t) * star (I t) * star (h t)) := by
          rw [← hst]
      _ = AddCircle.fourier (T := 1) (-1) t * star (h t) * star (I t) * star ((O : L2T) t) := by
          ring
  have hq_star : (q : L2T) t * star ((O : L2T) t) = I t * (O : L2T) t * star ((k : L2T) t) := by
    have hmul :
        star (I t) * star ((O : L2T) t) * (k : L2T) t = star ((q : L2T) t) * (O : L2T) t := by
      calc star (I t) * star ((O : L2T) t) * (k : L2T) t
          = star (I t) * (star ((O : L2T) t) / (O : L2T) t * (O : L2T) t) * (k : L2T) t := by
              rw [div_mul_cancel₀ _ hO0]
        _ = (star (I t) * (star ((O : L2T) t) / (O : L2T) t) * (k : L2T) t) * (O : L2T) t := by
              ring
        _ = star ((q : L2T) t) * (O : L2T) t := by rw [hqt]
    have hst := congrArg star hmul
    simp only [star_mul, star_star] at hst
    linear_combination -hst
  have hOstar0 : star ((O : L2T) t) ≠ 0 := star_ne_zero.mpr hO0
  refine mul_right_cancel₀ hOstar0 ?_
  calc AddCircle.fourier (T :=
      1) (-1) t * star (h t * (k : L2T) t) * (O : L2T) t * star ((O : L2T) t)
      = AddCircle.fourier (T := 1) (-1) t * star (h t) * (star (I t) * I t) *
          star ((O : L2T) t) * (O : L2T) t * star ((k : L2T) t) := by
          rw [star_mul_eq_one_of_norm_eq_one hI1, star_mul]; ring
    _ = (AddCircle.fourier (T := 1) (-1) t * star (h t) * star (I t) * star ((O : L2T) t)) *
          (I t * (O : L2T) t * star ((k : L2T) t)) := by ring
    _ = (g : L2T) t * ((q : L2T) t * star ((O : L2T) t)) := by rw [← hg_star, ← hq_star]
    _ = (g : L2T) t * (q : L2T) t * star ((O : L2T) t) := by ring

/-- The *minimal Toeplitz kernel* $K_{\min}(f)$ containing $f \in H^2(\mathbb{T})$, defined as the
intersection of all Toeplitz kernels $\ker T_h$ ($h \in L^\infty(\mathbb{T})$) containing $f$. -/
def minToeplitzKernel (f : HardySpace) : Submodule ℂ HardySpace :=
  ⨅ (h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (_ : f ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)),
    LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)

/-- Explicit definitional equation for `Hardy.minToeplitzKernel`. -/
theorem minToeplitzKernel_def (f : HardySpace) :
    minToeplitzKernel f =
      ⨅ (h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
        (_ : f ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)),
        LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) :=
  (rfl)

/-- Every Hardy function belongs to its own minimal Toeplitz kernel. -/
theorem mem_minToeplitzKernel_self (f : HardySpace) : f ∈ minToeplitzKernel f := by
  rw [minToeplitzKernel_def, Submodule.mem_iInf]
  intro h
  rw [Submodule.mem_iInf]
  exact id

/-- Universal minimality: `Hardy.minToeplitzKernel f` is contained in every Toeplitz kernel
containing $f$. -/
theorem minToeplitzKernel_le_ker_toeplitz
    {f : HardySpace} {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hf : f ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)) :
    minToeplitzKernel f ≤ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) :=
  iInf₂_le h hf

/-- Every minimal Toeplitz kernel is a closed subspace of `TauCeti.HardySpace`. -/
theorem isClosed_minToeplitzKernel (f : HardySpace) :
    IsClosed (minToeplitzKernel f : Set HardySpace) := by
  rw [minToeplitzKernel_def]
  have hcoe : ((⨅ (h : LinfT) (_ : f ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)),
      LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) : Submodule ℂ HardySpace) :
      Set HardySpace) =
      ⋂ (h : LinfT) (_ : f ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)),
        (LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) : Set HardySpace) := by
    simp [Submodule.coe_iInf]
  rw [hcoe]
  exact isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦ (toeplitz h).isClosed_ker

/-- The minimal Toeplitz kernel containing `0` is `⊥`. -/
@[simp]
theorem minToeplitzKernel_zero : minToeplitzKernel (0 : HardySpace) = ⊥ := by
  refine le_antisymm ?_ bot_le
  refine (minToeplitzKernel_le_ker_toeplitz (h := 1) (Submodule.zero_mem _)).trans ?_
  intro x hx
  change toeplitz (1 : LinfT) x = 0 at hx
  rw [show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm, toeplitz_algebraMap,
    one_smul, ContinuousLinearMap.id_apply] at hx
  exact hx

/-- **Câmara–Partington formula for the minimal Toeplitz kernel.** For any inner–outer
factorization $f = T_I O$ ($I$ inner, $O$ outer), $K_{\min}(f) = \ker T_{\bar{z}\bar{I}\bar{O}/O}$.
In particular, the kernel is independent of the choice of inner–outer factorization. -/
theorem minToeplitzKernel_eq_ker_toeplitz_minToeplitzSymbol
    {f : HardySpace} {I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {O : HardySpace}
    (hI : IsInnerMultiplier I) (hO : IsOuterHardy O) (hf : f = toeplitz I O) :
    minToeplitzKernel f =
      LinearMap.ker (toeplitz (minToeplitzSymbol I O) : HardySpace →ₗ[ℂ] HardySpace) := by
  subst hf
  refine le_antisymm
    (minToeplitzKernel_le_ker_toeplitz (mem_ker_toeplitz_minToeplitzSymbol hI hO.ne_zero)) ?_
  rw [minToeplitzKernel_def]
  exact le_iInf₂ fun h hh ↦ ker_toeplitz_minToeplitzSymbol_le hI hO hh

/-- Independence of the minimal Toeplitz kernel from the choice of inner–outer factorization. -/
theorem ker_toeplitz_minToeplitzSymbol_eq_of_eq
    {I₁ I₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {O₁ O₂ : HardySpace}
    (hI₁ : IsInnerMultiplier I₁) (hO₁ : IsOuterHardy O₁)
    (hI₂ : IsInnerMultiplier I₂) (hO₂ : IsOuterHardy O₂)
    (heq : toeplitz I₁ O₁ = toeplitz I₂ O₂) :
    LinearMap.ker (toeplitz (minToeplitzSymbol I₁ O₁) : HardySpace →ₗ[ℂ] HardySpace) =
      LinearMap.ker (toeplitz (minToeplitzSymbol I₂ O₂) : HardySpace →ₗ[ℂ] HardySpace) := by
  rw [← minToeplitzKernel_eq_ker_toeplitz_minToeplitzSymbol hI₁ hO₁ rfl,
    ← minToeplitzKernel_eq_ker_toeplitz_minToeplitzSymbol hI₂ hO₂ heq]

/-- Every nonzero $f \in H^2(\mathbb{T})$ has minimal Toeplitz kernel equal to $\ker T_u$ for a
unimodular symbol $u \in L^\infty(\mathbb{T})$. -/
theorem exists_unimodular_ker_toeplitz_eq_minToeplitzKernel
    {f : HardySpace} (hf : f ≠ 0) :
    ∃ u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      (∀ᵐ t ∂AddCircle.haarAddCircle, ‖u t‖ = 1) ∧
        LinearMap.ker (toeplitz u : HardySpace →ₗ[ℂ] HardySpace) = minToeplitzKernel f := by
  obtain ⟨I, O, hI, hO, hfac⟩ := exists_inner_outer_factorization hf
  exact ⟨minToeplitzSymbol I O, ae_norm_minToeplitzSymbol_eq_one hI hO.ne_zero,
    (minToeplitzKernel_eq_ker_toeplitz_minToeplitzSymbol hI hO hfac).symm⟩

/-- The minimal Toeplitz kernel containing the constant vector `hardyBasis 0` is the
one-dimensional model space `modelSpace (fourierLp ∞ 1)`. -/
theorem minToeplitzKernel_hardyBasis_zero :
    minToeplitzKernel (hardyBasis 0) = modelSpace (AddCircle.fourierLp (T := 1) ∞ 1) := by
  have hfac : hardyBasis 0 = toeplitz (1 : LinfT) (hardyBasis 0) := by
    rw [show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm, toeplitz_algebraMap]
    simp
  rw [minToeplitzKernel_eq_ker_toeplitz_minToeplitzSymbol isInnerMultiplier_one
    isOuterHardy_hardyBasis_zero hfac]
  have hsym : minToeplitzSymbol (1 : LinfT) (hardyBasis 0) = star (AddCircle.fourierLp (T :=
      1) ∞ 1) := by
    rw [star_fourierLp]
    apply Lp.ext
    filter_upwards [coeFn_minToeplitzSymbol_ae (1 : LinfT) (hardyBasis 0),
      Lp.coeFn_one (E := ℂ) (μ := μT), AddCircle.coeFn_fourierLp (T := 1) 2 0,
      AddCircle.coeFn_fourierLp (T := 1) ∞ (-1)] with t ht h1 h0 hm1
    rw [ht, h1, Pi.one_apply, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0,
        AddCircle.fourier_zero,
      hm1]
    simp
  rw [hsym]
  ext f
  exact (mem_modelSpace_iff_toeplitz_star_eq_zero (AddCircle.fourierLp (T := 1) ∞ 1) f).symm

end MinimalToeplitzKernel

end Hardy
