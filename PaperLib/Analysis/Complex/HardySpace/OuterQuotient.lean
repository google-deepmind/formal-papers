/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization

import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Coanalytic Hardy Theory, Smirnoff Division, and Outer Quotient Representations

Develops the coanalytic multiplier subalgebra $\overline{H^\infty(\mathbb{T})}$, the
conjugate-linear coanalytic flip $J : (H^2)^\perp \to H^2$ ($J f = \overline{z}\overline{f}$),
outer and coanalytic outer/inner classes on `TauCeti.HardySpace` and
`Lp ℂ ∞ (AddCircle.haarAddCircle 1)`, elementary Hilbert-space Smirnoff division lemmas, the
Smirnoff outer quotient representation $f = h_2 / h_1$ for $H^2$ and $(H^2)^\perp$ functions,
coanalytic inner–outer factorization, and the Hardy uniqueness identity
$H^1(\mathbb{T}) \cap \overline{H^1_0(\mathbb{T})} = \{0\}$.

## Main declarations

- Coanalytic multiplier subalgebra: `CircleHardy.coanalyticMultiplierSubalgebra`,
  `CircleHardy.mem_coanalyticMultiplierSubalgebra_iff`,
  `CircleHardy.mem_range_algebraMap_of_mem_hardy_of_mem_coanalytic`.
- Coanalytic conjugate flip: `CircleHardy.coanalyticConjFlip`,
  `CircleHardy.coe_coanalyticConjFlip`, `CircleHardy.coanalyticConjFlipSymm`,
  `CircleHardy.coe_coanalyticConjFlipSymm`, `CircleHardy.coanalyticConjFlip_involutive`.
- Outer and coanalytic outer/inner predicates: `CircleHardy.IsOuterMultiplier`,
  `CircleHardy.IsCoanalyticOuterHardy`,
  `CircleHardy.isCoanalyticOuterHardy_iff_isOuterHardy_hardyFlip`,
  `CircleHardy.IsCoanalyticOuterMultiplier`, `CircleHardy.IsCoanalyticInnerMultiplier`.
- Smirnoff division and Toeplitz outerness:
  `CircleHardy.mem_hardySubmodule_of_isOuterHardy_mul_mem`,
  `CircleHardy.mem_hardySubmodule_of_isOuterMultiplier_smul_mem`,
  `CircleHardy.mem_hardySubmodule_orthogonal_of_isCoanalyticOuterHardy_mul_mem`,
  `CircleHardy.mem_hardySubmodule_orthogonal_of_isCoanalyticOuterMultiplier_smul_mem`,
  `CircleHardy.isOuterHardy_toeplitz_of_isOuterMultiplier`,
  `CircleHardy.isOuterMultiplier_of_toeplitz_eq_outer`,
  `CircleHardy.isOuterHardy_of_toeplitz_eq_outer`.
- Smirnoff outer quotient representations: `CircleHardy.isOuterMultiplier_of_isOuterElement`,
  `CircleHardy.exists_hardyMultiplier_quotient_of_hardySpace`,
  `CircleHardy.exists_outerMultiplier_quotient_of_isOuterHardy`,
  `CircleHardy.exists_hardyMultiplier_quotient_of_orthogonal`,
  `CircleHardy.exists_outerMultiplier_quotient_of_isCoanalyticOuterHardy`.
- Inner–outer factorizations, $H^1 \cap \overline{H^1_0} = \{0\}$, and negative witnesses:
  `CircleHardy.exists_inner_outer_factorization`,
  `CircleHardy.exists_coanalytic_inner_outer_factorization`,
  `CircleHardy.ae_eq_zero_of_fourierCoeff_neg_of_fourierCoeff_nonneg`,
  `CircleHardy.ae_eq_zero_of_fourierCoeff_neg_of_fourierCoeff_nonneg_sub_one`,
  `CircleHardy.not_isCoanalyticOuterHardy_zero`,
  `CircleHardy.not_isCoanalyticOuterHardy_negativeHardyBasis_one`,
  `CircleHardy.not_isOuterMultiplier_zero`, `CircleHardy.not_isOuterMultiplier_fourierLp_one`.

## References

* M. Cristina Câmara, Jonathan R. Partington, *Kernels of paired operators and their adjoints*,
  arXiv:2408.14120 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

open TauCeti

namespace CircleHardy

/-! ### Private circle and $L^p$ helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma cont_toC : Continuous toC :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)

private lemma mul_circle_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : Circle) :
    (r : ℂ) * (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]

private lemma exists_radialSeq_tendsto_ae (x : HardySpace) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ t ∂μT,
      Tendsto (fun k ↦ x.diskFunction ((radialSeq (ns k) : ℂ) * toC t)) atTop (𝓝 ((x : L2T) t)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
    (x.tendsto_eLpNorm_diskFunction_sub.comp tendsto_radialSeq_nhdsLT)).exists_seq_tendsto_ae

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
      smul_eq_mul, mul_one]

private lemma star_lpSMul (a : LinfT) (g : L2T) : star (a • g) = star a • star g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (a • g), Lp.coeFn_lpSMul (r := 2) a g,
    Lp.coeFn_lpSMul (r := 2) (star a) (star g), Lp.coeFn_star a, Lp.coeFn_star g]
    with t h1 h2 h3 h4 h5
  simp only [h1, h2, h3, h4, h5, Pi.star_apply, Pi.smul_apply', smul_eq_mul, star_mul']

private lemma lpSMul_lpSMul (a b : LinfT) (g : L2T) : a • (b • g) = (a * b) • g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) a (b • g), Lp.coeFn_lpSMul (r := 2) b g,
    Lp.coeFn_lpSMul (r := 2) (a * b) g, Lp.coeFn_mul a b] with t h1 h2 h3 h4
  simp only [h1, h2, h3, h4, Pi.smul_apply', Pi.mul_apply, smul_eq_mul, mul_assoc]

private lemma one_lpSMul (h : L2T) : (1 : LinfT) • h = h := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (1 : LinfT) h,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t h1 h2
  simp [h1, h2]

private lemma fourierLp_neg_one_smul_star_involutive (h : L2T) :
    AddCircle.fourierLp (T := 1) ∞ (-1) • star (AddCircle.fourierLp (T :=
        1) ∞ (-1) • star h) = h := by
  rw [star_lpSMul, star_star, star_fourierLp, neg_neg, lpSMul_lpSMul,
    show AddCircle.fourierLp (T := 1) ∞ (-1) * AddCircle.fourierLp (T := 1) ∞ 1 = 1 by
      apply Lp.ext
      filter_upwards [Lp.coeFn_mul (AddCircle.fourierLp (T :=
          1) ∞ (-1)) (AddCircle.fourierLp (T := 1) ∞ 1),
        AddCircle.coeFn_fourierLp (T := 1) ∞ (-1), AddCircle.coeFn_fourierLp (T := 1) ∞ 1,
        Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul hneg hpos hone
      rw [hmul, Pi.mul_apply, hneg, hpos, hone, fourier_neg_mul_fourier, Pi.one_apply],
    one_lpSMul]

/-! ### Coanalytic multiplier subalgebra -/

section CoanalyticMultiplierSubalgebra

/-- The coanalytic multiplier subalgebra $\overline{H^\infty(\mathbb{T})} \subseteq L^\infty$
consisting of essentially bounded circle symbols whose complex conjugates belong to
`TauCeti.hardyMultiplierAlgebra`. -/
def coanalyticMultiplierSubalgebra :
    Subalgebra ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) where
  carrier := {a | star a ∈ hardyMultiplierAlgebra}
  add_mem' ha hb := by
    have ha' : star _ ∈ hardyMultiplierAlgebra := ha
    have hb' : star _ ∈ hardyMultiplierAlgebra := hb
    change star (_ + _) ∈ hardyMultiplierAlgebra
    rw [star_add]
    exact add_mem ha' hb'
  mul_mem' ha hb := by
    have ha' : star _ ∈ hardyMultiplierAlgebra := ha
    have hb' : star _ ∈ hardyMultiplierAlgebra := hb
    change star (_ * _) ∈ hardyMultiplierAlgebra
    rw [star_mul]
    exact mul_mem hb' ha'
  algebraMap_mem' c := by
    change star (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) c) ∈
      hardyMultiplierAlgebra
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
    exact algebraMap_mem hardyMultiplierAlgebra _

/-- Explicit definition of `CircleHardy.coanalyticMultiplierSubalgebra`. -/
theorem coanalyticMultiplierSubalgebra_def :
    (coanalyticMultiplierSubalgebra : Set (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) =
      {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) |
        star a ∈ hardyMultiplierAlgebra} := (rfl)

/-- Membership in `CircleHardy.coanalyticMultiplierSubalgebra` in terms of `star`. -/
theorem mem_coanalyticMultiplierSubalgebra_iff_star
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    a ∈ coanalyticMultiplierSubalgebra ↔ star a ∈ hardyMultiplierAlgebra := Iff.rfl

/-- Membership in the coanalytic multiplier subalgebra is characterized by vanishing strictly
positive Fourier coefficients. -/
@[simp] theorem mem_coanalyticMultiplierSubalgebra_iff
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    a ∈ coanalyticMultiplierSubalgebra ↔ ∀ n : ℤ, 0 < n → AddCircle.fourierCoeff a n = 0 := by
  rw [mem_coanalyticMultiplierSubalgebra_iff_star, mem_hardyMultiplierAlgebra_iff]
  refine ⟨fun h n hn ↦ ?_,
    fun h n hn ↦ by rw [Lp.fourierCoeff_star, h (-n) (by omega), star_zero]⟩
  have h0 := h (-n) (by omega)
  rwa [Lp.fourierCoeff_star, neg_neg, star_eq_zero] at h0

/-- Conjugate membership characterization between analytic and coanalytic multiplier algebras. -/
theorem star_mem_coanalyticMultiplierSubalgebra_iff
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    star a ∈ coanalyticMultiplierSubalgebra ↔ a ∈ hardyMultiplierAlgebra := by
  rw [mem_coanalyticMultiplierSubalgebra_iff_star, star_star]

/-- A Fourier monomial lies in `CircleHardy.coanalyticMultiplierSubalgebra` iff its degree is
`≤ 0`. -/
theorem fourierLp_mem_coanalyticMultiplierSubalgebra_iff (k : ℤ) :
    AddCircle.fourierLp (T := 1) ∞ k ∈ coanalyticMultiplierSubalgebra ↔ k ≤ 0 := by
  rw [mem_coanalyticMultiplierSubalgebra_iff_star, star_fourierLp,
    fourierLp_mem_hardyMultiplierAlgebra_iff]; omega

/-- The coanalytic multiplier subalgebra is closed in `L∞`. -/
theorem isClosed_coanalyticMultiplierSubalgebra :
    IsClosed (coanalyticMultiplierSubalgebra :
      Set (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :=
  isClosed_hardyMultiplierAlgebra.preimage continuous_star

/-- The coanalytic multiplier subalgebra is complete in its essential supremum norm. -/
instance : CompleteSpace coanalyticMultiplierSubalgebra :=
  isClosed_coanalyticMultiplierSubalgebra.completeSpace_coe

/-- A symbol belonging to both $H^\infty(\mathbb{T})$ and $\overline{H^\infty(\mathbb{T})}$ equals
its zeroth Fourier coefficient almost everywhere. -/
theorem eq_algebraMap_fourierCoeff_zero_of_mem_hardy_of_mem_coanalytic
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ hardyMultiplierAlgebra) (hac : a ∈ coanalyticMultiplierSubalgebra) :
    a = algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
      (AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) 0) := by
  let c : ℂ := AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) 0
  let d : LinfT := a - algebraMap ℂ LinfT c
  have hd_mem : d ∈ hardyMultiplierAlgebra :=
    sub_mem ha (algebraMap_mem hardyMultiplierAlgebra c)
  have hd_cmem : d ∈ coanalyticMultiplierSubalgebra :=
    sub_mem hac (algebraMap_mem coanalyticMultiplierSubalgebra c)
  have hd_int : Integrable (d : UnitAddCircle → ℂ) μT := (Lp.memLp d).integrable le_top
  have hfc_all (n : ℤ) : AddCircle.fourierCoeff (d : UnitAddCircle → ℂ) n = 0 := by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · exact (mem_hardyMultiplierAlgebra_iff d).mp hd_mem n hn
    · rw [AddCircle.fourierCoeff_congr_ae (Lp.coeFn_sub a (algebraMap ℂ LinfT c))]
      change AddCircle.fourierCoeff (fun t ↦ (a : UnitAddCircle → ℂ) t -
        (algebraMap ℂ LinfT c : UnitAddCircle → ℂ) t) 0 = 0
      rw [TauCeti.fourierCoeff_sub ((Lp.memLp a).integrable le_top)
          ((Lp.memLp (algebraMap ℂ LinfT c)).integrable le_top),
        AddCircle.fourierCoeff_congr_ae (Lp.coeFn_algebraMap (R := ℂ) (μ := μT) c)]
      simp [c, AddCircle.fourierCoeff_const]
    · exact (mem_coanalyticMultiplierSubalgebra_iff d).mp hd_cmem n hn
  have hd_ae : (d : UnitAddCircle → ℂ) =ᵐ[μT] 0 :=
    hd_int.ae_eq_zero_of_forall_fourierCoeff_eq_zero hfc_all
  exact sub_eq_zero.mp (Lp.eq_zero_iff_ae_eq_zero.mpr hd_ae)

/-- **Trivial intersection
$H^\infty(\mathbb{T}) \cap \overline{H^\infty(\mathbb{T})} = \mathbb{C} \cdot 1$.**
Any bounded symbol lying in both `TauCeti.hardyMultiplierAlgebra` and
`CircleHardy.coanalyticMultiplierSubalgebra` is a constant scalar multiple of `1`. -/
theorem mem_range_algebraMap_of_mem_hardy_of_mem_coanalytic
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ hardyMultiplierAlgebra) (hac : a ∈ coanalyticMultiplierSubalgebra) :
    a ∈ Set.range (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :=
  ⟨AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) 0,
    (eq_algebraMap_fourierCoeff_zero_of_mem_hardy_of_mem_coanalytic ha hac).symm⟩

/-- Characterization of
$H^\infty(\mathbb{T}) \cap \overline{H^\infty(\mathbb{T})} = \mathbb{C} \cdot 1$. -/
theorem mem_hardy_and_mem_coanalytic_iff_mem_range_algebraMap
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (a ∈ hardyMultiplierAlgebra ∧ a ∈ coanalyticMultiplierSubalgebra) ↔
      a ∈ Set.range (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :=
  ⟨fun ⟨ha, hac⟩ ↦ mem_range_algebraMap_of_mem_hardy_of_mem_coanalytic ha hac,
    by rintro ⟨c, rfl⟩; exact ⟨algebraMap_mem _ c, algebraMap_mem _ c⟩⟩

end CoanalyticMultiplierSubalgebra

/-! ### Coanalytic conjugate flip -/

section CoanalyticConjFlip

private lemma fourierLp_neg_one_smul_star_mem_hardySubmodule {f : L2T}
    (hf : f ∈ hardySubmoduleᗮ) :
    (AddCircle.fourierLp (T := 1) ∞ (-1) • star f : L2T) ∈ hardySubmodule := by
  rw [mem_hardySubmodule_iff]
  intro n hn
  rw [fourierCoeff_fourierLp_smul, Lp.fourierCoeff_star]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(n - -1))
  rw [hk, (mem_hardySubmodule_orthogonal_iff f).mp hf k, star_zero]

private lemma fourierLp_neg_one_smul_star_mem_hardySubmodule_orthogonal {g : L2T}
    (hg : g ∈ hardySubmodule) :
    (AddCircle.fourierLp (T := 1) ∞ (-1) • star g : L2T) ∈ hardySubmoduleᗮ := by
  rw [mem_hardySubmodule_orthogonal_iff]
  intro n
  rw [fourierCoeff_fourierLp_smul, Lp.fourierCoeff_star,
    (mem_hardySubmodule_iff g).mp hg _ (by omega), star_zero]

private lemma mem_hardySubmodule_orthogonal_iff_fourierLp_neg_one_smul_star (φ : L2T) :
    φ ∈ hardySubmoduleᗮ ↔ (AddCircle.fourierLp (T := 1) ∞ (-1) • star φ : L2T) ∈ hardySubmodule :=
  ⟨fourierLp_neg_one_smul_star_mem_hardySubmodule, fun h ↦ by
    have hmem := fourierLp_neg_one_smul_star_mem_hardySubmodule_orthogonal h
    rwa [fourierLp_neg_one_smul_star_involutive] at hmem⟩

/-- The conjugate-linear isometric flip $J : (H^2)^\perp \to H^2$, sending $f$ to
$\overline{z}\overline{f}$ (mapping $e_{-n-1} \mapsto e_n$). -/
def coanalyticConjFlip (f : ↥hardySubmoduleᗮ) : HardySpace :=
  ⟨AddCircle.fourierLp (T := 1) ∞ (-1) • star (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
    by exact fourierLp_neg_one_smul_star_mem_hardySubmodule f.property⟩

/-- Ambient `L²` value of `CircleHardy.coanalyticConjFlip`. -/
@[simp] theorem coe_coanalyticConjFlip (f : ↥hardySubmoduleᗮ) :
    (coanalyticConjFlip f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      AddCircle.fourierLp (T := 1) ∞ (-1) • star (f : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
          1))) := (rfl)

/-- Inverse conjugate-linear isometric flip $J^{-1} : H^2 \to (H^2)^\perp$, sending $g$ to
$\overline{z}\overline{g}$ (mapping $e_n \mapsto e_{-n-1}$). -/
def coanalyticConjFlipSymm (g : HardySpace) : ↥hardySubmoduleᗮ :=
  ⟨AddCircle.fourierLp (T := 1) ∞ (-1) • star (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
    by exact fourierLp_neg_one_smul_star_mem_hardySubmodule_orthogonal g.property⟩

/-- Ambient `L²` value of `CircleHardy.coanalyticConjFlipSymm`. -/
@[simp] theorem coe_coanalyticConjFlipSymm (g : HardySpace) :
    (coanalyticConjFlipSymm g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      AddCircle.fourierLp (T := 1) ∞ (-1) • star (g : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
          1))) := (rfl)

/-- Left inverse identity for `CircleHardy.coanalyticConjFlip`. -/
@[simp] theorem coanalyticConjFlipSymm_coanalyticConjFlip (f : ↥hardySubmoduleᗮ) :
    coanalyticConjFlipSymm (coanalyticConjFlip f) = f :=
  Subtype.ext (fourierLp_neg_one_smul_star_involutive (f : L2T))

/-- Right inverse identity for `CircleHardy.coanalyticConjFlip`. -/
@[simp] theorem coanalyticConjFlip_coanalyticConjFlipSymm (g : HardySpace) :
    coanalyticConjFlip (coanalyticConjFlipSymm g) = g :=
  Subtype.ext (fourierLp_neg_one_smul_star_involutive (g : L2T))

/-- Involution identities between `CircleHardy.coanalyticConjFlip` and
`CircleHardy.coanalyticConjFlipSymm`. -/
theorem coanalyticConjFlip_involutive :
    (∀ f : ↥hardySubmoduleᗮ, coanalyticConjFlipSymm (coanalyticConjFlip f) = f) ∧
      (∀ g : HardySpace, coanalyticConjFlip (coanalyticConjFlipSymm g) = g) :=
  ⟨coanalyticConjFlipSymm_coanalyticConjFlip, coanalyticConjFlip_coanalyticConjFlipSymm⟩

/-- `CircleHardy.coanalyticConjFlip` is bijective. -/
theorem coanalyticConjFlip_bijective : Function.Bijective coanalyticConjFlip :=
  ⟨fun _ _ h ↦ by have h' := congrArg coanalyticConjFlipSymm h; simpa using h',
   fun g ↦ ⟨coanalyticConjFlipSymm g, coanalyticConjFlip_coanalyticConjFlipSymm g⟩⟩

@[simp] theorem coanalyticConjFlip_zero :
    coanalyticConjFlip (0 : ↥hardySubmoduleᗮ) = 0 := Subtype.ext (by simp)

@[simp] theorem coanalyticConjFlip_add (f₁ f₂ : ↥hardySubmoduleᗮ) :
    coanalyticConjFlip (f₁ + f₂) = coanalyticConjFlip f₁ + coanalyticConjFlip f₂ :=
  Subtype.ext <| by
    simp only [coe_coanalyticConjFlip, Submodule.coe_add, star_add,
      ← Lp.multiplicationOperator_apply, map_add]

@[simp] theorem coanalyticConjFlip_neg (f : ↥hardySubmoduleᗮ) :
    coanalyticConjFlip (-f) = -coanalyticConjFlip f := Subtype.ext (by simp)

@[simp] theorem coanalyticConjFlip_sub (f₁ f₂ : ↥hardySubmoduleᗮ) :
    coanalyticConjFlip (f₁ - f₂) = coanalyticConjFlip f₁ - coanalyticConjFlip f₂ :=
  Subtype.ext (by simp [sub_eq_add_neg])

@[simp] theorem coanalyticConjFlip_smul (c : ℂ) (f : ↥hardySubmoduleᗮ) :
    coanalyticConjFlip (c • f) = starRingEnd ℂ c • coanalyticConjFlip f :=
  Subtype.ext <| by
    simp only [coe_coanalyticConjFlip, Submodule.coe_smul_of_tower, star_smul,
      ← Lp.multiplicationOperator_apply, map_smul, RCLike.star_def]

@[simp] theorem coanalyticConjFlipSymm_zero :
    coanalyticConjFlipSymm (0 : HardySpace) = 0 := Subtype.ext (by simp)

@[simp] theorem coanalyticConjFlipSymm_add (g₁ g₂ : HardySpace) :
    coanalyticConjFlipSymm (g₁ + g₂) =
      coanalyticConjFlipSymm g₁ + coanalyticConjFlipSymm g₂ :=
  Subtype.ext <| by
    simp only [coe_coanalyticConjFlipSymm, Submodule.coe_add, star_add,
      ← Lp.multiplicationOperator_apply, map_add]

@[simp] theorem coanalyticConjFlipSymm_smul (c : ℂ) (g : HardySpace) :
    coanalyticConjFlipSymm (c • g) = starRingEnd ℂ c • coanalyticConjFlipSymm g :=
  Subtype.ext <| by
    simp only [coe_coanalyticConjFlipSymm, Submodule.coe_smul_of_tower, star_smul,
      ← Lp.multiplicationOperator_apply, map_smul, RCLike.star_def]

/-- `CircleHardy.coanalyticConjFlip` preserves norms. -/
theorem norm_coanalyticConjFlip (f : ↥hardySubmoduleᗮ) : ‖coanalyticConjFlip f‖ = ‖f‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe f, coe_coanalyticConjFlip,
    ← Lp.multiplicationOperator_apply,
    Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one (ae_norm_fourierLp_eq_one ∞ (-1)),
    norm_star]

/-- `CircleHardy.coanalyticConjFlipSymm` preserves norms. -/
theorem norm_coanalyticConjFlipSymm (g : HardySpace) :
    ‖coanalyticConjFlipSymm g‖ = ‖g‖ := by
  rw [← norm_coanalyticConjFlip, coanalyticConjFlip_coanalyticConjFlipSymm]

/-- `CircleHardy.coanalyticConjFlip` reverses inner products (conjugates inner products). -/
theorem inner_coanalyticConjFlip (f₁ f₂ : ↥hardySubmoduleᗮ) :
    ⟪coanalyticConjFlip f₁, coanalyticConjFlip f₂⟫_ℂ = ⟪f₂, f₁⟫_ℂ := by
  change ⟪(coanalyticConjFlip f₁ : L2T), (coanalyticConjFlip f₂ : L2T)⟫_ℂ =
    ⟪(f₂ : L2T), (f₁ : L2T)⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (AddCircle.fourierLp (T := 1) ∞ (-1)) (star (f₁ : L2T)),
    Lp.coeFn_lpSMul (r := 2) (AddCircle.fourierLp (T := 1) ∞ (-1)) (star (f₂ : L2T)),
    AddCircle.coeFn_fourierLp (T := 1) ∞ (-1), Lp.coeFn_star (f₁ : L2T), Lp.coeFn_star (f₂ : L2T)]
    with t h1 h2 hfou hs1 hs2
  simp only [coe_coanalyticConjFlip, h1, h2, hfou, hs1, hs2, Pi.smul_apply', smul_eq_mul,
    Pi.star_apply, RCLike.inner_apply, map_mul, RCLike.star_def, starRingEnd_self_apply]
  have hf1 : starRingEnd ℂ (AddCircle.fourier (T := 1) (-1) t) * AddCircle.fourier (T :=
      1) (-1) t = 1 := by
    rw [← AddCircle.fourier_neg, neg_neg, mul_comm, fourier_neg_mul_fourier]
  linear_combination (f₁ : L2T) t * starRingEnd ℂ ((f₂ : L2T) t) * hf1

/-- Hardy coordinates of `CircleHardy.coanalyticConjFlip f` are conjugates of the negative Hardy
coordinates of `f`. -/
@[simp]
theorem hardyBasis_repr_coanalyticConjFlip (f : ↥hardySubmoduleᗮ) (n : ℕ) :
    hardyBasis.repr (coanalyticConjFlip f) n = starRingEnd ℂ (negativeHardyBasis.repr f n) := by
  rw [hardyBasis_repr, coe_coanalyticConjFlip, fourierCoeff_fourierLp_smul,
    Lp.fourierCoeff_star, negativeHardyBasis_repr]
  congr 2; ring

/-- Negative Hardy coordinates of `CircleHardy.coanalyticConjFlipSymm g` are conjugates of the Hardy
coordinates of `g`. -/
@[simp]
theorem negativeHardyBasis_repr_coanalyticConjFlipSymm (g : HardySpace) (n : ℕ) :
    negativeHardyBasis.repr (coanalyticConjFlipSymm g) n =
      starRingEnd ℂ (hardyBasis.repr g n) := by
  have h := hardyBasis_repr_coanalyticConjFlip (coanalyticConjFlipSymm g) n
  rw [coanalyticConjFlip_coanalyticConjFlipSymm] at h
  exact (starRingEnd ℂ).injective (by simp [h])

/-- `CircleHardy.coanalyticConjFlip` sends the $n$-th negative basis vector $e_{-n-1}$ to $e_n$. -/
@[simp]
theorem coanalyticConjFlip_negativeHardyBasis (n : ℕ) :
    coanalyticConjFlip (negativeHardyBasis n) = hardyBasis n := by
  apply hardyBasis.repr.injective; ext k
  rw [hardyBasis_repr_coanalyticConjFlip, HilbertBasis.repr_self, HilbertBasis.repr_self]
  simp [Pi.single_apply]

/-- `CircleHardy.coanalyticConjFlipSymm` sends the $n$-th Hardy basis vector $e_n$ to $e_{-n-1}$. -/
@[simp]
theorem coanalyticConjFlipSymm_hardyBasis (n : ℕ) :
    coanalyticConjFlipSymm (hardyBasis n) = negativeHardyBasis n := by
  rw [← coanalyticConjFlip_negativeHardyBasis n, coanalyticConjFlipSymm_coanalyticConjFlip]

end CoanalyticConjFlip

/-! ### Outer multipliers, coanalytic outer Hardy functions, and coanalytic multipliers -/

section OuterAndCoanalyticClasses

private lemma fourierCoeff_hardyConjFn (g : L2T) (k : ℤ) :
    AddCircle.fourierCoeff ((star (Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t)
      (Measure.measurePreserving_neg μT) g) : L2T) : UnitAddCircle → ℂ) k =
      starRingEnd ℂ (AddCircle.fourierCoeff g k) := by
  rw [Lp.fourierCoeff_star, Lp.fourierCoeff_compMeasurePreserving_neg, neg_neg, RCLike.star_def]

private def hardyConj (g : HardySpace) : HardySpace :=
  ⟨star (Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t)
      (Measure.measurePreserving_neg μT) (g : L2T)), by
    rw [mem_hardySubmodule_iff]; intro k hk
    change AddCircle.fourierCoeff ((star (Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t)
      (Measure.measurePreserving_neg μT) (g : L2T)) : L2T) : UnitAddCircle → ℂ) k = 0
    rw [fourierCoeff_hardyConjFn, HardySpace.fourierCoeff_eq_zero g hk, map_zero]⟩

private lemma hardyBasis_repr_hardyConj (g : HardySpace) (n : ℕ) :
    hardyBasis.repr (hardyConj g) n = starRingEnd ℂ (hardyBasis.repr g n) := by
  rw [hardyBasis_repr, hardyBasis_repr]; exact fourierCoeff_hardyConjFn (g : L2T) (n : ℤ)

private lemma hardyConj_involutive (g : HardySpace) : hardyConj (hardyConj g) = g := by
  apply hardyBasis.repr.injective; ext n; simp [hardyBasis_repr_hardyConj]

private lemma hardyConj_add (g₁ g₂ : HardySpace) :
    hardyConj (g₁ + g₂) = hardyConj g₁ + hardyConj g₂ := by
  apply hardyBasis.repr.injective; ext n; simp [hardyBasis_repr_hardyConj]

private lemma hardyConj_smul (c : ℂ) (g : HardySpace) :
    hardyConj (c • g) = starRingEnd ℂ c • hardyConj g := by
  apply hardyBasis.repr.injective; ext n; simp [hardyBasis_repr_hardyConj]

private lemma norm_hardyConj (g : HardySpace) : ‖hardyConj g‖ = ‖g‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe g]
  change ‖star (Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t)
    (Measure.measurePreserving_neg μT) (g : L2T))‖ = ‖(g : L2T)‖
  rw [norm_star, Lp.norm_compMeasurePreserving]

private lemma continuous_hardyConj : Continuous hardyConj := by
  let φ : HardySpace →+ HardySpace :=
    { toFun := hardyConj
      map_zero' := by apply hardyBasis.repr.injective; ext n; simp [hardyBasis_repr_hardyConj]
      map_add' := hardyConj_add }
  exact (AddMonoidHomClass.isometry_of_norm φ norm_hardyConj).continuous

private lemma hardyConj_hardyShift_pow (n : ℕ) (g : HardySpace) :
    hardyConj ((hardyShift ^ n) g) = (hardyShift ^ n) (hardyConj g) := by
  apply hardyBasis.repr.injective; ext k
  rw [hardyBasis_repr_hardyConj, hardyBasis_repr, hardyBasis_repr,
    hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply, coe_toeplitz_fourierLp_natCast_apply,
    fourierCoeff_fourierLp_smul, fourierCoeff_fourierLp_smul]
  rcases lt_or_ge (k : ℤ) n with hkn | hkn
  · rw [HardySpace.fourierCoeff_eq_zero g (by omega),
      HardySpace.fourierCoeff_eq_zero (hardyConj g) (by omega), map_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (k : ℤ) - n)
    rw [hm, ← hardyBasis_repr, ← hardyBasis_repr, hardyBasis_repr_hardyConj]

private lemma isOuterHardy_hardyConj_of_isOuterHardy {g : HardySpace} (hg : IsOuterHardy g) :
    IsOuterHardy (hardyConj g) := by
  rw [isOuterHardy_iff]
  refine ⟨fun h0 ↦ hg.ne_zero (by
    have := norm_hardyConj g; rw [h0, norm_zero] at this; exact norm_eq_zero.mp this.symm), ?_⟩
  let M : Submodule ℂ HardySpace :=
    (Submodule.span ℂ (Set.range fun n : ℕ ↦ (hardyShift ^ n) (hardyConj g))).topologicalClosure
  let N : Submodule ℂ HardySpace :=
    { carrier := {y : HardySpace | hardyConj y ∈ M}
      add_mem' := fun ha hb ↦ by
        change hardyConj (_ + _) ∈ M; rw [hardyConj_add]; exact M.add_mem ha hb
      zero_mem' := by
        change hardyConj 0 ∈ M
        rw [show hardyConj 0 = 0 from by
          apply hardyBasis.repr.injective; ext n; simp [hardyBasis_repr_hardyConj]]
        exact M.zero_mem
      smul_mem' := fun c _ hy ↦ by
        change hardyConj (_ • _) ∈ M; rw [hardyConj_smul]; exact M.smul_mem _ hy }
  have hN_closed : IsClosed (N : Set HardySpace) :=
    (Submodule.isClosed_topologicalClosure _).preimage continuous_hardyConj
  have htop_N : (⊤ : Submodule ℂ HardySpace) ≤ N :=
    (isOuterHardy_iff.mp hg).2 ▸ Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
      rintro _ ⟨n, rfl⟩; change hardyConj ((hardyShift ^ n) g) ∈ M
      rw [hardyConj_hardyShift_pow]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)) hN_closed
  rw [eq_top_iff]; intro w _
  have hw := htop_N (Submodule.mem_top (x := hardyConj w))
  change hardyConj (hardyConj w) ∈ M at hw
  rwa [hardyConj_involutive] at hw

private lemma hardyConj_hardyFlip (f : ↥hardySubmoduleᗮ) :
    hardyConj (hardyFlip f) = coanalyticConjFlip f := by
  apply hardyBasis.repr.injective; ext n
  rw [hardyBasis_repr_hardyConj, hardyBasis_repr_hardyFlip, hardyBasis_repr_coanalyticConjFlip]

/-- An essentially bounded symbol $h \in L^\infty(\mathbb{T})$ is an *outer multiplier* if
$h \in H^\infty(\mathbb{T})$ and $T_h e_0$ is outer in `TauCeti.HardySpace`. -/
def IsOuterMultiplier (h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  h ∈ hardyMultiplierAlgebra ∧ IsOuterHardy (toeplitz h (hardyBasis 0))

/-- Explicit propositional formula for `CircleHardy.IsOuterMultiplier`. -/
theorem isOuterMultiplier_def (h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsOuterMultiplier h =
      (h ∈ hardyMultiplierAlgebra ∧ IsOuterHardy (toeplitz h (hardyBasis 0))) := (rfl)

/-- Definitional characterization of `CircleHardy.IsOuterMultiplier`. -/
@[simp, grind =] theorem isOuterMultiplier_iff
    {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsOuterMultiplier h ↔
      h ∈ hardyMultiplierAlgebra ∧ IsOuterHardy (toeplitz h (hardyBasis 0)) := Iff.rfl

/-- Every outer multiplier belongs to `TauCeti.hardyMultiplierAlgebra`. -/
theorem IsOuterMultiplier.mem_hardyMultiplierAlgebra
    {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : IsOuterMultiplier h) :
    h ∈ hardyMultiplierAlgebra := hh.1

/-- The Hardy image $T_h e_0$ of an outer multiplier is outer in `TauCeti.HardySpace`. -/
theorem IsOuterMultiplier.isOuterHardy
    {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : IsOuterMultiplier h) :
    IsOuterHardy (toeplitz h (hardyBasis 0)) := hh.2

/-- Every outer multiplier is nonzero in `L∞`. -/
theorem IsOuterMultiplier.ne_zero {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hh : IsOuterMultiplier h) : h ≠ 0 := fun h0 ↦
  hh.2.ne_zero (by rw [h0, map_zero, zero_apply])

/-- Every outer multiplier is nonzero almost everywhere on `UnitAddCircle`. -/
theorem IsOuterMultiplier.ae_ne_zero {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hh : IsOuterMultiplier h) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), h t ≠ 0 := by
  filter_upwards [coe_toeplitz_hardyBasis_zero_ae hh.1,
    HardySpace.ae_ne_zero hh.2.ne_zero] with t ht hne
  rwa [← ht]

/-- Every outer multiplier has a nowhere-vanishing disk function on $B(0, 1)$. -/
theorem IsOuterMultiplier.diskFunction_ne_zero {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hh : IsOuterMultiplier h) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (toeplitz h (hardyBasis 0)).diskFunction w ≠ 0 := hh.2.diskFunction_ne_zero hw

/-- Scaling an outer multiplier by a nonzero complex scalar yields an outer multiplier. -/
theorem IsOuterMultiplier.smul {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hh : IsOuterMultiplier h) {c : ℂ} (hc : c ≠ 0) : IsOuterMultiplier (c • h) :=
  ⟨Subalgebra.smul_mem hardyMultiplierAlgebra hh.1 c, by
    rw [map_smul, smul_apply]; exact hh.2.smul hc⟩

/-- The multiplicative unit `1` is an outer multiplier. -/
theorem isOuterMultiplier_one :
    IsOuterMultiplier (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  ⟨one_mem hardyMultiplierAlgebra, by
    rw [show (1 : LinfT) = algebraMap ℂ _ 1 from (map_one _).symm, toeplitz_algebraMap,
      one_smul, ContinuousLinearMap.id_apply]
    exact isOuterHardy_hardyBasis_zero⟩

/-- Negative witness: `0` is not an outer multiplier. -/
theorem not_isOuterMultiplier_zero :
    ¬ IsOuterMultiplier (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := fun h ↦ h.ne_zero rfl

/-- Negative witness: `fourierLp ∞ 1` ($z$) is not an outer multiplier. -/
theorem not_isOuterMultiplier_fourierLp_one :
    ¬ IsOuterMultiplier (AddCircle.fourierLp (T := 1) ∞ 1) := fun h ↦ by
  have h1 := h.2
  rw [toeplitz_fourierLp_one_hardyBasis] at h1
  exact not_isOuterHardy_hardyBasis_one h1

/-- An element $f \in (H^2)^\perp$ is *coanalytic outer* if $J f = \overline{z}\overline{f}$ is
outer in `TauCeti.HardySpace`. -/
def IsCoanalyticOuterHardy (f : ↥hardySubmoduleᗮ) : Prop := IsOuterHardy (coanalyticConjFlip f)

/-- Explicit propositional formula for `CircleHardy.IsCoanalyticOuterHardy`. -/
theorem isCoanalyticOuterHardy_def (f : ↥hardySubmoduleᗮ) :
    IsCoanalyticOuterHardy f = IsOuterHardy (coanalyticConjFlip f) := (rfl)

/-- Definitional characterization of `CircleHardy.IsCoanalyticOuterHardy`. -/
@[simp, grind =] theorem isCoanalyticOuterHardy_iff {f : ↥hardySubmoduleᗮ} :
    IsCoanalyticOuterHardy f ↔ IsOuterHardy (coanalyticConjFlip f) := Iff.rfl

/-- Every coanalytic outer Hardy function is nonzero. -/
theorem IsCoanalyticOuterHardy.ne_zero {f : ↥hardySubmoduleᗮ}
    (hf : IsCoanalyticOuterHardy f) : f ≠ 0 := fun h0 ↦
  IsOuterHardy.ne_zero (isCoanalyticOuterHardy_iff.mp hf) (by rw [h0, coanalyticConjFlip_zero])

/-- Scaling a coanalytic outer Hardy function by a nonzero scalar preserves coanalytic outerness. -/
theorem IsCoanalyticOuterHardy.smul {f : ↥hardySubmoduleᗮ} (hf : IsCoanalyticOuterHardy f)
    {c : ℂ} (hc : c ≠ 0) : IsCoanalyticOuterHardy (c • f) := by
  rw [isCoanalyticOuterHardy_iff, coanalyticConjFlip_smul]
  exact IsOuterHardy.smul (isCoanalyticOuterHardy_iff.mp hf) (star_ne_zero.mpr hc)

/-- The first negative Hardy basis vector `negativeHardyBasis 0` ($e_{-1}$) is coanalytic outer. -/
theorem isCoanalyticOuterHardy_negativeHardyBasis_zero :
    IsCoanalyticOuterHardy (negativeHardyBasis 0) := by
  rw [isCoanalyticOuterHardy_iff, coanalyticConjFlip_negativeHardyBasis]
  exact isOuterHardy_hardyBasis_zero

/-- Negative witness: `0` is not coanalytic outer in `(hardySubmodule)ᗮ`. -/
theorem not_isCoanalyticOuterHardy_zero :
    ¬ IsCoanalyticOuterHardy (0 : ↥hardySubmoduleᗮ) := fun h ↦ h.ne_zero rfl

/-- Negative witness: `negativeHardyBasis 1` ($e_{-2}$) is nonzero yet not coanalytic outer. -/
theorem not_isCoanalyticOuterHardy_negativeHardyBasis_one :
    ¬ IsCoanalyticOuterHardy (negativeHardyBasis 1) := by
  rw [isCoanalyticOuterHardy_iff, coanalyticConjFlip_negativeHardyBasis]
  exact not_isOuterHardy_hardyBasis_one

/-- Equivalence between coanalytic outerness under `coanalyticConjFlip` and outerness under
the linear isometric flip `TauCeti.hardyFlip`. -/
theorem isCoanalyticOuterHardy_iff_isOuterHardy_hardyFlip (f : ↥hardySubmoduleᗮ) :
    IsCoanalyticOuterHardy f ↔ IsOuterHardy (hardyFlip f) := by
  rw [isCoanalyticOuterHardy_iff, ← hardyConj_hardyFlip f]
  refine ⟨fun h ↦ ?_, isOuterHardy_hardyConj_of_isOuterHardy⟩
  have h' := isOuterHardy_hardyConj_of_isOuterHardy h
  rwa [hardyConj_involutive] at h'

/-- An essentially bounded symbol $h \in L^\infty(\mathbb{T})$ is a *coanalytic outer multiplier* if
its complex conjugate `star h` is an outer multiplier. -/
def IsCoanalyticOuterMultiplier (h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  IsOuterMultiplier (star h)

/-- Explicit propositional formula for `CircleHardy.IsCoanalyticOuterMultiplier`. -/
theorem isCoanalyticOuterMultiplier_def (h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsCoanalyticOuterMultiplier h = IsOuterMultiplier (star h) := (rfl)

/-- Definitional characterization of `CircleHardy.IsCoanalyticOuterMultiplier`. -/
@[simp, grind =] theorem isCoanalyticOuterMultiplier_iff
    {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsCoanalyticOuterMultiplier h ↔ IsOuterMultiplier (star h) := Iff.rfl

/-- Every coanalytic outer multiplier lies in `CircleHardy.coanalyticMultiplierSubalgebra`. -/
theorem IsCoanalyticOuterMultiplier.mem_coanalyticMultiplierSubalgebra
    {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : IsCoanalyticOuterMultiplier h) :
    h ∈ coanalyticMultiplierSubalgebra :=
  IsOuterMultiplier.mem_hardyMultiplierAlgebra (isCoanalyticOuterMultiplier_iff.mp hh)

/-- Every coanalytic outer multiplier is nonzero in `L∞`. -/
theorem IsCoanalyticOuterMultiplier.ne_zero {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hh : IsCoanalyticOuterMultiplier h) : h ≠ 0 := fun h0 ↦
  IsOuterMultiplier.ne_zero (isCoanalyticOuterMultiplier_iff.mp hh) (by rw [h0, star_zero])

/-- Every coanalytic outer multiplier is nonzero almost everywhere. -/
theorem IsCoanalyticOuterMultiplier.ae_ne_zero {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hh : IsCoanalyticOuterMultiplier h) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), h t ≠ 0 := by
  filter_upwards [IsOuterMultiplier.ae_ne_zero (isCoanalyticOuterMultiplier_iff.mp hh),
    Lp.coeFn_star h] with t hst hfn
  rw [hfn, Pi.star_apply] at hst
  exact star_ne_zero.mp hst

/-- The multiplicative unit `1` is a coanalytic outer multiplier. -/
theorem isCoanalyticOuterMultiplier_one :
    IsCoanalyticOuterMultiplier (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := by
  rw [isCoanalyticOuterMultiplier_iff, star_one]; exact isOuterMultiplier_one

/-- Negative witness: `0` is not a coanalytic outer multiplier. -/
theorem not_isCoanalyticOuterMultiplier_zero :
    ¬ IsCoanalyticOuterMultiplier (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :=
  fun h ↦ h.ne_zero rfl

/-- Negative witness: `fourierLp ∞ (-1)` ($\overline{z}$) is not a coanalytic outer multiplier. -/
theorem not_isCoanalyticOuterMultiplier_fourierLp_neg_one :
    ¬ IsCoanalyticOuterMultiplier (AddCircle.fourierLp (T := 1) ∞ (-1)) := by
  rw [isCoanalyticOuterMultiplier_iff, star_fourierLp, neg_neg]
  exact not_isOuterMultiplier_fourierLp_one

/-- An essentially bounded symbol $I \in L^\infty(\mathbb{T})$ is a *coanalytic inner multiplier*
if its complex conjugate `star I` is an inner multiplier. -/
def IsCoanalyticInnerMultiplier (I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  IsInnerMultiplier (star I)

/-- Explicit propositional formula for `CircleHardy.IsCoanalyticInnerMultiplier`. -/
theorem isCoanalyticInnerMultiplier_def (I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsCoanalyticInnerMultiplier I = IsInnerMultiplier (star I) := (rfl)

/-- Definitional characterization of `CircleHardy.IsCoanalyticInnerMultiplier`. -/
@[simp, grind =] theorem isCoanalyticInnerMultiplier_iff
    {I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsCoanalyticInnerMultiplier I ↔ IsInnerMultiplier (star I) := Iff.rfl

/-- Every coanalytic inner multiplier belongs to `CircleHardy.coanalyticMultiplierSubalgebra`. -/
theorem IsCoanalyticInnerMultiplier.mem_coanalyticMultiplierSubalgebra
    {I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hI : IsCoanalyticInnerMultiplier I) :
    I ∈ coanalyticMultiplierSubalgebra :=
  IsInnerMultiplier.mem_hardyMultiplierAlgebra (isCoanalyticInnerMultiplier_iff.mp hI)

/-- Every coanalytic inner multiplier has modulus $1$ almost everywhere. -/
theorem IsCoanalyticInnerMultiplier.ae_norm_eq_one
    {I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hI : IsCoanalyticInnerMultiplier I) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖I t‖ = 1 := by
  filter_upwards [IsInnerMultiplier.ae_norm_eq_one (isCoanalyticInnerMultiplier_iff.mp hI),
    Lp.coeFn_star I] with t h1 hst
  rwa [hst, Pi.star_apply, norm_star] at h1

/-- Every coanalytic inner multiplier has `L∞` norm $1$. -/
theorem IsCoanalyticInnerMultiplier.norm_eq_one
    {I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hI : IsCoanalyticInnerMultiplier I) :
    ‖I‖ = 1 := by
  rw [← norm_star I]; exact IsInnerMultiplier.norm_eq_one (isCoanalyticInnerMultiplier_iff.mp hI)

/-- The multiplicative unit `1` is a coanalytic inner multiplier. -/
theorem isCoanalyticInnerMultiplier_one :
    IsCoanalyticInnerMultiplier (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := by
  rw [isCoanalyticInnerMultiplier_iff, star_one]; exact isInnerMultiplier_one

/-- Every nonpositive Fourier monomial `fourierLp ∞ (-(n : ℤ))` is a coanalytic inner
multiplier. -/
theorem isCoanalyticInnerMultiplier_fourierLp_neg_natCast (n : ℕ) :
    IsCoanalyticInnerMultiplier (AddCircle.fourierLp (T := 1) ∞ (-(n : ℤ))) := by
  rw [isCoanalyticInnerMultiplier_iff, star_fourierLp, neg_neg]
  exact isInnerMultiplier_fourierLp_natCast n

/-- Negative witness: `0` is not a coanalytic inner multiplier. -/
theorem not_isCoanalyticInnerMultiplier_zero :
    ¬ IsCoanalyticInnerMultiplier (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := by
  rw [isCoanalyticInnerMultiplier_iff, star_zero]; exact not_isInnerMultiplier_zero

/-- Coanalytic inner multipliers are closed under multiplication. -/
theorem IsCoanalyticInnerMultiplier.mul
    {I₁ I₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h₁ : IsCoanalyticInnerMultiplier I₁) (h₂ : IsCoanalyticInnerMultiplier I₂) :
    IsCoanalyticInnerMultiplier (I₁ * I₂) := by
  rw [isCoanalyticInnerMultiplier_iff, star_mul, mul_comm]
  exact IsInnerMultiplier.mul (isCoanalyticInnerMultiplier_iff.mp h₁)
    (isCoanalyticInnerMultiplier_iff.mp h₂)

/-- Scaling a coanalytic inner multiplier by $u \in S^1$ yields a coanalytic inner multiplier. -/
theorem IsCoanalyticInnerMultiplier.smul_circle (u : Circle)
    {I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hI : IsCoanalyticInnerMultiplier I) :
    IsCoanalyticInnerMultiplier ((u : ℂ) • I) := by
  have hu : star (u : ℂ) = ((u⁻¹ : Circle) : ℂ) := by
    rw [Circle.coe_inv]
    exact eq_inv_of_mul_eq_one_left (by
      rw [RCLike.star_def, Complex.conj_mul', Circle.norm_coe]; norm_num)
  rw [isCoanalyticInnerMultiplier_iff, star_smul, hu]
  exact IsInnerMultiplier.smul_circle u⁻¹ (isCoanalyticInnerMultiplier_iff.mp hI)

end OuterAndCoanalyticClasses

/-! ### Smirnoff division lemmas and Toeplitz preservation of outerness -/

section SmirnoffDivision

/-- **Smirnoff Division Lemma in $H^2(\mathbb{T})$.** If $g \in H^2(\mathbb{T})$ is outer and
$\varphi \in L^2(\mathbb{T})$ satisfies $\widehat{g\varphi}(n) = 0$ for all $n < 0$, then
$\varphi \in H^2(\mathbb{T})$. -/
theorem mem_hardySubmodule_of_isOuterHardy_mul_mem {g : HardySpace} (hg : IsOuterHardy g)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hneg : ∀ n : ℤ, n < 0 →
      AddCircle.fourierCoeff (fun t ↦ (g : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
          1))) t * φ t) n = 0) :
    φ ∈ hardySubmodule := by
  rw [mem_hardySubmodule_iff]
  intro m hm
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
  have hm_eq : m = -(n : ℤ) := by omega
  let v : L2T := star (AddCircle.fourierLp (T := 1) ∞ (n : ℤ) • φ)
  let L : HardySpace →L[ℂ] ℂ := (innerSL ℂ v).comp hardySubmodule.subtypeL
  have hL_eval (h : HardySpace) :
      L h = AddCircle.fourierCoeff (fun t ↦ (h : L2T) t * φ t) (-(n : ℤ)) := by
    change ⟪v, (h : L2T)⟫_ℂ = _
    rw [L2.inner_def, AddCircle.fourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star (AddCircle.fourierLp (T := 1) ∞ (n : ℤ) • φ),
      coeFn_fourierLp_smul (n : ℤ) φ] with t hv hs
    simp only [v, hv, hs, Pi.star_apply, RCLike.inner_apply, RCLike.star_def,
      starRingEnd_self_apply, neg_neg, smul_eq_mul]
    ring
  have htop : (⊤ : Submodule ℂ HardySpace) ≤ L.ker :=
    (isOuterHardy_iff.mp hg).2 ▸ Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hL_eval]
      have hae : (fun t : UnitAddCircle ↦ (((hardyShift ^ k) g : HardySpace) : L2T) t * φ t) =ᵐ[μT]
          fun t ↦ AddCircle.fourier (T := 1) (k : ℤ) t * ((g : L2T) t * φ t) := by
        rw [hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply]
        filter_upwards [coeFn_fourierLp_smul (k : ℤ) (g : L2T)] with t ht
        rw [ht, mul_assoc]
      rw [AddCircle.fourierCoeff_congr_ae hae, AddCircle.fourierCoeff]
      simp_rw [smul_eq_mul, neg_neg]
      have hint_eq : (∫ t : UnitAddCircle,
          AddCircle.fourier (T := 1) (n : ℤ) t *
            (AddCircle.fourier (T := 1) (k : ℤ) t * ((g : L2T) t * φ t)) ∂μT) =
          AddCircle.fourierCoeff (fun t ↦ (g : L2T) t * φ t) (-((n + k : ℕ) : ℤ)) := by
        rw [AddCircle.fourierCoeff]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp only [smul_eq_mul, neg_neg, Nat.cast_add, AddCircle.fourier_add]; ring
      rw [hint_eq]
      exact hneg (-((n + k : ℕ) : ℤ)) (by omega)) L.isClosed_ker
  have hL0 := LinearMap.mem_ker.mp (htop Submodule.mem_top (x := hardyBasis 0))
  rw [ContinuousLinearMap.coe_coe, hL_eval] at hL0
  have he0_ae : (fun t : UnitAddCircle ↦ (hardyBasis 0 : L2T) t * φ t) =ᵐ[μT] φ := by
    filter_upwards [AddCircle.coeFn_fourierLp (T := 1) 2 0] with t h0
    rw [coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
        one_mul]
  rwa [hm_eq, ← AddCircle.fourierCoeff_congr_ae he0_ae]

/-- **Multiplier Smirnoff Division Lemma.** If $b$ is an outer multiplier and $\varphi \in L^2$
satisfies $b \varphi \in H^2(\mathbb{T})$, then $\varphi \in H^2(\mathbb{T})$. -/
theorem mem_hardySubmodule_of_isOuterMultiplier_smul_mem
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : IsOuterMultiplier b)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hmem : (b • φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈ hardySubmodule) :
    φ ∈ hardySubmodule := by
  refine mem_hardySubmodule_of_isOuterHardy_mul_mem hb.2 fun n hn ↦ ?_
  have hae : (fun t : UnitAddCircle ↦
      ((toeplitz b (hardyBasis 0) : HardySpace) : L2T) t * φ t) =ᵐ[μT] ⇑(b • φ) := by
    filter_upwards [coe_toeplitz_hardyBasis_zero_ae hb.1, Lp.coeFn_lpSMul (r := 2) b φ]
      with t h1 h2
    rw [h1, h2, Pi.smul_apply', smul_eq_mul]
  rw [AddCircle.fourierCoeff_congr_ae hae]
  exact (mem_hardySubmodule_iff (b • φ)).mp hmem n hn

/-- **Coanalytic Smirnoff Division Lemma.** If $f \in (H^2)^\perp$ is coanalytic outer and
$\varphi \in L^2(\mathbb{T})$ satisfies $\widehat{f\varphi}(n) = 0$ for all $n \ge -1$, then
$\varphi \in (H^2)^\perp$. -/
theorem mem_hardySubmodule_orthogonal_of_isCoanalyticOuterHardy_mul_mem
    {f : ↥hardySubmoduleᗮ} (hf : IsCoanalyticOuterHardy f)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hnonneg : ∀ n : ℤ, -1 ≤ n →
      AddCircle.fourierCoeff (fun t ↦ (f : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
          1))) t * φ t) n = 0) :
    φ ∈ hardySubmoduleᗮ := by
  rw [mem_hardySubmodule_orthogonal_iff_fourierLp_neg_one_smul_star]
  refine mem_hardySubmodule_of_isOuterHardy_mul_mem hf fun n hn ↦ ?_
  let ψ : L2T := AddCircle.fourierLp (T := 1) ∞ (-1) • star φ
  have hae : (fun t : UnitAddCircle ↦
      ((coanalyticConjFlip f : HardySpace) : L2T) t * ψ t) =ᵐ[μT]
      fun t ↦ AddCircle.fourier (T := 1) (-2) t * star ((f : L2T) t * φ t) := by
    filter_upwards [coeFn_fourierLp_smul (-1) (star (f : L2T)),
      coeFn_fourierLp_smul (-1) (star φ), Lp.coeFn_star (f : L2T), Lp.coeFn_star φ]
      with t h1 h2 hsf hsφ
    rw [coe_coanalyticConjFlip, h1, hsf, Pi.star_apply]
    change AddCircle.fourier (T := 1) (-1) t * star ((f : L2T) t) * ψ t = _
    rw [h2, hsφ, Pi.star_apply,
      show AddCircle.fourier (T := 1) (-2 : ℤ) t = AddCircle.fourier (T :=
          1) (-1) t * AddCircle.fourier (T := 1) (-1) t by
        rw [← AddCircle.fourier_add]; norm_num,
      star_mul']
    ring
  have hfc : AddCircle.fourierCoeff (fun t ↦ AddCircle.fourier (T :=
      1) (-2) t * star ((f : L2T) t * φ t)) n =
      starRingEnd ℂ (AddCircle.fourierCoeff (fun t ↦ (f : L2T) t * φ t) (-(n + 2))) := by
    rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul, map_mul, neg_neg, RCLike.star_def]
    rw [← AddCircle.fourier_neg (n := n + 2), show (-(n + 2) : ℤ) = -n + -2 by ring,
      AddCircle.fourier_add, mul_assoc]
  rw [AddCircle.fourierCoeff_congr_ae hae, hfc, hnonneg (-(n + 2)) (by omega), map_zero]

/-- **Coanalytic Multiplier Smirnoff Division Lemma.** If $b$ is a coanalytic outer multiplier and
$\varphi \in L^2$ satisfies $b \varphi \in (H^2)^\perp$, then $\varphi \in (H^2)^\perp$. -/
theorem mem_hardySubmodule_orthogonal_of_isCoanalyticOuterMultiplier_smul_mem
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : IsCoanalyticOuterMultiplier b)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hmem : (b • φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈ hardySubmoduleᗮ) :
    φ ∈ hardySubmoduleᗮ := by
  rw [mem_hardySubmodule_orthogonal_iff_fourierLp_neg_one_smul_star]
  refine mem_hardySubmodule_of_isOuterMultiplier_smul_mem hb ?_
  have hrel : (star b • (AddCircle.fourierLp (T := 1) ∞ (-1) • star φ) : L2T) =
      AddCircle.fourierLp (T := 1) ∞ (-1) • star (b • φ) := by
    rw [star_lpSMul, lpSMul_lpSMul, lpSMul_lpSMul, mul_comm (star b)]
  rw [hrel]
  exact fourierLp_neg_one_smul_star_mem_hardySubmodule hmem

private abbrev shiftSpanClosure (x : HardySpace) : Submodule ℂ HardySpace :=
  (Submodule.span ℂ (Set.range fun n : ℕ ↦ (hardyShift ^ n) x)).topologicalClosure

private lemma hardyShift_mem_shiftSpanClosure (x : HardySpace) :
    ∀ y ∈ shiftSpanClosure x, hardyShift y ∈ shiftSpanClosure x := by
  have hle : shiftSpanClosure x ≤ (shiftSpanClosure x).comap hardyShift.toLinearMap :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
      rintro _ ⟨n, rfl⟩
      change hardyShift ((hardyShift ^ n) x) ∈ shiftSpanClosure x
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n + 1, by
        change (hardyShift ^ (n + 1)) x = hardyShift ((hardyShift ^ n) x)
        rw [pow_succ', mul_apply_eq_comp]⟩))
      ((Submodule.isClosed_topologicalClosure _).preimage hardyShift.continuous)
  exact fun y hy ↦ hle hy

private lemma hardyShift_pow_mem_shiftSpanClosure (x : HardySpace) (m : ℕ) {y : HardySpace}
    (hy : y ∈ shiftSpanClosure x) : (hardyShift ^ m) y ∈ shiftSpanClosure x := by
  induction m with
  | zero => simpa using hy
  | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hardyShift_mem_shiftSpanClosure x _ ih

private lemma toeplitz_mul_analytic {a b : LinfT} (hb : b ∈ hardyMultiplierAlgebra)
    (f : HardySpace) : toeplitz (a * b) f = toeplitz a (toeplitz b f) := by
  rw [← toeplitz_comp_of_analytic a b ((mem_hardyMultiplierAlgebra_iff b).mp hb)]; rfl

private lemma toeplitz_hardyShift_pow {b : LinfT} (hb : b ∈ hardyMultiplierAlgebra) (n : ℕ)
    (f : HardySpace) : toeplitz b ((hardyShift ^ n) f) = (hardyShift ^ n) (toeplitz b f) := by
  rw [hardyShift_pow, ← toeplitz_mul_analytic ((fourierLp_mem_hardyMultiplierAlgebra_iff n).mpr
      (Int.natCast_nonneg n)),
    mul_comm, toeplitz_mul_analytic hb]

/-- Multiplying an outer Hardy function by an outer multiplier produces an outer Hardy function. -/
theorem isOuterHardy_toeplitz_of_isOuterMultiplier
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : IsOuterMultiplier b)
    {f : HardySpace} (hf : IsOuterHardy f) :
    IsOuterHardy (toeplitz b f) := by
  have hne : toeplitz b f ≠ 0 := by
    intro h0
    have hcoe : ((toeplitz b f : HardySpace) : L2T) = 0 := by rw [h0]; rfl
    rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hb.1] at hcoe
    have hae : (fun t : UnitAddCircle ↦ b t * (f : L2T) t) =ᵐ[μT] 0 := by
      filter_upwards [Lp.multiplicationOperator_ae b (f : L2T), hcoe ▸ Lp.coeFn_zero ℂ 2 μT]
        with t h1 h2
      rw [h1, smul_eq_mul] at h2; exact h2
    obtain ⟨t, hmul, hb0, hf0⟩ :=
      (hae.and (hb.ae_ne_zero.and (HardySpace.ae_ne_zero hf.ne_zero))).exists
    exact mul_ne_zero hb0 hf0 hmul
  rw [isOuterHardy_iff]
  refine ⟨hne, ?_⟩
  let M : Submodule ℂ HardySpace := shiftSpanClosure (toeplitz b f)
  have hrange : ∀ x : HardySpace, toeplitz b x ∈ M := by
    have hle : (⊤ : Submodule ℂ HardySpace) ≤ M.comap (toeplitz b).toLinearMap :=
      (isOuterHardy_iff.mp hf).2 ▸
        Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
          rintro _ ⟨n, rfl⟩
          change toeplitz b ((hardyShift ^ n) f) ∈ M
          rw [toeplitz_hardyShift_pow hb.1]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
          ((Submodule.isClosed_topologicalClosure _).preimage (toeplitz b).continuous)
    exact fun x ↦ hle Submodule.mem_top
  have h0_mem : toeplitz b (hardyBasis 0) ∈ M := hrange (hardyBasis 0)
  rw [eq_top_iff, ← (isOuterHardy_iff.mp hb.2).2]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
    rintro _ ⟨m, rfl⟩; exact hardyShift_pow_mem_shiftSpanClosure _ m h0_mem)
    (Submodule.isClosed_topologicalClosure _)

/-- If $b \in H^\infty(\mathbb{T})$ and $T_b f$ is outer in $H^2(\mathbb{T})$, then $b$ is an
outer multiplier. -/
theorem isOuterMultiplier_of_toeplitz_eq_outer
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : b ∈ hardyMultiplierAlgebra)
    {f : HardySpace} (hbf : IsOuterHardy (toeplitz b f)) :
    IsOuterMultiplier b := by
  have hb0_ne : toeplitz b (hardyBasis 0) ≠ 0 := by
    intro h0
    have hcoe : ((toeplitz b (hardyBasis 0) : HardySpace) : L2T) = 0 := by rw [h0]; rfl
    have hbae : (b : UnitAddCircle → ℂ) =ᵐ[μT] 0 := by
      filter_upwards [coe_toeplitz_hardyBasis_zero_ae hb, hcoe ▸ Lp.coeFn_zero ℂ 2 μT]
        with t h1 h2
      exact h1.symm.trans h2
    have hb0 : b = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr hbae
    exact hbf.ne_zero (by rw [hb0, map_zero, zero_apply])
  refine ⟨hb, isOuterHardy_iff.mpr ⟨hb0_ne, ?_⟩⟩
  let M : Submodule ℂ HardySpace := shiftSpanClosure (toeplitz b (hardyBasis 0))
  have hrange : ∀ x : HardySpace, toeplitz b x ∈ M := by
    have hle : (⊤ : Submodule ℂ HardySpace) ≤ M.comap (toeplitz b).toLinearMap :=
      hardyBasis.dense_span ▸ Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
        rintro _ ⟨n, rfl⟩
        change toeplitz b (hardyBasis n) ∈ M
        rw [show hardyBasis n = (hardyShift ^ n) (hardyBasis 0) from by
            rw [hardyShift_pow_hardyBasis, Nat.add_zero],
          toeplitz_hardyShift_pow hb]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
        ((Submodule.isClosed_topologicalClosure _).preimage (toeplitz b).continuous)
    exact fun x ↦ hle Submodule.mem_top
  rw [eq_top_iff, ← (isOuterHardy_iff.mp hbf).2]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
    rintro _ ⟨m, rfl⟩; exact hardyShift_pow_mem_shiftSpanClosure _ m (hrange f))
    (Submodule.isClosed_topologicalClosure _)

/-- If $b \in H^\infty(\mathbb{T})$ and $T_b f$ is outer in $H^2(\mathbb{T})$, then $f$ is outer in
$H^2(\mathbb{T})$. -/
theorem isOuterHardy_of_toeplitz_eq_outer
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : b ∈ hardyMultiplierAlgebra)
    {f : HardySpace} (hbf : IsOuterHardy (toeplitz b f)) :
    IsOuterHardy f := by
  have hf_ne : f ≠ 0 := fun hf0 ↦ hbf.ne_zero (by rw [hf0, map_zero])
  let M : Submodule ℂ HardySpace := shiftSpanClosure f
  have hM_ne : M ≠ ⊥ := fun hbot ↦ hf_ne <| by
    have hmem : f ∈ M := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)
    rwa [hbot, Submodule.mem_bot] at hmem
  obtain ⟨θ, hθ_in, hθ_range⟩ := exists_isInnerMultiplier_range_eq_of_hardyShift_invariant M
    hM_ne (Submodule.isClosed_topologicalClosure _) (hardyShift_mem_shiftSpanClosure f)
  obtain ⟨g, hg⟩ : f ∈ (toeplitz θ).range :=
    hθ_range.symm ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)
  have hg' : toeplitz θ g = f := hg
  have hbf_mem : toeplitz b f ∈ M := by
    rw [← hθ_range]
    refine ⟨toeplitz b g, ?_⟩
    change toeplitz θ (toeplitz b g) = toeplitz b f
    rw [← toeplitz_mul_analytic hb, mul_comm,
      toeplitz_mul_analytic hθ_in.mem_hardyMultiplierAlgebra, hg']
  rw [isOuterHardy_iff]
  refine ⟨hf_ne, ?_⟩
  rw [eq_top_iff, ← (isOuterHardy_iff.mp hbf).2]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
    rintro _ ⟨m, rfl⟩; exact hardyShift_pow_mem_shiftSpanClosure f m hbf_mem)
    (Submodule.isClosed_topologicalClosure _)

/-- Products of outer multipliers are outer multipliers. -/
theorem IsOuterMultiplier.mul {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : IsOuterMultiplier a) (hb : IsOuterMultiplier b) : IsOuterMultiplier (a * b) :=
  ⟨mul_mem ha.1 hb.1, by
    rw [toeplitz_mul_analytic hb.1]; exact isOuterHardy_toeplitz_of_isOuterMultiplier ha hb.2⟩

/-- A product of two analytic multipliers is outer iff both factors are outer. -/
theorem isOuterMultiplier_mul_iff {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ hardyMultiplierAlgebra) (hb : b ∈ hardyMultiplierAlgebra) :
    IsOuterMultiplier (a * b) ↔ IsOuterMultiplier a ∧ IsOuterMultiplier b := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha', hb'⟩ ↦ ha'.mul hb'⟩
  have heq : IsOuterHardy (toeplitz a (toeplitz b (hardyBasis 0))) := by
    rw [← toeplitz_mul_analytic hb]; exact hab.2
  exact ⟨isOuterMultiplier_of_toeplitz_eq_outer ha heq,
    ⟨hb, isOuterHardy_of_toeplitz_eq_outer ha heq⟩⟩

end SmirnoffDivision

/-! ### Smirnoff outer quotient representation ($O_+^{-1} = H_{1+}/H_{2+}$) -/

section SmirnoffOuterQuotient

private lemma hardy_ae_eq_radialBoundaryValue {h : HardySpace}
    {v : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hv : ∀ᵐ t : UnitAddCircle ∂volume, ∃ L : ℂ, Complex.HasRadialBoundaryLimitAt v t L)
    (heq : ∀ (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1), h.diskFunction w = v.val ⟨w, hw⟩) :
    ∀ᵐ t ∂μT, (h : L2T) t = Complex.radialBoundaryValue v t := by
  obtain ⟨ns, hns, hseq⟩ := exists_radialSeq_tendsto_ae h
  filter_upwards [hseq, haar_vol ▸ hv] with t ht ⟨L, hL⟩
  have hL_seq : Tendsto (fun k ↦ h.diskFunction ((radialSeq (ns k) : ℂ) * toC t)) atTop (𝓝 L) :=
    ((Complex.hasRadialBoundaryLimitAt_iff.mp hL).comp
      (tendsto_radialSeq_nhdsLT.comp hns.tendsto_atTop)).congr fun k ↦ by
      simp only [Function.comp_apply, Complex.bcfZeroExtend_of_mem _
        (mul_circle_mem_ball (radialSeq_pos _) (radialSeq_lt_one _) _)]
      exact (heq _ (mul_circle_mem_ball (radialSeq_pos _) (radialSeq_lt_one _) _)).symm
  exact (tendsto_nhds_unique ht hL_seq).trans hL.radialBoundaryValue_eq.symm

/-- Any analytic multiplier $a \in H^\infty(\mathbb{T})$ whose disk function agrees on $B(0, 1)$
with an outer element $v \in H^\infty_b(B(0, 1))$ (`Complex.IsOuterElement`) is an outer
multiplier (`CircleHardy.IsOuterMultiplier`). -/
theorem isOuterMultiplier_of_isOuterElement
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ hardyMultiplierAlgebra)
    {v : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hv : Complex.IsOuterElement v)
    (heq : ∀ (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1),
      (toeplitz a (hardyBasis 0)).diskFunction w = v.val ⟨w, hw⟩) :
    IsOuterMultiplier a := by
  refine ⟨ha, ?_⟩
  let f : HardySpace := toeplitz a (hardyBasis 0)
  have hf_nz : ∀ w ∈ Metric.ball (0 : ℂ) 1, f.diskFunction w ≠ 0 := fun w hw ↦ by
    rw [heq w hw]; exact hv.1 ⟨w, hw⟩
  have hf_ne : f ≠ 0 := fun hf0 ↦ hf_nz 0 (mem_ball_self zero_lt_one) (by
    rw [HardySpace.diskFunction_apply_zero, hf0]
    change AddCircle.fourierCoeff ((0 : L2T) : UnitAddCircle → ℂ) 0 = 0
    rw [AddCircle.fourierCoeff_congr_ae (Lp.coeFn_zero ℂ 2 μT)]; simp [AddCircle.fourierCoeff])
  obtain ⟨b, s, g, hb, hs, hg, hfac⟩ := exists_canonical_factorization hf_ne
  obtain ⟨u_b, hb_eq⟩ := hb.eq_smul_one_of_forall_diskFunction_ne_zero fun w hw h0 ↦ by
    have hf0 := hf_nz w hw
    rw [hfac, diskFunction_toeplitz_apply hb.isInnerMultiplier.mem_hardyMultiplierAlgebra _
      (mem_ball_zero_iff.mp hw), h0, zero_mul] at hf0
    exact hf0 rfl
  let g' : HardySpace := (u_b : ℂ) • g
  have hfac' : f = toeplitz s g' := by
    rw [hfac, hb_eq, show toeplitz ((u_b : ℂ) • (1 : LinfT)) =
        (u_b : ℂ) • ContinuousLinearMap.id ℂ HardySpace from by
      rw [show (u_b : ℂ) • (1 : LinfT) = algebraMap ℂ _ (u_b : ℂ) from
          (Algebra.algebraMap_eq_smul_one _).symm, toeplitz_algebraMap],
      smul_apply, ContinuousLinearMap.id_apply, ← map_smul]
  have hf_rad : ∀ᵐ t ∂μT, (f : L2T) t = Complex.radialBoundaryValue v t :=
    hardy_ae_eq_radialBoundaryValue hv.2.1 heq
  have hg'_bd : ∀ᵐ t ∂μT, ‖(g' : L2T) t‖ = ‖Complex.radialBoundaryValue v t‖ := by
    have hf_ae : (f : L2T) =ᵐ[μT] ⇑(s • (g' : L2T)) := by
      rw [hfac', coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
        hs.isInnerMultiplier.mem_hardyMultiplierAlgebra, Lp.multiplicationOperator_apply]
    filter_upwards [hf_ae, Lp.coeFn_lpSMul (r := 2) s (g' : L2T),
      hs.isInnerMultiplier.ae_norm_eq_one, hf_rad] with t h1 h2 hs1 hrad
    rw [← hrad, h1, h2, Pi.smul_apply', smul_eq_mul, norm_mul, hs1, one_mul]
  have hg'_mem : MemLp (g' : L2T) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) ‖v‖
      (hg'_bd.mono fun t ht ↦ ht ▸ Complex.norm_radialBoundaryValue_le_norm v t)
  let g_inf : LinfT := hg'_mem.toLp (g' : L2T)
  have hg_alg : g_inf ∈ hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]
    intro n hn
    rw [AddCircle.fourierCoeff_congr_ae hg'_mem.coeFn_toLp]
    exact HardySpace.fourierCoeff_eq_zero g' hn
  have hg'_toe : toeplitz g_inf (hardyBasis 0) = g' := Subtype.ext <| Lp.ext <| by
    filter_upwards [coe_toeplitz_hardyBasis_zero_ae hg_alg, hg'_mem.coeFn_toLp] with t h1 h2
    exact h1.trans h2
  let G : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
    Complex.toHInftyBanachAlg ⟨g'.differentiableOn_diskFunction, ‖g_inf‖, norm_nonneg _,
      fun _ hw ↦ by rw [← hg'_toe]; exact norm_diskFunction_toeplitz_hardyBasis_zero_le hg_alg hw⟩
  have hS_bd {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
      ‖(toeplitz s (hardyBasis 0)).diskFunction w‖ ≤ 1 :=
    (norm_diskFunction_toeplitz_hardyBasis_zero_le
      hs.isInnerMultiplier.mem_hardyMultiplierAlgebra hw).trans hs.isInnerMultiplier.norm_eq_one.le
  let S : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
    Complex.toHInftyBanachAlg ⟨(toeplitz s (hardyBasis 0)).differentiableOn_diskFunction, 1,
      zero_le_one, fun _ hw ↦ hS_bd hw⟩
  have hS_norm : ‖S‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ hS_bd z.property
  have hv_fac : v = S * G := Subtype.ext <| by
    ext z
    change v.val z = (toeplitz s (hardyBasis 0)).diskFunction z.val * g'.diskFunction z.val
    rw [← diskFunction_toeplitz_apply hs.isInnerMultiplier.mem_hardyMultiplierAlgebra g'
        (mem_ball_zero_iff.mp z.property),
      ← hfac', heq z.val z.property]
  have hG_ne : G ≠ 0 := fun hG0 ↦ by
    have hv0 : v = 0 := by rw [hv_fac, hG0, mul_zero]
    exact hv.1 ⟨0, mem_ball_self zero_lt_one⟩ (by rw [hv0]; rfl)
  have hG_rad :
      ∀ᵐ t ∂μT, ‖Complex.radialBoundaryValue G t‖ = ‖Complex.radialBoundaryValue v t‖ := by
    have hg_eq := hardy_ae_eq_radialBoundaryValue (Complex.fatouRadialLimitProperty G)
      fun _ _ ↦ rfl
    filter_upwards [hg_eq, hg'_bd] with t hgt hgv
    rw [← hgt, hgv]
  obtain ⟨C_G, V_G, hC_G, hV_G, hG_fac⟩ := Complex.exists_inner_outer_mul_eq hG_ne
  have hVG_rad : ∀ᵐ t ∂volume,
      ‖Complex.radialBoundaryValue V_G t‖ = ‖Complex.radialBoundaryValue v t‖ := by
    filter_upwards [haar_vol.symm ▸ hG_rad, hC_G.2, hV_G.2.1] with t hGv ⟨LC, hLC, hnC⟩ ⟨LV, hLV⟩
    have hm := hLC.mul hLV
    rw [← hG_fac] at hm
    rw [← hGv, hm.radialBoundaryValue_eq, hLV.radialBoundaryValue_eq, norm_mul, hnC, one_mul]
  have hlog_eq : Real.log ‖V_G.val ⟨0, mem_ball_self zero_lt_one⟩‖ =
      Real.log ‖v.val ⟨0, mem_ball_self zero_lt_one⟩‖ := by
    rw [hV_G.2.2.2.2, hv.2.2.2.2]
    exact integral_congr_ae (hVG_rad.mono fun t ht ↦ by dsimp only; rw [ht])
  have hV_norm_eq : ‖V_G.val ⟨0, mem_ball_self zero_lt_one⟩‖ =
      ‖v.val ⟨0, mem_ball_self zero_lt_one⟩‖ :=
    Real.log_injOn_pos (norm_pos_iff.mpr (hV_G.1 _)) (norm_pos_iff.mpr (hv.1 _)) hlog_eq
  have hmul0 : ‖v.val ⟨0, mem_ball_self zero_lt_one⟩‖ =
      ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ * ‖C_G.val ⟨0, mem_ball_self zero_lt_one⟩‖ *
        ‖V_G.val ⟨0, mem_ball_self zero_lt_one⟩‖ := by
    have h0 := congrArg (fun F : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦
      F.val ⟨0, mem_ball_self zero_lt_one⟩) (show v =
          S * C_G * V_G by rw [hv_fac, hG_fac, mul_assoc])
    simp only [Subalgebra.coe_mul, FunLike.coe_mul, Pi.mul_apply] at h0
    rw [h0, norm_mul, norm_mul]
  have hprod1 : ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ * ‖C_G.val ⟨0, mem_ball_self zero_lt_one⟩‖
      = 1 :=
    mul_right_cancel₀ (norm_pos_iff.mpr (hV_G.1 _)).ne' (by linarith [hmul0, hV_norm_eq])
  have hS0_le : ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_coe_le_norm S.val _).trans hS_norm
  have hC0_le : ‖C_G.val ⟨0, mem_ball_self zero_lt_one⟩‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_coe_le_norm C_G.val _).trans hC_G.norm_le_one
  have hS0_norm : ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ = 1 := by
    refine le_antisymm hS0_le ?_
    calc (1 : ℝ)
        = ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ * ‖C_G.val ⟨0, mem_ball_self zero_lt_one⟩‖ :=
          hprod1.symm
      _ ≤ ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ * 1 :=
          mul_le_mul_of_nonneg_left hC0_le (norm_nonneg _)
      _ = ‖S.val ⟨0, mem_ball_self zero_lt_one⟩‖ := mul_one _
  let c₀ : ℂ := S.val ⟨0, mem_ball_self zero_lt_one⟩
  let u_s : Circle := ⟨c₀, mem_sphere_zero_iff_norm.mpr hS0_norm⟩
  let y : HardySpace := toeplitz s (hardyBasis 0)
  have hy_norm : ‖y‖ = 1 := by
    dsimp only [y]
    rw [norm_toeplitz_apply_eq_of_isInnerMultiplier hs.isInnerMultiplier,
      hardyBasis.orthonormal.1 0]
  have hy_inner : ⟪hardyBasis 0, y⟫_ℂ = c₀ := by
    rw [← HilbertBasis.repr_apply_apply, hardyBasis_repr, Nat.cast_zero,
      ← HardySpace.diskFunction_apply_zero]
    rfl
  have hy_orth : ⟪c₀ • hardyBasis 0, y - c₀ • hardyBasis 0⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, hy_inner,
      inner_self_eq_norm_sq_to_K, hardyBasis.orthonormal.1 0]; simp
  have hy_pyth : ‖y‖ ^ 2 = ‖c₀ • hardyBasis 0‖ ^ 2 + ‖y - c₀ • hardyBasis 0‖ ^ 2 := by
    have heq' : y = c₀ • hardyBasis 0 + (y - c₀ • hardyBasis 0) := by abel
    conv_lhs => rw [heq']
    rw [norm_add_sq (𝕜 := ℂ), hy_orth, RCLike.zero_re, mul_zero, add_zero]
  have hy_eq : y = c₀ • hardyBasis 0 := by
    rw [hy_norm, one_pow, norm_smul, hS0_norm, hardyBasis.orthonormal.1 0, mul_one, one_pow]
      at hy_pyth
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y - c₀ • hardyBasis 0)]))
  have hs_const : s = (u_s : ℂ) • 1 := Lp.ext <| by
    have h1 : (y : L2T) =ᵐ[μT] (s : UnitAddCircle → ℂ) :=
      coe_toeplitz_hardyBasis_zero_ae hs.isInnerMultiplier.mem_hardyMultiplierAlgebra
    have h2 : ((c₀ • hardyBasis 0 : HardySpace) : L2T) =ᵐ[μT] fun _ ↦ c₀ := by
      filter_upwards [Lp.coeFn_smul c₀ (hardyBasis 0 : L2T), AddCircle.coeFn_fourierLp (T := 1) 2 0]
        with t ht h0
      rw [Submodule.coe_smul_of_tower, ht, Pi.smul_apply, coe_hardyBasis,
          AddCircle.coe_fourierBasis,
        Nat.cast_zero, h0, AddCircle.fourier_zero, smul_eq_mul, mul_one]
    filter_upwards [h1, h2, Lp.coeFn_smul (u_s : ℂ) (1 : LinfT),
      Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht1 ht2 hsmul hone
    rw [← ht1, hy_eq, ht2, hsmul, Pi.smul_apply, hone, Pi.one_apply, smul_eq_mul, mul_one]
  exact isOuterHardy_of_canonical_factorization_const hb hg hfac hf_nz ⟨u_s, hs_const⟩

private lemma max_log_le_self {r : ℝ} (hr : 0 ≤ r) : max (Real.log r) 0 ≤ r := by
  refine max_le ?_ hr
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · exact (Real.log_le_sub_one_of_pos hrpos).trans (by linarith)

private lemma exp_neg_max_log_mul_le_one {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-max (Real.log r) 0) * r ≤ 1 := by
  rcases le_or_gt r 1 with hr1 | hr1
  · have hlog : Real.log r ≤ 0 := by
      rcases eq_or_lt_of_le hr with rfl | hrpos
      · simp
      · exact Real.log_nonpos hrpos.le hr1
    rw [max_eq_right hlog, neg_zero, Real.exp_zero, one_mul]; exact hr1
  · rw [max_eq_left (Real.log_nonneg hr1.le), Real.exp_neg, Real.exp_log (by positivity),
      inv_mul_cancel₀ (by positivity)]

/-- **Smirnoff Outer Quotient Representation in $H^2(\mathbb{T})$.** Every nonzero
$f \in H^2(\mathbb{T})$ can be written almost everywhere on $\mathbb{T}$ as $f = h_2 / h_1$
(equivalently $f h_1 = h_2$) with $h_1, h_2 \in H^\infty(\mathbb{T})$ nonzero almost everywhere and
$h_1$ an outer multiplier; moreover, whenever $f$ is outer in $H^2(\mathbb{T})$, $h_2$ is also an
outer multiplier. -/
theorem exists_hardyMultiplier_quotient_of_hardySpace {f : HardySpace} (hf : f ≠ 0) :
    ∃ h₁ h₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      h₁ ∈ hardyMultiplierAlgebra ∧ h₂ ∈ hardyMultiplierAlgebra ∧
      h₁ ≠ 0 ∧ h₂ ≠ 0 ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), h₁ t ≠ 0) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), h₂ t ≠ 0) ∧
      IsOuterMultiplier h₁ ∧
      (IsOuterHardy f → IsOuterMultiplier h₂) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t = h₂ t / h₁ t) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t * h₁ t = h₂ t) := by
  let u : UnitAddCircle → ℝ := fun t ↦ -max (Real.log ‖(f : L2T) t‖) 0
  have hu_int : Integrable u volume := by
    have hu_aesm : AEStronglyMeasurable u volume := by
      rw [haar_vol]; exact ((Real.measurable_log.comp_aemeasurable
        (Lp.aestronglyMeasurable (f : L2T)).norm.aemeasurable).max
        aemeasurable_const).neg.aestronglyMeasurable
    have hf_int : Integrable (fun t : UnitAddCircle ↦ ‖(f : L2T) t‖) volume := by
      rw [haar_vol]; exact ((Lp.memLp (f : L2T)).integrable one_le_two).norm
    refine hf_int.mono' hu_aesm (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (neg_nonpos.mpr (le_max_right _ _)), neg_neg]
    exact max_log_le_self (norm_nonneg _)
  have hu_le : ∀ᵐ s : UnitAddCircle ∂volume, u s ≤ 0 :=
    Eventually.of_forall fun s ↦ neg_nonpos.mpr (le_max_right _ _)
  obtain ⟨v, hv_norm, hv_bd, hv_outer⟩ :=
    Complex.exists_outer_exp_radialBoundaryValue_eq hu_int hu_le
  have hmem1 : MemLp (Complex.radialBoundaryValue v) ∞ μT := memLp_top_of_bound
    (haar_vol ▸ (Complex.integrable_radialBoundaryValue_hInfty v).aestronglyMeasurable)
    ‖v‖ (Eventually.of_forall (Complex.norm_radialBoundaryValue_le_norm v))
  let h₁ : LinfT := hmem1.toLp (Complex.radialBoundaryValue v)
  have hspec1 := mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend v).1
    (fun w _ ↦ Complex.norm_bcfZeroExtend_le_norm v w)
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq (a := h₁) (by
      filter_upwards [haar_vol ▸ hv_outer.2.1, hmem1.coeFn_toLp] with t ⟨L, hL⟩ ha
      rw [ha, hL.radialBoundaryValue_eq]
      exact (Complex.hasRadialBoundaryLimitAt_iff.mp hL).comp tendsto_radialSeq_nhdsLT)
  have hh₁_outer : IsOuterMultiplier h₁ :=
    isOuterMultiplier_of_isOuterElement hspec1.1 hv_outer fun w hw ↦ by
      rw [hspec1.2 w hw, Complex.bcfZeroExtend_of_mem _ hw]
  have hh₁_norm_ae : ∀ᵐ t ∂μT, ‖h₁ t‖ = Real.exp (u t) := by
    filter_upwards [hmem1.coeFn_toLp, haar_vol.symm ▸ hv_bd] with t ht hbd; rw [ht, hbd]
  let g₂ : HardySpace := toeplitz h₁ f
  have hg₂_coe : (g₂ : L2T) = h₁ • (f : L2T) := by
    dsimp only [g₂]; rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hspec1.1,
      Lp.multiplicationOperator_apply]
  have hg₂_ae : ∀ᵐ t ∂μT, (g₂ : L2T) t = h₁ t * (f : L2T) t := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) h₁ (f : L2T)] with t ht
    rw [hg₂_coe, ht, Pi.smul_apply', smul_eq_mul]
  have hg₂_mem : MemLp (g₂ : L2T) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (by
      filter_upwards [hg₂_ae, hh₁_norm_ae] with t ht hn1
      rw [ht, norm_mul, hn1]
      exact exp_neg_max_log_mul_le_one (norm_nonneg _))
  let h₂ : LinfT := hg₂_mem.toLp (g₂ : L2T)
  have hh₂_alg : h₂ ∈ hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]
    intro n hn
    rw [AddCircle.fourierCoeff_congr_ae hg₂_mem.coeFn_toLp]
    exact HardySpace.fourierCoeff_eq_zero g₂ hn
  have hh₂_eq_ae : ∀ᵐ t ∂μT, h₂ t = (f : L2T) t * h₁ t := by
    filter_upwards [hg₂_mem.coeFn_toLp, hg₂_ae] with t h2t hgt
    rw [h2t, hgt, mul_comm]
  have hh₂_ne_ae : ∀ᵐ t ∂μT, h₂ t ≠ 0 := by
    filter_upwards [hh₂_eq_ae, hh₁_outer.ae_ne_zero, HardySpace.ae_ne_zero hf] with t ht h1ne hfne
    rw [ht]; exact mul_ne_zero hfne h1ne
  have hh₂_ne : h₂ ≠ 0 := fun h0 ↦ by
    obtain ⟨t, ht0, htne⟩ := (hh₂_ne_ae.and (h0 ▸ Lp.coeFn_zero ℂ ∞ μT)).exists
    exact ht0 htne
  have hdiv_ae : ∀ᵐ t ∂μT, (f : L2T) t = h₂ t / h₁ t := by
    filter_upwards [hh₂_eq_ae, hh₁_outer.ae_ne_zero] with t ht h1ne
    rw [ht, mul_div_cancel_right₀ _ h1ne]
  have hh₂_outer : IsOuterHardy f → IsOuterMultiplier h₂ := fun hf_out ↦ by
    refine ⟨hh₂_alg, ?_⟩
    have htoe : toeplitz h₂ (hardyBasis 0) = g₂ := Subtype.ext <| Lp.ext <| by
      filter_upwards [coe_toeplitz_hardyBasis_zero_ae hh₂_alg, hg₂_mem.coeFn_toLp] with t h1 h2
      exact h1.trans h2
    rw [htoe]
    exact isOuterHardy_toeplitz_of_isOuterMultiplier hh₁_outer hf_out
  exact ⟨h₁, h₂, hspec1.1, hh₂_alg, hh₁_outer.ne_zero, hh₂_ne, hh₁_outer.ae_ne_zero,
    hh₂_ne_ae, hh₁_outer, hh₂_outer, hdiv_ae, hh₂_eq_ae.mono fun _ ht ↦ ht.symm⟩

/-- Specialized Smirnoff quotient representation for an outer Hardy function $f \in H^2(\mathbb{T})$
with both $h_1, h_2 \in H^\infty(\mathbb{T})$ outer multipliers ($O_+^{-1} = H_{1+}/H_{2+}$). -/
theorem exists_outerMultiplier_quotient_of_isOuterHardy
    {f : HardySpace} (hf : IsOuterHardy f) :
    ∃ h₁ h₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      IsOuterMultiplier h₁ ∧ IsOuterMultiplier h₂ ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t = h₂ t / h₁ t) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t * h₁ t = h₂ t) := by
  obtain ⟨h₁, h₂, _, _, _, _, _, _, hh₁, hh₂, hdiv, hmul⟩ :=
    exists_hardyMultiplier_quotient_of_hardySpace hf.ne_zero
  exact ⟨h₁, h₂, hh₁, hh₂ hf, hdiv, hmul⟩

/-- **Coanalytic Smirnoff Outer Quotient Representation.** For every nonzero $f \in (H^2)^\perp$,
$\overline{z}\overline{f} = h_2 / h_1$ almost everywhere with $h_1, h_2 \in H^\infty(\mathbb{T})$
nonzero almost everywhere and $h_1$ an outer multiplier (and $h_2$ an outer multiplier whenever
$f$ is coanalytic outer). Equivalently, $f = \overline{z}\,(\overline{h_2}/\overline{h_1})$
with coanalytic multipliers $\overline{h_1}, \overline{h_2} \in \overline{H^\infty(\mathbb{T})}$. -/
theorem exists_hardyMultiplier_quotient_of_orthogonal
    {f : ↥hardySubmoduleᗮ} (hf : f ≠ 0) :
    ∃ h₁ h₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      h₁ ∈ hardyMultiplierAlgebra ∧ h₂ ∈ hardyMultiplierAlgebra ∧
      h₁ ≠ 0 ∧ h₂ ≠ 0 ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), h₁ t ≠ 0) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), h₂ t ≠ 0) ∧
      IsOuterMultiplier h₁ ∧
      (IsCoanalyticOuterHardy f → IsOuterMultiplier h₂) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        AddCircle.fourier (T := 1) (-1) t * star ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
            1))) t) =
          h₂ t / h₁ t) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
          AddCircle.fourier (T := 1) (-1) t * (star (h₂ t) / star (h₁ t))) := by
  have hcf_ne : coanalyticConjFlip f ≠ 0 := fun h0 ↦ hf <| by
    have := congrArg coanalyticConjFlipSymm h0; simpa using this
  obtain ⟨h₁, h₂, hh₁_alg, hh₂_alg, hh₁_ne, hh₂_ne, hh₁_ae, hh₂_ae, hh₁_out, hh₂_out, hdiv, _⟩ :=
    exists_hardyMultiplier_quotient_of_hardySpace hcf_ne
  have hcf_ae : (fun t : UnitAddCircle ↦
      AddCircle.fourier (T :=
          1) (-1) t * star ((f : L2T) t)) =ᵐ[μT] ⇑(coanalyticConjFlip f : L2T) := by
    filter_upwards [coeFn_fourierLp_smul (-1) (star (f : L2T)), Lp.coeFn_star (f : L2T)]
      with t h1 h2
    rw [coe_coanalyticConjFlip, h1, h2, Pi.star_apply]
  have hdiv_neg : ∀ᵐ t ∂μT, AddCircle.fourier (T := 1) (-1) t * star ((f : L2T) t) = h₂ t / h₁ t :=
    hcf_ae.mono (fun _ ht ↦ ht) |>.mp (hdiv.mono fun _ h h2 ↦ h2.trans h)
  have hf_ae : ∀ᵐ t ∂μT,
      (f : L2T) t = AddCircle.fourier (T := 1) (-1) t * (star (h₂ t) / star (h₁ t)) := by
    filter_upwards [hdiv_neg] with t ht
    have hst := congrArg (starRingEnd ℂ) ht
    simp only [map_mul, map_div₀, RCLike.star_def, starRingEnd_self_apply, ←
        AddCircle.fourier_neg, neg_neg]
      at hst
    calc (f : L2T) t
        = (AddCircle.fourier (T := 1) (-1) t * AddCircle.fourier (T := 1) 1 t) * (f : L2T) t := by
          rw [fourier_neg_mul_fourier, one_mul]
      _ = AddCircle.fourier (T := 1) (-1) t * (AddCircle.fourier (T := 1) 1 t * (f : L2T) t) :=
          mul_assoc _ _ _
      _ = AddCircle.fourier (T := 1) (-1) t * (starRingEnd ℂ (h₂ t) / starRingEnd ℂ (h₁ t)) := by
          rw [hst]
  exact ⟨h₁, h₂, hh₁_alg, hh₂_alg, hh₁_ne, hh₂_ne, hh₁_ae, hh₂_ae, hh₁_out, hh₂_out, hdiv_neg,
    hf_ae⟩

/-- Specialized coanalytic quotient representation for a coanalytic outer function
$f \in (H^2)^\perp$: both $h_1$ and $h_2$ are outer multipliers. -/
theorem exists_outerMultiplier_quotient_of_isCoanalyticOuterHardy
    {f : ↥hardySubmoduleᗮ} (hf : IsCoanalyticOuterHardy f) :
    ∃ h₁ h₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      IsOuterMultiplier h₁ ∧ IsOuterMultiplier h₂ ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        AddCircle.fourier (T := 1) (-1) t * star ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
            1))) t) =
          h₂ t / h₁ t) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
          AddCircle.fourier (T := 1) (-1) t * (star (h₂ t) / star (h₁ t))) := by
  obtain ⟨h₁, h₂, _, _, _, _, _, _, hh₁, hh₂, hdiv, hf_ae⟩ :=
    exists_hardyMultiplier_quotient_of_orthogonal hf.ne_zero
  exact ⟨h₁, h₂, hh₁, hh₂ hf, hdiv, hf_ae⟩

end SmirnoffOuterQuotient

/-! ### Inner–outer factorization in $H^2_+$ / $H^2_-$ and $H^1 \cap \overline{H^1_0} = \{0\}$ -/

section InnerOuterAndH1Uniqueness

/-- **Inner–Outer Factorization in $H^2(\mathbb{T})$.** Every nonzero $f \in H^2(\mathbb{T})$
factors as $f = T_I O$ with $I$ an inner multiplier and $O \in H^2(\mathbb{T})$ outer. -/
theorem exists_inner_outer_factorization {f : HardySpace} (hf : f ≠ 0) :
    ∃ (I_p : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (O_p : HardySpace),
      IsInnerMultiplier I_p ∧ IsOuterHardy O_p ∧ f = toeplitz I_p O_p := by
  obtain ⟨b, s, g, hb, hs, hg, hfac⟩ := exists_canonical_factorization hf
  exact ⟨b * s, g, hb.isInnerMultiplier.mul hs.isInnerMultiplier, hg, by
    rw [hfac, ← toeplitz_mul_analytic hs.isInnerMultiplier.mem_hardyMultiplierAlgebra g]⟩

/-- **Coanalytic Inner–Outer Factorization in $(H^2)^\perp$.** Every nonzero $f \in (H^2)^\perp$
factors in $L^2(\mathbb{T})$ as $f = I_- O_-$ with $I_-$ a coanalytic inner multiplier and
$O_- \in (H^2)^\perp$ coanalytic outer. -/
theorem exists_coanalytic_inner_outer_factorization
    {f : ↥hardySubmoduleᗮ} (hf : f ≠ 0) :
    ∃ (I_m : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (O_m : ↥hardySubmoduleᗮ),
      IsCoanalyticInnerMultiplier I_m ∧ IsCoanalyticOuterHardy O_m ∧
      (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
        I_m • (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  have hcf_ne : coanalyticConjFlip f ≠ 0 := fun h0 ↦ hf <| by
    have := congrArg coanalyticConjFlipSymm h0; simpa using this
  obtain ⟨I_p, O_p, hIp, hOp, hfac⟩ := exists_inner_outer_factorization hcf_ne
  refine ⟨star I_p, coanalyticConjFlipSymm O_p, by simpa [IsCoanalyticInnerMultiplier] using hIp,
    by simpa [IsCoanalyticOuterHardy] using hOp, ?_⟩
  have hcoe_cf : (coanalyticConjFlip f : L2T) = I_p • (O_p : L2T) := by
    rw [hfac, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hIp.mem_hardyMultiplierAlgebra,
      Lp.multiplicationOperator_apply]
  calc (f : L2T)
      = (coanalyticConjFlipSymm (coanalyticConjFlip f) : L2T) :=
        congrArg Subtype.val (coanalyticConjFlipSymm_coanalyticConjFlip f).symm
    _ = AddCircle.fourierLp (T := 1) ∞ (-1) • star (I_p • (O_p : L2T)) := by
        rw [coe_coanalyticConjFlipSymm, hcoe_cf]
    _ = star I_p • (AddCircle.fourierLp (T := 1) ∞ (-1) • star (O_p : L2T)) := by
        rw [star_lpSMul, lpSMul_lpSMul, lpSMul_lpSMul, mul_comm (star I_p)]
    _ = star I_p • (coanalyticConjFlipSymm O_p : L2T) := rfl

/-- **Hardy Uniqueness $H^1(\mathbb{T}) \cap \overline{H^1_0(\mathbb{T})} = \{0\}$.** If
$\varphi_1, \varphi_2 : \mathbb{T} \to \mathbb{C}$ agree almost everywhere, $\varphi_1$ is
integrable with vanishing strictly negative Fourier coefficients, and $\varphi_2$ has vanishing
nonnegative Fourier coefficients, then $\varphi_1 = 0$ almost everywhere. -/
theorem ae_eq_zero_of_fourierCoeff_neg_of_fourierCoeff_nonneg
    {φ₁ φ₂ : UnitAddCircle → ℂ} (hφ₁ : Integrable φ₁ (AddCircle.haarAddCircle (T := 1)))
    (hneg : ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff φ₁ n = 0)
    (hnonneg : ∀ n : ℤ, 0 ≤ n → AddCircle.fourierCoeff φ₂ n = 0)
    (hae : φ₁ =ᵐ[AddCircle.haarAddCircle (T := 1)] φ₂) :
    φ₁ =ᵐ[AddCircle.haarAddCircle (T := 1)] 0 :=
  hφ₁.ae_eq_zero_of_forall_fourierCoeff_eq_zero fun n ↦ by
    rcases lt_or_ge n 0 with hn | hn
    · exact hneg n hn
    · rw [AddCircle.fourierCoeff_congr_ae hae]; exact hnonneg n hn

/-- **Shifted Hardy Uniqueness
$H^1(\mathbb{T}) \cap \overline{z}\overline{H^1_0(\mathbb{T})} = \{0\}$.**
If $\varphi_1, \varphi_2 : \mathbb{T} \to \mathbb{C}$ agree almost everywhere, $\varphi_1$ is
integrable with vanishing Fourier coefficients for $n < 0$, and $\varphi_2$ has vanishing Fourier
coefficients for $n \ge -1$, then $\varphi_1 = 0$ almost everywhere. -/
theorem ae_eq_zero_of_fourierCoeff_neg_of_fourierCoeff_nonneg_sub_one
    {φ₁ φ₂ : UnitAddCircle → ℂ} (hφ₁ : Integrable φ₁ (AddCircle.haarAddCircle (T := 1)))
    (hneg : ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff φ₁ n = 0)
    (hnonneg : ∀ n : ℤ, -1 ≤ n → AddCircle.fourierCoeff φ₂ n = 0)
    (hae : φ₁ =ᵐ[AddCircle.haarAddCircle (T := 1)] φ₂) :
    φ₁ =ᵐ[AddCircle.haarAddCircle (T := 1)] 0 :=
  ae_eq_zero_of_fourierCoeff_neg_of_fourierCoeff_nonneg hφ₁ hneg
    (fun n hn ↦ hnonneg n (by omega)) hae

end InnerOuterAndH1Uniqueness

end CircleHardy
