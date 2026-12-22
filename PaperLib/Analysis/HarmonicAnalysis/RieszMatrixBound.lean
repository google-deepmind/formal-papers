/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.RieszTensorReflection
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import PaperLib.Analysis.HarmonicAnalysis.HeatWalkProcesses
import PaperLib.Analysis.HarmonicAnalysis.HeatWalkMoments
import PaperLib.Analysis.HarmonicAnalysis.HeatPairingLimit
import PaperLib.Analysis.HarmonicAnalysis.HeatWalkPairing
import PaperLib.Analysis.HarmonicAnalysis.BurkholderRegularizedHessian
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Duality
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sharp $L^p$ Bound for the Matrix Riesz Tensor Operator

This module proves the sharp $L^p$ operator-norm bound
$\|(\mathcal{R} \otimes \mathcal{R})_{M_d}\|_{L^p \to L^p} \le p^* - 1$ for the matrix Riesz
tensor operator `MeasureTheory.rieszTensorMatrixLp` on $L^p(\mathbb{R}^d, \mathbb{R}^{d \times d})$
for all $d \ge 2$ and $1 < p < \infty$, where $p^* = \max(p, p / (p - 1))$.

For $p \ge 2$, the proof pairs matrix-valued Schwartz functions $F, G$ along the backward
heat-extension martingale `heatWalkM` and its dual-transpose subordinated Rademacher martingale
`heatWalkN`, passes to the limit $N \to \infty$ via `tendsto_heatWalk_pairing_T`,
`heatWalk_pairing_tail_small`, Hölder's inequality,
`integral_burkholder_heatWalk_negTranspose_ball_le`, and `tendsto_heatWalkM_rpow_integral`,
sends $T \to \infty$ via `tendsto_heatPairing_top`, and
extends from Schwartz functions to $L^p$ and $L^{p'}$ by Schwartz density and $L^p$--$L^{p'}$
duality. For $1 < p < 2$, the bound follows by passing to the Hölder conjugate exponent
$q = p / (p - 1) > 2$ via the $L^p$--$L^{p'}$ symmetry of `MeasureTheory.rieszTensorMatrixLp`.

## Main results

* `PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_apply_of_memLp`: agreement almost everywhere
  between `MeasureTheory.rieszTensorMatrixLp` at exponent $p$ and at exponent $2$ on $L^2 \cap L^p$.
* `PaperLib.HarmonicAnalysis.integral_inner_rieszTensorMatrixLp`: $L^p$--$L^{p'}$ symmetry of
  `MeasureTheory.rieszTensorMatrixLp`.
* `PaperLib.HarmonicAnalysis.rieszTensorMatrixLp_opNorm_le`: sharp operator-norm bound
  $\|(\mathcal{R} \otimes \mathcal{R})_{M_d}\|_{L^p \to L^p} \le p^* - 1$ for $1 < p < \infty$.
* `PaperLib.HarmonicAnalysis.rieszTensorMatrixSharpBound`: proof of
  `MeasureTheory.RieszTensorMatrixSharpBound d hd` for every $d \ge 2$.

## References

* R. Bañuelos and G. Wang, *Sharp inequalities for martingales with applications to the
  Beurling--Ahlfors and Riesz transforms*, Duke Math. J. **80** (1995), 575--600.
* F. Nazarov and A. Volberg, *Heating of the Ahlfors--Beurling operator and estimates of its
  norm*, St. Petersburg Math. J. **15** (2004), 563--573.

All results are proved under standard Lean axioms.
* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace SchwartzMap

namespace PaperLib.HarmonicAnalysis

/-! ### Private $L^p$ projection, duality, and Minkowski helpers -/

private lemma coeFn_compLpL {α E₁ E₂ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E₁ →L[𝕜] E₂) (f : Lp E₁ p μ) :
    (T.compLpL p μ f : α → E₂) =ᵐ[μ] fun x ↦ T (f x) :=
  T.coeFn_compLp f

private lemma coeFn_compLpL_proj {α 𝕜 ι : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (i : ι) (F : Lp (EuclideanSpace 𝕜 ι) p μ) :
    ((EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).compLpL p μ F : α → 𝕜) =ᵐ[μ]
      fun x ↦ F x i :=
  coeFn_compLpL p (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜) F

private lemma compLpL_proj_toLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (F : Lp (EuclideanSpace ℝ (Fin d × Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hF : MemLp (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) p volume)
    (q : Fin d × Fin d) :
    (((EuclideanSpace.proj q : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).comp_memLp' hF).ae_eq
      (coeFn_compLpL 2 (EuclideanSpace.proj q : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ)
        F).symm).toLp
      ((EuclideanSpace.proj q : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL 2 volume F) =
      (EuclideanSpace.proj q : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume
        (hF.toLp F) := by
  apply Lp.ext
  have hmem : MemLp
      (((EuclideanSpace.proj q : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL 2 volume F :
        EuclideanSpace ℝ (Fin d) → ℝ)) p volume :=
    ((EuclideanSpace.proj q : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).comp_memLp' hF).ae_eq
      (coeFn_compLpL 2 (EuclideanSpace.proj q : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ)
        F).symm
  filter_upwards [hmem.coeFn_toLp, coeFn_compLpL_proj 2 q F,
    coeFn_compLpL_proj p q (hF.toLp F), hF.coeFn_toLp] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

private lemma integrable_mul_of_holder_real {d : ℕ} {p q : ℝ≥0∞} [p.HolderConjugate q]
    (f : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (g : Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun x ↦ f x * g x) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [← memLp_one_iff_integrable]
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (f := (f : _ → ℝ)) (g := (g : _ → ℝ))
    (p := p) (q := q) (fun a b : ℝ ↦ a * b) 1 continuous_mul
    (ae_of_all _ fun x ↦ by simp [norm_mul]) zero_lt_one
  simp only [ENNReal.coe_one, one_mul] at h
  exact (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
    (h.trans_lt (ENNReal.mul_lt_top (Lp.memLp f).eLpNorm_lt_top (Lp.memLp g).eLpNorm_lt_top))

private lemma integrable_inner_of_holder_mat {d : ℕ} {p q : ℝ≥0∞} [p.HolderConjugate q]
    (F : Lp (EuclideanSpace ℝ (Fin d × Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (G : Lp (EuclideanSpace ℝ (Fin d × Fin d)) q (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun x ↦ inner ℝ (F x) (G x)) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [← memLp_one_iff_integrable]
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (f := (F : _ → _)) (g := (G : _ → _))
    (p := p) (q := q) (fun a b : EuclideanSpace ℝ (Fin d × Fin d) ↦ inner ℝ a b) 1
    continuous_inner
    (ae_of_all _ fun x ↦ by simpa using norm_inner_le_norm (𝕜 := ℝ) (F x) (G x)) zero_lt_one
  simp only [ENNReal.coe_one, one_mul] at h
  exact (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
    (h.trans_lt (ENNReal.mul_lt_top (Lp.memLp F).eLpNorm_lt_top (Lp.memLp G).eLpNorm_lt_top))

private lemma memLp_of_support_subset_ne_top {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {q : ℝ≥0∞} {g : α → E} {s : Set α}
    (hs : μ s ≠ ∞) (hsupp : ∀ x, x ∉ s → g x = 0) (hg : MemLp g ∞ μ) :
    MemLp g q μ := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [memLp_zero_iff]
    refine ⟨hg.aestronglyMeasurable, lt_of_le_of_lt (measure_mono fun x hx ↦ ?_) hs.lt_top⟩
    by_contra hxs
    simp [hsupp x hxs] at hx
  let s' := toMeasurable μ s
  have hs'_meas : MeasurableSet s' := measurableSet_toMeasurable μ s
  have hs'_top : μ s' < ∞ := by
    rw [measure_toMeasurable]
    exact hs.lt_top
  have hEq : g = s'.indicator g := by
    ext x
    by_cases hx : x ∈ s'
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact hsupp x fun hxs ↦ hx (subset_toMeasurable μ s hxs)
  refine (memLp_iff_eLpNorm_of_ne_zero hq).2 ?_
  rw [hEq, eLpNorm_indicator_eq_eLpNorm_restrict hs'_meas.nullMeasurableSet]
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s') (p := q) (q := ∞)
    le_top (hg.aestronglyMeasurable.restrict (s := s'))
  have hrest : eLpNorm g ∞ (μ.restrict s') ≤ eLpNorm g ∞ μ :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hlt : eLpNorm g ∞ μ * μ s' ^ (1 / q.toReal - 1 / (∞ : ℝ≥0∞).toReal) < ∞ := by
    refine ENNReal.mul_lt_top hg.eLpNorm_lt_top ?_
    simp only [ENNReal.toReal_top, div_zero, sub_zero, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hs'_top.ne
  rw [Measure.restrict_apply_univ] at hle
  calc
    eLpNorm g q (μ.restrict s')
        ≤ eLpNorm g ∞ (μ.restrict s') * μ s' ^ (1 / q.toReal - 1 / (∞ : ℝ≥0∞).toReal) := hle
    _ ≤ eLpNorm g ∞ μ * μ s' ^ (1 / q.toReal - 1 / (∞ : ℝ≥0∞).toReal) := by gcongr
    _ < ∞ := hlt

/-! ### Compatibility on $L^2 \cap L^p$ and $L^p$--$L^{p'}$ symmetry -/

/-- On $L^2 \cap L^p$, `MeasureTheory.rieszTensorMatrixLp` agrees almost everywhere with the
$L^2$ matrix Riesz tensor operator. -/
theorem rieszTensorMatrixLp_apply_of_memLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d × Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hF : MemLp F p volume) :
    (MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top (hF.toLp F) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) =ᵐ[volume]
      MeasureTheory.rieszTensorMatrixLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F := by
  have : NeZero d := ⟨by omega⟩
  have hcoord : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ i l : Fin d,
        (MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top (hF.toLp F) x) (i, l) =
        (MeasureTheory.rieszTensorMatrixLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top F x)
          (i, l) :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun l ↦ by
      have hterm : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
          ∀ j : Fin d,
            MeasureTheory.rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
              (MeasureTheory.rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
                ((EuclideanSpace.proj (j, l) :
                  EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume (hF.toLp F))) x =
            MeasureTheory.rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) 2 (by norm_num)
              ENNReal.ofNat_ne_top
              (MeasureTheory.rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) 2 (by norm_num)
                ENNReal.ofNat_ne_top
                ((EuclideanSpace.proj (j, l) :
                  EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL 2 volume F)) x :=
        ae_all_iff.2 fun j ↦ by
          set Fjl2 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
            (EuclideanSpace.proj (j, l) :
              EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL 2 volume F
          have hFjl : MemLp (Fjl2 : EuclideanSpace ℝ (Fin d) → ℝ) p volume :=
            ((EuclideanSpace.proj (j, l) :
              EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).comp_memLp' hF).ae_eq
              (coeFn_compLpL 2 (EuclideanSpace.proj (j, l) :
                EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ) F).symm
          have hRj : (MeasureTheory.rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) p hp
              hp_top (hFjl.toLp Fjl2) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
              MeasureTheory.rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) 2 (by norm_num)
                ENNReal.ofNat_ne_top Fjl2 :=
            MeasureTheory.rieszTransformRealLp_apply_of_memLp
              (EuclideanSpace.single j (1 : ℝ)) p hp hp_top Fjl2 hFjl
          set Rj2 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
            MeasureTheory.rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) 2 (by norm_num)
              ENNReal.ofNat_ne_top Fjl2
          have hRj_mem : MemLp (Rj2 : EuclideanSpace ℝ (Fin d) → ℝ) p volume :=
            (Lp.memLp _).ae_eq hRj
          have hRj_eq : hRj_mem.toLp Rj2 =
              MeasureTheory.rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ)) p hp hp_top
                ((EuclideanSpace.proj (j, l) :
                  EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume (hF.toLp F)) := by
            rw [← compLpL_proj_toLp F hF (j, l)]
            exact Lp.ext (hRj_mem.coeFn_toLp.trans hRj.symm)
          have hRi := MeasureTheory.rieszTransformRealLp_apply_of_memLp
            (EuclideanSpace.single i (1 : ℝ)) p hp hp_top Rj2 hRj_mem
          rw [hRj_eq] at hRi
          exact hRi
      filter_upwards
        [MeasureTheory.rieszTensorMatrixLp_coord_ae d hd p hp hp_top (hF.toLp F) i l,
         MeasureTheory.rieszTensorMatrixLp_coord_ae d hd 2 (by norm_num) ENNReal.ofNat_ne_top F
           i l,
         hterm] with x h₁ h₂ h₃
      rw [h₁, h₂]
      exact Finset.sum_congr rfl fun j _ ↦ h₃ j
  filter_upwards [hcoord] with x hx
  ext ⟨i, l⟩
  exact hx i l

private lemma rieszTensorMatrixLp_toLp (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d))) :
    (MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top (F.toLp p volume) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) =ᵐ[volume]
      MeasureTheory.rieszTensorMatrixLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top
        (F.toLp 2 volume) := by
  let F2 := F.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let Fp := F.toLp p (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hF2 : (F2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) =ᵐ[volume] F :=
    F.coeFn_toLp (p := 2) two_ne_zero volume
  have hFp : (Fp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) =ᵐ[volume] F :=
    F.coeFn_toLp (p := p) (zero_lt_one.trans hp).ne' volume
  have hmem : MemLp (F2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d × Fin d)) p volume :=
    (Lp.memLp Fp).ae_eq (hFp.trans hF2.symm)
  have heq : hmem.toLp F2 = Fp := Lp.ext (hmem.coeFn_toLp.trans (hF2.trans hFp.symm))
  have h := rieszTensorMatrixLp_apply_of_memLp d hd p hp hp_top F2 hmem
  rwa [heq] at h

/-- $L^p$--$L^{p'}$ symmetry of `MeasureTheory.rieszTensorMatrixLp`. -/
theorem integral_inner_rieszTensorMatrixLp (d : ℕ) (hd : 2 ≤ d) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞)
    (F : Lp (EuclideanSpace ℝ (Fin d × Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (G : Lp (EuclideanSpace ℝ (Fin d × Fin d)) q (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∫ x, inner ℝ (MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top F x) (G x) =
      ∫ x, inner ℝ (F x) (MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top G x) := by
  have : NeZero d := ⟨by omega⟩
  let Rp : Fin d → Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ MeasureTheory.rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) p hp hp_top
  let Rq : Fin d → Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ MeasureTheory.rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ)) q hq hq_top
  let F_ : Fin d → Fin d → Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun j l ↦ (EuclideanSpace.proj (j, l) :
      EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL p volume F
  let G_ : Fin d → Fin d → Lp ℝ q (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun i l ↦ (EuclideanSpace.proj (i, l) :
      EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ).compLpL q volume G
  have hL : ∫ x, inner ℝ (MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top F x) (G x) =
      ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∫ x, Rp i (Rp j (F_ j l)) x * G_ i l x := by
    have h1 : (fun x ↦ inner ℝ (MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top F x) (G x))
        =ᵐ[volume] fun x ↦ ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          Rp i (Rp j (F_ j l)) x * G_ i l x := by
      filter_upwards
        [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun l ↦
          MeasureTheory.rieszTensorMatrixLp_coord_ae d hd p hp hp_top F i l,
         ae_all_iff.2 fun i ↦ ae_all_iff.2 fun l ↦ coeFn_compLpL_proj q (i, l) G]
        with x h₁ h₂
      rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, h₁ i l, ← h₂ i l, mul_comm, Finset.sum_mul]
    rw [integral_congr_ae h1, integral_finsetSum _ fun l _ ↦
        integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          integrable_mul_of_holder_real _ _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        integrable_mul_of_holder_real _ _]
    refine Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum _ fun j _ ↦ integrable_mul_of_holder_real _ _
  have hR : ∫ x, inner ℝ (F x) (MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top G x) =
      ∑ l : Fin d, ∑ j : Fin d, ∑ i : Fin d, ∫ x, F_ j l x * Rq j (Rq i (G_ i l)) x := by
    have h1 : (fun x ↦ inner ℝ (F x) (MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top G x))
        =ᵐ[volume] fun x ↦ ∑ l : Fin d, ∑ j : Fin d, ∑ i : Fin d,
          F_ j l x * Rq j (Rq i (G_ i l)) x := by
      filter_upwards
        [ae_all_iff.2 fun j ↦ ae_all_iff.2 fun l ↦
          MeasureTheory.rieszTensorMatrixLp_coord_ae d hd q hq hq_top G j l,
         ae_all_iff.2 fun j ↦ ae_all_iff.2 fun l ↦ coeFn_compLpL_proj p (j, l) F]
        with x h₁ h₂
      rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, h₁ j l, ← h₂ j l, mul_comm, Finset.mul_sum]
    rw [integral_congr_ae h1, integral_finsetSum _ fun l _ ↦
        integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦
          integrable_mul_of_holder_real _ _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦
        integrable_mul_of_holder_real _ _]
    refine Finset.sum_congr rfl fun j _ ↦
      integral_finsetSum _ fun i _ ↦ integrable_mul_of_holder_real _ _
  rw [hL, hR]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_mul_rieszTransformRealLp (EuclideanSpace.single i (1 : ℝ))
      hp hp_top hq hq_top (Rp j (F_ j l)) (G_ i l),
    MeasureTheory.integral_mul_rieszTransformRealLp (EuclideanSpace.single j (1 : ℝ))
      hp hp_top hq hq_top (F_ j l) (Rq i (G_ i l)),
    neg_neg]

/-! ### Hölder, Minkowski, and heat-walk pairing bounds for $p \ge 2$ -/

private lemma holder_exponent_properties {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    1 < q ∧ q ≠ ∞ ∧ 1 < q.toReal ∧ Real.HolderConjugate p.toReal q.toReal := by
  have hq_top : q ≠ ∞ := by
    intro hq
    have hp1 : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one q p).1 hq
    exact hp.ne' hp1
  have hq_gt : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hq_real : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq_gt
  have hinv_enn : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hp_inv_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hpq.ne_zero
  have hq_inv_top : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hpq.symm.ne_zero
  have hinv : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
    have h := congrArg ENNReal.toReal hinv_enn
    rwa [ENNReal.toReal_add hp_inv_top hq_inv_top, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_one] at h
  have hr_conj : Real.HolderConjugate p.toReal q.toReal :=
    Real.holderConjugate_iff.mpr ⟨hp_real, by simpa [one_div] using hinv⟩
  exact ⟨hq_gt, hq_top, hq_real, hr_conj⟩

private lemma rpow_integral_add_const_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 1 ≤ r)
    (hf : MemLp f (ENNReal.ofReal r) μ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∫ x, (f x + ε) ^ r ∂μ) ^ (1 / r) ≤
      (∫ x, f x ^ r ∂μ) ^ (1 / r) + ε * (μ Set.univ).toReal ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hr
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hptop : p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : p.toReal = r := ENNReal.toReal_ofReal hr0.le
  have hconst_mem : MemLp (fun _ : α ↦ ε) p μ := memLp_const ε
  have hsum_mem : MemLp (fun x ↦ f x + ε) p μ := hf.add hconst_mem
  have h_eq_rpow : ∀ (g : α → ℝ), (∀ x, 0 ≤ g x) → MemLp g p μ →
      (∫ x, g x ^ r ∂μ) ^ (1 / r) = (eLpNorm g p μ).toReal := fun g hg0 hg ↦ by
    have hint : Integrable (fun x ↦ ‖g x‖ ^ r) μ := by
      simpa [htoReal] using hg.integrable_norm_rpow hp0 hptop
    have h1 : ENNReal.ofReal (∫ x, ‖g x‖ ^ r ∂μ) = eLpNorm g p μ ^ r := by
      rw [eLpNorm_eq_eLpNorm' hp0 hptop hg.aestronglyMeasurable, htoReal,
        eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
        ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ ↦ by positivity)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
    have h2 := congr_arg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
      ← ENNReal.toReal_rpow] at h2
    have h3 := congr_arg (fun z : ℝ ↦ z ^ (1 / r)) h2
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hr0.ne', Real.rpow_one] at h3
    have hgn : (fun x ↦ g x ^ r) = fun x ↦ ‖g x‖ ^ r := by
      ext x; rw [Real.norm_of_nonneg (hg0 x)]
    rw [hgn, h3]
  have htri : eLpNorm (fun x ↦ f x + ε) p μ ≤ eLpNorm f p μ + eLpNorm (fun _ : α ↦ ε) p μ :=
    eLpNorm_add_le (f := f) (g := fun _ ↦ ε) hp1
  have htri_real : (eLpNorm (fun x ↦ f x + ε) p μ).toReal ≤
      (eLpNorm f p μ).toReal + (eLpNorm (fun _ : α ↦ ε) p μ).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hf.eLpNorm_lt_top.ne, hconst_mem.eLpNorm_lt_top.ne⟩) htri
    rwa [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hconst_mem.eLpNorm_lt_top.ne] at h
  have hconst_eq : (eLpNorm (fun _ : α ↦ ε) p μ).toReal = ε * (μ Set.univ).toReal ^ (1 / r) := by
    rw [eLpNorm_const' ε hp0 hptop, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hε, htoReal,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hε, ← ENNReal.toReal_rpow]
  rw [h_eq_rpow (fun x ↦ f x + ε) (fun x ↦ add_nonneg (hf0 x) hε) hsum_mem,
    h_eq_rpow f hf0 hf, ← hconst_eq]
  exact htri_real

private lemma heatWalkM_add_eps_ball_bound {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    {T ε R r : ℝ} (hr : 1 ≤ r) (hε : 0 ≤ ε) (N : ℕ) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∫ ω : RademacherSpace N d, (‖heatWalkM F T N N x ω‖ + ε) ^ r
        ∂(rademacherMeasure N d)) ^ (1 / r) ≤
      (∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂(rademacherMeasure N d)) ^
        (1 / r) +
      ε * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hr
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hptop : p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : p.toReal = r := ENNReal.toReal_ofReal hr0.le
  let ν := rademacherMeasure N d
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
  let μR : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict B
  have hμR_fin : IsFiniteMeasure μR :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hω_mink : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ ω : RademacherSpace N d, (‖heatWalkM F T N N x ω‖ + ε) ^ r ∂ν) ^ (1 / r) ≤
        (∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂ν) ^ (1 / r) + ε := by
    intro x
    let S : ℝ := Finset.univ.sup' Finset.univ_nonempty fun ω ↦ ‖heatWalkM F T N N x ω‖
    have hmem_ω : MemLp (fun ω ↦ ‖heatWalkM F T N N x ω‖) p ν := by
      have hm : MemLp (fun ω ↦ ‖heatWalkM F T N N x ω‖) ∞ ν :=
        memLp_top_of_bound (measurable_of_finite _).aestronglyMeasurable S
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact Finset.le_sup' (fun ω' ↦ ‖heatWalkM F T N N x ω'‖) (Finset.mem_univ ω))
      exact hm.mono_exponent le_top
    have h1 := rpow_integral_add_const_le (fun _ ↦ norm_nonneg _) hr hmem_ω hε
    have hν : (ν Set.univ).toReal = 1 := by simp [ν, measure_univ]
    rw [hν, Real.one_rpow, mul_one] at h1
    exact h1
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂ν) ^ (1 / r)
  have hA_cont : Continuous A := by
    have hsum : (fun x ↦ ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂ν) =
        fun x ↦ ∑ ω : RademacherSpace N d, ν.real {ω} * ‖heatWalkM F T N N x ω‖ ^ r := by
      ext x; rw [integral_fintype .of_finite]; simp [smul_eq_mul]
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (by positivity))
    rw [hsum]
    exact continuous_multiset_sum Finset.univ.val fun ω _ ↦
      continuous_const.mul ((continuous_heatWalkM F T N N ω).norm.rpow_const
        fun _ ↦ Or.inr hr0.le)
  have hA_mem : MemLp A p μR := by
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
      hA_cont.continuousOn
    refine MemLp.mono_exponent (memLp_top_of_bound hA_cont.aestronglyMeasurable C ?_) le_top
    refine ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_
    exact hC x (Metric.ball_subset_closedBall hx)
  have hstep1 : ∫ x in B, ∫ ω : RademacherSpace N d, (‖heatWalkM F T N N x ω‖ + ε) ^ r ∂ν ≤
      ∫ x in B, (A x + ε) ^ r := by
    have hpt : ∀ x, ∫ ω : RademacherSpace N d, (‖heatWalkM F T N N x ω‖ + ε) ^ r ∂ν ≤
        (A x + ε) ^ r := fun x ↦ by
      have h1 := Real.rpow_le_rpow
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
        (hω_mink x) hr0.le
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        one_div_mul_cancel hr0.ne', Real.rpow_one] at h1
      exact h1
    have hcont_l : Continuous (fun x ↦
        ∫ ω : RademacherSpace N d, (‖heatWalkM F T N N x ω‖ + ε) ^ r ∂ν) := by
      have hsum : (fun x ↦ ∫ ω : RademacherSpace N d, (‖heatWalkM F T N N x ω‖ + ε) ^ r ∂ν) =
          fun x ↦ ∑ ω : RademacherSpace N d, ν.real {ω} * (‖heatWalkM F T N N x ω‖ + ε) ^ r := by
        ext x; rw [integral_fintype .of_finite]; simp [smul_eq_mul]
      rw [hsum]
      exact continuous_multiset_sum Finset.univ.val fun ω _ ↦
        continuous_const.mul (((continuous_heatWalkM F T N N ω).norm.add
          continuous_const).rpow_const fun _ ↦ Or.inr hr0.le)
    have hint_l : Integrable (fun x ↦
        ∫ ω : RademacherSpace N d, (‖heatWalkM F T N N x ω‖ + ε) ^ r ∂ν) μR :=
      (hcont_l.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        Metric.ball_subset_closedBall
    have hint_r : Integrable (fun x ↦ (A x + ε) ^ r) μR :=
      (((hA_cont.add continuous_const).rpow_const
          fun _ ↦ Or.inr hr0.le).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
    exact integral_mono hint_l hint_r hpt
  have hstep2 : (∫ x in B, ∫ ω : RademacherSpace N d, (‖heatWalkM F T N N x ω‖ + ε) ^ r ∂ν) ^
      (1 / r) ≤ (∫ x in B, (A x + ε) ^ r) ^ (1 / r) :=
    Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
      hstep1 (by positivity)
  have hstep3 := rpow_integral_add_const_le
    (fun x ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) hr hA_mem hε
  have hA_rpow : (fun x ↦ A x ^ r) =
      fun x ↦ ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂ν := by
    ext x
    dsimp only [A]
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      one_div_mul_cancel hr0.ne', Real.rpow_one]
  rw [hA_rpow] at hstep3
  have hwhole : ∫ x in B, ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂ν ≤
      ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂ν := by
    have hint_whole : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂ν) volume := by
      have hsum : (fun x ↦ ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂ν) =
          fun x ↦ ∑ ω : RademacherSpace N d, ν.real {ω} * ‖heatWalkM F T N N x ω‖ ^ r := by
        ext x; rw [integral_fintype .of_finite]; simp [smul_eq_mul]
      rw [hsum]
      refine integrable_finsetSum Finset.univ fun ω _ ↦ ?_
      have hint_ω : Integrable (fun x ↦ ‖heatWalkM F T N N x ω‖ ^ r) volume := by
        simpa [htoReal] using (memLp_heatWalkM F T N N ω hp1).integrable_norm_rpow hp0 hptop
      exact hint_ω.const_mul _
    exact setIntegral_le_integral hint_whole
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)
  have hstep4 : (∫ x in B, ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂ν) ^ (1 / r) ≤
      (∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂ν) ^ (1 / r) :=
    Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
      hwhole (by positivity)
  have hvol : (μR Set.univ).toReal = (volume B).toReal := by
    rw [Measure.restrict_apply_univ]
  rw [hvol] at hstep3
  exact hstep2.trans (hstep3.trans (add_le_add hstep4 le_rfl))

private lemma heatWalk_ball_pairing_holder_le {d : ℕ}
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    {r s : ℝ} (hrs : Real.HolderConjugate r s) (T R : ℝ) (N : ℕ) :
    |∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN (negTransposeOp d (Fin d)) F T N N x ω)
            (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)| ≤
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ∫ ω : RademacherSpace N d,
          ‖heatWalkN (negTransposeOp d (Fin d)) F T N N x ω‖ ^ r
            ∂(rademacherMeasure N d)) ^ (1 / r) *
      (∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d, ‖heatWalkM G T N N x ω‖ ^ s ∂(rademacherMeasure N d)) ^
        (1 / s) := by
  have hr1 : 1 < r := hrs.lt
  have hs1 : 1 < s := hrs.symm.lt
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  let Φ := negTransposeOp d (Fin d)
  let ν := rademacherMeasure N d
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
  let μR : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict B
  have hμR_fin : IsFiniteMeasure μR :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let A_N : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (∫ ω : RademacherSpace N d, ‖heatWalkN Φ F T N N x ω‖ ^ r ∂ν) ^ (1 / r)
  let B_M : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (∫ ω : RademacherSpace N d, ‖heatWalkM G T N N x ω‖ ^ s ∂ν) ^ (1 / s)
  have hω_holder : ∀ x : EuclideanSpace ℝ (Fin d),
      |∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂ν| ≤ A_N x * B_M x := by
    intro x
    let SN : ℝ := Finset.univ.sup' Finset.univ_nonempty fun ω ↦ ‖heatWalkN Φ F T N N x ω‖
    let SM : ℝ := Finset.univ.sup' Finset.univ_nonempty fun ω ↦ ‖heatWalkM G T N N x ω‖
    have hN_mem : MemLp (fun ω ↦ ‖heatWalkN Φ F T N N x ω‖) (ENNReal.ofReal r) ν :=
      (memLp_top_of_bound (measurable_of_finite _).aestronglyMeasurable SN
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact Finset.le_sup' (fun ω' ↦ ‖heatWalkN Φ F T N N x ω'‖)
            (Finset.mem_univ ω))).mono_exponent
        le_top
    have hM_mem : MemLp (fun ω ↦ ‖heatWalkM G T N N x ω‖) (ENNReal.ofReal s) ν :=
      (memLp_top_of_bound (measurable_of_finite _).aestronglyMeasurable SM
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact Finset.le_sup' (fun ω' ↦ ‖heatWalkM G T N N x ω'‖)
            (Finset.mem_univ ω))).mono_exponent
        le_top
    have h1 : |∫ ω, inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂ν| ≤
        ∫ ω, ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖ ∂ν :=
      abs_integral_le_integral_abs.trans (integral_mono (.of_finite) (.of_finite) fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
    have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg hrs
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hN_mem hM_mem
    exact h1.trans h2
  have hAN_cont : Continuous A_N := by
    have hsum : (fun x ↦ ∫ ω : RademacherSpace N d, ‖heatWalkN Φ F T N N x ω‖ ^ r ∂ν) =
        fun x ↦ ∑ ω : RademacherSpace N d, ν.real {ω} * ‖heatWalkN Φ F T N N x ω‖ ^ r := by
      ext x; rw [integral_fintype .of_finite]; simp [smul_eq_mul]
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (by positivity))
    rw [hsum]
    exact continuous_multiset_sum Finset.univ.val fun ω _ ↦
      continuous_const.mul ((continuous_heatWalkN Φ F T N N ω).norm.rpow_const
        fun _ ↦ Or.inr hr0.le)
  have hBM_cont : Continuous B_M := by
    have hsum : (fun x ↦ ∫ ω : RademacherSpace N d, ‖heatWalkM G T N N x ω‖ ^ s ∂ν) =
        fun x ↦ ∑ ω : RademacherSpace N d, ν.real {ω} * ‖heatWalkM G T N N x ω‖ ^ s := by
      ext x; rw [integral_fintype .of_finite]; simp [smul_eq_mul]
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (by positivity))
    rw [hsum]
    exact continuous_multiset_sum Finset.univ.val fun ω _ ↦
      continuous_const.mul ((continuous_heatWalkM G T N N ω).norm.rpow_const
        fun _ ↦ Or.inr hs0.le)
  have hAN_mem : MemLp A_N (ENNReal.ofReal r) μR := by
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
      hAN_cont.continuousOn
    refine MemLp.mono_exponent (memLp_top_of_bound hAN_cont.aestronglyMeasurable C ?_) le_top
    refine ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
      hC x (Metric.ball_subset_closedBall hx)
  have hBM_mem : MemLp B_M (ENNReal.ofReal s) μR := by
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
      hBM_cont.continuousOn
    refine MemLp.mono_exponent (memLp_top_of_bound hBM_cont.aestronglyMeasurable C ?_) le_top
    refine ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
      hC x (Metric.ball_subset_closedBall hx)
  have hint_in : Integrable (fun x ↦
      ∫ ω : RademacherSpace N d, inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂ν)
      μR := by
    have hcont : Continuous (fun x ↦
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂ν) := by
      have hsum : (fun x ↦ ∫ ω : RademacherSpace N d,
            inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂ν) =
          fun x ↦ ∑ ω : RademacherSpace N d,
            ν.real {ω} * inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) := by
        ext x; rw [integral_fintype .of_finite]; simp [smul_eq_mul]
      rw [hsum]
      exact continuous_multiset_sum Finset.univ.val fun ω _ ↦
        continuous_const.mul ((continuous_heatWalkN Φ F T N N ω).inner
          (continuous_heatWalkM G T N N ω))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  have hint_prod : Integrable (fun x ↦ A_N x * B_M x) μR :=
    ((hAN_cont.mul hBM_cont).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have hx_holder := integral_mul_le_Lp_mul_Lq_of_nonneg hrs
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
    hAN_mem hBM_mem
  have hAN_pow : (fun x ↦ A_N x ^ r) =
      fun x ↦ ∫ ω : RademacherSpace N d, ‖heatWalkN Φ F T N N x ω‖ ^ r ∂ν := by
    ext x; dsimp only [A_N]
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_cancel hr0.ne',
      Real.rpow_one]
  have hBM_pow : (fun x ↦ B_M x ^ s) =
      fun x ↦ ∫ ω : RademacherSpace N d, ‖heatWalkM G T N N x ω‖ ^ s ∂ν := by
    ext x; dsimp only [B_M]
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_cancel hs0.ne',
      Real.rpow_one]
  rw [hAN_pow, hBM_pow] at hx_holder
  have hM_whole : ∫ x in B, ∫ ω : RademacherSpace N d, ‖heatWalkM G T N N x ω‖ ^ s ∂ν ≤
      ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d, ‖heatWalkM G T N N x ω‖ ^ s ∂ν := by
    let q : ℝ≥0∞ := ENNReal.ofReal s
    have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr hs1.le
    have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hs0).ne'
    have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
    have hqreal : q.toReal = s := ENNReal.toReal_ofReal hs0.le
    have hint_whole : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ ω : RademacherSpace N d, ‖heatWalkM G T N N x ω‖ ^ s ∂ν) volume := by
      have hsum : (fun x ↦ ∫ ω : RademacherSpace N d, ‖heatWalkM G T N N x ω‖ ^ s ∂ν) =
          fun x ↦ ∑ ω : RademacherSpace N d, ν.real {ω} * ‖heatWalkM G T N N x ω‖ ^ s := by
        ext x; rw [integral_fintype .of_finite]; simp [smul_eq_mul]
      rw [hsum]
      refine integrable_finsetSum Finset.univ fun ω _ ↦ ?_
      have hint_ω : Integrable (fun x ↦ ‖heatWalkM G T N N x ω‖ ^ s) volume := by
        simpa [hqreal] using (memLp_heatWalkM G T N N ω hq1).integrable_norm_rpow hq0 hqtop
      exact hint_ω.const_mul _
    exact setIntegral_le_integral hint_whole
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)
  have hM_rpow := Real.rpow_le_rpow
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
    hM_whole (by positivity : (0 : ℝ) ≤ 1 / s)
  calc |∫ x in B, ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂ν|
      ≤ ∫ x in B, |∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂ν| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in B, A_N x * B_M x :=
        integral_mono hint_in.abs hint_prod hω_holder
    _ ≤ (∫ x in B, ∫ ω : RademacherSpace N d, ‖heatWalkN Φ F T N N x ω‖ ^ r ∂ν) ^ (1 / r) *
          (∫ x in B, ∫ ω : RademacherSpace N d, ‖heatWalkM G T N N x ω‖ ^ s ∂ν) ^ (1 / s) :=
        hx_holder
    _ ≤ _ := mul_le_mul_of_nonneg_left hM_rpow
        (Real.rpow_nonneg
          (setIntegral_nonneg measurableSet_ball fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
          _)

private lemma integral_heatWalk_pairing_integrable {d : ℕ}
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    (T : ℝ) (N : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ ω : RademacherSpace N d,
        inner ℝ (heatWalkN (negTransposeOp d (Fin d)) F T N N x ω)
          (heatWalkM G T N N x ω) ∂(rademacherMeasure N d))
      volume := by
  let Φ := negTransposeOp d (Fin d)
  let ν := rademacherMeasure N d
  have hsum : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ ω : RademacherSpace N d,
        inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂ν) =
      fun x ↦ ∑ ω : RademacherSpace N d,
        ν.real {ω} * inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) := by
    ext x; rw [integral_fintype .of_finite]; simp [smul_eq_mul]
  rw [hsum]
  refine integrable_finsetSum Finset.univ fun ω _ ↦ ?_
  have hN2 : MemLp (fun x ↦ ‖heatWalkN Φ F T N N x ω‖) 2 volume :=
    (memLp_heatWalkN Φ F T N N ω (by norm_num)).norm
  have hM2 : MemLp (fun x ↦ ‖heatWalkM G T N N x ω‖) 2 volume :=
    (memLp_heatWalkM G T N N ω (by norm_num)).norm
  have hint_prod :
      Integrable (fun x ↦ ‖heatWalkN Φ F T N N x ω‖ * ‖heatWalkM G T N N x ω‖) volume :=
    hN2.integrable_mul hM2
  have hint_inner : Integrable (fun x ↦
      inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω)) volume :=
    hint_prod.mono' ((continuous_heatWalkN Φ F T N N ω).inner
      (continuous_heatWalkM G T N N ω)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
  exact hint_inner.const_mul _

private lemma schwartz_pairing_bound_of_ge_two {d : ℕ} (hd : 2 ≤ d)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp2 : 2 ≤ p.toReal)
    (F G : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d))) :
    |∫ x, inner ℝ (MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top (F.toLp p volume) x)
        (G.toLp q volume x)| ≤
      (p.toReal - 1) * ‖F.toLp p volume‖ * ‖G.toLp q volume‖ := by
  obtain ⟨_hq, hq_top, hq_real, hrs⟩ := holder_exponent_properties hpq hp hp_top
  set r : ℝ := p.toReal
  set s : ℝ := q.toReal
  have hr1 : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hF_norm_r : ∫ x : EuclideanSpace ℝ (Fin d), ‖F x‖ ^ r = ‖F.toLp p volume‖ ^ r := by
    have h1 := integral_norm_rpow_eq_eLpNorm_toReal_rpow hr0
      (F.memLp (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr0).ne')
    have hpe : ENNReal.ofReal r = p := ENNReal.ofReal_toReal hp_top
    have hae : (F.toLp p volume : _ → EuclideanSpace ℝ (Fin d × Fin d)) =ᵐ[volume] F :=
      F.coeFn_toLp (p := p) (zero_lt_one.trans hp).ne' volume
    rw [hpe, eLpNorm_congr_ae hae.symm, ← Lp.norm_def] at h1
    exact h1
  have hG_norm_s : ∫ x : EuclideanSpace ℝ (Fin d), ‖G x‖ ^ s = ‖G.toLp q volume‖ ^ s := by
    have h1 := integral_norm_rpow_eq_eLpNorm_toReal_rpow hs0
      (G.memLp (ENNReal.ofReal s) (ENNReal.ofReal_pos.mpr hs0).ne')
    have hqe : ENNReal.ofReal s = q := ENNReal.ofReal_toReal hq_top
    have hae : (G.toLp q volume : _ → EuclideanSpace ℝ (Fin d × Fin d)) =ᵐ[volume] G :=
      G.coeFn_toLp (p := q) hpq.symm.ne_zero volume
    rw [hqe, eLpNorm_congr_ae hae.symm, ← Lp.norm_def] at h1
    exact h1
  have hI_eq : ∫ x, inner ℝ (MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top
        (F.toLp p volume) x) (G.toLp q volume x) =
      ∫ x, inner ℝ (MeasureTheory.rieszTensorMatrixLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top
        (F.toLp 2 volume) x) (G.toLp 2 volume x) := by
    refine integral_congr_ae ?_
    filter_upwards [rieszTensorMatrixLp_toLp d hd p hp hp_top F,
      G.coeFn_toLp (p := q) hpq.symm.ne_zero volume,
      G.coeFn_toLp (p := 2) two_ne_zero volume] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  rw [hI_eq]
  set I_lim : ℝ := ∫ x, inner ℝ (MeasureTheory.rieszTensorMatrixLp d hd 2 (by norm_num)
    ENNReal.ofNat_ne_top (F.toLp 2 volume) x) (G.toLp 2 volume x)
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hT_tend := tendsto_heatPairing_top hd F G
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hT_tend (δ / 4) (by positivity)
  set T : ℝ := max T₀ 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
  have hI_T : |I_lim - heatPairing F G T| < δ / 4 := by
    simpa [Real.dist_eq, abs_sub_comm] using hT₀ T (le_max_left T₀ 1)
  obtain ⟨R₀, _hR₀_pos, hR₀⟩ := heatWalk_pairing_tail_small F G hT (by positivity : 0 < δ / 4)
  set R : ℝ := R₀
  have htail_ev := hR₀ R le_rfl
  set volR : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal
  set MF : ℝ := ‖F.toLp p volume‖
  set MG : ℝ := ‖G.toLp q volume‖
  set SF : ℝ := (SchwartzMap.seminorm ℝ 0 0) F
  let ψ : ℝ → ℝ := fun ε ↦
    ((r - 1) ^ r * (MF + max ε 0 * volR ^ (1 / r)) ^ r +
      burkholderAlpha r * max ε 0 * volR * (SF + 2 * max ε 0) ^ (r - 1)) ^ (1 / r) * MG
  have hψ_cont : Continuous ψ := by
    have hmax : Continuous fun ε : ℝ ↦ max ε 0 := continuous_id.max continuous_const
    have h1 : Continuous fun ε : ℝ ↦
        (r - 1) ^ r * (MF + max ε 0 * volR ^ (1 / r)) ^ r :=
      continuous_const.mul ((continuous_const.add (hmax.mul continuous_const)).rpow_const
        fun _ ↦ Or.inr hr0.le)
    have h2 : Continuous fun ε : ℝ ↦
        burkholderAlpha r * max ε 0 * volR * (SF + 2 * max ε 0) ^ (r - 1) :=
      ((continuous_const.mul hmax).mul continuous_const).mul
        ((continuous_const.add (continuous_const.mul hmax)).rpow_const
          fun _ ↦ Or.inr (by linarith))
    exact ((h1.add h2).rpow_const fun _ ↦ Or.inr (by positivity)).mul continuous_const
  have hψ_zero : ψ 0 = (r - 1) * MF * MG := by
    dsimp only [ψ]
    simp only [max_self, zero_mul, add_zero, mul_zero]
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hr0.ne', Real.rpow_one]
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.continuousAt_iff.mp hψ_cont.continuousAt (δ / 4)
    (by positivity)
  set ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hψ_eps : ψ ε < (r - 1) * MF * MG + δ / 4 := by
    have h1 := hε₀ (show dist ε 0 < ε₀ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith)
    rw [Real.dist_eq, hψ_zero] at h1
    linarith [(abs_lt.mp h1).2]
  obtain ⟨err, herr_tend, herr_bound⟩ :=
    integral_burkholder_heatWalk_negTranspose_ball_le F R hp2 hε_pos hT
  let Φ := negTransposeOp d (Fin d)
  let Θ : ℝ × ℝ × ℝ → ℝ := fun z ↦
    ((r - 1) ^ r * (max z.1 0 ^ (1 / r) + ε * volR ^ (1 / r)) ^ r +
      burkholderAlpha r * ε * volR * (SF + 2 * ε) ^ (r - 1) + max z.2.2 0) ^ (1 / r) *
      max z.2.1 0 ^ (1 / s)
  have hΘ_cont : Continuous Θ := by
    have hm1 : Continuous fun z : ℝ × ℝ × ℝ ↦ max z.1 0 := continuous_fst.max continuous_const
    have hm2 : Continuous fun z : ℝ × ℝ × ℝ ↦ max z.2.1 0 :=
      (continuous_fst.comp continuous_snd).max continuous_const
    have hm3 : Continuous fun z : ℝ × ℝ × ℝ ↦ max z.2.2 0 :=
      (continuous_snd.comp continuous_snd).max continuous_const
    have hbase : Continuous fun z : ℝ × ℝ × ℝ ↦
        (r - 1) ^ r * (max z.1 0 ^ (1 / r) + ε * volR ^ (1 / r)) ^ r +
          burkholderAlpha r * ε * volR * (SF + 2 * ε) ^ (r - 1) + max z.2.2 0 :=
      ((continuous_const.mul (((hm1.rpow_const fun _ ↦ Or.inr (by positivity)).add
        continuous_const).rpow_const fun _ ↦ Or.inr hr0.le)).add continuous_const).add hm3
    exact (hbase.rpow_const fun _ ↦ Or.inr (by positivity)).mul
      (hm2.rpow_const fun _ ↦ Or.inr (by positivity))
  have hΘ_lim : Θ (MF ^ r, MG ^ s, 0) = ψ ε := by
    dsimp only [Θ, ψ]
    rw [max_eq_left (by positivity : 0 ≤ MF ^ r),
      max_eq_left (by positivity : 0 ≤ MG ^ s), max_self,
      max_eq_left hε_pos.le, add_zero, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hr0.ne', Real.rpow_one, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hs0.ne', Real.rpow_one]
  let aN : ℕ → ℝ := fun N ↦
    ∫ x : EuclideanSpace ℝ (Fin d),
      ∫ ω : RademacherSpace N d, ‖heatWalkM F T N N x ω‖ ^ r ∂(rademacherMeasure N d)
  let bN : ℕ → ℝ := fun N ↦
    ∫ x : EuclideanSpace ℝ (Fin d),
      ∫ ω : RademacherSpace N d, ‖heatWalkM G T N N x ω‖ ^ s ∂(rademacherMeasure N d)
  have haN_tend : Filter.Tendsto aN Filter.atTop (nhds (MF ^ r)) := by
    rw [← hF_norm_r]
    exact tendsto_heatWalkM_rpow_integral F hr1 hT
  have hbN_tend : Filter.Tendsto bN Filter.atTop (nhds (MG ^ s)) := by
    rw [← hG_norm_s]
    exact tendsto_heatWalkM_rpow_integral G hq_real hT
  have hΘ_tend : Filter.Tendsto (fun N ↦ Θ (aN N, bN N, err N)) Filter.atTop (nhds (ψ ε)) := by
    rw [← hΘ_lim]
    exact hΘ_cont.continuousAt.tendsto.comp
      (haN_tend.prodMk_nhds (hbN_tend.prodMk_nhds herr_tend))
  have hΘ_ev : ∀ᶠ N in Filter.atTop, Θ (aN N, bN N, err N) < (r - 1) * MF * MG + δ / 4 :=
    hΘ_tend.eventually (gt_mem_nhds hψ_eps)
  have hpair_ev : ∀ᶠ N in Filter.atTop,
      |heatPairing F G T - ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω)
          ∂(rademacherMeasure N d)| < δ / 4 := by
    have h1 := Metric.tendsto_atTop.mp (tendsto_heatWalk_pairing_T F G hT) (δ / 4) (by positivity)
    obtain ⟨N₁, hN₁⟩ := h1
    rw [eventually_atTop]
    refine ⟨N₁, fun N hN ↦ ?_⟩
    simpa [Real.dist_eq, abs_sub_comm] using hN₁ N hN
  obtain ⟨N, hN1, htailN, hpairN, hΘN⟩ :=
    ((eventually_ge_atTop 1).and (htail_ev.and (hpair_ev.and hΘ_ev))).exists
  have hsplit : ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d) =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)) +
      (∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)) :=
    (integral_add_compl measurableSet_ball
      (integral_heatWalk_pairing_integrable F G T N)).symm
  have hball_holder := heatWalk_ball_pairing_holder_le F G hrs T R N
  have hburk := herr_bound hN1
  have hM_eps := heatWalkM_add_eps_ball_bound F (T := T) (R := R)
    (le_trans (by norm_num) hp2) hε_pos.le N
  have hM0_bd : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∫ ω : RademacherSpace N d, (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (r - 1)
        ∂(rademacherMeasure N d) ≤
      volR * (SF + 2 * ε) ^ (r - 1) := by
    have hpt : ∀ x ω, (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (r - 1) ≤ (SF + 2 * ε) ^ (r - 1) :=
      fun x ω ↦ by
        refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
        rw [heatWalkM_zero]
        exact add_le_add (norm_heatExt_le_seminorm F T x) le_rfl
    have hpt_x : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d, (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (r - 1)
          ∂(rademacherMeasure N d) ≤ (SF + 2 * ε) ^ (r - 1) := fun x ↦ by
      calc ∫ ω, (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (r - 1) ∂(rademacherMeasure N d)
          ≤ ∫ _ : RademacherSpace N d, (SF + 2 * ε) ^ (r - 1) ∂(rademacherMeasure N d) :=
            integral_mono (.of_finite) (.of_finite) (fun ω ↦ hpt x ω)
        _ = (SF + 2 * ε) ^ (r - 1) := by rw [integral_const]; simp [probReal_univ]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ ω : RademacherSpace N d, (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (r - 1)
          ∂(rademacherMeasure N d)) := by
      have hsum : (fun x ↦ ∫ ω : RademacherSpace N d,
            (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (r - 1) ∂(rademacherMeasure N d)) =
          fun x ↦ ∑ ω : RademacherSpace N d,
            (rademacherMeasure N d).real {ω} *
              (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (r - 1) := by
        ext x; rw [integral_fintype .of_finite]; simp [smul_eq_mul]
      rw [hsum]
      exact continuous_multiset_sum Finset.univ.val fun ω _ ↦
        continuous_const.mul (((continuous_heatWalkM F T N 0 ω).norm.add
          continuous_const).rpow_const fun _ ↦ Or.inr (by linarith))
    have hint_ball : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ ω : RademacherSpace N d, (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (r - 1)
          ∂(rademacherMeasure N d)) (volume.restrict (Metric.ball 0 R)) :=
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        Metric.ball_subset_closedBall
    calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
          ∫ ω : RademacherSpace N d, (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (r - 1)
            ∂(rademacherMeasure N d)
        ≤ ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, (SF + 2 * ε) ^ (r - 1) :=
          integral_mono hint_ball (integrableOn_const (hs := measure_ball_lt_top.ne)) hpt_x
      _ = volR * (SF + 2 * ε) ^ (r - 1) := by
          rw [setIntegral_const, smul_eq_mul]; rfl
  have hM_eps_pow : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∫ ω : RademacherSpace N d, (‖heatWalkM F T N N x ω‖ + ε) ^ r
        ∂(rademacherMeasure N d) ≤
      (max (aN N) 0 ^ (1 / r) + ε * volR ^ (1 / r)) ^ r := by
    have haN_nn : 0 ≤ aN N := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ integral_nonneg fun _ ↦ by positivity) _)
      hM_eps hr0.le
    rw [← Real.rpow_mul
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ integral_nonneg fun _ ↦ by positivity),
      one_div_mul_cancel hr0.ne', Real.rpow_one] at h1
    refine h1.trans (Real.rpow_le_rpow (by positivity) ?_ hr0.le)
    rw [max_eq_left haN_nn]
  have ha_nonneg : 0 ≤ burkholderAlpha r := burkholderAlpha_nonneg (by linarith)
  have hN_ball_le : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∫ ω : RademacherSpace N d, ‖heatWalkN Φ F T N N x ω‖ ^ r ∂(rademacherMeasure N d) ≤
      (r - 1) ^ r * (max (aN N) 0 ^ (1 / r) + ε * volR ^ (1 / r)) ^ r +
        burkholderAlpha r * ε * volR * (SF + 2 * ε) ^ (r - 1) + max (err N) 0 := by
    have h1 : (r - 1) ^ r * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ∫ ω, (‖heatWalkM F T N N x ω‖ + ε) ^ r ∂(rademacherMeasure N d)) ≤
        (r - 1) ^ r * (max (aN N) 0 ^ (1 / r) + ε * volR ^ (1 / r)) ^ r :=
      mul_le_mul_of_nonneg_left hM_eps_pow (by positivity)
    have h2 : burkholderAlpha r * ε * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ∫ ω, (‖heatWalkM F T N 0 x ω‖ + 2 * ε) ^ (r - 1) ∂(rademacherMeasure N d)) ≤
        burkholderAlpha r * ε * volR * (SF + 2 * ε) ^ (r - 1) := by
      rw [mul_assoc (burkholderAlpha r * ε)]
      exact mul_le_mul_of_nonneg_left hM0_bd (by positivity)
    have h3 : err N ≤ max (err N) 0 := le_max_left _ _
    linarith
  have hN_rpow_le : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∫ ω : RademacherSpace N d, ‖heatWalkN Φ F T N N x ω‖ ^ r ∂(rademacherMeasure N d)) ^
      (1 / r) * bN N ^ (1 / s) ≤ Θ (aN N, bN N, err N) := by
    have hbN_nn : 0 ≤ bN N := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity
    have hpow := Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)
      hN_ball_le (by positivity : (0 : ℝ) ≤ 1 / r)
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hbN_nn (1 / s))
    simpa [Θ, max_eq_left hbN_nn] using hmul
  have hballN : |∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
      ∫ ω : RademacherSpace N d,
        inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)| <
      (r - 1) * MF * MG + δ / 4 :=
    hball_holder.trans_lt (hN_rpow_le.trans_lt hΘN)
  have htri1 : |I_lim| ≤ |I_lim - heatPairing F G T| + |heatPairing F G T| := by
    have h := abs_add_le (I_lim - heatPairing F G T) (heatPairing F G T)
    simpa using h
  have htri2 : |heatPairing F G T| ≤
      |heatPairing F G T - ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)| +
      |∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)| := by
    have h := abs_add_le
      (heatPairing F G T - ∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d))
      (∫ x : EuclideanSpace ℝ (Fin d),
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d))
    simpa using h
  have htri3 : |∫ x : EuclideanSpace ℝ (Fin d),
      ∫ ω : RademacherSpace N d,
        inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)| ≤
      |∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)| +
      |∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        ∫ ω : RademacherSpace N d,
          inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω) ∂(rademacherMeasure N d)| := by
    rw [hsplit]
    exact abs_add_le _ _
  calc |I_lim|
      ≤ |I_lim - heatPairing F G T| + |heatPairing F G T| := htri1
    _ ≤ |I_lim - heatPairing F G T| +
          (|heatPairing F G T - ∫ x : EuclideanSpace ℝ (Fin d),
            ∫ ω : RademacherSpace N d,
              inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω)
                ∂(rademacherMeasure N d)| +
           |∫ x : EuclideanSpace ℝ (Fin d),
            ∫ ω : RademacherSpace N d,
              inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω)
                ∂(rademacherMeasure N d)|) :=
        add_le_add le_rfl htri2
    _ ≤ |I_lim - heatPairing F G T| +
          (|heatPairing F G T - ∫ x : EuclideanSpace ℝ (Fin d),
            ∫ ω : RademacherSpace N d,
              inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω)
                ∂(rademacherMeasure N d)| +
           (|∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
             ∫ ω : RademacherSpace N d,
               inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω)
                 ∂(rademacherMeasure N d)| +
            |∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
             ∫ ω : RademacherSpace N d,
               inner ℝ (heatWalkN Φ F T N N x ω) (heatWalkM G T N N x ω)
                 ∂(rademacherMeasure N d)|)) :=
        add_le_add le_rfl (add_le_add le_rfl htri3)
    _ < δ / 4 + (δ / 4 + (((r - 1) * MF * MG + δ / 4) + δ / 4)) :=
        add_lt_add hI_T (add_lt_add hpairN (add_lt_add hballN htailN))
    _ = (r - 1) * MF * MG + δ := by ring

private lemma continuous_integral_inner_right_mat {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    [p.HolderConjugate q]
    (F : Lp (EuclideanSpace ℝ (Fin d × Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous fun G : Lp (EuclideanSpace ℝ (Fin d × Fin d)) q
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
      ∫ x, inner ℝ (F x) (G x) := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖F‖₊) fun G₁ G₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
  let D : Lp (EuclideanSpace ℝ (Fin d × Fin d)) q
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := G₁ - G₂
  have heq : (∫ x, inner ℝ (F x) (G₁ x)) - (∫ x, inner ℝ (F x) (G₂ x)) =
      ∫ x, inner ℝ (F x) (D x) := by
    rw [← integral_sub (integrable_inner_of_holder_mat F G₁)
      (integrable_inner_of_holder_mat F G₂)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub G₁ G₂] with x hx
    rw [show D x = (G₁ - G₂ : Lp _ q volume) x from rfl, hx, Pi.sub_apply, inner_sub_right]
  rw [heq, ← Real.norm_eq_abs, ← toReal_eNorm]
  have h := TauCeti.enorm_integral_inner_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (𝕜 := ℝ) (p := p) (q := q) (u := F) (v := D)
  have hfin : eLpNorm F p volume * eLpNorm D q volume ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.memLp F).eLpNorm_lt_top.ne (Lp.memLp D).eLpNorm_lt_top.ne
  calc (‖∫ x, inner ℝ (F x) (D x)‖ₑ).toReal
      ≤ (eLpNorm F p volume * eLpNorm D q volume).toReal := ENNReal.toReal_mono hfin h
    _ = ‖F‖ * ‖G₁ - G₂‖ := by rw [ENNReal.toReal_mul, Lp.norm_def, Lp.norm_def]

private lemma rieszTensorMatrixLp_opNorm_le_of_ge_two (d : ℕ) (hd : 2 ≤ d)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) (hp2 : 2 ≤ p.toReal) :
    ‖MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top‖ ≤ p.toReal - 1 := by
  let q : ℝ≥0∞ := p.conjExponent
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)
  obtain ⟨hq, hq_top, _, _⟩ := holder_exponent_properties hpq hp hp_top
  have : Fact (1 ≤ q) := ⟨hq.le⟩
  have hF_schwartz :
      ∀ F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)),
        ‖MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top (F.toLp p volume)‖ ≤
          (p.toReal - 1) * ‖F.toLp p volume‖ := by
    intro F
    set TF := MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top (F.toLp p volume)
    have hG_all : ∀ G : Lp (EuclideanSpace ℝ (Fin d × Fin d)) q
        (volume : Measure (EuclideanSpace ℝ (Fin d))),
        |∫ x, inner ℝ (TF x) (G x)| ≤ (p.toReal - 1) * ‖F.toLp p volume‖ * ‖G‖ := by
      intro G
      have hdense : DenseRange (SchwartzMap.toLpCLM ℝ (E := EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d × Fin d)) q (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
        SchwartzMap.denseRange_toLpCLM hq_top
      refine hdense.induction_on G (isClosed_le
        (continuous_abs.comp (continuous_integral_inner_right_mat TF))
        (continuous_const.mul continuous_norm)) fun g ↦ ?_
      simpa only [SchwartzMap.toLpCLM_apply] using
        schwartz_pairing_bound_of_ge_two hd hp hp_top hp2 F g
    have hC : eLpNorm TF p volume ≤
        ENNReal.ofReal ((p.toReal - 1) * ‖F.toLp p volume‖) := by
      refine (Lp.aestronglyMeasurable TF).eLpNorm_le_of_forall_enorm_integral_inner_le
        (𝕜 := ℝ) (q := p) (q' := q) fun g s hs hsupp hg_top ↦ ?_
      have hgq : MemLp g q volume := memLp_of_support_subset_ne_top hs hsupp hg_top
      set G : Lp (EuclideanSpace ℝ (Fin d × Fin d)) q
          (volume : Measure (EuclideanSpace ℝ (Fin d))) := hgq.toLp g
      have hint_eq : ∫ x, inner ℝ (TF x) (g x) = ∫ x, inner ℝ (TF x) (G x) := by
        refine integral_congr_ae ?_
        filter_upwards [hgq.coeFn_toLp] with x hx
        rw [hx]
      have hbd := hG_all G
      have henorm : ‖∫ x, inner ℝ (TF x) (g x)‖ₑ ≤
          ENNReal.ofReal ((p.toReal - 1) * ‖F.toLp p volume‖) * ‖G‖ₑ := by
        rw [hint_eq, Real.eNorm_eq_ofReal_abs]
        refine (ENNReal.ofReal_le_ofReal hbd).trans_eq ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) (norm_nonneg _)), ofReal_norm]
      refine henorm.trans_eq ?_
      congr 1
      rw [← ofReal_norm, Lp.norm_def, eLpNorm_congr_ae hgq.coeFn_toLp,
        ENNReal.ofReal_toReal hgq.eLpNorm_lt_top.ne]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hC
    rw [← Lp.norm_def, ENNReal.toReal_ofReal (mul_nonneg (by linarith) (norm_nonneg _))] at hreal
    exact hreal
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun F ↦ ?_
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ (E := EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d × Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    SchwartzMap.denseRange_toLpCLM hp_top
  refine hdense.induction_on F (isClosed_le
    (continuous_norm.comp (MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top).continuous)
    (continuous_const.mul continuous_norm)) fun f ↦ ?_
  simpa only [SchwartzMap.toLpCLM_apply] using hF_schwartz f

private lemma rieszTensorMatrixLp_opNorm_le_conj (d : ℕ) (hd : 2 ≤ d) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) :
    ‖MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top‖ ≤
      ‖MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun F ↦ ?_
  have hC : eLpNorm (MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top F) p volume ≤
      ‖MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top‖ₑ * eLpNorm F p volume := by
    refine (Lp.aestronglyMeasurable _).eLpNorm_le_of_forall_enorm_integral_inner_le
      (𝕜 := ℝ) (q := p) (q' := q) fun g s hs hsupp hg_top ↦ ?_
    have hgq : MemLp g q volume := memLp_of_support_subset_ne_top hs hsupp hg_top
    set G : Lp (EuclideanSpace ℝ (Fin d × Fin d)) q
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := hgq.toLp g
    have hint_eq : ∫ x, inner ℝ (MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top F x) (g x) =
        ∫ x, inner ℝ (F x) (MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top G x) := by
      rw [← integral_inner_rieszTensorMatrixLp d hd hp hp_top hq hq_top F G]
      refine integral_congr_ae ?_
      filter_upwards [hgq.coeFn_toLp] with x hx
      rw [hx]
    have hTq : eLpNorm (MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top G) q volume ≤
        ‖MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top‖ₑ * eLpNorm G q volume := by
      have hle := ContinuousLinearMap.le_opNorm
        (MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top) G
      rw [Lp.norm_def, Lp.norm_def] at hle
      have hof := ENNReal.ofReal_le_ofReal hle
      rw [ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G)] at hof
      simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)] using hof
    calc
      ‖∫ x, inner ℝ (MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top F x) (g x)‖ₑ
          = ‖∫ x, inner ℝ (F x) (MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top G x)‖ₑ := by
            rw [hint_eq]
      _ ≤ eLpNorm F p volume *
            eLpNorm (MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top G) q volume :=
          TauCeti.enorm_integral_inner_le
      _ ≤ eLpNorm F p volume *
            (‖MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top‖ₑ * eLpNorm G q volume) := by
          gcongr
      _ = ‖MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top‖ₑ *
            eLpNorm F p volume * eLpNorm g q volume := by
          rw [eLpNorm_congr_ae hgq.coeFn_toLp]
          ring
  have hfin : ‖MeasureTheory.rieszTensorMatrixLp d hd q hq hq_top‖ₑ * eLpNorm F p volume ≠ ∞ :=
    ENNReal.mul_ne_top eNorm_ne_top (Lp.eLpNorm_ne_top F)
  have hreal := ENNReal.toReal_mono hfin hC
  rw [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def, ← Lp.norm_def] at hreal
  exact hreal

/-! ### Sharp $L^p$ operator-norm bound for all $1 < p < \infty$ -/

/-- Sharp $L^p$ operator-norm bound for the matrix Riesz tensor operator: for every $d \ge 2$ and
$1 < p < \infty$, $\|(\mathcal{R} \otimes \mathcal{R})_{M_d}\|_{L^p \to L^p} \le p^* - 1$, where
$p^* = \max(p, p / (p - 1))$. -/
theorem rieszTensorMatrixLp_opNorm_le (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ‖MeasureTheory.rieszTensorMatrixLp d hd p hp hp_top‖ ≤
      MeasureTheory.conjugateMax p.toReal - 1 := by
  by_cases hp2 : 2 ≤ p.toReal
  · rw [MeasureTheory.conjugateMax_of_ge_two hp2]
    exact rieszTensorMatrixLp_opNorm_le_of_ge_two d hd p hp hp_top hp2
  · have hp_lt2 : p.toReal < 2 := lt_of_not_ge hp2
    let q : ℝ≥0∞ := p.conjExponent
    have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)
    obtain ⟨hq, hq_top, hq_real, hrs⟩ := holder_exponent_properties hpq hp hp_top
    have : Fact (1 ≤ q) := ⟨hq.le⟩
    have hq2 : 2 ≤ q.toReal := by
      have hp_real : 1 < p.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
      have hinv : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by simpa [one_div] using hrs.inv_add_inv_eq_one
      have hpinv : (2 : ℝ)⁻¹ < p.toReal⁻¹ :=
        (inv_lt_inv₀ (by linarith) (by positivity)).2 hp_lt2
      have hqinv : q.toReal⁻¹ < (2 : ℝ)⁻¹ := by linarith
      have hq0 : 0 < q.toReal := by linarith
      exact ((inv_lt_inv₀ hq0 (by positivity)).1 hqinv).le
    have hconj_bound := rieszTensorMatrixLp_opNorm_le_of_ge_two d hd q hq hq_top hq2
    have hduality := rieszTensorMatrixLp_opNorm_le_conj d hd hp hp_top hq hq_top
    have hcm : MeasureTheory.conjugateMax p.toReal = q.toReal := by
      rw [MeasureTheory.conjugateMax_eq_conj (p := p) (q := q) hp hp_top,
        MeasureTheory.conjugateMax_of_ge_two hq2]
    rw [hcm]
    exact hduality.trans hconj_bound

/-- Unconditional sharp matrix Riesz tensor bound `MeasureTheory.RieszTensorMatrixSharpBound d hd`
for every dimension $d \ge 2$. -/
theorem rieszTensorMatrixSharpBound (d : ℕ) (hd : 2 ≤ d) :
    MeasureTheory.RieszTensorMatrixSharpBound d hd := by
  rw [MeasureTheory.RieszTensorMatrixSharpBound_def]
  exact fun p _ hp hp_top ↦ rieszTensorMatrixLp_opNorm_le d hd p hp hp_top

end PaperLib.HarmonicAnalysis

end
