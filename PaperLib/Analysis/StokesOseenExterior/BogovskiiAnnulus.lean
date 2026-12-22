module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiExtend

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Full Annular Bogovskii Divergence Lift ($W_0^{1,q}$, $W^{2,q}$, and $W^{-1,q}$ Smoothing)

This module completes the proof of the Bogovskii annular divergence-lifting theorem on open
spherical shells $A = \{x \in \mathbb{R}^3 : R_1 < \|x\| < R_2\}$ ($0 < R_1 < R_2$,
$1 < q < \infty$), combining the strictly linear $W_0^{1,q}$ extension from `BogovskiiExtend`
with:

1. $W^{2,q}(A)$ regularity for zero-extended data $h \in W_0^{1,q}(A)$ via mollification and the
   uniform $W^{2,q}$ estimate for `bogovskiiAnnCl`;
2. the $W^{-1,q}(\Omega_R) \to L^q(A)$ smoothing bound for solenoidal fields $v \in L^q(\Omega_R)^3$
   via inner-shell cutoffs, radial mean-value cancellation, formal adjoint $W^{1,q'}$ bounds, and
   open-set $L^q$ duality.

## Main declarations

* `TauCeti.PDE.bogovskii_annular_divergence_lift_proof`: complete proof under standard Lean axioms
  of the canonical
  annular Bogovskii divergence-lifting theorem `bogovskii_annular_divergence_lift`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter Topology
open AnnularStarCover (classicalHessVec3C_eq_partialDerivComplex eLpNorm_piLp_le_sum)
open PaperLib.Analysis.StokesOseenExterior (classicalGradVec3C_linear)
open ContinuousLinearMap (lsmul)
open scoped ContDiff ENNReal NNReal Real InnerProductSpace Convolution Gradient

/-! ### Classical Hessian Linearity and Weak-Derivative Limit Transfer -/

private lemma classicalHessVec3C_linear (c₁ c₂ : ℂ) {u₁ u₂ : Euclid3 → Vec3C}
    (hu₁ : ContDiff ℝ ∞ u₁) (hu₂ : ContDiff ℝ ∞ u₂) :
    classicalHessVec3C (c₁ • u₁ + c₂ • u₂) =
      c₁ • classicalHessVec3C u₁ + c₂ • classicalHessVec3C u₂ := by
  have hcd_sum : ContDiff ℝ ∞ (c₁ • u₁ + c₂ • u₂) :=
    (hu₁.const_smul c₁).add (hu₂.const_smul c₂)
  have hcomp : ∀ {u : Euclid3 → Vec3C}, ContDiff ℝ ∞ u →
      ∀ j : Fin 3, ContDiff ℝ ∞ (fun y : Euclid3 ↦ u y j) := fun hu j ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).contDiff.comp hu
  have hpd_lin : ∀ (k : Fin 3) {f₁ f₂ : Euclid3 → ℂ},
      ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ →
      partialDerivComplex k (fun y ↦ c₁ * f₁ y + c₂ * f₂ y) =
        fun y ↦ c₁ * partialDerivComplex k f₁ y + c₂ * partialDerivComplex k f₂ y := by
    intro k f₁ f₂ hf₁ hf₂
    ext x
    have hd1 : HasFDerivAt (fun y ↦ c₁ * f₁ y) (c₁ • fderiv ℝ f₁ x) x :=
      (hf₁.differentiable (by simp)).differentiableAt.hasFDerivAt.const_mul c₁
    have hd2 : HasFDerivAt (fun y ↦ c₂ * f₂ y) (c₂ • fderiv ℝ f₂ x) x :=
      (hf₂.differentiable (by simp)).differentiableAt.hasFDerivAt.const_mul c₂
    rw [partialDerivComplex_apply]
    change (fderiv ℝ ((fun y ↦ c₁ * f₁ y) + fun y ↦ c₂ * f₂ y) x) _ = _
    rw [(hd1.add hd2).fderiv]
    simp [partialDerivComplex_apply, smul_eq_mul]
  ext x ⟨j, k, l⟩
  simp only [Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
  rw [classicalHessVec3C_eq_partialDerivComplex hcd_sum x (j, k, l),
    classicalHessVec3C_eq_partialDerivComplex hu₁ x (j, k, l),
    classicalHessVec3C_eq_partialDerivComplex hu₂ x (j, k, l)]
  have heq : (fun y : Euclid3 ↦ (c₁ • u₁ + c₂ • u₂) y j) =
      fun y ↦ c₁ * u₁ y j + c₂ * u₂ y j := by
    ext y; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq, hpd_lin l (hcomp hu₁ j) (hcomp hu₂ j),
    hpd_lin k (contDiff_partialDerivComplex l (hcomp hu₁ j))
      (contDiff_partialDerivComplex l (hcomp hu₂ j))]

private lemma hasWeakSpatialHessVec_of_contDiff {Ω : Set Euclid3} {v : Euclid3 → Vec3C}
    (hv : ContDiff ℝ ∞ v) :
    HasWeakSpatialHessVec Ω v (classicalGradVec3C v) (classicalHessVec3C v) := by
  have hcomp : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x : Euclid3 ↦ v x j) := fun j ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).contDiff.comp hv
  have hre : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x : Euclid3 ↦ (v x j).re) := fun j ↦
    Complex.reCLM.contDiff.comp (hcomp j)
  have him : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x : Euclid3 ↦ (v x j).im) := fun j ↦
    Complex.imCLM.contDiff.comp (hcomp j)
  have hwd (α : Fin 3 → ℕ) {u : Euclid3 → ℂ} (hur : ContDiff ℝ ∞ fun x ↦ (u x).re)
      (hui : ContDiff ℝ ∞ fun x ↦ (u x).im) :
      HasComplexMultiIndexWeakDeriv Ω α u
        (fun x ↦ (multiIndexPartialDeriv α (fun y ↦ (u y).re) x : ℂ) +
          Complex.I * (multiIndexPartialDeriv α (fun y ↦ (u y).im) x : ℂ)) :=
    ⟨(hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) α hur).congr_ae EventuallyEq.rfl
        (EventuallyEq.of_eq (funext fun x ↦ by simp)),
      (hasMultiIndexWeakDeriv_of_contDiff (Ω := Ω) α hui).congr_ae EventuallyEq.rfl
        (EventuallyEq.of_eq (funext fun x ↦ by simp))⟩
  refine ⟨fun j k ↦ ?_, fun j k l ↦ ⟨?_, ?_⟩⟩
  · have hw := hwd (unitMultiIndex k) (hre j) (him j)
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex] at hw
    exact hw
  · exact hwd (unitMultiIndex k + unitMultiIndex l) (hre j) (him j)
  · have hgre : (fun x ↦ (classicalGradVec3C v x (j, k)).re) =
        partialDerivReal k (fun y ↦ (v y j).re) := by ext x; simp
    have hgim : (fun x ↦ (classicalGradVec3C v x (j, k)).im) =
        partialDerivReal k (fun y ↦ (v y j).im) := by ext x; simp
    have hadd {f : Euclid3 → ℝ} (hf : ContDiff ℝ ∞ f) :
        multiIndexPartialDeriv (unitMultiIndex l) (partialDerivReal k f) =
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) f := by
      symm
      rw [add_comm (unitMultiIndex k) (unitMultiIndex l), multiIndexPartialDeriv_add _ _ hf,
        multiIndexPartialDeriv_unitMultiIndex k]
    have hw := hwd (unitMultiIndex l) (u := fun x ↦ classicalGradVec3C v x (j, k))
      (hgre ▸ contDiff_partialDerivReal k (hre j))
      (hgim ▸ contDiff_partialDerivReal k (him j))
    rw [hgre, hgim, hadd (hre j), hadd (him j)] at hw
    exact hw

private lemma hasMultiIndexWeakDeriv_of_tendsto_eLpNorm {U : Set Euclid3} {α : Fin 3 → ℕ}
    {q : ℝ} (hq : 1 < q) {u w : Euclid3 → ℝ} {un wn : ℕ → Euclid3 → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict U))
    (hw : MemLp w (ENNReal.ofReal q) (volume.restrict U))
    (hwd : ∀ n, HasMultiIndexWeakDeriv U α (un n) (wn n))
    (htu : Tendsto (fun n ↦ eLpNorm (u - un n) (ENNReal.ofReal q) (volume.restrict U))
      atTop (𝓝 0))
    (htw : Tendsto (fun n ↦ eLpNorm (w - wn n) (ENNReal.ofReal q) (volume.restrict U))
      atTop (𝓝 0)) :
    HasMultiIndexWeakDeriv U α u w := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  let q' : ℝ := q / (q - 1)
  let p' : ℝ≥0∞ := ENNReal.ofReal q'
  let μU : Measure Euclid3 := volume.restrict U
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqsub : 0 < q - 1 := sub_pos.mpr hq
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
  have hconj : p.HolderConjugate p' := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_inv_of_pos (div_pos hq0 hqsub),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : q⁻¹ + q'⁻¹ = 1 := by dsimp only [q']; field_simp [hq0.ne', hqsub.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have : p.HolderConjugate p' := hconj
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable hp1),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hw.locallyIntegrable hp1), fun φ hφ ↦ ?_⟩
  have hψ : IsSmoothCompactSupportedOn U (multiIndexPartialDeriv α φ) :=
    hφ.multiIndexPartialDeriv α
  have hpair_lim : ∀ {f : Euclid3 → ℝ} {fn : ℕ → Euclid3 → ℝ} {g : Euclid3 → ℝ},
      MemLp f p μU → (∀ n, LocallyIntegrableOn (fn n) U volume) →
      IsSmoothCompactSupportedOn U g →
      Tendsto (fun n ↦ eLpNorm (f - fn n) p μU) atTop (𝓝 0) →
      Tendsto (fun n ↦ ∫ x in U, fn n x * g x) atTop (𝓝 (∫ x in U, f x * g x)) := by
    intro f fn g hf hfn hg htf
    have hg_mem : MemLp g p' μU := (hg.2.1.continuous.memLp_of_hasCompactSupport hg.1).restrict _
    have hfg_int : Integrable (fun x ↦ f x * g x) μU := hf.integrable_mul hg_mem
    have hfng_int : ∀ n, Integrable (fun x ↦ fn n x * g x) μU := fun n ↦ by
      let K := tsupport g
      have hK_meas : MeasurableSet K := hg.1.isClosed.measurableSet
      have hind_int : Integrable (K.indicator (fn n)) μU :=
        ((integrable_indicator_iff hK_meas).mpr
          ((hfn n).integrableOn_compact_subset hg.2.2 hg.1)).integrableOn
      have heq : (fun x ↦ fn n x * g x) = fun x ↦ K.indicator (fn n) x • g x := by
        ext x
        by_cases hx : x ∈ K
        · simp [indicator_of_mem hx, smul_eq_mul]
        · rw [indicator_of_notMem hx, zero_smul, image_eq_zero_of_notMem_tsupport hx, mul_zero]
      rw [heq]
      exact hind_int.smul_of_top_left (hg.2.1.continuous.memLp_top_of_hasCompactSupport hg.1 μU)
    have hne : eLpNorm g p' μU ≠ ⊤ := hg_mem.eLpNorm_lt_top.ne
    have hlim_e : Tendsto (fun n ↦ eLpNorm (f - fn n) p μU * eLpNorm g p' μU) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const htf (Or.inr hne)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hlim_e.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hsub : (∫ x in U, f x * g x) - (∫ x in U, fn n x * g x) =
        ∫ x in U, (f x - fn n x) * g x := by
      rw [← integral_sub hfg_int (hfng_int n)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hlt : ‖(∫ x in U, f x * g x) - (∫ x in U, fn n x * g x)‖ₑ < ENNReal.ofReal ε :=
      lt_of_le_of_lt (by
        rw [hsub]
        exact TauCeti.enorm_integral_mul_le (μ := μU) (u := f - fn n) (v := g)) (hN n hn)
    rw [← ofReal_norm, Real.norm_eq_abs] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt
  have hL := hpair_lim hu (fun n ↦ (hwd n).1) hψ htu
  have hR := (hpair_lim hw (fun n ↦ (hwd n).2.1) hφ htw).const_mul ((-1 : ℝ) ^ multiIndexAbs α)
  have hL' : Tendsto (fun n ↦ (-1 : ℝ) ^ multiIndexAbs α * ∫ x in U, wn n x * φ x)
      atTop (𝓝 (∫ x in U, u x * multiIndexPartialDeriv α φ x)) :=
    hL.congr fun n ↦ (hwd n).2.2 φ hφ
  exact tendsto_nhds_unique hL' hR

private lemma hasComplexMultiIndexWeakDeriv_of_tendsto_eLpNorm {U : Set Euclid3} {α : Fin 3 → ℕ}
    {q : ℝ} (hq : 1 < q) {u w : Euclid3 → ℂ} {un wn : ℕ → Euclid3 → ℂ}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict U))
    (hw : MemLp w (ENNReal.ofReal q) (volume.restrict U))
    (hwd : ∀ n, HasComplexMultiIndexWeakDeriv U α (un n) (wn n))
    (htu : Tendsto (fun n ↦ eLpNorm (u - un n) (ENNReal.ofReal q) (volume.restrict U))
      atTop (𝓝 0))
    (htw : Tendsto (fun n ↦ eLpNorm (w - wn n) (ENNReal.ofReal q) (volume.restrict U))
      atTop (𝓝 0)) :
    HasComplexMultiIndexWeakDeriv U α u w := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  let μU : Measure Euclid3 := volume.restrict U
  have hre_lim : ∀ {f : Euclid3 → ℂ} {fn : ℕ → Euclid3 → ℂ},
      MemLp f p μU → (∀ n, LocallyIntegrableOn (fun x ↦ (fn n x).re) U volume) →
      Tendsto (fun n ↦ eLpNorm (f - fn n) p μU) atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm ((fun x ↦ (f x).re) - fun x ↦ (fn n x).re) p μU) atTop (𝓝 0) := by
    intro f fn hf hfn htf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htf (fun _ ↦ bot_le)
      fun n ↦ eLpNorm_mono_eNorm
        ((Complex.reCLM.comp_memLp' hf).aestronglyMeasurable.sub (hfn n).aestronglyMeasurable)
        fun x ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using Complex.abs_re_le_norm (f x - fn n x))
  have him_lim : ∀ {f : Euclid3 → ℂ} {fn : ℕ → Euclid3 → ℂ},
      MemLp f p μU → (∀ n, LocallyIntegrableOn (fun x ↦ (fn n x).im) U volume) →
      Tendsto (fun n ↦ eLpNorm (f - fn n) p μU) atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm ((fun x ↦ (f x).im) - fun x ↦ (fn n x).im) p μU) atTop (𝓝 0) := by
    intro f fn hf hfn htf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htf (fun _ ↦ bot_le)
      fun n ↦ eLpNorm_mono_eNorm
        ((Complex.imCLM.comp_memLp' hf).aestronglyMeasurable.sub (hfn n).aestronglyMeasurable)
        fun x ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using Complex.abs_im_le_norm (f x - fn n x))
  exact ⟨hasMultiIndexWeakDeriv_of_tendsto_eLpNorm hq (Complex.reCLM.comp_memLp' hu)
      (Complex.reCLM.comp_memLp' hw) (fun n ↦ (hwd n).1)
      (hre_lim hu (fun n ↦ (hwd n).1.1) htu) (hre_lim hw (fun n ↦ (hwd n).1.2.1) htw),
    hasMultiIndexWeakDeriv_of_tendsto_eLpNorm hq (Complex.imCLM.comp_memLp' hu)
      (Complex.imCLM.comp_memLp' hw) (fun n ↦ (hwd n).2)
      (him_lim hu (fun n ↦ (hwd n).2.1) htu) (him_lim hw (fun n ↦ (hwd n).2.2.1) htw)⟩

private lemma hasWeakSpatialHessVec_of_tendsto_eLpNorm {U : Set Euclid3} {q : ℝ} (hq : 1 < q)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {vn : ℕ → Euclid3 → Vec3C}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict U))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict U))
    (hD2u : MemLp D2u (ENNReal.ofReal q) (volume.restrict U))
    (hvn : ∀ n, ContDiff ℝ ∞ (vn n))
    (htu : Tendsto (fun n ↦ eLpNorm (u - vn n) (ENNReal.ofReal q) (volume.restrict U))
      atTop (𝓝 0))
    (htDu : Tendsto (fun n ↦ eLpNorm (Du - classicalGradVec3C (vn n)) (ENNReal.ofReal q)
      (volume.restrict U)) atTop (𝓝 0))
    (htD2u : Tendsto (fun n ↦ eLpNorm (D2u - classicalHessVec3C (vn n)) (ENNReal.ofReal q)
      (volume.restrict U)) atTop (𝓝 0)) :
    HasWeakSpatialHessVec U u Du D2u := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  let μU : Measure Euclid3 := volume.restrict U
  have hmem_coord : ∀ {ι : Type} [Fintype ι] {f : Euclid3 → EuclideanSpace ℂ ι},
      MemLp f p μU → ∀ i : ι, MemLp (fun x ↦ f x i) p μU := by
    intro ι _ f hf i
    simpa [Function.comp_def] using
      (PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : ι ↦ ℂ) i).comp_memLp' hf
  have hcoord_lim : ∀ {ι : Type} [Fintype ι] {f : Euclid3 → EuclideanSpace ℂ ι}
      {fn : ℕ → Euclid3 → EuclideanSpace ℂ ι} (i : ι),
      MemLp f p μU → (∀ n, Continuous fun x ↦ fn n x i) →
      Tendsto (fun n ↦ eLpNorm (f - fn n) p μU) atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm ((fun x ↦ f x i) - fun x ↦ fn n x i) p μU) atTop (𝓝 0) := by
    intro ι _ f fn i hf hfn htf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htf (fun _ ↦ bot_le)
      fun n ↦ eLpNorm_mono_eNorm
        ((hmem_coord hf i).aestronglyMeasurable.sub (hfn n).aestronglyMeasurable) fun x ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using PiLp.norm_apply_le (f x - fn n x) i)
  have hvn_c : ∀ n (j : Fin 3), ContDiff ℝ ∞ fun x : Euclid3 ↦ vn n x j := fun n j ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).contDiff.comp (hvn n)
  have hgrad_cont : ∀ n (jk : Fin 3 × Fin 3),
      Continuous fun x ↦ classicalGradVec3C (vn n) x jk := fun n jk ↦ by
    have heq : (fun x ↦ classicalGradVec3C (vn n) x jk) =
        partialDerivComplex jk.2 (fun y ↦ vn n y jk.1) := funext fun x ↦
      classicalGradVec3C_eq_partialDerivComplex
        (fun j ↦ ((hvn_c n j).differentiable (by simp)).differentiableAt) jk.1 jk.2
    rw [heq]
    exact (contDiff_partialDerivComplex jk.2 (hvn_c n jk.1)).continuous
  have hhess_cont : ∀ n (jkl : Fin 3 × Fin 3 × Fin 3),
      Continuous fun x ↦ classicalHessVec3C (vn n) x jkl := fun n jkl ↦ by
    have heq : (fun x ↦ classicalHessVec3C (vn n) x jkl) =
        partialDerivComplex jkl.2.1 (partialDerivComplex jkl.2.2 (fun y ↦ vn n y jkl.1)) :=
      funext fun x ↦ classicalHessVec3C_eq_partialDerivComplex (hvn n) x jkl
    rw [heq]
    exact (contDiff_partialDerivComplex jkl.2.1
      (contDiff_partialDerivComplex jkl.2.2 (hvn_c n jkl.1))).continuous
  have hhess_n : ∀ n, HasWeakSpatialHessVec U (vn n) (classicalGradVec3C (vn n))
      (classicalHessVec3C (vn n)) := fun n ↦ hasWeakSpatialHessVec_of_contDiff (hvn n)
  rw [hasWeakSpatialHessVec_iff]
  refine ⟨fun j k ↦ hasComplexMultiIndexWeakDeriv_of_tendsto_eLpNorm hq
      (hmem_coord hu j) (hmem_coord hDu (j, k))
      (fun n ↦ ((hasWeakSpatialHessVec_iff.mp (hhess_n n)).1 j k))
      (hcoord_lim j hu (fun n ↦ (hvn_c n j).continuous) htu)
      (hcoord_lim (j, k) hDu (fun n ↦ hgrad_cont n (j, k)) htDu),
    fun j k l ↦ ⟨hasComplexMultiIndexWeakDeriv_of_tendsto_eLpNorm hq
        (hmem_coord hu j) (hmem_coord hD2u (j, k, l))
        (fun n ↦ ((hasWeakSpatialHessVec_iff.mp (hhess_n n)).2 j k l).1)
        (hcoord_lim j hu (fun n ↦ (hvn_c n j).continuous) htu)
        (hcoord_lim (j, k, l) hD2u (fun n ↦ hhess_cont n (j, k, l)) htD2u),
      hasComplexMultiIndexWeakDeriv_of_tendsto_eLpNorm hq
        (hmem_coord hDu (j, k)) (hmem_coord hD2u (j, k, l))
        (fun n ↦ ((hasWeakSpatialHessVec_iff.mp (hhess_n n)).2 j k l).2)
        (hcoord_lim (j, k) hDu (fun n ↦ hgrad_cont n (j, k)) htDu)
        (hcoord_lim (j, k, l) hD2u (fun n ↦ hhess_cont n (j, k, l)) htD2u)⟩⟩

/-! ### Part 2b: $W^{2,q}(A)$ Regularity via Mollification -/

private lemma partialDerivComplex_normed_convolution {h : Euclid3 → ℂ} {Dh : Euclid3 → Vec3C}
    {q : ℝ} (hq : 1 < q) (hh : MemLp h (ENNReal.ofReal q) volume)
    (hDh : HasWeakGradScalarOn univ h Dh) (φ : ContDiffBump (0 : Euclid3)) (k : Fin 3) :
    partialDerivComplex k (φ.normed volume ⋆[lsmul ℝ ℝ, volume] h) =
      φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun y ↦ Dh y k := by
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have hh_loc : LocallyIntegrable h volume := hh.locallyIntegrable hp1
  have hφ_cd : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  have hφ_cs : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  funext x₀
  have hfd := hφ_cs.hasFDerivAt_convolution_left (L := lsmul ℝ ℝ (E := ℂ)) (μ := volume)
    (φ.contDiff_normed (n := 1)) hh_loc x₀
  rw [partialDerivComplex_apply, hfd.fderiv]
  have hex : Integrable (fun t ↦ ((lsmul ℝ ℝ (E := ℂ)).precompL Euclid3)
      (fderiv ℝ (φ.normed volume) t) (h (x₀ - t))) volume :=
    (hφ_cs.fderiv ℝ).convolutionExists_left (L := (lsmul ℝ ℝ (E := ℂ)).precompL Euclid3)
      (hφ_cd.continuous_fderiv (by simp)) hh_loc x₀
  rw [convolution_def, ContinuousLinearMap.integral_apply hex (EuclideanSpace.single k 1)]
  have hstep1 : (∫ t : Euclid3, (((lsmul ℝ ℝ (E := ℂ)).precompL Euclid3)
        (fderiv ℝ (φ.normed volume) t) (h (x₀ - t))) (EuclideanSpace.single k 1)) =
      ∫ y : Euclid3, (partialDerivReal k (φ.normed volume) (x₀ - y) : ℂ) * h y := by
    have heq : (fun t : Euclid3 ↦ (((lsmul ℝ ℝ (E := ℂ)).precompL Euclid3)
          (fderiv ℝ (φ.normed volume) t) (h (x₀ - t))) (EuclideanSpace.single k 1)) =
        fun t ↦ (partialDerivReal k (φ.normed volume) t : ℂ) * h (x₀ - t) := by
      funext t
      simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
        Complex.real_smul, partialDerivReal_apply]
    rw [heq, ← integral_sub_left_eq_self
      (fun t ↦ (partialDerivReal k (φ.normed volume) t : ℂ) * h (x₀ - t)) volume x₀]
    congr 1; funext y; simp only [sub_sub_cancel]
  rw [hstep1]
  let ψ : Euclid3 → ℝ := fun y ↦ φ.normed volume (x₀ - y)
  have hψ_test : IsSmoothCompactSupportedOn univ ψ :=
    ⟨hφ_cs.comp_homeomorph (Homeomorph.subLeft x₀),
      hφ_cd.comp (contDiff_const.sub contDiff_id), subset_univ _⟩
  have hψ_deriv : ∀ y : Euclid3, partialDerivReal k ψ y =
      -partialDerivReal k (φ.normed volume) (x₀ - y) := fun y ↦ by
    have hsub : HasFDerivAt (fun z : Euclid3 ↦ x₀ - z)
        (-ContinuousLinearMap.id ℝ Euclid3) y := by
      have h1 := (hasFDerivAt_const (𝕜 := ℝ) x₀ y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
      rwa [zero_sub] at h1
    have hcomp := ((hφ_cd.differentiable (by simp)).differentiableAt (x := x₀ - y)).hasFDerivAt.comp
      y hsub
    rw [partialDerivReal_apply]
    change (fderiv ℝ (φ.normed volume ∘ fun z ↦ x₀ - z) y) _ = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, partialDerivReal_apply]
  have hibp := (hDh k).setIntegral_mul_eq hψ_test
  rw [Measure.restrict_univ, multiIndexPartialDeriv_unitMultiIndex,
    multiIndexAbs_unitMultiIndex, pow_one] at hibp
  have hneg : (∫ y : Euclid3, (partialDerivReal k (φ.normed volume) (x₀ - y) : ℂ) * h y) =
      -(∫ y : Euclid3, h y * (partialDerivReal k ψ y : ℂ)) := by
    rw [← integral_neg]
    congr 1; funext y; rw [hψ_deriv y]; push_cast; ring
  rw [hneg, hibp]
  have hcancel : -((-1 : ℂ) * ∫ y : Euclid3, Dh y k * (ψ y : ℂ)) =
      ∫ y : Euclid3, (φ.normed volume (x₀ - y) : ℂ) * Dh y k := by
    rw [neg_mul, one_mul, neg_neg]
    congr 1; funext y; dsimp only [ψ]; ring
  rw [hcancel, ← integral_sub_left_eq_self
    (fun y ↦ (φ.normed volume (x₀ - y) : ℂ) * Dh y k) volume x₀]
  rw [convolution_def]
  congr 1; funext t
  simp only [sub_sub_cancel, ContinuousLinearMap.lsmul_apply, Complex.real_smul]

private lemma bogovskiiAnnExt_W2_regularity {R₁ R₂ q : ℝ} (d : AnnularStarCover R₁ R₂)
    (hq : 1 < q) {C₂₀ : ℝ} (hC₂₀ : 0 < C₂₀)
    (hW2 : ∀ f : Euclid3 → ℂ, ContDiff ℝ ∞ f →
      eLpNorm (classicalHessVec3C (d.bogovskiiAnnCl f)) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C₂₀ *
          (eLpNorm f (ENNReal.ofReal q) volume +
            ∑ k : Fin 3, eLpNorm (partialDerivComplex k f) (ENNReal.ofReal q) volume))
    {h : Euclid3 → ℂ} {Dh : Euclid3 → Vec3C}
    (hh : MemLp h (ENNReal.ofReal q) (volume.restrict (sphericalShell 3 R₁ R₂)))
    (hzero : ∀ x ∉ sphericalShell 3 R₁ R₂, h x = 0 ∧ Dh x = 0)
    (hDh_univ : HasWeakGradScalarOn univ h Dh)
    (hDh_lp : MemLp Dh (ENNReal.ofReal q) (volume.restrict (sphericalShell 3 R₁ R₂)))
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict (sphericalShell 3 R₁ R₂)))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict (sphericalShell 3 R₁ R₂)))
    (happrox : ∀ f : ℕ → Euclid3 → ℂ, (∀ n, ContDiff ℝ ∞ (f n)) →
      Tendsto (fun n ↦ eLpNorm ((sphericalShell 3 R₁ R₂).indicator h - f n)
        (ENNReal.ofReal q) volume) atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm (u - d.bogovskiiAnnCl (f n)) (ENNReal.ofReal q)
        (volume.restrict (sphericalShell 3 R₁ R₂))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (Du - classicalGradVec3C (d.bogovskiiAnnCl (f n)))
        (ENNReal.ofReal q) (volume.restrict (sphericalShell 3 R₁ R₂))) atTop (𝓝 0)) :
    let A := sphericalShell 3 R₁ R₂
    ∃ D2u : Euclid3 → Hess3C,
      HasWeakSpatialHessVec A u Du D2u ∧
      MemLp D2u (ENNReal.ofReal q) (volume.restrict A) ∧
      lpNorm D2u (ENNReal.ofReal q) (volume.restrict A) ≤
        (3 * C₂₀) * (lpNorm h (ENNReal.ofReal q) (volume.restrict A) +
          lpNorm Dh (ENNReal.ofReal q) (volume.restrict A)) := by
  let A : Set Euclid3 := sphericalShell 3 R₁ R₂
  let p : ℝ≥0∞ := ENNReal.ofReal q
  let μA : Measure Euclid3 := volume.restrict A
  have hA_meas : MeasurableSet A := (isOpen_sphericalShell 3 R₁ R₂).measurableSet
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hind_h : A.indicator h = h := by
    ext x; by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, (hzero x hx).1]
  have hind_Dh : A.indicator Dh = Dh := by
    ext x; by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, (hzero x hx).2]
  have hh_vol : MemLp h p volume := by
    rw [← hind_h]; exact (memLp_indicator_iff_restrict hA_meas.nullMeasurableSet).mpr hh
  have hDh_vol : MemLp Dh p volume := by
    rw [← hind_Dh]; exact (memLp_indicator_iff_restrict hA_meas.nullMeasurableSet).mpr hDh_lp
  have hDhk_vol : ∀ k : Fin 3, MemLp (fun y : Euclid3 ↦ Dh y k) p volume := fun k ↦
    (PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : Fin 3 ↦ ℂ) k).comp_memLp' hDh_vol
  let φ : ℕ → ContDiffBump (0 : Euclid3) := fun n ↦
    { rIn := 1 / (4 * ((n : ℝ) + 2))
      rOut := 1 / (2 * ((n : ℝ) + 2))
      rIn_pos := by positivity
      rIn_lt_rOut := div_lt_div_of_pos_left one_pos (by positivity) (by linarith) }
  have hφ_tend : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : (fun n : ℕ ↦ (φ n).rOut) = fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) + 2)⁻¹ := by
      ext n; dsimp only [φ]; field_simp
    rw [h2]; simpa using h1.const_mul (1 / 2 : ℝ)
  let fn : ℕ → Euclid3 → ℂ := fun n ↦ (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] h
  have hfn_cd : ∀ n, ContDiff ℝ ∞ (fn n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (n := ⊤)
      (φ n).contDiff_normed (hh_vol.locallyIntegrable hp1)
  have hfn_deriv : ∀ n k, partialDerivComplex k (fn n) =
      (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] fun y ↦ Dh y k := fun n k ↦
    partialDerivComplex_normed_convolution hq hh_vol hDh_univ (φ n) k
  have hfn_tend : Tendsto (fun n ↦ eLpNorm (A.indicator h - fn n) p volume) atTop (𝓝 0) := by
    have h := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := p) (mu := volume)
      ENNReal.ofReal_ne_top hφ_tend hh_vol
    exact h.congr fun n ↦ by rw [hind_h, eLpNorm_sub_comm]
  have hdfn_tend : ∀ k : Fin 3, Tendsto (fun n ↦
      eLpNorm (partialDerivComplex k (fn n) - fun y ↦ Dh y k) p volume) atTop (𝓝 0) := fun k ↦ by
    simpa only [hfn_deriv] using
      TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := p) (mu := volume)
        ENNReal.ofReal_ne_top hφ_tend (hDhk_vol k)
  have hW2_sub : ∀ m n,
      eLpNorm (classicalHessVec3C (d.bogovskiiAnnCl (fn m)) -
        classicalHessVec3C (d.bogovskiiAnnCl (fn n))) p μA ≤
      ENNReal.ofReal C₂₀ *
        (eLpNorm (fn m - fn n) p volume +
          ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn m) -
            partialDerivComplex k (fn n)) p volume) := fun m n ↦ by
    have hdiff : fn m - fn n = (1 : ℂ) • fn m + (-1 : ℂ) • fn n := by ext x; simp; ring
    have hlin : d.bogovskiiAnnCl (fn m) - d.bogovskiiAnnCl (fn n) =
        d.bogovskiiAnnCl (fn m - fn n) := by
      rw [hdiff, d.bogovskiiAnnCl_linear 1 (-1) (hfn_cd m).continuous (hfn_cd n).continuous]
      ext x j; simp; ring
    have hhlin : classicalHessVec3C (d.bogovskiiAnnCl (fn m)) -
        classicalHessVec3C (d.bogovskiiAnnCl (fn n)) =
        classicalHessVec3C (d.bogovskiiAnnCl (fn m - fn n)) := by
      rw [← hlin]
      have heq : d.bogovskiiAnnCl (fn m) - d.bogovskiiAnnCl (fn n) =
          (1 : ℂ) • d.bogovskiiAnnCl (fn m) + (-1 : ℂ) • d.bogovskiiAnnCl (fn n) := by
        ext x j; simp; ring
      rw [heq, classicalHessVec3C_linear 1 (-1) (d.contDiff_bogovskiiAnnCl (hfn_cd m))
        (d.contDiff_bogovskiiAnnCl (hfn_cd n))]
      ext x p; simp; ring
    have hpd_sub : ∀ k : Fin 3, partialDerivComplex k (fn m - fn n) =
        partialDerivComplex k (fn m) - partialDerivComplex k (fn n) := fun k ↦ by
      ext x
      have hd1 := ((hfn_cd m).differentiable (by simp)).differentiableAt (x := x)
      have hd2 := ((hfn_cd n).differentiable (by simp)).differentiableAt (x := x)
      rw [partialDerivComplex_apply, (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv]
      simp [partialDerivComplex_apply]
    rw [hhlin]
    calc _ ≤ eLpNorm (classicalHessVec3C (d.bogovskiiAnnCl (fn m - fn n))) p volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal C₂₀ *
            (eLpNorm (fn m - fn n) p volume +
              ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn m - fn n)) p volume) :=
          hW2 (fn m - fn n) ((hfn_cd m).sub (hfn_cd n))
      _ = _ := by simp only [hpd_sub]
  have hhess_mem : ∀ n, MemLp (classicalHessVec3C (d.bogovskiiAnnCl (fn n))) p μA := fun n ↦ by
    have hcd := d.contDiff_bogovskiiAnnCl (hfn_cd n)
    have hcoord : ∀ idx : Fin 3 × Fin 3 × Fin 3,
        Continuous fun x ↦ classicalHessVec3C (d.bogovskiiAnnCl (fn n)) x idx := fun idx ↦ by
      have heq : (fun x ↦ classicalHessVec3C (d.bogovskiiAnnCl (fn n)) x idx) =
          partialDerivComplex idx.2.1 (partialDerivComplex idx.2.2
            (fun y ↦ d.bogovskiiAnnCl (fn n) y idx.1)) :=
        funext fun x ↦ classicalHessVec3C_eq_partialDerivComplex hcd x idx
      rw [heq]
      exact (contDiff_partialDerivComplex idx.2.1 (contDiff_partialDerivComplex idx.2.2
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) idx.1).contDiff.comp hcd))).continuous
    have hcont : Continuous (classicalHessVec3C (d.bogovskiiAnnCl (fn n))) := by
      have hto : classicalHessVec3C (d.bogovskiiAnnCl (fn n)) =
          (WithLp.toLp 2) ∘ fun x idx ↦ classicalHessVec3C (d.bogovskiiAnnCl (fn n)) x idx := rfl
      rw [hto]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hcoord)
    have hA_cl : A ⊆ closedBall (0 : Euclid3) R₂ :=
      (sphericalShell_subset_ball 3 R₁ R₂).trans ball_subset_closedBall
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : Euclid3) R₂)) :=
      ⟨by simp [measure_closedBall_lt_top]⟩
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : Euclid3) R₂).exists_bound_of_continuousOn hcont.continuousOn
    exact (MemLp.of_bound hcont.aestronglyMeasurable M
      (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet hM)).mono_measure
      (Measure.restrict_mono hA_cl le_rfl)
  let D2un : ℕ → Lp Hess3C p μA :=
    fun n ↦ (hhess_mem n).toLp (classicalHessVec3C (d.bogovskiiAnnCl (fn n)))
  have hsum_err : Tendsto (fun n ↦ eLpNorm (A.indicator h - fn n) p volume +
      ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn n) - fun y ↦ Dh y k) p volume)
      atTop (𝓝 0) := by
    have hsumk : Tendsto (fun n ↦
        ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn n) - fun y ↦ Dh y k) p volume)
        atTop (𝓝 0) := by
      simp_rw [Fin.sum_univ_three]
      simpa only [add_zero] using ((hdfn_tend 0).add (hdfn_tend 1)).add (hdfn_tend 2)
    simpa only [add_zero] using hfn_tend.add hsumk
  have hcauchy : CauchySeq D2un := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (2 * C₂₀)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hsum_err.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ)))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hfnm : eLpNorm (fn m - fn n) p volume ≤
        eLpNorm (A.indicator h - fn m) p volume + eLpNorm (A.indicator h - fn n) p volume := by
      have heq : fn m - fn n = (fn m - A.indicator h) + (A.indicator h - fn n) := by ext x; simp
      rw [heq]; exact (eLpNorm_add_le hp1).trans (by rw [eLpNorm_sub_comm])
    have hdfnm : ∀ k : Fin 3, eLpNorm (partialDerivComplex k (fn m) -
          partialDerivComplex k (fn n)) p volume ≤
        eLpNorm (partialDerivComplex k (fn m) - fun y ↦ Dh y k) p volume +
          eLpNorm (partialDerivComplex k (fn n) - fun y ↦ Dh y k) p volume := fun k ↦ by
      have heq : partialDerivComplex k (fn m) - partialDerivComplex k (fn n) =
          (partialDerivComplex k (fn m) - fun y ↦ Dh y k) +
          ((fun y ↦ Dh y k) - partialDerivComplex k (fn n)) := by ext x; simp
      rw [heq]
      exact (eLpNorm_add_le hp1).trans (by
        rw [eLpNorm_sub_comm (f := fun y ↦ Dh y k) (g := partialDerivComplex k (fn n))])
    have htot_lt : eLpNorm (fn m - fn n) p volume +
        ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn m) -
          partialDerivComplex k (fn n)) p volume < ENNReal.ofReal (2 * δ) := by
      calc _ ≤ (eLpNorm (A.indicator h - fn m) p volume +
              eLpNorm (A.indicator h - fn n) p volume) +
            ∑ k : Fin 3, (eLpNorm (partialDerivComplex k (fn m) - fun y ↦ Dh y k) p volume +
              eLpNorm (partialDerivComplex k (fn n) - fun y ↦ Dh y k) p volume) :=
            add_le_add hfnm (Finset.sum_le_sum fun k _ ↦ hdfnm k)
        _ = (eLpNorm (A.indicator h - fn m) p volume +
              ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn m) - fun y ↦ Dh y k) p volume) +
            (eLpNorm (A.indicator h - fn n) p volume +
              ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn n) - fun y ↦ Dh y k) p volume) := by
            rw [Finset.sum_add_distrib]; ring
        _ < ENNReal.ofReal δ + ENNReal.ofReal δ := ENNReal.add_lt_add (hN m hm) (hN n hn)
        _ = ENNReal.ofReal (2 * δ) := by rw [← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
    have hed : edist (D2un m) (D2un n) < ENNReal.ofReal ε := by
      rw [Lp.edist_toLp_toLp]
      calc _ ≤ ENNReal.ofReal C₂₀ * (eLpNorm (fn m - fn n) p volume +
              ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn m) -
                partialDerivComplex k (fn n)) p volume) := hW2_sub m n
        _ < ENNReal.ofReal C₂₀ * ENNReal.ofReal (2 * δ) := by
            rw [mul_comm (ENNReal.ofReal C₂₀), mul_comm (ENNReal.ofReal C₂₀)]
            exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hC₂₀).ne'
              ENNReal.ofReal_ne_top htot_lt
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_mul hC₂₀.le]; congr 1; dsimp only [δ]; field_simp [hC₂₀.ne']
    rw [dist_edist, ← ENNReal.toReal_ofReal hε.le]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hed
  obtain ⟨D2u, hD2u_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hconv_D2 : Tendsto (fun n ↦ eLpNorm ((D2u : Euclid3 → Hess3C) -
      classicalHessVec3C (d.bogovskiiAnnCl (fn n))) p μA) atTop (𝓝 0) := by
    have heq : (fun n ↦ eLpNorm ((D2u : Euclid3 → Hess3C) -
          classicalHessVec3C (d.bogovskiiAnnCl (fn n))) p μA) =
        fun n ↦ ENNReal.ofReal (dist D2u (D2un n)) := by
      ext n
      rw [← edist_dist, Lp.edist_def]
      exact eLpNorm_congr_ae (EventuallyEq.rfl.sub (hhess_mem n).coeFn_toLp.symm)
    rw [heq]
    have hd : Tendsto (fun n ↦ dist D2u (D2un n)) atTop (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.mp hD2u_lim).congr fun n ↦ dist_comm (D2un n) D2u
    have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hd
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hof
  have hpair_u := happrox fn hfn_cd hfn_tend
  have hW2_eLp : eLpNorm (D2u : Euclid3 → Hess3C) p μA ≤
      ENNReal.ofReal (3 * C₂₀) * (eLpNorm h p μA + eLpNorm Dh p μA) := by
    have hDhk_le : ∑ k : Fin 3, eLpNorm (fun y : Euclid3 ↦ Dh y k) p volume ≤
        ENNReal.ofReal 3 * eLpNorm Dh p μA := by
      have hk : ∀ k : Fin 3, eLpNorm (fun y : Euclid3 ↦ Dh y k) p volume ≤ eLpNorm Dh p μA := by
        intro k
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict hA_meas.nullMeasurableSet, hind_Dh]
        exact eLpNorm_mono_eNorm (hDhk_vol k).aestronglyMeasurable fun x ↦ by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (by simpa using PiLp.norm_apply_le (Dh x) k)
      calc ∑ k : Fin 3, eLpNorm (fun y : Euclid3 ↦ Dh y k) p volume
          ≤ ∑ _k : Fin 3, eLpNorm Dh p μA := Finset.sum_le_sum fun k _ ↦ hk k
        _ = ENNReal.ofReal 3 * eLpNorm Dh p μA := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat, ENNReal.ofReal_ofNat]
    have hstep : ∀ n, eLpNorm (D2u : Euclid3 → Hess3C) p μA ≤
        eLpNorm ((D2u : Euclid3 → Hess3C) - classicalHessVec3C (d.bogovskiiAnnCl (fn n))) p μA +
        ENNReal.ofReal C₂₀ * ((eLpNorm (A.indicator h - fn n) p volume +
          ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn n) - fun y ↦ Dh y k) p volume) +
          (eLpNorm h p μA + ENNReal.ofReal 3 * eLpNorm Dh p μA)) := fun n ↦ by
      have h1 : eLpNorm (D2u : Euclid3 → Hess3C) p μA ≤
          eLpNorm ((D2u : Euclid3 → Hess3C) - classicalHessVec3C (d.bogovskiiAnnCl (fn n))) p μA +
            eLpNorm (classicalHessVec3C (d.bogovskiiAnnCl (fn n))) p μA := by
        have heq : (D2u : Euclid3 → Hess3C) =
            ((D2u : Euclid3 → Hess3C) - classicalHessVec3C (d.bogovskiiAnnCl (fn n))) +
              classicalHessVec3C (d.bogovskiiAnnCl (fn n)) := by ext x idx; simp
        conv_lhs => rw [heq]
        exact eLpNorm_add_le hp1
      have hfn_le : eLpNorm (fn n) p volume ≤
          eLpNorm (A.indicator h - fn n) p volume + eLpNorm h p μA := by
        have heq : fn n = (fn n - A.indicator h) + A.indicator h := by ext x; simp
        conv_lhs => rw [heq]
        exact (eLpNorm_add_le hp1).trans (by
          rw [eLpNorm_sub_comm,
            eLpNorm_indicator_eq_eLpNorm_restrict hA_meas.nullMeasurableSet])
      have hdfn_le : ∀ k : Fin 3, eLpNorm (partialDerivComplex k (fn n)) p volume ≤
          eLpNorm (partialDerivComplex k (fn n) - fun y ↦ Dh y k) p volume +
            eLpNorm (fun y ↦ Dh y k) p volume := fun k ↦ by
        have heq : partialDerivComplex k (fn n) =
            (partialDerivComplex k (fn n) - fun y ↦ Dh y k) + fun y ↦ Dh y k := by ext x; simp
        conv_lhs => rw [heq]
        exact eLpNorm_add_le hp1
      have hcl : eLpNorm (classicalHessVec3C (d.bogovskiiAnnCl (fn n))) p μA ≤
          ENNReal.ofReal C₂₀ * ((eLpNorm (A.indicator h - fn n) p volume +
            ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn n) - fun y ↦ Dh y k) p volume) +
            (eLpNorm h p μA + ENNReal.ofReal 3 * eLpNorm Dh p μA)) := by
        calc _ ≤ eLpNorm (classicalHessVec3C (d.bogovskiiAnnCl (fn n))) p volume :=
              eLpNorm_mono_measure _ Measure.restrict_le_self
          _ ≤ ENNReal.ofReal C₂₀ * (eLpNorm (fn n) p volume +
                ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn n)) p volume) :=
              hW2 (fn n) (hfn_cd n)
          _ ≤ ENNReal.ofReal C₂₀ * ((eLpNorm (A.indicator h - fn n) p volume + eLpNorm h p μA) +
                ∑ k : Fin 3, (eLpNorm (partialDerivComplex k (fn n) - fun y ↦ Dh y k) p volume +
                  eLpNorm (fun y ↦ Dh y k) p volume)) :=
              mul_le_mul_of_nonneg_left
                (add_le_add hfn_le (Finset.sum_le_sum fun k _ ↦ hdfn_le k)) zero_le
          _ = ENNReal.ofReal C₂₀ * ((eLpNorm (A.indicator h - fn n) p volume +
                ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn n) - fun y ↦ Dh y k) p volume) +
                (eLpNorm h p μA + ∑ k : Fin 3, eLpNorm (fun y ↦ Dh y k) p volume)) := by
              rw [Finset.sum_add_distrib]; ring
          _ ≤ _ := by gcongr
      exact h1.trans (add_le_add le_rfl hcl)
    have hlim : Tendsto (fun n ↦
        eLpNorm ((D2u : Euclid3 → Hess3C) - classicalHessVec3C (d.bogovskiiAnnCl (fn n))) p μA +
        ENNReal.ofReal C₂₀ * ((eLpNorm (A.indicator h - fn n) p volume +
          ∑ k : Fin 3, eLpNorm (partialDerivComplex k (fn n) - fun y ↦ Dh y k) p volume) +
          (eLpNorm h p μA + ENNReal.ofReal 3 * eLpNorm Dh p μA)))
        atTop (𝓝 (ENNReal.ofReal C₂₀ *
          (eLpNorm h p μA + ENNReal.ofReal 3 * eLpNorm Dh p μA))) := by
      have h1 := hconv_D2.add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C₂₀)
        (hsum_err.add (tendsto_const_nhds
          (x := eLpNorm h p μA + ENNReal.ofReal 3 * eLpNorm Dh p μA)))
        (Or.inr ENNReal.ofReal_ne_top))
      simpa using h1
    have hle1 := ge_of_tendsto hlim (Eventually.of_forall hstep)
    calc eLpNorm (D2u : Euclid3 → Hess3C) p μA
        ≤ ENNReal.ofReal C₂₀ * (eLpNorm h p μA + ENNReal.ofReal 3 * eLpNorm Dh p μA) := hle1
      _ ≤ ENNReal.ofReal C₂₀ * (ENNReal.ofReal 3 * eLpNorm h p μA +
            ENNReal.ofReal 3 * eLpNorm Dh p μA) := by
          gcongr
          calc eLpNorm h p μA = 1 * eLpNorm h p μA := (one_mul _).symm
            _ ≤ ENNReal.ofReal 3 * eLpNorm h p μA := by
                gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ = ENNReal.ofReal (3 * C₂₀) * (eLpNorm h p μA + eLpNorm Dh p μA) := by
          rw [← mul_add, ← mul_assoc, mul_comm (ENNReal.ofReal C₂₀),
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨(D2u : Euclid3 → Hess3C),
    hasWeakSpatialHessVec_of_tendsto_eLpNorm hq hu hDu (Lp.memLp D2u)
      (fun n ↦ d.contDiff_bogovskiiAnnCl (hfn_cd n)) hpair_u.1 hpair_u.2 hconv_D2,
    Lp.memLp D2u, ?_⟩
  have hfin_h : eLpNorm h p μA ≠ ⊤ := hh.eLpNorm_lt_top.ne
  have hfin_Dh : eLpNorm Dh p μA ≠ ⊤ := hDh_lp.eLpNorm_lt_top.ne
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_add hfin_h hfin_Dh]
  have hmono := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_h, hfin_Dh⟩)) hW2_eLp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * C₂₀)] using hmono

/-! ### Part 4: $W^{-1,q}(\Omega_R) \to L^q(A)$ Smoothing Bound -/

private lemma bogovskiiAnnExt_negSobolev_bound {R₁ R₂ q : ℝ} (d : AnnularStarCover R₁ R₂)
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hq : 1 < q)
    (B : (Euclid3 → ℂ) → Euclid3 → Vec3C)
    (hB_mem : ∀ h : Euclid3 → ℂ, IsZeroMeanOn (sphericalShell 3 R₁ R₂) h →
      MemLp h (ENNReal.ofReal q) (volume.restrict (sphericalShell 3 R₁ R₂)) →
      MemLp (B h) (ENNReal.ofReal q) (volume.restrict (sphericalShell 3 R₁ R₂)))
    (hpair : ∀ (h : Euclid3 → ℂ) (Ψ : Euclid3 → Vec3C),
      IsZeroMeanOn (sphericalShell 3 R₁ R₂) h →
      MemLp h (ENNReal.ofReal q) (volume.restrict (sphericalShell 3 R₁ R₂)) →
      ContDiff ℝ ∞ Ψ →
      ∫ x in sphericalShell 3 R₁ R₂, ∑ j : Fin 3, B h x j * Ψ x j =
        ∫ y in sphericalShell 3 R₁ R₂, h y * d.bogovskiiAnnAdj Ψ y)
    (Ω : Set Euclid3) (R : ℝ) (χ : Euclid3 → ℝ)
    (hΩ : IsOpen Ω) (hcompl : Ωᶜ ⊆ closedBall 0 R₁) (hR₂R : R₂ ≤ R)
    (hχ : IsSmoothCompactSupportedOn (ball 0 R₂) χ)
    (hχ1 : ∀ x ∈ closedBall 0 R₁, χ x = 1) :
    let A := sphericalShell 3 R₁ R₂
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ v : Euclid3 → Vec3C,
        MemLp v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) →
        (∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn (ball 0 R) φ →
          ∫ x in truncatedDomain Ω R,
            ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ) = 0) →
        let h_v : Euclid3 → ℂ := fun x ↦
          ∑ k : Fin 3, (partialDerivReal k χ x : ℂ) * v x k
        IsZeroMeanOn A h_v ∧
        lpNorm (B h_v) (ENNReal.ofReal q) (volume.restrict A) ≤
          C₀ * negSobolevNormOn q (truncatedDomain Ω R) v := by
  let A : Set Euclid3 := sphericalShell 3 R₁ R₂
  let ΩR : Set Euclid3 := truncatedDomain Ω R
  let p : ℝ≥0∞ := ENNReal.ofReal q
  let q' : ℝ := q / (q - 1)
  let p' : ℝ≥0∞ := ENNReal.ofReal q'
  let μA : Measure Euclid3 := volume.restrict A
  let μΩR : Measure Euclid3 := volume.restrict ΩR
  let μB : Measure Euclid3 := volume.restrict (ball (0 : Euclid3) (R₂ + 1))
  have hA_open : IsOpen A := isOpen_sphericalShell 3 R₁ R₂
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  have hΩR_meas : MeasurableSet ΩR := (isOpen_truncatedDomain hΩ R).measurableSet
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqsub : 0 < q - 1 := sub_pos.mpr hq
  have hq'0 : 0 < q' := div_pos hq0 hqsub
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq.le
  have hp'1 : 1 ≤ p' := ENNReal.one_le_ofReal.mpr
    (by dsimp only [q']; rw [one_le_div hqsub]; linarith)
  have hconj : p.HolderConjugate p' := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_inv_of_pos hq'0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : q⁻¹ + q'⁻¹ = 1 := by dsimp only [q']; field_simp [hq0.ne', hqsub.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have : p.HolderConjugate p' := hconj
  have hA_ΩR : A ⊆ ΩR := fun x hx ↦ by
    rw [mem_sphericalShell] at hx
    rw [mem_truncatedDomain]
    refine ⟨by_contra fun hnot ↦ not_le.mpr hx.1 (by simpa [mem_closedBall] using hcompl hnot),
      lt_of_lt_of_le hx.2 hR₂R⟩
  have hA_ball : A ⊆ ball (0 : Euclid3) (R₂ + 1) :=
    (sphericalShell_subset_ball 3 R₁ R₂).trans (ball_subset_ball (by linarith))
  -- Vanishing of `∂_k χ` on `closedBall 0 R₁` and global bounds on `∂_k χ`, `D(∂_k χ)`.
  have hdχ_zero : ∀ (k : Fin 3) (x : Euclid3), x ∈ closedBall 0 R₁ →
      partialDerivReal k χ x = 0 := by
    intro k x hx
    have hball : ∀ y ∈ ball (0 : Euclid3) R₁, partialDerivReal k χ y = 0 := fun y hy ↦ by
      have hev : χ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦
          hχ1 z (ball_subset_closedBall hz)
      rw [partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply]; simp
    have hcl : closedBall (0 : Euclid3) R₁ = closure (ball (0 : Euclid3) R₁) :=
      (closure_ball (0 : Euclid3) hR₁.ne').symm
    rw [hcl] at hx
    have hclosed : IsClosed {y : Euclid3 | partialDerivReal k χ y = 0} :=
      isClosed_eq (contDiff_partialDerivReal k hχ.2.1).continuous continuous_const
    exact closure_minimal (fun y hy ↦ hball y hy) hclosed hx
  have hdχ_bd_ex : ∀ k : Fin 3, ∃ M : ℝ, ∀ x : Euclid3, ‖partialDerivReal k χ x‖ ≤ M := fun k ↦
    (contDiff_partialDerivReal k hχ.2.1).continuous.bounded_above_of_compact_support
      (hχ.partialDerivReal k).1
  choose Mk1 hMk1 using hdχ_bd_ex
  let M₁ : ℝ := ∑ k : Fin 3, max (Mk1 k) 0
  have hM₁0 : 0 ≤ M₁ := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  have hdχ_bd : ∀ (k : Fin 3) (x : Euclid3), ‖partialDerivReal k χ x‖ ≤ M₁ := fun k x ↦
    (hMk1 k x).trans ((le_max_left _ _).trans (Finset.single_le_sum
      (fun j _ ↦ le_max_right (Mk1 j) 0) (Finset.mem_univ k)))
  have hddχ_bd_ex : ∀ k : Fin 3, ∃ M : ℝ, ∀ x : Euclid3,
      ‖fderiv ℝ (partialDerivReal k χ) x‖ ≤ M := fun k ↦
    ((contDiff_partialDerivReal k hχ.2.1).continuous_fderiv
      (by simp)).bounded_above_of_compact_support ((hχ.partialDerivReal k).1.fderiv ℝ)
  choose Mk2 hMk2 using hddχ_bd_ex
  let M₂ : ℝ := ∑ k : Fin 3, max (Mk2 k) 0
  have hM₂0 : 0 ≤ M₂ := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  have hddχ_bd : ∀ (k : Fin 3) (x : Euclid3), ‖fderiv ℝ (partialDerivReal k χ) x‖ ≤ M₂ := fun k x ↦
    (hMk2 k x).trans ((le_max_left _ _).trans (Finset.single_le_sum
      (fun j _ ↦ le_max_right (Mk2 j) 0) (Finset.mem_univ k)))
  have hrad_mvt : ∀ (k : Fin 3) (x : Euclid3), R₁ < ‖x‖ →
      ‖partialDerivReal k χ x‖ ≤ M₂ * (‖x‖ - R₁) := fun k x hx ↦ by
    have hx_pos : 0 < ‖x‖ := hR₁.trans hx
    let y : Euclid3 := (R₁ / ‖x‖) • x
    have hy_norm : ‖y‖ = R₁ := by
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR₁.le hx_pos.le),
        div_mul_cancel₀ _ hx_pos.ne']
    have hy_mem : y ∈ closedBall (0 : Euclid3) R₁ := by simp [mem_closedBall, hy_norm]
    have hxy_norm : ‖x - y‖ = ‖x‖ - R₁ := by
      have hsub : x - y = (1 - R₁ / ‖x‖) • x := by dsimp only [y]; rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hx_pos).mpr hx.le)),
        sub_mul, one_mul, div_mul_cancel₀ _ hx_pos.ne']
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (f := partialDerivReal k χ)
      (fun z _ ↦ ((contDiff_partialDerivReal k hχ.2.1).differentiable (by simp)).differentiableAt)
      (fun z _ ↦ hddχ_bd k z) (mem_univ y) (mem_univ x)
    simpa only [hdχ_zero k y hy_mem, sub_zero, hxy_norm] using hmvt
  -- Inner-shell smooth cutoff sequence `ρ n`.
  obtain ⟨c, hc0, hc_cut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := Euclid3)
  let ε : ℕ → ℝ := fun n ↦ (R₂ - R₁) / (4 * ((n : ℝ) + 1))
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ div_pos (sub_pos.mpr hR₁₂) (by positivity)
  have hψ_ex : ∀ n : ℕ, ∃ ψ : Euclid3 → ℝ, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
      EqOn ψ 1 (closedBall 0 (R₁ + ε n / 2)) ∧ tsupport ψ ⊆ closedBall 0 (R₁ + ε n) ∧
      ∀ x : Euclid3, ‖∇ ψ x‖ ≤ c / (ε n / 2) := fun n ↦ by
    obtain ⟨ψ, h1, h2, h3, h4, h5, _⟩ := hc_cut (0 : Euclid3)
      (r := R₁ + ε n / 2) (R := R₁ + ε n) (by linarith [hε_pos n]) (by linarith [hε_pos n])
    refine ⟨ψ, h1, h2, h3, h4, fun x ↦ ?_⟩
    simpa [show R₁ + ε n - (R₁ + ε n / 2) = ε n / 2 by ring] using h5 x
  choose ψ hψ_cd hψ_rng hψ_one hψ_supp hψ_grad using hψ_ex
  let ρ : ℕ → Euclid3 → ℝ := fun n x ↦ 1 - ψ n x
  have hρ_cd : ∀ n, ContDiff ℝ ∞ (ρ n) := fun n ↦ contDiff_const.sub (hψ_cd n)
  have hρ_Icc : ∀ n x, 0 ≤ ρ n x ∧ ρ n x ≤ 1 := fun n x ↦ by
    have h := hψ_rng n (mem_range_self x)
    exact ⟨by dsimp only [ρ]; linarith [h.2], by dsimp only [ρ]; linarith [h.1]⟩
  have hρ_zero : ∀ n x, x ∈ closedBall (0 : Euclid3) (R₁ + ε n / 2) → ρ n x = 0 := fun n x hx ↦ by
    dsimp only [ρ]; rw [hψ_one n hx]; simp
  have hρ_tend : ∀ x ∈ A, Tendsto (fun n ↦ ρ n x) atTop (𝓝 1) := by
    intro x hx
    rw [mem_sphericalShell] at hx
    have hε_tend : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : ε = fun n : ℕ ↦ ((R₂ - R₁) / 4) * ((n : ℝ) + 1)⁻¹ := by
        ext n; dsimp only [ε]; field_simp
      rw [h2]; simpa using h1.const_mul ((R₂ - R₁) / 4)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hε_tend.eventually (Iio_mem_nhds (sub_pos.mpr hx.1))] with n hn
    have hnot : x ∉ closedBall (0 : Euclid3) (R₁ + ε n) := by
      simp only [mem_closedBall, dist_zero_right, not_le]; linarith [mem_Iio.mp hn]
    have h0 : ψ n x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hψ_supp n hm)
    dsimp only [ρ]; rw [h0, sub_zero]
  let g : ℕ → Fin 3 → Euclid3 → ℝ := fun n k x ↦ ρ n x * partialDerivReal k χ x
  have hg_testA : ∀ n k, IsSmoothCompactSupportedOn A (g n k) := fun n k ↦ by
    refine ⟨(hχ.partialDerivReal k).1.mul_left, (hρ_cd n).mul (contDiff_partialDerivReal k hχ.2.1),
      ?_⟩
    intro x hx
    have hx_ball : x ∈ ball (0 : Euclid3) R₂ :=
      hχ.2.2 ((tsupport_partialDerivReal_subset k χ)
        ((tsupport_mul_subset_right (f := ρ n) (g := partialDerivReal k χ)) hx))
    have hx_not_in : x ∉ ball (0 : Euclid3) (R₁ + ε n / 2) := by
      intro hin
      have h0 : g n k =ᶠ[𝓝 x] 0 :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hin) fun z hz ↦ by
          simp only [g, Pi.zero_apply]
          rw [hρ_zero n z (ball_subset_closedBall hz), zero_mul]
      exact (notMem_tsupport_iff_eventuallyEq.mpr h0) hx
    rw [mem_sphericalShell]
    rw [mem_ball_zero_iff] at hx_ball hx_not_in
    exact ⟨lt_of_lt_of_le (by linarith [hε_pos n]) (not_lt.mp hx_not_in), hx_ball⟩
  have hg_bd : ∀ n k x, ‖g n k x‖ ≤ M₁ := fun n k x ↦ by
    dsimp only [g]
    rw [norm_mul, Real.norm_of_nonneg (hρ_Icc n x).1]
    exact (mul_le_mul_of_nonneg_right (hρ_Icc n x).2 (norm_nonneg _)).trans
      (by rw [one_mul]; exact hdχ_bd k x)
  have hdg_bd : ∀ n k l x, ‖partialDerivReal l (g n k) x‖ ≤ (2 * c + 1) * M₂ := fun n k l x ↦ by
    have hd_prod : partialDerivReal l (g n k) x =
        partialDerivReal l (ρ n) x * partialDerivReal k χ x +
          ρ n x * partialDerivReal l (partialDerivReal k χ) x := by
      have h1 := ((hρ_cd n).differentiable (by simp)).differentiableAt (x := x)
      have h2 := ((contDiff_partialDerivReal k hχ.2.1).differentiable
        (by simp)).differentiableAt (x := x)
      rw [partialDerivReal_apply]
      change (fderiv ℝ (ρ n * partialDerivReal k χ) x) _ = _
      rw [(h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv]
      simp [partialDerivReal_apply]; ring
    rw [hd_prod]
    have ht2 : ‖ρ n x * partialDerivReal l (partialDerivReal k χ) x‖ ≤ M₂ := by
      rw [norm_mul, Real.norm_of_nonneg (hρ_Icc n x).1, partialDerivReal_apply]
      have hle : ‖fderiv ℝ (partialDerivReal k χ) x (EuclideanSpace.single l 1)‖ ≤ M₂ :=
        ((fderiv ℝ (partialDerivReal k χ) x).le_opNorm _).trans (by
          simpa using hddχ_bd k x)
      exact (mul_le_mul_of_nonneg_right (hρ_Icc n x).2 (norm_nonneg _)).trans
        (by rw [one_mul]; exact hle)
    have ht1 : ‖partialDerivReal l (ρ n) x * partialDerivReal k χ x‖ ≤ 2 * c * M₂ := by
      by_cases hle1 : ‖x‖ ≤ R₁
      · rw [hdχ_zero k x (by simp [mem_closedBall, hle1]), mul_zero, norm_zero]
        positivity
      · push Not at hle1
        by_cases hle2 : ‖x‖ ≤ R₁ + ε n
        · have hdρ_le : ‖partialDerivReal l (ρ n) x‖ ≤ 2 * c / ε n := by
            have hd_eq : partialDerivReal l (ρ n) x = -partialDerivReal l (ψ n) x := by
              have h1 := ((hψ_cd n).differentiable (by simp)).differentiableAt (x := x)
              rw [partialDerivReal_apply]
              change (fderiv ℝ ((fun _ ↦ (1 : ℝ)) - ψ n) x) _ = _
              rw [((hasFDerivAt_const (1 : ℝ) x).sub h1.hasFDerivAt).fderiv]
              simp [partialDerivReal_apply]
            rw [hd_eq, norm_neg, partialDerivReal_apply, ← inner_gradient_left]
            calc ‖⟪∇ (ψ n) x, EuclideanSpace.single l (1 : ℝ)⟫_ℝ‖
                ≤ ‖∇ (ψ n) x‖ * ‖EuclideanSpace.single l (1 : ℝ)‖ := norm_inner_le_norm _ _
              _ = ‖∇ (ψ n) x‖ := by simp
              _ ≤ c / (ε n / 2) := hψ_grad n x
              _ = 2 * c / ε n := by field_simp [(hε_pos n).ne']
          rw [norm_mul]
          calc ‖partialDerivReal l (ρ n) x‖ * ‖partialDerivReal k χ x‖
              ≤ (2 * c / ε n) * (M₂ * (‖x‖ - R₁)) :=
                mul_le_mul hdρ_le (hrad_mvt k x hle1) (norm_nonneg _) (by positivity)
            _ ≤ (2 * c / ε n) * (M₂ * ε n) := by
                gcongr; linarith
            _ = 2 * c * M₂ := by field_simp [(hε_pos n).ne']
        · push Not at hle2
          have hnot : x ∉ tsupport (ψ n) := fun hm ↦
            not_le.mpr hle2 (by simpa [mem_closedBall] using hψ_supp n hm)
          have h0 : ψ n =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          have h1 : ρ n =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := h0.mono fun z hz ↦ by dsimp only [ρ]; simp [hz]
          rw [partialDerivReal_apply, h1.fderiv_eq, fderiv_const_apply]
          simp only [zero_apply, partialDerivReal_apply, zero_mul, norm_zero]
          positivity
    exact (norm_add_le _ _).trans (by linarith)
  -- Uniform adjoint $W^{1,q'}$ constant `C_adj` and total smoothing constant `C₀`.
  obtain ⟨C_adj, hC_adj_pos, hAdj_W1⟩ :=
    d.exists_eLpNorm_bogovskiiAnnAdj_W1_le hq (by linarith : 0 < R₂ + 1)
  let C₀ : ℝ := (3 * M₁ + 9 * ((2 * c + 1) * M₂ + M₁)) * C_adj + 1
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun v hv hdiv0 ↦ ?_⟩
  let h_v : Euclid3 → ℂ := fun x ↦ ∑ k : Fin 3, (partialDerivReal k χ x : ℂ) * v x k
  have hv_A : MemLp v p μA := hv.mono_measure (Measure.restrict_mono hA_ΩR le_rfl)
  have hh_v_mem : MemLp h_v p μA := by
    have hterm : ∀ k : Fin 3, MemLp (fun x ↦ (partialDerivReal k χ x : ℂ) * v x k) p μA := by
      intro k
      have hvk : MemLp (fun x ↦ v x k) p μA :=
        (PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : Fin 3 ↦ ℂ) k).comp_memLp' hv_A
      have hmeas : AEStronglyMeasurable (fun x ↦ (partialDerivReal k χ x : ℂ) * v x k) μA :=
        (Complex.continuous_ofReal.comp
          (contDiff_partialDerivReal k hχ.2.1).continuous).aestronglyMeasurable.mul
          hvk.aestronglyMeasurable
      exact (hvk.const_mul (M₁ : ℂ)).of_le hmeas (ae_of_all _ fun x ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hM₁0]
        exact mul_le_mul_of_nonneg_right (hdχ_bd k x) (norm_nonneg _))
    have hsum : h_v = ∑ k : Fin 3, fun x ↦ (partialDerivReal k χ x : ℂ) * v x k := by
      ext x; simp [h_v]
    rw [hsum]
    exact Finset.sum_induction (fun k x ↦ (partialDerivReal k χ x : ℂ) * v x k)
      (fun f ↦ MemLp f p μA) (fun _ _ ha hb ↦ ha.add hb) MemLp.zero fun k _ ↦ hterm k
  have hA_fin : IsFiniteMeasure μA :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (sphericalShell_subset_ball 3 R₁ R₂))
        measure_ball_lt_top⟩
  have hh_v_int : IntegrableOn h_v A volume := hh_v_mem.integrable hp1
  have hh_v_zero_compl : ∀ x ∉ A, h_v x = 0 := fun x hx ↦ by
    dsimp only [h_v]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [mem_sphericalShell] at hx; push Not at hx
    by_cases h1 : ‖x‖ ≤ R₁
    · rw [hdχ_zero k x (by simp [mem_closedBall, h1])]; simp
    · push Not at h1
      have h2 : R₂ ≤ ‖x‖ := hx h1
      have hnot : x ∉ tsupport (partialDerivReal k χ) := fun hm ↦
        not_le.mpr (mem_ball_zero_iff.mp (hχ.2.2 (tsupport_partialDerivReal_subset k χ hm))) h2
      rw [image_eq_zero_of_notMem_tsupport hnot]; simp
  have hh_v_mean : IsZeroMeanOn A h_v := by
    rw [isZeroMeanOn_iff]
    refine ⟨hh_v_int, ?_⟩
    have hind : A.indicator h_v = ΩR.indicator h_v := by
      ext x
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA, indicator_of_mem (hA_ΩR hxA)]
      · rw [indicator_of_notMem hxA]
        by_cases hxR : x ∈ ΩR
        · rw [indicator_of_mem hxR, hh_v_zero_compl x hxA]
        · rw [indicator_of_notMem hxR]
    have heq_int : ∫ x in A, h_v x = ∫ x in ΩR, h_v x := by
      rw [← integral_indicator hA_meas, ← integral_indicator hΩR_meas, hind]
    rw [heq_int]
    have hχR : IsSmoothCompactSupportedOn (ball 0 R) χ :=
      ⟨hχ.1, hχ.2.1, hχ.2.2.trans (ball_subset_ball hR₂R)⟩
    have hcomm : (∫ x in ΩR, h_v x) =
        ∫ x in ΩR, ∑ k : Fin 3, v x k * (partialDerivReal k χ x : ℂ) := by
      congr 1; ext x; dsimp only [h_v]; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hcomm, hdiv0 χ hχR]
  refine ⟨hh_v_mean, ?_⟩
  -- Duality bound for `B h_v` against every `Ψ ∈ C_c^\infty(A; ℂ^3)`.
  have hpair_bd : ∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ A →
      ‖∫ x in A, ∑ j : Fin 3, B h_v x j * Ψ x j‖ ≤
        C₀ * negSobolevNormOn q ΩR v * lpNorm Ψ p' μA := by
    intro Ψ hΨ_cd hΨ_cs hΨ_supp
    have hΨ_ball : tsupport Ψ ⊆ ball (0 : Euclid3) (R₂ + 1) := hΨ_supp.trans hA_ball
    have hΨ_eLp_eq : eLpNorm Ψ p' μB = eLpNorm Ψ p' μA := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
        ← eLpNorm_indicator_eq_eLpNorm_restrict hA_meas.nullMeasurableSet]
      congr 1; funext x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem (hA_ball hx), indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        by_cases hxb : x ∈ ball (0 : Euclid3) (R₂ + 1)
        · rw [indicator_of_mem hxb]
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hΨ_supp hm)
        · rw [indicator_of_notMem hxb]
    have hAdj := hAdj_W1 Ψ hΨ_cd hΨ_cs hΨ_ball
    rw [hΨ_eLp_eq] at hAdj
    let w : Euclid3 → ℂ := d.bogovskiiAnnAdj Ψ
    have hw_cd : ContDiff ℝ ∞ w := d.contDiff_bogovskiiAnnAdj hΨ_cd
    let Φ : ℕ → Euclid3 → Vec3C := fun n y ↦
      WithLp.toLp 2 fun k : Fin 3 ↦ (g n k y : ℂ) * w y
    have hΦ_test : ∀ n, IsSmoothCompactVec3TestOn ΩR (Φ n) := fun n k ↦ by
      have hgk : IsSmoothCompactSupportedOn ΩR (g n k) :=
        ⟨(hg_testA n k).1, (hg_testA n k).2.1, (hg_testA n k).2.2.trans hA_ΩR⟩
      have hre : (fun y ↦ (Φ n y k).re) = fun y ↦ g n k y * (w y).re := by ext y; simp [Φ]
      have him : (fun y ↦ (Φ n y k).im) = fun y ↦ g n k y * (w y).im := by ext y; simp [Φ]
      refine ⟨?_, ?_⟩
      · rw [hre]
        exact ⟨hgk.1.mul_right, hgk.2.1.mul (Complex.reCLM.contDiff.comp hw_cd),
          (tsupport_mul_subset_left (f := g n k)).trans hgk.2.2⟩
      · rw [him]
        exact ⟨hgk.1.mul_right, hgk.2.1.mul (Complex.imCLM.contDiff.comp hw_cd),
          (tsupport_mul_subset_left (f := g n k)).trans hgk.2.2⟩
    have hΦ_w1 : ∀ n, sobolevW1qNormOn q' ΩR (Φ n) (classicalGradVec3C (Φ n)) ≤
        C₀ * lpNorm Ψ p' μA := fun n ↦ by
      have hΦ_zero : ∀ y ∉ A, Φ n y = 0 := fun y hy ↦ by
        ext k; simp only [Φ, PiLp.zero_apply]
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hy ((hg_testA n k).2.2 hm)]; simp
      have hdΦ_eq : ∀ y (kl : Fin 3 × Fin 3), classicalGradVec3C (Φ n) y kl =
          (partialDerivReal kl.2 (g n kl.1) y : ℂ) * w y +
            (g n kl.1 y : ℂ) * partialDerivComplex kl.2 w y := fun y kl ↦ by
        have hcomp : ∀ j : Fin 3, DifferentiableAt ℝ (fun z ↦ Φ n z j) y := fun j ↦
          (((Complex.ofRealCLM.contDiff.comp (hg_testA n j).2.1).mul hw_cd).differentiable
            (by simp)).differentiableAt
        rw [classicalGradVec3C_eq_partialDerivComplex hcomp kl.1 kl.2]
        have h1 : HasFDerivAt (fun z : Euclid3 ↦ (g n kl.1 z : ℂ))
            (Complex.ofRealCLM.comp (fderiv ℝ (g n kl.1) y)) y :=
          Complex.ofRealCLM.hasFDerivAt.comp y
            (((hg_testA n kl.1).2.1.differentiable (by simp)).differentiableAt.hasFDerivAt)
        have h2 := (hw_cd.differentiable (by simp)).differentiableAt (x := y)
        change partialDerivComplex kl.2 (fun z ↦ (g n kl.1 z : ℂ) * w z) y = _
        rw [partialDerivComplex_apply]
        change (fderiv ℝ ((fun z ↦ (g n kl.1 z : ℂ)) * w) y) _ = _
        rw [(h1.mul h2.hasFDerivAt).fderiv]
        simp [partialDerivComplex_apply, partialDerivReal_apply]; ring
      have hdΦ_zero : ∀ y ∉ A, classicalGradVec3C (Φ n) y = 0 := fun y hy ↦ by
        ext kl; rw [hdΦ_eq y kl, PiLp.zero_apply]
        have h1 : g n kl.1 y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hy ((hg_testA n kl.1).2.2 hm)
        have h2 : partialDerivReal kl.2 (g n kl.1) y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            hy ((tsupport_partialDerivReal_subset kl.2 _ hm |> (hg_testA n kl.1).2.2))
        rw [h1, h2]; simp
      have hμA_le : μA ≤ μB := Measure.restrict_mono hA_ball le_rfl
      have hΦ_eLp : eLpNorm (Φ n) p' μΩR ≤ ENNReal.ofReal (3 * M₁ * C_adj) * eLpNorm Ψ p' μA := by
        have hind : ΩR.indicator (Φ n) = A.indicator (Φ n) := by
          ext y; by_cases hy : y ∈ A
          · rw [indicator_of_mem (hA_ΩR hy), indicator_of_mem hy]
          · rw [indicator_of_notMem hy]
            by_cases hyR : y ∈ ΩR
            · rw [indicator_of_mem hyR, hΦ_zero y hy]
            · rw [indicator_of_notMem hyR]
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩR_meas.nullMeasurableSet, hind,
          eLpNorm_indicator_eq_eLpNorm_restrict hA_meas.nullMeasurableSet]
        have hmeas :=
          (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) p' (U := A)).1.aestronglyMeasurable
        calc eLpNorm (Φ n) p' μA
            ≤ ∑ k : Fin 3, eLpNorm (fun y ↦ Φ n y k) p' μA := eLpNorm_piLp_le_sum hp'1 hmeas
          _ ≤ ∑ _k : Fin 3, ENNReal.ofReal M₁ * eLpNorm w p' μB :=
              Finset.sum_le_sum fun k _ ↦ by
                have hm_k : AEStronglyMeasurable (fun y ↦ (g n k y : ℂ) * w y) μA :=
                  ((Complex.continuous_ofReal.comp
                    (hg_testA n k).2.1.continuous).mul hw_cd.continuous).aestronglyMeasurable
                calc eLpNorm (fun y ↦ (g n k y : ℂ) * w y) p' μA
                    ≤ eLpNorm ((M₁ : ℝ) • w) p' μA :=
                      eLpNorm_mono_eNorm hm_k fun y ↦ by
                        rw [← ofReal_norm, ← ofReal_norm, Pi.smul_apply, norm_mul, norm_smul,
                          Complex.norm_real, Real.norm_of_nonneg hM₁0]
                        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hg_bd n k y)
                          (norm_nonneg _))
                  _ ≤ eLpNorm ((M₁ : ℝ) • w) p' μB := eLpNorm_mono_measure _ hμA_le
                  _ = ENNReal.ofReal M₁ * eLpNorm w p' μB := by
                      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM₁0]
          _ = ENNReal.ofReal (3 * M₁) * eLpNorm w p' μB := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_ofNat, ← mul_assoc,
                ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
          _ ≤ ENNReal.ofReal (3 * M₁) * (ENNReal.ofReal C_adj * eLpNorm Ψ p' μA) := by
              gcongr; exact hAdj.1
          _ = ENNReal.ofReal (3 * M₁ * C_adj) * eLpNorm Ψ p' μA := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hdΦ_eLp : eLpNorm (classicalGradVec3C (Φ n)) p' μΩR ≤
          ENNReal.ofReal (9 * ((2 * c + 1) * M₂ + M₁) * C_adj) * eLpNorm Ψ p' μA := by
        have hind : ΩR.indicator (classicalGradVec3C (Φ n)) =
            A.indicator (classicalGradVec3C (Φ n)) := by
          ext y; by_cases hy : y ∈ A
          · rw [indicator_of_mem (hA_ΩR hy), indicator_of_mem hy]
          · rw [indicator_of_notMem hy]
            by_cases hyR : y ∈ ΩR
            · rw [indicator_of_mem hyR, hdΦ_zero y hy]
            · rw [indicator_of_notMem hyR]
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩR_meas.nullMeasurableSet, hind,
          eLpNorm_indicator_eq_eLpNorm_restrict hA_meas.nullMeasurableSet]
        have hmeas := (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) p'
          (U := A)).2.1.aestronglyMeasurable
        have hkl : ∀ kl : Fin 3 × Fin 3, eLpNorm (fun y ↦ classicalGradVec3C (Φ n) y kl) p' μA ≤
            ENNReal.ofReal (((2 * c + 1) * M₂ + M₁) * C_adj) * eLpNorm Ψ p' μA := fun kl ↦ by
          have heq : (fun y ↦ classicalGradVec3C (Φ n) y kl) =
              (fun y ↦ (partialDerivReal kl.2 (g n kl.1) y : ℂ) * w y) +
              (fun y ↦ (g n kl.1 y : ℂ) * partialDerivComplex kl.2 w y) :=
            funext fun y ↦ hdΦ_eq y kl
          rw [heq]
          have h1 : eLpNorm (fun y ↦ (partialDerivReal kl.2 (g n kl.1) y : ℂ) * w y) p' μA ≤
              ENNReal.ofReal ((2 * c + 1) * M₂) * eLpNorm w p' μB := by
            have hM2c : 0 ≤ (2 * c + 1) * M₂ := by positivity
            have hm1 : AEStronglyMeasurable
                (fun y ↦ (partialDerivReal kl.2 (g n kl.1) y : ℂ) * w y) μA :=
              ((Complex.continuous_ofReal.comp
                (contDiff_partialDerivReal kl.2 (hg_testA n kl.1).2.1).continuous).mul
                hw_cd.continuous).aestronglyMeasurable
            calc _ ≤ eLpNorm (((2 * c + 1) * M₂ : ℝ) • w) p' μA :=
                  eLpNorm_mono_eNorm hm1 fun y ↦ by
                    rw [← ofReal_norm, ← ofReal_norm, Pi.smul_apply, norm_mul, norm_smul,
                      Complex.norm_real, Real.norm_of_nonneg hM2c]
                    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                      (hdg_bd n kl.1 kl.2 y) (norm_nonneg _))
              _ ≤ eLpNorm (((2 * c + 1) * M₂ : ℝ) • w) p' μB := eLpNorm_mono_measure _ hμA_le
              _ = ENNReal.ofReal ((2 * c + 1) * M₂) * eLpNorm w p' μB := by
                  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM2c]
          have h2 : eLpNorm (fun y ↦ (g n kl.1 y : ℂ) * partialDerivComplex kl.2 w y) p' μA ≤
              ENNReal.ofReal M₁ * eLpNorm (partialDerivComplex kl.2 w) p' μB := by
            have hm2 : AEStronglyMeasurable
                (fun y ↦ (g n kl.1 y : ℂ) * partialDerivComplex kl.2 w y) μA :=
              ((Complex.continuous_ofReal.comp (hg_testA n kl.1).2.1.continuous).mul
                (contDiff_partialDerivComplex kl.2 hw_cd).continuous).aestronglyMeasurable
            calc _ ≤ eLpNorm ((M₁ : ℝ) • partialDerivComplex kl.2 w) p' μA :=
                  eLpNorm_mono_eNorm hm2 fun y ↦ by
                    rw [← ofReal_norm, ← ofReal_norm, Pi.smul_apply, norm_mul, norm_smul,
                      Complex.norm_real, Real.norm_of_nonneg hM₁0]
                    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                      (hg_bd n kl.1 y) (norm_nonneg _))
              _ ≤ eLpNorm ((M₁ : ℝ) • partialDerivComplex kl.2 w) p' μB :=
                  eLpNorm_mono_measure _ hμA_le
              _ = ENNReal.ofReal M₁ * eLpNorm (partialDerivComplex kl.2 w) p' μB := by
                  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM₁0]
          calc _ ≤ eLpNorm (fun y ↦ (partialDerivReal kl.2 (g n kl.1) y : ℂ) * w y) p' μA +
                eLpNorm (fun y ↦ (g n kl.1 y : ℂ) * partialDerivComplex kl.2 w y) p' μA :=
                eLpNorm_add_le hp'1
            _ ≤ ENNReal.ofReal ((2 * c + 1) * M₂) * (ENNReal.ofReal C_adj * eLpNorm Ψ p' μA) +
                ENNReal.ofReal M₁ * (ENNReal.ofReal C_adj * eLpNorm Ψ p' μA) :=
                add_le_add (h1.trans (by gcongr; exact hAdj.1))
                  (h2.trans (by gcongr; exact hAdj.2 kl.2))
            _ = ENNReal.ofReal (((2 * c + 1) * M₂ + M₁) * C_adj) * eLpNorm Ψ p' μA := by
                rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by positivity) hM₁0,
                  ← ENNReal.ofReal_mul (by positivity)]
        calc eLpNorm (classicalGradVec3C (Φ n)) p' μA
            ≤ ∑ kl : Fin 3 × Fin 3, eLpNorm (fun y ↦ classicalGradVec3C (Φ n) y kl) p' μA :=
              eLpNorm_piLp_le_sum hp'1 hmeas
          _ ≤ ∑ _kl : Fin 3 × Fin 3,
                ENNReal.ofReal (((2 * c + 1) * M₂ + M₁) * C_adj) * eLpNorm Ψ p' μA :=
              Finset.sum_le_sum fun kl _ ↦ hkl kl
          _ = ENNReal.ofReal (9 * ((2 * c + 1) * M₂ + M₁) * C_adj) * eLpNorm Ψ p' μA := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                nsmul_eq_mul, ← mul_assoc, mul_assoc (9 : ℝ),
                ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_ofNat]
              norm_num
      have hsum_eLp : eLpNorm (Φ n) p' μΩR + eLpNorm (classicalGradVec3C (Φ n)) p' μΩR ≤
          ENNReal.ofReal C₀ * eLpNorm Ψ p' μA := by
        calc _ ≤ ENNReal.ofReal (3 * M₁ * C_adj) * eLpNorm Ψ p' μA +
              ENNReal.ofReal (9 * ((2 * c + 1) * M₂ + M₁) * C_adj) * eLpNorm Ψ p' μA :=
              add_le_add hΦ_eLp hdΦ_eLp
          _ = ENNReal.ofReal ((3 * M₁ + 9 * ((2 * c + 1) * M₂ + M₁)) * C_adj) *
                eLpNorm Ψ p' μA := by
              rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 2; ring
          _ ≤ ENNReal.ofReal C₀ * eLpNorm Ψ p' μA := by gcongr; dsimp only [C₀]; linarith
      have hmΦ := memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) p' (U := ΩR)
      have hfinΨ : eLpNorm Ψ p' μA ≠ ⊤ :=
        ((hΨ_cd.continuous.memLp_of_hasCompactSupport hΨ_cs).restrict A).eLpNorm_lt_top.ne
      rw [sobolevW1qNormOn_def, ← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
        ← ENNReal.toReal_add hmΦ.1.eLpNorm_lt_top.ne hmΦ.2.1.eLpNorm_lt_top.ne]
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinΨ) hsum_eLp
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀_pos.le] using h
    have hstep_n : ∀ n : ℕ, ‖∫ y in A, (ρ n y : ℂ) * (h_v y * w y)‖ ≤
        C₀ * negSobolevNormOn q ΩR v * lpNorm Ψ p' μA := fun n ↦ by
      have heq_int : ∫ y in A, (ρ n y : ℂ) * (h_v y * w y) =
          ∫ x in ΩR, ∑ k : Fin 3, v x k * Φ n x k := by
        have hind : A.indicator (fun y ↦ (ρ n y : ℂ) * (h_v y * w y)) =
            ΩR.indicator (fun x ↦ ∑ k : Fin 3, v x k * Φ n x k) := by
          ext y
          have hpt : (ρ n y : ℂ) * (h_v y * w y) = ∑ k : Fin 3, v y k * Φ n y k := by
            dsimp only [h_v, Φ, g]
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
          by_cases hyA : y ∈ A
          · rw [indicator_of_mem hyA, indicator_of_mem (hA_ΩR hyA), hpt]
          · rw [indicator_of_notMem hyA]
            by_cases hyR : y ∈ ΩR
            · rw [indicator_of_mem hyR, ← hpt, hh_v_zero_compl y hyA]; simp
            · rw [indicator_of_notMem hyR]
        rw [← integral_indicator hA_meas, ← integral_indicator hΩR_meas, hind]
      rw [heq_int]
      have hbd_delta : ∀ δ : ℝ, 0 < δ → ‖∫ x in ΩR, ∑ k : Fin 3, v x k * Φ n x k‖ ≤
          (C₀ * lpNorm Ψ p' μA + δ) * negSobolevNormOn q ΩR v := fun δ hδ ↦ by
        let t : ℝ := C₀ * lpNorm Ψ p' μA + δ
        have ht_pos : 0 < t := add_pos_of_nonneg_of_pos (mul_nonneg hC₀_pos.le lpNorm_nonneg) hδ
        let Φ' : Euclid3 → Vec3C := fun y ↦ (t⁻¹ : ℂ) • Φ n y
        have hΦ'_test : IsSmoothCompactVec3TestOn ΩR Φ' := fun k ↦ by
          have hre : (fun y ↦ (Φ' y k).re) = fun y ↦ t⁻¹ * (Φ n y k).re := by ext y; simp [Φ']
          have him : (fun y ↦ (Φ' y k).im) = fun y ↦ t⁻¹ * (Φ n y k).im := by ext y; simp [Φ']
          refine ⟨?_, ?_⟩
          · rw [hre]
            exact ⟨((hΦ_test n k).1.1).mul_left, contDiff_const.mul (hΦ_test n k).1.2.1,
              (tsupport_mul_subset_right (f := fun _ ↦ t⁻¹)).trans (hΦ_test n k).1.2.2⟩
          · rw [him]
            exact ⟨((hΦ_test n k).2.1).mul_left, contDiff_const.mul (hΦ_test n k).2.2.1,
              (tsupport_mul_subset_right (f := fun _ ↦ t⁻¹)).trans (hΦ_test n k).2.2.2⟩
        have hΦ'_grad : classicalGradVec3C Φ' = (t⁻¹ : ℂ) • classicalGradVec3C (Φ n) := by
          have hcd_n : ContDiff ℝ ∞ (Φ n) :=
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℂ)).symm.contDiff.comp
              (contDiff_pi.mpr fun k ↦ by
                have heq : (fun y ↦ Φ n y k) = fun y ↦
                    ((Φ n y k).re : ℂ) + Complex.I * ((Φ n y k).im : ℂ) := by
                  ext y; apply Complex.ext <;> simp
                rw [heq]
                exact (Complex.ofRealCLM.contDiff.comp (hΦ_test n k).1.2.1).add
                  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hΦ_test n k).2.2.1)))
          have heq : Φ' = (t⁻¹ : ℂ) • Φ n + (0 : ℂ) • fun _ : Euclid3 ↦ (0 : Vec3C) := by
            ext y k; simp [Φ']
          rw [heq, classicalGradVec3C_linear (t⁻¹ : ℂ) 0 hcd_n contDiff_const]
          simp
        have hΦ'_w1 : sobolevW1qNormOn q' ΩR Φ' (classicalGradVec3C Φ') ≤ 1 := by
          rw [sobolevW1qNormOn_def, hΦ'_grad, ← toReal_eLpNorm, ← toReal_eLpNorm]
          have hsm1 : eLpNorm Φ' p' μΩR = ENNReal.ofReal t⁻¹ * eLpNorm (Φ n) p' μΩR := by
            change eLpNorm ((t⁻¹ : ℂ) • Φ n) p' μΩR = _
            rw [eLpNorm_const_smul, ← ofReal_norm, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg ht_pos.le]
          have hsm2 : eLpNorm ((t⁻¹ : ℂ) • classicalGradVec3C (Φ n)) p' μΩR =
              ENNReal.ofReal t⁻¹ * eLpNorm (classicalGradVec3C (Φ n)) p' μΩR := by
            rw [eLpNorm_const_smul, ← ofReal_norm, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg ht_pos.le]
          rw [hsm1, hsm2, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (inv_nonneg.mpr ht_pos.le), ← mul_add,
            toReal_eLpNorm, toReal_eLpNorm, ← sobolevW1qNormOn_def]
          calc t⁻¹ * sobolevW1qNormOn q' ΩR (Φ n) (classicalGradVec3C (Φ n))
              ≤ t⁻¹ * (C₀ * lpNorm Ψ p' μA) :=
                mul_le_mul_of_nonneg_left (hΦ_w1 n) (inv_nonneg.mpr ht_pos.le)
            _ ≤ t⁻¹ * t :=
                mul_le_mul_of_nonneg_left (by dsimp only [t]; linarith) (inv_nonneg.mpr ht_pos.le)
            _ = 1 := inv_mul_cancel₀ ht_pos.ne'
        have hsup : ‖∫ x in ΩR, ∑ k : Fin 3, v x k * Φ' x k‖ ≤ negSobolevNormOn q ΩR v := by
          rw [negSobolevNormOn_def]
          exact le_csSup (bddAbove_negSobolevSet_of_memLp hq hv) ⟨Φ', hΦ'_test, hΦ'_w1, rfl⟩
        have hpull : ∫ x in ΩR, ∑ k : Fin 3, v x k * Φ' x k =
            (t⁻¹ : ℂ) * ∫ x in ΩR, ∑ k : Fin 3, v x k * Φ n x k := by
          rw [← integral_const_mul]
          congr 1; ext x; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [Φ']; simp [smul_eq_mul]; ring
        rw [hpull, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at hsup
        calc ‖∫ x in ΩR, ∑ k : Fin 3, v x k * Φ n x k‖
            = t * (t⁻¹ * ‖∫ x in ΩR, ∑ k : Fin 3, v x k * Φ n x k‖) := by
              rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
          _ ≤ t * negSobolevNormOn q ΩR v := mul_le_mul_of_nonneg_left hsup ht_pos.le
      have hlim_d : Tendsto (fun δ : ℝ ↦ (C₀ * lpNorm Ψ p' μA + δ) * negSobolevNormOn q ΩR v)
          (𝓝[>] 0) (𝓝 (C₀ * negSobolevNormOn q ΩR v * lpNorm Ψ p' μA)) := by
        have h1 : Tendsto (fun δ : ℝ ↦ C₀ * lpNorm Ψ p' μA + δ) (𝓝[>] (0 : ℝ))
            (𝓝 (C₀ * lpNorm Ψ p' μA + 0)) :=
          tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        have h2 := h1.mul_const (negSobolevNormOn q ΩR v)
        rwa [add_zero, mul_right_comm] at h2
      exact ge_of_tendsto hlim_d (eventually_nhdsWithin_of_forall fun δ hδ ↦ hbd_delta δ hδ)
    -- Pass to the limit `n → ∞` by dominated convergence on `A`.
    have hw_memA : MemLp w p' μA := by
      have hA_cl : A ⊆ closedBall (0 : Euclid3) R₂ :=
        (sphericalShell_subset_ball 3 R₁ R₂).trans ball_subset_closedBall
      have : IsFiniteMeasure (volume.restrict (closedBall (0 : Euclid3) R₂)) :=
        ⟨by simp [measure_closedBall_lt_top]⟩
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euclid3) R₂).exists_bound_of_continuousOn
        hw_cd.continuous.continuousOn
      exact (MemLp.of_bound hw_cd.continuous.aestronglyMeasurable M
        (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet hM)).mono_measure
        (Measure.restrict_mono hA_cl le_rfl)
    have hdom : Integrable (fun y : Euclid3 ↦ ‖h_v y * w y‖) μA :=
      (hh_v_mem.integrable_mul hw_memA).norm
    have htend_int : Tendsto (fun n ↦ ∫ y in A, (ρ n y : ℂ) * (h_v y * w y))
        atTop (𝓝 (∫ y in A, h_v y * w y)) := by
      refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖h_v y * w y‖)
        (fun n ↦ ((Complex.continuous_ofReal.comp (hρ_cd n).continuous).aestronglyMeasurable).mul
          (hh_v_mem.aestronglyMeasurable.mul hw_cd.continuous.aestronglyMeasurable))
        hdom (fun n ↦ ae_of_all _ fun y ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_Icc n y).1]
          exact (mul_le_mul_of_nonneg_right (hρ_Icc n y).2 (norm_nonneg _)).trans
            (by rw [one_mul])) ?_
      filter_upwards [ae_restrict_mem hA_meas] with y hy
      have h1 : Tendsto (fun n ↦ (ρ n y : ℂ)) atTop (𝓝 (1 : ℂ)) := by
        simpa [Function.comp_def] using
          (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp (hρ_tend y hy)
      simpa using h1.mul_const (h_v y * w y)
    rw [hpair h_v Ψ hh_v_mean hh_v_mem hΨ_cd]
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp htend_int)
      (Eventually.of_forall hstep_n)
  -- Conclude via open-set $L^q$ duality on `A`.
  have hB_eLp : eLpNorm (B h_v) p μA ≤
      ENNReal.ofReal (C₀ * negSobolevNormOn q ΩR v) := by
    refine eLpNorm_restrict_open_le_of_forall_contDiff_tsupport_subset hA_open hconj
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hp'1 (hB_mem h_v hh_v_mean hh_v_mem)
      fun g hg_cd hg_cs hg_supp ↦ ?_
    let Ψ : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ (starRingEnd ℂ) (g x j)
    have hΨ_cd : ContDiff ℝ ∞ Ψ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℂ)).symm.contDiff.comp
        (contDiff_pi.mpr fun j ↦ Complex.conjCLE.contDiff.comp
          ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).contDiff.comp hg_cd))
    have hsupp_eq : Function.support Ψ = Function.support g := by
      ext x; simp only [Function.mem_support, ne_eq, not_iff_not]
      constructor
      · intro h0; ext j
        have hj := congrArg (fun u : Vec3C ↦ u j) h0
        simpa [Ψ] using hj
      · intro h0; ext j; simp [Ψ, h0]
    have hΨ_cs : HasCompactSupport Ψ := by
      simpa only [HasCompactSupport, tsupport, hsupp_eq] using hg_cs
    have hΨ_supp : tsupport Ψ ⊆ A := by
      simpa only [tsupport, hsupp_eq] using hg_supp
    have hnorm_eq : ∀ x, ‖Ψ x‖ₑ = ‖g x‖ₑ := fun x ↦ by
      rw [← ofReal_norm, ← ofReal_norm]
      congr 1
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Ψ]
    have heLp_eq : eLpNorm Ψ p' μA = eLpNorm g p' μA :=
      eLpNorm_congr_eNorm_ae hΨ_cd.continuous.aestronglyMeasurable
        hg_cd.continuous.aestronglyMeasurable (ae_of_all _ hnorm_eq)
    have hconj_int : ‖∫ x in A, ⟪B h_v x, g x⟫_ℂ‖ₑ =
        ‖∫ x in A, ∑ j : Fin 3, B h_v x j * Ψ x j‖ₑ := by
      rw [← RCLike.eNorm_conj (K := ℂ), ← integral_conj]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [PiLp.inner_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    have hfinΨ : eLpNorm Ψ p' μA ≠ ⊤ :=
      ((hΨ_cd.continuous.memLp_of_hasCompactSupport hΨ_cs).restrict A).eLpNorm_lt_top.ne
    have hneg_nonneg : 0 ≤ C₀ * negSobolevNormOn q ΩR v :=
      mul_nonneg hC₀_pos.le (negSobolevNormOn_nonneg q ΩR v)
    rw [hconj_int, ← ofReal_norm, ← heLp_eq, ← ENNReal.ofReal_toReal hfinΨ,
      ← ENNReal.ofReal_mul hneg_nonneg]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [toReal_eLpNorm] using hpair_bd Ψ hΨ_cd hΨ_cs hΨ_supp)
  rw [← toReal_eLpNorm]
  have hneg_nonneg : 0 ≤ C₀ * negSobolevNormOn q ΩR v :=
    mul_nonneg hC₀_pos.le (negSobolevNormOn_nonneg q ΩR v)
  simpa only [ENNReal.toReal_ofReal hneg_nonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_eLp

/-! ### Complete Proof of `bogovskii_annular_divergence_lift` -/

/-- Complete proof under standard Lean axioms of the Bogovskii annular divergence-lifting theorem
on open spherical
shells $A = \{x \in \mathbb{R}^3 : R_1 < \|x\| < R_2\}$ ($0 < R_1 < R_2$, $1 < q < \infty$). -/
theorem bogovskii_annular_divergence_lift_proof {R₁ R₂ q : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hq : 1 < q) :
    let A := sphericalShell 3 R₁ R₂
    ∃ (C₁ C₂ : ℝ) (B : (Euclid3 → ℂ) → Euclid3 → Vec3C),
      0 < C₁ ∧ 0 < C₂ ∧
      (∀ (c₁ c₂ : ℂ) (h₁ h₂ : Euclid3 → ℂ),
        IsZeroMeanOn A h₁ → IsZeroMeanOn A h₂ →
        MemLp h₁ (ENNReal.ofReal q) (volume.restrict A) →
        MemLp h₂ (ENNReal.ofReal q) (volume.restrict A) →
        B (c₁ • h₁ + c₂ • h₂) = c₁ • B h₁ + c₂ • B h₂) ∧
      (∀ h : Euclid3 → ℂ, IsZeroMeanOn A h →
        MemLp h (ENNReal.ofReal q) (volume.restrict A) →
        (∀ x ∉ A, B h x = 0) ∧
        ∃ DBh : Euclid3 → Mat3C,
          HasZeroDirichletTraceOn A q (B h) DBh ∧
          (∀ᵐ x ∂(volume.restrict A), divOfGrad (DBh x) = h x) ∧
          MemLp (B h) (ENNReal.ofReal q) (volume.restrict A) ∧
          MemLp DBh (ENNReal.ofReal q) (volume.restrict A) ∧
          lpNorm (B h) (ENNReal.ofReal q) (volume.restrict A) +
            lpNorm DBh (ENNReal.ofReal q) (volume.restrict A) ≤
            C₁ * lpNorm h (ENNReal.ofReal q) (volume.restrict A) ∧
          (∀ Dh : Euclid3 → Vec3C,
            HasWeakGradScalarOn A h Dh →
            (∀ x ∉ A, h x = 0 ∧ Dh x = 0) →
            HasWeakGradScalarOn univ h Dh →
            MemLp Dh (ENNReal.ofReal q) (volume.restrict A) →
            ∃ D2Bh : Euclid3 → Hess3C,
              HasWeakSpatialHessVec A (B h) DBh D2Bh ∧
              MemLp D2Bh (ENNReal.ofReal q) (volume.restrict A) ∧
              lpNorm D2Bh (ENNReal.ofReal q) (volume.restrict A) ≤
                C₂ * (lpNorm h (ENNReal.ofReal q) (volume.restrict A) +
                  lpNorm Dh (ENNReal.ofReal q) (volume.restrict A)))) ∧
      (∀ h : Euclid3 → ℂ,
        IsSmoothCompactSupportedOn A (fun x ↦ (h x).re) →
        IsSmoothCompactSupportedOn A (fun x ↦ (h x).im) →
        IsZeroMeanOn A h →
        IsSmoothCompactVec3TestOn A (B h)) ∧
      (∀ (Ω : Set Euclid3) (R : ℝ) (χ : Euclid3 → ℝ),
        IsOpen Ω → Ωᶜ ⊆ closedBall 0 R₁ → R₂ ≤ R →
        IsSmoothCompactSupportedOn (ball 0 R₂) χ →
        (∀ x ∈ closedBall 0 R₁, χ x = 1) →
        ∃ C₀ : ℝ, 0 < C₀ ∧
          ∀ v : Euclid3 → Vec3C,
            MemLp v (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)) →
            (∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn (ball 0 R) φ →
              ∫ x in truncatedDomain Ω R,
                ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ) = 0) →
            let h_v : Euclid3 → ℂ := fun x ↦
              ∑ k : Fin 3, (partialDerivReal k χ x : ℂ) * v x k
            IsZeroMeanOn A h_v ∧
            lpNorm (B h_v) (ENNReal.ofReal q) (volume.restrict A) ≤
              C₀ * negSobolevNormOn q (truncatedDomain Ω R) v) := by
  obtain ⟨d⟩ := exists_annularStarCover hR₁ hR₁₂
  obtain ⟨C₁, B, hC₁, hlin, hlift, hsmooth, hpair⟩ := d.exists_bogovskiiAnnExt hR₁ hR₁₂ hq
  obtain ⟨C₂₀, hC₂₀, hW2⟩ := d.exists_eLpNorm_bogovskiiAnnCl_W2_le hq (by linarith : 0 < R₂ + 1)
  have hB_mem : ∀ h : Euclid3 → ℂ, IsZeroMeanOn (sphericalShell 3 R₁ R₂) h →
      MemLp h (ENNReal.ofReal q) (volume.restrict (sphericalShell 3 R₁ R₂)) →
      MemLp (B h) (ENNReal.ofReal q) (volume.restrict (sphericalShell 3 R₁ R₂)) := fun h hm hl ↦ by
    obtain ⟨_, _, _, _, hmem, _, _, _⟩ := hlift h hm hl
    exact hmem
  refine ⟨C₁, 3 * C₂₀, B, hC₁, by positivity, hlin, ?_, ?_, ?_⟩
  · intro h hmean hh
    obtain ⟨hsupp, DBh, htr, hdiv, hBu, hDB, hbd, happrox⟩ := hlift h hmean hh
    exact ⟨hsupp, DBh, htr, hdiv, hBu, hDB, hbd,
      fun Dh _ hzero hDh_univ hDh_lp ↦
        bogovskiiAnnExt_W2_regularity d hq hC₂₀ hW2 hh hzero hDh_univ hDh_lp hBu hDB happrox⟩
  · intro h hre him hmean
    exact (hsmooth h hre him hmean).2
  · intro Ω R χ hΩ hcompl hR₂R hχ hχ1
    exact bogovskiiAnnExt_negSobolev_bound d hR₁ hR₁₂ hq B hB_mem hpair Ω R χ hΩ hcompl hR₂R
      hχ hχ1

end TauCeti.PDE
