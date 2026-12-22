/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Embedding
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Sobolev Embedding, Transport, and Multilinear Hölder Tools

Supporting machinery for supercritical Sobolev algebra, module multiplication, and Moser
superposition on bounded Lipschitz domains:

1. Linear-isometry transport `TauCeti.PDE.wkpCompLIE` between `Wkp` spaces across
   finite-dimensional real inner product spaces.
2. Unified supercritical/critical/subcritical $W^{s,2}(\Omega) \hookrightarrow L^q(\Omega)$ and
   Morrey $W^{m,2}(\Omega) \hookrightarrow L^\infty(\Omega)$ estimates on bounded Lipschitz
   domains $\Omega \subseteq \mathbb{R} \times E$, lifted to classical multilinear derivatives.
3. Multilinear Hölder inequality and exponent allocation for Leibniz products and Faà di Bruno
   ordered partitions in the supercritical range $n < 2m$.
-/

noncomputable section

namespace TauCeti.PDE

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Linear Isometry Transport of `Wkp` -/

section LinearIsometryTransport

variable {E E' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

public lemma measurePreserving_restrict_of_lie (e : E ≃ₗᵢ[ℝ] E')
    {U : Opens E} {V : Opens E'} (hUV : (U : Set E) = e ⁻¹' (V : Set E')) :
    MeasurePreserving e (volume.restrict (U : Set E)) (volume.restrict (V : Set E')) := by
  have h := e.measurePreserving.restrict_preimage V.isOpen.measurableSet
  rwa [← hUV] at h

private def iteratedGradientLIE (e : E ≃ₗᵢ[ℝ] E') :
    (j : ℕ) → IteratedGradient E' j ≃ₗᵢ[ℝ] IteratedGradient E j
  | 0 => e.symm
  | j + 1 =>
    let L := iteratedGradientLIE e j
    { toFun := fun A ↦ L.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)
      invFun := fun B ↦ L.symm.toContinuousLinearMap.comp (B.comp e.symm.toContinuousLinearMap)
      left_inv := fun A ↦ by
        ext y
        simp
      right_inv := fun B ↦ by
        ext x
        simp
      map_add' := fun A B ↦ by
        ext x
        simp
      map_smul' := fun c A ↦ by
        ext x
        simp
      norm_map' := fun A ↦ by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
          change ‖L (A (e x))‖ ≤ ‖A‖ * ‖x‖
          rw [L.norm_map]
          simpa only [e.norm_map] using A.le_opNorm (e x)
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
          have h1 := (L.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)).le_opNorm
            (e.symm y)
          change ‖L (A (e (e.symm y)))‖ ≤ _ * ‖e.symm y‖ at h1
          change ‖A y‖ ≤
            ‖L.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)‖ * ‖y‖
          simpa only [L.norm_map, e.apply_symm_apply, e.symm.norm_map] using h1 }

private lemma exists_wkpComp_succ {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) :
    ∀ (k : ℕ) (u : Wkp volume V p (k + 1)),
      ∃ w : Wkp volume U p (k + 1),
        (Wkp.value (k + 1) w : E → ℝ) =ᵐ[volume.restrict (U : Set E)]
          (fun x ↦ Wkp.value (k + 1) u (e x)) ∧
        (Wkp.iteratedGradient k w : E → IteratedGradient E k) =ᵐ[volume.restrict (U : Set E)]
          (fun x ↦ iteratedGradientLIE e k (Wkp.iteratedGradient k u (e x))) ∧
        ‖w‖ ≤ ‖u‖ := by
  intro k
  induction k with
  | zero =>
    intro u
    let g := e.toAffineIsometryEquiv
    let w : Wkp volume U p 1 := W1p.compAffineIsometryEquivL g hUV u
    refine ⟨w, ?_, ?_, W1p.norm_compAffineIsometryEquivL_le g hUV u⟩
    · change (Wkp.value 1 w : E → ℝ) =ᵐ[volume.restrict (U : Set E)]
        fun x ↦ Wkp.value 1 u (e x)
      rw [Wkp.value_one, Wkp.value_one]
      filter_upwards [W1p.value_compAffineIsometryEquivL_ae g hUV u] with x hx
      simpa only [w, g, LinearIsometryEquiv.coe_toAffineIsometryEquiv] using hx
    · rw [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero]
      filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae g hUV u] with x hx
      simpa only [w, g, iteratedGradientLIE, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv] using hx
  | succ k ih =>
    intro u
    obtain ⟨v, hv, hDv, hnorm⟩ := ih (Wkp.lowerOrder (k + 1) u)
    have hmp : MeasurePreserving e (volume.restrict (U : Set E)) (volume.restrict (V : Set E')) :=
      measurePreserving_restrict_of_lie e hUV
    let L := iteratedGradientLIE e (k + 1)
    let D : Lp (IteratedGradient E (k + 1)) p (volume.restrict (U : Set E)) :=
      L.toContinuousLinearMap.compLp
        (Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient (k + 1) u))
    have hD : (D : E → IteratedGradient E (k + 1)) =ᵐ[volume.restrict (U : Set E)]
        fun x ↦ L (Wkp.iteratedGradient (k + 1) u (e x)) := by
      filter_upwards [L.toContinuousLinearMap.coeFn_compLp
        (Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient (k + 1) u)),
        Lp.coeFn_compMeasurePreserving (Wkp.iteratedGradient (k + 1) u) hmp] with x hx1 hx2
      rw [show (D : E → IteratedGradient E (k + 1)) x =
        L.toContinuousLinearMap
          ((Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient (k + 1) u)) x)
        from hx1, hx2]
      rfl
    have hDn : ‖D‖ ≤ ‖Wkp.iteratedGradient (k + 1) u‖ := by
      have hLop : ‖L.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
      calc ‖D‖ ≤ ‖L.toContinuousLinearMap‖ *
              ‖Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient (k + 1) u)‖ :=
            L.toContinuousLinearMap.norm_compLp_le _
        _ ≤ 1 * ‖Wkp.iteratedGradient (k + 1) u‖ := by
            rw [Lp.norm_compMeasurePreserving]
            exact mul_le_mul_of_nonneg_right hLop (norm_nonneg _)
        _ = ‖Wkp.iteratedGradient (k + 1) u‖ := one_mul _
    have hweak0 : HasWeakFDerivOn volume U
        (fun x ↦ Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) u) (e x))
        (fun x ↦ (Wkp.iteratedGradient (k + 1) u (e x)).comp e.toContinuousLinearMap) :=
      (Wkp.hasWeakFDerivOn_iteratedGradient k u).comp_continuousLinearEquiv
        e.toContinuousLinearEquiv e.measurePreserving (hUV ▸ Set.mapsTo_preimage e (V : Set E'))
    have hweak1 : HasWeakFDerivOn volume U
        (fun x ↦ iteratedGradientLIE e k (Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) u) (e x)))
        (fun x ↦ L (Wkp.iteratedGradient (k + 1) u (e x))) :=
      hweak0.clm_comp (iteratedGradientLIE e k).toContinuousLinearMap
    have hweak : HasWeakFDerivOn volume U (Wkp.iteratedGradient k v) D :=
      (hweak1.congr_ae hDv.symm).congr_ae_deriv hD.symm
    let w := Wkp.mk k v D hweak
    refine ⟨w, ?_, ?_, ?_⟩
    · rw [show Wkp.value (k + 1 + 1) w = Wkp.value (k + 1) v from Wkp.value_mk k v D hweak]
      filter_upwards [hv] with x hx
      rwa [← Wkp.value_succ] at hx
    · simpa only [w, Wkp.iteratedGradient_mk] using hD
    · have ht := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k u
      have hn := (sq_le_sq₀ (norm_nonneg v) (norm_nonneg _)).2 hnorm
      have hd := (sq_le_sq₀ (norm_nonneg D) (norm_nonneg _)).2 hDn
      have heq := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k w
      simp only [w, Wkp.lowerOrder_mk, Wkp.iteratedGradient_mk] at heq
      nlinarith [norm_nonneg w, norm_nonneg u]

private def wkpCompFun {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) :
    (k : ℕ) → Wkp volume V p k → Wkp volume U p k
  | 0, u => Lp.compMeasurePreserving e (measurePreserving_restrict_of_lie e hUV) u
  | k + 1, u => (exists_wkpComp_succ e hUV k u).choose

private lemma value_wkpCompFun_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) (k : ℕ) (u : Wkp volume V p k) :
    (Wkp.value k (wkpCompFun e hUV k u) : E → ℝ) =ᵐ[volume.restrict (U : Set E)]
      fun x ↦ Wkp.value k u (e x) := by
  cases k with
  | zero =>
    rw [wkpCompFun, Wkp.value_zero, Wkp.value_zero]
    exact Lp.coeFn_compMeasurePreserving u (measurePreserving_restrict_of_lie e hUV)
  | succ k =>
    exact (exists_wkpComp_succ e hUV k u).choose_spec.1

private lemma norm_wkpCompFun_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) (k : ℕ) (u : Wkp volume V p k) :
    ‖wkpCompFun e hUV k u‖ ≤ ‖u‖ := by
  cases k with
  | zero =>
    simp only [wkpCompFun, Lp.norm_compMeasurePreserving, le_rfl]
  | succ k =>
    exact (exists_wkpComp_succ e hUV k u).choose_spec.2.2

/-- Linear isometry equivalence on `Wkp` spaces induced by a linear isometry equivalence of the
underlying finite-dimensional real inner product spaces. -/
public def wkpCompLIE {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) (k : ℕ) :
    Wkp volume V p k ≃ₗᵢ[ℝ] Wkp volume U p k :=
  have hVU : (V : Set E') = e.symm ⁻¹' (U : Set E) := by
    ext y
    simp [hUV]
  have hmpUV := measurePreserving_restrict_of_lie e hUV
  have hmpVU := measurePreserving_restrict_of_lie e.symm hVU
  have hleft : ∀ u : Wkp volume V p k, wkpCompFun e.symm hVU k (wkpCompFun e hUV k u) = u := by
    intro u
    apply Wkp.ext k
    apply Lp.ext
    filter_upwards [value_wkpCompFun_ae e.symm hVU k (wkpCompFun e hUV k u),
      hmpVU.quasiMeasurePreserving.ae_eq_comp (value_wkpCompFun_ae e hUV k u)] with y h1 h2
    simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using h1.trans h2
  have hright : ∀ v : Wkp volume U p k, wkpCompFun e hUV k (wkpCompFun e.symm hVU k v) = v := by
    intro v
    apply Wkp.ext k
    apply Lp.ext
    filter_upwards [value_wkpCompFun_ae e hUV k (wkpCompFun e.symm hVU k v),
      hmpUV.quasiMeasurePreserving.ae_eq_comp (value_wkpCompFun_ae e.symm hVU k v)] with x h1 h2
    simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using h1.trans h2
  { toFun := wkpCompFun e hUV k
    invFun := wkpCompFun e.symm hVU k
    left_inv := hleft
    right_inv := hright
    map_add' := fun u v ↦ by
      apply Wkp.ext k
      apply Lp.ext
      rw [Wkp.value_add]
      filter_upwards [value_wkpCompFun_ae e hUV k (u + v),
        value_wkpCompFun_ae e hUV k u, value_wkpCompFun_ae e hUV k v,
        Lp.coeFn_add (Wkp.value k (wkpCompFun e hUV k u)) (Wkp.value k (wkpCompFun e hUV k v)),
        hmpUV.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_add (Wkp.value k u) (Wkp.value k v))] with x h1 h2 h3 h4 h5
      rw [h1, Wkp.value_add, h4, Pi.add_apply, h2, h3]
      exact h5
    map_smul' := fun c u ↦ by
      apply Wkp.ext k
      apply Lp.ext
      simp only [RingHom.id_apply]
      rw [Wkp.value_smul]
      filter_upwards [value_wkpCompFun_ae e hUV k (c • u),
        value_wkpCompFun_ae e hUV k u,
        Lp.coeFn_smul c (Wkp.value k (wkpCompFun e hUV k u)),
        hmpUV.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_smul c (Wkp.value k u))] with x h1 h2 h3 h4
      rw [h1, Wkp.value_smul, h3, Pi.smul_apply, h2]
      exact h4
    norm_map' := fun u ↦ le_antisymm (norm_wkpCompFun_le e hUV k u) (by
      have h := norm_wkpCompFun_le e.symm hVU k (wkpCompFun e hUV k u)
      rwa [hleft u] at h) }

public lemma value_wkpCompLIE_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) (k : ℕ) (u : Wkp volume V p k) :
    (Wkp.value k (wkpCompLIE e hUV k u) : E → ℝ) =ᵐ[volume.restrict (U : Set E)]
      fun x ↦ Wkp.value k u (e x) :=
  value_wkpCompFun_ae e hUV k u

public lemma value_wkpCompLIE_symm_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) (k : ℕ) (u : Wkp volume U p k) :
    (Wkp.value k ((wkpCompLIE e hUV k).symm u) : E' → ℝ) =ᵐ[volume.restrict (V : Set E')]
      fun y ↦ Wkp.value k u (e.symm y) := by
  have hVU : (V : Set E') = e.symm ⁻¹' (U : Set E) := by ext y; simp [hUV]
  exact value_wkpCompFun_ae e.symm hVU k u

end LinearIsometryTransport

/-! ### Section 2: Unified Sobolev & Morrey Embeddings on Bounded Lipschitz Domains -/

section SobolevEmbeddings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Admissibility condition for the $W^{s,2}(\Omega) \hookrightarrow L^q(\Omega)$ embedding on a
bounded Lipschitz domain of dimension $n$: either supercritical ($n < 2s$, allowing $q = \infty$)
or $q < \infty$ with $1/2 \le 1/q + s/n$ (covering both critical $2s = n$ and subcritical
$2s < n$). -/
public def SobolevExpAdmissible (n s : ℕ) (q : ℝ≥0∞) : Prop :=
  n < 2 * s ∨ (q ≠ ⊤ ∧ (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ + (s : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹)

private lemma exists_morrey_holder_wkp2 {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {s : ℕ} (hs : finrank ℝ (WithLp 2 (ℝ × E)) < 2 * s) :
    ∃ (α : ℝ≥0) (T : Wkp volume Ω 2 s →L[ℝ]
      HolderSpace α (closure (Ω : Set (WithLp 2 (ℝ × E)))) ℝ),
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        T u ⟨x, subset_closure hx⟩ = Wkp.value s u x := by
  set n := finrank ℝ (WithLp 2 (ℝ × E))
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let q₀ : ℝ≥0 := ((2 * (j + 1) : ℕ) : ℝ≥0)
  have hq : (n : ℝ≥0) < q₀ := by
    change (n : ℝ≥0) < ((2 * (j + 1) : ℕ) : ℝ≥0)
    exact_mod_cast hs
  have hq0 : q₀ ≠ 0 := by
    simp only [q₀, ne_eq, Nat.cast_eq_zero]
    omega
  have hq₂ : (q₀ : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine ENNReal.inv_le_inv.mpr ?_
    change ((2 : ℕ) : ℝ≥0∞) ≤ ((2 * (j + 1) : ℕ) : ℝ≥0∞)
    exact_mod_cast (by omega : 2 ≤ 2 * (j + 1))
  have hq₁ : (2 : ℝ≥0∞)⁻¹ ≤ (q₀ : ℝ≥0∞)⁻¹ + (j : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
    have heq : (q₀ : ℝ≥0∞)⁻¹ + (j : ℝ≥0∞) * (q₀ : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      have h20 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
      change (q₀ : ℝ≥0∞)⁻¹ + ((j : ℝ≥0) : ℝ≥0∞) * (q₀ : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
      rw [← ENNReal.coe_inv hq0, ← ENNReal.coe_inv h20, ← ENNReal.coe_mul, ← ENNReal.coe_add]
      congr 1
      have hq₀' : (q₀ : ℝ≥0) = 2 * ((j : ℝ≥0) + 1) := by
        simp [q₀]
      rw [hq₀']
      field_simp
      ring
    rw [← heq]
    gcongr
    exact_mod_cast hq.le
  obtain ⟨T, hT⟩ := Wkp.exists_morreyEmbeddingL_of_isLipschitzDomain
    (mu := volume) (p := 2) j hq hq₁ hq₂ hΩ.isLipschitzDomain hb
  exact ⟨1 - (n : ℝ≥0) / q₀, T, hT⟩

public lemma exists_morrey_bounds {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {s : ℕ} (hs : finrank ℝ (WithLp 2 (ℝ × E)) < 2 * s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ u : Wkp volume Ω 2 s,
        ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))),
          ‖Wkp.value s u x‖ ≤ C₀ * ‖u‖) ∧
      (∀ (u : Wkp volume Ω 2 s) (f : WithLp 2 (ℝ × E) → ℝ),
        Continuous f →
        (Wkp.value s u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f →
        ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), |f x| ≤ C₀ * ‖u‖) := by
  obtain ⟨α, T, hT⟩ := exists_morrey_holder_wkp2 hΩ hb hs
  refine ⟨max 1 ‖T‖, by positivity, ?_, ?_⟩
  · intro u
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ae_restrict_of_ae (hT u)]
      with x hxΩ hTx
    rw [← hTx hxΩ]
    calc ‖T u ⟨x, subset_closure hxΩ⟩‖ ≤ ‖T u‖ := (T u).norm_apply_le _
      _ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
      _ ≤ max 1 ‖T‖ * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)
  · intro u f hf huf x hxΩ
    have hfae : ∀ᵐ y ∂volume, ∀ hy : y ∈ (Ω : Set (WithLp 2 (ℝ × E))),
        T u ⟨y, subset_closure hy⟩ = f y := by
      filter_upwards [hT u, (ae_restrict_iff' Ω.isOpen.measurableSet).1 huf] with y h1 h2 hy
      exact (h1 hy).trans (h2 hy)
    have heq : (T u : closure (Ω : Set (WithLp 2 (ℝ × E))) → ℝ) =
        fun y ↦ f y.val :=
      IsOpen.ext_closure_of_ae_eq Ω.isOpen (T u).continuous (hf.comp continuous_subtypeVal) hfae
    have hfx : f x = T u ⟨x, subset_closure hxΩ⟩ := (congrFun heq ⟨x, subset_closure hxΩ⟩).symm
    rw [hfx, ← Real.norm_eq_abs]
    calc ‖T u ⟨x, subset_closure hxΩ⟩‖ ≤ ‖T u‖ := (T u).norm_apply_le _
      _ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
      _ ≤ max 1 ‖T‖ * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)

public lemma exists_eLpNorm_value_le_of_admissible {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {s : ℕ} {q : ℝ≥0∞} (hadm : SobolevExpAdmissible (finrank ℝ (WithLp 2 (ℝ × E))) s q) :
    ∃ C : ℝ≥0, ∀ u : Wkp volume Ω 2 s,
      eLpNorm (Wkp.value s u) q (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ≤ C * ‖u‖ₑ := by
  set X := WithLp 2 (ℝ × E)
  set n := finrank ℝ X
  have hn_pos : 0 < n := by
    have : Nontrivial X :=
      ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (1, 0), fun h ↦ by
        have := congrArg (fun z : X ↦ z.fst) h
        simp at this⟩⟩
    exact Module.finrank_pos
  have hsuper : finrank ℝ (WithLp 2 (ℝ × E)) < 2 * s →
      ∃ C : ℝ≥0, ∀ u : Wkp volume Ω 2 s,
        eLpNorm (Wkp.value s u) q (volume.restrict (Ω : Set X)) ≤ C * ‖u‖ₑ := by
    intro hsup
    obtain ⟨C₀, hC₀, hae, -⟩ := exists_morrey_bounds hΩ hb hsup
    have hμfin : volume.restrict (Ω : Set X) Set.univ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact hb.measure_lt_top.ne
    have hpow_fin : (volume.restrict (Ω : Set X) Set.univ) ^ q.toReal⁻¹ ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hμfin).ne
    let K : ℝ≥0∞ := (volume.restrict (Ω : Set X) Set.univ) ^ q.toReal⁻¹ * ENNReal.ofReal C₀
    have hKfin : K ≠ ⊤ := ENNReal.mul_ne_top hpow_fin ENNReal.ofReal_ne_top
    refine ⟨K.toNNReal, fun u ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hKfin]
    calc eLpNorm (Wkp.value s u) q (volume.restrict (Ω : Set X))
        ≤ (volume.restrict (Ω : Set X) Set.univ) ^ q.toReal⁻¹ *
            ENNReal.ofReal (C₀ * ‖u‖) :=
          eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) (hae u)
      _ = K * ‖u‖ₑ := by
          rw [ENNReal.ofReal_mul hC₀.le, ← mul_assoc, ofReal_norm]
  rcases hadm with hsup | ⟨hqtop, hcrit⟩
  · exact hsuper hsup
  · -- Case 2 & 3: `q ≠ ⊤` and `2⁻¹ ≤ q⁻¹ + s * n⁻¹`.
    by_cases hlt : 2 * s < n
    · -- Subcritical: `2 * s < n`.
      have hsub_pos : 0 < n - 2 * s := Nat.sub_pos_of_lt hlt
      let qstar : ℝ≥0∞ := ((2 * n : ℕ) : ℝ≥0∞) / ((n - 2 * s : ℕ) : ℝ≥0∞)
      have hqstar_top : qstar ≠ ⊤ :=
        ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr hsub_pos.ne')
      have hexp : qstar⁻¹ + (s : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        have h2n0 : ((2 * n : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
        have hsub0 : ((n - 2 * s : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast hsub_pos.ne'
        have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn_pos.ne'
        have h20 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
        have hqstar_coe : qstar = ((((2 * n : ℕ) : ℝ≥0) / ((n - 2 * s : ℕ) : ℝ≥0) : ℝ≥0) :
            ℝ≥0∞) := by
          rw [ENNReal.coe_div hsub0]
          simp only [qstar, ENNReal.coe_natCast]
        rw [hqstar_coe]
        change ((((2 * n : ℕ) : ℝ≥0) / ((n - 2 * s : ℕ) : ℝ≥0) : ℝ≥0) : ℝ≥0∞)⁻¹ +
          ((s : ℝ≥0) : ℝ≥0∞) * ((n : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
        rw [← ENNReal.coe_inv (div_ne_zero h2n0 hsub0), ← ENNReal.coe_inv hn0,
          ← ENNReal.coe_inv h20, ← ENNReal.coe_mul, ← ENNReal.coe_add]
        congr 1
        rw [inv_div]
        have hcast : ((n - 2 * s : ℕ) : ℝ≥0) + 2 * (s : ℝ≥0) = (n : ℝ≥0) := by
          exact_mod_cast Nat.sub_add_cancel hlt.le
        field_simp
        have h2n_cast : ((2 * n : ℕ) : ℝ≥0) = 2 * (n : ℝ≥0) := by push_cast; ring
        rw [h2n_cast]
        calc (((n - 2 * s : ℕ) : ℝ≥0) * (n : ℝ≥0) + 2 * (n : ℝ≥0) * (s : ℝ≥0)) * 2
            = (((n - 2 * s : ℕ) : ℝ≥0) + 2 * (s : ℝ≥0)) * (n : ℝ≥0) * 2 := by ring
          _ = (n : ℝ≥0) * (n : ℝ≥0) * 2 := by rw [hcast]
          _ = 2 * (n : ℝ≥0) * (n : ℝ≥0) := by ring
      have hq_le : q ≤ qstar := by
        rw [← ENNReal.inv_le_inv]
        have hsn_top : (s : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn_pos.ne'))
        rw [← ENNReal.add_le_add_iff_right hsn_top, hexp]
        exact hcrit
      exact Wkp.exists_eLpNorm_value_le_of_isLipschitzDomain s hqstar_top hexp hΩ.isLipschitzDomain
        hb hq_le
    · by_cases heq : 2 * s = n
      · -- Critical: `2 * s = n` and `q ≠ ⊤`.
        obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        let _ : Fact (1 ≤ (n : ℝ≥0∞)) := ⟨by exact_mod_cast hn_pos⟩
        have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
        have hq₁ : (2 : ℝ≥0∞)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ + (j : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
          have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn_pos.ne'
          have h20 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
          change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ ((n : ℝ≥0) : ℝ≥0∞)⁻¹ +
            ((j : ℝ≥0) : ℝ≥0∞) * ((n : ℝ≥0) : ℝ≥0∞)⁻¹
          rw [← ENNReal.coe_inv h20, ← ENNReal.coe_inv hn0, ← ENNReal.coe_mul, ← ENNReal.coe_add]
          refine le_of_eq (congrArg _ ?_)
          have hn_cast : (n : ℝ≥0) = 2 * ((j : ℝ≥0) + 1) := by
            exact_mod_cast heq.symm
          rw [hn_cast]
          field_simp
          ring
        have hq₂ : (n : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
          refine ENNReal.inv_le_inv.mpr ?_
          change ((2 : ℕ) : ℝ≥0∞) ≤ (n : ℝ≥0∞)
          exact_mod_cast (by omega : 2 ≤ n)
        obtain ⟨T₁, hT₁⟩ := Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain
          (mu := volume) (p := 2) (q := (n : ℝ≥0∞)) j hn_top hq₁ hq₂ hΩ.isLipschitzDomain hb
        have hsubgain : (n : ℝ≥0∞)⁻¹ < q⁻¹ + (n : ℝ≥0∞)⁻¹ := by
          have hqinv_pos : (0 : ℝ≥0∞) < q⁻¹ := ENNReal.inv_pos.mpr hqtop
          have hninv_top : (n : ℝ≥0∞)⁻¹ ≠ ⊤ :=
            ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn_pos.ne')
          simpa only [zero_add] using ENNReal.add_lt_add_right hninv_top hqinv_pos
        obtain ⟨C₁, hC₁⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
          (p := (n : ℝ≥0∞)) (s := q) hqtop hsubgain hΩ hb
        refine ⟨((C₁ : ℝ≥0∞) * ‖T₁‖ₑ).toNNReal, fun u ↦ ?_⟩
        rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top)]
        calc eLpNorm (Wkp.value (j + 1) u) q (volume.restrict (Ω : Set X))
            = eLpNorm (W1p.value (T₁ u)) q (volume.restrict (Ω : Set X)) :=
              eLpNorm_congr_ae (hT₁ u).symm
          _ ≤ C₁ * ‖T₁ u‖ₑ := hC₁ (T₁ u)
          _ ≤ C₁ * (‖T₁‖ₑ * ‖u‖ₑ) := by gcongr; exact T₁.le_opENorm u
          _ = (C₁ : ℝ≥0∞) * ‖T₁‖ₑ * ‖u‖ₑ := (mul_assoc _ _ _).symm
      · -- Remaining subcase `n < 2 * s`.
        exact hsuper (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))

/-- Evaluation of a continuous multilinear map at a fixed tuple of vectors, as a continuous
linear map. -/
private def evalMultilinearCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : ℕ} (w : Fin j → X) : (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M w
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ a : Fin j, ‖w a‖)
    fun M ↦ by simpa [mul_comm] using M.le_opNorm w

private lemma norm_evalMultilinearCLM_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : ℕ} (w : Fin j → X) :
    ‖evalMultilinearCLM w‖ ≤ ∏ a : Fin j, ‖w a‖ :=
  LinearMap.mkContinuous_norm_le _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _

private lemma norm_continuousMultilinearMap_le_sum_basis
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {j : ℕ} (b : OrthonormalBasis (Fin (finrank ℝ X)) ℝ X)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) ℝ) :
    ‖M‖ ≤ ∑ v : Fin j → Fin (finrank ℝ X), ‖M (b ∘ v)‖ := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun w ↦ ?_
  have hw : w = fun a ↦ ∑ i : Fin (finrank ℝ X), ⟪b i, w a⟫_ℝ • b i := by
    funext a
    exact (b.sum_repr' (w a)).symm
  conv_lhs => rw [hw]
  rw [M.map_sum_finset]
  calc ‖∑ v ∈ Fintype.piFinset (fun _ : Fin j ↦ (Finset.univ : Finset (Fin (finrank ℝ X)))),
          M (fun a ↦ ⟪b (v a), w a⟫_ℝ • b (v a))‖
      ≤ ∑ v : Fin j → Fin (finrank ℝ X), ‖M (fun a ↦ ⟪b (v a), w a⟫_ℝ • b (v a))‖ := by
        simpa using norm_sum_le
          (Fintype.piFinset fun _ : Fin j ↦ (Finset.univ : Finset (Fin (finrank ℝ X))))
          (fun v ↦ M (fun a ↦ ⟪b (v a), w a⟫_ℝ • b (v a)))
    _ ≤ ∑ v : Fin j → Fin (finrank ℝ X), ‖M (b ∘ v)‖ * ∏ a : Fin j, ‖w a‖ := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [M.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a _ ↦ ?_
        have hcs := abs_real_inner_le_norm (b (v a)) (w a)
        simpa only [b.orthonormal.1 (v a), one_mul] using hcs
    _ = (∑ v : Fin j → Fin (finrank ℝ X), ‖M (b ∘ v)‖) * ∏ a : Fin j, ‖w a‖ :=
        (Finset.sum_mul _ _ _).symm

public lemma exists_eLpNorm_iteratedFDeriv_le_of_admissible
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {k j : ℕ} (hjk : j ≤ k) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hadm : SobolevExpAdmissible (finrank ℝ (WithLp 2 (ℝ × E))) (k - j) q) :
    ∃ C : ℝ≥0, ∀ (u : Wkp volume Ω 2 k) (f : WithLp 2 (ℝ × E) → ℝ),
      ContDiff ℝ (k : ℕ) f →
      (Wkp.value k u : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f →
      eLpNorm (iteratedFDeriv ℝ j f) q (volume.restrict (Ω : Set _)) ≤ C * ‖u‖ₑ := by
  set X := WithLp 2 (ℝ × E)
  set n := finrank ℝ X
  set s := k - j
  obtain ⟨C_s, hC_s⟩ := exists_eLpNorm_value_le_of_admissible hΩ hb hadm
  let b := stdOrthonormalBasis ℝ X
  refine ⟨(n ^ j : ℕ) * C_s * (s + 1 : ℕ), fun u f hf huf ↦ ?_⟩
  have hmeas_Df : AEStronglyMeasurable (iteratedFDeriv ℝ j f) (volume.restrict (Ω : Set X)) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hjk)).aestronglyMeasurable
  have hcoord : ∀ v : Fin j → Fin n,
      eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ j f x (b ∘ v)‖) q (volume.restrict (Ω : Set X)) ≤
        C_s * (s + 1 : ℕ) * ‖u‖ₑ := by
    intro v
    let Lv := evalMultilinearCLM (b ∘ v)
    have hLv : ‖Lv‖ ≤ 1 := by
      refine (norm_evalMultilinearCLM_le (b ∘ v)).trans_eq ?_
      simp [b.orthonormal.1]
    let g : X → ℝ := Lv ∘ iteratedFDeriv ℝ j f
    have hDf_cd : ContDiff ℝ (s : ℕ) (iteratedFDeriv ℝ j f) := by
      have hk_eq : ((s : ℕ) : WithTop ℕ∞) + (j : ℕ) ≤ (k : ℕ) := by
        exact_mod_cast (by omega : s + j ≤ k)
      exact (hf.of_le hk_eq).iteratedFDeriv_right (m := (s : ℕ)) le_rfl
    have hg_cd : ContDiff ℝ (s : ℕ) g := Lv.contDiff.comp hDf_cd
    obtain ⟨u_v, hu_v⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := Ω) (p := 2) s isOpen_univ hg_cd.contDiffOn hb.isCompact_closure
      subset_closure (subset_univ _)
    have huv_norm : ‖u_v‖ ≤ (s + 1 : ℝ) * ‖u‖ := by
      have h1 := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn s u_v hg_cd.contDiffOn hu_v
      refine h1.trans ?_
      have hterm : ∀ i ∈ Finset.range (s + 1),
          lpNorm (iteratedFDeriv ℝ i g) 2 (volume.restrict (Ω : Set X)) ≤ ‖u‖ := by
        intro i hi
        have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hij : i + j ≤ k := by omega
        have hpt : ∀ x : X, ‖iteratedFDeriv ℝ i g x‖ ≤ ‖iteratedFDeriv ℝ (i + j) f x‖ := by
          intro x
          have hLcomp := Lv.norm_iteratedFDeriv_comp_left (x := x)
            (hDf_cd.contDiffAt) (n := i) (by exact_mod_cast his)
          rw [norm_iteratedFDeriv_iteratedFDeriv] at hLcomp
          exact hLcomp.trans (by simpa using mul_le_mul_of_nonneg_right hLv (norm_nonneg _))
        have hle_e : eLpNorm (iteratedFDeriv ℝ i g) 2 (volume.restrict (Ω : Set X)) ≤
            eLpNorm (iteratedFDeriv ℝ (i + j) f) 2 (volume.restrict (Ω : Set X)) :=
          eLpNorm_mono_ae
            ((hg_cd.continuous_iteratedFDeriv (by exact_mod_cast his)).aestronglyMeasurable)
            (.of_forall hpt)
        have hfin : eLpNorm (iteratedFDeriv ℝ (i + j) f) 2 (volume.restrict (Ω : Set X)) ≠ ⊤ :=
          (Wkp.memLp_iteratedFDeriv_of_contDiffOn k u hf.contDiffOn huf (i + j) hij).eLpNorm_ne_top
        have hlp_le : lpNorm (iteratedFDeriv ℝ i g) 2 (volume.restrict (Ω : Set X)) ≤
            lpNorm (iteratedFDeriv ℝ (i + j) f) 2 (volume.restrict (Ω : Set X)) := by
          simp only [lpNorm]
          exact ENNReal.toReal_mono hfin hle_e
        exact hlp_le.trans
          (Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k u hf.contDiffOn huf (i + j) hij)
      calc ∑ i ∈ Finset.range (s + 1),
              lpNorm (iteratedFDeriv ℝ i g) 2 (volume.restrict (Ω : Set X))
          ≤ ∑ _i ∈ Finset.range (s + 1), ‖u‖ := Finset.sum_le_sum hterm
        _ = (s + 1 : ℝ) * ‖u‖ := by simp [Nat.cast_add]
    have huv_enorm : ‖u_v‖ₑ ≤ ((s + 1 : ℕ) : ℝ≥0∞) * ‖u‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa [Nat.cast_add] using huv_norm)
    calc eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ j f x (b ∘ v)‖) q (volume.restrict (Ω : Set X))
        = eLpNorm g q (volume.restrict (Ω : Set X)) :=
          eLpNorm_norm g hg_cd.continuous.aestronglyMeasurable
      _ = eLpNorm (Wkp.value s u_v) q (volume.restrict (Ω : Set X)) :=
          eLpNorm_congr_ae hu_v.symm
      _ ≤ C_s * ‖u_v‖ₑ := hC_s u_v
      _ ≤ C_s * (((s + 1 : ℕ) : ℝ≥0∞) * ‖u‖ₑ) := by gcongr
      _ = C_s * (s + 1 : ℕ) * ‖u‖ₑ := (mul_assoc _ _ _).symm
  calc eLpNorm (iteratedFDeriv ℝ j f) q (volume.restrict (Ω : Set X))
      ≤ eLpNorm (fun x ↦ ∑ v : Fin j → Fin n, ‖iteratedFDeriv ℝ j f x (b ∘ v)‖) q
          (volume.restrict (Ω : Set X)) :=
        eLpNorm_mono_real hmeas_Df fun x ↦
          norm_continuousMultilinearMap_le_sum_basis b (iteratedFDeriv ℝ j f x)
    _ ≤ ∑ v : Fin j → Fin n,
          eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ j f x (b ∘ v)‖) q (volume.restrict (Ω : Set X)) := by
        have heq : (fun x ↦ ∑ v : Fin j → Fin n, ‖iteratedFDeriv ℝ j f x (b ∘ v)‖) =
            ∑ v : Fin j → Fin n, fun x ↦ ‖iteratedFDeriv ℝ j f x (b ∘ v)‖ := by
          funext x; simp
        rw [heq]
        exact eLpNorm_sum_le hq1
    _ ≤ ∑ _v : Fin j → Fin n, ((C_s : ℝ≥0∞) * (s + 1 : ℕ) * ‖u‖ₑ) :=
        Finset.sum_le_sum fun v _ ↦ hcoord v
    _ = (((n ^ j : ℕ) * C_s * (s + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) * ‖u‖ₑ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
        ring

private lemma norm_iteratedFDeriv_pi_le_sum {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N k j : ℕ}
    {f : X → Fin N → ℝ} (hf : ContDiff ℝ (k : ℕ) f) (hjk : j ≤ k) (x : X) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ ∑ a : Fin N, ‖iteratedFDeriv ℝ j (fun y ↦ f y a) x‖ := by
  refine (iteratedFDeriv ℝ j f x).opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun w ↦ ?_
  rw [Finset.sum_mul]
  have hpi : ‖iteratedFDeriv ℝ j f x w‖ ≤
      ∑ a : Fin N, ‖iteratedFDeriv ℝ j f x w a‖ := by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    intro a
    exact Finset.single_le_sum (f := fun b ↦ ‖iteratedFDeriv ℝ j f x w b‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
  refine hpi.trans (Finset.sum_le_sum fun a _ ↦ ?_)
  have hproj : iteratedFDeriv ℝ j (fun y ↦ f y a) x =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) a).compContinuousMultilinearMap
        (iteratedFDeriv ℝ j f x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) a).iteratedFDeriv_comp_left
      hf.contDiffAt (by exact_mod_cast hjk)
  have happ : iteratedFDeriv ℝ j f x w a = iteratedFDeriv ℝ j (fun y ↦ f y a) x w := by
    rw [hproj]
    rfl
  rw [happ]
  exact (iteratedFDeriv ℝ j (fun y ↦ f y a) x).le_opNorm w

public lemma exists_eLpNorm_iteratedFDeriv_vec_le_of_admissible
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (N : ℕ) {m j : ℕ} (hjm : j ≤ m) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hadm : SobolevExpAdmissible (finrank ℝ (WithLp 2 (ℝ × E))) (m - j) q) :
    ∃ C : ℝ≥0, ∀ (u : PiLp 2 (fun _ : Fin N ↦ Wkp volume Ω 2 m))
      (f : WithLp 2 (ℝ × E) → Fin N → ℝ),
      ContDiff ℝ (m : ℕ) f →
      (∀ a : Fin N, (Wkp.value m (u a) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ f x a) →
      eLpNorm (iteratedFDeriv ℝ j f) q (volume.restrict (Ω : Set _)) ≤ C * ‖u‖ₑ := by
  set X := WithLp 2 (ℝ × E)
  obtain ⟨C_sc, hC_sc⟩ := exists_eLpNorm_iteratedFDeriv_le_of_admissible hΩ hb hjm hq1 hadm
  refine ⟨(N : ℝ≥0) * C_sc, fun u f hf huf ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ j f) (volume.restrict (Ω : Set X)) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hjm)).aestronglyMeasurable
  calc eLpNorm (iteratedFDeriv ℝ j f) q (volume.restrict (Ω : Set X))
      ≤ eLpNorm (fun x ↦ ∑ a : Fin N, ‖iteratedFDeriv ℝ j (fun y ↦ f y a) x‖) q
          (volume.restrict (Ω : Set X)) :=
        eLpNorm_mono_real hmeas (norm_iteratedFDeriv_pi_le_sum hf hjm)
    _ ≤ ∑ a : Fin N, eLpNorm (fun x ↦ ‖iteratedFDeriv ℝ j (fun y ↦ f y a) x‖) q
          (volume.restrict (Ω : Set X)) := by
        have heq : (fun x ↦ ∑ a : Fin N, ‖iteratedFDeriv ℝ j (fun y ↦ f y a) x‖) =
            ∑ a : Fin N, fun x ↦ ‖iteratedFDeriv ℝ j (fun y ↦ f y a) x‖ := by
          funext x; simp
        rw [heq]
        exact eLpNorm_sum_le hq1
    _ ≤ ∑ _a : Fin N, (C_sc : ℝ≥0∞) * ‖u‖ₑ := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hfa_cd : ContDiff ℝ (m : ℕ) (fun y ↦ f y a) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) a).contDiff.comp hf
        rw [eLpNorm_norm _
          (hfa_cd.continuous_iteratedFDeriv (by exact_mod_cast hjm)).aestronglyMeasurable]
        refine (hC_sc (u a) (fun y ↦ f y a) hfa_cd (huf a)).trans ?_
        gcongr
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u a)
    _ = (((N : ℝ≥0) * C_sc : ℝ≥0) : ℝ≥0∞) * ‖u‖ₑ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end SobolevEmbeddings

/-! ### Section 3: Multilinear Hölder Inequality and Exponent Arithmetic -/

section HolderArithmetic

public lemma eLpNorm_finsetProd_le {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) (q : ι → ℝ≥0∞) {r : ℝ≥0∞}
    (hr : 0 < r) (hsum : ∑ a ∈ s, (q a)⁻¹ = r⁻¹)
    (hf : ∀ a ∈ s, AEStronglyMeasurable (f a) μ) :
    eLpNorm (fun x ↦ ∏ a ∈ s, f a x) r μ ≤ ∏ a ∈ s, eLpNorm (f a) (q a) μ := by
  classical
  induction s using Finset.induction generalizing r with
  | empty =>
    simp only [Finset.sum_empty] at hsum
    have hrtop : r = ⊤ := ENNReal.inv_eq_zero.mp hsum.symm
    subst hrtop
    simp only [Finset.prod_empty]
    simpa using eLpNorm_le_of_ae_bound (p := ⊤) (C := (1 : ℝ))
      aestronglyMeasurable_const (.of_forall fun _ ↦ by simp)
  | insert a t hat ih =>
    rw [Finset.sum_insert hat] at hsum
    let r' : ℝ≥0∞ := (∑ b ∈ t, (q b)⁻¹)⁻¹
    have hr'_inv : r'⁻¹ = ∑ b ∈ t, (q b)⁻¹ := inv_inv _
    have hr'_pos : 0 < r' := by
      have hr_inv_top : r⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hr.ne'
      have hle : r'⁻¹ ≤ r⁻¹ := by
        rw [hr'_inv, ← hsum]
        exact le_add_self
      exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_top.mp (ne_top_of_le_ne_top hr_inv_top hle))
    let _ : ENNReal.HolderTriple (q a) r' r := ⟨by rw [hr'_inv]; exact hsum⟩
    have hfa : AEStronglyMeasurable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : AEStronglyMeasurable (fun x ↦ ∏ b ∈ t, f b x) μ :=
      Finset.aestronglyMeasurable_fun_prod t fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hstep := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := q a) (q := r') (r := r)
      (fun u v : ℝ ↦ u * v) 1 continuous_mul hfa hft
      (.of_forall fun x ↦ by simp)
    simp only [Finset.prod_insert hat, ENNReal.coe_one, one_mul] at hstep ⊢
    refine hstep.trans ?_
    gcongr
    exact ih hr'_pos hr'_inv.symm fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)

public lemma exists_holder_exponents_two {n m k i j : ℕ}
    (hn : 0 < n) (hnm : n < 2 * m) (hkm : k ≤ m) (hik : i ≤ k) (hji : j ≤ i) :
    ∃ q₁ q₂ : ℝ≥0∞, 2 ≤ q₁ ∧ 2 ≤ q₂ ∧ ENNReal.HolderTriple q₁ q₂ 2 ∧
      SobolevExpAdmissible n (m - j) q₁ ∧ SobolevExpAdmissible n (k - (i - j)) q₂ := by
  set s₁ := m - j
  set s₂ := k - (i - j)
  by_cases h1 : n < 2 * s₁
  · refine ⟨⊤, 2, le_top, le_rfl, ⟨by simp⟩, Or.inl h1, Or.inr ⟨by simp, le_self_add⟩⟩
  · by_cases h2 : n < 2 * s₂
    · refine ⟨2, ⊤, le_rfl, le_top, ⟨by simp⟩, Or.inr ⟨by simp, le_self_add⟩, Or.inl h2⟩
    · have hs12 : n < 2 * (s₁ + s₂) := by omega
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      set a₁ : ℝ := 1 / 2 - (s₁ : ℝ) / n
      set a₂ : ℝ := 1 / 2 - (s₂ : ℝ) / n
      have ha₁ : 0 ≤ a₁ := by
        have : (2 * s₁ : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * s₁ ≤ n)
        dsimp [a₁]
        rw [sub_nonneg, div_le_iff₀ hnR]
        linarith
      have ha₂ : 0 ≤ a₂ := by
        have : (2 * s₂ : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * s₂ ≤ n)
        dsimp [a₂]
        rw [sub_nonneg, div_le_iff₀ hnR]
        linarith
      have hsum_lt : a₁ + a₂ < 1 / 2 := by
        have hltR : (n : ℝ) < 2 * ((s₁ : ℝ) + (s₂ : ℝ)) := by exact_mod_cast hs12
        have hdiv : (1 : ℝ) / 2 < ((s₁ : ℝ) + (s₂ : ℝ)) / n := by
          rw [div_lt_div_iff₀ two_pos hnR]
          linarith
        dsimp [a₁, a₂]
        have : (s₁ : ℝ) / n + (s₂ : ℝ) / n = ((s₁ : ℝ) + (s₂ : ℝ)) / n := (add_div _ _ _).symm
        linarith
      set δ : ℝ := (1 / 2 - (a₁ + a₂)) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      set b₁ : ℝ := a₁ + δ
      set b₂ : ℝ := a₂ + δ
      have hb₁ : 0 < b₁ := by dsimp [b₁]; linarith
      have hb₂ : 0 < b₂ := by dsimp [b₂]; linarith
      have hb_sum : b₁ + b₂ = 1 / 2 := by dsimp [b₁, b₂, δ]; ring
      have hb₁_le : b₁ ≤ 1 / 2 := by linarith
      have hb₂_le : b₂ ≤ 1 / 2 := by linarith
      let q₁ : ℝ≥0∞ := ENNReal.ofReal b₁⁻¹
      let q₂ : ℝ≥0∞ := ENNReal.ofReal b₂⁻¹
      have hq₁_inv : q₁⁻¹ = ENNReal.ofReal b₁ := by
        rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hb₁), inv_inv]
      have hq₂_inv : q₂⁻¹ = ENNReal.ofReal b₂ := by
        rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hb₂), inv_inv]
      have h2inv : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      refine ⟨q₁, q₂, ?_, ?_, ⟨?_⟩, Or.inr ⟨ENNReal.ofReal_ne_top, ?_⟩,
        Or.inr ⟨ENNReal.ofReal_ne_top, ?_⟩⟩
      · rw [← ENNReal.ofReal_ofNat (n := 2)]
        exact ENNReal.ofReal_le_ofReal
          (by rw [le_inv_comm₀ two_pos hb₁]; simpa [one_div] using hb₁_le)
      · rw [← ENNReal.ofReal_ofNat (n := 2)]
        exact ENNReal.ofReal_le_ofReal
          (by rw [le_inv_comm₀ two_pos hb₂]; simpa [one_div] using hb₂_le)
      · rw [hq₁_inv, hq₂_inv, ← ENNReal.ofReal_add hb₁.le hb₂.le, hb_sum, h2inv]
      · rw [hq₁_inv, ← h2inv]
        have hsn : (s₁ : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((s₁ : ℝ) / n) := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_inv_of_pos hnR, ENNReal.ofReal_natCast]
        rw [hsn, ← ENNReal.ofReal_add hb₁.le (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by dsimp [b₁, a₁]; linarith)
      · rw [hq₂_inv, ← h2inv]
        have hsn : (s₂ : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((s₂ : ℝ) / n) := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_inv_of_pos hnR, ENNReal.ofReal_natCast]
        rw [hsn, ← ENNReal.ofReal_add hb₂.le (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by dsimp [b₂, a₂]; linarith)

private lemma orderedFinpartition_sum_partSize {i : ℕ} (c : OrderedFinpartition i) :
    ∑ a : Fin c.length, c.partSize a = i := by
  have h := c.sum_sigma_eq_sum (fun _ : Fin i ↦ (1 : ℕ))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using h

public lemma exists_holder_exponents_partition {n m i : ℕ}
    (hn : 0 < n) (hnm : n < 2 * m) (hi1 : 1 ≤ i) (him : i ≤ m) (c : OrderedFinpartition i) :
    ∃ q : Fin c.length → ℝ≥0∞,
      (∀ a, 2 ≤ q a) ∧
      (∑ a : Fin c.length, (q a)⁻¹ = (2 : ℝ≥0∞)⁻¹) ∧
      (∀ a, SobolevExpAdmissible n (m - c.partSize a) (q a)) := by
  classical
  have hlen : 0 < c.length := c.length_pos (by omega)
  let A : Finset (Fin c.length) := Finset.univ.filter fun a ↦ 2 * (m - c.partSize a) ≤ n
  by_cases hA1 : A.card ≤ 1
  · let a₀ : Fin c.length :=
      if hne : A.Nonempty then hne.choose else ⟨0, hlen⟩
    have ha₀_only : ∀ a : Fin c.length, a ≠ a₀ → a ∉ A := by
      intro a hne haA
      have hneA : A.Nonempty := ⟨a, haA⟩
      have ha₀A : a₀ ∈ A := by
        simp only [a₀, hneA, ↓reduceDIte]
        exact hneA.choose_spec
      have hcard : ({a, a₀} : Finset (Fin c.length)).card ≤ A.card :=
        Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨haA, Finset.singleton_subset_iff.mpr ha₀A⟩)
      rw [Finset.card_pair hne] at hcard
      omega
    refine ⟨fun a ↦ if a = a₀ then 2 else ⊤, ?_, ?_, ?_⟩
    · intro a
      dsimp only
      split_ifs <;> simp
    · simp only [apply_ite Inv.inv, ENNReal.inv_top, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    · intro a
      by_cases ha : a = a₀
      · subst ha
        simp only [↓reduceIte]
        exact Or.inr ⟨by simp, le_self_add⟩
      · simp only [ha, ↓reduceIte]
        have hnotA := ha₀_only a ha
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotA
        exact Or.inl hnotA
  · have hA2 : 2 ≤ A.card := by omega
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let α : Fin c.length → ℝ := fun a ↦ 1 / 2 - ((m - c.partSize a : ℕ) : ℝ) / n
    have hα_nonneg : ∀ a ∈ A, 0 ≤ α a := by
      intro a ha
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have : (2 * (m - c.partSize a : ℕ) : ℝ) ≤ n := by exact_mod_cast ha
      dsimp [α]
      rw [sub_nonneg, div_le_iff₀ hnR]
      linarith
    have hsum_part : ∑ a ∈ A, c.partSize a ≤ m := by
      calc ∑ a ∈ A, c.partSize a ≤ ∑ a : Fin c.length, c.partSize a :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = i := orderedFinpartition_sum_partSize c
        _ ≤ m := him
    have hsum_sub : ((A.card : ℝ) - 1) * (m : ℝ) ≤
        ∑ a ∈ A, ((m - c.partSize a : ℕ) : ℝ) := by
      have hcast : ∑ a ∈ A, ((m - c.partSize a : ℕ) : ℝ) =
          (A.card : ℝ) * (m : ℝ) - ∑ a ∈ A, (c.partSize a : ℝ) := by
        have hterm : ∀ a ∈ A, ((m - c.partSize a : ℕ) : ℝ) = (m : ℝ) - (c.partSize a : ℝ) := by
          intro a _
          exact Nat.cast_sub ((c.partSize_le a).trans him)
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hpartR : ∑ a ∈ A, (c.partSize a : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsum_part
      linarith
    have hsum_α_lt : ∑ a ∈ A, α a < 1 / 2 := by
      have hα_eq : ∑ a ∈ A, α a =
          (A.card : ℝ) * (1 / 2) - (∑ a ∈ A, ((m - c.partSize a : ℕ) : ℝ)) / n := by
        simp only [α, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
      have hcard_pos : (0 : ℝ) < (A.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA2
        linarith
      have hm_div : (1 : ℝ) / 2 < (m : ℝ) / n := by
        rw [div_lt_div_iff₀ two_pos hnR]
        have : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
        linarith
      have hdiv_ge : ((A.card : ℝ) - 1) * ((m : ℝ) / n) ≤
          (∑ a ∈ A, ((m - c.partSize a : ℕ) : ℝ)) / n := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hsum_sub hnR.le
      nlinarith
    have hAcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
    set δ : ℝ := (1 / 2 - ∑ a ∈ A, α a) / (A.card : ℝ)
    have hδ : 0 < δ := by dsimp [δ]; exact div_pos (by linarith) hAcard_pos
    let b : Fin c.length → ℝ := fun a ↦ α a + δ
    have hb_pos : ∀ a ∈ A, 0 < b a := fun a ha ↦ by linarith [hα_nonneg a ha]
    have hb_sum : ∑ a ∈ A, b a = 1 / 2 := by
      simp only [b, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, δ,
        mul_div_cancel₀ _ hAcard_pos.ne']
      ring
    have hb_le : ∀ a ∈ A, b a ≤ 1 / 2 := by
      intro a ha
      rw [← hb_sum]
      exact Finset.single_le_sum (fun x hx ↦ (hb_pos x hx).le) ha
    let q : Fin c.length → ℝ≥0∞ := fun a ↦ if a ∈ A then ENNReal.ofReal (b a)⁻¹ else ⊤
    have h2inv : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    refine ⟨q, ?_, ?_, ?_⟩
    · intro a
      by_cases ha : a ∈ A
      · simp only [q, ha, ↓reduceIte]
        rw [← ENNReal.ofReal_ofNat (n := 2)]
        exact ENNReal.ofReal_le_ofReal
          (by rw [le_inv_comm₀ two_pos (hb_pos a ha)]; simpa [one_div] using hb_le a ha)
      · simp [q, ha]
    · have hqinv : ∀ a : Fin c.length, (q a)⁻¹ = if a ∈ A then ENNReal.ofReal (b a) else 0 := by
        intro a
        by_cases ha : a ∈ A
        · simp only [q, ha, ↓reduceIte]
          rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr (hb_pos a ha)), inv_inv]
        · simp [q, ha]
      simp_rw [hqinv, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const_zero, add_zero]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a ha ↦ (hb_pos a ha).le), hb_sum, h2inv]
    · intro a
      by_cases ha : a ∈ A
      · refine Or.inr ⟨by simp [q, ha], ?_⟩
        simp only [q, ha, ↓reduceIte]
        rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr (hb_pos a ha)), inv_inv, ← h2inv]
        have hsn : ((m - c.partSize a : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ =
            ENNReal.ofReal (((m - c.partSize a : ℕ) : ℝ) / n) := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_inv_of_pos hnR, ENNReal.ofReal_natCast]
        rw [hsn, ← ENNReal.ofReal_add (hb_pos a ha).le (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by dsimp [b, α]; linarith)
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha
        exact Or.inl ha

end HolderArithmetic

/-! ### Section 4: Per-Slot Faà di Bruno Telescoping and $C^{m+1}$ Ball Bounds -/

section CalculusBounds

/-- Per-slot telescoping norm bound for differences of
`OrderedFinpartition.compAlongOrderedFinpartition`. Unlike Mathlib's
`norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le`, this keeps each factor at
its own partition slot `a : Fin c.length` and derivative order `c.partSize a`. -/
public lemma norm_compAlongOrderedFinpartition_sub_le_per_slot
    {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {i : ℕ} (c : OrderedFinpartition i)
    (f₁ f₂ : F [×c.length]→L[ℝ] G)
    (g₁ g₂ : ∀ a : Fin c.length, X [×c.partSize a]→L[ℝ] F) :
    ‖c.compAlongOrderedFinpartition f₁ g₁ - c.compAlongOrderedFinpartition f₂ g₂‖ ≤
      ‖f₁ - f₂‖ * ∏ a : Fin c.length, ‖g₂ a‖ +
      ∑ b : Fin c.length, ‖f₁‖ * ∏ a : Fin c.length,
        if a = b then ‖g₁ a - g₂ a‖ else ‖g₁ a‖ + ‖g₂ a‖ := by
  have htri : ‖c.compAlongOrderedFinpartition f₁ g₁ - c.compAlongOrderedFinpartition f₂ g₂‖ ≤
      ‖c.compAlongOrderedFinpartition f₁ g₁ - c.compAlongOrderedFinpartition f₁ g₂‖ +
      ‖c.compAlongOrderedFinpartition f₁ g₂ - c.compAlongOrderedFinpartition f₂ g₂‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hsecond : ‖c.compAlongOrderedFinpartition f₁ g₂ - c.compAlongOrderedFinpartition f₂ g₂‖ ≤
      ‖f₁ - f₂‖ * ∏ a : Fin c.length, ‖g₂ a‖ := by
    have hlin : c.compAlongOrderedFinpartition f₁ g₂ - c.compAlongOrderedFinpartition f₂ g₂ =
        c.compAlongOrderedFinpartition (f₁ - f₂) g₂ := by
      change (c.compAlongOrderedFinpartitionL ℝ X F G f₁) g₂ -
        (c.compAlongOrderedFinpartitionL ℝ X F G f₂) g₂ =
        (c.compAlongOrderedFinpartitionL ℝ X F G (f₁ - f₂)) g₂
      rw [map_sub]
      rfl
    rw [hlin]
    exact c.norm_compAlongOrderedFinpartition_le (f₁ - f₂) g₂
  let mix : ℕ → (∀ a : Fin c.length, X [×c.partSize a]→L[ℝ] F) :=
    fun r a ↦ if a.val < r then g₁ a else g₂ a
  have hmix0 : mix 0 = g₂ := by
    funext a
    simp [mix]
  have hmixN : mix c.length = g₁ := by
    funext a
    simp [mix, a.isLt]
  have htele : c.compAlongOrderedFinpartition f₁ g₁ - c.compAlongOrderedFinpartition f₁ g₂ =
      ∑ b : Fin c.length,
        (c.compAlongOrderedFinpartition f₁ (mix (b.val + 1)) -
          c.compAlongOrderedFinpartition f₁ (mix b.val)) := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦
      c.compAlongOrderedFinpartition f₁ (mix (r + 1)) -
        c.compAlongOrderedFinpartition f₁ (mix r)) c.length,
      Finset.sum_range_sub (fun r ↦ c.compAlongOrderedFinpartition f₁ (mix r)) c.length,
      hmixN, hmix0]
  have hstep : ∀ b : Fin c.length,
      ‖c.compAlongOrderedFinpartition f₁ (mix (b.val + 1)) -
        c.compAlongOrderedFinpartition f₁ (mix b.val)‖ ≤
      ‖f₁‖ * ∏ a : Fin c.length, if a = b then ‖g₁ a - g₂ a‖ else ‖g₁ a‖ + ‖g₂ a‖ := by
    intro b
    have hupd : mix (b.val + 1) = Function.update (mix b.val) b (g₁ b) := by
      funext a
      by_cases hab : a = b
      · subst hab
        simp [mix]
      · rw [Function.update_of_ne hab]
        dsimp [mix]
        have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
        have hiff : a.val < b.val + 1 ↔ a.val < b.val := by omega
        simp [hiff]
    have hupd2 : mix b.val = Function.update (mix b.val) b (g₂ b) := by
      funext a
      by_cases hab : a = b
      · subst hab
        simp [mix]
      · rw [Function.update_of_ne hab]
    have hsub_eq : c.compAlongOrderedFinpartition f₁ (mix (b.val + 1)) -
        c.compAlongOrderedFinpartition f₁ (mix b.val) =
        c.compAlongOrderedFinpartition f₁ (Function.update (mix b.val) b (g₁ b - g₂ b)) := by
      change (c.compAlongOrderedFinpartitionL ℝ X F G f₁) (mix (b.val + 1)) -
        (c.compAlongOrderedFinpartitionL ℝ X F G f₁) (mix b.val) =
        (c.compAlongOrderedFinpartitionL ℝ X F G f₁) (Function.update (mix b.val) b (g₁ b - g₂ b))
      rw [hupd]
      nth_rw 2 [hupd2]
      rw [← (c.compAlongOrderedFinpartitionL ℝ X F G f₁).map_update_sub]
    rw [hsub_eq]
    refine (c.norm_compAlongOrderedFinpartition_le f₁ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg f₁)
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ ?_
    by_cases hab : a = b
    · subst hab
      simp
    · simp only [Function.update_of_ne hab, hab, ↓reduceIte, mix]
      split_ifs
      · linarith [norm_nonneg (g₂ a)]
      · linarith [norm_nonneg (g₁ a)]
  have hfirst : ‖c.compAlongOrderedFinpartition f₁ g₁ - c.compAlongOrderedFinpartition f₁ g₂‖ ≤
      ∑ b : Fin c.length, ‖f₁‖ * ∏ a : Fin c.length,
        if a = b then ‖g₁ a - g₂ a‖ else ‖g₁ a‖ + ‖g₂ a‖ := by
    rw [htele]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ hstep b)
  linarith

/-- Uniform derivative bounds and local Lipschitz bounds for a $C^{m+1}$ map on a closed ball. -/
public lemma exists_contDiff_bounds_on_closedBall {N m : ℕ}
    {F : (Fin N → ℝ) → ℝ} (hF : ContDiff ℝ (m + 1 : ℕ) F) (B : ℝ) :
    ∃ M : ℝ, 0 < M ∧
      (∀ r ≤ m + 1, ∀ y ∈ Metric.closedBall (0 : Fin N → ℝ) B,
        ‖iteratedFDeriv ℝ r F y‖ ≤ M) ∧
      (∀ r ≤ m, ∀ y₁ ∈ Metric.closedBall (0 : Fin N → ℝ) B,
        ∀ y₂ ∈ Metric.closedBall (0 : Fin N → ℝ) B,
        ‖iteratedFDeriv ℝ r F y₁ - iteratedFDeriv ℝ r F y₂‖ ≤ M * ‖y₁ - y₂‖) := by
  let K : Set (Fin N → ℝ) := Metric.closedBall 0 B
  have hK_cpt : IsCompact K := isCompact_closedBall 0 B
  have hK_conv : Convex ℝ K := convex_closedBall 0 B
  have hbound_r : ∀ r : Fin (m + 2), ∃ M_r : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ r.val F y‖ ≤ M_r := by
    intro r
    have hcont : Continuous (fun y ↦ ‖iteratedFDeriv ℝ r.val F y‖) :=
      (hF.continuous_iteratedFDeriv (by exact_mod_cast (by omega : r.val ≤ m + 1))).norm
    obtain ⟨M_r, hM_r⟩ := hK_cpt.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨M_r, fun y hy ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM_r y hy⟩
  choose Mr hMr using hbound_r
  let M : ℝ := max 1 (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Mr)
  have hM_pos : 0 < M := by positivity
  have hM_le : ∀ r ≤ m + 1, ∀ y ∈ K, ‖iteratedFDeriv ℝ r F y‖ ≤ M := by
    intro r hr y hy
    let rf : Fin (m + 2) := ⟨r, by omega⟩
    exact (hMr rf y hy).trans
      ((Finset.le_sup' Mr (Finset.mem_univ rf)).trans (le_max_right _ _))
  refine ⟨M, hM_pos, hM_le, fun r hr y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hdiff : ∀ y ∈ K, DifferentiableAt ℝ (iteratedFDeriv ℝ r F) y := fun y _ ↦
    (hF.differentiable_iteratedFDeriv (by exact_mod_cast (by omega : r < m + 1))) y
  have hfderiv_le : ∀ y ∈ K, ‖fderiv ℝ (iteratedFDeriv ℝ r F) y‖ ≤ M := by
    intro y hy
    have hnorm : ‖fderiv ℝ (iteratedFDeriv ℝ r F) y‖ = ‖iteratedFDeriv ℝ (r + 1) F y‖ := by
      have h1 := norm_iteratedFDeriv_iteratedFDeriv (𝕜 := ℝ) F 1 r y
      rw [norm_iteratedFDeriv_one, add_comm] at h1
      exact h1
    rw [hnorm]
    exact hM_le (r + 1) (by omega) y hy
  exact hK_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hfderiv_le hy₂ hy₁

end CalculusBounds

end TauCeti.PDE

end
