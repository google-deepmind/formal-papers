/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceHardy
public import PaperLib.Analysis.HigherOrderElliptic.WholeSpaceMihlin

import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceBounds
import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceDuality
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Basic.Real.ConjExponents
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Half-Space Constant-Coefficient Dirichlet Resolvent

This module constructs the bounded `L^p` resolvent operator
`R_μ = (L_0 + μ^{2m} I)^{-1} : L^p(ℝ^{d+1}_+; ℂ) →L[ℂ] dirichletDomainSubmodule volume Ω p m`
for a strongly elliptic homogeneous constant-coefficient operator `L_0` of order `2m` on the upper
half-space `Ω = halfSpaceOpen d` for `1 < p < ∞` and `μ > 0`.

On smooth compactly supported test functions `φ ∈ 𝓓(halfSpaceOpen d, ℂ)`, the resolvent is defined
by subtracting the Poisson boundary corrector `poissonCorrector` from the whole-space Fourier
multiplier solution `v = 𝓕^{-1}((ellipticResDenom m c μ)⁻¹ 𝓕 φ)`. Combining the whole-space
Mikhlin estimates (`WholeSpaceMihlin`), the uniform half-space Poisson bounds (`HalfSpaceBounds`),
and the Hardy vanishing-trace cutoff (`HalfSpaceHardy`), the pre-resolvent maps continuously into
`dirichletDomainSubmodule volume (halfSpaceOpen d) p m` with scale-invariant `μ`-weighted bounds,
and extends uniquely by density to all of `L^p(halfSpaceOpen d; ℂ)`. The right-inverse identity
follows from density and `poissonCorrector_ode_zero`, and the left-inverse identity follows from
symmetric integration-by-parts duality (`HalfSpaceDuality`) at the Hölder conjugate exponent.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `HigherOrderElliptic.halfSpaceConstResolvent`: the continuous linear Dirichlet resolvent on
  `L^p(halfSpaceOpen d; ℂ)` for `1 < p < ∞` and `μ > 0`.
* `HigherOrderElliptic.ellipticOpLpL_halfSpaceConstResolvent_add_smul`: right-inverse identity
  `(L_0 + μ^{2m} I) (halfSpaceConstResolvent ... f) = f`.
* `HigherOrderElliptic.halfSpaceConstResolvent_ellipticOpLpL_add_smul`: left-inverse identity
  `halfSpaceConstResolvent ... ((L_0 + μ^{2m} I) u) = u` on `dirichletDomainSubmodule`.
* `HigherOrderElliptic.exists_const_norm_weakMultiDeriv_halfSpaceConstResolvent_le`:
  scale-invariant derivative bounds `μ^{2m - |α|} ‖D^α R_μ f‖_{L^p} ≤ C ‖f‖_{L^p}` uniform in
  `μ > 0`, `|α| ≤ 2m`, and `f`.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal SchwartzMap Topology

/-! ### 1. Strong Ellipticity Bridge, Test-Function Embeddings, and Density in `L^p` -/

private lemma isStronglyEllipticOn_of_const {N m : ℕ} {c : MultiIndex N → ℂ}
    (hc : IsStronglyEllipticConst m c) :
    IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α) := by
  obtain ⟨lam, hlam, hbound⟩ := (isStronglyEllipticConst_def m c).1 hc
  refine (isStronglyEllipticOn_def Set.univ m (fun α _ ↦ c α)).2 ⟨lam, hlam, fun x _ ξ ↦ ?_⟩
  rw [← constPrincipalSymbol_eq_principalSymbol_const m c x ξ]
  exact hbound ξ

private def halfSpaceTestToLp (d : ℕ) (p : ℝ≥0∞) :
    𝓓(halfSpaceOpen d, ℂ) →ₗ[ℂ]
      Lp ℂ p (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) where
  toFun φ :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp (φ : _ → ℂ)
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (funext fun x ↦ by simp))
  map_smul' a φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq (funext fun x ↦ by simp))

private lemma coeFn_halfSpaceTestToLp_ae {d : ℕ} {p : ℝ≥0∞}
    (φ : 𝓓(halfSpaceOpen d, ℂ)) :
    (halfSpaceTestToLp d p φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[
      volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) :=
  (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).coeFn_toLp

private def halfSpaceTestToSchwartz {d : ℕ} :
    𝓓(halfSpaceOpen d, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) where
  toFun φ := φ.hasCompactSupport.toSchwartzMap (φ.contDiff.of_le (by simp))
  map_add' φ ψ := by ext x; rfl
  map_smul' a φ := by ext x; rfl

private lemma halfSpaceTestToSchwartz_apply {d : ℕ} (φ : 𝓓(halfSpaceOpen d, ℂ))
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    halfSpaceTestToSchwartz φ x = φ x := rfl

private lemma norm_halfSpaceTestToSchwartz_toLp {d : ℕ} {p : ℝ≥0∞}
    (φ : 𝓓(halfSpaceOpen d, ℂ)) :
    ‖(halfSpaceTestToSchwartz φ).toLp p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))‖ =
      ‖halfSpaceTestToLp d p φ‖ := by
  by_cases hp : p = 0
  · subst hp
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_exponent_zero (Lp.aestronglyMeasurable _),
      eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]
  let Ω := halfSpaceOpen d
  have hzero : ∀ x ∉ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
  have heq : eLpNorm (halfSpaceTestToSchwartz φ : _ → ℂ) p volume =
      eLpNorm (φ : _ → ℂ) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    have hind : (halfSpaceTestToSchwartz φ : _ → ℂ) =
        (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))).indicator (φ : _ → ℂ) := by
      funext x; by_cases hx : x ∈ (Ω : Set _)
      · simp [Set.indicator_of_mem hx, halfSpaceTestToSchwartz_apply]
      · simp [Set.indicator_of_notMem hx, halfSpaceTestToSchwartz_apply, hzero x hx]
    rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp (halfSpaceTestToSchwartz φ) hp volume),
    eLpNorm_congr_ae (coeFn_halfSpaceTestToLp_ae φ), heq]

private lemma denseRange_halfSpaceTestToLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    DenseRange (halfSpaceTestToLp d p) := by
  let Ω := halfSpaceOpen d
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let μ_sub : Measure Ω := volume.comap (Subtype.val : Ω → EuclideanSpace ℝ (Fin (d + 1)))
  have hme : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin (d + 1))) :=
    MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
  have hmp : MeasurePreserving (Subtype.val : Ω → EuclideanSpace ℝ (Fin (d + 1))) μ_sub ν := by
    refine ⟨hme.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hme.measurable hs,
      Measure.comap_apply _ Subtype.val_injective (fun t ht ↦ hme.measurableSet_image.2 ht) _
        (hme.measurable hs), Measure.restrict_apply hs]
    congr 1; ext x; simp
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts μ_sub := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.comap_apply _ Subtype.val_injective (fun s hs ↦ hme.measurableSet_image.2 hs) _
      hK.measurableSet]
    exact (hK.image continuous_subtypeVal).measure_lt_top
  refine fun f ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have hdense := TestFunction.denseRange_toLp (n := (⊤ : ℕ∞)) (Ω := Ω) (F := ℂ) (p := p)
    (μ := μ_sub) hp_top
  let f_sub : Lp ℂ p μ_sub := Lp.compMeasurePreserving Subtype.val hmp f
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 (hdense f_sub) ε hε
  refine ⟨halfSpaceTestToLp d p φ, ⟨φ, rfl⟩, ?_⟩
  have hsub_eq : eLpNorm ((f : _ → ℂ) - (halfSpaceTestToLp d p φ : _ → ℂ)) p ν =
      eLpNorm ((f_sub : Ω → ℂ) - (TestFunction.toLp p μ_sub φ : Ω → ℂ)) p μ_sub := by
    rw [← eLpNorm_comp_measurePreserving
      ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable (halfSpaceTestToLp d p φ))) hmp]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving f hmp,
      hmp.quasiMeasurePreserving.ae (coeFn_halfSpaceTestToLp_ae (p := p) φ),
      TestFunction.coeFn_toLp (p := p) (μ := μ_sub) φ] with x h1 h2 h3
    simp only [f_sub, Function.comp_apply, Pi.sub_apply, h1, h2, h3]
  have hdist_eq : dist f (halfSpaceTestToLp d p φ) = dist f_sub (TestFunction.toLp p μ_sub φ) := by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (Lp.coeFn_sub f (halfSpaceTestToLp d p φ)),
      eLpNorm_congr_ae (Lp.coeFn_sub f_sub (TestFunction.toLp p μ_sub φ)), hsub_eq]
  rw [hdist_eq]
  exact hdist

/-! ### 2. Pre-Resolvent on `𝓓(halfSpaceOpen d, ℂ)` and Uniform Derivative Bounds -/

private lemma norm_iteratedFDeriv_le_sum_coordMultiDeriv_hs {N r : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℂ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffAt ℝ r f x) :
    ‖iteratedFDeriv ℝ r f x‖ ≤
      ∑ σ : Fin r → Fin N,
        ‖coordMultiDeriv (fun j : Fin N ↦ (Finset.univ.filter fun k : Fin r ↦ σ k = j).card)
          f x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv_expand : ∀ k : Fin r, v k = ∑ j : Fin N, (v k j) • EuclideanSpace.single j (1 : ℝ) :=
    fun k ↦ by ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hml : iteratedFDeriv ℝ r f x v =
      ∑ σ : Fin r → Fin N,
        (∏ k : Fin r, v k (σ k)) •
          iteratedFDeriv ℝ r f x (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) := by
    have h1 : iteratedFDeriv ℝ r f x v =
        iteratedFDeriv ℝ r f x (fun k ↦ ∑ j : Fin N,
          (v k j) • EuclideanSpace.single j (1 : ℝ)) := by
      congr 1; funext k; exact hv_expand k
    rw [h1, ContinuousMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simpa [Fintype.piFinset_univ] using
      (iteratedFDeriv ℝ r f x).map_smul_univ (fun k ↦ v k (σ k))
        (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ))
  rw [hml]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
  have hprod : ∏ k : Fin r, |v k (σ k)| ≤ ∏ k : Fin r, ‖v k‖ := by
    gcongr with k _
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v k) (σ k)
  let α : MultiIndex N := fun j : Fin N ↦ (Finset.univ.filter fun k : Fin r ↦ σ k = j).card
  have hperm : (List.ofFn σ).Perm (multiIndexCoordList α) := by
    rw [List.perm_iff_count]; intro j; rw [count_multiIndexCoordList]
    simp only [α, List.count_ofFn, Finset.card_filter]
  have heq_deriv : iteratedFDeriv ℝ r f x (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) =
      coordMultiDeriv α f x := by
    rw [coordMultiDeriv_def]
    have hcd_l : ContDiffAt ℝ (List.ofFn σ).length f x := by simpa [List.length_ofFn] using hf
    rw [← coordinateDeriv_perm_eq hperm hcd_l,
      coordinateDeriv_eq_iteratedFDeriv_of_contDiffAt (List.ofFn σ) hcd_l]
    have hcast : ∀ {n : ℕ} (hn : n = r) (w : Fin n → EuclideanSpace ℝ (Fin N))
        (hw : ∀ i : Fin n, w i = EuclideanSpace.single (σ (i.cast hn)) (1 : ℝ)),
        iteratedFDeriv ℝ r f x (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) =
          iteratedFDeriv ℝ n f x w := by
      rintro _ rfl w hw; congr 1; funext k; exact (hw k).symm
    exact hcast List.length_ofFn _ (fun i ↦ by
      simp only [List.get_eq_getElem, List.getElem_ofFn]; rfl)
  rw [heq_deriv, mul_comm]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

private def preResolventSchwartz {d m : ℕ} (c : MultiIndex (d + 1) → ℂ) (μ : ℝ)
    (φ : 𝓓(halfSpaceOpen d, ℂ)) : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (ellipticResDenom m c μ ξ)⁻¹)
    (halfSpaceTestToSchwartz φ)

private lemma preResolventSchwartz_add {d m : ℕ} (c : MultiIndex (d + 1) → ℂ) (μ : ℝ)
    (φ₁ φ₂ : 𝓓(halfSpaceOpen d, ℂ)) :
    preResolventSchwartz (m := m) c μ (φ₁ + φ₂) =
      preResolventSchwartz (m := m) c μ φ₁ + preResolventSchwartz (m := m) c μ φ₂ := by
  simp only [preResolventSchwartz, map_add]

private lemma preResolventSchwartz_smul {d m : ℕ} (c : MultiIndex (d + 1) → ℂ) (μ : ℝ)
    (a : ℂ) (φ : 𝓓(halfSpaceOpen d, ℂ)) :
    preResolventSchwartz (m := m) c μ (a • φ) =
      a • preResolventSchwartz (m := m) c μ φ := by
  simp only [preResolventSchwartz, map_smul]

private def preResolventFun {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticConst m c) (μ : ℝ) (φ : 𝓓(halfSpaceOpen d, ℂ))
    (y : EuclideanSpace ℝ (Fin (d + 1))) : ℂ :=
  preResolventSchwartz (m := m) c μ φ y -
    poissonCorrector hm (isStronglyEllipticOn_of_const hc) μ
      (preResolventSchwartz (m := m) c μ φ) y

private lemma contDiffOn_preResolventFun {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) (φ : 𝓓(halfSpaceOpen d, ℂ))
    (k : ℕ) :
    ContDiffOn ℝ k (preResolventFun hm c hc μ φ)
      (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
  (((preResolventSchwartz (m := m) c μ φ).smooth k).contDiffOn).sub
    (contDiffOn_poissonCorrector hm (isStronglyEllipticOn_of_const hc) hμ _ k)

private lemma exists_const_eLpNorm_coordMultiDeriv_preResolventSchwartz_le {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (c : MultiIndex (d + 1) → ℂ) (hc : IsStronglyEllipticConst m c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ → ∀ (α : MultiIndex (d + 1)),
      MultiIndex.degree α ≤ 2 * m → ∀ (φ : 𝓓(halfSpaceOpen d, ℂ)),
        ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
          eLpNorm (coordMultiDeriv α (preResolventSchwartz (m := m) c μ φ : _ → ℂ)) p
            (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_norm_weakMultiDeriv_wholeSpaceConstResolvent_le
    (N := d + 1) (Nat.succ_pos d) hm (r := p) hp1 hp_top c hc
  refine ⟨C, hC_pos, fun {μ} hμ α hα φ ↦ ?_⟩
  let φ_S := halfSpaceTestToSchwartz φ
  let hvol : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) =
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))) :
        Set (EuclideanSpace ℝ (Fin (d + 1)))) := by simp
  let φ_top := castLpₗᵢ (𝕜 := ℂ) hvol (φ_S.toLp p volume)
  let V := wholeSpaceConstResolvent (Nat.succ_pos d) hm hp1 hp_top c hc hμ φ_top
  have hV_ae : (ComplexWkp.toLp V : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))) :
        Set (EuclideanSpace ℝ (Fin (d + 1))))]
      (preResolventSchwartz (m := m) c μ φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) :=
    toLp_wholeSpaceConstResolvent_schwartz_ae (Nat.succ_pos d) hm hp1 hp_top c hc hμ φ_S
  have hV_deriv : (weakMultiDeriv α hα V : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))) :
        Set (EuclideanSpace ℝ (Fin (d + 1))))]
      coordMultiDeriv α (preResolventSchwartz (m := m) c μ φ : _ → ℂ) :=
    weakMultiDeriv_contDiff_compat α hα V
      (((preResolventSchwartz (m := m) c μ φ).smooth ((2 * m : ℕ) : ℕ∞)).contDiffOn) hV_ae
  have hmono : eLpNorm (coordMultiDeriv α (preResolventSchwartz (m := m) c μ φ : _ → ℂ)) p
        (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) ≤
      eLpNorm (coordMultiDeriv α (preResolventSchwartz (m := m) c μ φ : _ → ℂ)) p
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))) :
          Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono (Set.subset_univ _) le_rfl)
  have heq_norm : eLpNorm (coordMultiDeriv α (preResolventSchwartz (m := m) c μ φ : _ → ℂ)) p
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (d + 1)))) :
          Set (EuclideanSpace ℝ (Fin (d + 1))))) =
      ENNReal.ofReal ‖weakMultiDeriv α hα V‖ := by
    rw [← eLpNorm_congr_ae hV_deriv, ← Lp.eNorm_def, ofReal_norm]
  have hφ_norm : ‖φ_top‖ = ‖halfSpaceTestToLp d p φ‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact norm_halfSpaceTestToSchwartz_toLp φ
  calc ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
        eLpNorm (coordMultiDeriv α (preResolventSchwartz (m := m) c μ φ : _ → ℂ)) p
          (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))
      ≤ ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
          ENNReal.ofReal ‖weakMultiDeriv α hα V‖ := by
        rw [← heq_norm]; exact mul_le_mul_right hmono _
    _ = ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα V‖) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (C * ‖φ_top‖) := ENNReal.ofReal_le_ofReal (hC hμ α hα φ_top)
    _ = ENNReal.ofReal C * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ := by
        rw [hφ_norm, ENNReal.ofReal_mul hC_pos.le]

private lemma exists_const_eLpNorm_coordMultiDeriv_preResolventFun_le {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (c : MultiIndex (d + 1) → ℂ) (hc : IsStronglyEllipticConst m c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ → ∀ (α : MultiIndex (d + 1)),
      MultiIndex.degree α ≤ 2 * m → ∀ (φ : 𝓓(halfSpaceOpen d, ℂ)),
        ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
          eLpNorm (coordMultiDeriv α (preResolventFun hm c hc μ φ)) p
            (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ := by
  obtain ⟨C_W, hC_W_pos, hC_W⟩ :=
    exists_const_eLpNorm_coordMultiDeriv_preResolventSchwartz_le hm hp1 hp_top c hc
  obtain ⟨C_K, hC_K_pos, hC_K⟩ :=
    exists_const_eLpNorm_coordMultiDeriv_poissonCorrector_le (d := d) hm hp1 hp_top
      (isStronglyEllipticOn_of_const hc)
  let N_idx : ℝ := ((multiIndicesLe (d + 1) (2 * m)).card : ℝ)
  let C_tot : ℝ := C_W + C_K * N_idx * C_W
  have hC_tot_pos : 0 < C_tot := by
    have : 0 ≤ C_K * N_idx * C_W := by positivity
    linarith
  refine ⟨C_tot, hC_tot_pos, fun {μ} hμ α hα φ ↦ ?_⟩
  let Ω := halfSpaceOpen d
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let v := preResolventSchwartz (m := m) c μ φ
  let w := poissonCorrector hm (isStronglyEllipticOn_of_const hc) μ v
  have hsub_ae : coordMultiDeriv α (preResolventFun hm c hc μ φ) =ᵐ[ν]
      coordMultiDeriv α (v : _ → ℂ) - coordMultiDeriv α w := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    have hv_cd : ContDiffAt ℝ (MultiIndex.degree α) (v : _ → ℂ) y :=
      (v.smooth (MultiIndex.degree α)).contDiffAt
    have hw_cd : ContDiffAt ℝ (MultiIndex.degree α) w y :=
      (contDiffOn_poissonCorrector hm (isStronglyEllipticOn_of_const hc) hμ v
        (MultiIndex.degree α)).contDiffAt (Ω.isOpen.mem_nhds hy)
    exact coordMultiDeriv_sub α hv_cd hw_cd
  have htri : eLpNorm (coordMultiDeriv α (preResolventFun hm c hc μ φ)) p ν ≤
      eLpNorm (coordMultiDeriv α (v : _ → ℂ)) p ν + eLpNorm (coordMultiDeriv α w) p ν := by
    rw [eLpNorm_congr_ae hsub_ae]
    exact eLpNorm_sub_le hp1.le
  have hsum_le : ∑ γ ∈ multiIndicesLe (d + 1) (2 * m),
        ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
          eLpNorm (coordMultiDeriv γ (v : _ → ℂ)) p ν ≤
      ENNReal.ofReal (N_idx * C_W) * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ := by
    calc ∑ γ ∈ multiIndicesLe (d + 1) (2 * m),
          ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
            eLpNorm (coordMultiDeriv γ (v : _ → ℂ)) p ν
        ≤ ∑ _γ ∈ multiIndicesLe (d + 1) (2 * m),
            ENNReal.ofReal C_W * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ :=
          Finset.sum_le_sum fun γ hγ ↦ hC_W hμ γ (mem_multiIndicesLe.1 hγ) φ
      _ = ((multiIndicesLe (d + 1) (2 * m)).card : ℝ≥0∞) *
            (ENNReal.ofReal C_W * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (N_idx * C_W) * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ := by
          rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hK_le : ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
        eLpNorm (coordMultiDeriv α w) p ν ≤
      ENNReal.ofReal (C_K * N_idx * C_W) * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ := by
    calc ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
          eLpNorm (coordMultiDeriv α w) p ν
        ≤ ENNReal.ofReal C_K * ∑ γ ∈ multiIndicesLe (d + 1) (2 * m),
            ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
              eLpNorm (coordMultiDeriv γ (v : _ → ℂ)) p ν := hC_K hμ α hα v
      _ ≤ ENNReal.ofReal C_K *
            (ENNReal.ofReal (N_idx * C_W) * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖) :=
          mul_le_mul_right hsum_le _
      _ = ENNReal.ofReal (C_K * N_idx * C_W) * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_K_pos.le, mul_assoc]
  calc ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
        eLpNorm (coordMultiDeriv α (preResolventFun hm c hc μ φ)) p ν
      ≤ ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
          (eLpNorm (coordMultiDeriv α (v : _ → ℂ)) p ν + eLpNorm (coordMultiDeriv α w) p ν) :=
        mul_le_mul_right htri _
    _ = ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
          eLpNorm (coordMultiDeriv α (v : _ → ℂ)) p ν +
        ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
          eLpNorm (coordMultiDeriv α w) p ν := mul_add _ _ _
    _ ≤ ENNReal.ofReal C_W * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ +
        ENNReal.ofReal (C_K * N_idx * C_W) * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ :=
        add_le_add (hC_W hμ α hα φ) hK_le
    _ = ENNReal.ofReal C_tot * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ := by
        rw [← add_mul, ← ENNReal.ofReal_add hC_W_pos.le (by positivity)]

private lemma eLpNorm_iteratedFDeriv_preResolventFun_le {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} (hp1 : 1 < p)
    (c : MultiIndex (d + 1) → ℂ) (hc : IsStronglyEllipticConst m c)
    {μ : ℝ} (hμ : 0 < μ) {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ (α : MultiIndex (d + 1)), MultiIndex.degree α ≤ 2 * m →
      ∀ (φ : 𝓓(halfSpaceOpen d, ℂ)),
        ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
          eLpNorm (coordMultiDeriv α (preResolventFun hm c hc μ φ)) p
            (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖)
    (φ : 𝓓(halfSpaceOpen d, ℂ)) {r : ℕ} (hr : r ≤ 2 * m) :
    eLpNorm (iteratedFDeriv ℝ r (preResolventFun hm c hc μ φ)) p
        (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) ≤
      ENNReal.ofReal (((d + 1 : ℝ) ^ r) * (C / μ ^ (2 * m - r)) * ‖halfSpaceTestToLp d p φ‖) := by
  let Ω := halfSpaceOpen d
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let u := preResolventFun hm c hc μ φ
  have hu_cd : ContDiffOn ℝ (2 * m) u (Ω : Set _) := contDiffOn_preResolventFun hm c hc hμ φ (2 * m)
  have hmeas_u : AEStronglyMeasurable (iteratedFDeriv ℝ r u) ν :=
    (ContinuousOn.continuousOn_iteratedFDeriv hu_cd Ω.isOpen
      (by exact_mod_cast hr)).aestronglyMeasurable Ω.isOpen.measurableSet
  let α_of : (Fin r → Fin (d + 1)) → MultiIndex (d + 1) := fun σ j ↦
    (Finset.univ.filter fun k : Fin r ↦ σ k = j).card
  have hdeg_σ : ∀ σ : Fin r → Fin (d + 1), MultiIndex.degree (α_of σ) = r := fun σ ↦ by
    rw [MultiIndex.degree_def]
    have := Finset.card_eq_sum_card_fiberwise (f := σ) (s := (Finset.univ : Finset (Fin r)))
      (t := (Finset.univ : Finset (Fin (d + 1)))) (fun _ _ ↦ Finset.mem_univ _)
    simpa [α_of, Finset.card_univ, Fintype.card_fin] using this.symm
  have hle_pt : ∀ᵐ y ∂ν, ‖iteratedFDeriv ℝ r u y‖ ≤
      ‖(∑ σ : Fin r → Fin (d + 1), fun z ↦ ‖coordMultiDeriv (α_of σ) u z‖) y‖ := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    rw [Finset.sum_apply]
    have hnn : 0 ≤ ∑ σ : Fin r → Fin (d + 1), ‖coordMultiDeriv (α_of σ) u y‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact norm_iteratedFDeriv_le_sum_coordMultiDeriv_hs
      ((hu_cd.of_le (by exact_mod_cast hr)).contDiffAt (Ω.isOpen.mem_nhds hy))
  have hterm : ∀ σ : Fin r → Fin (d + 1),
      eLpNorm (fun y ↦ ‖coordMultiDeriv (α_of σ) u y‖) p ν ≤
        ENNReal.ofReal (C / μ ^ (2 * m - r)) * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ := by
    intro σ
    have hmeas_σ : AEStronglyMeasurable (coordMultiDeriv (α_of σ) u) ν :=
      (contDiffOn_coordMultiDeriv (k := 0) Ω.isOpen hu_cd (α_of σ)
        (by rw [zero_add, hdeg_σ σ]; exact hr)).continuousOn.aestronglyMeasurable
        Ω.isOpen.measurableSet
    rw [eLpNorm_norm _ hmeas_σ]
    have hμpow : 0 < μ ^ (2 * m - r) := pow_pos hμ _
    have h1 := hC (α_of σ) ((hdeg_σ σ).le.trans hr) φ
    rw [hdeg_σ σ] at h1
    have hmul : (ENNReal.ofReal (μ ^ (2 * m - r)))⁻¹ *
          (ENNReal.ofReal (μ ^ (2 * m - r)) * eLpNorm (coordMultiDeriv (α_of σ) u) p ν) ≤
        (ENNReal.ofReal (μ ^ (2 * m - r)))⁻¹ *
          (ENNReal.ofReal C * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖) :=
      mul_le_mul_right h1 _
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hμpow).ne' ENNReal.ofReal_ne_top,
      one_mul, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hμpow,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hμpow.le), inv_mul_eq_div] at hmul
    exact hmul
  calc eLpNorm (iteratedFDeriv ℝ r u) p ν
      ≤ eLpNorm (∑ σ : Fin r → Fin (d + 1), fun y ↦ ‖coordMultiDeriv (α_of σ) u y‖) p ν :=
        eLpNorm_mono_ae hmeas_u hle_pt
    _ ≤ ∑ σ : Fin r → Fin (d + 1), eLpNorm (fun y ↦ ‖coordMultiDeriv (α_of σ) u y‖) p ν :=
        eLpNorm_sum_le hp1.le
    _ ≤ ∑ _σ : Fin r → Fin (d + 1),
          ENNReal.ofReal (C / μ ^ (2 * m - r)) * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖ :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = ((Fintype.card (Fin r → Fin (d + 1)) : ℕ) : ℝ≥0∞) *
          (ENNReal.ofReal (C / μ ^ (2 * m - r)) * ENNReal.ofReal ‖halfSpaceTestToLp d p φ‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal (((d + 1 : ℝ) ^ r) * (C / μ ^ (2 * m - r)) * ‖halfSpaceTestToLp d p φ‖) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← ENNReal.ofReal_natCast,
          Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

private lemma memLp_iteratedFDeriv_preResolventFun {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (c : MultiIndex (d + 1) → ℂ) (hc : IsStronglyEllipticConst m c)
    {μ : ℝ} (hμ : 0 < μ) (φ : 𝓓(halfSpaceOpen d, ℂ)) {r : ℕ} (hr : r ≤ 2 * m) :
    MemLp (iteratedFDeriv ℝ r (preResolventFun hm c hc μ φ)) p
      (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_const_eLpNorm_coordMultiDeriv_preResolventFun_le hm hp1 hp_top c hc
  exact (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp1)).2 <|
    (eLpNorm_iteratedFDeriv_preResolventFun_le hm hp1 c hc hμ hC_pos (hC hμ) φ hr).trans_lt
      ENNReal.ofReal_lt_top

private lemma exists_preResolventDirichlet {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (c : MultiIndex (d + 1) → ℂ) (hc : IsStronglyEllipticConst m c)
    {μ : ℝ} (hμ : 0 < μ) (φ : 𝓓(halfSpaceOpen d, ℂ)) :
    ∃ u : dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
      (ComplexWkp.toLp u.val : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[
        volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        preResolventFun hm c hc μ φ := by
  let Ω := halfSpaceOpen d
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let f := preResolventFun hm c hc μ φ
  have hf_cd : ContDiffOn ℝ (2 * m) f (Ω : Set _) := contDiffOn_preResolventFun hm c hc hμ φ (2 * m)
  have hpart : ∀ (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1),
      ∃ w : TauCeti.Wkp volume Ω p (2 * m),
        (Wkp.value (2 * m) w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[ν] fun y ↦ L (f y) := by
    intro L hL
    refine Wkp.exists_value_ae_eq_of_contDiffOn (2 * m)
      (L.contDiff.comp_contDiffOn hf_cd) fun r hr ↦ ?_
    have hmem_f := memLp_iteratedFDeriv_preResolventFun hm hp1 hp_top c hc hμ φ hr
    refine hmem_f.mono
      ((ContinuousOn.continuousOn_iteratedFDeriv (L.contDiff.comp_contDiffOn hf_cd) Ω.isOpen
        (by exact_mod_cast hr)).aestronglyMeasurable Ω.isOpen.measurableSet) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    have hcd : ContDiffAt ℝ r f y :=
      (hf_cd.of_le (by exact_mod_cast hr)).contDiffAt (Ω.isOpen.mem_nhds hy)
    change ‖iteratedFDeriv ℝ r (L ∘ f) y‖ ≤ _
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left L hcd le_rfl]
    calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ r f y)‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ r f y‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ r f y‖ := by gcongr
      _ = ‖iteratedFDeriv ℝ r f y‖ := one_mul _
  obtain ⟨u_re, hre⟩ := hpart Complex.reCLM
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_re_le_norm z)
  obtain ⟨u_im, him⟩ := hpart Complex.imCLM
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_im_le_norm z)
  let U : ComplexWkp volume Ω p (2 * m) := ⟨u_re, u_im⟩
  have hU_ae : (ComplexWkp.toLp U : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[ν] f := by
    filter_upwards [ComplexWkp.toLp_ae_eq U, hre, him] with y h1 h2 h3
    rw [h1, h2, h3, Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I]
    exact Complex.re_add_im (f y)
  have hU_mem : U ∈ dirichletDomainSubmodule volume Ω p m :=
    mem_dirichletDomainSubmodule_halfSpace_of_coordMultiDeriv_vanishing hp1 hp_top U
      (hf_cd.of_le (by exact_mod_cast Nat.le_mul_of_pos_left m two_pos)) hU_ae
      fun α hα y' ↦ tendsto_coordMultiDeriv_sub_poissonCorrector hm
        (isStronglyEllipticOn_of_const hc) hμ (preResolventSchwartz (m := m) c μ φ) α hα y'
  exact ⟨⟨U, hU_mem⟩, hU_ae⟩

private def preResolventDirichletFun {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (c : MultiIndex (d + 1) → ℂ) (hc : IsStronglyEllipticConst m c)
    {μ : ℝ} (hμ : 0 < μ) (φ : 𝓓(halfSpaceOpen d, ℂ)) :
    dirichletDomainSubmodule volume (halfSpaceOpen d) p m :=
  (exists_preResolventDirichlet hm hp1 hp_top c hc hμ φ).choose

private lemma toLp_preResolventDirichletFun_ae {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (c : MultiIndex (d + 1) → ℂ) (hc : IsStronglyEllipticConst m c)
    {μ : ℝ} (hμ : 0 < μ) (φ : 𝓓(halfSpaceOpen d, ℂ)) :
    (ComplexWkp.toLp (preResolventDirichletFun hm hp1 hp_top c hc hμ φ).val :
        EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[
      volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
      preResolventFun hm c hc μ φ :=
  (exists_preResolventDirichlet hm hp1 hp_top c hc hμ φ).choose_spec

private def preResolventLinear {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (c : MultiIndex (d + 1) → ℂ) (hc : IsStronglyEllipticConst m c)
    {μ : ℝ} (hμ : 0 < μ) :
    𝓓(halfSpaceOpen d, ℂ) →ₗ[ℂ] dirichletDomainSubmodule volume (halfSpaceOpen d) p m where
  toFun := preResolventDirichletFun hm hp1 hp_top c hc hμ
  map_add' φ₁ φ₂ := by
    apply Subtype.ext
    apply ComplexWkp.toLp_injective
    apply Lp.ext
    have hadd_lp : (ComplexWkp.toLp
        ((preResolventDirichletFun hm hp1 hp_top c hc hμ φ₁ +
          preResolventDirichletFun hm hp1 hp_top c hc hμ φ₂).val) : _ → ℂ) =ᵐ[
        volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        (ComplexWkp.toLp (preResolventDirichletFun hm hp1 hp_top c hc hμ φ₁).val : _ → ℂ) +
        (ComplexWkp.toLp (preResolventDirichletFun hm hp1 hp_top c hc hμ φ₂).val : _ → ℂ) := by
      rw [Submodule.coe_add, map_add]
      exact Lp.coeFn_add _ _
    filter_upwards [toLp_preResolventDirichletFun_ae hm hp1 hp_top c hc hμ (φ₁ + φ₂),
      hadd_lp,
      toLp_preResolventDirichletFun_ae hm hp1 hp_top c hc hμ φ₁,
      toLp_preResolventDirichletFun_ae hm hp1 hp_top c hc hμ φ₂,
      ae_restrict_mem (halfSpaceOpen d).isOpen.measurableSet] with y h1 h2 h3 h4 hy
    rw [h1, h2, Pi.add_apply, h3, h4]
    simp only [preResolventFun, preResolventSchwartz_add, add_apply]
    rw [poissonCorrector_add hm (isStronglyEllipticOn_of_const hc) hμ _ _
      (mem_halfSpaceOpen_iff.1 hy).le]
    ring
  map_smul' a φ := by
    apply Subtype.ext
    apply ComplexWkp.toLp_injective
    apply Lp.ext
    have hsmul_lp : (ComplexWkp.toLp
        ((a • preResolventDirichletFun hm hp1 hp_top c hc hμ φ).val) : _ → ℂ) =ᵐ[
        volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        a • (ComplexWkp.toLp (preResolventDirichletFun hm hp1 hp_top c hc hμ φ).val : _ → ℂ) := by
      rw [Submodule.coe_smul, map_smul]
      exact Lp.coeFn_smul _ _
    filter_upwards [toLp_preResolventDirichletFun_ae hm hp1 hp_top c hc hμ (a • φ),
      hsmul_lp,
      toLp_preResolventDirichletFun_ae hm hp1 hp_top c hc hμ φ] with y h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
    simp only [preResolventFun, preResolventSchwartz_smul, smul_apply, smul_eq_mul,
      poissonCorrector_smul]
    ring

private lemma complexWkp_norm_le_sum_eLpNorm_of_contDiffOn_hs {N k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w : ComplexWkp volume Ω p k) {h : EuclideanSpace ℝ (Fin N) → ℂ}
    (hh : ContDiffOn ℝ k h (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hw : (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict (Ω : Set _)] h)
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i h) p (volume.restrict (Ω : Set _))) :
    ‖w‖ ≤ 2 * Real.sqrt 2 *
      ∑ i ∈ Finset.range (k + 1),
        (eLpNorm (iteratedFDeriv ℝ i h) p (volume.restrict (Ω : Set _))).toReal := by
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hpart : ∀ (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (u : TauCeti.Wkp volume Ω p k),
      (Wkp.value k u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[ν] (fun y ↦ L (h y)) →
      ‖u‖ ≤ ∑ i ∈ Finset.range (k + 1), (eLpNorm (iteratedFDeriv ℝ i h) p ν).toReal := by
    intro L hL u hu
    refine (Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k u
      (L.contDiff.comp_contDiffOn hh) hu).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi_le : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    change (eLpNorm (iteratedFDeriv ℝ i (fun y ↦ L (h y))) p ν).toReal ≤ _
    have hmeas_Lh : AEStronglyMeasurable (iteratedFDeriv ℝ i (fun y ↦ L (h y))) ν :=
      (ContinuousOn.continuousOn_iteratedFDeriv (L.contDiff.comp_contDiffOn hh) Ω.isOpen
        (by exact_mod_cast hi_le)).aestronglyMeasurable Ω.isOpen.measurableSet
    refine ENNReal.toReal_mono (hmem i hi_le).eLpNorm_lt_top.ne (eLpNorm_mono_ae hmeas_Lh ?_)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    have hcd : ContDiffAt ℝ i h y :=
      (hh.of_le (by exact_mod_cast hi_le)).contDiffAt (Ω.isOpen.mem_nhds hy)
    change ‖iteratedFDeriv ℝ i (L ∘ h) y‖ ≤ _
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left L hcd le_rfl]
    calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ i h y)‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ i h y‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ i h y‖ := by gcongr
      _ = ‖iteratedFDeriv ℝ i h y‖ := one_mul _
  have hre : ‖w.re‖ ≤ ∑ i ∈ Finset.range (k + 1), (eLpNorm (iteratedFDeriv ℝ i h) p ν).toReal :=
    hpart Complex.reCLM
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simpa using Complex.abs_re_le_norm z)
      w.re (by
        filter_upwards [ComplexWkp.toLp_ae_eq w, hw] with y h1 h2
        simpa using congrArg Complex.re (h1.symm.trans h2))
  have him : ‖w.im‖ ≤ ∑ i ∈ Finset.range (k + 1), (eLpNorm (iteratedFDeriv ℝ i h) p ν).toReal :=
    hpart Complex.imCLM
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simpa using Complex.abs_im_le_norm z)
      w.im (by
        filter_upwards [ComplexWkp.toLp_ae_eq w, hw] with y h1 h2
        simpa using congrArg Complex.im (h1.symm.trans h2))
  have hnorm : ‖w‖ ≤ Real.sqrt 2 * (‖w.re‖ + ‖w.im‖) := by
    refine (ComplexWkp.norm_le_sqrt_two_mul_pairNorm w).trans ?_
    gcongr
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg w.re, norm_nonneg w.im]⟩
  calc ‖w‖ ≤ Real.sqrt 2 * (‖w.re‖ + ‖w.im‖) := hnorm
    _ ≤ Real.sqrt 2 * (∑ i ∈ Finset.range (k + 1), (eLpNorm (iteratedFDeriv ℝ i h) p ν).toReal +
          ∑ i ∈ Finset.range (k + 1), (eLpNorm (iteratedFDeriv ℝ i h) p ν).toReal) := by gcongr
    _ = 2 * Real.sqrt 2 *
          ∑ i ∈ Finset.range (k + 1), (eLpNorm (iteratedFDeriv ℝ i h) p ν).toReal := by ring

private lemma exists_bound_preResolventLinear {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (c : MultiIndex (d + 1) → ℂ) (hc : IsStronglyEllipticConst m c)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ B : ℝ, ∀ φ : 𝓓(halfSpaceOpen d, ℂ),
      ‖preResolventLinear hm hp1 hp_top c hc hμ φ‖ ≤ B * ‖halfSpaceTestToLp d p φ‖ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_const_eLpNorm_coordMultiDeriv_preResolventFun_le hm hp1 hp_top c hc
  refine ⟨2 * Real.sqrt 2 * ∑ r ∈ Finset.range (2 * m + 1),
    ((d + 1 : ℝ) ^ r) * (C / μ ^ (2 * m - r)), fun φ ↦ ?_⟩
  change ‖(preResolventDirichletFun hm hp1 hp_top c hc hμ φ).val‖ ≤ _
  have h1 := complexWkp_norm_le_sum_eLpNorm_of_contDiffOn_hs
    (preResolventDirichletFun hm hp1 hp_top c hc hμ φ).val
    (contDiffOn_preResolventFun hm c hc hμ φ (2 * m))
    (toLp_preResolventDirichletFun_ae hm hp1 hp_top c hc hμ φ)
    (fun r hr ↦ memLp_iteratedFDeriv_preResolventFun hm hp1 hp_top c hc hμ φ hr)
  refine h1.trans ?_
  rw [mul_assoc (2 * Real.sqrt 2), Finset.sum_mul]
  gcongr with r hr
  have hr_le : r ≤ 2 * m := Nat.le_of_lt_succ (Finset.mem_range.1 hr)
  have hle := eLpNorm_iteratedFDeriv_preResolventFun_le hm hp1 c hc hμ hC_pos (hC hμ) φ hr_le
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-! ### 3. The Half-Space Constant-Coefficient Dirichlet Resolvent -/

private lemma completeSpace_dirichletDomain {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    CompleteSpace (dirichletDomainSubmodule volume (halfSpaceOpen d) p m) :=
  (dirichletDomainSubmodule volume (halfSpaceOpen d) p m).isClosed.completeSpace_coe

private lemma extendOfNorm_eq_aux {E Eₗ F : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup Eₗ] [NormedSpace ℂ Eₗ] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (f : E →ₗ[ℂ] F) (e : E →ₗ[ℂ] Eₗ)
    (hd : DenseRange e) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖e x‖) (x : E) :
    f.extendOfNorm e (e x) = f x :=
  LinearMap.extendOfNorm_eq hd hb x

/-- The constant-coefficient Dirichlet resolvent
`R_μ = (L_0 + μ^{2m} I)^{-1}` from `L^p(halfSpaceOpen d; ℂ)` into
`dirichletDomainSubmodule volume (halfSpaceOpen d) p m` for a strongly elliptic homogeneous
operator of order `2m` (`1 ≤ m`), `1 < p < ∞`, and `μ > 0`. -/
def halfSpaceConstResolvent {d m : ℕ} (hm : 1 ≤ m) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) :
    Lp ℂ p (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℂ]
      dirichletDomainSubmodule volume (halfSpaceOpen d) p m :=
  have : CompleteSpace (dirichletDomainSubmodule volume (halfSpaceOpen d) p m) :=
    completeSpace_dirichletDomain
  (preResolventLinear hm hp1 hp_top c hc hμ).extendOfNorm (halfSpaceTestToLp d p)

private lemma halfSpaceConstResolvent_testToLp {d m : ℕ} (hm : 1 ≤ m) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) (φ : 𝓓(halfSpaceOpen d, ℂ)) :
    halfSpaceConstResolvent hm hp1 hp_top c hc hμ (halfSpaceTestToLp d p φ) =
      preResolventLinear hm hp1 hp_top c hc hμ φ := by
  have : CompleteSpace (dirichletDomainSubmodule volume (halfSpaceOpen d) p m) :=
    completeSpace_dirichletDomain
  exact extendOfNorm_eq_aux (preResolventLinear hm hp1 hp_top c hc hμ) (halfSpaceTestToLp d p)
    (denseRange_halfSpaceTestToLp hp_top)
    (exists_bound_preResolventLinear hm hp1 hp_top c hc hμ) φ

/-! ### 4. Scale-Invariant Derivative Estimates -/

/-- Uniform-in-`μ` derivative bounds for `halfSpaceConstResolvent`: there exists `C > 0` independent
of `μ > 0`, `|α| ≤ 2m`, and `f ∈ L^p(halfSpaceOpen d; ℂ)` such that
`μ^{2m - |α|} ‖D^α (R_μ f)‖_{L^p} ≤ C ‖f‖_{L^p}`. -/
theorem exists_const_norm_weakMultiDeriv_halfSpaceConstResolvent_le {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticConst m c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ} (hμ : 0 < μ) (α : MultiIndex (d + 1))
      (hα : MultiIndex.degree α ≤ 2 * m)
      (f : Lp ℂ p (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))),
      μ ^ (2 * m - MultiIndex.degree α) *
          ‖weakMultiDeriv α hα (halfSpaceConstResolvent hm hp1 hp_top c hc hμ f).val‖ ≤
        C * ‖f‖ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_const_eLpNorm_coordMultiDeriv_preResolventFun_le hm hp1 hp_top c hc
  refine ⟨C, hC_pos, fun {μ} hμ α hα f ↦ ?_⟩
  let R := halfSpaceConstResolvent hm hp1 hp_top c hc hμ
  let lhs : Lp ℂ p (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) → ℝ :=
    fun g ↦ μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R g).val‖
  let rhs : Lp ℂ p (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) → ℝ :=
    fun g ↦ C * ‖g‖
  have hclosed : IsClosed {g | lhs g ≤ rhs g} :=
    isClosed_le
      (continuous_const.mul ((weakMultiDeriv α hα).continuous.comp
        (continuous_subtypeVal.comp R.continuous)).norm)
      (continuous_const.mul continuous_norm)
  have hrange : Set.range (halfSpaceTestToLp d p) ⊆ {g | lhs g ≤ rhs g} := by
    rintro _ ⟨φ, rfl⟩
    change μ ^ (2 * m - MultiIndex.degree α) *
        ‖weakMultiDeriv α hα (R (halfSpaceTestToLp d p φ)).val‖ ≤
      C * ‖halfSpaceTestToLp d p φ‖
    rw [halfSpaceConstResolvent_testToLp]
    let U := (preResolventLinear hm hp1 hp_top c hc hμ φ).val
    have hwd : (weakMultiDeriv α hα U : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[
        volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        coordMultiDeriv α (preResolventFun hm c hc μ φ) :=
      weakMultiDeriv_contDiff_compat α hα U (contDiffOn_preResolventFun hm c hc hμ φ (2 * m))
        (toLp_preResolventDirichletFun_ae hm hp1 hp_top c hc hμ φ)
    have hnorm_eq : ENNReal.ofReal ‖weakMultiDeriv α hα U‖ =
        eLpNorm (coordMultiDeriv α (preResolventFun hm c hc μ φ)) p
          (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
      rw [ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hwd]
    have hle := hC hμ α hα φ
    rw [← hnorm_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_pos.le] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  have hmem : f ∈ closure (Set.range (halfSpaceTestToLp d p)) :=
    (denseRange_halfSpaceTestToLp hp_top) f
  exact closure_minimal hrange hclosed hmem

/-! ### 5. Right-Inverse and Left-Inverse Identities -/

private lemma sum_a_const_mul_coordMultiDeriv {d m : ℕ}
    (c : MultiIndex (d + 1) → ℂ)
    (a_const : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (ha_eq : ∀ α : MultiIndex (d + 1),
      a_const α = fun _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    ∑ α ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        a_const α.val y * coordMultiDeriv α.val f y =
      ∑ α ∈ multiIndicesEq (d + 1) (2 * m), c α * coordMultiDeriv α f y := by
  rw [Finset.sum_attach (multiIndicesLe (d + 1) (2 * m))
    (fun α ↦ a_const α y * coordMultiDeriv α f y)]
  have hsub : multiIndicesEq (d + 1) (2 * m) ⊆ multiIndicesLe (d + 1) (2 * m) :=
    fun α hα ↦ mem_multiIndicesLe.2 (mem_multiIndicesEq.1 hα).le
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun α hα ↦ by
      rw [ha_eq α]; simp [mem_multiIndicesEq.1 hα]
  · intro α _ hnot
    have hne : MultiIndex.degree α ≠ 2 * m := fun h ↦ hnot (mem_multiIndicesEq.2 h)
    rw [ha_eq α]; simp [hne]

private lemma wholeSpace_preResolventSchwartz_ode_ae {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ)
    (a_const : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (ha_eq : ∀ α : MultiIndex (d + 1),
      a_const α = fun _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
    (φ : 𝓓(halfSpaceOpen d, ℂ)) :
    ∀ᵐ y ∂(volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))),
      (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        a_const α.val y *
          coordMultiDeriv α.val (preResolventSchwartz (m := m) c μ φ : _ → ℂ) y +
        (μ : ℂ) ^ (2 * m) * preResolventSchwartz (m := m) c μ φ y = φ y := by
  let Ω := halfSpaceOpen d
  let Ωtop : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⊤
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let νtop := volume.restrict (Ωtop : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let v := preResolventSchwartz (m := m) c μ φ
  let φ_S := halfSpaceTestToSchwartz φ
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) = νtop := by
    simp [νtop, Ωtop]
  let φ_top := castLpₗᵢ (𝕜 := ℂ) hvol (φ_S.toLp p volume)
  let V := wholeSpaceConstResolvent (Nat.succ_pos d) hm hp1 hp_top c hc hμ φ_top
  have ha_top : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a_const α) ⊤ νtop := fun α _ ↦ by
    rw [ha_eq α]; exact memLp_top_const _
  have hV_sol := ellipticOpLpL_wholeSpaceConstResolvent_add_smul (Nat.succ_pos d) hm hp1 hp_top
    c hc hμ a_const ha_eq ha_top φ_top
  have hV_ae : (ComplexWkp.toLp V : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[νtop] (v : _ → ℂ) :=
    toLp_wholeSpaceConstResolvent_schwartz_ae (Nat.succ_pos d) hm hp1 hp_top c hc hμ φ_S
  have hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))) ⊆
      (Ωtop : Set (EuclideanSpace ℝ (Fin (d + 1)))) := Set.subset_univ _
  have hV_deriv : ∀ᵐ y ∂ν, ∀ α : {α // α ∈ multiIndicesLe (d + 1) (2 * m)},
      (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) V : _ → ℂ) y =
        coordMultiDeriv α.val (v : _ → ℂ) y :=
    ae_all_iff.2 fun α ↦
      ae_restrict_of_ae_restrict_of_subset hΩ_sub
        (weakMultiDeriv_contDiff_compat α.val (mem_multiIndicesLe.1 α.property) V
          ((v.smooth ((2 * m : ℕ) : ℕ∞)).contDiffOn) hV_ae)
  have h1 := ae_restrict_of_ae_restrict_of_subset hΩ_sub
    (Lp.coeFn_add (ellipticOpLpL Ωtop p m a_const ha_top V)
      (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp V))
  have h2 := ae_restrict_of_ae_restrict_of_subset hΩ_sub
    (Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp V))
  have h3 := ae_restrict_of_ae_restrict_of_subset hΩ_sub
    (coeFn_ellipticOpLpL_ae Ωtop p m a_const ha_top V)
  have h4 : (ComplexWkp.toLp V : _ → ℂ) =ᵐ[ν] (v : _ → ℂ) :=
    ae_restrict_of_ae_restrict_of_subset hΩ_sub hV_ae
  have h5 : (φ_top : _ → ℂ) =ᵐ[ν] (φ : _ → ℂ) := by
    have hcoe : (φ_top : _ → ℂ) =ᵐ[νtop] (φ_S : _ → ℂ) := by
      have hs : ((φ_S.toLp p volume : Lp ℂ p volume) : _ → ℂ) =ᵐ[νtop] (φ_S : _ → ℂ) := by
        simpa only [νtop, Ωtop, Opens.coe_top, Measure.restrict_univ] using
          SchwartzMap.coeFn_toLp φ_S (zero_lt_one.trans hp1).ne' volume
      filter_upwards [hs] with y hy; rw [coeFn_castLpₗᵢ, hy]
    exact (ae_restrict_of_ae_restrict_of_subset hΩ_sub hcoe).mono
      fun y hy ↦ by simpa [φ_S, halfSpaceTestToSchwartz_apply] using hy
  filter_upwards [h1, h2, h3, h4, h5, hV_deriv] with y hy1 hy2 hy3 hy4 hy5 hy6
  rw [hV_sol] at hy1
  rw [← hy5, hy1, Pi.add_apply, hy2, Pi.smul_apply, smul_eq_mul, hy3, hy4]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun α _ ↦ by rw [hy6 α]

private lemma weakMultiDeriv_preResolventDirichlet_ae {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ) (φ : 𝓓(halfSpaceOpen d, ℂ)) :
    ∀ᵐ y ∂(volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))),
      ∀ α : {α // α ∈ multiIndicesLe (d + 1) (2 * m)},
        (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property)
          (preResolventDirichletFun hm hp1 hp_top c hc hμ φ).val : _ → ℂ) y =
          coordMultiDeriv α.val (preResolventSchwartz (m := m) c μ φ : _ → ℂ) y -
            coordMultiDeriv α.val
              (poissonCorrector hm (isStronglyEllipticOn_of_const hc) μ
                (preResolventSchwartz (m := m) c μ φ)) y := by
  refine ae_all_iff.2 fun α ↦ ?_
  filter_upwards [weakMultiDeriv_contDiff_compat α.val (mem_multiIndicesLe.1 α.property)
      (preResolventDirichletFun hm hp1 hp_top c hc hμ φ).val
      (contDiffOn_preResolventFun hm c hc hμ φ (2 * m))
      (toLp_preResolventDirichletFun_ae hm hp1 hp_top c hc hμ φ),
    ae_restrict_mem (halfSpaceOpen d).isOpen.measurableSet] with y hy1 hy2
  rw [hy1]
  exact coordMultiDeriv_sub α.val
    (((preResolventSchwartz (m := m) c μ φ).smooth (MultiIndex.degree α.val)).contDiffAt)
    ((contDiffOn_poissonCorrector hm (isStronglyEllipticOn_of_const hc) hμ
      (preResolventSchwartz (m := m) c μ φ) (MultiIndex.degree α.val)).contDiffAt
      ((halfSpaceOpen d).isOpen.mem_nhds hy2))

private lemma ellipticOpLpL_preResolventDirichlet_add_smul {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ)
    (a_const : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (ha_eq : ∀ α : MultiIndex (d + 1),
      a_const α = fun _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
    (ha_const : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a_const α) ⊤
        (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (φ : 𝓓(halfSpaceOpen d, ℂ)) :
    ellipticOpLpL (halfSpaceOpen d) p m a_const ha_const
        (preResolventDirichletFun hm hp1 hp_top c hc hμ φ).val +
      ((μ : ℂ) ^ (2 * m)) •
        ComplexWkp.toLp (preResolventDirichletFun hm hp1 hp_top c hc hμ φ).val =
      halfSpaceTestToLp d p φ := by
  let Ω := halfSpaceOpen d
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let U := (preResolventDirichletFun hm hp1 hp_top c hc hμ φ).val
  let v := preResolventSchwartz (m := m) c μ φ
  let w := poissonCorrector hm (isStronglyEllipticOn_of_const hc) μ v
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (ellipticOpLpL Ω p m a_const ha_const U)
      (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp U),
    Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp U),
    coeFn_ellipticOpLpL_ae Ω p m a_const ha_const U,
    toLp_preResolventDirichletFun_ae hm hp1 hp_top c hc hμ φ,
    weakMultiDeriv_preResolventDirichlet_ae hm hp1 hp_top c hc hμ φ,
    wholeSpace_preResolventSchwartz_ode_ae hm hp1 hp_top c hc hμ a_const ha_eq φ,
    coeFn_halfSpaceTestToLp_ae (p := p) φ,
    ae_restrict_mem Ω.isOpen.measurableSet] with y ha hs hop hto hd hv hφ hy
  change ((ellipticOpLpL Ω p m a_const ha_const U +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp U : Lp ℂ p ν) : _ → ℂ) y =
    (halfSpaceTestToLp d p φ : _ → ℂ) y
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hop, hto, hφ]
  have hsum : ∑ α ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        a_const α.val y * (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) U : _ → ℂ) y =
      ∑ α ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        a_const α.val y * coordMultiDeriv α.val (v : _ → ℂ) y -
      ∑ α ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        a_const α.val y * coordMultiDeriv α.val w y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hd α, mul_sub]
  have hw_ode : (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        a_const α.val y * coordMultiDeriv α.val w y + (μ : ℂ) ^ (2 * m) * w y = 0 := by
    rw [sum_a_const_mul_coordMultiDeriv c a_const ha_eq w y]
    exact poissonCorrector_ode_zero hm (isStronglyEllipticOn_of_const hc) hμ v hy
  have hsplit : (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        a_const α.val y * (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) U : _ → ℂ) y +
      (μ : ℂ) ^ (2 * m) * preResolventFun hm c hc μ φ y =
      ((-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        a_const α.val y * coordMultiDeriv α.val (v : _ → ℂ) y + (μ : ℂ) ^ (2 * m) * v y) -
      ((-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        a_const α.val y * coordMultiDeriv α.val w y + (μ : ℂ) ^ (2 * m) * w y) := by
    rw [hsum]; dsimp only [preResolventFun]; ring
  rw [hsplit, hv, hw_ode, sub_zero]

/-- Right-inverse identity: `(L_0 + μ^{2m} I) (halfSpaceConstResolvent ... f) = f` on
`L^p(halfSpaceOpen d; ℂ)`. -/
theorem ellipticOpLpL_halfSpaceConstResolvent_add_smul {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ)
    (a_const : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (ha_eq : ∀ α : MultiIndex (d + 1),
      a_const α = fun _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
    (ha_const : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a_const α) ⊤
        (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (f : Lp ℂ p (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    ellipticOpLpL (halfSpaceOpen d) p m a_const ha_const
        (halfSpaceConstResolvent hm hp1 hp_top c hc hμ f).val +
      ((μ : ℂ) ^ (2 * m)) •
        ComplexWkp.toLp (halfSpaceConstResolvent hm hp1 hp_top c hc hμ f).val = f := by
  let Ω := halfSpaceOpen d
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let R := halfSpaceConstResolvent hm hp1 hp_top c hc hμ
  let T : Lp ℂ p ν → Lp ℂ p ν := fun g ↦
    ellipticOpLpL Ω p m a_const ha_const (R g).val +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R g).val
  have hT_cont : Continuous T :=
    ((ellipticOpLpL Ω p m a_const ha_const).continuous.comp
      (continuous_subtypeVal.comp R.continuous)).add
      ((continuous_const_smul ((μ : ℂ) ^ (2 * m))).comp
        (ComplexWkp.toLp.continuous.comp (continuous_subtypeVal.comp R.continuous)))
  have htest : ∀ φ : 𝓓(Ω, ℂ), T (halfSpaceTestToLp d p φ) = halfSpaceTestToLp d p φ := fun φ ↦ by
    dsimp only [T, R]
    rw [halfSpaceConstResolvent_testToLp]
    exact ellipticOpLpL_preResolventDirichlet_add_smul hm hp1 hp_top c hc hμ a_const ha_eq ha_const
      φ
  exact congrFun ((denseRange_halfSpaceTestToLp hp_top).equalizer hT_cont continuous_id
    (funext htest)) f

private lemma one_lt_conjExponent_and_ne_top_hs {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    1 < p.conjExponent ∧ p.conjExponent ≠ ⊤ := by
  have hpp' := ENNReal.HolderConjugate.conjExponent hp1.le
  rw [hpp'.conj_eq]
  refine ⟨ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_pos.2
    (ENNReal.sub_ne_top hp_top)).ne', ?_⟩
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hp1).ne'⟩

private lemma integral_toLp_mul_eq_zero_of_symm_sol {d m : ℕ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (c : MultiIndex (d + 1) → ℂ)
    (a_const : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (ha_eq : ∀ α : MultiIndex (d + 1),
      a_const α = fun _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
    (ha_const : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a_const α) ⊤
        (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (μ : ℝ)
    (h : dirichletDomainSubmodule volume (halfSpaceOpen d) p m)
    (hLh : ellipticOpLpL (halfSpaceOpen d) p m a_const ha_const h.val +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp h.val = 0)
    (ϕ : dirichletDomainSubmodule volume (halfSpaceOpen d) q m)
    (f : Lp ℂ q (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hϕ_sol : ellipticOpLpL (halfSpaceOpen d) q m a_const ha_const ϕ.val +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp ϕ.val = f) :
    ∫ x in (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      (ComplexWkp.toLp h.val : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x *
        (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x = 0 := by
  have hsymm := integral_ellipticOpLpL_dirichlet_halfSpace_symm (p := p) (q := q)
    c a_const ha_eq ha_const ha_const μ h ϕ
  rw [← hϕ_sol, hsymm, hLh]
  have hae0 : ∀ᵐ x ∂(volume.restrict
      (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))),
      ((0 : Lp ℂ p (volume.restrict
        (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))) : _ → ℂ) x *
        (ComplexWkp.toLp ϕ.val : _ → ℂ) x = 0 := by
    filter_upwards [Lp.coeFn_zero ℂ p
      (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae hae0, integral_zero]

private lemma integral_test_smul_toLp_eq_zero_of_ellipticOpLpL_eq_zero {d m : ℕ} (hm : 1 ≤ m)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hq1 : 1 < q) (hq_top : q ≠ ⊤) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ)
    (a_const : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (ha_eq : ∀ α : MultiIndex (d + 1),
      a_const α = fun _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
    (ha_const : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a_const α) ⊤
        (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (h : dirichletDomainSubmodule volume (halfSpaceOpen d) p m)
    (hLh : ellipticOpLpL (halfSpaceOpen d) p m a_const ha_const h.val +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp h.val = 0)
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg_cd : ContDiff ℝ ∞ g) (hg_cpt : HasCompactSupport g)
    (hg_supp : tsupport g ⊆ (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∫ x, g x • (ComplexWkp.toLp h.val : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x = 0 := by
  let ψ_r : 𝓓(halfSpaceOpen d, ℝ) := ⟨g, hg_cd, hg_cpt, hg_supp⟩
  let ψ : 𝓓(halfSpaceOpen d, ℂ) := TestFunction.postcompCLM Complex.ofRealCLM ψ_r
  have hzero_set := integral_toLp_mul_eq_zero_of_symm_sol c a_const ha_eq ha_const μ h hLh
    (halfSpaceConstResolvent hm hq1 hq_top c hc hμ (halfSpaceTestToLp d q ψ))
    (halfSpaceTestToLp d q ψ)
    (ellipticOpLpL_halfSpaceConstResolvent_add_smul hm hq1 hq_top c hc hμ a_const ha_eq ha_const
      (halfSpaceTestToLp d q ψ))
  have hset : ∫ x, g x • (ComplexWkp.toLp h.val : _ → ℂ) x =
      ∫ x in (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        (ComplexWkp.toLp h.val : _ → ℂ) x * (halfSpaceTestToLp d q ψ : _ → ℂ) x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae ((coeFn_halfSpaceTestToLp_ae (p := q) ψ).mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, show (ψ : _ → ℂ) x = (g x : ℂ) from rfl, Complex.real_smul, mul_comm]
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hg_supp hmem), zero_smul]
  rw [hset, hzero_set]

/-- Left-inverse identity: `halfSpaceConstResolvent ... ((L_0 + μ^{2m} I) u) = u` for every
`u ∈ dirichletDomainSubmodule volume (halfSpaceOpen d) p m`. -/
theorem halfSpaceConstResolvent_ellipticOpLpL_add_smul {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticConst m c) {μ : ℝ} (hμ : 0 < μ)
    (a_const : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (ha_eq : ∀ α : MultiIndex (d + 1),
      a_const α = fun _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
    (ha_const : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a_const α) ⊤
        (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (u : dirichletDomainSubmodule volume (halfSpaceOpen d) p m) :
    halfSpaceConstResolvent hm hp1 hp_top c hc hμ
        (ellipticOpLpL (halfSpaceOpen d) p m a_const ha_const u.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u := by
  let L_p : ComplexWkp volume (halfSpaceOpen d) p (2 * m) →L[ℂ]
      Lp ℂ p (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    ellipticOpLpL (halfSpaceOpen d) p m a_const ha_const + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp
  let h : dirichletDomainSubmodule volume (halfSpaceOpen d) p m :=
    u - halfSpaceConstResolvent hm hp1 hp_top c hc hμ (L_p u.val)
  have hLh : ellipticOpLpL (halfSpaceOpen d) p m a_const ha_const h.val +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp h.val = 0 := by
    change L_p h.val = 0
    have hsub : h.val =
        u.val - (halfSpaceConstResolvent hm hp1 hp_top c hc hμ (L_p u.val)).val := rfl
    rw [hsub, map_sub]
    have hright : L_p (halfSpaceConstResolvent hm hp1 hp_top c hc hμ (L_p u.val)).val = L_p u.val :=
      ellipticOpLpL_halfSpaceConstResolvent_add_smul hm hp1 hp_top c hc hμ a_const ha_eq ha_const
        (L_p u.val)
    rw [hright, sub_self]
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp1.le
  obtain ⟨hq1, hq_top⟩ := one_lt_conjExponent_and_ne_top_hs hp1 hp_top
  have : Fact (1 ≤ p.conjExponent) := ⟨hq1.le⟩
  have hzero_test : ∀ g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
      ContDiff ℝ ∞ g → HasCompactSupport g →
        tsupport g ⊆ (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))) →
        ∫ x, g x • (ComplexWkp.toLp h.val : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x = 0 :=
    fun g hg_cd hg_cpt hg_supp ↦
      integral_test_smul_toLp_eq_zero_of_ellipticOpLpL_eq_zero hm hq1 hq_top c hc hμ a_const ha_eq
        ha_const h hLh g hg_cd hg_cpt hg_supp
  have hloc : LocallyIntegrableOn (ComplexWkp.toLp h.val : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
      (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))) volume :=
    Lp.locallyIntegrableOn (ComplexWkp.toLp h.val) (by exact_mod_cast hp1.le)
  have hzero_ae : ∀ᵐ x ∂(volume.restrict
      (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))),
      (ComplexWkp.toLp h.val : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x = 0 := by
    rw [ae_restrict_iff' (halfSpaceOpen d).isOpen.measurableSet]
    exact (halfSpaceOpen d).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hzero_test
  have h_zero : h = 0 := by
    apply Subtype.ext
    apply ComplexWkp.toLp_injective
    rw [Submodule.coe_zero, map_zero]
    apply Lp.ext
    filter_upwards [hzero_ae,
      Lp.coeFn_zero ℂ p (volume.restrict
        (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1)))))] with x h1 h2
    rw [h1, h2]; rfl
  exact (sub_eq_zero.1 h_zero).symm

end HigherOrderElliptic

end
