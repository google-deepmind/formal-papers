/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
public import PaperLib.Analysis.Sobolev.SubcriticalTrace.Frontier

import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean $\mathbb{R}^m$ Subcritical Sobolev & Trace Operators, Coercivity, and Witnesses

Under standard Lean axioms, this module transports the Rellich--Kondrachov compactness,
$L^p$ boundary trace, and subcritical $L^q$ boundary trace operators to bounded Lipschitz domains
$\Omega \subset \mathbb{R}^m$ via `TauCeti.PDE.euclideanSplitEquiv`, establishes Peetre
compact-error coercivity inequalities in $W^{1,p}(\Omega)$, and verifies non-vacuity and sharpness
on the two-dimensional unit ball `TauCeti.PDE.unitBallR2`.

## Main declarations

* `TauCeti.PDE.w1pToW1pOfLe`, `TauCeti.PDE.w1pToW1pOfLe_def`,
  `TauCeti.PDE.value_w1pToW1pOfLe_ae`, `TauCeti.PDE.gradient_w1pToW1pOfLe_ae`,
  `TauCeti.PDE.injective_w1pToW1pOfLe`: continuous inclusion $W^{1,q}(\Omega) \to_L W^{1,p}(\Omega)$
  for $p \le q$ on bounded open sets in $\mathbb{R}^m$.
* `TauCeti.PDE.isCompactOperator_valueL`, `TauCeti.PDE.isCompactOperator_valueL_of_le`:
  Rellich--Kondrachov compactness on bounded Euclidean Lipschitz domains.
* `TauCeti.PDE.constantW1p`, `TauCeti.PDE.constantW1p_def`, `TauCeti.PDE.value_constantW1p_ae`,
  `TauCeti.PDE.gradient_constantW1p`, `TauCeti.PDE.constantW1p_ne_zero`: constant functions in
  $W^{1,p}(\Omega, m)$.
* `TauCeti.PDE.euclideanFrontierTraceLp`,
  `TauCeti.PDE.euclideanFrontierTraceLp_ae_eq_of_continuousOn`,
  `TauCeti.PDE.mem_w1p0Submodule_iff_euclideanFrontierTraceLp_eq_zero`,
  `TauCeti.PDE.isCompactOperator_euclideanFrontierTraceLp`,
  `TauCeti.PDE.euclideanSubcriticalFrontierTraceL`,
  `TauCeti.PDE.euclideanSubcriticalFrontierTraceL_ae_eq_frontierTraceLp`,
  `TauCeti.PDE.euclideanSubcriticalFrontierTraceL_ae_eq_of_continuousOn`,
  `TauCeti.PDE.isCompactOperator_euclideanSubcriticalFrontierTraceL`: Euclidean $L^p$ and
  subcritical $L^q$ boundary traces and trace compactness on bounded Euclidean Lipschitz domains.
* `TauCeti.PDE.exists_pos_mul_norm_w1p_le_of_ker`,
  `TauCeti.PDE.exists_pos_mul_norm_w1p_le_norm_gradient_add_weighted_value`,
  `TauCeti.PDE.exists_pos_mul_norm_w1p_le_norm_gradient_add_subcriticalFrontierTrace`: Peetre
  compact-error and trace coercivity estimates in $W^{1,p}(\Omega)$.
* `TauCeti.PDE.isBoundedLipschitzDomain_unitBallR2`,
  `TauCeti.PDE.not_subcritical_exponent_unitBallR2`: non-degenerate domain and sharpness witnesses
  on `TauCeti.PDE.unitBallR2`.

## References

* Emer Lopera, Nsoki Mavinga, Diana Sanchez, *Nonresonance for problems involving
  $(p,q)$-Laplacian equations with nonlinear perturbations*, arXiv:2507.08229 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal

namespace TauCeti.PDE

private lemma pos_dim_of_isBoundedLipschitzDomain {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsBoundedLipschitzDomain Ω) : 0 < m := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, _, _, hL⟩
  exact (hasLipschitzBoundary_iff.mp hL).1

private lemma isLipschitzDomain_of_isBoundedLipschitzDomain {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsBoundedLipschitzDomain Ω) :
    Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin (m - 1))) := by
  have hm := pos_dim_of_isBoundedLipschitzDomain hΩ
  have hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm
  exact (Set.isLipschitzDomain_image_linearIsometryEquiv_iff (euclideanSplitEquiv hm)).1
    hLD.choose_spec.1.isLipschitzDomain

private def splitOpens {m : ℕ} (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) :=
  ⟨euclideanSplitEquiv hm '' (Ω : Set (EuclideanSpace ℝ (Fin m))),
    (euclideanSplitEquiv hm).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private lemma splitOpens_eq_preimage {m : ℕ} (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    (splitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) =
      (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
  (euclideanSplitEquiv hm).toEquiv.image_eq_preimage_symm _

private lemma measurePreserving_euclideanSplitEquiv_surface {m : ℕ} (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    MeasurePreserving (euclideanSplitEquiv hm)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))))
      ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))).restrict
        (frontier (splitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))))) := by
  have hmp_all : MeasurePreserving (euclideanSplitEquiv hm)
      (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m)))
      (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) := by
    refine ⟨(euclideanSplitEquiv hm).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (euclideanSplitEquiv hm).continuous.measurable hs,
      finrank_euclideanSpace_fin]
    have hpre : euclideanSplitEquiv hm ⁻¹' s = (euclideanSplitEquiv hm).symm '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨euclideanSplitEquiv hm x, hx, (euclideanSplitEquiv hm).symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by
          rw [← hyx, Set.mem_preimage, (euclideanSplitEquiv hm).apply_symm_apply]; exact hy⟩
    rw [hpre]
    exact (euclideanSplitEquiv hm).symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : (euclideanSplitEquiv hm) ⁻¹'
      frontier (splitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    change (euclideanSplitEquiv hm) ⁻¹'
        frontier ((euclideanSplitEquiv hm).toHomeomorph '' (Ω : Set (EuclideanSpace ℝ (Fin m)))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin m)))
    rw [← (euclideanSplitEquiv hm).toHomeomorph.image_frontier]
    exact (euclideanSplitEquiv hm).injective.preimage_image _
  rw [euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

private def splitPullL {m : ℕ} (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    W1p volume Ω p →L[ℝ] W1p volume (splitOpens hm Ω) p :=
  W1p.compAffineIsometryEquivL (p := p)
    (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm (splitOpens_eq_preimage hm Ω)

private def splitBackSurfaceL {m : ℕ} (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] :
      Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))).restrict
      (frontier (splitOpens hm Ω :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))))) →L[ℝ]
      Lp ℝ q (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := q) ℝ (euclideanSplitEquiv hm)
    (measurePreserving_euclideanSplitEquiv_surface hm Ω)).toContinuousLinearMap

private lemma splitBackSurfaceL_ae {m : ℕ} (hm : 0 < m) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp ℝ q ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] :
      Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))).restrict
      (frontier (splitOpens hm Ω :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))))))) :
    (splitBackSurfaceL hm Ω q f : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ f (euclideanSplitEquiv hm x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_euclideanSplitEquiv_surface hm Ω)

private lemma split_subcritical_hsub {m : ℕ} (hm : 0 < m) {p q : ℝ≥0∞}
    (hsub : (m : ℝ≥0∞) * p⁻¹ < ((m - 1 : ℕ) : ℝ≥0∞) * q⁻¹ + 1) :
    (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) : ℝ≥0∞) * p⁻¹ <
      (finrank ℝ (EuclideanSpace ℝ (Fin (m - 1))) : ℝ≥0∞) * q⁻¹ + 1 := by
  have hfin1 : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) = m :=
    (euclideanSplitEquiv hm).toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin
  have hfin2 : finrank ℝ (EuclideanSpace ℝ (Fin (m - 1))) = m - 1 := finrank_euclideanSpace_fin
  rwa [hfin1, hfin2]

section EuclideanSobolev

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Continuous linear inclusion `W^{1,q}(Ω) →L[ℝ] W^{1,p}(Ω)` for `p ≤ q` on a bounded open set
`Ω ⊆ ℝ^m`. -/
@[expose]
def w1pToW1pOfLe [Fact (1 ≤ q)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hpq : p ≤ q) :
    W1p volume Ω q →L[ℝ] W1p volume Ω p :=
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  W1p.ofExponentLEL hpq

theorem w1pToW1pOfLe_def [Fact (1 ≤ q)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hpq : p ≤ q)
    (u : W1p volume Ω q) :
    w1pToW1pOfLe hΩ hpq u =
      (let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
        isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
      W1p.ofExponentLE hpq u) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  exact W1p.ofExponentLEL_apply hpq u

theorem value_w1pToW1pOfLe_ae [Fact (1 ≤ q)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hpq : p ≤ q)
    (u : W1p volume Ω q) :
    W1p.value (w1pToW1pOfLe hΩ hpq u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      W1p.value u := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  rw [w1pToW1pOfLe_def hΩ hpq u]
  exact (W1p.coeFn_value_ofExponentLE hpq u).eventuallyEq

theorem gradient_w1pToW1pOfLe_ae [Fact (1 ≤ q)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hpq : p ≤ q)
    (u : W1p volume Ω q) :
    W1p.gradient (w1pToW1pOfLe hΩ hpq u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      W1p.gradient u := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  rw [w1pToW1pOfLe_def hΩ hpq u]
  exact (W1p.coeFn_gradient_ofExponentLE hpq u).eventuallyEq

theorem injective_w1pToW1pOfLe [Fact (1 ≤ q)]
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hpq : p ≤ q) :
    Function.Injective (w1pToW1pOfLe (Ω := Ω) (p := p) (q := q) hΩ hpq) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  exact W1p.ofExponentLEL_injective hpq

/-- **Rellich--Kondrachov compactness on bounded Euclidean Lipschitz domains.** -/
theorem isCompactOperator_valueL
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := p)) :=
  W1p.isCompactOperator_value_of_isLipschitzDomain
    (isLipschitzDomain_of_isBoundedLipschitzDomain hΩ)
    (isBoundedLipschitzDomain_iff.mp hΩ).1

/-- **Compactness of the `L^p` value map composed with `w1pToW1pOfLe`.** -/
theorem isCompactOperator_valueL_of_le [Fact (1 ≤ q)]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hpq : p ≤ q) :
    IsCompactOperator
      ((W1p.value (mu := volume) (Omega := Ω) (p := p)).comp
        (w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hpq)) :=
  (isCompactOperator_valueL hΩ).comp_clm
    (w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hpq)

end EuclideanSobolev

section ConstW1p

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The constant function `c` viewed as an element of `W^{1,p}(Ω, m)` on a bounded open set `Ω`. -/
def constantW1p (Ω : Opens E) (hb : IsBounded (Ω : Set E)) (c : ℝ) : W1p m Ω p :=
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  W1p.const (mu := m) (Omega := Ω) (p := p) c

/-- Definitional unfolding of `constantW1p`. -/
theorem constantW1p_def (Ω : Opens E) (hb : IsBounded (Ω : Set E)) (c : ℝ) :
    constantW1p (m := m) (p := p) Ω hb c =
      have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
        isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
      W1p.const (mu := m) (Omega := Ω) (p := p) c := by
  dsimp [constantW1p]

/-- Almost-everywhere value of `constantW1p`. -/
theorem value_constantW1p_ae (Ω : Opens E) (hb : IsBounded (Ω : Set E)) (c : ℝ) :
    W1p.value (constantW1p (m := m) (p := p) Ω hb c) =ᵐ[m.restrict (Ω : Set E)] fun _ ↦ c := by
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  rw [constantW1p_def]
  exact W1p.value_const_ae c

/-- The weak gradient of `constantW1p` vanishes identically. -/
@[simp]
theorem gradient_constantW1p (Ω : Opens E) (hb : IsBounded (Ω : Set E)) (c : ℝ) :
    W1p.gradient (constantW1p (m := m) (p := p) Ω hb c) = 0 := by
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  rw [constantW1p_def]
  exact W1p.gradient_const c

/-- A nonzero constant function `constantW1p Ω hb c` on a nonempty open set `Ω` is nonzero. -/
theorem constantW1p_ne_zero (Ω : Opens E) (hb : IsBounded (Ω : Set E))
    (hne : (Ω : Set E).Nonempty) {c : ℝ} (hc : c ≠ 0) :
    constantW1p (m := m) (p := p) Ω hb c ≠ 0 := by
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  intro h0
  apply W1p.value_const_ne_zero (mu := m) (Omega := Ω) (p := p) hne hc
  rw [← constantW1p_def Ω hb c, h0, map_zero]

end ConstW1p

section EuclideanFrontierTrace

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Canonical Euclidean $L^p$ boundary trace `W^{1,p}(Ω) →L[ℝ] L^p(∂Ω, σ_∂)` on a bounded
Lipschitz domain `Ω ⊆ ℝ^m` (`1 ≤ p < ∞`). -/
def euclideanFrontierTraceLp
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hp : p ≠ (∞ : ℝ≥0∞)) :
    W1p volume Ω p →L[ℝ]
      Lp ℝ p (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  let hm := pos_dim_of_isBoundedLipschitzDomain hΩ
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm
  let tr' := W1p.frontierTrace (Ω := splitOpens hm Ω) (p := p) hp
    hLD.choose_spec.1 hLD.choose_spec.2
  (splitBackSurfaceL hm Ω p).comp (tr'.comp (splitPullL hm Ω p))

theorem euclideanFrontierTraceLp_ae_eq_of_continuousOn
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hp : p ≠ (∞ : ℝ≥0∞)) {u : W1p volume Ω p} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] f) :
    euclideanFrontierTraceLp hΩ hp u =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] f := by
  let hm := pos_dim_of_isBoundedLipschitzDomain hΩ
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm
  let hmp := measurePreserving_euclideanSplitEquiv_surface hm Ω
  let u' := splitPullL hm Ω p u
  have hsymm : ∀ x, e.symm (euclideanSplitEquiv hm x) = x := fun x ↦ e.symm_apply_apply x
  have hcl : MapsTo e.symm
      (closure (splitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin m)))) := fun y hy ↦ by
    change y ∈ closure ((euclideanSplitEquiv hm).toHomeomorph '' (Ω : Set _)) at hy
    rw [← (euclideanSplitEquiv hm).toHomeomorph.image_closure] at hy
    rcases hy with ⟨x, hx, rfl⟩
    change e.symm (euclideanSplitEquiv hm x) ∈ _
    rwa [hsymm x]
  have hmp_vol : MeasurePreserving e.symm
      (volume.restrict (splitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
    have h1 := (euclideanSplitEquiv hm).symm.measurePreserving.restrict_preimage
      Ω.isOpen.measurableSet
    have heq_set : (splitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) =
        (euclideanSplitEquiv hm).symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
      splitOpens_eq_preimage hm Ω
    rw [heq_set]
    exact h1
  have hu' : W1p.value u' =ᵐ[volume.restrict (splitOpens hm Ω : Set _)] fun y ↦ f (e.symm y) :=
    (W1p.value_compAffineIsometryEquivL_ae e.symm (splitOpens_eq_preimage hm Ω) u).trans
      (hmp_vol.quasiMeasurePreserving.ae hu)
  have htr' := W1p.frontierTrace_ae_eq_of_continuousOn (Ω := splitOpens hm Ω) (p := p) hp
    hLD.choose_spec.1 hLD.choose_spec.2 (hf.comp e.symm.continuous.continuousOn hcl) hu'
  filter_upwards [splitBackSurfaceL_ae hm Ω p
      (W1p.frontierTrace (Ω := splitOpens hm Ω) (p := p) hp
        hLD.choose_spec.1 hLD.choose_spec.2 u'),
    hmp.quasiMeasurePreserving.ae htr'] with x hx1 hx2
  change (splitBackSurfaceL hm Ω p
    (W1p.frontierTrace (Ω := splitOpens hm Ω) (p := p) hp
      hLD.choose_spec.1 hLD.choose_spec.2 u') : EuclideanSpace ℝ (Fin m) → ℝ) x = f x
  rw [hx1, hx2, Function.comp_apply, hsymm x]

theorem mem_w1p0Submodule_iff_euclideanFrontierTraceLp_eq_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hp : p ≠ (∞ : ℝ≥0∞)) (u : W1p volume Ω p) :
    u ∈ w1p0Submodule volume Ω p ↔ euclideanFrontierTraceLp hΩ hp u = 0 := by
  have hm := pos_dim_of_isBoundedLipschitzDomain hΩ
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  have hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm
  have hdef : euclideanFrontierTraceLp hΩ hp u =
      splitBackSurfaceL hm Ω p (W1p.frontierTrace (Ω := splitOpens hm Ω) (p := p) hp
        hLD.choose_spec.1 hLD.choose_spec.2
        (W1p.compAffineIsometryEquivL e.symm (splitOpens_eq_preimage hm Ω) u)) := rfl
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero
    (Ω := splitOpens hm Ω) (p := p) hp
    hLD.choose_spec.1 hLD.choose_spec.2 e (splitOpens_eq_preimage hm Ω) u, hdef]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ by
    have h0 : (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hm)
        (measurePreserving_euclideanSplitEquiv_surface hm Ω))
        (W1p.frontierTrace (Ω := splitOpens hm Ω) (p := p) hp
          hLD.choose_spec.1 hLD.choose_spec.2
          (W1p.compAffineIsometryEquivL e.symm (splitOpens_eq_preimage hm Ω) u)) = 0 := h
    exact (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hm)
      (measurePreserving_euclideanSplitEquiv_surface hm Ω)).isometry.injective
      (h0.trans (map_zero _).symm)⟩

theorem isCompactOperator_euclideanFrontierTraceLp
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) :
    IsCompactOperator (euclideanFrontierTraceLp hΩ hp) := by
  have hm := pos_dim_of_isBoundedLipschitzDomain hΩ
  have hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm
  exact ((W1p.isCompactOperator_frontierTrace_of_one_lt (Ω := splitOpens hm Ω) hp1 hp
    hLD.choose_spec.1 hLD.choose_spec.2).comp_clm (splitPullL hm Ω p)).clm_comp
    (splitBackSurfaceL hm Ω p)

/-- **Euclidean subcritical boundary trace operator** `W^{1,p}(Ω) →L[ℝ] L^q(∂Ω, σ_∂)` on a
bounded Lipschitz domain `Ω ⊆ ℝ^m` (`1 < p < ∞`, `1 ≤ q < ∞`, `m p⁻¹ < (m - 1) q⁻¹ + 1`). -/
def euclideanSubcriticalFrontierTraceL
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    (hsub : (m : ℝ≥0∞) * p⁻¹ < ((m - 1 : ℕ) : ℝ≥0∞) * q⁻¹ + 1) :
    W1p volume Ω p →L[ℝ]
      Lp ℝ q (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  let hm := pos_dim_of_isBoundedLipschitzDomain hΩ
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm
  let tr' := W1p.subcriticalFrontierTrace (Ω := splitOpens hm Ω) hp1 hp hq
    (split_subcritical_hsub hm hsub) hLD.choose_spec.1 hLD.choose_spec.2
  (splitBackSurfaceL hm Ω q).comp (tr'.comp (splitPullL hm Ω p))

theorem euclideanSubcriticalFrontierTraceL_ae_eq_frontierTraceLp
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    (hsub : (m : ℝ≥0∞) * p⁻¹ < ((m - 1 : ℕ) : ℝ≥0∞) * q⁻¹ + 1)
    (u : W1p volume Ω p) :
    euclideanSubcriticalFrontierTraceL hΩ hp1 hp hq hsub u =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      euclideanFrontierTraceLp hΩ hp u := by
  have hm := pos_dim_of_isBoundedLipschitzDomain hΩ
  have hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm
  have hmp := measurePreserving_euclideanSplitEquiv_surface hm Ω
  have h1 := splitBackSurfaceL_ae hm Ω q
    (W1p.subcriticalFrontierTrace (Ω := splitOpens hm Ω) hp1 hp hq
      (split_subcritical_hsub hm hsub) hLD.choose_spec.1 hLD.choose_spec.2
      (splitPullL hm Ω p u))
  have h2 := hmp.quasiMeasurePreserving.ae
    (W1p.subcriticalFrontierTrace_ae_eq_frontierTrace (Ω := splitOpens hm Ω) hp1 hp hq
      (split_subcritical_hsub hm hsub) hLD.choose_spec.1 hLD.choose_spec.2
      (splitPullL hm Ω p u))
  have h3 := (splitBackSurfaceL_ae hm Ω p
    (W1p.frontierTrace (Ω := splitOpens hm Ω) (p := p) hp
      hLD.choose_spec.1 hLD.choose_spec.2 (splitPullL hm Ω p u))).symm
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (splitBackSurfaceL hm Ω q
    (W1p.subcriticalFrontierTrace (Ω := splitOpens hm Ω) hp1 hp hq
      (split_subcritical_hsub hm hsub) hLD.choose_spec.1 hLD.choose_spec.2
      (splitPullL hm Ω p u)) : EuclideanSpace ℝ (Fin m) → ℝ) x =
    (splitBackSurfaceL hm Ω p
      (W1p.frontierTrace (Ω := splitOpens hm Ω) (p := p) hp
        hLD.choose_spec.1 hLD.choose_spec.2 (splitPullL hm Ω p u)) :
      EuclideanSpace ℝ (Fin m) → ℝ) x
  exact hx1.trans (hx2.trans hx3)

theorem euclideanSubcriticalFrontierTraceL_ae_eq_of_continuousOn
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    (hsub : (m : ℝ≥0∞) * p⁻¹ < ((m - 1 : ℕ) : ℝ≥0∞) * q⁻¹ + 1)
    {u : W1p volume Ω p} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] f) :
    euclideanSubcriticalFrontierTraceL hΩ hp1 hp hq hsub u =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] f :=
  (euclideanSubcriticalFrontierTraceL_ae_eq_frontierTraceLp hΩ hp1 hp hq hsub u).trans
    (euclideanFrontierTraceLp_ae_eq_of_continuousOn hΩ hp hf hu)

theorem isCompactOperator_euclideanSubcriticalFrontierTraceL
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    (hsub : (m : ℝ≥0∞) * p⁻¹ < ((m - 1 : ℕ) : ℝ≥0∞) * q⁻¹ + 1) :
    IsCompactOperator (euclideanSubcriticalFrontierTraceL hΩ hp1 hp hq hsub) := by
  let hm := pos_dim_of_isBoundedLipschitzDomain hΩ
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm
  exact ((W1p.isCompactOperator_subcriticalFrontierTrace (Ω := splitOpens hm Ω) hp1 hp hq
    (split_subcritical_hsub hm hsub) hLD.choose_spec.1 hLD.choose_spec.2).comp_clm
    (splitPullL hm Ω p)).clm_comp (splitBackSurfaceL hm Ω q)

end EuclideanFrontierTrace

section PeetreCoercivity

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Kernel-based Peetre compact-error coercivity in `W^{1,p}(Ω)`.** On a bounded Lipschitz
domain `Ω ⊆ ℝ^m`, if `T : W^{1,p}(Ω) →L[ℝ] F` satisfies `W1p.gradient u = 0 → T u = 0 →
W1p.value u = 0`, then there exists `c > 0` such that
`c ‖u‖_{W^{1,p}(Ω)} ≤ ‖∇u‖_{L^p(Ω)} + ‖T u‖_F` for all `u ∈ W^{1,p}(Ω)`. -/
theorem exists_pos_mul_norm_w1p_le_of_ker
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : W1p volume Ω p →L[ℝ] F)
    (hT : ∀ u : W1p volume Ω p, W1p.gradient u = 0 → T u = 0 → W1p.value u = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : W1p volume Ω p,
      c * ‖u‖ ≤ ‖W1p.gradient u‖ + ‖T u‖ := by
  let P : W1p volume Ω p →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin m)) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) × F :=
    (W1p.gradient (mu := volume) (Omega := Ω) (p := p)).prod T
  have hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := p)) :=
    isCompactOperator_valueL hΩ
  have hbound : ∀ u : W1p volume Ω p, ‖u‖ ≤ 1 * ‖P u‖ + ‖W1p.value u‖ := by
    intro u
    rw [one_mul]
    have h1 := W1p.norm_le_norm_value_add_norm_gradient u
    have h2 : ‖W1p.gradient u‖ ≤ ‖P u‖ := by
      simp [P]
    linarith
  have hdisj : Disjoint P.ker (⊤ : Submodule ℝ (W1p volume Ω p)) := by
    rw [Submodule.disjoint_def]
    intro u hu _
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
    have hgrad : W1p.gradient u = 0 := by
      have h1 : (P u).1 = (0 :
          Lp (EuclideanSpace ℝ (Fin m)) p
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) × F).1 :=
        congrArg Prod.fst hu
      simpa [P] using h1
    have hTu : T u = 0 := congrArg Prod.snd hu
    have hval : W1p.value u = 0 := hT u hgrad hTu
    exact W1p.ext (hval.trans (map_zero _).symm) (hgrad.trans (map_zero _).symm)
  obtain ⟨c, hc, hc_bound⟩ := P.exists_pos_mul_norm_le_of_compact_estimate hK hbound
    isClosed_univ hdisj
  refine ⟨c, hc, fun u ↦ (hc_bound u Submodule.mem_top).trans ?_⟩
  have hP : ‖P u‖ = max ‖(W1p.gradient (mu := volume) (Omega := Ω) (p := p)) u‖ ‖T u‖ := rfl
  rw [hP]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- **Peetre compact-error coercivity in `W^{1,p}(Ω)`.** On a bounded Lipschitz domain
`Ω ⊆ ℝ^m`, if `T : W^{1,p}(Ω) →L[ℝ] F` satisfies `T u = 0 → W1p.value u = 0`, then there exists
`c > 0` such that `c ‖u‖_{W^{1,p}(Ω)} ≤ ‖∇u‖_{L^p(Ω)} + ‖T u‖_F` for all `u ∈ W^{1,p}(Ω)`. -/
theorem exists_pos_mul_norm_w1p_le_norm_gradient_add_weighted_value
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : W1p volume Ω p →L[ℝ] F)
    (hT : ∀ u : W1p volume Ω p, T u = 0 → W1p.value u = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : W1p volume Ω p,
      c * ‖u‖ ≤ ‖W1p.gradient u‖ + ‖T u‖ :=
  exists_pos_mul_norm_w1p_le_of_ker hΩ T fun u _ hTu ↦ hT u hTu

/-- **Trace-coercivity in `W^{1,p}(Ω)`** for the subcritical boundary trace on a preconnected
nonempty bounded Lipschitz domain. -/
theorem exists_pos_mul_norm_w1p_le_norm_gradient_add_subcriticalFrontierTrace
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ (∞ : ℝ≥0∞))
    (hsub : (m : ℝ≥0∞) * p⁻¹ < ((m - 1 : ℕ) : ℝ≥0∞) * q⁻¹ + 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : W1p volume Ω p,
      c * ‖u‖ ≤ ‖W1p.gradient u‖ +
        ‖euclideanSubcriticalFrontierTraceL hΩ hp1 hp hq hsub u‖ := by
  refine exists_pos_mul_norm_w1p_le_of_ker hΩ
    (euclideanSubcriticalFrontierTraceL hΩ hp1 hp hq hsub) fun u hgrad htr ↦ ?_
  obtain ⟨a, ha⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad
  have htr_a := euclideanSubcriticalFrontierTraceL_ae_eq_of_continuousOn hΩ hp1 hp hq hsub
    continuousOn_const ha
  have ha0 : a = 0 := by
    by_contra hne_a
    have h0 : (euclideanSubcriticalFrontierTraceL hΩ hp1 hp hq hsub u :
        EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] fun _ ↦ (0 : ℝ) := by
      rw [htr]
      exact Lp.coeFn_zero ℝ q _
    have hsub_null : frontier (Ω : Set (EuclideanSpace ℝ (Fin m))) ⊆
        {x | (euclideanSubcriticalFrontierTraceL hΩ hp1 hp hq hsub u :
          EuclideanSpace ℝ (Fin m) → ℝ) x ≠ a} ∪
        {x | (euclideanSubcriticalFrontierTraceL hΩ hp1 hp hq hsub u :
          EuclideanSpace ℝ (Fin m) → ℝ) x ≠ 0} := fun x _ ↦ by
      by_cases hx : (euclideanSubcriticalFrontierTraceL hΩ hp1 hp hq hsub u :
          EuclideanSpace ℝ (Fin m) → ℝ) x = a
      · exact Or.inr (by change _ ≠ 0; rw [hx]; exact hne_a)
      · exact Or.inl hx
    have hnull : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin m)))) = 0 :=
      measure_mono_null hsub_null (measure_union_null (ae_iff.1 htr_a) (ae_iff.1 h0))
    exact (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne).ne' hnull
  apply Lp.ext
  filter_upwards [ha, Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))]
    with x hx1 hx2
  rw [hx1, ha0, hx2, Pi.zero_apply]

end PeetreCoercivity

/-! ### Section 4: Non-Degenerate Witnesses on the Two-Dimensional Unit Ball -/

section Witnesses

/-- The open unit ball `unitBallR2` in `ℝ²` is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_unitBallR2 :
    IsBoundedLipschitzDomain (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_unitBallR2]
  exact (isBoundedCkHolderDomain_ball
    le_rfl le_rfl (γ := 1) zero_le_one le_rfl zero_lt_one 0).isBoundedLipschitzDomain

/-- Non-degenerate subcritical boundary trace witness on `unitBallR2` for `(p, q) = (2, 4)`:
the trace operator `W^{1,2}(B₁) →L[ℝ] L⁴(∂B₁, σ)` is nonzero on the constant function `1` and
vanishes identically on `W^{1,2}_0(B₁)`. -/
private theorem exists_subcriticalFrontierTrace_unitBallR2_witness :
    let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∃ (hsub : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ <
        ((2 - 1 : ℕ) : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ + 1),
      euclideanSubcriticalFrontierTraceL isBoundedLipschitzDomain_unitBallR2
          (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top (q := 4)
          ENNReal.ofNat_ne_top hsub
          (constantW1p unitBallR2 (by rw [coe_unitBallR2]; exact isBounded_ball) 1) ≠ 0 ∧
        ∀ w : W1p0 volume unitBallR2 2,
          euclideanSubcriticalFrontierTraceL isBoundedLipschitzDomain_unitBallR2
            (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top (q := 4)
            ENNReal.ofNat_ne_top hsub (w : W1p volume unitBallR2 2) = 0 := by
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hsub : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ <
      ((2 - 1 : ℕ) : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ + 1 := by
    have hL : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [hL, add_comm]
    refine ENNReal.lt_add_right ENNReal.one_ne_top ?_
    norm_num
  refine ⟨hsub, ?_, ?_⟩
  · intro h0
    let hb : IsBounded (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [coe_unitBallR2]
      exact isBounded_ball
    let tr := euclideanSubcriticalFrontierTraceL isBoundedLipschitzDomain_unitBallR2
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top (q := 4) ENNReal.ofNat_ne_top hsub
    have hae1 : tr (constantW1p unitBallR2 hb 1) =ᵐ[
        euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ ↦ (1 : ℝ) :=
      euclideanSubcriticalFrontierTraceL_ae_eq_of_continuousOn isBoundedLipschitzDomain_unitBallR2
        (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top (q := 4) ENNReal.ofNat_ne_top hsub
        continuousOn_const (value_constantW1p_ae unitBallR2 hb 1)
    have hae0 : tr (constantW1p unitBallR2 hb 1) =ᵐ[
        euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ ↦ (0 : ℝ) := by
      change tr (constantW1p unitBallR2 hb 1) = 0 at h0
      rw [h0]
      exact Lp.coeFn_zero ℝ 4 _
    have hsub_null : frontier (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {x | (tr (constantW1p unitBallR2 hb 1) : EuclideanSpace ℝ (Fin 2) → ℝ) x ≠ 1} ∪
        {x | (tr (constantW1p unitBallR2 hb 1) : EuclideanSpace ℝ (Fin 2) → ℝ) x ≠ 0} :=
      fun x _ ↦ by
        by_cases hx : (tr (constantW1p unitBallR2 hb 1) : EuclideanSpace ℝ (Fin 2) → ℝ) x = 1
        · exact Or.inr (by change _ ≠ 0; rw [hx]; exact one_ne_zero)
        · exact Or.inl hx
    have hnull : euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))
        (frontier (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))) = 0 :=
      measure_mono_null hsub_null (measure_union_null (ae_iff.1 hae1) (ae_iff.1 hae0))
    have hne : (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
      ⟨0, by rw [coe_unitBallR2]; exact mem_ball_zero_iff.2 (by norm_num)⟩
    exact (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      isBoundedLipschitzDomain_unitBallR2 hne).ne' hnull
  · intro w
    apply Lp.ext
    refine (euclideanSubcriticalFrontierTraceL_ae_eq_frontierTraceLp
      isBoundedLipschitzDomain_unitBallR2 (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
      (q := 4) ENNReal.ofNat_ne_top hsub (w : W1p volume unitBallR2 2)).trans ?_
    have htr0 : euclideanFrontierTraceLp isBoundedLipschitzDomain_unitBallR2
        ENNReal.ofNat_ne_top (w : W1p volume unitBallR2 2) = 0 :=
      (mem_w1p0Submodule_iff_euclideanFrontierTraceLp_eq_zero
        isBoundedLipschitzDomain_unitBallR2 ENNReal.ofNat_ne_top _).1 w.property
    rw [htr0]
    have hz4 : ((0 : Lp ℝ 4
        (euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))))) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))] 0 :=
      Lp.coeFn_zero ℝ 4 _
    have hz2 : ((0 : Lp ℝ 2
        (euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2))))) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))] 0 :=
      Lp.coeFn_zero ℝ 2 _
    exact hz4.trans hz2.symm

/-- Sharpness witness for the subcritical trace exponent condition on `unitBallR2`:
the critical target exponent `q = ∞` fails `2 * 2⁻¹ < (2 - 1) * q⁻¹ + 1`. -/
theorem not_subcritical_exponent_unitBallR2 :
    ¬ ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ < ((2 - 1 : ℕ) : ℝ≥0∞) * (∞ : ℝ≥0∞)⁻¹ + 1) := by
  have hL : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [hL, ENNReal.inv_top, mul_zero, zero_add]
  exact lt_irrefl 1

end Witnesses

end TauCeti.PDE
