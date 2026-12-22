module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.Sobolev.BoundaryStrip

import Mathlib.Geometry.Manifold.PartitionOfUnity
import PaperLib.Analysis.EllipticPDE.DomainGeometry

/-!
# Bounded `C²` Domains, Inward Unit Normals, Distance Blow-Up, and Collar Functions

This module develops geometric, first-order normal, blow-up, and `C²` collar-defining-function
foundations on bounded domains `Ω ⊆ ℝ^N` (`EuclideanSpace ℝ (Fin N)`, `1 ≤ N`):

1. **Bounded `C²` domains (`PaperLib.PDE.IsC2Domain`)**: local `C²` boundary-flattening
   diffeomorphism charts, equivalence with `C^{2,0}` domains (`IsC2AlphaDomain`), inclusion in
   `C^{1,1}` and `C¹` domains, topological regularity (`interior (closure Ω) = Ω`,
   `frontier (closure Ω) = frontier Ω`, nonempty frontier for bounded `C¹` domains), and
   positive/negative geometric witnesses (balls, `1D` intervals, `Set.univ`, and `∅`).
2. **Canonical inward unit normal (`PaperLib.PDE.c1InnerNormal`)**: negation of the canonical
   outward unit normal `c1OutwardNormal` on `C¹` domains, unit norm and continuity on
   `frontier Ω`, chart representation, and explicit computation on Euclidean balls.
3. **Boundary distance blow-up (`PaperLib.PDE.tendsto_infDist_compl_rescaled_of_isC1Domain`)**:
   rescaled boundary distance limit along sequences approaching a boundary point of a bounded `C¹`
   domain.
4. **`C²` collar defining functions (`PaperLib.PDE.IsC2Domain.exists_collarDefiningFunction`)**:
   existence of a `C²` function `ρ_tilde` on an open neighborhood `W` of `frontier Ω` vanishing on
   `frontier Ω` that is two-sidedly comparable to `Metric.boundaryDist Ω` with uniform gradient and
   Laplacian bounds on a boundary strip `Metric.boundaryStrip Ω δ₀`.

## Main definitions

* `PaperLib.PDE.IsC2Domain`, `PaperLib.PDE.isC2Domain_def`, `PaperLib.PDE.isC2Domain_iff`: bounded
  nonempty open domains in `ℝ^N` (`1 ≤ N`) admitting local `C²` boundary-flattening diffeomorphisms
  at every boundary point.
* `PaperLib.PDE.c1InnerNormal`, `PaperLib.PDE.c1InnerNormal_def`,
  `PaperLib.PDE.c1InnerNormal_apply`: canonical inward unit normal field on `C¹` domains.

## Main results

* `PaperLib.PDE.isC2Domain_iff_isC2AlphaDomain_zero`,
  `PaperLib.PDE.IsC2Domain.isC2AlphaDomain_zero`, `PaperLib.PDE.IsC2AlphaDomain.isC2Domain`,
  `PaperLib.PDE.IsC2Domain.isC11Domain`, `PaperLib.PDE.IsC2Domain.isC1Domain`: regularity hierarchy
  bridges for bounded `C²` domains.
* `PaperLib.PDE.IsC2Domain.isOpen`, `PaperLib.PDE.IsC2Domain.isBounded`,
  `PaperLib.PDE.IsC2Domain.nonempty`, `PaperLib.PDE.IsC2Domain.isCompact_closure`,
  `PaperLib.PDE.IsC2Domain.isCompact_frontier`, `PaperLib.PDE.isC1Domain_frontier_nonempty`,
  `PaperLib.PDE.IsC2Domain.frontier_nonempty`, `PaperLib.PDE.IsC2Domain.ne_univ`,
  `PaperLib.PDE.IsC2Domain.compl_nonempty`, `PaperLib.PDE.IsC2Domain.interior_closure_eq`,
  `PaperLib.PDE.IsC2Domain.frontier_closure_eq`: topological regularity and nonemptiness of the
  boundary for bounded `C¹` and `C²` domains.
* `PaperLib.PDE.isC2Domain_ball`, `PaperLib.PDE.isC2Domain_unitBall`,
  `PaperLib.PDE.isC2Domain_Ioo_oneDim`, `PaperLib.PDE.not_isC2Domain_univ`,
  `PaperLib.PDE.not_isC2Domain_empty`: positive and negative geometric witnesses.
* `PaperLib.PDE.norm_c1InnerNormal`, `PaperLib.PDE.continuousOn_c1InnerNormal`,
  `PaperLib.PDE.c1InnerNormal_eq_of_chart`, `PaperLib.PDE.c1InnerNormal_ball`: unit norm,
  continuity, chart independence, and ball evaluation for `PaperLib.PDE.c1InnerNormal`.
* `PaperLib.PDE.tendsto_infDist_compl_rescaled_of_isC1Domain`: rescaled boundary distance blow-up
  limit along sequences approaching a boundary point of a bounded `C¹` domain.
* `PaperLib.PDE.IsC2Domain.exists_collarDefiningFunction`: existence of globally controlled `C²`
  collar defining functions on bounded `C²` domains.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001 (§6.2 and §14.6).
* R. L. Foote, *Regularity of the distance function*, Proc. Amer. Math. Soc. **92** (1984),
  153–155.
* K.-O. Widman, *Inequalities for the Green function and boundary continuity of the gradient of
  solutions of elliptic differential equations*, Math. Scand. **21** (1967), 17–37.
* M. Marcus, V. J. Mizel, and Y. Pinchover, *On the best constant for Hardy's inequality in
  `ℝⁿ`*, Trans. Amer. Math. Soc. **350** (1998), 3237–3255.
* Huyuan Chen, Ying Wang, Feng Zhou, *On semi-linear elliptic equation arising from
  Micro-Electromechanical Systems with contacting elastic membrane*, arXiv:1512.03180 (2015)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Manifold NNReal RealInnerProductSpace Topology

section Helpers

private def coord0CLM {N : ℕ} (hN : 1 ≤ N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) ⟨0, hN⟩).comp
    (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap

private lemma hasDerivAt_affine_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • v) v t₀ :=
  ((hasDerivAt_id t₀).smul_const v).const_add x |>.congr_deriv (one_smul ℝ v)

end Helpers

/-! ### 1. Bounded `C²` domains and regularity hierarchy -/

section C2Domain

private lemma exists_holderOnWith_zero_iteratedFDeriv_two_ball
    {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {s : Set (EuclideanSpace ℝ (Fin N))} {x : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (hsub : closedBall x r ⊆ s) :
    ∃ K : ℝ≥0, HolderOnWith K 0 (iteratedFDeriv ℝ 2 f) (ball x r) := by
  have hcont : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ 2 f y‖) (closedBall x r) := by
    have hcd : ContinuousOn (iteratedFDeriv ℝ 2 f) s :=
      (hf.continuousOn_iteratedFDerivWithin le_rfl hs.uniqueDiffOn).congr fun y hy ↦
        (iteratedFDerivWithin_of_isOpen 2 hs hy).symm
    exact (hcd.mono hsub).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hcont
  refine ⟨(2 * max M 0).toNNReal, fun y hy z hz ↦ ?_⟩
  rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist]
  have hyM : ‖iteratedFDeriv ℝ 2 f y‖ ≤ max M 0 := by
    have h := hM y (ball_subset_closedBall hy)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hzM : ‖iteratedFDeriv ℝ 2 f z‖ ≤ max M 0 := by
    have h := hM z (ball_subset_closedBall hz)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hdist : dist (iteratedFDeriv ℝ 2 f y) (iteratedFDeriv ℝ 2 f z) ≤ 2 * max M 0 := by
    rw [dist_eq_norm]
    calc ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f z‖
        ≤ ‖iteratedFDeriv ℝ 2 f y‖ + ‖iteratedFDeriv ℝ 2 f z‖ := norm_sub_le _ _
      _ ≤ max M 0 + max M 0 := add_le_add hyM hzM
      _ = 2 * max M 0 := by ring
  calc ENNReal.ofReal (dist (iteratedFDeriv ℝ 2 f y) (iteratedFDeriv ℝ 2 f z))
      ≤ ENNReal.ofReal (((2 * max M 0).toNNReal : ℝ≥0) : ℝ) :=
        ENNReal.ofReal_le_ofReal (hdist.trans (Real.le_coe_toNNReal _))
    _ = ((2 * max M 0).toNNReal : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- A bounded nonempty open domain `Ω ⊆ ℝ^N` (`1 ≤ N`) is of class `C²` if every boundary point
`x₀ ∈ frontier Ω` admits local mutually inverse `C²` boundary-flattening diffeomorphisms
`Φ : U → V` and `Ψ : V → U` around `x₀` such that `x ∈ Ω ↔ 0 < Φ x ⟨0, hN⟩` for all `x ∈ U`. -/
def IsC2Domain {N : ℕ} (hN : 1 ≤ N) (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (U V : Set (EuclideanSpace ℝ (Fin N)))
        (Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
        LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
        ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
        ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hN⟩

/-- Unfolding equality for `PaperLib.PDE.IsC2Domain`. -/
theorem isC2Domain_def {N : ℕ} (hN : 1 ≤ N) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsC2Domain hN Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin N)))
            (Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
            ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hN⟩) := by
  rw [IsC2Domain]

/-- Logical equivalence characterization of `PaperLib.PDE.IsC2Domain`. -/
@[grind =]
theorem isC2Domain_iff {N : ℕ} (hN : 1 ≤ N) (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    IsC2Domain hN Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (U V : Set (EuclideanSpace ℝ (Fin N)))
            (Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
            IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ MapsTo Φ U V ∧ MapsTo Ψ V U ∧
            LeftInvOn Ψ Φ U ∧ RightInvOn Ψ Φ V ∧
            ContDiffOn ℝ 2 Φ U ∧ ContDiffOn ℝ 2 Ψ V ∧
            ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hN⟩ :=
  Iff.rfl

/-- Every bounded `C^{2,α}` domain (`α : ℝ≥0`) is a bounded `C²` domain. -/
theorem IsC2AlphaDomain.isC2Domain {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hN Ω α) : IsC2Domain hN Ω := by
  obtain ⟨hopen, hbdd, hne, hcharts⟩ := (isC2AlphaDomain_iff hN Ω α).mp hΩ
  refine ⟨hopen, hbdd, hne, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨U, V, Φ, Ψ, _, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, _, _, hmem⟩ :=
    hcharts x₀ hx₀
  exact ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hmem⟩

private lemma holderOnWith_zero_mono_const {E F : Type*} [PseudoEMetricSpace E]
    [PseudoEMetricSpace F] {K₁ K₂ : ℝ≥0} {f : E → F} {s t : Set E}
    (hK : HolderOnWith K₁ 0 f s) (hts : t ⊆ s) (hK₁₂ : K₁ ≤ K₂) :
    HolderOnWith K₂ 0 f t := fun x hx y hy ↦ by
  have h := hK x (hts hx) y (hts hy)
  simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one] at h ⊢
  exact h.trans (ENNReal.coe_le_coe.mpr hK₁₂)

private lemma shrink_c2_chart_zero_sets {E : Type*} [MetricSpace E]
    {U V : Set E} {Φ Ψ : E → E} {x₀ : E} {r₁ r₂ : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hcU : closedBall x₀ (r₁ / 2) ⊆ U) (hcV : closedBall (Φ x₀) (r₂ / 2) ⊆ V)
    (hΦc : ContinuousOn Φ U) (hΨc : ContinuousOn Ψ V)
    (hL : LeftInvOn Ψ Φ U) :
    ∃ U' V' : Set E,
      IsOpen U' ∧ IsOpen V' ∧ x₀ ∈ U' ∧ U' ⊆ ball x₀ (r₁ / 2) ∧
      V' ⊆ ball (Φ x₀) (r₂ / 2) ∧ U' ⊆ U ∧ V' ⊆ V ∧
      MapsTo Φ U' V' ∧ MapsTo Ψ V' U' := by
  let U' : Set E := ball x₀ (r₁ / 2) ∩ Φ ⁻¹' ball (Φ x₀) (r₂ / 2)
  let V' : Set E := ball (Φ x₀) (r₂ / 2) ∩ Ψ ⁻¹' U'
  have hU'sub : U' ⊆ ball x₀ (r₁ / 2) := inter_subset_left
  have hV'sub : V' ⊆ ball (Φ x₀) (r₂ / 2) := inter_subset_left
  have hU'U : U' ⊆ U := hU'sub.trans (ball_subset_closedBall.trans hcU)
  have hV'V : V' ⊆ V := hV'sub.trans (ball_subset_closedBall.trans hcV)
  have hU'_open : IsOpen U' := by
    have hΦ_op : IsOpen (U ∩ Φ ⁻¹' ball (Φ x₀) (r₂ / 2)) :=
      hΦc.isOpen_inter_preimage hU isOpen_ball
    have heq : U' = ball x₀ (r₁ / 2) ∩ (U ∩ Φ ⁻¹' ball (Φ x₀) (r₂ / 2)) := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.1, hcU (ball_subset_closedBall hx.1), hx.2⟩,
        fun hx ↦ ⟨hx.1, hx.2.2⟩⟩
    rw [heq]
    exact isOpen_ball.inter hΦ_op
  have hV'_open : IsOpen V' := by
    have hΨ_op : IsOpen (V ∩ Ψ ⁻¹' U') :=
      hΨc.isOpen_inter_preimage hV hU'_open
    have heq : V' = ball (Φ x₀) (r₂ / 2) ∩ (V ∩ Ψ ⁻¹' U') := by
      ext y
      exact ⟨fun hy ↦ ⟨hy.1, hcV (ball_subset_closedBall hy.1), hy.2⟩,
        fun hy ↦ ⟨hy.1, hy.2.2⟩⟩
    rw [heq]
    exact isOpen_ball.inter hΨ_op
  refine ⟨U', V', hU'_open, hV'_open,
    ⟨mem_ball_self (half_pos hr₁), mem_ball_self (half_pos hr₂)⟩,
    hU'sub, hV'sub, hU'U, hV'V, fun x hx ↦ ⟨hx.2, ?_⟩, fun _ hy ↦ hy.2⟩
  change Ψ (Φ x) ∈ U'
  rw [hL (hU'U hx)]
  exact hx

private lemma shrink_c2_chart_zero {N : ℕ} {hN : 1 ≤ N}
    {Ω U V : Set (EuclideanSpace ℝ (Fin N))}
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hV : IsOpen V) (hx₀U : x₀ ∈ U) (hΦUV : MapsTo Φ U V)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V)
    (hΦcd : ContDiffOn ℝ 2 Φ U) (hΨcd : ContDiffOn ℝ 2 Ψ V)
    (hmem : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hN⟩) :
    ∃ (U' V' : Set (EuclideanSpace ℝ (Fin N))) (K : ℝ≥0),
      IsOpen U' ∧ IsOpen V' ∧ x₀ ∈ U' ∧ MapsTo Φ U' V' ∧ MapsTo Ψ V' U' ∧
      LeftInvOn Ψ Φ U' ∧ RightInvOn Ψ Φ V' ∧
      ContDiffOn ℝ 2 Φ U' ∧ ContDiffOn ℝ 2 Ψ V' ∧
      HolderOnWith K 0 (iteratedFDeriv ℝ 2 Φ) U' ∧
      HolderOnWith K 0 (iteratedFDeriv ℝ 2 Ψ) V' ∧
      ∀ x ∈ U', x ∈ Ω ↔ 0 < Φ x ⟨0, hN⟩ := by
  obtain ⟨r₁, hr₁, hB₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  obtain ⟨r₂, hr₂, hB₂⟩ := Metric.isOpen_iff.mp hV (Φ x₀) (hΦUV hx₀U)
  have hcU : closedBall x₀ (r₁ / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr₁)).trans hB₁
  have hcV : closedBall (Φ x₀) (r₂ / 2) ⊆ V :=
    (closedBall_subset_ball (half_lt_self hr₂)).trans hB₂
  obtain ⟨K₁, hK₁⟩ := exists_holderOnWith_zero_iteratedFDeriv_two_ball hU hΦcd hcU
  obtain ⟨K₂, hK₂⟩ := exists_holderOnWith_zero_iteratedFDeriv_two_ball hV hΨcd hcV
  obtain ⟨U', V', hU'_open, hV'_open, hx₀U', hU'sub, hV'sub, hU'U, hV'V, hΦ', hΨ'⟩ :=
    shrink_c2_chart_zero_sets hU hV hr₁ hr₂ hcU hcV hΦcd.continuousOn hΨcd.continuousOn hL
  exact ⟨U', V', max K₁ K₂, hU'_open, hV'_open, hx₀U', hΦ', hΨ',
    hL.mono hU'U, hR.mono hV'V, hΦcd.mono hU'U, hΨcd.mono hV'V,
    holderOnWith_zero_mono_const hK₁ hU'sub (le_max_left K₁ K₂),
    holderOnWith_zero_mono_const hK₂ hV'sub (le_max_right K₁ K₂),
    fun x hx ↦ hmem x (hU'U hx)⟩

/-- Every bounded `C²` domain is a bounded `C^{2,0}` domain (by shrinking each `C²` chart to
precompact balls on which `D²Φ` and `D²Ψ` are bounded). -/
theorem IsC2Domain.isC2AlphaDomain_zero {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    IsC2AlphaDomain hN Ω 0 := by
  obtain ⟨hopen, hbdd, hne, hcharts⟩ := hΩ
  refine (isC2AlphaDomain_iff hN Ω 0).mpr ⟨hopen, hbdd, hne, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, _, hL, hR, hΦcd, hΨcd, hmem⟩ := hcharts x₀ hx₀
  obtain ⟨U', V', K, hU', hV', hx₀U', hΦ', hΨ', hL', hR', hΦcd', hΨcd', hK₁, hK₂, hmem'⟩ :=
    shrink_c2_chart_zero hU hV hx₀U hΦUV hL hR hΦcd hΨcd hmem
  exact ⟨U', V', Φ, Ψ, K, hU', hV', hx₀U', hΦ', hΨ', hL', hR', hΦcd', hΨcd', hK₁, hK₂, hmem'⟩

/-- Equivalence between bounded `C²` domains and bounded `C^{2,0}` domains. -/
theorem isC2Domain_iff_isC2AlphaDomain_zero {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} :
    IsC2Domain hN Ω ↔ IsC2AlphaDomain hN Ω 0 :=
  ⟨IsC2Domain.isC2AlphaDomain_zero, IsC2AlphaDomain.isC2Domain⟩

/-- Every bounded `C²` domain is a bounded `C^{1,1}` domain. -/
theorem IsC2Domain.isC11Domain {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC2Domain hN Ω) : IsC11Domain hN Ω :=
  hΩ.isC2AlphaDomain_zero.isC11Domain

/-- Every bounded `C²` domain is a bounded `C¹` domain. -/
theorem IsC2Domain.isC1Domain {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC2Domain hN Ω) : IsC1Domain hN Ω :=
  hΩ.isC11Domain.isC1Domain

/-- Every bounded `C²` domain is open. -/
theorem IsC2Domain.isOpen {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC2Domain hN Ω) : IsOpen Ω :=
  hΩ.1

/-- Every bounded `C²` domain is bounded. -/
theorem IsC2Domain.isBounded {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC2Domain hN Ω) : Bornology.IsBounded Ω :=
  hΩ.2.1

/-- Every bounded `C²` domain is nonempty. -/
theorem IsC2Domain.nonempty {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC2Domain hN Ω) : Ω.Nonempty :=
  hΩ.2.2.1

/-- The closure of every bounded `C²` domain is compact. -/
theorem IsC2Domain.isCompact_closure {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC2Domain hN Ω) : IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

/-- The topological boundary `frontier Ω` of every bounded `C²` domain is compact. -/
theorem IsC2Domain.isCompact_frontier {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC2Domain hN Ω) : IsCompact (frontier Ω) :=
  hΩ.isC1Domain.isCompact_frontier

/-- No bounded `C²` domain equals the whole Euclidean space `ℝ^N`. -/
theorem IsC2Domain.ne_univ {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC2Domain hN Ω) : Ω ≠ Set.univ :=
  fun h ↦ not_isC11Domain_univ hN (h ▸ hΩ.isC11Domain)

/-- The complement `Ωᶜ` of every bounded `C²` domain is nonempty. -/
theorem IsC2Domain.compl_nonempty {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC2Domain hN Ω) : Ωᶜ.Nonempty :=
  nonempty_compl.mpr hΩ.ne_univ

/-- Every bounded nonempty open `C¹` domain in `ℝ^N` (`1 ≤ N`) has nonempty frontier. -/
theorem isC1Domain_frontier_nonempty {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC1Domain hN Ω) : (frontier Ω).Nonempty := by
  by_contra hfr
  rw [not_nonempty_iff_eq_empty] at hfr
  have hcl : IsClosed Ω := closure_subset_iff_isClosed.mp fun x hx ↦ by
    by_contra hxΩ
    have hxfr : x ∈ frontier Ω := by rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hx, hxΩ⟩
    rw [hfr] at hxfr
    exact hxfr
  have huniv : Ω = univ := IsClopen.eq_univ ⟨hcl, hΩ.isOpen⟩ hΩ.nonempty
  exact not_isC1Domain_univ hN (huniv ▸ hΩ)

/-- The topological boundary `frontier Ω` of every bounded `C²` domain is nonempty. -/
theorem IsC2Domain.frontier_nonempty {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC2Domain hN Ω) : (frontier Ω).Nonempty :=
  isC1Domain_frontier_nonempty hΩ.isC1Domain

/-- Regular-open property of bounded `C²` domains: `interior (closure Ω) = Ω`. -/
theorem IsC2Domain.interior_closure_eq {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC2Domain hN Ω) : interior (closure Ω) = Ω :=
  hΩ.isC11Domain.interior_closure_eq

/-- Frontier stability under closure for bounded `C²` domains:
`frontier (closure Ω) = frontier Ω`. -/
theorem IsC2Domain.frontier_closure_eq {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC2Domain hN Ω) : frontier (closure Ω) = frontier Ω := by
  rw [frontier, closure_closure, hΩ.interior_closure_eq, frontier, hΩ.isOpen.interior_eq]

/-- Every open Euclidean ball `ball x₀ R` (`0 < R`) in `ℝ^N` (`1 ≤ N`) is a bounded `C²` domain. -/
theorem isC2Domain_ball {N : ℕ} (hN : 1 ≤ N) (x₀ : EuclideanSpace ℝ (Fin N))
    {R : ℝ} (hR : 0 < R) : IsC2Domain hN (ball x₀ R) :=
  IsC2AlphaDomain.isC2Domain (isC2AlphaDomain_ball hN x₀ hR zero_le_one)

/-- The open Euclidean unit ball `ball 0 1` in `ℝ^N` (`1 ≤ N`) is a bounded `C²` domain. -/
theorem isC2Domain_unitBall {N : ℕ} (hN : 1 ≤ N) :
    IsC2Domain hN (ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  isC2Domain_ball hN 0 zero_lt_one

/-- Every nonempty bounded open interval `(a, b) ⊂ ℝ¹` (`a < b`) is a bounded `C²` domain. -/
theorem isC2Domain_Ioo_oneDim {a b : ℝ} (hab : a < b) :
    IsC2Domain le_rfl {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} :=
  IsC2AlphaDomain.isC2Domain (isC2AlphaDomain_Ioo_oneDim hab zero_le_one)

/-- The whole Euclidean space `ℝ^N` (`1 ≤ N`) is not a bounded `C²` domain. -/
theorem not_isC2Domain_univ {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsC2Domain hN (univ : Set (EuclideanSpace ℝ (Fin N))) :=
  fun h ↦ not_isC11Domain_univ hN h.isC11Domain

/-- The empty set in `ℝ^N` (`1 ≤ N`) is not a bounded `C²` domain. -/
theorem not_isC2Domain_empty {N : ℕ} (hN : 1 ≤ N) :
    ¬ IsC2Domain hN (∅ : Set (EuclideanSpace ℝ (Fin N))) :=
  fun h ↦ not_isC11Domain_empty hN h.isC11Domain

end C2Domain

/-! ### 2. Canonical inward unit normal on `C¹` domains -/

section InnerNormal

/-- Canonical inward unit normal field on a `C¹` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), defined as the
negation of the canonical outward unit normal `c1OutwardNormal`. -/
def c1InnerNormal {N : ℕ} (hN : 1 ≤ N) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  -c1OutwardNormal hN Ω x

/-- Unfolding equality for `PaperLib.PDE.c1InnerNormal`. -/
theorem c1InnerNormal_def {N : ℕ} (hN : 1 ≤ N) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    c1InnerNormal hN Ω x = -c1OutwardNormal hN Ω x := by
  rw [c1InnerNormal]

/-- Pointwise evaluation formula for `PaperLib.PDE.c1InnerNormal`. -/
@[grind =]
theorem c1InnerNormal_apply {N : ℕ} (hN : 1 ≤ N) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    c1InnerNormal hN Ω x = -c1OutwardNormal hN Ω x := by
  rw [c1InnerNormal]

/-- On any `C¹` domain `Ω`, `c1InnerNormal hN Ω` has unit norm at every `x ∈ frontier Ω`. -/
theorem norm_c1InnerNormal {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC1Domain hN Ω) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ frontier Ω) :
    ‖c1InnerNormal hN Ω x‖ = 1 := by
  rw [c1InnerNormal_apply, norm_neg, norm_c1OutwardNormal hΩ hx]

/-- On any `C¹` domain `Ω`, `c1InnerNormal hN Ω` is continuous on `frontier Ω`. -/
theorem continuousOn_c1InnerNormal {N : ℕ} {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC1Domain hN Ω) :
    ContinuousOn (c1InnerNormal hN Ω) (frontier Ω) := by
  have heq : c1InnerNormal hN Ω = fun x ↦ -c1OutwardNormal hN Ω x :=
    funext (c1InnerNormal_apply hN Ω)
  rw [heq]
  exact (continuousOn_c1OutwardNormal hΩ).neg

/-- Chart-independence formula for `c1InnerNormal`: in any local `C¹` boundary-flattening chart
`(U, V, Φ, Ψ)` around `z ∈ frontier Ω`, `c1InnerNormal hN Ω z` equals the normalized gradient of
the first chart coordinate `w ↦ Φ w ⟨0, hN⟩`. -/
theorem c1InnerNormal_eq_of_chart {N : ℕ} {hN : 1 ≤ N}
    {Ω U V : Set (EuclideanSpace ℝ (Fin N))}
    {Φ Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hΩ_open : IsOpen Ω)
    (hU : IsOpen U) (hV : IsOpen V) (hΦUV : MapsTo Φ U V) (hΨVU : MapsTo Ψ V U)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V) (hΦcd : ContDiffOn ℝ 1 Φ U)
    (hΨcd : ContDiffOn ℝ 1 Ψ V) (hchart : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hN⟩)
    {z : EuclideanSpace ℝ (Fin N)} (hzU : z ∈ U) (hzf : z ∈ frontier Ω) :
    c1InnerNormal hN Ω z = ‖∇ (fun w ↦ Φ w ⟨0, hN⟩) z‖⁻¹ • ∇ (fun w ↦ Φ w ⟨0, hN⟩) z := by
  rw [c1InnerNormal_apply,
    c1OutwardNormal_eq_of_chart hΩ_open hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hzU hzf, neg_neg]

/-- Explicit computation on Euclidean balls: `c1InnerNormal hN (ball c R) x = R⁻¹ • (c - x)` at
every boundary point `x ∈ frontier (ball c R)`. -/
theorem c1InnerNormal_ball {N : ℕ} (hN : 1 ≤ N) (c : EuclideanSpace ℝ (Fin N))
    {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ frontier (ball c R)) :
    c1InnerNormal hN (ball c R) x = R⁻¹ • (c - x) := by
  rw [c1InnerNormal_apply, c1OutwardNormal_ball hN c hR hx, ← smul_neg, neg_sub]

end InnerNormal

/-! ### 3. Boundary distance blow-up on bounded `C¹` domains -/

section DistanceBlowUp

private lemma exists_normalized_defining_fn_of_isC1Domain {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC1Domain hN Ω)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (f : EuclideanSpace ℝ (Fin N) → ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ 1 f U ∧ f x₀ = 0 ∧
      ∇ f x₀ = c1InnerNormal hN Ω x₀ ∧ ∀ z ∈ U, z ∈ Ω ↔ 0 < f z := by
  obtain ⟨U, V, Φ, Ψ, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ :=
    ((isC1Domain_iff hN Ω).mp hΩ).2.2.2 x₀ hx₀
  let ρ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ Φ z ⟨0, hN⟩
  let g₀ : EuclideanSpace ℝ (Fin N) := ∇ ρ x₀
  have hρ_cd : ContDiffOn ℝ 1 ρ U := (coord0CLM hN).contDiff.comp_contDiffOn hΦcd
  have hν_eq : c1InnerNormal hN Ω x₀ = ‖g₀‖⁻¹ • g₀ :=
    c1InnerNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hx₀U hx₀
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ by
    have hnorm := norm_c1InnerNormal hΩ hx₀
    rw [hν_eq, h0, smul_zero, norm_zero] at hnorm
    norm_num at hnorm
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀_ne
  have hρx₀ : ρ x₀ = 0 := by
    have hnot : x₀ ∉ Ω := by simpa [hΩ.isOpen.interior_eq] using hx₀.2
    have hle : ρ x₀ ≤ 0 := not_lt.mp ((hchart x₀ hx₀U).not.mp hnot)
    have hge : 0 ≤ ρ x₀ := by
      by_contra hlt
      push Not at hlt
      let W : Set (EuclideanSpace ℝ (Fin N)) := U ∩ ρ ⁻¹' Iio 0
      have hW : IsOpen W := hρ_cd.continuousOn.isOpen_inter_preimage hU isOpen_Iio
      obtain ⟨w, hwW, hwΩ⟩ := _root_.mem_closure_iff.mp hx₀.1 W hW ⟨hx₀U, hlt⟩
      linarith [(hchart w hwW.1).mp hwΩ, show ρ w < 0 from hwW.2]
    exact le_antisymm hle hge
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ ‖g₀‖⁻¹ * ρ z
  have hρ_diff : DifferentiableAt ℝ ρ x₀ :=
    (hρ_cd.contDiffAt (hU.mem_nhds hx₀U)).differentiableAt one_ne_zero
  have hf_fderiv : fderiv ℝ f x₀ = ‖g₀‖⁻¹ • fderiv ℝ ρ x₀ :=
    (hρ_diff.hasFDerivAt.const_smul ‖g₀‖⁻¹).fderiv
  have hf_grad : ∇ f x₀ = c1InnerNormal hN Ω x₀ := by
    rw [gradient, hf_fderiv, map_smul, hν_eq]
    rfl
  refine ⟨U, f, hU, hx₀U, contDiffOn_const.mul hρ_cd, by simp [f, hρx₀], hf_grad, fun z hzU ↦ ?_⟩
  rw [hchart z hzU]
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hg₀_pos)).symm

private lemma infDist_compl_sandwich_of_defining_fn {N : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)}
    (hΩ_open : IsOpen Ω) (hx₀ : x₀ ∈ frontier Ω)
    (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hf_cd : ContDiffOn ℝ 1 f U) (hfx₀ : f x₀ = 0)
    (hν_norm : ‖∇ f x₀‖ = 1) (hchart : ∀ z ∈ U, z ∈ Ω ↔ 0 < f z)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ∃ δ₀ > 0, ∀ z ∈ ball x₀ δ₀,
      (1 + ε)⁻¹ * max (f z) 0 ≤ infDist z Ωᶜ ∧ infDist z Ωᶜ ≤ (1 - ε)⁻¹ * max (f z) 0 := by
  set ν := ∇ f x₀
  have hx₀_compl : x₀ ∈ Ωᶜ := by simpa [hΩ_open.interior_eq] using hx₀.2
  have hgrad_cont : ContinuousAt (∇ f) x₀ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
      (hf_cd.continuousOn_fderiv_of_isOpen hU le_rfl)).continuousAt (hU.mem_nhds hx₀U)
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
    ((hU.eventually_mem hx₀U).and (Metric.tendsto_nhds.mp hgrad_cont.tendsto ε hε_pos))
  have hball_U : ball x₀ δ ⊆ U := fun w hw ↦ (hδ_prop hw).1
  have hgrad_close : ∀ w ∈ ball x₀ δ, ‖∇ f w - ν‖ ≤ ε := fun w hw ↦ by
    have hlt := (hδ_prop hw).2
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hf_diff : ∀ w ∈ ball x₀ δ, DifferentiableAt ℝ f w := fun w hw ↦
    (hf_cd.contDiffAt (hU.mem_nhds (hball_U hw))).differentiableAt one_ne_zero
  have hf_lip : ∀ a ∈ ball x₀ δ, ∀ b ∈ ball x₀ δ, |f b - f a| ≤ (1 + ε) * dist b a := by
    intro a ha b hb
    have hbound : ∀ w ∈ ball x₀ δ, ‖fderiv ℝ f w‖ ≤ 1 + ε := fun w hw ↦ by
      have hnorm_eq : ‖fderiv ℝ f w‖ = ‖∇ f w‖ := by
        rw [gradient, LinearIsometryEquiv.norm_map]
      rw [hnorm_eq, show ∇ f w = (∇ f w - ν) + ν by abel]
      calc ‖(∇ f w - ν) + ν‖ ≤ ‖∇ f w - ν‖ + ‖ν‖ := norm_add_le _ _
        _ ≤ ε + 1 := by rw [hν_norm]; linarith [hgrad_close w hw]
        _ = 1 + ε := add_comm _ _
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hf_diff hbound (convex_ball x₀ δ) ha hb
    simpa only [Real.norm_eq_abs, dist_eq_norm] using hmv
  have hinner_ge : ∀ w ∈ ball x₀ δ, 1 - ε ≤ ⟪∇ f w, ν⟫_ℝ := fun w hw ↦ by
    have hcs : |⟪∇ f w - ν, ν⟫_ℝ| ≤ ε := by
      calc |⟪∇ f w - ν, ν⟫_ℝ| ≤ ‖∇ f w - ν‖ * ‖ν‖ := abs_real_inner_le_norm _ _
        _ ≤ ε * 1 := by rw [hν_norm]; linarith [hgrad_close w hw]
        _ = ε := mul_one ε
    have hsplit : ⟪∇ f w, ν⟫_ℝ = 1 + ⟪∇ f w - ν, ν⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hν_norm]
      ring
    linarith [(abs_le.mp hcs).1]
  let δ₀ : ℝ := min (δ / 4) ((1 - ε) * (δ / 2) / (1 + ε))
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hδ₀_le1 : δ₀ ≤ δ / 4 := min_le_left _ _
  have hδ₀_le2 : δ₀ ≤ (1 - ε) * (δ / 2) / (1 + ε) := min_le_right _ _
  refine ⟨δ₀, hδ₀_pos, fun z hz ↦ ?_⟩
  have hz_dist : dist z x₀ < δ₀ := mem_ball.mp hz
  have hz_ball : z ∈ ball x₀ δ := by rw [mem_ball]; linarith
  have hz_U : z ∈ U := hball_U hz_ball
  by_cases hzΩ : z ∈ Ω
  · have hfz_pos : 0 < f z := (hchart z hz_U).mp hzΩ
    rw [max_eq_left hfz_pos.le]
    constructor
    · refine (le_infDist ⟨x₀, hx₀_compl⟩).mpr fun w hw ↦ ?_
      rw [inv_mul_le_iff₀ h1p]
      by_cases hw_ball : w ∈ ball x₀ δ
      · have hfw_le : f w ≤ 0 := not_lt.mp ((hchart w (hball_U hw_ball)).not.mp hw)
        have hlip := hf_lip w hw_ball z hz_ball
        linarith [(abs_le.mp hlip).2]
      · rw [mem_ball, not_lt] at hw_ball
        have htri : δ ≤ dist z w + dist z x₀ := by
          calc δ ≤ dist w x₀ := hw_ball
            _ ≤ dist w z + dist z x₀ := dist_triangle w z x₀
            _ = dist z w + dist z x₀ := by rw [dist_comm w z]
        have hzx_lt : dist z x₀ ≤ dist z w := by linarith
        have hlip := hf_lip x₀ (mem_ball_self hδ_pos) z hz_ball
        rw [hfx₀, sub_zero] at hlip
        calc f z ≤ |f z| := le_abs_self _
          _ ≤ (1 + ε) * dist z x₀ := hlip
          _ ≤ (1 + ε) * dist z w := mul_le_mul_of_nonneg_left hzx_lt h1p.le
    · set t : ℝ := (1 - ε)⁻¹ * f z
      have ht_pos : 0 < t := mul_pos (inv_pos.mpr h1m) hfz_pos
      have hfz_lt : f z < (1 - ε) * (δ / 2) := by
        have hlip := hf_lip x₀ (mem_ball_self hδ_pos) z hz_ball
        rw [hfx₀, sub_zero, abs_of_pos hfz_pos] at hlip
        have hprod : (1 + ε) * δ₀ ≤ (1 - ε) * (δ / 2) := (le_div_iff₀' h1p).mp hδ₀_le2
        nlinarith
      have ht_lt : t < δ / 2 := by
        calc t = f z / (1 - ε) := by rw [div_eq_inv_mul]
          _ < (1 - ε) * (δ / 2) / (1 - ε) := div_lt_div_of_pos_right hfz_lt h1m
          _ = δ / 2 := mul_div_cancel_left₀ (δ / 2) h1m.ne'
      let g : ℝ → ℝ := fun s ↦ f (z - s • ν)
      have hseg : ∀ s ∈ Icc (0 : ℝ) t, z - s • ν ∈ ball x₀ δ := fun s hs ↦ by
        rw [mem_ball]
        have h1 : dist (z - s • ν) z = s := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg hs.1, hν_norm, mul_one]
        calc dist (z - s • ν) x₀ ≤ dist (z - s • ν) z + dist z x₀ := dist_triangle _ z x₀
          _ = s + dist z x₀ := by rw [h1]
          _ < δ := by linarith [hs.2]
      have hg_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt g (-⟪∇ f (z - s • ν), ν⟫_ℝ) s := by
        intro s hs
        have hline : HasDerivAt (fun u : ℝ ↦ z - u • ν) (-ν) s := by
          simpa only [sub_eq_add_neg, smul_neg] using hasDerivAt_affine_line z (-ν) s
        have hcomp := (hf_diff (z - s • ν) (hseg s hs)).hasFDerivAt.comp_hasDerivAt s hline
        refine hcomp.congr_deriv ?_
        rw [← inner_gradient_left, inner_neg_right]
      have hg_cont : ContinuousOn g (Icc 0 t) :=
        fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ -⟪∇ f (z - s • ν), ν⟫_ℝ)
        ht_pos hg_cont (fun s hs ↦ hg_deriv s (Ioo_subset_Icc_self hs))
      have hgc : 1 - ε ≤ ⟪∇ f (z - c • ν), ν⟫_ℝ := hinner_ge _ (hseg c (Ioo_subset_Icc_self hc))
      have hgt_le : g t ≤ 0 := by
        have hdiv : (g t - g 0) / (t - 0) ≤ -(1 - ε) := by linarith
        rw [sub_zero, div_le_iff₀ ht_pos] at hdiv
        have hg0 : g 0 = f z := by simp [g]
        have hcancel : (1 - ε) * t = f z := by
          simp only [t, ← mul_assoc, mul_inv_cancel₀ h1m.ne', one_mul]
        linarith
      have hzt_compl : z - t • ν ∈ Ωᶜ := by
        rw [mem_compl_iff, hchart _ (hball_U (hseg t ⟨ht_pos.le, le_rfl⟩))]
        exact not_lt.mpr hgt_le
      calc infDist z Ωᶜ ≤ dist z (z - t • ν) := infDist_le_dist_of_mem hzt_compl
        _ = t := by
          rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht_pos.le,
            hν_norm, mul_one]
  · have hfz_le : f z ≤ 0 := not_lt.mp ((hchart z hz_U).not.mp hzΩ)
    rw [max_eq_right hfz_le, mul_zero, mul_zero, infDist_zero_of_mem hzΩ]
    exact ⟨le_rfl, le_rfl⟩

private lemma tendsto_add_scaled_unit {N : ℕ}
    {x ξ : ℕ → EuclideanSpace ℝ (Fin N)} {d : ℕ → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hd_pos : ∀ k, 0 < d k) (hd_lim : Tendsto d atTop (𝓝 0))
    (hx_lim : Tendsto x atTop (𝓝 x₀)) (hξ_norm : ∀ k, ‖ξ k‖ = 1) (τ : ℝ) :
    Tendsto (fun k ↦ x k + (d k * τ) • ξ k) atTop (𝓝 x₀) := by
  have hstep_lim : Tendsto (fun k ↦ (d k * τ) • ξ k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun k ↦ ‖(d k * τ) • ξ k‖) = fun k ↦ |τ| * d k := by
      ext k
      rw [norm_smul, hξ_norm k, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (hd_pos k), mul_comm]
    rw [hnorm_eq]
    simpa only [mul_zero] using hd_lim.const_mul |τ|
  simpa only [add_zero] using hx_lim.add hstep_lim

private lemma tendsto_defining_fn_diff_div {N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x ξ : ℕ → EuclideanSpace ℝ (Fin N)} {d : ℕ → ℝ} {x₀ ξ₀ : EuclideanSpace ℝ (Fin N)}
    (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hf_cd : ContDiffOn ℝ 1 f U)
    (hd_pos : ∀ k, 0 < d k) (hd_lim : Tendsto d atTop (𝓝 0))
    (hx_lim : Tendsto x atTop (𝓝 x₀))
    (hξ_norm : ∀ k, ‖ξ k‖ = 1) (hξ_lim : Tendsto ξ atTop (𝓝 ξ₀)) (τ : ℝ) :
    Tendsto (fun k ↦ (f (x k + (d k * τ) • ξ k) - f (x k)) / d k)
      atTop (𝓝 (τ * ⟪∇ f x₀, ξ₀⟫_ℝ)) := by
  have hz_lim := tendsto_add_scaled_unit hd_pos hd_lim hx_lim hξ_norm τ
  have hmain_lim : Tendsto (fun k ↦ τ * ⟪∇ f x₀, ξ k⟫_ℝ) atTop (𝓝 (τ * ⟪∇ f x₀, ξ₀⟫_ℝ)) :=
    (tendsto_const_nhds.inner hξ_lim).const_mul τ
  have hdiff_lim : Tendsto
      (fun k ↦ (f (x k + (d k * τ) • ξ k) - f (x k)) / d k - τ * ⟪∇ f x₀, ξ k⟫_ℝ)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set ε : ℝ := η / (|τ| + 1)
    have hε_pos : 0 < ε := div_pos hη (by positivity)
    have hgrad_cont : ContinuousAt (∇ f) x₀ :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
        (hf_cd.continuousOn_fderiv_of_isOpen hU le_rfl)).continuousAt (hU.mem_nhds hx₀U)
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
      ((hU.eventually_mem hx₀U).and (Metric.tendsto_nhds.mp hgrad_cont.tendsto ε hε_pos))
    filter_upwards [hx_lim.eventually (ball_mem_nhds x₀ hδ_pos),
      hz_lim.eventually (ball_mem_nhds x₀ hδ_pos)] with k hxk hzk
    rw [Real.dist_eq, sub_zero]
    let v : EuclideanSpace ℝ (Fin N) := (d k * τ) • ξ k
    let φ : ℝ → ℝ := fun s ↦ f (x k + s • v)
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x k + s • v ∈ ball x₀ δ := fun s hs ↦ by
      have hconv : x k + s • v = (1 - s) • x k + s • (x k + v) := by
        simp only [sub_smul, one_smul, smul_add]; abel
      rw [hconv]
      exact convex_ball x₀ δ hxk hzk (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ ⟪∇ f (x k + s • v), v⟫_ℝ s := by
      intro s hs
      have hf_d : DifferentiableAt ℝ f (x k + s • v) :=
        (hf_cd.contDiffAt (hU.mem_nhds (hδ_prop (hseg s hs)).1)).differentiableAt one_ne_zero
      refine (hf_d.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_affine_line (x k) v s)).congr_deriv ?_
      rw [← inner_gradient_left]
    have hφ_cont : ContinuousOn φ (Icc 0 1) :=
      fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ ⟪∇ f (x k + t • v), v⟫_ℝ)
      zero_lt_one hφ_cont (fun t ht ↦ hφ_deriv t (Ioo_subset_Icc_self ht))
    have hφ10 : φ 1 - φ 0 = f (x k + v) - f (x k) := by simp [φ]
    rw [sub_zero, div_one, hφ10] at hslope
    have hquot : (f (x k + v) - f (x k)) / d k = τ * ⟪∇ f (x k + s • v), ξ k⟫_ℝ := by
      rw [← hslope, show v = (d k * τ) • ξ k from rfl, real_inner_smul_right]
      field_simp [(hd_pos k).ne']
    rw [show x k + (d k * τ) • ξ k = x k + v from rfl, hquot, ← mul_sub, ← inner_sub_left,
      abs_mul]
    have hgrad_bd : ‖∇ f (x k + s • v) - ∇ f x₀‖ < ε := by
      have hlt := (hδ_prop (hseg s (Ioo_subset_Icc_self hs))).2
      rwa [dist_eq_norm] at hlt
    have hcs : |⟪∇ f (x k + s • v) - ∇ f x₀, ξ k⟫_ℝ| ≤ ε := by
      calc |⟪∇ f (x k + s • v) - ∇ f x₀, ξ k⟫_ℝ|
          ≤ ‖∇ f (x k + s • v) - ∇ f x₀‖ * ‖ξ k‖ := abs_real_inner_le_norm _ _
        _ = ‖∇ f (x k + s • v) - ∇ f x₀‖ := by rw [hξ_norm k, mul_one]
        _ ≤ ε := hgrad_bd.le
    calc |τ| * |⟪∇ f (x k + s • v) - ∇ f x₀, ξ k⟫_ℝ|
        ≤ |τ| * ε := mul_le_mul_of_nonneg_left hcs (abs_nonneg τ)
      _ < (|τ| + 1) * ε := mul_lt_mul_of_pos_right (by linarith) hε_pos
      _ = η := mul_div_cancel₀ η (by positivity)
  have hsum := hdiff_lim.add hmain_lim
  simp only [sub_add_cancel, zero_add] at hsum
  exact hsum

/-- **Boundary distance blow-up limit on bounded `C¹` domains**: for any bounded `C¹` domain
`Ω ⊆ ℝ^N` (`1 ≤ N`), sequence `x k ∈ Ω` converging to `x₀ ∈ frontier Ω`, sequence of unit vectors
`ξ k` converging to `ξ₀`, and scalar `τ ∈ ℝ`, the rescaled boundary distance satisfies
`infDist (x k + (infDist (x k) Ωᶜ * τ) • ξ k) Ωᶜ / infDist (x k) Ωᶜ →
max (1 + τ * ⟪c1InnerNormal hN Ω x₀, ξ₀⟫_ℝ) 0`. -/
theorem tendsto_infDist_compl_rescaled_of_isC1Domain {N : ℕ}
    {hN : 1 ≤ N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsC1Domain hN Ω)
    {x ξ : ℕ → EuclideanSpace ℝ (Fin N)} {x₀ ξ₀ : EuclideanSpace ℝ (Fin N)}
    (hx_mem : ∀ k, x k ∈ Ω) (hx_lim : Tendsto x atTop (𝓝 x₀)) (hx₀ : x₀ ∈ frontier Ω)
    (hξ_norm : ∀ k, ‖ξ k‖ = 1) (hξ_lim : Tendsto ξ atTop (𝓝 ξ₀)) (τ : ℝ) :
    Tendsto (fun k ↦ Metric.infDist (x k + (Metric.infDist (x k) Ωᶜ * τ) • ξ k) Ωᶜ /
        Metric.infDist (x k) Ωᶜ)
      atTop (𝓝 (max (1 + τ * ⟪c1InnerNormal hN Ω x₀, ξ₀⟫_ℝ) 0)) := by
  obtain ⟨U, f, hU, hx₀U, hf_cd, hfx₀, hf_grad, hchart⟩ :=
    exists_normalized_defining_fn_of_isC1Domain hΩ hx₀
  have hν_norm : ‖∇ f x₀‖ = 1 := by rw [hf_grad]; exact norm_c1InnerNormal hΩ hx₀
  have hx₀_compl : x₀ ∈ Ωᶜ := by simpa [hΩ.isOpen.interior_eq] using hx₀.2
  let d : ℕ → ℝ := fun k ↦ infDist (x k) Ωᶜ
  let z : ℕ → EuclideanSpace ℝ (Fin N) := fun k ↦ x k + (d k * τ) • ξ k
  have hd_pos : ∀ k, 0 < d k := fun k ↦
    (infDist_pos_iff_notMem_closure ⟨x₀, hx₀_compl⟩).mp (by
      rw [closure_compl, hΩ.isOpen.interior_eq, mem_compl_iff, not_not]
      exact hx_mem k)
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hd_pos k).le)
      (fun k ↦ infDist_le_dist_of_mem hx₀_compl) ?_
    exact Metric.tendsto_nhds.mp hx_lim |> fun h ↦ by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h ε hε] with k hk
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hk
  have hz_lim : Tendsto z atTop (𝓝 x₀) :=
    tendsto_add_scaled_unit hd_pos hd_lim hx_lim hξ_norm τ
  have hfx_div_lim : Tendsto (fun k ↦ f (x k) / d k) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let ε : ℝ := min (η / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
    have hε_lt : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨δ₀, hδ₀, hsand⟩ := infDist_compl_sandwich_of_defining_fn hΩ.isOpen hx₀
      hU hx₀U hf_cd hfx₀ hν_norm hchart hε_pos hε_lt
    filter_upwards [hx_lim.eventually (ball_mem_nhds x₀ hδ₀),
      hx_lim.eventually (hU.mem_nhds hx₀U)] with k hxk_ball hxk_U
    have hfx_pos : 0 < f (x k) := (hchart (x k) hxk_U).mp (hx_mem k)
    obtain ⟨hlo, hhi⟩ := hsand (x k) hxk_ball
    rw [max_eq_left hfx_pos.le] at hlo hhi
    have h1 : f (x k) / d k ≤ 1 + ε := by
      rw [div_le_iff₀ (hd_pos k)]
      exact (inv_mul_le_iff₀ (by linarith)).mp hlo
    have h2 : 1 - ε ≤ f (x k) / d k := by
      rw [le_div_iff₀ (hd_pos k)]
      exact (le_inv_mul_iff₀ (by linarith)).mp hhi
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (η / 2) (1 / 2)]
  have hdiff_lim := tendsto_defining_fn_diff_div hU hx₀U hf_cd hd_pos hd_lim hx_lim hξ_norm hξ_lim τ
  rw [hf_grad] at hdiff_lim
  set L : ℝ := 1 + τ * ⟪c1InnerNormal hN Ω x₀, ξ₀⟫_ℝ
  have hfz_div_lim : Tendsto (fun k ↦ f (z k) / d k) atTop (𝓝 L) := by
    have hsum := hfx_div_lim.add hdiff_lim
    refine hsum.congr fun k ↦ ?_
    rw [← add_div, add_sub_cancel]
  have hmax_lim : Tendsto (fun k ↦ max (f (z k)) 0 / d k) atTop (𝓝 (max L 0)) := by
    refine (hfz_div_lim.max tendsto_const_nhds).congr fun k ↦ ?_
    rcases le_total (f (z k)) 0 with hle | hge
    · rw [max_eq_right hle, zero_div,
        max_eq_right (div_nonpos_of_nonpos_of_nonneg hle (hd_pos k).le)]
    · rw [max_eq_left hge, max_eq_left (div_nonneg hge (hd_pos k).le)]
  rw [Metric.tendsto_nhds]
  intro η hη
  set M : ℝ := max L 0 + 1
  have _hM_pos : 0 < M := by linarith [le_max_right L 0]
  let ε : ℝ := min (1 / 4) (η / (4 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hε_lt : ε < 1 := hε_le.trans_lt (by norm_num)
  have h2εM : 2 * ε * M ≤ η / 2 := by
    have hle : ε ≤ η / (4 * M) := min_le_right _ _
    have hmul : 4 * M * ε ≤ η := (le_div_iff₀' (by positivity)).mp hle
    linarith
  obtain ⟨δ₀, hδ₀, hsand⟩ := infDist_compl_sandwich_of_defining_fn hΩ.isOpen hx₀
    hU hx₀U hf_cd hfx₀ hν_norm hchart hε_pos hε_lt
  have hinv_lo : 1 - 2 * ε ≤ (1 + ε)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
    nlinarith
  have hinv_hi : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
    rw [← one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - ε)]
    nlinarith
  filter_upwards [hz_lim.eventually (ball_mem_nhds x₀ hδ₀),
    (Metric.tendsto_nhds.mp hmax_lim) (min 1 (η / 2)) (lt_min one_pos (half_pos hη))] with
    k hzk_ball hmax_close
  obtain ⟨hlo, hhi⟩ := hsand (z k) hzk_ball
  set a : ℝ := max (f (z k)) 0 / d k
  set b : ℝ := infDist (z k) Ωᶜ / d k
  have ha_nonneg : 0 ≤ a := div_nonneg (le_max_right _ _) (hd_pos k).le
  have hmax_dist : |a - max L 0| < min 1 (η / 2) := by rwa [Real.dist_eq] at hmax_close
  have ha_le_M : a ≤ M := by linarith [(abs_lt.mp hmax_dist).2, min_le_left 1 (η / 2)]
  have hb_lo : (1 - 2 * ε) * a ≤ b := by
    have hdiv : (1 + ε)⁻¹ * a ≤ b := by
      have := div_le_div_of_nonneg_right hlo (hd_pos k).le
      rwa [mul_div_assoc] at this
    exact (mul_le_mul_of_nonneg_right hinv_lo ha_nonneg).trans hdiv
  have hb_hi : b ≤ (1 + 2 * ε) * a := by
    have hdiv : b ≤ (1 - ε)⁻¹ * a := by
      have := div_le_div_of_nonneg_right hhi (hd_pos k).le
      rwa [mul_div_assoc] at this
    exact hdiv.trans (mul_le_mul_of_nonneg_right hinv_hi ha_nonneg)
  have hba : |b - a| ≤ 2 * ε * M := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [Real.dist_eq]
  calc |b - max L 0| = |(b - a) + (a - max L 0)| := by ring_nf
    _ ≤ |b - a| + |a - max L 0| := abs_add_le _ _
    _ < η / 2 + η / 2 := by
      linarith [lt_of_lt_of_le hmax_dist (min_le_right 1 (η / 2))]
    _ = η := add_halves η

end DistanceBlowUp

/-! ### 4. `C²` collar defining functions and elliptic barrier calculus -/

section CollarDefiningFunction

private lemma exists_c2_chart_cover_with_biLipschitz {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ (k : ℕ) (U U' V : Fin k → Set (EuclideanSpace ℝ (Fin N)))
      (Φ Ψ : Fin k → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (K L_lip J₀ c_J : ℝ),
      0 < K ∧ 0 < L_lip ∧ 0 < J₀ ∧ 0 < c_J ∧
      (∀ i, IsOpen (U i) ∧ IsOpen (U' i) ∧ IsOpen (V i) ∧
        closure (U' i) ⊆ U i ∧ IsCompact (closure (U' i))) ∧
      (∀ i, MapsTo (Φ i) (U i) (V i) ∧ MapsTo (Ψ i) (V i) (U i) ∧
        LeftInvOn (Ψ i) (Φ i) (U i) ∧ RightInvOn (Ψ i) (Φ i) (V i)) ∧
      (∀ i, ContDiffOn ℝ 2 (Φ i) (U i) ∧ ContDiffOn ℝ 2 (Ψ i) (V i)) ∧
      (∀ i, ∀ x ∈ U i, x ∈ Ω ↔ 0 < (Φ i x) ⟨0, hN⟩) ∧
      (∀ i, LipschitzOnWith K.toNNReal (Φ i) (U i) ∧
        LipschitzOnWith L_lip.toNNReal (Ψ i) (V i)) ∧
      (∀ i, ∀ x ∈ U i, ‖∇ (fun z ↦ Φ i z ⟨0, hN⟩) x‖ ≠ 0) ∧
      (∀ i, ∀ y ∈ V i, |(fderiv ℝ (Ψ i) y).det| ≤ J₀ ∧ c_J ≤ |(fderiv ℝ (Ψ i) y).det|) ∧
      (∀ i, ∃ R_V > 0, ∀ z ∈ Φ i '' U' i, ∀ j : Fin N, z j ∈ Ioo (-R_V) R_V) ∧
      (∀ i, ∀ x ∈ U' i, Φ i x - (Φ i x ⟨0, hN⟩) • EuclideanSpace.single ⟨0, hN⟩ 1 ∈ V i) ∧
      (frontier Ω ⊆ ⋃ i, U' i) := by
  have hC2a : IsC2AlphaDomain hN Ω 0 := hΩ.isC2AlphaDomain_zero
  have hchart_ex : ∀ x : frontier Ω, ∃ c : C2AlphaChart hN Ω 0, c.x₀ = x.val :=
    fun x ↦ exists_c2AlphaChart hC2a x.property
  choose ch hch using hchart_ex
  have hcover0 : frontier Ω ⊆ ⋃ x : frontier Ω, (ch x).subDomain ((ch x).ρ / 4) := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have hr : (0 : ℝ) < (ch ⟨x, hx⟩).ρ / 4 := div_pos (ch ⟨x, hx⟩).hρ (by norm_num)
    have hmem := (ch ⟨x, hx⟩).mem_subDomain_self hr
    rwa [hch ⟨x, hx⟩] at hmem
  obtain ⟨t, ht⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    (fun x : frontier Ω ↦ (ch x).subDomain ((ch x).ρ / 4))
    (fun x ↦ (ch x).isOpen_subDomain _) hcover0
  let e : Fin (Fintype.card ↥t) ≃ ↥t := (Fintype.equivFin ↥t).symm
  let k : ℕ := Fintype.card ↥t
  let charts : Fin k → C2AlphaChart hN Ω 0 := fun i ↦ ch (e i).val
  have hfr_sub : frontier Ω ⊆ ⋃ i, (charts i).subDomain ((charts i).ρ / 4) := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion.mpr ⟨e.symm ⟨y, hy⟩, ?_⟩
    simpa only [charts, Equiv.apply_symm_apply] using hxy
  have hchart_props : ∀ i : Fin k,
      let ch := charts i
      let U_i := ch.subDomain (ch.ρ / 2)
      let U'_i := ch.subDomain (ch.ρ / 4)
      let V_i := ball (0 : EuclideanSpace ℝ (Fin N)) (ch.ρ / 2)
      ∃ (J_i c_i R_i : ℝ), 0 < J_i ∧ 0 < c_i ∧ 0 < R_i ∧
        closure U'_i ⊆ U_i ∧ IsCompact (closure U'_i) ∧
        (∀ x ∈ U_i, ‖∇ (fun z ↦ ch.Φ z ⟨0, hN⟩) x‖ ≠ 0) ∧
        (∀ y ∈ V_i, |(fderiv ℝ ch.Ψ y).det| ≤ J_i ∧ c_i ≤ |(fderiv ℝ ch.Ψ y).det|) ∧
        (∀ z ∈ ch.Φ '' U'_i, ∀ j : Fin N, z j ∈ Ioo (-R_i) R_i) ∧
        (∀ x ∈ U'_i, ch.Φ x - (ch.Φ x ⟨0, hN⟩) • EuclideanSpace.single ⟨0, hN⟩ 1 ∈ V_i) := by
    intro i
    dsimp only
    set ch := charts i
    set U_i := ch.subDomain (ch.ρ / 2)
    set U'_i := ch.subDomain (ch.ρ / 4)
    set V_i := ball (0 : EuclideanSpace ℝ (Fin N)) (ch.ρ / 2)
    have hρ2 : ch.ρ / 2 ≤ 2 * ch.ρ := by linarith [ch.hρ]
    have hsub_ball : U'_i ⊆ ch.Ψ '' closedBall 0 (ch.ρ / 4) := fun z hz ↦
      ⟨ch.Φ z, ball_subset_closedBall (ch.mapsTo_Φ_subDomain (ch.ρ / 4) hz),
        ch.hLeft (ch.subDomain_subset (ch.ρ / 4) hz)⟩
    have hcomp_im : IsCompact (ch.Ψ '' closedBall 0 (ch.ρ / 4)) :=
      (isCompact_closedBall 0 (ch.ρ / 4)).image_of_continuousOn
        (ch.hΨ_cd.continuousOn.mono (closedBall_subset_ball (by linarith [ch.hρ])))
    have hcl_im : closure U'_i ⊆ ch.Ψ '' closedBall 0 (ch.ρ / 4) :=
      closure_minimal hsub_ball hcomp_im.isClosed
    have hcl_cpt : IsCompact (closure U'_i) :=
      hcomp_im.of_isClosed_subset isClosed_closure hcl_im
    have hcl_sub : closure U'_i ⊆ U_i := fun x hx ↦ by
      obtain ⟨y, hy_cb, hy_eq⟩ := hcl_im hx
      have hy_b : y ∈ ball 0 (ch.ρ / 2) :=
        closedBall_subset_ball (by linarith [ch.hρ]) hy_cb
      rw [← hy_eq]
      exact ch.mapsTo_Ψ_subDomain hρ2 hy_b
    have hgrad_ne : ∀ x ∈ U_i, ‖∇ (fun z ↦ ch.Φ z ⟨0, hN⟩) x‖ ≠ 0 := by
      intro x hx
      have hxU : x ∈ ch.U := ch.subDomain_subset (ch.ρ / 2) hx
      have hΦx : ch.Φ x ∈ ball 0 (2 * ch.ρ) := ch.hΦ_maps hxU
      have hΦd := ((ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds hxU)).differentiableAt
        two_ne_zero).hasFDerivAt
      have hΨd := ((ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hΦx)).differentiableAt
        two_ne_zero).hasFDerivAt
      have hev : id =ᶠ[𝓝 (ch.Φ x)] ch.Φ ∘ ch.Ψ :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hΦx) fun y hy ↦ (ch.hRight hy).symm
      have hΦd' : HasFDerivAt ch.Φ (fderiv ℝ ch.Φ x) (ch.Ψ (ch.Φ x)) := by rwa [ch.hLeft hxU]
      have hcomp_id : (fderiv ℝ ch.Φ x).comp (fderiv ℝ ch.Ψ (ch.Φ x)) =
          ContinuousLinearMap.id ℝ _ :=
        ((hΦd'.comp (ch.Φ x) hΨd).congr_of_eventuallyEq hev).unique (hasFDerivAt_id (ch.Φ x))
      have h0 : HasFDerivAt (fun z ↦ ch.Φ z ⟨0, hN⟩)
          ((coord0CLM hN).comp (fderiv ℝ ch.Φ x)) x :=
        (coord0CLM hN).hasFDerivAt.comp x hΦd
      intro h0_eq
      rw [norm_eq_zero] at h0_eq
      let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
      have hinner :
          ⟪∇ (fun z ↦ ch.Φ z ⟨0, hN⟩) x, fderiv ℝ ch.Ψ (ch.Φ x) e₀⟫ = 1 := by
        rw [gradient, InnerProductSpace.toDual_symm_apply, h0.fderiv,
          ContinuousLinearMap.comp_apply]
        have hv := congrArg (fun T : _ →L[ℝ] _ ↦ T e₀) hcomp_id
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
        rw [hv]
        change e₀ ⟨0, hN⟩ = 1
        simp [e₀]
      rw [h0_eq, inner_zero_left] at hinner
      exact zero_ne_one hinner
    have hdet_cont : ContinuousOn (fun y ↦ |(fderiv ℝ ch.Ψ y).det|) (closedBall 0 (ch.ρ / 2)) := by
      have hfd : ContinuousOn (fderiv ℝ ch.Ψ) (ball 0 (2 * ch.ρ)) :=
        ch.hΨ_cd.continuousOn_fderiv_of_isOpen isOpen_ball one_le_two
      have hcd : Continuous (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ]
          EuclideanSpace ℝ (Fin N) ↦ |L.det|) :=
        ContinuousLinearMap.continuous_det.abs
      exact hcd.comp_continuousOn (hfd.mono (closedBall_subset_ball (by linarith [ch.hρ])))
    obtain ⟨J_i0, hJ_i0⟩ := (isCompact_closedBall 0 (ch.ρ / 2)).exists_bound_of_continuousOn
      hdet_cont
    have hdet_pos : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (ch.ρ / 2),
        0 < |(fderiv ℝ ch.Ψ y).det| := by
      intro y hy
      have hy2 : y ∈ ball 0 (2 * ch.ρ) := closedBall_subset_ball (by linarith [ch.hρ]) hy
      have hΨd := ((ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hy2)).differentiableAt
        two_ne_zero).hasFDerivAt
      have hΦd := ((ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds (ch.hΨ_maps hy2))).differentiableAt
        two_ne_zero).hasFDerivAt
      have hev : id =ᶠ[𝓝 y] ch.Φ ∘ ch.Ψ :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hy2) fun z hz ↦ (ch.hRight hz).symm
      have hcomp : (fderiv ℝ ch.Φ (ch.Ψ y)).comp (fderiv ℝ ch.Ψ y) =
          ContinuousLinearMap.id ℝ _ :=
        ((hΦd.comp y hΨd).congr_of_eventuallyEq hev).unique (hasFDerivAt_id y)
      have hcomp_lin : ((fderiv ℝ ch.Φ (ch.Ψ y)).toLinearMap.comp
          (fderiv ℝ ch.Ψ y).toLinearMap) = LinearMap.id := by
        rw [← ContinuousLinearMap.toLinearMap_comp, hcomp]; rfl
      have hmul : (fderiv ℝ ch.Φ (ch.Ψ y)).det * (fderiv ℝ ch.Ψ y).det = 1 := by
        change LinearMap.det (fderiv ℝ ch.Φ (ch.Ψ y)).toLinearMap *
          LinearMap.det (fderiv ℝ ch.Ψ y).toLinearMap = 1
        rw [← LinearMap.det_comp, hcomp_lin, LinearMap.det_id]
      exact abs_pos.mpr (right_ne_zero_of_mul_eq_one hmul)
    obtain ⟨y_min, hy_min_mem, hy_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N))
      (ch.ρ / 2)).exists_isMinOn (nonempty_closedBall.mpr (by linarith [ch.hρ])) hdet_cont
    set J_i : ℝ := max J_i0 1
    set c_i : ℝ := |(fderiv ℝ ch.Ψ y_min).det|
    have hc_i : 0 < c_i := hdet_pos y_min hy_min_mem
    have hJ_i_pos : 0 < J_i := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hR_i_pos : 0 < ch.ρ / 4 + 1 := by linarith [ch.hρ]
    refine ⟨J_i, c_i, ch.ρ / 4 + 1, hJ_i_pos, hc_i, hR_i_pos, hcl_sub, hcl_cpt,
      hgrad_ne, fun y hy ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · have h := hJ_i0 y (ball_subset_closedBall hy)
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at h
      exact h.trans (le_max_left _ _)
    · exact hy_min (ball_subset_closedBall hy)
    · intro z hz j
      obtain ⟨x, hx, rfl⟩ := hz
      rw [mem_Ioo, ← abs_lt]
      have hx2 : ch.Φ x ∈ ball 0 (ch.ρ / 4) := ch.mapsTo_Φ_subDomain (ch.ρ / 4) hx
      have hx_norm : ‖ch.Φ x‖ < ch.ρ / 4 := by simpa [mem_ball, dist_zero_right] using hx2
      exact (PiLp.norm_apply_le (ch.Φ x) j).trans_lt (hx_norm.trans (by linarith))
    · intro x hx
      have hx_ball : ch.Φ x ∈ ball 0 (ch.ρ / 4) := ch.mapsTo_Φ_subDomain (ch.ρ / 4) hx
      have hnorm : ‖ch.Φ x‖ < ch.ρ / 4 := by simpa [mem_ball, dist_zero_right] using hx_ball
      rw [mem_ball, dist_zero_right]
      have hcoord : ‖ch.Φ x ⟨0, hN⟩‖ ≤ ‖ch.Φ x‖ := PiLp.norm_apply_le (ch.Φ x) ⟨0, hN⟩
      have hsub : ‖ch.Φ x - (ch.Φ x ⟨0, hN⟩) • EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)‖ ≤
          ‖ch.Φ x‖ + ‖(ch.Φ x ⟨0, hN⟩) • EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)‖ :=
        norm_sub_le _ _
      have hsingle : ‖(ch.Φ x ⟨0, hN⟩) • EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)‖ =
          ‖ch.Φ x ⟨0, hN⟩‖ := by
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
      rw [hsingle] at hsub
      linarith
  choose J_arr c_arr R_arr hJ_pos hc_pos hR_pos hcl_sub hcl_cpt hgrad_ne hdet_bd hbox hU'V using
    hchart_props
  let K : ℝ := 1 + ∑ i : Fin k, (charts i).M
  let J₀ : ℝ := 1 + ∑ i : Fin k, J_arr i
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    obtain ⟨x₀, hx₀⟩ := hΩ.frontier_nonempty
    obtain ⟨i, -⟩ := mem_iUnion.mp (hfr_sub hx₀)
    exact Nat.not_lt_zero i.val (hk_eq ▸ i.isLt)
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk_pos
  let c_J : ℝ := Finset.univ.inf' Finset.univ_nonempty c_arr
  have hK_pos : 0 < K := by
    have : 0 ≤ ∑ i : Fin k, (charts i).M := Finset.sum_nonneg fun i _ ↦ by linarith [(charts i).hM]
    linarith
  have hJ₀_pos : 0 < J₀ := by
    have : 0 ≤ ∑ i : Fin k, J_arr i := Finset.sum_nonneg fun i _ ↦ (hJ_pos i).le
    linarith
  have hc_J_pos : 0 < c_J := by
    rw [Finset.lt_inf'_iff]
    intro i _; exact hc_pos i
  refine ⟨k, fun i ↦ (charts i).subDomain ((charts i).ρ / 2),
    fun i ↦ (charts i).subDomain ((charts i).ρ / 4),
    fun i ↦ ball 0 ((charts i).ρ / 2), fun i ↦ (charts i).Φ, fun i ↦ (charts i).Ψ,
    K, K, J₀, c_J, hK_pos, hK_pos, hJ₀_pos, hc_J_pos,
    fun i ↦ ⟨(charts i).isOpen_subDomain _, (charts i).isOpen_subDomain _, isOpen_ball,
      hcl_sub i, hcl_cpt i⟩,
    fun i ↦ ⟨(charts i).mapsTo_Φ_subDomain _,
      (charts i).mapsTo_Ψ_subDomain (by linarith [(charts i).hρ]),
      (charts i).hLeft.mono ((charts i).subDomain_subset _),
      (charts i).hRight.mono (ball_subset_ball (by linarith [(charts i).hρ]))⟩,
    fun i ↦ ⟨(charts i).hΦ_cd.mono ((charts i).subDomain_subset _),
      (charts i).hΨ_cd.mono (ball_subset_ball (by linarith [(charts i).hρ]))⟩,
    fun i x hx ↦ (charts i).hmem x ((charts i).subDomain_subset _ hx),
    fun i ↦ ⟨?_, ?_⟩, hgrad_ne, fun i y hy ↦ ⟨?_, ?_⟩,
    fun i ↦ ⟨R_arr i, hR_pos i, hbox i⟩, hU'V, hfr_sub⟩
  · have hM_le : (charts i).M ≤ K := by
      have := Finset.single_le_sum (f := fun j : Fin k ↦ (charts j).M)
        (fun j _ ↦ by linarith [(charts j).hM]) (Finset.mem_univ i)
      linarith
    exact ((charts i).hΦ_lip.mono ((charts i).subDomain_subset _)).weaken
      (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [(charts i).hM]),
        Real.coe_toNNReal _ hK_pos.le]; exact hM_le)
  · have hM_le : (charts i).M ≤ K := by
      have := Finset.single_le_sum (f := fun j : Fin k ↦ (charts j).M)
        (fun j _ ↦ by linarith [(charts j).hM]) (Finset.mem_univ i)
      linarith
    exact ((charts i).hΨ_lip.mono (ball_subset_ball (by linarith [(charts i).hρ]))).weaken
      (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [(charts i).hM]),
        Real.coe_toNNReal _ hK_pos.le]; exact hM_le)
  · have hle : J_arr i ≤ J₀ := by
      have := Finset.single_le_sum (f := fun j : Fin k ↦ J_arr j)
        (fun j _ ↦ (hJ_pos j).le) (Finset.mem_univ i)
      linarith
    exact (hdet_bd i y hy).1.trans hle
  · exact (Finset.inf'_le c_arr (Finset.mem_univ i)).trans (hdet_bd i y hy).2

private lemma exists_smooth_partition_on_compact {N k : ℕ}
    {U U' : Fin k → Set (EuclideanSpace ℝ (Fin N))}
    (hU' : ∀ i, IsOpen (U' i)) (hU'U : ∀ i, U' i ⊆ U i)
    {K_set : Set (EuclideanSpace ℝ (Fin N))} (hK_cpt : IsCompact K_set)
    (hK_cov : K_set ⊆ ⋃ i, U' i) :
    ∃ (W₁ : Set (EuclideanSpace ℝ (Fin N))) (ζ : Fin k → EuclideanSpace ℝ (Fin N) → ℝ),
      IsOpen W₁ ∧ K_set ⊆ W₁ ∧ W₁ ⊆ ⋃ i, U' i ∧
      (∀ i, ContDiff ℝ ∞ (ζ i) ∧ HasCompactSupport (ζ i) ∧ tsupport (ζ i) ⊆ U i ∧
        ∀ x, 0 ≤ ζ i x) ∧
      (∀ x ∈ W₁, ∑ i, ζ i x = 1) := by
  let W_big : Set (EuclideanSpace ℝ (Fin N)) := ⋃ i, U' i
  have hW_big : IsOpen W_big := isOpen_iUnion hU'
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_cpt, hη_tsupp⟩ :=
    hK_cpt.exists_contDiff_cutoff hW_big hK_cov
  let W₁ : Set (EuclideanSpace ℝ (Fin N)) := interior (η ⁻¹' {1})
  have hW₁_open : IsOpen W₁ := isOpen_interior
  have hW₁_sub : W₁ ⊆ W_big := interior_subset.trans fun x (hx : η x = 1) ↦
    hη_tsupp (subset_tsupport η (by simp [hx]))
  let U_cov : Option (Fin k) → Set (EuclideanSpace ℝ (Fin N)) := fun
    | none => (tsupport η)ᶜ
    | some i => U' i
  have hU_cov_open : ∀ o, IsOpen (U_cov o) := by
    rintro (_ | i)
    · exact (isClosed_tsupport η).isOpen_compl
    · exact hU' i
  have hU_cov_univ : (Set.univ : Set (EuclideanSpace ℝ (Fin N))) ⊆ ⋃ o, U_cov o := fun x _ ↦ by
    by_cases hx : x ∈ tsupport η
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hη_tsupp hx)
      exact mem_iUnion.mpr ⟨some i, hi⟩
    · exact mem_iUnion.mpr ⟨none, hx⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin N)) isClosed_univ U_cov hU_cov_open hU_cov_univ
  let ζ : Fin k → EuclideanSpace ℝ (Fin N) → ℝ := fun i x ↦ η x * χ (some i) x
  have hη_nonneg : ∀ x, 0 ≤ η x := fun x ↦ (hη_rng (mem_range_self x)).1
  refine ⟨W₁, ζ, hW₁_open, hη_one, hW₁_sub, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · have hcd : ContDiff ℝ ∞ (ζ i) := hη_cd.mul (χ (some i)).contMDiff.contDiff
    have hts_U : tsupport (ζ i) ⊆ U i := fun x hx ↦
      hU'U i (hχ (some i) (tsupport_mul_subset_right (f := η) (g := χ (some i)) hx))
    have hcpt : HasCompactSupport (ζ i) := hη_cpt.mul_right
    exact ⟨hcd, hcpt, hts_U, fun x ↦ mul_nonneg (hη_nonneg x) (χ.nonneg (some i) x)⟩
  · have hxη : η x = 1 := interior_subset hx
    have hx_ts : x ∈ tsupport η := subset_tsupport η (by simp [hxη])
    have hnone0 : χ none x = 0 := by
      by_contra hne
      exact (hχ none (subset_tsupport (χ none) hne)) hx_ts
    have hsum : ∑ o : Option (Fin k), χ o x = 1 := by
      simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one (mem_univ x)
    rw [Fintype.sum_option, hnone0, zero_add] at hsum
    simp only [ζ, hxη, one_mul]
    exact hsum

/-- **Existence of a `C²` collar defining function** on any bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`).
There exist a strip width `δ₀ > 0`, an open neighborhood `W` of `frontier Ω` containing
`closure (Metric.boundaryStrip Ω δ₀)`, a function `ρ_tilde : ℝ^N → ℝ` that is `C²` on `W` and
vanishes on `frontier Ω`, and constants `0 < c₁ ≤ c₂`, `0 < c₃ ≤ c₄`, `0 ≤ M₀` such that on
`Metric.boundaryStrip Ω δ₀`:
* `c₁ * Metric.boundaryDist Ω x ≤ ρ_tilde x ≤ c₂ * Metric.boundaryDist Ω x`;
* `c₃ ≤ ‖∇ ρ_tilde x‖ ≤ c₄`;
* `|Δ ρ_tilde x| ≤ M₀`. -/
theorem IsC2Domain.exists_collarDefiningFunction {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ (δ₀ : ℝ) (W : Set (EuclideanSpace ℝ (Fin N)))
      (ρ_tilde : EuclideanSpace ℝ (Fin N) → ℝ)
      (c₁ c₂ c₃ c₄ M₀ : ℝ),
      0 < δ₀ ∧ IsOpen W ∧ frontier Ω ⊆ W ∧
      closure (Metric.boundaryStrip Ω δ₀) ⊆ W ∧
      ContDiffOn ℝ 2 ρ_tilde W ∧
      (∀ x ∈ frontier Ω, ρ_tilde x = 0) ∧
      0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < c₃ ∧ c₃ ≤ c₄ ∧ 0 ≤ M₀ ∧
      ∀ x ∈ Metric.boundaryStrip Ω δ₀,
        c₁ * Metric.boundaryDist Ω x ≤ ρ_tilde x ∧
        ρ_tilde x ≤ c₂ * Metric.boundaryDist Ω x ∧
        c₃ ≤ ‖∇ ρ_tilde x‖ ∧
        ‖∇ ρ_tilde x‖ ≤ c₄ ∧
        |Δ ρ_tilde x| ≤ M₀ := by
  classical
  obtain ⟨k, U, U', V, Φ, Ψ, K, L_lip, J₀, c_J, _hK_pos, hL_pos, _, _, hU_props, hmaps,
    hcd, hmem, hlip, hgrad_ne, _, _, hU'V, hfr_cov⟩ :=
    exists_c2_chart_cover_with_biLipschitz hΩ
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ (hU_props i).1
  have hU'_open : ∀ i, IsOpen (U' i) := fun i ↦ (hU_props i).2.1
  have hV_open : ∀ i, IsOpen (V i) := fun i ↦ (hU_props i).2.2.1
  have hU'U : ∀ i, U' i ⊆ U i := fun i ↦ subset_closure.trans (hU_props i).2.2.2.1
  obtain ⟨W₁, ζ, hW₁_open, hfr_W₁, -, hζ_props, hζ_sum⟩ :=
    exists_smooth_partition_on_compact hU'_open (fun _ ↦ subset_rfl)
      hΩ.isCompact_frontier hfr_cov
  let ρ_tilde : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    ∑ i : Fin k, if x ∈ U i then ζ i x * (Φ i x ⟨0, hN⟩) else 0
  have hterm_cd : ∀ i : Fin k,
      ContDiff ℝ 2 (fun x ↦ if x ∈ U i then ζ i x * (Φ i x ⟨0, hN⟩) else 0) := by
    intro i
    have heq : (fun x ↦ if x ∈ U i then ζ i x * (Φ i x ⟨0, hN⟩) else 0) =
        fun x ↦ ζ i x * (if x ∈ U i then Φ i x ⟨0, hN⟩ else 0) := by
      ext x; split_ifs <;> simp
    rw [heq]
    have hΦi_cd : ContDiffOn ℝ 2 (fun x ↦ if x ∈ U i then Φ i x ⟨0, hN⟩ else 0) (U i) := by
      have hcoord : ContDiffOn ℝ 2 (fun x ↦ Φ i x ⟨0, hN⟩) (U i) :=
        (coord0CLM hN).contDiff.comp_contDiffOn (hcd i).1
      exact hcoord.congr fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ (h hx).elim
    exact hΦi_cd.contDiff_smul_of_tsupport_subset (hU_open i)
      (((hζ_props i).1.of_le (by simp)).contDiffOn) ((hζ_props i).2.2.1.trans (hU'U i))
  have hρ_cd : ContDiff ℝ 2 ρ_tilde := ContDiff.sum fun i _ ↦ hterm_cd i
  have hterm_eq_on_nhds : ∀ i : Fin k, ∀ x ∈ U i,
      (fun y ↦ if y ∈ U i then ζ i y * (Φ i y ⟨0, hN⟩) else 0) =ᶠ[𝓝 x]
        fun y ↦ ζ i y * (Φ i y ⟨0, hN⟩) := fun i x hx ↦
    Filter.eventually_of_mem ((hU_open i).mem_nhds hx) fun y hy ↦
      ite_eq_left_iff.mpr fun h ↦ (h hy).elim
  have hterm_eq_zero_nhds : ∀ i : Fin k, ∀ x, x ∉ tsupport (ζ i) →
      (fun y ↦ if y ∈ U i then ζ i y * (Φ i y ⟨0, hN⟩) else 0) =ᶠ[𝓝 x] 0 := fun i x hx ↦ by
    filter_upwards [(isClosed_tsupport (ζ i)).isOpen_compl.mem_nhds hx] with y hy
    have hζ0 : ζ i y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [hζ0]
  have hΦ_fr0 : ∀ i, ∀ x ∈ U i, x ∈ frontier Ω → Φ i x ⟨0, hN⟩ = 0 := by
    intro i x hxi hx
    have hch_mem : ∀ z ∈ U i, z ∈ Ω ↔ 0 < Φ i z ⟨0, hN⟩ := hmem i
    have hnotΩ : x ∉ Ω := by have := hx.2; rwa [hΩ.isOpen.interior_eq] at this
    have hle : Φ i x ⟨0, hN⟩ ≤ 0 := by
      by_contra hpos; push Not at hpos; exact hnotΩ ((hch_mem x hxi).mpr hpos)
    have hge : 0 ≤ Φ i x ⟨0, hN⟩ := by
      by_contra hlt; push Not at hlt
      have hcont0 : ContinuousOn (fun z ↦ Φ i z ⟨0, hN⟩) (U i) :=
        (coord0CLM hN).continuous.comp_continuousOn (hcd i).1.continuousOn
      have hop : IsOpen (U i ∩ {z | Φ i z ⟨0, hN⟩ < 0}) :=
        hcont0.isOpen_inter_preimage (hU_open i) isOpen_Iio
      obtain ⟨z, hz, hzΩ⟩ := mem_closure_iff.mp hx.1 _ hop ⟨hxi, hlt⟩
      linarith [(hch_mem z hz.1).mp hzΩ, show Φ i z ⟨0, hN⟩ < 0 from hz.2]
    linarith
  have hρ_fr0 : ∀ x ∈ frontier Ω, ρ_tilde x = 0 := fun x hx ↦ by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hxi : x ∈ U i
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hxi).elim, hΦ_fr0 i x hxi hx, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hxi h).elim]
  have hgrad_fr_pos : ∀ x ∈ frontier Ω, 0 < ‖∇ ρ_tilde x‖ := by
    intro x hx
    let ν := c1OutwardNormal hN Ω x
    have hterm_deriv : ∀ i : Fin k,
        HasGradientAt (fun y ↦ if y ∈ U i then ζ i y * (Φ i y ⟨0, hN⟩) else 0)
          ((-(ζ i x * if x ∈ U i then ‖∇ (fun z ↦ Φ i z ⟨0, hN⟩) x‖ else 0)) • ν) x := by
      intro i
      by_cases hxi : x ∈ tsupport (ζ i)
      · have hxU : x ∈ U i := hU'U i ((hζ_props i).2.2.1 hxi)
        have hΦx0 : Φ i x ⟨0, hN⟩ = 0 := hΦ_fr0 i x hxU hx
        have hν_eq : ν = -(‖∇ (fun z ↦ Φ i z ⟨0, hN⟩) x‖⁻¹ •
            ∇ (fun z ↦ Φ i z ⟨0, hN⟩) x) :=
          c1OutwardNormal_eq_of_chart hΩ.isOpen (hU_open i) (hV_open i) (hmaps i).1
            (hmaps i).2.1 (hmaps i).2.2.1 (hmaps i).2.2.2 ((hcd i).1.of_le (by norm_num))
            ((hcd i).2.of_le (by norm_num)) (hmem i) hxU hx
        have hgrad_Φi : ∇ (fun z ↦ Φ i z ⟨0, hN⟩) x =
            -(‖∇ (fun z ↦ Φ i z ⟨0, hN⟩) x‖ • ν) := by
          rw [hν_eq, smul_neg, neg_neg, smul_smul,
            mul_inv_cancel₀ (hgrad_ne i x hxU), one_smul]
        have hζd := ((hζ_props i).1.differentiable (by simp) x).hasFDerivAt
        have hΦd : DifferentiableAt ℝ (fun z ↦ Φ i z ⟨0, hN⟩) x :=
          (coord0CLM hN).differentiableAt.comp x
            (((hcd i).1.contDiffAt ((hU_open i).mem_nhds hxU)).differentiableAt two_ne_zero)
        have hmul := hζd.fun_mul hΦd.hasFDerivAt
        have hgrad_eq : HasGradientAt (fun y ↦ ζ i y * (Φ i y ⟨0, hN⟩))
            ((-(ζ i x * ‖∇ (fun z ↦ Φ i z ⟨0, hN⟩) x‖)) • ν) x := by
          rw [hasGradientAt_iff_hasFDerivAt]
          refine hmul.congr_fderiv ?_
          ext v
          simp only [add_apply, smul_apply, smul_eq_mul,
            hΦx0, zero_mul, add_zero, InnerProductSpace.toDual_apply_apply,
            real_inner_smul_left]
          have hinner_grad : ⟪∇ (fun z ↦ Φ i z ⟨0, hN⟩) x, v⟫ =
              fderiv ℝ (fun z ↦ Φ i z ⟨0, hN⟩) x v := by
            rw [gradient, InnerProductSpace.toDual_symm_apply]
          rw [← hinner_grad, hgrad_Φi, inner_neg_left, real_inner_smul_left]
          have hν_norm : ‖ν‖ = 1 := norm_c1OutwardNormal hΩ.isC1Domain hx
          rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hν_norm,
            mul_one]
          ring
        simpa only [ite_eq_left_iff.mpr (fun h ↦ (h hxU).elim)] using
          hgrad_eq.congr_of_eventuallyEq (hterm_eq_on_nhds i x hxU)
      · have hζ0 : ζ i x = 0 := image_eq_zero_of_notMem_tsupport hxi
        have hconst0 : HasGradientAt (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ))
            (0 : EuclideanSpace ℝ (Fin N)) x := by
          rw [hasGradientAt_iff_hasFDerivAt, map_zero]
          exact hasFDerivAt_const 0 x
        have hcongr := hconst0.congr_of_eventuallyEq (hterm_eq_zero_nhds i x hxi)
        have h0vec : (-(ζ i x * if x ∈ U i then ‖∇ (fun z ↦ Φ i z ⟨0, hN⟩) x‖ else 0)) • ν =
            0 := by
          simp [hζ0]
        rwa [← h0vec] at hcongr
    have hsum_grad : HasGradientAt ρ_tilde
        ((-(∑ i : Fin k, ζ i x * if x ∈ U i then ‖∇ (fun z ↦ Φ i z ⟨0, hN⟩) x‖ else 0)) • ν)
        x := by
      have hfd := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (hasGradientAt_iff_hasFDerivAt.mp (hterm_deriv i))
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfd.congr_fderiv ?_
      ext v
      simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [hsum_grad.gradient, norm_smul, Real.norm_eq_abs, abs_neg,
      norm_c1OutwardNormal hΩ.isC1Domain hx, mul_one]
    have hcoeff_pos : 0 < ∑ i : Fin k,
        ζ i x * if x ∈ U i then ‖∇ (fun z ↦ Φ i z ⟨0, hN⟩) x‖ else 0 := by
      have hsum1 := hζ_sum x (hfr_W₁ hx)
      have hne0 : ∃ i : Fin k, ζ i x ≠ 0 := by
        by_contra hall; push Not at hall; simp [hall] at hsum1
      obtain ⟨i₀, hi₀⟩ := hne0
      have hi₀_pos : 0 < ζ i₀ x := lt_of_le_of_ne ((hζ_props i₀).2.2.2 x) (Ne.symm hi₀)
      have hxi₀_U : x ∈ U i₀ := hU'U i₀ ((hζ_props i₀).2.2.1 (subset_tsupport (ζ i₀) hi₀))
      have hterm_pos : 0 < ζ i₀ x * if x ∈ U i₀ then ‖∇ (fun z ↦ Φ i₀ z ⟨0, hN⟩) x‖ else 0 := by
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hxi₀_U).elim)]
        exact mul_pos hi₀_pos
          (norm_pos_iff.mpr (by simpa [norm_eq_zero] using hgrad_ne i₀ x hxi₀_U))
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
      refine mul_nonneg ((hζ_props i).2.2.2 x) ?_
      split_ifs <;> positivity
    rw [abs_of_pos hcoeff_pos]
    exact hcoeff_pos
  have hgrad_cont : Continuous (fun x ↦ ‖∇ ρ_tilde x‖) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      (hρ_cd.continuous_fderiv (by norm_num))).norm
  obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
    hΩ.isCompact_frontier.exists_isMinOn hΩ.frontier_nonempty hgrad_cont.continuousOn
  obtain ⟨z_max, _hz_max_mem, hz_max⟩ :=
    hΩ.isCompact_frontier.exists_isMaxOn hΩ.frontier_nonempty hgrad_cont.continuousOn
  set μ₀ : ℝ := ‖∇ ρ_tilde z_min‖
  set μ₁ : ℝ := ‖∇ ρ_tilde z_max‖
  have hμ₀_pos : 0 < μ₀ := hgrad_fr_pos z_min hz_min_mem
  have hμ₀_le_μ₁ : μ₀ ≤ μ₁ := hz_max hz_min_mem
  set c₃ : ℝ := μ₀ / 2
  set c₄ : ℝ := 2 * μ₁
  have hc₃_pos : 0 < c₃ := div_pos hμ₀_pos two_pos
  have hc₃_le_c₄ : c₃ ≤ c₄ := by
    have h1 : μ₀ / 2 ≤ μ₀ := half_le_self hμ₀_pos.le
    have h2 : μ₀ ≤ 2 * μ₁ := by linarith
    exact h1.trans h2
  have hW_grad_open : IsOpen (W₁ ∩ {x | c₃ < ‖∇ ρ_tilde x‖ ∧ ‖∇ ρ_tilde x‖ < c₄}) :=
    hW₁_open.inter ((isOpen_lt continuous_const hgrad_cont).inter
      (isOpen_lt hgrad_cont continuous_const))
  have hfr_sub_Wg : frontier Ω ⊆ W₁ ∩ {x | c₃ < ‖∇ ρ_tilde x‖ ∧ ‖∇ ρ_tilde x‖ < c₄} := fun x hx ↦ by
    have h1 : μ₀ ≤ ‖∇ ρ_tilde x‖ := hz_min hx
    have h2 : ‖∇ ρ_tilde x‖ ≤ μ₁ := hz_max hx
    exact ⟨hfr_W₁ hx, lt_of_lt_of_le (half_lt_self hμ₀_pos) h1,
      lt_of_le_of_lt h2 (lt_two_mul_self (lt_of_lt_of_le hμ₀_pos hμ₀_le_μ₁))⟩
  obtain ⟨r_grad, hr_grad, hr_grad_sub⟩ :=
    hΩ.isCompact_frontier.exists_thickening_subset_open hW_grad_open hfr_sub_Wg
  set W : Set (EuclideanSpace ℝ (Fin N)) := Metric.thickening r_grad (frontier Ω)
  have hW_open : IsOpen W := Metric.isOpen_thickening
  have hW_sub : W ⊆ W₁ ∩ {x | c₃ < ‖∇ ρ_tilde x‖ ∧ ‖∇ ρ_tilde x‖ < c₄} := hr_grad_sub
  have hfr_W : frontier Ω ⊆ W := Metric.self_subset_thickening hr_grad _
  let δ₀ : ℝ := r_grad / 4
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hcl_strip_W : closure (Metric.boundaryStrip Ω δ₀) ⊆ W := by
    intro x hx
    have hle : Metric.boundaryDist Ω x ≤ δ₀ := by
      have hcb : Metric.boundaryStrip Ω δ₀ ⊆ {y | Metric.boundaryDist Ω y ≤ δ₀} := fun y hy ↦
        (Metric.mem_boundaryStrip_iff.mp hy).2.le
      exact closure_minimal hcb (isClosed_le (Metric.continuous_boundaryDist Ω) continuous_const) hx
    have hxcl : x ∈ closure Ω :=
      closure_mono (Metric.boundaryStrip_subset Ω δ₀) hx
    have hinf_eq : Metric.infDist x (frontier Ω) = Metric.boundaryDist Ω x := by
      by_cases hxΩ : x ∈ Ω
      · exact (Metric.boundaryDist_eq_infDist_frontier hΩ.ne_univ hxΩ).symm
      · have hxfr : x ∈ frontier Ω := ⟨hxcl, by rwa [hΩ.isOpen.interior_eq]⟩
        rw [Metric.infDist_zero_of_mem hxfr, Metric.boundaryDist_eq_zero_of_notMem hxΩ]
    have hlt : Metric.infDist x (frontier Ω) < r_grad := by
      rw [hinf_eq]; dsimp only [δ₀] at hle; linarith
    exact (Metric.mem_thickening_iff_infDist_lt hΩ.frontier_nonempty).mpr hlt
  have hΔ_cont : Continuous (fun x ↦ |Δ ρ_tilde x|) := hρ_cd.continuous_laplacian.abs
  have hW_cpt : IsCompact (closure (Metric.boundaryStrip Ω δ₀)) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_minimal ((Metric.boundaryStrip_subset Ω δ₀).trans subset_closure) isClosed_closure)
  obtain ⟨M_max, hM_max⟩ := hW_cpt.exists_bound_of_continuousOn hΔ_cont.continuousOn
  set M₀ : ℝ := max M_max 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  set c₁ : ℝ := min (1 / L_lip) c₄
  set c₂ : ℝ := c₄
  have hc₁_pos : 0 < c₁ := lt_min (div_pos one_pos hL_pos) (hc₃_pos.trans_le hc₃_le_c₄)
  have hc₁_le_c₂ : c₁ ≤ c₂ := min_le_right _ _
  refine ⟨δ₀, W, ρ_tilde, c₁, c₂, c₃, c₄, M₀, hδ₀_pos, hW_open, hfr_W, hcl_strip_W,
    hρ_cd.contDiffOn, hρ_fr0, hc₁_pos, hc₁_le_c₂, hc₃_pos, hc₃_le_c₄, hM₀_nn,
    fun x hx ↦ ?_⟩
  have hxΩ : x ∈ Ω := (Metric.mem_boundaryStrip_iff.mp hx).1
  have hxδ : Metric.boundaryDist Ω x < δ₀ := (Metric.mem_boundaryStrip_iff.mp hx).2
  have hxW : x ∈ W := hcl_strip_W (subset_closure hx)
  have hx_grad := (hW_sub hxW).2
  have hc₃_le : c₃ ≤ ‖∇ ρ_tilde x‖ := hx_grad.1.le
  have h_le_c₄ : ‖∇ ρ_tilde x‖ ≤ c₄ := hx_grad.2.le
  have hΔ_le : |Δ ρ_tilde x| ≤ M₀ := by
    have h := hM_max x (subset_closure hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hdist_eq : Metric.boundaryDist Ω x = Metric.infDist x (frontier Ω) :=
    Metric.boundaryDist_eq_infDist_frontier hΩ.ne_univ hxΩ
  obtain ⟨p, hp_fr, hp_dist⟩ :=
    isClosed_frontier.exists_infDist_eq_dist hΩ.frontier_nonempty x
  have hxp_dist : dist x p = Metric.boundaryDist Ω x := by rw [← hp_dist, hdist_eq]
  have hseg_W : segment ℝ p x ⊆ W := by
    intro z hz
    have hz_inf : Metric.infDist z (frontier Ω) < r_grad := by
      calc Metric.infDist z (frontier Ω) ≤ dist z p := Metric.infDist_le_dist_of_mem hp_fr
        _ ≤ dist x p := by
            have hmem := mem_closedBall.mp (segment_subset_closedBall_left p x hz)
            rwa [dist_comm x p]
        _ = Metric.boundaryDist Ω x := hxp_dist
        _ < δ₀ := hxδ
        _ < r_grad := by dsimp only [δ₀]; linarith
    exact (Metric.mem_thickening_iff_infDist_lt hΩ.frontier_nonempty).mpr hz_inf
  have hmvt : ‖ρ_tilde x - ρ_tilde p‖ ≤ c₄ * ‖x - p‖ := by
    refine (convex_segment p x).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hρ_cd.differentiable (by norm_num) z)
      (fun z hz ↦ ?_) (left_mem_segment ℝ p x) (right_mem_segment ℝ p x)
    have hgz := (hW_sub (hseg_W hz)).2.2
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]
    exact hgz.le
  have hρ_pos : 0 ≤ ρ_tilde x := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hxi : x ∈ U i
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hxi).elim]
      exact mul_nonneg ((hζ_props i).2.2.2 x) ((hmem i x hxi).mp hxΩ).le
    · rw [ite_eq_right_iff.mpr fun h ↦ (hxi h).elim]
  have h_upper : ρ_tilde x ≤ c₂ * Metric.boundaryDist Ω x := by
    rw [hρ_fr0 p hp_fr, sub_zero, Real.norm_eq_abs, abs_of_nonneg hρ_pos, ← dist_eq_norm,
      hxp_dist] at hmvt
    exact hmvt
  have h_lower : c₁ * Metric.boundaryDist Ω x ≤ ρ_tilde x := by
    have hsum1 : ∑ i : Fin k, ζ i x = 1 := hζ_sum x (hW_sub hxW).1
    have hterm_ge : ∀ i : Fin k,
        (1 / L_lip) * Metric.boundaryDist Ω x * ζ i x ≤
          if x ∈ U i then ζ i x * (Φ i x ⟨0, hN⟩) else 0 := by
      intro i
      by_cases hζ0 : ζ i x = 0
      · by_cases hxi : x ∈ U i <;> simp [hζ0, hxi]
      · have hxU' : x ∈ U' i := (hζ_props i).2.2.1 (subset_tsupport (ζ i) hζ0)
        have hxU : x ∈ U i := hU'U i hxU'
        rw [ite_eq_left_iff.mpr fun h ↦ (h hxU).elim]
        let y : EuclideanSpace ℝ (Fin N) := Φ i x
        let y' : EuclideanSpace ℝ (Fin N) := y - (y ⟨0, hN⟩) • EuclideanSpace.single ⟨0, hN⟩ 1
        have hyV : y ∈ V i := (hmaps i).1 hxU
        have hy'V : y' ∈ V i := hU'V i x hxU'
        have hΨy'U : Ψ i y' ∈ U i := (hmaps i).2.1 hy'V
        have hΦΨ0 : Φ i (Ψ i y') ⟨0, hN⟩ = 0 := by
          rw [(hmaps i).2.2.2 hy'V]
          simp [y']
        have hΨy'_notΩ : Ψ i y' ∉ Ω := by
          rw [hmem i _ hΨy'U, hΦΨ0]
          exact lt_irrefl 0
        have hρ_le_dist : Metric.boundaryDist Ω x ≤ dist x (Ψ i y') :=
          Metric.boundaryDist_le_dist_of_notMem hΨy'_notΩ
        have hx_eq : x = Ψ i y := ((hmaps i).2.2.1 hxU).symm
        have hlip_Ψ : dist (Ψ i y) (Ψ i y') ≤ L_lip * dist y y' := by
          have h := (hlip i).2.dist_le_mul y hyV y' hy'V
          rwa [Real.coe_toNNReal L_lip hL_pos.le] at h
        have hdist_yy' : dist y y' = y ⟨0, hN⟩ := by
          rw [dist_eq_norm, show y - y' = (y ⟨0, hN⟩) • EuclideanSpace.single (⟨0, hN⟩ : Fin N) 1
              by simp [y'],
            norm_smul, Real.norm_of_nonneg ((hmem i x hxU).mp hxΩ).le,
            PiLp.norm_single, norm_one, mul_one]
        have hdist_le : Metric.boundaryDist Ω x ≤ L_lip * (Φ i x ⟨0, hN⟩) := by
          calc Metric.boundaryDist Ω x ≤ dist x (Ψ i y') := hρ_le_dist
            _ = dist (Ψ i y) (Ψ i y') := by rw [← hx_eq]
            _ ≤ L_lip * dist y y' := hlip_Ψ
            _ = L_lip * (Φ i x ⟨0, hN⟩) := by rw [hdist_yy']
        have hdiv : (1 / L_lip) * Metric.boundaryDist Ω x ≤ Φ i x ⟨0, hN⟩ := by
          rw [one_div, inv_mul_le_iff₀ hL_pos]
          exact hdist_le
        calc (1 / L_lip) * Metric.boundaryDist Ω x * ζ i x
            ≤ Φ i x ⟨0, hN⟩ * ζ i x :=
              mul_le_mul_of_nonneg_right hdiv ((hζ_props i).2.2.2 x)
          _ = ζ i x * Φ i x ⟨0, hN⟩ := mul_comm _ _
    have hsum_ge : (1 / L_lip) * Metric.boundaryDist Ω x ≤ ρ_tilde x := by
      calc (1 / L_lip) * Metric.boundaryDist Ω x
          = ∑ i : Fin k, (1 / L_lip) * Metric.boundaryDist Ω x * ζ i x := by
            rw [← Finset.mul_sum, hsum1, mul_one]
        _ ≤ ρ_tilde x := Finset.sum_le_sum fun i _ ↦ hterm_ge i
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Metric.boundaryDist_nonneg Ω x)).trans
      hsum_ge
  exact ⟨h_lower, h_upper, hc₃_le, h_le_c₄, hΔ_le⟩

end CollarDefiningFunction

end PaperLib.PDE
