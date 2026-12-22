/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.BallFlattening
public import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceHardy
public import PaperLib.Analysis.HigherOrderElliptic.WholeSpaceMihlin

import PaperLib.Analysis.HigherOrderElliptic.BallBoundaryChart
import PaperLib.Analysis.HigherOrderElliptic.BallInteriorChart
import PaperLib.Analysis.HigherOrderElliptic.BallPartition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global Unit-Ball Dirichlet Parametrix Assembly and Shifted Resolvent

This module assembles the local interior and boundary parametrix charts on the unit ball
`B = Metric.ball 0 1 ⊂ ℝ^{d+1}` via a finite `C^∞` partition of unity with dominating cutoffs to
construct the global shifted Dirichlet resolvent `(L_a + ζ I)⁻¹` and global `μ`-weighted Sobolev
a priori estimate on `W^{2m,p}(B) ∩ W_0^{m,p}(B)`:

1. `unitBall_dirichlet_resolvent_with_apriori_of_halfSpace`: produces `μ₀ ≥ 1` and `C ≥ 0` such
   that for all `μ ≥ μ₀`, the shifted operator `L_a + μ^{2m} I` admits a bounded two-sided
   Dirichlet resolvent `R : L^p(B) →L[ℂ] W^{2m,p}(B) ∩ W_0^{m,p}(B)` together with the global
   `μ`-weighted a priori Sobolev bound.
2. `unitBall_dirichlet_resolvent_of_halfSpace`: concludes existence of `ζ₀ > 0` such that
   `L_a + ζ I` admits a bounded two-sided Dirichlet resolvent on the unit ball for all `ζ ≥ ζ₀`.
3. `ball_dirichlet_resolvent_of_halfSpace`: extends the shifted Dirichlet resolvent to an
   arbitrary open ball `Metric.ball x₀ r` (`r > 0`) by affine scaling.

All results are proved unconditionally under standard Lean axioms.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev unitBallOpen (N : ℕ) : Opens (Euc N) :=
  ⟨Metric.ball (0 : Euc N) 1, Metric.isOpen_ball⟩

/-! ### 1. Finite Chart Cover and Partition-of-Unity Identities -/

section ChartCover

private def UnitBallChartProp {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    (W : Set (Euc (d + 1))) : Prop :=
  IsOpen W ∧
    ∀ {η χ : Euc (d + 1) → ℝ}
      (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η),
      ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport η ⊆ interior (χ ⁻¹' {1}) → tsupport χ ⊆ W →
      ∃ (μ₁ C_K C₁ C₂ : ℝ), 1 ≤ μ₁ ∧ 0 ≤ C_K ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        ∀ {μ : ℝ}, μ₁ ≤ μ →
          (∃ (Q : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
              dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m)
            (K : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
              Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))),
            (∀ f,
              ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd (Q f).val +
                ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q f).val =
                mulCutoffLpL (unitBallOpen (d + 1)) p hη hη_cpt f + K f) ∧
            ‖K‖ ≤ C_K / μ) ∧
          (∀ u u_η : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m,
            (ComplexWkp.toLp u_η.val : Euc (d + 1) → ℂ)
              =ᵐ[volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)]
              (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u.val x) →
            ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
              μ ^ (2 * m - MultiIndex.degree γ.val) *
                ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖ ≤
            C₁ * ‖ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
                ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
            (C₂ / μ) * ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
              μ ^ (2 * m - MultiIndex.degree γ.val) *
                ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖)

private lemma exists_unitBallChartProp_at_point {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (hHS : ∀ (c : MultiIndex (d + 1) → ℂ) (_hc : IsStronglyEllipticConst m c),
      ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ →
        ∃ R : Lp ℂ p (volume.restrict (halfSpaceOpen d : Set (Euc (d + 1)))) →L[ℂ]
            dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
          (∀ f,
            ellipticOpLpL (halfSpaceOpen d) p m
              (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
              (fun α _ ↦ by
                split_ifs
                · exact memLp_top_const (c α)
                · exact memLp_top_const (0 : ℂ)) (R f).val +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f) ∧
          (∀ u : dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
            R (ellipticOpLpL (halfSpaceOpen d) p m
                (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
                (fun α _ ↦ by
                  split_ifs
                  · exact memLp_top_const (c α)
                  · exact memLp_top_const (0 : ℂ)) u.val +
                ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
          (∀ (α : MultiIndex (d + 1)) (hα : MultiIndex.degree α ≤ 2 * m) (f),
            μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f).val‖ ≤ C * ‖f‖))
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    (ha_cont : ∀ α : MultiIndex (d + 1), MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall (0 : Euc (d + 1)) 1))
    (hell : IsStronglyEllipticOn (Metric.ball (0 : Euc (d + 1)) 1) m a)
    {x : Euc (d + 1)} (hx : x ∈ Metric.closedBall (0 : Euc (d + 1)) 1) :
    ∃ W : Set (Euc (d + 1)), x ∈ W ∧ UnitBallChartProp (p := p) a ha_bdd W := by
  have hnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  rcases lt_or_eq_of_le hnorm with hlt | heq
  · have hxB : x ∈ Metric.ball (0 : Euc (d + 1)) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hlt
    have hex := exists_interiorChart_parametrix_and_apriori (Nat.succ_pos d) hm hp1 hp_top a
      ha_bdd ha_cont hell hxB
    have hsp := Classical.choose_spec hex
    exact ⟨Classical.choose hex, hsp.2.1, hsp.1, hsp.2.2.2⟩
  · have hex := exists_boundaryChart_parametrix_and_apriori hm hp_top hHS a ha_bdd ha_cont hell heq
    have hsp := Classical.choose_spec hex
    exact ⟨Classical.choose hex, hsp.2.1, hsp.1, hsp.2.2⟩

private lemma exists_finite_unitBallChart_cover {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (hHS : ∀ (c : MultiIndex (d + 1) → ℂ) (_hc : IsStronglyEllipticConst m c),
      ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ →
        ∃ R : Lp ℂ p (volume.restrict (halfSpaceOpen d : Set (Euc (d + 1)))) →L[ℂ]
            dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
          (∀ f,
            ellipticOpLpL (halfSpaceOpen d) p m
              (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
              (fun α _ ↦ by
                split_ifs
                · exact memLp_top_const (c α)
                · exact memLp_top_const (0 : ℂ)) (R f).val +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f) ∧
          (∀ u : dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
            R (ellipticOpLpL (halfSpaceOpen d) p m
                (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
                (fun α _ ↦ by
                  split_ifs
                  · exact memLp_top_const (c α)
                  · exact memLp_top_const (0 : ℂ)) u.val +
                ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
          (∀ (α : MultiIndex (d + 1)) (hα : MultiIndex.degree α ≤ 2 * m) (f),
            μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f).val‖ ≤ C * ‖f‖))
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    (ha_cont : ∀ α : MultiIndex (d + 1), MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall (0 : Euc (d + 1)) 1))
    (hell : IsStronglyEllipticOn (Metric.ball (0 : Euc (d + 1)) 1) m a) :
    ∃ (M : ℕ) (W : Fin M → Set (Euc (d + 1))),
      (∀ i, UnitBallChartProp (p := p) a ha_bdd (W i)) ∧
      Metric.closedBall (0 : Euc (d + 1)) 1 ⊆ ⋃ i, W i := by
  let K : Set (Euc (d + 1)) := Metric.closedBall (0 : Euc (d + 1)) 1
  have hpt : ∀ x : K, ∃ W : Set (Euc (d + 1)), x.val ∈ W ∧ UnitBallChartProp (p := p) a ha_bdd W :=
    fun x ↦ exists_unitBallChartProp_at_point hm hp1 hp_top hHS a ha_bdd ha_cont hell x.property
  let Wx : K → Set (Euc (d + 1)) := fun x ↦ Classical.choose (hpt x)
  have hWx_mem : ∀ x : K, x.val ∈ Wx x := fun x ↦ (Classical.choose_spec (hpt x)).1
  have hWx_prop : ∀ x : K, UnitBallChartProp (p := p) a ha_bdd (Wx x) :=
    fun x ↦ (Classical.choose_spec (hpt x)).2
  have hcov : K ⊆ ⋃ x : K, Wx x := fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hWx_mem ⟨x, hx⟩⟩
  have hfin := (isCompact_closedBall (0 : Euc (d + 1)) 1).elim_finite_subcover Wx
    (fun x ↦ (hWx_prop x).1) hcov
  let F : Finset K := Classical.choose hfin
  have hF : K ⊆ ⋃ x ∈ F, Wx x := Classical.choose_spec hfin
  let e : Fin F.card ≃ {x : K // x ∈ F} := F.equivFin.symm
  refine ⟨F.card, fun i ↦ Wx (e i).val, fun i ↦ hWx_prop (e i).val, fun x hx ↦ ?_⟩
  have hxF := hF hx
  simp only [Set.mem_iUnion, exists_prop] at hxF
  rcases hxF with ⟨y, hyF, hxy⟩
  refine Set.mem_iUnion.2 ⟨e.symm ⟨y, hyF⟩, ?_⟩
  simpa [e] using hxy

private lemma coeFn_finset_sum_lp {N : ℕ} {ι : Type*} {ν : Measure (Euc N)} {p : ℝ≥0∞}
    (s : Finset ι) (F : ι → Lp ℂ p ν) :
    ((∑ i ∈ s, F i : Lp ℂ p ν) : Euc N → ℂ) =ᵐ[ν] fun x ↦ ∑ i ∈ s, (F i : Euc N → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero ℂ p ν
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ t, F i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma sum_mulCutoffLpL_eq_self {N M : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {η : Fin M → Euc N → ℝ} (hη : ∀ i, ContDiff ℝ ∞ (η i))
    (hη_cpt : ∀ i, HasCompactSupport (η i))
    (hsum : ∀ x ∈ Metric.closedBall (0 : Euc N) 1, ∑ i, η i x = 1)
    (f : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc N) 1))) :
    ∑ i : Fin M, mulCutoffLpL (unitBallOpen N) p (hη i) (hη_cpt i) f = f := by
  let ν := volume.restrict (Metric.ball (0 : Euc N) 1)
  have hcut : ∀ᵐ x ∂ν, ∀ i : Fin M,
      (mulCutoffLpL (unitBallOpen N) p (hη i) (hη_cpt i) f : Euc N → ℂ) x =
        (η i x : ℂ) * f x :=
    ae_all_iff.2 fun i ↦ coeFn_mulCutoffLpL_ae (unitBallOpen N) p (hη i) (hη_cpt i) f
  refine Lp.ext ?_
  filter_upwards [coeFn_finset_sum_lp Finset.univ
      (fun i ↦ mulCutoffLpL (unitBallOpen N) p (hη i) (hη_cpt i) f),
    hcut, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x h1 h2 hxB
  rw [h1]
  have hrew : ∑ i : Fin M, (mulCutoffLpL (unitBallOpen N) p (hη i) (hη_cpt i) f : Euc N → ℂ) x =
      (∑ i : Fin M, (η i x : ℂ)) * f x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ h2 i
  rw [hrew, ← Complex.ofReal_sum, hsum x (Metric.ball_subset_closedBall hxB),
    Complex.ofReal_one, one_mul]

private lemma exists_dirichlet_partition_ops {N m M : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {η : Fin M → Euc N → ℝ} (hη : ∀ i, ContDiff ℝ ∞ (η i))
    (hη_cpt : ∀ i, HasCompactSupport (η i))
    (hsum : ∀ x ∈ Metric.closedBall (0 : Euc N) 1, ∑ i, η i x = 1) :
    ∃ T : Fin M →
        dirichletDomainSubmodule volume (unitBallOpen N) p m →L[ℂ]
          dirichletDomainSubmodule volume (unitBallOpen N) p m,
      (∀ i u, (ComplexWkp.toLp (T i u).val : Euc N → ℂ)
        =ᵐ[volume.restrict (Metric.ball (0 : Euc N) 1)]
        fun x ↦ (η i x : ℂ) * ComplexWkp.toLp u.val x) ∧
      (∀ u, ∑ i : Fin M, T i u = u) := by
  let B := unitBallOpen N
  let ν := volume.restrict (Metric.ball (0 : Euc N) 1)
  have hex : ∀ i : Fin M,
      ∃ Ti : dirichletDomainSubmodule volume B p m →L[ℂ] dirichletDomainSubmodule volume B p m,
        ∀ u, (ComplexWkp.toLp (Ti u).val : Euc N → ℂ) =ᵐ[ν]
          (B : Set (Euc N)).indicator (fun x ↦ (η i x : ℂ) * ComplexWkp.toLp u.val x) := fun i ↦
    exists_mulCutoffDirichletL (U := B) (V := B) (p := p) (m := m) (hη i) (hη_cpt i)
      Set.inter_subset_left Set.inter_subset_left
  let T : Fin M → dirichletDomainSubmodule volume B p m →L[ℂ]
      dirichletDomainSubmodule volume B p m := fun i ↦ Classical.choose (hex i)
  have hT_ae : ∀ i u, (ComplexWkp.toLp (T i u).val : Euc N → ℂ) =ᵐ[ν]
      fun x ↦ (η i x : ℂ) * ComplexWkp.toLp u.val x := fun i u ↦ by
    filter_upwards [Classical.choose_spec (hex i) u,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x h1 hxB
    exact h1.trans (Set.indicator_of_mem hxB _)
  refine ⟨T, hT_ae, fun u ↦ ?_⟩
  apply Subtype.ext
  apply ComplexWkp.toLp_injective
  have hval : (∑ i : Fin M, T i u : dirichletDomainSubmodule volume B p m).val =
      ∑ i : Fin M, (T i u).val := by
    change ((dirichletDomainSubmodule volume B p m).toSubmodule.subtype
      (∑ i : Fin M, T i u)) = _
    rw [map_sum]
    rfl
  rw [hval, map_sum]
  refine Lp.ext ?_
  have hall : ∀ᵐ x ∂ν, ∀ i : Fin M,
      (ComplexWkp.toLp (T i u).val : Euc N → ℂ) x = (η i x : ℂ) * ComplexWkp.toLp u.val x :=
    ae_all_iff.2 fun i ↦ hT_ae i u
  filter_upwards [coeFn_finset_sum_lp Finset.univ (fun i ↦ ComplexWkp.toLp (T i u).val),
    hall, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x h1 h2 hxB
  rw [h1]
  have hrew : ∑ i : Fin M, (ComplexWkp.toLp (T i u).val : Euc N → ℂ) x =
      (∑ i : Fin M, (η i x : ℂ)) * ComplexWkp.toLp u.val x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ h2 i
  rw [hrew, ← Complex.ofReal_sum, hsum x (Metric.ball_subset_closedBall hxB),
    Complex.ofReal_one, one_mul]

end ChartCover

/-! ### 2. Global A Priori Estimate, Injectivity, and Neumann Parametrix Inversion -/

section GlobalAssembly

private lemma global_apriori_of_partition {d m M : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    (T : Fin M →
      dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m →L[ℂ]
        dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m)
    (hT_sum : ∀ u, ∑ i : Fin M, T i u = u)
    (C₁ C₂ : Fin M → ℝ) (hC₁_nn : ∀ i, 0 ≤ C₁ i) (hC₂_nn : ∀ i, 0 ≤ C₂ i)
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_abs : 2 * (∑ i : Fin M, C₂ i) ≤ μ)
    (hloc : ∀ (i : Fin M) (u : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m),
      ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) (T i u).val‖ ≤
      C₁ i * ‖ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
      (C₂ i / μ) * ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖)
    (u : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m) :
    ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
      μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖ ≤
    (2 * ∑ i : Fin M, C₁ i) *
      ‖ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ := by
  let _ := hC₁_nn
  let S : ℝ := ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
    μ ^ (2 * m - MultiIndex.degree γ.val) *
      ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖
  let Fnorm : ℝ := ‖ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun γ _ ↦ by positivity
  have hu_sum : u.val = ∑ i : Fin M, (T i u).val := by
    have h1 := congrArg Subtype.val (hT_sum u).symm
    have h2 : (∑ i : Fin M, T i u :
        dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m).val =
        ∑ i : Fin M, (T i u).val := by
      change ((dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m).toSubmodule.subtype
        (∑ i : Fin M, T i u)) = _
      rw [map_sum]
      rfl
    exact h1.trans h2
  have hS_le_sum : S ≤ ∑ i : Fin M, ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
      μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) (T i u).val‖ := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hu_sum, map_sum]
    exact norm_sum_le _ _
  have hsum_le : ∑ i : Fin M, ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
      μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) (T i u).val‖ ≤
      (∑ i : Fin M, C₁ i) * Fnorm + ((∑ i : Fin M, C₂ i) / μ) * S := by
    calc ∑ i : Fin M, ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
            μ ^ (2 * m - MultiIndex.degree γ.val) *
              ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) (T i u).val‖
        ≤ ∑ i : Fin M, (C₁ i * Fnorm + (C₂ i / μ) * S) :=
          Finset.sum_le_sum fun i _ ↦ hloc i u
      _ = (∑ i : Fin M, C₁ i) * Fnorm + ((∑ i : Fin M, C₂ i) / μ) * S := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div]
  have hC2_div : (∑ i : Fin M, C₂ i) / μ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hμ_pos two_pos]
    have _ : 0 ≤ ∑ i : Fin M, C₂ i := Finset.sum_nonneg fun i _ ↦ hC₂_nn i
    linarith
  have habs : ((∑ i : Fin M, C₂ i) / μ) * S ≤ (1 / 2) * S :=
    mul_le_mul_of_nonneg_right hC2_div hS_nn
  have hcomb : S ≤ (∑ i : Fin M, C₁ i) * Fnorm + (1 / 2) * S :=
    (hS_le_sum.trans hsum_le).trans (add_le_add le_rfl habs)
  change S ≤ (2 * ∑ i : Fin M, C₁ i) * Fnorm
  linarith

private lemma eq_zero_of_apriori_shifted_eq_zero {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    {C μ : ℝ} (hμ_pos : 0 < μ)
    (u : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m)
    (hap : ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖ ≤
      C * ‖ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖)
    (hLu : ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val = 0) :
    u = 0 := by
  have hS0 : ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
      μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖ ≤ 0 := by
    simpa [hLu] using hap
  let γ₀ : {γ // γ ∈ multiIndicesLe (d + 1) (2 * m)} :=
    ⟨0, zero_mem_multiIndicesLe (d + 1) (2 * m)⟩
  have hterm_le : μ ^ (2 * m - MultiIndex.degree γ₀.val) *
      ‖weakMultiDeriv γ₀.val (mem_multiIndicesLe.1 γ₀.property) u.val‖ ≤ 0 :=
    (Finset.single_le_sum (f := fun γ : {γ // γ ∈ multiIndicesLe (d + 1) (2 * m)} ↦
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖)
      (fun _ _ ↦ by positivity) (Finset.mem_attach _ γ₀)).trans hS0
  have hμpow : 0 < μ ^ (2 * m - MultiIndex.degree γ₀.val) := by positivity
  have hnorm0 : ‖weakMultiDeriv γ₀.val (mem_multiIndicesLe.1 γ₀.property) u.val‖ ≤ 0 :=
    nonpos_of_mul_nonpos_right hterm_le hμpow
  have hweak0 : weakMultiDeriv (0 : MultiIndex (d + 1)) (by simp) u.val = 0 :=
    norm_le_zero_iff.1 hnorm0
  rw [weakMultiDeriv_zero (2 * m) u.val] at hweak0
  apply Subtype.ext
  change u.val = 0
  exact ComplexWkp.toLp_injective (by rw [hweak0, map_zero])

private lemma shifted_ellipticOpLpL_finset_sum {N m M : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : Opens (Euc N)) (a : MultiIndex N → Euc N → ℂ)
    (ha_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (B : Set (Euc N))))
    (ζ : ℂ) (u : Fin M → ComplexWkp volume B p (2 * m)) :
    ellipticOpLpL B p m a ha_bdd (∑ i : Fin M, u i) +
        ζ • ComplexWkp.toLp (∑ i : Fin M, u i) =
      ∑ i : Fin M, (ellipticOpLpL B p m a ha_bdd (u i) + ζ • ComplexWkp.toLp (u i)) := by
  let L : ComplexWkp volume B p (2 * m) →ₗ[ℂ] Lp ℂ p (volume.restrict (B : Set (Euc N))) :=
    (ellipticOpLpL B p m a ha_bdd).toLinearMap + ζ • ComplexWkp.toLp.toLinearMap
  exact map_sum L u Finset.univ

private lemma shifted_ellipticOpLpL_sub {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : Opens (Euc N)) (a : MultiIndex N → Euc N → ℂ)
    (ha_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (B : Set (Euc N))))
    (ζ : ℂ) (u v : ComplexWkp volume B p (2 * m)) :
    ellipticOpLpL B p m a ha_bdd (u - v) + ζ • ComplexWkp.toLp (u - v) =
      (ellipticOpLpL B p m a ha_bdd u + ζ • ComplexWkp.toLp u) -
        (ellipticOpLpL B p m a ha_bdd v + ζ • ComplexWkp.toLp v) := by
  let L : ComplexWkp volume B p (2 * m) →ₗ[ℂ] Lp ℂ p (volume.restrict (B : Set (Euc N))) :=
    (ellipticOpLpL B p m a ha_bdd).toLinearMap + ζ • ComplexWkp.toLp.toLinearMap
  exact map_sub L u v

private lemma left_inv_of_right_inv_and_apriori {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    {C μ : ℝ} (hμ_pos : 0 < μ)
    (R : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
      dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m)
    (hR_right : ∀ f,
      ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd (R f).val +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f)
    (hap : ∀ u : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m,
      ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖ ≤
      C * ‖ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖)
    (u : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m) :
    R (ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u := by
  let B := unitBallOpen (d + 1)
  let Lu := ellipticOpLpL B p m a ha_bdd u.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val
  have hsub : (R Lu - u).val = (R Lu).val - u.val :=
    (dirichletDomainSubmodule volume B p m).toSubmodule.coe_sub (R Lu) u
  have hdiff : ellipticOpLpL B p m a ha_bdd (R Lu - u).val +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R Lu - u).val = 0 := by
    rw [hsub]
    calc ellipticOpLpL B p m a ha_bdd ((R Lu).val - u.val) +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp ((R Lu).val - u.val)
        = (ellipticOpLpL B p m a ha_bdd (R Lu).val +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R Lu).val) - Lu :=
          shifted_ellipticOpLpL_sub B a ha_bdd ((μ : ℂ) ^ (2 * m)) (R Lu).val u.val
      _ = Lu - Lu := by rw [hR_right Lu]
      _ = 0 := sub_self Lu
  exact sub_eq_zero.1 (eq_zero_of_apriori_shifted_eq_zero a ha_bdd hμ_pos (R Lu - u)
    (hap (R Lu - u)) hdiff)

private lemma sum_parametrix_eq_id_add_sum_rem {d m M : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    {η : Fin M → Euc (d + 1) → ℝ} (hη : ∀ i, ContDiff ℝ ∞ (η i))
    (hη_cpt : ∀ i, HasCompactSupport (η i))
    (hsum : ∀ x ∈ Metric.closedBall (0 : Euc (d + 1)) 1, ∑ i, η i x = 1)
    {C_K : Fin M → ℝ} {μ : ℝ} (hμ_pos : 0 < μ)
    (hμ_K : 2 * (∑ i : Fin M, C_K i) ≤ μ)
    (hCK_nn : ∀ i, 0 ≤ C_K i)
    (Q : Fin M → Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
      dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m)
    (K : Fin M → Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    (hQK : ∀ i f,
      ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd (Q i f).val +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q i f).val =
        mulCutoffLpL (unitBallOpen (d + 1)) p (hη i) (hη_cpt i) f + K i f)
    (hK_norm : ∀ i, ‖K i‖ ≤ C_K i / μ) :
    (∀ f,
      ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd ((∑ i : Fin M, Q i) f).val +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp ((∑ i : Fin M, Q i) f).val =
        (ContinuousLinearMap.id ℂ
            (Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))) +
          ∑ i : Fin M, K i) f) ∧
    ‖∑ i : Fin M, K i‖ ≤ 1 / 2 := by
  let B := unitBallOpen (d + 1)
  refine ⟨fun f ↦ ?_, ?_⟩
  · have hval : ((∑ i : Fin M, Q i) f).val = ∑ i : Fin M, (Q i f).val := by
      have h1 : (∑ i : Fin M, Q i) f = ∑ i : Fin M, Q i f := sum_apply Finset.univ Q f
      rw [h1]
      change ((dirichletDomainSubmodule volume B p m).toSubmodule.subtype
        (∑ i : Fin M, Q i f)) = _
      rw [map_sum]
      rfl
    have hsum1 : ellipticOpLpL B p m a ha_bdd ((∑ i : Fin M, Q i) f).val +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp ((∑ i : Fin M, Q i) f).val =
        ∑ i : Fin M, (ellipticOpLpL B p m a ha_bdd (Q i f).val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q i f).val) := by
      rw [hval]
      exact shifted_ellipticOpLpL_finset_sum B a ha_bdd ((μ : ℂ) ^ (2 * m)) (fun i ↦ (Q i f).val)
    have hrew : ∑ i : Fin M,
        (ellipticOpLpL B p m a ha_bdd (Q i f).val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q i f).val) =
        ∑ i : Fin M, (mulCutoffLpL B p (hη i) (hη_cpt i) f + K i f) :=
      Finset.sum_congr rfl fun i _ ↦ hQK i f
    calc ellipticOpLpL B p m a ha_bdd ((∑ i : Fin M, Q i) f).val +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp ((∑ i : Fin M, Q i) f).val
        = ∑ i : Fin M, (mulCutoffLpL B p (hη i) (hη_cpt i) f + K i f) := hsum1.trans hrew
      _ = (∑ i : Fin M, mulCutoffLpL B p (hη i) (hη_cpt i) f) + ∑ i : Fin M, K i f :=
          Finset.sum_add_distrib
      _ = f + ∑ i : Fin M, K i f := by rw [sum_mulCutoffLpL_eq_self hη hη_cpt hsum f]
      _ = (ContinuousLinearMap.id ℂ
              (Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))) +
            ∑ i : Fin M, K i) f := by
          simp only [add_apply, ContinuousLinearMap.id_apply, sum_apply]
  · have hsum_K : ‖∑ i : Fin M, K i‖ ≤ (∑ i : Fin M, C_K i) / μ := by
      calc ‖∑ i : Fin M, K i‖ ≤ ∑ i : Fin M, ‖K i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin M, C_K i / μ := Finset.sum_le_sum fun i _ ↦ hK_norm i
        _ = (∑ i : Fin M, C_K i) / μ := (Finset.sum_div _ _ _).symm
    have hdiv : (∑ i : Fin M, C_K i) / μ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hμ_pos two_pos]
      have _ : 0 ≤ ∑ i : Fin M, C_K i := Finset.sum_nonneg fun i _ ↦ hCK_nn i
      linarith
    exact hsum_K.trans hdiv

private lemma right_inv_of_parametrix_and_neumann {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    {μ : ℝ}
    (Q_tot : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
      dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m)
    (K_tot S : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    (hQK : ∀ f,
      ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd (Q_tot f).val +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q_tot f).val =
        (ContinuousLinearMap.id ℂ
            (Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))) + K_tot) f)
    (hS_right :
      (ContinuousLinearMap.id ℂ
          (Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))) + K_tot).comp S =
        ContinuousLinearMap.id ℂ (Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))))
    (f : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))) :
    ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd ((Q_tot.comp S) f).val +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp ((Q_tot.comp S) f).val = f := by
  have hRf : (Q_tot.comp S) f = Q_tot (S f) := ContinuousLinearMap.comp_apply Q_tot S f
  rw [hRf]
  have h2 : (ContinuousLinearMap.id ℂ
        (Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))) + K_tot) (S f) = f := by
    have hc := congrArg (fun L ↦ L f) hS_right
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hc
  exact (hQK (S f)).trans h2

private lemma global_resolvent_of_parametrix_pair {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    {C μ : ℝ} (hμ_pos : 0 < μ)
    (Q_tot : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
      dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m)
    (K_tot : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    (hQK : ∀ f,
      ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd (Q_tot f).val +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q_tot f).val =
        (ContinuousLinearMap.id ℂ
            (Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))) + K_tot) f)
    (hK_le : ‖K_tot‖ ≤ 1 / 2)
    (hap : ∀ u : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m,
      ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖ ≤
      C * ‖ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖) :
    ∃ R : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
        dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m,
      (∀ f,
        ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd (R f).val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f) ∧
      (∀ u : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m,
        R (ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
      (∀ f,
        ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
          μ ^ (2 * m - MultiIndex.degree γ.val) *
            ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) (R f).val‖ ≤ C * ‖f‖) := by
  have hinv := exists_twoSidedInv_one_add K_tot hK_le
  have hR_right := right_inv_of_parametrix_and_neumann a ha_bdd Q_tot K_tot
    (Classical.choose hinv) hQK (Classical.choose_spec hinv).1
  exact ⟨Q_tot.comp (Classical.choose hinv), hR_right,
    left_inv_of_right_inv_and_apriori a ha_bdd hμ_pos (Q_tot.comp (Classical.choose hinv))
      hR_right hap,
    fun f ↦ (hap ((Q_tot.comp (Classical.choose hinv)) f)).trans_eq
      (congrArg (fun g ↦ C * ‖g‖) (hR_right f))⟩

private lemma global_resolvent_at_mu_of_charts {d m M : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    {η : Fin M → Euc (d + 1) → ℝ} (hη : ∀ i, ContDiff ℝ ∞ (η i))
    (hη_cpt : ∀ i, HasCompactSupport (η i))
    (hsum : ∀ x ∈ Metric.closedBall (0 : Euc (d + 1)) 1, ∑ i, η i x = 1)
    {C_K : Fin M → ℝ} {C μ : ℝ} (hμ_pos : 0 < μ)
    (hμ_K : 2 * (∑ i : Fin M, C_K i) ≤ μ)
    (hCK_nn : ∀ i, 0 ≤ C_K i)
    (Q : Fin M → Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
      dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m)
    (K : Fin M → Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    (hQK : ∀ i f,
      ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd (Q i f).val +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q i f).val =
        mulCutoffLpL (unitBallOpen (d + 1)) p (hη i) (hη_cpt i) f + K i f)
    (hK_norm : ∀ i, ‖K i‖ ≤ C_K i / μ)
    (hap : ∀ u : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m,
      ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖ ≤
      C * ‖ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖) :
    ∃ R : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
        dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m,
      (∀ f,
        ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd (R f).val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f) ∧
      (∀ u : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m,
        R (ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
      (∀ f,
        ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
          μ ^ (2 * m - MultiIndex.degree γ.val) *
            ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) (R f).val‖ ≤ C * ‖f‖) :=
  let hsum_rem := sum_parametrix_eq_id_add_sum_rem a ha_bdd hη hη_cpt hsum hμ_pos hμ_K hCK_nn
    Q K hQK hK_norm
  global_resolvent_of_parametrix_pair a ha_bdd hμ_pos (∑ i : Fin M, Q i) (∑ i : Fin M, K i)
    hsum_rem.1 hsum_rem.2 hap

private lemma exists_pos_pow_root_ge {m : ℕ} (hm : 1 ≤ m) {μ₀ ζ : ℝ} (hμ₀ : 1 ≤ μ₀)
    (hζ : μ₀ ^ (2 * m) ≤ ζ) :
    ∃ μ : ℝ, μ₀ ≤ μ ∧ (μ : ℂ) ^ (2 * m) = (ζ : ℂ) := by
  have hm_pos : (0 : ℝ) < (2 * m : ℕ) := by positivity
  have hm_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
  have hμ₀_pos : 0 < μ₀ := zero_lt_one.trans_le hμ₀
  have hζ_pos : 0 < ζ := lt_of_lt_of_le (pow_pos hμ₀_pos (2 * m)) hζ
  let μ : ℝ := ζ ^ (((2 * m : ℕ) : ℝ)⁻¹)
  have hμ_ge : μ₀ ≤ μ := by
    have h1 : (μ₀ ^ (2 * m : ℕ)) ^ (((2 * m : ℕ) : ℝ)⁻¹) ≤ μ :=
      Real.rpow_le_rpow (pow_nonneg hμ₀_pos.le _) hζ (inv_nonneg.2 hm_pos.le)
    have h2 : (μ₀ ^ (2 * m : ℕ)) ^ (((2 * m : ℕ) : ℝ)⁻¹) = μ₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμ₀_pos.le, mul_inv_cancel₀ hm_ne, Real.rpow_one]
    rwa [h2] at h1
  have hμ_pow : μ ^ (2 * m) = ζ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hζ_pos.le, inv_mul_cancel₀ hm_ne, Real.rpow_one]
  refine ⟨μ, hμ_ge, ?_⟩
  rw [← Complex.ofReal_pow, hμ_pow]

end GlobalAssembly

/-! ### 3. Main Global Dirichlet Resolvent Theorems on Balls -/

section MainTheorems

/-- **Global unit-ball Dirichlet resolvent and `μ`-weighted a priori estimate.**
Given constant-coefficient half-space Dirichlet resolvents with scale-invariant derivative bounds,
every strongly elliptic `2m`-th order operator `L_a` on the unit ball `B = Metric.ball 0 1` in
`ℝ^{d+1}` (`1 < p < ∞`) with `L^∞(B)` coefficients and top-order coefficients continuous on
`Metric.closedBall 0 1` admits a threshold `μ₀ ≥ 1` and constant `C ≥ 0` such that for all
`μ ≥ μ₀`, `L_a + μ^{2m} I` has a bounded two-sided Dirichlet resolvent
`R : L^p(B) →L[ℂ] W^{2m,p}(B) ∩ W_0^{m,p}(B)` and satisfies the global `μ`-weighted a priori
Sobolev bound. -/
theorem unitBall_dirichlet_resolvent_with_apriori_of_halfSpace {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (hHS : ∀ (c : MultiIndex (d + 1) → ℂ) (_hc : IsStronglyEllipticConst m c),
      ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ →
        ∃ R : Lp ℂ p (volume.restrict
              (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℂ]
            dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
          (∀ f,
            ellipticOpLpL (halfSpaceOpen d) p m
              (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
              (fun α _ ↦ by
                split_ifs
                · exact memLp_top_const (c α)
                · exact memLp_top_const (0 : ℂ)) (R f).val +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f) ∧
          (∀ u : dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
            R (ellipticOpLpL (halfSpaceOpen d) p m
                (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
                (fun α _ ↦ by
                  split_ifs
                  · exact memLp_top_const (c α)
                  · exact memLp_top_const (0 : ℂ)) u.val +
                ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
          (∀ (α : MultiIndex (d + 1)) (hα : MultiIndex.degree α ≤ 2 * m) (f),
            μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f).val‖ ≤ C * ‖f‖))
    (a : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)))
    (ha_cont : ∀ α : MultiIndex (d + 1), MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    (hell : IsStronglyEllipticOn (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) m a) :
    ∃ (μ₀ C : ℝ), 1 ≤ μ₀ ∧ 0 ≤ C ∧ ∀ {μ : ℝ}, μ₀ ≤ μ →
      (∀ u : dirichletDomainSubmodule volume
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩ p m,
        ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
          μ ^ (2 * m - MultiIndex.degree γ.val) *
            ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖ ≤
        C * ‖ellipticOpLpL
              ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩
              p m a ha_bdd u.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖) ∧
      ∃ R : Lp ℂ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) →L[ℂ]
          dirichletDomainSubmodule volume
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩ p m,
        (∀ f,
          ellipticOpLpL
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩
            p m a ha_bdd (R f).val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f) ∧
        (∀ u : dirichletDomainSubmodule volume
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩ p m,
          R (ellipticOpLpL
              ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩
              p m a ha_bdd u.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
        (∀ f,
          ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
            μ ^ (2 * m - MultiIndex.degree γ.val) *
              ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) (R f).val‖ ≤ C * ‖f‖) := by
  have hcov_ex := exists_finite_unitBallChart_cover hm hp1 hp_top hHS a ha_bdd ha_cont hell
  let M : ℕ := Classical.choose hcov_ex
  have hW_ex := Classical.choose_spec hcov_ex
  let W : Fin M → Set (Euc (d + 1)) := Classical.choose hW_ex
  have hW_sp := Classical.choose_spec hW_ex
  have hpart_ex := exists_smooth_partition_of_unity_compact
    (isCompact_closedBall (0 : Euc (d + 1)) 1) (fun i ↦ (hW_sp.1 i).1) hW_sp.2
  let η : Fin M → Euc (d + 1) → ℝ := Classical.choose hpart_ex
  have hχ_ex := Classical.choose_spec hpart_ex
  let χ : Fin M → Euc (d + 1) → ℝ := Classical.choose hχ_ex
  have hpart := Classical.choose_spec hχ_ex
  have hη : ∀ i, ContDiff ℝ ∞ (η i) := hpart.1
  have hη_cpt : ∀ i, HasCompactSupport (η i) := hpart.2.1
  have hχ : ∀ i, ContDiff ℝ ∞ (χ i) := hpart.2.2.1
  have hχ_cpt : ∀ i, HasCompactSupport (χ i) := hpart.2.2.2.1
  have hηχ : ∀ i, tsupport (η i) ⊆ interior (χ i ⁻¹' {1}) := hpart.2.2.2.2.1
  have hχW : ∀ i, tsupport (χ i) ⊆ W i := hpart.2.2.2.2.2.1
  have hsum : ∀ x ∈ Metric.closedBall (0 : Euc (d + 1)) 1, ∑ i, η i x = 1 := hpart.2.2.2.2.2.2
  have hT_ex := exists_dirichlet_partition_ops (m := m) (p := p) hη hη_cpt hsum
  let T := Classical.choose hT_ex
  have hT_sp := Classical.choose_spec hT_ex
  have hchart : ∀ i : Fin M,
      ∃ (μ₁ C_K C₁ C₂ : ℝ), 1 ≤ μ₁ ∧ 0 ≤ C_K ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        ∀ {μ : ℝ}, μ₁ ≤ μ →
          (∃ (Q : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
              dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m)
            (K : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
              Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))),
            (∀ f,
              ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd (Q f).val +
                ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q f).val =
                mulCutoffLpL (unitBallOpen (d + 1)) p (hη i) (hη_cpt i) f + K f) ∧
            ‖K‖ ≤ C_K / μ) ∧
          (∀ u u_η : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m,
            (ComplexWkp.toLp u_η.val : Euc (d + 1) → ℂ)
              =ᵐ[volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)]
              (fun x ↦ (η i x : ℂ) * ComplexWkp.toLp u.val x) →
            ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
              μ ^ (2 * m - MultiIndex.degree γ.val) *
                ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖ ≤
            C₁ * ‖ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
                ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
            (C₂ / μ) * ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
              μ ^ (2 * m - MultiIndex.degree γ.val) *
                ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖) :=
    fun i ↦ (hW_sp.1 i).2 (hη i) (hη_cpt i) (hχ i) (hχ_cpt i) (hηχ i) (hχW i)
  let μ₁ : Fin M → ℝ := fun i ↦ Classical.choose (hchart i)
  let C_K : Fin M → ℝ := fun i ↦ Classical.choose (Classical.choose_spec (hchart i))
  let C₁ : Fin M → ℝ := fun i ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hchart i)))
  let C₂ : Fin M → ℝ := fun i ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hchart i))))
  have hsp_i : ∀ i : Fin M, 1 ≤ μ₁ i ∧ 0 ≤ C_K i ∧ 0 ≤ C₁ i ∧ 0 ≤ C₂ i ∧
      ∀ {μ : ℝ}, μ₁ i ≤ μ →
        (∃ (Q : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
            dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m)
          (K : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
            Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))),
          (∀ f,
            ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd (Q f).val +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q f).val =
              mulCutoffLpL (unitBallOpen (d + 1)) p (hη i) (hη_cpt i) f + K f) ∧
          ‖K‖ ≤ C_K i / μ) ∧
        (∀ u u_η : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m,
          (ComplexWkp.toLp u_η.val : Euc (d + 1) → ℂ)
            =ᵐ[volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)]
            (fun x ↦ (η i x : ℂ) * ComplexWkp.toLp u.val x) →
          ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
            μ ^ (2 * m - MultiIndex.degree γ.val) *
              ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖ ≤
          C₁ i * ‖ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
          (C₂ i / μ) * ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
            μ ^ (2 * m - MultiIndex.degree γ.val) *
              ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖) :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hchart i))))
  let μ_base : ℝ := 1 + ∑ i : Fin M, μ₁ i
  let μ₀ : ℝ := max (max μ_base (2 * ∑ i : Fin M, C₂ i)) (2 * ∑ i : Fin M, C_K i)
  let C : ℝ := 2 * ∑ i : Fin M, C₁ i
  have hμ₁_nn : ∀ i : Fin M, 0 ≤ μ₁ i := fun i ↦ zero_le_one.trans (hsp_i i).1
  have hμ_base_ge1 : 1 ≤ μ_base := by
    have : 0 ≤ ∑ i : Fin M, μ₁ i := Finset.sum_nonneg fun i _ ↦ hμ₁_nn i
    linarith
  have hμ₀_ge1 : 1 ≤ μ₀ :=
    hμ_base_ge1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC_nn : 0 ≤ C :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ (hsp_i i).2.2.1)
  refine ⟨μ₀, C, hμ₀_ge1, hC_nn, fun {μ} hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := zero_lt_one.trans_le (hμ₀_ge1.trans hμ)
  have hμ_ge_i : ∀ i : Fin M, μ₁ i ≤ μ := fun i ↦ by
    have hle1 : μ₁ i ≤ ∑ j : Fin M, μ₁ j :=
      Finset.single_le_sum (fun j _ ↦ hμ₁_nn j) (Finset.mem_univ i)
    have hle2 : μ_base ≤ μ := ((le_max_left _ _).trans (le_max_left _ _)).trans hμ
    linarith
  have hμ_C2 : 2 * ∑ i : Fin M, C₂ i ≤ μ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hμ
  have hμ_CK : 2 * ∑ i : Fin M, C_K i ≤ μ := (le_max_right _ _).trans hμ
  have hap : ∀ u : dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m,
      ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖ ≤
      C * ‖ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd u.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ := fun u ↦
    global_apriori_of_partition a ha_bdd T hT_sp.2 C₁ C₂ (fun i ↦ (hsp_i i).2.2.1)
      (fun i ↦ (hsp_i i).2.2.2.1) hμ_pos hμ_C2
      (fun i v ↦ ((hsp_i i).2.2.2.2 (hμ_ge_i i)).2 v (T i v) (hT_sp.1 i v)) u
  have hQK_ex : ∀ i : Fin M,
      ∃ (Qi : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
          dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m)
        (Ki : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
          Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))),
        (∀ f,
          ellipticOpLpL (unitBallOpen (d + 1)) p m a ha_bdd (Qi f).val +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Qi f).val =
            mulCutoffLpL (unitBallOpen (d + 1)) p (hη i) (hη_cpt i) f + Ki f) ∧
        ‖Ki‖ ≤ C_K i / μ :=
    fun i ↦ ((hsp_i i).2.2.2.2 (hμ_ge_i i)).1
  let Q : Fin M → Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
      dirichletDomainSubmodule volume (unitBallOpen (d + 1)) p m :=
    fun i ↦ Classical.choose (hQK_ex i)
  let K : Fin M → Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) :=
    fun i ↦ Classical.choose (Classical.choose_spec (hQK_ex i))
  have hQK_sp := fun i ↦ Classical.choose_spec (Classical.choose_spec (hQK_ex i))
  exact ⟨hap, global_resolvent_at_mu_of_charts a ha_bdd hη hη_cpt hsum hμ_pos hμ_CK
    (fun i ↦ (hsp_i i).2.1) Q K (fun i ↦ (hQK_sp i).1) (fun i ↦ (hQK_sp i).2) hap⟩

/-- **Global unit-ball Dirichlet shifted resolvent from half-space resolvents.**
Given constant-coefficient half-space Dirichlet resolvents with scale-invariant derivative bounds,
every strongly elliptic `2m`-th order operator `L_a` on `Metric.ball 0 1 ⊂ ℝ^{d+1}` (`1 < p < ∞`)
with `L^∞` coefficients and top-order coefficients continuous on `Metric.closedBall 0 1` admits
`ζ₀ > 0` such that `L_a + ζ I` has a bounded two-sided Dirichlet resolvent for all `ζ ≥ ζ₀`. -/
theorem unitBall_dirichlet_resolvent_of_halfSpace {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (hHS : ∀ (c : MultiIndex (d + 1) → ℂ) (_hc : IsStronglyEllipticConst m c),
      ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ →
        ∃ R : Lp ℂ p (volume.restrict
              (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℂ]
            dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
          (∀ f,
            ellipticOpLpL (halfSpaceOpen d) p m
              (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
              (fun α _ ↦ by
                split_ifs
                · exact memLp_top_const (c α)
                · exact memLp_top_const (0 : ℂ)) (R f).val +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f) ∧
          (∀ u : dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
            R (ellipticOpLpL (halfSpaceOpen d) p m
                (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
                (fun α _ ↦ by
                  split_ifs
                  · exact memLp_top_const (c α)
                  · exact memLp_top_const (0 : ℂ)) u.val +
                ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
          (∀ (α : MultiIndex (d + 1)) (hα : MultiIndex.degree α ≤ 2 * m) (f),
            μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f).val‖ ≤ C * ‖f‖))
    (a : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)))
    (ha_cont : ∀ α : MultiIndex (d + 1), MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    (hell : IsStronglyEllipticOn (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) m a) :
    ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ ζ : ℝ, ζ₀ ≤ ζ →
      ∃ R : Lp ℂ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) →L[ℂ]
          dirichletDomainSubmodule volume
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩ p m,
        (∀ f : Lp ℂ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)),
          ellipticOpLpL ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩
              p m a ha_bdd (R f).val + (ζ : ℂ) • ComplexWkp.toLp (R f).val = f) ∧
        (∀ u : dirichletDomainSubmodule volume
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩ p m,
          R (ellipticOpLpL ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩
              p m a ha_bdd u.val + (ζ : ℂ) • ComplexWkp.toLp u.val) = u) := by
  have hres := unitBall_dirichlet_resolvent_with_apriori_of_halfSpace hm hp1 hp_top hHS a ha_bdd
    ha_cont hell
  let μ₀ : ℝ := Classical.choose hres
  have hsp := Classical.choose_spec (Classical.choose_spec hres)
  have hμ₀ : 1 ≤ μ₀ := hsp.1
  have hζ₀_pos : 0 < μ₀ ^ (2 * m) := pow_pos (zero_lt_one.trans_le hμ₀) (2 * m)
  refine ⟨μ₀ ^ (2 * m), hζ₀_pos, fun ζ hζ ↦ ?_⟩
  have hroot := exists_pos_pow_root_ge hm hμ₀ hζ
  have hμ_sp := Classical.choose_spec hroot
  have hR_ex := (hsp.2.2 hμ_sp.1).2
  have hR_sp := Classical.choose_spec hR_ex
  refine ⟨Classical.choose hR_ex, fun f ↦ ?_, fun u ↦ ?_⟩
  · simpa only [hμ_sp.2] using hR_sp.1 f
  · simpa only [hμ_sp.2] using hR_sp.2.1 u

/-- **Global shifted Dirichlet resolvent on an arbitrary open ball `Metric.ball x₀ r` (`r > 0`).**
Combines `unitBall_dirichlet_resolvent_of_halfSpace` with the affine ball scaling reduction
`browder_dirichlet_ball_resolvent_of_unitBall`. -/
theorem ball_dirichlet_resolvent_of_halfSpace {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (hHS : ∀ (c : MultiIndex (d + 1) → ℂ) (_hc : IsStronglyEllipticConst m c),
      ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ →
        ∃ R : Lp ℂ p (volume.restrict
              (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) →L[ℂ]
            dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
          (∀ f,
            ellipticOpLpL (halfSpaceOpen d) p m
              (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
              (fun α _ ↦ by
                split_ifs
                · exact memLp_top_const (c α)
                · exact memLp_top_const (0 : ℂ)) (R f).val +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f) ∧
          (∀ u : dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
            R (ellipticOpLpL (halfSpaceOpen d) p m
                (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
                (fun α _ ↦ by
                  split_ifs
                  · exact memLp_top_const (c α)
                  · exact memLp_top_const (0 : ℂ)) u.val +
                ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
          (∀ (α : MultiIndex (d + 1)) (hα : MultiIndex.degree α ≤ 2 * m) (f),
            μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f).val‖ ≤ C * ‖f‖))
    (x₀ : EuclideanSpace ℝ (Fin (d + 1))) {r : ℝ} (hr : 0 < r)
    (a : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball x₀ r)))
    (ha_cont : ∀ α : MultiIndex (d + 1), MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall x₀ r))
    (hell : IsStronglyEllipticOn (Metric.ball x₀ r) m a) :
    ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ ζ : ℝ, ζ₀ ≤ ζ →
      ∃ R : Lp ℂ p (volume.restrict (Metric.ball x₀ r)) →L[ℂ]
          dirichletDomainSubmodule volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m,
        (∀ f : Lp ℂ p (volume.restrict (Metric.ball x₀ r)),
          ellipticOpLpL ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m a ha_bdd (R f).val +
            (ζ : ℂ) • ComplexWkp.toLp (R f).val = f) ∧
        (∀ u : dirichletDomainSubmodule volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m,
          R (ellipticOpLpL ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p m a ha_bdd u.val +
            (ζ : ℂ) • ComplexWkp.toLp u.val) = u) :=
  browder_dirichlet_ball_resolvent_of_unitBall (Nat.succ_pos d) hm hp1 hp_top
    (fun a' ha_bdd' ha_cont' hell' ↦
      unitBall_dirichlet_resolvent_of_halfSpace hm hp1 hp_top hHS a' ha_bdd' ha_cont' hell')
    x₀ hr a ha_bdd ha_cont hell

end MainTheorems

end HigherOrderElliptic
