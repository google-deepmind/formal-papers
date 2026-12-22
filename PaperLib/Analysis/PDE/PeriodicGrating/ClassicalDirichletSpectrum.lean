module

public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Sets.Opens

import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.Helmholtz
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Spectrum.Basic

/-!
# Discreteness of Bounded-Domain Classical Dirichlet Eigenvalues

Spectral discreteness for the two-dimensional classical Dirichlet Helmholtz eigenvalue problem on
any bounded open set `Ω ⊆ ℝ²` without boundary regularity assumptions:

- `PeriodicGrating.IsClassicalDirichletEigenvalue`: existence of a nontrivial classical
  `C²(Ω; ℂ) ∩ C(closure Ω; ℂ)` solution of `Δ v + κ² v = 0` vanishing on `frontier Ω`.
- `PeriodicGrating.finite_isClassicalDirichletEigenvalue_on_Icc`: the set of classical
  Dirichlet wavenumbers in any compact interval `[a, b]` is finite.
- `PeriodicGrating.discreteTopology_isClassicalDirichletEigenvalue`: the set of classical
  Dirichlet wavenumbers carries the discrete subspace topology.
- `PeriodicGrating.exists_not_isClassicalDirichletEigenvalue_mem_Icc`: every nondegenerate
  interval `[a, b]` (`a < b`) contains a non-eigenvalue wavenumber.

Foundational results proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Laplacian Topology

/-- Classical Dirichlet Helmholtz eigenvalue predicate on an open planar domain `Ω ⊆ ℝ²`:
`κ > 0` admits a nontrivial `v ∈ C²(Ω; ℂ) ∩ C(closure Ω; ℂ)` with `v = 0` on `frontier Ω` and
`Δ v + κ² v = 0` in `Ω`. -/
def IsClassicalDirichletEigenvalue (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (κ : ℝ) : Prop :=
  0 < κ ∧ ∃ v : EuclideanSpace ℝ (Fin 2) → ℂ,
    ContDiffOn ℝ 2 v (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ContinuousOn v (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    (∀ p ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), v p = 0) ∧
    (∃ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), v p ≠ 0) ∧
    ∀ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Elasticity.planarScalarLaplacian v p + ((κ ^ 2 : ℝ) : ℂ) * v p = 0

/-- Unapplied definitional equality for `IsClassicalDirichletEigenvalue`. -/
theorem isClassicalDirichletEigenvalue_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (κ : ℝ) :
    IsClassicalDirichletEigenvalue Ω κ = (0 < κ ∧ ∃ v : EuclideanSpace ℝ (Fin 2) → ℂ,
      ContDiffOn ℝ 2 v (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContinuousOn v (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ p ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), v p = 0) ∧
      (∃ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), v p ≠ 0) ∧
      ∀ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        Elasticity.planarScalarLaplacian v p + ((κ ^ 2 : ℝ) : ℂ) * v p = 0) := by rfl

/-- Characterization of `IsClassicalDirichletEigenvalue`. -/
theorem isClassicalDirichletEigenvalue_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {κ : ℝ} :
    IsClassicalDirichletEigenvalue Ω κ ↔ 0 < κ ∧ ∃ v : EuclideanSpace ℝ (Fin 2) → ℂ,
      ContDiffOn ℝ 2 v (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContinuousOn v (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ p ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), v p = 0) ∧
      (∃ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), v p ≠ 0) ∧
      ∀ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        Elasticity.planarScalarLaplacian v p + ((κ ^ 2 : ℝ) : ℂ) * v p = 0 := Iff.rfl

private lemma weak_dirichlet_eigenvalue_of_real_component
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw_c2 : ContDiffOn ℝ 2 w (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hw_cont : ContinuousOn w (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hw_bdry : ∀ p ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), w p = 0)
    (hw_ne : ∃ p₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), w p₀ ≠ 0)
    {κ : ℝ} (hw_pde : ∀ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), Δ w p = -κ ^ 2 * w p) :
    TauCeti.PDE.IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 0 (κ ^ 2) := by
  obtain ⟨u, hu_ae, hu_eq⟩ :=
    TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
      (mu := volume) (Omega := Ω) hΩ hw_c2 hw_cont hw_bdry hw_pde
  rw [TauCeti.PDE.isDirichletEigenvalue_iff]
  refine ⟨u, ?_, hu_eq⟩
  intro hu0
  obtain ⟨p₀, hp₀_mem, hp₀_ne⟩ := hw_ne
  have hcont_at : ContinuousAt w p₀ := hw_c2.continuousOn.continuousAt (Ω.isOpen.mem_nhds hp₀_mem)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen p₀ hp₀_mem
  obtain ⟨s, hs_pos, hs⟩ := Metric.continuousAt_iff.mp hcont_at (|w p₀| / 2) (by positivity)
  set ρ := min r s
  have hρ_pos : 0 < ρ := lt_min hr_pos hs_pos
  have hball_sub : Metric.ball p₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (Metric.ball_subset_ball (min_le_left r s)).trans hr_sub
  have hu_val0 : TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) = 0 := by
    rw [show (u : TauCeti.W1p volume Ω 2) = 0 from congrArg Subtype.val hu0, map_zero]
  have hzero_ae : ∀ᵐ p ∂volume.restrict (Metric.ball p₀ ρ), w p = 0 := by
    have hae := ae_restrict_of_ae_restrict_of_subset hball_sub hu_ae
    have hval := ae_restrict_of_ae_restrict_of_subset hball_sub
      (hu_val0 ▸ (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))))
    filter_upwards [hae, hval] with p hp1 hp2
    exact hp1.symm.trans hp2
  have hnonzero_all : ∀ p ∈ Metric.ball p₀ ρ, w p ≠ 0 := fun p hp ↦ by
    have hd : dist (w p) (w p₀) < |w p₀| / 2 := hs ((min_le_right r s).trans_lt' hp)
    rw [Real.dist_eq] at hd
    intro h0; rw [h0, zero_sub, abs_neg] at hd; linarith [abs_pos.mpr hp₀_ne]
  have hmeas_pos : 0 < volume (Metric.ball p₀ ρ) := Metric.measure_ball_pos volume p₀ hρ_pos
  have hev_not : ∃ p ∈ Metric.ball p₀ ρ, w p = 0 := by
    by_contra hnone
    push Not at hnone
    have hfalse : ∀ᵐ p ∂volume.restrict (Metric.ball p₀ ρ), False := by
      filter_upwards [hzero_ae, ae_restrict_mem measurableSet_ball] with p hp hmem
      exact hnone p hmem hp
    exact hmeas_pos.ne' (by simpa [ae_iff] using hfalse)
  obtain ⟨p, hp_mem, hp_zero⟩ := hev_not
  exact hnonzero_all p hp_mem hp_zero

private lemma isDirichletEigenvalue_sq_of_isClassicalDirichletEigenvalue
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ : ℝ} (hκ : IsClassicalDirichletEigenvalue Ω κ) :
    TauCeti.PDE.IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 0 (κ ^ 2) := by
  obtain ⟨-, v, hv_c2, hv_cont, hv_bdry, ⟨p₀, hp₀_mem, hp₀_ne⟩, hv_pde⟩ := hκ
  have hpde_re_im : ∀ p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      Δ (fun q ↦ (v q).re) p = -κ ^ 2 * (v p).re ∧
      Δ (fun q ↦ (v q).im) p = -κ ^ 2 * (v p).im := fun p hp ↦ by
    have hv_at : ContDiffAt ℝ 2 v p := hv_c2.contDiffAt (Ω.isOpen.mem_nhds hp)
    have hlap_eq : Δ v p = -(((κ ^ 2 : ℝ) : ℂ) * v p) := by
      rw [Elasticity.laplacian_eq_planarScalarLaplacian hv_at]
      exact eq_neg_of_add_eq_zero_left (hv_pde p hp)
    have hre : Δ (fun q ↦ (v q).re) p = Complex.reCLM (Δ v p) :=
      hv_at.laplacian_CLM_comp_left (l := Complex.reCLM)
    have him : Δ (fun q ↦ (v q).im) p = Complex.imCLM (Δ v p) :=
      hv_at.laplacian_CLM_comp_left (l := Complex.imCLM)
    rw [hre, him, hlap_eq]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by ring, by ring⟩
  have hcomp_ne : (v p₀).re ≠ 0 ∨ (v p₀).im ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hp₀_ne (Complex.ext hboth.1 hboth.2)
  rcases hcomp_ne with hre_ne | him_ne
  · exact weak_dirichlet_eigenvalue_of_real_component hΩ
      (Complex.reCLM.contDiff.comp_contDiffOn hv_c2)
      (Complex.reCLM.continuous.comp_continuousOn hv_cont)
      (fun p hp ↦ by simp [hv_bdry p hp]) ⟨p₀, hp₀_mem, hre_ne⟩
      fun p hp ↦ (hpde_re_im p hp).1
  · exact weak_dirichlet_eigenvalue_of_real_component hΩ
      (Complex.imCLM.contDiff.comp_contDiffOn hv_c2)
      (Complex.imCLM.continuous.comp_continuousOn hv_cont)
      (fun p hp ↦ by simp [hv_bdry p hp]) ⟨p₀, hp₀_mem, him_ne⟩
      fun p hp ↦ (hpde_re_im p hp).2

/-- **Finiteness of bounded-domain classical Dirichlet eigenvalues on compact intervals**: for
any bounded open planar domain `Ω ⊆ ℝ²` and `a, b ∈ ℝ`, the intersection of the classical
Dirichlet spectrum with `[a, b]` is finite. -/
theorem finite_isClassicalDirichletEigenvalue_on_Icc
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (a b : ℝ) :
    ({κ : ℝ | IsClassicalDirichletEigenvalue Ω κ} ∩ Icc a b).Finite := by
  obtain ⟨hcoeff, hcoercive⟩ :=
    TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (Omega := Ω) hΩ
  set M : ℝ := max |a| |b| + 1
  have hM : 0 < M := by positivity
  set ε : ℝ := (M ^ 2)⁻¹
  have hε : 0 < ε := by positivity
  have hcomp_fin :
      {μ : ℝ | Module.End.HasEigenvalue (TauCeti.PDE.dirichletSolutionOperator hcoeff hcoercive :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →ₗ[ℝ]
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) μ ∧ ε ≤ ‖μ‖}.Finite :=
    IsCompactOperator.finite_eigenvalues_norm_ge
      (TauCeti.PDE.isCompactOperator_dirichletSolutionOperator hcoeff hcoercive hΩ) hε
  refine Set.Finite.of_finite_image (f := fun κ : ℝ ↦ (κ ^ 2)⁻¹) (hcomp_fin.subset ?_) ?_
  · rintro _ ⟨κ, ⟨hκ, hab⟩, rfl⟩
    have hκ_pos : 0 < κ := hκ.1
    have hκ_le : κ ≤ M := by
      have habs : |κ| ≤ max |a| |b| := abs_le.mpr
        ⟨by linarith [hab.1, neg_le_abs a, le_max_left |a| |b|],
         hab.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
      linarith [le_abs_self κ]
    have hsq_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ_pos
    have hw := isDirichletEigenvalue_sq_of_isClassicalDirichletEigenvalue hΩ hκ
    refine ⟨(TauCeti.PDE.isDirichletEigenvalue_iff_hasEigenvalue hcoeff hcoercive
      hsq_pos.ne').mp hw, ?_⟩
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg κ))]
    exact inv_anti₀ hsq_pos (pow_le_pow_left₀ hκ_pos.le hκ_le 2)
  · intro κ₁ hκ₁ κ₂ hκ₂ heq
    have h1 : 0 < κ₁ := hκ₁.1.1
    have h2 : 0 < κ₂ := hκ₂.1.1
    have hsq : κ₁ ^ 2 = κ₂ ^ 2 := inv_injective heq
    nlinarith

/-- **Discreteness of bounded-domain classical Dirichlet eigenvalues**: for any bounded open planar
domain `Ω ⊆ ℝ²`, the set of classical Dirichlet wavenumbers carries the discrete subspace
topology. -/
theorem discreteTopology_isClassicalDirichletEigenvalue
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    DiscreteTopology {κ : ℝ | IsClassicalDirichletEigenvalue Ω κ} := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨κ₀, hκ₀⟩
  let bad : Set ℝ := ({κ : ℝ | IsClassicalDirichletEigenvalue Ω κ} ∩ Icc (κ₀ - 1) (κ₀ + 1)) \ {κ₀}
  have hbad_closed : IsClosed bad :=
    (finite_isClassicalDirichletEigenvalue_on_Icc hΩ (κ₀ - 1) (κ₀ + 1)).sdiff.isClosed
  have hopen_U : IsOpen (Ioo (κ₀ - 1) (κ₀ + 1) \ bad) :=
    isOpen_Ioo.sdiff hbad_closed
  have hpre : ((↑) : {κ : ℝ | IsClassicalDirichletEigenvalue Ω κ} → ℝ) ⁻¹'
      (Ioo (κ₀ - 1) (κ₀ + 1) \ bad) = {⟨κ₀, hκ₀⟩} := by
    ext ⟨κ, hκ⟩
    simp only [mem_preimage, Set.mem_sdiff, mem_Ioo, mem_singleton_iff, Subtype.mk.injEq, bad]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hnot⟩
      by_contra hne
      exact hnot ⟨⟨hκ, ⟨hlo.le, hhi.le⟩⟩, hne⟩
    · intro h
      subst h
      exact ⟨⟨by linarith, by linarith⟩, fun hbad ↦ hbad.2 rfl⟩
  rw [← hpre]
  exact hopen_U.preimage continuous_subtypeVal

/-- Every nondegenerate interval `[a, b]` (`a < b`) contains a wavenumber avoiding the classical
Dirichlet spectrum of any bounded open planar domain `Ω ⊆ ℝ²`. -/
theorem exists_not_isClassicalDirichletEigenvalue_mem_Icc
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : ℝ} (hab : a < b) :
    ∃ κ ∈ Icc a b, ¬ IsClassicalDirichletEigenvalue Ω κ := by
  by_contra h_all
  push Not at h_all
  have hsub : Icc a b ⊆ {κ : ℝ | IsClassicalDirichletEigenvalue Ω κ} ∩ Icc a b :=
    fun κ hκ ↦ ⟨h_all κ hκ, hκ⟩
  have hinf : (Icc a b).Infinite := Set.Icc_infinite hab
  exact hinf ((finite_isClassicalDirichletEigenvalue_on_Icc hΩ a b).subset hsub)

end PeriodicGrating

end
