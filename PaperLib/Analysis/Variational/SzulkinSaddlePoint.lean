module

public import PaperLib.Analysis.CalculusOfVariations.SzulkinSlope
public import PaperLib.Optimization.MonotoneOperator.Yosida

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Szulkin's Minimum Principle and Saddle Point Theorem

This module formalizes Szulkin's nonsmooth critical point theory for functionals
$\mathcal{F} = \varphi + \psi$ on real normed and Banach spaces, where
$\varphi \colon X \to \mathbb{R}$ is $C^1$ and $\psi \colon X \to [-\infty, +\infty]$ is proper,
convex, and lower semicontinuous (A. Szulkin, *Ann. Inst. H. Poincaré Anal. Non Linéaire* 3 (1986),
77--109, Theorems 1.7 and 3.5).

## Main declarations

- `VariationalAnalysis.isSzulkinCriticalPoint_of_eventually_le`,
  `VariationalAnalysis.isSzulkinCriticalPoint_of_isMinOn`,
  `VariationalAnalysis.neg_fderiv_mem_subdifferential_of_isMinOn`: Szulkin's minimum principle
  (local, global, and subdifferential forms).
- `VariationalAnalysis.szulkinSaddleFamily`, `VariationalAnalysis.szulkinSaddleFamily_def`,
  `VariationalAnalysis.mem_szulkinSaddleFamily_iff`,
  `VariationalAnalysis.id_mem_szulkinSaddleFamily`,
  `VariationalAnalysis.nonempty_szulkinSaddleFamily`,
  `VariationalAnalysis.isClosed_szulkinSaddleFamily`: admissible continuous maps agreeing with the
  identity on the sphere $\{v \in \mathrm{im}(P) : \|v\| = R\}$.
- `VariationalAnalysis.szulkinSaddleLevel`, `VariationalAnalysis.szulkinSaddleLevel_def`,
  `VariationalAnalysis.szulkinSaddleLevel_le_iSup`, `VariationalAnalysis.le_szulkinSaddleLevel`,
  `VariationalAnalysis.exists_mem_range_ker_of_mem_szulkinSaddleFamily`,
  `VariationalAnalysis.coe_le_szulkinSaddleLevel`, `VariationalAnalysis.szulkinSaddleLevel_le_coe`,
  `VariationalAnalysis.szulkinSaddleLevel_eq_coe_toReal`: minimax level, Brouwer fixed-point
  intersection with $\ker(P)$, and finite real bounds $\beta \le c \le M_0$.
- `VariationalAnalysis.IsSzulkinPalaisSmaleAt`, `VariationalAnalysis.isSzulkinPalaisSmaleAt_def`,
  `VariationalAnalysis.isSzulkinPalaisSmaleAt_iff`,
  `VariationalAnalysis.isSzulkinCriticalPointAt_of_isSzulkinPalaisSmaleSeqAt_tendsto`,
  `VariationalAnalysis.exists_isSzulkinPalaisSmaleSeqAt_szulkinSaddleLevel`,
  `VariationalAnalysis.szulkin_saddle_point`: levelwise Palais--Smale condition, existence of a
  $(PS)_c$-sequence, and Szulkin's Saddle Point Theorem.
- `VariationalAnalysis.exists_szulkin_saddle_point_witness`,
  `VariationalAnalysis.exists_szulkin_saddle_without_ps_witness`,
  `VariationalAnalysis.szulkin_saddle_real_line_witness`: domain-authentic non-vacuity and
  sharpness witnesses.

## References

* Petru Jebelean, *Potential systems with singular $\Phi$-Laplacian*, arXiv:2406.09090 (2024)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal

namespace VariationalAnalysis
open TauCeti

/-! ### Szulkin's Minimum Principle -/

section MinimumPrinciple
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Szulkin's Minimum Principle (local version)**: if `φ : X → ℝ` is `C¹`, `ψ : X → EReal` is
proper with convex epigraph, and `u₀ : X` satisfies `ψ u₀ ≠ ⊤` and is a local minimizer of
`szulkinAction φ ψ`, then `u₀` is a Szulkin critical point of `(φ, ψ)`. -/
theorem isSzulkinCriticalPoint_of_eventually_le {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ)
    {ψ : X → EReal} (hproper : IsProper ψ) (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2})
    {u₀ : X} (hu₀ : ψ u₀ ≠ ⊤)
    (hmin : ∀ᶠ v in 𝓝 u₀, szulkinAction φ ψ u₀ ≤ szulkinAction φ ψ v) :
    IsSzulkinCriticalPt φ ψ u₀ := by
  have hu₀_bot : ψ u₀ ≠ ⊥ := hproper.ne_bot u₀
  refine ⟨hu₀_bot, hu₀, fun v ↦ ?_⟩
  rcases eq_or_ne (ψ v) ⊤ with hv_top | hv_top
  · rw [szulkinVariation_eq_top_of_right hu₀_bot hv_top]; exact le_top
  · have hv_bot : ψ v ≠ ⊥ := hproper.ne_bot v
    rw [szulkinVariation_of_ne_top hu₀ hu₀_bot hv_top hv_bot, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    let path : ℝ → X := fun t ↦ u₀ + t • (v - u₀)
    have h0 : path 0 = u₀ := by simp [path]
    have hpath_tend : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 u₀) :=
      h0 ▸ ((by fun_prop : Continuous path).tendsto 0).mono_left nhdsWithin_le_nhds
    have hnonneg_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ (φ (path t) - φ u₀) / t + ((ψ v).toReal - (ψ u₀).toReal) := by
      filter_upwards [hpath_tend.eventually hmin, Ioo_mem_nhdsGT zero_lt_one] with t ht_min ht_ioo
      have hcomb : path t = (1 - t) • u₀ + t • v := by
        dsimp only [path]; rw [sub_smul, one_smul, smul_sub]; abel
      have hpsi_le : ψ (path t) ≤ (((1 - t) * (ψ u₀).toReal + t * (ψ v).toReal : ℝ) : EReal) :=
        hcomb ▸ le_coe_of_convex_epigraph hconv hu₀ hv_top (by linarith [ht_ioo.2])
          ht_ioo.1.le (by ring)
      have hpsi_top : ψ (path t) ≠ ⊤ := (hpsi_le.trans_lt (EReal.coe_lt_top _)).ne
      have hpsi_bot : ψ (path t) ≠ ⊥ := hproper.ne_bot (path t)
      have hpsi_real : (ψ (path t)).toReal ≤ (1 - t) * (ψ u₀).toReal + t * (ψ v).toReal := by
        rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hpsi_top hpsi_bot]
      have hact_real : φ u₀ + (ψ u₀).toReal ≤ φ (path t) + (ψ (path t)).toReal := by
        rwa [← EReal.coe_le_coe_iff, ← szulkinAction_eq_coe hu₀ hu₀_bot,
          ← szulkinAction_eq_coe hpsi_top hpsi_bot]
      have hdiv : 0 ≤ ((φ (path t) - φ u₀) + t * ((ψ v).toReal - (ψ u₀).toReal)) / t :=
        div_nonneg (by linarith) ht_ioo.1.le
      rwa [add_div, mul_div_cancel_left₀ _ ht_ioo.1.ne'] at hdiv
    have hderiv : HasDerivAt (fun t : ℝ ↦ φ (path t)) (fderiv ℝ φ u₀ (v - u₀)) 0 := by
      have hf0 : HasFDerivAt φ (fderiv ℝ φ u₀) (path 0) :=
        h0.symm ▸ (hφ.differentiable one_ne_zero u₀).hasFDerivAt
      exact hf0.comp_hasDerivAt 0
        (by simpa [path] using ((hasDerivAt_id (0 : ℝ)).smul_const (v - u₀)).const_add u₀)
    have hslope_tend : Tendsto (fun t : ℝ ↦ (φ (path t) - φ u₀) / t) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ φ u₀ (v - u₀))) := by
      simpa only [path, slope_def_field, div_eq_inv_mul, zero_add, zero_smul, add_zero,
        smul_eq_mul] using hderiv.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 fun (_ : ℝ) (hx : _ ∈ Ioi (0 : ℝ)) ↦ hx.ne')
    linarith [ge_of_tendsto (hslope_tend.add tendsto_const_nhds) hnonneg_ev]

/-- **Szulkin's Minimum Principle (global version)**: if `φ : X → ℝ` is `C¹`, `ψ : X → EReal` is
proper with convex epigraph, and `u₀ : X` satisfies `ψ u₀ ≠ ⊤` and minimizes `szulkinAction φ ψ`
globally on `X`, then `u₀` is a Szulkin critical point of `(φ, ψ)`. -/
theorem isSzulkinCriticalPoint_of_isMinOn {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ)
    {ψ : X → EReal} (hproper : IsProper ψ) (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2})
    {u₀ : X} (hu₀ : ψ u₀ ≠ ⊤)
    (hmin : ∀ v : X, szulkinAction φ ψ u₀ ≤ szulkinAction φ ψ v) :
    IsSzulkinCriticalPt φ ψ u₀ :=
  isSzulkinCriticalPoint_of_eventually_le hφ hproper hconv hu₀ (Eventually.of_forall hmin)

/-- Subdifferential form of Szulkin's Minimum Principle: any global minimizer `u₀` of
`szulkinAction φ ψ` with `ψ u₀ ≠ ⊤` satisfies `-fderiv ℝ φ u₀ ∈ ∂ψ(u₀)`. -/
theorem neg_fderiv_mem_subdifferential_of_isMinOn {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ)
    {ψ : X → EReal} (hproper : IsProper ψ) (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2})
    {u₀ : X} (hu₀ : ψ u₀ ≠ ⊤)
    (hmin : ∀ v : X, szulkinAction φ ψ u₀ ≤ szulkinAction φ ψ v) :
    -fderiv ℝ φ u₀ ∈ subdifferential (topDualPairing ℝ X).flip ψ u₀ :=
  (isSzulkinCriticalPoint_iff_neg_fderiv_mem_subdifferential φ ψ u₀).1
    (isSzulkinCriticalPoint_of_isMinOn hφ hproper hconv hu₀ hmin)
end MinimumPrinciple

/-! ### Saddle-point minimax family, topological intersection, and level bounds -/

section SaddleFamily
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The admissible saddle-point family `Γ` of continuous maps `γ : C({v | P v = v ∧ ‖v‖ ≤ R}, X)`
agreeing with the identity on the boundary sphere `{v | P v = v ∧ ‖v‖ = R}`. -/
@[expose] def szulkinSaddleFamily (P : X →L[ℝ] X) (R : ℝ) :
    Set C({v : X | P v = v ∧ ‖v‖ ≤ R}, X) :=
  {γ | ∀ v : {v : X | P v = v ∧ ‖v‖ ≤ R}, ‖(v : X)‖ = R → γ v = v}

/-- Definitional formula for `VariationalAnalysis.szulkinSaddleFamily`. -/
theorem szulkinSaddleFamily_def (P : X →L[ℝ] X) (R : ℝ) :
    szulkinSaddleFamily P R =
      {γ : C({v : X | P v = v ∧ ‖v‖ ≤ R}, X) |
        ∀ v : {v : X | P v = v ∧ ‖v‖ ≤ R}, ‖(v : X)‖ = R → γ v = v} := rfl

/-- Membership characterization for `VariationalAnalysis.szulkinSaddleFamily`. -/
@[simp, grind =]
theorem mem_szulkinSaddleFamily_iff {P : X →L[ℝ] X} {R : ℝ}
    {γ : C({v : X | P v = v ∧ ‖v‖ ≤ R}, X)} :
    γ ∈ szulkinSaddleFamily P R ↔
      ∀ v : {v : X | P v = v ∧ ‖v‖ ≤ R}, ‖(v : X)‖ = R → γ v = v := Iff.rfl

/-- The canonical inclusion `v ↦ (v : X)` belongs to `szulkinSaddleFamily P R`. -/
theorem id_mem_szulkinSaddleFamily (P : X →L[ℝ] X) (R : ℝ) :
    (⟨Subtype.val, continuous_subtypeVal⟩ :
      C({v : X | P v = v ∧ ‖v‖ ≤ R}, X)) ∈ szulkinSaddleFamily P R :=
  fun _ _ ↦ rfl

/-- `szulkinSaddleFamily P R` is always nonempty. -/
theorem nonempty_szulkinSaddleFamily (P : X →L[ℝ] X) (R : ℝ) :
    (szulkinSaddleFamily P R).Nonempty :=
  ⟨⟨Subtype.val, continuous_subtypeVal⟩, id_mem_szulkinSaddleFamily P R⟩

/-- `szulkinSaddleFamily P R` is closed in `C({v : X | P v = v ∧ ‖v‖ ≤ R}, X)`. -/
theorem isClosed_szulkinSaddleFamily (P : X →L[ℝ] X) (R : ℝ) :
    IsClosed (szulkinSaddleFamily P R) := by
  have heq : szulkinSaddleFamily P R =
      ⋂ (v : {v : X | P v = v ∧ ‖v‖ ≤ R}) (_ : ‖(v : X)‖ = R),
        {γ : C({v : X | P v = v ∧ ‖v‖ ≤ R}, X) | γ v = v} := by ext γ; simp
  rw [heq]
  exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
    isClosed_eq (f := fun γ : C({v : X | P v = v ∧ ‖v‖ ≤ R}, X) ↦ γ v) (g := fun _ ↦ v)
      (by fun_prop) continuous_const

/-- The Szulkin saddle-point minimax level
`c = ⨅ γ ∈ szulkinSaddleFamily P R, ⨆ v : B_R, szulkinAction φ ψ (γ v)` in `EReal`. -/
@[expose] def szulkinSaddleLevel (φ : X → ℝ) (ψ : X → EReal) (P : X →L[ℝ] X) (R : ℝ) : EReal :=
  ⨅ γ ∈ szulkinSaddleFamily P R,
    ⨆ v : {v : X | P v = v ∧ ‖v‖ ≤ R}, szulkinAction φ ψ (γ v)

/-- Definitional formula for `VariationalAnalysis.szulkinSaddleLevel`. -/
theorem szulkinSaddleLevel_def (φ : X → ℝ) (ψ : X → EReal) (P : X →L[ℝ] X) (R : ℝ) :
    szulkinSaddleLevel φ ψ P R =
      ⨅ γ ∈ szulkinSaddleFamily P R,
        ⨆ v : {v : X | P v = v ∧ ‖v‖ ≤ R}, szulkinAction φ ψ (γ v) := rfl

/-- Every admissible map `γ ∈ szulkinSaddleFamily P R` bounds `szulkinSaddleLevel φ ψ P R` from
above by its slice supremum. -/
theorem szulkinSaddleLevel_le_iSup {φ : X → ℝ} {ψ : X → EReal} {P : X →L[ℝ] X} {R : ℝ}
    {γ : C({v : X | P v = v ∧ ‖v‖ ≤ R}, X)} (hγ : γ ∈ szulkinSaddleFamily P R) :
    szulkinSaddleLevel φ ψ P R ≤
      ⨆ v : {v : X | P v = v ∧ ‖v‖ ≤ R}, szulkinAction φ ψ (γ v) :=
  iInf₂_le γ hγ

/-- Any common lower bound over `szulkinSaddleFamily P R` bounds `szulkinSaddleLevel φ ψ P R` from
below. -/
theorem le_szulkinSaddleLevel {φ : X → ℝ} {ψ : X → EReal} {P : X →L[ℝ] X} {R : ℝ} {a : EReal}
    (h : ∀ γ ∈ szulkinSaddleFamily P R,
      a ≤ ⨆ v : {v : X | P v = v ∧ ‖v‖ ≤ R}, szulkinAction φ ψ (γ v)) :
    a ≤ szulkinSaddleLevel φ ψ P R :=
  le_iInf₂ h

private theorem isCompact_saddleBall {P : X →L[ℝ] X}
    [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))] (R : ℝ) :
    IsCompact {v : X | P v = v ∧ ‖v‖ ≤ R} := by
  let V : Submodule ℝ X := LinearMap.range (P : X →ₗ[ℝ] X)
  have hsub : {v : X | P v = v ∧ ‖v‖ ≤ R} ⊆ V := fun v hv ↦ ⟨v, hv.1⟩
  have hsub_range : {v : X | P v = v ∧ ‖v‖ ≤ R} ⊆ range V.subtype := by simpa using hsub
  rw [(IsInducing.subtypeVal.isCompact_preimage_iff hsub_range).symm]
  change IsCompact (V.subtype ⁻¹' {v : X | P v = v ∧ ‖v‖ ≤ R})
  have hpre : V.subtype ⁻¹' {v : X | P v = v ∧ ‖v‖ ≤ R} =
      (V.subtype ⁻¹' {v : X | P v = v}) ∩ Metric.closedBall (0 : V) R := by
    ext y; simp [Metric.mem_closedBall, dist_zero_right]
  rw [hpre]
  exact (isCompact_closedBall (0 : V) R).of_isClosed_subset
    (((isClosed_eq P.continuous continuous_id).preimage continuous_subtypeVal).inter
      Metric.isClosed_closedBall) Set.inter_subset_right

private instance instCompactSpaceSaddleBall {P : X →L[ℝ] X}
    [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))] (R : ℝ) :
    CompactSpace {v : X | P v = v ∧ ‖v‖ ≤ R} :=
  isCompact_iff_compactSpace.1 (isCompact_saddleBall R)

private theorem convex_saddleBall (P : X →L[ℝ] X) (R : ℝ) :
    Convex ℝ {v : X | P v = v ∧ ‖v‖ ≤ R} := by
  have heq : {v : X | P v = v ∧ ‖v‖ ≤ R} =
      (LinearMap.eqLocus (P : X →ₗ[ℝ] X) LinearMap.id : Set X) ∩ Metric.closedBall (0 : X) R := by
    ext v; simp [Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact (LinearMap.eqLocus (P : X →ₗ[ℝ] X) LinearMap.id).convex.inter (convex_closedBall 0 R)

/-- **Topological intersection property**: if `P : X →L[ℝ] X` is a continuous linear projection
with finite-dimensional range and `R > 0`, then every `γ ∈ szulkinSaddleFamily P R` meets `ker P`
at some point `v` with `P v = v` and `‖v‖ ≤ R`. -/
theorem exists_mem_range_ker_of_mem_szulkinSaddleFamily {P : X →L[ℝ] X}
    (hP : P.comp P = P) [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))]
    {R : ℝ} (hR : 0 < R) {γ : C({v : X | P v = v ∧ ‖v‖ ≤ R}, X)}
    (hγ : γ ∈ szulkinSaddleFamily P R) :
    ∃ v : {v : X | P v = v ∧ ‖v‖ ≤ R}, P (γ v) = 0 := by
  let B : Set X := {v : X | P v = v ∧ ‖v‖ ≤ R}
  let V : Submodule ℝ X := LinearMap.range (P : X →ₗ[ℝ] X)
  have hBV : B ⊆ V := fun v hv ↦ ⟨v, hv.1⟩
  have hPP : ∀ x : X, P (P x) = P x := fun x ↦ DFunLike.congr_fun hP x
  let rad : B → ℝ := fun v ↦ max 1 (‖(v : X) - P (γ v)‖ / R)
  have hrad_pos (v : B) : 0 < rad v := zero_lt_one.trans_le (le_max_left 1 _)
  have hf_mem (v : B) : (rad v)⁻¹ • ((v : X) - P (γ v)) ∈ B := by
    refine ⟨by rw [map_smul, map_sub, v.property.1, hPP], ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hrad_pos v)),
      inv_mul_le_iff₀ (hrad_pos v)]
    exact (div_le_iff₀ hR).1 (le_max_right 1 _) |>.trans (by ring_nf; exact le_rfl)
  let f : C(B, B) :=
    ⟨fun v ↦ ⟨(rad v)⁻¹ • ((v : X) - P (γ v)), hf_mem v⟩, Continuous.subtype_mk
      (((continuous_const.max (((continuous_subtypeVal.sub
        (P.continuous.comp γ.continuous)).norm).div_const R)).inv₀
          fun v ↦ (hrad_pos v).ne').smul
        (continuous_subtypeVal.sub (P.continuous.comp γ.continuous))) _⟩
  obtain ⟨v, hv_fix⟩ := brouwerFixedPoint_compactConvex_finiteSpan V hBV
    (isCompact_saddleBall R) (convex_saddleBall P R) ⟨0, map_zero P, by simpa using hR.le⟩ f
  have hv_eq : (rad v)⁻¹ • ((v : X) - P (γ v)) = (v : X) := congrArg Subtype.val hv_fix
  have hrad_le_one : rad v ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hrad_eq : rad v = ‖(v : X) - P (γ v)‖ / R := max_eq_right_of_lt (by simpa [rad] using hgt)
    have hnorm_v : ‖(v : X)‖ = R := by
      rw [← hv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hrad_pos v)),
        (div_eq_iff hR.ne').1 hrad_eq.symm, ← mul_assoc, inv_mul_cancel₀ (hrad_pos v).ne', one_mul]
    have hdiff0 : (v : X) - P (γ v) = 0 := by rw [hγ v hnorm_v, v.property.1, sub_self]
    rw [hdiff0, norm_zero, zero_div] at hrad_eq; linarith
  rw [le_antisymm hrad_le_one (le_max_left 1 _), inv_one, one_smul, sub_eq_self] at hv_eq
  exact ⟨v, hv_eq⟩

/-- **Lower bound on the saddle minimax level**: if `szulkinAction φ ψ w ≥ (β : EReal)` on
`ker P`, then `(β : EReal) ≤ szulkinSaddleLevel φ ψ P R`. -/
theorem coe_le_szulkinSaddleLevel {φ : X → ℝ} {ψ : X → EReal} {P : X →L[ℝ] X}
    (hP : P.comp P = P) [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))]
    {R β : ℝ} (hR : 0 < R) (hw : ∀ w : X, P w = 0 → (β : EReal) ≤ szulkinAction φ ψ w) :
    (β : EReal) ≤ szulkinSaddleLevel φ ψ P R := by
  refine le_szulkinSaddleLevel fun γ hγ ↦ ?_
  obtain ⟨v, hv⟩ := exists_mem_range_ker_of_mem_szulkinSaddleFamily hP hR hγ
  exact (hw (γ v) hv).trans (le_iSup (fun u : {u : X | P u = u ∧ ‖u‖ ≤ R} ↦
    szulkinAction φ ψ (γ u)) v)

/-- **Upper bound on the saddle minimax level**: if `szulkinAction φ ψ v ≤ (M₀ : EReal)` on
`{v | P v = v ∧ ‖v‖ ≤ R}`, then `szulkinSaddleLevel φ ψ P R ≤ (M₀ : EReal)`. -/
theorem szulkinSaddleLevel_le_coe {φ : X → ℝ} {ψ : X → EReal} {P : X →L[ℝ] X}
    {R M₀ : ℝ} (hR : 0 < R)
    (hv : ∀ v : X, P v = v → ‖v‖ ≤ R → szulkinAction φ ψ v ≤ (M₀ : EReal)) :
    szulkinSaddleLevel φ ψ P R ≤ (M₀ : EReal) := by
  have : Nonempty {v : X | P v = v ∧ ‖v‖ ≤ R} := ⟨⟨0, map_zero P, by simpa using hR.le⟩⟩
  exact (szulkinSaddleLevel_le_iSup (id_mem_szulkinSaddleFamily P R)).trans
    (iSup_le fun u ↦ hv u u.property.1 u.property.2)

/-- **Finiteness and real bounds for `szulkinSaddleLevel`**: combining `coe_le_szulkinSaddleLevel`
and `szulkinSaddleLevel_le_coe` shows `szulkinSaddleLevel φ ψ P R` is a finite real number in
`[β, M₀]`. -/
theorem szulkinSaddleLevel_eq_coe_toReal {φ : X → ℝ} {ψ : X → EReal} {P : X →L[ℝ] X}
    (hP : P.comp P = P) [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))]
    {R β M₀ : ℝ} (hR : 0 < R)
    (hv : ∀ v : X, P v = v → ‖v‖ ≤ R → szulkinAction φ ψ v ≤ (M₀ : EReal))
    (hw : ∀ w : X, P w = 0 → (β : EReal) ≤ szulkinAction φ ψ w) :
    szulkinSaddleLevel φ ψ P R = ((szulkinSaddleLevel φ ψ P R).toReal : EReal) ∧
      β ≤ (szulkinSaddleLevel φ ψ P R).toReal ∧ (szulkinSaddleLevel φ ψ P R).toReal ≤ M₀ := by
  have hlo : (β : EReal) ≤ szulkinSaddleLevel φ ψ P R := coe_le_szulkinSaddleLevel hP hR hw
  have hhi : szulkinSaddleLevel φ ψ P R ≤ (M₀ : EReal) := szulkinSaddleLevel_le_coe hR hv
  have hcoe : szulkinSaddleLevel φ ψ P R = ((szulkinSaddleLevel φ ψ P R).toReal : EReal) :=
    (EReal.coe_toReal (hhi.trans_lt (EReal.coe_lt_top M₀)).ne
      ((EReal.bot_lt_coe β).trans_le hlo).ne').symm
  refine ⟨hcoe, ?_, ?_⟩
  · rw [hcoe, EReal.coe_le_coe_iff] at hlo; exact hlo
  · rw [hcoe, EReal.coe_le_coe_iff] at hhi; exact hhi
end SaddleFamily

/-! ### Szulkin Palais--Smale condition and Saddle Point Theorem -/
section SaddlePointTheorem
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The strong Szulkin Palais--Smale condition `(PS)_c` at level `c : ℝ`: every Szulkin
Palais--Smale sequence at level `c` admits a strongly convergent subsequence in `X`. -/
@[expose] def IsSzulkinPalaisSmaleAt (φ : X → ℝ) (ψ : X → EReal) (c : ℝ) : Prop :=
  ∀ u : ℕ → X, IsSzulkinPalaisSmaleSeqAt φ ψ c u →
    ∃ u_star : X, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (u ∘ k) atTop (nhds u_star)

/-- Definitional formula for `VariationalAnalysis.IsSzulkinPalaisSmaleAt`. -/
theorem isSzulkinPalaisSmaleAt_def (φ : X → ℝ) (ψ : X → EReal) (c : ℝ) :
    IsSzulkinPalaisSmaleAt φ ψ c =
      (∀ u : ℕ → X, IsSzulkinPalaisSmaleSeqAt φ ψ c u →
        ∃ u_star : X, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (u ∘ k) atTop (nhds u_star)) := rfl

/-- Unfolding equivalence for `VariationalAnalysis.IsSzulkinPalaisSmaleAt`. -/
@[simp, grind =]
theorem isSzulkinPalaisSmaleAt_iff {φ : X → ℝ} {ψ : X → EReal} {c : ℝ} :
    IsSzulkinPalaisSmaleAt φ ψ c ↔
      ∀ u : ℕ → X, IsSzulkinPalaisSmaleSeqAt φ ψ c u →
        ∃ u_star : X, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (u ∘ k) atTop (nhds u_star) := Iff.rfl

/-- Any strong limit point of a subsequence of a Szulkin Palais--Smale sequence at level `c` is a
Szulkin critical point at level `c`, provided `φ` is `C¹` and `ψ` is proper and lower
semicontinuous. -/
theorem isSzulkinCriticalPointAt_of_isSzulkinPalaisSmaleSeqAt_tendsto
    {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ) {ψ : X → EReal} (hproper : IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) {c : ℝ} {u : ℕ → X}
    (hps : IsSzulkinPalaisSmaleSeqAt φ ψ c u) {k : ℕ → ℕ} (hk : StrictMono k)
    {u_star : X} (htend : Tendsto (u ∘ k) atTop (nhds u_star)) :
    IsSzulkinCriticalPointAt φ ψ c u_star := by
  obtain ⟨hdom, hact, ε, _, _, hε_tend, hvar⟩ := isSzulkinPalaisSmaleSeqAt_iff.1 hps
  have hphi_tend : Tendsto (fun n ↦ φ (u (k n))) atTop (nhds (φ u_star)) :=
    (hφ.continuous.tendsto u_star).comp htend
  have hpsi_toReal_tend : Tendsto (fun n ↦ (ψ (u (k n))).toReal) atTop (nhds (c - φ u_star)) :=
    ((hact.comp hk.tendsto_atTop).sub hphi_tend).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [toReal_szulkinAction (hdom (k n)).2 (hdom (k n)).1]; ring
  have hev_psi_le : ∀ᶠ n in atTop, ψ (u (k n)) ≤ ((c - φ u_star + 1 : ℝ) : EReal) := by
    filter_upwards [hpsi_toReal_tend.eventually
      (Iio_mem_nhds (by linarith : c - φ u_star < c - φ u_star + 1))] with n hn
    rw [← EReal.coe_toReal (hdom (k n)).2 (hdom (k n)).1, EReal.coe_le_coe_iff]; exact hn.le
  have hu_top : ψ u_star ≠ ⊤ := fun htop ↦ by
    have hlt : ((c - φ u_star + 1 : ℝ) : EReal) < ψ u_star := htop ▸ EReal.coe_lt_top _
    have hev1 : ∀ᶠ n in atTop, ((c - φ u_star + 1 : ℝ) : EReal) < ψ (u (k n)) :=
      htend.eventually ((hlsc.isOpen_preimage _).mem_nhds hlt)
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev_psi_le).exists; exact not_lt_of_ge hn2 hn1
  have hu_bot : ψ u_star ≠ ⊥ := hproper.ne_bot u_star
  have hpsi_star_le : (ψ u_star).toReal ≤ c - φ u_star := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hlt : (((ψ u_star).toReal - δ / 2 : ℝ) : EReal) < ψ u_star := by
      conv_rhs => rw [← EReal.coe_toReal hu_top hu_bot]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    have hev1 : ∀ᶠ n in atTop, (((ψ u_star).toReal - δ / 2 : ℝ) : EReal) < ψ (u (k n)) :=
      htend.eventually ((hlsc.isOpen_preimage _).mem_nhds hlt)
    obtain ⟨n, hn1, hn2⟩ := (hev1.and (hpsi_toReal_tend.eventually
      (Iio_mem_nhds (by linarith : c - φ u_star < c - φ u_star + δ / 2)))).exists
    conv_rhs at hn1 => rw [← EReal.coe_toReal (hdom (k n)).2 (hdom (k n)).1]
    linarith [EReal.coe_lt_coe_iff.1 hn1]
  have hfd_lim (w : X) : Tendsto (fun n ↦ fderiv ℝ φ (u (k n)) (w - u (k n))) atTop
      (nhds (fderiv ℝ φ u_star (w - u_star))) := by
    have hdiff_tend : Tendsto (fun n ↦ w - u (k n)) atTop (nhds (w - u_star)) :=
      (tendsto_const_nhds (x := w)).sub htend
    have hfd1 : Tendsto (fun n ↦ (fderiv ℝ φ (u (k n)) - fderiv ℝ φ u_star) (w - u (k n)))
        atTop (nhds 0) := by
      refine squeeze_zero_norm (fun _ ↦ ContinuousLinearMap.le_opNorm _ _) ?_
      have hn1 : Tendsto (fun n ↦ ‖fderiv ℝ φ (u (k n)) - fderiv ℝ φ u_star‖) atTop (nhds 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1
          (((hφ.continuous_fderiv one_ne_zero).tendsto u_star).comp htend)
      simpa using hn1.mul ((continuous_norm.tendsto _).comp hdiff_tend)
    have hfd2 := ((fderiv ℝ φ u_star).continuous.tendsto _).comp hdiff_tend
    simpa using (hfd1.add hfd2).congr fun _ ↦ by simp [sub_add_cancel]
  have herr_lim (w : X) : Tendsto (fun n ↦ -(ε (k n) * ‖w - u (k n)‖)) atTop (nhds 0) := by
    simpa using ((hε_tend.comp hk.tendsto_atTop).mul
      ((continuous_norm.tendsto _).comp ((tendsto_const_nhds (x := w)).sub htend))).neg
  have hcrit : IsSzulkinCriticalPt φ ψ u_star := by
    refine ⟨hu_bot, hu_top, fun v ↦ ?_⟩
    rcases eq_or_ne (ψ v) ⊤ with hv_top | hv_top
    · rw [szulkinVariation_eq_top_of_right hu_bot hv_top]; exact le_top
    · have hv_bot : ψ v ≠ ⊥ := hproper.ne_bot v
      rw [szulkinVariation_of_ne_top hu_top hu_bot hv_top hv_bot, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      have hle_lim : 0 ≤ fderiv ℝ φ u_star (v - u_star) + (ψ v).toReal - (c - φ u_star) :=
        le_of_tendsto_of_tendsto (herr_lim v)
          (((hfd_lim v).add tendsto_const_nhds).sub hpsi_toReal_tend)
          (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.1 <| by
            simpa [szulkinVariation_of_ne_top (hdom (k n)).2 (hdom (k n)).1 hv_top hv_bot] using
              hvar (k n) v)
      linarith
  have hpsi_star_ge : c - φ u_star ≤ (ψ u_star).toReal := by
    have hrhs_tend : Tendsto (fun n ↦ fderiv ℝ φ (u (k n)) (u_star - u (k n)) +
        (ψ u_star).toReal - (ψ (u (k n))).toReal) atTop
        (nhds ((ψ u_star).toReal - (c - φ u_star))) := by
      simpa using ((hfd_lim u_star).add tendsto_const_nhds).sub hpsi_toReal_tend
    have hle_lim : 0 ≤ (ψ u_star).toReal - (c - φ u_star) :=
      le_of_tendsto_of_tendsto (herr_lim u_star) hrhs_tend
        (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.1 <| by
          simpa [szulkinVariation_of_ne_top (hdom (k n)).2 (hdom (k n)).1 hu_top hu_bot] using
            hvar (k n) u_star)
    linarith
  refine ⟨hcrit, ?_⟩
  rw [szulkinAction_eq_coe hu_top hu_bot, le_antisymm hpsi_star_le hpsi_star_ge]; ring_nf

private theorem lowerSemicontinuous_szulkinAction {Y : Type*} [TopologicalSpace Y]
    {φ : Y → ℝ} (hφ : Continuous φ) {ψ : Y → EReal} (hproper : IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) : LowerSemicontinuous (szulkinAction φ ψ) := by
  intro x a ha
  induction a with
  | bot => exact Eventually.of_forall fun y ↦
      bot_lt_iff_ne_bot.mpr (szulkinAction_ne_bot (hproper.ne_bot y))
  | top => exact False.elim (not_top_lt ha)
  | coe M =>
    rw [szulkinAction_apply] at ha
    have hu : ∃ r : ℝ, (r : EReal) < ψ x ∧ M < φ x + r := by
      by_cases hx_top : ψ x = ⊤
      · exact ⟨M - φ x + 1, hx_top ▸ EReal.coe_lt_top _, by linarith⟩
      · have hcoe : ψ x = ((ψ x).toReal : EReal) :=
          (EReal.coe_toReal hx_top (hproper.ne_bot x)).symm
        change ((M : ℝ) : EReal) < (φ x : EReal) + ψ x at ha
        conv_rhs at ha => rw [hcoe, ← EReal.coe_add]
        rw [EReal.coe_lt_coe_iff] at ha
        refine ⟨(ψ x).toReal - (φ x + (ψ x).toReal - M) / 2, ?_, by linarith⟩
        conv_rhs => rw [hcoe]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
    obtain ⟨r, hr_lt, hM_lt⟩ := hu
    filter_upwards [hlsc x r hr_lt,
      (hφ.tendsto x).eventually (Ioi_mem_nhds (by linarith : M - r < φ x))] with y hy_psi hy_phi
    change ((M : ℝ) : EReal) < szulkinAction φ ψ y
    rw [szulkinAction_apply]
    rcases eq_or_ne (ψ y) ⊤ with hy_top | hy_top
    · rw [hy_top, EReal.coe_add_top]; exact EReal.coe_lt_top _
    · have hcoe_y : ψ y = ((ψ y).toReal : EReal) :=
        (EReal.coe_toReal hy_top (hproper.ne_bot y)).symm
      have hy_psi' : r < (ψ y).toReal := EReal.coe_lt_coe_iff.1 (hcoe_y ▸ hy_psi)
      rw [hcoe_y, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

private theorem exists_segment_slope_step
    {φ : X → ℝ} {ψ : X → EReal} (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2})
    (hproper : IsProper ψ) {u : X} (hu_top : ψ u ≠ ⊤) {ε : ℝ} (hε : 0 < ε)
    (hslope : ENNReal.ofReal (2 * ε) < szulkinSlope φ ψ u) :
    ∃ z : X, z ≠ u ∧ ‖z - u‖ ≤ 1 ∧ ψ z ≠ ⊤ ∧
      φ u + fderiv ℝ φ u (z - u) + (ψ z).toReal -
        (szulkinAction φ ψ u).toReal + 2 * ε * ‖z - u‖ < 0 := by
  have hnot_all : ¬ ∀ v : X, ((-(2 * ε * ‖v - u‖) : ℝ) : EReal) ≤ szulkinVariation φ ψ u v :=
    mt (szulkinSlope_le_ofReal_iff hconv hproper.ne_bot hu_top (by positivity)).2
      (not_le.2 hslope)
  push Not at hnot_all
  obtain ⟨z₀, hz₀⟩ := hnot_all
  have hz₀_top : ψ z₀ ≠ ⊤ := fun htop ↦ by
    rw [szulkinVariation_eq_top_of_right (hproper.ne_bot u) htop] at hz₀; exact not_top_lt hz₀
  have hz₀_ne : z₀ ≠ u := fun heq ↦ by
    subst heq; rw [szulkinVariation_self hu_top (hproper.ne_bot z₀), sub_self, norm_zero,
      mul_zero, neg_zero, EReal.coe_zero] at hz₀; exact lt_irrefl _ hz₀
  have hd₀_pos : 0 < ‖z₀ - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hz₀_ne)
  set s : ℝ := min 1 (1 / ‖z₀ - u‖)
  have hs_pos : 0 < s := lt_min zero_lt_one (one_div_pos.2 hd₀_pos)
  let z : X := (1 - s) • u + s • z₀
  have hzu : z - u = s • (z₀ - u) := by dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
  have hnorm_zu : ‖z - u‖ = s * ‖z₀ - u‖ := by
    rw [hzu, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
  have hz_ne : z ≠ u := fun heq ↦ by
    have h0 : ‖z - u‖ = 0 := by rw [heq, sub_self, norm_zero]
    rw [hnorm_zu] at h0; nlinarith
  have hz_le_one : ‖z - u‖ ≤ 1 := by
    rw [hnorm_zu]
    exact (mul_le_mul_of_nonneg_right (min_le_right 1 _) hd₀_pos.le).trans
      (by rw [one_div_mul_cancel hd₀_pos.ne'])
  have hpsi_le : ψ z ≤ (((1 - s) * (ψ u).toReal + s * (ψ z₀).toReal : ℝ) : EReal) :=
    le_coe_of_convex_epigraph hconv hu_top hz₀_top
      (by linarith [min_le_left (1 : ℝ) (1 / ‖z₀ - u‖)]) hs_pos.le (by ring)
  have hz_top : ψ z ≠ ⊤ := (hpsi_le.trans_lt (EReal.coe_lt_top _)).ne
  have hpsi_real : (ψ z).toReal ≤ (1 - s) * (ψ u).toReal + s * (ψ z₀).toReal := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hz_top (hproper.ne_bot z)]; exact hpsi_le
  rw [szulkinVariation_of_ne_top hu_top (hproper.ne_bot u) hz₀_top (hproper.ne_bot z₀),
    EReal.coe_lt_coe_iff] at hz₀
  refine ⟨z, hz_ne, hz_le_one, hz_top, ?_⟩
  rw [toReal_szulkinAction hu_top (hproper.ne_bot u), hnorm_zu, hzu, map_smul, smul_eq_mul]
  nlinarith

private theorem psi_convexComb_le {ι : Type*} (s : Finset ι) {ψ : X → EReal}
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hproper : IsProper ψ)
    {w : X} {z : ι → X} (hw : ψ w ≠ ⊤) (hz : ∀ i ∈ s, ψ (z i) ≠ ⊤)
    {θ : ι → ℝ} (hθ_nonneg : ∀ i ∈ s, 0 ≤ θ i) (hθ_sum : ∑ i ∈ s, θ i ≤ 1) :
    ψ ((1 - ∑ i ∈ s, θ i) • w + ∑ i ∈ s, θ i • z i) ≤
      (((1 - ∑ i ∈ s, θ i) * (ψ w).toReal + ∑ i ∈ s, θ i * (ψ (z i)).toReal : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on generalizing θ with
  | empty => simp [EReal.coe_toReal hw (hproper.ne_bot w)]
  | @insert a t ha ih =>
    have hsum_ins : ∑ i ∈ insert a t, θ i = θ a + ∑ i ∈ t, θ i := Finset.sum_insert ha
    have hθa_nn : 0 ≤ θ a := hθ_nonneg a (Finset.mem_insert_self a t)
    have ht_nn : ∀ i ∈ t, 0 ≤ θ i := fun i hi ↦ hθ_nonneg i (Finset.mem_insert_of_mem hi)
    have hsum_t_nn : 0 ≤ ∑ i ∈ t, θ i := Finset.sum_nonneg ht_nn
    rcases eq_or_lt_of_le (by linarith [hsum_ins ▸ hθ_sum] : θ a ≤ 1) with hθa_eq | hθa_lt
    · have ht0 : ∀ i ∈ t, θ i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg ht_nn).1 (by linarith [hsum_ins ▸ hθ_sum])
      rw [hsum_ins, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_eq_zero ht0,
        Finset.sum_eq_zero fun i hi ↦ by rw [ht0 i hi, zero_smul],
        Finset.sum_eq_zero fun i hi ↦ by rw [ht0 i hi, zero_mul], hθa_eq]
      simp [EReal.coe_toReal (hz a (Finset.mem_insert_self a t)) (hproper.ne_bot (z a))]
    · set r : ℝ := 1 - θ a
      have hr_pos : 0 < r := sub_pos.2 hθa_lt
      let θ' : ι → ℝ := fun i ↦ θ i / r
      have hθ'_eq : ∑ i ∈ t, θ' i = (∑ i ∈ t, θ i) / r := (Finset.sum_div t θ r).symm
      have hθ'_le : ∑ i ∈ t, θ' i ≤ 1 := by
        rw [hθ'_eq, div_le_one hr_pos]; linarith [hsum_ins ▸ hθ_sum]
      let u_t : X := (1 - ∑ i ∈ t, θ' i) • w + ∑ i ∈ t, θ' i • z i
      have hih := ih (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ div_nonneg (ht_nn i hi) hr_pos.le) hθ'_le
      have hut_top : ψ u_t ≠ ⊤ := (hih.trans_lt (EReal.coe_lt_top _)).ne
      have hut_real : (ψ u_t).toReal ≤
          (1 - ∑ i ∈ t, θ' i) * (ψ w).toReal + ∑ i ∈ t, θ' i * (ψ (z i)).toReal := by
        rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hut_top (hproper.ne_bot u_t)]
      have hcomb_eq : (1 - ∑ i ∈ insert a t, θ i) • w + ∑ i ∈ insert a t, θ i • z i =
          r • u_t + θ a • z a := by
        dsimp only [u_t, θ']; rw [hsum_ins, Finset.sum_insert ha, smul_add, Finset.smul_sum,
          smul_smul]
        have hcoeff : r * (1 - ∑ i ∈ t, θ i / r) = 1 - (θ a + ∑ i ∈ t, θ i) := by
          rw [← Finset.sum_div, mul_sub, mul_one, mul_div_cancel₀ _ hr_pos.ne']; dsimp [r]; ring
        have hsum_z : ∑ i ∈ t, r • (θ i / r) • z i = ∑ i ∈ t, θ i • z i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']
        rw [hcoeff, hsum_z]; abel
      rw [hcomb_eq]
      refine (le_coe_of_convex_epigraph hconv hut_top (hz a (Finset.mem_insert_self a t))
        hr_pos.le hθa_nn (by dsimp [r]; ring)).trans ?_
      rw [EReal.coe_le_coe_iff, hsum_ins, Finset.sum_insert ha]
      have hmul_ih := mul_le_mul_of_nonneg_left hut_real hr_pos.le
      have hp1 : r * ∑ i ∈ t, θ' i * (ψ (z i)).toReal = ∑ i ∈ t, θ i * (ψ (z i)).toReal := by
        dsimp [θ']; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hr_pos.ne']
      have hp2 : r * ((1 - ∑ i ∈ t, θ' i) * (ψ w).toReal) =
          (1 - (θ a + ∑ i ∈ t, θ i)) * (ψ w).toReal := by
        rw [hθ'_eq, ← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hr_pos.ne']; dsimp [r]; ring
      linarith

private theorem convexComb_action_step_le
    {ι : Type*} (s : Finset ι) {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ) {ψ : X → EReal}
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hproper : IsProper ψ)
    {w : X} {z : ι → X} {θ : ι → ℝ} (hw : ψ w ≠ ⊤) (hz : ∀ i ∈ s, ψ (z i) ≠ ⊤)
    (hθ_nonneg : ∀ i ∈ s, 0 ≤ θ i) (hθ_sum : ∑ i ∈ s, θ i ≤ 1)
    {η : ℝ} (hη : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ φ (w + τ • ∑ i ∈ s, θ i • (z i - w)) - fderiv ℝ φ w‖ ≤ η) :
    let y := (1 - ∑ i ∈ s, θ i) • w + ∑ i ∈ s, θ i • z i
    let d := ∑ i ∈ s, θ i • (z i - w)
    ψ y ≠ ⊤ ∧
      (szulkinAction φ ψ y).toReal ≤
        (1 - ∑ i ∈ s, θ i) * (szulkinAction φ ψ w).toReal +
          (∑ i ∈ s, θ i * (φ w + fderiv ℝ φ w (z i - w) + (ψ (z i)).toReal)) + η * ‖d‖ := by
  intro y d
  have hpsi_y_le := psi_convexComb_le s hconv hproper hw hz hθ_nonneg hθ_sum
  have hy_top : ψ y ≠ ⊤ := (hpsi_y_le.trans_lt (EReal.coe_lt_top _)).ne
  have hy_real : (ψ y).toReal ≤
      (1 - ∑ i ∈ s, θ i) * (ψ w).toReal + ∑ i ∈ s, θ i * (ψ (z i)).toReal := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hy_top (hproper.ne_bot y)]
  have hyd : y = w + d := by
    dsimp only [y, d]; rw [sub_smul, one_smul, Finset.sum_smul]
    simp_rw [smul_sub]; rw [Finset.sum_sub_distrib]; abel
  have hsum_fd : ∑ i ∈ s, θ i * fderiv ℝ φ w (z i - w) = fderiv ℝ φ w d := by
    dsimp only [d]; rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  let g : ℝ → ℝ := fun t ↦ φ (w + t • d)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ φ (w + t • d) d
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t :=
    ((hφ.differentiable one_ne_zero (w + t • d)).hasFDerivAt).comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const d).const_add w)
  obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  rw [sub_zero, div_one] at hslope
  have hrem_le : φ y - φ w - ∑ i ∈ s, θ i * fderiv ℝ φ w (z i - w) ≤ η * ‖d‖ := by
    rw [← (by simp [g, hyd] : g 1 = φ y), ← (by simp [g] : g 0 = φ w), ← hslope, hsum_fd]
    change (fderiv ℝ φ (w + τ • d) - fderiv ℝ φ w) d ≤ η * ‖d‖
    exact (Real.le_norm_self _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hη τ ⟨hτ.1.le, hτ.2.le⟩) (norm_nonneg d)))
  have halg : φ w + ∑ i ∈ s, θ i * fderiv ℝ φ w (z i - w) +
      ((1 - ∑ i ∈ s, θ i) * (ψ w).toReal + ∑ i ∈ s, θ i * (ψ (z i)).toReal) =
      (1 - ∑ i ∈ s, θ i) * (szulkinAction φ ψ w).toReal +
        ∑ i ∈ s, θ i * (φ w + fderiv ℝ φ w (z i - w) + (ψ (z i)).toReal) := by
    rw [toReal_szulkinAction hw (hproper.ne_bot w)]
    conv_lhs => enter [1, 1]; rw [show φ w = (1 - ∑ i ∈ s, θ i) * φ w + ∑ i ∈ s, θ i * φ w by
      rw [← Finset.sum_mul]; ring]
    have hsum_merge : (∑ i ∈ s, θ i * φ w) + (∑ i ∈ s, θ i * fderiv ℝ φ w (z i - w)) +
        (∑ i ∈ s, θ i * (ψ (z i)).toReal) =
        ∑ i ∈ s, θ i * (φ w + fderiv ℝ φ w (z i - w) + (ψ (z i)).toReal) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [toReal_szulkinAction hy_top (hproper.ne_bot y)]; exact ⟨hy_top, by linarith⟩

private theorem mvt_convexComb_bound {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ)
    {u y : X} {s η : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hfd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ φ (u + τ • (y - u)) - fderiv ℝ φ u‖ ≤ η) :
    φ ((1 - s) • y + s • u) - ((1 - s) * φ y + s * φ u) ≤ (1 - s) * (2 * η * ‖y - u‖) := by
  let g : ℝ → ℝ := fun τ ↦ φ (u + τ • (y - u))
  let g' : ℝ → ℝ := fun τ ↦ fderiv ℝ φ (u + τ • (y - u)) (y - u)
  have hg_deriv (τ : ℝ) : HasDerivAt g (g' τ) τ :=
    ((hφ.differentiable one_ne_zero (u + τ • (y - u))).hasFDerivAt).comp_hasDerivAt τ
      (by simpa using ((hasDerivAt_id τ).smul_const (y - u)).const_add u)
  by_cases hs_eq : s = 1
  · subst hs_eq; simp
  · have h1s_pos : 0 < 1 - s := sub_pos.2 (lt_of_le_of_ne hs1 hs_eq)
    obtain ⟨τ₁, hτ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope g g' h1s_pos
      (fun τ _ ↦ (hg_deriv τ).continuousAt.continuousWithinAt) (fun τ _ ↦ hg_deriv τ)
    obtain ⟨τ₂, hτ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
      (fun τ _ ↦ (hg_deriv τ).continuousAt.continuousWithinAt) (fun τ _ ↦ hg_deriv τ)
    rw [sub_zero] at hsl₁ hsl₂; rw [div_one] at hsl₂
    have h1 : φ ((1 - s) • y + s • u) - φ u = (1 - s) * g' τ₁ := by
      rw [← (by simp only [g, show (1 - s) • y + s • u = u + (1 - s) • (y - u) by module] :
          g (1 - s) = φ ((1 - s) • y + s • u)),
        ← (by simp [g] : g 0 = φ u), hsl₁, mul_div_cancel₀ _ h1s_pos.ne']
    have h2 : φ y - φ u = g' τ₂ := by
      rw [← (by simp [g] : g 1 = φ y), ← (by simp [g] : g 0 = φ u), ← hsl₂]
    have hdiff_fd : ‖fderiv ℝ φ (u + τ₁ • (y - u)) - fderiv ℝ φ (u + τ₂ • (y - u))‖ ≤ 2 * η := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ φ u) _).trans ?_
      rw [norm_sub_rev (fderiv ℝ φ u)]
      linarith [hfd τ₁ ⟨hτ₁.1.le, hτ₁.2.le.trans (sub_le_self 1 hs0)⟩, hfd τ₂ ⟨hτ₂.1.le, hτ₂.2.le⟩]
    rw [show φ ((1 - s) • y + s • u) - ((1 - s) * φ y + s * φ u) =
      (φ ((1 - s) • y + s • u) - φ u) - (1 - s) * (φ y - φ u) by ring, h1, h2, ← mul_sub]
    exact mul_le_mul_of_nonneg_left
      ((Real.le_norm_self _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hdiff_fd (norm_nonneg (y - u))))) h1s_pos.le

private theorem exists_interior_action_drop
    {P : X →L[ℝ] X}
    [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))]
    {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ) {ψ : X → EReal}
    (hproper : IsProper ψ) (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2})
    {R α c ε Φ_val : ℝ} (hR : 0 < R) (hε_pos : 0 < ε) (hε_gap : ε < (c - α) / 4)
    (hS : ∀ v : X, P v = v → ‖v‖ = R → szulkinAction φ ψ v ≤ (α : EReal))
    {γ : C({v : X | P v = v ∧ ‖v‖ ≤ R}, X)}
    (hγ_mem : γ ∈ szulkinSaddleFamily P R)
    (hγ_top : ∀ v : {v : X | P v = v ∧ ‖v‖ ≤ R}, ψ (γ v) ≠ ⊤)
    (hγ_le_Φ : ∀ v : {v : X | P v = v ∧ ‖v‖ ≤ R}, (szulkinAction φ ψ (γ v)).toReal ≤ Φ_val)
    (hΦ_ge : c ≤ Φ_val)
    (hslope_gt : ∀ v : {v : X | P v = v ∧ ‖v‖ ≤ R},
      c - ε ≤ (szulkinAction φ ψ (γ v)).toReal → ENNReal.ofReal (2 * ε) < szulkinSlope φ ψ (γ v)) :
    ∃ (γ_tilde : C({v : X | P v = v ∧ ‖v‖ ≤ R}, X)) (ρ₀ t : ℝ),
      0 < ρ₀ ∧ 0 < t ∧ t ≤ 1 / 2 ∧ t ≤ (c - α) / (2 * ε * ρ₀) ∧
      (∀ (w : {v : X | P v = v ∧ ‖v‖ ≤ R}) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 →
        ‖fderiv ℝ φ (γ w + τ • (γ_tilde w - γ w)) - fderiv ℝ φ (γ w)‖ ≤ (1 / 32) * ε) ∧
      (∀ w : {v : X | P v = v ∧ ‖v‖ ≤ R}, ‖γ_tilde w - γ w‖ ≤ (5 / 4) * ρ₀ * t) ∧
      (∀ w : {v : X | P v = v ∧ ‖v‖ ≤ R},
        ψ (γ_tilde w) ≠ ⊤ ∧
          (szulkinAction φ ψ (γ_tilde w)).toReal ≤ Φ_val - (187 / 128) * ε * ρ₀ * t) := by
  classical
  let B := {v : X | P v = v ∧ ‖v‖ ≤ R}
  have hB_nonempty : Nonempty B := ⟨⟨0, map_zero P, by simpa using hR.le⟩⟩
  have hγ_coe (v : B) :
      szulkinAction φ ψ (γ v) = (((szulkinAction φ ψ (γ v)).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal ((szulkinAction_ne_top_iff (hproper.ne_bot _)).2 (hγ_top v))
      (szulkinAction_ne_bot (hproper.ne_bot _))).symm
  let g1 : X → B → ℝ := fun zp w ↦
    φ (γ w) + fderiv ℝ φ (γ w) (zp - γ w) + (ψ zp).toReal - Φ_val + 2 * ε * ‖zp - γ w‖
  let g2 : X → B → ℝ := fun zp w ↦ ‖zp - γ w‖
  have hg1_cont (zp : X) : Continuous (g1 zp) := by
    have hfd : Continuous fun w : B ↦ fderiv ℝ φ (γ w) (zp - γ w) :=
      ((hφ.continuous_fderiv one_ne_zero).comp γ.continuous).clm_apply
        (continuous_const.sub γ.continuous)
    exact (((hφ.continuous.comp γ.continuous).add hfd).add continuous_const).sub
      continuous_const |>.add (continuous_const.mul (continuous_const.sub γ.continuous).norm)
  have hg2_cont (zp : X) : Continuous (g2 zp) := (continuous_const.sub γ.continuous).norm
  have hcover_ex : ∀ p : B, ∃ (zp : X) (dp ηp : ℝ) (Up : Set B),
      0 < dp ∧ 0 < ηp ∧ ψ zp ≠ ⊤ ∧ IsOpen Up ∧ p ∈ Up ∧
      (∀ w ∈ Up, φ (γ w) + fderiv ℝ φ (γ w) (zp - γ w) + (ψ zp).toReal ≤
        Φ_val - ηp - 2 * ε * ‖zp - γ w‖) ∧
      (c - ε ≤ (szulkinAction φ ψ (γ p)).toReal →
        ∀ w ∈ Up, (3 / 4) * dp ≤ ‖zp - γ w‖ ∧ ‖zp - γ w‖ ≤ (5 / 4) * dp ∧ ‖(w : X)‖ < R) ∧
      (¬ (c - ε ≤ (szulkinAction φ ψ (γ p)).toReal) →
        ∀ w ∈ Up, ‖zp - γ w‖ ≤ ηp / (2 * ε)) := by
    intro p
    by_cases hp : c - ε ≤ (szulkinAction φ ψ (γ p)).toReal
    · have hp_not_sphere : ‖(p : X)‖ ≠ R := fun hnorm ↦ by
        have hγp : γ p = (p : X) := hγ_mem p hnorm
        have hle := hS (p : X) p.property.1 hnorm
        rw [← hγp, hγ_coe p, EReal.coe_le_coe_iff] at hle
        linarith
      have hp_lt_R : ‖(p : X)‖ < R := lt_of_le_of_ne p.property.2 hp_not_sphere
      obtain ⟨zp, hzp_ne, _, hzp_top, hstep⟩ :=
        exists_segment_slope_step hconv hproper (hγ_top p) hε_pos (hslope_gt p hp)
      set dp : ℝ := ‖zp - γ p‖
      have hdp_pos : 0 < dp := norm_pos_iff.2 (sub_ne_zero.2 hzp_ne)
      have hp_le_Φ : (szulkinAction φ ψ (γ p)).toReal ≤ Φ_val := hγ_le_Φ p
      set ηp : ℝ := -(g1 zp p) / 2
      have hηp_pos : 0 < ηp := by dsimp only [ηp, g1]; linarith
      let Up : Set B :=
        {w : B | g1 zp w < -ηp ∧ (3 / 4) * dp < g2 zp w ∧ g2 zp w < (5 / 4) * dp ∧ ‖(w : X)‖ < R}
      have hUp_open : IsOpen Up :=
        (isOpen_lt (hg1_cont zp) continuous_const).inter
          ((isOpen_lt continuous_const (hg2_cont zp)).inter
            ((isOpen_lt (hg2_cont zp) continuous_const).inter
              (isOpen_lt continuous_subtypeVal.norm continuous_const)))
      have hp_in : p ∈ Up := ⟨by dsimp only [ηp]; linarith,
        by dsimp only [g2]; linarith, by dsimp only [g2]; linarith, hp_lt_R⟩
      exact ⟨zp, dp, ηp, Up, hdp_pos, hηp_pos, hzp_top, hUp_open, hp_in,
        fun w hw ↦ by have h := hw.1; dsimp only [g1] at h; linarith,
        fun _ w hw ↦ ⟨hw.2.1.le, hw.2.2.1.le, hw.2.2.2⟩,
        fun hnot ↦ (hnot hp).elim⟩
    · set zp : X := γ p
      set ηp : ℝ := (Φ_val - (szulkinAction φ ψ (γ p)).toReal) / 2
      have hηp_pos : 0 < ηp := by dsimp only [ηp]; linarith
      let Up : Set B := {w : B | g1 zp w < -ηp ∧ g2 zp w < ηp / (2 * ε)}
      have hUp_open : IsOpen Up :=
        (isOpen_lt (hg1_cont zp) continuous_const).inter (isOpen_lt (hg2_cont zp) continuous_const)
      have hp_in : p ∈ Up := by
        refine ⟨?_, ?_⟩
        · dsimp only [g1, zp, ηp]
          rw [sub_self, map_zero, norm_zero, mul_zero, add_zero, add_zero,
            ← toReal_szulkinAction (hγ_top p) (hproper.ne_bot (γ p))]
          linarith
        · dsimp only [g2, zp]; rw [sub_self, norm_zero]; positivity
      exact ⟨zp, 1, ηp, Up, zero_lt_one, hηp_pos, hγ_top p, hUp_open, hp_in,
        fun w hw ↦ by have h := hw.1; dsimp only [g1] at h; linarith,
        fun hyes ↦ (hp hyes).elim,
        fun _ w hw ↦ hw.2.le⟩
  choose z d η U hd_pos hη_pos hz_top hU_open hp_in hU_drop hU_pos hU_neg using hcover_ex
  choose rad hrad_pos hrad_sub using fun p : B ↦ Metric.isOpen_iff.1 (hU_open p) p (hp_in p)
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun p : B ↦ Metric.ball p (rad p)) (fun _ ↦ Metric.isOpen_ball)
    fun w _ ↦ mem_iUnion.2 ⟨w, Metric.mem_ball_self (hrad_pos w)⟩
  have hF_ne : F.Nonempty := by
    let ⟨w₀⟩ := hB_nonempty; obtain ⟨p, hpF, _⟩ := mem_iUnion₂.1 (hF_cov (mem_univ w₀))
    exact ⟨p, hpF⟩
  let tent : B → B → ℝ := fun p w ↦ max 0 (rad p - dist w p)
  have htent_cont (p : B) : Continuous (tent p) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have htent_zero {p w : B} (hw : w ∉ U p) : tent p w = 0 := max_eq_left <| by
    linarith [show ¬ dist w p < rad p from fun h ↦ hw (hrad_sub p (Metric.mem_ball.2 h))]
  let S : B → ℝ := fun w ↦ ∑ p ∈ F, tent p w
  have hS_cont : Continuous S := by change Continuous fun w ↦ ∑ p ∈ F, tent p w; fun_prop
  have hS_pos (w : B) : 0 < S w := by
    obtain ⟨p, hpF, hwp⟩ := mem_iUnion₂.1 (hF_cov (mem_univ w))
    exact Finset.sum_pos' (fun q _ ↦ le_max_left 0 _)
      ⟨p, hpF, lt_max_of_lt_right (sub_pos.2 (Metric.mem_ball.1 hwp))⟩
  let α_pu : B → B → ℝ := fun p w ↦ tent p w / S w
  have hα_cont (p : B) : Continuous (α_pu p) := (htent_cont p).div hS_cont fun w ↦ (hS_pos w).ne'
  have hα_nonneg (p w : B) : 0 ≤ α_pu p w := div_nonneg (le_max_left 0 _) (hS_pos w).le
  have hα_sum (w : B) : ∑ p ∈ F, α_pu p w = 1 := by rw [← Finset.sum_div, div_self (hS_pos w).ne']
  have hα_zero {p w : B} (hw : w ∉ U p) : α_pu p w = 0 := by simp [α_pu, htent_zero hw]
  set η₀ : ℝ := F.inf' hF_ne η
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hF_ne).2 fun p _ ↦ hη_pos p
  set d_min : ℝ := F.inf' hF_ne d
  have hd_min_pos : 0 < d_min := (Finset.lt_inf'_iff hF_ne).2 fun p _ ↦ hd_pos p
  set ρ₀ : ℝ := min d_min (η₀ / (2 * ε))
  have hρ₀_pos : 0 < ρ₀ := lt_min hd_min_pos (by positivity)
  let μ : B → ℝ := fun p ↦
    if c - ε ≤ (szulkinAction φ ψ (γ p)).toReal then ρ₀ / d p else ρ₀ / (η p / (2 * ε))
  have hμ_pos (p : B) : 0 < μ p := by
    dsimp only [μ]; split_ifs
    · exact div_pos hρ₀_pos (hd_pos p)
    · exact div_pos hρ₀_pos (div_pos (hη_pos p) (by positivity))
  have hμ_le_one {p : B} (hpF : p ∈ F) : μ p ≤ 1 := by
    dsimp only [μ]; split_ifs
    · exact (div_le_one (hd_pos p)).2 ((min_le_left _ _).trans (Finset.inf'_le d hpF))
    · exact (div_le_one (div_pos (hη_pos p) (by positivity))).2
        ((min_le_right _ _).trans ((div_le_div_iff_of_pos_right (by positivity)).2
          (Finset.inf'_le η hpF)))
  let dir : B → X := fun w ↦ ∑ p ∈ F, (μ p * α_pu p w) • (z p - γ w)
  have hdir_cont : Continuous dir := by
    change Continuous fun w ↦ ∑ p ∈ F, (μ p * α_pu p w) • (z p - γ w); fun_prop
  have hdir_norm (w : B) : ‖dir w‖ ≤ (5 / 4) * ρ₀ := by
    calc ‖dir w‖ ≤ ∑ p ∈ F, ‖(μ p * α_pu p w) • (z p - γ w)‖ := norm_sum_le F _
      _ = ∑ p ∈ F, α_pu p w * (μ p * ‖z p - γ w‖) := Finset.sum_congr rfl fun p _ ↦ by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (hμ_pos p).le (hα_nonneg p w))]; ring
      _ ≤ ∑ p ∈ F, α_pu p w * ((5 / 4) * ρ₀) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          by_cases hwU : w ∈ U p
          · refine mul_le_mul_of_nonneg_left ?_ (hα_nonneg p w)
            dsimp only [μ]; split_ifs with hp
            · have hle := (hU_pos p hp w hwU).2.1
              rw [div_mul_eq_mul_div, div_le_iff₀ (hd_pos p)]; nlinarith
            · have hdiv_pos : 0 < η p / (2 * ε) := div_pos (hη_pos p) (by positivity)
              have hmul : (ρ₀ / (η p / (2 * ε))) * ‖z p - γ w‖ ≤
                  (ρ₀ / (η p / (2 * ε))) * (η p / (2 * ε)) :=
                mul_le_mul_of_nonneg_left (hU_neg p hp w hwU) (div_nonneg hρ₀_pos.le hdiv_pos.le)
              rw [div_mul_cancel₀ _ hdiv_pos.ne'] at hmul; linarith only [hmul, hρ₀_pos]
          · simp [hα_zero hwU]
      _ = (5 / 4) * ρ₀ := by rw [← Finset.sum_mul, hα_sum w, one_mul]
  let F_fd : C(B × unitInterval, X →L[ℝ] ℝ) :=
    ⟨fun q ↦ fderiv ℝ φ (γ q.1 + (q.2 : ℝ) • dir q.1),
      (hφ.continuous_fderiv one_ne_zero).comp ((γ.continuous.comp continuous_fst).add
        ((continuous_subtypeVal.comp continuous_snd).smul (hdir_cont.comp continuous_fst)))⟩
  obtain ⟨δ_uc, hδ_uc, huc⟩ := F_fd.uniform_continuity ((1 / 32) * ε) (by positivity)
  have hca_pos : 0 < c - α := by linarith
  set t : ℝ := min (1 / 2) (min ((c - α) / (2 * ε * ρ₀)) (δ_uc / 2))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (half_pos hδ_uc))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_gap : t ≤ (c - α) / (2 * ε * ρ₀) := (min_le_right _ _).trans (min_le_left _ _)
  have ht_uc : t < δ_uc :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_uc))
  let γ_tilde : C(B, X) :=
    ⟨fun w ↦ (1 - ∑ p ∈ F, t * μ p * α_pu p w) • γ w + ∑ p ∈ F, (t * μ p * α_pu p w) • z p, by
      fun_prop⟩
  have hγ_tilde_eq (w : B) : γ_tilde w = γ w + t • dir w := by
    change (1 - ∑ p ∈ F, t * μ p * α_pu p w) • γ w + ∑ p ∈ F, (t * μ p * α_pu p w) • z p = _
    dsimp only [dir]; rw [sub_smul, one_smul, Finset.sum_smul, Finset.smul_sum]
    simp_rw [smul_sub, smul_smul, mul_assoc]; rw [Finset.sum_sub_distrib]; abel
  have hγ_tilde_dist (w : B) : ‖γ_tilde w - γ w‖ ≤ (5 / 4) * ρ₀ * t := by
    rw [hγ_tilde_eq w, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hmul := mul_le_mul_of_nonneg_left (hdir_norm w) ht_pos.le
    linarith only [hmul, show t * ((5 / 4) * ρ₀) = (5 / 4) * ρ₀ * t by ring]
  have hfd_along (w : B) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ φ (γ w + τ • (γ_tilde w - γ w)) - fderiv ℝ φ (γ w)‖ ≤ (1 / 32) * ε := by
    have hsub : γ_tilde w - γ w = t • dir w := by rw [hγ_tilde_eq w, add_sub_cancel_left]
    rw [hsub, smul_smul]
    have htτ : τ * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hτ.1 ht_pos.le,
      (mul_le_of_le_one_left ht_pos.le hτ.2).trans (ht_half.trans (by norm_num))⟩
    have hdist : dist ((w, ⟨τ * t, htτ⟩) : B × unitInterval) (w, ⟨0, by simp⟩) < δ_uc := by
      rw [Prod.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg htτ.1, max_eq_right htτ.1]
      exact (mul_le_of_le_one_left ht_pos.le hτ.2).trans_lt ht_uc
    simpa only [F_fd, ContinuousMap.coe_mk, zero_smul, add_zero, dist_eq_norm] using (huc hdist).le
  refine ⟨γ_tilde, ρ₀, t, hρ₀_pos, ht_pos, ht_half, ht_gap, hfd_along, hγ_tilde_dist, fun w ↦ ?_⟩
  let θ : B → ℝ := fun p ↦ t * μ p * α_pu p w
  have hθ_nonneg (p : B) : 0 ≤ θ p :=
    mul_nonneg (mul_nonneg ht_pos.le (hμ_pos p).le) (hα_nonneg p w)
  have hθ_sum : ∑ p ∈ F, θ p ≤ t := by
    calc ∑ p ∈ F, t * μ p * α_pu p w ≤ ∑ p ∈ F, t * 1 * α_pu p w :=
          Finset.sum_le_sum fun p hpF ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hμ_le_one hpF) ht_pos.le) (hα_nonneg p w)
      _ = t := by simp_rw [mul_one, ← Finset.mul_sum, hα_sum w, mul_one]
  have hd_eq : ∑ p ∈ F, θ p • (z p - γ w) = t • dir w := by
    dsimp only [θ, dir]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul, mul_assoc]
  have hη_fd : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ φ (γ w + τ • ∑ p ∈ F, θ p • (z p - γ w)) - fderiv ℝ φ (γ w)‖ ≤ (1 / 32) * ε := by
    intro τ hτ
    have h2 : γ_tilde w - γ w = ∑ p ∈ F, θ p • (z p - γ w) := by
      rw [hd_eq, hγ_tilde_eq w, add_sub_cancel_left]
    rw [← h2]; exact hfd_along w τ hτ
  obtain ⟨hpsi_t, hact_t⟩ := convexComb_action_step_le F hφ hconv hproper
    (hγ_top w) (fun p _ ↦ hz_top p) (fun p _ ↦ hθ_nonneg p)
    (hθ_sum.trans (ht_half.trans (by norm_num))) hη_fd
  refine ⟨hpsi_t, ?_⟩
  have hsum_drop : ∑ i ∈ F, θ i * (φ (γ w) + fderiv ℝ φ (γ w) (z i - γ w) + (ψ (z i)).toReal) ≤
      (∑ i ∈ F, θ i) * Φ_val - (3 / 2) * ε * ρ₀ * t := by
    have h1 : ∑ i ∈ F, θ i * (φ (γ w) + fderiv ℝ φ (γ w) (z i - γ w) + (ψ (z i)).toReal) ≤
        ∑ i ∈ F, (θ i * Φ_val - (3 / 2) * ε * ρ₀ * t * α_pu i w) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hwU : w ∈ U p
      · have hdrop := hU_drop p w hwU
        by_cases hp : c - ε ≤ (szulkinAction φ ψ (γ p)).toReal
        · have hμp : (3 / 2) * ε * ρ₀ * t * α_pu p w ≤ θ p * (2 * ε * ‖z p - γ w‖) := by
            dsimp only [θ, μ]; rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
            have hcancel : t * (ρ₀ / d p) * α_pu p w * (2 * ε * ‖z p - γ w‖) =
                (2 * ε * ρ₀ * t * α_pu p w) * (‖z p - γ w‖ / d p) := by ring
            rw [hcancel]
            have hmul := mul_le_mul_of_nonneg_left
              ((le_div_iff₀ (hd_pos p)).2 (hU_pos p hp w hwU).1)
              (show 0 ≤ 2 * ε * ρ₀ * t * α_pu p w by have := hα_nonneg p w; positivity)
            linarith only [hmul]
          have hmul_drop := mul_le_mul_of_nonneg_left hdrop (hθ_nonneg p)
          have hmul_eta : 0 ≤ θ p * η p := mul_nonneg (hθ_nonneg p) (hη_pos p).le
          linarith only [hmul_drop, hμp, hmul_eta]
        · have hηp : (3 / 2) * ε * ρ₀ * t * α_pu p w ≤ θ p * η p := by
            dsimp only [θ, μ]; rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
            have hcancel : t * (ρ₀ / (η p / (2 * ε))) * α_pu p w * η p =
                2 * ε * ρ₀ * t * α_pu p w := by
              have hη_ne : η p ≠ 0 := (hη_pos p).ne'
              have h2ε_ne : 2 * ε ≠ 0 := by positivity
              field_simp [hη_ne, h2ε_ne]
            have hpos_term : 0 ≤ ε * ρ₀ * t * α_pu p w := by have := hα_nonneg p w; positivity
            linarith only [hcancel, hpos_term]
          have hmul_drop := mul_le_mul_of_nonneg_left hdrop (hθ_nonneg p)
          have hmul_norm : 0 ≤ θ p * (2 * ε * ‖z p - γ w‖) :=
            mul_nonneg (hθ_nonneg p) (by positivity)
          linarith only [hmul_drop, hηp, hmul_norm]
      · simp [θ, hα_zero hwU]
    refine h1.trans_eq ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hα_sum w, mul_one]
  have hnorm_d : ‖∑ i ∈ F, θ i • (z i - γ w)‖ ≤ (5 / 4) * ρ₀ * t := by
    rw [hd_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    linarith only [mul_le_mul_of_nonneg_left (hdir_norm w) ht_pos.le,
      show t * ((5 / 4) * ρ₀) = (5 / 4) * ρ₀ * t by ring]
  have hterm1 : (1 - ∑ i ∈ F, θ i) * (szulkinAction φ ψ (γ w)).toReal ≤
      (1 - ∑ i ∈ F, θ i) * Φ_val :=
    mul_le_mul_of_nonneg_left (hγ_le_Φ w) (by linarith only [hθ_sum, ht_half])
  have hterm2 : (1 / 32) * ε * ‖∑ i ∈ F, θ i • (z i - γ w)‖ ≤
      (1 / 32) * ε * ((5 / 4) * ρ₀ * t) :=
    mul_le_mul_of_nonneg_left hnorm_d (by positivity)
  have hγt_def : γ_tilde w = (1 - ∑ i ∈ F, θ i) • γ w + ∑ i ∈ F, θ i • z i := rfl
  rw [hγt_def]
  linarith only [hact_t, hsum_drop, hterm1, hterm2, (show 0 ≤ ε * ρ₀ * t by positivity),
    show (1 - ∑ i ∈ F, θ i) * Φ_val + ((∑ i ∈ F, θ i) * Φ_val - (3 / 2) * ε * ρ₀ * t) +
      (1 / 32) * ε * ((5 / 4) * ρ₀ * t) = Φ_val - (187 / 128) * (ε * ρ₀ * t) by ring,
    show (187 / 128) * ε * ρ₀ * t = (187 / 128) * (ε * ρ₀ * t) by ring]

private theorem exists_boundary_collar_perturbation
    {P : X →L[ℝ] X}
    [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))]
    {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ) {ψ : X → EReal}
    (hproper : IsProper ψ) (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2})
    {R α c ε Φ_val ρ₀ t : ℝ} (hR : 0 < R) (hε_pos : 0 < ε) (hρ₀_pos : 0 < ρ₀) (ht_pos : 0 < t)
    (ht_gap : t ≤ (c - α) / (2 * ε * ρ₀)) (hΦ_ge : c ≤ Φ_val)
    (hS : ∀ v : X, P v = v → ‖v‖ = R → szulkinAction φ ψ v ≤ (α : EReal))
    {γ γ_tilde : C({v : X | P v = v ∧ ‖v‖ ≤ R}, X)}
    (hγ_mem : γ ∈ szulkinSaddleFamily P R)
    (hfd_along : ∀ (w : {v : X | P v = v ∧ ‖v‖ ≤ R}) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ φ (γ w + τ • (γ_tilde w - γ w)) - fderiv ℝ φ (γ w)‖ ≤ (1 / 32) * ε)
    (hγ_tilde_dist : ∀ w : {v : X | P v = v ∧ ‖v‖ ≤ R}, ‖γ_tilde w - γ w‖ ≤ (5 / 4) * ρ₀ * t)
    (hγ_tilde_step : ∀ w : {v : X | P v = v ∧ ‖v‖ ≤ R},
      ψ (γ_tilde w) ≠ ⊤ ∧
        (szulkinAction φ ψ (γ_tilde w)).toReal ≤ Φ_val - (187 / 128) * ε * ρ₀ * t) :
    ∃ γ_t ∈ szulkinSaddleFamily P R,
      dist γ_t γ ≤ (11 / 8) * ρ₀ * t ∧
      ∀ v : {v : X | P v = v ∧ ‖v‖ ≤ R},
        ψ (γ_t v) ≠ ⊤ ∧ (szulkinAction φ ψ (γ_t v)).toReal ≤ Φ_val - (177 / 128) * ε * ρ₀ * t := by
  let B := {v : X | P v = v ∧ ‖v‖ ≤ R}
  obtain ⟨δ_γ, hδ_γ_pos, hγ_uc⟩ := γ.uniform_continuity ((1 / 8) * ρ₀ * t) (by positivity)
  set r_col : ℝ := min (1 / 4) (δ_γ / (4 * R))
  have hr_col_pos : 0 < r_col := lt_min (by norm_num) (by positivity)
  have hr_col_lt : r_col < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_col_lt_one : r_col < 1 := by linarith only [hr_col_lt]
  have hr_col_uc : 2 * r_col * R < δ_γ := by
    have h2 : r_col * (4 * R) ≤ δ_γ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have hpos : 0 < r_col * R := mul_pos hr_col_pos hR
    linarith only [h2, hpos, show r_col * (4 * R) = 4 * (r_col * R) by ring,
      show 2 * r_col * R = 2 * (r_col * R) by ring]
  have hbase_pos : 0 < (1 - r_col) * R := mul_pos (sub_pos.2 hr_col_lt_one) hR
  have hbase_le_R : (1 - r_col) * R ≤ R :=
    mul_le_of_le_one_left hR.le (by linarith only [hr_col_pos])
  let denom : B → ℝ := fun v ↦ max ((1 - r_col) * R) ‖(v : X)‖
  have hdenom_pos (v : B) : 0 < denom v := lt_max_of_lt_left hbase_pos
  have hdenom_le_R (v : B) : denom v ≤ R := max_le hbase_le_R v.property.2
  let scale : B → ℝ := fun v ↦ R / denom v
  have hscale_cont : Continuous scale :=
    continuous_const.div (continuous_const.max continuous_subtypeVal.norm)
      fun v ↦ (hdenom_pos v).ne'
  have hscale_mem (v : B) : scale v • (v : X) ∈ B := by
    refine ⟨by rw [map_smul, v.property.1], ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR (hdenom_pos v)),
      div_mul_eq_mul_div, div_le_iff₀ (hdenom_pos v)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le
  let projB : B → B := fun v ↦ ⟨scale v • (v : X), hscale_mem v⟩
  have hprojB_cont : Continuous projB :=
    Continuous.subtype_mk (hscale_cont.smul continuous_subtypeVal) _
  let sCol : B → ℝ := fun v ↦ max 0 ((‖(v : X)‖ - (1 - r_col) * R) / (r_col * R))
  have hsCol_cont : Continuous sCol :=
    continuous_const.max
      ((continuous_subtypeVal.norm.sub continuous_const).div_const (r_col * R))
  have hsCol_nonneg (v : B) : 0 ≤ sCol v := le_max_left 0 _
  have hsCol_le_one (v : B) : sCol v ≤ 1 := max_le zero_le_one <|
    (div_le_one (mul_pos hr_col_pos hR)).2 <| by
      have hv := v.property.2
      linarith only [hv, hr_col_pos, hR, show R - (1 - r_col) * R = r_col * R by ring]
  let γ_t : C(B, X) :=
    ⟨fun v ↦ (1 - sCol v) • γ_tilde (projB v) + sCol v • (projB v : X),
      ((continuous_const.sub hsCol_cont).smul (γ_tilde.continuous.comp hprojB_cont)).add
        (hsCol_cont.smul (continuous_subtypeVal.comp hprojB_cont))⟩
  have hγ_t_family : γ_t ∈ szulkinSaddleFamily P R := by
    intro v hv
    have hden : denom v = R := by dsimp only [denom]; rw [hv]; exact max_eq_right hbase_le_R
    have hsc : scale v = 1 := by dsimp only [scale]; rw [hden, div_self hR.ne']
    have hpr : projB v = v := Subtype.ext (by simp [projB, hsc])
    have hs1 : sCol v = 1 := by
      dsimp only [sCol]; rw [hv, show (R - (1 - r_col) * R) / (r_col * R) = 1 by
        rw [div_eq_iff (mul_pos hr_col_pos hR).ne']; ring]; norm_num
    change (1 - sCol v) • γ_tilde (projB v) + sCol v • (projB v : X) = (v : X)
    rw [hs1, hpr, sub_self, zero_smul, zero_add, one_smul]
  have hsCol_zero (v : B) (hv : ‖(v : X)‖ ≤ (1 - r_col) * R) : γ_t v = γ_tilde (projB v) := by
    have hs0 : sCol v = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (mul_pos hr_col_pos hR).le)
    change (1 - sCol v) • γ_tilde (projB v) + sCol v • (projB v : X) = _
    rw [hs0, sub_zero, one_smul, zero_smul, add_zero]
  have hproj_sphere (v : B) (hv : ¬ ‖(v : X)‖ ≤ (1 - r_col) * R) :
      ‖(projB v : X)‖ = R ∧ γ (projB v) = (projB v : X) := by
    have hsc : scale v = R / ‖(v : X)‖ := by
      dsimp only [scale, denom]; rw [max_eq_right (not_le.1 hv).le]
    have hnorm_p : ‖(projB v : X)‖ = R := by
      have hv_pos : 0 < ‖(v : X)‖ := lt_trans (mul_pos (sub_pos.2 hr_col_lt_one) hR) (not_le.1 hv)
      change ‖scale v • (v : X)‖ = R
      rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hv_pos),
        div_mul_cancel₀ _ hv_pos.ne']
    exact ⟨hnorm_p, hγ_mem (projB v) hnorm_p⟩
  have hγ_t_dist : dist γ_t γ ≤ (11 / 8) * ρ₀ * t := by
    refine (ContinuousMap.dist_le (by positivity)).2 fun v ↦ ?_
    rw [dist_eq_norm]
    have hproj_dist : dist (projB v) v < δ_γ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have hscale_ge : 1 ≤ scale v := (one_le_div (hdenom_pos v)).2 (hdenom_le_R v)
      have hnorm_diff : ‖(projB v : X) - (v : X)‖ = (scale v - 1) * ‖(v : X)‖ := by
        change ‖scale v • (v : X) - (v : X)‖ = _
        have hsub : scale v • (v : X) - (v : X) = (scale v - 1) • (v : X) := by
          rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hscale_ge)]
      have hsc_sub : scale v - 1 ≤ 2 * r_col := by
        have h1 : scale v - 1 = (R - denom v) / denom v := by
          dsimp only [scale]; rw [div_sub_one (hdenom_pos v).ne']
        have h2 : (R - denom v) / denom v ≤ r_col / (1 - r_col) := by
          rw [← mul_div_mul_right r_col (1 - r_col) hR.ne']
          refine div_le_div₀ (by positivity) ?_ hbase_pos (le_max_left _ _)
          have hge : (1 - r_col) * R ≤ denom v := le_max_left _ _
          linarith only [hge, show R - (1 - r_col) * R = r_col * R by ring]
        have h3 : r_col / (1 - r_col) ≤ 2 * r_col := by
          rw [div_le_iff₀ (sub_pos.2 hr_col_lt_one)]
          have hsq : r_col * (2 * r_col) ≤ r_col * 1 :=
            mul_le_mul_of_nonneg_left (by linarith only [hr_col_lt]) hr_col_pos.le
          linarith only [hsq,
            show 2 * r_col * (1 - r_col) = 2 * r_col - r_col * (2 * r_col) by ring]
        linarith only [h1, h2, h3]
      have h3 : (scale v - 1) * ‖(v : X)‖ ≤ 2 * r_col * R :=
        (mul_le_mul_of_nonneg_right hsc_sub (norm_nonneg (v : X))).trans
          (mul_le_mul_of_nonneg_left v.property.2 (by positivity))
      linarith only [hnorm_diff, h3, hr_col_uc]
    have hγ_proj_v : ‖γ (projB v) - γ v‖ ≤ (1 / 8) * ρ₀ * t := by
      rw [← dist_eq_norm]; exact (hγ_uc hproj_dist).le
    by_cases hv : ‖(v : X)‖ ≤ (1 - r_col) * R
    · rw [hsCol_zero v hv]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (γ (projB v)) _).trans
        (by linarith only [hγ_tilde_dist (projB v), hγ_proj_v,
          show (5 / 4) * ρ₀ * t + (1 / 8) * ρ₀ * t = (11 / 8) * ρ₀ * t by ring])
    · obtain ⟨_, hγp⟩ := hproj_sphere v hv
      have hdiff : γ_t v - (projB v : X) = (1 - sCol v) • (γ_tilde (projB v) - (projB v : X)) := by
        change (1 - sCol v) • γ_tilde (projB v) + sCol v • (projB v : X) - (projB v : X) = _
        module
      have h1 : ‖γ_t v - γ (projB v)‖ ≤ (5 / 4) * ρ₀ * t := by
        rw [hγp, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hsCol_le_one v))]
        have hle1 : (1 - sCol v) * ‖γ_tilde (projB v) - γ (projB v)‖ ≤
            1 * ((5 / 4) * ρ₀ * t) :=
          mul_le_mul (by linarith [hsCol_nonneg v]) (hγ_tilde_dist _) (norm_nonneg _) zero_le_one
        rwa [hγp, one_mul] at hle1
      exact (norm_sub_le_norm_sub_add_norm_sub _ (γ (projB v)) _).trans
        (by linarith only [h1, hγ_proj_v,
          show (5 / 4) * ρ₀ * t + (1 / 8) * ρ₀ * t = (11 / 8) * ρ₀ * t by ring])
  refine ⟨γ_t, hγ_t_family, hγ_t_dist, fun v ↦ ?_⟩
  by_cases hv : ‖(v : X)‖ ≤ (1 - r_col) * R
  · rw [hsCol_zero v hv]
    refine ⟨(hγ_tilde_step (projB v)).1, ?_⟩
    have hstep := (hγ_tilde_step (projB v)).2
    have hpos_step : 0 ≤ ε * ρ₀ * t := by positivity
    linarith only [hstep, hpos_step,
      show (187 / 128) * ε * ρ₀ * t = (187 / 128) * (ε * ρ₀ * t) by ring,
      show (177 / 128) * ε * ρ₀ * t = (177 / 128) * (ε * ρ₀ * t) by ring]
  · obtain ⟨hnorm_p, hγp⟩ := hproj_sphere v hv
    have hp_act := hS (projB v : X) (projB v).property.1 hnorm_p
    have hp_top : ψ (projB v : X) ≠ ⊤ :=
      (szulkinAction_ne_top_iff (hproper.ne_bot _)).1 (hp_act.trans_lt (EReal.coe_lt_top _)).ne
    have hp_real : (szulkinAction φ ψ (projB v : X)).toReal ≤ α := by
      rw [← EReal.coe_le_coe_iff,
        EReal.coe_toReal (hp_act.trans_lt (EReal.coe_lt_top _)).ne
          (szulkinAction_ne_bot (hproper.ne_bot _))]
      exact hp_act
    let u := (projB v : X); let y := γ_tilde (projB v)
    have hyu_norm : ‖y - u‖ ≤ (5 / 4) * ρ₀ * t := by
      dsimp only [y, u]; rw [← hγp]; exact hγ_tilde_dist (projB v)
    have hcomb : γ_t v = (1 - sCol v) • y + sCol v • u := rfl
    have hpsi_comb : ψ (γ_t v) ≤
        (((1 - sCol v) * (ψ y).toReal + sCol v * (ψ u).toReal : ℝ) : EReal) :=
      hcomb ▸ le_coe_of_convex_epigraph hconv (hγ_tilde_step (projB v)).1 hp_top
        (sub_nonneg.2 (hsCol_le_one v)) (hsCol_nonneg v) (by ring)
    have hpsi_t : ψ (γ_t v) ≠ ⊤ := (hpsi_comb.trans_lt (EReal.coe_lt_top _)).ne
    have hpsi_real : (ψ (γ_t v)).toReal ≤ (1 - sCol v) * (ψ y).toReal + sCol v * (ψ u).toReal := by
      rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hpsi_t (hproper.ne_bot _)]
    have hphi_diff : φ (γ_t v) - ((1 - sCol v) * φ y + sCol v * φ u) ≤
        (1 - sCol v) * (((1 / 16) * ε) * ‖y - u‖) := by
      have h0 := mvt_convexComb_bound hφ (hsCol_nonneg v) (hsCol_le_one v) fun τ hτ ↦ by
        simpa only [u, y, hγp] using hfd_along (projB v) τ hτ
      rw [hcomb]; linarith only [h0, show (1 - sCol v) * (2 * ((1 / 32) * ε) * ‖y - u‖) =
        (1 - sCol v) * (((1 / 16) * ε) * ‖y - u‖) by ring]
    refine ⟨hpsi_t, ?_⟩
    rw [toReal_szulkinAction hpsi_t (hproper.ne_bot _)]
    have hy_act : φ y + (ψ y).toReal ≤ Φ_val - (187 / 128) * ε * ρ₀ * t := by
      have h := (hγ_tilde_step (projB v)).2
      rwa [toReal_szulkinAction (hγ_tilde_step (projB v)).1 (hproper.ne_bot _)] at h
    rw [toReal_szulkinAction hp_top (hproper.ne_bot _)] at hp_real
    have ht_drop : (177 / 128) * ε * ρ₀ * t ≤ c - α := by
      linarith only [(le_div_iff₀ (by positivity)).1 ht_gap, (show 0 ≤ ε * ρ₀ * t by positivity),
        show t * (2 * ε * ρ₀) = 2 * (ε * ρ₀ * t) by ring,
        show (177 / 128) * ε * ρ₀ * t = (177 / 128) * (ε * ρ₀ * t) by ring]
    have hterm1 : (1 - sCol v) * ((φ y + (ψ y).toReal) + ((1 / 16) * ε) * ‖y - u‖) ≤
        (1 - sCol v) * (Φ_val - (177 / 128) * ε * ρ₀ * t) :=
      mul_le_mul_of_nonneg_left (by
        linarith only [hy_act,
          mul_le_mul_of_nonneg_left hyu_norm (by positivity : 0 ≤ (1 / 16) * ε),
          (show 0 ≤ ε * ρ₀ * t by positivity),
          show ((1 / 16) * ε) * ((5 / 4) * ρ₀ * t) = (10 / 128) * (ε * ρ₀ * t) by ring,
          show (187 / 128) * ε * ρ₀ * t = (187 / 128) * (ε * ρ₀ * t) by ring,
          show (177 / 128) * ε * ρ₀ * t = (177 / 128) * (ε * ρ₀ * t) by ring])
        (by linarith only [hsCol_le_one v])
    have hterm2 : sCol v * (φ u + (ψ u).toReal) ≤ sCol v * (Φ_val - (177 / 128) * ε * ρ₀ * t) :=
      mul_le_mul_of_nonneg_left (by linarith only [hp_real, ht_drop, hΦ_ge]) (hsCol_nonneg v)
    linarith only [hpsi_real, hphi_diff, hterm1, hterm2,
      show (1 - sCol v) * (Φ_val - (177 / 128) * ε * ρ₀ * t) +
        sCol v * (Φ_val - (177 / 128) * ε * ρ₀ * t) = Φ_val - (177 / 128) * ε * ρ₀ * t by ring]

private theorem exists_saddle_approx_critical [CompleteSpace X]
    {P : X →L[ℝ] X} (hP : P.comp P = P)
    [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))]
    {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ) {ψ : X → EReal}
    (hproper : IsProper ψ) (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) {R α β M₀ : ℝ} (hR : 0 < R)
    (hS : ∀ v : X, P v = v → ‖v‖ = R → szulkinAction φ ψ v ≤ (α : EReal))
    (hB : ∀ v : X, P v = v → ‖v‖ ≤ R → szulkinAction φ ψ v ≤ (M₀ : EReal))
    (hW : ∀ w : X, P w = 0 → (β : EReal) ≤ szulkinAction φ ψ w)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < min (1 / 2) (((szulkinSaddleLevel φ ψ P R).toReal - α) / 4)) :
    let c := (szulkinSaddleLevel φ ψ P R).toReal
    ∃ u : X, ψ u ≠ ⊤ ∧ |(szulkinAction φ ψ u).toReal - c| ≤ ε ∧
      szulkinSlope φ ψ u ≤ ENNReal.ofReal (2 * ε) := by
  classical
  intro c
  obtain ⟨hc_coe, hβc, hcM₀⟩ := szulkinSaddleLevel_eq_coe_toReal hP hR hB hW
  change szulkinSaddleLevel φ ψ P R = (c : EReal) at hc_coe
  change β ≤ c at hβc
  change ε < min (1 / 2) ((c - α) / 4) at hε_lt
  have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_gap : ε < (c - α) / 4 := lt_of_lt_of_le hε_lt (min_le_right _ _)
  let B := {v : X | P v = v ∧ ‖v‖ ≤ R}
  have hB_nonempty : Nonempty B := ⟨⟨0, map_zero P, by simpa using hR.le⟩⟩
  let Γ₀ : Set C(B, X) :=
    {γ ∈ szulkinSaddleFamily P R | ∀ v : B, szulkinAction φ ψ (γ v) ≤ ((c + 1 : ℝ) : EReal)}
  have hlsc_act : LowerSemicontinuous (szulkinAction φ ψ) :=
    lowerSemicontinuous_szulkinAction hφ.continuous hproper hlsc
  have hΓ₀_closed : IsClosed Γ₀ := by
    have heq : Γ₀ = szulkinSaddleFamily P R ∩
        ⋂ v : B, (fun f : C(B, X) ↦ szulkinAction φ ψ (f v)) ⁻¹' Iic ((c + 1 : ℝ) : EReal) := by
      ext γ; simp [Γ₀]
    rw [heq]
    exact (isClosed_szulkinSaddleFamily P R).inter (isClosed_iInter fun v ↦
      (hlsc_act.isClosed_preimage ((c + 1 : ℝ) : EReal)).preimage (continuous_eval_const v))
  have hγ_fin {γ : C(B, X)} (hγ : γ ∈ Γ₀) (v : B) :
      ψ (γ v) ≠ ⊤ ∧ szulkinAction φ ψ (γ v) = (((szulkinAction φ ψ (γ v)).toReal : ℝ) : EReal) ∧
        (szulkinAction φ ψ (γ v)).toReal ≤ c + 1 := by
    have hle := hγ.2 v
    have hne_top : szulkinAction φ ψ (γ v) ≠ ⊤ := (hle.trans_lt (EReal.coe_lt_top _)).ne
    have hcoe : szulkinAction φ ψ (γ v) = (((szulkinAction φ ψ (γ v)).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hne_top (szulkinAction_ne_bot (hproper.ne_bot (γ v)))).symm
    refine ⟨(szulkinAction_ne_top_iff (hproper.ne_bot (γ v))).1 hne_top, hcoe, ?_⟩
    rw [hcoe, EReal.coe_le_coe_iff] at hle; exact hle
  let Φ : C(B, X) → ℝ := fun γ ↦ ⨆ v : B, (szulkinAction φ ψ (γ v)).toReal
  have hΦ_bddAbove {γ : C(B, X)} (hγ : γ ∈ Γ₀) :
      BddAbove (range fun v : B ↦ (szulkinAction φ ψ (γ v)).toReal) :=
    ⟨c + 1, forall_mem_range.2 fun v ↦ (hγ_fin hγ v).2.2⟩
  have hΦ_ge_c {γ : C(B, X)} (hγ : γ ∈ Γ₀) : c ≤ Φ γ :=
    EReal.coe_le_coe_iff.1 ((hc_coe ▸ szulkinSaddleLevel_le_iSup hγ.1).trans <| iSup_le fun v ↦ by
      rw [(hγ_fin hγ v).2.1, EReal.coe_le_coe_iff]; exact le_ciSup (hΦ_bddAbove hγ) v)
  have hΦ_lsc : LowerSemicontinuousOn Φ Γ₀ := fun γ hγ a ha ↦ by
    obtain ⟨v₀, hv₀⟩ := (lt_ciSup_iff (hΦ_bddAbove hγ)).1 ha
    have hlt_e : (a : EReal) < szulkinAction φ ψ (γ v₀) := by
      rw [(hγ_fin hγ v₀).2.1, EReal.coe_lt_coe_iff]; exact hv₀
    filter_upwards [nhdsWithin_le_nhds ((hlsc_act.comp (continuous_eval_const v₀)) γ a hlt_e),
      eventually_mem_nhdsWithin] with γ' hγ' hγ'_mem
    change (a : EReal) < szulkinAction φ ψ (γ' v₀) at hγ'
    rw [(hγ_fin hγ'_mem v₀).2.1, EReal.coe_lt_coe_iff] at hγ'
    exact hγ'.trans_le (le_ciSup (hΦ_bddAbove hγ'_mem) v₀)
  obtain ⟨γ₀, hγ₀_mem, hγ₀_sup⟩ : ∃ γ₀ ∈ szulkinSaddleFamily P R,
      (⨆ v : B, szulkinAction φ ψ (γ₀ v)) < ((c + ε ^ 2 : ℝ) : EReal) := by
    have hlt : szulkinSaddleLevel φ ψ P R < ((c + ε ^ 2 : ℝ) : EReal) := by
      rw [hc_coe, EReal.coe_lt_coe_iff]; nlinarith [sq_pos_of_pos hε_pos]
    rw [szulkinSaddleLevel_def, iInf_lt_iff] at hlt
    obtain ⟨γ₀, hlt⟩ := hlt; rw [iInf_lt_iff] at hlt; exact ⟨γ₀, hlt.1, hlt.2⟩
  have hγ₀_mem₀ : γ₀ ∈ Γ₀ := ⟨hγ₀_mem, fun v ↦
    (le_iSup (fun u : B ↦ szulkinAction φ ψ (γ₀ u)) v).trans
      (hγ₀_sup.le.trans (EReal.coe_le_coe_iff.2 (by nlinarith)))⟩
  have hΦγ₀_le : Φ γ₀ ≤ c + ε ^ 2 := ciSup_le fun v ↦ by
    have hv := (le_iSup (fun u : B ↦ szulkinAction φ ψ (γ₀ u)) v).trans hγ₀_sup.le
    rwa [(hγ_fin hγ₀_mem₀ v).2.1, EReal.coe_le_coe_iff] at hv
  have hΦγ₀_min : Φ γ₀ ≤ sInf (Φ '' Γ₀) + ε ^ 2 := by
    linarith [le_csInf ⟨Φ γ₀, mem_image_of_mem Φ hγ₀_mem₀⟩
      (forall_mem_image.2 fun γ hγ ↦ hΦ_ge_c hγ)]
  obtain ⟨γ, hγ_mem₀, hγ_ek_le, -, hγ_ek_strict⟩ := ekeland_on_isClosed hΓ₀_closed hΦ_lsc
    ⟨c, forall_mem_image.2 fun γ hγ ↦ hΦ_ge_c hγ⟩ (sq_pos_of_pos hε_pos) hε_pos hγ₀_mem₀ hΦγ₀_min
  have hdiv_sq : ε ^ 2 / ε = ε := by rw [sq, mul_div_cancel_right₀ ε hε_pos.ne']
  have hΦγ_ge : c ≤ Φ γ := hΦ_ge_c hγ_mem₀
  have hΦγ_lt : Φ γ < c + ε := by
    nlinarith [mul_nonneg (show 0 ≤ ε ^ 2 / ε by positivity) (dist_nonneg (x := γ) (y := γ₀))]
  have hγ_ek : ∀ γ' ∈ Γ₀, Φ γ ≤ Φ γ' + ε * dist γ' γ := fun γ' hγ' ↦ by
    rcases eq_or_ne γ' γ with rfl | hne; · simp
    have hst := hγ_ek_strict γ' hγ' hne; rw [hdiv_sq] at hst; exact hst.le
  by_contra hcontra; push Not at hcontra
  have hslope_gt : ∀ v : B, c - ε ≤ (szulkinAction φ ψ (γ v)).toReal →
      ENNReal.ofReal (2 * ε) < szulkinSlope φ ψ (γ v) := fun v hv_lo ↦
    hcontra (γ v) (hγ_fin hγ_mem₀ v).1 (abs_le.2 ⟨by linarith,
      by linarith [(le_ciSup (hΦ_bddAbove hγ_mem₀) v).trans hΦγ_lt.le]⟩)
  obtain ⟨γ_tilde, ρ₀, t, hρ₀_pos, ht_pos, _, ht_gap, hfd_along, hγ_tilde_dist, hγ_tilde_step⟩ :=
    exists_interior_action_drop hφ hproper hconv hR hε_pos hε_gap hS hγ_mem₀.1
      (fun v ↦ (hγ_fin hγ_mem₀ v).1) (fun v ↦ le_ciSup (hΦ_bddAbove hγ_mem₀) v) hΦγ_ge hslope_gt
  obtain ⟨γ_t, hγ_t_family, hγ_t_dist, hγ_t_slice⟩ :=
    exists_boundary_collar_perturbation hφ hproper hconv hR hε_pos hρ₀_pos ht_pos ht_gap hΦγ_ge hS
      hγ_mem₀.1 hfd_along hγ_tilde_dist hγ_tilde_step
  have hγ_t_mem₀ : γ_t ∈ Γ₀ := ⟨hγ_t_family, fun v ↦ by
    have htop : szulkinAction φ ψ (γ_t v) ≠ ⊤ :=
      (szulkinAction_ne_top_iff (hproper.ne_bot _)).2 (hγ_t_slice v).1
    rw [← EReal.coe_toReal htop (szulkinAction_ne_bot (hproper.ne_bot _)), EReal.coe_le_coe_iff]
    linarith only [(hγ_t_slice v).2, hΦγ_lt, hε_half, (show 0 ≤ ε * ρ₀ * t by positivity)]⟩
  linarith only [hγ_ek γ_t hγ_t_mem₀, (ciSup_le fun v ↦ (hγ_t_slice v).2),
    mul_le_mul_of_nonneg_left hγ_t_dist hε_pos.le, (show 0 < ε * ρ₀ * t by positivity),
    show ε * ((11 / 8) * ρ₀ * t) = (176 / 128) * (ε * ρ₀ * t) by ring,
    show (177 / 128) * ε * ρ₀ * t = (177 / 128) * (ε * ρ₀ * t) by ring]

/-- **Existence of a Szulkin Palais--Smale sequence at the saddle level**: under the hypotheses
of Szulkin's Saddle Point Theorem (`R > 0`, `α < β`, boundary bound `≤ α`, ball bound `≤ M₀`,
and kernel bound `≥ β`), there exists `u : ℕ → X` satisfying `IsSzulkinPalaisSmaleSeqAt` at
`(szulkinSaddleLevel φ ψ P R).toReal`. -/
theorem exists_isSzulkinPalaisSmaleSeqAt_szulkinSaddleLevel [CompleteSpace X]
    {P : X →L[ℝ] X} (hP : P.comp P = P)
    [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))]
    {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ) {ψ : X → EReal}
    (hproper : IsProper ψ) (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) {R α β M₀ : ℝ} (hR : 0 < R) (hαβ : α < β)
    (hS : ∀ v : X, P v = v → ‖v‖ = R → szulkinAction φ ψ v ≤ (α : EReal))
    (hB : ∀ v : X, P v = v → ‖v‖ ≤ R → szulkinAction φ ψ v ≤ (M₀ : EReal))
    (hW : ∀ w : X, P w = 0 → (β : EReal) ≤ szulkinAction φ ψ w) :
    ∃ u : ℕ → X,
      IsSzulkinPalaisSmaleSeqAt φ ψ (szulkinSaddleLevel φ ψ P R).toReal u := by
  obtain ⟨_, hβc, _⟩ := szulkinSaddleLevel_eq_coe_toReal hP hR hB hW
  set c := (szulkinSaddleLevel φ ψ P R).toReal
  set δ₀ : ℝ := min (1 / 4) ((c - α) / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  let ε : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := div_pos hδ₀_pos (by positivity)
  have hε_lt (n : ℕ) : ε n < min (1 / 2) ((c - α) / 4) :=
    (div_le_self hδ₀_pos.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans_lt
      (lt_min ((min_le_left _ _).trans_lt (by norm_num))
        ((min_le_right _ _).trans_lt (by linarith)))
  choose u hu_top hu_act hu_slope using fun n : ℕ ↦
    exists_saddle_approx_critical hP hφ hproper hconv hlsc hR hS hB hW (hε_pos n) (hε_lt n)
  refine ⟨u,
    (isSzulkinPalaisSmaleSeqAt_iff_tendsto_szulkinSlope_zero hconv hproper.ne_bot c u).2 ?_⟩
  have hε_tend : Tendsto ε atTop (nhds 0) := by
    simpa [ε, div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨hu_top, fun n ↦ ((hu_slope n).trans_lt ENNReal.ofReal_lt_top).ne, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hu_act n) hε_tend
  · have hof : Tendsto (fun n ↦ ENNReal.ofReal (2 * ε n)) atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hε_tend)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hof
      (fun _ ↦ zero_le) hu_slope

/-- **Szulkin's Saddle Point Theorem**: let `X` be a real Banach space, `P : X →L[ℝ] X` a
continuous linear projection with finite-dimensional range, `φ : X → ℝ` a `C¹` functional, and
`ψ : X → EReal` proper, lower semicontinuous, with convex epigraph. If there exist `R > 0` and
`α < β ≤ M₀` such that `ℱ ≤ α` on `{v | P v = v ∧ ‖v‖ = R}`, `ℱ ≤ M₀` on
`{v | P v = v ∧ ‖v‖ ≤ R}`, and `ℱ ≥ β` on `ker P`, and `(φ, ψ)` satisfies `IsSzulkinPalaisSmaleAt`
at `c = (szulkinSaddleLevel φ ψ P R).toReal`, then `(φ, ψ)` admits a Szulkin critical point
`u_star : X` at level `c` with `β ≤ c`. -/
theorem szulkin_saddle_point [CompleteSpace X]
    {P : X →L[ℝ] X} (hP : P.comp P = P)
    [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))]
    {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ) {ψ : X → EReal}
    (hproper : IsProper ψ) (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) {R α β M₀ : ℝ} (hR : 0 < R) (hαβ : α < β)
    (hS : ∀ v : X, P v = v → ‖v‖ = R → szulkinAction φ ψ v ≤ (α : EReal))
    (hB : ∀ v : X, P v = v → ‖v‖ ≤ R → szulkinAction φ ψ v ≤ (M₀ : EReal))
    (hW : ∀ w : X, P w = 0 → (β : EReal) ≤ szulkinAction φ ψ w)
    (hps : IsSzulkinPalaisSmaleAt φ ψ (szulkinSaddleLevel φ ψ P R).toReal) :
    ∃ u_star : X,
      IsSzulkinCriticalPointAt φ ψ (szulkinSaddleLevel φ ψ P R).toReal u_star ∧
        β ≤ (szulkinSaddleLevel φ ψ P R).toReal := by
  obtain ⟨_, hβc, _⟩ := szulkinSaddleLevel_eq_coe_toReal hP hR hB hW
  obtain ⟨u, hu_ps⟩ :=
    exists_isSzulkinPalaisSmaleSeqAt_szulkinSaddleLevel hP hφ hproper hconv hlsc hR hαβ hS hB hW
  obtain ⟨u_star, k, hk, htend⟩ := isSzulkinPalaisSmaleAt_iff.1 hps u hu_ps
  exact ⟨u_star,
    isSzulkinCriticalPointAt_of_isSzulkinPalaisSmaleSeqAt_tendsto hφ hproper hlsc hu_ps hk htend,
    hβc⟩

end SaddlePointTheorem

/-! ### Domain-authentic non-vacuity and sharpness witnesses -/

section SaddleWitnesses
private lemma isProper_zero {Y : Type*} [Nonempty Y] : IsProper (0 : Y → EReal) :=
  isProper_iff.2 ⟨fun _ ↦ by simp, ⟨Classical.arbitrary Y, by simp⟩⟩

private lemma convex_epigraph_zero {Y : Type*} [AddCommMonoid Y] [Module ℝ Y] :
    Convex ℝ {p : Y × ℝ | (0 : Y → EReal) p.1 ≤ p.2} := by
  have heq : {p : Y × ℝ | (0 : Y → EReal) p.1 ≤ p.2} = univ ×ˢ Ici (0 : ℝ) := by
    ext ⟨_, r⟩; simp
  rw [heq]; exact convex_univ.prod (convex_Ici 0)

private lemma euclid2_proj_props :
    let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    P.comp P = P ∧
      (∀ v, P v = v → v 1 = 0 ∧ ‖v‖ ^ 2 = v 0 ^ 2) ∧
      (∀ w, P w = 0 → w 0 = 0) := by
  intro P
  have happ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : (P x) i = if i = 0 then x 0 else 0 := by
    fin_cases i <;> simp [P, EuclideanSpace.single]
  refine ⟨by ext x i; fin_cases i <;> simp [happ], fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · have hv1 : v 1 = 0 := by simpa [happ] using (congrFun (congrArg WithLp.ofLp hv) 1).symm
    refine ⟨hv1, ?_⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [hv1, Real.norm_eq_abs, sq_abs]
  · simpa [happ] using congrFun (congrArg WithLp.ofLp hw) 0

/-- **Non-vacuity witness for Szulkin's Saddle Point Theorem**: on `EuclideanSpace ℝ (Fin 2)` with
`φ(x) = x₁² - x₀²`, `ψ = indicatorEReal (closedBall 0 3)`, projection `P` onto the first
coordinate, and `R = 2`, all geometric and `(PS)_c` hypotheses hold jointly and `(φ, ψ)` admits
a Szulkin critical point at level `c ≥ 0`. -/
theorem exists_szulkin_saddle_point_witness :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1 ^ 2 - x 0 ^ 2
    let ψ : EuclideanSpace ℝ (Fin 2) → EReal :=
      MonotoneOperator.indicatorEReal (Metric.closedBall 0 3)
    let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    ∃ u_star : EuclideanSpace ℝ (Fin 2),
      IsSzulkinCriticalPointAt φ ψ (szulkinSaddleLevel φ ψ P 2).toReal u_star ∧
        0 ≤ (szulkinSaddleLevel φ ψ P 2).toReal := by
  intro φ ψ P
  obtain ⟨hP, hPv, hPw⟩ := euclid2_proj_props
  have hφ : ContDiff ℝ 1 φ :=
    ((EuclideanSpace.proj (1 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.pow 2).sub
      ((EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.pow 2)
  have hproper : IsProper ψ := isProper_iff.2 ⟨fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 <;> simp [ψ, hx],
    ⟨0, by simp [ψ]⟩⟩
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | ψ p.1 ≤ p.2} := by
    have heq : {p : EuclideanSpace ℝ (Fin 2) × ℝ | ψ p.1 ≤ p.2} =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 ×ˢ Ici (0 : ℝ) := by
      ext ⟨x, r⟩
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 <;> simp [ψ, hx]
    rw [heq]; exact (convex_closedBall 0 3).prod (convex_Ici 0)
  have hlsc : LowerSemicontinuous ψ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a; induction a with
    | bot =>
      have hbot : ψ ⁻¹' Iic ⊥ = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ hproper.ne_bot x (le_bot_iff.1 hx)
      rw [hbot]; exact isClosed_empty
    | top => simp
    | coe r =>
      by_cases hr : 0 ≤ r
      · rw [show ψ ⁻¹' Iic (r : EReal) = Metric.closedBall 0 3 by
          ext x; by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 <;>
            simp [ψ, hx, hr]]
        exact Metric.isClosed_closedBall
      · rw [show ψ ⁻¹' Iic (r : EReal) = ∅ by
          ext x; by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 <;>
            simp [ψ, hx, hr]]
        exact isClosed_empty
  refine szulkin_saddle_point hP hφ hproper hconv hlsc (R := 2) (α := -4) (β := 0) (M₀ := 9)
    (by norm_num) (by norm_num) (fun v hv hnorm ↦ ?_) (fun v hv hnorm ↦ ?_) (fun w hw ↦ ?_) ?_
  · obtain ⟨hv1, hv0⟩ := hPv v hv
    have hmem : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]; norm_num
    dsimp only [φ, ψ]; rw [szulkinAction_apply, MonotoneOperator.indicatorEReal_of_mem hmem,
      add_zero, EReal.coe_le_coe_iff, hv1]; nlinarith [hv0]
  · obtain ⟨hv1, _⟩ := hPv v hv
    have hmem : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    dsimp only [φ, ψ]; rw [szulkinAction_apply, MonotoneOperator.indicatorEReal_of_mem hmem,
      add_zero, EReal.coe_le_coe_iff, hv1]; nlinarith [sq_nonneg (v 0)]
  · by_cases hmem : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3
    · dsimp only [φ, ψ]; rw [szulkinAction_apply, MonotoneOperator.indicatorEReal_of_mem hmem,
        add_zero, EReal.coe_le_coe_iff, hPw w hw]; nlinarith [sq_nonneg (w 1)]
    · dsimp only [ψ]; rw [szulkinAction_apply, MonotoneOperator.indicatorEReal_of_notMem hmem,
        EReal.coe_add_top]; exact le_top
  · intro u hu_ps
    obtain ⟨hdom, _, _, _, _, _, _⟩ := isSzulkinPalaisSmaleSeqAt_iff.1 hu_ps
    obtain ⟨u_star, _, k, hk, htend⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).tendsto_subseq fun n ↦ by
        by_contra hnot; exact (hdom n).2 (MonotoneOperator.indicatorEReal_of_notMem hnot)
    exact ⟨u_star, k, hk, htend⟩

/-- **Sharpness witness for the Palais--Smale condition**: on `EuclideanSpace ℝ (Fin 2)` with
`φ(x) = exp(x₁) - x₀²`, `ψ = 0`, projection `P` onto the first coordinate, and `R = 2`, all
geometric saddle bounds (`α = -3 < 0 = β ≤ 1 = M₀`) hold, yet `φ` has no critical points and
`IsSzulkinPalaisSmaleAt φ 0 (szulkinSaddleLevel φ 0 P 2).toReal` fails. -/
theorem exists_szulkin_saddle_without_ps_witness :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (x 1) - x 0 ^ 2
    let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (∀ u : EuclideanSpace ℝ (Fin 2), ¬ IsSzulkinCriticalPt φ 0 u) ∧
      ¬ IsSzulkinPalaisSmaleAt φ 0 (szulkinSaddleLevel φ 0 P 2).toReal := by
  intro φ P
  obtain ⟨hP, hPv, hPw⟩ := euclid2_proj_props
  have hφ : ContDiff ℝ 1 φ :=
    (Real.contDiff_exp.comp
      (EuclideanSpace.proj (1 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).contDiff).sub
      ((EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.pow 2)
  have hno_crit : ∀ u : EuclideanSpace ℝ (Fin 2), ¬ IsSzulkinCriticalPt φ 0 u := by
    intro u hcrit
    let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hvar := hcrit.2.2 (u - e₁)
    rw [szulkinVariation_of_ne_top (by simp) (by simp) (by simp) (by simp),
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at hvar
    simp only [Pi.zero_apply, EReal.toReal_zero, sub_zero, add_zero] at hvar
    have hd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 1))
        (Real.exp (u 1) • (EuclideanSpace.proj (1 : Fin 2) :
          StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (u 1)).comp_hasFDerivAt u
        (EuclideanSpace.proj (1 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt
    have hd0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2)
        ((2 * u 0) • (EuclideanSpace.proj (0 : Fin 2) :
          StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) u := by
      simpa [Function.comp_def, mul_comm] using ((hasDerivAt_pow 2 (u 0)).comp_hasFDerivAt u
        (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt)
    have hfd_phi : HasFDerivAt φ _ u := hd1.sub hd0
    rw [show u - e₁ - u = -e₁ by abel, hfd_phi.fderiv] at hvar
    simp [e₁, EuclideanSpace.single] at hvar; linarith [Real.exp_pos (u 1)]
  refine ⟨hno_crit, fun hps ↦ ?_⟩
  obtain ⟨u_star, hcrit_at, _⟩ :=
    szulkin_saddle_point hP hφ isProper_zero convex_epigraph_zero lowerSemicontinuous_const
      (R := 2) (α := -3) (β := 0) (M₀ := 1) (by norm_num) (by norm_num)
      (fun v hv _ ↦ by
        obtain ⟨hv1, hv0⟩ := hPv v hv; rw [szulkinAction_apply, Pi.zero_apply, add_zero,
          EReal.coe_le_coe_iff]; dsimp only [φ]; rw [hv1, Real.exp_zero]; nlinarith [hv0])
      (fun v hv _ ↦ by
        obtain ⟨hv1, _⟩ := hPv v hv; rw [szulkinAction_apply, Pi.zero_apply, add_zero,
          EReal.coe_le_coe_iff]; dsimp only [φ]; rw [hv1, Real.exp_zero]
        nlinarith [sq_nonneg (v 0)])
      (fun w hw ↦ by
        rw [szulkinAction_apply, Pi.zero_apply, add_zero, EReal.coe_le_coe_iff]; dsimp only [φ]
        rw [hPw w hw]; nlinarith [Real.exp_pos (w 1)])
      hps
  exact hno_crit u_star hcrit_at.1

/-- **One-dimensional boundary witness (`ker P = {0}`)**: on `ℝ` with `φ(x) = -x²`, `ψ = 0`,
`P = id`, and `R = 1`, the saddle minimax level equals `0` and `0` is a Szulkin critical point
at level `0`. -/
theorem szulkin_saddle_real_line_witness :
    let φ : ℝ → ℝ := fun x ↦ -x ^ 2
    let P : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    szulkinSaddleLevel φ 0 P 1 = (0 : EReal) ∧ IsSzulkinCriticalPointAt φ 0 0 0 := by
  intro φ P
  refine ⟨le_antisymm
    (szulkinSaddleLevel_le_coe (by norm_num : (0 : ℝ) < 1) fun v _ _ ↦ by
      rw [szulkinAction_apply, Pi.zero_apply, add_zero, EReal.coe_le_coe_iff]
      dsimp only [φ]; nlinarith [sq_nonneg v])
    (coe_le_szulkinSaddleLevel rfl (by norm_num : (0 : ℝ) < 1) fun w hw ↦ by
      have hw0 : w = 0 := hw
      rw [szulkinAction_apply, Pi.zero_apply, add_zero, EReal.coe_le_coe_iff]
      dsimp only [φ]; rw [hw0]; norm_num),
    ⟨⟨by simp, by simp, fun v ↦ ?_⟩, by dsimp only [φ]; simp [szulkinAction_apply]⟩⟩
  have hd : HasDerivAt φ 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (-1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only [φ]; ring)
  have hfd0 : fderiv ℝ φ 0 = 0 := by simpa using hd.hasFDerivAt.fderiv
  rw [szulkinVariation_of_ne_top (by simp) (by simp) (by simp) (by simp), hfd0]; simp
end SaddleWitnesses
end VariationalAnalysis
end
end
