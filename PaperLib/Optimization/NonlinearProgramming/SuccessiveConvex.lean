module

public import PaperLib.Optimization.NonlinearProgramming.FritzJohn
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Real

import PaperLib.Optimization.NonlinearProgramming.MFCQ
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Compact Penalty Duality, Abstract SCA, and Fritz-John Surrogate Stationarity

Optimization theory for continuous penalty relaxations, majorization-minimization / successive
convex approximation (SCA), unconditional Fritz-John first-order necessity, and tangent-surrogate
stationarity transfer:

1. **Compact penalty relaxation and asymptotic zero-gap duality**:
   - Weak penalty lower bound (`Optimization.sInf_penaltyRelax_le` and
     `Optimization.sInf_penaltyRelax_le_of_isCompact`) for `f x + lam * C x` over `S` relative to
     the constrained infimum over `{x ∈ S | C x ≤ 0}`.
   - Monotonicity of penalty violations along global minimizers as the penalty weight increases
     (`Optimization.penalty_le_of_isMinOn`).
   - Existence of penalty minimizers on compact sets (`Optimization.exists_isMinOn_penaltyRelax`),
     vanishing penalty violation `C (xMin lam) → 0`
     (`Optimization.penalty_tendsto_zero_of_minimizers`), asymptotic convergence of the penalized
     infimal value (`Optimization.sInf_penaltyRelax_tendsto`), and strong penalty duality
     `sSup_{lam ≥ 0} sInf_{x ∈ S} (f x + lam * C x) = sInf_{x ∈ S, C x ≤ 0} f x`
     (`Optimization.sSup_sInf_penaltyRelax_eq`).
   - Strict finite-penalty duality gap under quadratic penalty growth near the feasible boundary
     (`Optimization.exists_penaltyRelax_lt_of_quadratic_growth`,
     `Optimization.sInf_penaltyRelax_lt_of_quadratic_growth`, and
     `Optimization.strict_duality_gap_of_quadratic_penalty_growth`).
2. **Abstract Majorization-Minimization / SCA iteration and Fritz-John stationarity**:
   - Feasible-set invariance and monotone objective descent
     (`Optimization.sca_iterate_mem_and_antitone`) and convergence of objective values under lower
     boundedness (`Optimization.sca_tendsto_of_bddBelow`).
   - First-order tangent transfer (`Optimization.NonlinearProgram.isFritzJohnPoint_iff_of_tangent`),
     unconditional Banach-space Fritz-John necessity without constraint qualifications
     (`Optimization.NonlinearProgram.exists_isFritzJohnPoint_of_isLocalMinOn_differentiable`),
     and Fritz-John stationarity of SCA fixed points minimizing a tangent surrogate program
     (`Optimization.NonlinearProgram.exists_isFritzJohnPoint_of_tangent_surrogate_min`).
3. **Sharpness and benchmark examples**:
   - Compact-interval quadratic penalty example (`S = [0, 1]`, `f x = x`, `C x = (1 - x) ^ 2`)
     exhibiting both asymptotic zero duality gap and strict finite-`lam` duality gap, contrasted
     with exact linear penalty `C x = 1 - x` at `lam = 1`, plus a geometric SCA descent sequence
     `seq n = (1 / 2) ^ n`.

## Main declarations

- **Penalty relaxation & asymptotic duality**: `Optimization.sInf_penaltyRelax_le`,
  `Optimization.penalty_le_of_isMinOn`, `Optimization.sInf_penaltyRelax_le_of_isCompact`,
  `Optimization.exists_isMinOn_penaltyRelax`, `Optimization.penalty_tendsto_zero_of_minimizers`,
  `Optimization.sInf_penaltyRelax_tendsto`, `Optimization.sSup_sInf_penaltyRelax_eq`,
  `Optimization.exists_penaltyRelax_lt_of_quadratic_growth`,
  `Optimization.sInf_penaltyRelax_lt_of_quadratic_growth`,
  `Optimization.strict_duality_gap_of_quadratic_penalty_growth`.
- **SCA & Fritz-John stationarity**: `Optimization.sca_iterate_mem_and_antitone`,
  `Optimization.sca_tendsto_of_bddBelow`,
  `Optimization.NonlinearProgram.isFritzJohnPoint_iff_of_tangent`,
  `Optimization.NonlinearProgram.exists_isFritzJohnPoint_of_isLocalMinOn_differentiable`,
  `Optimization.NonlinearProgram.exists_isFritzJohnPoint_of_tangent_surrogate_min`.
- **Sharpness & benchmark examples**: `Optimization.quadPenalty_duality_example`,
  `Optimization.linearPenalty_exact_example`, `Optimization.sca_quadratic_example`.

## Formalization notes

None.

## References

* Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, Michail Matthaiou, *Network-Assisted
  Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies*, arXiv:2304.07161 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace Optimization

/-! ### 1. Compact penalty relaxation and asymptotic duality -/

section PenaltyElementary

/-- Weak penalty relaxation bound: for `lam ≥ 0`, the infimum of `f x + lam * C x` over `S`
never exceeds the infimum of `f` over `{x ∈ S | C x ≤ 0}`, provided the relaxed objective is
bounded below on `S` and the constrained feasible set is nonempty. -/
theorem sInf_penaltyRelax_le {E : Type*} {S : Set E} {f C : E → ℝ} {lam : ℝ}
    (hBdd : BddBelow ((fun x ↦ f x + lam * C x) '' S))
    (hFeas : {x ∈ S | C x ≤ 0}.Nonempty) (hlam : 0 ≤ lam) :
    sInf ((fun x ↦ f x + lam * C x) '' S) ≤ sInf (f '' {x ∈ S | C x ≤ 0}) := by
  obtain ⟨x₀, hx₀S, hCx₀⟩ := hFeas
  refine le_csInf ⟨f x₀, ⟨x₀, ⟨hx₀S, hCx₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, ⟨hxS, hCx⟩, rfl⟩
  have hle : f x + lam * C x ≤ f x := by
    linarith [mul_nonpos_of_nonneg_of_nonpos hlam hCx]
  exact le_trans (csInf_le hBdd ⟨x, hxS, rfl⟩) hle

/-- Monotonicity of penalty values along global minimizers: if `lam₁ < lam₂`, then any global
minimizer `x₂` at penalty weight `lam₂` has penalty value `C x₂ ≤ C x₁`. -/
theorem penalty_le_of_isMinOn {E : Type*} {S : Set E} {f C : E → ℝ} {x₁ x₂ : E} {lam₁ lam₂ : ℝ}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hlam : lam₁ < lam₂)
    (hMin₁ : IsMinOn (fun x ↦ f x + lam₁ * C x) S x₁)
    (hMin₂ : IsMinOn (fun x ↦ f x + lam₂ * C x) S x₂) :
    C x₂ ≤ C x₁ := by
  have h1 : f x₁ + lam₁ * C x₁ ≤ f x₂ + lam₁ * C x₂ := hMin₁ hx₂
  have h2 : f x₂ + lam₂ * C x₂ ≤ f x₁ + lam₂ * C x₁ := hMin₂ hx₁
  have hId :
      (lam₂ - lam₁) * (C x₁ - C x₂) =
        (f x₂ + lam₁ * C x₂ - (f x₁ + lam₁ * C x₁)) +
          (f x₁ + lam₂ * C x₁ - (f x₂ + lam₂ * C x₂)) := by
    ring
  have hprod : 0 ≤ (lam₂ - lam₁) * (C x₁ - C x₂) := by linarith
  have hsub : 0 ≤ C x₁ - C x₂ := nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hlam)
  linarith

end PenaltyElementary

section CompactPenalty

variable {E : Type*} [TopologicalSpace E]

/-- Compact-domain weak penalty bound: when `S` is compact and `f, C` are continuous on `S`, the
penalized infimum over `S` for `lam ≥ 0` is bounded above by the constrained infimum. -/
theorem sInf_penaltyRelax_le_of_isCompact {S : Set E} {f C : E → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hC : ContinuousOn C S)
    (hFeas : {x ∈ S | C x ≤ 0}.Nonempty) {lam : ℝ} (hlam : 0 ≤ lam) :
    sInf ((fun x ↦ f x + lam * C x) '' S) ≤ sInf (f '' {x ∈ S | C x ≤ 0}) :=
  sInf_penaltyRelax_le
    (hS.image_of_continuousOn (hf.add (continuousOn_const.mul hC))).bddBelow hFeas hlam

/-- Existence of a global minimizer on compact `S` for the penalized objective `f + lam * C`. -/
theorem exists_isMinOn_penaltyRelax {S : Set E} {f C : E → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hC : ContinuousOn C S)
    (hNe : S.Nonempty) (lam : ℝ) :
    ∃ x ∈ S, IsMinOn (fun y ↦ f y + lam * C y) S x :=
  hS.exists_isMinOn hNe (hf.add (continuousOn_const.mul hC))

/-- Vanishing penalty violation along penalty minimizers on a compact set as `lam → ∞`. -/
theorem penalty_tendsto_zero_of_minimizers {S : Set E} {f C : E → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S)
    (hC_nonneg : ∀ x ∈ S, 0 ≤ C x) (hFeas : {x ∈ S | C x ≤ 0}.Nonempty)
    {xMin : ℝ → E}
    (hxMin : ∀ lam ≥ 0, xMin lam ∈ S ∧ IsMinOn (fun x ↦ f x + lam * C x) S (xMin lam)) :
    Filter.Tendsto (fun lam ↦ C (xMin lam)) Filter.atTop (nhds 0) := by
  obtain ⟨x₀, hx₀S, hCx₀_le⟩ := hFeas
  have hCx₀ : C x₀ = 0 := le_antisymm hCx₀_le (hC_nonneg x₀ hx₀S)
  obtain ⟨m, hm⟩ := (hS.image_of_continuousOn hf).bddBelow
  have hUpper : ∀ᶠ lam : ℝ in Filter.atTop, C (xMin lam) ≤ (f x₀ - m) / lam := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
    obtain ⟨hxS, hMin⟩ := hxMin lam hlam.le
    have hm_le : m ≤ f (xMin lam) := hm ⟨xMin lam, hxS, rfl⟩
    have hmin_le : f (xMin lam) + lam * C (xMin lam) ≤ f x₀ + lam * C x₀ := hMin hx₀S
    rw [hCx₀, mul_zero, add_zero] at hmin_le
    have hmul : lam * C (xMin lam) ≤ f x₀ - m := by linarith
    exact (le_div_iff₀' hlam).mpr hmul
  have hLower : ∀ᶠ lam : ℝ in Filter.atTop, (0 : ℝ) ≤ C (xMin lam) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
    exact hC_nonneg (xMin lam) (hxMin lam hlam).1
  have hTendstoUpper : Filter.Tendsto (fun lam : ℝ ↦ (f x₀ - m) / lam) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTendstoUpper hLower hUpper

private lemma penalty_limit_eq {S : Set E} {f C : E → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hC : ContinuousOn C S)
    (hC_nonneg : ∀ x ∈ S, 0 ≤ C x) (hFeas : {x ∈ S | C x ≤ 0}.Nonempty) :
    let g : ℝ → ℝ := fun lam ↦ sInf ((fun x ↦ f x + lam * C x) '' S)
    let pStar : ℝ := sInf (f '' {x ∈ S | C x ≤ 0})
    Filter.Tendsto g Filter.atTop (nhds pStar) ∧ sSup (g '' Set.Ici 0) = pStar := by
  intro g pStar
  have hNeS : S.Nonempty := hFeas.mono (Set.sep_subset _ _)
  choose xMin hxMin_mem hxMin_min using
    fun lam : ℝ ↦ exists_isMinOn_penaltyRelax (S := S) (f := f) (C := C) hS hf hC hNeS lam
  have hg_eq : ∀ lam : ℝ, g lam = f (xMin lam) + lam * C (xMin lam) := by
    intro lam
    have hCont : ContinuousOn (fun x ↦ f x + lam * C x) S := hf.add (continuousOn_const.mul hC)
    refine le_antisymm
      (csInf_le (hS.image_of_continuousOn hCont).bddBelow ⟨xMin lam, hxMin_mem lam, rfl⟩) ?_
    refine le_csInf ⟨_, ⟨xMin lam, hxMin_mem lam, rfl⟩⟩ ?_
    rintro _ ⟨y, hyS, rfl⟩
    exact hxMin_min lam hyS
  have hg_mono : Monotone g := by
    intro lam₁ lam₂ hlam
    rw [hg_eq lam₁, hg_eq lam₂]
    have hle1 : f (xMin lam₁) + lam₁ * C (xMin lam₁) ≤ f (xMin lam₂) + lam₁ * C (xMin lam₂) :=
      hxMin_min lam₁ (hxMin_mem lam₂)
    have hle2 : lam₁ * C (xMin lam₂) ≤ lam₂ * C (xMin lam₂) :=
      mul_le_mul_of_nonneg_right hlam (hC_nonneg (xMin lam₂) (hxMin_mem lam₂))
    linarith
  have hg_le : ∀ lam : ℝ, g lam ≤ pStar := by
    intro lam
    rcases le_total 0 lam with hlam | hlam
    · exact sInf_penaltyRelax_le_of_isCompact hS hf hC hFeas hlam
    · exact (hg_mono hlam).trans (sInf_penaltyRelax_le_of_isCompact hS hf hC hFeas le_rfl)
  have hBddRange : BddAbove (Set.range g) := ⟨pStar, by rintro _ ⟨lam, rfl⟩; exact hg_le lam⟩
  have hBddIci : BddAbove (g '' Set.Ici 0) :=
    ⟨pStar, by rintro _ ⟨lam, _, rfl⟩; exact hg_le lam⟩
  have hTendstoSup : Filter.Tendsto g Filter.atTop (nhds (⨆ lam, g lam)) :=
    tendsto_atTop_ciSup hg_mono hBddRange
  have hSup_eq : (⨆ lam, g lam) = sSup (g '' Set.Ici 0) := by
    rw [iSup]
    refine le_antisymm ?_ (csSup_le_csSup hBddRange ⟨g 0, ⟨0, le_rfl, rfl⟩⟩
      (Set.image_subset_range g (Set.Ici 0)))
    refine csSup_le (Set.range_nonempty g) ?_
    rintro _ ⟨lam, rfl⟩
    exact le_trans (hg_mono (le_max_left lam 0))
      (le_csSup hBddIci ⟨max lam 0, le_max_right lam 0, rfl⟩)
  rw [hSup_eq] at hTendstoSup
  set L : ℝ := sSup (g '' Set.Ici 0)
  have hL_le : L ≤ pStar :=
    csSup_le ⟨g 0, ⟨0, le_rfl, rfl⟩⟩ (by rintro _ ⟨lam, _, rfl⟩; exact hg_le lam)
  have hpStar_le : pStar ≤ L := by
    let u : Ultrafilter ℝ := Ultrafilter.of Filter.atTop
    have hu_le : (u : Filter ℝ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
    have hu_mem : ∀ᶠ lam : ℝ in u, xMin lam ∈ S :=
      Filter.Eventually.of_forall hxMin_mem
    obtain ⟨xBar, hxBar_mem, hxBar_lim⟩ := hS.ultrafilter_le_nhds' (u.map xMin) hu_mem
    have hu_within : Filter.Tendsto xMin u (nhdsWithin xBar S) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxBar_lim hu_mem
    have hC_lim_u : Filter.Tendsto (fun lam ↦ C (xMin lam)) u (nhds (C xBar)) :=
      (hC xBar hxBar_mem).tendsto.comp hu_within
    have hC_zero : Filter.Tendsto (fun lam ↦ C (xMin lam)) Filter.atTop (nhds 0) :=
      penalty_tendsto_zero_of_minimizers hS hf hC_nonneg hFeas
        (fun lam _ ↦ ⟨hxMin_mem lam, hxMin_min lam⟩)
    have hCxBar : C xBar = 0 := tendsto_nhds_unique hC_lim_u (hC_zero.mono_left hu_le)
    have hxBar_feas : xBar ∈ {x ∈ S | C x ≤ 0} := ⟨hxBar_mem, hCxBar.le⟩
    have hBddFeas : BddBelow (f '' {x ∈ S | C x ≤ 0}) :=
      (hS.image_of_continuousOn hf).bddBelow.mono (Set.image_mono (Set.sep_subset _ _))
    have hp_le_fx : pStar ≤ f xBar := csInf_le hBddFeas ⟨xBar, hxBar_feas, rfl⟩
    have hf_lim_u : Filter.Tendsto (fun lam ↦ f (xMin lam)) u (nhds (f xBar)) :=
      (hf xBar hxBar_mem).tendsto.comp hu_within
    have hf_le_L : ∀ᶠ lam : ℝ in u, f (xMin lam) ≤ L := by
      filter_upwards [hu_le (Filter.eventually_ge_atTop (0 : ℝ))] with lam hlam
      have hpen : 0 ≤ lam * C (xMin lam) := mul_nonneg hlam (hC_nonneg (xMin lam) (hxMin_mem lam))
      have hfg : f (xMin lam) ≤ g lam := by rw [hg_eq lam]; linarith
      exact hfg.trans (le_csSup hBddIci ⟨lam, hlam, rfl⟩)
    have hfx_le_L : f xBar ≤ L := le_of_tendsto hf_lim_u hf_le_L
    exact hp_le_fx.trans hfx_le_L
  have hEq : L = pStar := le_antisymm hL_le hpStar_le
  rw [hEq] at hTendstoSup
  exact ⟨hTendstoSup, hEq⟩

/-- Asymptotic convergence of the compact penalty relaxation infimum to the constrained infimum
as the penalty parameter tends to infinity. -/
theorem sInf_penaltyRelax_tendsto {S : Set E} {f C : E → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hC : ContinuousOn C S)
    (hC_nonneg : ∀ x ∈ S, 0 ≤ C x) (hFeas : {x ∈ S | C x ≤ 0}.Nonempty) :
    Filter.Tendsto (fun lam ↦ sInf ((fun x ↦ f x + lam * C x) '' S))
      Filter.atTop (nhds (sInf (f '' {x ∈ S | C x ≤ 0}))) :=
  (penalty_limit_eq hS hf hC hC_nonneg hFeas).1

/-- Strong asymptotic penalty duality on compact sets: the supremum over `lam ≥ 0` of the
penalized infimum equals the constrained infimum. -/
theorem sSup_sInf_penaltyRelax_eq {S : Set E} {f C : E → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hC : ContinuousOn C S)
    (hC_nonneg : ∀ x ∈ S, 0 ≤ C x) (hFeas : {x ∈ S | C x ≤ 0}.Nonempty) :
    sSup ((fun lam : ℝ ↦ sInf ((fun x ↦ f x + lam * C x) '' S)) '' Set.Ici 0) =
      sInf (f '' {x ∈ S | C x ≤ 0}) :=
  (penalty_limit_eq hS hf hC hC_nonneg hFeas).2

end CompactPenalty

section QuadraticPenaltyGap

/-- Pointwise strict penalty suboptimality under quadratic penalty growth: if a curve `xEps ε ∈ S`
achieves objective `f (xEps ε) ≤ pStar - c₁ * ε` (`c₁ > 0`) with quadratic penalty growth
`C (xEps ε) ≤ c₂ * ε ^ 2` (`c₂ ≥ 0`), then for every `lam ≥ 0` some `y ∈ S` has
`f y + lam * C y < pStar`. -/
theorem exists_penaltyRelax_lt_of_quadratic_growth {E : Type*} {S : Set E} {f C : E → ℝ}
    {pStar : ℝ}
    (hGrowth : ∃ δ > 0, ∃ c₁ > 0, ∃ c₂ ≥ 0, ∃ xEps : ℝ → E,
      ∀ ε ∈ Set.Ioo 0 δ,
        xEps ε ∈ S ∧ C (xEps ε) ≤ c₂ * ε ^ 2 ∧ f (xEps ε) ≤ pStar - c₁ * ε)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ y ∈ S, f y + lam * C y < pStar := by
  obtain ⟨δ, hδ, c₁, hc₁, c₂, hc₂, xEps, hxEps⟩ := hGrowth
  let ε : ℝ := min (δ / 2) (c₁ / (2 * (lam * c₂ + 1)))
  have hden : 0 < 2 * (lam * c₂ + 1) := by positivity
  have hε_pos : 0 < ε := lt_min (by positivity) (div_pos hc₁ hden)
  have hε_lt : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨hxS, hC_le, hf_le⟩ := hxEps ε ⟨hε_pos, hε_lt⟩
  have hε_le_div : ε ≤ c₁ / (2 * (lam * c₂ + 1)) := min_le_right _ _
  have hmul_le : (lam * c₂ + 1) * ε ≤ c₁ / 2 := by
    have h1 : (lam * c₂ + 1) * ε ≤ (lam * c₂ + 1) * (c₁ / (2 * (lam * c₂ + 1))) :=
      mul_le_mul_of_nonneg_left hε_le_div (by positivity)
    have h2 : (lam * c₂ + 1) * (c₁ / (2 * (lam * c₂ + 1))) = c₁ / 2 := by
      field_simp
    linarith
  have hquad_lt : lam * c₂ * ε < c₁ := by nlinarith
  have hgap : 0 < ε * (c₁ - lam * c₂ * ε) := mul_pos hε_pos (sub_pos.mpr hquad_lt)
  have hpen : f (xEps ε) + lam * C (xEps ε) ≤ pStar - ε * (c₁ - lam * c₂ * ε) := by
    have hlamC : lam * C (xEps ε) ≤ lam * (c₂ * ε ^ 2) := mul_le_mul_of_nonneg_left hC_le hlam
    nlinarith
  exact ⟨xEps ε, hxS, by linarith⟩

/-- Infimal strict duality gap under quadratic penalty growth whenever the relaxed objective is
bounded below on `S`. -/
theorem sInf_penaltyRelax_lt_of_quadratic_growth {E : Type*} {S : Set E} {f C : E → ℝ}
    {pStar : ℝ}
    (hGrowth : ∃ δ > 0, ∃ c₁ > 0, ∃ c₂ ≥ 0, ∃ xEps : ℝ → E,
      ∀ ε ∈ Set.Ioo 0 δ,
        xEps ε ∈ S ∧ C (xEps ε) ≤ c₂ * ε ^ 2 ∧ f (xEps ε) ≤ pStar - c₁ * ε)
    {lam : ℝ} (hlam : 0 ≤ lam) (hBdd : BddBelow ((fun x ↦ f x + lam * C x) '' S)) :
    sInf ((fun x ↦ f x + lam * C x) '' S) < pStar := by
  obtain ⟨y, hyS, hlt⟩ := exists_penaltyRelax_lt_of_quadratic_growth hGrowth hlam
  exact (csInf_le hBdd ⟨y, hyS, rfl⟩).trans_lt hlt

/-- Strict finite-penalty duality gap and non-exactness on compact sets under quadratic penalty
growth: for every finite penalty parameter `lam ≥ 0`, the relaxed infimum is strictly below the
constrained optimal value and no feasible point minimizes the penalty relaxation on `S`. -/
theorem strict_duality_gap_of_quadratic_penalty_growth {E : Type*} [TopologicalSpace E]
    {S : Set E} {f C : E → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hC : ContinuousOn C S) (hC_nonneg : ∀ x ∈ S, 0 ≤ C x)
    (hGrowth : ∃ δ > 0, ∃ c₁ > 0, ∃ c₂ ≥ 0, ∃ xEps : ℝ → E,
      ∀ ε ∈ Set.Ioo 0 δ,
        xEps ε ∈ S ∧ C (xEps ε) ≤ c₂ * ε ^ 2 ∧
          f (xEps ε) ≤ sInf (f '' {x ∈ S | C x ≤ 0}) - c₁ * ε) :
    ∀ lam ≥ 0,
      sInf ((fun x ↦ f x + lam * C x) '' S) < sInf (f '' {x ∈ S | C x ≤ 0}) ∧
        ∀ x ∈ S, C x ≤ 0 → ¬ IsMinOn (fun z ↦ f z + lam * C z) S x := by
  intro lam hlam
  have hCont : ContinuousOn (fun x ↦ f x + lam * C x) S := hf.add (continuousOn_const.mul hC)
  have hBdd : BddBelow ((fun x ↦ f x + lam * C x) '' S) :=
    (hS.image_of_continuousOn hCont).bddBelow
  have hBddFeas : BddBelow (f '' {x ∈ S | C x ≤ 0}) :=
    (hS.image_of_continuousOn hf).bddBelow.mono (Set.image_mono (Set.sep_subset _ _))
  refine ⟨sInf_penaltyRelax_lt_of_quadratic_growth hGrowth hlam hBdd, fun x hxS hCx hMin ↦ ?_⟩
  obtain ⟨y, hyS, hlt⟩ := exists_penaltyRelax_lt_of_quadratic_growth hGrowth hlam
  have hCx0 : C x = 0 := le_antisymm hCx (hC_nonneg x hxS)
  have hp_le : sInf (f '' {x ∈ S | C x ≤ 0}) ≤ f x :=
    csInf_le hBddFeas ⟨x, ⟨hxS, hCx⟩, rfl⟩
  have hmin_le : f x + lam * C x ≤ f y + lam * C y := hMin hyS
  rw [hCx0, mul_zero, add_zero] at hmin_le
  linarith

end QuadraticPenaltyGap

/-! ### 2. Abstract SCA Iteration and Fritz-John Surrogate Stationarity -/

section MajorizationMinimization

/-- Feasible-set invariance and monotone objective descent for abstract Majorization-Minimization /
Successive Convex Approximation (SCA) iterations. -/
theorem sca_iterate_mem_and_antitone {E : Type*} {F : Set E} {f : E → ℝ}
    {fHat : E → E → ℝ} {FHat : E → Set E}
    (hSub : ∀ x ∈ F, FHat x ⊆ F)
    (hSelfMem : ∀ x ∈ F, x ∈ FHat x)
    (hMaj : ∀ x ∈ F, ∀ y ∈ FHat x, f y ≤ fHat x y)
    (hEq : ∀ x ∈ F, fHat x x = f x)
    {seq : ℕ → E} (h0 : seq 0 ∈ F)
    (hStep :
      ∀ n, seq (n + 1) ∈ FHat (seq n) ∧ IsMinOn (fHat (seq n)) (FHat (seq n)) (seq (n + 1))) :
    (∀ n, seq n ∈ F) ∧ Antitone (fun n ↦ f (seq n)) := by
  have hMem : ∀ n, seq n ∈ F := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih => exact hSub (seq k) ih (hStep k).1
  refine ⟨hMem, antitone_nat_of_succ_le fun n ↦ ?_⟩
  have hn : seq n ∈ F := hMem n
  obtain ⟨hNextMem, hMin⟩ := hStep n
  have h1 : f (seq (n + 1)) ≤ fHat (seq n) (seq (n + 1)) := hMaj (seq n) hn (seq (n + 1)) hNextMem
  have h2 : fHat (seq n) (seq (n + 1)) ≤ fHat (seq n) (seq n) := hMin (hSelfMem (seq n) hn)
  have h3 : fHat (seq n) (seq n) = f (seq n) := hEq (seq n) hn
  linarith

/-- Objective-value convergence of an abstract Majorization-Minimization / SCA sequence when `f` is
bounded below on `F`. -/
theorem sca_tendsto_of_bddBelow {E : Type*} {F : Set E} {f : E → ℝ}
    {fHat : E → E → ℝ} {FHat : E → Set E}
    (hSub : ∀ x ∈ F, FHat x ⊆ F)
    (hSelfMem : ∀ x ∈ F, x ∈ FHat x)
    (hMaj : ∀ x ∈ F, ∀ y ∈ FHat x, f y ≤ fHat x y)
    (hEq : ∀ x ∈ F, fHat x x = f x)
    {seq : ℕ → E} (h0 : seq 0 ∈ F)
    (hStep :
      ∀ n, seq (n + 1) ∈ FHat (seq n) ∧ IsMinOn (fHat (seq n)) (FHat (seq n)) (seq (n + 1)))
    (hBdd : BddBelow (f '' F)) :
    Filter.Tendsto (fun n ↦ f (seq n)) Filter.atTop
      (nhds (sInf (Set.range (fun n ↦ f (seq n))))) := by
  obtain ⟨hMem, hAnti⟩ := sca_iterate_mem_and_antitone hSub hSelfMem hMaj hEq h0 hStep
  have hBddRange : BddBelow (Set.range (fun n ↦ f (seq n))) :=
    hBdd.mono (by rintro _ ⟨n, rfl⟩; exact ⟨seq n, hMem n, rfl⟩)
  change Filter.Tendsto (fun n ↦ f (seq n)) Filter.atTop (nhds (⨅ n, f (seq n)))
  exact tendsto_atTop_ciInf hAnti hBddRange

end MajorizationMinimization

namespace NonlinearProgram

section FritzJohnNecessity

/-- First-order tangent transfer of Fritz-John optimality: if two nonlinear programs agree in
constraint values and in objective/constraint Fréchet derivatives at `x`, then their Fritz-John
multipliers at `x` coincide identically. -/
theorem isFritzJohnPoint_iff_of_tangent {E ιEq ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    {P P' : NonlinearProgram E ιEq ιIneq} {x : E}
    (hEqVal : ∀ i, P'.eqCon i x = P.eqCon i x)
    (hIneqVal : ∀ j, P'.ineqCon j x = P.ineqCon j x)
    (hObjDeriv : fderiv ℝ P'.obj x = fderiv ℝ P.obj x)
    (hEqDeriv : ∀ i, fderiv ℝ (P'.eqCon i) x = fderiv ℝ (P.eqCon i) x)
    (hIneqDeriv : ∀ j, fderiv ℝ (P'.ineqCon j) x = fderiv ℝ (P.ineqCon j) x)
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) :
    P'.IsFritzJohnPoint x yObj yEq yIneq ↔ P.IsFritzJohnPoint x yObj yEq yIneq := by
  simp only [isFritzJohnPoint_iff, isFeasible_iff, hEqVal, hIneqVal, hObjDeriv, hEqDeriv,
    hIneqDeriv]

private lemma exists_abnormal_fritzJohn_of_not_hasMFCQ
    {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hx : P.IsFeasible x) (hnot : ¬ P.HasMFCQ x) :
    ∃ (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ), P.IsFritzJohnPoint x 0 yEq yIneq := by
  classical
  rw [hasMFCQ_iff] at hnot
  by_cases hInd : LinearIndependent ℝ (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
  · have hNoDir : ¬ ∃ d : E, (∀ i : ιEq, fderiv ℝ (P.eqCon i) x d = 0) ∧
        ∀ j ∈ P.activeSet x, 0 < fderiv ℝ (P.ineqCon j) x d :=
      fun hd ↦ hnot ⟨hInd, hd⟩
    let A := {j : ιIneq // j ∈ P.activeSet x}
    let fstL : (E × ℝ) →ₗ[ℝ] E := LinearMap.fst ℝ E ℝ
    let sndL : Module.Dual ℝ (E × ℝ) := LinearMap.snd ℝ E ℝ
    let aDual : A → Module.Dual ℝ (E × ℝ) :=
      fun a ↦ sndL - (fderiv ℝ (P.ineqCon a.val) x).toLinearMap.comp fstL
    let bDual : ιEq → Module.Dual ℝ (E × ℝ) :=
      fun i ↦ -((fderiv ℝ (P.eqCon i) x).toLinearMap.comp fstL)
    obtain ⟨lamA, hlamA_nn, yEq₀, hcoeff_eq⟩ :=
      (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq aDual bDual sndL).1
        fun p hIneq hEq ↦ by
          have hdEq : ∀ i : ιEq, fderiv ℝ (P.eqCon i) x p.1 = 0 := fun i ↦ by
            simpa [bDual, fstL] using hEq i
          have hle : ∀ a : A, p.2 ≤ fderiv ℝ (P.ineqCon a.val) x p.1 := fun a ↦ by
            have ha := hIneq a
            simp only [aDual, sndL, fstL, LinearMap.sub_apply, LinearMap.snd_apply,
              LinearMap.comp_apply, LinearMap.fst_apply, ContinuousLinearMap.coe_coe,
              sub_nonpos] at ha
            exact ha
          change p.2 ≤ 0
          by_contra hneg
          have ht_pos : 0 < p.2 := by linarith
          exact hNoDir ⟨p.1, hdEq, fun j hj ↦ lt_of_lt_of_le ht_pos (hle ⟨j, hj⟩)⟩
    have hsum_cA : (∑ a : A, lamA a) = 1 := by
      have heval := congr_arg (fun L : Module.Dual ℝ (E × ℝ) ↦ L (0, 1)) hcoeff_eq
      simpa [aDual, bDual, fstL, sndL] using heval
    let yIneq₀ : ιIneq → ℝ :=
      fun j ↦ if hj : j ∈ P.activeSet x then lamA ⟨j, hj⟩ else 0
    have hyIneq₀_sum : (∑ j : ιIneq, yIneq₀ j) = 1 := by
      rw [← hsum_cA,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ P.activeSet x)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∉ P.activeSet x), yIneq₀ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          dsimp only [yIneq₀]
          split_ifs with h
          · exact absurd h (Finset.mem_filter.1 hj).2
          · rfl
      rw [h0, add_zero,
        Finset.sum_subtype (Finset.univ.filter (fun j : ιIneq ↦ j ∈ P.activeSet x))
          (p := fun j : ιIneq ↦ j ∈ P.activeSet x) (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [yIneq₀]
      split_ifs with h
      · rfl
      · exact absurd a.property h
    have hyIneq₀_smul :
        (∑ j : ιIneq, yIneq₀ j • fderiv ℝ (P.ineqCon j) x) =
          ∑ a : A, lamA a • fderiv ℝ (P.ineqCon a.val) x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ιIneq ↦ j ∈ P.activeSet x)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : ιIneq ↦ j ∉ P.activeSet x),
          yIneq₀ j • fderiv ℝ (P.ineqCon j) x = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          dsimp only [yIneq₀]
          split_ifs with h
          · exact absurd h (Finset.mem_filter.1 hj).2
          · exact zero_smul _ _
      rw [h0, add_zero,
        Finset.sum_subtype (Finset.univ.filter (fun j : ιIneq ↦ j ∈ P.activeSet x))
          (p := fun j : ιIneq ↦ j ∈ P.activeSet x) (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [yIneq₀]
      split_ifs with h
      · rfl
      · exact absurd a.property h
    have hcomb :
        (∑ i : ιEq, yEq₀ i • fderiv ℝ (P.eqCon i) x) +
          (∑ j : ιIneq, yIneq₀ j • fderiv ℝ (P.ineqCon j) x) = 0 := by
      ext d
      have heval := congr_arg (fun L : Module.Dual ℝ (E × ℝ) ↦ -L (d, 0)) hcoeff_eq
      simp only [add_apply, zero_apply, hyIneq₀_smul, sum_apply, smul_apply, smul_eq_mul]
      simpa [aDual, bDual, fstL, sndL, add_comm] using heval
    let S : ℝ := (∑ i, |yEq₀ i|) + (∑ j, yIneq₀ j)
    have hS_pos : 0 < S := by
      have h1 : 0 ≤ ∑ i, |yEq₀ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [hyIneq₀_sum]
    refine ⟨fun i ↦ yEq₀ i / S, fun j ↦ yIneq₀ j / S, hx, le_rfl, fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
    · refine div_nonneg ?_ hS_pos.le
      dsimp [yIneq₀]
      split_ifs with hj
      · exact hlamA_nn ⟨j, hj⟩
      · exact le_rfl
    · have habs : (∑ i, |yEq₀ i / S|) = (∑ i, |yEq₀ i|) / S := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_div, abs_of_pos hS_pos]
      rw [zero_add, habs, ← Finset.sum_div, ← add_div, div_self hS_pos.ne']
    · dsimp [yIneq₀]
      split_ifs with hj
      · rw [P.mem_activeSet_iff.mp hj, mul_zero]
      · simp
    · have hEqDiv :
          (∑ i, (yEq₀ i / S) • fderiv ℝ (P.eqCon i) x) =
            S⁻¹ • ∑ i, yEq₀ i • fderiv ℝ (P.eqCon i) x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_eq_inv_mul, mul_smul]
      have hIneqDiv :
          (∑ j, (yIneq₀ j / S) • fderiv ℝ (P.ineqCon j) x) =
            S⁻¹ • ∑ j, yIneq₀ j • fderiv ℝ (P.ineqCon j) x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [div_eq_inv_mul, mul_smul]
      rw [zero_smul, hEqDiv, hIneqDiv, sub_sub, zero_sub, ← smul_add, hcomb, smul_zero, neg_zero]
  · rw [Fintype.not_linearIndependent_iff] at hInd
    obtain ⟨g, hg_sum, i₀, hgi₀⟩ := hInd
    let S : ℝ := ∑ i, |g i|
    have hS_pos : 0 < S :=
      lt_of_lt_of_le (abs_pos.mpr hgi₀)
        (Finset.single_le_sum (fun i _ ↦ abs_nonneg (g i)) (Finset.mem_univ i₀))
    refine ⟨fun i ↦ g i / S, 0, hx, le_rfl, fun _ ↦ le_rfl, ?_, fun _ ↦ by simp, ?_⟩
    · have habs : (∑ i, |g i / S|) = S / S := by
        dsimp [S]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_div, abs_of_pos hS_pos]
      simp [habs, div_self hS_pos.ne']
    · have hEqDiv :
          (∑ i, (g i / S) • fderiv ℝ (P.eqCon i) x) =
            S⁻¹ • ∑ i, g i • fderiv ℝ (P.eqCon i) x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_eq_inv_mul, mul_smul]
      simp [hEqDiv, hg_sum]

/-- **Unconditional Banach-space Fritz-John first-order necessary optimality condition**:
every local minimizer `x` of a differentiable objective subject to strictly differentiable
equality constraints and differentiable inequality constraints (with finitely many constraints,
and without any constraint qualification) is a normalized Fritz-John stationary point. -/
theorem exists_isFritzJohnPoint_of_isLocalMinOn_differentiable
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Fintype ιEq] [Fintype ιIneq] (P : NonlinearProgram E ιEq ιIneq) {x : E}
    (hx : P.IsFeasible x) (hmin : IsLocalMinOn P.obj P.feasibleSet x)
    (hObj : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, HasStrictFDerivAt (P.eqCon i) (fderiv ℝ (P.eqCon i) x) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    ∃ (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ), P.IsFritzJohnPoint x yObj yEq yIneq := by
  by_cases hmfcq : P.HasMFCQ x
  · obtain ⟨μ, lam, hkkt⟩ :=
      P.exists_isKKTPoint_of_isLocalMinOn_hasMFCQ hx hmin hObj hEq hIneq hmfcq
    exact P.exists_isFritzJohnPoint_of_isKKTPoint hkkt
  · obtain ⟨yEq, yIneq, hfj⟩ := exists_abnormal_fritzJohn_of_not_hasMFCQ hx hmfcq
    exact ⟨0, yEq, yIneq, hfj⟩

/-- **Fritz-John stationarity of tangent-surrogate / SCA fixed points**:
if `x` is a local (in particular global) minimizer of a surrogate program `P'` whose constraints
and first-order derivatives match `P` at `x`, then `x` is a normalized Fritz-John stationary
point of the original program `P`. -/
theorem exists_isFritzJohnPoint_of_tangent_surrogate_min
    {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Fintype ιEq] [Fintype ιIneq] {P P' : NonlinearProgram E ιEq ιIneq} {x : E}
    (hx : P'.IsFeasible x) (hmin : IsLocalMinOn P'.obj P'.feasibleSet x)
    (hObj' : DifferentiableAt ℝ P'.obj x)
    (hEq' : ∀ i, HasStrictFDerivAt (P'.eqCon i) (fderiv ℝ (P'.eqCon i) x) x)
    (hIneq' : ∀ j, DifferentiableAt ℝ (P'.ineqCon j) x)
    (hEqVal : ∀ i, P'.eqCon i x = P.eqCon i x)
    (hIneqVal : ∀ j, P'.ineqCon j x = P.ineqCon j x)
    (hObjDeriv : fderiv ℝ P'.obj x = fderiv ℝ P.obj x)
    (hEqDeriv : ∀ i, fderiv ℝ (P'.eqCon i) x = fderiv ℝ (P.eqCon i) x)
    (hIneqDeriv : ∀ j, fderiv ℝ (P'.ineqCon j) x = fderiv ℝ (P.ineqCon j) x) :
    ∃ (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ), P.IsFritzJohnPoint x yObj yEq yIneq := by
  obtain ⟨yObj, yEq, yIneq, hfj'⟩ :=
    P'.exists_isFritzJohnPoint_of_isLocalMinOn_differentiable hx hmin hObj' hEq' hIneq'
  exact ⟨yObj, yEq, yIneq,
    (isFritzJohnPoint_iff_of_tangent hEqVal hIneqVal hObjDeriv hEqDeriv hIneqDeriv
      yObj yEq yIneq).mp hfj'⟩

end FritzJohnNecessity

end NonlinearProgram

/-! ### 3. Concrete sharpness and benchmark examples -/

section Examples

/-- Compact-interval quadratic penalty example on `S = [0, 1]` with `f x = x` and
`C x = (1 - x) ^ 2`: the constrained infimum is `1`, the penalty relaxation infimum converges to `1`
as `lam → ∞`, yet for every finite `lam ≥ 0` there is a strict duality gap and no feasible
minimizer exists. -/
theorem quadPenalty_duality_example :
    let S : Set ℝ := Set.Icc 0 1
    let f : ℝ → ℝ := id
    let C : ℝ → ℝ := fun x ↦ (1 - x) ^ 2
    sInf (f '' {x ∈ S | C x ≤ 0}) = 1 ∧
      Filter.Tendsto (fun lam ↦ sInf ((fun x ↦ f x + lam * C x) '' S))
        Filter.atTop (nhds 1) ∧
      (∀ lam ≥ 0,
        sInf ((fun x ↦ f x + lam * C x) '' S) < 1 ∧
          ∀ x ∈ S, C x ≤ 0 → ¬ IsMinOn (fun z ↦ f z + lam * C z) S x) := by
  intro S f C
  have hFeasSet : {x ∈ S | C x ≤ 0} = ({1} : Set ℝ) := by
    ext x
    simp only [Set.mem_sep_iff, Set.mem_singleton_iff, S, C]
    constructor
    · rintro ⟨_, hle⟩
      have hsq : 0 ≤ (1 - x) ^ 2 := sq_nonneg (1 - x)
      have hzero : 1 - x = 0 := sq_eq_zero_iff.mp (le_antisymm hle hsq)
      linarith
    · rintro rfl
      norm_num
  have hpStar : sInf (f '' {x ∈ S | C x ≤ 0}) = 1 := by
    rw [hFeasSet, Set.image_singleton]
    dsimp [f]
    exact csInf_singleton (1 : ℝ)
  have hS : IsCompact S := isCompact_Icc
  have hf : ContinuousOn f S := continuous_id.continuousOn
  have hC : ContinuousOn C S := ((continuous_const.sub continuous_id).pow 2).continuousOn
  have hC_nonneg : ∀ x ∈ S, 0 ≤ C x := fun x _ ↦ sq_nonneg (1 - x)
  have hFeas : {x ∈ S | C x ≤ 0}.Nonempty := ⟨1, by rw [hFeasSet]; simp⟩
  have hTendsto := sInf_penaltyRelax_tendsto hS hf hC hC_nonneg hFeas
  rw [hpStar] at hTendsto
  have hGrowth :
      ∃ δ > 0, ∃ c₁ > 0, ∃ c₂ ≥ 0, ∃ xEps : ℝ → ℝ,
        ∀ ε ∈ Set.Ioo 0 δ,
          xEps ε ∈ S ∧ C (xEps ε) ≤ c₂ * ε ^ 2 ∧
            f (xEps ε) ≤ sInf (f '' {x ∈ S | C x ≤ 0}) - c₁ * ε := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_le_one, fun ε ↦ 1 - ε, fun ε ⟨h0, h1⟩ ↦ ?_⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · dsimp [C]
      have hid : 1 - (1 - ε) = ε := by ring
      rw [hid, one_mul]
    · rw [hpStar]
      dsimp [f]
      linarith
  have hGap := strict_duality_gap_of_quadratic_penalty_growth hS hf hC hC_nonneg hGrowth
  simp only [hpStar] at hGap
  exact ⟨hpStar, hTendsto, hGap⟩

/-- Sharpness example contrasting linear penalty `C x = 1 - x` on `S = [0, 1]` with `f x = x`:
at finite penalty parameter `lam = 1`, exact penalty duality holds (`sInf = 1`) and the feasible
point `x = 1` minimizes the penalized objective on `[0, 1]`. -/
theorem linearPenalty_exact_example :
    let S : Set ℝ := Set.Icc 0 1
    let f : ℝ → ℝ := id
    let C : ℝ → ℝ := fun x ↦ 1 - x
    sInf ((fun x ↦ f x + 1 * C x) '' S) = sInf (f '' {x ∈ S | C x ≤ 0}) ∧
      IsMinOn (fun x ↦ f x + 1 * C x) S 1 := by
  intro S f C
  have hFeasSet : {x ∈ S | C x ≤ 0} = ({1} : Set ℝ) := by
    ext x
    simp only [Set.mem_sep_iff, Set.mem_singleton_iff, S, C]
    constructor
    · rintro ⟨⟨_, hx1⟩, hle⟩; linarith
    · rintro rfl; norm_num
  have hpStar : sInf (f '' {x ∈ S | C x ≤ 0}) = 1 := by
    rw [hFeasSet, Set.image_singleton]
    dsimp [f]
    exact csInf_singleton (1 : ℝ)
  have hConst : (fun x ↦ f x + 1 * C x) '' S = ({1} : Set ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff, S, f, C, id_eq]
    constructor
    · rintro ⟨x, _, rfl⟩; ring
    · rintro rfl; exact ⟨1, ⟨zero_le_one, le_rfl⟩, by ring⟩
  refine ⟨by rw [hpStar, hConst, csInf_singleton], fun x _ ↦ ?_⟩
  dsimp [f, C]
  linarith

/-- Concrete SCA descent example on `F = [0, ∞)` for `f x = x ^ 2 / 4` majorized by
`fHat x y = y ^ 2 / 2 - x ^ 2 / 4 - (x / 2) * (y - x)` with iterates `seq n = (1 / 2) ^ n`:
the objective sequence decreases strictly (`(1 / 4) ^ (n + 1)`) and converges to `0`. -/
theorem sca_quadratic_example :
    let F : Set ℝ := Set.Ici 0
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 4
    let fHat : ℝ → ℝ → ℝ := fun x y ↦ y ^ 2 / 2 - x ^ 2 / 4 - (x / 2) * (y - x)
    let FHat : ℝ → Set ℝ := fun _ ↦ F
    let seq : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
    (∀ x ∈ F, ∀ y ∈ FHat x, f y ≤ fHat x y) ∧
      (∀ n, seq n ∈ F) ∧
      Antitone (fun n ↦ f (seq n)) ∧
      Filter.Tendsto (fun n ↦ f (seq n)) Filter.atTop (nhds 0) := by
  intro F f fHat FHat seq
  have hSub : ∀ x ∈ F, FHat x ⊆ F := fun _ _ ↦ Set.Subset.rfl
  have hSelfMem : ∀ x ∈ F, x ∈ FHat x := fun _ hx ↦ hx
  have hMaj : ∀ x ∈ F, ∀ y ∈ FHat x, f y ≤ fHat x y := by
    intro x _ y _
    have hdiff : fHat x y - f y = (y - x) ^ 2 / 4 := by dsimp [f, fHat]; ring
    have hnonneg : 0 ≤ (y - x) ^ 2 / 4 := by positivity
    linarith
  have hEq : ∀ x ∈ F, fHat x x = f x := fun x _ ↦ by dsimp [f, fHat]; ring
  have h0 : seq 0 ∈ F := by dsimp [F, seq]; norm_num
  have hStep :
      ∀ n, seq (n + 1) ∈ FHat (seq n) ∧ IsMinOn (fHat (seq n)) (FHat (seq n)) (seq (n + 1)) := by
    intro n
    refine ⟨by dsimp [FHat, F, seq]; exact pow_nonneg (by norm_num) _, fun y _ ↦ ?_⟩
    have hdiff :
        fHat (seq n) y - fHat (seq n) (seq (n + 1)) = (y - seq (n + 1)) ^ 2 / 2 := by
      dsimp [fHat, seq]
      ring
    have hnonneg : 0 ≤ (y - seq (n + 1)) ^ 2 / 2 := by positivity
    exact sub_nonneg.mp (hdiff ▸ hnonneg)
  have hBdd : BddBelow (f '' F) := ⟨0, by rintro _ ⟨x, _, rfl⟩; dsimp [f]; positivity⟩
  obtain ⟨hMem, hAnti⟩ := sca_iterate_mem_and_antitone hSub hSelfMem hMaj hEq h0 hStep
  have hTendsto := sca_tendsto_of_bddBelow hSub hSelfMem hMaj hEq h0 hStep hBdd
  have hZero : sInf (Set.range (fun n ↦ f (seq n))) = 0 := by
    have hRangeEq : (fun n ↦ f (seq n)) = fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
      ext n
      dsimp [f, seq]
      rw [← pow_mul, mul_comm n 2, pow_mul]
      norm_num
      ring
    have hTendsto' := hTendsto
    rw [hRangeEq] at hTendsto'
    have hLim :
        Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      have hPow :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.mul hPow
    have hInfZero : sInf (Set.range fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) = 0 :=
      tendsto_nhds_unique hTendsto' hLim
    rwa [← hRangeEq] at hInfZero
  rw [hZero] at hTendsto
  exact ⟨hMaj, hMem, hAnti, hTendsto⟩

end Examples

end Optimization
