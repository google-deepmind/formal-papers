module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.DifferentialInclusion

import PaperLib.Dynamics.DiscreteStability.InputStateStability
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Input-to-State Stability and Sontag's Lyapunov Characterization for Differential Inclusions

This module develops Sontag's Lyapunov characterization sufficiency theory for Input-to-State
Stability (ISS) of perturbed autonomous differential inclusions
$\dot{x}(t) \in H(x(t)) + \overline{B}(0, \varepsilon)$ on finite-dimensional real inner product
spaces:

1. **Class-$\mathcal{K}_\infty$ inverses and radial sandwiching**: the nonnegative supremum
   inverse `ODE.classKInfInv` with two-sided inversion and $\mathcal{K}_\infty$-closure APIs, and
   radial $\mathcal{K}_\infty$ sandwiching `ODE.exists_isClassKInf_bounds_of_continuous_coercive`
   on proper real normed spaces.
2. **Sontag's integral comparison transform**: the integral transform
   $\Phi(r) = \int_1^r \sigma(s)^{-1}\,ds$ for sublinear $\sigma \in \mathcal{K}_\infty$
   (`ODE.sontagPhi`), its inverse `ODE.sontagPsi`, the induced class-$\mathcal{KL}$ comparison
   function `ODE.sontagKL`, and the scalar threshold comparison bound along absolutely continuous
   trajectories (`ODE.le_max_sontagKL_of_ae_deriv_le`).
3. **Input-to-State Stability and Sontag's Lyapunov theorem**: `ODE.IsInputToStateStable` for
   perturbed differential inclusions, finite-horizon and global forward trajectory bounds,
   zero-input asymptotic convergence to the origin, automatic strict positivity via Fermat's
   theorem (`ODE.pos_of_hasGradientAt_dissipation`), and Sontag's sufficiency theorem
   `ODE.isInputToStateStable_of_lyapunov`.
4. **Planar active and sharpness witnesses**: on `EuclideanSpace ℝ (Fin 2)`, global ISS of linear
   contraction `H x = {-x}`, failure of ISS for linear expansion `H x = {x}`, failure of
   class-$\mathcal{K}_\infty$ lower sandwiching without radial coercivity, and an explicit planar
   polynomial system with a positive-definite non-coercive $C^1$ Lyapunov function satisfying the
   full $\mathcal{K}_\infty$ dissipation inequality that nevertheless blows up in finite time.

## Main declarations

- `ODE.classKInfInv`, `ODE.classKInfInv_def`, `ODE.classKInfInv_apply`, `ODE.apply_classKInfInv`,
  `ODE.classKInfInv_zero`, `ODE.isClassKInf_classKInfInv`, `ODE.classKInfInv_le_iff`,
  `ODE.le_classKInfInv_iff`: class-$\mathcal{K}_\infty$ inverse and Galois-style order equivalences.
- `ODE.exists_isClassKInf_bounds_of_continuous_coercive`: radial class-$\mathcal{K}_\infty$
  sandwiching of continuous coercive positive-definite functions on proper real normed spaces.
- `ODE.sontagPhi`, `ODE.sontagPsi`, `ODE.sontagKL`, `ODE.isClassKL_sontagKL`,
  `ODE.le_max_sontagKL_of_ae_deriv_le`: Sontag's integral comparison transform and scalar threshold
  trajectory estimate.
- `ODE.IsInputToStateStable`, `ODE.isInputToStateStable_def`, `ODE.isInputToStateStable_iff`,
  `ODE.IsInputToStateStable.klGain`, `ODE.IsInputToStateStable.inputGain`,
  `ODE.IsInputToStateStable.norm_le_of_isDiffInclusionSolOn`,
  `ODE.IsInputToStateStable.norm_le_of_isDiffInclusionSol`,
  `ODE.IsInputToStateStable.tendsto_zero_of_isDiffInclusionSol`: input-to-state stability API.
- `ODE.pos_of_hasGradientAt_dissipation`, `ODE.isInputToStateStable_of_lyapunov`: automatic
  positive definiteness and Sontag's ISS-Lyapunov sufficiency theorem.
- `ODE.nonCoerciveLyapunov`, `ODE.nonCoerciveField`, `ODE.isInputToStateStable_neg_singleton`,
  `ODE.isInputToStateStable_neg_singleton_fin_two`,
  `ODE.not_isInputToStateStable_singleton_id_fin_two`,
  `ODE.not_exists_isClassKInf_lower_bound_nonCoerciveLyapunov`,
  `ODE.exists_non_coercive_lyapunov_not_isInputToStateStable_fin_two`: active and sharpness
  witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Anik Kumar Paul, Karthik Shenoy, Arun D. Mahindrakar, *Stochastic Recursive Inclusions under
  Biased Perturbations: An Input-to-State Stability Perspective*, arXiv:2601.11462 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology InnerProductSpace Pointwise

namespace ODE

/-! ## 1. Class-$\mathcal{K}_\infty$ Inverses and Radial Sandwiching -/

section ClassKInfInverse

/-- Nonnegative supremum inverse of a comparison function `g : ℝ → ℝ`:
`sSup {x : ℝ | 0 ≤ x ∧ g x ≤ y}` for `0 ≤ y`, and `0` for `y < 0`. -/
noncomputable def classKInfInv (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y then sSup {x : ℝ | 0 ≤ x ∧ g x ≤ y} else 0

theorem classKInfInv_def (g : ℝ → ℝ) (y : ℝ) :
    classKInfInv g y = if 0 ≤ y then sSup {x : ℝ | 0 ≤ x ∧ g x ≤ y} else 0 := rfl

private lemma exists_nonneg_apply_eq_of_isClassKInf {g : ℝ → ℝ} (hg : IsClassKInf g) {y : ℝ}
    (hy : 0 ≤ y) : ∃ x ≥ (0 : ℝ), g x = y := by
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hg.tendsto_atTop.eventually_ge_atTop y)
  let R : ℝ := max R₀ 0
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc (le_max_right R₀ 0)
    (hg.isClassK.continuousOn.mono Icc_subset_Ici_self)
    ⟨by rwa [hg.isClassK.map_zero], hR₀ R (le_max_left R₀ 0)⟩
  exact ⟨x, hx.1, hgx⟩

private lemma classKInfInv_eq_of_apply_eq {g : ℝ → ℝ} (hg : IsClassKInf g) {x y : ℝ}
    (hx : 0 ≤ x) (hgx : g x = y) : classKInfInv g y = x := by
  have hy : 0 ≤ y := hgx ▸ hg.isClassK.nonneg hx
  rw [classKInfInv_def, ite_eq_left hy]
  exact IsGreatest.csSup_eq ⟨⟨hx, hgx.le⟩, fun z hz ↦
    hg.isClassK.le_of_apply_le hz.1 hx (hz.2.trans_eq hgx.symm)⟩

/-- Left-inverse identity for `ODE.classKInfInv` on `[0, ∞)`. -/
theorem classKInfInv_apply {g : ℝ → ℝ} (hg : IsClassKInf g) {x : ℝ} (hx : 0 ≤ x) :
    classKInfInv g (g x) = x :=
  classKInfInv_eq_of_apply_eq hg hx rfl

/-- Right-inverse identity for `ODE.classKInfInv` on `[0, ∞)`. -/
theorem apply_classKInfInv {g : ℝ → ℝ} (hg : IsClassKInf g) {y : ℝ} (hy : 0 ≤ y) :
    g (classKInfInv g y) = y := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_apply_eq_of_isClassKInf hg hy
  rw [classKInfInv_apply hg hx]

/-- `ODE.classKInfInv g` vanishes at `0` for every `g` in class $\mathcal{K}_\infty$. -/
@[grind =]
theorem classKInfInv_zero {g : ℝ → ℝ} (hg : IsClassKInf g) : classKInfInv g 0 = 0 := by
  simpa only [hg.isClassK.map_zero] using classKInfInv_apply hg le_rfl

/-- `ODE.classKInfInv g y` is nonnegative for every `y : ℝ` when `g` belongs to class
$\mathcal{K}_\infty$. -/
theorem classKInfInv_nonneg {g : ℝ → ℝ} (hg : IsClassKInf g) (y : ℝ) :
    0 ≤ classKInfInv g y := by
  by_cases hy : 0 ≤ y
  · obtain ⟨x, hx, rfl⟩ := exists_nonneg_apply_eq_of_isClassKInf hg hy
    rwa [classKInfInv_apply hg hx]
  · rw [classKInfInv_def, ite_eq_right hy]

/-- If `g` belongs to class $\mathcal{K}_\infty$, then `ODE.classKInfInv g` also belongs to class
$\mathcal{K}_\infty$. -/
theorem isClassKInf_classKInfInv {g : ℝ → ℝ} (hg : IsClassKInf g) :
    IsClassKInf (classKInfInv g) := by
  have hstrict : StrictMonoOn (classKInfInv g) (Ici 0) := fun y₁ hy₁ y₂ hy₂ hlt ↦
    hg.isClassK.lt_of_apply_lt (classKInfInv_nonneg hg y₁) (classKInfInv_nonneg hg y₂)
      (by rwa [apply_classKInfInv hg hy₁, apply_classKInfInv hg hy₂])
  have hcont : ContinuousOn (classKInfInv g) (Ici 0) := by
    intro y₀ hy₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let x₀ := classKInfInv g y₀
    have hx₀ : 0 ≤ x₀ := classKInfInv_nonneg hg y₀
    have hx₀_hi : 0 ≤ x₀ + ε / 2 := by linarith
    have hy₀_eq : g x₀ = y₀ := apply_classKInfInv hg hy₀
    have hhi_gt : y₀ < g (x₀ + ε / 2) :=
      hy₀_eq ▸ hg.isClassK.strictMonoOn hx₀ hx₀_hi (by linarith)
    rcases eq_or_lt_of_le hx₀ with hzero | hx₀_pos
    · refine ⟨g (x₀ + ε / 2) - y₀, sub_pos.mpr hhi_gt, fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hinv_lt : classKInfInv g y < x₀ + ε / 2 := by
        simpa only [classKInfInv_apply hg hx₀_hi] using
          hstrict hy (hg.isClassK.nonneg hx₀_hi) (by linarith [(abs_lt.mp hdist).2])
      exact abs_lt.mpr ⟨by linarith [hzero, classKInfInv_nonneg hg y], by linarith⟩
    · let x_lo : ℝ := max (x₀ / 2) (x₀ - ε / 2)
      have hx_lo_pos : 0 < x_lo := lt_of_lt_of_le (half_pos hx₀_pos) (le_max_left _ _)
      have hx_lo_lt : x_lo < x₀ := max_lt (half_lt_self hx₀_pos) (by linarith)
      have hlo_lt : g x_lo < y₀ := hy₀_eq ▸ hg.isClassK.strictMonoOn hx_lo_pos.le hx₀ hx_lo_lt
      let δ : ℝ := min (g (x₀ + ε / 2) - y₀) (y₀ - g x_lo)
      refine ⟨δ, lt_min (sub_pos.mpr hhi_gt) (sub_pos.mpr hlo_lt), fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hinv_hi : classKInfInv g y < x₀ + ε / 2 := by
        simpa only [classKInfInv_apply hg hx₀_hi] using hstrict hy (hg.isClassK.nonneg hx₀_hi)
          (by linarith [(abs_lt.mp hdist).2, min_le_left (g (x₀ + ε / 2) - y₀) (y₀ - g x_lo)])
      have hinv_lo : x_lo < classKInfInv g y := by
        simpa only [classKInfInv_apply hg hx_lo_pos.le] using
          hstrict (hg.isClassK.nonneg hx_lo_pos.le) hy
            (by linarith [(abs_lt.mp hdist).1, min_le_right (g (x₀ + ε / 2) - y₀) (y₀ - g x_lo)])
      exact abs_lt.mpr ⟨by linarith [le_max_right (x₀ / 2) (x₀ - ε / 2)], by linarith⟩
  have htend : Tendsto (classKInfInv g) atTop atTop := Filter.tendsto_atTop.mpr fun B ↦ by
    let B' : ℝ := max B 0
    have hB' : 0 ≤ B' := le_max_right B 0
    filter_upwards [eventually_ge_atTop (g B')] with y hy
    have hgB' : 0 ≤ g B' := hg.isClassK.nonneg hB'
    have hle : B' ≤ classKInfInv g y := by
      simpa only [classKInfInv_apply hg hB'] using hstrict.monotoneOn hgB' (hgB'.trans hy) hy
    exact (le_max_left B 0).trans hle
  exact isClassKInf_iff.mpr ⟨⟨hcont, classKInfInv_zero hg, hstrict⟩, htend⟩

/-- Order-inversion equivalence `classKInfInv g y ≤ x ↔ y ≤ g x` on `[0, ∞)`. -/
theorem classKInfInv_le_iff {g : ℝ → ℝ} (hg : IsClassKInf g) {y x : ℝ}
    (hy : 0 ≤ y) (hx : 0 ≤ x) : classKInfInv g y ≤ x ↔ y ≤ g x :=
  ⟨fun h ↦ by
    simpa only [apply_classKInfInv hg hy] using
      hg.isClassK.monotoneOn (classKInfInv_nonneg hg y) hx h,
   fun h ↦ by
    simpa only [classKInfInv_apply hg hx] using
      (isClassKInf_classKInfInv hg).isClassK.monotoneOn hy (hg.isClassK.nonneg hx) h⟩

/-- Order-inversion equivalence `x ≤ classKInfInv g y ↔ g x ≤ y` on `[0, ∞)`. -/
theorem le_classKInfInv_iff {g : ℝ → ℝ} (hg : IsClassKInf g) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : x ≤ classKInfInv g y ↔ g x ≤ y :=
  ⟨fun h ↦ by
    simpa only [apply_classKInfInv hg hy] using
      hg.isClassK.monotoneOn hx (classKInfInv_nonneg hg y) h,
   fun h ↦ by
    simpa only [classKInfInv_apply hg hx] using
      (isClassKInf_classKInfInv hg).isClassK.monotoneOn (hg.isClassK.nonneg hx) hy h⟩

end ClassKInfInverse

section RadialSandwiching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

private lemma exists_isClassKInf_upper_bound {V : E → ℝ} (hV_cont : Continuous V)
    (hV_zero : V 0 = 0) :
    ∃ α₂ : ℝ → ℝ, IsClassKInf α₂ ∧ ∀ x : E, V x ≤ α₂ ‖x‖ := by
  let ψ₂ : ℝ → ℝ := fun r ↦ if 0 ≤ r then sSup (V '' closedBall (0 : E) r) else 0
  have hψ₂_bdd : ∀ r : ℝ, BddAbove (V '' closedBall (0 : E) r) := fun r ↦
    ((isCompact_closedBall (0 : E) r).image hV_cont).bddAbove
  have hψ₂_zero : ψ₂ 0 = 0 := by
    dsimp only [ψ₂]; rw [ite_eq_left le_rfl, Metric.closedBall_zero, Set.image_singleton,
      hV_zero, csSup_singleton]
  have hψ₂_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ ψ₂ r := fun r hr ↦ by
    dsimp only [ψ₂]; rw [ite_eq_left hr]
    exact le_csSup (hψ₂_bdd r) ⟨0, mem_closedBall_self hr, hV_zero⟩
  have hψ₂_ge : ∀ x : E, V x ≤ ψ₂ ‖x‖ := fun x ↦ by
    dsimp only [ψ₂]; rw [ite_eq_left (norm_nonneg x)]
    exact le_csSup (hψ₂_bdd ‖x‖) ⟨x, by simp, rfl⟩
  have hψ₂_mono : MonotoneOn ψ₂ (Ici 0) := fun r₁ hr₁ r₂ hr₂ hr ↦ by
    dsimp only [ψ₂]
    rw [ite_eq_left (Set.mem_Ici.mp hr₁), ite_eq_left (Set.mem_Ici.mp hr₂)]
    exact csSup_le_csSup (hψ₂_bdd r₂) ⟨V 0, 0, mem_closedBall_self (Set.mem_Ici.mp hr₁), rfl⟩
      (Set.image_mono (closedBall_subset_closedBall hr))
  have hψ₂_cont : ContinuousOn ψ₂ (Ici 0) := by
    intro r₀ hr₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have huc := (isCompact_closedBall (0 : E) (r₀ + 1)).uniformContinuousOn_of_continuous
      hV_cont.continuousOn
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    have hstep : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ r₀ + 1 → b - a < δ → ψ₂ b - ψ₂ a ≤ ε / 2 := by
      intro a b ha hab hbR hba
      rcases eq_or_lt_of_le (ha.trans hab) with hb0 | hb_pos
      · have ha0 : a = 0 := le_antisymm (hab.trans_eq hb0.symm) ha
        rw [← hb0, ha0, sub_self]; exact (half_pos hε).le
      · have hle_sup : ψ₂ b ≤ ψ₂ a + ε / 2 := by
          dsimp only [ψ₂]; rw [ite_eq_left (ha.trans hab)]
          refine csSup_le ⟨V 0, 0, mem_closedBall_self (ha.trans hab), rfl⟩ ?_
          rintro _ ⟨x, hx, rfl⟩
          have hx_norm : ‖x‖ ≤ b := by simpa [mem_closedBall, dist_zero_right] using hx
          let y : E := (a / b) • x
          have hy_ball : y ∈ closedBall (0 : E) a := by
            rw [mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (div_nonneg ha hb_pos.le)]
            exact (mul_le_mul_of_nonneg_left hx_norm (div_nonneg ha hb_pos.le)).trans_eq
              (div_mul_cancel₀ a hb_pos.ne')
          have hdist_xy : dist x y < δ := by
            have hsub_xy : x - y = ((b - a) / b) • x := by
              dsimp only [y]; rw [sub_div, div_self hb_pos.ne', sub_smul, one_smul]
            rw [dist_eq_norm, hsub_xy, norm_smul,
              Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hb_pos.le)]
            exact ((mul_le_mul_of_nonneg_left hx_norm
              (div_nonneg (sub_nonneg.mpr hab) hb_pos.le)).trans_eq
              (div_mul_cancel₀ (b - a) hb_pos.ne')).trans_lt hba
          have hVxy := hδ_uc x (closedBall_subset_closedBall hbR hx) y
            (closedBall_subset_closedBall (hab.trans hbR) hy_ball) hdist_xy
          rw [Real.dist_eq] at hVxy
          have hVy_le : V y ≤ ψ₂ a := by
            dsimp only [ψ₂]; rw [ite_eq_left ha]; exact le_csSup (hψ₂_bdd a) ⟨y, hy_ball, rfl⟩
          linarith [(abs_lt.mp hVxy).2]
        linarith
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun r hr hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hrR : r ≤ r₀ + 1 := by linarith [(abs_lt.mp hdist).2, min_le_right δ 1]
    have hr₀R : r₀ ≤ r₀ + 1 := by linarith
    rcases le_total r r₀ with hle | hge
    · have h1 := hψ₂_mono hr hr₀ hle
      have h2 := hstep r r₀ (Set.mem_Ici.mp hr) hle hr₀R
        (by linarith [(abs_lt.mp hdist).1, min_le_left δ 1])
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have h1 := hψ₂_mono hr₀ hr hge
      have h2 := hstep r₀ r (Set.mem_Ici.mp hr₀) hge hrR
        (by linarith [(abs_lt.mp hdist).2, min_le_left δ 1])
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨fun r ↦ ψ₂ r + r, isClassKInf_iff.mpr
    ⟨⟨hψ₂_cont.add continuousOn_id, by simp [hψ₂_zero],
      fun a ha b hb hab ↦ add_lt_add_of_le_of_lt (hψ₂_mono ha hb hab.le) hab⟩,
     Filter.tendsto_atTop.mpr fun B ↦ by
       filter_upwards [eventually_ge_atTop (max B 0)] with r hr
       linarith [hψ₂_nn r ((le_max_right B 0).trans hr), le_max_left B 0]⟩,
    fun x ↦ (hψ₂_ge x).trans (by linarith [norm_nonneg x])⟩

end RadialSandwiching

private lemma exists_isClassKInf_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {V : E → ℝ} (hV_cont : Continuous V)
    (hV_nn : ∀ x : E, 0 ≤ V x) (hV_pos : ∀ x : E, x ≠ 0 → 0 < V x)
    (hV_coercive : Tendsto V (Filter.comap norm Filter.atTop) Filter.atTop) :
    ∃ α₁ : ℝ → ℝ, IsClassKInf α₁ ∧ ∀ x : E, α₁ ‖x‖ ≤ V x := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let e : E := ‖v₀‖⁻¹ • v₀
  have hre_norm : ∀ r : ℝ, 0 ≤ r → ‖r • e‖ = r := fun r hr ↦ by
    rw [norm_smul, Real.norm_of_nonneg hr, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hv₀_pos.ne', mul_one]
  let ψ₁ : ℝ → ℝ := fun r ↦ if 0 ≤ r then sInf (V '' {x : E | r ≤ ‖x‖}) else 0
  have hψ₁_ne : ∀ r : ℝ, 0 ≤ r → (V '' {x : E | r ≤ ‖x‖}).Nonempty := fun r hr ↦
    ⟨V (r • e), r • e, (hre_norm r hr).ge, rfl⟩
  have hψ₁_bdd : ∀ r : ℝ, BddBelow (V '' {x : E | r ≤ ‖x‖}) := fun _ ↦
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hV_nn x⟩
  have hψ₁_nn : ∀ r : ℝ, 0 ≤ ψ₁ r := fun r ↦ by
    by_cases hr : 0 ≤ r
    · dsimp only [ψ₁]; rw [ite_eq_left hr]
      exact le_csInf (hψ₁_ne r hr) (by rintro _ ⟨x, _, rfl⟩; exact hV_nn x)
    · dsimp only [ψ₁]; rw [ite_eq_right hr]
  have hψ₁_mono : Monotone ψ₁ := fun r₁ r₂ hr ↦ by
    by_cases hr₂ : 0 ≤ r₂
    · by_cases hr₁ : 0 ≤ r₁
      · dsimp only [ψ₁]; rw [ite_eq_left hr₁, ite_eq_left hr₂]
        exact csInf_le_csInf (hψ₁_bdd r₁) (hψ₁_ne r₂ hr₂)
          (Set.image_mono fun x hx ↦ hr.trans hx)
      · dsimp only [ψ₁]; rw [ite_eq_right hr₁]; exact hψ₁_nn r₂
    · dsimp only [ψ₁]; rw [ite_eq_right (show ¬ 0 ≤ r₁ by linarith), ite_eq_right hr₂]
  have hψ₁_le : ∀ x : E, ψ₁ ‖x‖ ≤ V x := fun x ↦ by
    dsimp only [ψ₁]; rw [ite_eq_left (norm_nonneg x)]
    exact csInf_le (hψ₁_bdd ‖x‖) ⟨x, Set.mem_ofPred_eq.mpr le_rfl, rfl⟩
  have hcoercive_bound : ∀ B : ℝ, ∃ R₀ : ℝ, ∀ x : E, R₀ ≤ ‖x‖ → B ≤ V x := fun B ↦ by
    obtain ⟨S, hS, hsub⟩ := Filter.mem_comap.mp (hV_coercive (mem_atTop B))
    obtain ⟨R₀, hR₀⟩ := Filter.mem_atTop_sets.mp hS
    exact ⟨R₀, fun x hx ↦ hsub (hR₀ ‖x‖ hx)⟩
  have hψ₁_tendsto : Tendsto ψ₁ atTop atTop := Filter.tendsto_atTop.mpr fun B ↦ by
    obtain ⟨R₀, hR₀⟩ := hcoercive_bound B
    filter_upwards [eventually_ge_atTop (max R₀ 0)] with r hr
    have hr0 : 0 ≤ r := (le_max_right R₀ 0).trans hr
    dsimp only [ψ₁]; rw [ite_eq_left hr0]
    exact le_csInf (hψ₁_ne r hr0) (by
      rintro _ ⟨x, hx, rfl⟩; exact hR₀ x ((le_max_left R₀ 0).trans (hr.trans hx)))
  have hψ₁_pos : ∀ r : ℝ, 0 < r → 0 < ψ₁ r := fun r hr ↦ by
    obtain ⟨R₀, hR₀⟩ := hcoercive_bound 1
    let R₁ : ℝ := max r R₀
    let A : Set E := {x : E | r ≤ ‖x‖ ∧ ‖x‖ ≤ R₁}
    have hA_comp : IsCompact A := Metric.isCompact_of_isClosed_isBounded
      ((isClosed_Ici.preimage continuous_norm).inter (isClosed_Iic.preimage continuous_norm))
      ((isBounded_closedBall (x := (0 : E)) (r := R₁)).subset fun x hx ↦
        mem_closedBall.mpr (by simpa only [dist_zero_right] using hx.2))
    have hA_ne : A.Nonempty := ⟨r • e, (hre_norm r hr.le).ge,
      (hre_norm r hr.le).le.trans (le_max_left r R₀)⟩
    obtain ⟨xstar, hxstar, hmin⟩ := hA_comp.exists_isMinOn hA_ne hV_cont.continuousOn
    have hxstar_pos : 0 < V xstar := hV_pos xstar fun h0 ↦ by
      have := hxstar.1; rw [h0, norm_zero] at this; linarith
    dsimp only [ψ₁]; rw [ite_eq_left hr.le]
    refine lt_of_lt_of_le (lt_min hxstar_pos zero_lt_one) (le_csInf (hψ₁_ne r hr.le) ?_)
    rintro _ ⟨x, hx, rfl⟩
    rcases le_or_gt ‖x‖ R₁ with hle | hgt
    · exact (min_le_left _ _).trans (hmin ⟨hx, hle⟩)
    · exact (min_le_right _ _).trans (hR₀ x ((le_max_right r R₀).trans hgt.le))
  let J : ℝ → ℝ := fun r ↦ 2 * ∫ s in (1 / 2 : ℝ)..1, ψ₁ (s * r)
  let α₁ : ℝ → ℝ := fun r ↦ if 0 ≤ r then (r / (r + 1)) * J r else 0
  have hJ_int : ∀ r : ℝ, 0 ≤ r →
      IntervalIntegrable (fun s ↦ ψ₁ (s * r)) volume (1 / 2) 1 := fun r hr ↦
    Monotone.intervalIntegrable fun a b hab ↦ hψ₁_mono (mul_le_mul_of_nonneg_right hab hr)
  have hJ_bounds : ∀ r : ℝ, 0 ≤ r → ψ₁ (r / 2) ≤ J r ∧ J r ≤ ψ₁ r := fun r hr ↦ by
    have hlo : ∫ _ in (1 / 2 : ℝ)..1, ψ₁ (r / 2) ≤ ∫ s in (1 / 2 : ℝ)..1, ψ₁ (s * r) :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (hJ_int r hr)
        fun s hs ↦ hψ₁_mono (by nlinarith [hs.1])
    have hhi : ∫ s in (1 / 2 : ℝ)..1, ψ₁ (s * r) ≤ ∫ _ in (1 / 2 : ℝ)..1, ψ₁ r :=
      intervalIntegral.integral_mono_on (by norm_num) (hJ_int r hr) intervalIntegrable_const
        fun s hs ↦ hψ₁_mono (by nlinarith [hs.2])
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
    exact ⟨by dsimp only [J]; linarith, by dsimp only [J]; linarith⟩
  have hJ_mono : MonotoneOn J (Ici 0) := fun r₁ hr₁ r₂ hr₂ hr ↦
    mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by norm_num)
      (hJ_int r₁ (Set.mem_Ici.mp hr₁)) (hJ_int r₂ (Set.mem_Ici.mp hr₂))
      fun s hs ↦ hψ₁_mono (mul_le_mul_of_nonneg_left hr (by linarith [hs.1]))) zero_le_two
  have hF_cont : ContinuousOn (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, ψ₁ t) (Ici 0) := by
    intro u₀ hu₀
    have h0u : (0 : ℝ) ≤ u₀ + 1 := by linarith [Set.mem_Ici.mp hu₀]
    have hsub : ContinuousOn (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, ψ₁ t) (uIcc (0 : ℝ) (u₀ + 1)) :=
      intervalIntegral.continuousOn_primitive_interval' hψ₁_mono.intervalIntegrable left_mem_uIcc
    rw [uIcc_of_le h0u] at hsub
    exact (hsub u₀ ⟨Set.mem_Ici.mp hu₀, (lt_add_one u₀).le⟩).mono_of_mem_nhdsWithin
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one u₀))))
  have hα₁_cont : ContinuousOn α₁ (Ici 0) := by
    have hhalf_cont : ContinuousOn (fun r : ℝ ↦ ∫ t in (0 : ℝ)..(r / 2), ψ₁ t) (Ici 0) :=
      hF_cont.comp (continuousOn_id.div_const 2) fun r hr ↦
        div_nonneg (Set.mem_Ici.mp hr) zero_le_two
    have hdiv_cont : ContinuousOn (fun r : ℝ ↦ 2 / (r + 1)) (Ici 0) :=
      continuousOn_const.div (continuousOn_id.add continuousOn_const)
        fun r hr ↦ by linarith [Set.mem_Ici.mp hr]
    refine (hdiv_cont.mul (hF_cont.sub hhalf_cont)).congr fun r hr ↦ ?_
    simp only [α₁, J, Pi.mul_apply, Pi.sub_apply]
    rw [ite_eq_left (Set.mem_Ici.mp hr)]
    have hcomp : r * ∫ s in (1 / 2 : ℝ)..1, ψ₁ (s * r) = ∫ t in (r / 2)..r, ψ₁ t := by
      simpa only [smul_eq_mul, one_mul, show (1 / 2 : ℝ) * r = r / 2 by ring] using
        intervalIntegral.smul_integral_comp_mul_right (a := (1 / 2 : ℝ)) (b := 1) ψ₁ r
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hψ₁_mono.intervalIntegrable (μ := volume) (a := 0) (b := r / 2))
      (hψ₁_mono.intervalIntegrable (μ := volume) (a := r / 2) (b := r))
    calc (r / (r + 1)) * (2 * ∫ s in (1 / 2 : ℝ)..1, ψ₁ (s * r))
        = (2 / (r + 1)) * (r * ∫ s in (1 / 2 : ℝ)..1, ψ₁ (s * r)) := by ring
      _ = (2 / (r + 1)) * ((∫ t in (0 : ℝ)..r, ψ₁ t) - ∫ t in (0 : ℝ)..(r / 2), ψ₁ t) := by
          rw [hcomp]; congr 1; linarith
  have hα₁_strict : StrictMonoOn α₁ (Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    have hr₁0 : 0 ≤ r₁ := Set.mem_Ici.mp hr₁
    have hr₂0 : 0 ≤ r₂ := Set.mem_Ici.mp hr₂
    dsimp only [α₁]; rw [ite_eq_left hr₁0, ite_eq_left hr₂0]
    have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁0 hlt
    have hJr₂_pos : 0 < J r₂ :=
      lt_of_lt_of_le (hψ₁_pos (r₂ / 2) (half_pos hr₂_pos)) (hJ_bounds r₂ hr₂0).1
    have hfrac_lt : r₁ / (r₁ + 1) < r₂ / (r₂ + 1) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
    exact (mul_le_mul_of_nonneg_left (hJ_mono hr₁ hr₂ hlt.le)
      (div_nonneg hr₁0 (by linarith))).trans_lt
      (mul_lt_mul_of_pos_right hfrac_lt hJr₂_pos)
  have hα₁_tendsto : Tendsto α₁ atTop atTop := Filter.tendsto_atTop.mpr fun B ↦ by
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
      (hψ₁_tendsto.eventually_ge_atTop (2 * max B 0))
    filter_upwards [eventually_ge_atTop (max 1 (2 * R₀))] with r hr
    have hr1 : 1 ≤ r := (le_max_left 1 (2 * R₀)).trans hr
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    have hfrac_ge : (1 / 2 : ℝ) ≤ r / (r + 1) := by
      rw [div_le_div_iff₀ zero_lt_two (by linarith)]; linarith
    have hJr_ge : 2 * max B 0 ≤ J r :=
      (hR₀ (r / 2) (by linarith [le_max_right 1 (2 * R₀)])).trans (hJ_bounds r hr0).1
    dsimp only [α₁]; rw [ite_eq_left hr0]
    calc B ≤ max B 0 := le_max_left B 0
      _ = (1 / 2) * (2 * max B 0) := by ring
      _ ≤ (r / (r + 1)) * J r := mul_le_mul hfrac_ge hJr_ge (by positivity) (by positivity)
  refine ⟨α₁, isClassKInf_iff.mpr ⟨⟨hα₁_cont, by simp [α₁], hα₁_strict⟩, hα₁_tendsto⟩, fun x ↦ ?_⟩
  dsimp only [α₁]; rw [ite_eq_left (norm_nonneg x)]
  have hfrac_le : ‖x‖ / (‖x‖ + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [norm_nonneg x]) (by linarith [norm_nonneg x])
  have hJx_nn : 0 ≤ J ‖x‖ := (hψ₁_nn (‖x‖ / 2)).trans (hJ_bounds ‖x‖ (norm_nonneg x)).1
  exact ((mul_le_mul_of_nonneg_right hfrac_le hJx_nn).trans_eq (one_mul _)).trans
    ((hJ_bounds ‖x‖ (norm_nonneg x)).2.trans (hψ₁_le x))

/-- **Radial class-$\mathcal{K}_\infty$ sandwiching**: on a proper real normed space `E`, every
continuous, nonnegative, radially unbounded function `V : E → ℝ` vanishing at `0` and strictly
positive away from `0` admits comparison bounds `α₁, α₂` in class $\mathcal{K}_\infty$ such that
`α₁ ‖x‖ ≤ V x ≤ α₂ ‖x‖` for all `x : E`. -/
theorem exists_isClassKInf_bounds_of_continuous_coercive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {V : E → ℝ} (hV_cont : Continuous V)
    (hV_nn : ∀ x : E, 0 ≤ V x) (hV_zero : V 0 = 0) (hV_pos : ∀ x : E, x ≠ 0 → 0 < V x)
    (hV_coercive : Tendsto V (Filter.comap norm Filter.atTop) Filter.atTop) :
    ∃ α₁ α₂ : ℝ → ℝ, IsClassKInf α₁ ∧ IsClassKInf α₂ ∧
      ∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖ := by
  by_cases hnt : Nontrivial E
  · obtain ⟨α₁, hα₁, hlo⟩ :=
      @exists_isClassKInf_lower_bound E _ _ _ hnt V hV_cont hV_nn hV_pos hV_coercive
    obtain ⟨α₂, hα₂, hhi⟩ := exists_isClassKInf_upper_bound hV_cont hV_zero
    exact ⟨α₁, α₂, hα₁, hα₂, fun x ↦ ⟨hlo x, hhi x⟩⟩
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨id, id, isClassKInf_id, isClassKInf_id, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, id_eq, hV_zero]; exact ⟨le_rfl, le_rfl⟩

/-! ## 2. Sontag's Integral Comparison Transform and Scalar Threshold Decay -/

section SontagTransform

/-- Sontag's integral comparison transform $\Phi_\sigma(r) = \int_1^r (\sigma s)^{-1}\,ds$ for a
comparison rate `σ : ℝ → ℝ`. -/
noncomputable def sontagPhi (σ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..r, (σ s)⁻¹

theorem sontagPhi_def (σ : ℝ → ℝ) (r : ℝ) :
    sontagPhi σ r = ∫ s in (1 : ℝ)..r, (σ s)⁻¹ := rfl

/-- Inverse $\Psi_\sigma(u) = \sup \{r > 0 \mid \Phi_\sigma(r) \le u\}$ of `ODE.sontagPhi`. -/
noncomputable def sontagPsi (σ : ℝ → ℝ) (u : ℝ) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ sontagPhi σ r ≤ u}

theorem sontagPsi_def (σ : ℝ → ℝ) (u : ℝ) :
    sontagPsi σ u = sSup {r : ℝ | 0 < r ∧ sontagPhi σ r ≤ u} := rfl

/-- Sontag's class-$\mathcal{KL}$ comparison function associated to a sublinear rate `σ`:
`sontagPsi σ (sontagPhi σ r - max t 0)` for `0 < r`, and `0` for `r ≤ 0`. -/
noncomputable def sontagKL (σ : ℝ → ℝ) (r t : ℝ) : ℝ :=
  if 0 < r then sontagPsi σ (sontagPhi σ r - max t 0) else 0

theorem sontagKL_def (σ : ℝ → ℝ) (r t : ℝ) :
    sontagKL σ r t = if 0 < r then sontagPsi σ (sontagPhi σ r - max t 0) else 0 := rfl

private lemma continuousOn_inv_sigma_Ioi {σ : ℝ → ℝ} (hσ : IsClassKInf σ) :
    ContinuousOn (fun s ↦ (σ s)⁻¹) (Ioi 0) :=
  (hσ.isClassK.continuousOn.mono Ioi_subset_Ici_self).inv₀ fun _ hs ↦ (hσ.isClassK.pos hs).ne'

private lemma intervalIntegrable_inv_sigma {σ : ℝ → ℝ} (hσ : IsClassKInf σ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (fun s ↦ (σ s)⁻¹) volume a b :=
  ((continuousOn_inv_sigma_Ioi hσ).mono
    fun _ (hs : _ ∈ uIcc a b) ↦ lt_of_lt_of_le (lt_min ha hb) hs.1).intervalIntegrable

private lemma intervalIntegrable_inv_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume a b :=
  (continuousOn_id.inv₀
    fun _ (hs : _ ∈ uIcc a b) ↦ (lt_of_lt_of_le (lt_min ha hb) hs.1).ne').intervalIntegrable

private lemma hasDerivAt_sontagPhi {σ : ℝ → ℝ} (hσ : IsClassKInf σ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (sontagPhi σ) (σ r)⁻¹ r :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_inv_sigma hσ zero_lt_one hr)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (continuousOn_inv_sigma_Ioi hσ) r hr)
    ((continuousOn_inv_sigma_Ioi hσ).continuousAt (Ioi_mem_nhds hr))

private lemma strictMonoOn_sontagPhi {σ : ℝ → ℝ} (hσ : IsClassKInf σ) :
    StrictMonoOn (sontagPhi σ) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hpos : 0 < ∫ s in r₁..r₂, (σ s)⁻¹ :=
    intervalIntegral.integral_pos hlt
      ((continuousOn_inv_sigma_Ioi hσ).mono fun _ (hs : _ ∈ Icc r₁ r₂) ↦ lt_of_lt_of_le hr₁ hs.1)
      (fun _ (hs : _ ∈ Ioc r₁ r₂) ↦
        inv_nonneg.mpr (hσ.isClassK.pos (lt_of_lt_of_le hr₁ hs.1.le)).le)
      ⟨r₁, ⟨le_rfl, hlt.le⟩, inv_pos.mpr (hσ.isClassK.pos hr₁)⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_sigma hσ zero_lt_one hr₁)
    (intervalIntegrable_inv_sigma hσ hr₁ hr₂)
  change sontagPhi σ r₁ + ∫ s in r₁..r₂, (σ s)⁻¹ = sontagPhi σ r₂ at hadj
  linarith

private lemma integral_inv_eq_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in a..b, s⁻¹ = Real.log b - Real.log a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ (hs : _ ∈ uIcc a b) ↦ Real.hasDerivAt_log (lt_of_lt_of_le (lt_min ha hb) hs.1).ne')
    (intervalIntegrable_inv_pos ha hb)

private lemma tendsto_sontagPhi_atTop {σ : ℝ → ℝ} (hσ : IsClassKInf σ)
    (hsub : ∀ s ≥ 0, σ s ≤ s) : Tendsto (sontagPhi σ) atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop B,
    eventually_ge_atTop (1 : ℝ)] with r hlog hr1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hlog_eq : ∫ s in (1 : ℝ)..r, s⁻¹ = Real.log r := by
    simpa only [Real.log_one, sub_zero] using integral_inv_eq_log_sub zero_lt_one hr_pos
  have hle : ∫ s in (1 : ℝ)..r, s⁻¹ ≤ sontagPhi σ r :=
    intervalIntegral.integral_mono_on hr1 (intervalIntegrable_inv_pos zero_lt_one hr_pos)
      (intervalIntegrable_inv_sigma hσ zero_lt_one hr_pos)
      fun s (hs : s ∈ Icc 1 r) ↦ inv_anti₀ (hσ.isClassK.pos (lt_of_lt_of_le zero_lt_one hs.1))
        (hsub s (zero_le_one.trans hs.1))
  linarith

private lemma tendsto_sontagPhi_nhdsGT_zero {σ : ℝ → ℝ} (hσ : IsClassKInf σ)
    (hsub : ∀ s ≥ 0, σ s ≤ s) : Tendsto (sontagPhi σ) (𝓝[>] 0) atBot := by
  refine Filter.tendsto_atBot.mpr fun B ↦ ?_
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot B,
    Ioo_mem_nhdsGT zero_lt_one] with r hlog ⟨hr0, hr1⟩
  have hlog_eq : ∫ s in r..(1 : ℝ), s⁻¹ = -Real.log r := by
    simpa only [Real.log_one, zero_sub] using integral_inv_eq_log_sub hr0 zero_lt_one
  have hge : ∫ s in r..(1 : ℝ), s⁻¹ ≤ ∫ s in r..(1 : ℝ), (σ s)⁻¹ :=
    intervalIntegral.integral_mono_on hr1.le (intervalIntegrable_inv_pos hr0 zero_lt_one)
      (intervalIntegrable_inv_sigma hσ hr0 zero_lt_one)
      fun s (hs : s ∈ Icc r 1) ↦ inv_anti₀ (hσ.isClassK.pos (lt_of_lt_of_le hr0 hs.1))
        (hsub s (hr0.le.trans hs.1))
  have hsymm : sontagPhi σ r = - ∫ s in r..(1 : ℝ), (σ s)⁻¹ := by
    rw [sontagPhi_def, intervalIntegral.integral_symm]
  linarith

private lemma exists_pos_sontagPhi_eq {σ : ℝ → ℝ} (hσ : IsClassKInf σ)
    (hsub : ∀ s ≥ 0, σ s ≤ s) (u : ℝ) : ∃ r > (0 : ℝ), sontagPhi σ r = u := by
  have hev := (tendsto_sontagPhi_nhdsGT_zero hσ hsub).eventually_le_atBot u
  obtain ⟨a, hau, ha_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_sontagPhi_atTop hσ hsub).eventually_ge_atTop u)
  let b : ℝ := max a R₀
  have hcont : ContinuousOn (sontagPhi σ) (Icc a b) := fun x hx ↦
    (hasDerivAt_sontagPhi hσ (lt_of_lt_of_le ha_pos hx.1)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hru⟩ := intermediate_value_Icc (le_max_left a R₀) hcont
    ⟨hau, hR₀ b (le_max_right a R₀)⟩
  exact ⟨r, lt_of_lt_of_le ha_pos hr.1, hru⟩

private lemma sontagPsi_sontagPhi {σ : ℝ → ℝ} (hσ : IsClassKInf σ) {r : ℝ} (hr : 0 < r) :
    sontagPsi σ (sontagPhi σ r) = r := by
  rw [sontagPsi_def]
  exact IsGreatest.csSup_eq ⟨⟨hr, le_rfl⟩, fun z hz ↦ by_contra fun hnot ↦
    not_lt_of_ge hz.2 (strictMonoOn_sontagPhi hσ hr hz.1 (not_le.mp hnot))⟩

private lemma sontagPsi_pos_and_apply {σ : ℝ → ℝ} (hσ : IsClassKInf σ)
    (hsub : ∀ s ≥ 0, σ s ≤ s) (u : ℝ) :
    0 < sontagPsi σ u ∧ sontagPhi σ (sontagPsi σ u) = u := by
  obtain ⟨r, hr, rfl⟩ := exists_pos_sontagPhi_eq hσ hsub u
  rw [sontagPsi_sontagPhi hσ hr]
  exact ⟨hr, rfl⟩

private lemma strictMono_sontagPsi {σ : ℝ → ℝ} (hσ : IsClassKInf σ)
    (hsub : ∀ s ≥ 0, σ s ≤ s) : StrictMono (sontagPsi σ) := fun u₁ u₂ hlt ↦ by
  obtain ⟨h₁, heq₁⟩ := sontagPsi_pos_and_apply hσ hsub u₁
  obtain ⟨h₂, heq₂⟩ := sontagPsi_pos_and_apply hσ hsub u₂
  by_contra hnot
  linarith [(strictMonoOn_sontagPhi hσ).monotoneOn h₂ h₁ (not_lt.mp hnot)]

private lemma tendsto_sontagPsi_atBot {σ : ℝ → ℝ} (hσ : IsClassKInf σ)
    (hsub : ∀ s ≥ 0, σ s ≤ s) : Tendsto (sontagPsi σ) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_le_atBot (sontagPhi σ (ε / 2))] with u hu
  have hpos : 0 < sontagPsi σ u := (sontagPsi_pos_and_apply hσ hsub u).1
  have hle : sontagPsi σ u ≤ ε / 2 := by
    simpa only [sontagPsi_sontagPhi hσ (half_pos hε)] using
      (strictMono_sontagPsi hσ hsub).monotone hu
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith

private lemma continuous_sontagPsi {σ : ℝ → ℝ} (hσ : IsClassKInf σ)
    (hsub : ∀ s ≥ 0, σ s ≤ s) : Continuous (sontagPsi σ) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨hr₀_pos, heq₀⟩ := sontagPsi_pos_and_apply hσ hsub u₀
  have hr₁_pos : 0 < max (sontagPsi σ u₀ / 2) (sontagPsi σ u₀ - ε / 2) :=
    lt_of_lt_of_le (half_pos hr₀_pos) (le_max_left _ _)
  have hr₁_lt : max (sontagPsi σ u₀ / 2) (sontagPsi σ u₀ - ε / 2) < sontagPsi σ u₀ :=
    max_lt (half_lt_self hr₀_pos) (by linarith)
  have hr₂_pos : 0 < sontagPsi σ u₀ + ε / 2 := by linarith
  have hφ₁_lt : sontagPhi σ (max (sontagPsi σ u₀ / 2) (sontagPsi σ u₀ - ε / 2)) < u₀ :=
    lt_of_lt_of_eq (strictMonoOn_sontagPhi hσ hr₁_pos hr₀_pos hr₁_lt) heq₀
  have hφ₂_gt : u₀ < sontagPhi σ (sontagPsi σ u₀ + ε / 2) :=
    lt_of_eq_of_lt heq₀.symm (strictMonoOn_sontagPhi hσ hr₀_pos hr₂_pos (by linarith))
  refine ⟨min (u₀ - sontagPhi σ (max (sontagPsi σ u₀ / 2) (sontagPsi σ u₀ - ε / 2)))
    (sontagPhi σ (sontagPsi σ u₀ + ε / 2) - u₀),
    lt_min (sub_pos.mpr hφ₁_lt) (sub_pos.mpr hφ₂_gt), fun u hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hu_lo : sontagPhi σ (max (sontagPsi σ u₀ / 2) (sontagPsi σ u₀ - ε / 2)) < u := by
    linarith [(abs_lt.mp hdist).1,
      min_le_left (u₀ - sontagPhi σ (max (sontagPsi σ u₀ / 2) (sontagPsi σ u₀ - ε / 2)))
        (sontagPhi σ (sontagPsi σ u₀ + ε / 2) - u₀)]
  have hu_hi : u < sontagPhi σ (sontagPsi σ u₀ + ε / 2) := by
    linarith [(abs_lt.mp hdist).2,
      min_le_right (u₀ - sontagPhi σ (max (sontagPsi σ u₀ / 2) (sontagPsi σ u₀ - ε / 2)))
        (sontagPhi σ (sontagPsi σ u₀ + ε / 2) - u₀)]
  have hψ_lo : max (sontagPsi σ u₀ / 2) (sontagPsi σ u₀ - ε / 2) < sontagPsi σ u := by
    simpa only [sontagPsi_sontagPhi hσ hr₁_pos] using strictMono_sontagPsi hσ hsub hu_lo
  have hψ_hi : sontagPsi σ u < sontagPsi σ u₀ + ε / 2 := by
    simpa only [sontagPsi_sontagPhi hσ hr₂_pos] using strictMono_sontagPsi hσ hsub hu_hi
  exact abs_lt.mpr ⟨by linarith [le_max_right (sontagPsi σ u₀ / 2) (sontagPsi σ u₀ - ε / 2)],
    by linarith⟩

/-- At `t = 0`, `ODE.sontagKL σ r 0 = r` for every `0 ≤ r` when `σ` is a sublinear
$\mathcal{K}_\infty$ rate. -/
theorem sontagKL_zero_right {σ : ℝ → ℝ} (hσ : IsClassKInf σ) {r : ℝ} (hr : 0 ≤ r) :
    sontagKL σ r 0 = r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [sontagKL_def]
  · simp [sontagKL_def, hpos, sontagPsi_sontagPhi hσ hpos]

/-- For every sublinear `σ` in class $\mathcal{K}_\infty$ (`∀ s ≥ 0, σ s ≤ s`), `ODE.sontagKL σ`
belongs to class $\mathcal{KL}$. -/
theorem isClassKL_sontagKL {σ : ℝ → ℝ} (hσ : IsClassKInf σ) (hsub : ∀ s ≥ 0, σ s ≤ s) :
    IsClassKL (sontagKL σ) := by
  have hψ_cont := continuous_sontagPsi hσ hsub
  have hψ_mono := strictMono_sontagPsi hσ hsub
  have hψ_bot := tendsto_sontagPsi_atBot hσ hsub
  refine isClassKL_iff.mpr ⟨fun t _ ↦ ⟨?_, by simp [sontagKL_def], ?_⟩, fun r hr ↦ ⟨?_, ?_⟩⟩
  · intro r₀ hr₀
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hr₀) with rfl | hr₀_pos
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
        show sontagKL σ 0 t = 0 by simp [sontagKL_def]]
      have hlim : Tendsto (fun r ↦ sontagPsi σ (sontagPhi σ r - max t 0)) (𝓝[>] 0) (𝓝 0) :=
        hψ_bot.comp ((tendsto_sontagPhi_nhdsGT_zero hσ hsub).atBot_add tendsto_const_nhds)
      exact hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ by
        dsimp only; rw [sontagKL_def, ite_eq_left hr])
    · have hcont_at : ContinuousAt (fun r ↦ sontagPsi σ (sontagPhi σ r - max t 0)) r₀ :=
        hψ_cont.continuousAt.comp ((hasDerivAt_sontagPhi hσ hr₀_pos).continuousAt.sub
          continuousAt_const)
      exact (hcont_at.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hr₀_pos) fun r (hr : 0 < r) ↦ by
          simp [sontagKL_def, hr])).continuousWithinAt
  · intro r₁ hr₁ r₂ _ hlt
    have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁ hlt
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hr₁) with rfl | hr₁_pos
    · simp only [sontagKL_def, lt_irrefl, ↓reduceIte, ite_eq_left hr₂_pos]
      exact (sontagPsi_pos_and_apply hσ hsub _).1
    · simp only [sontagKL_def, ite_eq_left hr₁_pos, ite_eq_left hr₂_pos]
      exact hψ_mono (sub_lt_sub_right (strictMonoOn_sontagPhi hσ hr₁_pos hr₂_pos hlt) _)
  · intro t₁ ht₁ t₂ ht₂ hle
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp [sontagKL_def]
    · simp only [sontagKL_def, ite_eq_left hr_pos, max_eq_left (Set.mem_Ici.mp ht₁),
        max_eq_left (Set.mem_Ici.mp ht₂)]
      exact hψ_mono.monotone (sub_le_sub_left hle _)
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp [sontagKL_def]
    · have hlim_bot : Tendsto (fun t : ℝ ↦ sontagPhi σ r - max t 0) atTop atBot := by
        refine Filter.tendsto_atBot.mpr fun B ↦ ?_
        filter_upwards [eventually_ge_atTop (max 0 (sontagPhi σ r - B))] with t ht
        rw [max_eq_left ((le_max_left 0 _).trans ht)]
        linarith [le_max_right (0 : ℝ) (sontagPhi σ r - B)]
      simpa only [Function.comp_def, sontagKL_def, ite_eq_left hr_pos] using
        hψ_bot.comp hlim_bot

private lemma forall_gt_of_ae_deriv_le {σ w g : ℝ → ℝ} {T c t : ℝ}
    (hσ : IsClassKInf σ) (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hg_int : IntervalIntegrable g volume 0 T)
    (hw_rep : ∀ τ ∈ Set.Icc 0 T, w τ = w 0 + ∫ s in (0 : ℝ)..τ, g s)
    (hdiss : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), c ≤ w s → g s ≤ -σ (w s))
    (ht : t ∈ Set.Icc 0 T) (hwt_gt : c < w t) :
    ∀ s ∈ Set.Icc 0 t, c < w s := by
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    IsAbsolutelyContinuousOn.continuousOn hT (isAbsolutelyContinuousOn_iff.mpr ⟨g, hg_int, hw_rep⟩)
  by_contra hnot
  push Not at hnot
  obtain ⟨s₀, hs₀_mem, hs₀_le⟩ := hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 t | w s ≤ c}
  have hS_closed : IsClosed S :=
    (hw_cont.mono (Set.Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem ⟨s₀, hs₀_mem, hs₀_le⟩ hS_bdd
  have ht₁_lt : t₁ < t := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by linarith [heq ▸ ht₁_mem.2]
  have hgt_after : ∀ s ∈ Set.Ioc t₁ t, c < w s := fun s hs ↦ by_contra fun hle ↦
    not_le_of_gt hs.1 (le_csSup hS_bdd ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have hwt_le_tau : ∀ τ ∈ Set.Ioo t₁ t, w t ≤ w τ := fun τ hτ ↦ by
    have hτT : τ ∈ Set.Icc 0 T := ⟨ht₁_mem.1.1.trans hτ.1.le, hτ.2.le.trans ht.2⟩
    have hg_0τ : IntervalIntegrable g volume 0 τ :=
      hg_int.mono_set (by
        rw [uIcc_of_le hτT.1, uIcc_of_le hT]; exact Set.Icc_subset_Icc_right hτT.2)
    have hg_τt : IntervalIntegrable g volume τ t :=
      hg_int.mono_set (by
        rw [uIcc_of_le hτ.2.le, uIcc_of_le hT]; exact Set.Icc_subset_Icc hτT.1 ht.2)
    have hdiff_eq : w t - w τ = ∫ s in τ..t, g s := by
      rw [hw_rep t ht, hw_rep τ hτT, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals hg_0τ hg_τt, add_sub_cancel_left]
    have hint_nonpos : ∫ s in τ..t, g s ≤ ∫ _ in τ..t, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_ae_restrict hτ.2.le hg_τt intervalIntegrable_const ?_
      have hdiss_sub : ∀ᵐ s ∂(volume.restrict (Set.Icc τ t)), c ≤ w s → g s ≤ -σ (w s) :=
        ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc hτT.1 ht.2) hdiss
      filter_upwards [hdiss_sub, ae_restrict_mem measurableSet_Icc] with s hs hsmem
      have hw_gt : c < w s := hgt_after s ⟨lt_of_lt_of_le hτ.1 hsmem.1, hsmem.2⟩
      exact (hs hw_gt.le).trans (neg_nonpos.mpr (hσ.isClassK.nonneg (hc.trans hw_gt.le)))
    rw [intervalIntegral.integral_zero] at hint_nonpos
    linarith
  have hne_nhds : (𝓝[Set.Ioo t₁ t] t₁).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht₁_lt.ne]
    exact ⟨le_rfl, ht₁_lt.le⟩
  have hlim_wt₁ : Tendsto w (𝓝[Set.Ioo t₁ t] t₁) (𝓝 (w t₁)) :=
    (hw_cont t₁ ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht.2⟩).tendsto.mono_left
      (nhdsWithin_mono t₁ fun s hs ↦ ⟨ht₁_mem.1.1.trans hs.1.le, hs.2.le.trans ht.2⟩)
  linarith [ht₁_mem.2,
    ge_of_tendsto hlim_wt₁ (eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ hwt_le_tau τ hτ)]

/-- **Scalar threshold trajectory comparison bound**: if a nonnegative curve `w` on `[0, T]` has
essentially bounded integrable velocity `g` satisfying `c ≤ w s → g s ≤ -σ (w s)` almost everywhere
on `[0, T]` for `0 ≤ c` and sublinear `σ ∈ K_∞`, then `w t ≤ max (sontagKL σ (w 0) t) c` for all
`t ∈ Set.Icc 0 T`. -/
theorem le_max_sontagKL_of_ae_deriv_le {σ w g : ℝ → ℝ} {T c : ℝ}
    (hσ : IsClassKInf σ) (hsub : ∀ s ≥ 0, σ s ≤ s) (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hg_int : IntervalIntegrable g volume 0 T)
    (hg_bdd : ∃ K : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ‖g s‖ ≤ K)
    (hw_rep : ∀ t ∈ Set.Icc 0 T, w t = w 0 + ∫ s in (0 : ℝ)..t, g s)
    (hw_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ w t)
    (hdiss : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), c ≤ w s → g s ≤ -σ (w s))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    w t ≤ max (sontagKL σ (w 0) t) c := by
  by_cases hwt_le : w t ≤ c
  · exact hwt_le.trans (le_max_right _ _)
  push Not at hwt_le
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [sontagKL_zero_right hσ (hw_nn 0 ⟨le_rfl, hT⟩)]
    exact le_max_left _ _
  have hall_gt : ∀ s ∈ Set.Icc 0 t, c < w s :=
    forall_gt_of_ae_deriv_le hσ hT hc hg_int hw_rep hdiss ht hwt_le
  have hw_pos : ∀ s ∈ Set.Icc 0 t, 0 < w s := fun s hs ↦ lt_of_le_of_lt hc (hall_gt s hs)
  have hw_cont_t : ContinuousOn w (Set.Icc 0 t) :=
    (IsAbsolutelyContinuousOn.continuousOn hT
      (isAbsolutelyContinuousOn_iff.mpr ⟨g, hg_int, hw_rep⟩)).mono (Set.Icc_subset_Icc_right ht.2)
  obtain ⟨s_min, hs_min, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, ht_pos.le⟩ hw_cont_t
  obtain ⟨s_max, hs_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht_pos.le⟩ hw_cont_t
  let m : ℝ := w s_min
  let W : ℝ := w s_max
  have hm_pos : 0 < m := hw_pos s_min hs_min
  have hσm_pos : 0 < σ m := hσ.isClassK.pos hm_pos
  have hΦ_lip : LipschitzOnWith ⟨(σ m)⁻¹, inv_nonneg.mpr hσm_pos.le⟩ (sontagPhi σ)
      (Set.Icc m W) := by
    refine (convex_Icc m W).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun r hr ↦ (hasDerivAt_sontagPhi hσ (lt_of_lt_of_le hm_pos hr.1)).hasDerivWithinAt)
      fun r hr ↦ ?_
    change ‖(σ r)⁻¹‖ ≤ (σ m)⁻¹
    have hσr_pos : 0 < σ r := hσ.isClassK.pos (lt_of_lt_of_le hm_pos hr.1)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hσr_pos.le)]
    exact inv_anti₀ hσm_pos (hσ.isClassK.monotoneOn hm_pos.le (hm_pos.le.trans hr.1) hr.1)
  obtain ⟨K, hK⟩ := hg_bdd
  let Knn : ℝ≥0 := ⟨max 0 K, le_max_left 0 K⟩
  have hg_int_t : IntervalIntegrable g volume 0 t :=
    hg_int.mono_set (by
      rw [uIcc_of_le ht_pos.le, uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2)
  have hw_lip : LipschitzOnWith Knn w (Set.Icc 0 t) :=
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hg_int_t
      (fun τ hτ ↦ hw_rep τ ⟨hτ.1, hτ.2.trans ht.2⟩)
      ((ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hK).mono
        fun _ hs ↦ hs.trans (le_max_right 0 K))
  have hcomp_lip : LipschitzOnWith (⟨(σ m)⁻¹, inv_nonneg.mpr hσm_pos.le⟩ * Knn)
      (sontagPhi σ ∘ w) (uIcc 0 t) := by
    rw [uIcc_of_le ht_pos.le]
    exact hΦ_lip.comp hw_lip fun s hs ↦ ⟨hmin hs, hmax hs⟩
  have hcomp_ac : AbsolutelyContinuousOnInterval (sontagPhi σ ∘ w) 0 t :=
    hcomp_lip.absolutelyContinuousOnInterval
  have hftc := hcomp_ac.integral_deriv_eq_sub
  simp only [Function.comp_apply] at hftc
  have hae_Icc : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)),
      deriv (sontagPhi σ ∘ w) s ≤ -1 := by
    have hdiss_t : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), c ≤ w s → g s ≤ -σ (w s) :=
      ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hdiss
    filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt ht_pos.le hg_int_t
      (fun τ hτ ↦ hw_rep τ ⟨hτ.1, hτ.2.trans ht.2⟩),
      hdiss_t, ae_restrict_mem measurableSet_Icc] with s hdw hds hsmem
    have hws_pos : 0 < w s := hw_pos s hsmem
    have hchain : HasDerivAt (sontagPhi σ ∘ w) ((σ (w s))⁻¹ * g s) s :=
      (hasDerivAt_sontagPhi hσ hws_pos).comp s hdw
    rw [hchain.deriv]
    have hσws_pos : 0 < σ (w s) := hσ.isClassK.pos hws_pos
    calc (σ (w s))⁻¹ * g s
        ≤ (σ (w s))⁻¹ * (-σ (w s)) :=
          mul_le_mul_of_nonneg_left (hds (hall_gt s hsmem).le) (inv_nonneg.mpr hσws_pos.le)
      _ = -1 := by rw [mul_neg, inv_mul_cancel₀ hσws_pos.ne']
  have hint_le : ∫ s in (0 : ℝ)..t, deriv (sontagPhi σ ∘ w) s ≤ ∫ _ in (0 : ℝ)..t, (-1 : ℝ) :=
    intervalIntegral.integral_mono_ae_restrict ht_pos.le hcomp_ac.intervalIntegrable_deriv
      intervalIntegrable_const hae_Icc
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_neg, mul_one] at hint_le
  have hphi_le : sontagPhi σ (w t) ≤ sontagPhi σ (w 0) - t := by linarith
  have hw0_pos : 0 < w 0 := hw_pos 0 ⟨le_rfl, ht_pos.le⟩
  have hwt_pos : 0 < w t := hw_pos t ⟨ht_pos.le, le_rfl⟩
  have hpsi_le : w t ≤ sontagKL σ (w 0) t := by
    rw [sontagKL_def, ite_eq_left hw0_pos, max_eq_left ht_pos.le]
    simpa only [sontagPsi_sontagPhi hσ hwt_pos] using
      (strictMono_sontagPsi hσ hsub).monotone hphi_le
  exact hpsi_le.trans (le_max_left _ _)

end SontagTransform

/-! ## 3. Input-to-State Stability and Sontag's Lyapunov Sufficiency Theorem -/

section InputToStateStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Input-to-State Stability (ISS)** for the perturbed autonomous differential inclusion
$\dot{x}(t) \in H(x(t)) + \overline{B}(0, \varepsilon)$: there exist comparison functions
`β` (`ODE.IsClassKL β`) and `γ` (`ODE.IsClassKInf γ`) such that every finite-horizon solution `x`
on `[0, T]` (`0 ≤ T`) for disturbance radius `0 ≤ ε` satisfies `‖x t‖ ≤ β ‖x 0‖ t + γ ε` on
`Set.Icc 0 T`. -/
def IsInputToStateStable (H : E → Set E) : Prop :=
  ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ IsClassKInf γ ∧
    ∀ ε ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E,
      IsDiffInclusionSolOn (fun z ↦ -(H z + Metric.closedBall 0 ε)) T x →
      ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ β ‖x 0‖ t + γ ε

theorem isInputToStateStable_def (H : E → Set E) :
    IsInputToStateStable H =
      (∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ IsClassKInf γ ∧
        ∀ ε ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E,
          IsDiffInclusionSolOn (fun z ↦ -(H z + Metric.closedBall 0 ε)) T x →
          ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ β ‖x 0‖ t + γ ε) := rfl

@[simp, grind =]
theorem isInputToStateStable_iff {H : E → Set E} :
    IsInputToStateStable H ↔
      ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ IsClassKInf γ ∧
        ∀ ε ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E,
          IsDiffInclusionSolOn (fun z ↦ -(H z + Metric.closedBall 0 ε)) T x →
          ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ β ‖x 0‖ t + γ ε := Iff.rfl

namespace IsInputToStateStable

variable {H : E → Set E}

/-- Canonical class-$\mathcal{KL}$ transient comparison function extracted from
`ODE.IsInputToStateStable`. -/
noncomputable def klGain (h : IsInputToStateStable H) : ℝ → ℝ → ℝ := h.choose

/-- Canonical class-$\mathcal{K}_\infty$ asymptotic disturbance gain extracted from
`ODE.IsInputToStateStable`. -/
noncomputable def inputGain (h : IsInputToStateStable H) : ℝ → ℝ := h.choose_spec.choose

/-- `ODE.IsInputToStateStable.klGain` belongs to class $\mathcal{KL}$. -/
theorem isClassKL_klGain (h : IsInputToStateStable H) : IsClassKL h.klGain :=
  h.choose_spec.choose_spec.1

/-- `ODE.IsInputToStateStable.inputGain` belongs to class $\mathcal{K}_\infty$. -/
theorem isClassKInf_inputGain (h : IsInputToStateStable H) : IsClassKInf h.inputGain :=
  h.choose_spec.choose_spec.2.1

/-- Finite-horizon ISS trajectory bound along any `ODE.IsDiffInclusionSolOn` solution of the
perturbed inclusion. -/
theorem norm_le_of_isDiffInclusionSolOn (h : IsInputToStateStable H) {ε T : ℝ}
    (hε : 0 ≤ ε) (hT : 0 ≤ T) {x : ℝ → E}
    (hx : IsDiffInclusionSolOn (fun z ↦ -(H z + Metric.closedBall 0 ε)) T x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖x t‖ ≤ h.klGain ‖x 0‖ t + h.inputGain ε :=
  h.choose_spec.choose_spec.2.2 ε hε T hT x hx t ht

/-- Global forward ISS trajectory bound along any `ODE.IsDiffInclusionSol` solution of the
perturbed inclusion on `[0, ∞)`. -/
theorem norm_le_of_isDiffInclusionSol (h : IsInputToStateStable H) {ε : ℝ} (hε : 0 ≤ ε)
    {x : ℝ → E} (hx : IsDiffInclusionSol (fun z ↦ -(H z + Metric.closedBall 0 ε)) x)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t‖ ≤ h.klGain ‖x 0‖ t + h.inputGain ε := by
  let T : ℝ := max t 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  exact h.norm_le_of_isDiffInclusionSolOn hε hT_pos.le ((isDiffInclusionSol_iff.mp hx).2 T hT_pos)
    ⟨ht, le_max_left t 1⟩

/-- Zero-input global asymptotic convergence: if `H` is input-to-state stable, every global
unperturbed solution `IsDiffInclusionSol (fun z ↦ -H z) x` converges to `0` as `t → +∞`. -/
theorem tendsto_zero_of_isDiffInclusionSol (h : IsInputToStateStable H) {x : ℝ → E}
    (hx : IsDiffInclusionSol (fun z ↦ -H z) x) :
    Tendsto x atTop (𝓝 0) := by
  have heq : (fun z : E ↦ -(H z + Metric.closedBall 0 0)) = fun z ↦ -H z := by
    ext z v; simp [Metric.closedBall_zero]
  have hx0 : IsDiffInclusionSol (fun z ↦ -(H z + Metric.closedBall 0 0)) x := heq ▸ hx
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simpa only [h.isClassKInf_inputGain.isClassK.map_zero, add_zero] using
          h.norm_le_of_isDiffInclusionSol le_rfl hx0 ht)
    (h.isClassKL_klGain.tendsto_right (norm_nonneg (x 0)))

end IsInputToStateStable

end InputToStateStability

section SontagLyapunovTheorem

/-- **Automatic strict positivity from gradient dissipation**: if `V : E → ℝ` is nonnegative and
differentiable everywhere on a complete real inner product space `E`, `H` has nonempty values, and
`⟪gradV x, ν⟫_ℝ ≤ -a ‖x‖` holds for all `x` and `ν ∈ H x` with `a ∈ K_∞`, then `0 < V x` for every
`x ≠ 0`. -/
theorem pos_of_hasGradientAt_dissipation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E → Set E} {V : E → ℝ} {gradV : E → E}
    {a : ℝ → ℝ} (hH_ne : ∀ x : E, (H x).Nonempty) (hgrad : ∀ x : E, HasGradientAt V (gradV x) x)
    (hV_nn : ∀ x : E, 0 ≤ V x) (ha : IsClassKInf a)
    (hdiss0 : ∀ x : E, ∀ ν ∈ H x, ⟪gradV x, ν⟫_ℝ ≤ -a ‖x‖)
    {x : E} (hx : x ≠ 0) :
    0 < V x := by
  by_contra hnot
  have hVx0 : V x = 0 := le_antisymm (not_lt.mp hnot) (hV_nn x)
  have hmin : IsLocalMin V x := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    change V x ≤ V y
    rw [hVx0]; exact hV_nn y
  have hfderiv0 := hmin.hasFDerivAt_eq_zero (hgrad x).hasFDerivAt
  have hgrad0 : gradV x = 0 := (InnerProductSpace.toDual ℝ E).map_eq_zero_iff.mp hfderiv0
  obtain ⟨ν, hν⟩ := hH_ne x
  have hle := hdiss0 x ν hν
  rw [hgrad0, inner_zero_left] at hle
  linarith [ha.isClassK.pos (norm_pos_iff.mpr hx)]

/-- **Sontag's ISS-Lyapunov sufficiency theorem**: on a finite-dimensional real inner product space
`E`, if `H : E → Set E` is locally bounded and nonempty-valued, and `V : E → ℝ` is continuously
differentiable (`HasGradientAt V (gradV x) x`, `Continuous gradV`), nonnegative, vanishes at `0`,
is radially unbounded (`Tendsto V (comap norm atTop) atTop`), and satisfies the dissipation
inequality `⟪gradV x, ν + u⟫_ℝ ≤ -a ‖x‖ + b ε` for all `ε ≥ 0`, `x : E`, `ν ∈ H x`, and
`u ∈ Metric.closedBall 0 ε` with `a, b ∈ K_∞`, then `H` is input-to-state stable. -/
theorem isInputToStateStable_of_lyapunov {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {H : E → Set E} {V : E → ℝ}
    {gradV : E → E} {a b : ℝ → ℝ}
    (hH_bdd : IsLocallyBoundedSetValued H) (hH_ne : ∀ x : E, (H x).Nonempty)
    (hgrad : ∀ x : E, HasGradientAt V (gradV x) x) (hgrad_cont : Continuous gradV)
    (hV_nn : ∀ x : E, 0 ≤ V x) (hV_zero : V 0 = 0)
    (hV_coercive : Tendsto V (Filter.comap norm Filter.atTop) Filter.atTop)
    (ha : IsClassKInf a) (hb : IsClassKInf b)
    (hdiss : ∀ ε ≥ (0 : ℝ), ∀ x : E, ∀ ν ∈ H x, ∀ u ∈ Metric.closedBall (0 : E) ε,
      ⟪gradV x, ν + u⟫_ℝ ≤ -a ‖x‖ + b ε) :
    IsInputToStateStable H := by
  have hV_pos : ∀ x : E, x ≠ 0 → 0 < V x := fun x hx ↦
    pos_of_hasGradientAt_dissipation hH_ne hgrad hV_nn ha
      (fun z ν hν ↦ by
        simpa only [add_zero, hb.isClassK.map_zero] using
          hdiss 0 le_rfl z ν hν 0 (mem_closedBall_self le_rfl)) hx
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hgrad x).continuousAt
  obtain ⟨α₁, α₂, hα₁, hα₂, hα_bounds⟩ :=
    exists_isClassKInf_bounds_of_continuous_coercive hV_cont hV_nn hV_zero hV_pos hV_coercive
  let α₃ : ℝ → ℝ := a ∘ classKInfInv α₂
  have hα₃ : IsClassKInf α₃ := ha.comp (isClassKInf_classKInfInv hα₂)
  let c : ℝ → ℝ := fun ε ↦ classKInfInv α₃ (2 * b ε)
  have hc : IsClassKInf c :=
    (isClassKInf_classKInfInv hα₃).comp (hb.const_mul zero_lt_two)
  let σ : ℝ → ℝ := fun s ↦ min ((1 / 2 : ℝ) * α₃ s) s
  have hσ : IsClassKInf σ := (hα₃.const_mul (by norm_num)).min isClassKInf_id
  have hσ_sub : ∀ s ≥ 0, σ s ≤ s := fun s _ ↦ min_le_right _ _
  let β_w : ℝ → ℝ → ℝ := sontagKL σ
  have hβ_w : IsClassKL β_w := isClassKL_sontagKL hσ hσ_sub
  let β : ℝ → ℝ → ℝ := fun r t ↦ classKInfInv α₁ (β_w (α₂ r) t)
  let γ : ℝ → ℝ := fun ε ↦ classKInfInv α₁ (c ε)
  have hβ : IsClassKL β :=
    IsClassKL.comp_outer (isClassKInf_classKInfInv hα₁).isClassK (hβ_w.comp_left hα₂.isClassK)
  have hγ : IsClassKInf γ := (isClassKInf_classKInfInv hα₁).comp hc
  refine isInputToStateStable_iff.mpr ⟨β, γ, hβ, hγ, fun ε hε T hT x hx t ht ↦ ?_⟩
  have hVxt_le : V (x t) ≤ max (β_w (V (x 0)) t) (c ε) := by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      dsimp only [β_w]
      rw [ht0, sontagKL_zero_right hσ (hV_nn (x 0))]
      exact le_max_left _ _
    · obtain ⟨v, hv_int, hx_rep, hv_ae⟩ := isDiffInclusionSolOn_iff.mp hx
      have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
        IsAbsolutelyContinuousOn.continuousOn hT
          (isAbsolutelyContinuousOn_iff.mpr ⟨v, hv_int, hx_rep⟩)
      obtain ⟨M, _, hM_bound⟩ :=
        hH_bdd.exists_bound_on_isCompact (isCompact_Icc.image_of_continuousOn hx_cont)
      have hv_mem : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
          v s ∈ H (x s) + Metric.closedBall (0 : E) ε :=
        hv_ae.mono fun s hs ↦ by simpa only [Set.mem_neg, neg_neg] using hs
      have hv_bdd : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ‖v s‖ ≤ M + ε := by
        filter_upwards [hv_mem, ae_restrict_mem measurableSet_Icc] with s hs hsmem
        obtain ⟨ν, hν, u, hu, hνu⟩ := Set.mem_add.mp hs
        have hν_norm : ‖ν‖ ≤ M := hM_bound (x s) (Set.mem_image_of_mem x hsmem) ν hν
        have hu_norm : ‖u‖ ≤ ε := by simpa [mem_closedBall, dist_zero_right] using hu
        rw [← hνu]
        exact (norm_add_le ν u).trans (add_le_add hν_norm hu_norm)
      have hcons := isConservativeField_of_hasGradientAt hgrad hgrad_cont
      obtain ⟨hg_int, hw_rep⟩ := hcons.integral_eq_sub hT_pos ⟨M + ε, hv_bdd⟩ hv_int hx_rep
        (Eventually.of_forall fun s ↦ Set.mem_singleton (gradV (x s)))
      obtain ⟨G, hG⟩ := (isCompact_iff_isCompact_univ.mp isCompact_Icc).exists_bound_of_continuousOn
        (f := fun s : Set.Icc (0 : ℝ) T ↦ gradV (x s))
        (continuousOn_iff_continuous_domRestrict.mp
          (hgrad_cont.comp_continuousOn hx_cont)).continuousOn
      have hg_bdd : ∃ K : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
          ‖⟪gradV (x s), v s⟫_ℝ‖ ≤ K := by
        refine ⟨max 0 G * (M + ε), ?_⟩
        filter_upwards [hv_bdd, ae_restrict_mem measurableSet_Icc] with s hvs hsmem
        have hgs : ‖gradV (x s)‖ ≤ max 0 G := (hG ⟨s, hsmem⟩ trivial).trans (le_max_right 0 G)
        exact (norm_inner_le_norm (gradV (x s)) (v s)).trans
          (mul_le_mul hgs hvs (norm_nonneg _) (le_max_left 0 G))
      have hdiss_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
          c ε ≤ V (x s) → ⟪gradV (x s), v s⟫_ℝ ≤ -σ (V (x s)) := by
        filter_upwards [hv_mem] with s hs hc_le
        obtain ⟨ν, hν, u, hu, hνu⟩ := Set.mem_add.mp hs
        have hinv_le : classKInfInv α₂ (V (x s)) ≤ ‖x s‖ :=
          (classKInfInv_le_iff hα₂ (hV_nn (x s)) (norm_nonneg (x s))).mpr (hα_bounds (x s)).2
        have ha_ge : α₃ (V (x s)) ≤ a ‖x s‖ :=
          ha.isClassK.monotoneOn (classKInfInv_nonneg hα₂ (V (x s))) (norm_nonneg (x s)) hinv_le
        have hb_le : 2 * b ε ≤ α₃ (V (x s)) :=
          (classKInfInv_le_iff hα₃ (mul_nonneg zero_le_two (hb.isClassK.nonneg hε))
            (hV_nn (x s))).mp hc_le
        have hσ_le : σ (V (x s)) ≤ (1 / 2 : ℝ) * α₃ (V (x s)) := min_le_left _ _
        rw [← hνu]
        linarith [hdiss ε hε (x s) ν hν u hu]
      exact le_max_sontagKL_of_ae_deriv_le hσ hσ_sub hT (hc.isClassK.nonneg hε) hg_int hg_bdd
        hw_rep (fun s _ ↦ hV_nn (x s)) hdiss_ae ht
  have hβ_mono : β_w (V (x 0)) t ≤ β_w (α₂ ‖x 0‖) t :=
    (hβ_w.isClassK_left ht.1).monotoneOn (hV_nn (x 0))
      (hα₂.isClassK.nonneg (norm_nonneg (x 0))) (hα_bounds (x 0)).2
  have hα₁_le : α₁ ‖x t‖ ≤ max (β_w (α₂ ‖x 0‖) t) (c ε) :=
    (hα_bounds (x t)).1.trans (hVxt_le.trans (max_le_max_right (c ε) hβ_mono))
  have hm₂_nn : 0 ≤ c ε := hc.isClassK.nonneg hε
  have hxt_le_inv : ‖x t‖ ≤ classKInfInv α₁ (max (β_w (α₂ ‖x 0‖) t) (c ε)) :=
    (le_classKInfInv_iff hα₁ (norm_nonneg (x t)) (le_trans hm₂_nn (le_max_right _ _))).mpr hα₁_le
  rcases le_total (β_w (α₂ ‖x 0‖) t) (c ε) with hle | hge
  · rw [max_eq_right hle] at hxt_le_inv
    exact hxt_le_inv.trans (by
      dsimp only [β, γ]; linarith [classKInfInv_nonneg hα₁ (β_w (α₂ ‖x 0‖) t)])
  · rw [max_eq_left hge] at hxt_le_inv
    exact hxt_le_inv.trans (by dsimp only [β, γ]; linarith [classKInfInv_nonneg hα₁ (c ε)])

end SontagLyapunovTheorem

/-! ## 4. Concrete Active and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- On any finite-dimensional real inner product space `E`, the linear contraction map
`H x = {-x}` is input-to-state stable. -/
theorem isInputToStateStable_neg_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsInputToStateStable (fun x : E ↦ {-x}) := by
  have hgrad : ∀ x : E, HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := fun x ↦
    hasGradientAt_iff_hasFDerivAt.mpr
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
        (by ext v; simp))
  have hcoercive : Tendsto (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (Filter.comap norm Filter.atTop) Filter.atTop :=
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (tendsto_pow_atTop two_ne_zero)).comp tendsto_comap
  refine isInputToStateStable_of_lyapunov
    (V := fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (gradV := id)
    (a := fun r ↦ (1 / 2 : ℝ) * r ^ 2) (b := fun r ↦ (1 / 2 : ℝ) * r ^ 2)
    (isMarchaudMap_singleton_of_continuous continuous_neg).isLocallyBounded
    (fun x ↦ Set.singleton_nonempty (-x)) hgrad continuous_id (fun _ ↦ by positivity) (by simp)
    hcoercive ((isClassKInf_pow two_ne_zero).const_mul (by norm_num))
    ((isClassKInf_pow two_ne_zero).const_mul (by norm_num)) ?_
  intro ε hε x ν hν u hu
  rw [Set.mem_singleton_iff] at hν; subst hν
  have hu_norm : ‖u‖ ≤ ε := by simpa [mem_closedBall, dist_zero_right] using hu
  have hxu : ⟪x, u⟫_ℝ ≤ ‖x‖ * ε :=
    (real_inner_le_norm x u).trans (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg x))
  rw [id_eq, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (‖x‖ - ε)]

/-- Concrete planar active witness: `H x = {-x}` on `EuclideanSpace ℝ (Fin 2)` satisfies
`ODE.IsInputToStateStable`. -/
theorem isInputToStateStable_neg_singleton_fin_two :
    IsInputToStateStable (fun x : EuclideanSpace ℝ (Fin 2) ↦ {-x}) :=
  isInputToStateStable_neg_singleton

/-- Concrete planar instability witness: `H x = {x}` on `EuclideanSpace ℝ (Fin 2)` (linear
expansion $\dot{x} = x + u$) fails `ODE.IsInputToStateStable`. -/
theorem not_isInputToStateStable_singleton_id_fin_two :
    ¬ IsInputToStateStable (fun x : EuclideanSpace ℝ (Fin 2) ↦ {x}) := by
  intro hISS
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := isInputToStateStable_iff.mp hISS
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp t • e₀
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (hβ.tendsto_right zero_le_one) 1 zero_lt_one
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right T₀ 0
  have hsol : IsDiffInclusionSolOn
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ -({z} + Metric.closedBall 0 0)) T x := by
    refine isDiffInclusionSolOn_iff.mpr
      ⟨x, (Real.continuous_exp.smul continuous_const).intervalIntegrable 0 T, fun t _ ↦ ?_,
        Eventually.of_forall fun s ↦ ?_⟩
    · dsimp only [x]
      rw [Real.exp_zero, one_smul, intervalIntegral.integral_smul_const, integral_exp,
        Real.exp_zero, sub_smul, one_smul, add_sub_cancel]
    · rw [Set.mem_neg, neg_neg]
      exact ⟨x s, Set.mem_singleton _, 0, mem_closedBall_self le_rfl, add_zero _⟩
  have hle := hbound 0 le_rfl T hT_nn x hsol T ⟨hT_nn, le_rfl⟩
  have hx0_norm : ‖x 0‖ = 1 := by simp [x, he₀_norm]
  have hxT_norm : ‖x T‖ = Real.exp T := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos T).le, he₀_norm, mul_one]
  rw [hx0_norm, hxT_norm, hγ.isClassK.map_zero, add_zero] at hle
  have hβ_lt : β 1 T < 1 := by
    have hdist := hT₀ T (le_max_left T₀ 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg zero_le_one hT_nn)] at hdist
    exact hdist
  linarith [Real.one_le_exp hT_nn]

/-- Non-coercive positive-definite planar $C^1$ storage function
$V(x_0, x_1) = \frac{x_0^2}{1 + x_0^2} + 16 x_1^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonCoerciveLyapunov (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 / (1 + (x 0) ^ 2) + 16 * (x 1) ^ 2

theorem nonCoerciveLyapunov_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonCoerciveLyapunov x = (x 0) ^ 2 / (1 + (x 0) ^ 2) + 16 * (x 1) ^ 2 := rfl

@[simp, grind =]
theorem nonCoerciveLyapunov_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonCoerciveLyapunov x = (x 0) ^ 2 / (1 + (x 0) ^ 2) + 16 * (x 1) ^ 2 := rfl

/-- Planar polynomial vector field
$f(x_0, x_1) = \bigl(\frac{1}{4} x_0 (1 + x_0^4)(x_0 x_1^2 - 3), -\frac{1}{8} x_1 (1 + x_0^4)\bigr)$
witnessing finite-time blowup despite global $\mathcal{K}_\infty$ dissipation of
`ODE.nonCoerciveLyapunov`. -/
noncomputable def nonCoerciveField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 4 : ℝ) * x 0 * (1 + (x 0) ^ 4) * (x 0 * (x 1) ^ 2 - 3)) •
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (-(1 / 8 : ℝ) * x 1 * (1 + (x 0) ^ 4)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

theorem nonCoerciveField_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonCoerciveField x =
      ((1 / 4 : ℝ) * x 0 * (1 + (x 0) ^ 4) * (x 0 * (x 1) ^ 2 - 3)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (-(1 / 8 : ℝ) * x 1 * (1 + (x 0) ^ 4)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

private lemma hasGradientAt_nonCoerciveLyapunov (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt nonCoerciveLyapunov
      (((2 * x 0) / (1 + (x 0) ^ 2) ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (32 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
  let p₀ := EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)
  let p₁ := EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)
  have hd₀ : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (1 + s ^ 2))
      ((2 * p₀ x) / (1 + (p₀ x) ^ 2) ^ 2) (p₀ x) := by
    have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * p₀ x) (p₀ x) := by
      simpa using (hasDerivAt_pow 2 (p₀ x))
    exact (hnum.div (hnum.const_add 1) (by positivity)).congr_deriv (by ring)
  have hd₁ : HasDerivAt (fun s : ℝ ↦ 16 * s ^ 2) (32 * p₁ x) (p₁ x) := by
    have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * p₁ x) (p₁ x) := by
      simpa using (hasDerivAt_pow 2 (p₁ x))
    exact (hnum.const_mul (16 : ℝ)).congr_deriv (by ring)
  have hfderiv : HasFDerivAt nonCoerciveLyapunov
      (((2 * p₀ x) / (1 + (p₀ x) ^ 2) ^ 2) • p₀ + (32 * p₁ x) • p₁) x :=
    (hd₀.comp_hasFDerivAt x p₀.hasFDerivAt).add (hd₁.comp_hasFDerivAt x p₁.hasFDerivAt)
  rw [hasGradientAt_iff_hasFDerivAt]; refine hfderiv.congr_fderiv ?_; ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
    inner_add_left, real_inner_smul_left]
  have h0 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), v⟫_ℝ = p₀ v := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₀]
  have h1 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), v⟫_ℝ = p₁ v := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₁]
  rw [h0, h1, smul_eq_mul, smul_eq_mul]; rfl

private lemma pos_nonCoerciveLyapunov {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < nonCoerciveLyapunov x := by
  by_contra hnot
  have hle : nonCoerciveLyapunov x ≤ 0 := not_lt.mp hnot
  have h0_nn : 0 ≤ (x 0) ^ 2 / (1 + (x 0) ^ 2) := by positivity
  have h1_nn : 0 ≤ 16 * (x 1) ^ 2 := by positivity
  rw [nonCoerciveLyapunov_apply] at hle
  have hx1_sq : (x 1) ^ 2 = 0 := by linarith
  have hx0_div : (x 0) ^ 2 / (1 + (x 0) ^ 2) = 0 := by linarith
  have hx0 : x 0 = 0 :=
    sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hx0_div).resolve_right (by positivity))
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp hx1_sq
  exact hx (by ext i; fin_cases i <;> [exact hx0; exact hx1])

/-- **Sharpness of radial coercivity in `ODE.exists_isClassKInf_bounds_of_continuous_coercive`**:
`ODE.nonCoerciveLyapunov` on `EuclideanSpace ℝ (Fin 2)` is continuous, nonnegative, vanishes at
`0`, and is strictly positive away from `0`, yet admits no class-$\mathcal{K}_\infty$ lower bound.
-/
theorem not_exists_isClassKInf_lower_bound_nonCoerciveLyapunov :
    Continuous nonCoerciveLyapunov ∧
      (∀ x, 0 ≤ nonCoerciveLyapunov x) ∧
      nonCoerciveLyapunov 0 = 0 ∧
      (∀ x ≠ 0, 0 < nonCoerciveLyapunov x) ∧
      ¬ ∃ α₁ : ℝ → ℝ, IsClassKInf α₁ ∧ ∀ x, α₁ ‖x‖ ≤ nonCoerciveLyapunov x := by
  refine ⟨continuous_iff_continuousAt.mpr
      fun x ↦ (hasGradientAt_nonCoerciveLyapunov x).continuousAt,
    fun x ↦ by rw [nonCoerciveLyapunov_apply]; positivity,
    by simp [nonCoerciveLyapunov_apply], fun _ hx ↦ pos_nonCoerciveLyapunov hx, ?_⟩
  rintro ⟨α₁, hα₁, hle⟩
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hα₁.tendsto_atTop.eventually_ge_atTop 2)
  let r : ℝ := max R₀ 0
  have hr_nn : 0 ≤ r := le_max_right R₀ 0
  let x : EuclideanSpace ℝ (Fin 2) := r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr_nn, PiLp.norm_single, norm_one, mul_one]
  have hVx_lt : nonCoerciveLyapunov x < 1 := by
    rw [nonCoerciveLyapunov_apply, show x 0 = r by simp [x], show x 1 = 0 by simp [x]]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hge2 : 2 ≤ α₁ r := hR₀ r (le_max_left R₀ 0)
  have hle_Vx : α₁ r ≤ nonCoerciveLyapunov x := hx_norm ▸ hle x
  linarith

/-- **Sharpness of radial coercivity in `ODE.isInputToStateStable_of_lyapunov`**: on
`EuclideanSpace ℝ (Fin 2)`, `H x = {nonCoerciveField x}` and `V = nonCoerciveLyapunov` satisfy
every hypothesis of Sontag's theorem except `Tendsto V (comap norm atTop) atTop`, yet `H` is not
input-to-state stable. -/
theorem exists_non_coercive_lyapunov_not_isInputToStateStable_fin_two :
    ∃ (H : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (V : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradV : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (a b : ℝ → ℝ),
      IsLocallyBoundedSetValued H ∧
      (∀ x, (H x).Nonempty) ∧
      (∀ x, HasGradientAt V (gradV x) x) ∧
      Continuous gradV ∧
      (∀ x, 0 ≤ V x) ∧
      V 0 = 0 ∧
      (∀ x ≠ 0, 0 < V x) ∧
      IsClassKInf a ∧
      IsClassKInf b ∧
      (∀ ε ≥ (0 : ℝ), ∀ x, ∀ ν ∈ H x, ∀ u ∈ Metric.closedBall 0 ε,
        ⟪gradV x, ν + u⟫_ℝ ≤ -a ‖x‖ + b ε) ∧
      ¬ IsInputToStateStable H := by
  let p₀ := EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)
  let p₁ := EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let gradV : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    ((2 * p₀ x) / (1 + (p₀ x) ^ 2) ^ 2) • e₀ + (32 * p₁ x) • e₁
  have hgradV_cont : Continuous gradV := by
    have h0_cont : Continuous (fun x ↦ (2 * p₀ x) / (1 + (p₀ x) ^ 2) ^ 2) :=
      (continuous_const.mul p₀.continuous).div
        ((continuous_const.add (p₀.continuous.pow 2)).pow 2) fun _ ↦ by positivity
    exact (h0_cont.smul continuous_const).add
      ((continuous_const.mul p₁.continuous).smul continuous_const)
  have hf_cont : Continuous nonCoerciveField := by
    have hfeq : nonCoerciveField = fun x ↦
        ((1 / 4 : ℝ) * p₀ x * (1 + (p₀ x) ^ 4) * (p₀ x * (p₁ x) ^ 2 - 3)) • e₀ +
          (-(1 / 8 : ℝ) * p₁ x * (1 + (p₀ x) ^ 4)) • e₁ := rfl
    rw [hfeq]; fun_prop
  let H : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ {nonCoerciveField x}
  let a : ℝ → ℝ := fun r ↦ (3 / 4 : ℝ) * r ^ 2
  let b : ℝ → ℝ := fun ε ↦ ε + 256 * ε ^ 2
  have ha : IsClassKInf a := (isClassKInf_pow two_ne_zero).const_mul (by norm_num)
  have hb : IsClassKInf b :=
    isClassKInf_id.add ((isClassKInf_pow two_ne_zero).const_mul (by norm_num))
  refine ⟨H, nonCoerciveLyapunov, gradV, a, b,
    (isMarchaudMap_singleton_of_continuous hf_cont).isLocallyBounded,
    fun x ↦ Set.singleton_nonempty _, hasGradientAt_nonCoerciveLyapunov, hgradV_cont,
    fun x ↦ by rw [nonCoerciveLyapunov_apply]; positivity,
    by simp [nonCoerciveLyapunov_apply], fun _ hx ↦ pos_nonCoerciveLyapunov hx,
    ha, hb, ?_, ?_⟩
  · intro ε hε x ν hν u hu
    rw [Set.mem_singleton_iff] at hν; subst hν
    have hu_norm : ‖u‖ ≤ ε := by simpa [mem_closedBall, dist_zero_right] using hu
    have hu0 : |u 0| ≤ ε := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le u (0 : Fin 2)).trans hu_norm
    have hu1 : |u 1| ≤ ε := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le u (1 : Fin 2)).trans hu_norm
    have hx_norm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have hinner_f : ⟪gradV x, nonCoerciveField x⟫_ℝ =
        ((2 * x 0) / (1 + (x 0) ^ 2) ^ 2) *
          ((1 / 4 : ℝ) * x 0 * (1 + (x 0) ^ 4) * (x 0 * (x 1) ^ 2 - 3)) +
        (32 * x 1) * (-(1 / 8 : ℝ) * x 1 * (1 + (x 0) ^ 4)) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [gradV, nonCoerciveField_def, e₀, e₁, p₀, p₁]; simp; ring
    have hinner_u : ⟪gradV x, u⟫_ℝ =
        ((2 * x 0) / (1 + (x 0) ^ 2) ^ 2) * u 0 + (32 * x 1) * u 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [gradV, e₀, e₁, p₀, p₁]; simp; ring
    set s₀ := x 0; set s₁ := x 1
    have hden_pos : 0 < (1 + s₀ ^ 2) ^ 2 := by positivity
    have hquartic_lb : (1 / 2 : ℝ) * (1 + s₀ ^ 2) ^ 2 ≤ 1 + s₀ ^ 4 := by
      nlinarith [sq_nonneg (1 - s₀ ^ 2)]
    have hmain_neg : -(3 / 2 : ℝ) * s₀ ^ 2 * (1 + s₀ ^ 4) / (1 + s₀ ^ 2) ^ 2 ≤
        -(3 / 4 : ℝ) * s₀ ^ 2 := by rw [div_le_iff₀ hden_pos]; nlinarith [sq_nonneg s₀]
    have hcubic_le : s₀ ^ 3 ≤ (1 / 2 : ℝ) * (1 + s₀ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (s₀ - s₀ ^ 2), sq_nonneg (1 - s₀)]
    have hcross_le : (1 / 2 : ℝ) * s₀ ^ 3 * (1 + s₀ ^ 4) * s₁ ^ 2 / (1 + s₀ ^ 2) ^ 2 ≤
        (1 / 4 : ℝ) * (1 + s₀ ^ 4) * s₁ ^ 2 := by
      rw [div_le_iff₀ hden_pos]; have hprod_nn : 0 ≤ (1 + s₀ ^ 4) * s₁ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hcubic_le hprod_nn]
    have hf_split : ((2 * s₀) / (1 + s₀ ^ 2) ^ 2) *
          ((1 / 4 : ℝ) * s₀ * (1 + s₀ ^ 4) * (s₀ * s₁ ^ 2 - 3)) +
        (32 * s₁) * (-(1 / 8 : ℝ) * s₁ * (1 + s₀ ^ 4)) =
        (-(3 / 2 : ℝ) * s₀ ^ 2 * (1 + s₀ ^ 4) / (1 + s₀ ^ 2) ^ 2) +
          ((1 / 2 : ℝ) * s₀ ^ 3 * (1 + s₀ ^ 4) * s₁ ^ 2 / (1 + s₀ ^ 2) ^ 2) -
          4 * (1 + s₀ ^ 4) * s₁ ^ 2 := by field_simp [hden_pos.ne']; ring
    have hu0_bound : ((2 * s₀) / (1 + s₀ ^ 2) ^ 2) * u 0 ≤ ε := by
      have hcoef_abs : |(2 * s₀) / (1 + s₀ ^ 2) ^ 2| ≤ 1 := by
        rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos, abs_mul, abs_of_pos zero_lt_two]
        nlinarith [sq_nonneg (1 - |s₀|), sq_abs s₀, sq_nonneg s₀]
      calc ((2 * s₀) / (1 + s₀ ^ 2) ^ 2) * u 0
          ≤ |((2 * s₀) / (1 + s₀ ^ 2) ^ 2) * u 0| := le_abs_self _
        _ = |(2 * s₀) / (1 + s₀ ^ 2) ^ 2| * |u 0| := abs_mul _ _
        _ ≤ 1 * ε := mul_le_mul hcoef_abs hu0 (abs_nonneg _) zero_le_one
        _ = ε := one_mul ε
    have hu1_bound : (32 * s₁) * u 1 ≤ s₁ ^ 2 + 256 * ε ^ 2 := by
      have hprod : s₁ * u 1 ≤ |s₁| * ε :=
        (le_abs_self _).trans ((abs_mul s₁ (u 1)).le.trans
          (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _)))
      nlinarith [sq_nonneg (|s₁| - 16 * ε), sq_abs s₁]
    rw [inner_add_right, hinner_f, hinner_u, hf_split]
    have hsum_le : -(3 / 2 : ℝ) * s₀ ^ 2 * (1 + s₀ ^ 4) / (1 + s₀ ^ 2) ^ 2 +
          (1 / 2 : ℝ) * s₀ ^ 3 * (1 + s₀ ^ 4) * s₁ ^ 2 / (1 + s₀ ^ 2) ^ 2 -
          4 * (1 + s₀ ^ 4) * s₁ ^ 2 +
          (((2 * s₀) / (1 + s₀ ^ 2) ^ 2) * u 0 + (32 * s₁) * u 1) ≤
        -(3 / 4 : ℝ) * s₀ ^ 2 - (11 / 4 : ℝ) * s₁ ^ 2 - (15 / 4 : ℝ) * (s₀ ^ 4 * s₁ ^ 2) +
          (ε + 256 * ε ^ 2) := by
      have hexp : (1 / 4 : ℝ) * (1 + s₀ ^ 4) * s₁ ^ 2 - 4 * (1 + s₀ ^ 4) * s₁ ^ 2 =
          -(15 / 4 : ℝ) * s₁ ^ 2 - (15 / 4 : ℝ) * (s₀ ^ 4 * s₁ ^ 2) := by ring
      linarith [hmain_neg, hcross_le, hu0_bound, hu1_bound, hexp]
    have htarget :
        -(3 / 4 : ℝ) * s₀ ^ 2 - (11 / 4 : ℝ) * s₁ ^ 2 - (15 / 4 : ℝ) * (s₀ ^ 4 * s₁ ^ 2) +
          (ε + 256 * ε ^ 2) ≤ -(3 / 4 * (s₀ ^ 2 + s₁ ^ 2)) + (ε + 256 * ε ^ 2) := by
      nlinarith [sq_nonneg s₁, sq_nonneg (s₀ ^ 2 * s₁)]
    dsimp only [a, b]; rw [hx_norm_sq]; exact hsum_le.trans htarget
  · intro hISS
    obtain ⟨β, γ, hβ, hγ, hbound⟩ := isInputToStateStable_iff.mp hISS
    let M : ℝ := max 1 (β (Real.sqrt 5) 0 + 1)
    have hM_ge1 : 1 ≤ M := le_max_left 1 _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    let η : ℝ := 1 / (2 * M ^ 4)
    have hη_pos : 0 < η := by positivity
    have hη_le : η ≤ 1 / 2 := by
      dsimp only [η]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith [one_le_pow₀ hM_ge1 (n := 4)]
    let T : ℝ := Real.log (2 / (1 + η))
    have hquot_gt1 : 1 < 2 / (1 + η) := (one_lt_div (by linarith)).mpr (by linarith)
    have hT_pos : 0 < T := Real.log_pos hquot_gt1
    let q : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t) - 1
    let s₁ : ℝ → ℝ := fun t ↦ Real.sqrt (q t)
    let s₂ : ℝ → ℝ := fun t ↦ Real.sqrt (s₁ t)
    let s : ℝ → ℝ := fun t ↦ Real.sqrt (s₂ t)
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (s₂ t)⁻¹ • e₀ + (2 * s t) • e₁
    have hexp_neg_T : Real.exp (-T) = (1 + η) / 2 := by
      rw [Real.exp_neg, Real.exp_log (lt_trans zero_lt_one hquot_gt1), inv_div]
    have hq_pos : ∀ t ≤ T, 0 < q t := fun t ht ↦ by
      have hexp_ge : Real.exp (-T) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      dsimp only [q]; linarith [hexp_neg_T]
    have hs₁_pos : ∀ t ≤ T, 0 < s₁ t := fun t ht ↦ Real.sqrt_pos.mpr (hq_pos t ht)
    have hs₂_pos : ∀ t ≤ T, 0 < s₂ t := fun t ht ↦ Real.sqrt_pos.mpr (hs₁_pos t ht)
    have hs_pos : ∀ t ≤ T, 0 < s t := fun t ht ↦ Real.sqrt_pos.mpr (hs₂_pos t ht)
    have hx_deriv : ∀ t ≤ T, HasDerivAt x (nonCoerciveField (x t)) t := fun t ht ↦ by
      have hq_p := hq_pos t ht; have hs₁_p := hs₁_pos t ht
      have hs₂_p := hs₂_pos t ht; have hs_p := hs_pos t ht
      have hq_sq : s₁ t ^ 2 = q t := Real.sq_sqrt hq_p.le
      have hs2_sq : s₂ t ^ 2 = s₁ t := Real.sq_sqrt hs₁_p.le
      have hs_sq : s₂ t = s t ^ 2 := (Real.sq_sqrt hs₂_p.le).symm
      have hs₁_eq : s₁ t = s t ^ 4 := by rw [← hs2_sq, hs_sq]; ring
      have hq_eq : q t = s t ^ 8 := by rw [← hq_sq, hs₁_eq]; ring
      have hneg2exp : -2 * Real.exp (-t) = -(s t ^ 8 + 1) := by
        have hqd : q t = 2 * Real.exp (-t) - 1 := rfl; linarith [hq_eq, hqd]
      have hq' : HasDerivAt q (-2 * Real.exp (-t)) t :=
        (((hasDerivAt_neg t).exp.const_mul 2).sub_const 1).congr_deriv (by ring)
      have hs₁' : HasDerivAt s₁ ((-2 * Real.exp (-t)) / (2 * s₁ t)) t := hq'.sqrt hq_p.ne'
      have hs₂' : HasDerivAt s₂ (((-2 * Real.exp (-t)) / (2 * s₁ t)) / (2 * s₂ t)) t :=
        hs₁'.sqrt hs₁_p.ne'
      have hs' : HasDerivAt s
          (((((-2 * Real.exp (-t)) / (2 * s₁ t)) / (2 * s₂ t)) / (2 * s t))) t :=
        hs₂'.sqrt hs₂_p.ne'
      have hx0_val : x t 0 = (s₂ t)⁻¹ := by simp [x, e₀, e₁]
      have hx1_val : x t 1 = 2 * s t := by simp [x, e₀, e₁]
      have hd0 : HasDerivAt (fun τ ↦ (s₂ τ)⁻¹)
          ((1 / 4 : ℝ) * x t 0 * (1 + (x t 0) ^ 4) * (x t 0 * (x t 1) ^ 2 - 3)) t := by
        refine (hs₂'.inv hs₂_p.ne').congr_deriv ?_
        rw [hx0_val, hx1_val, hneg2exp, hs₁_eq, hs_sq]; field_simp [hs_p.ne']; ring
      have hd1 : HasDerivAt (fun τ ↦ 2 * s τ)
          (-(1 / 8 : ℝ) * x t 1 * (1 + (x t 0) ^ 4)) t := by
        refine (hs'.const_mul 2).congr_deriv ?_
        rw [hx0_val, hx1_val, hneg2exp, hs₁_eq, hs_sq]; field_simp [hs_p.ne']; ring
      rw [nonCoerciveField_def]
      exact ((hd0.smul_const e₀).add (hd1.smul_const e₁)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hsol : IsDiffInclusionSolOn
        (fun z ↦ -(H z + Metric.closedBall 0 0)) T x := by
      have hx_cont : ContinuousOn x (uIcc 0 T) := by
        rw [uIcc_of_le hT_pos.le]
        exact fun t ht ↦ (hx_deriv t ht.2).continuousAt.continuousWithinAt
      have hv_cont : ContinuousOn (fun t ↦ nonCoerciveField (x t)) (uIcc 0 T) :=
        hf_cont.comp_continuousOn hx_cont
      refine isDiffInclusionSolOn_iff.mpr
        ⟨fun t ↦ nonCoerciveField (x t), hv_cont.intervalIntegrable, fun t ht ↦ ?_,
          Eventually.of_forall fun t ↦ ?_⟩
      · have hsub : uIcc 0 t ⊆ uIcc 0 T :=
          uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT_pos.le])
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ ↦ hx_deriv τ (by
            have hmem := hsub hτ; rw [uIcc_of_le hT_pos.le] at hmem; exact hmem.2))
          (hv_cont.mono hsub).intervalIntegrable
        rw [hftc, add_sub_cancel]
      · rw [Set.mem_neg, neg_neg]
        exact ⟨nonCoerciveField (x t), Set.mem_singleton _, 0, mem_closedBall_self le_rfl,
          add_zero _⟩
    have hx0_norm : ‖x 0‖ = Real.sqrt 5 := by
      have hq0 : q 0 = 1 := by simp [q]; norm_num
      have hs₂0 : s₂ 0 = 1 := by simp [s₂, s₁, hq0]
      have hs0 : s 0 = 1 := by simp [s, hs₂0]
      have hx0_eq : ‖x 0‖ ^ 2 = 5 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e₀, e₁, hs₂0, hs0]; norm_num
      rw [← Real.sqrt_sq (norm_nonneg (x 0)), hx0_eq]
    have hISS_T := hbound 0 le_rfl T hT_pos.le x hsol T ⟨hT_pos.le, le_rfl⟩
    rw [hx0_norm, hγ.isClassK.map_zero, add_zero] at hISS_T
    have hβ_le : β (Real.sqrt 5) T ≤ β (Real.sqrt 5) 0 :=
      hβ.antitoneOn_right (Real.sqrt_nonneg 5) le_rfl hT_pos.le hT_pos.le
    have hxT0_le : (s₂ T)⁻¹ ≤ ‖x T‖ := by
      have hle_abs := PiLp.norm_apply_le (x T) (0 : Fin 2)
      rw [show x T 0 = (s₂ T)⁻¹ by simp [x, e₀, e₁],
        Real.norm_of_nonneg (inv_nonneg.mpr (hs₂_pos T le_rfl).le)] at hle_abs
      exact hle_abs
    have hs₂T_pow4 : s₂ T ^ 4 = η := by
      have h1 : s₂ T ^ 2 = s₁ T := Real.sq_sqrt (hs₁_pos T le_rfl).le
      have h2 : s₁ T ^ 2 = q T := Real.sq_sqrt (hq_pos T le_rfl).le
      have hqT_eq : q T = η := by dsimp only [q]; rw [hexp_neg_T]; ring
      calc s₂ T ^ 4 = (s₂ T ^ 2) ^ 2 := by ring
        _ = η := by rw [h1, h2, hqT_eq]
    have hs₂T_lt : s₂ T < M⁻¹ := by
      by_contra hge_inv
      have hpow4 : (M⁻¹) ^ 4 ≤ s₂ T ^ 4 := pow_le_pow_left₀ (by positivity) (not_lt.mp hge_inv) 4
      rw [hs₂T_pow4, inv_pow, ← one_div] at hpow4
      dsimp only [η] at hpow4
      rw [div_le_div_iff₀ (pow_pos hM_pos 4) (by positivity)] at hpow4
      linarith [pow_pos hM_pos 4]
    have hinv_gt : M < (s₂ T)⁻¹ := by
      simpa only [inv_inv] using inv_strictAnti₀ (hs₂_pos T le_rfl) hs₂T_lt
    have hM_gt_β : β (Real.sqrt 5) 0 < M :=
      lt_of_lt_of_le (by linarith) (le_max_right 1 (β (Real.sqrt 5) 0 + 1))
    linarith

end Witnesses

end ODE
