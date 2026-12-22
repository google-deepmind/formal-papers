module

public import PaperLib.NumericalAnalysis.TimeIntegration.GeneralLinear.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth Compact-Tube Extensions and Projected Linear Evolution for General Linear Methods

Analytic leaf infrastructure for asymptotic global error expansions of general linear
time-integration methods:
1. Smooth compact-tube extension (`exists_smooth_tube_extension`), extending any $C^M$ ($M \ge 1$)
   increment map defined on an open neighborhood $\Omega \subseteq \mathbb{R} \times F \times
   \mathbb{R}$ of a compact reference curve $t \mapsto (t, \gamma(t), 0)$ ($t \in [t_0,
   t_{\mathrm{final}}]$) in a finite-dimensional real normed space $F$ to a globally $C^M$ map
   $\Phi_{\mathrm{ext}}$ that agrees with $\Phi$ on a uniform tube around $\gamma$ and satisfies a
   uniform Lipschitz bound in the state variable.
2. Global existence, $C^{k+1}$ regularity, and continuous-linear projector invariance
   (`exists_contDiff_linear_ode`) for non-autonomous inhomogeneous linear ordinary differential
   equations $u'(t) = A(t) u(t) + b(t)$ on real Banach spaces via global Picard iteration and
   inductive derivative bootstrapping.
3. Bundled continuous-linear stage propagation operators (`stageActionCLM`), stage-projected linear
   differential equations (`exists_stage_projected_linear_ode`), and non-vacuous concrete witnesses
   (`exists_reciprocal_increment_tube_extension`, `exists_rankOne_stage_linear_ode_closed_form`).

## Main declarations

- `NumericalAnalysis.stageActionCLM`, `NumericalAnalysis.stageActionCLM_apply`,
  `NumericalAnalysis.stageActionCLM_zero`, `NumericalAnalysis.stageActionCLM_one`,
  `NumericalAnalysis.stageActionCLM_add`, `NumericalAnalysis.stageActionCLM_sub`,
  `NumericalAnalysis.stageActionCLM_smul`, `NumericalAnalysis.stageActionCLM_mul`,
  `NumericalAnalysis.norm_stageActionCLM_le`: bundled continuous linear stage propagation operator
  $B \otimes I_E : E^r \toL[\mathbb{R}] E^r$ and its algebra and operator-norm properties.
- `NumericalAnalysis.exists_smooth_tube_extension`: global $C^M$ compact-tube extension and uniform
  state-Lipschitz estimate around a smooth reference curve on finite-dimensional normed spaces.
- `NumericalAnalysis.exists_contDiff_linear_ode`: global $C^{k+1}$ existence and projector
  invariance for non-autonomous linear ODEs on real Banach spaces.
- `NumericalAnalysis.exists_stage_projected_linear_ode`: stage-space specialization of
  `exists_contDiff_linear_ode` under matrix stage action `stageAction P`.
- `NumericalAnalysis.exists_reciprocal_increment_tube_extension`,
  `NumericalAnalysis.exists_rankOne_stage_linear_ode_closed_form`: concrete non-vacuous instances
  for singular reciprocal increments and rank-one stage-projected non-autonomous linear ODEs.

## References

* Imre Fekete, Lajos Lóczi, *Linear multistep methods with repeated global Richardson
  extrapolation*, arXiv:2307.01345 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace NumericalAnalysis

open Filter Set
open scoped ContDiff Topology

/-! ### Bundled continuous-linear stage propagation operator -/

section StageActionCLM

variable {r : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous $\mathbb{R}$-linear operator $B \otimes I_E : (E^r) \toL[\mathbb{R}] (E^r)$
wrapping `stageAction B` on the stage space $\mathrm{Fin}\,r \to E$ equipped with the maximum norm.
-/
def stageActionCLM (B : Matrix (Fin r) (Fin r) ℝ) : (Fin r → E) →L[ℝ] (Fin r → E) :=
  LinearMap.mkContinuous
    { toFun := stageAction B
      map_add' := stageAction_add B
      map_smul' := stageAction_smul B }
    (LinearMultistep.matrixInfNorm B)
    (norm_stageAction_le B)

/-- Unapplied definitional unfolding of `stageActionCLM`. -/
theorem stageActionCLM_def (B : Matrix (Fin r) (Fin r) ℝ) :
    stageActionCLM (E := E) B =
      LinearMap.mkContinuous
        { toFun := stageAction B
          map_add' := stageAction_add B
          map_smul' := stageAction_smul B }
        (LinearMultistep.matrixInfNorm B)
        (norm_stageAction_le B) := by
  rfl

/-- Evaluation of `stageActionCLM` on a stage vector agrees with `stageAction`. -/
@[simp, grind =]
theorem stageActionCLM_apply (B : Matrix (Fin r) (Fin r) ℝ) (Y : Fin r → E) :
    stageActionCLM B Y = stageAction B Y := by
  rfl

/-- The zero matrix induces the zero continuous linear map on stage space. -/
theorem stageActionCLM_zero :
    stageActionCLM (0 : Matrix (Fin r) (Fin r) ℝ) = (0 : (Fin r → E) →L[ℝ] (Fin r → E)) := by
  ext Y
  simp

/-- The identity matrix induces the identity continuous linear map on stage space. -/
theorem stageActionCLM_one :
    stageActionCLM (1 : Matrix (Fin r) (Fin r) ℝ) = ContinuousLinearMap.id ℝ (Fin r → E) := by
  ext Y i
  exact congr_fun (stageAction_one Y) i

/-- Additivity of `stageActionCLM` in the matrix argument. -/
theorem stageActionCLM_add (A B : Matrix (Fin r) (Fin r) ℝ) :
    stageActionCLM (E := E) (A + B) = stageActionCLM A + stageActionCLM B := by
  ext Y i
  exact congr_fun (add_stageAction A B Y) i

/-- Subtraction compatibility of `stageActionCLM` in the matrix argument. -/
theorem stageActionCLM_sub (A B : Matrix (Fin r) (Fin r) ℝ) :
    stageActionCLM (E := E) (A - B) = stageActionCLM A - stageActionCLM B := by
  ext Y i
  exact congr_fun (sub_stageAction A B Y) i

/-- Real scalar homogeneity of `stageActionCLM` in the matrix argument. -/
theorem stageActionCLM_smul (c : ℝ) (B : Matrix (Fin r) (Fin r) ℝ) :
    stageActionCLM (E := E) (c • B) = c • stageActionCLM B := by
  ext Y i
  exact congr_fun (smul_stageAction c B Y) i

/-- Multiplicativity of `stageActionCLM`: $(A B) \otimes I_E = (A \otimes I_E) \circ (B \otimes
I_E)$. -/
theorem stageActionCLM_mul (A B : Matrix (Fin r) (Fin r) ℝ) :
    stageActionCLM (E := E) (A * B) = (stageActionCLM A).comp (stageActionCLM B) := by
  ext Y i
  exact congr_fun (stageAction_mul A B Y) i

/-- Operator-norm bound $\|B \otimes I_E\| \le \|B\|_\infty$ for `stageActionCLM`. -/
theorem norm_stageActionCLM_le (B : Matrix (Fin r) (Fin r) ℝ) :
    ‖(stageActionCLM B : (Fin r → E) →L[ℝ] (Fin r → E))‖ ≤
      LinearMultistep.matrixInfNorm B :=
  LinearMap.mkContinuous_norm_le _ (LinearMultistep.matrixInfNorm_nonneg B) (norm_stageAction_le B)

end StageActionCLM

/-! ### Smooth compact-tube global extension and state-Lipschitz estimate -/

private lemma clamp_mem_Icc_and_abs_sub_le {t₀ tFinal δ t : ℝ} (ht : t₀ ≤ tFinal) (hδ : 0 ≤ δ)
    (hlow : t₀ - δ ≤ t) (hhigh : t ≤ tFinal + δ) :
    max t₀ (min tFinal t) ∈ Set.Icc t₀ tFinal ∧ |t - max t₀ (min tFinal t)| ≤ δ := by
  refine ⟨⟨le_max_left t₀ _, max_le ht (min_le_left tFinal t)⟩, ?_⟩
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : max t₀ (min tFinal t) ≤ t + δ :=
      max_le (by linarith) ((min_le_right tFinal t).trans (by linarith))
    linarith
  · have h2 : t - δ ≤ max t₀ (min tFinal t) :=
      le_max_of_le_right (le_min (by linarith) (by linarith))
    linarith

private lemma midslice_embedding_norm_le_one {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    ‖((0 : F →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.id ℝ F).prod (0 : F →L[ℝ] ℝ)))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply]
  simp [Prod.norm_def]

/-- Smooth compact-tube global extension and uniform state-Lipschitz bound around a reference
curve in a finite-dimensional real normed space: given $M \ge 1$, $t_0 < t_{\mathrm{final}}$,
$h_0 > 0$, an open set $\Omega \subseteq \mathbb{R} \times F \times \mathbb{R}$ containing the
compact trace $\{(t, \gamma(t), 0) \mid t \in [t_0, t_{\mathrm{final}}]\}$ of $\gamma \in
C^M(\mathbb{R}, F)$, and a $C^M$ map $\Phi$ on $\Omega$, there exist tube radii
$\rho_{\mathrm{tube}} > 0$ and $h_{\mathrm{tube}} \in (0, h_0]$, a Lipschitz constant
$L_\Phi \ge 0$, and a globally $C^M$ map $\Phi_{\mathrm{ext}} : \mathbb{R} \to F \to \mathbb{R}
\to F$ agreeing with $\Phi$ inside $\Omega$ on the compact tube $\{(t, Y, h) \mid t \in [t_0,
t_{\mathrm{final}}],\, \|Y - \gamma(t)\| \le \rho_{\mathrm{tube}},\, |h| \le h_{\mathrm{tube}}\}$
and satisfying $\|\Phi_{\mathrm{ext}}(t, Y_1, h) - \Phi_{\mathrm{ext}}(t, Y_2, h)\| \le L_\Phi
\|Y_1 - Y_2\|$ for $h \in [0, h_{\mathrm{tube}}]$. -/
theorem exists_smooth_tube_extension
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (M : ℕ) (hM : 1 ≤ M) {t₀ tFinal h₀ : ℝ} (ht : t₀ < tFinal) (hh₀ : 0 < h₀)
    {Ω : Set (ℝ × F × ℝ)} (hΩ_open : IsOpen Ω)
    {γ : ℝ → F} (hγ : ContDiff ℝ (M : ℕ) γ)
    (hΩ_curve : ∀ t ∈ Set.Icc t₀ tFinal, (t, γ t, (0 : ℝ)) ∈ Ω)
    {Φ : ℝ → F → ℝ → F}
    (hΦ : ContDiffOn ℝ (M : ℕ) (fun x : ℝ × F × ℝ ↦ Φ x.1 x.2.1 x.2.2) Ω) :
    ∃ (ρ_tube h_tube L_Φ : ℝ) (Φ_ext : ℝ → F → ℝ → F),
      0 < ρ_tube ∧
      h_tube ∈ Set.Ioc (0 : ℝ) h₀ ∧
      0 ≤ L_Φ ∧
      ContDiff ℝ (M : ℕ) (fun x : ℝ × F × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2) ∧
      (∀ t ∈ Set.Icc t₀ tFinal, ∀ Y : F, ‖Y - γ t‖ ≤ ρ_tube →
        ∀ h ∈ Set.Icc (-h_tube) h_tube,
          (t, Y, h) ∈ Ω ∧ Φ_ext t Y h = Φ t Y h) ∧
      (∀ t ∈ Set.Icc t₀ tFinal, ∀ Y₁ Y₂ : F,
        ‖Y₁ - γ t‖ ≤ ρ_tube → ‖Y₂ - γ t‖ ≤ ρ_tube →
        ∀ h ∈ Set.Icc (0 : ℝ) h_tube,
          ‖Φ_ext t Y₁ h - Φ_ext t Y₂ h‖ ≤ L_Φ * ‖Y₁ - Y₂‖) := by
  classical
  have hγ_cont : Continuous γ := hγ.continuous
  let curve : ℝ → ℝ × F × ℝ := fun t ↦ (t, γ t, (0 : ℝ))
  have hcurve_cont : Continuous curve := by fun_prop
  let K : Set (ℝ × F × ℝ) := curve '' Set.Icc t₀ tFinal
  have hK_compact : IsCompact K := isCompact_Icc.image hcurve_cont
  have hK_sub : K ⊆ Ω := by
    rintro _ ⟨t, ht_mem, rfl⟩
    exact hΩ_curve t ht_mem
  obtain ⟨ε, hε_pos, hε_sub⟩ := hK_compact.exists_thickening_subset_open hΩ_open hK_sub
  have hγ_uc : UniformContinuousOn γ (Set.Icc (t₀ - 1) (tFinal + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont.continuousOn
  obtain ⟨η, hη_pos, hη_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp hγ_uc (ε / 3) (by positivity)
  let δ_t : ℝ := min (min (η / 2) (1 / 2)) (ε / 3)
  have hδ_pos : 0 < δ_t :=
    lt_min (lt_min (half_pos hη_pos) (by norm_num)) (by positivity)
  have hδ_lt_η : δ_t < η := by
    have hle : δ_t ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ_le_half : δ_t ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_ε3 : δ_t ≤ ε / 3 := min_le_right _ _
  let ρ_tube : ℝ := ε / 6
  have hρ_pos : 0 < ρ_tube := by positivity
  let h_tube : ℝ := min h₀ (ε / 6)
  have hh_tube_pos : 0 < h_tube := lt_min hh₀ (by positivity)
  have hh_tube_mem : h_tube ∈ Set.Ioc (0 : ℝ) h₀ := ⟨hh_tube_pos, min_le_left _ _⟩
  have hh_tube_le : h_tube ≤ ε / 6 := min_le_right _ _
  let c_t : ℝ := (t₀ + tFinal) / 2
  let R_t : ℝ := (tFinal - t₀) / 2
  have hRt_pos : 0 < R_t := by
    dsimp [R_t]
    linarith
  let bt : ContDiffBump c_t := ⟨R_t, R_t + δ_t, hRt_pos, by linarith⟩
  let bF : ContDiffBump (0 : F) := ⟨ρ_tube, 2 * ρ_tube, hρ_pos, by linarith⟩
  let bh : ContDiffBump (0 : ℝ) := ⟨h_tube, 2 * h_tube, hh_tube_pos, by linarith⟩
  let χ : ℝ × F × ℝ → ℝ := fun x ↦ (bt x.1 * bF (x.2.1 - γ x.1)) * bh x.2.2
  have hbt_cd : ContDiff ℝ (M : ℕ) (fun x : ℝ × F × ℝ ↦ bt x.1) :=
    (bt.contDiff (n := (M : ℕ∞))).comp contDiff_fst
  have hbF_cd : ContDiff ℝ (M : ℕ) (fun x : ℝ × F × ℝ ↦ bF (x.2.1 - γ x.1)) :=
    (bF.contDiff (n := (M : ℕ∞))).comp (contDiff_snd.fst.sub (hγ.comp contDiff_fst))
  have hbh_cd : ContDiff ℝ (M : ℕ) (fun x : ℝ × F × ℝ ↦ bh x.2.2) :=
    (bh.contDiff (n := (M : ℕ∞))).comp contDiff_snd.snd
  have hχ_cd : ContDiff ℝ (M : ℕ) χ := (hbt_cd.mul hbF_cd).mul hbh_cd
  let S : Set (ℝ × F × ℝ) :=
    {x | |x.1 - c_t| ≤ R_t + δ_t} ∩
      ({x | ‖x.2.1 - γ x.1‖ ≤ 2 * ρ_tube} ∩ {x | |x.2.2| ≤ 2 * h_tube})
  have hS1 : IsClosed {x : ℝ × F × ℝ | |x.1 - c_t| ≤ R_t + δ_t} :=
    isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
  have hS2 : IsClosed {x : ℝ × F × ℝ | ‖x.2.1 - γ x.1‖ ≤ 2 * ρ_tube} :=
    isClosed_le (continuous_norm.comp (continuous_snd.fst.sub (hγ_cont.comp continuous_fst)))
      continuous_const
  have hS3 : IsClosed {x : ℝ × F × ℝ | |x.2.2| ≤ 2 * h_tube} :=
    isClosed_le (continuous_abs.comp continuous_snd.snd) continuous_const
  have hS_closed : IsClosed S := hS1.inter (hS2.inter hS3)
  have hχ_zero : ∀ x : ℝ × F × ℝ, x ∉ S → χ x = 0 := by
    intro x hx
    change ¬ (|x.1 - c_t| ≤ R_t + δ_t ∧ ‖x.2.1 - γ x.1‖ ≤ 2 * ρ_tube ∧ |x.2.2| ≤ 2 * h_tube) at hx
    rcases not_and_or.mp hx with h1 | h23
    · have hlt : R_t + δ_t < |x.1 - c_t| := not_le.mp h1
      have hzero : bt x.1 = 0 := by
        apply bt.zero_of_le_dist
        rw [Real.dist_eq]
        exact hlt.le
      simp [χ, hzero]
    · rcases not_and_or.mp h23 with h2 | h3
      · have hlt : 2 * ρ_tube < ‖x.2.1 - γ x.1‖ := not_le.mp h2
        have hzero : bF (x.2.1 - γ x.1) = 0 := by
          apply bF.zero_of_le_dist
          rw [dist_zero_right]
          exact hlt.le
        simp [χ, hzero]
      · have hlt : 2 * h_tube < |x.2.2| := not_le.mp h3
        have hzero : bh x.2.2 = 0 := by
          apply bh.zero_of_le_dist
          rw [Real.dist_eq, sub_zero]
          exact hlt.le
        simp [χ, hzero]
  have hS_sub : S ⊆ Ω := by
    rintro ⟨t, Y, h⟩ ⟨ht_abs, hY_norm, hh_abs⟩
    dsimp at ht_abs hY_norm hh_abs
    obtain ⟨ht_low', ht_high'⟩ := abs_le.mp ht_abs
    have ht_low : t₀ - δ_t ≤ t := by
      dsimp [c_t, R_t] at ht_low'
      linarith
    have ht_high : t ≤ tFinal + δ_t := by
      dsimp [c_t, R_t] at ht_high'
      linarith
    obtain ⟨ht'_mem, ht'_dist⟩ := clamp_mem_Icc_and_abs_sub_le ht.le hδ_pos.le ht_low ht_high
    let t' : ℝ := max t₀ (min tFinal t)
    have ht_big : t ∈ Set.Icc (t₀ - 1) (tFinal + 1) :=
      ⟨by linarith, by linarith⟩
    have ht'_big : t' ∈ Set.Icc (t₀ - 1) (tFinal + 1) :=
      ⟨by linarith [ht'_mem.1], by linarith [ht'_mem.2]⟩
    have hdist_tt' : dist t t' < η := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt ht'_dist hδ_lt_η
    have hγ_close : ‖γ t - γ t'‖ < ε / 3 := by
      simpa [dist_eq_norm] using hη_uc t ht_big t' ht'_big hdist_tt'
    have hdist_Y : dist Y (γ t') < ε := by
      rw [dist_eq_norm]
      calc
        ‖Y - γ t'‖ = ‖(Y - γ t) + (γ t - γ t')‖ := by abel_nf
        _ ≤ ‖Y - γ t‖ + ‖γ t - γ t'‖ := norm_add_le _ _
        _ < 2 * ρ_tube + ε / 3 := add_lt_add_of_le_of_lt hY_norm hγ_close
        _ < ε := by
            dsimp [ρ_tube]
            linarith
    have hdist_t_ε : dist t t' < ε := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt ht'_dist (lt_of_le_of_lt hδ_le_ε3 (by linarith))
    have hdist_h : dist h (0 : ℝ) < ε := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt hh_abs (by linarith)
    have hmem_thick : (t, Y, h) ∈ Metric.thickening ε K := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(t', γ t', 0), ⟨t', ht'_mem, rfl⟩, ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt hdist_t_ε (max_lt hdist_Y hdist_h)
    exact hε_sub hmem_thick
  let Φ_ext : ℝ → F → ℝ → F := fun t Y h ↦
    if (t, Y, h) ∈ Ω then χ (t, Y, h) • Φ t Y h else 0
  let G : ℝ × F × ℝ → F := fun x ↦ Φ_ext x.1 x.2.1 x.2.2
  have hG_cd : ContDiff ℝ (M : ℕ) G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxΩ : x ∈ Ω
    · have hcd_loc : ContDiffAt ℝ (M : ℕ) (fun y : ℝ × F × ℝ ↦ χ y • Φ y.1 y.2.1 y.2.2) x :=
        hχ_cd.contDiffAt.smul (hΦ.contDiffAt (hΩ_open.mem_nhds hxΩ))
      refine hcd_loc.congr_of_eventuallyEq ?_
      filter_upwards [hΩ_open.mem_nhds hxΩ] with y hy
      dsimp [G, Φ_ext]
      simp only [hy, ↓reduceIte]
    · have hxS : x ∈ Sᶜ := fun hx_in_S ↦ hxΩ (hS_sub hx_in_S)
      have hcd_zero : ContDiffAt ℝ (M : ℕ) (fun _ : ℝ × F × ℝ ↦ (0 : F)) x := contDiffAt_const
      refine hcd_zero.congr_of_eventuallyEq ?_
      filter_upwards [hS_closed.isOpen_compl.mem_nhds hxS] with y hy
      dsimp [G, Φ_ext]
      rw [hχ_zero y hy, zero_smul, ite_self]
  have hG1 : ContDiff ℝ 1 G := hG_cd.of_le (by exact_mod_cast hM)
  have hG_diff : Differentiable ℝ G := hG1.differentiable_one
  have hfderiv_cont : Continuous (fderiv ℝ G) := hG1.continuous_fderiv one_ne_zero
  obtain ⟨B_γ, hB_γ⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc t₀ tFinal) hγ_cont.continuousOn
  let R_Y : ℝ := ρ_tube + max B_γ 0
  let B_box : Set (ℝ × F × ℝ) :=
    Set.Icc t₀ tFinal ×ˢ (Metric.closedBall (0 : F) R_Y ×ˢ Set.Icc (0 : ℝ) h_tube)
  have hbox_compact : IsCompact B_box :=
    isCompact_Icc.prod ((isCompact_closedBall (0 : F) R_Y).prod isCompact_Icc)
  obtain ⟨C_G, hC_G⟩ :=
    hbox_compact.exists_bound_of_continuousOn hfderiv_cont.continuousOn
  let L_Φ : ℝ := max C_G 0
  have hL_nonneg : 0 ≤ L_Φ := le_max_right C_G 0
  refine ⟨ρ_tube, h_tube, L_Φ, Φ_ext, hρ_pos, hh_tube_mem, hL_nonneg, hG_cd, ?_, ?_⟩
  · intro t ht_mem Y hY h hh_mem
    have ht_abs : |t - c_t| ≤ R_t := by
      rw [abs_le]
      dsimp [c_t, R_t]
      exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    have hh_abs : |h| ≤ h_tube := abs_le.mpr hh_mem
    have hx_in_S : (t, Y, h) ∈ S :=
      ⟨ht_abs.trans (by linarith), hY.trans (by linarith), hh_abs.trans (by linarith)⟩
    have hx_in_Ω : (t, Y, h) ∈ Ω := hS_sub hx_in_S
    refine ⟨hx_in_Ω, ?_⟩
    have hbt_one : bt t = 1 := by
      apply bt.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact ht_abs
    have hbF_one : bF (Y - γ t) = 1 := by
      apply bF.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hY
    have bh_one : bh h = 1 := by
      apply bh.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hh_abs
    have hχ_one : χ (t, Y, h) = 1 := by
      simp [χ, hbt_one, hbF_one, bh_one]
    dsimp [Φ_ext]
    simp only [hx_in_Ω, ↓reduceIte, hχ_one, one_smul]
  · intro t ht_mem Y₁ Y₂ hY₁ hY₂ h hh_mem
    let j : F →L[ℝ] ℝ × F × ℝ :=
      (0 : F →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ F).prod (0 : F →L[ℝ] ℝ))
    have hj_norm : ‖j‖ ≤ 1 := midslice_embedding_norm_le_one
    let f : F → F := fun Y ↦ Φ_ext t Y h
    let f' : F → F →L[ℝ] F := fun Y ↦ (fderiv ℝ G (t, Y, h)).comp j
    have hf_deriv : ∀ Y ∈ Metric.closedBall (γ t) ρ_tube,
        HasFDerivWithinAt f (f' Y) (Metric.closedBall (γ t) ρ_tube) Y := by
      intro Y _
      have hj_fderiv : HasFDerivAt (fun Y' : F ↦ (t, (0 : F), h) + j Y') j Y :=
        j.hasFDerivAt.const_add (t, (0 : F), h)
      have hj_eq : (fun Y' : F ↦ (t, (0 : F), h) + j Y') = fun Y' : F ↦ (t, Y', h) := by
        ext Y'
        · simp [j]
        · simp [j]
        · simp [j]
      rw [hj_eq] at hj_fderiv
      exact ((hG_diff (t, Y, h)).hasFDerivAt.comp Y hj_fderiv).hasFDerivWithinAt
    have hf_bound : ∀ Y ∈ Metric.closedBall (γ t) ρ_tube, ‖f' Y‖ ≤ L_Φ := by
      intro Y hY_ball
      have hY_sub : ‖Y - γ t‖ ≤ ρ_tube := by
        rwa [Metric.mem_closedBall, dist_eq_norm] at hY_ball
      have hY_norm : ‖Y‖ ≤ R_Y := by
        calc
          ‖Y‖ = ‖(Y - γ t) + γ t‖ := by abel_nf
          _ ≤ ‖Y - γ t‖ + ‖γ t‖ := norm_add_le _ _
          _ ≤ ρ_tube + max B_γ 0 :=
              add_le_add hY_sub ((hB_γ t ht_mem).trans (le_max_left B_γ 0))
      have hmem_box : (t, Y, h) ∈ B_box := by
        refine ⟨ht_mem, ?_, hh_mem⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hY_norm
      have hG_le : ‖fderiv ℝ G (t, Y, h)‖ ≤ L_Φ :=
        (hC_G (t, Y, h) hmem_box).trans (le_max_left C_G 0)
      calc
        ‖f' Y‖ ≤ ‖fderiv ℝ G (t, Y, h)‖ * ‖j‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ L_Φ * 1 := mul_le_mul hG_le hj_norm (norm_nonneg j) hL_nonneg
        _ = L_Φ := mul_one L_Φ
    have hY₁_ball : Y₁ ∈ Metric.closedBall (γ t) ρ_tube := by
      rwa [Metric.mem_closedBall, dist_eq_norm]
    have hY₂_ball : Y₂ ∈ Metric.closedBall (γ t) ρ_tube := by
      rwa [Metric.mem_closedBall, dist_eq_norm]
    exact (convex_closedBall (γ t) ρ_tube).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hf_deriv hf_bound hY₂_ball hY₁_ball

/-! ### Global Banach-space non-autonomous linear ODE existence and projector invariance -/

private lemma summable_const_mul_pow_div_factorial (B R : ℝ) (hR : 0 ≤ R) :
    Summable (fun m : ℕ ↦ B * R ^ m / (m.factorial : ℝ)) := by
  have hexp : Summable (fun m : ℕ ↦ R ^ m / (m.factorial : ℝ)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * R)
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm_cast : 2 * R ≤ (m + 1 : ℝ) := by
      have h1 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hdiv : R / (m + 1 : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hm1_pos]
      linarith
    have hnonneg_m : 0 ≤ R ^ m / (m.factorial : ℝ) := by positivity
    have hnonneg_succ : 0 ≤ R ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
    rw [Real.norm_of_nonneg hnonneg_succ, Real.norm_of_nonneg hnonneg_m,
      pow_succ', Nat.factorial_succ, Nat.cast_mul]
    calc
      R * R ^ m / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))
          = (R / (m + 1 : ℝ)) * (R ^ m / (m.factorial : ℝ)) := by
              rw [div_mul_div_comm]
              push_cast
              rfl
      _ ≤ (1 / 2) * (R ^ m / (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv hnonneg_m
  simpa [mul_div_assoc] using hexp.mul_left B

private noncomputable def linearPicardIter {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ → F →L[ℝ] F) (b : ℝ → F) (t₀ : ℝ) (u₀ : F) : ℕ → ℝ → F
  | 0 => fun _ ↦ u₀
  | m + 1 => fun t ↦ u₀ + ∫ s in t₀..t, (A s (linearPicardIter A b t₀ u₀ m s) + b s)

private lemma linearPicardIter_succ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ → F →L[ℝ] F) (b : ℝ → F) (t₀ : ℝ) (u₀ : F) (m : ℕ) (t : ℝ) :
    linearPicardIter A b t₀ u₀ (m + 1) t =
      u₀ + ∫ s in t₀..t, (A s (linearPicardIter A b t₀ u₀ m s) + b s) :=
  rfl

private lemma continuous_linearPicardIter {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {b : ℝ → F}
    (hA : Continuous A) (hb : Continuous b) (t₀ : ℝ) (u₀ : F) (m : ℕ) :
    Continuous (linearPicardIter A b t₀ u₀ m) := by
  induction m with
  | zero => exact continuous_const
  | succ n ih =>
    have hg : Continuous (fun s ↦ A s (linearPicardIter A b t₀ u₀ n s) + b s) :=
      (hA.clm_apply ih).add hb
    have hdiff : Differentiable ℝ (fun t ↦ ∫ s in t₀..t,
        (A s (linearPicardIter A b t₀ u₀ n s) + b s)) :=
      fun t ↦ (hg.integral_hasStrictDerivAt t₀ t).hasDerivAt.differentiableAt
    exact continuous_const.add hdiff.continuous

private lemma norm_integral_abs_sub_pow_le {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) (t₀ t C : ℝ) (m : ℕ)
    (hdom : ∀ s ∈ Set.uIcc t₀ t, ‖g s‖ ≤ C * |s - t₀| ^ m) :
    ‖∫ s in t₀..t, g s‖ ≤ C * |t - t₀| ^ (m + 1) / (m + 1 : ℝ) := by
  rcases le_total t₀ t with hle | hge
  · have hint : IntervalIntegrable (fun s ↦ C * (s - t₀) ^ m) MeasureTheory.volume t₀ t :=
      Continuous.intervalIntegrable (by fun_prop) t₀ t
    have hbound : ∀ s ∈ Set.Ioc t₀ t, ‖g s‖ ≤ C * (s - t₀) ^ m := by
      intro s hs
      have hmem : s ∈ Set.uIcc t₀ t := by
        rw [Set.uIcc_of_le hle]
        exact Set.Ioc_subset_Icc_self hs
      have hpos : 0 ≤ s - t₀ := sub_nonneg.mpr hs.1.le
      simpa [abs_of_nonneg hpos] using hdom s hmem
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
      (Filter.Eventually.of_forall hbound) hint
    have heval : ∫ s in t₀..t, C * (s - t₀) ^ m =
        C * (t - t₀) ^ (m + 1) / (m + 1 : ℝ) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ m) t₀,
        sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
      ring
    rw [heval] at h1
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
  · rw [intervalIntegral.integral_symm t t₀, norm_neg]
    have hint : IntervalIntegrable (fun s ↦ C * (t₀ - s) ^ m) MeasureTheory.volume t t₀ :=
      Continuous.intervalIntegrable (by fun_prop) t t₀
    have hbound : ∀ s ∈ Set.Ioc t t₀, ‖g s‖ ≤ C * (t₀ - s) ^ m := by
      intro s hs
      have hmem : s ∈ Set.uIcc t₀ t := by
        rw [Set.uIcc_of_ge hge]
        exact Set.Ioc_subset_Icc_self hs
      have hpos : 0 ≤ t₀ - s := sub_nonneg.mpr hs.2
      simpa [abs_sub_comm s t₀, abs_of_nonneg hpos] using hdom s hmem
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hge
      (Filter.Eventually.of_forall hbound) hint
    have heval : ∫ s in t..t₀, C * (t₀ - s) ^ m =
        C * (t₀ - t) ^ (m + 1) / (m + 1 : ℝ) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ m) t₀,
        sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
      ring
    rw [heval] at h1
    rwa [abs_sub_comm t t₀, abs_of_nonneg (sub_nonneg.mpr hge)]

private lemma norm_linearPicardIter_diff_le {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {b : ℝ → F}
    (hA : Continuous A) (hb : Continuous b) (t₀ : ℝ) (u₀ : F)
    {T M_A B₀ : ℝ} (hT : 0 ≤ T) (hMA : 0 ≤ M_A)
    (hA_bound : ∀ s ∈ Set.Icc (t₀ - T) (t₀ + T), ‖A s‖ ≤ M_A)
    (h0_bound : ∀ s ∈ Set.Icc (t₀ - T) (t₀ + T),
      ‖linearPicardIter A b t₀ u₀ 1 s - linearPicardIter A b t₀ u₀ 0 s‖ ≤ B₀) :
    ∀ m : ℕ, ∀ t ∈ Set.Icc (t₀ - T) (t₀ + T),
      ‖linearPicardIter A b t₀ u₀ (m + 1) t - linearPicardIter A b t₀ u₀ m t‖ ≤
        B₀ * (M_A * |t - t₀|) ^ m / (m.factorial : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro t ht
    simpa using h0_bound t ht
  | succ n ih =>
    intro t ht
    have huIcc_sub : Set.uIcc t₀ t ⊆ Set.Icc (t₀ - T) (t₀ + T) :=
      Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht
    have hcont1 : Continuous (fun s ↦ A s (linearPicardIter A b t₀ u₀ (n + 1) s) + b s) :=
      (hA.clm_apply (continuous_linearPicardIter hA hb t₀ u₀ (n + 1))).add hb
    have hcont0 : Continuous (fun s ↦ A s (linearPicardIter A b t₀ u₀ n s) + b s) :=
      (hA.clm_apply (continuous_linearPicardIter hA hb t₀ u₀ n)).add hb
    have hdiff_eq :
        linearPicardIter A b t₀ u₀ (n + 2) t - linearPicardIter A b t₀ u₀ (n + 1) t =
          ∫ s in t₀..t, A s (linearPicardIter A b t₀ u₀ (n + 1) s -
            linearPicardIter A b t₀ u₀ n s) := by
      rw [linearPicardIter_succ A b t₀ u₀ (n + 1) t, linearPicardIter_succ A b t₀ u₀ n t,
        add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hcont1.intervalIntegrable t₀ t)
          (hcont0.intervalIntegrable t₀ t)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [add_sub_add_right_eq_sub, ← ContinuousLinearMap.map_sub]
    rw [hdiff_eq]
    let C : ℝ := B₀ * M_A ^ (n + 1) / (n.factorial : ℝ)
    have hdom : ∀ s ∈ Set.uIcc t₀ t,
        ‖A s (linearPicardIter A b t₀ u₀ (n + 1) s - linearPicardIter A b t₀ u₀ n s)‖ ≤
          C * |s - t₀| ^ n := by
      intro s hs
      have hs_mem := huIcc_sub hs
      have h1 := ContinuousLinearMap.le_opNorm (A s)
        (linearPicardIter A b t₀ u₀ (n + 1) s - linearPicardIter A b t₀ u₀ n s)
      have h2 := mul_le_mul (hA_bound s hs_mem) (ih s hs_mem) (norm_nonneg _) hMA
      refine h1.trans (h2.trans_eq ?_)
      dsimp [C]
      rw [mul_pow, pow_succ']
      ring
    have hint_le := norm_integral_abs_sub_pow_le _ t₀ t C n hdom
    refine hint_le.trans_eq ?_
    dsimp [C]
    rw [mul_div_right_comm, div_div, mul_comm (n.factorial : ℝ) (n + 1 : ℝ),
      Nat.factorial_succ, Nat.cast_mul, mul_pow]
    push_cast
    ring

private lemma linearPicardIter_telescope {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ → F →L[ℝ] F) (b : ℝ → F) (t₀ : ℝ) (u₀ : F) (N : ℕ) (t : ℝ) :
    u₀ + (∑ m ∈ Finset.range N,
        (linearPicardIter A b t₀ u₀ (m + 1) t - linearPicardIter A b t₀ u₀ m t)) =
      linearPicardIter A b t₀ u₀ N t := by
  induction N with
  | zero => simp [linearPicardIter]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    abel

/-- Global existence, $C^{k+1}$ regularity, and continuous-linear projector invariance of
non-autonomous linear differential equations on real Banach spaces: for any $A \in
C^k(\mathbb{R}, F \toL[\mathbb{R}] F)$, $b \in C^k(\mathbb{R}, F)$, continuous linear map
$\Pi : F \toL[\mathbb{R}] F$, initial time $t_0 \in \mathbb{R}$, and initial state $u_0 \in F$
satisfying $\Pi u_0 = u_0$, $\Pi(A(t) y) = A(t) y$ for all $(t, y) \in \mathbb{R} \times F$, and
$\Pi(b(t)) = b(t)$ for all $t \in \mathbb{R}$, there exists $u \in C^{k+1}(\mathbb{R}, F)$ solving
$u(t_0) = u_0$ and $u'(t) = A(t) u(t) + b(t)$ with $\Pi(u(t)) = u(t)$ for every $t \in \mathbb{R}$.
-/
theorem exists_contDiff_linear_ode
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) {A : ℝ → F →L[ℝ] F} {b : ℝ → F}
    (hA : ContDiff ℝ (k : ℕ) A) (hb : ContDiff ℝ (k : ℕ) b)
    («Π» : F →L[ℝ] F) (t₀ : ℝ) (u₀ : F)
    (hP_u₀ : «Π» u₀ = u₀)
    (hP_A : ∀ t : ℝ, ∀ y : F, «Π» (A t y) = A t y)
    (hP_b : ∀ t : ℝ, «Π» (b t) = b t) :
    ∃ u : ℝ → F,
      u t₀ = u₀ ∧
      ContDiff ℝ (k + 1 : ℕ) u ∧
      (∀ t : ℝ, HasDerivAt u (A t (u t) + b t) t) ∧
      ∀ t : ℝ, «Π» (u t) = u t := by
  have hA_cont : Continuous A := hA.continuous
  have hb_cont : Continuous b := hb.continuous
  let uSeq : ℕ → ℝ → F := linearPicardIter A b t₀ u₀
  let d : ℕ → ℝ → F := fun m t ↦ uSeq (m + 1) t - uSeq m t
  let u : ℝ → F := fun t ↦ u₀ + ∑' m : ℕ, d m t
  have hd_cont : ∀ m : ℕ, Continuous (d m) := fun m ↦
    (continuous_linearPicardIter hA_cont hb_cont t₀ u₀ (m + 1)).sub
      (continuous_linearPicardIter hA_cont hb_cont t₀ u₀ m)
  have hunif : ∀ T ≥ (0 : ℝ),
      TendstoUniformlyOn uSeq u atTop (Set.Icc (t₀ - T) (t₀ + T)) ∧
        ContinuousOn u (Set.Icc (t₀ - T) (t₀ + T)) := by
    intro T hT
    obtain ⟨C_A, hC_A⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (t₀ - T) (t₀ + T)) hA_cont.continuousOn
    obtain ⟨C_0, hC_0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (t₀ - T) (t₀ + T)) (hd_cont 0).continuousOn
    let M_A : ℝ := max C_A 0
    let B₀ : ℝ := max C_0 0
    have hMA : 0 ≤ M_A := le_max_right C_A 0
    have hB₀ : 0 ≤ B₀ := le_max_right C_0 0
    have hA_le : ∀ s ∈ Set.Icc (t₀ - T) (t₀ + T), ‖A s‖ ≤ M_A :=
      fun s hs ↦ (hC_A s hs).trans (le_max_left C_A 0)
    have h0_le : ∀ s ∈ Set.Icc (t₀ - T) (t₀ + T), ‖d 0 s‖ ≤ B₀ :=
      fun s hs ↦ (hC_0 s hs).trans (le_max_left C_0 0)
    have hd_bound : ∀ m : ℕ, ∀ s ∈ Set.Icc (t₀ - T) (t₀ + T),
        ‖d m s‖ ≤ B₀ * (M_A * T) ^ m / (m.factorial : ℝ) := by
      intro m s hs
      have h1 := norm_linearPicardIter_diff_le hA_cont hb_cont t₀ u₀ hT hMA hA_le h0_le m s hs
      have hs_abs : |s - t₀| ≤ T := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hpow : (M_A * |s - t₀|) ^ m ≤ (M_A * T) ^ m :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs_abs hMA) m
      exact h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hB₀) (Nat.cast_nonneg _))
    have hsum : Summable (fun m : ℕ ↦ B₀ * (M_A * T) ^ m / (m.factorial : ℝ)) :=
      summable_const_mul_pow_div_factorial B₀ (M_A * T) (by positivity)
    have htsum_unif : TendstoUniformlyOn
        (fun N s ↦ ∑ m ∈ Finset.range N, d m s) (fun s ↦ ∑' m : ℕ, d m s)
        atTop (Set.Icc (t₀ - T) (t₀ + T)) :=
      tendstoUniformlyOn_tsum_nat hsum hd_bound
    have hu_contOn : ContinuousOn u (Set.Icc (t₀ - T) (t₀ + T)) :=
      continuousOn_const.add
        (continuousOn_tsum (fun m ↦ (hd_cont m).continuousOn) hsum hd_bound)
    have huSeq_unif : TendstoUniformlyOn uSeq u atTop (Set.Icc (t₀ - T) (t₀ + T)) := by
      rw [Metric.tendstoUniformlyOn_iff] at htsum_unif ⊢
      intro ε hε
      filter_upwards [htsum_unif ε hε] with N hN s hs
      have htel := linearPicardIter_telescope A b t₀ u₀ N s
      dsimp [u, uSeq, d] at hN htel ⊢
      rw [← htel, dist_add_left]
      exact hN s hs
    exact ⟨huSeq_unif, hu_contOn⟩
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro x
    let T : ℝ := |x - t₀| + 1
    have hT : 0 ≤ T := by positivity
    have hx_mem : Set.Icc (t₀ - T) (t₀ + T) ∈ 𝓝 x := by
      refine Icc_mem_nhds ?_ ?_
      · dsimp [T]
        linarith [neg_abs_le (x - t₀)]
      · dsimp [T]
        linarith [le_abs_self (x - t₀)]
    exact (hunif T hT).2.continuousAt hx_mem
  have hint_eq : ∀ t : ℝ, u t = u₀ + ∫ s in t₀..t, (A s (u s) + b s) := by
    intro t
    let T : ℝ := |t - t₀| + 1
    have hT : 0 ≤ T := by positivity
    have ht_mem : t ∈ Set.Icc (t₀ - T) (t₀ + T) := by
      dsimp [T]
      exact ⟨by linarith [neg_abs_le (t - t₀)], by linarith [le_abs_self (t - t₀)]⟩
    have ht0_mem : t₀ ∈ Set.Icc (t₀ - T) (t₀ + T) := ⟨by linarith, by linarith⟩
    have huIoc_sub : Set.uIoc t₀ t ⊆ Set.Icc (t₀ - T) (t₀ + T) :=
      Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht0_mem ht_mem)
    obtain ⟨C_A, hC_A⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (t₀ - T) (t₀ + T)) hA_cont.continuousOn
    let M_A : ℝ := max C_A 1
    have hMA_pos : 0 < M_A := lt_of_lt_of_le zero_lt_one (le_max_right C_A 1)
    have hA_le : ∀ s ∈ Set.Icc (t₀ - T) (t₀ + T), ‖A s‖ ≤ M_A :=
      fun s hs ↦ (hC_A s hs).trans (le_max_left C_A 1)
    have huSeq_pt : Tendsto (fun N ↦ uSeq (N + 1) t) atTop (𝓝 (u t)) :=
      ((hunif T hT).1.tendsto_at ht_mem).comp (tendsto_add_atTop_nat 1)
    have hint_lim : Tendsto
        (fun N ↦ u₀ + ∫ s in t₀..t, (A s (uSeq N s) + b s))
        atTop (𝓝 (u₀ + ∫ s in t₀..t, (A s (u s) + b s))) := by
      refine tendsto_const_nhds.add ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := ε / (2 * M_A * (T + 1))
      have hδ_pos : 0 < δ := div_pos hε (by positivity)
      have hunif_T := Metric.tendstoUniformlyOn_iff.mp (hunif T hT).1 δ hδ_pos
      filter_upwards [hunif_T] with N hN
      have hcont_N : Continuous (fun s ↦ A s (uSeq N s) + b s) :=
        (hA_cont.clm_apply (continuous_linearPicardIter hA_cont hb_cont t₀ u₀ N)).add hb_cont
      have hcont_u : Continuous (fun s ↦ A s (u s) + b s) :=
        (hA_cont.clm_apply hu_cont).add hb_cont
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        (hcont_N.intervalIntegrable t₀ t) (hcont_u.intervalIntegrable t₀ t)]
      have hdom : ∀ s ∈ Set.uIoc t₀ t,
          ‖(A s (uSeq N s) + b s) - (A s (u s) + b s)‖ ≤ M_A * δ := by
        intro s hs
        have hs_mem := huIoc_sub hs
        rw [add_sub_add_right_eq_sub, ← ContinuousLinearMap.map_sub]
        have hdist : ‖uSeq N s - u s‖ < δ := by
          simpa [dist_eq_norm, norm_sub_rev] using hN s hs_mem
        exact (ContinuousLinearMap.le_opNorm (A s) _).trans
          (mul_le_mul (hA_le s hs_mem) hdist.le (norm_nonneg _) hMA_pos.le)
      have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const hdom
      have habs_le : |t - t₀| ≤ T + 1 := by
        dsimp [T]
        linarith
      calc
        ‖∫ s in t₀..t, ((A s (uSeq N s) + b s) - (A s (u s) + b s))‖
            ≤ (M_A * δ) * |t - t₀| := hint_bound
        _ ≤ (M_A * δ) * (T + 1) :=
            mul_le_mul_of_nonneg_left habs_le (by positivity)
        _ = ε / 2 := by
            dsimp [δ]
            have hne1 : M_A ≠ 0 := hMA_pos.ne'
            have hne2 : T + 1 ≠ 0 := by positivity
            field_simp [hne1, hne2]
        _ < ε := half_lt_self hε
    exact tendsto_nhds_unique huSeq_pt hint_lim
  have hu_init : u t₀ = u₀ := by
    rw [hint_eq t₀, intervalIntegral.integral_same, add_zero]
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (A t (u t) + b t) t := by
    intro t
    have hg_cont : Continuous (fun s ↦ A s (u s) + b s) :=
      (hA_cont.clm_apply hu_cont).add hb_cont
    have hd_rhs : HasDerivAt (fun x ↦ u₀ + ∫ s in t₀..x, (A s (u s) + b s))
        (A t (u t) + b t) t :=
      ((hg_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt).const_add u₀
    have heq : u = fun x ↦ u₀ + ∫ s in t₀..x, (A s (u s) + b s) := funext hint_eq
    rwa [← heq] at hd_rhs
  have hu_diff : Differentiable ℝ u := fun t ↦ (hu_deriv t).differentiableAt
  have hderiv_eq : deriv u = fun t ↦ A t (u t) + b t :=
    funext fun t ↦ (hu_deriv t).deriv
  have hu_cd_boot : ∀ m ≤ k, ContDiff ℝ (m + 1 : ℕ) u := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.zero_add, Nat.cast_one, contDiff_one_iff_deriv, hderiv_eq]
      exact ⟨hu_diff, (hA_cont.clm_apply hu_cont).add hb_cont⟩
    | succ n ih =>
      intro hn_le
      have hu_n : ContDiff ℝ (n + 1 : ℕ) u := ih (Nat.le_of_succ_le hn_le)
      have hA_n : ContDiff ℝ (n + 1 : ℕ) A := hA.of_le (by exact_mod_cast hn_le)
      have hb_n : ContDiff ℝ (n + 1 : ℕ) b := hb.of_le (by exact_mod_cast hn_le)
      rw [show ((n + 1 + 1 : ℕ) : ℕ∞ω) = ((n + 1 : ℕ) : ℕ∞ω) + 1 from rfl,
        contDiff_succ_iff_deriv, hderiv_eq]
      exact ⟨hu_diff, by simp, (hA_n.clm_apply hu_n).add hb_n⟩
  have hu_proj : ∀ t : ℝ, «Π» (u t) = u t := by
    intro t
    have hg_cont : Continuous (fun s ↦ A s (u s) + b s) :=
      (hA_cont.clm_apply hu_cont).add hb_cont
    conv_lhs => rw [hint_eq t]
    rw [«Π».map_add, hP_u₀, ← «Π».intervalIntegral_comp_comm (hg_cont.intervalIntegrable t₀ t)]
    have hcongr : (∫ s in t₀..t, «Π» (A s (u s) + b s)) =
        ∫ s in t₀..t, (A s (u s) + b s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [«Π».map_add, hP_A s (u s), hP_b s]
    rw [hcongr, ← hint_eq t]
  exact ⟨u, hu_init, hu_cd_boot k le_rfl, hu_deriv, hu_proj⟩

/-! ### Stage-space projected linear ODE specialization and concrete witnesses -/

/-- Stage-space specialization of `exists_contDiff_linear_ode` on $E^r$ ($E$ a real Banach space)
with respect to a matrix stage operator $P \otimes I_E$ (`stageActionCLM P`): if $P u_0 = u_0$,
$P(A(t) Y) = A(t) Y$, and $P(b(t)) = b(t)$ hold under `stageAction P`, then the non-autonomous
stage differential equation $u'(t) = A(t) u(t) + b(t)$, $u(t_0) = u_0$ admits a global $C^{k+1}$
solution satisfying `stageAction P (u t) = u t` for all $t \in \mathbb{R}$. -/
theorem exists_stage_projected_linear_ode
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r : ℕ} (k : ℕ)
    {A : ℝ → (Fin r → E) →L[ℝ] (Fin r → E)} {b : ℝ → Fin r → E}
    (hA : ContDiff ℝ (k : ℕ) A) (hb : ContDiff ℝ (k : ℕ) b)
    (P : Matrix (Fin r) (Fin r) ℝ) (t₀ : ℝ) (u₀ : Fin r → E)
    (hP_u₀ : stageAction P u₀ = u₀)
    (hP_A : ∀ t : ℝ, ∀ Y : Fin r → E, stageAction P (A t Y) = A t Y)
    (hP_b : ∀ t : ℝ, stageAction P (b t) = b t) :
    ∃ u : ℝ → Fin r → E,
      u t₀ = u₀ ∧
      ContDiff ℝ (k + 1 : ℕ) u ∧
      (∀ t : ℝ, HasDerivAt u (A t (u t) + b t) t) ∧
      ∀ t : ℝ, stageAction P (u t) = u t :=
  exists_contDiff_linear_ode k hA hb (stageActionCLM P) t₀ u₀ hP_u₀ hP_A hP_b

/-- Concrete non-vacuous witness for `exists_smooth_tube_extension`: the singular scalar increment
map $\Phi(t, y, h) = (1 - y - h)^{-1}$, smooth only on the open half-space $\Omega = \{(t, y, h)
\mid y + h < 1\}$, extends for every $M \ge 1$ to a globally $C^M(\mathbb{R}^3, \mathbb{R})$ map
$\Phi_{\mathrm{ext}}$ that agrees with $(1 - y - h)^{-1}$ on a positive compact tube around
$[0, 1] \times \{0\} \times \{0\}$ (in particular $\Phi_{\mathrm{ext}}(0, 0, 0) = 1$) and is
uniformly state-Lipschitz. -/
theorem exists_reciprocal_increment_tube_extension (M : ℕ) (hM : 1 ≤ M) :
    ∃ (rTube hTube lipConst : ℝ) (phiExt : ℝ → ℝ → ℝ → ℝ),
      0 < rTube ∧
      hTube ∈ Set.Ioc (0 : ℝ) 1 ∧
      0 ≤ lipConst ∧
      ContDiff ℝ (M : ℕ) (fun x : ℝ × ℝ × ℝ ↦ phiExt x.1 x.2.1 x.2.2) ∧
      phiExt 0 0 0 = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, |y| ≤ rTube →
        ∀ h ∈ Set.Icc (-hTube) hTube,
          y + h < 1 ∧ phiExt t y h = (1 - y - h)⁻¹) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ y₂ : ℝ,
        |y₁| ≤ rTube → |y₂| ≤ rTube →
        ∀ h ∈ Set.Icc (0 : ℝ) hTube,
          |phiExt t y₁ h - phiExt t y₂ h| ≤ lipConst * |y₁ - y₂|) := by
  let Ω : Set (ℝ × ℝ × ℝ) := {x | x.2.1 + x.2.2 < 1}
  have hΩ_open : IsOpen Ω :=
    isOpen_lt (continuous_snd.fst.add continuous_snd.snd) continuous_const
  have hΩ_curve : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t, (0 : ℝ), (0 : ℝ)) ∈ Ω := by
    intro _ _
    dsimp [Ω]
    norm_num
  have hΦ : ContDiffOn ℝ (M : ℕ) (fun x : ℝ × ℝ × ℝ ↦ (1 - x.2.1 - x.2.2)⁻¹) Ω := by
    refine ((contDiffOn_const.sub contDiffOn_snd.fst).sub contDiffOn_snd.snd).inv ?_
    intro x hx
    dsimp [Ω] at hx
    linarith
  obtain ⟨ρ_tube, h_tube, L_Φ, Φ_ext, hρ, hh, hL, hcd, hagree, hlip⟩ :=
    exists_smooth_tube_extension (Φ := fun _ y h ↦ (1 - y - h)⁻¹)
      M hM zero_lt_one zero_lt_one hΩ_open contDiff_const hΩ_curve hΦ
  have h000 : Φ_ext 0 0 0 = 1 := by
    have hval := (hagree 0 ⟨le_rfl, zero_le_one⟩ 0 (by simp [hρ.le])
      0 ⟨by linarith [hh.1], hh.1.le⟩).2
    norm_num at hval
    exact hval
  refine ⟨ρ_tube, h_tube, L_Φ, Φ_ext, hρ, hh, hL, hcd, h000, ?_, ?_⟩
  · intro t ht y hy h hh_mem
    have hy' : ‖y - (0 : ℝ)‖ ≤ ρ_tube := by simpa [Real.norm_eq_abs] using hy
    exact hagree t ht y hy' h hh_mem
  · intro t ht y₁ y₂ hy₁ hy₂ h hh_mem
    have hy₁' : ‖y₁ - (0 : ℝ)‖ ≤ ρ_tube := by simpa [Real.norm_eq_abs] using hy₁
    have hy₂' : ‖y₂ - (0 : ℝ)‖ ≤ ρ_tube := by simpa [Real.norm_eq_abs] using hy₂
    simpa [Real.norm_eq_abs] using hlip t ht y₁ y₂ hy₁' hy₂' h hh_mem

/-- Concrete non-vacuous witness for `exists_stage_projected_linear_ode`: on $\mathbb{R}^2$ with
rank-one stage projector $P = \mathrm{diag}(1, 0)$, non-autonomous operator family
$A(t) = 2 t \cdot (P \otimes I_{\mathbb{R}})$, and forcing $b(t) = (2 t, 0)^\top$, the projected
initial value problem $u(0) = 0$, $u'(t) = A(t) u(t) + b(t)$ admits for every $k \in \mathbb{N}$ a
global $C^{k+1}$ solution $u$ left invariant by `stageAction P` whose closed form is uniquely
identified as $u(t) = (e^{t^2} - 1, 0)^\top$. -/
theorem exists_rankOne_stage_linear_ode_closed_form (k : ℕ) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let A : ℝ → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := fun t ↦ (2 * t) • stageActionCLM P
    let b : ℝ → Fin 2 → ℝ := fun t ↦ ![2 * t, 0]
    ∃ u : ℝ → Fin 2 → ℝ,
      u 0 = 0 ∧
      ContDiff ℝ (k + 1 : ℕ) u ∧
      (∀ t : ℝ, HasDerivAt u (A t (u t) + b t) t) ∧
      (∀ t : ℝ, stageAction P (u t) = u t) ∧
      ∀ t : ℝ, u t = ![Real.exp (t ^ 2) - 1, 0] := by
  intro P A b
  have hP_idem : P * P = P := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_cd : ContDiff ℝ (k : ℕ) A :=
    (contDiff_const.mul contDiff_id).smul contDiff_const
  have hb_cd : ContDiff ℝ (k : ℕ) b := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa [b] using contDiff_const.mul contDiff_id
    · simpa [b] using contDiff_const
  have hP_u0 : stageAction P (0 : Fin 2 → ℝ) = 0 := stageAction_zero P
  have hP_A : ∀ t : ℝ, ∀ Y : Fin 2 → ℝ, stageAction P (A t Y) = A t Y := by
    intro t Y
    dsimp [A]
    rw [FunLike.coe_smul, Pi.smul_apply, stageActionCLM_apply, stageAction_smul,
      ← stageAction_mul, hP_idem]
  have hP_b : ∀ t : ℝ, stageAction P (b t) = b t := by
    intro t
    ext i
    fin_cases i
    · simp [P, b, Fin.sum_univ_two]
    · simp [P, b, Fin.sum_univ_two]
  obtain ⟨u, hu0, hucd, huderiv, huproj⟩ :=
    exists_stage_projected_linear_ode k hA_cd hb_cd P 0 0 hP_u0 hP_A hP_b
  refine ⟨u, hu0, hucd, huderiv, huproj, fun t ↦ ?_⟩
  have hu1 : ∀ s : ℝ, u s 1 = 0 := by
    intro s
    have hcomp := congr_fun (huproj s) 1
    simpa [P, Fin.sum_univ_two] using hcomp.symm
  have hu0_deriv : ∀ s : ℝ, HasDerivAt (fun x ↦ u x 0) (2 * s * u s 0 + 2 * s) s := by
    intro s
    let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
    have hd : HasDerivAt (fun x ↦ u x 0) ((A s (u s) + b s) 0) s :=
      π₀.hasFDerivAt.comp_hasDerivAt s (huderiv s)
    have hv : (A s (u s) + b s) 0 = 2 * s * u s 0 + 2 * s := by
      simp [A, P, b, Fin.sum_univ_two]
    rwa [hv] at hd
  let w : ℝ → ℝ := fun s ↦ Real.exp (-(s ^ 2)) * (u s 0 + 1)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w 0 s := by
    intro s
    have hd_sq : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-(2 * s)) s := by
      have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s ^ (2 - 1)) s := hasDerivAt_pow 2 s
      convert hd_pow.neg using 1
      ring
    have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2)))
        (Real.exp (-(s ^ 2)) * (-(2 * s))) s := hd_sq.exp
    have hd_u1 : HasDerivAt (fun x : ℝ ↦ u x 0 + 1) (2 * s * u s 0 + 2 * s) s :=
      (hu0_deriv s).add_const 1
    convert hd_exp.mul hd_u1 using 1
    ring
  have hw_const : w t = w 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
      (fun s ↦ (hw_deriv s).deriv) t 0
  have hw0 : w 0 = 1 := by
    simp [w, hu0]
  have hu0_eq : u t 0 = Real.exp (t ^ 2) - 1 := by
    have hmul : Real.exp (t ^ 2) * w t = Real.exp (t ^ 2) * 1 := by
      rw [hw_const, hw0]
    have hexp_cancel : Real.exp (t ^ 2) * w t = u t 0 + 1 := by
      dsimp [w]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  ext i
  fin_cases i
  · simpa using hu0_eq
  · simpa using hu1 t

end NumericalAnalysis
