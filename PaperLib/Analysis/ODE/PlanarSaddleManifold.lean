module

public import PaperLib.Analysis.ODE.PlanarSeparatrix
public import Mathlib.Analysis.ODE.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.ODE.Transform
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.LyapunovPerron.Local

/-!
# Local $C^1$ Invariant Manifolds and Separatrices for Planar Saddles

Existence, flow invariance, and uniqueness of local $C^1$ separatrices for planar singular
first-order ordinary differential equations
$$
  G(x, y)\,y'(x) = F(x, y)
$$
and planar $C^1$ vector fields $V = (V_1, V_2)$ near a hyperbolic saddle equilibrium $(x_0, y_0)$
with $F(x_0, y_0) = G(x_0, y_0) = 0$, linearizations $DG(x_0, y_0)(u, v) = a u + b v$ and
$DF(x_0, y_0)(u, v) = c u + d v$, characteristic slope $m$ solving $b m^2 + (a - d) m - c = 0$
with $a + b m \neq 0$, and negative characteristic ratio $\beta = (d - b m) / (a + b m) < 0$.

Unlike the real-analytic Briot--Bouquet construction in `PlanarSeparatrix`, $C^1$ existence is
established via the Lyapunov--Perron local stable manifold theorem
(`TauCeti.Analysis.ODE.LyapunovPerron.Local`): rescaling $(G, F)$ by $-(a + b m)^{-1}$ turns the
characteristic direction $(1, m)$ into an eigenvalue $-1 < 0$ and the transverse eigenvector
$(-b, a + b m - d)$ into an eigenvalue $-\beta > 0$, conjugating the linearized system to a
diagonal exponential dichotomy and lifting the resulting $C^1$ invariant graph back to $(x, y(x))$
via the $1$-dimensional inverse function theorem. When $F$ and $G$ are $C^2$, combining $C^1$
existence with the one-sided $C^1$ uniqueness theorems of `PlanarSeparatrix` yields two-sided
uniqueness of the $C^1$ separatrix germ (and automatic analyticity when $F, G$ are real-analytic).

## Main declarations

- `ODE.IsPlanarC1SingularSol` (`isPlanarC1SingularSol_def`, `isPlanarC1SingularSol_iff`,
  `.contDiffAt`, `.eval`, `.deriv`, `.eventually_eq`, `.congr_of_eventuallyEq`,
  `ODE.IsPlanarSingularSol.isPlanarC1SingularSol`).
- `ODE.exists_planarC1Field_separatrix_isIntegralCurve` and `ODE.exists_planarC1Field_separatrix`:
  $C^1$ separatrix and invariant-graph integral curves for a planar $C^1$ saddle vector field.
- `ODE.exists_isPlanarC1SingularSol_of_planarSaddle`: $C^1$ existence of planar saddle
  separatrices for $C^1$ equations $G(x, y)\,y'(x) = F(x, y)$.
- `ODE.exists_unique_isPlanarC1SingularSol_of_planarSaddle` and
  `ODE.isPlanarSingularSol_of_isPlanarC1SingularSol_of_analyticAt`: $C^2$ two-sided germ
  uniqueness and real-analytic regularity upgrade.
- Saddle and non-saddle witnesses: `ODE.isPlanarC1SingularSol_linearSaddle_witness`,
  `ODE.eventuallyEq_linearSaddle_witness`, `ODE.planarC1Field_separatrix_linear_witness`,
  `ODE.isPlanarC1SingularSol_nonlinearSaddle_witness`,
  `ODE.eventuallyEq_nonlinearSaddle_witness`, `ODE.isPlanarC1SingularSol_nonC2_saddle_witness`,
  `ODE.not_unique_isPlanarC1SingularSol_starNode_witness`,
  `ODE.not_unique_isPlanarC1SingularSol_nodeTwo_witness`.

## References

* V. Vasyunin, *Some extremal problems for martingale transforms. II*, arXiv:2507.09332 (2025)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Planar $C^1$ Singular ODE Solution Predicate and API -/

section PredicateAPI

/-- A function `y : ℝ → ℝ` is a $C^1$ solution of the planar singular ODE
`G(x, y) * y'(x) = F(x, y)` through `(x₀, y₀)` with slope `m` if `y` is $C^1$ at `x₀`,
`y x₀ = y₀`, `deriv y x₀ = m`, and `G (x, y x) * deriv y x = F (x, y x)` on a neighborhood of
`x₀`. -/
def IsPlanarC1SingularSol (F G : ℝ × ℝ → ℝ) (x₀ y₀ m : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffAt ℝ 1 y x₀ ∧ y x₀ = y₀ ∧ deriv y x₀ = m ∧
    ∀ᶠ x in 𝓝 x₀, G (x, y x) * deriv y x = F (x, y x)

theorem isPlanarC1SingularSol_def (F G : ℝ × ℝ → ℝ) (x₀ y₀ m : ℝ) (y : ℝ → ℝ) :
    IsPlanarC1SingularSol F G x₀ y₀ m y =
      (ContDiffAt ℝ 1 y x₀ ∧ y x₀ = y₀ ∧ deriv y x₀ = m ∧
        ∀ᶠ x in 𝓝 x₀, G (x, y x) * deriv y x = F (x, y x)) := rfl

@[simp, grind =]
theorem isPlanarC1SingularSol_iff {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y : ℝ → ℝ} :
    IsPlanarC1SingularSol F G x₀ y₀ m y ↔
      ContDiffAt ℝ 1 y x₀ ∧ y x₀ = y₀ ∧ deriv y x₀ = m ∧
        ∀ᶠ x in 𝓝 x₀, G (x, y x) * deriv y x = F (x, y x) := Iff.rfl

theorem IsPlanarC1SingularSol.contDiffAt {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hy : IsPlanarC1SingularSol F G x₀ y₀ m y) : ContDiffAt ℝ 1 y x₀ := hy.1

theorem IsPlanarC1SingularSol.eval {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hy : IsPlanarC1SingularSol F G x₀ y₀ m y) : y x₀ = y₀ := hy.2.1

theorem IsPlanarC1SingularSol.deriv {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hy : IsPlanarC1SingularSol F G x₀ y₀ m y) : _root_.deriv y x₀ = m := hy.2.2.1

theorem IsPlanarC1SingularSol.eventually_eq {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hy : IsPlanarC1SingularSol F G x₀ y₀ m y) :
    ∀ᶠ x in 𝓝 x₀, G (x, y x) * _root_.deriv y x = F (x, y x) := hy.2.2.2

/-- Being a $C^1$ solution of a planar singular ODE depends only on the germ at `x₀`. -/
theorem IsPlanarC1SingularSol.congr_of_eventuallyEq {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ}
    {y y' : ℝ → ℝ} (hy : IsPlanarC1SingularSol F G x₀ y₀ m y) (hyy' : y' =ᶠ[𝓝 x₀] y) :
    IsPlanarC1SingularSol F G x₀ y₀ m y' := by
  refine ⟨hy.contDiffAt.congr_of_eventuallyEq hyy', hyy'.eq_of_nhds.trans hy.eval,
    hyy'.deriv.eq_of_nhds.trans hy.deriv, ?_⟩
  filter_upwards [hy.eventually_eq, hyy', hyy'.deriv] with x hx hyx hdx
  rw [hyx, hdx, hx]

/-- Every real-analytic singular ODE solution is in particular a $C^1$ singular ODE solution. -/
theorem IsPlanarSingularSol.isPlanarC1SingularSol {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hy : IsPlanarSingularSol F G x₀ y₀ m y) : IsPlanarC1SingularSol F G x₀ y₀ m y :=
  ⟨hy.analyticAt.contDiffAt.of_le le_top, hy.eval, hy.deriv, hy.eventually_eq⟩

private lemma IsPlanarC1SingularSol.tendsto_slope {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ} {y : ℝ → ℝ}
    (hy : IsPlanarC1SingularSol F G x₀ y₀ m y) :
    Tendsto (fun x ↦ (y x - y₀) / (x - x₀)) (𝓝[≠] x₀) (𝓝 m) := by
  have hd : HasDerivAt y m x₀ := by
    rw [← hy.deriv]
    exact (hy.contDiffAt.differentiableAt one_ne_zero).hasDerivAt
  exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun x ↦ by
    simp [slope_def_field, hy.eval]

private lemma IsPlanarC1SingularSol.eventually_diff_sol {F G : ℝ × ℝ → ℝ} {x₀ y₀ m : ℝ}
    {y : ℝ → ℝ} (hy : IsPlanarC1SingularSol F G x₀ y₀ m y) :
    ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ y x ∧ G (x, y x) * _root_.deriv y x = F (x, y x) := by
  have hdiff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ y x :=
    (hy.contDiffAt.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt one_ne_zero
  exact hdiff.and hy.eventually_eq

end PredicateAPI

/-! ### 2. Diagonal Exponential Dichotomy and Local Stable Graph Tangency -/

section DiagonalManifold

private noncomputable def diagLinear (β : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((-β) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private noncomputable def fstProj : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0

@[simp]
private lemma diagLinear_apply (β : ℝ) (z : ℝ × ℝ) : diagLinear β z = (-z.1, -β * z.2) := rfl

@[simp]
private lemma fstProj_apply (z : ℝ × ℝ) : fstProj z = (z.1, 0) := rfl

private lemma isIdempotentElem_fstProj : IsIdempotentElem fstProj :=
  ContinuousLinearMap.ext fun z ↦ by simp

private lemma commute_diagLinear_fstProj (β : ℝ) : Commute (diagLinear β) fstProj :=
  ContinuousLinearMap.ext fun z ↦ by simp

private lemma exp_smul_diagLinear_fstProj (β t : ℝ) (z : ℝ × ℝ) :
    NormedSpace.exp (t • diagLinear β) (fstProj z) = Real.exp (-t) • fstProj z := by
  have heig : (t • diagLinear β) (fstProj z) = (-t) • fstProj z := by
    ext <;> simp
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • diagLinear β) heig,
    Real.exp_eq_exp_ℝ]

private lemma exp_smul_diagLinear_sub_fstProj (β t : ℝ) (z : ℝ × ℝ) :
    NormedSpace.exp (t • diagLinear β) (z - fstProj z) = Real.exp (-β * t) • (z - fstProj z) := by
  have heig : (t • diagLinear β) (z - fstProj z) = (-β * t) • (z - fstProj z) := by
    ext <;> simp; ring
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • diagLinear β) heig,
    Real.exp_eq_exp_ℝ]

private lemma diagLinear_hs {β : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (z : ℝ × ℝ) :
    ‖NormedSpace.exp (t • diagLinear β) (fstProj z)‖ ≤
      ((1 : ℝ≥0) : ℝ) * Real.exp (-(α : ℝ) * t) * ‖z‖ := by
  rw [exp_smul_diagLinear_fstProj, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnorm : ‖fstProj z‖ ≤ ‖z‖ := by
    rw [Prod.norm_def, Prod.norm_def, fstProj_apply, norm_zero, max_eq_left (norm_nonneg z.1)]
    exact le_max_left _ _
  have hexp : Real.exp (-t) ≤ Real.exp (-(α : ℝ) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc Real.exp (-t) * ‖fstProj z‖
      ≤ Real.exp (-(α : ℝ) * t) * ‖z‖ :=
        mul_le_mul hexp hnorm (norm_nonneg _) (Real.exp_pos _).le
    _ = ((1 : ℝ≥0) : ℝ) * Real.exp (-(α : ℝ) * t) * ‖z‖ := by simp

private lemma diagLinear_hu {β : ℝ} {α : ℝ≥0} (hαβ : (α : ℝ) ≤ -β)
    (t : ℝ) (ht : t ≤ 0) (z : ℝ × ℝ) :
    ‖NormedSpace.exp (t • diagLinear β) (z - fstProj z)‖ ≤
      ((1 : ℝ≥0) : ℝ) * Real.exp ((α : ℝ) * t) * ‖z‖ := by
  rw [exp_smul_diagLinear_sub_fstProj, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnorm : ‖z - fstProj z‖ ≤ ‖z‖ := by
    rw [Prod.norm_def, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, fstProj_apply, sub_self,
      sub_zero, norm_zero, max_eq_right (norm_nonneg z.2)]
    exact le_max_right _ _
  have hexp : Real.exp (-β * t) ≤ Real.exp ((α : ℝ) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc Real.exp (-β * t) * ‖z - fstProj z‖
      ≤ Real.exp ((α : ℝ) * t) * ‖z‖ :=
        mul_le_mul hexp hnorm (norm_nonneg _) (Real.exp_pos _).le
    _ = ((1 : ℝ≥0) : ℝ) * Real.exp ((α : ℝ) * t) * ‖z‖ := by simp

private lemma exists_diag_remainder_ball {N : ℝ × ℝ → ℝ × ℝ} {α : ℝ≥0} (hα : 0 < α)
    (hN : ContDiffAt ℝ 1 N 0) (hN' : HasFDerivAt N (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0) :
    ∃ r > 0, ∃ ρ₁ > 0,
      2 * (1 : ℝ≥0) * (α / 16 * 2) < α ∧
      LipschitzOnWith (α / 16) N (closedBall 0 r) ∧
      (∀ z ∈ ball (0 : ℝ × ℝ) r, HasFDerivAt N (fderiv ℝ N z) z) ∧
      UniformContinuousOn (fderiv ℝ N) (ball (0 : ℝ × ℝ) r) ∧
      ((1 : ℝ≥0) : ℝ) / (1 - 2 * (1 : ℝ≥0) * (((α / 16 : ℝ≥0) : ℝ) * 2) / α) = 4 / 3 ∧
      (4 / 3 : ℝ) * ρ₁ < r := by
  let ε : ℝ≥0 := α / 16
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : 2 * (1 : ℝ≥0) * (ε * 2) < α := by
    apply NNReal.coe_lt_coe.1
    dsimp [ε]
    have hαR : (0 : ℝ) < α := hα
    linarith
  obtain ⟨s₁, hs₁, hNs₁⟩ :=
    (hN.hasStrictFDerivAt hN' one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt ε
      (by simpa using hε)
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.mem_nhds_iff.1 hs₁
  obtain ⟨r₂, hr₂, hr₂_cd⟩ := Metric.eventually_nhds_iff_ball.1 (hN.eventually (by norm_num))
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
  have hN_lip : LipschitzOnWith ε N (closedBall 0 r) :=
    hNs₁.mono ((closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))).trans
      hr₁s)
  have hball_r₂ : closedBall (0 : ℝ × ℝ) r ⊆ ball (0 : ℝ × ℝ) r₂ :=
    closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂))
  have hN_cdOn : ContDiffOn ℝ 1 N (ball (0 : ℝ × ℝ) r₂) :=
    fun z hz ↦ (hr₂_cd z hz).contDiffWithinAt
  have hNd : ∀ z ∈ ball (0 : ℝ × ℝ) r, HasFDerivAt N (fderiv ℝ N z) z := fun z hz ↦
    ((hr₂_cd z (ball_subset_closedBall.trans hball_r₂ hz)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hN'_uc : UniformContinuousOn (fderiv ℝ N) (ball (0 : ℝ × ℝ) r) := by
    have hcont : ContinuousOn (fderiv ℝ N) (ball (0 : ℝ × ℝ) r₂) :=
      hN_cdOn.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    exact ((isCompact_closedBall (0 : ℝ × ℝ) r).uniformContinuousOn_of_continuous
      (hcont.mono hball_r₂)).mono ball_subset_closedBall
  have hε_coe : (ε : ℝ) = (α : ℝ) / 16 := by simp [ε]
  have hC₀_val : ((1 : ℝ≥0) : ℝ) / (1 - 2 * (1 : ℝ≥0) * ((ε : ℝ) * 2) / α) = 4 / 3 := by
    have hαR : (0 : ℝ) < α := hα
    rw [NNReal.coe_one, hε_coe]
    field_simp [hαR.ne']
    ring
  obtain ⟨ρ₁, hρ₁, hρ₁_lt⟩ := exists_pos_mul_lt hr (4 / 3 : ℝ)
  exact ⟨r, hr, ρ₁, hρ₁, hsmall, hN_lip, hNd, hN'_uc, hC₀_val, hρ₁_lt⟩

private lemma inv_traj_of_localStableGraphMap {W N g : ℝ × ℝ → ℝ × ℝ} {β r ρ₁ : ℝ} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1) (hαβ : (α : ℝ) ≤ -β) (hr : 0 < r) (hρ₁ : 0 < ρ₁)
    (hW_eq : ∀ z, diagLinear β z + N z = W z) (hN0 : N 0 = 0)
    (hN_lip : LipschitzOnWith (α / 16) N (closedBall 0 r))
    (hsmall : 2 * (1 : ℝ≥0) * (α / 16 * 2) < α)
    (hC₀_val : ((1 : ℝ≥0) : ℝ) / (1 - 2 * (1 : ℝ≥0) * (((α / 16 : ℝ≥0) : ℝ) * 2) / α) = 4 / 3)
    (hρ₁_lt : (4 / 3 : ℝ) * ρ₁ < r)
    (hg : g = ContinuousLinearMap.localStableGraphMap (diagLinear β) fstProj N r
      (diagLinear_hs (β := β) hα1) (diagLinear_hu (β := β) hαβ) hr.le hN_lip hsmall) :
    ∀ u : ℝ, |u| < ρ₁ / 2 → ∃ z : ℝ → ℝ × ℝ,
      IsIntegralCurveOn z (fun _ ↦ W) (Ici 0) ∧ z 0 = (u, (g (u, 0)).2) ∧
      Tendsto z atTop (𝓝 0) ∧
      ∀ t ≥ 0, (z t).2 = (g ((z t).1, 0)).2 ∧ |(z t).1| ≤ 2 * |u| := by
  subst hg
  intro u hu_lt
  let hs := diagLinear_hs (β := β) hα1
  let hu := diagLinear_hu (β := β) hαβ
  let g' := ContinuousLinearMap.localStableGraphMap (diagLinear β) fstProj N r hs hu hr.le
    hN_lip hsmall
  let φ : ℝ → ℝ := fun u ↦ (g' (u, 0)).2
  let ε : ℝ≥0 := α / 16
  have hε_coe : (ε : ℝ) = (α : ℝ) / 16 := by simp [ε]
  have hg_P : ∀ z, fstProj (g' z) = 0 :=
    ContinuousLinearMap.apply_localStableGraphMap hs hu hr.le hN_lip hsmall
      isIdempotentElem_fstProj (commute_diagLinear_fstProj β)
  have hg_pair : g' (u, 0) = (0, φ u) := by
    have h1 := congrArg Prod.fst (hg_P (u, 0))
    simp only [fstProj_apply] at h1
    exact Prod.ext h1 rfl
  have hg_map : ∀ z, g' (fstProj z) = g' z :=
    ContinuousLinearMap.localStableGraphMap_map hs hu hr.le hN_lip hsmall
      isIdempotentElem_fstProj
  have hρ₁_le : ((1 : ℝ≥0) : ℝ) / (1 - 2 * (1 : ℝ≥0) * ((ε : ℝ) * 2) / α) * ρ₁ ≤ r := by
    rw [hC₀_val]; exact hρ₁_lt.le
  have hset := ContinuousLinearMap.setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image
    hs hu hr.le hN_lip hsmall hN0 isIdempotentElem_fstProj (commute_diagLinear_fstProj β) hρ₁_le
  have hfield : (fun (_ : ℝ) z ↦ diagLinear β z + N z) = fun _ z ↦ W z := by
    funext _ z; exact hW_eq z
  have hmem_lhs : (u, 0) + g' (u, 0) ∈
      (fun v ↦ v + g' v) '' (Set.range fstProj ∩ closedBall 0 ρ₁) := by
    refine ⟨(u, 0), ⟨⟨(u, 0), rfl⟩, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
    simpa using (hu_lt.le.trans (by linarith : ρ₁ / 2 ≤ ρ₁))
  rw [← hset, hfield] at hmem_lhs
  obtain ⟨⟨z, hz_ic, hz0_raw, hmaps⟩, -⟩ := hmem_lhs
  have hz0 : z 0 = (u, φ u) := by rw [hz0_raw, hg_pair]; ext <;> simp
  have hcone : |φ u| ≤ |u| := by
    have hnb := ContinuousLinearMap.norm_localStableGraphMap_le hs hu hr.le hN_lip hsmall hN0
      (u, 0)
    have hαR : (0 : ℝ) < α := hα
    have hle_one : 2 * (1 : ℝ≥0) * (ε * 2) / α ≤ 1 := by
      apply NNReal.coe_le_coe.1; push_cast; rw [hε_coe]; field_simp [hαR.ne']; norm_num
    have hcoef : ((2 * (1 : ℝ≥0) * (ε * 2) / α *
        ((1 : ℝ≥0) / (1 - 2 * (1 : ℝ≥0) * (ε * 2) / α)) : ℝ≥0) : ℝ) = 1 / 3 := by
      rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub hle_one]
      push_cast; rw [hε_coe]; field_simp [hαR.ne']; norm_num
    have hnorm_g : ‖g' (u, 0)‖ = |φ u| := by
      rw [hg_pair, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; simp [abs_zero]
    have hnorm_u : ‖((u, (0 : ℝ)) : ℝ × ℝ)‖ = |u| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    change ‖g' (u, 0)‖ ≤ _ at hnb
    rw [hcoef, hnorm_g, hnorm_u] at hnb
    linarith [abs_nonneg u]
  have hnorm_z0 : ‖z 0‖ = |u| := by
    rw [hz0, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_eq_left hcone
  have hzt_bd : ∀ t ≥ 0, ‖z t‖ ≤ 2 * |u| := fun t ht ↦ by
    have hMlip := hN_lip.comp_radialRetraction hr.le
    have hz_cut : IsIntegralCurveOn z
        (fun _ w ↦ diagLinear β w + (N ∘ TauCeti.radialRetraction r) w) (Ici 0) :=
      (ContinuousLinearMap.isIntegralCurveOn_comp_radialRetraction_iff hmaps).1 (hfield ▸ hz_ic)
    have hB : ∀ s ∈ Ici (0 : ℝ), ‖z s‖ ≤ r := fun s hs' ↦ mem_closedBall_zero_iff.1 (hmaps hs')
    have hsmall' : (2 : ℝ) * (1 : ℝ≥0) * (ε * 2 : ℝ≥0) < (α : ℝ) - 0 := by
      rw [sub_zero]; exact_mod_cast hsmall
    have hbd := ContinuousLinearMap.norm_le_of_isIntegralCurveOn_of_bounded hs hu hMlip
      (by simp [hN0]) isIdempotentElem_fstProj (commute_diagLinear_fstProj β) (β := 0) le_rfl
      hsmall' hz_cut hB ht
    rw [sub_zero, show ((1 : ℝ≥0) : ℝ) / (1 - 2 * (1 : ℝ≥0) * ((ε * 2 : ℝ≥0) : ℝ) / α) =
      4 / 3 from hC₀_val, neg_zero, zero_mul, Real.exp_zero, mul_one, hnorm_z0] at hbd
    linarith [abs_nonneg u]
  have hz_lim : Tendsto z atTop (𝓝 0) :=
    ContinuousLinearMap.tendsto_of_isIntegralCurveOn_mapsTo_closedBall hs hu hN_lip hsmall
      hN0 isIdempotentElem_fstProj (commute_diagLinear_fstProj β) (hfield ▸ hz_ic) hmaps
  refine ⟨z, hz_ic, hz0, hz_lim, fun t ht ↦ ?_⟩
  have hPzt : ‖fstProj (z t)‖ ≤ ρ₁ := by
    have h1 : ‖fstProj (z t)‖ = |(z t).1| := by simp [Prod.norm_def, Real.norm_eq_abs]
    have h2 : |(z t).1| ≤ ‖z t‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
    exact (h1.trans_le h2).trans ((hzt_bd t ht).trans_lt (by linarith)).le
  have hz_shift : IsIntegralCurveOn (fun s ↦ z (s + t)) (fun _ ↦ W) (Ici 0) := fun s hs' ↦ by
    have hd_add : HasDerivWithinAt (fun x : ℝ ↦ x + t) 1 (Ici 0) s :=
      ((hasDerivAt_id' s).add_const t).hasDerivWithinAt
    have hmap : MapsTo (fun x : ℝ ↦ x + t) (Ici 0) (Ici 0) := fun w hw ↦
      add_nonneg (mem_Ici.mp hw) ht
    simpa [Function.comp_def, smul_eq_mul, one_smul] using
      (hz_ic (s + t) (add_nonneg hs' ht)).scomp s hd_add hmap
  have hmem : z t ∈ (fun v ↦ v + g' v) '' (Set.range fstProj ∩ closedBall 0 ρ₁) := by
    rw [← hset, hfield]
    exact ⟨⟨fun s ↦ z (s + t), hz_shift, by simp, fun s hs' ↦ hmaps (add_nonneg hs' ht)⟩, hPzt⟩
  rcases hmem with ⟨v, ⟨⟨w, rfl⟩, -⟩, hzv⟩
  have hv_eq : fstProj w = fstProj (z t) := by
    have hP_app := congrArg fstProj hzv
    have hPP : fstProj (fstProj w) = fstProj w := DFunLike.congr_fun isIdempotentElem_fstProj.eq w
    rwa [map_add, hg_P, add_zero, hPP] at hP_app
  have hz_eq : z t = fstProj (z t) + g' (fstProj (z t)) := by rw [← hv_eq, ← hzv]
  have hz_snd : (z t).2 = φ (z t).1 := by
    have h2 := congrArg Prod.snd hz_eq
    have hP_val : fstProj (z t) = ((z t).1, 0) := rfl
    rw [hP_val] at h2
    simpa [φ] using h2
  have hz_fst : |(z t).1| ≤ 2 * |u| := by
    have hle : |(z t).1| ≤ ‖z t‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
    exact hle.trans (hzt_bd t ht)
  exact ⟨hz_snd, hz_fst⟩

private lemma exists_local_diag_manifold {W : ℝ × ℝ → ℝ × ℝ} {β : ℝ} (hβ : β < 0)
    (hW : ContDiffAt ℝ 1 W 0) (hW0 : W 0 = 0) (hdW : HasFDerivAt W (diagLinear β) 0) :
    ∃ φ : ℝ → ℝ, ∃ ρ > 0,
      ContDiffAt ℝ 1 φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 = 0 ∧
      (∀ u, |u| < ρ → ContDiffAt ℝ 1 φ u) ∧
      (∀ u, |u| < ρ → (W (u, φ u)).2 = (W (u, φ u)).1 * deriv φ u) ∧
      ∀ u, |u| < ρ → ∃ z : ℝ → ℝ × ℝ,
        IsIntegralCurveOn z (fun _ ↦ W) (Ici 0) ∧ z 0 = (u, φ u) ∧
        Tendsto z atTop (𝓝 0) ∧ ∀ t ≥ 0, (z t).2 = φ (z t).1 ∧ |(z t).1| ≤ 2 * |u| := by
  let N : ℝ × ℝ → ℝ × ℝ := fun z ↦ W z - diagLinear β z
  have hN : ContDiffAt ℝ 1 N 0 := hW.sub (diagLinear β).contDiff.contDiffAt
  have hN0 : N 0 = 0 := by simp [N, hW0]
  have hN' : HasFDerivAt N (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
    simpa only [N, Pi.sub_def, sub_self] using hdW.sub (diagLinear β).hasFDerivAt
  let α : ℝ≥0 := min 1 ⟨-β, by linarith⟩
  have hα : 0 < α := lt_min zero_lt_one (by exact_mod_cast neg_pos.mpr hβ)
  have hα1 : (α : ℝ) ≤ 1 := by exact_mod_cast min_le_left (1 : ℝ≥0) ⟨-β, by linarith⟩
  have hαβ : (α : ℝ) ≤ -β := by exact_mod_cast min_le_right (1 : ℝ≥0) ⟨-β, by linarith⟩
  obtain ⟨r, hr, ρ₁, hρ₁, hsmall, hN_lip, hNd, hN'_uc, hC₀_val, hρ₁_lt⟩ :=
    exists_diag_remainder_ball hα hN hN'
  let g := ContinuousLinearMap.localStableGraphMap (diagLinear β) fstProj N r
    (diagLinear_hs (β := β) hα1) (diagLinear_hu (β := β) hαβ) hr.le hN_lip hsmall
  let φ : ℝ → ℝ := fun u ↦ (g (u, 0)).2
  have hg_cd : ∀ ξ : ℝ × ℝ, ‖ξ‖ ≤ ρ₁ → ContDiffAt ℝ 1 g ξ := fun ξ hξ ↦ by
    refine ContinuousLinearMap.contDiffAt_localStableGraphMap
      (diagLinear_hs (β := β) hα1) (diagLinear_hu (β := β) hαβ) hr.le hN_lip hsmall
      hN0 hNd hN'_uc ?_
    rw [hC₀_val]
    exact (mul_le_mul_of_nonneg_left hξ (by norm_num)).trans_lt hρ₁_lt
  have hφ_cd : ∀ u : ℝ, |u| ≤ ρ₁ → ContDiffAt ℝ 1 φ u := fun u hu' ↦ by
    have hnorm : ‖((u, (0 : ℝ)) : ℝ × ℝ)‖ ≤ ρ₁ := by
      simpa [Prod.norm_def, Real.norm_eq_abs] using hu'
    exact contDiffAt_snd.comp u
      ((hg_cd (u, 0) hnorm).comp u (contDiffAt_id.prodMk contDiffAt_const))
  have hg0 : g 0 = 0 :=
    ContinuousLinearMap.localStableGraphMap_zero
      (diagLinear_hs (β := β) hα1) (diagLinear_hu (β := β) hαβ) hr.le hN_lip hsmall hN0
  have hφ0 : φ 0 = 0 := by
    change (g (0, 0)).2 = 0
    have hz : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    rw [hz, hg0]; rfl
  have hg'0 : HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 :=
    ContinuousLinearMap.hasFDerivAt_localStableGraphMap_zero
      (diagLinear_hs (β := β) hα1) (diagLinear_hu (β := β) hαβ) hr.le hN_lip hsmall hN0 hN'
  have hφ'0 : HasDerivAt φ 0 0 := by
    have hpair : HasFDerivAt (fun u : ℝ ↦ (u, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) (0 : ℝ))
    have hg_line := HasFDerivAt.comp (f := fun u : ℝ ↦ (u, (0 : ℝ))) 0 hg'0 hpair
    simpa [φ, Function.comp_def] using
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (0 : ℝ) hg_line).hasDerivAt
  have hinv_traj : ∀ u : ℝ, |u| < ρ₁ / 2 → ∃ z : ℝ → ℝ × ℝ,
      IsIntegralCurveOn z (fun _ ↦ W) (Ici 0) ∧ z 0 = (u, φ u) ∧
      Tendsto z atTop (𝓝 0) ∧ ∀ t ≥ 0, (z t).2 = φ (z t).1 ∧ |(z t).1| ≤ 2 * |u| :=
    inv_traj_of_localStableGraphMap hα hα1 hαβ hr hρ₁
      (fun z ↦ show diagLinear β z + N z = W z by simp [N])
      hN0 hN_lip hsmall hC₀_val hρ₁_lt rfl
  refine ⟨φ, ρ₁ / 2, half_pos hρ₁, hφ_cd 0 (by simp [hρ₁.le]), hφ0, hφ'0.deriv,
    fun u hu' ↦ hφ_cd u (hu'.le.trans (by linarith)), ?_, hinv_traj⟩
  intro u hu'
  obtain ⟨z, hz_ic, hz0, _, hz_inv⟩ := hinv_traj u hu'
  have hzd0 : HasDerivWithinAt z (W (u, φ u)) (Ici 0) 0 := by
    simpa [hz0] using hz_ic 0 (mem_Ici.2 le_rfl)
  have hz1 : HasDerivWithinAt (fun t ↦ (z t).1) (W (u, φ u)).1 (Ici 0) 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z 0)).comp_hasDerivWithinAt 0 hzd0
  have hz2 : HasDerivWithinAt (fun t ↦ (z t).2) (W (u, φ u)).2 (Ici 0) 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z 0)).comp_hasDerivWithinAt 0 hzd0
  have hφ_z0 : HasDerivAt φ (deriv φ u) (z 0).1 := by
    rw [hz0]
    exact ((hφ_cd u (hu'.le.trans (by linarith))).differentiableAt one_ne_zero).hasDerivAt
  have hcomp := hφ_z0.comp_hasDerivWithinAt 0 hz1
  have hcongr : HasDerivWithinAt (fun t ↦ (z t).2) (deriv φ u * (W (u, φ u)).1) (Ici 0) 0 :=
    hcomp.congr (fun t ht ↦ (hz_inv t ht).1) (by simp [hz0])
  have heq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hz2 hcongr
  linarith

end DiagonalManifold

/-! ### 3. Planar Saddle Vector-Field Separatrix and Flow Theorems -/

section PlanarFieldSeparatrix

private noncomputable def saddleConjEquiv (a b d m Δ : ℝ) (hΔ : Δ = a + 2 * b * m - d)
    (hΔne : Δ ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let k : ℝ := a + b * m - d
  let Tlin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (m • ContinuousLinearMap.fst ℝ ℝ ℝ + k • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Tinv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((k / Δ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (b / Δ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (((-m) / Δ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / Δ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  ContinuousLinearEquiv.ofContinuousLinearMap Tlin Tinv
    (by
      have hk : k + b * m = Δ := by dsimp [k]; linarith [hΔ]
      ext <;> simp [Tlin, Tinv] <;> field_simp [hΔne] <;> rw [← hk] <;> ring)
    (by
      have hk : k + b * m = Δ := by dsimp [k]; linarith [hΔ]
      ext <;> simp [Tlin, Tinv] <;> field_simp [hΔne] <;> rw [← hk] <;> ring)

private lemma saddleConjEquiv_apply (a b d m Δ : ℝ) (hΔ : Δ = a + 2 * b * m - d)
    (hΔne : Δ ≠ 0) (z : ℝ × ℝ) :
    saddleConjEquiv a b d m Δ hΔ hΔne z =
      (z.1 - b * z.2, m * z.1 + (a + b * m - d) * z.2) := rfl

private lemma saddleConjEquiv_diag {a b c d m Δ : ℝ} (hΔ : Δ = a + 2 * b * m - d)
    (hΔne : Δ ≠ 0) (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0) :
    let T := saddleConjEquiv a b d m Δ hΔ hΔne
    let M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let s : ℝ := -(a + b * m)⁻¹
    let β : ℝ := (d - b * m) / (a + b * m)
    (T.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
        ((s • M).comp (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) = diagLinear β := by
  intro T M s β
  have hc : c = b * m ^ 2 + (a - d) * m := by linarith
  refine ContinuousLinearMap.ext fun z ↦ ?_
  apply T.injective
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    smul_apply]
  ext
  · simp [T, saddleConjEquiv_apply, M, diagLinear_apply, s, β]
    field_simp [hlam]
    ring
  · simp [T, saddleConjEquiv_apply, M, diagLinear_apply, s, β, hc]
    field_simp [hlam]
    ring

private lemma exists_conjugated_saddle_field {V : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    {a b c d m Δ : ℝ} (hΔ : Δ = a + 2 * b * m - d) (hΔne : Δ ≠ 0)
    (hV : ContDiffAt ℝ 1 V p₀) (hV0 : V p₀ = 0)
    (hdV : HasFDerivAt V
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) p₀)
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0) :
    let T := saddleConjEquiv a b d m Δ hΔ hΔne
    let W : ℝ × ℝ → ℝ × ℝ := fun z ↦ T.symm ((-(a + b * m)⁻¹) • V (p₀ + T z))
    ContDiffAt ℝ 1 W 0 ∧ W 0 = 0 ∧ HasFDerivAt W (diagLinear ((d - b * m) / (a + b * m))) 0 := by
  intro T W
  let s : ℝ := -(a + b * m)⁻¹
  let β : ℝ := (d - b * m) / (a + b * m)
  let M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hW_cd : ContDiffAt ℝ 1 W 0 := by
    have harg : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ p₀ + T z) 0 :=
      contDiffAt_const.add (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).contDiff.contDiffAt
    have hV' : ContDiffAt ℝ 1 V (p₀ + T 0) := by simpa using hV
    exact (T.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).contDiff.contDiffAt.comp 0
      ((contDiffAt_const (c := s)).smul (hV'.comp 0 harg))
  have hW0 : W 0 = 0 := by simp [W, hV0]
  have hdW : HasFDerivAt W (diagLinear β) 0 := by
    have harg : HasFDerivAt (fun z : ℝ × ℝ ↦ p₀ + T z) (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
      simpa using (hasFDerivAt_const p₀ 0).fun_add
        (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt
    have hVcomp : HasFDerivAt (fun z ↦ V (p₀ + T z)) (M.comp (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) 0 :=
      (by simpa using hdV : HasFDerivAt V M (p₀ + T 0)).comp 0 harg
    have hsV : HasFDerivAt (fun z ↦ s • V (p₀ + T z))
        ((s • M).comp (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) 0 := by
      have hsc : HasFDerivAt (fun z ↦ s • V (p₀ + T z))
          (s • (M.comp (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))) 0 := by
        convert hVcomp.const_smul s
      simpa [ContinuousLinearMap.smul_comp] using hsc
    have hfull := (T.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp 0 hsV
    rwa [saddleConjEquiv_diag hΔ hΔne hm hlam] at hfull
  exact ⟨hW_cd, hW0, hdW⟩

private lemma graph_ode_of_diag_tangency {V : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    {a b d m Δ ρ : ℝ} (hΔ : Δ = a + 2 * b * m - d) (hΔne : Δ ≠ 0) (hlam : a + b * m ≠ 0)
    {φ uInv : ℝ → ℝ} (hρ : 0 < ρ)
    (hφ_cd : ∀ u, |u| < ρ → ContDiffAt ℝ 1 φ u)
    (huInv_cd : ContDiffAt ℝ 1 uInv p₀.1) (huInv_0 : uInv p₀.1 = 0)
    (huInv_right : ∀ᶠ x in 𝓝 p₀.1, p₀.1 + uInv x - b * φ (uInv x) = x)
    (hW_eq : ∀ u, |u| < ρ →
      let T := saddleConjEquiv a b d m Δ hΔ hΔne
      let W : ℝ × ℝ → ℝ × ℝ := fun z ↦ T.symm ((-(a + b * m)⁻¹) • V (p₀ + T z))
      (W (u, φ u)).2 = (W (u, φ u)).1 * deriv φ u) :
    let y : ℝ → ℝ := fun x ↦ p₀.2 + m * uInv x + (a + b * m - d) * φ (uInv x)
    ∀ᶠ x in 𝓝 p₀.1, (V (x, y x)).1 * deriv y x = (V (x, y x)).2 := by
  intro y
  let T := saddleConjEquiv a b d m Δ hΔ hΔne
  let s : ℝ := -(a + b * m)⁻¹
  have hs_ne : s ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hlam)
  let W : ℝ × ℝ → ℝ × ℝ := fun z ↦ T.symm (s • V (p₀ + T z))
  let gx : ℝ → ℝ := fun u ↦ p₀.1 + u - b * φ u
  let gy : ℝ → ℝ := fun u ↦ p₀.2 + m * u + (a + b * m - d) * φ u
  have huInv_tend : Tendsto uInv (𝓝 p₀.1) (𝓝 0) := by
    simpa [huInv_0] using huInv_cd.continuousAt.tendsto
  have hu_diff : ∀ᶠ x in 𝓝 p₀.1, DifferentiableAt ℝ uInv x :=
    (huInv_cd.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt one_ne_zero
  have hball_u : ∀ᶠ x in 𝓝 p₀.1, |uInv x| < ρ :=
    (huInv_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) hρ)).mono fun _ h ↦ by
      simpa [Real.dist_eq] using h
  have huInv_right_eq : (fun x ↦ gx (uInv x)) =ᶠ[𝓝 p₀.1] fun x ↦ x := huInv_right
  filter_upwards [huInv_right, huInv_right_eq.deriv, hu_diff, hball_u] with
      x hx_right hderiv_id hx_udiff hx_ball
  let s₀ : ℝ := uInv x
  have hφ_s0 : DifferentiableAt ℝ φ s₀ := (hφ_cd s₀ hx_ball).differentiableAt one_ne_zero
  have hgx_hd : HasDerivAt gx (1 - b * deriv φ s₀) s₀ := by
    simpa using ((hasDerivAt_const s₀ p₀.1).fun_add (hasDerivAt_id' s₀)).fun_sub
      (hφ_s0.hasDerivAt.const_mul b)
  have hgy_hd : HasDerivAt gy (m + (a + b * m - d) * deriv φ s₀) s₀ := by
    simpa using ((hasDerivAt_const s₀ p₀.2).fun_add ((hasDerivAt_id' s₀).const_mul m)).fun_add
      (hφ_s0.hasDerivAt.const_mul (a + b * m - d))
  have hmul_one : (1 - b * deriv φ s₀) * deriv uInv x = 1 := by
    have h1 := (hgx_hd.comp x hx_udiff.hasDerivAt).deriv
    rw [show (gx ∘ uInv) = fun t ↦ gx (uInv t) from rfl, hderiv_id, deriv_id''] at h1
    exact h1.symm
  have hu'_ne : deriv uInv x ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul_one; exact zero_ne_one hmul_one
  have hdy_eq : deriv y x = (m + (a + b * m - d) * deriv φ s₀) * deriv uInv x :=
    (hgy_hd.comp x hx_udiff.hasDerivAt).deriv
  have hpair_T : p₀ + T (s₀, φ s₀) = (x, y x) := by
    ext
    · change p₀.1 + (s₀ - b * φ s₀) = x; linarith [show gx s₀ = x from hx_right]
    · change p₀.2 + (m * s₀ + (a + b * m - d) * φ s₀) = gy s₀; dsimp [gy]; ring
  have hVW : s • V (x, y x) = T (W (s₀, φ s₀)) := by
    dsimp [W]; rw [hpair_T, T.apply_symm_apply]
  have hT_tan : T (W (s₀, φ s₀)) =
      (W (s₀, φ s₀)).1 • (1 - b * deriv φ s₀, m + (a + b * m - d) * deriv φ s₀) := by
    have hW_tan : (W (s₀, φ s₀)).2 = (W (s₀, φ s₀)).1 * deriv φ s₀ := by
      simpa [W, T, s] using hW_eq s₀ hx_ball
    have hW_vec : W (s₀, φ s₀) = (W (s₀, φ s₀)).1 • (1, deriv φ s₀) := by
      ext <;> simp [hW_tan]
    rw [hW_vec, map_smul, saddleConjEquiv_apply]
    ext <;> simp
  have h1 := congrArg Prod.fst hVW
  have h2 := congrArg Prod.snd hVW
  rw [hT_tan] at h1 h2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  have h1' : deriv uInv x * (s * (V (x, y x)).1) = (W (s₀, φ s₀)).1 := by
    rw [h1]
    calc deriv uInv x * ((W (s₀, φ s₀)).1 * (1 - b * deriv φ s₀))
        = (W (s₀, φ s₀)).1 * ((1 - b * deriv φ s₀) * deriv uInv x) := by ring
      _ = (W (s₀, φ s₀)).1 := by rw [hmul_one, mul_one]
  have h2' : deriv uInv x * (s * (V (x, y x)).2) = (W (s₀, φ s₀)).1 * deriv y x := by
    rw [h2, hdy_eq]; ring
  have hprod : deriv uInv x * s * (V (x, y x)).2 =
      deriv uInv x * s * ((V (x, y x)).1 * deriv y x) := by
    calc deriv uInv x * s * (V (x, y x)).2
        = deriv uInv x * (s * (V (x, y x)).2) := by ring
      _ = (W (s₀, φ s₀)).1 * deriv y x := h2'
      _ = (deriv uInv x * (s * (V (x, y x)).1)) * deriv y x := by rw [h1']
      _ = deriv uInv x * s * ((V (x, y x)).1 * deriv y x) := by ring
  exact (mul_left_cancel₀ (mul_ne_zero hu'_ne hs_ne) hprod).symm

private lemma flow_invariance_of_diag_traj {V : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    {a b d m Δ r_l : ℝ} (hΔ : Δ = a + 2 * b * m - d) (hΔne : Δ ≠ 0) (hlam : a + b * m ≠ 0)
    {φ uInv : ℝ → ℝ}
    (hleft : ∀ w : ℝ, dist w 0 < r_l → uInv (p₀.1 + w - b * φ w) = w)
    {x : ℝ} (hgx_u : p₀.1 + uInv x - b * φ (uInv x) = x)
    {z : ℝ → ℝ × ℝ}
    (hz_ic : IsIntegralCurveOn z (fun _ w ↦
      (saddleConjEquiv a b d m Δ hΔ hΔne).symm
        ((-(a + b * m)⁻¹) • V (p₀ + saddleConjEquiv a b d m Δ hΔ hΔne w))) (Ici 0))
    (hz0 : z 0 = (uInv x, φ (uInv x))) (hz_lim : Tendsto z atTop (𝓝 0))
    (hz_inv : ∀ t ≥ 0, (z t).2 = φ (z t).1 ∧ |(z t).1| < r_l) :
    let y : ℝ → ℝ := fun t ↦ p₀.2 + m * uInv t + (a + b * m - d) * φ (uInv t)
    (a + b * m < 0 → ∃ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ ↦ V) (Ici 0) ∧
      γ 0 = (x, y x) ∧ Tendsto γ atTop (𝓝 p₀) ∧ ∀ t ≥ 0, (γ t).2 = y (γ t).1) ∧
    (0 < a + b * m → ∃ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ ↦ V) (Iic 0) ∧
      γ 0 = (x, y x) ∧ Tendsto γ atBot (𝓝 p₀) ∧ ∀ t ≤ 0, (γ t).2 = y (γ t).1) := by
  intro y
  let T := saddleConjEquiv a b d m Δ hΔ hΔne
  let s : ℝ := -(a + b * m)⁻¹
  have hs_ne : s ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hlam)
  let γ₀ : ℝ → ℝ × ℝ := fun t ↦ p₀ + T (z t)
  have hγ₀_0 : γ₀ 0 = (x, y x) := by
    dsimp [γ₀]
    rw [hz0]
    ext
    · change p₀.1 + (uInv x - b * φ (uInv x)) = x; linarith [hgx_u]
    · change p₀.2 + (m * uInv x + (a + b * m - d) * φ (uInv x)) = y x; dsimp [y]; ring
  have hγ₀_lim : Tendsto γ₀ atTop (𝓝 p₀) := by
    simpa [γ₀] using tendsto_const_nhds.add (T.continuous.tendsto 0 |>.comp hz_lim)
  have hγ₀_ic : IsIntegralCurveOn γ₀ (fun _ w ↦ s • V w) (Ici 0) := fun t ht ↦ by
    have h1 := (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t (hz_ic t ht)
    have h2 : HasDerivWithinAt (fun r ↦ p₀ + T (z r))
        (T (T.symm (s • V (p₀ + T (z t))))) (Ici 0) t := by
      convert h1.const_add p₀ using 2 <;> rfl
    refine h2.congr_deriv ?_
    dsimp [γ₀]
    rw [T.apply_symm_apply]
  have hγ₀_graph : ∀ t ≥ 0, (γ₀ t).2 = y (γ₀ t).1 := fun t ht ↦ by
    obtain ⟨hz2, hz1⟩ := hz_inv t ht
    have hu_gx : uInv (p₀.1 + (z t).1 - b * φ (z t).1) = (z t).1 :=
      hleft (z t).1 (by simpa [Real.dist_eq] using hz1)
    have hγ₀_1 : (γ₀ t).1 = p₀.1 + (z t).1 - b * φ (z t).1 := by
      dsimp [γ₀]; rw [saddleConjEquiv_apply, hz2]; ring
    have hγ₀_2 : (γ₀ t).2 = p₀.2 + m * (z t).1 + (a + b * m - d) * φ (z t).1 := by
      dsimp [γ₀]; rw [saddleConjEquiv_apply, hz2]; ring
    rw [hγ₀_2, hγ₀_1, show y (p₀.1 + (z t).1 - b * φ (z t).1) =
      p₀.2 + m * uInv (p₀.1 + (z t).1 - b * φ (z t).1) +
        (a + b * m - d) * φ (uInv (p₀.1 + (z t).1 - b * φ (z t).1)) from rfl, hu_gx]
  have hvf_eq : (s⁻¹ • (fun (_ : ℝ) w ↦ s • V w) ∘ (· * s⁻¹)) = fun _ ↦ V := by
    funext t w; simp [smul_smul, inv_mul_cancel₀ hs_ne]
  constructor
  · intro hlam_neg
    have hs_pos : 0 < s := neg_pos.mpr (inv_lt_zero.mpr hlam_neg)
    refine ⟨fun t ↦ γ₀ (t * s⁻¹), ?_, by simp [hγ₀_0],
      hγ₀_lim.comp (tendsto_id.atTop_mul_const (inv_pos.mpr hs_pos)),
      fun t ht ↦ hγ₀_graph _ (mul_nonneg ht (inv_pos.mpr hs_pos).le)⟩
    have hsc := hγ₀_ic.comp_mul s⁻¹
    have hset_eq : {t : ℝ | t * s⁻¹ ∈ Ici (0 : ℝ)} = Ici 0 := by
      ext t; simp [mem_Ici, inv_pos.mpr hs_pos]
    rwa [hset_eq, hvf_eq] at hsc
  · intro hlam_pos
    have hs_neg : s < 0 := neg_lt_zero.mpr (inv_pos.mpr hlam_pos)
    refine ⟨fun t ↦ γ₀ (t * s⁻¹), ?_, by simp [hγ₀_0],
      hγ₀_lim.comp (tendsto_id.atBot_mul_const_of_neg (inv_neg_iff.mpr hs_neg)),
      fun t ht ↦ hγ₀_graph _ (mul_nonneg_of_nonpos_of_nonpos ht (inv_neg_iff.mpr hs_neg).le)⟩
    have hsc := hγ₀_ic.comp_mul s⁻¹
    have hset_eq : {t : ℝ | t * s⁻¹ ∈ Ici (0 : ℝ)} = Iic 0 := by
      ext t
      simp only [mem_ofPred_eq, mem_Ici, mem_Iic]
      have hinv_neg : s⁻¹ < 0 := inv_neg_iff.mpr hs_neg
      exact ⟨fun h ↦ by
          by_contra hpos; push Not at hpos; linarith [mul_neg_of_pos_of_neg hpos hinv_neg],
        fun h ↦ mul_nonneg_of_nonpos_of_nonpos h hinv_neg.le⟩
    rwa [hset_eq, hvf_eq] at hsc

/-- **Planar $C^1$ saddle vector-field separatrix and invariant-graph flow.**
Let `V : ℝ × ℝ → ℝ × ℝ` be $C^1$ at `p₀` with `V p₀ = 0` and linearization
`DV(p₀)(u, v) = (a * u + b * v, c * u + d * v)`. If `m` is a characteristic slope
(`b * m ^ 2 + (a - d) * m - c = 0`) with `a + b * m ≠ 0` and saddle ratio
`(d - b * m) / (a + b * m) < 0`, then there exist a function `y : ℝ → ℝ` $C^1$ at `p₀.1`
satisfying `y p₀.1 = p₀.2`, `deriv y p₀.1 = m`, and `(V (x, y x)).1 * deriv y x = (V (x, y x)).2`
on a neighborhood of `p₀.1`, together with a radius `δ > 0` such that every point `(x, y x)` with
`x ∈ ball p₀.1 δ` launches an integral curve of `V` remaining on the graph of `y` and converging
to `p₀` (forward on `[0, ∞)` when `a + b * m < 0`, and backward on `(-∞, 0]` when
`0 < a + b * m`). -/
theorem exists_planarC1Field_separatrix_isIntegralCurve {V : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    {a b c d m : ℝ} (hV : ContDiffAt ℝ 1 V p₀) (hV0 : V p₀ = 0)
    (hdV : HasFDerivAt V
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) p₀)
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hsaddle : (d - b * m) / (a + b * m) < 0) :
    ∃ y : ℝ → ℝ, ContDiffAt ℝ 1 y p₀.1 ∧ y p₀.1 = p₀.2 ∧ deriv y p₀.1 = m ∧
      (∀ᶠ x in 𝓝 p₀.1, (V (x, y x)).1 * deriv y x = (V (x, y x)).2) ∧
      ∃ δ > 0, ∀ x ∈ ball p₀.1 δ,
        (a + b * m < 0 → ∃ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ ↦ V) (Ici 0) ∧
          γ 0 = (x, y x) ∧ Tendsto γ atTop (𝓝 p₀) ∧ ∀ t ≥ 0, (γ t).2 = y (γ t).1) ∧
        (0 < a + b * m → ∃ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ ↦ V) (Iic 0) ∧
          γ 0 = (x, y x) ∧ Tendsto γ atBot (𝓝 p₀) ∧ ∀ t ≤ 0, (γ t).2 = y (γ t).1) := by
  let Δ : ℝ := a + 2 * b * m - d
  have hΔne : Δ ≠ 0 := fun h ↦ by
    have h1 : (d - b * m) / (a + b * m) = 1 := by
      rw [div_eq_one_iff_eq hlam]; dsimp [Δ] at h; linarith
    linarith
  obtain ⟨hW_cd, hW0, hdW⟩ := exists_conjugated_saddle_field rfl hΔne hV hV0 hdV hm hlam
  obtain ⟨φ, ρ, hρ, hφ_cd0, hφ0, hφ'0, hφ_cd, hW_eq, htraj⟩ :=
    exists_local_diag_manifold hsaddle hW_cd hW0 hdW
  let gx : ℝ → ℝ := fun u ↦ p₀.1 + u - b * φ u
  let gy : ℝ → ℝ := fun u ↦ p₀.2 + m * u + (a + b * m - d) * φ u
  have hgx_cd : ContDiffAt ℝ 1 gx 0 :=
    (contDiffAt_const.add contDiffAt_id).sub (contDiffAt_const.mul hφ_cd0)
  have hgy_cd : ContDiffAt ℝ 1 gy 0 :=
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add (contDiffAt_const.mul hφ_cd0)
  have hφ_hd0 : HasDerivAt φ 0 0 :=
    (hφ_cd0.differentiableAt one_ne_zero).hasDerivAt.congr_deriv hφ'0
  have hgx_hd0 : HasDerivAt gx 1 0 := by
    simpa using ((hasDerivAt_const 0 p₀.1).fun_add (hasDerivAt_id' 0)).fun_sub
      (hφ_hd0.const_mul b)
  have hgy_hd0 : HasDerivAt gy m 0 := by
    simpa using ((hasDerivAt_const 0 p₀.2).fun_add ((hasDerivAt_id' 0).const_mul m)).fun_add
      (hφ_hd0.const_mul (a + b * m - d))
  let e₁ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  have hgx_fd0 : HasFDerivAt gx (e₁ : ℝ →L[ℝ] ℝ) 0 := by
    convert hgx_hd0.hasFDerivAt
    exact ContinuousLinearMap.ext fun x ↦ by simp [e₁]
  let hstrict := hgx_cd.hasStrictFDerivAt hgx_fd0 one_ne_zero
  let uInv : ℝ → ℝ := hstrict.localInverse gx e₁ 0
  have hgx0 : gx 0 = p₀.1 := by simp [gx, hφ0]
  have huInv_0 : uInv p₀.1 = 0 := by
    simpa [hgx0, uInv] using hstrict.localInverse_apply_image
  have huInv_cd : ContDiffAt ℝ 1 uInv p₀.1 := by
    have hcd := hgx_cd.to_localInverse hgx_fd0 one_ne_zero
    rw [ContDiffAt.localInverse] at hcd
    simpa [hgx0, uInv] using hcd
  have huInv_hd0 : HasDerivAt uInv 1 p₀.1 := by
    simpa [hgx0, e₁, uInv] using hstrict.to_localInverse.hasFDerivAt.hasDerivAt
  have huInv_right : ∀ᶠ x in 𝓝 p₀.1, gx (uInv x) = x := by
    simpa [hgx0, uInv] using hstrict.eventually_right_inverse
  let y : ℝ → ℝ := fun x ↦ gy (uInv x)
  have hy_cd : ContDiffAt ℝ 1 y p₀.1 := by
    have hgy_cd' : ContDiffAt ℝ 1 gy (uInv p₀.1) := by rwa [huInv_0]
    exact hgy_cd'.comp p₀.1 huInv_cd
  have hy_deriv0 : deriv y p₀.1 = m := by
    have hgy_hd' : HasDerivAt gy m (uInv p₀.1) := by rwa [huInv_0]
    simpa [y, Function.comp_def] using (hgy_hd'.comp p₀.1 huInv_hd0).deriv
  have hy_sol := graph_ode_of_diag_tangency rfl hΔne hlam hρ hφ_cd huInv_cd huInv_0
    huInv_right hW_eq
  refine ⟨y, hy_cd, by simp [y, gy, huInv_0, hφ0], hy_deriv0, hy_sol, ?_⟩
  obtain ⟨r_l, hr_l, hleft_ball⟩ := Metric.mem_nhds_iff.mp hstrict.eventually_left_inverse
  let ρ' : ℝ := min ρ r_l
  have hρ' : 0 < ρ' := lt_min hρ hr_l
  have huInv_tend : Tendsto uInv (𝓝 p₀.1) (𝓝 0) := by
    simpa [huInv_0] using huInv_cd.continuousAt.tendsto
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp <|
    huInv_right.and ((huInv_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hρ'))).mono
      fun _ h ↦ by simpa [Real.dist_eq] using h)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨hgx_u, hu_lt⟩ := hδ_ball hx
  have hu_lt_ρ : |uInv x| < ρ := hu_lt.trans_le ((half_le_self hρ'.le).trans (min_le_left _ _))
  obtain ⟨z, hz_ic, hz0, hz_lim, hz_inv⟩ := htraj (uInv x) hu_lt_ρ
  exact flow_invariance_of_diag_traj rfl hΔne hlam
    (fun w hw ↦ hleft_ball (lt_of_lt_of_le hw (min_le_right ρ r_l)))
    hgx_u hz_ic hz0 hz_lim fun t ht ↦
      ⟨(hz_inv t ht).1, (hz_inv t ht).2.trans_lt (by linarith [half_le_self hρ'.le])⟩

/-- **Planar $C^1$ saddle vector-field separatrix (graph form).**
Given `V : ℝ × ℝ → ℝ × ℝ` $C^1$ at `p₀` with `V p₀ = 0` and linearization
`DV(p₀)(u, v) = (a * u + b * v, c * u + d * v)` having characteristic slope `m` with
`a + b * m ≠ 0` and `(d - b * m) / (a + b * m) < 0`, there exists `y : ℝ → ℝ` $C^1$ at `p₀.1`
with `y p₀.1 = p₀.2`, `deriv y p₀.1 = m`, and `(V (x, y x)).1 * deriv y x = (V (x, y x)).2`
near `p₀.1`. -/
theorem exists_planarC1Field_separatrix {V : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {a b c d m : ℝ}
    (hV : ContDiffAt ℝ 1 V p₀) (hV0 : V p₀ = 0)
    (hdV : HasFDerivAt V
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) p₀)
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hsaddle : (d - b * m) / (a + b * m) < 0) :
    ∃ y : ℝ → ℝ, ContDiffAt ℝ 1 y p₀.1 ∧ y p₀.1 = p₀.2 ∧ deriv y p₀.1 = m ∧
      ∀ᶠ x in 𝓝 p₀.1, (V (x, y x)).1 * deriv y x = (V (x, y x)).2 := by
  obtain ⟨y, hy1, hy2, hy3, hy4, -⟩ :=
    exists_planarC1Field_separatrix_isIntegralCurve hV hV0 hdV hm hlam hsaddle
  exact ⟨y, hy1, hy2, hy3, hy4⟩

/-- **Planar $C^1$ singular ODE saddle separatrix existence.**
If `F, G : ℝ × ℝ → ℝ` are $C^1$ at `(x₀, y₀)` with `F(x₀, y₀) = G(x₀, y₀) = 0`, linearizations
`DG(x₀, y₀)(u, v) = a * u + b * v` and `DF(x₀, y₀)(u, v) = c * u + d * v`, characteristic slope
`b * m ^ 2 + (a - d) * m - c = 0`, nonzero directional eigenvalue `a + b * m ≠ 0`, and saddle
ratio `(d - b * m) / (a + b * m) < 0`, then there exists a $C^1$ singular ODE solution `y` of
`G(x, y) * y'(x) = F(x, y)` through `(x₀, y₀)` with slope `m`. -/
theorem exists_isPlanarC1SingularSol_of_planarSaddle {F G : ℝ × ℝ → ℝ} {x₀ y₀ a b c d m : ℝ}
    (hF : ContDiffAt ℝ 1 F (x₀, y₀)) (hG : ContDiffAt ℝ 1 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hsaddle : (d - b * m) / (a + b * m) < 0) :
    ∃ y : ℝ → ℝ, IsPlanarC1SingularSol F G x₀ y₀ m y := by
  obtain ⟨y, hy_cd, hy0, hy_deriv, hy_sol⟩ :=
    exists_planarC1Field_separatrix (V := fun z ↦ (G z, F z)) (p₀ := (x₀, y₀))
      (hG.prodMk hF) (Prod.ext hG0 hF0) (hdG.prodMk hdF) hm hlam hsaddle
  exact ⟨y, hy_cd, hy0, hy_deriv, hy_sol⟩

end PlanarFieldSeparatrix

/-! ### 4. $C^2$ Two-Sided Uniqueness and Real-Analytic Upgrade -/

section SaddleUniqueness

private lemma nhds_eventuallyEq_of_sides {x₀ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hgt : y₁ =ᶠ[𝓝[>] x₀] y₂) (hlt : y₁ =ᶠ[𝓝[<] x₀] y₂) (heq : y₁ x₀ = y₂ x₀) :
    y₁ =ᶠ[𝓝 x₀] y₂ := by
  obtain ⟨b, hb, hIoi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hgt
  obtain ⟨a, ha, hIio⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hlt
  refine mem_nhds_iff_exists_Ioo_subset.mpr ⟨a, b, ⟨ha, hb⟩, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x x₀ with h1 | rfl | h2
  · exact hIio ⟨hx.1, h1⟩
  · exact heq
  · exact hIoi ⟨h2, hx.2⟩

/-- **Planar $C^2$ saddle separatrix existence and germ uniqueness.**
If `F, G : ℝ × ℝ → ℝ` are $C^2$ at `(x₀, y₀)` with `F(x₀, y₀) = G(x₀, y₀) = 0`, linearizations
`DG(x₀, y₀)(u, v) = a * u + b * v` and `DF(x₀, y₀)(u, v) = c * u + d * v`, characteristic slope
`b * m ^ 2 + (a - d) * m - c = 0`, `a + b * m ≠ 0`, and `(d - b * m) / (a + b * m) < 0`, then
there exists a $C^1$ singular solution `y` of `G(x, y) * y'(x) = F(x, y)` through `(x₀, y₀)` with
slope `m`, and every $C^1$ singular solution through `(x₀, y₀)` with slope `m` agrees with `y`
on a neighborhood of `x₀`. -/
theorem exists_unique_isPlanarC1SingularSol_of_planarSaddle {F G : ℝ × ℝ → ℝ}
    {x₀ y₀ a b c d m : ℝ}
    (hF : ContDiffAt ℝ 2 F (x₀, y₀)) (hG : ContDiffAt ℝ 2 G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hsaddle : (d - b * m) / (a + b * m) < 0) :
    ∃ y : ℝ → ℝ, IsPlanarC1SingularSol F G x₀ y₀ m y ∧
      ∀ y' : ℝ → ℝ, IsPlanarC1SingularSol F G x₀ y₀ m y' → y' =ᶠ[𝓝 x₀] y := by
  obtain ⟨y, hy⟩ := exists_isPlanarC1SingularSol_of_planarSaddle
    (hF.of_le (by norm_num)) (hG.of_le (by norm_num)) hF0 hG0 hdG hdF hm hlam hsaddle
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  have hgt := eventuallyEq_nhdsWithin_Ioi_of_planarSaddle hF hG hF0 hG0 hdG hdF hm hlam hsaddle
    (hy'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x₀))
    (hy'.eventually_diff_sol.filter_mono nhdsWithin_le_nhds)
    (hy.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x₀))
    (hy.eventually_diff_sol.filter_mono nhdsWithin_le_nhds)
  have hlt := eventuallyEq_nhdsWithin_Iio_of_planarSaddle hF hG hF0 hG0 hdG hdF hm hlam hsaddle
    (hy'.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x₀))
    (hy'.eventually_diff_sol.filter_mono nhdsWithin_le_nhds)
    (hy.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x₀))
    (hy.eventually_diff_sol.filter_mono nhdsWithin_le_nhds)
  exact nhds_eventuallyEq_of_sides hgt hlt (hy'.eval.trans hy.eval.symm)

/-- **Automatic real-analyticity of $C^1$ saddle separatrices.**
If `F, G : ℝ × ℝ → ℝ` are real-analytic at `(x₀, y₀)` with a hyperbolic saddle equilibrium at
slope `m`, then every $C^1$ singular solution `y` through `(x₀, y₀)` with slope `m` is
real-analytic at `x₀` (hence a real-analytic singular solution). -/
theorem isPlanarSingularSol_of_isPlanarC1SingularSol_of_analyticAt {F G : ℝ × ℝ → ℝ}
    {x₀ y₀ a b c d m : ℝ}
    (hF : AnalyticAt ℝ F (x₀, y₀)) (hG : AnalyticAt ℝ G (x₀, y₀))
    (hF0 : F (x₀, y₀) = 0) (hG0 : G (x₀, y₀) = 0)
    (hdG : HasFDerivAt G
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hdF : HasFDerivAt F
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y₀))
    (hm : b * m ^ 2 + (a - d) * m - c = 0) (hlam : a + b * m ≠ 0)
    (hsaddle : (d - b * m) / (a + b * m) < 0) {y : ℝ → ℝ}
    (hy : IsPlanarC1SingularSol F G x₀ y₀ m y) :
    IsPlanarSingularSol F G x₀ y₀ m y := by
  obtain ⟨φ, hφ, -⟩ := exists_unique_analyticAt_planarSaddle_separatrix
    hF hG hF0 hG0 hdG hdF hm hlam hsaddle
  obtain ⟨ψ, hψ, hψ_uniq⟩ := exists_unique_isPlanarC1SingularSol_of_planarSaddle
    (hF.contDiffAt.of_le le_top) (hG.contDiffAt.of_le le_top) hF0 hG0 hdG hdF hm hlam hsaddle
  have hy_eq : y =ᶠ[𝓝 x₀] φ :=
    (hψ_uniq y hy).trans (hψ_uniq φ hφ.isPlanarC1SingularSol).symm
  exact hφ.congr_of_eventuallyEq hy_eq

end SaddleUniqueness

/-! ### 5. Concrete Saddle and Non-Saddle Sharpness Witnesses -/

section SaddleWitnesses

private lemma hasFDerivAt_saddle_fst :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.1)
      ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 0) := by
  simpa using hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))

private lemma hasFDerivAt_saddle_neg_snd :
    HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 0) := by
  simpa using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).fun_neg

/-- Positive linear witness: `y ≡ 0` is a $C^1$ singular solution of `x * y'(x) = -y(x)`
through `(0, 0)` with slope `0`. -/
theorem isPlanarC1SingularSol_linearSaddle_witness :
    IsPlanarC1SingularSol (fun p : ℝ × ℝ ↦ -p.2) (fun p : ℝ × ℝ ↦ p.1) 0 0 0 (fun _ ↦ 0) :=
  ⟨contDiffAt_const, rfl, deriv_const 0 (0 : ℝ), Eventually.of_forall fun _ ↦ by simp⟩

/-- Uniqueness witness for `x * y'(x) = -y(x)`: every $C^1$ singular solution through `(0, 0)`
with slope `0` vanishes on a neighborhood of `0`. -/
theorem eventuallyEq_linearSaddle_witness {y : ℝ → ℝ}
    (hy : IsPlanarC1SingularSol (fun p : ℝ × ℝ ↦ -p.2) (fun p : ℝ × ℝ ↦ p.1) 0 0 0 y) :
    y =ᶠ[𝓝 0] fun _ ↦ 0 := by
  obtain ⟨φ, _, huniq⟩ := exists_unique_isPlanarC1SingularSol_of_planarSaddle (m := 0)
    (contDiffAt_snd.neg) contDiffAt_fst (by simp) rfl hasFDerivAt_saddle_fst
    hasFDerivAt_saddle_neg_snd (by norm_num) (by norm_num) (by norm_num)
  exact (huniq y hy).trans (huniq _ isPlanarC1SingularSol_linearSaddle_witness).symm

/-- Active vector-field witness: `V(x, y) = (x, -y)` at `(0, 0)` with characteristic slope `0`
admits a $C^1$ invariant separatrix graph with backward integral curves tending to `(0, 0)`. -/
theorem planarC1Field_separatrix_linear_witness :
    ∃ y : ℝ → ℝ, ContDiffAt ℝ 1 y 0 ∧ y 0 = 0 ∧ deriv y 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), x * deriv y x = -y x) ∧
      ∃ δ > 0, ∀ x ∈ ball (0 : ℝ) δ, ∃ γ : ℝ → ℝ × ℝ,
        IsIntegralCurveOn γ (fun _ (p : ℝ × ℝ) ↦ (p.1, -p.2)) (Iic 0) ∧
        γ 0 = (x, y x) ∧ Tendsto γ atBot (𝓝 (0, 0)) ∧ ∀ t ≤ 0, (γ t).2 = y (γ t).1 := by
  obtain ⟨y, hcd, hy0, hdy0, hsol, δ, hδ, hflow⟩ :=
    exists_planarC1Field_separatrix_isIntegralCurve (V := fun p : ℝ × ℝ ↦ (p.1, -p.2))
      (p₀ := (0, 0)) (a := 1) (b := 0) (c := 0) (d := -1) (m := 0)
      (contDiffAt_fst.prodMk contDiffAt_snd.neg) (by simp)
      (hasFDerivAt_saddle_fst.prodMk hasFDerivAt_saddle_neg_snd)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨y, hcd, hy0, hdy0, hsol, δ, hδ, fun x hx ↦ (hflow x hx).2 (by norm_num)⟩

/-- Positive nonlinear witness: `y(x) = x ^ 2 / 3` is a $C^1$ singular solution of
`x * y'(x) = -y(x) + x ^ 2` through `(0, 0)` with slope `0`. -/
theorem isPlanarC1SingularSol_nonlinearSaddle_witness :
    IsPlanarC1SingularSol (fun p : ℝ × ℝ ↦ -p.2 + p.1 ^ 2) (fun p : ℝ × ℝ ↦ p.1) 0 0 0
      (fun x ↦ x ^ 2 / 3) := by
  have hy_cd : ContDiffAt ℝ 1 (fun x : ℝ ↦ x ^ 2 / 3) 0 :=
    (contDiffAt_id.pow 2).div_const 3
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 3) (2 * x / 3) x := fun x ↦ by
    simpa [pow_one] using ((hasDerivAt_pow 2 x).div_const (3 : ℝ))
  refine ⟨hy_cd, by simp, by simp [(hd 0).deriv], Eventually.of_forall fun x ↦ ?_⟩
  rw [(hd x).deriv]
  ring

/-- Existence and uniqueness witness for `x * y'(x) = -y(x) + x ^ 2`: every $C^1$ singular
solution through `(0, 0)` with slope `0` agrees with `x ↦ x ^ 2 / 3` near `0`. -/
theorem eventuallyEq_nonlinearSaddle_witness {y : ℝ → ℝ}
    (hy : IsPlanarC1SingularSol (fun p : ℝ × ℝ ↦ -p.2 + p.1 ^ 2) (fun p : ℝ × ℝ ↦ p.1) 0 0 0 y) :
    y =ᶠ[𝓝 0] fun x ↦ x ^ 2 / 3 := by
  have hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ -p.2 + p.1 ^ 2) (0, 0) :=
    contDiffAt_snd.neg.add (contDiffAt_fst.pow 2)
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))
  have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    simpa [sq] using hf.fun_mul hf
  have hdF : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2 + p.1 ^ 2)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 0) := by
    simpa using hasFDerivAt_saddle_neg_snd.fun_add hsq
  obtain ⟨_, _, huniq⟩ := exists_unique_isPlanarC1SingularSol_of_planarSaddle (m := 0)
    hF contDiffAt_fst (by simp) (by simp) hasFDerivAt_saddle_fst hdF
    (by norm_num) (by norm_num) (by norm_num)
  exact (huniq y hy).trans (huniq _ isPlanarC1SingularSol_nonlinearSaddle_witness).symm

private lemma hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 x] fun t ↦ -(t ^ 2) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [abs_of_neg ht]; ring
    have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * x)) x := by
      simpa [pow_one] using (hasDerivAt_pow 2 x).fun_neg
    have h2 : 2 * |x| = -(2 * x) := by rw [abs_of_neg hx]; ring
    rw [h2]
    exact hd.congr_of_eventuallyEq hev
  · rw [abs_zero, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    have hh' : |h| < c := by simpa [Real.dist_eq] using hh
    simp only [zero_add, mul_zero, abs_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right hh'.le (abs_nonneg h)
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 x] fun t ↦ t ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
        dsimp only; rw [abs_of_pos ht, sq]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa [pow_one] using hasDerivAt_pow 2 x
    have h2 : 2 * |x| = 2 * x := by rw [abs_of_pos hx]
    rw [h2]
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_mul_abs : ContDiff ℝ 1 (fun t : ℝ ↦ t * |t|) :=
  contDiff_one_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_mul_abs x).differentiableAt, by
    have hder : deriv (fun t : ℝ ↦ t * |t|) = fun x ↦ 2 * |x| :=
      funext fun x ↦ (hasDerivAt_mul_abs x).deriv
    rw [hder]
    fun_prop⟩

/-- Strictly-$C^1$ (non-$C^2$) saddle witness: for `x * y'(x) = -y(x) + x * |x|`,
`exists_isPlanarC1SingularSol_of_planarSaddle` applies to produce a $C^1$ separatrix at `(0, 0)`
with slope `0`, and `y(x) = x * |x| / 3` is an explicit $C^1$ singular solution. -/
theorem isPlanarC1SingularSol_nonC2_saddle_witness :
    (∃ y : ℝ → ℝ, IsPlanarC1SingularSol (fun p : ℝ × ℝ ↦ -p.2 + p.1 * |p.1|)
      (fun p : ℝ × ℝ ↦ p.1) 0 0 0 y) ∧
    IsPlanarC1SingularSol (fun p : ℝ × ℝ ↦ -p.2 + p.1 * |p.1|) (fun p : ℝ × ℝ ↦ p.1) 0 0 0
      (fun x ↦ x * |x| / 3) := by
  have hF : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ -p.2 + p.1 * |p.1|) (0, 0) :=
    contDiffAt_snd.neg.add (contDiff_mul_abs.contDiffAt.comp (0, 0) contDiffAt_fst)
  have h0_lin : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * |p.1|) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
    have h0' : HasFDerivAt (fun t : ℝ ↦ t * |t|) (0 : ℝ →L[ℝ] ℝ) 0 := by
      simpa using (hasDerivAt_mul_abs 0).hasFDerivAt
    have hc := h0'.comp (0, 0) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0)))
    rw [ContinuousLinearMap.zero_comp] at hc
    convert hc; rfl
  have hdF : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2 + p.1 * |p.1|)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (0, 0) := by
    simpa using hasFDerivAt_saddle_neg_snd.fun_add h0_lin
  refine ⟨exists_isPlanarC1SingularSol_of_planarSaddle hF contDiffAt_fst (by simp) rfl
    hasFDerivAt_saddle_fst hdF (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hy_cd : ContDiffAt ℝ 1 (fun x : ℝ ↦ x * |x| / 3) 0 :=
    (contDiff_mul_abs.div_const 3).contDiffAt
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * |t| / 3) (2 * |x| / 3) x := fun x ↦
    (hasDerivAt_mul_abs x).div_const 3
  refine ⟨hy_cd, by simp, by simp [(hd 0).deriv], Eventually.of_forall fun x ↦ ?_⟩
  rw [(hd x).deriv]
  ring

/-- Non-saddle sharpness witness (`β = 1 > 0`): for `x * y'(x) = y(x)` at `(0, 0)`, every linear
function `y_c(x) = c * x` is a $C^1$ singular solution through `(0, 0)` with slope `c`, so
`y ≡ 0` and `y = id` are two distinct $C^1$ solution germs through `(0, 0)`. -/
theorem not_unique_isPlanarC1SingularSol_starNode_witness :
    (∀ c : ℝ, IsPlanarC1SingularSol (fun p : ℝ × ℝ ↦ p.2) (fun p : ℝ × ℝ ↦ p.1) 0 0 c
      (fun x ↦ c * x)) ∧
    ¬ (id =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0) := by
  refine ⟨fun c ↦ ⟨contDiffAt_const.mul contDiffAt_id, by simp, ?_, ?_⟩, fun hev ↦ ?_⟩
  · simp [((hasDerivAt_id' (0 : ℝ)).const_mul c).deriv]
  · refine Eventually.of_forall fun x ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa using (hasDerivAt_id' x).const_mul c
    rw [hd.deriv]
    ring
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hmem : ε / 2 ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    have h0 := hball (ε / 2) hmem
    dsimp only [id_eq] at h0
    linarith

/-- Non-saddle sharpness witness (`β = 2 > 0`): for `x * y'(x) = 2 * y(x)` at `(0, 0)` with fixed
slope `m = 0`, both `y ≡ 0` and `y(x) = x ^ 2` are $C^1$ singular solutions with distinct germs
at `0`. -/
theorem not_unique_isPlanarC1SingularSol_nodeTwo_witness :
    IsPlanarC1SingularSol (fun p : ℝ × ℝ ↦ 2 * p.2) (fun p : ℝ × ℝ ↦ p.1) 0 0 0 (fun _ ↦ 0) ∧
    IsPlanarC1SingularSol (fun p : ℝ × ℝ ↦ 2 * p.2) (fun p : ℝ × ℝ ↦ p.1) 0 0 0 (fun x ↦ x ^ 2) ∧
    ¬ ((fun x : ℝ ↦ x ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0) := by
  refine ⟨⟨contDiffAt_const, rfl, deriv_const 0 (0 : ℝ), Eventually.of_forall fun _ ↦ by simp⟩,
    ⟨contDiffAt_id.pow 2, by simp, by simp [(hasDerivAt_pow 2 (0 : ℝ)).deriv],
      Eventually.of_forall fun x ↦ ?_⟩, fun hev ↦ ?_⟩
  · rw [(hasDerivAt_pow 2 x).deriv]
    ring
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hmem : ε / 2 ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    have h0 := hball (ε / 2) hmem
    have hpos : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (half_pos hε)
    linarith

end SaddleWitnesses

end ODE

end
