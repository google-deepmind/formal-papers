module

public import PaperLib.Optimization.FirstOrder.OperatorSaddlePoint

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Extrapolated Chambolle–Pock Splitting, Ergodic $O(1/N)$ Rate, and Convergence

Convergence theory of the extrapolated Chambolle–Pock primal–dual splitting iteration for
operator-coupled composite convex saddle-point problems $\min_{x \in X} G(x) + F(K x)$ on real
Hilbert spaces $X$ and $Y$:

- **Iteration map, sequence, and Lyapunov energy**: `PrimalDualSplitting.chambollePockStep`,
  `PrimalDualSplitting.chambollePockSeq`, and `PrimalDualSplitting.lyapunovEnergy`, with evaluation
  lemmas, continuity of the step map (`PrimalDualSplitting.continuous_chambollePockStep`), and
  unconditional fixed-point equivalence with operator-coupled saddle points for every extrapolation
  parameter $\theta \in \mathbb{R}$ (`PrimalDualSplitting.chambollePockStep_eq_self_iff`).
- **Lyapunov coercivity, one-step descent, and ergodic $O(1/N)$ gap**:
  `PrimalDualSplitting.coercive_lyapunovEnergy`, `PrimalDualSplitting.lyapunovEnergy_nonneg`,
  `PrimalDualSplitting.lyapunovEnergy_eq_zero_iff`,
  `PrimalDualSplitting.one_step_energy_inequality`, `PrimalDualSplitting.ergodic_saddleGap_le`,
  `PrimalDualSplitting.antitone_lyapunovEnergy_of_isSaddlePoint`,
  `PrimalDualSplitting.isBounded_range_chambollePockSeq`, and
  `PrimalDualSplitting.tendsto_norm_sub_chambollePockSeq_zero`.
- **Finite-dimensional iterate convergence**:
  `PrimalDualSplitting.exists_isSaddlePoint_tendsto_chambollePockSeq` establishing convergence
  of the $\theta = 1$ sequence to an operator-coupled saddle point whenever
  $\tau \sigma \|K\|^2 < 1$.
- **Concrete witnesses**: nontrivial operator-coupled energy decrease on
  `EuclideanSpace ℝ (Fin 2)` (`PrimalDualSplitting.exists_chambollePockStep_lyapunovEnergy_lt_fin2`)
  and a scalar $\theta = 0$ non-convergence witness preserving a positive-definite quadratic form
  (`PrimalDualSplitting.chambollePockSeq_theta_zero_not_tendsto_real`).

## Main declarations

- `PrimalDualSplitting.chambollePockStep`, `PrimalDualSplitting.chambollePockSeq`,
  `PrimalDualSplitting.lyapunovEnergy`, `PrimalDualSplitting.continuous_chambollePockStep`,
  `PrimalDualSplitting.chambollePockStep_eq_self_iff`.
- `PrimalDualSplitting.coercive_lyapunovEnergy`, `PrimalDualSplitting.lyapunovEnergy_nonneg`,
  `PrimalDualSplitting.lyapunovEnergy_eq_zero_iff`,
  `PrimalDualSplitting.one_step_energy_inequality`, `PrimalDualSplitting.ergodic_saddleGap_le`,
  `PrimalDualSplitting.antitone_lyapunovEnergy_of_isSaddlePoint`,
  `PrimalDualSplitting.isBounded_range_chambollePockSeq`,
  `PrimalDualSplitting.tendsto_norm_sub_chambollePockSeq_zero`.
- `PrimalDualSplitting.exists_isSaddlePoint_tendsto_chambollePockSeq`.
- `PrimalDualSplitting.exists_chambollePockStep_lyapunovEnergy_lt_fin2`,
  `PrimalDualSplitting.chambollePockSeq_theta_zero_not_tendsto_real`.

## References

* Xiyan Hu, Titus Parker, Connor Phillips, Yifa Yu, *Accelerating a Linear Programming Algorithm
  on AMD GPUs*, arXiv:2508.16806 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace PrimalDualSplitting

/-! ### Chambolle–Pock iteration, sequence, and Lyapunov energy -/

section ChambollePockDefs

section InnerProduct

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- *Operator-coupled Lyapunov energy*
$E_{K, \tau, \sigma}(x, y; x', y') := \frac{\|x - x'\|^2}{2\tau} + \frac{\|y - y'\|^2}{2\sigma}
- \langle K(x - x'), y - y' \rangle_Y$. -/
noncomputable def lyapunovEnergy (K : X →L[ℝ] Y) (τ σ : ℝ≥0)
    (x : X) (y : Y) (x' : X) (y' : Y) : ℝ :=
  ‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - y'‖ ^ 2 / (2 * (σ : ℝ)) - ⟪K (x - x'), y - y'⟫_ℝ

/-- Definitional unfolding of `PrimalDualSplitting.lyapunovEnergy`. -/
theorem lyapunovEnergy_def (K : X →L[ℝ] Y) (τ σ : ℝ≥0) :
    lyapunovEnergy K τ σ = fun x y x' y' ↦
      ‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - y'‖ ^ 2 / (2 * (σ : ℝ)) - ⟪K (x - x'), y - y'⟫_ℝ :=
  rfl

/-- Pointwise evaluation formula for `PrimalDualSplitting.lyapunovEnergy`. -/
@[simp, grind =]
theorem lyapunovEnergy_apply (K : X →L[ℝ] Y) (τ σ : ℝ≥0)
    (x : X) (y : Y) (x' : X) (y' : Y) :
    lyapunovEnergy K τ σ x y x' y' =
      ‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - y'‖ ^ 2 / (2 * (σ : ℝ)) - ⟪K (x - x'), y - y'⟫_ℝ :=
  rfl

/-- Symmetry of `PrimalDualSplitting.lyapunovEnergy` in `(x, y)` and `(x', y')`. -/
theorem lyapunovEnergy_symm (K : X →L[ℝ] Y) (τ σ : ℝ≥0)
    (x : X) (y : Y) (x' : X) (y' : Y) :
    lyapunovEnergy K τ σ x y x' y' = lyapunovEnergy K τ σ x' y' x y := by
  simp only [lyapunovEnergy_apply, norm_sub_rev,
    show x - x' = -(x' - x) by abel, show y - y' = -(y' - y) by abel,
    map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- `lyapunovEnergy` vanishes along the diagonal. -/
theorem lyapunovEnergy_self (K : X →L[ℝ] Y) (τ σ : ℝ≥0) (x : X) (y : Y) :
    lyapunovEnergy K τ σ x y x y = 0 := by
  simp [lyapunovEnergy_apply]

end InnerProduct

section Hilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Single extrapolated *Chambolle–Pock step* on `X × Y`:
`x⁺ = prox_{τ G}(z.1 - τ K^* z.2)`, `xBar = x⁺ + θ • (x⁺ - z.1)`,
`y⁺ = prox_{σ F^*}(z.2 + σ K xBar)`. -/
noncomputable def chambollePockStep (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal)
    (τ σ : ℝ≥0) (θ : ℝ) (z : X × Y) : X × Y :=
  let xPlus := VariationalAnalysis.proximalOp G τ (z.1 - (τ : ℝ) • K.adjoint z.2)
  let xBar := xPlus + θ • (xPlus - z.1)
  let yPlus := VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ Y) F) σ
    (z.2 + (σ : ℝ) • K xBar)
  (xPlus, yPlus)

/-- Definitional unfolding of `PrimalDualSplitting.chambollePockStep`. -/
theorem chambollePockStep_def (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal)
    (τ σ : ℝ≥0) (θ : ℝ) (z : X × Y) :
    chambollePockStep K F G τ σ θ z =
      (VariationalAnalysis.proximalOp G τ (z.1 - (τ : ℝ) • K.adjoint z.2),
        VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ Y) F) σ
          (z.2 + (σ : ℝ) • K
            (VariationalAnalysis.proximalOp G τ (z.1 - (τ : ℝ) • K.adjoint z.2) +
              θ • (VariationalAnalysis.proximalOp G τ (z.1 - (τ : ℝ) • K.adjoint z.2) -
                z.1)))) :=
  rfl

/-- Primal coordinate of `PrimalDualSplitting.chambollePockStep`. -/
@[simp, grind =]
theorem chambollePockStep_fst (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal)
    (τ σ : ℝ≥0) (θ : ℝ) (z : X × Y) :
    (chambollePockStep K F G τ σ θ z).1 =
      VariationalAnalysis.proximalOp G τ (z.1 - (τ : ℝ) • K.adjoint z.2) :=
  rfl

/-- Dual coordinate of `PrimalDualSplitting.chambollePockStep`. -/
@[simp, grind =]
theorem chambollePockStep_snd (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal)
    (τ σ : ℝ≥0) (θ : ℝ) (z : X × Y) :
    (chambollePockStep K F G τ σ θ z).2 =
      VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ Y) F) σ
        (z.2 + (σ : ℝ) • K
          (VariationalAnalysis.proximalOp G τ (z.1 - (τ : ℝ) • K.adjoint z.2) +
            θ • (VariationalAnalysis.proximalOp G τ (z.1 - (τ : ℝ) • K.adjoint z.2) -
              z.1))) :=
  rfl

/-- Continuity of `PrimalDualSplitting.chambollePockStep` for proper, convex, lower semicontinuous
`F` and `G` and positive step sizes `τ, σ > 0`. -/
theorem continuous_chambollePockStep (K : X →L[ℝ] Y) {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG : VariationalAnalysis.IsProperPotential G)
    (hG_conv : Convex ℝ {q : X × ℝ | G q.1 ≤ q.2}) (hG_lsc : LowerSemicontinuous G)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (θ : ℝ) :
    Continuous (chambollePockStep K F G τ σ θ) := by
  have hFs := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hF hF_conv hF_lsc
  have hproxG : Continuous (VariationalAnalysis.proximalOp G τ) :=
    (VariationalAnalysis.lipschitzWith_one_proximalOp hG hG_conv hG_lsc hτ).continuous
  have hproxFs :
      Continuous (VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ Y) F) σ) :=
    (VariationalAnalysis.lipschitzWith_one_proximalOp hFs.1 hFs.2.1 hFs.2.2 hσ).continuous
  have hx : Continuous (fun z : X × Y ↦
      VariationalAnalysis.proximalOp G τ (z.1 - (τ : ℝ) • K.adjoint z.2)) :=
    hproxG.comp (continuous_fst.sub
      (continuous_const.smul (K.adjoint.continuous.comp continuous_snd)))
  have hxBar : Continuous (fun z : X × Y ↦
      (VariationalAnalysis.proximalOp G τ (z.1 - (τ : ℝ) • K.adjoint z.2)) +
        θ • ((VariationalAnalysis.proximalOp G τ (z.1 - (τ : ℝ) • K.adjoint z.2)) - z.1)) :=
    hx.add (continuous_const.smul (hx.sub continuous_fst))
  have hy : Continuous (fun z : X × Y ↦
      VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ Y) F) σ
        (z.2 + (σ : ℝ) • K
          (VariationalAnalysis.proximalOp G τ (z.1 - (τ : ℝ) • K.adjoint z.2) +
            θ • (VariationalAnalysis.proximalOp G τ (z.1 - (τ : ℝ) • K.adjoint z.2) -
              z.1)))) :=
    hproxFs.comp (continuous_snd.add (continuous_const.smul (K.continuous.comp hxBar)))
  exact hx.prodMk hy

/-- Fixed-point characterization of `PrimalDualSplitting.chambollePockStep`: for any extrapolation
parameter `θ : ℝ`, `(x, y)` is fixed by `chambollePockStep K F G τ σ θ` if and only if
`IsSaddlePoint K F G x y`. -/
theorem chambollePockStep_eq_self_iff (K : X →L[ℝ] Y) {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG : VariationalAnalysis.IsProperPotential G)
    (hG_conv : Convex ℝ {q : X × ℝ | G q.1 ≤ q.2}) (hG_lsc : LowerSemicontinuous G)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (θ : ℝ) (x : X) (y : Y) :
    chambollePockStep K F G τ σ θ (x, y) = (x, y) ↔ IsSaddlePoint K F G x y := by
  rw [isSaddlePoint_iff_proximalOp hF hF_conv hF_lsc hG hG_conv hG_lsc hτ hσ,
    Prod.ext_iff, chambollePockStep_fst, chambollePockStep_snd]
  constructor
  · rintro ⟨hx, hy⟩
    rw [hx, sub_self, smul_zero, add_zero] at hy
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    refine ⟨hx, ?_⟩
    rw [hx, sub_self, smul_zero, add_zero]
    exact hy

/-- Iterate sequence generated by `PrimalDualSplitting.chambollePockStep` starting from `z₀`. -/
noncomputable def chambollePockSeq (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal)
    (τ σ : ℝ≥0) (θ : ℝ) (z₀ : X × Y) (n : ℕ) : X × Y :=
  (chambollePockStep K F G τ σ θ)^[n] z₀

/-- Definitional unfolding of `PrimalDualSplitting.chambollePockSeq`. -/
theorem chambollePockSeq_def (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal)
    (τ σ : ℝ≥0) (θ : ℝ) (z₀ : X × Y) (n : ℕ) :
    chambollePockSeq K F G τ σ θ z₀ n = (chambollePockStep K F G τ σ θ)^[n] z₀ :=
  rfl

/-- Base case `n = 0` of `PrimalDualSplitting.chambollePockSeq`. -/
@[simp, grind =]
theorem chambollePockSeq_zero (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal)
    (τ σ : ℝ≥0) (θ : ℝ) (z₀ : X × Y) :
    chambollePockSeq K F G τ σ θ z₀ 0 = z₀ :=
  rfl

/-- Recurrence step `n + 1` of `PrimalDualSplitting.chambollePockSeq`. -/
@[simp, grind =]
theorem chambollePockSeq_succ (K : X →L[ℝ] Y) (F : Y → EReal) (G : X → EReal)
    (τ σ : ℝ≥0) (θ : ℝ) (z₀ : X × Y) (n : ℕ) :
    chambollePockSeq K F G τ σ θ z₀ (n + 1) =
      chambollePockStep K F G τ σ θ (chambollePockSeq K F G τ σ θ z₀ n) :=
  Function.iterate_succ_apply' (chambollePockStep K F G τ σ θ) n z₀

end Hilbert

end ChambollePockDefs

/-! ### Lyapunov coercivity, one-step descent, ergodic rate, and Fejér monotonicity -/

section LyapunovAndErgodic

section Coercivity

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **Lyapunov coercivity estimate**: for positive step sizes `τ, σ > 0`,
`(1 - √(τ σ) * ‖K‖) * (‖x - x'‖² / (2τ) + ‖y - y'‖² / (2σ)) ≤ E_{K, τ, σ}(x, y; x', y')`. -/
theorem coercive_lyapunovEnergy (K : X →L[ℝ] Y) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (x : X) (y : Y) (x' : X) (y' : Y) :
    (1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖) *
        (‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - y'‖ ^ 2 / (2 * (σ : ℝ))) ≤
      lyapunovEnergy K τ σ x y x' y' := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  set a : ℝ := ‖x - x'‖ / Real.sqrt (τ : ℝ)
  set b : ℝ := ‖y - y'‖ / Real.sqrt (σ : ℝ)
  have ha_sq : a ^ 2 / 2 = ‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) := by
    dsimp only [a]
    rw [div_pow, Real.sq_sqrt hτ_pos.le]
    ring
  have hb_sq : b ^ 2 / 2 = ‖y - y'‖ ^ 2 / (2 * (σ : ℝ)) := by
    dsimp only [b]
    rw [div_pow, Real.sq_sqrt hσ_pos.le]
    ring
  have hab_prod : ‖x - x'‖ * ‖y - y'‖ = Real.sqrt ((τ : ℝ) * (σ : ℝ)) * (a * b) := by
    have hax : ‖x - x'‖ = Real.sqrt (τ : ℝ) * a := by
      dsimp only [a]
      field_simp [(Real.sqrt_pos.2 hτ_pos).ne']
    have hby : ‖y - y'‖ = Real.sqrt (σ : ℝ) * b := by
      dsimp only [b]
      field_simp [(Real.sqrt_pos.2 hσ_pos).ne']
    rw [hax, hby, Real.sqrt_mul hτ_pos.le]
    ring
  have hcs : ⟪K (x - x'), y - y'⟫_ℝ ≤ ‖K‖ * ‖x - x'‖ * ‖y - y'‖ := by
    calc ⟪K (x - x'), y - y'⟫_ℝ ≤ ‖K (x - x')‖ * ‖y - y'‖ := real_inner_le_norm _ _
      _ ≤ ‖K‖ * ‖x - x'‖ * ‖y - y'‖ :=
        mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _)
  have hamgm : a * b ≤ a ^ 2 / 2 + b ^ 2 / 2 := by
    linarith [sq_nonneg (a - b)]
  have hcross :
      ⟪K (x - x'), y - y'⟫_ℝ ≤
        (Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖) *
          (‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - y'‖ ^ 2 / (2 * (σ : ℝ))) := by
    calc ⟪K (x - x'), y - y'⟫_ℝ ≤ ‖K‖ * ‖x - x'‖ * ‖y - y'‖ := hcs
      _ = (Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖) * (a * b) := by
        rw [mul_assoc ‖K‖, hab_prod]; ring
      _ ≤ (Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖) * (a ^ 2 / 2 + b ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ = (Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖) *
          (‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - y'‖ ^ 2 / (2 * (σ : ℝ))) := by rw [ha_sq, hb_sq]
  rw [lyapunovEnergy_apply]
  linarith

private lemma sqrt_mul_opNorm_le_one (K : X →L[ℝ] Y) {τ σ : ℝ≥0}
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 ≤ 1) :
    Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖ ≤ 1 := by
  have hsq : (Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
    exact hstep
  nlinarith [show 0 ≤ Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖ by positivity]

private lemma sqrt_mul_opNorm_lt_one (K : X →L[ℝ] Y) {τ σ : ℝ≥0}
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1) :
    Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖ < 1 := by
  have hsq : (Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
    exact hstep
  nlinarith [show 0 ≤ Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖ by positivity]

/-- Nonnegativity of `PrimalDualSplitting.lyapunovEnergy` under `τ * σ * ‖K‖ ^ 2 ≤ 1`. -/
theorem lyapunovEnergy_nonneg (K : X →L[ℝ] Y) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 ≤ 1) (x : X) (y : Y) (x' : X) (y' : Y) :
    0 ≤ lyapunovEnergy K τ σ x y x' y' := by
  have hcoef : 0 ≤ 1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖ :=
    sub_nonneg.2 (sqrt_mul_opNorm_le_one K hstep)
  have hquad : 0 ≤ ‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - y'‖ ^ 2 / (2 * (σ : ℝ)) := by positivity
  exact (mul_nonneg hcoef hquad).trans (coercive_lyapunovEnergy K hτ hσ x y x' y')

/-- Definiteness of `PrimalDualSplitting.lyapunovEnergy` under strict step-size condition
`τ * σ * ‖K‖ ^ 2 < 1`. -/
theorem lyapunovEnergy_eq_zero_iff (K : X →L[ℝ] Y) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1) {x : X} {y : Y} {x' : X} {y' : Y} :
    lyapunovEnergy K τ σ x y x' y' = 0 ↔ x = x' ∧ y = y' := by
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · have hc_pos : 0 < 1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖ :=
      sub_pos.2 (sqrt_mul_opNorm_lt_one K hstep)
    have hcoerc := (coercive_lyapunovEnergy K hτ hσ x y x' y').trans_eq hzero
    have hq_nonpos : ‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - y'‖ ^ 2 / (2 * (σ : ℝ)) ≤ 0 :=
      nonpos_of_mul_nonpos_right hcoerc hc_pos
    have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
    have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
    have hx_le : ‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) ≤ 0 := by
      linarith [show 0 ≤ ‖y - y'‖ ^ 2 / (2 * (σ : ℝ)) by positivity]
    have hy_le : ‖y - y'‖ ^ 2 / (2 * (σ : ℝ)) ≤ 0 := by
      linarith [show 0 ≤ ‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) by positivity]
    have hdiv_x : (2 * (τ : ℝ)) * (‖x - x'‖ ^ 2 / (2 * (τ : ℝ))) = ‖x - x'‖ ^ 2 := by
      field_simp [hτ_pos.ne']
    have hdiv_y : (2 * (σ : ℝ)) * (‖y - y'‖ ^ 2 / (2 * (σ : ℝ))) = ‖y - y'‖ ^ 2 := by
      field_simp [hσ_pos.ne']
    have hx_sq : ‖x - x'‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [show 0 ≤ 2 * (τ : ℝ) by positivity]) (sq_nonneg _)
    have hy_sq : ‖y - y'‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [show 0 ≤ 2 * (σ : ℝ) by positivity]) (sq_nonneg _)
    exact ⟨sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hx_sq)),
      sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hy_sq))⟩
  · rintro ⟨rfl, rfl⟩
    exact lyapunovEnergy_self K τ σ x y

private lemma norm_sub_sq_le_of_lyapunovEnergy_le (K : X →L[ℝ] Y) {τ σ : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1)
    {x : X} {y : Y} {x' : X} {y' : Y} {E : ℝ} (hle : lyapunovEnergy K τ σ x y x' y' ≤ E) :
    ‖x - x'‖ ^ 2 ≤ 2 * (τ : ℝ) * (E / (1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖)) ∧
      ‖y - y'‖ ^ 2 ≤ 2 * (σ : ℝ) * (E / (1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖)) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  set c : ℝ := 1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖
  have hc_pos : 0 < c := sub_pos.2 (sqrt_mul_opNorm_lt_one K hstep)
  have hcoerc := (coercive_lyapunovEnergy K hτ hσ x y x' y').trans hle
  have hquad : ‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - y'‖ ^ 2 / (2 * (σ : ℝ)) ≤ E / c :=
    (le_div_iff₀' hc_pos).2 hcoerc
  refine ⟨?_, ?_⟩
  · have h1 : ‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) ≤ E / c := by
      linarith [show 0 ≤ ‖y - y'‖ ^ 2 / (2 * (σ : ℝ)) by positivity]
    calc ‖x - x'‖ ^ 2 = (2 * (τ : ℝ)) * (‖x - x'‖ ^ 2 / (2 * (τ : ℝ))) := by
          field_simp [hτ_pos.ne']
      _ ≤ 2 * (τ : ℝ) * (E / c) := mul_le_mul_of_nonneg_left h1 (by positivity)
  · have h1 : ‖y - y'‖ ^ 2 / (2 * (σ : ℝ)) ≤ E / c := by
      linarith [show 0 ≤ ‖x - x'‖ ^ 2 / (2 * (τ : ℝ)) by positivity]
    calc ‖y - y'‖ ^ 2 = (2 * (σ : ℝ)) * (‖y - y'‖ ^ 2 / (2 * (σ : ℝ))) := by
          field_simp [hσ_pos.ne']
      _ ≤ 2 * (σ : ℝ) * (E / c) := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma tendsto_norm_sub_zero_of_tendsto_lyapunovEnergy_zero (K : X →L[ℝ] Y) {τ σ : ℝ≥0}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1)
    {u u' : ℕ → X} {v v' : ℕ → Y}
    (htend : Tendsto (fun n ↦ lyapunovEnergy K τ σ (u n) (v n) (u' n) (v' n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖u n - u' n‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖v n - v' n‖) atTop (𝓝 0) := by
  set c : ℝ := 1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖
  have hx_sq : Tendsto (fun n ↦ ‖u n - u' n‖ ^ 2) atTop (𝓝 0) := by
    have hscaled : Tendsto (fun n ↦ 2 * (τ : ℝ) *
        (lyapunovEnergy K τ σ (u n) (v n) (u' n) (v' n) / c)) atTop (𝓝 0) := by
      simpa only [zero_div, mul_zero] using (htend.div_const c).const_mul (2 * (τ : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled
      (fun _ ↦ sq_nonneg _) fun n ↦
      (norm_sub_sq_le_of_lyapunovEnergy_le K hτ hσ hstep le_rfl).1
  have hy_sq : Tendsto (fun n ↦ ‖v n - v' n‖ ^ 2) atTop (𝓝 0) := by
    have hscaled : Tendsto (fun n ↦ 2 * (σ : ℝ) *
        (lyapunovEnergy K τ σ (u n) (v n) (u' n) (v' n) / c)) atTop (𝓝 0) := by
      simpa only [zero_div, mul_zero] using (htend.div_const c).const_mul (2 * (σ : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled
      (fun _ ↦ sq_nonneg _) fun n ↦
      (norm_sub_sq_le_of_lyapunovEnergy_le K hτ hσ hstep le_rfl).2
  refine ⟨?_, ?_⟩
  · have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hx_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  · have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hy_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)

end Coercivity

section DescentAndErgodic

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **One-step energy inequality** for the extrapolated Chambolle–Pock step at `θ = 1`:
for any `x ∈ dom(G)` and `y ∈ dom(F^*)`,
`Δ(z₁; x, y) + E(z₁; x, y) + E(z₁; x₀, y₀) ≤ E(x₀, y₀; x, y)`. -/
theorem one_step_energy_inequality (K : X →L[ℝ] Y) {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG : VariationalAnalysis.IsProperPotential G)
    (hG_conv : Convex ℝ {q : X × ℝ | G q.1 ≤ q.2}) (hG_lsc : LowerSemicontinuous G)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ) (x₀ : X) (y₀ : Y) {x : X} {y : Y}
    (hx : G x ≠ ⊤) (hy : TauCeti.fenchelConjugate (innerₗ Y) F y ≠ ⊤) :
    saddleGap K F G (chambollePockStep K F G τ σ 1 (x₀, y₀)).1
        (chambollePockStep K F G τ σ 1 (x₀, y₀)).2 x y +
      lyapunovEnergy K τ σ (chambollePockStep K F G τ σ 1 (x₀, y₀)).1
        (chambollePockStep K F G τ σ 1 (x₀, y₀)).2 x y +
      lyapunovEnergy K τ σ (chambollePockStep K F G τ σ 1 (x₀, y₀)).1
        (chambollePockStep K F G τ σ 1 (x₀, y₀)).2 x₀ y₀ ≤
      lyapunovEnergy K τ σ x₀ y₀ x y := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hFs := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hF hF_conv hF_lsc
  set z₁ := chambollePockStep K F G τ σ 1 (x₀, y₀)
  set x₁ := z₁.1
  set y₁ := z₁.2
  set xBar := x₁ + (1 : ℝ) • (x₁ - x₀)
  have hx₁_def : x₁ = VariationalAnalysis.proximalOp G τ (x₀ - (τ : ℝ) • K.adjoint y₀) := rfl
  have hy₁_def : y₁ =
      VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ Y) F) σ
        (y₀ + (σ : ℝ) • K xBar) := rfl
  have hx₁_sub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hG hG_conv hG_lsc hτ
    (x₀ - (τ : ℝ) • K.adjoint y₀)
  have hy₁_sub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    hFs.1 hFs.2.1 hFs.2.2 hσ (y₀ + (σ : ℝ) • K xBar)
  rw [← hx₁_def] at hx₁_sub
  rw [← hy₁_def] at hy₁_sub
  have hg_in := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hx₁_sub hx
  have hf_in := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hy₁_sub hy
  have hg_vec : (τ : ℝ)⁻¹ • ((x₀ - (τ : ℝ) • K.adjoint y₀) - x₁) =
      (τ : ℝ)⁻¹ • (x₀ - x₁) - K.adjoint y₀ := by
    rw [show (x₀ - (τ : ℝ) • K.adjoint y₀) - x₁ = (x₀ - x₁) - (τ : ℝ) • K.adjoint y₀ by abel,
      smul_sub, smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
  have hf_vec : (σ : ℝ)⁻¹ • ((y₀ + (σ : ℝ) • K xBar) - y₁) =
      (σ : ℝ)⁻¹ • (y₀ - y₁) + K xBar := by
    rw [show (y₀ + (σ : ℝ) • K xBar) - y₁ = (y₀ - y₁) + (σ : ℝ) • K xBar by abel,
      smul_add, smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul]
  have hx_pol : ⟪x - x₁, (τ : ℝ)⁻¹ • (x₀ - x₁)⟫_ℝ =
      (‖x₁ - x‖ ^ 2 + ‖x₁ - x₀‖ ^ 2 - ‖x₀ - x‖ ^ 2) / (2 * (τ : ℝ)) := by
    have hnorm : ‖x₀ - x‖ ^ 2 = ‖x₀ - x₁‖ ^ 2 - 2 * ⟪x₀ - x₁, x - x₁⟫_ℝ + ‖x - x₁‖ ^ 2 := by
      rw [show x₀ - x = (x₀ - x₁) - (x - x₁) by abel, norm_sub_sq_real]
    have hcomm : ⟪x₀ - x₁, x - x₁⟫_ℝ = ⟪x - x₁, x₀ - x₁⟫_ℝ := real_inner_comm _ _
    rw [hcomm] at hnorm
    rw [real_inner_smul_right, norm_sub_rev x₁ x, norm_sub_rev x₁ x₀, hnorm]
    field_simp [hτ_pos.ne']
    ring
  have hy_pol : ⟪y - y₁, (σ : ℝ)⁻¹ • (y₀ - y₁)⟫_ℝ =
      (‖y₁ - y‖ ^ 2 + ‖y₁ - y₀‖ ^ 2 - ‖y₀ - y‖ ^ 2) / (2 * (σ : ℝ)) := by
    have hnorm : ‖y₀ - y‖ ^ 2 = ‖y₀ - y₁‖ ^ 2 - 2 * ⟪y₀ - y₁, y - y₁⟫_ℝ + ‖y - y₁‖ ^ 2 := by
      rw [show y₀ - y = (y₀ - y₁) - (y - y₁) by abel, norm_sub_sq_real]
    have hcomm : ⟪y₀ - y₁, y - y₁⟫_ℝ = ⟪y - y₁, y₀ - y₁⟫_ℝ := real_inner_comm _ _
    rw [hcomm] at hnorm
    rw [real_inner_smul_right, norm_sub_rev y₁ y, norm_sub_rev y₁ y₀, hnorm]
    field_simp [hσ_pos.ne']
    ring
  have hcomm_y : ⟪y - y₁, K xBar⟫_ℝ = ⟪K xBar, y - y₁⟫_ℝ := real_inner_comm _ _
  rw [innerₗ_apply_apply, hg_vec, inner_sub_right, hx_pol, K.adjoint_inner_right] at hg_in
  rw [innerₗ_apply_apply, hf_vec, inner_add_right, hy_pol, hcomm_y] at hf_in
  have hcross :
      ⟪K x₁, y⟫_ℝ - ⟪K x, y₁⟫_ℝ - ⟪K (x₁ - x), y₁ - y⟫_ℝ -
          ⟪K (x₁ - x₀), y₁ - y₀⟫_ℝ + ⟪K (x₀ - x), y₀ - y⟫_ℝ =
        -(⟪K (x - x₁), y₀⟫_ℝ - ⟪K xBar, y - y₁⟫_ℝ) := by
    have hxBar_map : K xBar = (2 : ℝ) • K x₁ - K x₀ := by
      have hxb : xBar = (2 : ℝ) • x₁ - x₀ := by dsimp only [xBar]; module
      rw [hxb, map_sub, map_smul]
    rw [hxBar_map]
    simp only [map_sub, inner_sub_left, inner_sub_right, real_inner_smul_left]
    ring
  simp only [saddleGap_apply, operatorLagrangian_apply, lyapunovEnergy_apply]
  change (⟪K x₁, y⟫_ℝ + (G x₁).toReal - (TauCeti.fenchelConjugate (innerₗ Y) F y).toReal) -
      (⟪K x, y₁⟫_ℝ + (G x).toReal - (TauCeti.fenchelConjugate (innerₗ Y) F y₁).toReal) +
      (‖x₁ - x‖ ^ 2 / (2 * (τ : ℝ)) + ‖y₁ - y‖ ^ 2 / (2 * (σ : ℝ)) -
        ⟪K (x₁ - x), y₁ - y⟫_ℝ) +
      (‖x₁ - x₀‖ ^ 2 / (2 * (τ : ℝ)) + ‖y₁ - y₀‖ ^ 2 / (2 * (σ : ℝ)) -
        ⟪K (x₁ - x₀), y₁ - y₀⟫_ℝ) ≤
    ‖x₀ - x‖ ^ 2 / (2 * (τ : ℝ)) + ‖y₀ - y‖ ^ 2 / (2 * (σ : ℝ)) - ⟪K (x₀ - x), y₀ - y⟫_ℝ
  have hdivx :
      (‖x₁ - x‖ ^ 2 + ‖x₁ - x₀‖ ^ 2 - ‖x₀ - x‖ ^ 2) / (2 * (τ : ℝ)) =
        ‖x₁ - x‖ ^ 2 / (2 * (τ : ℝ)) + ‖x₁ - x₀‖ ^ 2 / (2 * (τ : ℝ)) -
          ‖x₀ - x‖ ^ 2 / (2 * (τ : ℝ)) := by ring
  have hdivy :
      (‖y₁ - y‖ ^ 2 + ‖y₁ - y₀‖ ^ 2 - ‖y₀ - y‖ ^ 2) / (2 * (σ : ℝ)) =
        ‖y₁ - y‖ ^ 2 / (2 * (σ : ℝ)) + ‖y₁ - y₀‖ ^ 2 / (2 * (σ : ℝ)) -
          ‖y₀ - y‖ ^ 2 / (2 * (σ : ℝ)) := by ring
  linarith [hg_in, hf_in, hcross, hdivx, hdivy]

private lemma toReal_inv_mul_sum_Icc_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → EReal} (hφ_bot : ∀ z, φ z ≠ ⊥) (hφ_conv : Convex ℝ {q : E × ℝ | φ q.1 ≤ q.2})
    {N : ℕ} (hN : 0 < N) {u : ℕ → E} (hu : ∀ k ∈ Finset.Icc 1 N, φ (u k) ≠ ⊤) :
    (φ ((N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, u k)).toReal ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, (φ (u k)).toReal := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hconvOn : ConvexOn ℝ {z : E | φ z ≠ ⊤} (fun z ↦ (φ z).toReal) :=
    TauCeti.convexOn_toReal hφ_conv hφ_bot
  have hw_nonneg : ∀ k ∈ Finset.Icc 1 N, (0 : ℝ) ≤ (N : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw_sum : ∑ _k ∈ Finset.Icc 1 N, (N : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_inv_cancel₀ hN_ne]
  have hjensen := hconvOn.map_sum_le hw_nonneg hw_sum hu
  simp only [smul_eq_mul, ← Finset.smul_sum, ← Finset.mul_sum] at hjensen
  exact hjensen

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- **Ergodic $O(1/N)$ primal–dual saddle gap bound** at `θ = 1` under `τ * σ * ‖K‖ ^ 2 ≤ 1`:
for any `N ≥ 1`, `x ∈ dom(G)`, and `y ∈ dom(F^*)`, the Cesàro-averaged iterates satisfy
`Δ(xBar_N, yBar_N; x, y) ≤ E(z₀; x, y) / N`. -/
theorem ergodic_saddleGap_le (K : X →L[ℝ] Y) {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG : VariationalAnalysis.IsProperPotential G)
    (hG_conv : Convex ℝ {q : X × ℝ | G q.1 ≤ q.2}) (hG_lsc : LowerSemicontinuous G)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 ≤ 1) (z₀ : X × Y) {N : ℕ} (hN : 0 < N)
    {x : X} {y : Y} (hx : G x ≠ ⊤) (hy : TauCeti.fenchelConjugate (innerₗ Y) F y ≠ ⊤) :
    saddleGap K F G
        ((N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, (chambollePockSeq K F G τ σ 1 z₀ k).1)
        ((N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, (chambollePockSeq K F G τ σ 1 z₀ k).2) x y ≤
      (N : ℝ)⁻¹ * lyapunovEnergy K τ σ z₀.1 z₀.2 x y := by
  have hFs := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hF hF_conv hF_lsc
  set z := chambollePockSeq K F G τ σ 1 z₀
  set xBar := (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, (z k).1
  set yBar := (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, (z k).2
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hz_dom_G : ∀ k ∈ Finset.Icc 1 N, G (z k).1 ≠ ⊤ := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have hz_step : z (m + 1) = chambollePockStep K F G τ σ 1 (z m) :=
      chambollePockSeq_succ K F G τ σ 1 z₀ m
    rw [hz_step, chambollePockStep_fst]
    exact VariationalAnalysis.apply_proximalOp_ne_top hG hG_conv hG_lsc hτ _
  have hz_dom_Fs : ∀ k ∈ Finset.Icc 1 N,
      TauCeti.fenchelConjugate (innerₗ Y) F (z k).2 ≠ ⊤ := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have hz_step : z (m + 1) = chambollePockStep K F G τ σ 1 (z m) :=
      chambollePockSeq_succ K F G τ σ 1 z₀ m
    rw [hz_step, chambollePockStep_snd]
    exact VariationalAnalysis.apply_proximalOp_ne_top hFs.1 hFs.2.1 hFs.2.2 hσ _
  have hGxBar := toReal_inv_mul_sum_Icc_le hG.ne_bot hG_conv hN hz_dom_G
  have hFsyBar := toReal_inv_mul_sum_Icc_le hFs.1.ne_bot hFs.2.1 hN hz_dom_Fs
  have hKx : ⟪K xBar, y⟫_ℝ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ⟪K (z k).1, y⟫_ℝ := by
    dsimp only [xBar]
    rw [map_smul, map_sum, real_inner_smul_left, sum_inner]
  have hKy : ⟪K x, yBar⟫_ℝ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ⟪K x, (z k).2⟫_ℝ := by
    dsimp only [yBar]
    rw [real_inner_smul_right, inner_sum]
  have hGx_avg : (G x).toReal = (N : ℝ)⁻¹ * ∑ _k ∈ Finset.Icc 1 N, (G x).toReal := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
  have hFsy_avg : (TauCeti.fenchelConjugate (innerₗ Y) F y).toReal =
      (N : ℝ)⁻¹ * ∑ _k ∈ Finset.Icc 1 N,
        (TauCeti.fenchelConjugate (innerₗ Y) F y).toReal := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
  have hgap_avg :
      saddleGap K F G xBar yBar x y ≤
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, saddleGap K F G (z k).1 (z k).2 x y := by
    have hsum_eq :
        ∑ k ∈ Finset.Icc 1 N, saddleGap K F G (z k).1 (z k).2 x y =
          (∑ k ∈ Finset.Icc 1 N, ⟪K (z k).1, y⟫_ℝ +
            ∑ k ∈ Finset.Icc 1 N, (G (z k).1).toReal -
            ∑ _k ∈ Finset.Icc 1 N, (TauCeti.fenchelConjugate (innerₗ Y) F y).toReal) -
          (∑ k ∈ Finset.Icc 1 N, ⟪K x, (z k).2⟫_ℝ +
            ∑ _k ∈ Finset.Icc 1 N, (G x).toReal -
            ∑ k ∈ Finset.Icc 1 N, (TauCeti.fenchelConjugate (innerₗ Y) F (z k).2).toReal) := by
      simp only [saddleGap_apply, operatorLagrangian_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    simp only [saddleGap_apply, operatorLagrangian_apply] at *
    rw [hsum_eq, hKx, hKy]
    linarith [hGxBar, hFsyBar, hGx_avg, hFsy_avg]
  have hIcc_range :
      ∑ k ∈ Finset.Icc 1 N, saddleGap K F G (z k).1 (z k).2 x y =
        ∑ k ∈ Finset.range N, saddleGap K F G (z (k + 1)).1 (z (k + 1)).2 x y :=
    sum_Icc_one_eq_sum_range (fun k ↦ saddleGap K F G (z k).1 (z k).2 x y) N
  have htele :
      ∑ k ∈ Finset.range N, saddleGap K F G (z (k + 1)).1 (z (k + 1)).2 x y ≤
        lyapunovEnergy K τ σ (z 0).1 (z 0).2 x y -
          lyapunovEnergy K τ σ (z N).1 (z N).2 x y := by
    calc ∑ k ∈ Finset.range N, saddleGap K F G (z (k + 1)).1 (z (k + 1)).2 x y
        ≤ ∑ k ∈ Finset.range N,
            (lyapunovEnergy K τ σ (z k).1 (z k).2 x y -
              lyapunovEnergy K τ σ (z (k + 1)).1 (z (k + 1)).2 x y) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hone := one_step_energy_inequality K hF hF_conv hF_lsc hG hG_conv hG_lsc
            hτ hσ (z k).1 (z k).2 hx hy
          have hnn := lyapunovEnergy_nonneg K hτ hσ hstep
            (chambollePockStep K F G τ σ 1 ((z k).1, (z k).2)).1
            (chambollePockStep K F G τ σ 1 ((z k).1, (z k).2)).2 (z k).1 (z k).2
          have hz_succ : z (k + 1) = chambollePockStep K F G τ σ 1 ((z k).1, (z k).2) := by
            simp [z, chambollePockSeq_succ]
          rw [hz_succ]
          linarith
      _ = lyapunovEnergy K τ σ (z 0).1 (z 0).2 x y -
            lyapunovEnergy K τ σ (z N).1 (z N).2 x y := by
          simpa using Finset.sum_range_sub'
            (fun k ↦ lyapunovEnergy K τ σ (z k).1 (z k).2 x y) N
  have hlast_nn : 0 ≤ lyapunovEnergy K τ σ (z N).1 (z N).2 x y :=
    lyapunovEnergy_nonneg K hτ hσ hstep _ _ _ _
  have hsum_le : ∑ k ∈ Finset.Icc 1 N, saddleGap K F G (z k).1 (z k).2 x y ≤
      lyapunovEnergy K τ σ z₀.1 z₀.2 x y := by
    rw [hIcc_range]
    have hz0 : z 0 = z₀ := chambollePockSeq_zero K F G τ σ 1 z₀
    rw [hz0] at htele
    linarith
  exact hgap_avg.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))

private lemma lyapunovEnergy_succ_add_step_le
    (K : X →L[ℝ] Y) {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG : VariationalAnalysis.IsProperPotential G)
    (hG_conv : Convex ℝ {q : X × ℝ | G q.1 ≤ q.2}) (hG_lsc : LowerSemicontinuous G)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (z₀ : X × Y) {xStar : X} {yStar : Y} (hsad : IsSaddlePoint K F G xStar yStar) (n : ℕ) :
    lyapunovEnergy K τ σ (chambollePockSeq K F G τ σ 1 z₀ (n + 1)).1
        (chambollePockSeq K F G τ σ 1 z₀ (n + 1)).2 xStar yStar +
      lyapunovEnergy K τ σ (chambollePockSeq K F G τ σ 1 z₀ (n + 1)).1
        (chambollePockSeq K F G τ σ 1 z₀ (n + 1)).2
        (chambollePockSeq K F G τ σ 1 z₀ n).1
        (chambollePockSeq K F G τ σ 1 z₀ n).2 ≤
      lyapunovEnergy K τ σ (chambollePockSeq K F G τ σ 1 z₀ n).1
        (chambollePockSeq K F G τ σ 1 z₀ n).2 xStar yStar := by
  have hFs := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hF hF_conv hF_lsc
  have hxStar : G xStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hsad.neg_adjoint_mem
  have hyStar : TauCeti.fenchelConjugate (innerₗ Y) F yStar ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hsad.apply_mem
  set z := chambollePockSeq K F G τ σ 1 z₀
  have hone := one_step_energy_inequality K hF hF_conv hF_lsc hG hG_conv hG_lsc
    hτ hσ (z n).1 (z n).2 hxStar hyStar
  have hz_succ : z (n + 1) = chambollePockStep K F G τ σ 1 ((z n).1, (z n).2) := by
    simp [z, chambollePockSeq_succ]
  have hgap_nn : 0 ≤ saddleGap K F G (z (n + 1)).1 (z (n + 1)).2 xStar yStar := by
    refine saddleGap_nonneg_of_isSaddlePoint hsad ?_ ?_
    · rw [hz_succ, chambollePockStep_fst]
      exact VariationalAnalysis.apply_proximalOp_ne_top hG hG_conv hG_lsc hτ _
    · rw [hz_succ, chambollePockStep_snd]
      exact VariationalAnalysis.apply_proximalOp_ne_top hFs.1 hFs.2.1 hFs.2.2 hσ _
  rw [← hz_succ] at hone
  linarith

/-- **Fejér monotonicity** of `PrimalDualSplitting.lyapunovEnergy` relative to any saddle point
`(xStar, yStar)` at `θ = 1` under `τ * σ * ‖K‖ ^ 2 ≤ 1`. -/
theorem antitone_lyapunovEnergy_of_isSaddlePoint (K : X →L[ℝ] Y) {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG : VariationalAnalysis.IsProperPotential G)
    (hG_conv : Convex ℝ {q : X × ℝ | G q.1 ≤ q.2}) (hG_lsc : LowerSemicontinuous G)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 ≤ 1) (z₀ : X × Y)
    {xStar : X} {yStar : Y} (hsad : IsSaddlePoint K F G xStar yStar) :
    Antitone (fun n ↦ lyapunovEnergy K τ σ (chambollePockSeq K F G τ σ 1 z₀ n).1
      (chambollePockSeq K F G τ σ 1 z₀ n).2 xStar yStar) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hdec := lyapunovEnergy_succ_add_step_le K hF hF_conv hF_lsc hG hG_conv hG_lsc
    hτ hσ z₀ hsad n
  have hnn := lyapunovEnergy_nonneg K hτ hσ hstep
    (chambollePockSeq K F G τ σ 1 z₀ (n + 1)).1
    (chambollePockSeq K F G τ σ 1 z₀ (n + 1)).2
    (chambollePockSeq K F G τ σ 1 z₀ n).1
    (chambollePockSeq K F G τ σ 1 z₀ n).2
  linarith

/-- **Boundedness** of the `θ = 1` Chambolle–Pock sequence when `τ * σ * ‖K‖ ^ 2 < 1` and a
saddle point exists. -/
theorem isBounded_range_chambollePockSeq (K : X →L[ℝ] Y) {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG : VariationalAnalysis.IsProperPotential G)
    (hG_conv : Convex ℝ {q : X × ℝ | G q.1 ≤ q.2}) (hG_lsc : LowerSemicontinuous G)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1) (z₀ : X × Y)
    {xStar : X} {yStar : Y} (hsad : IsSaddlePoint K F G xStar yStar) :
    IsBounded (Set.range (chambollePockSeq K F G τ σ 1 z₀)) := by
  have hanti := antitone_lyapunovEnergy_of_isSaddlePoint K hF hF_conv hF_lsc
    hG hG_conv hG_lsc hτ hσ hstep.le z₀ hsad
  set c : ℝ := 1 - Real.sqrt ((τ : ℝ) * (σ : ℝ)) * ‖K‖
  set z := chambollePockSeq K F G τ σ 1 z₀
  set E₀ : ℝ := lyapunovEnergy K τ σ z₀.1 z₀.2 xStar yStar
  set R : ℝ := Real.sqrt (max 0 (2 * max (τ : ℝ) (σ : ℝ) * (E₀ / c)))
  refine (Metric.isBounded_closedBall (x := (xStar, yStar)) (r := R)).subset ?_
  rintro _ ⟨n, rfl⟩
  have hEn : lyapunovEnergy K τ σ (z n).1 (z n).2 xStar yStar ≤ E₀ := by
    simpa [z, E₀] using hanti (Nat.zero_le n)
  obtain ⟨hx_le, hy_le⟩ := norm_sub_sq_le_of_lyapunovEnergy_le K hτ hσ hstep hEn
  have hE₀_nn : 0 ≤ E₀ := lyapunovEnergy_nonneg K hτ hσ hstep.le _ _ _ _
  have hc_pos : 0 < c := sub_pos.2 (sqrt_mul_opNorm_lt_one K hstep)
  have hR_sq : R ^ 2 = max 0 (2 * max (τ : ℝ) (σ : ℝ) * (E₀ / c)) :=
    Real.sq_sqrt (le_max_left _ _)
  have hmax : 2 * max (τ : ℝ) (σ : ℝ) * (E₀ / c) ≤ R ^ 2 := hR_sq ▸ le_max_right _ _
  have hx_sq : ‖(z n).1 - xStar‖ ^ 2 ≤ R ^ 2 :=
    hx_le.trans ((by gcongr; exact le_max_left _ _ :
      2 * (τ : ℝ) * (E₀ / c) ≤ 2 * max (τ : ℝ) (σ : ℝ) * (E₀ / c)).trans hmax)
  have hy_sq : ‖(z n).2 - yStar‖ ^ 2 ≤ R ^ 2 :=
    hy_le.trans ((by gcongr; exact le_max_right _ _ :
      2 * (σ : ℝ) * (E₀ / c) ≤ 2 * max (τ : ℝ) (σ : ℝ) * (E₀ / c)).trans hmax)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  rw [Metric.mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact max_le (by nlinarith [norm_nonneg ((z n).1 - xStar)])
    (by nlinarith [norm_nonneg ((z n).2 - yStar)])

/-- **Asymptotic regularity**: at `θ = 1` under `τ * σ * ‖K‖ ^ 2 < 1` and existence of a saddle
point, consecutive primal and dual step differences converge to `0`. -/
theorem tendsto_norm_sub_chambollePockSeq_zero (K : X →L[ℝ] Y) {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG : VariationalAnalysis.IsProperPotential G)
    (hG_conv : Convex ℝ {q : X × ℝ | G q.1 ≤ q.2}) (hG_lsc : LowerSemicontinuous G)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1) (z₀ : X × Y)
    {xStar : X} {yStar : Y} (hsad : IsSaddlePoint K F G xStar yStar) :
    Tendsto (fun n ↦ ‖(chambollePockSeq K F G τ σ 1 z₀ (n + 1)).1 -
        (chambollePockSeq K F G τ σ 1 z₀ n).1‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(chambollePockSeq K F G τ σ 1 z₀ (n + 1)).2 -
        (chambollePockSeq K F G τ σ 1 z₀ n).2‖) atTop (𝓝 0) := by
  set z := chambollePockSeq K F G τ σ 1 z₀
  set d : ℕ → ℝ := fun n ↦
    lyapunovEnergy K τ σ (z (n + 1)).1 (z (n + 1)).2 (z n).1 (z n).2
  set e : ℕ → ℝ := fun n ↦ lyapunovEnergy K τ σ (z n).1 (z n).2 xStar yStar
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦
    lyapunovEnergy_nonneg K hτ hσ hstep.le _ _ _ _
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, d k ≤ e 0 := fun N ↦ by
    calc ∑ k ∈ Finset.range N, d k
        ≤ ∑ k ∈ Finset.range N, (e k - e (k + 1)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hdec := lyapunovEnergy_succ_add_step_le K hF hF_conv hF_lsc
            hG hG_conv hG_lsc hτ hσ z₀ hsad k
          dsimp only [d, e]
          linarith
      _ = e 0 - e N := by simpa using Finset.sum_range_sub' e N
      _ ≤ e 0 := sub_le_self _ (lyapunovEnergy_nonneg K hτ hσ hstep.le _ _ _ _)
  have hd_lim : Tendsto d atTop (𝓝 0) :=
    (summable_of_sum_range_le hd_nn hsum_le).tendsto_atTop_zero
  exact tendsto_norm_sub_zero_of_tendsto_lyapunovEnergy_zero K hτ hσ hstep hd_lim

end DescentAndErgodic

end LyapunovAndErgodic

/-! ### Finite-dimensional iterate convergence -/

section FiniteDimensionalConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma tendsto_zero_of_antitone_nonneg_subseq {e : ℕ → ℝ} (hanti : Antitone e)
    (hnn : ∀ n, 0 ≤ e n) {φ : ℕ → ℕ} (hsub : Tendsto (e ∘ φ) atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hsub) ε hε
  refine ⟨φ k, fun n hn ↦ ?_⟩
  have hle : e n ≤ e (φ k) := hanti hn
  have hlt : e (φ k) < ε := by
    have := hk k le_rfl
    simpa [Real.dist_eq, abs_of_nonneg (hnn (φ k))] using this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n)]
  exact hle.trans_lt hlt

/-- **Finite-dimensional convergence** of the `θ = 1` Chambolle–Pock iteration: whenever `X` and `Y`
are finite-dimensional real inner product spaces, `F` and `G` are proper, convex, and lower
semicontinuous, `τ, σ > 0` satisfy `τ * σ * ‖K‖ ^ 2 < 1`, and at least one saddle point exists,
every trajectory `(x_n, y_n)` converges to an operator-coupled saddle point `(xHat, yHat)`. -/
theorem exists_isSaddlePoint_tendsto_chambollePockSeq (K : X →L[ℝ] Y) {F : Y → EReal}
    (hF : VariationalAnalysis.IsProperPotential F)
    (hF_conv : Convex ℝ {q : Y × ℝ | F q.1 ≤ q.2}) (hF_lsc : LowerSemicontinuous F)
    {G : X → EReal} (hG : VariationalAnalysis.IsProperPotential G)
    (hG_conv : Convex ℝ {q : X × ℝ | G q.1 ≤ q.2}) (hG_lsc : LowerSemicontinuous G)
    {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1)
    (hex : ∃ xStar yStar, IsSaddlePoint K F G xStar yStar) (z₀ : X × Y) :
    ∃ xHat yHat, IsSaddlePoint K F G xHat yHat ∧
      Tendsto (chambollePockSeq K F G τ σ 1 z₀) atTop (𝓝 (xHat, yHat)) := by
  obtain ⟨xStar, yStar, hsad⟩ := hex
  set z := chambollePockSeq K F G τ σ 1 z₀
  have hbdd := isBounded_range_chambollePockSeq K hF hF_conv hF_lsc hG hG_conv hG_lsc
    hτ hσ hstep z₀ hsad
  obtain ⟨zHat, -, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded hbdd (fun n ↦ Set.mem_range_self n)
  set xHat := zHat.1
  set yHat := zHat.2
  have hreg := tendsto_norm_sub_chambollePockSeq_zero K hF hF_conv hF_lsc hG hG_conv hG_lsc
    hτ hσ hstep z₀ hsad
  have hdx : Tendsto (fun n ↦ (z (n + 1)).1 - (z n).1) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hreg.1
  have hdy : Tendsto (fun n ↦ (z (n + 1)).2 - (z n).2) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hreg.2
  have hdz : Tendsto (fun n ↦ chambollePockStep K F G τ σ 1 (z n) - z n) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n ↦ ((z (n + 1)).1 - (z n).1, (z (n + 1)).2 - (z n).2))
        atTop (𝓝 (0, 0)) := hdx.prodMk_nhds hdy
    refine hprod.congr fun n ↦ ?_
    change ((z (n + 1)).1 - (z n).1, (z (n + 1)).2 - (z n).2) =
      chambollePockStep K F G τ σ 1 (z n) - z n
    rw [← chambollePockSeq_succ K F G τ σ 1 z₀ n]
    rfl
  have hstep_sub : Tendsto (fun n ↦ chambollePockStep K F G τ σ 1 (z (φ n))) atTop (𝓝 zHat) := by
    have hsub_dz := hdz.comp hφ_mono.tendsto_atTop
    have hsum := hsub_dz.add hφ_lim
    rw [zero_add] at hsum
    refine hsum.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, z]
    rw [sub_add_cancel]
  have hcont_sub : Tendsto (fun n ↦ chambollePockStep K F G τ σ 1 (z (φ n))) atTop
      (𝓝 (chambollePockStep K F G τ σ 1 zHat)) :=
    ((continuous_chambollePockStep K hF hF_conv hF_lsc hG hG_conv hG_lsc hτ hσ 1).tendsto
      zHat).comp hφ_lim
  have hfix : chambollePockStep K F G τ σ 1 (xHat, yHat) = (xHat, yHat) :=
    tendsto_nhds_unique hcont_sub hstep_sub
  have hsad_hat : IsSaddlePoint K F G xHat yHat :=
    (chambollePockStep_eq_self_iff K hF hF_conv hF_lsc hG hG_conv hG_lsc
      hτ hσ 1 xHat yHat).1 hfix
  refine ⟨xHat, yHat, hsad_hat, ?_⟩
  set e : ℕ → ℝ := fun n ↦ lyapunovEnergy K τ σ (z n).1 (z n).2 xHat yHat
  have he_anti : Antitone e :=
    antitone_lyapunovEnergy_of_isSaddlePoint K hF hF_conv hF_lsc hG hG_conv hG_lsc
      hτ hσ hstep.le z₀ hsad_hat
  have he_nn : ∀ n, 0 ≤ e n := fun n ↦
    lyapunovEnergy_nonneg K hτ hσ hstep.le _ _ _ _
  have he_cont : Continuous (fun p : X × Y ↦ lyapunovEnergy K τ σ p.1 p.2 xHat yHat) := by
    simp only [lyapunovEnergy_def]
    exact (((continuous_fst.sub continuous_const).norm.pow 2).div_const _).add
      (((continuous_snd.sub continuous_const).norm.pow 2).div_const _) |>.sub
      ((K.continuous.comp (continuous_fst.sub continuous_const)).inner
        (continuous_snd.sub continuous_const))
  have he_sub : Tendsto (e ∘ φ) atTop (𝓝 0) := by
    have hlim := (he_cont.tendsto zHat).comp hφ_lim
    rw [show lyapunovEnergy K τ σ zHat.1 zHat.2 xHat yHat = 0 from
      lyapunovEnergy_self K τ σ xHat yHat] at hlim
    exact hlim
  have he_zero : Tendsto e atTop (𝓝 0) :=
    tendsto_zero_of_antitone_nonneg_subseq he_anti he_nn he_sub
  obtain ⟨hx_norm, hy_norm⟩ :=
    tendsto_norm_sub_zero_of_tendsto_lyapunovEnergy_zero K hτ hσ hstep he_zero
  exact (tendsto_iff_norm_sub_tendsto_zero.2 hx_norm).prodMk_nhds
    (tendsto_iff_norm_sub_tendsto_zero.2 hy_norm)

end FiniteDimensionalConvergence

/-! ### Nontrivial operator splitting and `θ = 0` sharpness witnesses -/

section Witnesses

private noncomputable def cpFin2NegSumCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  -(EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1)

private lemma cpFin2NegSumCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cpFin2NegSumCLM x = -(x 0 + x 1) := rfl

private lemma cpFin2NegSumCLM_adjoint (y : ℝ) :
    cpFin2NegSumCLM.adjoint y = !₂[-y, -y] := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [cpFin2NegSumCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_cpFin2NegSumCLM : ‖cpFin2NegSumCLM‖ = Real.sqrt 2 := by
  refine le_antisymm ?_ ?_
  · refine cpFin2NegSumCLM.opNorm_le_bound (Real.sqrt_nonneg 2) fun x ↦ ?_
    have hx_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hsq : |x 0 + x 1| ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num), hx_sq]
      nlinarith [sq_nonneg (x 0 - x 1)]
    have hnonneg : 0 ≤ Real.sqrt 2 * ‖x‖ := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x)
    have habs : |x 0 + x 1| ≤ Real.sqrt 2 * ‖x‖ := by nlinarith [abs_nonneg (x 0 + x 1)]
    simpa only [cpFin2NegSumCLM_apply, Real.norm_eq_abs, abs_neg] using habs
  · have hnorm_u : ‖!₂[(1 : ℝ), 1]‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs]
      norm_num
    have hle := cpFin2NegSumCLM.le_opNorm !₂[(1 : ℝ), 1]
    rw [cpFin2NegSumCLM_apply, hnorm_u] at hle
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs] at hle
    have hval : |(-(1 + 1 : ℝ))| = 2 := by norm_num
    rw [hval] at hle
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
    nlinarith

private lemma cpIsExtendedBox_nonneg_fin2 :
    BoxProjection.IsExtendedBox (0 : Fin 2 → EReal) (fun _ ↦ ⊤) := fun _ ↦
  ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩

/-- **Nontrivial operator-coupled Chambolle–Pock descent witness** on `EuclideanSpace ℝ (Fin 2)`
and `ℝ`: with `K x = -(x 0 + x 1)`, `G(x) = x 0 + 2 x 1 + ι_{[0, ∞)²}(x)`,
`F(y) = ι_{(-∞, -1]}(y)`, and `τ = σ = 1 / 3`, `(!₂[1, 0], 1)` is a saddle point while
`(!₂[0, 0], 0)` is not, `τ * σ * ‖K‖ ^ 2 = 2 / 9 < 1`, and a single Chambolle–Pock step at
`θ = 1` strictly decreases `lyapunovEnergy` toward `(!₂[1, 0], 1)`. -/
theorem exists_chambollePockStep_lyapunovEnergy_lt_fin2 :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      (∀ x, K x = -(x 0 + x 1)) ∧
      let F : ℝ → EReal := TauCeti.erealIndicator (Set.Iic (-1 : ℝ))
      let G : EuclideanSpace ℝ (Fin 2) → EReal :=
        tiltedIndicator (BoxProjection.extendedBox 0 (fun _ ↦ ⊤)) !₂[1, 2]
      let τ : ℝ≥0 := 1 / 3
      let σ : ℝ≥0 := 1 / 3
      VariationalAnalysis.IsProperPotential F ∧
      Convex ℝ {q : ℝ × ℝ | F q.1 ≤ q.2} ∧ LowerSemicontinuous F ∧
      VariationalAnalysis.IsProperPotential G ∧
      Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | G q.1 ≤ q.2} ∧
      LowerSemicontinuous G ∧
      IsSaddlePoint K F G !₂[1, 0] 1 ∧
      ¬ IsSaddlePoint K F G !₂[0, 0] 0 ∧
      (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 = 2 / 9 ∧
      (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1 ∧
      let z₁ := chambollePockStep K F G τ σ 1 (!₂[0, 0], 0)
      lyapunovEnergy K τ σ z₁.1 z₁.2 !₂[1, 0] 1 <
        lyapunovEnergy K τ σ !₂[0, 0] 0 !₂[1, 0] 1 := by
  let K := cpFin2NegSumCLM
  let C : Set (EuclideanSpace ℝ (Fin 2)) := BoxProjection.extendedBox 0 (fun _ ↦ ⊤)
  let c : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
  let G := tiltedIndicator C c
  let F : ℝ → EReal := TauCeti.erealIndicator (Set.Iic (-1 : ℝ))
  let τ : ℝ≥0 := 1 / 3
  let σ : ℝ≥0 := 1 / 3
  have hτ : 0 < τ := by norm_num [τ]
  have hσ : 0 < σ := by norm_num [σ]
  have hF_prop : VariationalAnalysis.IsProperPotential F :=
    ⟨TauCeti.erealIndicator_ne_bot _, -1, by simp [F]⟩
  have hF_conv : Convex ℝ {q : ℝ × ℝ | F q.1 ≤ q.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_Iic (-1))
  have hF_lsc : LowerSemicontinuous F :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_Iic
  have hC_ne : C.Nonempty := BoxProjection.nonempty_extendedBox_iff.mpr cpIsExtendedBox_nonneg_fin2
  have hG_prop : VariationalAnalysis.IsProperPotential G :=
    (isProperPotential_tiltedIndicator_iff C c).2 hC_ne
  have hG_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | G q.1 ≤ q.2} :=
    convex_epigraph_tiltedIndicator (BoxProjection.convex_extendedBox _ _) c
  have hG_lsc : LowerSemicontinuous G :=
    lowerSemicontinuous_tiltedIndicator (BoxProjection.isClosed_extendedBox _ _) c
  have hxstar_mem : !₂[(1 : ℝ), 0] ∈ C := fun i ↦ by
    fin_cases i <;> simp [BoxProjection.mem_extendedScalarInterval_iff]
  have hsad : IsSaddlePoint K F G !₂[1, 0] 1 := by
    rw [isSaddlePoint_iff_mem_subdifferential_apply hF_prop hF_conv hF_lsc]
    refine ⟨?_, ?_⟩
    · rw [mem_subdifferential_tiltedIndicator_iff]
      refine ⟨hxstar_mem, fun z hz ↦ ?_⟩
      have hz1 : 0 ≤ z 1 := by
        simpa [BoxProjection.mem_extendedScalarInterval_iff] using hz 1
      rw [cpFin2NegSumCLM_adjoint]
      simp only [c, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, PiLp.neg_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · rw [TauCeti.mem_subdifferential_iff]
      refine ⟨TauCeti.erealIndicator_ne_bot _ _, by simp [F, K, cpFin2NegSumCLM_apply], fun z ↦ ?_⟩
      dsimp only [F]
      by_cases hz : z ≤ -1
      · rw [TauCeti.erealIndicator_of_mem (Set.mem_Iic.2 hz),
          TauCeti.erealIndicator_of_mem
            (Set.mem_Iic.2 (by simp [K, cpFin2NegSumCLM_apply] : K !₂[1, 0] ≤ -1)),
          zero_add, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
          ← EReal.coe_zero, EReal.coe_le_coe_iff]
        simp only [K, cpFin2NegSumCLM_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linarith
      · simp [hz]
  have hnot0 : ¬ IsSaddlePoint K F G !₂[0, 0] 0 := by
    intro h
    rw [isSaddlePoint_iff_mem_subdifferential_apply hF_prop hF_conv hF_lsc] at h
    have hK0 : K !₂[0, 0] = 0 := by simp [K, cpFin2NegSumCLM_apply]
    have htop : F (K !₂[0, 0]) = ⊤ := by simp [F, hK0]
    have hemp := TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ ℝ) htop
    rw [hemp] at h
    exact Set.notMem_empty 0 h.2
  have hstep_eq : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 = 2 / 9 := by
    rw [show K = cpFin2NegSumCLM from rfl, norm_cpFin2NegSumCLM,
      Real.sq_sqrt (by norm_num)]
    norm_num [τ, σ]
  have hFconj_ge (y : ℝ) : ((-y : ℝ) : EReal) ≤ TauCeti.fenchelConjugate (innerₗ ℝ) F y := by
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) F (-1) y
    simpa [F, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] using hsub
  have hFconj_nonneg {y : ℝ} (hy : 0 ≤ y) :
      TauCeti.fenchelConjugate (innerₗ ℝ) F y = ((-y : ℝ) : EReal) := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun v ↦ ?_) (hFconj_ge y)
    by_cases hv : v ≤ -1
    · dsimp only [F]
      rw [TauCeti.erealIndicator_of_mem (Set.mem_Iic.2 hv), sub_zero, innerₗ_apply_apply,
        RCLike.inner_apply, conj_trivial, EReal.coe_le_coe_iff]
      nlinarith
    · simp [F, hv]
  have hz₁_fst : (chambollePockStep K F G τ σ 1 (!₂[0, 0], 0)).1 = !₂[0, 0] := by
    rw [chambollePockStep_fst]
    simp only [map_zero, smul_zero, sub_zero]
    rw [show G = tiltedIndicator C c from rfl,
      proximalOp_tiltedIndicator_extendedBox cpIsExtendedBox_nonneg_fin2 c !₂[0, 0] hτ]
    ext i
    fin_cases i
    · change BoxProjection.extendedScalarBoxProj ((0 : ℝ) : EReal) ⊤ (0 - (1 / 3 : ℝ) * 1) = 0
      rw [BoxProjection.extendedScalarBoxProj_coe_top]
      norm_num
    · change BoxProjection.extendedScalarBoxProj ((0 : ℝ) : EReal) ⊤ (0 - (1 / 3 : ℝ) * 2) = 0
      rw [BoxProjection.extendedScalarBoxProj_coe_top]
      norm_num
  have hz₁_snd : (chambollePockStep K F G τ σ 1 (!₂[0, 0], 0)).2 = (1 / 3 : ℝ) := by
    have hFs := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hF_prop hF_conv hF_lsc
    rw [chambollePockStep_snd]
    have hprox0 :
        VariationalAnalysis.proximalOp G τ (!₂[(0 : ℝ), 0] - (τ : ℝ) • K.adjoint (0 : ℝ)) =
          !₂[0, 0] := by
      simpa only [chambollePockStep_fst] using hz₁_fst
    rw [hprox0, sub_self, smul_zero, add_zero,
      show K !₂[(0 : ℝ), 0] = 0 by simp [K, cpFin2NegSumCLM_apply], smul_zero, add_zero]
    symm
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hFs.1 hFs.2.1 hFs.2.2 hσ,
      TauCeti.mem_subdifferential_iff]
    refine ⟨hFs.1.ne_bot _, ?_, fun y' ↦ ?_⟩
    · rw [hFconj_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      exact EReal.coe_ne_top _
    · rw [hFconj_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3), innerₗ_apply_apply, RCLike.inner_apply,
        conj_trivial, ← EReal.coe_add]
      have hid : -(1 / 3 : ℝ) + ((1 / 3 : ℝ)⁻¹ • ((0 : ℝ) - 1 / 3)) * (y' - 1 / 3) = -y' := by
        simp only [smul_eq_mul]
        ring
      change (((-(1 / 3 : ℝ) + ((1 / 3 : ℝ)⁻¹ • ((0 : ℝ) - 1 / 3)) * (y' - 1 / 3)) : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ ℝ) F y'
      rw [hid]
      exact hFconj_ge y'
  have hdec :
      lyapunovEnergy K τ σ (chambollePockStep K F G τ σ 1 (!₂[0, 0], 0)).1
          (chambollePockStep K F G τ σ 1 (!₂[0, 0], 0)).2 !₂[1, 0] 1 <
        lyapunovEnergy K τ σ !₂[0, 0] 0 !₂[1, 0] 1 := by
    rw [hz₁_fst, hz₁_snd]
    simp only [lyapunovEnergy_apply, K, cpFin2NegSumCLM_apply, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num [τ, σ]
  exact ⟨K, cpFin2NegSumCLM_apply, hF_prop, hF_conv, hF_lsc, hG_prop, hG_conv, hG_lsc,
    hsad, hnot0, hstep_eq, by linarith, hdec⟩

/-- **Sharpness witness for `θ = 0`**: on `X = Y = ℝ` with `K = id`, `G = 0`, `F = ι_{0}`, and
`τ = σ = 1 / 2` (so `τ * σ * ‖K‖ ^ 2 = 1 / 4 < 1`), `(0, 0)` is the unique saddle point, yet
the unextrapolated (`θ = 0`) sequence initialized at `(1, 0)` preserves
`(1 / 2) * x_n ^ 2 + (1 / 2) * y_n ^ 2 - (1 / 4) * x_n * y_n = 1 / 2` for all `n` and never
converges. -/
theorem chambollePockSeq_theta_zero_not_tendsto_real :
    let K := ContinuousLinearMap.id ℝ ℝ
    let F : ℝ → EReal := TauCeti.erealIndicator ({0} : Set ℝ)
    let G : ℝ → EReal := 0
    let τ : ℝ≥0 := 1 / 2
    let σ : ℝ≥0 := 1 / 2
    let z := chambollePockSeq K F G τ σ 0 (1, 0)
    (∀ x y, IsSaddlePoint K F G x y ↔ x = 0 ∧ y = 0) ∧
      (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 = 1 / 4 ∧
      (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1 ∧
      (∀ n : ℕ, 1 / 2 * (z n).1 ^ 2 + 1 / 2 * (z n).2 ^ 2 - 1 / 4 * (z n).1 * (z n).2 = 1 / 2) ∧
      (∀ p : ℝ × ℝ, ¬ Tendsto z atTop (𝓝 p)) := by
  let K := ContinuousLinearMap.id ℝ ℝ
  let F : ℝ → EReal := TauCeti.erealIndicator ({0} : Set ℝ)
  let G : ℝ → EReal := 0
  let τ : ℝ≥0 := 1 / 2
  let σ : ℝ≥0 := 1 / 2
  let z := chambollePockSeq K F G τ σ 0 (1, 0)
  have hτ : 0 < τ := by norm_num [τ]
  have hσ : 0 < σ := by norm_num [σ]
  have hF_prop : VariationalAnalysis.IsProperPotential F :=
    ⟨TauCeti.erealIndicator_ne_bot _, 0, by simp [F]⟩
  have hF_conv : Convex ℝ {q : ℝ × ℝ | F q.1 ≤ q.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_singleton 0)
  have hF_lsc : LowerSemicontinuous F :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton
  have hG_prop : VariationalAnalysis.IsProperPotential G :=
    ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
  have hG_conv : Convex ℝ {q : ℝ × ℝ | G q.1 ≤ q.2} := by
    have hc : ConvexOn ℝ Set.univ (fun _ : ℝ ↦ (0 : ℝ)) := convexOn_const 0 convex_univ
    convert hc.convex_epigraph using 1
    ext ⟨u, r⟩
    simp [G]
  have hG_lsc : LowerSemicontinuous G := continuous_const.lowerSemicontinuous
  have hFconj (y : ℝ) : TauCeti.fenchelConjugate (innerₗ ℝ) F y = (0 : EReal) := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun v ↦ ?_) ?_
    · by_cases hv : v = 0
      · subst hv
        simp [F]
      · simp [F, hv]
    · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) F 0 y
      have hF0 : F 0 = 0 := TauCeti.erealIndicator_of_mem (Set.mem_singleton 0)
      rw [hF0, sub_zero, map_zero, LinearMap.zero_apply, EReal.coe_zero] at hsub
      exact hsub
  have hsub_zero (φ : ℝ → EReal) (hφ : ∀ t, φ t = (0 : EReal)) (x w : ℝ) :
      w ∈ TauCeti.subdifferential (innerₗ ℝ) φ x ↔ w = 0 := by
    have hφ_eq : φ = fun _ : ℝ ↦ ((0 : ℝ) : EReal) := funext hφ
    rw [hφ_eq, TauCeti.mem_subdifferential_coe_iff]
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, zero_add]
    refine ⟨fun h ↦ ?_, fun hw z ↦ by simp [hw]⟩
    have hw2 := h (x + w)
    rw [add_sub_cancel_left] at hw2
    exact sq_eq_zero_iff.1 (le_antisymm (by simpa [sq] using hw2) (sq_nonneg w))
  have hsad_iff : ∀ x y, IsSaddlePoint K F G x y ↔ x = 0 ∧ y = 0 := fun x y ↦ by
    rw [isSaddlePoint_iff, hsub_zero G (fun _ ↦ rfl), hsub_zero _ hFconj]
    simp only [K, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, neg_eq_zero]
    tauto
  have hstep_val : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 = 1 / 4 := by
    norm_num [τ, σ, K, ContinuousLinearMap.norm_id]
  have hprox_zero (φ : ℝ → EReal) (hφ : ∀ t, φ t = (0 : EReal))
      (hφ_prop : VariationalAnalysis.IsProperPotential φ)
      (hφ_conv : Convex ℝ {q : ℝ × ℝ | φ q.1 ≤ q.2})
      (hφ_lsc : LowerSemicontinuous φ) {r : ℝ≥0} (hr : 0 < r) (u : ℝ) :
      VariationalAnalysis.proximalOp φ r u = u := by
    symm
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hφ_prop hφ_conv hφ_lsc hr,
      hsub_zero φ hφ]
    simp
  have hFs := VariationalAnalysis.fenchelConjugate_innerₗ_regularity hF_prop hF_conv hF_lsc
  have hstep_eq (x y : ℝ) :
      chambollePockStep K F G τ σ 0 (x, y) = (x - y / 2, x / 2 + 3 / 4 * y) := by
    rw [chambollePockStep_def, hprox_zero G (fun _ ↦ rfl) hG_prop hG_conv hG_lsc hτ,
      hprox_zero _ hFconj hFs.1 hFs.2.1 hFs.2.2 hσ]
    ext <;> simp [K, τ, σ, ContinuousLinearMap.adjoint_id] <;> ring
  let Q : ℝ × ℝ → ℝ := fun p ↦ 1 / 2 * p.1 ^ 2 + 1 / 2 * p.2 ^ 2 - 1 / 4 * p.1 * p.2
  have hinv : ∀ n : ℕ, Q (z n) = 1 / 2 := fun n ↦ by
    induction n with
    | zero =>
      change Q (1, 0) = 1 / 2
      dsimp only [Q]
      norm_num
    | succ n ih =>
      rw [show z (n + 1) = chambollePockStep K F G τ σ 0 (z n) from
        chambollePockSeq_succ K F G τ σ 0 (1, 0) n,
        hstep_eq (z n).1 (z n).2]
      dsimp only [Q] at ih ⊢
      linarith [show 1 / 2 * ((z n).1 - (z n).2 / 2) ^ 2 +
          1 / 2 * ((z n).1 / 2 + 3 / 4 * (z n).2) ^ 2 -
          1 / 4 * ((z n).1 - (z n).2 / 2) * ((z n).1 / 2 + 3 / 4 * (z n).2) =
          1 / 2 * (z n).1 ^ 2 + 1 / 2 * (z n).2 ^ 2 - 1 / 4 * (z n).1 * (z n).2 by ring]
  have hno_lim : ∀ p : ℝ × ℝ, ¬ Tendsto z atTop (𝓝 p) := fun ⟨px, py⟩ hlim ↦ by
    have hsucc : Tendsto (fun n ↦ chambollePockStep K F G τ σ 0 (z n)) atTop (𝓝 (px, py)) := by
      simpa only [z, chambollePockSeq_succ] using (tendsto_add_atTop_iff_nat 1).2 hlim
    have hcont : Continuous (chambollePockStep K F G τ σ 0) :=
      continuous_chambollePockStep K hF_prop hF_conv hF_lsc hG_prop hG_conv hG_lsc hτ hσ 0
    have hstep_lim : Tendsto (fun n ↦ chambollePockStep K F G τ σ 0 (z n)) atTop
        (𝓝 (chambollePockStep K F G τ σ 0 (px, py))) :=
      (hcont.tendsto (px, py)).comp hlim
    have hfix : chambollePockStep K F G τ σ 0 (px, py) = (px, py) :=
      tendsto_nhds_unique hstep_lim hsucc
    obtain ⟨hx0, hy0⟩ := (hsad_iff px py).1
      ((chambollePockStep_eq_self_iff K hF_prop hF_conv hF_lsc hG_prop hG_conv hG_lsc
        hτ hσ 0 px py).1 hfix)
    have hQ_cont : Continuous Q := by dsimp only [Q]; fun_prop
    have hQ_lim : Tendsto (fun n ↦ Q (z n)) atTop (𝓝 (Q (0, 0))) := by
      rw [hx0, hy0] at hlim
      exact (hQ_cont.tendsto (0, 0)).comp hlim
    have hQ_const : Tendsto (fun n ↦ Q (z n)) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa only [hinv] using tendsto_const_nhds
    have hcontra : (1 / 2 : ℝ) = Q (0, 0) := tendsto_nhds_unique hQ_const hQ_lim
    dsimp only [Q] at hcontra; norm_num at hcontra
  exact ⟨hsad_iff, hstep_val, by linarith, hinv, hno_lim⟩

end Witnesses

end PrimalDualSplitting

end
